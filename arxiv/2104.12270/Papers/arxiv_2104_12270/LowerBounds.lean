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
public import Papers.arxiv_2104_12270.ChainGenus
public import PaperLib.Combinatorics.Grid.PrismGrid
public import PaperLib.Combinatorics.Grid.AllOddCube
public import PaperLib.Combinatorics.Grid.GridRotationGluing
public import PaperLib.Combinatorics.Grid.GridGenus
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs

import Papers.arxiv_2104_12270.Background
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Genus Lower Bounds, Exact Formulas, and Quadrilateral Rigidity

Formalizes the remaining results of Section 4 (`subsec:lowerbounds`) of Millichap and Salinas
(*Embedding Grid Graphs on Surfaces*, `arXiv:2104.12270`), inside
`namespace Papers.arxiv_2104_12270`:

- `lem_Da11` (`lem:Da11`): planarity and quadrilateral embeddability of `G(α, 1, 1)`.
- `thm_genus_eq`, `thm_genus_not_quadrilateral_iff`, `thm_genus` (`thm:genus`): exact orientable
  genus `⌊α₁/2⌋ * ⌊α₂/2⌋` of `G(α₁, α₂, 1)` and exact characterization of when it admits a
  quadrilateral embedding.
- `gridGraph_two_one_one_admitsQuadrilateralEmbedding`,
  `gridGraph_even_one_one_admitsQuadrilateralEmbedding`, and
  `erratum_thm_genus_quadrilateral_overclaim`: disproof of the proof-only overclaim in
  `thm:genus` that having at least one even side among `α₁, α₂` precludes a quadrilateral
  embedding of `G(α₁, α₂, 1)` (the prism grids `G(2k, 1, 1)` are planar quadrilateral).
- `quadrilateralDistance_two_mul_two_one` and `cor_quadrilateralDistance_tendsto`: exact rational
  quadrilateral distance `n / 2 + 1 / 4` of `G(2n, 2, 1)` and divergence to `∞`.
- `thm_Da22` (`thm:Da22`): exact genus `α` and non-quadrilaterality of `G(α, 2, 2)`.
- `conjecture1_holds_on_Da_b_1` and `conjecture1_holds_on_Da_2_2`: verification of all three
  parity cases of `threeDimEvenGridGenusConjecture` (`conjecture1`) on `G(α₀, α₁, 1)` and
  `G(α, 2, 2)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_12270

section PrismAndOneLayerGrids

/-- Planarity, zero genus, and quadrilateral embeddability of `G(α, 1, 1)` for `1 ≤ α`. -/
theorem lem_Da11 (α : ℕ) (hα : 1 ≤ α) :
    (Combinatorics.Grid.gridGraph ![α, 1, 1]).graphGenus = 0 ∧
      (Combinatorics.Grid.gridGraph ![α, 1, 1]).IsTopologicallyPlanar ∧
      (Combinatorics.Grid.gridGraph ![α, 1, 1]).AdmitsQuadrilateralEmbedding :=
  ⟨Combinatorics.Grid.graphGenus_gridGraph_one_one_eq_zero α,
    (SimpleGraph.isTopologicallyPlanar_iff_graphGenus_eq_zero _).mpr
      (Combinatorics.Grid.graphGenus_gridGraph_one_one_eq_zero α),
    Combinatorics.Grid.admitsQuadrilateralEmbedding_gridGraph_one_one α hα⟩

private lemma euler_girth_rhs_da_b_one (a b : ℕ) :
    (1 : ℚ) + (1 / 2 : ℚ) * (∏ i : Fin 3, ((![a, b, 1] i : ℚ) + 1)) *
        ((1 / 2 : ℚ) * (∑ i : Fin 3, (![a, b, 1] i : ℚ) / (![a, b, 1] i + 1)) - 1) =
      ((a : ℚ) - 1) * ((b : ℚ) - 1) / 4 := by
  simp only [Fin.prod_univ_three, Fin.sum_univ_three]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have ha : (a : ℚ) + 1 ≠ 0 := by positivity
  have hb : (b : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma graphGenus_da_b_one_odd_odd {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (Combinatorics.Grid.gridGraph ![a, b, 1]).graphGenus = (a / 2) * (b / 2) := by
  have hodd : ∀ i : Fin 3, ![a, b, 1] i % 2 = 1 := fun i ↦ by
    fin_cases i <;> simp [ha, hb]
  have hq := Combinatorics.Grid.graphGenus_gridGraph_three_odd ![a, b, 1] hodd
  have hcard := lemma_verticesforgrids ![a, b, 1]
  have hV : (Fintype.card (∀ i : Fin 3, Fin (![a, b, 1] i + 1)) : ℚ) =
      ∏ i : Fin 3, ((![a, b, 1] i : ℚ) + 1) := by
    exact_mod_cast hcard.1
  rw [hV, hcard.2] at hq
  have hcalc : (1 : ℚ) + (∏ i : Fin 3, ((![a, b, 1] i : ℚ) + 1)) *
      (∑ i : Fin 3, (![a, b, 1] i : ℚ) / (![a, b, 1] i + 1)) / 4 -
      (∏ i : Fin 3, ((![a, b, 1] i : ℚ) + 1)) / 2 =
      ((a : ℚ) - 1) * ((b : ℚ) - 1) / 4 := by
    have hrhs := euler_girth_rhs_da_b_one a b
    linarith
  rw [hcalc] at hq
  have ha_eq : a = 2 * (a / 2) + 1 := by omega
  have hb_eq : b = 2 * (b / 2) + 1 := by omega
  have hqnat : ((Combinatorics.Grid.gridGraph ![a, b, 1]).graphGenus : ℚ) =
      (((a / 2) * (b / 2) : ℕ) : ℚ) := by
    rw [hq]
    conv_lhs => rw [ha_eq, hb_eq]
    push_cast
    ring
  exact_mod_cast hqnat

private lemma graphGenus_da_b_one_odd_even_le {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 0)
    (hbpos : 1 ≤ b) :
    (Combinatorics.Grid.gridGraph ![a, b, 1]).graphGenus ≤ (a / 2) * (b / 2) := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap (1 : Fin 3) 2
  have he : ![a, b, 1] ∘ e = ![a, 1, b] := by
    ext i
    fin_cases i <;> rfl
  have hiso : (Combinatorics.Grid.gridGraph ![a, b, 1]).graphGenus =
      (Combinatorics.Grid.gridGraph ![a, 1, b]).graphGenus := by
    rw [← he]
    exact (Combinatorics.Grid.gridGraphCongr e ![a, b, 1]).graphGenus_eq.symm
  have hle := Combinatorics.Grid.graphGenus_gridGraph_le_one_even_two_odd
    ![a, 1, b] ha (by simp) hb hbpos
  have he' : ![a, 1, b - 1] ∘ e = ![a, b - 1, 1] := by
    ext i
    fin_cases i <;> rfl
  have hiso' : (Combinatorics.Grid.gridGraph ![a, 1, b - 1]).graphGenus =
      (Combinatorics.Grid.gridGraph ![a, b - 1, 1]).graphGenus := by
    rw [← he']
    exact (Combinatorics.Grid.gridGraphCongr e ![a, 1, b - 1]).graphGenus_eq.symm
  have hprev : (Combinatorics.Grid.gridGraph ![a, b - 1, 1]).graphGenus =
      (a / 2) * ((b - 1) / 2) :=
    graphGenus_da_b_one_odd_odd ha (by omega)
  obtain ⟨q, hq⟩ : ∃ q : ℕ, b / 2 = q + 1 := ⟨b / 2 - 1, by omega⟩
  have hqsub : (b - 1) / 2 = q := by omega
  have hterm : (![a, 1, b] 0 + 1) * (![a, 1, b] 1 + 1) / 4 = a / 2 + 1 := by
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  rw [hiso]
  calc (Combinatorics.Grid.gridGraph ![a, 1, b]).graphGenus
      ≤ (Combinatorics.Grid.gridGraph ![a, 1, b - 1]).graphGenus +
          (![a, 1, b] 0 + 1) * (![a, 1, b] 1 + 1) / 4 - 1 := hle
    _ = (a / 2) * q + (a / 2 + 1) - 1 := by rw [hiso', hprev, hqsub, hterm]
    _ = (a / 2) * (q + 1) := by
          rw [show (a / 2) * q + (a / 2 + 1) = (a / 2) * (q + 1) + 1 by ring,
            Nat.add_sub_cancel]
    _ = (a / 2) * (b / 2) := by rw [hq]

private lemma graphGenus_da_b_one_even_even_le {a b : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0)
    (hapos : 1 ≤ a) (hbpos : 1 ≤ b) :
    (Combinatorics.Grid.gridGraph ![a, b, 1]).graphGenus ≤ (a / 2) * (b / 2) := by
  let e : Fin 3 ≃ Fin 3 := (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)
  have he : ![a, b, 1] ∘ e = ![1, a, b] := by
    ext i
    fin_cases i <;> rfl
  have hiso : (Combinatorics.Grid.gridGraph ![a, b, 1]).graphGenus =
      (Combinatorics.Grid.gridGraph ![1, a, b]).graphGenus := by
    rw [← he]
    exact (Combinatorics.Grid.gridGraphCongr e ![a, b, 1]).graphGenus_eq.symm
  have hle := Combinatorics.Grid.graphGenus_gridGraph_le_two_even_one_odd
    ![1, a, b] (by simp) ha hb hapos hbpos
  have he' : ![1, a - 1, b - 1] ∘ e.symm = ![a - 1, b - 1, 1] := by
    ext i
    fin_cases i <;> rfl
  have hiso' : (Combinatorics.Grid.gridGraph ![1, a - 1, b - 1]).graphGenus =
      (Combinatorics.Grid.gridGraph ![a - 1, b - 1, 1]).graphGenus := by
    rw [← he']
    exact (Combinatorics.Grid.gridGraphCongr e.symm ![1, a - 1, b - 1]).graphGenus_eq.symm
  have hprev : (Combinatorics.Grid.gridGraph ![a - 1, b - 1, 1]).graphGenus =
      ((a - 1) / 2) * ((b - 1) / 2) :=
    graphGenus_da_b_one_odd_odd (by omega) (by omega)
  obtain ⟨p, hp⟩ : ∃ p : ℕ, a / 2 = p + 1 := ⟨a / 2 - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, b / 2 = q + 1 := ⟨b / 2 - 1, by omega⟩
  have hpsub : (a - 1) / 2 = p := by omega
  have hqsub : (b - 1) / 2 = q := by omega
  have hterm : (![1, a, b] 0 + 1) * (![1, a, b] 1 + ![1, a, b] 2) / 4 = p + q + 2 := by
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  rw [hiso]
  calc (Combinatorics.Grid.gridGraph ![1, a, b]).graphGenus
      ≤ (Combinatorics.Grid.gridGraph ![1, a - 1, b - 1]).graphGenus +
          (![1, a, b] 0 + 1) * (![1, a, b] 1 + ![1, a, b] 2) / 4 - 1 := hle
    _ = p * q + (p + q + 2) - 1 := by rw [hiso', hprev, hpsub, hqsub, hterm]
    _ = (p + 1) * (q + 1) := by
          rw [show p * q + (p + q + 2) = (p + 1) * (q + 1) + 1 by ring, Nat.add_sub_cancel]
    _ = (a / 2) * (b / 2) := by rw [hp, hq]

/-- Exact orientable genus formula `γ(G(α₁, α₂, 1)) = ⌊α₁/2⌋ * ⌊α₂/2⌋` for `1 ≤ α₁, α₂`. -/
theorem thm_genus_eq (α₁ α₂ : ℕ) (h₁ : 1 ≤ α₁) (h₂ : 1 ≤ α₂) :
    (Combinatorics.Grid.gridGraph ![α₁, α₂, 1]).graphGenus = (α₁ / 2) * (α₂ / 2) := by
  have hlow : (α₁ / 2) * (α₂ / 2) ≤ (Combinatorics.Grid.gridGraph ![α₁, α₂, 1]).graphGenus :=
    mul_div_two_le_graphGenus_da_b_one α₁ α₂
  have hupp : (Combinatorics.Grid.gridGraph ![α₁, α₂, 1]).graphGenus ≤ (α₁ / 2) * (α₂ / 2) := by
    rcases Nat.mod_two_eq_zero_or_one α₁ with hα₁ | hα₁ <;>
      rcases Nat.mod_two_eq_zero_or_one α₂ with hα₂ | hα₂
    · exact graphGenus_da_b_one_even_even_le hα₁ hα₂ h₁ h₂
    · have he : ![α₁, α₂, 1] ∘ Equiv.swap (0 : Fin 3) 1 = ![α₂, α₁, 1] := by
        ext i
        fin_cases i <;> rfl
      have hiso : (Combinatorics.Grid.gridGraph ![α₁, α₂, 1]).graphGenus =
          (Combinatorics.Grid.gridGraph ![α₂, α₁, 1]).graphGenus := by
        rw [← he]
        exact (Combinatorics.Grid.gridGraphCongr (Equiv.swap (0 : Fin 3) 1)
          ![α₁, α₂, 1]).graphGenus_eq.symm
      rw [hiso, Nat.mul_comm]
      exact graphGenus_da_b_one_odd_even_le hα₂ hα₁ h₁
    · exact graphGenus_da_b_one_odd_even_le hα₁ hα₂ h₂
    · exact (graphGenus_da_b_one_odd_odd hα₁ hα₂).le
  omega

/-- Exact characterization of non-quadrilaterality of `G(α₁, α₂, 1)` for `1 ≤ α₁, α₂`: it
fails to admit a quadrilateral embedding if and only if one parameter is even and the other
is at least `2`. -/
theorem thm_genus_not_quadrilateral_iff (α₁ α₂ : ℕ) (h₁ : 1 ≤ α₁) (h₂ : 1 ≤ α₂) :
    ¬ (Combinatorics.Grid.gridGraph ![α₁, α₂, 1]).AdmitsQuadrilateralEmbedding ↔
      (α₁ % 2 = 0 ∧ 2 ≤ α₂) ∨ (α₂ % 2 = 0 ∧ 2 ≤ α₁) := by
  have hpos : IsPositiveGridParam ![α₁, α₂, 1] :=
    (isPositiveGridParam_vec3 α₁ α₂ 1).mpr ⟨h₁, h₂, le_rfl⟩
  have hcor := (cor_Eulergirth (by decide : 1 < 3) ![α₁, α₂, 1] hpos).2.2
  rw [euler_girth_rhs_da_b_one] at hcor
  have hgen : ((Combinatorics.Grid.gridGraph ![α₁, α₂, 1]).graphGenus : ℚ) =
      ((α₁ / 2 : ℕ) : ℚ) * ((α₂ / 2 : ℕ) : ℚ) := by
    exact_mod_cast thm_genus_eq α₁ α₂ h₁ h₂
  rw [← hcor, hgen]
  rcases Nat.mod_two_eq_zero_or_one α₁ with hα₁ | hα₁ <;>
    rcases Nat.mod_two_eq_zero_or_one α₂ with hα₂ | hα₂
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, α₁ = 2 * p + 2 := ⟨α₁ / 2 - 1, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, α₂ = 2 * q + 2 := ⟨α₂ / 2 - 1, by omega⟩
    have hp2 : α₁ / 2 = p + 1 := by omega
    have hq2 : α₂ / 2 = q + 1 := by omega
    have hne : ((α₁ / 2 : ℕ) : ℚ) * ((α₂ / 2 : ℕ) : ℚ) ≠
        ((α₁ : ℚ) - 1) * ((α₂ : ℚ) - 1) / 4 := by
      rw [hp2, hq2, hp, hq]
      push_cast
      intro heq
      have hp0 : (0 : ℚ) ≤ (p : ℚ) := Nat.cast_nonneg p
      have hq0 : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
      linarith
    simp only [hne, not_false_eq_true, true_iff]
    exact Or.inl ⟨hα₁, by omega⟩
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, α₁ = 2 * p + 2 := ⟨α₁ / 2 - 1, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, α₂ = 2 * q + 1 := ⟨α₂ / 2, by omega⟩
    have hp2 : α₁ / 2 = p + 1 := by omega
    have hq2 : α₂ / 2 = q := by omega
    have hdiff : ((α₁ / 2 : ℕ) : ℚ) * ((α₂ / 2 : ℕ) : ℚ) -
        ((α₁ : ℚ) - 1) * ((α₂ : ℚ) - 1) / 4 = (q : ℚ) / 2 := by
      rw [hp2, hq2, hp, hq]
      push_cast
      ring
    constructor
    · intro hne
      have hq0 : q ≠ 0 := by
        intro hqz
        apply hne
        have : ((α₁ / 2 : ℕ) : ℚ) * ((α₂ / 2 : ℕ) : ℚ) -
            ((α₁ : ℚ) - 1) * ((α₂ : ℚ) - 1) / 4 = 0 := by
          rw [hdiff, hqz]
          simp
        linarith
      exact Or.inl ⟨hα₁, by omega⟩
    · rintro (⟨_, h2⟩ | ⟨h2, _⟩)
      · intro heq
        have hqz : (q : ℚ) = 0 := by linarith
        have hq0 : q = 0 := by exact_mod_cast hqz
        omega
      · omega
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, α₁ = 2 * p + 1 := ⟨α₁ / 2, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, α₂ = 2 * q + 2 := ⟨α₂ / 2 - 1, by omega⟩
    have hp2 : α₁ / 2 = p := by omega
    have hq2 : α₂ / 2 = q + 1 := by omega
    have hdiff : ((α₁ / 2 : ℕ) : ℚ) * ((α₂ / 2 : ℕ) : ℚ) -
        ((α₁ : ℚ) - 1) * ((α₂ : ℚ) - 1) / 4 = (p : ℚ) / 2 := by
      rw [hp2, hq2, hp, hq]
      push_cast
      ring
    constructor
    · intro hne
      have hp0 : p ≠ 0 := by
        intro hpz
        apply hne
        have : ((α₁ / 2 : ℕ) : ℚ) * ((α₂ / 2 : ℕ) : ℚ) -
            ((α₁ : ℚ) - 1) * ((α₂ : ℚ) - 1) / 4 = 0 := by
          rw [hdiff, hpz]
          simp
        linarith
      exact Or.inr ⟨hα₂, by omega⟩
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · omega
      · intro heq
        have hpz : (p : ℚ) = 0 := by linarith
        have hp0 : p = 0 := by exact_mod_cast hpz
        omega
  · obtain ⟨p, hp⟩ : ∃ p : ℕ, α₁ = 2 * p + 1 := ⟨α₁ / 2, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, α₂ = 2 * q + 1 := ⟨α₂ / 2, by omega⟩
    have hp2 : α₁ / 2 = p := by omega
    have hq2 : α₂ / 2 = q := by omega
    have heq : ((α₁ / 2 : ℕ) : ℚ) * ((α₂ / 2 : ℕ) : ℚ) =
        ((α₁ : ℚ) - 1) * ((α₂ : ℚ) - 1) / 4 := by
      rw [hp2, hq2, hp, hq]
      push_cast
      ring
    simp only [heq, not_true_eq_false, false_iff, not_or, not_and]
    exact ⟨fun h _ ↦ by omega, fun h _ ↦ by omega⟩

/-- Combined genus formula for `G(α₁, α₂, 1)` and infinite family `G(2n, 2, 1)` of
non-quadrilateral grid graphs. -/
theorem thm_genus (α₁ α₂ : ℕ) (h₁ : 1 ≤ α₁) (h₂ : 1 ≤ α₂) :
    (Combinatorics.Grid.gridGraph ![α₁, α₂, 1]).graphGenus = (α₁ / 2) * (α₂ / 2) ∧
      ∀ n : ℕ, 1 ≤ n →
        ¬ (Combinatorics.Grid.gridGraph ![2 * n, 2, 1]).AdmitsQuadrilateralEmbedding :=
  ⟨thm_genus_eq α₁ α₂ h₁ h₂, fun n hn ↦
    (thm_genus_not_quadrilateral_iff (2 * n) 2 (by omega) (by decide)).mpr
      (Or.inl ⟨by omega, le_rfl⟩)⟩

/-- Counterexample witnessing that `G(2, 1, 1)` admits a quadrilateral embedding despite `2` being
even. -/
theorem gridGraph_two_one_one_admitsQuadrilateralEmbedding :
    (Combinatorics.Grid.gridGraph ![2, 1, 1]).AdmitsQuadrilateralEmbedding :=
  (lem_Da11 2 (by decide)).2.2

/-- Every prism grid `G(α, 1, 1)` (`1 ≤ α`) admits a quadrilateral embedding, regardless of the
parity of `α`. -/
theorem gridGraph_even_one_one_admitsQuadrilateralEmbedding (α : ℕ) (hα : 1 ≤ α) :
    (Combinatorics.Grid.gridGraph ![α, 1, 1]).AdmitsQuadrilateralEmbedding :=
  (lem_Da11 α hα).2.2

/-- Explicit refutation of the proof-only overclaim in `thm:genus` that parity evenness of `α₁`
or `α₂` alone precludes a quadrilateral embedding of `G(α₁, α₂, 1)`. -/
theorem erratum_thm_genus_quadrilateral_overclaim :
    ¬ (∀ α₁ α₂ : ℕ, 1 ≤ α₁ → 1 ≤ α₂ → (α₁ % 2 = 0 ∨ α₂ % 2 = 0) →
      ¬ (Combinatorics.Grid.gridGraph ![α₁, α₂, 1]).AdmitsQuadrilateralEmbedding) := by
  intro h
  exact h 2 1 (by decide) (by decide) (Or.inl rfl)
    gridGraph_two_one_one_admitsQuadrilateralEmbedding

end PrismAndOneLayerGrids

section QuadrilateralDistanceDivergence

/-- Exact rational quadrilateral distance of `G(2n, 2, 1)` for `1 ≤ n`. -/
theorem quadrilateralDistance_two_mul_two_one (n : ℕ) (hn : 1 ≤ n) :
    (Combinatorics.Grid.gridGraph ![2 * n, 2, 1]).quadrilateralDistance =
      (n : ℚ) / 2 + 1 / 4 := by
  rw [SimpleGraph.quadrilateralDistance_def]
  have hgen : ((Combinatorics.Grid.gridGraph ![2 * n, 2, 1]).graphGenus : ℚ) = (n : ℚ) := by
    have hg := thm_genus_eq (2 * n) 2 (by omega) (by decide)
    have hn1 : (2 * n / 2) * (2 / 2) = n := by omega
    rw [hn1] at hg
    exact_mod_cast hg
  have hcard := lemma_verticesforgrids ![2 * n, 2, 1]
  have hV : (Fintype.card (∀ i : Fin 3, Fin (![2 * n, 2, 1] i + 1)) : ℚ) =
      ∏ i : Fin 3, ((![2 * n, 2, 1] i : ℚ) + 1) := by
    exact_mod_cast hcard.1
  have hrhs := euler_girth_rhs_da_b_one (2 * n) 2
  rw [hgen, hV, hcard.2]
  have heul : (1 : ℚ) + (∏ i : Fin 3, ((![2 * n, 2, 1] i : ℚ) + 1)) *
      (∑ i : Fin 3, (![2 * n, 2, 1] i : ℚ) / (![2 * n, 2, 1] i + 1)) / 4 -
      (∏ i : Fin 3, ((![2 * n, 2, 1] i : ℚ) + 1)) / 2 = (n : ℚ) / 2 - 1 / 4 := by
    push_cast at hrhs
    linarith
  linarith

/-- Divergence of the quadrilateral distance `d_Q(G(2n, 2, 1)) → ∞` as `n → ∞`. -/
theorem cor_quadrilateralDistance_tendsto :
    Filter.Tendsto
      (fun n : ℕ ↦ (Combinatorics.Grid.gridGraph ![2 * n, 2, 1]).quadrilateralDistance)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * b)
  refine ⟨max 1 N, fun a ha ↦ ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_left 1 N) ha
  have haN : N ≤ a := le_trans (le_max_right 1 N) ha
  have haQ : (N : ℚ) ≤ (a : ℚ) := by exact_mod_cast haN
  rw [quadrilateralDistance_two_mul_two_one a ha1]
  linarith

end QuadrilateralDistanceDivergence

section Da22AndConjecture1

private lemma euler_girth_rhs_da_two_two (α : ℕ) :
    (1 : ℚ) + (1 / 2 : ℚ) * (∏ i : Fin 3, ((![α, 2, 2] i : ℚ) + 1)) *
        ((1 / 2 : ℚ) * (∑ i : Fin 3, (![α, 2, 2] i : ℚ) / (![α, 2, 2] i + 1)) - 1) =
      (3 * (α : ℚ) - 2) / 4 := by
  simp only [Fin.prod_univ_three, Fin.sum_univ_three]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hα : (α : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Exact orientable genus `γ(G(α, 2, 2)) = α` and non-quadrilaterality of `G(α, 2, 2)` for
`1 ≤ α`. -/
theorem thm_Da22 (α : ℕ) (hα : 1 ≤ α) :
    (Combinatorics.Grid.gridGraph ![α, 2, 2]).graphGenus = α ∧
      ¬ (Combinatorics.Grid.gridGraph ![α, 2, 2]).AdmitsQuadrilateralEmbedding := by
  have hlow : α ≤ (Combinatorics.Grid.gridGraph ![α, 2, 2]).graphGenus :=
    le_graphGenus_gridGraph_da_two_two α hα
  have hupp : (Combinatorics.Grid.gridGraph ![α, 2, 2]).graphGenus ≤ α := by
    rcases Nat.mod_two_eq_zero_or_one α with hα_even | hα_odd
    · have heven : ∀ i : Fin 3, ![α, 2, 2] i % 2 = 0 := fun i ↦ by
        fin_cases i <;> simp [hα_even]
      have hpos : ∀ i : Fin 3, 1 ≤ ![α, 2, 2] i := fun i ↦ by
        fin_cases i <;> simp [hα]
      have hle := Combinatorics.Grid.graphGenus_gridGraph_le_all_even ![α, 2, 2] heven hpos
      have hsub :
          ![![α, 2, 2] 0 - 1, ![α, 2, 2] 1 - 1, ![α, 2, 2] 2 - 1] = ![α - 1, 1, 1] := rfl
      have h0 := Combinatorics.Grid.graphGenus_gridGraph_one_one_eq_zero (α - 1)
      have hterm : (![α, 2, 2] 0 * ![α, 2, 2] 1 + ![α, 2, 2] 0 * ![α, 2, 2] 2 +
          ![α, 2, 2] 1 * ![α, 2, 2] 2) / 4 = α + 1 := by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
      rw [hsub, h0, hterm] at hle
      omega
    · have hle := Combinatorics.Grid.graphGenus_gridGraph_le_two_even_one_odd
        ![α, 2, 2] hα_odd (by simp) (by simp) (by simp) (by simp)
      have hsub : ![![α, 2, 2] 0, ![α, 2, 2] 1 - 1, ![α, 2, 2] 2 - 1] = ![α, 1, 1] := rfl
      have h0 := Combinatorics.Grid.graphGenus_gridGraph_one_one_eq_zero α
      have hterm : (![α, 2, 2] 0 + 1) * (![α, 2, 2] 1 + ![α, 2, 2] 2) / 4 = α + 1 := by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
      rw [hsub, h0, hterm] at hle
      omega
  have hgen : (Combinatorics.Grid.gridGraph ![α, 2, 2]).graphGenus = α := by omega
  refine ⟨hgen, ?_⟩
  have hpos : IsPositiveGridParam ![α, 2, 2] :=
    (isPositiveGridParam_vec3 α 2 2).mpr ⟨hα, by decide, by decide⟩
  have hcor := (cor_Eulergirth (by decide : 1 < 3) ![α, 2, 2] hpos).2.2
  rw [euler_girth_rhs_da_two_two, hgen] at hcor
  intro hadm
  have heq := hcor.mpr hadm
  have hαQ : (1 : ℚ) ≤ (α : ℚ) := by exact_mod_cast hα
  linarith

private lemma graphGenus_of_three_perm_one {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hone : x = 1 ∨ y = 1 ∨ z = 1) :
    (x = 1 → (Combinatorics.Grid.gridGraph ![x, y, z]).graphGenus = (y / 2) * (z / 2)) ∧
      (y = 1 → (Combinatorics.Grid.gridGraph ![x, y, z]).graphGenus = (x / 2) * (z / 2)) ∧
      (z = 1 → (Combinatorics.Grid.gridGraph ![x, y, z]).graphGenus = (x / 2) * (y / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    let e : Fin 3 ≃ Fin 3 := (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)
    have he : ![y, z, 1] ∘ e = ![1, y, z] := by
      ext i
      fin_cases i <;> rfl
    have hiso : (Combinatorics.Grid.gridGraph ![1, y, z]).graphGenus =
        (Combinatorics.Grid.gridGraph ![y, z, 1]).graphGenus := by
      rw [← he]
      exact (Combinatorics.Grid.gridGraphCongr e ![y, z, 1]).graphGenus_eq
    rw [hiso, thm_genus_eq y z hy hz]
  · rintro rfl
    let e : Fin 3 ≃ Fin 3 := Equiv.swap (1 : Fin 3) 2
    have he : ![x, z, 1] ∘ e = ![x, 1, z] := by
      ext i
      fin_cases i <;> rfl
    have hiso : (Combinatorics.Grid.gridGraph ![x, 1, z]).graphGenus =
        (Combinatorics.Grid.gridGraph ![x, z, 1]).graphGenus := by
      rw [← he]
      exact (Combinatorics.Grid.gridGraphCongr e ![x, z, 1]).graphGenus_eq
    rw [hiso, thm_genus_eq x z hx hz]
  · rintro rfl
    exact thm_genus_eq x y hx hy

private lemma fin_three_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

/-- Verification of all three parity cases of `threeDimEvenGridGenusConjecture` on the family
`G(α₀, α₁, 1)` for `1 ≤ α₀, α₁`. -/
theorem conjecture1_holds_on_Da_b_1 (α₀ α₁ : ℕ) (h₀ : 1 ≤ α₀) (h₁ : 1 ≤ α₁) :
    (∀ e : Fin 3 ≃ Fin 3,
      (![α₀, α₁, 1] ∘ e) 0 % 2 = 1 → (![α₀, α₁, 1] ∘ e) 1 % 2 = 1 →
      (![α₀, α₁, 1] ∘ e) 2 % 2 = 0 →
        (Combinatorics.Grid.gridGraph ![α₀, α₁, 1]).graphGenus =
          (Combinatorics.Grid.gridGraph
            ![(![α₀, α₁, 1] ∘ e) 0, (![α₀, α₁, 1] ∘ e) 1,
              (![α₀, α₁, 1] ∘ e) 2 - 1]).graphGenus +
            ((![α₀, α₁, 1] ∘ e) 0 + 1) * ((![α₀, α₁, 1] ∘ e) 1 + 1) / 4 - 1) ∧
    (∀ e : Fin 3 ≃ Fin 3,
      (![α₀, α₁, 1] ∘ e) 0 % 2 = 1 → (![α₀, α₁, 1] ∘ e) 1 % 2 = 0 →
      (![α₀, α₁, 1] ∘ e) 2 % 2 = 0 →
        (Combinatorics.Grid.gridGraph ![α₀, α₁, 1]).graphGenus =
          (Combinatorics.Grid.gridGraph
            ![(![α₀, α₁, 1] ∘ e) 0, (![α₀, α₁, 1] ∘ e) 1 - 1,
              (![α₀, α₁, 1] ∘ e) 2 - 1]).graphGenus +
            ((![α₀, α₁, 1] ∘ e) 0 + 1) *
              ((![α₀, α₁, 1] ∘ e) 1 + (![α₀, α₁, 1] ∘ e) 2) / 4 - 1) ∧
    ((∀ i : Fin 3, ![α₀, α₁, 1] i % 2 = 0) →
      (Combinatorics.Grid.gridGraph ![α₀, α₁, 1]).graphGenus =
        (Combinatorics.Grid.gridGraph
          ![![α₀, α₁, 1] 0 - 1, ![α₀, α₁, 1] 1 - 1, ![α₀, α₁, 1] 2 - 1]).graphGenus +
          (![α₀, α₁, 1] 0 * ![α₀, α₁, 1] 1 + ![α₀, α₁, 1] 0 * ![α₀, α₁, 1] 2 +
            ![α₀, α₁, 1] 1 * ![α₀, α₁, 1] 2) / 4 - 1) := by
  have hpos : IsPositiveGridParam ![α₀, α₁, 1] :=
    (isPositiveGridParam_vec3 α₀ α₁ 1).mpr ⟨h₀, h₁, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e hb0 hb1 hb2
    let β := ![α₀, α₁, 1] ∘ e
    change β 0 % 2 = 1 at hb0
    change β 1 % 2 = 1 at hb1
    change β 2 % 2 = 0 at hb2
    change (Combinatorics.Grid.gridGraph ![α₀, α₁, 1]).graphGenus =
      (Combinatorics.Grid.gridGraph ![β 0, β 1, β 2 - 1]).graphGenus +
        (β 0 + 1) * (β 1 + 1) / 4 - 1
    have hposβ : IsPositiveGridParam β := hpos.comp e
    have h0 : 1 ≤ β 0 := hposβ.one_le 0
    have h1 : 1 ≤ β 1 := hposβ.one_le 1
    have h2 : 1 ≤ β 2 := hposβ.one_le 2
    have hβ_eq : ![β 0, β 1, β 2] = β := by
      ext i
      fin_cases i <;> rfl
    have hiso : (Combinatorics.Grid.gridGraph ![α₀, α₁, 1]).graphGenus =
        (Combinatorics.Grid.gridGraph ![β 0, β 1, β 2]).graphGenus := by
      rw [hβ_eq]
      exact (Combinatorics.Grid.gridGraphCongr e ![α₀, α₁, 1]).graphGenus_eq.symm
    have h_one_at : β (e.symm 2) = 1 := by simp [β]
    have hone : β 0 = 1 ∨ β 1 = 1 ∨ β 2 = 1 := by
      rcases fin_three_cases (e.symm 2) with hj | hj | hj
      · exact Or.inl (hj ▸ h_one_at)
      · exact Or.inr (Or.inl (hj ▸ h_one_at))
      · exact Or.inr (Or.inr (hj ▸ h_one_at))
    have hgen := graphGenus_of_three_perm_one h0 h1 h2 hone
    have h2pos : 1 ≤ β 2 - 1 := by omega
    have hone' : β 0 = 1 ∨ β 1 = 1 ∨ β 2 - 1 = 1 := by
      rcases hone with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · omega
    have hgen' := graphGenus_of_three_perm_one h0 h1 h2pos hone'
    rw [hiso]
    rcases hone with h01 | h11 | h21
    · obtain ⟨p, hp⟩ : ∃ p : ℕ, β 1 / 2 = p := ⟨β 1 / 2, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q : ℕ, β 2 / 2 = q + 1 := ⟨β 2 / 2 - 1, by omega⟩
      have hterm : (β 0 + 1) * (β 1 + 1) / 4 = p + 1 := by rw [h01]; omega
      have hsub : (β 2 - 1) / 2 = q := by omega
      rw [hgen.1 h01, hgen'.1 h01, hp, hq, hsub, hterm]
      rw [show p * q + (p + 1) = p * (q + 1) + 1 by ring, Nat.add_sub_cancel]
    · obtain ⟨p, hp⟩ : ∃ p : ℕ, β 0 / 2 = p := ⟨β 0 / 2, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q : ℕ, β 2 / 2 = q + 1 := ⟨β 2 / 2 - 1, by omega⟩
      have hterm : (β 0 + 1) * (β 1 + 1) / 4 = p + 1 := by rw [h11]; omega
      have hsub : (β 2 - 1) / 2 = q := by omega
      rw [hgen.2.1 h11, hgen'.2.1 h11, hp, hq, hsub, hterm]
      rw [show p * q + (p + 1) = p * (q + 1) + 1 by ring, Nat.add_sub_cancel]
    · omega
  · intro e hb0 hb1 hb2
    let β := ![α₀, α₁, 1] ∘ e
    change β 0 % 2 = 1 at hb0
    change β 1 % 2 = 0 at hb1
    change β 2 % 2 = 0 at hb2
    change (Combinatorics.Grid.gridGraph ![α₀, α₁, 1]).graphGenus =
      (Combinatorics.Grid.gridGraph ![β 0, β 1 - 1, β 2 - 1]).graphGenus +
        (β 0 + 1) * (β 1 + β 2) / 4 - 1
    have hposβ : IsPositiveGridParam β := hpos.comp e
    have h0 : 1 ≤ β 0 := hposβ.one_le 0
    have h1 : 1 ≤ β 1 := hposβ.one_le 1
    have h2 : 1 ≤ β 2 := hposβ.one_le 2
    have hβ_eq : ![β 0, β 1, β 2] = β := by
      ext i
      fin_cases i <;> rfl
    have hiso : (Combinatorics.Grid.gridGraph ![α₀, α₁, 1]).graphGenus =
        (Combinatorics.Grid.gridGraph ![β 0, β 1, β 2]).graphGenus := by
      rw [hβ_eq]
      exact (Combinatorics.Grid.gridGraphCongr e ![α₀, α₁, 1]).graphGenus_eq.symm
    have h_one_at : β (e.symm 2) = 1 := by simp [β]
    have h01 : β 0 = 1 := by
      rcases fin_three_cases (e.symm 2) with hj | hj | hj
      · exact hj ▸ h_one_at
      · exfalso; have h11 : β 1 = 1 := hj ▸ h_one_at; omega
      · exfalso; have h21 : β 2 = 1 := hj ▸ h_one_at; omega
    have hgen := graphGenus_of_three_perm_one h0 h1 h2 (Or.inl h01)
    have hgen' := graphGenus_of_three_perm_one h0 (by omega : 1 ≤ β 1 - 1)
      (by omega : 1 ≤ β 2 - 1) (Or.inl h01)
    obtain ⟨p, hp⟩ : ∃ p : ℕ, β 1 / 2 = p + 1 := ⟨β 1 / 2 - 1, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, β 2 / 2 = q + 1 := ⟨β 2 / 2 - 1, by omega⟩
    have hpsub : (β 1 - 1) / 2 = p := by omega
    have hqsub : (β 2 - 1) / 2 = q := by omega
    have hterm : (β 0 + 1) * (β 1 + β 2) / 4 = p + q + 2 := by rw [h01]; omega
    rw [hiso, hgen.1 h01, hgen'.1 h01, hp, hq, hpsub, hqsub, hterm]
    rw [show p * q + (p + q + 2) = (p + 1) * (q + 1) + 1 by ring, Nat.add_sub_cancel]
  · intro heven
    have hbad := heven 2
    simp at hbad

/-- Verification of all three parity cases of `threeDimEvenGridGenusConjecture` on the family
`G(α, 2, 2)` for `1 ≤ α`. -/
theorem conjecture1_holds_on_Da_2_2 (α : ℕ) (hα : 1 ≤ α) :
    (∀ e : Fin 3 ≃ Fin 3,
      (![α, 2, 2] ∘ e) 0 % 2 = 1 → (![α, 2, 2] ∘ e) 1 % 2 = 1 →
      (![α, 2, 2] ∘ e) 2 % 2 = 0 →
        (Combinatorics.Grid.gridGraph ![α, 2, 2]).graphGenus =
          (Combinatorics.Grid.gridGraph
            ![(![α, 2, 2] ∘ e) 0, (![α, 2, 2] ∘ e) 1,
              (![α, 2, 2] ∘ e) 2 - 1]).graphGenus +
            ((![α, 2, 2] ∘ e) 0 + 1) * ((![α, 2, 2] ∘ e) 1 + 1) / 4 - 1) ∧
    (∀ e : Fin 3 ≃ Fin 3,
      (![α, 2, 2] ∘ e) 0 % 2 = 1 → (![α, 2, 2] ∘ e) 1 % 2 = 0 →
      (![α, 2, 2] ∘ e) 2 % 2 = 0 →
        (Combinatorics.Grid.gridGraph ![α, 2, 2]).graphGenus =
          (Combinatorics.Grid.gridGraph
            ![(![α, 2, 2] ∘ e) 0, (![α, 2, 2] ∘ e) 1 - 1,
              (![α, 2, 2] ∘ e) 2 - 1]).graphGenus +
            ((![α, 2, 2] ∘ e) 0 + 1) *
              ((![α, 2, 2] ∘ e) 1 + (![α, 2, 2] ∘ e) 2) / 4 - 1) ∧
    ((∀ i : Fin 3, ![α, 2, 2] i % 2 = 0) →
      (Combinatorics.Grid.gridGraph ![α, 2, 2]).graphGenus =
        (Combinatorics.Grid.gridGraph
          ![![α, 2, 2] 0 - 1, ![α, 2, 2] 1 - 1, ![α, 2, 2] 2 - 1]).graphGenus +
          (![α, 2, 2] 0 * ![α, 2, 2] 1 + ![α, 2, 2] 0 * ![α, 2, 2] 2 +
            ![α, 2, 2] 1 * ![α, 2, 2] 2) / 4 - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e hb0 hb1 _
    have he0 : e 0 = 0 := by
      rcases fin_three_cases (e 0) with h | h | h
      · exact h
      · simp [Function.comp_apply, h] at hb0
      · simp [Function.comp_apply, h] at hb0
    have he1 : e 1 = 0 := by
      rcases fin_three_cases (e 1) with h | h | h
      · exact h
      · simp [Function.comp_apply, h] at hb1
      · simp [Function.comp_apply, h] at hb1
    exact absurd (e.injective (he0.trans he1.symm)) (by decide)
  · intro e hb0 _ _
    have he0 : e 0 = 0 := by
      rcases fin_three_cases (e 0) with h | h | h
      · exact h
      · simp [Function.comp_apply, h] at hb0
      · simp [Function.comp_apply, h] at hb0
    have hb0_eq : (![α, 2, 2] ∘ e) 0 = α := by simp [Function.comp_apply, he0]
    have hcomp_two : ∀ i : Fin 3, e i ≠ 0 → (![α, 2, 2] ∘ e) i = 2 := fun i hne ↦ by
      rcases fin_three_cases (e i) with h | h | h
      · exact absurd h hne
      · simp [Function.comp_apply, h]
      · simp [Function.comp_apply, h]
    rw [hb0_eq, hcomp_two 1 (he0 ▸ e.injective.ne (by decide)),
      hcomp_two 2 (he0 ▸ e.injective.ne (by decide))]
    have hsub : ![α, 2 - 1, 2 - 1] = ![α, 1, 1] := rfl
    rw [(thm_Da22 α hα).1, hsub, Combinatorics.Grid.graphGenus_gridGraph_one_one_eq_zero α]
    omega
  · intro _
    have hsub : ![![α, 2, 2] 0 - 1, ![α, 2, 2] 1 - 1, ![α, 2, 2] 2 - 1] = ![α - 1, 1, 1] := rfl
    rw [(thm_Da22 α hα).1, hsub, Combinatorics.Grid.graphGenus_gridGraph_one_one_eq_zero (α - 1)]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega

end Da22AndConjecture1

end Papers.arxiv_2104_12270
