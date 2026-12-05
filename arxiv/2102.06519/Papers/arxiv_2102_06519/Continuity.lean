module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bivas Dinda, Santanu Kumar Ghosh, T. K.
   Samanta, "Relations on continuities and boundedness in intuitionistic fuzzy pseudo normed
   linear spaces", arXiv:2102.06519 (v1), https://arxiv.org/abs/2102.06519. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.FuzzyPseudoNorm
public import PaperLib.Order.Lattice.TriangularNorm
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Finsupp.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.NNReal.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Intuitionistic Fuzzy Continuities of Operators (Section 3)

This module formalizes Section 2 notes/counterexamples and Section 3 of Bivas Dinda,
Santanu Kumar Ghosh, and T. K. Samanta, *"Relations on continuities and boundedness in
intuitionistic fuzzy pseudo normed linear spaces"* (`arXiv:2102.06519v1`), establishing the
notions of intuitionistic fuzzy continuity (`IsIFC`), sequential intuitionistic fuzzy continuity
(`IsSequentiallyIFC`), strong intuitionistic fuzzy continuity (`IsStronglyIFC`), and weak
intuitionistic fuzzy continuity (`IsWeaklyIFC`), together with their intra-relations and
separating counterexamples.

## Main declarations

- `Papers.arxiv_2102_06519.idempotent_tNorm_eq_min`,
  `Papers.arxiv_2102_06519.idempotent_sNorm_eq_max`: idempotence characterizations of the
  minimum triangular norm and maximum triangular conorm (Note 2.3).
- `Papers.arxiv_2102_06519.exists_ifpn_nonStrict_sSup_ne_mem`: counterexample to the non-strict
  level-set reconstruction formula of Theorem 2.6 at a right-discontinuity point.
- `Papers.arxiv_2102_06519.IsIFCAt`, `Papers.arxiv_2102_06519.IsIFC` (Definition 3.1).
- `Papers.arxiv_2102_06519.IsSequentiallyIFCAt`,
  `Papers.arxiv_2102_06519.IsSequentiallyIFC` (Definition 3.2).
- `Papers.arxiv_2102_06519.isSequentiallyIFC_of_at` (Theorem 3.3).
- `Papers.arxiv_2102_06519.isSequentiallyIFC_of_isIFC`,
  `Papers.arxiv_2102_06519.isIFC_of_isSequentiallyIFC_of_nonMem_imp_mem`,
  `Papers.arxiv_2102_06519.exists_linear_sequentiallyIFC_not_isIFC` (Theorem 3.4).
- `Papers.arxiv_2102_06519.IsStronglyIFCAt`, `Papers.arxiv_2102_06519.IsStronglyIFC`
  (Definition 3.5).
- `Papers.arxiv_2102_06519.isStronglyIFC_of_at` (Theorem 3.6).
- `Papers.arxiv_2102_06519.IsWeaklyIFCAt`, `Papers.arxiv_2102_06519.IsWeaklyIFC`
  (Definition 3.7).
- `Papers.arxiv_2102_06519.isWeaklyIFC_of_at` (Theorem 3.8).
- `Papers.arxiv_2102_06519.isWeaklyIFC_of_isStronglyIFC` (Theorem 3.9).
- `Papers.arxiv_2102_06519.exists_linear_weaklyIFC_and_sequentiallyIFC_not_isStronglyIFC`
  (Examples 3.10 and 3.12, linear realization).
- `Papers.arxiv_2102_06519.isSequentiallyIFC_of_isStronglyIFC` (Theorem 3.11).
- `Papers.arxiv_2102_06519.isIFC_of_isStronglyIFC` (Corollary 3.13).

## Source correspondence

All references correspond to `main.tex` (`arXiv:2102.06519v1`):

- Note `\label{pr1}` (lines 114–116): `idempotent_tNorm_eq_min`, `idempotent_sNorm_eq_max`.
- Theorem (lines 128–138): `exists_ifpn_nonStrict_sSup_ne_mem` (counterexample to non-strict `≤ t`).
- Section 3 definitions (lines 144–154, 185–188, 204–208): `IsIFCAt`, `IsIFC`,
  `IsSequentiallyIFCAt`, `IsSequentiallyIFC`, `IsStronglyIFCAt`, `IsStronglyIFC`,
  `IsWeaklyIFCAt`, `IsWeaklyIFC`.
- Theorem (lines 156–166): `isSequentiallyIFC_of_at`.
- Theorem `\label{scc1}` (lines 168–183): `isSequentiallyIFC_of_isIFC`,
  `isIFC_of_isSequentiallyIFC_of_nonMem_imp_mem`, `exists_linear_sequentiallyIFC_not_isIFC`.
- Theorem `\label{sifc1}` (lines 190–202): `isStronglyIFC_of_at`.
- Theorem `\label{wifc2}` (lines 210–219): `isWeaklyIFC_of_at`.
- Theorem `\label{sw}` (lines 221–226): `isWeaklyIFC_of_isStronglyIFC`.
- Examples `\label{e1}` and 3.12 (lines 229–304):
  `exists_linear_weaklyIFC_and_sequentiallyIFC_not_isStronglyIFC`.
- Theorem `\label{ss}` (lines 279–289): `isSequentiallyIFC_of_isStronglyIFC`.
- Corollary `\label{scc2}` (lines 306–311): `isIFC_of_isStronglyIFC`.

## Formalization Notes

See `README.md#formalization-notes` for full details on:
1. Theorem 2.6 non-strict `≤ t` vs strict `< t` (`exists_ifpn_nonStrict_sSup_ne_mem`).
2. Definition 3.2 index typo (`lim_{t → ∞}` vs `∀ t > 0, lim_{n → ∞}`).
3. Theorem 3.4 converse (`exists_linear_sequentiallyIFC_not_isIFC` on `ℕ →₀ ℝ`).
4. Examples 3.10 and 3.12 non-linear map `x ↦ x^3 / (1 + x)` vs genuine linear counterexample
   `id : (ℝ, μ_√, ν_√) → (ℝ, μ_|·|, ν_|·|)`.
-/

public section

namespace Papers.arxiv_2102_06519

open Filter IntuitionisticFuzzyPseudoNorm
open scoped Topology

section NoteTwoThree

/-- Any idempotent triangular norm on `[0, 1]` acts pointwise as `min` (Note 2.3). -/
theorem idempotent_tNorm_eq_min (T : TNorm) (hidem : ∀ a : unitInterval, T a a = a)
    (a b : unitInterval) :
    T a b = min a b := by
  apply le_antisymm
  · rw [le_min_iff]
    exact ⟨(T.mono_right a (unitInterval.le_one b)).trans_eq (T.one_right a),
      (T.mono_left b (unitInterval.le_one a)).trans_eq (T.one_left b)⟩
  · rcases le_total a b with hab | hba
    · rw [min_eq_left hab]
      simpa [hidem a] using T.mono_right a hab
    · rw [min_eq_right hba]
      simpa [hidem b] using T.mono_left b hba

/-- Any idempotent triangular conorm on `[0, 1]` acts pointwise as `max` (Note 2.3). -/
theorem idempotent_sNorm_eq_max (S : SNorm) (hidem : ∀ a : unitInterval, S a a = a)
    (a b : unitInterval) :
    S a b = max a b := by
  apply le_antisymm
  · rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      simpa [hidem b] using S.mono_left b hab
    · rw [max_eq_left hba]
      simpa [hidem a] using S.mono_right a hba
  · exact S.max_le a b

end NoteTwoThree

section Definitions

variable {𝕜 : Type*} {X : Type*} {Y : Type*}
  [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]

/-- Intuitionistic fuzzy continuity (IFC) of a mapping `T : X → Y` at a point `x₀ : X`
(Definition 3.1). -/
def IsIFCAt (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X) (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y)
    (T : X → Y) (x₀ : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
    ∃ δ : ℝ, 0 < δ ∧ ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∀ x : X,
      (1 - β < N₁.mem (x - x₀) δ → 1 - α < N₂.mem (T x - T x₀) ε) ∧
      (N₁.nonMem (x - x₀) δ < β → N₂.nonMem (T x - T x₀) ε < α)

/-- Intuitionistic fuzzy continuity (IFC) of `T : X → Y` everywhere on `X`. -/
def IsIFC (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X) (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y)
    (T : X → Y) : Prop :=
  ∀ x₀ : X, IsIFCAt N₁ N₂ T x₀

/-- Sequential intuitionistic fuzzy continuity of `T : X → Y` at `x₀ : X` (Definition 3.2):
every sequence converging to `x₀` in `(X, N₁)` maps to a sequence converging to `T x₀` in
`(Y, N₂)`. -/
def IsSequentiallyIFCAt (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) (x₀ : X) : Prop :=
  ∀ u : ℕ → X, IFPNTendsto N₁ u x₀ → IFPNTendsto N₂ (fun n ↦ T (u n)) (T x₀)

/-- Sequential intuitionistic fuzzy continuity of `T : X → Y` everywhere on `X`. -/
def IsSequentiallyIFC (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) : Prop :=
  ∀ x₀ : X, IsSequentiallyIFCAt N₁ N₂ T x₀

/-- Strong intuitionistic fuzzy continuity of `T : X → Y` at `x₀ : X` (Definition 3.5). -/
def IsStronglyIFCAt (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) (x₀ : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X,
    N₁.mem (x - x₀) δ ≤ N₂.mem (T x - T x₀) ε ∧
    N₂.nonMem (T x - T x₀) ε ≤ N₁.nonMem (x - x₀) δ

/-- Strong intuitionistic fuzzy continuity of `T : X → Y` everywhere on `X`. -/
def IsStronglyIFC (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) : Prop :=
  ∀ x₀ : X, IsStronglyIFCAt N₁ N₂ T x₀

/-- Weak intuitionistic fuzzy continuity of `T : X → Y` at `x₀ : X` (Definition 3.7). -/
def IsWeaklyIFCAt (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) (x₀ : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧ ∀ x : X,
    (α ≤ N₁.mem (x - x₀) δ → α ≤ N₂.mem (T x - T x₀) ε) ∧
    (N₁.nonMem (x - x₀) δ ≤ α → N₂.nonMem (T x - T x₀) ε ≤ α)

/-- Weak intuitionistic fuzzy continuity of `T : X → Y` everywhere on `X`. -/
def IsWeaklyIFC (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) : Prop :=
  ∀ x₀ : X, IsWeaklyIFCAt N₁ N₂ T x₀

@[simp]
lemma isIFCAt_iff (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) (x₀ : X) :
    IsIFCAt N₁ N₂ T x₀ ↔
      ∀ ε : ℝ, 0 < ε → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ∃ δ : ℝ, 0 < δ ∧ ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∀ x : X,
          (1 - β < N₁.mem (x - x₀) δ → 1 - α < N₂.mem (T x - T x₀) ε) ∧
          (N₁.nonMem (x - x₀) δ < β → N₂.nonMem (T x - T x₀) ε < α) :=
  Iff.rfl

@[simp]
lemma isIFC_iff (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) :
    IsIFC N₁ N₂ T ↔ ∀ x₀ : X, IsIFCAt N₁ N₂ T x₀ :=
  Iff.rfl

@[simp]
lemma isSequentiallyIFCAt_iff (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) (x₀ : X) :
    IsSequentiallyIFCAt N₁ N₂ T x₀ ↔
      ∀ u : ℕ → X, IFPNTendsto N₁ u x₀ → IFPNTendsto N₂ (fun n ↦ T (u n)) (T x₀) :=
  Iff.rfl

@[simp]
lemma isSequentiallyIFC_iff (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) :
    IsSequentiallyIFC N₁ N₂ T ↔ ∀ x₀ : X, IsSequentiallyIFCAt N₁ N₂ T x₀ :=
  Iff.rfl

@[simp]
lemma isStronglyIFCAt_iff (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) (x₀ : X) :
    IsStronglyIFCAt N₁ N₂ T x₀ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : X,
        N₁.mem (x - x₀) δ ≤ N₂.mem (T x - T x₀) ε ∧
        N₂.nonMem (T x - T x₀) ε ≤ N₁.nonMem (x - x₀) δ :=
  Iff.rfl

@[simp]
lemma isStronglyIFC_iff (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) :
    IsStronglyIFC N₁ N₂ T ↔ ∀ x₀ : X, IsStronglyIFCAt N₁ N₂ T x₀ :=
  Iff.rfl

@[simp]
lemma isWeaklyIFCAt_iff (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) (x₀ : X) :
    IsWeaklyIFCAt N₁ N₂ T x₀ ↔
      ∀ ε : ℝ, 0 < ε → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧ ∀ x : X,
        (α ≤ N₁.mem (x - x₀) δ → α ≤ N₂.mem (T x - T x₀) ε) ∧
        (N₁.nonMem (x - x₀) δ ≤ α → N₂.nonMem (T x - T x₀) ε ≤ α) :=
  Iff.rfl

@[simp]
lemma isWeaklyIFC_iff (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y) :
    IsWeaklyIFC N₁ N₂ T ↔ ∀ x₀ : X, IsWeaklyIFCAt N₁ N₂ T x₀ :=
  Iff.rfl

end Definitions

section LinearContinuityRelations

variable {𝕜 : Type*} {X : Type*} {Y : Type*}
  [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]

/-- A linear operator that is sequentially IFC at one point `a₀ : X` is sequentially IFC on `X`
(Theorem 3.3). -/
theorem isSequentiallyIFC_of_at (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X →ₗ[𝕜] Y) {a₀ : X}
    (hT : IsSequentiallyIFCAt N₁ N₂ T a₀) :
    IsSequentiallyIFC N₁ N₂ T := by
  intro a u hu
  have hu' : IFPNTendsto N₁ (fun n ↦ u n - a + a₀) a₀ := by
    rw [ifpnTendsto_iff] at hu ⊢
    intro t ht
    simpa [sub_add_cancel] using hu t ht
  have hTu' := hT (fun n ↦ u n - a + a₀) hu'
  rw [ifpnTendsto_iff] at hTu' ⊢
  intro t ht
  have hlin : ∀ n, T (u n - a + a₀) - T a₀ = T (u n) - T a := by
    intro n
    rw [map_add, map_sub]
    abel
  simpa [hlin] using hTu' t ht

/-- Every IFC mapping is sequentially IFC (Theorem 3.4, forward direction). -/
theorem isSequentiallyIFC_of_isIFC (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y)
    (hT : IsIFC N₁ N₂ T) :
    IsSequentiallyIFC N₁ N₂ T := by
  intro a₀ u hu
  rw [ifpnTendsto_iff] at hu ⊢
  intro ε hε
  constructor
  · rw [Metric.tendsto_atTop]
    intro η hη
    set α := min (1 / 2 : ℝ) (η / 2)
    have hα0 : 0 < α := lt_min (by norm_num) (half_pos hη)
    have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨δ, hδ, β, hβ, himp⟩ := hT a₀ ε hε α ⟨hα0, hα1⟩
    have hev := (hu δ hδ).1.eventually (Ioi_mem_nhds (sub_lt_self 1 hβ.1))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmem_gt : 1 - α < N₂.mem (T (u n) - T a₀) ε := (himp (u n)).1 (hN n hn)
    have hmem_le : N₂.mem (T (u n) - T a₀) ε ≤ 1 := N₂.mem_le_one _ ε
    have hα_le : α ≤ η / 2 := min_le_right _ _
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hmem_le)]
    linarith
  · rw [Metric.tendsto_atTop]
    intro η hη
    set α := min (1 / 2 : ℝ) (η / 2)
    have hα0 : 0 < α := lt_min (by norm_num) (half_pos hη)
    have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨δ, hδ, β, hβ, himp⟩ := hT a₀ ε hε α ⟨hα0, hα1⟩
    have hev := (hu δ hδ).2.eventually (Iio_mem_nhds hβ.1)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnon_lt : N₂.nonMem (T (u n) - T a₀) ε < α := (himp (u n)).2 (hN n hn)
    have hnon_nn : 0 ≤ N₂.nonMem (T (u n) - T a₀) ε := N₂.nonMem_nonneg _ ε
    have hα_le : α ≤ η / 2 := min_le_right _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon_nn]
    linarith

/-- Repaired converse of Theorem 3.4: if sequential `N₁.nonMem`-convergence to `0` implies
`N₁.mem`-convergence to `1` (as holds when `μ₁ + ν₁ = 1` or when `μ₁, ν₁` induce comparable
topologies), then sequential IFC implies IFC. -/
theorem isIFC_of_isSequentiallyIFC_of_nonMem_imp_mem
    (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X) (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y)
    (T : X → Y)
    (hcompat : ∀ u : ℕ → X,
      (∀ t : ℝ, 0 < t → Tendsto (fun n ↦ N₁.nonMem (u n) t) atTop (nhds 0)) →
      (∀ t : ℝ, 0 < t → Tendsto (fun n ↦ N₁.mem (u n) t) atTop (nhds 1)))
    (hseq : IsSequentiallyIFC N₁ N₂ T) :
    IsIFC N₁ N₂ T := by
  intro a₀ ε hε α hα
  by_contra hnot
  push Not at hnot
  have hchoice : ∀ n : ℕ, ∃ b : X,
      (1 - (1 / ((n : ℝ) + 2)) < N₁.mem (b - a₀) (1 / ((n : ℝ) + 2)) ∧
        N₂.mem (T b - T a₀) ε ≤ 1 - α) ∨
      (N₁.nonMem (b - a₀) (1 / ((n : ℝ) + 2)) < 1 / ((n : ℝ) + 2) ∧
        α ≤ N₂.nonMem (T b - T a₀) ε) := by
    intro n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hβ0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hβ1 : (1 / ((n : ℝ) + 2) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨b, hb⟩ := hnot (1 / ((n : ℝ) + 2)) hδ (1 / ((n : ℝ) + 2)) ⟨hβ0, hβ1⟩
    by_cases h1 : 1 - 1 / ((n : ℝ) + 2) < N₁.mem (b - a₀) (1 / ((n : ℝ) + 2))
    · by_cases h2 : 1 - α < N₂.mem (T b - T a₀) ε
      · obtain ⟨h3, h4⟩ := hb (fun _ ↦ h2)
        exact ⟨b, Or.inr ⟨h3, h4⟩⟩
      · push Not at h2
        exact ⟨b, Or.inl ⟨h1, h2⟩⟩
    · obtain ⟨h3, h4⟩ := hb (fun h ↦ absurd h h1)
      exact ⟨b, Or.inr ⟨h3, h4⟩⟩
  choose b hb using hchoice
  have hu_tendsto : IFPNTendsto N₁ b a₀ := by
    suffices hnon : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ N₁.nonMem (b n - a₀) t) atTop (nhds 0) by
      rw [ifpnTendsto_iff]
      intro t ht
      exact ⟨by simpa [sub_self] using hcompat (fun n ↦ b n - a₀) hnon t ht, hnon t ht⟩
    intro t ht
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N₁_nat, hN₁⟩ := exists_nat_gt (1 / t)
    obtain ⟨N₂_nat, hN₂⟩ := exists_nat_gt (1 / η)
    refine ⟨max N₁_nat N₂_nat, fun n hn ↦ ?_⟩
    have hn1 : (N₁_nat : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left _ _).trans hn)
    have hn2 : (N₂_nat : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
    have hδ_le_t : 1 / ((n : ℝ) + 2) ≤ t := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 < (n : ℝ) * t := (div_lt_iff₀ ht).mp (hN₁.trans_le hn1)
      nlinarith
    have hδ_lt_η : 1 / ((n : ℝ) + 2) < η := by
      rw [div_lt_iff₀ (by positivity)]
      have : 1 < (n : ℝ) * η := (div_lt_iff₀ hη).mp (hN₂.trans_le hn2)
      nlinarith
    have hnon_lt : N₁.nonMem (b n - a₀) t < 1 / ((n : ℝ) + 2) := by
      rcases hb n with ⟨hmem, _⟩ | ⟨hnon, _⟩
      · have hle1 := N₁.mem_add_nonMem_le_one (b n - a₀) (1 / ((n : ℝ) + 2))
        have hant := N₁.nonMem_antitone (b n - a₀) hδ_le_t
        linarith
      · exact (N₁.nonMem_antitone (b n - a₀) hδ_le_t).trans_lt hnon
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (N₁.nonMem_nonneg _ t)]
    exact hnon_lt.trans hδ_lt_η
  have hTb := hseq a₀ b hu_tendsto
  rw [ifpnTendsto_iff] at hTb
  have hev1 := (hTb ε hε).1.eventually (Ioi_mem_nhds (sub_lt_self 1 hα.1))
  have hev2 := (hTb ε hε).2.eventually (Iio_mem_nhds hα.1)
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  rcases hb n with ⟨_, hbad1⟩ | ⟨_, hbad2⟩
  · linarith
  · linarith

/-- A linear operator that is strongly IFC at one point `a₀ : X` is strongly IFC on `X`
(Theorem 3.6). -/
theorem isStronglyIFC_of_at (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X →ₗ[𝕜] Y) {a₀ : X}
    (hT : IsStronglyIFCAt N₁ N₂ T a₀) :
    IsStronglyIFC N₁ N₂ T := by
  intro b ε hε
  obtain ⟨δ, hδ, hstep⟩ := hT ε hε
  refine ⟨δ, hδ, fun a ↦ ?_⟩
  have h1 := (hstep (a + a₀ - b)).1
  have h2 := (hstep (a + a₀ - b)).2
  have hdom : a + a₀ - b - a₀ = a - b := by abel
  have hcod : T (a + a₀ - b) - T a₀ = T a - T b := by
    rw [map_sub, map_add]
    abel
  rw [hdom, hcod] at h1 h2
  exact ⟨h1, h2⟩

/-- A linear operator that is weakly IFC at one point `a₀ : X` is weakly IFC on `X`
(Theorem 3.8). -/
theorem isWeaklyIFC_of_at (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X →ₗ[𝕜] Y) {a₀ : X}
    (hT : IsWeaklyIFCAt N₁ N₂ T a₀) :
    IsWeaklyIFC N₁ N₂ T := by
  intro b ε hε α hα
  obtain ⟨δ, hδ, hstep⟩ := hT ε hε α hα
  refine ⟨δ, hδ, fun a ↦ ?_⟩
  have h1 := (hstep (a + a₀ - b)).1
  have h2 := (hstep (a + a₀ - b)).2
  have hdom : a + a₀ - b - a₀ = a - b := by abel
  have hcod : T (a + a₀ - b) - T a₀ = T a - T b := by
    rw [map_sub, map_add]
    abel
  rw [hdom, hcod] at h1 h2
  exact ⟨h1, h2⟩

/-- Every strongly IFC mapping is weakly IFC (Theorem 3.9). -/
theorem isWeaklyIFC_of_isStronglyIFC (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y)
    (hT : IsStronglyIFC N₁ N₂ T) :
    IsWeaklyIFC N₁ N₂ T := by
  intro x₀ ε hε α _
  obtain ⟨δ, hδ, hstep⟩ := hT x₀ ε hε
  refine ⟨δ, hδ, fun x ↦ ?_⟩
  exact ⟨fun hα ↦ hα.trans (hstep x).1, fun hα ↦ (hstep x).2.trans hα⟩

/-- Every strongly IFC mapping is sequentially IFC (Theorem 3.11). -/
theorem isSequentiallyIFC_of_isStronglyIFC (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y)
    (hT : IsStronglyIFC N₁ N₂ T) :
    IsSequentiallyIFC N₁ N₂ T := by
  intro a₀ u hu
  rw [ifpnTendsto_iff] at hu ⊢
  intro ε hε
  obtain ⟨δ, hδ, hstep⟩ := hT a₀ ε hε
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hu δ hδ).1 tendsto_const_nhds ?_ ?_
    · intro n
      exact (hstep (u n)).1
    · intro n
      exact N₂.mem_le_one _ ε
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hu δ hδ).2 ?_ ?_
    · intro n
      exact N₂.nonMem_nonneg _ ε
    · intro n
      exact (hstep (u n)).2

/-- Every strongly IFC mapping is IFC (Corollary 3.13, proved directly). -/
theorem isIFC_of_isStronglyIFC (N₁ : IntuitionisticFuzzyPseudoNorm 𝕜 X)
    (N₂ : IntuitionisticFuzzyPseudoNorm 𝕜 Y) (T : X → Y)
    (hT : IsStronglyIFC N₁ N₂ T) :
    IsIFC N₁ N₂ T := by
  intro x₀ ε hε α hα
  obtain ⟨δ, hδ, hstep⟩ := hT x₀ ε hε
  refine ⟨δ, hδ, α, hα, fun x ↦ ?_⟩
  exact ⟨fun h ↦ h.trans_le (hstep x).1, fun h ↦ (hstep x).2.trans_lt h⟩

end LinearContinuityRelations

section Counterexamples

private noncomputable def l1FinsuppPseudoNorm : PseudoNorm ℝ (ℕ →₀ ℝ) where
  toFun x := x.sum fun _ r ↦ |r|
  nonneg' x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  eq_zero_iff' x := by
    rw [Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
    constructor
    · intro h
      ext i
      by_cases hi : i ∈ x.support
      · exact abs_eq_zero.mp (h i hi)
      · exact Finsupp.notMem_support_iff.mp hi
    · rintro rfl i hi
      simp at hi
  smul_le' c x hc := by
    simp only [Finsupp.sum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i ∈ (c • x).support, |c * x i| ≤ ∑ i ∈ x.support, |c * x i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finsupp.support_smul (b := c) (g := x))
          fun _ _ _ ↦ abs_nonneg _
      _ ≤ ∑ i ∈ x.support, |x i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, Real.norm_eq_abs] at *
        exact mul_le_of_le_one_left (abs_nonneg _) hc
  add_le' x y := by
    simp only [Finsupp.sum]
    have hx : (x + y).support ⊆ x.support ∪ y.support := Finsupp.support_add
    have hsum1 : ∑ i ∈ (x + y).support, |(x + y) i| =
        ∑ i ∈ x.support ∪ y.support, |(x + y) i| :=
      Finset.sum_subset hx fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]
    have hsum2 : ∑ i ∈ x.support, |x i| = ∑ i ∈ x.support ∪ y.support, |x i| :=
      Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]
    have hsum3 : ∑ i ∈ y.support, |y i| = ∑ i ∈ x.support ∪ y.support, |y i| :=
      Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]
    rw [hsum1, hsum2, hsum3, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Finsupp.coe_add, Pi.add_apply]
    exact abs_add_le _ _

private noncomputable def linftyFinsuppPseudoNorm : PseudoNorm ℝ (ℕ →₀ ℝ) where
  toFun x := (x.support.sup (fun i ↦ ‖x i‖₊) : NNReal)
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero_iff' x := by
    rw [NNReal.coe_eq_zero, ← bot_eq_zero, Finset.sup_eq_bot_iff, bot_eq_zero]
    constructor
    · intro h
      ext i
      by_cases hi : i ∈ x.support
      · exact norm_eq_zero.mp (congrArg NNReal.toReal (h i hi))
      · exact Finsupp.notMem_support_iff.mp hi
    · rintro rfl i hi
      simp at hi
  smul_le' c x hc := by
    rw [NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _
    have h1 : ‖(c • x) i‖₊ ≤ ‖x i‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hc
    by_cases hxi : x i = 0
    · simp [hxi]
    · exact h1.trans (Finset.le_sup (f := fun j ↦ ‖x j‖₊) (Finsupp.mem_support_iff.mpr hxi))
  add_le' x y := by
    have hle : (x + y).support.sup (fun i ↦ ‖(x + y) i‖₊) ≤
        x.support.sup (fun i ↦ ‖x i‖₊) + y.support.sup (fun i ↦ ‖y i‖₊) := by
      rw [Finset.sup_le_iff]
      intro i _
      have htri : ‖(x + y) i‖₊ ≤ ‖x i‖₊ + ‖y i‖₊ := nnNorm_add_le (x i) (y i)
      have hx : ‖x i‖₊ ≤ x.support.sup (fun j ↦ ‖x j‖₊) := by
        by_cases hxi : x i = 0
        · simp [hxi]
        · exact Finset.le_sup (f := fun j ↦ ‖x j‖₊) (Finsupp.mem_support_iff.mpr hxi)
      have hy : ‖y i‖₊ ≤ y.support.sup (fun j ↦ ‖y j‖₊) := by
        by_cases hyi : y i = 0
        · simp [hyi]
        · exact Finset.le_sup (f := fun j ↦ ‖y j‖₊) (Finsupp.mem_support_iff.mpr hyi)
      exact htri.trans (add_le_add hx hy)
    exact_mod_cast hle

private lemma linftyFinsuppPseudoNorm_apply (x : ℕ →₀ ℝ) :
    linftyFinsuppPseudoNorm x = (x.support.sup (fun i ↦ ‖x i‖₊) : NNReal) := rfl

private lemma linfty_le_l1_finsupp (x : ℕ →₀ ℝ) :
    linftyFinsuppPseudoNorm x ≤ l1FinsuppPseudoNorm x := by
  rw [linftyFinsuppPseudoNorm_apply]
  simp only [l1FinsuppPseudoNorm, PseudoNorm.coe_mk, Finsupp.sum]
  have hsup : x.support.sup (fun i ↦ ‖x i‖₊) ≤ ∑ i ∈ x.support, ‖x i‖₊ := by
    rw [Finset.sup_le_iff]
    intro i hi
    exact Finset.single_le_sum (f := fun j ↦ ‖x j‖₊) (fun _ _ ↦ zero_le) hi
  have hcast : ((x.support.sup (fun i ↦ ‖x i‖₊) : NNReal) : ℝ) ≤
      ∑ i ∈ x.support, (‖x i‖₊ : ℝ) := by
    exact_mod_cast hsup
  simpa [coe_nnNorm, Real.norm_eq_abs] using hcast

/-- Counterexample to the unconditioned converse of Theorem 3.4: on `ℕ →₀ ℝ`, the identity
linear operator from `ofPseudoNormPair ℓ¹ ℓ∞` to `ofPseudoNorm ℓ¹` is sequentially IFC, yet
not IFC. -/
theorem exists_linear_sequentiallyIFC_not_isIFC :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X)
      (N₁ N₂ : IntuitionisticFuzzyPseudoNorm ℝ X) (T : X →ₗ[ℝ] X),
      IsSequentiallyIFC N₁ N₂ T ∧ ¬ IsIFC N₁ N₂ T := by
  let N₁ := IntuitionisticFuzzyPseudoNorm.ofPseudoNormPair
    l1FinsuppPseudoNorm linftyFinsuppPseudoNorm linfty_le_l1_finsupp
  let N₂ := IntuitionisticFuzzyPseudoNorm.ofPseudoNorm l1FinsuppPseudoNorm
  refine ⟨ℕ →₀ ℝ, inferInstance, inferInstance, N₁, N₂, LinearMap.id, ?_, ?_⟩
  · intro x₀ u hu
    rw [ifpnTendsto_iff] at hu ⊢
    intro t ht
    have hmem1 := (hu t ht).1
    refine ⟨?_, ?_⟩
    · simpa [N₁, N₂, ht] using hmem1
    · have h1 : Tendsto (fun n ↦ 1 - N₁.mem (u n - x₀) t) atTop (nhds (1 - 1)) :=
        tendsto_const_nhds.sub hmem1
      rw [sub_self] at h1
      refine h1.congr' ?_
      filter_upwards with n
      simp only [N₁, N₂, LinearMap.id_coe, id_eq,
        IntuitionisticFuzzyPseudoNorm.mem_ofPseudoNormPair_of_pos _ _ _ _ ht,
        IntuitionisticFuzzyPseudoNorm.nonMem_ofPseudoNorm_of_pos _ _ ht]
      have hden : t + l1FinsuppPseudoNorm (u n - x₀) ≠ 0 := by
        linarith [l1FinsuppPseudoNorm.nonneg (u n - x₀)]
      field_simp
      ring
  · intro hifc
    obtain ⟨δ, hδ, β, hβ, himp⟩ :=
      hifc 0 1 zero_lt_one (1 / 2) ⟨by norm_num, by norm_num⟩
    have h1b : 0 < 1 - β := sub_pos.mpr hβ.2
    have hnum : 0 < β * δ := mul_pos hβ.1 hδ
    have hden_pos : 0 < 2 * (1 - β) := by positivity
    set r : ℝ := β * δ / (2 * (1 - β))
    have hr_pos : 0 < r := div_pos hnum hden_pos
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / r)
    set x : ℕ →₀ ℝ := Finsupp.onFinset (Finset.range (k + 1))
      (fun i ↦ if i ∈ Finset.range (k + 1) then r else 0)
      (fun i hi ↦ by
        by_contra hnot
        simp [hnot] at hi)
    have hx_eval : ∀ j : ℕ, x j = if j ∈ Finset.range (k + 1) then r else 0 :=
      fun j ↦ Finsupp.onFinset_apply
    have hlinf : linftyFinsuppPseudoNorm x ≤ r := by
      rw [linftyFinsuppPseudoNorm_apply]
      have hnn : x.support.sup (fun i ↦ ‖x i‖₊) ≤ Real.toNNReal r := by
        rw [Finset.sup_le_iff]
        intro i _
        rw [← NNReal.coe_le_coe, coe_nnNorm, hx_eval i, Real.norm_eq_abs,
          Real.coe_toNNReal r (le_of_lt hr_pos)]
        split_ifs
        · exact le_of_eq (abs_of_pos hr_pos)
        · simp [le_of_lt hr_pos]
      have hcast : ((x.support.sup (fun i ↦ ‖x i‖₊) : NNReal) : ℝ) ≤ (Real.toNNReal r : ℝ) := by
        exact_mod_cast hnn
      simpa [Real.coe_toNNReal r (le_of_lt hr_pos)] using hcast
    have hl1 : 1 ≤ l1FinsuppPseudoNorm x := by
      simp only [l1FinsuppPseudoNorm, PseudoNorm.coe_mk, Finsupp.sum]
      have hsub : Finset.range (k + 1) ⊆ x.support := by
        intro i hi
        rw [Finsupp.mem_support_iff, hx_eval i, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        exact ne_of_gt hr_pos
      have hsum_eq : ∑ i ∈ Finset.range (k + 1), |x i| = ((k : ℝ) + 1) * r := by
        have hterm : ∀ i ∈ Finset.range (k + 1), |x i| = r := by
          intro i hi
          rw [hx_eval i, ite_eq_left_iff.mpr fun h ↦ absurd hi h, abs_of_pos hr_pos]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
      have hle_sum : ∑ i ∈ Finset.range (k + 1), |x i| ≤ ∑ i ∈ x.support, |x i| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
      have hkr : 1 ≤ ((k : ℝ) + 1) * r := by
        have : 1 < (k : ℝ) * r := (div_lt_iff₀ hr_pos).mp hk
        nlinarith
      linarith
    have hnon1 : N₁.nonMem (x - 0) δ < β := by
      rw [sub_zero]
      simp only [N₁, IntuitionisticFuzzyPseudoNorm.nonMem_ofPseudoNormPair_of_pos _ _ _ _ hδ]
      rw [div_lt_iff₀ (by linarith [linftyFinsuppPseudoNorm.nonneg x])]
      have hr_eq : r * (1 - β) = β * δ / 2 := by
        dsimp [r]
        field_simp
      nlinarith
    have hnon2 : N₂.nonMem (LinearMap.id x - LinearMap.id 0) 1 < 1 / 2 :=
      (himp x).2 hnon1
    simp only [LinearMap.id_coe, id_eq, sub_zero, N₂,
      IntuitionisticFuzzyPseudoNorm.nonMem_ofPseudoNorm_of_pos _ _ zero_lt_one] at hnon2
    rw [div_lt_iff₀ (by linarith [l1FinsuppPseudoNorm.nonneg x])] at hnon2
    linarith

/-- Genuine linear counterexample separating weak IFC and sequential IFC from strong IFC
(repairing the non-linear map `x ↦ x^3 / (1 + x)` in Examples 3.10 and 3.12): the identity
linear operator from `(ℝ, ofPseudoNorm (√|·|))` to `(ℝ, ofPseudoNorm |·|)` is both weakly IFC
and sequentially IFC, yet not strongly IFC. -/
theorem exists_linear_weaklyIFC_and_sequentiallyIFC_not_isStronglyIFC :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X)
      (N₁ N₂ : IntuitionisticFuzzyPseudoNorm ℝ X) (T : X →ₗ[ℝ] X),
      IsWeaklyIFC N₁ N₂ T ∧ IsSequentiallyIFC N₁ N₂ T ∧ ¬ IsStronglyIFC N₁ N₂ T := by
  let p₂ : PseudoNorm ℝ ℝ := PseudoNorm.ofNorm ℝ ℝ
  let p₁ : PseudoNorm ℝ ℝ := p₂.sqrt
  let N₁ := IntuitionisticFuzzyPseudoNorm.ofPseudoNorm p₁
  let N₂ := IntuitionisticFuzzyPseudoNorm.ofPseudoNorm p₂
  refine ⟨ℝ, inferInstance, inferInstance, N₁, N₂, LinearMap.id, ?_, ?_, ?_⟩
  · intro x₀ ε hε α hα
    have h1a : 0 < 1 - α := sub_pos.mpr hα.2
    have hq1 : 0 < α / (1 - α) * ε := mul_pos (div_pos hα.1 h1a) hε
    have hq2 : 0 < (1 - α) / α * ε := mul_pos (div_pos h1a hα.1) hε
    set δ := min (Real.sqrt (α / (1 - α) * ε)) (Real.sqrt ((1 - α) / α * ε))
    have hδ : 0 < δ := lt_min (Real.sqrt_pos.mpr hq1) (Real.sqrt_pos.mpr hq2)
    refine ⟨δ, hδ, fun x ↦ ?_⟩
    simp only [LinearMap.id_coe, id_eq, N₁, N₂,
      IntuitionisticFuzzyPseudoNorm.mem_ofPseudoNorm_of_pos _ _ hδ,
      IntuitionisticFuzzyPseudoNorm.mem_ofPseudoNorm_of_pos _ _ hε,
      IntuitionisticFuzzyPseudoNorm.nonMem_ofPseudoNorm_of_pos _ _ hδ,
      IntuitionisticFuzzyPseudoNorm.nonMem_ofPseudoNorm_of_pos _ _ hε,
      p₁, p₂, PseudoNorm.sqrt_apply, PseudoNorm.ofNorm_apply, Real.norm_eq_abs]
    constructor
    · intro hle
      rw [le_div_iff₀ (by positivity)] at hle ⊢
      have hsqrt_le : Real.sqrt |x - x₀| ≤ (1 - α) / α * δ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hα.1]
        nlinarith
      have hδ_le : δ ≤ Real.sqrt (α / (1 - α) * ε) := min_le_left _ _
      have hsq : |x - x₀| ≤ ((1 - α) / α) ^ 2 * δ ^ 2 := by
        calc
          |x - x₀| = (Real.sqrt |x - x₀|) ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
          _ ≤ ((1 - α) / α * δ) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
          _ = ((1 - α) / α) ^ 2 * δ ^ 2 := by ring
      have hδsq : δ ^ 2 ≤ α / (1 - α) * ε := by
        calc
          δ ^ 2 ≤ (Real.sqrt (α / (1 - α) * ε)) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hδ) hδ_le 2
          _ = α / (1 - α) * ε := Real.sq_sqrt (le_of_lt hq1)
      have habs : |x - x₀| ≤ (1 - α) * ε / α := by
        calc
          |x - x₀| ≤ ((1 - α) / α) ^ 2 * δ ^ 2 := hsq
          _ ≤ ((1 - α) / α) ^ 2 * (α / (1 - α) * ε) :=
            mul_le_mul_of_nonneg_left hδsq (sq_nonneg _)
          _ = (1 - α) * ε / α := by
            field_simp [ne_of_gt hα.1, ne_of_gt h1a]
      have hmul : α * |x - x₀| ≤ (1 - α) * ε := by
        have := (le_div_iff₀ hα.1).mp habs
        linarith
      linarith
    · intro hle
      rw [div_le_iff₀ (by positivity)] at hle ⊢
      have hsqrt_le : Real.sqrt |x - x₀| ≤ α / (1 - α) * δ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1a]
        nlinarith
      have hδ_le : δ ≤ Real.sqrt ((1 - α) / α * ε) := min_le_right _ _
      have hsq : |x - x₀| ≤ (α / (1 - α)) ^ 2 * δ ^ 2 := by
        calc
          |x - x₀| = (Real.sqrt |x - x₀|) ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
          _ ≤ (α / (1 - α) * δ) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
          _ = (α / (1 - α)) ^ 2 * δ ^ 2 := by ring
      have hδsq : δ ^ 2 ≤ (1 - α) / α * ε := by
        calc
          δ ^ 2 ≤ (Real.sqrt ((1 - α) / α * ε)) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hδ) hδ_le 2
          _ = (1 - α) / α * ε := Real.sq_sqrt (le_of_lt hq2)
      have habs : |x - x₀| ≤ α * ε / (1 - α) := by
        calc
          |x - x₀| ≤ (α / (1 - α)) ^ 2 * δ ^ 2 := hsq
          _ ≤ (α / (1 - α)) ^ 2 * ((1 - α) / α * ε) :=
            mul_le_mul_of_nonneg_left hδsq (sq_nonneg _)
          _ = α * ε / (1 - α) := by
            field_simp [ne_of_gt hα.1, ne_of_gt h1a]
      have hmul : (1 - α) * |x - x₀| ≤ α * ε := by
        have := (le_div_iff₀ h1a).mp habs
        linarith
      linarith
  · intro x₀ u hu
    rw [ifpnTendsto_iff] at hu ⊢
    intro t ht
    have hnon1 := (hu 1 zero_lt_one).2
    simp only [N₁, IntuitionisticFuzzyPseudoNorm.nonMem_ofPseudoNorm_of_pos _ _ zero_lt_one,
      p₁, p₂, PseudoNorm.sqrt_apply, PseudoNorm.ofNorm_apply, Real.norm_eq_abs] at hnon1
    have hsqrt_tendsto : Tendsto (fun n ↦ Real.sqrt |u n - x₀|) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at hnon1 ⊢
      intro η hη
      obtain ⟨N, hN⟩ := hnon1 (η / (1 + η)) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt ⊢
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
      nlinarith [Real.sqrt_nonneg |u n - x₀|]
    have habs_tendsto : Tendsto (fun n ↦ |u n - x₀|) atTop (nhds 0) := by
      have hsq : Tendsto (fun n ↦ (Real.sqrt |u n - x₀|) ^ 2) atTop (nhds (0 ^ 2)) :=
        hsqrt_tendsto.pow 2
      simpa [Real.sq_sqrt (abs_nonneg _)] using hsq
    have hden_tendsto : Tendsto (fun n ↦ t + |u n - x₀|) atTop (nhds (t + 0)) :=
      tendsto_const_nhds.add habs_tendsto
    rw [add_zero] at hden_tendsto
    refine ⟨?_, ?_⟩
    · simp only [LinearMap.id_coe, id_eq, N₂,
        IntuitionisticFuzzyPseudoNorm.mem_ofPseudoNorm_of_pos _ _ ht, p₂,
        PseudoNorm.ofNorm_apply, Real.norm_eq_abs]
      have hdiv := (tendsto_const_nhds (x := t)).div hden_tendsto (ne_of_gt ht)
      rw [div_self (ne_of_gt ht)] at hdiv
      exact hdiv
    · simp only [LinearMap.id_coe, id_eq, N₂,
        IntuitionisticFuzzyPseudoNorm.nonMem_ofPseudoNorm_of_pos _ _ ht, p₂,
        PseudoNorm.ofNorm_apply, Real.norm_eq_abs]
      have hdiv := habs_tendsto.div hden_tendsto (ne_of_gt ht)
      rw [zero_div] at hdiv
      exact hdiv
  · intro hstr
    obtain ⟨δ, hδ, hstep⟩ := hstr 0 1 zero_lt_one
    set x : ℝ := (2 / δ) ^ 2
    have hmem := (hstep x).1
    simp only [LinearMap.id_coe, id_eq, sub_zero, N₁, N₂,
      IntuitionisticFuzzyPseudoNorm.mem_ofPseudoNorm_of_pos _ _ zero_lt_one,
      IntuitionisticFuzzyPseudoNorm.mem_ofPseudoNorm_of_pos _ _ hδ,
      p₁, p₂, PseudoNorm.sqrt_apply, PseudoNorm.ofNorm_apply, Real.norm_eq_abs] at hmem
    dsimp [x] at hmem
    rw [abs_of_nonneg (sq_nonneg (2 / δ : ℝ)), Real.sqrt_sq (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)] at hmem
    have hprod : δ * (2 / δ) = 2 := mul_div_cancel₀ 2 (ne_of_gt hδ)
    have hsq_prod : δ * (2 / δ) ^ 2 = 4 / δ := by
      calc
        δ * (2 / δ) ^ 2 = (δ * (2 / δ)) * (2 / δ) := by ring
        _ = 2 * (2 / δ) := by rw [hprod]
        _ = 4 / δ := by ring
    have h24 : 2 / δ ≥ 4 / δ := by linarith
    have : (2 : ℝ) ≥ 4 := by
      have := (div_le_div_iff_of_pos_right hδ).mp h24
      linarith
    linarith

private noncomputable def jumpBaseIFPN : IntuitionisticFuzzyPseudoNorm ℝ ℝ :=
  IntuitionisticFuzzyPseudoNorm.ofPseudoNorm (PseudoNorm.ofNorm ℝ ℝ)

private noncomputable def jumpMem (x t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then (1 / 2) * jumpBaseIFPN.mem x t + (if x = 0 then 1 / 2 else 0)
  else jumpBaseIFPN.mem x t

private lemma jumpMem_zero (t : ℝ) : jumpMem 0 t = jumpBaseIFPN.mem 0 t := by
  by_cases h1 : t ≤ 0
  · rw [jumpBaseIFPN.mem_nonpos (x := 0) (t := t) h1]
    simp [jumpMem, h1]
  · have ht : 0 < t := lt_of_not_ge h1
    have hb1 : jumpBaseIFPN.mem 0 t = 1 :=
      (jumpBaseIFPN.mem_eq_one_iff (x := 0) (t := t) ht).mpr rfl
    by_cases h2 : t ≤ 1
    · simp only [jumpMem, h1, h2, ↓reduceIte, hb1]
      norm_num
    · simp [jumpMem, h1, h2]

private lemma jumpMem_of_ne_zero {x t : ℝ} (hx : x ≠ 0) :
    jumpMem x t = if t ≤ 0 then 0
      else if t ≤ 1 then (1 / 2) * jumpBaseIFPN.mem x t
      else jumpBaseIFPN.mem x t := by
  simp [jumpMem, hx]

private lemma jumpMem_le_base (x t : ℝ) : jumpMem x t ≤ jumpBaseIFPN.mem x t := by
  by_cases hx : x = 0
  · subst hx
    rw [jumpMem_zero]
  · rw [jumpMem_of_ne_zero hx]
    split_ifs with h1 h2
    · exact jumpBaseIFPN.mem_nonneg x t
    · linarith [jumpBaseIFPN.mem_nonneg x t]
    · exact le_rfl

private lemma jumpMem_nonneg (x t : ℝ) : 0 ≤ jumpMem x t := by
  unfold jumpMem
  split_ifs with h1 h2 h3
  · exact le_rfl
  · linarith [jumpBaseIFPN.mem_nonneg x t]
  · linarith [jumpBaseIFPN.mem_nonneg x t]
  · exact jumpBaseIFPN.mem_nonneg x t

private lemma jumpMem_le_one (x t : ℝ) : jumpMem x t ≤ 1 :=
  (jumpMem_le_base x t).trans (jumpBaseIFPN.mem_le_one x t)

private lemma jumpMem_eq_one_iff (x t : ℝ) (ht : 0 < t) : jumpMem x t = 1 ↔ x = 0 := by
  constructor
  · intro h1
    have hb1 : 1 ≤ jumpBaseIFPN.mem x t := h1 ▸ jumpMem_le_base x t
    exact (jumpBaseIFPN.mem_eq_one_iff (x := x) (t := t) ht).mp
      (le_antisymm (jumpBaseIFPN.mem_le_one x t) hb1)
  · rintro rfl
    rw [jumpMem_zero]
    exact (jumpBaseIFPN.mem_eq_one_iff (x := 0) (t := t) ht).mpr rfl

private lemma jumpMem_smul_ge (c x t : ℝ) (ht : 0 < t) (hc : ‖c‖ ≤ 1) :
    jumpMem x t ≤ jumpMem (c • x) t := by
  by_cases hx : x = 0
  · subst hx
    simp [jumpMem_zero, (jumpBaseIFPN.mem_eq_one_iff (x := 0) (t := t) ht).mpr rfl]
  · by_cases hcx : c • x = 0
    · rw [hcx, jumpMem_zero, (jumpBaseIFPN.mem_eq_one_iff (x := 0) (t := t) ht).mpr rfl]
      exact jumpMem_le_one x t
    · rw [jumpMem_of_ne_zero hx, jumpMem_of_ne_zero hcx]
      have hbase := jumpBaseIFPN.mem_smul_ge (c := c) (x := x) (t := t) hc ht
      split_ifs with h1 h2
      · exact le_rfl
      · linarith
      · exact hbase

private lemma jumpMem_add_ge (x y s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    min (jumpMem x s) (jumpMem y t) ≤ jumpMem (x + y) (s + t) := by
  by_cases hxy : x + y = 0
  · rw [hxy, jumpMem_zero,
      (jumpBaseIFPN.mem_eq_one_iff (x := 0) (t := s + t) (add_pos hs ht)).mpr rfl]
    exact min_le_of_left_le (jumpMem_le_one x s)
  · have hst_pos : 0 < s + t := add_pos hs ht
    have hbase := jumpBaseIFPN.mem_add_ge (x := x) (y := y) (s := s) (t := t) hs ht
    rw [jumpMem_of_ne_zero hxy]
    simp only [not_le.mpr hst_pos, ↓reduceIte]
    split_ifs with hst1
    · have hs1 : s ≤ 1 := by linarith
      have ht1 : t ≤ 1 := by linarith
      by_cases hx : x = 0
      · subst hx
        have hy : y ≠ 0 := by simpa using hxy
        rw [jumpMem_of_ne_zero hy]
        simp only [not_le.mpr ht, ht1, ↓reduceIte]
        have hs0 : jumpBaseIFPN.mem 0 s = 1 :=
          (jumpBaseIFPN.mem_eq_one_iff (x := 0) (t := s) hs).mpr rfl
        have hmy : jumpBaseIFPN.mem y t ≤ jumpBaseIFPN.mem (0 + y) (s + t) := by
          have := jumpBaseIFPN.mem_add_ge (x := 0) (y := y) (s := s) (t := t) hs ht
          rw [hs0, min_eq_right (jumpBaseIFPN.mem_le_one y t)] at this
          exact this
        exact min_le_of_right_le (by linarith)
      · by_cases hy : y = 0
        · subst hy
          rw [jumpMem_of_ne_zero hx]
          simp only [not_le.mpr hs, hs1, ↓reduceIte]
          have ht0 : jumpBaseIFPN.mem 0 t = 1 :=
            (jumpBaseIFPN.mem_eq_one_iff (x := 0) (t := t) ht).mpr rfl
          have hmx : jumpBaseIFPN.mem x s ≤ jumpBaseIFPN.mem (x + 0) (s + t) := by
            have := jumpBaseIFPN.mem_add_ge (x := x) (y := 0) (s := s) (t := t) hs ht
            rw [ht0, min_eq_left (jumpBaseIFPN.mem_le_one x s)] at this
            exact this
          exact min_le_of_left_le (by linarith)
        · rw [jumpMem_of_ne_zero hx, jumpMem_of_ne_zero hy]
          simp only [not_le.mpr hs, hs1, not_le.mpr ht, ht1, ↓reduceIte]
          rcases le_total (jumpBaseIFPN.mem x s) (jumpBaseIFPN.mem y t) with hle | hge
          · rw [min_eq_left hle] at hbase
            exact min_le_of_left_le (by linarith)
          · rw [min_eq_right hge] at hbase
            exact min_le_of_right_le (by linarith)
    · exact (min_le_min (jumpMem_le_base x s) (jumpMem_le_base y t)).trans hbase

private lemma continuousWithinAt_jumpMem (x t : ℝ) :
    ContinuousWithinAt (fun s ↦ jumpMem x s) (Set.Iic t) t := by
  rcases le_or_gt t 0 with ht0 | ht0
  · refine (continuousWithinAt_const (b := (0 : ℝ)) (x := t)).congr (fun s hs ↦ ?_) ?_
    · unfold jumpMem; exact ite_eq_left_iff.mpr (fun h ↦ absurd (le_trans hs ht0) h)
    · unfold jumpMem; exact ite_eq_left_iff.mpr (fun h ↦ absurd ht0 h)
  · rcases le_or_gt t 1 with ht1 | ht1
    · have hev : ∀ᶠ s in nhdsWithin t (Set.Iic t),
          jumpMem x s = (1 / 2) * jumpBaseIFPN.mem x s + (if x = 0 then 1 / 2 else 0) := by
        have hmem : Set.Iic t ∩ Set.Ioi (0 : ℝ) ∈ nhdsWithin t (Set.Iic t) :=
          inter_mem_nhdsWithin (Set.Iic t) (Ioi_mem_nhds ht0)
        filter_upwards [hmem] with s ⟨hst, hs0⟩
        have hs1 : s ≤ 1 := hst.trans ht1
        simp [jumpMem, not_le.mpr hs0, hs1]
      have hcont : ContinuousWithinAt
          (fun s ↦ (1 / 2) * jumpBaseIFPN.mem x s + (if x = 0 then 1 / 2 else 0))
          (Set.Iic t) t :=
        (continuousWithinAt_const.mul (jumpBaseIFPN.continuous_mem' x t)).add
          continuousWithinAt_const
      refine hcont.congr_of_eventuallyEq hev ?_
      simp [jumpMem, not_le.mpr ht0, ht1]
    · have hev : ∀ᶠ s in nhdsWithin t (Set.Iic t), jumpMem x s = jumpBaseIFPN.mem x s := by
        have hmem : Set.Iic t ∩ Set.Ioi (1 : ℝ) ∈ nhdsWithin t (Set.Iic t) :=
          inter_mem_nhdsWithin (Set.Iic t) (Ioi_mem_nhds ht1)
        filter_upwards [hmem] with s ⟨_, hs1⟩
        have hs0 : ¬ s ≤ 0 := not_le.mpr (zero_lt_one.trans hs1)
        simp [jumpMem, hs0, not_le.mpr hs1]
      refine (jumpBaseIFPN.continuous_mem' x t).congr_of_eventuallyEq hev ?_
      simp [jumpMem, not_le.mpr ht0, not_le.mpr ht1]

private noncomputable def jumpIFPN : IntuitionisticFuzzyPseudoNorm ℝ ℝ where
  mem := jumpMem
  nonMem x t := 1 - jumpMem x t
  mem_nonneg' := jumpMem_nonneg
  nonMem_nonneg' x t := sub_nonneg.mpr (jumpMem_le_one x t)
  mem_add_nonMem_le_one' x t := by linarith
  mem_nonpos' x t ht := by simp [jumpMem, ht]
  mem_eq_one_iff' := jumpMem_eq_one_iff
  mem_smul_ge' := jumpMem_smul_ge
  mem_add_ge' := jumpMem_add_ge
  tendsto_mem_atTop' x := by
    refine (jumpBaseIFPN.tendsto_mem_atTop x).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have h0 : ¬ t ≤ 0 := not_le.mpr (zero_lt_one.trans ht)
    have h1 : ¬ t ≤ 1 := not_le.mpr ht
    simp [jumpMem, h0, h1]
  eq_zero_of_forall_mem_gt' x h := by
    obtain ⟨α, hα, hall⟩ := h
    exact jumpBaseIFPN.eq_zero_of_forall_mem_gt x
      ⟨α, hα, fun t ht ↦ (hall t ht).trans_le (jumpMem_le_base x t)⟩
  continuous_mem' := continuousWithinAt_jumpMem
  nonMem_nonpos' x t ht := by simp [jumpMem, ht]
  nonMem_eq_zero_iff' x t ht := by
    rw [sub_eq_zero, eq_comm]
    exact jumpMem_eq_one_iff x t ht
  nonMem_smul_le' c x t ht hc := sub_le_sub_left (jumpMem_smul_ge c x t ht hc) 1
  nonMem_add_le' x y s t hs ht := by
    have hadd := jumpMem_add_ge x y s t hs ht
    rcases le_total (jumpMem x s) (jumpMem y t) with hle | hge
    · rw [min_eq_left hle] at hadd
      exact le_max_of_le_left (by linarith)
    · rw [min_eq_right hge] at hadd
      exact le_max_of_le_right (by linarith)
  tendsto_nonMem_atTop' x := by
    have h1 : Tendsto (fun t ↦ (1 : ℝ) - jumpMem x t) atTop (nhds (1 - 1)) := by
      refine tendsto_const_nhds.sub ?_
      refine (jumpBaseIFPN.tendsto_mem_atTop x).congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have h0 : ¬ t ≤ 0 := not_le.mpr (zero_lt_one.trans ht)
      have h1 : ¬ t ≤ 1 := not_le.mpr ht
      simp [jumpMem, h0, h1]
    simpa using h1
  eq_zero_of_forall_nonMem_lt' x h := by
    obtain ⟨α, hα, hall⟩ := h
    have h1a : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
    exact jumpBaseIFPN.eq_zero_of_forall_mem_gt x
      ⟨1 - α, h1a, fun t ht ↦ by linarith [hall t ht, jumpMem_le_base x t]⟩
  continuous_nonMem' x t := continuousWithinAt_const.sub (continuousWithinAt_jumpMem x t)

/-- Counterexample to the non-strict level-set reconstruction formula of Theorem 2.6:
at a right-discontinuity point `t = 1` of a left-continuous intuitionistic fuzzy pseudo-norm
`N` on `ℝ`, `sSup ({0} ∪ {α ∈ (0, 1) : ‖1‖_α ≤ 1}) ≥ 1 / 2 ≠ 1 / 4 = N.mem 1 1`. -/
theorem exists_ifpn_nonStrict_sSup_ne_mem :
    ∃ (N : IntuitionisticFuzzyPseudoNorm ℝ ℝ) (x : ℝ) (t : ℝ), 0 < t ∧
      sSup (insert (0 : ℝ) {α : ℝ | ∃ hα : α ∈ Set.Ioo (0 : ℝ) 1,
        N.alphaPseudoNorm hα x ≤ t}) ≠ N.mem x t := by
  refine ⟨jumpIFPN, 1, 1, zero_lt_one, ?_⟩
  have hmem11 : jumpIFPN.mem 1 1 = 1 / 4 := by
    simp only [jumpIFPN, jumpMem, jumpBaseIFPN,
      IntuitionisticFuzzyPseudoNorm.mem_ofPseudoNorm_of_pos _ _ zero_lt_one,
      PseudoNorm.ofNorm_apply, Real.norm_eq_abs, abs_one]
    norm_num
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have halpha_le : jumpIFPN.alphaPseudoNorm hhalf 1 ≤ 1 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [jumpIFPN.alphaPseudoNorm_apply]
    refine csInf_le ⟨0, fun _ hs ↦ le_of_lt hs.1⟩ ?_
    refine ⟨by linarith, ?_⟩
    have h0 : ¬ 1 + ε ≤ 0 := by linarith
    have h1 : ¬ 1 + ε ≤ 1 := by linarith
    simp only [jumpIFPN, jumpMem, h0, h1, ↓reduceIte, jumpBaseIFPN,
      IntuitionisticFuzzyPseudoNorm.mem_ofPseudoNorm_of_pos _ _ (by linarith : (0 : ℝ) < 1 + ε),
      PseudoNorm.ofNorm_apply, Real.norm_eq_abs, abs_one]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hmem_set : (1 / 2 : ℝ) ∈ insert (0 : ℝ)
      {α : ℝ | ∃ hα : α ∈ Set.Ioo (0 : ℝ) 1, jumpIFPN.alphaPseudoNorm hα 1 ≤ 1} :=
    Or.inr ⟨hhalf, halpha_le⟩
  have hbdd : BddAbove (insert (0 : ℝ)
      {α : ℝ | ∃ hα : α ∈ Set.Ioo (0 : ℝ) 1, jumpIFPN.alphaPseudoNorm hα 1 ≤ 1}) := by
    refine ⟨1, ?_⟩
    rintro α (rfl | ⟨hα, _⟩)
    · exact zero_le_one
    · exact le_of_lt hα.2
  have hsup_ge : (1 / 2 : ℝ) ≤ sSup (insert (0 : ℝ)
      {α : ℝ | ∃ hα : α ∈ Set.Ioo (0 : ℝ) 1, jumpIFPN.alphaPseudoNorm hα 1 ≤ 1}) :=
    le_csSup hbdd hmem_set
  linarith

end Counterexamples

end Papers.arxiv_2102_06519
