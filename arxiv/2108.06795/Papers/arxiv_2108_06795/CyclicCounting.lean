module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06795.CyclicOrbit

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cayley Incidence Graph and Zero-Sum Difference Counting for Cyclic Configurations

Formalization in Lean under standard Lean axioms of the Cayley connection set
`S = {±a, ±b, ±(a + b)}` of the point incidence graph of a cyclic symmetric configuration
`(ZMod v, Configuration.CyclicLine v {0, a, a + b})`, the exact zero-sum triple equation
`6 * v + 6 * t = v * Sol.card`, and the decomposition of zero-sum triples into the `12` generic
permutation triples `cyclicBaseTriples` plus repeated-entry triples, from Section 4
(``) of Erskine, Griggs, and Širáň, *"Fragments in symmetric configurations with
block size 3"* (`arXiv:2108.06795v1`, `arXiv:2108.06795`).

## Main declarations

- `Papers.arxiv_2108_06795.cyclicSymmDiffSet`,
  `Papers.arxiv_2108_06795.cyclicSymmDiffSet_def`,
  `Papers.arxiv_2108_06795.mem_cyclicSymmDiffSet`,
  `Papers.arxiv_2108_06795.pointIncidenceGraph_cyclicLine_adj_iff`,
  `Papers.arxiv_2108_06795.cyclicSymmDiffSet_distinct`,
  `Papers.arxiv_2108_06795.cyclicSymmDiffSet_properties`:
  the `6`-element symmetric difference connection set `S = {±a, ±b, ±(a + b)}` in `ZMod v` and the
  Cayley characterization of adjacency in `pointIncidenceGraph`.
- `Papers.arxiv_2108_06795.cyclicLine_six_mul_triangleCount_eq`:
  exact double-counting identity relating `triangleCount` on
  `(ZMod v, Configuration.CyclicLine v {0, a, a + b})` to zero-sum triples in `S^3`.
- `Papers.arxiv_2108_06795.cyclicBaseTriples`,
  `Papers.arxiv_2108_06795.cyclicBaseTriples_card`,
  `Papers.arxiv_2108_06795.cyclicBaseTriples_subset_sol`,
  `Papers.arxiv_2108_06795.mem_sol_sdiff_baseTriples_iff`:
  the `12` generic zero-sum triples `(±a, ±b, ∓(a + b))` (blocks and base triangles) and exact
  characterization of extra zero-sum triples via repeated entries.

## Source correspondence

- `Fragments.tex`:
  - Section ``, proof of Theorem `` (lines 204–207): Cayley
    incidence graph `Cay(Z_v, S)` with `S = {±a, ±b, ±c}`, `6`-fold dihedral equivalence of
    zero-sum edge triples, and separation of the `12` generic triples `(a, b, c)` and `(a, c, b)`
    from repeated-edge `3`-cycles.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

section CayleyConnectionSet

/-- The symmetric difference connection set `S = {a, -a, b, -b, -(a + b), a + b}` in `ZMod v`
associated with starter block `{0, a, a + b}`. -/
def cyclicSymmDiffSet {v : ℕ} (a b : ZMod v) : Finset (ZMod v) :=
  {a, -a, b, -b, -(a + b), a + b}

/-- Definitional unfolding of `cyclicSymmDiffSet`. -/
lemma cyclicSymmDiffSet_def {v : ℕ} (a b : ZMod v) :
    cyclicSymmDiffSet a b = {a, -a, b, -b, -(a + b), a + b} := by rfl

/-- Membership characterization for `cyclicSymmDiffSet`. -/
@[simp, grind =] lemma mem_cyclicSymmDiffSet {v : ℕ} {a b x : ZMod v} :
    x ∈ cyclicSymmDiffSet a b ↔
      x = a ∨ x = -a ∨ x = b ∨ x = -b ∨ x = -(a + b) ∨ x = a + b := by
  simp [cyclicSymmDiffSet_def]

private lemma cyclicDiffSet_distinct_elems {v : ℕ} (a b : ZMod v)
    (hD : ({0, a, a + b} : Finset (ZMod v)).card = 3) :
    (0 : ZMod v) ≠ a ∧ (0 : ZMod v) ≠ a + b ∧ a ≠ a + b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : ({0, a, a + b} : Finset (ZMod v)) = {a, a + b} := by
      rw [h, Finset.insert_idem]
    rw [hsub] at hD
    have := Finset.card_le_two (a := a) (b := a + b)
    omega
  · have hsub : ({0, a, a + b} : Finset (ZMod v)) = {0, a} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [← h]
      tauto
    rw [hsub] at hD
    have := Finset.card_le_two (a := (0 : ZMod v)) (b := a)
    omega
  · have hsub : ({0, a, a + b} : Finset (ZMod v)) = {0, a} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [← h]
      tauto
    rw [hsub] at hD
    have := Finset.card_le_two (a := (0 : ZMod v)) (b := a)
    omega

private lemma cyclicDiffSet_sub_inj {v : ℕ} {D : Finset (ZMod v)}
    (hPL : Configuration.PartialLinear (ZMod v) (Configuration.CyclicLine v D))
    {x₁ y₁ x₂ y₂ : ZMod v} (hx₁ : x₁ ∈ D) (hy₁ : y₁ ∈ D) (hx₂ : x₂ ∈ D) (hy₂ : y₂ ∈ D)
    (hne : x₁ ≠ y₁) (hsub : x₁ - y₁ = x₂ - y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  let l₁ : Configuration.CyclicLine v D := ⟨0⟩
  let l₂ : Configuration.CyclicLine v D := ⟨x₁ - x₂⟩
  have h11 : x₁ ∈ l₁ := by rw [Configuration.CyclicLine.mem_iff, sub_zero]; exact hx₁
  have h21 : y₁ ∈ l₁ := by rw [Configuration.CyclicLine.mem_iff, sub_zero]; exact hy₁
  have h12 : x₁ ∈ l₂ := by
    rw [Configuration.CyclicLine.mem_iff, show x₁ - (x₁ - x₂) = x₂ by ring]; exact hx₂
  have h22 : y₁ ∈ l₂ := by
    rw [Configuration.CyclicLine.mem_iff, show y₁ - (x₁ - x₂) = y₂ by linear_combination -hsub]
    exact hy₂
  have hleq : l₁ = l₂ := Configuration.PartialLinear.eq_of_ne_point hne h11 h21 h12 h22
  have hsh : (0 : ZMod v) = x₁ - x₂ := congrArg Configuration.CyclicLine.shift hleq
  have hx : x₁ = x₂ := by linear_combination -hsh
  subst hx
  exact ⟨rfl, by linear_combination -hsub⟩

/-- All `6` signed differences `a, -a, b, -b, -(a + b), a + b` of a partial linear `3`-element
starter block `{0, a, a + b}` are pairwise distinct. -/
theorem cyclicSymmDiffSet_distinct {v : ℕ} (a b : ZMod v)
    (hD : ({0, a, a + b} : Finset (ZMod v)).card = 3)
    (hPL : Configuration.PartialLinear (ZMod v) (Configuration.CyclicLine v {0, a, a + b})) :
    a ≠ -a ∧ a ≠ b ∧ a ≠ -b ∧ a ≠ -(a + b) ∧ a ≠ a + b ∧
    -a ≠ b ∧ -a ≠ -b ∧ -a ≠ -(a + b) ∧ -a ≠ a + b ∧
    b ≠ -b ∧ b ≠ -(a + b) ∧ b ≠ a + b ∧
    -b ≠ -(a + b) ∧ -b ≠ a + b ∧ -(a + b) ≠ a + b := by
  obtain ⟨h0a, h0ab, haab⟩ := cyclicDiffSet_distinct_elems a b hD
  let D : Finset (ZMod v) := {0, a, a + b}
  have h0D : (0 : ZMod v) ∈ D := Finset.mem_insert_self _ _
  have haD : a ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have habD : a + b ∈ D :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨fun h ↦ h0a (cyclicDiffSet_sub_inj hPL haD h0D h0D haD h0a.symm
      (by linear_combination h)).1.symm,
    fun h ↦ haab (cyclicDiffSet_sub_inj hPL haD h0D habD haD h0a.symm
      (by linear_combination h)).1,
    fun h ↦ h0ab (cyclicDiffSet_sub_inj hPL haD h0D haD habD h0a.symm
      (by linear_combination h)).2,
    fun h ↦ h0a (cyclicDiffSet_sub_inj hPL haD h0D h0D habD h0a.symm
      (by linear_combination h)).1.symm,
    haab,
    fun h ↦ h0ab (cyclicDiffSet_sub_inj hPL h0D haD habD haD h0a
      (by linear_combination h)).1,
    fun h ↦ h0a (cyclicDiffSet_sub_inj hPL h0D haD haD habD h0a
      (by linear_combination h)).1,
    fun h ↦ haab (cyclicDiffSet_sub_inj hPL h0D haD h0D habD h0a
      (by linear_combination h)).2,
    fun h ↦ h0ab (cyclicDiffSet_sub_inj hPL h0D haD habD h0D h0a
      (by linear_combination h)).1,
    fun h ↦ haab (cyclicDiffSet_sub_inj hPL habD haD haD habD haab.symm
      (by linear_combination h)).1.symm,
    fun h ↦ h0ab (cyclicDiffSet_sub_inj hPL habD haD h0D habD haab.symm
      (by linear_combination h)).1.symm,
    fun h ↦ h0a (cyclicDiffSet_sub_inj hPL habD haD habD h0D haab.symm
      (by linear_combination h)).2.symm,
    fun h ↦ h0a (cyclicDiffSet_sub_inj hPL haD habD h0D habD haab
      (by linear_combination h)).1.symm,
    fun h ↦ haab (cyclicDiffSet_sub_inj hPL haD habD habD h0D haab
      (by linear_combination h)).1,
    fun h ↦ h0ab (cyclicDiffSet_sub_inj hPL h0D habD habD h0D h0ab
      (by linear_combination h)).1⟩

/-- Structural properties of the connection set `cyclicSymmDiffSet a b`: zero-freeness, cardinality
`6`, negation symmetry, absence of `2`-torsion, and exact characterization of point collinearity. -/
theorem cyclicSymmDiffSet_properties {v : ℕ} (a b : ZMod v)
    (hD : ({0, a, a + b} : Finset (ZMod v)).card = 3)
    (hPL : Configuration.PartialLinear (ZMod v) (Configuration.CyclicLine v {0, a, a + b})) :
    (0 : ZMod v) ∉ cyclicSymmDiffSet a b ∧
    (cyclicSymmDiffSet a b).card = 6 ∧
    (∀ x ∈ cyclicSymmDiffSet a b, -x ∈ cyclicSymmDiffSet a b) ∧
    (∀ x ∈ cyclicSymmDiffSet a b, 2 * x ≠ 0) ∧
    (∀ p q : ZMod v, q - p ∈ cyclicSymmDiffSet a b ↔
      p ≠ q ∧ ∃ l : Configuration.CyclicLine v {0, a, a + b}, p ∈ l ∧ q ∈ l) := by
  obtain ⟨h0a, h0ab, haab⟩ := cyclicDiffSet_distinct_elems a b hD
  obtain ⟨d01, d02, d03, d04, d05, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ :=
    cyclicSymmDiffSet_distinct a b hD hPL
  let D : Finset (ZMod v) := {0, a, a + b}
  have h0D : (0 : ZMod v) ∈ D := Finset.mem_insert_self _ _
  have haD : a ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have habD : a + b ∈ D :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hcard : (cyclicSymmDiffSet a b).card = 6 := by
    rw [cyclicSymmDiffSet_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair d45]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨d34, d35⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨d23, d24, d25⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨d12, d13, d14, d15⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨d01, d02, d03, d04, d05⟩
  have h0S : (0 : ZMod v) ∉ cyclicSymmDiffSet a b := by
    rw [mem_cyclicSymmDiffSet, not_or, not_or, not_or, not_or, not_or]
    refine ⟨h0a, fun h ↦ h0a (by linear_combination -h),
      fun h ↦ haab (by linear_combination h),
      fun h ↦ haab (by linear_combination -h),
      fun h ↦ h0ab (by linear_combination -h), h0ab⟩
  have hneg : ∀ x ∈ cyclicSymmDiffSet a b, -x ∈ cyclicSymmDiffSet a b := fun x hx ↦ by
    rw [mem_cyclicSymmDiffSet] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have htwo : ∀ x ∈ cyclicSymmDiffSet a b, 2 * x ≠ 0 := fun x hx h2 ↦ by
    rw [mem_cyclicSymmDiffSet] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact d01 (by linear_combination h2)
    · exact d01 (by linear_combination -h2)
    · exact d23 (by linear_combination h2)
    · exact d23 (by linear_combination -h2)
    · exact d45 (by linear_combination h2)
    · exact d45 (by linear_combination -h2)
  refine ⟨h0S, hcard, hneg, htwo, fun p q ↦ ?_⟩
  constructor
  · intro hmem
    refine ⟨fun h ↦ h0S (by subst h; simpa using hmem), ?_⟩
    rw [mem_cyclicSymmDiffSet] at hmem
    rcases hmem with h | h | h | h | h | h
    · exact ⟨⟨p⟩, by rw [Configuration.CyclicLine.mem_iff, sub_self]; exact h0D,
        by rw [Configuration.CyclicLine.mem_iff, h]; exact haD⟩
    · exact ⟨⟨p - a⟩, by
          rw [Configuration.CyclicLine.mem_iff, show p - (p - a) = a by ring]; exact haD,
        by rw [Configuration.CyclicLine.mem_iff, show q - (p - a) = 0 by linear_combination h]
           exact h0D⟩
    · exact ⟨⟨p - a⟩, by
          rw [Configuration.CyclicLine.mem_iff, show p - (p - a) = a by ring]; exact haD,
        by rw [Configuration.CyclicLine.mem_iff,
            show q - (p - a) = a + b by linear_combination h]; exact habD⟩
    · exact ⟨⟨p - (a + b)⟩, by
          rw [Configuration.CyclicLine.mem_iff, show p - (p - (a + b)) = a + b by ring]
          exact habD,
        by rw [Configuration.CyclicLine.mem_iff,
            show q - (p - (a + b)) = a by linear_combination h]; exact haD⟩
    · exact ⟨⟨p - (a + b)⟩, by
          rw [Configuration.CyclicLine.mem_iff, show p - (p - (a + b)) = a + b by ring]
          exact habD,
        by rw [Configuration.CyclicLine.mem_iff,
            show q - (p - (a + b)) = 0 by linear_combination h]; exact h0D⟩
    · exact ⟨⟨p⟩, by rw [Configuration.CyclicLine.mem_iff, sub_self]; exact h0D,
        by rw [Configuration.CyclicLine.mem_iff, h]; exact habD⟩
  · rintro ⟨hpq, l, hpl, hql⟩
    rw [Configuration.CyclicLine.mem_iff] at hpl hql
    rw [show q - p = (q - l.shift) - (p - l.shift) by ring, mem_cyclicSymmDiffSet]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpl hql
    rcases hql with hq0 | hqa | hqab <;> rcases hpl with hp0 | hpa | hpab
    · exact absurd (by linear_combination hp0 - hq0) hpq
    · right; left; rw [hq0, hpa]; ring
    · right; right; right; right; left; rw [hq0, hpab]; ring
    · left; rw [hqa, hp0]; ring
    · exact absurd (by linear_combination hpa - hqa) hpq
    · right; right; right; left; rw [hqa, hpab]; ring
    · right; right; right; right; right; rw [hqab, hp0]; ring
    · right; right; left; rw [hqab, hpa]; ring
    · exact absurd (by linear_combination hpab - hqab) hpq

/-- Cayley graph characterization of the point incidence graph of
`(ZMod v, Configuration.CyclicLine v {0, a, a + b})`: two points `p, q : ZMod v` are adjacent in
`pointIncidenceGraph` if and only if `q - p ∈ cyclicSymmDiffSet a b`. -/
theorem pointIncidenceGraph_cyclicLine_adj_iff {v : ℕ} (a b : ZMod v)
    (hD : ({0, a, a + b} : Finset (ZMod v)).card = 3)
    (hPL : Configuration.PartialLinear (ZMod v) (Configuration.CyclicLine v {0, a, a + b}))
    (p q : ZMod v) :
    (pointIncidenceGraph (ZMod v) (Configuration.CyclicLine v {0, a, a + b})).Adj p q ↔
      q - p ∈ cyclicSymmDiffSet a b := by
  rw [pointIncidenceGraph_adj]
  exact ((cyclicSymmDiffSet_properties a b hD hPL).2.2.2.2 p q).symm

end CayleyConnectionSet

section ZeroSumTriangleCounting

/-- Exact triangle-counting equation for a partial linear `3`-symmetric cyclic configuration
`(ZMod v, Configuration.CyclicLine v {0, a, a + b})`:
`6 * v + 6 * triangleCount = v * Sol.card`, where `Sol` is the finset of triples
`(δ₀, δ₁, δ₂) ∈ S^3` summing to `0` in `ZMod v` for `S = cyclicSymmDiffSet a b`. -/
theorem cyclicLine_six_mul_triangleCount_eq {v : ℕ} [NeZero v] (a b : ZMod v)
    (hD : ({0, a, a + b} : Finset (ZMod v)).card = 3)
    (hPL : Configuration.PartialLinear (ZMod v) (Configuration.CyclicLine v {0, a, a + b})) :
    6 * v + 6 * triangleCount (ZMod v) (Configuration.CyclicLine v {0, a, a + b}) =
      v * ((cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b).filter
        fun x : ZMod v × ZMod v × ZMod v ↦ x.1 + x.2.1 + x.2.2 = 0).card := by
  classical
  let D : Finset (ZMod v) := {0, a, a + b}
  let LType := Configuration.CyclicLine v D
  let S := cyclicSymmDiffSet a b
  obtain ⟨h0a, h0ab, haab⟩ := cyclicDiffSet_distinct_elems a b hD
  obtain ⟨h0S, _, _, _, hS_iff⟩ := cyclicSymmDiffSet_properties a b hD hPL
  let Sol := (S ×ˢ S ×ˢ S).filter fun x : ZMod v × ZMod v × ZMod v ↦ x.1 + x.2.1 + x.2.2 = 0
  let GoodProp : ZMod v × ZMod v × ZMod v → Prop := fun t ↦
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 ∧
    (∃ l₀ : LType, t.1 ∈ l₀ ∧ t.2.1 ∈ l₀) ∧
    (∃ l₁ : LType, t.2.1 ∈ l₁ ∧ t.2.2 ∈ l₁) ∧
    (∃ l₂ : LType, t.2.2 ∈ l₂ ∧ t.1 ∈ l₂)
  let GoodFinset : Finset (ZMod v × ZMod v × ZMod v) := Finset.univ.filter GoodProp
  have hGood_card : GoodFinset.card = v * Sol.card := by
    have hbij : GoodFinset.card = ((Finset.univ : Finset (ZMod v)) ×ˢ Sol).card := by
      refine (Finset.card_bij (fun (x : ZMod v × (ZMod v × ZMod v × ZMod v)) _ ↦
          (x.1, x.1 + x.2.1, x.1 + x.2.1 + x.2.2.1)) ?_ ?_ ?_).symm
      · rintro ⟨p₀, δ₀, δ₁, δ₂⟩ hx
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hx
        rcases hx with ⟨_, ⟨hδ₀, hδ₁, hδ₂⟩, hsum⟩
        have h01 : p₀ ≠ p₀ + δ₀ := fun h ↦ h0S ((by linear_combination -h : δ₀ = 0) ▸ hδ₀)
        have h12 : p₀ + δ₀ ≠ p₀ + δ₀ + δ₁ :=
          fun h ↦ h0S ((by linear_combination -h : δ₁ = 0) ▸ hδ₁)
        have h20 : p₀ + δ₀ + δ₁ ≠ p₀ :=
          fun h ↦ h0S ((by linear_combination hsum - h : δ₂ = 0) ▸ hδ₂)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01, h12, h20,
          ((hS_iff p₀ (p₀ + δ₀)).mp (by rw [add_sub_cancel_left]; exact hδ₀)).2,
          ((hS_iff (p₀ + δ₀) (p₀ + δ₀ + δ₁)).mp (by rw [add_sub_cancel_left]; exact hδ₁)).2,
          ((hS_iff (p₀ + δ₀ + δ₁) p₀).mp (by
            rwa [show p₀ - (p₀ + δ₀ + δ₁) = δ₂ by linear_combination -hsum])).2⟩
      · rintro ⟨p₀, δ₀, δ₁, δ₂⟩ hx ⟨p₀', δ₀', δ₁', δ₂'⟩ hy heq
        rw [Finset.mem_product, Finset.mem_filter] at hx hy
        dsimp only at heq hx hy
        have hp0 : p₀ = p₀' := congrArg Prod.fst heq
        subst hp0
        have h1 : p₀ + δ₀ = p₀ + δ₀' := congrArg (Prod.fst ∘ Prod.snd) heq
        have h2 : p₀ + δ₀ + δ₁ = p₀ + δ₀' + δ₁' := congrArg (Prod.snd ∘ Prod.snd) heq
        have hd0 : δ₀ = δ₀' := by linear_combination h1
        have hd1 : δ₁ = δ₁' := by linear_combination h2 - h1
        have hd2 : δ₂ = δ₂' := by linear_combination hx.2.2 - hy.2.2 - hd0 - hd1
        subst hd0; subst hd1; subst hd2; rfl
      · rintro ⟨p₀, p₁, p₂⟩ ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨h01, h12, h20, hl0, hl1, hl2⟩
        refine ⟨(p₀, (p₁ - p₀, p₂ - p₁, p₀ - p₂)), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hS_iff p₀ p₁).mpr ⟨h01, hl0⟩,
            Finset.mem_product.mpr ⟨(hS_iff p₁ p₂).mpr ⟨h12, hl1⟩,
              (hS_iff p₂ p₀).mpr ⟨h20, hl2⟩⟩⟩, by ring⟩⟩, ?_⟩
        ext <;> dsimp <;> ring
    rw [hbij, Finset.card_product, Finset.card_univ, ZMod.card]
  let CollinearPred : ZMod v × ZMod v × ZMod v → Prop :=
    fun t ↦ ∃ l : LType, t.1 ∈ l ∧ t.2.1 ∈ l ∧ t.2.2 ∈ l
  have hSplit : GoodFinset.card =
      (GoodFinset.filter CollinearPred).card +
      (GoodFinset.filter fun t ↦ ¬ CollinearPred t).card :=
    (Finset.card_filter_add_card_filter_not CollinearPred).symm
  let perm3Triple : (Fin 3 → ZMod v) → Equiv.Perm (Fin 3) → ZMod v × ZMod v × ZMod v :=
    fun f π ↦ (f (π 0), f (π 1), f (π 2))
  have perm3Triple_card : ∀ (f : Fin 3 → ZMod v), Function.Injective f →
      ((Finset.univ : Finset (Equiv.Perm (Fin 3))).image (perm3Triple f)).card = 6 := by
    intro f hf
    rw [Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · decide
    · intro π₁ _ π₂ _ h
      have h0 : π₁ 0 = π₂ 0 := hf (congrArg Prod.fst h)
      have h1 : π₁ 1 = π₂ 1 := hf (congrArg (Prod.fst ∘ Prod.snd) h)
      have h2 : π₁ 2 = π₂ 2 := hf (congrArg (Prod.snd ∘ Prod.snd) h)
      apply Equiv.ext; intro i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
  have exists_perm_of_three : ∀ (f : Fin 3 → ZMod v) (p₀ p₁ p₂ : ZMod v),
      p₀ ≠ p₁ → p₁ ≠ p₂ → p₂ ≠ p₀ →
      (∃ i, f i = p₀) → (∃ i, f i = p₁) → (∃ i, f i = p₂) →
      ∃ π : Equiv.Perm (Fin 3), perm3Triple f π = (p₀, p₁, p₂) := by
    rintro f p₀ p₁ p₂ h01 h12 h20 ⟨i₀, rfl⟩ ⟨i₁, rfl⟩ ⟨i₂, rfl⟩
    have hi01 : i₀ ≠ i₁ := fun h ↦ h01 (congrArg f h)
    have hi12 : i₁ ≠ i₂ := fun h ↦ h12 (congrArg f h)
    have hi20 : i₂ ≠ i₀ := fun h ↦ h20 (congrArg f h)
    let g : Fin 3 → Fin 3 := ![i₀, i₁, i₂]
    have hg_inj : Function.Injective g := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | dsimp only [g] at hab
      · exact absurd hab hi01
      · exact absurd hab.symm hi20
      · exact absurd hab.symm hi01
      · exact absurd hab hi12
      · exact absurd hab hi20
      · exact absurd hab.symm hi12
    refine ⟨Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩), ?_⟩
    rfl
  let linePts : LType → Fin 3 → ZMod v := fun l i ↦
    match i with
    | ⟨0, _⟩ => l.shift
    | ⟨1, _⟩ => l.shift + a
    | ⟨2, _⟩ => l.shift + (a + b)
  have linePts_inj : ∀ l : LType, Function.Injective (linePts l) := fun l i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | dsimp only [linePts] at hij
    · exact absurd (by linear_combination hij) h0a
    · exact absurd (by linear_combination hij) h0ab
    · exact absurd (by linear_combination -hij) h0a
    · exact absurd (by linear_combination hij) haab
    · exact absurd (by linear_combination -hij) h0ab
    · exact absurd (by linear_combination -hij) haab
  have linePts_mem : ∀ (l : LType) (i : Fin 3), linePts l i ∈ l := fun l i ↦ by
    fin_cases i <;> rw [Configuration.CyclicLine.mem_iff] <;> simp [linePts, D]
  have mem_line_iff :
      ∀ (l : LType) (p : ZMod v), p ∈ l ↔ ∃ i : Fin 3, linePts l i = p := fun l p ↦ by
    refine ⟨fun hp ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ linePts_mem l i⟩
    rw [Configuration.CyclicLine.mem_iff] at hp
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h
    · exact ⟨0, by change l.shift = p; linear_combination -h⟩
    · exact ⟨1, by change l.shift + a = p; linear_combination -h⟩
    · exact ⟨2, by change l.shift + (a + b) = p; linear_combination -h⟩
  have hCol_eq : GoodFinset.filter CollinearPred =
      (Finset.univ : Finset LType).biUnion
        (fun l ↦ (Finset.univ : Finset (Equiv.Perm (Fin 3))).image (perm3Triple (linePts l))) := by
    ext ⟨p₀, p₁, p₂⟩
    simp only [GoodFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨h01, h12, h20, _⟩, l, hl0, hl1, hl2⟩
      obtain ⟨π, hπ⟩ := exists_perm_of_three (linePts l) p₀ p₁ p₂ h01 h12 h20
        ((mem_line_iff l p₀).mp hl0) ((mem_line_iff l p₁).mp hl1) ((mem_line_iff l p₂).mp hl2)
      exact ⟨l, π, hπ⟩
    · rintro ⟨l, π, hπ⟩
      obtain ⟨rfl, h1⟩ := Prod.mk.injEq _ _ _ _ ▸ hπ.symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h1
      have hne : ∀ {i j : Fin 3}, i ≠ j → linePts l (π i) ≠ linePts l (π j) :=
        fun hij h ↦ hij (π.injective ((linePts_inj l) h))
      exact ⟨⟨hne (by decide), hne (by decide), hne (by decide),
        ⟨l, linePts_mem l (π 0), linePts_mem l (π 1)⟩,
        ⟨l, linePts_mem l (π 1), linePts_mem l (π 2)⟩,
        ⟨l, linePts_mem l (π 2), linePts_mem l (π 0)⟩⟩,
        l, linePts_mem l (π 0), linePts_mem l (π 1), linePts_mem l (π 2)⟩
  have hCol_card : (GoodFinset.filter CollinearPred).card = 6 * v := by
    rw [hCol_eq, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun l _ ↦ perm3Triple_card (linePts l) (linePts_inj l),
        Finset.sum_const, Finset.card_univ, Configuration.CyclicLine.fintypeCard_eq,
        smul_eq_mul, mul_comm]
    · intro l₁ _ l₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨π₁, _, rfl⟩ := Finset.mem_image.mp ht1
      obtain ⟨π₂, _, heq⟩ := Finset.mem_image.mp ht2
      have h0 : linePts l₂ (π₂ 0) = linePts l₁ (π₁ 0) := congrArg Prod.fst heq
      have h1 : linePts l₂ (π₂ 1) = linePts l₁ (π₁ 1) := congrArg (Prod.fst ∘ Prod.snd) heq
      have h01 : linePts l₁ (π₁ 0) ≠ linePts l₁ (π₁ 1) :=
        fun h ↦ absurd (π₁.injective (linePts_inj l₁ h)) (by decide)
      exact hne (Configuration.PartialLinear.eq_of_ne_point h01
        (linePts_mem l₁ (π₁ 0)) (linePts_mem l₁ (π₁ 1))
        (h0 ▸ linePts_mem l₂ (π₂ 0)) (h1 ▸ linePts_mem l₂ (π₂ 1)))
  let NonCol := GoodFinset.filter fun t ↦ ¬ CollinearPred t
  let TriFinset : Finset (Finset LType) :=
    (Finset.univ.powersetCard 3).filter (IsFragB5 (ZMod v) LType)
  let linesOfTriple : ZMod v × ZMod v × ZMod v → Finset LType := fun t ↦
    Finset.univ.filter fun l : LType ↦
      (t.1 ∈ l ∧ t.2.1 ∈ l) ∨ (t.2.1 ∈ l ∧ t.2.2 ∈ l) ∨ (t.2.2 ∈ l ∧ t.1 ∈ l)
  have hMapsTo : ∀ t ∈ NonCol, linesOfTriple t ∈ TriFinset := by
    rintro ⟨p₀, p₁, p₂⟩ ht
    rcases Finset.mem_filter.mp ht with ⟨hg, hnc⟩
    rcases (Finset.mem_filter.mp hg).2 with ⟨h01, h12, h20, ⟨l₀, hl₀⟩, ⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩
    have hl01 : l₀ ≠ l₁ := fun h ↦ hnc ⟨l₀, hl₀.1, hl₀.2, h ▸ hl₁.2⟩
    have hl12 : l₁ ≠ l₂ := fun h ↦ hnc ⟨l₁, h ▸ hl₂.2, hl₁.1, hl₁.2⟩
    have hl02 : l₀ ≠ l₂ := fun h ↦ hnc ⟨l₀, hl₀.1, hl₀.2, h ▸ hl₂.1⟩
    have hTeq : linesOfTriple (p₀, p₁, p₂) = {l₀, l₁, l₂} := by
      ext l
      simp only [linesOfTriple, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Configuration.PartialLinear.eq_of_ne_point h01 h.1 h.2 hl₀.1 hl₀.2)
        · exact Or.inr (Or.inl
            (Configuration.PartialLinear.eq_of_ne_point h12 h.1 h.2 hl₁.1 hl₁.2))
        · exact Or.inr (Or.inr
            (Configuration.PartialLinear.eq_of_ne_point h20 h.1 h.2 hl₂.1 hl₂.2))
      · rintro (rfl | rfl | rfl)
        · exact Or.inl hl₀
        · exact Or.inr (Or.inl hl₁)
        · exact Or.inr (Or.inr hl₂)
    have hB5 : IsFragB5 (ZMod v) LType {l₀, l₁, l₂} := isFragB5_iff_exists_triangle.mpr
      ⟨p₀, p₁, p₂, l₀, l₁, l₂, h01, h20.symm, h12, hl01, hl02, hl12,
        hl₀.1, hl₀.2, hl₁.1, hl₁.2, hl₂.1, hl₂.2, rfl⟩
    rw [hTeq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB5.1⟩, hB5⟩
  have hFib_card : ∀ T ∈ TriFinset,
      (NonCol.filter fun t ↦ linesOfTriple t = T).card = 6 := by
    intro T hT
    have hB5 : IsFragB5 (ZMod v) LType T := (Finset.mem_filter.mp hT).2
    obtain ⟨q₀, q₁, q₂, m₀, m₁, m₂, hq01, hq02, hq12, hm01, hm02, hm12,
      k00, k10, k11, k21, k22, k02, rfl⟩ := isFragB5_iff_exists_triangle.mp hB5
    let q : Fin 3 → ZMod v := ![q₀, q₁, q₂]
    have hq_inj : Function.Injective q := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | dsimp only [q] at hij
      · exact absurd hij hq01
      · exact absurd hij hq02
      · exact absurd hij.symm hq01
      · exact absurd hij hq12
      · exact absurd hij.symm hq02
      · exact absurd hij.symm hq12
    have hq_pair_line : ∀ (i j : Fin 3), i ≠ j →
        ∃ m ∈ ({m₀, m₁, m₂} : Finset LType), q i ∈ m ∧ q j ∈ m := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | dsimp only [q]
      · exact ⟨m₀, by simp, k00, k10⟩
      · exact ⟨m₂, by simp, k02, k22⟩
      · exact ⟨m₀, by simp, k10, k00⟩
      · exact ⟨m₁, by simp, k11, k21⟩
      · exact ⟨m₂, by simp, k22, k02⟩
      · exact ⟨m₁, by simp, k21, k11⟩
    have hq_not_col : ∀ (π : Equiv.Perm (Fin 3)), ¬ CollinearPred (perm3Triple q π) := by
      rintro π ⟨l, hl0, hl1, hl2⟩
      have hmem_all : ∀ i : Fin 3, q i ∈ l := fun i ↦ by
        obtain ⟨j, rfl⟩ := π.surjective i
        fin_cases j
        · exact hl0
        · exact hl1
        · exact hl2
      have hlm0 : l = m₀ :=
        Configuration.PartialLinear.eq_of_ne_point hq01 (hmem_all 0) (hmem_all 1) k00 k10
      have hlm1 : l = m₁ :=
        Configuration.PartialLinear.eq_of_ne_point hq12 (hmem_all 1) (hmem_all 2) k11 k21
      exact hm01 (hlm0.symm.trans hlm1)
    have hmem_q_of_two_lines : ∀ {p : ZMod v} {l l' : LType},
        l ∈ ({m₀, m₁, m₂} : Finset LType) → l' ∈ ({m₀, m₁, m₂} : Finset LType) →
        l ≠ l' → p ∈ l → p ∈ l' → ∃ i : Fin 3, q i = p := by
      intro p l l' hl hl' hne hpl hpl'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl hl'
      rcases hl with rfl | rfl | rfl <;> rcases hl' with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact ⟨1, (Configuration.PartialLinear.eq_of_ne_line hm01 hpl k10 hpl' k11).symm⟩
      · exact ⟨0, (Configuration.PartialLinear.eq_of_ne_line hm02 hpl k00 hpl' k02).symm⟩
      · exact ⟨1, (Configuration.PartialLinear.eq_of_ne_line hm01.symm hpl k11 hpl' k10).symm⟩
      · exact absurd rfl hne
      · exact ⟨2, (Configuration.PartialLinear.eq_of_ne_line hm12 hpl k21 hpl' k22).symm⟩
      · exact ⟨0, (Configuration.PartialLinear.eq_of_ne_line hm02.symm hpl k02 hpl' k00).symm⟩
      · exact ⟨2, (Configuration.PartialLinear.eq_of_ne_line hm12.symm hpl k22 hpl' k21).symm⟩
      · exact absurd rfl hne
    have hFib_eq : (NonCol.filter fun t ↦ linesOfTriple t = {m₀, m₁, m₂}) =
        (Finset.univ : Finset (Equiv.Perm (Fin 3))).image (perm3Triple q) := by
      ext ⟨p₀, p₁, p₂⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hnc_mem, hTeq⟩
        rcases Finset.mem_filter.mp hnc_mem with ⟨hg, hnc⟩
        rcases (Finset.mem_filter.mp hg).2 with ⟨h01, h12, h20, ⟨l₀, hl₀⟩, ⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩
        have hl0_T : l₀ ∈ ({m₀, m₁, m₂} : Finset LType) :=
          hTeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hl₀⟩
        have hl1_T : l₁ ∈ ({m₀, m₁, m₂} : Finset LType) :=
          hTeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl hl₁)⟩
        have hl2_T : l₂ ∈ ({m₀, m₁, m₂} : Finset LType) :=
          hTeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr hl₂)⟩
        have hl01 : l₀ ≠ l₁ := fun h ↦ hnc ⟨l₀, hl₀.1, hl₀.2, h ▸ hl₁.2⟩
        have hl12 : l₁ ≠ l₂ := fun h ↦ hnc ⟨l₁, h ▸ hl₂.2, hl₁.1, hl₁.2⟩
        have hl02 : l₀ ≠ l₂ := fun h ↦ hnc ⟨l₀, hl₀.1, hl₀.2, h ▸ hl₂.1⟩
        exact exists_perm_of_three q p₀ p₁ p₂ h01 h12 h20
          (hmem_q_of_two_lines hl0_T hl2_T hl02 hl₀.1 hl₂.2)
          (hmem_q_of_two_lines hl0_T hl1_T hl01 hl₀.2 hl₁.1)
          (hmem_q_of_two_lines hl1_T hl2_T hl12 hl₁.2 hl₂.1)
      · rintro ⟨π, hπ⟩
        obtain ⟨rfl, h1⟩ := Prod.mk.injEq _ _ _ _ ▸ hπ.symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h1
        have hne : ∀ {i j : Fin 3}, i ≠ j → q (π i) ≠ q (π j) :=
          fun hij h ↦ hij (π.injective (hq_inj h))
        obtain ⟨l₀, hl₀T, hl₀⟩ :=
          hq_pair_line (π 0) (π 1) (fun h ↦ absurd (π.injective h) (by decide))
        obtain ⟨l₁, hl₁T, hl₁⟩ :=
          hq_pair_line (π 1) (π 2) (fun h ↦ absurd (π.injective h) (by decide))
        obtain ⟨l₂, hl₂T, hl₂⟩ :=
          hq_pair_line (π 2) (π 0) (fun h ↦ absurd (π.injective h) (by decide))
        have hnc := hq_not_col π
        have hg : (q (π 0), q (π 1), q (π 2)) ∈ GoodFinset := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hne (by decide), hne (by decide), hne (by decide),
            ⟨l₀, hl₀⟩, ⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩
        refine ⟨Finset.mem_filter.mpr ⟨hg, hnc⟩, ?_⟩
        have hl01 : l₀ ≠ l₁ := fun h ↦ hnc ⟨l₀, hl₀.1, hl₀.2, h ▸ hl₁.2⟩
        have hl12 : l₁ ≠ l₂ := fun h ↦ hnc ⟨l₁, h ▸ hl₂.2, hl₁.1, hl₁.2⟩
        have hl02 : l₀ ≠ l₂ := fun h ↦ hnc ⟨l₀, hl₀.1, hl₀.2, h ▸ hl₂.1⟩
        have hsub : ({l₀, l₁, l₂} : Finset LType) ⊆ {m₀, m₁, m₂} := fun l hl ↦ by
          rcases Finset.mem_insert.mp hl with rfl | hl
          · exact hl₀T
          · rcases Finset.mem_insert.mp hl with rfl | hl
            · exact hl₁T
            · rw [Finset.mem_singleton.mp hl]; exact hl₂T
        have hcard3 : ({l₀, l₁, l₂} : Finset LType).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hl12]; simp [hl01, hl02]
        have hm_card3 : ({m₀, m₁, m₂} : Finset LType).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hm12]; simp [hm01, hm02]
        have hset_eq : ({l₀, l₁, l₂} : Finset LType) = {m₀, m₁, m₂} :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [← hset_eq]
        ext l
        simp only [linesOfTriple, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h)
          · exact Or.inl
              (Configuration.PartialLinear.eq_of_ne_point (hne (by decide)) h.1 h.2 hl₀.1 hl₀.2)
          · exact Or.inr (Or.inl
              (Configuration.PartialLinear.eq_of_ne_point (hne (by decide)) h.1 h.2 hl₁.1 hl₁.2))
          · exact Or.inr (Or.inr
              (Configuration.PartialLinear.eq_of_ne_point (hne (by decide)) h.1 h.2 hl₂.1 hl₂.2))
        · rintro (rfl | rfl | rfl)
          · exact Or.inl hl₀
          · exact Or.inr (Or.inl hl₁)
          · exact Or.inr (Or.inr hl₂)
    rw [hFib_eq]
    exact perm3Triple_card q hq_inj
  have hTri_card : TriFinset.card = triangleCount (ZMod v) LType := by
    rw [triangleCount_def, fragCountB5_def]
  have hNonCol_card : NonCol.card = 6 * triangleCount (ZMod v) LType := by
    rw [Finset.card_eq_sum_card_fiberwise hMapsTo, Finset.sum_congr rfl hFib_card,
      Finset.sum_const, smul_eq_mul, mul_comm, hTri_card]
  dsimp only [NonCol, Sol, S, LType, D] at hGood_card hSplit hCol_card hNonCol_card
  omega

end ZeroSumTriangleCounting

section BaseTriplesAndRepeats

/-- The `12` generic zero-sum triples `(±a, ±b, ∓(a + b))` in `S^3` (the `6` permutations of
`(a, b, -(a + b))` together with the `6` permutations of `(-a, -b, a + b)`). -/
def cyclicBaseTriples {v : ℕ} (a b : ZMod v) : Finset (ZMod v × ZMod v × ZMod v) :=
  {(a, b, -(a + b)), (b, -(a + b), a), (-(a + b), a, b),
   (-a, -(-(a + b)), -b), (-b, -a, -(-(a + b))), (-(-(a + b)), -b, -a),
   (a, -(a + b), b), (-(a + b), b, a), (b, a, -(a + b)),
   (-a, -b, -(-(a + b))), (-b, -(-(a + b)), -a), (-(-(a + b)), -a, -b)}

/-- Definitional unfolding of `cyclicBaseTriples`. -/
lemma cyclicBaseTriples_def {v : ℕ} (a b : ZMod v) :
    cyclicBaseTriples a b =
      {(a, b, -(a + b)), (b, -(a + b), a), (-(a + b), a, b),
       (-a, -(-(a + b)), -b), (-b, -a, -(-(a + b))), (-(-(a + b)), -b, -a),
       (a, -(a + b), b), (-(a + b), b, a), (b, a, -(a + b)),
       (-a, -b, -(-(a + b))), (-b, -(-(a + b)), -a), (-(-(a + b)), -a, -b)} := by rfl

/-- For any partial linear `3`-element starter block `{0, a, a + b}`, `cyclicBaseTriples a b` has
cardinality `12`. -/
theorem cyclicBaseTriples_card {v : ℕ} (a b : ZMod v)
    (hD : ({0, a, a + b} : Finset (ZMod v)).card = 3)
    (hPL : Configuration.PartialLinear (ZMod v) (Configuration.CyclicLine v {0, a, a + b})) :
    (cyclicBaseTriples a b).card = 12 := by
  obtain ⟨d01, d02, d03, d04, d05, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ :=
    cyclicSymmDiffSet_distinct a b hD hPL
  rw [cyclicBaseTriples_def]
  simp only [neg_neg]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      d01, d01.symm, d02, d02.symm, d03, d03.symm, d04, d04.symm, d05, d05.symm,
      d12, d12.symm, d13, d13.symm, d14, d14.symm, d15, d15.symm,
      d23, d23.symm, d24, d24.symm, d25, d25.symm,
      d34, d34.symm, d35, d35.symm, d45, d45.symm,
      false_and, and_false, or_self, not_false_eq_true]

/-- Every element of `cyclicBaseTriples a b` is a zero-sum triple in `(cyclicSymmDiffSet a b)^3`. -/
theorem cyclicBaseTriples_subset_sol {v : ℕ} (a b : ZMod v) :
    cyclicBaseTriples a b ⊆
      (cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b).filter
        fun x : ZMod v × ZMod v × ZMod v ↦ x.1 + x.2.1 + x.2.2 = 0 := by
  intro x hx
  rw [cyclicBaseTriples_def] at hx
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨⟨?_, ?_, ?_⟩, by ring⟩ <;>
    simp only [neg_neg, mem_cyclicSymmDiffSet, true_or, or_true]

private def IsBaseTriple {v : ℕ} (a b x₀ x₁ x₂ : ZMod v) : Prop :=
  (x₀ = a ∧ x₁ = b ∧ x₂ = -(a + b)) ∨ (x₀ = b ∧ x₁ = -(a + b) ∧ x₂ = a) ∨
  (x₀ = -(a + b) ∧ x₁ = a ∧ x₂ = b) ∨ (x₀ = -a ∧ x₁ = a + b ∧ x₂ = -b) ∨
  (x₀ = -b ∧ x₁ = -a ∧ x₂ = a + b) ∨ (x₀ = a + b ∧ x₁ = -b ∧ x₂ = -a) ∨
  (x₀ = a ∧ x₁ = -(a + b) ∧ x₂ = b) ∨ (x₀ = -(a + b) ∧ x₁ = b ∧ x₂ = a) ∨
  (x₀ = b ∧ x₁ = a ∧ x₂ = -(a + b)) ∨ (x₀ = -a ∧ x₁ = -b ∧ x₂ = a + b) ∨
  (x₀ = -b ∧ x₁ = a + b ∧ x₂ = -a) ∨ (x₀ = a + b ∧ x₁ = -a ∧ x₂ = -b)

private lemma mem_cyclicBaseTriples_iff {v : ℕ} (a b x₀ x₁ x₂ : ZMod v) :
    (x₀, x₁, x₂) ∈ cyclicBaseTriples a b ↔ IsBaseTriple a b x₀ x₁ x₂ := by
  simp only [cyclicBaseTriples_def, IsBaseTriple, neg_neg, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]

private lemma isBaseTriple_perm12 {v : ℕ} {a b u₀ u₁ u₂ : ZMod v}
    (h : IsBaseTriple a b u₀ u₁ u₂) : IsBaseTriple a b u₁ u₀ u₂ := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [IsBaseTriple, and_self, true_or, or_true]

private lemma isBaseTriple_perm23 {v : ℕ} {a b u₀ u₁ u₂ : ZMod v}
    (h : IsBaseTriple a b u₀ u₁ u₂) : IsBaseTriple a b u₀ u₂ u₁ := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [IsBaseTriple, and_self, true_or, or_true]

private lemma exists_perm_of_distinct_pairs {α : Type*} (P₀ P₁ P₂ : α → Prop)
    (hcov : ∀ x, P₀ x ∨ P₁ x ∨ P₂ x) {x₀ x₁ x₂ : α}
    (h01 : ¬ (P₀ x₀ ∧ P₀ x₁)) (h02 : ¬ (P₀ x₀ ∧ P₀ x₂)) (h12 : ¬ (P₀ x₁ ∧ P₀ x₂))
    (q01 : ¬ (P₁ x₀ ∧ P₁ x₁)) (q02 : ¬ (P₁ x₀ ∧ P₁ x₂)) (q12 : ¬ (P₁ x₁ ∧ P₁ x₂))
    (r01 : ¬ (P₂ x₀ ∧ P₂ x₁)) (r02 : ¬ (P₂ x₀ ∧ P₂ x₂)) (r12 : ¬ (P₂ x₁ ∧ P₂ x₂)) :
    (P₀ x₀ ∧ P₁ x₁ ∧ P₂ x₂) ∨ (P₀ x₀ ∧ P₁ x₂ ∧ P₂ x₁) ∨
    (P₀ x₁ ∧ P₁ x₀ ∧ P₂ x₂) ∨ (P₀ x₁ ∧ P₁ x₂ ∧ P₂ x₀) ∨
    (P₀ x₂ ∧ P₁ x₀ ∧ P₂ x₁) ∨ (P₀ x₂ ∧ P₁ x₁ ∧ P₂ x₀) := by
  have aux : ∀ {R₀ R₁ R₂ : α → Prop},
      (∀ x, R₀ x ∨ R₁ x ∨ R₂ x) →
      (¬ (R₀ x₀ ∧ R₀ x₁)) → (¬ (R₀ x₀ ∧ R₀ x₂)) →
      (¬ (R₁ x₁ ∧ R₁ x₂)) → (¬ (R₂ x₁ ∧ R₂ x₂)) →
      R₀ x₀ → (R₁ x₁ ∧ R₂ x₂) ∨ (R₁ x₂ ∧ R₂ x₁) := fun hc a01 a02 b12 c12 h0 ↦ by
    rcases hc x₁ with h1 | h1 | h1
    · exact absurd ⟨h0, h1⟩ a01
    · rcases hc x₂ with h2 | h2 | h2
      · exact absurd ⟨h0, h2⟩ a02
      · exact absurd ⟨h1, h2⟩ b12
      · exact Or.inl ⟨h1, h2⟩
    · rcases hc x₂ with h2 | h2 | h2
      · exact absurd ⟨h0, h2⟩ a02
      · exact Or.inr ⟨h2, h1⟩
      · exact absurd ⟨h1, h2⟩ c12
  rcases hcov x₀ with h0 | h0 | h0
  · rcases aux hcov h01 h02 q12 r12 h0 with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨h0, h1, h2⟩
    · exact Or.inr (Or.inl ⟨h0, h2, h1⟩)
  · have hcov1 : ∀ x, P₁ x ∨ P₀ x ∨ P₂ x := fun x ↦ by
      rcases hcov x with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    rcases aux hcov1 q01 q02 h12 r12 h0 with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h0, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h0, h1⟩))))
  · have hcov2 : ∀ x, P₂ x ∨ P₀ x ∨ P₁ x := fun x ↦ by
      rcases hcov x with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    rcases aux hcov2 r01 r02 h12 q12 h0 with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h0⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h0⟩))))

/-- A zero-sum triple in `(cyclicSymmDiffSet a b)^3` lies outside the `12` generic triples
`cyclicBaseTriples a b` if and only if at least two of its coordinates are equal. -/
theorem mem_sol_sdiff_baseTriples_iff {v : ℕ} (a b : ZMod v)
    (hD : ({0, a, a + b} : Finset (ZMod v)).card = 3)
    (hPL : Configuration.PartialLinear (ZMod v) (Configuration.CyclicLine v {0, a, a + b}))
    (x₀ x₁ x₂ : ZMod v) :
    (x₀, x₁, x₂) ∈
      ((cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b ×ˢ cyclicSymmDiffSet a b).filter
        fun x : ZMod v × ZMod v × ZMod v ↦ x.1 + x.2.1 + x.2.2 = 0) \
      cyclicBaseTriples a b ↔
    x₀ ∈ cyclicSymmDiffSet a b ∧ x₁ ∈ cyclicSymmDiffSet a b ∧ x₂ ∈ cyclicSymmDiffSet a b ∧
      x₀ + x₁ + x₂ = 0 ∧ (x₀ = x₁ ∨ x₀ = x₂ ∨ x₁ = x₂) := by
  obtain ⟨h0S, _, _, htwo, _⟩ := cyclicSymmDiffSet_properties a b hD hPL
  obtain ⟨_, d02, _, d04, _, _, d13, _, d15, _, d24, _, _, d35, _⟩ :=
    cyclicSymmDiffSet_distinct a b hD hPL
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    mem_cyclicBaseTriples_iff]
  refine ⟨fun ⟨⟨⟨hx₀, hx₁, hx₂⟩, hsum⟩, hnot⟩ ↦ ⟨hx₀, hx₁, hx₂, hsum, ?_⟩,
    fun ⟨hx₀, hx₁, hx₂, hsum, hrep⟩ ↦ ⟨⟨⟨hx₀, hx₁, hx₂⟩, hsum⟩, fun hmem ↦ ?_⟩⟩
  · by_contra hneq
    push Not at hneq
    rcases hneq with ⟨h01, h02, h12⟩
    let P₀ : ZMod v → Prop := fun u ↦ u = a ∨ u = -a
    let P₁ : ZMod v → Prop := fun u ↦ u = b ∨ u = -b
    let P₂ : ZMod v → Prop := fun u ↦ u = -(a + b) ∨ u = a + b
    have hcov : ∀ u : ZMod v, u ∈ cyclicSymmDiffSet a b → P₀ u ∨ P₁ u ∨ P₂ u := by
      intro u hu
      rw [mem_cyclicSymmDiffSet] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [P₀, P₁, P₂]
    have hp0_ne : ∀ u w : ZMod v, u ≠ w → P₀ u → P₀ w → u + w = 0 := by
      rintro u w hne (rfl | rfl) (rfl | rfl) <;> first | exact absurd rfl hne | ring
    have hp1_ne : ∀ u w : ZMod v, u ≠ w → P₁ u → P₁ w → u + w = 0 := by
      rintro u w hne (rfl | rfl) (rfl | rfl) <;> first | exact absurd rfl hne | ring
    have hp2_ne : ∀ u w : ZMod v, u ≠ w → P₂ u → P₂ w → u + w = 0 := by
      rintro u w hne (rfl | rfl) (rfl | rfl) <;> first | exact absurd rfl hne | ring
    have hcore : ∀ u₀ u₁ u₂ : ZMod v, P₀ u₀ → P₁ u₁ → P₂ u₂ →
        u₀ + u₁ + u₂ = 0 → IsBaseTriple a b u₀ u₁ u₂ := by
      intro u₀ u₁ u₂ h0 h1 h2 hs
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rw [h0, h1, h2] at hs ⊢
      · simp only [IsBaseTriple, and_self, true_or]
      · exact absurd (by linear_combination hs : 2 * (a + b) = 0) (htwo (a + b) (by simp))
      · exact absurd (by linear_combination -hs : 2 * b = 0) (htwo b (by simp))
      · exact absurd (by linear_combination hs : 2 * a = 0) (htwo a (by simp))
      · exact absurd (by linear_combination -hs : 2 * a = 0) (htwo a (by simp))
      · exact absurd (by linear_combination hs : 2 * b = 0) (htwo b (by simp))
      · exact absurd (by linear_combination -hs : 2 * (a + b) = 0) (htwo (a + b) (by simp))
      · simp only [IsBaseTriple, and_self, true_or, or_true]
    let Q₀ : ZMod v → Prop := fun u ↦ P₀ u ∨ u ∉ cyclicSymmDiffSet a b
    have hcov' : ∀ u, Q₀ u ∨ P₁ u ∨ P₂ u := fun u ↦ by
      by_cases hu : u ∈ cyclicSymmDiffSet a b
      · rcases hcov u hu with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr hu)
    have hQ01 : ¬ (Q₀ x₀ ∧ Q₀ x₁) := by
      rintro ⟨h0, h1⟩
      have hz : x₂ = 0 := by
        linear_combination hsum - hp0_ne x₀ x₁ h01
          (h0.resolve_right (· hx₀)) (h1.resolve_right (· hx₁))
      exact h0S (hz ▸ hx₂)
    have hQ02 : ¬ (Q₀ x₀ ∧ Q₀ x₂) := by
      rintro ⟨h0, h2⟩
      have hz : x₁ = 0 := by
        linear_combination hsum - hp0_ne x₀ x₂ h02
          (h0.resolve_right (· hx₀)) (h2.resolve_right (· hx₂))
      exact h0S (hz ▸ hx₁)
    have hQ12 : ¬ (Q₀ x₁ ∧ Q₀ x₂) := by
      rintro ⟨h1, h2⟩
      have hz : x₀ = 0 := by
        linear_combination hsum - hp0_ne x₁ x₂ h12
          (h1.resolve_right (· hx₁)) (h2.resolve_right (· hx₂))
      exact h0S (hz ▸ hx₀)
    have hP101 : ¬ (P₁ x₀ ∧ P₁ x₁) := by
      rintro ⟨h0, h1⟩
      have hz : x₂ = 0 := by linear_combination hsum - hp1_ne x₀ x₁ h01 h0 h1
      exact h0S (hz ▸ hx₂)
    have hP102 : ¬ (P₁ x₀ ∧ P₁ x₂) := by
      rintro ⟨h0, h2⟩
      have hz : x₁ = 0 := by linear_combination hsum - hp1_ne x₀ x₂ h02 h0 h2
      exact h0S (hz ▸ hx₁)
    have hP112 : ¬ (P₁ x₁ ∧ P₁ x₂) := by
      rintro ⟨h1, h2⟩
      have hz : x₀ = 0 := by linear_combination hsum - hp1_ne x₁ x₂ h12 h1 h2
      exact h0S (hz ▸ hx₀)
    have hP201 : ¬ (P₂ x₀ ∧ P₂ x₁) := by
      rintro ⟨h0, h1⟩
      have hz : x₂ = 0 := by linear_combination hsum - hp2_ne x₀ x₁ h01 h0 h1
      exact h0S (hz ▸ hx₂)
    have hP202 : ¬ (P₂ x₀ ∧ P₂ x₂) := by
      rintro ⟨h0, h2⟩
      have hz : x₁ = 0 := by linear_combination hsum - hp2_ne x₀ x₂ h02 h0 h2
      exact h0S (hz ▸ hx₁)
    have hP212 : ¬ (P₂ x₁ ∧ P₂ x₂) := by
      rintro ⟨h1, h2⟩
      have hz : x₀ = 0 := by linear_combination hsum - hp2_ne x₁ x₂ h12 h1 h2
      exact h0S (hz ▸ hx₀)
    rcases exists_perm_of_distinct_pairs Q₀ P₁ P₂ hcov' hQ01 hQ02 hQ12
      hP101 hP102 hP112 hP201 hP202 hP212
      with ⟨h0, h1, h2⟩ | ⟨h0, h2, h1⟩ | ⟨h1, h0, h2⟩ | ⟨h1, h2, h0⟩ | ⟨h2, h0, h1⟩ | ⟨h2, h1, h0⟩
    · exact hnot (hcore x₀ x₁ x₂ (h0.resolve_right (· hx₀)) h1 h2 hsum)
    · exact hnot (isBaseTriple_perm23
        (hcore x₀ x₂ x₁ (h0.resolve_right (· hx₀)) h2 h1 (by linear_combination hsum)))
    · exact hnot (isBaseTriple_perm12
        (hcore x₁ x₀ x₂ (h1.resolve_right (· hx₁)) h0 h2 (by linear_combination hsum)))
    · exact hnot (isBaseTriple_perm12 (isBaseTriple_perm23
        (hcore x₁ x₂ x₀ (h1.resolve_right (· hx₁)) h2 h0 (by linear_combination hsum))))
    · exact hnot (isBaseTriple_perm23 (isBaseTriple_perm12
        (hcore x₂ x₀ x₁ (h2.resolve_right (· hx₂)) h0 h1 (by linear_combination hsum))))
    · exact hnot (isBaseTriple_perm12 (isBaseTriple_perm23 (isBaseTriple_perm12
        (hcore x₂ x₁ x₀ (h2.resolve_right (· hx₂)) h1 h0 (by linear_combination hsum)))))
  · rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hrep with h | h | h
    all_goals first
      | exact d02 h | exact d02 h.symm | exact d04 h | exact d04 h.symm
      | exact d13 h | exact d13 h.symm | exact d15 h | exact d15 h.symm
      | exact d24 h | exact d24 h.symm | exact d35 h | exact d35 h.symm

end BaseTriplesAndRepeats

end Papers.arxiv_2108_06795

end
