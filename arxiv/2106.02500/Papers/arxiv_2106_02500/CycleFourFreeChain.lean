module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda, "On
   the difference between proximity and other distance parameters in triangle-free graphs and
   $C_4$-free graphs", arXiv:2106.02500 (v1), https://arxiv.org/abs/2106.02500. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2106_02500.Defs
public import Papers.arxiv_2106_02500.ProjectivePolarityGraph

import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_02500.IntroductionAouchicheHansen
import Papers.arxiv_2106_02500.IntroductionBounds
import Papers.arxiv_2106_02500.IntroductionRadiusAH
import Papers.arxiv_2106_02500.RadiusProximity
import Papers.arxiv_2106_02500.RemotenessDiam

/-!
# Chained $C_4$-Free Polarity Graphs $H_{q, k}$ and Asymptotic Sharpness Bounds

This module formalizes the chained Erdős–Pach–Pollack–Tuza $C_4$-free graph family $H_{q, k}$
obtained by linking $k$ disjoint copies of the punctured polarity graph $H_q' = H_q - z - M$ via
bridge edges $v_i u_{i+1}$, from Dankelmann and Mafunda, *On the difference between proximity and
other distance parameters in triangle-free graphs and $C_4$-free graphs* (`arXiv:2106.02500v1`),
together with exact shortest-path distances, diameter $5k - 1$, radius $\frac{5}{2} k$, explicit
$\mathcal{O}(1)$ proximity and remoteness asymptotics, the asymptotic $n$-coefficient ratio limit
as $\delta \to \infty$, the characteristic-$2$ minimum-degree counterexample on $H_{4, k}$, and
joint intended-domain non-vacuity witnesses over $\mathbb{F}_5$ and $\mathbb{F}_4$, under standard
Lean axioms.

## Main declarations

* Chained $C_4$-free polarity graph $H_{q, k}$: `chainedOrthogonalityGraph`,
  `chainedOrthogonalityGraph_def`, `chainedOrthogonalityGraph_adj`,
  `instDecidableRelChainedOrthogonalityGraphAdj`, `card_chainedOrthogonalityGraph`,
  `card_chainedOrthogonalityGraph_eq_delta`, `cycleFour_free_chainedOrthogonalityGraph`.
* Degree, minimum degree, and characteristic-$2$ counterexample:
  `IsChainBridgeVertex`, `isChainBridgeVertex_def`, `isChainBridgeVertex_iff`,
  `instDecidableIsChainBridgeVertex`, `degree_chainedOrthogonalityGraph`,
  `minDegree_chainedOrthogonalityGraph`,
  `minDegree_chainedOrthogonalityGraph_eq_card_of_no_selfOrthogonal`,
  `exists_charTwo_chained_minDegree_ne`.
* Exact distances, connectedness, diameter, and radius:
  `connected_chainedOrthogonalityGraph`, `dist_chainedOrthogonalityGraph_same`,
  `dist_chainedOrthogonalityGraph_lt`, `diam_chainedOrthogonalityGraph`,
  `graphRadius_chainedOrthogonalityGraph_even`,
  `coe_graphRadius_chainedOrthogonalityGraph_even`.
* Explicit $\mathcal{O}(1)$ proximity/remoteness sharpness bounds and asymptotic ratio:
  `proximity_chainedOrthogonalityGraph_bound`, `remoteness_chainedOrthogonalityGraph_bound`,
  `remoteness_sub_proximity_chainedOrthogonalityGraph_bound`,
  `diam_sub_proximity_chainedOrthogonalityGraph_bound`,
  `radius_sub_proximity_chainedOrthogonalityGraph_bound`, `tendsto_cycleFour_ball_coeff_ratio`.
* Joint intended-domain non-vacuity witnesses:
  `nonVacuous_cycleFour_free_zmod5`, `nonVacuous_cycleFour_free_gf4`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.02500v1`):
* Section 3, Example 3.2 (``, lines 464–483): `chainedOrthogonalityGraph`,
  `card_chainedOrthogonalityGraph_eq_delta`, `cycleFour_free_chainedOrthogonalityGraph`,
  `minDegree_chainedOrthogonalityGraph`, `diam_chainedOrthogonalityGraph`,
  `graphRadius_chainedOrthogonalityGraph_even`, `proximity_chainedOrthogonalityGraph_bound`,
  `remoteness_chainedOrthogonalityGraph_bound`,
  `remoteness_sub_proximity_chainedOrthogonalityGraph_bound`,
  `tendsto_cycleFour_ball_coeff_ratio`.
* Section 4 sharpness remark (lines 744–745):
  `diam_sub_proximity_chainedOrthogonalityGraph_bound`.
* Section 5 sharpness remark (lines 979–980):
  `radius_sub_proximity_chainedOrthogonalityGraph_bound`.

## Formalization Notes

In `arXiv:2106.02500v1`, Section 3, Example 3.2 (lines 462–469), when $\mathrm{char}(\mathbb{F}_q)
= 2$ and neither $u$ nor $v$ is chosen to be the nucleus $[1 : 1 : 1]$, the chained graph
$H_{q, k}$ ($k \ge 1$) has minimum degree $q = \delta + 1$ rather than $\delta = q - 1$
(`exists_charTwo_chained_minDegree_ne`). Choosing $z, u, v$ via
`exists_valid_puncture_of_four_le_card` gives $\delta(H_{q, k}) = q - 1 = \delta$ for all prime
powers $q \ge 4$ (`minDegree_chainedOrthogonalityGraph`, `nonVacuous_cycleFour_free_gf4`).
-/

public section

open scoped BigOperators Finset LinearAlgebra.Projectivization

namespace Papers.arxiv_2106_02500

/-! ### 1. Definition, Cardinality, $C_4$-Freeness, and Minimum Degree of $H_{q, k}$ -/

section ChainedGraph

/-- Scoped primality fact for $5$, enabling field structure on `ZMod 5`. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Chained $C_4$-free polarity graph $H_{q, k}$ on $k$ disjoint copies of
`puncturedOrthogonalityGraph F z u v`, obtained by adding bridge edges joining $(i, v)$ to
$(i + 1, u)$ for $0 \le i < k - 1$. -/
def chainedOrthogonalityGraph (F : Type*) [Field F]
    (z u v : Projectivization F (Fin 3 → F)) (k : ℕ) :
    SimpleGraph (Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) where
  Adj a b :=
    (a.1 = b.1 ∧ (puncturedOrthogonalityGraph F z u v).Adj a.2 b.2) ∨
    (a.1.val + 1 = b.1.val ∧ a.2.1 = v ∧ b.2.1 = u) ∨
    (b.1.val + 1 = a.1.val ∧ b.2.1 = v ∧ a.2.1 = u)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨-, h2⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    · exact (puncturedOrthogonalityGraph F z u v).loopless.irrefl a.2 h2
    · omega
    · omega⟩

/-- Definitional adjacency characterization of `chainedOrthogonalityGraph`. -/
theorem chainedOrthogonalityGraph_def {F : Type*} [Field F]
    (z u v : Projectivization F (Fin 3 → F)) (k : ℕ)
    {a b : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}} :
    (chainedOrthogonalityGraph F z u v k).Adj a b ↔
      (a.1 = b.1 ∧ (puncturedOrthogonalityGraph F z u v).Adj a.2 b.2) ∨
      (a.1.val + 1 = b.1.val ∧ a.2.1 = v ∧ b.2.1 = u) ∨
      (b.1.val + 1 = a.1.val ∧ b.2.1 = v ∧ a.2.1 = u) := by rfl

/-- Explicit adjacency characterization of `chainedOrthogonalityGraph`. -/
@[simp, grind =] theorem chainedOrthogonalityGraph_adj {F : Type*} [Field F]
    (z u v : Projectivization F (Fin 3 → F)) (k : ℕ)
    (a b : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) :
    (chainedOrthogonalityGraph F z u v k).Adj a b ↔
      (a.1 = b.1 ∧ (puncturedOrthogonalityGraph F z u v).Adj a.2 b.2) ∨
      (a.1.val + 1 = b.1.val ∧ a.2.1 = v ∧ b.2.1 = u) ∨
      (b.1.val + 1 = a.1.val ∧ b.2.1 = v ∧ a.2.1 = u) := by rfl

/-- Classical decidability of adjacency in `chainedOrthogonalityGraph F z u v k`. -/
noncomputable instance instDecidableRelChainedOrthogonalityGraphAdj {F : Type*} [Field F]
    (z u v : Projectivization F (Fin 3 → F)) (k : ℕ) :
    DecidableRel (chainedOrthogonalityGraph F z u v k).Adj := Classical.decRel _

/-- Order of `chainedOrthogonalityGraph F z u v k` in terms of $q = |F|$: $k(q^2 + q)$. -/
theorem card_chainedOrthogonalityGraph (F : Type*) [Field F] [Fintype F]
    (z : Projectivization F (Fin 3 → F)) (k : ℕ) :
    Fintype.card (Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) =
      k * (Fintype.card F ^ 2 + Fintype.card F) := by
  rw [Fintype.card_prod, Fintype.card_fin, card_puncturedProj_fin3]

/-- Order of `chainedOrthogonalityGraph F z u v k` in terms of $\delta = |F| - 1$:
$k(\delta^2 + 3\delta + 2)$. -/
theorem card_chainedOrthogonalityGraph_eq_delta (F : Type*) [Field F] [Fintype F]
    (z : Projectivization F (Fin 3 → F)) (k : ℕ) {δ : ℕ}
    (hδ : Fintype.card F - 1 = δ) :
    Fintype.card (Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) =
      k * (δ ^ 2 + 3 * δ + 2) := by
  have hq : Fintype.card F = δ + 1 := by
    have := Fintype.one_lt_card (α := F)
    omega
  rw [card_chainedOrthogonalityGraph, hq]
  ring

private lemma chained_adj_val_le {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    {a b : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}}
    (h : (chainedOrthogonalityGraph F z u v k).Adj a b) :
    a.1.val ≤ b.1.val + 1 ∧ b.1.val ≤ a.1.val + 1 := by
  rw [chainedOrthogonalityGraph_adj] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
  · rw [h1]; omega
  · omega
  · omega

private lemma chained_adj_of_lt {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    {a b : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}}
    (h : (chainedOrthogonalityGraph F z u v k).Adj a b) (hlt : a.1.val < b.1.val) :
    a.1.val + 1 = b.1.val ∧ a.2.1 = v ∧ b.2.1 = u := by
  rw [chainedOrthogonalityGraph_adj] at h
  rcases h with ⟨h1, -⟩ | hmid | ⟨h1, -, -⟩
  · rw [h1] at hlt; omega
  · exact hmid
  · omega

private lemma not_chained_c4_max_zero_step {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    (f : (SimpleGraph.cycleGraph 4).Copy (chainedOrthogonalityGraph F z u v k))
    (hmax1 : (f 1).1.val < (f 0).1.val)
    (hmax3 : (f 3).1.val = (f 0).1.val) : False := by
  have h01 : (chainedOrthogonalityGraph F z u v k).Adj (f 1) (f 0) :=
    f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 1 0)
  have h12 : (chainedOrthogonalityGraph F z u v k).Adj (f 1) (f 2) :=
    f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2)
  have h23 : (chainedOrthogonalityGraph F z u v k).Adj (f 2) (f 3) :=
    f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)
  obtain ⟨h10_val, -, h0u⟩ := chained_adj_of_lt h01 hmax1
  have h2_le := (chained_adj_val_le h12).2
  have h3_le := (chained_adj_val_le h23).2
  have h2_cases : (f 2).1.val = (f 0).1.val ∨ (f 2).1.val < (f 0).1.val := by omega
  rcases h2_cases with h2_eq | h2_lt
  · obtain ⟨-, -, h2u⟩ := chained_adj_of_lt h12 (by omega)
    have hf20 : f 2 = f 0 := Prod.ext (Fin.ext h2_eq) (Subtype.ext (h2u.trans h0u.symm))
    exact f.injective.ne (by decide : (2 : Fin 4) ≠ 0) hf20
  · obtain ⟨-, -, h3u⟩ := chained_adj_of_lt h23 (by omega)
    have hf30 : f 3 = f 0 := Prod.ext (Fin.ext hmax3) (Subtype.ext (h3u.trans h0u.symm))
    exact f.injective.ne (by decide : (3 : Fin 4) ≠ 0) hf30

/-- The chained polarity graph `chainedOrthogonalityGraph F z u v k` is $C_4$-free for every field
`F`, vertices `z, u, v`, and chain length `k`. -/
theorem cycleFour_free_chainedOrthogonalityGraph (F : Type*) [Field F]
    (z u v : Projectivization F (Fin 3 → F)) (k : ℕ) :
    (SimpleGraph.cycleGraph 4).Free (chainedOrthogonalityGraph F z u v k) := by
  rintro ⟨c⟩
  by_cases hall : (c 0).1 = (c 1).1 ∧ (c 1).1 = (c 2).1 ∧ (c 2).1 = (c 3).1
  · have hsame : ∀ i : Fin 4, (c i).1 = (c 0).1 := fun i ↦ by
      fin_cases i <;> [rfl; exact hall.1.symm; exact (hall.1.trans hall.2.1).symm;
        exact (hall.1.trans (hall.2.1.trans hall.2.2)).symm]
    let hom : SimpleGraph.cycleGraph 4 →g puncturedOrthogonalityGraph F z u v :=
      { toFun := fun i ↦ (c i).2
        map_rel' := fun {i j} hadj ↦ by
          have h := c.toHom.map_adj hadj
          rw [chainedOrthogonalityGraph_adj] at h
          have hij1 : (c i).1 = (c j).1 := (hsame i).trans (hsame j).symm
          rcases h with ⟨-, h2⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
          · exact h2
          · change (c i).1.val + 1 = (c j).1.val at h1; rw [hij1] at h1; omega
          · change (c j).1.val + 1 = (c i).1.val at h1; rw [hij1] at h1; omega }
    exact cycleFour_free_puncturedOrthogonalityGraph F z u v
      ⟨⟨hom, fun i j hij ↦ c.injective (Prod.ext ((hsame i).trans (hsame j).symm) hij)⟩⟩
  · obtain ⟨r, -, hr_max⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin 4 ↦ (c i).1.val) Finset.univ_nonempty
    let rotHom : SimpleGraph.cycleGraph 4 →g SimpleGraph.cycleGraph 4 :=
      { toFun := fun i ↦ i + r
        map_rel' := fun {i j} ↦ by
          fin_cases r <;> fin_cases i <;> fin_cases j <;> decide }
    let f : (SimpleGraph.cycleGraph 4).Copy (chainedOrthogonalityGraph F z u v k) :=
      ⟨c.toHom.comp rotHom, c.injective.comp (add_left_injective r)⟩
    have hf_le : ∀ i : Fin 4, (f i).1.val ≤ (f 0).1.val := fun i ↦ by
      change (c (i + r)).1.val ≤ (c (0 + r)).1.val
      rw [zero_add]
      exact hr_max (i + r) (Finset.mem_univ _)
    have hnot_all_f : ¬ ((f 1).1.val = (f 0).1.val ∧ (f 2).1.val = (f 0).1.val ∧
        (f 3).1.val = (f 0).1.val) := by
      rintro ⟨h1, h2, h3⟩
      apply hall
      have h0r : (f 0).1 = (c r).1 := by
        change (c (0 + r)).1 = (c r).1
        rw [zero_add]
      have hf_eq : ∀ i : Fin 4, (c (i + r)).1 = (c r).1 := fun i ↦ by
        fin_cases i
        · simp
        · exact (Fin.ext h1).trans h0r
        · exact (Fin.ext h2).trans h0r
        · exact (Fin.ext h3).trans h0r
      have hc_eq : ∀ j : Fin 4, (c j).1 = (c r).1 := fun j ↦ by
        simpa using hf_eq (j - r)
      exact ⟨(hc_eq 0).trans (hc_eq 1).symm, (hc_eq 1).trans (hc_eq 2).symm,
        (hc_eq 2).trans (hc_eq 3).symm⟩
    have h1_cases : (f 1).1.val < (f 0).1.val ∨ (f 1).1.val = (f 0).1.val :=
      lt_or_eq_of_le (hf_le 1)
    have h3_cases : (f 3).1.val < (f 0).1.val ∨ (f 3).1.val = (f 0).1.val :=
      lt_or_eq_of_le (hf_le 3)
    rcases h1_cases with h1_lt | h1_eq <;> rcases h3_cases with h3_lt | h3_eq
    · have h10 : (chainedOrthogonalityGraph F z u v k).Adj (f 1) (f 0) :=
        f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 1 0)
      have h30 : (chainedOrthogonalityGraph F z u v k).Adj (f 3) (f 0) :=
        f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 3 0)
      obtain ⟨h1v, h1_2, -⟩ := chained_adj_of_lt h10 h1_lt
      obtain ⟨h3v, h3_2, -⟩ := chained_adj_of_lt h30 h3_lt
      have hf13 : f 1 = f 3 :=
        Prod.ext (Fin.ext (by omega)) (Subtype.ext (h1_2.trans h3_2.symm))
      exact f.injective.ne (by decide : (1 : Fin 4) ≠ 3) hf13
    · exact not_chained_c4_max_zero_step f h1_lt h3_eq
    · let reflHom : SimpleGraph.cycleGraph 4 →g SimpleGraph.cycleGraph 4 :=
        { toFun := fun i ↦ -i
          map_rel' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide }
      let f' : (SimpleGraph.cycleGraph 4).Copy (chainedOrthogonalityGraph F z u v k) :=
        ⟨f.toHom.comp reflHom, f.injective.comp neg_injective⟩
      have hf'1 : (f' 1).1.val < (f' 0).1.val := by
        change (f (-1)).1.val < (f (-0)).1.val
        exact h3_lt
      have hf'3 : (f' 3).1.val = (f' 0).1.val := by
        change (f (-3)).1.val = (f (-0)).1.val
        exact h1_eq
      exact not_chained_c4_max_zero_step f' hf'1 hf'3
    · have h2_lt : (f 2).1.val < (f 0).1.val :=
        lt_of_le_of_ne (hf_le 2) (fun h2_eq ↦ hnot_all_f ⟨h1_eq, h2_eq, h3_eq⟩)
      have h21 : (chainedOrthogonalityGraph F z u v k).Adj (f 2) (f 1) :=
        f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 1)
      have h23 : (chainedOrthogonalityGraph F z u v k).Adj (f 2) (f 3) :=
        f.toHom.map_adj (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)
      obtain ⟨-, -, h1u⟩ := chained_adj_of_lt h21 (by omega)
      obtain ⟨-, -, h3u⟩ := chained_adj_of_lt h23 (by omega)
      have hf13 : f 1 = f 3 :=
        Prod.ext (Fin.ext (h1_eq.trans h3_eq.symm)) (Subtype.ext (h1u.trans h3u.symm))
      exact f.injective.ne (by decide : (1 : Fin 4) ≠ 3) hf13

/-- Predicate characterizing vertices of `chainedOrthogonalityGraph F z u v k` incident to a
cross-copy bridge edge. -/
def IsChainBridgeVertex {F : Type*} [Field F] {z : Projectivization F (Fin 3 → F)}
    (u v : Projectivization F (Fin 3 → F)) (k : ℕ)
    (a : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) : Prop :=
  (a.1.val + 1 < k ∧ a.2.1 = v) ∨ (0 < a.1.val ∧ a.2.1 = u)

/-- Definitional expansion of `IsChainBridgeVertex`. -/
theorem isChainBridgeVertex_def {F : Type*} [Field F] {z : Projectivization F (Fin 3 → F)}
    (u v : Projectivization F (Fin 3 → F)) (k : ℕ)
    (a : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) :
    IsChainBridgeVertex u v k a =
      ((a.1.val + 1 < k ∧ a.2.1 = v) ∨ (0 < a.1.val ∧ a.2.1 = u)) := by rfl

/-- Logical characterization of `IsChainBridgeVertex`. -/
@[simp, grind =] theorem isChainBridgeVertex_iff {F : Type*} [Field F]
    {z : Projectivization F (Fin 3 → F)}
    (u v : Projectivization F (Fin 3 → F)) (k : ℕ)
    (a : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) :
    IsChainBridgeVertex u v k a ↔
      (a.1.val + 1 < k ∧ a.2.1 = v) ∨ (0 < a.1.val ∧ a.2.1 = u) := by rfl

/-- Classical decidability of `IsChainBridgeVertex`. -/
noncomputable instance instDecidableIsChainBridgeVertex {F : Type*} [Field F]
    {z : Projectivization F (Fin 3 → F)}
    (u v : Projectivization F (Fin 3 → F)) (k : ℕ)
    (a : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) :
    Decidable (IsChainBridgeVertex u v k a) := Classical.propDecidable _

/-- Exact vertex degree formula in `chainedOrthogonalityGraph F z u v k` when `z` is
self-orthogonal and `u ≠ v` are neighbors of `z` in `orthogonalityGraph F`. -/
theorem degree_chainedOrthogonalityGraph {F : Type*} [Field F] [Finite F]
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (a : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) :
    (chainedOrthogonalityGraph F z u v k).degree a =
      (puncturedOrthogonalityGraph F z u v).degree a.2 +
        if IsChainBridgeVertex u v k a then 1 else 0 := by
  classical
  let G := chainedOrthogonalityGraph F z u v k
  let H' := puncturedOrthogonalityGraph F z u v
  let pu : {w // w ≠ z} := ⟨u, hu.ne.symm⟩
  let pv : {w // w ≠ z} := ⟨v, hv.ne.symm⟩
  rw [← G.card_neighborSet_eq_degree, ← H'.card_neighborSet_eq_degree]
  by_cases hbr : IsChainBridgeVertex u v k a
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbr h)]
    rcases isChainBridgeVertex_iff u v k a |>.mp hbr with ⟨hnext, hav⟩ | ⟨hprev, hau⟩
    · let b₀ : Fin k × {w // w ≠ z} := (⟨a.1.val + 1, hnext⟩, pu)
      have hb₀ : G.Adj a b₀ := Or.inr (Or.inl ⟨rfl, hav, rfl⟩)
      let e : H'.neighborSet a.2 ⊕ Unit ≃ G.neighborSet a :=
        { toFun := Sum.elim (fun y ↦ ⟨(a.1, y.1), Or.inl ⟨rfl, y.2⟩⟩) (fun _ ↦ ⟨b₀, hb₀⟩)
          invFun := fun y ↦
            if h1 : y.1.1 = a.1 then
              Sum.inl ⟨y.1.2, by
                rcases y.2 with ⟨-, h2⟩ | ⟨hstep, -, -⟩ | ⟨hstep, -, -⟩
                · exact h2
                · rw [h1] at hstep; omega
                · rw [h1] at hstep; omega⟩
            else Sum.inr ()
          left_inv := fun s ↦ by
            rcases s with y | ⟨⟩
            · simp
            · dsimp only [Sum.elim_inr]
              split_ifs with h1
              · have := congrArg Fin.val h1; dsimp [b₀] at this; omega
              · rfl
          right_inv := fun y ↦ by
            dsimp only
            split_ifs with h1
            · exact SetCoe.ext (Prod.ext h1.symm rfl)
            · apply SetCoe.ext
              dsimp only [Sum.elim_inr, b₀]
              rcases y.2 with ⟨heq, -⟩ | ⟨hstep, -, hyu⟩ | ⟨hstep, -, hau'⟩
              · exact absurd heq.symm h1
              · exact Prod.ext (Fin.ext hstep) (Subtype.ext hyu.symm)
              · exact absurd (hav.symm.trans hau') huv.symm }
      have hcard := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_unit] at hcard
      exact hcard.symm
    · let b₀ : Fin k × {w // w ≠ z} := (⟨a.1.val - 1, by omega⟩, pv)
      have hb₀ : G.Adj a b₀ := Or.inr (Or.inr ⟨by dsimp [b₀]; omega, rfl, hau⟩)
      let e : H'.neighborSet a.2 ⊕ Unit ≃ G.neighborSet a :=
        { toFun := Sum.elim (fun y ↦ ⟨(a.1, y.1), Or.inl ⟨rfl, y.2⟩⟩) (fun _ ↦ ⟨b₀, hb₀⟩)
          invFun := fun y ↦
            if h1 : y.1.1 = a.1 then
              Sum.inl ⟨y.1.2, by
                rcases y.2 with ⟨-, h2⟩ | ⟨hstep, -, -⟩ | ⟨hstep, -, -⟩
                · exact h2
                · rw [h1] at hstep; omega
                · rw [h1] at hstep; omega⟩
            else Sum.inr ()
          left_inv := fun s ↦ by
            rcases s with y | ⟨⟩
            · simp
            · dsimp only [Sum.elim_inr]
              split_ifs with h1
              · have := congrArg Fin.val h1; dsimp [b₀] at this; omega
              · rfl
          right_inv := fun y ↦ by
            dsimp only
            split_ifs with h1
            · exact SetCoe.ext (Prod.ext h1.symm rfl)
            · apply SetCoe.ext
              dsimp only [Sum.elim_inr, b₀]
              rcases y.2 with ⟨heq, -⟩ | ⟨hstep, hav', -⟩ | ⟨hstep, hyv, -⟩
              · exact absurd heq.symm h1
              · exact absurd (hau.symm.trans hav') huv
              · exact Prod.ext (Fin.ext (by dsimp only; omega)) (Subtype.ext hyv.symm) }
      have hcard := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_unit] at hcard
      exact hcard.symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbr), add_zero]
    rw [isChainBridgeVertex_iff] at hbr
    push Not at hbr
    let e : H'.neighborSet a.2 ≃ G.neighborSet a :=
      { toFun := fun y ↦ ⟨(a.1, y.1), Or.inl ⟨rfl, y.2⟩⟩
        invFun := fun y ↦ ⟨y.1.2, by
          rcases y.2 with ⟨-, h2⟩ | ⟨hstep, hav, -⟩ | ⟨hstep, -, hau⟩
          · exact h2
          · exact absurd hav (hbr.1 (by have := y.1.1.isLt; omega))
          · exact absurd hau (hbr.2 (by omega))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun y ↦ by
          apply SetCoe.ext
          dsimp only
          rcases y.2 with ⟨heq, -⟩ | ⟨hstep, hav, -⟩ | ⟨hstep, -, hau⟩
          · exact Prod.ext heq rfl
          · exact absurd hav (hbr.1 (by have := y.1.1.isLt; omega))
          · exact absurd hau (hbr.2 (by omega)) }
    exact (Fintype.card_congr e).symm

/-- When some self-orthogonal vertex `y ≠ z` is adjacent to `u` or `v` in `orthogonalityGraph F`,
`chainedOrthogonalityGraph F z u v k` ($k \ge 1$) has minimum degree $|F| - 1$. -/
theorem minDegree_chainedOrthogonalityGraph {F : Type*} [Field F] [Fintype F]
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    (hk : 1 ≤ k) (hz : IsSelfOrthogonal z)
    (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (hex : ∃ y : Projectivization F (Fin 3 → F), y ≠ z ∧ IsSelfOrthogonal y ∧
      ((orthogonalityGraph F).Adj u y ∨ (orthogonalityGraph F).Adj v y)) :
    (chainedOrthogonalityGraph F z u v k).minDegree = Fintype.card F - 1 := by
  let G := chainedOrthogonalityGraph F z u v k
  let H' := puncturedOrthogonalityGraph F z u v
  have hmin_H' : H'.minDegree = Fintype.card F - 1 :=
    (minDegree_puncturedOrthogonalityGraph_eq_sub_one_iff hz hu hv huv).mpr hex
  obtain ⟨y, hyz, hyself, hyuv⟩ := hex
  obtain ⟨hnu_self, hnv_self, -⟩ := punctured_endpoints_not_selfOrthogonal_and_not_adj hz hu hv
  have hyu : y ≠ u := fun h ↦ hnu_self (h ▸ hyself)
  have hyv : y ≠ v := fun h ↦ hnv_self (h ▸ hyself)
  have hzy : ¬ (orthogonalityGraph F).Adj z y := fun hzy ↦
    (punctured_endpoints_not_selfOrthogonal_and_not_adj hz hzy hv).1 hyself
  let a₀ : Fin k × {w // w ≠ z} := (⟨0, hk⟩, ⟨y, hyz⟩)
  have : Nonempty (Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) := ⟨a₀⟩
  have ha₀_deg : G.degree a₀ = Fintype.card F - 1 := by
    rw [degree_chainedOrthogonalityGraph hu hv huv a₀,
      degree_puncturedOrthogonalityGraph hz hu hv huv a₀.2]
    have hnot_br : ¬ IsChainBridgeVertex u v k a₀ := by
      rw [isChainBridgeVertex_iff]; dsimp [a₀]
      push Not; exact ⟨fun _ ↦ hyv, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_br), add_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hzy),
      ite_eq_left_iff.mpr (fun h ↦ absurd hyuv h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hyself h)]
  refine le_antisymm (ha₀_deg ▸ G.minDegree_le_degree a₀) ?_
  refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun a ↦ ?_
  have hle_H' : Fintype.card F - 1 ≤ H'.degree a.2 := hmin_H' ▸ H'.minDegree_le_degree a.2
  rw [degree_chainedOrthogonalityGraph hu hv huv a]
  dsimp only [H'] at hle_H'
  omega

/-- When no self-orthogonal vertex `y ≠ z` is adjacent to `u` or `v`, the chained graph
`chainedOrthogonalityGraph F z u v k` ($k \ge 1$) has minimum degree $|F|$ rather than $|F| - 1$. -/
theorem minDegree_chainedOrthogonalityGraph_eq_card_of_no_selfOrthogonal
    {F : Type*} [Field F] [Fintype F]
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    (hk : 1 ≤ k) (hz : IsSelfOrthogonal z)
    (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (hnone : ¬ ∃ y : Projectivization F (Fin 3 → F), y ≠ z ∧ IsSelfOrthogonal y ∧
      ((orthogonalityGraph F).Adj u y ∨ (orthogonalityGraph F).Adj v y)) :
    (chainedOrthogonalityGraph F z u v k).minDegree = Fintype.card F := by
  let G := chainedOrthogonalityGraph F z u v k
  let H' := puncturedOrthogonalityGraph F z u v
  have hmin_H' : H'.minDegree = Fintype.card F :=
    minDegree_puncturedOrthogonalityGraph_eq_card_of_no_selfOrthogonal hz hu hv huv hnone
  let a₀ : Fin k × {w // w ≠ z} := (⟨0, hk⟩, ⟨u, hu.ne.symm⟩)
  have : Nonempty (Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) := ⟨a₀⟩
  have ha₀_deg : G.degree a₀ = Fintype.card F := by
    rw [degree_chainedOrthogonalityGraph hu hv huv a₀,
      degree_puncturedOrthogonalityGraph hz hu hv huv a₀.2]
    have hnot_br : ¬ IsChainBridgeVertex u v k a₀ := by
      rw [isChainBridgeVertex_iff]; dsimp [a₀]
      push Not; exact ⟨fun _ ↦ huv, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_br), add_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
  refine le_antisymm (ha₀_deg ▸ G.minDegree_le_degree a₀) ?_
  refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun a ↦ ?_
  have hle_H' : Fintype.card F ≤ H'.degree a.2 := hmin_H' ▸ H'.minDegree_le_degree a.2
  rw [degree_chainedOrthogonalityGraph hu hv huv a]
  dsimp only [H'] at hle_H'
  omega

/-- Over $\mathbb{F}_4$ (`GaloisField 2 2`, $q = 4$, $\delta = q - 1 = 3$), for every $k \ge 1$
(in particular $k \ge 2$), choosing neighbors $u, v$ of $z$ that avoid the nucleus `[1 : 1 : 1]`
gives `(chainedOrthogonalityGraph (GaloisField 2 2) z u v k).minDegree = 4` ($\ne 3$). -/
theorem exists_charTwo_chained_minDegree_ne {k : ℕ} (hk : 1 ≤ k) :
    ∃ z u v : Projectivization (GaloisField 2 2) (Fin 3 → GaloisField 2 2),
      IsSelfOrthogonal z ∧
      (orthogonalityGraph (GaloisField 2 2)).Adj z u ∧
      (orthogonalityGraph (GaloisField 2 2)).Adj z v ∧
      u ≠ v ∧
      (chainedOrthogonalityGraph (GaloisField 2 2) z u v k).minDegree = 4 := by
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]
    norm_num
  obtain ⟨z, u, v, hz, hu, hv, huv, hnone, -⟩ := exists_charTwo_nonNucleus_minDegree_ne
  refine ⟨z, u, v, hz, hu, hv, huv, ?_⟩
  rw [minDegree_chainedOrthogonalityGraph_eq_card_of_no_selfOrthogonal hk hz hu hv huv hnone,
    hcard]

end ChainedGraph

/-! ### 2. Exact Distances, Connectedness, Diameter $5k - 1$, and Radius $\frac{5}{2} k$ -/

section ChainMetric

private noncomputable def chainDist {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    (hu : (orthogonalityGraph F).Adj z u) (hv : (orthogonalityGraph F).Adj z v)
    (a b : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) : ℕ :=
  let H' := puncturedOrthogonalityGraph F z u v
  let pu : {w // w ≠ z} := ⟨u, hu.ne.symm⟩
  let pv : {w // w ≠ z} := ⟨v, hv.ne.symm⟩
  if a.1.val = b.1.val then
    H'.dist a.2 b.2
  else if a.1.val < b.1.val then
    H'.dist a.2 pv + 1 + 5 * (b.1.val - a.1.val - 1) + H'.dist pu b.2
  else
    H'.dist a.2 pu + 1 + 5 * (a.1.val - b.1.val - 1) + H'.dist pv b.2

private lemma chainDist_self {F : Type*} [Field F]
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    (hu : (orthogonalityGraph F).Adj z u) (hv : (orthogonalityGraph F).Adj z v)
    (a : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) :
    chainDist hu hv a a = 0 := by
  simp [chainDist]

private lemma chainDist_step_le {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (p q b : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z})
    (hpq : (chainedOrthogonalityGraph F z u v k).Adj p q) :
    chainDist hu hv p b ≤ chainDist hu hv q b + 1 := by
  have hconn' := connected_puncturedOrthogonalityGraph hq hz hu hv huv
  have hend := dist_puncturedOrthogonalityGraph_endpoints hq hz hu hv huv
  have hend_sym : (puncturedOrthogonalityGraph F z u v).dist ⟨v, hv.ne.symm⟩ ⟨u, hu.ne.symm⟩ = 4 :=
    by rw [(puncturedOrthogonalityGraph F z u v).dist_comm]; exact hend
  have hbridge : ∀ (r s : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}),
      r.1.val + 1 = s.1.val → r.2 = ⟨v, hv.ne.symm⟩ → s.2 = ⟨u, hu.ne.symm⟩ →
      chainDist hu hv r b ≤ chainDist hu hv s b + 1 ∧
        chainDist hu hv s b ≤ chainDist hu hv r b + 1 := by
    intro r s hrs hr hs
    dsimp only [chainDist]
    rw [hr, hs]
    by_cases hsb : s.1.val = b.1.val
    · have hrne : r.1.val ≠ b.1.val := by omega
      have hrlt : r.1.val < b.1.val := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrne),
        ite_eq_left_iff.mpr (fun h ↦ absurd hrlt h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hsb h)]
      simp only [SimpleGraph.dist_self]
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsb)]
      by_cases hslt : s.1.val < b.1.val
      · have hrne : r.1.val ≠ b.1.val := by omega
        have hrlt : r.1.val < b.1.val := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrne),
          ite_eq_left_iff.mpr (fun h ↦ absurd hrlt h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hslt h), SimpleGraph.dist_self, hend]
        omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hslt)]
        by_cases hrb : r.1.val = b.1.val
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrb h), SimpleGraph.dist_self]
          omega
        · have hrnlt : ¬ r.1.val < b.1.val := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrb),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hrnlt), SimpleGraph.dist_self, hend_sym]
          omega
  rw [chainedOrthogonalityGraph_adj] at hpq
  rcases hpq with ⟨h1, h2⟩ | ⟨hstep, hpv, hqu⟩ | ⟨hstep, hqv, hpu⟩
  · have hd1 : (puncturedOrthogonalityGraph F z u v).dist p.2 q.2 ≤ 1 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons h2 .nil)
    have htri : ∀ w, (puncturedOrthogonalityGraph F z u v).dist p.2 w ≤
        (puncturedOrthogonalityGraph F z u v).dist q.2 w + 1 := fun w ↦ by
      have ht := hconn'.dist_triangle (u := p.2) (v := q.2) (w := w)
      omega
    dsimp only [chainDist]
    rw [h1]
    split_ifs
    · exact htri b.2
    · have := htri ⟨v, hv.ne.symm⟩; omega
    · have := htri ⟨u, hu.ne.symm⟩; omega
  · exact (hbridge p q hstep (Subtype.ext hpv) (Subtype.ext hqu)).1
  · exact (hbridge q p hstep (Subtype.ext hqv) (Subtype.ext hpu)).2

private lemma exists_walk_eq_chainDist {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (a b : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) :
    ∃ W : (chainedOrthogonalityGraph F z u v k).Walk a b,
      W.length = chainDist hu hv a b := by
  let G := chainedOrthogonalityGraph F z u v k
  let H' := puncturedOrthogonalityGraph F z u v
  let pu : {w // w ≠ z} := ⟨u, hu.ne.symm⟩
  let pv : {w // w ≠ z} := ⟨v, hv.ne.symm⟩
  have hconn' := connected_puncturedOrthogonalityGraph hq hz hu hv huv
  have hend := dist_puncturedOrthogonalityGraph_endpoints hq hz hu hv huv
  have hblock : ∀ (i : Fin k) (x y : {w // w ≠ z}),
      ∃ W : G.Walk (i, x) (i, y), W.length = H'.dist x y := fun i x y ↦ by
    obtain ⟨w, hw⟩ := hconn'.exists_walk_length_eq_dist x y
    let hom : H' →g G := ⟨fun t ↦ (i, t), fun h ↦ Or.inl ⟨rfl, h⟩⟩
    exact ⟨w.map hom, (w.length_map hom).trans hw⟩
  have hspine : ∀ (d : ℕ) (i j : Fin k), 1 ≤ d → i.val + d = j.val →
      ∃ W : G.Walk (i, pv) (j, pu), W.length = 1 + 5 * (d - 1) := by
    intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
      intro i j _ hij
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · have hadj : G.Adj (i, pv) (j, pu) := Or.inr (Or.inl ⟨by omega, rfl, rfl⟩)
        exact ⟨SimpleGraph.Walk.cons hadj .nil, by simp⟩
      · let mid : Fin k := ⟨i.val + d, by have := j.isLt; omega⟩
        obtain ⟨W1, hW1⟩ := ih i mid hdpos rfl
        obtain ⟨W2, hW2⟩ := hblock mid pu pv
        have hadj : G.Adj (mid, pv) (j, pu) := Or.inr (Or.inl ⟨by dsimp [mid]; omega, rfl, rfl⟩)
        refine ⟨W1.append (W2.append (SimpleGraph.Walk.cons hadj .nil)), ?_⟩
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append, hW1, hW2, hend]
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
        omega
  by_cases h1 : a.1.val = b.1.val
  · have hfin : a.1 = b.1 := Fin.ext h1
    obtain ⟨W, hW⟩ := hblock b.1 a.2 b.2
    have ha : (b.1, a.2) = a := Prod.ext hfin.symm rfl
    refine ⟨W.copy ha rfl, ?_⟩
    rw [SimpleGraph.Walk.length_copy, hW]
    dsimp only [chainDist, H']
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
  · by_cases h2 : a.1.val < b.1.val
    · obtain ⟨W1, hW1⟩ := hblock a.1 a.2 pv
      obtain ⟨W2, hW2⟩ := hspine (b.1.val - a.1.val) a.1 b.1 (by omega) (by omega)
      obtain ⟨W3, hW3⟩ := hblock b.1 pu b.2
      refine ⟨W1.append (W2.append W3), ?_⟩
      dsimp only [H', pu, pv] at hW1 hW3
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append, hW1, hW2, hW3]
      dsimp only [chainDist]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
      omega
    · have hlt : b.1.val < a.1.val := by omega
      obtain ⟨W1, hW1⟩ := hblock b.1 b.2 pv
      obtain ⟨W2, hW2⟩ := hspine (a.1.val - b.1.val) b.1 a.1 (by omega) (by omega)
      obtain ⟨W3, hW3⟩ := hblock a.1 pu a.2
      refine ⟨(W1.append (W2.append W3)).reverse, ?_⟩
      dsimp only [H', pu, pv] at hW1 hW3
      rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_append, hW1, hW2, hW3,
        (puncturedOrthogonalityGraph F z u v).dist_comm (u := b.2) (v := ⟨v, hv.ne.symm⟩),
        (puncturedOrthogonalityGraph F z u v).dist_comm (u := ⟨u, hu.ne.symm⟩) (v := a.2)]
      dsimp only [chainDist]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      omega

private lemma dist_eq_chainDist {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (a b : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) :
    (chainedOrthogonalityGraph F z u v k).dist a b = chainDist hu hv a b := by
  obtain ⟨W_up, hW_up⟩ := exists_walk_eq_chainDist hq hz hu hv huv a b
  have hle : (chainedOrthogonalityGraph F z u v k).dist a b ≤ chainDist hu hv a b :=
    hW_up ▸ SimpleGraph.dist_le W_up
  have hwalk_ge : ∀ (x y : Fin k × {w // w ≠ z})
      (W : (chainedOrthogonalityGraph F z u v k).Walk x y),
      chainDist hu hv x y ≤ W.length := by
    intro x y W
    induction W with
    | nil => simp [chainDist_self]
    | @cons p q r hpq W' ih =>
      have hstep := chainDist_step_le hq hz hu hv huv p q r hpq
      simp only [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨W_opt, hW_opt⟩ := W_up.reachable.exists_walk_length_eq_dist
  exact le_antisymm hle (hW_opt ▸ hwalk_ge a b W_opt)

/-- For $|F| \ge 4$ and $k \ge 1$, the chained polarity graph `chainedOrthogonalityGraph F z u v k`
is connected. -/
theorem connected_chainedOrthogonalityGraph {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {k : ℕ} (hk : 1 ≤ k)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v) :
    (chainedOrthogonalityGraph F z u v k).Connected :=
  { preconnected := fun a b ↦ (exists_walk_eq_chainDist hq hz hu hv huv a b).choose.reachable
    nonempty := ⟨(⟨0, hk⟩, ⟨u, hu.ne.symm⟩)⟩ }

/-- Exact distance between two vertices in the same block `i` of
`chainedOrthogonalityGraph F z u v k`: excursions into other blocks never shorten paths. -/
theorem dist_chainedOrthogonalityGraph_same {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (i : Fin k) (x y : {w : Projectivization F (Fin 3 → F) // w ≠ z}) :
    (chainedOrthogonalityGraph F z u v k).dist (i, x) (i, y) =
      (puncturedOrthogonalityGraph F z u v).dist x y := by
  rw [dist_eq_chainDist hq hz hu hv huv]
  simp [chainDist]

/-- Exact cross-block distance in `chainedOrthogonalityGraph F z u v k` when `i.val < j.val`. -/
theorem dist_chainedOrthogonalityGraph_lt {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    {i j : Fin k} (hij : i.val < j.val)
    (x y : {w : Projectivization F (Fin 3 → F) // w ≠ z}) :
    (chainedOrthogonalityGraph F z u v k).dist (i, x) (j, y) =
      (puncturedOrthogonalityGraph F z u v).dist x ⟨v, hv.ne.symm⟩ + 1 +
        5 * (j.val - i.val - 1) +
        (puncturedOrthogonalityGraph F z u v).dist ⟨u, hu.ne.symm⟩ y := by
  rw [dist_eq_chainDist hq hz hu hv huv]
  dsimp only [chainDist]
  have hne : i.val ≠ j.val := Nat.ne_of_lt hij
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]

/-- For $|F| \ge 4$ and $k \ge 1$, the diameter of `chainedOrthogonalityGraph F z u v k` equals
$5k - 1$. -/
theorem diam_chainedOrthogonalityGraph {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {k : ℕ} (hk : 1 ≤ k)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v) :
    (chainedOrthogonalityGraph F z u v k).diam = 5 * k - 1 := by
  let G := chainedOrthogonalityGraph F z u v k
  let H' := puncturedOrthogonalityGraph F z u v
  let pu : {w // w ≠ z} := ⟨u, hu.ne.symm⟩
  let pv : {w // w ≠ z} := ⟨v, hv.ne.symm⟩
  have hconn := connected_chainedOrthogonalityGraph hq hk hz hu hv huv
  have hconn' := connected_puncturedOrthogonalityGraph hq hz hu hv huv
  have hend := dist_puncturedOrthogonalityGraph_endpoints hq hz hu hv huv
  have hdiam' := diam_puncturedOrthogonalityGraph hq hz hu hv huv
  have : Nonempty (Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) := hconn.nonempty
  have hH'_le : ∀ x y : {w // w ≠ z}, H'.dist x y ≤ 4 := fun x y ↦
    hdiam' ▸ SimpleGraph.dist_le_diam hconn'.ediam_ne_top
  let a₀ : Fin k × {w // w ≠ z} := (⟨0, hk⟩, pu)
  let b₀ : Fin k × {w // w ≠ z} := (⟨k - 1, by omega⟩, pv)
  have hextr : G.dist a₀ b₀ = 5 * k - 1 := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have heq : a₀ = (⟨0, by omega⟩, pu) := rfl
      have hbeq : b₀ = (⟨0, by omega⟩, pv) := rfl
      rw [heq, hbeq, dist_chainedOrthogonalityGraph_same hq hz hu hv huv, hend]
    · rw [dist_chainedOrthogonalityGraph_lt hq hz hu hv huv (by dsimp [a₀, b₀]; omega), hend]
      dsimp only [a₀, b₀]
      omega
  have hge : 5 * k - 1 ≤ G.diam := hextr ▸ SimpleGraph.dist_le_diam hconn.ediam_ne_top
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  have hpair_le : G.dist a b ≤ 5 * k - 1 := by
    rw [dist_eq_chainDist hq hz hu hv huv]
    dsimp only [chainDist]
    have ha_lt := a.1.isLt
    have hb_lt := b.1.isLt
    have hd1 := hH'_le a.2 b.2
    have hd2 := hH'_le a.2 pv
    have hd3 := hH'_le pu b.2
    have hd4 := hH'_le a.2 pu
    have hd5 := hH'_le pv b.2
    dsimp only [H', pu, pv] at hd1 hd2 hd3 hd4 hd5
    split_ifs <;> omega
  exact le_antisymm (hab ▸ hpair_le) hge

/-- For $|F| \ge 4$ and even $k \ge 2$, the radius of `chainedOrthogonalityGraph F z u v k` equals
$5(k / 2)$. -/
theorem graphRadius_chainedOrthogonalityGraph_even {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {k : ℕ} (hk : 2 ≤ k) (heven : Even k)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v) :
    graphRadius (chainedOrthogonalityGraph F z u v k) = 5 * (k / 2) := by
  let G := chainedOrthogonalityGraph F z u v k
  let H' := puncturedOrthogonalityGraph F z u v
  let pu : {w // w ≠ z} := ⟨u, hu.ne.symm⟩
  let pv : {w // w ≠ z} := ⟨v, hv.ne.symm⟩
  have hconn := connected_chainedOrthogonalityGraph hq (k := k) (by omega) hz hu hv huv
  have hconn' := connected_puncturedOrthogonalityGraph hq hz hu hv huv
  have hend := dist_puncturedOrthogonalityGraph_endpoints hq hz hu hv huv
  have hdiam' := diam_puncturedOrthogonalityGraph hq hz hu hv huv
  have hH'_le : ∀ x y : {w // w ≠ z}, H'.dist x y ≤ 4 := fun x y ↦
    hdiam' ▸ SimpleGraph.dist_le_diam hconn'.ediam_ne_top
  obtain ⟨m, hm_eq⟩ := heven
  have hm_div : k / 2 = m := by omega
  have hm_pos : 1 ≤ m := by omega
  rw [hm_div]
  let c : Fin k × {w // w ≠ z} := (⟨m - 1, by omega⟩, pv)
  have hrad_le : graphRadius G ≤ 5 * m := by
    refine graphRadius_le_of_forall_dist_le hconn (u := c) fun b ↦ ?_
    rw [dist_eq_chainDist hq hz hu hv huv]
    have hb_lt := b.1.isLt
    have hd1 := hH'_le pv b.2
    have hd2 := hH'_le pu b.2
    have hd3 := hH'_le pv pu
    have hd0 : H'.dist pv pv = 0 := SimpleGraph.dist_self
    dsimp only [chainDist, c, H', pu, pv] at hd1 hd2 hd3 hd0 ⊢
    split_ifs <;> omega
  have hrad_ge : 5 * m ≤ graphRadius G := by
    rw [le_graphRadius_iff_of_connected hconn]
    intro a
    by_cases ha : a.1.val < m
    · let bR : Fin k × {w // w ≠ z} := (⟨k - 1, by omega⟩, pv)
      have hlt : a.1.val < bR.1.val := by dsimp [bR]; omega
      have hdist : 5 * m ≤ G.dist a bR := by
        have hstep := dist_chainedOrthogonalityGraph_lt hq hz hu hv huv hlt a.2 pv
        dsimp only [bR] at hstep ⊢
        rw [hstep, hend]
        omega
      calc ((5 * m : ℕ) : ℕ∞) ≤ (G.dist a bR : ℕ∞) := Nat.cast_le.mpr hdist
        _ = G.edist a bR := (hconn a bR).coe_dist_eq_edist
        _ ≤ G.eccent a := G.edist_le_eccent
    · let bL : Fin k × {w // w ≠ z} := (⟨0, by omega⟩, pu)
      have hlt : bL.1.val < a.1.val := by dsimp [bL]; omega
      have hdist : 5 * m ≤ G.dist a bL := by
        rw [G.dist_comm]
        have hstep := dist_chainedOrthogonalityGraph_lt hq hz hu hv huv hlt pu a.2
        dsimp only [bL] at hstep ⊢
        rw [hstep, hend]
        omega
      calc ((5 * m : ℕ) : ℕ∞) ≤ (G.dist a bL : ℕ∞) := Nat.cast_le.mpr hdist
        _ = G.edist a bL := (hconn a bL).coe_dist_eq_edist
        _ ≤ G.eccent a := G.edist_le_eccent
  exact le_antisymm hrad_le hrad_ge

/-- Real-cast formulation of the radius $\mathrm{rad}(H_{q, k}) = \frac{5}{2} k$ for even
$k \ge 2$. -/
theorem coe_graphRadius_chainedOrthogonalityGraph_even {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {k : ℕ} (hk : 2 ≤ k) (heven : Even k)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v) :
    (graphRadius (chainedOrthogonalityGraph F z u v k) : ℝ) = (5 / 2 : ℝ) * (k : ℝ) := by
  rw [graphRadius_chainedOrthogonalityGraph_even hq hk heven hz hu hv huv]
  obtain ⟨m, rfl⟩ := heven
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  push_cast
  ring

end ChainMetric

/-! ### 3. Explicit $\mathcal{O}(1)$ Proximity/Remoteness Asymptotics and Coefficient Ratio -/

section SharpnessBounds

private lemma two_mul_sum_range_id (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, i = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; ring

private lemma two_mul_sum_fin_natAbs {m : ℕ} (i : Fin (2 * m)) :
    2 * ∑ j : Fin (2 * m), ((i.val : ℤ) - (j.val : ℤ)).natAbs =
      i.val * (i.val + 1) + (2 * m - i.val) * (2 * m - 1 - i.val) := by
  have hsplit : ∑ j : Fin (2 * m), ((i.val : ℤ) - (j.val : ℤ)).natAbs =
      ∑ j ∈ Finset.range (2 * m), ((i.val : ℤ) - (j : ℤ)).natAbs :=
    Fin.sum_univ_eq_sum_range (fun j ↦ ((i.val : ℤ) - (j : ℤ)).natAbs) (2 * m)
  rw [hsplit]
  have hi_le : i.val ≤ 2 * m := le_of_lt i.isLt
  rw [← Finset.sum_range_add_sum_Ico _ hi_le]
  have hleft : ∑ j ∈ Finset.range i.val, ((i.val : ℤ) - (j : ℤ)).natAbs =
      ∑ a ∈ Finset.range i.val, (a + 1) := by
    have hcongr : ∑ j ∈ Finset.range i.val, ((i.val : ℤ) - (j : ℤ)).natAbs =
        ∑ j ∈ Finset.range i.val, (i.val - 1 - j + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      omega
    rw [hcongr]
    exact Finset.sum_range_reflect (fun a ↦ a + 1) i.val
  have hright : ∑ j ∈ Finset.Ico i.val (2 * m), ((i.val : ℤ) - (j : ℤ)).natAbs =
      ∑ b ∈ Finset.range (2 * m - i.val), b := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    omega
  rw [hleft, hright, Nat.mul_add]
  have hl2 : 2 * ∑ a ∈ Finset.range i.val, (a + 1) = i.val * (i.val + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      Nat.mul_add, two_mul_sum_range_id]
    rcases i.val with _ | iv
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  rw [hl2, two_mul_sum_range_id]
  have hsub : 2 * m - i.val - 1 = 2 * m - 1 - i.val := by omega
  rw [hsub]

private lemma sum_fin_even_bounds {m : ℕ} (hm1 : 1 ≤ m) :
    (∀ i : Fin (2 * m), m ^ 2 ≤ ∑ j : Fin (2 * m), ((i.val : ℤ) - (j.val : ℤ)).natAbs) ∧
    (∑ j : Fin (2 * m),
      (((⟨m - 1, by omega⟩ : Fin (2 * m)).val : ℤ) - (j.val : ℤ)).natAbs = m ^ 2) ∧
    (∀ i : Fin (2 * m), ∑ j : Fin (2 * m), ((i.val : ℤ) - (j.val : ℤ)).natAbs ≤
      2 * m ^ 2 - m) ∧
    (∑ j : Fin (2 * m),
      (((⟨0, by omega⟩ : Fin (2 * m)).val : ℤ) - (j.val : ℤ)).natAbs = 2 * m ^ 2 - m) := by
  have hid : ∀ i : Fin (2 * m),
      ((∑ j : Fin (2 * m), ((i.val : ℤ) - (j.val : ℤ)).natAbs : ℕ) : ℤ) =
        (m : ℤ) ^ 2 + ((i.val : ℤ) - (m : ℤ)) * ((i.val : ℤ) - (m : ℤ) + 1) := fun i ↦ by
    have h2z : ((2 * ∑ j : Fin (2 * m), ((i.val : ℤ) - (j.val : ℤ)).natAbs : ℕ) : ℤ) =
        ((i.val * (i.val + 1) + (2 * m - i.val) * (2 * m - 1 - i.val) : ℕ) : ℤ) :=
      congrArg Nat.cast (two_mul_sum_fin_natAbs i)
    generalize ∑ j : Fin (2 * m), ((i.val : ℤ) - (j.val : ℤ)).natAbs = S at *
    have hi1 : i.val ≤ 2 * m := le_of_lt i.isLt
    have hi2 : i.val ≤ 2 * m - 1 := Nat.le_sub_one_of_lt i.isLt
    have hm2 : 1 ≤ 2 * m := by omega
    push_cast at h2z
    rw [Nat.cast_sub hi1, Nat.cast_sub hi2, Nat.cast_sub hm2] at h2z
    push_cast at h2z
    linarith [show (i.val : ℤ) * ((i.val : ℤ) + 1) +
        (2 * (m : ℤ) - (i.val : ℤ)) * (2 * (m : ℤ) - 1 - (i.val : ℤ)) =
        2 * ((m : ℤ) ^ 2 + ((i.val : ℤ) - (m : ℤ)) * ((i.val : ℤ) - (m : ℤ) + 1)) from by ring]
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
  · refine Int.ofNat_le.mp ?_
    rw [hid i, Nat.cast_pow]
    have hnonneg : 0 ≤ ((i.val : ℤ) - (m : ℤ)) * ((i.val : ℤ) - (m : ℤ) + 1) := by
      rcases le_or_gt (i.val : ℤ) ((m : ℤ) - 1) with hle | hgt
      · nlinarith
      · have hge : (m : ℤ) ≤ (i.val : ℤ) := by omega
        nlinarith
    linarith
  · refine Int.ofNat_inj.mp ?_
    rw [hid ⟨m - 1, by omega⟩, Nat.cast_pow]
    dsimp only
    rw [Nat.cast_sub hm1, Nat.cast_one]
    ring
  · refine Int.ofNat_le.mp ?_
    have hm_le : m ≤ 2 * m ^ 2 := by nlinarith
    rw [hid i, Nat.cast_sub hm_le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have hi_lt : (i.val : ℤ) ≤ 2 * (m : ℤ) - 1 := by
      have := i.isLt; omega
    have hi_nn : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hi_nn (sub_nonpos.mpr hi_lt)]
  · refine Int.ofNat_inj.mp ?_
    have hm_le : m ≤ 2 * m ^ 2 := by nlinarith
    rw [hid ⟨0, by omega⟩, Nat.cast_sub hm_le]
    push_cast
    ring

private lemma dist_chained_sandwiched {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (a b : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) :
    5 * ((a.1.val : ℤ) - (b.1.val : ℤ)).natAbs ≤
        (chainedOrthogonalityGraph F z u v k).dist a b + 4 ∧
      (chainedOrthogonalityGraph F z u v k).dist a b ≤
        5 * ((a.1.val : ℤ) - (b.1.val : ℤ)).natAbs + 4 := by
  have hconn' := connected_puncturedOrthogonalityGraph hq hz hu hv huv
  have hdiam' := diam_puncturedOrthogonalityGraph hq hz hu hv huv
  have hH'_le : ∀ x y : {w // w ≠ z}, (puncturedOrthogonalityGraph F z u v).dist x y ≤ 4 :=
    fun x y ↦ hdiam' ▸ SimpleGraph.dist_le_diam hconn'.ediam_ne_top
  rw [dist_eq_chainDist hq hz hu hv huv]
  dsimp only [chainDist]
  have hd1 := hH'_le a.2 b.2
  have hd2 := hH'_le a.2 ⟨v, hv.ne.symm⟩
  have hd3 := hH'_le ⟨u, hu.ne.symm⟩ b.2
  have hd4 := hH'_le a.2 ⟨u, hu.ne.symm⟩
  have hd5 := hH'_le ⟨v, hv.ne.symm⟩ b.2
  split_ifs <;> omega

private lemma transmission_chained_sandwiched {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F)
    {z u v : Projectivization F (Fin 3 → F)} {k : ℕ}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (a : Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) :
    let mBlock := Fintype.card {w : Projectivization F (Fin 3 → F) // w ≠ z}
    let S := ∑ j : Fin k, ((a.1.val : ℤ) - (j.val : ℤ)).natAbs
    5 * mBlock * S ≤ (chainedOrthogonalityGraph F z u v k).transmission a + 4 * (k * mBlock) ∧
      (chainedOrthogonalityGraph F z u v k).transmission a ≤
        5 * mBlock * S + 4 * (k * mBlock) := by
  let G := chainedOrthogonalityGraph F z u v k
  let mBlock := Fintype.card {w : Projectivization F (Fin 3 → F) // w ≠ z}
  let S := ∑ j : Fin k, ((a.1.val : ℤ) - (j.val : ℤ)).natAbs
  have hlow_pt : ∀ j : Fin k, ∀ y : {w // w ≠ z},
      5 * ((a.1.val : ℤ) - (j.val : ℤ)).natAbs ≤ G.dist a (j, y) + 4 :=
    fun j y ↦ (dist_chained_sandwiched hq hz hu hv huv a (j, y)).1
  have hhigh_pt : ∀ j : Fin k, ∀ y : {w // w ≠ z},
      G.dist a (j, y) ≤ 5 * ((a.1.val : ℤ) - (j.val : ℤ)).natAbs + 4 :=
    fun j y ↦ (dist_chained_sandwiched hq hz hu hv huv a (j, y)).2
  have htr : G.transmission a = ∑ j : Fin k, ∑ y : {w // w ≠ z}, G.dist a (j, y) := by
    rw [G.transmission_def, Fintype.sum_prod_type]
  have hlhs : ∑ j : Fin k, ∑ _y : {w // w ≠ z}, 5 * ((a.1.val : ℤ) - (j.val : ℤ)).natAbs =
      5 * mBlock * S := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum]
    change mBlock * (5 * S) = 5 * mBlock * S
    ring
  have h4 : ∑ _j : Fin k, ∑ _y : {w // w ≠ z}, (4 : ℕ) = 4 * (k * mBlock) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    change k * (mBlock * 4) = 4 * (k * mBlock)
    ring
  refine ⟨?_, ?_⟩
  · have hsum_le : ∑ j : Fin k, ∑ y : {w // w ≠ z}, 5 * ((a.1.val : ℤ) - (j.val : ℤ)).natAbs ≤
        ∑ j : Fin k, ∑ y : {w // w ≠ z}, (G.dist a (j, y) + 4) :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun y _ ↦ hlow_pt j y
    simp only [Finset.sum_add_distrib] at hsum_le
    rw [hlhs, ← htr, h4] at hsum_le
    exact hsum_le
  · have hsum_le : ∑ j : Fin k, ∑ y : {w // w ≠ z}, G.dist a (j, y) ≤
        ∑ j : Fin k, ∑ y : {w // w ≠ z}, (5 * ((a.1.val : ℤ) - (j.val : ℤ)).natAbs + 4) :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun y _ ↦ hhigh_pt j y
    simp only [Finset.sum_add_distrib] at hsum_le
    rw [← htr, hlhs, h4] at hsum_le
    exact hsum_le

/-- Explicit $\mathcal{O}(1)$ sharpness bound on $\pi(H_{q, k})$: for $|F| \ge 4$,
$\delta = |F| - 1$, even $k \ge 2$, and order $n = k(\delta^2 + 3\delta + 2)$,
$\pi(H_{q, k})$ lies within $5$ of $\frac{5}{4} \frac{n}{\delta^2 + 3\delta + 2}$. -/
theorem proximity_chainedOrthogonalityGraph_bound {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {k δ n : ℕ} (hk : 2 ≤ k) (heven : Even k)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (hδ : Fintype.card F - 1 = δ)
    (hn : Fintype.card (Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) = n) :
    |proximity (chainedOrthogonalityGraph F z u v k) -
        (5 / 4 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2)| ≤ 5 := by
  rcases heven with ⟨m, hm_k⟩
  have hk_eq : k = 2 * m := by omega
  subst hk_eq
  have hm1 : 1 ≤ m := by omega
  let G := chainedOrthogonalityGraph F z u v (2 * m)
  let mBlock := Fintype.card {w : Projectivization F (Fin 3 → F) // w ≠ z}
  have hmBlock_eq : mBlock = δ ^ 2 + 3 * δ + 2 := by
    dsimp only [mBlock]
    rw [card_puncturedProj_fin3]
    have hq_eq : Fintype.card F = δ + 1 := by omega
    rw [hq_eq]; ring
  have hmBlock_ge : 20 ≤ mBlock := by
    have : 3 ≤ δ := by omega
    rw [hmBlock_eq]; nlinarith
  have hn_eq : n = 2 * m * mBlock := by
    rw [← hn, Fintype.card_prod, Fintype.card_fin]
  have hn_ge : 40 ≤ n := by rw [hn_eq]; nlinarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    linarith
  have hden_pos : (0 : ℝ) < (δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2 := by positivity
  have hmain_term : (5 / 4 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2) =
      (5 / 2 : ℝ) * (m : ℝ) := by
    have hn_real : (n : ℝ) = 2 * (m : ℝ) * ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2) := by
      have : n = 2 * m * (δ ^ 2 + 3 * δ + 2) := by rw [hn_eq, hmBlock_eq]
      exact_mod_cast this
    rw [hn_real]
    field_simp
    ring
  rw [hmain_term]
  obtain ⟨hS_ge, hS_mid, -, -⟩ := sum_fin_even_bounds hm1
  have : Nonempty (Fin (2 * m) × {w : Projectivization F (Fin 3 → F) // w ≠ z}) :=
    ⟨(⟨0, by omega⟩, ⟨u, hu.ne.symm⟩)⟩
  have hn_r : (n : ℝ) = 2 * (m : ℝ) * (mBlock : ℝ) := by exact_mod_cast hn_eq
  have hmB20 : (20 : ℝ) ≤ (mBlock : ℝ) := by exact_mod_cast hmBlock_ge
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hlow : (5 / 2 : ℝ) * (m : ℝ) - 5 ≤ proximity G := by
    rw [le_proximity_iff]
    intro a
    rw [avgDist_def, hn, le_div_iff₀ hn1_pos]
    have htr_ge := (transmission_chained_sandwiched hq hz hu hv huv a).1
    have hnat : 5 * mBlock * m ^ 2 ≤ G.transmission a + 4 * n := by
      rw [hn_eq]
      exact (Nat.mul_le_mul_left (5 * mBlock) (hS_ge a.1)).trans htr_ge
    have hreal : (5 : ℝ) * (mBlock : ℝ) * (m : ℝ) ^ 2 ≤ (G.transmission a : ℝ) + 4 * (n : ℝ) :=
      by exact_mod_cast hnat
    nlinarith
  have hhigh : proximity G ≤ (5 / 2 : ℝ) * (m : ℝ) + 5 := by
    let c : Fin (2 * m) × {w // w ≠ z} := (⟨m - 1, by omega⟩, ⟨v, hv.ne.symm⟩)
    refine (proximity_le_avgDist G c).trans ?_
    rw [avgDist_def, hn, div_le_iff₀ hn1_pos]
    have htr_le := (transmission_chained_sandwiched hq hz hu hv huv c).2
    dsimp only [c] at htr_le
    rw [hS_mid, ← hn_eq] at htr_le
    have hreal : (G.transmission c : ℝ) ≤ (5 : ℝ) * (mBlock : ℝ) * (m : ℝ) ^ 2 + 4 * (n : ℝ) :=
      by exact_mod_cast htr_le
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit $\mathcal{O}(1)$ sharpness bound on $\rho(H_{q, k})$: for $|F| \ge 4$,
$\delta = |F| - 1$, even $k \ge 2$, and order $n = k(\delta^2 + 3\delta + 2)$,
$\rho(H_{q, k})$ lies within $7$ of $\frac{5}{2} \frac{n}{\delta^2 + 3\delta + 2}$. -/
theorem remoteness_chainedOrthogonalityGraph_bound {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {k δ n : ℕ} (hk : 2 ≤ k) (heven : Even k)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (hδ : Fintype.card F - 1 = δ)
    (hn : Fintype.card (Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) = n) :
    |remoteness (chainedOrthogonalityGraph F z u v k) -
        (5 / 2 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2)| ≤ 7 := by
  rcases heven with ⟨m, hm_k⟩
  have hk_eq : k = 2 * m := by omega
  subst hk_eq
  have hm1 : 1 ≤ m := by omega
  let G := chainedOrthogonalityGraph F z u v (2 * m)
  let mBlock := Fintype.card {w : Projectivization F (Fin 3 → F) // w ≠ z}
  have hmBlock_eq : mBlock = δ ^ 2 + 3 * δ + 2 := by
    dsimp only [mBlock]
    rw [card_puncturedProj_fin3]
    have hq_eq : Fintype.card F = δ + 1 := by omega
    rw [hq_eq]; ring
  have hmBlock_ge : 20 ≤ mBlock := by
    have : 3 ≤ δ := by omega
    rw [hmBlock_eq]; nlinarith
  have hn_eq : n = 2 * m * mBlock := by
    rw [← hn, Fintype.card_prod, Fintype.card_fin]
  have hn_ge : 40 ≤ n := by rw [hn_eq]; nlinarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    linarith
  have hmain_term : (5 / 2 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2) =
      (5 : ℝ) * (m : ℝ) := by
    have hn_real : (n : ℝ) = 2 * (m : ℝ) * ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2) := by
      have : n = 2 * m * (δ ^ 2 + 3 * δ + 2) := by rw [hn_eq, hmBlock_eq]
      exact_mod_cast this
    rw [hn_real]
    field_simp
  rw [hmain_term]
  obtain ⟨-, -, hS_le, hS_zero⟩ := sum_fin_even_bounds hm1
  have : Nonempty (Fin (2 * m) × {w : Projectivization F (Fin 3 → F) // w ≠ z}) :=
    ⟨(⟨0, by omega⟩, ⟨u, hu.ne.symm⟩)⟩
  have hm_sq_ge : m ≤ 2 * m ^ 2 := by nlinarith
  have hn_r : (n : ℝ) = 2 * (m : ℝ) * (mBlock : ℝ) := by exact_mod_cast hn_eq
  have hmB20 : (20 : ℝ) ≤ (mBlock : ℝ) := by exact_mod_cast hmBlock_ge
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hhigh : remoteness G ≤ (5 : ℝ) * (m : ℝ) + 7 := by
    rw [remoteness_le_iff]
    intro a
    rw [avgDist_def, hn, div_le_iff₀ hn1_pos]
    have htr_le := (transmission_chained_sandwiched hq hz hu hv huv a).2
    have hnat : G.transmission a ≤ 5 * mBlock * (2 * m ^ 2 - m) + 4 * n := by
      rw [hn_eq]
      exact htr_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (5 * mBlock) (hS_le a.1)) _)
    have hreal : (G.transmission a : ℝ) ≤
        (5 : ℝ) * (mBlock : ℝ) * (2 * (m : ℝ) ^ 2 - (m : ℝ)) + 4 * (n : ℝ) := by
      have hc : ((2 * m ^ 2 - m : ℕ) : ℝ) = 2 * (m : ℝ) ^ 2 - (m : ℝ) := by
        rw [Nat.cast_sub hm_sq_ge]; push_cast; rfl
      rw [← hc]
      exact_mod_cast hnat
    nlinarith
  have hlow : (5 : ℝ) * (m : ℝ) - 7 ≤ remoteness G := by
    let e₀ : Fin (2 * m) × {w // w ≠ z} := (⟨0, by omega⟩, ⟨u, hu.ne.symm⟩)
    refine le_trans ?_ (avgDist_le_remoteness G e₀)
    rw [avgDist_def, hn, le_div_iff₀ hn1_pos]
    have htr_ge := (transmission_chained_sandwiched hq hz hu hv huv e₀).1
    dsimp only [e₀] at htr_ge
    rw [hS_zero, ← hn_eq] at htr_ge
    have hreal : (5 : ℝ) * (mBlock : ℝ) * (2 * (m : ℝ) ^ 2 - (m : ℝ)) ≤
        (G.transmission e₀ : ℝ) + 4 * (n : ℝ) := by
      have hc : ((2 * m ^ 2 - m : ℕ) : ℝ) = 2 * (m : ℝ) ^ 2 - (m : ℝ) := by
        rw [Nat.cast_sub hm_sq_ge]; push_cast; rfl
      rw [← hc]
      exact_mod_cast htr_ge
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit $\mathcal{O}(1)$ sharpness bound on $\rho(H_{q, k}) - \pi(H_{q, k})$: within $12$ of
$\frac{5}{4} \frac{n}{\delta^2 + 3\delta + 2}$. -/
theorem remoteness_sub_proximity_chainedOrthogonalityGraph_bound
    {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {k δ n : ℕ} (hk : 2 ≤ k) (heven : Even k)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (hδ : Fintype.card F - 1 = δ)
    (hn : Fintype.card (Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) = n) :
    |(remoteness (chainedOrthogonalityGraph F z u v k) -
        proximity (chainedOrthogonalityGraph F z u v k)) -
        (5 / 4 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2)| ≤ 12 := by
  have hp := abs_le.mp
    (proximity_chainedOrthogonalityGraph_bound hq hk heven hz hu hv huv hδ hn)
  have hr := abs_le.mp
    (remoteness_chainedOrthogonalityGraph_bound hq hk heven hz hu hv huv hδ hn)
  have hrel : (5 / 2 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2) -
      (5 / 4 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2) =
      (5 / 4 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2) := by ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit $\mathcal{O}(1)$ sharpness bound on $\mathrm{diam}(H_{q, k}) - \pi(H_{q, k})$: within
$6$ of $\frac{15}{4} \frac{n}{\delta^2 + 3\delta + 2}$. -/
theorem diam_sub_proximity_chainedOrthogonalityGraph_bound
    {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {k δ n : ℕ} (hk : 2 ≤ k) (heven : Even k)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (hδ : Fintype.card F - 1 = δ)
    (hn : Fintype.card (Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) = n) :
    |(((chainedOrthogonalityGraph F z u v k).diam : ℝ) -
        proximity (chainedOrthogonalityGraph F z u v k)) -
        (15 / 4 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2)| ≤ 6 := by
  have hp := abs_le.mp
    (proximity_chainedOrthogonalityGraph_bound hq hk heven hz hu hv huv hδ hn)
  have hdiam := diam_chainedOrthogonalityGraph hq (k := k) (by omega) hz hu hv huv
  have hdiam_r : (((chainedOrthogonalityGraph F z u v k).diam : ℕ) : ℝ) = 5 * (k : ℝ) - 1 := by
    rw [hdiam, Nat.cast_sub (by omega)]; push_cast; rfl
  have hn_eq : (n : ℝ) = (k : ℝ) * ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2) := by
    have := card_chainedOrthogonalityGraph_eq_delta F z k hδ
    rw [hn] at this
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < (δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2 := by positivity
  have h5k : 5 * (k : ℝ) - (5 / 4 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2) =
      (15 / 4 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2) := by
    rw [hn_eq]; field_simp; ring
  rw [hdiam_r]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit $\mathcal{O}(1)$ sharpness bound on $\mathrm{rad}(H_{q, k}) - \pi(H_{q, k})$: within
$5$ of $\frac{5}{4} \frac{n}{\delta^2 + 3\delta + 2}$. -/
theorem radius_sub_proximity_chainedOrthogonalityGraph_bound
    {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {k δ n : ℕ} (hk : 2 ≤ k) (heven : Even k)
    {z u v : Projectivization F (Fin 3 → F)}
    (hz : IsSelfOrthogonal z) (hu : (orthogonalityGraph F).Adj z u)
    (hv : (orthogonalityGraph F).Adj z v) (huv : u ≠ v)
    (hδ : Fintype.card F - 1 = δ)
    (hn : Fintype.card (Fin k × {w : Projectivization F (Fin 3 → F) // w ≠ z}) = n) :
    |((graphRadius (chainedOrthogonalityGraph F z u v k) : ℝ) -
        proximity (chainedOrthogonalityGraph F z u v k)) -
        (5 / 4 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2)| ≤ 5 := by
  have hp := abs_le.mp
    (proximity_chainedOrthogonalityGraph_bound hq hk heven hz hu hv huv hδ hn)
  have hrad_r := coe_graphRadius_chainedOrthogonalityGraph_even hq hk heven hz hu hv huv
  have hn_eq : (n : ℝ) = (k : ℝ) * ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2) := by
    have := card_chainedOrthogonalityGraph_eq_delta F z k hδ
    rw [hn] at this
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < (δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2 := by positivity
  have h25k : (5 / 2 : ℝ) * (k : ℝ) -
      (5 / 4 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2) =
      (5 / 4 : ℝ) * (n : ℝ) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2) := by
    rw [hn_eq]; field_simp; ring
  rw [hrad_r]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Asymptotic coefficient sharpness: as $\delta \to \infty$, the ratio
$\frac{\delta^2 - 2\lfloor\delta/2\rfloor + 1}{\delta^2 + 3\delta + 2}$ between the $C_4$-free
$2$-ball bound and the block order of $H_{q, k}$ converges to $1$. -/
theorem tendsto_cycleFour_ball_coeff_ratio :
    Filter.Tendsto
      (fun δ : ℕ ↦
        ((δ : ℝ) ^ 2 - 2 * ((δ / 2 : ℕ) : ℝ) + 1) / ((δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2))
      Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun δ : ℕ ↦ (1 : ℝ) - 5 * ((δ : ℝ))⁻¹)
      Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun δ : ℕ ↦ ((δ : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub (h0.const_mul 5)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with δ hδ
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    have hden_pos : (0 : ℝ) < (δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2 := by positivity
    have hdiv_le : (2 : ℝ) * ((δ / 2 : ℕ) : ℝ) ≤ (δ : ℝ) := by
      exact_mod_cast Nat.mul_div_le δ 2
    have hδ1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
    rw [show (1 : ℝ) - 5 * ((δ : ℝ))⁻¹ = ((δ : ℝ) - 5) / (δ : ℝ) from by field_simp,
      div_le_div_iff₀ hδ_pos hden_pos]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with δ _
    have hden_pos : (0 : ℝ) < (δ : ℝ) ^ 2 + 3 * (δ : ℝ) + 2 := by positivity
    have hnn : (0 : ℝ) ≤ ((δ / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [div_le_one hden_pos]
    linarith

end SharpnessBounds

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses over $\mathbb{F}_5$ and $\mathbb{F}_4$ -/

section NonVacuity

/-- Joint intended-domain non-vacuity witness over $\mathbb{F}_5$ ($q = 5$, $\delta = 4$, $k = 2$,
order $n = 60$): instantiates $H_{5, 2}$ and verifies all hypotheses and conclusions of the
general, minimum-degree, and $C_4$-free bounds jointly. -/
theorem nonVacuous_cycleFour_free_zmod5 :
    ∃ (z u v : Projectivization (ZMod 5) (Fin 3 → ZMod 5)),
      let G := chainedOrthogonalityGraph (ZMod 5) z u v 2
      G.Connected ∧
      (SimpleGraph.cycleGraph 4).Free G ∧
      Fintype.card (Fin 2 × {w : Projectivization (ZMod 5) (Fin 3 → ZMod 5) // w ≠ z}) = 60 ∧
      G.minDegree = 4 ∧
      G.diam = 9 ∧
      graphRadius G = 5 ∧
      (∀ w, 13 ≤ (distAtMost G w 2).ncard) ∧
      remoteness G - proximity G ≤ (60 - 1 : ℝ) / 4 - 1 / (4 * 60 - 4) ∧
      (G.diam : ℝ) - proximity G ≤ (3 * 60 - 5 : ℝ) / 4 - 1 / (4 * 60 - 4) ∧
      (graphRadius G : ℝ) - proximity G ≤ (60 - 1 : ℝ) / 4 - 1 / (4 * 60 - 4) ∧
      remoteness G - proximity G ≤ 3 * (60 : ℝ) / (4 * (4 + 1)) + 3 ∧
      (G.diam : ℝ) - proximity G ≤ 9 / (4 * (4 + 1 : ℝ)) * 60 + 3 / 4 * 4 ∧
      (graphRadius G : ℝ) - proximity G ≤
        3 / (4 * (4 + 1 : ℝ)) * 60 + (8 * 4 + 5) / (4 * (4 + 1)) ∧
      remoteness G - proximity G ≤
        5 * ((60 : ℝ) + 1) / (4 * ((4 : ℝ) ^ 2 - 2 * ((4 / 2 : ℕ) : ℝ) + 1)) + 101 / 20 ∧
      (G.diam : ℤ) ≤ ⌊(5 * (60 : ℝ)) / ((4 : ℝ) ^ 2 - 2 * ((4 / 2 : ℕ) : ℝ) + 1)⌋ ∧
      (((4 : ℝ) ^ 2 - 2 * ((4 / 2 : ℕ) : ℝ) + 1) * ((9 : ℝ) - 4) * ((9 : ℝ) - 3)) /
          (20 * ((60 : ℝ) - 1)) ≤ proximity G ∧
      (G.diam : ℝ) - proximity G ≤
        15 * (60 : ℝ) / (4 * ((4 : ℝ) ^ 2 - 2 * ((4 / 2 : ℕ) : ℝ) + 1)) + 7 / 4 ∧
      ((4 : ℝ) ^ 2 - 2 * ((4 / 2 : ℕ) : ℝ) + 1) / (5 * ((60 : ℝ) - 1)) *
          ((5 : ℝ) ^ 2 - 8 * 5 + 127 / 8) ≤ proximity G ∧
      (graphRadius G : ℝ) - proximity G ≤
        5 * ((60 : ℝ) - 1) / (4 * ((4 : ℝ) ^ 2 - 2 * ((4 / 2 : ℕ) : ℝ) + 1)) + 4 := by
  have hcard5 : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  obtain ⟨z, u, v, y, hz, hu, hv, huv, hyz, hyself, huy⟩ :=
    exists_valid_puncture_of_four_le_card (F := ZMod 5) (by omega)
  refine ⟨z, u, v, ?_⟩
  let G := chainedOrthogonalityGraph (ZMod 5) z u v 2
  have hconn : G.Connected :=
    connected_chainedOrthogonalityGraph (by omega) (by decide) hz hu hv huv
  have hc4 : (SimpleGraph.cycleGraph 4).Free G :=
    cycleFour_free_chainedOrthogonalityGraph (ZMod 5) z u v 2
  have hn : Fintype.card (Fin 2 × {w : Projectivization (ZMod 5) (Fin 3 → ZMod 5) // w ≠ z}) =
      60 := by
    rw [card_chainedOrthogonalityGraph, hcard5]; norm_num
  have hmin : G.minDegree = 4 := by
    rw [minDegree_chainedOrthogonalityGraph (k := 2) (by decide) hz hu hv huv
      ⟨y, hyz, hyself, Or.inl huy⟩, hcard5]
  have hdiam : G.diam = 9 :=
    diam_chainedOrthogonalityGraph (by omega) (by decide) hz hu hv huv
  have hrad : graphRadius G = 5 :=
    graphRadius_chainedOrthogonalityGraph_even (by omega) (by decide) ⟨1, rfl⟩ hz hu hv huv
  have hnot_odd : ¬ Odd 60 := by decide
  refine ⟨hconn, hc4, hn, hmin, hdiam, hrad, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    simpa using ncard_distAtMost_two_ge_of_cycleFour_free G hc4 hmin w
  · simpa [hnot_odd] using remoteness_sub_proximity_le_aouchiche_hansen G (by decide) hconn hn
  · simpa [hnot_odd] using diam_sub_proximity_le_aouchiche_hansen G (by decide) hconn hn
  · simpa [hnot_odd] using radius_sub_proximity_le_aouchiche_hansen G (by decide) hconn hn
  · exact remoteness_sub_proximity_le_dankelmann G (by decide) hconn hn hmin
  · exact diam_sub_proximity_le_dankelmann G (by decide) (by decide) hconn hn hmin
  · exact radius_sub_proximity_le_dankelmann G (by norm_num) hconn hn hmin
  · exact remoteness_sub_proximity_le_of_cycleFour_free G (by decide) (by decide) hconn hc4 hn hmin
  · exact diam_le_of_cycleFour_free G hconn hc4 hn hmin
  · exact proximity_ge_of_cycleFour_free_diam G (by decide) (by decide) hconn hc4 hn hmin hdiam
  · exact diam_sub_proximity_le_of_cycleFour_free G (by decide) (by decide) hconn hc4 hn hmin
  · exact proximity_ge_of_cycleFour_free_radius G (by decide) (by decide) hconn hc4 hn hmin hrad
  · exact radius_sub_proximity_le_of_cycleFour_free G (by decide) (by decide) hconn hc4 hn hmin

/-- Joint intended-domain non-vacuity witness in characteristic $2$ over $\mathbb{F}_4$
(`GaloisField 2 2`, $q = 4$, $\delta = 3$, $k = 2$, order $n = 40$): verifies that choosing the
nucleus-inclusive puncture achieves $\delta(H_{4, 2}) = 3$ and jointly satisfies all $C_4$-free
distance bounds. -/
theorem nonVacuous_cycleFour_free_gf4 :
    ∃ (z u v : Projectivization (GaloisField 2 2) (Fin 3 → GaloisField 2 2)),
      let G := chainedOrthogonalityGraph (GaloisField 2 2) z u v 2
      G.Connected ∧
      (SimpleGraph.cycleGraph 4).Free G ∧
      Fintype.card
        (Fin 2 × {w : Projectivization (GaloisField 2 2) (Fin 3 → GaloisField 2 2) // w ≠ z}) =
        40 ∧
      G.minDegree = 3 ∧
      G.diam = 9 ∧
      graphRadius G = 5 ∧
      (∀ w, 8 ≤ (distAtMost G w 2).ncard) ∧
      remoteness G - proximity G ≤ 3 * (40 : ℝ) / (4 * (3 + 1)) + 3 ∧
      (G.diam : ℝ) - proximity G ≤ 9 / (4 * (3 + 1 : ℝ)) * 40 + 3 / 4 * 3 ∧
      (graphRadius G : ℝ) - proximity G ≤
        3 / (4 * (3 + 1 : ℝ)) * 40 + (8 * 3 + 5) / (4 * (3 + 1)) ∧
      remoteness G - proximity G ≤
        5 * ((40 : ℝ) + 1) / (4 * ((3 : ℝ) ^ 2 - 2 * ((3 / 2 : ℕ) : ℝ) + 1)) + 101 / 20 ∧
      (G.diam : ℤ) ≤ ⌊(5 * (40 : ℝ)) / ((3 : ℝ) ^ 2 - 2 * ((3 / 2 : ℕ) : ℝ) + 1)⌋ ∧
      (((3 : ℝ) ^ 2 - 2 * ((3 / 2 : ℕ) : ℝ) + 1) * ((9 : ℝ) - 4) * ((9 : ℝ) - 3)) /
          (20 * ((40 : ℝ) - 1)) ≤ proximity G ∧
      (G.diam : ℝ) - proximity G ≤
        15 * (40 : ℝ) / (4 * ((3 : ℝ) ^ 2 - 2 * ((3 / 2 : ℕ) : ℝ) + 1)) + 7 / 4 ∧
      ((3 : ℝ) ^ 2 - 2 * ((3 / 2 : ℕ) : ℝ) + 1) / (5 * ((40 : ℝ) - 1)) *
          ((5 : ℝ) ^ 2 - 8 * 5 + 127 / 8) ≤ proximity G ∧
      (graphRadius G : ℝ) - proximity G ≤
        5 * ((40 : ℝ) - 1) / (4 * ((3 : ℝ) ^ 2 - 2 * ((3 / 2 : ℕ) : ℝ) + 1)) + 4 := by
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]
    norm_num
  obtain ⟨z, u, v, y, hz, hu, hv, huv, hyz, hyself, huy⟩ :=
    exists_valid_puncture_of_four_le_card (F := GaloisField 2 2) (by omega)
  refine ⟨z, u, v, ?_⟩
  let G := chainedOrthogonalityGraph (GaloisField 2 2) z u v 2
  have hconn : G.Connected :=
    connected_chainedOrthogonalityGraph (by omega) (by decide) hz hu hv huv
  have hc4 : (SimpleGraph.cycleGraph 4).Free G :=
    cycleFour_free_chainedOrthogonalityGraph (GaloisField 2 2) z u v 2
  have hn : Fintype.card
      (Fin 2 × {w : Projectivization (GaloisField 2 2) (Fin 3 → GaloisField 2 2) // w ≠ z}) =
      40 := by
    rw [card_chainedOrthogonalityGraph, hcard4]; norm_num
  have hmin : G.minDegree = 3 := by
    rw [minDegree_chainedOrthogonalityGraph (k := 2) (by decide) hz hu hv huv
      ⟨y, hyz, hyself, Or.inl huy⟩, hcard4]
  have hdiam : G.diam = 9 :=
    diam_chainedOrthogonalityGraph (by omega) (by decide) hz hu hv huv
  have hrad : graphRadius G = 5 :=
    graphRadius_chainedOrthogonalityGraph_even (by omega) (by decide) ⟨1, rfl⟩ hz hu hv huv
  refine ⟨hconn, hc4, hn, hmin, hdiam, hrad, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    simpa using ncard_distAtMost_two_ge_of_cycleFour_free G hc4 hmin w
  · exact remoteness_sub_proximity_le_dankelmann G (by decide) hconn hn hmin
  · exact diam_sub_proximity_le_dankelmann G (by decide) (by decide) hconn hn hmin
  · exact radius_sub_proximity_le_dankelmann G (by norm_num) hconn hn hmin
  · exact remoteness_sub_proximity_le_of_cycleFour_free G (by decide) (by decide) hconn hc4 hn hmin
  · exact diam_le_of_cycleFour_free G hconn hc4 hn hmin
  · exact proximity_ge_of_cycleFour_free_diam G (by decide) (by decide) hconn hc4 hn hmin hdiam
  · exact diam_sub_proximity_le_of_cycleFour_free G (by decide) (by decide) hconn hc4 hn hmin
  · exact proximity_ge_of_cycleFour_free_radius G (by decide) (by decide) hconn hc4 hn hmin hrad
  · exact radius_sub_proximity_le_of_cycleFour_free G (by decide) (by decide) hconn hc4 hn hmin

end NonVacuity

end Papers.arxiv_2106_02500
