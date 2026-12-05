module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Wigderson, "Paley-like graphs for the
   Ramsey number $r(C_4,K_t)$", arXiv:2108.08753, https://arxiv.org/abs/2108.08753. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
public import Mathlib.Data.ZMod.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# The Parabola Graph $\Pi_p$ and Four-Cycle Freeness

Formalizes the parabola graph $\Pi_p$ over $\mathbb{F}_p^2 = \mathrm{ZMod}\, p \times
\mathrm{ZMod}\, p$ for an odd prime $p$, its degree structure, and the proof that $\Pi_p$ is
$C_4$-free.

## Main declarations

- `Papers.arxiv_2108_08753.parabolaGraph`: the simple graph $\Pi_p$ on
  $\mathrm{ZMod}\, p \times \mathrm{ZMod}\, p$ joining distinct `(x, y)` and `(z, w)` iff
  `(x + z) ^ 2 = y + w`.
- `Papers.arxiv_2108_08753.parabolaGraph_def`,
  `Papers.arxiv_2108_08753.parabolaGraph_adj`,
  `Papers.arxiv_2108_08753.instDecidableRelParabolaGraphAdj`: definitional unfolding,
  `@[simp, grind =]` adjacency characterization, and decidable adjacency.
- `Papers.arxiv_2108_08753.commonNeighbors_parabolaGraph_subsingleton`,
  `Papers.arxiv_2108_08753.card_commonNeighbors_parabolaGraph_le_one`,
  `Papers.arxiv_2108_08753.free_cycleGraph_four_parabolaGraph`: common-neighbor uniqueness and
  $C_4$-freeness of $\Pi_p$ for every odd prime $p$.
- `Papers.arxiv_2108_08753.degree_parabolaGraph_eq_sub_one`,
  `Papers.arxiv_2108_08753.degree_parabolaGraph_eq`,
  `Papers.arxiv_2108_08753.sub_one_le_degree_parabolaGraph`,
  `Papers.arxiv_2108_08753.degree_parabolaGraph_le`,
  `Papers.arxiv_2108_08753.sum_degree_parabolaGraph_le`: vertex degrees (`p - 1` on the parabola
  `4 * x ^ 2 = 2 * y`, `p` elsewhere) and total degree sum bound.
- `Papers.arxiv_2108_08753.parabolaRelation_two_not_unique`: characteristic-two witness showing
  why oddness of $p$ is required for common-neighbor uniqueness.

## Source correspondence

Corresponds to `retraction.tex`:
- Unnumbered `Def`: `Papers.arxiv_2108_08753.parabolaGraph`.
- Prose claim ("This graph can be shown to be $C_4$-free"):
  `Papers.arxiv_2108_08753.free_cycleGraph_four_parabolaGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2108_08753

/-! ### 1. Definition and Basic API of $\Pi_p$ -/

/-- The **parabola graph** $\Pi_p$ on $\mathbb{F}_p^2 = \mathrm{ZMod}\, p \times \mathrm{ZMod}\, p$:
two distinct vertices `(x, y)` and `(z, w)` are joined by an edge if and only if
`(x + z) ^ 2 = y + w`. -/
def parabolaGraph (p : ℕ) : SimpleGraph (ZMod p × ZMod p) where
  Adj u v := u ≠ v ∧ (u.1 + v.1) ^ 2 = u.2 + v.2
  symm := ⟨fun _ _ ⟨hne, heq⟩ ↦ ⟨hne.symm, by rw [add_comm, heq, add_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `parabolaGraph`. -/
theorem parabolaGraph_def (p : ℕ) :
    parabolaGraph p =
      { Adj := fun u v ↦ u ≠ v ∧ (u.1 + v.1) ^ 2 = u.2 + v.2
        symm := ⟨fun _ _ ⟨hne, heq⟩ ↦ ⟨hne.symm, by rw [add_comm, heq, add_comm]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  rfl

/-- Adjacency characterization in `parabolaGraph`. -/
@[simp, grind =]
theorem parabolaGraph_adj {p : ℕ} {u v : ZMod p × ZMod p} :
    (parabolaGraph p).Adj u v ↔ u ≠ v ∧ (u.1 + v.1) ^ 2 = u.2 + v.2 :=
  Iff.rfl

/-- Decidable adjacency instance for `parabolaGraph`. -/
instance instDecidableRelParabolaGraphAdj (p : ℕ) :
    DecidableRel (parabolaGraph p).Adj := fun u v ↦ by
  rw [parabolaGraph_adj]
  infer_instance

/-! ### 2. Common Neighbors and $C_4$-Freeness -/

/-- In `ZMod p` for an odd prime `p`, the element `2` is nonzero. -/
theorem zmod_two_ne_zero_of_odd_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with rfl | rfl
  · exact Nat.not_prime_one hp
  · exact (by decide : ¬ Odd 2) hp_odd

private lemma parabola_common_solution_unique {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {u v w₁ w₂ : ZMod p × ZMod p} (huv : u ≠ v)
    (hu1 : (u.1 + w₁.1) ^ 2 = u.2 + w₁.2) (hv1 : (v.1 + w₁.1) ^ 2 = v.2 + w₁.2)
    (hu2 : (u.1 + w₂.1) ^ 2 = u.2 + w₂.2) (hv2 : (v.1 + w₂.1) ^ 2 = v.2 + w₂.2) :
    w₁ = w₂ := by
  have : Fact p.Prime := ⟨hp⟩
  rcases u with ⟨x₁, y₁⟩
  rcases v with ⟨x₂, y₂⟩
  rcases w₁ with ⟨z₁, t₁⟩
  rcases w₂ with ⟨z₂, t₂⟩
  dsimp only at hu1 hv1 hu2 hv2
  by_cases hx : x₁ = x₂
  · have hy : y₁ = y₂ := by
      rw [hx] at hu1
      exact add_right_cancel (hu1.symm.trans hv1)
    exact absurd (Prod.ext hx hy) huv
  · have h2 : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero_of_odd_prime hp hp_odd
    have hdiff1 : (x₁ - x₂) * (x₁ + x₂ + 2 * z₁) = y₁ - y₂ := by
      linear_combination hu1 - hv1
    have hdiff2 : (x₁ - x₂) * (x₁ + x₂ + 2 * z₂) = y₁ - y₂ := by
      linear_combination hu2 - hv2
    have hmul : (x₁ - x₂) * (2 * (z₁ - z₂)) = 0 := by
      linear_combination hdiff1 - hdiff2
    have h2z : 2 * (z₁ - z₂) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx)
    have hz : z₁ = z₂ := sub_eq_zero.mp ((mul_eq_zero.mp h2z).resolve_left h2)
    have ht : t₁ = t₂ := by
      rw [hz] at hu1
      exact add_left_cancel (hu1.symm.trans hu2)
    exact Prod.ext hz ht

/-- Any two distinct vertices of `parabolaGraph p` (`p` an odd prime) have at most one common
neighbor. -/
theorem commonNeighbors_parabolaGraph_subsingleton {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {u v : ZMod p × ZMod p} (huv : u ≠ v) :
    ((parabolaGraph p).commonNeighbors u v).Subsingleton := by
  intro w₁ hw₁ w₂ hw₂
  rw [mem_commonNeighbors] at hw₁ hw₂
  exact parabola_common_solution_unique hp hp_odd huv
    (parabolaGraph_adj.mp hw₁.1).2 (parabolaGraph_adj.mp hw₁.2).2
    (parabolaGraph_adj.mp hw₂.1).2 (parabolaGraph_adj.mp hw₂.2).2

/-- Finset common-neighbor bound for `parabolaGraph p` when `p` is an odd prime. -/
theorem card_commonNeighbors_parabolaGraph_le_one {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {u v : ZMod p × ZMod p} (huv : u ≠ v) :
    have : NeZero p := ⟨hp.ne_zero⟩
    ((parabolaGraph p).neighborFinset u ∩ (parabolaGraph p).neighborFinset v).card ≤ 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Finset.card_le_one]
  intro w₁ hw₁ w₂ hw₂
  simp only [Finset.mem_inter, mem_neighborFinset, parabolaGraph_adj] at hw₁ hw₂
  exact parabola_common_solution_unique hp hp_odd huv
    hw₁.1.2 hw₁.2.2 hw₂.1.2 hw₂.2.2

/-- For every odd prime `p`, the parabola graph `parabolaGraph p` is $C_4$-free. -/
theorem free_cycleGraph_four_parabolaGraph {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (cycleGraph 4).Free (parabolaGraph p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [free_cycleGraph_four_iff_card_commonNeighbors_le_one]
  intro u v huv
  exact card_commonNeighbors_parabolaGraph_le_one hp hp_odd huv

/-! ### 3. Vertex Degrees of $\Pi_p$ -/

private def parabolaNeighborMap {p : ℕ} (u : ZMod p × ZMod p) (z : ZMod p) : ZMod p × ZMod p :=
  (z, (u.1 + z) ^ 2 - u.2)

private lemma parabolaNeighborMap_injective {p : ℕ} (u : ZMod p × ZMod p) :
    Function.Injective (parabolaNeighborMap u) := fun _ _ h ↦
  (Prod.ext_iff.mp h).1

private lemma mem_image_parabolaNeighborMap_iff {p : ℕ} [NeZero p] (u v : ZMod p × ZMod p) :
    v ∈ Finset.univ.image (parabolaNeighborMap u) ↔ (u.1 + v.1) ^ 2 = u.2 + v.2 := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, parabolaNeighborMap]
  refine ⟨?_, fun h ↦ ⟨v.1, Prod.ext rfl (by dsimp only; rw [h]; ring)⟩⟩
  rintro ⟨z, rfl⟩
  dsimp only
  ring

/-- The neighbor finset of `u` in `parabolaGraph p` is the image of `z ↦ (z, (u.1 + z) ^ 2 - u.2)`
with `u` itself erased. -/
theorem neighborFinset_parabolaGraph_eq {p : ℕ} [NeZero p] (u : ZMod p × ZMod p) :
    (parabolaGraph p).neighborFinset u =
      (Finset.univ.image (fun z : ZMod p ↦ (z, (u.1 + z) ^ 2 - u.2))).erase u := by
  ext v
  simp only [mem_neighborFinset, parabolaGraph_adj, Finset.mem_erase, ne_eq]
  change u ≠ v ∧ (u.1 + v.1) ^ 2 = u.2 + v.2 ↔
    v ≠ u ∧ v ∈ Finset.univ.image (parabolaNeighborMap u)
  rw [mem_image_parabolaNeighborMap_iff u v]
  exact ⟨fun ⟨huv, heq⟩ ↦ ⟨Ne.symm huv, heq⟩, fun ⟨hvu, heq⟩ ↦ ⟨Ne.symm hvu, heq⟩⟩

/-- Vertices `(x, y)` on the parabola `(x + x) ^ 2 = y + y` have degree `p - 1` in
`parabolaGraph p`. -/
theorem degree_parabolaGraph_eq_sub_one {p : ℕ} [NeZero p] {u : ZMod p × ZMod p}
    (h : (u.1 + u.1) ^ 2 = u.2 + u.2) :
    (parabolaGraph p).degree u = p - 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_parabolaGraph_eq]
  change #((Finset.univ.image (parabolaNeighborMap u)).erase u) = p - 1
  have hu_mem : u ∈ Finset.univ.image (parabolaNeighborMap u) :=
    (mem_image_parabolaNeighborMap_iff u u).mpr h
  rw [Finset.card_erase_of_mem hu_mem,
    Finset.card_image_of_injective _ (parabolaNeighborMap_injective u),
    Finset.card_univ, ZMod.card]

/-- Vertices `(x, y)` off the parabola `(x + x) ^ 2 = y + y` have degree `p` in `parabolaGraph p`.
-/
theorem degree_parabolaGraph_eq {p : ℕ} [NeZero p] {u : ZMod p × ZMod p}
    (h : (u.1 + u.1) ^ 2 ≠ u.2 + u.2) :
    (parabolaGraph p).degree u = p := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_parabolaGraph_eq]
  change #((Finset.univ.image (parabolaNeighborMap u)).erase u) = p
  have hu_nmem : u ∉ Finset.univ.image (parabolaNeighborMap u) := by
    rw [mem_image_parabolaNeighborMap_iff]
    exact h
  rw [Finset.erase_eq_of_notMem hu_nmem,
    Finset.card_image_of_injective _ (parabolaNeighborMap_injective u),
    Finset.card_univ, ZMod.card]

/-- Every vertex in `parabolaGraph p` (`p ≠ 0`) has degree at least `p - 1`. -/
theorem sub_one_le_degree_parabolaGraph (p : ℕ) [NeZero p] (u : ZMod p × ZMod p) :
    p - 1 ≤ (parabolaGraph p).degree u := by
  by_cases h : (u.1 + u.1) ^ 2 = u.2 + u.2
  · rw [degree_parabolaGraph_eq_sub_one h]
  · rw [degree_parabolaGraph_eq h]
    exact Nat.sub_le p 1

/-- Every vertex in `parabolaGraph p` (`p ≠ 0`) has degree at most `p`. -/
theorem degree_parabolaGraph_le (p : ℕ) [NeZero p] (u : ZMod p × ZMod p) :
    (parabolaGraph p).degree u ≤ p := by
  by_cases h : (u.1 + u.1) ^ 2 = u.2 + u.2
  · rw [degree_parabolaGraph_eq_sub_one h]
    exact Nat.sub_le p 1
  · rw [degree_parabolaGraph_eq h]

/-- The sum of all vertex degrees in `parabolaGraph p` (`p ≠ 0`) is at most `p ^ 3`. -/
theorem sum_degree_parabolaGraph_le (p : ℕ) [NeZero p] :
    ∑ u : ZMod p × ZMod p, (parabolaGraph p).degree u ≤ p ^ 3 := by
  calc ∑ u : ZMod p × ZMod p, (parabolaGraph p).degree u
      ≤ ∑ _u : ZMod p × ZMod p, p := Finset.sum_le_sum fun u _ ↦ degree_parabolaGraph_le p u
    _ = p ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul]
        ring

/-! ### 4. Characteristic-Two Sharpness Witness -/

/-- Over $\mathbb{F}_2$, the parabola equation `(x + z) ^ 2 = y + w` admits two distinct solutions
for the pair `(0, 0)` and `(1, 1)`, showing why oddness of `p` is essential for common-neighbor
uniqueness. -/
theorem parabolaRelation_two_not_unique :
    ∃ u v w₁ w₂ : ZMod 2 × ZMod 2,
      u ≠ v ∧ w₁ ≠ w₂ ∧
        (u.1 + w₁.1) ^ 2 = u.2 + w₁.2 ∧ (v.1 + w₁.1) ^ 2 = v.2 + w₁.2 ∧
        (u.1 + w₂.1) ^ 2 = u.2 + w₂.2 ∧ (v.1 + w₂.1) ^ 2 = v.2 + w₂.2 := by
  refine ⟨(0, 0), (1, 1), (0, 0), (1, 1), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Papers.arxiv_2108_08753
