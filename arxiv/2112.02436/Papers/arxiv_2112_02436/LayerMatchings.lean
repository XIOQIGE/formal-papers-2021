module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmin Pohoata, Dmitriy Zakharov, "On the
   number of high-dimensional partitions", arXiv:2112.02436v2 (updated 2024-01-21),
   https://arxiv.org/abs/2112.02436v2, DOI: https://doi.org/10.1112/plms.12586. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Optimization.FixedSizeMatching
public import Papers.arxiv_2112_02436.Defs

import Mathlib.Tactic.Positivity

/-!
# Weighted Comparability Graphs and Layer Matching Distributions in $[n]^D$

Formalizes the weighted comparability graphs $G_i$ between consecutive rank layers of the finite box
poset `Fin D → Fin n` and the marginal-preserving random layer matching distributions of Section 2.1
of Pohoata–Zakharov (`arXiv:2112.02436v2`):

1. **Weighted comparability graphs $G_i$, reflection symmetry, coordinate counts, and degrees
   (`boxCoverEdges`, `colorWeight`, `coverEdgeWeight`, `boxReflect`, `coordCount`, `boxOutWeight`,
   `boxInWeight`)**:
   Defines the directed cover-edge set $G_i$ between $V_i$ and $V_{i+1}$, the choice-free edge
   weight $w_{vu} = u_t (n - u_t)$ at the unique incremented coordinate $t$, the coordinatewise
   reflection involution $x_s \mapsto n - 1 - x_s$, coordinate multiplicities $b_j(v)$, explicit
   out-degree and in-degree formulas in terms of $b_j$ and $a_j = j(n - j)$, the exact signed
   degree-difference identity across any cover edge, and degree lower bounds guarding positivity
   and edge marginals.
2. **Marginal-preserving layer matching distributions (`IsLayerMatching`, `IsLayerMatchingFamily`,
   `exists_full_layerMatching_distribution_low`, `exists_nearFull_layerMatching_distribution_mid`,
   `exists_layerMatching_distribution_high`, `exists_layerMatching_distribution_all`)**:
   Applies the fixed-cardinality bipartite matching polytope theorem from `PaperLib` to construct
   probability distributions on full matchings far from the middle layer, matchings of size at least
   $(1 - 3/D)|V_i|$ near the middle layer, reflected distributions above the middle layer, and a
   unified layerwise distribution with uniform edge-inclusion upper bound $n / D$.
3. **Non-vacuity and separation witnesses (`exists_nontrivial_isLayerMatching_separation`,
   `exists_nontrivial_isLayerMatchingFamily_separation`,
   `exists_layerMatching_distribution_fin_two_two`)**:
   Exhibits `[Nontrivial]` positive and negative witnesses separating `IsLayerMatching` (both
   equal-cardinality non-cover sets and cover-edge subsets violating endpoint injectivity) and
   `IsLayerMatchingFamily` on `Fin 2 → Fin 2`, together with an active instantiation of
   `exists_layerMatching_distribution_all` at $D = 2, n = 2, i = 0$.

## Main declarations

- `Papers.arxiv_2112_02436.boxCoverEdges`, `Papers.arxiv_2112_02436.colorWeight`,
  `Papers.arxiv_2112_02436.coverEdgeWeight`,
  `Papers.arxiv_2112_02436.coverEdgeWeight_eq_of_coord_succ`,
  `Papers.arxiv_2112_02436.four_mul_coverEdgeWeight_le_sq`
- `Papers.arxiv_2112_02436.boxReflect`, `Papers.arxiv_2112_02436.boxRank_boxReflect`,
  `Papers.arxiv_2112_02436.mem_boxLayer_boxReflect_iff`,
  `Papers.arxiv_2112_02436.boxReflect_swap_mem_boxCoverEdges`,
  `Papers.arxiv_2112_02436.coverEdgeWeight_boxReflect`
- `Papers.arxiv_2112_02436.coordCount`, `Papers.arxiv_2112_02436.sum_coordCount_eq_dim`,
  `Papers.arxiv_2112_02436.sum_coordCount_mul_eq_boxRank`
- `Papers.arxiv_2112_02436.boxOutWeight`, `Papers.arxiv_2112_02436.boxInWeight`,
  `Papers.arxiv_2112_02436.boxOutWeight_eq_sum_coordCount`,
  `Papers.arxiv_2112_02436.boxInWeight_eq_sum_coordCount`,
  `Papers.arxiv_2112_02436.intCast_boxOutWeight_eq`, `Papers.arxiv_2112_02436.sub_le_boxOutWeight`,
  `Papers.arxiv_2112_02436.succ_le_boxInWeight`,
  `Papers.arxiv_2112_02436.mul_lt_two_mul_boxInWeight`,
  `Papers.arxiv_2112_02436.coverEdgeWeight_mul_le_mul_boxOutWeight`
- `Papers.arxiv_2112_02436.IsLayerMatching`,
  `Papers.arxiv_2112_02436.IsLayerMatching.card_le_left`,
  `Papers.arxiv_2112_02436.IsLayerMatching.card_le_right`,
  `Papers.arxiv_2112_02436.IsLayerMatchingFamily`
- `Papers.arxiv_2112_02436.exists_full_layerMatching_distribution_low`,
  `Papers.arxiv_2112_02436.exists_nearFull_layerMatching_distribution_mid`,
  `Papers.arxiv_2112_02436.exists_layerMatching_distribution_high`,
  `Papers.arxiv_2112_02436.exists_layerMatching_distribution_all`
- `Papers.arxiv_2112_02436.exists_nontrivial_isLayerMatching_separation`,
  `Papers.arxiv_2112_02436.exists_nontrivial_isLayerMatchingFamily_separation`,
  `Papers.arxiv_2112_02436.exists_layerMatching_distribution_fin_two_two`,
  `Papers.arxiv_2112_02436.exists_bipartiteRel_matching_distribution_witness`

## Source correspondence

Source file: `main.tex`:

- `main.tex:182–185` (Lemma 2.1, fixed-size bipartite matching marginal distribution):
  `BipartiteMatching.exists_matching_distribution`,
  `BipartiteMatching.exists_bipartiteRel_matching_distribution`,
  `BipartiteMatching.exists_bipartiteRel_matching_distribution_ite` (imported from
  `PaperLib.Combinatorics.Optimization.FixedSizeMatching`), and
  `Papers.arxiv_2112_02436.exists_bipartiteRel_matching_distribution_witness`.
- `main.tex:212–255, 271, 306` (weighted comparability graphs $G_i$, coordinate counts $b_j(v)$,
  weights $w_{vu}$ and $a_j$, Equations (2.2)–(2.6), degree-difference identity `main.tex:251–255`,
  and uniform marginal bound `main.tex:306`):
  `Papers.arxiv_2112_02436.boxCoverEdges`, `Papers.arxiv_2112_02436.colorWeight`,
  `Papers.arxiv_2112_02436.coverEdgeWeight`,
  `Papers.arxiv_2112_02436.coverEdgeWeight_eq_of_coord_succ`,
  `Papers.arxiv_2112_02436.four_mul_coverEdgeWeight_le_sq`,
  `Papers.arxiv_2112_02436.boxReflect`, `Papers.arxiv_2112_02436.coordCount`,
  `Papers.arxiv_2112_02436.sum_coordCount_eq_dim`,
  `Papers.arxiv_2112_02436.sum_coordCount_mul_eq_boxRank`,
  `Papers.arxiv_2112_02436.boxOutWeight`, `Papers.arxiv_2112_02436.boxInWeight`,
  `Papers.arxiv_2112_02436.boxOutWeight_eq_sum_coordCount`,
  `Papers.arxiv_2112_02436.boxInWeight_eq_sum_coordCount`,
  `Papers.arxiv_2112_02436.intCast_boxOutWeight_eq`,
  `Papers.arxiv_2112_02436.sub_le_boxOutWeight`, `Papers.arxiv_2112_02436.succ_le_boxInWeight`,
  `Papers.arxiv_2112_02436.mul_sum_coordCount_le_boxInWeight`,
  `Papers.arxiv_2112_02436.mul_lt_two_mul_boxInWeight`,
  `Papers.arxiv_2112_02436.coverEdgeWeight_mul_le_mul_boxOutWeight`.
- `main.tex:216–222, 257–285` (Lemma 2.2, Equations (2.5) and (2.7)):
  `Papers.arxiv_2112_02436.IsLayerMatching`, `Papers.arxiv_2112_02436.IsLayerMatchingFamily`,
  `Papers.arxiv_2112_02436.exists_full_layerMatching_distribution_low`,
  `Papers.arxiv_2112_02436.exists_nearFull_layerMatching_distribution_mid`,
  `Papers.arxiv_2112_02436.exists_layerMatching_distribution_high`,
  `Papers.arxiv_2112_02436.exists_layerMatching_distribution_all`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2112_02436

/-- Computable strict-inequality decidability on `Fin D → Fin n` induced by `DecidableLE`. -/
scoped instance instDecidableLTBox {D n : ℕ} : DecidableLT (Fin D → Fin n) :=
  decidableLTOfDecidableLE

/-! ### 1. Weighted comparability graphs, reflection, coordinate counts, and vertex degrees -/

/-- Directed cover edges of the comparability graph $G_i$ between consecutive box layers
`boxLayer D n i` and `boxLayer D n (i + 1)`. -/
def boxCoverEdges (D n i : ℕ) : Finset ((Fin D → Fin n) × (Fin D → Fin n)) :=
  (boxLayer D n i ×ˢ boxLayer D n (i + 1)).filter fun e ↦ e.1 < e.2

/-- Definitional unfolding of `Papers.arxiv_2112_02436.boxCoverEdges`. -/
theorem boxCoverEdges_def (D n i : ℕ) :
    boxCoverEdges D n i =
      (boxLayer D n i ×ˢ boxLayer D n (i + 1)).filter fun e ↦ e.1 < e.2 := rfl

@[simp, grind =]
theorem mem_boxCoverEdges_iff {D n i : ℕ} {e : (Fin D → Fin n) × (Fin D → Fin n)} :
    e ∈ boxCoverEdges D n i ↔
      e.1 ∈ boxLayer D n i ∧ e.2 ∈ boxLayer D n (i + 1) ∧ e.1 < e.2 := by
  rw [boxCoverEdges_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Color weight $a_j = j(n - j)$ attached to coordinate value $j$ in $[n]^D$. -/
def colorWeight (n j : ℕ) : ℕ :=
  j * (n - j)

/-- Definitional unfolding of `Papers.arxiv_2112_02436.colorWeight`. -/
theorem colorWeight_def (n j : ℕ) : colorWeight n j = j * (n - j) := rfl

@[simp, grind =]
theorem colorWeight_apply (n j : ℕ) : colorWeight n j = j * (n - j) := rfl

theorem colorWeight_zero (n : ℕ) : colorWeight n 0 = 0 := by simp

theorem colorWeight_self (n : ℕ) : colorWeight n n = 0 := by simp

/-- Symmetry $a_{n - j} = a_j$ of `colorWeight` for $j \le n$. -/
theorem colorWeight_sub_self {n j : ℕ} (hj : j ≤ n) :
    colorWeight n (n - j) = colorWeight n j := by
  rw [colorWeight_def, colorWeight_def, Nat.sub_sub_self hj, Nat.mul_comm]

/-- Choice-free edge weight $w_{vu} = \sum_{s=1}^D (u_s - v_s) u_s (n - u_s)$ on `Fin D → Fin n`,
which evaluates to $u_t (n - u_t)$ at the unique incremented coordinate $t$ on any cover edge. -/
def coverEdgeWeight {D n : ℕ} (v u : Fin D → Fin n) : ℕ :=
  ∑ s : Fin D, ((u s : ℕ) - (v s : ℕ)) * ((u s : ℕ) * (n - (u s : ℕ)))

/-- Definitional unfolding of `Papers.arxiv_2112_02436.coverEdgeWeight`. -/
theorem coverEdgeWeight_def {D n : ℕ} :
    (coverEdgeWeight : (Fin D → Fin n) → (Fin D → Fin n) → ℕ) =
      fun v u ↦ ∑ s : Fin D, ((u s : ℕ) - (v s : ℕ)) * ((u s : ℕ) * (n - (u s : ℕ))) := rfl

@[simp, grind =]
theorem coverEdgeWeight_apply {D n : ℕ} (v u : Fin D → Fin n) :
    coverEdgeWeight v u =
      ∑ s : Fin D, ((u s : ℕ) - (v s : ℕ)) * ((u s : ℕ) * (n - (u s : ℕ))) := rfl

/-- On a cover edge `(v, u) ∈ boxCoverEdges D n i` whose unique incremented coordinate is `t`
(`(u t : ℕ) = (v t : ℕ) + 1`), `coverEdgeWeight v u` equals `(u t : ℕ) * (n - (u t : ℕ))`. -/
theorem coverEdgeWeight_eq_of_coord_succ {D n i : ℕ} {v u : Fin D → Fin n} {t : Fin D}
    (he : (v, u) ∈ boxCoverEdges D n i) (ht : (u t : ℕ) = (v t : ℕ) + 1) :
    coverEdgeWeight v u = (u t : ℕ) * (n - (u t : ℕ)) := by
  obtain ⟨hv, hu, hvu⟩ := mem_boxCoverEdges_iff.mp he
  obtain ⟨t₀, ht₀, huniq⟩ := existsUnique_coord_eq_succ_of_lt_boxLayer_succ hv hu hvu
  obtain ⟨t₁, ht₁, hother⟩ := (lt_and_mem_boxLayer_succ_iff hv hu).mp hvu
  have htt₀ : t = t₀ := huniq t ht
  have ht₁t₀ : t₁ = t₀ := huniq t₁ ht₁
  have hother_t : ∀ s ≠ t, u s = v s :=
    fun s hs ↦ hother s (by rw [ht₁t₀, ← htt₀]; exact hs)
  rw [coverEdgeWeight_apply, Finset.sum_eq_single t]
  · have hdiff : (u t : ℕ) - (v t : ℕ) = 1 := by omega
    rw [hdiff, Nat.one_mul]
  · intro s _ hst
    rw [hother_t s hst, Nat.sub_self, Nat.zero_mul]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ t))

/-- AM-GM bound $4 w_{vu} \le n^2$ on every cover edge `(v, u) ∈ boxCoverEdges D n i`. -/
theorem four_mul_coverEdgeWeight_le_sq {D n i : ℕ} {v u : Fin D → Fin n}
    (he : (v, u) ∈ boxCoverEdges D n i) :
    4 * coverEdgeWeight v u ≤ n ^ 2 := by
  obtain ⟨hv, hu, hvu⟩ := mem_boxCoverEdges_iff.mp he
  obtain ⟨t, ht, -⟩ := (lt_and_mem_boxLayer_succ_iff hv hu).mp hvu
  rw [coverEdgeWeight_eq_of_coord_succ he ht]
  have hut_le : (u t : ℕ) ≤ n := (u t).isLt.le
  have hint : (4 : ℤ) * (((u t : ℕ) : ℤ) * ((n : ℤ) - ((u t : ℕ) : ℤ))) ≤ (n : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (2 * ((u t : ℕ) : ℤ) - (n : ℤ))]
  have hcast : ((4 * ((u t : ℕ) * (n - (u t : ℕ))) : ℕ) : ℤ) ≤ ((n ^ 2 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hut_le]
    exact hint
  exact Int.ofNat_le.mp hcast

/-- Coordinatewise order-reversing reflection $x_s \mapsto n - 1 - x_s$ on `Fin D → Fin n`. -/
def boxReflect {D n : ℕ} (x : Fin D → Fin n) : Fin D → Fin n :=
  fun s ↦ ⟨n - 1 - (x s : ℕ), by have := (x s).isLt; omega⟩

/-- Definitional unfolding of `Papers.arxiv_2112_02436.boxReflect`. -/
theorem boxReflect_def {D n : ℕ} (x : Fin D → Fin n) :
    boxReflect x = fun s ↦ ⟨n - 1 - (x s : ℕ), by have := (x s).isLt; omega⟩ := rfl

@[simp, grind =]
theorem val_boxReflect_apply {D n : ℕ} (x : Fin D → Fin n) (s : Fin D) :
    (boxReflect x s : ℕ) = n - 1 - (x s : ℕ) := rfl

/-- `boxReflect` is an involution on `Fin D → Fin n`. -/
@[simp]
theorem boxReflect_boxReflect {D n : ℕ} (x : Fin D → Fin n) :
    boxReflect (boxReflect x) = x := by
  funext s
  apply Fin.ext
  have hs := (x s).isLt
  simp only [val_boxReflect_apply]
  omega

/-- `boxReflect` is injective on `Fin D → Fin n`. -/
theorem boxReflect_injective {D n : ℕ} :
    Function.Injective (boxReflect : (Fin D → Fin n) → (Fin D → Fin n)) :=
  Function.LeftInverse.injective boxReflect_boxReflect

/-- `boxReflect` reverses the coordinatewise partial order `≤`. -/
@[simp]
theorem boxReflect_le_boxReflect_iff {D n : ℕ} {x y : Fin D → Fin n} :
    boxReflect x ≤ boxReflect y ↔ y ≤ x := by
  refine ⟨fun h s ↦ ?_, fun h s ↦ ?_⟩
  · have hs : n - 1 - (x s : ℕ) ≤ n - 1 - (y s : ℕ) := h s
    have hx := (x s).isLt
    have hy := (y s).isLt
    change (y s : ℕ) ≤ (x s : ℕ)
    omega
  · have hs : (y s : ℕ) ≤ (x s : ℕ) := h s
    change n - 1 - (x s : ℕ) ≤ n - 1 - (y s : ℕ)
    omega

/-- `boxReflect` reverses strict coordinatewise inequality `<`. -/
@[simp]
theorem boxReflect_lt_boxReflect_iff {D n : ℕ} {x y : Fin D → Fin n} :
    boxReflect x < boxReflect y ↔ y < x := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, boxReflect_le_boxReflect_iff,
    boxReflect_le_boxReflect_iff]

/-- Rank inversion identity `boxRank (boxReflect x) = (n - 1) * D - boxRank x`. -/
theorem boxRank_boxReflect {D n : ℕ} (x : Fin D → Fin n) :
    boxRank (boxReflect x) = (n - 1) * D - boxRank x := by
  have hsum : boxRank (boxReflect x) + boxRank x = (n - 1) * D := by
    rw [boxRank_apply, boxRank_apply, ← Finset.sum_add_distrib]
    calc
      ∑ s : Fin D, ((boxReflect x s : ℕ) + (x s : ℕ))
          = ∑ _s : Fin D, (n - 1) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have hs := (x s).isLt
            simp only [val_boxReflect_apply]
            omega
      _ = D * (n - 1) := by simp
      _ = (n - 1) * D := Nat.mul_comm D (n - 1)
  omega

/-- Layer inversion equivalence for `boxReflect` at any rank `i ≤ (n - 1) * D`. -/
theorem mem_boxLayer_boxReflect_iff {D n i : ℕ} (hi : i ≤ (n - 1) * D) {x : Fin D → Fin n} :
    boxReflect x ∈ boxLayer D n i ↔ x ∈ boxLayer D n ((n - 1) * D - i) := by
  rw [mem_boxLayer_iff, mem_boxLayer_iff, boxRank_boxReflect]
  have hle := boxRank_le_mul x
  omega

/-- Reflecting and swapping endpoints sends `boxCoverEdges D n i` into
`boxCoverEdges D n ((n - 1) * D - 1 - i)`. -/
theorem boxReflect_swap_mem_boxCoverEdges {D n i : ℕ} {v u : Fin D → Fin n}
    (he : (v, u) ∈ boxCoverEdges D n i) :
    (boxReflect u, boxReflect v) ∈ boxCoverEdges D n ((n - 1) * D - 1 - i) := by
  obtain ⟨hv, hu, hvu⟩ := mem_boxCoverEdges_iff.mp he
  have hrv : boxRank v = i := mem_boxLayer_iff.mp hv
  have hru : boxRank u = i + 1 := mem_boxLayer_iff.mp hu
  have hi_lt : i + 1 ≤ (n - 1) * D := hru ▸ boxRank_le_mul u
  rw [mem_boxCoverEdges_iff, mem_boxLayer_iff, mem_boxLayer_iff, boxRank_boxReflect,
    boxRank_boxReflect, boxReflect_lt_boxReflect_iff]
  exact ⟨by omega, by omega, hvu⟩

/-- Reflection invariance of cover-edge weights: `w_{(R u)(R v)} = w_{vu}` for every
`(v, u) ∈ boxCoverEdges D n i`. -/
theorem coverEdgeWeight_boxReflect {D n i : ℕ} {v u : Fin D → Fin n}
    (he : (v, u) ∈ boxCoverEdges D n i) :
    coverEdgeWeight (boxReflect u) (boxReflect v) = coverEdgeWeight v u := by
  obtain ⟨hv, hu, hvu⟩ := mem_boxCoverEdges_iff.mp he
  dsimp only at hv hu hvu
  obtain ⟨t, ht, -⟩ := (lt_and_mem_boxLayer_succ_iff hv hu).mp hvu
  have he' := boxReflect_swap_mem_boxCoverEdges he
  have hut : (u t : ℕ) < n := (u t).isLt
  have hvt : (v t : ℕ) < n := (v t).isLt
  have ht' : (boxReflect v t : ℕ) = (boxReflect u t : ℕ) + 1 := by
    simp only [val_boxReflect_apply]
    omega
  rw [coverEdgeWeight_eq_of_coord_succ he' ht', coverEdgeWeight_eq_of_coord_succ he ht]
  have hval : (boxReflect v t : ℕ) = n - (u t : ℕ) := by
    simp only [val_boxReflect_apply]
    omega
  rw [hval, Nat.sub_sub_self hut.le, Nat.mul_comm]

/-- Number $b_j(v)$ of coordinates of `v : Fin D → Fin n` equal to `j`. -/
def coordCount {D n : ℕ} (v : Fin D → Fin n) (j : ℕ) : ℕ :=
  #(Finset.univ.filter fun s : Fin D ↦ (v s : ℕ) = j)

/-- Definitional unfolding of `Papers.arxiv_2112_02436.coordCount`. -/
theorem coordCount_def {D n : ℕ} (v : Fin D → Fin n) (j : ℕ) :
    coordCount v j = #(Finset.univ.filter fun s : Fin D ↦ (v s : ℕ) = j) := rfl

@[simp, grind =]
theorem coordCount_apply {D n : ℕ} (v : Fin D → Fin n) (j : ℕ) :
    coordCount v j = #(Finset.univ.filter fun s : Fin D ↦ (v s : ℕ) = j) := rfl

private lemma biUnion_filter_coord_eq_univ {D n : ℕ} (v : Fin D → Fin n) :
    (Finset.range n).biUnion (fun j ↦ Finset.univ.filter fun s : Fin D ↦ (v s : ℕ) = j) =
      Finset.univ := by
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  exact ⟨(v s : ℕ), (v s).isLt, rfl⟩

private lemma pairwiseDisjoint_filter_coord {D n : ℕ} (v : Fin D → Fin n) :
    (Finset.range n : Set ℕ).PairwiseDisjoint
      (fun j ↦ Finset.univ.filter fun s : Fin D ↦ (v s : ℕ) = j) := by
  intro j₁ _ j₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  rw [Finset.mem_filter] at hs₁ hs₂
  exact hne (hs₁.2.symm.trans hs₂.2)

/-- First coordinate-count identity $\sum_{j=0}^{n-1} b_j(v) = D$. -/
theorem sum_coordCount_eq_dim {D n : ℕ} (v : Fin D → Fin n) :
    ∑ j ∈ Finset.range n, coordCount v j = D := by
  simp only [coordCount_apply]
  rw [← Finset.card_biUnion (pairwiseDisjoint_filter_coord v), biUnion_filter_coord_eq_univ,
    Finset.card_univ, Fintype.card_fin]

private lemma sum_fin_eq_sum_coordCount {D n : ℕ} (v : Fin D → Fin n) (g : ℕ → ℕ) :
    ∑ s : Fin D, g (v s : ℕ) = ∑ j ∈ Finset.range n, coordCount v j * g j := by
  conv_lhs => rw [← biUnion_filter_coord_eq_univ v]
  rw [Finset.sum_biUnion (pairwiseDisjoint_filter_coord v)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    ∑ s ∈ Finset.univ.filter (fun s : Fin D ↦ (v s : ℕ) = j), g (v s : ℕ)
        = ∑ _s ∈ Finset.univ.filter (fun s : Fin D ↦ (v s : ℕ) = j), g j :=
          Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
    _ = coordCount v j * g j := by simp [coordCount_apply]

/-- Second coordinate-count identity $\sum_{j=0}^{n-1} b_j(v) j = r(v)$. -/
theorem sum_coordCount_mul_eq_boxRank {D n : ℕ} (v : Fin D → Fin n) :
    ∑ j ∈ Finset.range n, coordCount v j * j = boxRank v := by
  rw [boxRank_apply, sum_fin_eq_sum_coordCount v (fun j ↦ j)]

/-- Weighted out-degree $\deg_{G_i} v = \sum_{u \in V_{i+1},\, v < u} w_{vu}$ of $v$ in $G_i$. -/
def boxOutWeight (D n i : ℕ) (v : Fin D → Fin n) : ℕ :=
  ∑ u ∈ boxLayer D n (i + 1), if v < u then coverEdgeWeight v u else 0

/-- Definitional unfolding of `Papers.arxiv_2112_02436.boxOutWeight`. -/
theorem boxOutWeight_def (D n i : ℕ) (v : Fin D → Fin n) :
    boxOutWeight D n i v =
      ∑ u ∈ boxLayer D n (i + 1), if v < u then coverEdgeWeight v u else 0 := rfl

@[simp, grind =]
theorem boxOutWeight_apply (D n i : ℕ) (v : Fin D → Fin n) :
    boxOutWeight D n i v =
      ∑ u ∈ boxLayer D n (i + 1), if v < u then coverEdgeWeight v u else 0 := rfl

/-- Weighted in-degree $\deg_{G_i} u = \sum_{v \in V_i,\, v < u} w_{vu}$ of $u$ in $G_i$. -/
def boxInWeight (D n i : ℕ) (u : Fin D → Fin n) : ℕ :=
  ∑ v ∈ boxLayer D n i, if v < u then coverEdgeWeight v u else 0

/-- Definitional unfolding of `Papers.arxiv_2112_02436.boxInWeight`. -/
theorem boxInWeight_def (D n i : ℕ) (u : Fin D → Fin n) :
    boxInWeight D n i u =
      ∑ v ∈ boxLayer D n i, if v < u then coverEdgeWeight v u else 0 := rfl

@[simp, grind =]
theorem boxInWeight_apply (D n i : ℕ) (u : Fin D → Fin n) :
    boxInWeight D n i u =
      ∑ v ∈ boxLayer D n i, if v < u then coverEdgeWeight v u else 0 := rfl

private lemma boxOutWeight_eq_sum_fin {D n i : ℕ} {v : Fin D → Fin n}
    (hv : v ∈ boxLayer D n i) :
    boxOutWeight D n i v = ∑ t : Fin D, colorWeight n ((v t : ℕ) + 1) := by
  rw [boxOutWeight_apply, ← Finset.sum_filter]
  let S := Finset.univ.filter fun t : Fin D ↦ (v t : ℕ) + 1 < n
  have hbij :
      ∑ u ∈ (boxLayer D n (i + 1)).filter (fun u ↦ v < u), coverEdgeWeight v u =
        ∑ t ∈ S, colorWeight n ((v t : ℕ) + 1) := by
    refine (Finset.sum_bij
      (fun t ht ↦ Function.update v t ⟨(v t : ℕ) + 1, (Finset.mem_filter.mp ht).2⟩)
      ?_ ?_ ?_ ?_).symm
    · intro t ht
      have hlt : (v t : ℕ) + 1 < n := (Finset.mem_filter.mp ht).2
      rw [Finset.mem_filter, mem_boxLayer_iff, boxRank_update_succ v t hlt, mem_boxLayer_iff.mp hv]
      refine ⟨rfl, (lt_and_mem_boxLayer_succ_iff hv ?_).mpr ⟨t, ?_, fun s hst ↦ ?_⟩⟩
      · rw [mem_boxLayer_iff, boxRank_update_succ v t hlt, mem_boxLayer_iff.mp hv]
      · simp
      · exact Function.update_of_ne hst _ _
    · intro t₁ _ t₂ _ heq
      by_contra hne
      have hval := congrArg (fun x : Fin D → Fin n ↦ (x t₁ : ℕ)) heq
      simp only [Function.update_self, Function.update_of_ne hne] at hval
      omega
    · intro u hu
      obtain ⟨hu_lay, hvu⟩ := Finset.mem_filter.mp hu
      obtain ⟨t, ht_eq, hother⟩ := (lt_and_mem_boxLayer_succ_iff hv hu_lay).mp hvu
      have hlt : (v t : ℕ) + 1 < n := ht_eq ▸ (u t).isLt
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩, ?_⟩
      funext s
      by_cases hst : s = t
      · subst hst
        exact Fin.ext (by simp [ht_eq])
      · rw [Function.update_of_ne hst, hother s hst]
    · intro t ht
      have hlt : (v t : ℕ) + 1 < n := (Finset.mem_filter.mp ht).2
      let u := Function.update v t ⟨(v t : ℕ) + 1, hlt⟩
      have hu_lay : u ∈ boxLayer D n (i + 1) := by
        rw [mem_boxLayer_iff, boxRank_update_succ v t hlt, mem_boxLayer_iff.mp hv]
      have hvu : v < u := (lt_and_mem_boxLayer_succ_iff hv hu_lay).mpr
        ⟨t, by simp [u], fun s hst ↦ Function.update_of_ne hst _ _⟩
      have he : (v, u) ∈ boxCoverEdges D n i := mem_boxCoverEdges_iff.mpr ⟨hv, hu_lay, hvu⟩
      have hsucc : (u t : ℕ) = (v t : ℕ) + 1 := by simp [u]
      rw [coverEdgeWeight_eq_of_coord_succ he hsucc, hsucc, colorWeight_apply]
  rw [hbij]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht ↦ ?_
  have hnot : ¬ (v t : ℕ) + 1 < n :=
    fun hlt ↦ ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩)
  have hvt : (v t : ℕ) < n := (v t).isLt
  have heq : (v t : ℕ) + 1 = n := by omega
  rw [heq, colorWeight_self]

private lemma boxInWeight_eq_sum_fin {D n i : ℕ} {u : Fin D → Fin n}
    (hu : u ∈ boxLayer D n (i + 1)) :
    boxInWeight D n i u = ∑ t : Fin D, colorWeight n (u t : ℕ) := by
  have hru : boxRank u = i + 1 := mem_boxLayer_iff.mp hu
  have hi_le : i + 1 ≤ (n - 1) * D := hru ▸ boxRank_le_mul u
  set i' := (n - 1) * D - 1 - i
  have hru' : boxReflect u ∈ boxLayer D n i' := by
    rw [mem_boxLayer_iff, boxRank_boxReflect, hru]
    omega
  have hbij : boxInWeight D n i u = boxOutWeight D n i' (boxReflect u) := by
    rw [boxInWeight_apply, boxOutWeight_apply, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun v _ ↦ boxReflect v) ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨hv_lay, hvu⟩ := Finset.mem_filter.mp hv
      have hrv : boxRank v = i := mem_boxLayer_iff.mp hv_lay
      rw [Finset.mem_filter, mem_boxLayer_iff, boxRank_boxReflect, hrv,
        boxReflect_lt_boxReflect_iff]
      exact ⟨by omega, hvu⟩
    · intro v₁ _ v₂ _ h
      exact boxReflect_injective h
    · intro w hw
      obtain ⟨hw_lay, hwu⟩ := Finset.mem_filter.mp hw
      have hrw : boxRank w = i' + 1 := mem_boxLayer_iff.mp hw_lay
      refine ⟨boxReflect w, Finset.mem_filter.mpr ⟨?_, ?_⟩, boxReflect_boxReflect w⟩
      · rw [mem_boxLayer_iff, boxRank_boxReflect, hrw]
        omega
      · simpa using boxReflect_lt_boxReflect_iff.mpr hwu
    · intro v hv
      obtain ⟨hv_lay, hvu⟩ := Finset.mem_filter.mp hv
      exact (coverEdgeWeight_boxReflect (mem_boxCoverEdges_iff.mpr ⟨hv_lay, hu, hvu⟩)).symm
  rw [hbij, boxOutWeight_eq_sum_fin hru']
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hut := (u t).isLt
  have hval : (boxReflect u t : ℕ) + 1 = n - (u t : ℕ) := by
    simp only [val_boxReflect_apply]
    omega
  rw [hval, colorWeight_sub_self hut.le]

/-- Explicit out-degree formula $\deg_{G_i} v = \sum_{j=0}^{n-2} b_j(v) a_{j+1}$ for $v \in V_i$. -/
theorem boxOutWeight_eq_sum_coordCount {D n i : ℕ} {v : Fin D → Fin n}
    (hv : v ∈ boxLayer D n i) :
    boxOutWeight D n i v =
      ∑ j ∈ Finset.range (n - 1), coordCount v j * colorWeight n (j + 1) := by
  rw [boxOutWeight_eq_sum_fin hv, sum_fin_eq_sum_coordCount v (fun j ↦ colorWeight n (j + 1))]
  rcases n with _ | m
  · simp
  · simp [Finset.sum_range_succ]

/-- Explicit in-degree formula $\deg_{G_i} u = \sum_{j=1}^{n-1} b_j(u) a_j$ for $u \in V_{i+1}$. -/
theorem boxInWeight_eq_sum_coordCount {D n i : ℕ} {u : Fin D → Fin n}
    (hu : u ∈ boxLayer D n (i + 1)) :
    boxInWeight D n i u = ∑ j ∈ Finset.Ico 1 n, coordCount u j * colorWeight n j := by
  rw [boxInWeight_eq_sum_fin hu, sum_fin_eq_sum_coordCount u (colorWeight n)]
  rcases n with _ | m
  · simp
  · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
    simp

/-- Exact signed degree-difference identity across any cover edge `(v, u) ∈ boxCoverEdges D n i`
with incremented coordinate `(u t : ℕ) = (v t : ℕ) + 1`:
$\deg_{G_i}(v) = \deg_{G_i}(u) + D(n - 1) - 2(i + 1) + 2 u_t - n + 1$. -/
theorem intCast_boxOutWeight_eq {D n i : ℕ} {v u : Fin D → Fin n} {t : Fin D}
    (he : (v, u) ∈ boxCoverEdges D n i) (ht : (u t : ℕ) = (v t : ℕ) + 1) :
    (boxOutWeight D n i v : ℤ) =
      (boxInWeight D n i u : ℤ) + (D : ℤ) * ((n : ℤ) - 1) - 2 * ((i : ℤ) + 1) +
        2 * ((u t : ℕ) : ℤ) - (n : ℤ) + 1 := by
  obtain ⟨hv, hu, hvu⟩ := mem_boxCoverEdges_iff.mp he
  obtain ⟨t₀, ht₀, huniq⟩ := existsUnique_coord_eq_succ_of_lt_boxLayer_succ hv hu hvu
  obtain ⟨t₁, ht₁, hother⟩ := (lt_and_mem_boxLayer_succ_iff hv hu).mp hvu
  have htt₁ : t = t₁ := (huniq t ht).trans (huniq t₁ ht₁).symm
  have hother_t : ∀ s ≠ t, u s = v s := fun s hs ↦ hother s (htt₁ ▸ hs)
  rw [boxOutWeight_eq_sum_fin hv, boxInWeight_eq_sum_fin hu, Nat.cast_sum, Nat.cast_sum]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun s : Fin D ↦ (colorWeight n ((v s : ℕ) + 1) : ℤ)) (Finset.mem_univ t)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun s : Fin D ↦ (colorWeight n (u s : ℕ) : ℤ)) (Finset.mem_univ t)
  have hstep : ∀ s ∈ Finset.univ.erase t,
      (colorWeight n ((v s : ℕ) + 1) : ℤ) - (colorWeight n (u s : ℕ) : ℤ) =
        (n : ℤ) - 1 - 2 * ((u s : ℕ) : ℤ) := by
    intro s hs
    have hne : s ≠ t := Finset.ne_of_mem_erase hs
    have hus := (u s).isLt
    rw [← hother_t s hne, colorWeight_apply, colorWeight_apply]
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt hus), Nat.cast_sub hus.le]
    ring
  have hdiff :
      (∑ s ∈ Finset.univ.erase t, (colorWeight n ((v s : ℕ) + 1) : ℤ)) -
        (∑ s ∈ Finset.univ.erase t, (colorWeight n (u s : ℕ) : ℤ)) =
      ∑ s ∈ Finset.univ.erase t, ((n : ℤ) - 1 - 2 * ((u s : ℕ) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hstep
  have hD_pos : 1 ≤ D := Fin.pos t
  have hcard_er : (#(Finset.univ.erase t) : ℤ) = (D : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hD_pos, Nat.cast_one]
  have hru : (∑ s : Fin D, ((u s : ℕ) : ℤ)) = (i : ℤ) + 1 := by
    exact_mod_cast mem_boxLayer_iff.mp hu
  have hru_er :
      ((u t : ℕ) : ℤ) + ∑ s ∈ Finset.univ.erase t, ((u s : ℕ) : ℤ) = (i : ℤ) + 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun s : Fin D ↦ ((u s : ℕ) : ℤ)) (Finset.mem_univ t),
      hru]
  have heval_er :
      ∑ s ∈ Finset.univ.erase t, ((n : ℤ) - 1 - 2 * ((u s : ℕ) : ℤ)) =
        ((D : ℤ) - 1) * ((n : ℤ) - 1) - 2 * ((i : ℤ) + 1 - ((u t : ℕ) : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_er, ← Finset.mul_sum]
    linarith [hru_er]
  have hsame : (colorWeight n ((v t : ℕ) + 1) : ℤ) = (colorWeight n (u t : ℕ) : ℤ) := by
    rw [ht]
  linarith [h1, h2, hdiff, heval_er, hsame]

/-- Lower bound `(n - 1) * D - i ≤ boxOutWeight D n i v` for every `v ∈ boxLayer D n i`. -/
theorem sub_le_boxOutWeight {D n i : ℕ} {v : Fin D → Fin n} (hv : v ∈ boxLayer D n i) :
    (n - 1) * D - i ≤ boxOutWeight D n i v := by
  rw [boxOutWeight_eq_sum_fin hv, ← mem_boxLayer_iff.mp hv, ← boxRank_boxReflect v, boxRank_apply]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hvs := (v s).isLt
  rw [val_boxReflect_apply, colorWeight_apply]
  have hsub : n - ((v s : ℕ) + 1) = n - 1 - (v s : ℕ) := by omega
  rw [hsub]
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-- Positivity `0 < boxOutWeight D n i v` whenever `v ∈ boxLayer D n i` and `i < (n - 1) * D`. -/
theorem boxOutWeight_pos {D n i : ℕ} {v : Fin D → Fin n} (hv : v ∈ boxLayer D n i)
    (hi : i < (n - 1) * D) :
    0 < boxOutWeight D n i v :=
  lt_of_lt_of_le (Nat.sub_pos_of_lt hi) (sub_le_boxOutWeight hv)

/-- Lower bound `i + 1 ≤ boxInWeight D n i u` for every `u ∈ boxLayer D n (i + 1)`. -/
theorem succ_le_boxInWeight {D n i : ℕ} {u : Fin D → Fin n} (hu : u ∈ boxLayer D n (i + 1)) :
    i + 1 ≤ boxInWeight D n i u := by
  rw [boxInWeight_eq_sum_fin hu, ← mem_boxLayer_iff.mp hu, boxRank_apply]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hus := (u s).isLt
  rw [colorWeight_apply]
  exact Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hus)

/-- Positivity `0 < boxInWeight D n i u` for every `u ∈ boxLayer D n (i + 1)`. -/
theorem boxInWeight_pos {D n i : ℕ} {u : Fin D → Fin n} (hu : u ∈ boxLayer D n (i + 1)) :
    0 < boxInWeight D n i u :=
  lt_of_lt_of_le (Nat.succ_pos i) (succ_le_boxInWeight hu)

/-- Nonzero-coordinate lower bound `(n - 1) * ∑_{j=1}^{n-1} b_j(u) ≤ boxInWeight D n i u` for
`u ∈ boxLayer D n (i + 1)`. -/
theorem mul_sum_coordCount_le_boxInWeight {D n i : ℕ} {u : Fin D → Fin n}
    (hu : u ∈ boxLayer D n (i + 1)) :
    (n - 1) * ∑ j ∈ Finset.Ico 1 n, coordCount u j ≤ boxInWeight D n i u := by
  rw [boxInWeight_eq_sum_coordCount hu, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  rw [Nat.mul_comm (n - 1), colorWeight_apply]
  refine Nat.mul_le_mul_left (coordCount u j) ?_
  have h1 : j = (j - 1) + 1 := by omega
  have h2 : n - j = (n - 1 - j) + 1 := by omega
  have h3 : (j - 1) + (n - 1 - j) + 1 = n - 1 := by omega
  nlinarith

/-- Near-middle in-degree lower bound `(D - 1) * (n - 1) < 2 * boxInWeight D n i u` whenever
`(n - 1) * (D - 1) < 2 * i` and `u ∈ boxLayer D n (i + 1)`. -/
theorem mul_lt_two_mul_boxInWeight {D n i : ℕ} {u : Fin D → Fin n}
    (hlow : (n - 1) * (D - 1) < 2 * i) (hu : u ∈ boxLayer D n (i + 1)) :
    (D - 1) * (n - 1) < 2 * boxInWeight D n i u := by
  have hle := succ_le_boxInWeight hu
  have hcomm : (D - 1) * (n - 1) = (n - 1) * (D - 1) := Nat.mul_comm _ _
  omega

/-- Integer marginal bound `coverEdgeWeight v u * D ≤ n * boxOutWeight D n i v` on the lower half
`2 * i ≤ (n - 1) * D` for `2 ≤ n`. -/
theorem coverEdgeWeight_mul_le_mul_boxOutWeight {D n i : ℕ} (hn : 2 ≤ n)
    (hi : 2 * i ≤ (n - 1) * D) {v u : Fin D → Fin n} (he : (v, u) ∈ boxCoverEdges D n i) :
    coverEdgeWeight v u * D ≤ n * boxOutWeight D n i v := by
  obtain ⟨hv, -, -⟩ := mem_boxCoverEdges_iff.mp he
  have hsq := four_mul_coverEdgeWeight_le_sq he
  have hout := sub_le_boxOutWeight hv
  have hn2 : n ≤ 2 * (n - 1) := by omega
  have hmid : (n - 1) * D ≤ 2 * ((n - 1) * D - i) := by omega
  have h4 : 4 * (coverEdgeWeight v u * D) ≤ 4 * (n * boxOutWeight D n i v) := by
    calc
      4 * (coverEdgeWeight v u * D) = (4 * coverEdgeWeight v u) * D := by ring
      _ ≤ n ^ 2 * D := Nat.mul_le_mul_right D hsq
      _ = n * (n * D) := by ring
      _ ≤ n * ((2 * (n - 1)) * D) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right D hn2)
      _ = n * (2 * ((n - 1) * D)) := by ring
      _ ≤ n * (2 * (2 * ((n - 1) * D - i))) :=
        Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 hmid)
      _ ≤ n * (2 * (2 * boxOutWeight D n i v)) :=
        Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hout))
      _ = 4 * (n * boxOutWeight D n i v) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by decide : 0 < 4)

/-! ### 2. Marginal-preserving matching distributions between consecutive layers -/

/-- A finite edge set `M` is a layer matching at rank `i` if `M ⊆ boxCoverEdges D n i` and `M` is a
bipartite matching under `(Prod.fst, Prod.snd)`. -/
def IsLayerMatching (D n i : ℕ)
    (M : Finset ((Fin D → Fin n) × (Fin D → Fin n))) : Prop :=
  M ⊆ boxCoverEdges D n i ∧ BipartiteMatching.IsMatching Prod.fst Prod.snd M

/-- Definitional unfolding of `Papers.arxiv_2112_02436.IsLayerMatching`. -/
theorem isLayerMatching_def (D n i : ℕ)
    (M : Finset ((Fin D → Fin n) × (Fin D → Fin n))) :
    IsLayerMatching D n i M =
      (M ⊆ boxCoverEdges D n i ∧ BipartiteMatching.IsMatching Prod.fst Prod.snd M) := rfl

@[simp, grind =]
theorem isLayerMatching_iff {D n i : ℕ}
    {M : Finset ((Fin D → Fin n) × (Fin D → Fin n))} :
    IsLayerMatching D n i M ↔
      M ⊆ boxCoverEdges D n i ∧ BipartiteMatching.IsMatching Prod.fst Prod.snd M := Iff.rfl

/-- Every `IsLayerMatching D n i M` has cardinality at most `#(boxLayer D n i)`. -/
theorem IsLayerMatching.card_le_left {D n i : ℕ}
    {M : Finset ((Fin D → Fin n) × (Fin D → Fin n))} (hM : IsLayerMatching D n i M) :
    #M ≤ #(boxLayer D n i) := by
  rw [← Finset.card_image_of_injOn hM.2.1]
  refine Finset.card_le_card fun v hv ↦ ?_
  obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hv
  exact (mem_boxCoverEdges_iff.mp (hM.1 heM)).1

/-- Every `IsLayerMatching D n i M` has cardinality at most `#(boxLayer D n (i + 1))`. -/
theorem IsLayerMatching.card_le_right {D n i : ℕ}
    {M : Finset ((Fin D → Fin n) × (Fin D → Fin n))} (hM : IsLayerMatching D n i M) :
    #M ≤ #(boxLayer D n (i + 1)) := by
  rw [← Finset.card_image_of_injOn hM.2.2]
  refine Finset.card_le_card fun u hu ↦ ?_
  obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hu
  exact (mem_boxCoverEdges_iff.mp (hM.1 heM)).2.1

/-- A sequence `M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))` is a layer matching family if
`M i` is a layer matching in `boxCoverEdges D n i` for every `i : ℕ`. -/
def IsLayerMatchingFamily (D n : ℕ)
    (M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))) : Prop :=
  ∀ i : ℕ, IsLayerMatching D n i (M i)

/-- Definitional unfolding of `Papers.arxiv_2112_02436.IsLayerMatchingFamily`. -/
theorem isLayerMatchingFamily_def (D n : ℕ)
    (M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))) :
    IsLayerMatchingFamily D n M = ∀ i : ℕ, IsLayerMatching D n i (M i) := rfl

@[simp, grind =]
theorem isLayerMatchingFamily_iff {D n : ℕ}
    {M : ℕ → Finset ((Fin D → Fin n) × (Fin D → Fin n))} :
    IsLayerMatchingFamily D n M ↔ ∀ i : ℕ, IsLayerMatching D n i (M i) := Iff.rfl

private noncomputable def layerBaseFracWeight (D n i : ℕ)
    (e : (Fin D → Fin n) × (Fin D → Fin n)) : ℝ :=
  (coverEdgeWeight e.1 e.2 : ℝ) / (boxOutWeight D n i e.1 : ℝ)

private lemma sum_boxCoverEdges_fst_weight (D n i : ℕ) (v : Fin D → Fin n) :
    (∑ e ∈ boxCoverEdges D n i, if e.1 = v then (coverEdgeWeight e.1 e.2 : ℝ) else 0) =
      if v ∈ boxLayer D n i then (boxOutWeight D n i v : ℝ) else 0 := by
  split_ifs with hv
  · rw [boxCoverEdges_def, Finset.sum_filter, Finset.sum_product, Finset.sum_eq_single v]
    · rw [boxOutWeight_apply, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only
      by_cases hvu : v < u <;> simp only [hvu, ↓reduceIte, Nat.cast_zero]
    · intro v' _ hne
      exact Finset.sum_eq_zero fun u _ ↦ by simp [hne]
    · exact fun hnot ↦ False.elim (hnot hv)
  · refine Finset.sum_eq_zero fun e he ↦ ?_
    have he1 : e.1 ≠ v := fun h ↦ hv (h ▸ (mem_boxCoverEdges_iff.mp he).1)
    simp [he1]

private lemma sum_boxCoverEdges_snd_weight (D n i : ℕ) (u : Fin D → Fin n) :
    (∑ e ∈ boxCoverEdges D n i, if e.2 = u then (coverEdgeWeight e.1 e.2 : ℝ) else 0) =
      if u ∈ boxLayer D n (i + 1) then (boxInWeight D n i u : ℝ) else 0 := by
  split_ifs with hu
  · rw [boxCoverEdges_def, Finset.sum_filter, Finset.sum_product, Finset.sum_comm,
      Finset.sum_eq_single u]
    · rw [boxInWeight_apply, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only
      by_cases hvu : v < u <;> simp only [hvu, ↓reduceIte, Nat.cast_zero]
    · intro u' _ hne
      exact Finset.sum_eq_zero fun v _ ↦ by simp [hne]
    · exact fun hnot ↦ False.elim (hnot hu)
  · refine Finset.sum_eq_zero fun e he ↦ ?_
    have he2 : e.2 ≠ u := fun h ↦ hu (h ▸ (mem_boxCoverEdges_iff.mp he).2.1)
    simp [he2]

private lemma sum_layerBaseFracWeight_fst_eq_one {D n i : ℕ} (hi : i < (n - 1) * D)
    {v : Fin D → Fin n} (hv : v ∈ boxLayer D n i) :
    (∑ e ∈ boxCoverEdges D n i, if e.1 = v then layerBaseFracWeight D n i e else 0) = 1 := by
  have hpos : (0 : ℝ) < (boxOutWeight D n i v : ℝ) := by
    exact_mod_cast boxOutWeight_pos hv hi
  have hcongr :
      (∑ e ∈ boxCoverEdges D n i, if e.1 = v then layerBaseFracWeight D n i e else 0) =
        (∑ e ∈ boxCoverEdges D n i, if e.1 = v then (coverEdgeWeight e.1 e.2 : ℝ) else 0) /
          (boxOutWeight D n i v : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with hev
    · simp [layerBaseFracWeight, hev]
    · simp
  rw [hcongr, sum_boxCoverEdges_fst_weight]
  simp only [hv, ↓reduceIte, div_self hpos.ne']

private lemma sum_layerBaseFracWeight_fst_le_one {D n i : ℕ} (hi : i < (n - 1) * D)
    (v : Fin D → Fin n) :
    (∑ e ∈ boxCoverEdges D n i, if e.1 = v then layerBaseFracWeight D n i e else 0) ≤ 1 := by
  by_cases hv : v ∈ boxLayer D n i
  · exact (sum_layerBaseFracWeight_fst_eq_one hi hv).le
  · have h0 : (∑ e ∈ boxCoverEdges D n i,
        if e.1 = v then layerBaseFracWeight D n i e else 0) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hne : e.1 ≠ v := fun h ↦ hv (h ▸ (mem_boxCoverEdges_iff.mp he).1)
      simp [hne]
    rw [h0]
    exact zero_le_one

private lemma sum_layerBaseFracWeight_all {D n i : ℕ} (hi : i < (n - 1) * D) :
    ∑ e ∈ boxCoverEdges D n i, layerBaseFracWeight D n i e = (#(boxLayer D n i) : ℝ) := by
  have hpart :
      ∑ v ∈ boxLayer D n i,
          (∑ e ∈ boxCoverEdges D n i, if e.1 = v then layerBaseFracWeight D n i e else 0) =
        ∑ e ∈ boxCoverEdges D n i, layerBaseFracWeight D n i e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he1 := (mem_boxCoverEdges_iff.mp he).1
    rw [Finset.sum_eq_single e.1]
    · simp
    · intro v _ hne; simp [hne.symm]
    · exact fun hnot ↦ False.elim (hnot he1)
  rw [← hpart, Finset.sum_congr rfl fun v hv ↦ sum_layerBaseFracWeight_fst_eq_one hi hv]
  simp

/-- **Low-rank full matching distribution**: for `2 ≤ n`, `1 ≤ D`, and
`2 * i + (n - 1) ≤ (n - 1) * D`, there exists a probability distribution on full matchings of size
`#(boxLayer D n i)` in `boxCoverEdges D n i` realizing exact edge marginals
`coverEdgeWeight v u / boxOutWeight D n i v`. -/
theorem exists_full_layerMatching_distribution_low {D n i : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D)
    (hi : 2 * i + (n - 1) ≤ (n - 1) * D) :
    ∃ μ : Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ,
      (∀ M, 0 ≤ μ M) ∧
      (∀ M, μ M ≠ 0 →
        M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings
          (boxCoverEdges D n i) #(boxLayer D n i)) ∧
      ∑ M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings
          (boxCoverEdges D n i) #(boxLayer D n i), μ M = 1 ∧
      ∀ e ∈ boxCoverEdges D n i,
        (∑ M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings
            (boxCoverEdges D n i) #(boxLayer D n i),
          if e ∈ M then μ M else 0) =
          (coverEdgeWeight e.1 e.2 : ℝ) / (boxOutWeight D n i e.1 : ℝ) := by
  have hi_lt : i < (n - 1) * D := by
    have hpos : 0 < (n - 1) * D := Nat.mul_pos (by omega) hD
    have hn1 : 1 ≤ n - 1 := by omega
    omega
  have hB : ∀ u : Fin D → Fin n,
      (∑ e ∈ boxCoverEdges D n i, if e.2 = u then layerBaseFracWeight D n i e else 0) ≤ 1 := by
    intro u
    by_cases hu : u ∈ boxLayer D n (i + 1)
    · have hin_pos : (0 : ℝ) < (boxInWeight D n i u : ℝ) := by
        exact_mod_cast boxInWeight_pos hu
      calc
        (∑ e ∈ boxCoverEdges D n i, if e.2 = u then layerBaseFracWeight D n i e else 0)
            ≤ ∑ e ∈ boxCoverEdges D n i,
                if e.2 = u then
                  (coverEdgeWeight e.1 e.2 : ℝ) / (boxInWeight D n i u : ℝ)
                else 0 := by
              refine Finset.sum_le_sum fun e he ↦ ?_
              split_ifs with heu
              · obtain ⟨hv, hu', hvu⟩ := mem_boxCoverEdges_iff.mp he
                obtain ⟨t, ht, -⟩ := (lt_and_mem_boxLayer_succ_iff hv hu').mp hvu
                have hdiff := intCast_boxOutWeight_eq he ht
                have hut_pos : 1 ≤ (e.2 t : ℕ) := by omega
                have hin_le_out : boxInWeight D n i u ≤ boxOutWeight D n i e.1 := by
                  rw [← heu]
                  have hZ : (boxInWeight D n i e.2 : ℤ) ≤ (boxOutWeight D n i e.1 : ℤ) := by
                    have hiZ : (2 : ℤ) * (i : ℤ) + ((n : ℤ) - 1) ≤ ((n : ℤ) - 1) * (D : ℤ) := by
                      have hnat : ((2 * i + (n - 1) : ℕ) : ℤ) ≤ (((n - 1) * D : ℕ) : ℤ) :=
                        Int.ofNat_le.mpr hi
                      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hnat
                      exact hnat
                    have hutZ : (1 : ℤ) ≤ ((e.2 t : ℕ) : ℤ) := by exact_mod_cast hut_pos
                    linarith
                  exact Int.ofNat_le.mp hZ
                exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hin_pos
                  (by exact_mod_cast hin_le_out)
              · exact le_rfl
        _ = (∑ e ∈ boxCoverEdges D n i,
              if e.2 = u then (coverEdgeWeight e.1 e.2 : ℝ) else 0) /
              (boxInWeight D n i u : ℝ) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              split_ifs <;> simp
        _ = 1 := by
              rw [sum_boxCoverEdges_snd_weight]
              simp only [hu, ↓reduceIte, div_self hin_pos.ne']
    · have h0 : (∑ e ∈ boxCoverEdges D n i,
          if e.2 = u then layerBaseFracWeight D n i e else 0) = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hne : e.2 ≠ u := fun h ↦ hu (h ▸ (mem_boxCoverEdges_iff.mp he).2.1)
        simp [hne]
      rw [h0]
      exact zero_le_one
  obtain ⟨μ, hμ0, hsupp, hμ1, hmarg, -⟩ :=
    BipartiteMatching.exists_bipartiteRel_matching_distribution_ite
      (G := boxCoverEdges D n i) (m := #(boxLayer D n i)) (f := layerBaseFracWeight D n i)
      (fun e _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (sum_layerBaseFracWeight_fst_le_one hi_lt) hB (sum_layerBaseFracWeight_all hi_lt)
  exact ⟨μ, hμ0, hsupp, hμ1, hmarg⟩

private lemma choose_le_card_boxLayer {D n k : ℕ} (hn : 2 ≤ n) :
    D.choose k ≤ #(boxLayer D n k) := by
  rw [← card_boxLayer_two_right D k]
  let emb : (Fin D → Fin 2) ↪ (Fin D → Fin n) :=
    ⟨fun x s ↦ ⟨(x s : ℕ), lt_of_lt_of_le (x s).isLt hn⟩, fun x₁ x₂ h ↦
      funext fun s ↦ Fin.ext (congrArg (fun y : Fin D → Fin n ↦ (y s : ℕ)) h)⟩
  rw [← Finset.card_map emb]
  refine Finset.card_le_card fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  rw [mem_boxLayer_iff] at hx ⊢
  exact hx

private lemma nearFull_rounding_bound {D V : ℕ} (hD : 4 ≤ D) (hV : D.choose 2 ≤ V) :
    (D - 3) * V ≤ D * (((D - 3) * V) / (D - 1)) := by
  have hdiv_mod := Nat.div_add_mod ((D - 3) * V) (D - 1)
  set m := ((D - 3) * V) / (D - 1)
  have h2ch : 2 * D.choose 2 = D * (D - 1) := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self D).two_dvd]
  have hquad : 2 * (D - 2) ≤ (D - 3) * D := by
    obtain ⟨t, rfl⟩ : ∃ t, D = t + 4 := ⟨D - 4, by omega⟩
    rw [show t + 4 - 2 = t + 2 by omega, show t + 4 - 3 = t + 1 by omega]
    nlinarith
  have hmul2 : 2 * ((D - 2) * (D - 1)) ≤ 2 * ((D - 3) * V) := by
    calc
      2 * ((D - 2) * (D - 1)) = (2 * (D - 2)) * (D - 1) := by ring
      _ ≤ ((D - 3) * D) * (D - 1) := Nat.mul_le_mul_right (D - 1) hquad
      _ = (D - 3) * (2 * D.choose 2) := by rw [Nat.mul_assoc, ← h2ch]
      _ ≤ 2 * ((D - 3) * V) := by
        rw [show (D - 3) * (2 * D.choose 2) = 2 * ((D - 3) * D.choose 2) by ring]
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (D - 3) hV)
  have hm_ge : D - 2 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < D - 1)).mpr
    (Nat.le_of_mul_le_mul_left hmul2 (by decide : 0 < 2))
  have hmod_lt : ((D - 3) * V) % (D - 1) < D - 1 := Nat.mod_lt _ (by omega : 0 < D - 1)
  have hDm : D * m = (D - 1) * m + m := by
    calc D * m = ((D - 1) + 1) * m := by congr 1; omega
      _ = (D - 1) * m + m := by ring
  omega

private lemma nearFull_inWeight_bound {D n i : ℕ} (hn : 2 ≤ n) (hD4 : 4 ≤ D)
    (hlow : (n - 1) * (D - 1) < 2 * i) (hhigh : 2 * i ≤ (n - 1) * D)
    {e : (Fin D → Fin n) × (Fin D → Fin n)} (he : e ∈ boxCoverEdges D n i) :
    (D - 3) * boxInWeight D n i e.2 ≤ (D - 1) * boxOutWeight D n i e.1 := by
  obtain ⟨hv, hu', hvu⟩ := mem_boxCoverEdges_iff.mp he
  obtain ⟨t, ht, -⟩ := (lt_and_mem_boxLayer_succ_iff hv hu').mp hvu
  have hdiff := intCast_boxOutWeight_eq he ht
  have hut_pos : 1 ≤ (e.2 t : ℕ) := by omega
  have hin_le_out_add : boxInWeight D n i e.2 ≤ boxOutWeight D n i e.1 + (n - 1) := by
    have hZ : (boxInWeight D n i e.2 : ℤ) ≤
        (boxOutWeight D n i e.1 : ℤ) + ((n : ℤ) - 1) := by
      have hiZ : (2 : ℤ) * (i : ℤ) ≤ ((n : ℤ) - 1) * (D : ℤ) := by
        have hnat : ((2 * i : ℕ) : ℤ) ≤ (((n - 1) * D : ℕ) : ℤ) := Int.ofNat_le.mpr hhigh
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hnat
        exact hnat
      have hutZ : (1 : ℤ) ≤ ((e.2 t : ℕ) : ℤ) := by exact_mod_cast hut_pos
      linarith
    have hZ' : ((boxInWeight D n i e.2 : ℕ) : ℤ) ≤
        ((boxOutWeight D n i e.1 + (n - 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
      exact hZ
    exact Int.ofNat_le.mp hZ'
  have hdeg2 := mul_lt_two_mul_boxInWeight hlow hu'
  have h1 : (D - 3) * boxInWeight D n i e.2 + (D - 1) * (n - 1) ≤
      (D - 1) * boxInWeight D n i e.2 := by
    have hsplit : D - 1 = (D - 3) + 2 := by omega
    calc
      (D - 3) * boxInWeight D n i e.2 + (D - 1) * (n - 1)
          ≤ (D - 3) * boxInWeight D n i e.2 + 2 * boxInWeight D n i e.2 :=
            Nat.add_le_add_left hdeg2.le _
      _ = (D - 1) * boxInWeight D n i e.2 := by rw [hsplit]; ring
  have h2 : (D - 1) * boxInWeight D n i e.2 ≤
      (D - 1) * boxOutWeight D n i e.1 + (D - 1) * (n - 1) := by
    simpa [Nat.mul_add] using Nat.mul_le_mul_left (D - 1) hin_le_out_add
  omega

/-- **Near-middle matching distribution**: for `2 ≤ n`, `1 ≤ D`, `(n - 1) * (D - 1) < 2 * i`, and
`2 * i ≤ (n - 1) * D`, there exists an integer `m` with
`(1 - 3 / (D : ℝ)) * (#(boxLayer D n i) : ℝ) ≤ (m : ℝ)` and a probability distribution on matchings
of size `m` in `boxCoverEdges D n i` whose edge marginals are at most
`coverEdgeWeight v u / boxOutWeight D n i v`. -/
theorem exists_nearFull_layerMatching_distribution_mid {D n i : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D)
    (hlow : (n - 1) * (D - 1) < 2 * i) (hhigh : 2 * i ≤ (n - 1) * D) :
    ∃ (m : ℕ) (μ : Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ),
      (1 - 3 / (D : ℝ)) * (#(boxLayer D n i) : ℝ) ≤ (m : ℝ) ∧
      (∀ M, 0 ≤ μ M) ∧
      (∀ M, μ M ≠ 0 →
        M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m) ∧
      ∑ M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m, μ M = 1 ∧
      ∀ e ∈ boxCoverEdges D n i,
        (∑ M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m,
          if e ∈ M then μ M else 0) ≤
          (coverEdgeWeight e.1 e.2 : ℝ) / (boxOutWeight D n i e.1 : ℝ) := by
  by_cases hD4 : 4 ≤ D
  · have hi_ge2 : 2 ≤ i := by
      have h3 : 3 ≤ (n - 1) * (D - 1) :=
        Nat.mul_le_mul (by omega : 1 ≤ n - 1) (by omega : 3 ≤ D - 1)
      omega
    have hi_lt : i < (n - 1) * D := by omega
    set V := #(boxLayer D n i)
    have hV_ch : D.choose 2 ≤ V :=
      (choose_le_card_boxLayer hn).trans (card_boxLayer_mono_le_half hi_ge2 (by omega))
    have hV_pos : 0 < V := lt_of_lt_of_le (Nat.choose_pos (by omega : 2 ≤ D)) hV_ch
    set m := ((D - 3) * V) / (D - 1)
    have hm_ge : (1 - 3 / (D : ℝ)) * (V : ℝ) ≤ (m : ℝ) := by
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hreal : (((D - 3 : ℕ) : ℝ) * (V : ℝ)) ≤ (D : ℝ) * (m : ℝ) := by
        exact_mod_cast nearFull_rounding_bound hD4 hV_ch
      rw [Nat.cast_sub (by omega : 3 ≤ D)] at hreal
      rw [show (1 - 3 / (D : ℝ)) * (V : ℝ) = (((D : ℝ) - 3) * (V : ℝ)) / (D : ℝ) by field_simp,
        div_le_iff₀ hD_pos, mul_comm (m : ℝ) (D : ℝ)]
      exact hreal
    let θ : ℝ := (m : ℝ) / (V : ℝ)
    let g : (Fin D → Fin n) × (Fin D → Fin n) → ℝ := fun e ↦ θ * layerBaseFracWeight D n i e
    have hθ_nonneg : 0 ≤ θ := by positivity
    have hθ_le_ratio : θ * ((D - 1 : ℕ) : ℝ) ≤ ((D - 3 : ℕ) : ℝ) := by
      dsimp only [θ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hV_pos), mul_comm]
      have hm_mul_le : (D - 1) * m ≤ (D - 3) * V :=
        (Nat.mul_comm _ _).trans_le (Nat.div_mul_le_self ((D - 3) * V) (D - 1))
      exact_mod_cast hm_mul_le
    have hθ_le_one : θ ≤ 1 := by
      have hm_le_V : m ≤ V := by
        have hle := Nat.mul_le_mul_right V (by omega : D - 3 ≤ D - 1)
        exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < D - 1)).mpr (by omega)
      exact (div_le_one (by exact_mod_cast hV_pos)).mpr (by exact_mod_cast hm_le_V)
    have hA : ∀ v : Fin D → Fin n,
        (∑ e ∈ boxCoverEdges D n i, if e.1 = v then g e else 0) ≤ 1 := fun v ↦ by
      have hpull : (∑ e ∈ boxCoverEdges D n i, if e.1 = v then g e else 0) =
          θ * ∑ e ∈ boxCoverEdges D n i, if e.1 = v then layerBaseFracWeight D n i e else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp [g]
      rw [hpull]
      nlinarith [sum_layerBaseFracWeight_fst_le_one hi_lt v]
    have hB : ∀ u : Fin D → Fin n,
        (∑ e ∈ boxCoverEdges D n i, if e.2 = u then g e else 0) ≤ 1 := fun u ↦ by
      by_cases hu : u ∈ boxLayer D n (i + 1)
      · have hin_pos : (0 : ℝ) < (boxInWeight D n i u : ℝ) := by
          exact_mod_cast boxInWeight_pos hu
        calc
          (∑ e ∈ boxCoverEdges D n i, if e.2 = u then g e else 0)
              ≤ ∑ e ∈ boxCoverEdges D n i,
                  if e.2 = u then
                    (coverEdgeWeight e.1 e.2 : ℝ) / (boxInWeight D n i u : ℝ)
                  else 0 := Finset.sum_le_sum fun e he ↦ by
                split_ifs with heu
                · rw [← heu] at hin_pos ⊢
                  have hout_pos : (0 : ℝ) < (boxOutWeight D n i e.1 : ℝ) := by
                    exact_mod_cast boxOutWeight_pos (mem_boxCoverEdges_iff.mp he).1 hi_lt
                  have hratio_real :
                      ((D - 3 : ℕ) : ℝ) * (boxInWeight D n i e.2 : ℝ) ≤
                        ((D - 1 : ℕ) : ℝ) * (boxOutWeight D n i e.1 : ℝ) := by
                    exact_mod_cast nearFull_inWeight_bound hn hD4 hlow hhigh he
                  have hθ_in_out : θ * (boxInWeight D n i e.2 : ℝ) ≤
                      (boxOutWeight D n i e.1 : ℝ) := by
                    have hD1_pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by
                      exact_mod_cast (by omega : 0 < D - 1)
                    nlinarith [mul_le_mul_of_nonneg_right hθ_le_ratio hin_pos.le]
                  dsimp only [g, layerBaseFracWeight]
                  rw [mul_div_assoc', div_le_div_iff₀ hout_pos hin_pos,
                    show θ * (coverEdgeWeight e.1 e.2 : ℝ) * (boxInWeight D n i e.2 : ℝ) =
                      (coverEdgeWeight e.1 e.2 : ℝ) * (θ * (boxInWeight D n i e.2 : ℝ)) by ring]
                  exact mul_le_mul_of_nonneg_left hθ_in_out (Nat.cast_nonneg _)
                · exact le_rfl
          _ = (∑ e ∈ boxCoverEdges D n i,
                if e.2 = u then (coverEdgeWeight e.1 e.2 : ℝ) else 0) /
                (boxInWeight D n i u : ℝ) := by
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
          _ = 1 := by
                rw [sum_boxCoverEdges_snd_weight]
                simp only [hu, ↓reduceIte, div_self hin_pos.ne']
      · rw [Finset.sum_eq_zero fun e he ↦ by
          have hne : e.2 ≠ u := fun h ↦ hu (h ▸ (mem_boxCoverEdges_iff.mp he).2.1)
          simp [hne]]
        exact zero_le_one
    have hsum : ∑ e ∈ boxCoverEdges D n i, g e = (m : ℝ) := by
      dsimp only [g, θ]
      rw [← Finset.mul_sum, sum_layerBaseFracWeight_all hi_lt,
        div_mul_cancel₀ _ (by exact_mod_cast hV_pos.ne')]
    obtain ⟨μ, hμ0, hsupp, hμ1, hmarg, -⟩ :=
      BipartiteMatching.exists_bipartiteRel_matching_distribution_ite
        (G := boxCoverEdges D n i) (m := m) (f := g)
        (fun _ _ ↦ mul_nonneg hθ_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        hA hB hsum
    refine ⟨m, μ, hm_ge, hμ0, hsupp, hμ1, fun e he ↦ ?_⟩
    rw [hmarg e he]
    exact mul_le_of_le_one_left (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hθ_le_one
  · obtain ⟨μ, hμ0, hsupp, hμ1, hmarg, -⟩ :=
      BipartiteMatching.exists_bipartiteRel_matching_distribution_ite
        (G := boxCoverEdges D n i) (m := 0) (f := fun _ ↦ 0)
        (fun _ _ ↦ le_rfl) (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp)
    refine ⟨0, μ, ?_, hμ0, hsupp, hμ1, fun e he ↦ ?_⟩
    · have hD_le3 : (D : ℝ) ≤ 3 := by exact_mod_cast (by omega : D ≤ 3)
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
      have h1m : 1 - 3 / (D : ℝ) ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hD_pos]; linarith
      rw [Nat.cast_zero]
      exact mul_nonpos_of_nonpos_of_nonneg h1m (Nat.cast_nonneg _)
    · rw [hmarg e he]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private def reflectEdgeEmb (D n : ℕ) :
    ((Fin D → Fin n) × (Fin D → Fin n)) ↪ ((Fin D → Fin n) × (Fin D → Fin n)) where
  toFun e := (boxReflect e.2, boxReflect e.1)
  inj' _ _ h := Prod.ext (boxReflect_injective (Prod.mk.inj h).2)
    (boxReflect_injective (Prod.mk.inj h).1)

@[simp]
private lemma reflectEdgeEmb_apply (D n : ℕ) (e : (Fin D → Fin n) × (Fin D → Fin n)) :
    reflectEdgeEmb D n e = (boxReflect e.2, boxReflect e.1) := rfl

private lemma reflectEdgeEmb_involutive (D n : ℕ) (e : (Fin D → Fin n) × (Fin D → Fin n)) :
    reflectEdgeEmb D n (reflectEdgeEmb D n e) = e := by ext <;> simp

private def reflectMatchingEmb (D n : ℕ) :
    Finset ((Fin D → Fin n) × (Fin D → Fin n)) ↪
      Finset ((Fin D → Fin n) × (Fin D → Fin n)) where
  toFun M := M.map (reflectEdgeEmb D n)
  inj' := Finset.map_injective (reflectEdgeEmb D n)

@[simp]
private lemma reflectMatchingEmb_apply (D n : ℕ)
    (M : Finset ((Fin D → Fin n) × (Fin D → Fin n))) :
    reflectMatchingEmb D n M = M.map (reflectEdgeEmb D n) := rfl

@[simp]
private lemma map_reflectEdgeEmb_involutive (D n : ℕ)
    (M : Finset ((Fin D → Fin n) × (Fin D → Fin n))) :
    (M.map (reflectEdgeEmb D n)).map (reflectEdgeEmb D n) = M := by
  ext e
  refine ⟨fun h ↦ ?_, fun he ↦ Finset.mem_map.mpr
    ⟨reflectEdgeEmb D n e, Finset.mem_map_of_mem _ he, reflectEdgeEmb_involutive D n e⟩⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  simpa only [reflectEdgeEmb_involutive] using hx

private lemma mem_map_reflectEdgeEmb_iff {D n : ℕ}
    {M : Finset ((Fin D → Fin n) × (Fin D → Fin n))}
    {e : (Fin D → Fin n) × (Fin D → Fin n)} :
    e ∈ M.map (reflectEdgeEmb D n) ↔ reflectEdgeEmb D n e ∈ M := by
  refine ⟨fun h ↦ ?_, fun hx ↦
    (reflectEdgeEmb_involutive D n e) ▸ Finset.mem_map_of_mem (reflectEdgeEmb D n) hx⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h
  simpa only [reflectEdgeEmb_involutive] using hx

private lemma map_reflectMatchingEmb_bipartiteRelFixedSizeMatchings {D n i : ℕ}
    (hi : i < (n - 1) * D) (m : ℕ) :
    (BipartiteMatching.bipartiteRelFixedSizeMatchings
        (boxCoverEdges D n ((n - 1) * D - 1 - i)) m).map (reflectMatchingEmb D n) =
      BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m := by
  set i' := (n - 1) * D - 1 - i
  have hi' : (n - 1) * D - 1 - i' = i := by omega
  have hinj_map : ∀ {N : Finset ((Fin D → Fin n) × (Fin D → Fin n))},
      BipartiteMatching.IsMatching Prod.fst Prod.snd N →
      BipartiteMatching.IsMatching Prod.fst Prod.snd (N.map (reflectEdgeEmb D n)) := by
    intro N hmatch
    refine ⟨fun e₁ he₁ e₂ he₂ h12 ↦ ?_, fun e₁ he₁ e₂ he₂ h12 ↦ ?_⟩
    · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
      exact congrArg (reflectEdgeEmb D n) (hmatch.2 hx₁ hx₂ (boxReflect_injective h12))
    · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
      exact congrArg (reflectEdgeEmb D n) (hmatch.1 hx₁ hx₂ (boxReflect_injective h12))
  ext M
  rw [Finset.mem_map, BipartiteMatching.mem_bipartiteRelFixedSizeMatchings_iff]
  constructor
  · rintro ⟨M', hM', rfl⟩
    obtain ⟨hsub, hmatch, hcard⟩ :=
      BipartiteMatching.mem_bipartiteRelFixedSizeMatchings_iff.mp hM'
    refine ⟨fun e he ↦ ?_, hinj_map hmatch, by simpa using hcard⟩
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    have hmem := boxReflect_swap_mem_boxCoverEdges (hsub he')
    rwa [hi', ← reflectEdgeEmb_apply] at hmem
  · rintro ⟨hsub, hmatch, hcard⟩
    refine ⟨M.map (reflectEdgeEmb D n),
      BipartiteMatching.mem_bipartiteRelFixedSizeMatchings_iff.mpr
        ⟨fun e' he' ↦ ?_, hinj_map hmatch, by simpa using hcard⟩, by simp⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
    exact boxReflect_swap_mem_boxCoverEdges (hsub he)

private lemma boxOutWeight_boxReflect_eq_boxInWeight {D n i : ℕ} {u : Fin D → Fin n}
    (hu : u ∈ boxLayer D n (i + 1)) :
    boxOutWeight D n ((n - 1) * D - 1 - i) (boxReflect u) = boxInWeight D n i u := by
  have hru : boxRank u = i + 1 := mem_boxLayer_iff.mp hu
  have hi_le : i + 1 ≤ (n - 1) * D := hru ▸ boxRank_le_mul u
  have hru' : boxReflect u ∈ boxLayer D n ((n - 1) * D - 1 - i) := by
    rw [mem_boxLayer_iff, boxRank_boxReflect, hru]
    omega
  rw [boxOutWeight_eq_sum_fin hru', boxInWeight_eq_sum_fin hu]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hut := (u t).isLt
  have hval : (boxReflect u t : ℕ) + 1 = n - (u t : ℕ) := by
    simp only [val_boxReflect_apply]
    omega
  rw [hval, colorWeight_sub_self hut.le]

private lemma reflect_marginal_sum {D n i : ℕ} (hi : i < (n - 1) * D) (m : ℕ)
    (μ' : Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ)
    (e : (Fin D → Fin n) × (Fin D → Fin n)) :
    (∑ M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m,
        if e ∈ M then μ' (M.map (reflectEdgeEmb D n)) else 0) =
      ∑ M' ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings
          (boxCoverEdges D n ((n - 1) * D - 1 - i)) m,
        if (boxReflect e.2, boxReflect e.1) ∈ M' then μ' M' else 0 := by
  rw [← map_reflectMatchingEmb_bipartiteRelFixedSizeMatchings hi m, Finset.sum_map]
  refine Finset.sum_congr rfl fun M' _ ↦ ?_
  have hiff : e ∈ reflectMatchingEmb D n M' ↔ (boxReflect e.2, boxReflect e.1) ∈ M' :=
    mem_map_reflectEdgeEmb_iff
  split_ifs with h1 h2 h2
  · simp
  · exact False.elim (h2 (hiff.mp h1))
  · exact False.elim (h1 (hiff.mpr h2))
  · rfl

/-- **High-rank reflected matching distribution**: for `2 ≤ n`, `1 ≤ D`, `(n - 1) * D < 2 * i`,
and `i < (n - 1) * D`, reflecting from `i' = (n - 1) * D - 1 - i` yields an integer `m` and a
probability distribution on matchings of size `m` in `boxCoverEdges D n i` such that
`(1 - 3 / (D : ℝ)) * (#(boxLayer D n (i + 1)) : ℝ) ≤ (m : ℝ)`, `m = #(boxLayer D n (i + 1))`
whenever `2 * ((n - 1) * D - 1 - i) + (n - 1) ≤ (n - 1) * D` (with exact edge marginals
`coverEdgeWeight v u / boxInWeight D n i u`), and every edge marginal is at most
`coverEdgeWeight v u / boxInWeight D n i u`. -/
theorem exists_layerMatching_distribution_high {D n i : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D)
    (hgt : (n - 1) * D < 2 * i) (hi : i < (n - 1) * D) :
    ∃ (m : ℕ) (μ : Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ),
      (1 - 3 / (D : ℝ)) * (#(boxLayer D n (i + 1)) : ℝ) ≤ (m : ℝ) ∧
      (2 * ((n - 1) * D - 1 - i) + (n - 1) ≤ (n - 1) * D → m = #(boxLayer D n (i + 1))) ∧
      (∀ M, 0 ≤ μ M) ∧
      (∀ M, μ M ≠ 0 →
        M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m) ∧
      ∑ M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m, μ M = 1 ∧
      (2 * ((n - 1) * D - 1 - i) + (n - 1) ≤ (n - 1) * D →
        ∀ e ∈ boxCoverEdges D n i,
          (∑ M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m,
            if e ∈ M then μ M else 0) =
            (coverEdgeWeight e.1 e.2 : ℝ) / (boxInWeight D n i e.2 : ℝ)) ∧
      ∀ e ∈ boxCoverEdges D n i,
        (∑ M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m,
          if e ∈ M then μ M else 0) ≤
          (coverEdgeWeight e.1 e.2 : ℝ) / (boxInWeight D n i e.2 : ℝ) := by
  set i' := (n - 1) * D - 1 - i
  have hi'2 : 2 * i' ≤ (n - 1) * D := by omega
  have hcard_symm : #(boxLayer D n i') = #(boxLayer D n (i + 1)) := by
    rw [show i' = (n - 1) * D - (i + 1) by omega,
      card_boxLayer_symm (by omega : i + 1 ≤ (n - 1) * D)]
  by_cases hfull : 2 * i' + (n - 1) ≤ (n - 1) * D
  · obtain ⟨μ', hμ'0, hsupp', hμ'1, hmarg'⟩ :=
      exists_full_layerMatching_distribution_low hn hD hfull
    let m := #(boxLayer D n (i + 1))
    let μ : Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ :=
      fun M ↦ μ' (M.map (reflectEdgeEmb D n))
    have hm_ge : (1 - 3 / (D : ℝ)) * (m : ℝ) ≤ (m : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self 1 (by positivity))
    have hmap_S := map_reflectMatchingEmb_bipartiteRelFixedSizeMatchings hi m
    have hS_eq : BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i')
        #(boxLayer D n i') =
        BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i') m := by
      rw [hcard_symm]
    have hsum1 : ∑ M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m,
        μ M = 1 := by
      rw [← hmap_S, Finset.sum_map, ← hS_eq]
      exact (Finset.sum_congr rfl fun M' _ ↦ by simp [μ]).trans hμ'1
    have hmarg_eq : ∀ e ∈ boxCoverEdges D n i,
        (∑ M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m,
          if e ∈ M then μ M else 0) =
          (coverEdgeWeight e.1 e.2 : ℝ) / (boxInWeight D n i e.2 : ℝ) := fun e he ↦ by
      have hu : e.2 ∈ boxLayer D n (i + 1) := (mem_boxCoverEdges_iff.mp he).2.1
      dsimp only [μ]
      rw [reflect_marginal_sum hi m μ' e, ← hS_eq,
        hmarg' _ (boxReflect_swap_mem_boxCoverEdges he),
        coverEdgeWeight_boxReflect he, boxOutWeight_boxReflect_eq_boxInWeight hu]
    refine ⟨m, μ, hm_ge, fun _ ↦ rfl, fun _ ↦ hμ'0 _, fun M hne ↦ ?_, hsum1,
      fun _ ↦ hmarg_eq, fun e he ↦ (hmarg_eq e he).le⟩
    have hM'_mem : M.map (reflectEdgeEmb D n) ∈
        BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i') m :=
      hS_eq ▸ hsupp' _ hne
    have hmap_M := Finset.mem_map_of_mem (reflectMatchingEmb D n) hM'_mem
    rw [hmap_S] at hmap_M
    simpa using hmap_M
  · have hlow' : (n - 1) * (D - 1) < 2 * i' := by
      have hmul : (n - 1) * D = (n - 1) * (D - 1) + (n - 1) := by
        calc (n - 1) * D = (n - 1) * ((D - 1) + 1) := by congr 1; omega
          _ = (n - 1) * (D - 1) + (n - 1) := by ring
      omega
    obtain ⟨m, μ', hm_ge', hμ'0, hsupp', hμ'1, hmarg'⟩ :=
      exists_nearFull_layerMatching_distribution_mid hn hD hlow' hi'2
    rw [hcard_symm] at hm_ge'
    let μ : Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ :=
      fun M ↦ μ' (M.map (reflectEdgeEmb D n))
    have hmap_S := map_reflectMatchingEmb_bipartiteRelFixedSizeMatchings hi m
    have hsum1 : ∑ M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m,
        μ M = 1 := by
      rw [← hmap_S, Finset.sum_map]
      exact (Finset.sum_congr rfl fun M' _ ↦ by simp [μ]).trans hμ'1
    refine ⟨m, μ, hm_ge', fun hc ↦ False.elim (hfull hc), fun _ ↦ hμ'0 _,
      fun M hne ↦ ?_, hsum1, fun hc ↦ False.elim (hfull hc), fun e he ↦ ?_⟩
    · have hmap_M := Finset.mem_map_of_mem (reflectMatchingEmb D n) (hsupp' _ hne)
      rw [hmap_S] at hmap_M
      simpa using hmap_M
    · have hu : e.2 ∈ boxLayer D n (i + 1) := (mem_boxCoverEdges_iff.mp he).2.1
      dsimp only [μ]
      rw [reflect_marginal_sum hi m μ' e]
      refine (hmarg' _ (boxReflect_swap_mem_boxCoverEdges he)).trans_eq ?_
      rw [coverEdgeWeight_boxReflect he, boxOutWeight_boxReflect_eq_boxInWeight hu]

/-- **Unified layer matching distribution**: for every `2 ≤ n`, `1 ≤ D`, and `i < (n - 1) * D`,
there exists a finite nonempty family `𝒮` of layer matchings in `boxCoverEdges D n i` and a
probability distribution `μ` on `𝒮` with uniform edge marginal at most `(n : ℝ) / (D : ℝ)` such
that every `M ∈ 𝒮` covers `boxLayer D n i` up to factor `1 - 3 / D` (and completely when
`2 * i + (n - 1) ≤ (n - 1) * D`) for `2 * i ≤ (n - 1) * D`, and covers `boxLayer D n (i + 1)` up to
factor `1 - 3 / D` (and completely when `2 * ((n - 1) * D - 1 - i) + (n - 1) ≤ (n - 1) * D`) for
`(n - 1) * D < 2 * i`. -/
theorem exists_layerMatching_distribution_all {D n i : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D)
    (hi : i < (n - 1) * D) :
    ∃ (𝒮 : Finset (Finset ((Fin D → Fin n) × (Fin D → Fin n))))
      (μ : Finset ((Fin D → Fin n) × (Fin D → Fin n)) → ℝ),
      (∀ M, 0 ≤ μ M) ∧
      ∑ M ∈ 𝒮, μ M = 1 ∧
      (∀ M ∈ 𝒮, IsLayerMatching D n i M) ∧
      (2 * i ≤ (n - 1) * D →
        ∀ M ∈ 𝒮,
          (1 - 3 / (D : ℝ)) * (#(boxLayer D n i) : ℝ) ≤ (#M : ℝ) ∧
          (2 * i + (n - 1) ≤ (n - 1) * D → #M = #(boxLayer D n i))) ∧
      ((n - 1) * D < 2 * i →
        ∀ M ∈ 𝒮,
          (1 - 3 / (D : ℝ)) * (#(boxLayer D n (i + 1)) : ℝ) ≤ (#M : ℝ) ∧
          (2 * ((n - 1) * D - 1 - i) + (n - 1) ≤ (n - 1) * D →
            #M = #(boxLayer D n (i + 1)))) ∧
      ∀ e ∈ boxCoverEdges D n i,
        (∑ M ∈ 𝒮, if e ∈ M then μ M else 0) ≤ (n : ℝ) / (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  by_cases h2i : 2 * i ≤ (n - 1) * D
  · by_cases hlow : 2 * i + (n - 1) ≤ (n - 1) * D
    · obtain ⟨μ, hμ0, -, hμ1, hmarg⟩ := exists_full_layerMatching_distribution_low hn hD hlow
      let 𝒮 := BipartiteMatching.bipartiteRelFixedSizeMatchings
        (boxCoverEdges D n i) #(boxLayer D n i)
      refine ⟨𝒮, μ, hμ0, hμ1, fun M hM ↦ ?_, fun _ M hM ↦ ?_,
        fun hgt ↦ False.elim (by omega), fun e he ↦ ?_⟩
      · obtain ⟨hsub, hmat, -⟩ := BipartiteMatching.mem_bipartiteRelFixedSizeMatchings_iff.mp hM
        exact ⟨hsub, hmat⟩
      · obtain ⟨-, -, hcard⟩ := BipartiteMatching.mem_bipartiteRelFixedSizeMatchings_iff.mp hM
        exact ⟨hcard ▸ mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self 1 (by positivity)),
          fun _ ↦ hcard⟩
      · rw [hmarg e he]
        have hout_pos : (0 : ℝ) < (boxOutWeight D n i e.1 : ℝ) := by
          exact_mod_cast boxOutWeight_pos (mem_boxCoverEdges_iff.mp he).1 hi
        rw [div_le_div_iff₀ hout_pos hD_pos]
        exact_mod_cast coverEdgeWeight_mul_le_mul_boxOutWeight hn h2i he
    · have hmid : (n - 1) * (D - 1) < 2 * i := by
        have hmul : (n - 1) * D = (n - 1) * (D - 1) + (n - 1) := by
          calc (n - 1) * D = (n - 1) * ((D - 1) + 1) := by congr 1; omega
            _ = (n - 1) * (D - 1) + (n - 1) := by ring
        omega
      obtain ⟨m, μ, hm_ge, hμ0, -, hμ1, hmarg⟩ :=
        exists_nearFull_layerMatching_distribution_mid hn hD hmid h2i
      let 𝒮 := BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m
      refine ⟨𝒮, μ, hμ0, hμ1, fun M hM ↦ ?_, fun _ M hM ↦ ?_,
        fun hgt ↦ False.elim (by omega), fun e he ↦ ?_⟩
      · obtain ⟨hsub, hmat, -⟩ := BipartiteMatching.mem_bipartiteRelFixedSizeMatchings_iff.mp hM
        exact ⟨hsub, hmat⟩
      · obtain ⟨-, -, hcard⟩ := BipartiteMatching.mem_bipartiteRelFixedSizeMatchings_iff.mp hM
        exact ⟨hcard ▸ hm_ge, fun hc ↦ False.elim (hlow hc)⟩
      · refine (hmarg e he).trans ?_
        have hout_pos : (0 : ℝ) < (boxOutWeight D n i e.1 : ℝ) := by
          exact_mod_cast boxOutWeight_pos (mem_boxCoverEdges_iff.mp he).1 hi
        rw [div_le_div_iff₀ hout_pos hD_pos]
        exact_mod_cast coverEdgeWeight_mul_le_mul_boxOutWeight hn h2i he
  · have hgt : (n - 1) * D < 2 * i := by omega
    obtain ⟨m, μ, hm_ge, hm_eq, hμ0, -, hμ1, -, hmarg⟩ :=
      exists_layerMatching_distribution_high hn hD hgt hi
    let 𝒮 := BipartiteMatching.bipartiteRelFixedSizeMatchings (boxCoverEdges D n i) m
    refine ⟨𝒮, μ, hμ0, hμ1, fun M hM ↦ ?_, fun hle ↦ False.elim (h2i hle),
      fun _ M hM ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨hsub, hmat, -⟩ := BipartiteMatching.mem_bipartiteRelFixedSizeMatchings_iff.mp hM
      exact ⟨hsub, hmat⟩
    · obtain ⟨-, -, hcard⟩ := BipartiteMatching.mem_bipartiteRelFixedSizeMatchings_iff.mp hM
      exact ⟨hcard ▸ hm_ge, fun hc ↦ hcard.trans (hm_eq hc)⟩
    · refine (hmarg e he).trans ?_
      have he' := boxReflect_swap_mem_boxCoverEdges he
      have hu : e.2 ∈ boxLayer D n (i + 1) := (mem_boxCoverEdges_iff.mp he).2.1
      have hin_pos : (0 : ℝ) < (boxInWeight D n i e.2 : ℝ) := by
        exact_mod_cast boxInWeight_pos hu
      rw [← coverEdgeWeight_boxReflect he, ← boxOutWeight_boxReflect_eq_boxInWeight hu,
        div_le_div_iff₀ (by rwa [boxOutWeight_boxReflect_eq_boxInWeight hu]) hD_pos]
      exact_mod_cast coverEdgeWeight_mul_le_mul_boxOutWeight hn (by omega) he'

/-! ### 3. Non-vacuity and separation witnesses -/

private lemma fin_two_two_coverEdges :
    ((![0, 0] : Fin 2 → Fin 2), (![1, 0] : Fin 2 → Fin 2)) ∈ boxCoverEdges 2 2 0 ∧
      ((![0, 0] : Fin 2 → Fin 2), (![0, 1] : Fin 2 → Fin 2)) ∈ boxCoverEdges 2 2 0 ∧
      ((![1, 0] : Fin 2 → Fin 2), (![1, 1] : Fin 2 → Fin 2)) ∈ boxCoverEdges 2 2 1 := by
  have hlay : (![0, 0] : Fin 2 → Fin 2) ∈ boxLayer 2 2 0 ∧
      (![1, 0] : Fin 2 → Fin 2) ∈ boxLayer 2 2 1 ∧
      (![0, 1] : Fin 2 → Fin 2) ∈ boxLayer 2 2 1 ∧
      (![1, 1] : Fin 2 → Fin 2) ∈ boxLayer 2 2 2 := by
    simp only [mem_boxLayer_iff, boxRank_apply, Fin.sum_univ_two]
    exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨mem_boxCoverEdges_iff.mpr ⟨hlay.1, hlay.2.1,
      lt_of_le_of_ne (fun s ↦ by fin_cases s <;> decide) fun h ↦ by
        have h0 := congrArg (fun x : Fin 2 → Fin 2 ↦ (x 0 : ℕ)) h; simp at h0⟩,
    mem_boxCoverEdges_iff.mpr ⟨hlay.1, hlay.2.2.1,
      lt_of_le_of_ne (fun s ↦ by fin_cases s <;> decide) fun h ↦ by
        have h1 := congrArg (fun x : Fin 2 → Fin 2 ↦ (x 1 : ℕ)) h; simp at h1⟩,
    mem_boxCoverEdges_iff.mpr ⟨hlay.2.1, hlay.2.2.2,
      lt_of_le_of_ne (fun s ↦ by fin_cases s <;> decide) fun h ↦ by
        have h1 := congrArg (fun x : Fin 2 → Fin 2 ↦ (x 1 : ℕ)) h; simp at h1⟩⟩

/-- Positive and negative witnesses separating `IsLayerMatching` on the `[Nontrivial]` carrier
`Fin 2 → Fin 2` at layer `0`: `{(![0, 0], ![1, 0])}` is a nonempty valid `IsLayerMatching 2 2 0`,
`{(![0, 0], ![1, 1])}` has the same cardinality `1` yet fails `IsLayerMatching 2 2 0`, and the
two-edge cover set `{(![0, 0], ![1, 0]), (![0, 0], ![0, 1])} ⊆ boxCoverEdges 2 2 0` fails
`IsLayerMatching 2 2 0` by violating left-endpoint injectivity. -/
theorem exists_nontrivial_isLayerMatching_separation :
    Nontrivial (Fin 2 → Fin 2) ∧
      ∃ Mpos Mneg₁ Mneg₂ : Finset ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)),
        Mpos.Nonempty ∧
        IsLayerMatching 2 2 0 Mpos ∧
        #Mneg₁ = #Mpos ∧
        ¬ IsLayerMatching 2 2 0 Mneg₁ ∧
        Mneg₂.Nonempty ∧
        Mneg₂ ⊆ boxCoverEdges 2 2 0 ∧
        ¬ IsLayerMatching 2 2 0 Mneg₂ := by
  have hnt : Nontrivial (Fin 2 → Fin 2) :=
    ⟨⟨![0, 0], ![1, 0], fun h ↦ by
      have h0 := congrArg (fun x : Fin 2 → Fin 2 ↦ (x 0 : ℕ)) h; simp at h0⟩⟩
  obtain ⟨he₁, he₂, -⟩ := fin_two_two_coverEdges
  let v₀ : Fin 2 → Fin 2 := ![0, 0]
  let u₁ : Fin 2 → Fin 2 := ![1, 0]
  let u₂ : Fin 2 → Fin 2 := ![0, 1]
  let w₂ : Fin 2 → Fin 2 := ![1, 1]
  let Mpos : Finset ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) := {(v₀, u₁)}
  let Mneg₁ : Finset ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) := {(v₀, w₂)}
  let Mneg₂ : Finset ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) := {(v₀, u₁), (v₀, u₂)}
  refine ⟨hnt, Mpos, Mneg₁, Mneg₂, Finset.singleton_nonempty _, ?_, by simp [Mpos, Mneg₁], ?_,
    ⟨(v₀, u₁), by simp [Mneg₂]⟩, ?_, ?_⟩
  · exact ⟨Finset.singleton_subset_iff.mpr he₁, BipartiteMatching.isMatching_singleton _ _ _⟩
  · intro hM
    have hw := (mem_boxCoverEdges_iff.mp (hM.1 (Finset.mem_singleton_self (v₀, w₂)))).2.1
    rw [mem_boxLayer_iff, boxRank_apply, Fin.sum_univ_two] at hw
    simp [w₂] at hw
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact he₁
    · exact Finset.mem_singleton.mp he' ▸ he₂
  · intro hM
    have heq := hM.2.1 (by simp [Mneg₂] : (v₀, u₁) ∈ (Mneg₂ : Set _))
      (by simp [Mneg₂] : (v₀, u₂) ∈ (Mneg₂ : Set _)) rfl
    have h0 := congrArg (fun e : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) ↦ (e.2 0 : ℕ)) heq
    simp [u₁, u₂] at h0

/-- Positive and negative witnesses separating `IsLayerMatchingFamily` on `Fin 2 → Fin 2`, with a
nonempty matching at layer `0` and layer `1`. -/
theorem exists_nontrivial_isLayerMatchingFamily_separation :
    ∃ Fpos Fneg : ℕ → Finset ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)),
      (Fpos 0).Nonempty ∧
      (Fpos 1).Nonempty ∧
      IsLayerMatchingFamily 2 2 Fpos ∧
      ¬ IsLayerMatchingFamily 2 2 Fneg := by
  obtain ⟨he₀, -, he₁⟩ := fin_two_two_coverEdges
  let v₀ : Fin 2 → Fin 2 := ![0, 0]
  let u₁ : Fin 2 → Fin 2 := ![1, 0]
  let w₂ : Fin 2 → Fin 2 := ![1, 1]
  let Fpos : ℕ → Finset ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :=
    fun i ↦ if i = 0 then {(v₀, u₁)} else if i = 1 then {(u₁, w₂)} else ∅
  let Fneg : ℕ → Finset ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) := fun _ ↦ {(v₀, w₂)}
  refine ⟨Fpos, Fneg, by simp [Fpos], by simp [Fpos], fun i ↦ ?_, fun hF ↦ ?_⟩
  · dsimp only [Fpos]
    split_ifs with h0 h1
    · subst h0
      exact ⟨Finset.singleton_subset_iff.mpr he₀, BipartiteMatching.isMatching_singleton _ _ _⟩
    · subst h1
      exact ⟨Finset.singleton_subset_iff.mpr he₁, BipartiteMatching.isMatching_singleton _ _ _⟩
    · exact ⟨Finset.empty_subset _, BipartiteMatching.isMatching_empty _ _⟩
  · have hw := (mem_boxCoverEdges_iff.mp ((hF 0).1 (Finset.mem_singleton_self (v₀, w₂)))).2.1
    rw [mem_boxLayer_iff, boxRank_apply, Fin.sum_univ_two] at hw
    simp [w₂] at hw

/-- Active instantiation of `exists_layerMatching_distribution_all` on `Fin 2 → Fin 2` at layer `0`
(`D = 2, n = 2, i = 0`), yielding a probability distribution supported on nonempty full layer
matchings with edge marginals bounded by `1`. -/
theorem exists_layerMatching_distribution_fin_two_two :
    ∃ (𝒮 : Finset (Finset ((Fin 2 → Fin 2) × (Fin 2 → Fin 2))))
      (μ : Finset ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) → ℝ),
      𝒮.Nonempty ∧
      (∀ M, 0 ≤ μ M) ∧
      ∑ M ∈ 𝒮, μ M = 1 ∧
      (∀ M ∈ 𝒮, IsLayerMatching 2 2 0 M ∧ #M = #(boxLayer 2 2 0) ∧ M.Nonempty) ∧
      ∀ e ∈ boxCoverEdges 2 2 0, (∑ M ∈ 𝒮, if e ∈ M then μ M else 0) ≤ 1 := by
  obtain ⟨𝒮, μ, hμ0, hμ1, hM_lay, hlow, -, hmarg⟩ :=
    exists_layerMatching_distribution_all (D := 2) (n := 2) (i := 0)
      (by decide : 2 ≤ 2) (by decide : 1 ≤ 2) (by decide : 0 < (2 - 1) * 2)
  have h𝒮_ne : 𝒮.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hμ1
    norm_num at hμ1
  have hlay_pos : 0 < #(boxLayer 2 2 0) :=
    Finset.card_pos.mpr ⟨![0, 0], by rw [mem_boxLayer_iff, boxRank_apply, Fin.sum_univ_two]; rfl⟩
  refine ⟨𝒮, μ, h𝒮_ne, hμ0, hμ1, fun M hM ↦ ?_, fun e he ↦ by simpa using hmarg e he⟩
  have hcard : #M = #(boxLayer 2 2 0) := (hlow (by decide) M hM).2 (by decide)
  exact ⟨hM_lay M hM, hcard, Finset.card_pos.mp (hcard ▸ hlay_pos)⟩

/-- Direct concrete witness instantiating Lemma 2.1
(`BipartiteMatching.exists_bipartiteRel_matching_distribution_ite`) on the $2$-edge star
`G = {(0, 0), (0, 1)} ⊆ Fin 2 × Fin 2` with uniform fractional matching `f = 1/2` of size `m = 1`,
yielding a probability distribution on size-`1` matchings with exact marginal `1/2` on each edge. -/
theorem exists_bipartiteRel_matching_distribution_witness :
    let G : Finset (Fin 2 × Fin 2) := {((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))}
    ∃ μ : Finset (Fin 2 × Fin 2) → ℝ,
      (∀ M, 0 ≤ μ M) ∧
      (∀ M, μ M ≠ 0 → M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings G 1) ∧
      ∑ M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings G 1, μ M = 1 ∧
      ∀ e ∈ G,
        (∑ M ∈ BipartiteMatching.bipartiteRelFixedSizeMatchings G 1,
          if e ∈ M then μ M else 0) = (1 / 2 : ℝ) := by
  intro G
  have hne : ((0 : Fin 2), (0 : Fin 2)) ≠ ((0 : Fin 2), (1 : Fin 2)) := by decide
  have hA : ∀ v : Fin 2, (∑ e ∈ G, if e.1 = v then (1 / 2 : ℝ) else 0) ≤ 1 := by
    intro v
    dsimp only [G]
    rw [Finset.sum_pair hne]
    fin_cases v <;> simp; norm_num
  have hB : ∀ u : Fin 2, (∑ e ∈ G, if e.2 = u then (1 / 2 : ℝ) else 0) ≤ 1 := by
    intro u
    dsimp only [G]
    rw [Finset.sum_pair hne]
    fin_cases u <;> simp <;> norm_num
  have hsum : ∑ e ∈ G, (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) := by
    dsimp only [G]
    rw [Finset.sum_pair hne]
    norm_num
  obtain ⟨μ, hμ0, hsupp, hμ1, hmarg, -⟩ :=
    BipartiteMatching.exists_bipartiteRel_matching_distribution_ite
      (G := G) (m := 1) (f := fun _ ↦ (1 / 2 : ℝ))
      (fun _ _ ↦ by norm_num) hA hB hsum
  exact ⟨μ, hμ0, hsupp, hμ1, hmarg⟩

end Papers.arxiv_2112_02436
