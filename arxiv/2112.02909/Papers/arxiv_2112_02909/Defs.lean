module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Freschi, Andrew Treglown, "Dirac-type results for tilings and coverings in ordered graphs",
arXiv:2112.02909, https://arxiv.org/abs/2112.02909 (Forum of Mathematics, Sigma, 2022,
https://doi.org/10.1017/fms.2022.92). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.OrderedGraph.Bottlegraph
public import Papers.arxiv_2112_02909.Bottlegraphs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Degree Thresholds and Interval-Class Invariants for Ordered Tilings and Coverings

Dirac-type minimum-degree thresholds, asymptotic constants, and interval-coloring class-size
invariants studied by Freschi and Treglown for ordered graph tilings and coverings:

1. **Ordered perfect-tiling threshold** (`orderedTilingThreshold`, `δ_<(H, n)`,
   Problem 1.1).
2. **Ordered and unordered vertex-cover thresholds** (`orderedCoverThreshold`,
   `HasGraphCover`, `unorderedCoverThreshold`, `δ_{cov}(H, n)`,
   Section 1.2 and Proposition 1.8).
3. **Proportional ordered tiling threshold** (`orderedPropTilingThreshold`,
   `f(x, H) := 1 - 1 / χ_cr^*(x, H)`, Theorem 1.12).
4. **Almost-perfect ordered tiling threshold constant**
   (`almostPerfectOrderedTilingConst`, `c_<(H)`, Section 11 & Footnote 1), including
   exact attainment at `c_<(H)` via universal-vertex padding.
5. **Interval-coloring class-size invariants** (`minClassSizeAt`,
   `maxMinClassSize` (`T`), `maxMaxClassSize` (`J`), Proposition 13.2) and
   concrete witnesses on `pathGraph 2` and `orderedCompleteMultipartite ![1, 2, 1]`.

## Main declarations

- `orderedTilingThreshold`, `orderedTilingThreshold_def`,
  `orderedTilingThreshold_le_iff`, `orderedTilingThreshold_mem`,
  `orderedTilingThreshold_le_of_forall`, `lt_orderedTilingThreshold_iff`,
  `lt_orderedTilingThreshold_of_exists`,
  `lt_orderedTilingThreshold_of_not_hasPerfectOrderedTiling`,
  `hasPerfectOrderedTiling_of_orderedTilingThreshold_le`,
  `orderedTilingThreshold_le_self`,
  `orderedTilingThreshold_reverseOrderedGraph`.
- `orderedCoverThreshold`, `orderedCoverThreshold_def`,
  `orderedCoverThreshold_le_iff`, `orderedCoverThreshold_mem`,
  `orderedCoverThreshold_le_of_forall`, `lt_orderedCoverThreshold_iff`,
  `lt_orderedCoverThreshold_of_exists`,
  `lt_orderedCoverThreshold_of_not_hasOrderedCover`,
  `hasOrderedCover_of_orderedCoverThreshold_le`,
  `orderedCoverThreshold_le_self`,
  `orderedCoverThreshold_le_orderedTilingThreshold`,
  `orderedCoverThreshold_reverseOrderedGraph`.
- `HasGraphCover`, `hasGraphCover_def`, `hasGraphCover_iff`,
  `hasGraphCover_of_hasOrderedCover`, `hasGraphCover_of_hasPerfectGraphTiling`,
  `HasGraphCover.mono_graph`, `hasGraphCover_iso_iff`,
  `unorderedCoverThreshold`, `unorderedCoverThreshold_def`,
  `unorderedCoverThreshold_le_iff`, `unorderedCoverThreshold_mem`,
  `unorderedCoverThreshold_le_of_forall`,
  `lt_unorderedCoverThreshold_iff`, `lt_unorderedCoverThreshold_of_exists`,
  `lt_unorderedCoverThreshold_of_not_hasGraphCover`,
  `hasGraphCover_of_unorderedCoverThreshold_le`,
  `unorderedCoverThreshold_le_self`,
  `unorderedCoverThreshold_le_orderedCoverThreshold`,
  `unorderedCoverThreshold_le_orderedTilingThreshold`.
- `orderedPropTilingThreshold`, `orderedPropTilingThreshold_def`,
  `orderedPropTilingThreshold_one`, `orderedPropTilingThreshold_mono`,
  `orderedPropTilingThreshold_nonneg`,
  `orderedPropTilingThreshold_le_card_bound`,
  `orderedPropTilingThreshold_reverseOrderedGraph`.
- `almostPerfectOrderedTilingConst`, `almostPerfectOrderedTilingConst_def`,
  `almostPerfectOrderedTilingConst_nonneg`,
  `almostPerfectOrderedTilingConst_le_one`,
  `almostPerfectOrderedTilingConst_mem`,
  `almostPerfectOrderedTilingConst_le_of_forall`,
  `almostPerfectOrderedTilingConst_le_of_forall_add_pos`,
  `exists_propOrderedTiling_of_almostPerfectOrderedTilingConst_le`,
  `exists_propOrderedTiling_of_almostPerfectOrderedTilingConst_lt`,
  `lt_almostPerfectOrderedTilingConst_of_counterexamples`,
  `le_almostPerfectOrderedTilingConst_of_counterexamples`,
  `almostPerfectOrderedTilingConst_reverseOrderedGraph`.
- `minClassSizeAt`, `minClassSizeAt_def`, `maxMinClassSize`,
  `maxMinClassSize_def`, `maxMaxClassSize`,
  `maxMaxClassSize_def`,
  `exists_isIntervalColoring_card_at_eq_minClassSizeAt`,
  `minClassSizeAt_le_card_filter`, `one_le_minClassSizeAt`,
  `minClassSizeAt_le_maxMinClassSize`, `exists_i_minClassSizeAt_eq`,
  `one_le_maxMinClassSize`, `card_filter_le_maxMaxClassSize`,
  `exists_isIntervalColoring_card_eq_maxMaxClassSize`,
  `maxMinClassSize_le_maxMaxClassSize`, `maxMaxClassSize_le_card`,
  `card_le_pred_mul_maxMaxClassSize_add_maxMinClassSize`,
  `minClassSizeAt_orderedCompleteMultipartite`,
  `maxMinClassSize_orderedCompleteMultipartite`,
  `maxMaxClassSize_orderedCompleteMultipartite`,
  `orderedTilingThreshold_pathGraph_two_two`,
  `orderedCoverThreshold_pathGraph_two_two`,
  `unorderedCoverThreshold_pathGraph_two_two`,
  `orderedPropTilingThreshold_pathGraph_two_one`,
  `maxMaxClassSize_pathGraph_two`, `maxMinClassSize_pathGraph_two`,
  `maxMinClassSize_orderedCompleteMultipartite_121`,
  `maxMaxClassSize_orderedCompleteMultipartite_121`.

## Source correspondence

Source file: `main.tex`:
- Problem 1.1 (`\label{mainprob}`, lines 130–133): `orderedTilingThreshold`.
- Section 1.2 & Proposition 1.8 (`\label{prop1}`, lines 280–288): `HasGraphCover`,
  `orderedCoverThreshold`, `unorderedCoverThreshold`.
- Theorem 1.12 (`\label{OrderedKomlos}`, lines 433–438): `orderedPropTilingThreshold`.
- Section 11 (`\label{lowersec}`, lines 1850–1856) & Footnote 1 (lines 212–214):
  `almostPerfectOrderedTilingConst` and `almostPerfectOrderedTilingConst_mem`.
- Proposition 13.2 (`\label{linearresult}`, lines 2099–2104): `minClassSizeAt`,
  `maxMinClassSize` (`T`), `maxMaxClassSize` (`J`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2112_02909

/-! ### 1. Shared helpers for finite minimum-degree thresholds and order reversal -/

section ThresholdHelpers

private lemma minDegree_lt_self {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : G.minDegree < n :=
  (G.minDegree_le_degree ⟨0, hn⟩).trans_lt
    ((G.degree_lt_card_verts ⟨0, hn⟩).trans_eq (Fintype.card_fin n))

private lemma natThreshold_self_mem {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (h0 : n = 0 → ∀ G : SimpleGraph (Fin n), P G) :
    n ∈ {k : ℕ | ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], k ≤ G.minDegree → P G} := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · exact fun G _ _ ↦ h0 hn0 G
  · exact fun G _ hk ↦ absurd (hk.trans_lt (minDegree_lt_self hn G)) (lt_irrefl n)

private lemma natThreshold_mem {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (h0 : n = 0 → ∀ G : SimpleGraph (Fin n), P G) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      sInf {k : ℕ | ∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj],
        k ≤ G'.minDegree → P G'} ≤ G.minDegree → P G :=
  Nat.sInf_mem (s := {k : ℕ | ∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj],
    k ≤ G'.minDegree → P G'}) ⟨n, natThreshold_self_mem h0⟩

private lemma natThreshold_le_iff {n k : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (h0 : n = 0 → ∀ G : SimpleGraph (Fin n), P G) :
    sInf {m : ℕ | ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], m ≤ G.minDegree → P G} ≤ k ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], k ≤ G.minDegree → P G :=
  ⟨fun hle G _ hk ↦ natThreshold_mem h0 G (hle.trans hk), fun hk ↦ Nat.sInf_le hk⟩

private lemma lt_natThreshold_iff {n k : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (h0 : n = 0 → ∀ G : SimpleGraph (Fin n), P G) :
    k < sInf {m : ℕ | ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      m ≤ G.minDegree → P G} ↔
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), k ≤ G.minDegree ∧ ¬ P G := by
  rw [← not_le, natThreshold_le_iff h0]; push Not; rfl

private lemma natThreshold_mono {n : ℕ} {P Q : SimpleGraph (Fin n) → Prop}
    (hP0 : n = 0 → ∀ G : SimpleGraph (Fin n), P G) (hQ0 : n = 0 → ∀ G : SimpleGraph (Fin n), Q G)
    (hPQ : ∀ G : SimpleGraph (Fin n), P G → Q G) :
    sInf {k : ℕ | ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], k ≤ G.minDegree → Q G} ≤
      sInf {k : ℕ | ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], k ≤ G.minDegree → P G} :=
  (natThreshold_le_iff hQ0).mpr fun G _ hk ↦ hPQ G (natThreshold_mem hP0 G hk)

private lemma minDegree_reverseOrderedGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel (reverseOrderedGraph G).Adj] :
    (reverseOrderedGraph G).minDegree = G.minDegree := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [SimpleGraph.minDegree]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hdeg : ∀ v : Fin n, (reverseOrderedGraph G).degree v = G.degree v.rev := fun v ↦ by
      have hnf : (reverseOrderedGraph G).neighborFinset v =
          (G.neighborFinset v.rev).map Fin.revPerm.toEmbedding := by
        ext w
        simp only [mem_neighborFinset, reverseOrderedGraph_adj, mem_map, Equiv.coe_toEmbedding,
          Fin.revPerm_apply]
        exact ⟨fun h ↦ ⟨w.rev, h, by simp⟩, fun ⟨a, ha, haw⟩ ↦ by simpa [← haw] using ha⟩
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnf, card_map]
    apply le_antisymm
    · obtain ⟨v, hv⟩ := exists_minimal_degree_vertex G
      calc (reverseOrderedGraph G).minDegree
          ≤ (reverseOrderedGraph G).degree v.rev := minDegree_le_degree _ v.rev
        _ = G.degree v := by rw [hdeg, Fin.rev_rev]
        _ = G.minDegree := hv.symm
    · obtain ⟨v, hv⟩ := exists_minimal_degree_vertex (reverseOrderedGraph G)
      calc G.minDegree ≤ G.degree v.rev := minDegree_le_degree _ v.rev
        _ = (reverseOrderedGraph G).degree v := (hdeg v).symm
        _ = (reverseOrderedGraph G).minDegree := hv.symm

private lemma isOrderedTiling_reverse_local {h n : ℕ} {H : SimpleGraph (Fin h)}
    {G : SimpleGraph (Fin n)} {ℳ : Finset (Finset (Fin n))} (hℳ : H.IsOrderedTiling G ℳ) :
    (reverseOrderedGraph H).IsOrderedTiling (reverseOrderedGraph G)
      (ℳ.image (Finset.map Fin.revPerm.toEmbedding)) := by
  rw [isOrderedTiling_iff] at hℳ ⊢
  refine ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩
  · rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases mem_image.mp hB with ⟨T, hT, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases mem_map.mp hv₁ with ⟨a, ha, rfl⟩; rcases mem_map.mp hv₂ with ⟨b, hb, hEq⟩
    exact Finset.disjoint_left.mp (hℳ.1 hS hT fun hST ↦ hne (by subst hST; rfl))
      ha (Fin.revPerm.injective hEq ▸ hb)
  · rcases mem_image.mp hA with ⟨S, hS, rfl⟩
    rcases spansOrderedCopy_iff.mp (hℳ.2 S hS) with ⟨f, hf⟩
    rw [spansOrderedCopy_iff]
    refine ⟨f.reverse, ?_⟩
    ext v; simp only [Set.mem_range, OrderedCopy.reverse_apply, Finset.coe_map,
      Equiv.coe_toEmbedding, Fin.revPerm_apply, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨f u.rev, Finset.mem_coe.mp (hf ▸ Set.mem_range_self _), hu⟩,
      fun ⟨x, hx, hxv⟩ ↦ let ⟨u, hu⟩ := hf.symm ▸ Finset.mem_coe.mpr hx; ⟨u.rev, by simp [hu, hxv]⟩⟩

private lemma biUnion_image_rev_local {n : ℕ} (ℳ : Finset (Finset (Fin n))) :
    (ℳ.image (Finset.map Fin.revPerm.toEmbedding)).biUnion id =
      (ℳ.biUnion id).map Fin.revPerm.toEmbedding := by
  ext v; simp only [mem_biUnion, mem_image, id_eq, mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hv⟩ ↦ let ⟨u, hu, hEq⟩ := mem_map.mp hv; ⟨u, ⟨S, hS, hu⟩, hEq⟩,
    fun ⟨u, ⟨S, hS, hu⟩, hEq⟩ ↦ ⟨S.map Fin.revPerm.toEmbedding, ⟨S, hS, rfl⟩,
      mem_map.mpr ⟨u, hu, hEq⟩⟩⟩

private lemma hasPerfectOrderedTiling_reverseOrderedGraph_iff_local {h n : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} :
    (reverseOrderedGraph H).HasPerfectOrderedTiling (reverseOrderedGraph G) ↔
      H.HasPerfectOrderedTiling G := by
  have hfwd : ∀ {H' : SimpleGraph (Fin h)} {G' : SimpleGraph (Fin n)},
      H'.HasPerfectOrderedTiling G' →
      (reverseOrderedGraph H').HasPerfectOrderedTiling (reverseOrderedGraph G') := by
    intro H' G' htil; rw [hasPerfectOrderedTiling_iff, hasPerfectOrderedTilingOn_iff] at htil ⊢
    rcases htil with ⟨ℳ, hℳ, hℳu⟩
    refine ⟨ℳ.image (Finset.map Fin.revPerm.toEmbedding), isOrderedTiling_reverse_local hℳ, ?_⟩
    rw [biUnion_image_rev_local, hℳu]; ext v
    simp only [mem_map, mem_univ, true_and, iff_true, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    exact ⟨v.rev, by simp⟩
  exact ⟨fun h ↦ by simpa only [reverseOrderedGraph_reverseOrderedGraph] using hfwd h, hfwd⟩

private lemma hasPropOrderedTiling_reverseOrderedGraph_iff_local {h n : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} {x : ℝ} :
    (reverseOrderedGraph H).HasPropOrderedTiling (reverseOrderedGraph G) x ↔
      H.HasPropOrderedTiling G x := by
  have hfwd : ∀ {H' : SimpleGraph (Fin h)} {G' : SimpleGraph (Fin n)},
      H'.HasPropOrderedTiling G' x →
      (reverseOrderedGraph H').HasPropOrderedTiling (reverseOrderedGraph G') x := by
    intro H' G' htil; rw [hasPropOrderedTiling_iff] at htil ⊢
    rcases htil with ⟨ℳ, hℳ, hcov⟩
    exact ⟨ℳ.image (Finset.map Fin.revPerm.toEmbedding), isOrderedTiling_reverse_local hℳ,
      by rwa [biUnion_image_rev_local, card_map]⟩
  exact ⟨fun h ↦ by simpa only [reverseOrderedGraph_reverseOrderedGraph] using hfwd h, hfwd⟩

private lemma hasOrderedCover_reverseOrderedGraph_iff_local {h n : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} :
    (reverseOrderedGraph H).HasOrderedCover (reverseOrderedGraph G) ↔ H.HasOrderedCover G := by
  have hfwd : ∀ {H' : SimpleGraph (Fin h)} {G' : SimpleGraph (Fin n)},
      H'.HasOrderedCover G' →
      (reverseOrderedGraph H').HasOrderedCover (reverseOrderedGraph G') := by
    intro H' G' hcov; rw [hasOrderedCover_iff] at hcov ⊢; intro v
    obtain ⟨f, u, hfu⟩ := hcov v.rev; exact ⟨f.reverse, u.rev, by simp [hfu]⟩
  exact ⟨fun h ↦ by simpa only [reverseOrderedGraph_reverseOrderedGraph] using hfwd h, hfwd⟩

private lemma hasPerfectOrderedTiling_fin_zero {h n : ℕ} (H : SimpleGraph (Fin h))
    (hn : n = 0) (G : SimpleGraph (Fin n)) : H.HasPerfectOrderedTiling G := by
  subst hn; rw [hasPerfectOrderedTiling_iff, Finset.univ_eq_empty]
  exact HasPerfectOrderedTilingOn.empty H G

private lemma hasOrderedCover_fin_zero {h n : ℕ} (H : SimpleGraph (Fin h))
    (hn : n = 0) (G : SimpleGraph (Fin n)) : H.HasOrderedCover G := by
  subst hn; rw [hasOrderedCover_iff]; exact fun v ↦ Fin.elim0 v

end ThresholdHelpers

/-! ### 2. Minimum-degree threshold for perfect ordered tilings (`δ_<(H, n)`) -/

section OrderedTilingThreshold

/-- The minimum-degree threshold `δ_<(H, n)` for perfect ordered `H`-tilings: the smallest `k : ℕ`
such that every ordered graph `G` on `Fin n` with `k ≤ G.minDegree` admits a perfect ordered
`H`-tiling. -/
noncomputable def orderedTilingThreshold {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    k ≤ G.minDegree → H.HasPerfectOrderedTiling G}
theorem orderedTilingThreshold_def {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    orderedTilingThreshold H n = sInf {k : ℕ | ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      k ≤ G.minDegree → H.HasPerfectOrderedTiling G} := rfl
/-- Attainment of `orderedTilingThreshold`: `orderedTilingThreshold H n` forces a perfect ordered
`H`-tiling on `Fin n`. -/
theorem orderedTilingThreshold_mem {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      orderedTilingThreshold H n ≤ G.minDegree → H.HasPerfectOrderedTiling G :=
  natThreshold_mem (hasPerfectOrderedTiling_fin_zero H)
@[simp, grind =] theorem orderedTilingThreshold_le_iff {h n k : ℕ} {H : SimpleGraph (Fin h)} :
    orderedTilingThreshold H n ≤ k ↔ ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      k ≤ G.minDegree → H.HasPerfectOrderedTiling G :=
  natThreshold_le_iff (hasPerfectOrderedTiling_fin_zero H)
/-- Upper bound rule for `orderedTilingThreshold`. -/
theorem orderedTilingThreshold_le_of_forall {h n k : ℕ} {H : SimpleGraph (Fin h)}
    (hk : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      k ≤ G.minDegree → H.HasPerfectOrderedTiling G) :
    orderedTilingThreshold H n ≤ k := orderedTilingThreshold_le_iff.mpr hk
/-- Strict lower-bound characterization of `orderedTilingThreshold`. -/
theorem lt_orderedTilingThreshold_iff {h n k : ℕ} {H : SimpleGraph (Fin h)} :
    k < orderedTilingThreshold H n ↔ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      k ≤ G.minDegree ∧ ¬ H.HasPerfectOrderedTiling G :=
  lt_natThreshold_iff (hasPerfectOrderedTiling_fin_zero H)
/-- Counterexample rule giving `k < orderedTilingThreshold H n`. -/
theorem lt_orderedTilingThreshold_of_exists {h n k : ℕ} {H : SimpleGraph (Fin h)}
    (hex : ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      k ≤ G.minDegree ∧ ¬ H.HasPerfectOrderedTiling G) :
    k < orderedTilingThreshold H n := lt_orderedTilingThreshold_iff.mpr hex
/-- Direct counterexample rule giving `k < orderedTilingThreshold H n` from a single graph `G`. -/
theorem lt_orderedTilingThreshold_of_not_hasPerfectOrderedTiling {h n k : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hk : k ≤ G.minDegree) (hnot : ¬ H.HasPerfectOrderedTiling G) :
    k < orderedTilingThreshold H n :=
  lt_orderedTilingThreshold_of_exists ⟨G, inferInstance, hk, hnot⟩
/-- Every `n`-vertex ordered graph `G` with `orderedTilingThreshold H n ≤ G.minDegree` has a
perfect ordered `H`-tiling. -/
theorem hasPerfectOrderedTiling_of_orderedTilingThreshold_le {h n : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : orderedTilingThreshold H n ≤ G.minDegree) : H.HasPerfectOrderedTiling G :=
  orderedTilingThreshold_mem H n G hdeg
/-- Trivial upper bound `orderedTilingThreshold H n ≤ n`. -/
theorem orderedTilingThreshold_le_self {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    orderedTilingThreshold H n ≤ n :=
  orderedTilingThreshold_le_iff.mpr (natThreshold_self_mem (hasPerfectOrderedTiling_fin_zero H))
/-- Order reversal preserves `orderedTilingThreshold`. -/
@[simp] theorem orderedTilingThreshold_reverseOrderedGraph {h : ℕ} (H : SimpleGraph (Fin h))
    (n : ℕ) : orderedTilingThreshold (reverseOrderedGraph H) n = orderedTilingThreshold H n := by
  classical
  apply le_antisymm
  · refine orderedTilingThreshold_le_of_forall fun G _ hk ↦ ?_
    have hdeg : orderedTilingThreshold H n ≤ (reverseOrderedGraph G).minDegree := by
      rwa [minDegree_reverseOrderedGraph G]
    simpa only [reverseOrderedGraph_reverseOrderedGraph] using
      hasPerfectOrderedTiling_reverseOrderedGraph_iff_local.mpr
        (hasPerfectOrderedTiling_of_orderedTilingThreshold_le hdeg)
  · refine orderedTilingThreshold_le_of_forall fun G _ hk ↦ ?_
    have hdeg : orderedTilingThreshold (reverseOrderedGraph H) n ≤
        (reverseOrderedGraph G).minDegree := by rwa [minDegree_reverseOrderedGraph G]
    exact hasPerfectOrderedTiling_reverseOrderedGraph_iff_local.mp
      (hasPerfectOrderedTiling_of_orderedTilingThreshold_le hdeg)

end OrderedTilingThreshold

/-! ### 3. Minimum-degree threshold for ordered vertex covers (`δ_{cov}(H, n)`) -/

section OrderedCoverThreshold

/-- The minimum-degree threshold `δ_{cov}(H, n)` for ordered `H`-covers. -/
noncomputable def orderedCoverThreshold {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    k ≤ G.minDegree → H.HasOrderedCover G}
theorem orderedCoverThreshold_def {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    orderedCoverThreshold H n = sInf {k : ℕ | ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      k ≤ G.minDegree → H.HasOrderedCover G} := rfl
/-- Attainment of `orderedCoverThreshold`: `orderedCoverThreshold H n` forces an ordered `H`-cover
on `Fin n`. -/
theorem orderedCoverThreshold_mem {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      orderedCoverThreshold H n ≤ G.minDegree → H.HasOrderedCover G :=
  natThreshold_mem (hasOrderedCover_fin_zero H)
@[simp, grind =] theorem orderedCoverThreshold_le_iff {h n k : ℕ} {H : SimpleGraph (Fin h)} :
    orderedCoverThreshold H n ≤ k ↔ ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      k ≤ G.minDegree → H.HasOrderedCover G :=
  natThreshold_le_iff (hasOrderedCover_fin_zero H)
/-- Upper bound rule for `orderedCoverThreshold`. -/
theorem orderedCoverThreshold_le_of_forall {h n k : ℕ} {H : SimpleGraph (Fin h)}
    (hk : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      k ≤ G.minDegree → H.HasOrderedCover G) :
    orderedCoverThreshold H n ≤ k := orderedCoverThreshold_le_iff.mpr hk
/-- Strict lower-bound characterization of `orderedCoverThreshold`. -/
theorem lt_orderedCoverThreshold_iff {h n k : ℕ} {H : SimpleGraph (Fin h)} :
    k < orderedCoverThreshold H n ↔ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      k ≤ G.minDegree ∧ ¬ H.HasOrderedCover G :=
  lt_natThreshold_iff (hasOrderedCover_fin_zero H)
/-- Counterexample rule giving `k < orderedCoverThreshold H n`. -/
theorem lt_orderedCoverThreshold_of_exists {h n k : ℕ} {H : SimpleGraph (Fin h)}
    (hex : ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      k ≤ G.minDegree ∧ ¬ H.HasOrderedCover G) :
    k < orderedCoverThreshold H n := lt_orderedCoverThreshold_iff.mpr hex
/-- Direct counterexample rule giving `k < orderedCoverThreshold H n` from a single graph `G`. -/
theorem lt_orderedCoverThreshold_of_not_hasOrderedCover {h n k : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hk : k ≤ G.minDegree) (hnot : ¬ H.HasOrderedCover G) : k < orderedCoverThreshold H n :=
  lt_orderedCoverThreshold_of_exists ⟨G, inferInstance, hk, hnot⟩
/-- Every `n`-vertex ordered graph `G` with `orderedCoverThreshold H n ≤ G.minDegree` has an
ordered `H`-cover. -/
theorem hasOrderedCover_of_orderedCoverThreshold_le {h n : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : orderedCoverThreshold H n ≤ G.minDegree) : H.HasOrderedCover G :=
  orderedCoverThreshold_mem H n G hdeg
/-- Trivial upper bound `orderedCoverThreshold H n ≤ n`. -/
theorem orderedCoverThreshold_le_self {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    orderedCoverThreshold H n ≤ n :=
  orderedCoverThreshold_le_iff.mpr (natThreshold_self_mem (hasOrderedCover_fin_zero H))
/-- Since a perfect ordered `H`-tiling is an ordered `H`-cover,
`orderedCoverThreshold H n ≤ orderedTilingThreshold H n`. -/
theorem orderedCoverThreshold_le_orderedTilingThreshold {h : ℕ} (H : SimpleGraph (Fin h))
    (n : ℕ) : orderedCoverThreshold H n ≤ orderedTilingThreshold H n :=
  natThreshold_mono (hasPerfectOrderedTiling_fin_zero H) (hasOrderedCover_fin_zero H)
    fun _ h ↦ h.hasOrderedCover
/-- Order reversal preserves `orderedCoverThreshold`. -/
@[simp] theorem orderedCoverThreshold_reverseOrderedGraph {h : ℕ} (H : SimpleGraph (Fin h))
    (n : ℕ) : orderedCoverThreshold (reverseOrderedGraph H) n = orderedCoverThreshold H n := by
  classical
  apply le_antisymm
  · refine orderedCoverThreshold_le_of_forall fun G _ hk ↦ ?_
    have hdeg : orderedCoverThreshold H n ≤ (reverseOrderedGraph G).minDegree := by
      rwa [minDegree_reverseOrderedGraph G]
    simpa only [reverseOrderedGraph_reverseOrderedGraph] using
      hasOrderedCover_reverseOrderedGraph_iff_local.mpr
        (hasOrderedCover_of_orderedCoverThreshold_le hdeg)
  · refine orderedCoverThreshold_le_of_forall fun G _ hk ↦ ?_
    have hdeg : orderedCoverThreshold (reverseOrderedGraph H) n ≤
        (reverseOrderedGraph G).minDegree := by rwa [minDegree_reverseOrderedGraph G]
    exact hasOrderedCover_reverseOrderedGraph_iff_local.mp
      (hasOrderedCover_of_orderedCoverThreshold_le hdeg)

end OrderedCoverThreshold

/-! ### 4. Unordered vertex covers and unordered cover threshold (`Proposition 1.8`) -/

section UnorderedCoverThreshold

/-- `HasGraphCover H G` means every vertex of `G` belongs to an (unordered) copy of `H` in `G`. -/
def HasGraphCover {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ f : H.Copy G, v ∈ Set.range f
theorem hasGraphCover_def {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    HasGraphCover H G = ∀ v : V, ∃ f : H.Copy G, v ∈ Set.range f := rfl
@[simp, grind =] theorem hasGraphCover_iff {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} :
    HasGraphCover H G ↔ ∀ v : V, ∃ f : H.Copy G, v ∈ Set.range f := Iff.rfl
/-- Forgetting the vertex order turns an ordered `H`-cover into an unordered `H`-cover. -/
theorem hasGraphCover_of_hasOrderedCover {W V : Type*} [Preorder W] [Preorder V]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : H.HasOrderedCover G) :
    HasGraphCover H G := fun v ↦ let ⟨f, hf⟩ := hasOrderedCover_iff.mp h v; ⟨f.toCopy, hf⟩
/-- Every perfect unordered `H`-tiling induces an unordered `H`-cover. -/
theorem hasGraphCover_of_hasPerfectGraphTiling {W V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : H.HasPerfectGraphTiling G) :
    HasGraphCover H G := fun v ↦ by
  rcases hasPerfectGraphTilingOn_iff.mp (hasPerfectGraphTiling_iff.mp h) with ⟨ℳ, hℳ, huniv⟩
  rcases Finset.mem_biUnion.mp (huniv.symm ▸ Finset.mem_univ v) with ⟨S, hS, hvS⟩
  rcases spansCopy_iff.mp ((isGraphTiling_iff.mp hℳ).2 S hS) with ⟨f, hf⟩
  exact ⟨f, hf.symm ▸ Finset.mem_coe.mpr hvS⟩
/-- Passing to a supergraph preserves `HasGraphCover`. -/
theorem HasGraphCover.mono_graph {W V : Type*} {H : SimpleGraph W} {G₁ G₂ : SimpleGraph V}
    (h : HasGraphCover H G₁) (hle : G₁ ≤ G₂) : HasGraphCover H G₂ := fun v ↦
  let ⟨f, u, hfu⟩ := h v; ⟨(Copy.ofLE G₁ G₂ hle).comp f, u, hfu⟩
/-- Graph isomorphisms preserve `HasGraphCover`. -/
theorem hasGraphCover_iso_iff {W V V' : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {G' : SimpleGraph V'} (e : G ≃g G') : HasGraphCover H G' ↔ HasGraphCover H G :=
  ⟨fun h v ↦ let ⟨f, u, hfu⟩ := h (e v)
      ⟨e.symm.toCopy.comp f, u, by simpa [Copy.comp_apply] using congrArg e.symm hfu⟩,
    fun h v' ↦ let ⟨f, u, hfu⟩ := h (e.symm v')
      ⟨e.toCopy.comp f, u, by simpa [Copy.comp_apply] using congrArg e hfu⟩⟩

private lemma hasGraphCover_fin_zero {h n : ℕ} (H : SimpleGraph (Fin h))
    (hn : n = 0) (G : SimpleGraph (Fin n)) : HasGraphCover H G :=
  hasGraphCover_of_hasOrderedCover (hasOrderedCover_fin_zero H hn G)

/-- The minimum-degree threshold `δ_{cov}(H, n)` for unordered `H`-covers. -/
noncomputable def unorderedCoverThreshold {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    k ≤ G.minDegree → HasGraphCover H G}
theorem unorderedCoverThreshold_def {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    unorderedCoverThreshold H n = sInf {k : ℕ | ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      k ≤ G.minDegree → HasGraphCover H G} := rfl
/-- Attainment of `unorderedCoverThreshold`: `unorderedCoverThreshold H n` forces an unordered
`H`-cover on `Fin n`. -/
theorem unorderedCoverThreshold_mem {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      unorderedCoverThreshold H n ≤ G.minDegree → HasGraphCover H G :=
  natThreshold_mem (hasGraphCover_fin_zero H)
@[simp, grind =] theorem unorderedCoverThreshold_le_iff {h n k : ℕ} {H : SimpleGraph (Fin h)} :
    unorderedCoverThreshold H n ≤ k ↔ ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      k ≤ G.minDegree → HasGraphCover H G :=
  natThreshold_le_iff (hasGraphCover_fin_zero H)
/-- Upper bound rule for `unorderedCoverThreshold`. -/
theorem unorderedCoverThreshold_le_of_forall {h n k : ℕ} {H : SimpleGraph (Fin h)}
    (hk : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      k ≤ G.minDegree → HasGraphCover H G) :
    unorderedCoverThreshold H n ≤ k := unorderedCoverThreshold_le_iff.mpr hk
/-- Strict lower-bound characterization of `unorderedCoverThreshold`. -/
theorem lt_unorderedCoverThreshold_iff {h n k : ℕ} {H : SimpleGraph (Fin h)} :
    k < unorderedCoverThreshold H n ↔ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      k ≤ G.minDegree ∧ ¬ HasGraphCover H G :=
  lt_natThreshold_iff (hasGraphCover_fin_zero H)
/-- Counterexample rule giving `k < unorderedCoverThreshold H n`. -/
theorem lt_unorderedCoverThreshold_of_exists {h n k : ℕ} {H : SimpleGraph (Fin h)}
    (hex : ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      k ≤ G.minDegree ∧ ¬ HasGraphCover H G) :
    k < unorderedCoverThreshold H n := lt_unorderedCoverThreshold_iff.mpr hex
/-- Direct counterexample rule giving `k < unorderedCoverThreshold H n` from a single graph `G`. -/
theorem lt_unorderedCoverThreshold_of_not_hasGraphCover {h n k : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hk : k ≤ G.minDegree) (hnot : ¬ HasGraphCover H G) : k < unorderedCoverThreshold H n :=
  lt_unorderedCoverThreshold_of_exists ⟨G, inferInstance, hk, hnot⟩
/-- Every `n`-vertex graph `G` with `unorderedCoverThreshold H n ≤ G.minDegree` has an unordered
`H`-cover. -/
theorem hasGraphCover_of_unorderedCoverThreshold_le {h n : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : unorderedCoverThreshold H n ≤ G.minDegree) : HasGraphCover H G :=
  unorderedCoverThreshold_mem H n G hdeg
/-- Trivial upper bound `unorderedCoverThreshold H n ≤ n`. -/
theorem unorderedCoverThreshold_le_self {h : ℕ} (H : SimpleGraph (Fin h)) (n : ℕ) :
    unorderedCoverThreshold H n ≤ n :=
  unorderedCoverThreshold_le_iff.mpr (natThreshold_self_mem (hasGraphCover_fin_zero H))
/-- An ordered `H`-cover is an unordered `H`-cover, so
`unorderedCoverThreshold H n ≤ orderedCoverThreshold H n`. -/
theorem unorderedCoverThreshold_le_orderedCoverThreshold {h : ℕ} (H : SimpleGraph (Fin h))
    (n : ℕ) : unorderedCoverThreshold H n ≤ orderedCoverThreshold H n :=
  natThreshold_mono (hasOrderedCover_fin_zero H) (hasGraphCover_fin_zero H)
    fun _ h ↦ hasGraphCover_of_hasOrderedCover h
/-- Transitive bound `unorderedCoverThreshold H n ≤ orderedTilingThreshold H n`. -/
theorem unorderedCoverThreshold_le_orderedTilingThreshold {h : ℕ} (H : SimpleGraph (Fin h))
    (n : ℕ) : unorderedCoverThreshold H n ≤ orderedTilingThreshold H n :=
  (unorderedCoverThreshold_le_orderedCoverThreshold H n).trans
    (orderedCoverThreshold_le_orderedTilingThreshold H n)

end UnorderedCoverThreshold

/-! ### 5. Proportional ordered tiling threshold (`f(x, H)`, Theorem 1.12) -/

section OrderedPropTilingThreshold

/-- The proportional ordered tiling minimum-degree threshold function
`f(x, H) := 1 - 1 / χ_cr^*(x, H)`. -/
noncomputable def orderedPropTilingThreshold {h : ℕ} (H : SimpleGraph (Fin h)) (x : ℝ) : ℝ :=
  1 - 1 / orderedPropCriticalChromaticNumber H x
theorem orderedPropTilingThreshold_def {h : ℕ} (H : SimpleGraph (Fin h)) (x : ℝ) :
    orderedPropTilingThreshold H x = 1 - 1 / orderedPropCriticalChromaticNumber H x := rfl
/-- At `x = 1`, `f(1, H) = 1 - 1 / χ_cr^*(H)`. -/
theorem orderedPropTilingThreshold_one {h : ℕ} (H : SimpleGraph (Fin h)) :
    orderedPropTilingThreshold H 1 = 1 - 1 / H.orderedCriticalChromaticNumber := by
  rw [orderedPropTilingThreshold_def,
    orderedCriticalChromaticNumber_eq_orderedPropCriticalChromaticNumber_one]

private lemma one_le_orderedPropCriticalChromaticNumber {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 : ℝ) ≤ orderedPropCriticalChromaticNumber H x := by
  have hr : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
  linarith [intervalChromaticNumber_sub_one_le_orderedPropCriticalChromaticNumber hχ hx0 hx1]

/-- Monotonicity of `orderedPropTilingThreshold H x` in `x ∈ (0, 1]` when
`2 ≤ H.intervalChromaticNumber`. -/
theorem orderedPropTilingThreshold_mono {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    orderedPropTilingThreshold H x ≤ orderedPropTilingThreshold H y := by
  rw [orderedPropTilingThreshold_def, orderedPropTilingThreshold_def]
  have h1 := one_le_orderedPropCriticalChromaticNumber hχ hx (hxy.trans hy)
  linarith [one_div_le_one_div_of_le (by linarith)
    (orderedPropCriticalChromaticNumber_mono hχ hx hxy hy)]
/-- Nonnegativity `0 ≤ orderedPropTilingThreshold H x` for `0 < x ≤ 1` and
`2 ≤ H.intervalChromaticNumber`. -/
theorem orderedPropTilingThreshold_nonneg {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ orderedPropTilingThreshold H x := by
  rw [orderedPropTilingThreshold_def]
  have h1 := one_le_orderedPropCriticalChromaticNumber hχ hx0 hx1
  linarith [(div_le_one (by linarith)).mpr h1]
/-- Upper bound `orderedPropTilingThreshold H x ≤ 1 - 1 / h` for `0 < x ≤ 1` and
`2 ≤ H.intervalChromaticNumber`. -/
theorem orderedPropTilingThreshold_le_card_bound {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    orderedPropTilingThreshold H x ≤ 1 - 1 / (h : ℝ) := by
  rw [orderedPropTilingThreshold_def]
  have h1 := one_le_orderedPropCriticalChromaticNumber hχ hx0 hx1
  linarith [one_div_le_one_div_of_le (by linarith)
    (orderedPropCriticalChromaticNumber_le_card hχ hx0 hx1)]
/-- Order reversal preserves `orderedPropTilingThreshold`. -/
@[simp] theorem orderedPropTilingThreshold_reverseOrderedGraph {h : ℕ} (H : SimpleGraph (Fin h))
    (x : ℝ) : orderedPropTilingThreshold (reverseOrderedGraph H) x =
      orderedPropTilingThreshold H x := by
  rw [orderedPropTilingThreshold_def, orderedPropTilingThreshold_def,
    orderedPropCriticalChromaticNumber_reverseOrderedGraph]

end OrderedPropTilingThreshold

/-! ### 6. Almost-perfect ordered tiling constant (`c_<(H)`, Section 11) -/

section AlmostPerfectOrderedTilingConst

/-- The asymptotic minimum-degree constant `c_<(H)` for almost-perfect ordered `H`-tilings. -/
noncomputable def almostPerfectOrderedTilingConst {h : ℕ} (H : SimpleGraph (Fin h)) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      c * (n : ℝ) ≤ (G.minDegree : ℝ) → H.HasPropOrderedTiling G (1 - η)}
theorem almostPerfectOrderedTilingConst_def {h : ℕ} (H : SimpleGraph (Fin h)) :
    almostPerfectOrderedTilingConst H = sInf {c : ℝ | 0 ≤ c ∧ ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ,
      ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        c * (n : ℝ) ≤ (G.minDegree : ℝ) → H.HasPropOrderedTiling G (1 - η)} := rfl

private def IsAlmostPerfectConst {h : ℕ} (H : SimpleGraph (Fin h)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      c * (n : ℝ) ≤ (G.minDegree : ℝ) → H.HasPropOrderedTiling G (1 - η)

private lemma isAlmostPerfectConst_of_one_le {h : ℕ} (H : SimpleGraph (Fin h)) {c : ℝ}
    (hc : 1 ≤ c) : IsAlmostPerfectConst H c := by
  refine ⟨by linarith, fun η _ ↦ ⟨1, fun n hn G _ hdeg ↦ ?_⟩⟩
  have hlt : (G.minDegree : ℝ) < (n : ℝ) := by exact_mod_cast minDegree_lt_self hn G
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

private lemma isAlmostPerfectConst_mono {h : ℕ} {H : SimpleGraph (Fin h)} {c₁ c₂ : ℝ}
    (h1 : IsAlmostPerfectConst H c₁) (hle : c₁ ≤ c₂) : IsAlmostPerfectConst H c₂ :=
  ⟨h1.1.trans hle, fun η hη ↦ let ⟨n₀, hn₀⟩ := h1.2 η hη
    ⟨n₀, fun n hn G _ hdeg ↦
      hn₀ n hn G ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩⟩

private lemma bddBelow_almostPerfectSet {h : ℕ} (H : SimpleGraph (Fin h)) :
    BddBelow {c : ℝ | IsAlmostPerfectConst H c} := ⟨0, fun _ hc ↦ hc.1⟩

/-- Nonnegativity `0 ≤ almostPerfectOrderedTilingConst H`. -/
theorem almostPerfectOrderedTilingConst_nonneg {h : ℕ} (H : SimpleGraph (Fin h)) :
    0 ≤ almostPerfectOrderedTilingConst H :=
  le_csInf ⟨1, isAlmostPerfectConst_of_one_le H le_rfl⟩ fun _ hc ↦ hc.1
/-- Upper bound `almostPerfectOrderedTilingConst H ≤ 1`. -/
theorem almostPerfectOrderedTilingConst_le_one {h : ℕ} (H : SimpleGraph (Fin h)) :
    almostPerfectOrderedTilingConst H ≤ 1 :=
  csInf_le (bddBelow_almostPerfectSet H) (isAlmostPerfectConst_of_one_le H le_rfl)
/-- Upper bound rule for `almostPerfectOrderedTilingConst`. -/
theorem almostPerfectOrderedTilingConst_le_of_forall {h : ℕ} {H : SimpleGraph (Fin h)} {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        c * (n : ℝ) ≤ (G.minDegree : ℝ) → H.HasPropOrderedTiling G (1 - η)) :
    almostPerfectOrderedTilingConst H ≤ c := csInf_le (bddBelow_almostPerfectSet H) ⟨hc0, hc⟩
/-- Error-term upper bound rule: if `0 ≤ c` and `(c + ε)` forces `(1 - η)`-tilings for every
`ε > 0` and `η > 0`, then `almostPerfectOrderedTilingConst H ≤ c`. -/
theorem almostPerfectOrderedTilingConst_le_of_forall_add_pos {h : ℕ} {H : SimpleGraph (Fin h)}
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ {ε η : ℝ}, 0 < ε → 0 < η → ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (c + ε) * (n : ℝ) ≤ (G.minDegree : ℝ) → H.HasPropOrderedTiling G (1 - η)) :
    almostPerfectOrderedTilingConst H ≤ c :=
  le_of_forall_pos_lt_add fun δ hδ ↦
    (almostPerfectOrderedTilingConst_le_of_forall (by linarith) fun _ hη ↦
      hc (half_pos hδ) hη).trans_lt (by linarith)
/-- For every `c > almostPerfectOrderedTilingConst H` and `η > 0`, sufficiently large graphs with
`δ(G) ≥ c * n` admit a `(1 - η)`-ordered `H`-tiling. -/
theorem exists_propOrderedTiling_of_almostPerfectOrderedTilingConst_lt {h : ℕ}
    {H : SimpleGraph (Fin h)} {c η : ℝ} (hc : almostPerfectOrderedTilingConst H < c) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      c * (n : ℝ) ≤ (G.minDegree : ℝ) → H.HasPropOrderedTiling G (1 - η) := by
  obtain ⟨c', hc'mem, hc'lt⟩ := (csInf_lt_iff (bddBelow_almostPerfectSet H)
    ⟨1, isAlmostPerfectConst_of_one_le H le_rfl⟩).mp hc
  exact (isAlmostPerfectConst_mono hc'mem hc'lt.le).2 η hη

/-- Appending `k` universal vertices at the top of `Fin n` to form a graph on `Fin (n + k)`. -/
private def padUniversalTop {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    SimpleGraph (Fin (n + k)) where
  Adj u v := u ≠ v ∧ ∀ (hu : u.1 < n) (hv : v.1 < n), G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
  symm.symm _ _ h := ⟨h.1.symm, fun hv hu ↦ (h.2 hu hv).symm⟩
  loopless.irrefl _ h := h.1 rfl

private lemma padUniversalTop_minDegree_ge {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    [DecidableRel G.Adj] [DecidableRel (padUniversalTop G k).Adj] (hn : 1 ≤ n) :
    min (G.minDegree + k) (n + k - 1) ≤ (padUniversalTop G k).minDegree := by
  have : Nonempty (Fin (n + k)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u, hu_min⟩ := exists_minimal_degree_vertex (padUniversalTop G k)
  rw [hu_min]
  by_cases hu : u.1 < n
  · refine (min_le_left _ _).trans ?_
    let u₀ : Fin n := ⟨u.1, hu⟩
    let oldN : Finset (Fin (n + k)) := (G.neighborFinset u₀).image (Fin.castAdd k)
    let newN : Finset (Fin (n + k)) := Finset.univ.image (Fin.natAdd n)
    have hdisj : Disjoint oldN newN := Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      rcases Finset.mem_image.mp hw₁ with ⟨a, -, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨b, -, hEq⟩
      have hval := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; have := a.isLt; omega
    have hsub : oldN ∪ newN ⊆ (padUniversalTop G k).neighborFinset u := fun w hw ↦ by
      rw [mem_neighborFinset]
      rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · rcases Finset.mem_image.mp hw₁ with ⟨a, ha, rfl⟩
        have hadj : G.Adj u₀ a := (mem_neighborFinset G u₀ a).mp ha
        exact ⟨fun hEq ↦ hadj.ne
            (Fin.ext (by simpa [u₀, Fin.val_castAdd] using congrArg Fin.val hEq)),
          fun _ _ ↦ by simpa [u₀] using hadj⟩
      · rcases Finset.mem_image.mp hw₂ with ⟨b, -, rfl⟩
        have hb : ¬ (Fin.natAdd n b).1 < n := by simp
        exact ⟨fun hEq ↦ hb (hEq ▸ hu), fun _ hv ↦ (hb hv).elim⟩
    have hinj_old : Function.Injective (Fin.castAdd k : Fin n → Fin (n + k)) :=
      fun _ _ h ↦ Fin.ext (by simpa [Fin.val_castAdd] using congrArg Fin.val h)
    have hinj_new : Function.Injective (Fin.natAdd n : Fin k → Fin (n + k)) :=
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    calc G.minDegree + k ≤ G.degree u₀ + k := Nat.add_le_add_right (G.minDegree_le_degree u₀) k
      _ = #(oldN ∪ newN) := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj_old,
            Finset.card_image_of_injective _ hinj_new, card_neighborFinset_eq_degree,
            Finset.card_univ, Fintype.card_fin]
      _ ≤ (padUniversalTop G k).degree u := by
          rw [← card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
  · refine (min_le_right _ _).trans ?_
    have hsub : Finset.univ.erase u ⊆ (padUniversalTop G k).neighborFinset u := fun w hw ↦ by
      rw [mem_neighborFinset]
      exact ⟨(Finset.mem_erase.mp hw).1.symm, fun hu' _ ↦ (hu hu').elim⟩
    calc n + k - 1 = #(Finset.univ.erase u) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      _ ≤ (padUniversalTop G k).degree u := by
          rw [← card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub

private lemma pullBack_tiling_padUniversalTop {h n k : ℕ} {H : SimpleGraph (Fin h)}
    {G : SimpleGraph (Fin n)} {ℳ' : Finset (Finset (Fin (n + k)))}
    (hℳ' : H.IsOrderedTiling (padUniversalTop G k) ℳ') :
    ∃ ℳ : Finset (Finset (Fin n)), H.IsOrderedTiling G ℳ ∧
      #(ℳ'.biUnion id) ≤ #(ℳ.biUnion id) + k * h := by
  classical
  let ℳ₀ := ℳ'.filter fun S ↦ ∀ w ∈ S, w.1 < n
  let ℳ₁ := ℳ'.filter fun S ↦ ¬ ∀ w ∈ S, w.1 < n
  have hℳ₀_til : H.IsOrderedTiling (padUniversalTop G k) ℳ₀ :=
    ⟨(isOrderedTiling_iff.mp hℳ').1.subset (Finset.filter_subset _ _),
      fun S hS ↦ (isOrderedTiling_iff.mp hℳ').2 S (Finset.mem_filter.mp hS).1⟩
  have hℳ₁_til : H.IsOrderedTiling (padUniversalTop G k) ℳ₁ :=
    ⟨(isOrderedTiling_iff.mp hℳ').1.subset (Finset.filter_subset _ _),
      fun S hS ↦ (isOrderedTiling_iff.mp hℳ').2 S (Finset.mem_filter.mp hS).1⟩
  have hℳ₁_card : #ℳ₁ ≤ k := by
    by_cases hk0 : k = 0
    · have hemp : ℳ₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦
        (Finset.mem_filter.mp hS).2 fun w _ ↦ by have := w.isLt; omega
      simp [hemp, hk0]
    · have hbad : ∀ S ∈ ℳ₁, ∃ w ∈ S, n ≤ w.1 := fun S hS ↦ by
        have hnall := (Finset.mem_filter.mp hS).2; push Not at hnall; exact hnall
      choose pick hpick_mem hpick_ge using hbad
      let dflt : Fin (n + k) := ⟨n, by omega⟩
      let pick' : Finset (Fin (n + k)) → Fin (n + k) :=
        fun S ↦ if hS : S ∈ ℳ₁ then pick S hS else dflt
      have hinj : Set.InjOn pick' (ℳ₁ : Set (Finset (Fin (n + k)))) := fun S hS T hT hEq ↦ by
        simp only [Finset.mem_coe] at hS hT; dsimp only [pick'] at hEq
        rw [dite_eq_left hS, dite_eq_left hT] at hEq
        by_contra hne
        exact Finset.disjoint_left.mp ((isOrderedTiling_iff.mp hℳ₁_til).1 hS hT hne)
          (hpick_mem S hS) (hEq ▸ hpick_mem T hT)
      let tailSet : Finset (Fin (n + k)) := Finset.univ.image (Fin.natAdd n)
      have hsub : ℳ₁.image pick' ⊆ tailSet := fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨S, hS, rfl⟩
        dsimp only [pick']; rw [dite_eq_left hS]
        have hge := hpick_ge S hS; have hlt := (pick S hS).isLt
        exact Finset.mem_image.mpr ⟨⟨(pick S hS).1 - n, by omega⟩, Finset.mem_univ _,
          Fin.ext (by simp; omega)⟩
      have hinj_new : Function.Injective (Fin.natAdd n : Fin k → Fin (n + k)) :=
        fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      calc #ℳ₁ = #(ℳ₁.image pick') := (Finset.card_image_of_injOn hinj).symm
        _ ≤ #tailSet := Finset.card_le_card hsub
        _ = k := by rw [Finset.card_image_of_injective _ hinj_new, Finset.card_univ,
            Fintype.card_fin]
  let down (S : Finset (Fin (n + k))) : Finset (Fin n) :=
    Finset.univ.filter fun u : Fin n ↦ Fin.castAdd k u ∈ S
  refine ⟨ℳ₀.image down, ?_, ?_⟩
  · rw [isOrderedTiling_iff]
    refine ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩
    · rcases Finset.mem_image.mp hA with ⟨S, hS, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨T, hT, rfl⟩
      exact Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ Finset.disjoint_left.mp
        ((isOrderedTiling_iff.mp hℳ₀_til).1 hS hT fun hEq ↦ hne (by subst hEq; rfl))
        (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
    · rcases Finset.mem_image.mp hA with ⟨S, hS, rfl⟩
      have hS_lt := (Finset.mem_filter.mp hS).2
      rcases spansOrderedCopy_iff.mp ((isOrderedTiling_iff.mp hℳ₀_til).2 S hS) with ⟨f, hf⟩
      have hf_lt : ∀ a : Fin h, (f a).1 < n := fun a ↦
        hS_lt (f a) (Finset.mem_coe.mp (hf ▸ Set.mem_range_self a))
      rw [spansOrderedCopy_iff]
      refine ⟨OrderedCopy.ofStrictMono (fun a ↦ ⟨(f a).1, hf_lt a⟩)
        (fun a b hab ↦ f.strictMono hab) (fun {a b} hadj ↦ (f.map_adj hadj).2 (hf_lt a) (hf_lt b)),
        ?_⟩
      ext u
      simp only [Set.mem_range, Finset.mem_coe, down, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hu ↦ ?_⟩
      · have hv : (f a).1 = (Fin.castAdd k u).1 :=
          (congrArg Fin.val ha).trans (Fin.val_castAdd k u).symm
        exact Finset.mem_coe.mp (hf ▸ ⟨a, Fin.ext hv⟩)
      · obtain ⟨a, ha⟩ := hf.symm ▸ Finset.mem_coe.mpr hu
        have hv : (f a).1 = u.1 := (congrArg Fin.val ha).trans (Fin.val_castAdd k u)
        exact ⟨a, Fin.ext hv⟩
  · have himg_bi : ((ℳ₀.image down).biUnion id).image (Fin.castAdd k) = ℳ₀.biUnion id := by
      ext w; simp only [Finset.mem_image, Finset.mem_biUnion, id_eq]
      refine ⟨fun ⟨u, ⟨_, ⟨S, hS, rfl⟩, hu⟩, hEq⟩ ↦ ⟨S, hS, hEq ▸ (Finset.mem_filter.mp hu).2⟩,
        fun ⟨S, hS, hw⟩ ↦ ?_⟩
      let u : Fin n := ⟨w.1, (Finset.mem_filter.mp hS).2 w hw⟩
      have huw : Fin.castAdd k u = w := Fin.ext (Fin.val_castAdd k u)
      exact ⟨u, ⟨down S, ⟨S, hS, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw.symm ▸ hw⟩⟩,
        huw⟩
    have hinj_old : Function.Injective (Fin.castAdd k : Fin n → Fin (n + k)) :=
      fun _ _ h ↦ Fin.ext (by simpa [Fin.val_castAdd] using congrArg Fin.val h)
    have hcard_eq : #((ℳ₀.image down).biUnion id) = #(ℳ₀.biUnion id) := by
      rw [← himg_bi, Finset.card_image_of_injective _ hinj_old]
    have hsub_u : ℳ' ⊆ ℳ₀ ∪ ℳ₁ := fun S hS ↦ by
      by_cases hlt : ∀ w ∈ S, w.1 < n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS, hlt⟩)
    have hle_bi : #(ℳ'.biUnion id) ≤ #(ℳ₀.biUnion id) + #(ℳ₁.biUnion id) := by
      calc #(ℳ'.biUnion id) ≤ #((ℳ₀ ∪ ℳ₁).biUnion id) :=
            Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left id hsub_u)
        _ ≤ #(ℳ₀.biUnion id) + #(ℳ₁.biUnion id) := by
            rw [Finset.union_biUnion]; exact Finset.card_union_le _ _
    have hℳ₁_bi : #(ℳ₁.biUnion id) ≤ k * h := by
      rw [hℳ₁_til.card_biUnion, Fintype.card_fin]; exact Nat.mul_le_mul_right h hℳ₁_card
    omega

/-- **Exact attainment of `almostPerfectOrderedTilingConst`**: `almostPerfectOrderedTilingConst H`
itself forces `(1 - η)`-ordered `H`-tilings for every `η > 0` without needing an extra `+ ε` error
term in the minimum degree. -/
theorem almostPerfectOrderedTilingConst_mem {h : ℕ} (H : SimpleGraph (Fin h)) {η : ℝ}
    (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      almostPerfectOrderedTilingConst H * (n : ℝ) ≤ (G.minDegree : ℝ) →
      H.HasPropOrderedTiling G (1 - η) := by
  classical
  set c := almostPerfectOrderedTilingConst H
  rcases le_or_gt 1 c with hc1 | hc1
  · exact (isAlmostPerfectConst_of_one_le H hc1).2 η hη
  · set α : ℝ := η / (2 * ((h : ℝ) + 1))
    have hα_pos : 0 < α := by positivity
    set ε : ℝ := (1 - c) * α / (4 * (1 + α))
    have hε_pos : 0 < ε := div_pos (mul_pos (by linarith) hα_pos) (by positivity)
    obtain ⟨N₁, hN₁⟩ := exists_propOrderedTiling_of_almostPerfectOrderedTilingConst_lt
      (show c < c + ε by linarith) (half_pos hη)
    set N₂ : ℕ := ⌈max (((h : ℝ) + 1) / α) (4 / (3 * (1 - c)))⌉₊
    refine ⟨max (max N₁ N₂) 1, fun n hn G _ hdeg ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnN₂ : (N₂ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hmax_le : max (((h : ℝ) + 1) / α) (4 / (3 * (1 - c))) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans hnN₂
    have hαn_ge : (h : ℝ) + 1 ≤ α * (n : ℝ) := by
      have h1 : ((h : ℝ) + 1) / α ≤ (n : ℝ) := (le_max_left _ _).trans hmax_le
      rwa [div_le_iff₀ hα_pos, mul_comm] at h1
    have hcn_ge : 4 ≤ 3 * (1 - c) * (n : ℝ) := by
      have h2 : 4 / (3 * (1 - c)) ≤ (n : ℝ) := (le_max_right _ _).trans hmax_le
      rwa [div_le_iff₀ (show 0 < 3 * (1 - c) by linarith), mul_comm] at h2
    have hαn_one : 1 ≤ α * (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) h]
    set k : ℕ := ⌈α * (n : ℝ)⌉₊
    have hk_ge : α * (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have hk_lt : (k : ℝ) < α * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
    have hε_nk : ε * ((n : ℝ) + (k : ℝ)) ≤ (1 - c) * (k : ℝ) := by
      have hnk_le : (n : ℝ) + (k : ℝ) ≤ 2 * (1 + α) * (n : ℝ) := by linarith
      have h1 : ε * ((n : ℝ) + (k : ℝ)) ≤ ε * (2 * (1 + α) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hnk_le hε_pos.le
      have h2 : ε * (2 * (1 + α) * (n : ℝ)) = (1 - c) * (α * (n : ℝ)) / 2 := by
        dsimp only [ε]; field_simp [show (4 * (1 + α)) ≠ 0 by positivity]; ring
      have h3 : (1 - c) * (α * (n : ℝ)) ≤ (1 - c) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hk_ge (by linarith)
      have h4 : 0 ≤ (1 - c) * (α * (n : ℝ)) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hε_le_quarter : ε ≤ (1 - c) / 4 := by
      dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    let G' := padUniversalTop G k
    have hdeg_G' : (c + ε) * ((n + k : ℕ) : ℝ) ≤ (G'.minDegree : ℝ) := by
      have hmin_nat := padUniversalTop_minDegree_ge G k hn1
      rcases le_total (G.minDegree + k) (n + k - 1) with hle | hle
      · rw [min_eq_left hle] at hmin_nat
        have hreal : (G.minDegree : ℝ) + (k : ℝ) ≤ (G'.minDegree : ℝ) := by exact_mod_cast hmin_nat
        push_cast; linarith
      · rw [min_eq_right hle] at hmin_nat
        have hreal : ((n + k - 1 : ℕ) : ℝ) ≤ (G'.minDegree : ℝ) := by exact_mod_cast hmin_nat
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hreal
        push_cast
        have hnk_ge : (n : ℝ) ≤ (n : ℝ) + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have h1c : (3 / 4 : ℝ) * (1 - c) ≤ 1 - c - ε := by linarith
        have hprod : 1 ≤ (3 / 4 : ℝ) * (1 - c) * ((n : ℝ) + (k : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left hnk_ge (show 0 ≤ (3 / 4 : ℝ) * (1 - c) by linarith)]
        linarith [mul_le_mul_of_nonneg_right h1c (show 0 ≤ (n : ℝ) + (k : ℝ) by positivity)]
    rcases hasPropOrderedTiling_iff.mp (hN₁ (n + k) (by omega) G' hdeg_G') with ⟨ℳ', hℳ', hcov'⟩
    obtain ⟨ℳ, hℳ, hbi_le⟩ := pullBack_tiling_padUniversalTop hℳ'
    rw [hasPropOrderedTiling_iff]; refine ⟨ℳ, hℳ, ?_⟩
    rw [Fintype.card_fin] at hcov' ⊢
    have hbi_real : (#(ℳ'.biUnion id) : ℝ) ≤ (#(ℳ.biUnion id) : ℝ) + (k : ℝ) * (h : ℝ) := by
      exact_mod_cast hbi_le
    have hkh_bound : (k : ℝ) * (h : ℝ) ≤ (α * (n : ℝ) + 1) * (h : ℝ) :=
      mul_le_mul_of_nonneg_right hk_lt.le (Nat.cast_nonneg h)
    have hα_ident : α * ((h : ℝ) + 1) = η / 2 := by
      dsimp only [α]; field_simp [show ((h : ℝ) + 1) ≠ 0 by positivity]
    have hloss : (α * (n : ℝ) + 1) * (h : ℝ) ≤ (η / 2) * (n : ℝ) := by
      have : (η / 2) * (n : ℝ) = α * (h : ℝ) * (n : ℝ) + α * (n : ℝ) := by
        rw [← hα_ident]; ring
      linarith
    have hcov_lower : (1 - η / 2) * (n : ℝ) ≤ (#(ℳ'.biUnion id) : ℝ) := by
      by_cases hη2 : 1 - η / 2 ≤ 0
      · have hnonneg : (0 : ℝ) ≤ (#(ℳ'.biUnion id) : ℝ) := Nat.cast_nonneg _
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      · push Not at hη2
        have hnk : (n : ℝ) ≤ ((n + k : ℕ) : ℝ) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [mul_le_mul_of_nonneg_left hnk hη2.le]
    linarith
/-- Any constant `c ≥ almostPerfectOrderedTilingConst H` forces `(1 - η)`-ordered `H`-tilings for
all sufficiently large `n`. -/
theorem exists_propOrderedTiling_of_almostPerfectOrderedTilingConst_le {h : ℕ}
    {H : SimpleGraph (Fin h)} {c η : ℝ} (hc : almostPerfectOrderedTilingConst H ≤ c) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      c * (n : ℝ) ≤ (G.minDegree : ℝ) → H.HasPropOrderedTiling G (1 - η) :=
  (isAlmostPerfectConst_mono ⟨almostPerfectOrderedTilingConst_nonneg H,
    fun _ hη' ↦ almostPerfectOrderedTilingConst_mem H hη'⟩ hc).2 η hη
/-- Counterexample rule giving `a < almostPerfectOrderedTilingConst H`. -/
theorem lt_almostPerfectOrderedTilingConst_of_counterexamples {h : ℕ}
    {H : SimpleGraph (Fin h)} {a : ℝ}
    (hce : ∃ η : ℝ, 0 < η ∧ ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        a * (n : ℝ) ≤ (G.minDegree : ℝ) ∧ ¬ H.HasPropOrderedTiling G (1 - η)) :
    a < almostPerfectOrderedTilingConst H := by
  by_contra hle; push Not at hle; obtain ⟨η, hη, hbad⟩ := hce
  obtain ⟨n₀, hn₀⟩ := exists_propOrderedTiling_of_almostPerfectOrderedTilingConst_le hle hη
  obtain ⟨n, hn, G, dG, hdeg, hnot⟩ := hbad n₀
  exact hnot (@hn₀ n hn G dG hdeg)
/-- Counterexamples for every `c' < a` imply `a ≤ almostPerfectOrderedTilingConst H`. -/
theorem le_almostPerfectOrderedTilingConst_of_counterexamples {h : ℕ}
    {H : SimpleGraph (Fin h)} {a : ℝ}
    (hce : ∀ c' : ℝ, c' < a → ∃ η : ℝ, 0 < η ∧ ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        c' * (n : ℝ) ≤ (G.minDegree : ℝ) ∧ ¬ H.HasPropOrderedTiling G (1 - η)) :
    a ≤ almostPerfectOrderedTilingConst H :=
  le_of_forall_lt fun c' hc' ↦ lt_almostPerfectOrderedTilingConst_of_counterexamples (hce c' hc')
/-- Order reversal preserves `almostPerfectOrderedTilingConst`. -/
@[simp] theorem almostPerfectOrderedTilingConst_reverseOrderedGraph {h : ℕ}
    (H : SimpleGraph (Fin h)) :
    almostPerfectOrderedTilingConst (reverseOrderedGraph H) =
      almostPerfectOrderedTilingConst H := by
  classical
  apply le_antisymm
  · refine almostPerfectOrderedTilingConst_le_of_forall
      (almostPerfectOrderedTilingConst_nonneg H) fun η hη ↦ ?_
    obtain ⟨n₀, hn₀⟩ := almostPerfectOrderedTilingConst_mem H hη
    refine ⟨n₀, fun n hn G _ hdeg ↦ ?_⟩
    have hdeg' : almostPerfectOrderedTilingConst H * (n : ℝ) ≤
        ((reverseOrderedGraph G).minDegree : ℝ) := by rwa [minDegree_reverseOrderedGraph G]
    have htil := hn₀ n hn (reverseOrderedGraph G) hdeg'
    simpa only [reverseOrderedGraph_reverseOrderedGraph] using
      hasPropOrderedTiling_reverseOrderedGraph_iff_local.mpr htil
  · refine almostPerfectOrderedTilingConst_le_of_forall
      (almostPerfectOrderedTilingConst_nonneg (reverseOrderedGraph H)) fun η hη ↦ ?_
    obtain ⟨n₀, hn₀⟩ := almostPerfectOrderedTilingConst_mem (reverseOrderedGraph H) hη
    refine ⟨n₀, fun n hn G _ hdeg ↦ ?_⟩
    have hdeg' : almostPerfectOrderedTilingConst (reverseOrderedGraph H) * (n : ℝ) ≤
        ((reverseOrderedGraph G).minDegree : ℝ) := by rwa [minDegree_reverseOrderedGraph G]
    exact hasPropOrderedTiling_reverseOrderedGraph_iff_local.mp
      (hn₀ n hn (reverseOrderedGraph G) hdeg')

end AlmostPerfectOrderedTilingConst

/-! ### 7. Interval-coloring class-size invariants (`T` and `J`, Proposition 13.2) -/

section IntervalClassInvariants

/-- Minimum cardinality of the `i`-th color class across all minimum interval colorings of `H`
(`min_{(H_1 < ⋯ < H_r) ∈ 𝒞} |H_i|`). -/
noncomputable def minClassSizeAt {h : ℕ} (H : SimpleGraph (Fin h))
    (i : Fin H.intervalChromaticNumber) : ℕ :=
  sInf {k : ℕ | ∃ c : Fin h → Fin H.intervalChromaticNumber,
    H.IsMonotoneIntervalColoring c ∧ #(Finset.univ.filter fun u ↦ c u = i) = k}
theorem minClassSizeAt_def {h : ℕ} (H : SimpleGraph (Fin h))
    (i : Fin H.intervalChromaticNumber) : minClassSizeAt H i =
      sInf {k : ℕ | ∃ c : Fin h → Fin H.intervalChromaticNumber,
        H.IsMonotoneIntervalColoring c ∧ #(Finset.univ.filter fun u ↦ c u = i) = k} := rfl
/-- Maximum over color indices `i` of `minClassSizeAt H i`
(`T := max_{1 ≤ i ≤ r} min_{c ∈ 𝒞} |c⁻¹(i)|`). -/
noncomputable def maxMinClassSize {h : ℕ} (H : SimpleGraph (Fin h)) : ℕ :=
  Finset.univ.sup (minClassSizeAt H)
theorem maxMinClassSize_def {h : ℕ} (H : SimpleGraph (Fin h)) :
    maxMinClassSize H = Finset.univ.sup (minClassSizeAt H) := rfl
/-- Maximum cardinality of any color class across all minimum interval colorings of `H`
(`J := max_{1 ≤ i ≤ r} max_{c ∈ 𝒞} |c⁻¹(i)|`). -/
noncomputable def maxMaxClassSize {h : ℕ} (H : SimpleGraph (Fin h)) : ℕ :=
  sSup {k : ℕ | ∃ (c : Fin h → Fin H.intervalChromaticNumber)
    (i : Fin H.intervalChromaticNumber),
    H.IsMonotoneIntervalColoring c ∧ #(Finset.univ.filter fun u ↦ c u = i) = k}
theorem maxMaxClassSize_def {h : ℕ} (H : SimpleGraph (Fin h)) :
    maxMaxClassSize H = sSup {k : ℕ | ∃ (c : Fin h → Fin H.intervalChromaticNumber)
      (i : Fin H.intervalChromaticNumber),
      H.IsMonotoneIntervalColoring c ∧ #(Finset.univ.filter fun u ↦ c u = i) = k} := rfl
/-- Attainment of `minClassSizeAt`: there exists a minimum interval coloring of `H` whose `i`-th
color class has cardinality `minClassSizeAt H i`. -/
theorem exists_isIntervalColoring_card_at_eq_minClassSizeAt {h : ℕ} (H : SimpleGraph (Fin h))
    (i : Fin H.intervalChromaticNumber) :
    ∃ c : Fin h → Fin H.intervalChromaticNumber,
      H.IsMonotoneIntervalColoring c ∧
      #(Finset.univ.filter fun u ↦ c u = i) = minClassSizeAt H i := by
  obtain ⟨c₀, hc₀⟩ := (exists_isMonotoneIntervalColoring_intervalChromaticNumber H)
  exact Nat.sInf_mem (s := {k : ℕ | ∃ c : Fin h → Fin H.intervalChromaticNumber,
    H.IsMonotoneIntervalColoring c ∧ #(Finset.univ.filter fun u ↦ c u = i) = k}) ⟨_, c₀, hc₀, rfl⟩
/-- Every minimum interval coloring of `H` has at least `minClassSizeAt H i` vertices in color
class `i`. -/
theorem minClassSizeAt_le_card_filter {h : ℕ} {H : SimpleGraph (Fin h)}
    {c : Fin h → Fin H.intervalChromaticNumber} (hc : H.IsMonotoneIntervalColoring c)
    (i : Fin H.intervalChromaticNumber) :
    minClassSizeAt H i ≤ #(Finset.univ.filter fun u ↦ c u = i) := Nat.sInf_le ⟨c, hc, rfl⟩
/-- Every color class of a minimum interval coloring is nonempty, so `1 ≤ minClassSizeAt H i`. -/
theorem one_le_minClassSizeAt {h : ℕ} (H : SimpleGraph (Fin h))
    (i : Fin H.intervalChromaticNumber) : 1 ≤ minClassSizeAt H i := by
  obtain ⟨c, hc, hcard⟩ := exists_isIntervalColoring_card_at_eq_minClassSizeAt H i
  rw [← hcard]
  exact Finset.card_pos.mpr
    (nonempty_fiber_of_isMonotoneIntervalColoring_intervalChromaticNumber hc i)
/-- For every color index `i`, `minClassSizeAt H i ≤ maxMinClassSize H`. -/
theorem minClassSizeAt_le_maxMinClassSize {h : ℕ} (H : SimpleGraph (Fin h))
    (i : Fin H.intervalChromaticNumber) : minClassSizeAt H i ≤ maxMinClassSize H :=
  Finset.le_sup (f := minClassSizeAt H) (Finset.mem_univ i)
/-- Attainment of `maxMinClassSize`: when `1 ≤ h`, some color index `i` achieves
`minClassSizeAt H i = maxMinClassSize H`. -/
theorem exists_i_minClassSizeAt_eq {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h)) :
    ∃ i : Fin H.intervalChromaticNumber, minClassSizeAt H i = maxMinClassSize H := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have hr : 1 ≤ H.intervalChromaticNumber := one_le_intervalChromaticNumber H
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    (minClassSizeAt H)
  exact ⟨i, hi.symm⟩
/-- Positivity `1 ≤ maxMinClassSize H` when `1 ≤ h`. -/
theorem one_le_maxMinClassSize {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h)) :
    1 ≤ maxMinClassSize H := by
  obtain ⟨i, hi⟩ := exists_i_minClassSizeAt_eq hh H; exact hi ▸ one_le_minClassSizeAt H i

private lemma bddAbove_maxMaxClassSize_set {h : ℕ} (H : SimpleGraph (Fin h)) :
    BddAbove {k : ℕ | ∃ (c : Fin h → Fin H.intervalChromaticNumber)
      (i : Fin H.intervalChromaticNumber),
      H.IsMonotoneIntervalColoring c ∧ #(Finset.univ.filter fun u ↦ c u = i) = k} :=
  ⟨h, fun _ ⟨_, _, _, hEq⟩ ↦ hEq ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin h)⟩

/-- Every color class of every minimum interval coloring of `H` has cardinality at most
`maxMaxClassSize H`. -/
theorem card_filter_le_maxMaxClassSize {h : ℕ} {H : SimpleGraph (Fin h)}
    {c : Fin h → Fin H.intervalChromaticNumber} (hc : H.IsMonotoneIntervalColoring c)
    (i : Fin H.intervalChromaticNumber) :
    #(Finset.univ.filter fun u ↦ c u = i) ≤ maxMaxClassSize H :=
  le_csSup (bddAbove_maxMaxClassSize_set H) ⟨c, i, hc, rfl⟩
/-- Attainment of `maxMaxClassSize`: when `1 ≤ h`, some minimum interval coloring `c` and color
index `i` achieve `#(filter (c · = i)) = maxMaxClassSize H`. -/
theorem exists_isIntervalColoring_card_eq_maxMaxClassSize {h : ℕ} (hh : 1 ≤ h)
    (H : SimpleGraph (Fin h)) :
    ∃ (c : Fin h → Fin H.intervalChromaticNumber) (i : Fin H.intervalChromaticNumber),
      H.IsMonotoneIntervalColoring c ∧
      #(Finset.univ.filter fun u ↦ c u = i) = maxMaxClassSize H := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have hr : 1 ≤ H.intervalChromaticNumber := one_le_intervalChromaticNumber H
  obtain ⟨c₀, hc₀⟩ := (exists_isMonotoneIntervalColoring_intervalChromaticNumber H)
  exact Nat.sSup_mem (s := {k : ℕ | ∃ (c : Fin h → Fin H.intervalChromaticNumber)
    (i : Fin H.intervalChromaticNumber),
    H.IsMonotoneIntervalColoring c ∧ #(Finset.univ.filter fun u ↦ c u = i) = k})
    ⟨_, c₀, ⟨0, hr⟩, hc₀, rfl⟩ (bddAbove_maxMaxClassSize_set H)
/-- Ordering bound `maxMinClassSize H ≤ maxMaxClassSize H` (`T ≤ J`). -/
theorem maxMinClassSize_le_maxMaxClassSize {h : ℕ} (H : SimpleGraph (Fin h)) :
    maxMinClassSize H ≤ maxMaxClassSize H := by
  rw [maxMinClassSize_def]; refine Finset.sup_le fun i _ ↦ ?_
  obtain ⟨c, hc, hcard⟩ := exists_isIntervalColoring_card_at_eq_minClassSizeAt H i
  exact hcard ▸ card_filter_le_maxMaxClassSize hc i
/-- Upper bound `maxMaxClassSize H ≤ h` (`J ≤ h`). -/
theorem maxMaxClassSize_le_card {h : ℕ} (H : SimpleGraph (Fin h)) : maxMaxClassSize H ≤ h := by
  rw [maxMaxClassSize_def]
  by_cases hne : ({k : ℕ | ∃ (c : Fin h → Fin H.intervalChromaticNumber)
      (i : Fin H.intervalChromaticNumber),
      H.IsMonotoneIntervalColoring c ∧ #(Finset.univ.filter fun u ↦ c u = i) = k}).Nonempty
  · exact csSup_le hne fun _ ⟨_, _, _, hEq⟩ ↦
      hEq ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin h)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le h
/-- Key cardinality inequality relating interval class invariants:
`h ≤ (H.intervalChromaticNumber - 1) * maxMaxClassSize H + maxMinClassSize H` when `1 ≤ h`. -/
theorem card_le_pred_mul_maxMaxClassSize_add_maxMinClassSize {h : ℕ} (hh : 1 ≤ h)
    (H : SimpleGraph (Fin h)) :
    h ≤ (H.intervalChromaticNumber - 1) * maxMaxClassSize H + maxMinClassSize H := by
  obtain ⟨i₀, hi₀⟩ := exists_i_minClassSizeAt_eq hh H
  obtain ⟨c, hc, hc_i₀⟩ := exists_isIntervalColoring_card_at_eq_minClassSizeAt H i₀
  have hsum : ∑ i : Fin H.intervalChromaticNumber, #(Finset.univ.filter fun u ↦ c u = i) = h := by
    have hbi : (Finset.univ : Finset (Fin H.intervalChromaticNumber)).biUnion
        (fun i ↦ Finset.univ.filter fun u : Fin h ↦ c u = i) = Finset.univ := by ext u; simp
    have hdisj : ((Finset.univ : Finset (Fin H.intervalChromaticNumber)) : Set _).PairwiseDisjoint
        (fun i ↦ Finset.univ.filter fun u : Fin h ↦ c u = i) :=
      fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
        hij ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
    rw [← Finset.card_biUnion hdisj, hbi, Finset.card_univ, Fintype.card_fin]
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun i : Fin H.intervalChromaticNumber ↦ #(Finset.univ.filter fun u ↦ c u = i))
    (Finset.mem_univ i₀)).symm
  have herase : ∑ i ∈ Finset.univ.erase i₀, #(Finset.univ.filter fun u ↦ c u = i) ≤
      (H.intervalChromaticNumber - 1) * maxMaxClassSize H := by
    calc ∑ i ∈ Finset.univ.erase i₀, #(Finset.univ.filter fun u ↦ c u = i)
        ≤ ∑ _i ∈ Finset.univ.erase i₀, maxMaxClassSize H :=
          Finset.sum_le_sum fun i _ ↦ card_filter_le_maxMaxClassSize hc i
      _ = (H.intervalChromaticNumber - 1) * maxMaxClassSize H := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
  calc h = #(Finset.univ.filter fun u ↦ c u = i₀) +
        ∑ i ∈ Finset.univ.erase i₀, #(Finset.univ.filter fun u ↦ c u = i) := hsum.symm.trans hsplit
    _ ≤ maxMinClassSize H + (H.intervalChromaticNumber - 1) * maxMaxClassSize H := by
        rw [hc_i₀, hi₀]; exact Nat.add_le_add_left herase _
    _ = (H.intervalChromaticNumber - 1) * maxMaxClassSize H + maxMinClassSize H := add_comm _ _

private lemma strictMono_fin_le {r : ℕ} {g : Fin r → Fin r} (hg : StrictMono g) (j : Fin r) :
    j.1 ≤ (g j).1 := by
  suffices ∀ k (hk : k < r), k ≤ (g ⟨k, hk⟩).1 from by simpa only [Fin.eta] using this j.1 j.isLt
  intro k; induction k with
  | zero => exact fun _ ↦ Nat.zero_le _
  | succ m ih =>
    intro hm
    have hlt : (g ⟨m, by omega⟩).1 < (g ⟨m + 1, hm⟩).1 := hg (Fin.lt_def.mpr (Nat.lt_succ_self m))
    have hprev := ih (by omega); omega

private lemma strictMono_fin_eq_id {r : ℕ} {f : Fin r → Fin r} (hf : StrictMono f)
    (i : Fin r) : f i = i := by
  have h1 : i.1 ≤ (f i).1 := strictMono_fin_le hf i
  have hrev : StrictMono (fun j : Fin r ↦ (f j.rev).rev) :=
    fun a b hab ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))
  have h2 := strictMono_fin_le hrev i.rev
  rw [Fin.rev_rev] at h2; simp only [Fin.val_rev] at h2
  have hi := i.isLt; have hfi := (f i).isLt
  exact Fin.ext (by omega)

private lemma card_filter_orderedCompleteMultipartite {r : ℕ} {sizes : Fin r → ℕ}
    (hpos : ∀ i : Fin r, 0 < sizes i)
    {c : Fin (∑ j, sizes j) → Fin (orderedCompleteMultipartite sizes).intervalChromaticNumber}
    (hc : (orderedCompleteMultipartite sizes).IsMonotoneIntervalColoring c)
    (i : Fin (orderedCompleteMultipartite sizes).intervalChromaticNumber) :
    #(Finset.univ.filter fun u ↦ c u = i) =
      sizes (Fin.cast (intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos) i) := by
  have hr : (orderedCompleteMultipartite sizes).intervalChromaticNumber = r :=
    intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos
  rw [isMonotoneIntervalColoring_iff] at hc
  let c' : Fin (∑ j, sizes j) → Fin r := fun u ↦ Fin.cast hr (c u)
  let rep : Fin r → Fin (∑ j, sizes j) := fun j ↦ intervalSigmaEquiv sizes ⟨j, ⟨0, hpos j⟩⟩
  have hrep_mono : StrictMono (fun j : Fin r ↦ c' (rep j)) := fun a b hab ↦ by
    have hab_lt : rep a < rep b := lt_of_mem_intervalBlock sizes hab
      ((mem_intervalBlock sizes a (rep a)).mpr (intervalPart_intervalSigmaEquiv sizes _))
      ((mem_intervalBlock sizes b (rep b)).mpr (intervalPart_intervalSigmaEquiv sizes _))
    have hadj : (orderedCompleteMultipartite sizes).Adj (rep a) (rep b) := by
      rw [orderedCompleteMultipartite_adj, intervalPart_intervalSigmaEquiv,
        intervalPart_intervalSigmaEquiv]
      exact hab.ne
    have hle : c' (rep a) ≤ c' (rep b) := show (c (rep a)).1 ≤ (c (rep b)).1 from hc.1 hab_lt.le
    exact lt_of_le_of_ne hle fun hEq ↦
      hc.2 hadj (Fin.ext (congrArg (Fin.val : Fin r → ℕ) hEq))
  have huniq : ∀ u, c' u = intervalPart sizes u := fun u ↦ by
    by_contra hne
    have hadj : (orderedCompleteMultipartite sizes).Adj u (rep (c' u)) := by
      rw [orderedCompleteMultipartite_adj, intervalPart_intervalSigmaEquiv]; exact Ne.symm hne
    have hrep_eq : c' (rep (c' u)) = c' u := strictMono_fin_eq_id hrep_mono (c' u)
    exact hc.2 hadj (Fin.ext (congrArg (Fin.val : Fin r → ℕ) hrep_eq.symm))
  have hset : (Finset.univ.filter fun u ↦ c u = i) = intervalBlock sizes (Fin.cast hr i) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_intervalBlock, ← huniq u, c']
    exact ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)⟩
  rw [hset, card_intervalBlock]

/-- Every minimum interval coloring of `orderedCompleteMultipartite sizes` (with positive part
sizes) agrees with `intervalPart sizes`, so `minClassSizeAt` at index `i` equals `sizes i`. -/
theorem minClassSizeAt_orderedCompleteMultipartite {r : ℕ} {sizes : Fin r → ℕ}
    (hpos : ∀ i : Fin r, 0 < sizes i)
    (i : Fin (orderedCompleteMultipartite sizes).intervalChromaticNumber) :
    minClassSizeAt (orderedCompleteMultipartite sizes) i =
      sizes (Fin.cast (intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos) i) := by
  obtain ⟨c₀, hc₀, hcard₀⟩ :=
    exists_isIntervalColoring_card_at_eq_minClassSizeAt (orderedCompleteMultipartite sizes) i
  rw [← hcard₀, card_filter_orderedCompleteMultipartite hpos hc₀ i]
/-- For `orderedCompleteMultipartite sizes` with positive part sizes, `maxMinClassSize` (`T`)
equals `Finset.univ.sup sizes`. -/
theorem maxMinClassSize_orderedCompleteMultipartite {r : ℕ} {sizes : Fin r → ℕ}
    (hpos : ∀ i : Fin r, 0 < sizes i) :
    maxMinClassSize (orderedCompleteMultipartite sizes) = Finset.univ.sup sizes := by
  have hr := intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos
  rw [maxMinClassSize_def]
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    rw [minClassSizeAt_orderedCompleteMultipartite hpos i]
    exact Finset.le_sup (f := sizes) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ ↦ ?_
    let i : Fin (orderedCompleteMultipartite sizes).intervalChromaticNumber := Fin.cast hr.symm j
    have hi := Finset.le_sup (f := minClassSizeAt (orderedCompleteMultipartite sizes))
      (Finset.mem_univ i)
    rwa [minClassSizeAt_orderedCompleteMultipartite hpos i, Fin.cast_cast, Fin.cast_eq_self] at hi
/-- For `orderedCompleteMultipartite sizes` with positive part sizes, `maxMaxClassSize` (`J`)
equals `Finset.univ.sup sizes`. -/
theorem maxMaxClassSize_orderedCompleteMultipartite {r : ℕ} {sizes : Fin r → ℕ}
    (hpos : ∀ i : Fin r, 0 < sizes i) :
    maxMaxClassSize (orderedCompleteMultipartite sizes) = Finset.univ.sup sizes := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have h0 : (orderedCompleteMultipartite sizes).intervalChromaticNumber = 0 :=
      intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos
    rw [maxMaxClassSize_def]
    have hemp : {k : ℕ | ∃ (c : Fin (∑ i : Fin 0, sizes i) →
        Fin (orderedCompleteMultipartite sizes).intervalChromaticNumber)
        (i : Fin (orderedCompleteMultipartite sizes).intervalChromaticNumber),
        (orderedCompleteMultipartite sizes).IsMonotoneIntervalColoring c ∧
        #(Finset.univ.filter fun u ↦ c u = i) = k} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, i, _⟩ ↦ Fin.elim0 (Fin.cast h0 i)
    rw [hemp, csSup_empty]; simp
  · have hh : 1 ≤ ∑ i : Fin r, sizes i := lt_of_lt_of_le (hpos ⟨0, hr0⟩)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hr0⟩ : Fin r)))
    apply le_antisymm
    · obtain ⟨c, i, hc, hcard⟩ := exists_isIntervalColoring_card_eq_maxMaxClassSize hh
        (orderedCompleteMultipartite sizes)
      rw [← hcard, card_filter_orderedCompleteMultipartite hpos hc i]
      exact Finset.le_sup (f := sizes) (Finset.mem_univ _)
    · rw [← maxMinClassSize_orderedCompleteMultipartite hpos]
      exact maxMinClassSize_le_maxMaxClassSize _

end IntervalClassInvariants

/-! ### 8. Concrete witnesses on `pathGraph 2` and `orderedCompleteMultipartite ![1, 2, 1]` -/

section ConcreteWitnesses

private lemma pathGraph_two_adj_zero_one : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]

private lemma intervalChromaticNumber_pathGraph_two :
    (pathGraph 2).intervalChromaticNumber = 2 :=
  le_antisymm ((intervalChromaticNumber_le_card (pathGraph 2)).trans_eq (Fintype.card_fin 2))
    (two_le_intervalChromaticNumber_iff.mpr ⟨0, 1, pathGraph_two_adj_zero_one⟩)

/-- Concrete witness: the ordered tiling threshold of `pathGraph 2` on `2` vertices is `1`. -/
theorem orderedTilingThreshold_pathGraph_two_two :
    orderedTilingThreshold (pathGraph 2) 2 = 1 := by
  apply le_antisymm
  · refine orderedTilingThreshold_le_of_forall fun G _ hk ↦ ?_
    have hdeg0 : 1 ≤ G.degree 0 := hk.trans (G.minDegree_le_degree 0)
    rw [← card_neighborFinset_eq_degree] at hdeg0
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hdeg0
    have hadj0 : G.Adj 0 v := (mem_neighborFinset G 0 v).mp hv
    have hv1 : v = 1 := by
      fin_cases v
      · exact (hadj0.ne rfl).elim
      · rfl
    subst hv1; rw [hasPerfectOrderedTiling_iff]
    refine HasPerfectOrderedTilingOn.of_spansOrderedCopy ?_
    rw [spansOrderedCopy_iff]
    refine ⟨OrderedCopy.ofStrictMono id strictMono_id (fun {a b} hab ↦ ?_), by ext x; simp⟩
    fin_cases a <;> fin_cases b
    · exact (hab.ne rfl).elim
    · exact hadj0
    · exact hadj0.symm
    · exact (hab.ne rfl).elim
  · refine Nat.succ_le_of_lt <|
      lt_orderedTilingThreshold_of_not_hasPerfectOrderedTiling (G := (⊥ : SimpleGraph (Fin 2)))
        (Nat.zero_le _) fun htil ↦ ?_
    obtain ⟨f, -⟩ := hasOrderedCover_iff.mp htil.hasOrderedCover 0
    exact f.map_adj pathGraph_two_adj_zero_one
/-- Concrete witness: the ordered cover threshold of `pathGraph 2` on `2` vertices is `1`. -/
theorem orderedCoverThreshold_pathGraph_two_two :
    orderedCoverThreshold (pathGraph 2) 2 = 1 := by
  apply le_antisymm
  · exact (orderedCoverThreshold_le_orderedTilingThreshold (pathGraph 2) 2).trans_eq
      orderedTilingThreshold_pathGraph_two_two
  · refine Nat.succ_le_of_lt <|
      lt_orderedCoverThreshold_of_not_hasOrderedCover (G := (⊥ : SimpleGraph (Fin 2)))
        (Nat.zero_le _) fun hcov ↦ ?_
    obtain ⟨f, -⟩ := hasOrderedCover_iff.mp hcov 0; exact f.map_adj pathGraph_two_adj_zero_one
/-- Concrete witness: the unordered cover threshold of `pathGraph 2` on `2` vertices is `1`. -/
theorem unorderedCoverThreshold_pathGraph_two_two :
    unorderedCoverThreshold (pathGraph 2) 2 = 1 := by
  apply le_antisymm
  · exact (unorderedCoverThreshold_le_orderedCoverThreshold (pathGraph 2) 2).trans_eq
      orderedCoverThreshold_pathGraph_two_two
  · refine Nat.succ_le_of_lt <|
      lt_unorderedCoverThreshold_of_not_hasGraphCover (G := (⊥ : SimpleGraph (Fin 2)))
        (Nat.zero_le _) fun hcov ↦ ?_
    obtain ⟨f, -⟩ := hcov 0; exact f.toHom.map_adj pathGraph_two_adj_zero_one
/-- Concrete witness: `f(1, P_2) = 1 / 2` for the single-edge ordered path `pathGraph 2`. -/
theorem orderedPropTilingThreshold_pathGraph_two_one :
    orderedPropTilingThreshold (pathGraph 2) 1 = 1 / 2 := by
  have hχ : 2 ≤ (pathGraph 2).intervalChromaticNumber :=
    intervalChromaticNumber_pathGraph_two.symm.le
  have hcr : (pathGraph 2).orderedCriticalChromaticNumber = 2 := by
    apply le_antisymm (by simpa using orderedCriticalChromaticNumber_le_card hχ)
    have hge := orderedCriticalChromaticNumber_ge_add_div hχ
    rw [intervalChromaticNumber_pathGraph_two] at hge; norm_num at hge; exact hge
  rw [orderedPropTilingThreshold_one, hcr]; norm_num
/-- Concrete witness: `maxMaxClassSize (pathGraph 2) = 1` (`J = 1`). -/
theorem maxMaxClassSize_pathGraph_two : maxMaxClassSize (pathGraph 2) = 1 := by
  apply le_antisymm
  · obtain ⟨c, i, hc, hcard⟩ := exists_isIntervalColoring_card_eq_maxMaxClassSize
      (by decide : 1 ≤ 2) (pathGraph 2)
    have hlt2 : #(Finset.univ.filter fun u : Fin 2 ↦ c u = i) < 2 := by
      by_contra hge
      have hge2 : 2 ≤ #(Finset.univ.filter fun u : Fin 2 ↦ c u = i) := Nat.le_of_not_lt hge
      have heq : Finset.univ.filter (fun u : Fin 2 ↦ c u = i) = Finset.univ :=
        Finset.eq_univ_of_card _
          (le_antisymm (Finset.card_le_univ _) (by simpa [Fintype.card_fin] using hge2))
      have h0 : (0 : Fin 2) ∈ Finset.univ.filter (fun u : Fin 2 ↦ c u = i) := by
        rw [heq]; exact Finset.mem_univ 0
      have h1 : (1 : Fin 2) ∈ Finset.univ.filter (fun u : Fin 2 ↦ c u = i) := by
        rw [heq]; exact Finset.mem_univ 1
      exact (isMonotoneIntervalColoring_iff.mp hc).2 pathGraph_two_adj_zero_one
        ((Finset.mem_filter.mp h0).2.trans (Finset.mem_filter.mp h1).2.symm)
    omega
  · exact (one_le_maxMinClassSize (by decide : 1 ≤ 2) (pathGraph 2)).trans
      (maxMinClassSize_le_maxMaxClassSize (pathGraph 2))
/-- Concrete witness: `maxMinClassSize (pathGraph 2) = 1` (`T = 1`). -/
theorem maxMinClassSize_pathGraph_two : maxMinClassSize (pathGraph 2) = 1 :=
  le_antisymm ((maxMinClassSize_le_maxMaxClassSize (pathGraph 2)).trans_eq
    maxMaxClassSize_pathGraph_two) (one_le_maxMinClassSize (by decide : 1 ≤ 2) (pathGraph 2))
/-- Concrete witness: `maxMinClassSize (orderedCompleteMultipartite ![1, 2, 1]) = 2` (`T = 2`). -/
theorem maxMinClassSize_orderedCompleteMultipartite_121 :
    maxMinClassSize (orderedCompleteMultipartite (![1, 2, 1] : Fin 3 → ℕ)) = 2 := by
  rw [maxMinClassSize_orderedCompleteMultipartite (fun i ↦ by fin_cases i <;> decide)]; decide
/-- Concrete witness: `maxMaxClassSize (orderedCompleteMultipartite ![1, 2, 1]) = 2` (`J = 2`). -/
theorem maxMaxClassSize_orderedCompleteMultipartite_121 :
    maxMaxClassSize (orderedCompleteMultipartite (![1, 2, 1] : Fin 3 → ℕ)) = 2 := by
  rw [maxMaxClassSize_orderedCompleteMultipartite (fun i ↦ by fin_cases i <;> decide)]; decide

end ConcreteWitnesses

end Papers.arxiv_2112_02909
