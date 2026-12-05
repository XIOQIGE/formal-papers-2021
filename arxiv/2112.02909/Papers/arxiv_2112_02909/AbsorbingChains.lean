module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Freschi, Andrew Treglown, "Dirac-type results for tilings and coverings in ordered graphs",
arXiv:2112.02909, https://arxiv.org/abs/2112.02909 (Forum of Mathematics, Sigma, 2022,
https://doi.org/10.1017/fms.2022.92). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2112_02909.LocalBarrier
public import Papers.arxiv_2112_02909.Flexibility
public import PaperLib.Combinatorics.OrderedGraph.Bottlegraph
public import PaperLib.Combinatorics.OrderedGraph.Tiling
public import PaperLib.Combinatorics.Regularity.MultipartiteDegree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity Setup and Absorbing Chain Claims
Regularity setup, cluster-chain density estimates, and local-barrier cluster neighborhoods for
Freschi and Treglown (`arXiv:2112.02909`) under standard Lean axioms.
## Main declarations
- `nearlyBalancedIntervals`, `deleteIntraIntervalEdges`,
  `exists_absorbingChain_regularity_constants`, `exists_ordered_regular_partition`,
  `claim1_same_cluster_chains`, `claim2_clique_cluster_chains`, `claim3_all_cluster_chains`,
  `exists_localBarrier_clusters_around_vertex`, `claim4_vertex_to_cluster_chains`.
## Source correspondence
`main.tex` (`arXiv:2112.02909`): `\label{claim1}`–`\label{claim4}`
and `\label{remark1}` (lines 1210–1450).
## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2112_02909

open Finset SimpleGraph

/-! ### 1. Nearly balanced interval partition and intra-interval edge deletion -/

section IntervalPartition

/-- Consecutive nearly balanced `t`-interval partition of `Fin n`. -/
def nearlyBalancedIntervals (n t : ℕ) (i : Fin t) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ i.1 * (n / t) + min i.1 (n % t) ≤ v.1 ∧
    v.1 < (i.1 + 1) * (n / t) + min (i.1 + 1) (n % t)

/-- Definitional expansion of `nearlyBalancedIntervals`. -/
theorem nearlyBalancedIntervals_def (n t : ℕ) (i : Fin t) :
    nearlyBalancedIntervals n t i = Finset.univ.filter fun v : Fin n ↦ i.1 * (n / t) +
      min i.1 (n % t) ≤ v.1 ∧ v.1 < (i.1 + 1) * (n / t) + min (i.1 + 1) (n % t) := rfl

/-- Membership characterization for `nearlyBalancedIntervals`. -/
@[simp, grind =]
theorem mem_nearlyBalancedIntervals (n t : ℕ) (i : Fin t) (v : Fin n) :
    v ∈ nearlyBalancedIntervals n t i ↔ i.1 * (n / t) + min i.1 (n % t) ≤ v.1 ∧
      v.1 < (i.1 + 1) * (n / t) + min (i.1 + 1) (n % t) := by simp [nearlyBalancedIntervals]

/-- Vertices in earlier intervals strictly precede vertices in later intervals. -/
theorem nearlyBalancedIntervals_strictOrd (n t : ℕ) {i j : Fin t} (hij : i < j)
    {u v : Fin n} (hu : u ∈ nearlyBalancedIntervals n t i)
    (hv : v ∈ nearlyBalancedIntervals n t j) : u < v := by
  rw [mem_nearlyBalancedIntervals] at hu hv; have h1 : i.1 + 1 ≤ j.1 := hij
  exact Fin.lt_def.mpr
    (by linarith [hu.2, hv.1, Nat.mul_le_mul_right (n / t) h1, min_le_min_right (n % t) h1])

/-- The intervals `nearlyBalancedIntervals n t` are pairwise disjoint. -/
theorem nearlyBalancedIntervals_pairwiseDisjoint (n t : ℕ) :
    (Set.univ : Set (Fin t)).PairwiseDisjoint (nearlyBalancedIntervals n t) :=
  fun _ _ _ _ hij ↦ disjoint_left.mpr fun x hxi hxj ↦ (lt_or_gt_of_ne hij).elim
    (fun h ↦ lt_irrefl x (nearlyBalancedIntervals_strictOrd n t h hxi hxj))
    (fun h ↦ lt_irrefl x (nearlyBalancedIntervals_strictOrd n t h hxj hxi))

/-- The intervals `nearlyBalancedIntervals n t` cover `Finset.univ` whenever `0 < t`. -/
theorem nearlyBalancedIntervals_biUnion {n t : ℕ} (ht : 0 < t) :
    Finset.univ.biUnion (nearlyBalancedIntervals n t) = Finset.univ := by
  ext v; simp only [mem_biUnion, mem_univ, true_and, iff_true, mem_nearlyBalancedIntervals]
  let S := Finset.univ.filter fun i : Fin t ↦ i.1 * (n / t) + min i.1 (n % t) ≤ v.1
  let i₀ := S.max' ⟨⟨0, ht⟩, by simp [S]⟩
  refine ⟨i₀, (mem_filter.mp (max'_mem S _)).2, ?_⟩; by_contra hge; push Not at hge
  by_cases hlast : i₀.1 + 1 < t
  · exact not_lt_of_ge (le_max' S ⟨i₀.1 + 1, hlast⟩ (mem_filter.mpr ⟨mem_univ _, hge⟩))
      (Fin.lt_def.mpr (Nat.lt_succ_self _))
  · have hi₀_eq : i₀.1 + 1 = t := by have := i₀.isLt; omega
    rw [hi₀_eq, min_eq_right (Nat.mod_lt n ht).le, Nat.div_add_mod n t] at hge; omega

/-- Exact cardinality of each interval in `nearlyBalancedIntervals n t`. -/
theorem card_nearlyBalancedIntervals {n t : ℕ} (i : Fin t) :
    #(nearlyBalancedIntervals n t i) = n / t + if i.1 < n % t then 1 else 0 := by
  let lo := i.1 * (n / t) + min i.1 (n % t); let hi := (i.1 + 1) * (n / t) + min (i.1 + 1) (n % t)
  have hhi_le : hi ≤ n := by
    dsimp only [hi]; linarith [Nat.mul_le_mul_right (n / t) i.isLt,
      (min_le_right _ _ : min (i.1 + 1) (n % t) ≤ n % t), Nat.div_add_mod n t]
  have hEq : (nearlyBalancedIntervals n t i).map ⟨Fin.val, Fin.val_injective⟩ = Ico lo hi := by
    ext m; simp only [mem_map, mem_nearlyBalancedIntervals, Function.Embedding.coeFn_mk, mem_Ico]
    exact ⟨fun ⟨v, hv, hvm⟩ ↦ hvm ▸ hv, fun ⟨h1, h2⟩ ↦ ⟨⟨m, h2.trans_le hhi_le⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [← card_map ⟨Fin.val, Fin.val_injective⟩, hEq, Nat.card_Ico]; dsimp only [lo, hi]
  rw [Nat.succ_mul]; generalize i.1 * (n / t) = e; generalize n / t = q; generalize n % t = rem
  split_ifs with h
  · rw [min_eq_left h.le, min_eq_left h]; omega
  · rw [min_eq_right (not_lt.mp h), min_eq_right ((not_lt.mp h).trans (Nat.le_succ _))]; omega

/-- Any two parts of `nearlyBalancedIntervals n t` differ in size by at most `1`. -/
theorem card_nearlyBalancedIntervals_le_add_one {n t : ℕ} (i j : Fin t) :
    #(nearlyBalancedIntervals n t i) ≤ #(nearlyBalancedIntervals n t j) + 1 := by
  rw [card_nearlyBalancedIntervals i, card_nearlyBalancedIntervals j]; split_ifs <;> omega

/-- Subgraph obtained from `G` by deleting all edges lying inside any set `W i`. -/
def deleteIntraIntervalEdges {n t : ℕ} (G : SimpleGraph (Fin n))
    (W : Fin t → Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ ∀ i : Fin t, ¬ (u ∈ W i ∧ v ∈ W i)
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun i ⟨hv, hu⟩ ↦ h2 i ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

/-- Decidable adjacency for `deleteIntraIntervalEdges`. -/
instance instDecidableRelDeleteIntraIntervalEdgesAdj {n t : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (W : Fin t → Finset (Fin n)) :
    DecidableRel (deleteIntraIntervalEdges G W).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v ∧ ∀ i : Fin t, ¬ (u ∈ W i ∧ v ∈ W i)))

/-- Definitional expansion of `deleteIntraIntervalEdges`. -/
theorem deleteIntraIntervalEdges_def {n t : ℕ} (G : SimpleGraph (Fin n))
    (W : Fin t → Finset (Fin n)) : deleteIntraIntervalEdges G W = SimpleGraph.mk
      (fun u v ↦ G.Adj u v ∧ ∀ i : Fin t, ¬ (u ∈ W i ∧ v ∈ W i))
      ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun i ⟨hv, hu⟩ ↦ h2 i ⟨hu, hv⟩⟩⟩
      ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ := rfl

/-- Adjacency characterization for `deleteIntraIntervalEdges`. -/
@[simp, grind =]
theorem deleteIntraIntervalEdges_adj {n t : ℕ} (G : SimpleGraph (Fin n))
    (W : Fin t → Finset (Fin n)) (u v : Fin n) :
    (deleteIntraIntervalEdges G W).Adj u v ↔
      G.Adj u v ∧ ∀ i : Fin t, ¬ (u ∈ W i ∧ v ∈ W i) := Iff.rfl

/-- `deleteIntraIntervalEdges G W` is a spanning subgraph of `G`. -/
theorem deleteIntraIntervalEdges_le {n t : ℕ} (G : SimpleGraph (Fin n))
    (W : Fin t → Finset (Fin n)) : deleteIntraIntervalEdges G W ≤ G := fun _ _ h ↦ h.1

/-- Each `W i` is an independent set in `deleteIntraIntervalEdges G W`. -/
theorem isIndepSet_deleteIntraIntervalEdges {n t : ℕ} (G : SimpleGraph (Fin n))
    (W : Fin t → Finset (Fin n)) (i : Fin t) :
    (deleteIntraIntervalEdges G W).IsIndepSet (W i : Set (Fin n)) :=
  fun _ hu _ hv _ hadj ↦ hadj.2 i ⟨hu, hv⟩

end IntervalPartition

/-! ### 2. Regularity constants and multipartite degree-form regularity setup -/

section RegularityConstants

/-- Explicit regularity/slicing constant hierarchy `(d, α_s, ε₁, ε₂)` depending only on
`(r, h, η)` and supporting single-shot slicing up to `M := (2 * r * (r - 1) * h + 1) * h`. -/
theorem exists_absorbingChain_regularity_constants (r h : ℕ) (hr : 2 ≤ r) (hrh : r ≤ h)
    {η : ℝ} (hη : 0 < η) :
    ∃ d α_s ε₁ ε₂ : ℝ,
      let η' := min η (1 / 2)
      let M := (2 * r * (r - 1) * h + 1) * h
      0 < d ∧ d ≤ 1 / 16 ∧ 0 < α_s ∧ 2 * α_s ≤ d ^ 2 / 8 ∧ 2 * α_s ≤ (d / 4) * (η' / 100) ∧
      2 * α_s ≤ η' / 100 ∧ 0 < ε₁ ∧ ε₁ ≤ α_s ∧ ε₁ ≤ d / 4 ∧ ε₁ ≤ η' / 100 ∧
      2 * ε₁ + d ≤ η' / 6 ∧ 0 < ε₂ ∧ ε₂ ≤ d / 4 ∧ ε₁ / (d / 2) ≤ ε₂ ∧ ε₁ / (η' / 100) ≤ ε₂ ∧
      2 * ε₂ * (r : ℝ) ≤ d / 4 ∧ 2 * ε₂ * (r : ℝ) ≤ 1 / 4 ∧
      ε₁ / α_s ≤ (d / 4) ^ M / (2 + (M : ℝ)) := by
  set η' : ℝ := min η (1 / 2); set M : ℕ := (2 * r * (r - 1) * h + 1) * h
  have hη'_pos : 0 < η' := lt_min hη (by norm_num); have hη'_half : η' ≤ 1 / 2 := min_le_right _ _
  have hM_pos : 0 < M := Nat.mul_pos (Nat.succ_pos _) (by omega)
  set d : ℝ := η' / 8; set α_s : ℝ := (d / 8) * (η' / 100); set ε₃ : ℝ := (d / 4) ^ M / (2 + M)
  have hpow : (d / 4) ^ M ≤ 1 / 64 := ((pow_le_pow_of_le_one (by positivity)
    (by dsimp [d]; linarith only [hη'_half]) hM_pos).trans_eq (pow_one _)).trans
    (by dsimp [d]; linarith only [hη'_half])
  have hε₃_le1 : ε₃ ≤ 1 := (div_le_self (by positivity)
    (by linarith only [Nat.cast_nonneg (α := ℝ) M])).trans (hpow.trans (by norm_num))
  have hε₃_le_r : (r : ℝ) * ε₃ ≤ 1 / 128 := by
    have h2rM : 2 * r ≤ M := (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))).trans
      ((by rw [← mul_assoc]; exact Nat.le_succ _ : 2 * r * ((r - 1) * h) ≤ _).trans
        (Nat.le_mul_of_pos_right _ (by omega)))
    exact (mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) hpow (by positivity)
      (by exact_mod_cast (by omega : 2 * r ≤ 2 + M) : (2 * (r : ℝ)) ≤ 2 + M))
      (Nat.cast_nonneg _)).trans_eq (by field_simp [show (r : ℝ) ≠ 0 by positivity]; ring)
  set ε₁ : ℝ := α_s * ε₃; set ε₂ : ℝ := ε₁ / (η' / 100); have hd_pos : 0 < d := by positivity
  have hε₂_eq : ε₂ = (d / 8) * ε₃ := by dsimp [ε₂, ε₁, α_s]; field_simp
  have hε₁_le : ε₁ ≤ α_s := mul_le_of_le_one_right (by positivity) hε₃_le1
  have hε₁d_ε₂ : ε₁ / (d / 2) ≤ ε₂ := by
    rw [hε₂_eq, show ε₁ / (d / 2) = (η' / 400) * ε₃ by dsimp [ε₁, α_s]; field_simp; ring]
    exact mul_le_mul_of_nonneg_right (by dsimp [d]; linarith only [hη'_pos]) (by positivity)
  have hε₁_d800 : ε₁ ≤ d / 800 := hε₁_le.trans (by dsimp [α_s]; nlinarith only [hη'_half, hd_pos])
  refine ⟨d, α_s, ε₁, ε₂, hd_pos, by dsimp [d]; linarith only [hη'_half], by positivity,
    by dsimp [α_s, d]; nlinarith only [hη'_pos], by dsimp [α_s]; ring_nf; exact le_rfl,
    by dsimp [α_s, d]; nlinarith only [hη'_half, hη'_pos], by positivity, hε₁_le,
    hε₁_d800.trans (by linarith only [hd_pos]),
    hε₁_le.trans (by dsimp [α_s, d]; nlinarith only [hη'_half, hη'_pos]),
    by dsimp [d] at *; linarith only [hε₁_d800, hη'_pos], by positivity,
    hε₂_eq ▸ (mul_le_of_le_one_right (by positivity) hε₃_le1).trans
      (by dsimp [d]; linarith only [hη'_pos]), hε₁d_ε₂, le_rfl,
    by rw [hε₂_eq]; dsimp [d]; nlinarith only [hε₃_le_r, hη'_pos],
    by rw [hε₂_eq]; dsimp [d]; nlinarith only [hε₃_le_r, hη'_half, hη'_pos],
    by dsimp [ε₁]; rw [mul_div_cancel_left₀ _ (by positivity)]⟩

/-- Multipartite degree-form regularity setup for `nearlyBalancedIntervals n t` and
`deleteIntraIntervalEdges G W` with `t := ⌈6 / min η (1 / 2)⌉₊ ≥ 12`. -/
theorem exists_ordered_regular_partition (r : ℕ) {η d ε₁ : ℝ}
    (hη : 0 < η) (hd : 0 < d) (hd1 : d ≤ 1) (hε₁ : 0 < ε₁) (hε₁_half : ε₁ ≤ 1 / 2)
    (h2εd : 2 * ε₁ + d ≤ min η (1 / 2) / 6) :
    let η' := min η (1 / 2)
    let t := ⌈6 / η'⌉₊
    ∃ L₀ n₀ : ℕ, 1 ≤ L₀ ∧ 12 ≤ t ∧ 6 / η' ≤ (t : ℝ) ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (1 - 1 / ((r : ℝ) - 1) + η) * (n : ℝ) ≤ (G.minDegree : ℝ) →
        let W := nearlyBalancedIntervals n t
        let Gp := deleteIntraIntervalEdges G W
        (1 - 1 / ((r : ℝ) - 1) + η' / 2) * (n : ℝ) ≤ (Gp.minDegree : ℝ) ∧
        ∃ (ℓ m : ℕ) (W0 : Fin t → Finset (Fin n)) (C : Fin t → Fin ℓ → Finset (Fin n))
          (G'' : SimpleGraph (Fin n)) (_ : DecidableRel G''.Adj),
          1 ≤ ℓ ∧ ℓ ≤ L₀ ∧ 0 < m ∧
          (1 / (2 * (t : ℝ) * (L₀ : ℝ))) * (n : ℝ) ≤ (m : ℝ) ∧ G'' ≤ Gp ∧
          (∀ i : Fin t, Disjoint (W0 i) (Finset.univ.biUnion (C i))) ∧
          (∀ i : Fin t, (Set.univ : Set (Fin ℓ)).PairwiseDisjoint (C i)) ∧
          (∀ i : Fin t, W0 i ∪ Finset.univ.biUnion (C i) = W i) ∧
          (∀ i : Fin t, (#(W0 i) : ℝ) ≤ ε₁ * (n : ℝ) / (t : ℝ)) ∧
          (∀ i : Fin t, ∀ j : Fin ℓ, #(C i j) = m) ∧
          (∀ x : Fin n, (Gp.degree x : ℝ) - (d + ε₁) * (n : ℝ) ≤ (G''.degree x : ℝ)) ∧
          (∀ i i' : Fin t, ∀ j j' : Fin ℓ,
            (G''.IsUniform ε₁ (C i j) (C i' j') ∧ d ≤ (G''.edgeDensity (C i j) (C i' j') : ℝ)) ∨
            (∀ u ∈ C i j, ∀ v ∈ C i' j', ¬ G''.Adj u v)) ∧
          (∀ [DecidableRel (G''.multipartiteReducedGraph C ε₁ d).Adj],
            (1 - 1 / ((r : ℝ) - 1) + η' / 3) * (Fintype.card (Fin t × Fin ℓ) : ℝ) ≤
              ((G''.multipartiteReducedGraph C ε₁ d).minDegree : ℝ)) := by
  set η' : ℝ := min η (1 / 2); set t : ℕ := ⌈6 / η'⌉₊
  have hη'_pos : 0 < η' := lt_min hη (by norm_num); have hη'_half : η' ≤ 1 / 2 := min_le_right _ _
  have ht_ge_real : 6 / η' ≤ (t : ℝ) := Nat.le_ceil _
  have ht12 : 12 ≤ t := by exact_mod_cast
    (by rw [le_div_iff₀ hη'_pos]; nlinarith only [hη'_half] : (12 : ℝ) ≤ 6 / η').trans ht_ge_real
  have ht_pos : 0 < t := by omega
  obtain ⟨L₀, hreg⟩ := multipartite_regularity_degree_form t (by omega) hε₁ 1
  have hL₀1 : 1 ≤ L₀ := by_contra fun hlt ↦ by
    obtain ⟨_, _, _, _, _, _, h1, h2, _⟩ := hreg hd hd1 (⊥ : SimpleGraph (Fin t)) (fun i ↦ {i})
      (by simp; omega) (fun _ _ _ _ h ↦ by simp [h]) (by ext; simp) (fun _ _ ↦ by simp)
      fun _ _ _ _ _ _ h ↦ h
    omega
  refine ⟨L₀, max L₀ ⌈12 / η'⌉₊, hL₀1, ht12, ht_ge_real, fun n hn G _ hdegG ↦ ?_⟩
  set W := nearlyBalancedIntervals n t; set Gp := deleteIntraIntervalEdges G W
  have hW_disj := nearlyBalancedIntervals_pairwiseDisjoint n t
  have hW_union := nearlyBalancedIntervals_biUnion (n := n) ht_pos
  have hGp_minDeg : (1 - 1 / ((r : ℝ) - 1) + η' / 2) * (n : ℝ) ≤ (Gp.minDegree : ℝ) := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    obtain ⟨x, hx⟩ := Gp.exists_minimal_degree_vertex; rw [hx]
    obtain ⟨ix, -, hix⟩ := mem_biUnion.mp (hW_union.symm ▸ mem_univ x)
    have hcov : G.neighborFinset x ⊆ Gp.neighborFinset x ∪ W ix := fun y hy ↦
      by_cases (fun (hyW : y ∈ W ix) ↦ mem_union_right _ hyW) fun hyW ↦ mem_union_left _
        ((Gp.mem_neighborFinset x y).mpr ⟨(G.mem_neighborFinset x y).mp hy, fun i ⟨hxi, hyi⟩ ↦
          hyW ((by_contra fun hne ↦ Finset.disjoint_left.mp (hW_disj (Set.mem_univ i)
            (Set.mem_univ ix) hne) hxi hix : i = ix) ▸ hyi)⟩)
    have hdeg_ge : (G.degree x : ℝ) ≤ (Gp.degree x : ℝ) + (#(W ix) : ℝ) := by
      rw [← G.card_neighborFinset_eq_degree, ← Gp.card_neighborFinset_eq_degree]
      exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)
    have h1_le : (1 : ℝ) ≤ (η' / 12) * (n : ℝ) := by
      linarith only [(div_le_iff₀ hη'_pos).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))]
    have hdiv : ((n / t : ℕ) : ℝ) ≤ (η' / 6) * (n : ℝ) := le_of_mul_le_mul_right
      ((by exact_mod_cast Nat.div_mul_le_self n t : ((n / t : ℕ) : ℝ) * t ≤ n).trans (by
        nlinarith only [(div_le_iff₀ hη'_pos).mp ht_ge_real, Nat.cast_nonneg (α := ℝ) n]))
      (by positivity)
    have hWix_le : (#(W ix) : ℝ) ≤ (η' / 4) * (n : ℝ) := by
      rw [card_nearlyBalancedIntervals ix]; split_ifs <;> push_cast <;> linarith only [h1_le, hdiv]
    have hGx : (1 - 1 / ((r : ℝ) - 1) + η') * (n : ℝ) ≤ (G.degree x : ℝ) :=
      ((mul_le_mul_of_nonneg_right (by linarith only [min_le_left η (1 / 2)])
        (Nat.cast_nonneg n)).trans hdegG).trans (Nat.cast_le.mpr (G.minDegree_le_degree x))
    linarith only [hdeg_ge, hWix_le, hGx, min_le_left η (1 / 2)]
  obtain ⟨ℓ, m, W0, C, G'', instG'', hℓ1, hℓL₀, hm_pos, hG''_le, hW0_disj, hC_disj, hW0_union,
    hW0_card, hC_card, hdeg_G'', hreg_pairs⟩ :=
    hreg hd hd1 Gp W (by simpa using (le_max_left _ _).trans hn) hW_disj hW_union
      card_nearlyBalancedIntervals_le_add_one (isIndepSet_deleteIntraIntervalEdges G W)
  have hm_lb : (1 / (2 * (t : ℝ) * (L₀ : ℝ))) * (n : ℝ) ≤ (m : ℝ) := by
    have hsumW : (t : ℝ) * (ℓ : ℝ) * (m : ℝ) + ∑ i : Fin t, (#(W0 i) : ℝ) = (n : ℝ) := by
      have h1 := congrArg Finset.card hW_union
      rw [card_biUnion (by simpa [coe_univ] using hW_disj), card_univ, Fintype.card_fin] at h1
      have h2 : ∑ i : Fin t, (#(W0 i) + ℓ * m) = n := (sum_congr rfl fun i _ ↦ by
        rw [← show W0 i ∪ _ = nearlyBalancedIntervals n t i from hW0_union i,
          card_union_of_disjoint (hW0_disj i), card_biUnion (by simpa [coe_univ] using hC_disj i)]
        simp [hC_card i]).symm.trans h1
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
      exact_mod_cast (by linarith only [h2] : t * ℓ * m + ∑ i : Fin t, #(W0 i) = n)
    have hW0_sum : ∑ i : Fin t, (#(W0 i) : ℝ) ≤ ε₁ * (n : ℝ) := (sum_le_sum fun i _ ↦ by
      simpa using hW0_card i).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ht_pos.ne')])
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith only [hsumW, hW0_sum, (by gcongr : (t : ℝ) * (ℓ : ℝ) * m ≤ t * L₀ * m),
      mul_le_mul_of_nonneg_right hε₁_half (Nat.cast_nonneg n)]
  refine ⟨hGp_minDeg, ℓ, m, W0, C, G'', instG'', hℓ1, hℓL₀, hm_pos, hm_lb, hG''_le, hW0_disj,
    hC_disj, hW0_union, fun i ↦ by simpa using hW0_card i, hC_card,
    fun x ↦ by simpa using hdeg_G'' x, hreg_pairs,
    fun [DecidableRel (G''.multipartiteReducedGraph C ε₁ d).Adj] ↦ ?_⟩
  have hCW : ∀ i j, C i j ⊆ W i := fun i j ↦
    (subset_biUnion_of_mem (C i) (mem_univ j)).trans (subset_union_right.trans (hW0_union i).subset)
  have hminR := minDegree_multipartiteReducedGraph_ge Gp G'' W W0 C hm_pos hW_disj hW_union
    hC_disj hW0_union hW0_card hC_card (fun i j _ hu _ hv hne hadj ↦
      isIndepSet_deleteIntraIntervalEdges G W i (hCW i j hu) (hCW i j hv) hne (hG''_le hadj))
    hdeg_G'' hreg_pairs (by simpa using hGp_minDeg)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_right (by linarith only [h2εd] : 1 - 1 / ((r : ℝ) - 1) + η' / 3 ≤
    1 - 1 / ((r : ℝ) - 1) + η' / 2 - 2 * ε₁ - d) (Nat.cast_nonneg _)).trans
    (by simpa [Nat.cast_mul] using hminR)

end RegularityConstants

/-! ### 3. Private helpers: degree filtering, single-shot Key Lemma, cliques, and tiling -/

section ChainHelpers

private lemma m_bounds_of_ge {n m M : ℕ} {α_s eps0 m_ratio extra : ℝ}
    (hα : 0 < α_s) (heps : 0 < eps0) (hm_ratio : 0 < m_ratio) (hm_lb : m_ratio * (n : ℝ) ≤ (m : ℝ))
    (hn : ⌈max 4 (max (1 / α_s) (max extra (M / (eps0 * α_s)))) / m_ratio⌉₊ ≤ n) :
    4 ≤ m ∧ 1 ≤ α_s * (m : ℝ) ∧ extra ≤ (m : ℝ) ∧ (M : ℝ) ≤ eps0 * α_s * (m : ℝ) := by
  have hm_le : max 4 (max (1 / α_s) (max extra (M / (eps0 * α_s)))) ≤ (m : ℝ) :=
    (mul_comm (n : ℝ) m_ratio ▸
      (div_le_iff₀ hm_ratio).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))).trans hm_lb
  exact ⟨by exact_mod_cast (le_max_left (4 : ℝ) _).trans hm_le,
    (div_le_iff₀' hα).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hm_le),
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm_le,
    (div_le_iff₀' (mul_pos heps hα)).mp
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm_le)⟩

private lemma inter_card_ratio_ge {α : Type*} [DecidableEq α] {m n : ℕ} {c₁ c₂ r₀ m_ratio : ℝ}
    (hr₀ : 0 ≤ r₀) (hm_lb : m_ratio * (n : ℝ) ≤ (m : ℝ)) {Q C C' : Finset α}
    (hQ : #Q = m) (hCQ : C ⊆ Q) (hC'Q : C' ⊆ Q) (hC : c₁ * (m : ℝ) ≤ (#C : ℝ))
    (hC' : c₂ * (m : ℝ) ≤ (#C' : ℝ)) (hc : r₀ ≤ c₁ + c₂ - 1) :
    (r₀ * m_ratio) * (n : ℝ) ≤ (#(C ∩ C') : ℝ) := by
  have hu : (#(C ∪ C') : ℝ) ≤ (m : ℝ) :=
    hQ ▸ by exact_mod_cast card_le_card (union_subset hCQ hC'Q)
  have hadd : (#(C ∪ C') : ℝ) + (#(C ∩ C') : ℝ) = (#C : ℝ) + (#C' : ℝ) := by
    exact_mod_cast card_union_add_card_inter C C'
  nlinarith only [hm_lb, hr₀, show r₀ * (m : ℝ) ≤ (#(C ∩ C') : ℝ) by
    linarith only [hadd, hu, hC, hC', mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) m)]]

private lemma not_mem_of_strictOrd_ne {r n : ℕ} {Q : Fin r → Finset (Fin n)}
    (hord : ∀ a b : Fin r, a < b → ∀ u ∈ Q a, ∀ v ∈ Q b, u < v)
    {a b : Fin r} (hab : a ≠ b) {x : Fin n} (hxa : x ∈ Q a) : x ∉ Q b := fun hxb ↦
  (lt_or_gt_of_ne hab).elim (fun h ↦ lt_irrefl x (hord a b h x hxa x hxb))
    (fun h ↦ lt_irrefl x (hord b a h x hxb x hxa))

private lemma sum_compl_degree_le {V : Type*} [Fintype V] (R : SimpleGraph V) [DecidableRel R.Adj]
    {inv_r δ : ℝ} (hR : (1 - inv_r + δ) * (Fintype.card V : ℝ) ≤ (R.minDegree : ℝ)) (Q : Finset V) :
    ∑ u ∈ Q, ((Fintype.card V - R.degree u : ℕ) : ℝ) ≤
      (#Q : ℝ) * ((inv_r - δ) * (Fintype.card V : ℝ)) :=
  (sum_le_sum fun u _ ↦ show ((Fintype.card V - R.degree u : ℕ) : ℝ) ≤
      (inv_r - δ) * (Fintype.card V : ℝ) by
    rw [Nat.cast_sub (R.degree_lt_card_verts u).le]
    linarith only [hR.trans (Nat.cast_le.mpr (R.minDegree_le_degree u))]).trans_eq
    (by rw [sum_const, nsmul_eq_mul])

private lemma card_filter_forall_degree_ge_of_isUniform {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {ε d : ℝ} (hε : 0 < ε) (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (P : Finset V) (B : Fin r → Finset V) (j : Fin r) (hP_ne : P.Nonempty)
    (hB_ne : ∀ a ≠ j, (B a).Nonempty)
    (hPB_reg : ∀ a ≠ j, G'.IsUniform ε P (B a) ∧ d ≤ (G'.edgeDensity P (B a) : ℝ)) :
    (1 - (r : ℝ) * ε) * (#P : ℝ) ≤ (#(P.filter fun y ↦ ∀ a : Fin r, a ≠ j →
        (d - ε) * (#(B a) : ℝ) ≤ (#(G'.neighborFinset y ∩ B a) : ℝ)) : ℝ) := by
  let Bad a := P.filter fun y ↦ (#(G'.neighborFinset y ∩ B a) : ℝ) < (d - ε) * (#(B a) : ℝ)
  let Good := P.filter fun y ↦
    ∀ a ≠ j, (d - ε) * (#(B a) : ℝ) ≤ (#(G'.neighborFinset y ∩ B a) : ℝ)
  have hsub : P \ (Finset.univ.erase j).biUnion Bad ⊆ Good := fun y hy ↦ mem_filter.mpr
    ⟨(mem_sdiff.mp hy).1, fun a haj ↦ not_lt.mp fun hlt ↦ (mem_sdiff.mp hy).2 (mem_biUnion.mpr
      ⟨a, mem_erase.mpr ⟨haj, mem_univ _⟩, mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hlt⟩⟩)⟩
  have hbad : (#((Finset.univ.erase j).biUnion Bad) : ℝ) ≤ (r : ℝ) * ε * (#P : ℝ) := by
    have h2 : ∑ a ∈ Finset.univ.erase j, (#(Bad a) : ℝ) ≤
        (#(Finset.univ.erase j) : ℝ) * (ε * (#P : ℝ)) :=
      (sum_le_sum fun a ha ↦ (card_filter_degree_lt_lt_of_isUniform
        (hPB_reg a (mem_erase.mp ha).1).1 (hPB_reg a (mem_erase.mp ha).1).2 hP_ne
        (hB_ne a (mem_erase.mp ha).1)).le).trans_eq (by rw [sum_const, nsmul_eq_mul])
    have hc : (#(Finset.univ.erase j) : ℝ) ≤ r := by
      exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin r)
    exact (by exact_mod_cast card_biUnion_le : (#((Finset.univ.erase j).biUnion Bad) : ℝ) ≤ _).trans
      (h2.trans (by rw [mul_assoc (r : ℝ)]; exact mul_le_mul_of_nonneg_right hc (by positivity)))
  have := le_card_sdiff ((Finset.univ.erase j).biUnion Bad) P; have := card_le_card hsub
  linarith only [hbad, show (#P : ℝ) ≤ (#Good : ℝ) + (#((Finset.univ.erase j).biUnion Bad) : ℝ) by
    exact_mod_cast (by omega : #P ≤ #Good + #((Finset.univ.erase j).biUnion Bad))]

private lemma hasPerfectOrderedTilingOn_of_spansOrderedCopy_tiling {h N n : ℕ}
    {H : SimpleGraph (Fin h)} {F : SimpleGraph (Fin N)} {G : SimpleGraph (Fin n)}
    {U : Finset (Fin n)} (hF_til : H.HasPerfectOrderedTiling F)
    (hF_span : F.SpansOrderedCopy G (U : Set (Fin n))) : H.HasPerfectOrderedTilingOn G U := by
  obtain ⟨ℳ, hℳ, hℳu⟩ := hF_til; obtain ⟨g, hg⟩ := hF_span
  refine ⟨ℳ.image (Finset.image g), ⟨fun _ hS' _ hT' hne ↦ ?_, fun _ hS' ↦ ?_⟩, ?_⟩
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hS'; obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
    exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
      let ⟨_, ha, h1e⟩ := Finset.mem_image.mp h1; let ⟨_, hb, h2e⟩ := Finset.mem_image.mp h2
      Finset.disjoint_left.mp (hℳ.1 hS hT fun h ↦ hne (by subst h; rfl)) ha
        (g.injective (h2e.trans h1e.symm) ▸ hb)
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hS'; obtain ⟨f, hf⟩ := hℳ.2 S hS
    refine ⟨g.comp f, ?_⟩; ext v; simp only [Set.mem_range, coe_image, Set.mem_image, mem_coe]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨f w, mem_coe.mp (hf ▸ Set.mem_range_self w), hw⟩, fun ⟨x, hx, hgx⟩ ↦
      let ⟨w, hw⟩ := Set.mem_range.mp (hf ▸ mem_coe.mpr hx); ⟨w, (congrArg g hw).trans hgx⟩⟩
  · ext v; simp only [mem_biUnion, Finset.mem_image, id_eq]
    refine ⟨fun ⟨_, ⟨S, _, rfl⟩, hv⟩ ↦ let ⟨u, _, hu⟩ := Finset.mem_image.mp hv
        mem_coe.mp (hg ▸ hu ▸ Set.mem_range_self u), fun hv ↦ ?_⟩
    obtain ⟨u, rfl⟩ := Set.mem_range.mp (hg ▸ mem_coe.mpr hv)
    obtain ⟨S, hS, huS⟩ := mem_biUnion.mp (hℳu.symm ▸ mem_univ u)
    exact ⟨S.image g, ⟨S, hS, rfl⟩, Finset.mem_image.mpr ⟨u, huS, rfl⟩⟩

private lemma spansOrderedCopy_orderedCompleteMultipartite_of_sets {r n : ℕ}
    (G : SimpleGraph (Fin n)) (sizes : Fin r → ℕ) (B : Fin r → Finset (Fin n))
    (hcard : ∀ j, #(B j) = sizes j) (hord : ∀ i j, i < j → ∀ u ∈ B i, ∀ v ∈ B j, u < v)
    (hadj : ∀ i j, i ≠ j → ∀ u ∈ B i, ∀ v ∈ B j, G.Adj u v) :
    (orderedCompleteMultipartite sizes).SpansOrderedCopy G
      ((Finset.univ.biUnion B : Finset (Fin n)) : Set (Fin n)) := by
  let emb : Fin (∑ j : Fin r, sizes j) → Fin n := fun w ↦
    let p := (intervalSigmaEquiv sizes).symm w; (B p.1).orderEmbOfFin (hcard p.1) p.2
  have hemb_mem : ∀ w, emb w ∈ B (intervalPart sizes w) :=
    fun w ↦ orderEmbOfFin_mem (B (intervalPart sizes w)) (hcard _) _
  have hemb_mono : StrictMono emb := fun u v huv ↦ by
    rcases eq_or_lt_of_le (monotone_intervalPart sizes huv.le) with hEq | hlt
    · have hpu := (intervalPart_eq_iff sizes u (intervalPart sizes u)).mp rfl
      have hpv := (intervalPart_eq_iff sizes v (intervalPart sizes v)).mp rfl
      have hcast : ∀ {i j : Fin r} (hij : i = j) (a : Fin (sizes i)), (B i).orderEmbOfFin
          (hcard i) a = (B j).orderEmbOfFin (hcard j) ⟨a.1, hij ▸ a.isLt⟩ :=
        fun h _ ↦ by subst h; rfl
      dsimp only [emb]; rw [hcast (by simpa using hEq) ((intervalSigmaEquiv sizes).symm u).2]
      refine ((B _).orderEmbOfFin (hcard _)).strictMono (Fin.lt_def.mpr ?_)
      change u.1 - intervalPrefixSum sizes (intervalPart sizes u) <
        v.1 - intervalPrefixSum sizes (intervalPart sizes v)
      have : u.1 < v.1 := huv; rw [hEq] at hpu ⊢; omega
    · exact hord _ _ hlt (emb u) (hemb_mem u) (emb v) (hemb_mem v)
  refine ⟨OrderedCopy.ofStrictMono emb hemb_mono fun {u v} h ↦ hadj _ _
    ((orderedCompleteMultipartite_adj sizes).mp h) (emb u) (hemb_mem u) (emb v) (hemb_mem v), ?_⟩
  ext x; simp only [Set.mem_range, mem_coe, mem_biUnion, mem_univ, true_and,
    OrderedCopy.ofStrictMono_apply]
  refine ⟨fun ⟨w, hwx⟩ ↦ hwx ▸ ⟨intervalPart sizes w, hemb_mem w⟩, fun ⟨j, hxj⟩ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Set.mem_range.mp
    ((range_orderEmbOfFin (B j) (hcard j)).symm ▸ mem_coe.mpr hxj)
  exact ⟨intervalSigmaEquiv sizes ⟨j, a⟩, by dsimp only [emb]; rw [Equiv.symm_apply_apply]⟩

private lemma exists_clique_extend {V : Type*} [Fintype V] (R : SimpleGraph V) [DecidableRel R.Adj]
    {inv_r δ : ℝ} (hR : (1 - inv_r + δ) * (Fintype.card V : ℝ) ≤ (R.minDegree : ℝ))
    {S Q₀ : Finset V} (hQ₀S : Q₀ ⊆ S) (hQ₀cl : R.IsClique (Q₀ : Set V)) (k : ℕ) (hk0 : #Q₀ ≤ k)
    (hroom : ∀ m < k, (m : ℝ) * ((inv_r - δ) * (Fintype.card V : ℝ)) < (#S : ℝ)) :
    ∃ Q : Finset V, Q₀ ⊆ Q ∧ Q ⊆ S ∧ #Q = k ∧ R.IsClique (Q : Set V) := by
  classical
  induction k with
  | zero => exact ⟨Q₀, Subset.rfl, hQ₀S, by omega, hQ₀cl⟩
  | succ k ih =>
    by_cases hEq : #Q₀ = k + 1
    · exact ⟨Q₀, Subset.rfl, hQ₀S, hEq, hQ₀cl⟩
    · obtain ⟨Q, hQ₀Q, hQS, hQc, hQcl⟩ := ih (by omega) fun m hm ↦ hroom m (Nat.lt_succ_of_lt hm)
      let avail := S.filter fun v ↦ ∀ u ∈ Q, R.Adj u v
      have hmiss : S \ avail ⊆ Q.biUnion fun u ↦ (R.neighborFinset u)ᶜ := fun v hv ↦
        let ⟨u, hnu⟩ := not_forall.mp fun h ↦
          (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, h⟩)
        let ⟨huQ, hna⟩ := not_imp.mp hnu
        mem_biUnion.mpr ⟨u, huQ, mem_compl.mpr fun h ↦ hna ((R.mem_neighborFinset u v).mp h)⟩
      have hmiss_sum : (#(S \ avail) : ℝ) ≤ ∑ u ∈ Q, ((Fintype.card V - R.degree u : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hmiss).trans (card_biUnion_le.trans (sum_le_sum fun u _ ↦ by
          rw [card_compl, R.card_neighborFinset_eq_degree]))
      have hsplit : (#avail : ℝ) + (#(S \ avail) : ℝ) = (#S : ℝ) := by
        exact_mod_cast (add_comm (#avail) _ ▸ card_sdiff_add_card_eq_card (filter_subset _ S))
      have hpos : (0 : ℝ) < (#avail : ℝ) := by
        linarith only [hsplit, hmiss_sum.trans (hQc ▸ sum_compl_degree_le R hR Q),
          hroom k (Nat.lt_succ_self k)]
      obtain ⟨v, hv⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
      exact ⟨insert v Q, hQ₀Q.trans (subset_insert _ _), insert_subset_iff.mpr
        ⟨(mem_filter.mp hv).1, hQS⟩, by rw [card_insert_of_notMem fun hm ↦ R.loopless.irrefl v
          ((mem_filter.mp hv).2 v hm), hQc],
        coe_insert v Q ▸ hQcl.insert fun u hu _ ↦ ((mem_filter.mp hv).2 u hu).symm⟩

private lemma exists_sorted_clique_of_ne_fst {t ℓ k : ℕ} {R : SimpleGraph (Fin t × Fin ℓ)}
    (hne_fst : ∀ p q, R.Adj p q → p.1 ≠ q.1)
    {Q : Finset (Fin t × Fin ℓ)} (hQc : #Q = k) (hQcl : R.IsClique (Q : Set (Fin t × Fin ℓ))) :
    ∃ f : Fin k → Fin t × Fin ℓ, (∀ a, f a ∈ Q) ∧ (∀ p ∈ Q, ∃ a, f a = p) ∧
      (∀ a b, a < b → (f a).1 < (f b).1) ∧ (∀ a b, a ≠ b → R.Adj (f a) (f b)) := by
  classical
  have hinj : Set.InjOn Prod.fst (Q : Set (Fin t × Fin ℓ)) := fun p hp q hq heq ↦
    by_contra fun hne ↦ hne_fst p q (hQcl hp hq hne) heq
  let S : Finset (Fin t) := Q.image Prod.fst
  have hSc : #S = k := (card_image_of_injOn hinj).trans hQc
  let e : Fin k ↪o Fin t := S.orderEmbOfFin hSc
  choose f hfQ hf1 using fun a : Fin k ↦ mem_image.mp (orderEmbOfFin_mem S hSc a)
  refine ⟨f, hfQ, fun p hp ↦ ?_, fun a b hab ↦ by rw [hf1 a, hf1 b]; exact e.strictMono hab,
    fun a b hab ↦ hQcl (hfQ a) (hfQ b) fun heq ↦ hab (e.injective (by rw [← hf1 a, ← hf1 b, heq]))⟩
  obtain ⟨a, _, ha⟩ := mem_image.mp (by
    rw [image_orderEmbOfFin_univ S hSc]; exact mem_image_of_mem Prod.fst hp)
  exact ⟨a, hinj (hfQ a) hp ((hf1 a).trans ha)⟩

private lemma exists_common_neighbor_of_minDegree_gt_half {V : Type*} [Fintype V]
    (R : SimpleGraph V) [DecidableRel R.Adj]
    (hR : (Fintype.card V : ℝ) / 2 < (R.minDegree : ℝ)) (p q : V) :
    ∃ u : V, R.Adj p u ∧ R.Adj q u := by
  classical
  have hdeg : ∀ v, (Fintype.card V : ℝ) / 2 < (#(R.neighborFinset v) : ℝ) := fun v ↦
    (R.card_neighborFinset_eq_degree v).symm ▸
      hR.trans_le (Nat.cast_le.mpr (R.minDegree_le_degree v))
  obtain ⟨u, hu⟩ := card_pos.mp (Nat.cast_pos.mp (by
    linarith only [show (#(R.neighborFinset p ∪ R.neighborFinset q) : ℝ) +
        (#(R.neighborFinset p ∩ R.neighborFinset q) : ℝ) = (#(R.neighborFinset p) : ℝ) +
        (#(R.neighborFinset q) : ℝ) from by exact_mod_cast card_union_add_card_inter _ _,
      show (#(R.neighborFinset p ∪ R.neighborFinset q) : ℝ) ≤ (Fintype.card V : ℝ) from by
        exact_mod_cast card_le_univ _, hdeg p, hdeg q] :
      (0 : ℝ) < (#(R.neighborFinset p ∩ R.neighborFinset q) : ℝ)))
  exact ⟨u, (R.mem_neighborFinset p u).mp (mem_inter.mp hu).1,
    (R.mem_neighborFinset q u).mp (mem_inter.mp hu).2⟩

private lemma card_filter_A_ge {n r m : ℕ} {ε₁ d : ℝ} (hε₁ : 0 < ε₁) (hm : 0 < m)
    (G'' : SimpleGraph (Fin n)) [DecidableRel G''.Adj] (T : Fin r → Finset (Fin n))
    (hT_card : ∀ a, #(T a) = m)
    (hT_reg : ∀ a b, a ≠ b → G''.IsUniform ε₁ (T a) (T b) ∧ d ≤ (G''.edgeDensity (T a) (T b) : ℝ))
    (i : Fin r) :
    let A_i := (T i).filter fun x ↦
      ∀ a ≠ i, (d - ε₁) * (m : ℝ) ≤ (#(G''.neighborFinset x ∩ T a) : ℝ)
    A_i ⊆ T i ∧ (1 - ε₁ * (r : ℝ)) * (m : ℝ) ≤ (#A_i : ℝ) := by
  have hT_ne : ∀ a : Fin r, (T a).Nonempty := fun a ↦ card_pos.mp (hT_card a ▸ hm)
  refine ⟨filter_subset _ _, ?_⟩
  simpa [hT_card, mul_comm (r : ℝ) ε₁] using card_filter_forall_degree_ge_of_isUniform
    hε₁ G'' (T i) T i (hT_ne i) (fun a _ ↦ hT_ne a) (fun a ha ↦ hT_reg i a ha.symm)

private lemma sum_update_sub_one {r : ℕ} (f : Fin r → ℕ) (i : Fin r) (hi : 0 < f i) :
    ∑ a : Fin r, (if a = i then f i - 1 else f a) = (∑ a : Fin r, f a) - 1 := by
  have h1 := Finset.add_sum_erase Finset.univ f (mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun a ↦ if a = i then f i - 1 else f a)
    (mem_univ i)
  have h3 : ∑ a ∈ Finset.univ.erase i, (if a = i then f i - 1 else f a) =
      ∑ a ∈ Finset.univ.erase i, f a :=
    sum_congr rfl fun _ ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp ha).1
  simp only [↓reduceIte, h3] at h2; omega

private lemma T''_x_props {n r : ℕ} {G G'' : SimpleGraph (Fin n)} [DecidableRel G''.Adj]
    (hG''_le : G'' ≤ G) (T : Fin r → Finset (Fin n)) (i j : Fin r) (x y : Fin n) :
    let T' := fun a ↦ if a = i then (T i).erase x else T a ∩ G''.neighborFinset x
    let T'' := fun a ↦ if a = j then (T' j).erase y else T' a ∩ G''.neighborFinset y
    x ∉ T'' i ∧ (∀ a ≠ i, ∀ u ∈ T'' a, G.Adj x u) := by
  intro T' T''
  have hsub : ∀ a, T'' a ⊆ T' a := fun a ↦ by
    dsimp only [T'']; split_ifs with ha; exacts [ha ▸ erase_subset _ _, inter_subset_left]
  exact ⟨fun hm ↦ by simpa [T'] using hsub i hm, fun a hai u hu ↦ by
    have hu' := hsub a hu; simp only [T', ite_eq_right_iff.mpr (fun h ↦ absurd h hai)] at hu'
    exact hG''_le ((G''.mem_neighborFinset x u).mp (mem_inter.mp hu').2)⟩

private lemma card_filter_C_from_x {n r m : ℕ} {ε₁ ε₂ d : ℝ}
    (hε₁ : 0 < ε₁) (hd : 0 < d) (hd16 : d ≤ 1 / 16) (hε₁_d4 : ε₁ ≤ d / 4)
    (hε₂_d4 : ε₂ ≤ d / 4) (hε₁_ε₂ : ε₁ / (d / 2) ≤ ε₂) (hm4 : 4 ≤ m)
    (G'' : SimpleGraph (Fin n)) [DecidableRel G''.Adj] (T : Fin r → Finset (Fin n))
    (hT_card : ∀ a, #(T a) = m)
    (hT_reg : ∀ a b, a ≠ b → G''.IsUniform ε₁ (T a) (T b) ∧ d ≤ (G''.edgeDensity (T a) (T b) : ℝ))
    {i j : Fin r} {x : Fin n} (hxTi : x ∈ T i)
    (hx_deg : ∀ a ≠ i, (d - ε₁) * (m : ℝ) ≤ (#(G''.neighborFinset x ∩ T a) : ℝ)) :
    let T' := fun a ↦ if a = i then (T i).erase x else T a ∩ G''.neighborFinset x
    let C := (T' j).filter fun z ↦
      ∀ a ≠ j, (d / 2) * (#(T' a) : ℝ) ≤ (#(G''.neighborFinset z ∩ T' a) : ℝ)
    (∀ a, T' a ⊆ T a) ∧ (∀ a, (3 / 4 * d) * (m : ℝ) ≤ (#(T' a) : ℝ)) ∧
    (∀ a, (d / 2) * (m : ℝ) ≤ (#(T' a) : ℝ)) ∧ (1 - (r : ℝ) * ε₂) * (#(T' j) : ℝ) ≤ (#C : ℝ) := by
  intro T' C
  have hT'_sub : ∀ a, T' a ⊆ T a := fun a ↦ by
    dsimp only [T']; split_ifs with ha; exacts [ha ▸ erase_subset _ _, inter_subset_left]
  have hT'_34 : ∀ a, (3 / 4 * d) * (m : ℝ) ≤ (#(T' a) : ℝ) := fun a ↦ by
    dsimp only [T']; split_ifs with ha
    · rw [card_erase_of_mem hxTi, hT_card i, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      nlinarith only [show (4 : ℝ) ≤ (m : ℝ) from by exact_mod_cast hm4, hd, hd16]
    · rw [inter_comm]; exact (mul_le_mul_of_nonneg_right (by linarith only [hε₁_d4, hd])
        (Nat.cast_nonneg _)).trans (hx_deg a ha)
  have hT'_half : ∀ a, (d / 2) * (m : ℝ) ≤ (#(T' a) : ℝ) := fun a ↦
    (mul_le_mul_of_nonneg_right (by linarith only [hd]) (Nat.cast_nonneg _)).trans (hT'_34 a)
  have hε_le : ε₁ ≤ d / 2 := by linarith only [hε₁_d4, hd]
  have hT'_ne : ∀ a, (T' a).Nonempty := fun a ↦ card_pos.mp (Nat.cast_pos.mp
    ((mul_pos (by positivity) (Nat.cast_pos.mpr (by omega : 0 < m))).trans_le (hT'_half a)))
  have hT'_ge : ∀ a, (d / 2) * (#(T a) : ℝ) ≤ (#(T' a) : ℝ) := fun a ↦ (hT_card a).symm ▸ hT'_half a
  have hε' : max (ε₁ / (d / 2)) (2 * ε₁) ≤ ε₂ := max_le hε₁_ε₂
    ((by rw [le_div_iff₀ (by positivity)]; nlinarith only [hd16, hε₁] : 2 * ε₁ ≤ _).trans hε₁_ε₂)
  have hC := card_filter_forall_degree_ge_of_isUniform (d := d - ε₁)
    ((div_pos hε₁ (by positivity)).trans_le (le_max_left _ _)) G'' (T' j) T' j (hT'_ne j)
    (fun a _ ↦ hT'_ne a) fun a ha ↦
      ⟨(hT_reg j a ha.symm).1.slicing hε_le (hT'_sub j) (hT'_sub a) (hT'_ge j) (hT'_ge a), by
        linarith only [(hT_reg j a ha.symm).2, (abs_lt.mp (abs_edgeDensity_sub_lt_of_isUniform
          (hT_reg j a ha.symm).1 hε_le (hT'_sub j) (hT'_sub a) (hT'_ge j) (hT'_ge a))).1]⟩
  refine ⟨hT'_sub, hT'_34, hT'_half, (mul_le_mul_of_nonneg_right (by gcongr)
    (Nat.cast_nonneg _)).trans (hC.trans (Nat.cast_le.mpr (card_le_card fun z hz ↦ mem_filter.mpr
      ⟨(mem_filter.mp hz).1, fun a ha ↦ (mul_le_mul_of_nonneg_right (by
        linarith only [hε₁_d4, hε₂_d4, hε']) (Nat.cast_nonneg _)).trans
          ((mem_filter.mp hz).2 a ha)⟩)))⟩

private lemma build_T''_from_T' {n r m : ℕ} {d_lb η_lb α_s : ℝ}
    (h2α_le : 2 * α_s * (m : ℝ) ≤ d_lb * (η_lb * (m : ℝ))) (hd_nn : 0 ≤ d_lb)
    {G G'' : SimpleGraph (Fin n)} [DecidableRel G''.Adj] (hG''_le : G'' ≤ G)
    (Q T' : Fin r → Finset (Fin n)) (j : Fin r) (y : Fin n) (hyT'j : y ∈ T' j)
    (hT'_sub : ∀ a, T' a ⊆ Q a) (hT'_card : ∀ a, η_lb * (m : ℝ) ≤ (#(T' a) : ℝ))
    (hT'j_2α : 2 * α_s * (m : ℝ) ≤ (#(T' j) : ℝ) - 1)
    (hy_deg : ∀ a ≠ j, d_lb * (#(T' a) : ℝ) ≤ (#(G''.neighborFinset y ∩ T' a) : ℝ)) :
    let T'' := fun a ↦ if a = j then (T' j).erase y else T' a ∩ G''.neighborFinset y
    (∀ a, T'' a ⊆ Q a) ∧ (∀ a, 2 * α_s * (m : ℝ) ≤ (#(T'' a) : ℝ)) ∧
    y ∉ T'' j ∧ (∀ a ≠ j, ∀ u ∈ T'' a, G.Adj y u) := by
  intro T''; refine ⟨fun a ↦ ?_, fun a ↦ ?_, by simp [T''], fun a haj u hu ↦ ?_⟩
  · dsimp only [T'']; split_ifs with ha
    exacts [by subst ha; exact (erase_subset _ _).trans (hT'_sub _),
      inter_subset_left.trans (hT'_sub a)]
  · dsimp only [T'']; split_ifs with ha
    · rwa [card_erase_of_mem hyT'j, Nat.cast_sub (card_pos.mpr ⟨y, hyT'j⟩), Nat.cast_one]
    · exact h2α_le.trans ((mul_le_mul_of_nonneg_left (hT'_card a) hd_nn).trans
        (by rw [inter_comm]; exact hy_deg a ha))
  · simp only [T'', ite_eq_right_iff.mpr (fun h ↦ absurd h haj)] at hu
    exact hG''_le ((G''.mem_neighborFinset y u).mp (mem_inter.mp hu).2)

/-- Single-shot slicing + Key Lemma: extracts `≥ (c_key^N / N!) n^N` `N`-sets `X ⊆ ⋃ S`
matching fiber sizes `sizes a` and spanning `orderedCompleteMultipartite sizes`. -/
private lemma card_slicing_sets_n_pow_ge {n r m M : ℕ} {ε₁ d α_s m_ratio : ℝ}
    (hε₁ : 0 < ε₁) (hd : 0 < d) (hd16 : d ≤ 1 / 16) (hα_pos : 0 < α_s) (hα_half : α_s ≤ 1 / 2)
    (hε₁_α : ε₁ ≤ α_s) (hm_ratio : 0 < m_ratio) (hε_key : ε₁ / α_s ≤ (d / 4) ^ M / (2 + (M : ℝ)))
    (hm_lb : m_ratio * (n : ℝ) ≤ (m : ℝ)) (hm_α : 1 ≤ α_s * (m : ℝ))
    (hm_key : (M : ℝ) ≤ ((d / 4) ^ M / (2 + (M : ℝ))) * α_s * (m : ℝ))
    {G G'' : SimpleGraph (Fin n)} [DecidableRel G''.Adj] (hG''_le : G'' ≤ G)
    (Q T'' : Fin r → Finset (Fin n)) (hQ_ord : ∀ a b, a < b → ∀ u ∈ Q a, ∀ v ∈ Q b, u < v)
    (hQ_card : ∀ a, #(Q a) = m)
    (hQ_reg : ∀ a b, a ≠ b → G''.IsUniform ε₁ (Q a) (Q b) ∧ d ≤ (G''.edgeDensity (Q a) (Q b) : ℝ))
    (hT_sub : ∀ a, T'' a ⊆ Q a) (hT_2α : ∀ a, 2 * α_s * (m : ℝ) ≤ (#(T'' a) : ℝ))
    (sizes : Fin r → ℕ) (hN_pos : 1 ≤ ∑ a : Fin r, sizes a) (hN_le : ∑ a : Fin r, sizes a ≤ M) :
    let N := ∑ a : Fin r, sizes a
    let c_key := ((d / 4) ^ M / (2 + (M : ℝ))) * α_s * m_ratio
    ∃ S : Fin r → Finset (Fin n), (∀ a, S a ⊆ T'' a) ∧ ∃ 𝒮 : Finset (Finset (Fin n)),
      (c_key ^ N / (N.factorial : ℝ)) * (n : ℝ) ^ N ≤ (#𝒮 : ℝ) ∧
      ∀ X ∈ 𝒮, X ⊆ Finset.univ.biUnion S ∧ #X = N ∧ (∀ a, #(X ∩ S a) = sizes a) ∧
        ∀ a b, a ≠ b → ∀ u ∈ X ∩ S a, ∀ v ∈ X ∩ S b, G.Adj u v := by
  classical
  set N := ∑ a : Fin r, sizes a; set eps0 : ℝ := (d / 4) ^ M / (2 + (M : ℝ))
  set q : ℕ := ⌈α_s * (m : ℝ)⌉₊; have hq_ge : α_s * (m : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
  have hq_le : (q : ℝ) ≤ 2 * α_s * (m : ℝ) := by
    linarith only [(Nat.ceil_lt_add_one (by positivity : 0 ≤ α_s * (m : ℝ))).le, hm_α]
  choose S hST'' hS_card using fun a : Fin r ↦
    exists_subset_card_eq (Nat.cast_le (α := ℝ).mp (hq_le.trans (hT_2α a)))
  have hSQ : ∀ a, S a ⊆ Q a := fun a ↦ (hST'' a).trans (hT_sub a)
  have hS_ord : ∀ a b, a < b → ∀ u ∈ S a, ∀ v ∈ S b, u < v :=
    fun a b hab u hu v hv ↦ hQ_ord a b hab u (hSQ a hu) v (hSQ b hv)
  have hS_disj : (Set.univ : Set (Fin r)).PairwiseDisjoint S := fun _ _ _ _ hab ↦
    Finset.disjoint_left.mpr fun _ hua hub ↦ not_mem_of_strictOrd_ne hS_ord hab hua hub
  set ε_k := ε₁ / α_s; have hε_k_pos : 0 < ε_k := div_pos hε₁ hα_pos
  have hε_k_d4 : ε_k ≤ d / 4 := hε_key.trans ((div_le_self (by positivity)
    (by linarith only [Nat.cast_nonneg (α := ℝ) M])).trans ((pow_le_pow_of_le_one (by positivity)
      (by linarith only [hd16]) (by omega : 1 ≤ M)).trans_eq (pow_one _)))
  have hε₁_d2 : ε₁ ≤ d / 2 := by
    nlinarith only [show ε₁ = ε_k * α_s by dsimp [ε_k]; field_simp [hα_pos.ne'], hε_k_d4, hα_half,
      hα_pos, hd]
  have hS_reg : ∀ a b, a ≠ b →
      G''.IsUniform ε_k (S a) (S b) ∧ d / 2 ≤ (G''.edgeDensity (S a) (S b) : ℝ) := fun a b hab ↦ by
    obtain ⟨hunif, hdens⟩ := hQ_reg a b hab
    have hc : ∀ c, α_s * (#(Q c) : ℝ) ≤ (#(S c) : ℝ) :=
      fun c ↦ by rw [hQ_card c, hS_card c]; exact hq_ge
    have hmax : max (ε₁ / α_s) (2 * ε₁) = ε_k :=
      max_eq_left (by rw [le_div_iff₀ hα_pos]; nlinarith only [hα_half, hε₁])
    exact ⟨hmax ▸ hunif.slicing hε₁_α (hSQ a) (hSQ b) (hc a) (hc b), by linarith only [hdens,
      (abs_lt.mp (abs_edgeDensity_sub_lt_of_isUniform hunif hε₁_α (hSQ a) (hSQ b) (hc a)
        (hc b))).1, hε₁_d2]⟩
  let φ : Fin N → Fin r := intervalPart sizes
  have hφ_fib : ∀ a, #(Finset.univ.filter fun w : Fin N ↦ φ w = a) = sizes a := fun a ↦ by
    rw [← card_intervalBlock sizes a]; exact congrArg card (by ext; simp [φ, intervalBlock_def])
  let Haux : SimpleGraph (Fin N) := (⊤ : SimpleGraph (Fin r)).comap φ; set Δ : ℕ := Haux.maxDegree
  have hΔ_le : Δ ≤ M := by
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
    obtain ⟨w, hw⟩ := Haux.exists_maximal_degree_vertex
    have hlt := Haux.degree_lt_card_verts w; rw [← hw, Fintype.card_fin] at hlt; omega
  have hsub_nn : 0 ≤ d / 2 - ε_k := by linarith only [hε_k_d4, hd]
  have hε₀_lb : eps0 ≤ (d / 2 - ε_k) ^ Δ / (2 + (Δ : ℝ)) := div_le_div₀ (pow_nonneg hsub_nn Δ)
    ((pow_le_pow_left₀ (by positivity) (by linarith only [hε_k_d4] : d / 4 ≤ d / 2 - ε_k)
      M).trans (pow_le_pow_of_le_one hsub_nn (by linarith only [hd16, hε_k_pos]) hΔ_le))
    (by positivity) (by linarith only [show (Δ : ℝ) ≤ (M : ℝ) by exact_mod_cast hΔ_le])
  have hMq : (M : ℝ) ≤ eps0 * (q : ℝ) :=
    hm_key.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq_ge (by positivity))
  obtain ⟨𝒮, h𝒮_prop, h𝒮_card⟩ := card_completePartite_orderedSets_ge_of_isUniform (h := N)
    (t := M) hε_k_pos (by linarith only [hε_k_d4, hd] : ε_k < d / 2) hS_ord hS_card hS_reg Haux φ
    (monotone_intervalPart sizes) (fun _ _ hadj ↦ hadj)
    (fun a ↦ (hφ_fib a).symm ▸ (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ a)).trans hN_le)
    (hε_key.trans hε₀_lb) ((by linarith only [hMq] : (M : ℝ) - 1 ≤ eps0 * (q : ℝ)).trans
      (mul_le_mul_of_nonneg_right hε₀_lb (Nat.cast_nonneg q)))
  have hq_lb : α_s * m_ratio * (n : ℝ) ≤ (q : ℝ) := by nlinarith only [hm_lb, hα_pos.le, hq_ge]
  have hpow : ((eps0 * α_s * m_ratio) ^ N / (N.factorial : ℝ)) * (n : ℝ) ^ N ≤
      (((d / 2 - ε_k) ^ Δ / (2 + (Δ : ℝ)) * (q : ℝ)) ^ N) / (N.factorial : ℝ) := by
    rw [div_mul_eq_mul_div, ← mul_pow]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀
      (by positivity) ((mul_le_mul hε₀_lb hq_lb (by positivity) (div_nonneg (pow_nonneg hsub_nn _)
        (by positivity))).trans_eq' (by ring)) _) (by positivity)
  refine ⟨S, hST'', 𝒮, hpow.trans h𝒮_card, fun X hX ↦ ?_⟩
  obtain ⟨hX_sub, hX_card, hX_fib, g, hg_im, hg_mem⟩ := h𝒮_prop X hX
  refine ⟨hX_sub, hX_card, fun a ↦ (hX_fib a).trans (hφ_fib a), fun a b hab u hu v hv ↦ ?_⟩
  obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp (hg_im.symm ▸ (mem_inter.mp hu).1)
  obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp (hg_im.symm ▸ (mem_inter.mp hv).1)
  have hφ : ∀ w c, g w ∈ S c → φ w = c := fun w c hwc ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (hS_disj (Set.mem_univ (φ w)) (Set.mem_univ c) hne) (hg_mem w) hwc
  exact hG''_le (g.map_adj (show Haux.Adj w₁ w₂ by
    simp [Haux, hφ w₁ a (mem_inter.mp hu).2, hφ w₂ b (mem_inter.mp hv).2, hab]))

private lemma hasPerfectOrderedTilingOn_insert_T'' {h r n : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)}
    (Q T'' S : Fin r → Finset (Fin n)) (hST'' : ∀ a, S a ⊆ T'' a) (hTQ : ∀ a, T'' a ⊆ Q a)
    (hQ_ord : ∀ a b, a < b → ∀ u ∈ Q a, ∀ v ∈ Q b, u < v)
    (X : Finset (Fin n)) (hX_sub : X ⊆ Finset.univ.biUnion S) (sizes tgt : Fin r → ℕ)
    (hX_fib : ∀ a, #(X ∩ S a) = sizes a)
    (hX_adj : ∀ a b, a ≠ b → ∀ u ∈ X ∩ S a, ∀ v ∈ X ∩ S b, G.Adj u v)
    (z : Fin n) (j : Fin r) (hzQ : z ∈ Q j) (hz_not : z ∉ T'' j)
    (hz_adj : ∀ a ≠ j, ∀ u ∈ T'' a, G.Adj z u)
    (htgt_eq : ∀ a, tgt a = if a = j then sizes j + 1 else sizes a)
    (htgt_til : H.HasPerfectOrderedTiling (orderedCompleteMultipartite tgt)) :
    H.HasPerfectOrderedTilingOn G (insert z X) := by
  classical
  have hzX : z ∉ X := fun h ↦ let ⟨a, _, ha⟩ := mem_biUnion.mp (hX_sub h)
    by_cases (fun (haj : a = j) ↦ hz_not (haj ▸ hST'' a ha)) fun haj ↦
      not_mem_of_strictOrd_ne hQ_ord haj (hTQ a (hST'' a ha)) hzQ
  let B : Fin r → Finset (Fin n) := fun a ↦ if a = j then insert z (X ∩ S j) else X ∩ S a
  have hB_card : ∀ a, #(B a) = tgt a := fun a ↦ by
    dsimp only [B]; rw [htgt_eq a]; split_ifs
    exacts [by rw [card_insert_of_notMem (fun h ↦ hzX (mem_inter.mp h).1), hX_fib j], hX_fib a]
  have mQ : ∀ c {w}, w ∈ X ∩ S c → w ∈ Q c := fun c _ hw ↦ hTQ c (hST'' c (mem_inter.mp hw).2)
  have hBQ : ∀ a w, w ∈ B a → w ∈ Q a := fun a w hw ↦ by
    dsimp only [B] at hw; split_ifs at hw with ha
    exacts [(mem_insert.mp hw).elim (· ▸ ha ▸ hzQ) fun h ↦ ha ▸ mQ j h, mQ a hw]
  have hB_adj : ∀ a b, a ≠ b → ∀ u ∈ B a, ∀ v ∈ B b, G.Adj u v := fun a b hab u hu v hv ↦ by
    dsimp only [B] at hu hv; split_ifs at hu with ha <;> split_ifs at hv with hb
    · exact absurd (ha.trans hb.symm) hab
    · subst ha; exact (mem_insert.mp hu).elim
        (· ▸ hz_adj b hab.symm v (hST'' b (mem_inter.mp hv).2)) (hX_adj a b hab u · v hv)
    · subst hb; exact (mem_insert.mp hv).elim
        (fun h ↦ (h ▸ hz_adj a hab u (hST'' a (mem_inter.mp hu).2)).symm)
        (hX_adj a b hab u hu v ·)
    · exact hX_adj a b hab u hu v hv
  have hB_union : Finset.univ.biUnion B = insert z X := by
    ext v; simp only [mem_biUnion, mem_univ, true_and, mem_insert]
    refine ⟨fun ⟨a, hva⟩ ↦ ?_, fun hv ↦ hv.elim (· ▸ ⟨j, by simp [B]⟩) fun hvX ↦ ?_⟩
    · dsimp only [B] at hva; split_ifs at hva
      exacts [(mem_insert.mp hva).elim Or.inl fun hv' ↦ Or.inr (mem_inter.mp hv').1,
        Or.inr (mem_inter.mp hva).1]
    · obtain ⟨a, -, hva⟩ := mem_biUnion.mp (hX_sub hvX)
      refine ⟨a, ?_⟩; dsimp only [B]; split_ifs with ha
      exacts [ha ▸ mem_insert_of_mem (mem_inter.mpr ⟨hvX, hva⟩), mem_inter.mpr ⟨hvX, hva⟩]
  rw [← hB_union]; exact hasPerfectOrderedTilingOn_of_spansOrderedCopy_tiling htgt_til
    (spansOrderedCopy_orderedCompleteMultipartite_of_sets G tgt B hB_card
      (fun a b hab u hu v hv ↦ hQ_ord a b hab u (hBQ a u hu) v (hBQ b v hv)) hB_adj)

private lemma spansOrderedCopy_insert_of_intervalColoring {h r n : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} (T Y_blk : Fin r → Finset (Fin n))
    (hT_ord : ∀ a b, a < b → ∀ u ∈ T a, ∀ v ∈ T b, u < v) (hYT : ∀ a, Y_blk a ⊆ T a)
    (i : Fin (r + 1)) (j : Fin r) (x : Fin n)
    (hx_lt : ∀ a : Fin r, a.1 < i.1 → ∀ u ∈ T a, u < x)
    (hx_gt : ∀ a : Fin r, i.1 ≤ a.1 → ∀ u ∈ T a, x < u)
    (c : Fin h → Fin (r + 1)) (v : Fin h) (hc : H.IsMonotoneIntervalColoring c)
    (hv_fib : (Finset.univ.filter fun u : Fin h ↦ c u = i) = {v})
    (hv_no : ∀ w : Fin h, c w = i.succAbove j → ¬ H.Adj v w)
    (hY_card : ∀ a, #(Y_blk a) = #(Finset.univ.filter fun w : Fin h ↦ c w = i.succAbove a))
    (hY_adj : ∀ a b, a ≠ b → ∀ u ∈ Y_blk a, ∀ w ∈ Y_blk b, G.Adj u w)
    (hx_adj : ∀ a ≠ j, ∀ u ∈ Y_blk a, G.Adj x u) :
    H.SpansOrderedCopy G
      ((insert x (Finset.univ.biUnion Y_blk) : Finset (Fin n)) : Set (Fin n)) := by
  classical
  let F : Fin r → Finset (Fin h) := fun a ↦ Finset.univ.filter (c · = i.succAbove a)
  have hc_i : ∀ w, c w = i ↔ w = v := fun w ↦ by simpa using Finset.ext_iff.mp hv_fib w
  choose partOf hpartOf using fun w (hw : w ≠ v) ↦
    Fin.exists_succAbove_eq fun hEq ↦ hw ((hc_i w).mp hEq)
  let mapIn a w (hw : w ∈ F a) : Fin n :=
    (Y_blk a).orderEmbOfFin (hY_card a) (((F a).orderIsoOfFin rfl).symm ⟨w, hw⟩)
  have hmapIn_eq : ∀ {a₁ a₂ : Fin r} (_ : a₁ = a₂) w h₁ h₂, mapIn a₁ w h₁ = mapIn a₂ w h₂ :=
    fun h ↦ by subst h; intro _ _ _; rfl
  let gFun : Fin h → Fin n := fun w ↦ if hw : w = v then x
    else mapIn (partOf w hw) w (mem_filter.mpr ⟨mem_univ _, (hpartOf w hw).symm⟩)
  have hgFun_v : gFun v = x := by simp [gFun]
  have hgFun_ne : ∀ w (hw : w ≠ v), gFun w ∈ Y_blk (partOf w hw) := fun w hw ↦ by
    dsimp only [gFun]; simp only [hw, ↓reduceDIte]; exact orderEmbOfFin_mem _ _ _
  have hmono : StrictMono gFun := fun w₁ w₂ hlt ↦ by
    by_cases hw₁ : w₁ = v <;> by_cases hw₂ : w₂ = v
    · exact absurd (hw₁.trans hw₂.symm) hlt.ne
    · have hcw : c v < c w₂ :=
        lt_of_le_of_ne ((isMonotoneIntervalColoring_iff.mp hc).1 (hw₁ ▸ hlt.le))
          fun hEq ↦ hw₂ ((hc_i w₂).mp (hEq.symm.trans ((hc_i v).mpr rfl)))
      rw [hw₁, hgFun_v]; rw [(hc_i v).mpr rfl, ← hpartOf w₂ hw₂] at hcw
      exact hx_gt _ (Fin.le_iff_val_le_val.mp ((Fin.lt_succAbove_iff_le_castSucc i _).mp hcw)) _
        (hYT _ (hgFun_ne w₂ hw₂))
    · have hcw : c w₁ < c v :=
        lt_of_le_of_ne ((isMonotoneIntervalColoring_iff.mp hc).1 (hw₂ ▸ hlt.le))
          fun hEq ↦ hw₁ ((hc_i w₁).mp (hEq.trans ((hc_i v).mpr rfl)))
      rw [hw₂, hgFun_v]; rw [(hc_i v).mpr rfl, ← hpartOf w₁ hw₁] at hcw
      exact hx_lt _ (Fin.lt_def.mp ((Fin.succAbove_lt_iff_castSucc_lt i _).mp hcw)) _
        (hYT _ (hgFun_ne w₁ hw₁))
    · have hle : i.succAbove (partOf w₁ hw₁) ≤ i.succAbove (partOf w₂ hw₂) := by
        rw [hpartOf w₁ hw₁, hpartOf w₂ hw₂]; exact (isMonotoneIntervalColoring_iff.mp hc).1 hlt.le
      rcases eq_or_lt_of_le ((Fin.strictMono_succAbove i).le_iff_le.mp hle) with ha_eq | ha_lt
      · dsimp only [gFun]; simp only [hw₁, hw₂, ↓reduceDIte]
        have h₁ : w₁ ∈ F (partOf w₁ hw₁) := mem_filter.mpr ⟨mem_univ w₁, (hpartOf w₁ hw₁).symm⟩
        exact (hmapIn_eq ha_eq w₁ h₁ (ha_eq ▸ h₁)).trans_lt (((Y_blk _).orderEmbOfFin
          (hY_card _)).strictMono (((F _).orderIsoOfFin rfl).symm.strictMono hlt))
      · exact hT_ord _ _ ha_lt _ (hYT _ (hgFun_ne w₁ hw₁)) _ (hYT _ (hgFun_ne w₂ hw₂))
  refine ⟨OrderedCopy.ofStrictMono gFun hmono fun {w₁ w₂} hadj ↦ ?_, ?_⟩
  · have hne_c : c w₁ ≠ c w₂ := (isMonotoneIntervalColoring_iff.mp hc).2 hadj
    by_cases hw₁ : w₁ = v <;> by_cases hw₂ : w₂ = v
    · exact absurd (hw₁.trans hw₂.symm) hadj.ne
    · subst hw₁; rw [hgFun_v]; exact hx_adj _ (fun h ↦ hv_no w₂
        ((hpartOf w₂ hw₂).symm.trans (congrArg i.succAbove h)) hadj) _ (hgFun_ne w₂ hw₂)
    · subst hw₂; rw [hgFun_v]; exact (hx_adj _ (fun h ↦ hv_no w₁
        ((hpartOf w₁ hw₁).symm.trans (congrArg i.succAbove h)) hadj.symm) _ (hgFun_ne w₁ hw₁)).symm
    · exact hY_adj _ _ (fun h ↦ hne_c ((hpartOf w₁ hw₁).symm.trans
        ((congrArg i.succAbove h).trans (hpartOf w₂ hw₂)))) _ (hgFun_ne w₁ hw₁) _ (hgFun_ne w₂ hw₂)
  · ext u; simp only [Set.mem_range, mem_coe, mem_insert, mem_biUnion, mem_univ, true_and,
      OrderedCopy.ofStrictMono_apply]
    refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ by_cases (fun (h : w = v) ↦ Or.inl (h ▸ hgFun_v))
        fun h ↦ Or.inr ⟨partOf w h, hgFun_ne w h⟩,
      fun hu ↦ hu.elim (· ▸ ⟨v, hgFun_v⟩) fun ⟨a, hua⟩ ↦ by
        obtain ⟨idx, rfl⟩ := Set.mem_range.mp
          ((range_orderEmbOfFin (Y_blk a) (hY_card a)).symm ▸ mem_coe.mpr hua)
        set w₀ := ((F a).orderIsoOfFin rfl idx).1; have hw₀ := ((F a).orderIsoOfFin rfl idx).2
        have hw₀_v : w₀ ≠ v := fun hEq ↦ Fin.succAbove_ne i a
          ((mem_filter.mp hw₀).2.symm.trans ((congrArg c hEq).trans ((hc_i v).mpr rfl)))
        have ha : partOf w₀ hw₀_v = a :=
          (Fin.strictMono_succAbove i).injective ((hpartOf w₀ hw₀_v).trans (mem_filter.mp hw₀).2)
        refine ⟨w₀, ?_⟩; dsimp only [gFun]; simp only [hw₀_v, ↓reduceDIte]
        rw [hmapIn_eq ha _ _ hw₀]; dsimp only [mapIn]
        rw [show (⟨w₀, hw₀⟩ : F a) = (F a).orderIsoOfFin rfl idx from Subtype.eta _ _,
          OrderIso.symm_apply_apply]⟩

end ChainHelpers

/-! ### 4. Absorbing chain claims (`claim1`–`claim4`) and `2 ≤ r` local-barrier gadget -/

section AbsorbingChainClaims

/-- Same-cluster absorbing chains: in any strictly ordered `(ε₁, d)`-regular `r`-clique of
clusters `T 0 < ... < T (r - 1)`, almost every `x ∈ T i` has a large set `C_x ⊆ T i \ {x}` such
that every `y ∈ C_x` is joined to `x` by `≥ ξ₁ n ^ (h - 1)` ordered `1`-chains. -/
theorem claim1_same_cluster_chains {h : ℕ} (H : SimpleGraph (Fin h))
    (hr : 2 ≤ H.intervalChromaticNumber) {d α_s ε₁ ε₂ m_ratio : ℝ} (hd : 0 < d) (hd16 : d ≤ 1 / 16)
    (hα_pos : 0 < α_s) (hα_half : α_s ≤ 1 / 2) (h2α_d2 : 2 * α_s ≤ d ^ 2 / 8)
    (hε₁_pos : 0 < ε₁) (hε₁_α : ε₁ ≤ α_s) (hε₁_d4 : ε₁ ≤ d / 4) (hε₂_pos : 0 < ε₂)
    (hε₂_d4 : ε₂ ≤ d / 4) (hε₁_ε₂ : ε₁ / (d / 2) ≤ ε₂) (hε_key : ε₁ / α_s ≤
      (d / 4) ^ ((2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h + 1) * h) /
        (2 + (((2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h + 1) * h :
          ℕ) : ℝ))) (hm_ratio : 0 < m_ratio) :
    ∃ (ξ₁ : ℝ) (n₀ : ℕ), 0 < ξ₁ ∧ ∀ (n : ℕ), n₀ ≤ n →
      ∀ (G G'' : SimpleGraph (Fin n)) [DecidableRel G''.Adj], G'' ≤ G →
        ∀ {m : ℕ} (T : Fin H.intervalChromaticNumber → Finset (Fin n)),
        m_ratio * (n : ℝ) ≤ (m : ℝ) →
        (∀ a b : Fin H.intervalChromaticNumber, a < b → ∀ u ∈ T a, ∀ v ∈ T b, u < v) →
        (∀ a : Fin H.intervalChromaticNumber, #(T a) = m) →
        (∀ a b : Fin H.intervalChromaticNumber, a ≠ b →
          G''.IsUniform ε₁ (T a) (T b) ∧ d ≤ (G''.edgeDensity (T a) (T b) : ℝ)) →
        ∀ i : Fin H.intervalChromaticNumber, ∃ A_i : Finset (Fin n), A_i ⊆ T i ∧
          (1 - ε₁ * (H.intervalChromaticNumber : ℝ)) * (m : ℝ) ≤ (#A_i : ℝ) ∧
          ∀ x ∈ A_i, ∃ C_x : Finset (Fin n), C_x ⊆ T i ∧ x ∉ C_x ∧
            (1 - 2 * ε₂ * (H.intervalChromaticNumber : ℝ)) * (m : ℝ) ≤ (#C_x : ℝ) ∧
            ∀ y ∈ C_x, ξ₁ * (n : ℝ) ^ (h - 1) ≤ (#(H.orderedChains G (h - 1) x y) : ℝ) := by
  set r := H.intervalChromaticNumber; set M : ℕ := (2 * r * (r - 1) * h + 1) * h
  set eps0 : ℝ := (d / 4) ^ M / (2 + (M : ℝ)); have heps0_pos : 0 < eps0 := by positivity
  set ξ₁ : ℝ := (eps0 * α_s * m_ratio) ^ (h - 1) / ((h - 1).factorial : ℝ)
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  set m₁ : ℝ := max 4 (max (1 / α_s) (max (1 / (ε₂ * (r : ℝ))) (M / (eps0 * α_s))))
  refine ⟨ξ₁, max 1 ⌈m₁ / m_ratio⌉₊, by positivity,
    fun n hn G G'' _ hG''_le m T hm_lb hT_ord hT_card hT_reg i ↦ ?_⟩
  obtain ⟨hm_4, hm_α, hm_ε₂_r, hm_key⟩ :=
    m_bounds_of_ge hα_pos heps0_pos hm_ratio hm_lb ((le_max_right 1 _).trans hn)
  have hm_ε₂ : 1 ≤ ε₂ * (r : ℝ) * (m : ℝ) := (div_le_iff₀' (mul_pos hε₂_pos hr_pos_r)).mp hm_ε₂_r
  obtain ⟨hAi_sub, hAi_card⟩ := card_filter_A_ge hε₁_pos (by omega : 0 < m) G'' T hT_card hT_reg i
  refine ⟨_, hAi_sub, hAi_card, fun x hx ↦ ?_⟩
  have hxTi : x ∈ T i := (mem_filter.mp hx).1
  obtain ⟨hT'_sub, _, hT'_half, hC⟩ := card_filter_C_from_x hε₁_pos hd hd16 hε₁_d4 hε₂_d4
    hε₁_ε₂ hm_4 G'' T hT_card hT_reg hxTi (mem_filter.mp hx).2 (j := i)
  let T' a := if a = i then (T i).erase x else T a ∩ G''.neighborFinset x
  let C_x := (T' i).filter fun y ↦
    ∀ a ≠ i, (d / 2) * (#(T' a) : ℝ) ≤ (#(G''.neighborFinset y ∩ T' a) : ℝ)
  have hT'i_card : #(T' i) = m - 1 := by simp [T', card_erase_of_mem hxTi, hT_card i]
  have hCx_card : (1 - 2 * ε₂ * (r : ℝ)) * (m : ℝ) ≤ (#C_x : ℝ) := by
    rw [hT'i_card, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hC
    nlinarith only [hC, hm_ε₂, hε₂_pos, hr_pos_r]
  refine ⟨C_x, (filter_subset _ _).trans (hT'_sub i),
    fun h ↦ (by simp [T'] : x ∉ T' i) (filter_subset _ _ h), hCx_card, fun y hy ↦ ?_⟩
  have hyT'i : y ∈ T' i := (mem_filter.mp hy).1
  have hT'i_2α : 2 * α_s * (m : ℝ) ≤ (#(T' i) : ℝ) - 1 := by
    rw [hT'i_card, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    nlinarith only [show (4 : ℝ) ≤ (m : ℝ) from by exact_mod_cast hm_4,
      h2α_d2.trans (by nlinarith only [hd, hd16] : d ^ 2 / 8 ≤ 1 / 2)]
  obtain ⟨hT''_sub, hT''_2α, hy_not_T'', hy_adj⟩ := build_T''_from_T'
    (by nlinarith only [h2α_d2, Nat.cast_nonneg (α := ℝ) m] :
      2 * α_s * (m : ℝ) ≤ (d / 2) * ((d / 2) * (m : ℝ)))
    (by positivity) hG''_le T T' i y hyT'i hT'_sub hT'_half hT'i_2α (mem_filter.mp hy).2
  let T'' a := if a = i then (T' i).erase y else T' a ∩ G''.neighborFinset y
  obtain ⟨hx_not_T'', hx_adj⟩ := T''_x_props hG''_le T i i x y
  obtain ⟨c, hc⟩ := exists_isMonotoneIntervalColoring_intervalChromaticNumber H
  let fib : Fin r → ℕ := fun a ↦ #(Finset.univ.filter fun w : Fin h ↦ c w = a)
  have hfib_pos : ∀ a, 0 < fib a :=
    fun a ↦ card_pos.mpr (nonempty_fiber_of_isMonotoneIntervalColoring_intervalChromaticNumber hc a)
  have hfib_sum : ∑ a : Fin r, fib a = h := by simpa [fib] using (card_eq_sum_card_fiberwise
    (f := c) (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ mem_univ _).symm
  let sizes : Fin r → ℕ := fun a ↦ if a = i then fib i - 1 else fib a
  have hfib_til : H.HasPerfectOrderedTiling (orderedCompleteMultipartite fib) :=
    let ⟨f, hsurj⟩ := exists_surjective_orderedCopy_orderedCompleteMultipartite hc (fun _ ↦ rfl)
    hasPerfectOrderedTiling_iff.mpr <| HasPerfectOrderedTilingOn.of_spansOrderedCopy
      ⟨f, by rw [Set.range_eq_univ.mpr hsurj, coe_univ]⟩
  have hfib_eq : ∀ a, fib a = if a = i then sizes i + 1 else sizes a :=
    fun a ↦ by have := hfib_pos i; by_cases ha : a = i <;> simp [sizes, ha]; omega
  have hsz : ∑ a : Fin r, sizes a = h - 1 := by rw [sum_update_sub_one fib i (hfib_pos i), hfib_sum]
  have hrh : r ≤ h := H.intervalChromaticNumber_le_card.trans_eq (Fintype.card_fin h)
  obtain ⟨S, hST'', 𝒮, h𝒮_card, h𝒮_prop⟩ := card_slicing_sets_n_pow_ge hε₁_pos hd hd16 hα_pos
    hα_half hε₁_α hm_ratio hε_key hm_lb hm_α hm_key hG''_le T T'' hT_ord hT_card hT_reg hT''_sub
    hT''_2α sizes (hsz ▸ by omega)
    (hsz ▸ (Nat.sub_le h 1).trans (Nat.le_mul_of_pos_left h (Nat.le_add_left 1 _)))
  have h𝒮_sub : 𝒮 ⊆ H.orderedChains G (h - 1) x y := fun X hX ↦
    let ⟨hX_sub, hX_card, hX_fib, hX_adj⟩ := h𝒮_prop X hX
    mem_orderedChains.mpr ⟨hX_card.trans hsz, hasPerfectOrderedTilingOn_insert_T'' T T'' S hST''
      hT''_sub hT_ord X hX_sub sizes fib hX_fib hX_adj x i hxTi hx_not_T'' hx_adj hfib_eq hfib_til,
      hasPerfectOrderedTilingOn_insert_T'' T T'' S hST'' hT''_sub hT_ord X hX_sub sizes fib hX_fib
        hX_adj y i (hT'_sub i hyT'i) hy_not_T'' hy_adj hfib_eq hfib_til⟩
  rw [hsz] at h𝒮_card; exact h𝒮_card.trans (by exact_mod_cast card_le_card h𝒮_sub)

/-- Cross-cluster absorbing chains within a clique: when `2 ≤ r` and `χ_cr^*(H) < r`, between any
two clusters `T i, T j` in an `(ε₁, d)`-regular `r`-clique `T` in `R`, there exist large subsets
`A_i ⊆ T i` and `A_j ⊆ T j` joined by `≥ ξ₂ n ^ (s * h - 1)` ordered `s`-chains. -/
theorem claim2_clique_cluster_chains {h : ℕ} (H : SimpleGraph (Fin h))
    (hr : 2 ≤ H.intervalChromaticNumber)
    (hlt : H.orderedCriticalChromaticNumber < (H.intervalChromaticNumber : ℝ))
    {d α_s ε₁ ε₂ m_ratio : ℝ} (hd : 0 < d) (hd16 : d ≤ 1 / 16) (hα_pos : 0 < α_s)
    (hα_half : α_s ≤ 1 / 2) (h2α_d2 : 2 * α_s ≤ d ^ 2 / 8) (hε₁_pos : 0 < ε₁) (hε₁_α : ε₁ ≤ α_s)
    (hε₁_d4 : ε₁ ≤ d / 4) (hε₂_pos : 0 < ε₂) (hε₂_d4 : ε₂ ≤ d / 4) (hε₁_ε₂ : ε₁ / (d / 2) ≤ ε₂)
    (h2ε₂r_d4 : 2 * ε₂ * (H.intervalChromaticNumber : ℝ) ≤ d / 4)
    (h2ε₂r_14 : 2 * ε₂ * (H.intervalChromaticNumber : ℝ) ≤ 1 / 4) (hε_key : ε₁ / α_s ≤
      (d / 4) ^ ((2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h + 1) * h) /
        (2 + (((2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h + 1) * h :
          ℕ) : ℝ))) (hm_ratio : 0 < m_ratio) :
    let s := 2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h + 1
    ∃ (ξ₂ : ℝ) (n₀ : ℕ), 0 < ξ₂ ∧ ∀ (n : ℕ), n₀ ≤ n →
      ∀ (G G'' : SimpleGraph (Fin n)) [DecidableRel G''.Adj], G'' ≤ G →
        ∀ {m : ℕ} (T : Fin H.intervalChromaticNumber → Finset (Fin n)),
          m_ratio * (n : ℝ) ≤ (m : ℝ) →
        (∀ a b : Fin H.intervalChromaticNumber, a < b → ∀ u ∈ T a, ∀ v ∈ T b, u < v) →
        (∀ a : Fin H.intervalChromaticNumber, #(T a) = m) →
        (∀ a b : Fin H.intervalChromaticNumber, a ≠ b →
          G''.IsUniform ε₁ (T a) (T b) ∧ d ≤ (G''.edgeDensity (T a) (T b) : ℝ)) →
        ∀ i j : Fin H.intervalChromaticNumber,
          ∃ A_i A_j : Finset (Fin n), A_i ⊆ T i ∧ A_j ⊆ T j ∧
            (1 - ε₁ * (H.intervalChromaticNumber : ℝ)) * (m : ℝ) ≤ (#A_i : ℝ) ∧
            (1 - ε₁ * (H.intervalChromaticNumber : ℝ)) * (m : ℝ) ≤ (#A_j : ℝ) ∧
            ∀ x ∈ A_i, ∀ y ∈ A_j,
              ξ₂ * (n : ℝ) ^ (s * h - 1) ≤ (#(H.orderedChains G (s * h - 1) x y) : ℝ) := by
  set r := H.intervalChromaticNumber
  have hrh : r ≤ h := H.intervalChromaticNumber_le_card.trans_eq (Fintype.card_fin h)
  set s : ℕ := 2 * r * (r - 1) * h + 1; set M : ℕ := s * h
  have hs_ge2 : 2 ≤ s :=
    Nat.succ_le_succ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  set eps0 : ℝ := (d / 4) ^ M / (2 + (M : ℝ)); have heps0_pos : 0 < eps0 := by positivity
  set ξ_Y : ℝ := (eps0 * α_s * m_ratio) ^ ((s - 1) * h - 1) / (((s - 1) * h - 1).factorial : ℝ)
  obtain ⟨ξ₁, n₁, hξ₁_pos, hclaim1⟩ := claim1_same_cluster_chains H hr hd hd16 hα_pos hα_half
    h2α_d2 hε₁_pos hε₁_α hε₁_d4 hε₂_pos hε₂_d4 hε₁_ε₂ hε_key hm_ratio
  have hflex := IsFlexible.of_orderedCriticalChromaticNumber_lt hr hlt
  obtain ⟨Fsizes, hFsizes_pos, hFsizes_sum, hFsizes_til, hFsizes_pert⟩ :=
    exists_flexible_partition_tiling (by omega : 1 ≤ h) hr hflex
  obtain ⟨ξ₂, n₂, hξ₂_pos, hconcat⟩ := exists_orderedChains_concat (h := h) (s₁ := s - 1)
    (s₂ := 1) (α := (d / 4) * m_ratio) (β := min ξ₁ ξ_Y) (by omega) (by omega) le_rfl
    (by positivity) (lt_min hξ₁_pos (by positivity))
  have hFsizes_sum' : ∑ k : Fin r, Fsizes k = (s - 1) * h := by
    rw [hFsizes_sum]; dsimp only [s, r]; rw [Nat.add_sub_cancel]; ring
  set m₂ : ℝ := max 4 (max (1 / α_s) (max (2 / d) (M / (eps0 * α_s))))
  refine ⟨ξ₂, max n₁ (max n₂ (max 1 ⌈m₂ / m_ratio⌉₊)), hξ₂_pos,
    fun n hn G G'' _ hG''_le m T hm_lb hT_ord hT_card hT_reg i j ↦ ?_⟩
  obtain ⟨hm_4, hm_α, hm_2d, hm_key⟩ := m_bounds_of_ge hα_pos heps0_pos hm_ratio hm_lb
    ((le_max_right 1 _).trans ((le_max_right n₂ _).trans ((le_max_right n₁ _).trans hn)))
  have hm_d2 : 1 ≤ (d / 2) * (m : ℝ) := by rw [div_le_iff₀ hd] at hm_2d; linarith only [hm_2d]
  obtain ⟨hAi_sub, hAi_card⟩ := card_filter_A_ge hε₁_pos (by omega : 0 < m) G'' T hT_card hT_reg i
  obtain ⟨A_j, hAj_sub, hAj_card, hAj_prop⟩ :=
    hclaim1 n ((le_max_left _ _).trans hn) G G'' hG''_le T hm_lb hT_ord hT_card hT_reg j
  refine ⟨_, A_j, hAi_sub, hAj_sub, hAi_card, hAj_card, fun x hx y hy ↦ ?_⟩
  have hxTi : x ∈ T i := (mem_filter.mp hx).1
  obtain ⟨hT'_sub, hT'_card_34, hT'_half, hC⟩ := card_filter_C_from_x hε₁_pos hd hd16 hε₁_d4 hε₂_d4
    hε₁_ε₂ hm_4 G'' T hT_card hT_reg hxTi (mem_filter.mp hx).2 (j := j)
  let T' a := if a = i then (T i).erase x else T a ∩ G''.neighborFinset x
  let C := (T' j).filter fun z ↦
    ∀ a ≠ j, (d / 2) * (#(T' a) : ℝ) ≤ (#(G''.neighborFinset z ∩ T' a) : ℝ)
  have hC_card : (d / 2) * (m : ℝ) ≤ (#C : ℝ) := by
    nlinarith only [(mul_le_mul_of_nonneg_right (by linarith only [h2ε₂r_14] :
      7 / 8 ≤ 1 - (r : ℝ) * ε₂) (Nat.cast_nonneg _)).trans hC,
      hT'_card_34 j, hd, Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨C_y, hCy_sub, hy_not_Cy, hCy_card, hCy_chains⟩ := hAj_prop y hy
  have hx_not_C : x ∉ C := fun hxC ↦ by_cases (fun (hji : j = i) ↦ by
    have hxT'j := filter_subset _ _ hxC; rw [hji] at hxT'j; simp [T'] at hxT'j) fun hji ↦
    not_mem_of_strictOrd_ne hT_ord hji (hT'_sub j (filter_subset _ _ hxC)) hxTi
  have hCCy_card : ((d / 4) * m_ratio) * (n : ℝ) ≤ (#(C ∩ C_y) : ℝ) :=
    inter_card_ratio_ge (by positivity) hm_lb (hT_card j) ((filter_subset _ _).trans (hT'_sub j))
      hCy_sub hC_card hCy_card (by linarith only [h2ε₂r_d4])
  have hY_chains : ∀ z ∈ C ∩ C_y, min ξ₁ ξ_Y * (n : ℝ) ^ ((s - 1) * h - 1) ≤
      (#(H.orderedChains G ((s - 1) * h - 1) x z) : ℝ) := fun z hzCCy ↦ by
    have hzT'j : z ∈ T' j := (mem_filter.mp (mem_inter.mp hzCCy).1).1
    have hT'j_2α : 2 * α_s * (m : ℝ) ≤ (#(T' j) : ℝ) - 1 := by
      have := mul_le_mul_of_nonneg_right (by nlinarith only [h2α_d2, hd, hd16] : 2 * α_s ≤ d / 4)
        (Nat.cast_nonneg (α := ℝ) m); linarith only [hT'_card_34 j, hm_d2, this]
    obtain ⟨hT''_sub, hT''_2α, hz_not_T'', hz_adj⟩ := build_T''_from_T'
      (by nlinarith only [h2α_d2, Nat.cast_nonneg (α := ℝ) m] :
        2 * α_s * (m : ℝ) ≤ (d / 2) * ((d / 2) * (m : ℝ))) (by positivity) hG''_le T T' j z
      hzT'j hT'_sub hT'_half hT'j_2α (mem_filter.mp (mem_inter.mp hzCCy).1).2
    let T'' a := if a = j then (T' j).erase z else T' a ∩ G''.neighborFinset z
    obtain ⟨hx_not_T'', hx_adj⟩ := T''_x_props hG''_le T i j x z
    let sizes : Fin r → ℕ := fun a ↦ if a = i then Fsizes i - 1 else Fsizes a
    let tgt : Fin r → ℕ := fun a ↦ if a = j then sizes j + 1 else sizes a
    have hpert_til : H.HasPerfectOrderedTiling (orderedCompleteMultipartite tgt) :=
      hFsizes_pert (fun a ↦ (if a = j then 1 else 0) - (if a = i then 1 else 0))
        (by simp [sum_sub_distrib, sum_ite_eq']) (fun a ↦ by
          have : (2 : ℤ) ≤ h := by exact_mod_cast hr.trans hrh
          rw [abs_le]; split_ifs <;> omega)
        tgt fun a ↦ by
          have hi1 := hFsizes_pos i; dsimp only [tgt, sizes]
          by_cases haj : a = j <;> by_cases hai : a = i <;> by_cases hji : j = i <;>
            simp [haj, hai, hji] <;> omega
    have hFs_eq : ∀ a, Fsizes a = if a = i then sizes i + 1 else sizes a :=
      fun a ↦ by have := hFsizes_pos i; by_cases ha : a = i <;> simp [sizes, ha]; omega
    have hsz : ∑ a : Fin r, sizes a = (s - 1) * h - 1 := by
      rw [sum_update_sub_one Fsizes i (hFsizes_pos i), hFsizes_sum']
    obtain ⟨S, hST'', 𝒮, h𝒮_card, h𝒮_prop⟩ := card_slicing_sets_n_pow_ge hε₁_pos hd hd16 hα_pos
      hα_half hε₁_α hm_ratio hε_key hm_lb hm_α hm_key hG''_le T T'' hT_ord hT_card hT_reg
      hT''_sub hT''_2α sizes (hsz ▸ Nat.le_sub_of_add_le ((by omega : 2 ≤ h).trans
        (Nat.le_mul_of_pos_left h (by omega))))
      (hsz ▸ (Nat.sub_le _ 1).trans (Nat.mul_le_mul_right h (Nat.sub_le s 1)))
    have h𝒮_sub : 𝒮 ⊆ H.orderedChains G ((s - 1) * h - 1) x z := fun X hX ↦
      let ⟨hX_sub, hX_card, hX_fib, hX_adj⟩ := h𝒮_prop X hX
      mem_orderedChains.mpr ⟨hX_card.trans hsz,
        hasPerfectOrderedTilingOn_insert_T'' T T'' S hST'' hT''_sub hT_ord X hX_sub sizes Fsizes
          hX_fib hX_adj x i hxTi hx_not_T'' hx_adj hFs_eq hFsizes_til,
        hasPerfectOrderedTilingOn_insert_T'' T T'' S hST'' hT''_sub hT_ord X hX_sub sizes tgt
          hX_fib hX_adj z j (hT'_sub j hzT'j) hz_not_T'' hz_adj (fun _ ↦ rfl) hpert_til⟩
    rw [hsz] at h𝒮_card; exact (mul_le_mul_of_nonneg_right (min_le_right ξ₁ ξ_Y)
      (by positivity)).trans (h𝒮_card.trans (by exact_mod_cast card_le_card h𝒮_sub))
  exact (show s - 1 + 1 = s by omega) ▸ hconcat n ((le_max_left _ _).trans
    ((le_max_right _ _).trans hn)) H G x y (C ∩ C_y)
    (fun h ↦ hx_not_C (mem_inter.mp h).1) (fun h ↦ hy_not_Cy (mem_inter.mp h).2)
    hCCy_card hY_chains fun z hz ↦ by
      rw [one_mul]; exact (mul_le_mul_of_nonneg_right (min_le_left ξ₁ ξ_Y) (by positivity)).trans
        (hCy_chains z (mem_inter.mp hz).2)

/-- Global cluster-to-cluster absorbing chains: when `3 ≤ r` and `χ_cr^*(H) < r`, between any two
clusters `p, p' : Fin t × Fin ℓ` in `R`, there exist large subsets `A ⊆ C p.1 p.2` and
`A' ⊆ C p'.1 p'.2` joined by `≥ ξ₃ n ^ (2 * s * h - 1)` ordered `(2 * s)`-chains. -/
theorem claim3_all_cluster_chains {h : ℕ} (H : SimpleGraph (Fin h))
    (hr : 3 ≤ H.intervalChromaticNumber)
    (hlt : H.orderedCriticalChromaticNumber < (H.intervalChromaticNumber : ℝ))
    {η' d α_s ε₁ ε₂ m_ratio : ℝ} (hη' : 0 < η') (hd : 0 < d) (hd16 : d ≤ 1 / 16)
    (hα_pos : 0 < α_s) (hα_half : α_s ≤ 1 / 2) (h2α_d2 : 2 * α_s ≤ d ^ 2 / 8)
    (hε₁_pos : 0 < ε₁) (hε₁_α : ε₁ ≤ α_s) (hε₁_d4 : ε₁ ≤ d / 4) (hε₂_pos : 0 < ε₂)
    (hε₂_d4 : ε₂ ≤ d / 4) (hε₁_ε₂ : ε₁ / (d / 2) ≤ ε₂)
    (h2ε₂r_d4 : 2 * ε₂ * (H.intervalChromaticNumber : ℝ) ≤ d / 4)
    (h2ε₂r_14 : 2 * ε₂ * (H.intervalChromaticNumber : ℝ) ≤ 1 / 4) (hε_key : ε₁ / α_s ≤
      (d / 4) ^ ((2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h + 1) * h) /
        (2 + (((2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h + 1) * h :
          ℕ) : ℝ))) (hm_ratio : 0 < m_ratio) :
    let s := 2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h + 1
    ∃ (ξ₃ : ℝ) (n₀ : ℕ), 0 < ξ₃ ∧ ∀ (n : ℕ), n₀ ≤ n → ∀ (t ℓ m : ℕ), 1 ≤ t → 1 ≤ ℓ →
      ∀ (G G'' : SimpleGraph (Fin n)) [DecidableRel G''.Adj],
        G'' ≤ G → ∀ (C : Fin t → Fin ℓ → Finset (Fin n)), m_ratio * (n : ℝ) ≤ (m : ℝ) →
        (∀ a b : Fin t, a < b → ∀ j₁ j₂ : Fin ℓ, ∀ u ∈ C a j₁, ∀ v ∈ C b j₂, u < v) →
        (∀ a : Fin t, ∀ j : Fin ℓ, #(C a j) = m) →
        ∀ [DecidableRel (G''.multipartiteReducedGraph C ε₁ d).Adj],
        (∀ p q : Fin t × Fin ℓ, (G''.multipartiteReducedGraph C ε₁ d).Adj p q → p.1 ≠ q.1) →
        (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1) + η' / 3) *
            (Fintype.card (Fin t × Fin ℓ) : ℝ) ≤
          ((G''.multipartiteReducedGraph C ε₁ d).minDegree : ℝ) →
        ∀ p p' : Fin t × Fin ℓ, ∃ A A' : Finset (Fin n), A ⊆ C p.1 p.2 ∧ A' ⊆ C p'.1 p'.2 ∧
          (1 - ε₁ * (H.intervalChromaticNumber : ℝ)) * (m : ℝ) ≤ (#A : ℝ) ∧
          (1 - ε₁ * (H.intervalChromaticNumber : ℝ)) * (m : ℝ) ≤ (#A' : ℝ) ∧ ∀ x ∈ A, ∀ y ∈ A',
            ξ₃ * (n : ℝ) ^ (2 * s * h - 1) ≤ (#(H.orderedChains G (2 * s * h - 1) x y) : ℝ) := by
  set r := H.intervalChromaticNumber; have hr2 : 2 ≤ H.intervalChromaticNumber := by omega
  have hrh : H.intervalChromaticNumber ≤ h :=
    H.intervalChromaticNumber_le_card.trans_eq (Fintype.card_fin h)
  set s : ℕ := 2 * r * (r - 1) * h + 1
  obtain ⟨ξ₂, n₂, hξ₂_pos, hclaim2⟩ := claim2_clique_cluster_chains H hr2 hlt hd hd16 hα_pos
    hα_half h2α_d2 hε₁_pos hε₁_α hε₁_d4 hε₂_pos hε₂_d4 hε₁_ε₂ h2ε₂r_d4 h2ε₂r_14 hε_key hm_ratio
  obtain ⟨ξ₃, n₃, hξ₃_pos, hconcat⟩ := exists_orderedChains_concat (h := h) (s₁ := s) (s₂ := s)
    (α := (3 / 4) * m_ratio) (β := ξ₂) (by omega) (Nat.succ_pos _) (Nat.succ_pos _)
    (by positivity) hξ₂_pos
  have hε₁_ε₂_le : ε₁ ≤ ε₂ := (by rw [le_div_iff₀ (by positivity)]; nlinarith only [hd, hd16,
    hε₁_pos] : ε₁ ≤ ε₁ / (d / 2)).trans hε₁_ε₂
  refine ⟨ξ₃, max n₂ n₃, hξ₃_pos,
    fun n hn t ℓ m ht hℓ G G'' _ hG''_le C hm_lb hC_ord hC_card _ hR_ne_fst hR_minDeg p p' ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin t × Fin ℓ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact_mod_cast Nat.mul_pos ht hℓ
  have hr_r3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hR_half : (Fintype.card (Fin t × Fin ℓ) : ℝ) / 2 <
      ((G''.multipartiteReducedGraph C ε₁ d).minDegree : ℝ) := by
    have hinv_le : 1 / ((r : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hr_r3])
    rw [div_eq_inv_mul, ← one_div]
    exact (mul_lt_mul_of_pos_right (by linarith only [hinv_le, hη']) hcard_pos).trans_le hR_minDeg
  obtain ⟨U, hpU, hp'U⟩ := exists_common_neighbor_of_minDegree_gt_half
    (G''.multipartiteReducedGraph C ε₁ d) hR_half p p'
  have hroom : ∀ m' < r, (m' : ℝ) * ((1 / ((r : ℝ) - 1) - η' / 3) *
      (Fintype.card (Fin t × Fin ℓ) : ℝ)) < (#(Finset.univ : Finset (Fin t × Fin ℓ)) : ℝ) := by
    intro m' hm'; rw [card_univ, ← mul_assoc]
    refine (mul_lt_mul_of_pos_right ?_ hcard_pos).trans_eq (one_mul _)
    rcases le_or_gt (1 / ((r : ℝ) - 1) - η' / 3) 0 with hsign | hsign
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hsign).trans_lt zero_lt_one
    · have hmul : ((r : ℝ) - 1) * (1 / ((r : ℝ) - 1) - η' / 3) =
          1 - ((r : ℝ) - 1) * (η' / 3) := by field_simp [show (r : ℝ) - 1 ≠ 0 by linarith]
      have hm'1 : (m' : ℝ) ≤ (r : ℝ) - 1 := by
        linarith only [show (m' : ℝ) + 1 ≤ r by exact_mod_cast hm']
      nlinarith only [mul_le_mul_of_nonneg_right hm'1 hsign.le, hmul, hr_r3, hη']
  have ext_c2 : ∀ q : Fin t × Fin ℓ, (G''.multipartiteReducedGraph C ε₁ d).Adj q U →
      ∃ A D : Finset (Fin n), A ⊆ C q.1 q.2 ∧ D ⊆ C U.1 U.2 ∧
        (1 - ε₁ * (r : ℝ)) * (m : ℝ) ≤ (#A : ℝ) ∧ (1 - ε₁ * (r : ℝ)) * (m : ℝ) ≤ (#D : ℝ) ∧
        ∀ x ∈ A, ∀ z ∈ D, ξ₂ * (n : ℝ) ^ (s * h - 1) ≤
          (#(H.orderedChains G (s * h - 1) x z) : ℝ) :=
    fun q hqU ↦ by
      have hcl : (G''.multipartiteReducedGraph C ε₁ d).IsClique
          (({q, U} : Finset (Fin t × Fin ℓ)) : Set (Fin t × Fin ℓ)) := by
        rw [coe_insert, coe_singleton]; exact Set.pairwise_pair.mpr fun _ ↦ ⟨hqU, hqU.symm⟩
      obtain ⟨Q, hqQ, _, hQc, hQcl⟩ := exists_clique_extend (G''.multipartiteReducedGraph C ε₁ d)
        hR_minDeg (subset_univ {q, U}) hcl r (by rw [card_pair hqU.ne]; omega) hroom
      obtain ⟨f, _, hf_mem, hf_ord, hf_adj⟩ := exists_sorted_clique_of_ne_fst hR_ne_fst hQc hQcl
      obtain ⟨iq, hiq⟩ := hf_mem q (hqQ (mem_insert_self _ _))
      obtain ⟨iU, hiU⟩ := hf_mem U (hqQ (mem_insert_of_mem (mem_singleton_self _)))
      simpa only [hiq, hiU] using hclaim2 n ((le_max_left _ _).trans hn) G G'' hG''_le
        (fun a ↦ C (f a).1 (f a).2) hm_lb
        (fun a b hab u hu v hv ↦ hC_ord _ _ (hf_ord a b hab) _ _ u hu v hv)
        (fun a ↦ hC_card (f a).1 (f a).2) (fun a b hab ↦ (hf_adj a b hab).2) iq iU
  obtain ⟨A, D, hA_sub, hD_sub, hA_card, hD_card, hAD⟩ := ext_c2 p hpU
  obtain ⟨A', D', hA'_sub, hD'_sub, hA'_card, hD'_card, hA'D'⟩ := ext_c2 p' hp'U
  refine ⟨A, A', hA_sub, hA'_sub, hA_card, hA'_card, fun x hx y hy ↦ ?_⟩
  have hDD'_card : ((3 / 4) * m_ratio) * (n : ℝ) ≤ (#(D ∩ D') : ℝ) :=
    inter_card_ratio_ge (by norm_num) hm_lb (hC_card U.1 U.2) hD_sub hD'_sub hD_card hD'_card
      (by linarith only [(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε₁_ε₂_le
        (by norm_num)) (Nat.cast_nonneg (α := ℝ) r)).trans h2ε₂r_14])
  have disj_fst : ∀ {q : Fin t × Fin ℓ} {z : Fin n},
      (G''.multipartiteReducedGraph C ε₁ d).Adj q U → z ∈ C q.1 q.2 → z ∉ C U.1 U.2 :=
    fun hqU hz hzU ↦ (lt_or_gt_of_ne (hR_ne_fst _ _ hqU)).elim
      (fun h ↦ lt_irrefl _ (hC_ord _ _ h _ _ _ hz _ hzU))
      (fun h ↦ lt_irrefl _ (hC_ord _ _ h _ _ _ hzU _ hz))
  exact (show s + s = 2 * s by ring) ▸ hconcat n ((le_max_right _ _).trans hn) H G x y (D ∩ D')
    (fun h ↦ disj_fst hpU (hA_sub hx) (hD_sub (mem_inter.mp h).1))
    (fun h ↦ disj_fst hp'U (hA'_sub hy) (hD'_sub (mem_inter.mp h).2))
    hDD'_card (fun z hz ↦ hAD x hx z (mem_inter.mp hz).1)
    (fun z hz ↦ hA'D' y hy z (mem_inter.mp hz).2)

/-- Local-barrier cluster gadget around a vertex `x` (valid for all `2 ≤ r`): for any `x` with
`Gp.degree x ≥ (1 - 1/(r - 1) + η'/2) n`, finds `i : Fin (r + 1)`, `j : Fin r`, an `r`-clique `T`
in `R` strictly ordered around `x`, and pairwise `(ε₂, d/2)`-regular subsets `T' k`. -/
theorem exists_localBarrier_clusters_around_vertex {r t ℓ m n : ℕ} (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ)
    (hm : 0 < m) {η d ε₁ ε₂ : ℝ} (hη : 0 < η) (hd : 0 < d) (hε₁_pos : 0 < ε₁)
    (hε₁_d4 : ε₁ ≤ d / 4) (hε₁_η : ε₁ ≤ min η (1 / 2) / 100)
    (hε₁_ε₂ : ε₁ / (min η (1 / 2) / 100) ≤ ε₂) (ht_ge : 6 / min η (1 / 2) ≤ (t : ℝ))
    (G G'' : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel G''.Adj]
    (hG''_le : G'' ≤ deleteIntraIntervalEdges G (nearlyBalancedIntervals n t))
    (W0 : Fin t → Finset (Fin n)) (C : Fin t → Fin ℓ → Finset (Fin n))
    (hC_disj : ∀ k : Fin t, (Set.univ : Set (Fin ℓ)).PairwiseDisjoint (C k))
    (hW0_union : ∀ k : Fin t, W0 k ∪ Finset.univ.biUnion (C k) = nearlyBalancedIntervals n t k)
    (hW0_card : ∀ k : Fin t, (#(W0 k) : ℝ) ≤ ε₁ * (n : ℝ) / (t : ℝ))
    (hC_card : ∀ k : Fin t, ∀ a : Fin ℓ, #(C k a) = m)
    [DecidableRel (G''.multipartiteReducedGraph C ε₁ d).Adj]
    (hR_minDeg : (1 - 1 / ((r : ℝ) - 1) + min η (1 / 2) / 3) * (Fintype.card (Fin t × Fin ℓ) : ℝ) ≤
      ((G''.multipartiteReducedGraph C ε₁ d).minDegree : ℝ)) (x : Fin n)
    (hx_deg : (1 - 1 / ((r : ℝ) - 1) + min η (1 / 2) / 2) * (n : ℝ) ≤
      ((deleteIntraIntervalEdges G (nearlyBalancedIntervals n t)).degree x : ℝ)) :
    ∃ (T : Fin r → Fin t × Fin ℓ) (i : Fin (r + 1)) (j : Fin r) (T' : Fin r → Finset (Fin n)),
      (∀ a b : Fin r, a < b → ∀ u ∈ C (T a).1 (T a).2, ∀ v ∈ C (T b).1 (T b).2, u < v) ∧
      (∀ a : Fin r, a.1 < i.1 → ∀ u ∈ C (T a).1 (T a).2, u < x) ∧
      (∀ a : Fin r, i.1 ≤ a.1 → ∀ u ∈ C (T a).1 (T a).2, x < u) ∧
      (∀ a : Fin r, T' a ⊆ C (T a).1 (T a).2) ∧ T' j = C (T j).1 (T j).2 ∧
      (∀ a : Fin r, (min η (1 / 2) / 100) * (m : ℝ) ≤ (#(T' a) : ℝ)) ∧
      (∀ a : Fin r, a ≠ j → ∀ u ∈ T' a, G.Adj x u) ∧
      (∀ a b : Fin r, a ≠ b → G''.IsUniform ε₁ (C (T a).1 (T a).2) (C (T b).1 (T b).2) ∧
        d ≤ (G''.edgeDensity (C (T a).1 (T a).2) (C (T b).1 (T b).2) : ℝ)) ∧
      (∀ a b : Fin r, a ≠ b →
        G''.IsUniform ε₂ (T' a) (T' b) ∧ d / 2 ≤ (G''.edgeDensity (T' a) (T' b) : ℝ)) := by
  set η' : ℝ := min η (1 / 2); set Gp := deleteIntraIntervalEdges G (nearlyBalancedIntervals n t)
  have hη'_pos : 0 < η' := lt_min hη (by norm_num); have hη'_half : η' ≤ 1 / 2 := min_le_right _ _
  have ht_pos : 0 < t := Nat.cast_pos.mp ((div_pos (by norm_num) hη'_pos).trans_le ht_ge)
  have hW_disj := nearlyBalancedIntervals_pairwiseDisjoint n t
  have hW_union := nearlyBalancedIntervals_biUnion (n := n) ht_pos
  have hCW : ∀ k a, C k a ⊆ nearlyBalancedIntervals n t k := fun k a ↦
    (subset_biUnion_of_mem (C k) (mem_univ a)).trans (subset_union_right.trans (hW0_union k).subset)
  obtain ⟨k₀, -, hk₀⟩ := mem_biUnion.mp (hW_union.symm ▸ mem_univ x)
  have hVcard_eq : (Fintype.card (Fin t × Fin ℓ) : ℝ) = (t : ℝ) * (ℓ : ℝ) := by simp
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin t × Fin ℓ) : ℝ) := by
    rw [hVcard_eq]; exact_mod_cast Nat.mul_pos ht_pos hℓ
  have htℓm_n : (Fintype.card (Fin t × Fin ℓ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have hdisj : (Set.univ : Set (Fin t × Fin ℓ)).PairwiseDisjoint (fun p ↦ C p.1 p.2) :=
      fun p _ q _ hne ↦ by_cases (fun (h : p.1 = q.1) ↦ by
        change Disjoint (C p.1 p.2) (C q.1 q.2); rw [h]
        exact hC_disj q.1 (Set.mem_univ _) (Set.mem_univ _) fun h2 ↦ hne (Prod.ext h h2))
        fun h ↦ (hW_disj (Set.mem_univ _) (Set.mem_univ _) h).mono (hCW _ _) (hCW _ _)
    have hc : #((Finset.univ : Finset (Fin t × Fin ℓ)).biUnion fun p ↦ C p.1 p.2) =
        Fintype.card (Fin t × Fin ℓ) * m := by
      rw [card_biUnion (by simpa [coe_univ] using hdisj)]; simp [hC_card, Fintype.card_prod]
    exact_mod_cast hc ▸
      (card_le_card (subset_univ _)).trans_eq (card_univ.trans (Fintype.card_fin n))
  have hr_r2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hinv_le1 : 1 / ((r : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  let nbrX := Gp.neighborFinset x
  let Nstar := Finset.univ.filter fun p : Fin t × Fin ℓ ↦
    (η' / 100) * (m : ℝ) ≤ (#(C p.1 p.2 ∩ nbrX) : ℝ)
  have hNstar_ne_k₀ : ∀ p ∈ Nstar, p.1 ≠ k₀ := fun p hp hEq ↦ by
    have hge := (mem_filter.mp hp).2
    rw [eq_empty_iff_forall_notMem.mpr (fun u hu ↦
      let hadj := (Gp.mem_neighborFinset x u).mp (mem_inter.mp hu).2
      isIndepSet_deleteIntraIntervalEdges G _ k₀ hk₀
        (hEq ▸ hCW _ _ (mem_inter.mp hu).1) hadj.ne hadj), card_empty, Nat.cast_zero] at hge
    linarith only [hge, show 0 < (η' / 100) * (m : ℝ) by positivity]
  have hNstar_card : (1 - 1 / ((r : ℝ) - 1) + η' / 3) * (Fintype.card (Fin t × Fin ℓ) : ℝ) ≤
      (#Nstar : ℝ) := by
    have hdeg_le : (Gp.degree x : ℝ) ≤ ∑ k : Fin t, (#(W0 k) : ℝ) +
        ∑ p : Fin t × Fin ℓ, (#(C p.1 p.2 ∩ nbrX) : ℝ) := by
      rw [← Gp.card_neighborFinset_eq_degree]
      refine (Nat.cast_le.mpr ((card_le_card fun y hy ↦ ?_).trans
        ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le)))).trans_eq
        (by push_cast; rfl)
      obtain ⟨k, -, hyWk⟩ := mem_biUnion.mp (hW_union ▸ mem_univ y)
      rw [← hW0_union k, mem_union] at hyWk
      exact hyWk.elim (fun h ↦ mem_union_left _ (mem_biUnion.mpr ⟨k, mem_univ _, h⟩)) fun h ↦
        let ⟨a, _, ha⟩ := mem_biUnion.mp h
        mem_union_right _ (mem_biUnion.mpr ⟨(k, a), mem_univ _, mem_inter.mpr ⟨ha, hy⟩⟩)
    have hW0_sum : ∑ k : Fin t, (#(W0 k) : ℝ) ≤ ε₁ * (n : ℝ) := (sum_le_sum fun k _ ↦ hW0_card k
      ).trans_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ht_pos.ne')])
    have hsum_split : ∑ p : Fin t × Fin ℓ, (#(C p.1 p.2 ∩ nbrX) : ℝ) ≤ (#Nstar : ℝ) * (m : ℝ) +
        (Fintype.card (Fin t × Fin ℓ) : ℝ) * ((η' / 100) * (m : ℝ)) :=
      (sum_le_sum fun p _ ↦ show (#(C p.1 p.2 ∩ nbrX) : ℝ) ≤ (if p ∈ Nstar then (m : ℝ) else 0) +
          (η' / 100) * (m : ℝ) by
        split_ifs with hp
        · linarith only [show (#(C p.1 p.2 ∩ nbrX) : ℝ) ≤ (m : ℝ) from by
            exact_mod_cast (card_le_card inter_subset_left).trans_eq (hC_card p.1 p.2),
            show (0 : ℝ) ≤ (η' / 100) * (m : ℝ) by positivity]
        · linarith only [(lt_of_not_ge fun h ↦ hp (mem_filter.mpr ⟨mem_univ _, h⟩)).le]).trans_eq
        (by rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, filter_mem_eq_inter,
          univ_inter, sum_const, nsmul_eq_mul, sum_const, card_univ, nsmul_eq_mul])
    have hNm_lb : (1 - 1 / ((r : ℝ) - 1) + η' / 3) * (n : ℝ) ≤ (#Nstar : ℝ) * (m : ℝ) := by
      linarith only [hx_deg, hdeg_le, hW0_sum, hsum_split, (by nlinarith only [htℓm_n, hη'_pos] :
          (Fintype.card (Fin t × Fin ℓ) : ℝ) * ((η' / 100) * (m : ℝ)) ≤ (η' / 100) * (n : ℝ)),
        mul_le_mul_of_nonneg_right hε₁_η (Nat.cast_nonneg (α := ℝ) n), mul_le_mul_of_nonneg_right
          (by linarith only [hη'_pos] : η' / 3 + η' / 100 + η' / 100 ≤ η' / 2)
          (Nat.cast_nonneg (α := ℝ) n)]
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left htℓm_n
      (by linarith only [hinv_le1, hη'_pos])).trans_eq' (by ring) |>.trans hNm_lb)
      (Nat.cast_pos.mpr hm)
  have hroom0 : ∀ m' < r - 1, (m' : ℝ) * ((1 / ((r : ℝ) - 1) - η' / 3) *
      (Fintype.card (Fin t × Fin ℓ) : ℝ)) < (#Nstar : ℝ) := fun m' hm' ↦ by
    rw [← mul_assoc]; refine (mul_lt_mul_of_pos_right ?_ hcard_pos).trans_le hNstar_card
    rcases le_or_gt (1 / ((r : ℝ) - 1) - η' / 3) 0 with hsign | hsign
    · linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m') hsign, hinv_le1, hη'_pos]
    · have hm'_le : (m' : ℝ) ≤ (r : ℝ) - 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Nat.cast_sub hr]; exact_mod_cast (by omega)
      have h2 : ((r : ℝ) - 2) * (1 / ((r : ℝ) - 1) - η' / 3) =
          1 - 1 / ((r : ℝ) - 1) - ((r : ℝ) - 2) * (η' / 3) := by
        field_simp [show (r : ℝ) - 1 ≠ 0 by linarith]; ring
      nlinarith only [mul_le_mul_of_nonneg_right hm'_le hsign.le, h2, hr_r2, hη'_pos]
  obtain ⟨Q₀, -, hQ₀N, hQ₀c, hQ₀cl⟩ := exists_clique_extend (G''.multipartiteReducedGraph C ε₁ d)
    hR_minDeg (empty_subset Nstar) (by simp) (r - 1) (by simp) hroom0
  let avail := (Finset.univ.filter fun p : Fin t × Fin ℓ ↦ p.1 ≠ k₀).filter fun p ↦
    ∀ u ∈ Q₀, (G''.multipartiteReducedGraph C ε₁ d).Adj u p
  have havail_pos : 0 < #avail := by
    let badK := Finset.univ.filter fun p : Fin t × Fin ℓ ↦ p.1 = k₀
    let badDeg := Q₀.biUnion fun u ↦ ((G''.multipartiteReducedGraph C ε₁ d).neighborFinset u)ᶜ
    have hcov : (Finset.univ : Finset (Fin t × Fin ℓ)) ⊆ avail ∪ (badK ∪ badDeg) := fun p _ ↦
      by_cases (fun (h1 : p.1 = k₀) ↦ mem_union_right _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_univ _, h1⟩))) fun h1 ↦ by_cases (fun (h2 : ∀ u ∈ Q₀,
        (G''.multipartiteReducedGraph C ε₁ d).Adj u p) ↦ mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩)) fun h2 ↦ by
        push Not at h2; obtain ⟨u, huQ, _⟩ := h2
        exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨u, huQ,
          mem_compl.mpr (by rwa [(G''.multipartiteReducedGraph C ε₁ d).mem_neighborFinset])⟩))
    have hbadK_le : (#badK : ℝ) ≤ (η' / 6) * (Fintype.card (Fin t × Fin ℓ) : ℝ) := by
      have hc : (#badK : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (card_le_card (fun ⟨_, a⟩ hk ↦
        mem_image.mpr ⟨a, mem_univ _, Prod.ext (mem_filter.mp hk).2.symm rfl⟩ :
        badK ⊆ Finset.univ.image fun a : Fin ℓ ↦ (k₀, a))).trans (card_image_le.trans (by simp))
      rw [hVcard_eq]
      nlinarith only [hc, (div_le_iff₀ hη'_pos).mp ht_ge, Nat.cast_nonneg (α := ℝ) ℓ]
    have hbadDeg_le : (#badDeg : ℝ) ≤
        (1 - ((r : ℝ) - 1) * (η' / 3)) * (Fintype.card (Fin t × Fin ℓ) : ℝ) := by
      have h1 : (#badDeg : ℝ) ≤ ∑ u ∈ Q₀, ((Fintype.card (Fin t × Fin ℓ) -
          (G''.multipartiteReducedGraph C ε₁ d).degree u : ℕ) : ℝ) := by
        exact_mod_cast card_biUnion_le.trans (sum_le_sum fun u _ ↦ by
          rw [card_compl, (G''.multipartiteReducedGraph C ε₁ d).card_neighborFinset_eq_degree])
      have h2 := h1.trans (sum_compl_degree_le (G''.multipartiteReducedGraph C ε₁ d) hR_minDeg Q₀)
      rw [hQ₀c, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, ← mul_assoc] at h2
      rwa [show ((r : ℝ) - 1) * (1 / ((r : ℝ) - 1) - η' / 3) =
        1 - ((r : ℝ) - 1) * (η' / 3) by field_simp [show (r : ℝ) - 1 ≠ 0 by linarith]] at h2
    have h1 := card_le_card hcov; rw [card_univ] at h1
    have := card_union_le avail (badK ∪ badDeg); have := card_union_le badK badDeg
    by_contra hav; nlinarith only [show (Fintype.card (Fin t × Fin ℓ) : ℝ) ≤ (#badK : ℝ) +
      (#badDeg : ℝ) from by exact_mod_cast (by omega : Fintype.card (Fin t × Fin ℓ) ≤ #badK +
        #badDeg), hbadK_le, hbadDeg_le, hcard_pos, hr_r2, hη'_pos]
  obtain ⟨v_last, hv_mem⟩ := card_pos.mp havail_pos
  have hv_ne_k₀ : v_last.1 ≠ k₀ := (mem_filter.mp (mem_filter.mp hv_mem).1).2
  have hv_adj := (mem_filter.mp hv_mem).2
  have hR_ne_fst : ∀ p q : Fin t × Fin ℓ, (G''.multipartiteReducedGraph C ε₁ d).Adj p q →
      p.1 ≠ q.1 := fun p q ↦ multipartiteReducedGraph_ne_fst_of_adj hd hCW
    fun k u hu v hv hne hadj ↦ isIndepSet_deleteIntraIntervalEdges G _ k hu hv hne (hG''_le hadj)
  obtain ⟨T, hT_Q, hQ_T, hT_ord_fst, hT_adj⟩ := exists_sorted_clique_of_ne_fst (k := r) hR_ne_fst
    (by rw [card_insert_of_notMem fun h ↦ (G''.multipartiteReducedGraph C ε₁ d).loopless.irrefl
      v_last (hv_adj v_last h), hQ₀c]; omega)
    (coe_insert v_last Q₀ ▸ hQ₀cl.insert fun u hu _ ↦ (hv_adj u hu).symm)
  obtain ⟨j, hj⟩ := hQ_T v_last (mem_insert_self _ _)
  let iVal : ℕ := #(Finset.univ.filter fun a : Fin r ↦ (T a).1 < k₀)
  let i : Fin (r + 1) := ⟨iVal, (card_filter_le _ _).trans_lt (by simp)⟩
  have hT_ne_k₀ : ∀ a, (T a).1 ≠ k₀ := fun a ↦
    (mem_insert.mp (hT_Q a)).elim (· ▸ hv_ne_k₀) fun h ↦ hNstar_ne_k₀ _ (hQ₀N h)
  have hT_sm : StrictMono fun a ↦ (T a).1 := fun _ _ h ↦ hT_ord_fst _ _ h
  have ha_lt_i : ∀ a : Fin r, a.1 < i.1 ↔ (T a).1 < k₀ := fun a ↦ by
    by_cases hk : (T a).1 < k₀
    · have hle := card_le_card (fun b hb ↦ mem_filter.mpr ⟨mem_univ _,
        (hT_sm.monotone (mem_Iic.mp hb)).trans_lt hk⟩ :
        Iic a ⊆ Finset.univ.filter fun b : Fin r ↦ (T b).1 < k₀)
      rw [Fin.card_Iic] at hle; exact iff_of_true (by change a.1 < iVal; omega) hk
    · have hle := card_le_card (fun b hb ↦ mem_Iio.mpr (hT_sm.lt_iff_lt.mp
        ((mem_filter.mp hb).2.trans (lt_of_le_of_ne (not_lt.mp hk) (hT_ne_k₀ a).symm))) :
        (Finset.univ.filter fun b : Fin r ↦ (T b).1 < k₀) ⊆ Iio a)
      rw [Fin.card_Iio] at hle; exact iff_of_false (by change ¬ a.1 < iVal; omega) hk
  let T' a := if a = j then C (T j).1 (T j).2 else C (T a).1 (T a).2 ∩ nbrX
  have hT'_sub : ∀ a, T' a ⊆ C (T a).1 (T a).2 := fun a ↦ by
    dsimp only [T']; split_ifs with ha; exacts [ha ▸ Subset.rfl, inter_subset_left]
  have hT'_card : ∀ a, (η' / 100) * (m : ℝ) ≤ (#(T' a) : ℝ) := fun a ↦ by
    dsimp only [T']; split_ifs with ha
    · rw [hC_card (T j).1 (T j).2]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [hη'_half])
    · refine (mem_filter.mp (hQ₀N ((mem_insert.mp (hT_Q a)).elim (fun hEq ↦ absurd
        (congrArg Prod.fst (hEq.trans hj.symm)) (hT_sm.injective.ne ha)) id))).2
  have h2ε₁_ε₂ : max (ε₁ / (η' / 100)) (2 * ε₁) ≤ ε₂ := max_le hε₁_ε₂ ((by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hη'_half, hε₁_pos] :
      2 * ε₁ ≤ ε₁ / (η' / 100)).trans hε₁_ε₂)
  refine ⟨T, i, j, T', fun a b hab u hu v hv ↦ nearlyBalancedIntervals_strictOrd n t
    (hT_ord_fst a b hab) (hCW _ _ hu) (hCW _ _ hv),
    fun a hai u hu ↦ nearlyBalancedIntervals_strictOrd n t ((ha_lt_i a).mp hai) (hCW _ _ hu) hk₀,
    fun a hai u hu ↦ nearlyBalancedIntervals_strictOrd n t (lt_of_le_of_ne (not_lt.mp fun hlt ↦
      hai.not_gt ((ha_lt_i a).mpr hlt)) (hT_ne_k₀ a).symm) hk₀ (hCW _ _ hu),
    hT'_sub, by simp [T'], hT'_card, fun a haj u hu ↦ ?_, fun a b hab ↦ (hT_adj a b hab).2,
    fun a b hab ↦ ?_⟩
  · simp only [T', ite_eq_right_iff.mpr (fun h ↦ absurd h haj)] at hu
    exact deleteIntraIntervalEdges_le G _ ((Gp.mem_neighborFinset x u).mp (mem_inter.mp hu).2)
  · obtain ⟨hunif, hdens⟩ := (hT_adj a b hab).2
    have hca := (hC_card (T a).1 (T a).2).symm ▸ hT'_card a
    have hcb := (hC_card (T b).1 (T b).2).symm ▸ hT'_card b
    exact ⟨(hunif.slicing hε₁_η (hT'_sub a) (hT'_sub b) hca hcb).mono h2ε₁_ε₂, by
      linarith only [hdens, (abs_lt.mp (abs_edgeDensity_sub_lt_of_isUniform hunif hε₁_η
        (hT'_sub a) (hT'_sub b) hca hcb)).1, hε₁_d4, hd]⟩

/-- Vertex-to-cluster absorbing chains (valid for all `2 ≤ r` with `¬ HasLocalBarrier H` and
`χ_cr^*(H) < r`): for every vertex `x` of high `Gp`-degree, there exists a cluster `C p.1 p.2` and
a large subset `A ⊆ C p.1 p.2` (`#A ≥ (1 - ε₂ r) m`) joined to `x` by `≥ ξ₄ n ^ (s * h - 1)`
ordered `s`-chains. -/
theorem claim4_vertex_to_cluster_chains {h : ℕ} (H : SimpleGraph (Fin h))
    (hr : 2 ≤ H.intervalChromaticNumber) (hnf : ¬ HasLocalBarrier H)
    (hlt : H.orderedCriticalChromaticNumber < (H.intervalChromaticNumber : ℝ))
    {η d α_s ε₁ ε₂ m_ratio : ℝ} (hη : 0 < η) (hd : 0 < d) (hd16 : d ≤ 1 / 16)
    (hα_pos : 0 < α_s) (hα_half : α_s ≤ 1 / 2)
    (h2α_dη : 2 * α_s ≤ (d / 4) * (min η (1 / 2) / 100))
    (hε₁_pos : 0 < ε₁) (hε₁_α : ε₁ ≤ α_s) (hε₁_d4 : ε₁ ≤ d / 4) (hε₁_η : ε₁ ≤ min η (1 / 2) / 100)
    (hε₂_pos : 0 < ε₂) (hε₂_d4 : ε₂ ≤ d / 4) (hε₁_ε₂ : ε₁ / (min η (1 / 2) / 100) ≤ ε₂)
    (hε_key : ε₁ / α_s ≤
      (d / 4) ^ ((2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h + 1) * h) /
        (2 + (((2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h + 1) * h :
          ℕ) : ℝ))) (hm_ratio : 0 < m_ratio) :
    let r := H.intervalChromaticNumber
    let s := 2 * r * (r - 1) * h + 1
    ∃ (ξ₄ : ℝ) (n₀ : ℕ), 0 < ξ₄ ∧ ∀ (n : ℕ), n₀ ≤ n →
      ∀ (t ℓ m : ℕ), 6 / min η (1 / 2) ≤ (t : ℝ) → 1 ≤ ℓ →
      ∀ (G G'' : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel G''.Adj],
        G'' ≤ deleteIntraIntervalEdges G (nearlyBalancedIntervals n t) →
        ∀ (W0 : Fin t → Finset (Fin n)) (C : Fin t → Fin ℓ → Finset (Fin n)),
        m_ratio * (n : ℝ) ≤ (m : ℝ) →
        (∀ k : Fin t, (Set.univ : Set (Fin ℓ)).PairwiseDisjoint (C k)) →
        (∀ k : Fin t, W0 k ∪ Finset.univ.biUnion (C k) = nearlyBalancedIntervals n t k) →
        (∀ k : Fin t, (#(W0 k) : ℝ) ≤ ε₁ * (n : ℝ) / (t : ℝ)) →
        (∀ k : Fin t, ∀ a : Fin ℓ, #(C k a) = m) →
        ∀ [DecidableRel (G''.multipartiteReducedGraph C ε₁ d).Adj],
        (1 - 1 / ((r : ℝ) - 1) + min η (1 / 2) / 3) * (Fintype.card (Fin t × Fin ℓ) : ℝ) ≤
          ((G''.multipartiteReducedGraph C ε₁ d).minDegree : ℝ) → ∀ x : Fin n,
        (1 - 1 / ((r : ℝ) - 1) + min η (1 / 2) / 2) * (n : ℝ) ≤
          ((deleteIntraIntervalEdges G (nearlyBalancedIntervals n t)).degree x : ℝ) →
        ∃ (p : Fin t × Fin ℓ) (A : Finset (Fin n)), A ⊆ C p.1 p.2 ∧
          (1 - ε₂ * (r : ℝ)) * (m : ℝ) ≤ (#A : ℝ) ∧
          ∀ y ∈ A, ξ₄ * (n : ℝ) ^ (s * h - 1) ≤ (#(H.orderedChains G (s * h - 1) x y) : ℝ) := by
  set r := H.intervalChromaticNumber; set η' : ℝ := min η (1 / 2)
  have hrh : r ≤ h := H.intervalChromaticNumber_le_card.trans_eq (Fintype.card_fin h)
  set s : ℕ := 2 * r * (r - 1) * h + 1; set M : ℕ := s * h
  have hη'_pos : 0 < η' := lt_min hη (by norm_num); have hη'_half : η' ≤ 1 / 2 := min_le_right _ _
  set eps0 : ℝ := (d / 4) ^ M / (2 + (M : ℝ)); have heps0_pos : 0 < eps0 := by positivity
  set ξ₄ : ℝ := (eps0 * α_s * m_ratio) ^ (s * h - 1) / ((s * h - 1).factorial : ℝ)
  have hflex := IsFlexible.of_orderedCriticalChromaticNumber_lt hr hlt
  have hFsizes_til := hasPerfectOrderedTiling_flexibleBaseSizes hflex
  have hFsizes_sum : ∑ a : Fin r, flexibleBaseSizes H a = (s - 1) * h := by
    rw [sum_flexibleBaseSizes hflex]; dsimp only [s, r]; rw [Nat.add_sub_cancel]; ring
  set m₄ : ℝ := max 4 (max (1 / α_s) (max (200 / η') (M / (eps0 * α_s))))
  refine ⟨ξ₄, max 1 ⌈m₄ / m_ratio⌉₊, by positivity, fun n hn t ℓ m ht_ge hℓ G G'' _ _ hG''_le
      W0 C hm_lb hC_disj hW0_union hW0_card hC_card _ hR_minDeg x hx_deg ↦ ?_⟩
  obtain ⟨hm4, hm_α, hm_200, hm_key⟩ :=
    m_bounds_of_ge hα_pos heps0_pos hm_ratio hm_lb ((le_max_right 1 _).trans hn)
  have hm_pos : 0 < m := by omega
  have hm_η : 1 ≤ (η' / 200) * (m : ℝ) := by rw [div_le_iff₀ hη'_pos] at hm_200; linarith
  obtain ⟨T, i, j, T', hT_ord, hx_lt, hx_gt, hT'_sub, hT'j_eq, hT'_card, hx_adj_T', hC_reg,
    hT'_reg⟩ := exists_localBarrier_clusters_around_vertex hr hℓ hm_pos hη hd hε₁_pos hε₁_d4
      hε₁_η hε₁_ε₂ ht_ge G G'' hG''_le W0 C hC_disj hW0_union hW0_card hC_card hR_minDeg x hx_deg
  let CT : Fin r → Finset (Fin n) := fun a ↦ C (T a).1 (T a).2
  have hT'_ne : ∀ a, (T' a).Nonempty := fun a ↦ card_pos.mp (Nat.cast_pos.mp
    ((mul_pos (div_pos hη'_pos (by norm_num)) (Nat.cast_pos.mpr hm_pos)).trans_le (hT'_card a)))
  have hA_card : (1 - ε₂ * (r : ℝ)) * (m : ℝ) ≤ (#((T' j).filter fun y ↦ ∀ a ≠ j,
      (d / 2 - ε₂) * (#(T' a) : ℝ) ≤ (#(G''.neighborFinset y ∩ T' a) : ℝ)) : ℝ) := by
    simpa [hT'j_eq, hC_card, mul_comm (r : ℝ) ε₂] using card_filter_forall_degree_ge_of_isUniform
      hε₂_pos G'' (T' j) T' j (hT'_ne j) (fun a _ ↦ hT'_ne a) fun a ha ↦ hT'_reg j a ha.symm
  obtain ⟨c, v, hc, hv_fib, hv_no⟩ :=
    not_hasLocalBarrier_iff.mp hnf i (i.succAbove j) (Fin.succAbove_ne i j).symm
  let Vsize : Fin r → ℕ := fun a ↦ #(Finset.univ.filter fun w : Fin h ↦ c w = i.succAbove a)
  have hV_sum : ∑ a : Fin r, Vsize a = h - 1 := by
    have htot := card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
      (t := Finset.univ) fun _ _ ↦ mem_univ _
    rw [Fin.sum_univ_succAbove _ i, hv_fib, card_singleton, card_univ, Fintype.card_fin] at htot
    change h = 1 + ∑ a : Fin r, Vsize a at htot; omega
  let sizes : Fin r → ℕ := fun a ↦ flexibleBaseSizes H a + Vsize a
  let tgt : Fin r → ℕ := fun a ↦ if a = j then sizes j + 1 else sizes a
  have hsizes_sum : ∑ a : Fin r, sizes a = s * h - 1 := by
    rw [sum_add_distrib, hFsizes_sum, hV_sum]; have : 1 ≤ h := by omega
    rw [show (s - 1) * h + (h - 1) = (s - 1) * h + h - 1 by omega, ← Nat.add_one_mul,
      Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have hN_pos : 1 ≤ ∑ a : Fin r, sizes a := by
    have : 2 ≤ s * h := (hr.trans hrh).trans (Nat.le_mul_of_pos_left h (by omega)); omega
  have htgt_til : H.HasPerfectOrderedTiling (orderedCompleteMultipartite tgt) := by
    have htil := hasPerfectOrderedTiling_flexibleBaseSizes_mul_add_nat hflex (t := 1) (ℓ := 1)
      (s := fun a ↦ Vsize a + if a = j then 1 else 0) le_rfl (by
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
        rw [show ∑ x : Fin H.intervalChromaticNumber, Vsize x = h - 1 from hV_sum]; omega)
    rwa [show (fun a : Fin r ↦ 1 * flexibleBaseSizes H a + (Vsize a + if a = j then 1 else 0)) =
      tgt from funext fun a ↦ by
        dsimp only [tgt, sizes]; rw [one_mul]
        split_ifs with h; exacts [h ▸ (Nat.add_assoc _ _ _).symm, rfl]] at htil
  refine ⟨T j, _, (filter_subset _ _).trans (hT'j_eq ▸ Subset.rfl), hA_card, fun y hy ↦ ?_⟩
  have hyT'j : y ∈ T' j := (mem_filter.mp hy).1
  have hG''_G : G'' ≤ G := hG''_le.trans (deleteIntraIntervalEdges_le G _)
  have hT'j_2α : 2 * α_s * (m : ℝ) ≤ (#(T' j) : ℝ) - 1 := by
    rw [hT'j_eq, hC_card (T j).1 (T j).2]; nlinarith only [mul_le_of_le_one_left
      (Nat.cast_nonneg (α := ℝ) m) (by linarith only [hη'_half] : η' / 100 ≤ 1), hm_η,
      h2α_dη.trans (mul_le_mul_of_nonneg_right (by linarith only [hd16] : d / 4 ≤ 1 / 2)
        (by positivity))]
  obtain ⟨hT''_sub, hT''_2α, hy_not_T'', hy_adj⟩ := build_T''_from_T'
    (by nlinarith only [h2α_dη, Nat.cast_nonneg (α := ℝ) m] :
      2 * α_s * (m : ℝ) ≤ (d / 4) * (η' / 100 * (m : ℝ))) (by positivity) hG''_G CT T' j y hyT'j
    hT'_sub hT'_card hT'j_2α fun a ha ↦ (mul_le_mul_of_nonneg_right (by linarith only [hε₂_d4])
      (Nat.cast_nonneg _)).trans ((mem_filter.mp hy).2 a ha)
  let T'' a := if a = j then (T' j).erase y else T' a ∩ G''.neighborFinset y
  obtain ⟨S, hST'', 𝒮, h𝒮_card, h𝒮_prop⟩ := card_slicing_sets_n_pow_ge hε₁_pos hd hd16 hα_pos
    hα_half hε₁_α hm_ratio hε_key hm_lb hm_α hm_key hG''_G CT T'' hT_ord
    (fun a ↦ hC_card (T a).1 (T a).2) hC_reg hT''_sub hT''_2α sizes hN_pos
    (by rw [hsizes_sum]; exact Nat.sub_le _ 1)
  have h𝒮_sub : 𝒮 ⊆ H.orderedChains G (s * h - 1) x y := fun X hX ↦ by
    classical
    obtain ⟨hX_sub, hX_card, hX_fib, hX_adj⟩ := h𝒮_prop X hX
    have hY_til := hasPerfectOrderedTilingOn_insert_T'' CT T'' S hST'' hT''_sub hT_ord X hX_sub
      sizes tgt hX_fib hX_adj y j (hT'_sub j hyT'j) hy_not_T'' hy_adj (fun _ ↦ rfl) htgt_til
    have hX_til : H.HasPerfectOrderedTilingOn G (insert x X) := by
      choose Y_blk hY_sub hY_card using fun a : Fin r ↦
        exists_subset_card_eq (by rw [hX_fib a]; exact Nat.le_add_left _ _ : Vsize a ≤ #(X ∩ S a))
      let Z_blk a := (X ∩ S a) \ Y_blk a
      have mC : ∀ c {w}, w ∈ X ∩ S c → w ∈ CT c :=
        fun c _ hw ↦ hT''_sub c (hST'' c (mem_inter.mp hw).2)
      have hY_span := spansOrderedCopy_insert_of_intervalColoring CT Y_blk hT_ord
        (fun a _ hw ↦ mC a (hY_sub a hw)) i j x hx_lt hx_gt c v hc hv_fib hv_no hY_card
        (fun a b hab u hu w hw ↦ hX_adj a b hab u (hY_sub a hu) w (hY_sub b hw))
        fun a haj u hu ↦ hx_adj_T' a haj u (by
          have huT'' := hST'' a (mem_inter.mp (hY_sub a hu)).2
          simp only [T'', ite_eq_right_iff.mpr (fun h ↦ absurd h haj)] at huT''
          exact (mem_inter.mp huT'').1)
      have hZ_til := hasPerfectOrderedTilingOn_of_spansOrderedCopy_tiling hFsizes_til
        (spansOrderedCopy_orderedCompleteMultipartite_of_sets G (flexibleBaseSizes H) Z_blk
          (fun a ↦ by
            rw [card_sdiff_of_subset (hY_sub a), hX_fib a, hY_card a]; exact Nat.add_sub_cancel _ _)
          (fun a b hab u hu v hv ↦ hT_ord a b hab u (mC a (sdiff_subset hu)) v
            (mC b (sdiff_subset hv)))
          (fun a b hab u hu v hv ↦ hX_adj a b hab u (sdiff_subset hu) v (sdiff_subset hv)))
      have hdisj : Disjoint (insert x (Finset.univ.biUnion Y_blk)) (Finset.univ.biUnion Z_blk) :=
        Finset.disjoint_left.mpr fun u hu1 hu2 ↦
          let ⟨b, _, hub⟩ := mem_biUnion.mp hu2
          (mem_insert.mp hu1).elim (fun h ↦ (lt_or_ge b.1 i.1).elim
            (fun hlt ↦ lt_irrefl _ (hx_lt b hlt _ (mC b (h ▸ sdiff_subset hub))))
            (fun hge ↦ lt_irrefl _ (hx_gt b hge _ (mC b (h ▸ sdiff_subset hub)))))
          fun huY ↦ let ⟨a, _, hua⟩ := mem_biUnion.mp huY
            by_cases (fun (hab : a = b) ↦ (mem_sdiff.mp hub).2 (hab ▸ hua)) fun hab ↦
              not_mem_of_strictOrd_ne hT_ord hab (mC a (hY_sub a hua)) (mC b (sdiff_subset hub))
      have hunion :
          insert x (Finset.univ.biUnion Y_blk) ∪ Finset.univ.biUnion Z_blk = insert x X := by
        rw [insert_union]; congr 1; ext u; simp only [mem_union, mem_biUnion, mem_univ, true_and]
        refine ⟨fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ (mem_inter.mp (hY_sub a ha)).1)
          fun ⟨a, ha⟩ ↦ (mem_inter.mp (sdiff_subset ha)).1, fun huX ↦ ?_⟩
        obtain ⟨a, -, ha⟩ := mem_biUnion.mp (hX_sub huX)
        exact by_cases (fun (h : u ∈ Y_blk a) ↦ Or.inl ⟨a, h⟩) fun h ↦
          Or.inr ⟨a, mem_sdiff.mpr ⟨mem_inter.mpr ⟨huX, ha⟩, h⟩⟩
      exact hunion ▸ (HasPerfectOrderedTilingOn.of_spansOrderedCopy hY_span).union hZ_til hdisj
    exact mem_orderedChains.mpr ⟨hX_card.trans hsizes_sum, hX_til, hY_til⟩
  rw [hsizes_sum] at h𝒮_card; dsimp only [s] at h𝒮_card h𝒮_sub ⊢
  exact h𝒮_card.trans (by exact_mod_cast card_le_card h𝒮_sub)

end AbsorbingChainClaims

end Papers.arxiv_2112_02909
