module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Freschi, Andrew Treglown, "Dirac-type results for tilings and coverings in ordered graphs",
arXiv:2112.02909, https://arxiv.org/abs/2112.02909 (Forum of Mathematics, Sigma, 2022,
https://doi.org/10.1017/fms.2022.92). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2112_02909.Defs
public import Papers.arxiv_2112_02909.AbsorbingChains
public import Papers.arxiv_2112_02909.LocalBarrier
public import PaperLib.Combinatorics.OrderedGraph.Tiling
public import PaperLib.Combinatorics.OrderedGraph.Bottlegraph

import Papers.arxiv_2112_02909.Flexibility
import PaperLib.Combinatorics.OrderedGraph.BaloghLiTreglown
import PaperLib.Combinatorics.OrderedGraph.IntervalColoring
import PaperLib.Combinatorics.Regularity.MultipartiteDegree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing Theorem and Vertex-Cover Theorem for Non-Local Barriers

This module formalizes the absorbing and vertex-cover theorems of Andrea Freschi and Andrew
Treglown (*Dirac-type results for tilings and coverings in ordered graphs*, `arXiv:2112.02909`):

1. `blt_absorbing_theorem`: Balogh–Li–Treglown ordered absorbing theorem above
   `(1 - 1 / χ_<(H) + η) * n`.
2. `finalclaim_chains`: universal `4 * s`-chain lower bound `ξ₅ * n ^ (4 * s * h - 1)` between
   every pair of vertices `x, y : Fin n` when `3 ≤ χ_<(H)`, `¬ HasLocalBarrier H`, and
   `χ_cr^*(H) < χ_<(H)`.
3. `absorbing_non_local_barrier`: absorbing theorem for non-local barriers above
   `(1 - 1 / (χ_<(H) - 1) + η) * n`.
4. `cover_non_local_barrier`, `orderedCoverThreshold_le_of_not_hasLocalBarrier`, and
   `hasOrderedCover_of_intervalChromaticNumber_le_one`: vertex-cover theorem for ordered graphs
   without local barriers (`2 ≤ χ_<(H)`) and the edgeless case (`χ_<(H) ≤ 1`).

## Main declarations

- `Papers.arxiv_2112_02909.blt_absorbing_theorem`
- `Papers.arxiv_2112_02909.finalclaim_chains`
- `Papers.arxiv_2112_02909.absorbing_non_local_barrier`
- `Papers.arxiv_2112_02909.cover_non_local_barrier`
- `Papers.arxiv_2112_02909.orderedCoverThreshold_le_of_not_hasLocalBarrier`
- `Papers.arxiv_2112_02909.hasOrderedCover_of_intervalChromaticNumber_le_one`

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02909`):
- `\label{BalLiTre2}` (lines 806–815): `blt_absorbing_theorem`.
- `\label{absorbingthm}` (lines 826–834): `absorbing_non_local_barrier`.
- `\label{finalclaim}` (lines 1453–1468): `finalclaim_chains`.
- `\label{covercol}` (lines 1491–1513): `cover_non_local_barrier`,
  `orderedCoverThreshold_le_of_not_hasLocalBarrier`,
  `hasOrderedCover_of_intervalChromaticNumber_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_02909

open Finset SimpleGraph

/-! ### 1. Balogh–Li–Treglown ordered absorbing theorem -/

section BLTAbsorbing

/-- **Balogh–Li–Treglown ordered absorbing theorem**: for every ordered graph `H` on `Fin h`
(`1 ≤ h`) and `η > 0`, there exist `n₀ : ℕ` and `0 < ν ≤ η` such that every ordered graph `G` on
`Fin n` (`n ≥ n₀`) with `(1 - 1 / χ_<(H) + η) * n ≤ G.minDegree` contains an absorbing set `Abs` of
size `#Abs ≤ ν * n` absorbing every disjoint `W` with `h ∣ #W` and `#W ≤ ν ^ 3 * n`. -/
theorem blt_absorbing_theorem {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h))
    {η : ℝ} (hη : 0 < η) :
    ∃ (n₀ : ℕ) (ν : ℝ), 0 < ν ∧ ν ≤ η ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (1 - 1 / (H.intervalChromaticNumber : ℝ) + η) * (n : ℝ) ≤ (G.minDegree : ℝ) →
        ∃ Abs : Finset (Fin n),
          (#Abs : ℝ) ≤ ν * (n : ℝ) ∧
          ∀ W : Finset (Fin n), Disjoint W Abs → h ∣ #W →
            (#W : ℝ) ≤ ν ^ 3 * (n : ℝ) → H.IsOrderedAbsorbingSet G Abs W :=
  SimpleGraph.blt_ordered_absorbing hh H hη

end BLTAbsorbing

/-! ### 2. Universal `4 * s`-chain lower bound -/

section FinalClaim

private lemma inter_erase_two_card_ge {α : Type*} [DecidableEq α] {r m n : ℕ}
    {ε₁ ε₂ m_ratio : ℝ} (hm_ratio : 0 < m_ratio) (hm_lb : m_ratio * (n : ℝ) ≤ (m : ℝ))
    (hn : 8 / m_ratio ≤ (n : ℝ)) (hε₁₂ : ε₁ ≤ ε₂) (h2ε₂r : 2 * ε₂ * (r : ℝ) ≤ 1 / 4)
    {C A D : Finset α} (hC : #C = m) (hAC : A ⊆ C) (hDC : D ⊆ C)
    (hA : (1 - ε₂ * (r : ℝ)) * (m : ℝ) ≤ (#A : ℝ))
    (hD : (1 - ε₁ * (r : ℝ)) * (m : ℝ) ≤ (#D : ℝ)) (u v : α) :
    u ∉ ((A ∩ D).erase u).erase v ∧ v ∉ ((A ∩ D).erase u).erase v ∧
      ((1 / 2) * m_ratio) * (n : ℝ) ≤ (#(((A ∩ D).erase u).erase v) : ℝ) := by
  refine ⟨fun h ↦ notMem_erase u _ (mem_of_mem_erase h), notMem_erase v _, ?_⟩
  have hu : (#(A ∪ D) : ℝ) ≤ (m : ℝ) := hC ▸ by exact_mod_cast card_le_card (union_subset hAC hDC)
  have hadd : (#(A ∪ D) : ℝ) + (#(A ∩ D) : ℝ) = (#A : ℝ) + (#D : ℝ) := by
    exact_mod_cast card_union_add_card_inter A D
  have her : (#(A ∩ D) : ℝ) ≤ (#(((A ∩ D).erase u).erase v) : ℝ) + 2 := by
    have h1 := pred_card_le_card_erase (s := A ∩ D) (a := u)
    have h2 := pred_card_le_card_erase (s := (A ∩ D).erase u) (a := v)
    exact_mod_cast (by omega : #(A ∩ D) ≤ #(((A ∩ D).erase u).erase v) + 2)
  have h2n : (2 : ℝ) ≤ (1 / 4) * m_ratio * (n : ℝ) := by
    have := (div_le_iff₀ hm_ratio).mp hn; linarith only [this]
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hεr : (ε₁ + ε₂) * (r : ℝ) ≤ 1 / 4 := by
    nlinarith only [hε₁₂, h2ε₂r, hr_nn]
  have hAD_m : (3 / 4 : ℝ) * (m : ℝ) ≤ (#(A ∩ D) : ℝ) := by
    nlinarith only [hA, hD, hadd, hu, hεr, hm_nn]
  linarith only [hAD_m, hm_lb, her, h2n]

/-- Pairwise absorbing chain bound: when `3 ≤ χ_<(H)`, `¬ HasLocalBarrier H`, and
`χ_cr^*(H) < χ_<(H)`, combining vertex-to-cluster and all-clusters chain bounds via two chain
concatenations yields `≥ ξ₅ * n ^ (4 * s * h - 1)` ordered `4 * s`-chains between any `x, y`. -/
theorem finalclaim_chains {h : ℕ} (H : SimpleGraph (Fin h))
    (hr : 3 ≤ H.intervalChromaticNumber) (hnf : ¬ HasLocalBarrier H)
    (hlt : H.orderedCriticalChromaticNumber < (H.intervalChromaticNumber : ℝ))
    {η d α_s ε₁ ε₂ m_ratio : ℝ} (hη : 0 < η) (hd : 0 < d) (hd16 : d ≤ 1 / 16)
    (hα_pos : 0 < α_s) (h2α_d2 : 2 * α_s ≤ d ^ 2 / 8)
    (h2α_dη : 2 * α_s ≤ (d / 4) * (min η (1 / 2) / 100))
    (hε₁_pos : 0 < ε₁) (hε₁_α : ε₁ ≤ α_s) (hε₁_d4 : ε₁ ≤ d / 4)
    (hε₁_η : ε₁ ≤ min η (1 / 2) / 100) (hε₂_pos : 0 < ε₂) (hε₂_d4 : ε₂ ≤ d / 4)
    (hε₁_ε₂ : ε₁ / (d / 2) ≤ ε₂) (hε₁_ε₂_η : ε₁ / (min η (1 / 2) / 100) ≤ ε₂)
    (h2ε₂r_d4 : 2 * ε₂ * (H.intervalChromaticNumber : ℝ) ≤ d / 4)
    (h2ε₂r_14 : 2 * ε₂ * (H.intervalChromaticNumber : ℝ) ≤ 1 / 4) (hε_key : ε₁ / α_s ≤
      (d / 4) ^ ((2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h + 1) * h) /
        (2 + (((2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h + 1) * h :
          ℕ) : ℝ))) (hm_ratio : 0 < m_ratio) :
    let r := H.intervalChromaticNumber
    let s := 2 * r * (r - 1) * h + 1
    ∃ (ξ₅ : ℝ) (n₀ : ℕ), 0 < ξ₅ ∧ ∀ (n : ℕ), n₀ ≤ n →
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
          ((G''.multipartiteReducedGraph C ε₁ d).minDegree : ℝ) →
        (1 - 1 / ((r : ℝ) - 1) + min η (1 / 2) / 2) * (n : ℝ) ≤
          ((deleteIntraIntervalEdges G (nearlyBalancedIntervals n t)).minDegree : ℝ) →
        ∀ x y : Fin n,
          ξ₅ * (n : ℝ) ^ (4 * s * h - 1) ≤ (#(H.orderedChains G (4 * s * h - 1) x y) : ℝ) := by
  set r := H.intervalChromaticNumber
  set η' : ℝ := min η (1 / 2)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hr2 : 2 ≤ r := by omega
  have hrh : r ≤ h := H.intervalChromaticNumber_le_card.trans_eq (Fintype.card_fin h)
  have hh1 : 1 ≤ h := by omega
  have hα_half : α_s ≤ 1 / 2 := by nlinarith only [h2α_d2, hd16, hd]
  have hε₁_ε₂_le : ε₁ ≤ ε₂ := (by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hd, hd16, hε₁_pos] :
    ε₁ ≤ ε₁ / (d / 2)).trans hε₁_ε₂
  set s : ℕ := 2 * r * (r - 1) * h + 1
  have hs1 : 1 ≤ s := Nat.succ_pos _
  obtain ⟨ξ₃, n₃, hξ₃_pos, hclaim3⟩ := claim3_all_cluster_chains H hr hlt hη' hd hd16 hα_pos
    hα_half h2α_d2 hε₁_pos hε₁_α hε₁_d4 hε₂_pos hε₂_d4 hε₁_ε₂ h2ε₂r_d4 h2ε₂r_14 hε_key hm_ratio
  obtain ⟨ξ₄, n₄, hξ₄_pos, hclaim4⟩ := claim4_vertex_to_cluster_chains H hr2 hnf hlt hη hd hd16
    hα_pos hα_half h2α_dη hε₁_pos hε₁_α hε₁_d4 hε₁_η hε₂_pos hε₂_d4 hε₁_ε₂_η hε_key hm_ratio
  obtain ⟨ξ_mid, n_mid, hξ_mid_pos, hcat1⟩ := exists_orderedChains_concat (h := h) (s₁ := s)
    (s₂ := 2 * s) (α := (1 / 2) * m_ratio) (β := min ξ₄ ξ₃) hh1 hs1 (by omega)
    (by positivity) (lt_min hξ₄_pos hξ₃_pos)
  obtain ⟨ξ₅, n₅, hξ₅_pos, hcat2⟩ := exists_orderedChains_concat (h := h) (s₁ := s)
    (s₂ := 3 * s) (α := (1 / 2) * m_ratio) (β := min ξ₄ ξ_mid) hh1 hs1 (by omega)
    (by positivity) (lt_min hξ₄_pos hξ_mid_pos)
  refine ⟨ξ₅, max (max n₃ n₄) (max (max n_mid n₅) ⌈8 / m_ratio⌉₊), hξ₅_pos,
    fun n hn t ℓ m ht_ge hℓ G G'' _ _ hG''_le W0 C hm_lb hC_disj hW0_union hW0_card hC_card
      _ hR_minDeg hGp_minDeg x y ↦ ?_⟩
  have ht1 : 1 ≤ t := by
    have h12 : (12 : ℝ) ≤ (t : ℝ) :=
      (by rw [le_div_iff₀ hη']; nlinarith only [min_le_right η (1 / 2)] : (12 : ℝ) ≤ 6 / η').trans
        ht_ge
    exact_mod_cast (by norm_num : (1 : ℝ) ≤ 12).trans h12
  have hCW : ∀ k a, C k a ⊆ nearlyBalancedIntervals n t k := fun k a ↦
    (subset_biUnion_of_mem (C k) (mem_univ a)).trans (subset_union_right.trans (hW0_union k).subset)
  have hC_ord : ∀ a b : Fin t, a < b → ∀ j₁ j₂ : Fin ℓ, ∀ u ∈ C a j₁, ∀ v ∈ C b j₂, u < v :=
    fun a b hab j₁ j₂ u hu v hv ↦
      nearlyBalancedIntervals_strictOrd n t hab (hCW a j₁ hu) (hCW b j₂ hv)
  have hR_ne_fst : ∀ p q : Fin t × Fin ℓ, (G''.multipartiteReducedGraph C ε₁ d).Adj p q →
      p.1 ≠ q.1 := fun p q ↦ multipartiteReducedGraph_ne_fst_of_adj hd hCW
    fun k u hu v hv hne hadj ↦ isIndepSet_deleteIntraIntervalEdges G _ k hu hv hne (hG''_le hadj)
  have hn3 : n₃ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn4 : n₄ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_mid : n_mid ≤ n :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn5 : n₅ ≤ n :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn8 : 8 / m_ratio ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hGp_deg : ∀ v : Fin n, (1 - 1 / ((r : ℝ) - 1) + η' / 2) * (n : ℝ) ≤
      ((deleteIntraIntervalEdges G (nearlyBalancedIntervals n t)).degree v : ℝ) :=
    fun v ↦ hGp_minDeg.trans (Nat.cast_le.mpr (minDegree_le_degree _ v))
  obtain ⟨p, A₁, hA₁_sub, hA₁_card, hA₁_ch⟩ := hclaim4 n hn4 t ℓ m ht_ge hℓ G G'' hG''_le
    W0 C hm_lb hC_disj hW0_union hW0_card hC_card hR_minDeg x (hGp_deg x)
  obtain ⟨p', A₂, hA₂_sub, hA₂_card, hA₂_ch⟩ := hclaim4 n hn4 t ℓ m ht_ge hℓ G G'' hG''_le
    W0 C hm_lb hC_disj hW0_union hW0_card hC_card hR_minDeg y (hGp_deg y)
  obtain ⟨D₁, D₂, hD₁_sub, hD₂_sub, hD₁_card, hD₂_card, hDD_ch⟩ :=
    hclaim3 n hn3 t ℓ m ht1 hℓ G G'' (hG''_le.trans (deleteIntraIntervalEdges_le G _)) C hm_lb
      hC_ord hC_card hR_ne_fst hR_minDeg p p'
  let S₁ := ((A₁ ∩ D₁).erase x).erase y
  obtain ⟨hxS₁, hyS₁, hS₁_card⟩ := inter_erase_two_card_ge hm_ratio hm_lb hn8 hε₁_ε₂_le
    h2ε₂r_14 (hC_card p.1 p.2) hA₁_sub hD₁_sub hA₁_card hD₁_card x y
  have hS₁_mid : ∀ z ∈ S₁, ξ_mid * (n : ℝ) ^ (3 * s * h - 1) ≤
      (#(H.orderedChains G (3 * s * h - 1) y z) : ℝ) := fun z hz ↦ by
    have hz_in : z ∈ A₁ ∩ D₁ := mem_of_mem_erase (mem_of_mem_erase hz)
    let S₂ := ((A₂ ∩ D₂).erase y).erase z
    obtain ⟨hyS₂, hzS₂, hS₂_card⟩ := inter_erase_two_card_ge hm_ratio hm_lb hn8 hε₁_ε₂_le
      h2ε₂r_14 (hC_card p'.1 p'.2) hA₂_sub hD₂_sub hA₂_card hD₂_card y z
    refine (show s + 2 * s = 3 * s by ring) ▸ hcat1 n hn_mid H G y z S₂ hyS₂ hzS₂ hS₂_card
      (fun z' hz' ↦ (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (hA₂_ch z' (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hz'))).1))
      fun z' hz' ↦ (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (hDD_ch z (mem_inter.mp hz_in).2 z'
          (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hz'))).2)
  exact (show s + 3 * s = 4 * s by ring) ▸ hcat2 n hn5 H G x y S₁ hxS₁ hyS₁ hS₁_card
    (fun z hz ↦ (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hA₁_ch z (mem_inter.mp (mem_of_mem_erase (mem_of_mem_erase hz))).1))
    fun z hz ↦ (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (hS₁_mid z hz)

end FinalClaim

/-! ### 3. Absorbing theorem for non-local barriers -/

section AbsorbingNonLocalBarrier

/-- **Absorbing theorem for non-local barriers**: for every ordered graph `H` on `Fin h` with
`3 ≤ χ_<(H)`, `¬ HasLocalBarrier H`, and `χ_cr^*(H) < χ_<(H)`, and every `η > 0`, there exist
`n₀ : ℕ` and `0 < ν ≤ η` such that every ordered graph `G` on `Fin n` (`n ≥ n₀`) with
`(1 - 1 / (χ_<(H) - 1) + η) * n ≤ G.minDegree` contains an absorbing set `Abs` of size
`#Abs ≤ ν * n` absorbing every disjoint `W` with `h ∣ #W` and `#W ≤ ν ^ 3 * n`. -/
theorem absorbing_non_local_barrier {h : ℕ} (H : SimpleGraph (Fin h))
    (hr : 3 ≤ H.intervalChromaticNumber) (hnf : ¬ HasLocalBarrier H)
    (hlt : H.orderedCriticalChromaticNumber < (H.intervalChromaticNumber : ℝ))
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∃ ν : ℝ, 0 < ν ∧ ν ≤ η ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1) + η) * (n : ℝ) ≤ (G.minDegree : ℝ) →
        ∃ Abs : Finset (Fin n),
          (#Abs : ℝ) ≤ ν * (n : ℝ) ∧
          ∀ W : Finset (Fin n), Disjoint W Abs → h ∣ #W →
            (#W : ℝ) ≤ ν ^ 3 * (n : ℝ) → H.IsOrderedAbsorbingSet G Abs W := by
  classical
  set r := H.intervalChromaticNumber
  set η' : ℝ := min η (1 / 2)
  have hrh : r ≤ h := H.intervalChromaticNumber_le_card.trans_eq (Fintype.card_fin h)
  have hh1 : 1 ≤ h := by omega
  obtain ⟨d, α_s, ε₁, ε₂, hd, hd16, hα_pos, h2α_d2, h2α_dη, -, hε₁_pos, hε₁_α, hε₁_d4, hε₁_η,
    h2εd, hε₂_pos, hε₂_d4, hε₁_ε₂, hε₁_ε₂_η, h2ε₂r_d4, h2ε₂r_14, hε_key⟩ :=
    exists_absorbingChain_regularity_constants r h (by omega) hrh hη
  obtain ⟨L₀, n_reg, hL₀, -, ht_ge, hreg⟩ := exists_ordered_regular_partition r hη hd
    (by linarith only [hd16]) hε₁_pos (by linarith only [hε₁_d4, hd16]) h2εd
  set t : ℕ := ⌈6 / η'⌉₊
  set m_ratio : ℝ := 1 / (2 * (t : ℝ) * (L₀ : ℝ))
  have hm_ratio : 0 < m_ratio := by positivity
  obtain ⟨ξ₅, n_fc, hξ₅_pos, hfc⟩ := finalclaim_chains H hr hnf hlt hη hd hd16 hα_pos h2α_d2
    h2α_dη hε₁_pos hε₁_α hε₁_d4 hε₁_η hε₂_pos hε₂_d4 hε₁_ε₂ hε₁_ε₂_η h2ε₂r_d4 h2ε₂r_14 hε_key
    hm_ratio
  set s : ℕ := 2 * r * (r - 1) * h + 1
  set s_tot : ℕ := 4 * s
  set ξ : ℝ := min ξ₅ (min (2 * η) (1 / ((s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3)))
  have hξ_pos : 0 < ξ := lt_min hξ₅_pos (lt_min (by positivity) (by positivity))
  obtain ⟨n_lm, hlm⟩ := lo_markstrom_ordered_absorbing hh1 (by omega : 1 ≤ s_tot) hξ_pos H
  set ν : ℝ := (ξ / 2) ^ h / 4
  have hξ_le_ξ₅ : ξ ≤ ξ₅ := min_le_left _ _
  have hξ_le_2η : ξ ≤ 2 * η := (min_le_right _ _).trans (min_le_left _ _)
  have hξ_le_inv : ξ ≤ 1 / ((s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hden1 : (1 : ℝ) ≤ (s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3 := by
    exact_mod_cast Nat.mul_pos (Nat.pow_pos (by dsimp only [s_tot]; omega)) (Nat.pow_pos hh1)
  have hξ2_le1 : ξ / 2 ≤ 1 := by
    linarith only [hξ_le_inv.trans ((div_le_one (by positivity)).mpr hden1)]
  have hξ2_pow : (ξ / 2) ^ h ≤ ξ / 2 :=
    (pow_le_pow_of_le_one (by positivity) hξ2_le1 hh1).trans_eq (pow_one _)
  have hν_le_η : ν ≤ η := by dsimp only [ν]; linarith only [hξ2_pow, hξ_le_2η, hη]
  have hν3_le : ν ^ 3 ≤ (ξ / 2) ^ (2 * h) / (32 * (s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3) := by
    have h1 : (ξ / 2) ^ h ≤ 1 / ((s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3) := by
      linarith only [hξ2_pow, hξ_le_inv, hξ_pos]
    have hrew : ν ^ 3 = (ξ / 2) ^ (2 * h) * ((ξ / 2) ^ h / 64) := by
      dsimp only [ν]; rw [div_pow, ← pow_mul, show h * 3 = 2 * h + h by ring, pow_add]; ring
    have hpos32 : (0 : ℝ) < (s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3 := by positivity
    have hstep : (ξ / 2) ^ h / 64 ≤ 1 / (32 * (s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3) :=
      (div_le_div_of_nonneg_right h1 (by norm_num)).trans
        ((show (1 / ((s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3)) / 64 =
            1 / (64 * (s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3) by ring).le.trans
          (one_div_le_one_div_of_le (by linarith only [hpos32]) (by linarith only [hpos32])))
    rw [hrew]; exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by ring)
  refine ⟨max n_reg (max n_fc n_lm), ν, by positivity, hν_le_η, fun n hn G _ hdegG ↦ ?_⟩
  obtain ⟨hGp_minDeg, ℓ, m, W0, C, G'', _, hℓ1, _, _, hm_lb, hG''_le, _, hC_disj, hW0_union,
    hW0_card, hC_card, _, _, hR_minDeg⟩ := hreg n ((le_max_left _ _).trans hn) G hdegG
  have hchains : ∀ x y : Fin n,
      ξ * (n : ℝ) ^ (s_tot * h - 1) ≤ (#(H.orderedChains G (s_tot * h - 1) x y) : ℝ) :=
    fun x y ↦ (mul_le_mul_of_nonneg_right hξ_le_ξ₅ (by positivity)).trans
      (hfc n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) t ℓ m ht_ge hℓ1 G G''
        hG''_le W0 C hm_lb hC_disj hW0_union hW0_card hC_card (hR_minDeg) hGp_minDeg x y)
  obtain ⟨Abs, hAbs_card, hAbs⟩ :=
    hlm n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) G hchains
  exact ⟨Abs, hAbs_card.trans_eq (by dsimp only [ν]; ring), fun W hW_disj hW_dvd hW_card ↦
    hAbs W hW_disj hW_dvd
      ((hW_card.trans (mul_le_mul_of_nonneg_right hν3_le (Nat.cast_nonneg n))).trans_eq
        (by ring))⟩

end AbsorbingNonLocalBarrier

/-! ### 4. Vertex-cover theorem for non-local barriers -/

section CoverNonLocalBarrier

private lemma filter_rank_lt {h r : ℕ} {c : Fin h → Fin (r + 1)} {i : Fin (r + 1)}
    {a₁ a₂ : Fin r} (ha : a₁ = a₂) {w₁ w₂ : Fin h} (hw : w₁ < w₂)
    (h₁ : w₁ ∈ Finset.univ.filter fun w ↦ c w = i.succAbove a₁)
    (h₂ : w₂ ∈ Finset.univ.filter fun w ↦ c w = i.succAbove a₂) :
    (((Finset.univ.filter fun w ↦ c w = i.succAbove a₁).orderIsoOfFin rfl).symm ⟨w₁, h₁⟩ : ℕ) <
      (((Finset.univ.filter fun w ↦ c w = i.succAbove a₂).orderIsoOfFin rfl).symm
        ⟨w₂, h₂⟩ : ℕ) := by
  subst ha
  exact ((Finset.univ.filter fun w ↦ c w = i.succAbove a₁).orderIsoOfFin rfl).symm.strictMono
    (show (⟨w₁, h₁⟩ : Finset.univ.filter fun w ↦ c w = i.succAbove a₁) < ⟨w₂, h₂⟩ from hw)

private lemma orderedCopy_insert_of_intervalColoring {h r n : ℕ}
    {H : SimpleGraph (Fin h)} {G G'' : SimpleGraph (Fin n)} (hG''_le : G'' ≤ G)
    (C_cl T' S : Fin r → Finset (Fin n)) (hST' : ∀ a, S a ⊆ T' a) (hT'C : ∀ a, T' a ⊆ C_cl a)
    (i : Fin (r + 1)) (j : Fin r) (x : Fin n)
    (hx_lt : ∀ a : Fin r, a.1 < i.1 → ∀ u ∈ C_cl a, u < x)
    (hx_gt : ∀ a : Fin r, i.1 ≤ a.1 → ∀ u ∈ C_cl a, x < u)
    (hx_adj : ∀ a ≠ j, ∀ u ∈ T' a, G.Adj x u)
    (c : Fin h → Fin (r + 1)) (v : Fin h) (hc : H.IsMonotoneIntervalColoring c)
    (hv_fib : (Finset.univ.filter fun u : Fin h ↦ c u = i) = {v})
    (hv_no : ∀ w : Fin h, c w = i.succAbove j → ¬ H.Adj v w)
    (g : (orderedCompleteMultipartite
        (fun a : Fin r ↦ #(Finset.univ.filter fun w : Fin h ↦ c w = i.succAbove a))).OrderedCopy
      G'')
    (hg_mem : ∀ u, g u ∈ S (intervalPart _ u)) :
    ∃ f : H.OrderedCopy G, x ∈ Set.range f := by
  let F : Fin r → Finset (Fin h) := fun a ↦ Finset.univ.filter fun w : Fin h ↦ c w = i.succAbove a
  let Vsize : Fin r → ℕ := fun a ↦ #(F a)
  have hc_i : ∀ w, c w = i ↔ w = v := fun w ↦ by
    simpa [Finset.ext_iff, mem_filter, mem_singleton] using Finset.ext_iff.mp hv_fib w
  choose partOf hpartOf using fun w (hw : w ≠ v) ↦
    Fin.exists_succAbove_eq fun hEq ↦ hw ((hc_i w).mp hEq)
  let rank w (hw : w ≠ v) : Fin (Vsize (partOf w hw)) :=
    ((F (partOf w hw)).orderIsoOfFin rfl).symm
      ⟨w, mem_filter.mpr ⟨mem_univ _, (hpartOf w hw).symm⟩⟩
  let posOf w (hw : w ≠ v) : Fin (∑ a : Fin r, Vsize a) :=
    intervalSigmaEquiv Vsize ⟨partOf w hw, rank w hw⟩
  let fFun : Fin h → Fin n := fun w ↦ if hw : w = v then x else g (posOf w hw)
  have hf_v : fFun v = x := by simp [fFun]
  have hf_mem : ∀ w (hw : w ≠ v), fFun w ∈ S (partOf w hw) := fun w hw ↦ by
    dsimp only [fFun]; rw [dite_eq_right hw]
    simpa only [posOf, Vsize, F, intervalPart_intervalSigmaEquiv] using hg_mem (posOf w hw)
  have hf_mono : StrictMono fFun := fun w₁ w₂ hlt ↦ by
    by_cases hw₁ : w₁ = v <;> by_cases hw₂ : w₂ = v
    · exact absurd (hw₁.trans hw₂.symm) hlt.ne
    · have h1 : c v ≤ c w₂ := (isMonotoneIntervalColoring_iff.mp hc).1 (hw₁ ▸ hlt.le)
      rw [(hc_i v).mpr rfl, ← hpartOf w₂ hw₂] at h1
      have hcw : i < i.succAbove (partOf w₂ hw₂) :=
        lt_of_le_of_ne h1 (Fin.succAbove_ne i _).symm
      rw [hw₁, hf_v]
      exact hx_gt _ (Fin.le_iff_val_le_val.mp ((Fin.lt_succAbove_iff_le_castSucc i _).mp hcw))
        _ (hT'C _ (hST' _ (hf_mem w₂ hw₂)))
    · have h1 : c w₁ ≤ c v := (isMonotoneIntervalColoring_iff.mp hc).1 (hw₂ ▸ hlt.le)
      rw [(hc_i v).mpr rfl, ← hpartOf w₁ hw₁] at h1
      have hcw : i.succAbove (partOf w₁ hw₁) < i :=
        lt_of_le_of_ne h1 (Fin.succAbove_ne i _)
      rw [hw₂, hf_v]
      exact hx_lt _ (Fin.lt_def.mp ((Fin.succAbove_lt_iff_castSucc_lt i _).mp hcw))
        _ (hT'C _ (hST' _ (hf_mem w₁ hw₁)))
    · dsimp only [fFun]; rw [dite_eq_right hw₁, dite_eq_right hw₂]
      refine g.strictMono ?_
      have hle : i.succAbove (partOf w₁ hw₁) ≤ i.succAbove (partOf w₂ hw₂) := by
        rw [hpartOf w₁ hw₁, hpartOf w₂ hw₂]; exact (isMonotoneIntervalColoring_iff.mp hc).1 hlt.le
      rcases eq_or_lt_of_le ((Fin.strictMono_succAbove i).le_iff_le.mp hle) with ha_eq | ha_lt
      · have hval := filter_rank_lt ha_eq hlt
          (mem_filter.mpr ⟨mem_univ _, (hpartOf w₁ hw₁).symm⟩)
          (mem_filter.mpr ⟨mem_univ _, (hpartOf w₂ hw₂).symm⟩)
        rw [Fin.lt_def, intervalSigmaEquiv_apply_val, intervalSigmaEquiv_apply_val]
        dsimp only
        rw [congrArg (intervalPrefixSum Vsize) ha_eq]
        exact Nat.add_lt_add_left hval _
      · exact lt_of_mem_intervalBlock Vsize ha_lt
          ((mem_intervalBlock Vsize _ _).mpr (intervalPart_intervalSigmaEquiv Vsize _))
          ((mem_intervalBlock Vsize _ _).mpr (intervalPart_intervalSigmaEquiv Vsize _))
  refine ⟨OrderedCopy.ofStrictMono fFun hf_mono fun {w₁ w₂} hadj ↦ ?_, ⟨v, hf_v⟩⟩
  have hne_c : c w₁ ≠ c w₂ := (isMonotoneIntervalColoring_iff.mp hc).2 hadj
  by_cases hw₁ : w₁ = v <;> by_cases hw₂ : w₂ = v
  · exact absurd (hw₁.trans hw₂.symm) hadj.ne
  · subst hw₁; rw [hf_v]; exact hx_adj _ (fun h ↦ hv_no w₂
      ((hpartOf w₂ hw₂).symm.trans (congrArg i.succAbove h)) hadj) _ (hST' _ (hf_mem w₂ hw₂))
  · subst hw₂; rw [hf_v]; exact (hx_adj _ (fun h ↦ hv_no w₁
      ((hpartOf w₁ hw₁).symm.trans (congrArg i.succAbove h)) hadj.symm) _
      (hST' _ (hf_mem w₁ hw₁))).symm
  · dsimp only [fFun]; rw [dite_eq_right hw₁, dite_eq_right hw₂]
    refine hG''_le (g.map_adj ?_)
    rw [orderedCompleteMultipartite_adj, intervalPart_intervalSigmaEquiv,
      intervalPart_intervalSigmaEquiv]
    exact fun h ↦ hne_c ((hpartOf w₁ hw₁).symm.trans
      ((congrArg i.succAbove h).trans (hpartOf w₂ hw₂)))

private lemma exists_slicing_orderedCopy_of_localBarrier_clusters {h r n m : ℕ}
    (H : SimpleGraph (Fin h)) (hr : 2 ≤ r) (hrh : r ≤ h)
    {η d α_s ε₁ : ℝ} (hd : 0 < d) (hd16 : d ≤ 1 / 16) (hα_pos : 0 < α_s)
    (h2α_η : 2 * α_s ≤ min η (1 / 2) / 100) (hε₁_pos : 0 < ε₁) (hε₁_α : ε₁ ≤ α_s)
    (hε_key : ε₁ / α_s ≤ (d / 4) ^ ((2 * r * (r - 1) * h + 1) * h) /
      (2 + (((2 * r * (r - 1) * h + 1) * h : ℕ) : ℝ)))
    (hm_α : 1 ≤ α_s * (m : ℝ))
    (hm_key : (((2 * r * (r - 1) * h + 1) * h : ℕ) : ℝ) ≤
      ((d / 4) ^ ((2 * r * (r - 1) * h + 1) * h) /
        (2 + (((2 * r * (r - 1) * h + 1) * h : ℕ) : ℝ))) * α_s * (m : ℝ))
    {G G'' : SimpleGraph (Fin n)} [DecidableRel G''.Adj] (hG''_le : G'' ≤ G)
    (C_cl T' : Fin r → Finset (Fin n))
    (hC_ord : ∀ a b : Fin r, a < b → ∀ u ∈ C_cl a, ∀ v ∈ C_cl b, u < v)
    (hC_card : ∀ a : Fin r, #(C_cl a) = m)
    (hC_reg : ∀ a b : Fin r, a ≠ b →
      G''.IsUniform ε₁ (C_cl a) (C_cl b) ∧ d ≤ (G''.edgeDensity (C_cl a) (C_cl b) : ℝ))
    (hT'_sub : ∀ a : Fin r, T' a ⊆ C_cl a)
    (hT'_card : ∀ a : Fin r, (min η (1 / 2) / 100) * (m : ℝ) ≤ (#(T' a) : ℝ))
    (i : Fin (r + 1)) (j : Fin r) (x : Fin n)
    (hx_lt : ∀ a : Fin r, a.1 < i.1 → ∀ u ∈ C_cl a, u < x)
    (hx_gt : ∀ a : Fin r, i.1 ≤ a.1 → ∀ u ∈ C_cl a, x < u)
    (hx_adj : ∀ a ≠ j, ∀ u ∈ T' a, G.Adj x u)
    (c : Fin h → Fin (r + 1)) (v : Fin h) (hc : H.IsMonotoneIntervalColoring c)
    (hv_fib : (Finset.univ.filter fun u : Fin h ↦ c u = i) = {v})
    (hv_no : ∀ w : Fin h, c w = i.succAbove j → ¬ H.Adj v w) :
    ∃ f : H.OrderedCopy G, x ∈ Set.range f := by
  classical
  set η' : ℝ := min η (1 / 2)
  set M : ℕ := (2 * r * (r - 1) * h + 1) * h
  have hM_pos : 0 < M := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hα_half : α_s ≤ 1 / 2 := by linarith only [h2α_η, min_le_right η (1 / 2), hα_pos]
  set q : ℕ := ⌈α_s * (m : ℝ)⌉₊
  have hq_ge : α_s * (m : ℝ) ≤ (q : ℝ) := Nat.le_ceil _
  have hq_le : (q : ℝ) ≤ 2 * α_s * (m : ℝ) := by
    linarith only [(Nat.ceil_lt_add_one (by positivity : 0 ≤ α_s * (m : ℝ))).le, hm_α]
  have hq_T' : ∀ a : Fin r, q ≤ #(T' a) := fun a ↦ Nat.cast_le (α := ℝ).mp (hq_le.trans
    ((mul_le_mul_of_nonneg_right h2α_η (Nat.cast_nonneg m)).trans (hT'_card a)))
  choose S hST' hS_card using fun a : Fin r ↦ exists_subset_card_eq (hq_T' a)
  have hSC : ∀ a, S a ⊆ C_cl a := fun a ↦ (hST' a).trans (hT'_sub a)
  have hS_ord : ∀ a b : Fin r, a < b → ∀ u ∈ S a, ∀ v ∈ S b, u < v :=
    fun a b hab u hu v hv ↦ hC_ord a b hab u (hSC a hu) v (hSC b hv)
  set ε_k := ε₁ / α_s
  have hε_k_pos : 0 < ε_k := div_pos hε₁_pos hα_pos
  have hε_k_d4 : ε_k ≤ d / 4 := hε_key.trans ((div_le_self (by positivity)
    (by linarith only [Nat.cast_nonneg (α := ℝ) M])).trans ((pow_le_pow_of_le_one (by positivity)
      (by linarith only [hd16]) hM_pos).trans_eq (pow_one _)))
  have hε₁_d2 : ε₁ ≤ d / 2 := by
    nlinarith only [show ε₁ = ε_k * α_s by dsimp [ε_k]; field_simp [hα_pos.ne'], hε_k_d4,
      hα_half, hα_pos, hd]
  have hS_reg : ∀ a b : Fin r, a ≠ b →
      G''.IsUniform ε_k (S a) (S b) ∧ d / 2 ≤ (G''.edgeDensity (S a) (S b) : ℝ) :=
    fun a b hab ↦ by
      obtain ⟨hunif, hdens⟩ := hC_reg a b hab
      have hc' : ∀ c, α_s * (#(C_cl c) : ℝ) ≤ (#(S c) : ℝ) :=
        fun c ↦ by rw [hC_card c, hS_card c]; exact hq_ge
      have hmax : max (ε₁ / α_s) (2 * ε₁) = ε_k :=
        max_eq_left (by rw [le_div_iff₀ hα_pos]; nlinarith only [hα_half, hε₁_pos])
      exact ⟨hmax ▸ hunif.slicing hε₁_α (hSC a) (hSC b) (hc' a) (hc' b), by linarith only [hdens,
        (abs_lt.mp (abs_edgeDensity_sub_lt_of_isUniform hunif hε₁_α (hSC a) (hSC b) (hc' a)
          (hc' b))).1, hε₁_d2]⟩
  let Vsize : Fin r → ℕ := fun a ↦ #(Finset.univ.filter fun w : Fin h ↦ c w = i.succAbove a)
  have hV_sum : ∑ a : Fin r, Vsize a = h - 1 := by
    have htot := card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
      (t := Finset.univ) fun _ _ ↦ mem_univ _
    rw [Fin.sum_univ_succAbove _ i, hv_fib, card_singleton, card_univ, Fintype.card_fin] at htot
    change h = 1 + ∑ a : Fin r, Vsize a at htot; omega
  set N : ℕ := ∑ a : Fin r, Vsize a
  have hN_pos : 1 ≤ N := by rw [hV_sum]; omega
  have hN_le : N ≤ M := by
    rw [hV_sum]; exact (Nat.sub_le h 1).trans (Nat.le_mul_of_pos_left h (by omega))
  let H' := orderedCompleteMultipartite Vsize
  let φ : Fin N → Fin r := intervalPart Vsize
  have hφ_fib : ∀ a : Fin r, #(Finset.univ.filter fun w : Fin N ↦ φ w = a) = Vsize a := fun a ↦ by
    rw [← card_intervalBlock Vsize a]; exact congrArg card (by ext; simp [φ, intervalBlock_def])
  set Δ : ℕ := ((⊤ : SimpleGraph (Fin r)).comap φ).maxDegree
  have hΔ_le : Δ ≤ M := by
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
    obtain ⟨w, hw⟩ := ((⊤ : SimpleGraph (Fin r)).comap φ).exists_maximal_degree_vertex
    have hlt := ((⊤ : SimpleGraph (Fin r)).comap φ).degree_lt_card_verts w
    rw [← hw, Fintype.card_fin] at hlt; omega
  set eps0 : ℝ := (d / 4) ^ M / (2 + (M : ℝ))
  have hsub_nn : 0 ≤ d / 2 - ε_k := by linarith only [hε_k_d4, hd]
  have hε₀_lb : eps0 ≤ (d / 2 - ε_k) ^ Δ / (2 + (Δ : ℝ)) := div_le_div₀ (pow_nonneg hsub_nn Δ)
    ((pow_le_pow_left₀ (by positivity) (by linarith only [hε_k_d4] : d / 4 ≤ d / 2 - ε_k)
      M).trans (pow_le_pow_of_le_one hsub_nn (by linarith only [hd16, hε_k_pos]) hΔ_le))
    (by positivity) (by linarith only [show (Δ : ℝ) ≤ (M : ℝ) by exact_mod_cast hΔ_le])
  have hMq : (M : ℝ) ≤ eps0 * (q : ℝ) :=
    hm_key.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq_ge (by positivity))
  obtain ⟨𝒮, h𝒮_prop, h𝒮_card⟩ := card_completePartite_orderedSets_ge_of_isUniform (h := N)
    (t := M) hε_k_pos (by linarith only [hε_k_d4, hd] : ε_k < d / 2) hS_ord hS_card hS_reg H' φ
    (monotone_intervalPart Vsize) (fun _ _ hadj ↦ hadj)
    (fun a ↦ (hφ_fib a).symm ▸ (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ a)).trans hN_le)
    (hε_key.trans hε₀_lb) ((by linarith only [hMq] : (M : ℝ) - 1 ≤ eps0 * (q : ℝ)).trans
      (mul_le_mul_of_nonneg_right hε₀_lb (Nat.cast_nonneg q)))
  have hq_pos : 0 < (q : ℝ) := by linarith only [hm_α, hq_ge]
  have h𝒮_pos : 0 < #𝒮 := Nat.cast_pos.mp (lt_of_lt_of_le (div_pos (pow_pos (mul_pos
    (div_pos (pow_pos (by linarith only [hε_k_d4, hd]) Δ) (by positivity)) hq_pos) N)
    (Nat.cast_pos.mpr (Nat.factorial_pos N))) h𝒮_card)
  obtain ⟨X, hX⟩ := card_pos.mp h𝒮_pos
  obtain ⟨_, _, _, g, _, hg_mem⟩ := h𝒮_prop X hX
  exact orderedCopy_insert_of_intervalColoring hG''_le C_cl T' S hST' hT'_sub i j x hx_lt hx_gt
    hx_adj c v hc hv_fib hv_no g hg_mem

/-- **Vertex-cover theorem for non-local barriers**: for every ordered graph `H` on `Fin h` with
`2 ≤ χ_<(H)` and `¬ HasLocalBarrier H`, and every `η > 0`, there exists `n₀` such that every
ordered graph `G` on `Fin n` (`n ≥ n₀`) with `(1 - 1 / (χ_<(H) - 1) + η) * n ≤ G.minDegree` admits
an ordered `H`-cover. -/
theorem cover_non_local_barrier {h : ℕ} (H : SimpleGraph (Fin h))
    (hr : 2 ≤ H.intervalChromaticNumber) (hnf : ¬ HasLocalBarrier H)
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1) + η) * (n : ℝ) ≤ (G.minDegree : ℝ) →
      H.HasOrderedCover G := by
  classical
  set r := H.intervalChromaticNumber
  set η' : ℝ := min η (1 / 2)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hrh : r ≤ h := H.intervalChromaticNumber_le_card.trans_eq (Fintype.card_fin h)
  set M : ℕ := (2 * r * (r - 1) * h + 1) * h
  obtain ⟨d, α_s, ε₁, ε₂, hd, hd16, hα_pos, -, -, h2α_η, hε₁_pos, hε₁_α, hε₁_d4, hε₁_η,
    h2εd, -, -, -, hε₁_ε₂_η, -, -, hε_key⟩ :=
    exists_absorbingChain_regularity_constants r h hr hrh hη
  obtain ⟨L₀, n_reg, hL₀, -, ht_ge, hreg⟩ := exists_ordered_regular_partition r hη hd
    (by linarith only [hd16]) hε₁_pos (by linarith only [hε₁_d4, hd16]) h2εd
  set t : ℕ := ⌈6 / η'⌉₊
  set m_ratio : ℝ := 1 / (2 * (t : ℝ) * (L₀ : ℝ))
  have hm_ratio : 0 < m_ratio := by positivity
  set eps0 : ℝ := (d / 4) ^ M / (2 + (M : ℝ))
  have heps0_pos : 0 < eps0 := by positivity
  refine ⟨max n_reg (max ⌈1 / (α_s * m_ratio)⌉₊ ⌈(M : ℝ) / (eps0 * α_s * m_ratio)⌉₊),
    fun n hn G _ hdegG x ↦ ?_⟩
  obtain ⟨hGp_minDeg, ℓ, m, W0, C, G'', _, hℓ1, _, hm_pos, hm_lb, hG''_le, _, hC_disj, hW0_union,
    hW0_card, hC_card, _, _, hR_minDeg⟩ := hreg n ((le_max_left _ _).trans hn) G hdegG
  have hm_α : 1 ≤ α_s * (m : ℝ) := by
    have h1 : 1 / (α_s * m_ratio) ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
    have h2 : 1 ≤ α_s * m_ratio * (n : ℝ) := by
      rw [div_le_iff₀ (mul_pos hα_pos hm_ratio)] at h1; linarith only [h1]
    nlinarith only [h2, hm_lb, hα_pos]
  have hm_key : (M : ℝ) ≤ eps0 * α_s * (m : ℝ) := by
    have h1 : (M : ℝ) / (eps0 * α_s * m_ratio) ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    have h2 : (M : ℝ) ≤ eps0 * α_s * (m_ratio * (n : ℝ)) := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith only [h1]
    exact h2.trans (mul_le_mul_of_nonneg_left hm_lb (by positivity))
  have hx_deg : (1 - 1 / ((r : ℝ) - 1) + η' / 2) * (n : ℝ) ≤
      ((deleteIntraIntervalEdges G (nearlyBalancedIntervals n t)).degree x : ℝ) :=
    hGp_minDeg.trans (Nat.cast_le.mpr (minDegree_le_degree _ x))
  obtain ⟨T, i, j, T', hT_ord, hx_lt, hx_gt, hT'_sub, _, hT'_card, hx_adj, hC_reg, _⟩ :=
    exists_localBarrier_clusters_around_vertex hr hℓ1 hm_pos hη hd hε₁_pos hε₁_d4 hε₁_η hε₁_ε₂_η
      ht_ge G G'' hG''_le W0 C hC_disj hW0_union hW0_card hC_card hR_minDeg x hx_deg
  obtain ⟨c, v, hc, hv_fib, hv_no⟩ :=
    not_hasLocalBarrier_iff.mp hnf i (i.succAbove j) (Fin.succAbove_ne i j).symm
  exact exists_slicing_orderedCopy_of_localBarrier_clusters H hr hrh hd hd16 hα_pos h2α_η hε₁_pos
    hε₁_α hε_key hm_α hm_key (hG''_le.trans (deleteIntraIntervalEdges_le G _))
    (fun a ↦ C (T a).1 (T a).2) T' hT_ord (fun a ↦ hC_card (T a).1 (T a).2) hC_reg hT'_sub
    hT'_card i j x hx_lt hx_gt hx_adj c v hc hv_fib hv_no

/-- Asymptotic upper bound on the ordered cover threshold for ordered graphs without local
barriers (`2 ≤ χ_<(H)`): `δ_{cov}(H, n) ≤ (1 - 1 / (χ_<(H) - 1) + η) * n` for all sufficiently
large `n`. -/
theorem orderedCoverThreshold_le_of_not_hasLocalBarrier {h : ℕ} (H : SimpleGraph (Fin h))
    (hr : 2 ≤ H.intervalChromaticNumber) (hnf : ¬ HasLocalBarrier H) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      (orderedCoverThreshold H n : ℝ) ≤
        (1 - 1 / ((H.intervalChromaticNumber : ℝ) - 1) + η) * (n : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := cover_non_local_barrier H hr hnf (half_pos hη)
  refine ⟨max n₁ ⌈2 / η⌉₊, fun n hn ↦ ?_⟩
  set r := H.intervalChromaticNumber
  let thr : ℕ := ⌈(1 - 1 / ((r : ℝ) - 1) + η / 2) * (n : ℝ)⌉₊
  have hthr_le : orderedCoverThreshold H n ≤ thr := orderedCoverThreshold_le_of_forall
    fun G _ hdeg ↦ hn₁ n ((le_max_left _ _).trans hn) G
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hdeg))
  have hr2_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h1 : 1 / ((r : ℝ) - 1) ≤ 1 :=
    (div_le_one (by linarith only [hr2_r])).mpr (by linarith only [hr2_r])
  have hthr_lt : (thr : ℝ) < (1 - 1 / ((r : ℝ) - 1) + η / 2) * (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith only [h1, hη]) (Nat.cast_nonneg n))
  have h1_le : 1 ≤ (η / 2) * (n : ℝ) := by
    have := (div_le_iff₀ hη).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
    linarith only [this]
  have hle_cast : (orderedCoverThreshold H n : ℝ) ≤ (thr : ℝ) := Nat.cast_le.mpr hthr_le
  linarith only [hle_cast, hthr_lt, h1_le]

/-- Every ordered graph `H` on `Fin h` (`1 ≤ h`) with `H.intervalChromaticNumber ≤ 1` is edgeless,
and therefore admits an ordered `H`-cover in every ordered graph `G` on `Fin n` with `h ≤ n`. -/
theorem hasOrderedCover_of_intervalChromaticNumber_le_one {h n : ℕ} {H : SimpleGraph (Fin h)}
    (hh : 1 ≤ h) (hr : H.intervalChromaticNumber ≤ 1) (hn : h ≤ n)
    (G : SimpleGraph (Fin n)) : H.HasOrderedCover G := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  have hr1 : H.intervalChromaticNumber = 1 := le_antisymm hr (one_le_intervalChromaticNumber H)
  have hbot : H = ⊥ := intervalChromaticNumber_eq_one_iff.mp hr1
  intro v
  have her : h - 1 ≤ #(Finset.univ.erase v) := by
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; omega
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := exists_subset_card_eq her
  have hvS₀ : v ∉ S₀ := fun hv ↦ notMem_erase v _ (hS₀_sub hv)
  let S : Finset (Fin n) := insert v S₀
  have hS_card : #S = h := by rw [card_insert_of_notMem hvS₀, hS₀_card]; omega
  let e : Fin h ↪o Fin n := S.orderEmbOfFin hS_card
  have hv_mem : v ∈ Set.range e := by
    rw [range_orderEmbOfFin]; exact mem_coe.mpr (mem_insert_self v S₀)
  exact ⟨OrderedCopy.ofStrictMono e e.strictMono fun {a b} hadj ↦ by
    rw [hbot] at hadj; exact hadj.elim, hv_mem⟩

end CoverNonLocalBarrier

end Papers.arxiv_2112_02909
