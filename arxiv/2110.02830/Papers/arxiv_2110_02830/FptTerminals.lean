module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sugyani Mahapatra, Manikandan Narayanan, N
   S Narayanaswamy, "Parameterized Algorithms for the Steiner Arborescence Problem on a
   Hypercube", arXiv:2110.02830, https://arxiv.org/abs/2110.02830. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02830.Encoding
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.FineGrained
import CslibFrontier.Computability.Complexity.FineGrained.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# FPT Algorithm Parameterized by the Number of Terminals `|R|` (`thm:r:fpt`)

This module formalizes Theorem `thm:r:fpt` (`main.tex:225-230, Table 1`) of Mahapatra, Narayanan,
and Narayanaswamy (arXiv:2110.02830): the Minimum Steiner Arborescence problem on a hypercube
`Q⃗_m` is fixed-parameter tractable (`FPT`) when parameterized by the number of terminals `|R|`,
via a Dreyfus–Wagner-style subset dynamic program rooted at least common ancestors `LCA(S)`.

## Main definitions

* `optCostLCA`: optimal cost `optCostFrom m (lca S) S` of a Steiner arborescence rooted at
  `LCA(S)` spanning `S`.
* `maskLCA`, `bitListDist`, `isSubmask`, `maskIsSingleton`: executable bitmask helpers.
* `dwEntry`, `dwTable`, `dwDecidePad`: Dreyfus–Wagner dynamic programming table over terminal
  bitmasks `0, ..., N - 1` and its padded decision procedure.

## Main results

* `optCostLCA_le_split`, `exists_split_optCostLCA`, `optCostLCA_recurrence`: exact LCA-based
  Dreyfus–Wagner recurrence for hypercube Steiner arborescences.
* `sum_card_submasks_eq_three_pow`: exact submask iteration count `∑_{mask < 2^k} |submasks| = 3^k`
  matching the `O(3^{|R|} |R|^2 m)` bound of Table 1.
* `dwTable_getD_eq_optCostLCA`, `dwDecidePad_eq_true_iff`: exactness of the executable bitmask DP.
* `msa_decidableInExpTime_terminals`: `MSADecision` is decidable in time `2^{O(|R|)} · poly(n)`.
* `thm_r_fpt`: `MSADecision ∈ FPT encMSAInstance (fun x ↦ x.terminals.length)`.
-/

public section

namespace Papers.arxiv_2110_02830

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Exact LCA Dreyfus–Wagner Recurrence -/

/-- Optimal cost of a Steiner arborescence rooted at `lca S` spanning `S`. -/
noncomputable def optCostLCA (m : ℕ) (S : Finset (QVertex m)) : ℕ :=
  optCostFrom m (lca S) S

theorem optCostLCA_eq (m : ℕ) (S : Finset (QVertex m)) :
    optCostLCA m S = optCostFrom m (lca S) S := by rfl

/-- `optCostLCA m ∅ = 0`. -/
theorem optCostLCA_empty (m : ℕ) : optCostLCA m ∅ = 0 := by
  rw [optCostLCA_eq]
  obtain ⟨T, hsub, _⟩ := exists_arborescence_of_arcs (m := m) (r := lca ∅) (R := ∅)
    (∅ : Finset (QVertex m × QVertex m)) (by intro e he; simp at he) (by intro t ht; simp at ht)
  have hle : optCostFrom m (lca (∅ : Finset (QVertex m))) ∅ ≤ T.cost := optCostFrom_le T
  have h0 : T.cost ≤ 0 := Finset.card_le_card hsub
  omega

/-- `optCostLCA m {t} = 0`. -/
theorem optCostLCA_singleton {m : ℕ} (t : QVertex m) : optCostLCA m {t} = 0 := by
  rw [optCostLCA_eq, lca_singleton]
  obtain ⟨T, hsub, _⟩ := exists_arborescence_of_arcs (m := m) (r := t) (R := {t})
    (∅ : Finset (QVertex m × QVertex m)) (by intro e he; simp at he)
    (by intro s hs; rw [Finset.mem_singleton.mp hs])
  have hle : optCostFrom m t {t} ≤ T.cost := optCostFrom_le T
  have h0 : T.cost ≤ 0 := Finset.card_le_card hsub
  omega

/-- Connection between `optCost m R` and `optCostLCA m R` for non-empty `R`. -/
theorem optCost_eq_level_lca_add_optCostLCA {m : ℕ} {R : Finset (QVertex m)} (hR : R.Nonempty) :
    optCost m R = level (lca R) + optCostLCA m R := by
  rw [optCost_eq_optCostFrom, optCostLCA_eq,
    optCostFrom_eq_dist_add_optCostFrom_lca hR (fun _ _ _ hc ↦ by simp at hc),
    hammingDist_eq_level_sub_of_isAncestor (fun _ hc ↦ by simp at hc), level_zero]
  omega

/-- Upper bound `optCostLCA m S ≤ S.card * m`. -/
theorem optCostLCA_le_card_mul_dim {m : ℕ} (S : Finset (QVertex m)) :
    optCostLCA m S ≤ S.card * m := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [optCostLCA_empty]
  · obtain ⟨T, hT⟩ := exists_steinerArborescence_zero m S
    have h1 := optCost_eq_level_lca_add_optCostLCA hS
    have h2 : optCost m S ≤ T.cost := optCost_le T
    omega

/-- Monotonicity of `lca`: if `S₁ ⊆ S`, then `lca S` is an ancestor of `lca S₁`. -/
theorem lca_isAncestor_lca_of_subset {m : ℕ} {S₁ S : Finset (QVertex m)} (hsub : S₁ ⊆ S) :
    IsAncestor (lca S) (lca S₁) := by
  intro c hc
  rw [lca_apply_eq_true] at hc ⊢
  intro t ht
  exact hc t (hsub ht)

/-- **Split upper bound**: for any two non-empty subsets `S₁, S₂` covering `S` (`S₁ ∪ S₂ = S`),
`optCostLCA m S ≤ d(lca S, lca S₁) + optCostLCA m S₁ + d(lca S, lca S₂) + optCostLCA m S₂`. -/
theorem optCostLCA_le_split {m : ℕ} {S S₁ S₂ : Finset (QVertex m)}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hcov : S₁ ∪ S₂ = S) :
    optCostLCA m S ≤
      hammingDist (lca S) (lca S₁) + optCostLCA m S₁ +
        hammingDist (lca S) (lca S₂) + optCostLCA m S₂ := by
  have hsub₁ : S₁ ⊆ S := by rw [← hcov]; exact Finset.subset_union_left
  have hsub₂ : S₂ ⊆ S := by rw [← hcov]; exact Finset.subset_union_right
  have hr₁ : ∀ t ∈ S₁, IsAncestor (lca S) t := fun t ht ↦ lca_isAncestor (hsub₁ ht)
  have hr₂ : ∀ t ∈ S₂, IsAncestor (lca S) t := fun t ht ↦ lca_isAncestor (hsub₂ ht)
  obtain ⟨T₁, hT₁⟩ := exists_opt_arborescence_from hr₁
  obtain ⟨T₂, hT₂⟩ := exists_opt_arborescence_from hr₂
  let E := T₁.edges ∪ T₂.edges
  have hE_dir : ∀ e ∈ E, (directedHypercube m).Adj e.1 e.2 := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact T₁.edges_directed e h1
    · exact T₂.edges_directed e h2
  have hE_reach : ∀ t ∈ S, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) (lca S) t := by
    intro t ht
    rw [← hcov] at ht
    rcases Finset.mem_union.mp ht with ht₁ | ht₂
    · exact Relation.ReflTransGen.mono (fun x y h ↦ Finset.mem_union_left _ h) (lca S) t
        (T₁.reachable_of_mem_verts (T₁.terminals_subset ht₁))
    · exact Relation.ReflTransGen.mono (fun x y h ↦ Finset.mem_union_right _ h) (lca S) t
        (T₂.reachable_of_mem_verts (T₂.terminals_subset ht₂))
  obtain ⟨T, hT_sub, _⟩ := exists_arborescence_of_arcs E hE_dir hE_reach
  have h1 := optCostFrom_eq_dist_add_optCostFrom_lca hS₁ hr₁
  have h2 := optCostFrom_eq_dist_add_optCostFrom_lca hS₂ hr₂
  have hle : optCostLCA m S ≤ T₁.cost + T₂.cost := by
    calc optCostLCA m S ≤ T.cost := optCostFrom_le T
      _ ≤ E.card := Finset.card_le_card hT_sub
      _ ≤ T₁.edges.card + T₂.edges.card := Finset.card_union_le _ _
  rw [hT₁, hT₂, h1, h2] at hle
  rw [optCostLCA_eq] at hle
  rw [optCostLCA_eq, optCostLCA_eq, optCostLCA_eq]
  omega

/-- **Split lower bound**: for any terminal set `S` with `|S| ≥ 2`, there exists a proper non-empty
subset `S₁ ⊂ S` attaining `d(lca S, lca S₁) + optCostLCA S₁ + d(lca S, lca (S \ S₁)) +
optCostLCA (S \ S₁) ≤ optCostLCA S`. -/
theorem exists_split_optCostLCA {m : ℕ} {S : Finset (QVertex m)} (hcard : 2 ≤ S.card) :
    ∃ S₁ : Finset (QVertex m), S₁.Nonempty ∧ S₁ ⊂ S ∧
      hammingDist (lca S) (lca S₁) + optCostLCA m S₁ +
        hammingDist (lca S) (lca (S \ S₁)) + optCostLCA m (S \ S₁) ≤ optCostLCA m S := by
  classical
  set r := lca S
  have hr : ∀ t ∈ S, IsAncestor r t := fun t ht ↦ lca_isAncestor ht
  obtain ⟨T, hT⟩ := exists_opt_arborescence_from hr
  by_cases hrS : r ∈ S
  · -- Case 1: `r ∈ S`; split `S` into `{r}` and `S \ {r}`.
    let S₁ : Finset (QVertex m) := {r}
    have hS₁_ne : S₁.Nonempty := ⟨r, Finset.mem_singleton_self r⟩
    have hS₁_sub : S₁ ⊆ S := Finset.singleton_subset_iff.mpr hrS
    have hS₁_ssub : S₁ ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hS₁_sub, fun heq ↦ ?_⟩
      have : S.card = 1 := by rw [← heq]; simp [S₁]
      omega
    have hS₂_ne : (S \ S₁).Nonempty := Finset.sdiff_nonempty.mpr fun h ↦ by
      have := Finset.card_le_card h
      have : S₁.card = 1 := Finset.card_singleton r
      omega
    have hlca₁ : lca S₁ = r := lca_singleton r
    have hcost₁ : optCostLCA m S₁ = 0 := optCostLCA_singleton r
    have hd₁ : hammingDist r (lca S₁) = 0 := by rw [hlca₁, hammingDist_self]
    have hreach₂ : ∀ t ∈ S \ S₁, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ T.edges) r t :=
      fun t ht ↦ T.reachable_of_mem_verts (T.terminals_subset (Finset.sdiff_subset ht))
    obtain ⟨T₂, hT₂_sub, _⟩ := exists_arborescence_of_arcs T.edges T.edges_directed hreach₂
    have hopt₂ : optCostFrom m r (S \ S₁) ≤ T.cost :=
      (optCostFrom_le T₂).trans (Finset.card_le_card hT₂_sub)
    rw [optCostFrom_eq_dist_add_optCostFrom_lca hS₂_ne (fun t ht ↦ hr t (Finset.sdiff_subset ht))]
      at hopt₂
    refine ⟨S₁, hS₁_ne, hS₁_ssub, ?_⟩
    rw [optCostLCA_eq] at hcost₁ ⊢
    rw [optCostLCA_eq, optCostLCA_eq]
    dsimp only [r] at hd₁ hopt₂ hT ⊢
    omega
  · -- Case 2: `r ∉ S`; take the first child `u` of `r` along a path to some `t₀ ∈ S`, and split
    -- `S` into the subtree `C` below `u` and its complement `S \ (S ∩ C)`.
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have ht₀_ne : t₀ ≠ r := fun heq ↦ hrS (heq ▸ ht₀)
    have hreach₀ := T.reachable_of_mem_verts (T.terminals_subset ht₀)
    rcases Relation.ReflTransGen.cases_head hreach₀ with heq | ⟨u, hru, hut₀⟩
    · exact absurd heq.symm ht₀_ne
    let C : Finset (QVertex m) :=
      T.verts.filter fun v ↦ Relation.ReflTransGen (fun x y ↦ (x, y) ∈ T.edges) u v
    have hu_mem_V : u ∈ T.verts := (T.edges_mem_verts (r, u) hru).2
    have huC : u ∈ C := Finset.mem_filter.mpr ⟨hu_mem_V, Relation.ReflTransGen.refl⟩
    have ht₀C : t₀ ∈ C := Finset.mem_filter.mpr ⟨T.terminals_subset ht₀, hut₀⟩
    have hru_dir : (directedHypercube m).Adj r u := T.edges_directed (r, u) hru
    have hr_notC : r ∉ C := by
      intro hrC
      have hur_anc : IsAncestor u r := by
        have hpath := (Finset.mem_filter.mp hrC).2
        rw [isAncestor_iff_reflTransGen]
        exact Relation.ReflTransGen.mono (fun a b h ↦ T.edges_directed (a, b) h) u r hpath
      have hlt := level_lt_of_adj hru_dir
      have hle := level_le_of_isAncestor hur_anc
      omega
    let S₁ : Finset (QVertex m) := S ∩ C
    have hS₁_ne : S₁.Nonempty := ⟨t₀, Finset.mem_inter.mpr ⟨ht₀, ht₀C⟩⟩
    have hS₂_ne : (S \ S₁).Nonempty := by
      by_contra hmt
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hmt
      have hu_anc_all : ∀ t ∈ S, IsAncestor u t := by
        intro t ht
        have htC : t ∈ C := (Finset.mem_inter.mp (hmt ht)).2
        rw [isAncestor_iff_reflTransGen]
        exact Relation.ReflTransGen.mono (fun a b h ↦ T.edges_directed (a, b) h) u t
          (Finset.mem_filter.mp htC).2
      have hur : IsAncestor u r := isAncestor_lca_of_forall hu_anc_all
      have hlt := level_lt_of_adj hru_dir
      have hle := level_le_of_isAncestor hur
      omega
    have hS₁_ssub : S₁ ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq ↦ ?_⟩
      obtain ⟨w, hw⟩ := hS₂_ne
      rw [heq, Finset.sdiff_self] at hw
      exact Finset.notMem_empty w hw
    -- Partition `T.edges` into `E₁` (edges `(r, u)` plus edges inside `C`) and `E₂` (edges
    -- avoiding `C`).
    let E₁ : Finset (QVertex m × QVertex m) :=
      insert (r, u) (T.edges.filter fun e ↦ e.1 ∈ C ∧ e.2 ∈ C)
    let E₂ : Finset (QVertex m × QVertex m) :=
      T.edges.filter fun e ↦ e.1 ∉ C ∧ e.2 ∉ C
    have hE₁_sub : E₁ ⊆ T.edges := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact hru
      · exact (Finset.mem_filter.mp he').1
    have hE₂_sub : E₂ ⊆ T.edges := Finset.filter_subset _ _
    have hdisj : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have he₂' := (Finset.mem_filter.mp he₂).2
      rcases Finset.mem_insert.mp he₁ with rfl | he₁'
      · exact he₂'.2 huC
      · exact he₂'.1 (Finset.mem_filter.mp he₁').2.1
    have hsum_edges : E₁.card + E₂.card ≤ T.cost := by
      calc E₁.card + E₂.card = (E₁ ∪ E₂).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ T.edges.card := Finset.card_le_card (Finset.union_subset hE₁_sub hE₂_sub)
        _ = T.cost := rfl
    -- Every `t ∈ S₁` is reachable from `r` using only arcs in `E₁`.
    have hreach₁ : ∀ t ∈ S₁, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E₁) r t := by
      have hC_path : ∀ {v : QVertex m},
          Relation.ReflTransGen (fun x y ↦ (x, y) ∈ T.edges) u v →
          Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E₁) u v := by
        intro v hv
        induction hv with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b hua hab ih =>
          have haC : a ∈ C := Finset.mem_filter.mpr ⟨(T.edges_mem_verts (a, b) hab).1, hua⟩
          have hbC : b ∈ C := Finset.mem_filter.mpr
            ⟨(T.edges_mem_verts (a, b) hab).2, Relation.ReflTransGen.tail hua hab⟩
          have hmem : (a, b) ∈ E₁ := Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hab, haC, hbC⟩)
          exact Relation.ReflTransGen.tail ih hmem
      intro t ht
      have htC : t ∈ C := (Finset.mem_inter.mp ht).2
      exact Relation.ReflTransGen.head (Finset.mem_insert_self _ _)
        (hC_path (Finset.mem_filter.mp htC).2)
    -- Every `t ∈ S \ S₁` is reachable from `r` using only arcs in `E₂`.
    have hreach₂ : ∀ t ∈ S \ S₁, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E₂) r t := by
      have hnotC_path : ∀ {v : QVertex m},
          Relation.ReflTransGen (fun x y ↦ (x, y) ∈ T.edges) r v →
          v ∉ C →
          Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E₂) r v := by
        intro v hv hvnotC
        induction hv with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b hra hab ih =>
          have hanotC : a ∉ C := by
            intro haC
            have hbV : b ∈ T.verts := (T.edges_mem_verts (a, b) hab).2
            exact hvnotC (Finset.mem_filter.mpr
              ⟨hbV, Relation.ReflTransGen.tail (Finset.mem_filter.mp haC).2 hab⟩)
          have hmem : (a, b) ∈ E₂ := Finset.mem_filter.mpr ⟨hab, hanotC, hvnotC⟩
          exact Relation.ReflTransGen.tail (ih hanotC) hmem
      intro t ht
      have htS : t ∈ S := (Finset.mem_sdiff.mp ht).1
      have htnotC : t ∉ C := fun htC ↦
        (Finset.mem_sdiff.mp ht).2 (Finset.mem_inter.mpr ⟨htS, htC⟩)
      exact hnotC_path (T.reachable_of_mem_verts (T.terminals_subset htS)) htnotC
    obtain ⟨T₁, hT₁_sub, _⟩ := exists_arborescence_of_arcs E₁
      (fun e he ↦ T.edges_directed e (hE₁_sub he)) hreach₁
    obtain ⟨T₂, hT₂_sub, _⟩ := exists_arborescence_of_arcs E₂
      (fun e he ↦ T.edges_directed e (hE₂_sub he)) hreach₂
    have hopt₁ : optCostFrom m r S₁ ≤ E₁.card :=
      (optCostFrom_le T₁).trans (Finset.card_le_card hT₁_sub)
    have hopt₂ : optCostFrom m r (S \ S₁) ≤ E₂.card :=
      (optCostFrom_le T₂).trans (Finset.card_le_card hT₂_sub)
    rw [optCostFrom_eq_dist_add_optCostFrom_lca hS₁_ne
      (fun t ht ↦ hr t (Finset.inter_subset_left ht))] at hopt₁
    rw [optCostFrom_eq_dist_add_optCostFrom_lca hS₂_ne
      (fun t ht ↦ hr t (Finset.sdiff_subset ht))] at hopt₂
    refine ⟨S₁, hS₁_ne, hS₁_ssub, ?_⟩
    rw [optCostLCA_eq, optCostLCA_eq, optCostLCA_eq]
    dsimp only [r] at hopt₁ hopt₂ hT ⊢
    omega

/-- **Exact Dreyfus–Wagner LCA Recurrence**: for any `S` with `2 ≤ S.card`, `optCostLCA m S`
equals the minimum over non-empty proper subsets `S₁ ⊂ S` of
`d(lca S, lca S₁) + optCostLCA m S₁ + d(lca S, lca (S \ S₁)) + optCostLCA m (S \ S₁)`. -/
theorem optCostLCA_recurrence {m : ℕ} {S : Finset (QVertex m)} (hcard : 2 ≤ S.card) (v : ℕ) :
    optCostLCA m S ≤ v ↔
      ∃ S₁ : Finset (QVertex m), S₁.Nonempty ∧ S₁ ⊂ S ∧
        hammingDist (lca S) (lca S₁) + optCostLCA m S₁ +
          hammingDist (lca S) (lca (S \ S₁)) + optCostLCA m (S \ S₁) ≤ v := by
  constructor
  · intro hv
    obtain ⟨S₁, hne, hssub, hle⟩ := exists_split_optCostLCA hcard
    exact ⟨S₁, hne, hssub, hle.trans hv⟩
  · rintro ⟨S₁, hne, hssub, hle⟩
    have hS₂_ne : (S \ S₁).Nonempty := Finset.sdiff_nonempty.mpr hssub.not_subset
    have hcov : S₁ ∪ (S \ S₁) = S := Finset.union_sdiff_of_subset hssub.subset
    exact (optCostLCA_le_split hne hS₂_ne hcov).trans hle

/-! ### Exact `3 ^ k` Submask Iteration Count (Table 1) -/

private theorem add_testBit_of_disj {a b : ℕ}
    (hdisj : ∀ j, (a.testBit j && b.testBit j) = false) :
    ∀ j, (a + b).testBit j = (a.testBit j || b.testBit j) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    intro j
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have h0 := hdisj 0
      rw [Nat.testBit_zero, Nat.testBit_zero] at h0
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
      have hnc : a % 2 + b % 2 ≤ 1 := by
        rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2
        · omega
        · omega
        · omega
        · simp [h1, h2] at h0
      cases j with
      | zero =>
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2
        · have : (a + b) % 2 = 0 := by omega
          simp [this, h1, h2]
        · have : (a + b) % 2 = 1 := by omega
          simp [this, h1, h2]
        · have : (a + b) % 2 = 1 := by omega
          simp [this, h1, h2]
        · omega
      | succ k =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [hdiv]
        refine ih (a / 2) (by omega) (fun i ↦ ?_) k
        have hi := hdisj (i + 1)
        rwa [Nat.testBit_succ, Nat.testBit_succ] at hi

private theorem exists_testBit_ge_of_pow_le {k x : ℕ} (h : 2 ^ k ≤ x) :
    ∃ j ≥ k, x.testBit j = true := by
  induction k generalizing x with
  | zero =>
    have hx : 0 < x := by rw [pow_zero] at h; omega
    induction x using Nat.strongRecOn with
    | ind x ih =>
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · have hpos : 0 < x / 2 := by omega
        obtain ⟨j, _, hj⟩ := ih (x / 2) (by omega) (by rw [pow_zero]; omega) hpos
        exact ⟨j + 1, Nat.zero_le _, by rwa [Nat.testBit_succ]⟩
      · exact ⟨0, le_refl 0, by rw [Nat.testBit_zero]; simp [h1]⟩
  | succ k ih =>
    have hdiv : 2 ^ k ≤ x / 2 := by rw [Nat.pow_succ] at h; omega
    obtain ⟨j, hj, hbit⟩ := ih hdiv
    exact ⟨j + 1, by omega, by rwa [Nat.testBit_succ]⟩

private theorem testBit_two_pow_sub_one_of_lt {k i : ℕ} (hi : i < k) :
    (2 ^ k - 1).testBit i = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
      simp [hmod]
    | succ j =>
      rw [Nat.testBit_succ]
      have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by rw [Nat.pow_succ]; omega
      rw [hdiv]
      exact ih (by omega)

/-- The exact number of pairs `(mask, s)` with `s ⊆ mask ⊆ {0, ..., k - 1}` is `3 ^ k`
(matching the `O(3^{|R|} |R|^2 m)` bound of Table 1 in `main.tex`). -/
theorem sum_card_submasks_eq_three_pow (k : ℕ) :
    ∑ mask ∈ Finset.range (2 ^ k),
      ((Finset.range (2 ^ k)).filter fun s ↦
        ∀ i < k, s.testBit i = true → mask.testBit i = true).card = 3 ^ k := by
  classical
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.range (2 ^ k)).biUnion fun mask ↦
      ((Finset.range (2 ^ k)).filter fun s ↦
        ∀ i < k, s.testBit i = true → mask.testBit i = true).image fun s ↦ (mask, s)
  have hsum : ∑ mask ∈ Finset.range (2 ^ k),
      ((Finset.range (2 ^ k)).filter fun s ↦
        ∀ i < k, s.testBit i = true → mask.testBit i = true).card = pairs.card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun mask _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm
  rw [hsum]
  let encode : ℕ × ℕ → (Fin k → Fin 3) := fun p i ↦
    if p.2.testBit i.val then 2 else if p.1.testBit i.val then 1 else 0
  have hbij : pairs.card = Fintype.card (Fin k → Fin 3) := by
    refine Finset.card_bij (fun p _ ↦ encode p) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨m₁, hm₁, hp₁'⟩ := Finset.mem_biUnion.mp hp₁
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hp₁'
      obtain ⟨m₂, hm₂, hp₂'⟩ := Finset.mem_biUnion.mp hp₂
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hp₂'
      have hm₁_lt : m₁ < 2 ^ k := Finset.mem_range.mp hm₁
      have hm₂_lt : m₂ < 2 ^ k := Finset.mem_range.mp hm₂
      obtain ⟨hs₁_lt, hs₁_sub⟩ := Finset.mem_filter.mp hs₁
      obtain ⟨hs₂_lt, hs₂_sub⟩ := Finset.mem_filter.mp hs₂
      rw [Finset.mem_range] at hs₁_lt hs₂_lt
      have hbits : ∀ i < k, m₁.testBit i = m₂.testBit i ∧ s₁.testBit i = s₂.testBit i := by
        intro i hi
        have hfun := congrFun heq ⟨i, hi⟩
        dsimp only [encode] at hfun
        cases h1s : s₁.testBit i <;> cases h2s : s₂.testBit i <;>
          cases h1m : m₁.testBit i <;> cases h2m : m₂.testBit i <;>
          simp_all
      have hm_eq : m₁ = m₂ := Nat.eq_of_testBit_eq fun i ↦ by
        by_cases hi : i < k
        · exact (hbits i hi).1
        · rw [Nat.testBit_lt_two_pow
              (hm₁_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
            Nat.testBit_lt_two_pow
              (hm₂_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      have hs_eq : s₁ = s₂ := Nat.eq_of_testBit_eq fun i ↦ by
        by_cases hi : i < k
        · exact (hbits i hi).2
        · rw [Nat.testBit_lt_two_pow
              (hs₁_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
            Nat.testBit_lt_two_pow
              (hs₂_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      exact Prod.ext hm_eq hs_eq
    · intro f _
      let m := ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ f i ≠ 0), 2 ^ i.val
      let s := ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ f i = 2), 2 ^ i.val
      have hsum_bits : ∀ (A : Finset (Fin k)),
          (∑ i ∈ A, 2 ^ i.val) < 2 ^ k ∧
            ∀ j : ℕ, (∑ i ∈ A, 2 ^ i.val).testBit j =
              decide (∃ h : j < k, (⟨j, h⟩ : Fin k) ∈ A) := by
        intro A
        induction A using Finset.induction with
        | empty =>
          refine ⟨Nat.two_pow_pos k, fun j ↦ by simp⟩
        | @insert a B ha ih =>
          rw [Finset.sum_insert ha]
          have hdisj_bits : ∀ j,
              ((2 ^ a.val).testBit j && (∑ i ∈ B, 2 ^ i.val).testBit j) = false := by
            intro j
            rw [Nat.testBit_two_pow]
            by_cases hja : a.val = j
            · subst hja
              rw [ih.2 a.val]
              simp [a.isLt, ha]
            · simp [hja]
          have hadd_bit : ∀ j, (2 ^ a.val + ∑ i ∈ B, 2 ^ i.val).testBit j =
              ((2 ^ a.val).testBit j || (∑ i ∈ B, 2 ^ i.val).testBit j) :=
            add_testBit_of_disj hdisj_bits
          have hlt : 2 ^ a.val + ∑ i ∈ B, 2 ^ i.val < 2 ^ k := by
            by_contra hge
            push Not at hge
            obtain ⟨j, hj, hbit⟩ := exists_testBit_ge_of_pow_le hge
            rw [hadd_bit j, Nat.testBit_two_pow, ih.2 j] at hbit
            have hne : a.val ≠ j := by omega
            have hnotlt : ¬ j < k := by omega
            simp [hne, hnotlt] at hbit
          refine ⟨hlt, fun j ↦ ?_⟩
          rw [hadd_bit j, Nat.testBit_two_pow, ih.2 j]
          by_cases hjk : j < k
          · by_cases hja : a.val = j
            · have ha_eq : a = ⟨j, hjk⟩ := Fin.ext hja
              simp [hjk, ha_eq]
            · have ha_ne : ⟨j, hjk⟩ ≠ a := fun h ↦ hja (congrArg Fin.val h).symm
              simp [hjk, hja, ha_ne]
          · have hne : a.val ≠ j := by omega
            simp [hjk, hne]
      have hm_spec := hsum_bits (Finset.univ.filter fun i : Fin k ↦ f i ≠ 0)
      have hs_spec := hsum_bits (Finset.univ.filter fun i : Fin k ↦ f i = 2)
      have hp_mem : (m, s) ∈ pairs := by
        refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_spec.1,
          Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_spec.1, ?_⟩, rfl⟩⟩
        intro i hi hsi
        rw [hs_spec.2 i] at hsi
        rw [hm_spec.2 i]
        simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hsi ⊢
        obtain ⟨_, hf2⟩ := hsi
        exact ⟨hi, by rw [hf2]; decide⟩
      refine ⟨(m, s), hp_mem, ?_⟩
      funext i
      dsimp only [encode]
      rw [hs_spec.2 i.val, hm_spec.2 i.val]
      simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and, i.isLt,
        exists_true_left]
      have hfi_lt := (f i).isLt
      cases hval : (f i).val with
      | zero =>
        have h0 : f i = 0 := Fin.ext hval
        simp [h0]
      | succ n =>
        cases n with
        | zero =>
          have h1 : f i = 1 := Fin.ext hval
          simp [h1]
        | succ n =>
          cases n with
          | zero =>
            have h2 : f i = 2 := Fin.ext hval
            simp [h2]
          | succ _ => omega
  rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-! ### Bitmask Arithmetic Helpers -/

/-- Executable test that `s` is a submask of `mask` on the low `k` bits. -/
@[expose] def isSubmask (k s mask : ℕ) : Bool :=
  (List.range k).all fun i ↦ !s.testBit i || mask.testBit i

theorem isSubmask_eq_true_iff {k s mask : ℕ} :
    isSubmask k s mask = true ↔ ∀ i < k, s.testBit i = true → mask.testBit i = true := by
  simp only [isSubmask, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h i hi hs
    rcases h i hi with h1 | h2
    · exact absurd hs (by simp [h1])
    · exact h2
  · intro h i hi
    cases hs : s.testBit i
    · exact Or.inl rfl
    · exact Or.inr (h i hi hs)

/-- If every `1`-bit of `s` is a `1`-bit of `mask` (`s, mask < 2^k`), then `s ≤ mask` and the
complement `mask - s` has `1`-bits at precisely the positions where `mask` is `1` and `s` is `0`.
-/
private theorem submask_sub_spec {k s mask : ℕ} (hs_lt : s < 2 ^ k) (hm_lt : mask < 2 ^ k)
    (hsub : ∀ i < k, s.testBit i = true → mask.testBit i = true) :
    s ≤ mask ∧ ∀ i : ℕ, (mask - s).testBit i = (mask.testBit i && !s.testBit i) := by
  have hall : ∀ i : ℕ, s.testBit i = true → mask.testBit i = true := by
    intro i hi
    by_cases hik : i < k
    · exact hsub i hik hi
    · rw [Nat.testBit_lt_two_pow (hs_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
        at hi
      exact Bool.noConfusion hi
  have hle_and_bits : ∀ n : ℕ, ∀ a b : ℕ, a < 2 ^ n → b < 2 ^ n →
      (∀ i, a.testBit i = true → b.testBit i = true) →
      a ≤ b ∧ ∀ i, (b - a).testBit i = (b.testBit i && !a.testBit i) := by
    intro n
    induction n with
    | zero =>
      intro a b ha hb _
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      exact ⟨le_refl 0, fun i ↦ by simp⟩
    | succ n ih =>
      intro a b ha hb hbit
      have ha' : a / 2 < 2 ^ n := by
        rw [Nat.pow_succ] at ha; omega
      have hb' : b / 2 < 2 ^ n := by
        rw [Nat.pow_succ] at hb; omega
      have hbit' : ∀ i, (a / 2).testBit i = true → (b / 2).testBit i = true := by
        intro i hi
        have := hbit (i + 1)
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        exact this hi
      obtain ⟨hle', hsub'⟩ := ih (a / 2) (b / 2) ha' hb' hbit'
      have hmod : a % 2 ≤ b % 2 := by
        have h0 := hbit 0
        rw [Nat.testBit_zero, Nat.testBit_zero] at h0
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
        · omega
        · omega
        · simp [ha1, hb0] at h0
        · omega
      refine ⟨by omega, fun i ↦ ?_⟩
      cases i with
      | zero =>
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
        rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1
        · have : (b - a) % 2 = 0 := by omega
          simp [this, ha0, hb0]
        · have : (b - a) % 2 = 1 := by omega
          simp [this, ha0, hb1]
        · omega
        · have : (b - a) % 2 = 0 := by omega
          simp [this, ha1, hb1]
      | succ j =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : (b - a) / 2 = b / 2 - a / 2 := by omega
        rw [hdiv]
        exact hsub' j
  exact hle_and_bits k s mask hs_lt hm_lt hall

/-- Construct a bitmask in `< 2^k` from a predicate on `ℕ`. -/
private def buildMask (k : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range k).filter P).foldl (fun acc i ↦ acc + 2 ^ i) 0

private theorem buildMask_spec (k : ℕ) (P : ℕ → Bool) :
    buildMask k P < 2 ^ k ∧
      ∀ j : ℕ, (buildMask k P).testBit j = (decide (j < k) && P j) := by
  have hfold : ∀ (l : List ℕ), l.Nodup → (∀ i ∈ l, i < k) →
      (l.foldl (fun acc i ↦ acc + 2 ^ i) 0) < 2 ^ k ∧
      ∀ j : ℕ, (l.foldl (fun acc i ↦ acc + 2 ^ i) 0).testBit j = decide (j ∈ l) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ _
      exact ⟨Nat.two_pow_pos k, fun j ↦ by simp⟩
    | append_singleton xs a ih =>
      intro hnd hlt
      rw [List.nodup_append] at hnd
      obtain ⟨hxs_nd, _, hdisj⟩ := hnd
      have ha_not : a ∉ xs := fun h ↦ hdisj a h a List.mem_cons_self rfl
      have hxs_lt : ∀ i ∈ xs, i < k := fun i hi ↦ hlt i (List.mem_append_left _ hi)
      have ha_lt : a < k := hlt a (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨hsum_lt, hsum_bit⟩ := ih hxs_nd hxs_lt
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := xs.foldl (fun acc i ↦ acc + 2 ^ i) 0
      have hdisj_bits : ∀ j, (acc.testBit j && (2 ^ a).testBit j) = false := by
        intro j
        rw [hsum_bit j, Nat.testBit_two_pow]
        by_cases hja : a = j
        · subst hja; simp [ha_not]
        · simp [hja]
      have hbits : ∀ j, (acc + 2 ^ a).testBit j = decide (j ∈ xs ++ [a]) := by
        intro j
        rw [add_testBit_of_disj hdisj_bits j, hsum_bit j, Nat.testBit_two_pow]
        simp only [List.mem_append, List.mem_singleton, eq_comm (a := a)]
        cases h1 : decide (j ∈ xs) <;> cases h2 : decide (j = a) <;> simp_all
      have hlt_new : acc + 2 ^ a < 2 ^ k := by
        by_contra hge
        push Not at hge
        obtain ⟨j, hj, htop⟩ := exists_testBit_ge_of_pow_le hge
        rw [hbits j] at htop
        have hlt_j := hlt j (decide_eq_true_eq.mp htop)
        omega
      exact ⟨hlt_new, hbits⟩
  obtain ⟨hlt, hbit⟩ := hfold ((List.range k).filter P) (List.nodup_range.filter P)
    (fun i hi ↦ List.mem_range.mp (List.mem_filter.mp hi).1)
  refine ⟨hlt, fun j ↦ ?_⟩
  rw [buildMask, hbit j]
  simp [List.mem_filter, List.mem_range]

/-! ### Executable Bitmask Dynamic Program (`dwTable`, `dwDecidePad`) -/

/-- Executable coordinatewise LCA of the terminals selected by bitmask `mask`. -/
@[expose] def maskLCA (x : MSAInstance) (mask : ℕ) : List Bool :=
  (List.range x.dim).map fun c ↦
    (List.range x.terminals.length).all fun i ↦
      !mask.testBit i || (x.terminals.getD i []).getD c false

/-- Executable Hamming distance between two bitstrings of equal length (measured over `u.length`).
-/
@[expose] def bitListDist (u v : List Bool) : ℕ :=
  (List.range u.length).countP fun c ↦ u.getD c false != v.getD c false

/-- Executable test that all terminals selected by bitmask `mask` are identical (so the terminal
finset selected by `mask` has cardinality `≤ 1`). -/
@[expose] def maskIsSingleton (x : MSAInstance) (mask : ℕ) : Bool :=
  (List.range x.terminals.length).all fun i ↦
    !mask.testBit i ||
      (List.range x.terminals.length).all fun j ↦
        !mask.testBit j || decide (x.terminals.getD i [] = x.terminals.getD j [])

/-- One Dreyfus–Wagner DP table entry for bitmask `mask`, given previously computed entries `T`
for all `0 ≤ s < mask`. Entries are capped at `cap = x.terminals.length * x.dim`. -/
@[expose] def dwEntry (x : MSAInstance) (T : List ℕ) (mask : ℕ) : ℕ :=
  let cap := x.terminals.length * x.dim
  if mask == 0 || maskIsSingleton x mask then
    0
  else
    let lcaM := maskLCA x mask
    let cands :=
      ((List.range mask).filter fun s ↦
          decide (0 < s) && isSubmask x.terminals.length s mask).map fun s ↦
        let c := bitListDist lcaM (maskLCA x s) + T.getD s 0 +
          bitListDist lcaM (maskLCA x (mask - s)) + T.getD (mask - s) 0
        min cap c
    cands.foldl min cap

/-- Build the Dreyfus–Wagner DP table of length `N` for masks `0, 1, ..., N - 1`. -/
@[expose] def dwTable (x : MSAInstance) (N : ℕ) : List ℕ :=
  (List.range N).foldl (fun T mask ↦ T ++ [dwEntry x T mask]) []

/-- Padded decision procedure for `MSADecision`: takes `(x, N)` with `N` in unary (intended
`N = 2 ^ x.terminals.length`), verifies well-formedness, and compares the exact Dreyfus–Wagner
cost against `x.budget`. -/
@[expose] def dwDecidePad (p : MSAInstance × ℕ) : Bool :=
  let x := p.1
  let N := p.2
  if !msaWellFormedBool x then
    false
  else if x.terminals.isEmpty then
    true
  else
    let fullMask := N - 1
    let cost := bitListLevel (maskLCA x fullMask) + (dwTable x N).getD fullMask 0
    decide (cost ≤ x.budget)

/-- The terminal finset selected by bitmask `mask` in `x`. -/
def maskSet (x : MSAInstance) (mask : ℕ) : Finset (QVertex x.dim) :=
  (((List.range x.terminals.length).filter fun i ↦ mask.testBit i).map
    fun i ↦ toQVertex x.dim (x.terminals.getD i [])).toFinset

private theorem mem_maskSet_iff {x : MSAInstance} {mask : ℕ} {v : QVertex x.dim} :
    v ∈ maskSet x mask ↔
      ∃ i < x.terminals.length, mask.testBit i = true ∧
        toQVertex x.dim (x.terminals.getD i []) = v := by
  simp only [maskSet, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨fun ⟨i, ⟨hi, hb⟩, hv⟩ ↦ ⟨i, hi, hb, hv⟩, fun ⟨i, hi, hb, hv⟩ ↦ ⟨i, ⟨hi, hb⟩, hv⟩⟩

private theorem maskSet_nonempty_iff {x : MSAInstance} {mask : ℕ}
    (hlt : mask < 2 ^ x.terminals.length) :
    (maskSet x mask).Nonempty ↔ 0 < mask := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨i, _, hi, _⟩ := mem_maskSet_iff.mp hv
    by_contra h0
    have hm0 : mask = 0 := by omega
    subst hm0; simp at hi
  · intro hpos
    obtain ⟨j, _, hj⟩ := exists_testBit_ge_of_pow_le (k := 0) (x := mask) (by rw [pow_zero]; omega)
    have hj_lt : j < x.terminals.length := by
      by_contra hge
      push Not at hge
      have hfalse := Nat.testBit_lt_two_pow
        (hlt.trans_le (Nat.pow_le_pow_right (by norm_num) hge))
      exact Bool.noConfusion (hj.symm.trans hfalse)
    exact ⟨toQVertex x.dim (x.terminals.getD j []), mem_maskSet_iff.mpr ⟨j, hj_lt, hj, rfl⟩⟩

private theorem maskLCA_eq_toBitList_lca {x : MSAInstance} {mask : ℕ} :
    maskLCA x mask = toBitList (lca (maskSet x mask)) := by
  refine List.ext_getElem (by simp [maskLCA, length_toBitList]) fun c hc hc' ↦ ?_
  rw [getElem_toBitList]
  simp only [maskLCA, List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  rw [lca_apply_eq_true]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    mem_maskSet_iff]
  constructor
  · intro h t ⟨i, hi, hbit, ht⟩
    subst ht
    rcases h i hi with h0 | h1
    · exact absurd hbit (by simp [h0])
    · simpa [toQVertex_apply] using h1
  · intro h i hi
    cases hbit : mask.testBit i
    · exact Or.inl rfl
    · exact Or.inr (by simpa [toQVertex_apply] using h _ ⟨i, hi, hbit, rfl⟩)

private theorem bitListDist_eq_hammingDist {m : ℕ} {u v : List Bool}
    (hu : u.length = m) (_hv : v.length = m) :
    bitListDist u v = hammingDist (toQVertex m u) (toQVertex m v) := by
  rw [bitListDist, hu, hammingDist, List.countP_eq_length_filter]
  have hmap : List.range m = (List.finRange m).map Fin.val := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  have hnd := (List.nodup_finRange m).filter
    ((fun c ↦ u.getD c false != v.getD c false) ∘ Fin.val)
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext c
  simp [toQVertex_apply]

private theorem maskIsSingleton_eq_true_iff {x : MSAInstance} {mask : ℕ}
    (hwf : ∀ t ∈ x.terminals, t.length = x.dim) :
    maskIsSingleton x mask = true ↔ (maskSet x mask).card ≤ 1 := by
  have hlen : ∀ i < x.terminals.length, (x.terminals.getD i []).length = x.dim := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hwf _ (List.getElem_mem hi)
  simp only [maskIsSingleton, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, Finset.card_le_one, mem_maskSet_iff]
  constructor
  · intro h a ha b hb
    obtain ⟨i, hi, hbi, rfl⟩ := ha
    obtain ⟨j, hj, hbj, rfl⟩ := hb
    rcases h i hi with h1 | h2
    · exact absurd hbi (by simp [h1])
    · rcases h2 j hj with h3 | h4
      · exact absurd hbj (by simp [h3])
      · rw [h4]
  · intro h i hi
    cases hbi : mask.testBit i
    · exact Or.inl rfl
    · right
      intro j hj
      cases hbj : mask.testBit j
      · exact Or.inl rfl
      · right
        have heq := h _ ⟨i, hi, hbi, rfl⟩ _ ⟨j, hj, hbj, rfl⟩
        rw [← toBitList_toQVertex (hlen i hi), ← toBitList_toQVertex (hlen j hj), heq]

private theorem foldl_min_le_init (l : List ℕ) (init : ℕ) : l.foldl min init ≤ init := by
  induction l generalizing init with
  | nil => exact le_refl init
  | cons a as ih => exact (ih (min init a)).trans (Nat.min_le_left init a)

private theorem foldl_min_le_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) :
    l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (foldl_min_le_init as (min init x)).trans (Nat.min_le_right init x)
    · exact ih hx'

private theorem le_foldl_min {l : List ℕ} {init b : ℕ}
    (hinit : b ≤ init) (hl : ∀ x ∈ l, b ≤ x) : b ≤ l.foldl min init := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a as ih =>
    exact ih (le_min hinit (hl a List.mem_cons_self))
      (fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

private theorem dwEntry_le_cap (x : MSAInstance) (T : List ℕ) (mask : ℕ) :
    dwEntry x T mask ≤ x.terminals.length * x.dim := by
  unfold dwEntry
  split_ifs
  · exact Nat.zero_le _
  · exact foldl_min_le_init _ _

private theorem dwTable_length (x : MSAInstance) (N : ℕ) :
    (dwTable x N).length = N := by
  rw [dwTable]
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, ih]

private theorem dwTable_succ (x : MSAInstance) (n : ℕ) :
    dwTable x (n + 1) = dwTable x n ++ [dwEntry x (dwTable x n) n] := by
  simp only [dwTable, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem dwTable_getD_lt {x : MSAInstance} {N i : ℕ} (hi : i < N) :
    (dwTable x N).getD i 0 = (dwTable x (i + 1)).getD i 0 := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst h; rfl
    · have hin : i < n := by omega
      rw [dwTable_succ, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [dwTable_length]; exact hin),
        ← List.getD_eq_getElem?_getD]
      exact ih hin

/-- **Exactness of the Dreyfus–Wagner DP table**: for every well-formed `MSAInstance` `x` and
every bitmask `mask < N ≤ 2 ^ x.terminals.length`, the `mask`-th entry of `dwTable x N` equals
`optCostLCA x.dim (maskSet x mask)`. -/
theorem dwTable_getD_eq_optCostLCA {x : MSAInstance}
    (hwf : ∀ t ∈ x.terminals, t.length = x.dim) {N mask : ℕ}
    (hN : N ≤ 2 ^ x.terminals.length) (hmask : mask < N) :
    (dwTable x N).getD mask 0 = optCostLCA x.dim (maskSet x mask) := by
  rw [dwTable_getD_lt hmask]
  induction mask using Nat.strongRecOn with
  | ind mask ih =>
    have hm_lt : mask < 2 ^ x.terminals.length := lt_of_lt_of_le hmask hN
    rw [dwTable_succ, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [dwTable_length]), dwTable_length, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    unfold dwEntry
    have hcard_le : (maskSet x mask).card ≤ x.terminals.length := by
      calc (maskSet x mask).card ≤
          (((List.range x.terminals.length).filter fun i ↦ mask.testBit i).map
            fun i ↦ toQVertex x.dim (x.terminals.getD i [])).length := List.toFinset_card_le _
        _ = ((List.range x.terminals.length).filter fun i ↦ mask.testBit i).length :=
            List.length_map _
        _ ≤ (List.range x.terminals.length).length := List.length_filter_le _ _
        _ = x.terminals.length := List.length_range
    have hopt_le_cap : optCostLCA x.dim (maskSet x mask) ≤ x.terminals.length * x.dim :=
      (optCostLCA_le_card_mul_dim _).trans (Nat.mul_le_mul_right x.dim hcard_le)
    split_ifs with hbase
    · simp only [Bool.or_eq_true, beq_iff_eq, maskIsSingleton_eq_true_iff hwf] at hbase
      rcases hbase with rfl | hle1
      · have hmt : maskSet x 0 = ∅ := by
          ext v; simp [mem_maskSet_iff]
        rw [hmt, optCostLCA_empty]
      · rcases (maskSet x mask).eq_empty_or_nonempty with hmt | hne
        · rw [hmt, optCostLCA_empty]
        · have h1 : (maskSet x mask).card = 1 :=
            le_antisymm hle1 (Finset.one_le_card.mpr hne)
          obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
          rw [ht, optCostLCA_singleton]
    · simp only [Bool.or_eq_true, beq_iff_eq, maskIsSingleton_eq_true_iff hwf, not_or] at hbase
      obtain ⟨hm_ne0, hgt1⟩ := hbase
      have hcard2 : 2 ≤ (maskSet x mask).card := by omega
      have hlca_len : ∀ mk : ℕ, (maskLCA x mk).length = x.dim := fun mk ↦ by simp [maskLCA]
      have hdist_eq : ∀ s : ℕ, bitListDist (maskLCA x mask) (maskLCA x s) =
          hammingDist (lca (maskSet x mask)) (lca (maskSet x s)) := fun s ↦ by
        rw [bitListDist_eq_hammingDist (hlca_len mask) (hlca_len s),
          maskLCA_eq_toBitList_lca, maskLCA_eq_toBitList_lca,
          toQVertex_toBitList, toQVertex_toBitList]
      apply le_antisymm
      · -- Upper bound: `foldl min cap cands ≤ optCostLCA`.
        obtain ⟨S₁, hS₁_ne, hS₁_ssub, hsplit⟩ := exists_split_optCostLCA hcard2
        classical
        let P : ℕ → Bool := fun i ↦
          mask.testBit i && decide (toQVertex x.dim (x.terminals.getD i []) ∈ S₁)
        let s := buildMask x.terminals.length P
        obtain ⟨hs_lt, hs_bit⟩ := buildMask_spec x.terminals.length P
        have hs_sub : ∀ i < x.terminals.length, s.testBit i = true → mask.testBit i = true := by
          intro i hi hsi
          rw [hs_bit i] at hsi
          simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hsi
          exact hsi.2.1
        obtain ⟨hs_le_m, hcomp_bit⟩ := submask_sub_spec hs_lt hm_lt hs_sub
        have hs_set : maskSet x s = S₁ := by
          ext v
          rw [mem_maskSet_iff]
          constructor
          · rintro ⟨i, hi, hsi, rfl⟩
            rw [hs_bit i] at hsi
            simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hsi
            exact hsi.2.2
          · intro hv
            obtain ⟨i, hi, hmi, rfl⟩ := mem_maskSet_iff.mp (hS₁_ssub.subset hv)
            refine ⟨i, hi, ?_, rfl⟩
            rw [hs_bit i]
            simp only [P, decide_eq_true_eq, Bool.and_eq_true]
            exact ⟨hi, hmi, hv⟩
        have hcomp_set : maskSet x (mask - s) = maskSet x mask \ S₁ := by
          ext v
          rw [mem_maskSet_iff, Finset.mem_sdiff, mem_maskSet_iff]
          constructor
          · rintro ⟨i, hi, hci, rfl⟩
            rw [hcomp_bit i, hs_bit i] at hci
            simp only [P, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_false_iff_not] at hci
            refine ⟨⟨i, hi, hci.1, rfl⟩, ?_⟩
            rcases hci.2 with h1 | h2
            · exact absurd hi (by simp [h1])
            · rcases h2 with h2a | h2b
              · exact absurd hci.1 (by simp [h2a])
              · exact h2b
          · rintro ⟨⟨i, hi, hmi, rfl⟩, hvnot⟩
            refine ⟨i, hi, ?_, rfl⟩
            rw [hcomp_bit i, hs_bit i]
            simp only [P, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_false_iff_not]
            exact ⟨hmi, Or.inr (Or.inr hvnot)⟩
        have hs_pos : 0 < s := (maskSet_nonempty_iff hs_lt).mp (hs_set ▸ hS₁_ne)
        have hcomp_ne : (maskSet x (mask - s)).Nonempty :=
          hcomp_set ▸ Finset.sdiff_nonempty.mpr hS₁_ssub.not_subset
        have hcomp_pos : 0 < mask - s :=
          (maskSet_nonempty_iff (lt_of_le_of_lt (Nat.sub_le mask s) hm_lt)).mp hcomp_ne
        have hs_lt_m : s < mask := by omega
        have hcomp_lt_m : mask - s < mask := by omega
        have hs_in : s ∈ (List.range mask).filter
            (fun t ↦ decide (0 < t) && isSubmask x.terminals.length t mask) := by
          simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
            isSubmask_eq_true_iff]
          exact ⟨hs_lt_m, hs_pos, hs_sub⟩
        let evalCand : ℕ → ℕ := fun t ↦
          min (x.terminals.length * x.dim)
            (bitListDist (maskLCA x mask) (maskLCA x t) + (dwTable x mask).getD t 0 +
              bitListDist (maskLCA x mask) (maskLCA x (mask - t)) +
              (dwTable x mask).getD (mask - t) 0)
        have hval_in : evalCand s ∈
            ((List.range mask).filter fun t ↦
              decide (0 < t) && isSubmask x.terminals.length t mask).map evalCand :=
          List.mem_map_of_mem hs_in
        have hle1 : (((List.range mask).filter fun t ↦
              decide (0 < t) && isSubmask x.terminals.length t mask).map evalCand).foldl
            min (x.terminals.length * x.dim) ≤ evalCand s :=
          foldl_min_le_of_mem hval_in
        have hih_s : (dwTable x mask).getD s 0 = optCostLCA x.dim (maskSet x s) := by
          rw [dwTable_getD_lt hs_lt_m]
          exact ih s hs_lt_m (lt_trans hs_lt_m hmask)
        have hih_c : (dwTable x mask).getD (mask - s) 0 =
            optCostLCA x.dim (maskSet x (mask - s)) := by
          rw [dwTable_getD_lt hcomp_lt_m]
          exact ih (mask - s) hcomp_lt_m (lt_trans hcomp_lt_m hmask)
        have heval_le : evalCand s ≤ optCostLCA x.dim (maskSet x mask) := by
          dsimp only [evalCand]
          rw [hdist_eq s, hdist_eq (mask - s), hih_s, hih_c, hs_set, hcomp_set]
          exact (Nat.min_le_right _ _).trans hsplit
        exact hle1.trans heval_le
      · -- Lower bound: `optCostLCA ≤ foldl min cap cands`.
        refine le_foldl_min hopt_le_cap fun c hc ↦ ?_
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
          isSubmask_eq_true_iff] at hs
        obtain ⟨hs_lt_m, hs_pos, hs_sub⟩ := hs
        have hs_lt : s < 2 ^ x.terminals.length := lt_trans hs_lt_m hm_lt
        have hcomp_lt_m : mask - s < mask := by omega
        have hcomp_pos : 0 < mask - s := by omega
        obtain ⟨_, hcomp_bit⟩ := submask_sub_spec hs_lt hm_lt hs_sub
        have hS₁_ne : (maskSet x s).Nonempty := (maskSet_nonempty_iff hs_lt).mpr hs_pos
        have hS₂_ne : (maskSet x (mask - s)).Nonempty :=
          (maskSet_nonempty_iff (lt_trans hcomp_lt_m hm_lt)).mpr hcomp_pos
        have hcov : maskSet x s ∪ maskSet x (mask - s) = maskSet x mask := by
          ext v
          simp only [Finset.mem_union, mem_maskSet_iff]
          constructor
          · rintro (⟨i, hi, hsi, rfl⟩ | ⟨i, hi, hci, rfl⟩)
            · exact ⟨i, hi, hs_sub i hi hsi, rfl⟩
            · rw [hcomp_bit i, Bool.and_eq_true] at hci
              exact ⟨i, hi, hci.1, rfl⟩
          · rintro ⟨i, hi, hmi, rfl⟩
            cases hsi : s.testBit i
            · right
              refine ⟨i, hi, ?_, rfl⟩
              rw [hcomp_bit i]; simp [hmi, hsi]
            · left
              exact ⟨i, hi, hsi, rfl⟩
        have hih_s : (dwTable x mask).getD s 0 = optCostLCA x.dim (maskSet x s) := by
          rw [dwTable_getD_lt hs_lt_m]
          exact ih s hs_lt_m (lt_trans hs_lt_m hmask)
        have hih_c : (dwTable x mask).getD (mask - s) 0 =
            optCostLCA x.dim (maskSet x (mask - s)) := by
          rw [dwTable_getD_lt hcomp_lt_m]
          exact ih (mask - s) hcomp_lt_m (lt_trans hcomp_lt_m hmask)
        dsimp only
        rw [hdist_eq s, hdist_eq (mask - s), hih_s, hih_c]
        exact le_min hopt_le_cap (optCostLCA_le_split hS₁_ne hS₂_ne hcov)

/-- For any well-formed non-empty instance `x`, the Dreyfus–Wagner table entry at the full mask
plus the level of the full-mask LCA equals `optCost x.dim (toTerminalFinset x)`. -/
theorem dwTable_optCost_eq {x : MSAInstance}
    (hwf : ∀ t ∈ x.terminals, t.length = x.dim) (hne : x.terminals ≠ []) :
    bitListLevel (maskLCA x (2 ^ x.terminals.length - 1)) +
      (dwTable x (2 ^ x.terminals.length)).getD (2 ^ x.terminals.length - 1) 0 =
        optCost x.dim (toTerminalFinset x) := by
  have hk_pos : 0 < x.terminals.length := List.length_pos_iff.mpr hne
  set k := x.terminals.length
  set fullMask := 2 ^ k - 1
  have hfull_lt : fullMask < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos
  have hfull_bit : ∀ i < k, fullMask.testBit i = true :=
    fun _ hi ↦ testBit_two_pow_sub_one_of_lt hi
  have hfull_set : maskSet x fullMask = toTerminalFinset x := by
    ext v
    rw [mem_maskSet_iff, mem_toTerminalFinset_iff]
    constructor
    · rintro ⟨i, hi, _, rfl⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact ⟨x.terminals[i], List.getElem_mem hi, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
      refine ⟨i, hi, hfull_bit i hi, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hRne : (toTerminalFinset x).Nonempty := by
    rw [← hfull_set]
    exact (maskSet_nonempty_iff hfull_lt).mpr (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hk_pos.ne'))
  have htab := dwTable_getD_eq_optCostLCA hwf (le_refl (2 ^ k)) hfull_lt
  have hlca_lev : bitListLevel (maskLCA x fullMask) = level (lca (toTerminalFinset x)) := by
    rw [maskLCA_eq_toBitList_lca, hfull_set, bitListLevel_eq_level (length_toBitList _),
      toQVertex_toBitList]
  rw [htab, hfull_set, hlca_lev, ← optCost_eq_level_lca_add_optCostLCA hRne]

/-- **Exact correctness of `dwDecidePad` at `N = 2 ^ x.terminals.length`**. -/
theorem dwDecidePad_eq_true_iff (x : MSAInstance) :
    dwDecidePad (x, 2 ^ x.terminals.length) = true ↔ x ∈ MSADecision := by
  rw [mem_MSADecision_iff, dwDecidePad]
  dsimp only
  cases hwf : msaWellFormedBool x
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro ⟨h, _⟩
    exact Bool.noConfusion (hwf.symm.trans ((msaWellFormedBool_eq_true_iff x).mpr h))
  · have hwf' : ∀ t ∈ x.terminals, t.length = x.dim := (msaWellFormedBool_eq_true_iff x).mp hwf
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, and_iff_right hwf']
    cases hmt : x.terminals.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      rw [dwTable_optCost_eq hwf' (List.isEmpty_eq_false_iff.mp hmt)]
    · simp only [↓reduceIte, true_iff]
      have hnil : x.terminals = [] := List.isEmpty_iff.mp hmt
      have hRmt : toTerminalFinset x = ∅ := by
        ext v; simp [mem_toTerminalFinset_iff, hnil]
      rw [hRmt, optCost_eq_optCostFrom]
      obtain ⟨T, hsub, _⟩ := exists_arborescence_of_arcs (m := x.dim) (r := zeroVertex x.dim)
        (R := ∅) (∅ : Finset (QVertex x.dim × QVertex x.dim))
        (by intro e he; simp at he) (by intro t ht; simp at ht)
      have hle : optCostFrom x.dim (zeroVertex x.dim) ∅ ≤ T.cost := optCostFrom_le T
      have h0 : T.cost ≤ 0 := Finset.card_le_card hsub
      omega

/-! ### Polynomial-Time Bounds on Padded Input & `thm:r:fpt` (`main.tex:225-230`) -/

open ComputableInPolyTime in
/-- Convert `encList encBool` to `encBits` in polynomial time. -/
private theorem computableInPolyTime_listBool_to_bits :
    ComputableInPolyTime (fun l : List Bool ↦ l) (encList encBool) encBits := by
  have hfold : (fun l : List Bool ↦ l) = fun l : List Bool ↦
      l.foldl (fun acc b ↦ acc ++ [b]) [] := by
    funext l
    have hgen : ∀ (acc : List Bool), l.foldl (fun a b ↦ a ++ [b]) acc = acc ++ l := by
      induction l with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.append_assoc, List.singleton_append]
    simpa using (hgen []).symm
  rw [hfold]
  have hstep : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × Bool ↦ q.1.2 ++ [q.2])
      (encPair (encPair (encList encBool) encBits) encBool) encBits := by
    polytime
  refine foldlWithInput_of_bounded_growth (encA := encBool) (encL := encList encBool)
    (const []) ⟨id', hstep, inferInstance, inferInstance⟩
    (growth := fun _ ↦ 1) ⟨PolyBounded.const 1, fun _ acc b _ ↦ ?_⟩
  simp [encBits_apply]

open ComputableInPolyTime in
/-- `isSubmask` is polynomial-time with `k, s, mask` in unary. -/
@[fun_prop]
theorem computableInPolyTime_isSubmask :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ isSubmask p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encBool := by
  unfold isSubmask
  let encP := encPair (encPair encUnary encUnary) encUnary
  let encQ := encPair encP encUnary
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) encP encUnary :=
    (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
  have hs : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.1.2) encQ encNat :=
    unary_to_binary.comp ((snd encUnary encUnary).comp
      ((fst (encPair encUnary encUnary) encUnary).comp (fst encP encUnary)))
  have hm : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.1.2) encQ encNat :=
    unary_to_binary.comp ((snd (encPair encUnary encUnary) encUnary).comp (fst encP encUnary))
  have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ q.2) encQ encUnary :=
    snd encP encUnary
  exact allWithInput (range.comp hk)
    (bool_or.comp ((bool_not.comp (binary_testBit hs hi)).prod (binary_testBit hm hi)))

open ComputableInPolyTime in
/-- `maskLCA` is polynomial-time on `(x, mask)` with `mask` in unary. -/
@[fun_prop]
theorem computableInPolyTime_maskLCA :
    ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ maskLCA p.1 p.2)
      (encPair encMSAInstance encUnary) encBits := by
  unfold maskLCA
  let encP := encPair encMSAInstance encUnary
  let encQ1 := encPair encP encUnary
  let encQ2 := encPair encQ1 encUnary
  have hx1 : ComputableInPolyTime (fun q : (MSAInstance × ℕ) × ℕ ↦ q.1.1) encQ1 encMSAInstance :=
    (fst encMSAInstance encUnary).comp (fst encP encUnary)
  have htest : ComputableInPolyTime
      (fun q : ((MSAInstance × ℕ) × ℕ) × ℕ ↦
        !q.1.1.2.testBit q.2 || (q.1.1.1.terminals.getD q.2 []).getD q.1.2 false)
      encQ2 encBool := by
    have hm : ComputableInPolyTime (fun q : ((MSAInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.2) encQ2 encNat :=
      unary_to_binary.comp ((snd encMSAInstance encUnary).comp
        ((fst encP encUnary).comp (fst encQ1 encUnary)))
    have hi : ComputableInPolyTime (fun q : ((MSAInstance × ℕ) × ℕ) × ℕ ↦ q.2) encQ2 encUnary :=
      snd encQ1 encUnary
    have hts : ComputableInPolyTime (fun q : ((MSAInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.1.terminals)
        encQ2 (encList encBits) :=
      computableInPolyTime_msaTerminals.comp (hx1.comp (fst encQ1 encUnary))
    have hrow : ComputableInPolyTime
        (fun q : ((MSAInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.1.terminals.getD q.2 []) encQ2 encBits :=
      listGetDWithInput hts hi []
    have hc : ComputableInPolyTime (fun q : ((MSAInstance × ℕ) × ℕ) × ℕ ↦ q.1.2) encQ2 encUnary :=
      (snd encP encUnary).comp (fst encQ1 encUnary)
    have hbit : ComputableInPolyTime
        (fun q : ((MSAInstance × ℕ) × ℕ) × ℕ ↦ (q.1.1.1.terminals.getD q.2 []).getD q.1.2 false)
        encQ2 encBool :=
      (bitsGetD false).comp (hrow.prod hc)
    exact bool_or.comp ((bool_not.comp (binary_testBit hm hi)).prod hbit)
  have hcoord : ComputableInPolyTime
      (fun q : (MSAInstance × ℕ) × ℕ ↦
        (List.range q.1.1.terminals.length).all fun i ↦
          !q.1.2.testBit i || (q.1.1.terminals.getD i []).getD q.2 false)
      encQ1 encBool :=
    allWithInput (range.comp ((length_list encBits).comp
      (computableInPolyTime_msaTerminals.comp hx1))) htest
  have hlist : ComputableInPolyTime
      (fun p : MSAInstance × ℕ ↦
        (List.range p.1.dim).map fun c ↦
          (List.range p.1.terminals.length).all fun i ↦
            !p.2.testBit i || (p.1.terminals.getD i []).getD c false)
      encP (encList encBool) :=
    mapWithInput (range.comp (computableInPolyTime_msaDim.comp (fst encMSAInstance encUnary)))
      hcoord
  exact computableInPolyTime_listBool_to_bits.comp hlist

open ComputableInPolyTime in
/-- `bitListDist` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_bitListDist :
    ComputableInPolyTime (fun p : List Bool × List Bool ↦ bitListDist p.1 p.2)
      (encPair encBits encBits) encUnary := by
  unfold bitListDist
  have h : (fun p : List Bool × List Bool ↦
      (List.range p.1.length).countP fun c ↦ p.1.getD c false != p.2.getD c false) =
      fun p : List Bool × List Bool ↦
        ((List.range p.1.length).filter fun c ↦ p.1.getD c false != p.2.getD c false).length := by
    funext p; exact List.countP_eq_length_filter
  rw [h]
  polytime

open ComputableInPolyTime in
/-- `maskIsSingleton` is polynomial-time on `(x, mask)` with `mask` in unary. -/
@[fun_prop]
theorem computableInPolyTime_maskIsSingleton :
    ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ maskIsSingleton p.1 p.2)
      (encPair encMSAInstance encUnary) encBool := by
  unfold maskIsSingleton
  let encP := encPair encMSAInstance encUnary
  let encQ1 := encPair encP encUnary
  have hx1 : ComputableInPolyTime (fun q : (MSAInstance × ℕ) × ℕ ↦ q.1.1) encQ1 encMSAInstance :=
    (fst encMSAInstance encUnary).comp (fst encP encUnary)
  have hinner_test : ComputableInPolyTime
      (fun q : ((MSAInstance × ℕ) × ℕ) × ℕ ↦
        !q.1.1.2.testBit q.2 ||
          decide (q.1.1.1.terminals.getD q.1.2 [] = q.1.1.1.terminals.getD q.2 []))
      (encPair encQ1 encUnary) encBool := by
    have hm : ComputableInPolyTime (fun q : ((MSAInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.2)
        (encPair encQ1 encUnary) encNat :=
      unary_to_binary.comp ((snd encMSAInstance encUnary).comp
        ((fst encP encUnary).comp (fst encQ1 encUnary)))
    have hi : ComputableInPolyTime (fun q : ((MSAInstance × ℕ) × ℕ) × ℕ ↦ q.1.2)
        (encPair encQ1 encUnary) encUnary :=
      (snd encP encUnary).comp (fst encQ1 encUnary)
    have hj : ComputableInPolyTime (fun q : ((MSAInstance × ℕ) × ℕ) × ℕ ↦ q.2)
        (encPair encQ1 encUnary) encUnary :=
      snd encQ1 encUnary
    have hts : ComputableInPolyTime (fun q : ((MSAInstance × ℕ) × ℕ) × ℕ ↦ q.1.1.1.terminals)
        (encPair encQ1 encUnary) (encList encBits) :=
      computableInPolyTime_msaTerminals.comp (hx1.comp (fst encQ1 encUnary))
    have heq : ComputableInPolyTime
        (fun q : ((MSAInstance × ℕ) × ℕ) × ℕ ↦
          decide (q.1.1.1.terminals.getD q.1.2 [] = q.1.1.1.terminals.getD q.2 []))
        (encPair encQ1 encUnary) encBool :=
      decide_eq' (listGetDWithInput hts hi []) (listGetDWithInput hts hj [])
    exact bool_or.comp ((bool_not.comp (binary_testBit hm hj)).prod heq)
  have hinner : ComputableInPolyTime
      (fun q : (MSAInstance × ℕ) × ℕ ↦
        !q.1.2.testBit q.2 ||
          (List.range q.1.1.terminals.length).all fun j ↦
            !q.1.2.testBit j || decide (q.1.1.terminals.getD q.2 [] = q.1.1.terminals.getD j []))
      encQ1 encBool := by
    have hm : ComputableInPolyTime (fun q : (MSAInstance × ℕ) × ℕ ↦ q.1.2) encQ1 encNat :=
      unary_to_binary.comp ((snd encMSAInstance encUnary).comp (fst encP encUnary))
    have hi : ComputableInPolyTime (fun q : (MSAInstance × ℕ) × ℕ ↦ q.2) encQ1 encUnary :=
      snd encP encUnary
    have hall := allWithInput
      (test := fun (q : (MSAInstance × ℕ) × ℕ) j ↦
        !q.1.2.testBit j || decide (q.1.1.terminals.getD q.2 [] = q.1.1.terminals.getD j []))
      (range.comp ((length_list encBits).comp
        (computableInPolyTime_msaTerminals.comp hx1))) hinner_test
    exact bool_or.comp ((bool_not.comp (binary_testBit hm hi)).prod hall)
  exact allWithInput (range.comp ((length_list encBits).comp
    (computableInPolyTime_msaTerminals.comp (fst encMSAInstance encUnary)))) hinner

open ComputableInPolyTime in
/-- Folding `min` over a unary-encoded list of naturals is polynomial-time (zero growth). -/
private theorem computableInPolyTime_foldl_min :
    ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.foldl min p.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  let encP := encPair (encList encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × ℕ ↦ min q.1.2 q.2)
      (encPair (encPair encP encUnary) encUnary) encUnary :=
    unary_min.comp (((snd encP encUnary).comp (fst (encPair encP encUnary) encUnary)).prod
      (snd (encPair encP encUnary) encUnary))
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (snd (encList encUnary) encUnary)
    ⟨fst (encList encUnary) encUnary, hstep, inferInstance, inferInstance⟩
    (growth := fun _ ↦ 0) ⟨PolyBounded.const 0, fun _ state val _ ↦ ?_⟩
  simp only [encUnary_apply, List.length_replicate, add_zero]
  exact Nat.min_le_left state val

open ComputableInPolyTime in
/-- `dwEntry` is polynomial-time on `((x, T), mask)` with `T : List ℕ` (`encList encUnary`) and
`mask` in unary. -/
private theorem computableInPolyTime_dwEntry :
    ComputableInPolyTime (fun q : (MSAInstance × List ℕ) × ℕ ↦ dwEntry q.1.1 q.1.2 q.2)
      (encPair (encPair encMSAInstance (encList encUnary)) encUnary) encUnary := by
  unfold dwEntry
  let encQ := encPair (encPair encMSAInstance (encList encUnary)) encUnary
  have hx : ComputableInPolyTime (fun q : (MSAInstance × List ℕ) × ℕ ↦ q.1.1)
      encQ encMSAInstance :=
    (fst encMSAInstance (encList encUnary)).comp
      (fst (encPair encMSAInstance (encList encUnary)) encUnary)
  have hT : ComputableInPolyTime (fun q : (MSAInstance × List ℕ) × ℕ ↦ q.1.2)
      encQ (encList encUnary) :=
    (snd encMSAInstance (encList encUnary)).comp
      (fst (encPair encMSAInstance (encList encUnary)) encUnary)
  have hm : ComputableInPolyTime (fun q : (MSAInstance × List ℕ) × ℕ ↦ q.2)
      encQ encUnary :=
    snd (encPair encMSAInstance (encList encUnary)) encUnary
  have hcap : ComputableInPolyTime
      (fun q : (MSAInstance × List ℕ) × ℕ ↦ q.1.1.terminals.length * q.1.1.dim) encQ encUnary :=
    unary_mul' ((length_list encBits).comp (computableInPolyTime_msaTerminals.comp hx))
      (computableInPolyTime_msaDim.comp hx)
  have hcond : ComputableInPolyTime
      (fun q : (MSAInstance × List ℕ) × ℕ ↦ q.2 == 0 || maskIsSingleton q.1.1 q.2)
      encQ encBool :=
    bool_or.comp ((beq hm (const 0)).prod (computableInPolyTime_maskIsSingleton.comp (hx.prod hm)))
  have hsubmasks : ComputableInPolyTime
      (fun q : (MSAInstance × List ℕ) × ℕ ↦
        (List.range q.2).filter fun s ↦ decide (0 < s) && isSubmask q.1.1.terminals.length s q.2)
      encQ (encList encUnary) := by
    refine filterWithInput (range.comp hm) ?_
    have hpos : ComputableInPolyTime
        (fun p : ((MSAInstance × List ℕ) × ℕ) × ℕ ↦ decide (0 < p.2))
        (encPair encQ encUnary) encBool := by polytime
    have hsm : ComputableInPolyTime
        (fun p : ((MSAInstance × List ℕ) × ℕ) × ℕ ↦ isSubmask p.1.1.1.terminals.length p.2 p.1.2)
        (encPair encQ encUnary) encBool :=
      computableInPolyTime_isSubmask.comp
        ((((length_list encBits).comp
          (computableInPolyTime_msaTerminals.comp (hx.comp (fst encQ encUnary)))).prod
          (snd encQ encUnary)).prod (hm.comp (fst encQ encUnary)))
    exact bool_and' hpos hsm
  have hcand : ComputableInPolyTime
      (fun p : ((MSAInstance × List ℕ) × ℕ) × ℕ ↦
        min (p.1.1.1.terminals.length * p.1.1.1.dim)
          (bitListDist (maskLCA p.1.1.1 p.1.2) (maskLCA p.1.1.1 p.2) +
            p.1.1.2.getD p.2 0 +
            bitListDist (maskLCA p.1.1.1 p.1.2) (maskLCA p.1.1.1 (p.1.2 - p.2)) +
            p.1.1.2.getD (p.1.2 - p.2) 0))
      (encPair encQ encUnary) encUnary := by
    have hpx := hx.comp (fst encQ encUnary)
    have hpT := hT.comp (fst encQ encUnary)
    have hpm := hm.comp (fst encQ encUnary)
    have hps := snd encQ encUnary
    have hdiff : ComputableInPolyTime
        (fun p : ((MSAInstance × List ℕ) × ℕ) × ℕ ↦ p.1.2 - p.2)
        (encPair encQ encUnary) encUnary := unary_sub' hpm hps
    have hlcaM := computableInPolyTime_maskLCA.comp (hpx.prod hpm)
    have hlcaS := computableInPolyTime_maskLCA.comp (hpx.prod hps)
    have hlcaC := computableInPolyTime_maskLCA.comp (hpx.prod hdiff)
    have hd1 := computableInPolyTime_bitListDist.comp (hlcaM.prod hlcaS)
    have hd2 := computableInPolyTime_bitListDist.comp (hlcaM.prod hlcaC)
    have hTs := listGetDWithInput hpT hps 0
    have hTc := listGetDWithInput hpT hdiff 0
    have hsum : ComputableInPolyTime
        (fun p : ((MSAInstance × List ℕ) × ℕ) × ℕ ↦
          bitListDist (maskLCA p.1.1.1 p.1.2) (maskLCA p.1.1.1 p.2) +
            p.1.1.2.getD p.2 0 +
            bitListDist (maskLCA p.1.1.1 p.1.2) (maskLCA p.1.1.1 (p.1.2 - p.2)) +
            p.1.1.2.getD (p.1.2 - p.2) 0)
        (encPair encQ encUnary) encUnary :=
      unary_add' (unary_add' (unary_add' hd1 hTs) hd2) hTc
    exact unary_min' (hcap.comp (fst encQ encUnary)) hsum
  have hcands : ComputableInPolyTime
      (fun q : (MSAInstance × List ℕ) × ℕ ↦
        ((List.range q.2).filter fun s ↦
            decide (0 < s) && isSubmask q.1.1.terminals.length s q.2).map fun s ↦
          min (q.1.1.terminals.length * q.1.1.dim)
            (bitListDist (maskLCA q.1.1 q.2) (maskLCA q.1.1 s) + q.1.2.getD s 0 +
              bitListDist (maskLCA q.1.1 q.2) (maskLCA q.1.1 (q.2 - s)) +
              q.1.2.getD (q.2 - s) 0))
      encQ (encList encUnary) :=
    mapWithInput hsubmasks hcand
  exact ite' hcond (const 0) (computableInPolyTime_foldl_min.comp (hcands.prod hcap))

open ComputableInPolyTime in
/-- `dwTable` is polynomial-time on `(x, N)` with `N` in unary. -/
theorem computableInPolyTime_dwTable :
    ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ dwTable p.1 p.2)
      (encPair encMSAInstance encUnary) (encList encUnary) := by
  unfold dwTable
  let encP := encPair encMSAInstance encUnary
  let encTab := encList encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((MSAInstance × ℕ) × List ℕ) × ℕ ↦ q.1.2 ++ [dwEntry q.1.1.1 q.1.2 q.2])
      (encPair (encPair encP encTab) encUnary) encTab :=
    listAppend' ((snd encP encTab).comp (fst (encPair encP encTab) encUnary))
      (cons' (computableInPolyTime_dwEntry.comp
        ((((fst encMSAInstance encUnary).comp ((fst encP encTab).comp
          (fst (encPair encP encTab) encUnary))).prod
          ((snd encP encTab).comp (fst (encPair encP encTab) encUnary))).prod
          (snd (encPair encP encTab) encUnary))) (const []))
  have hcap_poly : ComputableInPolyTime
      (fun p : MSAInstance × ℕ ↦ p.1.terminals.length * p.1.dim) encP encUnary :=
    unary_mul' ((length_list encBits).comp
      (computableInPolyTime_msaTerminals.comp (fst encMSAInstance encUnary)))
      (computableInPolyTime_msaDim.comp (fst encMSAInstance encUnary))
  have hcap_bound : PolyBounded (fun p : MSAInstance × ℕ ↦ (encP p).length)
      (fun p : MSAInstance × ℕ ↦ 2 * (p.1.terminals.length * p.1.dim) + 1) := by
    have h1 := hcap_poly.polyBounded_length
    have heq : (fun p : MSAInstance × ℕ ↦ (encUnary (p.1.terminals.length * p.1.dim)).length) =
        fun p : MSAInstance × ℕ ↦ p.1.terminals.length * p.1.dim := by
      funext p; simp [encUnary_apply]
    rw [heq] at h1
    exact ((PolyBounded.const 2).mul h1).add (.const 1)
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (const []) ⟨range.comp (snd encMSAInstance encUnary), hstep, inferInstance, inferInstance⟩
    (growth := fun p ↦ 2 * (p.1.terminals.length * p.1.dim) + 1) ⟨hcap_bound, fun p T mask _ ↦ ?_⟩
  simp only [encList_append, List.length_append, encList_cons, encList_nil,
    List.append_nil, length_frame, encUnary_apply, List.length_replicate]
  have hle := dwEntry_le_cap p.1 T mask
  omega

open ComputableInPolyTime in
/-- `dwDecidePad` is polynomial-time on `(x, N)` with `N` in unary. -/
theorem computableInPolyTime_dwDecidePad :
    ComputableInPolyTime dwDecidePad (encPair encMSAInstance encUnary) encBool := by
  unfold dwDecidePad
  let encP := encPair encMSAInstance encUnary
  have hx : ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ p.1) encP encMSAInstance :=
    fst encMSAInstance encUnary
  have hN : ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ p.2) encP encUnary :=
    snd encMSAInstance encUnary
  have hfull : ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ p.2 - 1) encP encUnary :=
    unary_sub' hN (const 1)
  have hwf : ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ !msaWellFormedBool p.1) encP encBool :=
    bool_not.comp (computableInPolyTime_msaWellFormedBool.comp hx)
  have hmt : ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ p.1.terminals.isEmpty) encP encBool :=
    (listIsEmpty (encA := encBits)).comp (computableInPolyTime_msaTerminals.comp hx)
  have hlca : ComputableInPolyTime
      (fun p : MSAInstance × ℕ ↦ bitListLevel (maskLCA p.1 (p.2 - 1))) encP encUnary :=
    computableInPolyTime_bitListLevel.comp (computableInPolyTime_maskLCA.comp (hx.prod hfull))
  have htab : ComputableInPolyTime
      (fun p : MSAInstance × ℕ ↦ (dwTable p.1 p.2).getD (p.2 - 1) 0) encP encUnary :=
    listGetDWithInput computableInPolyTime_dwTable hfull 0
  have hcost : ComputableInPolyTime
      (fun p : MSAInstance × ℕ ↦
        bitListLevel (maskLCA p.1 (p.2 - 1)) + (dwTable p.1 p.2).getD (p.2 - 1) 0)
      encP encNat :=
    unary_to_binary.comp (unary_add' hlca htab)
  have hbud : ComputableInPolyTime (fun p : MSAInstance × ℕ ↦ p.1.budget) encP encNat :=
    computableInPolyTime_msaBudget.comp hx
  exact ite' hwf (const false) (ite' hmt (const true) (binary_le' hcost hbud))

/-- **Exponential-time bound in `|R|` (`thm:r:fpt`, `main.tex:225-230, Table 1`)**: `MSADecision` is
decidable in time `2^{O(|R|)} · poly(n)` on multi-tape Turing machines. -/
theorem msa_decidableInExpTime_terminals :
    ∃ δ : ℝ, DecidableInExpTime MSADecision encMSAInstance (fun x ↦ x.terminals.length) δ :=
  DecidableInExpTime.of_computableInPolyTime_pad computableInPolyTime_dwDecidePad
    ((ComputableInPolyTime.length_list encBits).comp computableInPolyTime_msaTerminals)
    (fun _ ↦ le_refl _)
    (fun x ↦ (dwDecidePad_eq_true_iff x).symm)

/-- **Theorem (`thm:r:fpt`, `main.tex:225-230`)**: The Minimum Steiner Arborescence problem on a
hypercube is fixed-parameter tractable (`FPT`) parameterized by the number of terminals `|R|`. -/
theorem thm_r_fpt :
    MSADecision ∈ FPT encMSAInstance (fun x ↦ x.terminals.length) :=
  msa_decidableInExpTime_terminals.elim fun _ ↦ DecidableInExpTime.mem_FPT

end Papers.arxiv_2110_02830
