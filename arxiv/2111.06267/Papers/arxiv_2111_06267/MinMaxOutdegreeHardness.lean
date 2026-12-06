module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.MinMaxOutdegree
public import Papers.arxiv_2111_06267.MinMaxOutdegreeEqs
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Correctness, Sum Balance, and W[1]-Hardness of `MinMaxOutdegree` by Treewidth

This module establishes the combinatorial correctness of the `Clique → MinMaxOutdegree` reduction
(`cliqueToMMO`) defined in `MinMaxOutdegree.lean`, together with its polynomial-time computability
and parameter bound, proving `MinMaxOutdegree_wHard`.

## Main results

* `mmoSB_twice_eq`: exact mirrored-degree sum identity
  `2 * mmoSB H₀ = (mmoOrdEdges H₀).length * (2 * H₀.distinctVertices.length + 1)`.
* `mmo_cap_sum_eq_edge_sum`: exact global balance identity between base capacities and base edges.
* `cliqueToMMOMain_mem_iff`: equivalence between `m`-cliques in `H₀` and `MinMaxOutdegree`
  membership of `cliqueToMMOMain H₀ m`.
* `MinMaxOutdegree_wHard`: `WHard 1 encMinMaxOutdegreeInstance (·.toSimpleGraph.treewidth)
  MinMaxOutdegree`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Turing.MultiTapeTM Cslib.Complexity

/-! ### Part 1: Mirrored graph symmetry, ordered edges, and `mmoSB` identity -/

section MirrorAndParams

theorem mirrorAdjBool_comm (H₀ : Cslib.Complexity.Graph) (u v : ℕ) :
    mirrorAdjBool H₀ H₀.distinctVertices.length u v =
      mirrorAdjBool H₀ H₀.distinctVertices.length v u := by
  set N₀ := H₀.distinctVertices.length
  have hadj_comm : ∀ a b : ℕ, H₀.adjBool a b = H₀.adjBool b a := fun a b => by
    apply Bool.eq_iff_iff.mpr
    simp only [Graph.adjBool_eq_true_iff]
    exact H₀.toSimpleGraph.adj_comm a b
  simp only [mirrorAdjBool_def]
  split_ifs with h1 h2 h1' h2' h1'' h2'' h1''' h2'''
  all_goals try exact False.elim (by simp only [decide_eq_true_eq] at *; omega)
  all_goals first
    | rfl
    | exact congrArg₂ (· && ·) (Bool.eq_iff_iff.mpr (by simp [ne_comm])) (hadj_comm _ _)

theorem mirrorAdjBool_diag (H₀ : Cslib.Complexity.Graph) (u : ℕ) :
    mirrorAdjBool H₀ H₀.distinctVertices.length u u = false := by
  rw [mirrorAdjBool_def]
  split_ifs <;> simp

theorem mirrorAdjBool_props (H₀ : Cslib.Complexity.Graph) {u v : ℕ}
    (h : mirrorAdjBool H₀ H₀.distinctVertices.length u v = true) :
    u < 2 * H₀.distinctVertices.length ∧ v < 2 * H₀.distinctVertices.length ∧ u ≠ v ∧
      ((u < H₀.distinctVertices.length ∧ v < H₀.distinctVertices.length) ∨
       (H₀.distinctVertices.length ≤ u ∧ H₀.distinctVertices.length ≤ v)) := by
  set N₀ := H₀.distinctVertices.length
  rw [mirrorAdjBool_def] at h
  split_ifs at h with h1 h2
  · simp only [decide_eq_true_eq] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by omega, by omega, h.1, Or.inl h1⟩
  · simp only [decide_eq_true_eq] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h2.2.1, h2.2.2.2, h.1, Or.inr ⟨h2.1, h2.2.2.1⟩⟩

theorem mirrorAdjBool_flip (H₀ : Cslib.Complexity.Graph) {u v : ℕ}
    (hu : u < 2 * H₀.distinctVertices.length) (hv : v < 2 * H₀.distinctVertices.length) :
    mirrorAdjBool H₀ H₀.distinctVertices.length
      (2 * H₀.distinctVertices.length - 1 - u) (2 * H₀.distinctVertices.length - 1 - v) =
      mirrorAdjBool H₀ H₀.distinctVertices.length u v := by
  set N₀ := H₀.distinctVertices.length
  simp only [mirrorAdjBool_def]
  by_cases h1 : u < N₀ ∧ v < N₀
  · have h2f : N₀ ≤ 2 * N₀ - 1 - u ∧ 2 * N₀ - 1 - u < 2 * N₀ ∧
        N₀ ≤ 2 * N₀ - 1 - v ∧ 2 * N₀ - 1 - v < 2 * N₀ := by omega
    have h1f : ¬ (2 * N₀ - 1 - u < N₀ ∧ 2 * N₀ - 1 - v < N₀) := by omega
    simp only [h1, h1f, h2f, ↓reduceIte, decide_eq_true_eq]
    have hu_eq : 2 * N₀ - 1 - (2 * N₀ - 1 - u) = u := by omega
    have hv_eq : 2 * N₀ - 1 - (2 * N₀ - 1 - v) = v := by omega
    rw [hu_eq, hv_eq]
    have hne : (2 * N₀ - 1 - u ≠ 2 * N₀ - 1 - v) ↔ (u ≠ v) := by omega
    simp [hne]
  · by_cases h2 : N₀ ≤ u ∧ u < 2 * N₀ ∧ N₀ ≤ v ∧ v < 2 * N₀
    · have h1f : 2 * N₀ - 1 - u < N₀ ∧ 2 * N₀ - 1 - v < N₀ := by omega
      simp only [h1, h2, h1f, ↓reduceIte, decide_eq_true_eq]
      have hne : (2 * N₀ - 1 - u ≠ 2 * N₀ - 1 - v) ↔ (u ≠ v) := by omega
      simp [hne]
    · have h1f : ¬ (2 * N₀ - 1 - u < N₀ ∧ 2 * N₀ - 1 - v < N₀) := fun h =>
        h2 ⟨by omega, hu, by omega, hv⟩
      have h2f : ¬ (N₀ ≤ 2 * N₀ - 1 - u ∧ 2 * N₀ - 1 - u < 2 * N₀ ∧
          N₀ ≤ 2 * N₀ - 1 - v ∧ 2 * N₀ - 1 - v < 2 * N₀) := fun h =>
        h1 ⟨by omega, by omega⟩
      simp [h1, h2, h1f, h2f]

theorem mem_mmoOrdEdges_iff {H₀ : Cslib.Complexity.Graph} {u v : ℕ} :
    (u, v) ∈ mmoOrdEdges H₀ ↔ mirrorAdjBool H₀ H₀.distinctVertices.length u v = true := by
  rw [mmoOrdEdges_def]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hadj⟩, rfl, rfl⟩
    exact hadj
  · intro hadj
    have hp := mirrorAdjBool_props H₀ hadj
    exact ⟨u, hp.1, v, ⟨hp.2.1, hadj⟩, rfl, rfl⟩

theorem mmoOrdEdges_symm {H₀ : Cslib.Complexity.Graph} {u v : ℕ} :
    (u, v) ∈ mmoOrdEdges H₀ ↔ (v, u) ∈ mmoOrdEdges H₀ := by
  rw [mem_mmoOrdEdges_iff, mem_mmoOrdEdges_iff, mirrorAdjBool_comm]

theorem mmoOrdEdges_nodup (H₀ : Cslib.Complexity.Graph) : (mmoOrdEdges H₀).Nodup := by
  rw [mmoOrdEdges_def]
  refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
  · intro u _
    exact (List.nodup_range.filter _).map fun v₁ v₂ h => by
      simp only [Prod.mk.injEq] at h; exact h.2
  · intro u₁ _ u₂ _ hne p hp₁ hp₂
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hp₁ hp₂
    obtain ⟨v₁, _, rfl⟩ := hp₁
    obtain ⟨v₂, _, heq⟩ := hp₂
    simp only [Prod.mk.injEq] at heq
    exact hne heq.1.symm

theorem foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    omega

theorem list_map_sum_eq_finset_sum {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (f : α → ℕ) : (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simp [hl.notMem]), ih hl.of_cons]

theorem mmoSB_twice_eq (H₀ : Cslib.Complexity.Graph) :
    2 * mmoSB H₀ = (mmoOrdEdges H₀).length * (2 * H₀.distinctVertices.length + 1) := by
  set N₀ := H₀.distinctVertices.length
  set n := 2 * N₀
  set S : Finset (ℕ × ℕ) := (mmoOrdEdges H₀).toFinset
  have hS_card : S.card = (mmoOrdEdges H₀).length :=
    List.toFinset_card_of_nodup (mmoOrdEdges_nodup H₀)
  have hSB : mmoSB H₀ = ∑ uv ∈ S, (n - uv.1) := by
    rw [mmoSB_def]
    rw [foldl_add_eq_sum, Nat.zero_add, list_map_sum_eq_finset_sum (mmoOrdEdges_nodup H₀)]
  let flip : ℕ × ℕ → ℕ × ℕ := fun uv => (n - 1 - uv.1, n - 1 - uv.2)
  have hSB_flip : mmoSB H₀ = ∑ uv ∈ S, (n - (n - 1 - uv.1)) := by
    rw [hSB]
    refine (Finset.sum_bij (fun uv _ => flip uv) ?_ ?_ ?_ ?_).symm
    · intro uv huv
      rw [List.mem_toFinset, mem_mmoOrdEdges_iff] at huv ⊢
      have hp := mirrorAdjBool_props H₀ huv
      exact (mirrorAdjBool_flip H₀ hp.1 hp.2.1).symm ▸ huv
    · intro a ha b hb heq
      rw [List.mem_toFinset, mem_mmoOrdEdges_iff] at ha hb
      have hpa := mirrorAdjBool_props H₀ ha
      have hpb := mirrorAdjBool_props H₀ hb
      simp only [flip, Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    · intro uv huv
      rw [List.mem_toFinset, mem_mmoOrdEdges_iff] at huv
      have hp := mirrorAdjBool_props H₀ huv
      refine ⟨flip uv, ?_, ?_⟩
      · rw [List.mem_toFinset, mem_mmoOrdEdges_iff]
        exact (mirrorAdjBool_flip H₀ hp.1 hp.2.1).symm ▸ huv
      · simp only [flip]
        exact Prod.ext (by omega) (by omega)
    · intro uv _; rfl
  have hadd : 2 * mmoSB H₀ = ∑ uv ∈ S, (n + 1) := by
    rw [two_mul]
    conv_lhs => lhs; rw [hSB]
    conv_lhs => rhs; rw [hSB_flip]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun uv huv => ?_
    rw [List.mem_toFinset, mem_mmoOrdEdges_iff] at huv
    have hp := mirrorAdjBool_props H₀ huv
    omega
  rw [hadd, Finset.sum_const, smul_eq_mul, hS_card]

theorem mmoParams_bounds (H₀ : Cslib.Complexity.Graph) {m : ℕ} (hm : 2 ≤ m)
    (hE : 0 < (mmoOrdEdges H₀).length) :
    let N₀ := H₀.distinctVertices.length
    let n := 2 * N₀
    let E₂ := (mmoOrdEdges H₀).length
    let ps := mmoParams H₀ m
    2 ≤ E₂ ∧ 2 ≤ N₀ ∧ 4 ≤ n ∧
      n + 1 ≤ mmoSB H₀ ∧
      1 ≤ ps.1 ∧ ps.1 < ps.2.2.2 ∧
      1 ≤ ps.2.1 ∧ ps.2.1 < ps.2.2.2 ∧
      1 ≤ ps.2.2.1 ∧ ps.2.2.1 < ps.2.2.2 ∧
      n < ps.2.1 ∧
      2 * ps.2.2.1 = n * (n + 1) + E₂ * (n + 1) - 2 * (n + 1) := by
  intro N₀ n E₂ ps
  have hn_def : 2 * H₀.distinctVertices.length = n := rfl
  obtain ⟨uv, huv⟩ := List.exists_mem_of_ne_nil (mmoOrdEdges H₀) (by
    intro hnil; rw [hnil, List.length_nil] at hE; omega)
  have hadj := mem_mmoOrdEdges_iff.mp huv
  have hp := mirrorAdjBool_props H₀ hadj
  have huv' : (uv.2, uv.1) ∈ mmoOrdEdges H₀ := mmoOrdEdges_symm.mp huv
  have hne : uv ≠ (uv.2, uv.1) := fun h => hp.2.2.1 (congrArg Prod.fst h)
  have hE2 : 2 ≤ E₂ := by
    have hnd := mmoOrdEdges_nodup H₀
    have hcard : ({uv, (uv.2, uv.1)} : Finset (ℕ × ℕ)).card ≤ (mmoOrdEdges H₀).toFinset.card :=
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨List.mem_toFinset.mpr huv,
        Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr huv')⟩)
    rw [Finset.card_pair hne, List.toFinset_card_of_nodup hnd] at hcard
    exact hcard
  have hN0 : 2 ≤ N₀ := by
    rcases hp.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hn : 4 ≤ n := by omega
  have hSB2 := mmoSB_twice_eq H₀
  rw [hn_def] at hSB2
  have hSB_ge : n + 1 ≤ mmoSB H₀ := by
    have h2 : 2 * (n + 1) ≤ E₂ * (n + 1) := Nat.mul_le_mul_right _ hE2
    change 2 * mmoSB H₀ = E₂ * (n + 1) at hSB2
    omega
  have hWg1 : 1 ≤ ps.1 := by
    simp only [ps, mmoParams_def, hn_def]
    exact Nat.mul_pos (by omega) (by omega)
  have hWh1 : 1 ≤ ps.2.1 := by
    simp only [ps, mmoParams_def, hn_def]
    omega
  have hn_lt_Wh : n < ps.2.1 := by
    simp only [ps, mmoParams_def, hn_def]
    omega
  have hnn : 2 ≤ n * (n + 1) / 2 := by
    have : 4 ≤ n * (n + 1) := by nlinarith
    omega
  have hKB_eq : ps.2.2.1 = n * (n + 1) / 2 + mmoSB H₀ - (n + 1) := by
    simp only [ps, mmoParams_def, hn_def]; omega
  have hKB1 : 1 ≤ ps.2.2.1 := by omega
  have hlt1 : ps.1 < ps.2.2.2 := by simp only [ps, mmoParams_def, hn_def]; omega
  have hlt2 : ps.2.1 < ps.2.2.2 := by simp only [ps, mmoParams_def, hn_def]; omega
  have hlt3 : ps.2.2.1 < ps.2.2.2 := by simp only [ps, mmoParams_def, hn_def]; omega
  have hEven : Even (n * (n + 1)) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (n + 1), ?_⟩; rw [hk]; ring
    · refine ⟨n * (k + 1), ?_⟩; rw [hk]; ring
  have h2div : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    obtain ⟨k, hk⟩ := hEven
    rw [hk]; omega
  have h2KB : 2 * ps.2.2.1 = n * (n + 1) + E₂ * (n + 1) - 2 * (n + 1) := by
    change 2 * mmoSB H₀ = E₂ * (n + 1) at hSB2
    omega
  exact ⟨hE2, hN0, hn, hSB_ge, hWg1, hlt1, hWh1, hlt2, hKB1, hlt3, hn_lt_Wh, h2KB⟩

end MirrorAndParams

/-! ### Part 2: Edge ordering, positive weights `≤ r`, and edge uniqueness -/

section EdgePropsAndWeights

theorem mmoWeightedEdges_props (H₀ : Cslib.Complexity.Graph) {m : ℕ} (hm : 2 ≤ m)
    (hE : 0 < (mmoOrdEdges H₀).length) :
    let ps := mmoParams H₀ m
    (∀ p ∈ mmoWeightedEdges H₀ m, p.1.1 < p.1.2 ∧ 1 ≤ p.2 ∧ p.2 ≤ ps.2.2.2) ∧
    ((mmoWeightedEdges H₀ m).map (·.1)).Nodup := by
  let N₀ := H₀.distinctVertices.length
  let n := 2 * N₀
  let ordEdges := mmoOrdEdges H₀
  let E₂ := ordEdges.length
  let N_base := mmoNBase m n E₂
  let ps := mmoParams H₀ m
  let Wg := ps.1
  let Wh := ps.2.1
  let r := ps.2.2.2
  have hb := mmoParams_bounds H₀ hm hE
  have hn_lt_r : n < r := hb.2.2.2.2.2.2.2.2.2.2.1.trans hb.2.2.2.2.2.2.2.1
  have hcore1 : m + m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 3 * (m * m) := by rw [mmoCoreEnd_def]; ring
    linarith [Nat.zero_le (m * m)]
  have hcore2 : m + 2 * m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 2 * m * m + m * m := by rw [mmoCoreEnd_def]; ring
    linarith [Nat.zero_le (m * m)]
  have hcore_m : m ≤ mmoCoreEnd m := by rw [mmoCoreEnd_def]; omega
  have hprops : ∀ p ∈ mmoWeightedEdges H₀ m, p.1.1 < p.1.2 ∧ 1 ≤ p.2 ∧ p.2 ≤ r := by
    intro p hp
    rw [mmoWeightedEdges_def] at hp
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((⟨i, hi, v, hv, rfl⟩ | ⟨i, hi, j, ⟨hj, _⟩, v, hv, hp⟩) |
        ⟨i, hi, j, ⟨hj, _⟩, idx, hidx, rfl⟩) |
        ⟨i, hi, j, ⟨hj, _⟩, idx, hidx, hp⟩) |
        ⟨zc, hzc, hp⟩
    · have h1 : mmoVS i < m := mmoVS_lt hi
      have h2 : mmoCoreEnd m ≤ mmoVG m (2 * H₀.distinctVertices.length) i v :=
        (mmoVG_range hi hv).1
      dsimp only
      exact ⟨by omega, hb.2.2.2.2.1, hb.2.2.2.2.2.1.le⟩
    · rcases hp with rfl | rfl
      · have h1 : mmoVB m i j < mmoCoreEnd m := (mmoVB_range hi hj).2.trans_le hcore1
        have h2 : mmoCoreEnd m ≤ mmoVG m (2 * H₀.distinctVertices.length) i v :=
          (mmoVG_range hi hv).1
        dsimp only; exact ⟨by omega, by omega, by omega⟩
      · have h1 : mmoVBbar m i j < mmoCoreEnd m := (mmoVBbar_range hi hj).2.trans_le hcore2
        have h2 : mmoCoreEnd m ≤ mmoVG m (2 * H₀.distinctVertices.length) i v :=
          (mmoVG_range hi hv).1
        dsimp only; exact ⟨by omega, by omega, by omega⟩
    · have h1 : mmoVT m i j < mmoCoreEnd m := (mmoVT_range hi hj).2
      have h2 : mmoCoreEnd m + m * n ≤
          mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length i j idx :=
        (mmoVH_range (n := n) hi hj hidx).1
      dsimp only
      exact ⟨by omega, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1.le⟩
    · have hget : (mmoOrdEdges H₀).getD idx (0, 0) = (mmoOrdEdges H₀)[idx]'hidx := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      have huv_p := mirrorAdjBool_props H₀ (mem_mmoOrdEdges_iff.mp (List.getElem_mem hidx))
      simp only [List.get_eq_getElem] at huv_p
      have h2 : mmoCoreEnd m + m * n ≤
          mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length i j idx :=
        (mmoVH_range (n := n) hi hj hidx).1
      rcases hp with rfl | rfl | rfl | rfl
      · have h1 : mmoVB m i j < mmoCoreEnd m := (mmoVB_range hi hj).2.trans_le hcore1
        dsimp only; rw [hget]; exact ⟨by omega, by omega, by omega⟩
      · have h1 : mmoVBbar m i j < mmoCoreEnd m := (mmoVBbar_range hi hj).2.trans_le hcore2
        dsimp only; rw [hget]; exact ⟨by omega, by omega, by omega⟩
      · have h1 : mmoVB m j i < mmoCoreEnd m := (mmoVB_range hj hi).2.trans_le hcore1
        dsimp only; rw [hget]; exact ⟨by omega, by omega, by omega⟩
      · have h1 : mmoVBbar m j i < mmoCoreEnd m := (mmoVBbar_range hj hi).2.trans_le hcore2
        dsimp only; rw [hget]; exact ⟨by omega, by omega, by omega⟩
    · have hzc_lt : zc.1 < N_base := (mem_mmoBaseWithCap_lt H₀ m hzc).1
      let KB := ps.2.2.1
      have hcz_mem : zc.2 = Wg ∨ zc.2 = Wh ∨ zc.2 = KB := by
        rw [mmoBaseWithCap_def] at hzc
        dsimp only at hzc
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
          List.mem_range, decide_eq_true_eq] at hzc
        rcases hzc with (((h | h) | h) | h) | (h | h)
        · obtain ⟨_, _, h⟩ := h; left; exact (congrArg Prod.snd h).symm
        · obtain ⟨_, _, _, _, h⟩ := h; right; right; exact (congrArg Prod.snd h).symm
        · obtain ⟨_, _, _, _, h⟩ := h; right; right; exact (congrArg Prod.snd h).symm
        · obtain ⟨_, _, _, _, h⟩ := h; right; left; exact (congrArg Prod.snd h).symm
        · obtain ⟨_, _, _, _, h⟩ := h; left; exact (congrArg Prod.snd h).symm
        · obtain ⟨_, _, _, _, _, _, h⟩ := h; right; left; exact (congrArg Prod.snd h).symm
      have hcz_lt_r : zc.2 < r := by
        rcases hcz_mem with h | h | h <;> rw [h]
        · exact hb.2.2.2.2.2.1
        · exact hb.2.2.2.2.2.2.2.1
        · exact hb.2.2.2.2.2.2.2.2.2.1
      have hcz_pos : 1 ≤ r - zc.2 := by omega
      have hcz_le : r - zc.2 ≤ r := Nat.sub_le _ _
      have hr1 : 1 ≤ r := by omega
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · refine ⟨?_, hcz_pos, hcz_le⟩
        rw [mmoVY_def]; dsimp only; exact lt_of_lt_of_le hzc_lt (Nat.le_add_right _ _)
      · refine ⟨?_, hr1, le_rfl⟩; rw [mmoVY_def, mmoVU1_def]; dsimp only; omega
      · refine ⟨?_, hr1, le_rfl⟩; rw [mmoVU1_def, mmoVU2_def]; dsimp only; omega
      · refine ⟨?_, hr1, le_rfl⟩; rw [mmoVU1_def, mmoVU3_def]; dsimp only; omega
      · refine ⟨?_, hr1, le_rfl⟩; rw [mmoVU2_def, mmoVU3_def]; dsimp only; omega
  refine ⟨hprops, ?_⟩
  rw [mmoWeightedEdges_def]
  dsimp only
  simp only [List.map_append]
  have nd1 : ((((List.range m).flatMap fun i =>
      (List.range n).map fun v => ((mmoVS i, mmoVG m n i v), Wg))).map (·.1)).Nodup := by
    rw [List.map_flatMap]
    simp_rw [List.map_map, Function.comp_def]
    refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
    · intro i _
      exact List.nodup_range.map fun v₁ v₂ h => by
        simp only [Prod.mk.injEq, mmoVG_def] at h; omega
    · intro i₁ _ i₂ _ hne p hp₁ hp₂
      simp only [List.mem_map, List.mem_range] at hp₁ hp₂
      obtain ⟨v₁, _, rfl⟩ := hp₁
      obtain ⟨v₂, _, heq⟩ := hp₂
      simp only [Prod.mk.injEq, mmoVS_def] at heq
      exact hne heq.1.symm
  have nd2 : ((((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i ≠ j)).flatMap fun j =>
        (List.range n).flatMap fun v =>
          [((mmoVB m i j, mmoVG m n i v), v + 1),
           ((mmoVBbar m i j, mmoVG m n i v), n - v)])).map (·.1)).Nodup := by
    rw [List.map_flatMap]
    simp_rw [List.map_flatMap, List.map_cons, List.map_nil]
    refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
    · intro i hi
      rw [List.mem_range] at hi
      refine nodup_flatMap_of_inj (List.nodup_range.filter _) ?_ ?_
      · intro j _
        refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
        · intro v _
          rw [List.nodup_cons, List.mem_singleton]
          refine ⟨fun h => ?_, List.nodup_singleton _⟩
          have h1 := congrArg Prod.fst h; dsimp only at h1
          have hmm : 1 ≤ m * m := by nlinarith
          have : mmoVB m i j < mmoVBbar m i j := by rw [mmoVB_def, mmoVBbar_def]; omega
          omega
        · intro v₁ _ v₂ _ hne p hp₁ hp₂
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
          rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h <;>
          · simp only [Prod.mk.injEq, mmoVG_def] at h; omega
      · intro j₁ hj₁ j₂ hj₂ hne p hp₁ hp₂
        simp only [List.mem_filter, List.mem_range] at hj₁ hj₂
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false] at hp₁ hp₂
        obtain ⟨v₁, _, hp₁⟩ := hp₁
        obtain ⟨v₂, _, hp₂⟩ := hp₂
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h
        · simp only [Prod.mk.injEq, mmoVB_def] at h; omega
        · simp only [Prod.mk.injEq] at h
          have h1 := (mmoVB_range hi hj₁.1).2
          have h4 := (mmoVBbar_range hi hj₂.1).1
          omega
        · simp only [Prod.mk.injEq] at h
          have h2 := (mmoVBbar_range hi hj₁.1).1
          have h3 := (mmoVB_range hi hj₂.1).2
          omega
        · simp only [Prod.mk.injEq, mmoVBbar_def] at h; omega
    · intro i₁ _ i₂ _ hne p hp₁ hp₂
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
        List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
      obtain ⟨j₁, ⟨hj₁, _⟩, v₁, hv₁, hp₁⟩ := hp₁
      obtain ⟨j₂, ⟨hj₂, _⟩, v₂, hv₂, hp₂⟩ := hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h <;>
      · simp only [Prod.mk.injEq, mmoVG_def] at h
        have heq' : i₂ * n + v₂ = i₁ * n + v₁ := by omega
        obtain ⟨hi_eq, _⟩ := pairCode_inj hv₂ hv₁ heq'
        exact hne hi_eq.symm
  have nd3 : ((((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
        (List.range E₂).map fun idx => ((mmoVT m i j, mmoVH m n E₂ i j idx), Wh))).map
      (·.1)).Nodup := by
    rw [List.map_flatMap]
    simp_rw [List.map_flatMap, List.map_map, Function.comp_def]
    refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
    · intro i _
      refine nodup_flatMap_of_inj (List.nodup_range.filter _) ?_ ?_
      · intro j _
        exact List.nodup_range.map fun idx₁ idx₂ h => by
          simp only [Prod.mk.injEq, mmoVH_def] at h; omega
      · intro j₁ hj₁ j₂ hj₂ hne p hp₁ hp₂
        simp only [List.mem_filter, List.mem_range] at hj₁ hj₂
        simp only [List.mem_map, List.mem_range] at hp₁ hp₂
        obtain ⟨idx₁, _, rfl⟩ := hp₁
        obtain ⟨idx₂, _, heq⟩ := hp₂
        simp only [Prod.mk.injEq, mmoVT_def] at heq
        omega
    · intro i₁ _ i₂ _ hne p hp₁ hp₂
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
        List.mem_map] at hp₁ hp₂
      obtain ⟨j₁, ⟨hj₁, _⟩, idx₁, _, rfl⟩ := hp₁
      obtain ⟨j₂, ⟨hj₂, _⟩, idx₂, _, heq⟩ := hp₂
      simp only [Prod.mk.injEq, mmoVT_def] at heq
      have heq' : i₂ * m + j₂ = i₁ * m + j₁ := by omega
      obtain ⟨hi_eq, _⟩ := pairCode_inj hj₂ hj₁ heq'
      exact hne hi_eq.symm
  have nd4 : ((((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
        (List.range E₂).flatMap fun idx =>
          let uv := ordEdges.getD idx (0, 0)
          [((mmoVB m i j, mmoVH m n E₂ i j idx), n - uv.1),
           ((mmoVBbar m i j, mmoVH m n E₂ i j idx), uv.1 + 1),
           ((mmoVB m j i, mmoVH m n E₂ i j idx), n - uv.2),
           ((mmoVBbar m j i, mmoVH m n E₂ i j idx), uv.2 + 1)])).map (·.1)).Nodup := by
    rw [List.map_flatMap]
    simp_rw [List.map_flatMap, List.map_cons, List.map_nil]
    refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
    · intro i hi
      rw [List.mem_range] at hi
      refine nodup_flatMap_of_inj (List.nodup_range.filter _) ?_ ?_
      · intro j hj
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        refine nodup_flatMap_of_inj List.nodup_range ?_ ?_
        · intro idx _
          have hlt1 : mmoVB m i j < m + m * m := (mmoVB_range hi hj.1).2
          have hlt2 : mmoVB m j i < m + m * m := (mmoVB_range hj.1 hi).2
          have hge1 : m + m * m ≤ mmoVBbar m i j := (mmoVBbar_range hi hj.1).1
          have hge2 : m + m * m ≤ mmoVBbar m j i := (mmoVBbar_range hj.1 hi).1
          have hvb : mmoVB m i j ≠ mmoVB m j i := by
            intro h
            simp only [mmoVB_def] at h
            have heq' : i * m + j = j * m + i := by omega
            have := pairCode_inj hj.1 hi heq'
            omega
          have hvbar : mmoVBbar m i j ≠ mmoVBbar m j i := by
            intro h
            simp only [mmoVBbar_def] at h
            have heq' : i * m + j = j * m + i := by omega
            have := pairCode_inj hj.1 hi heq'
            omega
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq, and_true, not_or, not_false_eq_true, List.nodup_nil]
          exact ⟨⟨fun h => by omega, hvb, fun h => by omega⟩,
            ⟨fun h => by omega, hvbar⟩, fun h => by omega⟩
        · intro idx₁ _ idx₂ _ hne p hp₁ hp₂
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
          rcases hp₁ with rfl | rfl | rfl | rfl <;> rcases hp₂ with h | h | h | h <;>
          · simp only [Prod.mk.injEq, mmoVH_def] at h; omega
      · intro j₁ hj₁ j₂ hj₂ hne p hp₁ hp₂
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj₁ hj₂
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false] at hp₁ hp₂
        obtain ⟨idx₁, hidx₁, hp₁⟩ := hp₁
        obtain ⟨idx₂, hidx₂, hp₂⟩ := hp₂
        rcases hp₁ with rfl | rfl | rfl | rfl <;> rcases hp₂ with h | h | h | h <;>
        · simp only [Prod.mk.injEq, mmoVH_def] at h
          have heq' : (i * m + j₂) * E₂ + idx₂ = (i * m + j₁) * E₂ + idx₁ := by omega
          obtain ⟨hij, _⟩ := pairCode_inj hidx₂ hidx₁ heq'
          exact hne (by omega)
    · intro i₁ _ i₂ _ hne p hp₁ hp₂
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
        List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
      obtain ⟨j₁, ⟨hj₁, _⟩, idx₁, hidx₁, hp₁⟩ := hp₁
      obtain ⟨j₂, ⟨hj₂, _⟩, idx₂, hidx₂, hp₂⟩ := hp₂
      rcases hp₁ with rfl | rfl | rfl | rfl <;> rcases hp₂ with h | h | h | h <;>
      · simp only [Prod.mk.injEq, mmoVH_def] at h
        have heq' : (i₂ * m + j₂) * E₂ + idx₂ = (i₁ * m + j₁) * E₂ + idx₁ := by omega
        obtain ⟨hi_eq, _⟩ := tripleCode_inj hj₂ hj₁ hidx₂ hidx₁ heq'
        exact hne hi_eq.symm
  have nd5 : (((mmoBaseWithCap H₀ m).flatMap fun zc =>
      let z := zc.1
      let cz := zc.2
      [((z, mmoVY N_base z), r - cz),
       ((mmoVY N_base z, mmoVU1 N_base z), r),
       ((mmoVU1 N_base z, mmoVU2 N_base z), r),
       ((mmoVU1 N_base z, mmoVU3 N_base z), r),
       ((mmoVU2 N_base z, mmoVU3 N_base z), r)]).map (·.1)).Nodup := by
    rw [List.map_flatMap]
    simp_rw [List.map_cons, List.map_nil]
    refine nodup_flatMap_of_inj ?_ ?_ ?_
    · exact ((mmoBaseWithCap_nodup H₀ m).of_map Prod.fst)
    · intro zc hzc
      have hlt : zc.1 < N_base := (mem_mmoBaseWithCap_lt H₀ m hzc).1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, not_or, not_false_eq_true, and_true, List.nodup_nil,
        mmoVY_def, mmoVU1_def, mmoVU2_def, mmoVU3_def]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    · intro zc₁ hzc₁ zc₂ hzc₂ hne p hp₁ hp₂
      have hnd := mmoBaseWithCap_nodup H₀ m
      have hz12 : zc₁.1 ≠ zc₂.1 := by
        intro hz
        rcases List.mem_iff_getElem.mp hzc₁ with ⟨k₁, hk₁, rfl⟩
        rcases List.mem_iff_getElem.mp hzc₂ with ⟨k₂, hk₂, heq⟩
        have hmap : ((mmoBaseWithCap H₀ m).map (·.1))[k₁]'(by simp [hk₁]) =
            ((mmoBaseWithCap H₀ m).map (·.1))[k₂]'(by simp [hk₂]) := by
          simp only [List.getElem_map]; exact hz.trans (congrArg Prod.fst heq).symm
        have hk := hnd.getElem_inj_iff.mp hmap
        subst hk; exact hne heq
      have h1lt : zc₁.1 < N_base := (mem_mmoBaseWithCap_lt H₀ m hzc₁).1
      have h2lt : zc₂.1 < N_base := (mem_mmoBaseWithCap_lt H₀ m hzc₂).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
      rcases hp₁ with rfl | rfl | rfl | rfl | rfl <;>
        rcases hp₂ with h | h | h | h | h <;>
      · simp only [Prod.mk.injEq, mmoVY_def, mmoVU1_def, mmoVU2_def, mmoVU3_def] at h; omega
  refine List.Nodup.append (List.Nodup.append (List.Nodup.append (List.Nodup.append nd1 nd2
    (fun p hp1 hp2 => ?_)) nd3 (fun p hp1 hp2 => ?_)) nd4 (fun p hp1 hp2 => ?_)) nd5
    (fun p hp1 hp2 => ?_)
  · simp only [List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    obtain ⟨_, ⟨i, hi, v, hv, rfl⟩, rfl⟩ := hp1
    obtain ⟨_, ⟨i', hi', j', ⟨hj', _⟩, v', hv', hp2⟩, heq⟩ := hp2
    rcases hp2 with rfl | rfl
    · have h1 := congrArg Prod.fst heq; dsimp only at h1
      have := mmoVS_lt hi; have := (mmoVB_range hi' hj').1; omega
    · have h1 := congrArg Prod.fst heq; dsimp only at h1
      have := mmoVS_lt hi; have := (mmoVBbar_range hi' hj').1; omega
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    obtain ⟨_, ⟨i', hi', j', ⟨hj', _⟩, idx', hidx', rfl⟩, heq⟩ := hp2
    have h1 := (mmoVT_range hi' hj').1
    have h2m2 : 2 * m * m = m * m + m * m := by ring
    rcases hp1 with ⟨_, ⟨i, hi, v, hv, rfl⟩, rfl⟩ |
        ⟨_, ⟨i, hi, j, ⟨hj, _⟩, v, hv, hp1⟩, rfl⟩
    · have h1' := congrArg Prod.fst heq; dsimp only at h1'; have := mmoVS_lt hi; omega
    · rcases hp1 with rfl | rfl
      · have h1' := congrArg Prod.fst heq; dsimp only at h1'
        have := (mmoVB_range hi hj).2; omega
      · have h1' := congrArg Prod.fst heq; dsimp only at h1'
        have := (mmoVBbar_range hi hj).2; omega
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    obtain ⟨_, ⟨i', hi', j', ⟨hj', _⟩, idx', hidx', hp2⟩, heq⟩ := hp2
    have hvh : mmoCoreEnd m + m * n ≤ mmoVH m n E₂ i' j' idx' :=
      (mmoVH_range (n := n) hi' hj' hidx').1
    rcases hp1 with (⟨_, ⟨i, hi, v, hv, rfl⟩, rfl⟩ |
        ⟨_, ⟨i, hi, j, ⟨hj, _⟩, v, hv, hp1⟩, rfl⟩) |
        ⟨_, ⟨i, hi, j, ⟨hj, _⟩, idx, hidx, rfl⟩, rfl⟩
    · rcases hp2 with rfl | rfl | rfl | rfl <;>
      · have h2' : mmoVG m n i v = mmoVH m n E₂ i' j' idx' := (congrArg Prod.snd heq).symm
        have hvg : mmoVG m n i v < mmoCoreEnd m + m * n := (mmoVG_range hi hv).2
        omega
    · rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl | rfl | rfl <;>
      · have h2' : mmoVG m n i v = mmoVH m n E₂ i' j' idx' := (congrArg Prod.snd heq).symm
        have hvg : mmoVG m n i v < mmoCoreEnd m + m * n := (mmoVG_range hi hv).2
        omega
    · have h2m2 : 2 * m * m = m * m + m * m := by ring
      rcases hp2 with rfl | rfl | rfl | rfl
      · have h1 := congrArg Prod.fst heq; dsimp only at h1
        have := (mmoVT_range hi hj).1; have := (mmoVB_range hi' hj').2; omega
      · have h1 := congrArg Prod.fst heq; dsimp only at h1
        have := (mmoVT_range hi hj).1; have := (mmoVBbar_range hi' hj').2; omega
      · have h1 := congrArg Prod.fst heq; dsimp only at h1
        have := (mmoVT_range hi hj).1; have := (mmoVB_range hj' hi').2; omega
      · have h1 := congrArg Prod.fst heq; dsimp only at h1
        have := (mmoVT_range hi hj).1; have := (mmoVBbar_range hj' hi').2; omega
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    obtain ⟨_, ⟨zc, hzc, hp2⟩, heq⟩ := hp2
    have hlt_b : p.2 < N_base := by
      rcases hp1 with ((⟨_, ⟨i, hi, v, hv, rfl⟩, rfl⟩ |
          ⟨_, ⟨i, hi, j, ⟨hj, _⟩, v, hv, hp1⟩, rfl⟩) |
          ⟨_, ⟨i, hi, j, ⟨hj, _⟩, idx, hidx, rfl⟩, rfl⟩) |
          ⟨_, ⟨i, hi, j, ⟨hj, _⟩, idx, hidx, hp1⟩, rfl⟩
      · exact lt_of_lt_of_le (mmoVG_range hi hv).2 (Nat.le_add_right _ _)
      · rcases hp1 with rfl | rfl <;>
          exact lt_of_lt_of_le (mmoVG_range hi hv).2 (Nat.le_add_right _ _)
      · exact (mmoVH_range (n := n) hi hj hidx).2
      · rcases hp1 with rfl | rfl | rfl | rfl <;> exact (mmoVH_range (n := n) hi hj hidx).2
    have hge_b : N_base ≤ p.2 := by
      have h2 := congrArg Prod.snd heq
      have hN_eq : mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length =
          N_base := rfl
      rcases hp2 with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [mmoVY_def, mmoVU1_def, mmoVU2_def, mmoVU3_def, hN_eq] at h2
        omega
    omega

theorem cliqueToMMOMain_validWeights (H₀ : Cslib.Complexity.Graph) {m : ℕ} (hm : 2 ≤ m)
    (hE : 0 < (mmoOrdEdges H₀).length) : (cliqueToMMOMain H₀ m).ValidWeights := by
  have hb := mmoParams_bounds H₀ hm hE
  have hp := mmoWeightedEdges_props H₀ hm hE
  refine ⟨by rw [cliqueToMMOMain_def]; exact le_trans hb.2.2.2.2.1 hb.2.2.2.2.2.1.le,
    fun u v huv => ?_⟩
  rw [MinMaxOutdegreeInstance.toSimpleGraph_def, Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
  rcases huv with ⟨_, hed | hed⟩
  · simp only [cliqueToMMOMain_def, List.mem_map] at hed
    obtain ⟨e, he, heq⟩ := hed
    have he' : ((u.val, v.val), e.2) ∈ mmoWeightedEdges H₀ m := by rw [← heq]; exact he
    have hw := edgeWeight_eq_of_nodup (cliqueToMMOMain H₀ m).graph.vertices
      (mmoWeightedEdges H₀ m) (mmoParams H₀ m).2.2.2
      (fun q hq => (hp.1 q hq).1) hp.2 he'
    change (cliqueToMMOMain H₀ m).edgeWeight u.val v.val ≥ 1
    simp only [cliqueToMMOMain_def] at hw ⊢
    rw [hw]
    exact (hp.1 _ he').2.1
  · simp only [cliqueToMMOMain_def, List.mem_map] at hed
    obtain ⟨e, he, heq⟩ := hed
    have he' : ((v.val, u.val), e.2) ∈ mmoWeightedEdges H₀ m := by rw [← heq]; exact he
    have hw := edgeWeight_eq_of_nodup (cliqueToMMOMain H₀ m).graph.vertices
      (mmoWeightedEdges H₀ m) (mmoParams H₀ m).2.2.2
      (fun q hq => (hp.1 q hq).1) hp.2 he'
    rw [MinMaxOutdegreeInstance.edgeWeight_comm]
    change (cliqueToMMOMain H₀ m).edgeWeight v.val u.val ≥ 1
    simp only [cliqueToMMOMain_def] at hw ⊢
    rw [hw]
    exact (hp.1 _ he').2.1

end EdgePropsAndWeights

/-! ### Part 3: Exact Global Capacity-Edge Weight Sum Balance -/

section SumBalance

private lemma list_sum_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    omega

private lemma sum_filter_lt (m : ℕ) :
    ((List.range m).map fun i => ((List.range m).filter fun j => decide (i < j)).length).sum =
      m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have h0 : ((List.range m ++ [m]).filter fun j => decide (m < j)).length = 0 := by
      have : ((List.range m ++ [m]).filter fun j => decide (m < j)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        simp only [List.mem_append, List.mem_range, List.mem_singleton] at hj
        simp; omega
      rw [this, List.length_nil]
    have hstep : ((List.range m).map fun i =>
        ((List.range m ++ [m]).filter fun j => decide (i < j)).length) =
        ((List.range m).map fun i =>
          ((List.range m).filter fun j => decide (i < j)).length + 1) := by
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      rw [List.filter_append, List.length_append]
      simp [hi]
    rw [hstep]
    have hsum1 : ((List.range m).map (fun x =>
        ((List.range m).filter fun j => decide (x < j)).length + 1)).sum =
        ((List.range m).map fun x => ((List.range m).filter fun j => decide (x < j)).length).sum +
          m := by
      rw [list_sum_map_add, list_sum_const, List.length_range, mul_one]
    rw [hsum1, ih, h0, Nat.add_zero]
    have hev : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (m - 1), by rw [hk]; ring⟩
      · cases m with
        | zero => simp
        | succ m' =>
          have : m' = 2 * k := by omega
          exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel, this]; ring⟩
    have hdiv : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
      cases m with
      | zero => simp
      | succ m' =>
        obtain ⟨q, hq⟩ := hev
        rw [Nat.add_sub_cancel] at hq
        have h1 : (m' + 1 + 1) * (m' + 1) = (m' + 1) * m' + 2 * (m' + 1) := by ring
        rw [Nat.add_sub_cancel, h1, hq]
        omega
    rw [Nat.add_sub_cancel, hdiv]

private lemma sum_filter_ne (m : ℕ) :
    ((List.range m).map fun i => ((List.range m).filter fun j => decide (i ≠ j)).length).sum =
      m * (m - 1) := by
  have hrow : ∀ i ∈ List.range m,
      ((List.range m).filter fun j => decide (i ≠ j)).length = m - 1 := by
    intro i hi
    rw [List.mem_range] at hi
    have hnodup : ((List.range m).filter fun j => decide (i ≠ j)).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    have hset : ((List.range m).filter fun j => decide (i ≠ j)).toFinset =
        (List.range m).toFinset.erase i := by
      ext j
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_erase]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
    rw [hset, Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.mem_range.mpr hi)),
      List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  have hconst : ((List.range m).map fun i =>
      ((List.range m).filter fun j => decide (i ≠ j)).length) =
      (List.range m).map fun _ => m - 1 := List.map_congr_left hrow
  rw [hconst, list_sum_const, List.length_range]

private lemma list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih]

private lemma list_sum_flatMap_id {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℕ) (f : α → ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

private lemma list_sum_map_mul_right {α : Type*} (l : List α) (c : ℕ) (f : α → ℕ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_mul]

private lemma sum_range_pair_weights (n : ℕ) :
    ((List.range n).flatMap fun v => [v + 1, n - v]).sum = n * (n + 1) := by
  rw [list_sum_flatMap_id]
  have hmap : ((List.range n).map fun v => ([v + 1, n - v] : List ℕ).sum) =
      (List.range n).map fun _ => n + 1 := by
    refine List.map_congr_left fun v hv => ?_
    rw [List.mem_range] at hv
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  rw [hmap, list_sum_const, List.length_range]

private lemma mmo_e4_sum (H₀ : Cslib.Complexity.Graph) :
    let n := 2 * H₀.distinctVertices.length
    ((List.range (mmoOrdEdges H₀).length).flatMap fun idx =>
      let uv := (mmoOrdEdges H₀).getD idx (0, 0)
      [n - uv.1, uv.1 + 1, n - uv.2, uv.2 + 1]).sum =
      (mmoOrdEdges H₀).length * (2 * (n + 1)) := by
  intro n
  rw [list_sum_flatMap_id]
  have hmap : ((List.range (mmoOrdEdges H₀).length).map fun idx =>
      let uv := (mmoOrdEdges H₀).getD idx (0, 0)
      ([n - uv.1, uv.1 + 1, n - uv.2, uv.2 + 1] : List ℕ).sum) =
      (List.range (mmoOrdEdges H₀).length).map fun _ => 2 * (n + 1) := by
    refine List.map_congr_left fun idx hidx => ?_
    rw [List.mem_range] at hidx
    have hget : (mmoOrdEdges H₀).getD idx (0, 0) = (mmoOrdEdges H₀)[idx]'hidx := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    have hp := mirrorAdjBool_props H₀ (mem_mmoOrdEdges_iff.mp (List.getElem_mem hidx))
    simp only [List.get_eq_getElem] at hp
    dsimp only
    rw [hget]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    omega
  rw [hmap, list_sum_const, List.length_range]

theorem mmo_cap_sum_eq_edge_sum (H₀ : Cslib.Complexity.Graph) {m : ℕ} (hm : 2 ≤ m)
    (hE : 0 < (mmoOrdEdges H₀).length) :
    let N₀ := H₀.distinctVertices.length
    let n := 2 * N₀
    let ordEdges := mmoOrdEdges H₀
    let E₂ := ordEdges.length
    let ps := mmoParams H₀ m
    let Wg := ps.1
    let Wh := ps.2.1
    let eBase :=
      ((List.range m).flatMap fun i =>
        (List.range n).map fun v => ((mmoVS i, mmoVG m n i v), Wg)) ++
      ((List.range m).flatMap fun i =>
        ((List.range m).filter fun j => decide (i ≠ j)).flatMap fun j =>
          (List.range n).flatMap fun v =>
            [((mmoVB m i j, mmoVG m n i v), v + 1),
             ((mmoVBbar m i j, mmoVG m n i v), n - v)]) ++
      ((List.range m).flatMap fun i =>
        ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
          (List.range E₂).map fun idx => ((mmoVT m i j, mmoVH m n E₂ i j idx), Wh)) ++
      ((List.range m).flatMap fun i =>
        ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
          (List.range E₂).flatMap fun idx =>
            let uv := ordEdges.getD idx (0, 0)
            [((mmoVB m i j, mmoVH m n E₂ i j idx), n - uv.1),
             ((mmoVBbar m i j, mmoVH m n E₂ i j idx), uv.1 + 1),
             ((mmoVB m j i, mmoVH m n E₂ i j idx), n - uv.2),
             ((mmoVBbar m j i, mmoVH m n E₂ i j idx), uv.2 + 1)])
    ((mmoBaseWithCap H₀ m).map (·.2)).sum = (eBase.map (·.2)).sum := by
  intro N₀ n ordEdges E₂ ps Wg Wh eBase
  have hb := mmoParams_bounds H₀ hm hE
  set KB := ps.2.2.1
  have hev : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
    have h2 : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (m - 1), by rw [hk]; ring⟩
      · cases m with
        | zero => simp
        | succ m' =>
          have : m' = 2 * k := by omega
          exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel, this]; ring⟩
    obtain ⟨q, hq⟩ := h2
    rw [hq]; omega
  have he1 : ((((List.range m).flatMap fun i =>
      (List.range n).map fun v => ((mmoVS i, mmoVG m n i v), Wg))).map (·.2)).sum =
      m * n * Wg := by
    rw [list_sum_flatMap]
    simp only [List.map_map, Function.comp_def, list_sum_const, List.length_range]
    dsimp only [n]
    ring
  have he2 : ((((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i ≠ j)).flatMap fun j =>
        (List.range n).flatMap fun v =>
          [((mmoVB m i j, mmoVG m n i v), v + 1),
           ((mmoVBbar m i j, mmoVG m n i v), n - v)])).map (·.2)).sum =
      m * (m - 1) * (n * (n + 1)) := by
    rw [list_sum_flatMap]
    have hinner : ∀ i, (((((List.range m).filter fun j => decide (i ≠ j)).flatMap fun j =>
        (List.range n).flatMap fun v =>
          [((mmoVB m i j, mmoVG m n i v), v + 1),
           ((mmoVBbar m i j, mmoVG m n i v), n - v)])).map (·.2)).sum =
        ((List.range m).filter fun j => decide (i ≠ j)).length * (n * (n + 1)) := by
      intro i
      rw [list_sum_flatMap]
      have hj : ∀ j, ((((List.range n).flatMap fun v =>
          [((mmoVB m i j, mmoVG m n i v), v + 1),
           ((mmoVBbar m i j, mmoVG m n i v), n - v)])).map (·.2)).sum = n * (n + 1) := by
        intro j
        have hstep : (((List.range n).flatMap fun v =>
            [((mmoVB m i j, mmoVG m n i v), v + 1),
             ((mmoVBbar m i j, mmoVG m n i v), n - v)]).map (·.2)) =
            ((List.range n).flatMap fun v => [v + 1, n - v]) := by
          rw [List.map_flatMap]
          rfl
        rw [hstep, sum_range_pair_weights]
      simp_rw [hj]
      rw [list_sum_const]
    simp_rw [hinner]
    rw [list_sum_map_mul_right, sum_filter_ne]
  have he3 : ((((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
        (List.range E₂).map fun idx => ((mmoVT m i j, mmoVH m n E₂ i j idx), Wh))).map
      (·.2)).sum = (m * (m - 1) / 2) * (E₂ * Wh) := by
    rw [list_sum_flatMap]
    have hinner : ∀ i, (((((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
        (List.range E₂).map fun idx => ((mmoVT m i j, mmoVH m n E₂ i j idx), Wh))).map
        (·.2)).sum = ((List.range m).filter fun j => decide (i < j)).length * (E₂ * Wh) := by
      intro i
      rw [list_sum_flatMap]
      have hj : ∀ j, (((List.range E₂).map fun idx =>
          ((mmoVT m i j, mmoVH m n E₂ i j idx), Wh)).map (·.2)).sum = E₂ * Wh := by
        intro j
        rw [List.map_map]
        simp [Function.comp_def]
      simp_rw [hj]
      rw [list_sum_const]
    simp_rw [hinner]
    rw [list_sum_map_mul_right, sum_filter_lt]
  have he4 : ((((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
        (List.range E₂).flatMap fun idx =>
          let uv := ordEdges.getD idx (0, 0)
          [((mmoVB m i j, mmoVH m n E₂ i j idx), n - uv.1),
           ((mmoVBbar m i j, mmoVH m n E₂ i j idx), uv.1 + 1),
           ((mmoVB m j i, mmoVH m n E₂ i j idx), n - uv.2),
           ((mmoVBbar m j i, mmoVH m n E₂ i j idx), uv.2 + 1)])).map (·.2)).sum =
      (m * (m - 1) / 2) * (E₂ * (2 * (n + 1))) := by
    rw [list_sum_flatMap]
    have hinner : ∀ i, (((((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
        (List.range E₂).flatMap fun idx =>
          let uv := ordEdges.getD idx (0, 0)
          [((mmoVB m i j, mmoVH m n E₂ i j idx), n - uv.1),
           ((mmoVBbar m i j, mmoVH m n E₂ i j idx), uv.1 + 1),
           ((mmoVB m j i, mmoVH m n E₂ i j idx), n - uv.2),
           ((mmoVBbar m j i, mmoVH m n E₂ i j idx), uv.2 + 1)])).map (·.2)).sum =
        ((List.range m).filter fun j => decide (i < j)).length * (E₂ * (2 * (n + 1))) := by
      intro i
      rw [list_sum_flatMap]
      have hj : ∀ j, ((((List.range E₂).flatMap fun idx =>
          let uv := ordEdges.getD idx (0, 0)
          [((mmoVB m i j, mmoVH m n E₂ i j idx), n - uv.1),
           ((mmoVBbar m i j, mmoVH m n E₂ i j idx), uv.1 + 1),
           ((mmoVB m j i, mmoVH m n E₂ i j idx), n - uv.2),
           ((mmoVBbar m j i, mmoVH m n E₂ i j idx), uv.2 + 1)])).map (·.2)).sum =
          E₂ * (2 * (n + 1)) := by
        intro j
        have hstep : (((List.range E₂).flatMap fun idx =>
            let uv := ordEdges.getD idx (0, 0)
            [((mmoVB m i j, mmoVH m n E₂ i j idx), n - uv.1),
             ((mmoVBbar m i j, mmoVH m n E₂ i j idx), uv.1 + 1),
             ((mmoVB m j i, mmoVH m n E₂ i j idx), n - uv.2),
             ((mmoVBbar m j i, mmoVH m n E₂ i j idx), uv.2 + 1)]).map (·.2)) =
            ((List.range (mmoOrdEdges H₀).length).flatMap fun idx =>
              let uv := (mmoOrdEdges H₀).getD idx (0, 0)
              [n - uv.1, uv.1 + 1, n - uv.2, uv.2 + 1]) := by
          rw [List.map_flatMap]; rfl
        rw [hstep]
        exact mmo_e4_sum H₀
      simp_rw [hj]
      rw [list_sum_const]
    simp_rw [hinner]
    rw [list_sum_map_mul_right, sum_filter_lt]
  have hRHS : (eBase.map (·.2)).sum =
      m * n * Wg + m * (m - 1) * (n * (n + 1)) +
        (m * (m - 1) / 2) * (E₂ * Wh) + (m * (m - 1) / 2) * (E₂ * (2 * (n + 1))) := by
    simp only [eBase, List.map_append, List.sum_append]
    rw [he1, he2, he3, he4]
  have hS : ((((List.range m).map fun i => (mmoVS i, Wg))).map (·.2)).sum = m * Wg := by
    rw [List.map_map]
    simp [Function.comp_def]
  have hB : ((((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i ≠ j)).map fun j =>
        (mmoVB m i j, KB))).map (·.2)).sum = m * (m - 1) * KB := by
    rw [list_sum_flatMap]
    have hinner : ∀ i, (((((List.range m).filter fun j => decide (i ≠ j)).map fun j =>
        (mmoVB m i j, KB))).map (·.2)).sum =
        ((List.range m).filter fun j => decide (i ≠ j)).length * KB := by
      intro i
      rw [List.map_map]
      exact list_sum_const _ KB
    simp_rw [hinner]
    rw [list_sum_map_mul_right, sum_filter_ne]
  have hBbar : ((((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i ≠ j)).map fun j =>
        (mmoVBbar m i j, KB))).map (·.2)).sum = m * (m - 1) * KB := by
    rw [list_sum_flatMap]
    have hinner : ∀ i, (((((List.range m).filter fun j => decide (i ≠ j)).map fun j =>
        (mmoVBbar m i j, KB))).map (·.2)).sum =
        ((List.range m).filter fun j => decide (i ≠ j)).length * KB := by
      intro i
      rw [List.map_map]
      exact list_sum_const _ KB
    simp_rw [hinner]
    rw [list_sum_map_mul_right, sum_filter_ne]
  have hT : ((((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i < j)).map fun j =>
        (mmoVT m i j, Wh))).map (·.2)).sum = (m * (m - 1) / 2) * Wh := by
    rw [list_sum_flatMap]
    have hinner : ∀ i, (((((List.range m).filter fun j => decide (i < j)).map fun j =>
        (mmoVT m i j, Wh))).map (·.2)).sum =
        ((List.range m).filter fun j => decide (i < j)).length * Wh := by
      intro i
      rw [List.map_map]
      exact list_sum_const _ Wh
    simp_rw [hinner]
    rw [list_sum_map_mul_right, sum_filter_lt]
  have hG : ((((List.range m).flatMap fun i =>
      (List.range n).map fun v => (mmoVG m n i v, Wg))).map (·.2)).sum = m * n * Wg := by
    rw [list_sum_flatMap]
    simp only [List.map_map, Function.comp_def, list_sum_const, List.length_range]
    dsimp only [n]
    ring
  have hH : ((((List.range m).flatMap fun i =>
      ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
        (List.range E₂).map fun idx => (mmoVH m n E₂ i j idx, Wh))).map (·.2)).sum =
      (m * (m - 1) / 2) * (E₂ * Wh) := by
    rw [list_sum_flatMap]
    have hinner : ∀ i, (((((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
        (List.range E₂).map fun idx => (mmoVH m n E₂ i j idx, Wh))).map (·.2)).sum =
        ((List.range m).filter fun j => decide (i < j)).length * (E₂ * Wh) := by
      intro i
      rw [list_sum_flatMap]
      have hj : ∀ j, (((List.range E₂).map fun idx =>
          (mmoVH m n E₂ i j idx, Wh)).map (·.2)).sum = E₂ * Wh := by
        intro j
        rw [List.map_map]
        simp [Function.comp_def]
      simp_rw [hj]
      rw [list_sum_const]
    simp_rw [hinner]
    rw [list_sum_map_mul_right, sum_filter_lt]
  have hLHS : ((mmoBaseWithCap H₀ m).map (·.2)).sum =
      m * Wg + m * (m - 1) * KB + m * (m - 1) * KB + (m * (m - 1) / 2) * Wh +
        (m * n * Wg + (m * (m - 1) / 2) * (E₂ * Wh)) := by
    rw [mmoBaseWithCap_def]
    dsimp only
    simp only [List.map_append, List.sum_append]
    rw [hS, hB, hBbar, hT, hG, hH]
  rw [hLHS, hRHS]
  have hWg_def : Wg = (m - 1) * (n + 1) := rfl
  have hWh_def : Wh = 2 * (n + 1) := rfl
  have h2KB : 2 * KB = n * (n + 1) + E₂ * (n + 1) - 2 * (n + 1) := hb.2.2.2.2.2.2.2.2.2.2.2
  have h2_le : 2 * (n + 1) ≤ n * (n + 1) + E₂ * (n + 1) := by nlinarith [hb.1, hb.2.2.1]
  set Q := m * (m - 1) / 2
  have hmm : m * (m - 1) = 2 * Q := hev.symm
  rw [hWg_def, hWh_def]
  have hmm' : (m : ℤ) * ↑(m - 1) = 2 * (Q : ℤ) := by exact_mod_cast hmm
  zify [h2_le] at h2KB ⊢
  linear_combination 2 * (Q : ℤ) * h2KB +
    ((n : ℤ) + 1 + 2 * (KB : ℤ) - (n : ℤ) * ((n : ℤ) + 1)) * hmm'

end SumBalance

end Papers.arxiv_2111_06267
