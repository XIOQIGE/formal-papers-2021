module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Darabi, Yaser Alizadeh, Sandi
   Klavžar, Kinkar Chandra Das, "On the Relation Between Wiener Index and Eccentricity of a
   Graph", arXiv:2103.02307, https://arxiv.org/abs/2103.02307. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TotalEccentricity
public import PaperLib.Combinatorics.SimpleGraph.TreeCenter

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.VertexSpan.BridgeMetric

/-!
# Tree Bounds on Wiener Index, Line-Graph Formula, and Radius Lower Bound

This module formalizes the tree inequalities and exact identities from Section 3 of Hamid Darabi,
Yaser Alizadeh, Sandi Klavžar, and Kinkar Chandra Das, *"On the Relation Between Wiener Index and
Eccentricity of a Graph"*, `arXiv:2103.02307` (`arXiv:2103.02307v1`), under standard Lean axioms:

1. **Star upper bound on the Wiener index of a tree**: for every finite tree `T` of order `n ≠ 2`,
   `(T.wienerIndex : ℚ) ≤ (1 / 4 : ℚ) * (2 * n - 3) * T.totalEccentricity + 1 / 4` (and for
   `n ≥ 3`, `4 * T.wienerIndex ≤ (2 * n - 3) * T.totalEccentricity + 1`), with equality for
   `n ≥ 3` if and only if `T` is a star graph (`T.IsStar`, equivalently isomorphic to
   `SimpleGraph.starGraph`).
2. **Line-graph formula for `W(T) - ε(T)`**: for every finite tree `T` of order `n` and radius
   `r`, `T.totalEccentricity = T.lineGraph.totalEccentricity + n + r - 1`, and hence
   `(T.wienerIndex : ℤ) - T.totalEccentricity = (T.lineGraph.wienerIndex : ℤ) -
   T.lineGraph.totalEccentricity + n * (n - 3) / 2 - r + 1` (together with its literal `ℚ` form).
3. **Radius lower bound on total eccentricity of a tree**: for every finite tree `T` of order `n`
   and radius `r`, `r * (n + r + 1) ≤ T.totalEccentricity` when `T` is unicentral
   (`T.center.ncard = 1` / `T.center = {p}`) and
   `(2 * r * (n + r) - n) / 2 ≤ (T.totalEccentricity : ℚ)` when `T` is bicentral
   (`T.center.ncard = 2` / `T.center = {p, q}` with `T.Adj p q`), packaged unconditionally via the
   piecewise rational bound `IsTree.totalEccentricity_ge_radius_bound_rat`, with equality if and
   only if `T` is isomorphic to `SimpleGraph.pathGraph n`.

## Main declarations

- `Papers.arxiv_2103_02307.isStar_iff_nonempty_iso_starGraph`
- `Papers.arxiv_2103_02307.IsTree.four_mul_wienerIndex_le_of_three_le_card`
- `Papers.arxiv_2103_02307.IsTree.four_mul_wienerIndex_eq_iff_of_three_le_card`
- `Papers.arxiv_2103_02307.IsTree.wienerIndex_le_star_bound_rat`
- `Papers.arxiv_2103_02307.IsTree.wienerIndex_le_star_bound_rat_of_card_ne_two`
- `Papers.arxiv_2103_02307.IsTree.wienerIndex_eq_star_bound_rat_iff`
- `Papers.arxiv_2103_02307.not_tree_star_bound_fin_two`
- `Papers.arxiv_2103_02307.not_tree_star_bound_eq_fin_one`
- `Papers.arxiv_2103_02307.IsTree.totalEccentricity_eq_lineGraph_add`
- `Papers.arxiv_2103_02307.IsTree.wienerIndex_sub_totalEccentricity_eq_lineGraph`
- `Papers.arxiv_2103_02307.IsTree.wienerIndex_sub_totalEccentricity_eq_lineGraph_rat`
- `Papers.arxiv_2103_02307.IsTree.totalEccentricity_ge_of_center_singleton`
- `Papers.arxiv_2103_02307.IsTree.totalEccentricity_eq_of_center_singleton_iff`
- `Papers.arxiv_2103_02307.IsTree.totalEccentricity_ge_of_ncard_center_eq_one`
- `Papers.arxiv_2103_02307.IsTree.totalEccentricity_eq_of_ncard_center_eq_one_iff`
- `Papers.arxiv_2103_02307.IsTree.two_mul_totalEccentricity_ge_of_center_pair`
- `Papers.arxiv_2103_02307.IsTree.two_mul_totalEccentricity_eq_of_center_pair_iff`
- `Papers.arxiv_2103_02307.IsTree.two_mul_totalEccentricity_ge_of_ncard_center_eq_two`
- `Papers.arxiv_2103_02307.IsTree.two_mul_totalEccentricity_eq_of_ncard_center_eq_two_iff`
- `Papers.arxiv_2103_02307.IsTree.totalEccentricity_ge_of_ncard_center_eq_two_rat`
- `Papers.arxiv_2103_02307.IsTree.totalEccentricity_eq_of_ncard_center_eq_two_rat_iff`
- `Papers.arxiv_2103_02307.IsTree.totalEccentricity_ge_radius_bound_rat`
- `Papers.arxiv_2103_02307.IsTree.totalEccentricity_eq_radius_bound_rat_iff`

## Source correspondence

Corresponds to Section 3 (``, lines 260–366 of `main.tex`) of
`arXiv:2103.02307v1`:
- First theorem of `` (lines 260–273): `isStar_iff_nonempty_iso_starGraph`,
  `IsTree.four_mul_wienerIndex_le_of_three_le_card`,
  `IsTree.four_mul_wienerIndex_eq_iff_of_three_le_card`,
  `IsTree.wienerIndex_le_star_bound_rat`,
  `IsTree.wienerIndex_le_star_bound_rat_of_card_ne_two`,
  `IsTree.wienerIndex_eq_star_bound_rat_iff`.
- Third theorem of `` (lines 305–328): `IsTree.totalEccentricity_eq_lineGraph_add`,
  `IsTree.wienerIndex_sub_totalEccentricity_eq_lineGraph`,
  `IsTree.wienerIndex_sub_totalEccentricity_eq_lineGraph_rat`.
- Fourth theorem of `` (lines 341–366):
  `IsTree.totalEccentricity_ge_of_center_singleton`,
  `IsTree.totalEccentricity_eq_of_center_singleton_iff`,
  `IsTree.totalEccentricity_ge_of_ncard_center_eq_one`,
  `IsTree.totalEccentricity_eq_of_ncard_center_eq_one_iff`,
  `IsTree.two_mul_totalEccentricity_ge_of_center_pair`,
  `IsTree.two_mul_totalEccentricity_eq_of_center_pair_iff`,
  `IsTree.two_mul_totalEccentricity_ge_of_ncard_center_eq_two`,
  `IsTree.two_mul_totalEccentricity_eq_of_ncard_center_eq_two_iff`,
  `IsTree.totalEccentricity_ge_of_ncard_center_eq_two_rat`,
  `IsTree.totalEccentricity_eq_of_ncard_center_eq_two_rat_iff`,
  `IsTree.totalEccentricity_ge_radius_bound_rat`,
  `IsTree.totalEccentricity_eq_radius_bound_rat_iff`.

## Formalization Notes

In the first theorem of Section 3 (`main.tex`, lines 260–265), the inequality
$W(T) \le \frac{1}{4}(2n - 3)\varepsilon(T) + \frac{1}{4}$ requires $n \neq 2$, and its star
equality characterization requires $n \ge 3$:
- For $n = 2$ ($T = P_2 \cong K_{1,1}$), $W(P_2) = 1$ and $\varepsilon(P_2) = 2$, so
  $4 W(P_2) = 4 > 3 = (2 \cdot 2 - 3)\varepsilon(P_2) + 1$ (`not_tree_star_bound_fin_two`).
- For $n = 1$ ($T = K_1 \cong K_{1,0}$), $W(K_1) = 0$ and $\varepsilon(K_1) = 0$, so
  $4 W(K_1) = 0 < 1 = (2 \cdot 1 - 3)\varepsilon(K_1) + 1$, giving strict inequality despite $K_1$
  being a star (`not_tree_star_bound_eq_fin_one`).
-/

public section

namespace Papers.arxiv_2103_02307

open SimpleGraph

/-! ### 1. Sharp Star Upper Bound on the Wiener Index of a Tree -/

/-- On any nonempty finite vertex type `V` (`1 ≤ Fintype.card V`), `T.IsStar` holds if and only if
`T` is isomorphic to the canonical star graph `starGraph ⟨0, hn⟩` on `Fin (Fintype.card V)`. -/
theorem isStar_iff_nonempty_iso_starGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hn : 1 ≤ Fintype.card V) :
    T.IsStar ↔ Nonempty (T ≃g starGraph (⟨0, hn⟩ : Fin (Fintype.card V))) := by
  classical
  refine ⟨fun hstar ↦ ?_, fun ⟨f⟩ ↦ (isStar_starGraph _).congr f.symm⟩
  obtain ⟨c, rfl⟩ := isStar_iff.mp hstar
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let e : V ≃ Fin (Fintype.card V) := e₀.trans (Equiv.swap (e₀ c) ⟨0, hn⟩)
  have hec : e c = ⟨0, hn⟩ := by simp [e]
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  rw [starGraph_adj, starGraph_adj, ← hec]
  simp [e.injective.ne_iff, e.injective.eq_iff]

private lemma dist_starGraph_eq {n : ℕ} (r u v : Fin n) :
    (starGraph r).dist u v = if u = v then 0 else if u = r ∨ v = r then 1 else 2 := by
  split_ifs with huv hrv
  · subst huv; exact SimpleGraph.dist_self
  · exact dist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨huv, hrv⟩)
  · push Not at hrv
    have hed : (starGraph r).edist u v = 2 := by
      rw [edist_eq_two_iff]
      exact ⟨huv, by simp [starGraph_adj, hrv.1, hrv.2],
        ⟨r, by simp [mem_commonNeighbors, starGraph_adj, hrv.1, hrv.2]⟩⟩
    have hcoe := ((connected_starGraph r) u v).coe_dist_eq_edist.trans hed
    simpa using congrArg ENat.toNat hcoe

private lemma transmission_starGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) (r u : Fin n) :
    (starGraph r).transmission u = if u = r then n - 1 else 2 * n - 3 := by
  rw [transmission_def]
  split_ifs with hur
  · subst hur
    have hdist : ∀ v : Fin n, (starGraph u).dist u v = if v = u then 0 else 1 := fun v ↦ by
      rw [dist_starGraph_eq]; split_ifs <;> tauto
    simp only [hdist, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      smul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun x : Fin n ↦ ¬ x = u) = Finset.univ.erase u := by
      ext x; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  · rw [← Finset.add_sum_erase Finset.univ (fun v ↦ (starGraph r).dist u v) (Finset.mem_univ u),
      SimpleGraph.dist_self, zero_add]
    have hrmem : r ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm hur, Finset.mem_univ r⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase u) (fun v ↦ (starGraph r).dist u v) hrmem]
    have hur1 : (starGraph r).dist u r = 1 := by rw [dist_starGraph_eq]; simp [hur]
    have hrest : ∀ v ∈ (Finset.univ.erase u).erase r, (starGraph r).dist u v = 2 := by
      intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
      rw [dist_starGraph_eq]
      split_ifs with huv hrv
      · exact (hv.2 huv.symm).elim
      · rcases hrv with rfl | rfl
        · exact (hur rfl).elim
        · exact (hv.1 rfl).elim
      · rfl
    rw [hur1, Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hrmem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
    omega

private lemma wienerIndex_starGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) (r : Fin n) :
    (starGraph r).wienerIndex = (n - 1) ^ 2 := by
  have h2 := (starGraph r).two_mul_wienerIndex
  simp only [transmission_starGraph_of_two_le (by omega) r, Finset.sum_ite, Finset.filter_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_singleton, smul_eq_mul,
    one_mul] at h2
  have hfilt : (Finset.univ.filter fun x : Fin n ↦ ¬ x = r) = Finset.univ.erase r := by
    ext x; simp
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    Fintype.card_fin] at h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hs1 : m + 3 - 1 = m + 2 := by omega
  have hs2 : 2 * (m + 3) - 3 = 2 * m + 3 := by omega
  rw [hs1] at h2 ⊢
  rw [hs2] at h2
  have hring : (m + 2) + (m + 2) * (2 * m + 3) = 2 * (m + 2) ^ 2 := by ring
  omega

private lemma star_four_mul_wienerIndex_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hstar : T.IsStar) (hn : 3 ≤ Fintype.card V) :
    4 * T.wienerIndex = (2 * Fintype.card V - 3) * T.totalEccentricity + 1 := by
  obtain ⟨f⟩ := (isStar_iff_nonempty_iso_starGraph (by omega)).mp hstar
  rw [f.wienerIndex_eq, f.totalEccentricity_eq, wienerIndex_starGraph_of_three_le hn,
    totalEccentricity_starGraph]
  split_ifs with h1 h2
  · omega
  · omega
  · obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨Fintype.card V - 3, by omega⟩
    rw [hm]
    have hs1 : m + 3 - 1 = m + 2 := by omega
    have hs2 : 2 * (m + 3) - 3 = 2 * m + 3 := by omega
    have hs3 : 2 * (m + 3) - 1 = 2 * m + 5 := by omega
    rw [hs1, hs2, hs3]
    ring

private lemma two_le_toNat_eccent_of_not_isStar {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) (hnot : ¬ T.IsStar) (v : V) :
    2 ≤ (T.eccent v).toNat := by
  by_contra! hlt
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w₀, hvw₀⟩ := exists_ne v
  have hpos : 0 < T.dist v w₀ := hT.connected.pos_dist_of_ne hvw₀.symm
  have hle0 : T.dist v w₀ ≤ (T.eccent v).toNat := hT.connected.dist_le_toNat_eccent v w₀
  have hecc1 : (T.eccent v).toNat = 1 := by omega
  have hv_adj : ∀ x : V, x ≠ v → T.Adj v x := fun x hxv ↦ by
    rw [← dist_eq_one_iff_adj]
    have := hT.connected.pos_dist_of_ne hxv.symm
    have := hecc1 ▸ hT.connected.dist_le_toNat_eccent v x
    omega
  refine hnot (isStar_iff.mpr ⟨v, ?_⟩)
  ext x y
  rw [starGraph_adj]
  refine ⟨fun hxy ↦ ⟨hxy.ne, ?_⟩, fun ⟨hxy, hrv⟩ ↦ ?_⟩
  · by_contra! hne
    have hvx := hv_adj x hne.1
    have hvy := hv_adj y hne.2
    let cyc : T.Walk v v := .cons hvx (.cons hxy (.cons hvy.symm .nil))
    exact hT.isAcyclic cyc (by
      simp [Walk.cons_isCycle_iff, cyc, hvx.ne, hxy.ne, hvy.ne, hvy.ne.symm, hne.1])
  · rcases hrv with rfl | rfl
    · exact hv_adj y hxy.symm
    · exact (hv_adj x hxy).symm

private lemma four_mul_wienerIndex_le_of_not_isStar {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) (hnot : ¬ T.IsStar) :
    4 * T.wienerIndex ≤ (2 * Fintype.card V - 3) * T.totalEccentricity := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hv_bound : ∀ v : V, 2 * T.transmission v ≤
      (2 * Fintype.card V - 3) * (T.eccent v).toNat := by
    intro v
    obtain ⟨w, hvw⟩ := exists_ne v
    let u₀ : V := (hT.uniquePath v w).snd
    have hvu₀ : T.Adj v u₀ := (hT.uniquePath v w).adj_snd (Walk.not_nil_of_ne hvw.symm)
    have hu₀_mem : u₀ ∈ Finset.univ.erase v :=
      Finset.mem_erase.mpr ⟨hvu₀.ne.symm, Finset.mem_univ u₀⟩
    have htr : T.transmission v ≤ 1 + (Fintype.card V - 2) * (T.eccent v).toNat := by
      rw [transmission_def,
        ← Finset.add_sum_erase Finset.univ (fun u ↦ T.dist v u) (Finset.mem_univ v),
        SimpleGraph.dist_self, zero_add,
        ← Finset.add_sum_erase (Finset.univ.erase v) (fun u ↦ T.dist v u) hu₀_mem,
        dist_eq_one_iff_adj.mpr hvu₀]
      have hsum_le : ∑ u ∈ (Finset.univ.erase v).erase u₀, T.dist v u ≤
          ∑ _u ∈ (Finset.univ.erase v).erase u₀, (T.eccent v).toNat :=
        Finset.sum_le_sum fun u _ ↦ hT.connected.dist_le_toNat_eccent v u
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu₀_mem,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hsum_le
      have hcard2 : Fintype.card V - 1 - 1 = Fintype.card V - 2 := by omega
      rw [hcard2] at hsum_le
      omega
    have hecc2 : 2 ≤ (T.eccent v).toNat := two_le_toNat_eccent_of_not_isStar hT hn hnot v
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨Fintype.card V - 3, by omega⟩
    rw [hm] at htr ⊢
    have hs1 : m + 3 - 2 = m + 1 := by omega
    have hs2 : 2 * (m + 3) - 3 = 2 * m + 3 := by omega
    rw [hs1] at htr; rw [hs2]
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hv_bound v
  rw [← Finset.mul_sum, ← T.two_mul_wienerIndex, ← Finset.mul_sum, ← T.totalEccentricity_def]
    at hsum
  omega

/-- For every finite tree `T` on at least `3` vertices,
`4 * T.wienerIndex ≤ (2 * Fintype.card V - 3) * T.totalEccentricity + 1`. -/
theorem IsTree.four_mul_wienerIndex_le_of_three_le_card {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    4 * T.wienerIndex ≤ (2 * Fintype.card V - 3) * T.totalEccentricity + 1 := by
  by_cases hstar : T.IsStar
  · exact (star_four_mul_wienerIndex_eq hstar hn).le
  · exact (four_mul_wienerIndex_le_of_not_isStar hT hn hstar).trans (Nat.le_succ _)

/-- For every finite tree `T` on at least `3` vertices, equality holds in
`4 * T.wienerIndex ≤ (2 * Fintype.card V - 3) * T.totalEccentricity + 1` if and only if `T` is a
star graph (`T.IsStar`). -/
theorem IsTree.four_mul_wienerIndex_eq_iff_of_three_le_card {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    4 * T.wienerIndex = (2 * Fintype.card V - 3) * T.totalEccentricity + 1 ↔ T.IsStar := by
  refine ⟨fun heq ↦ ?_, fun hstar ↦ star_four_mul_wienerIndex_eq hstar hn⟩
  by_contra hnot
  have := four_mul_wienerIndex_le_of_not_isStar hT hn hnot
  omega

/-- Rational form of the sharp star upper bound on the Wiener index of a finite tree on at least
`3` vertices: `(T.wienerIndex : ℚ) ≤ (1 / 4) * (2 * |V| - 3) * T.totalEccentricity + 1 / 4`. -/
theorem IsTree.wienerIndex_le_star_bound_rat {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    (T.wienerIndex : ℚ) ≤
      (1 / 4 : ℚ) * (2 * (Fintype.card V : ℚ) - 3) * (T.totalEccentricity : ℚ) + 1 / 4 := by
  have hnat := IsTree.four_mul_wienerIndex_le_of_three_le_card hT hn
  have hsub : 3 ≤ 2 * Fintype.card V := by omega
  have hrat : ((4 * T.wienerIndex : ℕ) : ℚ) ≤
      (((2 * Fintype.card V - 3) * T.totalEccentricity + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub hsub] at hrat
  linarith

/-- Equality holds in `(T.wienerIndex : ℚ) ≤ (1 / 4) * (2 * |V| - 3) * T.totalEccentricity +
1 / 4` for a finite tree on at least `3` vertices if and only if `T` is a star graph (`T.IsStar`).
-/
theorem IsTree.wienerIndex_eq_star_bound_rat_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    (T.wienerIndex : ℚ) =
        (1 / 4 : ℚ) * (2 * (Fintype.card V : ℚ) - 3) * (T.totalEccentricity : ℚ) + 1 / 4 ↔
      T.IsStar := by
  rw [← IsTree.four_mul_wienerIndex_eq_iff_of_three_le_card hT hn]
  have hsub : 3 ≤ 2 * Fintype.card V := by omega
  refine ⟨fun hrat ↦ ?_, fun hnat ↦ ?_⟩
  · have h4 : ((4 * T.wienerIndex : ℕ) : ℚ) =
        (((2 * Fintype.card V - 3) * T.totalEccentricity + 1 : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hsub]
      linarith
    exact_mod_cast h4
  · have h4 : ((4 * T.wienerIndex : ℕ) : ℚ) =
        (((2 * Fintype.card V - 3) * T.totalEccentricity + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub hsub] at h4
    linarith

/-- Sharp rational star upper bound on the Wiener index of a finite tree for every order
`Fintype.card V ≠ 2`: `(T.wienerIndex : ℚ) ≤ (1 / 4) * (2 * |V| - 3) * T.totalEccentricity +
1 / 4` (holding strictly at `|V| = 1`, failing only at `|V| = 2`). -/
theorem IsTree.wienerIndex_le_star_bound_rat_of_card_ne_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hne : Fintype.card V ≠ 2) :
    (T.wienerIndex : ℚ) ≤
      (1 / 4 : ℚ) * (2 * (Fintype.card V : ℚ) - 3) * (T.totalEccentricity : ℚ) + 1 / 4 := by
  by_cases hn3 : 3 ≤ Fintype.card V
  · exact IsTree.wienerIndex_le_star_bound_rat hT hn3
  · have : Nonempty V := hT.connected.nonempty
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have h1 : Fintype.card V = 1 := by omega
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [wienerIndex_eq_zero_of_subsingleton, totalEccentricity_eq_zero_of_subsingleton, h1]
    norm_num

/-- Boundary counterexample on `Fin 2`: `pathGraph 2` ($P_2 \cong K_{1,1}$) is both a tree and a
star graph, yet `W(P_2) = 1` and `ε(P_2) = 2` violate both the rational star upper bound and its
cleared-denominator `ℕ` form, showing that `|V| ≠ 2` is required. -/
theorem not_tree_star_bound_fin_two :
    (pathGraph 2).IsTree ∧ (pathGraph 2).IsStar ∧
      ¬ (((pathGraph 2).wienerIndex : ℚ) ≤
          (1 / 4 : ℚ) * (2 * (Fintype.card (Fin 2) : ℚ) - 3) *
            ((pathGraph 2).totalEccentricity : ℚ) + 1 / 4) ∧
      ¬ (4 * (pathGraph 2).wienerIndex ≤
          (2 * Fintype.card (Fin 2) - 3) * (pathGraph 2).totalEccentricity + 1) := by
  refine ⟨isTree_pathGraph.mpr (by decide), isStar_iff.mpr ⟨0, ?_⟩, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pathGraph_adj, starGraph_adj]
  · rw [pathGraph_two_eq_top, wienerIndex_top, totalEccentricity_top, Fintype.card_fin]
    norm_num
  · rw [pathGraph_two_eq_top, wienerIndex_top, totalEccentricity_top, Fintype.card_fin]
    decide

/-- Boundary counterexample on `Fin 1`: `⊤ : SimpleGraph (Fin 1)` ($K_1 \cong K_{1,0}$) is both a
tree and a star graph with `W(K_1) = 0` and `ε(K_1) = 0`, yet equality fails in both the rational
star formula and its cleared-denominator `ℤ` form. -/
theorem not_tree_star_bound_eq_fin_one :
    (⊤ : SimpleGraph (Fin 1)).IsTree ∧ (⊤ : SimpleGraph (Fin 1)).IsStar ∧
      ¬ (((⊤ : SimpleGraph (Fin 1)).wienerIndex : ℚ) =
          (1 / 4 : ℚ) * (2 * (Fintype.card (Fin 1) : ℚ) - 3) *
            ((⊤ : SimpleGraph (Fin 1)).totalEccentricity : ℚ) + 1 / 4) ∧
      ¬ ((4 * (⊤ : SimpleGraph (Fin 1)).wienerIndex : ℤ) =
          (2 * (Fintype.card (Fin 1) : ℤ) - 3) *
            ((⊤ : SimpleGraph (Fin 1)).totalEccentricity : ℤ) + 1) := by
  refine ⟨?_, isStar_iff.mpr ⟨0, ?_⟩, ?_, ?_⟩
  · have htop : (⊤ : SimpleGraph (Fin 1)) = pathGraph 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [htop]
    exact isTree_pathGraph.mpr (by decide)
  · ext i j
    fin_cases i; fin_cases j; simp
  · rw [wienerIndex_eq_zero_of_subsingleton, totalEccentricity_eq_zero_of_subsingleton,
      Fintype.card_fin]
    norm_num
  · rw [wienerIndex_eq_zero_of_subsingleton, totalEccentricity_eq_zero_of_subsingleton,
      Fintype.card_fin]
    decide

/-! ### 2. Line-Graph Formula for `W(T) - ε(T)` -/

private noncomputable def rootEdgeEquiv {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (p : V) : {v : V // v ≠ p} ≃ T.edgeSet :=
  Equiv.ofBijective
    (fun v ↦ ⟨s(hT.treeParent p v.1, v.1), T.mem_edgeSet.mpr (hT.adj_treeParent v.2)⟩)
    ⟨by
      rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      have hs : s(hT.treeParent p v₁, v₁) = s(hT.treeParent p v₂, v₂) := Subtype.mk.inj heq
      have hd₁ := (hT.isChild_iff_adj_and_dist_eq.mp (hT.isChild_treeParent hv₁)).2
      have hd₂ := (hT.isChild_iff_adj_and_dist_eq.mp (hT.isChild_treeParent hv₂)).2
      rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨hp₁, hp₂⟩
      · rfl
      · rw [hp₁] at hd₁; rw [← hp₂] at hd₂; omega, by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : T.Adj x y := T.mem_edgeSet.mp he
        rcases (hT.adj_iff_isChild_or_isChild (o := p)).mp hadj with hxy | hyx
        · refine ⟨⟨y, hxy.ne_root⟩, Subtype.ext ?_⟩
          dsimp only; rw [hT.isAncestor_treeParent_of_isChild hxy]
        · refine ⟨⟨x, hyx.ne_root⟩, Subtype.ext ?_⟩
          dsimp only; rw [hT.isAncestor_treeParent_of_isChild hyx, Sym2.eq_swap]⟩

private lemma lineGraph_connected_of_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    [Nonempty T.edgeSet] : T.lineGraph.Connected := by
  refine (connected_iff _).mpr ⟨fun e₁ e₂ ↦ ?_, inferInstance⟩
  rcases eq_or_ne e₁ e₂ with rfl | hne
  · exact Reachable.refl _
  · refine Reachable.of_dist_ne_zero ?_
    rw [hT.connected.dist_lineGraph_eq hne]
    omega

private lemma toNat_eccent_eq_lineGraph_rootEdgeEquiv_add_one {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {p : V} (hp : p ∈ T.center) (v : {v : V // v ≠ p}) :
    (T.eccent v.1).toNat = (T.lineGraph.eccent (rootEdgeEquiv hT p v)).toNat + 1 := by
  let u : V := hT.treeParent p v.1
  have huv : T.Adj u v.1 := hT.adj_treeParent v.2
  have hdist_pv : T.dist p v.1 = T.dist p u + 1 :=
    (hT.isChild_iff_adj_and_dist_eq.mp (hT.isChild_treeParent v.2)).2
  set ev : T.edgeSet := rootEdgeEquiv hT p v
  have hev_val : (ev.1 : Sym2 V) = s(u, v.1) := rfl
  have : Nonempty T.edgeSet := ⟨ev⟩
  have hLconn : T.lineGraph.Connected := lineGraph_connected_of_isTree hT
  have hbr : T.IsBridge s(u, v.1) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  have hbr' : T.IsBridge s(v.1, u) := by rwa [Sym2.eq_swap]
  have hp_br : p ∈ T.bridgeReachSet u v.1 := by
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap u v.1 p with h | h
    · exact h
    · have hd := hbr'.dist_eq_add_one_add_of_adj huv.symm h (T.self_mem_bridgeReachSet u v.1)
      rw [SimpleGraph.dist_self, add_zero] at hd
      omega
  have hpr : (T.eccent p).toNat = (T.radius).toNat := congrArg ENat.toNat hp
  have hr_le_ev : (T.radius).toNat ≤ (T.eccent v.1).toNat :=
    hT.connected.toNat_radius_le_toNat_eccent v.1
  have h_vu_bound : ∀ y ∈ T.bridgeReachSet v.1 u, T.dist v.1 y + 1 ≤ (T.eccent v.1).toNat := by
    intro y hy
    have hd := hbr.dist_eq_add_one_add_of_adj huv hp_br hy
    have hpy : T.dist p y ≤ (T.radius).toNat := hpr ▸ hT.connected.dist_le_toNat_eccent p y
    omega
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := hT.connected.exists_dist_eq_toNat_eccent v.1
    have hw_br : w ∈ T.bridgeReachSet u v.1 :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr' w).mpr fun hw_vu ↦ by
        have := h_vu_bound w hw_vu; omega
    have hvw_eq : T.dist v.1 w = 1 + T.dist u w := by
      have hd := hbr'.dist_eq_add_one_add_of_adj huv.symm (T.self_mem_bridgeReachSet v.1 u) hw_br
      rwa [SimpleGraph.dist_self, zero_add] at hd
    rcases eq_or_ne w u with rfl | hwu
    · rw [SimpleGraph.dist_self, add_zero] at hvw_eq; omega
    · let x : V := hT.treeParent u w
      have hxw : T.Adj x w := hT.adj_treeParent hwu
      have hdist_uw : T.dist u w = T.dist u x + 1 :=
        (hT.isChild_iff_adj_and_dist_eq.mp (hT.isChild_treeParent hwu)).2
      have hx_br : x ∈ T.bridgeReachSet u v.1 :=
        hbr.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath u w)
          (T.self_mem_bridgeReachSet u v.1) hw_br
          ((hT.isAncestor_def u x w).mp (hT.treeParent_isAncestor hwu))
      have hv_not_uv : v.1 ∉ T.bridgeReachSet u v.1 := hbr.notMem_bridgeReachSet
      let e' : T.edgeSet := ⟨s(x, w), T.mem_edgeSet.mpr hxw⟩
      have hne_e : ev ≠ e' := fun heq ↦ by
        have hmem : v.1 ∈ (e'.1 : Sym2 V) := by
          rw [← heq, hev_val]; exact Sym2.mem_mk_right u v.1
        rcases Sym2.mem_iff.mp hmem with hvx | hvw
        · exact hv_not_uv (hvx ▸ hx_br)
        · exact hv_not_uv (hvw ▸ hw_br)
      have hdL := hT.connected.dist_lineGraph_eq hne_e
      let S : Set ℕ := {d : ℕ | ∃ a ∈ (ev.1 : Sym2 V), ∃ b ∈ (e'.1 : Sym2 V), T.dist a b = d}
      have hSne : S.Nonempty :=
        ⟨T.dist u x, u, by rw [hev_val]; exact Sym2.mem_mk_left _ _,
          x, Sym2.mem_mk_left _ _, rfl⟩
      have hux_le : T.dist u x ≤ sInf S := by
        refine le_csInf hSne ?_
        rintro d ⟨a, ha, b, hb, rfl⟩
        rw [hev_val] at ha
        have hb_info : b ∈ T.bridgeReachSet u v.1 ∧ T.dist u x ≤ T.dist u b := by
          rcases Sym2.mem_iff.mp hb with rfl | rfl
          · exact ⟨hx_br, le_rfl⟩
          · exact ⟨hw_br, by omega⟩
        rcases Sym2.mem_iff.mp ha with rfl | rfl
        · exact hb_info.2
        · have hvb := hbr'.dist_eq_add_one_add_of_adj huv.symm
            (T.self_mem_bridgeReachSet v.1 u) hb_info.1
          rw [SimpleGraph.dist_self, zero_add] at hvb
          have := hb_info.2
          omega
      have hev_e' : T.lineGraph.dist ev e' ≤ (T.lineGraph.eccent ev).toNat :=
        hLconn.dist_le_toNat_eccent ev e'
      change T.lineGraph.dist ev e' = 1 + sInf S at hdL
      omega
  · obtain ⟨e', he'⟩ := hLconn.exists_dist_eq_toNat_eccent ev
    rw [← he']
    rcases eq_or_ne ev e' with h_eq | hne_e
    · rw [← h_eq, SimpleGraph.dist_self, zero_add]
      have := h_vu_bound v.1 (T.self_mem_bridgeReachSet v.1 u)
      rwa [SimpleGraph.dist_self, zero_add] at this
    · rcases e' with ⟨e'_val, he'_mem⟩
      induction e'_val using Sym2.ind with
      | _ x y =>
        have he'_adj : T.Adj x y := T.mem_edgeSet.mp he'_mem
        let e' : T.edgeSet := ⟨s(x, y), he'_mem⟩
        have hs_ne : s(x, y) ≠ s(u, v.1) := fun hs ↦ hne_e (Subtype.ext hs.symm)
        have hdL : T.lineGraph.dist ev e' =
            1 + sInf {d : ℕ | ∃ a ∈ s(u, v.1), ∃ b ∈ s(x, y), T.dist a b = d} := by
          simpa [hev_val] using hT.connected.dist_lineGraph_eq hne_e
        change T.lineGraph.dist ev e' + 1 ≤ (T.eccent v.1).toNat
        by_cases hx_uv : x ∈ T.bridgeReachSet u v.1
        · have hy_uv : y ∈ T.bridgeReachSet u v.1 :=
            (he'_adj.mem_bridgeReachSet_iff hs_ne).mp hx_uv
          rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp he'_adj with hxy_c | hyx_c
          · have hdy : T.dist u y = T.dist u x + 1 :=
              (hT.isChild_iff_adj_and_dist_eq.mp hxy_c).2
            have hinf : sInf {d : ℕ | ∃ a ∈ s(u, v.1), ∃ b ∈ s(x, y), T.dist a b = d} ≤
                T.dist u x :=
              Nat.sInf_le ⟨u, Sym2.mem_mk_left _ _, x, Sym2.mem_mk_left _ _, rfl⟩
            have hvy := hbr'.dist_eq_add_one_add_of_adj huv.symm
              (T.self_mem_bridgeReachSet v.1 u) hy_uv
            rw [SimpleGraph.dist_self, zero_add] at hvy
            have hv_ecc := hT.connected.dist_le_toNat_eccent v.1 y
            omega
          · have hdx : T.dist u x = T.dist u y + 1 :=
              (hT.isChild_iff_adj_and_dist_eq.mp hyx_c).2
            have hinf : sInf {d : ℕ | ∃ a ∈ s(u, v.1), ∃ b ∈ s(x, y), T.dist a b = d} ≤
                T.dist u y :=
              Nat.sInf_le ⟨u, Sym2.mem_mk_left _ _, y, Sym2.mem_mk_right _ _, rfl⟩
            have hvx := hbr'.dist_eq_add_one_add_of_adj huv.symm
              (T.self_mem_bridgeReachSet v.1 u) hx_uv
            rw [SimpleGraph.dist_self, zero_add] at hvx
            have hv_ecc := hT.connected.dist_le_toNat_eccent v.1 x
            omega
        · have hy_not_uv : y ∉ T.bridgeReachSet u v.1 := fun hy ↦
            hx_uv ((he'_adj.mem_bridgeReachSet_iff hs_ne).mpr hy)
          have hx_vu : x ∈ T.bridgeReachSet v.1 u :=
            (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr x).mpr hx_uv
          have hy_vu : y ∈ T.bridgeReachSet v.1 u :=
            (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr y).mpr hy_not_uv
          rcases (hT.adj_iff_isChild_or_isChild (o := v.1)).mp he'_adj with hxy_c | hyx_c
          · have hdy : T.dist v.1 y = T.dist v.1 x + 1 :=
              (hT.isChild_iff_adj_and_dist_eq.mp hxy_c).2
            have hinf : sInf {d : ℕ | ∃ a ∈ s(u, v.1), ∃ b ∈ s(x, y), T.dist a b = d} ≤
                T.dist v.1 x :=
              Nat.sInf_le ⟨v.1, Sym2.mem_mk_right _ _, x, Sym2.mem_mk_left _ _, rfl⟩
            have hyb := h_vu_bound y hy_vu
            omega
          · have hdx : T.dist v.1 x = T.dist v.1 y + 1 :=
              (hT.isChild_iff_adj_and_dist_eq.mp hyx_c).2
            have hinf : sInf {d : ℕ | ∃ a ∈ s(u, v.1), ∃ b ∈ s(x, y), T.dist a b = d} ≤
                T.dist v.1 y :=
              Nat.sInf_le ⟨v.1, Sym2.mem_mk_right _ _, y, Sym2.mem_mk_right _ _, rfl⟩
            have hxb := h_vu_bound x hx_vu
            omega

/-- For every finite tree `T`, the total eccentricity of `T` satisfies
`T.totalEccentricity = T.lineGraph.totalEccentricity + Fintype.card V + (T.radius).toNat - 1`. -/
theorem IsTree.totalEccentricity_eq_lineGraph_add {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.totalEccentricity =
      T.lineGraph.totalEccentricity + Fintype.card V + (T.radius).toNat - 1 := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨p, hp, hpr⟩ := hT.connected.exists_mem_center_toNat_eccent_eq
  rw [totalEccentricity_def, totalEccentricity_def,
    ← Finset.add_sum_erase Finset.univ (fun v ↦ (T.eccent v).toNat) (Finset.mem_univ p), hpr]
  have herase : ∑ v ∈ Finset.univ.erase p, (T.eccent v).toNat =
      ∑ v : {v : V // v ≠ p}, (T.eccent v.1).toNat :=
    Finset.sum_subtype (Finset.univ.erase p) (fun _ ↦ by simp) (fun v ↦ (T.eccent v).toNat)
  have hcard1 : ∑ _v : {v : V // v ≠ p}, 1 = Fintype.card V - 1 := by
    rw [← Finset.sum_subtype (Finset.univ.erase p) (fun _ ↦ by simp) (fun _ ↦ 1),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
      smul_eq_mul, mul_one]
  rw [herase]
  simp_rw [toNat_eccent_eq_lineGraph_rootEdgeEquiv_add_one hT hp]
  rw [Finset.sum_add_distrib, hcard1,
    Fintype.sum_equiv (rootEdgeEquiv hT p) _ (fun e ↦ (T.lineGraph.eccent e).toNat) fun _ ↦ rfl]
  have : 1 ≤ Fintype.card V := Fintype.card_pos
  omega

/-- For every finite tree `T` of order `n = Fintype.card V` and radius `r = (T.radius).toNat`,
`W(T) - ε(T) = W(L(T)) - ε(L(T)) + n * (n - 3) / 2 - r + 1` over `ℤ`. -/
theorem IsTree.wienerIndex_sub_totalEccentricity_eq_lineGraph {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    (T.wienerIndex : ℤ) - T.totalEccentricity =
      (T.lineGraph.wienerIndex : ℤ) - T.lineGraph.totalEccentricity +
        ((Fintype.card V : ℤ) * (Fintype.card V - 3)) / 2 - (T.radius).toNat + 1 := by
  have : Nonempty V := hT.connected.nonempty
  have hw := hT.wienerIndex_eq_wienerIndex_lineGraph_add_choose
  have he := IsTree.totalEccentricity_eq_lineGraph_add hT
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hchoose_mul : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  have hchoose_int : (((Fintype.card V).choose 2 : ℕ) : ℤ) - (Fintype.card V : ℤ) =
      ((Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 3)) / 2 := by
    have h2 : (2 : ℤ) * ((((Fintype.card V).choose 2 : ℕ) : ℤ) - (Fintype.card V : ℤ)) =
        (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 3) := by
      have hc : (2 : ℤ) * (((Fintype.card V).choose 2 : ℕ) : ℤ) =
          (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) := by
        have := congrArg (Nat.cast (R := ℤ)) hchoose_mul
        push_cast [Nat.cast_sub hn_pos] at this
        exact this
      linarith
    rw [← h2, Int.mul_ediv_cancel_left _ (by decide)]
  omega

/-- Rational form of the line-graph formula for `W(T) - ε(T)` on a finite tree `T` of order
`n = Fintype.card V` and radius `r = (T.radius).toNat`. -/
theorem IsTree.wienerIndex_sub_totalEccentricity_eq_lineGraph_rat {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    (T.wienerIndex : ℚ) - (T.totalEccentricity : ℚ) =
      (T.lineGraph.wienerIndex : ℚ) - (T.lineGraph.totalEccentricity : ℚ) +
        (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 3) / 2 - ((T.radius).toNat : ℚ) + 1 := by
  have : Nonempty V := hT.connected.nonempty
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hw := hT.wienerIndex_eq_wienerIndex_lineGraph_add_choose
  have he := IsTree.totalEccentricity_eq_lineGraph_add hT
  have hw_q : (T.wienerIndex : ℚ) =
      (T.lineGraph.wienerIndex : ℚ) + ((Fintype.card V).choose 2 : ℚ) := by exact_mod_cast hw
  have he_add : T.totalEccentricity + 1 =
      T.lineGraph.totalEccentricity + Fintype.card V + (T.radius).toNat := by omega
  have he_q : (T.totalEccentricity : ℚ) + 1 =
      (T.lineGraph.totalEccentricity : ℚ) + (Fintype.card V : ℚ) + ((T.radius).toNat : ℚ) := by
    exact_mod_cast he_add
  have hchoose_mul : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  have hchoose_q : 2 * ((Fintype.card V).choose 2 : ℚ) =
      (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) := by
    have := congrArg (Nat.cast (R := ℚ)) hchoose_mul
    push_cast [Nat.cast_sub hn_pos] at this
    exact this
  have hring : (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) - 2 * (Fintype.card V : ℚ) =
      (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 3) := by ring
  linarith

/-! ### 3. Lower Bound on `ε(T)` in Terms of Radius and Path Characterization -/

private lemma exists_subpath_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (_hp : p.IsPath) (i j : ℕ),
      i ≤ j → j ≤ p.length →
      ∃ q : G.Walk (p.getVert i) (p.getVert j),
        q.IsPath ∧ q.length = j - i ∧ ∀ z ∈ q.support, z ∈ p.support
  | _, _, p, _, 0, 0, _, _ =>
    ⟨.nil, Walk.IsPath.nil, rfl, fun z hz ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hz
      rw [hz, Walk.getVert_zero]
      exact p.start_mem_support⟩
  | _, _, .nil, _, _, _ + 1, _, hj => by simp at hj
  | a, _, .cons hadj r, hp, 0, j + 1, _, hj => by
    rw [Walk.length_cons] at hj
    have hp' := hp; rw [Walk.cons_isPath_iff] at hp'
    obtain ⟨hr_path, ha_not⟩ := hp'
    obtain ⟨q, hq_path, hq_len, hq_sub⟩ :=
      exists_subpath_getVert r hr_path 0 j (Nat.zero_le j) (by omega)
    let q₀ := q.copy (Walk.getVert_zero r) (r.getVert_cons_succ hadj).symm
    have hq₀_path : q₀.IsPath := (Walk.isPath_copy _ _ _).mpr hq_path
    have hq₀_sub : ∀ z ∈ q₀.support, z ∈ r.support := fun z hz ↦ by
      rw [Walk.support_copy] at hz; exact hq_sub z hz
    let q₁ := (Walk.cons hadj q₀).copy (Walk.getVert_zero (Walk.cons hadj r)).symm rfl
    refine ⟨q₁, (Walk.isPath_copy _ _ _).mpr ?_, ?_, fun z hz ↦ ?_⟩
    · rw [Walk.cons_isPath_iff]
      exact ⟨hq₀_path, fun ha ↦ ha_not (hq₀_sub a ha)⟩
    · rw [Walk.length_copy, Walk.length_cons, Walk.length_copy, hq_len]; omega
    · rw [Walk.support_copy, Walk.support_cons, List.mem_cons] at hz
      simp only [Walk.support_cons, List.mem_cons]
      exact hz.imp id (hq₀_sub z)
  | _, _, .cons hadj r, hp, i + 1, j + 1, hij, hj => by
    rw [Walk.length_cons] at hj
    have hp' := hp; rw [Walk.cons_isPath_iff] at hp'
    obtain ⟨q, hq_path, hq_len, hq_sub⟩ :=
      exists_subpath_getVert r hp'.1 i j (by omega) (by omega)
    let q₁ := q.copy (r.getVert_cons_succ hadj).symm (r.getVert_cons_succ hadj).symm
    refine ⟨q₁, (Walk.isPath_copy _ _ _).mpr hq_path, ?_, fun z hz ↦ ?_⟩
    · rw [Walk.length_copy, hq_len]; omega
    · rw [Walk.support_copy] at hz
      simp only [Walk.support_cons, List.mem_cons]
      exact Or.inr (hq_sub z hz)

private lemma dist_getVert_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u w : V) {t : ℕ} (ht : t ≤ T.dist u w) :
    T.dist u ((hT.uniquePath u w).getVert t) = t ∧
      (hT.uniquePath u w).getVert t ∈ (hT.uniquePath u w).support := by
  have ht' : t ≤ (hT.uniquePath u w).length := by rwa [hT.uniquePath_length_eq_dist]
  obtain ⟨q, hq_path, hq_len, hq_sub⟩ :=
    exists_subpath_getVert (hT.uniquePath u w) (hT.uniquePath_isPath u w) 0 t (Nat.zero_le t) ht'
  let q' : T.Walk u ((hT.uniquePath u w).getVert t) :=
    q.copy (Walk.getVert_zero _) rfl
  have hq'_eq : q' = hT.uniquePath u ((hT.uniquePath u w).getVert t) :=
    hT.uniquePath_eq_of_isPath ((Walk.isPath_copy _ _ _).mpr hq_path)
  refine ⟨?_, hq_sub _ q.end_mem_support⟩
  rw [← hT.uniquePath_length_eq_dist, ← hq'_eq, Walk.length_copy, hq_len, Nat.sub_zero]

private lemma nonempty_iso_pathGraph_of_spanning_path {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {a b : V} (p : T.Walk a b) (hp : p.IsPath)
    (hlen : p.length + 1 = Fintype.card V) :
    Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  let f : Fin (p.length + 1) → V := fun i ↦ p.getVert i.val
  have hf_inj : Function.Injective f := by
    intro i j hij
    wlog hle : i.val ≤ j.val generalizing i j
    · exact (this hij.symm (by omega)).symm
    obtain ⟨q, hq_path, hq_len, _⟩ := exists_subpath_getVert p hp i.val j.val hle (by omega)
    have hq_eq : q = hT.uniquePath (f i) (f j) := hT.uniquePath_eq_of_isPath hq_path
    have hd0 : T.dist (f i) (f j) = 0 := by rw [hij, SimpleGraph.dist_self]
    have : q.length = 0 := by rw [hq_eq, hT.uniquePath_length_eq_dist, hd0]
    exact Fin.ext (by omega)
  have hcard_eq : Fintype.card (Fin (p.length + 1)) = Fintype.card V := by
    rw [Fintype.card_fin, hlen]
  let eqv : Fin (p.length + 1) ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩)
  have iso_len : pathGraph (p.length + 1) ≃g T :=
    { toEquiv := eqv
      map_rel_iff' := fun {i j} ↦ by
        change T.Adj (f i) (f j) ↔ (pathGraph (p.length + 1)).Adj i j
        rw [pathGraph_adj]
        refine ⟨fun hadj ↦ ?_, fun hstep ↦ ?_⟩
        · rcases le_total i.val j.val with hle | hle
          · obtain ⟨q, hq_path, hq_len, _⟩ :=
              exists_subpath_getVert p hp i.val j.val hle (by omega)
            have : q.length = 1 := by
              rw [hT.uniquePath_eq_of_isPath hq_path, hT.uniquePath_length_eq_dist,
                dist_eq_one_iff_adj.mpr hadj]
            omega
          · obtain ⟨q, hq_path, hq_len, _⟩ :=
              exists_subpath_getVert p hp j.val i.val hle (by omega)
            have : q.length = 1 := by
              rw [hT.uniquePath_eq_of_isPath hq_path, hT.uniquePath_length_eq_dist,
                dist_eq_one_iff_adj.mpr hadj.symm]
            omega
        · rcases hstep with hij | hji
          · change T.Adj (p.getVert i.val) (p.getVert j.val)
            rw [← hij]; exact p.adj_getVert_succ (by omega)
          · change T.Adj (p.getVert i.val) (p.getVert j.val)
            rw [← hji]; exact (p.adj_getVert_succ (by omega)).symm }
  exact ⟨hlen ▸ iso_len.symm⟩

private lemma sum_Icc_two_mul (r : ℕ) : ∑ t ∈ Finset.Icc 1 r, 2 * t = r * (r + 1) := by
  induction r with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

private lemma transmission_eq_sum_layers {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {p : V} (hp : p ∈ T.center) :
    T.transmission p =
      ∑ t ∈ Finset.Icc 1 (T.radius).toNat,
        (Finset.univ.filter fun v : V ↦ T.dist p v = t).card * t := by
  have hpr : (T.eccent p).toNat = (T.radius).toNat := congrArg ENat.toNat hp
  rw [transmission_def]
  have hmaps : ∀ v ∈ (Finset.univ : Finset V),
      T.dist p v ∈ Finset.range ((T.radius).toNat + 1) := fun v _ ↦ by
    rw [Finset.mem_range]; have := hpr ▸ hT.connected.dist_le_toNat_eccent p v; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hcongr : ∀ t ∈ Finset.range ((T.radius).toNat + 1),
      (∑ v ∈ Finset.univ with T.dist p v = t, T.dist p v) =
        (Finset.univ.filter fun v : V ↦ T.dist p v = t).card * t := fun t _ ↦ by
    rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2, Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl hcongr, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [mul_zero, zero_add]; rfl

private lemma card_eq_one_add_sum_layers {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {p : V} (hp : p ∈ T.center) :
    Fintype.card V =
      1 + ∑ t ∈ Finset.Icc 1 (T.radius).toNat,
        (Finset.univ.filter fun v : V ↦ T.dist p v = t).card := by
  have hpr : (T.eccent p).toNat = (T.radius).toNat := congrArg ENat.toNat hp
  have hmaps : ∀ v ∈ (Finset.univ : Finset V),
      T.dist p v ∈ Finset.range ((T.radius).toNat + 1) := fun v _ ↦ by
    rw [Finset.mem_range]; have := hpr ▸ hT.connected.dist_le_toNat_eccent p v; omega
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ] at hcard
  rw [hcard, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have h0 : (Finset.univ.filter fun v : V ↦ T.dist p v = 0) = {p} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h0 ↦ by by_contra hne; have := hT.connected.pos_dist_of_ne (Ne.symm hne); omega,
      fun hv ↦ hv ▸ SimpleGraph.dist_self⟩
  rw [h0, Finset.card_singleton]; rfl

private lemma exists_antipodal_pair_of_center_singleton {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {p : V} (hp : T.center = {p})
    (hr : 1 ≤ (T.radius).toNat) :
    ∃ c₁ w₁ w₂ : V, T.Adj p c₁ ∧
      w₁ ∈ T.bridgeReachSet c₁ p ∧ T.dist c₁ w₁ = (T.radius).toNat - 1 ∧
      w₂ ∈ T.bridgeReachSet p c₁ ∧ T.dist p w₂ = (T.radius).toNat := by
  have hp_mem : p ∈ T.center := by simp [hp]
  have hpr : (T.eccent p).toNat = (T.radius).toNat := congrArg ENat.toNat hp_mem
  obtain ⟨w₁, hw₁⟩ := hT.connected.exists_dist_eq_toNat_eccent p
  rw [hpr] at hw₁
  have hpw₁_ne : p ≠ w₁ := fun h ↦ by subst h; rw [SimpleGraph.dist_self] at hw₁; omega
  let c₁ : V := (hT.uniquePath p w₁).snd
  have hpc₁ : T.Adj p c₁ := (hT.uniquePath p w₁).adj_snd (Walk.not_nil_of_ne hpw₁_ne)
  have hc₁_mem : c₁ ∈ (hT.uniquePath p w₁).support := by
    cases hq : hT.uniquePath p w₁ with
    | nil => exact (hpw₁_ne rfl).elim
    | cons _ _ => simp [c₁, hq]
  have hc₁w₁_dist : T.dist c₁ w₁ = (T.radius).toNat - 1 := by
    have hsplit := hT.dist_add_dist_eq_of_mem_uniquePath_support hc₁_mem
    rw [dist_eq_one_iff_adj.mpr hpc₁, hw₁] at hsplit; omega
  have hbr : T.IsBridge s(p, c₁) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hpc₁
  have hbr' : T.IsBridge s(c₁, p) := by rwa [Sym2.eq_swap]
  have hw₁_br : w₁ ∈ T.bridgeReachSet c₁ p := by
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap p c₁ w₁ with h | h
    · have hd := hbr.dist_eq_add_one_add_of_adj hpc₁ h (T.self_mem_bridgeReachSet c₁ p)
      rw [SimpleGraph.dist_self, add_zero, T.dist_comm (u := w₁) (v := c₁),
        T.dist_comm (u := w₁) (v := p)] at hd
      omega
    · exact h
  have hex_w₂ : ∃ w₂ ∈ T.bridgeReachSet p c₁, T.dist p w₂ = (T.radius).toNat := by
    by_contra! hall
    have hc₁_le : ∀ z : V, T.dist c₁ z ≤ (T.radius).toNat := fun z ↦ by
      have hpz_le : T.dist p z ≤ (T.radius).toNat :=
        hpr ▸ hT.connected.dist_le_toNat_eccent p z
      rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap p c₁ z with hz | hz
      · have hd := hbr'.dist_eq_add_one_add_of_adj hpc₁.symm
          (T.self_mem_bridgeReachSet c₁ p) hz
        rw [SimpleGraph.dist_self, zero_add] at hd; have := hall z hz; omega
      · have hd := hbr.dist_eq_add_one_add_of_adj hpc₁ (T.self_mem_bridgeReachSet p c₁) hz
        rw [SimpleGraph.dist_self, zero_add] at hd; omega
    obtain ⟨z₀, hz₀⟩ := hT.connected.exists_dist_eq_toNat_eccent c₁
    have hc₁_ecc_le : (T.eccent c₁).toNat ≤ (T.radius).toNat := hz₀ ▸ hc₁_le z₀
    have hc₁_ecc_ge := hT.connected.toNat_radius_le_toNat_eccent c₁
    have hc₁_center : c₁ ∈ T.center := by
      change T.eccent c₁ = T.radius
      rw [← hT.connected.coe_toNat_eccent c₁, ← hT.connected.coe_toNat_radius]
      exact congrArg Nat.cast (by omega)
    rw [hp, Set.mem_singleton_iff] at hc₁_center
    exact hpc₁.ne hc₁_center.symm
  obtain ⟨w₂, hw₂_br, hw₂_dist⟩ := hex_w₂
  exact ⟨c₁, w₁, w₂, hpc₁, hw₁_br, hc₁w₁_dist, hw₂_br, hw₂_dist⟩

private lemma two_le_card_layer_of_center_singleton {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {p : V} (hp : T.center = {p})
    {t : ℕ} (ht : t ∈ Finset.Icc 1 (T.radius).toNat) :
    2 ≤ (Finset.univ.filter fun v : V ↦ T.dist p v = t).card := by
  classical
  rw [Finset.mem_Icc] at ht
  obtain ⟨c₁, w₁, w₂, hpc₁, hw₁_br, hc₁w₁, hw₂_br, hw₂⟩ :=
    exists_antipodal_pair_of_center_singleton hT hp (by omega)
  have hbr : T.IsBridge s(p, c₁) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hpc₁
  have hbr' : T.IsBridge s(c₁, p) := by rwa [Sym2.eq_swap]
  obtain ⟨hx₁_d, hx₁_mem⟩ := dist_getVert_uniquePath hT c₁ w₁ (t := t - 1) (by omega)
  let x₁ : V := (hT.uniquePath c₁ w₁).getVert (t - 1)
  have hx₁_br : x₁ ∈ T.bridgeReachSet c₁ p :=
    hbr'.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath c₁ w₁)
      (T.self_mem_bridgeReachSet c₁ p) hw₁_br hx₁_mem
  have hx₁_p : T.dist p x₁ = t := by
    have hd := hbr.dist_eq_add_one_add_of_adj hpc₁ (T.self_mem_bridgeReachSet p c₁) hx₁_br
    rw [SimpleGraph.dist_self, zero_add] at hd
    change T.dist c₁ x₁ = t - 1 at hx₁_d; omega
  obtain ⟨hx₂_d, hx₂_mem⟩ := dist_getVert_uniquePath hT p w₂ (t := t) (by omega)
  let x₂ : V := (hT.uniquePath p w₂).getVert t
  have hx₂_br : x₂ ∈ T.bridgeReachSet p c₁ :=
    hbr.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath p w₂)
      (T.self_mem_bridgeReachSet p c₁) hw₂_br hx₂_mem
  have hx_ne : x₁ ≠ x₂ := fun heq ↦
    Set.disjoint_left.mp hbr.disjoint_bridgeReachSet hx₂_br (heq ▸ hx₁_br)
  have hsub : ({x₁, x₂} : Finset V) ⊆ Finset.univ.filter (fun v : V ↦ T.dist p v = t) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl
    · exact hx₁_p
    · exact hx₂_d
  simpa [Finset.card_pair hx_ne] using Finset.card_le_card hsub

/-- For every finite tree `T` with singleton center `{p}`,
`(T.radius).toNat * (Fintype.card V + (T.radius).toNat + 1) ≤ T.totalEccentricity`. -/
theorem IsTree.totalEccentricity_ge_of_center_singleton {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {p : V} (hp : T.center = {p}) :
    (T.radius).toNat * (Fintype.card V + (T.radius).toNat + 1) ≤ T.totalEccentricity := by
  have hp_mem : p ∈ T.center := by simp [hp]
  rw [hT.totalEccentricity_eq_transmission_center hp]
  have htr_ge : (T.radius).toNat * ((T.radius).toNat + 1) ≤ T.transmission p := by
    rw [← sum_Icc_two_mul, transmission_eq_sum_layers hT hp_mem]
    exact Finset.sum_le_sum fun t ht ↦
      Nat.mul_le_mul_right t (two_le_card_layer_of_center_singleton hT hp ht)
  have hident : (T.radius).toNat * (Fintype.card V + (T.radius).toNat + 1) =
      (T.radius).toNat * ((T.radius).toNat + 1) + Fintype.card V * (T.radius).toNat := by ring
  omega

private lemma isPath_append_bridge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {p q w₁ w₂ : V} (hadj : T.Adj p q)
    (hw₁ : w₁ ∈ T.bridgeReachSet p q) (hw₂ : w₂ ∈ T.bridgeReachSet q p) :
    ((hT.uniquePath w₁ p).append (.cons hadj (hT.uniquePath q w₂))).IsPath := by
  have hbr : T.IsBridge s(p, q) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  have hbr' : T.IsBridge s(q, p) := by rwa [Sym2.eq_swap]
  have hp₁ := hT.uniquePath_isPath w₁ p
  have hp₂ := hT.uniquePath_isPath q w₂
  rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons]
  refine List.Nodup.append hp₁.support_nodup hp₂.support_nodup fun z hz₁ hz₂ ↦ ?_
  exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet
    (hbr.mem_bridgeReachSet_of_mem_support_of_isPath hp₁ hw₁ (T.self_mem_bridgeReachSet p q) hz₁)
    (hbr'.mem_bridgeReachSet_of_mem_support_of_isPath hp₂ (T.self_mem_bridgeReachSet q p) hw₂ hz₂)

private lemma image_center {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : e '' G.center = H.center := by
  ext w
  simp only [Set.mem_image]
  refine ⟨fun ⟨v, hv, hvw⟩ ↦ ?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
  · subst hvw; change H.eccent (e v) = H.radius; rwa [e.eccent_eq, e.radius_eq]
  · change G.eccent (e.symm w) = G.radius
    rwa [← e.eccent_eq (e.symm w), e.apply_symm_apply, ← e.radius_eq]

private lemma sum_max_odd (r : ℕ) :
    ∑ k ∈ Finset.range (2 * r + 1), max k (2 * r - k) = r * (3 * r + 2) := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hlen : 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 := by omega
    rw [hlen, Finset.sum_range_succ', Finset.sum_range_succ]
    have hmid : ∀ j ∈ Finset.range (2 * m + 1),
        max (j + 1) (2 * (m + 1) - (j + 1)) = max j (2 * m - j) + 1 := fun j hj ↦ by
      rw [Finset.mem_range] at hj; omega
    rw [Finset.sum_congr rfl hmid, Finset.sum_add_distrib, ih, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one]
    have h0 : max 0 (2 * (m + 1) - 0) = 2 * m + 2 := by omega
    have htop : max (2 * m + 1 + 1) (2 * (m + 1) - (2 * m + 1 + 1)) = 2 * m + 2 := by omega
    rw [h0, htop]; ring

private lemma two_mul_sum_max_even (r : ℕ) :
    2 * ∑ k ∈ Finset.range (2 * r), max k (2 * r - 1 - k) + 2 * r = 6 * r ^ 2 := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hlen : Finset.range (2 * (m + 1)) = Finset.range ((2 * m + 1) + 1) :=
      congrArg Finset.range (by omega)
    rw [hlen, Finset.sum_range_succ', Finset.sum_range_succ]
    have hmid : ∀ j ∈ Finset.range (2 * m),
        max (j + 1) (2 * (m + 1) - 1 - (j + 1)) = max j (2 * m - 1 - j) + 1 := fun j hj ↦ by
      rw [Finset.mem_range] at hj; omega
    rw [Finset.sum_congr rfl hmid, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
    have h0 : max 0 (2 * (m + 1) - 1 - 0) = 2 * m + 1 := by omega
    have htop : max (2 * m + 1) (2 * (m + 1) - 1 - (2 * m + 1)) = 2 * m + 1 := by omega
    rw [h0, htop]
    linarith

private lemma pathGraph_center_singleton_totalEccentricity {n : ℕ} {c : Fin n}
    (hc : (pathGraph n).center = {c}) :
    (pathGraph n).totalEccentricity =
      (pathGraph n).radius.toNat * (n + (pathGraph n).radius.toNat + 1) := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 c
  have hrad : (pathGraph n).radius = ↑(n / 2) := radius_pathGraph hn1
  have hr : (pathGraph n).radius.toNat = n / 2 := toNat_radius_pathGraph hn1
  have hodd : n % 2 = 1 := by
    by_contra hmod
    let i₁ : Fin n := ⟨n / 2 - 1, by omega⟩
    let i₂ : Fin n := ⟨n / 2, by omega⟩
    have hi₁ : i₁ ∈ (pathGraph n).center := by
      change (pathGraph n).eccent i₁ = (pathGraph n).radius
      rw [eccent_pathGraph, hrad]; congr 1; dsimp [i₁]; omega
    have hi₂ : i₂ ∈ (pathGraph n).center := by
      change (pathGraph n).eccent i₂ = (pathGraph n).radius
      rw [eccent_pathGraph, hrad]; congr 1; dsimp [i₂]; omega
    rw [hc, Set.mem_singleton_iff] at hi₁ hi₂
    have hval := congrArg Fin.val (hi₁.trans hi₂.symm)
    dsimp [i₁, i₂] at hval; omega
  obtain ⟨r, hn_eq⟩ : ∃ r, n = 2 * r + 1 := ⟨n / 2, by omega⟩
  have hr' : (pathGraph n).radius.toNat = r := by rw [hr]; omega
  rw [totalEccentricity_pathGraph, Fin.sum_univ_eq_sum_range (fun k ↦ max k (n - 1 - k)),
    hr', hn_eq]
  have hsub : 2 * r + 1 - 1 = 2 * r := by omega
  simp_rw [hsub]
  rw [sum_max_odd r]; ring

/-- For every finite tree `T` with singleton center `{p}`, equality
`T.totalEccentricity = (T.radius).toNat * (Fintype.card V + (T.radius).toNat + 1)` holds if and
only if `T` is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem IsTree.totalEccentricity_eq_of_center_singleton_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {p : V} (hp : T.center = {p}) :
    T.totalEccentricity = (T.radius).toNat * (Fintype.card V + (T.radius).toNat + 1) ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hp_mem : p ∈ T.center := by simp [hp]
    rw [hT.totalEccentricity_eq_transmission_center hp] at heq
    have htr_eq : T.transmission p = (T.radius).toNat * ((T.radius).toNat + 1) := by
      have hident : (T.radius).toNat * (Fintype.card V + (T.radius).toNat + 1) =
          (T.radius).toNat * ((T.radius).toNat + 1) + Fintype.card V * (T.radius).toNat := by ring
      omega
    have hlayer_eq : ∀ t ∈ Finset.Icc 1 (T.radius).toNat,
        (Finset.univ.filter fun v : V ↦ T.dist p v = t).card = 2 := by
      have hsum_eq : ∑ t ∈ Finset.Icc 1 (T.radius).toNat, 2 * t =
          ∑ t ∈ Finset.Icc 1 (T.radius).toNat,
            (Finset.univ.filter fun v : V ↦ T.dist p v = t).card * t := by
        rw [sum_Icc_two_mul, ← transmission_eq_sum_layers hT hp_mem, htr_eq]
      have hall := (Finset.sum_eq_sum_iff_of_le fun t ht ↦
        Nat.mul_le_mul_right t (two_le_card_layer_of_center_singleton hT hp ht)).mp hsum_eq
      intro t ht
      exact Nat.eq_of_mul_eq_mul_right (by have := (Finset.mem_Icc.mp ht).1; omega) (hall t ht).symm
    have hcard_V : Fintype.card V = 2 * (T.radius).toNat + 1 := by
      rw [card_eq_one_add_sum_layers hT hp_mem, Finset.sum_congr rfl hlayer_eq,
        Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      omega
    rcases Nat.eq_zero_or_pos (T.radius).toNat with hr0 | hr_pos
    · rw [hr0] at hcard_V
      exact nonempty_iso_pathGraph_of_spanning_path hT (Walk.nil (u := p)) Walk.IsPath.nil
        (by simp [hcard_V])
    · obtain ⟨c₁, w₁, w₂, hpc₁, hw₁_br, hc₁w₁, hw₂_br, hw₂⟩ :=
        exists_antipodal_pair_of_center_singleton hT hp hr_pos
      let P : T.Walk w₂ w₁ := (hT.uniquePath w₂ p).append (.cons hpc₁ (hT.uniquePath c₁ w₁))
      refine nonempty_iso_pathGraph_of_spanning_path hT P
        (isPath_append_bridge hT hpc₁ hw₂_br hw₁_br) ?_
      simp only [P, Walk.length_append, Walk.length_cons, hT.uniquePath_length_eq_dist,
        T.dist_comm (u := w₂) (v := p), hw₂, hc₁w₁]
      omega
  · have hc_img : (pathGraph (Fintype.card V)).center = {e p} := by
      rw [← image_center e, hp, Set.image_singleton]
    rw [e.totalEccentricity_eq, ← e.toNat_radius_eq]
    exact pathGraph_center_singleton_totalEccentricity hc_img

private lemma exists_antipodal_pair_of_center_pair {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {p q : V} (hadj : T.Adj p q) (hpq : T.center = {p, q}) :
    1 ≤ (T.radius).toNat ∧
      (∃ wp ∈ T.bridgeReachSet p q, T.dist p wp = (T.radius).toNat - 1) ∧
      (∃ wq ∈ T.bridgeReachSet q p,
        T.dist q wq = (T.radius).toNat - 1 ∧ T.dist p wq = (T.radius).toNat) := by
  have hp_mem : p ∈ T.center := by simp [hpq]
  have hq_mem : q ∈ T.center := by simp [hpq]
  have hpr : (T.eccent p).toNat = (T.radius).toNat := congrArg ENat.toNat hp_mem
  have hqr : (T.eccent q).toNat = (T.radius).toNat := congrArg ENat.toNat hq_mem
  have hr1 : 1 ≤ (T.radius).toNat := by
    rw [← hpr]; exact (dist_eq_one_iff_adj.mpr hadj) ▸ hT.connected.dist_le_toNat_eccent p q
  have hbr : T.IsBridge s(p, q) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  have hbr' : T.IsBridge s(q, p) := by rwa [Sym2.eq_swap]
  obtain ⟨wp, hwp⟩ := hT.connected.exists_dist_eq_toNat_eccent q
  rw [hqr] at hwp
  have hwp_br : wp ∈ T.bridgeReachSet p q := by
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap p q wp with h | h
    · exact h
    · have hd := hbr.dist_eq_add_one_add_of_adj hadj (T.self_mem_bridgeReachSet p q) h
      rw [SimpleGraph.dist_self, zero_add] at hd
      have := hpr ▸ hT.connected.dist_le_toNat_eccent p wp; omega
  have hp_wp : T.dist p wp = (T.radius).toNat - 1 := by
    have hd := hbr'.dist_eq_add_one_add_of_adj hadj.symm (T.self_mem_bridgeReachSet q p) hwp_br
    rw [SimpleGraph.dist_self, zero_add] at hd; omega
  obtain ⟨wq, hwq⟩ := hT.connected.exists_dist_eq_toNat_eccent p
  rw [hpr] at hwq
  have hwq_br : wq ∈ T.bridgeReachSet q p := by
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap p q wq with h | h
    · have hd := hbr'.dist_eq_add_one_add_of_adj hadj.symm (T.self_mem_bridgeReachSet q p) h
      rw [SimpleGraph.dist_self, zero_add] at hd
      have := hqr ▸ hT.connected.dist_le_toNat_eccent q wq; omega
    · exact h
  have hq_wq : T.dist q wq = (T.radius).toNat - 1 := by
    have hd := hbr.dist_eq_add_one_add_of_adj hadj (T.self_mem_bridgeReachSet p q) hwq_br
    rw [SimpleGraph.dist_self, zero_add] at hd; omega
  exact ⟨hr1, ⟨wp, hwp_br, hp_wp⟩, ⟨wq, hwq_br, hq_wq, hwq⟩⟩

private lemma layer_bounds_of_center_pair {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {p q : V} (hadj : T.Adj p q) (hpq : T.center = {p, q}) :
    (∀ t ∈ Finset.Icc 1 ((T.radius).toNat - 1),
      2 ≤ (Finset.univ.filter fun v : V ↦ T.dist p v = t).card) ∧
      1 ≤ (Finset.univ.filter fun v : V ↦ T.dist p v = (T.radius).toNat).card := by
  classical
  obtain ⟨hr1, ⟨wp, hwp_br, hp_wp⟩, ⟨wq, hwq_br, hq_wq, hp_wq⟩⟩ :=
    exists_antipodal_pair_of_center_pair hT hadj hpq
  have hbr : T.IsBridge s(p, q) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  have hbr' : T.IsBridge s(q, p) := by rwa [Sym2.eq_swap]
  refine ⟨fun t ht ↦ ?_, Finset.card_pos.mpr ⟨wq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_wq⟩⟩⟩
  rw [Finset.mem_Icc] at ht
  obtain ⟨hx₁_d, hx₁_mem⟩ := dist_getVert_uniquePath hT p wp (t := t) (by omega)
  let x₁ : V := (hT.uniquePath p wp).getVert t
  have hx₁_br : x₁ ∈ T.bridgeReachSet p q :=
    hbr.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath p wp)
      (T.self_mem_bridgeReachSet p q) hwp_br hx₁_mem
  obtain ⟨hx₂_d, hx₂_mem⟩ := dist_getVert_uniquePath hT q wq (t := t - 1) (by omega)
  let x₂ : V := (hT.uniquePath q wq).getVert (t - 1)
  have hx₂_br : x₂ ∈ T.bridgeReachSet q p :=
    hbr'.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath q wq)
      (T.self_mem_bridgeReachSet q p) hwq_br hx₂_mem
  have hx₂_p : T.dist p x₂ = t := by
    have hd := hbr.dist_eq_add_one_add_of_adj hadj (T.self_mem_bridgeReachSet p q) hx₂_br
    rw [SimpleGraph.dist_self, zero_add] at hd
    change T.dist q x₂ = t - 1 at hx₂_d; omega
  have hx_ne : x₁ ≠ x₂ := fun heq ↦
    Set.disjoint_left.mp hbr.disjoint_bridgeReachSet hx₁_br (heq ▸ hx₂_br)
  have hsub : ({x₁, x₂} : Finset V) ⊆ Finset.univ.filter (fun v : V ↦ T.dist p v = t) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz with rfl | rfl
    · exact hx₁_d
    · exact hx₂_p
  simpa [Finset.card_pair hx_ne] using Finset.card_le_card hsub

private lemma sq_radius_le_transmission_of_center_pair {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {p q : V} (hadj : T.Adj p q) (hpq : T.center = {p, q}) :
    (T.radius).toNat ^ 2 ≤ T.transmission p := by
  have hp_mem : p ∈ T.center := by simp [hpq]
  obtain ⟨hr1, _, _⟩ := exists_antipodal_pair_of_center_pair hT hadj hpq
  obtain ⟨hmid, htop⟩ := layer_bounds_of_center_pair hT hadj hpq
  rw [transmission_eq_sum_layers hT hp_mem]
  obtain ⟨m, hm⟩ : ∃ m, (T.radius).toNat = m + 1 := ⟨(T.radius).toNat - 1, by omega⟩
  rw [hm, Finset.sum_Icc_succ_top (by omega)]
  have hsum_ge : m * (m + 1) ≤
      ∑ t ∈ Finset.Icc 1 m, (Finset.univ.filter fun v : V ↦ T.dist p v = t).card * t := by
    rw [← sum_Icc_two_mul]
    exact Finset.sum_le_sum fun t ht ↦ Nat.mul_le_mul_right t (hmid t (by simpa [hm] using ht))
  have htop_ge : 1 * (m + 1) ≤
      (Finset.univ.filter fun v : V ↦ T.dist p v = m + 1).card * (m + 1) :=
    Nat.mul_le_mul_right (m + 1) (hm ▸ htop)
  nlinarith

/-- For every finite tree `T` with adjacent two-vertex center `{p, q}`,
`2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) - Fintype.card V ≤
2 * T.totalEccentricity`. -/
theorem IsTree.two_mul_totalEccentricity_ge_of_center_pair {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {p q : V} (hadj : T.Adj p q) (hpq : T.center = {p, q}) :
    2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) - Fintype.card V ≤
      2 * T.totalEccentricity := by
  have hqp : T.center = {q, p} := by rw [hpq, Set.pair_comm]
  have hp_ge := sq_radius_le_transmission_of_center_pair hT hadj hpq
  have hq_ge := sq_radius_le_transmission_of_center_pair hT hadj.symm hqp
  have hdank := hT.two_mul_totalEccentricity_eq_transmission_center hadj hpq
  have hident : 2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) =
      2 * (T.radius).toNat ^ 2 + 2 * Fintype.card V * (T.radius).toNat := by ring
  omega

private lemma pathGraph_center_pair_two_mul_totalEccentricity {n : ℕ} {c₁ c₂ : Fin n}
    (hne : c₁ ≠ c₂) (hc : (pathGraph n).center = {c₁, c₂}) :
    2 * (pathGraph n).totalEccentricity =
      2 * (pathGraph n).radius.toNat * (n + (pathGraph n).radius.toNat) - n := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 c₁
  have hrad : (pathGraph n).radius = ↑(n / 2) := radius_pathGraph hn1
  have hr : (pathGraph n).radius.toNat = n / 2 := toNat_radius_pathGraph hn1
  have heven : n % 2 = 0 := by
    by_contra hmod
    have hc₁_mem : c₁ ∈ (pathGraph n).center := by simp [hc]
    have hc₂_mem : c₂ ∈ (pathGraph n).center := by simp [hc]
    change (pathGraph n).eccent c₁ = (pathGraph n).radius at hc₁_mem
    change (pathGraph n).eccent c₂ = (pathGraph n).radius at hc₂_mem
    rw [eccent_pathGraph, hrad, Nat.cast_inj] at hc₁_mem hc₂_mem
    have := c₁.isLt; have := c₂.isLt
    exact hne (Fin.ext (by omega))
  obtain ⟨r, hn_eq⟩ : ∃ r, n = 2 * r := ⟨n / 2, by omega⟩
  have hr' : (pathGraph n).radius.toNat = r := by rw [hr]; omega
  rw [totalEccentricity_pathGraph, Fin.sum_univ_eq_sum_range (fun k ↦ max k (n - 1 - k)),
    hr', hn_eq]
  have hsum := two_mul_sum_max_even r
  have hring : 2 * r * (2 * r + r) = 6 * r ^ 2 := by ring
  omega

/-- For every finite tree `T` with adjacent two-vertex center `{p, q}`, equality
`2 * T.totalEccentricity = 2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) -
Fintype.card V` holds if and only if `T` is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem IsTree.two_mul_totalEccentricity_eq_of_center_pair_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {p q : V} (hadj : T.Adj p q) (hpq : T.center = {p, q}) :
    2 * T.totalEccentricity =
        2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) - Fintype.card V ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hp_mem : p ∈ T.center := by simp [hpq]
    have hqp : T.center = {q, p} := by rw [hpq, Set.pair_comm]
    have hp_ge := sq_radius_le_transmission_of_center_pair hT hadj hpq
    have hq_ge := sq_radius_le_transmission_of_center_pair hT hadj.symm hqp
    have hdank := hT.two_mul_totalEccentricity_eq_transmission_center hadj hpq
    obtain ⟨hr1, ⟨wp, hwp_br, hp_wp⟩, ⟨wq, hwq_br, hq_wq, _⟩⟩ :=
      exists_antipodal_pair_of_center_pair hT hadj hpq
    have htr_p : T.transmission p = (T.radius).toNat ^ 2 := by
      have hident : 2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) =
          2 * (T.radius).toNat ^ 2 + 2 * Fintype.card V * (T.radius).toNat := by ring
      have : 2 * Fintype.card V ≤
          2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) := by nlinarith
      omega
    obtain ⟨hmid, htop⟩ := layer_bounds_of_center_pair hT hadj hpq
    obtain ⟨m, hm⟩ : ∃ m, (T.radius).toNat = m + 1 := ⟨(T.radius).toNat - 1, by omega⟩
    have hsum_split : T.transmission p =
        (∑ t ∈ Finset.Icc 1 m, (Finset.univ.filter fun v : V ↦ T.dist p v = t).card * t) +
          (Finset.univ.filter fun v : V ↦ T.dist p v = m + 1).card * (m + 1) := by
      rw [transmission_eq_sum_layers hT hp_mem, hm, Finset.sum_Icc_succ_top (by omega)]
    have hmid_le : m * (m + 1) ≤
        ∑ t ∈ Finset.Icc 1 m, (Finset.univ.filter fun v : V ↦ T.dist p v = t).card * t := by
      rw [← sum_Icc_two_mul]
      exact Finset.sum_le_sum fun t ht ↦ Nat.mul_le_mul_right t (hmid t (by simpa [hm] using ht))
    have htop_le : m + 1 ≤
        (Finset.univ.filter fun v : V ↦ T.dist p v = m + 1).card * (m + 1) := by
      have := Nat.mul_le_mul_right (m + 1) (hm ▸ htop)
      omega
    have hsq_eq : (m + 1) ^ 2 = m * (m + 1) + (m + 1) := by ring
    rw [hm] at htr_p
    have hmid_eq : ∑ t ∈ Finset.Icc 1 m, 2 * t =
        ∑ t ∈ Finset.Icc 1 m, (Finset.univ.filter fun v : V ↦ T.dist p v = t).card * t := by
      rw [sum_Icc_two_mul]; omega
    have hcard_top : (Finset.univ.filter fun v : V ↦ T.dist p v = m + 1).card = 1 :=
      Nat.eq_of_mul_eq_mul_right (by omega) (by omega : _ * (m + 1) = 1 * (m + 1))
    have hcard_mid : ∀ t ∈ Finset.Icc 1 m,
        (Finset.univ.filter fun v : V ↦ T.dist p v = t).card = 2 := by
      have hall := (Finset.sum_eq_sum_iff_of_le fun t ht ↦
        Nat.mul_le_mul_right t (hmid t (by simpa [hm] using ht))).mp hmid_eq
      intro t ht
      exact Nat.eq_of_mul_eq_mul_right (by have := (Finset.mem_Icc.mp ht).1; omega) (hall t ht).symm
    have hcard_V : Fintype.card V = 2 * (m + 1) := by
      rw [card_eq_one_add_sum_layers hT hp_mem, hm, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_congr rfl hcard_mid, hcard_top, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      omega
    let P : T.Walk wp wq := (hT.uniquePath wp p).append (.cons hadj (hT.uniquePath q wq))
    refine nonempty_iso_pathGraph_of_spanning_path hT P
      (isPath_append_bridge hT hadj hwp_br hwq_br) ?_
    simp only [P, Walk.length_append, Walk.length_cons, hT.uniquePath_length_eq_dist,
      T.dist_comm (u := wp) (v := p), hp_wp, hq_wq]
    omega
  · have hc_img : (pathGraph (Fintype.card V)).center = {e p, e q} := by
      rw [← image_center e, hpq, Set.image_pair]
    rw [e.totalEccentricity_eq, ← e.toNat_radius_eq]
    exact pathGraph_center_pair_two_mul_totalEccentricity (e.injective.ne hadj.ne) hc_img

private lemma ncard_center_eq_one_or_two {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : T.center.ncard = 1 ∨ T.center.ncard = 2 := by
  rcases hT.exists_center_singleton_or_adj_pair with ⟨p, hp⟩ | ⟨p, q, hadj, hpq⟩
  · exact Or.inl (Set.ncard_eq_one.mpr ⟨p, hp⟩)
  · exact Or.inr (hpq ▸ Set.ncard_pair hadj.ne)

private lemma exists_adj_center_pair_of_ncard_eq_two {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hc : T.center.ncard = 2) :
    ∃ p q : V, T.Adj p q ∧ T.center = {p, q} := by
  rcases hT.exists_center_singleton_or_adj_pair with ⟨p, hp⟩ | hpq
  · exfalso
    have h1 : T.center.ncard = 1 := Set.ncard_eq_one.mpr ⟨p, hp⟩
    omega
  · exact hpq

/-- For every unicentral finite tree `T` (`T.center.ncard = 1`),
`(T.radius).toNat * (Fintype.card V + (T.radius).toNat + 1) ≤ T.totalEccentricity`. -/
theorem IsTree.totalEccentricity_ge_of_ncard_center_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hc : T.center.ncard = 1) :
    (T.radius).toNat * (Fintype.card V + (T.radius).toNat + 1) ≤ T.totalEccentricity := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hc
  exact IsTree.totalEccentricity_ge_of_center_singleton hT hp

/-- For every unicentral finite tree `T` (`T.center.ncard = 1`), equality
`T.totalEccentricity = (T.radius).toNat * (Fintype.card V + (T.radius).toNat + 1)` holds if and
only if `T` is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem IsTree.totalEccentricity_eq_of_ncard_center_eq_one_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hc : T.center.ncard = 1) :
    T.totalEccentricity = (T.radius).toNat * (Fintype.card V + (T.radius).toNat + 1) ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hc
  exact IsTree.totalEccentricity_eq_of_center_singleton_iff hT hp

/-- For every bicentral finite tree `T` (`T.center.ncard = 2`),
`2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) - Fintype.card V ≤
2 * T.totalEccentricity`. -/
theorem IsTree.two_mul_totalEccentricity_ge_of_ncard_center_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hc : T.center.ncard = 2) :
    2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) - Fintype.card V ≤
      2 * T.totalEccentricity := by
  obtain ⟨p, q, hadj, hpq⟩ := exists_adj_center_pair_of_ncard_eq_two hT hc
  exact IsTree.two_mul_totalEccentricity_ge_of_center_pair hT hadj hpq

/-- For every bicentral finite tree `T` (`T.center.ncard = 2`), equality
`2 * T.totalEccentricity = 2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) -
Fintype.card V` holds if and only if `T` is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem IsTree.two_mul_totalEccentricity_eq_of_ncard_center_eq_two_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hc : T.center.ncard = 2) :
    2 * T.totalEccentricity =
        2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) - Fintype.card V ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  obtain ⟨p, q, hadj, hpq⟩ := exists_adj_center_pair_of_ncard_eq_two hT hc
  exact IsTree.two_mul_totalEccentricity_eq_of_center_pair_iff hT hadj hpq

/-- Rational form of the total-eccentricity lower bound for a bicentral finite tree `T`
(`T.center.ncard = 2`):
`(2 * rad(T) * (|V| + rad(T)) - |V|) / 2 ≤ (T.totalEccentricity : ℚ)`. -/
theorem IsTree.totalEccentricity_ge_of_ncard_center_eq_two_rat {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hc : T.center.ncard = 2) :
    (2 * ((T.radius).toNat : ℚ) * ((Fintype.card V : ℚ) + ((T.radius).toNat : ℚ)) -
        (Fintype.card V : ℚ)) / 2 ≤
      (T.totalEccentricity : ℚ) := by
  obtain ⟨p, q, hadj, hpq⟩ := exists_adj_center_pair_of_ncard_eq_two hT hc
  obtain ⟨hr1, _, _⟩ := exists_antipodal_pair_of_center_pair hT hadj hpq
  have hsub : Fintype.card V ≤
      2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) := by nlinarith
  have hnat := IsTree.two_mul_totalEccentricity_ge_of_ncard_center_eq_two hT hc
  have hrat : ((2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) -
      Fintype.card V : ℕ) : ℚ) ≤ ((2 * T.totalEccentricity : ℕ) : ℚ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub hsub] at hrat
  linarith

/-- For every bicentral finite tree `T` (`T.center.ncard = 2`), equality holds in the rational
radius lower bound `(2 * rad(T) * (|V| + rad(T)) - |V|) / 2 ≤ (T.totalEccentricity : ℚ)` if and
only if `T` is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem IsTree.totalEccentricity_eq_of_ncard_center_eq_two_rat_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hc : T.center.ncard = 2) :
    (T.totalEccentricity : ℚ) =
        (2 * ((T.radius).toNat : ℚ) * ((Fintype.card V : ℚ) + ((T.radius).toNat : ℚ)) -
          (Fintype.card V : ℚ)) / 2 ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  rw [← IsTree.two_mul_totalEccentricity_eq_of_ncard_center_eq_two_iff hT hc]
  obtain ⟨p, q, hadj, hpq⟩ := exists_adj_center_pair_of_ncard_eq_two hT hc
  obtain ⟨hr1, _, _⟩ := exists_antipodal_pair_of_center_pair hT hadj hpq
  have hsub : Fintype.card V ≤
      2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) := by nlinarith
  refine ⟨fun hrat ↦ ?_, fun hnat ↦ ?_⟩
  · have h2 : ((2 * T.totalEccentricity : ℕ) : ℚ) =
        ((2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) -
          Fintype.card V : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hsub]
      linarith
    exact_mod_cast h2
  · have h2 : ((2 * T.totalEccentricity : ℕ) : ℚ) =
        ((2 * (T.radius).toNat * (Fintype.card V + (T.radius).toNat) -
          Fintype.card V : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub hsub] at h2
    linarith

/-- Unconditional piecewise rational lower bound on the total eccentricity of a finite tree `T` in
terms of its order `Fintype.card V`, radius `(T.radius).toNat`, and center cardinality
`T.center.ncard`. -/
theorem IsTree.totalEccentricity_ge_radius_bound_rat {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (if T.center.ncard = 1 then
        ((T.radius).toNat : ℚ) * ((Fintype.card V : ℚ) + ((T.radius).toNat : ℚ) + 1)
      else
        (2 * ((T.radius).toNat : ℚ) * ((Fintype.card V : ℚ) + ((T.radius).toNat : ℚ)) -
          (Fintype.card V : ℚ)) / 2) ≤
      (T.totalEccentricity : ℚ) := by
  split_ifs with hc1
  · exact_mod_cast IsTree.totalEccentricity_ge_of_ncard_center_eq_one hT hc1
  · rcases ncard_center_eq_one_or_two hT with h1 | hc2
    · exact (hc1 h1).elim
    · exact IsTree.totalEccentricity_ge_of_ncard_center_eq_two_rat hT hc2

/-- Equality holds in the unconditional piecewise rational radius lower bound on
`T.totalEccentricity` if and only if `T` is isomorphic to `pathGraph (Fintype.card V)`. -/
theorem IsTree.totalEccentricity_eq_radius_bound_rat_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    (T.totalEccentricity : ℚ) =
        (if T.center.ncard = 1 then
          ((T.radius).toNat : ℚ) * ((Fintype.card V : ℚ) + ((T.radius).toNat : ℚ) + 1)
        else
          (2 * ((T.radius).toNat : ℚ) * ((Fintype.card V : ℚ) + ((T.radius).toNat : ℚ)) -
            (Fintype.card V : ℚ)) / 2) ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  split_ifs with hc1
  · rw [← IsTree.totalEccentricity_eq_of_ncard_center_eq_one_iff hT hc1]
    norm_cast
  · rcases ncard_center_eq_one_or_two hT with h1 | hc2
    · exact (hc1 h1).elim
    · exact IsTree.totalEccentricity_eq_of_ncard_center_eq_two_rat_iff hT hc2

end Papers.arxiv_2103_02307
