module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09025.Defs
public import Papers.arxiv_2107_09025.DegreeBounds
public import Papers.arxiv_2107_09025.CompleteGraphs
public import Papers.arxiv_2107_09025.BinaryOperations
public import Papers.arxiv_2107_09025.Operations
public import Papers.arxiv_2107_09025.Cycles
public import Papers.arxiv_2107_09025.Path9Search
public import PaperLib.Combinatorics.Additive.Sidon
public import PaperLib.Combinatorics.SimpleGraph.LabeledAsymptotics
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Bounds and Asymptotics for Sum-Diameter (Section 7)

Formalization of Section 7 (`\label{section: sum-diameter}`, Proposition 7.2, Examples 7.3–7.5,
Remarks 7.6, 7.8, 7.12, 7.14, and Theorems 7.11 and 7.13) of Rupert Li, *"The spum and
sum-diameter of graphs: labelings of sum graphs"* (`arXiv:2107.09025`).

## Main declarations

- `sumDiameter_ispum_relations` (Proposition 7.2 and Figure 1): `isd G ≤ sd G`, `isd G ≤ ispum G`,
  and `sd G ≤ spum G`.
- `example_integralSumDiameter_lt_ispum_cycle12` (Example 7.3): `isd C_12 ≤ 23 < ispum C_12 = 25`.
- `example_integralSumDiameter_lt_sumDiameter_completeGraphs` (Example 7.4): `isd < sd` for
  `K_2` and `K_3`.
- `example_sumDiameter_path9_witness` and `example_sumDiameter_lt_spum_path9` (Example 7.5):
  `L = [9, 17] ∪ {25, 26}` realizes `P_9 + 2K_1`, giving `sd P_9 ≤ 17 < spum P_9 = 19`.
- `sumDiameter_min_label_eq_min_vertexLabel` (Remark 7.6) and
  `sumDiameter_mem_Icc_of_range_eq` (Remark 7.8).
- `sumDiameter_le_quadratic` (Theorem 7.11): `sumDiameter G ≤ 64 * n^2 - 64 * n + 9`.
- `integralSumDiameter_le_quadratic` and `sumNumber_le_card_edges` (Remark 7.12).
- `maxSumDiameter` and `maxSumDiameter_quadratic_lower_bound` (Theorem 7.13):
  `maxSumDiameter n ≥ n^2 / 4 - O(n log n)` and `n^2 = O(maxSumDiameter n)`.
- `almostAll_quadratic_sumDiameter` (Remark 7.14): for every `ε > 0`, almost all labeled graphs
  satisfy `sumDiameter G ≥ (1 / 4 - ε) * n^2`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2107_09025

/-! ### 1. Basic Relations, Strictness Examples, and Extremal Remarks (Prop. 7.2, Ex. 7.3–7.5) -/

/-- **Proposition 7.2** (`\label{lemma: iuspum <= uspum}`, Figure 1):
for every finite simple graph `G`, `integralSumDiameter G ≤ sumDiameter G`,
`integralSumDiameter G ≤ ispum G`, and `sumDiameter G ≤ spum G`. -/
theorem sumDiameter_ispum_relations {V : Type*} [Finite V] (G : SimpleGraph V) :
    integralSumDiameter G ≤ sumDiameter G ∧
      integralSumDiameter G ≤ ispum G ∧ sumDiameter G ≤ spum G :=
  ⟨integralSumDiameter_le_sumDiameter G, integralSumDiameter_le_ispum G, sumDiameter_le_spum G⟩

/-- **Example 7.3**:
`integralSumDiameter (cycleGraph 12) ≤ 23 < ispum (cycleGraph 12) = 25`. -/
theorem example_integralSumDiameter_lt_ispum_cycle12 :
    integralSumDiameter (SimpleGraph.cycleGraph 12) ≤ 23 ∧
      23 < ispum (SimpleGraph.cycleGraph 12) ∧ ispum (SimpleGraph.cycleGraph 12) = 25 := by
  have h1 : integralSumDiameter (SimpleGraph.cycleGraph 12) ≤ 23 :=
    (integralSumDiameter_le_sumDiameter _).trans (sumDiameter_cycleGraph_bounds (by decide)).2
  have h2 := ispum_cycleGraph_twelve
  exact ⟨h1, by omega, h2⟩

/-- **Example 7.4**:
`isd(K_2) = 1 < sd(K_2) = 2` and `isd(K_3) = 2 < sd(K_3) = 6`. -/
theorem example_integralSumDiameter_lt_sumDiameter_completeGraphs :
    (integralSumDiameter (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      1 < sumDiameter (⊤ : SimpleGraph (Fin 2)) ∧
      sumDiameter (⊤ : SimpleGraph (Fin 2)) = 2) ∧
    (integralSumDiameter (⊤ : SimpleGraph (Fin 3)) = 2 ∧
      2 < sumDiameter (⊤ : SimpleGraph (Fin 3)) ∧
      sumDiameter (⊤ : SimpleGraph (Fin 3)) = 6) := by
  have h := completeGraph_two_three_eq
  refine ⟨⟨h.2.2.1.1, by omega, h.1.1⟩, ⟨h.2.2.2.1, by omega, h.2.1.1⟩⟩

/-- **Example 7.5 (explicit witness)**: `L = [9, 17] ∪ {25, 26}` induces `P_9 + 2K_1` along the
vertex sequence `[13, 12, 14, 11, 15, 10, 16, 9, 17]` with `labelRange L = 17`. -/
theorem example_sumDiameter_path9_witness :
    let L : Finset ℤ := Finset.Icc 9 17 ∪ {25, 26}
    IsSumLabelingWith (SimpleGraph.pathGraph 9) 2 L ∧ labelRange L = 17 := by
  intro L
  let f : Fin 9 → ℤ := fun i ↦ ![13, 12, 14, 11, 15, 10, 16, 9, 17] i
  let L' : Finset ℤ := ([13, 12, 14, 11, 15, 10, 16, 9, 17, 25, 26] : List ℤ).toFinset
  have hL_eq : L = L' := by decide
  have hdiff_card : (L \ Finset.univ.image f).card = 2 := by
    rw [hL_eq]; decide
  have hf_inj : Function.Injective f := by decide
  have hf_mem : ∀ v : Fin 9, f v ∈ L := fun v ↦ by
    rw [hL_eq]; revert v; decide
  have hadj : ∀ u v : Fin 9, u ≠ v →
      ((SimpleGraph.pathGraph 9).Adj u v ↔ f u + f v ∈ L) := by
    rw [hL_eq]; decide
  have hiso : ∀ z ∈ L \ Finset.univ.image f, ∀ y ∈ L, z ≠ y → z + y ∉ L := by
    rw [hL_eq]; decide
  let e : addIsolated (SimpleGraph.pathGraph 9) 2 ≃g inducedSumGraph L :=
    ({ toEquiv := Equiv.sumCongr (.refl (Fin 9)) (finCongr hdiff_card.symm)
       map_rel_iff' := by rintro (u | i) (v | j) <;> simp [addIsolated_def] } :
      addIsolated (SimpleGraph.pathGraph 9) 2 ≃g
        addIsolated (SimpleGraph.pathGraph 9) (L \ Finset.univ.image f).card).trans
      (isoOfVertexMap (SimpleGraph.pathGraph 9) L f hf_inj hf_mem hadj hiso)
  refine ⟨⟨fun x hx ↦ by rw [hL_eq] at hx; revert x hx; decide, ⟨e⟩⟩, ?_⟩
  have hne : L'.Nonempty := ⟨9, by decide⟩
  rw [congrArg labelRange hL_eq, labelRange_of_nonempty hne]; decide +revert

/-- **Example 7.5**:
`sumDiameter (pathGraph 9) ≤ 17 < spum (pathGraph 9) = 19`. -/
theorem example_sumDiameter_lt_spum_path9 :
    sumDiameter (SimpleGraph.pathGraph 9) ≤ 17 ∧
      17 < spum (SimpleGraph.pathGraph 9) ∧ spum (SimpleGraph.pathGraph 9) = 19 := by
  have hw := example_sumDiameter_path9_witness
  have hsd : sumDiameter (SimpleGraph.pathGraph 9) ≤ 17 :=
    (sumDiameter_le_of_labeling ⟨hw.1.1, 2, hw.1.2⟩).trans hw.2.le
  have hsp := spum_pathGraph_nine
  exact ⟨hsd, by omega, hsp⟩

/-- **Remark 7.6**: for any graph `G` without isolated vertices
and any positive sum labeling `L` attaining `sumDiameter G`, `min L = min S`. -/
theorem sumDiameter_min_label_eq_min_vertexLabel {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated G k ≃g inducedSumGraph L) (hr : labelRange L = sumDiameter G) :
    have hL : L.Nonempty := by obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨_, (e (Sum.inl v)).2⟩
    have hS : (vertexLabels e).Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    L.min' hL = (vertexLabels e).min' hS :=
  min_label_eq_min_vertexLabel hp e fun _ hL' ↦ hr ▸ sumDiameter_le_of_labeling hL'

/-- **Remark 7.8**: if a positive sum labeling
of `G` (without isolated vertices) achieves `sumDiameter G = 2 * n - (Δ - δ) - 2`, then
`[a₁, 2a₁] ⊆ S`. -/
theorem sumDiameter_mem_Icc_of_range_eq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno : ∀ v : V, ¬ G.IsIsolated v)
    {k : ℕ} {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated G k ≃g inducedSumGraph L) (hr : labelRange L = sumDiameter G)
    (hopt : (sumDiameter G : ℤ) =
      2 * (Fintype.card V : ℤ) - ((G.maxDegree : ℤ) - (G.minDegree : ℤ)) - 2) :
    have hS : (vertexLabels e).Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    Finset.Icc ((vertexLabels e).min' hS) (2 * (vertexLabels e).min' hS) ⊆ vertexLabels e := by
  have hδΔ : G.minDegree ≤ G.maxDegree := G.minDegree_le_maxDegree
  have hδ_pos : 1 ≤ G.minDegree := minDegree_pos_of_no_isolated G hno
  have hΔ_lt : G.maxDegree < Fintype.card V := by
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]; exact G.degree_lt_card_verts v
  have hcard2 : 2 ≤ Fintype.card V := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hpos : 1 ≤ G.degree v := hδ_pos.trans (G.minDegree_le_degree v)
    have hlt := G.degree_lt_card_verts v
    omega
  exact mem_Icc_of_sumLabeling_range_eq G hno hp e (by rw [hr]; omega)

/-! ### 2. Quadratic Upper Bound via Sidon Sets and Bertrand (Thm. 7.11 & Rem. 7.12) -/

/-- **Theorem 7.11**:
for every finite simple graph `G` on `n = Fintype.card V` vertices,
`sumDiameter G ≤ 64 * n ^ 2 - 64 * n + 9`. -/
theorem sumDiameter_le_quadratic {V : Type*} [Fintype V] (G : SimpleGraph V) :
    sumDiameter G ≤ 64 * (Fintype.card V) ^ 2 - 64 * Fintype.card V + 9 := by
  classical
  set n := Fintype.card V
  by_cases hn1 : n ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1
    rw [sumDiameter_eq_zero_of_subsingleton G]
    exact Nat.zero_le _
  · have hn2 : 2 ≤ n := by omega
    have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨p, hp_prime, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    have hp2 : p ≠ 2 := by omega
    have hp_le : p ≤ 2 * n - 1 := by
      rcases eq_or_lt_of_le hp2n with rfl | hlt
      · exfalso
        have hdvd : 2 ∣ 2 * n := dvd_mul_right 2 n
        rcases hp_prime.eq_one_or_self_of_dvd 2 hdvd with h21 | h22
        · omega
        · exact hp2 h22.symm
      · omega
    let A := Finset.erdosParabolaSidon p
    have hA_card : A.card = p := Finset.card_erdosParabolaSidon p
    obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq (by omega : n ≤ A.card)
    have hp_fact : Fact p.Prime := ⟨hp_prime⟩
    have hS_sidon : Set.IsAddSidon (S : Set ℕ) :=
      (Finset.isAddSidon_erdosParabolaSidon hp2).mono (Finset.coe_subset.mpr hSA)
    let sEquiv : V ≃ S := Fintype.equivOfCardEq (by simp [hScard, n])
    let s : V → ℕ := fun v ↦ (sEquiv v).1
    have hs_inj : Function.Injective s := fun u v h ↦ sEquiv.injective (Subtype.ext h)
    have hs_mem : ∀ v : V, s v ∈ S := fun v ↦ (sEquiv v).2
    have hs_lt : ∀ v : V, s v < 2 * p ^ 2 := fun v ↦
      Finset.mem_range.mp (Finset.erdosParabolaSidon_subset_range p (hSA (hs_mem v)))
    let f : V → ℤ := fun v ↦ 4 * (s v : ℤ) + 1
    let eVal : Sym2 V → ℤ := Sym2.lift ⟨fun u v ↦ 4 * (s u : ℤ) + 4 * (s v : ℤ) + 2,
      fun u v ↦ by ring⟩
    let E_lbl : Finset ℤ := G.edgeFinset.image eVal
    let L : Finset ℤ := Finset.univ.image f ∪ E_lbl
    have hf_inj : Function.Injective f := fun u v h ↦
      hs_inj (by dsimp [f] at h; omega)
    have hf_mem : ∀ v : V, f v ∈ L := fun v ↦
      Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ v))
    have hmod_L : ∀ z ∈ L, (z % 4 = 1 ∧ 1 ≤ z ∧ z ≤ 8 * (p : ℤ) ^ 2 - 3) ∨
        (z % 4 = 2 ∧ 2 ≤ z ∧ z ≤ 16 * (p : ℤ) ^ 2 - 6) := fun z hz ↦ by
      rcases Finset.mem_union.mp hz with h1 | h2
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1
        have hlt : (s v : ℤ) ≤ 2 * (p : ℤ) ^ 2 - 1 := by
          have h := Int.ofNat_lt.mpr (hs_lt v); push_cast at h; omega
        left; dsimp [f]; refine ⟨by omega, by omega, by omega⟩
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h2
        rcases e with ⟨u, v⟩
        have hu : (s u : ℤ) ≤ 2 * (p : ℤ) ^ 2 - 1 := by
          have h := Int.ofNat_lt.mpr (hs_lt u); push_cast at h; omega
        have hv : (s v : ℤ) ≤ 2 * (p : ℤ) ^ 2 - 1 := by
          have h := Int.ofNat_lt.mpr (hs_lt v); push_cast at h; omega
        right; simp only [eVal, Sym2.lift_mk]; refine ⟨by omega, by omega, by omega⟩
    have hL_bd : ∀ z ∈ L, 1 ≤ z ∧ z ≤ 16 * (p : ℤ) ^ 2 - 6 := fun z hz ↦ by
      have hp3 : (3 : ℤ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
      rcases hmod_L z hz with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · exact ⟨h1, by nlinarith⟩
      · exact ⟨by omega, h2⟩
    have hadj : ∀ u v : V, u ≠ v → (G.Adj u v ↔ f u + f v ∈ L) := fun u v huv ↦ by
      refine ⟨fun ha ↦ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s(u, v),
        G.mem_edgeFinset.mpr ha, by simp [eVal, f]; ring⟩), fun hm ↦ ?_⟩
      rcases Finset.mem_union.mp hm with hmV | hmE
      · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmV
        dsimp [f] at hw; omega
      · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmE
        rcases e with ⟨a, b⟩
        simp only [eVal, Sym2.lift_mk] at heq
        have hsum : s a + s b = s u + s v := by dsimp [f] at heq; omega
        rw [Set.isAddSidon_iff] at hS_sidon
        rcases hS_sidon (hs_mem a) (hs_mem b) (hs_mem u) (hs_mem v) hsum with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hau := hs_inj h1; have hbv := hs_inj h2
          subst hau hbv; exact G.mem_edgeFinset.mp he
        · have hav := hs_inj h1; have hbu := hs_inj h2
          subst hav hbu; exact (G.mem_edgeFinset.mp he).symm
    have hiso : ∀ z ∈ L \ Finset.univ.image f, ∀ y ∈ L, z ≠ y → z + y ∉ L :=
      fun z hz y hy _ hsum ↦ by
        obtain ⟨hzL, hzf⟩ := Finset.mem_sdiff.mp hz
        have hz2 : z % 4 = 2 := by
          rcases hmod_L z hzL with ⟨_, _⟩ | ⟨hm, _⟩
          · rcases Finset.mem_union.mp hzL with hf' | he'
            · exact absurd hf' hzf
            · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp he'
              rcases e with ⟨u, v⟩; simp only [eVal, Sym2.lift_mk] at *; omega
          · exact hm
        rcases hmod_L y hy with ⟨hy1, _⟩ | ⟨hy2, _⟩ <;>
          rcases hmod_L (z + y) hsum with ⟨hs1, _⟩ | ⟨hs2, _⟩ <;> omega
    let e := isoOfVertexMap G L f hf_inj hf_mem hadj hiso
    have hpL : IsPositiveLabels L := fun z hz ↦ (hL_bd z hz).1
    obtain ⟨v₀⟩ := hV
    have hrng := labelRange_le_of_subset_Icc ⟨f v₀, hf_mem v₀⟩ hL_bd
    have hle := sumDiameter_le_of_labeling ⟨hpL, _, ⟨e⟩⟩
    have hp_leZ : (p : ℤ) ≤ 2 * (n : ℤ) - 1 := by
      have h := Int.ofNat_le.mpr hp_le
      rw [Nat.cast_sub (by omega)] at h
      push_cast at h
      exact h
    have hp_sq : (p : ℤ) ^ 2 ≤ (2 * (n : ℤ) - 1) ^ 2 :=
      pow_le_pow_left₀ (Int.natCast_nonneg p) hp_leZ 2
    have hcast : (sumDiameter G : ℤ) ≤ 64 * (n : ℤ) ^ 2 - 64 * (n : ℤ) + 9 := by
      calc (sumDiameter G : ℤ) ≤ (labelRange L : ℤ) := Int.ofNat_le.mpr hle
        _ ≤ 16 * (p : ℤ) ^ 2 - 6 - 1 := hrng
        _ ≤ 16 * (2 * (n : ℤ) - 1) ^ 2 - 7 := by linarith
        _ = 64 * (n : ℤ) ^ 2 - 64 * (n : ℤ) + 9 := by ring
    zify [show 64 * n ≤ 64 * n ^ 2 by nlinarith]; exact hcast

/-- **Remark 7.12 (integral sum-diameter bound)**:
`integralSumDiameter G ≤ 64 * n ^ 2 - 64 * n + 9` for every finite simple graph `G`. -/
theorem integralSumDiameter_le_quadratic {V : Type*} [Fintype V] (G : SimpleGraph V) :
    integralSumDiameter G ≤ 64 * (Fintype.card V) ^ 2 - 64 * Fintype.card V + 9 :=
  (integralSumDiameter_le_sumDiameter G).trans (sumDiameter_le_quadratic G)

/-- **Remark 7.12 (Harary edge bound)**: `sumNumber G ≤ G.edgeFinset.card`. -/
theorem sumNumber_le_card_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    sumNumber G ≤ G.edgeFinset.card :=
  sumNumber_le_card_edgeFinset G

/-! ### 3. Counting Bound and Quadratic Lower Bounds (Theorem 7.13 and Remark 7.14) -/

private lemma connected_not_isIsolated {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (v : Fin n) : ¬ G.IsIsolated v := by
  let w : Fin n := if v.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : v ≠ w := fun h ↦ by
    dsimp [w] at h; split_ifs at h <;> simp only [Fin.ext_iff] at h <;> omega
  obtain ⟨p⟩ := hG.preconnected v w
  generalize hw_eq : w = w' at hne p
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact fun hiso ↦ hiso _ hadj

private lemma labeledGraphCount_connected_sumDiameter_le {n : ℕ} (hn : 2 ≤ n) (B : ℕ) :
    SimpleGraph.labeledGraphCount
      (fun {_} G ↦ G.Connected ∧ sumDiameter G ≤ B) n ≤
      2 ^ (2 * B) * n.factorial := by
  classical
  have hV : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let T := {G : SimpleGraph (Fin n) // G.Connected ∧ sumDiameter G ≤ B}
  have hdata : ∀ G : T, ∃ (k : ℕ) (L : Finset ℤ), IsPositiveLabels L ∧
      Nonempty (addIsolated G.1 k ≃g inducedSumGraph L) ∧ labelRange L = sumDiameter G.1 :=
    fun G ↦ by
      obtain ⟨L, ⟨hp, k, hk⟩, hr⟩ := exists_sumDiameter_labeling G.1
      exact ⟨k, L, hp, hk, hr⟩
  let kOf (G : T) : ℕ := (hdata G).choose
  let LOf (G : T) : Finset ℤ := (hdata G).choose_spec.choose
  let eOf (G : T) : addIsolated G.1 (kOf G) ≃g inducedSumGraph (LOf G) :=
    (hdata G).choose_spec.choose_spec.2.1.some
  let AOf (G : T) : Finset ℕ := (LOf G).image Int.toNat
  have hL_bd : ∀ (G : T), ∀ x ∈ LOf G, 1 ≤ x ∧ x ≤ 2 * (B : ℤ) := fun G x hx ↦ by
    have hsp := (hdata G).choose_spec.choose_spec
    have hp := hsp.1
    have hr := hsp.2.2
    have hLne : (LOf G).Nonempty := ⟨_, (eOf G (Sum.inl ⟨0, by omega⟩)).2⟩
    have hmax : (LOf G).max' hLne ≤ 2 * (sumDiameter G.1 : ℤ) - 1 :=
      max_le_two_mul_sumDiameter_sub_one (connected_not_isIsolated hn G.2.1) hp (eOf G) hr hLne
    have hle : x ≤ (LOf G).max' hLne := (LOf G).le_max' x hx
    have hsd : sumDiameter G.1 ≤ B := G.2.2
    exact ⟨hp x hx, hle.trans (by omega)⟩
  have hA_sub : ∀ G : T, AOf G ⊆ Finset.Icc 1 (2 * B) := fun G a ha ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    have := hL_bd G x hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hL_eq_image : ∀ G : T, LOf G = (AOf G).image (Nat.cast : ℕ → ℤ) := fun G ↦ by
    ext x
    simp only [AOf, Finset.mem_image]
    constructor
    · intro hx; have := (hL_bd G x hx).1
      exact ⟨x.toNat, ⟨x, hx, rfl⟩, Int.toNat_of_nonneg (by omega)⟩
    · rintro ⟨a, ⟨y, hy, rfl⟩, rfl⟩
      have := (hL_bd G y hy).1
      rwa [Int.toNat_of_nonneg (by omega)]
  let baseGraph (A : Finset ℕ) : SimpleGraph (Fin n) :=
    if h : ∃ G : T, AOf G = A then h.choose.1 else ⊥
  have hiso_base : ∀ G : T, ∃ π : Equiv.Perm (Fin n),
      ∀ u v : Fin n, G.1.Adj u v ↔ (baseGraph (AOf G)).Adj (π u) (π v) := fun G ↦ by
    have hA : ∃ H : T, AOf H = AOf G := ⟨G, rfl⟩
    let H : T := hA.choose
    have hL_eq : LOf G = LOf H := by rw [hL_eq_image G, hL_eq_image H, hA.choose_spec]
    let idL : inducedSumGraph (LOf G) ≃g inducedSumGraph (LOf H) :=
      { toEquiv :=
          { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hL_eq ▸ hx⟩
            invFun := fun ⟨x, hx⟩ ↦ ⟨x, hL_eq.symm ▸ hx⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        map_rel_iff' := fun {x y} ↦ by
          rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
          simp only [inducedSumGraph_adj, Equiv.coe_fn_mk, hL_eq] }
    let ψ : addIsolated G.1 (kOf G) ≃g addIsolated H.1 (kOf H) :=
      (eOf G).trans (idL.trans (eOf H).symm)
    have hfwd : ∀ u : Fin n, ∃ v : Fin n, ψ (Sum.inl u) = Sum.inl v := fun u ↦ by
      rcases hv : ψ (Sum.inl u) with v | j
      · exact ⟨v, rfl⟩
      · exfalso
        have hno := connected_not_isIsolated hn G.2.1 u
        change ¬ ∀ w : Fin n, ¬ G.1.Adj u w at hno
        push Not at hno; obtain ⟨w, hw⟩ := hno
        have hadj := ψ.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr hw)
        rw [hv] at hadj
        rcases hψw : ψ (Sum.inl w) with _ | _ <;> rw [hψw] at hadj
        · exact addIsolated_adj_inr_inl hadj
        · exact addIsolated_adj_inr_inr hadj
    have hbwd : ∀ v : Fin n, ∃ u : Fin n, ψ.symm (Sum.inl v) = Sum.inl u := fun v ↦ by
      rcases hu : ψ.symm (Sum.inl v) with u | i
      · exact ⟨u, rfl⟩
      · exfalso
        have hno := connected_not_isIsolated hn H.2.1 v
        change ¬ ∀ w : Fin n, ¬ H.1.Adj v w at hno
        push Not at hno; obtain ⟨w, hw⟩ := hno
        have hadj := ψ.symm.map_adj_iff.mpr (addIsolated_adj_inl_inl.mpr hw)
        rw [hu] at hadj
        rcases hψw : ψ.symm (Sum.inl w) with _ | _ <;> rw [hψw] at hadj
        · exact addIsolated_adj_inr_inl hadj
        · exact addIsolated_adj_inr_inr hadj
    refine ⟨
      { toFun := fun u ↦ (hfwd u).choose
        invFun := fun v ↦ (hbwd v).choose
        left_inv := fun u ↦ by
          have h1 : ψ (Sum.inl u) = Sum.inl (hfwd u).choose := (hfwd u).choose_spec
          have h2 : ψ.symm (Sum.inl (hfwd u).choose) =
              Sum.inl (hbwd (hfwd u).choose).choose := (hbwd _).choose_spec
          have h3 : Sum.inl u = ψ.symm (Sum.inl (hfwd u).choose) := by
            rw [← h1]; exact (ψ.symm_apply_apply _).symm
          rw [h2] at h3; exact (Sum.inl.inj h3).symm
        right_inv := fun v ↦ by
          have h1 : ψ.symm (Sum.inl v) = Sum.inl (hbwd v).choose := (hbwd v).choose_spec
          have h2 : ψ (Sum.inl (hbwd v).choose) =
              Sum.inl (hfwd (hbwd v).choose).choose := (hfwd _).choose_spec
          have h3 : Sum.inl v = ψ (Sum.inl (hbwd v).choose) := by
            rw [← h1]; exact (ψ.apply_symm_apply _).symm
          rw [h2] at h3; exact (Sum.inl.inj h3).symm }, fun u v ↦ ?_⟩
    have h1 : ψ (Sum.inl u) = Sum.inl (hfwd u).choose := (hfwd u).choose_spec
    have h2 : ψ (Sum.inl v) = Sum.inl (hfwd v).choose := (hfwd v).choose_spec
    have hH_eq : baseGraph (AOf G) = H.1 := by dsimp only [baseGraph]; split_ifs; rfl
    rw [hH_eq]
    dsimp only [Equiv.coe_fn_mk]
    rw [← addIsolated_adj_inl_inl (k := kOf G), ← ψ.map_adj_iff]
    exact (iff_of_eq (congrArg₂ (addIsolated H.1 (kOf H)).Adj h1 h2)).trans
      addIsolated_adj_inl_inl
  let permOf (G : T) : Equiv.Perm (Fin n) := (hiso_base G).choose
  have hperm_adj : ∀ (G : T) (u v : Fin n),
      G.1.Adj u v ↔ (baseGraph (AOf G)).Adj (permOf G u) (permOf G v) :=
    fun G u v ↦ (hiso_base G).choose_spec u v
  let Φ : T → (Finset.Icc 1 (2 * B)).powerset × Equiv.Perm (Fin n) :=
    fun G ↦ (⟨AOf G, Finset.mem_powerset.mpr (hA_sub G)⟩, permOf G)
  have hΦ_inj : Function.Injective Φ := fun G₁ G₂ hEq ↦ by
    have hA_eq : AOf G₁ = AOf G₂ := congrArg (fun p ↦ p.1.1) hEq
    have hπ_eq : permOf G₁ = permOf G₂ := congrArg Prod.snd hEq
    refine Subtype.ext (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ?_))
    rw [hperm_adj G₁ u v, hperm_adj G₂ u v, hπ_eq, hA_eq]
  rw [SimpleGraph.labeledGraphCount_def, ← Fintype.card_eq_nat_card]
  refine (Fintype.card_le_of_injective Φ hΦ_inj).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powerset, Nat.card_Icc,
    Nat.add_sub_cancel, Fintype.card_perm, Fintype.card_fin]

/-- Maximum sum-diameter `f(n)` over all labeled simple graphs on `Fin n`. -/
noncomputable def maxSumDiameter (n : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ G : SimpleGraph (Fin n), sumDiameter G = r}

/-- Definitional unfolding of `maxSumDiameter`. -/
lemma maxSumDiameter_def (n : ℕ) :
    maxSumDiameter n = sSup {r : ℕ | ∃ G : SimpleGraph (Fin n), sumDiameter G = r} := rfl

private lemma bddAbove_sumDiameter (n : ℕ) :
    BddAbove {r : ℕ | ∃ G : SimpleGraph (Fin n), sumDiameter G = r} :=
  ⟨64 * n ^ 2 - 64 * n + 9, by
    rintro r ⟨G, rfl⟩
    simpa [Fintype.card_fin] using sumDiameter_le_quadratic G⟩

/-- Every simple graph on `Fin n` has `sumDiameter G ≤ maxSumDiameter n`. -/
lemma sumDiameter_le_maxSumDiameter {n : ℕ} (G : SimpleGraph (Fin n)) :
    sumDiameter G ≤ maxSumDiameter n :=
  le_csSup (bddAbove_sumDiameter n) ⟨G, rfl⟩

/-- The extremal value `maxSumDiameter n` is attained by some graph on `Fin n`. -/
lemma exists_graph_sumDiameter_eq_maxSumDiameter (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), sumDiameter G = maxSumDiameter n := by
  have hne : {r : ℕ | ∃ G : SimpleGraph (Fin n), sumDiameter G = r}.Nonempty :=
    ⟨sumDiameter (⊥ : SimpleGraph (Fin n)), ⊥, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_sumDiameter n)

private lemma log_div_id_eventually_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ c * (n : ℝ) := by
  have hlo : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  refine (hlo.bound hc).mono fun n hn ↦ ?_
  calc Real.log (n : ℝ) ≤ ‖Real.log (n : ℝ)‖ := Real.le_norm_self _
    _ ≤ c * ‖(n : ℝ)‖ := hn
    _ = c * (n : ℝ) := by rw [Real.norm_of_nonneg (Nat.cast_nonneg n)]

/-- **Theorem 7.13**:
`maxSumDiameter n ≥ n^2 / 4 - O(n log n)` and `n^2 = O(maxSumDiameter n)`. -/
theorem maxSumDiameter_quadratic_lower_bound :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ 2 / 4 - C * (n : ℝ) * Real.log (n : ℝ) ≤ (maxSumDiameter n : ℝ)) ∧
    (fun n : ℕ ↦ (n : ℝ) ^ 2) =O[Filter.atTop] (fun n : ℕ ↦ (maxSumDiameter n : ℝ)) := by
  have hlim : Tendsto
      (fun n ↦ (SimpleGraph.labeledGraphCount (fun {_} G ↦ G.Connected) n : ℝ) /
        (2 : ℝ) ^ n.choose 2) atTop (nhds 1) :=
    SimpleGraph.almostAll_iff.mp SimpleGraph.almostAll_connected
  have hev_half : ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 2 : ℝ) ≤ (SimpleGraph.labeledGraphCount (fun {_} G ↦ G.Connected) n : ℝ) /
        (2 : ℝ) ^ n.choose 2 :=
    hlim.eventually (Ici_mem_nhds (by norm_num))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 1 + 1 / (2 * Real.log 2)
  have hC_pos : 0 < C := by positivity
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ 2 / 4 - C * (n : ℝ) * Real.log (n : ℝ) ≤ (maxSumDiameter n : ℝ) := by
    filter_upwards [eventually_ge_atTop 3, hev_half] with n hn3 hratio
    have hn2 : 2 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hc_eq : SimpleGraph.labeledGraphCount (fun {_} G ↦ G.Connected) n =
        SimpleGraph.labeledGraphCount
          (fun {_} G ↦ G.Connected ∧ sumDiameter G ≤ maxSumDiameter n) n :=
      SimpleGraph.labeledGraphCount_congr fun G ↦
        ⟨fun hG ↦ ⟨hG, sumDiameter_le_maxSumDiameter G⟩, And.left⟩
    have hcnt : SimpleGraph.labeledGraphCount (fun {_} G ↦ G.Connected) n ≤
        2 ^ (2 * maxSumDiameter n) * n.factorial := by
      rw [hc_eq]; exact labeledGraphCount_connected_sumDiameter_le hn2 (maxSumDiameter n)
    have hcnt_le : (SimpleGraph.labeledGraphCount (fun {_} G ↦ G.Connected) n : ℝ) ≤
        (2 : ℝ) ^ (2 * maxSumDiameter n) * (n : ℝ) ^ n := by
      have h1 : (SimpleGraph.labeledGraphCount (fun {_} G ↦ G.Connected) n : ℝ) ≤
          ((2 ^ (2 * maxSumDiameter n) * n.factorial : ℕ) : ℝ) := by exact_mod_cast hcnt
      have h2 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n.choose 2 := by positivity
    have hpow_le : (2 : ℝ) ^ n.choose 2 ≤
        2 * (2 : ℝ) ^ (2 * maxSumDiameter n) * (n : ℝ) ^ n := by
      have hhalf : (2 : ℝ) ^ n.choose 2 / 2 ≤
          (SimpleGraph.labeledGraphCount (fun {_} G ↦ G.Connected) n : ℝ) := by
        rw [le_div_iff₀ h2n_pos] at hratio
        linarith
      linarith [hhalf.trans hcnt_le]
    have hlog_le := Real.log_le_log h2n_pos hpow_le
    have hlog_lhs : Real.log ((2 : ℝ) ^ n.choose 2) = (n.choose 2 : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have hlog_rhs : Real.log (2 * (2 : ℝ) ^ (2 * maxSumDiameter n) * (n : ℝ) ^ n) =
        Real.log 2 + 2 * (maxSumDiameter n : ℝ) * Real.log 2 + (n : ℝ) * Real.log (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlog_lhs, hlog_rhs] at hlog_le
    have hch : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hnat : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
      have hz : (2 * n.choose 2 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [hn1] at hz; exact hz
    have hdiv2 : ((n.choose 2 : ℝ) - 1) / 2 -
        (1 / (2 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ) ≤ (maxSumDiameter n : ℝ) := by
      have hmul2 : ((n.choose 2 : ℝ) - 1) * Real.log 2 - (n : ℝ) * Real.log (n : ℝ) ≤
          (2 * Real.log 2) * (maxSumDiameter n : ℝ) := by linarith
      have h2l : 0 < 2 * Real.log 2 := by positivity
      have := div_le_div_of_nonneg_right hmul2 h2l.le
      have heq1 : (((n.choose 2 : ℝ) - 1) * Real.log 2 - (n : ℝ) * Real.log (n : ℝ)) /
          (2 * Real.log 2) = ((n.choose 2 : ℝ) - 1) / 2 -
          (1 / (2 * Real.log 2)) * (n : ℝ) * Real.log (n : ℝ) := by
        field_simp [hlog2.ne']
      have heq2 : (2 * Real.log 2 * (maxSumDiameter n : ℝ)) / (2 * Real.log 2) =
          (maxSumDiameter n : ℝ) := by field_simp [hlog2.ne']
      linarith
    have hlogn : 1 ≤ Real.log (n : ℝ) := by
      have hexp : Real.exp 1 ≤ (n : ℝ) := by
        have hlt : Real.exp 1 < 3 := Real.exp_one_lt_three
        have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
    have hrem : (n : ℝ) / 4 + 1 / 2 ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      nlinarith
    have hch2 : (n.choose 2 : ℝ) = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 := by linarith [hch]
    dsimp [C]; linarith
  refine ⟨⟨C, hC_pos, hev_log⟩, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨8, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hev_log,
    log_div_id_eventually_le (c := 1 / (8 * C)) (by positivity)] with n hn1 hlb hlog_ub
  have hmul : C * (n : ℝ) * Real.log (n : ℝ) ≤ (1 / 8) * (n : ℝ) ^ 2 := by
    have h1 : C * Real.log (n : ℝ) ≤ C * ((1 / (8 * C)) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_ub hC_pos.le
    have h2 : C * ((1 / (8 * C)) * (n : ℝ)) = (1 / 8) * (n : ℝ) := by
      field_simp [hC_pos.ne']
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have h8 : (1 / 8) * (n : ℝ) ^ 2 ≤ (maxSumDiameter n : ℝ) := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

/-- **Remark 7.14**:
for every `ε > 0`, almost all labeled simple graphs on `Fin n` have
`sumDiameter G ≥ (1 / 4 - ε) * n ^ 2`. -/
theorem almostAll_quadratic_sumDiameter {ε : ℝ} (hε : 0 < ε) :
    SimpleGraph.AlmostAll
      (fun {n} G ↦ (1 / 4 - ε) * (n : ℝ) ^ 2 ≤ (sumDiameter G : ℝ)) := by
  by_cases hneg : 1 / 4 - ε ≤ 0
  · refine SimpleGraph.almostAll_mono SimpleGraph.almostAll_true fun {n} G _ ↦ ?_
    have h1 : (1 / 4 - ε) * (n : ℝ) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)
    exact h1.trans (Nat.cast_nonneg _)
  · push Not at hneg
    let H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop :=
      fun {n} G ↦ (1 / 4 - ε) * (n : ℝ) ^ 2 ≤ (sumDiameter G : ℝ)
    have hconn_tend : Tendsto (fun n ↦
        (SimpleGraph.labeledGraphCount (fun {_} G ↦ ¬ G.Connected) n : ℝ) /
          (2 : ℝ) ^ n.choose 2) atTop (nhds 0) := by
      have h1 : Tendsto (fun n ↦
          1 - (SimpleGraph.labeledGraphCount (fun {_} G ↦ G.Connected) n : ℝ) /
            (2 : ℝ) ^ n.choose 2) atTop (nhds (1 - 1)) :=
        tendsto_const_nhds.sub (SimpleGraph.almostAll_iff.mp SimpleGraph.almostAll_connected)
      rw [sub_self] at h1
      refine h1.congr fun n ↦ ?_
      have hadd : (SimpleGraph.labeledGraphCount (fun {_} G ↦ G.Connected) n : ℝ) +
          (SimpleGraph.labeledGraphCount (fun {_} G ↦ ¬ G.Connected) n : ℝ) =
          (2 : ℝ) ^ n.choose 2 := by
        exact_mod_cast SimpleGraph.labeledGraphCount_add_not (fun {_} G ↦ G.Connected) n
      have h2pos : (2 : ℝ) ^ n.choose 2 ≠ 0 := by positivity
      field_simp [h2pos]; linarith
    have hpow0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) := by
      simpa using SimpleGraph.tendsto_pow_div_two_pow 0
    have hsum_tend : Tendsto (fun n : ℕ ↦
        (SimpleGraph.labeledGraphCount (fun {_} G ↦ ¬ G.Connected) n : ℝ) /
          (2 : ℝ) ^ n.choose 2 + 1 / (2 : ℝ) ^ n) atTop (nhds 0) := by
      simpa using hconn_tend.add hpow0
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbad_tend : Tendsto (fun n ↦
        (SimpleGraph.labeledGraphCount (fun {_} G ↦ ¬ H G) n : ℝ) /
          (2 : ℝ) ^ n.choose 2) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
        (Eventually.of_forall fun n ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 2,
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / ε)),
        log_div_id_eventually_le (c := ε * Real.log 2) (by positivity)] with n hn2 h2ε hlogn
      have hn1 : 1 ≤ n := by omega
      let B := Nat.floor ((1 / 4 - ε) * (n : ℝ) ^ 2)
      have hpart : SimpleGraph.labeledGraphCount (fun {_} G ↦ ¬ H G) n ≤
          SimpleGraph.labeledGraphCount (fun {_} G ↦ ¬ G.Connected) n +
          SimpleGraph.labeledGraphCount
            (fun {_} G ↦ G.Connected ∧ sumDiameter G ≤ B) n := by
        have hsplit := SimpleGraph.labeledGraphCount_inter_add_sdiff
          (fun {_} G ↦ ¬ H G) (fun {_} G ↦ G.Connected) n
        have h1 : SimpleGraph.labeledGraphCount
            (fun {_} G ↦ ¬ H G ∧ G.Connected) n ≤
            SimpleGraph.labeledGraphCount
              (fun {_} G ↦ G.Connected ∧ sumDiameter G ≤ B) n :=
          SimpleGraph.labeledGraphCount_mono fun G ⟨hnh, hc⟩ ↦ by
            refine ⟨hc, ?_⟩
            have hlt : (sumDiameter G : ℝ) < (1 / 4 - ε) * (n : ℝ) ^ 2 := by
              change ¬ _ ≤ _ at hnh; linarith
            have hlt2 : (sumDiameter G : ℝ) < ((B + 1 : ℕ) : ℝ) := by
              push_cast; exact hlt.trans (Nat.lt_floor_add_one _)
            exact Nat.le_of_lt_succ (Nat.cast_lt.mp hlt2)
        have h2 : SimpleGraph.labeledGraphCount
            (fun {_} G ↦ ¬ H G ∧ ¬ G.Connected) n ≤
            SimpleGraph.labeledGraphCount (fun {_} G ↦ ¬ G.Connected) n :=
          SimpleGraph.labeledGraphCount_mono fun G h ↦ h.2
        omega
      have hB_bound := labeledGraphCount_connected_sumDiameter_le hn2 B
      have h2B_le : 2 * (B : ℝ) ≤ (1 / 2 - 2 * ε) * (n : ℝ) ^ 2 := by
        have hfl : (B : ℝ) ≤ (1 / 4 - ε) * (n : ℝ) ^ 2 :=
          Nat.floor_le (mul_nonneg hneg.le (sq_nonneg _))
        linarith
      have hB_exp : (2 : ℝ) ^ (2 * B) * (n.factorial : ℝ) ≤
          (2 : ℝ) ^ n.choose 2 / (2 : ℝ) ^ n := by
        have hch : (n.choose 2 : ℝ) = (n : ℝ) ^ 2 / 2 - (n : ℝ) / 2 := by
          have hnat : 2 * n.choose 2 = n * (n - 1) := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
          have hz : (2 * n.choose 2 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast [hn1] at hz; linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have h2ε' : 2 ≤ ε * (n : ℝ) := (div_le_iff₀' hε).mp h2ε
        have h32 : (3 / 2 : ℝ) * (n : ℝ) ≤ ε * (n : ℝ) ^ 2 := by nlinarith
        have hnlog : (n : ℝ) * Real.log (n : ℝ) ≤ ε * Real.log 2 * (n : ℝ) ^ 2 := by nlinarith
        have hlog_cmp :
            Real.log ((2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ n * (n : ℝ) ^ n) ≤
              Real.log ((2 : ℝ) ^ n.choose 2) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
          have h1 : (2 * (B : ℝ) + (n : ℝ)) * Real.log 2 + (n : ℝ) * Real.log (n : ℝ) ≤
              ((n.choose 2 : ℝ)) * Real.log 2 := by
            have hmul : (2 * (B : ℝ)) * Real.log 2 ≤ ((1 / 2 - 2 * ε) * (n : ℝ) ^ 2) * Real.log 2 :=
              mul_le_mul_of_nonneg_right h2B_le hlog2.le
            have h2 : (1 / 2 - 2 * ε) * (n : ℝ) ^ 2 + (n : ℝ) + ε * (n : ℝ) ^ 2 ≤
                (n.choose 2 : ℝ) := by linarith
            nlinarith [mul_le_mul_of_nonneg_right h2 hlog2.le]
          push_cast; linarith
        have hpow_cmp : (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ n * (n : ℝ) ^ n ≤ (2 : ℝ) ^ n.choose 2 :=
          (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_cmp
        have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
        have hmul_le : (2 : ℝ) ^ (2 * B) * (n.factorial : ℝ) * (2 : ℝ) ^ n ≤
            (2 : ℝ) ^ n.choose 2 := by
          calc (2 : ℝ) ^ (2 * B) * (n.factorial : ℝ) * (2 : ℝ) ^ n
              ≤ (2 : ℝ) ^ (2 * B) * (n : ℝ) ^ n * (2 : ℝ) ^ n := by gcongr
            _ = (2 : ℝ) ^ (2 * B) * (2 : ℝ) ^ n * (n : ℝ) ^ n := by ring
            _ ≤ (2 : ℝ) ^ n.choose 2 := hpow_cmp
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr hmul_le
      have hcntR : (SimpleGraph.labeledGraphCount (fun {_} G ↦ ¬ H G) n : ℝ) ≤
          (SimpleGraph.labeledGraphCount (fun {_} G ↦ ¬ G.Connected) n : ℝ) +
            (2 : ℝ) ^ n.choose 2 / (2 : ℝ) ^ n := by
        have h1 : (SimpleGraph.labeledGraphCount (fun {_} G ↦ ¬ H G) n : ℝ) ≤
            (SimpleGraph.labeledGraphCount (fun {_} G ↦ ¬ G.Connected) n : ℝ) +
              ((2 ^ (2 * B) * n.factorial : ℕ) : ℝ) := by
          exact_mod_cast hpart.trans (Nat.add_le_add_left hB_bound _)
        push_cast at h1; linarith
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n.choose 2 := by positivity
      calc (SimpleGraph.labeledGraphCount (fun {_} G ↦ ¬ H G) n : ℝ) /
            (2 : ℝ) ^ n.choose 2
          ≤ ((SimpleGraph.labeledGraphCount
              (fun {_} G ↦ ¬ G.Connected) n : ℝ) +
              (2 : ℝ) ^ n.choose 2 / (2 : ℝ) ^ n) / (2 : ℝ) ^ n.choose 2 :=
            div_le_div_of_nonneg_right hcntR h2pos.le
        _ = (SimpleGraph.labeledGraphCount
              (fun {_} G ↦ ¬ G.Connected) n : ℝ) / (2 : ℝ) ^ n.choose 2 +
            1 / (2 : ℝ) ^ n := by
            rw [add_div]; congr 1
            field_simp [h2pos.ne', (by positivity : (2 : ℝ) ^ n ≠ 0)]
    refine SimpleGraph.almostAll_of_isLittleO_not ?_
    exact (isLittleO_iff_tendsto' (Eventually.of_forall fun n h ↦
      False.elim ((by positivity : (0 : ℝ) < (2 : ℝ) ^ n.choose 2).ne' h))).mpr hbad_tend

end Papers.arxiv_2107_09025
