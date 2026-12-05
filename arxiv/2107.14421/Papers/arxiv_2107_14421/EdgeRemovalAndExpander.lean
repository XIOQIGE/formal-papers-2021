module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueheng Zhang, "On the principal
   eigenvector of a graph", arXiv:2107.14421, https://arxiv.org/abs/2107.14421. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14421.Defs
import Papers.arxiv_2107_14421.GraphOperations
public import PaperLib.Combinatorics.SpectralGraph.DiameterBounds
public import PaperLib.Combinatorics.SpectralGraph.PrincipalRatio
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Edge Perturbations of Regular Graphs and Expander Bounds

This module formalizes the principal-ratio stability results for single-edge addition and deletion
on bounded-diameter graphs, dense regular graphs, edge deletions at bounded endpoint distance,
and expander graphs from Yueheng Zhang's "On the principal eigenvector of a graph"
(`arXiv:2107.14421`), all under standard Lean axioms.

## Main declarations

- **Bounded diameter & linear degree**:
  `principalRatio_addEdge_le_of_diam_le`, `principalRatio_delEdge_le_of_diam_le`,
  `polyBounded_addEdge_of_bounded_diam`, `polyBounded_delEdge_of_bounded_diam`,
  `polyBounded_addEdge_of_linear_degree`, `polyBounded_delEdge_of_linear_degree`.
- **Edge removal at bounded distance**:
  `cioabaGregoryNikiforov_irregular`, `delEdge_principalEigenvector_min_at_endpoints`,
  `delEdge_principalRatio_lt_of_dist_lt`, `polyBounded_delEdge_of_bounded_dist`.
- **Multiplicative spectral gap / expanders**:
  `diam_le_alonMilman_paper`, `expander_addEdge_principalRatio_le`,
  `expander_delEdge_principalRatio_le`, `expander_addEdge_polyBounded`,
  `expander_delEdge_polyBounded`.
-/

public section

namespace Papers.arxiv_2107_14421

/-! ### 1. Bounded diameter and linear degree -/

section BoundedDiameterAndLinearDegree

/-- Adding an edge to a connected finite graph of diameter at most `B` (on at least `2` vertices)
yields principal ratio at most `(n - 1) ^ (2 * B)`. -/
theorem principalRatio_addEdge_le_of_diam_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (u v : V) [DecidableRel (addEdge G u v).Adj]
    {B : ℕ} (hdiam : G.diam ≤ B) (hn : 2 ≤ Fintype.card V) :
    (addEdge G u v).principalRatio ≤ ((Fintype.card V : ℝ) - 1) ^ (2 * B) := by
  have hadd : (addEdge G u v).Connected := Connected.addEdge hG u v
  have hpr := hadd.principalRatio_le_card_sub_one_pow_diam
  have : Nonempty V := hG.nonempty
  have hed : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hG
  have hdiam_le : (addEdge G u v).diam ≤ G.diam :=
    SimpleGraph.diam_anti_of_ediam_ne_top (le_addEdge G u v) hed
  have hdiam_2B : (addEdge G u v).diam ≤ 2 * B := hdiam_le.trans (hdiam.trans (by omega))
  have hbase : (1 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have hn' : (2 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hn
    linarith
  exact hpr.trans (pow_le_pow_right₀ hbase hdiam_2B)

/-- Deleting an edge from a finite graph of diameter at most `B` (on at least `2` vertices) while
preserving connectedness yields principal ratio at most `(n - 1) ^ (2 * B)`. -/
theorem principalRatio_delEdge_le_of_diam_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (u v : V) [DecidableRel (delEdge G u v).Adj] (hdel : (delEdge G u v).Connected)
    {B : ℕ} (hdiam : G.diam ≤ B) (hn : 2 ≤ Fintype.card V) :
    (delEdge G u v).principalRatio ≤ ((Fintype.card V : ℝ) - 1) ^ (2 * B) := by
  have hpr := hdel.principalRatio_le_card_sub_one_pow_diam
  have hdel_diam : (delEdge G u v).diam ≤ 2 * G.diam := by
    rw [delEdge_def] at hdel ⊢
    exact hdel.diam_deleteEdges_le_two_mul_diam
  have hdiam_2B : (delEdge G u v).diam ≤ 2 * B :=
    hdel_diam.trans (Nat.mul_le_mul_left 2 hdiam)
  have hbase : (1 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have hn' : (2 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hn
    linarith
  exact hpr.trans (pow_le_pow_right₀ hbase hdiam_2B)

private lemma card_sub_one_pow_lt_rpow_add_one {n k : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) - 1) ^ k < (n : ℝ) ^ ((k + 1 : ℕ) : ℝ) := by
  have hn_real : (1 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have h1 : ((n : ℝ) - 1) ^ k ≤ (n : ℝ) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  have h2 : (n : ℝ) ^ k < (n : ℝ) ^ (k + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos (by linarith) k) hn_real
  rw [Real.rpow_natCast]
  exact h1.trans_lt h2

/-- If a family of connected finite graphs has diameter bounded by a constant `B`, then the
principal ratios after adding a single edge are polynomially bounded in vertex count. -/
theorem polyBounded_addEdge_of_bounded_diam {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) (u v : ∀ i, V i)
    [∀ i, DecidableRel (addEdge (G i) (u i) (v i)).Adj] {B : ℕ}
    (hconn : ∀ i, (G i).Connected) (hdiam : ∀ i, (G i).diam ≤ B)
    (hcard : ∃ N₀ : ℕ, ∀ i, N₀ ≤ i → 2 ≤ Fintype.card (V i)) :
    IsPolyBoundedSeq (fun i ↦ Fintype.card (V i))
      (fun i ↦ (addEdge (G i) (u i) (v i)).principalRatio) := by
  rw [isPolyBoundedSeq_iff]
  obtain ⟨N₀, hN₀⟩ := hcard
  refine ⟨((2 * B + 1 : ℕ) : ℝ), N₀, fun i hi ↦ ?_⟩
  have hni := hN₀ i hi
  exact (principalRatio_addEdge_le_of_diam_le (hconn i) (u i) (v i) (hdiam i) hni).trans_lt
    (card_sub_one_pow_lt_rpow_add_one hni)

/-- If a family of finite graphs has diameter bounded by `B` and deleting one edge preserves
connectedness, then the principal ratios after edge deletion are polynomially bounded. -/
theorem polyBounded_delEdge_of_bounded_diam {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) (u v : ∀ i, V i)
    [∀ i, DecidableRel (delEdge (G i) (u i) (v i)).Adj] {B : ℕ}
    (hdel : ∀ i, (delEdge (G i) (u i) (v i)).Connected) (hdiam : ∀ i, (G i).diam ≤ B)
    (hcard : ∃ N₀ : ℕ, ∀ i, N₀ ≤ i → 2 ≤ Fintype.card (V i)) :
    IsPolyBoundedSeq (fun i ↦ Fintype.card (V i))
      (fun i ↦ (delEdge (G i) (u i) (v i)).principalRatio) := by
  rw [isPolyBoundedSeq_iff]
  obtain ⟨N₀, hN₀⟩ := hcard
  refine ⟨((2 * B + 1 : ℕ) : ℝ), N₀, fun i hi ↦ ?_⟩
  have hni := hN₀ i hi
  exact (principalRatio_delEdge_le_of_diam_le (u i) (v i) (hdel i) (hdiam i) hni).trans_lt
    (card_sub_one_pow_lt_rpow_add_one hni)

private lemma diam_le_floor_three_div_of_linear_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {α : ℝ} (hα : 0 < α)
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d)
    (hlin : α * (Fintype.card V : ℝ) ≤ (d : ℝ)) :
    G.diam ≤ Nat.floor (3 / α) := by
  have : Nonempty V := hconn.nonempty
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hdiam_real : (G.diam : ℝ) ≤ 3 / α := by
    have h1 := hreg.diam_le_three_mul_card_div hconn
    have h2 :
        3 * (Fintype.card V : ℝ) / (d : ℝ) ≤ 3 * (Fintype.card V : ℝ) / (α * Fintype.card V) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hα hcard_pos) hlin
    have h3 : 3 * (Fintype.card V : ℝ) / (α * Fintype.card V) = 3 / α := by
      field_simp [hcard_pos.ne']
    exact h1.trans (h2.trans_eq h3)
  exact Nat.le_floor hdiam_real

/-- For connected `d`-regular graphs whose degree is at least a positive fraction `α * n` of the
vertex count, the principal ratios after adding a single edge are polynomially bounded. -/
theorem polyBounded_addEdge_of_linear_degree {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] (u v : ∀ i, V i)
    [∀ i, DecidableRel (addEdge (G i) (u i) (v i)).Adj] {d : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hconn : ∀ i, (G i).Connected) (hreg : ∀ i, (G i).IsRegularOfDegree (d i))
    (hlin : ∀ i, α * (Fintype.card (V i) : ℝ) ≤ (d i : ℝ))
    (hcard : ∃ N₀ : ℕ, ∀ i, N₀ ≤ i → 2 ≤ Fintype.card (V i)) :
    IsPolyBoundedSeq (fun i ↦ Fintype.card (V i))
      (fun i ↦ (addEdge (G i) (u i) (v i)).principalRatio) :=
  polyBounded_addEdge_of_bounded_diam G u v hconn
    (fun i ↦ diam_le_floor_three_div_of_linear_degree hα (hconn i) (hreg i) (hlin i)) hcard

/-- For connected `d`-regular graphs whose degree is at least a positive fraction `α * n` of the
vertex count, the principal ratios after deleting a non-bridge edge are polynomially bounded. -/
theorem polyBounded_delEdge_of_linear_degree {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] (u v : ∀ i, V i)
    [∀ i, DecidableRel (delEdge (G i) (u i) (v i)).Adj] {d : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hdel : ∀ i, (delEdge (G i) (u i) (v i)).Connected)
    (hreg : ∀ i, (G i).IsRegularOfDegree (d i))
    (hlin : ∀ i, α * (Fintype.card (V i) : ℝ) ≤ (d i : ℝ))
    (hcard : ∃ N₀ : ℕ, ∀ i, N₀ ≤ i → 2 ≤ Fintype.card (V i)) :
    IsPolyBoundedSeq (fun i ↦ Fintype.card (V i))
      (fun i ↦ (delEdge (G i) (u i) (v i)).principalRatio) :=
  polyBounded_delEdge_of_bounded_diam G u v hdel
    (fun i ↦ diam_le_floor_three_div_of_linear_degree hα
      ((hdel i).mono (delEdge_le (G i) (u i) (v i))) (hreg i) (hlin i))
    hcard

end BoundedDiameterAndLinearDegree

/-! ### 2. Removing an edge of bounded endpoint distance -/

section EdgeRemovalBoundedDistance

/-- Cioabă–Gregory–Nikiforov bound on the difference between the maximum degree and the largest
adjacency eigenvalue for any connected nonregular finite graph. -/
theorem cioabaGregoryNikiforov_irregular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hnreg : ¬ ∃ d : ℕ, G.IsRegularOfDegree d) :
    1 / ((Fintype.card V : ℝ) * ((G.diam : ℝ) + 1)) ≤
      (G.maxDegree : ℝ) - G.adjSpectralRadius :=
  hG.cioabaGregoryNikiforov_maxDegree_sub_adjSpectralRadius hnreg

private lemma exists_third_vertex_and_deg_ge_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) {u v : V} (huv : G.Adj u v)
    (hdel : (delEdge G u v).Connected) :
    (∃ z : V, z ≠ u ∧ z ≠ v) ∧ 3 ≤ Fintype.card V ∧ 2 ≤ d := by
  classical
  obtain ⟨p⟩ := hdel u v
  cases p with
  | nil => exact absurd rfl huv.ne
  | @cons _ z _ hadj _ =>
    have hzu : z ≠ u := hadj.ne.symm
    have hzv : z ≠ v := by
      intro hzeq
      subst hzeq
      exact (delEdge_adj.mp hadj).2 rfl
    have hcard : 3 ≤ Fintype.card V := by
      have hsub : ({u, v, z} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hcard3 : ({u, v, z} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hzv.symm]
        simp [huv.ne, hzu.symm]
      exact hcard3 ▸ Finset.card_le_card hsub
    have hd2 : 2 ≤ d := by
      have hadj_uz : G.Adj u z := delEdge_le G u v hadj
      have hsub : ({v, z} : Finset V) ⊆ G.neighborFinset u := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx <;> rw [hx]
        · exact (G.mem_neighborFinset u v).mpr huv
        · exact (G.mem_neighborFinset u z).mpr hadj_uz
      have hcard2 : ({v, z} : Finset V).card = 2 := Finset.card_pair hzv.symm
      rw [← hreg.degree_eq u, ← G.card_neighborFinset_eq_degree u]
      exact hcard2 ▸ Finset.card_le_card hsub
    exact ⟨⟨z, hzu, hzv⟩, hcard, hd2⟩

private lemma diam_add_one_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.diam + 1 ≤ Fintype.card V := by
  have : Nonempty V := hG.nonempty
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp_path, hp_len⟩ := hG.exists_path_of_dist a b
  have hlen : p.support.length ≤ Fintype.card V := hp_path.support_nodup.length_le_card
  rw [← hab, ← hp_len, ← p.length_support]
  exact hlen

/-- In a connected `d`-regular graph, if deleting an edge `{u, v}` preserves connectedness, then
the minimum coordinate of `principalEigenvector` on `delEdge G u v` is attained at `u` or `v`. -/
theorem delEdge_principalEigenvector_min_at_endpoints {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) {u v : V} (huv : G.Adj u v)
    [DecidableRel (delEdge G u v).Adj] (hdel : (delEdge G u v).Connected) {w : V}
    (hmin : ∀ x : V,
      (delEdge G u v).principalEigenvector w ≤ (delEdge G u v).principalEigenvector x) :
    w = u ∨ w = v := by
  by_contra hne
  rw [not_or] at hne
  rcases hne with ⟨hwu, hwv⟩
  have hlt : delEdge G u v < G := delEdge_lt huv
  have hrho_lt : (delEdge G u v).adjSpectralRadius < (d : ℝ) := by
    rw [← hreg.adjSpectralRadius_eq_of_connected hG]
    exact hG.adjSpectralRadius_lt_of_lt_right hlt
  have hdeg_w : (delEdge G u v).degree w = d := by
    rw [degree_delEdge_of_ne G hwu hwv, hreg.degree_eq w]
  have hsum_le : (d : ℝ) * (delEdge G u v).principalEigenvector w ≤
      (delEdge G u v).adjSpectralRadius * (delEdge G u v).principalEigenvector w := by
    calc
      (d : ℝ) * (delEdge G u v).principalEigenvector w
          = ((delEdge G u v).degree w : ℝ) * (delEdge G u v).principalEigenvector w := by
            rw [hdeg_w]
      _ = ∑ _z ∈ (delEdge G u v).neighborFinset w, (delEdge G u v).principalEigenvector w := by
            rw [Finset.sum_const, nsmul_eq_mul, (delEdge G u v).card_neighborFinset_eq_degree]
      _ ≤ ∑ z ∈ (delEdge G u v).neighborFinset w, (delEdge G u v).principalEigenvector z :=
            Finset.sum_le_sum fun z _ ↦ hmin z
      _ = (delEdge G u v).adjSpectralRadius * (delEdge G u v).principalEigenvector w :=
            hdel.sum_neighborFinset_principalEigenvector w
  have hd_le : (d : ℝ) ≤ (delEdge G u v).adjSpectralRadius :=
    le_of_mul_le_mul_right hsum_le (hdel.principalEigenvector_pos w)
  linarith

/-- If deleting an edge `{u, v}` from a connected `d`-regular graph leaves a connected graph in
which `u` and `v` are at distance strictly less than `c`, then the principal ratio of
`delEdge G u v` is strictly less than `n ^ 2 * (1 + d ^ c)`. -/
theorem delEdge_principalRatio_lt_of_dist_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hG : G.Connected)
    (hreg : G.IsRegularOfDegree d) {u v : V} (huv : G.Adj u v)
    [DecidableRel (delEdge G u v).Adj] (hdel : (delEdge G u v).Connected)
    {c : ℝ} (hdist : ((delEdge G u v).dist u v : ℝ) < c) :
    (delEdge G u v).principalRatio < (Fintype.card V : ℝ) ^ 2 * (1 + (d : ℝ) ^ c) := by
  have _ := Classical.decEq V
  have : Nonempty V := hdel.nonempty
  let q : V → ℝ := (delEdge G u v).principalEigenvector
  obtain ⟨⟨w₀, hw₀u, hw₀v⟩, hcard3, hd2⟩ := exists_third_vertex_and_deg_ge_two hreg huv hdel
  have hmaxdeg : (delEdge G u v).maxDegree = d := by
    refine le_antisymm ?_ ?_
    · refine (delEdge G u v).maxDegree_le_of_forall_degree_le _ fun x ↦ ?_
      exact (degree_delEdge_le G u v x).trans_eq (hreg.degree_eq x)
    · have hdw : (delEdge G u v).degree w₀ = d := by
        rw [degree_delEdge_of_ne G hw₀u hw₀v, hreg.degree_eq w₀]
      exact hdw ▸ (delEdge G u v).degree_le_maxDegree w₀
  have hnreg : ¬ ∃ k : ℕ, (delEdge G u v).IsRegularOfDegree k := by
    rintro ⟨k, hk⟩
    have hdu : (delEdge G u v).degree u = d - 1 := by
      rw [degree_delEdge_left G huv, hreg.degree_eq u]
    have hdw : (delEdge G u v).degree w₀ = d := by
      rw [degree_delEdge_of_ne G hw₀u hw₀v, hreg.degree_eq w₀]
    have hk_u := hk.degree_eq u
    have hk_w := hk.degree_eq w₀
    omega
  have hcgn := cioabaGregoryNikiforov_irregular hdel hnreg
  rw [hmaxdeg] at hcgn
  have hdiam_le : ((delEdge G u v).diam : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast diam_add_one_le_card hdel
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcgn_sq : 1 / (Fintype.card V : ℝ) ^ 2 ≤ (d : ℝ) - (delEdge G u v).adjSpectralRadius := by
    have hdenom : (Fintype.card V : ℝ) * (((delEdge G u v).diam : ℝ) + 1) ≤
        (Fintype.card V : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hdiam_le hcard_pos.le
    have hdenom_pos : 0 < (Fintype.card V : ℝ) * (((delEdge G u v).diam : ℝ) + 1) := by positivity
    exact (one_div_le_one_div_of_le hdenom_pos hdenom).trans hcgn
  let S : ℝ := ∑ i : V, q i
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i _ ↦ hdel.principalEigenvector_pos i) Finset.univ_nonempty
  have hsum_eq : (delEdge G u v).adjSpectralRadius * S = (d : ℝ) * S - q u - q v := by
    have hlhs : (delEdge G u v).adjSpectralRadius * S =
        ∑ i : V, ∑ j ∈ (delEdge G u v).neighborFinset i, q j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hdel.sum_neighborFinset_principalEigenvector i).symm
    have hswap : ∑ i : V, ∑ j ∈ (delEdge G u v).neighborFinset i, q j =
        ∑ j : V, ((delEdge G u v).degree j : ℝ) * q j := by
      have h1 : ∀ i : V, ∑ j ∈ (delEdge G u v).neighborFinset i, q j =
          ∑ j : V, if (delEdge G u v).Adj i j then q j else 0 := fun i ↦ by
        rw [(delEdge G u v).neighborFinset_eq_filter, Finset.sum_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h2 : ∑ i : V, (if (delEdge G u v).Adj i j then q j else 0) =
          ∑ _i ∈ (delEdge G u v).neighborFinset j, q j := by
        rw [(delEdge G u v).neighborFinset_eq_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [(delEdge G u v).adj_comm]
      rw [h2, Finset.sum_const, nsmul_eq_mul, (delEdge G u v).card_neighborFinset_eq_degree]
    have hterm : ∀ j : V, ((delEdge G u v).degree j : ℝ) * q j =
        (d : ℝ) * q j - (if j = u then q u else 0) - (if j = v then q v else 0) := by
      intro j
      by_cases hju : j = u
      · have hdu : (delEdge G u v).degree u = d - 1 := by
          rw [degree_delEdge_left G huv, hreg.degree_eq u]
        rw [hju, hdu, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        simp only [↓reduceIte, huv.ne]
        ring
      · by_cases hjv : j = v
        · have hdv : (delEdge G u v).degree v = d - 1 := by
            rw [degree_delEdge_right G huv, hreg.degree_eq v]
          rw [hjv, hdv, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          simp only [huv.ne', ↓reduceIte]
          ring
        · have hdj : (delEdge G u v).degree j = d := by
            rw [degree_delEdge_of_ne G hju hjv, hreg.degree_eq j]
          rw [hdj]
          simp [hju, hjv]
    rw [hlhs, hswap]
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rfl
  have hS_le : S ≤ (Fintype.card V : ℝ) ^ 2 * (q u + q v) := by
    have hgap : (q u + q v) / S = (d : ℝ) - (delEdge G u v).adjSpectralRadius := by
      rw [div_eq_iff hS_pos.ne']
      linarith
    have hle := (div_le_div_iff₀ (sq_pos_of_pos hcard_pos) hS_pos).mp (hcgn_sq.trans_eq hgap.symm)
    linarith
  obtain ⟨v_max, v_min, hrat, _, hmin⟩ := hdel.exists_max_min_principalRatio
  have hq_max_lt_S : q v_max < S := by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w₁, hw₁⟩ := exists_ne v_max
    have hpair : q v_max + q w₁ ≤ S := by
      have hsub : ({v_max, w₁} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
        hdel.principalEigenvector_nonneg x
      rwa [Finset.sum_pair hw₁.symm] at hle
    linarith [hdel.principalEigenvector_pos w₁]
  have hmin_ep : v_min = u ∨ v_min = v :=
    delEdge_principalEigenvector_min_at_endpoints hG hreg huv hdel hmin
  have hrho_ge_one : 1 ≤ (delEdge G u v).adjSpectralRadius := by
    have hmin_deg : 1 ≤ (delEdge G u v).minDegree :=
      (delEdge G u v).le_minDegree_of_forall_le_degree 1 fun x ↦ by
        by_cases hxu : x = u
        · rw [hxu, degree_delEdge_left G huv, hreg.degree_eq]; omega
        · by_cases hxv : x = v
          · rw [hxv, degree_delEdge_right G huv, hreg.degree_eq]; omega
          · rw [degree_delEdge_of_ne G hxu hxv, hreg.degree_eq]; omega
    exact le_trans (by exact_mod_cast hmin_deg) (delEdge G u v).minDegree_le_adjSpectralRadius
  have hrho_lt_d : (delEdge G u v).adjSpectralRadius < (d : ℝ) := by
    rw [← hreg.adjSpectralRadius_eq_of_connected hG]
    exact hG.adjSpectralRadius_lt_of_lt_right (delEdge_lt huv)
  have hc_pos : 0 < c := by
    have hdist_pos : 0 < (delEdge G u v).dist u v :=
      Nat.pos_of_ne_zero fun h0 ↦ huv.ne ((hdel.dist_eq_zero_iff).mp h0)
    have h1 : (1 : ℝ) ≤ (delEdge G u v).dist u v := by exact_mod_cast hdist_pos
    linarith
  have hstep : ∀ a b : V, v_min = a → q a + q b = q u + q v → ((delEdge G u v).dist a b : ℝ) < c →
      (delEdge G u v).principalRatio < (Fintype.card V : ℝ) ^ 2 * (1 + (d : ℝ) ^ c) := by
    intro a b ha hsum hab
    have hqa_pos : 0 < q a := hdel.principalEigenvector_pos a
    have h1 : (delEdge G u v).principalRatio < S / q a := by
      rw [hrat, ha]
      exact div_lt_div_of_pos_right hq_max_lt_S hqa_pos
    have h2 : S / q a ≤ (Fintype.card V : ℝ) ^ 2 * (1 + q b / q a) := by
      have hS_ab : S ≤ (Fintype.card V : ℝ) ^ 2 * (q a + q b) := hsum ▸ hS_le
      calc
        S / q a ≤ ((Fintype.card V : ℝ) ^ 2 * (q a + q b)) / q a :=
          div_le_div_of_nonneg_right hS_ab hqa_pos.le
        _ = (Fintype.card V : ℝ) ^ 2 * (1 + q b / q a) := by
          field_simp [hqa_pos.ne']
    have h3 : q b / q a ≤ (delEdge G u v).adjSpectralRadius ^ (delEdge G u v).dist a b :=
      hdel.principalEigenvector_div_le_adjSpectralRadius_pow_dist a b
    have h4 : (delEdge G u v).adjSpectralRadius ^ (delEdge G u v).dist a b < (d : ℝ) ^ c := by
      have hr1 : (delEdge G u v).adjSpectralRadius ^ (delEdge G u v).dist a b ≤
          (delEdge G u v).adjSpectralRadius ^ c := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hrho_ge_one hab.le
      have hr2 : (delEdge G u v).adjSpectralRadius ^ c < (d : ℝ) ^ c :=
        Real.rpow_lt_rpow (by linarith) hrho_lt_d hc_pos
      exact hr1.trans_lt hr2
    have h5 : (Fintype.card V : ℝ) ^ 2 * (1 + q b / q a) <
        (Fintype.card V : ℝ) ^ 2 * (1 + (d : ℝ) ^ c) := by
      exact mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hcard_pos)
    exact (h1.trans_le h2).trans h5
  rcases hmin_ep with hvu | hvv
  · exact hstep u v hvu rfl hdist
  · exact hstep v u hvv (add_comm _ _) (by rwa [(delEdge G u v).dist_comm])

/-- If deleting an edge `{u_i, v_i}` from a family of connected `d_i`-regular graphs leaves
connected graphs in which `u_i` and `v_i` have uniformly bounded distance `< c`, then the
principal ratios of `delEdge (G i) (u i) (v i)` are polynomially bounded regardless of the
degrees `d_i`. -/
theorem polyBounded_delEdge_of_bounded_dist {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] {d : ℕ → ℕ}
    (u v : ∀ i, V i) [∀ i, DecidableRel (delEdge (G i) (u i) (v i)).Adj] {c : ℝ}
    (hconn : ∀ i, (G i).Connected) (hreg : ∀ i, (G i).IsRegularOfDegree (d i))
    (hadj : ∀ i, (G i).Adj (u i) (v i))
    (hdel : ∀ i, (delEdge (G i) (u i) (v i)).Connected)
    (hdist : ∀ i, ((delEdge (G i) (u i) (v i)).dist (u i) (v i) : ℝ) < c) :
    IsPolyBoundedSeq (fun i ↦ Fintype.card (V i))
      (fun i ↦ (delEdge (G i) (u i) (v i)).principalRatio) := by
  rw [isPolyBoundedSeq_iff]
  refine ⟨max c 0 + 4, 0, fun i _ ↦ ?_⟩
  have : Nonempty (V i) := (hconn i).nonempty
  have hpr := delEdge_principalRatio_lt_of_dist_lt (hconn i) (hreg i) (hadj i) (hdel i) (hdist i)
  obtain ⟨_, hcard3, _⟩ :=
    exists_third_vertex_and_deg_ge_two (hreg i) (hadj i) (hdel i)
  have hd_lt_n : d i < Fintype.card (V i) := by
    rw [← (hreg i).maxDegree_eq]
    exact (G i).maxDegree_lt_card_verts
  have hn_pos : (0 : ℝ) < Fintype.card (V i) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge2 : (2 : ℝ) ≤ Fintype.card (V i) := by
    exact_mod_cast (by omega : 2 ≤ Fintype.card (V i))
  have hc_pos : 0 < c := by
    have hdist_pos : 0 < (delEdge (G i) (u i) (v i)).dist (u i) (v i) :=
      Nat.pos_of_ne_zero fun h0 ↦ (hadj i).ne (((hdel i).dist_eq_zero_iff).mp h0)
    have h1 : (1 : ℝ) ≤ (delEdge (G i) (u i) (v i)).dist (u i) (v i) := by
      exact_mod_cast hdist_pos
    linarith [hdist i]
  have hd_pow : (d i : ℝ) ^ c ≤ (Fintype.card (V i) : ℝ) ^ (max c 0) := by
    have hle : (d i : ℝ) ^ c ≤ (Fintype.card (V i) : ℝ) ^ c :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hd_lt_n.le) hc_pos.le
    rwa [max_eq_left hc_pos.le]
  have h1_pow : (1 : ℝ) ≤ (Fintype.card (V i) : ℝ) ^ (max c 0) :=
    Real.one_le_rpow (by linarith) (le_max_right c 0)
  have h2_le_sq : (2 : ℝ) ≤ (Fintype.card (V i) : ℝ) ^ 2 := by nlinarith
  have hbound : (Fintype.card (V i) : ℝ) ^ 2 * (1 + (d i : ℝ) ^ c) ≤
      (Fintype.card (V i) : ℝ) ^ (max c 0 + 4) := by
    calc
      (Fintype.card (V i) : ℝ) ^ 2 * (1 + (d i : ℝ) ^ c)
          ≤ (Fintype.card (V i) : ℝ) ^ 2 * (2 * (Fintype.card (V i) : ℝ) ^ (max c 0)) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ (Fintype.card (V i) : ℝ) ^ 2 *
            ((Fintype.card (V i) : ℝ) ^ 2 * (Fintype.card (V i) : ℝ) ^ (max c 0)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right h2_le_sq (by positivity)
      _ = (Fintype.card (V i) : ℝ) ^ (max c 0) * (Fintype.card (V i) : ℝ) ^ (4 : ℝ) := by
            norm_num
            ring
      _ = (Fintype.card (V i) : ℝ) ^ (max c 0 + 4) := by
            rw [← Real.rpow_add hn_pos]
  exact hpr.trans_le hbound

end EdgeRemovalBoundedDistance

/-! ### 3. Multiplicative spectral gap and expanders -/

section Expanders

/-- Alon–Milman spectral diameter bound for any connected finite graph. -/
theorem diam_le_alonMilman_paper {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.diam ≤
      2 * Nat.floor (Real.sqrt (2 * (G.maxDegree : ℝ) / G.algebraicConnectivity) *
        Real.logb 2 (Fintype.card V)) :=
  hG.diam_le_alonMilman

private lemma expander_diam_le {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ} {ε : ℝ}
    (hexp : IsEpsilonExpander G d ε) (hd : 0 < d) :
    (G.diam : ℝ) ≤ 2 * Real.sqrt (2 / ε) * Real.logb 2 (Fintype.card V) := by
  classical
  have hconn : G.Connected := hexp.connected hd
  have : Nonempty V := hconn.nonempty
  have hreg : G.IsRegularOfDegree d := hexp.isRegularOfDegree
  have halon : (G.diam : ℝ) ≤
      2 * (Real.sqrt (2 * (G.maxDegree : ℝ) / G.algebraicConnectivity) *
        Real.logb 2 (Fintype.card V)) := by
    have h1 : (G.diam : ℝ) ≤
        ((2 * Nat.floor (Real.sqrt (2 * (G.maxDegree : ℝ) / G.algebraicConnectivity) *
          Real.logb 2 (Fintype.card V)) : ℕ) : ℝ) := by
      exact_mod_cast hconn.diam_le_alonMilman
    have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card V) := by
      have : Nonempty V := hconn.nonempty
      refine Real.logb_nonneg (by norm_num) ?_
      exact_mod_cast Fintype.card_pos
    have hfl := Nat.floor_le (mul_nonneg
      (Real.sqrt_nonneg (2 * (G.maxDegree : ℝ) / G.algebraicConnectivity)) hlog_nn)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hfl (by norm_num))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have halg_pos : 0 < G.algebraicConnectivity := hexp.algebraicConnectivity_pos hd
  have hratio : 2 * (G.maxDegree : ℝ) / G.algebraicConnectivity ≤ 2 / ε := by
    rw [hreg.maxDegree_eq]
    have h1 : 2 * (d : ℝ) / G.algebraicConnectivity ≤ 2 * (d : ℝ) / (ε * (d : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hexp.eps_pos hd_pos)
        hexp.algebraicConnectivity_ge
    have h2 : 2 * (d : ℝ) / (ε * (d : ℝ)) = 2 / ε := by
      field_simp [hd_pos.ne']
    exact h1.trans_eq h2
  have hsqrt : Real.sqrt (2 * (G.maxDegree : ℝ) / G.algebraicConnectivity) ≤ Real.sqrt (2 / ε) :=
    Real.sqrt_le_sqrt hratio
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card V) := by
    have : Nonempty V := hconn.nonempty
    refine Real.logb_nonneg (by norm_num) ?_
    exact_mod_cast Fintype.card_pos
  have hmul : Real.sqrt (2 * (G.maxDegree : ℝ) / G.algebraicConnectivity) *
      Real.logb 2 (Fintype.card V) ≤ Real.sqrt (2 / ε) * Real.logb 2 (Fintype.card V) :=
    mul_le_mul_of_nonneg_right hsqrt hlog_nn
  linarith

private lemma rpow_logb_swap {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ (C * Real.logb 2 b) = b ^ (C * Real.logb 2 a) := by
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, Real.logb, Real.logb]
  congr 1
  ring

/-- Adding an edge to a `d`-regular `ε`-expander (`0 < d`) produces a graph with principal ratio
at most `n ^ (4 * √(2 / ε) * log₂(d + 1))`. -/
theorem expander_addEdge_principalRatio_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {ε : ℝ} (hexp : IsEpsilonExpander G d ε) (hd : 0 < d) (u v : V)
    [DecidableRel (addEdge G u v).Adj] :
    (addEdge G u v).principalRatio ≤
      (Fintype.card V : ℝ) ^ (4 * Real.sqrt (2 / ε) * Real.logb 2 ((d : ℝ) + 1)) := by
  have _ := Classical.decEq V
  have _ := Classical.decRel G.Adj
  have hconn : G.Connected := hexp.connected hd
  have : Nonempty V := hconn.nonempty
  have hadd : (addEdge G u v).Connected := Connected.addEdge hconn u v
  have hreg : G.IsRegularOfDegree d := hexp.isRegularOfDegree
  have hpr := hadd.principalRatio_le_maxDegree_pow_diam
  have hmax : (addEdge G u v).maxDegree ≤ d + 1 := by
    simpa [hreg.maxDegree_eq] using maxDegree_addEdge_le G u v
  have hdiam_le : (addEdge G u v).diam ≤ G.diam :=
    SimpleGraph.diam_anti_of_ediam_ne_top (le_addEdge G u v)
      (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)
  have hdiam_real : ((addEdge G u v).diam : ℝ) ≤
      4 * Real.sqrt (2 / ε) * Real.logb 2 (Fintype.card V) := by
    have h1 : ((addEdge G u v).diam : ℝ) ≤ G.diam := Nat.cast_le.mpr hdiam_le
    have h2 : (G.diam : ℝ) ≤ 2 * Real.sqrt (2 / ε) * Real.logb 2 (Fintype.card V) :=
      expander_diam_le hexp hd
    have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card V) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
    have hmul_nn : 0 ≤ Real.sqrt (2 / ε) * Real.logb 2 (Fintype.card V) :=
      mul_nonneg (Real.sqrt_nonneg _) hlog_nn
    linarith
  have hbase_le : ((addEdge G u v).maxDegree : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hmax
  have hbase_ge1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hstep1 : ((addEdge G u v).maxDegree : ℝ) ^ (addEdge G u v).diam ≤
      ((d : ℝ) + 1) ^ (addEdge G u v).diam :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hbase_le _
  have hstep2 : ((d : ℝ) + 1) ^ (addEdge G u v).diam ≤
      ((d : ℝ) + 1) ^ (4 * Real.sqrt (2 / ε) * Real.logb 2 (Fintype.card V)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hdiam_real
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hswap := rpow_logb_swap (by linarith : (0 : ℝ) < (d : ℝ) + 1) hcard_pos
    (C := 4 * Real.sqrt (2 / ε))
  exact hpr.trans (hstep1.trans (hstep2.trans_eq hswap))

/-- Deleting a non-bridge edge from a `d`-regular `ε`-expander (`0 < d`) produces a graph with
principal ratio at most `n ^ (4 * √(2 / ε) * log₂(d + 1))`. -/
theorem expander_delEdge_principalRatio_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {ε : ℝ} (hexp : IsEpsilonExpander G d ε) (hd : 0 < d) (u v : V)
    [DecidableRel (delEdge G u v).Adj] (hdel : (delEdge G u v).Connected) :
    (delEdge G u v).principalRatio ≤
      (Fintype.card V : ℝ) ^ (4 * Real.sqrt (2 / ε) * Real.logb 2 ((d : ℝ) + 1)) := by
  have _ := Classical.decEq V
  have _ := Classical.decRel G.Adj
  have : Nonempty V := hdel.nonempty
  have hreg : G.IsRegularOfDegree d := hexp.isRegularOfDegree
  have hpr := hdel.principalRatio_le_maxDegree_pow_diam
  have hmax : (delEdge G u v).maxDegree ≤ d + 1 := by
    have h1 := maxDegree_delEdge_le G u v
    rw [hreg.maxDegree_eq] at h1
    omega
  have hdel_diam : (delEdge G u v).diam ≤ 2 * G.diam := by
    rw [delEdge_def] at hdel ⊢
    exact hdel.diam_deleteEdges_le_two_mul_diam
  have hdiam_real : ((delEdge G u v).diam : ℝ) ≤
      4 * Real.sqrt (2 / ε) * Real.logb 2 (Fintype.card V) := by
    have h1 : ((delEdge G u v).diam : ℝ) ≤ 2 * (G.diam : ℝ) := by exact_mod_cast hdel_diam
    have h2 : (G.diam : ℝ) ≤ 2 * Real.sqrt (2 / ε) * Real.logb 2 (Fintype.card V) :=
      expander_diam_le hexp hd
    linarith
  have hbase_le : ((delEdge G u v).maxDegree : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hmax
  have hbase_ge1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hstep1 : ((delEdge G u v).maxDegree : ℝ) ^ (delEdge G u v).diam ≤
      ((d : ℝ) + 1) ^ (delEdge G u v).diam :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hbase_le _
  have hstep2 : ((d : ℝ) + 1) ^ (delEdge G u v).diam ≤
      ((d : ℝ) + 1) ^ (4 * Real.sqrt (2 / ε) * Real.logb 2 (Fintype.card V)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hbase_ge1 hdiam_real
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hswap := rpow_logb_swap (by linarith : (0 : ℝ) < (d : ℝ) + 1) hcard_pos
    (C := 4 * Real.sqrt (2 / ε))
  exact hpr.trans (hstep1.trans (hstep2.trans_eq hswap))

private lemma expander_exp_le {d D₀ : ℕ} {ε ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε_ge : ε₀ ≤ ε)
    (hd_le : d ≤ D₀) :
    4 * Real.sqrt (2 / ε) * Real.logb 2 ((d : ℝ) + 1) ≤
      4 * Real.sqrt (2 / ε₀) * Real.logb 2 ((D₀ : ℝ) + 1) := by
  have hsqrt : Real.sqrt (2 / ε) ≤ Real.sqrt (2 / ε₀) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) hε₀ hε_ge)
  have hlog : Real.logb 2 ((d : ℝ) + 1) ≤ Real.logb 2 ((D₀ : ℝ) + 1) := by
    rw [Real.logb, Real.logb]
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
    exact Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) d])
      (by exact_mod_cast Nat.succ_le_succ hd_le)
  have hlog_nn : 0 ≤ Real.logb 2 ((d : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hlog hlog_nn (by positivity)

/-- For a family of bounded-degree `ε`-expanders (`0 < d_i ≤ D₀`, `0 < ε₀ ≤ ε_i`), the principal
ratios after adding a single edge are polynomially bounded in vertex count. -/
theorem expander_addEdge_polyBounded {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) (d : ℕ → ℕ) (ε : ℕ → ℝ) (u v : ∀ i, V i)
    [∀ i, DecidableRel (addEdge (G i) (u i) (v i)).Adj]
    {D₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hexp : ∀ i, IsEpsilonExpander (G i) (d i) (ε i))
    (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ D₀) (hε_ge : ∀ i, ε₀ ≤ ε i) :
    IsPolyBoundedSeq (fun i ↦ Fintype.card (V i))
      (fun i ↦ (addEdge (G i) (u i) (v i)).principalRatio) := by
  rw [isPolyBoundedSeq_iff]
  refine ⟨4 * Real.sqrt (2 / ε₀) * Real.logb 2 ((D₀ : ℝ) + 1) + 1, 0, fun i _ ↦ ?_⟩
  have hpr := expander_addEdge_principalRatio_le (hexp i) (hd_pos i) (u i) (v i)
  have hexp_le := expander_exp_le hε₀ (hε_ge i) (hd_le i)
  have hnt : Nontrivial (V i) := (hexp i).nontrivial (hd_pos i)
  have hn_gt1 : (1 : ℝ) < Fintype.card (V i) := by exact_mod_cast Fintype.one_lt_card
  have hrpow_lt : (Fintype.card (V i) : ℝ) ^ (4 * Real.sqrt (2 / ε i) *
      Real.logb 2 ((d i : ℝ) + 1)) <
      (Fintype.card (V i) : ℝ) ^ (4 * Real.sqrt (2 / ε₀) * Real.logb 2 ((D₀ : ℝ) + 1) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt hn_gt1 (by linarith)
  exact hpr.trans_lt hrpow_lt

/-- For a family of bounded-degree `ε`-expanders (`0 < d_i ≤ D₀`, `0 < ε₀ ≤ ε_i`), the principal
ratios after deleting a non-bridge edge are polynomially bounded in vertex count. -/
theorem expander_delEdge_polyBounded {V : ℕ → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) (d : ℕ → ℕ) (ε : ℕ → ℝ) (u v : ∀ i, V i)
    [∀ i, DecidableRel (delEdge (G i) (u i) (v i)).Adj]
    {D₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hexp : ∀ i, IsEpsilonExpander (G i) (d i) (ε i))
    (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ D₀) (hε_ge : ∀ i, ε₀ ≤ ε i)
    (hdel : ∀ i, (delEdge (G i) (u i) (v i)).Connected) :
    IsPolyBoundedSeq (fun i ↦ Fintype.card (V i))
      (fun i ↦ (delEdge (G i) (u i) (v i)).principalRatio) := by
  rw [isPolyBoundedSeq_iff]
  refine ⟨4 * Real.sqrt (2 / ε₀) * Real.logb 2 ((D₀ : ℝ) + 1) + 1, 0, fun i _ ↦ ?_⟩
  have hpr := expander_delEdge_principalRatio_le (hexp i) (hd_pos i) (u i) (v i) (hdel i)
  have hexp_le := expander_exp_le hε₀ (hε_ge i) (hd_le i)
  have hnt : Nontrivial (V i) := (hexp i).nontrivial (hd_pos i)
  have hn_gt1 : (1 : ℝ) < Fintype.card (V i) := by exact_mod_cast Fintype.one_lt_card
  have hrpow_lt : (Fintype.card (V i) : ℝ) ^ (4 * Real.sqrt (2 / ε i) *
      Real.logb 2 ((d i : ℝ) + 1)) <
      (Fintype.card (V i) : ℝ) ^ (4 * Real.sqrt (2 / ε₀) * Real.logb 2 ((D₀ : ℝ) + 1) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt hn_gt1 (by linarith)
  exact hpr.trans_lt hrpow_lt

end Expanders

/-! ### 4. Concrete and infinite-family witnesses -/

private lemma completeBipartiteGraph_props (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin (m + 2)) (Fin (m + 2))).Adj] :
    let G := completeBipartiteGraph (Fin (m + 2)) (Fin (m + 2))
    let H := delEdge G (.inl 0) (.inr 0)
    G.Connected ∧ G.IsRegularOfDegree (m + 2) ∧ H.Connected ∧
      (H.dist (.inl 0) (.inr 0) : ℝ) < 4 := by
  intro G H
  have hadj {i j : Fin (m + 2)} (hij : i ≠ 0 ∨ j ≠ 0) : H.Adj (.inl i) (.inr j) :=
    delEdge_adj.mpr ⟨by simp [G], fun e ↦ by
      rw [Sym2.eq_iff] at e; rcases e with ⟨hi, hj⟩ | ⟨h, _⟩
      · exact hij.elim (fun h ↦ h (Sum.inl.inj hi)) (fun h ↦ h (Sum.inr.inj hj))
      · cases h⟩
  have hr : ∀ x, H.Reachable x (.inl 1) := by
    rintro (i | j)
    · exact (hadj (Or.inr Fin.zero_ne_one.symm) : H.Adj (.inl i) (.inr 1)).reachable.trans
        (hadj (Or.inl Fin.zero_ne_one.symm)).symm.reachable
    · exact (hadj (Or.inl Fin.zero_ne_one.symm)).symm.reachable
  have hH : H.Connected := SimpleGraph.Connected.mk fun x y ↦ (hr x).trans (hr y).symm
  have hreg : G.IsRegularOfDegree (m + 2) := fun x ↦ by
    rw [← G.card_neighborFinset_eq_degree]; rcases x with i | j
    · rw [show G.neighborFinset (.inl i) = Finset.univ.image Sum.inr from by
        ext z; rcases z with _ | _ <;> simp [G],
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    · rw [show G.neighborFinset (.inr j) = Finset.univ.image Sum.inl from by
        ext z; rcases z with _ | _ <;> simp [G],
        Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  exact ⟨hH.mono (delEdge_le G (.inl 0) (.inr 0)), hreg, hH, by
    exact_mod_cast Nat.lt_succ_of_le (SimpleGraph.dist_le (.cons
      (hadj (Or.inr Fin.zero_ne_one.symm)) (.cons (hadj (Or.inl Fin.zero_ne_one.symm) :
        H.Adj (.inl 1) (.inr 1)).symm (.cons (hadj (Or.inl Fin.zero_ne_one.symm)) .nil))))⟩

/-- Non-degenerate expander witness on `K_{3,3}` (`ε = 1 / 2`, `3`-regular, non-complete). -/
theorem expander_k33_witness :
    let G := completeBipartiteGraph (Fin 3) (Fin 3)
    let _ := Classical.decRel G.Adj
    G.Connected ∧ IsEpsilonExpander G 3 (1 / 2) ∧ (delEdge G (.inl 0) (.inr 0)).Connected ∧
      (addEdge G (.inl 0) (.inl 1)).principalRatio ≤ (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) ^
        (4 * Real.sqrt (2 / (1 / 2 : ℝ)) * Real.logb 2 ((3 : ℝ) + 1)) ∧
      (delEdge G (.inl 0) (.inr 0)).principalRatio ≤ (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) ^
        (4 * Real.sqrt (2 / (1 / 2 : ℝ)) * Real.logb 2 ((3 : ℝ) + 1)) := by
  intro G _
  have hdel := (@completeBipartiteGraph_props 1 (Classical.decRel _)).2.2.1
  have hexp : IsEpsilonExpander G 3 (1 / 2) := by
    classical
    have h3 : (3 : ℝ) ≤ G.algebraicConnectivity := by
      rw [SimpleGraph.algebraicConnectivity_def]
      refine le_csInf ?_ ?_
      · obtain ⟨y₀, h1, h0, _⟩ := SimpleGraph.exists_unit_eigenvector_algebraicConnectivity G
        exact ⟨_, y₀, h1, h0, rfl⟩
      · rintro r ⟨y, hy1, hy0, rfl⟩
        have hhalf : (1 / 2 : ℝ) * (∑ x : Fin 3 ⊕ Fin 3, ∑ z : Fin 3 ⊕ Fin 3,
              if G.Adj x z then (y x - y z) ^ 2 else 0) =
            ∑ i : Fin 3, ∑ j : Fin 3, (y (.inl i) - y (.inr j)) ^ 2 := by
          simp only [Fintype.sum_sum_type, G, completeBipartiteGraph_adj, Sum.isLeft_inl,
            Sum.isRight_inl, Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true, and_false,
            and_true, false_or, or_false, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add]
          have hs : ∑ j : Fin 3, ∑ i : Fin 3, (y (.inr j) - y (.inl i)) ^ 2 =
              ∑ i : Fin 3, ∑ j : Fin 3, (y (.inl i) - y (.inr j)) ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          linarith
        have hinner : (∑ i : Fin 3, ∑ j : Fin 3, (y (.inl i) - y (.inr j)) ^ 2) =
            3 * (∑ i : Fin 3, y (.inl i) ^ 2) + 3 * (∑ j : Fin 3, y (.inr j) ^ 2) -
              2 * (∑ i : Fin 3, y (.inl i)) * (∑ j : Fin 3, y (.inr j)) := by
          simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        have hB : ∑ j : Fin 3, y (.inr j) = -∑ i : Fin 3, y (.inl i) := by
          rw [Fintype.sum_sum_type] at hy0; linarith
        have hquad : ∑ i : Fin 3, ∑ j : Fin 3, (y (.inl i) - y (.inr j)) ^ 2 =
            3 * (∑ x : Fin 3 ⊕ Fin 3, y x ^ 2) + 2 * (∑ i : Fin 3, y (.inl i)) ^ 2 := by
          rw [hinner, Fintype.sum_sum_type (fun x ↦ y x ^ 2), hB]; ring
        rw [hhalf, hquad, hy1]; linarith [sq_nonneg (∑ i : Fin 3, y (.inl i))]
    rw [isEpsilonExpander_iff]; exact ⟨by norm_num, by norm_num,
      (completeBipartiteGraph_props 1).2.1, by rw [Nat.cast_ofNat]; linarith⟩
  have hadd := expander_addEdge_principalRatio_le hexp (by norm_num) (.inl 0) (.inl 1)
  have hdelp := expander_delEdge_principalRatio_le hexp (by norm_num) (.inl 0) (.inr 0) hdel
  rw [Nat.cast_ofNat] at hadd hdelp; exact ⟨hdel.mono (delEdge_le G (.inl 0) (.inr 0)), hexp,
    hdel, (SimpleGraph.principalRatio_congr _ _).trans_le hadd,
    (SimpleGraph.principalRatio_congr _ _).trans_le hdelp⟩

/-- Infinite-family witness `K_{i + 3, i + 3}` for `delEdge` bounded distance and linear degree. -/
theorem polyBounded_delEdge_bipartite_witness :
    let G : ∀ i, SimpleGraph (Fin (i + 3) ⊕ Fin (i + 3)) :=
      fun i ↦ completeBipartiteGraph (Fin (i + 3)) (Fin (i + 3))
    let _ : ∀ i, DecidableRel (G i).Adj := fun i ↦ Classical.decRel (G i).Adj
    (∀ i, (G i).Connected) ∧ (∀ i, (G i).IsRegularOfDegree (i + 3)) ∧
      (∀ i, (G i).Adj (.inl 0) (.inr 0)) ∧ (∀ i, (delEdge (G i) (.inl 0) (.inr 0)).Connected) ∧
      (∀ i, ((delEdge (G i) (.inl 0) (.inr 0)).dist (.inl 0) (.inr 0) : ℝ) < 4) ∧
      IsPolyBoundedSeq (fun i ↦ Fintype.card (Fin (i + 3) ⊕ Fin (i + 3)))
        (fun i ↦ (delEdge (G i) (.inl 0) (.inr 0)).principalRatio) ∧
      IsPolyBoundedSeq (fun i ↦ Fintype.card (Fin (i + 3) ⊕ Fin (i + 3)))
        (fun i ↦ (addEdge (G i) (.inl 0) (.inl 1)).principalRatio) := by
  intro G _
  have hp i := completeBipartiteGraph_props (i + 1)
  exact ⟨fun i ↦ (hp i).1, fun i ↦ (hp i).2.1, fun i ↦ by simp [G],
    fun i ↦ (hp i).2.2.1, fun i ↦ (hp i).2.2.2,
    (polyBounded_delEdge_of_bounded_dist G (fun _ ↦ .inl 0) (fun _ ↦ .inr 0) (fun i ↦ (hp i).1)
      (fun i ↦ (hp i).2.1) (fun i ↦ by simp [G]) (fun i ↦ (hp i).2.2.1)
      (fun i ↦ (hp i).2.2.2)).of_eventually_le (N₀ := 0)
      fun i _ ↦ (SimpleGraph.principalRatio_congr _ _).le,
    (polyBounded_addEdge_of_linear_degree G (fun _ ↦ .inl 0) (fun _ ↦ .inl 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (fun i ↦ (hp i).1) (fun i ↦ (hp i).2.1)
      (fun i ↦ by rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]; linarith)
      ⟨0, fun i _ ↦ by rw [Fintype.card_sum, Fintype.card_fin]; omega⟩).of_eventually_le
      (N₀ := 0) fun i _ ↦ (SimpleGraph.principalRatio_congr _ _).le⟩

end Papers.arxiv_2107_14421
