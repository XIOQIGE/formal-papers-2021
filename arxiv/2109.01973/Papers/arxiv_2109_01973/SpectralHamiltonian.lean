module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li and Yuejian Peng,
   "Sufficient spectral conditions for graphs being k-edge-Hamiltonian or k-Hamiltonian",
   arXiv:2109.01973 (https://arxiv.org/abs/2109.01973; final revised version 2021-12-20;
   published in Linear and Multilinear Algebra 71 (13) (2023), 2093-2113,
   DOI: 10.1080/03081087.2022.2093321). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2109_01973.EdgeStability
public import Papers.arxiv_2109_01973.ExtremalDeletionFamilies
public import Papers.arxiv_2109_01973.SignlessDeletionBound
public import Papers.arxiv_2109_01973.SubgraphSpectrum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Conditions for $k$-Edge-Hamiltonian and $k$-Hamiltonian Graphs

This module formalizes the main spectral theorems and corollaries in Sections 1.2, 2, 3, and 4 of
Yongtao Li and Yuejian Peng, *Sufficient spectral conditions for graphs being $k$-edge-Hamiltonian
or $k$-Hamiltonian* (`arXiv:2109.01973`, final revised version 2021-12-20), proved under standard
Lean axioms inside `namespace Papers.arxiv_2109_01973`:

1. **Spectral upper bounds (`\label{thm31}` and `\label{thmFY}`)**:
   - Hong–Shu–Fang (2001) / Nikiforov (2002) minimum-degree adjacency spectral radius upper bound;
   - Feng–Yu (2009) edge-count signless Laplacian spectral radius upper bound.
2. **Adjacency spectral conditions for $k$-edge-Hamiltonicity (Theorem 2.1 `\label{thm21}` &
   Corollary 2.2)** and their $k = 0$ specializations (Nikiforov 2016 Theorem 1.6
   `\label{thmniki}` and Li–Ning 2016 Theorem 1.4 `\label{thmln16a}`).
3. **Signless Laplacian spectral conditions for $k$-edge-Hamiltonicity (Theorem 2.3
   `\label{thm23}` & Corollary 2.4)** and their $k = 0$ specializations (Li–Liu–Peng 2018
   Theorem 1.7 `\label{thmllp}` and Li–Ning 2016 Theorem 1.5 `\label{thmln16b}`).
4. **Adjacency spectral conditions for $k$-Hamiltonicity (Theorem 2.5 `\label{thm25}` &
   Corollary 2.6)** and **signless Laplacian spectral conditions for $k$-Hamiltonicity
   (Theorem 2.7 `\label{thm27}` & Corollary 2.8)**.

## Main declarations

* `adjSpectralRadius_le_hongShuFang_minDegree`: Theorem 3.1.
* `signlessLapSpectralRadius_le_fengYu`: Theorem 3.2.
* `isKEdgeHamiltonian_or_iso_of_adjSpectralRadius_ge`: Theorem 2.1.
* `isKEdgeHamiltonian_or_iso_HGraph_of_adjSpectralRadius_ge`: Corollary 2.2.
* `isKEdgeHamiltonian_or_mem_family1_of_signlessLapSpectralRadius_ge`:
  Theorem 2.3.
* `isKEdgeHamiltonian_or_iso_HGraph_of_signlessLapSpectralRadius_ge`: Corollary 2.4.
* `isKHamiltonian_or_iso_of_adjSpectralRadius_ge`: Theorem 2.5.
* `isKHamiltonian_or_iso_HGraph_of_adjSpectralRadius_ge`: Corollary 2.6.
* `isKHamiltonian_or_mem_family1_of_signlessLapSpectralRadius_ge`: Theorem 2.7.
* `isKHamiltonian_or_iso_HGraph_of_signlessLapSpectralRadius_ge`: Corollary 2.8.

## Source correspondence

Corresponds to `Final-Revised-Li-Peng-k-Hamiltonian-2021-12-20.tex`
(`arXiv:2109.01973`, Section 1.2 Theorems 1.4–1.7, Section 2 Theorems 2.1–2.7 & Corollaries
2.2–2.8, Section 3 Theorems 3.1–3.2, and Section 4 proofs).

## Formalization Notes

None in the statements formalized in this module (see `README.md#formalization-notes` for
Lemma 4.1 on $\mathcal{L}_{n,k,\delta}^{(1)}$ with $k \ge 1$).
-/

@[expose] public section

namespace Papers.arxiv_2109_01973

open Finset SimpleGraph

/-! ### 1. Spectral Radius Upper Bounds (Theorems 3.1 and 3.2) and Edge-Count Bridges -/

section SpectralUpperBounds

/-- **Theorem 3.1 (`\label{thm31}`, Hong–Shu–Fang 2001; Nikiforov 2002)**: for every finite simple
graph `G` on `n` vertices with minimum degree `δ ≤ G.minDegree`,
`G.adjSpectralRadius ≤ ((δ : ℝ) - 1 + Real.sqrt (8 * e(G) - 4 * δ * n + (δ + 1) ^ 2)) / 2`. -/
theorem adjSpectralRadius_le_hongShuFang_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ} (hmin : δ ≤ G.minDegree) :
    G.adjSpectralRadius ≤
      (((δ : ℝ) - 1 +
        Real.sqrt (8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (Fintype.card V : ℝ) +
          ((δ : ℝ) + 1) ^ 2)) / 2) := by
  have h := G.adjSpectralRadius_le_hongShuFang (r := δ) fun v ↦
    hmin.trans (G.minDegree_le_degree v)
  have hcast :
      (((δ : ℝ) + 1) ^ 2 +
        4 * (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) * (δ : ℝ))) =
      8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (Fintype.card V : ℝ) + ((δ : ℝ) + 1) ^ 2 := by
    ring
  rwa [hcast] at h

/-- **Theorem 3.2 (`\label{thmFY}`, Feng–Yu 2009)**: for every finite simple graph `G` on `n ≥ 2`
vertices, `G.signlessLapSpectralRadius ≤ 2 * G.edgeFinset.card / (n - 1) + n - 2`. -/
theorem signlessLapSpectralRadius_le_fengYu {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    G.signlessLapSpectralRadius ≤
      2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2 :=
  G.signlessLapSpectralRadius_le_two_mul_card_edgeFinset_div_card_sub_one_add (by omega)

private lemma two_mul_choose_two_eq (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma adj_threshold_ge_bounds {k δ n : ℕ} (hk : k + 2 ≤ δ)
    (hn : 2 * (δ + 1) * (δ * (δ - k) + (δ - k) ^ 2 + 2) + δ + 2 ≤ n) :
    8 * δ + 10 ≤ n ∧ (δ + 3) ^ 2 + 1 ≤ n := by
  have hδ2 : 2 ≤ δ := by omega
  have hd : 2 ≤ δ - k := by omega
  have h1 : 2 * δ + 6 ≤ δ * (δ - k) + (δ - k) ^ 2 + 2 := by nlinarith
  have h2 : 2 * (δ + 1) * (2 * δ + 6) + δ + 2 ≤ n := by nlinarith
  have h3 : 8 * δ + 10 ≤ 2 * (δ + 1) * (2 * δ + 6) + δ + 2 := by nlinarith
  have h4 : (δ + 3) ^ 2 + 1 ≤ 2 * (δ + 1) * (2 * δ + 6) + δ + 2 := by nlinarith
  exact ⟨by omega, by omega⟩

private lemma card_edgeFinset_HGraph_succ_lt_of_adjSpectralRadius_ge
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k δ : ℕ} (hk : k + 2 ≤ δ)
    (hn : 2 * (δ + 1) * (δ * (δ - k) + (δ - k) ^ 2 + 2) + δ + 2 ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hρ : (Fintype.card V : ℝ) - (δ : ℝ) + (k : ℝ) - 1 ≤ G.adjSpectralRadius) :
    (HGraph (Fintype.card V) k (δ + 1)).edgeFinset.card < G.edgeFinset.card := by
  set n := Fintype.card V
  obtain ⟨hn8, hnsq⟩ := adj_threshold_ge_bounds hk hn
  have hhsf := adjSpectralRadius_le_hongShuFang_minDegree hmin
  have hle_sqrt :
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - ((δ : ℝ) - 1) ≤
        Real.sqrt (8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (n : ℝ) + ((δ : ℝ) + 1) ^ 2) := by
    linarith
  have hkR : (k : ℝ) + 2 ≤ (δ : ℝ) := by exact_mod_cast hk
  have hn8R : 8 * (δ : ℝ) + 10 ≤ (n : ℝ) := by exact_mod_cast hn8
  have hpos_lhs : 0 < 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - ((δ : ℝ) - 1) := by linarith
  have hrad_nn :
      0 ≤ 8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (n : ℝ) + ((δ : ℝ) + 1) ^ 2 := by
    by_contra hneg
    push Not at hneg
    rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hle_sqrt
    linarith
  have hsq_le :
      (2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - ((δ : ℝ) - 1)) ^ 2 ≤
        8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (n : ℝ) + ((δ : ℝ) + 1) ^ 2 := by
    calc (2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - ((δ : ℝ) - 1)) ^ 2
        ≤ (Real.sqrt
            (8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (n : ℝ) + ((δ : ℝ) + 1) ^ 2)) ^ 2 :=
          sq_le_sq.mpr
            (by rw [abs_of_pos hpos_lhs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hle_sqrt)
      _ = 8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (n : ℝ) + ((δ : ℝ) + 1) ^ 2 :=
          Real.sq_sqrt hrad_nn
  have hH_card : (HGraph n k (δ + 1)).edgeFinset.card =
      (n - (δ + 1) + k).choose 2 + (δ + 1) * (δ + 1 - k) :=
    card_edgeFinset_HGraph (by omega) (by omega)
  have hH2 : 2 * (HGraph n k (δ + 1)).edgeFinset.card =
      (n - δ + k - 1) * (n - δ + k - 2) + 2 * (δ + 1) * (δ + 1 - k) := by
    rw [hH_card, mul_add, two_mul_choose_two_eq]
    have h1 : n - (δ + 1) + k = n - δ + k - 1 := by omega
    rw [h1, show n - δ + k - 1 - 1 = n - δ + k - 2 by omega, mul_assoc]
  have hH_real : 8 * ((HGraph n k (δ + 1)).edgeFinset.card : ℝ) =
      4 * (((n - δ + k - 1 : ℕ) : ℝ) * ((n - δ + k - 2 : ℕ) : ℝ) +
        2 * ((δ : ℝ) + 1) * (((δ + 1 - k : ℕ) : ℝ))) := by
    have hcast : ((2 * (HGraph n k (δ + 1)).edgeFinset.card : ℕ) : ℝ) =
        (((n - δ + k - 1) * (n - δ + k - 2) + 2 * (δ + 1) * (δ + 1 - k) : ℕ) : ℝ) :=
      congrArg Nat.cast hH2
    push_cast at hcast
    linarith
  rw [Nat.cast_sub (by omega : 1 ≤ n - δ + k), Nat.cast_sub (by omega : 2 ≤ n - δ + k),
    Nat.cast_add, Nat.cast_sub (by omega : δ ≤ n),
    Nat.cast_sub (by omega : k ≤ δ + 1)] at hH_real
  push_cast at hH_real
  have hnsqR : ((δ : ℝ) + 3) ^ 2 + 1 ≤ (n : ℝ) := by exact_mod_cast hnsq
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg δ
  have hquad_pos : 0 < 4 * (δ : ℝ) * (k : ℝ) + 16 * (k : ℝ) +
      4 * ((n : ℝ) - ((δ : ℝ) + 3) ^ 2 - 1) + 4 * (n : ℝ) + 8 := by
    nlinarith
  have hlt_real : ((HGraph n k (δ + 1)).edgeFinset.card : ℝ) < (G.edgeFinset.card : ℝ) := by
    linarith
  exact_mod_cast hlt_real

private lemma signless_threshold_ge_bounds {k δ n : ℕ} (hk : k + 2 ≤ δ)
    (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n) :
    8 * δ + 10 ≤ n ∧ 2 * δ + 1 ≤ n + k := by
  have hδ2 : 2 ≤ δ := by omega
  have h1 : 16 ≤ (δ + 2) ^ 2 := by nlinarith
  have h2 : (δ + 2) ^ 2 ≤ (δ + 2) ^ 4 := by nlinarith
  have h3 : 8 * δ + 10 ≤ 2 * (δ + 2) ^ 4 + 20 := by nlinarith
  exact ⟨by omega, by omega⟩

private lemma card_edgeFinset_HGraph_succ_lt_of_signlessLapSpectralRadius_ge
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k δ : ℕ} (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ Fintype.card V)
    (hq : 2 * ((Fintype.card V : ℝ) - (δ : ℝ) + (k : ℝ) - 1) ≤ G.signlessLapSpectralRadius) :
    (HGraph (Fintype.card V) k (δ + 1)).edgeFinset.card < G.edgeFinset.card := by
  set n := Fintype.card V
  obtain ⟨hn8, _⟩ := signless_threshold_ge_bounds hk hn
  have hfy := signlessLapSpectralRadius_le_fengYu (G := G) (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hdiv_ge : (n : ℝ) - 2 * (δ : ℝ) + 2 * (k : ℝ) ≤
      2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) := by linarith
  have hmul_ge : ((n : ℝ) - 2 * (δ : ℝ) + 2 * (k : ℝ)) * ((n : ℝ) - 1) ≤
      2 * (G.edgeFinset.card : ℝ) :=
    (le_div_iff₀ hn1_pos).mp hdiv_ge
  have hH_card : (HGraph n k (δ + 1)).edgeFinset.card =
      (n - (δ + 1) + k).choose 2 + (δ + 1) * (δ + 1 - k) :=
    card_edgeFinset_HGraph (by omega) (by omega)
  have hH2 : 2 * (HGraph n k (δ + 1)).edgeFinset.card =
      (n - δ + k - 1) * (n - δ + k - 2) + 2 * (δ + 1) * (δ + 1 - k) := by
    rw [hH_card, mul_add, two_mul_choose_two_eq]
    have h1 : n - (δ + 1) + k = n - δ + k - 1 := by omega
    rw [h1, show n - δ + k - 1 - 1 = n - δ + k - 2 by omega, mul_assoc]
  have hH_real : 2 * ((HGraph n k (δ + 1)).edgeFinset.card : ℝ) =
      ((n - δ + k - 1 : ℕ) : ℝ) * ((n - δ + k - 2 : ℕ) : ℝ) +
        2 * ((δ : ℝ) + 1) * (((δ + 1 - k : ℕ) : ℝ)) := by
    have hcast : ((2 * (HGraph n k (δ + 1)).edgeFinset.card : ℕ) : ℝ) =
        (((n - δ + k - 1) * (n - δ + k - 2) + 2 * (δ + 1) * (δ + 1 - k) : ℕ) : ℝ) :=
      congrArg Nat.cast hH2
    push_cast at hcast
    exact hcast
  rw [Nat.cast_sub (by omega : 1 ≤ n - δ + k), Nat.cast_sub (by omega : 2 ≤ n - δ + k),
    Nat.cast_add, Nat.cast_sub (by omega : δ ≤ n),
    Nat.cast_sub (by omega : k ≤ δ + 1)] at hH_real
  push_cast at hH_real
  have hkR : (k : ℝ) + 2 ≤ (δ : ℝ) := by exact_mod_cast hk
  have hnR : 2 * ((δ : ℝ) + 2) ^ 4 + 20 ≤ (n : ℝ) := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg δ
  have hpow4 : ((δ : ℝ) + 2) ^ 2 ≤ ((δ : ℝ) + 2) ^ 4 := by
    have h1 : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
    have hsq : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    nlinarith
  have hquad_pos : 0 < 2 * (n : ℝ) - 3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ) * (k : ℝ) -
      5 * (δ : ℝ) - (k : ℝ) ^ 2 + 3 * (k : ℝ) - 4 := by
    nlinarith
  have hlt_real : ((HGraph n k (δ + 1)).edgeFinset.card : ℝ) < (G.edgeFinset.card : ℝ) := by
    linarith
  exact_mod_cast hlt_real

private lemma isSpanningSubgraphOf_of_isInHFamily1 {n k δ : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : IsInHFamily1 n k δ G) : IsSpanningSubgraphOf G (HGraph n k δ) := by
  obtain ⟨E', -, -, ⟨iso⟩⟩ := hG
  exact (Iso.isSpanningSubgraphOf iso).mono_right (deleteEdges_le _)

private lemma isSpanningSubgraphOf_of_isInLFamily1 {n k δ : ℕ} {V : Type*} {G : SimpleGraph V}
    (hG : IsInLFamily1 n k δ G) : IsSpanningSubgraphOf G (LGraph n k δ) := by
  obtain ⟨E', -, -, ⟨iso⟩⟩ := hG
  exact (Iso.isSpanningSubgraphOf iso).mono_right (deleteEdges_le _)

private lemma iso_HGraph_of_isSpanningSubgraphOf_and_signlessLap_ge
    {n k δ : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : 1 ≤ δ) (hsub : IsSpanningSubgraphOf G (HGraph n k δ))
    (hq : (HGraph n k δ).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    Nonempty (G ≃g HGraph n k δ) := by
  classical
  by_contra hnot
  have hne_card : G.edgeFinset.card ≠ (HGraph n k δ).edgeFinset.card := fun hcard ↦
    hnot (hsub.iso_of_card_edgeFinset_eq hcard)
  obtain ⟨e, he⟩ := hsub
  let G' := G.comap e.symm
  have hle : G' ≤ HGraph n k δ := fun a b hab ↦ by simpa [G'] using he hab
  have hcard_eq : G'.edgeFinset.card = G.edgeFinset.card :=
    (Iso.comap e.symm G).card_edgeFinset_eq
  have hne : G' ≠ HGraph n k δ := fun heq ↦ hne_card <|
    hcard_eq.symm.trans (congrArg Finset.card (Finset.ext fun s ↦ by
      simp [SimpleGraph.mem_edgeFinset, heq]))
  have hlt := Connected.signlessLapSpectralRadius_lt_of_lt_right
    (connected_HGraph hδ) (lt_of_le_of_ne hle hne)
  have hG_eq : G'.signlessLapSpectralRadius = G.signlessLapSpectralRadius :=
    (Iso.comap e.symm G).signlessLapSpectralRadius_eq
  linarith

private lemma adjSpectralRadius_le_of_isSpanningSubgraphOf {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hsub : IsSpanningSubgraphOf G H) :
    G.adjSpectralRadius ≤ H.adjSpectralRadius := by
  classical
  obtain ⟨e, he⟩ := hsub
  have hle : G.comap e.symm ≤ H := fun a b hab ↦ by simpa using he hab
  exact (Iso.comap e.symm G).adjSpectralRadius_eq.symm.trans_le (adjSpectralRadius_mono hle)

private lemma iso_HGraph_of_isSpanningSubgraphOf_and_adj_ge
    {n k δ : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : 1 ≤ δ) (hsub : IsSpanningSubgraphOf G (HGraph n k δ))
    (hρ : (HGraph n k δ).adjSpectralRadius ≤ G.adjSpectralRadius) :
    Nonempty (G ≃g HGraph n k δ) := by
  classical
  by_contra hnot
  have hne_card : G.edgeFinset.card ≠ (HGraph n k δ).edgeFinset.card := fun hcard ↦
    hnot (hsub.iso_of_card_edgeFinset_eq hcard)
  obtain ⟨e, he⟩ := hsub
  let G' := G.comap e.symm
  have hle : G' ≤ HGraph n k δ := fun a b hab ↦ by simpa [G'] using he hab
  have hcard_eq : G'.edgeFinset.card = G.edgeFinset.card :=
    (Iso.comap e.symm G).card_edgeFinset_eq
  have hne : G' ≠ HGraph n k δ := fun heq ↦ hne_card <|
    hcard_eq.symm.trans (congrArg Finset.card (Finset.ext fun s ↦ by
      simp [SimpleGraph.mem_edgeFinset, heq]))
  have hlt := (connected_HGraph hδ).adjSpectralRadius_lt_of_lt_right (lt_of_le_of_ne hle hne)
  have hG_eq : G'.adjSpectralRadius = G.adjSpectralRadius :=
    (Iso.comap e.symm G).adjSpectralRadius_eq
  linarith

end SpectralUpperBounds

/-! ### 2. Spectral Conditions for $k$-Edge-Hamiltonicity (Theorem 2.1 – Corollary 2.4) -/

section SpectralKEdgeHamiltonian

/-- **Theorem 2.1**: let `k + 2 ≤ δ` and
`2 * (δ + 1) * (δ * (δ - k) + (δ - k) ^ 2 + 2) + δ + 2 ≤ n`. If `G` is an `n`-vertex simple graph
with minimum degree `δ ≤ G.minDegree` and `(n : ℝ) - δ + k - 1 ≤ G.adjSpectralRadius`, then either
`G` is `k`-edge-Hamiltonian or `G` is isomorphic to `HGraph n k δ` or `LGraph n k δ`. -/
theorem isKEdgeHamiltonian_or_iso_of_adjSpectralRadius_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k δ : ℕ} (hk : k + 2 ≤ δ)
    (hn : 2 * (δ + 1) * (δ * (δ - k) + (δ - k) ^ 2 + 2) + δ + 2 ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hρ : (Fintype.card V : ℝ) - (δ : ℝ) + (k : ℝ) - 1 ≤ G.adjSpectralRadius) :
    IsKEdgeHamiltonian G k ∨
      Nonempty (G ≃g HGraph (Fintype.card V) k δ) ∨
      Nonempty (G ≃g LGraph (Fintype.card V) k δ) := by
  obtain ⟨hn8, _⟩ := adj_threshold_ge_bounds hk hn
  have hedge := card_edgeFinset_HGraph_succ_lt_of_adjSpectralRadius_ge hk hn hmin hρ
  rcases isKEdgeHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt
      (by omega) (by omega) hmin hedge with hEH | hH | hL
  · exact .inl hEH
  · right
    by_contra hnot
    have hlt := adjSpectralRadius_lt_of_isSpanningSubgraphOf_HGraph_or_LGraph
      (by omega) hn (.inl hH) hmin hnot
    linarith
  · right
    by_contra hnot
    have hlt := adjSpectralRadius_lt_of_isSpanningSubgraphOf_HGraph_or_LGraph
      (by omega) hn (.inr hL) hmin hnot
    linarith

/-- **Corollary 2.2**: under the same hypotheses on `k, δ, n` and `δ ≤ G.minDegree`, if
`(HGraph n k δ).adjSpectralRadius ≤ G.adjSpectralRadius`, then either `G` is `k`-edge-Hamiltonian
or `G` is isomorphic to `HGraph n k δ`. -/
theorem isKEdgeHamiltonian_or_iso_HGraph_of_adjSpectralRadius_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k δ : ℕ} (hk : k + 2 ≤ δ)
    (hn : 2 * (δ + 1) * (δ * (δ - k) + (δ - k) ^ 2 + 2) + δ + 2 ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hρ : (HGraph (Fintype.card V) k δ).adjSpectralRadius ≤ G.adjSpectralRadius) :
    IsKEdgeHamiltonian G k ∨ Nonempty (G ≃g HGraph (Fintype.card V) k δ) := by
  set n := Fintype.card V
  obtain ⟨_, hnsq⟩ := adj_threshold_ge_bounds hk hn
  have hn2δ : 2 * δ ≤ n + k := by nlinarith
  have hH_gt : (n : ℝ) - (δ : ℝ) + (k : ℝ) - 1 < (HGraph n k δ).adjSpectralRadius :=
    sub_one_lt_adjSpectralRadius_HGraph (by omega) hn2δ
  rcases isKEdgeHamiltonian_or_iso_of_adjSpectralRadius_ge hk hn hmin (hH_gt.le.trans hρ) with
    hEH | hH | ⟨⟨isoL⟩⟩
  · exact .inl hEH
  · exact .inr hH
  · exfalso
    have hLH := adjSpectralRadius_LGraph_lt_HGraph (n := n) (k := k) (δ := δ) hk hn2δ
    have hG_eq : G.adjSpectralRadius = (LGraph n k δ).adjSpectralRadius :=
      isoL.adjSpectralRadius_eq
    linarith

/-- **Theorem 2.3**: let `k + 2 ≤ δ` and `2 * (δ + 2) ^ 4 + 20 ≤ n`. If `G` is
an `n`-vertex simple graph with minimum degree `δ ≤ G.minDegree` and
`2 * ((n : ℝ) - δ + k - 1) ≤ G.signlessLapSpectralRadius`, then either `G` is
`k`-edge-Hamiltonian or `G` belongs to `IsInHFamily1 n k δ` or `IsInLFamily1 n k δ`. -/
theorem isKEdgeHamiltonian_or_mem_family1_of_signlessLapSpectralRadius_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k δ : ℕ} (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hq : 2 * ((Fintype.card V : ℝ) - (δ : ℝ) + (k : ℝ) - 1) ≤ G.signlessLapSpectralRadius) :
    IsKEdgeHamiltonian G k ∨
      IsInHFamily1 (Fintype.card V) k δ G ∨
      IsInLFamily1 (Fintype.card V) k δ G := by
  obtain ⟨hn8, _⟩ := signless_threshold_ge_bounds hk hn
  have hedge := card_edgeFinset_HGraph_succ_lt_of_signlessLapSpectralRadius_ge hk hn hq
  rcases isKEdgeHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt
      (by omega) (by omega) hmin hedge with hEH | hH | hL
  · exact .inl hEH
  · rcases isInHFamily1_or_isInHFamily2_of_isSpanningSubgraphOf_HGraph hH hmin with h1 | h2
    · exact .inr (.inl h1)
    · exfalso
      have hlt := signlessLapSpectralRadius_lt_of_isInHFamily2 hk hn h2
      linarith
  · rcases isInLFamily1_or_isInLFamily2_of_isSpanningSubgraphOf_LGraph hL hmin with h1 | h2
    · exact .inr (.inr h1)
    · exfalso
      have hlt := signlessLapSpectralRadius_lt_of_isInLFamily2 hk hn h2
      linarith

/-- **Corollary 2.4**: under the same hypotheses on `k, δ, n` and `δ ≤ G.minDegree`, if
`(HGraph n k δ).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius`, then either `G` is
`k`-edge-Hamiltonian or `G` is isomorphic to `HGraph n k δ`. -/
theorem isKEdgeHamiltonian_or_iso_HGraph_of_signlessLapSpectralRadius_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k δ : ℕ} (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hq : (HGraph (Fintype.card V) k δ).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    IsKEdgeHamiltonian G k ∨ Nonempty (G ≃g HGraph (Fintype.card V) k δ) := by
  set n := Fintype.card V
  obtain ⟨_, hn2δ⟩ := signless_threshold_ge_bounds hk hn
  have hH_ge : 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) ≤ (HGraph n k δ).signlessLapSpectralRadius :=
    two_mul_sub_one_le_signlessLapSpectralRadius_of_isInHFamily1 (by omega) (by omega)
      (HGraph_mem_isInHFamily1 n k δ)
  rcases isKEdgeHamiltonian_or_mem_family1_of_signlessLapSpectralRadius_ge hk hn hmin
      (hH_ge.trans hq) with hEH | hH1 | hL1
  · exact .inl hEH
  · exact .inr (iso_HGraph_of_isSpanningSubgraphOf_and_signlessLap_ge (by omega)
      (isSpanningSubgraphOf_of_isInHFamily1 hH1) hq)
  · exfalso
    have hle := (isSpanningSubgraphOf_of_isInLFamily1 hL1).signlessLapSpectralRadius_le
    have hlt := signlessLapSpectralRadius_LGraph_lt_HGraph (n := n) (k := k) (δ := δ) hk (by omega)
    linarith

end SpectralKEdgeHamiltonian

/-! ### 3. Spectral Conditions for $k$-Hamiltonicity (Theorem 2.5 – Corollary 2.8) -/

section SpectralKHamiltonian

/-- **Theorem 2.5**: let `k + 2 ≤ δ` and
`2 * (δ + 1) * (δ * (δ - k) + (δ - k) ^ 2 + 2) + δ + 2 ≤ n`. If `G` is an `n`-vertex simple graph
with minimum degree `δ ≤ G.minDegree` and `(n : ℝ) - δ + k - 1 ≤ G.adjSpectralRadius`, then either
`G` is `k`-Hamiltonian or `G` is isomorphic to `HGraph n k δ` or `LGraph n k δ`. -/
theorem isKHamiltonian_or_iso_of_adjSpectralRadius_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k δ : ℕ} (hk : k + 2 ≤ δ)
    (hn : 2 * (δ + 1) * (δ * (δ - k) + (δ - k) ^ 2 + 2) + δ + 2 ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hρ : (Fintype.card V : ℝ) - (δ : ℝ) + (k : ℝ) - 1 ≤ G.adjSpectralRadius) :
    IsKHamiltonian G k ∨
      Nonempty (G ≃g HGraph (Fintype.card V) k δ) ∨
      Nonempty (G ≃g LGraph (Fintype.card V) k δ) := by
  obtain ⟨hn8, _⟩ := adj_threshold_ge_bounds hk hn
  have hedge := card_edgeFinset_HGraph_succ_lt_of_adjSpectralRadius_ge hk hn hmin hρ
  rcases isKHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt
      (by omega) (by omega) hmin hedge with hKH | hH | hL
  · exact .inl hKH
  · right
    by_contra hnot
    have hlt := adjSpectralRadius_lt_of_isSpanningSubgraphOf_HGraph_or_LGraph
      (by omega) hn (.inl hH) hmin hnot
    linarith
  · right
    by_contra hnot
    have hlt := adjSpectralRadius_lt_of_isSpanningSubgraphOf_HGraph_or_LGraph
      (by omega) hn (.inr hL) hmin hnot
    linarith

/-- **Corollary 2.6**: under the same hypotheses on `k, δ, n` and `δ ≤ G.minDegree`, if
`(HGraph n k δ).adjSpectralRadius ≤ G.adjSpectralRadius`, then either `G` is `k`-Hamiltonian or `G`
is isomorphic to `HGraph n k δ`. -/
theorem isKHamiltonian_or_iso_HGraph_of_adjSpectralRadius_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k δ : ℕ} (hk : k + 2 ≤ δ)
    (hn : 2 * (δ + 1) * (δ * (δ - k) + (δ - k) ^ 2 + 2) + δ + 2 ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hρ : (HGraph (Fintype.card V) k δ).adjSpectralRadius ≤ G.adjSpectralRadius) :
    IsKHamiltonian G k ∨ Nonempty (G ≃g HGraph (Fintype.card V) k δ) := by
  set n := Fintype.card V
  obtain ⟨_, hnsq⟩ := adj_threshold_ge_bounds hk hn
  have hn2δ : 2 * δ ≤ n + k := by nlinarith
  have hH_gt : (n : ℝ) - (δ : ℝ) + (k : ℝ) - 1 < (HGraph n k δ).adjSpectralRadius :=
    sub_one_lt_adjSpectralRadius_HGraph (by omega) hn2δ
  rcases isKHamiltonian_or_iso_of_adjSpectralRadius_ge hk hn hmin (hH_gt.le.trans hρ) with
    hKH | hH | ⟨⟨isoL⟩⟩
  · exact .inl hKH
  · exact .inr hH
  · exfalso
    have hLH := adjSpectralRadius_LGraph_lt_HGraph (n := n) (k := k) (δ := δ) hk hn2δ
    have hG_eq : G.adjSpectralRadius = (LGraph n k δ).adjSpectralRadius :=
      isoL.adjSpectralRadius_eq
    linarith

/-- **Theorem 2.7**: let `k + 2 ≤ δ` and `2 * (δ + 2) ^ 4 + 20 ≤ n`. If `G` is
an `n`-vertex simple graph with minimum degree `δ ≤ G.minDegree` and
`2 * ((n : ℝ) - δ + k - 1) ≤ G.signlessLapSpectralRadius`, then either `G` is `k`-Hamiltonian or
`G` belongs to `IsInHFamily1 n k δ` or `IsInLFamily1 n k δ`. -/
theorem isKHamiltonian_or_mem_family1_of_signlessLapSpectralRadius_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k δ : ℕ} (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hq : 2 * ((Fintype.card V : ℝ) - (δ : ℝ) + (k : ℝ) - 1) ≤ G.signlessLapSpectralRadius) :
    IsKHamiltonian G k ∨
      IsInHFamily1 (Fintype.card V) k δ G ∨
      IsInLFamily1 (Fintype.card V) k δ G := by
  obtain ⟨hn8, _⟩ := signless_threshold_ge_bounds hk hn
  have hedge := card_edgeFinset_HGraph_succ_lt_of_signlessLapSpectralRadius_ge hk hn hq
  rcases isKHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt
      (by omega) (by omega) hmin hedge with hKH | hH | hL
  · exact .inl hKH
  · rcases isInHFamily1_or_isInHFamily2_of_isSpanningSubgraphOf_HGraph hH hmin with h1 | h2
    · exact .inr (.inl h1)
    · exfalso
      have hlt := signlessLapSpectralRadius_lt_of_isInHFamily2 hk hn h2
      linarith
  · rcases isInLFamily1_or_isInLFamily2_of_isSpanningSubgraphOf_LGraph hL hmin with h1 | h2
    · exact .inr (.inr h1)
    · exfalso
      have hlt := signlessLapSpectralRadius_lt_of_isInLFamily2 hk hn h2
      linarith

/-- **Corollary 2.8**: under the same hypotheses on `k, δ, n` and `δ ≤ G.minDegree`, if
`(HGraph n k δ).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius`, then either `G` is
`k`-Hamiltonian or `G` is isomorphic to `HGraph n k δ`. -/
theorem isKHamiltonian_or_iso_HGraph_of_signlessLapSpectralRadius_ge
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k δ : ℕ} (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hq : (HGraph (Fintype.card V) k δ).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    IsKHamiltonian G k ∨ Nonempty (G ≃g HGraph (Fintype.card V) k δ) := by
  obtain ⟨_, hn2δ⟩ := signless_threshold_ge_bounds hk hn
  have hH_ge : 2 * ((Fintype.card V : ℝ) - (δ : ℝ) + (k : ℝ) - 1) ≤
      (HGraph (Fintype.card V) k δ).signlessLapSpectralRadius :=
    two_mul_sub_one_le_signlessLapSpectralRadius_of_isInHFamily1 (by omega) (by omega)
      (HGraph_mem_isInHFamily1 _ k δ)
  rcases isKHamiltonian_or_mem_family1_of_signlessLapSpectralRadius_ge hk hn hmin
      (hH_ge.trans hq) with hKH | hH1 | hL1
  · exact .inl hKH
  · exact .inr (iso_HGraph_of_isSpanningSubgraphOf_and_signlessLap_ge (by omega)
      (isSpanningSubgraphOf_of_isInHFamily1 hH1) hq)
  · exfalso
    have hle := (isSpanningSubgraphOf_of_isInLFamily1 hL1).signlessLapSpectralRadius_le
    have hlt := signlessLapSpectralRadius_LGraph_lt_HGraph
      (n := Fintype.card V) (k := k) (δ := δ) hk (by omega)
    linarith

end SpectralKHamiltonian

/-! ### 4. Classical $k = 0$ Specializations (Theorems 1.4, 1.5, 1.6, and 1.7) -/

section ClassicalSpecializations

private lemma two_mul_card_edgeFinset_HGraph_zero_succ {n δ : ℕ} (h : 2 * (δ + 1) ≤ n) :
    2 * ((HGraph n 0 (δ + 1)).edgeFinset.card : ℝ) =
      ((n : ℝ) - (δ : ℝ) - 1) * ((n : ℝ) - (δ : ℝ) - 2) + 2 * ((δ : ℝ) + 1) ^ 2 := by
  have hcard : (HGraph n 0 (δ + 1)).edgeFinset.card =
      (n - (δ + 1) + 0).choose 2 + (δ + 1) * (δ + 1 - 0) :=
    card_edgeFinset_HGraph (by omega) (by omega)
  have hnat : 2 * (HGraph n 0 (δ + 1)).edgeFinset.card =
      (n - δ - 1) * (n - δ - 2) + 2 * (δ + 1) ^ 2 := by
    rw [hcard, Nat.add_zero, Nat.sub_zero, ← sq, mul_add, two_mul_choose_two_eq]
    have h1 : n - (δ + 1) = n - δ - 1 := by omega
    rw [h1, show n - δ - 1 - 1 = n - δ - 2 by omega]
  have hc : ((2 * (HGraph n 0 (δ + 1)).edgeFinset.card : ℕ) : ℝ) =
      (((n - δ - 1) * (n - δ - 2) + 2 * (δ + 1) ^ 2 : ℕ) : ℝ) := congrArg Nat.cast hnat
  push_cast at hc
  rw [Nat.cast_sub (by omega : 1 ≤ n - δ), Nat.cast_sub (by omega : 2 ≤ n - δ),
    Nat.cast_sub (by omega : δ ≤ n)] at hc
  push_cast at hc
  exact hc

private lemma hongShuFang_sq_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ} (hmin : δ ≤ G.minDegree)
    {r : ℝ} (hpos : 0 < 2 * r - ((δ : ℝ) - 1)) (hr : r ≤ G.adjSpectralRadius) :
    (2 * r - ((δ : ℝ) - 1)) ^ 2 ≤
      8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (Fintype.card V : ℝ) + ((δ : ℝ) + 1) ^ 2 := by
  have hhsf := adjSpectralRadius_le_hongShuFang_minDegree hmin
  have hle_sqrt : 2 * r - ((δ : ℝ) - 1) ≤
      Real.sqrt
        (8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (Fintype.card V : ℝ) +
          ((δ : ℝ) + 1) ^ 2) := by linarith
  have hrad_nn :
      0 ≤ 8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (Fintype.card V : ℝ) +
        ((δ : ℝ) + 1) ^ 2 := by
    by_contra hneg; push Not at hneg
    rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hle_sqrt; linarith
  calc (2 * r - ((δ : ℝ) - 1)) ^ 2
      ≤ (Real.sqrt
          (8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (Fintype.card V : ℝ) +
            ((δ : ℝ) + 1) ^ 2)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hpos, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hle_sqrt)
    _ = 8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (Fintype.card V : ℝ) +
          ((δ : ℝ) + 1) ^ 2 := Real.sq_sqrt hrad_nn

private lemma hongShuFang_sq_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ} (hmin : δ ≤ G.minDegree)
    {r : ℝ} (hpos : 0 ≤ 2 * r - ((δ : ℝ) - 1)) (hr : r < G.adjSpectralRadius) :
    (2 * r - ((δ : ℝ) - 1)) ^ 2 <
      8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (Fintype.card V : ℝ) + ((δ : ℝ) + 1) ^ 2 := by
  have hhsf := adjSpectralRadius_le_hongShuFang_minDegree hmin
  have hlt_sqrt : 2 * r - ((δ : ℝ) - 1) <
      Real.sqrt
        (8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (Fintype.card V : ℝ) +
          ((δ : ℝ) + 1) ^ 2) := by linarith
  have hrad_nn :
      0 ≤ 8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (Fintype.card V : ℝ) +
        ((δ : ℝ) + 1) ^ 2 := by
    by_contra hneg; push Not at hneg
    rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hlt_sqrt; linarith
  calc (2 * r - ((δ : ℝ) - 1)) ^ 2
      < (Real.sqrt
          (8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (Fintype.card V : ℝ) +
            ((δ : ℝ) + 1) ^ 2)) ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_nonneg hpos, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hlt_sqrt)
    _ = 8 * (G.edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (Fintype.card V : ℝ) +
          ((δ : ℝ) + 1) ^ 2 := Real.sq_sqrt hrad_nn

private lemma not_sClosed_bounds_delta_two_small {n eG' t : ℕ}
    (hn14 : 14 ≤ n) (hn16 : n ≤ 16)
    (hedge : (n - 2) * (n - 3) + 4 ≤ 2 * eG')
    (ht1 : 1 ≤ t) (ht2 : t ≤ n - 2 - 1)
    (h4 : 4 * eG' ≤ 2 * t * (t - 1) + (n - t) * (n - 1 + 2 * (t - 1)))
    (h2 : 2 * eG' ≤ t * (t - 1) + 2 * (n - t) * (n - t)) : False := by
  have hn_c : n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases hn_c with rfl | rfl | rfl <;>
    (have ht_c : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
        t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 := by omega
     rcases ht_c with
       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       omega)

/-- **Theorem 1.6 (`\label{thmniki}`, Nikiforov 2016)**: for `1 ≤ δ`, `δ ^ 3 + δ + 4 ≤ n`,
`δ ≤ G.minDegree`, and `(n : ℝ) - δ - 1 ≤ G.adjSpectralRadius`, either `G` is Hamiltonian or `G`
is isomorphic to `HGraph n 0 δ` or `LGraph n 0 δ`. -/
theorem isHamiltonian_or_iso_of_adjSpectralRadius_ge_nikiforov
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ)
    (hn : δ ^ 3 + δ + 4 ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hρ : (Fintype.card V : ℝ) - (δ : ℝ) - 1 ≤ G.adjSpectralRadius) :
    G.IsHamiltonian ∨
      Nonempty (G ≃g HGraph (Fintype.card V) 0 δ) ∨
      Nonempty (G ≃g LGraph (Fintype.card V) 0 δ) := by
  set n := Fintype.card V
  have hδ_pow : δ ≤ δ ^ 3 := Nat.le_self_pow (by decide) δ
  have hn_ge : 2 * δ + 4 ≤ n := by omega
  have hn_geR : 2 * (δ : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hδR : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hsq := hongShuFang_sq_le hmin (r := (n : ℝ) - (δ : ℝ) - 1) (by linarith) hρ
  have hedge_real :
      ((n : ℝ) - (δ : ℝ)) * ((n : ℝ) - (δ : ℝ) - 1) + (δ : ℝ) ^ 2 ≤
        2 * (G.edgeFinset.card : ℝ) := by
    have hid : (2 * ((n : ℝ) - (δ : ℝ) - 1) - ((δ : ℝ) - 1)) ^ 2 +
        4 * (δ : ℝ) * (n : ℝ) - ((δ : ℝ) + 1) ^ 2 =
        4 * (((n : ℝ) - (δ : ℝ)) * ((n : ℝ) - (δ : ℝ) - 1) + (δ : ℝ) ^ 2) := by ring
    linarith only [hsq, hid]
  have hedge_nat : (n - δ) * (n - δ - 1) + δ ^ 2 ≤ 2 * G.edgeFinset.card := by
    have hc : (((n - δ) * (n - δ - 1) + δ ^ 2 : ℕ) : ℝ) =
        ((n : ℝ) - (δ : ℝ)) * ((n : ℝ) - (δ : ℝ) - 1) + (δ : ℝ) ^ 2 := by
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ n - δ), Nat.cast_sub (by omega : δ ≤ n)]
      push_cast; rfl
    have hle : (((n - δ) * (n - δ - 1) + δ ^ 2 : ℕ) : ℝ) ≤ ((2 * G.edgeFinset.card : ℕ) : ℝ) := by
      rw [hc, Nat.cast_mul, Nat.cast_ofNat]; exact hedge_real
    exact Nat.cast_le.mp hle
  by_cases hδ2 : 2 ≤ δ
  · have hH_succ : 2 * ((HGraph n 0 (δ + 1)).edgeFinset.card : ℝ) =
        ((n : ℝ) - (δ : ℝ) - 1) * ((n : ℝ) - (δ : ℝ) - 2) + 2 * ((δ : ℝ) + 1) ^ 2 :=
      two_mul_card_edgeFinset_HGraph_zero_succ (by omega)
    have hgt_H : (HGraph n 0 (δ + 1)).edgeFinset.card < G.edgeFinset.card := by
      have hn_cub : (δ : ℝ) ^ 3 + (δ : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
      have hδ2R : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ2
      have hcub_gt : (δ : ℝ) ^ 2 + 6 * (δ : ℝ) + 4 < 2 * ((δ : ℝ) ^ 3 + (δ : ℝ) + 4) := by
        set t : ℝ := (δ : ℝ) - 2
        have ht : 0 ≤ t := by dsimp [t]; linarith only [hδ2R]
        have hd_eq : (δ : ℝ) = 2 + t := by dsimp [t]; ring
        have hdiff : 2 * ((δ : ℝ) ^ 3 + (δ : ℝ) + 4) - ((δ : ℝ) ^ 2 + 6 * (δ : ℝ) + 4) =
            8 + 16 * t + 11 * t ^ 2 + 2 * t ^ 3 := by rw [hd_eq]; ring
        have hp : 0 < 8 + 16 * t + 11 * t ^ 2 + 2 * t ^ 3 := by positivity
        linarith only [hdiff, hp]
      have hid : (((n : ℝ) - (δ : ℝ)) * ((n : ℝ) - (δ : ℝ) - 1) + (δ : ℝ) ^ 2) -
          (((n : ℝ) - (δ : ℝ) - 1) * ((n : ℝ) - (δ : ℝ) - 2) + 2 * ((δ : ℝ) + 1) ^ 2) =
          2 * (n : ℝ) - ((δ : ℝ) ^ 2 + 6 * (δ : ℝ) + 4) := by ring
      have hlt_real : 2 * ((HGraph n 0 (δ + 1)).edgeFinset.card : ℝ) <
          2 * (G.edgeFinset.card : ℝ) := by
        linarith only [hedge_real, hH_succ, hn_cub, hcub_gt, hid]
      exact_mod_cast (by linarith only [hlt_real] :
        ((HGraph n 0 (δ + 1)).edgeFinset.card : ℝ) < (G.edgeFinset.card : ℝ))
    have hstab : G.IsHamiltonian ∨ IsSpanningSubgraphOf G (HGraph n 0 δ) ∨
        IsSpanningSubgraphOf G (LGraph n 0 δ) := by
      by_cases hn6 : 6 * δ + 5 ≤ n
      · rcases isKHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt
            (k := 0) hδ (by simpa using hn6) hmin hgt_H with hKH | hH | hL
        · exact .inl ((isKHamiltonian_zero_iff_isHamiltonian G).mp hKH)
        · exact .inr (.inl hH)
        · exact .inr (.inr hL)
      · have hδ_eq2 : δ = 2 := by
          by_contra hne2
          have hδ3 : 3 ≤ δ := by omega
          have h9d : 9 * δ ≤ δ ^ 3 := by
            have : 9 ≤ δ ^ 2 := by nlinarith
            nlinarith
          omega
        subst hδ_eq2
        let G' := sClosure (Fintype.card V) G
        let _ := Classical.decRel G'.Adj
        have hle : G ≤ G' := le_sClosure (Fintype.card V) G
        have hmin' : 2 ≤ G'.minDegree := hmin.trans (minDegree_le_minDegree hle)
        have hedge_G' :
            (Fintype.card V - 2) * (Fintype.card V - 3) + 4 ≤ 2 * G'.edgeFinset.card := by
          have hmono : G.edgeFinset.card ≤ G'.edgeFinset.card :=
            Finset.card_le_card (edgeFinset_mono hle)
          have h1 : n - 2 - 1 = n - 3 := by omega
          rw [h1] at hedge_nat; dsimp [n] at hedge_nat; omega
        exact isHamiltonian_or_isSpanningSubgraphOf_of_sClosure_bounds
          (by decide) (by omega) hmin' fun t ht1 ht2 h4 h2 ↦
          not_sClosed_bounds_delta_two_small (by omega) (by omega) hedge_G' ht1 ht2 h4 h2
    rcases hstab with hHam | hsub
    · exact .inl hHam
    · right
      by_contra hnot
      have hlt := adjSpectralRadius_lt_of_isSpanningSubgraphOf_HGraph_zero_or_LGraph_zero
        hδ2 hn hsub hmin hnot
      linarith
  · have hδ1 : δ = 1 := by omega
    subst hδ1
    have h12 : n - 1 - 1 = n - 2 := by omega
    rw [h12] at hedge_nat
    have hH1 : 2 * (HGraph n 0 1).edgeFinset.card = (n - 1) * (n - 2) + 2 := by
      have hc : (HGraph n 0 1).edgeFinset.card = (n - 1 + 0).choose 2 + 1 * (1 - 0) :=
        card_edgeFinset_HGraph (by omega) (by omega)
      rw [hc, add_zero, mul_add, two_mul_choose_two_eq, h12]
    have hedge_ge : (HGraph n 0 1).edgeFinset.card ≤ G.edgeFinset.card := by omega
    rcases isHamiltonian_or_iso_HGraph_of_card_edgeFinset_ge
        (by decide) (by omega) hmin hedge_ge with hHam | hH
    · exact .inl hHam
    · exact .inr (.inl hH)

/-- **Theorem 1.4 (`\label{thmln16a}`, Li–Ning 2016)**: for `1 ≤ δ`,
`max (6 * δ + 5) ((δ ^ 2 + 6 * δ + 4) / 2) ≤ n`, `δ ≤ G.minDegree`, and
`(HGraph n 0 δ).adjSpectralRadius ≤ G.adjSpectralRadius`, either `G` is Hamiltonian or `G` is
isomorphic to `HGraph n 0 δ`. -/
theorem isHamiltonian_or_iso_HGraph_of_adjSpectralRadius_ge_li_ning
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ)
    (hn : max (6 * δ + 5) ((δ ^ 2 + 6 * δ + 4) / 2) ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hρ : (HGraph (Fintype.card V) 0 δ).adjSpectralRadius ≤ G.adjSpectralRadius) :
    G.IsHamiltonian ∨ Nonempty (G ≃g HGraph (Fintype.card V) 0 δ) := by
  set n := Fintype.card V
  have hn1 : 6 * δ + 5 ≤ n := (le_max_left _ _).trans hn
  have hn2 : (δ ^ 2 + 6 * δ + 4) / 2 ≤ n := (le_max_right _ _).trans hn
  have hn1R : 6 * (δ : ℝ) + 5 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hδR : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hH_succ : 2 * ((HGraph n 0 (δ + 1)).edgeFinset.card : ℝ) =
      ((n : ℝ) - (δ : ℝ) - 1) * ((n : ℝ) - (δ : ℝ) - 2) + 2 * ((δ : ℝ) + 1) ^ 2 :=
    two_mul_card_edgeFinset_HGraph_zero_succ (by omega)
  have hid_H :
      (2 * ((n : ℝ) - (δ : ℝ) - 1) - ((δ : ℝ) - 1)) ^ 2 -
        (8 * ((HGraph n 0 (δ + 1)).edgeFinset.card : ℝ) - 4 * (δ : ℝ) * (n : ℝ) +
          ((δ : ℝ) + 1) ^ 2) =
      4 * (2 * (n : ℝ) - ((δ : ℝ) ^ 2 + 6 * (δ : ℝ) + 4)) := by
    linarith [show (2 * ((n : ℝ) - (δ : ℝ) - 1) - ((δ : ℝ) - 1)) ^ 2 -
      (4 * (((n : ℝ) - (δ : ℝ) - 1) * ((n : ℝ) - (δ : ℝ) - 2) + 2 * ((δ : ℝ) + 1) ^ 2) -
        4 * (δ : ℝ) * (n : ℝ) + ((δ : ℝ) + 1) ^ 2) =
      4 * (2 * (n : ℝ) - ((δ : ℝ) ^ 2 + 6 * (δ : ℝ) + 4)) by ring, hH_succ]
  have hedge : (HGraph n 0 (δ + 1)).edgeFinset.card < G.edgeFinset.card := by
    by_cases h2n : δ ^ 2 + 6 * δ + 4 ≤ 2 * n
    · have h2nR : (δ : ℝ) ^ 2 + 6 * (δ : ℝ) + 4 ≤ 2 * (n : ℝ) := by exact_mod_cast h2n
      have hH_gt : (n : ℝ) - (δ : ℝ) - 1 < (HGraph n 0 δ).adjSpectralRadius := by
        simpa using sub_one_lt_adjSpectralRadius_HGraph (n := n) (k := 0) (δ := δ) hδ (by omega)
      have hlt := hongShuFang_sq_lt hmin (r := (n : ℝ) - (δ : ℝ) - 1)
        (by linarith) (hH_gt.trans_le hρ)
      have hltR : ((HGraph n 0 (δ + 1)).edgeFinset.card : ℝ) < (G.edgeFinset.card : ℝ) := by
        linarith only [hlt, hid_H, h2nR]
      exact_mod_cast hltR
    · have h2n_eq : 2 * n = δ ^ 2 + 6 * δ + 3 := by omega
      have hδ7 : 7 ≤ δ := by nlinarith
      have h2nR : 2 * (n : ℝ) = (δ : ℝ) ^ 2 + 6 * (δ : ℝ) + 3 := by exact_mod_cast h2n_eq
      have hray := sub_one_add_two_div_le_adjSpectralRadius_HGraph_zero hδ7 h2n_eq
      let M₀ : ℝ := (n : ℝ) - (δ : ℝ)
      have hM₀_pos : 0 < M₀ := by dsimp [M₀]; linarith only [hn1R, hδR]
      have hsq := hongShuFang_sq_le hmin (r := M₀ - 1 + 2 / M₀)
        (by
          have : 0 ≤ 2 / M₀ := by positivity
          dsimp [M₀]; linarith only [hn1R, hδR, this])
        (hray.trans hρ)
      have hgap : 4 < (2 * (M₀ - 1 + 2 / M₀) - ((δ : ℝ) - 1)) ^ 2 -
          (2 * ((n : ℝ) - (δ : ℝ) - 1) - ((δ : ℝ) - 1)) ^ 2 := by
        have hne : M₀ ≠ 0 := hM₀_pos.ne'
        have hexp : (2 * (M₀ - 1 + 2 / M₀) - ((δ : ℝ) - 1)) ^ 2 -
            (2 * ((n : ℝ) - (δ : ℝ) - 1) - ((δ : ℝ) - 1)) ^ 2 =
            8 * (2 * (n : ℝ) - 3 * (δ : ℝ) - 1) / M₀ + 16 / M₀ ^ 2 := by
          field_simp; dsimp [M₀]; ring
        have hgt_M : 4 * M₀ < 8 * (2 * (n : ℝ) - 3 * (δ : ℝ) - 1) := by
          dsimp [M₀]; nlinarith only [h2nR, hδR]
        have hdiv4 : 4 < 8 * (2 * (n : ℝ) - 3 * (δ : ℝ) - 1) / M₀ :=
          (lt_div_iff₀ hM₀_pos).mpr hgt_M
        have h16 : 0 ≤ 16 / M₀ ^ 2 := by positivity
        linarith only [hexp, hdiv4, h16]
      have hltR : ((HGraph n 0 (δ + 1)).edgeFinset.card : ℝ) < (G.edgeFinset.card : ℝ) := by
        linarith only [hsq, hid_H, h2nR, hgap]
      exact_mod_cast hltR
  rcases isKHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt
      (k := 0) hδ (by simpa using hn1) hmin hedge with hKH | hH | hL
  · exact .inl ((isKHamiltonian_zero_iff_isHamiltonian G).mp hKH)
  · exact .inr (iso_HGraph_of_isSpanningSubgraphOf_and_adj_ge hδ hH hρ)
  · by_cases hδ2 : 2 ≤ δ
    · exfalso
      have hle := adjSpectralRadius_le_of_isSpanningSubgraphOf hL
      have hlt := adjSpectralRadius_LGraph_lt_HGraph (n := n) (k := 0) (δ := δ) hδ2 (by omega)
      linarith
    · have hδ1 : δ = 1 := by omega
      subst hδ1
      exact .inr (iso_HGraph_of_isSpanningSubgraphOf_and_adj_ge (by decide)
        (hL.trans (Iso.isSpanningSubgraphOf (LGraph_succ_iso_HGraph_succ n 0))) hρ)

/-- **Theorem 1.7 (`\label{thmllp}`, Li–Liu–Peng 2018)**: for `1 ≤ δ`,
`δ ^ 4 + δ ^ 3 + 4 * δ ^ 2 + δ + 6 ≤ n`, connected `G` with `δ ≤ G.minDegree`, and
`2 * ((n : ℝ) - δ - 1) ≤ G.signlessLapSpectralRadius`, either `G` is Hamiltonian or `G` belongs
to `IsInHFamily1 n 0 δ` or `IsInLFamily1 n 0 δ`. -/
theorem isHamiltonian_or_mem_family1_of_signlessLapSpectralRadius_ge_llp
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ) (hn : δ ^ 4 + δ ^ 3 + 4 * δ ^ 2 + δ + 6 ≤ Fintype.card V)
    (hconn : G.Connected) (hmin : δ ≤ G.minDegree)
    (hq : 2 * ((Fintype.card V : ℝ) - (δ : ℝ) - 1) ≤ G.signlessLapSpectralRadius) :
    G.IsHamiltonian ∨
      IsInHFamily1 (Fintype.card V) 0 δ G ∨
      IsInLFamily1 (Fintype.card V) 0 δ G := by
  set n := Fintype.card V
  have hδ3_nn : 0 ≤ δ ^ 3 := Nat.zero_le _
  have hδ4_nn : 0 ≤ δ ^ 4 := Nat.zero_le _
  have hn1 : 6 * δ + 5 ≤ n := by nlinarith
  have hfy := signlessLapSpectralRadius_le_fengYu (G := G) (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hmul_ge : ((n : ℝ) - 2 * (δ : ℝ)) * ((n : ℝ) - 1) ≤ 2 * (G.edgeFinset.card : ℝ) :=
    (le_div_iff₀ hn1_pos).mp (by linarith only [hq, hfy])
  have hH_succ := two_mul_card_edgeFinset_HGraph_zero_succ (n := n) (δ := δ) (by omega)
  have hedge : (HGraph n 0 (δ + 1)).edgeFinset.card < G.edgeFinset.card := by
    have h2n : 3 * δ ^ 2 + 5 * δ + 4 < 2 * n := by nlinarith
    have h2nR : 3 * (δ : ℝ) ^ 2 + 5 * (δ : ℝ) + 4 < 2 * (n : ℝ) := by exact_mod_cast h2n
    have hid : ((n : ℝ) - 2 * (δ : ℝ)) * ((n : ℝ) - 1) -
        (((n : ℝ) - (δ : ℝ) - 1) * ((n : ℝ) - (δ : ℝ) - 2) + 2 * ((δ : ℝ) + 1) ^ 2) =
        2 * (n : ℝ) - (3 * (δ : ℝ) ^ 2 + 5 * (δ : ℝ) + 4) := by ring
    have hltR : ((HGraph n 0 (δ + 1)).edgeFinset.card : ℝ) < (G.edgeFinset.card : ℝ) := by
      linarith only [hmul_ge, hH_succ, h2nR, hid]
    exact_mod_cast hltR
  rcases isKHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt
      (k := 0) hδ (by simpa using hn1) hmin hedge with hKH | hH | hL
  · exact .inl ((isKHamiltonian_zero_iff_isHamiltonian G).mp hKH)
  · rcases isInHFamily1_or_isInHFamily2_of_isSpanningSubgraphOf_HGraph hH hmin with h1 | h2
    · exact .inr (.inl h1)
    · exfalso
      have hlt := Connected.signlessLapSpectralRadius_lt_of_isInHFamily2_llp hδ hn hconn h2
      linarith
  · by_cases hδ2 : 2 ≤ δ
    · rcases isInLFamily1_or_isInLFamily2_of_isSpanningSubgraphOf_LGraph hL hmin with h1 | h2
      · exact .inr (.inr h1)
      · exfalso
        have hlt := signlessLapSpectralRadius_lt_of_isInLFamily2_llp hδ2 hn h2
        linarith
    · have hδ1 : δ = 1 := by omega
      subst hδ1
      have hH' : IsSpanningSubgraphOf G (HGraph n 0 1) :=
        hL.trans (Iso.isSpanningSubgraphOf (LGraph_succ_iso_HGraph_succ n 0))
      rcases isInHFamily1_or_isInHFamily2_of_isSpanningSubgraphOf_HGraph hH' hmin with h1 | h2
      · exact .inr (.inl h1)
      · exfalso
        have hlt := Connected.signlessLapSpectralRadius_lt_of_isInHFamily2_llp
          (by decide) hn hconn h2
        linarith

/-- **Theorem 1.5 (`\label{thmln16b}`, Li–Ning 2016)**: for `1 ≤ δ`,
`max (6 * δ + 5) ((3 * δ ^ 2 + 5 * δ + 4) / 2) ≤ n`, `δ ≤ G.minDegree`, and
`(HGraph n 0 δ).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius`, either `G` is Hamiltonian
or `G` is isomorphic to `HGraph n 0 δ`. -/
theorem isHamiltonian_or_iso_HGraph_of_signlessLapSpectralRadius_ge_li_ning
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ)
    (hn : max (6 * δ + 5) ((3 * δ ^ 2 + 5 * δ + 4) / 2) ≤ Fintype.card V)
    (hmin : δ ≤ G.minDegree)
    (hq : (HGraph (Fintype.card V) 0 δ).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    G.IsHamiltonian ∨ Nonempty (G ≃g HGraph (Fintype.card V) 0 δ) := by
  set n := Fintype.card V
  have hn1 : 6 * δ + 5 ≤ n := (le_max_left _ _).trans hn
  have hn2 : (3 * δ ^ 2 + 5 * δ + 4) / 2 ≤ n := (le_max_right _ _).trans hn
  have h2n : 3 * δ ^ 2 + 5 * δ + 4 ≤ 2 * n := by
    rcases Nat.even_or_odd δ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : 3 * (m + m) ^ 2 + 5 * (m + m) + 4 = 2 * (6 * m ^ 2 + 5 * m + 2) := by ring
      omega
    · have : 3 * (2 * m + 1) ^ 2 + 5 * (2 * m + 1) + 4 = 2 * (6 * m ^ 2 + 11 * m + 6) := by ring
      omega
  have hH_gt : 2 * ((n : ℝ) - (δ : ℝ) - 1) < (HGraph n 0 δ).signlessLapSpectralRadius := by
    simpa using two_mul_sub_one_lt_signlessLapSpectralRadius_HGraph
      (n := n) (k := 0) (δ := δ) hδ (by omega)
  have hfy := signlessLapSpectralRadius_le_fengYu (G := G) (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hmul_gt : ((n : ℝ) - 2 * (δ : ℝ)) * ((n : ℝ) - 1) < 2 * (G.edgeFinset.card : ℝ) :=
    (lt_div_iff₀ hn1_pos).mp (by linarith only [hH_gt, hq, hfy])
  have hH_succ := two_mul_card_edgeFinset_HGraph_zero_succ (n := n) (δ := δ) (by omega)
  have hedge : (HGraph n 0 (δ + 1)).edgeFinset.card < G.edgeFinset.card := by
    have h2nR : 3 * (δ : ℝ) ^ 2 + 5 * (δ : ℝ) + 4 ≤ 2 * (n : ℝ) := by exact_mod_cast h2n
    have hid : ((n : ℝ) - 2 * (δ : ℝ)) * ((n : ℝ) - 1) -
        (((n : ℝ) - (δ : ℝ) - 1) * ((n : ℝ) - (δ : ℝ) - 2) + 2 * ((δ : ℝ) + 1) ^ 2) =
        2 * (n : ℝ) - (3 * (δ : ℝ) ^ 2 + 5 * (δ : ℝ) + 4) := by ring
    have hltR : ((HGraph n 0 (δ + 1)).edgeFinset.card : ℝ) < (G.edgeFinset.card : ℝ) := by
      linarith only [hmul_gt, hH_succ, h2nR, hid]
    exact_mod_cast hltR
  rcases isKHamiltonian_or_isSpanningSubgraphOf_of_card_edgeFinset_gt
      (k := 0) hδ (by simpa using hn1) hmin hedge with hKH | hH | hL
  · exact .inl ((isKHamiltonian_zero_iff_isHamiltonian G).mp hKH)
  · exact .inr (iso_HGraph_of_isSpanningSubgraphOf_and_signlessLap_ge hδ hH hq)
  · by_cases hδ2 : 2 ≤ δ
    · exfalso
      have hle := hL.signlessLapSpectralRadius_le
      have hlt := signlessLapSpectralRadius_LGraph_lt_HGraph
        (n := n) (k := 0) (δ := δ) hδ2 (by omega)
      linarith
    · have hδ1 : δ = 1 := by omega
      subst hδ1
      exact .inr (iso_HGraph_of_isSpanningSubgraphOf_and_signlessLap_ge (by decide)
        (hL.trans (Iso.isSpanningSubgraphOf (LGraph_succ_iso_HGraph_succ n 0))) hq)

end ClassicalSpecializations

end Papers.arxiv_2109_01973
