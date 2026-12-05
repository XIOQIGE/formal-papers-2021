module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Xiao-Dong Zhang, "Lower
   bounds for the $\mathcal{A}_{\alpha}$-spectral radius of uniform hypergraphs",
   arXiv:2109.03507, https://arxiv.org/abs/2109.03507. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Papers.arxiv_2109_03507.Defs

import Papers.arxiv_2109_03507.DirectProduct
import Papers.arxiv_2109_03507.Preliminaries
import Papers.arxiv_2109_03507.RefinedLemmas

/-!
# Quadratic and Power-Convexity $\mathcal{A}_{\alpha}$-Spectral Lower Bounds

Formalization under standard Lean axioms of the quadratic square-root AM–GM and $k$-th power
Jensen lower bounds for the $\mathcal{A}_{\alpha}$-spectral radius of uniform hypergraphs, together
with signless Laplacian, odd-colorable Laplacian, whole-vertex-set, domination/transversal/cut/
independence specializations, and dominance comparisons in Section 4 of Peng-Li Zhang and Xiao-Dong
Zhang, *Lower bounds for the $\mathcal{A}_{\alpha}$-spectral radius of uniform hypergraphs*
(`arXiv:2109.03507v1`).

## Main declarations

- **General subset quadratic lower bounds and whole-vertex-set / Laplacian corollaries**:
  `alphaSpectralRadius_sub_avg_ge_main2`, `alphaSpectralRadius_sub_avg_ge_main2_strongOrGeneral`,
  `alphaSpectralRadius_ge_sq_bound_univ`, `signlessLapSpectralRadius_ge_sq_bound`,
  `lapSpectralRadius_ge_sq_bound_of_isOddColorable`.
- **General subset $k$-th power convexity lower bounds, nonnegativity, and whole-vertex-set
  corollary**:
  `alphaSpectralRadius_sub_avg_ge_main3`, `alphaSpectralRadius_sub_avg_ge_main3_strongOrGeneral`,
  `sum_degree_mul_kpow_ge_pow_mul_sum_degree`, `main3_bound_nonneg`,
  `alphaSpectralRadius_ge_main3_ge_avg`, `chebyshev_kpow_degree_div_card_le`,
  `remark_kpow_unnormalized_step_counterexample`, `alphaSpectralRadius_ge_kpow_bound_univ`.
- **Comparison with the first main lower bound**:
  `main2_bound_le_main1_bound`, `main3_bound_le_main1_bound`.
- **Combinatorial subset specializations (transversals, dominating sets, maximum independent sets,
  and minimum vertex cuts)**:
  `alphaSpectralRadius_sub_avg_ge_main2_of_isVertexCover`,
  `alphaSpectralRadius_sub_avg_ge_main3_of_isVertexCover`,
  `alphaSpectralRadius_sub_avg_ge_main2_of_isDominatingSet`,
  `alphaSpectralRadius_sub_avg_ge_main3_of_isDominatingSet`,
  `alphaSpectralRadius_sub_avg_ge_main2_of_isMaxStrongIndepSet`,
  `alphaSpectralRadius_sub_avg_ge_main3_of_isMaxStrongIndepSet`,
  `alphaSpectralRadius_sub_avg_ge_main2_of_isMaxWeakIndepSet`,
  `alphaSpectralRadius_sub_avg_ge_main3_of_isMaxWeakIndepSet`,
  `alphaSpectralRadius_sub_avg_ge_main2_of_isMinVertexCut`,
  `alphaSpectralRadius_sub_avg_ge_main3_of_isMinVertexCut`.
- **Intended-domain non-vacuity witness for odd-colorable $4$-uniform hypergraphs**:
  `oddColorableFourWitness`, `oddColorableFourWitness_edges`, `oddColorableFourWitness_properties`.

## Source correspondence

- `main.tex` (`arXiv:2109.03507v1`), Section 4:
  - Theorem 4.15 (`\label{main theorem2}`, lines 996–1010):
    `alphaSpectralRadius_sub_avg_ge_main2` and
    `alphaSpectralRadius_sub_avg_ge_main2_strongOrGeneral` (proved for all `2 ≤ k`, generalizing
    the `3 ≤ k` assumption in line 997).
  - Corollary 4.16 (`\label{signless Laplacian bound2}`, lines 1015–1022):
    `alphaSpectralRadius_ge_sq_bound_univ`.
  - Remark 4.17 (lines 1024–1033): `signlessLapSpectralRadius_ge_sq_bound`.
  - Remark 4.18 (lines 1035–1052): `lapSpectralRadius_ge_sq_bound_of_isOddColorable` (valid for all
    even `2 ≤ k`, including `4 ≤ k`).
  - Theorem 4.20 (`\label{main theorem3}`, lines 1097–1110):
    `alphaSpectralRadius_sub_avg_ge_main3` and
    `alphaSpectralRadius_sub_avg_ge_main3_strongOrGeneral` (proved for all `2 ≤ k`).
  - Remark 4.21 (lines 1112–1134): `sum_degree_mul_kpow_ge_pow_mul_sum_degree`,
    `main3_bound_nonneg`, `alphaSpectralRadius_ge_main3_ge_avg`,
    `chebyshev_kpow_degree_div_card_le`, and `remark_kpow_unnormalized_step_counterexample`.
  - Corollary 4.22 (`\label{signless Laplacian bound3}`, lines 1140–1148):
    `alphaSpectralRadius_ge_kpow_bound_univ`.
  - Remark 4.22 (lines 1153–1156): `main2_bound_le_main1_bound` and `main3_bound_le_main1_bound`.
  - Remark 4.23 (lines 1158–1162): `alphaSpectralRadius_sub_avg_ge_main2_of_isVertexCover`,
    `alphaSpectralRadius_sub_avg_ge_main3_of_isVertexCover`,
    `alphaSpectralRadius_sub_avg_ge_main2_of_isDominatingSet`,
    `alphaSpectralRadius_sub_avg_ge_main3_of_isDominatingSet`,
    `alphaSpectralRadius_sub_avg_ge_main2_of_isMaxStrongIndepSet`,
    `alphaSpectralRadius_sub_avg_ge_main3_of_isMaxStrongIndepSet`,
    `alphaSpectralRadius_sub_avg_ge_main2_of_isMaxWeakIndepSet`,
    `alphaSpectralRadius_sub_avg_ge_main3_of_isMaxWeakIndepSet`,
    `alphaSpectralRadius_sub_avg_ge_main2_of_isMinVertexCut`, and
    `alphaSpectralRadius_sub_avg_ge_main3_of_isMinVertexCut`.

## Formalization Notes

- Remark 4.21 (`main.tex` (`arXiv:2109.03507v1`), line 1114 after
  `\label{main theorem3}`): the displayed chain writes
  `∑_{i ∈ S} d_i (a_i + k - 1)^k ≥ (∑_{i ∈ S} d_i) (∑_{i ∈ S} (a_i + k - 1)^k) ≥ k^k ∑_{i ∈ S} d_i`
  without the Chebyshev normalization factor `1 / |S|`. For `|S| ≥ 2` and positive degrees, the
  unnormalized middle product exceeds the left-hand side (`108 < 216` on the connected `3`-uniform
  hypergraph `tightTwoEdgeWitness` with `S = {0, 1}`, proved in
  `remark_kpow_unnormalized_step_counterexample`). The normalized Chebyshev step holds
  (`chebyshev_kpow_degree_div_card_le`), and the outer inequality
  `k^k ∑_{i ∈ S} d_i ≤ ∑_{i ∈ S} d_i (a_i + k - 1)^k` (`sum_degree_mul_kpow_ge_pow_mul_sum_degree`)
  together with the resulting spectral bound `≥ km / n` (`main3_bound_nonneg`,
  `alphaSpectralRadius_ge_main3_ge_avg`) hold unconditionally via Bernoulli's and Hölder's
  inequalities.
-/

public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2109_03507

/-! ### 1. Private Scaling and Degree-Power Helpers on Direct Product Slices -/

section PrivateHelpers

variable {k : ℕ} {V : Type*}

private lemma degree_eq_zero_of_sum_rpow_eq_zero {G : TauCeti.UniformHypergraph k V} {S : Finset V}
    (hk : 2 ≤ k)
    (hD0 : ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) = 0) :
    ∀ i ∈ S, (G.toHypergraph.degree i : ℝ) = 0 := fun i hi ↦ by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp_pos : 0 < (k : ℝ) / ((k : ℝ) - 1) := div_pos (by linarith) (by linarith)
  exact (Real.rpow_eq_zero (Nat.cast_nonneg _) hp_pos.ne').mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _).mp
      hD0 i hi)

private lemma zero_rpow_k_sub_one_div_k (hk : 2 ≤ k) :
    (0 : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) = 0 := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact Real.zero_rpow (div_pos (by linarith) (by linarith)).ne'

private lemma rpow_degree_mul_self (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((k : ℝ) / ((k : ℝ) - 1)) * x = x ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [mul_zero, hcast, Real.zero_rpow (div_pos (by linarith) hkm1_pos).ne']
  · calc x ^ ((k : ℝ) / ((k : ℝ) - 1)) * x
        = x ^ ((k : ℝ) / ((k : ℝ) - 1)) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((k : ℝ) / ((k : ℝ) - 1) + 1) := (Real.rpow_add hx_pos _ _).symm
      _ = x ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) := by
            congr 1; rw [hcast]; field_simp; ring

private lemma sum_degree_mul_holderWeight (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {S : Finset V}
    (hD : 0 < ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) :
    ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
        (((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
            (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
          ((1 : ℝ) / (k : ℝ))) =
      (S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
          (((k : ℝ) - 1) / (k : ℝ)) := by
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  set D : ℝ := ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ p
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hp_pos : 0 < p := div_pos hk_pos hkm1_pos
  have hterm : ∀ i ∈ S,
      (G.toHypergraph.degree i : ℝ) *
          (((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / (k : ℝ))) =
        ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / D ^ ((1 : ℝ) / (k : ℝ))) *
          (G.toHypergraph.degree i : ℝ) ^ p := fun i _ ↦ by
    set d : ℝ := (G.toHypergraph.degree i : ℝ)
    have hd_nonneg : 0 ≤ d := Nat.cast_nonneg _
    have hdp_nonneg : 0 ≤ d ^ p := Real.rpow_nonneg hd_nonneg p
    have hs_nonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    rw [Real.div_rpow (mul_nonneg hs_nonneg hdp_nonneg) hD.le, Real.mul_rpow hs_nonneg hdp_nonneg]
    have hd_combine : d * (d ^ p) ^ ((1 : ℝ) / (k : ℝ)) = d ^ p := by
      rcases hd_nonneg.eq_or_lt with hd0 | hd_pos
      · rw [← hd0, zero_mul, Real.zero_rpow hp_pos.ne']
      · rw [← Real.rpow_mul hd_pos.le]
        calc d * d ^ (p * ((1 : ℝ) / (k : ℝ)))
            = d ^ (1 : ℝ) * d ^ (p * ((1 : ℝ) / (k : ℝ))) := by rw [Real.rpow_one]
          _ = d ^ (1 + p * ((1 : ℝ) / (k : ℝ))) := (Real.rpow_add hd_pos _ _).symm
          _ = d ^ p := by congr 1; dsimp only [p]; field_simp; ring
    calc d * ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (d ^ p) ^ ((1 : ℝ) / (k : ℝ)) /
            D ^ ((1 : ℝ) / (k : ℝ)))
        = ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / D ^ ((1 : ℝ) / (k : ℝ))) *
            (d * (d ^ p) ^ ((1 : ℝ) / (k : ℝ))) := by ring
      _ = ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / D ^ ((1 : ℝ) / (k : ℝ))) * d ^ p := by
            rw [hd_combine]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / D ^ ((1 : ℝ) / (k : ℝ))) * D = _
  have hD_cancel : D / D ^ ((1 : ℝ) / (k : ℝ)) = D ^ (((k : ℝ) - 1) / (k : ℝ)) := by
    calc D / D ^ ((1 : ℝ) / (k : ℝ))
        = D ^ (1 : ℝ) / D ^ ((1 : ℝ) / (k : ℝ)) := by rw [Real.rpow_one]
      _ = D ^ (1 - (1 : ℝ) / (k : ℝ)) := (Real.rpow_sub hD 1 ((1 : ℝ) / (k : ℝ))).symm
      _ = D ^ (((k : ℝ) - 1) / (k : ℝ)) := by congr 1; field_simp
  calc ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / D ^ ((1 : ℝ) / (k : ℝ))) * D
      = (S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (D / D ^ ((1 : ℝ) / (k : ℝ))) := by ring
    _ = (S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) := by rw [hD_cancel]

private lemma directProd_complete_slice_identities [Fintype V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    let b₀ : Fin k := ⟨0, by omega⟩
    let emb : V ↪ V × Fin k := ⟨fun i ↦ (i, b₀), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    let G' := directProd G (TauCeti.UniformHypergraph.complete k (Fin k))
    let S' := S.map emb
    let p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let f : ℝ := ((k - 1).factorial : ℝ)
    IsStrongIndepSet G' S' ∧
      S'.card = S.card ∧
      (∀ i : V, (G'.toHypergraph.degree (i, b₀) : ℝ) =
        f * (G.toHypergraph.degree i : ℝ)) ∧
      (∑ q ∈ S', (G'.toHypergraph.degree q : ℝ)) =
        f * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ∧
      (∑ q ∈ S', (G'.toHypergraph.degree q : ℝ) ^ p) =
        f ^ p * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p ∧
      ((S'.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (∑ q ∈ S', (G'.toHypergraph.degree q : ℝ) ^ p) ^ (((k : ℝ) - 1) / (k : ℝ))) =
        f * ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
          (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p) ^ (((k : ℝ) - 1) / (k : ℝ))) ∧
      ∀ i : V,
        (S'.card : ℝ) * (G'.toHypergraph.degree (i, b₀) : ℝ) ^ p /
            (∑ q ∈ S', (G'.toHypergraph.degree q : ℝ) ^ p) =
          (S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p /
            (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ p) := by
  intro b₀ emb G' S' p f
  obtain ⟨hS', hcard, hdeg⟩ := isStrongIndepSet_prod_singleton (by omega : 1 ≤ k) G S b₀
  have hf_pos : 0 < f := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfp_pos : 0 < f ^ p := Real.rpow_pos_of_pos hf_pos p
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdeg_real : ∀ i : V, (G'.toHypergraph.degree (i, b₀) : ℝ) =
      f * (G.toHypergraph.degree i : ℝ) := fun i ↦ by
    dsimp only [G', f]
    exact_mod_cast hdeg i
  have hsum_deg : (∑ q ∈ S', (G'.toHypergraph.degree q : ℝ)) =
      f * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) := by
    rw [Finset.sum_map, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hdeg_real i
  have hsum_p : (∑ q ∈ S', (G'.toHypergraph.degree q : ℝ) ^ p) =
      f ^ p * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p := by
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (G'.toHypergraph.degree (i, b₀) : ℝ) ^ p = _
    rw [hdeg_real i, Real.mul_rpow hf_pos.le (Nat.cast_nonneg _)]
  have hD_nonneg : 0 ≤ ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hfp_cancel : (f ^ p) ^ (((k : ℝ) - 1) / (k : ℝ)) = f := by
    rw [← Real.rpow_mul hf_pos.le]
    have hexp : p * (((k : ℝ) - 1) / (k : ℝ)) = 1 := by
      dsimp only [p]
      have hk_ne : (k : ℝ) ≠ 0 := by linarith
      have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hk_ne, hkm1_ne]
    rw [hexp, Real.rpow_one]
  have hholder : ((S'.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (∑ q ∈ S', (G'.toHypergraph.degree q : ℝ) ^ p) ^ (((k : ℝ) - 1) / (k : ℝ))) =
      f * ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p) ^ (((k : ℝ) - 1) / (k : ℝ))) := by
    rw [hcard, hsum_p, Real.mul_rpow hfp_pos.le hD_nonneg, hfp_cancel]
    ring
  refine ⟨hS', hcard, hdeg_real, hsum_deg, hsum_p, hholder, fun i ↦ ?_⟩
  rw [hcard, hdeg_real i, Real.mul_rpow hf_pos.le (Nat.cast_nonneg _), hsum_p]
  have hnum : (S.card : ℝ) * (f ^ p * (G.toHypergraph.degree i : ℝ) ^ p) =
      ((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p) * f ^ p := by ring
  have hden : f ^ p * (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ p) =
      (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ p) * f ^ p := mul_comm _ _
  rw [hnum, hden, mul_div_mul_right _ _ hfp_pos.ne']

private lemma directProd_complete_avg_degree [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) :
    ((k : ℝ) * (#(directProd G (TauCeti.UniformHypergraph.complete k (Fin k))).edges : ℝ)) /
        (Fintype.card (V × Fin k) : ℝ) =
      ((k - 1).factorial : ℝ) * (((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hfact : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
  rw [card_directProd_edges, card_edges_complete_fin, mul_one, Fintype.card_prod, Fintype.card_fin]
  push_cast
  rw [hfact]
  field_simp [hk_ne, hn_ne]

private lemma univ_holder_term_eq [Fintype V] [Nonempty V] (hk : 2 ≤ k) {D : ℝ} (hD : 0 ≤ D) :
    ((Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (Fintype.card V : ℝ)) *
        D ^ (((k : ℝ) - 1) / (k : ℝ)) =
      ((1 / (Fintype.card V : ℝ)) * D) ^ (((k : ℝ) - 1) / (k : ℝ)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_split : n ^ ((1 : ℝ) / (k : ℝ)) * n ^ (((k : ℝ) - 1) / (k : ℝ)) = n := by
    rw [← Real.rpow_add hn_pos]
    have hexp : (1 : ℝ) / (k : ℝ) + ((k : ℝ) - 1) / (k : ℝ) = 1 := by
      field_simp [hk_ne]; ring
    rw [hexp, Real.rpow_one]
  have hn_div : n ^ ((1 : ℝ) / (k : ℝ)) / n = (1 / n) ^ (((k : ℝ) - 1) / (k : ℝ)) := by
    rw [Real.div_rpow zero_le_one hn_pos.le, Real.one_rpow, div_eq_div_iff hn_pos.ne'
      (Real.rpow_pos_of_pos hn_pos _).ne', one_mul, hn_split]
  rw [Real.mul_rpow (div_nonneg zero_le_one hn_pos.le) hD, hn_div]

end PrivateHelpers

/-! ### 2. General Subset Quadratic Lower Bound and Laplacian Corollaries -/

section QuadraticBounds

variable {k : ℕ} {V : Type*}

/-- **Quadratic square-root AM–GM spectral lower bound for arbitrary vertex subsets**: for any
connected `k`-uniform hypergraph `G` (`2 ≤ k`) on a nonempty finite vertex type `V`, any
`α ∈ [0, 1)`, and any vertex subset `S : Finset V`,
`ρ_α(G) - km / n ≥ (1 / (k * n)) * (α * ∑_{i ∈ S} d_i *
((((|S| * d_i^{k/(k - 1)} / ∑_{j ∈ S} d_j^{k/(k - 1)})^{1/2}) - 1)^2) +
k * (|S|^{1/k} * (∑_{i ∈ S} d_i^{k/(k - 1)})^{(k - 1)/k} - ∑_{i ∈ S} d_i))`. -/
theorem alphaSpectralRadius_sub_avg_ge_main2 [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) (S : Finset V) :
    (1 / ((k : ℝ) * (Fintype.card V : ℝ))) *
        (α * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                  (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
                ((1 : ℝ) / 2)) - 1) ^ 2) +
          (k : ℝ) *
            ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                  (((k : ℝ) - 1) / (k : ℝ)) -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let b₀ : Fin k := ⟨0, by omega⟩
  let emb : V ↪ V × Fin k := ⟨fun i ↦ (i, b₀), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let G' := directProd G (TauCeti.UniformHypergraph.complete k (Fin k))
  let S' := S.map emb
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  set f : ℝ := ((k - 1).factorial : ℝ)
  have hf_pos : 0 < f := Nat.cast_pos.mpr (Nat.factorial_pos _)
  obtain ⟨hS', _, hdeg_real, hsum_deg, _, hholder, hratio⟩ :=
    directProd_complete_slice_identities hk G S
  have hlem := alphaSpectralRadius_sub_avg_ge_sq_of_isStrongIndepSet hk hα₀ hα₁.le hS'
  rw [alphaSpectralRadius_directProd_complete_fin hk hα₀ hα₁ hGC,
    directProd_complete_avg_degree hk G] at hlem
  have hcard_prod : (Fintype.card (V × Fin k) : ℝ) = (k : ℝ) * (Fintype.card V : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsq_sum : (∑ q ∈ S', (G'.toHypergraph.degree q : ℝ) *
        ((((S'.card : ℝ) * (G'.toHypergraph.degree q : ℝ) ^ p /
            (∑ r ∈ S', (G'.toHypergraph.degree r : ℝ) ^ p)) ^ ((1 : ℝ) / 2)) - 1) ^ 2) =
      f * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
        ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p /
            (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ p)) ^ ((1 : ℝ) / 2)) - 1) ^ 2 := by
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (G'.toHypergraph.degree (i, b₀) : ℝ) *
        ((((S'.card : ℝ) * (G'.toHypergraph.degree (i, b₀) : ℝ) ^ p /
            (∑ r ∈ S', (G'.toHypergraph.degree r : ℝ) ^ p)) ^ ((1 : ℝ) / 2)) - 1) ^ 2 = _
    rw [hratio i, hdeg_real i, mul_assoc]
  rw [hcard_prod, hsq_sum, hholder, hsum_deg] at hlem
  refine le_of_mul_le_mul_left ?_ hf_pos
  linarith

/-- **Unified strong-independent / general-subset quadratic spectral lower bound**: with `c = 1`
when `IsStrongIndepSet G S` and `c = k` otherwise, the quadratic square-root AM–GM lower bound
holds with prefactor `1 / (c * |V|)` for every connected `k`-uniform hypergraph `G` (`2 ≤ k`) and
`α ∈ [0, 1)`. -/
theorem alphaSpectralRadius_sub_avg_ge_main2_strongOrGeneral [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) (S : Finset V) :
    let c : ℝ := by classical exact if IsStrongIndepSet G S then 1 else (k : ℝ)
    (1 / (c * (Fintype.card V : ℝ))) *
        (α * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                  (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
                ((1 : ℝ) / 2)) - 1) ^ 2) +
          (k : ℝ) *
            ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                  (((k : ℝ) - 1) / (k : ℝ)) -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  classical
  dsimp only
  split_ifs with hS
  · rw [one_mul]
    exact alphaSpectralRadius_sub_avg_ge_sq_of_isStrongIndepSet hk hα₀ hα₁.le hS
  · exact alphaSpectralRadius_sub_avg_ge_main2 hk hα₀ hα₁ hGC S

/-- **Whole-vertex-set quadratic $\mathcal{A}_{\alpha}$-spectral lower bound**: for any connected
`k`-uniform hypergraph `G` (`2 ≤ k`) on a nonempty finite vertex type `V` and any `α ∈ [0, 1)`,
`ρ_α(G) ≥ (α / (k * |V|)) *
∑_i d_i * ((((|V| * d_i^{k/(k - 1)} / ∑_j d_j^{k/(k - 1)})^{1/2}) - 1)^2) +
((1 / |V|) * ∑_i d_i^{k/(k - 1)})^{(k - 1)/k}`. -/
theorem alphaSpectralRadius_ge_sq_bound_univ [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) :
    (α / ((k : ℝ) * (Fintype.card V : ℝ))) *
        (∑ i : V, (G.toHypergraph.degree i : ℝ) *
          ((((Fintype.card V : ℝ) *
                (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
              (∑ j : V, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
            ((1 : ℝ) / 2)) - 1) ^ 2) +
      ((1 / (Fintype.card V : ℝ)) *
          ∑ i : V, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
        (((k : ℝ) - 1) / (k : ℝ)) ≤
      alphaSpectralRadius α G := by
  have hmain := alphaSpectralRadius_sub_avg_ge_main2 hk hα₀ hα₁ hGC Finset.univ
  rw [Finset.card_univ] at hmain
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  set D : ℝ := ∑ i : V, (G.toHypergraph.degree i : ℝ) ^ p
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdeg_sum : (∑ i : V, (G.toHypergraph.degree i : ℝ)) = (k : ℝ) * (G.edges.card : ℝ) := by
    exact_mod_cast sum_degree_toHypergraph G
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [hdeg_sum] at hmain
  have hmean := univ_holder_term_eq (V := V) hk hD_nonneg
  have hident :
      (α / ((k : ℝ) * (Fintype.card V : ℝ))) *
          (∑ i : V, (G.toHypergraph.degree i : ℝ) *
            ((((Fintype.card V : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
              ((1 : ℝ) / 2)) - 1) ^ 2) +
        ((1 / (Fintype.card V : ℝ)) * D) ^ (((k : ℝ) - 1) / (k : ℝ)) =
      (1 / ((k : ℝ) * (Fintype.card V : ℝ))) *
          (α * (∑ i : V, (G.toHypergraph.degree i : ℝ) *
                ((((Fintype.card V : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                  ((1 : ℝ) / 2)) - 1) ^ 2) +
            (k : ℝ) *
              ((Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) -
                (k : ℝ) * (G.edges.card : ℝ))) +
        ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
    rw [← hmean]
    field_simp [hk_ne, hn_ne]
    ring
  linarith

/-- **Quadratic refinement of the Kang–Liu–Shan signless Laplacian spectral lower bound**: for any
connected `k`-uniform hypergraph `G` (`2 ≤ k`) on a nonempty finite vertex type `V`,
`ρ(𝒬(G)) = 2 * ρ_{1/2}(G)` exceeds `2 * ((1 / |V|) * ∑_i d_i^{k/(k - 1)})^{(k - 1)/k}` by at least
`(1 / (k * |V|)) *
∑_i d_i * ((((|V| * d_i^{k/(k - 1)} / ∑_j d_j^{k/(k - 1)})^{1/2}) - 1)^2) ≥ 0`. -/
theorem signlessLapSpectralRadius_ge_sq_bound [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hGC : G.toHypergraph.IsConnected) :
    let sqTerm : ℝ :=
      (1 / ((k : ℝ) * (Fintype.card V : ℝ))) *
        ∑ i : V, (G.toHypergraph.degree i : ℝ) *
          ((((Fintype.card V : ℝ) *
                (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
              (∑ j : V, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
            ((1 : ℝ) / 2)) - 1) ^ 2
    let meanTerm : ℝ :=
      ((1 / (Fintype.card V : ℝ)) *
          ∑ i : V, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
        (((k : ℝ) - 1) / (k : ℝ))
    G.toHypergraph.signlessLapSpectralRadius k = 2 * alphaSpectralRadius (1 / 2) G ∧
      2 * meanTerm ≤ sqTerm + 2 * meanTerm ∧
      sqTerm + 2 * meanTerm ≤ G.toHypergraph.signlessLapSpectralRadius k := by
  intro sqTerm meanTerm
  have hrel := (two_mul_alphaSpectralRadius_half hk G).symm
  have hsq_nonneg : 0 ≤ sqTerm :=
    mul_nonneg (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hhalf := alphaSpectralRadius_ge_sq_bound_univ hk
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hGC
  refine ⟨hrel, le_add_of_nonneg_left hsq_nonneg, ?_⟩
  rw [hrel]
  have hcoef : (2 : ℝ) * ((1 / 2 : ℝ) / ((k : ℝ) * (Fintype.card V : ℝ))) =
      1 / ((k : ℝ) * (Fintype.card V : ℝ)) := by ring
  have hmul := mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 2)
  rw [mul_add, ← mul_assoc, hcoef] at hmul
  exact hmul

/-- **Quadratic refinement of the Kang–Liu–Shan Laplacian spectral lower bound for odd-colorable
hypergraphs**: for any connected odd-colorable `k`-uniform hypergraph `G` (`2 ≤ k`, `k` even) on a
nonempty finite vertex type `V`, `ρ(ℒ(G)) = 2 * ρ_{1/2}(G)` satisfies the same quadratic lower
bound as `ρ(𝒬(G))`. -/
theorem lapSpectralRadius_ge_sq_bound_of_isOddColorable [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hGC : G.toHypergraph.IsConnected)
    (hOdd : G.toHypergraph.IsOddColorable k) :
    let sqTerm : ℝ :=
      (1 / ((k : ℝ) * (Fintype.card V : ℝ))) *
        ∑ i : V, (G.toHypergraph.degree i : ℝ) *
          ((((Fintype.card V : ℝ) *
                (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
              (∑ j : V, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
            ((1 : ℝ) / 2)) - 1) ^ 2
    let meanTerm : ℝ :=
      ((1 / (Fintype.card V : ℝ)) *
          ∑ i : V, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
        (((k : ℝ) - 1) / (k : ℝ))
    G.toHypergraph.lapSpectralRadius k = 2 * alphaSpectralRadius (1 / 2) G ∧
      2 * meanTerm ≤ sqTerm + 2 * meanTerm ∧
      sqTerm + 2 * meanTerm ≤ G.toHypergraph.lapSpectralRadius k := by
  have hlap := G.toHypergraph.lapSpectralRadius_eq_signlessLapSpectralRadius_of_isOddColorable
    G.isUniform_toHypergraph hOdd
  obtain ⟨h1, h2, h3⟩ := signlessLapSpectralRadius_ge_sq_bound hk hGC
  exact ⟨hlap.trans h1, h2, h3.trans_eq hlap.symm⟩

end QuadraticBounds

/-! ### 3. General Subset $k$-th Power Convexity Lower Bound, Nonnegativity, and Errata Repair -/

section PowerConvexityBounds

variable {k : ℕ} {V : Type*}

/-- **$k$-th power Jensen spectral lower bound for arbitrary vertex subsets**: for any connected
`k`-uniform hypergraph `G` (`2 ≤ k`) on a nonempty finite vertex type `V`, any `α ∈ [0, 1)`, and any
vertex subset `S : Finset V`,
`ρ_α(G) - km / n ≥ (α / (k^k * n)) * ∑_{i ∈ S} d_i *
((((|S| * d_i^{k/(k - 1)} / ∑_{j ∈ S} d_j^{k/(k - 1)})^{1/k}) + (k - 1))^k - k^k) +
((1 - α) / n) * (|S|^{1/k} * (∑_{i ∈ S} d_i^{k/(k - 1)})^{(k - 1)/k} - ∑_{i ∈ S} d_i)`. -/
theorem alphaSpectralRadius_sub_avg_ge_main3 [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) (S : Finset V) :
    (α / ((k : ℝ) ^ k * (Fintype.card V : ℝ))) *
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
          (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
              ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
      ((1 - α) / (Fintype.card V : ℝ)) *
        ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let b₀ : Fin k := ⟨0, by omega⟩
  let emb : V ↪ V × Fin k := ⟨fun i ↦ (i, b₀), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let G' := directProd G (TauCeti.UniformHypergraph.complete k (Fin k))
  let S' := S.map emb
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  set f : ℝ := ((k - 1).factorial : ℝ)
  have hf_pos : 0 < f := Nat.cast_pos.mpr (Nat.factorial_pos _)
  obtain ⟨hS', _, hdeg_real, hsum_deg, _, hholder, hratio⟩ :=
    directProd_complete_slice_identities hk G S
  have hlem := alphaSpectralRadius_sub_avg_ge_kpow_of_isStrongIndepSet hk hα₀ hα₁.le hS'
  rw [alphaSpectralRadius_directProd_complete_fin hk hα₀ hα₁ hGC,
    directProd_complete_avg_degree hk G] at hlem
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_split : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    simp [pow_succ, mul_comm]
  have hden₁ : (Fintype.card (V × Fin k) : ℝ) * (k : ℝ) ^ (k - 1) =
      (k : ℝ) ^ k * (Fintype.card V : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, hk_split]; push_cast; ring
  have hden₂ : ((1 - α) * (k : ℝ)) / (Fintype.card (V × Fin k) : ℝ) =
      (1 - α) / (Fintype.card V : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast
    exact mul_div_mul_right (1 - α) (Fintype.card V : ℝ) hk_ne
  have hkpow_sum : (∑ q ∈ S', (G'.toHypergraph.degree q : ℝ) *
        (((((S'.card : ℝ) * (G'.toHypergraph.degree q : ℝ) ^ p /
              (∑ r ∈ S', (G'.toHypergraph.degree r : ℝ) ^ p)) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) =
      f * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
        (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p /
              (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ p)) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k) := by
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (G'.toHypergraph.degree (i, b₀) : ℝ) *
        (((((S'.card : ℝ) * (G'.toHypergraph.degree (i, b₀) : ℝ) ^ p /
              (∑ r ∈ S', (G'.toHypergraph.degree r : ℝ) ^ p)) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k) = _
    rw [hratio i, hdeg_real i, mul_assoc]
  rw [hden₁, hden₂, hkpow_sum, hholder, hsum_deg] at hlem
  refine le_of_mul_le_mul_left ?_ hf_pos
  linarith

/-- **Unified strong-independent / general-subset $k$-th power spectral lower bound**: with `c = 1`
when `IsStrongIndepSet G S` and `c = k` otherwise, the $k$-th power Jensen lower bound holds with
prefactors `α / (c * k^{k - 1} * |V|)` and `(1 - α) * k / (c * |V|)` for every connected
`k`-uniform hypergraph `G` (`2 ≤ k`) and `α ∈ [0, 1)`. -/
theorem alphaSpectralRadius_sub_avg_ge_main3_strongOrGeneral [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) (S : Finset V) :
    let c : ℝ := by classical exact if IsStrongIndepSet G S then 1 else (k : ℝ)
    (α / (c * (k : ℝ) ^ (k - 1) * (Fintype.card V : ℝ))) *
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
          (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
              ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
      (((1 - α) * (k : ℝ)) / (c * (Fintype.card V : ℝ))) *
        ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  classical
  dsimp only
  split_ifs with hS
  · have hden₁ : 1 * (k : ℝ) ^ (k - 1) * (Fintype.card V : ℝ) =
        (Fintype.card V : ℝ) * (k : ℝ) ^ (k - 1) := by ring
    rw [hden₁, one_mul]
    exact alphaSpectralRadius_sub_avg_ge_kpow_of_isStrongIndepSet hk hα₀ hα₁.le hS
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_split : (k : ℝ) * (k : ℝ) ^ (k - 1) = (k : ℝ) ^ k := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      simp [pow_succ, mul_comm]
    have hden₂ : ((1 - α) * (k : ℝ)) / ((k : ℝ) * (Fintype.card V : ℝ)) =
        (1 - α) / (Fintype.card V : ℝ) := by
      rw [mul_comm (k : ℝ) (Fintype.card V : ℝ)]
      exact mul_div_mul_right (1 - α) (Fintype.card V : ℝ) hk_ne
    rw [hk_split, hden₂]
    exact alphaSpectralRadius_sub_avg_ge_main3 hk hα₀ hα₁ hGC S

/-- **Unconditional $k$-th power degree-weighted lower bound**: for any `k`-uniform hypergraph `G`
(`2 ≤ k`) and any vertex subset `S : Finset V`,
`k^k * ∑_{i ∈ S} d_i ≤ ∑_{i ∈ S} d_i *
((((|S| * d_i^{k/(k - 1)} / ∑_{j ∈ S} d_j^{k/(k - 1)})^{1/k}) + (k - 1))^k)`. -/
theorem sum_degree_mul_kpow_ge_pow_mul_sum_degree (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    (k : ℝ) ^ k * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
      ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
        ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
              (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k := by
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  set D : ℝ := ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ p
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases hD_nonneg.eq_or_lt with hD0 | hD_pos
  · have hd0 := degree_eq_zero_of_sum_rpow_eq_zero hk hD0.symm
    rw [Finset.sum_eq_zero hd0, mul_zero,
      Finset.sum_eq_zero fun i hi ↦ by rw [hd0 i hi, zero_mul]]
  · have hpt : ∀ i ∈ S,
        (k : ℝ) ^ k * ((G.toHypergraph.degree i : ℝ) *
          (((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / (k : ℝ)))) ≤
          (G.toHypergraph.degree i : ℝ) *
            ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k := fun i _ ↦ by
      set a : ℝ := ((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / (k : ℝ))
      have ha_nonneg : 0 ≤ a := Real.rpow_nonneg
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          hD_pos.le) _
      have hbern : (k : ℝ) ^ k * a ≤ (a + ((k : ℝ) - 1)) ^ k := by
        linarith [pow_mul_sub_one_le_add_sub_one_pow_sub_pow hk ha_nonneg]
      have hmul := mul_le_mul_of_nonneg_left hbern (Nat.cast_nonneg (G.toHypergraph.degree i))
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [← Finset.mul_sum, sum_degree_mul_holderWeight hk hD_pos] at hsum
    have hhold := holder_rpow_degree_le (S := S) hk
      (d := fun i ↦ (G.toHypergraph.degree i : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
    have hkk_nonneg : (0 : ℝ) ≤ (k : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg k) k
    exact (mul_le_mul_of_nonneg_left hhold hkk_nonneg).trans hsum

/-- **Nonnegativity of the $k$-th power convexity excess**: for `2 ≤ k`, `0 ≤ α ≤ 1`, and any
`k`-uniform hypergraph `G` on a finite vertex type `V` and subset `S : Finset V`, the lower bound
excess in `alphaSpectralRadius_sub_avg_ge_main3` is nonnegative. -/
theorem main3_bound_nonneg [Fintype V] (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    0 ≤ (α / ((k : ℝ) ^ k * (Fintype.card V : ℝ))) *
          (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
            (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                  (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
                ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
        ((1 - α) / (Fintype.card V : ℝ)) *
          ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                (((k : ℝ) - 1) / (k : ℝ)) -
            ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) := by
  have hkpow := sum_degree_mul_kpow_ge_pow_mul_sum_degree hk G S
  have hsplit :
      (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
        (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
              (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) =
      (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
        ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
              (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k) -
        (k : ℝ) ^ k * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) := by
    rw [mul_comm ((k : ℝ) ^ k), Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
  have h1_nonneg : 0 ≤ ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
      (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
            (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
          ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k) := by
    rw [hsplit]; linarith
  have hhold := holder_rpow_degree_le (S := S) hk
    (d := fun i ↦ (G.toHypergraph.degree i : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
  exact add_nonneg
    (mul_nonneg (div_nonneg hα₀ (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) k)
      (Nat.cast_nonneg _))) h1_nonneg)
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hα₁) (Nat.cast_nonneg _)) (sub_nonneg.mpr hhold))

/-- **Improvement over the average-degree spectral lower bound**: for any connected `k`-uniform
hypergraph `G` (`2 ≤ k`) on a nonempty finite vertex type `V`, `α ∈ [0, 1)`, and `S : Finset V`,
the $k$-th power convexity lower bound lies between `km / n` and `alphaSpectralRadius α G`. -/
theorem alphaSpectralRadius_ge_main3_ge_avg [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) (S : Finset V) :
    let excess : ℝ :=
      (α / ((k : ℝ) ^ k * (Fintype.card V : ℝ))) *
          (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
            (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                  (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
                ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
        ((1 - α) / (Fintype.card V : ℝ)) *
          ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                (((k : ℝ) - 1) / (k : ℝ)) -
            ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))
    ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) ≤
        excess + ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) ∧
      excess + ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) ≤
        alphaSpectralRadius α G := by
  intro excess
  exact ⟨le_add_of_nonneg_left (main3_bound_nonneg hk hα₀ hα₁.le G S),
    by linarith [alphaSpectralRadius_sub_avg_ge_main3 hk hα₀ hα₁ hGC S]⟩

/-- **Normalized comonotone Chebyshev inequality for $k$-th power degree weights**: for `2 ≤ k`,
any `k`-uniform hypergraph `G`, and any `S : Finset V`,
`(1 / |S|) * (∑_{i ∈ S} d_i) * (∑_{i ∈ S} (a_i + (k - 1))^k) ≤
∑_{i ∈ S} d_i * (a_i + (k - 1))^k`. -/
theorem chebyshev_kpow_degree_div_card_le (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    (1 / (S.card : ℝ)) * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) *
        (∑ i ∈ S,
          ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
              ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k) ≤
      ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
        ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
              (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp
  · set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    set D : ℝ := ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ p
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hp_nonneg : 0 ≤ p := div_nonneg (by linarith) (by linarith)
    have hinv_k_nonneg : 0 ≤ (1 : ℝ) / (k : ℝ) := div_nonneg zero_le_one (by linarith)
    have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    let d : V → ℝ := fun i ↦ (G.toHypergraph.degree i : ℝ)
    let g : V → ℝ := fun i ↦
      ((((S.card : ℝ) * (d i) ^ p / D) ^ ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k
    have hg_mono : ∀ {i j : V}, d i ≤ d j → g i ≤ g j := fun {i j} hij ↦ by
      have hdi : 0 ≤ d i := Nat.cast_nonneg _
      have hdp : (d i) ^ p ≤ (d j) ^ p := Real.rpow_le_rpow hdi hij hp_nonneg
      have hq : (S.card : ℝ) * (d i) ^ p / D ≤ (S.card : ℝ) * (d j) ^ p / D :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdp (Nat.cast_nonneg _)) hD_nonneg
      have hq_nonneg : 0 ≤ (S.card : ℝ) * (d i) ^ p / D :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hdi p)) hD_nonneg
      have ha : ((S.card : ℝ) * (d i) ^ p / D) ^ ((1 : ℝ) / (k : ℝ)) ≤
          ((S.card : ℝ) * (d j) ^ p / D) ^ ((1 : ℝ) / (k : ℝ)) :=
        Real.rpow_le_rpow hq_nonneg hq hinv_k_nonneg
      have hbase_nonneg :
          0 ≤ ((S.card : ℝ) * (d i) ^ p / D) ^ ((1 : ℝ) / (k : ℝ)) + ((k : ℝ) - 1) :=
        add_nonneg (Real.rpow_nonneg hq_nonneg _) (by linarith)
      exact pow_le_pow_left₀ hbase_nonneg (by linarith) k
    have hterm_nonneg : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ (d i - d j) * (g i - g j) := fun i _ j _ ↦ by
      rcases le_total (d i) (d j) with hij | hji
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hij) (sub_nonpos.mpr (hg_mono hij))
      · exact mul_nonneg (sub_nonneg.mpr hji) (sub_nonneg.mpr (hg_mono hji))
    have hsum_nonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (d i - d j) * (g i - g j) :=
      Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ hterm_nonneg i hi j hj
    have hlag : (∑ i ∈ S, ∑ j ∈ S, (d i - d j) * (g i - g j)) =
        2 * (S.card : ℝ) * (∑ i ∈ S, d i * g i) - 2 * (∑ i ∈ S, d i) * (∑ i ∈ S, g i) := by
      have hexp : ∀ i ∈ S, (∑ j ∈ S, (d i - d j) * (g i - g j)) =
          (S.card : ℝ) * (d i * g i) - d i * (∑ j ∈ S, g j) -
            g i * (∑ j ∈ S, d j) + ∑ j ∈ S, d j * g j := fun i _ ↦ by
        have hsub : (∑ j ∈ S, (d i - d j) * (g i - g j)) =
            ∑ j ∈ S, (((d i * g i - d i * g j) - g i * d j) + d j * g j) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hlag] at hsum_nonneg
    have hs_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    have hprod : (∑ i ∈ S, d i) * (∑ i ∈ S, g i) ≤ (S.card : ℝ) * ∑ i ∈ S, d i * g i := by
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hprod (div_nonneg zero_le_one hs_pos.le)
    have hcancel : (1 / (S.card : ℝ)) * ((S.card : ℝ) * ∑ i ∈ S, d i * g i) =
        ∑ i ∈ S, d i * g i := by field_simp [hs_pos.ne']
    rw [hcancel, ← mul_assoc] at hdiv
    exact hdiv

/-- **Counterexample to the unnormalized Chebyshev intermediate step**: on the connected
`3`-uniform hypergraph `tightTwoEdgeWitness` (`V = Fin 4`, `#edges = 2`) with `S = {0, 1}`, the
left-hand side `∑_{i ∈ S} d_i (a_i + 2)^3` equals `108` whereas the unnormalized product
`(∑_{i ∈ S} d_i) * (∑_{i ∈ S} (a_i + 2)^3)` equals `216`, refuting the unnormalized first step
while satisfying all standing connectedness, uniformity, and edge-nonemptiness hypotheses. -/
theorem remark_kpow_unnormalized_step_counterexample :
    let G := tightTwoEdgeWitness
    let S : Finset (Fin 4) := {0, 1}
    let lhs : ℝ :=
      ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
        ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1)) /
              (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1)))) ^
            ((1 : ℝ) / (3 : ℝ))) + ((3 : ℝ) - 1)) ^ 3
    let unnormMid : ℝ :=
      (∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) *
        (∑ i ∈ S,
          ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1)) /
                (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1)))) ^
              ((1 : ℝ) / (3 : ℝ))) + ((3 : ℝ) - 1)) ^ 3)
    G.toHypergraph.IsConnected ∧
      G.edges.Nonempty ∧
      lhs = 108 ∧
      unnormMid = 216 ∧
      ¬ (unnormMid ≤ lhs) := by
  intro G S lhs unnormMid
  have hdeg0 : G.toHypergraph.degree 0 = 2 := by
    rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]; decide
  have hdeg1 : G.toHypergraph.degree 1 = 2 := by
    rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]; decide
  have hScard : S.card = 2 := by decide
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have hsum_deg : (∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) = 4 := by
    dsimp only [S]
    rw [Finset.sum_pair h01, hdeg0, hdeg1]
    norm_num
  have hD : (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1))) =
      2 * (2 : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1)) := by
    dsimp only [S]
    rw [Finset.sum_pair h01, hdeg0, hdeg1]
    push_cast
    ring
  have h2pow_ne : (2 : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1)) ≠ 0 :=
    (Real.rpow_pos_of_pos two_pos _).ne'
  have hratio0 :
      (S.card : ℝ) * (G.toHypergraph.degree 0 : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1)) /
          (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1))) = 1 := by
    rw [hScard, hdeg0, hD]; push_cast; exact div_self (mul_ne_zero two_ne_zero h2pow_ne)
  have hratio1 :
      (S.card : ℝ) * (G.toHypergraph.degree 1 : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1)) /
          (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1))) = 1 := by
    rw [hScard, hdeg1, hD]; push_cast; exact div_self (mul_ne_zero two_ne_zero h2pow_ne)
  have hlhs : lhs = 108 := by
    dsimp only [lhs]
    change (∑ i ∈ ({0, 1} : Finset (Fin 4)), _) = 108
    rw [Finset.sum_pair h01, hratio0, hratio1, hdeg0, hdeg1, Real.one_rpow]
    norm_num
  have hmid : unnormMid = 216 := by
    dsimp only [unnormMid]
    rw [hsum_deg]
    change 4 * (∑ i ∈ ({0, 1} : Finset (Fin 4)), _) = 216
    rw [Finset.sum_pair h01, hratio0, hratio1, Real.one_rpow]
    norm_num
  exact ⟨tightTwoEdgeWitness_properties.1, ⟨{0, 1, 2}, by decide⟩, hlhs, hmid,
    by rw [hlhs, hmid]; norm_num⟩

/-- **Whole-vertex-set $k$-th power $\mathcal{A}_{\alpha}$-spectral lower bound**: for any connected
`k`-uniform hypergraph `G` (`2 ≤ k`) on a nonempty finite vertex type `V` and any `α ∈ [0, 1)`,
`ρ_α(G) ≥ (α / (k^k * |V|)) * ∑_i d_i *
((((|V| * d_i^{k/(k - 1)} / ∑_j d_j^{k/(k - 1)})^{1/k}) + (k - 1))^k) +
(1 - α) * ((1 / |V|) * ∑_i d_i^{k/(k - 1)})^{(k - 1)/k}`. -/
theorem alphaSpectralRadius_ge_kpow_bound_univ [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) :
    (α / ((k : ℝ) ^ k * (Fintype.card V : ℝ))) *
        (∑ i : V, (G.toHypergraph.degree i : ℝ) *
          ((((Fintype.card V : ℝ) *
                (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
              (∑ j : V, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k) +
      (1 - α) *
        ((1 / (Fintype.card V : ℝ)) *
            ∑ i : V, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
          (((k : ℝ) - 1) / (k : ℝ)) ≤
      alphaSpectralRadius α G := by
  have hmain := alphaSpectralRadius_sub_avg_ge_main3 hk hα₀ hα₁ hGC Finset.univ
  rw [Finset.card_univ] at hmain
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  set D : ℝ := ∑ i : V, (G.toHypergraph.degree i : ℝ) ^ p
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdeg_sum : (∑ i : V, (G.toHypergraph.degree i : ℝ)) = (k : ℝ) * (G.edges.card : ℝ) := by
    exact_mod_cast sum_degree_toHypergraph G
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkk_ne : (k : ℝ) ^ k ≠ 0 := (pow_pos hk_pos k).ne'
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hsplit :
      (∑ i : V, (G.toHypergraph.degree i : ℝ) *
        (((((Fintype.card V : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) =
      (∑ i : V, (G.toHypergraph.degree i : ℝ) *
        ((((Fintype.card V : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k) -
        (k : ℝ) ^ k * ((k : ℝ) * (G.edges.card : ℝ)) := by
    rw [← hdeg_sum, mul_comm ((k : ℝ) ^ k), Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
  rw [hsplit, hdeg_sum] at hmain
  have hmean := univ_holder_term_eq (V := V) hk hD_nonneg
  have hident :
      (α / ((k : ℝ) ^ k * (Fintype.card V : ℝ))) *
          (∑ i : V, (G.toHypergraph.degree i : ℝ) *
            ((((Fintype.card V : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
              ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k) +
        (1 - α) * ((1 / (Fintype.card V : ℝ)) * D) ^ (((k : ℝ) - 1) / (k : ℝ)) =
      (α / ((k : ℝ) ^ k * (Fintype.card V : ℝ))) *
          ((∑ i : V, (G.toHypergraph.degree i : ℝ) *
              ((((Fintype.card V : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k) -
            (k : ℝ) ^ k * ((k : ℝ) * (G.edges.card : ℝ))) +
        ((1 - α) / (Fintype.card V : ℝ)) *
          ((Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) -
            (k : ℝ) * (G.edges.card : ℝ)) +
        ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
    rw [← hmean]
    field_simp [hkk_ne, hn_ne]
    ring
  linarith

end PowerConvexityBounds

/-! ### 4. Dominance of the First Subset Spectral Bound Over Both Convexity Bounds -/

section BoundComparisons

variable {k : ℕ} {V : Type*}

/-- **Dominance of the first subset bound over the quadratic subset bound**: for `2 ≤ k`, `0 ≤ α`,
any `k`-uniform hypergraph `G` on a finite vertex type `V`, and any `S : Finset V`, the quadratic
lower bound is less than or equal to the first subset degree-power lower bound. -/
theorem main2_bound_le_main1_bound [Fintype V] (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α)
    (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    (1 / ((k : ℝ) * (Fintype.card V : ℝ))) *
        (α * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                  (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
                ((1 : ℝ) / 2)) - 1) ^ 2) +
          (k : ℝ) *
            ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                  (((k : ℝ) - 1) / (k : ℝ)) -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
      (1 / ((k : ℝ) * (Fintype.card V : ℝ))) *
        (α * ((S.card : ℝ) *
              (∑ i ∈ S,
                (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
            ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
          (1 - α) * (k : ℝ) *
            ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                  (((k : ℝ) - 1) / (k : ℝ)) -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) := by
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  set D : ℝ := ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ p
  have hpref : 0 ≤ 1 / ((k : ℝ) * (Fintype.card V : ℝ)) :=
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ hpref
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases hD_nonneg.eq_or_lt with hD0 | hD_pos
  · have hd0 := degree_eq_zero_of_sum_rpow_eq_zero hk hD0.symm
    have hsum0 : ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) = 0 := Finset.sum_eq_zero hd0
    have hsq0 : (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
        ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / 2)) - 1) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hd0 i hi, zero_mul]
    rw [hsq0, ← hD0, div_zero, zero_rpow_k_sub_one_div_k hk, hsum0]
    simp
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpt : ∀ i ∈ S,
        (G.toHypergraph.degree i : ℝ) *
            (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / 2)) - 1) ^ 2 +
              (k : ℝ) *
                ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / (k : ℝ))) -
                  1)) ≤
          (G.toHypergraph.degree i : ℝ) *
            ((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D - 1) := fun i _ ↦ by
      set q : ℝ := (S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D
      have hq_nonneg : 0 ≤ q :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          hD_pos.le
      set a : ℝ := q ^ ((1 : ℝ) / (k : ℝ))
      have ha_nonneg : 0 ≤ a := Real.rpow_nonneg hq_nonneg _
      have hak2 : a ^ ((k : ℝ) / 2) = q ^ ((1 : ℝ) / 2) := by
        dsimp only [a]
        rw [← Real.rpow_mul hq_nonneg]
        congr 1; field_simp [hk_ne]
      have hq_sq : (q ^ ((1 : ℝ) / 2)) ^ 2 = q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nonneg]
        norm_num
      have hamgm := mul_le_two_mul_rpow_half_add_sub_two hk ha_nonneg
      rw [hak2] at hamgm
      have hscalar : (q ^ ((1 : ℝ) / 2) - 1) ^ 2 + (k : ℝ) * (a - 1) ≤ q - 1 := by
        have hexp : (q ^ ((1 : ℝ) / 2) - 1) ^ 2 =
            (q ^ ((1 : ℝ) / 2)) ^ 2 - 2 * q ^ ((1 : ℝ) / 2) + 1 := by ring
        rw [hexp, hq_sq]
        linarith
      exact mul_le_mul_of_nonneg_left hscalar (Nat.cast_nonneg _)
    have hsum := Finset.sum_le_sum hpt
    have hLHS_sum :
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
            (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / 2)) - 1) ^ 2 +
              (k : ℝ) *
                ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / (k : ℝ))) -
                  1))) =
          (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / 2)) - 1) ^ 2) +
            (k : ℝ) *
              ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) -
                ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) := by
      have hdist : ∀ i ∈ S,
          (G.toHypergraph.degree i : ℝ) *
              (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / 2)) - 1) ^ 2 +
                (k : ℝ) *
                  ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / (k : ℝ))) -
                    1)) =
            (G.toHypergraph.degree i : ℝ) *
                ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / 2)) - 1) ^ 2 +
              (k : ℝ) * ((G.toHypergraph.degree i : ℝ) *
                (((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / (k : ℝ))) -
                (G.toHypergraph.degree i : ℝ)) := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hdist, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, sum_degree_mul_holderWeight hk hD_pos]
    have hRHS_sum :
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
            ((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D - 1)) =
          (S.card : ℝ) *
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
              D -
            ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) := by
      have hterm : ∀ i ∈ S,
          (G.toHypergraph.degree i : ℝ) *
              ((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D - 1) =
            ((S.card : ℝ) *
                (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) / D) -
              (G.toHypergraph.degree i : ℝ) := fun i _ ↦ by
        rw [← rpow_degree_mul_self hk (Nat.cast_nonneg _)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hLHS_sum, hRHS_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum hα₀
    linarith

/-- **Dominance of the first subset bound over the $k$-th power subset bound**: for `2 ≤ k`,
`0 ≤ α`, any `k`-uniform hypergraph `G` on a finite vertex type `V`, and any `S : Finset V`, the
$k$-th power convexity lower bound is less than or equal to the first subset degree-power lower
bound. -/
theorem main3_bound_le_main1_bound [Fintype V] (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α)
    (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    (α / ((k : ℝ) ^ k * (Fintype.card V : ℝ))) *
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
          (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
              ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
      ((1 - α) / (Fintype.card V : ℝ)) *
        ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
      (1 / ((k : ℝ) * (Fintype.card V : ℝ))) *
        (α * ((S.card : ℝ) *
              (∑ i ∈ S,
                (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
            ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
          (1 - α) * (k : ℝ) *
            ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                  (((k : ℝ) - 1) / (k : ℝ)) -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) := by
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  set D : ℝ := ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ p
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases hD_nonneg.eq_or_lt with hD0 | hD_pos
  · have hd0 := degree_eq_zero_of_sum_rpow_eq_zero hk hD0.symm
    have hsum0 : ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) = 0 := Finset.sum_eq_zero hd0
    have hkpow0 : (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
        (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hd0 i hi, zero_mul]
    rw [hkpow0, ← hD0, div_zero, zero_rpow_k_sub_one_div_k hk, hsum0]
    simp
  · have hpt : ∀ i ∈ S,
        (G.toHypergraph.degree i : ℝ) *
            ((((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k) /
              (k : ℝ) ^ (k - 1)) ≤
          (G.toHypergraph.degree i : ℝ) *
            ((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D - 1) := fun i _ ↦ by
      set q : ℝ := (S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D
      have hq_nonneg : 0 ≤ q :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          hD_pos.le
      set a : ℝ := q ^ ((1 : ℝ) / (k : ℝ))
      have ha_nonneg : 0 ≤ a := Real.rpow_nonneg hq_nonneg _
      have hak : a ^ k = q := by
        dsimp only [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nonneg, one_div_mul_cancel hk_ne, Real.rpow_one]
      have hconv := add_sub_one_pow_sub_pow_div_le_pow_sub_one hk ha_nonneg
      rw [hak] at hconv
      exact mul_le_mul_of_nonneg_left hconv (Nat.cast_nonneg _)
    have hsum := Finset.sum_le_sum hpt
    have hLHS_sum :
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
            ((((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k) /
              (k : ℝ) ^ (k - 1))) =
          (1 / (k : ℝ) ^ (k - 1)) *
            ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                  ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hRHS_sum :
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
            ((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D - 1)) =
          (S.card : ℝ) *
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
              D -
            ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) := by
      have hterm : ∀ i ∈ S,
          (G.toHypergraph.degree i : ℝ) *
              ((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D - 1) =
            ((S.card : ℝ) *
                (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) / D) -
              (G.toHypergraph.degree i : ℝ) := fun i _ ↦ by
        rw [← rpow_degree_mul_self hk (Nat.cast_nonneg _)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hLHS_sum, hRHS_sum] at hsum
    have hcoef_nonneg : 0 ≤ α / ((k : ℝ) * (Fintype.card V : ℝ)) :=
      div_nonneg hα₀ (mul_nonneg hk_pos.le (Nat.cast_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hsum hcoef_nonneg
    have hk_split : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      simp [pow_succ, mul_comm]
    have hpref1 :
        (α / ((k : ℝ) * (Fintype.card V : ℝ))) * (1 / (k : ℝ) ^ (k - 1)) =
          α / ((k : ℝ) ^ k * (Fintype.card V : ℝ)) := by
      rw [hk_split, div_mul_div_comm, mul_one]
      congr 1; ring
    have hpref2 :
        (1 / ((k : ℝ) * (Fintype.card V : ℝ))) * ((1 - α) * (k : ℝ)) =
          (1 - α) / (Fintype.card V : ℝ) := by
      rw [one_div_mul_eq_div, mul_comm (k : ℝ) (Fintype.card V : ℝ),
        mul_div_mul_right _ _ hk_ne]
    set H : ℝ := (S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) -
        ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)
    have hR :
        (1 / ((k : ℝ) * (Fintype.card V : ℝ))) *
            (α * ((S.card : ℝ) *
                  (∑ i ∈ S,
                    (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
                  D -
                ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
              (1 - α) * (k : ℝ) * H) =
          (α / ((k : ℝ) * (Fintype.card V : ℝ))) *
              ((S.card : ℝ) *
                  (∑ i ∈ S,
                    (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
                  D -
                ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
            ((1 - α) / (Fintype.card V : ℝ)) * H := by
      rw [mul_add, ← mul_assoc (1 / ((k : ℝ) * (Fintype.card V : ℝ))) ((1 - α) * (k : ℝ)) H,
        hpref2]
      congr 1; ring
    rw [← mul_assoc, hpref1] at hmul
    rw [hR]
    linarith

end BoundComparisons

/-! ### 5. Specializations to Transversals, Dominating Sets, Independent Sets, and Vertex Cuts -/

section CombinatorialSpecializations

variable {k : ℕ} {V : Type*}

/-- **Quadratic spectral lower bound for a vertex cover (transversal)**: if `S` is a vertex cover of
`G.toHypergraph`, then `G.toHypergraph.vertexCoverNum ≤ S.card` and the quadratic lower bound holds
for `S`. -/
theorem alphaSpectralRadius_sub_avg_ge_main2_of_isVertexCover [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V}
    (hS : G.toHypergraph.IsVertexCover (S : Set V)) :
    G.toHypergraph.vertexCoverNum ≤ (S.card : ℕ∞) ∧
      (1 / ((k : ℝ) * (Fintype.card V : ℝ))) *
          (α * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
                ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                    (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
                  ((1 : ℝ) / 2)) - 1) ^ 2) +
            (k : ℝ) *
              ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                  (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                    (((k : ℝ) - 1) / (k : ℝ)) -
                ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
        alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) :=
  ⟨Set.encard_coe_eq_coe_finsetCard S ▸ hS.vertexCoverNum_le_encard,
    alphaSpectralRadius_sub_avg_ge_main2 hk hα₀ hα₁ hGC S⟩

/-- **$k$-th power spectral lower bound for a vertex cover (transversal)**: if `S` is a vertex cover
of `G.toHypergraph`, then `G.toHypergraph.vertexCoverNum ≤ S.card` and the $k$-th power convexity
lower bound holds for `S`. -/
theorem alphaSpectralRadius_sub_avg_ge_main3_of_isVertexCover [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V}
    (hS : G.toHypergraph.IsVertexCover (S : Set V)) :
    G.toHypergraph.vertexCoverNum ≤ (S.card : ℕ∞) ∧
      (α / ((k : ℝ) ^ k * (Fintype.card V : ℝ))) *
          (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
            (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                  (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
                ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
        ((1 - α) / (Fintype.card V : ℝ)) *
          ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                (((k : ℝ) - 1) / (k : ℝ)) -
            ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
        alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) :=
  ⟨Set.encard_coe_eq_coe_finsetCard S ▸ hS.vertexCoverNum_le_encard,
    alphaSpectralRadius_sub_avg_ge_main3 hk hα₀ hα₁ hGC S⟩

/-- **Quadratic spectral lower bound for a dominating set**: if `S` dominates the primal graph of
`G.toHypergraph`, then `G.toHypergraph.primalGraph.dominationNumber ≤ S.card` and the quadratic
lower bound holds for `S`. -/
theorem alphaSpectralRadius_sub_avg_ge_main2_of_isDominatingSet [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V}
    (hS : G.toHypergraph.primalGraph.IsDominatingSet (S : Set V)) :
    G.toHypergraph.primalGraph.dominationNumber ≤ S.card ∧
      (1 / ((k : ℝ) * (Fintype.card V : ℝ))) *
          (α * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
                ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                    (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
                  ((1 : ℝ) / 2)) - 1) ^ 2) +
            (k : ℝ) *
              ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                  (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                    (((k : ℝ) - 1) / (k : ℝ)) -
                ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
        alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) :=
  ⟨SimpleGraph.dominationNumber_le_of_isDominatingSet hS,
    alphaSpectralRadius_sub_avg_ge_main2 hk hα₀ hα₁ hGC S⟩

/-- **$k$-th power spectral lower bound for a dominating set**: if `S` dominates the primal graph of
`G.toHypergraph`, then `G.toHypergraph.primalGraph.dominationNumber ≤ S.card` and the $k$-th power
convexity lower bound holds for `S`. -/
theorem alphaSpectralRadius_sub_avg_ge_main3_of_isDominatingSet [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V}
    (hS : G.toHypergraph.primalGraph.IsDominatingSet (S : Set V)) :
    G.toHypergraph.primalGraph.dominationNumber ≤ S.card ∧
      (α / ((k : ℝ) ^ k * (Fintype.card V : ℝ))) *
          (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
            (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                  (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
                ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
        ((1 - α) / (Fintype.card V : ℝ)) *
          ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                (((k : ℝ) - 1) / (k : ℝ)) -
            ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
        alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) :=
  ⟨SimpleGraph.dominationNumber_le_of_isDominatingSet hS,
    alphaSpectralRadius_sub_avg_ge_main3 hk hα₀ hα₁ hGC S⟩

/-- **Quadratic spectral lower bound for a maximum strong independent set**: for any `k`-uniform
hypergraph `G` (`2 ≤ k`), `α ∈ [0, 1]`, and maximum strong independent set `S`, the `c = 1`
quadratic lower bound holds in terms of `strongIndepNum G`. -/
theorem alphaSpectralRadius_sub_avg_ge_main2_of_isMaxStrongIndepSet [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {G : TauCeti.UniformHypergraph k V}
    {S : Finset V} (hS : IsMaxStrongIndepSet G S) :
    (1 / (Fintype.card V : ℝ)) *
        (α * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((strongIndepNum G : ℝ) *
                    (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                  (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
                ((1 : ℝ) / 2)) - 1) ^ 2) +
          (k : ℝ) *
            ((strongIndepNum G : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                  (((k : ℝ) - 1) / (k : ℝ)) -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  rcases isMaxStrongIndepSet_iff.mp hS with ⟨hS_ind, hS_card⟩
  rw [← hS_card]
  exact alphaSpectralRadius_sub_avg_ge_sq_of_isStrongIndepSet hk hα₀ hα₁ hS_ind

/-- **$k$-th power spectral lower bound for a maximum strong independent set**: for any `k`-uniform
hypergraph `G` (`2 ≤ k`), `α ∈ [0, 1]`, and maximum strong independent set `S`, the `c = 1` $k$-th
power convexity lower bound holds in terms of `strongIndepNum G`. -/
theorem alphaSpectralRadius_sub_avg_ge_main3_of_isMaxStrongIndepSet [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {G : TauCeti.UniformHypergraph k V}
    {S : Finset V} (hS : IsMaxStrongIndepSet G S) :
    (α / ((Fintype.card V : ℝ) * (k : ℝ) ^ (k - 1))) *
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
          (((((strongIndepNum G : ℝ) *
                  (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
              ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
      ((1 - α) * (k : ℝ) / (Fintype.card V : ℝ)) *
        ((strongIndepNum G : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  rcases isMaxStrongIndepSet_iff.mp hS with ⟨hS_ind, hS_card⟩
  rw [← hS_card]
  exact alphaSpectralRadius_sub_avg_ge_kpow_of_isStrongIndepSet hk hα₀ hα₁ hS_ind

/-- **Quadratic spectral lower bound for a maximum weak independent set**: for any connected
`k`-uniform hypergraph `G` (`2 ≤ k`), `α ∈ [0, 1)`, and maximum weak independent set `S`, the
quadratic lower bound holds in terms of `weakIndepNum G`. -/
theorem alphaSpectralRadius_sub_avg_ge_main2_of_isMaxWeakIndepSet [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V} (hS : IsMaxWeakIndepSet G S) :
    (1 / ((k : ℝ) * (Fintype.card V : ℝ))) *
        (α * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((weakIndepNum G : ℝ) *
                    (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                  (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
                ((1 : ℝ) / 2)) - 1) ^ 2) +
          (k : ℝ) *
            ((weakIndepNum G : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                  (((k : ℝ) - 1) / (k : ℝ)) -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  rw [← (isMaxWeakIndepSet_iff.mp hS).2]
  exact alphaSpectralRadius_sub_avg_ge_main2 hk hα₀ hα₁ hGC S

/-- **$k$-th power spectral lower bound for a maximum weak independent set**: for any connected
`k`-uniform hypergraph `G` (`2 ≤ k`), `α ∈ [0, 1)`, and maximum weak independent set `S`, the $k$-th
power convexity lower bound holds in terms of `weakIndepNum G`. -/
theorem alphaSpectralRadius_sub_avg_ge_main3_of_isMaxWeakIndepSet [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V} (hS : IsMaxWeakIndepSet G S) :
    (α / ((k : ℝ) ^ k * (Fintype.card V : ℝ))) *
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
          (((((weakIndepNum G : ℝ) *
                  (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
              ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
      ((1 - α) / (Fintype.card V : ℝ)) *
        ((weakIndepNum G : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  rw [← (isMaxWeakIndepSet_iff.mp hS).2]
  exact alphaSpectralRadius_sub_avg_ge_main3 hk hα₀ hα₁ hGC S

/-- **Quadratic spectral lower bound for a minimum vertex cut**: for any connected `k`-uniform
hypergraph `G` (`2 ≤ k`), `α ∈ [0, 1)`, and minimum vertex cut `S`, the unified `c`-form quadratic
lower bound holds in terms of `vertexConnectivity G`. -/
theorem alphaSpectralRadius_sub_avg_ge_main2_of_isMinVertexCut [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V} (hS : IsMinVertexCut G S) :
    let c : ℝ := by classical exact if IsStrongIndepSet G S then 1 else (k : ℝ)
    (1 / (c * (Fintype.card V : ℝ))) *
        (α * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((vertexConnectivity G : ℝ) *
                    (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                  (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
                ((1 : ℝ) / 2)) - 1) ^ 2) +
          (k : ℝ) *
            ((vertexConnectivity G : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                  (((k : ℝ) - 1) / (k : ℝ)) -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  dsimp only
  rw [← (isMinVertexCut_iff.mp hS).2]
  exact alphaSpectralRadius_sub_avg_ge_main2_strongOrGeneral hk hα₀ hα₁ hGC S

/-- **$k$-th power spectral lower bound for a minimum vertex cut**: for any connected `k`-uniform
hypergraph `G` (`2 ≤ k`), `α ∈ [0, 1)`, and minimum vertex cut `S`, the unified `c`-form $k$-th
power convexity lower bound holds in terms of `vertexConnectivity G`. -/
theorem alphaSpectralRadius_sub_avg_ge_main3_of_isMinVertexCut [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V} (hS : IsMinVertexCut G S) :
    let c : ℝ := by classical exact if IsStrongIndepSet G S then 1 else (k : ℝ)
    (α / (c * (k : ℝ) ^ (k - 1) * (Fintype.card V : ℝ))) *
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
          (((((vertexConnectivity G : ℝ) *
                  (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
              ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
      (((1 - α) * (k : ℝ)) / (c * (Fintype.card V : ℝ))) *
        ((vertexConnectivity G : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  dsimp only
  rw [← (isMinVertexCut_iff.mp hS).2]
  exact alphaSpectralRadius_sub_avg_ge_main3_strongOrGeneral hk hα₀ hα₁ hGC S

end CombinatorialSpecializations

/-! ### 6. Intended-Domain Non-Vacuity Witness for Odd-Colorable $4$-Uniform Hypergraphs -/

section NonVacuityWitnesses

/-- Concrete connected irregular `4`-uniform odd-colorable hypergraph on `Fin 5` with hyperedges
`{0, 1, 2, 3}` and `{0, 1, 2, 4}`: vertices `0, 1, 2` have degree `2`, vertices `3, 4` have degree
`1`, and `φ = ![2, 0, 0, 0, 0] : Fin 5 → ZMod 4` sums to `2 ≡ 4 / 2 (mod 4)` on each hyperedge. -/
def oddColorableFourWitness : TauCeti.UniformHypergraph 4 (Fin 5) where
  edges := {{0, 1, 2, 3}, {0, 1, 2, 4}}
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide

/-- Definitional unfolding of `oddColorableFourWitness`. -/
lemma oddColorableFourWitness_def :
    oddColorableFourWitness =
      ⟨{{0, 1, 2, 3}, {0, 1, 2, 4}}, fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> decide⟩ := by
  rfl

/-- Hyperedge finset of `oddColorableFourWitness`. -/
@[simp, grind =]
theorem oddColorableFourWitness_edges :
    oddColorableFourWitness.edges = {{0, 1, 2, 3}, {0, 1, 2, 4}} := by
  rfl

/-- Joint intended-domain non-vacuity check: `oddColorableFourWitness` is connected, odd-colorable
of uniformity `4`, and irregular. -/
theorem oddColorableFourWitness_properties :
    oddColorableFourWitness.toHypergraph.IsConnected ∧
      oddColorableFourWitness.toHypergraph.IsOddColorable 4 ∧
      ¬ oddColorableFourWitness.toHypergraph.IsRegular := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Hypergraph.isConnected_def]
    have he₁ : (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) ∈
        E(oddColorableFourWitness.toHypergraph) :=
      oddColorableFourWitness.coe_mem_toHypergraph_edgeSet.mpr (by simp)
    have he₂ : (({0, 1, 2, 4} : Finset (Fin 5)) : Set (Fin 5)) ∈
        E(oddColorableFourWitness.toHypergraph) :=
      oddColorableFourWitness.coe_mem_toHypergraph_edgeSet.mpr (by simp)
    have h0 : ∀ x : Fin 5, oddColorableFourWitness.toHypergraph.VertReachable 0 x := fun x ↦ by
      fin_cases x
      · exact .refl (by simp)
      · exact .of_mem_edgeSet he₁ (by simp) (by simp)
      · exact .of_mem_edgeSet he₁ (by simp) (by simp)
      · exact .of_mem_edgeSet he₁ (by simp) (by simp)
      · exact .of_mem_edgeSet he₂ (by simp) (by simp)
    exact ⟨⟨0, by simp⟩, fun u _ v _ ↦ (h0 u).symm.trans (h0 v)⟩
  · rw [Hypergraph.isOddColorable_iff]
    refine ⟨by decide, by decide, ![2, 0, 0, 0, 0], fun e he hfin ↦ ?_⟩
    rcases oddColorableFourWitness.toHypergraph_edgeSet ▸ he with ⟨f, hf, rfl⟩
    have hto : hfin.toFinset = f := Finset.coe_inj.mp hfin.coe_toFinset
    rw [hto]
    simp only [oddColorableFourWitness_edges, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl <;> decide
  · intro hReg
    have hall := (oddColorableFourWitness.toHypergraph.isRegular_iff_forall_degree_eq
      oddColorableFourWitness.toHypergraph_vertexSet).mp hReg 0 3
    have hd0 : oddColorableFourWitness.toHypergraph.degree 0 = 2 := by
      rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]; decide
    have hd3 : oddColorableFourWitness.toHypergraph.degree 3 = 1 := by
      rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]; decide
    omega

end NonVacuityWitnesses

end Papers.arxiv_2109_03507
