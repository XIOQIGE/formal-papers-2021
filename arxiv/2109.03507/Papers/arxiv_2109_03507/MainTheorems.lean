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
# Main Degree-Power Lower Bounds and Combinatorial Corollaries for $\rho_{\alpha}(G)$

Formalization under standard Lean axioms of the primary subset degree-power lower bound on the
$\mathcal{A}_{\alpha}$-spectral radius, its global and combinatorial specializations, the Kang–Liu–
Shan $\alpha = 0$ power-mean bound and regularity characterization, and the maximum/minimum degree
bounds in Section 4 of Peng-Li Zhang and Xiao-Dong Zhang, *Lower bounds for the
$\mathcal{A}_{\alpha}$-spectral radius of uniform hypergraphs* (`arXiv:2109.03507v1`).

## Main declarations

- **General subset degree-power bound and excess analysis**:
  `alphaSpectralRadius_sub_avg_ge_main1`, `alphaSpectralRadius_sub_avg_ge_main1_strongOrGeneral`,
  `main1_excess_nonneg`, `alphaSpectralRadius_ge_main1_ge_avg`,
  `main1_excess_eq_zero_iff_degree_const`.
- **Full-vertex-set specialization and $\alpha = 0$ power-mean characterization**:
  `alphaSpectralRadius_ge_degree_power_univ`, `alphaSpectralRadius_zero_ge_rpow_degree_mean`,
  `alphaSpectralRadius_zero_eq_rpow_degree_mean_iff_isRegular`.
- **Two-vertex, extremal-degree, and combinatorial-invariant corollaries**:
  `alphaSpectralRadius_sub_avg_ge_two_vertices`,
  `alphaSpectralRadius_sub_avg_gt_two_vertices_of_pos`,
  `two_distinct_vertices_strict_step_counterexample_alpha_zero`,
  `alphaSpectralRadius_sub_avg_ge_first_max_min_degree`,
  `alphaSpectralRadius_sub_avg_ge_of_isMaxWeakIndepSet`,
  `alphaSpectralRadius_sub_avg_ge_chromaticNum`,
  `alphaSpectralRadius_sub_avg_ge_cliqueNum_complement`,
  `alphaSpectralRadius_sub_avg_ge_of_isMinVertexCut`,
  `alphaSpectralRadius_sub_avg_ge_main1_of_isVertexCover`,
  `alphaSpectralRadius_sub_avg_ge_main1_of_isDominatingSet`.
- **Unconditional maximum/minimum degree bound via double copy and comparisons**:
  `alphaSpectralRadius_sub_avg_ge_max_min_of_not_adj`,
  `alphaSpectralRadius_sub_avg_ge_second_max_min_degree`,
  `second_max_min_degree_bound_nonneg`, `alphaSpectralRadius_zero_sub_avg_ge_si_yuan`,
  `first_vs_second_max_min_degree_comparison`, `mainTheorems_tightTwoEdgeWitness_nonvacuity`.

## Source correspondence

- `main.tex` (`arXiv:2109.03507v1`), Section 4:
  - Theorem 4.4 (`\label{main theorem1}`, lines 758–790): `alphaSpectralRadius_sub_avg_ge_main1`,
    `alphaSpectralRadius_sub_avg_ge_main1_strongOrGeneral`.
  - Remark 4.5 (`\label{inequality}`, lines 792–808): `main1_excess_nonneg`,
    `alphaSpectralRadius_ge_main1_ge_avg`, `main1_excess_eq_zero_iff_degree_const`.
  - Corollary 4.6 (lines 823–830): `alphaSpectralRadius_ge_degree_power_univ`.
  - Remark 4.7 (`\label{Liu's result}`, lines 832–839):
    `alphaSpectralRadius_zero_ge_rpow_degree_mean`,
    `alphaSpectralRadius_zero_eq_rpow_degree_mean_iff_isRegular`.
  - Corollary 4.8 (`\label{two distinct vertices}`, lines 842–852):
    `alphaSpectralRadius_sub_avg_ge_two_vertices`,
    `alphaSpectralRadius_sub_avg_gt_two_vertices_of_pos`,
    `two_distinct_vertices_strict_step_counterexample_alpha_zero`.
  - Corollary 4.9 (`\label{first maximum and minimum degree}`, lines 855–866):
    `alphaSpectralRadius_sub_avg_ge_first_max_min_degree`.
  - Corollaries 4.10–4.13 (lines 870–944) and Remark 4.23 (lines 1158–1161):
    `alphaSpectralRadius_sub_avg_ge_of_isMaxWeakIndepSet`,
    `alphaSpectralRadius_sub_avg_ge_chromaticNum`,
    `alphaSpectralRadius_sub_avg_ge_cliqueNum_complement`,
    `alphaSpectralRadius_sub_avg_ge_of_isMinVertexCut`,
    `alphaSpectralRadius_sub_avg_ge_main1_of_isVertexCover`,
    `alphaSpectralRadius_sub_avg_ge_main1_of_isDominatingSet`.
  - Theorem 4.25 (`\label{second maximum minimum theorem}`, lines 1167–1232) and Remark 4.26
    (lines 1235–1255): `alphaSpectralRadius_sub_avg_ge_max_min_of_not_adj`,
    `alphaSpectralRadius_sub_avg_ge_second_max_min_degree`, `second_max_min_degree_bound_nonneg`,
    `alphaSpectralRadius_zero_sub_avg_ge_si_yuan`, `first_vs_second_max_min_degree_comparison`.

## Formalization Notes

- Corollary 4.8 (`\label{two distinct vertices}`, lines 842–852 of `arXiv:2109.03507v1`): the
  second displayed inequality is written with strict `>` under the standing range `0 ≤ α < 1`.
  For `0 < α < 1`, strict `>` holds (`alphaSpectralRadius_sub_avg_gt_two_vertices_of_pos`),
  whereas at `α = 0` the factor `α / (c n)` vanishes and the two right-hand expressions coincide
  (`two_distinct_vertices_strict_step_counterexample_alpha_zero`); the weak inequality `≤` holds
  across the entire range `0 ≤ α < 1` (`alphaSpectralRadius_sub_avg_ge_two_vertices`).
-/

public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2109_03507

/-! ### 1. General Subset Degree-Power Bound and Excess Analysis -/

section MainTheorem1

variable {k : ℕ} {V : Type*}

private lemma one_div_mul_linear_add (X a A b B : ℝ) :
    (a / X) * A + (b / X) * B = (1 / X) * (a * A + b * B) := by ring

/-- Direct-product scaling core: any `k`-uniform hypergraph `G` (`2 ≤ k`, `0 ≤ α ≤ 1`) satisfying
`ρ_α(G × K_k^k) = (k - 1)! * ρ_α(G)` satisfies the subset degree-power lower bound for every
`S : Finset V`. -/
private lemma alphaSpectralRadius_sub_avg_ge_main1_of_directProd_rad [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {G : TauCeti.UniformHypergraph k V}
    (hrad : alphaSpectralRadius α (directProd G (TauCeti.UniformHypergraph.complete k (Fin k))) =
      ((k - 1).factorial : ℝ) * alphaSpectralRadius α G)
    (S : Finset V) :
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
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let b : Fin k := ⟨0, by omega⟩
  let emb : V ↪ V × Fin k := ⟨fun i ↦ (i, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let Gp := directProd G (TauCeti.UniformHypergraph.complete k (Fin k))
  obtain ⟨hS_ind, hS_card, hS_deg⟩ := isStrongIndepSet_prod_singleton (by omega : 1 ≤ k) G S b
  have hbound := alphaSpectralRadius_sub_avg_ge_of_isStrongIndepSet hk hα₀ hα₁ hS_ind
  change (1 / (Fintype.card (V × Fin k) : ℝ)) *
      (α * (((S.map emb).card : ℝ) *
            (∑ p ∈ S.map emb,
              (Gp.toHypergraph.degree p : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ p ∈ S.map emb, (Gp.toHypergraph.degree p : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ p ∈ S.map emb, (Gp.toHypergraph.degree p : ℝ)) +
        (1 - α) * (k : ℝ) * (((S.map emb).card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ p ∈ S.map emb, (Gp.toHypergraph.degree p : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ p ∈ S.map emb, (Gp.toHypergraph.degree p : ℝ))) ≤
      alphaSpectralRadius α Gp -
        ((k : ℝ) * (Gp.edges.card : ℝ)) / (Fintype.card (V × Fin k) : ℝ) at hbound
  set F : ℝ := ((k - 1).factorial : ℝ)
  have hF_pos : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set p₁ : ℝ := ((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)
  set p₀ : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  have hp₁_sub_p₀ : p₁ - p₀ = 1 := by
    dsimp only [p₁, p₀]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
    field_simp; ring
  have hp₀_mul : p₀ * (((k : ℝ) - 1) / (k : ℝ)) = 1 := by dsimp only [p₀]; field_simp
  have hdeg_cast : ∀ i : V, (Gp.toHypergraph.degree (i, b) : ℝ) =
      F * (G.toHypergraph.degree i : ℝ) := fun i ↦ by
    dsimp only [Gp, F]; exact_mod_cast hS_deg i
  have hsum_d : (∑ p ∈ S.map emb, (Gp.toHypergraph.degree p : ℝ)) =
      F * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) := by
    rw [Finset.sum_map]
    change (∑ i ∈ S, (Gp.toHypergraph.degree (i, b) : ℝ)) = _
    simp_rw [hdeg_cast, ← Finset.mul_sum]
  have hsum_p₁ : (∑ p ∈ S.map emb, (Gp.toHypergraph.degree p : ℝ) ^ p₁) =
      F ^ p₁ * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₁ := by
    rw [Finset.sum_map]
    change (∑ i ∈ S, (Gp.toHypergraph.degree (i, b) : ℝ) ^ p₁) = _
    have ht : ∀ i ∈ S, (Gp.toHypergraph.degree (i, b) : ℝ) ^ p₁ =
        F ^ p₁ * (G.toHypergraph.degree i : ℝ) ^ p₁ := fun i _ ↦ by
      rw [hdeg_cast i, Real.mul_rpow hF_pos.le (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
  have hsum_p₀ : (∑ p ∈ S.map emb, (Gp.toHypergraph.degree p : ℝ) ^ p₀) =
      F ^ p₀ * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₀ := by
    rw [Finset.sum_map]
    change (∑ i ∈ S, (Gp.toHypergraph.degree (i, b) : ℝ) ^ p₀) = _
    have ht : ∀ i ∈ S, (Gp.toHypergraph.degree (i, b) : ℝ) ^ p₀ =
        F ^ p₀ * (G.toHypergraph.degree i : ℝ) ^ p₀ := fun i _ ↦ by
      rw [hdeg_cast i, Real.mul_rpow hF_pos.le (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
  have hFp_div : F ^ p₁ / F ^ p₀ = F := by rw [← Real.rpow_sub hF_pos, hp₁_sub_p₀, Real.rpow_one]
  have hFp_rpow : (F ^ p₀) ^ (((k : ℝ) - 1) / (k : ℝ)) = F := by
    rw [← Real.rpow_mul hF_pos.le, hp₀_mul, Real.rpow_one]
  have hcard_prod : (Fintype.card (V × Fin k) : ℝ) = (k : ℝ) * (Fintype.card V : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_comm]
  have hedges_Gp : (Gp.edges.card : ℝ) = (k : ℝ) * F * (G.edges.card : ℝ) := by
    have hc := card_directProd_edges G (TauCeti.UniformHypergraph.complete k (Fin k))
    rw [card_edges_complete_fin, mul_one, ← Nat.mul_factorial_pred (by omega : k ≠ 0)] at hc
    change Gp.edges.card = (k * (k - 1).factorial) * G.edges.card at hc
    rw [hc, Nat.cast_mul, Nat.cast_mul]
  have hS_card' : (S.map emb).card = S.card := hS_card
  have hrad' : alphaSpectralRadius α Gp = F * alphaSpectralRadius α G := hrad
  rw [hcard_prod, hS_card', hsum_d, hsum_p₁, hsum_p₀, hrad', hedges_Gp] at hbound
  have hratio : (S.card : ℝ) * (F ^ p₁ * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₁) /
      (F ^ p₀ * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₀) =
      F * ((S.card : ℝ) * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₁) /
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₀)) := by
    calc (S.card : ℝ) * (F ^ p₁ * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₁) /
            (F ^ p₀ * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₀)
        = (F ^ p₁ * ((S.card : ℝ) * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₁)) /
            (F ^ p₀ * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₀) := by ring
      _ = (F ^ p₁ / F ^ p₀) * ((S.card : ℝ) * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₁) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₀)) := mul_div_mul_comm _ _ _ _
      _ = F * ((S.card : ℝ) * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₁) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₀)) := by rw [hFp_div]
  have hholder_scale :
      (F ^ p₀ * ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₀) ^ (((k : ℝ) - 1) / (k : ℝ)) =
        F * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p₀) ^ (((k : ℝ) - 1) / (k : ℝ)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hF_pos.le _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _), hFp_rpow]
  have havg_scale :
      ((k : ℝ) * ((k : ℝ) * F * (G.edges.card : ℝ))) / ((k : ℝ) * (Fintype.card V : ℝ)) =
        F * (((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ)) := by field_simp [hk_pos.ne']
  rw [hratio, hholder_scale, havg_scale] at hbound
  exact le_of_mul_le_mul_left (by linarith) hF_pos

/-- **General subset degree-power lower bound on $\rho_{\alpha}(G) - km / n$**: for any connected
`k`-uniform hypergraph `G` (`2 ≤ k`) on a nonempty finite vertex type `V`, any `0 ≤ α < 1`, and
any vertex subset `S : Finset V`,
`ρ_α(G) - km / n ≥ (1 / (k * |V|)) * (α * (|S| * (∑_{i ∈ S} d_i^{(2k - 1)/(k - 1)}) /
(∑_{i ∈ S} d_i^{k/(k - 1)}) - ∑_{i ∈ S} d_i) + (1 - α) * k *
(|S|^{1/k} * (∑_{i ∈ S} d_i^{k/(k - 1)})^{(k - 1)/k} - ∑_{i ∈ S} d_i))`. -/
theorem alphaSpectralRadius_sub_avg_ge_main1 [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) (S : Finset V) :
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
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) :=
  alphaSpectralRadius_sub_avg_ge_main1_of_directProd_rad hk hα₀ hα₁.le
    (alphaSpectralRadius_directProd_complete_fin hk hα₀ hα₁ hGC) S

/-- **Unified strong-independent / general subset bound**: with `c = 1` when `IsStrongIndepSet G S`
and `c = k` otherwise, `ρ_α(G) - km / n` is bounded below with prefactor `1 / (c * |V|)`. -/
theorem alphaSpectralRadius_sub_avg_ge_main1_strongOrGeneral [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) (S : Finset V) :
    let c : ℝ := by classical exact if IsStrongIndepSet G S then 1 else (k : ℝ)
    (1 / (c * (Fintype.card V : ℝ))) *
        (α * ((S.card : ℝ) *
              (∑ i ∈ S,
                (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
            ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
          (1 - α) * (k : ℝ) *
            ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                  (((k : ℝ) - 1) / (k : ℝ)) -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  classical
  dsimp only
  split_ifs with hS
  · rw [one_mul]; exact alphaSpectralRadius_sub_avg_ge_of_isStrongIndepSet hk hα₀ hα₁.le hS
  · exact alphaSpectralRadius_sub_avg_ge_main1 hk hα₀ hα₁ hGC S

/-- For `2 ≤ k`, `0 ≤ α ≤ 1`, and any `G : TauCeti.UniformHypergraph k V` and `S : Finset V`, the
numerator excess in the subset degree-power bound is nonnegative. -/
theorem main1_excess_nonneg (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    0 ≤ α * ((S.card : ℝ) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
        (1 - α) * (k : ℝ) * ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) := by
  have hcheb := chebyshev_rpow_degree_div_le (S := S) hk
    (d := fun i ↦ (G.toHypergraph.degree i : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
  have hhold := holder_rpow_degree_le (S := S) hk
    (d := fun i ↦ (G.toHypergraph.degree i : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
  exact add_nonneg (mul_nonneg hα₀ (sub_nonneg.mpr hcheb))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα₁) (Nat.cast_nonneg k)) (sub_nonneg.mpr hhold))

/-- For a connected `k`-uniform hypergraph `G` (`2 ≤ k`) and `0 ≤ α < 1`, adding `km / n` to the
subset degree-power excess refines the average-degree lower bound `km / n ≤ ρ_α(G)`. -/
theorem alphaSpectralRadius_ge_main1_ge_avg [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) (S : Finset V) :
    let bound : ℝ := (1 / ((k : ℝ) * (Fintype.card V : ℝ))) *
      (α * ((S.card : ℝ) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
        (1 - α) * (k : ℝ) * ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) +
      ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ)
    ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) ≤ bound ∧
      bound ≤ alphaSpectralRadius α G := by
  intro bound
  have hex := main1_excess_nonneg hk hα₀ hα₁.le G S
  have hcoef : (0 : ℝ) ≤ 1 / ((k : ℝ) * (Fintype.card V : ℝ)) := by positivity
  exact ⟨le_add_of_nonneg_left (mul_nonneg hcoef hex),
    by dsimp only [bound]; linarith [alphaSpectralRadius_sub_avg_ge_main1 hk hα₀ hα₁ hGC S]⟩

/-- For `2 ≤ k` and `0 ≤ α < 1`, the subset degree-power excess vanishes if and only if all
vertices in `S` have equal degree in `G.toHypergraph`. -/
theorem main1_excess_eq_zero_iff_degree_const (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    α * ((S.card : ℝ) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
        (1 - α) * (k : ℝ) * ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) = 0 ↔
      ∀ i ∈ S, ∀ j ∈ S, G.toHypergraph.degree i = G.toHypergraph.degree j := by
  let d : V → ℝ := fun i ↦ (G.toHypergraph.degree i : ℝ)
  have hd : ∀ i ∈ S, 0 ≤ d i := fun _ _ ↦ Nat.cast_nonneg _
  have hcheb := chebyshev_rpow_degree_div_le hk hd
  have hhold := holder_rpow_degree_le hk hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoef_pos : 0 < (1 - α) * (k : ℝ) := mul_pos (sub_pos.mpr hα₁) hk_pos
  constructor
  · intro h0
    have hA : 0 ≤ α * ((S.card : ℝ) *
        (∑ i ∈ S, d i ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
        (∑ i ∈ S, d i ^ ((k : ℝ) / ((k : ℝ) - 1))) - ∑ i ∈ S, d i) :=
      mul_nonneg hα₀ (sub_nonneg.mpr hcheb)
    have hB_nonneg : 0 ≤ (S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (∑ i ∈ S, d i ^ ((k : ℝ) / ((k : ℝ) - 1))) ^ (((k : ℝ) - 1) / (k : ℝ)) -
        ∑ i ∈ S, d i := sub_nonneg.mpr hhold
    have hB_mul0 : (1 - α) * (k : ℝ) * ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (∑ i ∈ S, d i ^ ((k : ℝ) / ((k : ℝ) - 1))) ^ (((k : ℝ) - 1) / (k : ℝ)) -
        ∑ i ∈ S, d i) = 0 := by
      have := mul_nonneg hcoef_pos.le hB_nonneg
      linarith
    have hB0 := (mul_eq_zero.mp hB_mul0).resolve_left hcoef_pos.ne'
    have hconstR := (holder_rpow_degree_eq_iff hk hd).mp (sub_eq_zero.mp hB0).symm
    exact fun i hi j hj ↦ Nat.cast_injective (R := ℝ) (hconstR i hi j hj)
  · intro hconst
    have hconstR : ∀ i ∈ S, ∀ j ∈ S, d i = d j := fun i hi j hj ↦ by
      dsimp only [d]; exact_mod_cast hconst i hi j hj
    have hhold_eq := (holder_rpow_degree_eq_iff hk hd).mpr hconstR
    set p₀ : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hp₀_pos : 0 < p₀ := div_pos hk_pos (by linarith)
    set D : ℝ := ∑ i ∈ S, d i ^ p₀
    have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hd i hi) p₀
    have hcheb_sub : (S.card : ℝ) *
        (∑ i ∈ S, d i ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) / D - ∑ i ∈ S, d i = 0 := by
      rcases hD_nonneg.eq_or_lt with hD0 | hD_pos
      · have hd0 : ∀ i ∈ S, d i = 0 := fun i hi ↦
          (Real.rpow_eq_zero (hd i hi) hp₀_pos.ne').mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ Real.rpow_nonneg (hd j hj) p₀).mp
              hD0.symm i hi)
        rw [← hD0, div_zero, Finset.sum_eq_zero hd0, sub_self]
      · have hcheb_eq := (chebyshev_rpow_degree_eq_iff hk hd).mpr hconstR
        exact sub_eq_zero.mpr ((div_eq_iff hD_pos.ne').mpr (hcheb_eq.symm.trans (mul_comm _ _)))
    change α * ((S.card : ℝ) *
        (∑ i ∈ S, d i ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) / D - ∑ i ∈ S, d i) +
      (1 - α) * (k : ℝ) * ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) -
        ∑ i ∈ S, d i) = 0
    rw [hcheb_sub, sub_eq_zero.mpr hhold_eq.symm, mul_zero, mul_zero, add_zero]

end MainTheorem1

/-! ### 2. Global Degree-Power Bound and Kang–Liu–Shan $\alpha = 0$ Characterization -/

section GlobalAndAlphaZero

variable {k : ℕ} {V : Type*}

private lemma card_rpow_div_card_mul_rpow (hk : 2 ≤ k) {n D : ℝ} (hn : 0 < n) (hD : 0 ≤ D) :
    (n ^ ((1 : ℝ) / (k : ℝ)) / n) * D ^ (((k : ℝ) - 1) / (k : ℝ)) =
      ((1 / n) * D) ^ (((k : ℝ) - 1) / (k : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_split : n ^ ((1 : ℝ) / (k : ℝ)) * n ^ (((k : ℝ) - 1) / (k : ℝ)) = n := by
    rw [← Real.rpow_add hn]
    have hexp : (1 : ℝ) / (k : ℝ) + ((k : ℝ) - 1) / (k : ℝ) = 1 := by field_simp; ring
    rw [hexp, Real.rpow_one]
  have hn_rpow_ne : n ^ (((k : ℝ) - 1) / (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
  have hquot : n ^ ((1 : ℝ) / (k : ℝ)) / n = (1 / n) ^ (((k : ℝ) - 1) / (k : ℝ)) := by
    rw [Real.div_rpow zero_le_one hn.le, Real.one_rpow]
    exact (div_eq_div_iff hn.ne' hn_rpow_ne).mpr (by linarith [hn_split])
  rw [hquot, ← Real.mul_rpow (div_nonneg zero_le_one hn.le) hD]

/-- **Global degree-power lower bound on $\rho_{\alpha}(G)$**: taking `S = Finset.univ` on a
connected `k`-uniform hypergraph `G` (`2 ≤ k`) with `0 ≤ α < 1` yields
`ρ_α(G) ≥ (α / k) * (∑_i d_i^{(2k - 1)/(k - 1)}) / (∑_i d_i^{k/(k - 1)}) +
(1 - α) * ((1 / |V|) * ∑_i d_i^{k/(k - 1)})^{(k - 1)/k} + α * (k - 1) * #G.edges / |V|`. -/
theorem alphaSpectralRadius_ge_degree_power_univ [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) :
    (α / (k : ℝ)) *
        ((∑ i : V, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
          (∑ i : V, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) +
      (1 - α) * ((1 / (Fintype.card V : ℝ)) *
          ∑ i : V, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
        (((k : ℝ) - 1) / (k : ℝ)) +
      (α * ((k : ℝ) - 1) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) ≤
      alphaSpectralRadius α G := by
  have hmain := alphaSpectralRadius_sub_avg_ge_main1 hk hα₀ hα₁ hGC Finset.univ
  set n : ℝ := (Fintype.card V : ℝ)
  set D : ℝ := ∑ i : V, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))
  set N₁ : ℝ := ∑ i : V, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum_deg : (∑ i : V, (G.toHypergraph.degree i : ℝ)) = (k : ℝ) * (G.edges.card : ℝ) := by
    exact_mod_cast sum_degree_toHypergraph G
  rw [Finset.card_univ, hsum_deg] at hmain
  have hmean := card_rpow_div_card_mul_rpow hk hn_pos hD_nonneg
  have hid : (α / (k : ℝ)) * (N₁ / D) + (1 - α) * ((1 / n) * D) ^ (((k : ℝ) - 1) / (k : ℝ)) +
        (α * ((k : ℝ) - 1) * (G.edges.card : ℝ)) / n =
      (1 / ((k : ℝ) * n)) * (α * (n * N₁ / D - (k : ℝ) * (G.edges.card : ℝ)) +
        (1 - α) * (k : ℝ) * (n ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) -
          (k : ℝ) * (G.edges.card : ℝ))) + ((k : ℝ) * (G.edges.card : ℝ)) / n := by
    rw [← hmean, mul_div_assoc n N₁ D]; field_simp [hk_pos.ne', hn_pos.ne']; ring
  linarith

/-- **Kang–Liu–Shan adjacency spectral radius lower bound** (without connectivity): for any
`k`-uniform hypergraph `G` (`2 ≤ k`) on a nonempty finite vertex type `V`,
`((1 / |V|) * ∑_{i : V} d_i^{k/(k - 1)})^{(k - 1)/k} ≤ ρ_0(G)`. -/
theorem alphaSpectralRadius_zero_ge_rpow_degree_mean [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) :
    ((1 / (Fintype.card V : ℝ)) *
        ∑ i : V, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
      (((k : ℝ) - 1) / (k : ℝ)) ≤ alphaSpectralRadius 0 G := by
  have hmain := alphaSpectralRadius_sub_avg_ge_main1_of_directProd_rad hk le_rfl zero_le_one
    (alphaSpectralRadius_zero_directProd_complete_fin hk G) Finset.univ
  set n : ℝ := (Fintype.card V : ℝ)
  set D : ℝ := ∑ i : V, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum_deg : (∑ i : V, (G.toHypergraph.degree i : ℝ)) = (k : ℝ) * (G.edges.card : ℝ) := by
    exact_mod_cast sum_degree_toHypergraph G
  rw [Finset.card_univ, hsum_deg] at hmain
  have hmean := card_rpow_div_card_mul_rpow hk hn_pos hD_nonneg
  have hid : ((1 / n) * D) ^ (((k : ℝ) - 1) / (k : ℝ)) =
      (1 / ((k : ℝ) * n)) * ((0 : ℝ) * (n *
          (∑ i : V, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) / D -
          (k : ℝ) * (G.edges.card : ℝ)) +
        (1 - (0 : ℝ)) * (k : ℝ) * (n ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) -
          (k : ℝ) * (G.edges.card : ℝ))) + ((k : ℝ) * (G.edges.card : ℝ)) / n := by
    rw [← hmean]; field_simp [hk_pos.ne', hn_pos.ne']; ring
  linarith

/-- **Kang–Liu–Shan equality characterization**: for a connected `k`-uniform hypergraph `G` with
`3 ≤ k` on a nonempty finite vertex type `V`,
`ρ_0(G) = ((1 / |V|) * ∑_{i : V} d_i^{k/(k - 1)})^{(k - 1)/k}` holds if and only if
`G.toHypergraph` is regular. -/
theorem alphaSpectralRadius_zero_eq_rpow_degree_mean_iff_isRegular [Fintype V] [Nonempty V]
    (hk : 3 ≤ k) {G : TauCeti.UniformHypergraph k V} (hGC : G.toHypergraph.IsConnected) :
    alphaSpectralRadius 0 G =
        ((1 / (Fintype.card V : ℝ)) *
            ∑ i : V, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
          (((k : ℝ) - 1) / (k : ℝ)) ↔
      G.toHypergraph.IsRegular := by
  have hk2 : 2 ≤ k := by omega
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  constructor
  · intro hEq
    rcases G.edges.eq_empty_or_nonempty with hemp | hGe
    · refine ⟨0, fun v _ ↦ ?_⟩
      classical
      rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter, hemp]; simp
    · have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      let H := TauCeti.UniformHypergraph.complete k (Fin k)
      let Gp := directProd G H
      have hHe : H.edges.Nonempty := Finset.card_pos.mp (by simp [H])
      have hHC : H.toHypergraph.IsConnected := isConnected_complete_fin (by omega)
      have hGpC : Gp.toHypergraph.IsConnected := isConnected_directProd hk hGe hHe hGC hHC
      let b₀ : Fin k := ⟨0, by omega⟩
      let b₁ : Fin k := ⟨1, by omega⟩
      have hb₁₀ : b₁ ≠ b₀ := fun h ↦ by have := congrArg Fin.val h; simp [b₀, b₁] at this
      let emb : V ↪ V × Fin k := ⟨fun i ↦ (i, b₀), fun _ _ h ↦ (Prod.mk.inj h).1⟩
      let S₀ : Finset (V × Fin k) := Finset.univ.map emb
      obtain ⟨hS₀_ind, hS₀_card, hS₀_deg⟩ :=
        isStrongIndepSet_prod_singleton (by omega : 1 ≤ k) G Finset.univ b₀
      change IsStrongIndepSet Gp S₀ at hS₀_ind
      have hS₀_card' : S₀.card = Fintype.card V := hS₀_card.trans Finset.card_univ
      have hS₀_ne : S₀.Nonempty := by
        obtain ⟨v₀⟩ := ‹Nonempty V›
        exact ⟨emb v₀, Finset.mem_map_of_mem emb (Finset.mem_univ v₀)⟩
      have hDp_pos : 0 < ∑ p ∈ S₀, (Gp.toHypergraph.degree p : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) :=
        sum_rpow_degree_pos_of_isConnected hk2 hGpC (directProd_edges_nonempty hGe hHe) hS₀_ne
      have hdeg_sum : ∑ p ∈ S₀, Gp.toHypergraph.degree p = Gp.edges.card := by
        rw [Finset.sum_map]
        change (∑ i : V, Gp.toHypergraph.degree (i, b₀)) = Gp.edges.card
        dsimp only [Gp, H]
        simp_rw [hS₀_deg, ← Finset.mul_sum, sum_degree_toHypergraph G]
        have hc := card_directProd_edges G H
        rw [card_edges_complete_fin, mul_one, ← Nat.mul_factorial_pred (by omega : k ≠ 0)] at hc
        change Gp.edges.card = (k * (k - 1).factorial) * G.edges.card at hc
        rw [hc]; ring
      have hx_sph := holderTestVec_mem_unitSphereNonneg hk2 hDp_pos
      have heval_x :=
        eval_alphaTensor_zero_holderTestVec_of_sum_degree_eq hk2 hS₀_ind hDp_pos hdeg_sum
      set F : ℝ := ((k - 1).factorial : ℝ)
      have hF_pos : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
      set p₀ : ℝ := (k : ℝ) / ((k : ℝ) - 1)
      have hsum_p₀ : (∑ p ∈ S₀, (Gp.toHypergraph.degree p : ℝ) ^ p₀) =
          F ^ p₀ * ∑ i : V, (G.toHypergraph.degree i : ℝ) ^ p₀ := by
        rw [Finset.sum_map]
        change (∑ i : V, (Gp.toHypergraph.degree (i, b₀) : ℝ) ^ p₀) = _
        have ht : ∀ i ∈ (Finset.univ : Finset V), (Gp.toHypergraph.degree (i, b₀) : ℝ) ^ p₀ =
            F ^ p₀ * (G.toHypergraph.degree i : ℝ) ^ p₀ := fun i _ ↦ by
          have hd : (Gp.toHypergraph.degree (i, b₀) : ℝ) = F * (G.toHypergraph.degree i : ℝ) := by
            dsimp only [Gp, H, F]; exact_mod_cast hS₀_deg i
          rw [hd, Real.mul_rpow hF_pos.le (Nat.cast_nonneg _)]
        rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
      have hFp_rpow : (F ^ p₀) ^ (((k : ℝ) - 1) / (k : ℝ)) = F := by
        rw [← Real.rpow_mul hF_pos.le, show p₀ * (((k : ℝ) - 1) / (k : ℝ)) = 1 by
          dsimp only [p₀]; field_simp, Real.rpow_one]
      have hcard_prod : (Fintype.card (V × Fin k) : ℝ) = (k : ℝ) * (Fintype.card V : ℝ) := by
        rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_comm]
      have heval_rad : Hypermatrix.eval (alphaTensor 0 Gp) (holderTestVec Gp S₀) =
          alphaSpectralRadius 0 Gp := by
        rw [heval_x, hcard_prod, hS₀_card', hsum_p₀,
          Real.mul_rpow (Real.rpow_nonneg hF_pos.le _)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _), hFp_rpow]
        have hmean := card_rpow_div_card_mul_rpow hk2 hn_pos
          (Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset V)) ↦
            Real.rpow_nonneg (Nat.cast_nonneg (G.toHypergraph.degree i)) p₀)
        have hcalc : ((k : ℝ) / ((k : ℝ) * (Fintype.card V : ℝ))) *
            (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (F * (∑ i : V, (G.toHypergraph.degree i : ℝ) ^ p₀) ^ (((k : ℝ) - 1) / (k : ℝ))) =
            F * (((Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / (Fintype.card V : ℝ)) *
              (∑ i : V, (G.toHypergraph.degree i : ℝ) ^ p₀) ^ (((k : ℝ) - 1) / (k : ℝ))) := by
          field_simp [hk_pos.ne', hn_pos.ne']
        rw [hcalc, hmean, ← hEq, ← alphaSpectralRadius_zero_directProd_complete_fin hk2 G]
      have hx_eq_pe := (eval_eq_alphaSpectralRadius_iff_eq_principalEigenvector hk2 le_rfl
        zero_lt_one hGpC hx_sph).mp heval_rad
      let u := Hypermatrix.principalEigenvector hk2 (alphaTensor 0 G)
      have hu_sph := Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk2 (alphaTensor 0 G)
      have hu_eig : (alphaTensor 0 G).IsEigenvector (alphaSpectralRadius 0 G) u := by
        rw [alphaSpectralRadius_def]
        exact Hypermatrix.isEigenvector_principalEigenvector hk2 (isSymmetric_alphaTensor 0 G)
          (isNonneg_alphaTensor le_rfl zero_le_one G)
      set s : ℝ := (k : ℝ) ^ (-(1 : ℝ) / (k : ℝ))
      have hs_pos : 0 < s := Real.rpow_pos_of_pos hk_pos _
      let w : V × Fin k → ℝ := s • Hypermatrix.kroneckerVec u (1 : Fin k → ℝ)
      have hw_sph : w ∈ Hypermatrix.unitSphereNonneg k (V × Fin k) := by
        refine ⟨fun p ↦ mul_nonneg hs_pos.le (mul_nonneg (hu_sph.1 p.1) zero_le_one), ?_⟩
        rw [Fintype.sum_prod_type]
        simp only [w, Pi.smul_apply, smul_eq_mul, Hypermatrix.kroneckerVec_apply, Pi.one_apply,
          mul_one, mul_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        have hsk : s ^ k = (k : ℝ)⁻¹ := by
          dsimp only [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le,
            div_mul_cancel₀ (-1) hk_pos.ne', Real.rpow_neg_one]
        rw [hu_sph.2, mul_one, hsk, mul_inv_cancel₀ hk_pos.ne']
      have hw_eig_raw := isEigenvector_alphaTensor_directProd_of_isEigenvector (by omega : 1 ≤ k)
        hu_eig (isRegularOfDegree_complete_fin (by omega : 1 ≤ k))
      have hw_eig : (alphaTensor 0 Gp).IsEigenvector (alphaTensor 0 Gp).spectralRadius w := by
        rw [← alphaSpectralRadius_def, alphaSpectralRadius_zero_directProd_complete_fin hk2 G,
          ← show (((k - 1).factorial : ℝ) * ((1 : ℕ) : ℝ) * alphaSpectralRadius 0 G) =
            ((k - 1).factorial : ℝ) * alphaSpectralRadius 0 G by simp]
        exact hw_eig_raw.smul (by omega : 1 ≤ k) hs_pos.ne'
      have hw_eq_pe := Hypermatrix.eq_principalEigenvector_of_isEigenvector_of_mem_unitSphereNonneg
        hk2 (isSymmetric_alphaTensor 0 Gp) (isNonneg_alphaTensor le_rfl zero_le_one Gp)
        (isWeaklyIrreducible_alphaTensor hk2 le_rfl zero_lt_one hGpC) hw_sph hw_eig
      have hxw : holderTestVec Gp S₀ = w := hx_eq_pe.trans hw_eq_pe.symm
      set c₀ : ℝ := s⁻¹ * (1 / (Fintype.card (V × Fin k) : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      have hc₀_pos : 0 < c₀ := mul_pos (inv_pos.mpr hs_pos) (div_pos one_pos
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _))
      have hu_const : u = fun _ : V ↦ c₀ := funext fun i ↦ by
        have hnotMem : (i, b₁) ∉ S₀ := fun hmem ↦ by
          rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩; exact hb₁₀ (Prod.mk.inj hj).2.symm
        have hcoord := congrFun hxw (i, b₁)
        rw [holderTestVec_apply_of_notMem hnotMem] at hcoord
        simp only [w, Pi.smul_apply, smul_eq_mul, Hypermatrix.kroneckerVec_apply, Pi.one_apply,
          mul_one] at hcoord
        calc u i = s⁻¹ * (s * u i) := by rw [inv_mul_cancel_left₀ hs_pos.ne']
          _ = c₀ := by rw [← hcoord]
      rw [hu_const] at hu_eig
      exact isRegular_of_isEigenvector_alphaTensor_const (by omega : 1 ≤ k) hc₀_pos.ne' hu_eig
  · intro hReg
    rcases (Hypergraph.isRegular_iff _).mp hReg with ⟨d, hd⟩
    rw [alphaSpectralRadius_eq_of_isRegularOfDegree hk2 le_rfl zero_le_one hd]
    have hdeg :=
      (G.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ G.toHypergraph_vertexSet d).mp hd
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (1 / (Fintype.card V : ℝ)) *
        ((Fintype.card V : ℝ) * (d : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) =
        (d : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) by field_simp [hn_pos.ne'],
      ← Real.rpow_mul (Nat.cast_nonneg d),
      show ((k : ℝ) / ((k : ℝ) - 1)) * (((k : ℝ) - 1) / (k : ℝ)) = 1 by
        field_simp [hk_pos.ne', hkm1_pos.ne'], Real.rpow_one]

end GlobalAndAlphaZero

/-! ### 3. Two-Vertex, Extremal-Degree, and Combinatorial-Invariant Corollaries -/

section CombinatorialCorollaries

variable {k : ℕ} {V : Type*}

private lemma two_vertex_unified_bound [Fintype V] (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {G : TauCeti.UniformHypergraph k V} (hGC : G.toHypergraph.IsConnected) {i j : V} (hij : i ≠ j)
    {c : ℝ} (hc : c = by classical exact if G.toHypergraph.Adj i j then (k : ℝ) else 1) :
    (α / (c * (Fintype.card V : ℝ))) *
        (2 * ((G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            ((G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ))) +
      ((1 - α) * (k : ℝ) / (c * (Fintype.card V : ℝ))) *
        ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            ((G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  classical
  subst hc
  have : Nonempty V := ⟨i⟩
  have hmain := alphaSpectralRadius_sub_avg_ge_main1_strongOrGeneral hk hα₀ hα₁ hGC {i, j}
  dsimp only at hmain
  have hc_eq : (if IsStrongIndepSet G {i, j} then (1 : ℝ) else (k : ℝ)) =
      if G.toHypergraph.Adj i j then (k : ℝ) else 1 := by
    rw [isStrongIndepSet_pair_iff_not_adj hij]
    by_cases hadj : G.toHypergraph.Adj i j <;> simp [hadj]
  rw [hc_eq, Finset.card_pair hij, Nat.cast_two, Finset.sum_pair hij, Finset.sum_pair hij,
    Finset.sum_pair hij] at hmain
  exact (one_div_mul_linear_add _ _ _ _ _).trans_le hmain

private lemma pair_ratio_le_of_le (hk : 2 ≤ k) {x y : ℝ} (hy₀ : 0 ≤ y) (hyx : y ≤ x) :
    (x ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
        y ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
      (x ^ ((k : ℝ) / ((k : ℝ) - 1))) ≤
    2 * (x ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
          y ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
      (x ^ ((k : ℝ) / ((k : ℝ) - 1)) + y ^ ((k : ℝ) / ((k : ℝ) - 1))) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp₀_pos : 0 < (k : ℝ) / ((k : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hx₀ : 0 ≤ x := hy₀.trans hyx
  rcases hx₀.eq_or_lt with hx0 | hx_pos
  · have hy0 : y = 0 := le_antisymm (hyx.trans_eq hx0.symm) hy₀
    rw [← hx0, hy0, Real.zero_rpow hp₀_pos.ne', add_zero, div_zero, div_zero]
  · set N : ℝ := x ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
        y ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))
    set Dx : ℝ := x ^ ((k : ℝ) / ((k : ℝ) - 1))
    set Dy : ℝ := y ^ ((k : ℝ) / ((k : ℝ) - 1))
    have hN_nonneg : 0 ≤ N := add_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hy₀ _)
    have hDx_pos : 0 < Dx := Real.rpow_pos_of_pos hx_pos _
    have hDy_nonneg : 0 ≤ Dy := Real.rpow_nonneg hy₀ _
    have hDy_le_Dx : Dy ≤ Dx := Real.rpow_le_rpow hy₀ hyx hp₀_pos.le
    rw [div_le_div_iff₀ hDx_pos (by linarith)]; nlinarith

private lemma pair_ratio_lt_of_lt (hk : 2 ≤ k) {x y : ℝ} (hy₀ : 0 ≤ y) (hyx : y < x) :
    (x ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
        y ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
      (x ^ ((k : ℝ) / ((k : ℝ) - 1))) <
    2 * (x ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
          y ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
      (x ^ ((k : ℝ) / ((k : ℝ) - 1)) + y ^ ((k : ℝ) / ((k : ℝ) - 1))) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp₀_pos : 0 < (k : ℝ) / ((k : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hx_pos : 0 < x := lt_of_le_of_lt hy₀ hyx
  set N : ℝ := x ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
      y ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))
  set Dx : ℝ := x ^ ((k : ℝ) / ((k : ℝ) - 1))
  set Dy : ℝ := y ^ ((k : ℝ) / ((k : ℝ) - 1))
  have hN_pos : 0 < N :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_nonneg hy₀ _)
  have hDx_pos : 0 < Dx := Real.rpow_pos_of_pos hx_pos _
  have hDy_nonneg : 0 ≤ Dy := Real.rpow_nonneg hy₀ _
  have hDy_lt_Dx : Dy < Dx := Real.rpow_lt_rpow hy₀ hyx hp₀_pos
  rw [div_lt_div_iff₀ hDx_pos (by linarith)]; nlinarith

/-- **Two-vertex degree-gap lower bound** across `0 ≤ α < 1`: for a connected `k`-uniform
hypergraph `G` (`2 ≤ k`) and vertices `i, j` with `d_j < d_i`, setting `c = k` when `Adj i j` and
`c = 1` otherwise gives the repaired chain `C ≤ B ≤ ρ_α(G) - km / n`. -/
theorem alphaSpectralRadius_sub_avg_ge_two_vertices [Fintype V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {i j : V}
    (hd : G.toHypergraph.degree j < G.toHypergraph.degree i) :
    let c : ℝ := by classical exact if G.toHypergraph.Adj i j then (k : ℝ) else 1
    let B : ℝ := (α / (c * (Fintype.card V : ℝ))) *
        (2 * ((G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            ((G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ))) +
      ((1 - α) * (k : ℝ) / (c * (Fintype.card V : ℝ))) *
        ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            ((G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ)))
    let C : ℝ := (α / (c * (Fintype.card V : ℝ))) *
        (((G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
            (G.toHypergraph.degree j : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
          ((G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ))) +
      ((1 - α) * (k : ℝ) / (c * (Fintype.card V : ℝ))) *
        ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            ((G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ)))
    C ≤ B ∧
      B ≤ alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  classical
  have hij : i ≠ j := fun h ↦ (ne_of_gt hd) (congrArg _ h)
  intro c B C
  have hc_pos : 0 < c := by dsimp only [c]; split_ifs <;> positivity
  have hcoef_nonneg : 0 ≤ α / (c * (Fintype.card V : ℝ)) :=
    div_nonneg hα₀ (mul_nonneg hc_pos.le (Nat.cast_nonneg _))
  have hrat := pair_ratio_le_of_le hk (Nat.cast_nonneg _)
    (show (G.toHypergraph.degree j : ℝ) ≤ (G.toHypergraph.degree i : ℝ) by exact_mod_cast hd.le)
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hrat _) hcoef_nonneg) le_rfl,
    two_vertex_unified_bound hk hα₀ hα₁ hGC hij rfl⟩

/-- **Strict two-vertex lower bound for $0 < \alpha < 1$**: when `0 < α < 1` and `d_j < d_i` in a
connected `k`-uniform hypergraph `G` (`2 ≤ k`), the simplified lower bound `C` is strictly smaller
than `B` and hence strictly smaller than `ρ_α(G) - km / n`. -/
theorem alphaSpectralRadius_sub_avg_gt_two_vertices_of_pos [Fintype V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {i j : V}
    (hd : G.toHypergraph.degree j < G.toHypergraph.degree i) :
    let c : ℝ := by classical exact if G.toHypergraph.Adj i j then (k : ℝ) else 1
    let B : ℝ := (α / (c * (Fintype.card V : ℝ))) *
        (2 * ((G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            ((G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ))) +
      ((1 - α) * (k : ℝ) / (c * (Fintype.card V : ℝ))) *
        ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            ((G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ)))
    let C : ℝ := (α / (c * (Fintype.card V : ℝ))) *
        (((G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
            (G.toHypergraph.degree j : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
          ((G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ))) +
      ((1 - α) * (k : ℝ) / (c * (Fintype.card V : ℝ))) *
        ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            ((G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ)))
    C < B ∧
      C < alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  classical
  have : Nonempty V := ⟨i⟩
  have hij : i ≠ j := fun h ↦ (ne_of_gt hd) (congrArg _ h)
  intro c B C
  have hc_pos : 0 < c := by dsimp only [c]; split_ifs <;> positivity
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcoef_pos : 0 < α / (c * (Fintype.card V : ℝ)) := div_pos hα₀ (mul_pos hc_pos hn_pos)
  have hrat := pair_ratio_lt_of_lt hk (Nat.cast_nonneg _)
    (show (G.toHypergraph.degree j : ℝ) < (G.toHypergraph.degree i : ℝ) by exact_mod_cast hd)
  have hlt1 := mul_lt_mul_of_pos_left
    (sub_lt_sub_right hrat ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ)))
    hcoef_pos
  have hCB : C < B := add_lt_add_of_lt_of_le hlt1 le_rfl
  exact ⟨hCB, hCB.trans_le (two_vertex_unified_bound hk hα₀.le hα₁ hGC hij rfl)⟩

/-- **Boundary counterexample at $\alpha = 0$**: on the connected `3`-uniform hypergraph
`tightTwoEdgeWitness` (`i = 0`, `j = 2`, `d_2 = 1 < 2 = d_0`), all standing and local hypotheses
hold at `α = 0`, yet the two right-hand expressions `B` and `C` coincide (`¬ (C < B)`). -/
theorem two_distinct_vertices_strict_step_counterexample_alpha_zero :
    let G := tightTwoEdgeWitness
    let i : Fin 4 := 0
    let j : Fin 4 := 2
    let α : ℝ := 0
    let c : ℝ := by classical exact if G.toHypergraph.Adj i j then (3 : ℝ) else 1
    let B : ℝ := (α / (c * (Fintype.card (Fin 4) : ℝ))) *
        (2 * ((G.toHypergraph.degree i : ℝ) ^ (((2 * 3 - 1 : ℕ) : ℝ) / ((3 : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ (((2 * 3 - 1 : ℕ) : ℝ) / ((3 : ℝ) - 1))) /
            ((G.toHypergraph.degree i : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1))) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ))) +
      ((1 - α) * (3 : ℝ) / (c * (Fintype.card (Fin 4) : ℝ))) *
        ((2 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) *
            ((G.toHypergraph.degree i : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1))) ^
              (((3 : ℝ) - 1) / (3 : ℝ)) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ)))
    let C : ℝ := (α / (c * (Fintype.card (Fin 4) : ℝ))) *
        (((G.toHypergraph.degree i : ℝ) ^ (((2 * 3 - 1 : ℕ) : ℝ) / ((3 : ℝ) - 1)) +
            (G.toHypergraph.degree j : ℝ) ^ (((2 * 3 - 1 : ℕ) : ℝ) / ((3 : ℝ) - 1))) /
          ((G.toHypergraph.degree i : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1))) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ))) +
      ((1 - α) * (3 : ℝ) / (c * (Fintype.card (Fin 4) : ℝ))) *
        ((2 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) *
            ((G.toHypergraph.degree i : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1)) +
              (G.toHypergraph.degree j : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1))) ^
              (((3 : ℝ) - 1) / (3 : ℝ)) -
          ((G.toHypergraph.degree i : ℝ) + (G.toHypergraph.degree j : ℝ)))
    (3 ≤ (3 : ℕ)) ∧ (0 ≤ α ∧ α < 1) ∧ G.toHypergraph.IsConnected ∧
      G.toHypergraph.degree j < G.toHypergraph.degree i ∧ B = C ∧ ¬ (C < B) := by
  dsimp only
  have hd0 : tightTwoEdgeWitness.toHypergraph.degree 0 = 2 := by
    rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]; decide
  have hd2 : tightTwoEdgeWitness.toHypergraph.degree 2 = 1 := by
    rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]; decide
  exact ⟨le_rfl, ⟨le_rfl, zero_lt_one⟩, tightTwoEdgeWitness_properties.1, by omega,
    by simp, by simp⟩

/-- **First maximum/minimum degree lower bound**: for a connected `k`-uniform hypergraph `G`
(`2 ≤ k`), `0 ≤ α < 1`, and distinct vertices `i ≠ j` attaining `maxDegree` and `minDegree`,
setting `c = k` when `Adj i j` and `c = 1` otherwise gives `C' ≤ B' ≤ ρ_α(G) - km / n`. -/
theorem alphaSpectralRadius_sub_avg_ge_first_max_min_degree [Fintype V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {i j : V} (hij : i ≠ j)
    (hi : G.toHypergraph.degree i = G.toHypergraph.maxDegree)
    (hj : G.toHypergraph.degree j = G.toHypergraph.minDegree) :
    let c : ℝ := by classical exact if G.toHypergraph.Adj i j then (k : ℝ) else 1
    let B' : ℝ := (α / (c * (Fintype.card V : ℝ))) *
        (2 * ((G.toHypergraph.maxDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ))) +
      ((1 - α) * (k : ℝ) / (c * (Fintype.card V : ℝ))) *
        ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ)))
    let C' : ℝ := (α / (c * (Fintype.card V : ℝ))) *
        (((G.toHypergraph.maxDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
            (G.toHypergraph.minDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
          ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ))) +
      ((1 - α) * (k : ℝ) / (c * (Fintype.card V : ℝ))) *
        ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ)))
    C' ≤ B' ∧
      B' ≤ alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  classical
  intro c B' C'
  have hc_pos : 0 < c := by dsimp only [c]; split_ifs <;> positivity
  have hcoef_nonneg : 0 ≤ α / (c * (Fintype.card V : ℝ)) :=
    div_nonneg hα₀ (mul_nonneg hc_pos.le (Nat.cast_nonneg _))
  have hle_deg : G.toHypergraph.minDegree ≤ G.toHypergraph.maxDegree := hj ▸ degree_le_maxDegree G j
  have hrat := pair_ratio_le_of_le hk (Nat.cast_nonneg _)
    (show (G.toHypergraph.minDegree : ℝ) ≤ (G.toHypergraph.maxDegree : ℝ) by exact_mod_cast hle_deg)
  have hB := two_vertex_unified_bound hk hα₀ hα₁ hGC hij (c := c) rfl
  rw [hi, hj] at hB
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hrat _) hcoef_nonneg) le_rfl, hB⟩

/-- Monotonicity of the subset degree-power bound in the cardinality parameter `0 ≤ t₁ ≤ t₂`. -/
private lemma main1_scaled_bound_mono (hk : 2 ≤ k) {α c n t₁ t₂ : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hc : 0 < c) (hn : 0 ≤ n) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂)
    (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    (α / (c * n)) *
        (t₁ * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
      ((1 - α) * (k : ℝ) / (c * n)) *
        (t₁ ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
    (α / (c * n)) *
        (t₂ * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
      ((1 - α) * (k : ℝ) / (c * n)) *
        (t₂ ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₁_nonneg : 0 ≤
      (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hR₂_nonneg : 0 ≤ (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
      (((k : ℝ) - 1) / (k : ℝ)) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  have h₁ : t₁ * (∑ i ∈ S,
        (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
      (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ≤
    t₂ * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
      (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) := by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_right ht hR₁_nonneg
  have h₂ := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow ht₁ ht (div_nonneg zero_le_one hk_pos.le)) hR₂_nonneg
  have hcn : 0 ≤ c * n := mul_nonneg hc.le hn
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub_right h₁ _) (div_nonneg hα₀ hcn))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right h₂ _)
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hα₁) hk_pos.le) hcn))

/-- **Weak independence number spectral lower bound**: for a connected `k`-uniform hypergraph `G`
(`2 ≤ k`), `0 ≤ α < 1`, and a maximum weak independent set `S`, `ρ_α(G) - km / n` is bounded below
in terms of `weakIndepNum G`. -/
theorem alphaSpectralRadius_sub_avg_ge_of_isMaxWeakIndepSet [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V} (hS : IsMaxWeakIndepSet G S) :
    (α / ((k : ℝ) * (Fintype.card V : ℝ))) *
        ((weakIndepNum G : ℝ) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
      ((1 - α) / (Fintype.card V : ℝ)) *
        ((weakIndepNum G : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  have hmain := alphaSpectralRadius_sub_avg_ge_main1 hk hα₀ hα₁ hGC S
  rw [(isMaxWeakIndepSet_iff.mp hS).2] at hmain
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (1 - α) / (Fintype.card V : ℝ) =
    ((1 - α) * (k : ℝ)) / ((k : ℝ) * (Fintype.card V : ℝ)) by field_simp [hk_ne]]
  exact (one_div_mul_linear_add _ _ _ _ _).trans_le hmain

/-- **Chromatic-number spectral lower bound**: combining Berge's inequality
`|V| ≤ χ(G) * weakIndepNum G` with the maximum weak independent set bound yields a lower bound on
`ρ_α(G) - km / n` in terms of `|V| / χ(G)`. -/
theorem alphaSpectralRadius_sub_avg_ge_chromaticNum [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V} (hS : IsMaxWeakIndepSet G S) :
    (α / ((k : ℝ) * (Fintype.card V : ℝ))) *
        (((Fintype.card V : ℝ) / (G.toHypergraph.chromaticNum : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
      ((1 - α) / (Fintype.card V : ℝ)) *
        (((Fintype.card V : ℝ) / (G.toHypergraph.chromaticNum : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  have hchi_pos : (0 : ℝ) < (G.toHypergraph.chromaticNum : ℝ) :=
    Nat.cast_pos.mpr (chromaticNum_pos hk G)
  have hberge : (Fintype.card V : ℝ) / (G.toHypergraph.chromaticNum : ℝ) ≤ (weakIndepNum G : ℝ) :=
    (div_le_iff₀' hchi_pos).mpr (by exact_mod_cast card_le_chromaticNum_mul_weakIndepNum hk G)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmono := main1_scaled_bound_mono hk hα₀ hα₁.le hk_pos (Nat.cast_nonneg (Fintype.card V))
    (div_nonneg (Nat.cast_nonneg _) hchi_pos.le) hberge G S
  rw [show (1 - α) * (k : ℝ) / ((k : ℝ) * (Fintype.card V : ℝ)) =
    (1 - α) / (Fintype.card V : ℝ) by field_simp [hk_pos.ne']] at hmono
  exact hmono.trans (alphaSpectralRadius_sub_avg_ge_of_isMaxWeakIndepSet hk hα₀ hα₁ hGC hS)

/-- **Complement clique-number spectral lower bound**: for a connected `k`-uniform hypergraph `G`
(`2 ≤ k`), `0 ≤ α < 1`, and a maximum clique `S` of `complement G`, `ρ_α(G) - km / n` is bounded
below in terms of `cliqueNum (complement G)`. -/
theorem alphaSpectralRadius_sub_avg_ge_cliqueNum_complement [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V} (hS : IsMaxCliqueSet (complement G) S) :
    (α / ((k : ℝ) * (Fintype.card V : ℝ))) *
        ((cliqueNum (complement G) : ℝ) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
      ((1 - α) / (Fintype.card V : ℝ)) *
        ((cliqueNum (complement G) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  rw [cliqueNum_complement]
  exact alphaSpectralRadius_sub_avg_ge_of_isMaxWeakIndepSet hk hα₀ hα₁ hGC
    (isMaxCliqueSet_complement_iff_isMaxWeakIndepSet.mp hS)

/-- **Vertex-connectivity spectral lower bound**: for a connected `k`-uniform hypergraph `G`
(`2 ≤ k`), `0 ≤ α < 1`, and a minimum vertex cut `S` of `G`, setting `c = 1` when
`IsStrongIndepSet G S` and `c = k` otherwise bounds `ρ_α(G) - km / n` below in terms of
`vertexConnectivity G`. -/
theorem alphaSpectralRadius_sub_avg_ge_of_isMinVertexCut [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V} (hS : IsMinVertexCut G S) :
    let c : ℝ := by classical exact if IsStrongIndepSet G S then 1 else (k : ℝ)
    (α / (c * (Fintype.card V : ℝ))) *
        ((vertexConnectivity G : ℝ) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
      ((1 - α) * (k : ℝ) / (c * (Fintype.card V : ℝ))) *
        ((vertexConnectivity G : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  classical
  have hmain := alphaSpectralRadius_sub_avg_ge_main1_strongOrGeneral hk hα₀ hα₁ hGC S
  dsimp only at hmain ⊢
  rw [(isMinVertexCut_iff.mp hS).2] at hmain
  exact (one_div_mul_linear_add _ _ _ _ _).trans_le hmain

/-- **Vertex-cover / transversal specialization**: for a connected `k`-uniform hypergraph `G`
(`2 ≤ k`), `0 ≤ α < 1`, and any vertex cover `S` of `G.toHypergraph`, bounding
`G.toHypergraph.vertexCoverNum ≤ S.card` gives both the transversal-number bound and the `S.card`
bound on `ρ_α(G) - km / n`. -/
theorem alphaSpectralRadius_sub_avg_ge_main1_of_isVertexCover [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V}
    (hS : G.toHypergraph.IsVertexCover (S : Set V)) :
    let c : ℝ := by classical exact if IsStrongIndepSet G S then 1 else (k : ℝ)
    let tauBound : ℝ := (α / (c * (Fintype.card V : ℝ))) *
        ((G.toHypergraph.vertexCoverNum.toNat : ℝ) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
      ((1 - α) * (k : ℝ) / (c * (Fintype.card V : ℝ))) *
        ((G.toHypergraph.vertexCoverNum.toNat : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))
    let cardBound : ℝ := (α / (c * (Fintype.card V : ℝ))) *
        ((S.card : ℝ) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
      ((1 - α) * (k : ℝ) / (c * (Fintype.card V : ℝ))) *
        ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))
    tauBound ≤ cardBound ∧ cardBound ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  classical
  intro c tauBound cardBound
  have hc_pos : 0 < c := by dsimp only [c]; split_ifs <;> positivity
  have hvc_le : G.toHypergraph.vertexCoverNum ≤ (S.card : ℕ∞) := by
    simpa [Set.encard_coe_eq_coe_finsetCard] using hS.vertexCoverNum_le_encard
  have htau_le := ENat.toNat_le_of_le_natCast hvc_le
  have hmain := alphaSpectralRadius_sub_avg_ge_main1_strongOrGeneral hk hα₀ hα₁ hGC S
  dsimp only at hmain
  exact ⟨main1_scaled_bound_mono hk hα₀ hα₁.le hc_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast htau_le) G S,
    (one_div_mul_linear_add _ _ _ _ _).trans_le hmain⟩

/-- **Primal-graph dominating-set specialization**: for a connected `k`-uniform hypergraph `G`
(`2 ≤ k`), `0 ≤ α < 1`, and any dominating set `S` of `G.toHypergraph.primalGraph`,
`G.toHypergraph.primalGraph.dominationNumber ≤ S.card` yields both the domination-number bound and
the `S.card` bound on `ρ_α(G) - km / n`. -/
theorem alphaSpectralRadius_sub_avg_ge_main1_of_isDominatingSet [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {G : TauCeti.UniformHypergraph k V}
    (hGC : G.toHypergraph.IsConnected) {S : Finset V}
    (hS : G.toHypergraph.primalGraph.IsDominatingSet (S : Set V)) :
    let c : ℝ := by classical exact if IsStrongIndepSet G S then 1 else (k : ℝ)
    let domBound : ℝ := (α / (c * (Fintype.card V : ℝ))) *
        ((G.toHypergraph.primalGraph.dominationNumber : ℝ) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
      ((1 - α) * (k : ℝ) / (c * (Fintype.card V : ℝ))) *
        ((G.toHypergraph.primalGraph.dominationNumber : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))
    let cardBound : ℝ := (α / (c * (Fintype.card V : ℝ))) *
        ((S.card : ℝ) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
      ((1 - α) * (k : ℝ) / (c * (Fintype.card V : ℝ))) *
        ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))
    domBound ≤ cardBound ∧ cardBound ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  classical
  intro c domBound cardBound
  have hc_pos : 0 < c := by dsimp only [c]; split_ifs <;> positivity
  have hdom_le := G.toHypergraph.primalGraph.dominationNumber_le_of_isDominatingSet hS
  have hmain := alphaSpectralRadius_sub_avg_ge_main1_strongOrGeneral hk hα₀ hα₁ hGC S
  dsimp only at hmain
  exact ⟨main1_scaled_bound_mono hk hα₀ hα₁.le hc_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hdom_le) G S,
    (one_div_mul_linear_add _ _ _ _ _).trans_le hmain⟩

end CombinatorialCorollaries

/-! ### 4. Unconditional Maximum/Minimum Degree Bound via Double Copy and Comparisons -/

section SecondMaxMinDegree

variable {k : ℕ} {V : Type*}

private noncomputable def pairDegreeExcess (k : ℕ) (α x y : ℝ) : ℝ :=
  α * (2 * (x ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
          y ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
        (x ^ ((k : ℝ) / ((k : ℝ) - 1)) + y ^ ((k : ℝ) / ((k : ℝ) - 1))) - (x + y)) +
    (1 - α) * (k : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (x ^ ((k : ℝ) / ((k : ℝ) - 1)) + y ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
          (((k : ℝ) - 1) / (k : ℝ)) - (x + y))

private lemma pairDegreeExcess_nonneg (hk : 2 ≤ k) {α x y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ pairDegreeExcess k α x y := by
  let f : Fin 2 → ℝ := ![x, y]
  have hf : ∀ a ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ f a := fun a _ ↦ by
    fin_cases a <;> simpa [f]
  have hcheb := chebyshev_rpow_degree_div_le (S := Finset.univ) hk hf
  have hhold := holder_rpow_degree_le (S := Finset.univ) hk hf
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_two, Fin.sum_univ_two, f,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hcheb hhold
  exact add_nonneg (mul_nonneg hα₀ (sub_nonneg.mpr hcheb))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα₁) (Nat.cast_nonneg k)) (sub_nonneg.mpr hhold))

private lemma pairDegreeExcess_pos_of_lt (hk : 2 ≤ k) {α x y : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hy : 0 ≤ y) (hyx : y < x) : 0 < pairDegreeExcess k α x y := by
  have hx : 0 ≤ x := hy.trans hyx.le
  let f : Fin 2 → ℝ := ![x, y]
  have hf : ∀ a ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ f a := fun a _ ↦ by
    fin_cases a <;> simpa [f]
  have hnot_const : ¬ ∀ a ∈ (Finset.univ : Finset (Fin 2)),
      ∀ b ∈ (Finset.univ : Finset (Fin 2)), f a = f b := fun hall ↦
    hyx.ne' (hall 0 (Finset.mem_univ _) 1 (Finset.mem_univ _))
  have hcheb := chebyshev_rpow_degree_div_le (S := Finset.univ) hk hf
  have hhold := holder_rpow_degree_le (S := Finset.univ) hk hf
  have hhold_ne : ∑ a : Fin 2, f a ≠
      ((Finset.univ : Finset (Fin 2)).card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (∑ a : Fin 2, f a ^ ((k : ℝ) / ((k : ℝ) - 1))) ^ (((k : ℝ) - 1) / (k : ℝ)) :=
    fun hEq ↦ hnot_const ((holder_rpow_degree_eq_iff (S := Finset.univ) hk hf).mp hEq)
  have hhold_lt := lt_of_le_of_ne hhold hhold_ne
  rcases hα₁.eq_or_lt with rfl | hα_lt1
  · have hx_pos : 0 < x := lt_of_le_of_lt hy hyx
    have hD_pos : 0 < ∑ a : Fin 2, f a ^ ((k : ℝ) / ((k : ℝ) - 1)) := by
      rw [Fin.sum_univ_two]
      exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_nonneg hy _)
    have hcheb_mul := chebyshev_rpow_degree_le (S := Finset.univ) hk hf
    have hcheb_ne : (∑ a : Fin 2, f a ^ ((k : ℝ) / ((k : ℝ) - 1))) * (∑ a : Fin 2, f a) ≠
        ((Finset.univ : Finset (Fin 2)).card : ℝ) *
          ∑ a : Fin 2, f a ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) :=
      fun hEq ↦ hnot_const ((chebyshev_rpow_degree_eq_iff (S := Finset.univ) hk hf).mp hEq)
    have hcheb_lt : ∑ a : Fin 2, f a <
        ((Finset.univ : Finset (Fin 2)).card : ℝ) *
          (∑ a : Fin 2, f a ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
          (∑ a : Fin 2, f a ^ ((k : ℝ) / ((k : ℝ) - 1))) := by
      rw [lt_div_iff₀ hD_pos, mul_comm]; exact lt_of_le_of_ne hcheb_mul hcheb_ne
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_two, Fin.sum_univ_two, f,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hcheb_lt
    dsimp only [pairDegreeExcess]; linarith
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_two, Fin.sum_univ_two, f,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hcheb hhold_lt
    have h₁ := mul_nonneg hα₀ (sub_nonneg.mpr hcheb)
    have h₂ := mul_pos (mul_pos (sub_pos.mpr hα_lt1) hk_pos) (sub_pos.mpr hhold_lt)
    dsimp only [pairDegreeExcess]; linarith

/-- **Non-adjacent extremal-degree lower bound**: when `i₀ ≠ j₀` are non-adjacent in `G` (`2 ≤ k`,
`0 ≤ α ≤ 1`, without assuming connectedness) and attain `maxDegree` and `minDegree`, `ρ_α(G) - km/n`
is bounded below with prefactor `1 / |V|`. -/
theorem alphaSpectralRadius_sub_avg_ge_max_min_of_not_adj [Fintype V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {G : TauCeti.UniformHypergraph k V} {i₀ j₀ : V}
    (hij : i₀ ≠ j₀) (hnadj : ¬ G.toHypergraph.Adj i₀ j₀)
    (hi₀ : G.toHypergraph.degree i₀ = G.toHypergraph.maxDegree)
    (hj₀ : G.toHypergraph.degree j₀ = G.toHypergraph.minDegree) :
    (α / (Fintype.card V : ℝ)) *
        (2 * ((G.toHypergraph.maxDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ))) +
      ((1 - α) * (k : ℝ) / (Fintype.card V : ℝ)) *
        ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  classical
  have : Nonempty V := ⟨i₀⟩
  have hS : IsStrongIndepSet G {i₀, j₀} := (isStrongIndepSet_pair_iff_not_adj hij).mpr hnadj
  have hbound := alphaSpectralRadius_sub_avg_ge_of_isStrongIndepSet hk hα₀ hα₁ hS
  rw [Finset.card_pair hij, Nat.cast_two, Finset.sum_pair hij, Finset.sum_pair hij,
    Finset.sum_pair hij, hi₀, hj₀] at hbound
  exact (one_div_mul_linear_add _ _ _ _ _).trans_le hbound

/-- Nonnegativity of the unconditional `1 / (2 * |V|)` maximum/minimum degree lower bound for all
`2 ≤ k` and `0 ≤ α ≤ 1`. -/
theorem second_max_min_degree_bound_nonneg [Fintype V] (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (G : TauCeti.UniformHypergraph k V) :
    0 ≤ (α / (2 * (Fintype.card V : ℝ))) *
          (2 * ((G.toHypergraph.maxDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
                (G.toHypergraph.minDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
              ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
                (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
            ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ))) +
        ((1 - α) * (k : ℝ) / (2 * (Fintype.card V : ℝ))) *
          ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
                (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                (((k : ℝ) - 1) / (k : ℝ)) -
            ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ))) := by
  have hex := pairDegreeExcess_nonneg hk hα₀ hα₁ (Nat.cast_nonneg G.toHypergraph.maxDegree)
    (Nat.cast_nonneg G.toHypergraph.minDegree)
  have hcoef : (0 : ℝ) ≤ 1 / (2 * (Fintype.card V : ℝ)) := by positivity
  rw [one_div_mul_linear_add]
  exact mul_nonneg hcoef hex

/-- **Unconditional maximum/minimum degree lower bound on $\rho_{\alpha}(G) - km / n$**: for any
`k`-uniform hypergraph `G` (`2 ≤ k`) on a nonempty finite vertex type `V` and any `0 ≤ α ≤ 1`
(without assuming connectedness),
`ρ_α(G) - km / n ≥ (α / (2n)) * (2(Δ^{(2k - 1)/(k - 1)} + δ^{(2k - 1)/(k - 1)}) /
(Δ^{k/(k - 1)} + δ^{k/(k - 1)}) - (Δ + δ)) + ((1 - α) k / (2n)) *
(2^{1/k} (Δ^{k/(k - 1)} + δ^{k/(k - 1)})^{(k - 1)/k} - (Δ + δ))`. -/
theorem alphaSpectralRadius_sub_avg_ge_second_max_min_degree [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (G : TauCeti.UniformHypergraph k V) :
    (α / (2 * (Fintype.card V : ℝ))) *
        (2 * ((G.toHypergraph.maxDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ))) +
      ((1 - α) * (k : ℝ) / (2 * (Fintype.card V : ℝ))) *
        ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_mem_maxDegree G
  obtain ⟨j₀, hj₀⟩ := exists_mem_minDegree G
  by_cases hcase : i₀ ≠ j₀ ∧ ¬ G.toHypergraph.Adj i₀ j₀
  · have hcase1 := alphaSpectralRadius_sub_avg_ge_max_min_of_not_adj hk hα₀ hα₁ hcase.1 hcase.2
      hi₀ hj₀
    have hnonneg := second_max_min_degree_bound_nonneg hk hα₀ hα₁ G
    rw [one_div_mul_linear_add] at hcase1 hnonneg ⊢
    set E := pairDegreeExcess k α (G.toHypergraph.maxDegree : ℝ) (G.toHypergraph.minDegree : ℝ)
    change (1 / (Fintype.card V : ℝ)) * E ≤ _ at hcase1
    change 0 ≤ (1 / (2 * (Fintype.card V : ℝ))) * E at hnonneg
    change (1 / (2 * (Fintype.card V : ℝ))) * E ≤ _
    have h2 : (1 / (Fintype.card V : ℝ)) * E = 2 * ((1 / (2 * (Fintype.card V : ℝ))) * E) := by ring
    linarith
  · have hSp := isStrongIndepSet_doubleCopy_pair G i₀ j₀
    have hbound := alphaSpectralRadius_sub_avg_ge_of_isStrongIndepSet hk hα₀ hα₁ hSp
    have hne : (Sum.inl i₀ : V ⊕ V) ≠ Sum.inr j₀ := Sum.inl_ne_inr
    have hcard_sum : (Fintype.card (V ⊕ V) : ℝ) = 2 * (Fintype.card V : ℝ) := by
      rw [Fintype.card_sum, Nat.cast_add, two_mul]
    have hedges_sum : ((doubleCopy G).edges.card : ℝ) = 2 * (G.edges.card : ℝ) := by
      exact_mod_cast card_doubleCopy_edges (by omega : 1 ≤ k) G
    rw [hcard_sum, alphaSpectralRadius_doubleCopy hk hα₀ hα₁ G, hedges_sum,
      Finset.card_pair hne, Nat.cast_two, Finset.sum_pair hne, Finset.sum_pair hne,
      Finset.sum_pair hne, degree_doubleCopy_inl, degree_doubleCopy_inr, hi₀, hj₀] at hbound
    have havg : ((k : ℝ) * (2 * (G.edges.card : ℝ))) / (2 * (Fintype.card V : ℝ)) =
        ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
      have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      field_simp [hn_ne]
    rw [havg] at hbound
    exact (one_div_mul_linear_add _ _ _ _ _).trans_le hbound

/-- **Si–Yuan $\alpha = 0$ extremal-degree bound**: specializing the unconditional maximum/minimum
degree bound to `α = 0` yields
`ρ_0(G) - km / n ≥ (k / (2n)) * (2^{1/k} (Δ^{k/(k - 1)} + δ^{k/(k - 1)})^{(k - 1)/k} - (Δ + δ))`. -/
theorem alphaSpectralRadius_zero_sub_avg_ge_si_yuan [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) :
    ((k : ℝ) / (2 * (Fintype.card V : ℝ))) *
        ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ))) ≤
      alphaSpectralRadius 0 G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  simpa using alphaSpectralRadius_sub_avg_ge_second_max_min_degree hk le_rfl zero_le_one G

/-- **Comparison between the adjacency-aware and double-copy extremal-degree bounds** (`3 ≤ k`,
`0 ≤ α ≤ 1`): for `i ≠ j` attaining `maxDegree` and `minDegree` on `{i, j}`, the unified `{i, j}`
bound equals the `1 / (c * |V|)` bound; when `¬ Adj i j` (`c = 1`), it dominates the `1 / (2 * |V|)`
double-copy bound (strictly when `minDegree < maxDegree`), whereas when `Adj i j` (`c = k ≥ 3`),
the `1 / (2 * |V|)` double-copy bound dominates it (strictly when `minDegree < maxDegree`). -/
theorem first_vs_second_max_min_degree_comparison [Fintype V] (hk : 3 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {G : TauCeti.UniformHypergraph k V} {i j : V}
    (hij : i ≠ j) (hi : G.toHypergraph.degree i = G.toHypergraph.maxDegree)
    (hj : G.toHypergraph.degree j = G.toHypergraph.minDegree) :
    let S : Finset V := by classical exact {i, j}
    let cS : ℝ := by classical exact if IsStrongIndepSet G S then 1 else (k : ℝ)
    let c : ℝ := by classical exact if G.toHypergraph.Adj i j then (k : ℝ) else 1
    let pairBound : ℝ := (1 / (cS * (Fintype.card V : ℝ))) *
      (α * ((S.card : ℝ) *
            (∑ v ∈ S, (G.toHypergraph.degree v : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            (∑ v ∈ S, (G.toHypergraph.degree v : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ∑ v ∈ S, (G.toHypergraph.degree v : ℝ)) +
        (1 - α) * (k : ℝ) * ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ v ∈ S, (G.toHypergraph.degree v : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) - ∑ v ∈ S, (G.toHypergraph.degree v : ℝ)))
    let firstBound : ℝ := (α / (c * (Fintype.card V : ℝ))) *
        (2 * ((G.toHypergraph.maxDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ))) +
      ((1 - α) * (k : ℝ) / (c * (Fintype.card V : ℝ))) *
        ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ)))
    let secondBound : ℝ := (α / (2 * (Fintype.card V : ℝ))) *
        (2 * ((G.toHypergraph.maxDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
          ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ))) +
      ((1 - α) * (k : ℝ) / (2 * (Fintype.card V : ℝ))) *
        ((2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            ((G.toHypergraph.maxDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) +
              (G.toHypergraph.minDegree : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ((G.toHypergraph.maxDegree : ℝ) + (G.toHypergraph.minDegree : ℝ)))
    pairBound = firstBound ∧
      (¬ G.toHypergraph.Adj i j → secondBound ≤ firstBound ∧
        (G.toHypergraph.minDegree < G.toHypergraph.maxDegree → secondBound < firstBound)) ∧
      (G.toHypergraph.Adj i j → firstBound ≤ secondBound ∧
        (G.toHypergraph.minDegree < G.toHypergraph.maxDegree → firstBound < secondBound)) := by
  classical
  have : Nonempty V := ⟨i⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk2 : 2 ≤ k := by omega
  have hk_gt2 : (2 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  intro S cS c pairBound firstBound secondBound
  have hc_eq : cS = c := by
    dsimp only [cS, c, S]; rw [isStrongIndepSet_pair_iff_not_adj hij]
    by_cases hadj : G.toHypergraph.Adj i j <;> simp [hadj]
  have hpair_eq : pairBound = firstBound := by
    dsimp only [pairBound, firstBound, S]
    rw [hc_eq, Finset.card_pair hij, Nat.cast_two, Finset.sum_pair hij, Finset.sum_pair hij,
      Finset.sum_pair hij, hi, hj]; ring
  set E : ℝ := pairDegreeExcess k α (G.toHypergraph.maxDegree : ℝ) (G.toHypergraph.minDegree : ℝ)
  have hE_nonneg : 0 ≤ E := pairDegreeExcess_nonneg hk2 hα₀ hα₁ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)
  have hfirst_E : firstBound = (1 / (c * (Fintype.card V : ℝ))) * E := by
    dsimp only [firstBound, E, pairDegreeExcess]; ring
  have hsecond_E : secondBound = (1 / (2 * (Fintype.card V : ℝ))) * E := by
    dsimp only [secondBound, E, pairDegreeExcess]; ring
  refine ⟨hpair_eq, fun hnadj ↦ ?_, fun hadj ↦ ?_⟩
  · have hc1 : c = 1 := by dsimp only [c]; exact ite_eq_right_iff.mpr fun h ↦ (hnadj h).elim
    rw [hfirst_E, hsecond_E, hc1, one_mul]
    have hcoef_lt : 1 / (2 * (Fintype.card V : ℝ)) < 1 / (Fintype.card V : ℝ) :=
      one_div_lt_one_div_of_lt hn_pos (by linarith)
    refine ⟨mul_le_mul_of_nonneg_right hcoef_lt.le hE_nonneg, fun hlt ↦ ?_⟩
    exact mul_lt_mul_of_pos_right hcoef_lt
      (pairDegreeExcess_pos_of_lt hk2 hα₀ hα₁ (Nat.cast_nonneg _) (by exact_mod_cast hlt))
  · have hck : c = (k : ℝ) := by dsimp only [c]; exact ite_eq_left_iff.mpr fun h ↦ (h hadj).elim
    rw [hfirst_E, hsecond_E, hck]
    have hcoef_lt : 1 / ((k : ℝ) * (Fintype.card V : ℝ)) < 1 / (2 * (Fintype.card V : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_right hk_gt2 hn_pos)
    refine ⟨mul_le_mul_of_nonneg_right hcoef_lt.le hE_nonneg, fun hlt ↦ ?_⟩
    exact mul_lt_mul_of_pos_right hcoef_lt
      (pairDegreeExcess_pos_of_lt hk2 hα₀ hα₁ (Nat.cast_nonneg _) (by exact_mod_cast hlt))

end SecondMaxMinDegree

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness on the connected non-regular `3`-uniform hypergraph
`tightTwoEdgeWitness` on `Fin 4`: verifies `maxDegree = 2 > 1 = minDegree`,
`IsMaxWeakIndepSet tightTwoEdgeWitness {0, 2, 3}`, `IsMinVertexCut tightTwoEdgeWitness {0}`,
`IsVertexCover` and `IsDominatingSet` on `{0}`, and strict positivity of the degree-power excess
(`3 / 2 < alphaSpectralRadius (1 / 2) tightTwoEdgeWitness`). -/
theorem mainTheorems_tightTwoEdgeWitness_nonvacuity :
    let G := tightTwoEdgeWitness
    G.toHypergraph.IsConnected ∧
      ¬ G.toHypergraph.IsRegular ∧
      G.toHypergraph.maxDegree = 2 ∧
      G.toHypergraph.minDegree = 1 ∧
      IsMaxWeakIndepSet G {0, 2, 3} ∧
      IsMinVertexCut G {0} ∧
      G.toHypergraph.IsVertexCover (({0} : Finset (Fin 4)) : Set (Fin 4)) ∧
      G.toHypergraph.primalGraph.IsDominatingSet (({0} : Finset (Fin 4)) : Set (Fin 4)) ∧
      (3 : ℝ) / 2 < alphaSpectralRadius (1 / 2) G := by
  dsimp only
  have hd0 : tightTwoEdgeWitness.toHypergraph.degree 0 = 2 := by
    rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]; decide
  have hd1 : tightTwoEdgeWitness.toHypergraph.degree 1 = 2 := by
    rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]; decide
  have hd2 : tightTwoEdgeWitness.toHypergraph.degree 2 = 1 := by
    rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]; decide
  have hd3 : tightTwoEdgeWitness.toHypergraph.degree 3 = 1 := by
    rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]; decide
  have hedges : ∀ e ∈ tightTwoEdgeWitness.edges, e = {0, 1, 2} ∨ e = {0, 1, 3} := by decide
  have he₁_mem : ({0, 1, 2} : Finset (Fin 4)) ∈ tightTwoEdgeWitness.edges := by decide
  have he₂_mem : ({0, 1, 3} : Finset (Fin 4)) ∈ tightTwoEdgeWitness.edges := by decide
  have hConn := tightTwoEdgeWitness_properties.1
  have hNotReg : ¬ tightTwoEdgeWitness.toHypergraph.IsRegular := fun hReg ↦ by
    rcases (Hypergraph.isRegular_iff _).mp hReg with ⟨d, hd⟩
    have hdeg := (tightTwoEdgeWitness.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ
      tightTwoEdgeWitness.toHypergraph_vertexSet d).mp hd
    have h0 := hdeg 0; have h2 := hdeg 2
    omega
  have hMax : tightTwoEdgeWitness.toHypergraph.maxDegree = 2 := by
    refine le_antisymm ?_ (hd0 ▸ degree_le_maxDegree tightTwoEdgeWitness 0)
    obtain ⟨v, hv⟩ := exists_mem_maxDegree tightTwoEdgeWitness
    rw [← hv]; fin_cases v
    · exact hd0.le
    · exact hd1.le
    · exact hd2.le.trans (by decide)
    · exact hd3.le.trans (by decide)
  have hMin : tightTwoEdgeWitness.toHypergraph.minDegree = 1 := by
    refine le_antisymm (hd2 ▸ minDegree_le_degree tightTwoEdgeWitness 2) ?_
    obtain ⟨v, hv⟩ := exists_mem_minDegree tightTwoEdgeWitness
    rw [← hv]; fin_cases v
    · exact (by decide : 1 ≤ 2).trans hd0.symm.le
    · exact (by decide : 1 ≤ 2).trans hd1.symm.le
    · exact hd2.symm.le
    · exact hd3.symm.le
  have hMaxWeak : IsMaxWeakIndepSet tightTwoEdgeWitness {0, 2, 3} := by
    have hweak := tightTwoEdgeWitness_properties.2.2.2.1
    refine ⟨hweak, le_antisymm hweak.card_le_weakIndepNum ?_⟩
    rw [weakIndepNum_def]
    refine csSup_le ⟨0, ⟨∅, isWeakIndepSet_empty (by decide) tightTwoEdgeWitness, rfl⟩⟩ ?_
    rintro _ ⟨S, hSw, rfl⟩
    by_contra hgt
    have hc3 : ({0, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    have hcard4 : S.card = 4 := by
      have hle := S.card_le_univ; rw [Fintype.card_fin] at hle; omega
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hcard4
    exact hSw {0, 1, 2} he₁_mem (hSuniv ▸ Finset.subset_univ _)
  have hCut0 : IsVertexCut tightTwoEdgeWitness {0} := by
    refine ⟨⟨1, by simp⟩, fun hC ↦ ?_⟩
    have hreach := hC.2 (u := 1) (by simp) (v := 2) (by simp)
    obtain ⟨p⟩ := ((deleteVerts tightTwoEdgeWitness {0}).vertReachable_iff_exists_walk.mp hreach)
    cases p with
    | cons f hf _ _ _ _ =>
      rcases mem_deleteVerts_edgeSet_iff.mp hf with ⟨hfE, hfsub⟩
      rcases tightTwoEdgeWitness.toHypergraph_edgeSet ▸ hfE with ⟨e, he, rfl⟩
      rcases hedges e he with rfl | rfl
      · have h0 := hfsub (by simp : (0 : Fin 4) ∈ (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)))
        simp at h0
      · have h0 := hfsub (by simp : (0 : Fin 4) ∈ (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)))
        simp at h0
  have hMinCut : IsMinVertexCut tightTwoEdgeWitness {0} := by
    refine ⟨hCut0, le_antisymm ?_ hCut0.vertexConnectivity_le⟩
    have hge1 : 1 ≤ vertexConnectivity tightTwoEdgeWitness := by
      rw [vertexConnectivity_def]
      exact le_csInf ⟨({0} : Finset (Fin 4)).card, ⟨{0}, hCut0, rfl⟩⟩ fun _ ⟨S, hSc, hcard⟩ ↦
        hcard ▸ (nonempty_of_isVertexCut_of_isConnected hConn hSc).card_pos
    simpa using hge1
  have hVC : tightTwoEdgeWitness.toHypergraph.IsVertexCover
      (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro e' he'
    rcases tightTwoEdgeWitness.toHypergraph_edgeSet ▸ he' with ⟨e, he, rfl⟩
    rcases hedges e he with rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
  have hDom : tightTwoEdgeWitness.toHypergraph.primalGraph.IsDominatingSet
      (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro u hu
    have he₁ := tightTwoEdgeWitness.coe_mem_toHypergraph_edgeSet.mpr he₁_mem
    have he₂ := tightTwoEdgeWitness.coe_mem_toHypergraph_edgeSet.mpr he₂_mem
    fin_cases u
    · simp at hu
    · exact ⟨0, by simp, Hypergraph.primalGraph_adj.mpr ⟨by decide, _, he₁, by simp, by simp⟩⟩
    · exact ⟨0, by simp, Hypergraph.primalGraph_adj.mpr ⟨by decide, _, he₁, by simp, by simp⟩⟩
    · exact ⟨0, by simp, Hypergraph.primalGraph_adj.mpr ⟨by decide, _, he₂, by simp, by simp⟩⟩
  have hStrict : (3 : ℝ) / 2 < alphaSpectralRadius (1 / 2) tightTwoEdgeWitness := by
    have hbound := alphaSpectralRadius_sub_avg_ge_main1 (by decide : 2 ≤ 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hConn Finset.univ
    have hex_nonneg := main1_excess_nonneg (by decide : 2 ≤ 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      tightTwoEdgeWitness Finset.univ
    have hex_ne : ¬ ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ j ∈ (Finset.univ : Finset (Fin 4)),
        tightTwoEdgeWitness.toHypergraph.degree i = tightTwoEdgeWitness.toHypergraph.degree j :=
      fun hall ↦ by have := hall 0 (Finset.mem_univ _) 2 (Finset.mem_univ _); omega
    have hex_pos := lt_of_le_of_ne hex_nonneg fun h0 ↦ hex_ne
      ((main1_excess_eq_zero_iff_degree_const (by decide : 2 ≤ 3)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        tightTwoEdgeWitness Finset.univ).mp h0.symm)
    have hlhs_pos := mul_pos
      (show (0 : ℝ) < 1 / ((3 : ℝ) * (Fintype.card (Fin 4) : ℝ)) by norm_num [Fintype.card_fin])
      hex_pos
    have hcards : ((3 : ℝ) * (tightTwoEdgeWitness.edges.card : ℝ)) /
        (Fintype.card (Fin 4) : ℝ) = 3 / 2 := by
      have hm : tightTwoEdgeWitness.edges.card = 2 := by decide
      rw [hm, Fintype.card_fin]; norm_num
    linarith
  exact ⟨hConn, hNotReg, hMax, hMin, hMaxWeak, hMinCut, hVC, hDom, hStrict⟩

end NonVacuityWitness

end Papers.arxiv_2109_03507
