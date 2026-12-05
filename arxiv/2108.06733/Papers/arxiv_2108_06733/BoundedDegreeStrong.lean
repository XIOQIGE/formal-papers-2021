module

/- Source paper attribution (adapted work):
   Adapted from: Ghurumuruhan Ganesan, "Strong Identification Codes for Graphs",
   arXiv:2108.06733 (v1), https://arxiv.org/abs/2108.06733
   (Discrete Mathematics, DOI: https://doi.org/10.1016/j.disc.2021.112475).
   Copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the source preprint; no endorsement by the original author is
   implied.
-/

public import Papers.arxiv_2108_06733.BlockMatchingGlue
public import Papers.arxiv_2108_06733.RandomStrongNeighborhood
public import Papers.arxiv_2108_06733.StrongCodeBound

/-!
# Bounded-Degree Strong Neighborhood Graphs and Joint Strong Code Bounds

Existence of arbitrarily large connected bounded-degree graphs with the $w$-strong neighborhood
property for every $w \geq 2$, together with end-to-end bounded-degree strong identification code
density bounds, formalized under standard Lean axioms.

For any fixed integer $w \geq 2$ and threshold
$M(w) = \max(C, 160 (w + 1)^2 + 1)$ (`Papers.arxiv_2108_06733.strongNeighborhoodThreshold`), every
block size $m \in [M(w), 2 M(w)]$ admits a connected $w$-strong-neighborhood graph of maximum degree
at most $\max(10 \log(2 M(w)), 8 (w + 1))$ via the binomial random graph construction of
`Papers.arxiv_2108_06733.RandomStrongNeighborhood`. Gluing $\lfloor n / M(w) \rfloor$ such blocks
via the matching-bridge chain construction of `Papers.arxiv_2108_06733.BlockMatchingGlue` produces
a connected $w$-strong-neighborhood graph on any finite vertex type $V$ of cardinality $|V| \geq
M(w)$ with uniform maximum-degree bound $\Delta(G) \leq \max(10 \log(2 M(w)), 8 (w + 1)) + 1$
independent of $|V|$. Combining this construction at $w = r + d + 1$ ($r, d \geq 1$) with the
two-sided strong identification code bounds of `Papers.arxiv_2108_06733.StrongCodeBound` yields
arbitrarily large connected bounded-degree graphs whose minimum index-$r$ identification code
density is bounded strictly away from both $0$ and $1$ uniformly in $|V|$.

## Main declarations

- **Threshold function $M(w)$**: `Papers.arxiv_2108_06733.strongNeighborhoodThreshold`,
  `Papers.arxiv_2108_06733.strongNeighborhoodThreshold_def`,
  `Papers.arxiv_2108_06733.two_le_strongNeighborhoodThreshold`,
  `Papers.arxiv_2108_06733.cast_strongNeighborhoodThreshold`.
- **Bounded-degree strong neighborhood existence**:
  `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_bounded_maxDegree_of_ge`,
  `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_bounded_maxDegree`.
- **End-to-end bounded-degree strong identification code bounds and witness**:
  `Papers.arxiv_2108_06733.exists_connected_bounded_degree_strongIdentifyingCode_bounds`,
  `Papers.arxiv_2108_06733.exists_fin_connected_bounded_degree_strongIdentifyingCode_witness`.

## Source correspondence

- `main.tex` (`arXiv:2108.06733v1`), Section 3:
  - Theorem 2 (lines 439–442 & 516–519):
    `Papers.arxiv_2108_06733.strongNeighborhoodThreshold`,
    `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_bounded_maxDegree_of_ge`,
    `Papers.arxiv_2108_06733.exists_connected_hasStrongNeighborhood_bounded_maxDegree`.
  - Joint synthesis of Theorem 1 and Theorem 2:
    `Papers.arxiv_2108_06733.exists_connected_bounded_degree_strongIdentifyingCode_bounds`,
    `Papers.arxiv_2108_06733.exists_fin_connected_bounded_degree_strongIdentifyingCode_witness`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2108_06733

open SimpleGraph

/-! ### 1. Threshold Function $M(w)$ -/

/-- The vertex-count threshold $M(w) = \max(C, 160 (w + 1)^2 + 1)$ above which bounded-degree
connected $w$-strong-neighborhood graphs exist with maximum degree independent of $|V|$. -/
def strongNeighborhoodThreshold (w : ℕ) : ℕ :=
  max strongNeighborhoodBaseConst (160 * (w + 1) ^ 2 + 1)

/-- Definitional expansion of `SimpleGraph.strongNeighborhoodThreshold`. -/
theorem strongNeighborhoodThreshold_def (w : ℕ) :
    strongNeighborhoodThreshold w = max strongNeighborhoodBaseConst (160 * (w + 1) ^ 2 + 1) :=
  rfl

/-- For every `w : ℕ`, `2 ≤ SimpleGraph.strongNeighborhoodThreshold w`. -/
theorem two_le_strongNeighborhoodThreshold (w : ℕ) : 2 ≤ strongNeighborhoodThreshold w := by
  rw [strongNeighborhoodThreshold_def]
  have hsq : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (by omega)
  exact (by omega : 2 ≤ 160 * (w + 1) ^ 2 + 1).trans (le_max_right _ _)

/-- Real cast expansion of `SimpleGraph.strongNeighborhoodThreshold`. -/
@[simp, norm_cast]
theorem cast_strongNeighborhoodThreshold (w : ℕ) :
    (strongNeighborhoodThreshold w : ℝ) =
      max (strongNeighborhoodBaseConst : ℝ) (160 * ((w : ℝ) + 1) ^ 2 + 1) := by
  rw [strongNeighborhoodThreshold_def]
  push_cast
  rfl

/-! ### 2. Existence of Arbitrarily Large Bounded-Degree Strong-Neighborhood Graphs -/

/-- For every `w ≥ 2` and every finite vertex type `V` with
`strongNeighborhoodThreshold w ≤ Fintype.card V`, there exists a connected graph `G` on `V`
satisfying `G.HasStrongNeighborhood w` and having maximum degree at most
`max (10 * Real.log (2 * strongNeighborhoodThreshold w)) (8 * (w + 1)) + 1`. -/
theorem exists_connected_hasStrongNeighborhood_bounded_maxDegree_of_ge
    {V : Type*} [Fintype V] {w : ℕ} (hw : 2 ≤ w)
    (hn : strongNeighborhoodThreshold w ≤ Fintype.card V) :
    ∃ G : SimpleGraph V, G.Connected ∧ HasStrongNeighborhood G w ∧
      ∀ [DecidableRel G.Adj],
        (G.maxDegree : ℝ) ≤
          max (10 * Real.log (2 * (strongNeighborhoodThreshold w : ℝ)))
            (8 * ((w : ℝ) + 1)) + 1 := by
  refine exists_connected_hasStrongNeighborhood_of_block_bound
    (two_le_strongNeighborhoodThreshold w) hn fun {m} hm_lo hm_hi ↦ ?_
  have hy : 3 ≤ w + 1 := by omega
  have hm_real :
      max (strongNeighborhoodBaseConst : ℝ) (160 * ((w + 1 : ℕ) : ℝ) ^ 2 + 1) ≤
        (Fintype.card (Fin m) : ℝ) := by
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← cast_strongNeighborhoodThreshold w]
    exact_mod_cast hm_lo
  obtain ⟨H, hconn, hsn, hdeg⟩ :=
    exists_connected_hasStrongNeighborhood_maxDegree_le_ten_log (V := Fin m) hy hm_real
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have h2 : 2 ≤ m := (two_le_strongNeighborhoodThreshold w).trans hm_lo
    exact Nat.cast_pos.mpr (by omega)
  have hlog_le : Real.log (m : ℝ) ≤ Real.log (2 * (strongNeighborhoodThreshold w : ℝ)) := by
    refine Real.log_le_log hm_pos ?_
    have hcast : (m : ℝ) ≤ ((2 * strongNeighborhoodThreshold w : ℕ) : ℝ) := by
      exact_mod_cast hm_hi
    simpa [Nat.cast_mul] using hcast
  refine ⟨H, hconn, by simpa using hsn, fun [DecidableRel H.Adj] ↦ ?_⟩
  have hH : (H.maxDegree : ℝ) ≤ max (10 * Real.log (m : ℝ)) (8 * ((w : ℝ) + 1)) := by
    simpa [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hdeg
  exact hH.trans (max_le_max_right _ (by linarith))

/-- There exists an absolute constant `C > 0` independent of `w` and `V` such that for every
integer `w ≥ 2` and every finite vertex type `V` satisfying
`max C (160 * (w + 1) ^ 2 + 1) ≤ Fintype.card V`, there exists a connected graph `G` on `V`
satisfying `G.HasStrongNeighborhood w` whose maximum vertex degree is at most
`max (10 * Real.log (2 * max C (160 * (w + 1) ^ 2 + 1))) (8 * (w + 1)) + 1`. -/
theorem exists_connected_hasStrongNeighborhood_bounded_maxDegree :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃w : ℕ⦄, 2 ≤ w → ∀ (V : Type u) [Fintype V],
      max C (160 * ((w : ℝ) + 1) ^ 2 + 1) ≤ (Fintype.card V : ℝ) →
        ∃ G : SimpleGraph V, G.Connected ∧ HasStrongNeighborhood G w ∧
          ∀ [DecidableRel G.Adj],
            (G.maxDegree : ℝ) ≤
              max (10 * Real.log (2 * max C (160 * ((w : ℝ) + 1) ^ 2 + 1)))
                (8 * ((w : ℝ) + 1)) + 1 := by
  refine ⟨(strongNeighborhoodBaseConst : ℝ), Nat.cast_pos.mpr strongNeighborhoodBaseConst_pos,
    fun {w} hw V _ hn ↦ ?_⟩
  rw [← cast_strongNeighborhoodThreshold w] at hn ⊢
  have hn_nat : strongNeighborhoodThreshold w ≤ Fintype.card V := by exact_mod_cast hn
  exact exists_connected_hasStrongNeighborhood_bounded_maxDegree_of_ge hw hn_nat

/-! ### 3. End-to-End Bounded-Degree Strong Identification Code Bounds -/

/-- Joint end-to-end synthesis for any `1 ≤ r`, `1 ≤ d`, and any finite vertex type `V` with
`strongNeighborhoodThreshold (r + d + 1) ≤ Fintype.card V`: there exists a connected graph `G` on
`V` satisfying `G.HasStrongNeighborhood (r + d + 1)` with uniform degree bounds
`2 ≤ G.maxDegree` and `(G.maxDegree : ℝ) ≤ Δ_max` independent of `|V|`, and hence uniform two-sided
bounds away from `0` and `1` on the minimum index-`r` identification code density
`(G.strongIdentifyingCodeNumber r : ℝ) / (Fintype.card V : ℝ)`. -/
theorem exists_connected_bounded_degree_strongIdentifyingCode_bounds
    {V : Type*} [Fintype V] {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hn : strongNeighborhoodThreshold (r + d + 1) ≤ Fintype.card V) :
    let Δ_max : ℝ :=
      max (10 * Real.log (2 * (strongNeighborhoodThreshold (r + d + 1) : ℝ)))
        (8 * (((r + d + 1 : ℕ) : ℝ) + 1)) + 1
    ∃ G : SimpleGraph V,
      G.Connected ∧
      HasStrongNeighborhood G (r + d + 1) ∧
      (∀ [DecidableRel G.Adj], 2 ≤ G.maxDegree ∧ (G.maxDegree : ℝ) ≤ Δ_max) ∧
      1 / (Δ_max + 1) ≤ (strongIdentifyingCodeNumber G r : ℝ) / (Fintype.card V : ℝ) ∧
      (strongIdentifyingCodeNumber G r : ℝ) / (Fintype.card V : ℝ) ≤
        1 - strongCodeConst d r / (Δ_max + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) ∧
      1 - strongCodeConst d r / (Δ_max + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) < 1 := by
  intro Δ_max
  have hw : 2 ≤ r + d + 1 := by omega
  obtain ⟨G, hconn, hsn, hdeg_hi⟩ :=
    exists_connected_hasStrongNeighborhood_bounded_maxDegree_of_ge hw hn
  have hcard_ge_two : 2 ≤ Fintype.card V :=
    (two_le_strongNeighborhoodThreshold (r + d + 1)).trans hn
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_lo : ∀ [DecidableRel G.Adj], 2 ≤ G.maxDegree := by
    intro _
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hv₀ := hsn.le_degree_add_one v₀
    have hmax := G.degree_le_maxDegree v₀
    omega
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨hcode_lo, hcode_hi⟩ := strongIdentifyingCodeNumber_bounds G hr hd hdeg_lo hsn
  have hG_le_Δ : (G.maxDegree : ℝ) ≤ Δ_max := hdeg_hi
  have hG1_pos : (0 : ℝ) < (G.maxDegree : ℝ) + 1 := by positivity
  have hΔ1_ge : (G.maxDegree : ℝ) + 1 ≤ Δ_max + 1 := by linarith
  have hΔ1_pos : 0 < Δ_max + 1 := lt_of_lt_of_le hG1_pos hΔ1_ge
  have hlo_unif :
      1 / (Δ_max + 1) ≤ (strongIdentifyingCodeNumber G r : ℝ) / (Fintype.card V : ℝ) :=
    (one_div_le_one_div_of_le hG1_pos hΔ1_ge).trans hcode_lo
  have hrpow_le :
      ((G.maxDegree : ℝ) + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) ≤
        (Δ_max + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) :=
    Real.rpow_le_rpow hG1_pos.le hΔ1_ge (by positivity)
  have hc_pos : 0 < strongCodeConst d r := strongCodeConst_pos hd hr
  have hrpow_pos : 0 < ((G.maxDegree : ℝ) + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) :=
    Real.rpow_pos_of_pos hG1_pos _
  have hquot_ge :
      strongCodeConst d r / (Δ_max + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) ≤
        strongCodeConst d r / ((G.maxDegree : ℝ) + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) :=
    div_le_div_of_nonneg_left hc_pos.le hrpow_pos hrpow_le
  have hhi_unif :
      (strongIdentifyingCodeNumber G r : ℝ) / (Fintype.card V : ℝ) ≤
        1 - strongCodeConst d r / (Δ_max + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) := by
    linarith
  have hlt_one : 1 - strongCodeConst d r / (Δ_max + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) < 1 := by
    have hq_pos : 0 < strongCodeConst d r / (Δ_max + 1) ^ (((r : ℝ) + 2) / (d : ℝ)) :=
      div_pos hc_pos (Real.rpow_pos_of_pos hΔ1_pos _)
    linarith
  exact ⟨G, hconn, hsn, fun [DecidableRel G.Adj] ↦ ⟨hdeg_lo, hdeg_hi⟩,
    hlo_unif, hhi_unif, hlt_one⟩

/-- Concrete unconditional instantiation of
`exists_connected_bounded_degree_strongIdentifyingCode_bounds` on
`Fin (strongNeighborhoodThreshold 3)` at `r = 1` and `d = 1`, witnessing a connected `3`-strong
neighborhood graph whose minimum `1`-strong identification code has strictly nontrivial density. -/
theorem exists_fin_connected_bounded_degree_strongIdentifyingCode_witness :
    let n : ℕ := strongNeighborhoodThreshold 3
    let Δ_max : ℝ :=
      max (10 * Real.log (2 * (n : ℝ))) (8 * (4 : ℝ)) + 1
    ∃ G : SimpleGraph (Fin n),
      G.Connected ∧
      HasStrongNeighborhood G 3 ∧
      (∀ [DecidableRel G.Adj], 2 ≤ G.maxDegree ∧ (G.maxDegree : ℝ) ≤ Δ_max) ∧
      1 / (Δ_max + 1) ≤ (strongIdentifyingCodeNumber G 1 : ℝ) / (n : ℝ) ∧
      (strongIdentifyingCodeNumber G 1 : ℝ) / (n : ℝ) ≤
        1 - strongCodeConst 1 1 / (Δ_max + 1) ^ (3 : ℝ) ∧
      1 - strongCodeConst 1 1 / (Δ_max + 1) ^ (3 : ℝ) < 1 := by
  intro n Δ_max
  have hn : strongNeighborhoodThreshold (1 + 1 + 1) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
  obtain ⟨G, hconn, hsn, hdeg, hlo, hhi, hlt⟩ :=
    exists_connected_bounded_degree_strongIdentifyingCode_bounds
      (V := Fin n) (r := 1) (d := 1) (le_refl 1) (le_refl 1) hn
  have hΔ_eq :
      max (10 * Real.log (2 * (strongNeighborhoodThreshold (1 + 1 + 1) : ℝ)))
          (8 * (((1 + 1 + 1 : ℕ) : ℝ) + 1)) + 1 = Δ_max := by
    dsimp only [n, Δ_max]
    congr 2
    norm_num
  have hexp_eq : (((1 : ℕ) : ℝ) + 2) / ((1 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  have hcard_eq : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by rw [Fintype.card_fin]
  rw [hΔ_eq, hcard_eq] at hlo
  rw [hΔ_eq, hexp_eq, hcard_eq] at hhi
  rw [hΔ_eq, hexp_eq] at hlt
  exact ⟨G, hconn, hsn, fun [DecidableRel G.Adj] ↦ ⟨(hdeg).1, (hdeg).2.trans_eq hΔ_eq⟩,
    hlo, hhi, hlt⟩

end Papers.arxiv_2108_06733
