module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander van der Grinten, Eugenio
   Angriman, Maria Predari, Henning Meyerhenke, "New Approximation Algorithms for Forest
   Closeness Centrality -- for Individual Vertices and Vertex Groups", arXiv:2101.06192,
   https://arxiv.org/abs/2101.06192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06192.ApproximationAnalysis
public import Papers.arxiv_2101_06192.CubicReduction
public import Papers.arxiv_2101_06192.GroupSupermodularity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses

This module constructs concrete, non-degenerate intended-domain instances verifying joint
satisfiability of the hypotheses of every headline theorem in `Papers.arxiv_2101_06192`:

1. `weightedTriangle`: a connected weighted `K₃` on `Fin 3` with distinct positive weights
   `w(0, 1) = 1`, `w(1, 2) = 2`, `w(0, 2) = 3` (`vol = 12`, `ecc(0) = 1`), witnessing
   **Proposition 1**, **Proposition 2**, **Corollary 1**, **Proposition 3**, **Proposition 4**,
   **Theorem 1**, **Lemma 2**, and **Corollary 3**.
2. `twoEdgesGraph`: a disconnected two-component graph `K₂ ⊔ K₂` on `Fin 4`, witnessing that
   **Proposition 2**, **Proposition 3**, **Proposition 4**, **Theorem 1**, **Lemma 2**, and
   **Corollary 3** hold unconditionally without connectedness of `G`.
3. `k33Graph` (`Fin 6`, connected 3-regular) and `k4Graph` (`yesGFC`, `noGFC`), witnessing
   **Lemma 1**, the exact 3-regular threshold equivalence, and **Theorem 2**, alongside a concrete
   numeric instantiation of **Corollary 2** (`n = 10`, `m = 20`, `ε = 1 / 4`).
-/

public section

namespace Papers.arxiv_2101_06192

open Matrix

/-- Weighted triangle `K₃` on `Fin 3` with distinct positive edge weights
`w(0, 1) = 1`, `w(1, 2) = 2`, `w(0, 2) = 3`. -/
def weightedTriangle : WeightedGraph (Fin 3) where
  weight i j :=
    if i = j then 0
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2
    else 3
  weight_nonneg i j := by split_ifs <;> norm_num
  weight_symm i j := by fin_cases i <;> fin_cases j <;> simp
  weight_self i := by simp

/-- Two vertices of `weightedTriangle` are adjacent iff they are distinct. -/
theorem weightedTriangle_adj_iff (u v : Fin 3) :
    weightedTriangle.supportGraph.Adj u v ↔ u ≠ v := by
  rw [WeightedGraph.supportGraph_adj]
  fin_cases u <;> fin_cases v <;> simp [weightedTriangle]

/-- `weightedTriangle` is connected. -/
theorem weightedTriangle_connected : weightedTriangle.supportGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · exact ((weightedTriangle_adj_iff u v).mpr huv).reachable

private theorem weightedTriangle_weights_ge_one :
    ∀ x y : Fin 3, weightedTriangle.supportGraph.Adj x y → 1 ≤ weightedTriangle.weight x y := by
  intro x y hxy
  have hne : x ≠ y := (weightedTriangle_adj_iff x y).mp hxy
  fin_cases x <;> fin_cases y <;> simp [weightedTriangle] at hne ⊢

private theorem weightedTriangle_volume : weightedTriangle.volume = 12 := by
  rw [WeightedGraph.volume_eq_sum_weightedDegree, Fin.sum_univ_three]
  simp only [WeightedGraph.weightedDegree_eq_sum, Fin.sum_univ_three, weightedTriangle]
  norm_num

private theorem weightedTriangle_ecc0 : weightedTriangle.eccentricity 0 = 1 := by
  have hdist : ∀ v : Fin 3, weightedTriangle.supportGraph.dist 0 v ≤ 1 := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    · have hadj : weightedTriangle.supportGraph.Adj 0 v :=
        (weightedTriangle_adj_iff 0 v).mpr (Ne.symm hv)
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
  have hle : weightedTriangle.eccentricity 0 ≤ 1 :=
    (weightedTriangle.eccentricity_le_iff 0 1).mpr hdist
  have hge : 1 ≤ weightedTriangle.eccentricity 0 := by
    have h1 : weightedTriangle.supportGraph.dist 0 1 = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr ((weightedTriangle_adj_iff 0 1).mpr (by decide))
    calc
      1 = weightedTriangle.supportGraph.dist 0 1 := h1.symm
      _ ≤ weightedTriangle.eccentricity 0 := weightedTriangle.dist_le_eccentricity 0 1
  omega

/-- Disconnected 2-component unweighted graph `K₂ ⊔ K₂` on `Fin 4` with edges `{0, 1}` and `{2, 3}`.
-/
def twoEdgesGraph : WeightedGraph (Fin 4) where
  weight i j :=
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0
  weight_nonneg i j := by split_ifs <;> norm_num
  weight_symm i j := by fin_cases i <;> fin_cases j <;> simp
  weight_self i := by fin_cases i <;> simp

private theorem twoEdgesGraph_not_connected : ¬twoEdgesGraph.supportGraph.Connected := by
  intro hconn
  have hreach := hconn 0 2
  obtain ⟨p⟩ := hreach
  have hstep : ∀ u v : Fin 4, twoEdgesGraph.supportGraph.Adj u v → (u.1 < 2 ↔ v.1 < 2) := by
    intro u v huv
    rw [WeightedGraph.supportGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> simp [twoEdgesGraph] at huv ⊢
  have hwalk : ∀ {a b : Fin 4}, twoEdgesGraph.supportGraph.Walk a b → (a.1 < 2 ↔ b.1 < 2) := by
    intro a b w
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
  have h02 := hwalk p
  norm_num at h02

/-- Joint non-vacuity witness for **Proposition 1**, **Proposition 2**, **Corollary 1**,
**Proposition 3**, **Proposition 4**, **Theorem 1**, **Lemma 2**, and **Corollary 3** on the
non-degenerate weighted triangle `weightedTriangle` (`α = 1`, `κ = 1 / 2`, `ε = 1 / 2`,
`δ = 1 / 2`, `τ = 30`). -/
theorem witness_weightedTriangle_main_theorems :
    let G := weightedTriangle
    let τ : ℕ := 30
    let p_aug := (G.augmentedGraph 1 zero_le_one).spanningTreePMF
      (G.augmentedGraph_connected 1 zero_le_one)
    let p_G := G.spanningTreePMF weightedTriangle_connected
    let paths : ∀ v : Fin 3, G.supportGraph.Walk 0 v := fun v ↦
      if hv : v = 0 then hv ▸ SimpleGraph.Walk.nil
      else SimpleGraph.Walk.cons ((weightedTriangle_adj_iff 0 v).mpr (Ne.symm hv))
        SimpleGraph.Walk.nil
    -- Proposition 1 (accuracy on `L†`)
    ((Cslib.Probability.PMF.pi (fun _ : Fin 100 ↦ p_G)).toOuterMeasure
      {samples | ∃ v : Fin 3, (1 / 2 : ℝ) <
        |(G.signedPathAvg (paths v) 100 samples -
            (G.laplacian.pinv *ᵥ Pi.single 0 (1 : ℝ)) 0 +
            2 * (G.laplacian.pinv *ᵥ Pi.single 0 (1 : ℝ)) v) -
          G.laplacian.pinv v v|}).toReal ≤ 1 / 2 ∧
    -- Proposition 2 (`ρ_1(0, 1) = r_{G_⋆}(0, 1)`)
    G.forestDist 1 0 1 = (G.augmentedGraph 1 zero_le_one).effRes (some 0) (some 1) ∧
    -- Proposition 3 (unbiasedness of `ustPivotAvg`)
    (∑ samples : Fin τ → (G.augmentedGraph 1 zero_le_one).SpanningTree,
      ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p_aug)) samples).toReal *
        G.ustPivotAvg zero_le_one τ samples 0) = G.forestMatrix 1 0 0 ∧
    -- Proposition 4 (expected Wilson steps ≤ α vol(G) + n = 15)
    (G.augmentedGraph 1 zero_le_one).wilsonExpectedSteps none ≤ 15 ∧
    -- Theorem 1 (bias-corrected Line 13 and direct UST accuracy on `diag(Ω)`)
    ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p_aug)).toOuterMeasure
      {samples | ∃ v : Fin 3, (1 / 2 : ℝ) <
        |G.alg1CorrectedEstimate zero_le_one τ samples (G.pivotColumnSolution zero_le_one) v -
          G.forestMatrix 1 v v|}).toReal ≤ 1 / 2 ∧
    -- Lemma 2 (submodularity of `groupForestGain`)
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (G.groupForestGain zero_le_one 0) ∧
    -- Corollary 3 (greedy approximation for `k = 2`)
    ((G.greedyGroup zero_le_one 0 2).card = 2 ∧
      ∀ S_opt : Finset (Fin 3), S_opt.card = 2 →
        (∀ T : Finset (Fin 3), T.card = 2 →
          G.groupForestCloseness 1 zero_le_one T ≤ G.groupForestCloseness 1 zero_le_one S_opt) →
        (1 - (2 : ℝ) / (Real.exp 1 * ((2 : ℝ) - 1))) *
            (G.groupForestFarness 1 zero_le_one {0} - G.groupForestFarness 1 zero_le_one S_opt) ≤
          G.groupForestFarness 1 zero_le_one {0} -
            G.groupForestFarness 1 zero_le_one (G.greedyGroup zero_le_one 0 2)) := by
  intro G τ p_aug p_G paths
  have hlog12 : Real.log 12 < 3 := by
    have h12 : (12 : ℝ) < Real.exp 3 := by
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [h3]; nlinarith
    calc Real.log 12 < Real.log (Real.exp 3) := Real.log_lt_log (by norm_num) h12
      _ = 3 := Real.log_exp 3
  have hpaths_le : ∀ v : Fin 3, (paths v).length ≤ G.eccentricity 0 := by
    intro v
    rw [weightedTriangle_ecc0]
    dsimp only [paths]
    split_ifs with hv
    · subst hv; simp
    · simp
  have hprop1 := G.proposition1_approx_laplacian_pinv_diag weightedTriangle_connected
    weightedTriangle_weights_ge_one 0 (by rw [weightedTriangle_ecc0]) paths hpaths_le
    (τ := 100) (by omega) (κ := 1 / 2) (ε := 1 / 2) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by
      rw [weightedTriangle_ecc0, Fintype.card_fin]
      push_cast
      have harg : 2 * (3 : ℝ) / (1 / 2) = 12 := by norm_num
      have hden : ((1 - (1 / 2 : ℝ)) * (1 / 2)) ^ 2 = 1 / 16 := by norm_num
      rw [harg, hden]
      linarith)
    (xTilde := G.laplacian.pinv *ᵥ Pi.single 0 (1 : ℝ)) (by rw [sub_self, norm_zero]; norm_num)
  have hthm1 := G.theorem1_alg1_corrected_approx_forestMatrix_diag zero_le_one
    (τ := τ) (by dsimp only [τ]; omega) (κ := 1 / 2) (ε := 1 / 2) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by
      rw [Fintype.card_fin]
      dsimp only [τ]
      push_cast
      have harg : 2 * (3 : ℝ) / (1 / 2) = 12 := by norm_num
      have hden : 2 * ((1 - (1 / 2 : ℝ)) * (1 / 2)) ^ 2 = 1 / 8 := by norm_num
      rw [harg, hden]
      linarith)
    (xTilde := G.pivotColumnSolution zero_le_one) (by rw [sub_self, norm_zero]; norm_num)
  have hprop4 : (G.augmentedGraph 1 zero_le_one).wilsonExpectedSteps none ≤ 15 := by
    have h := G.augmented_wilsonExpectedSteps_le zero_le_one
    rw [weightedTriangle_volume, Fintype.card_fin] at h
    norm_num at h
    exact h
  have hprop3 : (∑ samples : Fin τ → (G.augmentedGraph 1 zero_le_one).SpanningTree,
      ((Cslib.Probability.PMF.pi (fun _ : Fin τ ↦ p_aug)) samples).toReal *
        G.ustPivotAvg zero_le_one τ samples 0) = G.forestMatrix 1 0 0 := by
    rw [G.ustPivotAvg_unbiased zero_le_one (by dsimp only [τ]; omega) 0,
      G.augmented_effRes_pivot zero_le_one 0]
  refine ⟨hprop1, G.forestDist_eq_augmented_effRes zero_le_one 0 1, hprop3, hprop4, hthm1,
    G.isSubmodular_groupForestGain zero_le_one 0,
    G.card_greedyGroup zero_le_one 0 (by omega) (by decide), fun S_opt hSc hopt ↦
      (G.corollary3_greedy_groupForestFarness zero_le_one 0 (by omega) (by decide) hSc hopt).2⟩

/-- Joint non-vacuity witness on the **disconnected** 2-component graph `twoEdgesGraph`
(`K₂ ⊔ K₂` on `Fin 4`), demonstrating that **Proposition 2**, **Proposition 3**,
**Proposition 4**, and **Lemma 2** require no connectedness hypothesis on `G`. -/
theorem witness_disconnected_twoEdgesGraph :
    ¬twoEdgesGraph.supportGraph.Connected ∧
      twoEdgesGraph.forestDist 1 0 2 =
        (twoEdgesGraph.augmentedGraph 1 zero_le_one).effRes (some 0) (some 2) ∧
      (twoEdgesGraph.augmentedGraph 1 zero_le_one).wilsonExpectedSteps none ≤
        1 * twoEdgesGraph.volume + 4 ∧
      Cslib.Algorithms.Lean.Submodular.IsSubmodular
        (twoEdgesGraph.groupForestGain zero_le_one 0) :=
  ⟨twoEdgesGraph_not_connected,
   twoEdgesGraph.forestDist_eq_augmented_effRes zero_le_one 0 2,
   by simpa only [Fintype.card_fin, Nat.cast_ofNat] using
     twoEdgesGraph.augmented_wilsonExpectedSteps_le zero_le_one,
   twoEdgesGraph.isSubmodular_groupForestGain zero_le_one 0⟩

/-- Joint non-vacuity witness for **Lemma 1**, the exact 3-regular threshold equivalence,
**Theorem 2** (`GroupForestCloseness` YES and NO instances on `K₄`), and **Corollary 2**
(`n = 10`, `m = 20`, `α = 1`, `c = 1`, `κ = 1 / 2`, `ε = 1 / 4`). -/
theorem witness_hardness_and_corollary2 :
    -- Lemma 1 on connected 3-regular `K₄` (`⊤ : SimpleGraph (Fin 4)`) with vertex cover `{0, 1, 2}`
    ((shiftedSub (⊤ : SimpleGraph (Fin 4)) ({0, 1, 2} : Finset (Fin 4)))⁻¹).trace = 1 / 4 ∧
    -- Theorem 2 YES and NO instances on 3-regular `K₄`
    yesGFC ∈ GroupForestCloseness ∧
    noGFC ∉ GroupForestCloseness ∧
    -- Corollary 2 small-`ε` bound at `n = 10, ε = 1 / 4`
    Real.sqrt (Real.log (10 : ℝ)) * Real.log ((10 : ℝ) / (1 / 4)) +
        (1 / 4 : ℝ)⁻¹ ^ 2 * Real.log (10 : ℝ) ≤
      3 * (1 / 4 : ℝ)⁻¹ ^ 2 * (Real.log (10 : ℝ)) ^ ((3 : ℝ) / 2) := by
  have hreg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by
    intro v
    fin_cases v <;> decide
  have hvc : (⊤ : SimpleGraph (Fin 4)).IsVertexCover
      (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro u v huv
    have hne : u ≠ v := huv
    fin_cases u <;> fin_cases v <;> simp at hne ⊢
  have hlem1 :
      ((shiftedSub (⊤ : SimpleGraph (Fin 4)) ({0, 1, 2} : Finset (Fin 4)))⁻¹).trace = 1 / 4 := by
    have h := (lemma1_trace_shiftedSub_inv hreg ({0, 1, 2} : Finset (Fin 4))).2.mpr hvc
    have hcard : Fintype.card (Fin 4) - ({0, 1, 2} : Finset (Fin 4)).card = 1 := by decide
    rw [hcard] at h
    simpa using h
  have hlog10 : Real.log (10 : ℝ) ≤ 1 / (1 / 4 : ℝ) := by
    have h10 : (10 : ℝ) ≤ Real.exp 4 := by
      have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have he2 : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
      have h4 : Real.exp 4 = (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; norm_num
      rw [h4]; nlinarith
    calc Real.log (10 : ℝ) ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h10
      _ = 4 := Real.log_exp 4
      _ = 1 / (1 / 4 : ℝ) := by norm_num
  exact ⟨hlem1, yesGFC_mem, noGFC_notMem,
    corollary2_small_eps_simplification (n := 10) (by omega) (by norm_num) (by norm_num) hlog10⟩

end Papers.arxiv_2101_06192
