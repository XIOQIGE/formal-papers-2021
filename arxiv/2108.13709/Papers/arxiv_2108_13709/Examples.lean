module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Sanitt, John Talbot, "The density
   Tur\'an problem for hypergraphs", arXiv:2108.13709, https://arxiv.org/abs/2108.13709.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13709.MainResults

import Mathlib.Tactic.FinCases

/-!
# Figure Witnesses, Joint Non-Vacuity, and Errata Counterexamples (`arXiv:2108.13709`)

Concrete intended-domain witnesses for Figures 1 and 2, exact density evaluation of `P_3`, joint
non-vacuity for Theorems `main:thm` and `complete:thm` and Proposition `finite:prop`, and
compiling counterexamples verifying the source discrepancies in Adam Sanitt and John Talbot,
*"The density
Turán problem for hypergraphs"* (`arXiv:2108.13709`).

## Main declarations

- **Figure & joint non-vacuity witnesses**:
  `Papers.arxiv_2108_13709.cycle4Hypergraph`,
  `Papers.arxiv_2108_13709.fig1C4BlowUp`,
  `Papers.arxiv_2108_13709.fig1CompleteK3BlowUp_spec`,
  `Papers.arxiv_2108_13709.fig1C4BlowUp_spec`,
  `Papers.arxiv_2108_13709.fig2DyckPath`,
  `Papers.arxiv_2108_13709.fig2DyckPath_spec`,
  `Papers.arxiv_2108_13709.pathGraph3`,
  `Papers.arxiv_2108_13709.pathGraph3_criticalEdgeDensity_eq`,
  `Papers.arxiv_2108_13709.nonReg3Graph`,
  `Papers.arxiv_2108_13709.nonReg3Graph_joint_witness`,
  `Papers.arxiv_2108_13709.complete5_3_joint_witness`.
- **Source discrepancy counterexamples**:
  `Papers.arxiv_2108_13709.pathGraph3BlowUp`,
  `Papers.arxiv_2108_13709.pathGraph3BlowUp_spec`,
  `Papers.arxiv_2108_13709.erratum_reverse_reconstruction_counterexample`,
  `Papers.arxiv_2108_13709.erratum_full_lemma_extension_counterexamples`,
  `Papers.arxiv_2108_13709.erratum_bound2_no_root_of_lt`.

## Source correspondence

- `arxiv.tex`:
  - Section 1 (`sec:introduction`, lines 63–67): `fig1CompleteK3BlowUp_spec`, `fig1C4BlowUp_spec`.
  - Section 3 (`gendyck:sec`, lines 138–142): `fig2DyckPath`, `fig2DyckPath_spec`.

## Formalization Notes

- `arxiv.tex` lines 274 and 368 (`P_{t-1} = P_t ∪ r_t` when
  `r_t ≠ 1`): disproved in `erratum_reverse_reconstruction_counterexample`.
- `arxiv.tex` lines 176 and 179 (boundary drop to level `-1` in
  the closing construction of Lemma `full:lem`): disproved in
  `erratum_full_lemma_extension_counterexamples`.
- `arxiv.tex` line 198 (`h < m` vacuity of characteristic root in
  Lemma `bound2:lem`): verified in `erratum_bound2_no_root_of_lt`.
-/

public section

namespace Papers.arxiv_2108_13709

open Finset Function Combinatorics TauCeti TauCeti.UniformHypergraph

/-! ### Figure witnesses and joint non-vacuity on intended-domain hypergraphs -/

section JointNonVacuityAndFigures

/-- The 4-cycle `C_4` on `Fin 4` with edges `{0, 1}, {1, 2}, {2, 3}, {3, 0}`. -/
def cycle4Hypergraph : UniformHypergraph 2 (Fin 4) where
  edges := {({0, 1} : Finset (Fin 4)), {1, 2}, {2, 3}, {3, 0}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

/-- The concrete `C_4`-free 4-blow-up of `C_4` depicted in Figure 1 (`c44.eps`). -/
def fig1C4BlowUp : UniformHypergraph 2 (Σ _ : Fin 4, Fin 4) where
  edges :=
    { ({(⟨0, 3⟩ : Σ _ : Fin 4, Fin 4), ⟨1, 0⟩} : Finset (Σ _ : Fin 4, Fin 4)),
      {⟨1, 2⟩, ⟨2, 2⟩}, {⟨1, 2⟩, ⟨2, 3⟩}, {⟨1, 3⟩, ⟨2, 2⟩}, {⟨1, 3⟩, ⟨2, 3⟩},
      {⟨2, 0⟩, ⟨3, 1⟩},
      {⟨3, 0⟩, ⟨0, 1⟩}, {⟨3, 0⟩, ⟨0, 3⟩}, {⟨3, 1⟩, ⟨0, 0⟩}, {⟨3, 3⟩, ⟨0, 1⟩},
      {⟨3, 3⟩, ⟨0, 2⟩} }
  edge_card f hf := by
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Verification of Figure 1 (left): the complete `2`-blow-up `K̂_3(2)` is a blow-up of `K_3`,
has density `1`, and contains a `K_3`-transversal. -/
theorem fig1CompleteK3BlowUp_spec :
    let K3 := TauCeti.UniformHypergraph.complete 2 (Fin 3)
    let G := uniformCompleteBlowUp K3 2
    IsBlowUp K3 (fun _ ↦ Fin 2) G ∧ HasTransversal K3 (fun _ ↦ Fin 2) G ∧
      blowUpDensity K3 (fun _ ↦ Fin 2) G = 1 := by
  intro K3 G
  have hG : IsBlowUp K3 (fun _ ↦ Fin 2) G := by
    dsimp only [G]; rw [uniformCompleteBlowUp_def]; exact isBlowUp_completeBlowUp K3 _
  have htr : HasTransversal K3 (fun _ ↦ Fin 2) G := by
    refine (hasTransversal_iff_exists_section hG).mpr ⟨fun _ ↦ 0, fun e he ↦ ?_⟩
    rw [mem_uniformCompleteBlowUp_edges_iff]
    have himg : (e.image fun v ↦ (⟨v, (0 : Fin 2)⟩ : Σ _ : Fin 3, Fin 2)).image Sigma.fst = e := by
      ext v; simp
    refine ⟨(card_image_of_injective _ fun _ _ h ↦ congrArg Sigma.fst h).trans
      (K3.edge_card e he), ?_, ?_⟩
    · rw [himg]; exact K3.edge_card e he
    · rwa [himg]
  have hne : K3.edges.Nonempty := ⟨{0, 1}, mem_edges_complete.mpr (by decide)⟩
  have he_dens : ∀ e ∈ K3.edges, edgeDensityAt K3 (fun _ ↦ Fin 2) G e = 1 := fun e he ↦ by
    dsimp only [G]
    rw [edgeDensityAt_eq, uniformCompleteBlowUp_def, card_completeBlowUp_filter_eq _ he]
    have hprod : (∏ v ∈ e, (Fintype.card (Fin 2) : ℝ)) =
        ((∏ v ∈ e, Fintype.card (Fin 2) : ℕ) : ℝ) := by push_cast; rfl
    rw [hprod]
    exact div_self (by positivity)
  have hdens : blowUpDensity K3 (fun _ ↦ Fin 2) G = 1 := by
    rw [blowUpDensity_eq_min' hne]
    exact le_antisymm ((inf'_le _ hne.choose_spec).trans (he_dens _ hne.choose_spec).le)
      (le_inf' hne _ fun e he ↦ (he_dens e he).ge)
  exact ⟨hG, htr, hdens⟩

/-- Verification of Figure 1 (right): `fig1C4BlowUp` is a `C_4`-free `4`-blow-up of `C_4` with
blow-up density `1 / 16`, proving `1 / 16 ≤ criticalEdgeDensity cycle4Hypergraph`. -/
theorem fig1C4BlowUp_spec :
    IsBlowUp cycle4Hypergraph (fun _ ↦ Fin 4) fig1C4BlowUp ∧
      ¬ HasTransversal cycle4Hypergraph (fun _ ↦ Fin 4) fig1C4BlowUp ∧
      blowUpDensity cycle4Hypergraph (fun _ ↦ Fin 4) fig1C4BlowUp = 1 / 16 ∧
      (1 : ℝ) / 16 ≤ criticalEdgeDensity cycle4Hypergraph := by
  have hG : IsBlowUp cycle4Hypergraph (fun _ ↦ Fin 4) fig1C4BlowUp := by
    rw [isBlowUp_iff]; intro f hf; rw [mem_completeBlowUp_edges_iff]
    simp only [fig1C4BlowUp, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by decide, by decide, by decide⟩
  have h01_rule : ∀ a b : Fin 4,
      ({(⟨0, a⟩ : Σ _ : Fin 4, Fin 4), ⟨1, b⟩} : Finset _) ∈ fig1C4BlowUp.edges → b = 0 := by
    decide
  have h12_rule : ∀ b c : Fin 4,
      ({(⟨1, b⟩ : Σ _ : Fin 4, Fin 4), ⟨2, c⟩} : Finset _) ∈ fig1C4BlowUp.edges →
        b = 2 ∨ b = 3 := by
    decide
  have hfree : ¬ HasTransversal cycle4Hypergraph (fun _ ↦ Fin 4) fig1C4BlowUp := fun htr ↦ by
    obtain ⟨s, hs⟩ := (hasTransversal_iff_exists_section hG).mp htr
    have h01 := hs {0, 1} (by simp [cycle4Hypergraph])
    have h12 := hs {1, 2} (by simp [cycle4Hypergraph])
    have himg01 : ({0, 1} : Finset (Fin 4)).image (fun v ↦ (⟨v, s v⟩ : Σ _ : Fin 4, Fin 4)) =
        {⟨0, s 0⟩, ⟨1, s 1⟩} := by ext x; simp
    have himg12 : ({1, 2} : Finset (Fin 4)).image (fun v ↦ (⟨v, s v⟩ : Σ _ : Fin 4, Fin 4)) =
        {⟨1, s 1⟩, ⟨2, s 2⟩} := by ext x; simp
    rw [himg01] at h01; rw [himg12] at h12
    have h0 := h01_rule (s 0) (s 1) h01
    have h1 := h12_rule (s 1) (s 2) h12
    rw [h0] at h1
    rcases h1 with h | h <;> cases h
  have hne : cycle4Hypergraph.edges.Nonempty := ⟨{0, 1}, by simp [cycle4Hypergraph]⟩
  have hd01 : edgeDensityAt cycle4Hypergraph (fun _ ↦ Fin 4) fig1C4BlowUp {0, 1} = 1 / 16 := by
    rw [edgeDensityAt_eq]
    have hfilt : (fig1C4BlowUp.edges.filter (·.image Sigma.fst = {0, 1})).card = 1 := by decide
    have hprod : (∏ v ∈ ({0, 1} : Finset (Fin 4)), (Fintype.card (Fin 4) : ℝ)) = 16 := by
      norm_num [Finset.prod_pair]
    rw [hfilt, hprod, Nat.cast_one]
  have hd_ge : ∀ e ∈ cycle4Hypergraph.edges,
      (1 : ℝ) / 16 ≤ edgeDensityAt cycle4Hypergraph (fun _ ↦ Fin 4) fig1C4BlowUp e := by
    intro e he; rw [edgeDensityAt_eq]
    have hprod : (∏ v ∈ e, (Fintype.card (Fin 4) : ℝ)) = 16 := by
      simp only [cycle4Hypergraph, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> norm_num [Finset.prod_pair]
    have hcnt : 1 ≤ (fig1C4BlowUp.edges.filter (·.image Sigma.fst = e)).card := by
      simp only [cycle4Hypergraph, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    rw [hprod]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcnt) (by norm_num)
  have hdens : blowUpDensity cycle4Hypergraph (fun _ ↦ Fin 4) fig1C4BlowUp = 1 / 16 := by
    rw [blowUpDensity_eq_min' hne]
    exact le_antisymm ((inf'_le _ (by simp [cycle4Hypergraph])).trans hd01.le)
      (le_inf' hne _ hd_ge)
  exact ⟨hG, hfree, hdens, hdens ▸ blowUpDensity_le_criticalEdgeDensity hG hfree⟩

private def fig2StepFun (i : Fin 26) : GenDyckStep :=
  (List.replicate 4 .rise ++ [.fall] ++ List.replicate 3 .rise ++ [.fall] ++
    List.replicate 8 .rise ++ [.fall, .rise, .fall] ++ List.replicate 2 .rise ++
    [.fall, .fall] ++ List.replicate 2 .rise)[i.1]'(by simp)

private lemma fig2StepFun_no_three_falls :
    ∀ t : Fin 24, ¬ (fig2StepFun ⟨t.1, Nat.lt_trans t.isLt (by decide)⟩ = .fall ∧
      fig2StepFun ⟨t.1 + 1, by omega⟩ = .fall ∧
      fig2StepFun ⟨t.1 + 2, by omega⟩ = .fall) := by
  decide

/-- The 26-step partial `3`-Dyck path from Figure 2 (`3dyckpath.eps`). -/
def fig2DyckPath : GenDyckPath 3 26 0 2 where
  steps := fig2StepFun
  prefix_nonneg k hk := by
    have hdec : ∀ r : Fin 27, 0 ≤ (0 : ℤ) +
        ∑ i : Fin 26, if (i : ℕ) < r.1 then stepDelta 3 (fig2StepFun i) else 0 := by decide
    exact hdec ⟨k, Nat.lt_succ_of_le hk⟩
  final_eq := by decide

/-- Verification of Figure 2 (`3dyckpath.eps`): `fig2DyckPath` has height `9` (bounded by `9` and
not by `8`) and maximum descent `2` (bounded by `2` and not by `1`). -/
theorem fig2DyckPath_spec :
    fig2DyckPath.IsHeightBounded 9 ∧ ¬ fig2DyckPath.IsHeightBounded 8 ∧
      fig2DyckPath.IsDescentBounded 2 ∧ ¬ fig2DyckPath.IsDescentBounded 1 := by
  refine ⟨fun k hk ↦ ?_, fun h8 ↦ ?_, fun a b hab hbs hfall ↦ ?_, fun h1 ↦ ?_⟩
  · have hdec : ∀ r : Fin 27, ((0 : ℤ) +
        ∑ i : Fin 26, if (i : ℕ) < r.1 then stepDelta 3 (fig2StepFun i) else 0) ≤ 9 := by decide
    rw [← Int.ofNat_le, GenDyckPath.intCast_height, GenDyckPath.prefixSum_def]
    exact hdec ⟨k, Nat.lt_succ_of_le hk⟩
  · have h17 := h8 17 (by omega)
    rw [← Int.ofNat_le, GenDyckPath.intCast_height, GenDyckPath.prefixSum_def] at h17
    dsimp only [fig2DyckPath] at h17
    have hval : (∑ i : Fin 26, if (i : ℕ) < 17 then stepDelta 3 (fig2StepFun i) else 0) = 9 := by
      decide
    change _ ≤ (8 : ℤ) at h17
    rw [hval] at h17
    omega
  · by_contra hgt; push Not at hgt
    have ha23 : a < 24 := by omega
    exact fig2StepFun_no_three_falls ⟨a, ha23⟩
      ⟨hfall ⟨a, by omega⟩ (by dsimp; omega) (by dsimp; omega),
       hfall ⟨a + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
       hfall ⟨a + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
  · have hrun : 24 - 22 ≤ 1 := h1 22 24 (by omega) (by omega) fun i hi1 hi2 ↦ by
      fin_cases i <;> dsimp only at hi1 hi2 ⊢ <;> first | (exfalso; omega) | decide
    omega

/-- The `3`-vertex path `P_3` (`edges = {{0, 1}, {1, 2}}`). -/
def pathGraph3 : UniformHypergraph 2 (Fin 3) where
  edges := {({0, 1} : Finset (Fin 3)), {1, 2}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> decide

private lemma pathGraph3_connected : pathGraph3.toHypergraph.IsConnected := by
  refine ⟨⟨0, pathGraph3.toHypergraph_vertexSet ▸ Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
  have he01 : (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ∈ pathGraph3.toHypergraph.edgeSet :=
    coe_mem_toHypergraph_edgeSet.mpr (by simp [pathGraph3])
  have he12 : (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) ∈ pathGraph3.toHypergraph.edgeSet :=
    coe_mem_toHypergraph_edgeSet.mpr (by simp [pathGraph3])
  have hr01 : pathGraph3.toHypergraph.VertReachable 0 1 :=
    Hypergraph.VertReachable.of_mem_edgeSet he01 (by simp) (by simp)
  have hr12 : pathGraph3.toHypergraph.VertReachable 1 2 :=
    Hypergraph.VertReachable.of_mem_edgeSet he12 (by simp) (by simp)
  fin_cases u <;> fin_cases v
  · exact Hypergraph.VertReachable.refl (pathGraph3.toHypergraph_vertexSet ▸ Set.mem_univ 0)
  · exact hr01
  · exact hr01.trans hr12
  · exact hr01.symm
  · exact Hypergraph.VertReachable.refl (pathGraph3.toHypergraph_vertexSet ▸ Set.mem_univ 1)
  · exact hr12
  · exact (hr01.trans hr12).symm
  · exact hr12.symm
  · exact Hypergraph.VertReachable.refl (pathGraph3.toHypergraph_vertexSet ▸ Set.mem_univ 2)

/-- Exact evaluation witness for Proposition `finite:prop` + Theorem `main:thm` + `k = 2`
Chebyshev bound: `P_3` is connected and non-regular with `Δ = 2`, and `d_crit(P_3) = 1 / 2`. -/
theorem pathGraph3_criticalEdgeDensity_eq :
    pathGraph3.toHypergraph.IsConnected ∧
      pathGraph3.maxDegree = 2 ∧
      (¬ ∀ v : Fin 3, pathGraph3.degree v = pathGraph3.maxDegree) ∧
      criticalEdgeDensity pathGraph3 = 1 / 2 := by
  have hdeg0 : pathGraph3.degree 0 = 1 := by rw [degree_def, incEdges_def]; decide
  have hdeg1 : pathGraph3.degree 1 = 2 := by rw [degree_def, incEdges_def]; decide
  have hdeg2 : pathGraph3.degree 2 = 1 := by rw [degree_def, incEdges_def]; decide
  have hΔ : pathGraph3.maxDegree = 2 := le_antisymm
    (pathGraph3.maxDegree_le_of_forall_degree_le fun v ↦ by
      fin_cases v <;> simp [hdeg0, hdeg1, hdeg2])
    (hdeg1.symm.trans_le (pathGraph3.degree_le_maxDegree 1))
  have hnr : ¬ ∀ v : Fin 3, pathGraph3.degree v = pathGraph3.maxDegree := fun h ↦ by
    have := h 0; rw [hdeg0, hΔ] at this; cases this
  have hlb := criticalEdgeDensity_ge_one_sub_inv_maxDegree pathGraph3 (by omega)
    ⟨{0, 1}, by simp [pathGraph3]⟩
  have hub := (criticalEdgeDensity_le_of_two_not_regular pathGraph3 pathGraph3_connected hnr).1
  rw [hΔ] at hlb hub
  rw [Fintype.card_fin] at hub
  have hcos : 4 * (Real.cos (Real.pi / (((3 : ℕ) : ℝ) + 1))) ^ 2 = 2 := by
    rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num, Real.cos_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hcos] at hub
  norm_num at hlb hub
  exact ⟨pathGraph3_connected, hΔ, hnr, le_antisymm hub hlb⟩

/-- Connected non-regular `3`-uniform hypergraph on `Fin 4` with edges `{0, 1, 2}` and `{0, 1, 3}`,
satisfying `Δ = 2 > 1 = Δ₀`. -/
def nonReg3Graph : UniformHypergraph 3 (Fin 4) where
  edges := {({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> decide

/-- Joint non-vacuity witness on a genuine connected non-regular `3`-graph (`nonReg3Graph`) where
all hypotheses of Theorem `main:thm`, `criticalEdgeDensity_le_of_algB`, and Proposition
`finite:prop` hold simultaneously and `maxDisjointDegree < maxDegree`. -/
theorem nonReg3Graph_joint_witness :
    nonReg3Graph.toHypergraph.IsConnected ∧
      (¬ ∀ v : Fin 4, nonReg3Graph.degree v = nonReg3Graph.maxDegree) ∧
      nonReg3Graph.maxDegree = 2 ∧
      maxDisjointDegree nonReg3Graph = 1 ∧
      (1 : ℝ) / 2 ≤ criticalEdgeDensity nonReg3Graph ∧
      criticalEdgeDensity nonReg3Graph ≤
        1 - 1 / (algAConst 3 (maxDisjointDegree nonReg3Graph) * (nonReg3Graph.maxDegree : ℝ)) ∧
      criticalEdgeDensity nonReg3Graph ≤
        1 - 1 / (algBConst 3 (Fintype.card (Fin 4)) * ((nonReg3Graph.maxDegree : ℝ) - 1)) := by
  have hconn : nonReg3Graph.toHypergraph.IsConnected := by
    refine ⟨⟨0, nonReg3Graph.toHypergraph_vertexSet ▸ Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
    have he1 : (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∈ nonReg3Graph.toHypergraph.edgeSet :=
      coe_mem_toHypergraph_edgeSet.mpr (by simp [nonReg3Graph])
    have he2 : (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) ∈ nonReg3Graph.toHypergraph.edgeSet :=
      coe_mem_toHypergraph_edgeSet.mpr (by simp [nonReg3Graph])
    have hr01 : nonReg3Graph.toHypergraph.VertReachable 0 1 :=
      Hypergraph.VertReachable.of_mem_edgeSet he1 (by simp) (by simp)
    have hr02 : nonReg3Graph.toHypergraph.VertReachable 0 2 :=
      Hypergraph.VertReachable.of_mem_edgeSet he1 (by simp) (by simp)
    have hr03 : nonReg3Graph.toHypergraph.VertReachable 0 3 :=
      Hypergraph.VertReachable.of_mem_edgeSet he2 (by simp) (by simp)
    have hr0 : ∀ w : Fin 4, nonReg3Graph.toHypergraph.VertReachable 0 w := fun w ↦ by
      fin_cases w
      · exact Hypergraph.VertReachable.refl
          (nonReg3Graph.toHypergraph_vertexSet ▸ Set.mem_univ 0)
      · exact hr01
      · exact hr02
      · exact hr03
    exact (hr0 u).symm.trans (hr0 v)
  have hdeg0 : nonReg3Graph.degree 0 = 2 := by rw [degree_def, incEdges_def]; decide
  have hdeg1 : nonReg3Graph.degree 1 = 2 := by rw [degree_def, incEdges_def]; decide
  have hdeg2 : nonReg3Graph.degree 2 = 1 := by rw [degree_def, incEdges_def]; decide
  have hdeg3 : nonReg3Graph.degree 3 = 1 := by rw [degree_def, incEdges_def]; decide
  have hΔ : nonReg3Graph.maxDegree = 2 := le_antisymm
    (nonReg3Graph.maxDegree_le_of_forall_degree_le fun v ↦ by
      fin_cases v <;> simp [hdeg0, hdeg1, hdeg2, hdeg3])
    (hdeg0 ▸ nonReg3Graph.degree_le_maxDegree 0)
  have hnr : ¬ ∀ v : Fin 4, nonReg3Graph.degree v = nonReg3Graph.maxDegree := fun h ↦ by
    have := h 2; rw [hdeg2, hΔ] at this; cases this
  have hΔ₀ : maxDisjointDegree nonReg3Graph = 1 := by
    apply le_antisymm
    · rw [maxDisjointDegree_def]; refine max'_le _ _ _ fun d hd ↦ ?_
      rcases mem_image.mp hd with ⟨v, _, rfl⟩
      by_contra hlt; push Not at hlt
      obtain ⟨B, hBlink, hBdisj⟩ := (le_disjointDegree_iff_exists_fin (by omega)).mp hlt
      have h0 := mem_link_iff.mp (hBlink 0)
      have h1 := mem_link_iff.mp (hBlink 1)
      have hnondisj : ∀ e₁ e₂ : Finset (Fin 4),
          e₁ ∈ nonReg3Graph.edges → e₂ ∈ nonReg3Graph.edges →
            ¬ Disjoint (e₁.erase v) (e₂.erase v) := by
        fin_cases v <;> decide
      have he0 : B 0 = (insert v (B 0)).erase v := (erase_insert h0.1).symm
      have he1 : B 1 = (insert v (B 1)).erase v := (erase_insert h1.1).symm
      exact hnondisj _ _ h0.2 h1.2 (he0 ▸ he1 ▸ hBdisj (by decide : (0 : Fin 2) ≠ 1))
    · have h01 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
      exact ((le_disjointDegree_iff_exists_fin (by omega)).mpr
        ⟨fun _ ↦ {1, 2}, fun _ ↦ mem_link_iff.mpr ⟨h01, by simp [nonReg3Graph]⟩,
          fun a b h ↦ absurd (Subsingleton.elim a b) h⟩).trans
        (disjointDegree_le_maxDisjointDegree nonReg3Graph 0)
  have hm := main_theorem (by omega : 2 ≤ 3) nonReg3Graph
  have hlb := criticalEdgeDensity_ge_one_sub_inv_maxDegree nonReg3Graph (by omega)
    ⟨{0, 1, 2}, by simp [nonReg3Graph]⟩
  rw [hΔ] at hlb; norm_num at hlb
  exact ⟨hconn, hnr, hΔ, hΔ₀, hlb, hm.1, hm.2.1 hconn hnr⟩

/-- Joint non-vacuity witness for Theorem `complete:thm` at `K_5^{(3)}` (`k = 3, l = 2`):
`Δ = 6` and `5 / 6 ≤ d_crit(K_5^{(3)}) ≤ 17 / 18`. -/
theorem complete5_3_joint_witness :
    let _ : Nonempty (Fin 5) := ⟨0⟩
    let H := TauCeti.UniformHypergraph.complete 3 (Fin 5)
    H.maxDegree = 6 ∧
      (5 : ℝ) / 6 ≤ criticalEdgeDensity H ∧ criticalEdgeDensity H ≤ 17 / 18 := by
  let _ : Nonempty (Fin 5) := ⟨0⟩
  have hdeg : (TauCeti.UniformHypergraph.complete 3 (Fin 5)).maxDegree = 6 := by
    have h := complete_maxDegree (k := 3) (l := 2) (by omega)
    change (TauCeti.UniformHypergraph.complete 3 (Fin 5)).maxDegree =
      (3 + 2 - 1).choose (3 - 1) at h
    exact h.trans (by decide)
  have hbd := complete_criticalEdgeDensity_bounds (k := 3) (l := 2) (by omega) (by omega)
  dsimp only at hbd
  change 1 - 1 / ((TauCeti.UniformHypergraph.complete 3 (Fin 5)).maxDegree : ℝ) ≤ _ ∧
    _ ≤ 1 - 1 / (((2 : ℝ) + 1) * ((TauCeti.UniformHypergraph.complete 3 (Fin 5)).maxDegree : ℝ))
      at hbd
  rw [hdeg] at hbd
  norm_num at hbd
  exact ⟨hdeg, hbd⟩

end JointNonVacuityAndFigures

/-! ### Compiling genuine-carrier counterexamples for source discrepancies -/

section SourceErrataCounterexamples

/-- Concrete `P_3`-free `2`-blow-up of `P_3` with blow-up density `1 / 2`: edges over `{0, 1}`
require fiber `0` at vertex `1`, whereas edges over `{1, 2}` require fiber `1` at vertex `1`. -/
def pathGraph3BlowUp : UniformHypergraph 2 (Σ _ : Fin 3, Fin 2) where
  edges :=
    { ({(⟨0, 0⟩ : Σ _ : Fin 3, Fin 2), ⟨1, 0⟩} : Finset (Σ _ : Fin 3, Fin 2)),
      {⟨0, 1⟩, ⟨1, 0⟩},
      {⟨1, 1⟩, ⟨2, 0⟩},
      {⟨1, 1⟩, ⟨2, 1⟩} }
  edge_card f hf := by
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide

/-- Verification that `pathGraph3BlowUp` is a `P_3`-free `2`-blow-up of `P_3` with blow-up
density `1 / 2`. -/
theorem pathGraph3BlowUp_spec :
    IsBlowUp pathGraph3 (fun _ ↦ Fin 2) pathGraph3BlowUp ∧
      ¬ HasTransversal pathGraph3 (fun _ ↦ Fin 2) pathGraph3BlowUp ∧
      blowUpDensity pathGraph3 (fun _ ↦ Fin 2) pathGraph3BlowUp = 1 / 2 := by
  have hG : IsBlowUp pathGraph3 (fun _ ↦ Fin 2) pathGraph3BlowUp := by
    rw [isBlowUp_iff]; intro f hf; rw [mem_completeBlowUp_edges_iff]
    simp only [pathGraph3BlowUp, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, by decide⟩
  have h01_rule : ∀ a b : Fin 2,
      ({(⟨0, a⟩ : Σ _ : Fin 3, Fin 2), ⟨1, b⟩} : Finset _) ∈ pathGraph3BlowUp.edges → b = 0 := by
    decide
  have h12_rule : ∀ b c : Fin 2,
      ({(⟨1, b⟩ : Σ _ : Fin 3, Fin 2), ⟨2, c⟩} : Finset _) ∈ pathGraph3BlowUp.edges → b = 1 := by
    decide
  have hfree : ¬ HasTransversal pathGraph3 (fun _ ↦ Fin 2) pathGraph3BlowUp := fun htr ↦ by
    obtain ⟨s, hs⟩ := (hasTransversal_iff_exists_section hG).mp htr
    have h01 := hs {0, 1} (by simp [pathGraph3])
    have h12 := hs {1, 2} (by simp [pathGraph3])
    have himg01 : ({0, 1} : Finset (Fin 3)).image (fun v ↦ (⟨v, s v⟩ : Σ _ : Fin 3, Fin 2)) =
        {⟨0, s 0⟩, ⟨1, s 1⟩} := by ext x; simp
    have himg12 : ({1, 2} : Finset (Fin 3)).image (fun v ↦ (⟨v, s v⟩ : Σ _ : Fin 3, Fin 2)) =
        {⟨1, s 1⟩, ⟨2, s 2⟩} := by ext x; simp
    rw [himg01] at h01; rw [himg12] at h12
    have h0 := h01_rule (s 0) (s 1) h01
    have h1 := h12_rule (s 1) (s 2) h12
    rw [h0] at h1; cases h1
  have hne : pathGraph3.edges.Nonempty := ⟨{0, 1}, by simp [pathGraph3]⟩
  have he_dens : ∀ e ∈ pathGraph3.edges,
      edgeDensityAt pathGraph3 (fun _ ↦ Fin 2) pathGraph3BlowUp e = 1 / 2 := fun e he ↦ by
    rw [edgeDensityAt_eq]
    have hprod : (∏ v ∈ e, (Fintype.card (Fin 2) : ℝ)) = 4 := by
      simp only [pathGraph3, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> norm_num [Finset.prod_pair]
    have hcnt : (pathGraph3BlowUp.edges.filter (·.image Sigma.fst = e)).card = 2 := by
      simp only [pathGraph3, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> decide
    rw [hcnt, hprod]; norm_num
  have hdens : blowUpDensity pathGraph3 (fun _ ↦ Fin 2) pathGraph3BlowUp = 1 / 2 := by
    rw [blowUpDensity_eq_min' hne]
    exact le_antisymm ((inf'_le _ hne.choose_spec).trans (he_dens _ hne.choose_spec).le)
      (le_inf' hne _ fun e he ↦ (he_dens e he).ge)
  exact ⟨hG, hfree, hdens⟩

private lemma min'_univ_sdiff_zero :
    ∀ h : (Finset.univ \ ({0} : Finset (Fin 3))).Nonempty,
      (Finset.univ \ ({0} : Finset (Fin 3))).min' h = 1 := by
  decide

/-- **Erratum (`arxiv.tex` L274 & L368)**: on the connected non-regular `P_3`-free `2`-blow-up
`pathGraph3BlowUp` of density `1 / 2`, input `z = ![0, 1]` hits a fall (`r_2 ≠ 1`) at step `2` in
both Algorithm (A) and Algorithm (B), showing `P_1 ≠ P_2 ∪ r_2` while
`P_1 = (P_2 ∪ r_2) \ {w_{z_2}^{i_2}}`. -/
theorem erratum_reverse_reconstruction_counterexample :
    let z : Fin 2 → Fin 2 := ![0, 1]
    let T₀ := SkeletonTree.ofConnected pathGraph3 pathGraph3_criticalEdgeDensity_eq.1
    let R_A := ({(⟨0, 0⟩ : Σ _ : Fin 3, Fin 2), ⟨1, 1⟩} : Finset (Σ _ : Fin 3, Fin 2))
    (algARun pathGraph3 pathGraph3BlowUp 2 z).2 1 = some R_A ∧
      (algARun pathGraph3 pathGraph3BlowUp 1 (Fin.init z)).1.P ≠
        (algARun pathGraph3 pathGraph3BlowUp 2 z).1.P ∪ R_A ∧
      (algARun pathGraph3 pathGraph3BlowUp 1 (Fin.init z)).1.P =
        ((algARun pathGraph3 pathGraph3BlowUp 2 z).1.P ∪ R_A).erase
          ⟨(algARun pathGraph3 pathGraph3BlowUp 1 (Fin.init z)).1.i, z 1⟩ ∧
      ∃ R_B, (algBRun pathGraph3 T₀ pathGraph3BlowUp z).2 1 = some R_B ∧
        (algBRun pathGraph3 T₀ pathGraph3BlowUp (Fin.init z)).1 ≠
          (algBRun pathGraph3 T₀ pathGraph3BlowUp z).1 ∪ R_B ∧
        (algBRun pathGraph3 T₀ pathGraph3BlowUp (Fin.init z)).1 =
          ((algBRun pathGraph3 T₀ pathGraph3BlowUp z).1 ∪ R_B).erase
            ⟨(algBState pathGraph3 T₀ pathGraph3BlowUp z 1).2.minLeaf, z 1⟩ := by
  classical
  let z : Fin 2 → Fin 2 := ![0, 1]
  let T₀ := SkeletonTree.ofConnected pathGraph3 pathGraph3_criticalEdgeDensity_eq.1
  let R_A := ({(⟨0, 0⟩ : Σ _ : Fin 3, Fin 2), ⟨1, 1⟩} : Finset (Σ _ : Fin 3, Fin 2))
  obtain ⟨hG, hfree, -⟩ := pathGraph3BlowUp_spec
  have hpt1 : IsPartialTransversal pathGraph3 pathGraph3BlowUp {⟨0, 0⟩} := by
    refine isPartialTransversal_iff.mpr ⟨fun v ↦ by fin_cases v <;> decide, fun e he hsub ↦ ?_⟩
    exfalso
    simp only [pathGraph3, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> exact absurd hsub (by decide)
  have hnotA2 : ¬ IsPartialTransversal pathGraph3 pathGraph3BlowUp
      (insert (⟨1, 1⟩ : Σ _ : Fin 3, Fin 2) {⟨0, 0⟩}) := by
    rw [isPartialTransversal_iff]; intro ⟨_, hEdges⟩
    have h01 := hEdges {0, 1} (by simp [pathGraph3]) (by decide)
    revert h01; decide
  have hz0 : Fin.init (Fin.init z) = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  have hA1 : (algARun pathGraph3 pathGraph3BlowUp 1 (Fin.init z)).1 = ⟨{⟨0, 0⟩}, 1⟩ := by
    rw [algARun_succ, hz0, algARun_zero]
    dsimp only
    have hinit0 : (algAInit (Fin 3) 2).i = 0 := by rw [algAInit_def]; decide
    have hinitP : (algAInit (Fin 3) 2).P = ∅ := by rw [algAInit_def]
    have hz00 : Fin.init z 0 = 0 := by decide
    have hP0 : insert ⟨(algAInit (Fin 3) 2).i, Fin.init z 0⟩
        (algAInit (Fin 3) 2).P = {⟨0, 0⟩} := by
      rw [hinit0, hinitP, hz00]; rfl
    have hinvA0 := algARun_invariant (by omega : 1 ≤ 2) hG hfree 0 Fin.elim0
    rw [algARun_zero] at hinvA0
    have hspecA1 := algAStep_spec hG hfree hinvA0.1 hinvA0.2.1 (Fin.init z 0)
    have hst1 := algAStep_none_of_isPartialTransversal (hP0 ▸ hpt1)
    have hrep1 := hspecA1.2.2.1
    rw [hst1.2, algAReplayStep_none, hinitP, hinit0, Finset.image_empty,
      show insert (0 : Fin 3) ∅ = ({0} : Finset (Fin 3)) from rfl] at hrep1
    have hmin : (Finset.univ \ ({0} : Finset (Fin 3))).Nonempty := by decide
    have hi_val : (if h : (Finset.univ \ ({0} : Finset (Fin 3))).Nonempty then
        (Finset.univ \ ({0} : Finset (Fin 3))).min' h else (0 : Fin 3)) = 1 := by
      rw [dite_eq_left_of_eq_true (eq_true hmin), min'_univ_sdiff_zero]
    have hi1 : (algAStep pathGraph3 pathGraph3BlowUp (algAInit (Fin 3) 2)
        (Fin.init z 0)).1.i = 1 := by
      have := (congrArg Prod.snd hrep1).symm
      simpa [hi_val] using this
    change (algAStep pathGraph3 pathGraph3BlowUp (algAInit (Fin 3) 2) (Fin.init z 0)).1 =
      ⟨{⟨0, 0⟩}, 1⟩
    exact AlgAState.ext (hst1.1.trans hP0) hi1
  have hinvA1 := algARun_invariant (by omega : 1 ≤ 2) hG hfree 1 (Fin.init z)
  have hspecA2 := algAStep_spec hG hfree hinvA1.1 hinvA1.2.1 (z 1)
  have hnotA2' : ¬ IsPartialTransversal pathGraph3 pathGraph3BlowUp
      (insert ⟨(algARun pathGraph3 pathGraph3BlowUp 1 (Fin.init z)).1.i, z 1⟩
        (algARun pathGraph3 pathGraph3BlowUp 1 (Fin.init z)).1.P) := by
    rw [hA1]; simpa [z] using hnotA2
  have hneA2 := algAStep_ne_none_of_not_isPartialTransversal hinvA1.1 hinvA1.2.1 hnotA2'
  obtain ⟨R', hR'⟩ := Option.ne_none_iff_exists'.mp hneA2
  have hrecA2 : (algARun pathGraph3 pathGraph3BlowUp 2 z).2 1 = some R' := by
    rw [algARun_succ]; dsimp only
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]; exact hR'
  have hP2A : (algARun pathGraph3 pathGraph3BlowUp 2 z).1.P =
      (algAStep pathGraph3 pathGraph3BlowUp
        (algARun pathGraph3 pathGraph3BlowUp 1 (Fin.init z)).1 (z 1)).1.P := by
    rw [algARun_succ]; rfl
  obtain ⟨_, hRs, _, _, hRfilt, _, hbackA, _⟩ := hspecA2.2.2.2.2 R' hR'
  have hbackA' : (algARun pathGraph3 pathGraph3BlowUp 1 (Fin.init z)).1.P =
      ((algARun pathGraph3 pathGraph3BlowUp 2 z).1.P ∪ R').erase
        ⟨(algARun pathGraph3 pathGraph3BlowUp 1 (Fin.init z)).1.i, z 1⟩ := by
    simpa [hP2A] using hbackA
  have hR'eq : R' = R_A := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · by_cases hx1 : x.1 = 1
      · have hm := (hA1 ▸ hRfilt) ▸ Finset.mem_filter.mpr ⟨hx, hx1⟩
        rw [Finset.mem_singleton.mp hm]; simp [R_A, z]
      · have hne : x ≠ ⟨(algARun pathGraph3 pathGraph3BlowUp 1 (Fin.init z)).1.i, z 1⟩ := by
          intro hEq; apply hx1; rw [hEq, hA1]
        have hxP : x ∈ (algARun pathGraph3 pathGraph3BlowUp 1 (Fin.init z)).1.P := by
          rw [hbackA']; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _ hx⟩
        rw [hA1, Finset.mem_singleton] at hxP; rw [hxP]; simp [R_A]
    · have hc := (mem_uniformCompleteBlowUp_edges_iff.mp (Finset.mem_sdiff.mp hRs).1).1
      rw [hc]; decide
  have hAne : (algARun pathGraph3 pathGraph3BlowUp 1 (Fin.init z)).1.P ≠
      (algARun pathGraph3 pathGraph3BlowUp 2 z).1.P ∪ R_A := fun hEq ↦ by
    have hm : (⟨1, 1⟩ : Σ _ : Fin 3, Fin 2) ∈
        (algARun pathGraph3 pathGraph3BlowUp 1 (Fin.init z)).1.P := by
      rw [hEq]; exact Finset.mem_union_right _ (by simp [R_A])
    rw [hA1] at hm; simp at hm
  -- Algorithm (B) counterexample on the same blow-up and input
  have hT₀_verts : T₀.verts = Finset.univ := SkeletonTree.ofConnected_verts _ _
  have h0_leaf : (0 : Fin 3) ∈ T₀.leaves := by
    have h0v : (0 : Fin 3) ∈ T₀.verts := hT₀_verts ▸ Finset.mem_univ 0
    have h1v : (1 : Fin 3) ∈ T₀.verts := hT₀_verts ▸ Finset.mem_univ 1
    have hconn01 : ∃ w : T₀.verts, T₀.graph.Adj ⟨0, h0v⟩ w := by
      obtain ⟨w⟩ := T₀.isTree.connected ⟨0, h0v⟩ ⟨1, h1v⟩
      exact ⟨w.snd, w.adj_snd (SimpleGraph.Walk.not_nil_of_ne
        (by intro hEq; cases congrArg Subtype.val hEq))⟩
    have hnbr : T₀.graph.neighborSet ⟨0, h0v⟩ = {⟨1, h1v⟩} := by
      ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]; constructor
      · intro hadj
        have hadj' := skeletonGraph_adj.mp (T₀.le_primal hadj)
        rcases hadj'.2 with ⟨e, he, h0e, hwe⟩
        simp only [pathGraph3, mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · have hw1 : w.1 = 1 := by
            simp only [mem_insert, mem_singleton] at hwe
            exact hwe.resolve_left (by simpa [eq_comm] using hadj'.1)
          exact Subtype.ext hw1
        · exfalso; simp at h0e
      · rintro rfl
        obtain ⟨w, hw⟩ := hconn01
        have hadj' := skeletonGraph_adj.mp (T₀.le_primal hw)
        rcases hadj'.2 with ⟨e, he, h0e, hwe⟩
        simp only [pathGraph3, mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · have hw1 : w.1 = 1 := by
            simp only [mem_insert, mem_singleton] at hwe
            exact hwe.resolve_left (by simpa [eq_comm] using hadj'.1)
          exact (Subtype.ext hw1 : w = ⟨1, h1v⟩) ▸ hw
        · exfalso; simp at h0e
    exact SkeletonTree.mem_leaves_iff.mpr ⟨h0v, by rw [hnbr, Set.ncard_singleton]⟩
  have hT₀_min : T₀.minLeaf = 0 := by
    apply Fin.ext; apply Nat.le_zero.mp
    rw [SkeletonTree.minLeaf_def]; exact Finset.min'_le T₀.leaves 0 h0_leaf
  have htop : ∀ v : Fin 3, v ≤ 2 := fun v ↦ Fin.le_def.mpr (Nat.le_of_lt_succ v.isLt)
  have hB_spec1 := algBState_succ_spec (by omega : 1 ≤ 2) hT₀_verts hG hfree htop (Fin.init z)
    (by omega : 0 < 1)
  have hB1_none : algBRecords pathGraph3 T₀ pathGraph3BlowUp (Fin.init z) ⟨0, by omega⟩ = none := by
    by_contra hne
    obtain ⟨R₀, hR₀⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨_, _, _, _, _, _, hRcard, _, _, _, hsub, _⟩ := hB_spec1.2.2 R₀ hR₀
    rw [algBState_zero] at hsub
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    dsimp only at hcard_le
    rw [hRcard, Finset.card_empty] at hcard_le
    omega
  have hB1_state_eq : algBState pathGraph3 T₀ pathGraph3BlowUp (Fin.init z) 1 =
      algBState pathGraph3 T₀ pathGraph3BlowUp z 1 := by
    have hinit : Fin.init z ⟨0, by omega⟩ = z ⟨0, by omega⟩ := rfl
    rw [algBState_succ_of_lt pathGraph3 T₀ pathGraph3BlowUp (Fin.init z) (by omega : 0 < 1),
      algBState_succ_of_lt pathGraph3 T₀ pathGraph3BlowUp z (by omega : 0 < 2),
      algBState_zero, algBState_zero, hinit]
  obtain ⟨_, hB1P, hB1T, _⟩ := hB_spec1.2.1 hB1_none
  rw [algBState_zero, hT₀_min] at hB1P hB1T
  have hB1P' : (algBState pathGraph3 T₀ pathGraph3BlowUp z 1).1 = {⟨0, 0⟩} := by
    have hz00 : Fin.init z 0 = 0 := by decide
    rw [← hB1_state_eq, hB1P, show (⟨0, by omega⟩ : Fin 1) = 0 from rfl, hz00]; rfl
  have hT₁_eq : (algBState pathGraph3 T₀ pathGraph3BlowUp z 1).2 = T₀.eraseLeaf 0 := by
    rw [← hB1_state_eq, hB1T]
  have hT₀_card : #T₀.verts = 3 := by rw [hT₀_verts]; decide
  have hT₁_verts : (algBState pathGraph3 T₀ pathGraph3BlowUp z 1).2.verts = {1, 2} := by
    rw [hT₁_eq, T₀.eraseLeaf_verts_of_mem_leaves (by omega) h0_leaf, hT₀_verts]; decide
  have hT₁_card : #(algBState pathGraph3 T₀ pathGraph3BlowUp z 1).2.verts = 2 := by
    rw [hT₁_verts]; decide
  have h1_leaf : (1 : Fin 3) ∈ (algBState pathGraph3 T₀ pathGraph3BlowUp z 1).2.leaves := by
    obtain ⟨u, hu, v, hv, huv⟩ :=
      (algBState pathGraph3 T₀ pathGraph3BlowUp z 1).2.exists_ne_mem_leaves_of_two_le_card
        (by omega)
    have hu_mem := (algBState pathGraph3 T₀ pathGraph3BlowUp z 1).2.leaves_subset_verts hu
    have hv_mem := (algBState pathGraph3 T₀ pathGraph3BlowUp z 1).2.leaves_subset_verts hv
    rw [hT₁_verts] at hu_mem hv_mem
    simp only [mem_insert, mem_singleton] at hu_mem hv_mem
    rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl <;>
      first | exact absurd rfl huv | exact hu | exact hv
  have hB1_min : (algBState pathGraph3 T₀ pathGraph3BlowUp z 1).2.minLeaf = 1 := by
    apply le_antisymm
    · rw [SkeletonTree.minLeaf_def]; exact Finset.min'_le _ 1 h1_leaf
    · have hm := (algBState pathGraph3 T₀ pathGraph3BlowUp z 1).2.minLeaf_mem_verts
      rw [hT₁_verts, mem_insert, mem_singleton] at hm
      rcases hm with h | h <;> simp [h]
  have hB_spec2 := algBState_succ_spec (by omega : 1 ≤ 2) hT₀_verts hG hfree htop z
    (by omega : 1 < 2)
  have hB_inv2 := algBState_invariant (by omega : 1 ≤ 2) hT₀_verts hG hfree htop z 2 le_rfl
  have hB2_ne : algBRecords pathGraph3 T₀ pathGraph3BlowUp z ⟨1, by omega⟩ ≠ none := fun hn ↦ by
    obtain ⟨_, hP2, _, _⟩ := hB_spec2.2.1 hn
    rw [hB1P', hB1_min] at hP2
    exact hnotA2 (by simpa [z, hP2] using hB_inv2.1)
  obtain ⟨R_B, hR_B⟩ := Option.ne_none_iff_exists'.mp hB2_ne
  obtain ⟨_, _, _, _, _, _, _, _, _, hxz, hsub, hnextP, _, _⟩ := hB_spec2.2.2 R_B hR_B
  have hrecB1 : (algBRun pathGraph3 T₀ pathGraph3BlowUp z).2 1 = some R_B := by
    simpa [algBRun_def] using hR_B
  have hP1B_eq : (algBRun pathGraph3 T₀ pathGraph3BlowUp (Fin.init z)).1 =
      (algBState pathGraph3 T₀ pathGraph3BlowUp z 1).1 := by
    rw [algBRun_def, hB1_state_eq]
  have hP2B_eq : (algBRun pathGraph3 T₀ pathGraph3BlowUp z).1 =
      (algBState pathGraph3 T₀ pathGraph3BlowUp z 2).1 := by
    rw [algBRun_def]
  have hxz_not : (⟨(algBState pathGraph3 T₀ pathGraph3BlowUp z 1).2.minLeaf, z 1⟩ :
      Σ _ : Fin 3, Fin 2) ∉ (algBState pathGraph3 T₀ pathGraph3BlowUp z 1).1 := by
    rw [hB1P', hB1_min]; decide
  have hunionB : (algBState pathGraph3 T₀ pathGraph3BlowUp z 2).1 ∪ R_B =
      insert ⟨(algBState pathGraph3 T₀ pathGraph3BlowUp z 1).2.minLeaf, z 1⟩
        (algBState pathGraph3 T₀ pathGraph3BlowUp z 1).1 := by
    rw [hnextP, Finset.sdiff_union_of_subset hsub]; rfl
  have hBne : (algBRun pathGraph3 T₀ pathGraph3BlowUp (Fin.init z)).1 ≠
      (algBRun pathGraph3 T₀ pathGraph3BlowUp z).1 ∪ R_B := fun hEq ↦ by
    apply hxz_not
    rw [← hP1B_eq, hEq, hP2B_eq]
    exact Finset.mem_union_right _ hxz
  have hBback : (algBRun pathGraph3 T₀ pathGraph3BlowUp (Fin.init z)).1 =
      ((algBRun pathGraph3 T₀ pathGraph3BlowUp z).1 ∪ R_B).erase
        ⟨(algBState pathGraph3 T₀ pathGraph3BlowUp z 1).2.minLeaf, z 1⟩ := by
    rw [hP1B_eq, hP2B_eq, hunionB, Finset.erase_insert hxz_not]
  rw [hR'eq] at hrecA2 hbackA'
  exact ⟨hrecA2, hAne, hbackA', R_B, hrecB1, hBne, hBback⟩

/-- **Erratum (`arxiv.tex` L176 & L179)**: boundary failures to height `-1` in the closing
extensions of Lemma `full:lem` when `(m - 1) ∣ h` (witnessed at `m = 2, h = 2, l = 1`) and
when `m = 1, h = 1` (witnessed at `m = 1, h = 1, s = 1, d = 2, l = 1`). -/
theorem erratum_full_lemma_extension_counterexamples :
    let m : ℕ := 2
    let h : ℕ := 2
    let l : ℕ := 1
    let j : ℕ := h / (m - 1)
    let seq := ([1, -(m : ℤ), 1, -(m : ℤ), 1] : List ℤ)
    (m ≤ h ∧ 1 ≤ l ∧ l ≤ h ∧
      (l : ℤ) + (seq.take 4).sum = -1 ∧ j = 2) ∧
      (1 ≤ (1 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ 2 ≤ max (2 : ℕ) 1 ∧ ((1 : ℤ) - 2 = -1 ∧
        (1 : ℤ) + (-1) + (-1) = -1)) := by
  decide

/-- **Erratum (`arxiv.tex` L198)**: at `h = 1, m = 2` (satisfying `1 ≤ h, m`), the polynomial in
Lemma `bound2:lem` equals the constant `1`, which has no roots in `ℂ`. -/
theorem erratum_bound2_no_root_of_lt :
    genDyckCharPoly 2 (1 + 1) = 1 ∧
      ∀ z : ℂ, ((genDyckCharPoly 2 (1 + 1)).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  have h1 : genDyckCharPoly 2 (1 + 1) = 1 := genDyckCharPoly_eq_one_of_le le_rfl
  refine ⟨h1, fun z hz ↦ ?_⟩
  rw [h1, Polynomial.map_one, Polynomial.eval_one] at hz
  exact one_ne_zero hz

end SourceErrataCounterexamples

end Papers.arxiv_2108_13709
