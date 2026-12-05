module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04412.CylinderOperators
public import Papers.arxiv_2101_04412.FiberWeylBridge
public import Papers.arxiv_2101_04412.QuantumConfinement

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Quantum Confinement on the Compactified $\alpha$-Grushin Cylinder $\widetilde{M}_\alpha$

This module formalizes the operator-closure, deficiency-index, and quantum-confinement
classification results for the compactified $\alpha$-Grushin cylinder
$\widetilde{M}_\alpha = \mathbb{R}^+ \times S^1$ from Section 3 (`The compactification of M_α`,
`Quantum_confinement.tex:386-412`) and the comparison with the $\alpha$-Grushin plane $M_\alpha$
(`Quantum_confinement.tex:416, 426`) of Eugenio Pozzoli, *Quantum confinement in $\alpha$-Grushin
planes* (`arXiv:2101.04412v1`), proved under standard Lean axioms.

## Main results

* `Papers.«arxiv-2101.04412».closure_algDirectSumOp_eq_directSumOp`,
  `Papers.«arxiv-2101.04412».closure_cylAlgDirectSumOp_eq_cylDirectSumClosureOp`,
  `Papers.«arxiv-2101.04412».closure_cylAlgDirectSumOp_eq_closure_cylSchrodingerOp`, and
  `Papers.«arxiv-2101.04412».closure_cylSchrodingerOp_eq_cylDirectSumClosureOp`:
  $\overline{\widetilde{C_\alpha}} = \overline{\widetilde{A_\alpha}} = \widetilde{B_\alpha} =
  \bigoplus_{k \in \mathbb{Z}} \overline{\widetilde{A_\alpha(k)}}$ (`Quantum_confinement.tex:386,
  392`).
* **Lemma 1** (`Quantum_confinement.tex:393-395`):
  `Papers.«arxiv-2101.04412».lemma_1_cylDeficiencyIndexPlus`,
  `Papers.«arxiv-2101.04412».lemma_1_cylDeficiencyIndexMinus`,
  `Papers.«arxiv-2101.04412».hilbertDeficiencyIndexPlus_cylSchrodingerOp`,
  `Papers.«arxiv-2101.04412».hilbertDeficiencyIndexMinus_cylSchrodingerOp`,
  `Papers.«arxiv-2101.04412».hilbertDeficiencyIndexPlus_cylLaplaceBeltramiOp`,
  `Papers.«arxiv-2101.04412».hilbertDeficiencyIndexMinus_cylLaplaceBeltramiOp`, and the
  componentwise essential self-adjointness characterizations.
* **Theorem 3** (`Quantum_confinement.tex:403-410`):
  `Papers.«arxiv-2101.04412».theorem_3_cylQuantumConfinement_schrodinger`,
  `Papers.«arxiv-2101.04412».theorem_3_cylQuantumConfinement_laplaceBeltrami`,
  `Papers.«arxiv-2101.04412».theorem_3_cylQuantumConfinement_algDirectSum`,
  `Papers.«arxiv-2101.04412».isSelfAdjoint_cylDirectSumClosureOp_iff_mem`,
  `Papers.«arxiv-2101.04412».theorem_3_cylQuantumConfinement`,
  `Papers.«arxiv-2101.04412».theorem_3_cylQuantumConfinement_manifold`, and
  `Papers.«arxiv-2101.04412».plane_vs_cylinder_confinement_difference`:
  $\widetilde{A_\alpha}$ and $\widetilde{\Delta_\alpha}$ are essentially self-adjoint if and only
  if $\alpha \in (-\infty, -3] \cup [1, \infty)$, differing from $M_\alpha$ on $(-3, -1)$.
* Concrete witnesses for $\alpha \in \{1, 0, -1, -2, -3\}$ and domain/Hilbert-space non-vacuity.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Cardinal ContDiff Distributions InnerProductSpace LinearPMap Topology

noncomputable section

namespace Papers.arxiv_2101_04412

/-! ### 1. Operator Closures: $\overline{\widetilde{C_\alpha}} = \overline{\widetilde{A_\alpha}} =
\widetilde{B_\alpha}$ -/

/-- General closure identity for algebraic direct sums of closable operators on `lp G 2`:
`(algDirectSumOp T).closure = directSumOp (fun k ↦ (T k).closure)`. -/
theorem closure_algDirectSumOp_eq_directSumOp {ι : Type*} {G : ι → Type*}
    [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)]
    {T : ∀ k : ι, G k →ₗ.[ℂ] G k} (hT : ∀ k : ι, (T k).IsClosable) :
    (algDirectSumOp T).closure = directSumOp (fun k ↦ (T k).closure) := by
  classical
  let B := directSumOp (fun k ↦ (T k).closure)
  have hB_closed : B.IsClosed := isClosed_directSumOp fun k ↦ (hT k).closure_isClosed
  have hAB : algDirectSumOp T ≤ B :=
    algDirectSumOp_le_directSumOp fun k ↦ LinearPMap.le_closure (T k)
  have hC_closable : (algDirectSumOp T).IsClosable :=
    LinearPMap.isClosable_iff_exists_closed_extension.mpr ⟨B, hB_closed, hAB⟩
  have hle : (algDirectSumOp T).closure ≤ B := by
    rw [← hB_closed.closure_eq]
    exact hB_closed.isClosable.closure_mono hAB
  have hge : B ≤ (algDirectSumOp T).closure := by
    refine LinearPMap.le_of_le_graph ?_
    rintro ⟨u0, v0⟩ huv
    obtain ⟨u, rfl, rfl⟩ := (LinearPMap.mem_graph_iff B).mp huv
    rw [← SetLike.mem_coe, ← hC_closable.graph_closure_eq_closure_graph,
      Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    have hu_hasSum : HasSum (fun k : ι ↦ lp.single 2 k ((u : lp G 2) k)) (u : lp G 2) :=
      lp.hasSum_single (by norm_num) (u : lp G 2)
    have hv_hasSum : HasSum (fun k : ι ↦ lp.single 2 k ((B u : lp G 2) k)) (B u) :=
      lp.hasSum_single (by norm_num) (B u)
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hu_hasSum hv_hasSum
    obtain ⟨F₁, hF₁⟩ := hu_hasSum (ε / 2) (by positivity)
    obtain ⟨F₂, hF₂⟩ := hv_hasSum (ε / 2) (by positivity)
    let F : Finset ι := F₁ ∪ F₂
    have huF : dist (∑ k ∈ F, lp.single 2 k ((u : lp G 2) k)) (u : lp G 2) < ε / 2 :=
      hF₁ F Finset.subset_union_left
    have hvF : dist (∑ k ∈ F, lp.single 2 k ((B u : lp G 2) k)) (B u) < ε / 2 :=
      hF₂ F Finset.subset_union_right
    let δ : ℝ := ε / (2 * ((F.card : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have happrox : ∀ k : ι, ∃ xk : (T k).domain,
        dist ((xk : G k), T k xk) ((u : lp G 2) k, (B u : lp G 2) k) < δ := by
      intro k
      have hk_dom : (u : lp G 2) k ∈ (T k).closure.domain :=
        ((mem_directSumOp_domain_iff _ (u : lp G 2)).mp u.2).1 k
      have hk_mem : ((u : lp G 2) k, (B u : lp G 2) k) ∈ (T k).closure.graph := by
        refine (LinearPMap.mem_graph_iff (T k).closure).mpr ⟨⟨(u : lp G 2) k, hk_dom⟩, rfl, ?_⟩
        exact (directSumOp_apply_coord (fun k ↦ (T k).closure) u k).symm
      rw [← (hT k).graph_closure_eq_closure_graph, ← SetLike.mem_coe,
        Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hk_mem
      obtain ⟨p, hp_mem, hp_dist⟩ := hk_mem δ hδ
      obtain ⟨xk, hx1, hx2⟩ := (LinearPMap.mem_graph_iff (T k)).mp hp_mem
      refine ⟨xk, ?_⟩
      rwa [hx1, hx2, dist_comm]
    choose x hx using happrox
    let w : lp G 2 := ∑ k ∈ F, lp.single 2 k (x k : G k)
    have hw_mem : w ∈ (algDirectSumOp T).domain :=
      Submodule.sum_mem _ fun k _ ↦ single_mem_algDirectSumOp_domain T k (x k)
    let wsub : (algDirectSumOp T).domain := ⟨w, hw_mem⟩
    have hw_eq : wsub = ∑ k ∈ F, (⟨lp.single 2 k (x k : G k),
        single_mem_algDirectSumOp_domain T k (x k)⟩ : (algDirectSumOp T).domain) :=
      Subtype.ext (by rw [Submodule.coe_sum])
    have hCw : algDirectSumOp T wsub = ∑ k ∈ F, lp.single 2 k (T k (x k)) := by
      rw [hw_eq]
      change (algDirectSumOp T).toFun _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ algDirectSumOp_single T k (x k)
    refine ⟨(w, algDirectSumOp T wsub),
      (LinearPMap.mem_graph_iff (algDirectSumOp T)).mpr ⟨wsub, rfl, rfl⟩, ?_⟩
    have h2pos : (0 : ENNReal) < 2 := by norm_num
    have hsum_single_1 :
        dist w (∑ k ∈ F, lp.single 2 k ((u : lp G 2) k)) < ε / 2 := by
      rw [dist_eq_norm, show w - ∑ k ∈ F, lp.single 2 k ((u : lp G 2) k) =
          ∑ k ∈ F, lp.single 2 k ((x k : G k) - (u : lp G 2) k) from by
        simp only [w, ← Finset.sum_sub_distrib, lp.single_sub]]
      calc
        ‖∑ k ∈ F, lp.single 2 k ((x k : G k) - (u : lp G 2) k)‖
            ≤ ∑ k ∈ F, ‖lp.single 2 k ((x k : G k) - (u : lp G 2) k)‖ := norm_sum_le _ _
        _ = ∑ k ∈ F, dist (x k : G k) ((u : lp G 2) k) := Finset.sum_congr rfl fun k _ ↦ by
            rw [lp.norm_single h2pos, dist_eq_norm]
        _ ≤ ∑ _k ∈ F, δ := Finset.sum_le_sum fun k _ ↦ by
            have hd := (Prod.dist_eq.trans_lt (hx k))
            exact (max_lt_iff.mp hd).1.le
        _ = (F.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ε / 2 := by
            dsimp only [δ]
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    have hsum_single_2 :
        dist (algDirectSumOp T wsub) (∑ k ∈ F, lp.single 2 k ((B u : lp G 2) k)) < ε / 2 := by
      rw [hCw, dist_eq_norm, show (∑ k ∈ F, lp.single 2 k (T k (x k))) -
          ∑ k ∈ F, lp.single 2 k ((B u : lp G 2) k) =
          ∑ k ∈ F, lp.single 2 k (T k (x k) - (B u : lp G 2) k) from by
        simp only [← Finset.sum_sub_distrib, lp.single_sub]]
      calc
        ‖∑ k ∈ F, lp.single 2 k (T k (x k) - (B u : lp G 2) k)‖
            ≤ ∑ k ∈ F, ‖lp.single 2 k (T k (x k) - (B u : lp G 2) k)‖ := norm_sum_le _ _
        _ = ∑ k ∈ F, dist (T k (x k)) ((B u : lp G 2) k) := Finset.sum_congr rfl fun k _ ↦ by
            rw [lp.norm_single h2pos, dist_eq_norm]
        _ ≤ ∑ _k ∈ F, δ := Finset.sum_le_sum fun k _ ↦ by
            have hd := (Prod.dist_eq.trans_lt (hx k))
            exact (max_lt_iff.mp hd).2.le
        _ = (F.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ε / 2 := by
            dsimp only [δ]
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · calc
        dist (u : lp G 2) w = dist w (u : lp G 2) := dist_comm _ _
        _ ≤ dist w (∑ k ∈ F, lp.single 2 k ((u : lp G 2) k)) +
            dist (∑ k ∈ F, lp.single 2 k ((u : lp G 2) k)) (u : lp G 2) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hsum_single_1 huF
        _ = ε := add_halves ε
    · calc
        dist (B u) (algDirectSumOp T wsub) = dist (algDirectSumOp T wsub) (B u) := dist_comm _ _
        _ ≤ dist (algDirectSumOp T wsub) (∑ k ∈ F, lp.single 2 k ((B u : lp G 2) k)) +
            dist (∑ k ∈ F, lp.single 2 k ((B u : lp G 2) k)) (B u) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hsum_single_2 hvF
        _ = ε := add_halves ε
  exact le_antisymm hle hge

/-- Closure of the algebraic direct sum equals the full $\ell^2$-direct sum of closures:
$\overline{\widetilde{C_\alpha}} = \widetilde{B_\alpha}$ (`Quantum_confinement.tex:386-392`). -/
theorem closure_cylAlgDirectSumOp_eq_cylDirectSumClosureOp (α : ℝ) :
    (cylAlgDirectSumOp α).closure = cylDirectSumClosureOp α := by
  rw [cylAlgDirectSumOp_def, cylDirectSumClosureOp_def]
  exact closure_algDirectSumOp_eq_directSumOp (isClosable_cylFiberOp α)

/-- Equality of closures $\overline{\widetilde{C_\alpha}} = \overline{\widetilde{A_\alpha}}$ on
`CylDirectSumL2` (`Quantum_confinement.tex:392`). -/
theorem closure_cylAlgDirectSumOp_eq_closure_cylSchrodingerOp (α : ℝ) :
    (cylAlgDirectSumOp α).closure = (cylSchrodingerOp α).closure := by
  have h1 : (cylAlgDirectSumOp α).closure ≤ (cylSchrodingerOp α).closure :=
    (isClosable_cylSchrodingerOp α).closure_mono (cylAlgDirectSumOp_le_cylSchrodingerOp α)
  have h2 : (cylSchrodingerOp α).closure ≤ (cylAlgDirectSumOp α).closure := by
    rw [closure_cylAlgDirectSumOp_eq_cylDirectSumClosureOp α,
      ← (isClosed_cylDirectSumClosureOp α).closure_eq]
    exact (isClosed_cylDirectSumClosureOp α).isClosable.closure_mono
      (cylSchrodingerOp_le_cylDirectSumClosureOp α)
  exact le_antisymm h1 h2

/-- Equality of closures $\overline{\widetilde{A_\alpha}} = \widetilde{B_\alpha}$ on
`CylDirectSumL2` (`Quantum_confinement.tex:386-392`). -/
theorem closure_cylSchrodingerOp_eq_cylDirectSumClosureOp (α : ℝ) :
    (cylSchrodingerOp α).closure = cylDirectSumClosureOp α :=
  (closure_cylAlgDirectSumOp_eq_closure_cylSchrodingerOp α).symm.trans
    (closure_cylAlgDirectSumOp_eq_cylDirectSumClosureOp α)

/-- Essential self-adjointness of $\widetilde{A_\alpha}$ is equivalent to essential
self-adjointness of the finitely-supported algebraic direct sum $\widetilde{C_\alpha}$. -/
theorem isEssentiallySelfAdjoint_cylSchrodingerOp_iff_algDirectSum (α : ℝ) :
    (cylSchrodingerOp α).IsEssentiallySelfAdjoint ↔
      (cylAlgDirectSumOp α).IsEssentiallySelfAdjoint := by
  have hcl : (cylAlgDirectSumOp α).IsClosable :=
    (isClosable_cylSchrodingerOp α).leIsClosable (cylAlgDirectSumOp_le_cylSchrodingerOp α)
  simp only [LinearPMap.isEssentiallySelfAdjoint_def, dense_cylSchrodingerOp_domain α,
    dense_cylAlgDirectSumOp_domain α, isClosable_cylSchrodingerOp α, hcl,
    closure_cylAlgDirectSumOp_eq_closure_cylSchrodingerOp α, true_and]

/-- Essential self-adjointness of $\widetilde{A_\alpha}$ is equivalent to self-adjointness of
$\widetilde{B_\alpha}$. -/
theorem isEssentiallySelfAdjoint_cylSchrodingerOp_iff_isSelfAdjoint_directSumClosure (α : ℝ) :
    (cylSchrodingerOp α).IsEssentiallySelfAdjoint ↔ IsSelfAdjoint (cylDirectSumClosureOp α) := by
  rw [LinearPMap.isEssentiallySelfAdjoint_def, closure_cylSchrodingerOp_eq_cylDirectSumClosureOp α]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨dense_cylSchrodingerOp_domain α, isClosable_cylSchrodingerOp α, h⟩⟩

/-! ### 2. Specialized Lemma 1 (`Quantum_confinement.tex:393-395`) -/

/-- **Lemma 1** (`Quantum_confinement.tex:393-395`), positive deficiency index:
$n_+(\widetilde{C_\alpha}) = \sum_{k \in \mathbb{Z}} n_+(\widetilde{A_\alpha(k)})$. -/
theorem lemma_1_cylDeficiencyIndexPlus (α : ℝ) :
    hilbertDeficiencyIndexPlus (cylAlgDirectSumOp α) =
      Cardinal.sum (fun k : ℤ ↦ hilbertDeficiencyIndexPlus (cylFiberOp α k)) := by
  rw [cylAlgDirectSumOp_def]
  exact hilbertDeficiencyIndexPlus_algDirectSumOp (dense_cylFiberOp_domain α)

/-- **Lemma 1** (`Quantum_confinement.tex:393-395`), negative deficiency index:
$n_-(\widetilde{C_\alpha}) = \sum_{k \in \mathbb{Z}} n_-(\widetilde{A_\alpha(k)})$. -/
theorem lemma_1_cylDeficiencyIndexMinus (α : ℝ) :
    hilbertDeficiencyIndexMinus (cylAlgDirectSumOp α) =
      Cardinal.sum (fun k : ℤ ↦ hilbertDeficiencyIndexMinus (cylFiberOp α k)) := by
  rw [cylAlgDirectSumOp_def]
  exact hilbertDeficiencyIndexMinus_algDirectSumOp (dense_cylFiberOp_domain α)

/-- Positive deficiency index of $\widetilde{A_\alpha}$ equals the cardinal sum of fiber
deficiency indices $\sum_{k \in \mathbb{Z}} n_+(\widetilde{A_\alpha(k)})$. -/
theorem hilbertDeficiencyIndexPlus_cylSchrodingerOp (α : ℝ) :
    hilbertDeficiencyIndexPlus (cylSchrodingerOp α) =
      Cardinal.sum (fun k : ℤ ↦ hilbertDeficiencyIndexPlus (cylFiberOp α k)) := by
  have hC_cl : (cylAlgDirectSumOp α).IsClosable :=
    (isClosable_cylSchrodingerOp α).leIsClosable (cylAlgDirectSumOp_le_cylSchrodingerOp α)
  rw [← hilbertDeficiencyIndexPlus_closure (isClosable_cylSchrodingerOp α)
      (dense_cylSchrodingerOp_domain α),
    ← closure_cylAlgDirectSumOp_eq_closure_cylSchrodingerOp α,
    hilbertDeficiencyIndexPlus_closure hC_cl (dense_cylAlgDirectSumOp_domain α),
    lemma_1_cylDeficiencyIndexPlus α]

/-- Negative deficiency index of $\widetilde{A_\alpha}$ equals the cardinal sum of fiber
deficiency indices $\sum_{k \in \mathbb{Z}} n_-(\widetilde{A_\alpha(k)})$. -/
theorem hilbertDeficiencyIndexMinus_cylSchrodingerOp (α : ℝ) :
    hilbertDeficiencyIndexMinus (cylSchrodingerOp α) =
      Cardinal.sum (fun k : ℤ ↦ hilbertDeficiencyIndexMinus (cylFiberOp α k)) := by
  have hC_cl : (cylAlgDirectSumOp α).IsClosable :=
    (isClosable_cylSchrodingerOp α).leIsClosable (cylAlgDirectSumOp_le_cylSchrodingerOp α)
  rw [← hilbertDeficiencyIndexMinus_closure (isClosable_cylSchrodingerOp α)
      (dense_cylSchrodingerOp_domain α),
    ← closure_cylAlgDirectSumOp_eq_closure_cylSchrodingerOp α,
    hilbertDeficiencyIndexMinus_closure hC_cl (dense_cylAlgDirectSumOp_domain α),
    lemma_1_cylDeficiencyIndexMinus α]

/-- Positive deficiency index of the cylindrical Laplace–Beltrami operator
$\widetilde{\Delta_\alpha}$ equals $\sum_{k \in \mathbb{Z}} n_+(\widetilde{A_\alpha(k)})$. -/
theorem hilbertDeficiencyIndexPlus_cylLaplaceBeltramiOp (α : ℝ) :
    hilbertDeficiencyIndexPlus (cylLaplaceBeltramiOp α) =
      Cardinal.sum (fun k : ℤ ↦ hilbertDeficiencyIndexPlus (cylFiberOp α k)) := by
  rw [← hilbertDeficiencyIndexPlus_cylSchrodingerOp α, cylSchrodingerOp_def,
    hilbertDeficiencyIndexPlus_unitaryConj (cylTotalEquiv α) (dense_cylLaplaceBeltramiOp_domain α)]

/-- Negative deficiency index of the cylindrical Laplace–Beltrami operator
$\widetilde{\Delta_\alpha}$ equals $\sum_{k \in \mathbb{Z}} n_-(\widetilde{A_\alpha(k)})$. -/
theorem hilbertDeficiencyIndexMinus_cylLaplaceBeltramiOp (α : ℝ) :
    hilbertDeficiencyIndexMinus (cylLaplaceBeltramiOp α) =
      Cardinal.sum (fun k : ℤ ↦ hilbertDeficiencyIndexMinus (cylFiberOp α k)) := by
  rw [← hilbertDeficiencyIndexMinus_cylSchrodingerOp α, cylSchrodingerOp_def,
    hilbertDeficiencyIndexMinus_unitaryConj (cylTotalEquiv α) (dense_cylLaplaceBeltramiOp_domain α)]

private lemma isEssentiallySelfAdjoint_iff_hilbertDeficiency_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) :
    T.IsEssentiallySelfAdjoint ↔
      hilbertDeficiencyIndexPlus T = 0 ∧ hilbertDeficiencyIndexMinus T = 0 := by
  have hc : T.IsClosable := hsym.isClosable hd
  rw [LinearPMap.isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hd hsym,
    ← hc.isSelfAdjoint_closure_iff_isSelfAdjoint_adjoint hd,
    LinearPMap.isSelfAdjoint_iff_deficiency_eq_bot (LinearPMap.dense_closure_domain hd)
      hsym.closure hc.closure_isClosed,
    LinearPMap.deficiencyPlus_def, LinearPMap.deficiencyMinus_def,
    deficiencySubspace_closure hc hd I, deficiencySubspace_closure hc hd (-I),
    ← LinearPMap.deficiencyPlus_def, ← LinearPMap.deficiencyMinus_def,
    hilbertDeficiencyIndexPlus_eq_zero_iff hd, hilbertDeficiencyIndexMinus_eq_zero_iff hd]

private lemma cardinal_sum_eq_zero_iff.{u} {ι : Type u} (f : ι → Cardinal.{u}) :
    Cardinal.sum f = 0 ↔ ∀ i : ι, f i = 0 := by
  constructor
  · intro h i
    exact le_antisymm ((Cardinal.le_sum f i).trans h.le) zero_le
  · intro h
    rw [show f = fun _ ↦ 0 from funext h, Cardinal.sum_const]; simp

/-- $\widetilde{C_\alpha}$ is essentially self-adjoint if and only if every fiber operator
$\widetilde{A_\alpha(k)}$ ($k \in \mathbb{Z}$) is essentially self-adjoint. -/
theorem isEssentiallySelfAdjoint_cylAlgDirectSumOp_iff_forall (α : ℝ) :
    (cylAlgDirectSumOp α).IsEssentiallySelfAdjoint ↔
      ∀ k : ℤ, (cylFiberOp α k).IsEssentiallySelfAdjoint := by
  rw [isEssentiallySelfAdjoint_iff_hilbertDeficiency_eq_zero
      (dense_cylAlgDirectSumOp_domain α) (isFormalAdjoint_cylAlgDirectSumOp α),
    lemma_1_cylDeficiencyIndexPlus α, lemma_1_cylDeficiencyIndexMinus α,
    cardinal_sum_eq_zero_iff, cardinal_sum_eq_zero_iff, ← forall_and]
  refine forall_congr' fun k ↦ ?_
  exact (isEssentiallySelfAdjoint_iff_hilbertDeficiency_eq_zero
    (dense_cylFiberOp_domain α k) (isFormalAdjoint_cylFiberOp α k)).symm

/-- $\widetilde{A_\alpha}$ is essentially self-adjoint if and only if every fiber operator
$\widetilde{A_\alpha(k)}$ ($k \in \mathbb{Z}$) is essentially self-adjoint. -/
theorem isEssentiallySelfAdjoint_cylSchrodingerOp_iff_forall (α : ℝ) :
    (cylSchrodingerOp α).IsEssentiallySelfAdjoint ↔
      ∀ k : ℤ, (cylFiberOp α k).IsEssentiallySelfAdjoint :=
  (isEssentiallySelfAdjoint_cylSchrodingerOp_iff_algDirectSum α).trans
    (isEssentiallySelfAdjoint_cylAlgDirectSumOp_iff_forall α)

/-- $\widetilde{\Delta_\alpha}$ on $L^2(\widetilde{M}_\alpha)$ is essentially self-adjoint if and
only if every fiber operator $\widetilde{A_\alpha(k)}$ ($k \in \mathbb{Z}$) is essentially
self-adjoint. -/
theorem isEssentiallySelfAdjoint_cylLaplaceBeltramiOp_iff_forall (α : ℝ) :
    (cylLaplaceBeltramiOp α).IsEssentiallySelfAdjoint ↔
      ∀ k : ℤ, (cylFiberOp α k).IsEssentiallySelfAdjoint :=
  (isEssentiallySelfAdjoint_cylLaplaceBeltramiOp_iff α).trans
    (isEssentiallySelfAdjoint_cylSchrodingerOp_iff_forall α)

/-! ### 3. Theorem 3 (`Quantum_confinement.tex:403-410`) and Comparison with
$M_\alpha$ -/

/-- **Theorem 3 (Schrödinger representation)** (`Quantum_confinement.tex:403-404`):
$\widetilde{A_\alpha}$ is essentially self-adjoint if and only if
$\alpha \in (-\infty, -3] \cup [1, \infty)$. -/
theorem theorem_3_cylQuantumConfinement_schrodinger (α : ℝ) :
    (cylSchrodingerOp α).IsEssentiallySelfAdjoint ↔ α ∈ Iic (-3) ∪ Ici 1 := by
  rw [isEssentiallySelfAdjoint_cylSchrodingerOp_iff_forall]
  have heq : (∀ k : ℤ, (cylFiberOp α k).IsEssentiallySelfAdjoint) ↔
      (∀ k : ℤ, IsBothEndpointsLimitPoint α (k : ℝ)) :=
    forall_congr' fun k ↦ isEssentiallySelfAdjoint_grushinFiberOp_iff_isBothEndpointsLimitPoint α k
  exact heq.trans (forall_int_isBothEndpointsLimitPoint_iff α)

/-- **Theorem 3 (Riemannian manifold representation)**:
$\widetilde{\Delta_\alpha}$ on $L^2(\widetilde{M}_\alpha)$ is essentially self-adjoint if and only
if $\alpha \in (-\infty, -3] \cup [1, \infty)$. -/
theorem theorem_3_cylQuantumConfinement_laplaceBeltrami (α : ℝ) :
    (cylLaplaceBeltramiOp α).IsEssentiallySelfAdjoint ↔ α ∈ Iic (-3) ∪ Ici 1 :=
  (isEssentiallySelfAdjoint_cylLaplaceBeltramiOp_iff α).trans
    (theorem_3_cylQuantumConfinement_schrodinger α)

/-- **Theorem 3 (algebraic direct sum representation)**:
$\widetilde{C_\alpha}$ is essentially self-adjoint if and only if
$\alpha \in (-\infty, -3] \cup [1, \infty)$. -/
theorem theorem_3_cylQuantumConfinement_algDirectSum (α : ℝ) :
    (cylAlgDirectSumOp α).IsEssentiallySelfAdjoint ↔ α ∈ Iic (-3) ∪ Ici 1 :=
  (isEssentiallySelfAdjoint_cylSchrodingerOp_iff_algDirectSum α).symm.trans
    (theorem_3_cylQuantumConfinement_schrodinger α)

/-- Self-adjointness characterization for the closed direct sum operator $\widetilde{B_\alpha}$:
$\widetilde{B_\alpha}$ is self-adjoint if and only if $\alpha \in (-\infty, -3] \cup [1,
  \infty)$. -/
theorem isSelfAdjoint_cylDirectSumClosureOp_iff_mem (α : ℝ) :
    IsSelfAdjoint (cylDirectSumClosureOp α) ↔ α ∈ Iic (-3) ∪ Ici 1 :=
  (isEssentiallySelfAdjoint_cylSchrodingerOp_iff_isSelfAdjoint_directSumClosure α).symm.trans
    (theorem_3_cylQuantumConfinement_schrodinger α)

/-- When $\alpha \in (-1, 1)$, every discrete Fourier fiber operator $\widetilde{A_\alpha(k)}$
($k \in \mathbb{Z}$) fails to be essentially self-adjoint (`Quantum_confinement.tex:407`). -/
theorem not_isEssentiallySelfAdjoint_cylFiberOp_of_mem_Ioo_neg_one_one {α : ℝ}
    (hα : α ∈ Ioo (-1) 1) (k : ℤ) :
    ¬ (cylFiberOp α k).IsEssentiallySelfAdjoint :=
  not_isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_one_one hα (k : ℝ)

/-- When $\alpha \in (-3, -1]$, the unique discrete Fourier mode $k \in \mathbb{Z}$ for which
$\widetilde{A_\alpha(k)}$ fails to be essentially self-adjoint is the $0^{\text{th}}$ Fourier
component $k = 0$ (`Quantum_confinement.tex:408`). -/
theorem setOf_not_isEssentiallySelfAdjoint_cylFiberOp_of_mem_Ioc_neg_three_neg_one {α : ℝ}
    (hα : α ∈ Ioc (-3) (-1)) :
    {k : ℤ | ¬ (cylFiberOp α k).IsEssentiallySelfAdjoint} = {0} := by
  have heq : {k : ℤ | ¬ (cylFiberOp α k).IsEssentiallySelfAdjoint} =
      {k : ℤ | ¬ IsBothEndpointsLimitPoint α (k : ℝ)} := by
    ext k
    change ¬ (cylFiberOp α k).IsEssentiallySelfAdjoint ↔ ¬ IsBothEndpointsLimitPoint α (k : ℝ)
    rw [isEssentiallySelfAdjoint_grushinFiberOp_iff_isBothEndpointsLimitPoint α (k : ℝ)]
  exact heq.trans (setOf_int_not_isBothEndpointsLimitPoint_of_mem_Ioc_neg_three_neg_one hα)

/-- **Theorem 3** (`Quantum_confinement.tex:403-410`): full characterization of
quantum confinement on $\widetilde{M}_\alpha$ in terms of $\widetilde{A_\alpha}$ and the fiber
operators $\widetilde{A_\alpha(k)}$. -/
theorem theorem_3_cylQuantumConfinement (α : ℝ) :
    ((cylSchrodingerOp α).IsEssentiallySelfAdjoint ↔ α ∈ Iic (-3) ∪ Ici 1) ∧
    (α ∈ Ioo (-1) 1 → ∀ k : ℤ, ¬ (cylFiberOp α k).IsEssentiallySelfAdjoint) ∧
    (α ∈ Ioc (-3) (-1) → {k : ℤ | ¬ (cylFiberOp α k).IsEssentiallySelfAdjoint} = {0}) :=
  ⟨theorem_3_cylQuantumConfinement_schrodinger α,
   fun hα ↦ not_isEssentiallySelfAdjoint_cylFiberOp_of_mem_Ioo_neg_one_one hα,
   fun hα ↦ setOf_not_isEssentiallySelfAdjoint_cylFiberOp_of_mem_Ioc_neg_three_neg_one hα⟩

/-- **Theorem 3 (manifold version)**: full characterization of quantum confinement
on $\widetilde{M}_\alpha$ stated directly for $\widetilde{\Delta_\alpha}$ on
$L^2(\widetilde{M}_\alpha)$. -/
theorem theorem_3_cylQuantumConfinement_manifold (α : ℝ) :
    ((cylLaplaceBeltramiOp α).IsEssentiallySelfAdjoint ↔ α ∈ Iic (-3) ∪ Ici 1) ∧
    (α ∈ Ioo (-1) 1 → ∀ k : ℤ, ¬ (cylFiberOp α k).IsEssentiallySelfAdjoint) ∧
    (α ∈ Ioc (-3) (-1) → {k : ℤ | ¬ (cylFiberOp α k).IsEssentiallySelfAdjoint} = {0}) :=
  ⟨theorem_3_cylQuantumConfinement_laplaceBeltrami α,
   fun hα ↦ not_isEssentiallySelfAdjoint_cylFiberOp_of_mem_Ioo_neg_one_one hα,
   fun hα ↦ setOf_not_isEssentiallySelfAdjoint_cylFiberOp_of_mem_Ioc_neg_three_neg_one hα⟩

/-- **Comparison between $M_\alpha$ and $\widetilde{M}_\alpha$** (`Quantum_confinement.tex:416,
426`): for every $\alpha \in (-3, -1)$, quantum confinement holds on the $\alpha$-Grushin plane
$M_\alpha$ ($A_\alpha$ and $\Delta_\alpha$ are essentially self-adjoint because $\{0\}$ has
Lebesgue measure zero), whereas quantum confinement fails on the compactified cylinder
$\widetilde{M}_\alpha$ ($\widetilde{A_\alpha}$ and $\widetilde{\Delta_\alpha}$ are not essentially
self-adjoint because the $0^{\text{th}}$ Fourier mode $k = 0$ has positive mass). -/
theorem plane_vs_cylinder_confinement_difference {α : ℝ} (hα : α ∈ Ioo (-3) (-1)) :
    (grushinSchrodingerOp α).IsEssentiallySelfAdjoint ∧
    (grushinLaplaceBeltramiOp α).IsEssentiallySelfAdjoint ∧
    ¬ (cylSchrodingerOp α).IsEssentiallySelfAdjoint ∧
    ¬ (cylLaplaceBeltramiOp α).IsEssentiallySelfAdjoint := by
  have hmem_plane : α ∈ Iio (-1) ∪ Ici 1 := Or.inl hα.2
  have hnot_cyl : α ∉ Iic (-3) ∪ Ici 1 := by
    simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le]
    exact ⟨hα.1, hα.2.trans (by norm_num)⟩
  exact ⟨(theorem_4_quantumConfinement_schrodinger α).mpr hmem_plane,
    (theorem_4_quantumConfinement_laplaceBeltrami α).mpr hmem_plane,
    mt (theorem_3_cylQuantumConfinement_schrodinger α).mp hnot_cyl,
    mt (theorem_3_cylQuantumConfinement_laplaceBeltrami α).mp hnot_cyl⟩

/-! ### 4. Concrete Witnesses and Joint Non-Vacuity -/

/-- Witness in Regime 1 ($\alpha = 1$, standard Grushin cylinder): quantum confinement holds on
$\widetilde{M}_1$ and every fiber operator $\widetilde{A_1(k)}$ is essentially self-adjoint. -/
theorem witness_cyl_alpha_one :
    (cylSchrodingerOp 1).IsEssentiallySelfAdjoint ∧
    (cylLaplaceBeltramiOp 1).IsEssentiallySelfAdjoint ∧
    (cylAlgDirectSumOp 1).IsEssentiallySelfAdjoint ∧
    IsSelfAdjoint (cylDirectSumClosureOp 1) ∧
    ∀ k : ℤ, (cylFiberOp 1 k).IsEssentiallySelfAdjoint := by
  have hmem : (1 : ℝ) ∈ Iic (-3) ∪ Ici 1 := Or.inr le_rfl
  exact ⟨(theorem_3_cylQuantumConfinement_schrodinger 1).mpr hmem,
    (theorem_3_cylQuantumConfinement_laplaceBeltrami 1).mpr hmem,
    (theorem_3_cylQuantumConfinement_algDirectSum 1).mpr hmem,
    (isSelfAdjoint_cylDirectSumClosureOp_iff_mem 1).mpr hmem,
    fun k ↦ isEssentiallySelfAdjoint_grushinFiberOp_of_one_le le_rfl (k : ℝ)⟩

/-- Witness in Regime 2 ($\alpha = 0$, Euclidean cylinder): quantum confinement fails on
$\widetilde{M}_0$ and every discrete Fourier fiber operator $\widetilde{A_0(k)}$ fails essential
self-adjointness. -/
theorem witness_cyl_alpha_zero :
    ¬ (cylSchrodingerOp 0).IsEssentiallySelfAdjoint ∧
    ¬ (cylLaplaceBeltramiOp 0).IsEssentiallySelfAdjoint ∧
    ¬ (cylAlgDirectSumOp 0).IsEssentiallySelfAdjoint ∧
    ¬ IsSelfAdjoint (cylDirectSumClosureOp 0) ∧
    ∀ k : ℤ, ¬ (cylFiberOp 0 k).IsEssentiallySelfAdjoint := by
  have hnot : (0 : ℝ) ∉ Iic (-3) ∪ Ici 1 := by
    simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le]
    norm_num
  have hIoo : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  exact ⟨mt (theorem_3_cylQuantumConfinement_schrodinger 0).mp hnot,
    mt (theorem_3_cylQuantumConfinement_laplaceBeltrami 0).mp hnot,
    mt (theorem_3_cylQuantumConfinement_algDirectSum 0).mp hnot,
    mt (isSelfAdjoint_cylDirectSumClosureOp_iff_mem 0).mp hnot,
    not_isEssentiallySelfAdjoint_cylFiberOp_of_mem_Ioo_neg_one_one hIoo⟩

/-- Witness in Regime 3 ($\alpha = -1$, critical boundary on $\widetilde{M}_{-1}$): quantum
confinement fails solely due to the $0^{\text{th}}$ Fourier mode $k = 0$ (all $k \neq 0$ are
essentially self-adjoint). -/
theorem witness_cyl_alpha_neg_one :
    ¬ (cylSchrodingerOp (-1)).IsEssentiallySelfAdjoint ∧
    ¬ (cylLaplaceBeltramiOp (-1)).IsEssentiallySelfAdjoint ∧
    ¬ IsSelfAdjoint (cylDirectSumClosureOp (-1)) ∧
    {k : ℤ | ¬ (cylFiberOp (-1) k).IsEssentiallySelfAdjoint} = {0} ∧
    ¬ (cylFiberOp (-1) 0).IsEssentiallySelfAdjoint ∧
    (cylFiberOp (-1) 1).IsEssentiallySelfAdjoint := by
  have hnot : (-1 : ℝ) ∉ Iic (-3) ∪ Ici 1 := by
    simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le]
    norm_num
  have hIoc : (-1 : ℝ) ∈ Ioc (-3) (-1) := ⟨by norm_num, le_rfl⟩
  have hset := setOf_not_isEssentiallySelfAdjoint_cylFiberOp_of_mem_Ioc_neg_three_neg_one hIoc
  refine ⟨mt (theorem_3_cylQuantumConfinement_schrodinger (-1)).mp hnot,
    mt (theorem_3_cylQuantumConfinement_laplaceBeltrami (-1)).mp hnot,
    mt (isSelfAdjoint_cylDirectSumClosureOp_iff_mem (-1)).mp hnot, hset, ?_, ?_⟩
  · have h0 : (0 : ℤ) ∈ ({0} : Set ℤ) := rfl
    rw [← hset] at h0
    exact h0
  · by_contra h1
    have hmem : (1 : ℤ) ∈ ({0} : Set ℤ) := hset ▸ h1
    exact one_ne_zero hmem

/-- Witness in Regime 4 ($\alpha = -2$, plane-vs-cylinder divergence): quantum confinement holds on
$M_{-2}$ while failing on $\widetilde{M}_{-2}$ due solely to the $0^{\text{th}}$ Fourier mode
$k = 0$. -/
theorem witness_cyl_alpha_neg_two :
    (grushinSchrodingerOp (-2)).IsEssentiallySelfAdjoint ∧
    (grushinLaplaceBeltramiOp (-2)).IsEssentiallySelfAdjoint ∧
    ¬ (cylSchrodingerOp (-2)).IsEssentiallySelfAdjoint ∧
    ¬ (cylLaplaceBeltramiOp (-2)).IsEssentiallySelfAdjoint ∧
    ¬ IsSelfAdjoint (cylDirectSumClosureOp (-2)) ∧
    {k : ℤ | ¬ (cylFiberOp (-2) k).IsEssentiallySelfAdjoint} = {0} := by
  have hIoo : (-2 : ℝ) ∈ Ioo (-3) (-1) := by norm_num
  have hdiff := plane_vs_cylinder_confinement_difference hIoo
  have hIoc : (-2 : ℝ) ∈ Ioc (-3) (-1) := ⟨hIoo.1, hIoo.2.le⟩
  have hnot : (-2 : ℝ) ∉ Iic (-3) ∪ Ici 1 := by
    simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le]
    norm_num
  exact ⟨hdiff.1, hdiff.2.1, hdiff.2.2.1, hdiff.2.2.2,
    mt (isSelfAdjoint_cylDirectSumClosureOp_iff_mem (-2)).mp hnot,
    setOf_not_isEssentiallySelfAdjoint_cylFiberOp_of_mem_Ioc_neg_three_neg_one hIoc⟩

/-- Witness in Regime 5 ($\alpha = -3$, lower critical threshold): quantum confinement holds on
$\widetilde{M}_{-3}$ and every fiber operator $\widetilde{A_{-3}(k)}$ is essentially
self-adjoint. -/
theorem witness_cyl_alpha_neg_three :
    (cylSchrodingerOp (-3)).IsEssentiallySelfAdjoint ∧
    (cylLaplaceBeltramiOp (-3)).IsEssentiallySelfAdjoint ∧
    (cylAlgDirectSumOp (-3)).IsEssentiallySelfAdjoint ∧
    IsSelfAdjoint (cylDirectSumClosureOp (-3)) ∧
    ∀ k : ℤ, (cylFiberOp (-3) k).IsEssentiallySelfAdjoint := by
  have hmem : (-3 : ℝ) ∈ Iic (-3) ∪ Ici 1 := Or.inl le_rfl
  exact ⟨(theorem_3_cylQuantumConfinement_schrodinger (-3)).mpr hmem,
    (theorem_3_cylQuantumConfinement_laplaceBeltrami (-3)).mpr hmem,
    (theorem_3_cylQuantumConfinement_algDirectSum (-3)).mpr hmem,
    (isSelfAdjoint_cylDirectSumClosureOp_iff_mem (-3)).mpr hmem,
    fun k ↦ isEssentiallySelfAdjoint_grushinFiberOp_of_le_neg_three le_rfl (k : ℝ)⟩

private def cylPosRealBumpTest : 𝓓(grushinOpenPosReal, ℂ) :=
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  { toFun := fun x ↦ (b x : ℂ)
    contDiff' := Complex.ofRealCLM.contDiff.comp b.contDiff
    hasCompactSupport' := b.hasCompactSupport.comp_left Complex.ofReal_zero
    tsupport_subset' := by
      refine (tsupport_comp_subset Complex.ofReal_zero b).trans ?_
      rw [b.tsupport_eq]
      intro x hx
      change x ∈ grushinOpenPosReal
      rw [mem_grushinOpenPosReal_iff]
      have hx' : |x - 1| ≤ 1 / 2 := by
        simpa [b, Metric.mem_closedBall, Real.dist_eq] using hx
      linarith [(abs_le.mp hx').1] }

private lemma cylPosRealBumpTest_ne_zero : cylPosRealBumpTest ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h (1 : ℝ)
  have hb : (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (1 : ℝ)) 1 = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))
  have hval : cylPosRealBumpTest 1 = 1 := by
    change ((⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (1 : ℝ)) 1 : ℂ) = 1
    rw [hb, Complex.ofReal_one]
  rw [hval] at h1
  exact one_ne_zero h1

private def cylModeTestBump : CylTestFun :=
  cylModeTestFun cylPosRealBumpTest 0

private lemma cylModeTestBump_ne_zero : cylModeTestBump ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h ((1 : ℝ), (0 : AddCircle (2 * Real.pi)))
  have hb : (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (1 : ℝ)) 1 = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc : (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos _).ne'
  have hval : cylModeTestBump (1, (0 : AddCircle (2 * Real.pi))) =
      (((2 * Real.pi) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [cylModeTestBump, cylModeTestFun_apply]
    have hbump : cylPosRealBumpTest 1 = 1 := by
      change ((⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (1 : ℝ)) 1 : ℂ) = 1
      rw [hb, Complex.ofReal_one]
    have hf0 : fourier (T := 2 * Real.pi) 0 (0 : AddCircle (2 * Real.pi)) = 1 := by
      simp
    rw [hbump, hf0, mul_one, mul_one]
  rw [hval] at h1
  exact hc h1

/-- For every $\alpha \in \mathbb{R}$, the domain of $\widetilde{A_\alpha}$ contains a nonzero test
vector. -/
theorem exists_ne_zero_mem_cylSchrodingerOp_domain (α : ℝ) :
    ∃ u ∈ (cylSchrodingerOp α).domain, u ≠ 0 := by
  refine ⟨cylPartialFourierEquiv (cylFlatTestToLp cylModeTestBump),
    cylSchrodingerOp_domain_mem α cylModeTestBump, ?_⟩
  intro h
  have hflat : cylFlatTestToLp cylModeTestBump = 0 :=
    cylPartialFourierEquiv.injective (h.trans (map_zero _).symm)
  exact cylModeTestBump_ne_zero
    (injective_cylFlatTestToLp (hflat.trans cylFlatTestToLp.map_zero.symm))

/-- For every $\alpha \in \mathbb{R}$, the domain of the cylindrical Laplace–Beltrami operator
$\widetilde{\Delta_\alpha}$ on $L^2(\widetilde{M}_\alpha)$ contains a nonzero test function. -/
theorem exists_ne_zero_mem_cylLaplaceBeltramiOp_domain (α : ℝ) :
    ∃ u ∈ (cylLaplaceBeltramiOp α).domain, u ≠ 0 := by
  obtain ⟨v, hv_dom, hv_ne⟩ := exists_ne_zero_mem_cylSchrodingerOp_domain α
  refine ⟨(cylTotalEquiv α).symm v, ?_, ?_⟩
  · rw [cylSchrodingerOp_def] at hv_dom
    exact LinearPMap.mem_unitaryConj_domain_iff.mp hv_dom
  · intro h
    exact hv_ne ((cylTotalEquiv α).symm.injective (h.trans (map_zero _).symm))

/-- Joint non-vacuity of the cylindrical Grushin operator framework for every $\alpha \in
\mathbb{R}$: both $L^2(\widetilde{M}_\alpha)$ and $\ell^2(\mathbb{Z}; L^2(\mathbb{R}^+))$ are
nontrivial Hilbert spaces in which the domains of $\widetilde{\Delta_\alpha}$ and
$\widetilde{A_\alpha}$ are dense and contain nonzero test vectors. -/
theorem nonvacuity_cylOperators (α : ℝ) :
    Nonempty (Nontrivial (CylManifoldL2 α)) ∧
    Nonempty (Nontrivial CylDirectSumL2) ∧
    Dense ((cylLaplaceBeltramiOp α).domain : Set (CylManifoldL2 α)) ∧
    Dense ((cylSchrodingerOp α).domain : Set CylDirectSumL2) ∧
    (∃ u ∈ (cylLaplaceBeltramiOp α).domain, u ≠ 0) ∧
    (∃ u ∈ (cylSchrodingerOp α).domain, u ≠ 0) := by
  obtain ⟨uM, huM_dom, huM_ne⟩ := exists_ne_zero_mem_cylLaplaceBeltramiOp_domain α
  obtain ⟨uS, huS_dom, huS_ne⟩ := exists_ne_zero_mem_cylSchrodingerOp_domain α
  exact ⟨⟨⟨uM, 0, huM_ne⟩⟩, ⟨⟨uS, 0, huS_ne⟩⟩,
    dense_cylLaplaceBeltramiOp_domain α,
    dense_cylSchrodingerOp_domain α,
    ⟨uM, huM_dom, huM_ne⟩,
    ⟨uS, huS_dom, huS_ne⟩⟩

end Papers.arxiv_2101_04412
