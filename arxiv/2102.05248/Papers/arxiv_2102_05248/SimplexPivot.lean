module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemanshu Kaul, Adam Rumpf, "A linear input
   dependence model for interdependent networks", arXiv:2102.05248 (arXiv:2102.05248v2),
   https://arxiv.org/abs/2102.05248, DOI: https://doi.org/10.1016/j.ejor.2022.01.020. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05248.PivotRatio

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case 1 and Case 2 Change-of-Basis Pivot Constructions

Explicit pivot-direction constructions for Case 1 (intra-component cycles and partner-cycle
circulations) and Case 2 (inter-component perturbed system `D \tilde{x} = \tilde{b} + θ Δ\tilde{b}`)
from Hemanshu Kaul and Adam Rumpf, *A Linear Input Dependence Model for Interdependent Networks*,
`arXiv:2102.05248v2` (*European Journal of Operational Research* 302(2):781–797, 2022), formalized
under standard Lean axioms.

## Main declarations

- `LidNetwork.BasisPartition.exists_case1_arc_cycle_pivotDirection`,
  `LidNetwork.BasisPartition.exists_case1_slack_partner_pivotDirection`,
  `LidNetwork.BasisPartition.exists_case1_parent_partner_pivotDirection`,
  `LidNetwork.BasisPartition.exists_case1_child_partner_pivotDirection`.
- `LidNetwork.BasisPartition.pivotPerturbVec`,
  `LidNetwork.BasisPartition.literalPivotPerturbVec`,
  `LidNetwork.BasisPartition.pivotPerturbVec_inl_source_and_target`,
  `LidNetwork.BasisPartition.pivot_step_feasibility_and_linearity`.
- Counterexample: `exists_slack_pivot_literalPerturb_infeasible`.

## Source correspondence

- `sec_simplex.tex` (`\label{subsubsec:changeofbasis}`, lines 105–116, eq.
  `\ref{eqn:xtildeperturbed}`): Case 1 pivot constructions, `pivotPerturbVec`, and
  `pivot_step_feasibility_and_linearity`.

## Formalization notes

- `sec_simplex.tex`, lines 111–114 (`\label{eqn:xtildeperturbed}`): eq.
  `\ref{eqn:xtildeperturbed}` writes row `t` of the perturbed right-hand side as
  `b(t) - \hat{a}_{ij} θ`, and line 114 instructs replacing `\hat{a}_{ij}` with `-1` when a
  slack variable enters (`literalPivotPerturbVec`, giving `b(t) + θ` / `+1` at `t_in`), whereas
  increasing slack `s_{t_in}` by `θ` requires `b(t) - θ` (`-1` at `t_in`, i.e., replacing
  `\hat{a}_{ij}` with `+1`, implemented in `pivotPerturbVec`; literal `+1` refuted by
  `exists_slack_pivot_literalPerturb_infeasible`).
-/

public section

open Finset Matrix
open scoped BigOperators Matrix Graph

namespace Papers.arxiv_2102_05248

namespace LidNetwork

namespace BasisPartition

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I] {N : LidNetwork V E I}

/-! ### 1. Case 1: Intra-Component Cycle and Partner-Cycle Circulations -/

/-- Helper constructing the unit cycle circulation in `P.basicIndepArcs` balancing a single arc `e₀`
whose endpoints lie in the same forest component `C`. -/
private lemma incMatrix_add_walkFlow_eq_zero (P : N.BasisPartition)
    {e₀ : E} {u v : V} (hs : N.graph.src e₀ = v) (ht : N.graph.tgt e₀ = u)
    (w : (N.arcSubgraph P.basicIndepArcs).Walk u v) (c : ℝ)
    [DecidableEq E] [DecidablePred (· ∈ P.basicIndepArcs)] :
    N.incMatrix *ᵥ (fun e ↦
        (if e = e₀ then c else 0) +
          if he : e ∈ P.basicIndepArcs then c * N.walkFlow w ⟨e, he⟩ else 0) = 0 := by
  classical
  ext i
  have h1 : (N.incMatrix *ᵥ fun e ↦ if e = e₀ then c else 0) i =
      c * ((if v = i then 1 else 0) - (if u = i then 1 else 0)) := by
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, N.incMatrix_apply, hs, ht]
    ring
  have h2 : (N.incMatrix *ᵥ fun e ↦
        if he : e ∈ P.basicIndepArcs then c * N.walkFlow w ⟨e, he⟩ else 0) i =
      c * ((N.incMatrix.submatrix id (Subtype.val : P.basicIndepArcs → E)) *ᵥ N.walkFlow w) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ P.basicIndepArcs)]
    · rw [← Finset.sum_coe_sort P.basicIndepArcs]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [a.2, ↓reduceDIte]; ring
    · intro e _ he; simp [he]
  have hadd : (fun e ↦ (if e = e₀ then c else 0) +
        if he : e ∈ P.basicIndepArcs then c * N.walkFlow w ⟨e, he⟩ else 0) =
      (fun e ↦ if e = e₀ then c else 0) +
        (fun e ↦ if he : e ∈ P.basicIndepArcs then c * N.walkFlow w ⟨e, he⟩ else 0) := rfl
  rw [hadd, Matrix.mulVec_add, Pi.add_apply, h1, h2, N.incMatrix_submatrix_mulVec_walkFlow w i,
    Pi.zero_apply]
  ring

/-- Case 1 (same-component entering arc): when nonbasic arc `e_in` (`Sum.inl e_in ∉ P.B`) has both
endpoints in the same component `C` of forest `P.basicIndepArcs`, and is either independent or has
basic linked slack `t₀ ∈ P.basicSlacks`, circulating unit flow along the unique path in `C` from
`tgt e_in` to `src e_in` yields a valid `IsPivotDirection` with zero change on all basic
interdependent arcs and all arcs outside that cycle. -/
theorem exists_case1_arc_cycle_pivotDirection (P : N.BasisPartition)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest)
    {e_in : E} (he_in : Sum.inl e_in ∉ P.B)
    {C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent}
    (hsrc : N.graph.src e_in ∈ V(C.1)) (htgt : N.graph.tgt e_in ∈ V(C.1))
    (hlink : N.IsIndepArc e_in ∨
      ∃ t₀ ∈ P.basicSlacks, e_in = N.parent t₀ ∨ e_in = N.child t₀) :
    ∃ (p : (N.arcSubgraph P.basicIndepArcs).Walk (N.graph.tgt e_in) (N.graph.src e_in))
      (Δx : E → ℝ) (Δs : I → ℝ),
      p.IsPath ∧
      (∀ q : (N.arcSubgraph P.basicIndepArcs).Walk (N.graph.tgt e_in) (N.graph.src e_in),
        q.IsPath → q = p) ∧
      P.IsPivotDirection (.inl e_in) Δx Δs ∧
      (∀ e ∈ P.basicInterdepArcs, Δx e = 0) ∧
      (∀ e ∈ P.basicIndepArcs, e ∉ p.edges → Δx e = 0) ∧
      (∀ t : I, (e_in = N.parent t ∨ e_in = N.child t) → Δs t = -N.linkCoeff e_in) := by
  classical
  obtain ⟨p, hp, hp_uniq⟩ := N.existsUnique_isPath_of_same_component hforest C htgt hsrc
  let Δx : E → ℝ := fun e ↦
    (if e = e_in then 1 else 0) +
      if he : e ∈ P.basicIndepArcs then 1 * N.walkFlow p ⟨e, he⟩ else 0
  let Δs : I → ℝ := fun t ↦ -N.linkingMatrix t e_in
  have he_not_ind : e_in ∉ P.basicIndepArcs := fun h ↦ he_in ((P.mem_basicIndepArcs e_in).mp h).1
  have hAx : N.constraintMatrix *ᵥ Sum.elim Δx Δs = 0 := by
    have hflow : N.incMatrix *ᵥ Δx = 0 := P.incMatrix_add_walkFlow_eq_zero rfl rfl p 1
    rw [N.constraintMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero, Matrix.one_mulVec, hflow]
    ext (i | t)
    · rfl
    · simp only [Sum.elim_inr, Pi.zero_apply, Pi.add_apply]
      have hQ : (N.linkingMatrix *ᵥ Δx) t = N.linkingMatrix t e_in := by
        simp only [Matrix.mulVec, dotProduct, Δx, mul_add, Finset.sum_add_distrib]
        have hs1 : (∑ e : E, N.linkingMatrix t e * if e = e_in then 1 else 0) =
            N.linkingMatrix t e_in := by simp
        have hs2 : (∑ e : E, N.linkingMatrix t e *
            if he : e ∈ P.basicIndepArcs then 1 * N.walkFlow p ⟨e, he⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun e _ ↦ by
            by_cases he : e ∈ P.basicIndepArcs
            · rw [N.linkingMatrix_apply_of_isIndepArc ((P.mem_basicIndepArcs e).mp he).2, zero_mul]
            · simp [he]
        rw [hs1, hs2, add_zero]
      rw [hQ]; dsimp [Δs]; ring
  have hdir : P.IsPivotDirection (.inl e_in) Δx Δs := by
    rw [P.isPivotDirection_iff]
    refine ⟨hAx, ?_, ?_⟩
    · change Δx e_in = 1
      simp only [Δx, ↓reduceIte, he_not_ind, ↓reduceDIte, add_zero]
    · rintro (e | t) hnotB hne
      · have hne' : e ≠ e_in := fun h ↦ hne (congrArg Sum.inl h)
        have hnotInd : e ∉ P.basicIndepArcs :=
          fun h ↦ hnotB ((P.mem_basicIndepArcs e).mp h).1
        change Δx e = 0
        simp only [Δx, hne', ↓reduceIte, hnotInd, ↓reduceDIte, add_zero]
      · have ht_notS : t ∉ P.basicSlacks := fun h ↦ hnotB ((P.mem_basicSlacks t).mp h)
        change -N.linkingMatrix t e_in = 0
        rcases hlink with hind | ⟨t₀, ht₀S, ht₀_eq⟩
        · simp [N.linkingMatrix_apply_of_isIndepArc hind t]
        · have hne_t : t ≠ t₀ := fun h ↦ ht_notS (h ▸ ht₀S)
          rcases ht₀_eq with rfl | rfl
          · rw [N.linkingMatrix_apply_of_ne (fun h ↦ hne_t (N.parent_injective h).symm)
              (N.parent_ne_child t₀ t), neg_zero]
          · rw [N.linkingMatrix_apply_of_ne (N.parent_ne_child t t₀).symm
              (fun h ↦ hne_t (N.child_injective h).symm), neg_zero]
  refine ⟨p, Δx, Δs, hp, hp_uniq, hdir, fun e he ↦ ?_, fun e he hnotp ↦ ?_, fun t ht ↦ ?_⟩
  · have hne : e ≠ e_in := fun h ↦ he_in (h ▸ ((P.mem_basicInterdepArcs e).mp he).1)
    have hnotInd : e ∉ P.basicIndepArcs :=
      Finset.disjoint_right.mp P.disjoint_basicIndepArcs_basicInterdepArcs he
    dsimp only [Δx]
    simp only [hne, ↓reduceIte, hnotInd, ↓reduceDIte, add_zero]
  · have hne : e ≠ e_in := fun h ↦ he_not_ind (h ▸ he)
    have hwf : N.walkFlow p ⟨e, he⟩ = 0 :=
      N.walkFlow_eq_zero_of_notMem_edges p (a := ⟨e, he⟩) hnotp
    dsimp only [Δx]
    simp only [hne, ↓reduceIte, he, ↓reduceDIte, zero_add, one_mul, hwf]
  · rcases ht with rfl | rfl <;> simp [Δs]

/-- Case 1 partner-cycle subcase for an entering slack `t_in ∉ P.basicSlacks`: when linked basic arc
`e_p ∈ P.basicInterdepArcs` (`e_p = parent t_in` or `child t_in`, with `linkCoeff e_p ≠ 0`) has both
endpoints in the same component `C` of `P.basicIndepArcs`, circulating `-1 / N.linkCoeff e_p` units
around `e_p`'s cycle in `C` yields a valid `IsPivotDirection`. -/
theorem exists_case1_slack_partner_pivotDirection (P : N.BasisPartition)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest)
    {t_in : I} (ht_in : Sum.inr t_in ∉ P.B)
    {e_p : E} (he_p : e_p ∈ P.basicInterdepArcs)
    (hpartner : e_p = N.parent t_in ∨ e_p = N.child t_in)
    (hcoeff : N.linkCoeff e_p ≠ 0)
    {C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent}
    (hsrc : N.graph.src e_p ∈ V(C.1)) (htgt : N.graph.tgt e_p ∈ V(C.1)) :
    ∃ (p : (N.arcSubgraph P.basicIndepArcs).Walk (N.graph.tgt e_p) (N.graph.src e_p))
      (Δx : E → ℝ) (Δs : I → ℝ),
      p.IsPath ∧ P.IsPivotDirection (.inr t_in) Δx Δs ∧
      Δx e_p = -1 / N.linkCoeff e_p ∧
      (∀ e ∈ P.basicIndepArcs, e ∉ p.edges → Δx e = 0) := by
  classical
  obtain ⟨p, hp, _⟩ := N.existsUnique_isPath_of_same_component hforest C htgt hsrc
  let c : ℝ := -1 / N.linkCoeff e_p
  let Δx : E → ℝ := fun e ↦
    (if e = e_p then c else 0) +
      if he : e ∈ P.basicIndepArcs then c * N.walkFlow p ⟨e, he⟩ else 0
  let Δs : I → ℝ := fun t ↦ if t = t_in then 1 else 0
  have hep_not_ind : e_p ∉ P.basicIndepArcs :=
    Finset.disjoint_right.mp P.disjoint_basicIndepArcs_basicInterdepArcs he_p
  have hQ_ep : N.linkingMatrix t_in e_p = N.linkCoeff e_p := by
    rcases hpartner with rfl | rfl <;> simp
  have hAx : N.constraintMatrix *ᵥ Sum.elim Δx Δs = 0 := by
    have hflow : N.incMatrix *ᵥ Δx = 0 := P.incMatrix_add_walkFlow_eq_zero rfl rfl p c
    rw [N.constraintMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero, Matrix.one_mulVec, hflow]
    ext (i | t)
    · rfl
    · simp only [Sum.elim_inr, Pi.zero_apply, Pi.add_apply]
      have hQ : (N.linkingMatrix *ᵥ Δx) t = N.linkingMatrix t e_p * c := by
        simp only [Matrix.mulVec, dotProduct, Δx, mul_add, Finset.sum_add_distrib]
        have hs1 : (∑ e : E, N.linkingMatrix t e * if e = e_p then c else 0) =
            N.linkingMatrix t e_p * c := by simp
        have hs2 : (∑ e : E, N.linkingMatrix t e *
            if he : e ∈ P.basicIndepArcs then c * N.walkFlow p ⟨e, he⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun e _ ↦ by
            by_cases he : e ∈ P.basicIndepArcs
            · rw [N.linkingMatrix_apply_of_isIndepArc ((P.mem_basicIndepArcs e).mp he).2, zero_mul]
            · simp [he]
        rw [hs1, hs2, add_zero]
      rw [hQ]
      by_cases ht : t = t_in
      · subst ht; rw [hQ_ep]; dsimp [c, Δs]; simp [div_eq_inv_mul, hcoeff]
      · have hQ0 : N.linkingMatrix t e_p = 0 := by
          rcases hpartner with rfl | rfl
          · exact N.linkingMatrix_apply_of_ne (fun h ↦ ht (N.parent_injective h).symm)
              (N.parent_ne_child t_in t)
          · exact N.linkingMatrix_apply_of_ne (N.parent_ne_child t t_in).symm
              (fun h ↦ ht (N.child_injective h).symm)
        simp [Δs, ht, hQ0]
  have hdir : P.IsPivotDirection (.inr t_in) Δx Δs := by
    rw [P.isPivotDirection_iff]
    refine ⟨hAx, ?_, ?_⟩
    · change Δs t_in = 1; simp [Δs]
    · rintro (e | t) hnotB hne
      · have hnep : e ≠ e_p := fun h ↦ hnotB (h ▸ ((P.mem_basicInterdepArcs e_p).mp he_p).1)
        have hnotInd : e ∉ P.basicIndepArcs := fun h ↦ hnotB ((P.mem_basicIndepArcs e).mp h).1
        change Δx e = 0
        simp only [Δx, hnep, ↓reduceIte, hnotInd, ↓reduceDIte, add_zero]
      · have hnet : t ≠ t_in := fun h ↦ hne (congrArg Sum.inr h)
        change Δs t = 0
        simp [Δs, hnet]
  refine ⟨p, Δx, Δs, hp, hdir, ?_, fun e he hnp ↦ ?_⟩
  · simp only [Δx, ↓reduceIte, hep_not_ind, ↓reduceDIte, add_zero, c]
  · have hnep : e ≠ e_p := fun h ↦ hep_not_ind (h ▸ he)
    have hwf : N.walkFlow p ⟨e, he⟩ = 0 :=
      N.walkFlow_eq_zero_of_notMem_edges p (a := ⟨e, he⟩) hnp
    dsimp only [Δx]
    simp only [hnep, ↓reduceIte, he, ↓reduceDIte, zero_add, hwf, mul_zero]

/-- Case 1 partner-cycle subcase for an entering parent arc `N.parent t` with basic child partner
`N.child t ∈ P.basicInterdepArcs`: circulates `1` around `parent t`'s cycle and `N.alpha t` around
`child t`'s cycle. -/
theorem exists_case1_parent_partner_pivotDirection (P : N.BasisPartition)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest)
    {t : I} (hp_notB : Sum.inl (N.parent t) ∉ P.B) (hc_B : N.child t ∈ P.basicInterdepArcs)
    {C₁ C₂ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent}
    (hs₁ : N.graph.src (N.parent t) ∈ V(C₁.1)) (ht₁ : N.graph.tgt (N.parent t) ∈ V(C₁.1))
    (hs₂ : N.graph.src (N.child t) ∈ V(C₂.1)) (ht₂ : N.graph.tgt (N.child t) ∈ V(C₂.1)) :
    ∃ (p₁ : (N.arcSubgraph P.basicIndepArcs).Walk
        (N.graph.tgt (N.parent t)) (N.graph.src (N.parent t)))
      (p₂ : (N.arcSubgraph P.basicIndepArcs).Walk
        (N.graph.tgt (N.child t)) (N.graph.src (N.child t)))
      (Δx : E → ℝ),
      p₁.IsPath ∧ p₂.IsPath ∧ P.IsPivotDirection (.inl (N.parent t)) Δx 0 ∧
      Δx (N.child t) = N.alpha t := by
  classical
  obtain ⟨p₁, hp₁, _⟩ := N.existsUnique_isPath_of_same_component hforest C₁ ht₁ hs₁
  obtain ⟨p₂, hp₂, _⟩ := N.existsUnique_isPath_of_same_component hforest C₂ ht₂ hs₂
  let Δx₁ : E → ℝ := fun e ↦
    (if e = N.parent t then 1 else 0) +
      if he : e ∈ P.basicIndepArcs then 1 * N.walkFlow p₁ ⟨e, he⟩ else 0
  let Δx₂ : E → ℝ := fun e ↦
    (if e = N.child t then N.alpha t else 0) +
      if he : e ∈ P.basicIndepArcs then N.alpha t * N.walkFlow p₂ ⟨e, he⟩ else 0
  have hp_notInd : N.parent t ∉ P.basicIndepArcs :=
    fun h ↦ hp_notB ((P.mem_basicIndepArcs _).mp h).1
  have hc_notInd : N.child t ∉ P.basicIndepArcs :=
    Finset.disjoint_right.mp P.disjoint_basicIndepArcs_basicInterdepArcs hc_B
  have hpc : N.parent t ≠ N.child t := N.parent_ne_child t t
  have hAx : N.constraintMatrix *ᵥ Sum.elim (Δx₁ + Δx₂) 0 = 0 := by
    have hf : N.incMatrix *ᵥ (Δx₁ + Δx₂) = 0 := by
      rw [Matrix.mulVec_add, P.incMatrix_add_walkFlow_eq_zero rfl rfl p₁ 1,
        P.incMatrix_add_walkFlow_eq_zero rfl rfl p₂ (N.alpha t), add_zero]
    rw [N.constraintMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero, Matrix.one_mulVec, hf]
    ext (i | t')
    · rfl
    · simp only [Sum.elim_inr, Pi.zero_apply, Pi.add_apply, N.linkingMatrix_mulVec_apply]
      by_cases htt' : t' = t
      · subst htt'
        simp only [Δx₁, Δx₂, hpc.symm, ↓reduceIte, hc_notInd, ↓reduceDIte, hp_notInd, hpc,
          add_zero, zero_add]
        ring
      · have h1 : N.child t' ≠ N.parent t := (N.parent_ne_child t t').symm
        have h2 : N.child t' ≠ N.child t := fun h ↦ htt' (N.child_injective h)
        have h3 : N.parent t' ≠ N.parent t := fun h ↦ htt' (N.parent_injective h)
        have h4 : N.parent t' ≠ N.child t := N.parent_ne_child t' t
        have h5 : N.child t' ∉ P.basicIndepArcs := fun h ↦
          ((N.isIndepArc_iff _).mp ((P.mem_basicIndepArcs _).mp h).2) (N.isInterdepArc_child t')
        have h6 : N.parent t' ∉ P.basicIndepArcs := fun h ↦
          ((N.isIndepArc_iff _).mp ((P.mem_basicIndepArcs _).mp h).2) (N.isInterdepArc_parent t')
        have hc0 : Δx₁ (N.child t') + Δx₂ (N.child t') = 0 := by
          dsimp only [Δx₁, Δx₂]
          simp [h1, h2, h5]
        have hp0 : Δx₁ (N.parent t') + Δx₂ (N.parent t') = 0 := by
          dsimp only [Δx₁, Δx₂]
          simp [h3, h4, h6]
        rw [hc0, hp0]; ring
  refine ⟨p₁, p₂, Δx₁ + Δx₂, hp₁, hp₂, (P.isPivotDirection_iff _ _ _).mpr ⟨hAx, ?_, ?_⟩, ?_⟩
  · change Δx₁ (N.parent t) + Δx₂ (N.parent t) = 1
    simp only [Δx₁, Δx₂, ↓reduceIte, hp_notInd, ↓reduceDIte, hpc, add_zero]
  · rintro (e | t') hnotB hne
    · have hnep : e ≠ N.parent t := fun h ↦ hne (congrArg Sum.inl h)
      have hnec : e ≠ N.child t :=
        fun h ↦ hnotB (h ▸ ((P.mem_basicInterdepArcs _).mp hc_B).1)
      have hnotInd : e ∉ P.basicIndepArcs := fun h ↦ hnotB ((P.mem_basicIndepArcs e).mp h).1
      change Δx₁ e + Δx₂ e = 0
      simp only [Δx₁, Δx₂, hnep, ↓reduceIte, hnotInd, ↓reduceDIte, hnec, add_zero]
    · rfl
  · change Δx₁ (N.child t) + Δx₂ (N.child t) = N.alpha t
    simp only [Δx₁, Δx₂, hpc.symm, ↓reduceIte, hc_notInd, ↓reduceDIte, add_zero, zero_add]

/-- Case 1 partner-cycle subcase for an entering child arc `N.child t` with basic parent partner
`N.parent t ∈ P.basicInterdepArcs` and `N.alpha t ≠ 0`: circulates `1` around `child t`'s cycle and
`1 / N.alpha t` around `parent t`'s cycle. -/
theorem exists_case1_child_partner_pivotDirection (P : N.BasisPartition)
    (hforest : (N.arcSubgraph P.basicIndepArcs).IsForest)
    {t : I} (hc_notB : Sum.inl (N.child t) ∉ P.B) (hp_B : N.parent t ∈ P.basicInterdepArcs)
    (hα : N.alpha t ≠ 0)
    {C₁ C₂ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent}
    (hs₁ : N.graph.src (N.child t) ∈ V(C₁.1)) (ht₁ : N.graph.tgt (N.child t) ∈ V(C₁.1))
    (hs₂ : N.graph.src (N.parent t) ∈ V(C₂.1)) (ht₂ : N.graph.tgt (N.parent t) ∈ V(C₂.1)) :
    ∃ (p₁ : (N.arcSubgraph P.basicIndepArcs).Walk
        (N.graph.tgt (N.child t)) (N.graph.src (N.child t)))
      (p₂ : (N.arcSubgraph P.basicIndepArcs).Walk
        (N.graph.tgt (N.parent t)) (N.graph.src (N.parent t)))
      (Δx : E → ℝ),
      p₁.IsPath ∧ p₂.IsPath ∧ P.IsPivotDirection (.inl (N.child t)) Δx 0 ∧
      Δx (N.parent t) = 1 / N.alpha t := by
  classical
  obtain ⟨p₁, hp₁, _⟩ := N.existsUnique_isPath_of_same_component hforest C₁ ht₁ hs₁
  obtain ⟨p₂, hp₂, _⟩ := N.existsUnique_isPath_of_same_component hforest C₂ ht₂ hs₂
  let Δx₁ : E → ℝ := fun e ↦
    (if e = N.child t then 1 else 0) +
      if he : e ∈ P.basicIndepArcs then 1 * N.walkFlow p₁ ⟨e, he⟩ else 0
  let Δx₂ : E → ℝ := fun e ↦
    (if e = N.parent t then 1 / N.alpha t else 0) +
      if he : e ∈ P.basicIndepArcs then (1 / N.alpha t) * N.walkFlow p₂ ⟨e, he⟩ else 0
  have hc_notInd : N.child t ∉ P.basicIndepArcs :=
    fun h ↦ hc_notB ((P.mem_basicIndepArcs _).mp h).1
  have hp_notInd : N.parent t ∉ P.basicIndepArcs :=
    Finset.disjoint_right.mp P.disjoint_basicIndepArcs_basicInterdepArcs hp_B
  have hpc : N.parent t ≠ N.child t := N.parent_ne_child t t
  have hAx : N.constraintMatrix *ᵥ Sum.elim (Δx₁ + Δx₂) 0 = 0 := by
    have hf : N.incMatrix *ᵥ (Δx₁ + Δx₂) = 0 := by
      rw [Matrix.mulVec_add, P.incMatrix_add_walkFlow_eq_zero rfl rfl p₁ 1,
        P.incMatrix_add_walkFlow_eq_zero rfl rfl p₂ (1 / N.alpha t), add_zero]
    rw [N.constraintMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero, Matrix.one_mulVec, hf]
    ext (i | t')
    · rfl
    · simp only [Sum.elim_inr, Pi.zero_apply, Pi.add_apply, N.linkingMatrix_mulVec_apply]
      by_cases htt' : t' = t
      · subst htt'
        simp only [Δx₁, Δx₂, ↓reduceIte, hc_notInd, ↓reduceDIte, hpc.symm, hpc, hp_notInd,
          add_zero, zero_add, mul_one_div_cancel hα, sub_self]
      · have h1 : N.child t' ≠ N.child t := fun h ↦ htt' (N.child_injective h)
        have h2 : N.child t' ≠ N.parent t := (N.parent_ne_child t t').symm
        have h3 : N.parent t' ≠ N.child t := N.parent_ne_child t' t
        have h4 : N.parent t' ≠ N.parent t := fun h ↦ htt' (N.parent_injective h)
        have h5 : N.child t' ∉ P.basicIndepArcs := fun h ↦
          ((N.isIndepArc_iff _).mp ((P.mem_basicIndepArcs _).mp h).2) (N.isInterdepArc_child t')
        have h6 : N.parent t' ∉ P.basicIndepArcs := fun h ↦
          ((N.isIndepArc_iff _).mp ((P.mem_basicIndepArcs _).mp h).2) (N.isInterdepArc_parent t')
        have hc0 : Δx₁ (N.child t') + Δx₂ (N.child t') = 0 := by
          dsimp only [Δx₁, Δx₂]
          simp [h1, h2, h5]
        have hp0 : Δx₁ (N.parent t') + Δx₂ (N.parent t') = 0 := by
          dsimp only [Δx₁, Δx₂]
          simp [h3, h4, h6]
        rw [hc0, hp0]; ring
  refine ⟨p₁, p₂, Δx₁ + Δx₂, hp₁, hp₂, (P.isPivotDirection_iff _ _ _).mpr ⟨hAx, ?_, ?_⟩, ?_⟩
  · change Δx₁ (N.child t) + Δx₂ (N.child t) = 1
    simp only [Δx₁, Δx₂, ↓reduceIte, hc_notInd, ↓reduceDIte, hpc.symm, add_zero]
  · rintro (e | t') hnotB hne
    · have hnec : e ≠ N.child t := fun h ↦ hne (congrArg Sum.inl h)
      have hnep : e ≠ N.parent t :=
        fun h ↦ hnotB (h ▸ ((P.mem_basicInterdepArcs _).mp hp_B).1)
      have hnotInd : e ∉ P.basicIndepArcs := fun h ↦ hnotB ((P.mem_basicIndepArcs e).mp h).1
      change Δx₁ e + Δx₂ e = 0
      simp only [Δx₁, Δx₂, hnec, ↓reduceIte, hnotInd, ↓reduceDIte, hnep, add_zero]
    · rfl
  · change Δx₁ (N.parent t) + Δx₂ (N.parent t) = 1 / N.alpha t
    simp only [Δx₁, Δx₂, hpc, ↓reduceIte, hp_notInd, ↓reduceDIte, add_zero, zero_add]

/-! ### 2. Case 2: Inter-Component Perturbed System `D \tilde{x} = \tilde{b} + θ Δ\tilde{b}` -/

/-- Unit right-hand side perturbation `Δ\tilde{b}` of `D *ᵥ \tilde{x} = \tilde{b}` when entering
variable `v_in` increases at unit rate:
- for `v_in = .inl e_in`, component row `C` receives `-treeDelta C e_in` (`-1` on `src e_in`'s
  component, `+1` on `tgt e_in`'s component) and interdependence row `t` receives
  `-linkingMatrix t e_in` (`-\hat{a}_{e_in}`);
- for `v_in = .inr t_in`, component rows receive `0` and interdependence row `t_in` receives `-1`.
-/
noncomputable def pivotPerturbVec (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    Var E I → (P.otherComponents C₀ ⊕ I) → ℝ
  | .inl e_in =>
      Sum.elim (fun C ↦ -N.treeDelta P.basicIndepArcs C.1 e_in)
        (fun t ↦ -N.linkingMatrix t e_in)
  | .inr t_in => by
      classical exact Sum.elim 0 fun t ↦ if t = t_in then -1 else 0

@[simp]
theorem pivotPerturbVec_inl_inl (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (e_in : E) (C : P.otherComponents C₀) :
    P.pivotPerturbVec C₀ (.inl e_in) (.inl C) = -N.treeDelta P.basicIndepArcs C.1 e_in := by rfl

@[simp]
theorem pivotPerturbVec_inl_inr (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) (e_in : E) (t : I) :
    P.pivotPerturbVec C₀ (.inl e_in) (.inr t) = -N.linkingMatrix t e_in := by rfl

@[simp]
theorem pivotPerturbVec_inr_inl (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (t_in : I) (C : P.otherComponents C₀) :
    P.pivotPerturbVec C₀ (.inr t_in) (.inl C) = 0 := by
  classical simp [pivotPerturbVec]

@[simp]
theorem pivotPerturbVec_inr_inr [DecidableEq I] (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) (t_in t : I) :
    P.pivotPerturbVec C₀ (.inr t_in) (.inr t) = if t = t_in then -1 else 0 := by
  classical simp only [pivotPerturbVec, Sum.elim_inr]; split_ifs <;> rfl

/-- Component perturbation at source component `C_h` (`src e_in ∈ C_h`, `tgt e_in ∉ C_h`) is `-1`,
and at target component `C_g` (`src e_in ∉ C_g`, `tgt e_in ∈ C_g`) is `+1`. -/
theorem pivotPerturbVec_inl_source_and_target (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) (e_in : E)
    {C_h C_g : P.otherComponents C₀}
    (hh : N.graph.src e_in ∈ V(C_h.1.1) ∧ N.graph.tgt e_in ∉ V(C_h.1.1))
    (hg : N.graph.src e_in ∉ V(C_g.1.1) ∧ N.graph.tgt e_in ∈ V(C_g.1.1)) :
    P.pivotPerturbVec C₀ (.inl e_in) (.inl C_h) = -1 ∧
      P.pivotPerturbVec C₀ (.inl e_in) (.inl C_g) = 1 := by
  classical
  simp [pivotPerturbVec_inl_inl, N.treeDelta_apply, hh.1, hh.2, hg.1, hg.2]

/-- Literal right-hand side perturbation `Δ\tilde{b}` from `sec_simplex.tex`, lines 111–114:
replacing `\hat{a}_{ij}` with `-1` in `b(t) - \hat{a}_{ij} θ` yields `+1` (`b(t) + θ`) in
row `t_in` when nonbasic slack `.inr t_in` enters. -/
noncomputable def literalPivotPerturbVec (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    Var E I → (P.otherComponents C₀ ⊕ I) → ℝ
  | .inl e_in => P.pivotPerturbVec C₀ (.inl e_in)
  | .inr t_in => by
      classical exact Sum.elim 0 fun t ↦ if t = t_in then 1 else 0

@[simp]
theorem literalPivotPerturbVec_inl (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) (e_in : E) :
    P.literalPivotPerturbVec C₀ (.inl e_in) = P.pivotPerturbVec C₀ (.inl e_in) := by rfl

@[simp]
theorem literalPivotPerturbVec_inr_inl (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (t_in : I) (C : P.otherComponents C₀) :
    P.literalPivotPerturbVec C₀ (.inr t_in) (.inl C) = 0 := by
  classical simp [literalPivotPerturbVec]

@[simp]
theorem literalPivotPerturbVec_inr_inr [DecidableEq I] (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) (t_in t : I) :
    P.literalPivotPerturbVec C₀ (.inr t_in) (.inr t) = if t = t_in then 1 else 0 := by
  classical simp only [literalPivotPerturbVec, Sum.elim_inr]; split_ifs <;> rfl

private noncomputable def deltaInc (N : LidNetwork V E I) (v_in : Var E I) (i : V) : ℝ :=
  match v_in with | .inl e_in => N.incMatrix i e_in | .inr _ => 0

private noncomputable def deltaTree (N : LidNetwork V E I) (S : Finset E)
    (C : (N.arcSubgraph S).ConnectedComponent) (v_in : Var E I) : ℝ :=
  match v_in with | .inl e_in => N.treeDelta S C e_in | .inr _ => 0

private noncomputable def deltaLink (N : LidNetwork V E I) (t : I) (v_in : Var E I) : ℝ :=
  match v_in with | .inl e_in => N.linkingMatrix t e_in | .inr _ => 0

private lemma sum_indicator_pivotResidual_eq_zero (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) {v_in : Var E I}
    {Δx_tilde : P.basicInterdepArcs ⊕ P.basicSlacks → ℝ}
    (hD : (P.basisDMatrix C₀) *ᵥ Δx_tilde = P.pivotPerturbVec C₀ v_in)
    (C : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
    (∑ i : V, Set.indicator V(C.1)
      (fun i ↦ -(deltaInc N v_in i +
        ((N.incMatrix.submatrix id (Subtype.val : P.basicInterdepArcs → E)) *ᵥ
          (fun e ↦ Δx_tilde (.inl e))) i)) i) = 0 := by
  classical
  let f : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent → ℝ := fun C' ↦
    deltaTree N P.basicIndepArcs C' v_in +
      ∑ e : P.basicInterdepArcs, N.treeDelta P.basicIndepArcs C' e.1 * Δx_tilde (.inl e)
  have hcomp_eq (C' : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) :
      (∑ i : V, Set.indicator V(C'.1)
        (fun i ↦ -(deltaInc N v_in i +
          ((N.incMatrix.submatrix id (Subtype.val : P.basicInterdepArcs → E)) *ᵥ
            (fun e ↦ Δx_tilde (.inl e))) i)) i) = -f C' := by
    have hneg : ∀ g : V → ℝ,
        (∑ i : V, Set.indicator V(C'.1) (fun j ↦ -g j) i) =
          -∑ i : V, Set.indicator V(C'.1) g i := fun g ↦ by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ V(C'.1) <;> simp [hi]
    have hadd : ∀ g₁ g₂ : V → ℝ,
        (∑ i : V, Set.indicator V(C'.1) (fun j ↦ g₁ j + g₂ j) i) =
          (∑ i : V, Set.indicator V(C'.1) g₁ i) + ∑ i : V, Set.indicator V(C'.1) g₂ i :=
      fun g₁ g₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ V(C'.1) <;> simp [hi]
    rw [hneg, hadd,
      N.sum_indicator_incMatrix_submatrix_mulVec P.basicIndepArcs P.basicInterdepArcs C'
        (fun e ↦ Δx_tilde (.inl e))]
    rcases v_in with e_in | t_in
    · rw [show (∑ i : V, Set.indicator V(C'.1) (fun w ↦ deltaInc N (.inl e_in) w) i) =
        N.treeDelta P.basicIndepArcs C' e_in from
          N.sum_incMatrix_component_eq_treeDelta P.basicIndepArcs C' e_in]
      rfl
    · have h0 : (∑ i : V, Set.indicator V(C'.1) (fun w ↦ deltaInc N (.inr t_in) w) i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [deltaInc]
      have hd0 : deltaTree N P.basicIndepArcs C' (.inr t_in) = 0 := rfl
      rw [h0, zero_add]
      dsimp only [f]
      rw [hd0, zero_add]
  have hf_other (C' : P.otherComponents C₀) : f C'.1 = 0 := by
    have hrow := congrFun hD (.inl C')
    rw [P.basisDMatrix_mulVec_inl] at hrow
    rcases v_in with e_in | t_in
    · rw [P.pivotPerturbVec_inl_inl] at hrow
      have hdt : deltaTree N P.basicIndepArcs C'.1 (.inl e_in) =
          N.treeDelta P.basicIndepArcs C'.1 e_in := rfl
      dsimp only [f]
      rw [hdt, hrow, add_neg_cancel]
    · rw [P.pivotPerturbVec_inr_inl] at hrow
      have hdt : deltaTree N P.basicIndepArcs C'.1 (.inr t_in) = 0 := rfl
      dsimp only [f]
      rw [hdt, zero_add, hrow]
  rw [hcomp_eq C, neg_eq_zero]
  by_cases hCC₀ : C = C₀
  · subst hCC₀
    let _ : Fintype (N.arcSubgraph P.basicIndepArcs).ConnectedComponent := Fintype.ofFinite _
    have htot : (∑ C' : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent, f C') = 0 := by
      dsimp only [f]
      rw [Finset.sum_add_distrib]
      have h2 : (∑ C' : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent,
          ∑ e : P.basicInterdepArcs,
            N.treeDelta P.basicIndepArcs C' e.1 * Δx_tilde (.inl e)) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun e _ ↦ by
          rw [← Finset.sum_mul, N.sum_treeDelta_eq_zero, zero_mul]
      rcases v_in with e_in | t_in
      · dsimp only [deltaTree]
        rw [N.sum_treeDelta_eq_zero, h2, add_zero]
      · have h1 : (∑ C' : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent,
            deltaTree N P.basicIndepArcs C' (.inr t_in)) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ rfl
        rw [h1, h2, add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C)] at htot
    have herase : Finset.univ.erase C = P.otherComponents C := by ext C'; simp
    rw [herase, ← Finset.sum_coe_sort (P.otherComponents C),
      Finset.sum_eq_zero fun C' _ ↦ hf_other C', add_zero] at htot
    exact htot
  · exact hf_other ⟨C, (P.mem_otherComponents C₀ C).mpr hCC₀⟩

/-- Case 2 main theorem: on any valid basis `P.IsValidBasis` (with `Nonempty V`) and any entering
variable `v_in ∉ P.B`, solving `(P.basisDMatrix C₀) *ᵥ Δx_tilde = P.pivotPerturbVec C₀ v_in` and
reconstructing tree increments on `P.basicIndepArcs` yields the unique unit pivot direction
`(Δx, Δs)`. For every `θ : ℝ` and every equality-feasible `(x, s)`, `(x + θ • Δx, s + θ • Δs)`
satisfies the perturbed `D`-system `eqn:xtildeperturbed`, preserves `constraintMatrix *ᵥ · = rhs`,
moves `v_in` by `+θ`, and fixes all other nonbasic variables. -/
theorem pivot_step_feasibility_and_linearity (P : N.BasisPartition) [Nonempty V]
    (hvalid : P.IsValidBasis)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    {v_in : Var E I} (hv_in : v_in ∉ P.B) :
    ∃! Δxs : (E → ℝ) × (I → ℝ), P.IsPivotDirection v_in Δxs.1 Δxs.2 ∧
      (P.basisDMatrix C₀) *ᵥ P.basicInterdepVec Δxs.1 Δxs.2 = P.pivotPerturbVec C₀ v_in ∧
      ∀ (x : E → ℝ) (s : I → ℝ) (θ : ℝ),
        N.constraintMatrix *ᵥ Sum.elim x s = N.rhs →
          N.constraintMatrix *ᵥ Sum.elim (x + θ • Δxs.1) (s + θ • Δxs.2) = N.rhs ∧
          Sum.elim (x + θ • Δxs.1) (s + θ • Δxs.2) v_in = Sum.elim x s v_in + θ ∧
          (∀ v : Var E I, v ∉ P.B → v ≠ v_in →
            Sum.elim (x + θ • Δxs.1) (s + θ • Δxs.2) v = Sum.elim x s v) ∧
          (P.IsBasicAssignment x s →
            (P.basisDMatrix C₀) *ᵥ P.basicInterdepVec (x + θ • Δxs.1) (s + θ • Δxs.2) =
              P.netReqVec C₀ + θ • P.pivotPerturbVec C₀ v_in) := by
  classical
  rcases P.isValidBasis_iff.mp hvalid with ⟨hcard, hrank⟩
  have hforest := P.isForest_basicIndepArcs_of_rank_eq hcard hrank
  obtain ⟨Δx_tilde, hD, _⟩ :=
    (P.bijective_mulVec_basisDMatrix hvalid C₀).existsUnique (P.pivotPerturbVec C₀ v_in)
  let Δd : V → ℝ := fun i ↦
    -(deltaInc N v_in i +
      ((N.incMatrix.submatrix id (Subtype.val : P.basicInterdepArcs → E)) *ᵥ
        (fun e ↦ Δx_tilde (.inl e))) i)
  obtain ⟨Δx_indep, hIndep_eq, _⟩ := N.existsUnique_flows_of_isForest hforest Δd
    (P.sum_indicator_pivotResidual_eq_zero C₀ hD)
  let Δx : E → ℝ := fun e ↦
    if h₁ : e ∈ P.basicIndepArcs then Δx_indep ⟨e, h₁⟩
    else if h₂ : e ∈ P.basicInterdepArcs then Δx_tilde (.inl ⟨e, h₂⟩)
    else if (.inl e : Var E I) = v_in then 1 else 0
  let Δs : I → ℝ := fun t ↦
    if ht : t ∈ P.basicSlacks then Δx_tilde (.inr ⟨t, ht⟩)
    else if (.inr t : Var E I) = v_in then 1 else 0
  have hΔx_ind (e : P.basicIndepArcs) : Δx e.1 = Δx_indep e := by
    simp only [Δx, e.2, ↓reduceDIte]
  have hΔx_int (e : P.basicInterdepArcs) : Δx e.1 = Δx_tilde (.inl e) := by
    have hnot : e.1 ∉ P.basicIndepArcs :=
      Finset.disjoint_right.mp P.disjoint_basicIndepArcs_basicInterdepArcs e.2
    simp only [Δx, hnot, ↓reduceDIte, e.2]
  have hvec : P.basicInterdepVec Δx Δs = Δx_tilde := by
    ext (e | t)
    · rw [P.basicInterdepVec_inl]; exact hΔx_int e
    · rw [P.basicInterdepVec_inr]; simp only [Δs, t.2, ↓reduceDIte]
  have hvin_val : Sum.elim Δx Δs v_in = 1 := by
    rcases v_in with e_in | t_in
    · have h1 : e_in ∉ P.basicIndepArcs := fun h ↦ hv_in ((P.mem_basicIndepArcs e_in).mp h).1
      have h2 : e_in ∉ P.basicInterdepArcs := fun h ↦ hv_in ((P.mem_basicInterdepArcs e_in).mp h).1
      simp only [Sum.elim_inl, Δx, h1, ↓reduceDIte, h2, ↓reduceIte]
    · have ht : t_in ∉ P.basicSlacks := fun h ↦ hv_in ((P.mem_basicSlacks t_in).mp h)
      simp only [Sum.elim_inr, Δs, ht, ↓reduceDIte, ↓reduceIte]
  have hnonB (v : Var E I) (hv : v ∉ P.B) (hne : v ≠ v_in) : Sum.elim Δx Δs v = 0 := by
    rcases v with e | t
    · have h1 : e ∉ P.basicIndepArcs := fun h ↦ hv ((P.mem_basicIndepArcs e).mp h).1
      have h2 : e ∉ P.basicInterdepArcs := fun h ↦ hv ((P.mem_basicInterdepArcs e).mp h).1
      simp only [Sum.elim_inl, Δx, h1, ↓reduceDIte, h2, hne, ↓reduceIte]
    · have ht : t ∉ P.basicSlacks := fun h ↦ hv ((P.mem_basicSlacks t).mp h)
      simp only [Sum.elim_inr, Δs, ht, ↓reduceDIte, hne, ↓reduceIte]
  have hAx : N.constraintMatrix *ᵥ Sum.elim Δx Δs = 0 := by
    have huniv_E : (Finset.univ : Finset E) =
        P.basicIndepArcs ∪ (P.basicInterdepArcs ∪ (Finset.univ \ P.basicArcs)) := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
      by_cases hb : e ∈ P.basicArcs
      · rw [← P.basicIndepArcs_union_basicInterdepArcs, Finset.mem_union] at hb
        exact hb.elim .inl (fun h ↦ .inr (.inl h))
      · exact .inr (.inr hb)
    have hd1 : Disjoint P.basicIndepArcs (P.basicInterdepArcs ∪ (Finset.univ \ P.basicArcs)) := by
      refine Finset.disjoint_union_right.mpr ⟨P.disjoint_basicIndepArcs_basicInterdepArcs, ?_⟩
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_sdiff.mp he2).2
        (P.basicIndepArcs_union_basicInterdepArcs ▸ Finset.mem_union_left _ he1)
    have hd2 : Disjoint P.basicInterdepArcs (Finset.univ \ P.basicArcs) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_sdiff.mp he2).2
        (P.basicIndepArcs_union_basicInterdepArcs ▸ Finset.mem_union_right _ he1)
    have hrest_sum (g : E → ℝ) :
        (∑ e ∈ Finset.univ \ P.basicArcs, g e * Δx e) =
          match v_in with | .inl e_in => g e_in | .inr _ => 0 := by
      rcases v_in with e_in | t_in
      · have hein : e_in ∈ Finset.univ \ P.basicArcs :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ hv_in ((P.mem_basicArcs e_in).mp h)⟩
        rw [Finset.sum_eq_single e_in]
        · change g e_in * Sum.elim Δx Δs (.inl e_in) = g e_in
          rw [hvin_val, mul_one]
        · intro e he hne
          have henotB : (.inl e : Var E I) ∉ P.B :=
            fun h ↦ (Finset.mem_sdiff.mp he).2 ((P.mem_basicArcs e).mpr h)
          change g e * Sum.elim Δx Δs (.inl e) = 0
          rw [hnonB (.inl e) henotB (fun h ↦ hne (Sum.inl.inj h)), mul_zero]
        · exact fun h ↦ (h hein).elim
      · refine Finset.sum_eq_zero fun e he ↦ ?_
        have henotB : (.inl e : Var E I) ∉ P.B :=
          fun h ↦ (Finset.mem_sdiff.mp he).2 ((P.mem_basicArcs e).mpr h)
        change g e * Sum.elim Δx Δs (.inl e) = 0
        rw [hnonB (.inl e) henotB (by simp), mul_zero]
    have hflow : N.incMatrix *ᵥ Δx = 0 := by
      ext i
      have hi_ind := congrFun hIndep_eq i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Δd] at hi_ind ⊢
      have hsum_ind : (∑ e : P.basicIndepArcs, N.incMatrix i e.1 * Δx e.1) =
          ∑ e : P.basicIndepArcs, N.incMatrix i e.1 * Δx_indep e :=
        Finset.sum_congr rfl fun e _ ↦ by rw [hΔx_ind e]
      have hsum_int : (∑ e : P.basicInterdepArcs, N.incMatrix i e.1 * Δx e.1) =
          ∑ e : P.basicInterdepArcs, N.incMatrix i e.1 * Δx_tilde (.inl e) :=
        Finset.sum_congr rfl fun e _ ↦ by rw [hΔx_int e]
      rw [huniv_E, Finset.sum_union hd1, Finset.sum_union hd2,
        ← Finset.sum_coe_sort P.basicIndepArcs, ← Finset.sum_coe_sort P.basicInterdepArcs,
        hsum_ind, hsum_int, hrest_sum (fun e ↦ N.incMatrix i e)]
      rcases v_in with e_in | t_in
      · have hdi : deltaInc N (.inl e_in) i = N.incMatrix i e_in := rfl
        rw [hdi] at hi_ind
        change (∑ e : P.basicIndepArcs, N.incMatrix i e.1 * Δx_indep e) +
          ((∑ e : P.basicInterdepArcs, N.incMatrix i e.1 * Δx_tilde (.inl e)) +
            N.incMatrix i e_in) = 0
        rw [hi_ind]; ring
      · have hdi : deltaInc N (.inr t_in) i = 0 := rfl
        rw [hdi] at hi_ind
        change (∑ e : P.basicIndepArcs, N.incMatrix i e.1 * Δx_indep e) +
          ((∑ e : P.basicInterdepArcs, N.incMatrix i e.1 * Δx_tilde (.inl e)) + 0) = 0
        rw [hi_ind]; ring
    rw [N.constraintMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero, Matrix.one_mulVec]
    ext (i | t)
    · exact congrFun hflow i
    · simp only [Sum.elim_inr, Pi.zero_apply, Pi.add_apply]
      have hQ_decomp : (N.linkingMatrix *ᵥ Δx) t =
          (∑ e : P.basicInterdepArcs, N.linkingMatrix t e.1 * Δx_tilde (.inl e)) +
            deltaLink N t v_in := by
        simp only [Matrix.mulVec, dotProduct]
        rw [huniv_E, Finset.sum_union hd1, Finset.sum_union hd2]
        have hind0 : ∑ e ∈ P.basicIndepArcs, N.linkingMatrix t e * Δx e = 0 :=
          Finset.sum_eq_zero fun e he ↦ by
            rw [N.linkingMatrix_apply_of_isIndepArc ((P.mem_basicIndepArcs e).mp he).2, zero_mul]
        have hsum_intQ : (∑ e : P.basicInterdepArcs, N.linkingMatrix t e.1 * Δx e.1) =
            ∑ e : P.basicInterdepArcs, N.linkingMatrix t e.1 * Δx_tilde (.inl e) :=
          Finset.sum_congr rfl fun e _ ↦ by rw [hΔx_int e]
        rw [hind0, zero_add, ← Finset.sum_coe_sort P.basicInterdepArcs, hsum_intQ,
          hrest_sum (fun e ↦ N.linkingMatrix t e)]
        cases v_in <;> rfl
      have hD_row := congrFun hD (.inr t)
      have hD_lhs : ((P.basisDMatrix C₀) *ᵥ Δx_tilde) (.inr t) =
          (∑ e : P.basicInterdepArcs, N.linkingMatrix t e.1 * Δx_tilde (.inl e)) +
            if ht : t ∈ P.basicSlacks then Δx_tilde (.inr ⟨t, ht⟩) else 0 := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, basisDMatrix_apply₂₁,
          basisDMatrix_apply₂₂, ite_mul, one_mul, zero_mul]
        congr 1
        by_cases ht : t ∈ P.basicSlacks
        · rw [dite_eq_left ht, Finset.sum_eq_single ⟨t, ht⟩]
          · simp
          · intro s _ hs; simp [show t ≠ s.1 from fun h ↦ hs (Subtype.ext h.symm)]
          · exact fun h ↦ (h (Finset.mem_univ _)).elim
        · rw [dite_eq_right ht]
          exact Finset.sum_eq_zero fun s _ ↦ by simp [show t ≠ s.1 from fun h ↦ ht (h ▸ s.2)]
      rw [hD_lhs] at hD_row
      rw [hQ_decomp]
      rcases v_in with e_in | t_in
      · rw [P.pivotPerturbVec_inl_inr] at hD_row
        dsimp only [deltaLink]
        by_cases ht : t ∈ P.basicSlacks <;>
          simp only [Δs, ht, ↓reduceDIte, reduceCtorEq, ↓reduceIte] <;>
          simp only [ht, ↓reduceDIte] at hD_row <;> linarith
      · rw [P.pivotPerturbVec_inr_inr] at hD_row
        dsimp only [deltaLink]
        by_cases ht : t ∈ P.basicSlacks
        · have hne : t ≠ t_in := fun h ↦ hv_in (h ▸ ((P.mem_basicSlacks t).mp ht))
          simp only [Δs, ht, ↓reduceDIte]
          simp only [ht, ↓reduceDIte, hne, ↓reduceIte] at hD_row
          linarith
        · by_cases htt : t = t_in
          · subst htt; simp only [Δs, ht, ↓reduceDIte, ↓reduceIte]
            simp only [ht, ↓reduceDIte, ↓reduceIte] at hD_row; linarith
          · have hne_inr : (.inr t : Var E I) ≠ .inr t_in := fun h ↦ htt (Sum.inr.inj h)
            simp only [Δs, ht, ↓reduceDIte, hne_inr, ↓reduceIte]
            simp only [ht, ↓reduceDIte, htt, ↓reduceIte] at hD_row; linarith
  have hdir : P.IsPivotDirection v_in Δx Δs :=
    (P.isPivotDirection_iff v_in Δx Δs).mpr ⟨hAx, hvin_val, hnonB⟩
  have hextra (Δx' : E → ℝ) (Δs' : I → ℝ) (hd' : P.IsPivotDirection v_in Δx' Δs')
      (hD' : (P.basisDMatrix C₀) *ᵥ P.basicInterdepVec Δx' Δs' = P.pivotPerturbVec C₀ v_in) :
      ∀ (x : E → ℝ) (s : I → ℝ) (θ : ℝ),
        N.constraintMatrix *ᵥ Sum.elim x s = N.rhs →
          N.constraintMatrix *ᵥ Sum.elim (x + θ • Δx') (s + θ • Δs') = N.rhs ∧
          Sum.elim (x + θ • Δx') (s + θ • Δs') v_in = Sum.elim x s v_in + θ ∧
          (∀ v : Var E I, v ∉ P.B → v ≠ v_in →
            Sum.elim (x + θ • Δx') (s + θ • Δs') v = Sum.elim x s v) ∧
          (P.IsBasicAssignment x s →
            (P.basisDMatrix C₀) *ᵥ P.basicInterdepVec (x + θ • Δx') (s + θ • Δs') =
              P.netReqVec C₀ + θ • P.pivotPerturbVec C₀ v_in) := by
    intro x s θ hfeas
    have hsum_v (v : Var E I) :
        Sum.elim (x + θ • Δx') (s + θ • Δs') v = Sum.elim x s v + θ * Sum.elim Δx' Δs' v := by
      rcases v with e | t <;> simp
    refine ⟨hd'.constraintMatrix_mulVec_add_smul hfeas θ, ?_, fun v hv hne ↦ ?_, fun hbas ↦ ?_⟩
    · rw [hsum_v, hd'.entering_eq_one, mul_one]
    · rw [hsum_v, hd'.other_nonbasic_eq_zero hv hne, mul_zero, add_zero]
    · have hvec_lin : P.basicInterdepVec (x + θ • Δx') (s + θ • Δs') =
          P.basicInterdepVec x s + θ • P.basicInterdepVec Δx' Δs' := by
        ext (e | t) <;> simp
      rw [hvec_lin, Matrix.mulVec_add, Matrix.mulVec_smul,
        P.mulVec_basicInterdepVec_eq_netReqVec C₀ hbas hfeas, hD']
  refine ⟨(Δx, Δs), ⟨hdir, hvec ▸ hD, hextra Δx Δs hdir (hvec ▸ hD)⟩, ?_⟩
  rintro ⟨Δx', Δs'⟩ ⟨hd', _, _⟩
  obtain ⟨hx_eq, hs_eq⟩ := hd'.unique hvalid hdir
  exact Prod.ext hx_eq hs_eq

end BasisPartition

end LidNetwork

/-! ### 3. Genuine-Carrier Counterexample to `sec_simplex.tex` Line 114 Slack-Enter Rule -/

private lemma counterexample_basicIndepArcs_mem {e : Fin 5} :
    e ∈ counterexampleBasis.basicIndepArcs ↔ (e = 0 ∨ e = 2) := by
  rw [LidNetwork.BasisPartition.mem_basicIndepArcs, LidNetwork.isIndepArc_iff,
    LidNetwork.isInterdepArc_iff, LidNetwork.isParentArc_iff, LidNetwork.isChildArc_iff]
  simp only [counterexampleLidNetwork_parent, counterexampleLidNetwork_child,
    counterexampleBasis_B]
  fin_cases e <;> decide

private lemma counterexample_basicInterdepArcs_eq :
    counterexampleBasis.basicInterdepArcs = ({3, 4} : Finset (Fin 5)) := by
  ext e
  rw [LidNetwork.BasisPartition.mem_basicInterdepArcs, LidNetwork.isInterdepArc_iff,
    LidNetwork.isParentArc_iff, LidNetwork.isChildArc_iff]
  simp only [counterexampleLidNetwork_parent, counterexampleLidNetwork_child,
    counterexampleBasis_B]
  fin_cases e <;> decide

private lemma counterexample_basicSlacks_eq :
    counterexampleBasis.basicSlacks = ∅ := by
  ext t; rw [LidNetwork.BasisPartition.mem_basicSlacks, counterexampleBasis_B]
  have ht : t = 0 := Fin.eq_zero t
  subst ht; decide

private lemma counterexample_D_row_inr (C₀ : (counterexampleLidNetwork.arcSubgraph
    counterexampleBasis.basicIndepArcs).ConnectedComponent) (Δx : Fin 5 → ℝ) (Δs : Fin 1 → ℝ) :
    ((counterexampleBasis.basisDMatrix C₀) *ᵥ
      counterexampleBasis.basicInterdepVec Δx Δs) (.inr 0) = Δx 4 - Δx 3 := by
  have hb3 : (3 : Fin 5) ∈ counterexampleBasis.basicInterdepArcs := by
    rw [counterexample_basicInterdepArcs_eq]; decide
  have hb4 : (4 : Fin 5) ∈ counterexampleBasis.basicInterdepArcs := by
    rw [counterexample_basicInterdepArcs_eq]; decide
  let e3 : counterexampleBasis.basicInterdepArcs := ⟨3, hb3⟩
  let e4 : counterexampleBasis.basicInterdepArcs := ⟨4, hb4⟩
  have huniv : (Finset.univ : Finset counterexampleBasis.basicInterdepArcs) = {e3, e4} := by
    ext ⟨e, he⟩
    have he' := he
    rw [counterexample_basicInterdepArcs_eq, Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl <;> simp [e3, e4]
  have hempty : IsEmpty counterexampleBasis.basicSlacks :=
    ⟨fun ⟨t, ht⟩ ↦ by rw [counterexample_basicSlacks_eq] at ht; exact Finset.notMem_empty _ ht⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    LidNetwork.BasisPartition.basisDMatrix_apply₂₁, Fintype.sum_empty, add_zero,
    LidNetwork.BasisPartition.basicInterdepVec_inl]
  rw [huniv, Finset.sum_pair (fun h ↦ by
    have hval := congrArg Subtype.val h; dsimp [e3, e4] at hval; exact absurd hval (by decide))]
  simp only [e3, e4, LidNetwork.linkingMatrix_apply, counterexampleLidNetwork_parent,
    counterexampleLidNetwork_child, counterexampleLidNetwork_alpha]
  norm_num; ring

private lemma counterexample_treeDelta_three_eq_four
    (C : (counterexampleLidNetwork.arcSubgraph
      counterexampleBasis.basicIndepArcs).ConnectedComponent) :
    counterexampleLidNetwork.treeDelta counterexampleBasis.basicIndepArcs C 3 =
      counterexampleLidNetwork.treeDelta counterexampleBasis.basicIndepArcs C 4 := by
  classical
  let G := counterexampleLidNetwork.arcSubgraph counterexampleBasis.basicIndepArcs
  obtain ⟨w, hw⟩ := counterexampleLidNetwork.connectedComponentOf_surjective
    counterexampleBasis.basicIndepArcs C
  have hr {e : Fin 5} (he : e ∈ counterexampleBasis.basicIndepArcs) :
      G.Reachable (counterexampleLidNetwork.graph.src e) (counterexampleLidNetwork.graph.tgt e) :=
    ((counterexampleLidNetwork.graph.restrictGraph_isLink _ e _ _).mpr
      ⟨he, .inl ⟨rfl, rfl⟩⟩).reachable
  have h01 := hr (counterexample_basicIndepArcs_mem.mpr (.inl rfl))
  have h23 := hr (counterexample_basicIndepArcs_mem.mpr (.inr rfl))
  rw [counterexampleLidNetwork_src, counterexampleLidNetwork_tgt] at h01 h23
  change G.Reachable 0 1 at h01; change G.Reachable 2 3 at h23
  have hsrc : ((0 : Fin 4) ∈ V(C.1)) ↔ ((1 : Fin 4) ∈ V(C.1)) := by
    rw [← hw, Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ w),
      Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ w)]
    exact ⟨fun h ↦ h.trans h01, fun h ↦ h.trans h01.symm⟩
  have htgt : ((2 : Fin 4) ∈ V(C.1)) ↔ ((3 : Fin 4) ∈ V(C.1)) := by
    rw [← hw, Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ w),
      Graph.mem_vertexSet_connectedComponentOf_iff (Set.mem_univ w)]
    exact ⟨fun h ↦ h.trans h23, fun h ↦ h.trans h23.symm⟩
  simp only [LidNetwork.treeDelta_apply, counterexampleLidNetwork_src, counterexampleLidNetwork_tgt]
  change (if (0 : Fin 4) ∈ V(C.1) then (1 : ℝ) else 0) -
      (if (2 : Fin 4) ∈ V(C.1) then (1 : ℝ) else 0) =
    (if (1 : Fin 4) ∈ V(C.1) then (1 : ℝ) else 0) -
      (if (3 : Fin 4) ∈ V(C.1) then (1 : ℝ) else 0)
  rw [hsrc, htgt]

private lemma counterexample_D_row_inl (C₀ : (counterexampleLidNetwork.arcSubgraph
    counterexampleBasis.basicIndepArcs).ConnectedComponent)
    (C : counterexampleBasis.otherComponents C₀) (Δx : Fin 5 → ℝ) (Δs : Fin 1 → ℝ) :
    ((counterexampleBasis.basisDMatrix C₀) *ᵥ
      counterexampleBasis.basicInterdepVec Δx Δs) (.inl C) =
      counterexampleLidNetwork.treeDelta counterexampleBasis.basicIndepArcs C.1 3 *
        (Δx 3 + Δx 4) := by
  have hb3 : (3 : Fin 5) ∈ counterexampleBasis.basicInterdepArcs := by
    rw [counterexample_basicInterdepArcs_eq]; decide
  have hb4 : (4 : Fin 5) ∈ counterexampleBasis.basicInterdepArcs := by
    rw [counterexample_basicInterdepArcs_eq]; decide
  let e3 : counterexampleBasis.basicInterdepArcs := ⟨3, hb3⟩
  let e4 : counterexampleBasis.basicInterdepArcs := ⟨4, hb4⟩
  have huniv : (Finset.univ : Finset counterexampleBasis.basicInterdepArcs) = {e3, e4} := by
    ext ⟨e, he⟩
    have he' := he
    rw [counterexample_basicInterdepArcs_eq, Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl <;> simp [e3, e4]
  rw [counterexampleBasis.basisDMatrix_mulVec_inl]
  rw [huniv, Finset.sum_pair (fun h ↦ by
    have hval := congrArg Subtype.val h; dsimp [e3, e4] at hval; exact absurd hval (by decide))]
  simp only [e3, e4, LidNetwork.BasisPartition.basicInterdepVec_inl]
  rw [counterexample_treeDelta_three_eq_four C.1]; ring

/-- Genuine-carrier counterexample to the literal `sec_simplex.tex` line 114 slack-enter rule:
on `counterexampleLidNetwork` (`5 > 4 > 1`, connected graph with independent spanning tree
`{0, 1, 2}`, verified in `counterexampleLidNetwork_standing_assumptions`) and valid basis
`counterexampleBasis` (`.inr 0 ∈ counterexampleBasis.L`) with feasible basic solution
`(![1, 0, 1, 2, 2], ![0])`:
- `literalPivotPerturbVec C₀ (.inr 0)` (`+1` at `0`) admits the flow-conserving solution
  `(![1 / 2, 0, -1 / 2, -1 / 2, 1 / 2], ![1])`,
- every `(Δx, Δs)` solving `(counterexampleBasis.basisDMatrix C₀) *ᵥ basicInterdepVec Δx Δs =
  literalPivotPerturbVec C₀ (.inr 0)` with `Δs 0 = 1` fails `IsPivotDirection (.inr 0)` and
  violates `constraintMatrix *ᵥ Sum.elim (x₀ + θ • Δx) (s₀ + θ • Δs) = rhs` (linking residual
  `2 * θ ≠ 0`) for every `θ ≠ 0`,
- whereas repaired `pivotPerturbVec C₀ (.inr 0)` (`-1` at `0`) has unique unit pivot direction
  `(![-1 / 2, 0, 1 / 2, 1 / 2, -1 / 2], ![1])` preserving `IsLidBFeasible` at `θ = 1`. -/
theorem exists_slack_pivot_literalPerturb_infeasible
    (C₀ : (counterexampleLidNetwork.arcSubgraph
      counterexampleBasis.basicIndepArcs).ConnectedComponent) :
    (.inr 0 : Var (Fin 5) (Fin 1)) ∉ counterexampleBasis.B ∧
    counterexampleBasis.IsBasicAssignment ![1, 0, 1, 2, 2] ![0] ∧
    (counterexampleLidNetwork.incMatrix *ᵥ ![1 / 2, 0, -1 / 2, -1 / 2, 1 / 2] = 0 ∧
      (counterexampleBasis.basisDMatrix C₀) *ᵥ
        counterexampleBasis.basicInterdepVec ![1 / 2, 0, -1 / 2, -1 / 2, 1 / 2] ![1] =
        counterexampleBasis.literalPivotPerturbVec C₀ (.inr 0)) ∧
    (∀ Δx : Fin 5 → ℝ, ∀ Δs : Fin 1 → ℝ,
      (counterexampleBasis.basisDMatrix C₀) *ᵥ counterexampleBasis.basicInterdepVec Δx Δs =
        counterexampleBasis.literalPivotPerturbVec C₀ (.inr 0) →
      Δs 0 = 1 →
      ¬ counterexampleBasis.IsPivotDirection (.inr 0) Δx Δs ∧
      ∀ θ : ℝ, θ ≠ 0 →
        (counterexampleLidNetwork.constraintMatrix *ᵥ
          Sum.elim (![1, 0, 1, 2, 2] + θ • Δx) (![0] + θ • Δs)) (.inr 0) -
            counterexampleLidNetwork.rhs (.inr 0) = 2 * θ ∧
        counterexampleLidNetwork.constraintMatrix *ᵥ
          Sum.elim (![1, 0, 1, 2, 2] + θ • Δx) (![0] + θ • Δs) ≠
            counterexampleLidNetwork.rhs) ∧
    (counterexampleBasis.IsPivotDirection (.inr 0) ![-1 / 2, 0, 1 / 2, 1 / 2, -1 / 2] ![1] ∧
      (counterexampleBasis.basisDMatrix C₀) *ᵥ
        counterexampleBasis.basicInterdepVec ![-1 / 2, 0, 1 / 2, 1 / 2, -1 / 2] ![1] =
        counterexampleBasis.pivotPerturbVec C₀ (.inr 0) ∧
      counterexampleLidNetwork.IsLidBFeasible
        (![1, 0, 1, 2, 2] + (1 : ℝ) • ![-1 / 2, 0, 1 / 2, 1 / 2, -1 / 2])
        (![0] + (1 : ℝ) • ![1])) := by
  have hbas : counterexampleBasis.IsBasicAssignment ![1, 0, 1, 2, 2] ![0] := by
    rw [LidNetwork.BasisPartition.isBasicAssignment_iff]
    refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩
    · rw [counterexampleBasis_L] at hv
      rcases v with e | t
      · fin_cases e <;> simp at hv ⊢
      · have ht : t = 0 := Fin.eq_zero t; subst ht; simp
    · rw [LidNetwork.BasisPartition.mem_upperArcs, counterexampleBasis_U] at he
      exact (Finset.notMem_empty _ he).elim
  have hAx₀ : counterexampleLidNetwork.constraintMatrix *ᵥ Sum.elim ![1, 0, 1, 2, 2] ![0] =
      counterexampleLidNetwork.rhs :=
    ((LidNetwork.isLidBFeasible_iff _ _ _).mp
      counterexampleLidNetwork_standing_assumptions.2.2.2.2.2).1
  have hnotB : (.inr 0 : Var (Fin 5) (Fin 1)) ∉ counterexampleBasis.B := by
    rw [counterexampleBasis_B]; decide
  refine ⟨hnotB, hbas, ⟨?_, ?_⟩, fun Δx Δs hD hΔs ↦ ?_, ⟨?_, ?_, ?_⟩⟩
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, LidNetwork.incMatrix_apply,
        counterexampleLidNetwork_src, counterexampleLidNetwork_tgt] <;> norm_num
  · ext (C | t)
    · rw [counterexample_D_row_inl, counterexampleBasis.literalPivotPerturbVec_inr_inl]; norm_num
    · have ht : t = 0 := Fin.eq_zero t; subst ht
      rw [counterexample_D_row_inr, counterexampleBasis.literalPivotPerturbVec_inr_inr]
      norm_num
  · have hrow := congrFun hD (.inr 0)
    simp only [counterexample_D_row_inr, counterexampleBasis.literalPivotPerturbVec_inr_inr,
      ↓reduceIte] at hrow
    have hres (θ : ℝ) : (counterexampleLidNetwork.constraintMatrix *ᵥ
        Sum.elim (![1, 0, 1, 2, 2] + θ • Δx) (![0] + θ • Δs)) (.inr 0) -
        counterexampleLidNetwork.rhs (.inr 0) = 2 * θ := by
      rw [counterexampleLidNetwork.constraintMatrix_def, Matrix.fromBlocks_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec]
      simp only [Sum.elim_inr, Pi.add_apply, LidNetwork.rhs_inr, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five, LidNetwork.linkingMatrix_apply, counterexampleLidNetwork_parent,
        counterexampleLidNetwork_child, counterexampleLidNetwork_alpha,
        counterexampleLidNetwork_beta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num
      have h4 : Δx 4 = Δx 3 + 1 := by linarith
      rw [h4, hΔs]; ring
    refine ⟨fun hdir ↦ ?_, fun θ hθ ↦ ⟨hres θ, fun heq ↦ ?_⟩⟩
    · have heq := congrFun (hdir.constraintMatrix_mulVec_add_smul hAx₀ 1) (.inr 0)
      have hr1 := hres 1; rw [heq, sub_self, mul_one] at hr1; norm_num at hr1
    · have hr := hres θ; rw [heq, sub_self] at hr; exact hθ (by linarith)
  · rw [counterexampleBasis.isPivotDirection_iff]
    refine ⟨?_, by simp, fun v hv hne ↦ ?_⟩
    · rw [counterexampleLidNetwork.constraintMatrix_def, Matrix.fromBlocks_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, Matrix.one_mulVec]
      refine funext fun x ↦ ?_
      rcases x with i | t
      · simp only [Sum.elim_inl, Pi.zero_apply]
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, LidNetwork.incMatrix_apply,
            counterexampleLidNetwork_src, counterexampleLidNetwork_tgt] <;> norm_num
      · have ht : t = 0 := Fin.eq_zero t; subst ht
        simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_five, LidNetwork.linkingMatrix_apply, counterexampleLidNetwork_parent,
          counterexampleLidNetwork_child, counterexampleLidNetwork_alpha,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
    · rw [counterexampleBasis_B] at hv
      rcases v with e | t
      · fin_cases e <;> simp at hv ⊢
      · have ht : t = 0 := Fin.eq_zero t; subst ht; exact (hne rfl).elim
  · ext (C | t)
    · rw [counterexample_D_row_inl, counterexampleBasis.pivotPerturbVec_inr_inl]; norm_num
    · have ht : t = 0 := Fin.eq_zero t; subst ht
      rw [counterexample_D_row_inr, counterexampleBasis.pivotPerturbVec_inr_inr]
      norm_num
  · rw [LidNetwork.isLidBFeasible_iff,
      counterexampleLidNetwork.constraintMatrix_mulVec_elim_eq_rhs_iff]
    refine ⟨⟨?_, fun t ↦ ?_⟩, fun e ↦ ?_, fun t ↦ ?_⟩
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, LidNetwork.incMatrix_apply,
          counterexampleLidNetwork_src, counterexampleLidNetwork_tgt,
          counterexampleLidNetwork_supply] <;> norm_num
    · have ht : t = 0 := Fin.eq_zero t; subst ht
      simp; norm_num
    · simp only [counterexampleLidNetwork_cap]
      fin_cases e <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul,
        WithTop.coe_le_coe] <;> constructor <;> norm_num
    · have ht : t = 0 := Fin.eq_zero t; subst ht; simp

end Papers.arxiv_2102_05248
