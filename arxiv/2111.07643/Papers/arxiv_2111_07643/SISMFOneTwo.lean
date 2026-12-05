module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2111_07643.MomentElimination
public import Papers.arxiv_2111_07643.SISMasterODEs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SIS First- and Second-Order Mean-Field Models, Bifurcations, and Steady States

Formalization of Section `\ref{sec:MFSIS}` (`\ref{sec:First-order}` and
`\ref{sec:Second-order}`), Figure `\ref{fig:overview}` (right column), Section
`\ref{sec:Comparison}` (`C_{II}^* → ∞` divergence), and Appendix `\ref{sec:ss12}`
(`\eqref{eq:SS2homkap}`–`\eqref{eq:sscorrs2hetkap}`) of Bert Wuyts and Jan Sieber, *"Mean-field
models of dynamics on networks via moment closure: an automated procedure"* (`arXiv:2111.07643`).

## Main declarations

* `Papers.arxiv_2111_07643.sisMF1RHS`, `sisMF1_closure_of_zeroMarkov`,
  `hasDerivAt_sisMF1_of_zeroMarkov`, `sisMF1_steadyStates_iff`, `sisMF1_transcritical_deriv`
* `Papers.arxiv_2111_07643.sisHomMF2Elimination`, `sisHomMF2_eliminated_ode`,
  `hasDerivAt_sisHomMF2_eliminated`, `figOverview_right_mf2_ode`,
  `hasDerivAt_figOverview_right_mf2`, `sisHomMF2RHS`, `hasDerivAt_sisHomMF2_of_oneMarkov`,
  `sisHomMF2_steadyState_eq_zero`, `sisHomMF2_endemic_admissible`,
  `sisHomMF2_jacobian_zero_det`, `counterexample_literal_SS2homkap_gamma_ne_one`,
  `sisHomMF2_CII`, `sisHomMF2_CSI`, `sisHomMF2_CSS`, `sisHomMF2_corrs`,
  `tendsto_sisHomMF2_CII_atTop`
* `Papers.arxiv_2111_07643.sum_motifCount_edge_sis_het`, `sisHetMF2UnnormRHS`,
  `hasDerivAt_sisHetMF2_unnorm_of_oneMarkov`, `sisHetMF2RHS`,
  `hasDerivAt_sisHetMF2_of_oneMarkov`, `sisHetMF2_steadyState_eq_zero`,
  `sisHetMF2_endemic_admissible`, `sisHetMF2_third_root_inadmissible`,
  `counterexample_SS2hetkap_missing_first_coord`, `sisHetMF2_CII`, `sisHetMF2_CSI`,
  `sisHetMF2_corrs`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:First-order}` (`\eqref{eq:clos1sis}`, `\eqref{eq:mf1:sis}`) and Appendix
    `\ref{sec:ss12}` (MF1).
  - Section `\ref{sec:Second-order}` (`\eqref{eq:siscons1}`–`\eqref{eq:mf2:sis:1}`,
    `\eqref{eq:alginvSIS2het}`–`\eqref{eq:mf2:sis:het2}`), Figure `\ref{fig:overview}` (right),
    Section `\ref{sec:Comparison}` (`C_{II}^* → ∞`), and Appendix `\ref{sec:ss12}`
    (`\eqref{eq:SS2homkap}`–`\eqref{eq:sscorrs2hetkap}`).

## Formalization Notes

- Compiled `\eqref{eq:SS2homkap}` (line 2467) hardcodes `γ = 1` in two spots of `[[IS]]*` while
  keeping `γ` in `[[I]]*`, failing `γ [[I]]* = κ β [[IS]]*` for `γ ≠ 1`
  (`counterexample_literal_SS2homkap_gamma_ne_one`).
- Compiled `\eqref{eq:SS2hetkap}` (lines 2482–2483) drops `(` and the first coordinate
  `[[I]]* = (√β (κ + 1) - √(β (κ - 1)² + 4 γ)) / (2 √β)`, printing only `(⟦II⟧*, ⟦IS⟧*)`
  before `)` (`counterexample_SS2hetkap_missing_first_coord`).
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

open Filter Matrix ProbabilityTheory
open scoped Topology

/-! ### 1. SIS First-Order Mean-Field Model (MF1, `\ref{sec:First-order}`) -/

section SISMF1

/-- Closed normalized MF1 ODE vector field `\eqref{eq:mf1:sis}`:
`f(u) = β κ u (1 - u) - γ u`. -/
def sisMF1RHS (β γ κ u : ℝ) : ℝ := β * κ * u * (1 - u) - γ * u

private lemma expectedNorm_node_sum {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) {P₀ : (V → Fin 2) → ℝ}
    (hP₀ : IsProbDist P₀) (hr : r.HasNonnegOffDiag) {t : ℝ} (ht : 0 ≤ t) :
    expectedNormMotifCount G r P₀ t (nodeMotif 0) +
      expectedNormMotifCount G r P₀ t (nodeMotif 1) = 1 := by
  have hP := isProbDist_probDistAt G hr hP₀ ht
  have hc1 : 0 < unlabeledCount G (⊤ : SimpleGraph (Fin 1)) := by
    rw [unlabeledCount_complete_one]; exact Fintype.card_pos
  rw [expectedNormMotifCount_def, expectedNormMotifCount_def, expectedObs_def, expectedObs_def,
    ← Finset.sum_add_distrib]
  have h1 : ∀ X : V → Fin 2, normMotifCount G X (nodeMotif 0) +
      normMotifCount G X (nodeMotif 1) = 1 := fun X ↦ by
    have hs := sum_normMotifCount_eq_one G X (⊤ : SimpleGraph (Fin 1)) hc1
    let eq1 : Fin 2 ≃ (Fin 1 → Fin 2) :=
      ⟨fun a _ ↦ a, fun f ↦ f 0, fun _ ↦ rfl,
        fun f ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]⟩
    rw [← eq1.sum_comp, Fin.sum_univ_two] at hs
    have e0 : (⟨(⊤ : SimpleGraph (Fin 1)), eq1 0⟩ : Motif 1 2) = nodeMotif 0 := by
      ext p q <;> [rfl; exact by rw [Subsingleton.elim p 0]; rfl]
    have e1 : (⟨(⊤ : SimpleGraph (Fin 1)), eq1 1⟩ : Motif 1 2) = nodeMotif 1 := by
      ext p q <;> [rfl; exact by rw [Subsingleton.elim p 0]; rfl]
    simpa [e0, e1] using hs
  have hsum_term : (∑ X : V → Fin 2,
      (normMotifCount G X (nodeMotif 0) * probDistAt G r P₀ t X +
        normMotifCount G X (nodeMotif 1) * probDistAt G r P₀ t X)) =
      ∑ X : V → Fin 2, probDistAt G r P₀ t X := by
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [← add_mul, h1 X, one_mul]
  rw [hsum_term, hP.sum_eq_one]

/-- **MF1 closure (`\eqref{eq:clos1sis}`)**: under `d = 0` global Markov + spatial homogeneity on
`P = probDistAt G (sisRates β γ) P₀ t`, `⟨[[IS]]⟩ = ⟨[[I]]⟩ (1 - ⟨[[I]]⟩)` and
`⟨[IS]⟩ = (κ / N) ⟨[I]⟩ (N - ⟨[I]]⟩)`. -/
theorem sisMF1_closure_of_zeroMarkov {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t) {κ : ℝ}
    (hK2 : (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) = κ * (Fintype.card V : ℝ))
    (hpos : 0 < unlabeledCount G (⊤ : SimpleGraph (Fin 2)))
    (hHom : IsSpatiallyHomogeneous G (probDistAt G (sisRates β γ) P₀ t) 2)
    (hGM : ∀ ι : Fin 2 ↪ V, graphOccursAt G (⊤ : SimpleGraph (Fin 2)) ι →
      IsGlobalMarkov ((⊤ : SimpleGraph (Fin 2)).graphPower 0)
        (configCondIndep (isProbDist_motifMarginalLaw
          (isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht) ι))) :
    expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) =
        expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) *
          (1 - expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1)) ∧
      expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) =
        (κ / (Fintype.card V : ℝ)) * expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) *
          ((Fintype.card V : ℝ) - expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1)) := by
  classical
  have hr := hasNonnegOffDiag_sisRates hβ hγ
  have hP := isProbDist_probDistAt G hr hP₀ ht
  obtain ⟨ι₀, hι₀⟩ := exists_graphOccursAt_of_pos hpos
  have hPι := isProbDist_motifMarginalLaw hP ι₀
  have hGM0 := hGM ι₀ hι₀
  rw [SimpleGraph.graphPower_zero] at hGM0
  have hbot : (⊥ : SimpleGraph (Fin 2)).Separates {0} {1} ∅ := by
    intro _ ha _ hb p; cases p with
    | nil => exact (Set.disjoint_left.mp (Set.disjoint_singleton.mpr (by decide)) ha hb).elim
    | cons hadj _ => exact False.elim hadj
  have hci := (configCondIndep_iff_cylinderMarginal_of_disjoint hPι
    (Set.disjoint_singleton.mpr (by decide))).mp
      (hGM0 (Set.disjoint_singleton.mpr (by decide)) (Set.disjoint_empty _)
        (Set.disjoint_empty _) hbot) (edgeMotif 1 0).x
  have hp_empty : cylinderMarginal (motifMarginalLaw (probDistAt G (sisRates β γ) P₀ t) ι₀)
      ∅ (edgeMotif (1 : Fin 2) 0).x = 1 := by rw [cylinderMarginal_empty, hPι.sum_eq_one]
  rw [show ({0} : Set (Fin 2)) ∪ {1} ∪ ∅ = Set.univ from by ext q; fin_cases q <;> simp,
    Set.union_empty, Set.union_empty, cylinderMarginal_univ, hp_empty, mul_one] at hci
  have hm_eq : ∀ q : Fin 2,
      cylinderMarginal (motifMarginalLaw (probDistAt G (sisRates β γ) P₀ t) ι₀)
        ({q} : Set (Fin 2)) (edgeMotif (1 : Fin 2) 0).x =
      expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif ((edgeMotif (1 : Fin 2) 0).x q)) := by
    intro q
    let e : Fin 1 ↪ Fin 2 := ⟨![q], fun a b _ ↦ Subsingleton.elim a b⟩
    have hrng : Set.range e = {q} := by
      ext z; exact ⟨fun ⟨p, hp⟩ ↦ by rw [Subsingleton.elim p 0] at hp; exact hp.symm,
        fun hz ↦ ⟨0, hz.symm⟩⟩
    have hM : (edgeMotif (1 : Fin 2) 0).restrict e =
        nodeMotif ((edgeMotif (1 : Fin 2) 0).x q) := by
      apply Motif.ext
      · ext a b; simp [Subsingleton.elim a b]
      · ext a; rw [Subsingleton.elim a 0]; rfl
    rw [← hrng, cylinderMarginal_motifMarginalLaw_range_eq_motifProb, hM]
    rw [motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G _ hHom (by omega)
      (by rw [← hM]; exact unlabeledCount_restrict_pos G hpos _)
      (by rw [← hM]; exact graphOccursAt_restrict G hι₀ _)]
    rw [expectedNormMotifCount_def, expectedObs_def]
    refine Finset.sum_congr rfl fun X _ ↦ mul_comm _ _
  have h2_eq : motifMarginalLaw (probDistAt G (sisRates β γ) P₀ t) ι₀ (edgeMotif (1 : Fin 2) 0).x =
      expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) := by
    rw [motifMarginalLaw_motif_x,
      motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G _ hHom le_rfl hpos hι₀,
      expectedNormMotifCount_def, expectedObs_def]
    refine Finset.sum_congr rfl fun X _ ↦ mul_comm _ _
  rw [h2_eq, hm_eq 0, hm_eq 1] at hci
  have hsum1 := expectedNorm_node_sum G (sisRates β γ) hP₀ hr ht
  have hS : expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 0) =
      1 - expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) := by linarith
  have hnorm : expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) =
      expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) *
        (1 - expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1)) := by
    simpa [hS] using hci
  refine ⟨hnorm, ?_⟩
  rw [expectedNormMotifCount_eq_div, expectedNormMotifCount_eq_div, edgeMotif_a, nodeMotif_a,
    unlabeledCount_complete_one, hK2] at hnorm
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpos_r : (κ * (Fintype.card V : ℝ)) ≠ 0 := by rw [← hK2]; exact (Nat.cast_pos.mpr hpos).ne'
  have hκ0 : κ ≠ 0 := left_ne_zero_of_mul hpos_r
  field_simp [hκ0, hN] at hnorm ⊢; linarith

/-- Closed MF1 normalized ODE (`\eqref{eq:mf1:sis}`) from the exact master equation under `d = 0`
Markov closure. -/
theorem hasDerivAt_sisMF1_of_zeroMarkov {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {κ : ℝ}
    (hK2 : (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) = κ * (Fintype.card V : ℝ))
    (hpos : 0 < unlabeledCount G (⊤ : SimpleGraph (Fin 2)))
    (hHom : IsSpatiallyHomogeneous G (probDistAt G (sisRates β γ) P₀ t₀) 2)
    (hGM : ∀ ι : Fin 2 ↪ V, graphOccursAt G (⊤ : SimpleGraph (Fin 2)) ι →
      IsGlobalMarkov ((⊤ : SimpleGraph (Fin 2)).graphPower 0)
        (configCondIndep (isProbDist_motifMarginalLaw
          (isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht₀) ι))) :
    HasDerivAt (fun t ↦ expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1))
      (sisMF1RHS β γ κ (expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1))) t₀ := by
  have hd := (hasDerivAt_sis_I G β γ P₀ t₀).div_const (Fintype.card V : ℝ)
  have heq : (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) /
      (Fintype.card V : ℝ)) =
      fun t ↦ expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) := by
    ext t; rw [expectedNormMotifCount_eq_div, nodeMotif_a, unlabeledCount_complete_one]
  rw [heq] at hd
  refine hd.congr_deriv ?_
  have hcl := (sisMF1_closure_of_zeroMarkov G hβ hγ hP₀ ht₀ hK2 hpos hHom hGM).2
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcl, expectedNormMotifCount_eq_div, nodeMotif_a, unlabeledCount_complete_one, sisMF1RHS]
  field_simp [hN]; ring

/-- Steady states of MF1 (`\ref{sec:First-order}`): `0` and `1 - γ / (κ β)`. -/
theorem sisMF1_steadyStates_iff {β γ κ : ℝ} (hκβ : κ * β ≠ 0) (u : ℝ) :
    sisMF1RHS β γ κ u = 0 ↔ u = 0 ∨ u = 1 - γ / (κ * β) := by
  have hκ : κ ≠ 0 := left_ne_zero_of_mul hκβ
  have hβ : β ≠ 0 := right_ne_zero_of_mul hκβ
  rw [sisMF1RHS]
  constructor
  · intro h
    by_cases hu : u = 0
    · exact Or.inl hu
    · right; have h1 : u * (β * κ * (1 - u) - γ) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with rfl | h2
      · exact (hu rfl).elim
      · field_simp [hκ, hβ]; linarith
  · rintro (rfl | rfl)
    · simp
    · field_simp [hκ, hβ]; ring

/-- Transcritical bifurcation eigenvalue of MF1 at `u = 0` (`β κ - γ`) and `1 - γ / (κ β)`
(`γ - β κ`), switching stability at `β / γ = κ⁻¹`. -/
theorem sisMF1_transcritical_deriv (β γ κ u : ℝ) :
    HasDerivAt (sisMF1RHS β γ κ) (β * κ * (1 - 2 * u) - γ) u := by
  have hfun : sisMF1RHS β γ κ = fun x ↦ β * κ * x - β * κ * (x * x) - γ * x := by
    ext x; simp [sisMF1RHS]; ring
  rw [hfun]
  have hd : HasDerivAt (fun x : ℝ ↦ β * κ * x - β * κ * (x * x) - γ * x)
      ((β * κ * 1) - β * κ * (1 * u + u * 1) - γ * 1) u :=
    ((hasDerivAt_id u).const_mul (β * κ)).sub
      (((hasDerivAt_id u).mul (hasDerivAt_id u)).const_mul (β * κ)) |>.sub
      ((hasDerivAt_id u).const_mul γ)
  exact hd.congr_deriv (by ring)

end SISMF1

/-! ### 2. SIS Homogeneous MF2 (`\ref{sec:Second-order}`, `fig:overview`, `\eqref{eq:SS2homkap}`) -/

section SISHomMF2

/-- Triangle-free vanishing: if `G.CliqueFree 3`, `expectedMotifCount` of any `3`-clique motif is
`0`. -/
theorem expectedMotifCount_triangle_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3) (r : ReactionRates 2)
    (P₀ : (V → Fin 2) → ℝ) (t : ℝ) (a b c : Fin 2) :
    expectedMotifCount G r P₀ t (triangleMotif a b c) = 0 := by
  classical
  simp only [expectedMotifCount_def, expectedObs_def]
  refine Finset.sum_eq_zero fun X _ ↦ ?_
  have hc : motifCount G X (triangleMotif a b c) = 0 := by
    rw [motifCount_eq_sum]; refine Finset.sum_eq_zero fun ι _ ↦ ?_
    refine ite_eq_right_iff.mpr fun hocc ↦ False.elim ?_
    have hcl : G.IsNClique 3 (Finset.univ.map ι) := by
      refine ⟨?_, by simp⟩
      intro x hx y hy hxy
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨p, -, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨q, -, rfl⟩
      exact ((motifOccursAt_iff _ _ _ _).mp hocc).1 p q |>.mpr (fun h ↦ hxy (congrArg ι h))
    exact htf _ hcl
  simp [hc]

/-- Elimination map `x = E x̃` (`\eqref{eq:subcons}`) for homogeneous SIS MF2, eliminating
`[II] = κ [I] - [IS]` (`\eqref{eq:siscons3}`). -/
def sisHomMF2Elimination (κ : ℝ) : EliminationMap (Fin 3) (Fin 2) where
  keep := Fin.castSuccEmb
  E := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => 1
    | 2, 0 => κ | 2, 1 => -1
  c := 0
  E_keep_self j := by fin_cases j <;> rfl
  E_keep_ne j j' h := by fin_cases j <;> fin_cases j' <;> simp_all
  c_keep _ := rfl

/-- Exact eliminated unclosed homogeneous MF2 ODE (`Section \ref{sec:Second-order}` and
Figure `\ref{fig:overview}` right column at `κ = 4`). -/
theorem sisHomMF2_eliminated_ode (β γ κ : ℝ) (x : ℝ → Fin 3 → ℝ) (xTilde : ℝ → Fin 2 → ℝ)
    (xNext : Fin 2 → ℝ) (t₀ : ℝ)
    (hsub : ∀ t, x t = (sisHomMF2Elimination κ).apply (xTilde t))
    (hderiv : ∀ i : Fin 3, HasDerivAt (fun t ↦ x t i)
      ((![![-γ, β, 0], ![0, -β - γ, γ], ![0, 2 * β, -2 * γ]] *ᵥ x t₀ +
        ![![0, 0], ![β, -β], ![0, 2 * β]] *ᵥ xNext) i) t₀) :
    (HasDerivAt (fun t ↦ xTilde t 0) (-γ * xTilde t₀ 0 + β * xTilde t₀ 1) t₀) ∧
      (HasDerivAt (fun t ↦ xTilde t 1)
        (γ * κ * xTilde t₀ 0 + (-β - 2 * γ) * xTilde t₀ 1 +
          β * xNext 0 - β * xNext 1) t₀) := by
  have he := hasDerivAt_eliminated (sisHomMF2Elimination κ) (EliminationMap.id (Fin 2))
    ![![-γ, β, 0], ![0, -β - γ, γ], ![0, 2 * β, -2 * γ]]
    ![![0, 0], ![β, -β], ![0, 2 * β]]
    x xTilde xNext xNext t₀ hsub (by simp) hderiv
  refine ⟨(he 0).congr_deriv ?_, (he 1).congr_deriv ?_⟩
  · dsimp only [sisHomMF2Elimination]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]
  · dsimp only [sisHomMF2Elimination]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix, Matrix.of_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]
    ring

/-- **Figure `\ref{fig:overview}` right column** (`κ = 4`): after closing
`[SSI] = (3/4) (4 - [IS]/(N - [I])) [IS]` and `[ISI] = (3/4) [IS]^2 / (N - [I])`, the second
row becomes `4γ [I] + (-β - 2γ) [IS] + (3/4)β ((4 - [IS]/(N - [I])) [IS]) - (3/4)β [IS]^2/(N-[I])`.
-/
theorem figOverview_right_mf2_ode (β γ N : ℝ) (x : ℝ → Fin 3 → ℝ) (xTilde : ℝ → Fin 2 → ℝ)
    (t₀ : ℝ)
    (hsub : ∀ t, x t = (sisHomMF2Elimination 4).apply (xTilde t))
    (hclose : ∀ i : Fin 3, HasDerivAt (fun t ↦ x t i)
      ((![![-γ, β, 0], ![0, -β - γ, γ], ![0, 2 * β, -2 * γ]] *ᵥ x t₀ +
        ![![0, 0], ![β, -β], ![0, 2 * β]] *ᵥ
          ![((4 : ℝ) - 1) / 4 * ((4 - xTilde t₀ 1 / (N - xTilde t₀ 0)) * xTilde t₀ 1),
            ((4 : ℝ) - 1) / 4 * (xTilde t₀ 1 ^ 2 / (N - xTilde t₀ 0))]) i) t₀) :
    (HasDerivAt (fun t ↦ xTilde t 0) (-γ * xTilde t₀ 0 + β * xTilde t₀ 1) t₀) ∧
      (HasDerivAt (fun t ↦ xTilde t 1)
        (4 * γ * xTilde t₀ 0 + (-β - 2 * γ) * xTilde t₀ 1 +
          (3 / 4 : ℝ) * β * ((4 - xTilde t₀ 1 / (N - xTilde t₀ 0)) * xTilde t₀ 1) -
          (3 / 4 : ℝ) * β * (xTilde t₀ 1 ^ 2 / (N - xTilde t₀ 0))) t₀) := by
  have he := sisHomMF2_eliminated_ode β γ 4 x xTilde _ t₀ hsub hclose
  refine ⟨he.1, he.2.congr_deriv ?_⟩
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Closed normalized homogeneous MF2 ODE `\eqref{eq:mf2:sis:1}` in `(⟦I⟧, ⟦IS⟧)`. -/
noncomputable def sisHomMF2RHS (β γ κ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => -γ * x 0 + κ * β * x 1
  | 1 => γ * x 0 + (-β - 2 * γ) * x 1 +
      β * (κ - 1) * ((1 - x 1 / (1 - x 0)) * x 1 - x 1 ^ 2 / (1 - x 0))

private lemma exp_sum_linear {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ) (t : ℝ)
    {f g h : (V → Fin 2) → ℝ} (c : ℝ) (hfg : ∀ X, f X + g X = c * h X) :
    expectedObs G r P₀ t f + expectedObs G r P₀ t g = c * expectedObs G r P₀ t h := by
  simp only [expectedObs_def, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have := congrArg (· * probDistAt G r P₀ t X) (hfg X)
  linarith

private lemma sis_mf2_exp_cons_node {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t) :
    expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) +
      expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 0) = (Fintype.card V : ℝ) := by
  have hP := isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht
  have hd : ∀ X : V → Fin 2,
      (motifCount G X (nodeMotif 1) : ℝ) + (motifCount G X (nodeMotif 0) : ℝ) =
        (Fintype.card V : ℝ) := fun X ↦ by
    have hs := sum_motifCount_eq_unlabeledCount G X (⊤ : SimpleGraph (Fin 1))
    rw [unlabeledCount_complete_one] at hs
    let eq1 : Fin 2 ≃ (Fin 1 → Fin 2) :=
      ⟨fun a _ ↦ a, fun f ↦ f 0, fun _ ↦ rfl, fun f ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ rfl⟩
    rw [← eq1.sum_comp, Fin.sum_univ_two] at hs
    have e0 : (⟨(⊤ : SimpleGraph (Fin 1)), eq1 0⟩ : Motif 1 2) = nodeMotif 0 := by
      ext p q <;> [rfl; exact Subsingleton.elim p 0 ▸ rfl]
    have e1 : (⟨(⊤ : SimpleGraph (Fin 1)), eq1 1⟩ : Motif 1 2) = nodeMotif 1 := by
      ext p q <;> [rfl; exact Subsingleton.elim p 0 ▸ rfl]
    rw [e0, e1] at hs; exact_mod_cast (add_comm _ _).trans hs
  rw [expectedMotifCount_def, expectedMotifCount_def, expectedObs_def, expectedObs_def,
    ← Finset.sum_add_distrib]
  have hterm : (∑ X : V → Fin 2,
      ((motifCount G X (nodeMotif 1) : ℝ) * probDistAt G (sisRates β γ) P₀ t X +
        (motifCount G X (nodeMotif 0) : ℝ) * probDistAt G (sisRates β γ) P₀ t X)) =
      ∑ X : V → Fin 2, (Fintype.card V : ℝ) * probDistAt G (sisRates β γ) P₀ t X :=
    Finset.sum_congr rfl fun X _ ↦ by rw [← add_mul, hd X]
  rw [hterm, ← Finset.mul_sum, hP.sum_eq_one, mul_one]

private lemma sis_mf2_exp_cons_edge_I {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ)
    (κ : ℕ) (hreg : G.IsRegularOfDegree κ) :
    expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1) +
      expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) =
      (κ : ℝ) * expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) := by
  refine exp_sum_linear G (sisRates β γ) P₀ t (κ : ℝ) fun X ↦ ?_
  have hs := (sum_motifCount_edge_stub_regular G X κ hreg (edgeMotif 1 1) rfl 1).1
  rw [Fin.sum_univ_two] at hs
  have r0 : (edgeMotif (1 : Fin 2) 1).replaceLabel 1 0 = edgeMotif 1 0 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have r1 : (edgeMotif (1 : Fin 2) 1).replaceLabel 1 1 = edgeMotif 1 1 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have d1 : (edgeMotif (1 : Fin 2) 1).deleteNode 1 = nodeMotif 1 := by
    ext p q <;> [simp [Subsingleton.elim p q]; exact Subsingleton.elim p 0 ▸ rfl]
  rw [r0, r1, d1] at hs; exact_mod_cast (add_comm _ _).trans hs

private lemma sis_mf2_exp_cons_edge_S {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t : ℝ)
    (κ : ℕ) (hreg : G.IsRegularOfDegree κ) :
    expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) +
      expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 0 0) =
      (κ : ℝ) * expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 0) := by
  refine exp_sum_linear G (sisRates β γ) P₀ t (κ : ℝ) fun X ↦ ?_
  have hs := (sum_motifCount_edge_stub_regular G X κ hreg (edgeMotif 0 0) rfl 0).1
  rw [Fin.sum_univ_two] at hs
  have r0 : (edgeMotif (0 : Fin 2) 0).replaceLabel 0 0 = edgeMotif 0 0 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have r1 : (edgeMotif (0 : Fin 2) 0).replaceLabel 0 1 = edgeMotif 1 0 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have d0 : (edgeMotif (0 : Fin 2) 0).deleteNode 0 = nodeMotif 0 := by
    ext p q <;> [simp [Subsingleton.elim p q]; exact Subsingleton.elim p 0 ▸ rfl]
  rw [r0, r1, d0] at hs; exact_mod_cast (add_comm _ _).trans hs

private lemma sis_mf2_path3_norm_closure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t : ℝ} (ht : 0 ≤ t)
    (hHom : IsSpatiallyHomogeneous G (probDistAt G (sisRates β γ) P₀ t) 3)
    (hocc : 0 < unlabeledCount G (SimpleGraph.pathGraph 3))
    (hGM : ∀ ι : Fin 3 ↪ V, graphOccursAt G (SimpleGraph.pathGraph 3) ι →
      IsGlobalMarkov (SimpleGraph.pathGraph 3)
        (configCondIndep (isProbDist_motifMarginalLaw
          (isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht) ι)))
    (hS : expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 0) ≠ 0) (a c : Fin 2) :
    expectedNormMotifCount G (sisRates β γ) P₀ t (chainThreeMotif a 0 c) =
      expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif a 0) *
        expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 0 c) /
        expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 0) := by
  have hexp_eq : ∀ {m : ℕ} (M : Motif m 2),
      (∑ X : V → Fin 2, probDistAt G (sisRates β γ) P₀ t X * normMotifCount G X M) =
        expectedNormMotifCount G (sisRates β γ) P₀ t M := fun M ↦ by
    rw [expectedNormMotifCount_def, expectedObs_def]
    exact Finset.sum_congr rfl fun X _ ↦ mul_comm _ _
  have hcl := (path3_normMotif_closure G
    (isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht) hHom hocc hGM a 0 c).2
  dsimp only at hcl
  rw [hexp_eq, hexp_eq, hexp_eq, hexp_eq] at hcl
  exact hcl hS

/-- **CTMC-grounded eliminated unclosed homogeneous MF2 ODE (`Section \ref{sec:Second-order}`,
lines 1516–1524)**: on any `κ`-regular triangle-free finite graph `G`, the exact CTMC moments
`⟨[I]⟩` and `⟨[IS]⟩` satisfy `d/dt ⟨[I]⟩ = -γ ⟨[I]⟩ + β ⟨[IS]⟩` and
`d/dt ⟨[IS]⟩ = γ κ ⟨[I]⟩ + (-β - 2γ) ⟨[IS]⟩ + β ⟨[SSI]⟩ - β ⟨[ISI]⟩`. -/
theorem hasDerivAt_sisHomMF2_eliminated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℕ}
    (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3)
    (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ) :
    let x : ℝ → Fin 3 → ℝ := fun t ↦
      ![expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1),
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0),
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1)]
    let xTilde : ℝ → Fin 2 → ℝ := fun t ↦
      ![expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1),
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0)]
    let xNext : Fin 2 → ℝ :=
      ![expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 0 1),
        expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 0 1)]
    (∀ t, x t = (sisHomMF2Elimination (κ : ℝ)).apply (xTilde t)) ∧
      (HasDerivAt (fun t ↦ xTilde t 0) (-γ * xTilde t₀ 0 + β * xTilde t₀ 1) t₀) ∧
      (HasDerivAt (fun t ↦ xTilde t 1)
        (γ * (κ : ℝ) * xTilde t₀ 0 + (-β - 2 * γ) * xTilde t₀ 1 +
          β * xNext 0 - β * xNext 1) t₀) := by
  intro x xTilde xNext
  have hsub : ∀ t, x t = (sisHomMF2Elimination (κ : ℝ)).apply (xTilde t) := fun t ↦ by
    have hc := sis_mf2_exp_cons_edge_I G β γ P₀ t κ hreg
    ext i
    rw [EliminationMap.apply_def, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · dsimp [x, xTilde, sisHomMF2Elimination]; ring
    · dsimp [x, xTilde, sisHomMF2Elimination]; ring
    · dsimp [x, xTilde, sisHomMF2Elimination]; linarith
  have hderiv : ∀ i : Fin 3, HasDerivAt (fun t ↦ x t i)
      ((![![-γ, β, 0], ![0, -β - γ, γ], ![0, 2 * β, -2 * γ]] *ᵥ x t₀ +
        ![![0, 0], ![β, -β], ![0, 2 * β]] *ᵥ xNext) i) t₀ := by
    have ht001 := expectedMotifCount_triangle_eq_zero G htf (sisRates β γ) P₀ t₀ 0 0 1
    have ht011 := expectedMotifCount_triangle_eq_zero G htf (sisRates β γ) P₀ t₀ 0 1 1
    intro i; fin_cases i
    · refine (hasDerivAt_sis_I G β γ P₀ t₀).congr_deriv ?_
      simp [x, xNext, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    · refine (hasDerivAt_sis_IS G β γ P₀ t₀).congr_deriv ?_
      simp [x, xNext, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, ht001, ht011]
      ring
    · refine (hasDerivAt_sis_II G β γ P₀ t₀).congr_deriv ?_
      simp [x, xNext, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, ht011]
      ring
  exact ⟨hsub, sisHomMF2_eliminated_ode β γ (κ : ℝ) x xTilde xNext t₀ hsub hderiv⟩

/-- **CTMC-grounded Figure `\ref{fig:overview}` right-column closed MF2 ODE (`κ = 4`)**: on any
nonempty `4`-regular triangle-free finite graph `G` (such as `torusGrid L`, `4 ≤ L`), under
spatial homogeneity up to order `3`, `d = 1` Markov factorization on `P₃`, and `⟨[S]⟩ ≠ 0`,
`x̃(t) = (⟨[I]⟩(t), ⟨[IS]⟩(t))` satisfies the exact unnormalized closed ODE of Figure 1 (right). -/
theorem hasDerivAt_figOverview_right_mf2 {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (htf : G.CliqueFree 3)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hHom : IsSpatiallyHomogeneous G (probDistAt G (sisRates β γ) P₀ t₀) 3)
    (hGM : ∀ ι : Fin 3 ↪ V, graphOccursAt G (SimpleGraph.pathGraph 3) ι →
      IsGlobalMarkov (SimpleGraph.pathGraph 3)
        (configCondIndep (isProbDist_motifMarginalLaw
          (isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht₀) ι)))
    (hS : expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 0) ≠ 0) :
    let N : ℝ := Fintype.card V
    let xTilde : ℝ → Fin 2 → ℝ := fun t ↦
      ![expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1),
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0)]
    (HasDerivAt (fun t ↦ xTilde t 0) (-γ * xTilde t₀ 0 + β * xTilde t₀ 1) t₀) ∧
      (HasDerivAt (fun t ↦ xTilde t 1)
        (4 * γ * xTilde t₀ 0 + (-β - 2 * γ) * xTilde t₀ 1 +
          (3 / 4 : ℝ) * β * ((4 - xTilde t₀ 1 / (N - xTilde t₀ 0)) * xTilde t₀ 1) -
          (3 / 4 : ℝ) * β * (xTilde t₀ 1 ^ 2 / (N - xTilde t₀ 0))) t₀) := by
  intro N xTilde
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hP3_nat := path3_eq_regular_triangleFree G 4 hreg htf
  have hoccP3 : 0 < unlabeledCount G (SimpleGraph.pathGraph 3) := by
    rw [hP3_nat]; exact Nat.mul_pos (by decide) Fintype.card_pos
  have hK2 : (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) = 4 * N := by
    rw [unlabeledCount_complete_two_eq_sum_degree,
      show (∑ v : V, G.degree v) = 4 * Fintype.card V from by
        simp_rw [hreg _, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]]
    push_cast; rfl
  have hP3 : (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) = 12 * N := by
    rw [hP3_nat]; push_cast; ring
  have hS_norm : expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 0) ≠ 0 := by
    rw [expectedNormMotifCount_eq_div, nodeMotif_a, unlabeledCount_complete_one]
    exact div_ne_zero hS hN_ne
  have hSSI_n := sis_mf2_path3_norm_closure G hβ hγ hP₀ ht₀ hHom hoccP3 hGM hS_norm 0 1
  have hISI_n := sis_mf2_path3_norm_closure G hβ hγ hP₀ ht₀ hHom hoccP3 hGM hS_norm 1 1
  have h01_eq : expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 0 1) =
      expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) :=
    expectedMotifCount_edge_zero_one G (sisRates β γ) P₀ t₀
  simp only [expectedNormMotifCount_eq_div, chainThreeMotif_a, edgeMotif_a, nodeMotif_a,
    unlabeledCount_complete_one, hK2, hP3, h01_eq] at hSSI_n hISI_n
  have hc_node := sis_mf2_exp_cons_node G hβ hγ hP₀ ht₀
  have hc_edgeS := sis_mf2_exp_cons_edge_S G β γ P₀ t₀ 4 hreg
  have hS_sub : N - expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1) =
      expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 0) := by dsimp [N]; linarith
  have h00_eq : expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 0 0) =
      4 * expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 0) -
        expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) := by
    push_cast at hc_edgeS; linarith
  have hSSI : expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 0 1) =
      (3 / 4 : ℝ) * ((4 - expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) /
        (N - expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1))) *
        expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0)) := by
    rw [h00_eq] at hSSI_n
    rw [hS_sub]
    dsimp [N] at hSSI_n hN_ne ⊢
    field_simp [hN_ne, hS] at hSSI_n ⊢
    nlinarith
  have hISI : expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 0 1) =
      (3 / 4 : ℝ) * (expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) ^ 2 /
        (N - expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1))) := by
    rw [hS_sub]
    dsimp [N] at hISI_n hN_ne ⊢
    field_simp [hN_ne, hS] at hISI_n ⊢
    nlinarith
  have helim := (hasDerivAt_sisHomMF2_eliminated G hreg htf β γ P₀ t₀).2
  refine ⟨helim.1, helim.2.congr_deriv ?_⟩
  dsimp only [xTilde, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hSSI, hISI]; push_cast; ring

/-- **CTMC-grounded normalized homogeneous MF2 closed ODE (`\eqref{eq:mf2:sis:1}`,
lines 1554–1562)**: on any nonempty `κ`-regular (`2 ≤ κ`) triangle-free finite graph `G`, under
spatial homogeneity up to order `3`, `d = 1` Markov factorization on `P₃`, and `⟨⟦S⟧⟩ ≠ 0`,
`y(t) = (⟨⟦I⟧⟩(t), ⟨⟦IS⟧⟩(t))` satisfies
`HasDerivAt (fun t ↦ y t j) (sisHomMF2RHS β γ κ (y t₀) j) t₀`. -/
theorem hasDerivAt_sisHomMF2_of_oneMarkov {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℕ} (hκ : 2 ≤ κ)
    (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hHom : IsSpatiallyHomogeneous G (probDistAt G (sisRates β γ) P₀ t₀) 3)
    (hGM : ∀ ι : Fin 3 ↪ V, graphOccursAt G (SimpleGraph.pathGraph 3) ι →
      IsGlobalMarkov (SimpleGraph.pathGraph 3)
        (configCondIndep (isProbDist_motifMarginalLaw
          (isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht₀) ι)))
    (hS : expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 0) ≠ 0) :
    let y : ℝ → Fin 2 → ℝ := fun t ↦
      ![expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1),
        expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0)]
    ∀ j : Fin 2, HasDerivAt (fun t ↦ y t j) (sisHomMF2RHS β γ (κ : ℝ) (y t₀) j) t₀ := by
  intro y
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hκ0 : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP3_nat := path3_eq_regular_triangleFree G κ hreg htf
  have hoccP3 : 0 < unlabeledCount G (SimpleGraph.pathGraph 3) := by
    rw [hP3_nat]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) Fintype.card_pos
  have hK2 : (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) = (κ : ℝ) * (Fintype.card V : ℝ) := by
    rw [unlabeledCount_complete_two_eq_sum_degree,
      show (∑ v : V, G.degree v) = κ * Fintype.card V from by
        simp_rw [hreg _, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]]
    push_cast; rfl
  have hP3 : (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) =
      (κ : ℝ) * ((κ : ℝ) - 1) * (Fintype.card V : ℝ) := by
    rw [hP3_nat, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have h01_norm : expectedNormMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 0 1) =
      expectedNormMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) := by
    simp only [expectedNormMotifCount_eq_div, edgeMotif_a,
      expectedMotifCount_edge_zero_one G (sisRates β γ) P₀ t₀]
  have hSSI_n := sis_mf2_path3_norm_closure G hβ hγ hP₀ ht₀ hHom hoccP3 hGM hS 0 1
  have hISI_n := sis_mf2_path3_norm_closure G hβ hγ hP₀ ht₀ hHom hoccP3 hGM hS 1 1
  rw [h01_norm] at hSSI_n hISI_n
  have hc_node := expectedNorm_node_sum G (sisRates β γ) hP₀ (hasNonnegOffDiag_sisRates hβ hγ) ht₀
  have hc_edgeS_u := sis_mf2_exp_cons_edge_S G β γ P₀ t₀ κ hreg
  have hc_edgeS : expectedNormMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 0 0) =
      expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 0) -
        expectedNormMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) := by
    simp only [expectedNormMotifCount_eq_div, edgeMotif_a, nodeMotif_a, unlabeledCount_complete_one,
      hK2]
    field_simp [hκ0, hN]; linarith
  have hS_eq : expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 0) =
      1 - expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1) := by linarith
  have helim := (hasDerivAt_sisHomMF2_eliminated G hreg htf β γ P₀ t₀).2
  intro j; match j with
  | 0 =>
    have heq0 : (fun t ↦ y t 0) = fun t ↦
        expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) / (Fintype.card V : ℝ) := by
      ext t; simp [y, expectedNormMotifCount_eq_div, nodeMotif_a, unlabeledCount_complete_one]
    rw [heq0]
    refine (helim.1.div_const (Fintype.card V : ℝ)).congr_deriv ?_
    simp only [y, sisHomMF2RHS, Matrix.cons_val_zero, Matrix.cons_val_one,
      expectedNormMotifCount_eq_div, nodeMotif_a, edgeMotif_a, unlabeledCount_complete_one, hK2]
    field_simp [hκ0, hN]
  | 1 =>
    have heq1 : (fun t ↦ y t 1) = fun t ↦
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) /
          ((κ : ℝ) * (Fintype.card V : ℝ)) := by
      ext t; simp [y, expectedNormMotifCount_eq_div, edgeMotif_a, hK2]
    rw [heq1]
    refine (helim.2.div_const ((κ : ℝ) * (Fintype.card V : ℝ))).congr_deriv ?_
    have hκ1 : (κ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : κ ≠ 1))
    have hSSI_u : expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 0 1) =
        (κ : ℝ) * ((κ : ℝ) - 1) * (Fintype.card V : ℝ) *
          expectedNormMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 0 1) := by
      rw [expectedNormMotifCount_eq_div, chainThreeMotif_a, hP3]
      field_simp [hκ0, hN, hκ1]
    have hISI_u : expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 0 1) =
        (κ : ℝ) * ((κ : ℝ) - 1) * (Fintype.card V : ℝ) *
          expectedNormMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 0 1) := by
      rw [expectedNormMotifCount_eq_div, chainThreeMotif_a, hP3]
      field_simp [hκ0, hN, hκ1]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hSSI_u, hISI_u, hSSI_n, hISI_n, hc_edgeS, hS_eq]
    have hI_u : expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1) =
        (Fintype.card V : ℝ) * expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1) := by
      rw [expectedNormMotifCount_eq_div, nodeMotif_a, unlabeledCount_complete_one]; field_simp [hN]
    have hIS_u : expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) =
        (κ : ℝ) * (Fintype.card V : ℝ) *
          expectedNormMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) := by
      rw [expectedNormMotifCount_eq_div, edgeMotif_a, hK2]; field_simp [hκ0, hN]
    rw [hI_u, hIS_u]
    dsimp only [y, sisHomMF2RHS, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1mI : 1 - expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1) ≠ 0 :=
      hS_eq ▸ hS
    field_simp [hκ0, hN, h1mI]; ring

/-- Normalized steady state `(⟦I⟧*, ⟦IS⟧*)` of homogeneous MF2 (`\eqref{eq:SS2homkap}` repaired for
general `γ`). -/
noncomputable def sisHomMF2Endemic (β γ κ : ℝ) : Fin 2 → ℝ
  | 0 => 1 - (κ - 1) / (κ * β * (κ - 1) / γ - 1)
  | 1 => (β * (κ - 1) - γ) / (β * (κ * β * (κ - 1) / γ - 1))

/-- Exact zero-residual proof for `(0, 0)` and `sisHomMF2Endemic β γ κ` (`κ ≠ 1`) in
`\eqref{eq:mf2:sis:1}`. -/
theorem sisHomMF2_steadyState_eq_zero {β γ κ : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hκ1 : κ - 1 ≠ 0) (hden : κ * β * (κ - 1) / γ - 1 ≠ 0) :
    sisHomMF2RHS β γ κ 0 = 0 ∧ sisHomMF2RHS β γ κ (sisHomMF2Endemic β γ κ) = 0 := by
  set D : ℝ := κ * β * (κ - 1) - γ
  have hD : D ≠ 0 := fun h ↦ hden <| by
    rw [sub_eq_zero, div_eq_one_iff_eq hγ]; dsimp [D] at h; linarith
  have h1 : κ * β * (κ - 1) / γ - 1 = D / γ := by dsimp [D]; field_simp [hγ]
  have hu0 : sisHomMF2Endemic β γ κ 0 = κ * (β * (κ - 1) - γ) / D := by
    dsimp [sisHomMF2Endemic]; rw [h1]; field_simp [hγ, hD]; dsimp [D]; ring
  have h1u : 1 - sisHomMF2Endemic β γ κ 0 = γ * (κ - 1) / D := by
    rw [hu0]; field_simp [hD]; dsimp [D]; ring
  have hv0 : sisHomMF2Endemic β γ κ 1 = γ * (β * (κ - 1) - γ) / (β * D) := by
    dsimp [sisHomMF2Endemic]; rw [h1]; field_simp [hβ, hγ, hD]
  refine ⟨funext fun i ↦ by fin_cases i <;> simp [sisHomMF2RHS], funext fun i ↦ ?_⟩
  fin_cases i
  · dsimp [sisHomMF2RHS]
    rw [hu0, hv0]; field_simp [hβ, hD]; ring
  · dsimp [sisHomMF2RHS]
    rw [h1u, hu0, hv0]
    field_simp [hβ, hγ, hκ1, hD]; ring

/-- **Admissibility of the homogeneous MF2 endemic steady state** for `2 ≤ κ`, `0 < β`, `0 < γ`:
`0 < ⟦I⟧* < 1` and `0 < ⟦IS⟧* < ⟦I⟧*` iff `γ < β * (κ - 1)` (i.e. `β / γ > (κ - 1)⁻¹`). -/
theorem sisHomMF2_endemic_admissible {β γ κ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hκ : 2 ≤ κ)
    (hthr : γ < β * (κ - 1)) :
    0 < sisHomMF2Endemic β γ κ 0 ∧ sisHomMF2Endemic β γ κ 0 < 1 ∧
      0 < sisHomMF2Endemic β γ κ 1 ∧ sisHomMF2Endemic β γ κ 1 < sisHomMF2Endemic β γ κ 0 := by
  have hκ1 : 0 < κ - 1 := by linarith
  have hden : 1 < κ * β * (κ - 1) / γ := by
    rw [lt_div_iff₀ hγ]
    nlinarith [mul_lt_mul_of_pos_left hthr (by linarith : 0 < κ)]
  have hden0 : 0 < κ * β * (κ - 1) / γ - 1 := sub_pos.mpr hden
  set D : ℝ := κ * β * (κ - 1) - γ
  have hD : D ≠ 0 := by
    have : γ < κ * β * (κ - 1) := by rw [lt_div_iff₀ hγ] at hden; linarith
    dsimp [D]; linarith
  have h1 : κ * β * (κ - 1) / γ - 1 = D / γ := by dsimp [D]; field_simp [hγ.ne']
  have hlt1 : sisHomMF2Endemic β γ κ 0 < 1 := by
    dsimp [sisHomMF2Endemic]; linarith [div_pos hκ1 hden0]
  have hpos0 : 0 < sisHomMF2Endemic β γ κ 0 := by
    dsimp [sisHomMF2Endemic]
    rw [sub_pos, div_lt_one hden0]
    have hmul : (κ - 1) * γ < (κ - 1) * (κ * β) := mul_lt_mul_of_pos_left (by nlinarith) hκ1
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hγ]
    nlinarith
  have hpos1 : 0 < sisHomMF2Endemic β γ κ 1 := by
    dsimp [sisHomMF2Endemic]
    exact div_pos (sub_pos.mpr hthr) (mul_pos hβ hden0)
  have hlt01 : sisHomMF2Endemic β γ κ 1 < sisHomMF2Endemic β γ κ 0 := by
    have hrel : sisHomMF2Endemic β γ κ 1 = γ / (κ * β) * sisHomMF2Endemic β γ κ 0 := by
      dsimp [sisHomMF2Endemic]; rw [h1]
      field_simp [hβ.ne', hγ.ne', hD, (by linarith : κ ≠ 0)]; dsimp [D]; ring
    rw [hrel]; have hfrac : γ / (κ * β) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    nlinarith
  exact ⟨hpos0, hlt1, hpos1, hlt01⟩

/-- **Jacobian determinant & bifurcation at `(0, 0)`** (`Section \ref{sec:Second-order}`):
the linearization of `sisHomMF2RHS β γ κ` at `(0, 0)` has matrix
`![![-γ, κ β], ![γ, β (κ - 2) - 2 γ]]` and determinant `2 γ (γ - β (κ - 1))`, switching sign
at `β / γ = (κ - 1)⁻¹`. -/
theorem sisHomMF2_jacobian_zero_det (β γ κ : ℝ) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := ![![-γ, κ * β], ![γ, β * (κ - 2) - 2 * γ]]
    J.det = 2 * γ * (γ - β * (κ - 1)) ∧ J.trace = β * (κ - 2) - 3 * γ := by
  intro J
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two]; simp [J]; ring
  · rw [Matrix.trace_fin_two]; simp [J]; ring

/-- **Erratum witness for literal `\eqref{eq:SS2homkap}` (line 2467)**: setting `γ = 1` in the
second coordinate fails `sisHomMF2RHS 1 2 4 = 0` (`8/11 - 4/5 = -4/55 ≠ 0`). -/
theorem counterexample_literal_SS2homkap_gamma_ne_one :
    let u₀ : ℝ := 1 - ((4 : ℝ) - 1) / (4 * 1 * (4 - 1) / 2 - 1)
    let v_lit : ℝ := (1 * (4 - 1) - 1) / (1 * (1 * 4 * (4 - 1) - 1))
    sisHomMF2Endemic 1 2 4 0 = u₀ ∧
      sisHomMF2Endemic 1 2 4 1 ≠ v_lit ∧
      sisHomMF2RHS 1 2 4 ![u₀, v_lit] ≠ 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · dsimp [sisHomMF2Endemic]; norm_num
  · intro h; have h0 := congrFun h 0; dsimp [sisHomMF2RHS] at h0; norm_num at h0

/-- Steady-state correlations `C_{II}^*, C_{SI}^*, C_{SS}^*` of homogeneous MF2
(`\eqref{eq:sscorrs2homkap}`). -/
noncomputable def sisHomMF2_CII (β γ κ : ℝ) : ℝ :=
  (γ - β * κ) * (γ - β * (κ - 1) * κ) / (β * κ ^ 2 * (β * (κ - 1) - γ))

/-- Steady-state `SI` correlation `C_{SI}^*` of homogeneous MF2 (`\eqref{eq:sscorrs2homkap}`). -/
noncomputable def sisHomMF2_CSI (β γ κ : ℝ) : ℝ := 1 - γ / (β * κ * (κ - 1))

/-- Steady-state `SS` correlation `C_{SS}^*` of homogeneous MF2 (`\eqref{eq:sscorrs2homkap}`). -/
noncomputable def sisHomMF2_CSS (β γ κ : ℝ) : ℝ := (β * (κ - 1) * κ - γ) / (β * (κ - 1) ^ 2)

/-- Exact verification of `\eqref{eq:sscorrs2homkap}` from `sisHomMF2Endemic`. -/
theorem sisHomMF2_corrs {β γ κ : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0) (hκ : κ ≠ 0) (hκ1 : κ - 1 ≠ 0)
    (hden : κ * β * (κ - 1) / γ - 1 ≠ 0) (hb : β * (κ - 1) - γ ≠ 0) :
    let u := sisHomMF2Endemic β γ κ 0
    let v := sisHomMF2Endemic β γ κ 1
    ((u - v) / u ^ 2 = sisHomMF2_CII β γ κ) ∧
      (v / (u * (1 - u)) = sisHomMF2_CSI β γ κ) ∧
      ((1 - u - v) / (1 - u) ^ 2 = sisHomMF2_CSS β γ κ) := by
  set D : ℝ := κ * β * (κ - 1) - γ
  have hD : D ≠ 0 := fun h ↦ hden <| by
    rw [sub_eq_zero, div_eq_one_iff_eq hγ]; dsimp [D] at h; linarith
  have h1 : κ * β * (κ - 1) / γ - 1 = D / γ := by dsimp [D]; field_simp [hγ]
  have hu : sisHomMF2Endemic β γ κ 0 = κ * (β * (κ - 1) - γ) / D := by
    dsimp [sisHomMF2Endemic]; rw [h1]; field_simp [hγ, hD]; dsimp [D]; ring
  have h1u : 1 - sisHomMF2Endemic β γ κ 0 = γ * (κ - 1) / D := by
    rw [hu]; field_simp [hD]; dsimp [D]; ring
  have hv : sisHomMF2Endemic β γ κ 1 = γ * (β * (κ - 1) - γ) / (β * D) := by
    dsimp [sisHomMF2Endemic]; rw [h1]; field_simp [hβ, hγ, hD]
  intro u v
  dsimp only [u, v, sisHomMF2_CII, sisHomMF2_CSI, sisHomMF2_CSS]
  rw [show 1 - sisHomMF2Endemic β γ κ 0 - sisHomMF2Endemic β γ κ 1 =
      (1 - sisHomMF2Endemic β γ κ 0) - sisHomMF2Endemic β γ κ 1 from rfl,
    h1u, hu, hv]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hβ, hκ, hD, hb]; dsimp [D]; ring
  · field_simp [hβ, hγ, hκ, hκ1, hD, hb]; dsimp [D]; ring
  · field_simp [hβ, hγ, hκ1, hD]; dsimp [D]; ring

/-- **Divergence of `C_{II}^*` at the MF2 epidemic threshold (Section `\ref{sec:Comparison}`,
line 1638)**: for `1 < κ` and `0 < γ`, `C_{II}^*(β) → +∞` as `β ↘ γ / (κ - 1)`. -/
theorem tendsto_sisHomMF2_CII_atTop {γ κ : ℝ} (hγ : 0 < γ) (hκ : 1 < κ) :
    Tendsto (fun β : ℝ ↦ sisHomMF2_CII β γ κ) (𝓝[>] (γ / (κ - 1))) atTop := by
  have hκ1 : 0 < κ - 1 := sub_pos.mpr hκ
  have hκ0 : 0 < κ := by linarith
  let β₀ : ℝ := γ / (κ - 1)
  have hnum : Tendsto (fun β : ℝ ↦ (γ - β * κ) * (γ - β * (κ - 1) * κ) / (β * κ ^ 2))
      (𝓝[>] β₀) (𝓝 ((γ - β₀ * κ) * (γ - β₀ * (κ - 1) * κ) / (β₀ * κ ^ 2))) := by
    have hc : ContinuousAt (fun β : ℝ ↦ (γ - β * κ) * (γ - β * (κ - 1) * κ) / (β * κ ^ 2)) β₀ :=
      ((continuous_const.sub (continuous_id.mul continuous_const)).mul
        (continuous_const.sub ((continuous_id.mul continuous_const).mul continuous_const)))
        |>.continuousAt.div
          (continuous_id.mul continuous_const).continuousAt
          (by dsimp [β₀]; positivity)
    exact hc.continuousWithinAt
  have hnum_pos : 0 < (γ - β₀ * κ) * (γ - β₀ * (κ - 1) * κ) / (β₀ * κ ^ 2) := by
    have h1 : γ - β₀ * κ = -γ / (κ - 1) := by dsimp [β₀]; field_simp [hκ1.ne']; ring
    have h2 : γ - β₀ * (κ - 1) * κ = -γ * (κ - 1) := by dsimp [β₀]; field_simp [hκ1.ne']; ring
    rw [h1, h2, show (-γ / (κ - 1)) * (-γ * (κ - 1)) = γ ^ 2 by field_simp [hκ1.ne']]
    have hβ₀ : 0 < β₀ := div_pos hγ hκ1
    positivity
  have hden : Tendsto (fun β : ℝ ↦ (β * (κ - 1) - γ)⁻¹) (𝓝[>] β₀) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun β hβ ↦ ?_⟩
    · have h0 : β₀ * (κ - 1) - γ = 0 := by dsimp [β₀]; field_simp [hκ1.ne']; ring
      rw [← h0]
      exact ((continuous_id.mul continuous_const).sub continuous_const).continuousWithinAt
    · simp only [Set.mem_Ioi] at hβ ⊢
      have h0 : β₀ * (κ - 1) = γ := by dsimp [β₀]; field_simp [hκ1.ne']
      linarith [mul_lt_mul_of_pos_right hβ hκ1]
  have hrew : (fun β : ℝ ↦ sisHomMF2_CII β γ κ) =
      (fun β : ℝ ↦ (γ - β * κ) * (γ - β * (κ - 1) * κ) / (β * κ ^ 2) *
        (β * (κ - 1) - γ)⁻¹) := by
    ext β; simp [sisHomMF2_CII, div_eq_mul_inv]; ring
  rw [hrew]
  exact Filter.Tendsto.pos_mul_atTop hnum_pos hnum hden

end SISHomMF2

/-! ### 3. SIS Heterogeneous MF2 (`\ref{sec:Second-order}`, `\eqref{eq:SS2hetkap}`) -/

section SISHetMF2

/-- **Heterogeneous link conservation (`\eqref{eq:alginvSIS2het}`)**: on ANY finite graph `G`
and ANY state labeling `X : V → Fin 2`, `[SS] + [II] + 2[IS] = [K₂]`. -/
theorem sum_motifCount_edge_sis_het {V : Type*} [Fintype V] (G : SimpleGraph V) (X : V → Fin 2) :
    motifCount G X (edgeMotif 0 0) + motifCount G X (edgeMotif 1 1) +
      2 * motifCount G X (edgeMotif 1 0) = unlabeledCount G (⊤ : SimpleGraph (Fin 2)) := by
  have hsum := sum_motifCount_eq_unlabeledCount G X (⊤ : SimpleGraph (Fin 2))
  let eq2 : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    ⟨fun p ↦ ![p.1, p.2], fun f ↦ (f 0, f 1),
      fun ⟨_, _⟩ ↦ rfl, fun f ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← eq2.sum_comp, Fintype.sum_prod_type] at hsum
  simp only [Fin.sum_univ_two, eq2, Equiv.coe_fn_mk] at hsum
  have h00 : (⟨⊤, ![0, 0]⟩ : Motif 2 2) = edgeMotif 0 0 := rfl
  have h01 : (⟨⊤, ![0, 1]⟩ : Motif 2 2) = edgeMotif 0 1 := rfl
  have h10 : (⟨⊤, ![1, 0]⟩ : Motif 2 2) = edgeMotif 1 0 := rfl
  have h11 : (⟨⊤, ![1, 1]⟩ : Motif 2 2) = edgeMotif 1 1 := rfl
  rw [h00, h01, h10, h11] at hsum
  have hsym := motifCount_congr G X (edgeMotif_swap_iso 0 1)
  omega

/-- Closed unnormalized heterogeneous MF2 ODE `\eqref{eq:mf2:sis:het}` (`lines 1582–1591`) in
`([I], [IS], [II])` using `[S] = N - [I]` and `[SS] = κ N - 2 [IS] - [II]`. -/
noncomputable def sisHetMF2UnnormRHS (β γ κ N : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => -γ * x 0 + β * x 1
  | 1 => (-β - γ) * x 1 + γ * x 2 +
      β * ((κ * N - 2 * x 1 - x 2) * x 1 / (N - x 0) - x 1 ^ 2 / (N - x 0))
  | 2 => 2 * β * x 1 - 2 * γ * x 2 + 2 * β * (x 1 ^ 2 / (N - x 0))

/-- **CTMC-grounded unnormalized heterogeneous MF2 closed ODE (`\eqref{eq:mf2:sis:het}`,
lines 1582–1591)**: on any nonempty triangle-free finite graph `G` in the Erdős–Rényi Poisson
regime (`[K₂] = κ N`, `[P₃] = κ² N`, `κ > 0`, `\eqref{eq:mclosabcER}`), under spatial homogeneity
up to order `3`, `d = 1` Markov factorization on `P₃`, and `⟨[S]⟩ ≠ 0`,
`x(t) = (⟨[I]⟩(t), ⟨[IS]⟩(t), ⟨[II]⟩(t))` satisfies
`HasDerivAt (fun t ↦ x t j) (sisHetMF2UnnormRHS β γ κ |V| (x t₀) j) t₀`. -/
theorem hasDerivAt_sisHetMF2_unnorm_of_oneMarkov {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    {κ : ℝ} (hκ : 0 < κ)
    (hK2 : (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) = κ * (Fintype.card V : ℝ))
    (hP3 : (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) = κ ^ 2 * (Fintype.card V : ℝ))
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hHom : IsSpatiallyHomogeneous G (probDistAt G (sisRates β γ) P₀ t₀) 3)
    (hGM : ∀ ι : Fin 3 ↪ V, graphOccursAt G (SimpleGraph.pathGraph 3) ι →
      IsGlobalMarkov (SimpleGraph.pathGraph 3)
        (configCondIndep (isProbDist_motifMarginalLaw
          (isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht₀) ι)))
    (hS : expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 0) ≠ 0) :
    let x : ℝ → Fin 3 → ℝ := fun t ↦
      ![expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1),
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0),
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1)]
    ∀ j : Fin 3, HasDerivAt (fun t ↦ x t j)
      (sisHetMF2UnnormRHS β γ κ (Fintype.card V : ℝ) (x t₀) j) t₀ := by
  intro x
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN : (Fintype.card V : ℝ) ≠ 0 := hN_pos.ne'
  have hP3_pos_r : (0 : ℝ) < (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) := by
    rw [hP3]; positivity
  have hoccP3 : 0 < unlabeledCount G (SimpleGraph.pathGraph 3) := by exact_mod_cast hP3_pos_r
  have hS_norm : expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 0) ≠ 0 := by
    rw [expectedNormMotifCount_eq_div, nodeMotif_a, unlabeledCount_complete_one]
    exact div_ne_zero hS hN
  have h01_eq : expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 0 1) =
      expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) :=
    expectedMotifCount_edge_zero_one G (sisRates β γ) P₀ t₀
  have hSSI_n := sis_mf2_path3_norm_closure G hβ hγ hP₀ ht₀ hHom hoccP3 hGM hS_norm 0 1
  have hISI_n := sis_mf2_path3_norm_closure G hβ hγ hP₀ ht₀ hHom hoccP3 hGM hS_norm 1 1
  simp only [expectedNormMotifCount_eq_div, chainThreeMotif_a, edgeMotif_a, nodeMotif_a,
    unlabeledCount_complete_one, hK2, hP3, h01_eq] at hSSI_n hISI_n
  have hc_node := sis_mf2_exp_cons_node G hβ hγ hP₀ ht₀
  have hP := isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht₀
  have hc_het : expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 0 0) +
      expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 1) +
      2 * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) =
      κ * (Fintype.card V : ℝ) := by
    simp only [expectedMotifCount_def, expectedObs_def]
    have hterm : (∑ X : V → Fin 2, (motifCount G X (edgeMotif 0 0) : ℝ) *
          probDistAt G (sisRates β γ) P₀ t₀ X) +
        (∑ X : V → Fin 2, (motifCount G X (edgeMotif 1 1) : ℝ) *
          probDistAt G (sisRates β γ) P₀ t₀ X) +
        2 * (∑ X : V → Fin 2, (motifCount G X (edgeMotif 1 0) : ℝ) *
          probDistAt G (sisRates β γ) P₀ t₀ X) =
        ∑ X : V → Fin 2, (κ * (Fintype.card V : ℝ)) * probDistAt G (sisRates β γ) P₀ t₀ X := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      have hd : (motifCount G X (edgeMotif 0 0) : ℝ) + (motifCount G X (edgeMotif 1 1) : ℝ) +
          2 * (motifCount G X (edgeMotif 1 0) : ℝ) = κ * (Fintype.card V : ℝ) := by
        rw [← hK2]; exact_mod_cast sum_motifCount_edge_sis_het G X
      calc (motifCount G X (edgeMotif 0 0) : ℝ) * probDistAt G (sisRates β γ) P₀ t₀ X +
            (motifCount G X (edgeMotif 1 1) : ℝ) * probDistAt G (sisRates β γ) P₀ t₀ X +
            2 * ((motifCount G X (edgeMotif 1 0) : ℝ) * probDistAt G (sisRates β γ) P₀ t₀ X)
          = ((motifCount G X (edgeMotif 0 0) : ℝ) + (motifCount G X (edgeMotif 1 1) : ℝ) +
              2 * (motifCount G X (edgeMotif 1 0) : ℝ)) *
              probDistAt G (sisRates β γ) P₀ t₀ X := by ring
        _ = (κ * (Fintype.card V : ℝ)) * probDistAt G (sisRates β γ) P₀ t₀ X := by rw [hd]
    rw [hterm, ← Finset.mul_sum, hP.sum_eq_one, mul_one]
  have hS_sub : (Fintype.card V : ℝ) -
      expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1) =
      expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 0) := by linarith
  have h00_het : expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 0 0) =
      κ * (Fintype.card V : ℝ) -
        2 * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) -
        expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 1) := by linarith
  have hSSI : expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 0 1) =
      (κ * (Fintype.card V : ℝ) -
        2 * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) -
        expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 1)) *
      expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) /
      ((Fintype.card V : ℝ) - expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1)) := by
    rw [h00_het] at hSSI_n
    rw [hS_sub]; field_simp [hκ.ne', hN, hS] at hSSI_n ⊢; nlinarith
  have hISI : expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 0 1) =
      expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) ^ 2 /
      ((Fintype.card V : ℝ) - expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1)) := by
    rw [hS_sub]; field_simp [hκ.ne', hN, hS] at hISI_n ⊢; linarith
  have ht001 := expectedMotifCount_triangle_eq_zero G htf (sisRates β γ) P₀ t₀ 0 0 1
  have ht011 := expectedMotifCount_triangle_eq_zero G htf (sisRates β γ) P₀ t₀ 0 1 1
  intro j; match j with
  | 0 =>
    exact (hasDerivAt_sis_I G β γ P₀ t₀).congr_deriv rfl
  | 1 =>
    refine (hasDerivAt_sis_IS G β γ P₀ t₀).congr_deriv ?_
    dsimp only [x, sisHetMF2UnnormRHS, Matrix.cons_val_zero, Matrix.cons_val_one]
    change _ = (-β - γ) * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) +
      γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 1) +
      β * ((κ * (Fintype.card V : ℝ) -
        2 * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) -
        expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 1)) *
        expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) /
        ((Fintype.card V : ℝ) - expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1)) -
        expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) ^ 2 /
        ((Fintype.card V : ℝ) - expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1)))
    rw [ht001, ht011, hSSI, hISI]; ring
  | 2 =>
    refine (hasDerivAt_sis_II G β γ P₀ t₀).congr_deriv ?_
    dsimp only [x, sisHetMF2UnnormRHS, Matrix.cons_val_zero, Matrix.cons_val_one]
    change _ = 2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) -
      2 * γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 1) +
      2 * β * (expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) ^ 2 /
        ((Fintype.card V : ℝ) - expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1)))
    rw [ht011, hISI]; ring

/-- Closed normalized heterogeneous MF2 ODE `\eqref{eq:mf2:sis:het2}` in `(⟦I⟧, ⟦IS⟧, ⟦II⟧)`. -/
noncomputable def sisHetMF2RHS (β γ κ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => -γ * x 0 + κ * β * x 1
  | 1 => (-β - γ) * x 1 + γ * x 2 +
      κ * β * ((1 - 2 * x 1 - x 2) * x 1 / (1 - x 0) - x 1 ^ 2 / (1 - x 0))
  | 2 => 2 * β * x 1 - 2 * γ * x 2 + 2 * κ * β * (x 1 ^ 2 / (1 - x 0))

/-- **CTMC-grounded normalized heterogeneous MF2 closed ODE (`\eqref{eq:mf2:sis:het2}`,
lines 1594–1603)**: dividing `\eqref{eq:mf2:sis:het}` (`hasDerivAt_sisHetMF2_unnorm_of_oneMarkov`)
by `[K₁] = N` and `[K₂] = κ N` yields
`HasDerivAt (fun t ↦ y t j) (sisHetMF2RHS β γ κ (y t₀) j) t₀` for
`y(t) = (⟨⟦I⟧⟩(t), ⟨⟦IS⟧⟩(t), ⟨⟦II⟧⟩(t))`. -/
theorem hasDerivAt_sisHetMF2_of_oneMarkov {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    {κ : ℝ} (hκ : 0 < κ)
    (hK2 : (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) = κ * (Fintype.card V : ℝ))
    (hP3 : (unlabeledCount G (SimpleGraph.pathGraph 3) : ℝ) = κ ^ 2 * (Fintype.card V : ℝ))
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {P₀ : (V → Fin 2) → ℝ} (hP₀ : IsProbDist P₀) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hHom : IsSpatiallyHomogeneous G (probDistAt G (sisRates β γ) P₀ t₀) 3)
    (hGM : ∀ ι : Fin 3 ↪ V, graphOccursAt G (SimpleGraph.pathGraph 3) ι →
      IsGlobalMarkov (SimpleGraph.pathGraph 3)
        (configCondIndep (isProbDist_motifMarginalLaw
          (isProbDist_probDistAt G (hasNonnegOffDiag_sisRates hβ hγ) hP₀ ht₀) ι)))
    (hS : expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 0) ≠ 0) :
    let y : ℝ → Fin 3 → ℝ := fun t ↦
      ![expectedNormMotifCount G (sisRates β γ) P₀ t (nodeMotif 1),
        expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0),
        expectedNormMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1)]
    ∀ j : Fin 3, HasDerivAt (fun t ↦ y t j) (sisHetMF2RHS β γ κ (y t₀) j) t₀ := by
  intro y
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS_u : expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 0) ≠ 0 := by
    intro h0
    apply hS
    rw [expectedNormMotifCount_eq_div, nodeMotif_a, unlabeledCount_complete_one, h0, zero_div]
  have hu := hasDerivAt_sisHetMF2_unnorm_of_oneMarkov G htf hκ hK2 hP3 hβ hγ hP₀ ht₀ hHom hGM hS_u
  have hc_node := expectedNorm_node_sum G (sisRates β γ) hP₀ (hasNonnegOffDiag_sisRates hβ hγ) ht₀
  have h1mI : 1 - expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1) ≠ 0 := by
    have : 1 - expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1) =
        expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 0) := by linarith
    exact this ▸ hS
  have hI_u : expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1) =
      (Fintype.card V : ℝ) * expectedNormMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1) := by
    rw [expectedNormMotifCount_eq_div, nodeMotif_a, unlabeledCount_complete_one]; field_simp [hN]
  have hIS_u : expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) =
      κ * (Fintype.card V : ℝ) * expectedNormMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) := by
    rw [expectedNormMotifCount_eq_div, edgeMotif_a, hK2]; field_simp [hκ.ne', hN]
  have hII_u : expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 1) =
      κ * (Fintype.card V : ℝ) * expectedNormMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 1) := by
    rw [expectedNormMotifCount_eq_div, edgeMotif_a, hK2]; field_simp [hκ.ne', hN]
  intro j; match j with
  | 0 =>
    have heq0 : (fun t ↦ y t 0) = fun t ↦
        expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1) / (Fintype.card V : ℝ) := by
      ext t; simp [y, expectedNormMotifCount_eq_div, nodeMotif_a, unlabeledCount_complete_one]
    rw [heq0]
    refine ((hu 0).div_const (Fintype.card V : ℝ)).congr_deriv ?_
    dsimp only [y, sisHetMF2UnnormRHS, sisHetMF2RHS, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hI_u, hIS_u]; field_simp [hκ.ne', hN]
  | 1 =>
    have heq1 : (fun t ↦ y t 1) = fun t ↦
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0) / (κ * (Fintype.card V : ℝ)) := by
      ext t; simp [y, expectedNormMotifCount_eq_div, edgeMotif_a, hK2]
    rw [heq1]
    refine ((hu 1).div_const (κ * (Fintype.card V : ℝ))).congr_deriv ?_
    dsimp only [y, sisHetMF2UnnormRHS, sisHetMF2RHS, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]
    rw [hI_u, hIS_u, hII_u]; field_simp [hκ.ne', hN, h1mI]
  | 2 =>
    have heq2 : (fun t ↦ y t 2) = fun t ↦
        expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1) / (κ * (Fintype.card V : ℝ)) := by
      ext t; simp [y, expectedNormMotifCount_eq_div, edgeMotif_a, hK2]
    rw [heq2]
    refine ((hu 2).div_const (κ * (Fintype.card V : ℝ))).congr_deriv ?_
    dsimp only [y, sisHetMF2UnnormRHS, sisHetMF2RHS, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.vecHead, Matrix.vecTail]
    rw [hI_u, hIS_u, hII_u]; field_simp [hκ.ne', hN, h1mI]

/-- Exact endemic steady-state triple `(⟦I⟧*, ⟦II⟧*, ⟦IS⟧*)_±` of heterogeneous MF2
(`\eqref{eq:SS2hetkap}` repaired by restoring the first coordinate `⟦I⟧*`, with `s = -1` for the
admissible branch `2` and `s = +1` for the third root). -/
noncomputable def sisHetMF2Root (β γ κ s : ℝ) : Fin 3 → ℝ
  | 0 => (Real.sqrt β * (κ + 1) + s * Real.sqrt (β * (κ - 1) ^ 2 + 4 * γ)) / (2 * Real.sqrt β)
  | 1 => (γ * Real.sqrt β * (κ + 1) + s * γ * Real.sqrt (β * (κ - 1) ^ 2 + 4 * γ)) /
      (2 * κ * β * Real.sqrt β)
  | 2 => γ * (-s * Real.sqrt (β * (κ - 1) ^ 2 + 4 * γ) - Real.sqrt β * (κ + 3)) /
      (2 * β * Real.sqrt β * κ) + 1

/-- Exact zero-residual proof for `(0, 0, 0)` and both square-root branches `s = ±1` of
heterogeneous MF2 (`\eqref{eq:mf2:sis:het2}` / repaired `\eqref{eq:SS2hetkap}`). -/
theorem sisHetMF2_steadyState_eq_zero {β γ κ s : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hκ : κ ≠ 0)
    (hs : s = 1 ∨ s = -1) (h1I : 1 - sisHetMF2Root β γ κ s 0 ≠ 0) :
    sisHetMF2RHS β γ κ 0 = 0 ∧
      sisHetMF2RHS β γ κ (sisHetMF2Root β γ κ s) = 0 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsb : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  set Sβ : ℝ := Real.sqrt β
  set SD : ℝ := Real.sqrt (β * (κ - 1) ^ 2 + 4 * γ)
  have hSβ2 : Sβ ^ 2 = β := Real.sq_sqrt hβ.le
  have hSD2 : SD ^ 2 = β * (κ - 1) ^ 2 + 4 * γ := Real.sq_sqrt (by positivity)
  set D1 : ℝ := Sβ * (1 - κ) - s * SD
  have h1I_rw : 1 - sisHetMF2Root β γ κ s 0 = D1 / (2 * Sβ) := by
    dsimp [sisHetMF2Root, D1]
    change 1 - (Sβ * (κ + 1) + s * SD) / (2 * Sβ) = _
    field_simp [hsb]; ring
  have hD1 : D1 ≠ 0 := fun h0 ↦ h1I <| by rw [h1I_rw, h0, zero_div]
  refine ⟨funext fun i ↦ by fin_cases i <;> simp [sisHetMF2RHS], funext fun i ↦ ?_⟩
  fin_cases i
  · dsimp [sisHetMF2RHS, sisHetMF2Root]
    field_simp [hβ.ne', hκ, hsb]; ring
  · dsimp [sisHetMF2RHS]
    rw [h1I_rw]
    dsimp [sisHetMF2Root]
    change (-β - γ) * ((γ * Sβ * (κ + 1) + s * γ * SD) / (2 * κ * β * Sβ)) +
        γ * (γ * (-s * SD - Sβ * (κ + 3)) / (2 * β * Sβ * κ) + 1) +
        κ * β * ((1 - 2 * ((γ * Sβ * (κ + 1) + s * γ * SD) / (2 * κ * β * Sβ)) -
            (γ * (-s * SD - Sβ * (κ + 3)) / (2 * β * Sβ * κ) + 1)) *
          ((γ * Sβ * (κ + 1) + s * γ * SD) / (2 * κ * β * Sβ)) / (D1 / (2 * Sβ)) -
          ((γ * Sβ * (κ + 1) + s * γ * SD) / (2 * κ * β * Sβ)) ^ 2 / (D1 / (2 * Sβ))) = 0
    field_simp [hβ.ne', hκ, hsb, hD1]
    dsimp [D1]
    ring_nf; simp only [hSβ2, hSD2, hs2]; ring_nf
  · dsimp [sisHetMF2RHS]
    rw [h1I_rw]
    dsimp [sisHetMF2Root]
    change 2 * β * ((γ * Sβ * (κ + 1) + s * γ * SD) / (2 * κ * β * Sβ)) -
        2 * γ * (γ * (-s * SD - Sβ * (κ + 3)) / (2 * β * Sβ * κ) + 1) +
        2 * κ * β * (((γ * Sβ * (κ + 1) + s * γ * SD) / (2 * κ * β * Sβ)) ^ 2 /
          (D1 / (2 * Sβ))) = 0
    field_simp [hβ.ne', hκ, hsb, hD1]
    dsimp [D1]
    ring_nf; simp only [hSβ2, hSD2, hs2]; ring_nf

/-- **Admissibility of heterogeneous MF2 branch `2` (`s = -1`)**: when `0 < β`, `0 < γ`, `0 < κ`,
and `γ < β * κ` (above the epidemic threshold `β / γ = κ⁻¹`), branch `s = -1` satisfies
`0 < ⟦I⟧* < 1`, `0 < ⟦IS⟧*`, `0 < ⟦II⟧* < 1`, and `2 ⟦IS⟧* + ⟦II⟧* < 1` (so `⟦SS⟧* > 0`). -/
theorem sisHetMF2_endemic_admissible {β γ κ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hκ : 0 < κ)
    (hthr : γ < β * κ) :
    let x := sisHetMF2Root β γ κ (-1)
    0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 2 < 1 ∧ 2 * x 1 + x 2 < 1 := by
  intro x
  have hsb : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hD0 : 0 < β * (κ - 1) ^ 2 + 4 * γ := by positivity
  have hD_lt : Real.sqrt (β * (κ - 1) ^ 2 + 4 * γ) < Real.sqrt β * (κ + 1) := by
    rw [← Real.sqrt_sq (mul_nonneg hsb.le (by linarith)),
      Real.sqrt_lt_sqrt_iff_of_pos (by rw [mul_pow, Real.sq_sqrt hβ.le]; positivity)]
    rw [mul_pow, Real.sq_sqrt hβ.le]; nlinarith
  have hx0_pos : 0 < x 0 := by
    dsimp [x, sisHetMF2Root]
    exact div_pos (by linarith) (by positivity)
  have hkm1_lt_D : Real.sqrt β * (κ - 1) < Real.sqrt (β * (κ - 1) ^ 2 + 4 * γ) := by
    by_cases hκ1 : 0 ≤ κ - 1
    · rw [← Real.sqrt_sq (mul_nonneg hsb.le hκ1), Real.sqrt_lt_sqrt_iff_of_pos hD0]
      rw [mul_pow, Real.sq_sqrt hβ.le]; linarith
    · exact lt_of_lt_of_le (mul_neg_of_pos_of_neg hsb (by linarith)) (Real.sqrt_nonneg _)
  have hx0_lt1 : x 0 < 1 := by
    dsimp [x, sisHetMF2Root]; rw [div_lt_one (by positivity)]; linarith
  have hx1_pos : 0 < x 1 := by
    have hrel : x 1 = γ / (κ * β) * x 0 := by
      dsimp [x, sisHetMF2Root]; field_simp [hβ.ne', hκ.ne', hsb.ne']
    rw [hrel]; exact mul_pos (div_pos hγ (mul_pos hκ hβ)) hx0_pos
  have hSS_pos : 0 < 1 - 2 * x 1 - x 2 := by
    have hrel : 1 - 2 * x 1 - x 2 = γ / (κ * β) * (1 - x 0) := by
      dsimp [x, sisHetMF2Root]; field_simp [hβ.ne', hκ.ne', hsb.ne']; ring
    rw [hrel]; exact mul_pos (div_pos hγ (mul_pos hκ hβ)) (sub_pos.mpr hx0_lt1)
  have hz := (sisHetMF2_steadyState_eq_zero hβ hγ hκ.ne' (Or.inr rfl)
    (sub_pos.mpr hx0_lt1).ne').2
  have hz2 := congrFun hz 2
  dsimp [sisHetMF2RHS] at hz2
  have hx2_pos : 0 < x 2 := by
    have hterm : 0 < 2 * β * x 1 + 2 * κ * β * (x 1 ^ 2 / (1 - x 0)) := by
      have : 0 < 1 - x 0 := sub_pos.mpr hx0_lt1
      positivity
    have : 2 * γ * x 2 = 2 * β * x 1 + 2 * κ * β * (x 1 ^ 2 / (1 - x 0)) := by linarith
    nlinarith
  exact ⟨hx0_pos, hx0_lt1, hx1_pos, hx2_pos, by linarith, by linarith⟩

/-- **Inadmissibility of the third heterogeneous MF2 root (`s = +1`)**: for `0 < β`, `0 < γ`,
the `s = +1` branch always exceeds `1` in `⟦I⟧*` (even for all `κ : ℝ`), leaving only `(0, 0, 0)`
and `s = -1` admissible (`Article`, line 1604). -/
theorem sisHetMF2_third_root_inadmissible {β γ κ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    1 < sisHetMF2Root β γ κ 1 0 := by
  have hsb : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hD0 : 0 < β * (κ - 1) ^ 2 + 4 * γ := by positivity
  have hneg_lt_D : Real.sqrt β * (-(κ - 1)) < Real.sqrt (β * (κ - 1) ^ 2 + 4 * γ) := by
    by_cases hκ1 : 0 ≤ -(κ - 1)
    · rw [← Real.sqrt_sq (mul_nonneg hsb.le hκ1), Real.sqrt_lt_sqrt_iff_of_pos hD0]
      rw [mul_pow, Real.sq_sqrt hβ.le]; linarith
    · exact lt_of_lt_of_le (mul_neg_of_pos_of_neg hsb (by linarith)) (Real.sqrt_nonneg _)
  dsimp [sisHetMF2Root]
  rw [one_lt_div (by positivity)]
  linarith

/-- **Erratum witness for literal `\eqref{eq:SS2hetkap}` (lines 2482–2483)**: the printed formula
omits `(` and the first coordinate `⟦I⟧*`, printing only `(⟦II⟧*, ⟦IS⟧*)` in `(⟦I⟧*, ⟦II⟧*, ⟦IS⟧*)`
before `)`. -/
theorem counterexample_SS2hetkap_missing_first_coord :
    let u₀ : ℝ := sisHetMF2Root 1 2 4 (-1) 0
    let v_het : ℝ := sisHetMF2Root 1 2 4 (-1) 1
    let w_het : ℝ := sisHetMF2Root 1 2 4 (-1) 2
    sisHetMF2RHS 1 2 4 ![u₀, v_het, w_het] = 0 ∧
      sisHetMF2RHS 1 2 4 ![w_het, v_het, 0] ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have h := (sisHetMF2_steadyState_eq_zero (β := 1) (γ := 2) (κ := 4) (s := -1)
      one_pos two_pos (by norm_num) (Or.inr rfl) ?_).2
    · convert h using 2; ext i; fin_cases i <;> rfl
    · have hadm := sisHetMF2_endemic_admissible (β := 1) (γ := 2) (κ := 4)
        one_pos two_pos (by norm_num) (by norm_num)
      exact (sub_pos.mpr hadm.2.1).ne'
  · intro h
    have h0 := congrFun h 0
    dsimp [sisHetMF2RHS, sisHetMF2Root] at h0
    norm_num at h0
    have h17 : (0 : ℝ) < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
    have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have heq : 3 * Real.sqrt 17 = 13 := by linarith
    have h9 := congrArg (· ^ 2) heq
    nlinarith

/-- Steady-state `II` correlation `C_{II}^*` of heterogeneous MF2 (`\eqref{eq:sscorrs2hetkap}`). -/
noncomputable def sisHetMF2_CII (β γ κ : ℝ) : ℝ :=
  (4 * β * Real.sqrt β * κ - 2 * Real.sqrt β * γ * (κ + 3) +
      2 * γ * Real.sqrt (β * (κ - 1) ^ 2 + 4 * γ)) /
    (Real.sqrt β * κ * (Real.sqrt (β * (κ - 1) ^ 2 + 4 * γ) - Real.sqrt β * (κ + 1)) ^ 2)

/-- Steady-state `SI` / `SS` correlation `C_{SI}^* = C_{SS}^*` of heterogeneous MF2
(`\eqref{eq:sscorrs2hetkap}`). -/
noncomputable def sisHetMF2_CSI (β γ κ : ℝ) : ℝ :=
  2 * γ / (κ * Real.sqrt (β ^ 2 * (κ - 1) ^ 2 + 4 * β * γ) - β * (κ - 1) * κ)

/-- Exact verification of `\eqref{eq:sscorrs2hetkap}` from `sisHetMF2Root β γ κ (-1)`. -/
theorem sisHetMF2_corrs {β γ κ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hκ : 0 < κ) (hthr : γ < β * κ) :
    let x := sisHetMF2Root β γ κ (-1)
    (x 2 / x 0 ^ 2 = sisHetMF2_CII β γ κ) ∧
      (x 1 / (x 0 * (1 - x 0)) = sisHetMF2_CSI β γ κ) ∧
      ((1 - 2 * x 1 - x 2) / (1 - x 0) ^ 2 = sisHetMF2_CSI β γ κ) := by
  intro x
  have hadm := sisHetMF2_endemic_admissible hβ hγ hκ hthr
  have hx0 : x 0 ≠ 0 := hadm.1.ne'
  have h1x0 : 1 - x 0 ≠ 0 := (sub_pos.mpr hadm.2.1).ne'
  have hsb : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  set Sβ : ℝ := Real.sqrt β
  set SD : ℝ := Real.sqrt (β * (κ - 1) ^ 2 + 4 * γ)
  have hSβ2 : Sβ ^ 2 = β := Real.sq_sqrt hβ.le
  have hSD2 : SD ^ 2 = β * (κ - 1) ^ 2 + 4 * γ := Real.sq_sqrt (by positivity)
  have hmulD : Sβ * SD = Real.sqrt (β ^ 2 * (κ - 1) ^ 2 + 4 * β * γ) := by
    rw [← Real.sqrt_mul hβ.le]; congr 1; ring
  set A : ℝ := Sβ * (κ + 1) - SD
  set B : ℝ := SD - Sβ * (κ - 1)
  have hx0_eq : x 0 = A / (2 * Sβ) := by
    dsimp [x, sisHetMF2Root, A]; change (Sβ * (κ + 1) + -1 * SD) / (2 * Sβ) = _; ring
  have h1x0_eq : 1 - x 0 = B / (2 * Sβ) := by
    rw [hx0_eq]; dsimp [A, B]; field_simp [hsb]; ring
  have hA : A ≠ 0 := fun h0 ↦ hx0 <| by rw [hx0_eq, h0, zero_div]
  have hB : B ≠ 0 := fun h0 ↦ h1x0 <| by rw [h1x0_eq, h0, zero_div]
  have hden_CII : SD - Sβ * (κ + 1) = -A := by dsimp [A]; ring
  have hden_CSI : κ * Real.sqrt (β ^ 2 * (κ - 1) ^ 2 + 4 * β * γ) - β * (κ - 1) * κ =
      κ * Sβ * B := by
    rw [← hmulD, ← hSβ2]; dsimp [B]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hx0_eq]
    dsimp [x, sisHetMF2Root, sisHetMF2_CII]
    change (γ * (-(-1) * SD - Sβ * (κ + 3)) / (2 * β * Sβ * κ) + 1) / (A / (2 * Sβ)) ^ 2 =
      (4 * β * Sβ * κ - 2 * Sβ * γ * (κ + 3) + 2 * γ * SD) / (Sβ * κ * (SD - Sβ * (κ + 1)) ^ 2)
    rw [hden_CII, neg_sq]
    field_simp [hβ.ne', hκ.ne', hsb, hA]
    simp only [← hSβ2]; ring
  · rw [h1x0_eq, hx0_eq]
    dsimp [x, sisHetMF2Root, sisHetMF2_CSI]
    rw [hden_CSI]
    change ((γ * Sβ * (κ + 1) + -1 * γ * SD) / (2 * κ * β * Sβ)) /
        (A / (2 * Sβ) * (B / (2 * Sβ))) = 2 * γ / (κ * Sβ * B)
    field_simp [hβ.ne', hκ.ne', hsb, hA, hB]
    dsimp [A, B]; simp only [← hSβ2]; ring
  · rw [h1x0_eq]
    dsimp [x, sisHetMF2Root, sisHetMF2_CSI]
    rw [hden_CSI]
    change (1 - 2 * ((γ * Sβ * (κ + 1) + -1 * γ * SD) / (2 * κ * β * Sβ)) -
        (γ * (-(-1) * SD - Sβ * (κ + 3)) / (2 * β * Sβ * κ) + 1)) / (B / (2 * Sβ)) ^ 2 =
      2 * γ / (κ * Sβ * B)
    field_simp [hβ.ne', hκ.ne', hsb, hB]
    dsimp [B]; simp only [← hSβ2]; ring

end SISHetMF2

end Papers.arxiv_2111_07643
