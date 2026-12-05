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

public import Papers.arxiv_2111_07643.ClosureExamples
public import Papers.arxiv_2111_07643.MomentHierarchy

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# SIS Epidemic Spreading: Master-Equation Moment ODEs at Orders 1 and 2

Formalization of Section `\ref{sec:diff:inv}` (`\eqref{eq:ov:mf1}`, `\eqref{eq:dinvfull1}`) and
Appendix `\ref{sec:MFSIS3}` (`\eqref{eq:mf2}`, `\eqref{eq:mf4}`, `\eqref{eq:mf5}`) of Bert Wuyts and
Jan Sieber, *"Mean-field models of dynamics on networks via moment closure: an automated procedure"*
(`arXiv:2111.07643`), specializing `hasDerivAt_expectedMotifCount` to `sisRates β γ` and deriving
the exact order-1 and order-2 moment ODEs (`hasDerivAt_sis_S`, `hasDerivAt_sis_I`,
`hasDerivAt_sis_SS`, `hasDerivAt_sis_IS`, `hasDerivAt_sis_II`).

## Main declarations

* `Papers.arxiv_2111_07643.edgeMotif_swap_iso`, `expectedMotifCount_edge_zero_one`,
  `chainThreeMotif_rev_iso`, `triangleMotif_perm_iso`
* `Papers.arxiv_2111_07643.hasDerivAt_expectedMotifCount_sisRates`,
  `sum_motifExtSet_eq_sum_filter`
* `Papers.arxiv_2111_07643.hasDerivAt_sis_S`, `hasDerivAt_sis_I`, `hasDerivAt_sis_SS`,
  `hasDerivAt_sis_IS`, `hasDerivAt_sis_II`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:diff:inv}` (`\eqref{eq:ov:mf1}`, `\eqref{eq:dinvfull1}`), Section
    `\ref{sec:MFSIS}`, and Appendix `\ref{sec:MFSIS3}` (`\eqref{eq:mf2}`, `\eqref{eq:mf4}`,
    `\eqref{eq:mf5}`): all declarations in this module.

## Formalization Notes

None in this order 1–2 master-equation derivation module.
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

section SISMasterODEs

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Swap isomorphism `edgeMotif a b ≃ₘ edgeMotif b a`. -/
def edgeMotif_swap_iso (a b : Fin 2) : edgeMotif a b ≃ₘ edgeMotif b a where
  graphIso :=
    { toEquiv := Equiv.swap 0 1
      map_rel_iff' := @fun p q ↦ by
        simp only [edgeMotif_a, SimpleGraph.top_adj, ne_eq,
          (Equiv.swap (0 : Fin 2) 1).injective.eq_iff] }
  map_x q := by fin_cases q <;> rfl

/-- Symmetry: `expectedMotifCount` of `edgeMotif 0 1` equals `edgeMotif 1 0`. -/
theorem expectedMotifCount_edge_zero_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) :
    expectedMotifCount G r P₀ t (edgeMotif 0 1) = expectedMotifCount G r P₀ t (edgeMotif 1 0) :=
  expectedMotifCount_congr G r P₀ t (edgeMotif_swap_iso 0 1)

/-- Reversal isomorphism `chainThreeMotif a b c ≃ₘ chainThreeMotif c b a`. -/
def chainThreeMotif_rev_iso (a b c : Fin 2) :
    chainThreeMotif a b c ≃ₘ chainThreeMotif c b a where
  graphIso :=
    { toEquiv := Fin.revPerm
      map_rel_iff' := @fun p q ↦ by
        fin_cases p <;> fin_cases q <;> simp [chainThreeMotif_a, SimpleGraph.pathGraph_adj] }
  map_x q := by fin_cases q <;> rfl

/-- Permutation isomorphism on 3-cliques `triangleMotif a b c ≃ₘ triangleMotif b c a`. -/
def triangleMotif_perm_iso {a b c : Fin 2} (e : Fin 3 ≃ Fin 3)
    (hx : ∀ q : Fin 3, ![a, b, c] q = ![b, c, a] (e q)) :
    triangleMotif a b c ≃ₘ triangleMotif b c a where
  graphIso :=
    { toEquiv := e
      map_rel_iff' := @fun p q ↦ by simp [triangleMotif_a, e.injective.eq_iff] }
  map_x q := (hx q).symm

/-- Exact specialization of `hasDerivAt_expectedMotifCount` to `sisRates β γ` for any motif `M`
of order `m`. -/
theorem hasDerivAt_expectedMotifCount_sisRates {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ)
    (M : Motif m 2) :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t M)
      (∑ p : Fin m,
        if M.x p = 1 then
          -γ * expectedMotifCount G (sisRates β γ) P₀ t₀ M +
            β * ((M.cDegree p 1 : ℝ) *
              expectedMotifCount G (sisRates β γ) P₀ t₀ (M.replaceLabel p 0) +
              ∑ M' ∈ motifExtSet (M.replaceLabel p 0) p 1,
                expectedMotifCount G (sisRates β γ) P₀ t₀ M')
        else
          γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (M.replaceLabel p 1) -
            β * ((M.cDegree p 1 : ℝ) * expectedMotifCount G (sisRates β γ) P₀ t₀ M +
              ∑ M' ∈ motifExtSet M p 1, expectedMotifCount G (sisRates β γ) P₀ t₀ M'))
      t₀ := by
  refine (hasDerivAt_expectedMotifCount G (sisRates β γ) P₀ t₀ M).congr_deriv ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fin.sum_univ_two]
  rcases fin2_eq_zero_or_one (M.x p) with hp0 | hp1
  · simp only [hp0, Fin.isValue, zero_ne_one, ↓reduceIte, sisRates_R0, sisRates_R1,
      and_self, and_false, Fin.sum_univ_two, one_ne_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, sub_zero, false_and, true_and,
      ← Finset.mul_sum]
    ring
  · simp only [hp1, Fin.isValue, ↓reduceIte, sisRates_R0, sisRates_R1,
      one_ne_zero, zero_ne_one, and_self, and_false, Fin.sum_univ_two,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, sub_zero,
      false_and, true_and, ← Finset.mul_sum]
    ring

/-- Expansion of `∑ M' ∈ motifExtSet M p c` over subsets `S : Finset (Fin m)` containing `p`. -/
lemma sum_motifExtSet_eq_sum_filter {m n : ℕ} (M : Motif m n) (p : Fin m) (c : Fin n)
    (f : Motif (m + 1) n → ℝ) :
    ∑ M' ∈ motifExtSet M p c, f M' =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ p ∈ S),
        f (extendMotifLast M c S) := by
  classical
  rw [motifExtSet_def, Finset.sum_image]
  exact fun _ _ _ _ h ↦ extendMotifLast_injective M c h

private def extend_node_0_iso :
    extendMotifLast (nodeMotif (0 : Fin 2)) 1 {0} ≃ₘ edgeMotif 1 0 where
  graphIso :=
    { toEquiv := Equiv.swap 0 1
      map_rel_iff' := @fun p q ↦ by
        induction p using Fin.lastCases <;> induction q using Fin.lastCases
        · simp [extendMotifLast_a, edgeMotif_a]
        · rename_i j; fin_cases j
          simp only [extendMotifLast_a, extendGraphLast_adj_last_castSucc, Finset.mem_singleton,
            edgeMotif_a, SimpleGraph.top_adj, ne_eq]
          decide
        · rename_i i; fin_cases i
          simp only [extendMotifLast_a, extendGraphLast_adj_castSucc_last, Finset.mem_singleton,
            edgeMotif_a, SimpleGraph.top_adj, ne_eq]
          decide
        · rename_i i j; fin_cases i; fin_cases j
          simp [extendMotifLast_a, nodeMotif_a, edgeMotif_a] }
  map_x q := by fin_cases q <;> rfl

private def extend_edge_iso_path3 {a b : Fin 2} (p : Fin 2) :
    extendMotifLast (edgeMotif a b) 1 {p} ≃ₘ
      chainThreeMotif (if p = 0 then 1 else a) (if p = 0 then a else b)
        (if p = 0 then b else 1) where
  graphIso :=
    let e : Fin 3 ≃ Fin 3 :=
      if p = 0 then ⟨![1, 2, 0], ![2, 0, 1],
        fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩ else Equiv.refl (Fin 3)
    { toEquiv := e
      map_rel_iff' := @fun u v ↦ by
        induction u using Fin.lastCases <;> induction v using Fin.lastCases
        · simp [extendMotifLast_a, chainThreeMotif_a]
        · rename_i j
          simp only [extendMotifLast_a, extendGraphLast_adj_last_castSucc, chainThreeMotif_a,
            SimpleGraph.pathGraph_adj]
          fin_cases p <;> fin_cases j <;> simp [e]
        · rename_i i
          simp only [extendMotifLast_a, extendGraphLast_adj_castSucc_last, chainThreeMotif_a,
            SimpleGraph.pathGraph_adj]
          fin_cases p <;> fin_cases i <;> simp [e]
        · rename_i i j
          simp only [extendMotifLast_a, extendGraphLast_adj_castSucc, edgeMotif_a,
            SimpleGraph.top_adj, ne_eq, chainThreeMotif_a, SimpleGraph.pathGraph_adj]
          fin_cases p <;> fin_cases i <;> fin_cases j <;> simp [e] }
  map_x q := by fin_cases p <;> fin_cases q <;> rfl

private def extend_edge_iso_top3 (a b : Fin 2) :
    extendMotifLast (edgeMotif a b) 1 {0, 1} ≃ₘ triangleMotif a b 1 where
  graphIso :=
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := @fun u v ↦ by
        induction u using Fin.lastCases <;> induction v using Fin.lastCases
        · simp [extendMotifLast_a, triangleMotif_a]
        · rename_i j
          simp only [extendMotifLast_a, extendGraphLast_adj_last_castSucc, triangleMotif_a,
            SimpleGraph.top_adj, ne_eq]
          fin_cases j <;> simp
        · rename_i i
          simp only [extendMotifLast_a, extendGraphLast_adj_castSucc_last, triangleMotif_a,
            SimpleGraph.top_adj, ne_eq]
          fin_cases i <;> simp
        · rename_i i j
          simp only [extendMotifLast_a, extendGraphLast_adj_castSucc, edgeMotif_a,
            triangleMotif_a, SimpleGraph.top_adj, ne_eq]
          fin_cases i <;> fin_cases j <;> simp }
  map_x q := by fin_cases q <;> rfl

private lemma filter_fin1_zero :
    (Finset.univ.filter fun S : Finset (Fin 1) ↦ (0 : Fin 1) ∈ S) = {{0}} := by decide

private lemma filter_fin2_zero :
    (Finset.univ.filter fun S : Finset (Fin 2) ↦ (0 : Fin 2) ∈ S) = {{0}, {0, 1}} := by decide

private lemma filter_fin2_one :
    (Finset.univ.filter fun S : Finset (Fin 2) ↦ (1 : Fin 2) ∈ S) = {{1}, {0, 1}} := by decide

/-- **SIS susceptible node ODE (`\eqref{eq:dinvfull1}` / `\eqref{eq:ddtxa}` for `[S]`)**:
`d/dt ⟨[S]⟩ = γ ⟨[I]⟩ - β ⟨[IS]⟩`. -/
theorem hasDerivAt_sis_S {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 0))
      (γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0)) t₀ := by
  refine (hasDerivAt_expectedMotifCount_sisRates G β γ P₀ t₀ (nodeMotif 0)).congr_deriv ?_
  rw [Fin.sum_univ_one]
  have hrep : (nodeMotif (0 : Fin 2)).replaceLabel 0 1 = nodeMotif 1 := by
    ext p q <;> [rfl; exact by rw [Subsingleton.elim p 0]; rfl]
  have hc0 : (nodeMotif (0 : Fin 2)).cDegree 0 1 = 0 := by
    classical rw [Motif.cDegree_def, Fin.sum_univ_one]; simp
  rw [show (nodeMotif (0 : Fin 2)).x 0 = 0 from rfl]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
  rw [hrep, hc0, sum_motifExtSet_eq_sum_filter, filter_fin1_zero, Finset.sum_singleton,
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ extend_node_0_iso]
  simp

/-- **SIS infected node ODE (`\eqref{eq:ov:mf1}`, `\eqref{eq:mf2}`)**:
`d/dt ⟨[I]⟩ = -γ ⟨[I]⟩ + β ⟨[IS]⟩`. -/
theorem hasDerivAt_sis_I {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1))
      (-γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (nodeMotif 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0)) t₀ := by
  refine (hasDerivAt_expectedMotifCount_sisRates G β γ P₀ t₀ (nodeMotif 1)).congr_deriv ?_
  rw [Fin.sum_univ_one]
  have hrep : (nodeMotif (1 : Fin 2)).replaceLabel 0 0 = nodeMotif 0 := by
    ext p q <;> [rfl; exact by rw [Subsingleton.elim p 0]; rfl]
  have hc0 : (nodeMotif (1 : Fin 2)).cDegree 0 1 = 0 := by
    classical rw [Motif.cDegree_def, Fin.sum_univ_one]; simp
  rw [show (nodeMotif (1 : Fin 2)).x 0 = 1 from rfl]
  simp only [Fin.isValue, ↓reduceIte]
  rw [hrep, hc0, sum_motifExtSet_eq_sum_filter, filter_fin1_zero, Finset.sum_singleton,
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ extend_node_0_iso]
  simp

/-- **SIS `[SS]` pair ODE (`\eqref{eq:dinvfull1}` / `\eqref{eq:ddtxa}` for `[SS]`)**:
`d/dt ⟨[SS]⟩ = 2γ ⟨[IS]⟩ - 2β ⟨[SSI]⟩ - 2β ⟨[SSI^△]⟩`. -/
theorem hasDerivAt_sis_SS {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 0 0))
      (2 * γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 0 1) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 0 0 1)) t₀ := by
  refine (hasDerivAt_expectedMotifCount_sisRates G β γ P₀ t₀ (edgeMotif 0 0)).congr_deriv ?_
  rw [Fin.sum_univ_two]
  have hr0 : (edgeMotif (0 : Fin 2) 0).replaceLabel 0 1 = edgeMotif 1 0 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have hr1 : (edgeMotif (0 : Fin 2) 0).replaceLabel 1 1 = edgeMotif 0 1 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have hc0 : (edgeMotif (0 : Fin 2) 0).cDegree 0 1 = 0 := by
    classical rw [Motif.cDegree_def, Fin.sum_univ_two]; simp
  have hc1 : (edgeMotif (0 : Fin 2) 0).cDegree 1 1 = 0 := by
    classical rw [Motif.cDegree_def, Fin.sum_univ_two]; simp
  have h100 : expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 0 0) =
      expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 0 1) :=
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (chainThreeMotif_rev_iso 1 0 0)
  rw [show (edgeMotif (0 : Fin 2) 0).x 0 = 0 from rfl,
    show (edgeMotif (0 : Fin 2) 0).x 1 = 0 from rfl]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
  rw [hr0, hr1, hc0, hc1, sum_motifExtSet_eq_sum_filter, sum_motifExtSet_eq_sum_filter,
    filter_fin2_zero, filter_fin2_one, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    expectedMotifCount_edge_zero_one,
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (extend_edge_iso_path3 0),
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (extend_edge_iso_top3 0 0),
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (extend_edge_iso_path3 1)]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add]
  rw [h100]; ring

/-- **SIS `[IS]` pair ODE (`\eqref{eq:mf4}`)**:
`d/dt ⟨[IS]⟩ = γ ⟨[II]⟩ - (β+γ) ⟨[IS]⟩ + β ⟨[SSI]⟩ + β ⟨[SSI^△]⟩ - β ⟨[ISI]⟩ - β ⟨[SII^△]⟩`. -/
theorem hasDerivAt_sis_IS {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0))
      (γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 1) -
        (β + γ) * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 0 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 0 0 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 0 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 0 1 1)) t₀ := by
  refine (hasDerivAt_expectedMotifCount_sisRates G β γ P₀ t₀ (edgeMotif 1 0)).congr_deriv ?_
  rw [Fin.sum_univ_two]
  have hr0 : (edgeMotif (1 : Fin 2) 0).replaceLabel 0 0 = edgeMotif 0 0 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have hr1 : (edgeMotif (1 : Fin 2) 0).replaceLabel 1 1 = edgeMotif 1 1 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have hc0 : (edgeMotif (1 : Fin 2) 0).cDegree 0 1 = 0 := by
    classical rw [Motif.cDegree_def, Fin.sum_univ_two]; simp
  have hc1 : (edgeMotif (1 : Fin 2) 0).cDegree 1 1 = 1 := by
    classical rw [Motif.cDegree_def, Fin.sum_univ_two]; simp
  have h100 : expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 0 0) =
      expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 0 1) :=
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (chainThreeMotif_rev_iso 1 0 0)
  have ht1 : expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 1 0 1) =
      expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 0 1 1) :=
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀
      (triangleMotif_perm_iso (Equiv.swap 0 1) fun q ↦ by fin_cases q <;> rfl)
  rw [show (edgeMotif (1 : Fin 2) 0).x 0 = 1 from rfl,
    show (edgeMotif (1 : Fin 2) 0).x 1 = 0 from rfl]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
  rw [hr0, hr1, hc0, hc1, sum_motifExtSet_eq_sum_filter, sum_motifExtSet_eq_sum_filter,
    filter_fin2_zero, filter_fin2_one, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (extend_edge_iso_path3 0),
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (extend_edge_iso_top3 0 0),
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (extend_edge_iso_path3 1),
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (extend_edge_iso_top3 1 0)]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, zero_add]
  rw [h100, ht1]; ring

/-- **SIS `[II]` pair ODE (`\eqref{eq:mf5}`)**:
`d/dt ⟨[II]⟩ = 2β ⟨[IS]⟩ - 2γ ⟨[II]⟩ + 2β ⟨[ISI]⟩ + 2β ⟨[SII^△]⟩`. -/
theorem hasDerivAt_sis_II {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1))
      (2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 0) -
        2 * γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (edgeMotif 1 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 0 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 0 1 1)) t₀ := by
  refine (hasDerivAt_expectedMotifCount_sisRates G β γ P₀ t₀ (edgeMotif 1 1)).congr_deriv ?_
  rw [Fin.sum_univ_two]
  have hr0 : (edgeMotif (1 : Fin 2) 1).replaceLabel 0 0 = edgeMotif 0 1 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have hr1 : (edgeMotif (1 : Fin 2) 1).replaceLabel 1 0 = edgeMotif 1 0 := by
    ext p q <;> [rfl; fin_cases p <;> rfl]
  have hc0 : (edgeMotif (1 : Fin 2) 1).cDegree 0 1 = 1 := by
    classical rw [Motif.cDegree_def, Fin.sum_univ_two]; simp
  have hc1 : (edgeMotif (1 : Fin 2) 1).cDegree 1 1 = 1 := by
    classical rw [Motif.cDegree_def, Fin.sum_univ_two]; simp
  have ht2 : expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 1 0 1) =
      expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 0 1 1) :=
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀
      (triangleMotif_perm_iso (Equiv.swap 0 1) fun q ↦ by fin_cases q <;> rfl)
  rw [show (edgeMotif (1 : Fin 2) 1).x 0 = 1 from rfl,
    show (edgeMotif (1 : Fin 2) 1).x 1 = 1 from rfl]
  simp only [Fin.isValue, ↓reduceIte]
  rw [hr0, hr1, hc0, hc1, sum_motifExtSet_eq_sum_filter, sum_motifExtSet_eq_sum_filter,
    filter_fin2_zero, filter_fin2_one, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    expectedMotifCount_edge_zero_one,
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (extend_edge_iso_path3 0),
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (extend_edge_iso_top3 0 1),
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (extend_edge_iso_path3 1),
    expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (extend_edge_iso_top3 1 0)]
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul]
  rw [ht2]; ring

end SISMasterODEs

end Papers.arxiv_2111_07643
