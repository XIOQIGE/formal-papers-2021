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

public import Papers.arxiv_2111_07643.MomentIndicators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-!
# Moment Equation Hierarchy and Isomorphism Invariance

Formalization of Section `\ref{sec:diff:inv}` and Appendix `\ref{sec:Differential-and}`
(`\eqref{eq:dinvfull1}`, `\eqref{eq:ddtxai}`, `\eqref{eq:ddtxa}`, Remark `ii`) from Bert Wuyts
and Jan Sieber (`arXiv:2111.07643`), deriving the exact individual-level and population-level
moment ODEs from the underlying CTMC master equation and proving invariance of expected motif
counts and moment ODE right-hand sides under motif isomorphism `≃ₘ`.

## Main declarations

* `Papers.arxiv_2111_07643.hasDerivAt_expectedMotifIndic_rates`
* `Papers.arxiv_2111_07643.hasDerivAt_expectedMotifCount`, `hasDerivAt_expectedMotifCount_div`
* `Papers.arxiv_2111_07643.Motif.replaceLabel_iso_of_iso`, `Motif.cDegree_eq_of_iso`,
  `expectedMotifCount_congr`, `motifExtSet_sum_congr`, `expectedMotifCount_odeRHS_congr`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:diff:inv}` (`\eqref{eq:dinv}`, `\eqref{eq:dinvfull1}`), Appendix
    `\ref{sec:Differential-and}` (`\eqref{eq:ddtxai}`, `\eqref{eq:ddtxa}`, Remark `ii`): all
    theorems in this file.

## Formalization Notes

None in this core hierarchy module; see `NeighborhoodErratum.lean` for the literal
`\eqref{eq:nbhdef}` counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

/-! ### Individual and Population Moment Equations -/

section MomentODEs

private lemma motifIndic_mul_singleFlipRate_eq {V : Type*} [Fintype V] {m n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates n) (X : V → Fin n)
    (M : Motif m n) (ι : Fin m ↪ V) (p : Fin m) (k : Fin n)
    [DecidablePred fun j : V ↦ j ∉ Set.range ι] :
    motifIndic G X M ι * singleFlipRate G r X (ι p) k =
      (r.R0 (M.x p) k + ∑ c : Fin n, (M.cDegree p c : ℝ) * r.R1 (M.x p) k c) *
          motifIndic G X M ι +
        ∑ c : Fin n, r.R1 (M.x p) k c * ∑ M' ∈ motifExtSet M p c, ∑ j : V,
          if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0 := by
  classical
  by_cases hocc : motifOccursAt G X M ι
  · have hxp : X (ι p) = M.x p := ((motifOccursAt_iff G X M ι).mp hocc).2 p
    rw [singleFlipRate_eq, hxp, motifIndic_of_occurs _ _ _ _ hocc, one_mul, mul_one]
    have hsum : (∑ c : Fin n, r.R1 (M.x p) k c *
        ∑ j : V, if G.Adj (ι p) j ∧ X j = c then (1 : ℝ) else 0) =
      (∑ c : Fin n, (M.cDegree p c : ℝ) * r.R1 (M.x p) k c) +
        ∑ c : Fin n, r.R1 (M.x p) k c * ∑ M' ∈ motifExtSet M p c, ∑ j : V,
          if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hs := motifIndic_mul_sum_adj_eq G X M ι p c
      rw [motifIndic_of_occurs _ _ _ _ hocc, one_mul, mul_one] at hs; rw [hs]; ring
    rw [hsum]; ring
  · have hsum0 : ∀ c : Fin n, (∑ M' ∈ motifExtSet M p c, ∑ j : V,
        if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0) = 0 :=
      fun c ↦ by
        have hs := motifIndic_mul_sum_adj_eq G X M ι p c
        rw [motifIndic_of_not_occurs _ _ _ _ hocc, zero_mul, mul_zero, zero_add] at hs
        exact hs.symm
    rw [motifIndic_of_not_occurs _ _ _ _ hocc, zero_mul, mul_zero, zero_add]
    exact (Finset.sum_eq_zero fun c _ ↦ by rw [hsum0 c, mul_zero]).symm

private lemma sum_motifIndic_replaceLabel_eq {V : Type*} {m n : ℕ} (G : SimpleGraph V)
    (X : V → Fin n) (M : Motif (m + 1) n) (ι : Fin (m + 1) ↪ V) (p : Fin (m + 1))
    [Decidable (graphOccursAt G M.a ι)] :
    (∑ k : Fin n, motifIndic G X (M.replaceLabel p k) ι) =
      (if graphOccursAt G M.a ι then (1 : ℝ) else 0) *
        (if X ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x then 1 else 0) := by
  classical
  rw [Finset.sum_eq_single (X (ι p))
    (fun k _ hk ↦ motifIndic_of_not_occurs _ _ _ _ fun h ↦ hk <| by
      rw [motifOccursAt_def] at h; simpa using (congrFun h.2 p).symm) (by simp)]
  by_cases ha : graphOccursAt G M.a ι <;>
    by_cases hdel : X ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x
  · have hocc : motifOccursAt G X (M.replaceLabel p (X (ι p))) ι := by
      rw [motifOccursAt_def, Motif.replaceLabel_a, and_iff_right ha]
      refine funext fun q ↦ ?_
      by_cases hq : q = p
      · subst hq; simp
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
        have h1 := congrFun hdel r; rw [Motif.deleteNode_x] at h1
        simpa [Function.update_of_ne (p.succAbove_ne r)] using h1
    rw [motifIndic_of_occurs _ _ _ _ hocc]; simp only [ha, hdel, ↓reduceIte, mul_one]
  · rw [motifIndic_of_not_occurs _ _ _ _ fun h ↦ hdel <| funext fun r ↦ by
      rw [motifOccursAt_def] at h
      simpa [Function.update_of_ne (p.succAbove_ne r)] using congrFun h.2 (p.succAbove r)]
    simp only [hdel, ↓reduceIte, mul_zero]
  all_goals
    rw [motifIndic_of_not_occurs _ _ _ _ fun h ↦ ha <| by
      rw [motifOccursAt_def, Motif.replaceLabel_a] at h; exact h.1]
    simp only [ha, ↓reduceIte, zero_mul]

private lemma motifIndic_eq_prod {V : Type*} {m n : ℕ} (G : SimpleGraph V) (X : V → Fin n)
    (M : Motif (m + 1) n) (ι : Fin (m + 1) ↪ V) (p : Fin (m + 1))
    [Decidable (graphOccursAt G M.a ι)] :
    (if graphOccursAt G M.a ι then (1 : ℝ) else 0) *
        (if X ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x then 1 else 0) *
        (if X (ι p) = M.x p then 1 else 0) = motifIndic G X M ι := by
  classical
  by_cases ha : graphOccursAt G M.a ι <;>
    by_cases hdel : X ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x <;>
    by_cases hx : X (ι p) = M.x p
  · rw [motifIndic_of_occurs _ _ _ _ ((motifOccursAt_del_iff G X M ι p).mpr ⟨ha, hdel, hx⟩)]
    simp only [ha, hdel, hx, ↓reduceIte, mul_one]
  · rw [motifIndic_of_not_occurs _ _ _ _ fun h ↦ hx ((motifOccursAt_del_iff G X M ι p).mp h).2.2]
    simp only [hx, ↓reduceIte, mul_zero]
  · rw [motifIndic_of_not_occurs _ _ _ _ fun h ↦ hdel ((motifOccursAt_del_iff G X M ι p).mp h).2.1]
    simp only [hdel, ↓reduceIte, zero_mul, mul_zero]
  · rw [motifIndic_of_not_occurs _ _ _ _ fun h ↦ hdel ((motifOccursAt_del_iff G X M ι p).mp h).2.1]
    simp only [hdel, ↓reduceIte, zero_mul, mul_zero]
  all_goals
    rw [motifIndic_of_not_occurs _ _ _ _ fun h ↦ ha ((motifOccursAt_del_iff G X M ι p).mp h).1]
    simp only [ha, ↓reduceIte, zero_mul]

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ}

private lemma expectedObs_sum {ι : Type*} (s : Finset ι) (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ)
    (f : ι → (V → Fin n) → ℝ) :
    expectedObs G r P₀ t (fun X ↦ ∑ i ∈ s, f i X) = ∑ i ∈ s, expectedObs G r P₀ t (f i) := by
  simp_rw [expectedObs_def, Finset.sum_mul]; exact Finset.sum_comm

private lemma expectedObs_extSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ)
    (S : Finset (Motif (m + 1) n)) (ι : Fin m ↪ V)
    [DecidablePred fun j : V ↦ j ∉ Set.range ι] :
    expectedObs G r P₀ t₀ (fun X ↦ ∑ M' ∈ S, ∑ j : V,
        if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0) =
      ∑ M' ∈ S, ∑ j : V,
        if hj : j ∉ Set.range ι then expectedMotifIndic G r P₀ t₀ M' (extendEmbLast ι j hj)
        else 0 := by
  rw [expectedObs_sum]; refine Finset.sum_congr rfl fun M' _ ↦ ?_
  rw [expectedObs_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∉ Set.range ι
  · simp_rw [dite_eq_left hj]; rfl
  · simp_rw [dite_eq_right hj, expectedObs_def, zero_mul, Finset.sum_const_zero]

private lemma expectedObs_odeTerm (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ) (a b : ℝ)
    (f₁ f₂ : (V → Fin n) → ℝ) (g₁ g₂ : Fin n → ℝ) (ι : Fin m ↪ V)
    (S₁ S₂ : Fin n → Finset (Motif (m + 1) n)) [DecidablePred fun j : V ↦ j ∉ Set.range ι] :
    expectedObs G r P₀ t₀ (fun X ↦ a * f₁ X - b * f₂ X +
        (∑ c : Fin n, g₁ c * ∑ M' ∈ S₁ c, ∑ j : V,
          if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0) -
        (∑ c : Fin n, g₂ c * ∑ M' ∈ S₂ c, ∑ j : V,
          if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0)) =
      a * expectedObs G r P₀ t₀ f₁ - b * expectedObs G r P₀ t₀ f₂ +
        (∑ c : Fin n, g₁ c * ∑ M' ∈ S₁ c, ∑ j : V,
          if hj : j ∉ Set.range ι then expectedMotifIndic G r P₀ t₀ M' (extendEmbLast ι j hj)
          else 0) -
        (∑ c : Fin n, g₂ c * ∑ M' ∈ S₂ c, ∑ j : V,
          if hj : j ∉ Set.range ι then expectedMotifIndic G r P₀ t₀ M' (extendEmbLast ι j hj)
          else 0) := by
  have hlin : expectedObs G r P₀ t₀ (fun X ↦ a * f₁ X - b * f₂ X) =
      a * expectedObs G r P₀ t₀ f₁ - b * expectedObs G r P₀ t₀ f₂ := by
    simp only [expectedObs_def, sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
  have h1 : ∀ S : Fin n → Finset (Motif (m + 1) n), ∀ g : Fin n → ℝ,
      expectedObs G r P₀ t₀ (fun X ↦ ∑ c : Fin n, g c * ∑ M' ∈ S c, ∑ j : V,
        if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0) =
      ∑ c : Fin n, g c * ∑ M' ∈ S c, ∑ j : V,
        if hj : j ∉ Set.range ι then expectedMotifIndic G r P₀ t₀ M' (extendEmbLast ι j hj)
        else 0 := fun S g ↦ by
    rw [expectedObs_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [show (fun X ↦ g c * ∑ M' ∈ S c, ∑ j : V, if hj : j ∉ Set.range ι then
        motifIndic G X M' (extendEmbLast ι j hj) else 0) = g c • _ from rfl,
      expectedObs_smul, expectedObs_extSum]
  have hsplit : expectedObs G r P₀ t₀ (fun X ↦ a * f₁ X - b * f₂ X +
      (∑ c : Fin n, g₁ c * ∑ M' ∈ S₁ c, ∑ j : V,
        if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0) -
      (∑ c : Fin n, g₂ c * ∑ M' ∈ S₂ c, ∑ j : V,
        if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0)) =
      expectedObs G r P₀ t₀ (fun X ↦ a * f₁ X - b * f₂ X) +
        expectedObs G r P₀ t₀ (fun X ↦ ∑ c : Fin n, g₁ c * ∑ M' ∈ S₁ c, ∑ j : V,
          if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0) -
        expectedObs G r P₀ t₀ (fun X ↦ ∑ c : Fin n, g₂ c * ∑ M' ∈ S₂ c, ∑ j : V,
          if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0) := by
    simp only [expectedObs_def, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit, hlin, h1 S₁ g₁, h1 S₂ g₂]

private lemma sum_expectedMotifIndic_ext (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ) (M' : Motif (m + 1) n)
    [∀ ι : Fin m ↪ V, DecidablePred fun j : V ↦ j ∉ Set.range ι] :
    (∑ ι : Fin m ↪ V, ∑ j : V,
        if hj : j ∉ Set.range ι then expectedMotifIndic G r P₀ t₀ M' (extendEmbLast ι j hj)
        else 0) = expectedMotifCount G r P₀ t₀ M' := by
  classical
  rw [expectedMotifCount_eq_sum_expectedMotifIndic]; symm
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (m + 1) ↪ V))
    (fun ι' ↦ Fin.castSuccEmb.trans ι')]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ Set.range ι)))
    fun j _ hj ↦ by simp [show j ∈ Set.range ι by simpa using hj]]
  refine Finset.sum_bij (fun ι' _ ↦ ι' (Fin.last m))
    (fun ι' hι' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨q, hq⟩ ↦
      (Fin.castSucc_lt_last q).ne (ι'.injective
        ((DFunLike.congr_fun (Finset.mem_filter.mp hι').2 q).trans hq))⟩)
    (fun ι₁ h₁ ι₂ h₂ heq ↦ by
      have hp1 := (Finset.mem_filter.mp h₁).2; have hp2 := (Finset.mem_filter.mp h₂).2
      ext u; induction u using Fin.lastCases with
      | last => exact heq
      | cast q => exact (DFunLike.congr_fun hp1 q).trans (DFunLike.congr_fun hp2 q).symm)
    (fun j hj ↦ ⟨extendEmbLast ι j (Finset.mem_filter.mp hj).2, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, castSuccEmb_trans_extendEmbLast ι j _⟩, extendEmbLast_last ι j _⟩)
    fun ι' hι' ↦ ?_
  have hproj : Fin.castSuccEmb.trans ι' = ι := (Finset.mem_filter.mp hι').2
  have hj' : ι' (Fin.last m) ∉ Set.range ι := fun ⟨q, hq⟩ ↦
    (Fin.castSucc_lt_last q).ne (ι'.injective ((DFunLike.congr_fun hproj q).trans hq))
  rw [dite_eq_left hj']
  congr 1
  ext u; induction u using Fin.lastCases with
  | last => exact (extendEmbLast_last ι (ι' (Fin.last m)) hj').symm
  | cast q =>
    exact (DFunLike.congr_fun hproj q).trans (extendEmbLast_castSucc ι (ι' (Fin.last m)) hj' q).symm

private lemma motifIndic_deriv_p_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (X : V → Fin n) (M : Motif (m + 1) n) (ι : Fin (m + 1) ↪ V)
    (p : Fin (m + 1)) [Decidable (graphOccursAt G M.a ι)] :
    (if graphOccursAt G M.a ι then (1 : ℝ) else 0) *
      (∑ k ∈ Finset.univ.erase (X (ι p)),
        (if X ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x then (1 : ℝ) else 0) *
          ((if k = M.x p then (1 : ℝ) else 0) - (if X (ι p) = M.x p then 1 else 0)) *
          singleFlipRate G r X (ι p) k) =
      ∑ k : Fin n,
        ((r.R0 k (M.x p) + ∑ c : Fin n, (M.cDegree p c : ℝ) * r.R1 k (M.x p) c) *
            motifIndic G X (M.replaceLabel p k) ι -
          (r.R0 (M.x p) k + ∑ c : Fin n, (M.cDegree p c : ℝ) * r.R1 (M.x p) k c) *
            motifIndic G X M ι +
          (∑ c : Fin n, r.R1 k (M.x p) c *
            ∑ M' ∈ motifExtSet (M.replaceLabel p k) p c, ∑ j : V,
              if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0) -
          (∑ c : Fin n, r.R1 (M.x p) k c *
            ∑ M' ∈ motifExtSet M p c, ∑ j : V,
              if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0)) := by
  have hadd :
      (∑ k ∈ Finset.univ.erase (X (ι p)),
        (if X ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x then (1 : ℝ) else 0) *
          ((if k = M.x p then (1 : ℝ) else 0) - (if X (ι p) = M.x p then 1 else 0)) *
          singleFlipRate G r X (ι p) k) =
      ∑ k : Fin n,
        (if X ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x then (1 : ℝ) else 0) *
          ((if k = M.x p then (1 : ℝ) else 0) - (if X (ι p) = M.x p then 1 else 0)) *
          singleFlipRate G r X (ι p) k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (X (ι p)))]; simp
  rw [hadd, Finset.mul_sum]; simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  have hpos :
      (∑ x : Fin n, (if graphOccursAt G M.a ι then (1 : ℝ) else 0) *
          ((if X ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x then (1 : ℝ) else 0) *
            (if x = M.x p then (1 : ℝ) else 0) * singleFlipRate G r X (ι p) x)) =
      ∑ k : Fin n, motifIndic G X (M.replaceLabel p k) ι *
        singleFlipRate G r X (ι p) (M.x p) := by
    rw [Finset.sum_eq_single (M.x p) (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp only [↓reduceIte, mul_one, ← Finset.sum_mul, ← mul_assoc]
    exact congrArg (· * singleFlipRate G r X (ι p) (M.x p))
      (sum_motifIndic_replaceLabel_eq G X M ι p).symm
  have hneg :
      (∑ x : Fin n, (if graphOccursAt G M.a ι then (1 : ℝ) else 0) *
          ((if X ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x then (1 : ℝ) else 0) *
            (if X (ι p) = M.x p then (1 : ℝ) else 0) * singleFlipRate G r X (ι p) x)) =
      ∑ k : Fin n, motifIndic G X M ι * singleFlipRate G r X (ι p) k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← mul_assoc, ← mul_assoc, motifIndic_eq_prod G X M ι p]
  have hpos_exp : (∑ k : Fin n, motifIndic G X (M.replaceLabel p k) ι *
        singleFlipRate G r X (ι p) (M.x p)) =
      ∑ k : Fin n,
        ((r.R0 k (M.x p) + ∑ c : Fin n, (M.cDegree p c : ℝ) * r.R1 k (M.x p) c) *
            motifIndic G X (M.replaceLabel p k) ι +
          ∑ c : Fin n, r.R1 k (M.x p) c *
            ∑ M' ∈ motifExtSet (M.replaceLabel p k) p c, ∑ j : V,
              if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hs := motifIndic_mul_singleFlipRate_eq G r X (M.replaceLabel p k) ι p (M.x p)
      simpa [Function.update_self, Motif.cDegree_replaceLabel_self] using hs
  have hneg_exp : (∑ k : Fin n, motifIndic G X M ι * singleFlipRate G r X (ι p) k) =
      ∑ k : Fin n,
        ((r.R0 (M.x p) k + ∑ c : Fin n, (M.cDegree p c : ℝ) * r.R1 (M.x p) k c) *
            motifIndic G X M ι +
          ∑ c : Fin n, r.R1 (M.x p) k c * ∑ M' ∈ motifExtSet M p c, ∑ j : V,
            if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0) :=
    Finset.sum_congr rfl fun k _ ↦ motifIndic_mul_singleFlipRate_eq G r X M ι p k
  rw [hpos, hneg, hpos_exp, hneg_exp, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

/-- **Individual-level moment ODE (`\eqref{eq:ddtxai}`)**: exact derivative of `⟨[x_ι^a]⟩(t)`. -/
theorem hasDerivAt_expectedMotifIndic_rates (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ) (M : Motif m n)
    (ι : Fin m ↪ V) :
    HasDerivAt (fun t ↦ expectedMotifIndic G r P₀ t M ι)
      (∑ p : Fin m, ∑ k : Fin n,
        ((r.R0 k (M.x p) + ∑ c : Fin n, (M.cDegree p c : ℝ) * r.R1 k (M.x p) c) *
            expectedMotifIndic G r P₀ t₀ (M.replaceLabel p k) ι -
          (r.R0 (M.x p) k + ∑ c : Fin n, (M.cDegree p c : ℝ) * r.R1 (M.x p) k c) *
            expectedMotifIndic G r P₀ t₀ M ι +
          (∑ c : Fin n, r.R1 k (M.x p) c *
            ∑ M' ∈ motifExtSet (M.replaceLabel p k) p c, ∑ j : V,
              if hj : j ∉ Set.range ι then
                expectedMotifIndic G r P₀ t₀ M' (extendEmbLast ι j hj)
              else 0) -
          (∑ c : Fin n, r.R1 (M.x p) k c *
            ∑ M' ∈ motifExtSet M p c, ∑ j : V,
              if hj : j ∉ Set.range ι then
                expectedMotifIndic G r P₀ t₀ M' (extendEmbLast ι j hj)
              else 0)))
      t₀ := by
  cases m with
  | zero => simpa using hasDerivAt_expectedMotifIndic_zero G r P₀ t₀ M ι
  | succ m' =>
    let _ := Classical.propDecidable (graphOccursAt G M.a ι)
    have hd := hasDerivAt_expectedMotifIndic G r P₀ t₀ M ι
    have hrw : (fun X : V → Fin n ↦
        (if graphOccursAt G M.a ι then (1 : ℝ) else 0) *
          ∑ p : Fin (m' + 1), ∑ k ∈ Finset.univ.erase (X (ι p)),
            (if X ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x then (1 : ℝ) else 0) *
              ((if k = M.x p then (1 : ℝ) else 0) - (if X (ι p) = M.x p then 1 else 0)) *
              singleFlipRate G r X (ι p) k) =
        fun X : V → Fin n ↦ ∑ p : Fin (m' + 1), ∑ k : Fin n,
          ((r.R0 k (M.x p) + ∑ c : Fin n, (M.cDegree p c : ℝ) * r.R1 k (M.x p) c) *
              motifIndic G X (M.replaceLabel p k) ι -
            (r.R0 (M.x p) k + ∑ c : Fin n, (M.cDegree p c : ℝ) * r.R1 (M.x p) k c) *
              motifIndic G X M ι +
            (∑ c : Fin n, r.R1 k (M.x p) c *
              ∑ M' ∈ motifExtSet (M.replaceLabel p k) p c, ∑ j : V,
                if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0) -
            (∑ c : Fin n, r.R1 (M.x p) k c *
              ∑ M' ∈ motifExtSet M p c, ∑ j : V,
                if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0)) :=
      funext fun X ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ motifIndic_deriv_p_eq G r X M ι p
    rw [hrw] at hd
    refine hd.congr_deriv ?_
    rw [expectedObs_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [expectedObs_sum]
    refine Finset.sum_congr rfl fun k _ ↦ expectedObs_odeTerm G r P₀ t₀ _ _ _ _ _ _ ι _ _

/-- **Population-level moment ODE (`\eqref{eq:ddtxa}` / `\eqref{eq:dinvfull1}`, un-divided `R0`
form)**: exact derivative of `⟨[x^a]⟩(t)`. -/
theorem hasDerivAt_expectedMotifCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ) (M : Motif m n) :
    HasDerivAt (fun t ↦ expectedMotifCount G r P₀ t M)
      (∑ p : Fin m, ∑ k : Fin n,
        ((r.R0 k (M.x p) + ∑ c : Fin n, (M.cDegree p c : ℝ) * r.R1 k (M.x p) c) *
            expectedMotifCount G r P₀ t₀ (M.replaceLabel p k) -
          (r.R0 (M.x p) k + ∑ c : Fin n, (M.cDegree p c : ℝ) * r.R1 (M.x p) k c) *
            expectedMotifCount G r P₀ t₀ M +
          (∑ c : Fin n, ∑ M' ∈ motifExtSet (M.replaceLabel p k) p c,
            r.R1 k (M.x p) c * expectedMotifCount G r P₀ t₀ M') -
          (∑ c : Fin n, ∑ M' ∈ motifExtSet M p c,
            r.R1 (M.x p) k c * expectedMotifCount G r P₀ t₀ M')))
      t₀ := by
  have hd : HasDerivAt (fun t ↦ ∑ ι : Fin m ↪ V, expectedMotifIndic G r P₀ t M ι) _ t₀ :=
    HasDerivAt.fun_sum fun ι _ ↦ hasDerivAt_expectedMotifIndic_rates G r P₀ t₀ M ι
  rw [show (fun t ↦ ∑ ι : Fin m ↪ V, expectedMotifIndic G r P₀ t M ι) =
      (fun t ↦ expectedMotifCount G r P₀ t M) from
    funext fun t ↦ (expectedMotifCount_eq_sum_expectedMotifIndic G r P₀ t M).symm] at hd
  refine hd.congr_deriv ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← expectedMotifCount_eq_sum_expectedMotifIndic]
  have hext : ∀ (f : Fin n → Finset (Motif (m + 1) n)) (g : Fin n → ℝ),
      (∑ ι : Fin m ↪ V, ∑ c : Fin n, g c * ∑ M' ∈ f c, ∑ j : V,
        if hj : j ∉ Set.range ι then expectedMotifIndic G r P₀ t₀ M' (extendEmbLast ι j hj)
        else 0) =
      ∑ c : Fin n, g c * ∑ M' ∈ f c, expectedMotifCount G r P₀ t₀ M' := fun f g ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]
    refine congrArg (g c * ·) (Finset.sum_congr rfl fun M' _ ↦ ?_)
    exact sum_expectedMotifIndic_ext G r P₀ t₀ M'
  rw [hext _ (r.R1 k (M.x p)), hext _ (r.R1 (M.x p) k)]

/-- **Population-level moment ODE (`\eqref{eq:dinvfull1}`, `\eqref{eq:ddtxa}`)**: exact derivative
under `0 < n`, distributing `R0 / n` inside the triple sum over `p, k, c`. -/
theorem hasDerivAt_expectedMotifCount_div (hn : 0 < n) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ) (M : Motif m n) :
    HasDerivAt (fun t ↦ expectedMotifCount G r P₀ t M)
      (∑ p : Fin m, ∑ k : Fin n, ∑ c : Fin n,
        ((r.R0 k (M.x p) / (n : ℝ) + (M.cDegree p c : ℝ) * r.R1 k (M.x p) c) *
            expectedMotifCount G r P₀ t₀ (M.replaceLabel p k) -
          (r.R0 (M.x p) k / (n : ℝ) + (M.cDegree p c : ℝ) * r.R1 (M.x p) k c) *
            expectedMotifCount G r P₀ t₀ M +
          (∑ M' ∈ motifExtSet (M.replaceLabel p k) p c,
            r.R1 k (M.x p) c * expectedMotifCount G r P₀ t₀ M') -
          (∑ M' ∈ motifExtSet M p c,
            r.R1 (M.x p) k c * expectedMotifCount G r P₀ t₀ M')))
      t₀ := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  refine (hasDerivAt_expectedMotifCount G r P₀ t₀ M).congr_deriv ?_
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
  have hdiv1 : (n : ℝ) * (r.R0 k (M.x p) / (n : ℝ) *
      expectedMotifCount G r P₀ t₀ (M.replaceLabel p k)) =
      r.R0 k (M.x p) * expectedMotifCount G r P₀ t₀ (M.replaceLabel p k) := by field_simp [hn_ne]
  have hdiv2 : (n : ℝ) * (r.R0 (M.x p) k / (n : ℝ) * expectedMotifCount G r P₀ t₀ M) =
      r.R0 (M.x p) k * expectedMotifCount G r P₀ t₀ M := by field_simp [hn_ne]
  simp only [Finset.sum_mul]; rw [hdiv1, hdiv2]

end MomentODEs

/-! ### Isomorphism Invariance of the Population Moment Hierarchy -/

section IsomorphismInvariance

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ}

/-- Isomorphism `M ≃ₘ N` transports label replacement at `p` to `e.graphIso p`. -/
def Motif.replaceLabel_iso_of_iso {M N : Motif m n} (e : M ≃ₘ N) (p : Fin m) (k : Fin n) :
    M.replaceLabel p k ≃ₘ N.replaceLabel (e.graphIso p) k where
  graphIso := e.graphIso
  map_x q := by
    change Function.update N.x (e.graphIso p) k (e.graphIso q) = Function.update M.x p k q
    by_cases hq : q = p
    · subst hq; simp only [Function.update_self]
    · rw [Function.update_of_ne (e.graphIso.injective.ne hq), Function.update_of_ne hq, e.map_x q]

/-- Isomorphism `M ≃ₘ N` preserves `cDegree`: `N.cDegree (e.graphIso p) c = M.cDegree p c`. -/
theorem Motif.cDegree_eq_of_iso {M N : Motif m n} (e : M ≃ₘ N) (p : Fin m) (c : Fin n) :
    N.cDegree (e.graphIso p) c = M.cDegree p c := by
  classical
  rw [Motif.cDegree_def, Motif.cDegree_def]
  refine Finset.sum_bij (fun q _ ↦ e.graphIso.symm q) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ e.graphIso.symm.injective h)
    (fun q _ ↦ ⟨e.graphIso q, Finset.mem_univ _, e.graphIso.symm_apply_apply q⟩) fun q _ ↦ ?_
  have hadj : N.a.Adj (e.graphIso p) q ↔ M.a.Adj p (e.graphIso.symm q) := by
    rw [← e.graphIso.map_rel_iff, RelIso.apply_symm_apply]
  have hx : N.x q = M.x (e.graphIso.symm q) := by simpa using e.map_x (e.graphIso.symm q)
  simp [hadj, hx]

/-- Expected motif counts are invariant under motif isomorphism `M ≃ₘ N`. -/
theorem expectedMotifCount_congr (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) {M N : Motif m n} (e : M ≃ₘ N) :
    expectedMotifCount G r P₀ t M = expectedMotifCount G r P₀ t N := by
  simp only [expectedMotifCount_def, expectedObs_def]
  exact Finset.sum_congr rfl fun X _ ↦ congrArg (fun k : ℕ ↦ (k : ℝ) * _) (motifCount_congr G X e)

private noncomputable def extendGraphLastIso {M N : Motif m n} (e : M ≃ₘ N)
    (S : Finset (Fin m)) :
    extendGraphLast M.a S ≃g extendGraphLast N.a (S.map e.graphIso.toEquiv.toEmbedding) where
  toFun := Fin.lastCases (Fin.last m) (fun i ↦ (e.graphIso i).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun i ↦ (e.graphIso.symm i).castSucc)
  left_inv u := by induction u using Fin.lastCases <;> simp
  right_inv u := by induction u using Fin.lastCases <;> simp
  map_rel_iff' {u v} := by
    have hmem : ∀ i : Fin m, e.graphIso i ∈ S.map e.graphIso.toEquiv.toEmbedding ↔ i ∈ S :=
      fun i ↦ ⟨fun h ↦ by
        rcases Finset.mem_map.mp h with ⟨j, hj, hij⟩; exact e.graphIso.injective hij ▸ hj,
        fun h ↦ Finset.mem_map.mpr ⟨i, h, rfl⟩⟩
    induction u using Fin.lastCases <;> induction v using Fin.lastCases <;>
      simp only [Equiv.coe_fn_mk, Fin.lastCases_last, Fin.lastCases_castSucc,
        extendGraphLast_adj_last_last, extendGraphLast_adj_last_castSucc,
        extendGraphLast_adj_castSucc_last, extendGraphLast_adj_castSucc, hmem,
        e.graphIso.map_rel_iff]

private lemma extendGraphLastIso_apply {M N : Motif m n} (e : M ≃ₘ N)
    (S : Finset (Fin m)) (u : Fin (m + 1)) :
    extendGraphLastIso e S u =
      Fin.lastCases (Fin.last m) (fun i ↦ (e.graphIso i).castSucc) u := rfl

private noncomputable def extendLastIso {M N : Motif m n} (e : M ≃ₘ N) (c : Fin n)
    (S : Finset (Fin m)) :
    extendMotifLast M c S ≃ₘ extendMotifLast N c (S.map e.graphIso.toEquiv.toEmbedding) where
  graphIso := extendGraphLastIso e S
  map_x u := by
    change (extendMotifLast N c (S.map e.graphIso.toEquiv.toEmbedding)).x
        (extendGraphLastIso e S u) = (extendMotifLast M c S).x u
    rw [extendGraphLastIso_apply]
    induction u using Fin.lastCases with
    | last => simp only [Fin.lastCases_last, extendMotifLast_x_last]
    | cast i => simp only [Fin.lastCases_castSucc, extendMotifLast_x_castSucc, e.map_x i]

/-- Any `≃ₘ`-invariant function on `(m + 1)`-motifs has identical sums over `motifExtSet M p c`
and `motifExtSet N (e.graphIso p) c` when `e : M ≃ₘ N`. -/
theorem motifExtSet_sum_congr {M N : Motif m n} (e : M ≃ₘ N) (p : Fin m) (c : Fin n)
    (f : Motif (m + 1) n → ℝ) (hf : ∀ {A B : Motif (m + 1) n}, Nonempty (A ≃ₘ B) → f A = f B) :
    ∑ M' ∈ motifExtSet M p c, f M' = ∑ N' ∈ motifExtSet N (e.graphIso p) c, f N' := by
  classical
  rw [motifExtSet_def, motifExtSet_def, Finset.sum_image, Finset.sum_image]
  · refine Finset.sum_bij (fun S _ ↦ S.map e.graphIso.toEquiv.toEmbedding)
      (fun S hS ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨p, (Finset.mem_filter.mp hS).2, rfl⟩⟩)
      (fun S₁ _ S₂ _ h ↦ Finset.ext fun q ↦ by
        have h1 : e.graphIso q ∈ S₁.map e.graphIso.toEquiv.toEmbedding ↔
            e.graphIso q ∈ S₂.map e.graphIso.toEquiv.toEmbedding := by rw [h]
        simpa only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
          e.graphIso.injective.eq_iff, exists_eq_right] using h1)
      (fun T hT ↦ ⟨T.map e.graphIso.symm.toEquiv.toEmbedding, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨e.graphIso p, (Finset.mem_filter.mp hT).2,
          e.graphIso.symm_apply_apply p⟩⟩,
        Finset.ext fun q ↦ by
          simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
            exists_exists_and_eq_and, RelIso.apply_symm_apply, exists_eq_right]⟩)
      (fun S _ ↦ hf ⟨extendLastIso e c S⟩)
  · exact fun _ _ _ _ h ↦ extendMotifLast_injective N c h
  · exact fun _ _ _ _ h ↦ extendMotifLast_injective M c h

/-- **Isomorphism invariance of the population moment ODE (Appendix Remark `ii`)**: isomorphic
motifs `M ≃ₘ N` yield identical right-hand sides in `\eqref{eq:dinvfull1}`. -/
theorem expectedMotifCount_odeRHS_congr (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ) {M N : Motif m n} (e : M ≃ₘ N) :
    (∑ p : Fin m, ∑ k : Fin n, ∑ c : Fin n,
      ((r.R0 k (M.x p) / (n : ℝ) + (M.cDegree p c : ℝ) * r.R1 k (M.x p) c) *
          expectedMotifCount G r P₀ t₀ (M.replaceLabel p k) -
        (r.R0 (M.x p) k / (n : ℝ) + (M.cDegree p c : ℝ) * r.R1 (M.x p) k c) *
          expectedMotifCount G r P₀ t₀ M +
        (∑ M' ∈ motifExtSet (M.replaceLabel p k) p c,
          r.R1 k (M.x p) c * expectedMotifCount G r P₀ t₀ M') -
        (∑ M' ∈ motifExtSet M p c,
          r.R1 (M.x p) k c * expectedMotifCount G r P₀ t₀ M'))) =
    (∑ p : Fin m, ∑ k : Fin n, ∑ c : Fin n,
      ((r.R0 k (N.x p) / (n : ℝ) + (N.cDegree p c : ℝ) * r.R1 k (N.x p) c) *
          expectedMotifCount G r P₀ t₀ (N.replaceLabel p k) -
        (r.R0 (N.x p) k / (n : ℝ) + (N.cDegree p c : ℝ) * r.R1 (N.x p) k c) *
          expectedMotifCount G r P₀ t₀ N +
        (∑ N' ∈ motifExtSet (N.replaceLabel p k) p c,
          r.R1 k (N.x p) c * expectedMotifCount G r P₀ t₀ N') -
        (∑ N' ∈ motifExtSet N p c,
          r.R1 (N.x p) k c * expectedMotifCount G r P₀ t₀ N'))) := by
  refine Finset.sum_bij (fun p _ ↦ e.graphIso p) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ e.graphIso.injective h)
    (fun q _ ↦ ⟨e.graphIso.symm q, Finset.mem_univ _, e.graphIso.apply_symm_apply q⟩)
    fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hext1 := motifExtSet_sum_congr (Motif.replaceLabel_iso_of_iso e p k) p c
    (fun A ↦ expectedMotifCount G r P₀ t₀ A) (fun ⟨hiso⟩ ↦ expectedMotifCount_congr G r P₀ t₀ hiso)
  change ∑ M' ∈ motifExtSet (M.replaceLabel p k) p c, expectedMotifCount G r P₀ t₀ M' =
    ∑ N' ∈ motifExtSet (N.replaceLabel (e.graphIso p) k) (e.graphIso p) c,
      expectedMotifCount G r P₀ t₀ N' at hext1
  have hext2 := motifExtSet_sum_congr e p c
    (fun A ↦ expectedMotifCount G r P₀ t₀ A) (fun ⟨hiso⟩ ↦ expectedMotifCount_congr G r P₀ t₀ hiso)
  simp_rw [← Finset.mul_sum]
  rw [e.map_x p, Motif.cDegree_eq_of_iso e p c, expectedMotifCount_congr G r P₀ t₀ e,
    expectedMotifCount_congr G r P₀ t₀ (Motif.replaceLabel_iso_of_iso e p k), hext1, hext2]

end IsomorphismInvariance

end Papers.arxiv_2111_07643
