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

public import Papers.arxiv_2111_07643.NetworkCTMC
public import Papers.arxiv_2111_07643.Motifs
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Moment Indicators, Master-Equation Derivatives, and Sharp Neighborhood Extensions

Formalization of the single-occurrence motif indicators, expectations, master-equation derivative,
and sharp neighborhood extension operator from Sections `\ref{sec:diff:inv}` and Appendix
`\ref{sec:Differential-and}` (`\eqref{eq:motif1}`, `\eqref{eq:motif1exp}`, `\eqref{eq:ddtmMi}`,
`\eqref{eq:split}`) of Bert Wuyts and Jan Sieber (`arXiv:2111.07643`).

## Main declarations

* `Papers.arxiv_2111_07643.motifIndic`, `expectedMotifIndic`, `expectedMotifCount`,
  `expectedNormMotifCount`, `expectedMotifCount_eq_sum_expectedMotifIndic`,
  `expectedNormMotifCount_eq_div`
* `Papers.arxiv_2111_07643.hasDerivAt_expectedMotifIndic_zero`,
  `hasDerivAt_expectedMotifIndic`
* `Papers.arxiv_2111_07643.extendGraphLast`, `extendMotifLast`, `motifExtSet`,
  `extendEmbLast`, `motifIndic_mul_sum_adj_eq`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Appendix `\ref{sec:Differential-and}` (`\eqref{eq:motif1}`–`\eqref{eq:ddtmMi}`,
    `\eqref{eq:split}`): all definitions and theorems above.

## Formalization Notes

None in this sharp indicator and neighborhood split module; see `NeighborhoodErratum.lean` for the
literal `\eqref{eq:nbhdef}` union discrepancy.
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

/-! ### Single-Occurrence Indicators and Expectations -/

section IndicatorsAndExpectations

variable {V : Type*} {m n : ℕ}

/-- Single-occurrence indicator `[x_ι^a](X) ∈ {0, 1}` of motif `M` at `ι` (`\eqref{eq:motif1}`).
-/
noncomputable def motifIndic (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n)
    (ι : Fin m ↪ V) : ℝ :=
  let _ := Classical.propDecidable (motifOccursAt G X M ι)
  if motifOccursAt G X M ι then 1 else 0

/-- Definitional expansion of `motifIndic`. -/
theorem motifIndic_def (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n) (ι : Fin m ↪ V) :
    motifIndic G X M ι =
      (let _ := Classical.propDecidable (motifOccursAt G X M ι)
      if motifOccursAt G X M ι then 1 else 0) := rfl

/-- Evaluation of `motifIndic` using any decidability instance. -/
theorem motifIndic_eq_ite (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n) (ι : Fin m ↪ V)
    [Decidable (motifOccursAt G X M ι)] :
    motifIndic G X M ι = if motifOccursAt G X M ι then 1 else 0 := by
  unfold motifIndic; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _)

/-- Indicator equals `1` when `motifOccursAt G X M ι` holds. -/
theorem motifIndic_of_occurs (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n)
    (ι : Fin m ↪ V) (h : motifOccursAt G X M ι) : motifIndic G X M ι = 1 := by
  classical rw [motifIndic_eq_ite]; simp only [h, ↓reduceIte]

/-- Indicator equals `0` when `motifOccursAt G X M ι` fails. -/
theorem motifIndic_of_not_occurs (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n)
    (ι : Fin m ↪ V) (h : ¬ motifOccursAt G X M ι) : motifIndic G X M ι = 0 := by
  classical rw [motifIndic_eq_ite]; simp only [h, ↓reduceIte]

/-- Factorization `δ_a(A_ι) δ_x(X_ι)` of `motifIndic` (`\eqref{eq:motif1}`). -/
theorem motifIndic_eq_mul (G : SimpleGraph V) (X : V → Fin n) (M : Motif m n) (ι : Fin m ↪ V)
    [Decidable (graphOccursAt G M.a ι)] [Decidable (∀ p : Fin m, X (ι p) = M.x p)] :
    motifIndic G X M ι =
      (if graphOccursAt G M.a ι then (1 : ℝ) else 0) *
        (if ∀ p : Fin m, X (ι p) = M.x p then (1 : ℝ) else 0) := by
  classical
  rw [motifIndic_eq_ite]
  by_cases ha : graphOccursAt G M.a ι <;> by_cases hx : ∀ p : Fin m, X (ι p) = M.x p
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨ha, funext hx⟩)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx)), mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (fun p ↦ congrFun h.2 p) hx),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx), mul_zero]
  all_goals
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 ha),
      ite_eq_right_iff.mpr (fun h ↦ absurd h ha), zero_mul]

/-- Summing `motifIndic G X M ι` over all `ι : Fin m ↪ V` yields `(motifCount G X M : ℝ)`. -/
theorem sum_motifIndic_eq_motifCount [Fintype V] (G : SimpleGraph V) (X : V → Fin n)
    (M : Motif m n) : ∑ ι : Fin m ↪ V, motifIndic G X M ι = (motifCount G X M : ℝ) := by
  classical
  rw [motifCount_eq_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun ι _ ↦ by rw [motifIndic_eq_ite]; split_ifs <;> simp

variable [Fintype V] [DecidableEq V]

/-- Expected single-occurrence indicator `⟨[x_ι^a]⟩(t)` (`\eqref{eq:motif1exp}`). -/
noncomputable def expectedMotifIndic (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (M : Motif m n) (ι : Fin m ↪ V) : ℝ :=
  expectedObs G r P₀ t (fun X ↦ motifIndic G X M ι)

/-- Definitional expansion of `expectedMotifIndic`. -/
theorem expectedMotifIndic_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (M : Motif m n) (ι : Fin m ↪ V) :
    expectedMotifIndic G r P₀ t M ι = expectedObs G r P₀ t (fun X ↦ motifIndic G X M ι) := rfl

/-- Expected total motif count `⟨[x^a]⟩(t)` at time `t`. -/
noncomputable def expectedMotifCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (M : Motif m n) : ℝ :=
  expectedObs G r P₀ t (fun X ↦ (motifCount G X M : ℝ))

/-- Definitional expansion of `expectedMotifCount`. -/
theorem expectedMotifCount_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (M : Motif m n) :
    expectedMotifCount G r P₀ t M = expectedObs G r P₀ t (fun X ↦ (motifCount G X M : ℝ)) := rfl

/-- Expected normalized motif count `⟨[[x^a]]⟩(t)` at time `t`. -/
noncomputable def expectedNormMotifCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (M : Motif m n) : ℝ :=
  expectedObs G r P₀ t (fun X ↦ normMotifCount G X M)

/-- Definitional expansion of `expectedNormMotifCount`. -/
theorem expectedNormMotifCount_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (M : Motif m n) :
    expectedNormMotifCount G r P₀ t M = expectedObs G r P₀ t (fun X ↦ normMotifCount G X M) := rfl

/-- `⟨[x^a]⟩(t)` equals the sum of `⟨[x_ι^a]⟩(t)` over all `ι : Fin m ↪ V`. -/
theorem expectedMotifCount_eq_sum_expectedMotifIndic (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (M : Motif m n) :
    expectedMotifCount G r P₀ t M = ∑ ι : Fin m ↪ V, expectedMotifIndic G r P₀ t M ι := by
  simp_rw [expectedMotifCount_def, expectedMotifIndic_def, expectedObs_def,
    ← sum_motifIndic_eq_motifCount, Finset.sum_mul]
  exact Finset.sum_comm

/-- `⟨[[x^a]]⟩(t)` equals `⟨[x^a]⟩(t) / [a]`. -/
theorem expectedNormMotifCount_eq_div (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (M : Motif m n) :
    expectedNormMotifCount G r P₀ t M =
      expectedMotifCount G r P₀ t M / (unlabeledCount G M.a : ℝ) := by
  simp_rw [expectedNormMotifCount_def, expectedMotifCount_def, expectedObs_def,
    normMotifCount_def, div_mul_eq_mul_div, ← Finset.sum_div]

end IndicatorsAndExpectations

/-! ### Master-Equation Derivative of Single-Occurrence Indicators -/

section MasterEquationMotifDeriv

/-- Decomposition of `motifOccursAt` at `(m + 1)`-motif `M` into deleted motif and label at `p`. -/
lemma motifOccursAt_del_iff {V : Type*} {m n : ℕ} (G : SimpleGraph V) (Y : V → Fin n)
    (M : Motif (m + 1) n) (ι : Fin (m + 1) ↪ V) (p : Fin (m + 1)) :
    motifOccursAt G Y M ι ↔ graphOccursAt G M.a ι ∧
      Y ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x ∧ Y (ι p) = M.x p := by
  rw [motifOccursAt_def, and_congr_right_iff]; intro _
  refine ⟨fun h ↦ ⟨funext fun r ↦ ?_, congrFun h p⟩, fun ⟨hdel, hp⟩ ↦ funext fun q ↦ ?_⟩
  · simpa [Motif.deleteNode_x] using congrFun h (p.succAbove r)
  · by_cases hq : q = p
    · subst hq; exact hp
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
      simpa [Motif.deleteNode_x] using congrFun hdel r

private lemma motifIndic_update_sub_eq {V : Type*} [DecidableEq V] {m n : ℕ} (X : V → Fin n)
    (M : Motif (m + 1) n) (ι : Fin (m + 1) ↪ V) (G : SimpleGraph V) (p : Fin (m + 1))
    (k : Fin n) [Decidable (graphOccursAt G M.a ι)] :
    motifIndic G (Function.update X (ι p) k) M ι - motifIndic G X M ι =
      (if graphOccursAt G M.a ι then (1 : ℝ) else 0) *
        (if X ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x then (1 : ℝ) else 0) *
          ((if k = M.x p then (1 : ℝ) else 0) - (if X (ι p) = M.x p then 1 else 0)) := by
  classical
  have hrest : (Function.update X (ι p) k) ∘ (p.succAboveEmb.trans ι) =
      X ∘ (p.succAboveEmb.trans ι) := funext fun q ↦ by
    change Function.update X (ι p) k (ι (p.succAbove q)) = X (ι (p.succAbove q))
    exact Function.update_of_ne (fun h ↦ p.succAbove_ne q (ι.injective h)) k X
  have h1 := motifOccursAt_del_iff G (Function.update X (ι p) k) M ι p
  have h2 := motifOccursAt_del_iff G X M ι p
  rw [hrest, Function.update_self] at h1
  rw [motifIndic_eq_ite, motifIndic_eq_ite]
  by_cases ha : graphOccursAt G M.a ι <;>
    by_cases hdel : X ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x <;>
    simp only [h1, h2, ha, hdel, ↓reduceIte, true_and, false_and, and_false, one_mul, sub_self,
      mul_zero, zero_mul]

variable {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ}

/-- For order `0`, `expectedMotifIndic` is constant with zero derivative. -/
theorem hasDerivAt_expectedMotifIndic_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ) (M : Motif 0 n) (ι : Fin 0 ↪ V) :
    HasDerivAt (fun t ↦ expectedMotifIndic G r P₀ t M ι) 0 t₀ := by
  have hd := hasDerivAt_expectedObs_singleFlip G r P₀ t₀ (fun X ↦ motifIndic G X M ι)
  have hzero : (∑ i : V, ∑ k : Fin n, expectedObs G r P₀ t₀
      (fun X ↦ singleFlipRate G r X i k *
        (motifIndic G (Function.update X i k) M ι - motifIndic G X M ι))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      have hc : ∀ X : V → Fin n, motifIndic G (Function.update X i k) M ι = motifIndic G X M ι :=
        fun X ↦ by
          have ho : ∀ Y : V → Fin n, motifOccursAt G Y M ι :=
            fun Y ↦ (motifOccursAt_iff _ _ _ _).mpr ⟨fun p ↦ p.elim0, fun p ↦ p.elim0⟩
          rw [motifIndic_of_occurs _ _ _ _ (ho _), motifIndic_of_occurs _ _ _ _ (ho _)]
      simp_rw [hc, sub_self, mul_zero, expectedObs_def, zero_mul, Finset.sum_const_zero]
  rwa [hzero] at hd

/-- **Master-equation derivative of a single-occurrence indicator (`\eqref{eq:ddtmMi}`)**:
`d/dt ⟨[x_ι^a]⟩` factored over motif positions `p`, states `k ≠ X(ι p)`, and `x_{p ↦ ∅}`. -/
theorem hasDerivAt_expectedMotifIndic (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t₀ : ℝ) (M : Motif (m + 1) n)
    (ι : Fin (m + 1) ↪ V) [Decidable (graphOccursAt G M.a ι)] :
    HasDerivAt (fun t ↦ expectedMotifIndic G r P₀ t M ι)
      (expectedObs G r P₀ t₀ fun X ↦
        (if graphOccursAt G M.a ι then (1 : ℝ) else 0) *
          ∑ p : Fin (m + 1), ∑ k ∈ Finset.univ.erase (X (ι p)),
            (if X ∘ (p.succAboveEmb.trans ι) = (M.deleteNode p).x then (1 : ℝ) else 0) *
              ((if k = M.x p then (1 : ℝ) else 0) - (if X (ι p) = M.x p then 1 else 0)) *
              singleFlipRate G r X (ι p) k) t₀ := by
  classical
  refine (hasDerivAt_expectedObs_singleFlip G r P₀ t₀ (fun X ↦ motifIndic G X M ι)).congr_deriv ?_
  simp only [expectedObs_def]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
  refine Finset.sum_congr rfl fun X _ ↦ congrArg (· * probDistAt G r P₀ t₀ X) ?_
  have hzero : ∀ i : V, i ∉ Finset.univ.map ι →
      (∑ k : Fin n, singleFlipRate G r X i k *
        (motifIndic G (Function.update X i k) M ι - motifIndic G X M ι)) = 0 := fun i hi ↦
    Finset.sum_eq_zero fun k _ ↦ by
      have hcomp : Function.update X i k ∘ ι = X ∘ ι := funext fun q ↦ by
        change Function.update X i k (ι q) = X (ι q)
        exact Function.update_of_ne (fun h ↦ hi (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, h⟩)) k X
      have hsame : motifOccursAt G (Function.update X i k) M ι ↔ motifOccursAt G X M ι := by
        rw [motifOccursAt_def, motifOccursAt_def, hcomp]
      rw [motifIndic_eq_ite, motifIndic_eq_ite]; simp only [hsame, sub_self, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) (fun i _ hi ↦ hzero i hi),
    Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (X (ι p)))]
  have hdiag : singleFlipRate G r X (ι p) (X (ι p)) *
      (motifIndic G (Function.update X (ι p) (X (ι p))) M ι - motifIndic G X M ι) = 0 := by simp
  rw [hdiag, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [motifIndic_update_sub_eq X M ι G p k]; ring

end MasterEquationMotifDeriv

/-! ### Sharp Neighborhood Extension Set and Split Identity -/

section NeighborhoodSplit

private lemma simpleGraph_ext_adj {α : Type*} {G₁ G₂ : SimpleGraph α}
    (h : ∀ u v, G₁.Adj u v ↔ G₂.Adj u v) : G₁ = G₂ :=
  SimpleGraph.ext_iff.mpr (funext fun u ↦ funext fun v ↦ propext (h u v))

/-- Graph on `Fin (m + 1)` extending `a : SimpleGraph (Fin m)` by linking `Fin.last m` to `S`. -/
def extendGraphLast {m : ℕ} (a : SimpleGraph (Fin m)) (S : Finset (Fin m)) :
    SimpleGraph (Fin (m + 1)) where
  Adj u v := Fin.lastCases (Fin.lastCases False (· ∈ S))
    (fun i ↦ Fin.lastCases (i ∈ S) (fun j ↦ a.Adj i j)) u v
  symm := ⟨fun {u v} h ↦ by
    induction u using Fin.lastCases <;> induction v using Fin.lastCases <;> simp_all [a.adj_comm]⟩
  loopless := ⟨fun u h ↦ by induction u using Fin.lastCases <;> simp_all⟩

/-- Self-adjacency at `Fin.last m` in `extendGraphLast a S` is `False`. -/
theorem extendGraphLast_adj_last_last {m : ℕ} (a : SimpleGraph (Fin m))
    (S : Finset (Fin m)) : (extendGraphLast a S).Adj (Fin.last m) (Fin.last m) ↔ False := by
  change Fin.lastCases _ _ (Fin.last m) (Fin.last m) ↔ False; simp

@[simp]
theorem extendGraphLast_adj_last_castSucc {m : ℕ} (a : SimpleGraph (Fin m))
    (S : Finset (Fin m)) (j : Fin m) :
    (extendGraphLast a S).Adj (Fin.last m) j.castSucc ↔ j ∈ S := by
  change Fin.lastCases _ _ (Fin.last m) j.castSucc ↔ j ∈ S; simp

@[simp]
theorem extendGraphLast_adj_castSucc_last {m : ℕ} (a : SimpleGraph (Fin m))
    (S : Finset (Fin m)) (i : Fin m) :
    (extendGraphLast a S).Adj i.castSucc (Fin.last m) ↔ i ∈ S := by
  change Fin.lastCases _ _ i.castSucc (Fin.last m) ↔ i ∈ S; simp

@[simp]
theorem extendGraphLast_adj_castSucc {m : ℕ} (a : SimpleGraph (Fin m))
    (S : Finset (Fin m)) (i j : Fin m) :
    (extendGraphLast a S).Adj i.castSucc j.castSucc ↔ a.Adj i j := by
  change Fin.lastCases _ _ i.castSucc j.castSucc ↔ a.Adj i j; simp

/-- Extend `M : Motif m n` by appending a `c`-labeled node at `Fin.last m` with neighbor set `S`.
-/
def extendMotifLast {m n : ℕ} (M : Motif m n) (c : Fin n) (S : Finset (Fin m)) :
    Motif (m + 1) n where
  a := extendGraphLast M.a S
  x := Fin.lastCases c M.x

/-- Definitional expansion of `extendMotifLast`. -/
theorem extendMotifLast_def {m n : ℕ} (M : Motif m n) (c : Fin n) (S : Finset (Fin m)) :
    extendMotifLast M c S = ⟨extendGraphLast M.a S, Fin.lastCases c M.x⟩ := rfl

@[simp]
theorem extendMotifLast_a {m n : ℕ} (M : Motif m n) (c : Fin n) (S : Finset (Fin m)) :
    (extendMotifLast M c S).a = extendGraphLast M.a S := rfl

@[simp]
theorem extendMotifLast_x_last {m n : ℕ} (M : Motif m n) (c : Fin n) (S : Finset (Fin m)) :
    (extendMotifLast M c S).x (Fin.last m) = c := by simp [extendMotifLast]

@[simp]
theorem extendMotifLast_x_castSucc {m n : ℕ} (M : Motif m n) (c : Fin n)
    (S : Finset (Fin m)) (i : Fin m) : (extendMotifLast M c S).x i.castSucc = M.x i := by
  simp [extendMotifLast]

@[simp]
theorem extendMotifLast_deleteNode {m n : ℕ} (M : Motif m n) (c : Fin n) (S : Finset (Fin m)) :
    (extendMotifLast M c S).deleteNode (Fin.last m) = M := by
  refine Motif.ext (simpleGraph_ext_adj fun i j ↦ ?_) (funext fun i ↦ ?_) <;>
    simp [Fin.succAbove_last]

/-- Injectivity of `extendMotifLast M c` in the neighbor set `S`. -/
theorem extendMotifLast_injective {m n : ℕ} (M : Motif m n) (c : Fin n) :
    Function.Injective (extendMotifLast M c) := fun _ _ h ↦ Finset.ext fun q ↦ by
  simpa using congrArg (fun M' : Motif (m + 1) n ↦ M'.a.Adj (Fin.last m) q.castSucc) h

/-- Sharp neighborhood extension set `\mathcal{N}_p^c(x^a)`: all `(m + 1)`-motifs attaching a
new `c`-labeled node at `Fin.last m` adjacent to `p.castSucc`. -/
noncomputable def motifExtSet {m n : ℕ} (M : Motif m n) (p : Fin m) (c : Fin n) :
    Finset (Motif (m + 1) n) :=
  let _ := Classical.decEq (Motif (m + 1) n)
  (Finset.univ.filter fun S : Finset (Fin m) ↦ p ∈ S).image (extendMotifLast M c)

/-- Definitional expansion of `motifExtSet`. -/
theorem motifExtSet_def {m n : ℕ} (M : Motif m n) (p : Fin m) (c : Fin n)
    [DecidableEq (Motif (m + 1) n)] :
    motifExtSet M p c =
      (Finset.univ.filter fun S : Finset (Fin m) ↦ p ∈ S).image (extendMotifLast M c) := by
  unfold motifExtSet; exact congrArg (fun d ↦ @Finset.image _ _ d _ _) (Subsingleton.elim _ _)

@[simp]
theorem mem_motifExtSet_iff {m n : ℕ} {M : Motif m n} {p : Fin m} {c : Fin n}
    {M' : Motif (m + 1) n} :
    M' ∈ motifExtSet M p c ↔
      M'.x (Fin.last m) = c ∧ M'.deleteNode (Fin.last m) = M ∧
        M'.a.Adj (Fin.last m) p.castSucc := by
  classical
  rw [motifExtSet_def, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨extendMotifLast_x_last M c S, extendMotifLast_deleteNode M c S,
      (extendGraphLast_adj_last_castSucc M.a S p).mpr (Finset.mem_filter.mp hS).2⟩
  · rintro ⟨hx, hdel, hadj⟩
    refine ⟨Finset.univ.filter (fun q : Fin m ↦ M'.a.Adj (Fin.last m) q.castSucc),
      by simp [hadj], Motif.ext (simpleGraph_ext_adj fun u v ↦ ?_) (funext fun u ↦ ?_)⟩
    · induction u using Fin.lastCases with
      | last => induction v using Fin.lastCases <;> simp
      | cast i => induction v using Fin.lastCases with
        | last => simp [M'.a.adj_comm]
        | cast j =>
          simpa [Fin.succAbove_last] using (congrArg (fun Z : Motif m n ↦ Z.a.Adj i j) hdel).symm
    · induction u using Fin.lastCases with
      | last => simp [hx]
      | cast i =>
        simpa [Fin.succAbove_last] using (congrArg (fun Z : Motif m n ↦ Z.x i) hdel).symm

/-- Extend an embedding `ι : Fin m ↪ V` by appending `j ∉ Set.range ι` at `Fin.last m`. -/
def extendEmbLast {V : Type*} {m : ℕ} (ι : Fin m ↪ V) (j : V) (hj : j ∉ Set.range ι) :
    Fin (m + 1) ↪ V where
  toFun := Fin.lastCases j ι
  inj' p q hpq := by
    induction p using Fin.lastCases <;> induction q using Fin.lastCases
    · rfl
    · exact absurd ⟨_, by simpa using hpq.symm⟩ hj
    · exact absurd ⟨_, by simpa using hpq⟩ hj
    · exact congrArg Fin.castSucc (ι.injective (by simpa using hpq))

@[simp]
theorem extendEmbLast_last {V : Type*} {m : ℕ} (ι : Fin m ↪ V) (j : V)
    (hj : j ∉ Set.range ι) : extendEmbLast ι j hj (Fin.last m) = j := by
  change Fin.lastCases j ι (Fin.last m) = j; simp

@[simp]
theorem extendEmbLast_castSucc {V : Type*} {m : ℕ} (ι : Fin m ↪ V) (j : V)
    (hj : j ∉ Set.range ι) (i : Fin m) : extendEmbLast ι j hj i.castSucc = ι i := by
  change Fin.lastCases j ι i.castSucc = ι i; simp

@[simp]
theorem castSuccEmb_trans_extendEmbLast {V : Type*} {m : ℕ} (ι : Fin m ↪ V) (j : V)
    (hj : j ∉ Set.range ι) : Fin.castSuccEmb.trans (extendEmbLast ι j hj) = ι := by ext i; simp

@[simp]
theorem succAbove_last_trans_extendEmbLast {V : Type*} {m : ℕ} (ι : Fin m ↪ V) (j : V)
    (hj : j ∉ Set.range ι) : (Fin.last m).succAboveEmb.trans (extendEmbLast ι j hj) = ι := by
  ext i; simp [Fin.succAbove_last]

/-- **Neighbor-split identity (`\eqref{eq:split}`)**: splitting the `c`-neighbors of `ι p` into
internal neighbors (`M.cDegree p c`) and outside neighbors (`motifExtSet M p c`). -/
theorem motifIndic_mul_sum_adj_eq {V : Type*} [Fintype V] {m n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → Fin n)
    (M : Motif m n) (ι : Fin m ↪ V) (p : Fin m) (c : Fin n)
    [DecidablePred fun j : V ↦ j ∉ Set.range ι] :
    motifIndic G X M ι * (∑ j : V, if G.Adj (ι p) j ∧ X j = c then (1 : ℝ) else 0) =
      (M.cDegree p c : ℝ) * motifIndic G X M ι +
        ∑ M' ∈ motifExtSet M p c, ∑ j : V,
          if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0 := by
  classical
  by_cases hocc : motifOccursAt G X M ι
  · rw [motifIndic_of_occurs _ _ _ _ hocc, one_mul, mul_one]
    have hsplit : (∑ j : V, if G.Adj (ι p) j ∧ X j = c then (1 : ℝ) else 0) =
        (∑ j : V, if j ∈ Set.range ι ∧ G.Adj (ι p) j ∧ X j = c then (1 : ℝ) else 0) +
        (∑ j : V, if j ∉ Set.range ι ∧ G.Adj (ι p) j ∧ X j = c then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ Set.range ι <;> simp [hj]
    have hin : (∑ j : V, if j ∈ Set.range ι ∧ G.Adj (ι p) j ∧ X j = c then (1 : ℝ) else 0) =
        (M.cDegree p c : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) fun j _ hj ↦ by
        simp [show j ∉ Set.range ι from fun ⟨q, hq⟩ ↦
          hj (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, hq⟩)],
        Finset.sum_map, Motif.cDegree_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hocc' := (motifOccursAt_iff G X M ι).mp hocc
      simp [show ι q ∈ Set.range ι from ⟨q, rfl⟩, hocc'.1 p q, hocc'.2 q]
    have hout : (∑ M' ∈ motifExtSet M p c, ∑ j : V,
        if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0) =
        ∑ j : V, if j ∉ Set.range ι ∧ G.Adj (ι p) j ∧ X j = c then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∉ Set.range ι
      · have hdrop : (∑ M' ∈ motifExtSet M p c,
              if h : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j h) else 0) =
            ∑ M' ∈ motifExtSet M p c, motifIndic G X M' (extendEmbLast ι j hj) :=
          Finset.sum_congr rfl fun M' _ ↦ dite_eq_left hj
        rw [hdrop]
        by_cases hadj : G.Adj (ι p) j ∧ X j = c
        · rw [ite_eq_left ⟨hj, hadj⟩]
          let S : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ G.Adj j (ι q)
          let M₀ : Motif (m + 1) n := extendMotifLast M c S
          have hM₀_mem : M₀ ∈ motifExtSet M p c := mem_motifExtSet_iff.mpr
            ⟨extendMotifLast_x_last M c S, extendMotifLast_deleteNode M c S,
              (extendGraphLast_adj_last_castSucc M.a S p).mpr
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.1.symm⟩)⟩
          have hM₀_occ : motifOccursAt G X M₀ (extendEmbLast ι j hj) := by
            have hocc' := (motifOccursAt_iff G X M ι).mp hocc
            rw [motifOccursAt_iff]
            refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
            · induction u using Fin.lastCases <;> induction v using Fin.lastCases <;>
                simp [M₀, S, hocc'.1, G.adj_comm]
            · induction u using Fin.lastCases <;> simp [M₀, hadj.2, hocc'.2]
          rw [Finset.sum_eq_single M₀ (fun M' _ hne ↦ motifIndic_of_not_occurs _ _ _ _ fun hM' ↦
              hne (Motif.ext (simpleGraph_ext_adj fun u v ↦
                (((motifOccursAt_iff G X M' _).mp hM').1 u v).symm.trans
                  (((motifOccursAt_iff G X M₀ _).mp hM₀_occ).1 u v))
                (funext fun u ↦ (((motifOccursAt_iff G X M' _).mp hM').2 u).symm.trans
                  (((motifOccursAt_iff G X M₀ _).mp hM₀_occ).2 u))))
            (fun h ↦ absurd hM₀_mem h)]
          exact motifIndic_of_occurs _ _ _ _ hM₀_occ
        · rw [ite_eq_right fun h ↦ hadj h.2]
          refine Finset.sum_eq_zero fun M' hM' ↦ motifIndic_of_not_occurs _ _ _ _ fun hocc' ↦ ?_
          rw [mem_motifExtSet_iff] at hM'; rw [motifOccursAt_iff] at hocc'
          exact hadj ⟨by simpa [G.adj_comm] using (hocc'.1 (Fin.last m) p.castSucc).mpr hM'.2.2,
            by simpa [hM'.1] using hocc'.2 (Fin.last m)⟩
      · rw [ite_eq_right fun h ↦ hj h.1]
        exact Finset.sum_eq_zero fun M' _ ↦ dite_eq_right hj
    rw [hsplit, hin, hout]
  · rw [motifIndic_of_not_occurs _ _ _ _ hocc, zero_mul, mul_zero, zero_add]; symm
    refine Finset.sum_eq_zero fun M' hM' ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∉ Set.range ι
    · rw [dite_eq_left hj]
      refine motifIndic_of_not_occurs _ _ _ _ fun hocc' ↦ hocc ?_
      rw [mem_motifExtSet_iff] at hM'; rw [motifOccursAt_def] at hocc' ⊢
      have hcom : (⇑(extendEmbLast ι j hj) ∘ (Fin.last m).succAbove) = ⇑ι := funext fun q ↦ by
        simp [Fin.succAbove_last]
      rw [← hM'.2.1]
      refine ⟨Eq.symm ?_, Eq.symm (funext fun q ↦ ?_)⟩
      · rw [Motif.deleteNode_a, ← hocc'.1, SimpleGraph.comap_comap, hcom]
      · simp [Fin.succAbove_last, ← hocc'.2]
    · exact dite_eq_right hj

end NeighborhoodSplit

end Papers.arxiv_2111_07643
