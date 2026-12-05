module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Belluccini, Martín López-García,
   Grant Lythe, Carmen Molina-París, "A multi-stage model of cell proliferation and death:
   tracking cell divisions with Erlang distributions", arXiv:2112.00371 (v1),
   https://arxiv.org/abs/2112.00371. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.RCLike.Basic
public import Papers.arxiv_2112_00371.SingleCycle

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Multi-Stage Model Tracking Cell Generations

Formalizes Section 3 and Section 3.1 of
Belluccini, López-García, Lythe, and Molina-París (`arXiv:2112.00371v1`), extending the multi-stage
model to track the number of cell divisions (generation $g \ge 0$).

## Main declarations

- `IsGenMultiStageODESol`: general generation-tracking ODE system for $M^g_j(t)$ with
  generation-dependent stage counts $N_g$ and birth/death rates $\lambda_g, \mu_g$.
- `GenStageIdx`, `genBlockMatrix`, `genBlockExpSol`, `genBlockExpSol_zero`,
  `hasDerivAt_genBlockExpSol`, `genBlockExpSol_isTruncatedGenMultiStageODESol`: truncated
  block lower-bidiagonal generator $\mathbf{A}$ for $g = 0, \dots, G$, matrix exponential
  solution $\mathbf{M}(t) = e^{\mathbf{A}t}\mathbf{n}_0$, and equivalence with the truncated ODEs.
- `genTotalOfStages`, `hasDerivAt_genTotalOfStages`: total cells $M^g(t)$ in generation $g$ and
  its differential equation.
- `expGenMean`, `expGenMean_zero`, `hasDerivAt_expGenMean`: closed-form solution for $N_g = 1$
  with distinct rates.
- `erlangGenStageMean`, `erlangGenStageMean_zero`, `erlangGenStageMean_isGenMultiStageODESol`,
  `tendsto_erlangGenStageMean_atTop`, `erlangGenMean`, `erlangGenMean_eq`: generation-independent
  Erlang closed forms $M^g_j(t)$ and $M^g(t)$, ODE
  verification, and extinction as
  $t \to +\infty$.
- `hasSum_erlangGenStageMean`, `hasSum_erlangGenStageMean_one`, `hasSum_erlangGenStageMean_two`,
  `hasSum_erlangGenStageMean_two_erratum_counterexample`, `totalMean_lt_singleStage`: summing
  $M^g_j(t)$ over $g \ge 0$ recovers the single-cycle solution $M_j(t)$,
  with explicit `N = 1` (exponential) and `N = 2` (`cosh`/`sinh`) corollaries, the strict
  pointwise comparison $M(t) < M^{(1)}(t)$ for $N \ge 2$ and $t > 0$, and a counterexample to
  the printed $N = 2$ $\sinh$ expression in `main.tex:586`.

## Source correspondence

- Eq.: `IsGenMultiStageODESol`.
- Section 3 matrix exponential (pp. 7–8): `GenStageIdx`, `genBlockMatrix`, `genBlockExpSol`,
  `genBlockExpSol_zero`, `hasDerivAt_genBlockExpSol`,
  `genBlockExpSol_isTruncatedGenMultiStageODESol`.
- Eqs.,: `genTotalOfStages`,
  `hasDerivAt_genTotalOfStages`.
- Eq.: `expGenMean`, `expGenMean_zero`, `hasDerivAt_expGenMean`.
- Eqs.,,:
  `erlangGenStageMean`, `erlangGenStageMean_zero`, `erlangGenStageMean_isGenMultiStageODESol`,
  `tendsto_erlangGenStageMean_atTop`.
- Eq.: `erlangGenMean`, `erlangGenMean_eq`.
- Eq., $N = 1, 2$ identities, and $N = 1$ comparison (Section 2.2):
  `hasSum_erlangGenStageMean`, `hasSum_erlangGenStageMean_one`, `hasSum_erlangGenStageMean_two`,
  `hasSum_erlangGenStageMean_two_erratum_counterexample`, `totalMean_lt_singleStage`.

## Formalization Notes

In Section 3.1 (`main.tex:586`), the middle equality in the $N = 2$ display for $M_2(t)$ prints
$C_0 e^{-(\lambda+\mu)t}\sinh(\sqrt{2}\lambda t)$, omitting the factor $1/\sqrt{2}$ present on
the right-hand side of the same display and in line 580. `hasSum_erlangGenStageMean_two` formalizes
the exact factor $C_0 / \sqrt{2}$, and `hasSum_erlangGenStageMean_two_erratum_counterexample` proves
a concrete counterexample at $C_0 = 1, \lambda = 1, \mu = 0, t = 1$ (see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2112_00371

open Filter Finset Topology

/-! ### General generation-tracking ODE system -/

/-- Componentwise differential equation system for the expected number of cells $M^g_j(t)$ in
generation $g \ge 0$ and stage $j \in \{1, \dots, N_g\}$. -/
def IsGenMultiStageODESol (N_gen : ℕ → ℕ) (lam mu : ℕ → ℝ) (M : ℕ → ℝ → ℕ → ℝ) : Prop :=
  ∀ (g : ℕ) (t : ℝ) (j : Fin (N_gen g)),
    HasDerivAt (fun s ↦ M g s j.1)
      (if g = 0 then
        if j.1 = 0 then
          -(lam 0 + mu 0) * M 0 t 0
        else
          lam 0 * M 0 t (j.1 - 1) - (lam 0 + mu 0) * M 0 t j.1
      else
        if j.1 = 0 then
          2 * lam (g - 1) * M (g - 1) t (N_gen (g - 1) - 1) - (lam g + mu g) * M g t 0
        else
          lam g * M g t (j.1 - 1) - (lam g + mu g) * M g t j.1) t

lemma isGenMultiStageODESol_def (N_gen : ℕ → ℕ) (lam mu : ℕ → ℝ) (M : ℕ → ℝ → ℕ → ℝ) :
    IsGenMultiStageODESol N_gen lam mu M ↔
      ∀ (g : ℕ) (t : ℝ) (j : Fin (N_gen g)),
        HasDerivAt (fun s ↦ M g s j.1)
          (if g = 0 then
            if j.1 = 0 then
              -(lam 0 + mu 0) * M 0 t 0
            else
              lam 0 * M 0 t (j.1 - 1) - (lam 0 + mu 0) * M 0 t j.1
          else
            if j.1 = 0 then
              2 * lam (g - 1) * M (g - 1) t (N_gen (g - 1) - 1) - (lam g + mu g) * M g t 0
            else
              lam g * M g t (j.1 - 1) - (lam g + mu g) * M g t j.1) t := by
  unfold IsGenMultiStageODESol; rfl

/-! ### Truncated block matrix exponential for generations $0 \le g \le G$ -/

/-- Dependent stage-generation index $\Sigma_{g=0}^G \mathrm{Fin}(N_g)$ for the truncated system
over generations $g = 0, \dots, G$. -/
abbrev GenStageIdx (N_gen : ℕ → ℕ) (G : ℕ) :=
  Σ g : Fin (G + 1), Fin (N_gen g)

/-- Block lower-bidiagonal generator matrix $\mathbf{A}$ of size
$\left(\sum_{g=0}^G N_g\right) \times \left(\sum_{g=0}^G N_g\right)$ with diagonal blocks
$\mathbf{A}_{gg}$ and subdiagonal blocks $\mathbf{A}_{g,g-1}$ (Section 3, pp. 7–8). -/
def genBlockMatrix (N_gen : ℕ → ℕ) (lam mu : ℕ → ℝ) (G : ℕ) :
    Matrix (GenStageIdx N_gen G) (GenStageIdx N_gen G) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      (if p.2.1 = q.2.1 + 1 then lam p.1.1 else 0) -
        (if p.2.1 = q.2.1 then lam p.1.1 + mu p.1.1 else 0)
    else if p.1.1 = q.1.1 + 1 ∧ p.2.1 = 0 ∧ q.2.1 + 1 = N_gen q.1.1 then
      2 * lam q.1.1
    else
      0

lemma genBlockMatrix_apply (N_gen : ℕ → ℕ) (lam mu : ℕ → ℝ) (G : ℕ)
    (p q : GenStageIdx N_gen G) :
    genBlockMatrix N_gen lam mu G p q =
      if p.1 = q.1 then
        (if p.2.1 = q.2.1 + 1 then lam p.1.1 else 0) -
          (if p.2.1 = q.2.1 then lam p.1.1 + mu p.1.1 else 0)
      else if p.1.1 = q.1.1 + 1 ∧ p.2.1 = 0 ∧ q.2.1 + 1 = N_gen q.1.1 then
        2 * lam q.1.1
      else
        0 := by
  unfold genBlockMatrix; rfl

/-- Matrix exponential solution $\mathbf{M}(t) = e^{\mathbf{A} t} \mathbf{n}_0$ of the truncated
generation-tracking Cauchy problem for $0 \le g \le G$ (Section 3, p. 8). -/
noncomputable def genBlockExpSol (N_gen : ℕ → ℕ) (lam mu : ℕ → ℝ) (G : ℕ)
    (n0 : GenStageIdx N_gen G → ℝ) (t : ℝ) : GenStageIdx N_gen G → ℝ :=
  let _inst : NormedRing (Matrix (GenStageIdx N_gen G) (GenStageIdx N_gen G) ℝ) :=
    Matrix.instL2OpNormedRing
  Matrix.mulVec (NormedSpace.exp (t • genBlockMatrix N_gen lam mu G)) n0

lemma genBlockExpSol_def (N_gen : ℕ → ℕ) (lam mu : ℕ → ℝ) (G : ℕ)
    (n0 : GenStageIdx N_gen G → ℝ) (t : ℝ) :
    let _inst : NormedRing (Matrix (GenStageIdx N_gen G) (GenStageIdx N_gen G) ℝ) :=
      Matrix.instL2OpNormedRing
    genBlockExpSol N_gen lam mu G n0 t =
      Matrix.mulVec (NormedSpace.exp (t • genBlockMatrix N_gen lam mu G)) n0 := by
  unfold genBlockExpSol; rfl

/-- Initial condition $\mathbf{M}(0) = \mathbf{n}_0$ for the matrix exponential solution. -/
theorem genBlockExpSol_zero (N_gen : ℕ → ℕ) (lam mu : ℕ → ℝ) (G : ℕ)
    (n0 : GenStageIdx N_gen G → ℝ) :
    genBlockExpSol N_gen lam mu G n0 0 = n0 := by
  let _inst : NormedRing (Matrix (GenStageIdx N_gen G) (GenStageIdx N_gen G) ℝ) :=
    Matrix.instL2OpNormedRing
  rw [genBlockExpSol_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

private lemma genBlockMatrix_mulVec (N_gen : ℕ → ℕ) (lam mu : ℕ → ℝ) (G : ℕ)
    (v : GenStageIdx N_gen G → ℝ) (p : GenStageIdx N_gen G) :
    Matrix.mulVec (genBlockMatrix N_gen lam mu G) v p =
      if p.1.1 = 0 then
        if p.2.1 = 0 then
          -(lam 0 + mu 0) * v p
        else
          lam 0 * v ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩ - (lam 0 + mu 0) * v p
      else
        if p.2.1 = 0 then
          if hprev : 0 < N_gen (p.1.1 - 1) then
            2 * lam (p.1.1 - 1) *
              v ⟨⟨p.1.1 - 1, by omega⟩, ⟨N_gen (p.1.1 - 1) - 1, Nat.sub_lt hprev zero_lt_one⟩⟩ -
              (lam p.1.1 + mu p.1.1) * v p
          else
            -(lam p.1.1 + mu p.1.1) * v p
        else
          lam p.1.1 * v ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩ - (lam p.1.1 + mu p.1.1) * v p := by
  simp only [Matrix.mulVec, dotProduct, genBlockMatrix_apply]
  rw [Fintype.sum_sigma]
  have hdiag_block : ∀ g : Fin (G + 1),
      (∑ j : Fin (N_gen g),
        (if p.1 = g then
          (if p.2.1 = j.1 + 1 then lam p.1.1 else 0) -
            (if p.2.1 = j.1 then lam p.1.1 + mu p.1.1 else 0)
        else if p.1.1 = g.1 + 1 ∧ p.2.1 = 0 ∧ j.1 + 1 = N_gen g.1 then
          2 * lam g.1
        else 0) * v ⟨g, j⟩) =
      if p.1 = g then
        (if p.2.1 = 0 then 0 else lam p.1.1 * v ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩) -
          (lam p.1.1 + mu p.1.1) * v p
      else if p.1.1 = g.1 + 1 ∧ p.2.1 = 0 then
        if hNg : 0 < N_gen g.1 then
          2 * lam g.1 * v ⟨g, ⟨N_gen g.1 - 1, Nat.sub_lt hNg zero_lt_one⟩⟩
        else 0
      else 0 := by
    intro g
    by_cases hgg : p.1 = g
    · subst hgg
      simp only [↓reduceIte]
      have hsub :
          (∑ j : Fin (N_gen p.1),
            ((if p.2.1 = j.1 + 1 then lam p.1.1 else 0) -
              (if p.2.1 = j.1 then lam p.1.1 + mu p.1.1 else 0)) * v ⟨p.1, j⟩) =
          (∑ j : Fin (N_gen p.1),
            (if p.2.1 = j.1 + 1 then lam p.1.1 else 0) * v ⟨p.1, j⟩) -
          (∑ j : Fin (N_gen p.1),
            (if p.2.1 = j.1 then lam p.1.1 + mu p.1.1 else 0) * v ⟨p.1, j⟩) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ sub_mul _ _ _
      rw [hsub]
      have hself :
          (∑ j : Fin (N_gen p.1),
            (if p.2.1 = j.1 then lam p.1.1 + mu p.1.1 else 0) * v ⟨p.1, j⟩) =
          (lam p.1.1 + mu p.1.1) * v p := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.2)]
        simp only [↓reduceIte, add_eq_left]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : p.2.1 ≠ j.1 := Fin.val_ne_of_ne (Ne.symm (Finset.mem_erase.mp hj).1)
        simp [hne]
      rw [hself]
      congr 1
      by_cases hp0 : p.2.1 = 0
      · simp only [hp0, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp
      · simp only [hp0, ↓reduceIte]
        let prev : Fin (N_gen p.1) := ⟨p.2.1 - 1, by omega⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ prev)]
        have hprev : p.2.1 = prev.1 + 1 := by simp [prev]; omega
        conv_lhs =>
          rw [hprev]
          simp only [↓reduceIte]
        rw [add_eq_left]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : prev.1 + 1 ≠ j.1 + 1 := by
          intro heq
          apply (Finset.mem_erase.mp hj).1
          ext; simp [prev]; omega
        simp only [hne, ↓reduceIte, zero_mul]
    · simp only [hgg, ↓reduceIte]
      by_cases hsub : p.1.1 = g.1 + 1 ∧ p.2.1 = 0
      · simp only [hsub, true_and, ↓reduceIte]
        by_cases hNg : 0 < N_gen g.1
        · simp only [hNg, ↓reduceDIte]
          let last : Fin (N_gen g) := ⟨N_gen g.1 - 1, Nat.sub_lt hNg zero_lt_one⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
          have hlast : last.1 + 1 = N_gen g.1 := Nat.sub_add_cancel hNg
          simp only [hlast, ↓reduceIte]
          rw [add_eq_left]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : j.1 + 1 ≠ N_gen g.1 := by
            intro heq
            apply (Finset.mem_erase.mp hj).1
            ext; simp [last]; omega
          simp only [hne, ↓reduceIte, zero_mul]
        · simp only [hNg, ↓reduceDIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hlt := j.2
          omega
      · simp only [hsub, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hsub' : ¬(p.1.1 = g.1 + 1 ∧ p.2.1 = 0 ∧ j.1 + 1 = N_gen g.1) :=
          fun h ↦ hsub ⟨h.1, h.2.1⟩
        simp [hsub']
  simp_rw [hdiag_block]
  by_cases hp1 : p.1.1 = 0
  · have hsum0 :
        (∑ g : Fin (G + 1),
          (if p.1 = g then
            (if p.2.1 = 0 then 0 else lam p.1.1 * v ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩) -
              (lam p.1.1 + mu p.1.1) * v p
          else if p.1.1 = g.1 + 1 ∧ p.2.1 = 0 then
            if hNg : 0 < N_gen g.1 then
              2 * lam g.1 * v ⟨g, ⟨N_gen g.1 - 1, Nat.sub_lt hNg zero_lt_one⟩⟩
            else 0
          else 0)) =
        (if p.2.1 = 0 then 0 else lam p.1.1 * v ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩) -
          (lam p.1.1 + mu p.1.1) * v p := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1)]
      simp only [↓reduceIte, add_eq_left]
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      have hne : p.1 ≠ g := Ne.symm (Finset.mem_erase.mp hg).1
      simp [hne, hp1]
    rw [hsum0]
    simp only [hp1, ↓reduceIte]
    split_ifs <;> ring
  · simp only [hp1, ↓reduceIte]
    let gprev : Fin (G + 1) := ⟨p.1.1 - 1, by omega⟩
    have hne_prev : gprev ≠ p.1 := by
      intro h
      have hv := congr_arg Fin.val h
      simp [gprev] at hv
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1)]
    simp only [↓reduceIte]
    have hmem : gprev ∈ Finset.univ.erase p.1 := Finset.mem_erase.mpr ⟨hne_prev, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hne_prev' : p.1 ≠ gprev := hne_prev.symm
    have hpg : p.1.1 = gprev.1 + 1 := by simp [gprev]; omega
    simp only [hne_prev', ↓reduceIte]
    have hrest :
        (∑ x ∈ (Finset.univ.erase p.1).erase gprev,
          (if p.1 = x then
            (if p.2.1 = 0 then 0 else lam p.1.1 * v ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩) -
              (lam p.1.1 + mu p.1.1) * v p
          else if p.1.1 = x.1 + 1 ∧ p.2.1 = 0 then
            if hNg : 0 < N_gen x.1 then
              2 * lam x.1 * v ⟨x, ⟨N_gen x.1 - 1, Nat.sub_lt hNg zero_lt_one⟩⟩
            else 0
          else 0)) = 0 := by
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      have hg1 : g ≠ gprev := (Finset.mem_erase.mp hg).1
      have hg2 : g ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).1
      have hne1 : p.1 ≠ g := hg2.symm
      have hne2 : p.1.1 ≠ g.1 + 1 := by
        intro heq
        apply hg1
        ext; simp [gprev]; omega
      simp [hne1, hne2]
    have hcond : (p.1.1 = gprev.1 + 1 ∧ p.2.1 = 0) ↔ p.2.1 = 0 := by simp [hpg]
    simp only [hrest, add_zero, hcond]
    by_cases hp2 : p.2.1 = 0
    · simp only [hp2, ↓reduceIte, zero_sub]
      by_cases hNg : 0 < N_gen (p.1.1 - 1)
      · have hNg' : 0 < N_gen gprev.1 := by simpa [gprev] using hNg
        simp only [hNg, hNg', ↓reduceDIte]
        have heq_s : (⟨gprev, ⟨N_gen gprev.1 - 1, Nat.sub_lt hNg' zero_lt_one⟩⟩ :
            GenStageIdx N_gen G) =
            ⟨⟨p.1.1 - 1, by omega⟩, ⟨N_gen (p.1.1 - 1) - 1, Nat.sub_lt hNg zero_lt_one⟩⟩ := rfl
        rw [heq_s]
        dsimp [gprev]
        ring
      · have hNg' : ¬ 0 < N_gen gprev.1 := by simpa [gprev] using hNg
        simp only [hNg, hNg', ↓reduceDIte, add_zero]
        ring
    · simp only [hp2, ↓reduceIte, add_zero]

/-- Matrix exponential satisfies the linear ODE $\frac{d\mathbf{M}}{dt} = \mathbf{A}\mathbf{M}(t)$
(Section 3, p. 8). -/
theorem hasDerivAt_genBlockExpSol (N_gen : ℕ → ℕ) (lam mu : ℕ → ℝ) (G : ℕ)
    (n0 : GenStageIdx N_gen G → ℝ) (t : ℝ) :
    HasDerivAt (genBlockExpSol N_gen lam mu G n0)
      (Matrix.mulVec (genBlockMatrix N_gen lam mu G)
        (genBlockExpSol N_gen lam mu G n0 t)) t := by
  let _inst1 : NormedRing (Matrix (GenStageIdx N_gen G) (GenStageIdx N_gen G) ℝ) :=
    Matrix.instL2OpNormedRing
  let _inst2 : NormedAlgebra ℝ (Matrix (GenStageIdx N_gen G) (GenStageIdx N_gen G) ℝ) :=
    Matrix.instL2OpNormedAlgebra
  have hmat :
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • genBlockMatrix N_gen lam mu G))
        (genBlockMatrix N_gen lam mu G *
          NormedSpace.exp (t • genBlockMatrix N_gen lam mu G)) t :=
    hasDerivAt_exp_smul_const' (genBlockMatrix N_gen lam mu G) t
  let hlin : Matrix (GenStageIdx N_gen G) (GenStageIdx N_gen G) ℝ →L[ℝ]
      (GenStageIdx N_gen G → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ Matrix.mulVec X n0
        map_add' := fun X Y ↦ Matrix.add_mulVec X Y n0
        map_smul' := fun r X ↦ by
          simp only [RingHom.id_apply, Matrix.smul_mulVec] }
  have hcomp := hlin.hasFDerivAt.comp_hasDerivAt t hmat
  have hfun : (⇑hlin ∘ fun s ↦ NormedSpace.exp (s • genBlockMatrix N_gen lam mu G)) =
      genBlockExpSol N_gen lam mu G n0 := by
    ext s p
    dsimp [hlin]
    rw [genBlockExpSol_def]
  rw [hfun] at hcomp
  convert hcomp using 1
  dsimp [hlin]
  rw [genBlockExpSol_def, Matrix.mulVec_mulVec]

/-- Truncated componentwise equivalence: `genBlockExpSol` satisfies the ODE system for all
generations $g \le G$. -/
theorem genBlockExpSol_isTruncatedGenMultiStageODESol (N_gen : ℕ → ℕ)
    (hN : ∀ g, 0 < N_gen g) (lam mu : ℕ → ℝ) (G : ℕ) (n0 : GenStageIdx N_gen G → ℝ) :
    ∀ (g : Fin (G + 1)) (t : ℝ) (j : Fin (N_gen g)),
      HasDerivAt (fun s ↦ genBlockExpSol N_gen lam mu G n0 s ⟨g, j⟩)
        (if g.1 = 0 then
          if j.1 = 0 then
            -(lam 0 + mu 0) * genBlockExpSol N_gen lam mu G n0 t ⟨g, j⟩
          else
            lam 0 * genBlockExpSol N_gen lam mu G n0 t ⟨g, ⟨j.1 - 1, by omega⟩⟩ -
              (lam 0 + mu 0) * genBlockExpSol N_gen lam mu G n0 t ⟨g, j⟩
        else
          if j.1 = 0 then
            2 * lam (g.1 - 1) *
              genBlockExpSol N_gen lam mu G n0 t
                ⟨⟨g.1 - 1, by omega⟩, ⟨N_gen (g.1 - 1) - 1, Nat.sub_lt (hN _) zero_lt_one⟩⟩ -
              (lam g.1 + mu g.1) * genBlockExpSol N_gen lam mu G n0 t ⟨g, j⟩
          else
            lam g.1 * genBlockExpSol N_gen lam mu G n0 t ⟨g, ⟨j.1 - 1, by omega⟩⟩ -
              (lam g.1 + mu g.1) * genBlockExpSol N_gen lam mu G n0 t ⟨g, j⟩) t := by
  intro g t j
  have hcomp := (hasDerivAt_pi.mp (hasDerivAt_genBlockExpSol N_gen lam mu G n0 t)) ⟨g, j⟩
  rw [genBlockMatrix_mulVec] at hcomp
  convert hcomp using 1
  simp [hN]

/-! ### Total cells per generation -/

/-- Mean number of cells in generation $g \ge 0$, $M^g(t) = \sum_{j=1}^{N_g} M^g_j(t)$. -/
def genTotalOfStages (N_gen : ℕ → ℕ) (M : ℕ → ℝ → ℕ → ℝ) (g : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin (N_gen g), M g t j.1

lemma genTotalOfStages_def (N_gen : ℕ → ℕ) (M : ℕ → ℝ → ℕ → ℝ) (g : ℕ) (t : ℝ) :
    genTotalOfStages N_gen M g t = ∑ j : Fin (N_gen g), M g t j.1 := by
  unfold genTotalOfStages; rfl

private lemma telescoping_gen_sum (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ) :
    (∑ j : Fin N, if j.1 = 0 then 0 else f (j.1 - 1)) - ∑ j : Fin N, f j.1 =
      -f (N - 1) := by
  have hsum1 :
      (∑ j : Fin N, if j.1 = 0 then 0 else f (j.1 - 1)) =
      ∑ k ∈ Finset.range (N - 1), f k := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k = 0 then 0 else f (k - 1)) N]
    have hsplit : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    conv_lhs =>
      rw [hsplit]
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hsum2 : (∑ j : Fin N, f j.1) = (∑ k ∈ Finset.range (N - 1), f k) + f (N - 1) := by
    rw [Fin.sum_univ_eq_sum_range f N]
    have hsplit : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    conv_lhs => rw [hsplit]
    rw [Finset.sum_range_succ]
  rw [hsum1, hsum2]
  ring

/-- Differential equation satisfied by the total expected cell count $M^g(t)$ in generation $g$. -/
theorem hasDerivAt_genTotalOfStages {N_gen : ℕ → ℕ} (hN : ∀ g, 0 < N_gen g)
    {lam mu : ℕ → ℝ} {M : ℕ → ℝ → ℕ → ℝ} (hM : IsGenMultiStageODESol N_gen lam mu M)
    (g : ℕ) (t : ℝ) :
    HasDerivAt (genTotalOfStages N_gen M g)
      (if g = 0 then
        -lam 0 * M 0 t (N_gen 0 - 1) - mu 0 * genTotalOfStages N_gen M 0 t
      else
        2 * lam (g - 1) * M (g - 1) t (N_gen (g - 1) - 1) -
          lam g * M g t (N_gen g - 1) - mu g * genTotalOfStages N_gen M g t) t := by
  have hfun : genTotalOfStages N_gen M g = fun s ↦ ∑ j : Fin (N_gen g), M g s j.1 := by
    ext s; exact genTotalOfStages_def N_gen M g s
  rw [hfun]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun (j : Fin (N_gen g)) _ ↦ hM g t j
  convert hsum using 1
  by_cases hg : g = 0
  · subst hg
    simp only [↓reduceIte]
    have hitem :
        (∑ j : Fin (N_gen 0),
          if j.1 = 0 then -(lam 0 + mu 0) * M 0 t 0
          else lam 0 * M 0 t (j.1 - 1) - (lam 0 + mu 0) * M 0 t j.1) =
        lam 0 * ((∑ j : Fin (N_gen 0), if j.1 = 0 then 0 else M 0 t (j.1 - 1)) -
          ∑ j : Fin (N_gen 0), M 0 t j.1) -
        mu 0 * ∑ j : Fin (N_gen 0), M 0 t j.1 := by
      have hsub : ∀ j : Fin (N_gen 0),
          (if j.1 = 0 then -(lam 0 + mu 0) * M 0 t 0
          else lam 0 * M 0 t (j.1 - 1) - (lam 0 + mu 0) * M 0 t j.1) =
          (if j.1 = 0 then 0 else lam 0 * M 0 t (j.1 - 1)) -
            lam 0 * M 0 t j.1 - mu 0 * M 0 t j.1 := by
        intro j
        by_cases hj : j.1 = 0
        · simp [hj]; ring
        · simp [hj]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hsub j, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hfactor :
          (∑ j : Fin (N_gen 0), if j.1 = 0 then 0 else lam 0 * M 0 t (j.1 - 1)) =
          lam 0 * ∑ j : Fin (N_gen 0), if j.1 = 0 then 0 else M 0 t (j.1 - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [hfactor, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hitem, telescoping_gen_sum (N_gen 0) (hN 0), genTotalOfStages_def]
    ring
  · simp only [hg, ↓reduceIte]
    have hitem :
        (∑ j : Fin (N_gen g),
          if j.1 = 0 then
            2 * lam (g - 1) * M (g - 1) t (N_gen (g - 1) - 1) - (lam g + mu g) * M g t 0
          else
            lam g * M g t (j.1 - 1) - (lam g + mu g) * M g t j.1) =
        (∑ j : Fin (N_gen g),
          if j.1 = 0 then 2 * lam (g - 1) * M (g - 1) t (N_gen (g - 1) - 1) else 0) +
        lam g * ((∑ j : Fin (N_gen g), if j.1 = 0 then 0 else M g t (j.1 - 1)) -
          ∑ j : Fin (N_gen g), M g t j.1) -
        mu g * ∑ j : Fin (N_gen g), M g t j.1 := by
      have hsub : ∀ j : Fin (N_gen g),
          (if j.1 = 0 then
            2 * lam (g - 1) * M (g - 1) t (N_gen (g - 1) - 1) - (lam g + mu g) * M g t 0
          else
            lam g * M g t (j.1 - 1) - (lam g + mu g) * M g t j.1) =
          (if j.1 = 0 then 2 * lam (g - 1) * M (g - 1) t (N_gen (g - 1) - 1) else 0) +
            ((if j.1 = 0 then 0 else lam g * M g t (j.1 - 1)) - lam g * M g t j.1) -
            mu g * M g t j.1 := by
        intro j
        by_cases hj : j.1 = 0
        · simp [hj]; ring
        · simp [hj]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hsub j, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      have hfactor :
          (∑ j : Fin (N_gen g), if j.1 = 0 then 0 else lam g * M g t (j.1 - 1)) =
          lam g * ∑ j : Fin (N_gen g), if j.1 = 0 then 0 else M g t (j.1 - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [hfactor, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    have hfirst :
        (∑ j : Fin (N_gen g),
          if j.1 = 0 then 2 * lam (g - 1) * M (g - 1) t (N_gen (g - 1) - 1) else 0) =
        2 * lam (g - 1) * M (g - 1) t (N_gen (g - 1) - 1) := by
      let j0 : Fin (N_gen g) := ⟨0, hN g⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      simp only [j0, ↓reduceIte, add_eq_left]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp [hj0]
    rw [hitem, hfirst, telescoping_gen_sum (N_gen g) (hN g)]
    ring

/-! ### Exponential single-stage closed form ($N_g = 1$) -/

/-- Closed-form solution $M^g(t)$ for the exponential single-stage model $N_g = 1$ with distinct
total exit rates $\lambda_i + \mu_i$. -/
noncomputable def expGenMean (C0 : ℝ) (lam mu : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => C0 * Real.exp (-(lam 0 + mu 0) * t)
  | g + 1, t =>
    (2 : ℝ) ^ (g + 1) * C0 * (∏ l ∈ Finset.range (g + 1), lam l) *
      ∑ i ∈ Finset.range (g + 2),
        Real.exp (-(lam i + mu i) * t) *
          ∏ k ∈ (Finset.range (g + 2)).erase i, (lam k + mu k - lam i - mu i)⁻¹

lemma expGenMean_zero_def (C0 : ℝ) (lam mu : ℕ → ℝ) (t : ℝ) :
    expGenMean C0 lam mu 0 t = C0 * Real.exp (-(lam 0 + mu 0) * t) := by
  unfold expGenMean; rfl

lemma expGenMean_succ_def (C0 : ℝ) (lam mu : ℕ → ℝ) (g : ℕ) (t : ℝ) :
    expGenMean C0 lam mu (g + 1) t =
      (2 : ℝ) ^ (g + 1) * C0 * (∏ l ∈ Finset.range (g + 1), lam l) *
        ∑ i ∈ Finset.range (g + 2),
          Real.exp (-(lam i + mu i) * t) *
            ∏ k ∈ (Finset.range (g + 2)).erase i, (lam k + mu k - lam i - mu i)⁻¹ := by
  unfold expGenMean; rfl

private lemma lagrange_sum_inv_prod_eq_zero {n : ℕ} (hn : 2 ≤ n) (r : ℕ → ℝ)
    (hr : Pairwise fun i j ↦ r i ≠ r j) :
    (∑ i ∈ Finset.range n, ∏ k ∈ (Finset.range n).erase i, (r k - r i)⁻¹) = 0 := by
  let s : Finset ℕ := Finset.range n
  have hinj : Set.InjOn r (s : Set ℕ) := fun i _ j _ h ↦ by
    by_contra hne
    exact hr hne h
  have hP := Lagrange.interpolate_one (F := ℝ) (s := s) (v := r) hinj
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hcoeff := congr_arg (fun p : Polynomial ℝ ↦ p.coeff (n - 1)) hP
  rw [Lagrange.interpolate_eq_sum] at hcoeff
  have h1 : (1 : Polynomial ℝ).coeff (n - 1) = 0 := by
    rw [Polynomial.coeff_one]
    have hne0 : n - 1 ≠ 0 := by omega
    simp [hne0]
  have hsum_coeff :
      (∑ i ∈ s,
        Polynomial.C ((1 : ℕ → ℝ) i / ∏ j ∈ s.erase i, (r i - r j)) *
          ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (r j))).coeff (n - 1) =
      ∑ i ∈ s,
        (Polynomial.C ((1 : ℕ → ℝ) i / ∏ j ∈ s.erase i, (r i - r j)) *
          ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (r j))).coeff (n - 1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih => simp [Finset.sum_insert ha]
  rw [h1, hsum_coeff] at hcoeff
  simp only [Pi.one_apply, one_div] at hcoeff
  have hterm : ∀ i ∈ s,
      (Polynomial.C (∏ j ∈ s.erase i, (r i - r j))⁻¹ *
        ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (r j))).coeff (n - 1) =
      (∏ j ∈ s.erase i, (r i - r j))⁻¹ := by
    intro i hi
    rw [Polynomial.coeff_C_mul]
    have hmonic : (∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (r j))).Monic :=
      Polynomial.monic_prod_X_sub_C r (s.erase i)
    have hdeg : (∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (r j))).natDegree = n - 1 := by
      rw [Polynomial.natDegree_prod _ _ (fun j _ ↦ Polynomial.X_sub_C_ne_zero (r j))]
      simp [Finset.card_erase_of_mem hi, s]
    rw [← hdeg, hmonic.coeff_natDegree, mul_one]
  rw [Finset.sum_congr rfl hterm] at hcoeff
  have hsign : ∀ i ∈ s,
      ∏ k ∈ s.erase i, (r k - r i)⁻¹ =
      (-1 : ℝ) ^ (n - 1) * (∏ k ∈ s.erase i, (r i - r k))⁻¹ := by
    intro i hi
    rw [Finset.prod_inv_distrib]
    have hflip : ∏ k ∈ s.erase i, (r k - r i) =
        (-1 : ℝ) ^ (n - 1) * ∏ k ∈ s.erase i, (r i - r k) := by
      have hsub : ∀ k ∈ s.erase i, r k - r i = (-1 : ℝ) * (r i - r k) := fun k _ ↦ by ring
      rw [Finset.prod_congr rfl hsub, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem hi, Finset.card_range]
    rw [hflip, mul_inv]
    have hneg1 : ((-1 : ℝ) ^ (n - 1))⁻¹ = (-1 : ℝ) ^ (n - 1) := by
      rcases neg_one_pow_eq_or ℝ (n - 1) with h | h <;> simp [h]
    rw [hneg1]
  rw [Finset.sum_congr rfl hsign, ← Finset.mul_sum, hcoeff, mul_zero]

private lemma lagrange_interpolation_eval_next (g : ℕ) (r : ℕ → ℝ)
    (hr : Pairwise fun i j ↦ r i ≠ r j) :
    (∑ i ∈ Finset.range (g + 1),
      (∏ k ∈ (Finset.range (g + 1)).erase i, (r k - r i)⁻¹) / (r (g + 1) - r i)) =
    -∏ k ∈ Finset.range (g + 1), (r k - r (g + 1))⁻¹ := by
  have hzero := lagrange_sum_inv_prod_eq_zero (n := g + 2) (by omega) r hr
  rw [Finset.sum_range_succ] at hzero
  have hlast :
      (∏ k ∈ (Finset.range (g + 2)).erase (g + 1), (r k - r (g + 1))⁻¹) =
      ∏ k ∈ Finset.range (g + 1), (r k - r (g + 1))⁻¹ := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have hprefix : ∀ i ∈ Finset.range (g + 1),
      (∏ k ∈ (Finset.range (g + 2)).erase i, (r k - r i)⁻¹) =
      (∏ k ∈ (Finset.range (g + 1)).erase i, (r k - r i)⁻¹) / (r (g + 1) - r i) := by
    intro i hi
    have hi_lt : i < g + 1 := Finset.mem_range.mp hi
    have hne : g + 1 ≠ i := by omega
    have hmem : g + 1 ∈ (Finset.range (g + 2)).erase i :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.mul_prod_erase _ _ hmem]
    have herase : ((Finset.range (g + 2)).erase i).erase (g + 1) =
        (Finset.range (g + 1)).erase i := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    rw [herase, div_eq_mul_inv, mul_comm]
  rw [hlast, Finset.sum_congr rfl hprefix] at hzero
  linarith

/-- Initial condition at $t = 0$ for the exponential single-stage model:
$M^0(0) = C_0$ and $M^g(0) = 0$ for $g \ge 1$. -/
theorem expGenMean_zero (C0 : ℝ) (lam mu : ℕ → ℝ)
    (hdist : Pairwise fun i j ↦ lam i + mu i ≠ lam j + mu j) (g : ℕ) :
    expGenMean C0 lam mu g 0 = if g = 0 then C0 else 0 := by
  cases g with
  | zero => simp [expGenMean]
  | succ g =>
    simp only [expGenMean, mul_zero, Real.exp_zero, one_mul, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte]
    have hzero := lagrange_sum_inv_prod_eq_zero (n := g + 2) (by omega)
      (fun i ↦ lam i + mu i) hdist
    have hrew :
        (∑ i ∈ Finset.range (g + 2),
          ∏ k ∈ (Finset.range (g + 2)).erase i, (lam k + mu k - lam i - mu i)⁻¹) =
        ∑ i ∈ Finset.range (g + 2),
          ∏ k ∈ (Finset.range (g + 2)).erase i, ((lam k + mu k) - (lam i + mu i))⁻¹ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ by ring_nf
    rw [hrew, hzero, mul_zero]

/-- Differential equations satisfied by the closed-form exponential model `expGenMean`
(`\label{EQofGENS_exp}` with $N_g = 1$ and distinct rates). -/
theorem hasDerivAt_expGenMean (C0 : ℝ) (lam mu : ℕ → ℝ)
    (hdist : Pairwise fun i j ↦ lam i + mu i ≠ lam j + mu j) (g : ℕ) (t : ℝ) :
    match g with
    | 0 =>
      HasDerivAt (expGenMean C0 lam mu 0)
        (-(lam 0 + mu 0) * expGenMean C0 lam mu 0 t) t
    | g + 1 =>
      HasDerivAt (expGenMean C0 lam mu (g + 1))
        (2 * lam g * expGenMean C0 lam mu g t -
          (lam (g + 1) + mu (g + 1)) * expGenMean C0 lam mu (g + 1) t) t := by
  cases g with
  | zero =>
    have hfun : expGenMean C0 lam mu 0 = fun s ↦ C0 * Real.exp (-(lam 0 + mu 0) * s) := by
      ext s; rfl
    rw [hfun]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(lam 0 + mu 0) * s))
        (Real.exp (-(lam 0 + mu 0) * t) * (-(lam 0 + mu 0))) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(lam 0 + mu 0))).exp
    convert hexp.const_mul C0 using 1
    ring
  | succ g =>
    let r : ℕ → ℝ := fun i ↦ lam i + mu i
    let pref : ℝ := (2 : ℝ) ^ (g + 1) * C0 * ∏ l ∈ Finset.range (g + 1), lam l
    have hexp_eval : ∀ (m : ℕ) (s : ℝ),
        (∑ i ∈ Finset.range (m + 2),
          Real.exp (-(lam i + mu i) * s) *
            ∏ k ∈ (Finset.range (m + 2)).erase i, (lam k + mu k - lam i - mu i)⁻¹) =
        ∑ i ∈ Finset.range (m + 2),
          Real.exp (-r i * s) * ∏ k ∈ (Finset.range (m + 2)).erase i, (r k - r i)⁻¹ := by
      intro m s
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have harg : -(lam i + mu i) * s = -r i * s := by dsimp [r]
      rw [harg]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ by dsimp [r]; ring_nf
    have hfun : expGenMean C0 lam mu (g + 1) =
        fun s ↦ pref * ∑ i ∈ Finset.range (g + 2),
          Real.exp (-r i * s) * ∏ k ∈ (Finset.range (g + 2)).erase i, (r k - r i)⁻¹ := by
      ext s
      simp only [expGenMean, pref, hexp_eval]
    dsimp only
    rw [hfun]
    have hsum : HasDerivAt
        (fun s ↦ pref * ∑ i ∈ Finset.range (g + 2),
          Real.exp (-r i * s) * ∏ k ∈ (Finset.range (g + 2)).erase i, (r k - r i)⁻¹)
        (pref * ∑ i ∈ Finset.range (g + 2),
          (Real.exp (-r i * t) * (-r i)) *
            ∏ k ∈ (Finset.range (g + 2)).erase i, (r k - r i)⁻¹) t := by
      apply HasDerivAt.const_mul
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-r i * s))
          (Real.exp (-r i * t) * (-r i)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-r i)).exp
      exact hexp.mul_const _
    convert hsum using 1
    have hsplit :
        (∑ i ∈ Finset.range (g + 2),
          Real.exp (-r i * t) * (-r i) *
            ∏ k ∈ (Finset.range (g + 2)).erase i, (r k - r i)⁻¹) +
        r (g + 1) * ∑ i ∈ Finset.range (g + 2),
          Real.exp (-r i * t) *
            ∏ k ∈ (Finset.range (g + 2)).erase i, (r k - r i)⁻¹ =
        ∑ i ∈ Finset.range (g + 2),
          Real.exp (-r i * t) * (r (g + 1) - r i) *
            ∏ k ∈ (Finset.range (g + 2)).erase i, (r k - r i)⁻¹ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsplit2 :
        (∑ i ∈ Finset.range (g + 2),
          Real.exp (-r i * t) * (r (g + 1) - r i) *
            ∏ k ∈ (Finset.range (g + 2)).erase i, (r k - r i)⁻¹) =
        ∑ i ∈ Finset.range (g + 1),
          Real.exp (-r i * t) *
            ∏ k ∈ (Finset.range (g + 1)).erase i, (r k - r i)⁻¹ := by
      rw [Finset.sum_range_succ, sub_self, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < g + 1 := Finset.mem_range.mp hi
      have hne : g + 1 ≠ i := by omega
      have hmem : g + 1 ∈ (Finset.range (g + 2)).erase i :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.mul_prod_erase _ _ hmem]
      have herase : ((Finset.range (g + 2)).erase i).erase (g + 1) =
          (Finset.range (g + 1)).erase i := by
        ext k; simp only [Finset.mem_erase, Finset.mem_range]; omega
      rw [herase]
      have hdiff : r (g + 1) - r i ≠ 0 := sub_ne_zero.mpr (hdist hne)
      rw [mul_assoc, ← mul_assoc (r (g + 1) - r i), mul_inv_cancel₀ hdiff, one_mul]
    have hlhs_eq : pref * ∑ i ∈ Finset.range (g + 1),
        Real.exp (-r i * t) * ∏ k ∈ (Finset.range (g + 1)).erase i, (r k - r i)⁻¹ =
        2 * lam g * expGenMean C0 lam mu g t := by
      cases g with
      | zero =>
        simp only [pref, r, expGenMean]
        simp
        ring
      | succ g' =>
        simp only [pref, expGenMean, Finset.prod_range_succ, pow_succ]
        rw [← hexp_eval g' t]
        ring
    have hadd := congr_arg (pref * ·) hsplit
    rw [mul_add, hsplit2, hlhs_eq] at hadd
    have hval_r : r (g + 1) = lam (g + 1) + mu (g + 1) := rfl
    rw [hval_r] at hadd
    dsimp [pref] at hadd
    linarith

/-! ### Generation-independent Erlang closed form & infinite generation sum -/

/-- Closed-form analytical expression $M^g_j(t)$ for generation $g \ge 0$ and stage
$j \in \{1, \dots, N\}$ under identical rates $\lambda, \mu$. -/
noncomputable def erlangGenStageMean (N : ℕ) (C0 lam mu : ℝ) (g : ℕ) (j : Fin N)
    (t : ℝ) : ℝ :=
  (2 : ℝ) ^ g * C0 * lam ^ (N * g + j.1) *
    (t ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ)) * Real.exp (-(lam + mu) * t)

lemma erlangGenStageMean_def (N : ℕ) (C0 lam mu : ℝ) (g : ℕ) (j : Fin N) (t : ℝ) :
    erlangGenStageMean N C0 lam mu g j t =
      (2 : ℝ) ^ g * C0 * lam ^ (N * g + j.1) *
        (t ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ)) * Real.exp (-(lam + mu) * t) := by
  unfold erlangGenStageMean; rfl

/-- Initial condition at $t = 0$ for `erlangGenStageMean`: $M^0_1(0) = C_0$ and all other
compartments vanish (Section 3.1). -/
theorem erlangGenStageMean_zero (N : ℕ) (C0 lam mu : ℝ) (g : ℕ) (j : Fin N) :
    erlangGenStageMean N C0 lam mu g j 0 = if g = 0 ∧ j.1 = 0 then C0 else 0 := by
  rw [erlangGenStageMean_def]
  by_cases h0 : g = 0 ∧ j.1 = 0
  · rcases h0 with ⟨rfl, hj⟩; simp [hj]
  · have hpos : 0 < N * g + j.1 := by
      by_cases hg : g = 0
      · subst hg; have : j.1 ≠ 0 := fun h ↦ h0 ⟨rfl, h⟩; omega
      · have hNpos : 0 < N := Fin.pos j
        have hmul : 0 < N * g := Nat.mul_pos hNpos (Nat.pos_of_ne_zero hg)
        omega
    simp [h0, zero_pow (Nat.ne_of_gt hpos)]

/-- Generation-independent rescaled variable $m^g_j(t) = e^{(\lambda + \mu)t} M^g_j(t)$. -/
noncomputable def erlangGenRescaledStage (N : ℕ) (C0 lam : ℝ) (g : ℕ) (j : Fin N)
    (t : ℝ) : ℝ :=
  (2 : ℝ) ^ g * C0 * lam ^ (N * g + j.1) *
    (t ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ))

lemma erlangGenRescaledStage_def (N : ℕ) (C0 lam : ℝ) (g : ℕ) (j : Fin N) (t : ℝ) :
    erlangGenRescaledStage N C0 lam g j t =
      (2 : ℝ) ^ g * C0 * lam ^ (N * g + j.1) *
        (t ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ)) := by
  unfold erlangGenRescaledStage; rfl

private lemma hasDerivAt_rescaledTerm (c lam t : ℝ) (k : ℕ) (hk : 0 < k) :
    HasDerivAt (fun s : ℝ ↦ c * lam ^ k * (s ^ k / (k.factorial : ℝ)))
      (lam * (c * lam ^ (k - 1) * (t ^ (k - 1) / ((k - 1).factorial : ℝ)))) t := by
  have hpow := ((hasDerivAt_pow k t).div_const (k.factorial : ℝ)).const_mul (c * lam ^ k)
  convert hpow using 1
  have hsplit : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hsplit.symm
  have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    conv_lhs => rw [hsplit, Nat.factorial_succ]
    push_cast
    rw [hcast]
  have hlam : lam ^ k = lam * lam ^ (k - 1) := by
    conv_lhs => rw [hsplit, pow_succ']
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac, hlam]
  field_simp

/-- Closed-form `erlangGenRescaledStage` solves the rescaled generation ODE system, and
`erlangGenStageMean` solves the generation-independent
ODE system. -/
theorem erlangGenStageMean_isGenMultiStageODESol (N : ℕ) (C0 lam mu : ℝ) :
    (∀ (g : ℕ) (t : ℝ) (j : Fin N),
      HasDerivAt (erlangGenRescaledStage N C0 lam g j)
        (if _hg : g = 0 then
          if _hj : j.1 = 0 then 0
          else lam * erlangGenRescaledStage N C0 lam 0 ⟨j.1 - 1, by omega⟩ t
        else
          if _hj : j.1 = 0 then
            2 * lam *
              erlangGenRescaledStage N C0 lam (g - 1) ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩ t
          else
            lam * erlangGenRescaledStage N C0 lam g ⟨j.1 - 1, by omega⟩ t) t) ∧
    IsGenMultiStageODESol (fun _ ↦ N) (fun _ ↦ lam) (fun _ ↦ mu)
      (fun g t k ↦
        if hk : k < N then erlangGenStageMean N C0 lam mu g ⟨k, hk⟩ t else 0) := by
  have hrescaled : ∀ (g : ℕ) (t : ℝ) (j : Fin N),
      HasDerivAt (erlangGenRescaledStage N C0 lam g j)
        (if hg : g = 0 then
          if hj : j.1 = 0 then 0
          else lam * erlangGenRescaledStage N C0 lam 0 ⟨j.1 - 1, by omega⟩ t
        else
          if hj : j.1 = 0 then
            2 * lam *
              erlangGenRescaledStage N C0 lam (g - 1) ⟨N - 1, Nat.sub_lt (Fin.pos j) zero_lt_one⟩ t
          else
            lam * erlangGenRescaledStage N C0 lam g ⟨j.1 - 1, by omega⟩ t) t := by
    intro g t j
    have hfun : erlangGenRescaledStage N C0 lam g j =
        fun s ↦ ((2 : ℝ) ^ g * C0) * lam ^ (N * g + j.1) *
          (s ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ)) := by
      ext s; rw [erlangGenRescaledStage_def]
    rw [hfun]
    by_cases hg : g = 0 <;> by_cases hj : j.1 = 0
    · subst hg
      simp only [hj, mul_zero, add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        mul_one, ↓reduceDIte]
      simpa using hasDerivAt_const t C0
    · subst hg
      simp only [hj, ↓reduceDIte, mul_zero, zero_add]
      have hd := hasDerivAt_rescaledTerm ((2 : ℝ) ^ 0 * C0) lam t j.1 (Nat.pos_of_ne_zero hj)
      convert hd using 1
      rw [erlangGenRescaledStage_def]; simp
    · simp only [hg, hj, ↓reduceDIte, add_zero]
      have hgpos : 0 < g := Nat.pos_of_ne_zero hg
      have hNgpos : 0 < N * g := Nat.mul_pos (Fin.pos j) hgpos
      have hd := hasDerivAt_rescaledTerm ((2 : ℝ) ^ g * C0) lam t (N * g) hNgpos
      convert hd using 1
      have hidx : N * g - 1 = N * (g - 1) + (N - 1) := by
        have hgsplit : g = (g - 1) + 1 := (Nat.sub_add_cancel hgpos).symm
        conv_lhs => rw [hgsplit, mul_add, mul_one]
        omega
      have hpow2 : (2 : ℝ) ^ g = 2 * (2 : ℝ) ^ (g - 1) := by
        have hsplit : g = (g - 1) + 1 := (Nat.sub_add_cancel hgpos).symm
        conv_lhs => rw [hsplit, pow_succ']
      rw [erlangGenRescaledStage_def, hpow2, ← hidx]
      ring
    · simp only [hg, hj, ↓reduceDIte]
      have hd := hasDerivAt_rescaledTerm ((2 : ℝ) ^ g * C0) lam t (N * g + j.1)
        (by have := Nat.pos_of_ne_zero hj; omega)
      convert hd using 1
      have hidx : N * g + j.1 - 1 = N * g + (j.1 - 1) := by
        have := Nat.pos_of_ne_zero hj; omega
      rw [erlangGenRescaledStage_def, ← hidx]
  refine ⟨hrescaled, fun g t j ↦ ?_⟩
  have hNpos : 0 < N := Fin.pos j
  have hjlt : j.1 < N := j.isLt
  have hfun_eq : (fun s ↦ if hk : j.1 < N then erlangGenStageMean N C0 lam mu g ⟨j.1, hk⟩ s
      else 0) =
      fun s ↦ erlangGenRescaledStage N C0 lam g ⟨j.1, hjlt⟩ s * Real.exp (-(lam + mu) * s) := by
    ext s; simp only [hjlt, ↓reduceDIte, erlangGenStageMean_def, erlangGenRescaledStage_def]
  rw [hfun_eq]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(lam + mu) * s))
      (Real.exp (-(lam + mu) * t) * (-(lam + mu))) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(lam + mu))).exp
  have hprod := (hrescaled g t ⟨j.1, hjlt⟩).mul hexp
  by_cases hg : g = 0 <;> by_cases hj : j.1 = 0
  · subst hg
    simp only [hj, ↓reduceDIte] at hprod
    simp only [hj, ↓reduceIte]
    convert hprod using 1
    simp only [hNpos, ↓reduceDIte, erlangGenStageMean_def, erlangGenRescaledStage_def,
      mul_zero, add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  · subst hg
    simp only [hj, ↓reduceDIte] at hprod
    simp only [hj, ↓reduceIte]
    convert hprod using 1
    have hlt1 : j.1 - 1 < N := by omega
    simp only [hlt1, hjlt, ↓reduceDIte, erlangGenStageMean_def, erlangGenRescaledStage_def]
    ring
  · simp only [hg, hj, ↓reduceDIte] at hprod
    simp only [hg, hj, ↓reduceIte]
    convert hprod using 1
    have hlt1 : N - 1 < N := Nat.sub_lt hNpos zero_lt_one
    simp only [hlt1, hNpos, ↓reduceDIte, erlangGenStageMean_def, erlangGenRescaledStage_def]
    ring
  · simp only [hg, hj, ↓reduceDIte] at hprod
    simp only [hg, hj, ↓reduceIte]
    convert hprod using 1
    have hlt1 : j.1 - 1 < N := by omega
    simp only [hlt1, hjlt, ↓reduceDIte, erlangGenStageMean_def, erlangGenRescaledStage_def]
    ring

/-- Extinction of every fixed generation-stage population $M^g_j(t) \to 0$ as $t \to +\infty$
when $\lambda + \mu > 0$ (Section 3.1). -/
theorem tendsto_erlangGenStageMean_atTop (N : ℕ) (C0 lam mu : ℝ) (hpos : 0 < lam + mu)
    (g : ℕ) (j : Fin N) :
    Tendsto (erlangGenStageMean N C0 lam mu g j) atTop (nhds 0) := by
  let k : ℕ := N * g + j.1
  let c : ℝ := (2 : ℝ) ^ g * C0 * lam ^ k / ((k.factorial : ℝ) * (lam + mu) ^ k)
  have hfun : erlangGenStageMean N C0 lam mu g j =
      fun t ↦ c * (((lam + mu) * t) ^ k * Real.exp (-((lam + mu) * t))) := by
    ext t
    rw [erlangGenStageMean_def]
    have hpow_ne : (lam + mu) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hpos)
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp [c, k]; rw [mul_pow]; field_simp
  rw [hfun]
  have hlim : Tendsto (fun t : ℝ ↦ ((lam + mu) * t) ^ k * Real.exp (-((lam + mu) * t)))
      atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (Tendsto.const_mul_atTop hpos tendsto_id)
  simpa only [mul_zero] using hlim.const_mul c

/-- Expected number of cells in generation $g \ge 0$ under generation-independent rates
(`M^g(t) = \sum_{j=1}^N M^g_j(t)`). -/
noncomputable def erlangGenMean (N : ℕ) (C0 lam mu : ℝ) (g : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin N, erlangGenStageMean N C0 lam mu g j t

lemma erlangGenMean_def (N : ℕ) (C0 lam mu : ℝ) (g : ℕ) (t : ℝ) :
    erlangGenMean N C0 lam mu g t = ∑ j : Fin N, erlangGenStageMean N C0 lam mu g j t := by
  unfold erlangGenMean; rfl

/-- Explicit factored formula for `erlangGenMean`. -/
theorem erlangGenMean_eq (N : ℕ) (C0 lam mu : ℝ) (g : ℕ) (t : ℝ) :
    erlangGenMean N C0 lam mu g t =
      (2 : ℝ) ^ g * C0 * (lam * t) ^ (N * g) * Real.exp (-(lam + mu) * t) *
        ∑ j : Fin N, (lam * t) ^ j.1 / ((N * g + j.1).factorial : ℝ) := by
  rw [erlangGenMean_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [erlangGenStageMean_def, pow_add, mul_pow, mul_pow]
  ring

private lemma erlangGenStageMean_eq_factor (N : ℕ) (C0 lam mu t : ℝ) (g : ℕ) (j : Fin N) :
    erlangGenStageMean N C0 lam mu g j t =
      C0 * Real.exp (-(lam + mu) * t) * (2 : ℝ) ^ g *
        ((lam * t) ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ)) := by
  rw [erlangGenStageMean_def, mul_pow]; ring

private lemma erlangGenStageMean_summable (N : ℕ) (hN : 0 < N) (C0 lam mu t : ℝ) (j : Fin N) :
    Summable fun g : ℕ ↦ erlangGenStageMean N C0 lam mu g j t := by
  have habs : Summable fun g : ℕ ↦
      |C0 * Real.exp (-(lam + mu) * t)| *
        ((2 * |lam * t|) ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ)) := by
    have hinj : Function.Injective (fun g : ℕ ↦ N * g + j.1) := fun g₁ g₂ h ↦
      Nat.mul_left_cancel hN (Nat.add_right_cancel h)
    exact ((Real.summable_pow_div_factorial (2 * |lam * t|)).comp_injective hinj).mul_left _
  refine Summable.of_norm_bounded habs fun g ↦ ?_
  rw [erlangGenStageMean_eq_factor, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ g), abs_pow, Nat.abs_cast]
  have h2le : (2 : ℝ) ^ g ≤ (2 : ℝ) ^ (N * g + j.1) := by
    refine pow_le_pow_right₀ (by norm_num) ?_
    calc g = 1 * g := (one_mul g).symm
      _ ≤ N * g := Nat.mul_le_mul_right g hN
      _ ≤ N * g + j.1 := Nat.le_add_right _ _
  have hnonneg : 0 ≤ |C0 * Real.exp (-(lam + mu) * t)| *
      (|lam * t| ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ)) := by positivity
  calc |C0 * Real.exp (-(lam + mu) * t)| * (2 : ℝ) ^ g *
        (|lam * t| ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ))
      = |C0 * Real.exp (-(lam + mu) * t)| *
          (|lam * t| ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ)) *
          (2 : ℝ) ^ g := by ring
    _ ≤ |C0 * Real.exp (-(lam + mu) * t)| *
          (|lam * t| ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ)) *
          (2 : ℝ) ^ (N * g + j.1) := mul_le_mul_of_nonneg_left h2le hnonneg
    _ = |C0 * Real.exp (-(lam + mu) * t)| *
          ((2 * |lam * t|) ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ)) := by
        rw [mul_pow]; ring

private lemma norm_rescaled_coeff_bound {R s lam C0 : ℝ} (hs : |s| ≤ R) (hR : 0 ≤ R)
    {c2 : ℝ} (hc2 : 0 ≤ c2) (k : ℕ) (hc2_le : c2 ≤ (2 : ℝ) ^ (k + 1)) :
    |lam| * (c2 / 2 * |C0| * |lam| ^ k * (|s| ^ k / (k.factorial : ℝ))) ≤
      |C0| * (2 * |lam|) ^ (k + 1) * R ^ k / (k.factorial : ℝ) := by
  have hpow_le : |s| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg s) hs k
  have hfac_nn : (0 : ℝ) ≤ (k.factorial : ℝ) := by positivity
  calc |lam| * (c2 / 2 * |C0| * |lam| ^ k * (|s| ^ k / (k.factorial : ℝ)))
      ≤ |lam| * (c2 / 2 * |C0| * |lam| ^ k * (R ^ k / (k.factorial : ℝ))) := by gcongr
    _ = (c2 / 2) * |C0| * |lam| ^ (k + 1) * R ^ k / (k.factorial : ℝ) := by
        rw [pow_succ]; ring
    _ ≤ ((2 : ℝ) ^ (k + 1)) * |C0| * |lam| ^ (k + 1) * R ^ k / (k.factorial : ℝ) := by
        have hc2_half : c2 / 2 ≤ (2 : ℝ) ^ (k + 1) := by linarith
        gcongr
    _ = |C0| * (2 * |lam|) ^ (k + 1) * R ^ k / (k.factorial : ℝ) := by
        rw [mul_pow]; ring

private lemma erlangGenStageMean_rescaled_hasDerivAt (N : ℕ) (hN : 0 < N) (C0 lam : ℝ)
    (j : Fin N) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑' g : ℕ, erlangGenRescaledStage N C0 lam g j s)
      (∑' g : ℕ,
        if g = 0 then
          if j.1 = 0 then 0 else lam * erlangGenRescaledStage N C0 lam 0 ⟨j.1 - 1, by omega⟩ t
        else
          if j.1 = 0 then
            2 * lam *
              erlangGenRescaledStage N C0 lam (g - 1) ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ t
          else lam * erlangGenRescaledStage N C0 lam g ⟨j.1 - 1, by omega⟩ t) t := by
  let R : ℝ := |t| + 1
  let idx : ℕ → ℕ := fun g ↦
    if g = 0 then j.1 - 1
    else if j.1 = 0 then N * (g - 1) + (N - 1) else N * g + (j.1 - 1)
  let u : ℕ → ℝ := fun g ↦
    if g = 0 ∧ j.1 = 0 then 0
    else 4 * (|C0| * (2 * |lam|) ^ (idx g + 1) * R ^ (idx g) / ((idx g).factorial : ℝ))
  have hu_summ : Summable u := by
    have htail : Summable fun g : ℕ ↦ u (g + 1) := by
      have hinj : Function.Injective (fun g : ℕ ↦ idx (g + 1)) := by
        intro g₁ g₂ h
        dsimp [idx] at h
        by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceIte] at h
          exact Nat.mul_left_cancel hN (by omega)
        · simp only [hj, ↓reduceIte] at h
          have h1 : g₁ + 1 = g₂ + 1 := Nat.mul_left_cancel hN (by omega)
          omega
      have hpow_summ : Summable fun k : ℕ ↦ (2 * |lam| * R) ^ k / (k.factorial : ℝ) :=
        Real.summable_pow_div_factorial (2 * |lam| * R)
      have hcomp := (hpow_summ.comp_injective hinj).mul_left (4 * (|C0| * (2 * |lam|)))
      refine Summable.of_nonneg_of_le (fun g ↦ ?_) (fun g ↦ ?_) hcomp
      · dsimp [u]; positivity
      · dsimp [u]
        have hmul : 4 * (|C0| * (2 * |lam|) ^ (idx (g + 1) + 1) * R ^ (idx (g + 1)) /
            ((idx (g + 1)).factorial : ℝ)) =
            4 * (|C0| * (2 * |lam|)) *
              ((2 * |lam| * R) ^ (idx (g + 1)) / ((idx (g + 1)).factorial : ℝ)) := by
          rw [pow_succ', mul_pow]; ring_nf
        exact le_of_eq hmul
    exact (summable_nat_add_iff 1).mp htail
  let derivTerm : ℕ → ℝ → ℝ := fun g s ↦
    if g = 0 then
      if j.1 = 0 then 0 else lam * erlangGenRescaledStage N C0 lam 0 ⟨j.1 - 1, by omega⟩ s
    else
      if j.1 = 0 then
        2 * lam *
          erlangGenRescaledStage N C0 lam (g - 1) ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ s
      else lam * erlangGenRescaledStage N C0 lam g ⟨j.1 - 1, by omega⟩ s
  have hg_diff : ∀ (g : ℕ) (s : ℝ), s ∈ Set.Ioo (t - 1) (t + 1) →
      HasDerivAt (erlangGenRescaledStage N C0 lam g j) (derivTerm g s) s := fun g s _ ↦ by
    simpa [derivTerm] using (erlangGenStageMean_isGenMultiStageODESol N C0 lam 0).1 g s j
  have hg_bound : ∀ (g : ℕ) (s : ℝ), s ∈ Set.Ioo (t - 1) (t + 1) →
      ‖derivTerm g s‖ ≤ u g := by
    intro g s hs
    have hs_le : |s| ≤ R := by
      have h1 : t - 1 < s := hs.1
      have h2 : s < t + 1 := hs.2
      rw [abs_le]; constructor <;> linarith [neg_abs_le t, le_abs_self t]
    have hR_nn : 0 ≤ R := by positivity
    dsimp [derivTerm, u]
    by_cases hg : g = 0 <;> by_cases hj : j.1 = 0
    · simp [hg, hj]
    · subst hg
      simp only [hj, true_and, ↓reduceIte, erlangGenRescaledStage_def, mul_zero, zero_add,
        pow_zero, one_mul]
      have hidx : idx 0 = j.1 - 1 := by simp [idx]
      rw [hidx, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_pow, Nat.abs_cast]
      have hc2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (j.1 - 1 + 1) :=
        le_self_pow₀ (by norm_num) (by omega)
      have hb := norm_rescaled_coeff_bound (C0 := C0) (lam := lam) hs_le hR_nn (c2 := 2)
        (by norm_num) (j.1 - 1) hc2_le
      have hnn : 0 ≤ |C0| * (2 * |lam|) ^ (j.1 - 1 + 1) * R ^ (j.1 - 1) /
          ((j.1 - 1).factorial : ℝ) := by positivity
      calc |lam| * (|C0| * |lam| ^ (j.1 - 1) * (|s| ^ (j.1 - 1) / ((j.1 - 1).factorial : ℝ)))
          = |lam| * (2 / 2 * |C0| * |lam| ^ (j.1 - 1) *
              (|s| ^ (j.1 - 1) / ((j.1 - 1).factorial : ℝ))) := by ring
        _ ≤ |C0| * (2 * |lam|) ^ (j.1 - 1 + 1) * R ^ (j.1 - 1) /
              ((j.1 - 1).factorial : ℝ) := hb
        _ ≤ 4 * (|C0| * (2 * |lam|) ^ (j.1 - 1 + 1) * R ^ (j.1 - 1) /
              ((j.1 - 1).factorial : ℝ)) := by linarith
    · simp only [hg, hj, false_and, ↓reduceIte, erlangGenRescaledStage_def]
      have hidx : idx g = N * (g - 1) + (N - 1) := by simp [idx, hg, hj]
      rw [hidx, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (g - 1)),
        abs_pow, abs_pow, Nat.abs_ofNat, Nat.abs_cast]
      have hgpos : 0 < g := Nat.pos_of_ne_zero hg
      have hc2_le : (2 : ℝ) ^ g ≤ (2 : ℝ) ^ (N * (g - 1) + (N - 1) + 1) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        have h1 : g - 1 ≤ N * (g - 1) := by
          calc g - 1 = 1 * (g - 1) := (one_mul _).symm
            _ ≤ N * (g - 1) := Nat.mul_le_mul_right _ hN
        omega
      have hb := norm_rescaled_coeff_bound (C0 := C0) (lam := lam) hs_le hR_nn (c2 := (2 : ℝ) ^ g)
        (by positivity) (N * (g - 1) + (N - 1)) hc2_le
      have hpow2 : (2 : ℝ) ^ g = 2 * (2 : ℝ) ^ (g - 1) := by
        have hsplit : g = (g - 1) + 1 := (Nat.sub_add_cancel hgpos).symm
        conv_lhs => rw [hsplit, pow_succ']
      have hnn :
          0 ≤ |C0| * (2 * |lam|) ^ (N * (g - 1) + (N - 1) + 1) * R ^ (N * (g - 1) + (N - 1)) /
            ((N * (g - 1) + (N - 1)).factorial : ℝ) := by positivity
      calc 2 * |lam| * ((2 : ℝ) ^ (g - 1) * |C0| * |lam| ^ (N * (g - 1) + (N - 1)) *
            (|s| ^ (N * (g - 1) + (N - 1)) / ((N * (g - 1) + (N - 1)).factorial : ℝ)))
          = 2 * (|lam| * (((2 : ℝ) ^ g) / 2 * |C0| * |lam| ^ (N * (g - 1) + (N - 1)) *
              (|s| ^ (N * (g - 1) + (N - 1)) / ((N * (g - 1) + (N - 1)).factorial : ℝ)))) := by
            rw [hpow2]; ring
        _ ≤ 2 * (|C0| * (2 * |lam|) ^ (N * (g - 1) + (N - 1) + 1) * R ^ (N * (g - 1) + (N - 1)) /
              ((N * (g - 1) + (N - 1)).factorial : ℝ)) := by gcongr
        _ ≤ 4 * (|C0| * (2 * |lam|) ^ (N * (g - 1) + (N - 1) + 1) * R ^ (N * (g - 1) + (N - 1)) /
              ((N * (g - 1) + (N - 1)).factorial : ℝ)) := by linarith
    · simp only [hg, hj, false_and, ↓reduceIte, erlangGenRescaledStage_def]
      have hidx : idx g = N * g + (j.1 - 1) := by simp [idx, hg, hj]
      rw [hidx, abs_mul, abs_mul, abs_mul, abs_mul, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ g), abs_pow, abs_pow, Nat.abs_cast]
      have hle : 2 * (2 : ℝ) ^ g ≤ (2 : ℝ) ^ (N * g + (j.1 - 1) + 1) := by
        rw [← pow_succ']
        refine pow_le_pow_right₀ (by norm_num) ?_
        have h1 : g ≤ N * g := by
          calc g = 1 * g := (one_mul _).symm
            _ ≤ N * g := Nat.mul_le_mul_right _ hN
        omega
      have hb := norm_rescaled_coeff_bound (C0 := C0) (lam := lam) hs_le hR_nn
        (c2 := 2 * (2 : ℝ) ^ g) (by positivity) (N * g + (j.1 - 1)) hle
      have hnn : 0 ≤ |C0| * (2 * |lam|) ^ (N * g + (j.1 - 1) + 1) * R ^ (N * g + (j.1 - 1)) /
          ((N * g + (j.1 - 1)).factorial : ℝ) := by positivity
      calc |lam| * ((2 : ℝ) ^ g * |C0| * |lam| ^ (N * g + (j.1 - 1)) *
            (|s| ^ (N * g + (j.1 - 1)) / ((N * g + (j.1 - 1)).factorial : ℝ)))
          = |lam| * ((2 * (2 : ℝ) ^ g) / 2 * |C0| * |lam| ^ (N * g + (j.1 - 1)) *
              (|s| ^ (N * g + (j.1 - 1)) / ((N * g + (j.1 - 1)).factorial : ℝ))) := by ring
        _ ≤ |C0| * (2 * |lam|) ^ (N * g + (j.1 - 1) + 1) * R ^ (N * g + (j.1 - 1)) /
              ((N * g + (j.1 - 1)).factorial : ℝ) := hb
        _ ≤ 4 * (|C0| * (2 * |lam|) ^ (N * g + (j.1 - 1) + 1) * R ^ (N * g + (j.1 - 1)) /
              ((N * g + (j.1 - 1)).factorial : ℝ)) := by linarith
  have ht_summ : Summable fun g : ℕ ↦ erlangGenRescaledStage N C0 lam g j t := by
    have heq : ∀ g : ℕ, erlangGenRescaledStage N C0 lam g j t =
        Real.exp ((lam + 0) * t) * erlangGenStageMean N C0 lam 0 g j t := fun g ↦ by
      rw [erlangGenStageMean_def, erlangGenRescaledStage_def]
      have hexp : Real.exp ((lam + 0) * t) * Real.exp (-(lam + 0) * t) = 1 := by
        rw [← Real.exp_add]; simp
      calc (2 : ℝ) ^ g * C0 * lam ^ (N * g + j.1) *
            (t ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ))
          = ((2 : ℝ) ^ g * C0 * lam ^ (N * g + j.1) *
              (t ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ))) *
              (Real.exp ((lam + 0) * t) * Real.exp (-(lam + 0) * t)) := by rw [hexp, mul_one]
        _ = Real.exp ((lam + 0) * t) * ((2 : ℝ) ^ g * C0 * lam ^ (N * g + j.1) *
              (t ^ (N * g + j.1) / ((N * g + j.1).factorial : ℝ)) *
              Real.exp (-(lam + 0) * t)) := by ring
    simp_rw [heq]
    exact (erlangGenStageMean_summable N hN C0 lam 0 t j).mul_left _
  exact hasDerivAt_tsum_of_isPreconnected hu_summ isOpen_Ioo isPreconnected_Ioo
    hg_diff hg_bound ⟨by linarith, by linarith⟩ ht_summ ⟨by linarith, by linarith⟩

/-- Summing the generation-resolved closed form `erlangGenStageMean` over all generations $g \ge 0$
recovers the single-cycle closed-form stage population `stageMean`. -/
theorem hasSum_erlangGenStageMean {N : ℕ} (hN : 0 < N) (C0 lam mu t : ℝ) (j : Fin N) :
    HasSum (fun g : ℕ ↦ erlangGenStageMean N C0 lam mu g j t) (stageMean N C0 lam mu t j) := by
  let F : ℝ → Fin N → ℝ := fun s k ↦ ∑' g : ℕ, erlangGenStageMean N C0 lam mu g k s
  have hF_summ : ∀ s k, Summable fun g : ℕ ↦ erlangGenStageMean N C0 lam mu g k s := fun s k ↦
    erlangGenStageMean_summable N hN C0 lam mu s k
  have hF_ode : IsIdenticalRateODESol lam mu F := by
    rw [isIdenticalRateODESol_iff]
    intro s k
    let m : ℝ → Fin N → ℝ := fun u l ↦ ∑' g : ℕ, erlangGenRescaledStage N C0 lam g l u
    have hm_summ : ∀ u l, Summable fun g : ℕ ↦ erlangGenRescaledStage N C0 lam g l u := by
      intro u l
      have heq : ∀ g : ℕ, erlangGenRescaledStage N C0 lam g l u =
          Real.exp ((lam + mu) * u) * erlangGenStageMean N C0 lam mu g l u := by
        intro g
        rw [erlangGenStageMean_def, erlangGenRescaledStage_def]
        have hexp : Real.exp ((lam + mu) * u) * Real.exp (-(lam + mu) * u) = 1 := by
          rw [← Real.exp_add]
          have h0 : (lam + mu) * u + -(lam + mu) * u = 0 := by ring
          rw [h0, Real.exp_zero]
        calc (2 : ℝ) ^ g * C0 * lam ^ (N * g + l.1) *
              (u ^ (N * g + l.1) / ((N * g + l.1).factorial : ℝ))
            = ((2 : ℝ) ^ g * C0 * lam ^ (N * g + l.1) *
                (u ^ (N * g + l.1) / ((N * g + l.1).factorial : ℝ))) *
                (Real.exp ((lam + mu) * u) * Real.exp (-(lam + mu) * u)) := by rw [hexp, mul_one]
          _ = Real.exp ((lam + mu) * u) * ((2 : ℝ) ^ g * C0 * lam ^ (N * g + l.1) *
                (u ^ (N * g + l.1) / ((N * g + l.1).factorial : ℝ)) *
                Real.exp (-(lam + mu) * u)) := by ring
      simp_rw [heq]
      exact (hF_summ u l).mul_left _
    have hm_ode : IsRescaledStageODESol lam m := by
      rw [isRescaledStageODESol_iff]
      intro u l
      have hderiv := erlangGenStageMean_rescaled_hasDerivAt N hN C0 lam l u
      convert hderiv using 1
      by_cases hl : l.1 = 0
      · simp only [hl, ↓reduceDIte]
        have hshift := (hm_summ u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩).mul_left (2 * lam)
        have htsum_shift :
            (∑' g : ℕ, if g = 0 then (0 : ℝ)
              else 2 * lam *
                erlangGenRescaledStage N C0 lam (g - 1) ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ u) =
            2 * lam * m u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
          have hs0 : Summable fun g : ℕ ↦
              if g = 0 then (0 : ℝ)
              else 2 * lam *
                erlangGenRescaledStage N C0 lam (g - 1) ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ u := by
            rw [← summable_nat_add_iff 1]
            simpa using hshift
          rw [hs0.tsum_eq_zero_add]
          simp only [↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            Nat.add_sub_cancel]
          dsimp [m]
          exact (hm_summ u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩).tsum_mul_left (2 * lam)
        simpa [hl] using htsum_shift.symm
      · simp only [hl, ↓reduceDIte, ↓reduceIte]
        have hcongr : ∀ g : ℕ,
            (if g = 0 then lam * erlangGenRescaledStage N C0 lam 0 ⟨l.1 - 1, by omega⟩ u
            else lam * erlangGenRescaledStage N C0 lam g ⟨l.1 - 1, by omega⟩ u) =
            lam * erlangGenRescaledStage N C0 lam g ⟨l.1 - 1, by omega⟩ u := by
          intro g
          split_ifs with hg
          · rw [hg]
          · rfl
        rw [tsum_congr hcongr]
        dsimp [m]
        exact ((hm_summ u ⟨l.1 - 1, by omega⟩).tsum_mul_left lam).symm
    have hF_eq_rescaled : m = rescaledStage lam mu F := by
      ext u l
      rw [rescaledStage_def]
      dsimp [m, F]
      rw [← (hF_summ u l).tsum_mul_left]
      refine tsum_congr fun g ↦ ?_
      rw [erlangGenStageMean_def, erlangGenRescaledStage_def]
      have hexp : Real.exp ((lam + mu) * u) * Real.exp (-(lam + mu) * u) = 1 := by
        rw [← Real.exp_add]
        have h0 : (lam + mu) * u + -(lam + mu) * u = 0 := by ring
        rw [h0, Real.exp_zero]
      calc (2 : ℝ) ^ g * C0 * lam ^ (N * g + l.1) *
            (u ^ (N * g + l.1) / ((N * g + l.1).factorial : ℝ))
          = ((2 : ℝ) ^ g * C0 * lam ^ (N * g + l.1) *
              (u ^ (N * g + l.1) / ((N * g + l.1).factorial : ℝ))) *
              (Real.exp ((lam + mu) * u) * Real.exp (-(lam + mu) * u)) := by rw [hexp, mul_one]
        _ = Real.exp ((lam + mu) * u) * ((2 : ℝ) ^ g * C0 * lam ^ (N * g + l.1) *
              (u ^ (N * g + l.1) / ((N * g + l.1).factorial : ℝ)) *
              Real.exp (-(lam + mu) * u)) := by ring
    rw [hF_eq_rescaled] at hm_ode
    exact (isIdenticalRateODESol_iff lam mu F).mp
      ((isIdenticalRateODESol_iff_rescaled lam mu F).mpr hm_ode) s k
  have hF0 : ∀ k : Fin N, F 0 k = if k.1 = 0 then C0 else 0 := by
    intro k
    dsimp [F]
    have hsum0 : (∑' g : ℕ, erlangGenStageMean N C0 lam mu g k 0) =
        erlangGenStageMean N C0 lam mu 0 k 0 := by
      refine tsum_eq_single 0 fun g hg ↦ ?_
      rw [erlangGenStageMean_zero]; simp [hg]
    rw [hsum0, erlangGenStageMean_zero]; simp
  have huniq := eq_stageMean_of_isIdenticalRateODESol hN C0 lam mu hF_ode hF0
  have heval := congr_fun (congr_fun huniq t) j
  dsimp [F] at heval
  rw [← heval]
  exact (hF_summ t j).hasSum

/-- $N = 1$ corollary of `\label{stages_with_gen}`: summing `erlangGenStageMean 1` over $g \ge 0$
yields `C0 * Real.exp ((lam - mu) * t)` via the exponential power series. -/
theorem hasSum_erlangGenStageMean_one (C0 lam mu t : ℝ) :
    HasSum (fun g : ℕ ↦ erlangGenStageMean 1 C0 lam mu g 0 t)
      (C0 * Real.exp ((lam - mu) * t)) := by
  have hsum_exp : HasSum (fun g : ℕ ↦ (2 * lam * t) ^ g / (g.factorial : ℝ))
      (Real.exp (2 * lam * t)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial (2 * lam * t)).hasSum
  have hmul := hsum_exp.mul_left (C0 * Real.exp (-(lam + mu) * t))
  convert hmul using 1
  · ext g; rw [erlangGenStageMean_def]; simp only [Fin.val_zero, one_mul, add_zero, mul_pow]; ring
  · rw [mul_assoc C0, ← Real.exp_add]
    congr 2
    ring

/-- $N = 2$ corollary of `\label{stages_with_gen}`: summing `erlangGenStageMean 2` over $g \ge 0$
yields the hyperbolic cosine (`j = 0`) and sine (`j = 1`) formulas (Section 3.1, Eq. (3.11)). -/
theorem hasSum_erlangGenStageMean_two (C0 lam mu t : ℝ) :
    HasSum (fun g : ℕ ↦ erlangGenStageMean 2 C0 lam mu g 0 t)
      (C0 * Real.exp (-(lam + mu) * t) * Real.cosh (Real.sqrt 2 * lam * t)) ∧
    HasSum (fun g : ℕ ↦ erlangGenStageMean 2 C0 lam mu g 1 t)
      ((C0 / Real.sqrt 2) * Real.exp (-(lam + mu) * t) * Real.sinh (Real.sqrt 2 * lam * t)) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  constructor
  · have hcosh := (Real.hasSum_cosh (Real.sqrt 2 * lam * t)).mul_left
        (C0 * Real.exp (-(lam + mu) * t))
    convert hcosh using 1
    ext g; rw [erlangGenStageMean_def]; simp only [Fin.val_zero, add_zero, mul_pow]
    rw [pow_mul (Real.sqrt 2), hsq2]; ring
  · have hsinh := (Real.hasSum_sinh (Real.sqrt 2 * lam * t)).mul_left
        ((C0 / Real.sqrt 2) * Real.exp (-(lam + mu) * t))
    convert hsinh using 1
    ext g; rw [erlangGenStageMean_def]; simp only [Fin.val_one, pow_succ, mul_pow]
    have hpow2 : (Real.sqrt 2) ^ (2 * g) = (2 : ℝ) ^ g := by rw [pow_mul, hsq2]
    calc (2 : ℝ) ^ g * C0 * (lam ^ (2 * g) * lam) *
          (t ^ (2 * g) * t / ((2 * g + 1).factorial : ℝ)) * Real.exp (-(lam + mu) * t)
        = (C0 / Real.sqrt 2) * Real.exp (-(lam + mu) * t) *
            ((2 : ℝ) ^ g * lam ^ (2 * g) * t ^ (2 * g) *
              (Real.sqrt 2 * lam * t) / ((2 * g + 1).factorial : ℝ)) := by
          field_simp
      _ = (C0 / Real.sqrt 2) * Real.exp (-(lam + mu) * t) *
            ((Real.sqrt 2) ^ (2 * g) * lam ^ (2 * g) * t ^ (2 * g) *
              (Real.sqrt 2 * lam * t) / ((2 * g + 1).factorial : ℝ)) := by
          rw [hpow2]

/-- Pointwise comparison with the single-stage model ($N = 1$, Section 2.2): for $N \ge 2$,
$C_0 > 0$, $\lambda > 0$, and $t > 0$, the expected total population $M(t)$ in the $N$-stage model
is strictly smaller than the single-stage total population $M^{(1)}(t) = C_0 e^{(\lambda-\mu)t}$. -/
theorem totalMean_lt_singleStage {N : ℕ} (hN : 2 ≤ N) {C0 lam : ℝ} (hC0 : 0 < C0)
    (hlam : 0 < lam) (mu : ℝ) {t : ℝ} (ht : 0 < t) :
    totalMean N C0 lam mu t < totalMean 1 C0 lam mu t := by
  have hNpos : 0 < N := by omega
  have hsum_single : totalMean 1 C0 lam mu t = C0 * Real.exp ((lam - mu) * t) := by
    rw [totalMean_def, Fin.sum_univ_one]
    exact (hasSum_erlangGenStageMean Nat.one_pos C0 lam mu t 0).unique
      (hasSum_erlangGenStageMean_one C0 lam mu t)
  have hsum_gen :
      HasSum (fun g : ℕ ↦ erlangGenMean N C0 lam mu g t) (totalMean N C0 lam mu t) := by
    have hfin : ∀ j : Fin N,
        HasSum (fun g : ℕ ↦ erlangGenStageMean N C0 lam mu g j t) (stageMean N C0 lam mu t j) :=
      fun j ↦ hasSum_erlangGenStageMean hNpos C0 lam mu t j
    have htot := hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ hfin j
    simpa [totalMean_def, erlangGenMean_def] using htot
  have hsum_exp :
      HasSum (fun m : ℕ ↦ C0 * Real.exp (-(lam + mu) * t) * ((2 * lam * t) ^ m / (m.factorial : ℝ)))
        (C0 * Real.exp ((lam - mu) * t)) := by
    have hexp2 : HasSum (fun m : ℕ ↦ (2 * lam * t) ^ m / (m.factorial : ℝ))
        (Real.exp (2 * lam * t)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial (2 * lam * t)).hasSum
    have h1 := hexp2.mul_left (C0 * Real.exp (-(lam + mu) * t))
    convert h1 using 1
    rw [mul_assoc C0, ← Real.exp_add]
    congr 2; ring
  let idxEquiv : ℕ × Fin N ≃ ℕ :=
    { toFun := fun p ↦ N * p.1 + p.2.1
      invFun := fun m ↦ (m / N, ⟨m % N, Nat.mod_lt m hNpos⟩)
      left_inv := fun ⟨g, j⟩ ↦ by
        ext
        · simp [Nat.mul_add_div hNpos, Nat.div_eq_of_lt j.2]
        · simp [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.2]
      right_inv := fun m ↦ Nat.div_add_mod m N }
  let f : ℕ → ℝ := fun m ↦
    C0 * Real.exp (-(lam + mu) * t) * ((2 : ℝ) ^ (m / N) * (lam * t) ^ m / (m.factorial : ℝ))
  let G : ℕ → ℝ := fun m ↦
    C0 * Real.exp (-(lam + mu) * t) * ((2 * lam * t) ^ m / (m.factorial : ℝ))
  have hf_le_G : ∀ m : ℕ, f m ≤ G m := fun m ↦ by
    dsimp [f, G]
    have hdiv_le : m / N ≤ m := Nat.div_le_self m N
    have h2le : (2 : ℝ) ^ (m / N) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hdiv_le
    have hfac : 0 ≤ C0 * Real.exp (-(lam + mu) * t) := by positivity
    have hpow2 : (2 * lam * t) ^ m = (2 : ℝ) ^ m * (lam * t) ^ m := by
      rw [mul_assoc, mul_pow]
    rw [hpow2]
    gcongr
  have hf_summ : Summable f :=
    Summable.of_nonneg_of_le (fun m ↦ by dsimp [f]; positivity) hf_le_G hsum_exp.summable
  have hf_hasSum : HasSum f (totalMean N C0 lam mu t) := by
    have hf_sum_eq :
        ∀ g : ℕ, (∑ j : Fin N, f (idxEquiv (g, j))) = erlangGenMean N C0 lam mu g t := by
      intro g
      rw [erlangGenMean_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [f, idxEquiv]
      rw [erlangGenStageMean_def, Nat.mul_add_div hNpos, Nat.div_eq_of_lt j.2, add_zero, mul_pow]
      ring
    have hf_tsum_block :
        (∑' g : ℕ, ∑ j : Fin N, f (idxEquiv (g, j))) = totalMean N C0 lam mu t := by
      simp_rw [hf_sum_eq]
      exact hsum_gen.tsum_eq
    have hprod_summ : Summable (fun p : ℕ × Fin N ↦ f (idxEquiv p)) :=
      (idxEquiv.summable_iff).mpr hf_summ
    have htsum_eq : (∑' m : ℕ, f m) = ∑' g : ℕ, ∑ j : Fin N, f (idxEquiv (g, j)) := by
      rw [← idxEquiv.tsum_eq f]
      rw [Summable.tsum_prod hprod_summ]
      simp_rw [tsum_fintype]
    rw [← hf_tsum_block, ← htsum_eq]
    exact hf_summ.hasSum
  rw [hsum_single, ← hf_hasSum.tsum_eq, ← hsum_exp.tsum_eq]
  refine Summable.tsum_lt_tsum (i := 1) hf_le_G ?_ hf_summ hsum_exp.summable
  dsimp [f, G]
  have hdiv1 : 1 / N = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv1, pow_zero, one_mul]
  simp only [pow_one, Nat.cast_one, div_one]
  have hpos_fac : 0 < C0 * Real.exp (-(lam + mu) * t) := by positivity
  exact mul_lt_mul_of_pos_left (by linarith [mul_pos hlam ht]) hpos_fac

/-- Counterexample to the middle equality in `main.tex:586` (missing $1/\sqrt{2}$ factor before
$\sinh(\sqrt{2}\lambda t)$): for $C_0 = 1$, $\lambda = 1$, $\mu = 0$, $t = 1$, the sum equals
$\frac{e^{-1}}{\sqrt{2}} \sinh(\sqrt{2}) \ne e^{-1} \sinh(\sqrt{2})$. -/
theorem hasSum_erlangGenStageMean_two_erratum_counterexample :
    (∑' g : ℕ, erlangGenStageMean 2 1 1 0 g 1 1) ≠
      1 * Real.exp (-(1 + 0) * 1) * Real.sinh (Real.sqrt 2 * 1 * 1) := by
  have hsum := (hasSum_erlangGenStageMean_two 1 1 0 1).2.tsum_eq
  rw [hsum]
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsinh_pos : 0 < Real.sinh (Real.sqrt 2) := by
    rw [Real.sinh_eq]
    have hexp_lt : Real.exp (-Real.sqrt 2) < Real.exp (Real.sqrt 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  have h1_div_ne : (1 : ℝ) / Real.sqrt 2 ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq (by positivity)]; exact hsqrt_gt.ne
  intro h
  simp only [one_mul, add_zero, mul_one] at h
  have hmul : (1 / Real.sqrt 2) * (Real.exp (-1) * Real.sinh (Real.sqrt 2)) =
      1 * (Real.exp (-1) * Real.sinh (Real.sqrt 2)) := by
    linear_combination h
  exact h1_div_ne (mul_right_cancel₀ (mul_pos hexp_pos hsinh_pos).ne' hmul)

end Papers.arxiv_2112_00371
