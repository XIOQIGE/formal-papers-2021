module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoliang Li, "Stability analysis of
   heterogeneous oligopoly games of increasing players with quadratic costs", arXiv:2112.13844
   (v1), https://arxiv.org/abs/2112.13844. Original paper copyright (c) 2021 Xiaoliang Li,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13844.ReactionCalculus

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Five-Firm Heterogeneous Oligopoly Game (Model GBALR): Maps, Equilibria, and Reduction

This module formalizes the 5-dimensional dynamic system $T_{GBALR}$ and its 4-dimensional
rational-response reduction $T_{GBALR}^{(4)}$, equilibria, classification, positive uniqueness,
5D $\leftrightarrow$ 4D stability equivalence, and Jacobian from Section 5 of Xiaoliang Li,
*Stability analysis of heterogeneous oligopoly games of increasing players with quadratic costs*,
`arXiv:2112.13844v1`.

## Main declarations

- `mapGBALR5`, `mapGBALR4`, `mapGBALR5_eq_mapGBALR4_of_r5`: 5D map $T_{GBALR}$
  (`\eqref{eq:gbalr-map}`) and 4D reduction $T_{GBALR}^{(4)}$ (`\eqref{eq:gbalr-map4}`).
- `eqGBALR1_5`, `eqGBALR2_5`, `eqGBALR1`, `eqGBALR2`, `eqGBALR1_5_isEquilibrium`,
  `eqGBALR1_isEquilibrium`, `eqGBALR2_5_isPositiveEquilibrium`, `eqGBALR2_isPositiveEquilibrium`,
  `eqGBALR5_classification`, `eqGBALR4_classification`, `eqGBALR2_5_unique_positive`,
  `eqGBALR2_unique_positive`: equilibria, classification, and positive uniqueness.
- `continuousAt_mapGBALR5_eqGBALR2_5`, `iterate_mapGBALR5_succ_init`,
  `isDiscreteLyapunovStable_mapGBALR5_iff`, `isDiscreteLocallyAsymptoticallyStable_mapGBALR5_iff`:
  5D $\leftrightarrow$ 4D local stability equivalence at $E_{GBALR}^2$.
- `jacobianGBALREq`, `jacobianGBALRPaperEq`, `hasFDerivAt_mapGBALR4_eqGBALR2`: true analytical
  Jacobian at $E_{GBALR}^2$ and the paper's displayed Jacobian (`main.tex` line 788).

## Source correspondence

- `main.tex` lines 714–744: `mapGBALR5`, `eqGBALR1_5`,
  `eqGBALR2_5`, `eqGBALR1_5_isEquilibrium`, `eqGBALR2_5_isPositiveEquilibrium`,
  `eqGBALR5_classification`, `eqGBALR2_5_unique_positive`.
- `main.tex` lines 751–795: `mapGBALR4`,
  `mapGBALR5_eq_mapGBALR4_of_r5`, `eqGBALR1`, `eqGBALR2`, `eqGBALR1_isEquilibrium`,
  `eqGBALR2_isPositiveEquilibrium`, `eqGBALR4_classification`, `eqGBALR2_unique_positive`,
  `isDiscreteLyapunovStable_mapGBALR5_iff`, `isDiscreteLocallyAsymptoticallyStable_mapGBALR5_iff`,
  `jacobianGBALREq`, `hasFDerivAt_mapGBALR4_eqGBALR2`, `jacobianGBALRPaperEq`.

## Source notes

- `main.tex` line 791: row 3 of the displayed Jacobian
  (`jacobianGBALRPaperEq`) is printed as $(0, 0, 1 - 25l/28, 0)$, omitting the
  $R_3(q_1, q_2, q_4, R_5(\dots))$ chain-rule terms on lines 780–781. The true row 3 is
  $(-75l/784, -75l/784, 1 - 775l/784, -75l/784)$ (`jacobianGBALREq`,
  `hasFDerivAt_mapGBALR4_eqGBALR2`).
-/

public section

open Filter
open scoped Topology Matrix

namespace Papers.arxiv_2112_13844

/-! ### Five-Firm Map $T_{GBALR}$ and 4D Reduced Map $T_{GBALR}^{(4)}$ -/

/-- Five-dimensional discrete-time dynamic system $T_{GBALR}(q_1, q_2, q_3, q_4, q_5)$
(`\eqref{eq:gbalr-map}`). -/
@[expose] noncomputable def mapGBALR5 (k l c : ℝ) (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let q₁' : ℝ := gradientAdj k c (q 0) (q 1 + q 2 + q 3 + q 4)
  let q₂' : ℝ := bestResponse c (q 0 + q 2 + q 3 + q 4)
  let q₃' : ℝ := (1 - l) * q 2 + l * bestResponse c (q 0 + q 1 + q 3 + q 4)
  let q₄' : ℝ := lmaUpdate c (q 3) (q 0 + q 1 + q 2 + q 4)
  ![q₁', q₂', q₃', q₄', bestResponse c (q₁' + q₂' + q₃' + q₄')]

/-- Definitional unfolding of `mapGBALR5`. -/
theorem mapGBALR5_def :
    mapGBALR5 = fun k l c q ↦
      let q₁' : ℝ := gradientAdj k c (q 0) (q 1 + q 2 + q 3 + q 4)
      let q₂' : ℝ := bestResponse c (q 0 + q 2 + q 3 + q 4)
      let q₃' : ℝ := (1 - l) * q 2 + l * bestResponse c (q 0 + q 1 + q 3 + q 4)
      let q₄' : ℝ := lmaUpdate c (q 3) (q 0 + q 1 + q 2 + q 4)
      ![q₁', q₂', q₃', q₄', bestResponse c (q₁' + q₂' + q₃' + q₄')] := rfl

@[simp] theorem mapGBALR5_zero (k l c : ℝ) (q : Fin 5 → ℝ) :
    mapGBALR5 k l c q 0 = gradientAdj k c (q 0) (q 1 + q 2 + q 3 + q 4) := rfl

@[simp] theorem mapGBALR5_one (k l c : ℝ) (q : Fin 5 → ℝ) :
    mapGBALR5 k l c q 1 = bestResponse c (q 0 + q 2 + q 3 + q 4) := rfl

@[simp] theorem mapGBALR5_two (k l c : ℝ) (q : Fin 5 → ℝ) :
    mapGBALR5 k l c q 2 = (1 - l) * q 2 + l * bestResponse c (q 0 + q 1 + q 3 + q 4) := rfl

@[simp] theorem mapGBALR5_three (k l c : ℝ) (q : Fin 5 → ℝ) :
    mapGBALR5 k l c q 3 = lmaUpdate c (q 3) (q 0 + q 1 + q 2 + q 4) := rfl

@[simp] theorem mapGBALR5_four (k l c : ℝ) (q : Fin 5 → ℝ) :
    mapGBALR5 k l c q 4 =
      bestResponse c
        (mapGBALR5 k l c q 0 + mapGBALR5 k l c q 1 +
          mapGBALR5 k l c q 2 + mapGBALR5 k l c q 3) := rfl

/-- Four-dimensional reduced iteration map $T_{GBALR}^{(4)}(q_1, q_2, q_3, q_4)$
(`\eqref{eq:gbalr-map4}`), substituting $q_5 = R_5(q_1, q_2, q_3, q_4)$. -/
@[expose] noncomputable def mapGBALR4 (k l c : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let r5 : ℝ := bestResponse c (q 0 + q 1 + q 2 + q 3)
  ![gradientAdj k c (q 0) (q 1 + q 2 + q 3 + r5),
    bestResponse c (q 0 + q 2 + q 3 + r5),
    (1 - l) * q 2 + l * bestResponse c (q 0 + q 1 + q 3 + r5),
    lmaUpdate c (q 3) (q 0 + q 1 + q 2 + r5)]

/-- Definitional unfolding of `mapGBALR4`. -/
theorem mapGBALR4_def :
    mapGBALR4 = fun k l c q ↦
      let r5 : ℝ := bestResponse c (q 0 + q 1 + q 2 + q 3)
      ![gradientAdj k c (q 0) (q 1 + q 2 + q 3 + r5),
        bestResponse c (q 0 + q 2 + q 3 + r5),
        (1 - l) * q 2 + l * bestResponse c (q 0 + q 1 + q 3 + r5),
        lmaUpdate c (q 3) (q 0 + q 1 + q 2 + r5)] := rfl

@[simp] theorem mapGBALR4_zero (k l c : ℝ) (q : Fin 4 → ℝ) :
    mapGBALR4 k l c q 0 =
      gradientAdj k c (q 0) (q 1 + q 2 + q 3 + bestResponse c (q 0 + q 1 + q 2 + q 3)) := rfl

@[simp] theorem mapGBALR4_one (k l c : ℝ) (q : Fin 4 → ℝ) :
    mapGBALR4 k l c q 1 =
      bestResponse c (q 0 + q 2 + q 3 + bestResponse c (q 0 + q 1 + q 2 + q 3)) := rfl

@[simp] theorem mapGBALR4_two (k l c : ℝ) (q : Fin 4 → ℝ) :
    mapGBALR4 k l c q 2 =
      (1 - l) * q 2 +
        l * bestResponse c (q 0 + q 1 + q 3 + bestResponse c (q 0 + q 1 + q 2 + q 3)) := rfl

@[simp] theorem mapGBALR4_three (k l c : ℝ) (q : Fin 4 → ℝ) :
    mapGBALR4 k l c q 3 =
      lmaUpdate c (q 3) (q 0 + q 1 + q 2 + bestResponse c (q 0 + q 1 + q 2 + q 3)) := rfl

/-- On the rational-response manifold $q_5 = R_5(q_1, q_2, q_3, q_4)$, `mapGBALR5` restricts to
`mapGBALR4` on the first four coordinates and preserves the rational-response relation. -/
theorem mapGBALR5_eq_mapGBALR4_of_r5 (k l c : ℝ) (q : Fin 5 → ℝ)
    (hq4 : q 4 = bestResponse c (q 0 + q 1 + q 2 + q 3)) :
    (∀ i : Fin 4, mapGBALR5 k l c q i.castSucc = mapGBALR4 k l c (Fin.init q) i) ∧
      mapGBALR5 k l c q 4 = bestResponse c (∑ i : Fin 4, mapGBALR4 k l c (Fin.init q) i) := by
  have h1 : ∀ i : Fin 4, mapGBALR5 k l c q i.castSucc = mapGBALR4 k l c (Fin.init q) i := by
    intro i; fin_cases i <;> simp [Fin.init, hq4]
  refine ⟨h1, ?_⟩
  rw [mapGBALR5_four, Fin.sum_univ_four]
  simp only [← h1 0, ← h1 1, ← h1 2, ← h1 3]
  rfl

/-! ### Equilibria $E_{GBALR}^1, E_{GBALR}^2$, Classification, and Uniqueness -/

/-- Boundary equilibrium $E_{GBALR}^1$ of Model GBALR (`main.tex` line 741). -/
@[expose] noncomputable def eqGBALR1_5 (c : ℝ) : Fin 5 → ℝ :=
  ![0, Real.sqrt (3 / (32 * c)), Real.sqrt (3 / (32 * c)),
    Real.sqrt (3 / (32 * c)), Real.sqrt (3 / (32 * c))]

/-- Definitional unfolding of `eqGBALR1_5`. -/
theorem eqGBALR1_5_def :
    eqGBALR1_5 = fun c ↦ ![0, Real.sqrt (3 / (32 * c)), Real.sqrt (3 / (32 * c)),
      Real.sqrt (3 / (32 * c)), Real.sqrt (3 / (32 * c))] := rfl
@[simp] theorem eqGBALR1_5_zero (c : ℝ) : eqGBALR1_5 c 0 = 0 := rfl
@[simp] theorem eqGBALR1_5_one (c : ℝ) : eqGBALR1_5 c 1 = Real.sqrt (3 / (32 * c)) := rfl
@[simp] theorem eqGBALR1_5_two (c : ℝ) : eqGBALR1_5 c 2 = Real.sqrt (3 / (32 * c)) := rfl
@[simp] theorem eqGBALR1_5_three (c : ℝ) : eqGBALR1_5 c 3 = Real.sqrt (3 / (32 * c)) := rfl
@[simp] theorem eqGBALR1_5_four (c : ℝ) : eqGBALR1_5 c 4 = Real.sqrt (3 / (32 * c)) := rfl

/-- Symmetric positive equilibrium $E_{GBALR}^2$ of Model GBALR (`main.tex` line 742). -/
@[expose] noncomputable def eqGBALR2_5 (c : ℝ) : Fin 5 → ℝ :=
  ![Real.sqrt (2 / (25 * c)), Real.sqrt (2 / (25 * c)), Real.sqrt (2 / (25 * c)),
    Real.sqrt (2 / (25 * c)), Real.sqrt (2 / (25 * c))]

/-- Definitional unfolding of `eqGBALR2_5`. -/
theorem eqGBALR2_5_def :
    eqGBALR2_5 = fun c ↦ ![Real.sqrt (2 / (25 * c)), Real.sqrt (2 / (25 * c)),
      Real.sqrt (2 / (25 * c)), Real.sqrt (2 / (25 * c)), Real.sqrt (2 / (25 * c))] := rfl
@[simp] theorem eqGBALR2_5_zero (c : ℝ) : eqGBALR2_5 c 0 = Real.sqrt (2 / (25 * c)) := rfl
@[simp] theorem eqGBALR2_5_one (c : ℝ) : eqGBALR2_5 c 1 = Real.sqrt (2 / (25 * c)) := rfl
@[simp] theorem eqGBALR2_5_two (c : ℝ) : eqGBALR2_5 c 2 = Real.sqrt (2 / (25 * c)) := rfl
@[simp] theorem eqGBALR2_5_three (c : ℝ) : eqGBALR2_5 c 3 = Real.sqrt (2 / (25 * c)) := rfl
@[simp] theorem eqGBALR2_5_four (c : ℝ) : eqGBALR2_5 c 4 = Real.sqrt (2 / (25 * c)) := rfl

/-- Every coordinate of `eqGBALR2_5 c` is strictly positive when `c > 0`. -/
theorem eqGBALR2_5_pos {c : ℝ} (hc : 0 < c) : ∀ i, 0 < eqGBALR2_5 c i := by
  intro i; fin_cases i <;> dsimp [eqGBALR2_5] <;> positivity

/-- Boundary equilibrium $E_{GBALR}^1$ of the 4D reduced system `mapGBALR4`. -/
@[expose] noncomputable def eqGBALR1 (c : ℝ) : Fin 4 → ℝ :=
  ![0, Real.sqrt (3 / (32 * c)), Real.sqrt (3 / (32 * c)), Real.sqrt (3 / (32 * c))]

/-- Definitional unfolding of `eqGBALR1`. -/
theorem eqGBALR1_def :
    eqGBALR1 = fun c ↦ ![0, Real.sqrt (3 / (32 * c)), Real.sqrt (3 / (32 * c)),
      Real.sqrt (3 / (32 * c))] := rfl
@[simp] theorem eqGBALR1_zero (c : ℝ) : eqGBALR1 c 0 = 0 := rfl
@[simp] theorem eqGBALR1_one (c : ℝ) : eqGBALR1 c 1 = Real.sqrt (3 / (32 * c)) := rfl
@[simp] theorem eqGBALR1_two (c : ℝ) : eqGBALR1 c 2 = Real.sqrt (3 / (32 * c)) := rfl
@[simp] theorem eqGBALR1_three (c : ℝ) : eqGBALR1 c 3 = Real.sqrt (3 / (32 * c)) := rfl

/-- Symmetric positive equilibrium $E_{GBALR}^2$ of the 4D reduced system `mapGBALR4`. -/
@[expose] noncomputable def eqGBALR2 (c : ℝ) : Fin 4 → ℝ :=
  ![Real.sqrt (2 / (25 * c)), Real.sqrt (2 / (25 * c)),
    Real.sqrt (2 / (25 * c)), Real.sqrt (2 / (25 * c))]

/-- Definitional unfolding of `eqGBALR2`. -/
theorem eqGBALR2_def :
    eqGBALR2 = fun c ↦ ![Real.sqrt (2 / (25 * c)), Real.sqrt (2 / (25 * c)),
      Real.sqrt (2 / (25 * c)), Real.sqrt (2 / (25 * c))] := rfl
@[simp] theorem eqGBALR2_zero (c : ℝ) : eqGBALR2 c 0 = Real.sqrt (2 / (25 * c)) := rfl
@[simp] theorem eqGBALR2_one (c : ℝ) : eqGBALR2 c 1 = Real.sqrt (2 / (25 * c)) := rfl
@[simp] theorem eqGBALR2_two (c : ℝ) : eqGBALR2 c 2 = Real.sqrt (2 / (25 * c)) := rfl
@[simp] theorem eqGBALR2_three (c : ℝ) : eqGBALR2 c 3 = Real.sqrt (2 / (25 * c)) := rfl

/-- Every coordinate of `eqGBALR2 c` is strictly positive when `c > 0`. -/
theorem eqGBALR2_pos {c : ℝ} (hc : 0 < c) : ∀ i, 0 < eqGBALR2 c i := by
  intro i; fin_cases i <;> dsimp [eqGBALR2] <;> positivity

private noncomputable def r5Lift (c : ℝ) (u : Fin 4 → ℝ) : Fin 5 → ℝ :=
  ![u 0, u 1, u 2, u 3, bestResponse c (u 0 + u 1 + u 2 + u 3)]

private lemma fin_init_r5Lift (c : ℝ) (u : Fin 4 → ℝ) : Fin.init (r5Lift c u) = u := by
  ext i; fin_cases i <;> rfl

private lemma mapGBALR5_r5Lift_eq_r5Lift_mapGBALR4 (k l c : ℝ) (u : Fin 4 → ℝ) :
    mapGBALR5 k l c (r5Lift c u) = r5Lift c (mapGBALR4 k l c u) := by
  obtain ⟨hred, hlast⟩ := mapGBALR5_eq_mapGBALR4_of_r5 k l c (r5Lift c u) rfl
  rw [fin_init_r5Lift] at hred hlast
  ext i; fin_cases i <;> [exact hred 0; exact hred 1; exact hred 2; exact hred 3; skip]
  change mapGBALR5 k l c (r5Lift c u) 4 = _; rw [hlast, Fin.sum_univ_four]; rfl

private lemma eqGBALR1_br {c : ℝ} (hc : 0 < c) :
    bestResponse c
        (0 + Real.sqrt (3 / (32 * c)) + Real.sqrt (3 / (32 * c)) + Real.sqrt (3 / (32 * c))) =
      Real.sqrt (3 / (32 * c)) := by
  set r : ℝ := Real.sqrt (3 / (32 * c))
  have hrel : 2 * c * (4 : ℝ) ^ 2 * r ^ 2 = (4 : ℝ) - 1 := by
    dsimp [r]; rw [Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hc]; norm_num
  convert bestResponse_symm_eq (n := 4) hc (by dsimp [r]; positivity) (by norm_num) hrel
    using 2; push_cast; ring

private lemma eqGBALR2_br {c : ℝ} (hc : 0 < c) :
    bestResponse c
        (Real.sqrt (2 / (25 * c)) + Real.sqrt (2 / (25 * c)) +
          Real.sqrt (2 / (25 * c)) + Real.sqrt (2 / (25 * c))) =
      Real.sqrt (2 / (25 * c)) := by
  set s : ℝ := Real.sqrt (2 / (25 * c))
  have hrel : 2 * c * (5 : ℝ) ^ 2 * s ^ 2 = (5 : ℝ) - 1 := by
    dsimp [s]; rw [Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hc]; norm_num
  convert bestResponse_symm_eq (n := 5) hc (by dsimp [s]; positivity) (by norm_num) hrel
    using 2; push_cast; ring

private lemma r5Lift_eqGBALR1 {c : ℝ} (hc : 0 < c) : r5Lift c (eqGBALR1 c) = eqGBALR1_5 c := by
  ext i; fin_cases i <;> try rfl
  change bestResponse c (eqGBALR1 c 0 + eqGBALR1 c 1 + eqGBALR1 c 2 + eqGBALR1 c 3) =
    eqGBALR1_5 c 4
  simpa using eqGBALR1_br hc

private lemma r5Lift_eqGBALR2 {c : ℝ} (hc : 0 < c) : r5Lift c (eqGBALR2 c) = eqGBALR2_5 c := by
  ext i; fin_cases i <;> try rfl
  change bestResponse c (eqGBALR2 c 0 + eqGBALR2 c 1 + eqGBALR2 c 2 + eqGBALR2 c 3) =
    eqGBALR2_5 c 4
  simpa using eqGBALR2_br hc

/-- `eqGBALR1 c` is an economically admissible boundary equilibrium of `mapGBALR4 k l c`. -/
theorem eqGBALR1_isEquilibrium (k l : ℝ) {c : ℝ} (hc : 0 < c) :
    IsEquilibrium (mapGBALR4 k l c) (eqGBALR1 c) := by
  set r : ℝ := Real.sqrt (3 / (32 * c))
  have hr : 0 < r := by dsimp [r]; positivity
  have hr_sq : 32 * c * r ^ 2 = 3 := by
    dsimp [r]; rw [Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hc]
  refine ⟨fun i ↦ by fin_cases i <;> [exact le_rfl; exact hr.le; exact hr.le; exact hr.le], ?_, ?_⟩
  · simp only [Fin.sum_univ_four, eqGBALR1_zero, eqGBALR1_one, eqGBALR1_two, eqGBALR1_three]
    change 0 < 0 + r + r + r; linarith
  · ext i; fin_cases i
    · simp [mapGBALR4_zero, eqGBALR1, gradientAdj_apply]
    · change mapGBALR4 k l c (eqGBALR1 c) 1 = eqGBALR1 c 1
      simp only [mapGBALR4_one, eqGBALR1_zero, eqGBALR1_one, eqGBALR1_two, eqGBALR1_three]
      rw [eqGBALR1_br hc]; exact eqGBALR1_br hc
    · change mapGBALR4 k l c (eqGBALR1 c) 2 = eqGBALR1 c 2
      simp only [mapGBALR4_two, eqGBALR1_zero, eqGBALR1_one, eqGBALR1_two, eqGBALR1_three]
      rw [eqGBALR1_br hc, eqGBALR1_br hc]; ring
    · change mapGBALR4 k l c (eqGBALR1 c) 3 = eqGBALR1 c 3
      simp only [mapGBALR4_three, eqGBALR1_zero, eqGBALR1_one, eqGBALR1_two, eqGBALR1_three]
      rw [eqGBALR1_br hc, lmaUpdate_apply, div_eq_iff (by positivity)]
      have hsum : (r + (0 + r + r + r)) ^ 2 = 16 * r ^ 2 := by ring
      rw [hsum]; linear_combination -r * hr_sq

/-- `eqGBALR1_5 c` is an economically admissible boundary equilibrium of `mapGBALR5 k l c`. -/
theorem eqGBALR1_5_isEquilibrium (k l : ℝ) {c : ℝ} (hc : 0 < c) :
    IsEquilibrium (mapGBALR5 k l c) (eqGBALR1_5 c) := by
  obtain ⟨hnn, hsum, hfix4⟩ := eqGBALR1_isEquilibrium k l hc
  have hr5 : 0 ≤ bestResponse c (eqGBALR1 c 0 + eqGBALR1 c 1 + eqGBALR1 c 2 + eqGBALR1 c 3) := by
    simp only [eqGBALR1_zero, eqGBALR1_one, eqGBALR1_two, eqGBALR1_three, eqGBALR1_br hc]
    positivity
  rw [← r5Lift_eqGBALR1 hc]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> [exact hnn 0; exact hnn 1; exact hnn 2; exact hnn 3; exact hr5]
  · simp only [Fin.sum_univ_five, r5Lift, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [Fin.sum_univ_four] at hsum; linarith
  · rw [mapGBALR5_r5Lift_eq_r5Lift_mapGBALR4, hfix4]

/-- `eqGBALR2 c` is a strictly positive equilibrium of `mapGBALR4 k l c`. -/
theorem eqGBALR2_isPositiveEquilibrium (k l : ℝ) {c : ℝ} (hc : 0 < c) :
    IsPositiveEquilibrium (mapGBALR4 k l c) (eqGBALR2 c) := by
  refine ⟨eqGBALR2_pos hc, ?_⟩
  set s : ℝ := Real.sqrt (2 / (25 * c))
  have hs : 0 < s := by dsimp [s]; positivity
  have hs_sq : 25 * c * s ^ 2 = 2 := by
    dsimp [s]; rw [Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hc]
  ext i; fin_cases i
  · change mapGBALR4 k l c (eqGBALR2 c) 0 = eqGBALR2 c 0
    simp only [mapGBALR4_zero, eqGBALR2_zero, eqGBALR2_one, eqGBALR2_two, eqGBALR2_three]
    rw [eqGBALR2_br hc]
    change s + k * s * ((s + s + s + s) / (s + (s + s + s + s)) ^ 2 - 2 * c * s) = s
    have hmar : (s + s + s + s) / (s + (s + s + s + s)) ^ 2 - 2 * c * s = 0 := by
      rw [sub_eq_zero, div_eq_iff (pow_ne_zero 2 (by positivity))]
      linear_combination -2 * s * hs_sq
    rw [hmar]; ring
  · change mapGBALR4 k l c (eqGBALR2 c) 1 = eqGBALR2 c 1
    simp only [mapGBALR4_one, eqGBALR2_zero, eqGBALR2_one, eqGBALR2_two, eqGBALR2_three]
    rw [eqGBALR2_br hc, eqGBALR2_br hc]
  · change mapGBALR4 k l c (eqGBALR2 c) 2 = eqGBALR2 c 2
    simp only [mapGBALR4_two, eqGBALR2_zero, eqGBALR2_one, eqGBALR2_two, eqGBALR2_three]
    rw [eqGBALR2_br hc, eqGBALR2_br hc]; ring
  · change mapGBALR4 k l c (eqGBALR2 c) 3 = eqGBALR2 c 3
    simp only [mapGBALR4_three, eqGBALR2_zero, eqGBALR2_one, eqGBALR2_two, eqGBALR2_three]
    rw [eqGBALR2_br hc]
    change (2 * s + (s + s + s + s)) / (2 * (1 + c * (s + (s + s + s + s)) ^ 2)) = s
    rw [div_eq_iff (by positivity)]
    have hsum : (s + (s + s + s + s)) ^ 2 = 25 * s ^ 2 := by ring
    rw [hsum]; linear_combination -2 * s * hs_sq

/-- `eqGBALR2 c` is an economically admissible equilibrium of `mapGBALR4 k l c`. -/
theorem eqGBALR2_isEquilibrium (k l : ℝ) {c : ℝ} (hc : 0 < c) :
    IsEquilibrium (mapGBALR4 k l c) (eqGBALR2 c) :=
  (eqGBALR2_isPositiveEquilibrium k l hc).isEquilibrium

/-- `eqGBALR2_5 c` is a strictly positive equilibrium of `mapGBALR5 k l c`. -/
theorem eqGBALR2_5_isPositiveEquilibrium (k l : ℝ) {c : ℝ} (hc : 0 < c) :
    IsPositiveEquilibrium (mapGBALR5 k l c) (eqGBALR2_5 c) := by
  refine ⟨eqGBALR2_5_pos hc, ?_⟩
  rw [← r5Lift_eqGBALR2 hc, mapGBALR5_r5Lift_eq_r5Lift_mapGBALR4,
    (eqGBALR2_isPositiveEquilibrium k l hc).2]

/-- `eqGBALR2_5 c` is an economically admissible equilibrium of `mapGBALR5 k l c`. -/
theorem eqGBALR2_5_isEquilibrium (k l : ℝ) {c : ℝ} (hc : 0 < c) :
    IsEquilibrium (mapGBALR5 k l c) (eqGBALR2_5 c) :=
  (eqGBALR2_5_isPositiveEquilibrium k l hc).isEquilibrium

private lemma br_eq_rel {c q_i S : ℝ} (hc : 0 < c) (hS : 0 < S) (hbr : bestResponse c S = q_i) :
    q_i + S = q_i * (1 + 2 * c * (q_i + S) ^ 2) := by
  have hspec := bestResponse_spec hc hS; rw [hbr] at hspec; linarith

/-- Complete classification of economically admissible equilibria of `mapGBALR5 k l c` for
`k > 0`, `l > 0`, and `c > 0`. -/
theorem eqGBALR5_classification {k l c : ℝ} {q : Fin 5 → ℝ} (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < c) :
    IsEquilibrium (mapGBALR5 k l c) q ↔ q = eqGBALR1_5 c ∨ q = eqGBALR2_5 c := by
  refine ⟨fun ⟨hq_nonneg, hq_sum, hfix⟩ ↦ ?_, ?_⟩
  · set Q : ℝ := q 0 + q 1 + q 2 + q 3 + q 4
    have hQ_pos : 0 < Q := by simpa [Q, Fin.sum_univ_five, add_assoc] using hq_sum
    have hfix0 : gradientAdj k c (q 0) (q 1 + q 2 + q 3 + q 4) = q 0 := by
      simpa [mapGBALR5_zero] using congr_fun hfix 0
    have hfix1 : bestResponse c (q 0 + q 2 + q 3 + q 4) = q 1 := by
      simpa [mapGBALR5_one] using congr_fun hfix 1
    have hfix2 : (1 - l) * q 2 + l * bestResponse c (q 0 + q 1 + q 3 + q 4) = q 2 := by
      simpa [mapGBALR5_two] using congr_fun hfix 2
    have hfix3 : lmaUpdate c (q 3) (q 0 + q 1 + q 2 + q 4) = q 3 := by
      simpa [mapGBALR5_three] using congr_fun hfix 3
    have hfix4 : bestResponse c (q 0 + q 1 + q 2 + q 3) = q 4 := by
      have h4 := congr_fun hfix 4
      rwa [mapGBALR5_four, congr_fun hfix 0, congr_fun hfix 1,
        congr_fun hfix 2, congr_fun hfix 3] at h4
    have hbr2 : bestResponse c (q 0 + q 1 + q 3 + q 4) = q 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hl))
    have hrel3 : Q = q 3 * (1 + 2 * c * Q ^ 2) := by
      rw [lmaUpdate_apply, show q 3 + (q 0 + q 1 + q 2 + q 4) = Q by dsimp [Q]; ring] at hfix3
      have hmul := (div_eq_iff (by positivity : 2 * (1 + c * Q ^ 2) ≠ 0)).mp hfix3
      dsimp [Q] at hmul ⊢; linarith
    have hfac_pos : 0 < 1 + 2 * c * Q ^ 2 := by positivity
    have hq3_pos : 0 < q 3 := by nlinarith
    have hq1_pos : 0 < q 1 := by
      rw [← hfix1]; exact bestResponse_pos hc (by linarith [hq_nonneg 0, hq_nonneg 2, hq_nonneg 4])
    have hrel1 : Q = q 1 * (1 + 2 * c * Q ^ 2) := by
      have h := br_eq_rel hc (by linarith [hq_nonneg 0, hq_nonneg 2, hq_nonneg 4]) hfix1
      rwa [show q 1 + (q 0 + q 2 + q 3 + q 4) = Q by dsimp [Q]; ring] at h
    have hrel2 : Q = q 2 * (1 + 2 * c * Q ^ 2) := by
      have h := br_eq_rel hc (by linarith [hq_nonneg 0, hq_nonneg 1, hq_nonneg 4]) hbr2
      rwa [show q 2 + (q 0 + q 1 + q 3 + q 4) = Q by dsimp [Q]; ring] at h
    have hrel4 : Q = q 4 * (1 + 2 * c * Q ^ 2) := by
      have h := br_eq_rel hc (by linarith [hq_nonneg 0, hq_nonneg 1, hq_nonneg 2]) hfix4
      rwa [show q 4 + (q 0 + q 1 + q 2 + q 3) = Q by dsimp [Q]; ring] at h
    have h12 : q 1 = q 2 := mul_right_cancel₀ (ne_of_gt hfac_pos) (hrel1.symm.trans hrel2)
    have h13 : q 1 = q 3 := mul_right_cancel₀ (ne_of_gt hfac_pos) (hrel1.symm.trans hrel3)
    have h14 : q 1 = q 4 := mul_right_cancel₀ (ne_of_gt hfac_pos) (hrel1.symm.trans hrel4)
    by_cases hq0_zero : q 0 = 0
    · left
      have hQ4 : Q = 4 * q 1 := by dsimp [Q]; linarith
      have hsq : 32 * c * q 1 ^ 2 = 3 := by
        have h1 : 4 * q 1 = q 1 * (1 + 2 * c * (4 * q 1) ^ 2) := by simpa [hQ4] using hrel1
        have h2 : q 1 * (32 * c * q 1 ^ 2 - 3) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (ne_of_gt hq1_pos))
      have hq1_val : q 1 = Real.sqrt (3 / (32 * c)) := by
        rw [← Real.sqrt_sq hq1_pos.le]; congr 1; field_simp [ne_of_gt hc]; linarith
      ext i; fin_cases i <;> simp [hq0_zero, ← h12, ← h13, ← h14, hq1_val]
    · right
      have hq0_pos : 0 < q 0 := lt_of_le_of_ne (hq_nonneg 0) (Ne.symm hq0_zero)
      have hrel0 : Q = q 0 * (1 + 2 * c * Q ^ 2) := by
        rw [gradientAdj_apply] at hfix0
        have hprod : k * q 0 * ((q 1 + q 2 + q 3 + q 4) / (q 0 + (q 1 + q 2 + q 3 + q 4)) ^ 2 -
            2 * c * q 0) = 0 := by linarith
        have hbr : (q 1 + q 2 + q 3 + q 4) / Q ^ 2 - 2 * c * q 0 = 0 := by
          have h' := (mul_eq_zero.mp hprod).resolve_left (by positivity)
          rwa [show q 0 + (q 1 + q 2 + q 3 + q 4) = Q by dsimp [Q]; ring] at h'
        have h1 : q 1 + q 2 + q 3 + q 4 = 2 * c * q 0 * Q ^ 2 := by
          rw [← sub_eq_zero.mp hbr]; field_simp [ne_of_gt hQ_pos]
        dsimp [Q]; linarith
      have h01 : q 0 = q 1 := mul_right_cancel₀ (ne_of_gt hfac_pos) (hrel0.symm.trans hrel1)
      have hQ5 : Q = 5 * q 0 := by dsimp [Q]; linarith
      have hsq : 25 * c * q 0 ^ 2 = 2 := by
        have h1 : 5 * q 0 = q 0 * (1 + 2 * c * (5 * q 0) ^ 2) := by simpa [hQ5] using hrel0
        have h2 : 2 * q 0 * (25 * c * q 0 ^ 2 - 2) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by positivity))
      have hq0_val : q 0 = Real.sqrt (2 / (25 * c)) := by
        rw [← Real.sqrt_sq hq0_pos.le]; congr 1; field_simp [ne_of_gt hc]; linarith
      ext i; fin_cases i <;> simp [← h01, ← h12, ← h13, ← h14, hq0_val]
  · rintro (rfl | rfl)
    · exact eqGBALR1_5_isEquilibrium k l hc
    · exact eqGBALR2_5_isEquilibrium k l hc

/-- Complete classification of economically admissible equilibria of `mapGBALR4 k l c` for
`k > 0`, `l > 0`, and `c > 0`. -/
theorem eqGBALR4_classification {k l c : ℝ} {q : Fin 4 → ℝ} (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < c) :
    IsEquilibrium (mapGBALR4 k l c) q ↔ q = eqGBALR1 c ∨ q = eqGBALR2 c := by
  refine ⟨fun ⟨hq_nonneg, hq_sum, hfix4⟩ ↦ ?_, ?_⟩
  · have hsum4 : 0 < q 0 + q 1 + q 2 + q 3 := by
      simpa [Fin.sum_univ_four, add_assoc] using hq_sum
    have hr5_pos : 0 < bestResponse c (q 0 + q 1 + q 2 + q 3) := bestResponse_pos hc hsum4
    have hq5_eq : IsEquilibrium (mapGBALR5 k l c) (r5Lift c q) := by
      refine ⟨fun i ↦ ?_, ?_, ?_⟩
      · fin_cases i <;> simp [r5Lift, hq_nonneg 0, hq_nonneg 1, hq_nonneg 2, hq_nonneg 3,
          hr5_pos.le]
      · simp only [Fin.sum_univ_five, r5Lift, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linarith
      · rw [mapGBALR5_r5Lift_eq_r5Lift_mapGBALR4, hfix4]
    rcases (eqGBALR5_classification hk hl hc).mp hq5_eq with h1 | h2
    · left; ext i; fin_cases i <;> [exact congr_fun h1 0; exact congr_fun h1 1;
        exact congr_fun h1 2; exact congr_fun h1 3]
    · right; ext i; fin_cases i <;> [exact congr_fun h2 0; exact congr_fun h2 1;
        exact congr_fun h2 2; exact congr_fun h2 3]
  · rintro (rfl | rfl)
    · exact eqGBALR1_isEquilibrium k l hc
    · exact eqGBALR2_isEquilibrium k l hc

/-- Uniqueness of the positive equilibrium of `mapGBALR5 k l c` for `k > 0`, `l > 0`, `c > 0`. -/
theorem eqGBALR2_5_unique_positive {k l c : ℝ} {q : Fin 5 → ℝ} (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < c) (hq : IsPositiveEquilibrium (mapGBALR5 k l c) q) :
    q = eqGBALR2_5 c := by
  rcases (eqGBALR5_classification hk hl hc).mp hq.isEquilibrium with rfl | rfl
  · exact absurd (hq.1 0) (by simp)
  · rfl

/-- Uniqueness of the positive equilibrium of `mapGBALR4 k l c` for `k > 0`, `l > 0`, `c > 0`. -/
theorem eqGBALR2_unique_positive {k l c : ℝ} {q : Fin 4 → ℝ} (hk : 0 < k) (hl : 0 < l)
    (hc : 0 < c) (hq : IsPositiveEquilibrium (mapGBALR4 k l c) q) :
    q = eqGBALR2 c := by
  rcases (eqGBALR4_classification hk hl hc).mp hq.isEquilibrium with rfl | rfl
  · exact absurd (hq.1 0) (by simp)
  · rfl

/-! ### 5D $\leftrightarrow$ 4D Dynamical Stability Equivalence at $E_{GBALR}^2$ -/

private lemma continuous_r5Lift {c : ℝ} (hc : 0 < c) : Continuous (r5Lift c) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> [exact continuous_apply 0; exact continuous_apply 1;
    exact continuous_apply 2; exact continuous_apply 3; skip]
  exact (continuous_bestResponse hc).comp
    ((((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)).add
      (continuous_apply 3))

private lemma continuous_fin_init_5 : Continuous (Fin.init : (Fin 5 → ℝ) → (Fin 4 → ℝ)) :=
  continuous_pi fun i ↦ continuous_apply i.castSucc

/-- Continuity of `mapGBALR5 k l c` at the positive equilibrium `eqGBALR2_5 c` when `c > 0`. -/
theorem continuousAt_mapGBALR5_eqGBALR2_5 {k l c : ℝ} (hc : 0 < c) :
    ContinuousAt (mapGBALR5 k l c) (eqGBALR2_5 c) := by
  have hbr := continuous_bestResponse hc
  have hsum_ne :
      eqGBALR2_5 c 0 + (eqGBALR2_5 c 1 + eqGBALR2_5 c 2 + eqGBALR2_5 c 3 + eqGBALR2_5 c 4) ≠
        0 := by
    have h0 := eqGBALR2_5_pos hc 0; have h1 := eqGBALR2_5_pos hc 1
    have h2 := eqGBALR2_5_pos hc 2; have h3 := eqGBALR2_5_pos hc 3
    have h4 := eqGBALR2_5_pos hc 4; linarith
  have ha (i : Fin 5) : Continuous (fun q : Fin 5 → ℝ ↦ q i) := continuous_apply i
  have hc0 : ContinuousAt (fun q : Fin 5 → ℝ ↦ mapGBALR5 k l c q 0) (eqGBALR2_5 c) :=
    (ha 0).continuousAt.add <| (continuous_const.mul (ha 0)).continuousAt.mul <|
      (ContinuousAt.div (((((ha 1).add (ha 2)).add (ha 3)).add (ha 4)).continuousAt)
        ((((ha 0).add ((((ha 1).add (ha 2)).add (ha 3)).add (ha 4))).pow 2).continuousAt)
        (pow_ne_zero 2 hsum_ne)).sub (continuous_const.mul (ha 0)).continuousAt
  have hc1 : ContinuousAt (fun q : Fin 5 → ℝ ↦ mapGBALR5 k l c q 1) (eqGBALR2_5 c) :=
    (hbr.comp ((((ha 0).add (ha 2)).add (ha 3)).add (ha 4))).continuousAt
  have hc2 : ContinuousAt (fun q : Fin 5 → ℝ ↦ mapGBALR5 k l c q 2) (eqGBALR2_5 c) :=
    ((continuous_const.mul (ha 2)).add
      (continuous_const.mul (hbr.comp ((((ha 0).add (ha 1)).add (ha 3)).add (ha 4))))).continuousAt
  have hc3 : ContinuousAt (fun q : Fin 5 → ℝ ↦ mapGBALR5 k l c q 3) (eqGBALR2_5 c) :=
    ContinuousAt.div (((continuous_const.mul (ha 3)).add
      ((((ha 0).add (ha 1)).add (ha 2)).add (ha 4))).continuousAt)
      ((continuous_const.mul (continuous_const.add (continuous_const.mul
        (((ha 3).add ((((ha 0).add (ha 1)).add (ha 2)).add (ha 4))).pow 2)))).continuousAt)
      (by positivity)
  have hc4 : ContinuousAt (fun q : Fin 5 → ℝ ↦ mapGBALR5 k l c q 4) (eqGBALR2_5 c) :=
    hbr.continuousAt.comp (((hc0.add hc1).add hc2).add hc3)
  rw [continuousAt_pi]; intro i; fin_cases i <;> assumption

/-- For every `n : ℕ` and initial vector `q : Fin 5 → ℝ`, the `(n + 1)`-st iterate of
`mapGBALR5 k l c` projects via `Fin.init` to the `n`-th iterate of `mapGBALR4 k l c` starting
from `Fin.init (mapGBALR5 k l c q)`, with fifth coordinate equal to the rational best response. -/
theorem iterate_mapGBALR5_succ_init (k l c : ℝ) (q : Fin 5 → ℝ) (n : ℕ) :
    Fin.init ((mapGBALR5 k l c)^[n + 1] q) =
        (mapGBALR4 k l c)^[n] (Fin.init (mapGBALR5 k l c q)) ∧
      ((mapGBALR5 k l c)^[n + 1] q) 4 =
        bestResponse c (∑ i : Fin 4, (mapGBALR4 k l c)^[n] (Fin.init (mapGBALR5 k l c q)) i) := by
  induction n with
  | zero => refine ⟨rfl, ?_⟩; simp only [Function.iterate_zero, id_eq, Fin.sum_univ_four]; rfl
  | succ n ih =>
    obtain ⟨ih_init, ih_four⟩ := ih
    set x : Fin 5 → ℝ := (mapGBALR5 k l c)^[n + 1] q
    have hx4 : x 4 = bestResponse c (x 0 + x 1 + x 2 + x 3) := by
      rw [ih_four, ← ih_init, Fin.sum_univ_four]; rfl
    obtain ⟨hred, hlast⟩ := mapGBALR5_eq_mapGBALR4_of_r5 k l c x hx4
    rw [Function.iterate_succ_apply' (mapGBALR5 k l c) (n + 1) q]
    refine ⟨?_, ?_⟩
    · ext i
      change mapGBALR5 k l c x i.castSucc =
        (mapGBALR4 k l c)^[n + 1] (Fin.init (mapGBALR5 k l c q)) i
      rw [hred i, ih_init, ← Function.iterate_succ_apply' (mapGBALR4 k l c) n]
    · rw [hlast, ih_init]; simp_rw [← Function.iterate_succ_apply' (mapGBALR4 k l c) n]

private lemma iterate_mapGBALR5_r5Lift (k l c : ℝ) (u : Fin 4 → ℝ) (n : ℕ) :
    (mapGBALR5 k l c)^[n] (r5Lift c u) = r5Lift c ((mapGBALR4 k l c)^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      mapGBALR5_r5Lift_eq_r5Lift_mapGBALR4]

private lemma iterate_mapGBALR5_succ_eq_r5Lift (k l c : ℝ) (q : Fin 5 → ℝ) (n : ℕ) :
    (mapGBALR5 k l c)^[n + 1] q =
      r5Lift c ((mapGBALR4 k l c)^[n] (Fin.init (mapGBALR5 k l c q))) := by
  obtain ⟨hinit, hfour⟩ := iterate_mapGBALR5_succ_init k l c q n
  ext i; fin_cases i <;> [exact congr_fun hinit 0; exact congr_fun hinit 1;
    exact congr_fun hinit 2; exact congr_fun hinit 3; skip]
  change ((mapGBALR5 k l c)^[n + 1] q) 4 = _; rw [hfour, Fin.sum_univ_four]; rfl

private lemma tendsto_r5Lift_eqGBALR2 {c : ℝ} (hc : 0 < c) :
    Tendsto (r5Lift c) (𝓝 (eqGBALR2 c)) (𝓝 (eqGBALR2_5 c)) := by
  rw [← r5Lift_eqGBALR2 hc]; exact (continuous_r5Lift hc).continuousAt.tendsto

private lemma tendsto_fin_init_eqGBALR2_5 (c : ℝ) :
    Tendsto (Fin.init : (Fin 5 → ℝ) → (Fin 4 → ℝ)) (𝓝 (eqGBALR2_5 c)) (𝓝 (eqGBALR2 c)) := by
  have h : Fin.init (eqGBALR2_5 c) = eqGBALR2 c := by ext i; fin_cases i <;> rfl
  rw [← h]; exact continuous_fin_init_5.continuousAt.tendsto

private lemma tendsto_init_mapGBALR5 {k l c : ℝ} (hc : 0 < c) :
    Tendsto (fun q : Fin 5 → ℝ ↦ Fin.init (mapGBALR5 k l c q))
      (𝓝 (eqGBALR2_5 c)) (𝓝 (eqGBALR2 c)) :=
  (tendsto_fin_init_eqGBALR2_5 c).comp <| by
    have hc5 := (continuousAt_mapGBALR5_eqGBALR2_5 (k := k) (l := l) hc).tendsto
    rwa [(eqGBALR2_5_isPositiveEquilibrium k l hc).2] at hc5

/-- Lyapunov stability equivalence between `mapGBALR5 k l c` at `eqGBALR2_5 c` and
`mapGBALR4 k l c` at `eqGBALR2 c` for `c > 0`. -/
theorem isDiscreteLyapunovStable_mapGBALR5_iff {k l c : ℝ} (hc : 0 < c) :
    Dynamics.IsDiscreteLyapunovStable (mapGBALR5 k l c) (eqGBALR2_5 c) ↔
      Dynamics.IsDiscreteLyapunovStable (mapGBALR4 k l c) (eqGBALR2 c) := by
  rw [Dynamics.isDiscreteLyapunovStable_iff, Dynamics.isDiscreteLyapunovStable_iff]
  have h_lift := tendsto_r5Lift_eqGBALR2 hc
  have h_init := tendsto_init_mapGBALR5 (k := k) (l := l) hc
  constructor
  · intro h5 U hU
    obtain ⟨V5, hV5_mem, hV5_inv⟩ := h5 (Fin.init ⁻¹' U) (tendsto_fin_init_eqGBALR2_5 c hU)
    refine ⟨r5Lift c ⁻¹' V5, h_lift hV5_mem, fun u hu n ↦ ?_⟩
    have hn := hV5_inv (r5Lift c u) hu n
    rw [iterate_mapGBALR5_r5Lift] at hn
    simpa [Set.mem_preimage, fin_init_r5Lift] using hn
  · intro h4 U hU
    obtain ⟨V4, hV4_mem, hV4_inv⟩ := h4 (r5Lift c ⁻¹' U) (h_lift hU)
    refine ⟨U ∩ (fun q ↦ Fin.init (mapGBALR5 k l c q)) ⁻¹' V4,
      inter_mem hU (h_init hV4_mem), fun q hq n ↦ ?_⟩
    cases n with
    | zero => exact hq.1
    | succ m => rw [iterate_mapGBALR5_succ_eq_r5Lift]; exact hV4_inv _ hq.2 m

/-- Local asymptotic stability equivalence between `mapGBALR5 k l c` at `eqGBALR2_5 c` and
`mapGBALR4 k l c` at `eqGBALR2 c` for `c > 0`. -/
theorem isDiscreteLocallyAsymptoticallyStable_mapGBALR5_iff {k l c : ℝ} (hc : 0 < c) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBALR5 k l c) (eqGBALR2_5 c) ↔
      Dynamics.IsDiscreteLocallyAsymptoticallyStable (mapGBALR4 k l c) (eqGBALR2 c) := by
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_lyapunov_and_attr,
    Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_lyapunov_and_attr,
    isDiscreteLyapunovStable_mapGBALR5_iff hc]
  have h_lift := tendsto_r5Lift_eqGBALR2 hc
  have h_init := tendsto_init_mapGBALR5 (k := k) (l := l) hc
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨W5, hW5_mem, hW5_attr⟩
    refine ⟨r5Lift c ⁻¹' W5, h_lift hW5_mem, fun u hu ↦ ?_⟩
    have hcomp := (tendsto_fin_init_eqGBALR2_5 c).comp (hW5_attr (r5Lift c u) hu)
    convert hcomp using 1
    ext n; simp [iterate_mapGBALR5_r5Lift, fin_init_r5Lift]
  · rintro ⟨W4, hW4_mem, hW4_attr⟩
    refine ⟨(fun q ↦ Fin.init (mapGBALR5 k l c q)) ⁻¹' W4, h_init hW4_mem, fun q hq ↦ ?_⟩
    have hcomp := h_lift.comp (hW4_attr (Fin.init (mapGBALR5 k l c q)) hq)
    rw [← tendsto_add_atTop_iff_nat 1]
    convert hcomp using 1
    ext n; simp [iterate_mapGBALR5_succ_eq_r5Lift]

/-! ### True Jacobian vs. Paper's Displayed Jacobian at $E_{GBALR}^2$ -/

/-- True analytical Jacobian matrix $J_{GBALR}(E_{GBALR}^2)$ of `mapGBALR4 k l c` at
`eqGBALR2 c` (`main.tex` lines 777–783, correcting row 3 of line 791). -/
@[expose] noncomputable def jacobianGBALREq (k l c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1 - 31 * k * Real.sqrt (2 * c) / 56, -3 * k * Real.sqrt (2 * c) / 56,
      -3 * k * Real.sqrt (2 * c) / 56, -3 * k * Real.sqrt (2 * c) / 56],
    ![-75 / 784, 9 / 784, -75 / 784, -75 / 784],
    ![-75 * l / 784, -75 * l / 784, 1 - 775 * l / 784, -75 * l / 784],
    ![-5 / 56, -5 / 56, -5 / 56, 13 / 168]]

/-- Definitional unfolding of `jacobianGBALREq`. -/
theorem jacobianGBALREq_def :
    jacobianGBALREq = fun k l c ↦
      ![![1 - 31 * k * Real.sqrt (2 * c) / 56, -3 * k * Real.sqrt (2 * c) / 56,
          -3 * k * Real.sqrt (2 * c) / 56, -3 * k * Real.sqrt (2 * c) / 56],
        ![-75 / 784, 9 / 784, -75 / 784, -75 / 784],
        ![-75 * l / 784, -75 * l / 784, 1 - 775 * l / 784, -75 * l / 784],
        ![-5 / 56, -5 / 56, -5 / 56, 13 / 168]] := rfl

/-- Displayed Jacobian matrix $J_{GBALR}(E_{GBALR}^2)$ printed in `main.tex` lines 788–794. -/
@[expose] noncomputable def jacobianGBALRPaperEq (k l c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1 - 31 * k * Real.sqrt (2 * c) / 56, -3 * k * Real.sqrt (2 * c) / 56,
      -3 * k * Real.sqrt (2 * c) / 56, -3 * k * Real.sqrt (2 * c) / 56],
    ![-75 / 784, 9 / 784, -75 / 784, -75 / 784],
    ![0, 0, 1 - 25 * l / 28, 0],
    ![-5 / 56, -5 / 56, -5 / 56, 13 / 168]]

/-- Definitional unfolding of `jacobianGBALRPaperEq`. -/
theorem jacobianGBALRPaperEq_def :
    jacobianGBALRPaperEq = fun k l c ↦
      ![![1 - 31 * k * Real.sqrt (2 * c) / 56, -3 * k * Real.sqrt (2 * c) / 56,
          -3 * k * Real.sqrt (2 * c) / 56, -3 * k * Real.sqrt (2 * c) / 56],
        ![-75 / 784, 9 / 784, -75 / 784, -75 / 784],
        ![0, 0, 1 - 25 * l / 28, 0],
        ![-5 / 56, -5 / 56, -5 / 56, 13 / 168]] := rfl

private lemma sqrt_two_div_25_rel {c : ℝ} (hc : 0 < c) :
    c * Real.sqrt (2 / (25 * c)) = Real.sqrt (2 * c) / 5 ∧
      25 * c * (Real.sqrt (2 / (25 * c))) ^ 2 = 2 := by
  set s : ℝ := Real.sqrt (2 / (25 * c))
  have hs_sq : 25 * c * s ^ 2 = 2 := by
    dsimp [s]; rw [Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt hc]
  have hcs : c * s = Real.sqrt (2 * c) / 5 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ c * s), show (c * s) ^ 2 = (2 * c) / 25 by
      linear_combination (c / 25) * hs_sq, Real.sqrt_div (by positivity),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hcs, hs_sq⟩

/-- Total Fréchet derivative of `mapGBALR4 k l c` at `eqGBALR2 c` for `c > 0`, establishing that
the true Jacobian is `jacobianGBALREq k l c`. -/
theorem hasFDerivAt_mapGBALR4_eqGBALR2 (k l : ℝ) {c : ℝ} (hc : 0 < c) :
    HasFDerivAt (mapGBALR4 k l c) (Matrix.toLin' (jacobianGBALREq k l c)).toContinuousLinearMap
      (eqGBALR2 c) := by
  let p0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 4)
  let p1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 4)
  let p2 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (2 : Fin 4)
  let p3 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (3 : Fin 4)
  have hp0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 0) p0 (eqGBALR2 c) := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 1) p1 (eqGBALR2 c) := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 2) p2 (eqGBALR2 c) := p2.hasFDerivAt
  have hp3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ x 3) p3 (eqGBALR2 c) := p3.hasFDerivAt
  set s : ℝ := Real.sqrt (2 / (25 * c))
  have hs_pos : 0 < s := by dsimp [s]; positivity
  obtain ⟨hcs, hs_sq⟩ := sqrt_two_div_25_rel hc
  have hbr_deriv : HasStrictDerivAt (bestResponse c) (-3 / 28) (s + s + s + s) := by
    have hrel : 2 * c * (5 : ℝ) ^ 2 * s ^ 2 = (5 : ℝ) - 1 := by linarith
    have hd := hasStrictDerivAt_bestResponse_symm_eq (n := 5) hc hs_pos (by norm_num) hrel
    convert hd using 1 <;> ring
  have hr5_val : bestResponse c (eqGBALR2 c 0 + eqGBALR2 c 1 + eqGBALR2 c 2 + eqGBALR2 c 3) = s :=
    eqGBALR2_br hc
  have hr5 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ bestResponse c (x 0 + x 1 + x 2 + x 3))
      ((-3 / 28 : ℝ) • (((p0 + p1) + p2) + p3)) (eqGBALR2 c) := by
    have hd : HasDerivAt (bestResponse c) (-3 / 28)
        (eqGBALR2 c 0 + eqGBALR2 c 1 + eqGBALR2 c 2 + eqGBALR2 c 3) := by
      change HasDerivAt (bestResponse c) (-3 / 28) (s + s + s + s); exact hbr_deriv.hasDerivAt
    exact hd.comp_hasFDerivAt (eqGBALR2 c) (((hp0.add hp1).add hp2).add hp3)
  have hcoord0 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ mapGBALR4 k l c x 0)
      ((1 - 31 * k * Real.sqrt (2 * c) / 56) • p0 +
        (-3 * k * Real.sqrt (2 * c) / 56) • (p1 + p2 + p3)) (eqGBALR2 c) := by
    have harg0 :
        ((((fun x : Fin 4 → ℝ ↦ x 1) + (fun x : Fin 4 → ℝ ↦ x 2)) +
            (fun x : Fin 4 → ℝ ↦ x 3)) +
          fun x : Fin 4 → ℝ ↦ bestResponse c (x 0 + x 1 + x 2 + x 3)) (eqGBALR2 c) =
          s + s + s + s := by simp only [Pi.add_apply]; rw [hr5_val]; rfl
    have hg := hasFDerivAt_gradientAdj (k := k) (c := c) hp0 (((hp1.add hp2).add hp3).add hr5)
      (by simp only [eqGBALR2_zero]; rw [harg0]; change s + (s + s + s + s) ≠ 0; positivity)
    convert hg using 1
    · ext x; simp [mapGBALR4_zero]
    · simp only [eqGBALR2_zero]; rw [harg0]
      have h5s3 : (s + (s + s + s + s)) ^ 3 ≠ 0 := by positivity
      have ha : 1 + k * (s + s + s + s) * ((s + s + s + s - s) / (s + (s + s + s + s)) ^ 3) -
          4 * c * k * s = 1 - 14 * k * Real.sqrt (2 * c) / 25 := by
        have h1 : (s + s + s + s) * ((s + s + s + s - s) / (s + (s + s + s + s)) ^ 3) =
            (6 / 5) * (c * s) := by
          rw [← mul_div_assoc, div_eq_iff h5s3]
          calc (s + s + s + s) * (s + s + s + s - s) = 12 * s ^ 2 := by ring
            _ = 6 * (25 * c * s ^ 2) * s ^ 2 := by rw [hs_sq]; ring
            _ = (6 / 5) * (c * s) * (s + (s + s + s + s)) ^ 3 := by ring
        calc 1 + k * (s + s + s + s) * ((s + s + s + s - s) / (s + (s + s + s + s)) ^ 3) -
              4 * c * k * s = 1 + k * ((6 / 5) * (c * s)) - 4 * k * (c * s) := by
                rw [mul_assoc k, h1]; ring
          _ = 1 - 14 * k * Real.sqrt (2 * c) / 25 := by rw [hcs]; ring
      have hb : k * s * ((s - (s + s + s + s)) / (s + (s + s + s + s)) ^ 3) =
          -3 * k * Real.sqrt (2 * c) / 50 := by
        have h1 : s * ((s - (s + s + s + s)) / (s + (s + s + s + s)) ^ 3) =
            -(3 / 10) * (c * s) := by
          rw [← mul_div_assoc, div_eq_iff h5s3]
          calc s * (s - (s + s + s + s)) = -3 * s ^ 2 := by ring
            _ = -(3 / 2) * (25 * c * s ^ 2) * s ^ 2 := by rw [hs_sq]; ring
            _ = -(3 / 10) * (c * s) * (s + (s + s + s + s)) ^ 3 := by ring
        calc k * s * ((s - (s + s + s + s)) / (s + (s + s + s + s)) ^ 3)
              = k * (-(3 / 10) * (c * s)) := by rw [mul_assoc, h1]
          _ = -3 * k * Real.sqrt (2 * c) / 50 := by rw [hcs]; ring
      rw [ha, hb]; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hcoord1 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ mapGBALR4 k l c x 1)
      ((-3 / 28 : ℝ) • (((p0 + p2) + p3) + (-3 / 28 : ℝ) • (((p0 + p1) + p2) + p3)))
      (eqGBALR2 c) := by
    have hd : HasDerivAt (bestResponse c) (-3 / 28)
        (eqGBALR2 c 0 + eqGBALR2 c 2 + eqGBALR2 c 3 +
          bestResponse c (eqGBALR2 c 0 + eqGBALR2 c 1 + eqGBALR2 c 2 + eqGBALR2 c 3)) := by
      rw [show eqGBALR2 c 0 + eqGBALR2 c 2 + eqGBALR2 c 3 +
          bestResponse c (eqGBALR2 c 0 + eqGBALR2 c 1 + eqGBALR2 c 2 + eqGBALR2 c 3) =
          s + s + s + s by rw [hr5_val]; rfl]
      exact hbr_deriv.hasDerivAt
    convert hd.comp_hasFDerivAt (eqGBALR2 c) (((hp0.add hp2).add hp3).add hr5) using 1
    ext x; simp [mapGBALR4_one]
  have hcoord2 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ mapGBALR4 k l c x 2)
      ((1 - l) • p2 +
        l • ((-3 / 28 : ℝ) • (((p0 + p1) + p3) + (-3 / 28 : ℝ) • (((p0 + p1) + p2) + p3))))
      (eqGBALR2 c) := by
    have hd : HasDerivAt (bestResponse c) (-3 / 28)
        (eqGBALR2 c 0 + eqGBALR2 c 1 + eqGBALR2 c 3 +
          bestResponse c (eqGBALR2 c 0 + eqGBALR2 c 1 + eqGBALR2 c 2 + eqGBALR2 c 3)) := by
      rw [show eqGBALR2 c 0 + eqGBALR2 c 1 + eqGBALR2 c 3 +
          bestResponse c (eqGBALR2 c 0 + eqGBALR2 c 1 + eqGBALR2 c 2 + eqGBALR2 c 3) =
          s + s + s + s by rw [hr5_val]; rfl]
      exact hbr_deriv.hasDerivAt
    convert (hp2.const_mul (1 - l)).add
      ((hd.comp_hasFDerivAt (eqGBALR2 c) (((hp0.add hp1).add hp3).add hr5)).const_mul l) using 1
    ext x; simp [mapGBALR4_two]
  have hcoord3 : HasFDerivAt (fun x : Fin 4 → ℝ ↦ mapGBALR4 k l c x 3)
      ((13 / 168 : ℝ) • p3 + (-5 / 56 : ℝ) • (p0 + p1 + p2)) (eqGBALR2 c) := by
    have harg :
        ((((fun x : Fin 4 → ℝ ↦ x 0) + (fun x : Fin 4 → ℝ ↦ x 1)) +
            (fun x : Fin 4 → ℝ ↦ x 2)) +
          fun x : Fin 4 → ℝ ↦ bestResponse c (x 0 + x 1 + x 2 + x 3)) (eqGBALR2 c) =
          s + s + s + s := by simp only [Pi.add_apply]; rw [hr5_val]; rfl
    have hlma := hasFDerivAt_lmaUpdate (c := c) hp3 (((hp0.add hp1).add hp2).add hr5) (by
      simp only [eqGBALR2_three]; rw [harg]; change 1 + c * (s + (s + s + s + s)) ^ 2 ≠ 0
      positivity)
    convert hlma using 1
    · ext x; simp [mapGBALR4_three]
    · simp only [eqGBALR2_three]; rw [harg]
      have hs4 : (25 * c * s ^ 2) ^ 2 = 4 := by rw [hs_sq]; norm_num
      have ha : (1 + c * (s + (s + s + s + s)) ^ 2 -
            c * (2 * s + (s + s + s + s)) * (s + (s + s + s + s))) /
            (1 + c * (s + (s + s + s + s)) ^ 2) ^ 2 = 1 / 15 := by
        rw [div_eq_div_iff (by positivity) (by norm_num)]
        have hexp : 15 * (1 + c * (s + (s + s + s + s)) ^ 2 -
              c * (2 * s + (s + s + s + s)) * (s + (s + s + s + s))) -
            1 * (1 + c * (s + (s + s + s + s)) ^ 2) ^ 2 =
            14 - 5 * (25 * c * s ^ 2) - (25 * c * s ^ 2) ^ 2 := by ring
        linarith [hs_sq, hs4]
      have hb : (1 + c * (s + (s + s + s + s)) ^ 2 -
            2 * c * (2 * s + (s + s + s + s)) * (s + (s + s + s + s))) /
            (2 * (1 + c * (s + (s + s + s + s)) ^ 2) ^ 2) = -1 / 10 := by
        rw [div_eq_div_iff (by positivity) (by norm_num)]
        have hexp : 10 * (1 + c * (s + (s + s + s + s)) ^ 2 -
              2 * c * (2 * s + (s + s + s + s)) * (s + (s + s + s + s))) -
            (-1) * (2 * (1 + c * (s + (s + s + s + s)) ^ 2) ^ 2) =
            12 - 10 * (25 * c * s ^ 2) + 2 * (25 * c * s ^ 2) ^ 2 := by ring
        linarith [hs_sq, hs4]
      rw [ha, hb]; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hpi : HasFDerivAt (mapGBALR4 k l c)
      (ContinuousLinearMap.pi ![
        (1 - 31 * k * Real.sqrt (2 * c) / 56) • p0 +
          (-3 * k * Real.sqrt (2 * c) / 56) • (p1 + p2 + p3),
        (-3 / 28 : ℝ) • (((p0 + p2) + p3) + (-3 / 28 : ℝ) • (((p0 + p1) + p2) + p3)),
        (1 - l) • p2 +
          l • ((-3 / 28 : ℝ) • (((p0 + p1) + p3) + (-3 / 28 : ℝ) • (((p0 + p1) + p2) + p3))),
        (13 / 168 : ℝ) • p3 + (-5 / 56 : ℝ) • (p0 + p1 + p2)]) (eqGBALR2 c) := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · simpa using hcoord0
    · simpa using hcoord1
    · simpa using hcoord2
    · simpa using hcoord3
  convert hpi using 1
  ext v i; rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  dsimp [Matrix.mulVec, dotProduct, p0, p1, p2, p3, jacobianGBALREq]
  fin_cases i <;> simp [Fin.sum_univ_four] <;> ring

end Papers.arxiv_2112_13844
