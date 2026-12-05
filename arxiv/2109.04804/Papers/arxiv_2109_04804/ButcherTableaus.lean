module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Zeifang, Jochen Schuetz,
   "Two-derivative deferred correction time discretization for the discontinuous Galerkin
   method", arXiv:2109.04804 (v1), https://arxiv.org/abs/2109.04804, DOI:
   https://doi.org/10.1016/j.jcp.2022.111353. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.HermiteBirkhoff.Convergence
public import PaperLib.NumericalAnalysis.TimeIntegration.TwoDerivativeRungeKutta.HermiteBirkhoff

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Butcher Tableaus of the Limiting Hermite–Birkhoff Runge–Kutta Methods

Formalization of the two-derivative Butcher tableaus `(c, B^(1), B^(2))` of the limiting
Hermite–Birkhoff Runge–Kutta methods in `arXiv:2109.04804v1`:

* `butcher4`: 2-stage, 4th-order tableau (`q = 4`, `s = 2`); equals
  `HermiteBirkhoff.hermiteTwoStageTableau`.
* `butcher6`: 3-stage, 6th-order tableau (`q = 6`, `s = 3`).
* `butcher8`: 4-stage, 8th-order tableau (`q = 8`, `s = 4`).

For each tableau we verify its boundary/FSAL node properties (`IsZeroInitialNode`,
`IsExplicitFirstStage`, `IsTerminalUnitNode`), strict node monotonicity, exact two-derivative
quadrature order (`HasQuadratureOrder q`), polynomial integration exactness up to degree `q - 1`,
sharpness (`¬ HasQuadratureOrder (q + 1)`), canonical identification with the unique maximal-order
collocation tableau `NumericalAnalysis.TwoDerivativeButcherTableau.hermiteBirkhoff`, and explicit
node and row-sum norms.

## Main declarations

* `Papers.arxiv_2109_04804.butcher4`, `Papers.arxiv_2109_04804.butcher6`,
  `Papers.arxiv_2109_04804.butcher8`.
* `Papers.arxiv_2109_04804.butcher4_structural`,
  `Papers.arxiv_2109_04804.butcher6_structural`,
  `Papers.arxiv_2109_04804.butcher8_structural`,
  `Papers.arxiv_2109_04804.strictMono_butcher4_nodes`,
  `Papers.arxiv_2109_04804.strictMono_butcher6_nodes`,
  `Papers.arxiv_2109_04804.strictMono_butcher8_nodes`.
* `Papers.arxiv_2109_04804.butcher4_hasQuadratureOrder_four`,
  `Papers.arxiv_2109_04804.not_butcher4_hasQuadratureOrder_five`,
  `Papers.arxiv_2109_04804.butcher6_hasQuadratureOrder_six`,
  `Papers.arxiv_2109_04804.not_butcher6_hasQuadratureOrder_seven`,
  `Papers.arxiv_2109_04804.butcher8_hasQuadratureOrder_eight`,
  `Papers.arxiv_2109_04804.not_butcher8_hasQuadratureOrder_nine`.
* `Papers.arxiv_2109_04804.eq_ofButcherTableau_hermiteBirkhoff_of_hasQuadratureOrder`,
  `Papers.arxiv_2109_04804.butcher_eq_hermiteBirkhoff`,
  `Papers.arxiv_2109_04804.butcher4_integral_poly`,
  `Papers.arxiv_2109_04804.butcher6_integral_poly`,
  `Papers.arxiv_2109_04804.butcher8_integral_poly`,
  `Papers.arxiv_2109_04804.butcher4_maxNodeNorm`,
  `Papers.arxiv_2109_04804.butcher6_maxNodeNorm`,
  `Papers.arxiv_2109_04804.butcher8_maxNodeNorm`,
  `Papers.arxiv_2109_04804.butcher_rowSumNorm_bounds`.

## Source correspondence

* `Appendix.tex` (Section "Butcher Tables of the Limiting Hermite-Birkhoff Runge-Kutta Methods",
  `arXiv:2109.04804v1`):
  - `\label{eq:butcher4}` (`Appendix.tex:5–18`): `butcher4`, `butcher4_structural`,
    `butcher4_hasQuadratureOrder_four`, `not_butcher4_hasQuadratureOrder_five`,
    `butcher4_integral_poly`, `butcher4_maxNodeNorm`.
  - `\label{eq:butcher6}` (`Appendix.tex:20–35`): `butcher6`, `butcher6_structural`,
    `butcher6_hasQuadratureOrder_six`, `not_butcher6_hasQuadratureOrder_seven`,
    `butcher6_integral_poly`, `butcher6_maxNodeNorm`.
  - `\label{eq:butcher8}` (`Appendix.tex:37–54`): `butcher8`, `butcher8_structural`,
    `butcher8_hasQuadratureOrder_eight`, `not_butcher8_hasQuadratureOrder_nine`,
    `butcher8_integral_poly`, `butcher8_maxNodeNorm`, `butcher_eq_hermiteBirkhoff`,
    `butcher_rowSumNorm_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04804

open scoped BigOperators Polynomial

/-! ### Tableau definitions -/

/-- Fourth-order (`q = 4`), two-stage (`s = 2`) two-derivative Hermite–Birkhoff tableau on nodes
`![0, 1]`. -/
noncomputable def butcher4 : HermiteBirkhoff.TwoDerivTableau 2 where
  nodes := ![(0 : ℝ), 1]
  weights1 := Matrix.of ![![(0 : ℝ), 0], ![1 / 2, 1 / 2]]
  weights2 := Matrix.of ![![(0 : ℝ), 0], ![1 / 12, -(1 / 12)]]

lemma butcher4_def :
    butcher4 =
      ⟨![(0 : ℝ), 1],
       Matrix.of ![![(0 : ℝ), 0], ![1 / 2, 1 / 2]],
       Matrix.of ![![(0 : ℝ), 0], ![1 / 12, -(1 / 12)]]⟩ := rfl

/-- Identification of `butcher4` with `HermiteBirkhoff.hermiteTwoStageTableau`. -/
theorem butcher4_eq_hermiteTwoStageTableau :
    butcher4 = HermiteBirkhoff.hermiteTwoStageTableau := by
  have h := HermiteBirkhoff.witness_hermiteTwoStageTableau_order_four
  have hnodes₁ : butcher4.nodes = ![(0 : ℝ), 1] := rfl
  have hnodes₂ : HermiteBirkhoff.hermiteTwoStageTableau.nodes = ![(0 : ℝ), 1] := by
    ext i
    fin_cases i
    · exact h.1
    · exact h.2.2.1
  have hc : Function.Injective ![(0 : ℝ), 1] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hQ₁ : butcher4.HasQuadratureOrder 4 := by
    intro l k hk
    fin_cases l <;> interval_cases k <;> simp [butcher4, Fin.sum_univ_two] <;> norm_num
  have hQ₂ : HermiteBirkhoff.hermiteTwoStageTableau.HasQuadratureOrder 4 := h.2.2.2
  let B₁ : NumericalAnalysis.TwoDerivativeButcherTableau 2 :=
    ⟨butcher4.weights1, butcher4.weights2, 0, 0, butcher4.nodes⟩
  let B₂ : NumericalAnalysis.TwoDerivativeButcherTableau 2 :=
    ⟨HermiteBirkhoff.hermiteTwoStageTableau.weights1,
      HermiteBirkhoff.hermiteTwoStageTableau.weights2, 0, 0,
      HermiteBirkhoff.hermiteTwoStageTableau.nodes⟩
  have hTB₁ : HermiteBirkhoff.TwoDerivTableau.ofButcherTableau B₁ = butcher4 := by
    ext <;> rfl
  have hTB₂ : HermiteBirkhoff.TwoDerivTableau.ofButcherTableau B₂ =
      HermiteBirkhoff.hermiteTwoStageTableau := by
    ext <;> rfl
  have hS₁ : B₁.HasStageOrder (2 * 2) :=
    HermiteBirkhoff.TwoDerivTableau.hasQuadratureOrder_ofButcherTableau_iff.mp (hTB₁ ▸ hQ₁)
  have hS₂ : B₂.HasStageOrder (2 * 2) :=
    HermiteBirkhoff.TwoDerivTableau.hasQuadratureOrder_ofButcherTableau_iff.mp (hTB₂ ▸ hQ₂)
  obtain ⟨h1₁, h2₁⟩ :=
    NumericalAnalysis.TwoDerivativeButcherTableau.eq_hermiteBirkhoff_matrix_of_hasStageOrder
      hnodes₁ hc hS₁
  obtain ⟨h1₂, h2₂⟩ :=
    NumericalAnalysis.TwoDerivativeButcherTableau.eq_hermiteBirkhoff_matrix_of_hasStageOrder
      hnodes₂ hc hS₂
  ext i j
  · exact congrFun (hnodes₁.trans hnodes₂.symm) i
  · exact congrFun (congrFun (h1₁.trans h1₂.symm) i) j
  · exact congrFun (congrFun (h2₁.trans h2₂.symm) i) j

/-- Sixth-order (`q = 6`), three-stage (`s = 3`) two-derivative Hermite–Birkhoff tableau on
equidistant nodes `![0, 1 / 2, 1]`. -/
noncomputable def butcher6 : HermiteBirkhoff.TwoDerivTableau 3 where
  nodes := ![(0 : ℝ), 1 / 2, 1]
  weights1 := Matrix.of
    ![![(0 : ℝ), 0, 0],
      ![101 / 480, 8 / 30, 55 / 2400],
      ![7 / 30, 16 / 30, 7 / 30]]
  weights2 := Matrix.of
    ![![(0 : ℝ), 0, 0],
      ![65 / 4800, -(25 / 600), -(25 / 8000)],
      ![5 / 300, 0, -(5 / 300)]]

/-- Eighth-order (`q = 8`), four-stage (`s = 4`) two-derivative Hermite–Birkhoff tableau on
equidistant nodes `![0, 1 / 3, 2 / 3, 1]`. -/
noncomputable def butcher8 : HermiteBirkhoff.TwoDerivTableau 4 where
  nodes := ![(0 : ℝ), 1 / 3, 2 / 3, 1]
  weights1 := Matrix.of
    ![![(0 : ℝ), 0, 0, 0],
      ![6893 / 54432, 313 / 2016, 89 / 2016, 397 / 54432],
      ![223 / 1701, 20 / 63, 13 / 63, 20 / 1701],
      ![31 / 224, 81 / 224, 81 / 224, 31 / 224]]
  weights2 := Matrix.of
    ![![(0 : ℝ), 0, 0, 0],
      ![1283 / 272160, -(851 / 30240), -(269 / 30240), -(163 / 272160)],
      ![43 / 8505, -(16 / 945), -(19 / 945), -(8 / 8505)],
      ![19 / 3360, -(9 / 1120), 9 / 1120, -(19 / 3360)]]

/-! ### Component lemmas -/

@[simp] theorem butcher4_nodes_zero : butcher4.nodes 0 = 0 := rfl
@[simp] theorem butcher4_nodes_one : butcher4.nodes 1 = 1 := rfl
@[simp] theorem butcher4_weights1_one_zero : butcher4.weights1 1 0 = 1 / 2 := rfl
@[simp] theorem butcher4_weights1_one_one : butcher4.weights1 1 1 = 1 / 2 := rfl
@[simp] theorem butcher4_weights2_one_zero : butcher4.weights2 1 0 = 1 / 12 := rfl
@[simp] theorem butcher4_weights2_one_one : butcher4.weights2 1 1 = -(1 / 12) := rfl

@[simp] theorem butcher6_nodes_zero : butcher6.nodes 0 = 0 := rfl
@[simp] theorem butcher6_nodes_one : butcher6.nodes 1 = 1 / 2 := rfl
@[simp] theorem butcher6_nodes_two : butcher6.nodes 2 = 1 := rfl

@[simp] theorem butcher8_nodes_zero : butcher8.nodes 0 = 0 := rfl
@[simp] theorem butcher8_nodes_one : butcher8.nodes 1 = 1 / 3 := rfl
@[simp] theorem butcher8_nodes_two : butcher8.nodes 2 = 2 / 3 := rfl
@[simp] theorem butcher8_nodes_three : butcher8.nodes 3 = 1 := rfl

/-! ### Structural properties (`IsZeroInitialNode`, `IsExplicitFirstStage`, `IsTerminalUnitNode`) -/

/-- Structural properties of `butcher4`: zero initial node, explicit first stage, and terminal
unit node. -/
theorem butcher4_structural :
    butcher4.IsZeroInitialNode ∧
      butcher4.IsExplicitFirstStage ∧
      butcher4.IsTerminalUnitNode := by
  refine ⟨rfl, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, rfl⟩
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl

/-- Structural properties of `butcher6`: zero initial node, explicit first stage, and terminal
unit node. -/
theorem butcher6_structural :
    butcher6.IsZeroInitialNode ∧
      butcher6.IsExplicitFirstStage ∧
      butcher6.IsTerminalUnitNode := by
  refine ⟨rfl, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, rfl⟩
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl

/-- Structural properties of `butcher8`: zero initial node, explicit first stage, and terminal
unit node. -/
theorem butcher8_structural :
    butcher8.IsZeroInitialNode ∧
      butcher8.IsExplicitFirstStage ∧
      butcher8.IsTerminalUnitNode := by
  refine ⟨rfl, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, rfl⟩
  · fin_cases j <;> rfl
  · fin_cases j <;> rfl

/-- Nodes of `butcher4` are strictly increasing on `Fin 2`. -/
theorem strictMono_butcher4_nodes : StrictMono butcher4.nodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [butcher4]

/-- Nodes of `butcher6` are strictly increasing on `Fin 3`. -/
theorem strictMono_butcher6_nodes : StrictMono butcher6.nodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [butcher6]
  norm_num

/-- Nodes of `butcher8` are strictly increasing on `Fin 4`. -/
theorem strictMono_butcher8_nodes : StrictMono butcher8.nodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [butcher8] <;> norm_num

/-! ### Exact quadrature order verification, collocation uniqueness, and sharpness -/

/-- Exact order-4 quadrature for `butcher4`. -/
theorem butcher4_hasQuadratureOrder_four : butcher4.HasQuadratureOrder 4 := by
  rw [butcher4_eq_hermiteTwoStageTableau]
  exact HermiteBirkhoff.witness_hermiteTwoStageTableau_order_four.2.2.2

/-- Sharpness of `butcher4`: fails quadrature order `5`. -/
theorem not_butcher4_hasQuadratureOrder_five : ¬ butcher4.HasQuadratureOrder 5 := by
  rw [butcher4_eq_hermiteTwoStageTableau]
  exact HermiteBirkhoff.witness_not_hermiteTwoStageTableau_order_five

/-- Exact order-6 quadrature for `butcher6`. -/
theorem butcher6_hasQuadratureOrder_six : butcher6.HasQuadratureOrder 6 := by
  intro l k hk
  fin_cases l <;> interval_cases k <;>
    simp [butcher6, Fin.sum_univ_three] <;> norm_num

/-- Sharpness of `butcher6`: fails quadrature order `7` at stage `1` (`k = 6`). -/
theorem not_butcher6_hasQuadratureOrder_seven : ¬ butcher6.HasQuadratureOrder 7 := by
  intro h
  have h6 := h 1 6 (by omega)
  simp [butcher6, Fin.sum_univ_three] at h6
  norm_num at h6

/-- Exact order-8 quadrature for `butcher8`. -/
theorem butcher8_hasQuadratureOrder_eight : butcher8.HasQuadratureOrder 8 := by
  intro l k hk
  fin_cases l <;> interval_cases k <;>
    simp [butcher8, Fin.sum_univ_four] <;> norm_num

/-- Sharpness of `butcher8`: fails quadrature order `9` at stage `1` (`k = 8`). -/
theorem not_butcher8_hasQuadratureOrder_nine : ¬ butcher8.HasQuadratureOrder 9 := by
  intro h
  have h8 := h 1 8 (by omega)
  simp [butcher8, Fin.sum_univ_four] at h8
  norm_num at h8

/-- Any `s`-stage two-derivative tableau `T` on pairwise distinct nodes `c` achieving maximal
quadrature order `2 * s` coincides with the projected Hermite–Birkhoff collocation tableau
`HermiteBirkhoff.TwoDerivTableau.ofButcherTableau (TwoDerivativeButcherTableau.hermiteBirkhoff c)`.
-/
theorem eq_ofButcherTableau_hermiteBirkhoff_of_hasQuadratureOrder {s : ℕ}
    {T : HermiteBirkhoff.TwoDerivTableau s} {c : Fin s → ℝ} (hnodes : T.nodes = c)
    (hc : Function.Injective c) (hQ : T.HasQuadratureOrder (2 * s)) :
    T = HermiteBirkhoff.TwoDerivTableau.ofButcherTableau
      (NumericalAnalysis.TwoDerivativeButcherTableau.hermiteBirkhoff c) := by
  let B : NumericalAnalysis.TwoDerivativeButcherTableau s :=
    ⟨T.weights1, T.weights2, 0, 0, T.nodes⟩
  have hTB : HermiteBirkhoff.TwoDerivTableau.ofButcherTableau B = T := by
    ext <;> rfl
  have hS : B.HasStageOrder (2 * s) :=
    HermiteBirkhoff.TwoDerivTableau.hasQuadratureOrder_ofButcherTableau_iff.mp (hTB ▸ hQ)
  obtain ⟨h1, h2⟩ :=
    NumericalAnalysis.TwoDerivativeButcherTableau.eq_hermiteBirkhoff_matrix_of_hasStageOrder
      hnodes hc hS
  ext i j
  · exact congrFun hnodes i
  · exact congrFun (congrFun h1 i) j
  · exact congrFun (congrFun h2 i) j

/-- Canonical collocation characterization: `butcher4`, `butcher6`, and `butcher8` are the unique
maximal-order limiting Hermite–Birkhoff Runge–Kutta collocation tableaus on equidistant nodes
`![0, 1]`, `![0, 1 / 2, 1]`, and `![0, 1 / 3, 2 / 3, 1]`. -/
theorem butcher_eq_hermiteBirkhoff :
    butcher4 = HermiteBirkhoff.TwoDerivTableau.ofButcherTableau
      (NumericalAnalysis.TwoDerivativeButcherTableau.hermiteBirkhoff ![(0 : ℝ), 1]) ∧
    butcher6 = HermiteBirkhoff.TwoDerivTableau.ofButcherTableau
      (NumericalAnalysis.TwoDerivativeButcherTableau.hermiteBirkhoff ![(0 : ℝ), 1 / 2, 1]) ∧
    butcher8 = HermiteBirkhoff.TwoDerivTableau.ofButcherTableau
      (NumericalAnalysis.TwoDerivativeButcherTableau.hermiteBirkhoff
        ![(0 : ℝ), 1 / 3, 2 / 3, 1]) :=
  ⟨eq_ofButcherTableau_hermiteBirkhoff_of_hasQuadratureOrder rfl
    strictMono_butcher4_nodes.injective butcher4_hasQuadratureOrder_four,
   eq_ofButcherTableau_hermiteBirkhoff_of_hasQuadratureOrder rfl
    strictMono_butcher6_nodes.injective butcher6_hasQuadratureOrder_six,
   eq_ofButcherTableau_hermiteBirkhoff_of_hasQuadratureOrder rfl
    strictMono_butcher8_nodes.injective butcher8_hasQuadratureOrder_eight⟩

/-- Exact polynomial quadrature for `butcher4` up to degree `3`. -/
theorem butcher4_integral_poly (l : Fin 2) {p : ℝ[X]} (hp : p.natDegree < 4) :
    ∑ j : Fin 2, butcher4.weights1 l j * p.eval (butcher4.nodes j) +
        ∑ j : Fin 2, butcher4.weights2 l j * p.derivative.eval (butcher4.nodes j) =
      ∫ τ in (0 : ℝ)..(butcher4.nodes l), p.eval τ :=
  (HermiteBirkhoff.TwoDerivTableau.hasRowQuadratureOrder_iff_integral_poly.mp
    (butcher4_hasQuadratureOrder_four l)) p hp

/-- Exact polynomial quadrature for `butcher6` up to degree `5`. -/
theorem butcher6_integral_poly (l : Fin 3) {p : ℝ[X]} (hp : p.natDegree < 6) :
    ∑ j : Fin 3, butcher6.weights1 l j * p.eval (butcher6.nodes j) +
        ∑ j : Fin 3, butcher6.weights2 l j * p.derivative.eval (butcher6.nodes j) =
      ∫ τ in (0 : ℝ)..(butcher6.nodes l), p.eval τ :=
  (HermiteBirkhoff.TwoDerivTableau.hasRowQuadratureOrder_iff_integral_poly.mp
    (butcher6_hasQuadratureOrder_six l)) p hp

/-- Exact polynomial quadrature for `butcher8` up to degree `7`. -/
theorem butcher8_integral_poly (l : Fin 4) {p : ℝ[X]} (hp : p.natDegree < 8) :
    ∑ j : Fin 4, butcher8.weights1 l j * p.eval (butcher8.nodes j) +
        ∑ j : Fin 4, butcher8.weights2 l j * p.derivative.eval (butcher8.nodes j) =
      ∫ τ in (0 : ℝ)..(butcher8.nodes l), p.eval τ :=
  (HermiteBirkhoff.TwoDerivTableau.hasRowQuadratureOrder_iff_integral_poly.mp
    (butcher8_hasQuadratureOrder_eight l)) p hp

/-! ### Explicit node and row-sum norm bounds -/

private lemma abs_nnnorm_le_one {x : ℝ} (hx : |x| ≤ 1) : ‖x‖₊ ≤ 1 := by
  exact_mod_cast (by simpa [Real.norm_eq_abs] using hx : ‖x‖ ≤ 1)

private lemma rowSumNorm1_le_of_rows {s : ℕ} (T : HermiteBirkhoff.TwoDerivTableau s)
    {M : ℝ} (hM : 0 ≤ M) (h1 : ∀ l : Fin s, T.rowWeightNorm1 l ≤ M) :
    T.rowSumNorm1 ≤ M := by
  let mNN : NNReal := ⟨M, hM⟩
  have hsup : Finset.univ.sup (fun l : Fin s ↦ ∑ j : Fin s, ‖T.weights1 l j‖₊) ≤ mNN :=
    Finset.sup_le fun l _ ↦ by
      rw [← NNReal.coe_le_coe]
      simpa [HermiteBirkhoff.TwoDerivTableau.rowWeightNorm1_apply, Real.norm_eq_abs] using
        show T.rowWeightNorm1 l ≤ (mNN : ℝ) from h1 l
  rw [HermiteBirkhoff.TwoDerivTableau.rowSumNorm1_def]
  exact_mod_cast hsup

private lemma rowSumNorm2_le_of_rows {s : ℕ} (T : HermiteBirkhoff.TwoDerivTableau s)
    {M : ℝ} (hM : 0 ≤ M) (h2 : ∀ l : Fin s, T.rowWeightNorm2 l ≤ M) :
    T.rowSumNorm2 ≤ M := by
  let mNN : NNReal := ⟨M, hM⟩
  have hsup : Finset.univ.sup (fun l : Fin s ↦ ∑ j : Fin s, ‖T.weights2 l j‖₊) ≤ mNN :=
    Finset.sup_le fun l _ ↦ by
      rw [← NNReal.coe_le_coe]
      simpa [HermiteBirkhoff.TwoDerivTableau.rowWeightNorm2_apply, Real.norm_eq_abs] using
        show T.rowWeightNorm2 l ≤ (mNN : ℝ) from h2 l
  rw [HermiteBirkhoff.TwoDerivTableau.rowSumNorm2_def]
  exact_mod_cast hsup

/-- Maximum node magnitude `maxNodeNorm` equals `1` for `butcher4`. -/
theorem butcher4_maxNodeNorm : butcher4.maxNodeNorm = 1 := by
  apply le_antisymm
  · rw [HermiteBirkhoff.TwoDerivTableau.maxNodeNorm_def]
    norm_cast
    refine Finset.sup_le fun j _ ↦ abs_nnnorm_le_one ?_
    fin_cases j <;> norm_num [butcher4]
  · calc (1 : ℝ) = |butcher4.nodes 1| := by norm_num [butcher4]
      _ ≤ butcher4.maxNodeNorm := butcher4.abs_node_le_maxNodeNorm 1

/-- Maximum node magnitude `maxNodeNorm` equals `1` for `butcher6`. -/
theorem butcher6_maxNodeNorm : butcher6.maxNodeNorm = 1 := by
  apply le_antisymm
  · rw [HermiteBirkhoff.TwoDerivTableau.maxNodeNorm_def]
    norm_cast
    refine Finset.sup_le fun j _ ↦ abs_nnnorm_le_one ?_
    fin_cases j <;> norm_num [butcher6]
  · calc (1 : ℝ) = |butcher6.nodes 2| := by norm_num [butcher6]
      _ ≤ butcher6.maxNodeNorm := butcher6.abs_node_le_maxNodeNorm 2

/-- Maximum node magnitude `maxNodeNorm` equals `1` for `butcher8`. -/
theorem butcher8_maxNodeNorm : butcher8.maxNodeNorm = 1 := by
  apply le_antisymm
  · rw [HermiteBirkhoff.TwoDerivTableau.maxNodeNorm_def]
    norm_cast
    refine Finset.sup_le fun j _ ↦ abs_nnnorm_le_one ?_
    fin_cases j <;> norm_num [butcher8]
  · calc (1 : ℝ) = |butcher8.nodes 3| := by norm_num [butcher8]
      _ ≤ butcher8.maxNodeNorm := butcher8.abs_node_le_maxNodeNorm 3

/-- Row-sum matrix norms of `butcher4`, `butcher6`, and `butcher8`: `rowSumNorm1 = 1` for all three,
with `rowSumNorm2 = 1 / 6` for `butcher4`, `≤ 1 / 16` for `butcher6`, and `≤ 1 / 20` for
`butcher8`. -/
theorem butcher_rowSumNorm_bounds :
    (butcher4.rowSumNorm1 = 1 ∧ butcher4.rowSumNorm2 = 1 / 6) ∧
    (butcher6.rowSumNorm1 = 1 ∧ butcher6.rowSumNorm2 ≤ 1 / 16) ∧
    (butcher8.rowSumNorm1 = 1 ∧ butcher8.rowSumNorm2 ≤ 1 / 20) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · refine rowSumNorm1_le_of_rows butcher4 zero_le_one fun l ↦ ?_
      fin_cases l <;> simp [HermiteBirkhoff.TwoDerivTableau.rowWeightNorm1_apply,
        Fin.sum_univ_two, butcher4]
      norm_num
    · calc (1 : ℝ) = butcher4.rowWeightNorm1 1 := by
            simp [HermiteBirkhoff.TwoDerivTableau.rowWeightNorm1_apply, Fin.sum_univ_two, butcher4]
            norm_num
        _ ≤ butcher4.rowSumNorm1 := butcher4.rowWeightNorm1_le_rowSumNorm1 1
  · apply le_antisymm
    · refine rowSumNorm2_le_of_rows butcher4 (by norm_num) fun l ↦ ?_
      fin_cases l <;> simp [HermiteBirkhoff.TwoDerivTableau.rowWeightNorm2_apply,
        Fin.sum_univ_two, butcher4]
      norm_num
    · calc (1 / 6 : ℝ) = butcher4.rowWeightNorm2 1 := by
            simp [HermiteBirkhoff.TwoDerivTableau.rowWeightNorm2_apply, Fin.sum_univ_two, butcher4]
            norm_num
        _ ≤ butcher4.rowSumNorm2 := butcher4.rowWeightNorm2_le_rowSumNorm2 1
  · apply le_antisymm
    · refine rowSumNorm1_le_of_rows butcher6 zero_le_one fun l ↦ ?_
      fin_cases l <;> simp [HermiteBirkhoff.TwoDerivTableau.rowWeightNorm1_apply,
        Fin.sum_univ_three, butcher6] <;> norm_num
    · calc (1 : ℝ) = butcher6.rowWeightNorm1 2 := by
            simp [HermiteBirkhoff.TwoDerivTableau.rowWeightNorm1_apply, Fin.sum_univ_three,
              butcher6]
            norm_num
        _ ≤ butcher6.rowSumNorm1 := butcher6.rowWeightNorm1_le_rowSumNorm1 2
  · refine rowSumNorm2_le_of_rows butcher6 (by norm_num) fun l ↦ ?_
    fin_cases l <;> simp [HermiteBirkhoff.TwoDerivTableau.rowWeightNorm2_apply,
      Fin.sum_univ_three, butcher6] <;> norm_num
  · apply le_antisymm
    · refine rowSumNorm1_le_of_rows butcher8 zero_le_one fun l ↦ ?_
      fin_cases l <;> simp [HermiteBirkhoff.TwoDerivTableau.rowWeightNorm1_apply,
        Fin.sum_univ_four, butcher8] <;> norm_num
    · calc (1 : ℝ) = butcher8.rowWeightNorm1 3 := by
            simp [HermiteBirkhoff.TwoDerivTableau.rowWeightNorm1_apply, Fin.sum_univ_four, butcher8]
            norm_num
        _ ≤ butcher8.rowSumNorm1 := butcher8.rowWeightNorm1_le_rowSumNorm1 3
  · refine rowSumNorm2_le_of_rows butcher8 (by norm_num) fun l ↦ ?_
    fin_cases l <;> simp [HermiteBirkhoff.TwoDerivTableau.rowWeightNorm2_apply,
      Fin.sum_univ_four, butcher8] <;> norm_num

end Papers.arxiv_2109_04804
