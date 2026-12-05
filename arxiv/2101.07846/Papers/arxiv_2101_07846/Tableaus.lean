module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochen Schütz, David C. Seal, Jonas
   Zeifang, "Parallel-in-time high-order multiderivative IMEX solvers", arXiv:2101.07846 (v1),
   https://arxiv.org/abs/2101.07846, DOI: https://doi.org/10.1007/s10915-021-01733-3.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2101_07846.Defs

/-!
# Canonical Hermite–Birkhoff Collocation Tableaus (Orders 4, 6, and 8)

Explicit Butcher tableaus `hbTableau4` (`q = 4, s = 2`), `hbTableau6` (`q = 6, s = 3`), and
`hbTableau8` (`q = 8, s = 4`) from Example `` (`\eqref{eq:butcher4}`,
`\eqref{eq:butcher6}`, `\eqref{eq:butcher8}`) of Schütz–Seal–Zeifang (*Parallel-in-time
high-order multiderivative IMEX solvers*, `arXiv:2101.07846v1`), together with stage/quadrature
order `2 * s`, global stiff accuracy, explicit stage zero, and exact identification with
`TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)`.

## Main declarations

- `hbTableau4`, `hbTableau4_hasStageOrder`, `hbTableau4_hasQuadratureOrder`,
  `hbTableau4_isGloballyStifflyAccurate`, `hbTableau4_isExplicitStageZero`,
  `hbTableau4_isInUnitInterval`, `hbTableau4_eq_hermiteBirkhoff`: 4th-order 2-stage tableau
  `\eqref{eq:butcher4}`.
- `hbTableau6`, `hbTableau6_hasStageOrder`, `hbTableau6_hasQuadratureOrder`,
  `hbTableau6_isGloballyStifflyAccurate`, `hbTableau6_isExplicitStageZero`,
  `hbTableau6_isInUnitInterval`, `hbTableau6_eq_hermiteBirkhoff`: 6th-order 3-stage tableau
  `\eqref{eq:butcher6}`.
- `hbTableau8`, `hbTableau8_hasStageOrder`, `hbTableau8_hasQuadratureOrder`,
  `hbTableau8_isGloballyStifflyAccurate`, `hbTableau8_isExplicitStageZero`,
  `hbTableau8_isInUnitInterval`, `hbTableau8_eq_hermiteBirkhoff`: 8th-order 4-stage tableau
  `\eqref{eq:butcher8}`.

## Source correspondence

- `sec_algorithm.tex`:
  - Example `` (`\eqref{eq:butcher4}`, `\eqref{eq:butcher6}`, `\eqref{eq:butcher8}`):
    `hbTableau4`, `hbTableau6`, `hbTableau8`, `hbTableau4_eq_hermiteBirkhoff`,
    `hbTableau6_eq_hermiteBirkhoff`, `hbTableau8_eq_hermiteBirkhoff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_07846

open NumericalAnalysis

/-- The 4th-order (`q = 4`), 2-stage two-derivative Hermite–Birkhoff collocation tableau
`\eqref{eq:butcher4}`. -/
noncomputable def hbTableau4 : TwoDerivativeButcherTableau 2 := tdrkLobattoHermite4Tableau

/-- Definitional unfolding of `hbTableau4`. -/
lemma hbTableau4_def : hbTableau4 = tdrkLobattoHermite4Tableau := by rfl

/-- Identification of `hbTableau4` with the 2-node equidistant Hermite–Birkhoff tableau. -/
theorem hbTableau4_eq_hermiteBirkhoff :
    hbTableau4 = TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes 1) :=
  TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_one_eq.symm

@[simp, grind =] lemma hbTableau4_nodes_zero : hbTableau4.nodes 0 = 0 := by rfl
@[simp, grind =] lemma hbTableau4_nodes_one : hbTableau4.nodes 1 = 1 := by rfl
@[simp, grind =] lemma hbTableau4_matrix1_zero (j : Fin 2) : hbTableau4.matrix1 0 j = 0 := by rfl
@[simp, grind =] lemma hbTableau4_matrix1_one (j : Fin 2) :
    hbTableau4.matrix1 1 j = 1 / 2 := by rfl
@[simp, grind =] lemma hbTableau4_matrix2_zero (j : Fin 2) : hbTableau4.matrix2 0 j = 0 := by rfl
@[simp, grind =] lemma hbTableau4_matrix2_one_zero : hbTableau4.matrix2 1 0 = 1 / 12 := by rfl
@[simp, grind =] lemma hbTableau4_matrix2_one_one : hbTableau4.matrix2 1 1 = -1 / 12 := by rfl

/-- `hbTableau4` has stage order `4`. -/
theorem hbTableau4_hasStageOrder : hbTableau4.HasStageOrder 4 :=
  tdrkLobattoHermite4Tableau_hasStageOrder_four

/-- `hbTableau4` has quadrature order `4`. -/
theorem hbTableau4_hasQuadratureOrder : hbTableau4.HasQuadratureOrder 4 :=
  tdrkLobattoHermite4Tableau_hasQuadratureOrder_four

/-- `hbTableau4` is globally stiffly accurate. -/
theorem hbTableau4_isGloballyStifflyAccurate : hbTableau4.IsGloballyStifflyAccurate :=
  tdrkLobattoHermite4Tableau_isGloballyStifflyAccurate

/-- `hbTableau4` has an explicit stage zero. -/
theorem hbTableau4_isExplicitStageZero : hbTableau4.IsExplicitStageZero := by
  rw [hbTableau4_eq_hermiteBirkhoff]
  exact TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_isExplicitStageZero 1

/-- `hbTableau4` has all nodes in `[0, 1]`. -/
theorem hbTableau4_isInUnitInterval : hbTableau4.IsInUnitInterval := by
  rw [hbTableau4_eq_hermiteBirkhoff]
  exact TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_isInUnitInterval 1

/-- The 6th-order (`q = 6`), 3-stage two-derivative Hermite–Birkhoff collocation tableau
`\eqref{eq:butcher6}`. -/
noncomputable def hbTableau6 : TwoDerivativeButcherTableau 3 where
  matrix1 := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 101 / 480 | 1, 1 => 8 / 30 | 1, 2 => 55 / 2400
    | 2, 0 => 7 / 30    | 2, 1 => 16 / 30 | 2, 2 => 7 / 30
    | _, _ => 0
  matrix2 := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 65 / 4800 | 1, 1 => -(25 / 600) | 1, 2 => -(25 / 8000)
    | 2, 0 => 5 / 300   | 2, 1 => 0           | 2, 2 => -(5 / 300)
    | _, _ => 0
  weights1 := ![7 / 30, 16 / 30, 7 / 30]
  weights2 := ![5 / 300, 0, -(5 / 300)]
  nodes := ![0, 1 / 2, 1]

/-- Definitional unfolding of `hbTableau6`. -/
lemma hbTableau6_def :
    hbTableau6 =
      ⟨Matrix.of fun i j ↦ match i.1, j.1 with
          | 1, 0 => 101 / 480 | 1, 1 => 8 / 30 | 1, 2 => 55 / 2400
          | 2, 0 => 7 / 30    | 2, 1 => 16 / 30 | 2, 2 => 7 / 30
          | _, _ => 0,
        Matrix.of fun i j ↦ match i.1, j.1 with
          | 1, 0 => 65 / 4800 | 1, 1 => -(25 / 600) | 1, 2 => -(25 / 8000)
          | 2, 0 => 5 / 300   | 2, 1 => 0           | 2, 2 => -(5 / 300)
          | _, _ => 0,
        ![7 / 30, 16 / 30, 7 / 30], ![5 / 300, 0, -(5 / 300)], ![0, 1 / 2, 1]⟩ := by rfl

@[simp, grind =] lemma hbTableau6_nodes_zero : hbTableau6.nodes 0 = 0 := by rfl
@[simp, grind =] lemma hbTableau6_nodes_one : hbTableau6.nodes 1 = 1 / 2 := by rfl
@[simp, grind =] lemma hbTableau6_nodes_two : hbTableau6.nodes 2 = 1 := by rfl
@[simp, grind =] lemma hbTableau6_weights1_apply (j : Fin 3) :
    hbTableau6.weights1 j = hbTableau6.matrix1 2 j := by
  fin_cases j <;> rfl
@[simp, grind =] lemma hbTableau6_weights2_apply (j : Fin 3) :
    hbTableau6.weights2 j = hbTableau6.matrix2 2 j := by
  fin_cases j <;> rfl

/-- `hbTableau6` is globally stiffly accurate. -/
theorem hbTableau6_isGloballyStifflyAccurate : hbTableau6.IsGloballyStifflyAccurate := by
  intro j
  fin_cases j <;> simp

/-- `hbTableau6` has an explicit stage zero. -/
theorem hbTableau6_isExplicitStageZero : hbTableau6.IsExplicitStageZero := by
  refine ⟨(by rfl), fun j ↦ ?_⟩
  fin_cases j <;> simp [hbTableau6_def]

/-- `hbTableau6` has all nodes in `[0, 1]`. -/
theorem hbTableau6_isInUnitInterval : hbTableau6.IsInUnitInterval := by
  intro j
  fin_cases j <;> norm_num [hbTableau6_def]

/-- `hbTableau6` satisfies stage order `6`. -/
theorem hbTableau6_hasStageOrder : hbTableau6.HasStageOrder 6 := by
  intro i m hm1 hmp
  fin_cases i
  · have hm0 : m ≠ 0 := by omega
    simp [hbTableau6_def, zero_pow hm0]
  · interval_cases m <;> norm_num [hbTableau6_def, Fin.sum_univ_three]
  · interval_cases m <;> norm_num [hbTableau6_def, Fin.sum_univ_three]

/-- `hbTableau6` satisfies quadrature order `6`. -/
theorem hbTableau6_hasQuadratureOrder : hbTableau6.HasQuadratureOrder 6 :=
  hbTableau6_hasStageOrder.hasQuadratureOrder_of_isGloballyStifflyAccurate
    hbTableau6_isGloballyStifflyAccurate rfl

/-- Identification of `hbTableau6` with the 3-node equidistant Hermite–Birkhoff tableau. -/
theorem hbTableau6_eq_hermiteBirkhoff :
    hbTableau6 =
      TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes 2) := by
  have hnodes : hbTableau6.nodes = Quadrature.equidistantUnitNodes 2 := by
    ext j
    fin_cases j <;> norm_num [hbTableau6_def, Quadrature.equidistantUnitNodes_apply]
  exact TwoDerivativeButcherTableau.eq_hermiteBirkhoff_of_hasStageOrder_of_isGloballyStifflyAccurate
    hnodes (Quadrature.injective_equidistantUnitNodes 2)
    (Quadrature.equidistantUnitNodes_last (by omega))
    hbTableau6_isGloballyStifflyAccurate hbTableau6_hasStageOrder

/-- The 8th-order (`q = 8`), 4-stage two-derivative Hermite–Birkhoff collocation tableau
`\eqref{eq:butcher8}`. -/
noncomputable def hbTableau8 : TwoDerivativeButcherTableau 4 where
  matrix1 := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 6893 / 54432 | 1, 1 => 313 / 2016 | 1, 2 => 89 / 2016 | 1, 3 => 397 / 54432
    | 2, 0 => 223 / 1701   | 2, 1 => 20 / 63    | 2, 2 => 13 / 63   | 2, 3 => 20 / 1701
    | 3, 0 => 31 / 224     | 3, 1 => 81 / 224   | 3, 2 => 81 / 224  | 3, 3 => 31 / 224
    | _, _ => 0
  matrix2 := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1283 / 272160 | 1, 1 => -(851 / 30240) | 1, 2 => -(269 / 30240)
    | 1, 3 => -(163 / 272160)
    | 2, 0 => 43 / 8505     | 2, 1 => -(16 / 945)    | 2, 2 => -(19 / 945)
    | 2, 3 => -(8 / 8505)
    | 3, 0 => 19 / 3360     | 3, 1 => -(9 / 1120)    | 3, 2 => 9 / 1120
    | 3, 3 => -(19 / 3360)
    | _, _ => 0
  weights1 := ![31 / 224, 81 / 224, 81 / 224, 31 / 224]
  weights2 := ![19 / 3360, -(9 / 1120), 9 / 1120, -(19 / 3360)]
  nodes := ![0, 1 / 3, 2 / 3, 1]

/-- Definitional unfolding of `hbTableau8`. -/
lemma hbTableau8_def :
    hbTableau8 =
      ⟨Matrix.of fun i j ↦ match i.1, j.1 with
          | 1, 0 => 6893 / 54432 | 1, 1 => 313 / 2016 | 1, 2 => 89 / 2016 | 1, 3 => 397 / 54432
          | 2, 0 => 223 / 1701   | 2, 1 => 20 / 63    | 2, 2 => 13 / 63   | 2, 3 => 20 / 1701
          | 3, 0 => 31 / 224     | 3, 1 => 81 / 224   | 3, 2 => 81 / 224  | 3, 3 => 31 / 224
          | _, _ => 0,
        Matrix.of fun i j ↦ match i.1, j.1 with
          | 1, 0 => 1283 / 272160 | 1, 1 => -(851 / 30240) | 1, 2 => -(269 / 30240)
          | 1, 3 => -(163 / 272160)
          | 2, 0 => 43 / 8505     | 2, 1 => -(16 / 945)    | 2, 2 => -(19 / 945)
          | 2, 3 => -(8 / 8505)
          | 3, 0 => 19 / 3360     | 3, 1 => -(9 / 1120)    | 3, 2 => 9 / 1120
          | 3, 3 => -(19 / 3360)
          | _, _ => 0,
        ![31 / 224, 81 / 224, 81 / 224, 31 / 224],
        ![19 / 3360, -(9 / 1120), 9 / 1120, -(19 / 3360)],
        ![0, 1 / 3, 2 / 3, 1]⟩ := by rfl

@[simp, grind =] lemma hbTableau8_nodes_zero : hbTableau8.nodes 0 = 0 := by rfl
@[simp, grind =] lemma hbTableau8_nodes_one : hbTableau8.nodes 1 = 1 / 3 := by rfl
@[simp, grind =] lemma hbTableau8_nodes_two : hbTableau8.nodes 2 = 2 / 3 := by rfl
@[simp, grind =] lemma hbTableau8_nodes_three : hbTableau8.nodes 3 = 1 := by rfl
@[simp, grind =] lemma hbTableau8_weights1_apply (j : Fin 4) :
    hbTableau8.weights1 j = hbTableau8.matrix1 3 j := by
  fin_cases j <;> rfl
@[simp, grind =] lemma hbTableau8_weights2_apply (j : Fin 4) :
    hbTableau8.weights2 j = hbTableau8.matrix2 3 j := by
  fin_cases j <;> rfl

/-- `hbTableau8` is globally stiffly accurate. -/
theorem hbTableau8_isGloballyStifflyAccurate : hbTableau8.IsGloballyStifflyAccurate := by
  intro j
  fin_cases j <;> simp

/-- `hbTableau8` has an explicit stage zero. -/
theorem hbTableau8_isExplicitStageZero : hbTableau8.IsExplicitStageZero := by
  refine ⟨(by rfl), fun j ↦ ?_⟩
  fin_cases j <;> simp [hbTableau8_def]

/-- `hbTableau8` has all nodes in `[0, 1]`. -/
theorem hbTableau8_isInUnitInterval : hbTableau8.IsInUnitInterval := by
  intro j
  fin_cases j <;> norm_num [hbTableau8_def]

/-- `hbTableau8` satisfies stage order `8`. -/
theorem hbTableau8_hasStageOrder : hbTableau8.HasStageOrder 8 := by
  intro i m hm1 hmp
  fin_cases i
  · have hm0 : m ≠ 0 := by omega
    simp [hbTableau8_def, zero_pow hm0]
  · interval_cases m <;> norm_num [hbTableau8_def, Fin.sum_univ_four]
  · interval_cases m <;> norm_num [hbTableau8_def, Fin.sum_univ_four]
  · interval_cases m <;> norm_num [hbTableau8_def, Fin.sum_univ_four]

/-- `hbTableau8` satisfies quadrature order `8`. -/
theorem hbTableau8_hasQuadratureOrder : hbTableau8.HasQuadratureOrder 8 :=
  hbTableau8_hasStageOrder.hasQuadratureOrder_of_isGloballyStifflyAccurate
    hbTableau8_isGloballyStifflyAccurate rfl

/-- Identification of `hbTableau8` with the 4-node equidistant Hermite–Birkhoff tableau. -/
theorem hbTableau8_eq_hermiteBirkhoff :
    hbTableau8 =
      TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes 3) := by
  have hnodes : hbTableau8.nodes = Quadrature.equidistantUnitNodes 3 := by
    ext j
    fin_cases j <;> norm_num [hbTableau8_def, Quadrature.equidistantUnitNodes_apply]
  exact TwoDerivativeButcherTableau.eq_hermiteBirkhoff_of_hasStageOrder_of_isGloballyStifflyAccurate
    hnodes (Quadrature.injective_equidistantUnitNodes 3)
    (Quadrature.equidistantUnitNodes_last (by omega))
    hbTableau8_isGloballyStifflyAccurate hbTableau8_hasStageOrder

end Papers.arxiv_2101_07846
