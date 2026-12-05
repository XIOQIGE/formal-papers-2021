module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   S. K. Shoyimardonov, "A discrete-time epidemic SISI model", arXiv:2111.13430 (v1),
   https://arxiv.org/abs/2111.13430 (DOI: 10.29229/uzmj.2021-2-14). Original paper copyright
   (c) 2021 S. K. Shoyimardonov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Dynamics.QuadraticStochastic.CoordinateSimplex

/-!
# Continuous-Time and Discrete-Time SISI Epidemic Models, QSO Structure, and Simplex Geometry

This module formalizes Sections 1 and 2 (through equation `(2.3)` and Remark 2.2) of
S. K. Shoyimardonov, *"A discrete-time epidemic SISI model"* (`arXiv:2111.13430v1`):

1. **Continuous-time SISI epidemic systems**: total population
`Papers.arxiv_2111_13430.sisiPopulation`, linear
   force of infection `Papers.arxiv_2111_13430.sisiForce`, the unnormalized four-compartment
   vector field `(1.1)`
   (`Papers.arxiv_2111_13430.sisiContField`), the normalized simplex vector field `(1.2)`
   (`Papers.arxiv_2111_13430.sisiNormField`), conservation of total mass when birth and death
   rates coincide, and
   exact population-rescaling equivalence
   (`Papers.arxiv_2111_13430.sisiContField_div_population`).
2. **Discrete-time SISI evolutionary operator**: the discrete-time map `(2.1)`
(`Papers.arxiv_2111_13430.sisiMap`),
   its simplex coordinate-sum identity (`Papers.arxiv_2111_13430.sum_sisiMap_of_mem_simplex`), and
   Remark 2.2
   showing reduction to the identity map when $b = \alpha = k_1 = k_2 = 0$ or
   $b = \alpha = \beta_1 = \beta_2 = 0$.
3. **Proposition 2.1 — QSO characterization, simplex invariance, and sharpness counterexample**:
   the parameter condition `(2.2)` (`Papers.arxiv_2111_13430.IsSisiQSOCond`), the explicit
   symmetric cubic tensor
   `Papers.arxiv_2111_13430.sisiQSOCoeff`, the bundled operator
   `Papers.arxiv_2111_13430.sisiQSO`, the equivalence between
   `IsQuadraticStochasticOnSimplex (sisiMap ...)` and `(2.2)` for nonnegative parameters
   (`Papers.arxiv_2111_13430.isQuadraticStochasticOnSimplex_sisiMap_iff`), forward invariance of
   `simplex (Fin 4)`
   under `(2.2)` (`Papers.arxiv_2111_13430.mapsTo_sisiMap_simplex_of_isSisiQSOCond`), and the
   strictly positive
   parameter witness `Papers.arxiv_2111_13430.counterexample_prop21_mapsTo_not_isSisiQSOCond`
   showing that
   $V(S^3) \subseteq S^3$ does not conversely imply `(2.2)` or the QSO property.
4. **Simplex vertices, boundary faces, equilibria, and endemic fixed-point equation**: the four
   vertices $\lambda_1, \dots, \lambda_4$, the ten boundary faces $\Lambda_5, \dots, \Lambda_{14}$,
   the boundary and interior equilibrium candidates $\lambda_{15}, \lambda_{16}, \lambda_{17}$, the
   scalar endemic root condition `(2.3)` (`Papers.arxiv_2111_13430.IsSisiEndemicRoot`), and the
   simplex fixed-point
   set `Papers.arxiv_2111_13430.sisiSimplexFixedPts`.

## Main declarations

- `Papers.arxiv_2111_13430.sisiPopulation`, `Papers.arxiv_2111_13430.sisiForce`,
  `Papers.arxiv_2111_13430.sisiContField`,
  `Papers.arxiv_2111_13430.sisiNormField`,
  `Papers.arxiv_2111_13430.sisiContField_div_population`
- `Papers.arxiv_2111_13430.sisiMap`, `Papers.arxiv_2111_13430.sum_sisiMap_of_mem_simplex`,
  `Papers.arxiv_2111_13430.sisiMap_eq_id_of_k_eq_zero`,
  `Papers.arxiv_2111_13430.sisiMap_eq_id_of_beta_eq_zero`
- `Papers.arxiv_2111_13430.IsSisiQSOCond`, `Papers.arxiv_2111_13430.sisiQSOCoeff`,
  `Papers.arxiv_2111_13430.sisiQSO`,
  `Papers.arxiv_2111_13430.isQuadraticStochasticOnSimplex_sisiMap_iff`,
  `Papers.arxiv_2111_13430.mapsTo_sisiMap_simplex_of_isSisiQSOCond`,
  `Papers.arxiv_2111_13430.counterexample_prop21_mapsTo_not_isSisiQSOCond`
- `Papers.arxiv_2111_13430.sisiLambda1` .. `Papers.arxiv_2111_13430.sisiLambda4`,
  `Papers.arxiv_2111_13430.sisiFace5` .. `Papers.arxiv_2111_13430.sisiFace14`,
  `Papers.arxiv_2111_13430.sisiLambda15`, `Papers.arxiv_2111_13430.sisiLambda16`,
  `Papers.arxiv_2111_13430.sisiLambda17`,
  `Papers.arxiv_2111_13430.IsSisiEndemicRoot`, `Papers.arxiv_2111_13430.sisiSimplexFixedPts`

## Source correspondence

Corresponds to `SISI-UzMJ.tex` (`arXiv:2111.13430v1`):
- Section 1, equations `(1.1)` and `(1.2)`:
  `Papers.arxiv_2111_13430.sisiPopulation`, `Papers.arxiv_2111_13430.sisiForce`,
  `Papers.arxiv_2111_13430.sisiContField`,
  `Papers.arxiv_2111_13430.sisiNormField`,
  `Papers.arxiv_2111_13430.sisiContField_div_population`.
- Section 2, equation `(2.1)` and Remark 2.2:
  `Papers.arxiv_2111_13430.sisiMap`, `Papers.arxiv_2111_13430.sum_sisiMap`,
  `Papers.arxiv_2111_13430.sum_sisiMap_of_mem_simplex`,
  `Papers.arxiv_2111_13430.sisiMap_eq_id_of_k_eq_zero`,
  `Papers.arxiv_2111_13430.sisiMap_eq_id_of_beta_eq_zero`.
- Section 2, Proposition 2.1:
  `Papers.arxiv_2111_13430.IsSisiQSOCond`, `Papers.arxiv_2111_13430.sisiQSOCoeff`,
  `Papers.arxiv_2111_13430.sisiQSO`,
  `Papers.arxiv_2111_13430.isQuadraticStochasticOnSimplex_sisiMap_iff`,
  `Papers.arxiv_2111_13430.mapsTo_sisiMap_simplex_of_isSisiQSOCond`,
  `Papers.arxiv_2111_13430.iterate_sisiMap_mem_simplex`,
  `Papers.arxiv_2111_13430.counterexample_prop21_mapsTo_not_isSisiQSOCond`.
- Section 2, simplex faces, equilibria, and equation `(2.3)`:
  `Papers.arxiv_2111_13430.sisiLambda1` .. `Papers.arxiv_2111_13430.sisiLambda4`,
  `Papers.arxiv_2111_13430.sisiFace5` .. `Papers.arxiv_2111_13430.sisiFace14`,
  `Papers.arxiv_2111_13430.sisiLambda15`, `Papers.arxiv_2111_13430.sisiLambda16`,
  `Papers.arxiv_2111_13430.sisiLambda17`,
  `Papers.arxiv_2111_13430.IsSisiEndemicRoot`, `Papers.arxiv_2111_13430.sisiSimplexFixedPts`.

## Formalization Notes

- **Proposition 2.1**: Condition `(2.2)` characterizes when the symmetric cubic
  tensor of $V$ has nonnegative entries (so that $V$ is a quadratic stochastic operator on $S^3$),
  which implies $V(S^3) \subseteq S^3$. The reverse implication from $V(S^3) \subseteq S^3$ alone to
  `(2.2)` does not hold: `Papers.arxiv_2111_13430.counterexample_prop21_mapsTo_not_isSisiQSOCond`
  exhibits strictly
  positive parameters $(b, \alpha, \beta_1, \beta_2, k_1, k_2) =
  (\tfrac{1}{5}, \tfrac{1}{10}, \tfrac{3}{2}, \tfrac{1}{10}, \tfrac{1}{2}, 1)$ for which
  $V(S^3) \subseteq S^3$ holds while $|b - \beta_1 k_2| = \tfrac{13}{10} > 1$.
-/

@[expose] public section

namespace Papers.arxiv_2111_13430

open Dynamics

/-! ### Section 1: Continuous-Time SISI Epidemic Models -/

section ContinuousModel

/-- Total population $P = S + I + S_1 + I_1$ of a four-compartment state vector
`w : Fin 4 → ℝ`. -/
noncomputable def sisiPopulation (w : Fin 4 → ℝ) : ℝ :=
  w 0 + w 1 + w 2 + w 3

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiPopulation`. -/
theorem sisiPopulation_def (w : Fin 4 → ℝ) :
    sisiPopulation w = w 0 + w 1 + w 2 + w 3 :=
  rfl

/-- `Papers.arxiv_2111_13430.sisiPopulation` equals the `Finset.univ` sum of the four state
coordinates. -/
theorem sisiPopulation_eq_sum (w : Fin 4 → ℝ) :
    sisiPopulation w = ∑ i, w i := by
  rw [Fin.sum_univ_four, sisiPopulation_def]

/-- Linear force-of-infection numerator $A(u, v) = k_1 u + k_2 v$. -/
noncomputable def sisiForce (k₁ k₂ u v : ℝ) : ℝ :=
  k₁ * u + k₂ * v

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiForce`. -/
theorem sisiForce_def (k₁ k₂ u v : ℝ) :
    sisiForce k₁ k₂ u v = k₁ * u + k₂ * v :=
  rfl

/-- In the absence of infected individuals ($u = v = 0$), the force of infection vanishes. -/
@[simp, grind =]
theorem sisiForce_zero_zero (k₁ k₂ : ℝ) :
    sisiForce k₁ k₂ 0 0 = 0 := by
  simp [sisiForce_def]

/-- Unnormalized continuous-time SISI vector field `(1.1)` on `Fin 4 → ℝ` with state coordinates
`w = ![S, I, S₁, I₁]`, total population $P = S + I + S_1 + I_1$, and normalized force of infection
$A(I, I_1) = (k_1 I + k_2 I_1) / P$. -/
noncomputable def sisiContField (b μ α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let P := sisiPopulation w
  let A := (k₁ * w 1 + k₂ * w 3) / P
  ![b * P - μ * w 0 - β₁ * A * w 0,
    -μ * w 1 - α * w 1 + β₁ * A * w 0,
    -μ * w 2 + α * w 1 - β₂ * A * w 2,
    -μ * w 3 + β₂ * A * w 2]

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiContField`. -/
theorem sisiContField_def (b μ α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiContField b μ α β₁ β₂ k₁ k₂ w =
      ![b * sisiPopulation w - μ * w 0 -
          β₁ * ((k₁ * w 1 + k₂ * w 3) / sisiPopulation w) * w 0,
        -μ * w 1 - α * w 1 +
          β₁ * ((k₁ * w 1 + k₂ * w 3) / sisiPopulation w) * w 0,
        -μ * w 2 + α * w 1 -
          β₂ * ((k₁ * w 1 + k₂ * w 3) / sisiPopulation w) * w 2,
        -μ * w 3 +
          β₂ * ((k₁ * w 1 + k₂ * w 3) / sisiPopulation w) * w 2] :=
  rfl

@[simp, grind =]
theorem sisiContField_zero (b μ α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiContField b μ α β₁ β₂ k₁ k₂ w 0 =
      b * sisiPopulation w - μ * w 0 -
        β₁ * ((k₁ * w 1 + k₂ * w 3) / sisiPopulation w) * w 0 :=
  rfl

@[simp, grind =]
theorem sisiContField_one (b μ α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiContField b μ α β₁ β₂ k₁ k₂ w 1 =
      -μ * w 1 - α * w 1 +
        β₁ * ((k₁ * w 1 + k₂ * w 3) / sisiPopulation w) * w 0 :=
  rfl

@[simp, grind =]
theorem sisiContField_two (b μ α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiContField b μ α β₁ β₂ k₁ k₂ w 2 =
      -μ * w 2 + α * w 1 -
        β₂ * ((k₁ * w 1 + k₂ * w 3) / sisiPopulation w) * w 2 :=
  rfl

@[simp, grind =]
theorem sisiContField_three (b μ α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiContField b μ α β₁ β₂ k₁ k₂ w 3 =
      -μ * w 3 +
        β₂ * ((k₁ * w 1 + k₂ * w 3) / sisiPopulation w) * w 2 :=
  rfl

/-- Total rate of change of population under `(1.1)`: the four component derivatives sum to
$(b - \mu) P$. -/
theorem sum_sisiContField (b μ α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    ∑ i, sisiContField b μ α β₁ β₂ k₁ k₂ w i = (b - μ) * sisiPopulation w := by
  rw [Fin.sum_univ_four, sisiContField_zero, sisiContField_one, sisiContField_two,
    sisiContField_three, sisiPopulation_def]
  ring

/-- When birth rate equals death rate ($b = \mu$), the unnormalized SISI vector field `(1.1)`
conserves total population ($\sum_i \dot{w}_i = 0$). -/
theorem sum_sisiContField_of_eq {b μ : ℝ} (h : b = μ) (α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    ∑ i, sisiContField b μ α β₁ β₂ k₁ k₂ w i = 0 := by
  rw [sum_sisiContField, h, sub_self, zero_mul]

/-- Normalized continuous-time SISI vector field `(1.2)` on `Fin 4 → ℝ` with state coordinates
`w = ![x, u, y, v]` and force of infection $A(u, v) = k_1 u + k_2 v$. -/
noncomputable def sisiNormField (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let A := sisiForce k₁ k₂ (w 1) (w 3)
  ![b - b * w 0 - β₁ * A * w 0,
    -b * w 1 - α * w 1 + β₁ * A * w 0,
    -b * w 2 + α * w 1 - β₂ * A * w 2,
    -b * w 3 + β₂ * A * w 2]

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiNormField`. -/
theorem sisiNormField_def (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiNormField b α β₁ β₂ k₁ k₂ w =
      ![b - b * w 0 - β₁ * sisiForce k₁ k₂ (w 1) (w 3) * w 0,
        -b * w 1 - α * w 1 + β₁ * sisiForce k₁ k₂ (w 1) (w 3) * w 0,
        -b * w 2 + α * w 1 - β₂ * sisiForce k₁ k₂ (w 1) (w 3) * w 2,
        -b * w 3 + β₂ * sisiForce k₁ k₂ (w 1) (w 3) * w 2] :=
  rfl

@[simp, grind =]
theorem sisiNormField_zero (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiNormField b α β₁ β₂ k₁ k₂ w 0 =
      b - b * w 0 - β₁ * sisiForce k₁ k₂ (w 1) (w 3) * w 0 :=
  rfl

@[simp, grind =]
theorem sisiNormField_one (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiNormField b α β₁ β₂ k₁ k₂ w 1 =
      -b * w 1 - α * w 1 + β₁ * sisiForce k₁ k₂ (w 1) (w 3) * w 0 :=
  rfl

@[simp, grind =]
theorem sisiNormField_two (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiNormField b α β₁ β₂ k₁ k₂ w 2 =
      -b * w 2 + α * w 1 - β₂ * sisiForce k₁ k₂ (w 1) (w 3) * w 2 :=
  rfl

@[simp, grind =]
theorem sisiNormField_three (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiNormField b α β₁ β₂ k₁ k₂ w 3 =
      -b * w 3 + β₂ * sisiForce k₁ k₂ (w 1) (w 3) * w 2 :=
  rfl

/-- Coordinate sum of the normalized SISI vector field `(1.2)`:
$\sum_i F_i(w) = b (1 - \sum_i w_i)$. -/
theorem sum_sisiNormField (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    ∑ i, sisiNormField b α β₁ β₂ k₁ k₂ w i = b * (1 - ∑ i, w i) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four, sisiNormField_zero, sisiNormField_one,
    sisiNormField_two, sisiNormField_three]
  ring

/-- On `simplex (Fin 4)`, the normalized continuous-time SISI vector field `(1.2)` is tangent to
the simplex hyperplane ($\sum_i F_i(w) = 0$). -/
theorem sum_sisiNormField_of_mem_simplex (b α β₁ β₂ k₁ k₂ : ℝ) {w : Fin 4 → ℝ}
    (hw : w ∈ simplex (Fin 4)) : ∑ i, sisiNormField b α β₁ β₂ k₁ k₂ w i = 0 := by
  rw [sum_sisiNormField, sum_eq_one_of_mem_simplex hw, sub_self, mul_zero]

/-- Exact reduction of `(1.1)` to `(1.2)` when $b = \mu$ and $P = \mathrm{sisiPopulation}(w) \ne 0$
under the density rescaling $(x, u, y, v) = (S/P, I/P, S_1/P, I_1/P)$. -/
theorem sisiContField_div_population (b α β₁ β₂ k₁ k₂ : ℝ) {w : Fin 4 → ℝ}
    (hP : sisiPopulation w ≠ 0) (i : Fin 4) :
    sisiContField b b α β₁ β₂ k₁ k₂ w i / sisiPopulation w =
      sisiNormField b α β₁ β₂ k₁ k₂ (fun j ↦ w j / sisiPopulation w) i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sisiContField_zero, sisiContField_one,
      sisiContField_two, sisiContField_three, sisiNormField_zero, sisiNormField_one,
      sisiNormField_two, sisiNormField_three, sisiForce_def] <;>
    field_simp [hP]

end ContinuousModel

/-! ### Section 2: Discrete-Time SISI Operator and Remark 2.2 -/

section DiscreteOperator

/-- Discrete-time SISI evolutionary operator `(2.1)` on `Fin 4 → ℝ`, obtained from the Euler-type
discretization $V(w) = w + \mathrm{sisiNormField}(w)$ with state coordinates `w = ![x, u, y, v]`. -/
noncomputable def sisiMap (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![w 0 + b - b * w 0 - β₁ * sisiForce k₁ k₂ (w 1) (w 3) * w 0,
    w 1 - b * w 1 - α * w 1 + β₁ * sisiForce k₁ k₂ (w 1) (w 3) * w 0,
    w 2 - b * w 2 + α * w 1 - β₂ * sisiForce k₁ k₂ (w 1) (w 3) * w 2,
    w 3 - b * w 3 + β₂ * sisiForce k₁ k₂ (w 1) (w 3) * w 2]

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiMap`. -/
theorem sisiMap_def (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiMap b α β₁ β₂ k₁ k₂ w =
      ![w 0 + b - b * w 0 - β₁ * sisiForce k₁ k₂ (w 1) (w 3) * w 0,
        w 1 - b * w 1 - α * w 1 + β₁ * sisiForce k₁ k₂ (w 1) (w 3) * w 0,
        w 2 - b * w 2 + α * w 1 - β₂ * sisiForce k₁ k₂ (w 1) (w 3) * w 2,
        w 3 - b * w 3 + β₂ * sisiForce k₁ k₂ (w 1) (w 3) * w 2] :=
  rfl

@[simp, grind =]
theorem sisiMap_zero (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiMap b α β₁ β₂ k₁ k₂ w 0 =
      w 0 + b - b * w 0 - β₁ * sisiForce k₁ k₂ (w 1) (w 3) * w 0 :=
  rfl

@[simp, grind =]
theorem sisiMap_one (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiMap b α β₁ β₂ k₁ k₂ w 1 =
      w 1 - b * w 1 - α * w 1 + β₁ * sisiForce k₁ k₂ (w 1) (w 3) * w 0 :=
  rfl

@[simp, grind =]
theorem sisiMap_two (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiMap b α β₁ β₂ k₁ k₂ w 2 =
      w 2 - b * w 2 + α * w 1 - β₂ * sisiForce k₁ k₂ (w 1) (w 3) * w 2 :=
  rfl

@[simp, grind =]
theorem sisiMap_three (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    sisiMap b α β₁ β₂ k₁ k₂ w 3 =
      w 3 - b * w 3 + β₂ * sisiForce k₁ k₂ (w 1) (w 3) * w 2 :=
  rfl

/-- Coordinate sum of the discrete-time SISI operator `(2.1)`:
$\sum_i V_i(w) = \sum_i w_i + b (1 - \sum_i w_i)$. -/
theorem sum_sisiMap (b α β₁ β₂ k₁ k₂ : ℝ) (w : Fin 4 → ℝ) :
    ∑ i, sisiMap b α β₁ β₂ k₁ k₂ w i = ∑ i, w i + b * (1 - ∑ i, w i) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four, sisiMap_zero, sisiMap_one, sisiMap_two, sisiMap_three]
  ring

/-- For every state `w ∈ simplex (Fin 4)`, the coordinates of `sisiMap b α β₁ β₂ k₁ k₂ w` sum to
`1`. -/
theorem sum_sisiMap_of_mem_simplex (b α β₁ β₂ k₁ k₂ : ℝ) {w : Fin 4 → ℝ}
    (hw : w ∈ simplex (Fin 4)) : ∑ i, sisiMap b α β₁ β₂ k₁ k₂ w i = 1 := by
  rw [sum_sisiMap, sum_eq_one_of_mem_simplex hw]
  ring

/-- First half of Remark 2.2: when $b = \alpha = k_1 = k_2 = 0$, the discrete-time SISI operator
`(2.1)` equals the identity map on `Fin 4 → ℝ`. -/
theorem sisiMap_eq_id_of_k_eq_zero {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb : b = 0) (hα : α = 0) (hk₁ : k₁ = 0) (hk₂ : k₂ = 0) :
    sisiMap b α β₁ β₂ k₁ k₂ = id := by
  ext w i
  fin_cases i <;>
    simp [hb, hα, hk₁, hk₂, sisiForce_def]

/-- Second half of Remark 2.2: when $b = \alpha = \beta_1 = \beta_2 = 0$, the discrete-time SISI
operator `(2.1)` equals the identity map on `Fin 4 → ℝ`. -/
theorem sisiMap_eq_id_of_beta_eq_zero {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb : b = 0) (hα : α = 0) (hβ₁ : β₁ = 0) (hβ₂ : β₂ = 0) :
    sisiMap b α β₁ β₂ k₁ k₂ = id := by
  ext w i
  fin_cases i <;>
    simp [hb, hα, hβ₁, hβ₂]

end DiscreteOperator

/-! ### Proposition 2.1: QSO Characterization, Simplex Invariance, and Counterexample -/

section QSOCharacterization

/-- Parameter condition `(2.2)` together with nonnegativity of the six biological parameters
$(b, \alpha, \beta_1, \beta_2, k_1, k_2)$ characterizing when `sisiMap` is a quadratic stochastic
operator on `simplex (Fin 4)`. -/
def IsSisiQSOCond (b α β₁ β₂ k₁ k₂ : ℝ) : Prop :=
  0 ≤ b ∧ 0 ≤ α ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ 0 ≤ k₁ ∧ 0 ≤ k₂ ∧
    α + b ≤ 1 ∧ β₁ * k₂ ≤ 2 ∧ β₂ * k₁ ≤ 2 ∧
    b + β₂ * k₂ ≤ 1 ∧ |b - β₁ * k₁| ≤ 1 ∧ |b - β₂ * k₂| ≤ 1 ∧
    |b - β₁ * k₂| ≤ 1 ∧ |α + b - β₁ * k₁| ≤ 1 ∧ |α - b - β₂ * k₁| ≤ 1

/-- Definitional unfolding of `Papers.arxiv_2111_13430.IsSisiQSOCond`. -/
theorem isSisiQSOCond_def (b α β₁ β₂ k₁ k₂ : ℝ) :
    IsSisiQSOCond b α β₁ β₂ k₁ k₂ =
      (0 ≤ b ∧ 0 ≤ α ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ 0 ≤ k₁ ∧ 0 ≤ k₂ ∧
        α + b ≤ 1 ∧ β₁ * k₂ ≤ 2 ∧ β₂ * k₁ ≤ 2 ∧
        b + β₂ * k₂ ≤ 1 ∧ |b - β₁ * k₁| ≤ 1 ∧ |b - β₂ * k₂| ≤ 1 ∧
        |b - β₁ * k₂| ≤ 1 ∧ |α + b - β₁ * k₁| ≤ 1 ∧ |α - b - β₂ * k₁| ≤ 1) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2111_13430.IsSisiQSOCond`. -/
@[simp, grind =]
theorem isSisiQSOCond_iff {b α β₁ β₂ k₁ k₂ : ℝ} :
    IsSisiQSOCond b α β₁ β₂ k₁ k₂ ↔
      0 ≤ b ∧ 0 ≤ α ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ 0 ≤ k₁ ∧ 0 ≤ k₂ ∧
        α + b ≤ 1 ∧ β₁ * k₂ ≤ 2 ∧ β₂ * k₁ ≤ 2 ∧
        b + β₂ * k₂ ≤ 1 ∧ |b - β₁ * k₁| ≤ 1 ∧ |b - β₂ * k₂| ≤ 1 ∧
        |b - β₁ * k₂| ≤ 1 ∧ |α + b - β₁ * k₁| ≤ 1 ∧ |α - b - β₂ * k₁| ≤ 1 :=
  Iff.rfl

namespace IsSisiQSOCond

/-- Nonnegativity of `b` under `IsSisiQSOCond`. -/
theorem b_nonneg {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) : 0 ≤ b :=
  h.1

/-- Nonnegativity of `α` under `IsSisiQSOCond`. -/
theorem alpha_nonneg {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) : 0 ≤ α :=
  h.2.1

/-- Nonnegativity of `β₁` under `IsSisiQSOCond`. -/
theorem beta1_nonneg {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) : 0 ≤ β₁ :=
  h.2.2.1

/-- Nonnegativity of `β₂` under `IsSisiQSOCond`. -/
theorem beta2_nonneg {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) : 0 ≤ β₂ :=
  h.2.2.2.1

/-- Nonnegativity of `k₁` under `IsSisiQSOCond`. -/
theorem k1_nonneg {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) : 0 ≤ k₁ :=
  h.2.2.2.2.1

/-- Nonnegativity of `k₂` under `IsSisiQSOCond`. -/
theorem k2_nonneg {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) : 0 ≤ k₂ :=
  h.2.2.2.2.2.1

/-- Bound `α + b ≤ 1` under `IsSisiQSOCond`. -/
theorem alpha_add_b_le_one {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) :
    α + b ≤ 1 :=
  h.2.2.2.2.2.2.1

/-- Bound `b ≤ 1` deduced from `0 ≤ α` and `α + b ≤ 1`. -/
theorem b_le_one {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) : b ≤ 1 := by
  linarith [h.alpha_nonneg, h.alpha_add_b_le_one]

/-- Bound `α ≤ 1` deduced from `0 ≤ b` and `α + b ≤ 1`. -/
theorem alpha_le_one {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) : α ≤ 1 := by
  linarith [h.b_nonneg, h.alpha_add_b_le_one]

/-- Bound `β₁ * k₂ ≤ 2` under `IsSisiQSOCond`. -/
theorem beta1_mul_k2_le_two {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) :
    β₁ * k₂ ≤ 2 :=
  h.2.2.2.2.2.2.2.1

/-- Bound `β₂ * k₁ ≤ 2` under `IsSisiQSOCond`. -/
theorem beta2_mul_k1_le_two {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) :
    β₂ * k₁ ≤ 2 :=
  h.2.2.2.2.2.2.2.2.1

/-- Bound `b + β₂ * k₂ ≤ 1` under `IsSisiQSOCond`. -/
theorem b_add_beta2_mul_k2_le_one {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) :
    b + β₂ * k₂ ≤ 1 :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Bound `β₁ * k₁ ≤ 1 + b` deduced from `|b - β₁ * k₁| ≤ 1`. -/
theorem beta1_mul_k1_le_one_add_b {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) :
    β₁ * k₁ ≤ 1 + b := by
  linarith [(abs_le.mp h.2.2.2.2.2.2.2.2.2.2.1).1]

/-- Bound `β₁ * k₂ ≤ 1 + b` deduced from `|b - β₁ * k₂| ≤ 1`. -/
theorem beta1_mul_k2_le_one_add_b {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) :
    β₁ * k₂ ≤ 1 + b := by
  linarith [(abs_le.mp h.2.2.2.2.2.2.2.2.2.2.2.2.1).1]

/-- Bound `α + b - β₁ * k₁ ≤ 1` deduced from `|α + b - β₁ * k₁| ≤ 1`. -/
theorem alpha_add_b_sub_beta1_mul_k1_le_one {b α β₁ β₂ k₁ k₂ : ℝ}
    (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) : α + b - β₁ * k₁ ≤ 1 :=
  (abs_le.mp h.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2

/-- Bound `β₂ * k₁ ≤ 1 + α - b` deduced from `|α - b - β₂ * k₁| ≤ 1`. -/
theorem beta2_mul_k1_le_one_add_alpha_sub_b {b α β₁ β₂ k₁ k₂ : ℝ}
    (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) : β₂ * k₁ ≤ 1 + α - b := by
  linarith [(abs_le.mp h.2.2.2.2.2.2.2.2.2.2.2.2.2.2).1]

end IsSisiQSOCond

/-- Symmetric cubic tensor $P_{ij, k}$ representing the homogeneous quadratic form of `sisiMap` on
`simplex (Fin 4)`. -/
noncomputable def sisiQSOCoeff (b α β₁ β₂ k₁ k₂ : ℝ) (i j k : Fin 4) : ℝ :=
  match i.val, j.val, k.val with
  | 0, 0, 0 => 1
  | 1, 1, 0 => b
  | 1, 1, 1 => 1 - b - α
  | 1, 1, 2 => α
  | 2, 2, 0 => b
  | 2, 2, 2 => 1 - b
  | 3, 3, 0 => b
  | 3, 3, 3 => 1 - b
  | 0, 1, 0 | 1, 0, 0 => (1 + b - β₁ * k₁) / 2
  | 0, 1, 1 | 1, 0, 1 => (1 - b - α + β₁ * k₁) / 2
  | 0, 1, 2 | 1, 0, 2 => α / 2
  | 0, 2, 0 | 2, 0, 0 => (1 + b) / 2
  | 0, 2, 2 | 2, 0, 2 => (1 - b) / 2
  | 0, 3, 0 | 3, 0, 0 => (1 + b - β₁ * k₂) / 2
  | 0, 3, 1 | 3, 0, 1 => β₁ * k₂ / 2
  | 0, 3, 3 | 3, 0, 3 => (1 - b) / 2
  | 1, 2, 0 | 2, 1, 0 => b
  | 1, 2, 1 | 2, 1, 1 => (1 - b - α) / 2
  | 1, 2, 2 | 2, 1, 2 => (1 - b + α - β₂ * k₁) / 2
  | 1, 2, 3 | 2, 1, 3 => β₂ * k₁ / 2
  | 1, 3, 0 | 3, 1, 0 => b
  | 1, 3, 1 | 3, 1, 1 => (1 - b - α) / 2
  | 1, 3, 2 | 3, 1, 2 => α / 2
  | 1, 3, 3 | 3, 1, 3 => (1 - b) / 2
  | 2, 3, 0 | 3, 2, 0 => b
  | 2, 3, 2 | 3, 2, 2 => (1 - b - β₂ * k₂) / 2
  | 2, 3, 3 | 3, 2, 3 => (1 - b + β₂ * k₂) / 2
  | _, _, _ => 0

private lemma fin4_val_0 : (0 : Fin 4).val = 0 := rfl
private lemma fin4_val_1 : (1 : Fin 4).val = 1 := rfl
private lemma fin4_val_2 : (2 : Fin 4).val = 2 := rfl
private lemma fin4_val_3 : (3 : Fin 4).val = 3 := rfl

/-- `Papers.arxiv_2111_13430.sisiQSOCoeff` is symmetric in its first two indices. -/
theorem sisiQSOCoeff_symm (b α β₁ β₂ k₁ k₂ : ℝ) (i j k : Fin 4) :
    sisiQSOCoeff b α β₁ β₂ k₁ k₂ i j k = sisiQSOCoeff b α β₁ β₂ k₁ k₂ j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private lemma forall_fin4 {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3⟩

/-- Every parent pair $(i, j)$ in `Papers.arxiv_2111_13430.sisiQSOCoeff` has unit offspring sum
over $k$. -/
theorem sum_sisiQSOCoeff (b α β₁ β₂ k₁ k₂ : ℝ) (i j : Fin 4) :
    ∑ k, sisiQSOCoeff b α β₁ β₂ k₁ k₂ i j k = 1 := by
  revert i j
  rw [forall_fin4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [forall_fin4]; refine ⟨?_, ?_, ?_, ?_⟩) <;>
    (rw [Fin.sum_univ_four]
     simp only [sisiQSOCoeff, fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3]
     ring)

/-- On `simplex (Fin 4)`, `Papers.arxiv_2111_13430.sisiMap` coincides coordinatewise with the
homogeneous
quadratic map induced by `Papers.arxiv_2111_13430.sisiQSOCoeff`. -/
theorem sisiMap_eq_sum_sisiQSOCoeff_of_mem_simplex (b α β₁ β₂ k₁ k₂ : ℝ) {w : Fin 4 → ℝ}
    (hw : w ∈ simplex (Fin 4)) (k : Fin 4) :
    sisiMap b α β₁ β₂ k₁ k₂ w k =
      ∑ i, ∑ j, sisiQSOCoeff b α β₁ β₂ k₁ k₂ i j k * w i * w j := by
  have hsum : w 0 + w 1 + w 2 + w 3 = 1 := by
    simpa only [Fin.sum_univ_four] using sum_eq_one_of_mem_simplex hw
  have hw3 : w 3 = 1 - w 0 - w 1 - w 2 := by linarith
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
    Fin.sum_univ_four]
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sisiMap_zero, sisiMap_one, sisiMap_two,
      sisiMap_three, sisiForce_def, sisiQSOCoeff, fin4_val_0, fin4_val_1, fin4_val_2,
      fin4_val_3] <;>
    rw [hw3] <;>
    ring

/-- For nonnegative parameters $(b, \alpha, \beta_1, \beta_2, k_1, k_2)$, every entry of the
symmetric cubic tensor `Papers.arxiv_2111_13430.sisiQSOCoeff` is nonnegative if and only if
`(2.2)`
(`Papers.arxiv_2111_13430.IsSisiQSOCond`) holds. -/
theorem nonneg_sisiQSOCoeff_iff {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    (∀ i j k, 0 ≤ sisiQSOCoeff b α β₁ β₂ k₁ k₂ i j k) ↔ IsSisiQSOCond b α β₁ β₂ k₁ k₂ := by
  have hm11 : 0 ≤ β₁ * k₁ := mul_nonneg hβ₁ hk₁
  have hm12 : 0 ≤ β₁ * k₂ := mul_nonneg hβ₁ hk₂
  have hm21 : 0 ≤ β₂ * k₁ := mul_nonneg hβ₂ hk₁
  have hm22 : 0 ≤ β₂ * k₂ := mul_nonneg hβ₂ hk₂
  refine ⟨fun hP ↦ ?_, fun hc ↦ ?_⟩
  · have h111 : 0 ≤ 1 - b - α := hP 1 1 1
    have h010 : 0 ≤ (1 + b - β₁ * k₁) / 2 := hP 0 1 0
    have h011 : 0 ≤ (1 - b - α + β₁ * k₁) / 2 := hP 0 1 1
    have h030 : 0 ≤ (1 + b - β₁ * k₂) / 2 := hP 0 3 0
    have h122 : 0 ≤ (1 - b + α - β₂ * k₁) / 2 := hP 1 2 2
    have h232 : 0 ≤ (1 - b - β₂ * k₂) / 2 := hP 2 3 2
    rw [isSisiQSOCond_iff]
    refine ⟨hb, hα, hβ₁, hβ₂, hk₁, hk₂, by linarith, by linarith, by linarith, by linarith,
      abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · have e_zero : (0 : ℝ) ≤ 0 := le_rfl
    have e_one : (0 : ℝ) ≤ 1 := zero_le_one
    have e1 : 0 ≤ 1 - b - α := by linarith [hc.alpha_add_b_le_one]
    have e2 : 0 ≤ 1 - b := by linarith [hc.b_le_one]
    have e3 : 0 ≤ (1 + b - β₁ * k₁) / 2 := by linarith [hc.beta1_mul_k1_le_one_add_b]
    have e4 : 0 ≤ (1 - b - α + β₁ * k₁) / 2 := by linarith [hc.alpha_add_b_sub_beta1_mul_k1_le_one]
    have e5 : 0 ≤ α / 2 := by linarith
    have e6 : 0 ≤ (1 + b) / 2 := by linarith
    have e7 : 0 ≤ (1 - b) / 2 := by linarith [hc.b_le_one]
    have e8 : 0 ≤ (1 + b - β₁ * k₂) / 2 := by linarith [hc.beta1_mul_k2_le_one_add_b]
    have e9 : 0 ≤ β₁ * k₂ / 2 := by linarith
    have e10 : 0 ≤ (1 - b - α) / 2 := by linarith [hc.alpha_add_b_le_one]
    have e11 : 0 ≤ (1 - b + α - β₂ * k₁) / 2 := by
      linarith [hc.beta2_mul_k1_le_one_add_alpha_sub_b]
    have e12 : 0 ≤ β₂ * k₁ / 2 := by linarith
    have e13 : 0 ≤ (1 - b - β₂ * k₂) / 2 := by linarith [hc.b_add_beta2_mul_k2_le_one]
    have e14 : 0 ≤ (1 - b + β₂ * k₂) / 2 := by linarith [hc.b_le_one]
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp only [sisiQSOCoeff] <;> assumption

/-- Bundled `QuadraticStochasticOperator (Fin 4)` associated to `sisiMap` under parameter
condition `(2.2)` (`Papers.arxiv_2111_13430.IsSisiQSOCond`). -/
noncomputable def sisiQSO {b α β₁ β₂ k₁ k₂ : ℝ}
    (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) : QuadraticStochasticOperator (Fin 4) where
  coeff := sisiQSOCoeff b α β₁ β₂ k₁ k₂
  coeff_nonneg := (nonneg_sisiQSOCoeff_iff h.b_nonneg h.alpha_nonneg h.beta1_nonneg h.beta2_nonneg
    h.k1_nonneg h.k2_nonneg).mpr h
  coeff_symm := sisiQSOCoeff_symm b α β₁ β₂ k₁ k₂
  sum_coeff := sum_sisiQSOCoeff b α β₁ β₂ k₁ k₂

@[simp, grind =]
theorem coeff_sisiQSO {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂)
    (i j k : Fin 4) : (sisiQSO h).coeff i j k = sisiQSOCoeff b α β₁ β₂ k₁ k₂ i j k :=
  rfl

/-- On `simplex (Fin 4)`, the bundled operator `Papers.arxiv_2111_13430.sisiQSO h` agrees with
`Papers.arxiv_2111_13430.sisiMap`. -/
theorem sisiQSO_apply_of_mem_simplex {b α β₁ β₂ k₁ k₂ : ℝ} (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂)
    {w : Fin 4 → ℝ} (hw : w ∈ simplex (Fin 4)) :
    sisiQSO h w = sisiMap b α β₁ β₂ k₁ k₂ w := by
  ext k
  rw [QuadraticStochasticOperator.apply_eq]
  simp_rw [coeff_sisiQSO]
  exact (sisiMap_eq_sum_sisiQSOCoeff_of_mem_simplex b α β₁ β₂ k₁ k₂ hw k).symm

/-- Proposition 2.1 (QSO characterization): for nonnegative parameters
$(b, \alpha, \beta_1, \beta_2, k_1, k_2)$, the discrete-time SISI operator `sisiMap` is a quadratic
stochastic operator on `simplex (Fin 4)` if and only if `(2.2)` (`IsSisiQSOCond`) holds. -/
theorem isQuadraticStochasticOnSimplex_sisiMap_iff {b α β₁ β₂ k₁ k₂ : ℝ}
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    IsQuadraticStochasticOnSimplex (sisiMap b α β₁ β₂ k₁ k₂) ↔
      IsSisiQSOCond b α β₁ β₂ k₁ k₂ := by
  rw [isQuadraticStochasticOnSimplex_iff_nonneg (sisiQSOCoeff_symm b α β₁ β₂ k₁ k₂)
    (sum_sisiQSOCoeff b α β₁ β₂ k₁ k₂)
    (fun _ hw k ↦ sisiMap_eq_sum_sisiQSOCoeff_of_mem_simplex b α β₁ β₂ k₁ k₂ hw k)]
  exact nonneg_sisiQSOCoeff_iff hb hα hβ₁ hβ₂ hk₁ hk₂

/-- Proposition 2.1 (simplex invariance): under parameter condition `(2.2)` (`IsSisiQSOCond`),
`sisiMap` maps `simplex (Fin 4)` into itself. -/
theorem mapsTo_sisiMap_simplex_of_isSisiQSOCond {b α β₁ β₂ k₁ k₂ : ℝ}
    (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) :
    Set.MapsTo (sisiMap b α β₁ β₂ k₁ k₂) (simplex (Fin 4)) (simplex (Fin 4)) := by
  have hqso : IsQuadraticStochasticOnSimplex (sisiMap b α β₁ β₂ k₁ k₂) :=
    (isQuadraticStochasticOnSimplex_sisiMap_iff h.b_nonneg h.alpha_nonneg h.beta1_nonneg
      h.beta2_nonneg h.k1_nonneg h.k2_nonneg).mpr h
  exact hqso.mapsTo_simplex

/-- Every iterate `(sisiMap b α β₁ β₂ k₁ k₂)^[n]` preserves `simplex (Fin 4)` under `(2.2)`. -/
theorem iterate_sisiMap_mem_simplex {b α β₁ β₂ k₁ k₂ : ℝ}
    (h : IsSisiQSOCond b α β₁ β₂ k₁ k₂) (n : ℕ) {w : Fin 4 → ℝ} (hw : w ∈ simplex (Fin 4)) :
    (sisiMap b α β₁ β₂ k₁ k₂)^[n] w ∈ simplex (Fin 4) :=
  (mapsTo_sisiMap_simplex_of_isSisiQSOCond h).iterate n hw

/-- Counterexample for the converse of Proposition 2.1: at the strictly positive parameters
$(b, \alpha, \beta_1, \beta_2, k_1, k_2) = (\tfrac{1}{5}, \tfrac{1}{10}, \tfrac{3}{2},
\tfrac{1}{10}, \tfrac{1}{2}, 1)$, the operator `sisiMap` maps `simplex (Fin 4)` into itself, yet
fails `(2.2)` (`|b - β₁ * k₂| = 13 / 10 > 1`) and is not a quadratic stochastic operator on
`simplex (Fin 4)`. -/
theorem counterexample_prop21_mapsTo_not_isSisiQSOCond :
    Set.MapsTo (sisiMap (1 / 5) (1 / 10) (3 / 2) (1 / 10) (1 / 2) 1)
        (simplex (Fin 4)) (simplex (Fin 4)) ∧
      ¬ IsSisiQSOCond (1 / 5) (1 / 10) (3 / 2) (1 / 10) (1 / 2) 1 ∧
      ¬ IsQuadraticStochasticOnSimplex
          (sisiMap (1 / 5) (1 / 10) (3 / 2) (1 / 10) (1 / 2) 1) := by
  have hnot_cond : ¬ IsSisiQSOCond (1 / 5) (1 / 10) (3 / 2) (1 / 10) (1 / 2) 1 := by
    rw [isSisiQSOCond_iff]
    norm_num
  have hnot_qso :
      ¬ IsQuadraticStochasticOnSimplex
          (sisiMap (1 / 5) (1 / 10) (3 / 2) (1 / 10) (1 / 2) 1) := by
    rw [isQuadraticStochasticOnSimplex_sisiMap_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    exact hnot_cond
  refine ⟨fun w hw ↦ ?_, hnot_cond, hnot_qso⟩
  rw [mem_simplex_iff]
  refine ⟨fun k ↦ ?_, sum_sisiMap_of_mem_simplex _ _ _ _ _ _ hw⟩
  have hw0 : 0 ≤ w 0 := nonneg_of_mem_simplex hw 0
  have hw1 : 0 ≤ w 1 := nonneg_of_mem_simplex hw 1
  have hw2 : 0 ≤ w 2 := nonneg_of_mem_simplex hw 2
  have hw3 : 0 ≤ w 3 := nonneg_of_mem_simplex hw 3
  have hsum : w 0 + w 1 + w 2 + w 3 = 1 := by
    simpa only [Fin.sum_univ_four] using sum_eq_one_of_mem_simplex hw
  have hF_le : (1 / 2 : ℝ) * w 1 + 1 * w 3 ≤ 1 - w 0 := by linarith
  fin_cases k
  · simp only [Fin.zero_eta, sisiMap_zero, sisiForce_def]
    have hprod : ((1 / 2 : ℝ) * w 1 + 1 * w 3) * w 0 ≤ (1 - w 0) * w 0 :=
      mul_le_mul_of_nonneg_right hF_le hw0
    nlinarith [sq_nonneg (w 0 - 7 / 30)]
  · simp only [Fin.mk_one, sisiMap_one, sisiForce_def]
    nlinarith [mul_nonneg hw1 hw0, mul_nonneg hw3 hw0]
  · simp only [Fin.reduceFinMk, sisiMap_two, sisiForce_def]
    have hF_le_one : (1 / 2 : ℝ) * w 1 + 1 * w 3 ≤ 1 := by linarith
    have hprod2 : ((1 / 2 : ℝ) * w 1 + 1 * w 3) * w 2 ≤ 1 * w 2 :=
      mul_le_mul_of_nonneg_right hF_le_one hw2
    linarith
  · simp only [Fin.reduceFinMk, sisiMap_three, sisiForce_def]
    nlinarith [mul_nonneg hw1 hw2, mul_nonneg hw3 hw2]

end QSOCharacterization

/-! ### Simplex Vertices, Boundary Faces, Equilibria, and Endemic Equation `(2.3)` -/

section FacesAndEquilibria

/-- Disease-free vertex $\lambda_1 = (1, 0, 0, 0) \in S^3$. -/
def sisiLambda1 : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- Second simplex vertex $\lambda_2 = (0, 1, 0, 0) \in S^3$. -/
def sisiLambda2 : Fin 4 → ℝ := ![0, 1, 0, 0]

/-- Third simplex vertex $\lambda_3 = (0, 0, 1, 0) \in S^3$. -/
def sisiLambda3 : Fin 4 → ℝ := ![0, 0, 1, 0]

/-- Fourth simplex vertex $\lambda_4 = (0, 0, 0, 1) \in S^3$. -/
def sisiLambda4 : Fin 4 → ℝ := ![0, 0, 0, 1]

theorem sisiLambda1_def : sisiLambda1 = ![1, 0, 0, 0] := rfl
theorem sisiLambda2_def : sisiLambda2 = ![0, 1, 0, 0] := rfl
theorem sisiLambda3_def : sisiLambda3 = ![0, 0, 1, 0] := rfl
theorem sisiLambda4_def : sisiLambda4 = ![0, 0, 0, 1] := rfl

@[simp, grind =] theorem sisiLambda1_zero : sisiLambda1 0 = 1 := rfl
@[simp, grind =] theorem sisiLambda1_one : sisiLambda1 1 = 0 := rfl
@[simp, grind =] theorem sisiLambda1_two : sisiLambda1 2 = 0 := rfl
@[simp, grind =] theorem sisiLambda1_three : sisiLambda1 3 = 0 := rfl

@[simp, grind =] theorem sisiLambda2_zero : sisiLambda2 0 = 0 := rfl
@[simp, grind =] theorem sisiLambda2_one : sisiLambda2 1 = 1 := rfl
@[simp, grind =] theorem sisiLambda2_two : sisiLambda2 2 = 0 := rfl
@[simp, grind =] theorem sisiLambda2_three : sisiLambda2 3 = 0 := rfl

@[simp, grind =] theorem sisiLambda3_zero : sisiLambda3 0 = 0 := rfl
@[simp, grind =] theorem sisiLambda3_one : sisiLambda3 1 = 0 := rfl
@[simp, grind =] theorem sisiLambda3_two : sisiLambda3 2 = 1 := rfl
@[simp, grind =] theorem sisiLambda3_three : sisiLambda3 3 = 0 := rfl

@[simp, grind =] theorem sisiLambda4_zero : sisiLambda4 0 = 0 := rfl
@[simp, grind =] theorem sisiLambda4_one : sisiLambda4 1 = 0 := rfl
@[simp, grind =] theorem sisiLambda4_two : sisiLambda4 2 = 0 := rfl
@[simp, grind =] theorem sisiLambda4_three : sisiLambda4 3 = 1 := rfl

/-- $\lambda_1 \in S^3$. -/
theorem sisiLambda1_mem_simplex : sisiLambda1 ∈ simplex (Fin 4) := by
  rw [mem_simplex_iff, Fin.sum_univ_four]
  refine ⟨fun i ↦ ?_, by norm_num⟩
  fin_cases i <;> norm_num

/-- $\lambda_2 \in S^3$. -/
theorem sisiLambda2_mem_simplex : sisiLambda2 ∈ simplex (Fin 4) := by
  rw [mem_simplex_iff, Fin.sum_univ_four]
  refine ⟨fun i ↦ ?_, by norm_num⟩
  fin_cases i <;> norm_num

/-- $\lambda_3 \in S^3$. -/
theorem sisiLambda3_mem_simplex : sisiLambda3 ∈ simplex (Fin 4) := by
  rw [mem_simplex_iff, Fin.sum_univ_four]
  refine ⟨fun i ↦ ?_, by norm_num⟩
  fin_cases i <;> norm_num

/-- $\lambda_4 \in S^3$. -/
theorem sisiLambda4_mem_simplex : sisiLambda4 ∈ simplex (Fin 4) := by
  rw [mem_simplex_iff, Fin.sum_univ_four]
  refine ⟨fun i ↦ ?_, by norm_num⟩
  fin_cases i <;> norm_num

/-- Edge $\Lambda_5 = \{(x, u, y, v) \in S^3 : x = u = 0\}$. -/
def sisiFace5 : Set (Fin 4 → ℝ) := { w | w ∈ simplex (Fin 4) ∧ w 0 = 0 ∧ w 1 = 0 }

/-- Edge $\Lambda_6 = \{(x, u, y, v) \in S^3 : x = y = 0\}$. -/
def sisiFace6 : Set (Fin 4 → ℝ) := { w | w ∈ simplex (Fin 4) ∧ w 0 = 0 ∧ w 2 = 0 }

/-- Edge $\Lambda_7 = \{(x, u, y, v) \in S^3 : x = v = 0\}$. -/
def sisiFace7 : Set (Fin 4 → ℝ) := { w | w ∈ simplex (Fin 4) ∧ w 0 = 0 ∧ w 3 = 0 }

/-- Edge $\Lambda_8 = \{(x, u, y, v) \in S^3 : u = y = 0\}$. -/
def sisiFace8 : Set (Fin 4 → ℝ) := { w | w ∈ simplex (Fin 4) ∧ w 1 = 0 ∧ w 2 = 0 }

/-- Disease-free edge $\Lambda_9 = \{(x, u, y, v) \in S^3 : u = v = 0\}$. -/
def sisiFace9 : Set (Fin 4 → ℝ) := { w | w ∈ simplex (Fin 4) ∧ w 1 = 0 ∧ w 3 = 0 }

/-- Edge $\Lambda_{10} = \{(x, u, y, v) \in S^3 : y = v = 0\}$. -/
def sisiFace10 : Set (Fin 4 → ℝ) := { w | w ∈ simplex (Fin 4) ∧ w 2 = 0 ∧ w 3 = 0 }

/-- Facet $\Lambda_{11} = \{(x, u, y, v) \in S^3 : x = 0\}$. -/
def sisiFace11 : Set (Fin 4 → ℝ) := { w | w ∈ simplex (Fin 4) ∧ w 0 = 0 }

/-- Facet $\Lambda_{12} = \{(x, u, y, v) \in S^3 : u = 0\}$. -/
def sisiFace12 : Set (Fin 4 → ℝ) := { w | w ∈ simplex (Fin 4) ∧ w 1 = 0 }

/-- Facet $\Lambda_{13} = \{(x, u, y, v) \in S^3 : y = 0\}$. -/
def sisiFace13 : Set (Fin 4 → ℝ) := { w | w ∈ simplex (Fin 4) ∧ w 2 = 0 }

/-- Facet $\Lambda_{14} = \{(x, u, y, v) \in S^3 : v = 0\}$. -/
def sisiFace14 : Set (Fin 4 → ℝ) := { w | w ∈ simplex (Fin 4) ∧ w 3 = 0 }

@[simp, grind =]
theorem mem_sisiFace5_iff {w : Fin 4 → ℝ} :
    w ∈ sisiFace5 ↔ w ∈ simplex (Fin 4) ∧ w 0 = 0 ∧ w 1 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_sisiFace6_iff {w : Fin 4 → ℝ} :
    w ∈ sisiFace6 ↔ w ∈ simplex (Fin 4) ∧ w 0 = 0 ∧ w 2 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_sisiFace7_iff {w : Fin 4 → ℝ} :
    w ∈ sisiFace7 ↔ w ∈ simplex (Fin 4) ∧ w 0 = 0 ∧ w 3 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_sisiFace8_iff {w : Fin 4 → ℝ} :
    w ∈ sisiFace8 ↔ w ∈ simplex (Fin 4) ∧ w 1 = 0 ∧ w 2 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_sisiFace9_iff {w : Fin 4 → ℝ} :
    w ∈ sisiFace9 ↔ w ∈ simplex (Fin 4) ∧ w 1 = 0 ∧ w 3 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_sisiFace10_iff {w : Fin 4 → ℝ} :
    w ∈ sisiFace10 ↔ w ∈ simplex (Fin 4) ∧ w 2 = 0 ∧ w 3 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_sisiFace11_iff {w : Fin 4 → ℝ} :
    w ∈ sisiFace11 ↔ w ∈ simplex (Fin 4) ∧ w 0 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_sisiFace12_iff {w : Fin 4 → ℝ} :
    w ∈ sisiFace12 ↔ w ∈ simplex (Fin 4) ∧ w 1 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_sisiFace13_iff {w : Fin 4 → ℝ} :
    w ∈ sisiFace13 ↔ w ∈ simplex (Fin 4) ∧ w 2 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_sisiFace14_iff {w : Fin 4 → ℝ} :
    w ∈ sisiFace14 ↔ w ∈ simplex (Fin 4) ∧ w 3 = 0 := Iff.rfl

/-- Boundary equilibrium $\lambda_{15} = \bigl(\frac{b}{\beta_1 k_1},
\frac{\beta_1 k_1 - b}{\beta_1 k_1}, 0, 0\bigr)$ for the $\alpha = 0$ regime. -/
noncomputable def sisiLambda15 (b β₁ k₁ : ℝ) : Fin 4 → ℝ :=
  ![b / (β₁ * k₁), (β₁ * k₁ - b) / (β₁ * k₁), 0, 0]

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiLambda15`. -/
theorem sisiLambda15_def (b β₁ k₁ : ℝ) :
    sisiLambda15 b β₁ k₁ = ![b / (β₁ * k₁), (β₁ * k₁ - b) / (β₁ * k₁), 0, 0] :=
  rfl

@[simp, grind =]
theorem sisiLambda15_zero (b β₁ k₁ : ℝ) : sisiLambda15 b β₁ k₁ 0 = b / (β₁ * k₁) := rfl

@[simp, grind =]
theorem sisiLambda15_one (b β₁ k₁ : ℝ) : sisiLambda15 b β₁ k₁ 1 = (β₁ * k₁ - b) / (β₁ * k₁) := rfl

@[simp, grind =]
theorem sisiLambda15_two (b β₁ k₁ : ℝ) : sisiLambda15 b β₁ k₁ 2 = 0 := rfl

@[simp, grind =]
theorem sisiLambda15_three (b β₁ k₁ : ℝ) : sisiLambda15 b β₁ k₁ 3 = 0 := rfl

/-- When $0 < b < \beta_1 k_1$, $\lambda_{15}$ belongs to `simplex (Fin 4)`. -/
theorem sisiLambda15_mem_simplex {b β₁ k₁ : ℝ} (hb : 0 < b) (hbk : b < β₁ * k₁) :
    sisiLambda15 b β₁ k₁ ∈ simplex (Fin 4) := by
  have hpos : 0 < β₁ * k₁ := hb.trans hbk
  rw [mem_simplex_iff, Fin.sum_univ_four]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact div_nonneg hb.le hpos.le
    · exact div_nonneg (sub_nonneg.mpr hbk.le) hpos.le
    · exact le_rfl
    · exact le_rfl
  · simp only [sisiLambda15_zero, sisiLambda15_one, sisiLambda15_two, sisiLambda15_three]
    field_simp [left_ne_zero_of_mul hpos.ne', right_ne_zero_of_mul hpos.ne']
    ring

/-- Boundary equilibrium $\lambda_{16} = \bigl(\frac{b + \alpha}{\beta_1 k_1},
\frac{b(\beta_1 k_1 - b - \alpha)}{\beta_1 k_1 (b + \alpha)},
\frac{\alpha(\beta_1 k_1 - b - \alpha)}{\beta_1 k_1 (b + \alpha)}, 0\bigr)$ for the $\beta_2 = 0$
regime. -/
noncomputable def sisiLambda16 (b α β₁ k₁ : ℝ) : Fin 4 → ℝ :=
  ![(b + α) / (β₁ * k₁),
    b * (β₁ * k₁ - b - α) / (β₁ * k₁ * (b + α)),
    α * (β₁ * k₁ - b - α) / (β₁ * k₁ * (b + α)),
    0]

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiLambda16`. -/
theorem sisiLambda16_def (b α β₁ k₁ : ℝ) :
    sisiLambda16 b α β₁ k₁ =
      ![(b + α) / (β₁ * k₁),
        b * (β₁ * k₁ - b - α) / (β₁ * k₁ * (b + α)),
        α * (β₁ * k₁ - b - α) / (β₁ * k₁ * (b + α)),
        0] :=
  rfl

@[simp, grind =]
theorem sisiLambda16_zero (b α β₁ k₁ : ℝ) :
    sisiLambda16 b α β₁ k₁ 0 = (b + α) / (β₁ * k₁) := rfl

@[simp, grind =]
theorem sisiLambda16_one (b α β₁ k₁ : ℝ) :
    sisiLambda16 b α β₁ k₁ 1 = b * (β₁ * k₁ - b - α) / (β₁ * k₁ * (b + α)) := rfl

@[simp, grind =]
theorem sisiLambda16_two (b α β₁ k₁ : ℝ) :
    sisiLambda16 b α β₁ k₁ 2 = α * (β₁ * k₁ - b - α) / (β₁ * k₁ * (b + α)) := rfl

@[simp, grind =]
theorem sisiLambda16_three (b α β₁ k₁ : ℝ) :
    sisiLambda16 b α β₁ k₁ 3 = 0 := rfl

/-- When $0 < b$, $0 \le \alpha$, and $b + \alpha < \beta_1 k_1$, $\lambda_{16}$ belongs to
`simplex (Fin 4)`. -/
theorem sisiLambda16_mem_simplex {b α β₁ k₁ : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) (hbk : b + α < β₁ * k₁) :
    sisiLambda16 b α β₁ k₁ ∈ simplex (Fin 4) := by
  have hba : 0 < b + α := by linarith
  have hpos : 0 < β₁ * k₁ := hba.trans hbk
  have hdiff : 0 ≤ β₁ * k₁ - b - α := by linarith
  have hden : 0 < β₁ * k₁ * (b + α) := mul_pos hpos hba
  rw [mem_simplex_iff, Fin.sum_univ_four]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact div_nonneg hba.le hpos.le
    · exact div_nonneg (mul_nonneg hb.le hdiff) hden.le
    · exact div_nonneg (mul_nonneg hα hdiff) hden.le
    · exact le_rfl
  · simp only [sisiLambda16_zero, sisiLambda16_one, sisiLambda16_two, sisiLambda16_three]
    field_simp [left_ne_zero_of_mul hpos.ne', right_ne_zero_of_mul hpos.ne', hba.ne']
    ring

/-- Endemic equilibrium candidate $\lambda_{17}(A)$ parameterized by the force of infection $A$:
$\bigl(\frac{b}{b + \beta_1 A}, \frac{b \beta_1 A}{(b + \beta_1 A)(b + \alpha)},
\frac{\alpha b \beta_1 A}{(b + \beta_1 A)(b + \beta_2 A)(b + \alpha)},
\frac{\alpha \beta_1 \beta_2 A^2}{(b + \beta_1 A)(b + \beta_2 A)(b + \alpha)}\bigr)$. -/
noncomputable def sisiLambda17 (b α β₁ β₂ A : ℝ) : Fin 4 → ℝ :=
  ![b / (b + β₁ * A),
    b * β₁ * A / ((b + β₁ * A) * (b + α)),
    α * b * β₁ * A / ((b + β₁ * A) * (b + β₂ * A) * (b + α)),
    α * β₁ * β₂ * A ^ 2 / ((b + β₁ * A) * (b + β₂ * A) * (b + α))]

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiLambda17`. -/
theorem sisiLambda17_def (b α β₁ β₂ A : ℝ) :
    sisiLambda17 b α β₁ β₂ A =
      ![b / (b + β₁ * A),
        b * β₁ * A / ((b + β₁ * A) * (b + α)),
        α * b * β₁ * A / ((b + β₁ * A) * (b + β₂ * A) * (b + α)),
        α * β₁ * β₂ * A ^ 2 / ((b + β₁ * A) * (b + β₂ * A) * (b + α))] :=
  rfl

@[simp, grind =]
theorem sisiLambda17_zero (b α β₁ β₂ A : ℝ) :
    sisiLambda17 b α β₁ β₂ A 0 = b / (b + β₁ * A) := rfl

@[simp, grind =]
theorem sisiLambda17_one (b α β₁ β₂ A : ℝ) :
    sisiLambda17 b α β₁ β₂ A 1 = b * β₁ * A / ((b + β₁ * A) * (b + α)) := rfl

@[simp, grind =]
theorem sisiLambda17_two (b α β₁ β₂ A : ℝ) :
    sisiLambda17 b α β₁ β₂ A 2 =
      α * b * β₁ * A / ((b + β₁ * A) * (b + β₂ * A) * (b + α)) := rfl

@[simp, grind =]
theorem sisiLambda17_three (b α β₁ β₂ A : ℝ) :
    sisiLambda17 b α β₁ β₂ A 3 =
      α * β₁ * β₂ * A ^ 2 / ((b + β₁ * A) * (b + β₂ * A) * (b + α)) := rfl

/-- For $0 < b$ and $0 \le \alpha, \beta_1, \beta_2, A$, $\lambda_{17}(A)$ belongs to
`simplex (Fin 4)`. -/
theorem sisiLambda17_mem_simplex {b α β₁ β₂ A : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hA : 0 ≤ A) :
    sisiLambda17 b α β₁ β₂ A ∈ simplex (Fin 4) := by
  have hd1 : 0 < b + β₁ * A := by nlinarith
  have hd2 : 0 < b + β₂ * A := by nlinarith
  have hd3 : 0 < b + α := by linarith
  rw [mem_simplex_iff, Fin.sum_univ_four]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact div_nonneg hb.le hd1.le
    · exact div_nonneg (mul_nonneg (mul_nonneg hb.le hβ₁) hA) (mul_pos hd1 hd3).le
    · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα hb.le) hβ₁) hA)
        (mul_pos (mul_pos hd1 hd2) hd3).le
    · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα hβ₁) hβ₂) (sq_nonneg A))
        (mul_pos (mul_pos hd1 hd2) hd3).le
  · simp only [sisiLambda17_zero, sisiLambda17_one, sisiLambda17_two, sisiLambda17_three]
    field_simp [hd1.ne', hd2.ne', hd3.ne']
    ring

/-- Scalar endemic fixed-point equation `(2.3)`:
$1 = \frac{b \beta_1 k_1}{(b + \beta_1 A)(b + \alpha)} +
\frac{\alpha \beta_1 \beta_2 k_2 A}{(b + \beta_1 A)(b + \beta_2 A)(b + \alpha)}$. -/
def IsSisiEndemicRoot (b α β₁ β₂ k₁ k₂ A : ℝ) : Prop :=
  1 = b * β₁ * k₁ / ((b + β₁ * A) * (b + α)) +
      α * β₁ * β₂ * k₂ * A / ((b + β₁ * A) * (b + β₂ * A) * (b + α))

/-- Definitional unfolding of `Papers.arxiv_2111_13430.IsSisiEndemicRoot`. -/
theorem isSisiEndemicRoot_def (b α β₁ β₂ k₁ k₂ A : ℝ) :
    IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A =
      (1 = b * β₁ * k₁ / ((b + β₁ * A) * (b + α)) +
        α * β₁ * β₂ * k₂ * A / ((b + β₁ * A) * (b + β₂ * A) * (b + α))) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2111_13430.IsSisiEndemicRoot`. -/
@[simp, grind =]
theorem isSisiEndemicRoot_iff {b α β₁ β₂ k₁ k₂ A : ℝ} :
    IsSisiEndemicRoot b α β₁ β₂ k₁ k₂ A ↔
      1 = b * β₁ * k₁ / ((b + β₁ * A) * (b + α)) +
        α * β₁ * β₂ * k₂ * A / ((b + β₁ * A) * (b + β₂ * A) * (b + α)) :=
  Iff.rfl

/-- Set of fixed points of `Papers.arxiv_2111_13430.sisiMap` lying in `simplex (Fin 4)`. -/
def sisiSimplexFixedPts (b α β₁ β₂ k₁ k₂ : ℝ) : Set (Fin 4 → ℝ) :=
  { w | w ∈ simplex (Fin 4) ∧ Function.IsFixedPt (sisiMap b α β₁ β₂ k₁ k₂) w }

/-- Definitional unfolding of `Papers.arxiv_2111_13430.sisiSimplexFixedPts`. -/
theorem sisiSimplexFixedPts_def (b α β₁ β₂ k₁ k₂ : ℝ) :
    sisiSimplexFixedPts b α β₁ β₂ k₁ k₂ =
      { w | w ∈ simplex (Fin 4) ∧ Function.IsFixedPt (sisiMap b α β₁ β₂ k₁ k₂) w } :=
  rfl

/-- Membership characterization for `Papers.arxiv_2111_13430.sisiSimplexFixedPts`. -/
@[simp, grind =]
theorem mem_sisiSimplexFixedPts_iff {b α β₁ β₂ k₁ k₂ : ℝ} {w : Fin 4 → ℝ} :
    w ∈ sisiSimplexFixedPts b α β₁ β₂ k₁ k₂ ↔
      w ∈ simplex (Fin 4) ∧ Function.IsFixedPt (sisiMap b α β₁ β₂ k₁ k₂) w :=
  Iff.rfl

end FacesAndEquilibria

end Papers.arxiv_2111_13430
