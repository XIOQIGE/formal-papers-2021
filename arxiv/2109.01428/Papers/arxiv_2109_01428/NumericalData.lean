module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sana Ben Abdallah, Dhafer Saidane, Mihaly
   Petreczky, "Application of robust control for CSR formalization and stakeholders interest",
   arXiv:2109.01428 (arXiv:2109.01428v1), https://arxiv.org/abs/2109.01428. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2109_01428.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Numerical Banking Model Constants and Matrix Certificates for `arXiv:2109.01428`

Exact rational tables and positive-definiteness / Schur-stability certificates for the 5-state,
1-input, 3-stakeholder banking model in Section 4 and Appendix B of `arXiv:2109.01428`
(`arXiv:2109.01428v1`).

## Main declarations

- `bankStateBoxPct`, `bankInputBoxPct`, `bankA`, `bankB`, `bankX0`, `bankU0`, `bankHPaper`,
  `bankHExact`, `bankK`, `bankQInv`, `bankQ`, `bankX0In`, `bankX0Out`.
- `bankQInv_posDef`, `bankStein_posDef`, `bankClosedLoop_isSchurStable`,
  `bankInputBlkVal_posDef`, `bankStateBlkVal0_posDef`..`bankStateBlkVal4_posDef`.

## Source correspondence

- `ManuscriptArxiv.tex` (`arXiv:2109.01428v1`), Section 4 and
  Appendix B (`Tables 1--8`, `\eqref{util_num2}`--`\eqref{util_num3}`,
  `\eqref{choice:disturbance2}`).

## Formalization notes

See `README.md#formalization-notes` for Table 3 (`h` vs `h_exact`), `g_5`/`g_6` swap, and
Appendix B.2 formula discrepancies verified against these exact constants in `NumericalModel.lean`.
-/

public section

namespace Papers.arxiv_2109_01428

open scoped Matrix

/-- Helper constructing a `5 × 5` real matrix from five row vectors. -/
noncomputable def rowMat5 (r0 r1 r2 r3 r4 : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![r0, r1, r2, r3, r4]

/-- Helper constructing a `6 × 6` real matrix from six row vectors. -/
noncomputable def rowMat6 (r0 r1 r2 r3 r4 r5 : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![r0, r1, r2, r3, r4, r5]

/-! ### Tables 1 and 6: State and Input Box Bounds -/

/-- Banking state box bounds in raw unit scale. -/
noncomputable def bankStateBoxRaw : BoxBounds 5 where
  lower := ![-0.67, -0.02, 0, 0.1, 0.015]
  upper := ![1.3, 0.01, 0.15, 0.64, 0.31]
  lower_le_upper := fun i ↦ by fin_cases i <;> norm_num

/-- Banking input box bounds in raw unit scale. -/
noncomputable def bankInputBoxRaw : BoxBounds 1 where
  lower := ![0.005]
  upper := ![0.14]
  lower_le_upper := fun i ↦ by fin_cases i; norm_num

/-- Banking state box bounds in percentage scale matching `bankX0`. -/
noncomputable def bankStateBoxPct : BoxBounds 5 where
  lower := ![-67, -2, 0, 9.86, 1.52]
  upper := ![103, 1, 15, 63.91, 31.05]
  lower_le_upper := fun i ↦ by fin_cases i <;> norm_num

/-- Banking input box bounds in percentage scale matching `bankU0`. -/
noncomputable def bankInputBoxPct : BoxBounds 1 where
  lower := ![0.51]
  upper := ![14]
  lower_le_upper := fun i ↦ by fin_cases i; norm_num

/-- Half-width state margins `μ_i` inside `bankStateBoxPct` around `bankX0`. -/
noncomputable def bankStateMargins : Fin 5 → ℝ := ![40.36, 0.9, 0.1, 20.39, 11.28]

/-! ### Tables 2 and 3: Expert Matrices, Rescaled Model, and Equilibrium -/

/-- Unscaled expert state-interaction matrix `\hat{A}` for the banking model. -/
noncomputable def bankAhat : Matrix (Fin 5) (Fin 5) ℝ :=
  rowMat5
    ![1, (4 / 5), (-1 / 5), (1 / 2), (1 / 5)]
    ![(1 / 5), 1, (-2 / 5), (3 / 5), (1 / 2)]
    ![0, (-2 / 5), 1, 0, (7 / 10)]
    ![(1 / 5), (1 / 2), (-4 / 5), 1, (2 / 5)]
    ![0, (3 / 10), (1 / 2), (1 / 2), 1]

/-- Unscaled expert input-influence matrix `\hat{B}` for the banking model. -/
noncomputable def bankBhat : Matrix (Fin 5) (Fin 1) ℝ :=
  Matrix.replicateCol (Fin 1) ![0.3, 0.2, 0, 0.2, 0.4]

/-- Diagonal state-scaling entries `T_1..T_5` for the banking model. -/
noncomputable def bankT5 : Fin 5 → ℝ := ![0.0248, 10, 10, 0.049, 3.3333]

/-- Rescaled banking state-transition matrix `A`. -/
noncomputable def bankA : Matrix (Fin 5) (Fin 5) ℝ :=
  rowMat5
    ![(1 / 2), (807249 / 5000), (-50453 / 1250), (4949 / 10000), (134541 / 10000)]
    ![(1 / 5000), (1 / 2), (-1 / 5), (3 / 2000), (833 / 10000)]
    ![0, (-1 / 5), (1 / 2), 0, (1167 / 10000)]
    ![(101 / 2000), (509759 / 10000), (-163123 / 2000), (1 / 2), (8496 / 625)]
    ![0, (9 / 20), (3 / 4), (37 / 10000), (1 / 2)]

/-- Rescaled banking input matrix `B`. -/
noncomputable def bankB : Matrix (Fin 5) (Fin 1) ℝ :=
  Matrix.replicateCol (Fin 1) ![12.1087, 0.02, 0, 4.0781, 0.12]

/-- Candidate equilibrium state vector `x_0` for the banking model. -/
noncomputable def bankX0 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![62.64, 0.1, 0.1, 30.25, 12.8]

/-- Equilibrium input vector `u_0` for the banking model. -/
noncomputable def bankU0 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![0.61]

/-- Rounded affine offset vector `h` printed for the banking model. -/
noncomputable def bankHPaper : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![-175.43, -1.07, -1.42, -161.54, 6.1]

/-- Exact affine offset vector `h_exact := x_0 - A x_0 - B u_0` making `(x_0, u_0)` exact. -/
noncomputable def bankHExact : EuclideanSpace ℝ (Fin 5) :=
  bankX0 - WithLp.toLp 2 (bankA *ᵥ bankX0.ofLp + bankB *ᵥ bankU0.ofLp)

/-! ### Tables 7 and 8: Synthesized Gain, Ellipsoid, Initial States, and Disturbance -/

/-- Synthesized state-feedback gain matrix `K` for the banking model. -/
noncomputable def bankK : Matrix (Fin 1) (Fin 5) ℝ :=
  Matrix.replicateRow (Fin 1) ![0.0111, 10.7842, -6.7095, 0.0393, 1.5343]

/-- Inverse ellipsoid shape matrix `Q⁻¹` for the banking model. -/
noncomputable def bankQInv : Matrix (Fin 5) (Fin 5) ℝ :=
  rowMat5
    ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000)]
    ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000), (-537 / 2000), (-175087 / 10000)]
    ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000), (-249 / 1000), (-37149 / 2000)]
    ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500)]
    ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000), (-203 / 2500), (268491 / 10000)]

/-- Ellipsoid shape matrix `Q := (bankQInv)⁻¹`. -/
noncomputable def bankQ : Matrix (Fin 5) (Fin 5) ℝ := bankQInv⁻¹

/-- Simulation initial state inside the banking ellipsoid `openEllipsoid bankX0 bankQ`. -/
noncomputable def bankX0In : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![99.23, 0.16, 0.16, 43.93, 12.99]

/-- Simulation initial state outside the banking ellipsoid `openEllipsoid bankX0 bankQ`. -/
noncomputable def bankX0Out : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![85, 0.5, 7.5, 27.03, 14.77]

/-- Five-dimensional state disturbance amplitude vector for the banking simulation. -/
noncomputable def bankDisturbance : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![40.3624, 0.1, 0.1, 20.3904, 0.3]

/-! ### Tables 5 and 6: Multi-Attribute and Single-Attribute Utility Parameters -/

/-- Overall multi-attribute utility scaling constants `K_1, K_2, K_3`. -/
noncomputable def bankBigK : Fin 3 → ℝ := ![-0.35854, -0.409837, -0.333333]

/-- Single-attribute utility scaling weights `k_1..k_6`. -/
noncomputable def bankSmallK : Fin 6 → ℝ := ![0.59, 0.52, 0.52, 0.61, 0.5, 0.6]

/-- Single-attribute utility offset constants `a_k`. -/
noncomputable def bankSaufA : Fin 6 → ℝ := ![0.3535, 0.597, -0.2919, 0.1441, -0.08086, -0.428]

/-- Single-attribute utility multiplier constants `b_k`. -/
noncomputable def bankSaufB : Fin 6 → ℝ := ![0.7625, 5.686, 1.276, 1.342, 1.172, 1.461]

/-- Single-attribute utility rate constants `c_k`. -/
noncomputable def bankSaufC : Fin 6 → ℝ := ![0.7625, 5.686, -9.923, 1.342, -8.528, -8.653]

/-- Piecewise-linear interpolation knot points `[s_{k,1}, ..., s_{k,5}]` for `k ∈ {3, 4, 5, 6}`. -/
noncomputable def bankKnotPoints : Fin 4 → Fin 5 → ℝ :=
  ![![15, 8, 5.5, 1.7, 0],
    ![9.86, 20.5, 30.5, 50, 63.91],
    ![31.05, 14.5, 9, 3, 1.52],
    ![14, 9, 5.5, 2, 0.51]]

/-! ### Precomputed Exact Matrices and Congruence Certificates -/

/-- Exact closed-loop matrix `A - B * K`. -/
private noncomputable def bankAclVal : Matrix (Fin 5) (Fin 5) ℝ :=
  rowMat5
    ![(36559343 / 100000000), (1543357873 / 50000000), (817618453 / 20000000),
      (1902809 / 100000000), (-512427841 / 100000000)]
    ![(-11 / 500000), (71079 / 250000), (-6581 / 100000), (357 / 500000), (26307 / 500000)]
    ![0, (-1 / 5), (1 / 2), 0, (1167 / 10000)]
    ![(523309 / 100000000), (349842699 / 50000000), (-1083989761 / 20000000),
      (33973067 / 100000000), (733657117 / 100000000)]
    ![(-333 / 250000), (-105513 / 125000), (77757 / 50000), (-127 / 125000), (78971 / 250000)]

/-- Exact Stein image `steinLinearMap (A - B * K) Q⁻¹`. -/
private noncomputable def bankSteinVal : Matrix (Fin 5) (Fin 5) ℝ :=
  rowMat5
    ![(24184356898196157 / 20000000000000000000),
      (-1903322419778416373 / 10000000000000000000),
      (-304381369488356753 / 4000000000000000000),
      (-14069457121804309 / 20000000000000000000),
      (-379440027508024659 / 20000000000000000000)]
    ![(-1903322419778416373 / 10000000000000000000),
      (927062563785577434797 / 5000000000000000000),
      (36607118664827784617 / 2000000000000000000),
      (-3811263149913155699 / 10000000000000000000),
      (-76878853019793624549 / 10000000000000000000)]
    ![(-304381369488356753 / 4000000000000000000),
      (36607118664827784617 / 2000000000000000000),
      (82760259363791523637 / 800000000000000000),
      (114500026424748361 / 4000000000000000000),
      (-140221928119849351489 / 4000000000000000000)]
    ![(-14069457121804309 / 20000000000000000000),
      (-3811263149913155699 / 10000000000000000000),
      (114500026424748361 / 4000000000000000000),
      (100728201030229933 / 20000000000000000000),
      (-1343065320720042117 / 20000000000000000000)]
    ![(-379440027508024659 / 20000000000000000000),
      (-76878853019793624549 / 10000000000000000000),
      (-140221928119849351489 / 4000000000000000000),
      (-1343065320720042117 / 20000000000000000000),
      (459858222608034578333 / 20000000000000000000)]

/-- Exact 6x6 input-bound LMI block `fromBlocks Q⁻¹ Kᵀ K 100`. -/
noncomputable def bankInputBlkVal : Matrix (Fin 6) (Fin 6) ℝ :=
  rowMat6
    ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000), (111 / 10000)]
    ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000),
      (-537 / 2000), (-175087 / 10000), (53921 / 5000)]
    ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000),
      (-249 / 1000), (-37149 / 2000), (-13419 / 2000)]
    ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500), (393 / 10000)]
    ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000),
      (-203 / 2500), (268491 / 10000), (15343 / 10000)]
    ![(111 / 10000), (53921 / 5000), (-13419 / 2000), (393 / 10000), (15343 / 10000), 100]

/-- Exact 6x6 state-bound LMI block for coordinate 0. -/
noncomputable def bankStateBlkVal0 : Matrix (Fin 6) (Fin 6) ℝ :=
  rowMat6
    ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000), 1]
    ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000), (-537 / 2000), (-175087 / 10000), 0]
    ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000), (-249 / 1000), (-37149 / 2000), 0]
    ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500), 0]
    ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000), (-203 / 2500), (268491 / 10000), 0]
    ![1, 0, 0, 0, 0, (1018081 / 625)]

/-- Exact 6x6 state-bound LMI block for coordinate 1. -/
noncomputable def bankStateBlkVal1 : Matrix (Fin 6) (Fin 6) ℝ :=
  rowMat6
    ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000), 0]
    ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000), (-537 / 2000), (-175087 / 10000), 1]
    ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000), (-249 / 1000), (-37149 / 2000), 0]
    ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500), 0]
    ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000), (-203 / 2500), (268491 / 10000), 0]
    ![0, 1, 0, 0, 0, (81 / 100)]

/-- Exact 6x6 state-bound LMI block for coordinate 2. -/
noncomputable def bankStateBlkVal2 : Matrix (Fin 6) (Fin 6) ℝ :=
  rowMat6
    ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000), 0]
    ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000), (-537 / 2000), (-175087 / 10000), 0]
    ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000), (-249 / 1000), (-37149 / 2000), 1]
    ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500), 0]
    ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000), (-203 / 2500), (268491 / 10000), 0]
    ![0, 0, 1, 0, 0, (1 / 100)]

/-- Exact 6x6 state-bound LMI block for coordinate 3. -/
noncomputable def bankStateBlkVal3 : Matrix (Fin 6) (Fin 6) ℝ :=
  rowMat6
    ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000), 0]
    ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000), (-537 / 2000), (-175087 / 10000), 0]
    ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000), (-249 / 1000), (-37149 / 2000), 0]
    ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500), 1]
    ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000), (-203 / 2500), (268491 / 10000), 0]
    ![0, 0, 0, 1, 0, (4157521 / 10000)]

/-- Exact 6x6 state-bound LMI block for coordinate 4. -/
noncomputable def bankStateBlkVal4 : Matrix (Fin 6) (Fin 6) ℝ :=
  rowMat6
    ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000), 0]
    ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000), (-537 / 2000), (-175087 / 10000), 0]
    ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000), (-249 / 1000), (-37149 / 2000), 0]
    ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500), 0]
    ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000), (-203 / 2500), (268491 / 10000), 1]
    ![0, 0, 0, 0, 1, (79524 / 625)]

/-! ### Upper-Triangular Congruence Factors and Definiteness Proofs -/

private noncomputable def bankQInvU : Matrix (Fin 5) (Fin 5) ℝ :=
  ((1 / 100 : ℝ) • rowMat5
    ![2582, 577, 796, 1250, 2615]
    ![0, 7, 2, 3, 6]
    ![0, 0, 7, 3, 6]
    ![0, 0, 0, 1537, 1298]
    ![0, 0, 0, 0, 29])

private noncomputable def bankSteinU : Matrix (Fin 5) (Fin 5) ℝ :=
  ((1 / 100 : ℝ) • rowMat5
    ![2876, 1262, 570, 1944, 3852]
    ![0, 8, 0, 6, 8]
    ![0, 0, 10, 0, 16]
    ![0, 0, 0, 1805, 1614]
    ![0, 0, 0, 0, 45])

private noncomputable def bankInputU : Matrix (Fin 6) (Fin 6) ℝ :=
  ((1 / 100 : ℝ) • rowMat6
    ![2582, 577, 796, 1250, 2615, -621]
    ![0, 7, 2, 3, 6, -2]
    ![0, 0, 7, 3, 6, -1]
    ![0, 0, 0, 1537, 1298, -336]
    ![0, 0, 0, 0, 29, -5]
    ![0, 0, 0, 0, 0, 10])

private noncomputable def bankStateU0 : Matrix (Fin 6) (Fin 6) ℝ :=
  ((1 / 100 : ℝ) • rowMat6
    ![2582, 577, 796, 1250, 2615, -31809]
    ![0, 7, 2, 3, 6, -51]
    ![0, 0, 7, 3, 6, -51]
    ![0, 0, 0, 1537, 1298, -10549]
    ![0, 0, 0, 0, 29, -153]
    ![0, 0, 0, 0, 0, 20])

private noncomputable def bankStateU1 : Matrix (Fin 6) (Fin 6) ℝ :=
  ((1 / 100 : ℝ) • rowMat6
    ![2582, 577, 796, 1250, 2615, -288]
    ![0, 7, 2, 3, 6, -1]
    ![0, 0, 7, 3, 6, -1]
    ![0, 0, 0, 1537, 1298, -144]
    ![0, 0, 0, 0, 29, -2]
    ![0, 0, 0, 0, 0, 112])

private noncomputable def bankStateU2 : Matrix (Fin 6) (Fin 6) ℝ :=
  ((1 / 100 : ℝ) • rowMat6
    ![2582, 577, 796, 1250, 2615, -13369]
    ![0, 7, 2, 3, 6, -33]
    ![0, 0, 7, 3, 6, -50]
    ![0, 0, 0, 1537, 1298, -6630]
    ![0, 0, 0, 0, 29, -98]
    ![0, 0, 0, 0, 0, 5169])

private noncomputable def bankStateU3 : Matrix (Fin 6) (Fin 6) ℝ :=
  ((1 / 100 : ℝ) • rowMat6
    ![2582, 577, 796, 1250, 2615, -16189]
    ![0, 7, 2, 3, 6, -39]
    ![0, 0, 7, 3, 6, -39]
    ![0, 0, 0, 1537, 1298, -12329]
    ![0, 0, 0, 0, 29, -116]
    ![0, 0, 0, 0, 0, 30])

private noncomputable def bankStateU4 : Matrix (Fin 6) (Fin 6) ℝ :=
  ((1 / 100 : ℝ) • rowMat6
    ![2582, 577, 796, 1250, 2615, -68]
    ![0, 7, 2, 3, 6, 0]
    ![0, 0, 7, 3, 6, 0]
    ![0, 0, 0, 1537, 1298, -34]
    ![0, 0, 0, 0, 29, -1]
    ![0, 0, 0, 0, 0, 9])


private theorem posDef_of_diagDom_congruence_5 {M : Matrix (Fin 5) (Fin 5) ℝ}
    (U : Matrix (Fin 5) (Fin 5) ℝ)
    (hMsymm : M.IsSymm) (hU : U.IsUpperTriangular) (hUdiag : ∀ i, U i i ≠ 0)
    (hdiag : ∀ i, 0 ≤ (Uᵀ * M * U) i i) (hdom : (Uᵀ * M * U).IsStrictlyRowDiagDominant) :
    M.PosDef :=
  posDef_of_upperTriangular_congruence_diagDom (Matrix.isHermitian_iff_isSymm.mpr hMsymm)
    hU hUdiag hdiag hdom

private theorem posDef_of_diagDom_congruence_6 {M : Matrix (Fin 6) (Fin 6) ℝ}
    (U : Matrix (Fin 6) (Fin 6) ℝ)
    (hMsymm : M.IsSymm) (hU : U.IsUpperTriangular) (hUdiag : ∀ i, U i i ≠ 0)
    (hdiag : ∀ i, 0 ≤ (Uᵀ * M * U) i i) (hdom : (Uᵀ * M * U).IsStrictlyRowDiagDominant) :
    M.PosDef :=
  posDef_of_upperTriangular_congruence_diagDom (Matrix.isHermitian_iff_isSymm.mpr hMsymm)
    hU hUdiag hdiag hdom

private lemma bankAcl_eq : bankA - bankB * bankK = bankAclVal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bankA, bankB, bankK, bankAclVal, rowMat5, Matrix.mul_apply] <;> norm_num

private lemma bankStein_eq :
    Matrix.steinLinearMap (bankA - bankB * bankK) bankQInv = bankSteinVal := by
  rw [Matrix.steinLinearMap_apply, bankAcl_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bankQInv, bankAclVal, bankSteinVal, rowMat5, Matrix.mul_apply,
      Fin.sum_univ_five] <;> norm_num

/-- `bankQInv` is symmetric and positive definite. -/
theorem bankQInv_posDef : bankQInv.PosDef := by
  refine posDef_of_diagDom_congruence_5 bankQInvU ?_ ?_ ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [bankQInv, rowMat5]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bankQInvU, rowMat5]
  · intro i; fin_cases i <;> simp [bankQInvU, rowMat5]
  · intro i; fin_cases i <;>
      simp [bankQInvU, bankQInv, rowMat5, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  · intro i; fin_cases i <;>
      simp [Matrix.offDiagRowSum_def, Fin.sum_univ_five,
        bankQInvU, bankQInv, rowMat5, Matrix.mul_apply] <;> norm_num

/-- `bankQ := bankQInv⁻¹` is symmetric and positive definite. -/
theorem bankQ_posDef : bankQ.PosDef := by
  simpa [bankQ] using bankQInv_posDef.inv

/-- `bankQ⁻¹ = bankQInv`. -/
theorem bankQ_inv : bankQ⁻¹ = bankQInv := by
  let _ : Invertible bankQInv := bankQInv_posDef.isUnit.invertible
  exact Matrix.inv_inv_of_invertible bankQInv

/-- `Matrix.steinLinearMap (bankA - bankB * bankK) bankQInv` is positive definite. -/
theorem bankStein_posDef : (Matrix.steinLinearMap (bankA - bankB * bankK) bankQInv).PosDef := by
  rw [bankStein_eq]
  refine posDef_of_diagDom_congruence_5 bankSteinU ?_ ?_ ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [bankSteinVal, rowMat5]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bankSteinU, rowMat5]
  · intro i; fin_cases i <;> simp [bankSteinU, rowMat5]
  · intro i; fin_cases i <;>
      simp [bankSteinU, bankSteinVal, rowMat5, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  · intro i; fin_cases i <;>
      simp [Matrix.offDiagRowSum_def, Fin.sum_univ_five,
        bankSteinU, bankSteinVal, rowMat5, Matrix.mul_apply] <;> norm_num

/-- The synthesized closed-loop matrix `bankA - bankB * bankK` is Schur stable. -/
theorem bankClosedLoop_isSchurStable : (bankA - bankB * bankK).IsSchurStable :=
  Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨bankQInv, Matrix.steinLinearMap (bankA - bankB * bankK) bankQInv,
      bankQInv_posDef, bankStein_posDef, rfl⟩

/-- `bankInputBlkVal` (`fromBlocks Q⁻¹ Kᵀ K 100`) is positive definite. -/
theorem bankInputBlkVal_posDef : bankInputBlkVal.PosDef := by
  refine posDef_of_diagDom_congruence_6 bankInputU ?_ ?_ ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [bankInputBlkVal, rowMat6]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bankInputU, rowMat6]
  · intro i; fin_cases i <;> simp [bankInputU, rowMat6]
  · intro i; fin_cases i <;>
      simp [bankInputU, bankInputBlkVal, rowMat6, Matrix.mul_apply, Fin.sum_univ_six] <;> norm_num
  · intro i; fin_cases i <;>
      simp [Matrix.offDiagRowSum_def, Fin.sum_univ_six,
        bankInputU, bankInputBlkVal, rowMat6, Matrix.mul_apply] <;> norm_num

/-- `bankStateBlkVal0` is positive definite. -/
theorem bankStateBlkVal0_posDef : bankStateBlkVal0.PosDef := by
  refine posDef_of_diagDom_congruence_6 bankStateU0 ?_ ?_ ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [bankStateBlkVal0, rowMat6]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bankStateU0, rowMat6]
  · intro i; fin_cases i <;> simp [bankStateU0, rowMat6]
  · intro i; fin_cases i <;>
      simp [bankStateU0, bankStateBlkVal0, rowMat6, Matrix.mul_apply,
        Fin.sum_univ_six] <;> norm_num
  · intro i; fin_cases i <;>
      simp [Matrix.offDiagRowSum_def, Fin.sum_univ_six,
        bankStateU0, bankStateBlkVal0, rowMat6, Matrix.mul_apply] <;> norm_num

/-- `bankStateBlkVal1` is positive definite. -/
theorem bankStateBlkVal1_posDef : bankStateBlkVal1.PosDef := by
  refine posDef_of_diagDom_congruence_6 bankStateU1 ?_ ?_ ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [bankStateBlkVal1, rowMat6]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bankStateU1, rowMat6]
  · intro i; fin_cases i <;> simp [bankStateU1, rowMat6]
  · intro i; fin_cases i <;>
      simp [bankStateU1, bankStateBlkVal1, rowMat6, Matrix.mul_apply,
        Fin.sum_univ_six] <;> norm_num
  · intro i; fin_cases i <;>
      simp [Matrix.offDiagRowSum_def, Fin.sum_univ_six,
        bankStateU1, bankStateBlkVal1, rowMat6, Matrix.mul_apply] <;> norm_num

/-- `bankStateBlkVal2` is positive definite. -/
theorem bankStateBlkVal2_posDef : bankStateBlkVal2.PosDef := by
  refine posDef_of_diagDom_congruence_6 bankStateU2 ?_ ?_ ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [bankStateBlkVal2, rowMat6]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bankStateU2, rowMat6]
  · intro i; fin_cases i <;> simp [bankStateU2, rowMat6]
  · intro i; fin_cases i <;>
      simp [bankStateU2, bankStateBlkVal2, rowMat6, Matrix.mul_apply,
        Fin.sum_univ_six] <;> norm_num
  · intro i; fin_cases i <;>
      simp [Matrix.offDiagRowSum_def, Fin.sum_univ_six,
        bankStateU2, bankStateBlkVal2, rowMat6, Matrix.mul_apply] <;> norm_num

/-- `bankStateBlkVal3` is positive definite. -/
theorem bankStateBlkVal3_posDef : bankStateBlkVal3.PosDef := by
  refine posDef_of_diagDom_congruence_6 bankStateU3 ?_ ?_ ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [bankStateBlkVal3, rowMat6]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bankStateU3, rowMat6]
  · intro i; fin_cases i <;> simp [bankStateU3, rowMat6]
  · intro i; fin_cases i <;>
      simp [bankStateU3, bankStateBlkVal3, rowMat6, Matrix.mul_apply,
        Fin.sum_univ_six] <;> norm_num
  · intro i; fin_cases i <;>
      simp [Matrix.offDiagRowSum_def, Fin.sum_univ_six,
        bankStateU3, bankStateBlkVal3, rowMat6, Matrix.mul_apply] <;> norm_num

/-- `bankStateBlkVal4` is positive definite. -/
theorem bankStateBlkVal4_posDef : bankStateBlkVal4.PosDef := by
  refine posDef_of_diagDom_congruence_6 bankStateU4 ?_ ?_ ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [bankStateBlkVal4, rowMat6]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bankStateU4, rowMat6]
  · intro i; fin_cases i <;> simp [bankStateU4, rowMat6]
  · intro i; fin_cases i <;>
      simp [bankStateU4, bankStateBlkVal4, rowMat6, Matrix.mul_apply,
        Fin.sum_univ_six] <;> norm_num
  · intro i; fin_cases i <;>
      simp [Matrix.offDiagRowSum_def, Fin.sum_univ_six,
        bankStateU4, bankStateBlkVal4, rowMat6, Matrix.mul_apply] <;> norm_num

/-! ### Definitional Unfolding Lemmas -/

/-- Definitional expansion of `rowMat5`. -/
theorem rowMat5_def (r0 r1 r2 r3 r4 : Fin 5 → ℝ) :
    rowMat5 r0 r1 r2 r3 r4 = Matrix.of ![r0, r1, r2, r3, r4] := by rfl

/-- Definitional expansion of `rowMat6`. -/
theorem rowMat6_def (r0 r1 r2 r3 r4 r5 : Fin 6 → ℝ) :
    rowMat6 r0 r1 r2 r3 r4 r5 = Matrix.of ![r0, r1, r2, r3, r4, r5] := by rfl

/-- Definitional expansion of `bankStateBoxRaw`. -/
theorem bankStateBoxRaw_def :
    bankStateBoxRaw = ⟨![-0.67, -0.02, 0, 0.1, 0.015], ![1.3, 0.01, 0.15, 0.64, 0.31],
      fun i ↦ by fin_cases i <;> norm_num⟩ := by rfl

/-- Definitional expansion of `bankInputBoxRaw`. -/
theorem bankInputBoxRaw_def :
    bankInputBoxRaw = ⟨![0.005], ![0.14], fun i ↦ by fin_cases i; norm_num⟩ := by rfl

/-- Definitional expansion of `bankStateBoxPct`. -/
theorem bankStateBoxPct_def :
    bankStateBoxPct = ⟨![-67, -2, 0, 9.86, 1.52], ![103, 1, 15, 63.91, 31.05],
      fun i ↦ by fin_cases i <;> norm_num⟩ := by rfl

/-- Definitional expansion of `bankInputBoxPct`. -/
theorem bankInputBoxPct_def :
    bankInputBoxPct = ⟨![0.51], ![14], fun i ↦ by fin_cases i; norm_num⟩ := by rfl

/-- Definitional expansion of `bankAhat`. -/
theorem bankAhat_def :
    bankAhat = rowMat5
      ![1, (4 / 5), (-1 / 5), (1 / 2), (1 / 5)]
      ![(1 / 5), 1, (-2 / 5), (3 / 5), (1 / 2)]
      ![0, (-2 / 5), 1, 0, (7 / 10)]
      ![(1 / 5), (1 / 2), (-4 / 5), 1, (2 / 5)]
      ![0, (3 / 10), (1 / 2), (1 / 2), 1] := by rfl

/-- Definitional expansion of `bankBhat`. -/
theorem bankBhat_def :
    bankBhat = Matrix.replicateCol (Fin 1) ![0.3, 0.2, 0, 0.2, 0.4] := by rfl

/-- Definitional expansion of `bankT5`. -/
theorem bankT5_def : bankT5 = ![0.0248, 10, 10, 0.049, 3.3333] := by rfl

/-- Definitional expansion of `bankDisturbance`. -/
theorem bankDisturbance_def :
    bankDisturbance = WithLp.toLp 2 ![40.3624, 0.1, 0.1, 20.3904, 0.3] := by rfl

/-- Definitional expansion of `bankStateMargins`. -/
theorem bankStateMargins_def :
    bankStateMargins = ![40.36, 0.9, 0.1, 20.39, 11.28] := by rfl

/-- Definitional expansion of `bankA`. -/
theorem bankA_def :
    bankA = rowMat5
      ![(1 / 2), (807249 / 5000), (-50453 / 1250), (4949 / 10000), (134541 / 10000)]
      ![(1 / 5000), (1 / 2), (-1 / 5), (3 / 2000), (833 / 10000)]
      ![0, (-1 / 5), (1 / 2), 0, (1167 / 10000)]
      ![(101 / 2000), (509759 / 10000), (-163123 / 2000), (1 / 2), (8496 / 625)]
      ![0, (9 / 20), (3 / 4), (37 / 10000), (1 / 2)] := by rfl

/-- Definitional expansion of `bankB`. -/
theorem bankB_def :
    bankB = Matrix.replicateCol (Fin 1) ![12.1087, 0.02, 0, 4.0781, 0.12] := by rfl

/-- Definitional expansion of `bankX0`. -/
theorem bankX0_def :
    bankX0 = WithLp.toLp 2 ![62.64, 0.1, 0.1, 30.25, 12.8] := by rfl

/-- Definitional expansion of `bankU0`. -/
theorem bankU0_def : bankU0 = WithLp.toLp 2 ![0.61] := by rfl

/-- Definitional expansion of `bankHPaper`. -/
theorem bankHPaper_def :
    bankHPaper = WithLp.toLp 2 ![-175.43, -1.07, -1.42, -161.54, 6.1] := by rfl

/-- Definitional expansion of `bankHExact`. -/
theorem bankHExact_def :
    bankHExact = bankX0 - WithLp.toLp 2 (bankA *ᵥ bankX0.ofLp + bankB *ᵥ bankU0.ofLp) := by rfl

/-- Definitional expansion of `bankK`. -/
theorem bankK_def :
    bankK = Matrix.replicateRow (Fin 1) ![0.0111, 10.7842, -6.7095, 0.0393, 1.5343] := by rfl

/-- Definitional expansion of `bankQInv`. -/
theorem bankQInv_def :
    bankQInv = rowMat5
      ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000)]
      ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000), (-537 / 2000), (-175087 / 10000)]
      ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000), (-249 / 1000), (-37149 / 2000)]
      ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500)]
      ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000), (-203 / 2500), (268491 / 10000)] :=
  by rfl

/-- Definitional expansion of `bankX0In`. -/
theorem bankX0In_def :
    bankX0In = WithLp.toLp 2 ![99.23, 0.16, 0.16, 43.93, 12.99] := by rfl

/-- Definitional expansion of `bankX0Out`. -/
theorem bankX0Out_def :
    bankX0Out = WithLp.toLp 2 ![85, 0.5, 7.5, 27.03, 14.77] := by rfl

/-- Definitional expansion of `bankBigK`. -/
theorem bankBigK_def : bankBigK = ![-0.35854, -0.409837, -0.333333] := by rfl

/-- Definitional expansion of `bankSmallK`. -/
theorem bankSmallK_def : bankSmallK = ![0.59, 0.52, 0.52, 0.61, 0.5, 0.6] := by rfl

/-- Definitional expansion of `bankSaufA`. -/
theorem bankSaufA_def : bankSaufA = ![0.3535, 0.597, -0.2919, 0.1441, -0.08086, -0.428] := by rfl

/-- Definitional expansion of `bankSaufB`. -/
theorem bankSaufB_def : bankSaufB = ![0.7625, 5.686, 1.276, 1.342, 1.172, 1.461] := by rfl

/-- Definitional expansion of `bankSaufC`. -/
theorem bankSaufC_def : bankSaufC = ![0.7625, 5.686, -9.923, 1.342, -8.528, -8.653] := by rfl

/-- Definitional expansion of `bankKnotPoints`. -/
theorem bankKnotPoints_def :
    bankKnotPoints =
      ![![15, 8, 5.5, 1.7, 0],
        ![9.86, 20.5, 30.5, 50, 63.91],
        ![31.05, 14.5, 9, 3, 1.52],
        ![14, 9, 5.5, 2, 0.51]] := by rfl

/-- Definitional expansion of `bankInputBlkVal`. -/
theorem bankInputBlkVal_def :
    bankInputBlkVal = rowMat6
      ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000), (111 / 10000)]
      ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000),
        (-537 / 2000), (-175087 / 10000), (53921 / 5000)]
      ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000),
        (-249 / 1000), (-37149 / 2000), (-13419 / 2000)]
      ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500), (393 / 10000)]
      ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000),
        (-203 / 2500), (268491 / 10000), (15343 / 10000)]
      ![(111 / 10000), (53921 / 5000), (-13419 / 2000), (393 / 10000), (15343 / 10000), 100] :=
  by rfl

/-- Definitional expansion of `bankStateBlkVal0`. -/
theorem bankStateBlkVal0_def :
    bankStateBlkVal0 = rowMat6
      ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000), 1]
      ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000),
        (-537 / 2000), (-175087 / 10000), 0]
      ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000), (-249 / 1000), (-37149 / 2000), 0]
      ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500), 0]
      ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000), (-203 / 2500), (268491 / 10000), 0]
      ![1, 0, 0, 0, 0, (1018081 / 625)] := by rfl

/-- Definitional expansion of `bankStateBlkVal1`. -/
theorem bankStateBlkVal1_def :
    bankStateBlkVal1 = rowMat6
      ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000), 0]
      ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000),
        (-537 / 2000), (-175087 / 10000), 1]
      ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000), (-249 / 1000), (-37149 / 2000), 0]
      ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500), 0]
      ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000), (-203 / 2500), (268491 / 10000), 0]
      ![0, 1, 0, 0, 0, (81 / 100)] := by rfl

/-- Definitional expansion of `bankStateBlkVal2`. -/
theorem bankStateBlkVal2_def :
    bankStateBlkVal2 = rowMat6
      ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000), 0]
      ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000),
        (-537 / 2000), (-175087 / 10000), 0]
      ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000), (-249 / 1000), (-37149 / 2000), 1]
      ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500), 0]
      ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000), (-203 / 2500), (268491 / 10000), 0]
      ![0, 0, 1, 0, 0, (1 / 100)] := by rfl

/-- Definitional expansion of `bankStateBlkVal3`. -/
theorem bankStateBlkVal3_def :
    bankStateBlkVal3 = rowMat6
      ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000), 0]
      ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000),
        (-537 / 2000), (-175087 / 10000), 0]
      ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000), (-249 / 1000), (-37149 / 2000), 0]
      ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500), 1]
      ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000), (-203 / 2500), (268491 / 10000), 0]
      ![0, 0, 0, 1, 0, (4157521 / 10000)] := by rfl

/-- Definitional expansion of `bankStateBlkVal4`. -/
theorem bankStateBlkVal4_def :
    bankStateBlkVal4 = rowMat6
      ![(3 / 2000), (-1327 / 10000), (-341 / 2500), (-7 / 10000), (-439 / 10000), 0]
      ![(-1327 / 10000), (2465171 / 10000), (-561857 / 10000),
        (-537 / 2000), (-175087 / 10000), 0]
      ![(-341 / 2500), (-561857 / 10000), (2470911 / 10000), (-249 / 1000), (-37149 / 2000), 0]
      ![(-7 / 10000), (-537 / 2000), (-249 / 1000), (29 / 5000), (-203 / 2500), 0]
      ![(-439 / 10000), (-175087 / 10000), (-37149 / 2000), (-203 / 2500), (268491 / 10000), 1]
      ![0, 0, 0, 0, 1, (79524 / 625)] := by rfl


end Papers.arxiv_2109_01428
