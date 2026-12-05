module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Karczewska, Piotr Rozmej, "Inverted
   solutions of KdV-type and Gardner equations", arXiv:2107.14237,
   https://arxiv.org/abs/2107.14237, DOI: https://doi.org/10.12693/APhysPolA.140.445. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14237.KdVTwoSolitonSolutions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Three-Soliton Solutions of the Korteweg-de Vries Equation

Formalization of the real three-soliton solution and its globally smooth 4-mode Hirota
representation from Section 1.1 (``--``, `main.tex:125-145`) of
Anna Karczewska and Piotr Rozmej, *"Inverted solutions of KdV-type and Gardner equations"*
(`arXiv:2107.14237v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_14237

/-! ### Three-soliton solutions (``--``, `main.tex:125-145`) -/

/-- Auxiliary function $X_1$ (``, `main.tex:126`). -/
noncomputable def kdvThreeSolitonX1 (α β A₁ A₂ x t : ℝ) : ℝ :=
  -(2 * (A₁ - A₂) * (A₁ * Real.sech (solitonTheta α β A₁ x t) ^ 2 +
      A₂ * Real.csch (solitonTheta α β A₂ x t) ^ 2)) /
    (Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x t) -
      Real.sqrt (2 * A₂) * Real.coth (solitonTheta α β A₂ x t)) ^ 2

theorem kdvThreeSolitonX1_def (α β A₁ A₂ x t : ℝ) :
    kdvThreeSolitonX1 α β A₁ A₂ x t =
      -(2 * (A₁ - A₂) * (A₁ * Real.sech (solitonTheta α β A₁ x t) ^ 2 +
          A₂ * Real.csch (solitonTheta α β A₂ x t) ^ 2)) /
        (Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x t) -
          Real.sqrt (2 * A₂) * Real.coth (solitonTheta α β A₂ x t)) ^ 2 := by rfl

/-- Auxiliary function $X_2$ (``, `main.tex:129`). -/
noncomputable def kdvThreeSolitonX2 (α β A₁ A₃ x t : ℝ) : ℝ :=
  (2 * (-A₁ + A₃) * (-A₁ * Real.sech (solitonTheta α β A₁ x t) ^ 2 +
      A₃ * Real.sech (solitonTheta α β A₃ x t) ^ 2)) /
    (-Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x t) +
      Real.sqrt (2 * A₃) * Real.tanh (solitonTheta α β A₃ x t)) ^ 2

theorem kdvThreeSolitonX2_def (α β A₁ A₃ x t : ℝ) :
    kdvThreeSolitonX2 α β A₁ A₃ x t =
      (2 * (-A₁ + A₃) * (-A₁ * Real.sech (solitonTheta α β A₁ x t) ^ 2 +
          A₃ * Real.sech (solitonTheta α β A₃ x t) ^ 2)) /
        (-Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x t) +
          Real.sqrt (2 * A₃) * Real.tanh (solitonTheta α β A₃ x t)) ^ 2 := by rfl

/-- Auxiliary function $X_3$ (``, `main.tex:132`). -/
noncomputable def kdvThreeSolitonX3 (α β A₁ A₂ x t : ℝ) : ℝ :=
  (2 * (A₁ - A₂)) /
    (Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x t) -
      Real.sqrt (2 * A₂) * Real.coth (solitonTheta α β A₂ x t))

theorem kdvThreeSolitonX3_def (α β A₁ A₂ x t : ℝ) :
    kdvThreeSolitonX3 α β A₁ A₂ x t =
      (2 * (A₁ - A₂)) /
        (Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x t) -
          Real.sqrt (2 * A₂) * Real.coth (solitonTheta α β A₂ x t)) := by rfl

/-- Auxiliary function $X_4$ (``, `main.tex:136`). -/
noncomputable def kdvThreeSolitonX4 (α β A₁ A₃ x t : ℝ) : ℝ :=
  (2 * (-A₁ + A₃)) /
    (-Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x t) +
      Real.sqrt (2 * A₃) * Real.tanh (solitonTheta α β A₃ x t))

theorem kdvThreeSolitonX4_def (α β A₁ A₃ x t : ℝ) :
    kdvThreeSolitonX4 α β A₁ A₃ x t =
      (2 * (-A₁ + A₃)) /
        (-Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x t) +
          Real.sqrt (2 * A₃) * Real.tanh (solitonTheta α β A₃ x t)) := by rfl

/-- Real three-soliton formula (``, `main.tex:142-143`). -/
noncomputable def kdvThreeSoliton (α β A₁ A₂ A₃ x t : ℝ) : ℝ :=
  A₁ * Real.sech (solitonTheta α β A₁ x t) ^ 2 -
    2 * (A₂ - A₃) * ((kdvThreeSolitonX1 α β A₁ A₂ x t + kdvThreeSolitonX2 α β A₁ A₃ x t) /
      (kdvThreeSolitonX3 α β A₁ A₂ x t - kdvThreeSolitonX4 α β A₁ A₃ x t) ^ 2)

theorem kdvThreeSoliton_def (α β A₁ A₂ A₃ x t : ℝ) :
    kdvThreeSoliton α β A₁ A₂ A₃ x t =
      A₁ * Real.sech (solitonTheta α β A₁ x t) ^ 2 -
        2 * (A₂ - A₃) * ((kdvThreeSolitonX1 α β A₁ A₂ x t + kdvThreeSolitonX2 α β A₁ A₃ x t) /
          (kdvThreeSolitonX3 α β A₁ A₂ x t - kdvThreeSolitonX4 α β A₁ A₃ x t) ^ 2) := by rfl

/-- Globally smooth three-soliton formula obtained from the 4-mode Hirota $\tau$-function
$u(x, t) = \frac{4\beta}{3\alpha}\partial_x^2 \log \tau(x, t) =
\frac{4\beta}{3\alpha}\frac{\tau \tau_{xx} - \tau_x^2}{\tau^2}$ (``,
`main.tex:125-145`). -/
noncomputable def kdvThreeSolitonSmooth (α β A₁ A₂ A₃ x t : ℝ) : ℝ :=
  let k₁ := Real.sqrt ((3 * α / (4 * β)) * A₁)
  let k₂ := Real.sqrt ((3 * α / (4 * β)) * A₂)
  let k₃ := Real.sqrt ((3 * α / (4 * β)) * A₃)
  let θ₁ := solitonTheta α β A₁ x t
  let θ₂ := solitonTheta α β A₂ x t
  let θ₃ := solitonTheta α β A₃ x t
  let c₁ := (k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁)
  let c₂ := (k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)
  let c₃ := (k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁)
  let c₄ := (k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)
  let p₁ := k₁ + k₂ + k₃
  let p₂ := k₁ + k₂ - k₃
  let p₃ := k₁ - k₂ + k₃
  let p₄ := -k₁ + k₂ + k₃
  let φ₁ := θ₁ + θ₂ + θ₃
  let φ₂ := θ₁ + θ₂ - θ₃
  let φ₃ := θ₁ - θ₂ + θ₃
  let φ₄ := -θ₁ + θ₂ + θ₃
  let τ := c₁ * Real.cosh φ₁ + c₂ * Real.cosh φ₂ + c₃ * Real.cosh φ₃ + c₄ * Real.cosh φ₄
  let τ₁ := c₁ * p₁ * Real.sinh φ₁ + c₂ * p₂ * Real.sinh φ₂ +
    c₃ * p₃ * Real.sinh φ₃ + c₄ * p₄ * Real.sinh φ₄
  let τ₂ := c₁ * p₁ ^ 2 * Real.cosh φ₁ + c₂ * p₂ ^ 2 * Real.cosh φ₂ +
    c₃ * p₃ ^ 2 * Real.cosh φ₃ + c₄ * p₄ ^ 2 * Real.cosh φ₄
  (4 * β / (3 * α)) * ((τ * τ₂ - τ₁ ^ 2) / τ ^ 2)

theorem kdvThreeSolitonSmooth_def (α β A₁ A₂ A₃ x t : ℝ) :
    kdvThreeSolitonSmooth α β A₁ A₂ A₃ x t =
      let k₁ := Real.sqrt ((3 * α / (4 * β)) * A₁)
      let k₂ := Real.sqrt ((3 * α / (4 * β)) * A₂)
      let k₃ := Real.sqrt ((3 * α / (4 * β)) * A₃)
      let θ₁ := solitonTheta α β A₁ x t
      let θ₂ := solitonTheta α β A₂ x t
      let θ₃ := solitonTheta α β A₃ x t
      let c₁ := (k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁)
      let c₂ := (k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)
      let c₃ := (k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁)
      let c₄ := (k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)
      let p₁ := k₁ + k₂ + k₃
      let p₂ := k₁ + k₂ - k₃
      let p₃ := k₁ - k₂ + k₃
      let p₄ := -k₁ + k₂ + k₃
      let φ₁ := θ₁ + θ₂ + θ₃
      let φ₂ := θ₁ + θ₂ - θ₃
      let φ₃ := θ₁ - θ₂ + θ₃
      let φ₄ := -θ₁ + θ₂ + θ₃
      let τ := c₁ * Real.cosh φ₁ + c₂ * Real.cosh φ₂ + c₃ * Real.cosh φ₃ + c₄ * Real.cosh φ₄
      let τ₁ := c₁ * p₁ * Real.sinh φ₁ + c₂ * p₂ * Real.sinh φ₂ +
        c₃ * p₃ * Real.sinh φ₃ + c₄ * p₄ * Real.sinh φ₄
      let τ₂ := c₁ * p₁ ^ 2 * Real.cosh φ₁ + c₂ * p₂ ^ 2 * Real.cosh φ₂ +
        c₃ * p₃ ^ 2 * Real.cosh φ₃ + c₄ * p₄ ^ 2 * Real.cosh φ₄
      (4 * β / (3 * α)) * ((τ * τ₂ - τ₁ ^ 2) / τ ^ 2) := by rfl

private lemma threeSoliton_hirota_bilinear_alg (k₁ k₂ k₃ β C₁ S₁ C₂ S₂ C₃ S₃ C₄ S₄ : ℝ)
    (hs1 : C₁ ^ 2 - S₁ ^ 2 = 1) (hs2 : C₂ ^ 2 - S₂ ^ 2 = 1)
    (hs3 : C₃ ^ 2 - S₃ ^ 2 = 1) (hs4 : C₄ ^ 2 - S₄ ^ 2 = 1)
    (h12 : C₁ * C₂ - S₁ * S₂ = C₃ * C₄ + S₃ * S₄)
    (h13 : C₁ * C₃ - S₁ * S₃ = C₂ * C₄ + S₂ * S₄)
    (h14 : C₁ * C₄ - S₁ * S₄ = C₂ * C₃ + S₂ * S₃) :
    let c₁ := (k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁); let c₂ := (k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)
    let c₃ := (k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁); let c₄ := (k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)
    let p₁ := k₁ + k₂ + k₃; let p₂ := k₁ + k₂ - k₃
    let p₃ := k₁ - k₂ + k₃; let p₄ := -k₁ + k₂ + k₃
    let Ω₁ := -(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3 + k₃ ^ 3)
    let Ω₂ := -(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3 - k₃ ^ 3)
    let Ω₃ := -(2 / 3) * β * (k₁ ^ 3 - k₂ ^ 3 + k₃ ^ 3)
    let Ω₄ := -(2 / 3) * β * (-k₁ ^ 3 + k₂ ^ 3 + k₃ ^ 3)
    let τ := c₁ * C₁ + c₂ * C₂ + c₃ * C₃ + c₄ * C₄
    let τ₁ := c₁ * p₁ * S₁ + c₂ * p₂ * S₂ + c₃ * p₃ * S₃ + c₄ * p₄ * S₄
    let τ₂ := c₁ * p₁ ^ 2 * C₁ + c₂ * p₂ ^ 2 * C₂ + c₃ * p₃ ^ 2 * C₃ + c₄ * p₄ ^ 2 * C₄
    let τ₃ := c₁ * p₁ ^ 3 * S₁ + c₂ * p₂ ^ 3 * S₂ + c₃ * p₃ ^ 3 * S₃ + c₄ * p₄ ^ 3 * S₄
    let τ₄ := c₁ * p₁ ^ 4 * C₁ + c₂ * p₂ ^ 4 * C₂ + c₃ * p₃ ^ 4 * C₃ + c₄ * p₄ ^ 4 * C₄
    let Dτ := c₁ * Ω₁ * S₁ + c₂ * Ω₂ * S₂ + c₃ * Ω₃ * S₃ + c₄ * Ω₄ * S₄
    let Dτ₁ := c₁ * p₁ * Ω₁ * C₁ + c₂ * p₂ * Ω₂ * C₂ + c₃ * p₃ * Ω₃ * C₃ + c₄ * p₄ * Ω₄ * C₄
    τ * Dτ₁ - τ₁ * Dτ + (β / 6) * (τ * τ₄ - 4 * τ₁ * τ₃ + 3 * τ₂ ^ 2) = 0 := by
  dsimp only
  linear_combination
    (((k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁)) ^ 2 * 2 * β *
      (k₁ + k₂ + k₃) * (k₁ + k₂) * (k₂ + k₃) * (k₁ + k₃)) * hs1 +
    (((k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)) ^ 2 * 2 * β *
      (k₁ + k₂ - k₃) * (k₁ + k₂) * (-k₂ + k₃) * (-k₁ + k₃)) * hs2 +
    (((k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁)) ^ 2 * 2 * β *
      (k₁ - k₂ + k₃) * (k₁ - k₂) * (-k₂ + k₃) * (k₁ + k₃)) * hs3 +
    (((k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)) ^ 2 * 2 * β *
      (-k₁ + k₂ + k₃) * (-k₁ + k₂) * (k₂ + k₃) * (-k₁ + k₃)) * hs4 +
    (4 * β * k₁ * k₂ * (k₂ ^ 2 - k₁ ^ 2) ^ 2 * (k₃ ^ 2 - k₂ ^ 2) * (k₃ ^ 2 - k₁ ^ 2)) * h12 +
    (4 * β * k₁ * k₃ * (k₃ ^ 2 - k₁ ^ 2) ^ 2 * (k₂ ^ 2 - k₁ ^ 2) * (k₃ ^ 2 - k₂ ^ 2)) * h13 +
    (4 * β * k₂ * k₃ * (k₃ ^ 2 - k₂ ^ 2) ^ 2 * (k₂ ^ 2 - k₁ ^ 2) * (k₃ ^ 2 - k₁ ^ 2)) * h14

private lemma threeSoliton_hirota_bilinear (k₁ k₂ k₃ β θ₁ θ₂ θ₃ : ℝ) :
    let c₁ := (k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁); let c₂ := (k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)
    let c₃ := (k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁); let c₄ := (k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)
    let p₁ := k₁ + k₂ + k₃; let p₂ := k₁ + k₂ - k₃
    let p₃ := k₁ - k₂ + k₃; let p₄ := -k₁ + k₂ + k₃
    let Ω₁ := -(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3 + k₃ ^ 3)
    let Ω₂ := -(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3 - k₃ ^ 3)
    let Ω₃ := -(2 / 3) * β * (k₁ ^ 3 - k₂ ^ 3 + k₃ ^ 3)
    let Ω₄ := -(2 / 3) * β * (-k₁ ^ 3 + k₂ ^ 3 + k₃ ^ 3)
    let φ₁ := θ₁ + θ₂ + θ₃; let φ₂ := θ₁ + θ₂ - θ₃
    let φ₃ := θ₁ - θ₂ + θ₃; let φ₄ := -θ₁ + θ₂ + θ₃
    let τ := c₁ * Real.cosh φ₁ + c₂ * Real.cosh φ₂ + c₃ * Real.cosh φ₃ + c₄ * Real.cosh φ₄
    let τ₁ := c₁ * p₁ * Real.sinh φ₁ + c₂ * p₂ * Real.sinh φ₂ +
      c₃ * p₃ * Real.sinh φ₃ + c₄ * p₄ * Real.sinh φ₄
    let τ₂ := c₁ * p₁ ^ 2 * Real.cosh φ₁ + c₂ * p₂ ^ 2 * Real.cosh φ₂ +
      c₃ * p₃ ^ 2 * Real.cosh φ₃ + c₄ * p₄ ^ 2 * Real.cosh φ₄
    let τ₃ := c₁ * p₁ ^ 3 * Real.sinh φ₁ + c₂ * p₂ ^ 3 * Real.sinh φ₂ +
      c₃ * p₃ ^ 3 * Real.sinh φ₃ + c₄ * p₄ ^ 3 * Real.sinh φ₄
    let τ₄ := c₁ * p₁ ^ 4 * Real.cosh φ₁ + c₂ * p₂ ^ 4 * Real.cosh φ₂ +
      c₃ * p₃ ^ 4 * Real.cosh φ₃ + c₄ * p₄ ^ 4 * Real.cosh φ₄
    let Dτ := c₁ * Ω₁ * Real.sinh φ₁ + c₂ * Ω₂ * Real.sinh φ₂ +
      c₃ * Ω₃ * Real.sinh φ₃ + c₄ * Ω₄ * Real.sinh φ₄
    let Dτ₁ := c₁ * p₁ * Ω₁ * Real.cosh φ₁ + c₂ * p₂ * Ω₂ * Real.cosh φ₂ +
      c₃ * p₃ * Ω₃ * Real.cosh φ₃ + c₄ * p₄ * Ω₄ * Real.cosh φ₄
    τ * Dτ₁ - τ₁ * Dτ + (β / 6) * (τ * τ₄ - 4 * τ₁ * τ₃ + 3 * τ₂ ^ 2) = 0 := by
  have h12 : Real.cosh (θ₁ + θ₂ + θ₃) * Real.cosh (θ₁ + θ₂ - θ₃) -
      Real.sinh (θ₁ + θ₂ + θ₃) * Real.sinh (θ₁ + θ₂ - θ₃) =
      Real.cosh (θ₁ - θ₂ + θ₃) * Real.cosh (-θ₁ + θ₂ + θ₃) +
        Real.sinh (θ₁ - θ₂ + θ₃) * Real.sinh (-θ₁ + θ₂ + θ₃) := by
    rw [← Real.cosh_sub, ← Real.cosh_add]; congr 1; ring
  have h13 : Real.cosh (θ₁ + θ₂ + θ₃) * Real.cosh (θ₁ - θ₂ + θ₃) -
      Real.sinh (θ₁ + θ₂ + θ₃) * Real.sinh (θ₁ - θ₂ + θ₃) =
      Real.cosh (θ₁ + θ₂ - θ₃) * Real.cosh (-θ₁ + θ₂ + θ₃) +
        Real.sinh (θ₁ + θ₂ - θ₃) * Real.sinh (-θ₁ + θ₂ + θ₃) := by
    rw [← Real.cosh_sub, ← Real.cosh_add]; congr 1; ring
  have h14 : Real.cosh (θ₁ + θ₂ + θ₃) * Real.cosh (-θ₁ + θ₂ + θ₃) -
      Real.sinh (θ₁ + θ₂ + θ₃) * Real.sinh (-θ₁ + θ₂ + θ₃) =
      Real.cosh (θ₁ + θ₂ - θ₃) * Real.cosh (θ₁ - θ₂ + θ₃) +
        Real.sinh (θ₁ + θ₂ - θ₃) * Real.sinh (θ₁ - θ₂ + θ₃) := by
    rw [← Real.cosh_sub, ← Real.cosh_add]; congr 1; ring
  exact threeSoliton_hirota_bilinear_alg k₁ k₂ k₃ β
    (Real.cosh (θ₁ + θ₂ + θ₃)) (Real.sinh (θ₁ + θ₂ + θ₃))
    (Real.cosh (θ₁ + θ₂ - θ₃)) (Real.sinh (θ₁ + θ₂ - θ₃))
    (Real.cosh (θ₁ - θ₂ + θ₃)) (Real.sinh (θ₁ - θ₂ + θ₃))
    (Real.cosh (-θ₁ + θ₂ + θ₃)) (Real.sinh (-θ₁ + θ₂ + θ₃))
    (Real.cosh_sq_sub_sinh_sq _) (Real.cosh_sq_sub_sinh_sq _)
    (Real.cosh_sq_sub_sinh_sq _) (Real.cosh_sq_sub_sinh_sq _) h12 h13 h14

/-- The globally smooth KdV three-soliton `kdvThreeSolitonSmooth α β A₁ A₂ A₃` (``,
`main.tex:125-145`) is a classical KdV solution for $0 < A_1 < A_2 < A_3$, $\alpha > 0$,
$\beta > 0$. -/
theorem isKdVSolution_kdvThreeSolitonSmooth {α β A₁ A₂ A₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃) :
    IsKdVSolution α β (kdvThreeSolitonSmooth α β A₁ A₂ A₃) := by
  have hA₂ : 0 < A₂ := hA₁.trans hA₁₂
  have hA₃ : 0 < A₃ := hA₂.trans hA₂₃
  set c : ℝ := 4 * β / (3 * α)
  set k₁ : ℝ := Real.sqrt ((3 * α / (4 * β)) * A₁)
  set k₂ : ℝ := Real.sqrt ((3 * α / (4 * β)) * A₂)
  set k₃ : ℝ := Real.sqrt ((3 * α / (4 * β)) * A₃)
  have hk₁_pos : 0 < k₁ := Real.sqrt_pos.2 (by positivity)
  have hk₁₂ : k₁ < k₂ := Real.sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_left hA₁₂ (by positivity))
  have hk₂₃ : k₂ < k₃ := Real.sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_left hA₂₃ (by positivity))
  have hA₁_eq : A₁ = c * k₁ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [c]; field_simp [hα.ne', hβ.ne']
  have hA₂_eq : A₂ = c * k₂ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [c]; field_simp [hα.ne', hβ.ne']
  have hA₃_eq : A₃ = c * k₃ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [c]; field_simp [hα.ne', hβ.ne']
  set c₁ : ℝ := (k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁)
  set c₂ : ℝ := (k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)
  set c₃ : ℝ := (k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁)
  set c₄ : ℝ := (k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)
  have hk₁₂' : 0 < k₂ - k₁ := sub_pos.2 hk₁₂
  have hk₂₃' : 0 < k₃ - k₂ := sub_pos.2 hk₂₃
  have hk₁₃' : 0 < k₃ - k₁ := sub_pos.2 (hk₁₂.trans hk₂₃)
  have hc₁_pos : 0 < c₁ := mul_pos (mul_pos hk₁₂' hk₂₃') hk₁₃'
  have hc₂_pos : 0 < c₂ := mul_pos (mul_pos hk₁₂' (by positivity)) (by positivity)
  have hc₃_pos : 0 < c₃ := mul_pos (mul_pos (by positivity) (by positivity)) hk₁₃'
  have hc₄_pos : 0 < c₄ := mul_pos (mul_pos (by positivity) hk₂₃') (by positivity)
  set p₁ : ℝ := k₁ + k₂ + k₃; set p₂ : ℝ := k₁ + k₂ - k₃
  set p₃ : ℝ := k₁ - k₂ + k₃; set p₄ : ℝ := -k₁ + k₂ + k₃
  set a₁ : ℝ := -k₁ * (1 + (α / 2) * A₁)
  set a₂ : ℝ := -k₂ * (1 + (α / 2) * A₂)
  set a₃ : ℝ := -k₃ * (1 + (α / 2) * A₃)
  set ω₁ : ℝ := a₁ + a₂ + a₃; set ω₂ : ℝ := a₁ + a₂ - a₃
  set ω₃ : ℝ := a₁ - a₂ + a₃; set ω₄ : ℝ := -a₁ + a₂ + a₃
  let φ₁ : ℝ → ℝ → ℝ := fun x t ↦
    solitonTheta α β A₁ x t + solitonTheta α β A₂ x t + solitonTheta α β A₃ x t
  let φ₂ : ℝ → ℝ → ℝ := fun x t ↦
    solitonTheta α β A₁ x t + solitonTheta α β A₂ x t - solitonTheta α β A₃ x t
  let φ₃ : ℝ → ℝ → ℝ := fun x t ↦
    solitonTheta α β A₁ x t - solitonTheta α β A₂ x t + solitonTheta α β A₃ x t
  let φ₄ : ℝ → ℝ → ℝ := fun x t ↦
    -solitonTheta α β A₁ x t + solitonTheta α β A₂ x t + solitonTheta α β A₃ x t
  let τ : ℝ → ℝ → ℝ := fun x t ↦
    c₁ * Real.cosh (φ₁ x t) + c₂ * Real.cosh (φ₂ x t) +
      c₃ * Real.cosh (φ₃ x t) + c₄ * Real.cosh (φ₄ x t)
  let τ₁ : ℝ → ℝ → ℝ := fun x t ↦
    c₁ * p₁ * Real.sinh (φ₁ x t) + c₂ * p₂ * Real.sinh (φ₂ x t) +
      c₃ * p₃ * Real.sinh (φ₃ x t) + c₄ * p₄ * Real.sinh (φ₄ x t)
  let τ₂ : ℝ → ℝ → ℝ := fun x t ↦
    c₁ * p₁ ^ 2 * Real.cosh (φ₁ x t) + c₂ * p₂ ^ 2 * Real.cosh (φ₂ x t) +
      c₃ * p₃ ^ 2 * Real.cosh (φ₃ x t) + c₄ * p₄ ^ 2 * Real.cosh (φ₄ x t)
  let τ₃ : ℝ → ℝ → ℝ := fun x t ↦
    c₁ * p₁ ^ 3 * Real.sinh (φ₁ x t) + c₂ * p₂ ^ 3 * Real.sinh (φ₂ x t) +
      c₃ * p₃ ^ 3 * Real.sinh (φ₃ x t) + c₄ * p₄ ^ 3 * Real.sinh (φ₄ x t)
  let τ₄ : ℝ → ℝ → ℝ := fun x t ↦
    c₁ * p₁ ^ 4 * Real.cosh (φ₁ x t) + c₂ * p₂ ^ 4 * Real.cosh (φ₂ x t) +
      c₃ * p₃ ^ 4 * Real.cosh (φ₃ x t) + c₄ * p₄ ^ 4 * Real.cosh (φ₄ x t)
  let τt : ℝ → ℝ → ℝ := fun x t ↦
    c₁ * ω₁ * Real.sinh (φ₁ x t) + c₂ * ω₂ * Real.sinh (φ₂ x t) +
      c₃ * ω₃ * Real.sinh (φ₃ x t) + c₄ * ω₄ * Real.sinh (φ₄ x t)
  let τ₁t : ℝ → ℝ → ℝ := fun x t ↦
    c₁ * p₁ * ω₁ * Real.cosh (φ₁ x t) + c₂ * p₂ * ω₂ * Real.cosh (φ₂ x t) +
      c₃ * p₃ * ω₃ * Real.cosh (φ₃ x t) + c₄ * p₄ * ω₄ * Real.cosh (φ₄ x t)
  let τ₂t : ℝ → ℝ → ℝ := fun x t ↦
    c₁ * p₁ ^ 2 * ω₁ * Real.sinh (φ₁ x t) + c₂ * p₂ ^ 2 * ω₂ * Real.sinh (φ₂ x t) +
      c₃ * p₃ ^ 2 * ω₃ * Real.sinh (φ₃ x t) + c₄ * p₄ ^ 2 * ω₄ * Real.sinh (φ₄ x t)
  have hτ_ne : ∀ x t, τ x t ≠ 0 := fun x t ↦ by
    have hpos : 0 < τ x t := add_pos
      (add_pos (add_pos (mul_pos hc₁_pos (Real.cosh_pos _)) (mul_pos hc₂_pos (Real.cosh_pos _)))
        (mul_pos hc₃_pos (Real.cosh_pos _)))
      (mul_pos hc₄_pos (Real.cosh_pos _))
    exact hpos.ne'
  have hφ₁x : ∀ x t, HasDerivAt (fun y ↦ φ₁ y t) p₁ x := fun x t ↦
    ((hasDerivAt_solitonTheta_space α β A₁ x t).add (hasDerivAt_solitonTheta_space α β A₂ x t)).add
      (hasDerivAt_solitonTheta_space α β A₃ x t)
  have hφ₂x : ∀ x t, HasDerivAt (fun y ↦ φ₂ y t) p₂ x := fun x t ↦
    ((hasDerivAt_solitonTheta_space α β A₁ x t).add (hasDerivAt_solitonTheta_space α β A₂ x t)).sub
      (hasDerivAt_solitonTheta_space α β A₃ x t)
  have hφ₃x : ∀ x t, HasDerivAt (fun y ↦ φ₃ y t) p₃ x := fun x t ↦
    ((hasDerivAt_solitonTheta_space α β A₁ x t).sub (hasDerivAt_solitonTheta_space α β A₂ x t)).add
      (hasDerivAt_solitonTheta_space α β A₃ x t)
  have hφ₄x : ∀ x t, HasDerivAt (fun y ↦ φ₄ y t) p₄ x := fun x t ↦
    (((hasDerivAt_solitonTheta_space α β A₁ x t).neg).add
      (hasDerivAt_solitonTheta_space α β A₂ x t)).add
      (hasDerivAt_solitonTheta_space α β A₃ x t)
  have hφ₁t : ∀ x t, HasDerivAt (fun s ↦ φ₁ x s) ω₁ t := fun x t ↦
    ((hasDerivAt_solitonTheta_time α β A₁ x t).add (hasDerivAt_solitonTheta_time α β A₂ x t)).add
      (hasDerivAt_solitonTheta_time α β A₃ x t)
  have hφ₂t : ∀ x t, HasDerivAt (fun s ↦ φ₂ x s) ω₂ t := fun x t ↦
    ((hasDerivAt_solitonTheta_time α β A₁ x t).add (hasDerivAt_solitonTheta_time α β A₂ x t)).sub
      (hasDerivAt_solitonTheta_time α β A₃ x t)
  have hφ₃t : ∀ x t, HasDerivAt (fun s ↦ φ₃ x s) ω₃ t := fun x t ↦
    ((hasDerivAt_solitonTheta_time α β A₁ x t).sub (hasDerivAt_solitonTheta_time α β A₂ x t)).add
      (hasDerivAt_solitonTheta_time α β A₃ x t)
  have hφ₄t : ∀ x t, HasDerivAt (fun s ↦ φ₄ x s) ω₄ t := fun x t ↦
    (((hasDerivAt_solitonTheta_time α β A₁ x t).neg).add
      (hasDerivAt_solitonTheta_time α β A₂ x t)).add
      (hasDerivAt_solitonTheta_time α β A₃ x t)
  have hΩ₁ : ω₁ + p₁ = -(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3 + k₃ ^ 3) := by
    dsimp only [ω₁, p₁, a₁, a₂, a₃]; rw [hA₁_eq, hA₂_eq, hA₃_eq]; dsimp only [c]
    field_simp [hα.ne']; ring
  have hΩ₂ : ω₂ + p₂ = -(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3 - k₃ ^ 3) := by
    dsimp only [ω₂, p₂, a₁, a₂, a₃]; rw [hA₁_eq, hA₂_eq, hA₃_eq]; dsimp only [c]
    field_simp [hα.ne']; ring
  have hΩ₃ : ω₃ + p₃ = -(2 / 3) * β * (k₁ ^ 3 - k₂ ^ 3 + k₃ ^ 3) := by
    dsimp only [ω₃, p₃, a₁, a₂, a₃]; rw [hA₁_eq, hA₂_eq, hA₃_eq]; dsimp only [c]
    field_simp [hα.ne']; ring
  have hΩ₄ : ω₄ + p₄ = -(2 / 3) * β * (-k₁ ^ 3 + k₂ ^ 3 + k₃ ^ 3) := by
    dsimp only [ω₄, p₄, a₁, a₂, a₃]; rw [hA₁_eq, hA₂_eq, hA₃_eq]; dsimp only [c]
    field_simp [hα.ne']; ring
  have hu_eq : kdvThreeSolitonSmooth α β A₁ A₂ A₃ =
      fun x t ↦ (4 * β / (3 * α)) * ((τ x t * τ₂ x t - τ₁ x t ^ 2) / τ x t ^ 2) := rfl
  rw [hu_eq]
  refine isKdVSolution_hirota_tau (τ := τ) (τ₁ := τ₁) (τ₂ := τ₂) (τ₃ := τ₃) (τ₄ := τ₄)
    (τt := τt) (τ₁t := τ₁t) (τ₂t := τ₂t) hα.ne' hβ.ne' hτ_ne
    (fun x t ↦ hasDerivAt_fourCosh (hφ₁x x t) (hφ₂x x t) (hφ₃x x t) (hφ₄x x t))
    (fun x t ↦ (hasDerivAt_fourSinh (hφ₁x x t) (hφ₂x x t) (hφ₃x x t) (hφ₄x x t)).congr_deriv
      (by dsimp only [τ₂]; ring))
    (fun x t ↦ (hasDerivAt_fourCosh (hφ₁x x t) (hφ₂x x t) (hφ₃x x t) (hφ₄x x t)).congr_deriv
      (by dsimp only [τ₃]; ring))
    (fun x t ↦ (hasDerivAt_fourSinh (hφ₁x x t) (hφ₂x x t) (hφ₃x x t) (hφ₄x x t)).congr_deriv
      (by dsimp only [τ₄]; ring))
    (fun x t ↦ hasDerivAt_fourCosh (hφ₁t x t) (hφ₂t x t) (hφ₃t x t) (hφ₄t x t))
    (fun x t ↦ hasDerivAt_fourSinh (hφ₁t x t) (hφ₂t x t) (hφ₃t x t) (hφ₄t x t))
    (fun x t ↦ hasDerivAt_fourCosh (hφ₁t x t) (hφ₂t x t) (hφ₃t x t) (hφ₄t x t))
    (fun x t ↦ (hasDerivAt_fourSinh (hφ₁x x t) (hφ₂x x t) (hφ₃x x t) (hφ₄x x t)).congr_deriv
      (by dsimp only [τ₁t]; ring))
    (fun x t ↦ (hasDerivAt_fourCosh (hφ₁x x t) (hφ₂x x t) (hφ₃x x t) (hφ₄x x t)).congr_deriv
      (by dsimp only [τ₂t]; ring))
    (fun t ↦ by
      have h1 : Continuous (fun y ↦ φ₁ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₁x y t).continuousAt
      have h2 : Continuous (fun y ↦ φ₂ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₂x y t).continuousAt
      have h3 : Continuous (fun y ↦ φ₃ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₃x y t).continuousAt
      have h4 : Continuous (fun y ↦ φ₄ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₄x y t).continuousAt
      dsimp only [τt]; fun_prop)
    (fun t ↦ by
      have h1 : Continuous (fun y ↦ φ₁ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₁x y t).continuousAt
      have h2 : Continuous (fun y ↦ φ₂ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₂x y t).continuousAt
      have h3 : Continuous (fun y ↦ φ₃ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₃x y t).continuousAt
      have h4 : Continuous (fun y ↦ φ₄ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₄x y t).continuousAt
      dsimp only [τ₁t]; fun_prop)
    (fun t ↦ by
      have h1 : Continuous (fun y ↦ φ₁ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₁x y t).continuousAt
      have h2 : Continuous (fun y ↦ φ₂ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₂x y t).continuousAt
      have h3 : Continuous (fun y ↦ φ₃ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₃x y t).continuousAt
      have h4 : Continuous (fun y ↦ φ₄ y t) :=
        continuous_iff_continuousAt.2 fun y ↦ (hφ₄x y t).continuousAt
      dsimp only [τ₂t]; fun_prop)
    (fun x t ↦ ?_)
  rw [show τt x t + τ₁ x t =
      c₁ * (-(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3 + k₃ ^ 3)) * Real.sinh (φ₁ x t) +
      c₂ * (-(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3 - k₃ ^ 3)) * Real.sinh (φ₂ x t) +
      c₃ * (-(2 / 3) * β * (k₁ ^ 3 - k₂ ^ 3 + k₃ ^ 3)) * Real.sinh (φ₃ x t) +
      c₄ * (-(2 / 3) * β * (-k₁ ^ 3 + k₂ ^ 3 + k₃ ^ 3)) * Real.sinh (φ₄ x t) by
        dsimp only [τt, τ₁]; rw [← hΩ₁, ← hΩ₂, ← hΩ₃, ← hΩ₄]; ring,
    show τ₁t x t + τ₂ x t =
      c₁ * p₁ * (-(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3 + k₃ ^ 3)) * Real.cosh (φ₁ x t) +
      c₂ * p₂ * (-(2 / 3) * β * (k₁ ^ 3 + k₂ ^ 3 - k₃ ^ 3)) * Real.cosh (φ₂ x t) +
      c₃ * p₃ * (-(2 / 3) * β * (k₁ ^ 3 - k₂ ^ 3 + k₃ ^ 3)) * Real.cosh (φ₃ x t) +
      c₄ * p₄ * (-(2 / 3) * β * (-k₁ ^ 3 + k₂ ^ 3 + k₃ ^ 3)) * Real.cosh (φ₄ x t) by
        dsimp only [τ₁t, τ₂]; rw [← hΩ₁, ← hΩ₂, ← hΩ₃, ← hΩ₄]; ring]
  dsimp only [τ, τ₁, τ₂, τ₃, τ₄, φ₁, φ₂, φ₃, φ₄]
  exact threeSoliton_hirota_bilinear k₁ k₂ k₃ β
    (solitonTheta α β A₁ x t) (solitonTheta α β A₂ x t) (solitonTheta α β A₃ x t)

private lemma threeSoliton_tau_expand (k₁ k₂ k₃ θ₁ θ₂ θ₃ : ℝ) :
    let c₁ := (k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁); let c₂ := (k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)
    let c₃ := (k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁); let c₄ := (k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)
    let s₁ := Real.sinh θ₁; let ch₁ := Real.cosh θ₁
    let s₂ := Real.sinh θ₂; let ch₂ := Real.cosh θ₂
    let s₃ := Real.sinh θ₃; let ch₃ := Real.cosh θ₃
    c₁ * Real.cosh (θ₁ + θ₂ + θ₃) + c₂ * Real.cosh (θ₁ + θ₂ - θ₃) +
      c₃ * Real.cosh (θ₁ - θ₂ + θ₃) + c₄ * Real.cosh (-θ₁ + θ₂ + θ₃) =
      4 * (k₂ * (k₃ ^ 2 - k₁ ^ 2) * ch₁ * ch₂ * ch₃ +
        k₃ * (k₁ ^ 2 - k₂ ^ 2) * ch₁ * s₂ * s₃ +
        k₁ * (k₂ ^ 2 - k₃ ^ 2) * s₁ * s₂ * ch₃) := by
  dsimp only
  rw [show θ₁ + θ₂ + θ₃ = (θ₁ + θ₂) + θ₃ by ring, show θ₁ + θ₂ - θ₃ = (θ₁ + θ₂) - θ₃ by ring,
    show θ₁ - θ₂ + θ₃ = (θ₁ - θ₂) + θ₃ by ring, show -θ₁ + θ₂ + θ₃ = (θ₂ + θ₃) - θ₁ by ring,
    Real.cosh_add, Real.cosh_sub, Real.cosh_add, Real.cosh_sub,
    Real.cosh_add, Real.sinh_add, Real.cosh_sub, Real.sinh_sub,
    Real.cosh_add, Real.sinh_add]
  ring

private lemma threeSoliton_tau1_expand (k₁ k₂ k₃ θ₁ θ₂ θ₃ : ℝ) :
    let c₁ := (k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁); let c₂ := (k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)
    let c₃ := (k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁); let c₄ := (k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)
    let p₁ := k₁ + k₂ + k₃; let p₂ := k₁ + k₂ - k₃
    let p₃ := k₁ - k₂ + k₃; let p₄ := -k₁ + k₂ + k₃
    let s₁ := Real.sinh θ₁; let ch₁ := Real.cosh θ₁
    let s₂ := Real.sinh θ₂; let ch₂ := Real.cosh θ₂
    let s₃ := Real.sinh θ₃; let ch₃ := Real.cosh θ₃
    c₁ * p₁ * Real.sinh (θ₁ + θ₂ + θ₃) + c₂ * p₂ * Real.sinh (θ₁ + θ₂ - θ₃) +
      c₃ * p₃ * Real.sinh (θ₁ - θ₂ + θ₃) + c₄ * p₄ * Real.sinh (-θ₁ + θ₂ + θ₃) =
      4 * (k₁ * k₂ * (k₂ ^ 2 - k₁ ^ 2) * s₁ * ch₂ * ch₃ +
        k₂ * k₃ * (k₃ ^ 2 - k₂ ^ 2) * ch₁ * ch₂ * s₃ +
        k₁ * k₃ * (k₁ ^ 2 - k₃ ^ 2) * s₁ * s₂ * s₃) := by
  dsimp only
  rw [show θ₁ + θ₂ + θ₃ = (θ₁ + θ₂) + θ₃ by ring, show θ₁ + θ₂ - θ₃ = (θ₁ + θ₂) - θ₃ by ring,
    show θ₁ - θ₂ + θ₃ = (θ₁ - θ₂) + θ₃ by ring, show -θ₁ + θ₂ + θ₃ = (θ₂ + θ₃) - θ₁ by ring,
    Real.sinh_add, Real.sinh_sub, Real.sinh_add, Real.sinh_sub,
    Real.sinh_add, Real.cosh_add, Real.sinh_sub, Real.cosh_sub,
    Real.sinh_add, Real.cosh_add]
  ring

private lemma threeSoliton_tau2_expand (k₁ k₂ k₃ θ₁ θ₂ θ₃ : ℝ) :
    let c₁ := (k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁); let c₂ := (k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁)
    let c₃ := (k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁); let c₄ := (k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁)
    let p₁ := k₁ + k₂ + k₃; let p₂ := k₁ + k₂ - k₃
    let p₃ := k₁ - k₂ + k₃; let p₄ := -k₁ + k₂ + k₃
    let s₁ := Real.sinh θ₁; let ch₁ := Real.cosh θ₁
    let s₂ := Real.sinh θ₂; let ch₂ := Real.cosh θ₂
    let s₃ := Real.sinh θ₃; let ch₃ := Real.cosh θ₃
    c₁ * p₁ ^ 2 * Real.cosh (θ₁ + θ₂ + θ₃) + c₂ * p₂ ^ 2 * Real.cosh (θ₁ + θ₂ - θ₃) +
      c₃ * p₃ ^ 2 * Real.cosh (θ₁ - θ₂ + θ₃) + c₄ * p₄ ^ 2 * Real.cosh (-θ₁ + θ₂ + θ₃) =
      4 * (k₂ * (k₃ ^ 2 - k₁ ^ 2) * (k₁ ^ 2 - k₂ ^ 2 + k₃ ^ 2) * ch₁ * ch₂ * ch₃ +
        k₃ * (k₁ ^ 2 - k₂ ^ 2) * (k₁ ^ 2 + k₂ ^ 2 - k₃ ^ 2) * ch₁ * s₂ * s₃ +
        k₁ * (k₂ ^ 2 - k₃ ^ 2) * (-k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) * s₁ * s₂ * ch₃) := by
  dsimp only
  rw [show θ₁ + θ₂ + θ₃ = (θ₁ + θ₂) + θ₃ by ring, show θ₁ + θ₂ - θ₃ = (θ₁ + θ₂) - θ₃ by ring,
    show θ₁ - θ₂ + θ₃ = (θ₁ - θ₂) + θ₃ by ring, show -θ₁ + θ₂ + θ₃ = (θ₂ + θ₃) - θ₁ by ring,
    Real.cosh_add, Real.cosh_sub, Real.cosh_add, Real.cosh_sub,
    Real.cosh_add, Real.sinh_add, Real.cosh_sub, Real.sinh_sub,
    Real.cosh_add, Real.sinh_add]
  ring

private lemma threeSoliton_tau_log_deriv_poly (k₁ k₂ k₃ s₁ ch₁ s₂ ch₂ s₃ ch₃ : ℝ)
    (h₁ : ch₁ ^ 2 - s₁ ^ 2 = 1) (h₂ : ch₂ ^ 2 - s₂ ^ 2 = 1) (h₃ : ch₃ ^ 2 - s₃ ^ 2 = 1) :
    let T₀ := 4 * (k₂ * (k₃ ^ 2 - k₁ ^ 2) * ch₁ * ch₂ * ch₃ +
      k₃ * (k₁ ^ 2 - k₂ ^ 2) * ch₁ * s₂ * s₃ + k₁ * (k₂ ^ 2 - k₃ ^ 2) * s₁ * s₂ * ch₃)
    let T₁ := 4 * (k₁ * k₂ * (k₂ ^ 2 - k₁ ^ 2) * s₁ * ch₂ * ch₃ +
      k₂ * k₃ * (k₃ ^ 2 - k₂ ^ 2) * ch₁ * ch₂ * s₃ + k₁ * k₃ * (k₁ ^ 2 - k₃ ^ 2) * s₁ * s₂ * s₃)
    let T₂ := 4 * (k₂ * (k₃ ^ 2 - k₁ ^ 2) * (k₁ ^ 2 - k₂ ^ 2 + k₃ ^ 2) * ch₁ * ch₂ * ch₃ +
      k₃ * (k₁ ^ 2 - k₂ ^ 2) * (k₁ ^ 2 + k₂ ^ 2 - k₃ ^ 2) * ch₁ * s₂ * s₃ +
      k₁ * (k₂ ^ 2 - k₃ ^ 2) * (-k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) * s₁ * s₂ * ch₃)
    let D₁ := k₁ * s₁ * s₂ - k₂ * ch₁ * ch₂
    let D₂ := -k₁ * s₁ * ch₃ + k₃ * ch₁ * s₃
    k₁ ^ 2 * T₀ ^ 2 - 16 * (k₂ ^ 2 - k₃ ^ 2) *
      (-(k₁ ^ 2 - k₂ ^ 2) * (k₁ ^ 2 * s₂ ^ 2 + k₂ ^ 2 * ch₁ ^ 2) * D₂ ^ 2 +
        (k₃ ^ 2 - k₁ ^ 2) * (k₃ ^ 2 * ch₁ ^ 2 - k₁ ^ 2 * ch₃ ^ 2) * D₁ ^ 2) =
      ch₁ ^ 2 * (T₀ * T₂ - T₁ ^ 2) := by
  dsimp only
  linear_combination 16 * ch₁ ^ 2 * (
    k₂ ^ 2 * (-ch₁ ^ 2 * ch₃ ^ 2 * k₁ ^ 6 + ch₁ ^ 2 * ch₃ ^ 2 * k₁ ^ 4 * k₂ ^ 2 +
      ch₁ ^ 2 * ch₃ ^ 2 * k₁ ^ 4 * k₃ ^ 2 - 2 * ch₁ ^ 2 * ch₃ ^ 2 * k₁ ^ 2 * k₂ ^ 2 * k₃ ^ 2 +
      ch₁ ^ 2 * ch₃ ^ 2 * k₁ ^ 2 * k₃ ^ 4 + ch₁ ^ 2 * ch₃ ^ 2 * k₂ ^ 2 * k₃ ^ 4 -
      ch₁ ^ 2 * ch₃ ^ 2 * k₃ ^ 6 + ch₁ ^ 2 * k₁ ^ 2 * k₂ ^ 2 * k₃ ^ 2 -
      ch₁ ^ 2 * k₁ ^ 2 * k₃ ^ 4 + ch₁ ^ 2 * k₂ ^ 4 * k₃ ^ 2 * s₃ ^ 2 -
      2 * ch₁ ^ 2 * k₂ ^ 2 * k₃ ^ 4 * s₃ ^ 2 - ch₁ ^ 2 * k₂ ^ 2 * k₃ ^ 4 +
      ch₁ ^ 2 * k₃ ^ 6 * s₃ ^ 2 + ch₁ ^ 2 * k₃ ^ 6 +
      2 * ch₁ * ch₃ * k₁ ^ 3 * k₂ ^ 2 * k₃ * s₁ * s₃ -
      2 * ch₁ * ch₃ * k₁ ^ 3 * k₃ ^ 3 * s₁ * s₃ -
      2 * ch₁ * ch₃ * k₁ * k₂ ^ 4 * k₃ * s₁ * s₃ +
      2 * ch₁ * ch₃ * k₁ * k₂ ^ 2 * k₃ ^ 3 * s₁ * s₃ + ch₃ ^ 2 * k₁ ^ 6 * s₁ ^ 2 +
      ch₃ ^ 2 * k₁ ^ 6 - 2 * ch₃ ^ 2 * k₁ ^ 4 * k₂ ^ 2 * s₁ ^ 2 - ch₃ ^ 2 * k₁ ^ 4 * k₂ ^ 2 -
      ch₃ ^ 2 * k₁ ^ 4 * k₃ ^ 2 + ch₃ ^ 2 * k₁ ^ 2 * k₂ ^ 4 * s₁ ^ 2 +
      ch₃ ^ 2 * k₁ ^ 2 * k₂ ^ 2 * k₃ ^ 2) * h₂ +
    (k₁ - k₃) * (k₁ + k₃) * (-ch₁ ^ 2 * k₁ ^ 4 * k₂ ^ 2 * s₂ ^ 2 -
      ch₁ ^ 2 * k₁ ^ 4 * k₂ ^ 2 + ch₁ ^ 2 * k₁ ^ 2 * k₂ ^ 4 * s₂ ^ 2 +
      ch₁ ^ 2 * k₁ ^ 2 * k₂ ^ 4 - ch₁ ^ 2 * k₂ ^ 4 * k₃ ^ 2 * s₂ ^ 2 -
      ch₁ ^ 2 * k₂ ^ 4 * k₃ ^ 2 + ch₁ ^ 2 * k₂ ^ 2 * k₃ ^ 4 * s₂ ^ 2 +
      ch₁ ^ 2 * k₂ ^ 2 * k₃ ^ 4 + 2 * ch₁ * ch₂ * k₁ * k₂ ^ 3 * k₃ ^ 2 * s₁ * s₂ -
      2 * ch₁ * ch₂ * k₁ * k₂ * k₃ ^ 4 * s₁ * s₂ + k₁ ^ 4 * k₂ ^ 2 * s₁ ^ 2 * s₂ ^ 2 +
      k₁ ^ 4 * k₂ ^ 2 * s₁ ^ 2 + k₁ ^ 4 * k₂ ^ 2 * s₂ ^ 2 + k₁ ^ 4 * k₂ ^ 2 -
      k₁ ^ 2 * k₂ ^ 4 * s₁ ^ 2 * s₂ ^ 2 - k₁ ^ 2 * k₂ ^ 4 * s₁ ^ 2 -
      k₁ ^ 2 * k₂ ^ 4 * s₂ ^ 2 - k₁ ^ 2 * k₂ ^ 4 -
      k₁ ^ 2 * k₂ ^ 2 * k₃ ^ 2 * s₁ ^ 2 * s₂ ^ 2 + k₁ ^ 2 * k₃ ^ 4 * s₁ ^ 2 * s₂ ^ 2) * h₃ -
    k₁ ^ 2 * (k₁ - k₂) * (k₁ + k₂) * (k₁ - k₃) * (k₁ + k₃) *
      (-2 * ch₂ * ch₃ * k₂ * k₃ * s₂ * s₃ + k₂ ^ 2 * s₂ ^ 2 * s₃ ^ 2 + k₂ ^ 2 * s₂ ^ 2 +
        k₂ ^ 2 * s₃ ^ 2 + k₂ ^ 2 + k₃ ^ 2 * s₂ ^ 2 * s₃ ^ 2) * h₁)

private lemma threeSoliton_log_deriv_field_eq
    (c k₁ k₂ k₃ s₂ ch₁ ch₃ T₀ T₁ T₂ D₁ D₂ : ℝ)
    (hc : c ≠ 0) (hT₀ : T₀ ≠ 0) (hch₁ : ch₁ ≠ 0) (hD₁ : D₁ ≠ 0) (hD₂ : D₂ ≠ 0)
    (hpoly : k₁ ^ 2 * T₀ ^ 2 - 16 * (k₂ ^ 2 - k₃ ^ 2) *
      (-(k₁ ^ 2 - k₂ ^ 2) * (k₁ ^ 2 * s₂ ^ 2 + k₂ ^ 2 * ch₁ ^ 2) * D₂ ^ 2 +
        (k₃ ^ 2 - k₁ ^ 2) * (k₃ ^ 2 * ch₁ ^ 2 - k₁ ^ 2 * ch₃ ^ 2) * D₁ ^ 2) =
      ch₁ ^ 2 * (T₀ * T₂ - T₁ ^ 2)) :
    c * ((T₀ * T₂ - T₁ ^ 2) / T₀ ^ 2) =
      c * k₁ ^ 2 * ch₁⁻¹ ^ 2 - 2 * (c * k₂ ^ 2 - c * k₃ ^ 2) *
        ((-c * (k₁ ^ 2 - k₂ ^ 2) * (k₁ ^ 2 * s₂ ^ 2 + k₂ ^ 2 * ch₁ ^ 2) / D₁ ^ 2 +
          c * (k₃ ^ 2 - k₁ ^ 2) * (-k₁ ^ 2 * ch₃ ^ 2 + k₃ ^ 2 * ch₁ ^ 2) / D₂ ^ 2) /
        (c * ch₁ ^ 2 * T₀ ^ 2 / (8 * D₁ ^ 2 * D₂ ^ 2))) := by
  field_simp [hc, hT₀, hch₁, hD₁, hD₂]
  linear_combination -hpoly

/-- Away from the removable singular loci $\Theta_2 = 0$ and
$-\sqrt{2A_1}\tanh\Theta_1 + \sqrt{2A_3}\tanh\Theta_3 = 0$, `kdvThreeSolitonSmooth` agrees
with `kdvThreeSoliton` (``, `main.tex:142-143`). -/
theorem kdvThreeSolitonSmooth_eq_kdvThreeSoliton {α β A₁ A₂ A₃ x t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃)
    (hθ₂ : solitonTheta α β A₂ x t ≠ 0)
    (hden₂ : -Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x t) +
      Real.sqrt (2 * A₃) * Real.tanh (solitonTheta α β A₃ x t) ≠ 0) :
    kdvThreeSolitonSmooth α β A₁ A₂ A₃ x t = kdvThreeSoliton α β A₁ A₂ A₃ x t := by
  have hA₂ : 0 < A₂ := hA₁.trans hA₁₂
  have hA₃ : 0 < A₃ := hA₂.trans hA₂₃
  set c : ℝ := 4 * β / (3 * α)
  set k₁ : ℝ := Real.sqrt ((3 * α / (4 * β)) * A₁)
  set k₂ : ℝ := Real.sqrt ((3 * α / (4 * β)) * A₂)
  set k₃ : ℝ := Real.sqrt ((3 * α / (4 * β)) * A₃)
  have hc_pos : 0 < c := by positivity
  have hk₁_pos : 0 < k₁ := Real.sqrt_pos.2 (by positivity)
  have hk₁₂ : k₁ < k₂ := Real.sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_left hA₁₂ (by positivity))
  have hk₂₃ : k₂ < k₃ := Real.sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_left hA₂₃ (by positivity))
  have hk₂_pos : 0 < k₂ := hk₁_pos.trans hk₁₂
  have hk₃_pos : 0 < k₃ := hk₂_pos.trans hk₂₃
  have hA₁_eq : A₁ = c * k₁ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [c]; field_simp [hα.ne', hβ.ne']
  have hA₂_eq : A₂ = c * k₂ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [c]; field_simp [hα.ne', hβ.ne']
  have hA₃_eq : A₃ = c * k₃ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [c]; field_simp [hα.ne', hβ.ne']
  have hs2A₁ : Real.sqrt (2 * A₁) = Real.sqrt (2 * c) * k₁ := by
    rw [hA₁_eq, show 2 * (c * k₁ ^ 2) = (2 * c) * k₁ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hk₁_pos.le]
  have hs2A₂ : Real.sqrt (2 * A₂) = Real.sqrt (2 * c) * k₂ := by
    rw [hA₂_eq, show 2 * (c * k₂ ^ 2) = (2 * c) * k₂ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hk₂_pos.le]
  have hs2A₃ : Real.sqrt (2 * A₃) = Real.sqrt (2 * c) * k₃ := by
    rw [hA₃_eq, show 2 * (c * k₃ ^ 2) = (2 * c) * k₃ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hk₃_pos.le]
  set θ₁ := solitonTheta α β A₁ x t
  set θ₂ := solitonTheta α β A₂ x t
  set θ₃ := solitonTheta α β A₃ x t
  set s₁ := Real.sinh θ₁; set ch₁ := Real.cosh θ₁
  set s₂ := Real.sinh θ₂; set ch₂ := Real.cosh θ₂
  set s₃ := Real.sinh θ₃; set ch₃ := Real.cosh θ₃
  have hch₁_ne : ch₁ ≠ 0 := (Real.cosh_pos θ₁).ne'
  have hch₂_ne : ch₂ ≠ 0 := (Real.cosh_pos θ₂).ne'
  have hch₃_ne : ch₃ ≠ 0 := (Real.cosh_pos θ₃).ne'
  have hs₂_ne : s₂ ≠ 0 := Real.sinh_ne_zero.2 hθ₂
  set D₁ : ℝ := k₁ * s₁ * s₂ - k₂ * ch₁ * ch₂
  set D₂ : ℝ := -k₁ * s₁ * ch₃ + k₃ * ch₁ * s₃
  have hD₁_ne : D₁ ≠ 0 := by
    have hden_neg := twoSolitonSmooth_den_neg hA₁ hA₁₂ θ₁ θ₂
    have hsA₁ : Real.sqrt A₁ = Real.sqrt c * k₁ := by
      rw [hA₁_eq, Real.sqrt_mul hc_pos.le, Real.sqrt_sq hk₁_pos.le]
    have hsA₂ : Real.sqrt A₂ = Real.sqrt c * k₂ := by
      rw [hA₂_eq, Real.sqrt_mul hc_pos.le, Real.sqrt_sq hk₂_pos.le]
    rw [hsA₁, hsA₂] at hden_neg
    intro h0
    have h0' : Real.sqrt c * k₁ * s₁ * s₂ - Real.sqrt c * k₂ * ch₁ * ch₂ = 0 := by
      dsimp only [D₁] at h0; linear_combination Real.sqrt c * h0
    linarith
  have hD₂_ne : D₂ ≠ 0 := by
    rw [hs2A₁, hs2A₃, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh] at hden₂
    intro h0
    apply hden₂
    dsimp only [D₂] at h0
    field_simp [hch₁_ne, hch₃_ne]
    linear_combination Real.sqrt (2 * c) * h0
  have hD₁_ne1 : k₁ * s₂ * s₁ - k₂ * ch₁ * ch₂ ≠ 0 := by
    convert hD₁_ne using 1; dsimp only [D₁]; ring
  have hD₂_ne1 : -(k₁ * ch₃ * s₁) + k₃ * ch₁ * s₃ ≠ 0 := by
    convert hD₂_ne using 1; dsimp only [D₂]; ring
  set T₀ : ℝ := 4 * (k₂ * (k₃ ^ 2 - k₁ ^ 2) * ch₁ * ch₂ * ch₃ +
    k₃ * (k₁ ^ 2 - k₂ ^ 2) * ch₁ * s₂ * s₃ + k₁ * (k₂ ^ 2 - k₃ ^ 2) * s₁ * s₂ * ch₃)
  set T₁ : ℝ := 4 * (k₁ * k₂ * (k₂ ^ 2 - k₁ ^ 2) * s₁ * ch₂ * ch₃ +
    k₂ * k₃ * (k₃ ^ 2 - k₂ ^ 2) * ch₁ * ch₂ * s₃ + k₁ * k₃ * (k₁ ^ 2 - k₃ ^ 2) * s₁ * s₂ * s₃)
  set T₂ : ℝ := 4 * (k₂ * (k₃ ^ 2 - k₁ ^ 2) * (k₁ ^ 2 - k₂ ^ 2 + k₃ ^ 2) * ch₁ * ch₂ * ch₃ +
    k₃ * (k₁ ^ 2 - k₂ ^ 2) * (k₁ ^ 2 + k₂ ^ 2 - k₃ ^ 2) * ch₁ * s₂ * s₃ +
    k₁ * (k₂ ^ 2 - k₃ ^ 2) * (-k₁ ^ 2 + k₂ ^ 2 + k₃ ^ 2) * s₁ * s₂ * ch₃)
  have hT₀_pos : 0 < T₀ := by
    have hexp := threeSoliton_tau_expand k₁ k₂ k₃ θ₁ θ₂ θ₃
    dsimp only at hexp
    dsimp only [T₀]
    rw [← hexp]
    have hk₁₂' : 0 < k₂ - k₁ := sub_pos.2 hk₁₂
    have hk₂₃' : 0 < k₃ - k₂ := sub_pos.2 hk₂₃
    have hk₁₃' : 0 < k₃ - k₁ := sub_pos.2 (hk₁₂.trans hk₂₃)
    have hc₁_pos : 0 < (k₂ - k₁) * (k₃ - k₂) * (k₃ - k₁) := mul_pos (mul_pos hk₁₂' hk₂₃') hk₁₃'
    have hc₂_pos : 0 < (k₂ - k₁) * (k₃ + k₂) * (k₃ + k₁) :=
      mul_pos (mul_pos hk₁₂' (by positivity)) (by positivity)
    have hc₃_pos : 0 < (k₂ + k₁) * (k₃ + k₂) * (k₃ - k₁) :=
      mul_pos (mul_pos (by positivity) (by positivity)) hk₁₃'
    have hc₄_pos : 0 < (k₂ + k₁) * (k₃ - k₂) * (k₃ + k₁) :=
      mul_pos (mul_pos (by positivity) hk₂₃') (by positivity)
    exact add_pos
      (add_pos (add_pos (mul_pos hc₁_pos (Real.cosh_pos _)) (mul_pos hc₂_pos (Real.cosh_pos _)))
        (mul_pos hc₃_pos (Real.cosh_pos _)))
      (mul_pos hc₄_pos (Real.cosh_pos _))
  have hs2c_ne : Real.sqrt (2 * c) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hsq2c : Real.sqrt (2 * c) ^ 2 = 2 * c := Real.sq_sqrt (by positivity)
  have hX1 : kdvThreeSolitonX1 α β A₁ A₂ x t =
      -c * (k₁ ^ 2 - k₂ ^ 2) * (k₁ ^ 2 * s₂ ^ 2 + k₂ ^ 2 * ch₁ ^ 2) / D₁ ^ 2 := by
    rw [kdvThreeSolitonX1_def, Real.sech_def, Real.csch_def, Real.tanh_eq_sinh_div_cosh,
      Real.coth_def, hs2A₁, hs2A₂]
    change -(2 * (A₁ - A₂) * (A₁ * ch₁⁻¹ ^ 2 + A₂ * s₂⁻¹ ^ 2)) /
      (Real.sqrt (2 * c) * k₁ * (s₁ / ch₁) - Real.sqrt (2 * c) * k₂ * (ch₂ / s₂)) ^ 2 = _
    rw [hA₁_eq, hA₂_eq]
    have hden_ne : Real.sqrt (2 * c) * k₁ * (s₁ / ch₁) - Real.sqrt (2 * c) * k₂ * (ch₂ / s₂) ≠
      0 := by
      intro h0; apply hD₁_ne
      have h0' : Real.sqrt (2 * c) * D₁ = 0 := by
        dsimp only [D₁]; field_simp [hch₁_ne, hs₂_ne] at h0; linear_combination h0
      exact (mul_eq_zero.1 h0').resolve_left hs2c_ne
    field_simp [hch₁_ne, hs₂_ne, hD₁_ne, hD₁_ne1, hden_ne]
    rw [hsq2c]; dsimp only [D₁]; ring
  have hX2 : kdvThreeSolitonX2 α β A₁ A₃ x t =
      c * (k₃ ^ 2 - k₁ ^ 2) * (-k₁ ^ 2 * ch₃ ^ 2 + k₃ ^ 2 * ch₁ ^ 2) / D₂ ^ 2 := by
    rw [kdvThreeSolitonX2_def, Real.sech_def, Real.sech_def, Real.tanh_eq_sinh_div_cosh,
      Real.tanh_eq_sinh_div_cosh, hs2A₁, hs2A₃]
    change (2 * (-A₁ + A₃) * (-A₁ * ch₁⁻¹ ^ 2 + A₃ * ch₃⁻¹ ^ 2)) /
      (-(Real.sqrt (2 * c) * k₁) * (s₁ / ch₁) + Real.sqrt (2 * c) * k₃ * (s₃ / ch₃)) ^ 2 = _
    rw [hA₁_eq, hA₃_eq]
    have hden_ne : -(Real.sqrt (2 * c) * k₁) * (s₁ / ch₁) +
        Real.sqrt (2 * c) * k₃ * (s₃ / ch₃) ≠ 0 := by
      intro h0; apply hD₂_ne
      have h0' : Real.sqrt (2 * c) * D₂ = 0 := by
        dsimp only [D₂]; field_simp [hch₁_ne, hch₃_ne] at h0; linear_combination h0
      exact (mul_eq_zero.1 h0').resolve_left hs2c_ne
    field_simp [hch₁_ne, hch₃_ne, hD₂_ne, hD₂_ne1, hden_ne]
    rw [hsq2c]; dsimp only [D₂]; ring
  have hX34 : kdvThreeSolitonX3 α β A₁ A₂ x t - kdvThreeSolitonX4 α β A₁ A₃ x t =
      (2 * c / Real.sqrt (2 * c)) * (ch₁ * T₀) / (4 * D₁ * D₂) := by
    rw [kdvThreeSolitonX3_def, kdvThreeSolitonX4_def, Real.tanh_eq_sinh_div_cosh,
      Real.tanh_eq_sinh_div_cosh, Real.coth_def, hs2A₁, hs2A₂, hs2A₃]
    change (2 * (A₁ - A₂)) /
        (Real.sqrt (2 * c) * k₁ * (s₁ / ch₁) - Real.sqrt (2 * c) * k₂ * (ch₂ / s₂)) -
      (2 * (-A₁ + A₃)) /
        (-(Real.sqrt (2 * c) * k₁) * (s₁ / ch₁) + Real.sqrt (2 * c) * k₃ * (s₃ / ch₃)) = _
    rw [hA₁_eq, hA₂_eq, hA₃_eq]
    have h1 : Real.sqrt (2 * c) * k₁ * (s₁ / ch₁) - Real.sqrt (2 * c) * k₂ * (ch₂ / s₂) =
        Real.sqrt (2 * c) * D₁ / (ch₁ * s₂) := by
      dsimp only [D₁]; field_simp [hch₁_ne, hs₂_ne]
    have h2 : -(Real.sqrt (2 * c) * k₁) * (s₁ / ch₁) + Real.sqrt (2 * c) * k₃ * (s₃ / ch₃) =
        Real.sqrt (2 * c) * D₂ / (ch₁ * ch₃) := by
      dsimp only [D₂]; field_simp [hch₁_ne, hch₃_ne]
    rw [h1, h2]
    field_simp [hch₁_ne, hs₂_ne, hch₃_ne, hD₁_ne, hD₂_ne, hs2c_ne]
    dsimp only [T₀, D₁, D₂]; ring
  have hX34_ne : kdvThreeSolitonX3 α β A₁ A₂ x t - kdvThreeSolitonX4 α β A₁ A₃ x t ≠ 0 := by
    rw [hX34]
    exact div_ne_zero (mul_ne_zero (div_ne_zero (by positivity) hs2c_ne)
      (mul_ne_zero hch₁_ne hT₀_pos.ne')) (mul_ne_zero (mul_ne_zero (by norm_num) hD₁_ne) hD₂_ne)
  rw [kdvThreeSolitonSmooth_def, kdvThreeSoliton_def]
  dsimp only
  rw [threeSoliton_tau_expand k₁ k₂ k₃ θ₁ θ₂ θ₃, threeSoliton_tau1_expand k₁ k₂ k₃ θ₁ θ₂ θ₃,
    threeSoliton_tau2_expand k₁ k₂ k₃ θ₁ θ₂ θ₃]
  change c * ((T₀ * T₂ - T₁ ^ 2) / T₀ ^ 2) =
    A₁ * Real.sech θ₁ ^ 2 - 2 * (A₂ - A₃) *
      ((kdvThreeSolitonX1 α β A₁ A₂ x t + kdvThreeSolitonX2 α β A₁ A₃ x t) /
        (kdvThreeSolitonX3 α β A₁ A₂ x t - kdvThreeSolitonX4 α β A₁ A₃ x t) ^ 2)
  rw [hX1, hX2, hX34, Real.sech_def, hA₁_eq, hA₂_eq, hA₃_eq]
  change c * ((T₀ * T₂ - T₁ ^ 2) / T₀ ^ 2) =
    c * k₁ ^ 2 * ch₁⁻¹ ^ 2 - 2 * (c * k₂ ^ 2 - c * k₃ ^ 2) *
      ((-c * (k₁ ^ 2 - k₂ ^ 2) * (k₁ ^ 2 * s₂ ^ 2 + k₂ ^ 2 * ch₁ ^ 2) / D₁ ^ 2 +
        c * (k₃ ^ 2 - k₁ ^ 2) * (-k₁ ^ 2 * ch₃ ^ 2 + k₃ ^ 2 * ch₁ ^ 2) / D₂ ^ 2) /
      ((2 * c / Real.sqrt (2 * c)) * (ch₁ * T₀) / (4 * D₁ * D₂)) ^ 2)
  have hpoly : k₁ ^ 2 * T₀ ^ 2 - 16 * (k₂ ^ 2 - k₃ ^ 2) *
      (-(k₁ ^ 2 - k₂ ^ 2) * (k₁ ^ 2 * s₂ ^ 2 + k₂ ^ 2 * ch₁ ^ 2) * D₂ ^ 2 +
        (k₃ ^ 2 - k₁ ^ 2) * (k₃ ^ 2 * ch₁ ^ 2 - k₁ ^ 2 * ch₃ ^ 2) * D₁ ^ 2) =
      ch₁ ^ 2 * (T₀ * T₂ - T₁ ^ 2) :=
    threeSoliton_tau_log_deriv_poly k₁ k₂ k₃ s₁ ch₁ s₂ ch₂ s₃ ch₃
      (Real.cosh_sq_sub_sinh_sq θ₁) (Real.cosh_sq_sub_sinh_sq θ₂) (Real.cosh_sq_sub_sinh_sq θ₃)
  have hden_sq : ((2 * c / Real.sqrt (2 * c)) * (ch₁ * T₀) / (4 * D₁ * D₂)) ^ 2 =
      c * ch₁ ^ 2 * T₀ ^ 2 / (8 * D₁ ^ 2 * D₂ ^ 2) := by
    rw [div_pow, mul_pow, div_pow, hsq2c]
    field_simp [hc_pos.ne', hD₁_ne, hD₂_ne]; ring
  rw [hden_sq]
  exact threeSoliton_log_deriv_field_eq c k₁ k₂ k₃ s₂ ch₁ ch₃ T₀ T₁ T₂ D₁ D₂
    hc_pos.ne' hT₀_pos.ne' hch₁_ne hD₁_ne hD₂_ne hpoly

/-- Every regular point $(x, t)$ with $\Theta_2(x, t) \neq 0$ and
$-\sqrt{2A_1}\tanh\Theta_1(x, t) + \sqrt{2A_3}\tanh\Theta_3(x, t) \neq 0$ has an open
neighborhood on which `kdvThreeSoliton` agrees with `kdvThreeSolitonSmooth`. -/
theorem kdvThreeSoliton_eq_smooth_on_nhds {α β A₁ A₂ A₃ x t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA₁ : 0 < A₁) (hA₁₂ : A₁ < A₂) (hA₂₃ : A₂ < A₃)
    (hθ₂ : solitonTheta α β A₂ x t ≠ 0)
    (hden₂ : -Real.sqrt (2 * A₁) * Real.tanh (solitonTheta α β A₁ x t) +
      Real.sqrt (2 * A₃) * Real.tanh (solitonTheta α β A₃ x t) ≠ 0) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (x, t) ∈ U ∧
      ∀ p ∈ U, kdvThreeSoliton α β A₁ A₂ A₃ p.1 p.2 =
        kdvThreeSolitonSmooth α β A₁ A₂ A₃ p.1 p.2 := by
  let g : ℝ × ℝ → ℝ := fun p ↦
    -Real.sqrt (2 * A₁) * Real.tanh (Function.uncurry (solitonTheta α β A₁) p) +
      Real.sqrt (2 * A₃) * Real.tanh (Function.uncurry (solitonTheta α β A₃) p)
  have hg : Continuous g :=
    (continuous_const.mul (Real.continuous_tanh.comp (continuous_solitonTheta_uncurry α β A₁))).add
      (continuous_const.mul (Real.continuous_tanh.comp (continuous_solitonTheta_uncurry α β A₃)))
  refine ⟨{p : ℝ × ℝ | solitonTheta α β A₂ p.1 p.2 ≠ 0} ∩ {p : ℝ × ℝ | g p ≠ 0},
    (isOpen_compl_singleton.preimage (continuous_solitonTheta_uncurry α β A₂)).inter
      (isOpen_compl_singleton.preimage hg),
    ⟨hθ₂, hden₂⟩, fun p hp ↦
      (kdvThreeSolitonSmooth_eq_kdvThreeSoliton hα hβ hA₁ hA₁₂ hA₂₃ hp.1 hp.2).symm⟩

end Papers.arxiv_2107_14237

