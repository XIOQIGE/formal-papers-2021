module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andronikos Paliathanasis, "Periodic solutions from Lie symmetries for the generalized Chen-Lee-Liu
equation", arXiv:2109.02060 (v1), https://arxiv.org/abs/2109.02060. Original paper copyright (c)
2021 Andronikos Paliathanasis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.ODE.Ermakov
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2109_02060.ScalingReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Amplitude Ermakov–Pinney Limit, Ermakov–Lewis Invariant, and Periodic Solutions

Formalizes the small-`R` Ermakov–Pinney limit of Subsection 2.1.4 (lines 488–493) of
Paliathanasis (`arXiv:2109.02060v1`), delegating the canonical Ermakov–Lewis first integral and
Pinney nonlinear superposition theory to `PaperLib.Analysis.ODE.Ermakov`.

## Main declarations

- `ermakovPinneyResidual`, `isErmakovSolOn_iff_ermakovPinneyResidual`,
  `scalingReducedODEResidual_eq_ermakovPinney_add`: small-`R` Ermakov–Pinney residual and its
  bridge to `ODE.IsErmakovSolOn`.
- `ermakovLewisInvariant`, `ermakovLewisInvariant_eq_half_ermakovInvariant`,
  `hasDerivAt_ermakovLewisInvariant`, `hasDerivAt_ermakovLewisInvariant_eq_zero`,
  `ermakovLewisInvariant_eq_of_isErmakovSolOn`: off-shell identity and on-shell conservation law.
- `pinneySuperposition`, `isErmakovSolOn_pinneySuperposition`,
  `isErmakovSol_pinneySuperposition_of_pos_of_wronskian`,
  `ermakovPinneyResidual_pinneySuperposition`, `ermakovPinney_pinneySuperposition`: Pinney
  nonlinear superposition theorems.
- `periodicErmakovPinneyProfile`, `periodicErmakovPinneyProfile_periodic`,
  `isErmakovSol_periodicErmakovPinneyProfile`, `ermakovPinney_periodicProfile`,
  `ermakovLewisInvariant_periodicErmakovPinneyProfile_eq`: explicit global periodic Ermakov–Pinney
  profiles and invariant evaluation.

## Source correspondence

Corresponds to Subsection 2.1.4 (lines 488–493) of
`draftCCL.tex` (`arXiv:2109.02060v1`).
-/

namespace Papers.arxiv_2109_02060

open PaperLib

public section

private lemma hasDerivAt_sq_ermakov {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y) ^ 2) (2 * f x * f') x :=
  (hf.pow 2).congr_deriv (by norm_num [Nat.cast_ofNat])

/-! ### Small-`R` Ermakov–Pinney reduction and Ermakov–Lewis invariant -/

/-- Residual of the Ermakov–Pinney equation obtained in the small-amplitude limit of `(gc1)`:
`R_{σσ} + (C_2 + σ^2 / 4) R - κ / R^3`. -/
noncomputable def ermakovPinneyResidual (C₂ κ σ R Rss : ℝ) : ℝ :=
  Rss + (C₂ + σ ^ 2 / 4) * R - κ / R ^ 3

lemma ermakovPinneyResidual_def (C₂ κ σ R Rss : ℝ) :
    ermakovPinneyResidual C₂ κ σ R Rss = Rss + (C₂ + σ ^ 2 / 4) * R - κ / R ^ 3 := by rfl

@[simp] lemma ermakovPinneyResidual_apply (C₂ κ σ R Rss : ℝ) :
    ermakovPinneyResidual C₂ κ σ R Rss = Rss + (C₂ + σ ^ 2 / 4) * R - κ / R ^ 3 := by rfl

/-- Characterization bridging `ermakovPinneyResidual C₂ κ σ` to `ODE.IsErmakovSolOn`. -/
theorem isErmakovSolOn_iff_ermakovPinneyResidual {C₂ κ : ℝ} {R : ℝ → ℝ} {S : Set ℝ} :
    ODE.IsErmakovSolOn (fun σ ↦ C₂ + σ ^ 2 / 4) κ R S ↔
      ∀ σ ∈ S, R σ ≠ 0 ∧ DifferentiableAt ℝ R σ ∧ DifferentiableAt ℝ (deriv R) σ ∧
        ermakovPinneyResidual C₂ κ σ (R σ) (deriv (deriv R) σ) = 0 := by
  rw [ODE.isErmakovSolOn_iff_div_pow_three]
  simp only [ermakovPinneyResidual_apply, sub_eq_zero]

/-- Exact decomposition showing `scalingReducedODEResidual` reduces to `ermakovPinneyResidual`
(with `κ = c_1^2 / 4`) up to `O(R^3)` nonlinearities `(3/4) δ^2 R^5 - δ σ R^3`. -/
theorem scalingReducedODEResidual_eq_ermakovPinney_add (δ C₂ c₁ σ R Rss : ℝ) :
    scalingReducedODEResidual δ C₂ c₁ σ R Rss =
      ermakovPinneyResidual C₂ (c₁ ^ 2 / 4) σ R Rss +
        (3 / 4 : ℝ) * δ ^ 2 * R ^ 5 - δ * σ * R ^ 3 := by
  rw [scalingReducedODEResidual_def, ermakovPinneyResidual_def]; ring

/-- The Ermakov–Lewis invariant `I_EL = (1/2) (y R' - y' R)^2 + (κ / 2) (y / R)^2` coupling
an Ermakov–Pinney solution `R` with an auxiliary linear oscillator `y`. -/
noncomputable def ermakovLewisInvariant (κ R Rx y yx : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (y * Rx - yx * R) ^ 2 + (κ / 2) * (y / R) ^ 2

lemma ermakovLewisInvariant_def (κ R Rx y yx : ℝ) :
    ermakovLewisInvariant κ R Rx y yx =
      (1 / 2 : ℝ) * (y * Rx - yx * R) ^ 2 + (κ / 2) * (y / R) ^ 2 := by rfl

@[simp] lemma ermakovLewisInvariant_apply (κ R Rx y yx : ℝ) :
    ermakovLewisInvariant κ R Rx y yx =
      (1 / 2 : ℝ) * (y * Rx - yx * R) ^ 2 + (κ / 2) * (y / R) ^ 2 := by rfl

/-- Exact identification of `ermakovLewisInvariant` with `(1/2) * ODE.ermakovInvariant`. -/
theorem ermakovLewisInvariant_eq_half_ermakovInvariant (κ : ℝ) (R Rx y yx : ℝ → ℝ) (σ : ℝ) :
    ermakovLewisInvariant κ (R σ) (Rx σ) (y σ) (yx σ) =
      (1 / 2 : ℝ) * ODE.ermakovInvariant κ y yx R Rx σ := by
  rw [ermakovLewisInvariant_apply, ODE.ermakovInvariant_apply]; ring

/-- **Off-shell Ermakov–Lewis derivative identity**: along twice-differentiable curves `R, y`
with `R σ ≠ 0`, `d/dσ ermakovLewisInvariant` factors through `ermakovPinneyResidual` and
`y'' + (C₂ + σ^2 / 4) y`. -/
theorem hasDerivAt_ermakovLewisInvariant {C₂ κ σ R' R'' y' y'' : ℝ} {R y : ℝ → ℝ}
    (hR0 : R σ ≠ 0) (hR1 : HasDerivAt R R' σ) (hR2 : HasDerivAt (deriv R) R'' σ)
    (hy1 : HasDerivAt y y' σ) (hy2 : HasDerivAt (deriv y) y'' σ) :
    HasDerivAt (fun s ↦ ermakovLewisInvariant κ (R s) (deriv R s) (y s) (deriv y s))
      ((y σ * R' - y' * R σ) *
        (y σ * ermakovPinneyResidual C₂ κ σ (R σ) R'' - R σ * (y'' + (C₂ + σ ^ 2 / 4) * y σ)))
      σ := by
  have hW : HasDerivAt (fun s ↦ y s * deriv R s - deriv y s * R s) (y σ * R'' - y'' * R σ) σ := by
    have h1 := hy1.mul hR2
    have h2 := hy2.mul hR1
    rw [hR1.deriv] at h1
    rw [hy1.deriv] at h2
    exact (h1.sub h2).congr_deriv (by ring)
  have hWsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (y s * deriv R s - deriv y s * R s) ^ 2)
      ((y σ * R' - y' * R σ) * (y σ * R'' - y'' * R σ)) σ := by
    have h := (hasDerivAt_sq_ermakov hW).const_mul (1 / 2 : ℝ)
    rw [hR1.deriv, hy1.deriv] at h
    exact h.congr_deriv (by ring)
  have hqsq : HasDerivAt (fun s ↦ (κ / 2) * (y s / R s) ^ 2)
      (κ * y σ * (y' * R σ - y σ * R') / (R σ) ^ 3) σ := by
    have h := ((hasDerivAt_sq_ermakov (hy1.div hR1 hR0)).const_mul (κ / 2))
    dsimp only [Pi.div_apply] at h
    exact h.congr_deriv (by field_simp [hR0])
  refine (hWsq.add hqsq).congr_deriv ?_
  rw [ermakovPinneyResidual_def]; field_simp [hR0]; ring

/-- **On-shell Ermakov–Lewis conservation law** delegated to
`ODE.hasDerivAt_ermakovInvariant_eq_zero`. -/
theorem hasDerivAt_ermakovLewisInvariant_eq_zero {q : ℝ → ℝ} {κ : ℝ} {R y : ℝ → ℝ} {S : Set ℝ}
    (hy : ODE.IsHillLinearSolOn q y S) (hR : ODE.IsErmakovSolOn q κ R S) {σ : ℝ} (hσ : σ ∈ S) :
    HasDerivAt (fun s ↦ ermakovLewisInvariant κ (R s) (deriv R s) (y s) (deriv y s)) 0 σ := by
  have h := (ODE.hasDerivAt_ermakovInvariant_eq_zero hy hR hσ).const_mul (1 / 2 : ℝ)
  have heq : (fun s ↦ (1 / 2 : ℝ) * ODE.ermakovInvariant κ y (deriv y) R (deriv R) s) =
      fun s ↦ ermakovLewisInvariant κ (R s) (deriv R s) (y s) (deriv y s) :=
    funext fun s ↦ (ermakovLewisInvariant_eq_half_ermakovInvariant κ R (deriv R) y (deriv y) s).symm
  rw [heq] at h
  exact h.congr_deriv (by ring)

/-- **Ermakov–Lewis invariant constancy on intervals** delegated to
`ODE.ermakovInvariant_eq_of_isErmakovSolOn`. -/
theorem ermakovLewisInvariant_eq_of_isErmakovSolOn {J : Set ℝ} (hJ : J.OrdConnected)
    {q : ℝ → ℝ} {κ : ℝ} {R y : ℝ → ℝ} (hy : ODE.IsHillLinearSolOn q y J)
    (hR : ODE.IsErmakovSolOn q κ R J) {σ σ₀ : ℝ} (hσ : σ ∈ J) (hσ₀ : σ₀ ∈ J) :
    ermakovLewisInvariant κ (R σ) (deriv R σ) (y σ) (deriv y σ) =
      ermakovLewisInvariant κ (R σ₀) (deriv R σ₀) (y σ₀) (deriv y σ₀) := by
  simp only [ermakovLewisInvariant_eq_half_ermakovInvariant]
  rw [ODE.ermakovInvariant_eq_of_isErmakovSolOn hJ hy hR hσ hσ₀]

/-! ### Pinney nonlinear superposition and periodic profiles -/

/-- Pinney's nonlinear superposition profile `R(σ) = √(A u_1(σ)^2 + 2 B u_1(σ) u_2(σ) + C u_2(σ)^2)`
delegating directly to `ODE.ermakovSuperposition`. -/
noncomputable def pinneySuperposition (A B C : ℝ) (u₁ u₂ : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ODE.ermakovSuperposition A B C u₁ u₂ σ

lemma pinneySuperposition_def (A B C : ℝ) (u₁ u₂ : ℝ → ℝ) (σ : ℝ) :
    pinneySuperposition A B C u₁ u₂ σ =
      Real.sqrt (A * (u₁ σ) ^ 2 + 2 * B * u₁ σ * u₂ σ + C * (u₂ σ) ^ 2) := by rfl

@[simp] lemma pinneySuperposition_apply (A B C : ℝ) (u₁ u₂ : ℝ → ℝ) (σ : ℝ) :
    pinneySuperposition A B C u₁ u₂ σ =
      Real.sqrt (A * (u₁ σ) ^ 2 + 2 * B * u₁ σ * u₂ σ + C * (u₂ σ) ^ 2) := by rfl

lemma pinneySuperposition_eq_ermakovSuperposition (A B C : ℝ) (u₁ u₂ : ℝ → ℝ) :
    pinneySuperposition A B C u₁ u₂ = ODE.ermakovSuperposition A B C u₁ u₂ := by rfl

/-- **Pinney's theorem on open sets** via `ODE.isErmakovSolOn_ermakovSuperposition`. -/
theorem isErmakovSolOn_pinneySuperposition {q : ℝ → ℝ} {A B C κ : ℝ} {u₁ u₂ : ℝ → ℝ}
    {S : Set ℝ} (hS : IsOpen S)
    (h₁ : ODE.IsHillLinearSolOn q u₁ S) (h₂ : ODE.IsHillLinearSolOn q u₂ S)
    (hpos : ∀ σ ∈ S, 0 < ODE.ermakovQuadForm A B C u₁ u₂ σ)
    (hκ : ∀ σ ∈ S, (A * C - B ^ 2) * (u₁ σ * deriv u₂ σ - deriv u₁ σ * u₂ σ) ^ 2 = κ) :
    ODE.IsErmakovSolOn q κ (pinneySuperposition A B C u₁ u₂) S :=
  ODE.isErmakovSolOn_ermakovSuperposition hS h₁ h₂ hpos hκ

/-- **Global positive-definite Pinney theorem** via
`ODE.isErmakovSol_ermakovSuperposition_of_pos_of_wronskian`. -/
theorem isErmakovSol_pinneySuperposition_of_pos_of_wronskian {q : ℝ → ℝ} {A B C κ : ℝ}
    {u₁ u₂ : ℝ → ℝ} (h₁ : ODE.IsHillLinearSol q u₁) (h₂ : ODE.IsHillLinearSol q u₂)
    (hA : 0 < A) (hκ : 0 < κ)
    (hW : u₁ 0 * deriv u₂ 0 - deriv u₁ 0 * u₂ 0 ≠ 0)
    (hdet : A * C - B ^ 2 = κ / (u₁ 0 * deriv u₂ 0 - deriv u₁ 0 * u₂ 0) ^ 2) :
    ODE.IsErmakovSol q κ (pinneySuperposition A B C u₁ u₂) :=
  ODE.isErmakovSol_ermakovSuperposition_of_pos_of_wronskian h₁ h₂ hA hκ hW hdet

/-- **Pinney superposition for the `(gc1)` small-`R` Ermakov–Pinney equation**: any linearly
independent pair `u₁, u₂` of solutions to `y'' + (C₂ + σ^2 / 4) y = 0` yields a global positive
solution of `ermakovPinneyResidual C₂ (c₁^2 / 4)` when `A > 0`, `c₁ ≠ 0`, and
`(A C - B^2) W(u₁, u₂)^2 = c₁^2 / 4`. -/
theorem ermakovPinneyResidual_pinneySuperposition {C₂ c₁ A B C : ℝ} {u₁ u₂ : ℝ → ℝ}
    (h₁ : ODE.IsHillLinearSol (fun σ ↦ C₂ + σ ^ 2 / 4) u₁)
    (h₂ : ODE.IsHillLinearSol (fun σ ↦ C₂ + σ ^ 2 / 4) u₂)
    (hA : 0 < A) (hc₁ : c₁ ≠ 0)
    (hW : u₁ 0 * deriv u₂ 0 - deriv u₁ 0 * u₂ 0 ≠ 0)
    (hdet : A * C - B ^ 2 = (c₁ ^ 2 / 4) / (u₁ 0 * deriv u₂ 0 - deriv u₁ 0 * u₂ 0) ^ 2)
    (σ : ℝ) :
    pinneySuperposition A B C u₁ u₂ σ ≠ 0 ∧
    ermakovPinneyResidual C₂ (c₁ ^ 2 / 4) σ (pinneySuperposition A B C u₁ u₂ σ)
      (deriv (deriv (pinneySuperposition A B C u₁ u₂)) σ) = 0 := by
  have hsol := isErmakovSol_pinneySuperposition_of_pos_of_wronskian h₁ h₂ hA
    (div_pos (sq_pos_of_ne_zero hc₁) (by norm_num)) hW hdet
  have hdiv := (isErmakovSolOn_iff_ermakovPinneyResidual.mp (hsol.isErmakovSolOn Set.univ))
    σ (Set.mem_univ σ)
  exact ⟨hdiv.1, hdiv.2.2.2⟩

/-- **Pointwise Pinney theorem (1950)**: delegates derivatives of `pinneySuperposition` to
`ODE.hasDerivAt_ermakovSuperposition`, `ODE.deriv_ermakovSuperposition`, and
`ODE.deriv_deriv_ermakovSuperposition`. -/
theorem ermakovPinney_pinneySuperposition {A B C κ Ω σ u₁' u₁'' u₂' u₂'' : ℝ}
    {u₁ u₂ : ℝ → ℝ}
    (hQpos : ∀ᶠ s in nhds σ, 0 < A * (u₁ s) ^ 2 + 2 * B * u₁ s * u₂ s + C * (u₂ s) ^ 2)
    (hu₁diff : ∀ᶠ s in nhds σ, DifferentiableAt ℝ u₁ s)
    (hu₂diff : ∀ᶠ s in nhds σ, DifferentiableAt ℝ u₂ s)
    (hu₁1 : HasDerivAt u₁ u₁' σ) (hu₁2 : HasDerivAt (deriv u₁) u₁'' σ)
    (hu₂1 : HasDerivAt u₂ u₂' σ) (hu₂2 : HasDerivAt (deriv u₂) u₂'' σ)
    (hlin₁ : u₁'' + Ω * u₁ σ = 0) (hlin₂ : u₂'' + Ω * u₂ σ = 0)
    (hW : u₁ σ * u₂' - u₁' * u₂ σ ≠ 0)
    (hdet : A * C - B ^ 2 = κ / (u₁ σ * u₂' - u₁' * u₂ σ) ^ 2) :
    let R := pinneySuperposition A B C u₁ u₂
    HasDerivAt R (deriv R σ) σ ∧
    HasDerivAt (deriv R) (deriv (deriv R) σ) σ ∧
    deriv (deriv R) σ + Ω * R σ - κ / (R σ) ^ 3 = 0 := by
  intro R
  have hQpos' : ∀ᶠ s in nhds σ, 0 < ODE.ermakovQuadForm A B C u₁ u₂ s := by
    simpa only [ODE.ermakovQuadForm_apply] using hQpos
  have hQ0 : 0 < ODE.ermakovQuadForm A B C u₁ u₂ σ := hQpos'.self_of_nhds
  have hR1 := ODE.hasDerivAt_ermakovSuperposition hu₁1.differentiableAt hu₂1.differentiableAt hQ0
  let N : ℝ → ℝ := fun w ↦ A * u₁ w * deriv u₁ w +
    B * (u₁ w * deriv u₂ w + u₂ w * deriv u₁ w) + C * u₂ w * deriv u₂ w
  have hev : deriv (ODE.ermakovSuperposition A B C u₁ u₂) =ᶠ[nhds σ]
      fun w ↦ N w / ODE.ermakovSuperposition A B C u₁ u₂ w := by
    filter_upwards [hu₁diff, hu₂diff, hQpos'] with w hw₁ hw₂ hwpos
    exact ODE.deriv_ermakovSuperposition hw₁ hw₂ hwpos
  have hN : HasDerivAt N
      (ODE.ermakovQuadForm A B C (deriv u₁) (deriv u₂) σ +
        (A * u₁ σ * u₁'' + B * (u₁ σ * u₂'' + u₂ σ * u₁'') + C * u₂ σ * u₂'')) σ := by
    have hp1 := (hu₁1.const_mul A).mul hu₁2
    have hp2 := ((hu₁1.mul hu₂2).add (hu₂1.mul hu₁2)).const_mul B
    have hp3 := (hu₂1.const_mul C).mul hu₂2
    rw [hu₁1.deriv] at hp1 hp2
    rw [hu₂1.deriv] at hp2 hp3
    refine ((hp1.add hp2).add hp3).congr_deriv ?_
    simp only [ODE.ermakovQuadForm_apply, hu₁1.deriv, hu₂1.deriv]; ring
  have hR_ne : ODE.ermakovSuperposition A B C u₁ u₂ σ ≠ 0 :=
    (ODE.ermakovSuperposition_apply A B C u₁ u₂ σ ▸ Real.sqrt_pos.mpr hQ0).ne'
  have hR2 := (hN.div hR1 hR_ne).congr_of_eventuallyEq hev
  have hd2 := ODE.deriv_deriv_ermakovSuperposition hu₁diff hu₂diff
    hu₁2.differentiableAt hu₂2.differentiableAt hQ0
  change deriv (deriv R) σ = _ at hd2
  refine ⟨hR1.deriv ▸ hR1, hR2.deriv ▸ hR2, ?_⟩
  rw [hd2, hu₁1.deriv, hu₂1.deriv, hu₁2.deriv, hu₂2.deriv]
  have hR_sq : (ODE.ermakovSuperposition A B C u₁ u₂ σ) ^ 2 = ODE.ermakovQuadForm A B C u₁ u₂ σ :=
    Real.sq_sqrt hQ0.le
  have hnum : A * u₁ σ * u₁'' + B * (u₁ σ * u₂'' + u₂ σ * u₁'') + C * u₂ σ * u₂'' =
      -Ω * (ODE.ermakovSuperposition A B C u₁ u₂ σ) ^ 2 := by
    rw [hR_sq, ODE.ermakovQuadForm_apply]
    linear_combination (A * u₁ σ + B * u₂ σ) * hlin₁ + (B * u₁ σ + C * u₂ σ) * hlin₂
  have hκ : (A * C - B ^ 2) * (u₁ σ * u₂' - u₁' * u₂ σ) ^ 2 = κ := by
    rw [hdet, div_mul_cancel₀ _ (pow_ne_zero 2 hW)]
  change _ / ODE.ermakovSuperposition A B C u₁ u₂ σ +
      (A * C - B ^ 2) * (u₁ σ * u₂' - u₁' * u₂ σ) ^ 2 /
        (ODE.ermakovSuperposition A B C u₁ u₂ σ) ^ 3 + Ω * R σ - κ / (R σ) ^ 3 = 0
  rw [hnum, hκ]
  change (-Ω * (R σ) ^ 2) / R σ + κ / (R σ) ^ 3 + Ω * R σ - κ / (R σ) ^ 3 = 0
  have hR_ne' : R σ ≠ 0 := hR_ne
  field_simp [hR_ne']; ring

/-- Explicit periodic profile solving the autonomous Ermakov–Pinney equation
`R'' + ω^2 R - (ω a b)^2 / R^3 = 0`: `R(σ) = √(a^2 cos^2(ω σ) + b^2 sin^2(ω σ))`. -/
noncomputable def periodicErmakovPinneyProfile (ω a b σ : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 * (Real.cos (ω * σ)) ^ 2 + b ^ 2 * (Real.sin (ω * σ)) ^ 2)

lemma periodicErmakovPinneyProfile_def (ω a b σ : ℝ) :
    periodicErmakovPinneyProfile ω a b σ =
      Real.sqrt (a ^ 2 * (Real.cos (ω * σ)) ^ 2 + b ^ 2 * (Real.sin (ω * σ)) ^ 2) := by rfl

@[simp] lemma periodicErmakovPinneyProfile_apply (ω a b σ : ℝ) :
    periodicErmakovPinneyProfile ω a b σ =
      Real.sqrt (a ^ 2 * (Real.cos (ω * σ)) ^ 2 + b ^ 2 * (Real.sin (ω * σ)) ^ 2) := by rfl

/-- Exact periodicity `R(σ + 2 π / ω) = R(σ)` of `periodicErmakovPinneyProfile` (`ω ≠ 0`). -/
theorem periodicErmakovPinneyProfile_periodic {ω : ℝ} (hω : ω ≠ 0) (a b σ : ℝ) :
    periodicErmakovPinneyProfile ω a b (σ + 2 * Real.pi / ω) =
      periodicErmakovPinneyProfile ω a b σ := by
  rw [periodicErmakovPinneyProfile_def, periodicErmakovPinneyProfile_def,
    show ω * (σ + 2 * Real.pi / ω) = ω * σ + 2 * Real.pi by field_simp [hω],
    Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma isHillLinearSol_cos_mul (ω : ℝ) :
    ODE.IsHillLinearSol (fun _ ↦ ω ^ 2) (fun s ↦ Real.cos (ω * s)) := by
  intro s
  have h1 : ∀ w, HasDerivAt (fun x ↦ Real.cos (ω * x)) (-ω * Real.sin (ω * w)) w := fun w ↦
    ((Real.hasDerivAt_cos (ω * w)).comp w
      (by simpa using (hasDerivAt_id w).const_mul ω)).congr_deriv (by ring)
  have hd : deriv (fun x ↦ Real.cos (ω * x)) = fun w ↦ -ω * Real.sin (ω * w) :=
    funext fun w ↦ (h1 w).deriv
  have h2 : HasDerivAt (deriv (fun x ↦ Real.cos (ω * x))) (-ω ^ 2 * Real.cos (ω * s)) s := by
    rw [hd]
    have h := ((Real.hasDerivAt_sin (ω * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul ω)).const_mul (-ω)
    exact h.congr_deriv (by ring)
  exact ⟨(h1 s).differentiableAt, h2.differentiableAt, by rw [h2.deriv]; ring⟩

private lemma isHillLinearSol_sin_mul (ω : ℝ) :
    ODE.IsHillLinearSol (fun _ ↦ ω ^ 2) (fun s ↦ Real.sin (ω * s)) := by
  intro s
  have h1 : ∀ w, HasDerivAt (fun x ↦ Real.sin (ω * x)) (ω * Real.cos (ω * w)) w := fun w ↦
    ((Real.hasDerivAt_sin (ω * w)).comp w
      (by simpa using (hasDerivAt_id w).const_mul ω)).congr_deriv (by ring)
  have hd : deriv (fun x ↦ Real.sin (ω * x)) = fun w ↦ ω * Real.cos (ω * w) :=
    funext fun w ↦ (h1 w).deriv
  have h2 : HasDerivAt (deriv (fun x ↦ Real.sin (ω * x))) (-ω ^ 2 * Real.sin (ω * s)) s := by
    rw [hd]
    have h := ((Real.hasDerivAt_cos (ω * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul ω)).const_mul ω
    exact h.congr_deriv (by ring)
  exact ⟨(h1 s).differentiableAt, h2.differentiableAt, by rw [h2.deriv]; ring⟩

/-- Every `periodicErmakovPinneyProfile ω a b` (`ω ≠ 0, a > 0, b > 0`) is strictly positive and
satisfies `ODE.IsErmakovSol (fun _ ↦ ω^2) ((ω * a * b)^2)` via
`ODE.isErmakovSol_ermakovSuperposition_of_pos_of_wronskian`. -/
theorem isErmakovSol_periodicErmakovPinneyProfile {ω a b : ℝ}
    (hω : ω ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    (∀ σ : ℝ, 0 < periodicErmakovPinneyProfile ω a b σ) ∧
    ODE.IsErmakovSol (fun _ ↦ ω ^ 2) ((ω * a * b) ^ 2) (periodicErmakovPinneyProfile ω a b) := by
  let u₁ : ℝ → ℝ := fun s ↦ Real.cos (ω * s)
  let u₂ : ℝ → ℝ := fun s ↦ Real.sin (ω * s)
  have hcos_d : deriv u₁ 0 = 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
    have h := (Real.hasDerivAt_cos (ω * (0 : ℝ))).comp (0 : ℝ) hlin
    simpa [u₁, Function.comp_def] using h.deriv
  have hsin_d : deriv u₂ 0 = ω := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
    have h := (Real.hasDerivAt_sin (ω * (0 : ℝ))).comp (0 : ℝ) hlin
    simpa [u₂, Function.comp_def] using h.deriv
  have hW : u₁ 0 * deriv u₂ 0 - deriv u₁ 0 * u₂ 0 = ω := by
    dsimp only [u₁, u₂]; rw [hcos_d, hsin_d]; simp
  have hdet : a ^ 2 * b ^ 2 - 0 ^ 2 =
      (ω * a * b) ^ 2 / (u₁ 0 * deriv u₂ 0 - deriv u₁ 0 * u₂ 0) ^ 2 := by
    rw [hW]; field_simp [hω]; ring
  have hsol := ODE.isErmakovSol_ermakovSuperposition_of_pos_of_wronskian
    (isHillLinearSol_cos_mul ω) (isHillLinearSol_sin_mul ω)
    (sq_pos_of_pos ha) (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hω ha.ne') hb.ne'))
    (by rw [hW]; exact hω) hdet
  have hR_eq : ODE.ermakovSuperposition (a ^ 2) 0 (b ^ 2) u₁ u₂ =
      periodicErmakovPinneyProfile ω a b :=
    funext fun s ↦ by
      simp [ODE.ermakovSuperposition_apply, ODE.ermakovQuadForm_apply, u₁, u₂]
  rw [hR_eq] at hsol
  have hpos : ∀ σ : ℝ, 0 < periodicErmakovPinneyProfile ω a b σ := fun σ ↦ by
    rw [← hR_eq]
    exact ODE.ermakovSuperposition_pos (sq_pos_of_pos ha)
      (by simpa using mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb))
      (by dsimp only [u₁, u₂]; by_contra! h; have := Real.cos_sq_add_sin_sq (ω * σ)
          rw [h.1, h.2] at this; norm_num at this)
  exact ⟨hpos, hsol⟩

/-- Pointwise consequence of `isErmakovSol_periodicErmakovPinneyProfile`: positivity and
autonomous Ermakov–Pinney equation `R'' + ω^2 R - (ω a b)^2 / R^3 = 0`. -/
theorem ermakovPinney_periodicProfile {ω a b : ℝ} (hω : ω ≠ 0) (ha : 0 < a) (hb : 0 < b) (σ : ℝ) :
    0 < periodicErmakovPinneyProfile ω a b σ ∧
    deriv (deriv (periodicErmakovPinneyProfile ω a b)) σ +
      ω ^ 2 * periodicErmakovPinneyProfile ω a b σ -
      (ω * a * b) ^ 2 / (periodicErmakovPinneyProfile ω a b σ) ^ 3 = 0 := by
  obtain ⟨hpos, hsol⟩ := isErmakovSol_periodicErmakovPinneyProfile hω ha hb
  have hdiv := (ODE.isErmakovSol_iff_div_pow_three.mp hsol) σ
  exact ⟨hpos σ, sub_eq_zero.mpr hdiv.2.2.2⟩

/-- Explicit global invariant evaluation for `periodicErmakovPinneyProfile` paired with `cos(ω σ)`:
`ermakovLewisInvariant ((ω a b)^2) R R' (cos(ω σ)) (deriv (cos ∘ (ω * ·)) σ) = (ω b)^2 / 2`. -/
theorem ermakovLewisInvariant_periodicErmakovPinneyProfile_eq {ω a b : ℝ}
    (hω : ω ≠ 0) (ha : 0 < a) (hb : 0 < b) (σ : ℝ) :
    let R := periodicErmakovPinneyProfile ω a b
    let y : ℝ → ℝ := fun s ↦ Real.cos (ω * s)
    ermakovLewisInvariant ((ω * a * b) ^ 2) (R σ) (deriv R σ) (y σ) (deriv y σ) =
      (ω * b) ^ 2 / 2 := by
  intro R y
  have hcons := ermakovLewisInvariant_eq_of_isErmakovSolOn Set.ordConnected_univ
    ((isHillLinearSol_cos_mul ω).isHillLinearSolOn Set.univ)
    ((isErmakovSol_periodicErmakovPinneyProfile hω ha hb).2.isErmakovSolOn Set.univ)
    (Set.mem_univ σ) (Set.mem_univ 0)
  rw [hcons]
  have hy0 : y 0 = 1 := by simp [y]
  have hy'0 : deriv y 0 = 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω
    have h := (Real.hasDerivAt_cos (ω * (0 : ℝ))).comp (0 : ℝ) hlin
    simpa [y, Function.comp_def] using h.deriv
  have hR0 : R 0 = a := by
    simp [R, Real.sqrt_sq ha.le]
  have hR'0 : deriv R 0 = 0 := by
    have hQpos : 0 < ODE.ermakovQuadForm (a ^ 2) 0 (b ^ 2)
        (fun s ↦ Real.cos (ω * s)) (fun s ↦ Real.sin (ω * s)) 0 := by
      simp [ODE.ermakovQuadForm_apply, sq_pos_of_pos ha]
    have hder := ODE.deriv_ermakovSuperposition
      ((isHillLinearSol_cos_mul ω 0).1) ((isHillLinearSol_sin_mul ω 0).1) hQpos
    have hReq : ODE.ermakovSuperposition (a ^ 2) 0 (b ^ 2)
        (fun s ↦ Real.cos (ω * s)) (fun s ↦ Real.sin (ω * s)) = R :=
      funext fun s ↦ by
        simp [ODE.ermakovSuperposition_apply, ODE.ermakovQuadForm_apply, R]
    dsimp only [y] at hy'0
    rw [hReq, hy'0] at hder
    simp only [mul_zero, Real.sin_zero, zero_mul, add_zero, zero_div] at hder
    exact hder
  dsimp only [R, y] at hy0 hy'0 hR0 hR'0 ⊢
  rw [ermakovLewisInvariant_apply, hy0, hy'0, hR0, hR'0]
  field_simp [ha.ne']; ring

end

end Papers.arxiv_2109_02060
