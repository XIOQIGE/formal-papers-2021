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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Definitions and PDE Carriers for KdV-Type and Gardner Equations

This file formalizes the dimensionless physical parameters, wave-inversion and moving-frame
transformations, differential residuals, and classical solution predicates for the nonlinear
shallow-water wave equations studied in Anna Karczewska and Piotr Rozmej, *"Inverted solutions of
KdV-type and Gardner equations"* (`arXiv:2107.14237v1`):

1. Korteweg-de Vries (KdV) equation in fixed and moving frames (``, ``).
2. Dimensionless shallow-water parameters $\alpha = A / H$, $\beta = (H / L)^2$ (``),
   Bond number $\tau = T / (\varrho g H^2)$, and uneven-bottom parameter $\delta = a_h / H$.
3. Extended KdV equation (KdV2) (``).
4. Fifth-order KdV equation with surface tension (``).
5. Gardner equation (``).
6. Generalized KdV, KdV2, fifth-order KdV, and Gardner equations over an uneven bottom
   (``).

## Main declarations

- `Papers.arxiv_2107_14237.alphaParam`, `Papers.arxiv_2107_14237.betaParam`,
  `Papers.arxiv_2107_14237.bondNumber`, `Papers.arxiv_2107_14237.deltaParam`
- `Papers.arxiv_2107_14237.invertWave`, `Papers.arxiv_2107_14237.toMovingFrame`,
  `Papers.arxiv_2107_14237.fromMovingFrame`, `Papers.arxiv_2107_14237.movingFrameEquiv`
- `Papers.arxiv_2107_14237.kdvResidual`, `Papers.arxiv_2107_14237.IsKdVSolution`,
  `Papers.arxiv_2107_14237.kdvMovingResidual`, `Papers.arxiv_2107_14237.IsKdVMovingSolution`
- `Papers.arxiv_2107_14237.kdv2Residual`, `Papers.arxiv_2107_14237.IsKdV2Solution`,
  `Papers.arxiv_2107_14237.kdv2MovingResidual`, `Papers.arxiv_2107_14237.IsKdV2MovingSolution`
- `Papers.arxiv_2107_14237.fifthOrderKdVResidual`,
  `Papers.arxiv_2107_14237.IsFifthOrderKdVSolution`,
  `Papers.arxiv_2107_14237.fifthOrderKdVMovingResidual`,
  `Papers.arxiv_2107_14237.IsFifthOrderKdVMovingSolution`
- `Papers.arxiv_2107_14237.gardnerResidual`, `Papers.arxiv_2107_14237.IsGardnerSolution`,
  `Papers.arxiv_2107_14237.gardnerMovingResidual`,
  `Papers.arxiv_2107_14237.IsGardnerMovingSolution`
- `Papers.arxiv_2107_14237.unevenBottomTerm`, `Papers.arxiv_2107_14237.IsAdmissibleBottom`,
  `Papers.arxiv_2107_14237.unevenKdVResidual`, `Papers.arxiv_2107_14237.IsUnevenKdVSolution`,
  `Papers.arxiv_2107_14237.unevenKdV2Residual`, `Papers.arxiv_2107_14237.IsUnevenKdV2Solution`,
  `Papers.arxiv_2107_14237.unevenFifthOrderKdVResidual`,
  `Papers.arxiv_2107_14237.IsUnevenFifthOrderKdVSolution`,
  `Papers.arxiv_2107_14237.unevenGardnerResidual`,
  `Papers.arxiv_2107_14237.IsUnevenGardnerSolution`

## Source correspondence

- `` (`main.tex:58-60`): `kdvResidual`, `IsKdVSolution`
- `` (`main.tex:62-64`): `alphaParam`, `betaParam`, `alphaParam_neg_amp`
- `` (`main.tex:89-91`): `toMovingFrame`, `fromMovingFrame`, `kdvMovingResidual`,
  `IsKdVMovingSolution`
- `` (`main.tex:154-158`): `kdv2Residual`, `IsKdV2Solution`
- `main.tex:180`: `bondNumber`, `bondNumber_pos`
- `` (`main.tex:183-186`): `fifthOrderKdVResidual`, `IsFifthOrderKdVSolution`
- `` (`main.tex:197-199`): `gardnerResidual`, `IsGardnerSolution`
- `main.tex:206`: `gardnerBetaPrime`
- `main.tex:220-222`: `deltaParam`, `IsAdmissibleBottom`
- `` (`main.tex:223-226`): `unevenBottomTerm`, `unevenKdVResidual`,
  `unevenKdV2Residual`, `unevenFifthOrderKdVResidual`, `unevenGardnerResidual`

## Source notes

None in this module; see `Papers/arxiv_2107_14237/README.md` (`## Formalization Notes`) and
`KdVSolutions.lean` for the typographical notes on `` and `main.tex:145`.
-/

public section

namespace Papers.arxiv_2107_14237

/-! ### Dimensionless physical parameters -/

/-- The dimensionless amplitude-to-depth parameter $\alpha = A / H$, where $A$ is the wave
amplitude and $H$ is the basin depth (``, `main.tex:63`). -/
noncomputable def alphaParam (A H : ℝ) : ℝ := A / H

theorem alphaParam_def (A H : ℝ) : alphaParam A H = A / H := by rfl

@[simp]
theorem alphaParam_zero_left (H : ℝ) : alphaParam 0 H = 0 := by
  simp [alphaParam]

/-- Reversing the sign of the wave amplitude $A \mapsto -A$ reverses the sign of the dimensionless
parameter $\alpha = A / H$ (`main.tex:63, 97`). -/
@[simp]
theorem alphaParam_neg_amp (A H : ℝ) : alphaParam (-A) H = -alphaParam A H := by
  simp [alphaParam, neg_div]

/-- For positive basin depth $H > 0$, $\alpha = A / H$ has the same sign as the amplitude $A$. -/
theorem alphaParam_pos_iff {A H : ℝ} (hH : 0 < H) : 0 < alphaParam A H ↔ 0 < A :=
  div_pos_iff_of_pos_right hH

/-- For positive basin depth $H > 0$, $\alpha = A / H < 0$ if and only if $A < 0$. -/
theorem alphaParam_neg_iff {A H : ℝ} (hH : 0 < H) : alphaParam A H < 0 ↔ A < 0 := by
  rw [alphaParam_def, div_neg_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ h2.1), fun hA ↦ Or.inr ⟨hA, hH⟩⟩

/-- The dimensionless depth-to-wavelength dispersion parameter $\beta = (H / L)^2$, where $H$ is
the basin depth and $L$ is the wavelength (``, `main.tex:63`). -/
noncomputable def betaParam (H L : ℝ) : ℝ := (H / L) ^ 2

theorem betaParam_def (H L : ℝ) : betaParam H L = (H / L) ^ 2 := by rfl

/-- The parameter $\beta = (H / L)^2$ is always nonnegative. -/
theorem betaParam_nonneg (H L : ℝ) : 0 ≤ betaParam H L :=
  sq_nonneg (H / L)

/-- For nonzero basin depth $H$ and wavelength $L$, $\beta = (H / L)^2 > 0$. -/
theorem betaParam_pos {H L : ℝ} (hH : H ≠ 0) (hL : L ≠ 0) : 0 < betaParam H L :=
  sq_pos_of_ne_zero (div_ne_zero hH hL)

/-- The Bond number $\tau = T / (\varrho g H^2)$, measuring surface tension effects relative to
gravity (`main.tex:180`). -/
noncomputable def bondNumber (T ρ g H : ℝ) : ℝ := T / (ρ * g * H ^ 2)

theorem bondNumber_def (T ρ g H : ℝ) : bondNumber T ρ g H = T / (ρ * g * H ^ 2) := by rfl

/-- For positive surface tension coefficient $T > 0$, fluid density $\varrho > 0$, gravitational
acceleration $g > 0$, and nonzero depth $H \neq 0$, the Bond number $\tau$ is strictly positive
(`main.tex:180`). -/
theorem bondNumber_pos {T ρ g H : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (hg : 0 < g) (hH : H ≠ 0) :
    0 < bondNumber T ρ g H :=
  div_pos hT (mul_pos (mul_pos hρ hg) (sq_pos_of_ne_zero hH))

/-- The modified third-order dispersion coefficient $\beta' = \frac{1 - 3\tau}{6}\beta$ appearing in
the fifth-order KdV and Gardner equations (`main.tex:184, 198, 206`). -/
noncomputable def gardnerBetaPrime (β τ : ℝ) : ℝ := ((1 - 3 * τ) / 6) * β

theorem gardnerBetaPrime_def (β τ : ℝ) : gardnerBetaPrime β τ = ((1 - 3 * τ) / 6) * β := by rfl

@[simp]
theorem gardnerBetaPrime_zero_bond (β : ℝ) : gardnerBetaPrime β 0 = (1 / 6) * β := by
  unfold gardnerBetaPrime; ring

/-- The fifth-order dispersion coefficient $\beta^2 \frac{19 - 30\tau - 45\tau^2}{360}$ appearing
in the fifth-order KdV equation (``, `main.tex:184`). -/
noncomputable def fifthOrderDispersionCoeff (β τ : ℝ) : ℝ :=
  β ^ 2 * ((19 - 30 * τ - 45 * τ ^ 2) / 360)

theorem fifthOrderDispersionCoeff_def (β τ : ℝ) :
    fifthOrderDispersionCoeff β τ = β ^ 2 * ((19 - 30 * τ - 45 * τ ^ 2) / 360) := by rfl

@[simp]
theorem fifthOrderDispersionCoeff_zero_bond (β : ℝ) :
    fifthOrderDispersionCoeff β 0 = (19 / 360) * β ^ 2 := by
  unfold fifthOrderDispersionCoeff; ring

/-- The dimensionless uneven-bottom amplitude parameter $\delta = a_h / H$, where $a_h$ is the
amplitude of the bottom profile and $H$ is the mean basin depth (`main.tex:220`). -/
noncomputable def deltaParam (a_h H : ℝ) : ℝ := a_h / H

theorem deltaParam_def (a_h H : ℝ) : deltaParam a_h H = a_h / H := by rfl

/-! ### Wave inversion and reference-frame transformations -/

/-- Wave inversion $u \mapsto u' = -u$, mapping an elevation wave $u(x, t)$ to the inverted
depression wave $-u(x, t)$ (`main.tex:43, 97, 167, 228`). -/
def invertWave (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun x t ↦ -u x t

theorem invertWave_def (u : ℝ → ℝ → ℝ) : invertWave u = fun x t ↦ -u x t := by rfl

@[simp]
theorem invertWave_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) : invertWave u x t = -u x t := by rfl

@[simp]
theorem invertWave_invertWave (u : ℝ → ℝ → ℝ) : invertWave (invertWave u) = u := by
  ext x t; simp [invertWave]

theorem invertWave_involutive : Function.Involutive invertWave :=
  invertWave_invertWave

/-- Transformation of a wave profile $u(x, t)$ from the fixed reference frame to the moving
reference frame $(\hat{x}, \hat{t}) = (x - t, t)$, so that $\hat{u}(\hat{x}, \hat{t}) =
u(\hat{x} + \hat{t}, \hat{t})$ (`main.tex:89-91`). -/
def toMovingFrame (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun xHat tHat ↦ u (xHat + tHat) tHat

theorem toMovingFrame_def (u : ℝ → ℝ → ℝ) :
    toMovingFrame u = fun xHat tHat ↦ u (xHat + tHat) tHat := by rfl

@[simp]
theorem toMovingFrame_apply (u : ℝ → ℝ → ℝ) (xHat tHat : ℝ) :
    toMovingFrame u xHat tHat = u (xHat + tHat) tHat := by rfl

/-- Transformation of a moving-frame wave profile $\hat{u}(\hat{x}, \hat{t})$ back to the fixed
reference frame via $\hat{x} = x - t$, $\hat{t} = t$, giving $u(x, t) = \hat{u}(x - t, t)$
(`main.tex:89-91`). -/
def fromMovingFrame (uHat : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun x t ↦ uHat (x - t) t

theorem fromMovingFrame_def (uHat : ℝ → ℝ → ℝ) :
    fromMovingFrame uHat = fun x t ↦ uHat (x - t) t := by rfl

@[simp]
theorem fromMovingFrame_apply (uHat : ℝ → ℝ → ℝ) (x t : ℝ) :
    fromMovingFrame uHat x t = uHat (x - t) t := by rfl

@[simp]
theorem toMovingFrame_fromMovingFrame (uHat : ℝ → ℝ → ℝ) :
    toMovingFrame (fromMovingFrame uHat) = uHat := by
  ext x t; simp [toMovingFrame, fromMovingFrame]

@[simp]
theorem fromMovingFrame_toMovingFrame (u : ℝ → ℝ → ℝ) :
    fromMovingFrame (toMovingFrame u) = u := by
  ext x t; simp [toMovingFrame, fromMovingFrame]

/-- The bundled equivalence between wave profiles in the fixed reference frame and in the reference
frame moving at unit speed $\hat{x} = x - t$, $\hat{t} = t$ (`main.tex:89-91`). -/
def movingFrameEquiv : (ℝ → ℝ → ℝ) ≃ (ℝ → ℝ → ℝ) where
  toFun := toMovingFrame
  invFun := fromMovingFrame
  left_inv := fromMovingFrame_toMovingFrame
  right_inv := toMovingFrame_fromMovingFrame

@[simp]
theorem movingFrameEquiv_apply (u : ℝ → ℝ → ℝ) : movingFrameEquiv u = toMovingFrame u := by rfl

@[simp]
theorem movingFrameEquiv_symm_apply (uHat : ℝ → ℝ → ℝ) :
    movingFrameEquiv.symm uHat = fromMovingFrame uHat := by rfl

@[simp]
theorem toMovingFrame_invertWave (u : ℝ → ℝ → ℝ) :
    toMovingFrame (invertWave u) = invertWave (toMovingFrame u) := by rfl

@[simp]
theorem fromMovingFrame_invertWave (uHat : ℝ → ℝ → ℝ) :
    fromMovingFrame (invertWave uHat) = invertWave (fromMovingFrame uHat) := by rfl

/-! ### Partial derivative operators and behaviour under wave inversion -/

/-- The partial time derivative $u_t(x, t) = \partial_t u(x, t)$. -/
noncomputable def timeDeriv (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t

theorem timeDeriv_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv u x t = deriv (fun s ↦ u x s) t := by rfl

/-- The first partial spatial derivative $u_x(x, t) = \partial_x u(x, t)$. -/
noncomputable def spaceDeriv (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ u y t) x

theorem spaceDeriv_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceDeriv u x t = deriv (fun y ↦ u y t) x := by rfl

/-- The $n$-th partial spatial derivative $\partial_x^n u(x, t)$ (`u_{xx}`, `u_{xxx}`). -/
noncomputable def spaceIteratedDeriv (n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv n (fun y ↦ u y t) x

theorem spaceIteratedDeriv_def (n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceIteratedDeriv n u x t = iteratedDeriv n (fun y ↦ u y t) x := by rfl

@[simp]
theorem spaceIteratedDeriv_zero (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceIteratedDeriv 0 u x t = u x t := by
  simp [spaceIteratedDeriv]

@[simp]
theorem spaceIteratedDeriv_one (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceIteratedDeriv 1 u x t = spaceDeriv u x t := by
  simp [spaceIteratedDeriv, spaceDeriv]

@[simp]
theorem timeDeriv_invertWave (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    timeDeriv (invertWave u) x t = -timeDeriv u x t := by
  change deriv (fun s ↦ -(u x s)) t = -deriv (fun s ↦ u x s) t
  exact deriv.neg

@[simp]
theorem spaceDeriv_invertWave (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceDeriv (invertWave u) x t = -spaceDeriv u x t := by
  change deriv (fun y ↦ -(u y t)) x = -deriv (fun y ↦ u y t) x
  exact deriv.neg

@[simp]
theorem spaceIteratedDeriv_invertWave (n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceIteratedDeriv n (invertWave u) x t = -spaceIteratedDeriv n u x t := by
  change iteratedDeriv n (fun y ↦ -(u y t)) x = -iteratedDeriv n (fun y ↦ u y t) x
  exact iteratedDeriv_neg n (fun y ↦ u y t) x

/-! ### Korteweg-de Vries (KdV) equation in fixed and moving frames -/

/-- The differential residual of the Korteweg-de Vries (KdV) equation in the fixed reference frame:
$$u_t + u_x + \frac{3}{2}\alpha u u_x + \frac{1}{6}\beta u_{xxx}$$
(``, `main.tex:59`). -/
noncomputable def kdvResidual (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t + spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
    (1 / 6) * β * spaceIteratedDeriv 3 u x t

theorem kdvResidual_def (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvResidual α β u x t =
      timeDeriv u x t + spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
        (1 / 6) * β * spaceIteratedDeriv 3 u x t := by rfl

/-- A function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a classical solution of the
fixed-frame KdV equation (``, `main.tex:59`) with parameters $(\alpha, \beta)$ if it is
differentiable in time $t$, $C^3$ in space $x$, and satisfies `kdvResidual α β u x t = 0` for all
$x, t \in \mathbb{R}$. -/
def IsKdVSolution (α β : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, kdvResidual α β u x t = 0

theorem isKdVSolution_def (α β : ℝ) (u : ℝ → ℝ → ℝ) :
    IsKdVSolution α β u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, kdvResidual α β u x t = 0) := by rfl

@[simp]
theorem isKdVSolution_iff {α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdVSolution α β u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, kdvResidual α β u x t = 0 := by rfl

/-- The differential residual of the KdV equation in the moving reference frame
$(\hat{x}, \hat{t}) = (x - t, t)$:
$$u_t + \frac{3}{2}\alpha u u_x + \frac{1}{6}\beta u_{xxx}$$
(``, `main.tex:90`). -/
noncomputable def kdvMovingResidual (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
    (1 / 6) * β * spaceIteratedDeriv 3 u x t

theorem kdvMovingResidual_def (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdvMovingResidual α β u x t =
      timeDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
        (1 / 6) * β * spaceIteratedDeriv 3 u x t := by rfl

/-- Classical solution predicate for the moving-frame KdV equation
(``, `main.tex:90`). -/
def IsKdVMovingSolution (α β : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, kdvMovingResidual α β u x t = 0

theorem isKdVMovingSolution_def (α β : ℝ) (u : ℝ → ℝ → ℝ) :
    IsKdVMovingSolution α β u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, kdvMovingResidual α β u x t = 0) := by rfl

@[simp]
theorem isKdVMovingSolution_iff {α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdVMovingSolution α β u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, kdvMovingResidual α β u x t = 0 := by rfl

/-! ### Extended KdV equation (KdV2) in fixed and moving frames -/

/-- The differential residual of the extended KdV equation (KdV2) in the fixed reference frame:
$$u_t + u_x + \frac{3}{2}\alpha u u_x + \frac{1}{6}\beta u_{xxx} - \frac{3}{8}\alpha^2 u^2 u_x
  + \alpha\beta\left(\frac{23}{24} u_x u_{xx} + \frac{5}{12} u u_{xxx}\right)
  + \frac{19}{360}\beta^2 u_{xxxxx}$$
(``, `main.tex:154-158`). -/
noncomputable def kdv2Residual (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t + spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
    (1 / 6) * β * spaceIteratedDeriv 3 u x t -
    (3 / 8) * α ^ 2 * (u x t) ^ 2 * spaceDeriv u x t +
    α * β * ((23 / 24) * spaceDeriv u x t * spaceIteratedDeriv 2 u x t +
      (5 / 12) * u x t * spaceIteratedDeriv 3 u x t) +
    (19 / 360) * β ^ 2 * spaceIteratedDeriv 5 u x t

theorem kdv2Residual_def (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdv2Residual α β u x t =
      timeDeriv u x t + spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
        (1 / 6) * β * spaceIteratedDeriv 3 u x t -
        (3 / 8) * α ^ 2 * (u x t) ^ 2 * spaceDeriv u x t +
        α * β * ((23 / 24) * spaceDeriv u x t * spaceIteratedDeriv 2 u x t +
          (5 / 12) * u x t * spaceIteratedDeriv 3 u x t) +
        (19 / 360) * β ^ 2 * spaceIteratedDeriv 5 u x t := by rfl

/-- Classical solution predicate for the fixed-frame extended KdV equation (KdV2)
(``, `main.tex:154-158`). -/
def IsKdV2Solution (α β : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, kdv2Residual α β u x t = 0

theorem isKdV2Solution_def (α β : ℝ) (u : ℝ → ℝ → ℝ) :
    IsKdV2Solution α β u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, kdv2Residual α β u x t = 0) := by rfl

@[simp]
theorem isKdV2Solution_iff {α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdV2Solution α β u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, kdv2Residual α β u x t = 0 := by rfl

/-- The differential residual of the extended KdV equation (KdV2) in the moving reference frame
$\hat{x} = x - t$, $\hat{t} = t$ (`main.tex:91, 176`). -/
noncomputable def kdv2MovingResidual (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
    (1 / 6) * β * spaceIteratedDeriv 3 u x t -
    (3 / 8) * α ^ 2 * (u x t) ^ 2 * spaceDeriv u x t +
    α * β * ((23 / 24) * spaceDeriv u x t * spaceIteratedDeriv 2 u x t +
      (5 / 12) * u x t * spaceIteratedDeriv 3 u x t) +
    (19 / 360) * β ^ 2 * spaceIteratedDeriv 5 u x t

theorem kdv2MovingResidual_def (α β : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    kdv2MovingResidual α β u x t =
      timeDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
        (1 / 6) * β * spaceIteratedDeriv 3 u x t -
        (3 / 8) * α ^ 2 * (u x t) ^ 2 * spaceDeriv u x t +
        α * β * ((23 / 24) * spaceDeriv u x t * spaceIteratedDeriv 2 u x t +
          (5 / 12) * u x t * spaceIteratedDeriv 3 u x t) +
        (19 / 360) * β ^ 2 * spaceIteratedDeriv 5 u x t := by rfl

/-- Classical solution predicate for the moving-frame extended KdV equation (KdV2)
(`main.tex:91, 176`). -/
def IsKdV2MovingSolution (α β : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, kdv2MovingResidual α β u x t = 0

theorem isKdV2MovingSolution_def (α β : ℝ) (u : ℝ → ℝ → ℝ) :
    IsKdV2MovingSolution α β u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, kdv2MovingResidual α β u x t = 0) := by rfl

@[simp]
theorem isKdV2MovingSolution_iff {α β : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdV2MovingSolution α β u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, kdv2MovingResidual α β u x t = 0 := by rfl

/-! ### Fifth-order KdV equation in fixed and moving frames -/

/-- The differential residual of the fifth-order KdV equation in the fixed reference frame:
$$u_t + u_x + \frac{3}{2}\alpha u u_x + \beta\frac{1 - 3\tau}{6} u_{xxx}
  + \beta^2\frac{19 - 30\tau - 45\tau^2}{360} u_{xxxxx}$$
(``, `main.tex:183-186`). -/
noncomputable def fifthOrderKdVResidual (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t + spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
    β * ((1 - 3 * τ) / 6) * spaceIteratedDeriv 3 u x t +
    β ^ 2 * ((19 - 30 * τ - 45 * τ ^ 2) / 360) * spaceIteratedDeriv 5 u x t

theorem fifthOrderKdVResidual_def (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    fifthOrderKdVResidual α β τ u x t =
      timeDeriv u x t + spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
        β * ((1 - 3 * τ) / 6) * spaceIteratedDeriv 3 u x t +
        β ^ 2 * ((19 - 30 * τ - 45 * τ ^ 2) / 360) * spaceIteratedDeriv 5 u x t := by rfl

/-- Classical solution predicate for the fixed-frame fifth-order KdV equation
(``, `main.tex:183-186`). -/
def IsFifthOrderKdVSolution (α β τ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, fifthOrderKdVResidual α β τ u x t = 0

theorem isFifthOrderKdVSolution_def (α β τ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsFifthOrderKdVSolution α β τ u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, fifthOrderKdVResidual α β τ u x t = 0) := by rfl

@[simp]
theorem isFifthOrderKdVSolution_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsFifthOrderKdVSolution α β τ u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, fifthOrderKdVResidual α β τ u x t = 0 := by rfl

/-- The differential residual of the fifth-order KdV equation in the moving reference frame
$\hat{x} = x - t$, $\hat{t} = t$ (`main.tex:91`). -/
noncomputable def fifthOrderKdVMovingResidual (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
    β * ((1 - 3 * τ) / 6) * spaceIteratedDeriv 3 u x t +
    β ^ 2 * ((19 - 30 * τ - 45 * τ ^ 2) / 360) * spaceIteratedDeriv 5 u x t

theorem fifthOrderKdVMovingResidual_def (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    fifthOrderKdVMovingResidual α β τ u x t =
      timeDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t +
        β * ((1 - 3 * τ) / 6) * spaceIteratedDeriv 3 u x t +
        β ^ 2 * ((19 - 30 * τ - 45 * τ ^ 2) / 360) * spaceIteratedDeriv 5 u x t := by rfl

/-- Classical solution predicate for the moving-frame fifth-order KdV equation (`main.tex:91`). -/
def IsFifthOrderKdVMovingSolution (α β τ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, fifthOrderKdVMovingResidual α β τ u x t = 0

theorem isFifthOrderKdVMovingSolution_def (α β τ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsFifthOrderKdVMovingSolution α β τ u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, fifthOrderKdVMovingResidual α β τ u x t = 0) := by rfl

@[simp]
theorem isFifthOrderKdVMovingSolution_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsFifthOrderKdVMovingSolution α β τ u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, fifthOrderKdVMovingResidual α β τ u x t = 0 := by rfl

/-! ### Gardner equation in fixed and moving frames -/

/-- The differential residual of the Gardner equation in the fixed reference frame:
$$u_t + u_x + \frac{3}{2}\alpha u u_x - \frac{3}{8}\alpha^2 u^2 u_x
  + \frac{1 - 3\tau}{6}\beta u_{xxx}$$
(``, `main.tex:197-199`). -/
noncomputable def gardnerResidual (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t + spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t -
    (3 / 8) * α ^ 2 * (u x t) ^ 2 * spaceDeriv u x t +
    ((1 - 3 * τ) / 6) * β * spaceIteratedDeriv 3 u x t

theorem gardnerResidual_def (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    gardnerResidual α β τ u x t =
      timeDeriv u x t + spaceDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t -
        (3 / 8) * α ^ 2 * (u x t) ^ 2 * spaceDeriv u x t +
        ((1 - 3 * τ) / 6) * β * spaceIteratedDeriv 3 u x t := by rfl

/-- Classical solution predicate for the fixed-frame Gardner equation
(``, `main.tex:197-199`). -/
def IsGardnerSolution (α β τ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, gardnerResidual α β τ u x t = 0

theorem isGardnerSolution_def (α β τ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsGardnerSolution α β τ u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, gardnerResidual α β τ u x t = 0) := by rfl

@[simp]
theorem isGardnerSolution_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsGardnerSolution α β τ u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, gardnerResidual α β τ u x t = 0 := by rfl

/-- The differential residual of the Gardner equation in the moving reference frame
$\hat{x} = x - t$, $\hat{t} = t$ (`main.tex:91`). -/
noncomputable def gardnerMovingResidual (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  timeDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t -
    (3 / 8) * α ^ 2 * (u x t) ^ 2 * spaceDeriv u x t +
    ((1 - 3 * τ) / 6) * β * spaceIteratedDeriv 3 u x t

theorem gardnerMovingResidual_def (α β τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    gardnerMovingResidual α β τ u x t =
      timeDeriv u x t + (3 / 2) * α * u x t * spaceDeriv u x t -
        (3 / 8) * α ^ 2 * (u x t) ^ 2 * spaceDeriv u x t +
        ((1 - 3 * τ) / 6) * β * spaceIteratedDeriv 3 u x t := by rfl

/-- Classical solution predicate for the moving-frame Gardner equation (`main.tex:91`). -/
def IsGardnerMovingSolution (α β τ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, gardnerMovingResidual α β τ u x t = 0

theorem isGardnerMovingSolution_def (α β τ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsGardnerMovingSolution α β τ u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, gardnerMovingResidual α β τ u x t = 0) := by rfl

@[simp]
theorem isGardnerMovingSolution_iff {α β τ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsGardnerMovingSolution α β τ u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, gardnerMovingResidual α β τ u x t = 0 := by rfl

/-! ### Uneven-bottom generalizations (``, Section 2) -/

/-- Admissibility condition on the basin bottom profile $h : \mathbb{R} \to \mathbb{R}$ for reducing
the Boussinesq system to a single wave equation: $h$ is continuous, bounded on $S$, twice
differentiable at every point of $S$, and satisfies $h_{xx} = 0$ on $S$ (`main.tex:220-222`). -/
def IsAdmissibleBottom (h : ℝ → ℝ) (S : Set ℝ) : Prop :=
  Continuous h ∧ Bornology.IsBounded (h '' S) ∧
    ∀ x ∈ S, DifferentiableAt ℝ h x ∧ DifferentiableAt ℝ (deriv h) x ∧ iteratedDeriv 2 h x = 0

theorem isAdmissibleBottom_def (h : ℝ → ℝ) (S : Set ℝ) :
    IsAdmissibleBottom h S =
      (Continuous h ∧ Bornology.IsBounded (h '' S) ∧
        ∀ x ∈ S,
          DifferentiableAt ℝ h x ∧ DifferentiableAt ℝ (deriv h) x ∧ iteratedDeriv 2 h x = 0) := by
  rfl

@[simp]
theorem isAdmissibleBottom_iff {h : ℝ → ℝ} {S : Set ℝ} :
    IsAdmissibleBottom h S ↔
      Continuous h ∧ Bornology.IsBounded (h '' S) ∧
        ∀ x ∈ S,
          DifferentiableAt ℝ h x ∧ DifferentiableAt ℝ (deriv h) x ∧ iteratedDeriv 2 h x = 0 := by
  rfl

/-- The universal uneven-bottom topographic coupling term
$$-\frac{1}{4}\delta (2 h(x) u_x(x, t) + h_x(x) u(x, t))$$
appearing in `` (`main.tex:224`). -/
noncomputable def unevenBottomTerm (δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -(1 / 4) * δ * (2 * h x * spaceDeriv u x t + deriv h x * u x t)

theorem unevenBottomTerm_def (δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    unevenBottomTerm δ h u x t =
      -(1 / 4) * δ * (2 * h x * spaceDeriv u x t + deriv h x * u x t) := by rfl

/-- The differential residual of the generalized uneven-bottom KdV equation
`kdvResidual α β u x t + unevenBottomTerm δ h u x t` (``, `main.tex:224-226`). -/
noncomputable def unevenKdVResidual (α β δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  kdvResidual α β u x t + unevenBottomTerm δ h u x t

theorem unevenKdVResidual_def (α β δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    unevenKdVResidual α β δ h u x t = kdvResidual α β u x t + unevenBottomTerm δ h u x t := by rfl

/-- Classical solution predicate for the generalized uneven-bottom KdV equation
(``, `main.tex:224-226`). -/
def IsUnevenKdVSolution (α β δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, unevenKdVResidual α β δ h u x t = 0

theorem isUnevenKdVSolution_def (α β δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsUnevenKdVSolution α β δ h u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, unevenKdVResidual α β δ h u x t = 0) := by rfl

@[simp]
theorem isUnevenKdVSolution_iff {α β δ : ℝ} {h : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsUnevenKdVSolution α β δ h u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, unevenKdVResidual α β δ h u x t = 0 := by rfl

/-- The differential residual of the generalized uneven-bottom extended KdV equation (KdV2)
(``, `main.tex:224-226`). -/
noncomputable def unevenKdV2Residual (α β δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  kdv2Residual α β u x t + unevenBottomTerm δ h u x t

theorem unevenKdV2Residual_def (α β δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    unevenKdV2Residual α β δ h u x t = kdv2Residual α β u x t + unevenBottomTerm δ h u x t := by
  rfl

/-- Classical solution predicate for the generalized uneven-bottom extended KdV equation (KdV2)
(``, `main.tex:224-226`). -/
def IsUnevenKdV2Solution (α β δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, unevenKdV2Residual α β δ h u x t = 0

theorem isUnevenKdV2Solution_def (α β δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsUnevenKdV2Solution α β δ h u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, unevenKdV2Residual α β δ h u x t = 0) := by rfl

@[simp]
theorem isUnevenKdV2Solution_iff {α β δ : ℝ} {h : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsUnevenKdV2Solution α β δ h u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, unevenKdV2Residual α β δ h u x t = 0 := by rfl

/-- The differential residual of the generalized uneven-bottom fifth-order KdV equation
(``, `main.tex:224-226`). -/
noncomputable def unevenFifthOrderKdVResidual (α β τ δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  fifthOrderKdVResidual α β τ u x t + unevenBottomTerm δ h u x t

theorem unevenFifthOrderKdVResidual_def (α β τ δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    unevenFifthOrderKdVResidual α β τ δ h u x t =
      fifthOrderKdVResidual α β τ u x t + unevenBottomTerm δ h u x t := by rfl

/-- Classical solution predicate for the generalized uneven-bottom fifth-order KdV equation
(``, `main.tex:224-226`). -/
def IsUnevenFifthOrderKdVSolution (α β τ δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, unevenFifthOrderKdVResidual α β τ δ h u x t = 0

theorem isUnevenFifthOrderKdVSolution_def (α β τ δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsUnevenFifthOrderKdVSolution α β τ δ h u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, unevenFifthOrderKdVResidual α β τ δ h u x t = 0) := by rfl

@[simp]
theorem isUnevenFifthOrderKdVSolution_iff {α β τ δ : ℝ} {h : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsUnevenFifthOrderKdVSolution α β τ δ h u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 5 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, unevenFifthOrderKdVResidual α β τ δ h u x t = 0 := by rfl

/-- The differential residual of the generalized uneven-bottom Gardner equation
(``, `main.tex:224-226`). -/
noncomputable def unevenGardnerResidual (α β τ δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  gardnerResidual α β τ u x t + unevenBottomTerm δ h u x t

theorem unevenGardnerResidual_def (α β τ δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    unevenGardnerResidual α β τ δ h u x t =
      gardnerResidual α β τ u x t + unevenBottomTerm δ h u x t := by rfl

/-- Classical solution predicate for the generalized uneven-bottom Gardner equation
(``, `main.tex:224-226`). -/
def IsUnevenGardnerSolution (α β τ δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
    ∀ x t : ℝ, unevenGardnerResidual α β τ δ h u x t = 0

theorem isUnevenGardnerSolution_def (α β τ δ : ℝ) (h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsUnevenGardnerSolution α β τ δ h u =
      ((∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, unevenGardnerResidual α β τ δ h u x t = 0) := by rfl

@[simp]
theorem isUnevenGardnerSolution_iff {α β τ δ : ℝ} {h : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsUnevenGardnerSolution α β τ δ h u ↔
      (∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ u x s) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (fun y ↦ u y t)) ∧
        ∀ x t : ℝ, unevenGardnerResidual α β τ δ h u x t = 0 := by rfl

end Papers.arxiv_2107_14237
