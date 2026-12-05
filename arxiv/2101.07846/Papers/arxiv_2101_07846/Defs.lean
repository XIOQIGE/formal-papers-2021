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

public import PaperLib.NumericalAnalysis.TimeIntegration.TwoDerivativeRungeKutta.HermiteBirkhoff
public import TauCeti.Analysis.ODE.Regularity
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.ODE.Gronwall

/-!
# Split ODE Framework, Exact Flow, and Quadrature Operators

Core split initial value problem definitions, Fréchet-derivative temporal accelerations, uniform
grid and smoothness/Lipschitz regularity (``), canonical exact flow via
`TauCeti.flowOfLipschitz`, limiting two-derivative Runge–Kutta methods (``),
and internal two-derivative Hermite–Birkhoff quadrature operators and error bounds from
Schütz–Seal–Zeifang (*Parallel-in-time high-order multiderivative IMEX solvers*,
`arXiv:2101.07846v1`).

## Main declarations

- `SplitODE`, `SplitODE.phi`, `SplitODE.dPhii`, `SplitODE.dPhie`, `SplitODE.dotPhi`,
  `IsSplitODESolution`, `hasDerivWithinAt_comp_phiI`, `hasDerivWithinAt_comp_phiE`,
  `hasDerivAt_deriv_of_isSplitODESolution`: split nonlinear initial value problem
  `w'(t) = Φ_I(w) + Φ_E(w)`, `w(0) = w_0`, and Fréchet-derivative accelerations `\dot Φ_I`,
  `\dot Φ_E`, `w''(t) = \dot Φ(w(t))`.
- `stepSize`, `timeNode`, `IsSmoothLipschitz`, `SplitODE.exactSol`,
  `isSplitODESolution_exactSol`, `eq_exactSol_on_Icc`, `contDiff_dPhii`, `contDiff_dPhie`,
  `contDiff_dotPhi`, `contDiff_exactSol`: uniform temporal grid, Assumption ``
  smoothness/Lipschitz regularity, and unique global smooth flow solution.
- `IsLimitingTDRKStep`, `limitingTDRKUpdate_eq_last`: limiting two-derivative Runge–Kutta stage
  system and globally stiffly accurate update (``).
- `rkQuad`, `rkQuad_comp_eq_quadRule`, `norm_integral_sub_rkQuad_hermiteBirkhoff`,
  `norm_integral_sub_rkQuad_hermiteBirkhoff_last`: two-derivative internal quadrature `\II_l`,
  repaired stage quadrature error bound on `[t₀, t₀ + Δt * T.nodes l]`, and endpoint specialization
  at `l = Fin.last M` (`[t₀, t₀ + Δt]`).

## Source correspondence

- `sec_introduction.tex`:
  - `\eqref{eq:ode}` (`t ∈ (0, T_end)`, `w(0) = w_0`, `\dPhii`, `\dPhie`, `w'' = \dot Φ`):
    `SplitODE`, `SplitODE.phi`, `SplitODE.dPhii`, `SplitODE.dPhie`, `SplitODE.dotPhi`,
    `IsSplitODESolution`, `hasDerivAt_deriv_of_isSplitODESolution`.
- `sec_algorithm.tex`:
  - Grid `Δt = T_end / N`, `t^n = n Δt`: `stepSize`, `timeNode`.
  - Assumption ``: `IsSmoothLipschitz`, `contDiff_exactSol`.
  - Definition `` & equidistant collocation properties (`L44-49`):
    `IsLimitingTDRKStep`, `limitingTDRKUpdate_eq_last`,
    `equidistant_hermiteBirkhoff_properties`.
  - Quadrature `\II_l` & Lemma (`sec_algorithm.tex:121-131`): `rkQuad`,
    `norm_integral_sub_rkQuad_hermiteBirkhoff`,
    `norm_integral_sub_rkQuad_hermiteBirkhoff_last`.

## Formalization Notes

See `Papers/arxiv_2101_07846/Errata.lean` and `README.md#formalization-notes`:
`sec_algorithm.tex:124` writes integral upper bound `t^{n+1}` instead of `t^n + c_l Δt` for
`\II_l`.
-/

public section

open scoped NNReal ContDiff

namespace Papers.arxiv_2101_07846

open NumericalAnalysis

/-! ### Split Nonlinear ODE Initial Value Problem -/

/-- A split autonomous nonlinear ODE initial value problem on a normed space `E`:
`w'(t) = phiI (w t) + phiE (w t)` for `t ∈ (0, tend)`, `w(0) = w0`. -/
@[ext]
structure SplitODE (E : Type*) where
  /-- Stiff (implicitly treated) vector field component `Φ_I`. -/
  phiI : E → E
  /-- Non-stiff (explicitly treated) vector field component `Φ_E`. -/
  phiE : E → E
  /-- Initial state `w₀` at `t = 0`. -/
  w0 : E
  /-- Final integration time `T_end`. -/
  tend : ℝ

section SplitODEAdd
variable {E : Type*} [Add E]

/-- Full split right-hand side `Φ(w) := Φ_I(w) + Φ_E(w)`. -/
def SplitODE.phi (ode : SplitODE E) (w : E) : E := ode.phiI w + ode.phiE w

/-- Definitional unfolding of `SplitODE.phi`. -/
lemma SplitODE.phi_def (ode : SplitODE E) :
    ode.phi = fun w ↦ ode.phiI w + ode.phiE w := by rfl

@[simp, grind =] lemma SplitODE.phi_apply (ode : SplitODE E) (w : E) :
    ode.phi w = ode.phiI w + ode.phiE w := by rfl

end SplitODEAdd

section SplitODEDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Temporal derivative of the stiff flux along the ODE flow:
`\dot Φ_I(w) := Φ_I'(w) Φ(w)`. -/
noncomputable def SplitODE.dPhii (ode : SplitODE E) (w : E) : E :=
  fderiv ℝ ode.phiI w (ode.phi w)

/-- Definitional unfolding of `SplitODE.dPhii`. -/
lemma SplitODE.dPhii_def (ode : SplitODE E) :
    ode.dPhii = fun w ↦ fderiv ℝ ode.phiI w (ode.phi w) := by rfl

@[simp, grind =] lemma SplitODE.dPhii_apply (ode : SplitODE E) (w : E) :
    ode.dPhii w = fderiv ℝ ode.phiI w (ode.phi w) := by rfl

/-- Temporal derivative of the non-stiff flux along the ODE flow:
`\dot Φ_E(w) := Φ_E'(w) Φ(w)`. -/
noncomputable def SplitODE.dPhie (ode : SplitODE E) (w : E) : E :=
  fderiv ℝ ode.phiE w (ode.phi w)

/-- Definitional unfolding of `SplitODE.dPhie`. -/
lemma SplitODE.dPhie_def (ode : SplitODE E) :
    ode.dPhie = fun w ↦ fderiv ℝ ode.phiE w (ode.phi w) := by rfl

@[simp, grind =] lemma SplitODE.dPhie_apply (ode : SplitODE E) (w : E) :
    ode.dPhie w = fderiv ℝ ode.phiE w (ode.phi w) := by rfl

/-- Full second-derivative acceleration `\dot Φ(w) := \dot Φ_I(w) + \dot Φ_E(w)`. -/
noncomputable def SplitODE.dotPhi (ode : SplitODE E) (w : E) : E :=
  ode.dPhii w + ode.dPhie w

/-- Definitional unfolding of `SplitODE.dotPhi`. -/
lemma SplitODE.dotPhi_def (ode : SplitODE E) :
    ode.dotPhi = fun w ↦ ode.dPhii w + ode.dPhie w := by rfl

@[simp, grind =] lemma SplitODE.dotPhi_apply (ode : SplitODE E) (w : E) :
    ode.dotPhi w = ode.dPhii w + ode.dPhie w := by rfl

/-- A trajectory `w : ℝ → E` solves `ode` on `[0, ode.tend]` if it is continuous on
`[0, ode.tend]`, satisfies `w'(t) = ode.phi (w t)` on `(0, ode.tend)`, and starts at
`w 0 = ode.w0`. -/
def IsSplitODESolution (ode : SplitODE E) (w : ℝ → E) : Prop :=
  ContinuousOn w (Set.Icc 0 ode.tend) ∧
    (∀ t ∈ Set.Ioo 0 ode.tend, HasDerivAt w (ode.phi (w t)) t) ∧
    w 0 = ode.w0

/-- Definitional unfolding of `IsSplitODESolution`. -/
lemma isSplitODESolution_def (ode : SplitODE E) (w : ℝ → E) :
    IsSplitODESolution ode w =
      (ContinuousOn w (Set.Icc 0 ode.tend) ∧
        (∀ t ∈ Set.Ioo 0 ode.tend, HasDerivAt w (ode.phi (w t)) t) ∧
        w 0 = ode.w0) := by rfl

@[simp, grind =] lemma isSplitODESolution_iff {ode : SplitODE E} {w : ℝ → E} :
    IsSplitODESolution ode w ↔
      ContinuousOn w (Set.Icc 0 ode.tend) ∧
        (∀ t ∈ Set.Ioo 0 ode.tend, HasDerivAt w (ode.phi (w t)) t) ∧
        w 0 = ode.w0 := by rfl

/-- Chain rule for `Φ_I ∘ w` along any curve satisfying `HasDerivWithinAt w (ode.phi (w t)) s t`. -/
theorem hasDerivWithinAt_comp_phiI (ode : SplitODE E) {w : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hI : DifferentiableAt ℝ ode.phiI (w t))
    (hw : HasDerivWithinAt w (ode.phi (w t)) s t) :
    HasDerivWithinAt (fun τ ↦ ode.phiI (w τ)) (ode.dPhii (w t)) s t :=
  hI.hasFDerivAt.comp_hasDerivWithinAt t hw

/-- Chain rule for `Φ_E ∘ w` along any curve satisfying `HasDerivWithinAt w (ode.phi (w t)) s t`. -/
theorem hasDerivWithinAt_comp_phiE (ode : SplitODE E) {w : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hE : DifferentiableAt ℝ ode.phiE (w t))
    (hw : HasDerivWithinAt w (ode.phi (w t)) s t) :
    HasDerivWithinAt (fun τ ↦ ode.phiE (w τ)) (ode.dPhie (w t)) s t :=
  hE.hasFDerivAt.comp_hasDerivWithinAt t hw

/-- Second derivative identity `w''(t) = ode.dotPhi (w t)` along an open-neighborhood ODE
solution `w` when `Φ_I` and `Φ_E` are differentiable. -/
theorem hasDerivAt_deriv_of_isSplitODESolution (ode : SplitODE E) {w : ℝ → E} {t : ℝ}
    (ht : t ∈ Set.Ioo 0 ode.tend) (hw : ∀ τ ∈ Set.Ioo 0 ode.tend, HasDerivAt w (ode.phi (w τ)) τ)
    (hI : DifferentiableAt ℝ ode.phiI (w t)) (hE : DifferentiableAt ℝ ode.phiE (w t)) :
    HasDerivAt (deriv w) (ode.dotPhi (w t)) t := by
  have hwt := hw t ht
  have hcompI : HasDerivAt (fun τ ↦ ode.phiI (w τ)) (ode.dPhii (w t)) t :=
    hI.hasFDerivAt.comp_hasDerivAt t hwt
  have hcompE : HasDerivAt (fun τ ↦ ode.phiE (w τ)) (ode.dPhie (w t)) t :=
    hE.hasFDerivAt.comp_hasDerivAt t hwt
  have hcomp : HasDerivAt (fun τ ↦ ode.phi (w τ)) (ode.dotPhi (w t)) t := by
    have hadd : HasDerivAt (fun τ ↦ ode.phiI (w τ) + ode.phiE (w τ))
        (ode.dPhii (w t) + ode.dPhie (w t)) t := hcompI.add hcompE
    simpa only [SplitODE.phi_apply, SplitODE.dotPhi_apply] using hadd
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
  exact (hw τ hτ).deriv

end SplitODEDefs

/-! ### Uniform Grid, Smoothness/Lipschitz Regularity, and Exact Flow -/

section GridAndRegularity

/-- Uniform step size `Δt := T_end / N`. -/
noncomputable def stepSize (tend : ℝ) (N : ℕ) : ℝ := tend / (N : ℝ)

/-- Definitional unfolding of `stepSize`. -/
lemma stepSize_def (tend : ℝ) (N : ℕ) : stepSize tend N = tend / (N : ℝ) := by rfl

@[simp, grind =] lemma stepSize_apply (tend : ℝ) (N : ℕ) :
    stepSize tend N = tend / (N : ℝ) := by rfl

/-- Positivity of `stepSize tend N` under guarded `0 < tend` and `0 < N`. -/
theorem stepSize_pos {tend : ℝ} {N : ℕ} (htend : 0 < tend) (hN : 0 < N) :
    0 < stepSize tend N :=
  div_pos htend (Nat.cast_pos.mpr hN)

/-- Discrete time node `t^n := n * Δt`. -/
def timeNode (dt : ℝ) (n : ℕ) : ℝ := (n : ℝ) * dt

/-- Definitional unfolding of `timeNode`. -/
lemma timeNode_def (dt : ℝ) (n : ℕ) : timeNode dt n = (n : ℝ) * dt := by rfl

@[simp, grind =] lemma timeNode_apply (dt : ℝ) (n : ℕ) :
    timeNode dt n = (n : ℝ) * dt := by rfl

/-- Upper bound `timeNode (stepSize tend N) n ≤ tend` for `n ≤ N` (`0 < N`, `0 ≤ tend`). -/
theorem timeNode_stepSize_le {tend : ℝ} {N n : ℕ} (htend : 0 ≤ tend) (hN : 0 < N) (hn : n ≤ N) :
    timeNode (stepSize tend N) n ≤ tend := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [timeNode_apply, stepSize_apply, mul_div_assoc', div_le_iff₀ hNpos]
  have hle : (n : ℝ) * tend ≤ (N : ℝ) * tend :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) htend
  simpa [mul_comm tend (N : ℝ)] using hle

/-- Step interval containment `[t^n, t^n + Δt] ⊆ [0, tend]` whenever `n + 1 ≤ N`. -/
theorem step_Icc_subset_Icc {tend : ℝ} {N n : ℕ} (htend : 0 ≤ tend) (hN : 0 < N)
    (hn : n + 1 ≤ N) :
    Set.Icc (timeNode (stepSize tend N) n) (timeNode (stepSize tend N) n + stepSize tend N) ⊆
      Set.Icc 0 tend := by
  have hdt0 : 0 ≤ stepSize tend N := div_nonneg htend (Nat.cast_nonneg N)
  refine Set.Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg n) hdt0) ?_
  have hsucc : timeNode (stepSize tend N) n + stepSize tend N =
      timeNode (stepSize tend N) (n + 1) := by
    simp [timeNode_apply, add_mul]
  rw [hsucc]
  exact timeNode_stepSize_le htend hN hn

section LipschitzPhi
variable {E : Type*} [NormedAddCommGroup E]

/-- Global Lipschitz bound for `ode.phi` from component bounds `L_I`, `L_E`. -/
theorem lipschitzWith_phi {ode : SplitODE E} {L_I L_E : ℝ≥0}
    (hI : LipschitzWith L_I ode.phiI) (hE : LipschitzWith L_E ode.phiE) :
    LipschitzWith (L_I + L_E) ode.phi := by
  simpa [SplitODE.phi_def] using hI.add hE

end LipschitzPhi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global smoothness (`C^∞`) and global Lipschitz continuity for `Φ_I`, `Φ_E`, `\dot Φ_I`,
`\dot Φ_E` (and hence `Φ`, `\dot Φ`), formalizing Assumption ``. -/
def IsSmoothLipschitz (ode : SplitODE E) (L_I L_E L_dI L_dE : ℝ≥0) : Prop :=
  ContDiff ℝ ∞ ode.phiI ∧ ContDiff ℝ ∞ ode.phiE ∧
    LipschitzWith L_I ode.phiI ∧ LipschitzWith L_E ode.phiE ∧
    LipschitzWith L_dI ode.dPhii ∧ LipschitzWith L_dE ode.dPhie

/-- Definitional unfolding of `IsSmoothLipschitz`. -/
lemma isSmoothLipschitz_def (ode : SplitODE E) (L_I L_E L_dI L_dE : ℝ≥0) :
    IsSmoothLipschitz ode L_I L_E L_dI L_dE =
      (ContDiff ℝ ∞ ode.phiI ∧ ContDiff ℝ ∞ ode.phiE ∧
        LipschitzWith L_I ode.phiI ∧ LipschitzWith L_E ode.phiE ∧
        LipschitzWith L_dI ode.dPhii ∧ LipschitzWith L_dE ode.dPhie) := by rfl

@[simp, grind =] lemma isSmoothLipschitz_iff {ode : SplitODE E} {L_I L_E L_dI L_dE : ℝ≥0} :
    IsSmoothLipschitz ode L_I L_E L_dI L_dE ↔
      ContDiff ℝ ∞ ode.phiI ∧ ContDiff ℝ ∞ ode.phiE ∧
        LipschitzWith L_I ode.phiI ∧ LipschitzWith L_E ode.phiE ∧
        LipschitzWith L_dI ode.dPhii ∧ LipschitzWith L_dE ode.dPhie := by rfl

private lemma contDiff_fderiv_eval {f g : E → E} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x ↦ fderiv ℝ f x (g x) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply hg

/-- Smoothness (`C^∞`) of `Φ` derived from `C^∞` smoothness of `Φ_I` and `Φ_E`. -/
theorem contDiff_phi {ode : SplitODE E} (hI : ContDiff ℝ ∞ ode.phiI)
    (hE : ContDiff ℝ ∞ ode.phiE) :
    ContDiff ℝ ∞ ode.phi := by
  simpa [SplitODE.phi_def] using hI.add hE

/-- Smoothness (`C^∞`) of `\dot Φ_I` derived from `C^∞` smoothness of `Φ_I` and `Φ_E`. -/
theorem contDiff_dPhii {ode : SplitODE E} (hI : ContDiff ℝ ∞ ode.phiI)
    (hE : ContDiff ℝ ∞ ode.phiE) :
    ContDiff ℝ ∞ ode.dPhii := by
  simpa [SplitODE.dPhii_def] using contDiff_fderiv_eval hI (hI.add hE)

/-- Smoothness (`C^∞`) of `\dot Φ_E` derived from `C^∞` smoothness of `Φ_I` and `Φ_E`. -/
theorem contDiff_dPhie {ode : SplitODE E} (hI : ContDiff ℝ ∞ ode.phiI)
    (hE : ContDiff ℝ ∞ ode.phiE) :
    ContDiff ℝ ∞ ode.dPhie := by
  simpa [SplitODE.dPhie_def] using contDiff_fderiv_eval hE (hI.add hE)

/-- Smoothness (`C^∞`) of `\dot Φ` derived from `C^∞` smoothness of `Φ_I` and `Φ_E`. -/
theorem contDiff_dotPhi {ode : SplitODE E} (hI : ContDiff ℝ ∞ ode.phiI)
    (hE : ContDiff ℝ ∞ ode.phiE) :
    ContDiff ℝ ∞ ode.dotPhi :=
  (contDiff_dPhii hI hE).add (contDiff_dPhie hI hE)

/-- Global Lipschitz bound for `ode.dotPhi` from component bounds `L_dI`, `L_dE`. -/
theorem lipschitzWith_dotPhi {ode : SplitODE E} {L_dI L_dE : ℝ≥0}
    (hdI : LipschitzWith L_dI ode.dPhii) (hdE : LipschitzWith L_dE ode.dPhie) :
    LipschitzWith (L_dI + L_dE) ode.dotPhi := by
  simpa [SplitODE.dotPhi_def] using hdI.add hdE

section ExactFlow
variable [CompleteSpace E]

/-- Canonical global exact solution `t ↦ TauCeti.flowOfLipschitz ode.phi hΦ t ode.w0`. -/
noncomputable def SplitODE.exactSol (ode : SplitODE E) {L : ℝ≥0} (hΦ : LipschitzWith L ode.phi)
    (t : ℝ) : E :=
  TauCeti.flowOfLipschitz ode.phi hΦ t ode.w0

/-- Definitional unfolding of `SplitODE.exactSol`. -/
lemma SplitODE.exactSol_def (ode : SplitODE E) {L : ℝ≥0} (hΦ : LipschitzWith L ode.phi) :
    ode.exactSol hΦ = fun t ↦ TauCeti.flowOfLipschitz ode.phi hΦ t ode.w0 := by rfl

@[simp, grind =] lemma SplitODE.exactSol_apply (ode : SplitODE E) {L : ℝ≥0}
    (hΦ : LipschitzWith L ode.phi) (t : ℝ) :
    ode.exactSol hΦ t = TauCeti.flowOfLipschitz ode.phi hΦ t ode.w0 := by rfl

/-- `exactSol` satisfies global derivative `HasDerivAt`. -/
theorem hasDerivAt_exactSol (ode : SplitODE E) {L : ℝ≥0} (hΦ : LipschitzWith L ode.phi)
    (t : ℝ) :
    HasDerivAt (ode.exactSol hΦ) (ode.phi (ode.exactSol hΦ t)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz hΦ ode.w0 t

/-- Value at `t = 0` of `SplitODE.exactSol`. -/
theorem exactSol_zero (ode : SplitODE E) {L : ℝ≥0} (hΦ : LipschitzWith L ode.phi) :
    ode.exactSol hΦ 0 = ode.w0 := by
  simp [SplitODE.exactSol_apply]

/-- `SplitODE.exactSol` satisfies `IsSplitODESolution`. -/
theorem isSplitODESolution_exactSol (ode : SplitODE E) {L : ℝ≥0}
    (hΦ : LipschitzWith L ode.phi) :
    IsSplitODESolution ode (ode.exactSol hΦ) := by
  refine ⟨?_, fun t _ ↦ hasDerivAt_exactSol ode hΦ t, exactSol_zero ode hΦ⟩
  exact continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exactSol ode hΦ t).continuousAt).comp
      continuous_subtype_val)

/-- Uniqueness on `[0, ode.tend]`: any `IsSplitODESolution` coincides on `[0, ode.tend]` with
`ode.exactSol`. -/
theorem eq_exactSol_on_Icc (ode : SplitODE E) {L : ℝ≥0} (hΦ : LipschitzWith L ode.phi)
    {w : ℝ → E} (hw : IsSplitODESolution ode w) (htend : 0 ≤ ode.tend) :
    ∀ t ∈ Set.Icc 0 ode.tend, w t = ode.exactSol hΦ t := by
  rw [isSplitODESolution_iff] at hw
  rcases hw with ⟨hw_cont, hw_deriv, hw_zero⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hw_zero, exactSol_zero]
  · let seq : ℕ → ℝ := fun k ↦ t / ((k + 2 : ℕ) : ℝ)
    have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦ div_pos ht_pos (by positivity)
    have hseq_lt : ∀ k : ℕ, seq k < t := fun k ↦ by
      refine div_lt_self ht_pos ?_
      exact_mod_cast (by omega : 1 < k + 2)
    have hseq_mem : ∀ k : ℕ, seq k ∈ Set.Icc 0 ode.tend := fun k ↦
      ⟨(hseq_pos k).le, (hseq_lt k).le.trans ht.2⟩
    have hbound : ∀ k : ℕ,
        dist (w t) (ode.exactSol hΦ t) ≤
          dist (w (seq k)) (ode.exactSol hΦ (seq k)) * Real.exp ((L : ℝ) * t) := fun k ↦ by
      have hsub : Set.Icc (seq k) t ⊆ Set.Icc 0 ode.tend :=
        Set.Icc_subset_Icc (hseq_pos k).le ht.2
      have hgron := dist_le_of_trajectories_ODE (a := seq k) (b := t)
        (v := fun _ y ↦ ode.phi y) (fun _ ↦ hΦ)
        (hw_cont.mono hsub)
        (fun τ hτ ↦ (hw_deriv τ ⟨(hseq_pos k).trans_le hτ.1,
          hτ.2.trans_le ht.2⟩).hasDerivWithinAt)
        ((isSplitODESolution_exactSol ode hΦ).1.mono hsub)
        (fun τ _ ↦ (hasDerivAt_exactSol ode hΦ τ).hasDerivWithinAt)
        le_rfl t ⟨(hseq_lt k).le, le_rfl⟩
      refine hgron.trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) dist_nonneg
      exact mul_le_mul_of_nonneg_left (sub_le_self t (hseq_pos k).le) L.coe_nonneg
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat t).comp (Filter.tendsto_add_atTop_nat 2)
    have hseq_within : Filter.Tendsto seq Filter.atTop (nhdsWithin 0 (Set.Icc 0 ode.tend)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tend
        (Filter.Eventually.of_forall hseq_mem)
    have hw_tend : Filter.Tendsto (fun k ↦ w (seq k)) Filter.atTop (nhds ode.w0) := by
      have hcw : Filter.Tendsto w (nhdsWithin 0 (Set.Icc 0 ode.tend)) (nhds ode.w0) := by
        simpa only [hw_zero] using (hw_cont.continuousWithinAt ⟨le_rfl, htend⟩).tendsto
      exact hcw.comp hseq_within
    have hex_cont : Continuous (ode.exactSol hΦ) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_exactSol ode hΦ τ).continuousAt
    have hex_tend :
        Filter.Tendsto (fun k ↦ ode.exactSol hΦ (seq k)) Filter.atTop (nhds ode.w0) := by
      have h0 : Filter.Tendsto (ode.exactSol hΦ) (nhds (0 : ℝ)) (nhds (ode.exactSol hΦ 0)) :=
        (hex_cont.continuousAt (x := 0)).tendsto
      rw [exactSol_zero] at h0
      exact h0.comp hseq_tend
    have hrhs_tend : Filter.Tendsto
        (fun k ↦ dist (w (seq k)) (ode.exactSol hΦ (seq k)) * Real.exp ((L : ℝ) * t))
        Filter.atTop (nhds 0) := by
      have hzero : dist ode.w0 ode.w0 * Real.exp ((L : ℝ) * t) = 0 := by simp
      rw [← hzero]
      exact (hw_tend.dist hex_tend).mul_const _
    exact eq_of_dist_eq_zero
      (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs_tend hbound) dist_nonneg)

/-- Smoothness (`C^∞`) of `exactSol` when `Φ_I` and `Φ_E` are `C^∞`. -/
theorem contDiff_exactSol (ode : SplitODE E) {L : ℝ≥0} (hΦ : LipschitzWith L ode.phi)
    (hI : ContDiff ℝ ∞ ode.phiI) (hE : ContDiff ℝ ∞ ode.phiE) :
    ContDiff ℝ ∞ (ode.exactSol hΦ) := by
  have hphi_cd : ContDiff ℝ ∞ ode.phi := contDiff_phi hI hE
  refine contDiff_infty.mpr fun n ↦ ?_
  have hle : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hphi_n : ContDiff ℝ ((n : WithTop ℕ∞) + 1) ode.phi := by
    simpa [Nat.cast_add, Nat.cast_one] using hphi_cd.of_le hle
  have hflow := TauCeti.contDiff_flowOfLipschitz n ode.phi hΦ hphi_n
  have hpair : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fun t : ℝ ↦ (t, ode.w0)) :=
    contDiff_id.prodMk contDiff_const
  exact (hflow.comp hpair).of_le (by simp)

end ExactFlow
end GridAndRegularity

/-! ### Limiting Two-Derivative Runge–Kutta Methods and Quadrature Operator `\II_l` -/

section LimitingAndQuadrature

/-- Relational characterization of the limiting two-derivative Runge–Kutta stage system
(Definition ``) for a split ODE `ode` and `(s + 1)`-stage tableau `T`. -/
def IsLimitingTDRKStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ}
    (ode : SplitODE E) (T : TwoDerivativeButcherTableau (s + 1)) (t₀ dt : ℝ)
    (wn : E) (W : Fin (s + 1) → E) : Prop :=
  T.IsStageSolution (fun _ u ↦ ode.phi u) (fun _ u ↦ ode.dotPhi u) t₀ dt wn W

/-- Definitional unfolding of `IsLimitingTDRKStep`. -/
lemma isLimitingTDRKStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ}
    (ode : SplitODE E) (T : TwoDerivativeButcherTableau (s + 1)) (t₀ dt : ℝ)
    (wn : E) (W : Fin (s + 1) → E) :
    IsLimitingTDRKStep ode T t₀ dt wn W =
      T.IsStageSolution (fun _ u ↦ ode.phi u) (fun _ u ↦ ode.dotPhi u) t₀ dt wn W := by rfl

@[simp, grind =] lemma isLimitingTDRKStep_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℕ} {ode : SplitODE E} {T : TwoDerivativeButcherTableau (s + 1)}
    {t₀ dt : ℝ} {wn : E} {W : Fin (s + 1) → E} :
    IsLimitingTDRKStep ode T t₀ dt wn W ↔
      T.IsStageSolution (fun _ u ↦ ode.phi u) (fun _ u ↦ ode.dotPhi u) t₀ dt wn W := by rfl

/-- For any globally stiffly accurate `(s + 1)`-stage tableau, the limiting TDRK update
`T.stageOut` equals its final stage `W (Fin.last s)` (``). -/
theorem limitingTDRKUpdate_eq_last {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ}
    {ode : SplitODE E} {T : TwoDerivativeButcherTableau (s + 1)}
    (hGSA : T.IsGloballyStifflyAccurate) {t₀ dt : ℝ} {wn : E} {W : Fin (s + 1) → E}
    (hW : IsLimitingTDRKStep ode T t₀ dt wn W) :
    T.stageOut (fun _ u ↦ ode.phi u) (fun _ u ↦ ode.dotPhi u) t₀ dt wn W = W (Fin.last s) :=
  T.stageOut_eq_last_of_isStageSolution hGSA hW

/-- Structural and order properties of `(M + 1)`-stage (`M ≥ 1`) equidistant Hermite–Birkhoff
collocation tableaus (`sec_algorithm.tex:44-49`): quadrature order `2 * (M + 1)`, stage order
`2 * (M + 1)`, global stiff accuracy, explicit zero stage, and nodes in `[0, 1]`. -/
theorem equidistant_hermiteBirkhoff_properties {M : ℕ} (hM : 1 ≤ M) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    T.HasQuadratureOrder (2 * (M + 1)) ∧
      T.HasStageOrder (2 * (M + 1)) ∧
      T.IsGloballyStifflyAccurate ∧
      T.IsExplicitStageZero ∧
      T.IsInUnitInterval :=
  ⟨TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_hasQuadratureOrder M,
    TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_hasStageOrder M,
    TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_isGloballyStifflyAccurate hM,
    TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_isExplicitStageZero M,
    TwoDerivativeButcherTableau.hermiteBirkhoff_equidistant_isInUnitInterval M⟩

/-- Internal two-derivative Runge–Kutta quadrature operator `\II_l` on discrete stage flux
tuples `fVals` and `dfVals`:
`Δt • ∑ j, B^{(1)}_{l j} • fVals j + Δt^2 • ∑ j, B^{(2)}_{l j} • dfVals j`. -/
def rkQuad {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) (fVals dfVals : Fin s → E) (l : Fin s) : E :=
  dt • ∑ j : Fin s, T.matrix1 l j • fVals j +
    dt ^ 2 • ∑ j : Fin s, T.matrix2 l j • dfVals j

/-- Definitional unfolding of `rkQuad`. -/
lemma rkQuad_def {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) (fVals dfVals : Fin s → E) :
    rkQuad T dt fVals dfVals = fun l ↦
      dt • ∑ j : Fin s, T.matrix1 l j • fVals j +
        dt ^ 2 • ∑ j : Fin s, T.matrix2 l j • dfVals j := by rfl

@[simp, grind =] lemma rkQuad_apply {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) (fVals dfVals : Fin s → E) (l : Fin s) :
    rkQuad T dt fVals dfVals l =
      dt • ∑ j : Fin s, T.matrix1 l j • fVals j +
        dt ^ 2 • ∑ j : Fin s, T.matrix2 l j • dfVals j := by rfl

/-- Evaluating `rkQuad` on trajectory samples equals `TwoDerivativeButcherTableau.quadRule`. -/
theorem rkQuad_comp_eq_quadRule {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : TwoDerivativeButcherTableau s) (f g : ℝ → E) (t₀ dt : ℝ) (l : Fin s) :
    rkQuad T dt (fun j ↦ f (t₀ + dt * T.nodes j)) (fun j ↦ g (t₀ + dt * T.nodes j)) l =
      T.quadRule f g t₀ dt l := by
  rw [rkQuad_apply, TwoDerivativeButcherTableau.quadRule_apply]

/-- Subtraction linearity of `rkQuad` in stage flux vectors. -/
theorem rkQuad_sub {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) (f₁ f₂ df₁ df₂ : Fin s → E) (l : Fin s) :
    rkQuad T dt f₁ df₁ l - rkQuad T dt f₂ df₂ l =
      rkQuad T dt (f₁ - f₂) (df₁ - df₂) l := by
  simp only [rkQuad_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  abel

/-- Row-sum norm bound on `rkQuad`. -/
theorem norm_rkQuad_le {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : TwoDerivativeButcherTableau s) (dt : ℝ) {fVals dfVals : Fin s → E} {M₁ M₂ : ℝ}
    (hf : ∀ j : Fin s, ‖fVals j‖ ≤ M₁) (hg : ∀ j : Fin s, ‖dfVals j‖ ≤ M₂) (l : Fin s) :
    ‖rkQuad T dt fVals dfVals l‖ ≤
      |dt| * T.rowSumNorm1 * M₁ + |dt| ^ 2 * T.rowSumNorm2 * M₂ := by
  have h1 : ‖∑ j : Fin s, T.matrix1 l j • fVals j‖ ≤ T.rowSumNorm1 * M₁ := by
    calc ‖∑ j : Fin s, T.matrix1 l j • fVals j‖
        ≤ ∑ j : Fin s, ‖T.matrix1 l j • fVals j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin s, |T.matrix1 l j| * M₁ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
      _ = (∑ j : Fin s, |T.matrix1 l j|) * M₁ := (Finset.sum_mul _ _ _).symm
      _ ≤ T.rowSumNorm1 * M₁ := mul_le_mul_of_nonneg_right
          (T.sum_abs_matrix1_le_rowSumNorm1 l) ((norm_nonneg (fVals l)).trans (hf l))
  have h2 : ‖∑ j : Fin s, T.matrix2 l j • dfVals j‖ ≤ T.rowSumNorm2 * M₂ := by
    calc ‖∑ j : Fin s, T.matrix2 l j • dfVals j‖
        ≤ ∑ j : Fin s, ‖T.matrix2 l j • dfVals j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin s, |T.matrix2 l j| * M₂ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hg j) (abs_nonneg _)
      _ = (∑ j : Fin s, |T.matrix2 l j|) * M₂ := (Finset.sum_mul _ _ _).symm
      _ ≤ T.rowSumNorm2 * M₂ := mul_le_mul_of_nonneg_right
          (T.sum_abs_matrix2_le_rowSumNorm2 l) ((norm_nonneg (dfVals l)).trans (hg l))
  calc ‖rkQuad T dt fVals dfVals l‖
      ≤ ‖dt • ∑ j : Fin s, T.matrix1 l j • fVals j‖ +
          ‖dt ^ 2 • ∑ j : Fin s, T.matrix2 l j • dfVals j‖ := norm_add_le _ _
    _ = |dt| * ‖∑ j : Fin s, T.matrix1 l j • fVals j‖ +
          |dt| ^ 2 * ‖∑ j : Fin s, T.matrix2 l j • dfVals j‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    _ ≤ |dt| * (T.rowSumNorm1 * M₁) + |dt| ^ 2 * (T.rowSumNorm2 * M₂) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    _ = |dt| * T.rowSumNorm1 * M₁ + |dt| ^ 2 * T.rowSumNorm2 * M₂ := by ring

/-- Repaired Quadrature Lemma (`sec_algorithm.tex:121-131`): for the `(M + 1)`-stage equidistant
Hermite–Birkhoff tableau `T = hermiteBirkhoff (equidistantUnitNodes M)` (`q = 2 * (M + 1)`),
smooth solution `w` on `[t₀, t₀ + Δt]`, the internal quadrature error for
`∫ t in t₀..(t₀ + Δt * T.nodes l), ode.phi (w t)` is `O(Δt ^ (q + 1))`. -/
theorem norm_integral_sub_rkQuad_hermiteBirkhoff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ode : SplitODE E) (M : ℕ) {t₀ dt B : ℝ}
    (hdt : 0 < dt) (hI : ContDiff ℝ ∞ ode.phiI) (hE : ContDiff ℝ ∞ ode.phiE) {w : ℝ → E}
    (hw : ContDiffOn ℝ (2 * (M + 1) : ℕ) w (Set.Icc t₀ (t₀ + dt)))
    (hw_ode : ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      HasDerivWithinAt w (ode.phi (w t)) (Set.Icc t₀ (t₀ + dt)) t)
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (2 * (M + 1)) (fun τ ↦ ode.phi (w τ)) (Set.Icc t₀ (t₀ + dt)) t‖ ≤ B)
    (l : Fin (M + 1)) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    ‖(∫ t in t₀..(t₀ + dt * T.nodes l), ode.phi (w t)) -
        rkQuad T dt (fun j ↦ ode.phi (w (t₀ + dt * T.nodes j)))
          (fun j ↦ ode.dotPhi (w (t₀ + dt * T.nodes j))) l‖ ≤
      (1 + T.rowSumNorm1 + 2 * ((M + 1 : ℕ) : ℝ) * T.rowSumNorm2) /
        ((2 * (M + 1)).factorial : ℝ) * B * dt ^ (2 * (M + 1) + 1) := by
  intro T
  have hphi_cd : ContDiff ℝ (2 * (M + 1) : ℕ) ode.phi :=
    (contDiff_phi hI hE).of_le (WithTop.coe_le_coe.mpr le_top)
  have hdiffI : Differentiable ℝ ode.phiI := hI.differentiable (by simp)
  have hdiffE : Differentiable ℝ ode.phiE := hE.differentiable (by simp)
  have hcomp_cd :
      ContDiffOn ℝ (2 * (M + 1) : ℕ) (fun τ ↦ ode.phi (w τ)) (Set.Icc t₀ (t₀ + dt)) :=
    hphi_cd.comp_contDiffOn hw
  have hc_mem : ∀ j : Fin (M + 1),
      Quadrature.equidistantUnitNodes M j ∈ Set.Icc (0 : ℝ) 1 :=
    Quadrature.equidistantUnitNodes_mem_Icc M
  have hnode_mem : ∀ j : Fin (M + 1),
      t₀ + dt * Quadrature.equidistantUnitNodes M j ∈ Set.Icc t₀ (t₀ + dt) := fun j ↦
    ⟨by nlinarith [(hc_mem j).1], by nlinarith [(hc_mem j).2]⟩
  have hderiv_comp : ∀ j : Fin (M + 1),
      HasDerivWithinAt (fun τ ↦ ode.phi (w τ))
        (ode.dotPhi (w (t₀ + dt * Quadrature.equidistantUnitNodes M j)))
        (Set.Icc t₀ (t₀ + dt)) (t₀ + dt * Quadrature.equidistantUnitNodes M j) := fun j ↦ by
    have hwt := hw_ode _ (hnode_mem j)
    have h1 := hasDerivWithinAt_comp_phiI ode (hdiffI _) hwt
    have h2 := hasDerivWithinAt_comp_phiE ode (hdiffE _) hwt
    have hsum : (fun τ ↦ ode.phi (w τ)) =
        (fun τ ↦ ode.phiI (w τ)) + (fun τ ↦ ode.phiE (w τ)) := by
      ext τ
      simp
    rw [hsum]
    simpa only [SplitODE.dotPhi_apply] using h1.add h2
  have hbound := TwoDerivativeButcherTableau.norm_integral_sub_quadRule_hermiteBirkhoff_le
    (s := M + 1) (df := fun τ ↦ ode.dotPhi (w τ))
    (Nat.succ_pos M) (Quadrature.injective_equidistantUnitNodes M) hc_mem hdt
    hcomp_cd hderiv_comp hB l
  have hTnodes : T.nodes = Quadrature.equidistantUnitNodes M := by
    ext j
    simp [T, TwoDerivativeButcherTableau.hermiteBirkhoff_nodes_apply]
  simpa [T, hTnodes, rkQuad_comp_eq_quadRule] using hbound

/-- Endpoint specialization of `norm_integral_sub_rkQuad_hermiteBirkhoff` at `l = Fin.last M`
(`M ≥ 1`, where `c_s = 1`), giving the full-step `[t₀, t₀ + Δt]` integral bound. -/
theorem norm_integral_sub_rkQuad_hermiteBirkhoff_last {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (ode : SplitODE E) {M : ℕ} (hM : 1 ≤ M) {t₀ dt B : ℝ}
    (hdt : 0 < dt) (hI : ContDiff ℝ ∞ ode.phiI) (hE : ContDiff ℝ ∞ ode.phiE) {w : ℝ → E}
    (hw : ContDiffOn ℝ (2 * (M + 1) : ℕ) w (Set.Icc t₀ (t₀ + dt)))
    (hw_ode : ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      HasDerivWithinAt w (ode.phi (w t)) (Set.Icc t₀ (t₀ + dt)) t)
    (hB : ∀ t ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (2 * (M + 1)) (fun τ ↦ ode.phi (w τ)) (Set.Icc t₀ (t₀ + dt)) t‖ ≤ B) :
    let T := TwoDerivativeButcherTableau.hermiteBirkhoff (Quadrature.equidistantUnitNodes M)
    ‖(∫ t in t₀..(t₀ + dt), ode.phi (w t)) -
        rkQuad T dt (fun j ↦ ode.phi (w (t₀ + dt * T.nodes j)))
          (fun j ↦ ode.dotPhi (w (t₀ + dt * T.nodes j))) (Fin.last M)‖ ≤
      (1 + T.rowSumNorm1 + 2 * ((M + 1 : ℕ) : ℝ) * T.rowSumNorm2) /
        ((2 * (M + 1)).factorial : ℝ) * B * dt ^ (2 * (M + 1) + 1) := by
  intro T
  have h :
      ‖(∫ t in t₀..(t₀ + dt * T.nodes (Fin.last M)), ode.phi (w t)) -
          rkQuad T dt (fun j ↦ ode.phi (w (t₀ + dt * T.nodes j)))
            (fun j ↦ ode.dotPhi (w (t₀ + dt * T.nodes j))) (Fin.last M)‖ ≤
        (1 + T.rowSumNorm1 + 2 * ((M + 1 : ℕ) : ℝ) * T.rowSumNorm2) /
          ((2 * (M + 1)).factorial : ℝ) * B * dt ^ (2 * (M + 1) + 1) :=
    norm_integral_sub_rkQuad_hermiteBirkhoff ode M hdt hI hE hw hw_ode hB (Fin.last M)
  have hlast : T.nodes (Fin.last M) = 1 := by
    change (TwoDerivativeButcherTableau.hermiteBirkhoff
      (Quadrature.equidistantUnitNodes M)).nodes (Fin.last M) = 1
    rw [TwoDerivativeButcherTableau.hermiteBirkhoff_nodes_apply]
    exact Quadrature.equidistantUnitNodes_last (by omega)
  simpa only [hlast, mul_one] using h

end LimitingAndQuadrature

end Papers.arxiv_2101_07846
