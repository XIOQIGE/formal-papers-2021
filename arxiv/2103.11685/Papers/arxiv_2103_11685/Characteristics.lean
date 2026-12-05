module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2103_11685.Kinematics
public import Papers.arxiv_2103_11685.Model
public import TauCeti.Analysis.ODE.GlobalSolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Global Characteristic Flow, Variational Linearization, and Pullback Equivalence

This module develops the global characteristic flow for the reduced relativistic cold collisional
plasma equations, Dawson's displacement identity, energy dissipation and curvature bounds, the
variational derivatives along characteristics, the Riccati-type ODEs for Eulerian spatial
derivatives, and the equivalence between positive characteristic Jacobian and classical $C^2$
solutions on $[0, T)$ and $[0, \infty)$ for Olga S. Rozanova and Eugeniy V. Chizhonkov,
*Stabilization and blow-up in the relativistic model of cold collisional plasma*
(`arXiv:2103.11685`).

## Main declarations

* `Papers.arxiv_2103_11685.plasmaCharField`, `Papers.arxiv_2103_11685.charFlow`,
  `Papers.arxiv_2103_11685.charP`, `Papers.arxiv_2103_11685.charE`,
  `Papers.arxiv_2103_11685.charRho`: global smooth characteristic flow on
  $\mathbb{R} \times \mathbb{R}$, Dawson's identity
  $\rho_c(\rho_0, \theta) - E_c(\rho_0, \theta) = \rho_0 - E_0(\rho_0)$, speed-of-light bound
  $|\rho_c(\rho_0, \theta) - \rho_0| \le |\theta|$, energy dissipation (when $\nu \ge 0$), and
  two-sided curvature bounds $K_- \le K(P_c) \le 1$.
* `Papers.arxiv_2103_11685.charPTilde`, `Papers.arxiv_2103_11685.charETilde`,
  `Papers.arxiv_2103_11685.charJacobian`, `Papers.arxiv_2103_11685.charQ`,
  `Papers.arxiv_2103_11685.charD`: spatial derivatives $\partial_{\rho_0} P_c$,
  $\partial_{\rho_0} E_c$, characteristic Jacobian
  $J(\rho_0, \theta) = \partial_{\rho_0} \rho_c(\rho_0, \theta) = 1 + \partial_{\rho_0} E_c$,
  and Eulerian derivative fields $Q, D$ along characteristics.
* `Papers.arxiv_2103_11685.eq_char_of_isC1PlasmaSolution_Icc`,
  `Papers.arxiv_2103_11685.not_isC1PlasmaSolution_of_charJacobian_eq_zero`,
  `Papers.arxiv_2103_11685.exists_classicalPlasmaSolution_Ico_of_charJacobian_pos`,
  `Papers.arxiv_2103_11685.exists_classicalPlasmaSolution_Ici_of_charJacobian_pos`:
  characteristic pullback, uniqueness, gradient blow-up obstruction at vanishing Jacobian, and
  global-in-space $C^2$ classical solution construction from positive Jacobian on $[0, T)$ and
  $[0, \infty)$.

## Source correspondence

* Section 2:
  - `\eqref{char}` -> `Papers.arxiv_2103_11685.hasDerivAt_charP`,
    `Papers.arxiv_2103_11685.hasDerivAt_charE`, `Papers.arxiv_2103_11685.hasDerivAt_charRho`
  - `\eqref{first_int}` -> `Papers.arxiv_2103_11685.charEnergy_char_le`,
    `Papers.arxiv_2103_11685.charEnergy_char_zero`
  - `\eqref{char1d}` -> `Papers.arxiv_2103_11685.hasDerivAt_charQ`,
    `Papers.arxiv_2103_11685.hasDerivAt_charD`
  - `\eqref{estK}` -> `Papers.arxiv_2103_11685.curvatureLower_le_relCurvature_char`,
    `Papers.arxiv_2103_11685.relCurvature_char_le_one`
* Section 4, `\eqref{ptraek}`, `\eqref{peq3}` ->
  `Papers.arxiv_2103_11685.charRho_sub_charE`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2103_11685

/-! ### Global smooth characteristic flow -/

/-- Autonomous vector field $(P, E, \rho) \mapsto (-E - \nu P,\, V(P),\, V(P))$ on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ generating the characteristics of the reduced
cold-plasma system. -/
def plasmaCharField (ν : ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-y.2.1 - ν * y.1, relVelocity y.1, relVelocity y.1)

theorem plasmaCharField_def (ν : ℝ) :
    plasmaCharField ν = fun y : ℝ × ℝ × ℝ ↦
      (-y.2.1 - ν * y.1, relVelocity y.1, relVelocity y.1) := by rfl

@[simp, grind =]
theorem plasmaCharField_apply (ν : ℝ) (y : ℝ × ℝ × ℝ) :
    plasmaCharField ν y = (-y.2.1 - ν * y.1, relVelocity y.1, relVelocity y.1) := by rfl

/-- The characteristic vector field `plasmaCharField ν` is smooth ($C^\infty$) on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_plasmaCharField (ν : ℝ) : ContDiff ℝ ∞ (plasmaCharField ν) := by
  rw [plasmaCharField_def]
  have h1 : ContDiff ℝ ∞ (fun y : ℝ × ℝ × ℝ ↦ -y.2.1 - ν * y.1) :=
    contDiff_snd.fst.neg.sub (contDiff_const.mul contDiff_fst)
  have h2 : ContDiff ℝ ∞ (fun y : ℝ × ℝ × ℝ ↦ relVelocity y.1) :=
    contDiff_relVelocity.comp contDiff_fst
  exact h1.prodMk (h2.prodMk h2)

/-- Global Lipschitz bound on `plasmaCharField ν` on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ (under the product sup norm), enabling global
Picard iteration on all $\theta \in \mathbb{R}$. -/
theorem lipschitzWith_plasmaCharField (ν : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (plasmaCharField ν) := by
  refine ⟨⟨|ν| + 1, by positivity⟩, LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
  change dist (plasmaCharField ν y) (plasmaCharField ν z) ≤ (|ν| + 1) * dist y z
  rw [Prod.dist_eq, Prod.dist_eq]
  have hyz1 : |y.1 - z.1| ≤ dist y z := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have hyz2 : |y.2.1 - z.2.1| ≤ dist y z := by
    rw [← Real.dist_eq]
    exact (le_max_left (dist y.2.1 z.2.1) (dist y.2.2 z.2.2)).trans
      (by simp [Prod.dist_eq])
  have hV : |relVelocity y.1 - relVelocity z.1| ≤ dist y z := by
    have h1 := lipschitzWith_relVelocity.dist_le_mul y.1 z.1
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    exact h1.trans hyz1
  have hcomp1 : dist (-y.2.1 - ν * y.1) (-z.2.1 - ν * z.1) ≤ (|ν| + 1) * dist y z := by
    rw [Real.dist_eq]
    have heq : (-y.2.1 - ν * y.1) - (-z.2.1 - ν * z.1) = -(y.2.1 - z.2.1) - ν * (y.1 - z.1) := by
      ring
    rw [heq]
    calc
      |-(y.2.1 - z.2.1) - ν * (y.1 - z.1)|
          ≤ |-(y.2.1 - z.2.1)| + |ν * (y.1 - z.1)| := abs_sub _ _
      _ = |y.2.1 - z.2.1| + |ν| * |y.1 - z.1| := by rw [abs_neg, abs_mul]
      _ ≤ dist y z + |ν| * dist y z := by gcongr
      _ = (|ν| + 1) * dist y z := by ring
  have hle : (1 : ℝ) ≤ |ν| + 1 := le_add_of_nonneg_left (abs_nonneg ν)
  have hcompV : dist (relVelocity y.1) (relVelocity z.1) ≤ (|ν| + 1) * dist y z := by
    rw [Real.dist_eq]
    exact hV.trans (le_mul_of_one_le_left dist_nonneg hle)
  change max (dist (-y.2.1 - ν * y.1) (-z.2.1 - ν * z.1))
      (max (dist (relVelocity y.1) (relVelocity z.1)) (dist (relVelocity y.1) (relVelocity z.1))) ≤
    (|ν| + 1) * dist y z
  exact max_le hcomp1 (max_le hcompV hcompV)

/-- Global characteristic trajectory $(P, E, \rho)$ through $(P_0(\rho_0), E_0(\rho_0), \rho_0)$ at
time $\theta \in \mathbb{R}$. -/
def charFlow (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ × ℝ × ℝ :=
  ODE.globalSolution (plasmaCharField ν) (lipschitzWith_plasmaCharField ν).choose_spec
    (P₀ ρ₀, E₀ ρ₀, ρ₀) θ

/-- Momentum along the characteristic starting at $\rho_0$. -/
def charP (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ :=
  (charFlow ν P₀ E₀ ρ₀ θ).1

/-- Electric field along the characteristic starting at $\rho_0$. -/
def charE (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ :=
  (charFlow ν P₀ E₀ ρ₀ θ).2.1

/-- Eulerian spatial position $\rho(\rho_0, \theta)$ of the characteristic starting at $\rho_0$. -/
def charRho (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ :=
  (charFlow ν P₀ E₀ ρ₀ θ).2.2

theorem charP_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    charP ν P₀ E₀ = fun ρ₀ θ ↦ (charFlow ν P₀ E₀ ρ₀ θ).1 := by rfl

theorem charE_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    charE ν P₀ E₀ = fun ρ₀ θ ↦ (charFlow ν P₀ E₀ ρ₀ θ).2.1 := by rfl

theorem charRho_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    charRho ν P₀ E₀ = fun ρ₀ θ ↦ (charFlow ν P₀ E₀ ρ₀ θ).2.2 := by rfl

@[simp, grind =]
theorem charP_zero (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    charP ν P₀ E₀ ρ₀ 0 = P₀ ρ₀ := by
  simp [charP, charFlow]

@[simp, grind =]
theorem charE_zero (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    charE ν P₀ E₀ ρ₀ 0 = E₀ ρ₀ := by
  simp [charE, charFlow]

@[simp, grind =]
theorem charRho_zero (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    charRho ν P₀ E₀ ρ₀ 0 = ρ₀ := by
  simp [charRho, charFlow]

theorem hasDerivAt_charFlow (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    HasDerivAt (charFlow ν P₀ E₀ ρ₀) (plasmaCharField ν (charFlow ν P₀ E₀ ρ₀ θ)) θ :=
  ODE.hasDerivAt_globalSolution (plasmaCharField ν)
    (lipschitzWith_plasmaCharField ν).choose_spec (P₀ ρ₀, E₀ ρ₀, ρ₀) θ

/-- Characteristic momentum ODE $\mathrm{d}P / \mathrm{d}\theta = -E - \nu P$. -/
theorem hasDerivAt_charP (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    HasDerivAt (charP ν P₀ E₀ ρ₀) (-charE ν P₀ E₀ ρ₀ θ - ν * charP ν P₀ E₀ ρ₀ θ) θ :=
  (hasDerivAt_charFlow ν P₀ E₀ ρ₀ θ).fst

/-- Characteristic electric field ODE $\mathrm{d}E / \mathrm{d}\theta = V(P)$. -/
theorem hasDerivAt_charE (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    HasDerivAt (charE ν P₀ E₀ ρ₀) (relVelocity (charP ν P₀ E₀ ρ₀ θ)) θ :=
  (hasDerivAt_charFlow ν P₀ E₀ ρ₀ θ).snd.fst

/-- Characteristic position ODE $\mathrm{d}\rho / \mathrm{d}\theta = V(P)$. -/
theorem hasDerivAt_charRho (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    HasDerivAt (charRho ν P₀ E₀ ρ₀) (relVelocity (charP ν P₀ E₀ ρ₀ θ)) θ :=
  (hasDerivAt_charFlow ν P₀ E₀ ρ₀ θ).snd.snd

/-- Uniqueness of solutions to the characteristic ODE system on $\mathbb{R}$. -/
theorem eq_charFlow_of_hasDerivAt {ν : ℝ} {P₀ E₀ : ℝ → ℝ} {ρ₀ : ℝ} {P E ρ : ℝ → ℝ}
    (hP0 : P 0 = P₀ ρ₀) (hE0 : E 0 = E₀ ρ₀) (hρ0 : ρ 0 = ρ₀)
    (hP : ∀ θ, HasDerivAt P (-E θ - ν * P θ) θ)
    (hE : ∀ θ, HasDerivAt E (relVelocity (P θ)) θ)
    (hρ : ∀ θ, HasDerivAt ρ (relVelocity (P θ)) θ) (θ : ℝ) :
    P θ = charP ν P₀ E₀ ρ₀ θ ∧ E θ = charE ν P₀ E₀ ρ₀ θ ∧ ρ θ = charRho ν P₀ E₀ ρ₀ θ := by
  let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (P t, E t, ρ t)
  have hγ : ∀ t, HasDerivAt γ (plasmaCharField ν (γ t)) t := fun t ↦
    (hP t).prodMk ((hE t).prodMk (hρ t))
  have heq := ODE.eq_globalSolution (plasmaCharField ν)
    (lipschitzWith_plasmaCharField ν).choose_spec hγ
  have h0 : γ 0 = (P₀ ρ₀, E₀ ρ₀, ρ₀) := by simp [γ, hP0, hE0, hρ0]
  have hθ := congrArg (fun f : ℝ → ℝ × ℝ × ℝ ↦ f θ) heq
  rw [h0] at hθ
  exact ⟨congrArg Prod.fst hθ, congrArg (fun q ↦ q.2.1) hθ, congrArg (fun q ↦ q.2.2) hθ⟩

/-- Dawson's displacement conservation identity $\rho(\rho_0, \theta) - E(\rho_0, \theta) =
\rho_0 - E_0(\rho_0)$ along characteristics. -/
theorem charRho_sub_charE (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    charRho ν P₀ E₀ ρ₀ θ - charE ν P₀ E₀ ρ₀ θ = ρ₀ - E₀ ρ₀ := by
  let f : ℝ → ℝ := fun t ↦ charRho ν P₀ E₀ ρ₀ t - charE ν P₀ E₀ ρ₀ t
  have hdf : ∀ t, HasDerivAt f 0 t := fun t ↦ by
    have hsub := (hasDerivAt_charRho ν P₀ E₀ ρ₀ t).sub (hasDerivAt_charE ν P₀ E₀ ρ₀ t)
    convert hsub using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hdf t).differentiableAt)
    (fun t ↦ (hdf t).deriv) θ 0
  simpa [f] using hconst

theorem charRho_eq_add_charE (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    charRho ν P₀ E₀ ρ₀ θ = ρ₀ - E₀ ρ₀ + charE ν P₀ E₀ ρ₀ θ := by
  linarith [charRho_sub_charE ν P₀ E₀ ρ₀ θ]

/-- Speed-of-light propagation bound $|\rho(\rho_0, \theta) - \rho_0| \le |\theta|$ along every
characteristic. -/
theorem abs_charRho_sub_le (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    |charRho ν P₀ E₀ ρ₀ θ - ρ₀| ≤ |θ| := by
  have hdiff : Differentiable ℝ (charRho ν P₀ E₀ ρ₀) := fun t ↦
    (hasDerivAt_charRho ν P₀ E₀ ρ₀ t).differentiableAt
  have hlip : LipschitzWith 1 (charRho ν P₀ E₀ ρ₀) := by
    refine lipschitzWith_of_nnNorm_deriv_le hdiff fun t ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      (hasDerivAt_charRho ν P₀ E₀ ρ₀ t).deriv, NNReal.coe_one]
    exact (abs_relVelocity_lt_one _).le
  have hdist := hlip.dist_le_mul θ 0
  simpa [Real.dist_eq] using hdist

/-- Surjectivity of the characteristic time-$\theta$ map $\rho_0 \mapsto \rho(\rho_0, \theta)$ on
$\mathbb{R}$ when $\rho_0 \mapsto \rho(\rho_0, \theta)$ is continuous (follows from
$|\rho(\rho_0, \theta) - \rho_0| \le |\theta|$ by the intermediate value theorem). -/
theorem charRho_surjective_of_continuous {ν : ℝ} {P₀ E₀ : ℝ → ℝ} {θ : ℝ}
    (hcont : Continuous fun ρ₀ ↦ charRho ν P₀ E₀ ρ₀ θ) :
    Function.Surjective fun ρ₀ ↦ charRho ν P₀ E₀ ρ₀ θ := by
  intro r
  let f : ℝ → ℝ := fun ρ₀ ↦ charRho ν P₀ E₀ ρ₀ θ
  have hlo : f (r - |θ| - 1) ≤ r := by
    have hb := abs_charRho_sub_le ν P₀ E₀ (r - |θ| - 1) θ
    linarith [(abs_le.mp hb).2]
  have hhi : r ≤ f (r + |θ| + 1) := by
    have hb := abs_charRho_sub_le ν P₀ E₀ (r + |θ| + 1) θ
    linarith [(abs_le.mp hb).1]
  have hle : r - |θ| - 1 ≤ r + |θ| + 1 := by linarith [abs_nonneg θ]
  exact (intermediate_value_Icc hle hcont.continuousOn ⟨hlo, hhi⟩).imp fun x hx ↦ hx.2

/-- Energy dissipation derivative along characteristics:
$\frac{\mathrm{d}}{\mathrm{d}\theta} \mathcal{E}(P(\theta), E(\theta)) =
-2 \nu P(\theta) V(P(\theta))$. -/
theorem hasDerivAt_charEnergy_char (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    HasDerivAt (fun t ↦ charEnergy (charP ν P₀ E₀ ρ₀ t) (charE ν P₀ E₀ ρ₀ t))
      (-2 * ν * charP ν P₀ E₀ ρ₀ θ * relVelocity (charP ν P₀ E₀ ρ₀ θ)) θ := by
  have hfun : (fun t ↦ charEnergy (charP ν P₀ E₀ ρ₀ t) (charE ν P₀ E₀ ρ₀ t)) =
      fun t ↦ 2 * lorentzGamma (charP ν P₀ E₀ ρ₀ t) + charE ν P₀ E₀ ρ₀ t ^ 2 :=
    funext fun t ↦ by simp [charEnergy_apply, lorentzGamma_apply]
  rw [hfun]
  have hP := hasDerivAt_charP ν P₀ E₀ ρ₀ θ
  have hE := hasDerivAt_charE ν P₀ E₀ ρ₀ θ
  have hg := (hasDerivAt_lorentzGamma (charP ν P₀ E₀ ρ₀ θ)).comp θ hP
  have hE2 := hE.pow 2
  refine ((hg.const_mul 2).add hE2).congr_deriv ?_
  norm_num
  ring

/-- Monotonicity of characteristic energy for nonnegative collision rate $\nu \ge 0$:
$\mathcal{E}(P(\rho_0, \theta), E(\rho_0, \theta)) \le \mathcal{E}(P_0(\rho_0), E_0(\rho_0))$
for all $\theta \ge 0$. -/
theorem charEnergy_char_le {ν : ℝ} (hν : 0 ≤ ν) (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    charEnergy (charP ν P₀ E₀ ρ₀ θ) (charE ν P₀ E₀ ρ₀ θ) ≤ charEnergy (P₀ ρ₀) (E₀ ρ₀) := by
  let φ : ℝ → ℝ := fun t ↦ charEnergy (charP ν P₀ E₀ ρ₀ t) (charE ν P₀ E₀ ρ₀ t)
  have hnonpos : ∀ t, -2 * ν * charP ν P₀ E₀ ρ₀ t * relVelocity (charP ν P₀ E₀ ρ₀ t) ≤ 0 :=
    fun t ↦ by
      have hpv : 0 ≤ charP ν P₀ E₀ ρ₀ t * relVelocity (charP ν P₀ E₀ ρ₀ t) := by
        rw [relVelocity_eq_div_lorentzGamma, ← mul_div_assoc]
        exact div_nonneg (mul_self_nonneg _) (lorentzGamma_pos _).le
      nlinarith
  have hanti : AntitoneOn φ (Icc 0 θ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 θ)
      (fun t _ ↦ (hasDerivAt_charEnergy_char ν P₀ E₀ ρ₀ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_charEnergy_char ν P₀ E₀ ρ₀ t).differentiableAt.differentiableWithinAt)
      fun t _ ↦ ?_
    rw [(hasDerivAt_charEnergy_char ν P₀ E₀ ρ₀ t).deriv]
    exact hnonpos t
  have hle := hanti (left_mem_Icc.2 hθ) (right_mem_Icc.2 hθ) hθ
  simpa [φ] using hle

/-- Energy conservation $\mathcal{E}(P(\rho_0, \theta), E(\rho_0, \theta)) =
\mathcal{E}(P_0(\rho_0), E_0(\rho_0))$ in the collisionless case $\nu = 0$. -/
theorem charEnergy_char_zero (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    charEnergy (charP 0 P₀ E₀ ρ₀ θ) (charE 0 P₀ E₀ ρ₀ θ) = charEnergy (P₀ ρ₀) (E₀ ρ₀) := by
  let φ : ℝ → ℝ := fun t ↦ charEnergy (charP 0 P₀ E₀ ρ₀ t) (charE 0 P₀ E₀ ρ₀ t)
  have hdf : ∀ t, HasDerivAt φ 0 t := fun t ↦ by
    simpa [φ] using hasDerivAt_charEnergy_char 0 P₀ E₀ ρ₀ t
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hdf t).differentiableAt)
    (fun t ↦ (hdf t).deriv) θ 0
  simpa [φ] using hconst

/-- Lower curvature bound $K_-(P_0(\rho_0), E_0(\rho_0)) \le K(P_c(\rho_0, \theta))$ for $\nu \ge 0$
and $\theta \ge 0$. -/
theorem curvatureLower_le_relCurvature_char {ν : ℝ} (hν : 0 ≤ ν) (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    curvatureLower (P₀ ρ₀) (E₀ ρ₀) ≤ relCurvature (charP ν P₀ E₀ ρ₀ θ) :=
  curvatureLower_le_relCurvature_of_charEnergy_le (charEnergy_char_le hν P₀ E₀ ρ₀ hθ)

/-- Upper curvature bound $K(P_c(\rho_0, \theta)) \le 1$. -/
theorem relCurvature_char_le_one (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) :
    relCurvature (charP ν P₀ E₀ ρ₀ θ) ≤ 1 :=
  relCurvature_le_one _

/-- If $P_0$ and $E_0$ are $C^n$ ($1 \le n$, including $n = \infty$), then the global characteristic
flow $(\rho_0, \theta) \mapsto \mathrm{charFlow}(\nu, P_0, E_0, \rho_0, \theta)$ is jointly $C^n$
on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_charFlow {n : ℕ∞} (hn : 1 ≤ n) (ν : ℝ) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ n P₀) (hE₀ : ContDiff ℝ n E₀) :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ charFlow ν P₀ E₀ q.1 q.2) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ∞, n = m + 1 := by
    induction n using ENat.recTopCoe with
    | top => exact ⟨⊤, rfl⟩
    | coe k =>
      cases k with
      | zero => exact absurd hn (by simp)
      | succ k => exact ⟨k, by simp⟩
  have hflow_all : ContDiff ℝ (m + 1 : ℕ∞)
      (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
        ODE.globalSolution (plasmaCharField ν)
          (lipschitzWith_plasmaCharField ν).choose_spec p.1 p.2) :=
    ODE.contDiff_globalSolution (plasmaCharField ν)
      (lipschitzWith_plasmaCharField ν).choose_spec
      ((contDiff_plasmaCharField ν).of_le (by exact_mod_cast le_top))
  have hinit : ContDiff ℝ (m + 1 : ℕ∞) (fun q : ℝ × ℝ ↦ ((P₀ q.1, E₀ q.1, q.1), q.2)) :=
    ((hP₀.comp contDiff_fst).prodMk
      ((hE₀.comp contDiff_fst).prodMk contDiff_fst)).prodMk contDiff_snd
  exact hflow_all.comp hinit

theorem contDiff_charP {n : ℕ∞} (hn : 1 ≤ n) (ν : ℝ) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ n P₀) (hE₀ : ContDiff ℝ n E₀) :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ charP ν P₀ E₀ q.1 q.2) :=
  contDiff_fst.comp (contDiff_charFlow hn ν hP₀ hE₀)

theorem contDiff_charE {n : ℕ∞} (hn : 1 ≤ n) (ν : ℝ) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ n P₀) (hE₀ : ContDiff ℝ n E₀) :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ charE ν P₀ E₀ q.1 q.2) :=
  contDiff_fst.comp (contDiff_snd.comp (contDiff_charFlow hn ν hP₀ hE₀))

theorem contDiff_charRho {n : ℕ∞} (hn : 1 ≤ n) (ν : ℝ) {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ n P₀) (hE₀ : ContDiff ℝ n E₀) :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ charRho ν P₀ E₀ q.1 q.2) :=
  contDiff_snd.comp (contDiff_snd.comp (contDiff_charFlow hn ν hP₀ hE₀))

/-! ### Variational derivatives along characteristics and Riccati ODEs -/

/-- Spatial parameter derivative
$\widetilde{P}(\rho_0, \theta) = \partial_{\rho_0} P_c(\rho_0, \theta)$ along characteristics. -/
def charPTilde (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ :=
  partialRho (fun q ↦ charP ν P₀ E₀ q.1 q.2) ρ₀ θ

/-- Spatial parameter derivative
$\widetilde{E}(\rho_0, \theta) = \partial_{\rho_0} E_c(\rho_0, \theta)$ along characteristics. -/
def charETilde (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ :=
  partialRho (fun q ↦ charE ν P₀ E₀ q.1 q.2) ρ₀ θ

/-- Characteristic Jacobian $J(\rho_0, \theta) = \partial_{\rho_0} \rho_c(\rho_0, \theta)$. -/
def charJacobian (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ :=
  partialRho (fun q ↦ charRho ν P₀ E₀ q.1 q.2) ρ₀ θ

/-- Eulerian momentum gradient $Q_c = \widetilde{P} / J$ transported along the characteristic from
$\rho_0$. -/
def charQ (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ :=
  charPTilde ν P₀ E₀ ρ₀ θ / charJacobian ν P₀ E₀ ρ₀ θ

/-- Eulerian electric-field gradient $D_c = \widetilde{E} / J$ transported along the characteristic
from $\rho_0$. -/
def charD (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ θ : ℝ) : ℝ :=
  charETilde ν P₀ E₀ ρ₀ θ / charJacobian ν P₀ E₀ ρ₀ θ

theorem charPTilde_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    charPTilde ν P₀ E₀ = fun ρ₀ θ ↦ partialRho (fun q ↦ charP ν P₀ E₀ q.1 q.2) ρ₀ θ := by rfl

theorem charETilde_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    charETilde ν P₀ E₀ = fun ρ₀ θ ↦ partialRho (fun q ↦ charE ν P₀ E₀ q.1 q.2) ρ₀ θ := by rfl

theorem charJacobian_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    charJacobian ν P₀ E₀ = fun ρ₀ θ ↦ partialRho (fun q ↦ charRho ν P₀ E₀ q.1 q.2) ρ₀ θ := by
  rfl

theorem charQ_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    charQ ν P₀ E₀ = fun ρ₀ θ ↦ charPTilde ν P₀ E₀ ρ₀ θ / charJacobian ν P₀ E₀ ρ₀ θ := by rfl

theorem charD_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    charD ν P₀ E₀ = fun ρ₀ θ ↦ charETilde ν P₀ E₀ ρ₀ θ / charJacobian ν P₀ E₀ ρ₀ θ := by rfl

@[simp, grind =]
theorem charPTilde_zero (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    charPTilde ν P₀ E₀ ρ₀ 0 = deriv P₀ ρ₀ := by
  simp [charPTilde, partialRho_apply]

@[simp, grind =]
theorem charETilde_zero (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    charETilde ν P₀ E₀ ρ₀ 0 = deriv E₀ ρ₀ := by
  simp [charETilde, partialRho_apply]

/-- Differentiating Dawson's identity
$\rho_c(\rho_0, \theta) = \rho_0 - E_0(\rho_0) + E_c(\rho_0, \theta)$ yields
$J(\rho_0, \theta) = 1 - E_0'(\rho_0) + \widetilde{E}(\rho_0, \theta)$. -/
theorem charJacobian_eq_one_sub_deriv_add_charETilde {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (ρ₀ θ : ℝ) :
    charJacobian ν P₀ E₀ ρ₀ θ = 1 - deriv E₀ ρ₀ + charETilde ν P₀ E₀ ρ₀ θ := by
  have hE_diff : HasDerivAt (fun r ↦ charE ν P₀ E₀ r θ) (charETilde ν P₀ E₀ ρ₀ θ) ρ₀ :=
    (hasDerivAt_partialRho_of_differentiableAt
      (((contDiff_charE le_rfl ν hP₀ hE₀).differentiable one_ne_zero) (ρ₀, θ))).1
  have hE0_diff : DifferentiableAt ℝ E₀ ρ₀ := (hE₀.differentiable one_ne_zero) ρ₀
  have hsum : HasDerivAt (fun r ↦ r - E₀ r + charE ν P₀ E₀ r θ)
      (1 - deriv E₀ ρ₀ + charETilde ν P₀ E₀ ρ₀ θ) ρ₀ :=
    ((hasDerivAt_id ρ₀).sub hE0_diff.hasDerivAt).add hE_diff
  have hfun : (fun r ↦ r - E₀ r + charE ν P₀ E₀ r θ) = fun r ↦ charRho ν P₀ E₀ r θ :=
    funext fun r ↦ (charRho_eq_add_charE ν P₀ E₀ r θ).symm
  rw [hfun] at hsum
  simpa [charJacobian, partialRho_apply] using hsum.deriv

@[simp, grind =]
theorem charJacobian_zero {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (ρ₀ : ℝ) :
    charJacobian ν P₀ E₀ ρ₀ 0 = 1 := by
  rw [charJacobian_eq_one_sub_deriv_add_charETilde hP₀ hE₀ ρ₀ 0, charETilde_zero]
  ring

@[simp, grind =]
theorem charQ_zero {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (ρ₀ : ℝ) :
    charQ ν P₀ E₀ ρ₀ 0 = deriv P₀ ρ₀ := by
  rw [charQ_def]
  simp [charJacobian_zero hP₀ hE₀ ρ₀]

@[simp, grind =]
theorem charD_zero {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (ρ₀ : ℝ) :
    charD ν P₀ E₀ ρ₀ 0 = deriv E₀ ρ₀ := by
  rw [charD_def]
  simp [charJacobian_zero hP₀ hE₀ ρ₀]

/-- Variational ODEs for $\widetilde{P}$ and $\widetilde{E}$ along characteristics when $P_0, E_0$
are $C^2$. -/
theorem hasDerivAt_charPTilde_charETilde {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ θ : ℝ) :
    HasDerivAt (charPTilde ν P₀ E₀ ρ₀)
        (-charETilde ν P₀ E₀ ρ₀ θ - ν * charPTilde ν P₀ E₀ ρ₀ θ) θ ∧
      HasDerivAt (charETilde ν P₀ E₀ ρ₀)
        (relCurvature (charP ν P₀ E₀ ρ₀ θ) * charPTilde ν P₀ E₀ ρ₀ θ) θ := by
  have hPc2 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ charP ν P₀ E₀ q.1 q.2) :=
    contDiff_charP one_le_two ν hP₀ hE₀
  have hEc2 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ charE ν P₀ E₀ q.1 q.2) :=
    contDiff_charE one_le_two ν hP₀ hE₀
  have hP_mix := (hasDerivAt_partialRho_theta_of_contDiffAt (hPc2.contDiffAt (x := (ρ₀, θ)))).1
  have hE_mix := (hasDerivAt_partialRho_theta_of_contDiffAt (hEc2.contDiffAt (x := (ρ₀, θ)))).1
  have hPr : HasDerivAt (fun r ↦ charP ν P₀ E₀ r θ) (charPTilde ν P₀ E₀ ρ₀ θ) ρ₀ :=
    (hasDerivAt_partialRho_of_differentiableAt ((hPc2.differentiable two_ne_zero) (ρ₀, θ))).1
  have hEr : HasDerivAt (fun r ↦ charE ν P₀ E₀ r θ) (charETilde ν P₀ E₀ ρ₀ θ) ρ₀ :=
    (hasDerivAt_partialRho_of_differentiableAt ((hEc2.differentiable two_ne_zero) (ρ₀, θ))).1
  have hP_th : ∀ r, partialTheta (fun q ↦ charP ν P₀ E₀ q.1 q.2) r θ =
      -charE ν P₀ E₀ r θ - ν * charP ν P₀ E₀ r θ := fun r ↦ by
    rw [partialTheta_apply, (hasDerivAt_charP ν P₀ E₀ r θ).deriv]
  have hE_th : ∀ r, partialTheta (fun q ↦ charE ν P₀ E₀ q.1 q.2) r θ =
      relVelocity (charP ν P₀ E₀ r θ) := fun r ↦ by
    rw [partialTheta_apply, (hasDerivAt_charE ν P₀ E₀ r θ).deriv]
  have hP_rhs : HasDerivAt (fun r ↦ partialTheta (fun q ↦ charP ν P₀ E₀ q.1 q.2) r θ)
      (-charETilde ν P₀ E₀ ρ₀ θ - ν * charPTilde ν P₀ E₀ ρ₀ θ) ρ₀ :=
    (hEr.neg.sub (hPr.const_mul ν)).congr_of_eventuallyEq (.of_forall fun r ↦ hP_th r)
  have hE_rhs : HasDerivAt (fun r ↦ partialTheta (fun q ↦ charE ν P₀ E₀ q.1 q.2) r θ)
      (relCurvature (charP ν P₀ E₀ ρ₀ θ) * charPTilde ν P₀ E₀ ρ₀ θ) ρ₀ := by
    have h1 : HasDerivAt (fun r ↦ relVelocity (charP ν P₀ E₀ r θ))
        (relCurvature (charP ν P₀ E₀ ρ₀ θ) * charPTilde ν P₀ E₀ ρ₀ θ) ρ₀ := by
      simpa [Function.comp_def] using (hasDerivAt_relVelocity (charP ν P₀ E₀ ρ₀ θ)).comp ρ₀ hPr
    exact h1.congr_of_eventuallyEq (.of_forall fun r ↦ hE_th r)
  rw [partialRho_apply, hP_rhs.deriv] at hP_mix
  rw [partialRho_apply, hE_rhs.deriv] at hE_mix
  exact ⟨hP_mix, hE_mix⟩

/-- Variational ODE for the characteristic Jacobian:
$\frac{\mathrm{d}}{\mathrm{d}\theta} J(\rho_0, \theta) =
K(P_c(\rho_0, \theta)) \widetilde{P}(\rho_0, \theta)$. -/
theorem hasDerivAt_charJacobian {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ θ : ℝ) :
    HasDerivAt (charJacobian ν P₀ E₀ ρ₀)
      (relCurvature (charP ν P₀ E₀ ρ₀ θ) * charPTilde ν P₀ E₀ ρ₀ θ) θ := by
  have heq : charJacobian ν P₀ E₀ ρ₀ = fun t ↦ 1 - deriv E₀ ρ₀ + charETilde ν P₀ E₀ ρ₀ t :=
    funext fun t ↦ charJacobian_eq_one_sub_deriv_add_charETilde
      (hP₀.of_le one_le_two) (hE₀.of_le one_le_two) ρ₀ t
  rw [heq]
  exact (hasDerivAt_charPTilde_charETilde hP₀ hE₀ ρ₀ θ).2.const_add (1 - deriv E₀ ρ₀)

/-- Conservation of $(1 - D) / Q$ along characteristics, expressed in cleared-denominator form as
$\widetilde{E}(\rho_0, \theta) - J(\rho_0, \theta) = E_0'(\rho_0) - 1$. -/
theorem charETilde_sub_charJacobian {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) (ρ₀ θ : ℝ) :
    charETilde ν P₀ E₀ ρ₀ θ - charJacobian ν P₀ E₀ ρ₀ θ = deriv E₀ ρ₀ - 1 := by
  linarith [charJacobian_eq_one_sub_deriv_add_charETilde (ν := ν) hP₀ hE₀ ρ₀ θ]

/-- Away from $J(\rho_0, \theta) = 0$, the Eulerian momentum gradient $Q_c = \widetilde{P} / J$
satisfies the Riccati-type characteristic ODE
$\frac{\mathrm{d}Q_c}{\mathrm{d}\theta} = -\nu Q_c - D_c - K(P_c) Q_c^2$. -/
theorem hasDerivAt_charQ {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ θ : ℝ)
    (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0) :
    HasDerivAt (charQ ν P₀ E₀ ρ₀)
      (-ν * charQ ν P₀ E₀ ρ₀ θ - charD ν P₀ E₀ ρ₀ θ -
        relCurvature (charP ν P₀ E₀ ρ₀ θ) * charQ ν P₀ E₀ ρ₀ θ ^ 2) θ := by
  obtain ⟨hPt, -⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ θ
  have hJt := hasDerivAt_charJacobian (ν := ν) hP₀ hE₀ ρ₀ θ
  have hdiv := hPt.div hJt hJ
  have hfun : charQ ν P₀ E₀ ρ₀ = fun t ↦ charPTilde ν P₀ E₀ ρ₀ t / charJacobian ν P₀ E₀ ρ₀ t :=
    funext fun t ↦ charQ_def ν P₀ E₀ ▸ rfl
  rw [hfun]
  convert hdiv using 1
  simp only [charD_def]
  field_simp [hJ]
  ring

/-- Away from $J(\rho_0, \theta) = 0$, the Eulerian electric-field gradient
$D_c = \widetilde{E} / J$ satisfies
$\frac{\mathrm{d}D_c}{\mathrm{d}\theta} = K(P_c)(1 - D_c) Q_c$. -/
theorem hasDerivAt_charD {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) (ρ₀ θ : ℝ)
    (hJ : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0) :
    HasDerivAt (charD ν P₀ E₀ ρ₀)
      (relCurvature (charP ν P₀ E₀ ρ₀ θ) * (1 - charD ν P₀ E₀ ρ₀ θ) *
        charQ ν P₀ E₀ ρ₀ θ) θ := by
  obtain ⟨-, hEt⟩ := hasDerivAt_charPTilde_charETilde (ν := ν) hP₀ hE₀ ρ₀ θ
  have hJt := hasDerivAt_charJacobian (ν := ν) hP₀ hE₀ ρ₀ θ
  have hdiv := hEt.div hJt hJ
  have hfun : charD ν P₀ E₀ ρ₀ =
      fun t ↦ charETilde ν P₀ E₀ ρ₀ t / charJacobian ν P₀ E₀ ρ₀ t :=
    funext fun t ↦ charD_def ν P₀ E₀ ▸ rfl
  rw [hfun]
  convert hdiv using 1
  simp only [charQ_def]
  field_simp [hJ]

/-! ### Characteristic pullback, blow-up obstruction, and classical solution reconstruction -/

/-- Any $C^1$ solution $(P, E)$ on $\mathbb{R} \times [0, T]$ (with $T \ge 0$) pulls back along
the global characteristic flow to $(\mathrm{charP}, \mathrm{charE})$ on $[0, T]$. -/
theorem eq_char_of_isC1PlasmaSolution_Icc {ν : ℝ} {P₀ E₀ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {P E : ℝ × ℝ → ℝ} (hsol : IsC1PlasmaSolution ν P₀ E₀ (Icc 0 T) P E)
    (ρ₀ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 T) :
    P (charRho ν P₀ E₀ ρ₀ θ, θ) = charP ν P₀ E₀ ρ₀ θ ∧
      E (charRho ν P₀ E₀ ρ₀ θ, θ) = charE ν P₀ E₀ ρ₀ θ := by
  rw [isC1PlasmaSolution_iff] at hsol
  obtain ⟨-, hPc1, hEc1, hinit, hder⟩ := hsol
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · have hθ0 : θ = 0 := by linarith [hθ.1, hθ.2]
    subst hθ0
    simp [hinit ρ₀]
  have huniq : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hTpos
  let Kset : Set (ℝ × ℝ) := closedBall ρ₀ (T + 1) ×ˢ Icc 0 T
  have hK_compact : IsCompact Kset := (isCompact_closedBall ρ₀ (T + 1)).prod isCompact_Icc
  have hK_sub : Kset ⊆ univ ×ˢ Icc 0 T := fun q hq ↦ ⟨trivial, hq.2⟩
  have huniq_univ : UniqueDiffOn ℝ (univ ×ˢ Icc 0 T) :=
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod huniq
  have hfd_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ fderivWithin ℝ P (univ ×ˢ Icc 0 T) q ((1 : ℝ), (0 : ℝ)))
      (univ ×ˢ Icc 0 T) :=
    (ContDiffOn.continuousOn_fderivWithin_apply (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ)
      hPc1 huniq_univ le_rfl).comp
      (continuousOn_id.prodMk (continuousOn_const (c := ((1 : ℝ), (0 : ℝ)))))
      (fun q hq ↦ ⟨hq, trivial⟩)
  have hnorm_cont : ContinuousOn (fun q ↦ |fderivWithin ℝ P (univ ×ˢ Icc 0 T) q (1, 0)|) Kset :=
    (continuous_abs.comp_continuousOn hfd_cont).mono hK_sub
  have hK_ne : Kset.Nonempty := ⟨(ρ₀, 0), mem_closedBall_self (by positivity),
    left_mem_Icc.2 hT⟩
  obtain ⟨qmax, -, hqmax⟩ := hK_compact.exists_isMaxOn hK_ne hnorm_cont
  let M : ℝ≥0 := ⟨|fderivWithin ℝ P (univ ×ˢ Icc 0 T) qmax (1, 0)|, abs_nonneg _⟩
  let v : ℝ → ℝ → ℝ := fun t x ↦ relVelocity (P (x, t))
  have hv_lip : ∀ t ∈ Icc 0 T, LipschitzOnWith M (v t) (closedBall ρ₀ (T + 1)) := by
    intro t ht
    have hP_diff : DifferentiableOn ℝ (fun x ↦ P (x, t)) (closedBall ρ₀ (T + 1)) := fun x _ ↦
      (hder x t ht).1.differentiableAt.differentiableWithinAt
    have hP_bound : ∀ x ∈ closedBall ρ₀ (T + 1),
        ‖fderivWithin ℝ (fun y ↦ P (y, t)) (closedBall ρ₀ (T + 1)) x‖ ≤ (M : ℝ) := by
      intro x hx
      have hda : HasDerivAt (fun y ↦ P (y, t)) (partialRho P x t) x := (hder x t ht).1
      have huniq_ball : UniqueDiffWithinAt ℝ (closedBall ρ₀ (T + 1)) x := by
        rw [Real.closedBall_eq_Icc] at hx ⊢
        exact uniqueDiffOn_Icc (by linarith) x hx
      have hfd_eq : fderivWithin ℝ (fun y ↦ P (y, t)) (closedBall ρ₀ (T + 1)) x =
          ContinuousLinearMap.toSpanSingleton ℝ (partialRho P x t) :=
        hda.hasFDerivAt.hasFDerivWithinAt.fderivWithin huniq_ball
      rw [hfd_eq, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
      have hpt : (x, t) ∈ Kset := ⟨hx, ht⟩
      have hmax : |fderivWithin ℝ P (univ ×ˢ Icc 0 T) (x, t) (1, 0)| ≤ (M : ℝ) := hqmax hpt
      have hslice : HasDerivWithinAt (fun y : ℝ ↦ (y, t)) (1, 0) univ x :=
        HasDerivAt.hasDerivWithinAt ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
      have hmaps : MapsTo (fun y : ℝ ↦ (y, t)) univ (univ ×ˢ Icc 0 T) :=
        fun _ _ ↦ ⟨trivial, ht⟩
      have hdf := (hPc1.differentiableOn one_ne_zero (x, t) ⟨trivial, ht⟩).hasFDerivWithinAt
      have hda' : HasDerivAt (fun y ↦ P (y, t))
          (fderivWithin ℝ P (univ ×ˢ Icc 0 T) (x, t) (1, 0)) x :=
        hasDerivWithinAt_univ.mp (hdf.comp_hasDerivWithinAt x hslice hmaps)
      have hpr_eq : partialRho P x t = fderivWithin ℝ P (univ ×ˢ Icc 0 T) (x, t) (1, 0) := by
        rw [partialRho_apply, hda'.deriv]
      rwa [hpr_eq]
    have hP_lip : LipschitzOnWith M (fun x ↦ P (x, t)) (closedBall ρ₀ (T + 1)) :=
      (convex_closedBall ρ₀ (T + 1)).lipschitzOnWith_of_nnNorm_fderivWithin_le hP_diff hP_bound
    have h1 : LipschitzOnWith (1 * M) (v t) (closedBall ρ₀ (T + 1)) :=
      lipschitzWith_relVelocity.comp_lipschitzOnWith hP_lip
    simpa [one_mul] using h1
  have hv_cont : ∀ x ∈ closedBall ρ₀ (T + 1), ContinuousOn (v · x) (Icc 0 T) := by
    intro x _
    have hmap : MapsTo (fun t ↦ (x, t)) (Icc 0 T) (univ ×ˢ Icc 0 T) := fun t ht ↦ ⟨trivial, ht⟩
    exact contDiff_relVelocity.continuous.comp_continuousOn
      (hPc1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hmap)
  have hv_norm : ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall ρ₀ (T + 1), ‖v t x‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    intro t _ x _
    rw [Real.norm_eq_abs, NNReal.coe_one]
    exact (abs_relVelocity_lt_one _).le
  have hpl : IsPicardLindelof v (⟨0, left_mem_Icc.2 hT⟩ : Icc 0 T) ρ₀
      ⟨T + 1, by positivity⟩ 0 1 M :=
    { lipschitzOnWith := hv_lip
      continuousOn := hv_cont
      norm_le := hv_norm
      mul_max_le := by
        change ((1 : ℝ≥0) : ℝ) * max (T - 0) (0 - 0) ≤ (T + 1) - 0
        rw [NNReal.coe_one, one_mul, sub_zero, sub_self, max_eq_left hT]
        linarith }
  obtain ⟨r, hr0, hr_der⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let f : ℝ → ℝ × ℝ × ℝ := fun t ↦ (P (r t, t), E (r t, t), r t)
  have hf_cont : ContinuousOn f (Icc 0 T) := by
    have hrc : ContinuousOn r (Icc 0 T) := fun t ht ↦ (hr_der t ht).continuousWithinAt
    have hmap : MapsTo (fun t ↦ (r t, t)) (Icc 0 T) (univ ×ˢ Icc 0 T) := fun t ht ↦ ⟨trivial, ht⟩
    exact (hPc1.continuousOn.comp (hrc.prodMk continuousOn_id) hmap).prodMk
      ((hEc1.continuousOn.comp (hrc.prodMk continuousOn_id) hmap).prodMk hrc)
  have hf_der : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (plasmaCharField ν (f t)) (Ici t) t := by
    intro t ht
    have ht_icc : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have hrt : HasDerivWithinAt r (relVelocity (P (r t, t))) (Icc 0 T) t := hr_der t ht_icc
    obtain ⟨-, -, hPt, hEt⟩ := hder (r t) t ht_icc
    have hP_comp := hasDerivWithinAt_comp_curve_of_contDiffOn huniq hPc1 ht_icc hrt hPt
    have hE_comp := hasDerivWithinAt_comp_curve_of_contDiffOn huniq hEc1 ht_icc hrt hEt
    have hIcc_nhds : Icc 0 T ∈ 𝓝[Ici t] t := by
      rw [mem_nhdsWithin]
      refine ⟨Iio T, isOpen_Iio, ht.2, fun y hy ↦ ⟨le_trans ht.1 hy.2, le_of_lt hy.1⟩⟩
    have hP_ici : HasDerivWithinAt (fun τ ↦ P (r τ, τ))
        (-E (r t, t) - ν * P (r t, t)) (Ici t) t := by
      refine (hP_comp.mono_of_mem_nhdsWithin hIcc_nhds).congr_deriv ?_
      ring
    have hE_ici : HasDerivWithinAt (fun τ ↦ E (r τ, τ))
        (relVelocity (P (r t, t))) (Ici t) t := by
      refine (hE_comp.mono_of_mem_nhdsWithin hIcc_nhds).congr_deriv ?_
      ring
    have hr_ici : HasDerivWithinAt r (relVelocity (P (r t, t))) (Ici t) t :=
      hrt.mono_of_mem_nhdsWithin hIcc_nhds
    exact hP_ici.prodMk (hE_ici.prodMk hr_ici)
  let g : ℝ → ℝ × ℝ × ℝ := fun t ↦ charFlow ν P₀ E₀ ρ₀ t
  have hg_cont : ContinuousOn g (Icc 0 T) := fun t _ ↦
    (hasDerivAt_charFlow ν P₀ E₀ ρ₀ t).continuousAt.continuousWithinAt
  have hg_der : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (plasmaCharField ν (g t)) (Ici t) t :=
    fun t _ ↦ (hasDerivAt_charFlow ν P₀ E₀ ρ₀ t).hasDerivWithinAt
  have hfg0 : f 0 = g 0 := by
    simp [f, g, hr0, hinit ρ₀, charFlow]
  have heq := ODE_solution_unique (fun _ ↦ (lipschitzWith_plasmaCharField ν).choose_spec)
    hf_cont hf_der hg_cont hg_der hfg0 hθ
  have hr_eq : r θ = charRho ν P₀ E₀ ρ₀ θ := congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.2) heq
  have hP_eq : P (r θ, θ) = charP ν P₀ E₀ ρ₀ θ := congrArg Prod.fst heq
  have hE_eq : E (r θ, θ) = charE ν P₀ E₀ ρ₀ θ := congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) heq
  rw [← hr_eq]
  exact ⟨hP_eq, hE_eq⟩

/-- Gradient blow-up obstruction: if $P_0, E_0 \in C^1(\mathbb{R})$ and the characteristic
Jacobian $J(\rho_0, T)$ vanishes at some $(\rho_0, T)$ with $T \ge 0$, yet
$\partial_{\rho_0} P_c(\rho_0, T) \ne 0$ or $\partial_{\rho_0} E_c(\rho_0, T) \ne 0$ (which holds
automatically when $E_0'(\rho_0) \ne 1$, since $\widetilde{E} - J = E_0' - 1$), then no $C^1$
solution of the Eulerian Cauchy problem can exist on $\mathbb{R} \times [0, T]$. -/
theorem not_isC1PlasmaSolution_of_charJacobian_eq_zero {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 1 P₀) (hE₀ : ContDiff ℝ 1 E₀) {ρ₀ T : ℝ} (hT : 0 ≤ T)
    (hJ : charJacobian ν P₀ E₀ ρ₀ T = 0)
    (hne : charPTilde ν P₀ E₀ ρ₀ T ≠ 0 ∨ charETilde ν P₀ E₀ ρ₀ T ≠ 0) :
    ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution ν P₀ E₀ (Icc 0 T) P E := by
  rintro ⟨P, E, hsol⟩
  have hsol' := hsol
  rw [isC1PlasmaSolution_iff] at hsol'
  obtain ⟨-, -, -, -, hder⟩ := hsol'
  have heq : ∀ r, P (charRho ν P₀ E₀ r T, T) = charP ν P₀ E₀ r T ∧
      E (charRho ν P₀ E₀ r T, T) = charE ν P₀ E₀ r T := fun r ↦
    eq_char_of_isC1PlasmaSolution_Icc hT hsol r (right_mem_Icc.2 hT)
  have hρ_diff : HasDerivAt (fun r ↦ charRho ν P₀ E₀ r T) (charJacobian ν P₀ E₀ ρ₀ T) ρ₀ :=
    (hasDerivAt_partialRho_of_differentiableAt
      (((contDiff_charRho le_rfl ν hP₀ hE₀).differentiable one_ne_zero) (ρ₀, T))).1
  have hP_diff : HasDerivAt (fun r ↦ charP ν P₀ E₀ r T) (charPTilde ν P₀ E₀ ρ₀ T) ρ₀ :=
    (hasDerivAt_partialRho_of_differentiableAt
      (((contDiff_charP le_rfl ν hP₀ hE₀).differentiable one_ne_zero) (ρ₀, T))).1
  have hE_diff : HasDerivAt (fun r ↦ charE ν P₀ E₀ r T) (charETilde ν P₀ E₀ ρ₀ T) ρ₀ :=
    (hasDerivAt_partialRho_of_differentiableAt
      (((contDiff_charE le_rfl ν hP₀ hE₀).differentiable one_ne_zero) (ρ₀, T))).1
  have hP_comp : HasDerivAt (fun r ↦ charP ν P₀ E₀ r T)
      (partialRho P (charRho ν P₀ E₀ ρ₀ T) T * charJacobian ν P₀ E₀ ρ₀ T) ρ₀ := by
    have hcomp := (hder (charRho ν P₀ E₀ ρ₀ T) T (right_mem_Icc.2 hT)).1.comp ρ₀ hρ_diff
    exact hcomp.congr_of_eventuallyEq (.of_forall fun r ↦ (heq r).1.symm)
  have hE_comp : HasDerivAt (fun r ↦ charE ν P₀ E₀ r T)
      (partialRho E (charRho ν P₀ E₀ ρ₀ T) T * charJacobian ν P₀ E₀ ρ₀ T) ρ₀ := by
    have hcomp := (hder (charRho ν P₀ E₀ ρ₀ T) T (right_mem_Icc.2 hT)).2.1.comp ρ₀ hρ_diff
    exact hcomp.congr_of_eventuallyEq (.of_forall fun r ↦ (heq r).2.symm)
  have hPt0 : charPTilde ν P₀ E₀ ρ₀ T = 0 := by
    simpa [hJ] using hP_diff.unique hP_comp
  have hEt0 : charETilde ν P₀ E₀ ρ₀ T = 0 := by
    simpa [hJ] using hE_diff.unique hE_comp
  rcases hne with hPne | hEne
  · exact hPne hPt0
  · exact hEne hEt0

/-- On $\mathbb{R} \times [0, T)$ (with $0 < T$), if $P_0, E_0 \in C^2(\mathbb{R})$ and the
characteristic Jacobian $J(\rho_0, \theta)$ is strictly positive for all $\rho_0 \in \mathbb{R}$
and $\theta \in [0, T)$, then there exists a classical $C^2$ solution $(P, E)$ of the reduced
Cauchy problem on $\mathbb{R} \times [0, T)$ whose values and spatial gradients along
characteristics are given by `charP`, `charE`, `charQ`, and `charD`. -/
theorem exists_classicalPlasmaSolution_Ico_of_charJacobian_pos {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀) {T : ℝ} (hT : 0 < T)
    (hJ : ∀ ρ₀, ∀ θ ∈ Ico 0 T, 0 < charJacobian ν P₀ E₀ ρ₀ θ) :
    ∃ P E : ℝ × ℝ → ℝ, IsClassicalPlasmaSolution ν P₀ E₀ (Ico 0 T) P E ∧
      ∀ ρ₀, ∀ θ ∈ Ico 0 T,
        P (charRho ν P₀ E₀ ρ₀ θ, θ) = charP ν P₀ E₀ ρ₀ θ ∧
        E (charRho ν P₀ E₀ ρ₀ θ, θ) = charE ν P₀ E₀ ρ₀ θ ∧
        partialRho P (charRho ν P₀ E₀ ρ₀ θ) θ = charQ ν P₀ E₀ ρ₀ θ ∧
        partialRho E (charRho ν P₀ E₀ ρ₀ θ) θ = charD ν P₀ E₀ ρ₀ θ := by
  classical
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le one_le_two
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le one_le_two
  have hJ_pos_all : ∀ ρ₀, ∀ θ ∈ Ioo (-1 : ℝ) T,
      θ ∈ Ico 0 T → 0 < charJacobian ν P₀ E₀ ρ₀ θ := fun ρ₀ θ _ hθ ↦ hJ ρ₀ θ hθ
  -- Step 1: For each `θ ∈ Ico 0 T`, `ρ₀ ↦ charRho ν P₀ E₀ ρ₀ θ` is strictly increasing and
  -- surjective on `ℝ`, hence bijective; let `σ θ : ℝ → ℝ` be its inverse, and set
  -- `Φ (ρ₀, θ) = (charRho ν P₀ E₀ ρ₀ θ, θ)`.
  have hρ_strict : ∀ θ ∈ Ico 0 T, StrictMono fun ρ₀ ↦ charRho ν P₀ E₀ ρ₀ θ := by
    intro θ hθ
    refine strictMono_of_deriv_pos fun ρ₀ ↦ ?_
    have hda : HasDerivAt (fun r ↦ charRho ν P₀ E₀ r θ) (charJacobian ν P₀ E₀ ρ₀ θ) ρ₀ :=
      (hasDerivAt_partialRho_of_differentiableAt
        (((contDiff_charRho le_rfl ν hP₀1 hE₀1).differentiable one_ne_zero) (ρ₀, θ))).1
    rw [hda.deriv]
    exact hJ ρ₀ θ hθ
  have hρ_surj : ∀ θ ∈ Ico 0 T, Function.Surjective fun ρ₀ ↦ charRho ν P₀ E₀ ρ₀ θ := by
    intro θ hθ
    refine charRho_surjective_of_continuous ?_
    exact (contDiff_charRho le_rfl ν hP₀1 hE₀1).continuous.comp
      (continuous_id.prodMk continuous_const)
  let σ : ℝ → ℝ → ℝ := fun θ ρ ↦
    if hθ : θ ∈ Ico 0 T then
      Function.surjInv (hρ_surj θ hθ) ρ
    else ρ
  have hσ_right : ∀ θ ∈ Ico 0 T, ∀ ρ, charRho ν P₀ E₀ (σ θ ρ) θ = ρ := by
    intro θ hθ ρ
    have hσeq : σ θ ρ = Function.surjInv (hρ_surj θ hθ) ρ := by
      dsimp only [σ]
      split_ifs
      rfl
    rw [hσeq]
    exact Function.surjInv_eq (hρ_surj θ hθ) ρ
  have hσ_left : ∀ θ ∈ Ico 0 T, ∀ ρ₀, σ θ (charRho ν P₀ E₀ ρ₀ θ) = ρ₀ := by
    intro θ hθ ρ₀
    exact (hρ_strict θ hθ).injective (hσ_right θ hθ (charRho ν P₀ E₀ ρ₀ θ))
  let P : ℝ × ℝ → ℝ := fun q ↦ charP ν P₀ E₀ (σ q.2 q.1) q.2
  let E : ℝ × ℝ → ℝ := fun q ↦ charE ν P₀ E₀ (σ q.2 q.1) q.2
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (charRho ν P₀ E₀ q.1 q.2, q.2)
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (σ q.2 q.1, q.2)
  have hΦ_c2 : ContDiff ℝ 2 Φ :=
    (contDiff_charRho one_le_two ν hP₀ hE₀).prodMk contDiff_snd
  have hΦ_fderiv : ∀ ρ₀ θ,
      fderiv ℝ Φ (ρ₀, θ) (1, 0) = (charJacobian ν P₀ E₀ ρ₀ θ, 0) ∧
      fderiv ℝ Φ (ρ₀, θ) (0, 1) = (relVelocity (charP ν P₀ E₀ ρ₀ θ), 1) := by
    intro ρ₀ θ
    have hdiff : DifferentiableAt ℝ Φ (ρ₀, θ) := (hΦ_c2.differentiable two_ne_zero) (ρ₀, θ)
    have h1 := (hasDerivAt_partialRho_of_differentiableAt hdiff.fst).2
    have h2 := (hasDerivAt_partialTheta_of_differentiableAt hdiff.fst).2
    have hρ_th : partialTheta (fun q ↦ charRho ν P₀ E₀ q.1 q.2) ρ₀ θ =
        relVelocity (charP ν P₀ E₀ ρ₀ θ) := by
      rw [partialTheta_apply, (hasDerivAt_charRho ν P₀ E₀ ρ₀ θ).deriv]
    have hΦ_deriv : HasFDerivAt Φ
        ((fderiv ℝ (fun q : ℝ × ℝ ↦ charRho ν P₀ E₀ q.1 q.2) (ρ₀, θ)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) (ρ₀, θ) :=
      hdiff.fst.hasFDerivAt.prodMk hasFDerivAt_snd
    have hfd_eq := hΦ_deriv.fderiv
    constructor
    · rw [hfd_eq, ContinuousLinearMap.prod_apply]
      ext
      · exact h1
      · simp
    · rw [hfd_eq, ContinuousLinearMap.prod_apply]
      ext
      · exact h2.trans hρ_th
      · simp
  have hΨ_loc : ∀ ρ, ∀ θ ∈ Ico 0 T, ∃ Θ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Θ : ℝ × ℝ → ℝ × ℝ) = Φ ∧
      (ρ, θ) ∈ Θ.target ∧
      Θ.symm (ρ, θ) = (σ θ ρ, θ) ∧
      ContDiffOn ℝ 2 Θ.symm Θ.target ∧
      Set.EqOn Ψ Θ.symm ((univ ×ˢ Ico 0 T) ∩ Θ.target) := by
    intro ρ θ hθ
    let ρ₀ := σ θ ρ
    have hJ0 : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0 := (hJ ρ₀ θ hθ).ne'
    let J := charJacobian ν P₀ E₀ ρ₀ θ
    let V0 := relVelocity (charP ν P₀ E₀ ρ₀ θ)
    let eLin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun v ↦ (J * v.1 + V0 * v.2, v.2)
        map_add' := fun u v ↦ by
          ext
          · simp; ring
          · simp
        map_smul' := fun c v ↦ by
          ext
          · simp; ring
          · simp
        invFun := fun w ↦ ((w.1 - V0 * w.2) / J, w.2)
        left_inv := fun v ↦ by
          ext
          · dsimp only
            rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hJ0]
          · rfl
        right_inv := fun w ↦ by
          ext
          · dsimp only
            rw [mul_div_cancel₀ _ hJ0, sub_add_cancel]
          · rfl }
    let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      eLin.toContinuousLinearEquiv
    have he_eq : (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ Φ (ρ₀, θ) := by
      ext
      · simp [(hΦ_fderiv ρ₀ θ).1, e, eLin, J, V0]
      · simp [(hΦ_fderiv ρ₀ θ).1, e, eLin, J, V0]
      · simp [(hΦ_fderiv ρ₀ θ).2, e, eLin, J, V0]
      · simp [(hΦ_fderiv ρ₀ θ).2, e, eLin, J, V0]
    obtain ⟨Θ, hΘ_eq, hmem_src, -, hΘ_c2⟩ :=
      TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ_c2.contDiffOn isOpen_univ
        (mem_univ (ρ₀, θ)) one_le_two he_eq
    have hΦ_pt : Φ (ρ₀, θ) = (ρ, θ) := by
      simp [Φ, ρ₀, hσ_right θ hθ ρ]
    have hmem_tgt : (ρ, θ) ∈ Θ.target := by
      rw [← hΦ_pt, ← hΘ_eq]
      exact Θ.map_source hmem_src
    have hsymm_pt : Θ.symm (ρ, θ) = (ρ₀, θ) := by
      rw [← hΦ_pt, ← hΘ_eq]
      exact Θ.left_inv hmem_src
    have heqOn : Set.EqOn Ψ Θ.symm ((univ ×ˢ Ico 0 T) ∩ Θ.target) := by
      intro q hq
      have hqt : q.2 ∈ Ico 0 T := hq.1.2
      have hq_tgt : q ∈ Θ.target := hq.2
      have hΦ_symm : Φ (Θ.symm q) = q := by
        have htr := Θ.right_inv hq_tgt
        have hfun : (Θ : ℝ × ℝ → ℝ × ℝ) (Θ.symm q) = Φ (Θ.symm q) := congrFun hΘ_eq (Θ.symm q)
        exact hfun.symm.trans htr
      have h2 : (Θ.symm q).2 = q.2 := by
        have h := congrArg Prod.snd hΦ_symm
        simpa [Φ] using h
      have h1 : charRho ν P₀ E₀ (Θ.symm q).1 q.2 = q.1 := by
        have h := congrArg Prod.fst hΦ_symm
        simpa [Φ, h2] using h
      have h1' : (Θ.symm q).1 = σ q.2 q.1 := by
        rw [← h1, hσ_left q.2 hqt]
      ext <;> simp [Ψ, h1', h2]
    exact ⟨Θ, hΘ_eq, hmem_tgt, hsymm_pt, hΘ_c2, heqOn⟩
  have hΨ_c2 : ContDiffOn ℝ 2 Ψ (univ ×ˢ Ico 0 T) := by
    intro q hq
    obtain ⟨Θ, -, hmem_tgt, -, hΘ_c2, heqOn⟩ := hΨ_loc q.1 q.2 hq.2
    have hcda : ContDiffWithinAt ℝ 2 Θ.symm (univ ×ˢ Ico 0 T) q :=
      (hΘ_c2.contDiffAt (Θ.open_target.mem_nhds hmem_tgt)).contDiffWithinAt
    have hev : Ψ =ᶠ[𝓝[univ ×ˢ Ico 0 T] q] Θ.symm := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Θ.open_target.mem_nhds hmem_tgt] with y hy hy_mem
      exact heqOn ⟨hy_mem, hy⟩
    exact hcda.congr_of_eventuallyEq hev (heqOn ⟨hq, hmem_tgt⟩)
  have hP_c2 : ContDiffOn ℝ 2 P (univ ×ˢ Ico 0 T) := by
    have hP_eq : P = (fun q : ℝ × ℝ ↦ charP ν P₀ E₀ q.1 q.2) ∘ Ψ := funext fun q ↦ rfl
    rw [hP_eq]
    exact (contDiff_charP one_le_two ν hP₀ hE₀).comp_contDiffOn hΨ_c2
  have hE_c2 : ContDiffOn ℝ 2 E (univ ×ˢ Ico 0 T) := by
    have hE_eq : E = (fun q : ℝ × ℝ ↦ charE ν P₀ E₀ q.1 q.2) ∘ Ψ := funext fun q ↦ rfl
    rw [hE_eq]
    exact (contDiff_charE one_le_two ν hP₀ hE₀).comp_contDiffOn hΨ_c2
  have hP_der : ∀ ρ, ∀ θ ∈ Ico 0 T,
      HasDerivAt (fun r ↦ P (r, θ)) (charQ ν P₀ E₀ (σ θ ρ) θ) ρ ∧
      HasDerivAt (fun r ↦ E (r, θ)) (charD ν P₀ E₀ (σ θ ρ) θ) ρ ∧
      HasDerivWithinAt (fun t ↦ P (ρ, t))
        (-relVelocity (P (ρ, θ)) * charQ ν P₀ E₀ (σ θ ρ) θ - E (ρ, θ) - ν * P (ρ, θ))
        (Ico 0 T) θ ∧
      HasDerivWithinAt (fun t ↦ E (ρ, t))
        (-relVelocity (P (ρ, θ)) * charD ν P₀ E₀ (σ θ ρ) θ + relVelocity (P (ρ, θ)))
        (Ico 0 T) θ := by
    intro ρ θ hθ
    obtain ⟨Θ, hΘ_eq, hmem_tgt, hsymm_pt, hΘ_c2, heqOn⟩ := hΨ_loc ρ θ hθ
    let ρ₀ := σ θ ρ
    have hΘ_diff : DifferentiableAt ℝ Θ.symm (ρ, θ) :=
      (hΘ_c2.contDiffAt (Θ.open_target.mem_nhds hmem_tgt)).differentiableAt two_ne_zero
    have hΦ_diff : DifferentiableAt ℝ Φ (ρ₀, θ) :=
      (hΦ_c2.differentiable two_ne_zero) (ρ₀, θ)
    have hcomp_id : Φ ∘ Θ.symm =ᶠ[𝓝 (ρ, θ)] id :=
      eventually_of_mem (Θ.open_target.mem_nhds hmem_tgt) fun y hy ↦ by
        simp [← hΘ_eq, Θ.right_inv hy]
    have hchain : (fderiv ℝ Φ (ρ₀, θ)).comp (fderiv ℝ Θ.symm (ρ, θ)) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      have hc := (hsymm_pt ▸ hΦ_diff.hasFDerivAt).comp (ρ, θ) hΘ_diff.hasFDerivAt
      rw [hsymm_pt] at hc
      exact (hc.congr_of_eventuallyEq hcomp_id.symm).unique (hasFDerivAt_id (ρ, θ))
    have hΘ_10 : fderiv ℝ Θ.symm (ρ, θ) (1, 0) = ((charJacobian ν P₀ E₀ ρ₀ θ)⁻¹, 0) := by
      set u := fderiv ℝ Θ.symm (ρ, θ) (1, 0)
      have hu : fderiv ℝ Φ (ρ₀, θ) u = (1, 0) := by
        simpa [u] using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ ↦ L (1, 0)) hchain
      have huv : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have hfu : fderiv ℝ Φ (ρ₀, θ) u =
          u.1 • fderiv ℝ Φ (ρ₀, θ) (1, 0) + u.2 • fderiv ℝ Φ (ρ₀, θ) (0, 1) := by
        conv_lhs => rw [huv]
        rw [map_add, map_smul, map_smul]
      rw [hfu, (hΦ_fderiv ρ₀ θ).1, (hΦ_fderiv ρ₀ θ).2] at hu
      have hu2 : u.2 = 0 := by simpa using congrArg Prod.snd hu
      have hu1 : u.1 * charJacobian ν P₀ E₀ ρ₀ θ = 1 := by
        have := congrArg Prod.fst hu
        simpa [hu2] using this
      ext
      · exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hu1)
      · exact hu2
    have hΘ_01 : fderiv ℝ Θ.symm (ρ, θ) (0, 1) =
        (-relVelocity (charP ν P₀ E₀ ρ₀ θ) / charJacobian ν P₀ E₀ ρ₀ θ, 1) := by
      set u := fderiv ℝ Θ.symm (ρ, θ) (0, 1)
      have hu : fderiv ℝ Φ (ρ₀, θ) u = (0, 1) := by
        simpa [u] using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ ↦ L (0, 1)) hchain
      have huv : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      have hfu : fderiv ℝ Φ (ρ₀, θ) u =
          u.1 • fderiv ℝ Φ (ρ₀, θ) (1, 0) + u.2 • fderiv ℝ Φ (ρ₀, θ) (0, 1) := by
        conv_lhs => rw [huv]
        rw [map_add, map_smul, map_smul]
      rw [hfu, (hΦ_fderiv ρ₀ θ).1, (hΦ_fderiv ρ₀ θ).2] at hu
      have hu2 : u.2 = 1 := by simpa using congrArg Prod.snd hu
      have hu1 : u.1 * charJacobian ν P₀ E₀ ρ₀ θ + relVelocity (charP ν P₀ E₀ ρ₀ θ) = 0 := by
        have := congrArg Prod.fst hu
        simpa [hu2] using this
      have hJ0 : charJacobian ν P₀ E₀ ρ₀ θ ≠ 0 := (hJ ρ₀ θ hθ).ne'
      ext
      · exact eq_div_of_mul_eq hJ0 (by linarith)
      · exact hu2
    have hP_char_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ charP ν P₀ E₀ q.1 q.2) (ρ₀, θ) :=
      ((contDiff_charP one_le_two ν hP₀ hE₀).differentiable two_ne_zero) (ρ₀, θ)
    have hE_char_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ charE ν P₀ E₀ q.1 q.2) (ρ₀, θ) :=
      ((contDiff_charE one_le_two ν hP₀ hE₀).differentiable two_ne_zero) (ρ₀, θ)
    have hP_f10 : fderiv ℝ (fun q : ℝ × ℝ ↦ charP ν P₀ E₀ q.1 q.2) (ρ₀, θ) (1, 0) =
        charPTilde ν P₀ E₀ ρ₀ θ :=
      (hasDerivAt_partialRho_of_differentiableAt hP_char_diff).2
    have hP_f01 : fderiv ℝ (fun q : ℝ × ℝ ↦ charP ν P₀ E₀ q.1 q.2) (ρ₀, θ) (0, 1) =
        -charE ν P₀ E₀ ρ₀ θ - ν * charP ν P₀ E₀ ρ₀ θ := by
      rw [(hasDerivAt_partialTheta_of_differentiableAt hP_char_diff).2, partialTheta_apply,
        (hasDerivAt_charP ν P₀ E₀ ρ₀ θ).deriv]
    have hE_f10 : fderiv ℝ (fun q : ℝ × ℝ ↦ charE ν P₀ E₀ q.1 q.2) (ρ₀, θ) (1, 0) =
        charETilde ν P₀ E₀ ρ₀ θ :=
      (hasDerivAt_partialRho_of_differentiableAt hE_char_diff).2
    have hE_f01 : fderiv ℝ (fun q : ℝ × ℝ ↦ charE ν P₀ E₀ q.1 q.2) (ρ₀, θ) (0, 1) =
        relVelocity (charP ν P₀ E₀ ρ₀ θ) := by
      rw [(hasDerivAt_partialTheta_of_differentiableAt hE_char_diff).2, partialTheta_apply,
        (hasDerivAt_charE ν P₀ E₀ ρ₀ θ).deriv]
    have hP_comp_diff :=
      (hsymm_pt ▸ hP_char_diff.hasFDerivAt).comp (ρ, θ) hΘ_diff.hasFDerivAt
    have hE_comp_diff :=
      (hsymm_pt ▸ hE_char_diff.hasFDerivAt).comp (ρ, θ) hΘ_diff.hasFDerivAt
    have hP_r_ev : (fun r ↦ P (r, θ)) =ᶠ[𝓝 ρ]
        fun r ↦ charP ν P₀ E₀ (Θ.symm (r, θ)).1 (Θ.symm (r, θ)).2 := by
      have hcont : ContinuousAt (fun r : ℝ ↦ (r, θ)) ρ :=
        continuousAt_id.prodMk continuousAt_const
      refine (hcont.eventually (Θ.open_target.mem_nhds hmem_tgt)).mono fun r hr ↦ ?_
      have heq := heqOn ⟨⟨trivial, hθ⟩, hr⟩
      simp [P, Ψ, ← heq]
    have hE_r_ev : (fun r ↦ E (r, θ)) =ᶠ[𝓝 ρ]
        fun r ↦ charE ν P₀ E₀ (Θ.symm (r, θ)).1 (Θ.symm (r, θ)).2 := by
      have hcont : ContinuousAt (fun r : ℝ ↦ (r, θ)) ρ :=
        continuousAt_id.prodMk continuousAt_const
      refine (hcont.eventually (Θ.open_target.mem_nhds hmem_tgt)).mono fun r hr ↦ ?_
      have heq := heqOn ⟨⟨trivial, hθ⟩, hr⟩
      simp [E, Ψ, ← heq]
    have hP_t_ev : (fun t ↦ P (ρ, t)) =ᶠ[𝓝[Ico 0 T] θ]
        fun t ↦ charP ν P₀ E₀ (Θ.symm (ρ, t)).1 (Θ.symm (ρ, t)).2 := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      have hcont : ContinuousAt (fun t : ℝ ↦ (ρ, t)) θ :=
        continuousAt_const.prodMk continuousAt_id
      refine (hcont.eventually (Θ.open_target.mem_nhds hmem_tgt)).mono fun t ht ht_mem ↦ ?_
      have heq := heqOn ⟨⟨trivial, ht_mem⟩, ht⟩
      simp [P, Ψ, ← heq]
    have hE_t_ev : (fun t ↦ E (ρ, t)) =ᶠ[𝓝[Ico 0 T] θ]
        fun t ↦ charE ν P₀ E₀ (Θ.symm (ρ, t)).1 (Θ.symm (ρ, t)).2 := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      have hcont : ContinuousAt (fun t : ℝ ↦ (ρ, t)) θ :=
        continuousAt_const.prodMk continuousAt_id
      refine (hcont.eventually (Θ.open_target.mem_nhds hmem_tgt)).mono fun t ht ht_mem ↦ ?_
      have heq := heqOn ⟨⟨trivial, ht_mem⟩, ht⟩
      simp [E, Ψ, ← heq]
    have hslice_r : HasDerivAt (fun r : ℝ ↦ (r, θ)) (1, 0) ρ :=
      (hasDerivAt_id ρ).prodMk (hasDerivAt_const ρ θ)
    have hslice_t : HasDerivWithinAt (fun t : ℝ ↦ (ρ, t)) (0, 1) (Ico 0 T) θ :=
      (hasDerivWithinAt_const θ (Ico 0 T) ρ).prodMk (hasDerivWithinAt_id θ (Ico 0 T))
    have hmaps_t : MapsTo (fun t : ℝ ↦ (ρ, t)) (Ico 0 T) univ := fun _ _ ↦ trivial
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hda := (hP_comp_diff.comp_hasDerivAt ρ hslice_r).congr_of_eventuallyEq hP_r_ev
      refine hda.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply]
      rw [hsymm_pt, hΘ_10]
      have h10 : ((charJacobian ν P₀ E₀ ρ₀ θ)⁻¹, (0 : ℝ)) =
          (charJacobian ν P₀ E₀ ρ₀ θ)⁻¹ • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [h10, map_smul, smul_eq_mul, hP_f10]
      simp only [charQ_def, ρ₀]
      ring
    · have hda := (hE_comp_diff.comp_hasDerivAt ρ hslice_r).congr_of_eventuallyEq hE_r_ev
      refine hda.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply]
      rw [hsymm_pt, hΘ_10]
      have h10 : ((charJacobian ν P₀ E₀ ρ₀ θ)⁻¹, (0 : ℝ)) =
          (charJacobian ν P₀ E₀ ρ₀ θ)⁻¹ • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [h10, map_smul, smul_eq_mul, hE_f10]
      simp only [charD_def, ρ₀]
      ring
    · have hda := ((hP_comp_diff.hasFDerivWithinAt.comp_hasDerivWithinAt θ hslice_t
        hmaps_t)).congr_of_eventuallyEq hP_t_ev (by simp [P, hsymm_pt])
      refine hda.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply]
      rw [hsymm_pt, hΘ_01]
      have h01 : (-relVelocity (charP ν P₀ E₀ ρ₀ θ) / charJacobian ν P₀ E₀ ρ₀ θ, (1 : ℝ)) =
          (-relVelocity (charP ν P₀ E₀ ρ₀ θ) / charJacobian ν P₀ E₀ ρ₀ θ) • ((1 : ℝ), (0 : ℝ)) +
            ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [h01, map_add, map_smul, smul_eq_mul, hP_f10, hP_f01]
      simp only [P, E, ρ₀, charQ_def]
      ring
    · have hda := ((hE_comp_diff.hasFDerivWithinAt.comp_hasDerivWithinAt θ hslice_t
        hmaps_t)).congr_of_eventuallyEq hE_t_ev (by simp [E, hsymm_pt])
      refine hda.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply]
      rw [hsymm_pt, hΘ_01]
      have h01 : (-relVelocity (charP ν P₀ E₀ ρ₀ θ) / charJacobian ν P₀ E₀ ρ₀ θ, (1 : ℝ)) =
          (-relVelocity (charP ν P₀ E₀ ρ₀ θ) / charJacobian ν P₀ E₀ ρ₀ θ) • ((1 : ℝ), (0 : ℝ)) +
            ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [h01, map_add, map_smul, smul_eq_mul, hE_f10, hE_f01]
      simp only [P, ρ₀, charD_def]
      ring
  refine ⟨P, E, ?_, ?_⟩
  · rw [isClassicalPlasmaSolution_iff, isC1PlasmaSolution_iff]
    refine ⟨hP_c2, hE_c2, left_mem_Ico.2 hT, hP_c2.of_le one_le_two,
        hE_c2.of_le one_le_two, ?_, ?_⟩
    · intro ρ
      have h0 : (0 : ℝ) ∈ Ico 0 T := left_mem_Ico.2 hT
      have hσ0 : σ 0 ρ = ρ := by simpa using hσ_left 0 h0 ρ
      simp [P, E, hσ0]
    · intro ρ θ hθ
      obtain ⟨hPr, hEr, hPt, hEt⟩ := hP_der ρ θ hθ
      have hPr' : HasDerivAt (fun r ↦ P (r, θ)) (partialRho P ρ θ) ρ := by
        simpa [partialRho_apply, hPr.deriv] using hPr
      have hEr' : HasDerivAt (fun r ↦ E (r, θ)) (partialRho E ρ θ) ρ := by
        simpa [partialRho_apply, hEr.deriv] using hEr
      have hq_eq : partialRho P ρ θ = charQ ν P₀ E₀ (σ θ ρ) θ := by
        rw [partialRho_apply, hPr.deriv]
      have hd_eq : partialRho E ρ θ = charD ν P₀ E₀ (σ θ ρ) θ := by
        rw [partialRho_apply, hEr.deriv]
      rw [← hq_eq] at hPt
      rw [← hd_eq] at hEt
      exact ⟨hPr', hEr', hPt, hEt⟩
  · intro ρ₀ θ hθ
    have hσc := hσ_left θ hθ ρ₀
    obtain ⟨hPr, hEr, -, -⟩ := hP_der (charRho ν P₀ E₀ ρ₀ θ) θ hθ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [P, hσc]
    · simp [E, hσc]
    · rw [partialRho_apply, hPr.deriv, hσc]
    · rw [partialRho_apply, hEr.deriv, hσc]

/-- Global-in-time version of `exists_classicalPlasmaSolution_Ico_of_charJacobian_pos`: if
$P_0, E_0 \in C^2(\mathbb{R})$ and the characteristic Jacobian $J(\rho_0, \theta)$ stays strictly
positive for all $\rho_0 \in \mathbb{R}$ and $\theta \ge 0$, then there exists a global classical
$C^2$ solution $(P, E)$ on $\mathbb{R} \times [0, \infty)$. -/
theorem exists_classicalPlasmaSolution_Ici_of_charJacobian_pos {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    (hJ : ∀ ρ₀, ∀ θ ≥ 0, 0 < charJacobian ν P₀ E₀ ρ₀ θ) :
    ∃ P E : ℝ × ℝ → ℝ, IsClassicalPlasmaSolution ν P₀ E₀ (Ici 0) P E ∧
      ∀ ρ₀, ∀ θ ≥ 0,
        P (charRho ν P₀ E₀ ρ₀ θ, θ) = charP ν P₀ E₀ ρ₀ θ ∧
        E (charRho ν P₀ E₀ ρ₀ θ, θ) = charE ν P₀ E₀ ρ₀ θ ∧
        partialRho P (charRho ν P₀ E₀ ρ₀ θ) θ = charQ ν P₀ E₀ ρ₀ θ ∧
        partialRho E (charRho ν P₀ E₀ ρ₀ θ) θ = charD ν P₀ E₀ ρ₀ θ := by
  classical
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le one_le_two
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le one_le_two
  have hρ_strict : ∀ θ ≥ 0, StrictMono fun ρ₀ ↦ charRho ν P₀ E₀ ρ₀ θ := fun θ hθ ↦
    strictMono_of_deriv_pos fun ρ₀ ↦ by
      have hda : HasDerivAt (fun r ↦ charRho ν P₀ E₀ r θ) (charJacobian ν P₀ E₀ ρ₀ θ) ρ₀ :=
        (hasDerivAt_partialRho_of_differentiableAt
          (((contDiff_charRho le_rfl ν hP₀1 hE₀1).differentiable one_ne_zero) (ρ₀, θ))).1
      rw [hda.deriv]
      exact hJ ρ₀ θ hθ
  have hρ_surj : ∀ θ ≥ 0, Function.Surjective fun ρ₀ ↦ charRho ν P₀ E₀ ρ₀ θ := fun θ _ ↦
    charRho_surjective_of_continuous
      ((contDiff_charRho le_rfl ν hP₀1 hE₀1).continuous.comp
        (continuous_id.prodMk continuous_const))
  let σ : ℝ → ℝ → ℝ := fun θ ρ ↦
    if hθ : 0 ≤ θ then Function.surjInv (hρ_surj θ hθ) ρ else ρ
  have hσ_right : ∀ θ ≥ 0, ∀ ρ, charRho ν P₀ E₀ (σ θ ρ) θ = ρ := fun θ hθ ρ ↦ by
    have hσeq : σ θ ρ = Function.surjInv (hρ_surj θ hθ) ρ := by
      dsimp only [σ]
      split_ifs with h
      · rfl
      · exact absurd hθ h
    rw [hσeq]
    exact Function.surjInv_eq (hρ_surj θ hθ) ρ
  have hσ_left : ∀ θ ≥ 0, ∀ ρ₀, σ θ (charRho ν P₀ E₀ ρ₀ θ) = ρ₀ := fun θ hθ ρ₀ ↦
    (hρ_strict θ hθ).injective (hσ_right θ hθ (charRho ν P₀ E₀ ρ₀ θ))
  let P : ℝ × ℝ → ℝ := fun q ↦ charP ν P₀ E₀ (σ q.2 q.1) q.2
  let E : ℝ × ℝ → ℝ := fun q ↦ charE ν P₀ E₀ (σ q.2 q.1) q.2
  have hlocal : ∀ T > 0, ∃ P_T E_T : ℝ × ℝ → ℝ,
      IsClassicalPlasmaSolution ν P₀ E₀ (Ico 0 T) P_T E_T ∧
      ∀ ρ, ∀ θ ∈ Ico 0 T, P_T (ρ, θ) = P (ρ, θ) ∧ E_T (ρ, θ) = E (ρ, θ) ∧
        partialRho P_T ρ θ = charQ ν P₀ E₀ (σ θ ρ) θ ∧
        partialRho E_T ρ θ = charD ν P₀ E₀ (σ θ ρ) θ := by
    intro T hT
    obtain ⟨P_T, E_T, hsol_T, hchar_T⟩ := exists_classicalPlasmaSolution_Ico_of_charJacobian_pos
      hP₀ hE₀ hT (fun ρ₀ θ hθ ↦ hJ ρ₀ θ hθ.1)
    refine ⟨P_T, E_T, hsol_T, fun ρ θ hθ ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hchar_T (σ θ ρ) θ hθ
    rw [hσ_right θ hθ.1 ρ] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hP_c2 : ContDiffOn ℝ 2 P (univ ×ˢ Ici 0) := by
    intro q hq
    have hq0 : 0 ≤ q.2 := hq.2
    have hT : 0 < q.2 + 1 := by linarith
    obtain ⟨P_T, E_T, hsol_T, hagree⟩ := hlocal (q.2 + 1) hT
    rw [isClassicalPlasmaSolution_iff] at hsol_T
    have hPT_c2 : ContDiffOn ℝ 2 P_T (univ ×ˢ Ico 0 (q.2 + 1)) := hsol_T.1
    have hmem : q ∈ univ ×ˢ Ico 0 (q.2 + 1) := ⟨trivial, hq0, lt_add_one q.2⟩
    have hcda : ContDiffWithinAt ℝ 2 P_T (univ ×ˢ Ici 0) q :=
      (hPT_c2 q hmem).mono_of_mem_nhdsWithin (by
        rw [mem_nhdsWithin]
        refine ⟨univ ×ˢ Iio (q.2 + 1), isOpen_univ.prod isOpen_Iio, ⟨trivial, lt_add_one q.2⟩,
          fun p hp ↦ ⟨trivial, hp.2.2, hp.1.2⟩⟩)
    have hev : P =ᶠ[𝓝[univ ×ˢ Ici 0] q] P_T := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds
        (show q ∈ univ ×ˢ Iio (q.2 + 1) from ⟨trivial, lt_add_one q.2⟩)] with p hp hp_mem
      exact (hagree p.1 p.2 ⟨hp_mem.2, hp.2⟩).1.symm
    exact hcda.congr_of_eventuallyEq hev ((hagree q.1 q.2 ⟨hq0, lt_add_one q.2⟩).1.symm)
  have hE_c2 : ContDiffOn ℝ 2 E (univ ×ˢ Ici 0) := by
    intro q hq
    have hq0 : 0 ≤ q.2 := hq.2
    have hT : 0 < q.2 + 1 := by linarith
    obtain ⟨P_T, E_T, hsol_T, hagree⟩ := hlocal (q.2 + 1) hT
    rw [isClassicalPlasmaSolution_iff] at hsol_T
    have hET_c2 : ContDiffOn ℝ 2 E_T (univ ×ˢ Ico 0 (q.2 + 1)) := hsol_T.2.1
    have hmem : q ∈ univ ×ˢ Ico 0 (q.2 + 1) := ⟨trivial, hq0, lt_add_one q.2⟩
    have hcda : ContDiffWithinAt ℝ 2 E_T (univ ×ˢ Ici 0) q :=
      (hET_c2 q hmem).mono_of_mem_nhdsWithin (by
        rw [mem_nhdsWithin]
        refine ⟨univ ×ˢ Iio (q.2 + 1), isOpen_univ.prod isOpen_Iio, ⟨trivial, lt_add_one q.2⟩,
          fun p hp ↦ ⟨trivial, hp.2.2, hp.1.2⟩⟩)
    have hev : E =ᶠ[𝓝[univ ×ˢ Ici 0] q] E_T := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds
        (show q ∈ univ ×ˢ Iio (q.2 + 1) from ⟨trivial, lt_add_one q.2⟩)] with p hp hp_mem
      exact (hagree p.1 p.2 ⟨hp_mem.2, hp.2⟩).2.1.symm
    exact hcda.congr_of_eventuallyEq hev ((hagree q.1 q.2 ⟨hq0, lt_add_one q.2⟩).2.1.symm)
  refine ⟨P, E, ?_, ?_⟩
  · rw [isClassicalPlasmaSolution_iff, isC1PlasmaSolution_iff]
    refine ⟨hP_c2, hE_c2, self_mem_Ici, hP_c2.of_le one_le_two,
        hE_c2.of_le one_le_two, ?_, ?_⟩
    · intro ρ
      have hσ0 : σ 0 ρ = ρ := by simpa using hσ_left 0 le_rfl ρ
      simp [P, E, hσ0]
    · intro ρ θ hθ
      have hθ0 : 0 ≤ θ := hθ
      have hT : 0 < θ + 1 := by linarith
      obtain ⟨P_T, E_T, hsol_T, hagree⟩ := hlocal (θ + 1) hT
      rw [isClassicalPlasmaSolution_iff, isC1PlasmaSolution_iff] at hsol_T
      have hθ_ico : θ ∈ Ico 0 (θ + 1) := ⟨hθ0, by linarith⟩
      obtain ⟨hPr, hEr, hPt, hEt⟩ := hsol_T.2.2.2.2.2.2 ρ θ hθ_ico
      have hPr_eq : (fun r ↦ P (r, θ)) = fun r ↦ P_T (r, θ) :=
        funext fun r ↦ (hagree r θ hθ_ico).1.symm
      have hEr_eq : (fun r ↦ E (r, θ)) = fun r ↦ E_T (r, θ) :=
        funext fun r ↦ (hagree r θ hθ_ico).2.1.symm
      have hpr_P : partialRho P ρ θ = partialRho P_T ρ θ := by
        simp only [partialRho_apply, hPr_eq]
      have hpr_E : partialRho E ρ θ = partialRho E_T ρ θ := by
        simp only [partialRho_apply, hEr_eq]
      have hIco_nhds : Ico 0 (θ + 1) ∈ 𝓝[Ici 0] θ := by
        rw [mem_nhdsWithin]
        exact ⟨Iio (θ + 1), isOpen_Iio, lt_add_one θ, fun t ht ↦ ⟨ht.2, ht.1⟩⟩
      have hPt_ev : (fun t ↦ P (ρ, t)) =ᶠ[𝓝[Ici 0] θ] fun t ↦ P_T (ρ, t) := by
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [isOpen_Iio.mem_nhds (by linarith : θ < θ + 1)] with t ht ht0
        exact (hagree ρ t ⟨ht0, ht⟩).1.symm
      have hEt_ev : (fun t ↦ E (ρ, t)) =ᶠ[𝓝[Ici 0] θ] fun t ↦ E_T (ρ, t) := by
        rw [EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [isOpen_Iio.mem_nhds (by linarith : θ < θ + 1)] with t ht ht0
        exact (hagree ρ t ⟨ht0, ht⟩).2.1.symm
      have hPt' : HasDerivWithinAt (fun t ↦ P (ρ, t))
          (-relVelocity (P (ρ, θ)) * partialRho P ρ θ - E (ρ, θ) - ν * P (ρ, θ)) (Ici 0) θ := by
        have h1 := (hPt.mono_of_mem_nhdsWithin hIco_nhds).congr_of_eventuallyEq hPt_ev
          (hagree ρ θ hθ_ico).1.symm
        have hval := hagree ρ θ hθ_ico
        refine h1.congr_deriv ?_
        rw [hpr_P, hval.1, hval.2.1]
      have hEt' : HasDerivWithinAt (fun t ↦ E (ρ, t))
          (-relVelocity (P (ρ, θ)) * partialRho E ρ θ + relVelocity (P (ρ, θ))) (Ici 0) θ := by
        have h1 := (hEt.mono_of_mem_nhdsWithin hIco_nhds).congr_of_eventuallyEq hEt_ev
          (hagree ρ θ hθ_ico).2.1.symm
        have hval := hagree ρ θ hθ_ico
        refine h1.congr_deriv ?_
        rw [hpr_E, hval.1]
      exact ⟨by simpa [hPr_eq, hpr_P] using hPr, by simpa [hEr_eq, hpr_E] using hEr, hPt', hEt'⟩
  · intro ρ₀ θ hθ
    have hθ0 : 0 ≤ θ := hθ
    have hT : 0 < θ + 1 := by linarith
    obtain ⟨P_T, E_T, -, hagree⟩ := hlocal (θ + 1) hT
    have hθ_ico : θ ∈ Ico 0 (θ + 1) := ⟨hθ0, by linarith⟩
    have hσc := hσ_left θ hθ ρ₀
    have hag := hagree (charRho ν P₀ E₀ ρ₀ θ) θ hθ_ico
    have hPr_eq : (fun r ↦ P (r, θ)) = fun r ↦ P_T (r, θ) :=
      funext fun r ↦ (hagree r θ hθ_ico).1.symm
    have hEr_eq : (fun r ↦ E (r, θ)) = fun r ↦ E_T (r, θ) :=
      funext fun r ↦ (hagree r θ hθ_ico).2.1.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [P, hσc]
    · simp [E, hσc]
    · simp only [partialRho_apply, hPr_eq]
      rw [← partialRho_apply, hag.2.2.1, hσc]
    · simp only [partialRho_apply, hEr_eq]
      rw [← partialRho_apply, hag.2.2.2, hσc]

end Papers.arxiv_2103_11685

end

end
