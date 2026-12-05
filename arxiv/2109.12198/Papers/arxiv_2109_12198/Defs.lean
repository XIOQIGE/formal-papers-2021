module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Lekang, Andrew Lamperski,
   "Wasserstein Contraction Bounds on Closed Convex Domains with Applications to Stochastic
   Adaptive Control", arXiv:2109.12198, https://arxiv.org/abs/2109.12198. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneEquation.ErrorBound
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Definitions and Auxiliary Metric Constructions for Reflected SDE Contraction

This module formalizes the geometric notation, domain diameters, optimal-transport distances, and
auxiliary radial metric functions from Sections 2 and 3 of Lekang and Lamperski,
*Wasserstein Contraction Bounds on Closed Convex Domains with Applications to Stochastic Adaptive
Control* (`arXiv:2109.12198v1`).

## Main declarations

* `Papers.arxiv_2109_12198.mem_normalCone_iff_inner_sub_le_zero`,
  `Papers.arxiv_2109_12198.minSingularValue_mul_norm_le_adjoint`:
  normal-cone sign convention and Hilbert-adjoint lower bound for
  `MonotoneEquation.minSingularValue (G : E →L[ℝ] E)` (`σ_min(G) * ‖u‖ ≤ ‖G† u‖`).
* `Papers.arxiv_2109_12198.lyapunovPairDiam`, `Papers.arxiv_2109_12198.ballPairDiam`:
  pairwise diameters $R_1$ and $R_2$ from Section 3.B.
* `Papers.arxiv_2109_12198.auxH`, `Papers.arxiv_2109_12198.auxVarphi`,
  `Papers.arxiv_2109_12198.auxPhi`, `Papers.arxiv_2109_12198.auxXi`,
  `Papers.arxiv_2109_12198.auxBeta`, `Papers.arxiv_2109_12198.auxG`,
  `Papers.arxiv_2109_12198.auxF`, `Papers.arxiv_2109_12198.auxFExt`,
  `Papers.arxiv_2109_12198.auxGamma`, `Papers.arxiv_2109_12198.contractionRate`:
  chain of definitions for $h, \varphi, \Phi, \xi, \beta, g, f, \gamma$, and the exponential rate
  $a = \min\{\lambda, \xi \sigma_{\min}(G)^2, \beta \sigma_{\min}(G)^2\} / 2$.
* `Papers.arxiv_2109_12198.paperMetric`:
  the literal display metric $\rho(x, y)$ from Section 3.D using $\mathscr{V}(x) \lor \phi(M)$.
* `Papers.arxiv_2109_12198.metricWassersteinEDist`,
  `Papers.arxiv_2109_12198.metricWassersteinOneEDist`,
  `Papers.arxiv_2109_12198.metricWassersteinOneDist`:
  metric-induced $q$-Wasserstein and $1$-Wasserstein distances built on `TauCeti.transportCost` and
  bridged to `TauCeti.wassersteinEDist`.

## Source correspondence

* `absIntroNotation.tex`, Eq. `\label{normalCone}`:
  inner product, adjoint, `Optimization.normalCone` sign bridge, `Optimization.metricProj`.
* `general.tex`, Section 3.B–3.D, Eqs. `\label{eq:wassersteinDef}`, and Theorem
  `\label{thm:genContraction}`:
  `lyapunovPairDiam`, `ballPairDiam`, `auxH`, `auxVarphi`, `auxPhi`, `auxXi`, `auxBeta`, `auxG`,
  `auxF`, `auxFExt`, `auxGamma`, `contractionRate`, `paperMetric`, `metricWassersteinEDist`,
  `metricWassersteinOneEDist`, `metricWassersteinOneDist`.

## Formalization Notes

In `general.tex` lines 90–96 and `appendixGen.tex` lines 146–185 (`arXiv:2109.12198v1`):
(1) differentiating $e^{at}(\mathscr{V}(x_t) \lor \phi(M))$ omits
$+a\phi(M)\mathbf{1}_{\{\|x_t\| \le M\}}$; and
(2) applying Meyer–Itô to the convex kink $r \mapsto \max(r, \phi(M))$ yields a strictly positive
local-time term $+\frac{1}{2}\hat{L}_t^{\phi(M)}$ that does not vanish despite zero occupation time
at $\phi(M)$. Consequently, Part 2 of Theorem `\label{thm:genContraction}` (exponential
$W_{\rho}$-contraction at rate $a$) fails under all Section 3 hypotheses; see
`Papers/arxiv_2109_12198/Counterexamples.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_12198

open Filter MeasureTheory Optimization ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Normal-cone convention and minimum singular value of an invertible operator -/

section NotationAndSingularValue

variable {E : Type*} [NormedAddCommGroup E]

/-- Paper normal-cone sign equivalence: for `y ∈ 𝒳`, `v ∈ Optimization.normalCone 𝒳 y` holds if and
only if `⟪x - y, v⟫_ℝ ≤ 0` for every `x ∈ 𝒳`. -/
theorem mem_normalCone_iff_inner_sub_le_zero [InnerProductSpace ℝ E] {𝒳 : Set E} {y v : E}
    (hy : y ∈ 𝒳) :
    v ∈ Optimization.normalCone 𝒳 y ↔ ∀ x ∈ 𝒳, ⟪x - y, v⟫_ℝ ≤ 0 := by
  rw [Optimization.mem_normalCone_iff]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ⟨hy, fun x hx ↦ ?_⟩⟩
  · rw [real_inner_comm]; exact h.2 x hx
  · rw [real_inner_comm]; exact h x hx

/-- Hilbert-adjoint lower bound `σ_min(G) * ‖u‖ ≤ ‖G† u‖` for any `G : E ≃L[ℝ] E` on a real
Hilbert space, extending `MonotoneEquation.minSingularValue`. -/
theorem minSingularValue_mul_norm_le_adjoint [InnerProductSpace ℝ E] [CompleteSpace E]
    (G : E ≃L[ℝ] E) (u : E) :
    MonotoneEquation.minSingularValue (G : E →L[ℝ] E) * ‖u‖ ≤
      ‖ContinuousLinearMap.adjoint (G : E →L[ℝ] E) u‖ := by
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim u 0, norm_zero, mul_zero]; exact norm_nonneg _
  · rw [MonotoneEquation.minSingularValue_continuousLinearEquiv_eq_inv_opNorm_symm G]
    have hadj_inv :
        ContinuousLinearMap.adjoint (G.symm : E →L[ℝ] E)
          (ContinuousLinearMap.adjoint (G : E →L[ℝ] E) u) = u := by
      have hcomp :
          (ContinuousLinearMap.adjoint (G.symm : E →L[ℝ] E)).comp
            (ContinuousLinearMap.adjoint (G : E →L[ℝ] E)) = ContinuousLinearMap.id ℝ E := by
        rw [← ContinuousLinearMap.adjoint_comp]
        have hG : (G : E →L[ℝ] E).comp (G.symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
          ext x; simp
        rw [hG, ContinuousLinearMap.adjoint_id]
      exact DFunLike.congr_fun hcomp u
    have hop :
        ‖ContinuousLinearMap.adjoint (G.symm : E →L[ℝ] E)‖ = ‖(G.symm : E →L[ℝ] E)‖ :=
      ContinuousLinearMap.adjoint.norm_map _
    by_cases h0 : ‖(G.symm : E →L[ℝ] E)‖ = 0
    · rw [h0, inv_zero, zero_mul]; exact norm_nonneg _
    · have hpos : 0 < ‖(G.symm : E →L[ℝ] E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [inv_mul_le_iff₀ hpos, ← hop]
      calc
        ‖u‖ = ‖ContinuousLinearMap.adjoint (G.symm : E →L[ℝ] E)
                (ContinuousLinearMap.adjoint (G : E →L[ℝ] E) u)‖ := by rw [hadj_inv]
        _ ≤ ‖ContinuousLinearMap.adjoint (G.symm : E →L[ℝ] E)‖ *
              ‖ContinuousLinearMap.adjoint (G : E →L[ℝ] E) u‖ :=
          (ContinuousLinearMap.adjoint (G.symm : E →L[ℝ] E)).le_opNorm _

end NotationAndSingularValue

/-! ### 2. Sublevel-set pairwise diameters `R₁` and `R₂` -/

section SublevelDiameters

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Pairwise diameter `R₁ = sup {‖x - y‖ | x, y ∈ 𝒳, V(x) + V(y) ≤ 4C/λ}` of the Lyapunov
sublevel set on `𝒳 × 𝒳`. -/
def lyapunovPairDiam (𝒳 : Set E) (V : E → ℝ) (lam C : ℝ) : ℝ :=
  sSup ((fun p : E × E ↦ ‖p.1 - p.2‖) ''
    {p : E × E | p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒳 ∧ V p.1 + V p.2 ≤ 4 * C / lam})

theorem lyapunovPairDiam_def (𝒳 : Set E) (V : E → ℝ) (lam C : ℝ) :
    lyapunovPairDiam 𝒳 V lam C =
      sSup ((fun p : E × E ↦ ‖p.1 - p.2‖) ''
        {p : E × E | p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒳 ∧ V p.1 + V p.2 ≤ 4 * C / lam}) := by rfl

/-- Pairwise diameter `R₂ = sup {‖x - y‖ | x, y ∈ 𝒳, ‖x‖ ≤ M, ‖y‖ ≤ M}` of the bounded ball
slice of `𝒳 × 𝒳`. -/
def ballPairDiam (𝒳 : Set E) (M : ℝ) : ℝ :=
  sSup ((fun p : E × E ↦ ‖p.1 - p.2‖) ''
    {p : E × E | p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒳 ∧ ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M})

theorem ballPairDiam_def (𝒳 : Set E) (M : ℝ) :
    ballPairDiam 𝒳 M =
      sSup ((fun p : E × E ↦ ‖p.1 - p.2‖) ''
        {p : E × E | p.1 ∈ 𝒳 ∧ p.2 ∈ 𝒳 ∧ ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M}) := by rfl

end SublevelDiameters

/-! ### 3. Auxiliary functions `h, φ, Φ, ξ, β, g, f, γ`, rate `a`, and metrics -/

section AuxiliaryChain

/-- Auxiliary exponent `h(r) = σ_min⁻² * ((1/2) ∫_0^r s κ(s) ds + α M r)`. -/
def auxH (σMin α M : ℝ) (κ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 / σMin ^ 2) * ((1 / 2 : ℝ) * (∫ s in (0 : ℝ)..r, s * κ s) + α * M * r)

theorem auxH_def (σMin α M : ℝ) (κ : ℝ → ℝ) :
    auxH σMin α M κ = fun r ↦
      (1 / σMin ^ 2) * ((1 / 2 : ℝ) * (∫ s in (0 : ℝ)..r, s * κ s) + α * M * r) := by rfl

@[simp, grind =]
theorem auxH_apply (σMin α M : ℝ) (κ : ℝ → ℝ) (r : ℝ) :
    auxH σMin α M κ r =
      (1 / σMin ^ 2) * ((1 / 2 : ℝ) * (∫ s in (0 : ℝ)..r, s * κ s) + α * M * r) := by rfl

theorem auxH_zero (σMin α M : ℝ) (κ : ℝ → ℝ) : auxH σMin α M κ 0 = 0 := by
  simp [auxH_apply]

/-- Auxiliary weight `φ(r) = exp (-h(r))`. -/
def auxVarphi (σMin α M : ℝ) (κ : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (-auxH σMin α M κ r)

theorem auxVarphi_def (σMin α M : ℝ) (κ : ℝ → ℝ) :
    auxVarphi σMin α M κ = fun r ↦ Real.exp (-auxH σMin α M κ r) := by rfl

@[simp, grind =]
theorem auxVarphi_apply (σMin α M : ℝ) (κ : ℝ → ℝ) (r : ℝ) :
    auxVarphi σMin α M κ r = Real.exp (-auxH σMin α M κ r) := by rfl

theorem auxVarphi_zero (σMin α M : ℝ) (κ : ℝ → ℝ) : auxVarphi σMin α M κ 0 = 1 := by
  simp [auxVarphi_apply]

/-- Integrated weight `Φ(r) = ∫_0^r φ(s) ds`. -/
def auxPhi (σMin α M : ℝ) (κ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, auxVarphi σMin α M κ s

theorem auxPhi_def (σMin α M : ℝ) (κ : ℝ → ℝ) :
    auxPhi σMin α M κ = fun r ↦ ∫ s in (0 : ℝ)..r, auxVarphi σMin α M κ s := by rfl

@[simp, grind =]
theorem auxPhi_apply (σMin α M : ℝ) (κ : ℝ → ℝ) (r : ℝ) :
    auxPhi σMin α M κ r = ∫ s in (0 : ℝ)..r, auxVarphi σMin α M κ s := by rfl

theorem auxPhi_zero (σMin α M : ℝ) (κ : ℝ → ℝ) : auxPhi σMin α M κ 0 = 0 := by
  simp [auxPhi_apply]

/-- Constant `ξ = (∫_0^{R₁} φ(s)⁻¹ ds)⁻¹`. -/
def auxXi (σMin α M R₁ : ℝ) (κ : ℝ → ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..R₁, (auxVarphi σMin α M κ s)⁻¹)⁻¹

theorem auxXi_def (σMin α M R₁ : ℝ) (κ : ℝ → ℝ) :
    auxXi σMin α M R₁ κ = (∫ s in (0 : ℝ)..R₁, (auxVarphi σMin α M κ s)⁻¹)⁻¹ := by rfl

/-- Constant `β = (∫_0^{R₂} (Φ(s) / φ(s)) ds)⁻¹`. -/
def auxBeta (σMin α M R₂ : ℝ) (κ : ℝ → ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s)⁻¹

theorem auxBeta_def (σMin α M R₂ : ℝ) (κ : ℝ → ℝ) :
    auxBeta σMin α M R₂ κ =
      (∫ s in (0 : ℝ)..R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s)⁻¹ := by rfl

/-- Auxiliary density factor
`g(r) = 1 - (ξ/4) ∫_0^{min r R₁} φ(s)⁻¹ ds - (β/4) ∫_0^{min r R₂} (Φ(s)/φ(s)) ds`. -/
def auxG (σMin α M R₁ R₂ : ℝ) (κ : ℝ → ℝ) (r : ℝ) : ℝ :=
  1 - (auxXi σMin α M R₁ κ / 4) * (∫ s in (0 : ℝ)..min r R₁, (auxVarphi σMin α M κ s)⁻¹) -
    (auxBeta σMin α M R₂ κ / 4) *
      (∫ s in (0 : ℝ)..min r R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s)

theorem auxG_def (σMin α M R₁ R₂ : ℝ) (κ : ℝ → ℝ) :
    auxG σMin α M R₁ R₂ κ = fun r ↦
      1 - (auxXi σMin α M R₁ κ / 4) * (∫ s in (0 : ℝ)..min r R₁, (auxVarphi σMin α M κ s)⁻¹) -
        (auxBeta σMin α M R₂ κ / 4) *
          (∫ s in (0 : ℝ)..min r R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s) := by rfl

@[simp, grind =]
theorem auxG_apply (σMin α M R₁ R₂ : ℝ) (κ : ℝ → ℝ) (r : ℝ) :
    auxG σMin α M R₁ R₂ κ r =
      1 - (auxXi σMin α M R₁ κ / 4) * (∫ s in (0 : ℝ)..min r R₁, (auxVarphi σMin α M κ s)⁻¹) -
        (auxBeta σMin α M R₂ κ / 4) *
          (∫ s in (0 : ℝ)..min r R₂, auxPhi σMin α M κ s / auxVarphi σMin α M κ s) := by rfl

/-- Concave radial profile `f(r) = ∫_0^{min r R₂} φ(s) g(s) ds`. -/
def auxF (σMin α M R₁ R₂ : ℝ) (κ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..min r R₂, auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s

theorem auxF_def (σMin α M R₁ R₂ : ℝ) (κ : ℝ → ℝ) :
    auxF σMin α M R₁ R₂ κ = fun r ↦
      ∫ s in (0 : ℝ)..min r R₂, auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s := by rfl

@[simp, grind =]
theorem auxF_apply (σMin α M R₁ R₂ : ℝ) (κ : ℝ → ℝ) (r : ℝ) :
    auxF σMin α M R₁ R₂ κ r =
      ∫ s in (0 : ℝ)..min r R₂, auxVarphi σMin α M κ s * auxG σMin α M R₁ R₂ κ s := by rfl

/-- Real-line extension of `f` setting `auxFExt r = r` for `r ≤ 0` and `auxF r` for `r > 0`
(Appendix, equation before Eq. (14)). -/
def auxFExt (σMin α M R₁ R₂ : ℝ) (κ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then r else auxF σMin α M R₁ R₂ κ r

theorem auxFExt_def (σMin α M R₁ R₂ : ℝ) (κ : ℝ → ℝ) :
    auxFExt σMin α M R₁ R₂ κ = fun r ↦ if r ≤ 0 then r else auxF σMin α M R₁ R₂ κ r := by rfl

@[simp, grind =]
theorem auxFExt_apply (σMin α M R₁ R₂ : ℝ) (κ : ℝ → ℝ) (r : ℝ) :
    auxFExt σMin α M R₁ R₂ κ r = if r ≤ 0 then r else auxF σMin α M R₁ R₂ κ r := by rfl

/-- Lyapunov weight `γ = ξ σ_min(G)² / (4 C)`. -/
def auxGamma (σMin α M R₁ C : ℝ) (κ : ℝ → ℝ) : ℝ :=
  auxXi σMin α M R₁ κ * σMin ^ 2 / (4 * C)

theorem auxGamma_def (σMin α M R₁ C : ℝ) (κ : ℝ → ℝ) :
    auxGamma σMin α M R₁ C κ = auxXi σMin α M R₁ κ * σMin ^ 2 / (4 * C) := by rfl

/-- Exponential contraction rate `a = min {λ, ξ σ_min(G)², β σ_min(G)²} / 2`. -/
def contractionRate (σMin α M R₁ R₂ lam : ℝ) (κ : ℝ → ℝ) : ℝ :=
  min lam (min (auxXi σMin α M R₁ κ * σMin ^ 2) (auxBeta σMin α M R₂ κ * σMin ^ 2)) / 2

theorem contractionRate_def (σMin α M R₁ R₂ lam : ℝ) (κ : ℝ → ℝ) :
    contractionRate σMin α M R₁ R₂ lam κ =
      min lam (min (auxXi σMin α M R₁ κ * σMin ^ 2) (auxBeta σMin α M R₂ κ * σMin ^ 2)) / 2 := by
  rfl

/-- Literal display metric `ρ_paper(x, y)` from Section 3.D using `max (V x) (phi M)`. -/
def paperMetric {E : Type*} [SeminormedAddCommGroup E]
    (σMin α M R₁ R₂ C : ℝ) (κ : ℝ → ℝ) (V : E → ℝ) (phi : ℝ → ℝ) (x y : E) : ℝ := by
  classical
  exact if x = y then 0
    else auxF σMin α M R₁ R₂ κ ‖x - y‖ +
      auxGamma σMin α M R₁ C κ * V x + auxGamma σMin α M R₁ C κ * V y +
      max (V x) (phi M) + max (V y) (phi M)

theorem paperMetric_def {E : Type*} [SeminormedAddCommGroup E]
    (σMin α M R₁ R₂ C : ℝ) (κ : ℝ → ℝ) (V : E → ℝ) (phi : ℝ → ℝ) (x y : E) :
    paperMetric σMin α M R₁ R₂ C κ V phi x y =
      @ite ℝ (x = y) (Classical.propDecidable _) 0
        (auxF σMin α M R₁ R₂ κ ‖x - y‖ +
          auxGamma σMin α M R₁ C κ * V x + auxGamma σMin α M R₁ C κ * V y +
          max (V x) (phi M) + max (V y) (phi M)) := by rfl

@[simp]
theorem paperMetric_self {E : Type*} [SeminormedAddCommGroup E]
    (σMin α M R₁ R₂ C : ℝ) (κ : ℝ → ℝ) (V : E → ℝ) (phi : ℝ → ℝ) (x : E) :
    paperMetric σMin α M R₁ R₂ C κ V phi x x = 0 := by
  simp [paperMetric_def]

theorem paperMetric_of_ne {E : Type*} [SeminormedAddCommGroup E]
    (σMin α M R₁ R₂ C : ℝ) (κ : ℝ → ℝ) (V : E → ℝ) (phi : ℝ → ℝ) {x y : E} (hxy : x ≠ y) :
    paperMetric σMin α M R₁ R₂ C κ V phi x y =
      auxF σMin α M R₁ R₂ κ ‖x - y‖ +
        auxGamma σMin α M R₁ C κ * V x + auxGamma σMin α M R₁ C κ * V y +
        max (V x) (phi M) + max (V y) (phi M) := by
  simp [paperMetric_def, hxy]

end AuxiliaryChain

/-! ### 4. Induced `q`-Wasserstein and `1`-Wasserstein distances -/

section WassersteinDistances

variable {X : Type*} [MeasurableSpace X]

/-- Extended-real `q`-Wasserstein distance `W^q_ρ(P, Q)` induced by a cost/metric `ρ : X → X → ℝ`,
built directly on `TauCeti.transportCost`. -/
def metricWassersteinEDist (ρ : X → X → ℝ) (q : ℝ) (P Q : Measure X) : ℝ≥0∞ :=
  (TauCeti.transportCost (fun z : X × X ↦ ENNReal.ofReal (ρ z.1 z.2 ^ q)) P Q) ^ (1 / q)

theorem metricWassersteinEDist_def (ρ : X → X → ℝ) (q : ℝ) (P Q : Measure X) :
    metricWassersteinEDist ρ q P Q =
      (TauCeti.transportCost (fun z : X × X ↦ ENNReal.ofReal (ρ z.1 z.2 ^ q)) P Q) ^ (1 / q) := by
  rfl

/-- Extended-real `1`-Wasserstein distance `W_ρ(P, Q) := W^1_ρ(P, Q)` (`general.tex` Eq. (7)). -/
def metricWassersteinOneEDist (ρ : X → X → ℝ) (P Q : Measure X) : ℝ≥0∞ :=
  TauCeti.transportCost (fun z : X × X ↦ ENNReal.ofReal (ρ z.1 z.2)) P Q

theorem metricWassersteinOneEDist_def (ρ : X → X → ℝ) (P Q : Measure X) :
    metricWassersteinOneEDist ρ P Q =
      TauCeti.transportCost (fun z : X × X ↦ ENNReal.ofReal (ρ z.1 z.2)) P Q := by rfl

/-- Real-valued `1`-Wasserstein distance `(W_ρ(P, Q)).toReal`. -/
def metricWassersteinOneDist (ρ : X → X → ℝ) (P Q : Measure X) : ℝ :=
  (metricWassersteinOneEDist ρ P Q).toReal

theorem metricWassersteinOneDist_def (ρ : X → X → ℝ) (P Q : Measure X) :
    metricWassersteinOneDist ρ P Q = (metricWassersteinOneEDist ρ P Q).toReal := by rfl

/-- `W^1_ρ` agrees with `W_ρ` (`metricWassersteinOneEDist`). -/
theorem metricWassersteinEDist_one (ρ : X → X → ℝ) (P Q : Measure X) :
    metricWassersteinEDist ρ 1 P Q = metricWassersteinOneEDist ρ P Q := by
  simp [metricWassersteinEDist_def, metricWassersteinOneEDist_def]

/-- Upper bound on `metricWassersteinOneEDist` from any coupling `Γ ∈ 𝒞(P, Q)`. -/
theorem metricWassersteinOneEDist_le_of_isCoupling {ρ : X → X → ℝ} {P Q : Measure X}
    {Γ : Measure (X × X)} (hΓ : TauCeti.IsCoupling Γ P Q) :
    metricWassersteinOneEDist ρ P Q ≤ ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂Γ :=
  TauCeti.transportCost_le_lintegral hΓ _

/-- Norm-induced `W^q` (`q > 0`) agrees with `TauCeti.wassersteinEDist (ENNReal.ofReal q)`. -/
theorem metricWassersteinEDist_norm_eq_wassersteinEDist {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {q : ℝ} (hq : 0 < q) (P Q : Measure E) :
    metricWassersteinEDist (fun x y : E ↦ ‖x - y‖) q P Q =
      TauCeti.wassersteinEDist (ENNReal.ofReal q) P Q := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  rw [TauCeti.wassersteinEDist_eq_transportCost_rpow measurable_edist hq0 hqtop,
    metricWassersteinEDist_def, htoReal]
  congr 2
  ext ⟨x, y⟩
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]

end WassersteinDistances

end Papers.arxiv_2109_12198
