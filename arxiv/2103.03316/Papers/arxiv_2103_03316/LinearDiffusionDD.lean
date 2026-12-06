module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre M. Tartakovsky, "Time-dependent stochastic basis adaptation for uncertainty
   quantification", arXiv:2103.03316 (v1, 2021-03-04), https://arxiv.org/abs/2103.03316.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2103_03316.StochasticExpansions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.DenselyOrdered

/-!
# One-Dimensional Linear Stochastic Diffusion and Domain Decomposition (`arXiv:2103.03316`, §4.1)

Formalization of Section 4.1 (`main.tex` lines 206–237, Eqs. (17)–(21)) of Tipireddy, Stinis, and
Tartakovsky (*Time-dependent stochastic basis adaptation for uncertainty quantification*,
`arXiv:2103.03316v1`, 2021-03-04; §5.1 benchmark in `LinearDiffusionBenchmark`).

## Formalization Notes

- **Section 4.1 (`main.tex` line 236) — Scalar $0$/$1$ interface superposition vs. transient
  time dependence**:
  - Section 4.1 informally describes computing $0$/$1$ interface basis solutions in each
    subdomain and combining them via linear superposition with scalar interface unknowns $\alpha_k
    \in \mathbb{R}$.
  - For a time-stepped / semi-discrete 1D linear diffusion problem $c u - \partial_x (a(x)
    \partial_x u) = g$ (e.g., implicit Euler $(u^n - u^{n-1})/\Delta t - \partial_x (a \partial_x
    u^n) = f^n$ with $c = 1/\Delta t$, or steady state $c = 0$), scalar $0$/$1$ superposition
    (`linearDiffusionStep_superposition`), the tridiagonal one-sided flux linear system
    (`linearDiffusionStep_fluxContinuity_iff`), and global piecewise gluing
    (`linearDiffusionStep_dd_global_gluing`) hold unconditionally at every time step without any
    time-independence assumption on $\alpha_k$ or exclusion of $t = 0$.
  - For the continuous-time PDE `IsLinearDiffusionSol`, time-independent scalar weights $\alpha_k
    \in \mathbb{R}$ capture steady-state or time-independent-interface regimes
    (`linearDiffusion_superposition`, `linearDiffusion_dd_global_gluing`), while zero-initial-data
    $0$/$1$ basis solutions $(\varphi_L, \varphi_R)$ on a non-degenerate subdomain require `0 ∉ I`
    (`not_mem_zero_of_zeroInit_sol`, guarded explicitly in
    `linearDiffusion_superposition_zeroInit` and `linearDiffusion_dd_global_gluing`); with
    boundary-compatible initial data `φLInit, φRInit`, `linearDiffusion_dd_global_gluing_withInit`
    holds on arbitrary time sets including `0 ∈ I`.
  - For general transient continuous-time solutions with time-varying interface traces $\alpha :
    \mathrm{Fin}\, m \to \mathbb{R} \to \mathbb{R}$, `IsLinearDiffusionInterfaceMatched`
    formalizes subdomain PDE satisfaction, continuous interface trace matching, and one-sided
    flux matching (`linearDiffusionFluxWithin`) across all $t \in I$, together with restriction
    (`IsLinearDiffusionSol.toIsLinearDiffusionInterfaceMatched`) and global gluing
    (`IsLinearDiffusionInterfaceMatched.glue_global_properties`).
-/

public section

open Set
open scoped BigOperators Topology

namespace Papers.arxiv_2103_03316

/-! ### 1D linear time-dependent diffusion PDE (Eqs. (17)–(18)) -/

section LinearDiffusionPDE

/-- Spatial diffusive flux `q(t, x) = a(x) * ∂_x u(t, x)`. -/
noncomputable def linearDiffusionFlux (a : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  a x * deriv (u t) x

theorem linearDiffusionFlux_def (a : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    linearDiffusionFlux a u t x = a x * deriv (u t) x := by rfl

/-- One-sided spatial diffusive flux `q_s(t, x) = a(x) * derivWithin (u t) s x` on a subdomain
set `s` (agreeing with `linearDiffusionFlux` on open interiors `Ioo xL xR` and evaluating genuine
one-sided boundary derivatives on `[xL, xR]`). -/
noncomputable def linearDiffusionFluxWithin (s : Set ℝ) (a : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  a x * derivWithin (u t) s x

theorem linearDiffusionFluxWithin_def (s : Set ℝ) (a : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    linearDiffusionFluxWithin s a u t x = a x * derivWithin (u t) s x := by rfl

/-- On any open interior `(xL, xR)`, `linearDiffusionFluxWithin (Icc xL xR)` agrees identically
with `linearDiffusionFlux`. -/
theorem linearDiffusionFluxWithin_Icc_eq_of_mem_Ioo {xL xR : ℝ} (a : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    {t x : ℝ} (hx : x ∈ Ioo xL xR) :
    linearDiffusionFluxWithin (Icc xL xR) a u t x = linearDiffusionFlux a u t x := by
  rw [linearDiffusionFluxWithin_def, linearDiffusionFlux_def,
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

/-- Classical 1D linear time-dependent diffusion PDE on `(xL, xR)` for `t ∈ I`:
`∂_t u - ∂_x (a(x) ∂_x u) = f`, with spatial continuity on `[xL, xR]`, temporal continuity at
`t = 0`, boundary values `(gL, gR)`, and initial data `uInit` on `(xL, xR)`. -/
def IsLinearDiffusionSol (I : Set ℝ) (xL xR : ℝ)
    (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (gL gR : ℝ → ℝ) (uInit : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, ContinuousOn (u t) (Icc xL xR)) ∧
  (∀ x ∈ Ioo xL xR, ContinuousWithinAt (fun s ↦ u s x) (insert 0 I) 0) ∧
  (∀ t ∈ I, ∀ x ∈ Ioo xL xR, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x ∧
    DifferentiableAt ℝ (fun y ↦ linearDiffusionFlux a u t y) x ∧
    deriv (fun s ↦ u s x) t - deriv (fun y ↦ linearDiffusionFlux a u t y) x = f t x) ∧
  (∀ t ∈ I, u t xL = gL t ∧ u t xR = gR t) ∧ (∀ x ∈ Ioo xL xR, u 0 x = uInit x)

theorem isLinearDiffusionSol_def (I : Set ℝ) (xL xR : ℝ) (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (gL gR : ℝ → ℝ) (uInit : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsLinearDiffusionSol I xL xR a f gL gR uInit u ↔
      (∀ t ∈ I, ContinuousOn (u t) (Icc xL xR)) ∧
      (∀ x ∈ Ioo xL xR, ContinuousWithinAt (fun s ↦ u s x) (insert 0 I) 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ioo xL xR, DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        DifferentiableAt ℝ (u t) x ∧ DifferentiableAt ℝ (fun y ↦ linearDiffusionFlux a u t y) x ∧
        deriv (fun s ↦ u s x) t - deriv (fun y ↦ linearDiffusionFlux a u t y) x = f t x) ∧
      (∀ t ∈ I, u t xL = gL t ∧ u t xR = gR t) ∧ (∀ x ∈ Ioo xL xR, u 0 x = uInit x) := Iff.rfl

@[simp, grind =]
theorem isLinearDiffusionSol_iff (I : Set ℝ) (xL xR : ℝ) (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (gL gR : ℝ → ℝ) (uInit : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsLinearDiffusionSol I xL xR a f gL gR uInit u ↔
      (∀ t ∈ I, ContinuousOn (u t) (Icc xL xR)) ∧
      (∀ x ∈ Ioo xL xR, ContinuousWithinAt (fun s ↦ u s x) (insert 0 I) 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ioo xL xR, DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        DifferentiableAt ℝ (u t) x ∧ DifferentiableAt ℝ (fun y ↦ linearDiffusionFlux a u t y) x ∧
        deriv (fun s ↦ u s x) t - deriv (fun y ↦ linearDiffusionFlux a u t y) x = f t x) ∧
      (∀ t ∈ I, u t xL = gL t ∧ u t xR = gR t) ∧ (∀ x ∈ Ioo xL xR, u 0 x = uInit x) := Iff.rfl

/-- Bridge from `IsLinearDiffusionSol` (on `I = univ`, `xL < xR`) to `IsSPDESolution`. -/
theorem IsLinearDiffusionSol.toIsSPDESolution {Ω : Type*} {xL xR : ℝ} (hx : xL < xR)
    {a : ℝ → Ω → ℝ} {f : ℝ → ℝ → Ω → ℝ} {gL gR : ℝ → Ω → ℝ} {uInit : ℝ → Ω → ℝ}
    {u : ℝ → ℝ → Ω → ℝ}
    (hSol : ∀ ω, IsLinearDiffusionSol univ xL xR (fun x ↦ a x ω) (fun t x ↦ f t x ω)
      (fun t ↦ gL t ω) (fun t ↦ gR t ω) (fun x ↦ uInit x ω) (fun t x ↦ u t x ω)) :
    IsSPDESolution (fun x v a_ω t ↦
        deriv (fun s ↦ v s x) t - deriv (fun y ↦ linearDiffusionFlux a_ω v t y) x)
      (fun x v _ t ↦ v t x) (Ioo xL xR) ({xL, xR} : Set ℝ) a f
      (fun t x ω ↦ if x = xL then gL t ω else gR t ω) u := by
  rw [isSPDESolution_iff]
  refine ⟨fun ω t x hxIoo ↦ ((hSol ω).2.2.1 t (mem_univ t) x hxIoo).2.2.2, fun ω t x hxb ↦ ?_⟩
  rcases hxb with rfl | rfl
  · simp [((hSol ω).2.2.2.1 t (mem_univ t)).1]
  · simp [hx.ne', ((hSol ω).2.2.2.1 t (mem_univ t)).2]

/-- Bridge from `IsLinearDiffusionSol` (on `I = univ`, `xL < xR`) to `IsSPDESolutionOn`. -/
theorem IsLinearDiffusionSol.toIsSPDESolutionOn {Ω : Type*} {xL xR : ℝ} (hx : xL < xR)
    {a : ℝ → Ω → ℝ} {f : ℝ → ℝ → Ω → ℝ} {gL gR : ℝ → Ω → ℝ} {uInit : ℝ → Ω → ℝ}
    {u : ℝ → ℝ → Ω → ℝ}
    (hSol : ∀ ω, IsLinearDiffusionSol univ xL xR (fun x ↦ a x ω) (fun t x ↦ f t x ω)
      (fun t ↦ gL t ω) (fun t ↦ gR t ω) (fun x ↦ uInit x ω) (fun t x ↦ u t x ω)) :
    IsSPDESolutionOn (fun x v a_ω t ↦
        deriv (fun s ↦ v s x) t - deriv (fun y ↦ linearDiffusionFlux a_ω v t y) x)
      (fun x v _ t ↦ v t x) (Ioo xL xR) a f
      (fun t x ω ↦ if x = xL then gL t ω else gR t ω) u := by
  rw [isSPDESolutionOn_def, frontier_Ioo hx]; exact IsLinearDiffusionSol.toIsSPDESolution hx hSol

/-- Flux linearity for a linear combination of differentiable spatial fields. -/
theorem linearDiffusionFlux_add_const_mul (a : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (c : ℝ) (t x : ℝ)
    (hu : DifferentiableAt ℝ (u t) x) (hv : DifferentiableAt ℝ (v t) x) :
    linearDiffusionFlux a (fun s y ↦ u s y + c * v s y) t x =
      linearDiffusionFlux a u t x + c * linearDiffusionFlux a v t x := by
  have h1 : deriv (fun y ↦ u t y + c * v t y) x = deriv (u t) x + c * deriv (v t) x :=
    (hu.hasDerivAt.add (hv.hasDerivAt.const_mul c)).deriv
  simp only [linearDiffusionFlux, h1]; ring

/-- **Interface $0$/$1$ Superposition Principle** (Section 4.1, line 236):
the affine combination `v₀ + αL * φL + αR * φR` solves the full subdomain PDE with boundary values
`(αL, αR)` and initial data `uInit + αL * φLInit + αR * φRInit`. -/
theorem linearDiffusion_superposition (I : Set ℝ) (xL xR : ℝ)
    (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (uInit φLInit φRInit : ℝ → ℝ)
    (v₀ φL φR : ℝ → ℝ → ℝ) (αL αR : ℝ)
    (hv₀ : IsLinearDiffusionSol I xL xR a f (fun _ ↦ 0) (fun _ ↦ 0) uInit v₀)
    (hφL : IsLinearDiffusionSol I xL xR a (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) φLInit φL)
    (hφR : IsLinearDiffusionSol I xL xR a (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) φRInit φR) :
    IsLinearDiffusionSol I xL xR a f (fun _ ↦ αL) (fun _ ↦ αR)
      (fun x ↦ uInit x + αL * φLInit x + αR * φRInit x)
      (fun t x ↦ v₀ t x + αL * φL t x + αR * φR t x) := by
  refine ⟨fun t ht ↦ ((hv₀.1 t ht).add ((hφL.1 t ht).const_smul αL)).add
      ((hφR.1 t ht).const_smul αR),
    fun x hx ↦ ((hv₀.2.1 x hx).add ((hφL.2.1 x hx).const_smul αL)).add
      ((hφR.2.1 x hx).const_smul αR),
    fun t ht x hx ↦ ?_, fun t ht ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hv₀.2.2.1 t ht x hx with ⟨htv, hxv, hfv, hpdev⟩
    rcases hφL.2.2.1 t ht x hx with ⟨htL, hxL, hfL, hpdeL⟩
    rcases hφR.2.2.1 t ht x hx with ⟨htR, hxR, hfR, hpdeR⟩
    have hdt := (htv.hasDerivAt.add (htL.hasDerivAt.const_mul αL)).add
      (htR.hasDerivAt.const_mul αR)
    have hfq_eq : (fun y ↦ linearDiffusionFlux a
        (fun s z ↦ v₀ s z + αL * φL s z + αR * φR s z) t y) =ᶠ[𝓝 x]
        fun y ↦ linearDiffusionFlux a v₀ t y + αL * linearDiffusionFlux a φL t y +
          αR * linearDiffusionFlux a φR t y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have hvy := (hv₀.2.2.1 t ht y hy).2.1; have hLy := (hφL.2.2.1 t ht y hy).2.1
      have hRy := (hφR.2.2.1 t ht y hy).2.1
      rw [linearDiffusionFlux_add_const_mul _ _ _ _ _ _ (hvy.add (hLy.const_mul _)) hRy,
        linearDiffusionFlux_add_const_mul _ _ _ _ _ _ hvy hLy]
    have hfq := ((hfv.hasDerivAt.add (hfL.hasDerivAt.const_mul αL)).add
      (hfR.hasDerivAt.const_mul αR)).congr_of_eventuallyEq hfq_eq
    have hdt_eq : (fun s ↦ v₀ s x + αL * φL s x + αR * φR s x) =
        (((fun s ↦ v₀ s x) + fun y ↦ αL * φL y x) + fun y ↦ αR * φR y x) := rfl
    refine ⟨hdt.differentiableAt, (hxv.add (hxL.const_mul αL)).add (hxR.const_mul αR),
      hfq.differentiableAt, ?_⟩
    dsimp only at hpdeL hpdeR ⊢
    rw [hdt_eq, hdt.deriv, hfq.deriv]
    linear_combination hpdev + αL * hpdeL + αR * hpdeR
  · simp [(hv₀.2.2.2.1 t ht).1, (hv₀.2.2.2.1 t ht).2, (hφL.2.2.2.1 t ht).1,
      (hφL.2.2.2.1 t ht).2, (hφR.2.2.2.1 t ht).1, (hφR.2.2.2.1 t ht).2]
  · simp [hv₀.2.2.2.2 x hx, hφL.2.2.2.2 x hx, hφR.2.2.2.2 x hx]

/-- If `φL` satisfies `IsLinearDiffusionSol` on `I × (xL, xR)` (`xL < xR`) with boundary value `1`
at `xL` and zero initial data `φL 0 x = 0` on `(xL, xR)`, spatial continuity on `[xL, xR]` at
`t = 0` forces `(0 : ℝ) ∉ I`. -/
theorem not_mem_zero_of_zeroInit_sol {I : Set ℝ} {xL xR : ℝ} (hx : xL < xR)
    {a : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {gR : ℝ → ℝ} {φL : ℝ → ℝ → ℝ}
    (hφL : IsLinearDiffusionSol I xL xR a f (fun _ ↦ 1) gR (fun _ ↦ 0) φL) :
    (0 : ℝ) ∉ I := by
  intro h0
  have hCont := hφL.1 0 h0
  have hMem : xL ∈ closure (Ioo xL xR) := by
    rw [closure_Ioo hx.ne]
    exact left_mem_Icc.mpr hx.le
  have hLim : Filter.Tendsto (φL 0) (𝓝[Ioo xL xR] xL) (𝓝 (φL 0 xL)) :=
    (hCont xL (left_mem_Icc.mpr hx.le)).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hZero : Filter.Tendsto (φL 0) (𝓝[Ioo xL xR] xL) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hxmem ↦ (hφL.2.2.2.2 x hxmem).symm)
  have : (𝓝[Ioo xL xR] xL).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hMem
  have heq : φL 0 xL = 0 := tendsto_nhds_unique hLim hZero
  linarith [(hφL.2.2.2.1 0 h0).1]

/-- Specialization of `linearDiffusion_superposition` when `φL, φR` vanish on `(xL, xR)` at
`t = 0` (non-vacuous for `0 ∉ I` when `xL < xR`), preserving `uInit` identically. -/
theorem linearDiffusion_superposition_zeroInit (I : Set ℝ) (_h0 : (0 : ℝ) ∉ I) (xL xR : ℝ)
    (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (uInit : ℝ → ℝ) (v₀ φL φR : ℝ → ℝ → ℝ) (αL αR : ℝ)
    (hv₀ : IsLinearDiffusionSol I xL xR a f (fun _ ↦ 0) (fun _ ↦ 0) uInit v₀)
    (hφL : IsLinearDiffusionSol I xL xR a (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) φL)
    (hφR : IsLinearDiffusionSol I xL xR a (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) φR) :
    IsLinearDiffusionSol I xL xR a f (fun _ ↦ αL) (fun _ ↦ αR) uInit
      (fun t x ↦ v₀ t x + αL * φL t x + αR * φR t x) := by
  simpa using linearDiffusion_superposition I xL xR a f uInit (fun _ ↦ 0) (fun _ ↦ 0)
    v₀ φL φR αL αR hv₀ hφL hφR

end LinearDiffusionPDE

/-! ### Tridiagonal interface flux-matching linear system for `K` 1D subdomains -/

section InterfaceSystem

/-- Tridiagonal linear system matrix encoding flux continuity across `m` interior interfaces for
`K = m + 1` subdomains. -/
def interfaceFluxSystemMatrix {m : ℕ}
    (qLL qLR qRL qRR : Fin (m + 1) → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    (if j.val + 1 = i.val then qRL i.castSucc else 0) +
    (if j = i then qRR i.castSucc - qLL i.succ else 0) +
    (if j.val = i.val + 1 then -qLR i.succ else 0)

theorem interfaceFluxSystemMatrix_def {m : ℕ} (qLL qLR qRL qRR : Fin (m + 1) → ℝ) :
    interfaceFluxSystemMatrix qLL qLR qRL qRR =
      Matrix.of fun i j ↦ (if j.val + 1 = i.val then qRL i.castSucc else 0) +
        (if j = i then qRR i.castSucc - qLL i.succ else 0) +
        (if j.val = i.val + 1 then -qLR i.succ else 0) := by rfl

/-- `interfaceFluxSystemMatrix` is tridiagonal in the canonical sense of `Matrix.IsTridiagonal`. -/
theorem isTridiagonal_interfaceFluxSystemMatrix {m : ℕ} (qLL qLR qRL qRR : Fin (m + 1) → ℝ) :
    (interfaceFluxSystemMatrix qLL qLR qRL qRR).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff]; intro i j hij
  have h1 : j.val + 1 ≠ i.val := by omega
  have h2 : j ≠ i := fun h ↦ by subst h; omega
  have h3 : j.val ≠ i.val + 1 := by omega
  simp [interfaceFluxSystemMatrix, h1, h2, h3]

/-- Right-hand side vector for the `m` interior interface flux-continuity equations given outer
Dirichlet boundary values `uLeft` and `uRight`. -/
def interfaceFluxRHS {m : ℕ} (qL0 qR0 qLR qRL : Fin (m + 1) → ℝ) (uLeft uRight : ℝ) :
    Fin m → ℝ := fun i ↦ (qL0 i.succ - qR0 i.castSucc) -
  (if i.val = 0 then uLeft * qRL i.castSucc else 0) +
  (if i.val + 1 = m then uRight * qLR i.succ else 0)

theorem interfaceFluxRHS_def {m : ℕ} (qL0 qR0 qLR qRL : Fin (m + 1) → ℝ) (uLeft uRight : ℝ)
    (i : Fin m) : interfaceFluxRHS qL0 qR0 qLR qRL uLeft uRight i =
      (qL0 i.succ - qR0 i.castSucc) - (if i.val = 0 then uLeft * qRL i.castSucc else 0) +
      (if i.val + 1 = m then uRight * qLR i.succ else 0) := by rfl

/-- Full boundary-value vector `α_ext : Fin (m + 2) → ℝ` extending interior interface values
`α : Fin m → ℝ` by `uLeft` at index `0` and `uRight` at index `m + 1`. -/
def extendInterfaceVals {m : ℕ} (uLeft uRight : ℝ) (α : Fin m → ℝ) (k : Fin (m + 2)) : ℝ :=
  if h0 : k.val = 0 then uLeft else if h1 : k.val = m + 1 then uRight else α ⟨k.val - 1, by omega⟩

theorem extendInterfaceVals_def {m : ℕ} (uLeft uRight : ℝ) (α : Fin m → ℝ) (k : Fin (m + 2)) :
    extendInterfaceVals uLeft uRight α k = if h0 : k.val = 0 then uLeft
      else if h1 : k.val = m + 1 then uRight else α ⟨k.val - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem extendInterfaceVals_zero {m : ℕ} (uLeft uRight : ℝ) (α : Fin m → ℝ) :
    extendInterfaceVals uLeft uRight α 0 = uLeft := by simp [extendInterfaceVals]

@[simp, grind =]
theorem extendInterfaceVals_last {m : ℕ} (uLeft uRight : ℝ) (α : Fin m → ℝ) :
    extendInterfaceVals uLeft uRight α (Fin.last (m + 1)) = uRight := by simp [extendInterfaceVals]

@[simp, grind =]
theorem extendInterfaceVals_castSucc_succ {m : ℕ} (uLeft uRight : ℝ) (α : Fin m → ℝ)
    (i : Fin m) : extendInterfaceVals uLeft uRight α i.castSucc.succ = α i := by
  dsimp only [extendInterfaceVals]; rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
  congr 1

private lemma extendInterfaceVals_eq_mid {m : ℕ} (uLeft uRight : ℝ) (α : Fin m → ℝ)
    {k : Fin (m + 2)} (h0 : k.val ≠ 0) (h1 : k.val ≠ m + 1) (j : Fin m) (hj : j.val + 1 = k.val) :
    extendInterfaceVals uLeft uRight α k = α j := by
  have heq : (⟨k.val - 1, by omega⟩ : Fin m) = j := by ext; dsimp only; omega
  simp [extendInterfaceVals, h0, h1, heq]

private lemma sum_ite_eq_single {m : ℕ} (P : Fin m → Prop) [DecidablePred P] (f : Fin m → ℝ)
    {j₀ : Fin m} (hj₀ : P j₀) (huniq : ∀ j, P j → j = j₀) :
    (∑ j : Fin m, if P j then f j else 0) = f j₀ :=
  (Finset.sum_eq_single j₀ (fun j _ hj ↦ ite_eq_right fun hp ↦ hj (huniq j hp))
    fun h ↦ (h (Finset.mem_univ j₀)).elim).trans (ite_eq_left hj₀)

/-- Exact equivalence between flux continuity across all `m` interior interfaces of a
`(m + 1)`-subdomain 1D decomposition and `interfaceFluxSystemMatrix *ᵥ α = interfaceFluxRHS`. -/
theorem fluxContinuity_iff_interfaceLinearSystem {m : ℕ}
    (qL0 qR0 qLL qLR qRL qRR : Fin (m + 1) → ℝ) (uLeft uRight : ℝ) (α : Fin m → ℝ) :
    (∀ i : Fin m,
      qR0 i.castSucc + extendInterfaceVals uLeft uRight α i.castSucc.castSucc * qRL i.castSucc +
        extendInterfaceVals uLeft uRight α i.castSucc.succ * qRR i.castSucc =
      qL0 i.succ + extendInterfaceVals uLeft uRight α i.succ.castSucc * qLL i.succ +
        extendInterfaceVals uLeft uRight α i.succ.succ * qLR i.succ) ↔
    (interfaceFluxSystemMatrix qLL qLR qRL qRR).mulVec α =
      interfaceFluxRHS qL0 qR0 qLR qRL uLeft uRight := by
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  have hmul : (interfaceFluxSystemMatrix qLL qLR qRL qRR).mulVec α i =
      (if h : 0 < i.val then qRL i.castSucc * α ⟨i.val - 1, by omega⟩ else 0) +
      (qRR i.castSucc - qLL i.succ) * α i +
      (if h : i.val + 1 < m then -qLR i.succ * α ⟨i.val + 1, h⟩ else 0) := by
    simp only [Matrix.mulVec, dotProduct, interfaceFluxSystemMatrix, Matrix.of_apply, add_mul,
      ite_mul, zero_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · by_cases hprev : 0 < i.val
      · simpa [hprev] using sum_ite_eq_single (fun j : Fin m ↦ j.val + 1 = i.val)
          (fun j ↦ qRL i.castSucc * α j) (j₀ := ⟨i.val - 1, by omega⟩) (by dsimp; omega)
          fun j hj ↦ Fin.ext (by dsimp; omega)
      · simpa [hprev] using
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega : j.val + 1 ≠ i.val)
    · exact sum_ite_eq_single (fun j : Fin m ↦ j = i)
        (fun j ↦ (qRR i.castSucc - qLL i.succ) * α j) rfl fun _ h ↦ h
    · by_cases hnext : i.val + 1 < m
      · simpa [hnext] using sum_ite_eq_single (fun j : Fin m ↦ j.val = i.val + 1)
          (fun j ↦ -qLR i.succ * α j) (j₀ := ⟨i.val + 1, hnext⟩) rfl fun _ h ↦ Fin.ext h
      · simpa [hnext] using
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega : j.val ≠ i.val + 1)
  have hmid1 := extendInterfaceVals_castSucc_succ uLeft uRight α i
  have hmid2 : extendInterfaceVals uLeft uRight α i.succ.castSucc = α i :=
    extendInterfaceVals_eq_mid uLeft uRight α (by simp) (by simp; omega) i (by simp)
  have hleft : extendInterfaceVals uLeft uRight α i.castSucc.castSucc =
      if h : 0 < i.val then α ⟨i.val - 1, by omega⟩ else uLeft := by
    by_cases h : 0 < i.val
    · simpa [h] using extendInterfaceVals_eq_mid uLeft uRight α (by simp; omega) (by simp; omega)
        ⟨i.val - 1, by omega⟩ (by simp; omega)
    · simp [h, show i.castSucc.castSucc = 0 from Fin.ext (by simp; omega)]
  have hright : extendInterfaceVals uLeft uRight α i.succ.succ =
      if h : i.val + 1 < m then α ⟨i.val + 1, h⟩ else uRight := by
    by_cases h : i.val + 1 < m
    · simpa [h] using extendInterfaceVals_eq_mid uLeft uRight α (by simp) (by simp; omega)
        ⟨i.val + 1, h⟩ (by simp)
    · simp [h, show i.succ.succ = Fin.last (m + 1) from Fin.ext (by simp; omega)]
  rw [hmul, interfaceFluxRHS, hmid1, hmid2, hleft, hright]
  split_ifs; all_goals try omega
  all_goals constructor <;> intro h <;> linarith

private lemma exp_flux_superpose (a : ℝ → ℝ) (v φL φR : ℝ → ℝ → ℝ) {t pt : ℝ}
    (hv : DifferentiableAt ℝ (v t) pt) (hL : DifferentiableAt ℝ (φL t) pt)
    (hR : DifferentiableAt ℝ (φR t) pt) (cL cR : ℝ) :
    linearDiffusionFlux a (fun τ y ↦ v τ y + cL * φL τ y + cR * φR τ y) t pt =
      linearDiffusionFlux a v t pt + cL * linearDiffusionFlux a φL t pt +
        cR * linearDiffusionFlux a φR t pt := by
  rw [linearDiffusionFlux_add_const_mul a (fun τ y ↦ v τ y + cL * φL τ y) φR cR t pt
      (hv.add (hL.const_mul cL)) hR,
    linearDiffusionFlux_add_const_mul a v φL cL t pt hv hL]

/-- **Direct Bridge from `linearDiffusionFlux` Continuity of Superposed Subdomain Solutions to the
Tridiagonal Interface Linear System** (Section 4.1, line 236). -/
theorem subdomainSuperposition_fluxContinuity_iff {m : ℕ}
    (nodes : Fin (m + 2) → ℝ) (a : ℝ → ℝ) (v₀ φL φR : Fin (m + 1) → ℝ → ℝ → ℝ) (t : ℝ)
    (hDiffL : ∀ s : Fin (m + 1), DifferentiableAt ℝ (v₀ s t) (nodes s.castSucc) ∧
      DifferentiableAt ℝ (φL s t) (nodes s.castSucc) ∧
      DifferentiableAt ℝ (φR s t) (nodes s.castSucc))
    (hDiffR : ∀ s : Fin (m + 1), DifferentiableAt ℝ (v₀ s t) (nodes s.succ) ∧
      DifferentiableAt ℝ (φL s t) (nodes s.succ) ∧ DifferentiableAt ℝ (φR s t) (nodes s.succ))
    (uLeft uRight : ℝ) (α : Fin m → ℝ) :
    (∀ i : Fin m,
      linearDiffusionFlux a (fun τ y ↦ v₀ i.castSucc τ y +
          extendInterfaceVals uLeft uRight α i.castSucc.castSucc * φL i.castSucc τ y +
          extendInterfaceVals uLeft uRight α i.castSucc.succ * φR i.castSucc τ y)
        t (nodes i.castSucc.succ) =
      linearDiffusionFlux a (fun τ y ↦ v₀ i.succ τ y +
          extendInterfaceVals uLeft uRight α i.succ.castSucc * φL i.succ τ y +
          extendInterfaceVals uLeft uRight α i.succ.succ * φR i.succ τ y)
        t (nodes i.succ.castSucc)) ↔
    (interfaceFluxSystemMatrix (fun s ↦ linearDiffusionFlux a (φL s) t (nodes s.castSucc))
      (fun s ↦ linearDiffusionFlux a (φR s) t (nodes s.castSucc))
      (fun s ↦ linearDiffusionFlux a (φL s) t (nodes s.succ))
      (fun s ↦ linearDiffusionFlux a (φR s) t (nodes s.succ))).mulVec α =
    interfaceFluxRHS (fun s ↦ linearDiffusionFlux a (v₀ s) t (nodes s.castSucc))
      (fun s ↦ linearDiffusionFlux a (v₀ s) t (nodes s.succ))
      (fun s ↦ linearDiffusionFlux a (φR s) t (nodes s.castSucc))
      (fun s ↦ linearDiffusionFlux a (φL s) t (nodes s.succ)) uLeft uRight := by
  have hER : ∀ (s : Fin (m + 1)) (cL cR : ℝ),
      linearDiffusionFlux a (fun τ y ↦ v₀ s τ y + cL * φL s τ y + cR * φR s τ y)
          t (nodes s.succ) =
        linearDiffusionFlux a (v₀ s) t (nodes s.succ) +
          cL * linearDiffusionFlux a (φL s) t (nodes s.succ) +
          cR * linearDiffusionFlux a (φR s) t (nodes s.succ) := fun s ↦
    exp_flux_superpose a (v₀ s) (φL s) (φR s) (hDiffR s).1 (hDiffR s).2.1 (hDiffR s).2.2
  have hEL : ∀ (s : Fin (m + 1)) (cL cR : ℝ),
      linearDiffusionFlux a (fun τ y ↦ v₀ s τ y + cL * φL s τ y + cR * φR s τ y)
          t (nodes s.castSucc) =
        linearDiffusionFlux a (v₀ s) t (nodes s.castSucc) +
          cL * linearDiffusionFlux a (φL s) t (nodes s.castSucc) +
          cR * linearDiffusionFlux a (φR s) t (nodes s.castSucc) := fun s ↦
    exp_flux_superpose a (v₀ s) (φL s) (φR s) (hDiffL s).1 (hDiffL s).2.1 (hDiffL s).2.2
  simp_rw [hER, hEL]
  exact fluxContinuity_iff_interfaceLinearSystem
    (fun s ↦ linearDiffusionFlux a (v₀ s) t (nodes s.castSucc))
    (fun s ↦ linearDiffusionFlux a (v₀ s) t (nodes s.succ))
    (fun s ↦ linearDiffusionFlux a (φL s) t (nodes s.castSucc))
    (fun s ↦ linearDiffusionFlux a (φR s) t (nodes s.castSucc))
    (fun s ↦ linearDiffusionFlux a (φL s) t (nodes s.succ))
    (fun s ↦ linearDiffusionFlux a (φR s) t (nodes s.succ))
    uLeft uRight α

/-- Adjacent superposed subdomain solutions match continuously at `nodes i.castSucc.succ` and
equal `α i` under the `0`/`1` interface boundary conditions of `IsLinearDiffusionSol`. -/
theorem subdomainSuperposition_interface_val_eq {m : ℕ} (I : Set ℝ) (nodes : Fin (m + 2) → ℝ)
    (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (uInit φLInit φRInit : Fin (m + 1) → ℝ → ℝ)
    (v₀ φL φR : Fin (m + 1) → ℝ → ℝ → ℝ)
    (hv₀ : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f
      (fun _ ↦ 0) (fun _ ↦ 0) (uInit s) (v₀ s))
    (hφL : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (φLInit s) (φL s))
    (hφR : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (φRInit s) (φR s))
    {t : ℝ} (ht : t ∈ I) (uLeft uRight : ℝ) (α : Fin m → ℝ) (i : Fin m) :
    (v₀ i.castSucc t (nodes i.castSucc.succ) +
      extendInterfaceVals uLeft uRight α i.castSucc.castSucc * φL i.castSucc t
        (nodes i.castSucc.succ) +
      extendInterfaceVals uLeft uRight α i.castSucc.succ * φR i.castSucc t
        (nodes i.castSucc.succ)) = α i ∧
    (v₀ i.succ t (nodes i.succ.castSucc) +
      extendInterfaceVals uLeft uRight α i.succ.castSucc * φL i.succ t (nodes i.succ.castSucc) +
      extendInterfaceVals uLeft uRight α i.succ.succ * φR i.succ t (nodes i.succ.castSucc)) =
      α i := by
  have h1 := extendInterfaceVals_castSucc_succ uLeft uRight α i
  have hin : (i.succ.castSucc : Fin (m + 2)) = i.castSucc.succ := Fin.ext rfl
  have h2 : extendInterfaceVals uLeft uRight α i.succ.castSucc = α i := hin ▸ h1
  refine ⟨?_, ?_⟩
  · rw [((hv₀ _).2.2.2.1 t ht).2, ((hφL _).2.2.2.1 t ht).2, ((hφR _).2.2.2.1 t ht).2, h1]; ring
  · rw [((hv₀ _).2.2.2.1 t ht).1, ((hφL _).2.2.2.1 t ht).1, ((hφR _).2.2.2.1 t ht).1, h2]; ring

/-- Outer Dirichlet boundary values of the `0`/`1` subdomain superposition at `nodes 0` (`uLeft`)
and `nodes (Fin.last (m + 1))` (`uRight`). -/
theorem subdomainSuperposition_outer_bc_eq {m : ℕ} (I : Set ℝ) (nodes : Fin (m + 2) → ℝ)
    (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (uInit φLInit φRInit : Fin (m + 1) → ℝ → ℝ)
    (v₀ φL φR : Fin (m + 1) → ℝ → ℝ → ℝ)
    (hv₀ : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f
      (fun _ ↦ 0) (fun _ ↦ 0) (uInit s) (v₀ s))
    (hφL : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (φLInit s) (φL s))
    (hφR : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (φRInit s) (φR s))
    {t : ℝ} (ht : t ∈ I) (uLeft uRight : ℝ) (α : Fin m → ℝ) :
    (v₀ 0 t (nodes 0) +
      extendInterfaceVals uLeft uRight α (0 : Fin (m + 1)).castSucc * φL 0 t (nodes 0) +
      extendInterfaceVals uLeft uRight α (0 : Fin (m + 1)).succ * φR 0 t (nodes 0)) = uLeft ∧
    (v₀ (Fin.last m) t (nodes (Fin.last (m + 1))) +
      extendInterfaceVals uLeft uRight α (Fin.last m).castSucc *
        φL (Fin.last m) t (nodes (Fin.last (m + 1))) +
      extendInterfaceVals uLeft uRight α (Fin.last m).succ *
        φR (Fin.last m) t (nodes (Fin.last (m + 1)))) = uRight := by
  have hcast0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
  have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
  refine ⟨?_, ?_⟩
  · have hv := ((hv₀ 0).2.2.2.1 t ht).1; have hL := ((hφL 0).2.2.2.1 t ht).1
    have hR := ((hφR 0).2.2.2.1 t ht).1
    rw [hcast0] at hv hL hR ⊢; rw [hv, hL, hR, extendInterfaceVals_zero]; ring
  · have hv := ((hv₀ (Fin.last m)).2.2.2.1 t ht).2
    have hL := ((hφL (Fin.last m)).2.2.2.1 t ht).2
    have hR := ((hφR (Fin.last m)).2.2.2.1 t ht).2
    rw [hlast] at hv hL hR ⊢; rw [hv, hL, hR, extendInterfaceVals_last]; ring

/-- Combined interior interface value continuity and tridiagonal flux-matching equivalence for the
`0`/`1` subdomain superposition across all `m` interior interfaces. -/
theorem linearDiffusion_dd_interface_consistency {m : ℕ} (I : Set ℝ) (nodes : Fin (m + 2) → ℝ)
    (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (uInit φLInit φRInit : Fin (m + 1) → ℝ → ℝ)
    (v₀ φL φR : Fin (m + 1) → ℝ → ℝ → ℝ)
    (hv₀ : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f
      (fun _ ↦ 0) (fun _ ↦ 0) (uInit s) (v₀ s))
    (hφL : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (φLInit s) (φL s))
    (hφR : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (φRInit s) (φR s))
    {t : ℝ} (ht : t ∈ I)
    (hDiffL : ∀ s : Fin (m + 1), DifferentiableAt ℝ (v₀ s t) (nodes s.castSucc) ∧
      DifferentiableAt ℝ (φL s t) (nodes s.castSucc) ∧
      DifferentiableAt ℝ (φR s t) (nodes s.castSucc))
    (hDiffR : ∀ s : Fin (m + 1), DifferentiableAt ℝ (v₀ s t) (nodes s.succ) ∧
      DifferentiableAt ℝ (φL s t) (nodes s.succ) ∧ DifferentiableAt ℝ (φR s t) (nodes s.succ))
    (uLeft uRight : ℝ) (α : Fin m → ℝ) :
    (∀ i : Fin m,
      (v₀ i.castSucc t (nodes i.castSucc.succ) +
        extendInterfaceVals uLeft uRight α i.castSucc.castSucc * φL i.castSucc t
          (nodes i.castSucc.succ) +
        extendInterfaceVals uLeft uRight α i.castSucc.succ * φR i.castSucc t
          (nodes i.castSucc.succ)) =
      (v₀ i.succ t (nodes i.succ.castSucc) +
        extendInterfaceVals uLeft uRight α i.succ.castSucc * φL i.succ t (nodes i.succ.castSucc) +
        extendInterfaceVals uLeft uRight α i.succ.succ * φR i.succ t (nodes i.succ.castSucc))) ∧
    ((∀ i : Fin m,
      linearDiffusionFlux a (fun τ y ↦ v₀ i.castSucc τ y +
          extendInterfaceVals uLeft uRight α i.castSucc.castSucc * φL i.castSucc τ y +
          extendInterfaceVals uLeft uRight α i.castSucc.succ * φR i.castSucc τ y)
        t (nodes i.castSucc.succ) =
      linearDiffusionFlux a (fun τ y ↦ v₀ i.succ τ y +
          extendInterfaceVals uLeft uRight α i.succ.castSucc * φL i.succ τ y +
          extendInterfaceVals uLeft uRight α i.succ.succ * φR i.succ τ y)
        t (nodes i.succ.castSucc)) ↔
    (interfaceFluxSystemMatrix (fun s ↦ linearDiffusionFlux a (φL s) t (nodes s.castSucc))
      (fun s ↦ linearDiffusionFlux a (φR s) t (nodes s.castSucc))
      (fun s ↦ linearDiffusionFlux a (φL s) t (nodes s.succ))
      (fun s ↦ linearDiffusionFlux a (φR s) t (nodes s.succ))).mulVec α =
    interfaceFluxRHS (fun s ↦ linearDiffusionFlux a (v₀ s) t (nodes s.castSucc))
      (fun s ↦ linearDiffusionFlux a (v₀ s) t (nodes s.succ))
      (fun s ↦ linearDiffusionFlux a (φR s) t (nodes s.castSucc))
      (fun s ↦ linearDiffusionFlux a (φL s) t (nodes s.succ)) uLeft uRight) :=
  ⟨fun i ↦ by
    have h := subdomainSuperposition_interface_val_eq I nodes a f uInit φLInit φRInit
      v₀ φL φR hv₀ hφL hφR ht uLeft uRight α i
    exact h.1.trans h.2.symm,
  subdomainSuperposition_fluxContinuity_iff nodes a v₀ φL φR t hDiffL hDiffR uLeft uRight α⟩

/-- Glue subdomain fields `uSub : Fin (m + 1) → ℝ → ℝ → ℝ` along `nodes : Fin (m + 2) → ℝ` by
evaluating the first subdomain index `s` with `x ≤ nodes s.succ`. -/
noncomputable def glueLinearDiffusionSubdomains {m : ℕ} (nodes : Fin (m + 2) → ℝ)
    (uSub : Fin (m + 1) → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := by
  classical
  exact if h : ∃ s : Fin (m + 1), x ≤ nodes s.succ then
    uSub (Fin.find (fun s : Fin (m + 1) ↦ x ≤ nodes s.succ) h) t x
  else uSub (Fin.last m) t x

theorem glueLinearDiffusionSubdomains_def {m : ℕ} (nodes : Fin (m + 2) → ℝ)
    (uSub : Fin (m + 1) → ℝ → ℝ → ℝ) (t x : ℝ) :
    glueLinearDiffusionSubdomains nodes uSub t x =
      (by
        classical
        exact if h : ∃ s : Fin (m + 1), x ≤ nodes s.succ then
          uSub (Fin.find (fun s : Fin (m + 1) ↦ x ≤ nodes s.succ) h) t x
        else uSub (Fin.last m) t x) := by
  rfl

private lemma glue_eq_of_mem_Icc {m : ℕ} {nodes : Fin (m + 2) → ℝ}
    {uSub : Fin (m + 1) → ℝ → ℝ → ℝ} (hMono : StrictMono nodes) {t : ℝ}
    (hVal : ∀ i : Fin m,
      uSub i.castSucc t (nodes i.castSucc.succ) = uSub i.succ t (nodes i.succ.castSucc))
    {s : Fin (m + 1)} {x : ℝ} (hx : x ∈ Icc (nodes s.castSucc) (nodes s.succ)) :
    glueLinearDiffusionSubdomains nodes uSub t x = uSub s t x := by
  classical
  have hex : ∃ r : Fin (m + 1), x ≤ nodes r.succ := ⟨s, hx.2⟩
  simp only [glueLinearDiffusionSubdomains, hex, ↓reduceDIte]
  set r := Fin.find (fun r : Fin (m + 1) ↦ x ≤ nodes r.succ) hex
  rcases eq_or_lt_of_le (not_lt.mp fun hlt ↦ Fin.find_min hex hlt hx.2) with rfl | hrs
  · rfl
  · have hle := hMono.monotone (show (r.succ : Fin (m + 2)) ≤ s.castSucc from hrs)
    have hxr : x = nodes r.succ := le_antisymm (Fin.find_spec hex) (hle.trans hx.1)
    have hsv : s.val = r.val + 1 := by
      simpa using congrArg Fin.val (hMono.injective (le_antisymm hle (hxr ▸ hx.1))).symm
    let i : Fin m := ⟨r.val, by omega⟩
    have hic : i.castSucc = r := Fin.ext rfl; have his : i.succ = s := Fin.ext (by simp [i, hsv])
    have hin : (i.castSucc.succ : Fin (m + 2)) = i.succ.castSucc := Fin.ext rfl
    rw [← hic, ← his]
    have hxi : x = nodes i.castSucc.succ := by simpa [hic] using hxr
    rw [hxi, hVal i, ← hin]

private lemma glue_eq_of_mem_Ioo {m : ℕ} {nodes : Fin (m + 2) → ℝ}
    (uSub : Fin (m + 1) → ℝ → ℝ → ℝ) (hMono : StrictMono nodes)
    {s : Fin (m + 1)} {t x : ℝ} (hx : x ∈ Ioo (nodes s.castSucc) (nodes s.succ)) :
    glueLinearDiffusionSubdomains nodes uSub t x = uSub s t x := by
  classical
  have hex : ∃ r : Fin (m + 1), x ≤ nodes r.succ := ⟨s, hx.2.le⟩
  simp only [glueLinearDiffusionSubdomains, hex, ↓reduceDIte]
  set r := Fin.find (fun r : Fin (m + 1) ↦ x ≤ nodes r.succ) hex
  rcases eq_or_lt_of_le (not_lt.mp fun hlt ↦ Fin.find_min hex hlt hx.2.le) with rfl | hrs
  · rfl
  · exfalso; linarith [hx.1, Fin.find_spec hex,
      hMono.monotone (show (r.succ : Fin (m + 2)) ≤ s.castSucc from hrs)]

private lemma glue_continuousOn {m : ℕ} {nodes : Fin (m + 2) → ℝ}
    {uSub : Fin (m + 1) → ℝ → ℝ → ℝ} (hMono : StrictMono nodes) {t : ℝ}
    (hVal : ∀ i : Fin m,
      uSub i.castSucc t (nodes i.castSucc.succ) = uSub i.succ t (nodes i.succ.castSucc))
    (hContSub : ∀ s : Fin (m + 1),
      ContinuousOn (uSub s t) (Icc (nodes s.castSucc) (nodes s.succ))) :
    ContinuousOn (glueLinearDiffusionSubdomains nodes uSub t)
      (Icc (nodes 0) (nodes (Fin.last (m + 1)))) := by
  have hp : ∀ (k : ℕ) (hk : k ≤ m + 1),
      ContinuousOn (glueLinearDiffusionSubdomains nodes uSub t)
        (Icc (nodes 0) (nodes ⟨k, Nat.lt_succ_of_le hk⟩)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      let s : Fin (m + 1) := ⟨k, hk⟩
      have hun : Icc (nodes 0) (nodes s.castSucc) ∪ Icc (nodes s.castSucc) (nodes s.succ) =
          Icc (nodes 0) (nodes s.succ) :=
        Icc_union_Icc_eq_Icc (hMono.monotone (Fin.zero_le _)) (hMono.monotone s.castSucc_le_succ)
      rw [show (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (m + 2)) = s.succ from Fin.ext rfl, ← hun]
      exact ((show (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (m + 2)) =
          s.castSucc from Fin.ext rfl) ▸
        ih (Nat.le_of_succ_le hk)).union_of_isClosed ((hContSub s).congr
          fun _ hx ↦ glue_eq_of_mem_Icc hMono hVal hx) isClosed_Icc isClosed_Icc
  simpa [Fin.last] using hp (m + 1) le_rfl

private lemma glue_isLinearDiffusionSol {m : ℕ} {I : Set ℝ} {nodes : Fin (m + 2) → ℝ}
    {a : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {gL gR uInit : ℝ → ℝ}
    {uSub : Fin (m + 1) → ℝ → ℝ → ℝ} {s : Fin (m + 1)} (hMono : StrictMono nodes)
    (hs : IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f gL gR uInit (uSub s))
    (hVal : ∀ t ∈ I, ∀ i : Fin m,
      uSub i.castSucc t (nodes i.castSucc.succ) = uSub i.succ t (nodes i.succ.castSucc)) :
    IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f gL gR uInit
      (glueLinearDiffusionSubdomains nodes uSub) := by
  let uGlobal := glueLinearDiffusionSubdomains nodes uSub
  have hEq : ∀ τ, EqOn (uGlobal τ) (uSub s τ) (Ioo (nodes s.castSucc) (nodes s.succ)) :=
    fun τ _ hx ↦ glue_eq_of_mem_Ioo uSub hMono hx
  refine ⟨fun t ht ↦ (hs.1 t ht).congr (fun _ hx ↦ glue_eq_of_mem_Icc hMono (hVal t ht) hx),
    fun x hx ↦ (hs.2.1 x hx).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ hEq τ hx) (hEq 0 hx),
    fun t ht x hx ↦ ?_, fun t ht ↦ ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
  · rcases hs.2.2.1 t ht x hx with ⟨hdt, hdx, hfq, hpde⟩
    have hEvS : uGlobal t =ᶠ[𝓝 x] uSub s t :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦ hEq t hy
    have hEvT : (fun τ ↦ uGlobal τ x) = fun τ ↦ uSub s τ x := funext fun τ ↦ hEq τ hx
    have hEvQ : (fun y ↦ linearDiffusionFlux a uGlobal t y) =ᶠ[𝓝 x]
        fun y ↦ linearDiffusionFlux a (uSub s) t y := by
      filter_upwards [isOpen_Ioo.eventually_mem hx] with y hy
      have hEvY : uGlobal t =ᶠ[𝓝 y] uSub s t :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun _ hz ↦ hEq t hz
      simp only [linearDiffusionFlux, hEvY.deriv_eq]
    refine ⟨hEvT ▸ hdt, hEvS.differentiableAt_iff.mpr hdx, hEvQ.differentiableAt_iff.mpr hfq, ?_⟩
    rwa [hEvT, hEvQ.deriv_eq]
  · have hg : glueLinearDiffusionSubdomains nodes uSub t (nodes s.castSucc) =
        uSub s t (nodes s.castSucc) :=
      glue_eq_of_mem_Icc hMono (hVal t ht) ⟨le_rfl, hMono.monotone s.castSucc_le_succ⟩
    exact hg.trans (hs.2.2.2.1 t ht).1
  · have hg : glueLinearDiffusionSubdomains nodes uSub t (nodes s.succ) =
        uSub s t (nodes s.succ) :=
      glue_eq_of_mem_Icc hMono (hVal t ht) ⟨hMono.monotone s.castSucc_le_succ, le_rfl⟩
    exact hg.trans (hs.2.2.2.1 t ht).2
  · have h0 : uGlobal 0 x = uSub s 0 x := hEq 0 hx
    exact h0.trans (hs.2.2.2.2 x hx)

/-- **Global Piecewise Gluing of $0$/$1$ Superposed Subdomain Solutions** (Section 4.1, line 236):
for zero-initial-data $0$/$1$ basis functions (`0 ∉ I` non-vacuity guard), the glued field
`glueLinearDiffusionSubdomains nodes uSub` is continuous on `[nodes 0, nodes (m+1)]`, satisfies
outer BCs `(uLeft, uRight)`, solves `IsLinearDiffusionSol` on every subdomain, and has equal
left/right spatial derivatives across interior interfaces when flux matches and `a ≠ 0`. -/
theorem linearDiffusion_dd_global_gluing {m : ℕ} (I : Set ℝ) (_h0 : (0 : ℝ) ∉ I)
    (nodes : Fin (m + 2) → ℝ) (hMono : StrictMono nodes) (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (uInit : Fin (m + 1) → ℝ → ℝ) (v₀ φL φR : Fin (m + 1) → ℝ → ℝ → ℝ)
    (hv₀ : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f
      (fun _ ↦ 0) (fun _ ↦ 0) (uInit s) (v₀ s))
    (hφL : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (φL s))
    (hφR : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (φR s))
    (uLeft uRight : ℝ) (α : Fin m → ℝ) :
    let uSub : Fin (m + 1) → ℝ → ℝ → ℝ := fun s t x ↦
      v₀ s t x + extendInterfaceVals uLeft uRight α s.castSucc * φL s t x +
        extendInterfaceVals uLeft uRight α s.succ * φR s t x
    let uGlobal : ℝ → ℝ → ℝ := glueLinearDiffusionSubdomains nodes uSub
    (∀ t ∈ I, ContinuousOn (uGlobal t) (Icc (nodes 0) (nodes (Fin.last (m + 1))))) ∧
    (∀ t ∈ I, uGlobal t (nodes 0) = uLeft ∧ uGlobal t (nodes (Fin.last (m + 1))) = uRight) ∧
    (∀ s : Fin (m + 1), IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f
      (fun _ ↦ extendInterfaceVals uLeft uRight α s.castSucc)
      (fun _ ↦ extendInterfaceVals uLeft uRight α s.succ) (uInit s) uGlobal) ∧
    (∀ {t : ℝ}, t ∈ I →
      (∀ s : Fin (m + 1), DifferentiableAt ℝ (v₀ s t) (nodes s.castSucc) ∧
        DifferentiableAt ℝ (φL s t) (nodes s.castSucc) ∧
        DifferentiableAt ℝ (φR s t) (nodes s.castSucc)) →
      (∀ s : Fin (m + 1), DifferentiableAt ℝ (v₀ s t) (nodes s.succ) ∧
        DifferentiableAt ℝ (φL s t) (nodes s.succ) ∧
        DifferentiableAt ℝ (φR s t) (nodes s.succ)) →
      (interfaceFluxSystemMatrix (fun s ↦ linearDiffusionFlux a (φL s) t (nodes s.castSucc))
        (fun s ↦ linearDiffusionFlux a (φR s) t (nodes s.castSucc))
        (fun s ↦ linearDiffusionFlux a (φL s) t (nodes s.succ))
        (fun s ↦ linearDiffusionFlux a (φR s) t (nodes s.succ))).mulVec α =
      interfaceFluxRHS (fun s ↦ linearDiffusionFlux a (v₀ s) t (nodes s.castSucc))
        (fun s ↦ linearDiffusionFlux a (v₀ s) t (nodes s.succ))
        (fun s ↦ linearDiffusionFlux a (φR s) t (nodes s.castSucc))
        (fun s ↦ linearDiffusionFlux a (φL s) t (nodes s.succ)) uLeft uRight →
      ∀ i : Fin m, a (nodes i.castSucc.succ) ≠ 0 →
        deriv (uSub i.castSucc t) (nodes i.castSucc.succ) =
          deriv (uSub i.succ t) (nodes i.succ.castSucc)) := by
  intro uSub uGlobal
  have huSubSol : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f
      (fun _ ↦ extendInterfaceVals uLeft uRight α s.castSucc)
      (fun _ ↦ extendInterfaceVals uLeft uRight α s.succ) (uInit s) (uSub s) := fun s ↦
    linearDiffusion_superposition_zeroInit I _h0 _ _ a f _ _ _ _ _ _ (hv₀ s) (hφL s) (hφR s)
  have hVal : ∀ t ∈ I, ∀ i : Fin m,
      uSub i.castSucc t (nodes i.castSucc.succ) = uSub i.succ t (nodes i.succ.castSucc) :=
    fun t ht i ↦ by
      have h := subdomainSuperposition_interface_val_eq I nodes a f uInit
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) v₀ φL φR hv₀ hφL hφR ht uLeft uRight α i
      exact h.1.trans h.2.symm
  have hCont : ∀ t ∈ I, ContinuousOn (uGlobal t) (Icc (nodes 0) (nodes (Fin.last (m + 1)))) :=
    fun t ht ↦ glue_continuousOn hMono (hVal t ht) fun s ↦ (huSubSol s).1 t ht
  refine ⟨hCont, fun t ht ↦ ⟨?_, ?_⟩, fun s ↦ ?_, ?_⟩
  · have hbc := (subdomainSuperposition_outer_bc_eq I nodes a f uInit (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      v₀ φL φR hv₀ hφL hφR ht uLeft uRight α).1
    change uSub 0 t (nodes 0) = uLeft at hbc
    rwa [← glue_eq_of_mem_Icc hMono (hVal t ht)
      (show nodes 0 ∈ Icc (nodes (0 : Fin (m + 1)).castSucc) (nodes (0 : Fin (m + 1)).succ) from
        ⟨le_rfl, hMono.monotone (0 : Fin (m + 1)).castSucc_le_succ⟩)] at hbc
  · have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
    have hbc := (subdomainSuperposition_outer_bc_eq I nodes a f uInit (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      v₀ φL φR hv₀ hφL hφR ht uLeft uRight α).2
    change uSub (Fin.last m) t (nodes (Fin.last (m + 1))) = uRight at hbc
    rwa [← glue_eq_of_mem_Icc hMono (hVal t ht)
      (show nodes (Fin.last (m + 1)) ∈
          Icc (nodes (Fin.last m).castSucc) (nodes (Fin.last m).succ) from
        ⟨hMono.monotone (by rw [← hsucc]; exact (Fin.last m).castSucc_le_succ),
          by simp [hsucc]⟩)] at hbc
  · exact glue_isLinearDiffusionSol hMono (huSubSol s) hVal
  · intro t _ hDiffL hDiffR hSys i haNe
    have hFlux := (subdomainSuperposition_fluxContinuity_iff nodes a v₀ φL φR t
      hDiffL hDiffR uLeft uRight α).mpr hSys i
    have hin : (i.castSucc.succ : Fin (m + 2)) = i.succ.castSucc := Fin.ext rfl
    change a _ * deriv (uSub i.castSucc t) _ = a _ * deriv (uSub i.succ t) _ at hFlux
    rw [← hin] at hFlux; exact mul_left_cancel₀ haNe hFlux

/-- General initial-data variant of `linearDiffusion_dd_global_gluing` allowing boundary-compatible
initial profiles `φLInit, φRInit` on `I` (valid even when `0 ∈ I`). -/
theorem linearDiffusion_dd_global_gluing_withInit {m : ℕ} (I : Set ℝ) (nodes : Fin (m + 2) → ℝ)
    (hMono : StrictMono nodes) (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (uInit φLInit φRInit : Fin (m + 1) → ℝ → ℝ) (v₀ φL φR : Fin (m + 1) → ℝ → ℝ → ℝ)
    (hv₀ : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f
      (fun _ ↦ 0) (fun _ ↦ 0) (uInit s) (v₀ s))
    (hφL : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (φLInit s) (φL s))
    (hφR : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a
      (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (φRInit s) (φR s))
    (uLeft uRight : ℝ) (α : Fin m → ℝ) :
    let uSub : Fin (m + 1) → ℝ → ℝ → ℝ := fun s t x ↦
      v₀ s t x + extendInterfaceVals uLeft uRight α s.castSucc * φL s t x +
        extendInterfaceVals uLeft uRight α s.succ * φR s t x
    let uGlobal : ℝ → ℝ → ℝ := glueLinearDiffusionSubdomains nodes uSub
    (∀ t ∈ I, ContinuousOn (uGlobal t) (Icc (nodes 0) (nodes (Fin.last (m + 1))))) ∧
    (∀ t ∈ I, uGlobal t (nodes 0) = uLeft ∧ uGlobal t (nodes (Fin.last (m + 1))) = uRight) ∧
    (∀ s : Fin (m + 1), IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f
      (fun _ ↦ extendInterfaceVals uLeft uRight α s.castSucc)
      (fun _ ↦ extendInterfaceVals uLeft uRight α s.succ)
      (fun x ↦ uInit s x + extendInterfaceVals uLeft uRight α s.castSucc * φLInit s x +
        extendInterfaceVals uLeft uRight α s.succ * φRInit s x) uGlobal) := by
  intro uSub uGlobal
  have huSubSol : ∀ s, IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f
      (fun _ ↦ extendInterfaceVals uLeft uRight α s.castSucc)
      (fun _ ↦ extendInterfaceVals uLeft uRight α s.succ)
      (fun x ↦ uInit s x + extendInterfaceVals uLeft uRight α s.castSucc * φLInit s x +
        extendInterfaceVals uLeft uRight α s.succ * φRInit s x) (uSub s) := fun s ↦
    linearDiffusion_superposition I _ _ a f _ _ _ _ _ _ _ _ (hv₀ s) (hφL s) (hφR s)
  have hVal : ∀ t ∈ I, ∀ i : Fin m,
      uSub i.castSucc t (nodes i.castSucc.succ) = uSub i.succ t (nodes i.succ.castSucc) :=
    fun t ht i ↦ by
      have h := subdomainSuperposition_interface_val_eq I nodes a f uInit φLInit φRInit
        v₀ φL φR hv₀ hφL hφR ht uLeft uRight α i
      exact h.1.trans h.2.symm
  have hCont : ∀ t ∈ I, ContinuousOn (uGlobal t) (Icc (nodes 0) (nodes (Fin.last (m + 1)))) :=
    fun t ht ↦ glue_continuousOn hMono (hVal t ht) fun s ↦ (huSubSol s).1 t ht
  refine ⟨hCont, fun t ht ↦ ⟨?_, ?_⟩, fun s ↦ ?_⟩
  · have hbc := (subdomainSuperposition_outer_bc_eq I nodes a f uInit φLInit φRInit
      v₀ φL φR hv₀ hφL hφR ht uLeft uRight α).1
    change uSub 0 t (nodes 0) = uLeft at hbc
    rwa [← glue_eq_of_mem_Icc hMono (hVal t ht)
      (show nodes 0 ∈ Icc (nodes (0 : Fin (m + 1)).castSucc) (nodes (0 : Fin (m + 1)).succ) from
        ⟨le_rfl, hMono.monotone (0 : Fin (m + 1)).castSucc_le_succ⟩)] at hbc
  · have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
    have hbc := (subdomainSuperposition_outer_bc_eq I nodes a f uInit φLInit φRInit
      v₀ φL φR hv₀ hφL hφR ht uLeft uRight α).2
    change uSub (Fin.last m) t (nodes (Fin.last (m + 1))) = uRight at hbc
    rwa [← glue_eq_of_mem_Icc hMono (hVal t ht)
      (show nodes (Fin.last (m + 1)) ∈
          Icc (nodes (Fin.last m).castSucc) (nodes (Fin.last m).succ) from
        ⟨hMono.monotone (by rw [← hsucc]; exact (Fin.last m).castSucc_le_succ),
          by simp [hsucc]⟩)] at hbc
  · exact glue_isLinearDiffusionSol hMono (huSubSol s) hVal

end InterfaceSystem

/-! ### Continuous-time transient linear-diffusion DD with time-varying traces -/

section TransientInterfaceDD

/-- Time-dependent boundary/interface trace family extending interior traces
`α : Fin m → ℝ → ℝ` by the outer Dirichlet values `uLeft` (at `0`) and `uRight` (at `m + 1`). -/
def linearInterfaceTrace {m : ℕ} (uLeft uRight : ℝ) (α : Fin m → ℝ → ℝ)
    (k : Fin (m + 2)) (t : ℝ) : ℝ :=
  if _ : k.val = 0 then uLeft
  else if _ : k.val = m + 1 then uRight
  else α ⟨k.val - 1, by omega⟩ t

theorem linearInterfaceTrace_def {m : ℕ} (uLeft uRight : ℝ) (α : Fin m → ℝ → ℝ)
    (k : Fin (m + 2)) (t : ℝ) :
    linearInterfaceTrace uLeft uRight α k t =
      if _ : k.val = 0 then uLeft
      else if _ : k.val = m + 1 then uRight
      else α ⟨k.val - 1, by omega⟩ t := by
  rfl

@[simp, grind =]
theorem linearInterfaceTrace_zero {m : ℕ} (uLeft uRight : ℝ) (α : Fin m → ℝ → ℝ) (t : ℝ) :
    linearInterfaceTrace uLeft uRight α 0 t = uLeft := by
  simp [linearInterfaceTrace]

@[simp, grind =]
theorem linearInterfaceTrace_last {m : ℕ} (uLeft uRight : ℝ) (α : Fin m → ℝ → ℝ) (t : ℝ) :
    linearInterfaceTrace uLeft uRight α (Fin.last (m + 1)) t = uRight := by
  simp [linearInterfaceTrace]

@[simp, grind =]
theorem linearInterfaceTrace_castSucc_succ {m : ℕ} (uLeft uRight : ℝ) (α : Fin m → ℝ → ℝ)
    (i : Fin m) (t : ℝ) :
    linearInterfaceTrace uLeft uRight α i.castSucc.succ t = α i t := by
  dsimp [linearInterfaceTrace]
  simp only [Nat.add_right_cancel_iff, ite_eq_right_iff]
  intro _
  omega

theorem linearInterfaceTrace_succ_castSucc {m : ℕ} (uLeft uRight : ℝ) (α : Fin m → ℝ → ℝ)
    (i : Fin m) (t : ℝ) :
    linearInterfaceTrace uLeft uRight α i.succ.castSucc t = α i t := by
  simp [show (i.succ.castSucc : Fin (m + 2)) = i.castSucc.succ from Fin.ext rfl]

/-- Continuous-time domain-decomposition interface matching for the 1D linear diffusion PDE with
time-dependent interface traces `α : Fin m → ℝ → ℝ` and one-sided fluxes
`linearDiffusionFluxWithin`. -/
def IsLinearDiffusionInterfaceMatched {m : ℕ} (I : Set ℝ) (nodes : Fin (m + 2) → ℝ)
    (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (uLeft uRight : ℝ) (uInit : ℝ → ℝ)
    (α : Fin m → ℝ → ℝ) (uSub : Fin (m + 1) → ℝ → ℝ → ℝ) : Prop :=
  StrictMono nodes ∧
  (∀ s : Fin (m + 1), IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f
    (linearInterfaceTrace uLeft uRight α s.castSucc)
    (linearInterfaceTrace uLeft uRight α s.succ) uInit (uSub s)) ∧
  (∀ t ∈ I, ∀ i : Fin m,
    DifferentiableWithinAt ℝ (uSub i.castSucc t)
      (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) (nodes i.castSucc.succ) ∧
    DifferentiableWithinAt ℝ (uSub i.succ t)
      (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) (nodes i.succ.castSucc) ∧
    linearDiffusionFluxWithin (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) a
      (uSub i.castSucc) t (nodes i.castSucc.succ) =
    linearDiffusionFluxWithin (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) a
      (uSub i.succ) t (nodes i.succ.castSucc))

theorem isLinearDiffusionInterfaceMatched_def {m : ℕ} (I : Set ℝ) (nodes : Fin (m + 2) → ℝ)
    (a : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (uLeft uRight : ℝ) (uInit : ℝ → ℝ)
    (α : Fin m → ℝ → ℝ) (uSub : Fin (m + 1) → ℝ → ℝ → ℝ) :
    IsLinearDiffusionInterfaceMatched I nodes a f uLeft uRight uInit α uSub ↔
      StrictMono nodes ∧
      (∀ s : Fin (m + 1), IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f
        (linearInterfaceTrace uLeft uRight α s.castSucc)
        (linearInterfaceTrace uLeft uRight α s.succ) uInit (uSub s)) ∧
      (∀ t ∈ I, ∀ i : Fin m,
        DifferentiableWithinAt ℝ (uSub i.castSucc t)
          (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) (nodes i.castSucc.succ) ∧
        DifferentiableWithinAt ℝ (uSub i.succ t)
          (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) (nodes i.succ.castSucc) ∧
        linearDiffusionFluxWithin (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) a
          (uSub i.castSucc) t (nodes i.castSucc.succ) =
        linearDiffusionFluxWithin (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) a
          (uSub i.succ) t (nodes i.succ.castSucc)) :=
  Iff.rfl

/-- Restriction of a global `IsLinearDiffusionSol` across any strictly increasing partition `nodes`
yields a matched collection with time-dependent interface trace `α i t = u t (nodes (i + 1))`. -/
theorem IsLinearDiffusionSol.toIsLinearDiffusionInterfaceMatched {m : ℕ} {I : Set ℝ} {L : ℝ}
    {a : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {uLeft uRight : ℝ} {uInit : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSol : IsLinearDiffusionSol I 0 L a f (fun _ ↦ uLeft) (fun _ ↦ uRight) uInit u)
    {nodes : Fin (m + 2) → ℝ} (hMono : StrictMono nodes)
    (hLeft : nodes 0 = 0) (hRight : nodes (Fin.last (m + 1)) = L) :
    IsLinearDiffusionInterfaceMatched I nodes a f uLeft uRight uInit
      (fun i t ↦ u t (nodes i.castSucc.succ)) (fun _ ↦ u) := by
  have hSubIcc : ∀ s : Fin (m + 1), Icc (nodes s.castSucc) (nodes s.succ) ⊆ Icc 0 L := fun s x hx ↦
    ⟨hLeft ▸ (hMono.monotone (Fin.zero_le s.castSucc)).trans hx.1,
      hRight ▸ hx.2.trans (hMono.monotone (Fin.le_last s.succ))⟩
  have hSubIoo : ∀ s : Fin (m + 1), Ioo (nodes s.castSucc) (nodes s.succ) ⊆ Ioo 0 L := fun s x hx ↦
    ⟨lt_of_le_of_lt (hLeft ▸ hMono.monotone (Fin.zero_le s.castSucc)) hx.1,
      lt_of_lt_of_le hx.2 (hRight ▸ hMono.monotone (Fin.le_last s.succ))⟩
  refine ⟨hMono, fun s ↦ ?_, fun t ht i ↦ ?_⟩
  · refine ⟨fun t ht ↦ (hSol.1 t ht).mono (hSubIcc s),
      fun x hx ↦ hSol.2.1 x (hSubIoo s hx),
      fun t ht x hx ↦ hSol.2.2.1 t ht x (hSubIoo s hx),
      fun t ht ↦ ⟨?_, ?_⟩, fun x hx ↦ hSol.2.2.2.2 x (hSubIoo s hx)⟩
    · by_cases hs0 : s.val = 0
      · have hsEq : (s.castSucc : Fin (m + 2)) = 0 := Fin.ext hs0
        simp [hsEq, hLeft, (hSol.2.2.2.1 t ht).1]
      · let i : Fin m := ⟨s.val - 1, by omega⟩
        have hsEq : (s.castSucc : Fin (m + 2)) = i.castSucc.succ := Fin.ext (by simp [i]; omega)
        rw [hsEq, linearInterfaceTrace_castSucc_succ]
    · by_cases hsm : s.val = m
      · have hsEq : (s.succ : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (by simp [hsm])
        simp [hsEq, hRight, (hSol.2.2.2.1 t ht).2]
      · let i : Fin m := ⟨s.val, by omega⟩
        have hsEq : (s.succ : Fin (m + 2)) = i.castSucc.succ := Fin.ext rfl
        rw [hsEq, linearInterfaceTrace_castSucc_succ]
  · have hmem : nodes i.castSucc.succ ∈ Ioo 0 L :=
      ⟨hLeft ▸ hMono (Fin.succ_pos i.castSucc),
        hRight ▸ hMono (Fin.lt_def.mpr (by change i.val + 1 < m + 1; omega))⟩
    have hDiff : DifferentiableAt ℝ (u t) (nodes i.castSucc.succ) := (hSol.2.2.1 t ht _ hmem).2.1
    have hin : (i.succ.castSucc : Fin (m + 2)) = i.castSucc.succ := Fin.ext rfl
    refine ⟨hDiff.differentiableWithinAt, hin ▸ hDiff.differentiableWithinAt, ?_⟩
    have huL := uniqueDiffOn_Icc (hMono i.castSucc.castSucc_lt_succ)
      (nodes i.castSucc.succ) ⟨(hMono i.castSucc.castSucc_lt_succ).le, le_rfl⟩
    have huR := uniqueDiffOn_Icc (hMono i.succ.castSucc_lt_succ)
      (nodes i.succ.castSucc) ⟨le_rfl, (hMono i.succ.castSucc_lt_succ).le⟩
    have hDiffR : DifferentiableAt ℝ (u t) (nodes i.succ.castSucc) := hin.symm ▸ hDiff
    rw [linearDiffusionFluxWithin_def, linearDiffusionFluxWithin_def,
      hDiff.derivWithin huL, hDiffR.derivWithin huR, hin]

/-- Global piecewise gluing of a time-dependent matched collection
`IsLinearDiffusionInterfaceMatched`. -/
theorem IsLinearDiffusionInterfaceMatched.glue_global_properties {m : ℕ} {I : Set ℝ} {L : ℝ}
    {nodes : Fin (m + 2) → ℝ} {a : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {uLeft uRight : ℝ}
    {uInit : ℝ → ℝ} {α : Fin m → ℝ → ℝ} {uSub : Fin (m + 1) → ℝ → ℝ → ℝ}
    (hMono : StrictMono nodes) (hLeft : nodes 0 = 0) (hRight : nodes (Fin.last (m + 1)) = L)
    (hMatch : IsLinearDiffusionInterfaceMatched I nodes a f uLeft uRight uInit α uSub) :
    let uGlobal := glueLinearDiffusionSubdomains nodes uSub
    (∀ t ∈ I, ContinuousOn (uGlobal t) (Icc 0 L)) ∧
    (∀ t ∈ I, uGlobal t 0 = uLeft ∧ uGlobal t L = uRight) ∧
    (∀ t ∈ I, ∀ i : Fin m, uGlobal t (nodes i.castSucc.succ) = α i t) ∧
    (∀ s : Fin (m + 1), IsLinearDiffusionSol I (nodes s.castSucc) (nodes s.succ) a f
      (linearInterfaceTrace uLeft uRight α s.castSucc)
      (linearInterfaceTrace uLeft uRight α s.succ) uInit uGlobal) := by
  intro uGlobal
  have hVal : ∀ t ∈ I, ∀ i : Fin m,
      uSub i.castSucc t (nodes i.castSucc.succ) = uSub i.succ t (nodes i.succ.castSucc) := by
    intro t ht i
    have h1 := ((hMatch.2.1 i.castSucc).2.2.2.1 t ht).2
    have h2 := ((hMatch.2.1 i.succ).2.2.2.1 t ht).1
    rw [linearInterfaceTrace_castSucc_succ] at h1
    rw [linearInterfaceTrace_succ_castSucc] at h2
    exact h1.trans h2.symm
  have hCont : ∀ t ∈ I, ContinuousOn (uGlobal t) (Icc 0 L) := fun t ht ↦ by
    rw [← hLeft, ← hRight]
    exact glue_continuousOn hMono (hVal t ht) fun s ↦ (hMatch.2.1 s).1 t ht
  refine ⟨hCont, fun t ht ↦ ⟨?_, ?_⟩, fun t ht i ↦ ?_, fun s ↦ ?_⟩
  · have hbc := ((hMatch.2.1 0).2.2.2.1 t ht).1
    have h0mem : nodes 0 ∈ Icc (nodes (0 : Fin (m + 1)).castSucc) (nodes (0 : Fin (m + 1)).succ) :=
      ⟨le_rfl, hMono.monotone (0 : Fin (m + 1)).castSucc_le_succ⟩
    dsimp only [uGlobal]
    rw [← hLeft, glue_eq_of_mem_Icc hMono (hVal t ht) h0mem]
    simpa using hbc
  · have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
    have hbc := ((hMatch.2.1 (Fin.last m)).2.2.2.1 t ht).2
    have hLmem : nodes (Fin.last (m + 1)) ∈
        Icc (nodes (Fin.last m).castSucc) (nodes (Fin.last m).succ) :=
      ⟨hMono.monotone (by rw [← hsucc]; exact (Fin.last m).castSucc_le_succ), by simp [hsucc]⟩
    dsimp only [uGlobal]
    rw [← hRight, glue_eq_of_mem_Icc hMono (hVal t ht) hLmem]
    simpa [hsucc] using hbc
  · have himem : nodes i.castSucc.succ ∈
        Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ) :=
      ⟨hMono.monotone i.castSucc.castSucc_le_succ, le_rfl⟩
    dsimp only [uGlobal]
    rw [glue_eq_of_mem_Icc hMono (hVal t ht) himem,
      ((hMatch.2.1 i.castSucc).2.2.2.1 t ht).2, linearInterfaceTrace_castSucc_succ]
  · exact glue_isLinearDiffusionSol hMono (hMatch.2.1 s) hVal

end TransientInterfaceDD

/-! ### Semi-discrete / time-stepped elliptic 1D DD with scalar `0`/`1` superposition (§4.1) -/

section SemiDiscreteStepDD

/-- Spatial diffusive flux `q(x) = a(x) * ∂_x u(x)` for a single time-step or steady-state field. -/
noncomputable def linearStepFlux (a : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  a x * deriv u x

theorem linearStepFlux_def (a : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    linearStepFlux a u x = a x * deriv u x := by
  rfl

/-- One-sided spatial diffusive flux `q_s(x) = a(x) * derivWithin u s x` on a subdomain `s`. -/
noncomputable def linearStepFluxWithin (s : Set ℝ) (a : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  a x * derivWithin u s x

theorem linearStepFluxWithin_def (s : Set ℝ) (a : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    linearStepFluxWithin s a u x = a x * derivWithin u s x := by
  rfl

/-- Single-step (elliptic/Helmholtz) 1D linear diffusion BVP on `(xL, xR)`:
`c * u(x) - ∂_x (a(x) ∂_x u(x)) = rhs(x)` with `ContinuousOn u [xL, xR]` and Dirichlet BCs
`u(xL) = gL`, `u(xR) = gR`. Models both implicit time-stepping (`c = 1 / Δt`,
`rhs = f^n + u^{n-1} / Δt`) and steady state (`c = 0`, `rhs = f`). -/
def IsLinearDiffusionStepSol (xL xR c : ℝ) (a rhs : ℝ → ℝ) (gL gR : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc xL xR) ∧
  (∀ x ∈ Ioo xL xR, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (linearStepFlux a u) x ∧
    c * u x - deriv (linearStepFlux a u) x = rhs x) ∧
  (u xL = gL ∧ u xR = gR)

theorem isLinearDiffusionStepSol_def (xL xR c : ℝ) (a rhs : ℝ → ℝ) (gL gR : ℝ) (u : ℝ → ℝ) :
    IsLinearDiffusionStepSol xL xR c a rhs gL gR u ↔
      ContinuousOn u (Icc xL xR) ∧
      (∀ x ∈ Ioo xL xR, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (linearStepFlux a u) x ∧
        c * u x - deriv (linearStepFlux a u) x = rhs x) ∧
      (u xL = gL ∧ u xR = gR) :=
  Iff.rfl

theorem isLinearDiffusionStepSol_iff (xL xR c : ℝ) (a rhs : ℝ → ℝ) (gL gR : ℝ) (u : ℝ → ℝ) :
    IsLinearDiffusionStepSol xL xR c a rhs gL gR u ↔
      ContinuousOn u (Icc xL xR) ∧
      (∀ x ∈ Ioo xL xR, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (linearStepFlux a u) x ∧
        c * u x - deriv (linearStepFlux a u) x = rhs x) ∧
      (u xL = gL ∧ u xR = gR) :=
  Iff.rfl

/-- **Exact Scalar $0$/$1$ Superposition for Semi-Discrete Time-Stepped Linear Diffusion**
(Section 4.1, line 236): at any time step, `v₀ + αL * φL + αR * φR` solves
`IsLinearDiffusionStepSol` with interface values `(αL, αR)` for arbitrary scalars `αL, αR : ℝ`. -/
theorem linearDiffusionStep_superposition (xL xR c : ℝ) (a rhs : ℝ → ℝ)
    (v₀ φL φR : ℝ → ℝ) (αL αR : ℝ)
    (hv₀ : IsLinearDiffusionStepSol xL xR c a rhs 0 0 v₀)
    (hφL : IsLinearDiffusionStepSol xL xR c a (fun _ ↦ 0) 1 0 φL)
    (hφR : IsLinearDiffusionStepSol xL xR c a (fun _ ↦ 0) 0 1 φR) :
    IsLinearDiffusionStepSol xL xR c a rhs αL αR
      (fun x ↦ v₀ x + αL * φL x + αR * φR x) := by
  refine ⟨((hv₀.1).add ((hφL.1).const_smul αL)).add ((hφR.1).const_smul αR), fun x hx ↦ ?_, ?_⟩
  · rcases hv₀.2.1 x hx with ⟨hxv, hfv, hpdev⟩
    rcases hφL.2.1 x hx with ⟨hxL, hfL, hpdeL⟩
    rcases hφR.2.1 x hx with ⟨hxR, hfR, hpdeR⟩
    have hfq_eq : (fun y ↦ linearStepFlux a (fun z ↦ v₀ z + αL * φL z + αR * φR z) y) =ᶠ[𝓝 x]
        fun y ↦ linearStepFlux a v₀ y + αL * linearStepFlux a φL y +
          αR * linearStepFlux a φR y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have hvy := (hv₀.2.1 y hy).1; have hLy := (hφL.2.1 y hy).1; have hRy := (hφR.2.1 y hy).1
      simp only [linearStepFlux]
      have hd1 : deriv (fun z ↦ v₀ z + αL * φL z + αR * φR z) y =
          deriv (fun z ↦ v₀ z + αL * φL z) y + deriv (fun z ↦ αR * φR z) y :=
        deriv_add (hvy.add (hLy.const_mul αL)) (hRy.const_mul αR)
      have hd2 : deriv (fun z ↦ v₀ z + αL * φL z) y =
          deriv v₀ y + deriv (fun z ↦ αL * φL z) y := deriv_add hvy (hLy.const_mul αL)
      rw [hd1, hd2, deriv_const_mul _ hLy, deriv_const_mul _ hRy]
      ring
    have hfq := ((hfv.hasDerivAt.add (hfL.hasDerivAt.const_mul αL)).add
      (hfR.hasDerivAt.const_mul αR)).congr_of_eventuallyEq hfq_eq
    refine ⟨(hxv.add (hxL.const_mul αL)).add (hxR.const_mul αR), hfq.differentiableAt, ?_⟩
    rw [hfq.deriv]
    linear_combination hpdev + αL * hpdeL + αR * hpdeR
  · simp [hv₀.2.2.1, hv₀.2.2.2, hφL.2.2.1, hφL.2.2.2, hφR.2.2.1, hφR.2.2.2]

private lemma stepFluxWithin_superpose {xL xR : ℝ} (_hx : xL < xR) (a v φL φR : ℝ → ℝ)
    {pt : ℝ} (_hpt : pt ∈ Icc xL xR)
    (hv : DifferentiableWithinAt ℝ v (Icc xL xR) pt)
    (hL : DifferentiableWithinAt ℝ φL (Icc xL xR) pt)
    (hR : DifferentiableWithinAt ℝ φR (Icc xL xR) pt) (cL cR : ℝ) :
    linearStepFluxWithin (Icc xL xR) a (fun y ↦ v y + cL * φL y + cR * φR y) pt =
      linearStepFluxWithin (Icc xL xR) a v pt + cL * linearStepFluxWithin (Icc xL xR) a φL pt +
        cR * linearStepFluxWithin (Icc xL xR) a φR pt := by
  simp only [linearStepFluxWithin]
  have hd1 : derivWithin (fun y ↦ v y + cL * φL y + cR * φR y) (Icc xL xR) pt =
      derivWithin (fun y ↦ v y + cL * φL y) (Icc xL xR) pt +
        derivWithin (fun y ↦ cR * φR y) (Icc xL xR) pt :=
    derivWithin_add (hv.add (hL.const_mul cL)) (hR.const_mul cR)
  have hd2 : derivWithin (fun y ↦ v y + cL * φL y) (Icc xL xR) pt =
      derivWithin v (Icc xL xR) pt + derivWithin (fun y ↦ cL * φL y) (Icc xL xR) pt :=
    derivWithin_add hv (hL.const_mul cL)
  rw [hd1, hd2, derivWithin_const_mul cL hL, derivWithin_const_mul cR hR]
  ring

/-- Exact equivalence between one-sided interface flux continuity of superposed semi-discrete
subdomain solutions and the tridiagonal system
`interfaceFluxSystemMatrix *ᵥ α = interfaceFluxRHS`. -/
theorem linearDiffusionStep_fluxContinuity_iff {m : ℕ} (nodes : Fin (m + 2) → ℝ)
    (hMono : StrictMono nodes) (a : ℝ → ℝ) (v₀ φL φR : Fin (m + 1) → ℝ → ℝ)
    (hDiffL : ∀ s : Fin (m + 1),
      DifferentiableWithinAt ℝ (v₀ s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.castSucc) ∧
      DifferentiableWithinAt ℝ (φL s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.castSucc) ∧
      DifferentiableWithinAt ℝ (φR s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.castSucc))
    (hDiffR : ∀ s : Fin (m + 1),
      DifferentiableWithinAt ℝ (v₀ s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.succ) ∧
      DifferentiableWithinAt ℝ (φL s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.succ) ∧
      DifferentiableWithinAt ℝ (φR s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.succ))
    (uLeft uRight : ℝ) (α : Fin m → ℝ) :
    (∀ i : Fin m,
      linearStepFluxWithin (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) a
        (fun y ↦ v₀ i.castSucc y +
          extendInterfaceVals uLeft uRight α i.castSucc.castSucc * φL i.castSucc y +
          extendInterfaceVals uLeft uRight α i.castSucc.succ * φR i.castSucc y)
        (nodes i.castSucc.succ) =
      linearStepFluxWithin (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) a
        (fun y ↦ v₀ i.succ y +
          extendInterfaceVals uLeft uRight α i.succ.castSucc * φL i.succ y +
          extendInterfaceVals uLeft uRight α i.succ.succ * φR i.succ y)
        (nodes i.succ.castSucc)) ↔
    (interfaceFluxSystemMatrix
      (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φL s)
        (nodes s.castSucc))
      (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φR s)
        (nodes s.castSucc))
      (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φL s)
        (nodes s.succ))
      (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φR s)
        (nodes s.succ))).mulVec α =
    interfaceFluxRHS
      (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (v₀ s)
        (nodes s.castSucc))
      (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (v₀ s)
        (nodes s.succ))
      (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φR s)
        (nodes s.castSucc))
      (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φL s)
        (nodes s.succ)) uLeft uRight := by
  have hEL : ∀ (s : Fin (m + 1)) (cL cR : ℝ),
      linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a
          (fun y ↦ v₀ s y + cL * φL s y + cR * φR s y) (nodes s.castSucc) =
        linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (v₀ s) (nodes s.castSucc) +
          cL * linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φL s)
            (nodes s.castSucc) +
          cR * linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φR s)
            (nodes s.castSucc) := fun s ↦
    stepFluxWithin_superpose (hMono s.castSucc_lt_succ) a (v₀ s) (φL s) (φR s)
      ⟨le_rfl, (hMono s.castSucc_lt_succ).le⟩ (hDiffL s).1 (hDiffL s).2.1 (hDiffL s).2.2
  have hER : ∀ (s : Fin (m + 1)) (cL cR : ℝ),
      linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a
          (fun y ↦ v₀ s y + cL * φL s y + cR * φR s y) (nodes s.succ) =
        linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (v₀ s) (nodes s.succ) +
          cL * linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φL s)
            (nodes s.succ) +
          cR * linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φR s)
            (nodes s.succ) := fun s ↦
    stepFluxWithin_superpose (hMono s.castSucc_lt_succ) a (v₀ s) (φL s) (φR s)
      ⟨(hMono s.castSucc_lt_succ).le, le_rfl⟩ (hDiffR s).1 (hDiffR s).2.1 (hDiffR s).2.2
  simp_rw [hER, hEL]
  exact fluxContinuity_iff_interfaceLinearSystem
    (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (v₀ s)
      (nodes s.castSucc))
    (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (v₀ s)
      (nodes s.succ))
    (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φL s)
      (nodes s.castSucc))
    (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φR s)
      (nodes s.castSucc))
    (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φL s)
      (nodes s.succ))
    (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φR s)
      (nodes s.succ))
    uLeft uRight α

/-- Glue single-step subdomain fields `uSub : Fin (m + 1) → ℝ → ℝ` along `nodes`. -/
noncomputable def glueLinearDiffusionStepSubdomains {m : ℕ} (nodes : Fin (m + 2) → ℝ)
    (uSub : Fin (m + 1) → ℝ → ℝ) (x : ℝ) : ℝ :=
  glueLinearDiffusionSubdomains nodes (fun s _ y ↦ uSub s y) 0 x

theorem glueLinearDiffusionStepSubdomains_def {m : ℕ} (nodes : Fin (m + 2) → ℝ)
    (uSub : Fin (m + 1) → ℝ → ℝ) (x : ℝ) :
    glueLinearDiffusionStepSubdomains nodes uSub x =
      glueLinearDiffusionSubdomains nodes (fun s _ y ↦ uSub s y) 0 x := by
  rfl

/-- **Global Piecewise Gluing for Semi-Discrete Time-Stepped Linear Diffusion** (Section 4.1, line
236): for any time step (`c : ℝ`, `rhs : ℝ → ℝ`) without any `0 ∉ I` or time-independence
restriction, scalar $0$/$1$ subdomain superposition glues to a globally continuous field on
`[nodes 0, nodes (m+1)]` matching `(uLeft, uRight)`, solving `IsLinearDiffusionStepSol` on every
subdomain, and matching one-sided interface derivatives when the tridiagonal flux system holds and
`a ≠ 0`. -/
theorem linearDiffusionStep_dd_global_gluing {m : ℕ} (nodes : Fin (m + 2) → ℝ)
    (hMono : StrictMono nodes) (c : ℝ) (a rhs : ℝ → ℝ) (v₀ φL φR : Fin (m + 1) → ℝ → ℝ)
    (hv₀ : ∀ s, IsLinearDiffusionStepSol (nodes s.castSucc) (nodes s.succ) c a rhs 0 0 (v₀ s))
    (hφL : ∀ s, IsLinearDiffusionStepSol (nodes s.castSucc) (nodes s.succ) c a (fun _ ↦ 0)
      1 0 (φL s))
    (hφR : ∀ s, IsLinearDiffusionStepSol (nodes s.castSucc) (nodes s.succ) c a (fun _ ↦ 0)
      0 1 (φR s))
    (uLeft uRight : ℝ) (α : Fin m → ℝ) :
    let uSub : Fin (m + 1) → ℝ → ℝ := fun s x ↦
      v₀ s x + extendInterfaceVals uLeft uRight α s.castSucc * φL s x +
        extendInterfaceVals uLeft uRight α s.succ * φR s x
    let uGlobal : ℝ → ℝ := glueLinearDiffusionStepSubdomains nodes uSub
    ContinuousOn uGlobal (Icc (nodes 0) (nodes (Fin.last (m + 1)))) ∧
    (uGlobal (nodes 0) = uLeft ∧ uGlobal (nodes (Fin.last (m + 1))) = uRight) ∧
    (∀ s : Fin (m + 1), IsLinearDiffusionStepSol (nodes s.castSucc) (nodes s.succ) c a rhs
      (extendInterfaceVals uLeft uRight α s.castSucc)
      (extendInterfaceVals uLeft uRight α s.succ) uGlobal) ∧
    ((∀ s : Fin (m + 1),
        DifferentiableWithinAt ℝ (v₀ s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.castSucc) ∧
        DifferentiableWithinAt ℝ (φL s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.castSucc) ∧
        DifferentiableWithinAt ℝ (φR s) (Icc (nodes s.castSucc) (nodes s.succ))
          (nodes s.castSucc)) →
      (∀ s : Fin (m + 1),
        DifferentiableWithinAt ℝ (v₀ s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.succ) ∧
        DifferentiableWithinAt ℝ (φL s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.succ) ∧
        DifferentiableWithinAt ℝ (φR s) (Icc (nodes s.castSucc) (nodes s.succ)) (nodes s.succ)) →
      (interfaceFluxSystemMatrix
        (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φL s)
          (nodes s.castSucc))
        (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φR s)
          (nodes s.castSucc))
        (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φL s)
          (nodes s.succ))
        (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φR s)
          (nodes s.succ))).mulVec α =
      interfaceFluxRHS
        (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (v₀ s)
          (nodes s.castSucc))
        (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (v₀ s)
          (nodes s.succ))
        (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φR s)
          (nodes s.castSucc))
        (fun s ↦ linearStepFluxWithin (Icc (nodes s.castSucc) (nodes s.succ)) a (φL s)
          (nodes s.succ)) uLeft uRight →
      ∀ i : Fin m, a (nodes i.castSucc.succ) ≠ 0 →
        derivWithin (uSub i.castSucc)
          (Icc (nodes i.castSucc.castSucc) (nodes i.castSucc.succ)) (nodes i.castSucc.succ) =
        derivWithin (uSub i.succ)
          (Icc (nodes i.succ.castSucc) (nodes i.succ.succ)) (nodes i.succ.castSucc)) := by
  intro uSub uGlobal
  have huSubSol : ∀ s, IsLinearDiffusionStepSol (nodes s.castSucc) (nodes s.succ) c a rhs
      (extendInterfaceVals uLeft uRight α s.castSucc)
      (extendInterfaceVals uLeft uRight α s.succ) (uSub s) := fun s ↦
    linearDiffusionStep_superposition _ _ c a rhs _ _ _ _ _ (hv₀ s) (hφL s) (hφR s)
  have hVal : ∀ i : Fin m,
      uSub i.castSucc (nodes i.castSucc.succ) = uSub i.succ (nodes i.succ.castSucc) := fun i ↦ by
    have hin : (i.succ.castSucc : Fin (m + 2)) = i.castSucc.succ := Fin.ext rfl
    rw [(huSubSol i.castSucc).2.2.2, (huSubSol i.succ).2.2.1, hin]
  have hEqIcc : ∀ {s : Fin (m + 1)} {x : ℝ}, x ∈ Icc (nodes s.castSucc) (nodes s.succ) →
      uGlobal x = uSub s x := fun {s x} hx ↦
    glue_eq_of_mem_Icc (uSub := fun r _ y ↦ uSub r y) hMono (fun i ↦ hVal i) hx
  have hEqIoo : ∀ {s : Fin (m + 1)} {x : ℝ}, x ∈ Ioo (nodes s.castSucc) (nodes s.succ) →
      uGlobal x = uSub s x := fun {s x} hx ↦
    glue_eq_of_mem_Ioo (fun r _ y ↦ uSub r y) hMono hx
  have hCont : ContinuousOn uGlobal (Icc (nodes 0) (nodes (Fin.last (m + 1)))) :=
    glue_continuousOn (uSub := fun r _ y ↦ uSub r y) hMono (t := 0) (fun i ↦ hVal i)
      fun s ↦ (huSubSol s).1
  refine ⟨hCont, ⟨?_, ?_⟩, fun s ↦ ?_, ?_⟩
  · rw [hEqIcc (show nodes 0 ∈ Icc (nodes (0 : Fin (m + 1)).castSucc)
        (nodes (0 : Fin (m + 1)).succ) from
      ⟨le_rfl, hMono.monotone (0 : Fin (m + 1)).castSucc_le_succ⟩)]
    simpa using (huSubSol 0).2.2.1
  · have hsucc : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
    rw [hEqIcc (show nodes (Fin.last (m + 1)) ∈
        Icc (nodes (Fin.last m).castSucc) (nodes (Fin.last m).succ) from
      ⟨hMono.monotone (by rw [← hsucc]; exact Fin.castSucc_le_succ _), by simp [hsucc]⟩)]
    simpa [hsucc] using (huSubSol (Fin.last m)).2.2.2
  · have hs := huSubSol s
    refine ⟨hs.1.congr (fun _ hx ↦ hEqIcc hx), fun x hx ↦ ?_, ?_, ?_⟩
    · rcases hs.2.1 x hx with ⟨hdx, hfq, hpde⟩
      have hEvS : uGlobal =ᶠ[𝓝 x] uSub s :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦ hEqIoo hy
      have hEvQ : linearStepFlux a uGlobal =ᶠ[𝓝 x] linearStepFlux a (uSub s) := by
        filter_upwards [isOpen_Ioo.eventually_mem hx] with y hy
        have hEvY : uGlobal =ᶠ[𝓝 y] uSub s :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun _ hz ↦ hEqIoo hz
        simp only [linearStepFlux, hEvY.deriv_eq]
      refine ⟨hEvS.differentiableAt_iff.mpr hdx, hEvQ.differentiableAt_iff.mpr hfq, ?_⟩
      rwa [hEvS.eq_of_nhds, hEvQ.deriv_eq]
    · rw [hEqIcc ⟨le_rfl, hMono.monotone s.castSucc_le_succ⟩]; exact hs.2.2.1
    · rw [hEqIcc ⟨hMono.monotone s.castSucc_le_succ, le_rfl⟩]; exact hs.2.2.2
  · intro hDiffL hDiffR hSys i haNe
    have hFlux := (linearDiffusionStep_fluxContinuity_iff nodes hMono a v₀ φL φR
      hDiffL hDiffR uLeft uRight α).mpr hSys i
    have hin : (i.castSucc.succ : Fin (m + 2)) = i.succ.castSucc := Fin.ext rfl
    change a _ * derivWithin (uSub i.castSucc) _ _ = a _ * derivWithin (uSub i.succ) _ _ at hFlux
    rw [← hin] at hFlux
    exact mul_left_cancel₀ haNe hFlux

end SemiDiscreteStepDD
end Papers.arxiv_2103_03316
