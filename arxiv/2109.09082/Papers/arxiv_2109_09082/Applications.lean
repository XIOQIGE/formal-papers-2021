module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Shiqing Zhang, "On the
   convergence and applications of the inertial-like method for null-point problems",
   arXiv:2109.09082, https://arxiv.org/abs/2109.09082. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2109_09082.Theorem36
public import Papers.arxiv_2109_09082.WeakConvergence

/-!
# Applications and Numerical Examples (Sections 4 and 5)

Applications of Algorithms 3.1 and 3.2 (`arXiv:2109.09082`, Section 4) to constrained convex
composite minimization (Section 4.1, Theorems 4.1–4.2) and Stampacchia variational inequalities
(Section 4.2, Theorems 4.3–4.4), together with the three worked examples of Section 5
(Examples 5.1–5.3: finite-dimensional $\mathbb{R}^3$, infinite-dimensional $L^2([0,1])$, and
compressed sensing / LASSO).

## Main declarations

- `Papers.«arxiv-2109.09082».mem_nullPointSet_subdifferential_ite_iff`: equivalence between
  $0 \in \partial(f + \iota_C)(x) + \nabla g(x)$ and constrained minimization of $f + g$ on $C$.
- `Papers.«arxiv-2109.09082».convexOpt_alg1Seq_tendsto_toWeakSpace` (Theorem 4.1) and
  `Papers.«arxiv-2109.09082».convexOpt_alg2Seq_tendsto_nearestPointProj` (Theorem 4.2): weak and
  strong convergence of the inertial-like proximal gradient method.
- `Papers.«arxiv-2109.09082».isVariationalInequalitySol_iff_mem_nullPointSet`: equivalence between
  `GameTheory.IsVariationalInequalitySol C B x` and $0 \in (N_C + B)x$.
- `Papers.«arxiv-2109.09082».vi_alg1Seq_tendsto_toWeakSpace` (Theorem 4.3) and
  `Papers.«arxiv-2109.09082».vi_alg2Seq_tendsto_nearestPointProj` (Theorem 4.4): weak and strong
  convergence of the inertial-like projection method.
- `Papers.«arxiv-2109.09082».example5_1_strong_convergence`,
  `Papers.«arxiv-2109.09082».example5_2_strong_convergence`,
  `Papers.«arxiv-2109.09082».example5_3_lasso_strong_convergence`: formalization of Section 5.

## Source correspondence

- `the_inertial_like_method_for_null_point_problems.tex`
  (`arXiv:2109.09082`):
  - Section 4.1 (`\label{Eq:4.1}`, `\label{Theorem4.1}`, `\label{Theorem4.2}`):
    `mem_nullPointSet_subdifferential_ite_iff`, `convexOpt_alg1Seq_tendsto_toWeakSpace`,
    `convexOpt_alg2Seq_tendsto_nearestPointProj`.
  - Section 4.2 (`\label{Eq:4.2}`, `\label{Th:4.3}`, `\label{Theorem4.4}`):
    `isVariationalInequalitySol_iff_mem_nullPointSet`, `vi_alg1Seq_tendsto_toWeakSpace`,
    `vi_alg2Seq_tendsto_nearestPointProj`.
  - Section 5 (`Example 5.1`, `Example 5.2`, `Example 5.3`):
    `example5_1_strong_convergence`, `example5_2_strong_convergence`,
    `example5_3_lasso_strong_convergence`.

## Formalization notes

- Section 4.1 (`\label{Eq:4.1}`, lines 960–962) writes
  $\partial f(x) := \{x^* \in C : f(y) - f(x) \ge \langle y - x, x^* \rangle, \forall y \in H\}$;
  under the standard indicator-function convention $f + \iota_C$, this is modeled via
  `TauCeti.subdifferential (innerₗ H) (fun z ↦ if z ∈ C then (f z : EReal) else ⊤)`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal BigOperators

namespace Papers.arxiv_2109_09082

/-! ### Section 4.1: Convex Optimization -/

section ConvexOptimization

open PaperLib.Optimization.FirstOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Equivalence between the null-point inclusion $0 \in \partial(f + \iota_C)(x) + \nabla g(x)$ and
constrained convex minimization `x ∈ C ∧ IsMinOn (fun z ↦ f z + g z) C x` for convex `f` on `C` and
convex differentiable `g` on `H` (`arXiv:2109.09082`, Section 4.1, `\label{Eq:4.1}`). -/
theorem mem_nullPointSet_subdifferential_ite_iff {C : Set H} {f g : H → ℝ} {grad_g : H → H}
    [DecidablePred (· ∈ C)]
    (hf : ConvexOn ℝ C f) (hg_conv : ConvexOn ℝ univ g) (hg : ∀ x, HasGradientAt g (grad_g x) x)
    (x : H) :
    x ∈ nullPointSet
        (TauCeti.subdifferential (innerₗ H) (fun z ↦ if z ∈ C then (f z : EReal) else ⊤))
        grad_g ↔
      x ∈ C ∧ IsMinOn (fun z ↦ f z + g z) C x := by
  let f_ext : H → EReal := fun z ↦ if z ∈ C then (f z : EReal) else ⊤
  constructor
  · intro hx
    rw [mem_nullPointSet_iff] at hx
    by_cases hxC : x ∈ C
    · rw [TauCeti.mem_subdifferential_ite_iff (innerₗ H) hxC] at hx
      refine ⟨hxC, fun y hy ↦ ?_⟩
      have hsub := hx y hy
      simp only [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hsub
      have hgtan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ hg z)).mp
        hg_conv x (mem_univ x) y (mem_univ y)
      dsimp only [mem_ofPred_eq]
      linarith
    · have htop : f_ext x = ⊤ := ite_eq_right_iff.mpr fun h ↦ absurd h hxC
      rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ H) htop] at hx
      exact False.elim hx
  · rintro ⟨hxC, hmin⟩
    rw [mem_nullPointSet_iff, TauCeti.mem_subdifferential_ite_iff (innerₗ H) hxC]
    intro y hy
    simp only [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
    have hgrad_lim : Tendsto (fun t : ℝ ↦ (g (x + t • (y - x)) - g x) / t)
        (𝓝[>] 0) (𝓝 ⟪grad_g x, y - x⟫_ℝ) := by
      have hderiv : HasDerivAt (fun t : ℝ ↦ g (x + t • (y - x))) ⟪grad_g x, y - x⟫_ℝ 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
        have hcomp := (hg (x + (0 : ℝ) • (y - x))).hasFDerivAt.comp_hasDerivAt 0 hline
        simpa [Function.comp_def, real_inner_comm] using hcomp
      have hslope : Tendsto (fun t : ℝ ↦ (g (x + t • (y - x)) - g x) / t)
          (𝓝[≠] 0) (𝓝 ⟪grad_g x, y - x⟫_ℝ) := by
        simpa [hasDerivAt_iff_tendsto_slope_zero, slope_def_field, div_eq_inv_mul] using
          hderiv.tendsto_slope_zero
      exact hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have hneg_le : -⟪grad_g x, y - x⟫_ℝ ≤ f y - f x := by
      refine le_of_tendsto (hgrad_lim.neg) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have hxt_mem : x + t • (y - x) ∈ C := by
        have hcombo : (1 - t) • x + t • y = x + t • (y - x) := by module
        rw [← hcombo]
        exact hf.1 hxC hy (by linarith) ht0.le (by ring)
      have hmin_t : f x + g x ≤ f (x + t • (y - x)) + g (x + t • (y - x)) := hmin hxt_mem
      have hf_conv : f (x + t • (y - x)) ≤ (1 - t) * f x + t * f y := by
        have hcombo : (1 - t) • x + t • y = x + t • (y - x) := by module
        rw [← hcombo]
        simpa [smul_eq_mul] using hf.2 hxC hy (by linarith) ht0.le (by ring)
      have hmul : -(g (x + t • (y - x)) - g x) ≤ t * (f y - f x) := by linarith
      have hdiv := div_le_div_of_nonneg_right hmul ht0.le
      rwa [neg_div, mul_div_cancel_left₀ _ ht0.ne'] at hdiv
    linarith

/-- **Theorem 4.1** (`arXiv:2109.09082`, `\label{Theorem4.1}`): weak convergence of the
inertial-like proximal-gradient algorithm
`x_{n+1} = prox_{τ_n (f + ι_C)}(w_n - τ_n ∇g(w_n))`
to a constrained minimizer of `f + g` on `C` (with `θ_n` bounded away from `0` eventually). -/
theorem convexOpt_alg1Seq_tendsto_toWeakSpace {C : Set H} {f g : H → ℝ} {grad_g : H → H}
    [DecidablePred (· ∈ C)]
    (hf : ConvexOn ℝ C f)
    (hf_prop : VariationalAnalysis.IsProperPotential (fun z ↦ if z ∈ C then (f z : EReal) else ⊤))
    (hf_epi : Convex ℝ {q : H × ℝ | (if q.1 ∈ C then (f q.1 : EReal) else ⊤) ≤ q.2})
    (hf_lsc : LowerSemicontinuous (fun z ↦ if z ∈ C then (f z : EReal) else ⊤))
    {M : ℝ} (hM : 0 < M) (hg_conv : ConvexOn ℝ univ g)
    (hg : ∀ x, HasGradientAt g (grad_g x) x)
    (hg_lip : ∀ x y : H, ‖grad_g x - grad_g y‖ ≤ M * ‖x - y‖)
    (hΩ : {x : H | x ∈ C ∧ IsMinOn (fun z ↦ f z + g z) C x}.Nonempty)
    {θ τ : ℕ → ℝ} {ε δ : ℝ}
    (hθ : ∀ n, θ n ∈ Set.Icc (0 : ℝ) 1)
    (hθ_ev : ∀ᶠ n in atTop, δ ≤ θ n) (hδ : 0 < δ)
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * (1 / M) - ε)) (hε : 0 < ε)
    (x₀ x₁ : H) :
    let f_ext : H → EReal := fun z ↦ if z ∈ C then (f z : EReal) else ⊤
    let A := TauCeti.subdifferential (innerₗ H) f_ext
    ∃ z : H, (z ∈ C ∧ IsMinOn (fun u ↦ f u + g u) C z) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (alg1Seq A grad_g θ τ x₀ x₁ n)) atTop
        (𝓝 (toWeakSpace ℝ H z)) := by
  intro f_ext A
  have hA : MonotoneOperator.IsMaximalMonotone A :=
    MonotoneOperator.isMaximalMonotone_subdifferential hf_prop hf_epi hf_lsc
  have hB : IsCocoercive (1 / M) grad_g :=
    (baillon_haddad_isCocoercive_iff_of_hasGradientAt hM hg).mp ⟨hg_conv, hg_lip⟩
  have hΩ_eq : nullPointSet A grad_g = {x : H | x ∈ C ∧ IsMinOn (fun z ↦ f z + g z) C x} :=
    Set.ext fun x ↦ mem_nullPointSet_subdifferential_ite_iff hf hg_conv hg x
  obtain ⟨z, ⟨hz_mem, hz_lim⟩, _⟩ := alg1Seq_tendsto_toWeakSpace hA (one_div_pos.mpr hM) hB
    (hΩ_eq ▸ hΩ) hθ hθ_ev hδ hτ hε x₀ x₁
  rw [hΩ_eq] at hz_mem
  exact ⟨z, hz_mem, hz_lim⟩

/-- **Theorem 4.2** (`arXiv:2109.09082`, `\label{Theorem4.2}`): strong convergence of the
inertial-like viscosity proximal-gradient algorithm to the minimum-norm minimizer
`Metric.nearestPointProj {x | x ∈ C ∧ IsMinOn (fun z ↦ f z + g z) C x} 0`. -/
theorem convexOpt_alg2Seq_tendsto_nearestPointProj {C : Set H} {f g : H → ℝ} {grad_g : H → H}
    [DecidablePred (· ∈ C)]
    (hf : ConvexOn ℝ C f)
    (hf_prop : VariationalAnalysis.IsProperPotential (fun z ↦ if z ∈ C then (f z : EReal) else ⊤))
    (hf_epi : Convex ℝ {q : H × ℝ | (if q.1 ∈ C then (f q.1 : EReal) else ⊤) ≤ q.2})
    (hf_lsc : LowerSemicontinuous (fun z ↦ if z ∈ C then (f z : EReal) else ⊤))
    {M : ℝ} (hM : 0 < M) (hg_conv : ConvexOn ℝ univ g)
    (hg : ∀ x, HasGradientAt g (grad_g x) x)
    (hg_lip : ∀ x y : H, ‖grad_g x - grad_g y‖ ≤ M * ‖x - y‖)
    (hΩ : {x : H | x ∈ C ∧ IsMinOn (fun z ↦ f z + g z) C x}.Nonempty)
    {θ α β τ : ℕ → ℝ} {ε α_lo α_hi : ℝ}
    (hθ_cases :
      (∃ δ > 0, (∀ n, θ n ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ n, δ ≤ θ n * (1 - θ n)) ∨
      ((∀ n, θ n = 0) ∧ ¬ Summable (fun k ↦ β (2 * k + 1)) ∧
        ¬ Summable (fun k ↦ β (2 * k + 2))) ∨
      (∀ n, θ n = 1))
    (hα_lo : 0 < α_lo) (hα_hi : α_hi < 1) (hα : ∀ n, α n ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ n, 0 < β n) (hαβ : ∀ n, α n + β n < 1)
    (hβ_lim : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β)
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * (1 / M) - ε)) (hε : 0 < ε)
    (x₀ x₁ : H) :
    let f_ext : H → EReal := fun z ↦ if z ∈ C then (f z : EReal) else ⊤
    let A := TauCeti.subdifferential (innerₗ H) f_ext
    Tendsto (alg2Seq A grad_g θ α β τ x₀ x₁) atTop
      (𝓝 (Metric.nearestPointProj {x : H | x ∈ C ∧ IsMinOn (fun z ↦ f z + g z) C x} 0)) := by
  intro f_ext A
  have hA : MonotoneOperator.IsMaximalMonotone A :=
    MonotoneOperator.isMaximalMonotone_subdifferential hf_prop hf_epi hf_lsc
  have hB : IsCocoercive (1 / M) grad_g :=
    (baillon_haddad_isCocoercive_iff_of_hasGradientAt hM hg).mp ⟨hg_conv, hg_lip⟩
  have hΩ_eq : nullPointSet A grad_g = {x : H | x ∈ C ∧ IsMinOn (fun z ↦ f z + g z) C x} :=
    Set.ext fun x ↦ mem_nullPointSet_subdifferential_ite_iff hf hg_conv hg x
  simpa only [hΩ_eq] using alg2Seq_tendsto_nearestPointProj hA (one_div_pos.mpr hM) hB
    (hΩ_eq ▸ hΩ) hθ_cases hα_lo hα_hi hα hβ_pos hαβ hβ_lim hβ_nsum hτ hε x₀ x₁

/-- Proximal-gradient step identity for Theorem 4.1 / 4.2:
$J_{\tau}^{\partial(f + \iota_C)}(y) = \mathrm{prox}_{\tau(f + \iota_C)}(y)$. -/
theorem resolvent_subdifferential_ite_eq_proximalOp {C : Set H} {f : H → ℝ}
    [DecidablePred (· ∈ C)]
    (hf_prop : VariationalAnalysis.IsProperPotential (fun z ↦ if z ∈ C then (f z : EReal) else ⊤))
    (hf_epi : Convex ℝ {q : H × ℝ | (if q.1 ∈ C then (f q.1 : EReal) else ⊤) ≤ q.2})
    (hf_lsc : LowerSemicontinuous (fun z ↦ if z ∈ C then (f z : EReal) else ⊤))
    {τ : ℝ} (hτ : 0 < τ) (y : H) :
    MonotoneOperator.resolvent
        (TauCeti.subdifferential (innerₗ H) (fun z ↦ if z ∈ C then (f z : EReal) else ⊤)) τ y =
      VariationalAnalysis.proximalOp (fun z ↦ if z ∈ C then (f z : EReal) else ⊤) ⟨τ, hτ.le⟩ y :=
  MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos hf_prop hf_epi hf_lsc hτ y

end ConvexOptimization

/-! ### Section 4.2: Variational Inequality Problem -/

section VariationalInequalityEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equivalence between the Stampacchia variational inequality `VI(C, B)` (`\label{Eq:4.2}`) and
the null-point inclusion `0 ∈ (N_C + B) x` (`arXiv:2109.09082`, Section 4.2). -/
theorem isVariationalInequalitySol_iff_mem_nullPointSet (C : Set H) (B : H → H) (x : H) :
    GameTheory.IsVariationalInequalitySol C B x ↔
      x ∈ nullPointSet (VariationalAnalysis.convexNormalCone C) B := by
  rw [GameTheory.isVariationalInequalitySol_iff, mem_nullPointSet_iff,
    VariationalAnalysis.mem_convexNormalCone_iff]
  simp [inner_neg_left]

end VariationalInequalityEquiv

section VariationalInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem 4.3** (`arXiv:2109.09082`, `\label{Th:4.3}`): weak convergence of the inertial-like
projection method to a solution of `VI(C, B)` (with `θ_n` bounded away from `0` eventually). -/
theorem vi_alg1Seq_tendsto_toWeakSpace {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {γ : ℝ} (hγ : 0 < γ) {B : H → H} (hB : IsCocoercive γ B)
    (hΩ : {x : H | GameTheory.IsVariationalInequalitySol C B x}.Nonempty)
    {θ τ : ℕ → ℝ} {ε δ : ℝ}
    (hθ : ∀ n, θ n ∈ Set.Icc (0 : ℝ) 1)
    (hθ_ev : ∀ᶠ n in atTop, δ ≤ θ n) (hδ : 0 < δ)
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * γ - ε)) (hε : 0 < ε)
    (x₀ x₁ : H) :
    ∃ z : H, GameTheory.IsVariationalInequalitySol C B z ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H
          (alg1Seq (VariationalAnalysis.convexNormalCone C) B θ τ x₀ x₁ n))
        atTop (𝓝 (toWeakSpace ℝ H z)) := by
  have hA : MonotoneOperator.IsMaximalMonotone (VariationalAnalysis.convexNormalCone C) :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone hC_ne hC_closed hC_conv
  have hΩ_eq : nullPointSet (VariationalAnalysis.convexNormalCone C) B =
      {x : H | GameTheory.IsVariationalInequalitySol C B x} :=
    Set.ext fun x ↦ (isVariationalInequalitySol_iff_mem_nullPointSet C B x).symm
  obtain ⟨z, ⟨hz_mem, hz_lim⟩, _⟩ := alg1Seq_tendsto_toWeakSpace hA hγ hB (hΩ_eq ▸ hΩ)
    hθ hθ_ev hδ hτ hε x₀ x₁
  rw [hΩ_eq] at hz_mem
  exact ⟨z, hz_mem, hz_lim⟩

/-- **Theorem 4.4** (`arXiv:2109.09082`, `\label{Theorem4.4}`): strong convergence of the
inertial-like viscosity projection method to the minimum-norm solution
`Metric.nearestPointProj {x | GameTheory.IsVariationalInequalitySol C B x} 0` of `VI(C, B)`. -/
theorem vi_alg2Seq_tendsto_nearestPointProj {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {γ : ℝ} (hγ : 0 < γ) {B : H → H} (hB : IsCocoercive γ B)
    (hΩ : {x : H | GameTheory.IsVariationalInequalitySol C B x}.Nonempty)
    {θ α β τ : ℕ → ℝ} {ε α_lo α_hi : ℝ}
    (hθ_cases :
      (∃ δ > 0, (∀ n, θ n ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ n, δ ≤ θ n * (1 - θ n)) ∨
      ((∀ n, θ n = 0) ∧ ¬ Summable (fun k ↦ β (2 * k + 1)) ∧
        ¬ Summable (fun k ↦ β (2 * k + 2))) ∨
      (∀ n, θ n = 1))
    (hα_lo : 0 < α_lo) (hα_hi : α_hi < 1) (hα : ∀ n, α n ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ n, 0 < β n) (hαβ : ∀ n, α n + β n < 1)
    (hβ_lim : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β)
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * γ - ε)) (hε : 0 < ε)
    (x₀ x₁ : H) :
    Tendsto (alg2Seq (VariationalAnalysis.convexNormalCone C) B θ α β τ x₀ x₁) atTop
      (𝓝 (Metric.nearestPointProj {x : H | GameTheory.IsVariationalInequalitySol C B x} 0)) := by
  have hA : MonotoneOperator.IsMaximalMonotone (VariationalAnalysis.convexNormalCone C) :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone hC_ne hC_closed hC_conv
  have hΩ_eq : nullPointSet (VariationalAnalysis.convexNormalCone C) B =
      {x : H | GameTheory.IsVariationalInequalitySol C B x} :=
    Set.ext fun x ↦ (isVariationalInequalitySol_iff_mem_nullPointSet C B x).symm
  simpa only [hΩ_eq] using alg2Seq_tendsto_nearestPointProj hA hγ hB (hΩ_eq ▸ hΩ)
    hθ_cases hα_lo hα_hi hα hβ_pos hαβ hβ_lim hβ_nsum hτ hε x₀ x₁

/-- Metric-projection step identity for Theorem 4.3 / 4.4:
$J_{\tau}^{N_C}(y) = P_C(y)$. -/
theorem resolvent_convexNormalCone_eq_proj {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {τ : ℝ} (hτ : 0 < τ) (y : H) :
    MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone C) τ y =
      Metric.nearestPointProj C y :=
  MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hC_ne hC_closed hC_conv hτ y

end VariationalInequality

/-! ### Section 5: Numerical Examples -/

section NumericalExamples

/-- Positive scalar multiplication `x ↦ c • x` (`0 < c`) on any real Hilbert space defines a
maximally monotone single-valued operator `MonotoneOperator.ofFun (fun x ↦ c • x)`. -/
theorem isMaximalMonotone_ofFun_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : ℝ} (hc : 0 < c) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun (fun x : H ↦ c • x)) := by
  refine (MonotoneOperator.isSetMonotone_ofFun_iff.mpr fun x y ↦ ?_)
    |>.isMaximalMonotone_of_surjective_id_add fun y ↦ ⟨(1 + c)⁻¹ • y, by
      rw [MonotoneOperator.mem_ofFun_iff, ← sub_eq_zero]
      calc y - (1 + c)⁻¹ • y - c • ((1 + c)⁻¹ • y)
          = (1 - (1 + c)⁻¹ - c * (1 + c)⁻¹) • y := by module
        _ = (0 : ℝ) • y := by congr 1; field_simp; ring
        _ = 0 := zero_smul _ _⟩
  rw [← smul_sub, real_inner_smul_left]
  exact mul_nonneg hc.le (real_inner_self_nonneg)

/-- **Example 5.1** (`arXiv:2109.09082`, Section 5): on $H = \mathbb{R}^3$ with $Ax = 3x$ and
$Bx = \frac{1}{3}x + (-1, 2, 0)$, $B$ is $(1/3)$-cocoercive, the unique null point is
$z = (3/10, -6/10, 0)$, and Algorithm 3.2 converges strongly to $z$. -/
theorem example5_1_strong_convergence
    {θ α β τ : ℕ → ℝ} {ε α_lo α_hi : ℝ}
    (hθ_cases :
      (∃ δ > 0, (∀ n, θ n ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ n, δ ≤ θ n * (1 - θ n)) ∨
      ((∀ n, θ n = 0) ∧ ¬ Summable (fun k ↦ β (2 * k + 1)) ∧
        ¬ Summable (fun k ↦ β (2 * k + 2))) ∨
      (∀ n, θ n = 1))
    (hα_lo : 0 < α_lo) (hα_hi : α_hi < 1) (hα : ∀ n, α n ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ n, 0 < β n) (hαβ : ∀ n, α n + β n < 1)
    (hβ_lim : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β)
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * (1 / 3 : ℝ) - ε)) (hε : 0 < ε)
    (x₀ x₁ : EuclideanSpace ℝ (Fin 3)) :
    let A := MonotoneOperator.ofFun (fun x : EuclideanSpace ℝ (Fin 3) ↦ (3 : ℝ) • x)
    let b₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 2, 0]
    let B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ (1 / 3 : ℝ) • x + b₀
    let z_star : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 10, -6 / 10, 0]
    Tendsto (alg2Seq A B θ α β τ x₀ x₁) atTop (𝓝 z_star) := by
  intro A b₀ B z_star
  have hA : MonotoneOperator.IsMaximalMonotone A := isMaximalMonotone_ofFun_smul (by norm_num)
  have hB : IsCocoercive (1 / 3 : ℝ) B := by
    rw [isCocoercive_iff]
    intro x y
    have hdiff : B x - B y = (1 / 3 : ℝ) • (x - y) := by dsimp [B]; module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3),
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring_nf
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg _)
  have hz_mem : z_star ∈ nullPointSet A B := by
    rw [mem_nullPointSet_iff, MonotoneOperator.mem_ofFun_iff]
    ext i; fin_cases i <;> simp [B, b₀, z_star] <;> norm_num
  have hΩ_eq : nullPointSet A B = {z_star} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ mem_singleton_iff.mp hx ▸ hz_mem⟩
    rw [mem_nullPointSet_iff, MonotoneOperator.mem_ofFun_iff] at hx
    rw [mem_singleton_iff]
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hx
    fin_cases i <;> simp [B, b₀, z_star] at hi ⊢ <;> linarith
  have hproj : Metric.nearestPointProj (nullPointSet A B) 0 = z_star := by
    rw [hΩ_eq]
    exact (eq_nearestPointProj_iff (singleton_nonempty z_star) isClosed_singleton
      (convex_singleton z_star)).mpr ⟨mem_singleton z_star, fun y hy ↦ by
        simp [mem_singleton_iff.mp hy]⟩
  rw [← hproj]
  exact alg2Seq_tendsto_nearestPointProj hA (by norm_num) hB ⟨z_star, hz_mem⟩
    hθ_cases hα_lo hα_hi hα hβ_pos hαβ hβ_lim hβ_nsum hτ hε x₀ x₁

/-- **Example 5.2** (`arXiv:2109.09082`, Section 5): on $H = L^2([0, 1])$ with
$Ax = \frac{3}{4}x$, $Bx = \frac{1}{2}x$, $\alpha_n = \frac{1}{2} - \frac{1}{10(n+1) + 2}$, and
$\beta_n = \frac{1}{n + 2}$ ($n \ge 0$, indexing the paper's $n \ge 1$), $B$ is $(1/2)$-cocoercive,
$\Omega = \{0\}$, and Algorithm 3.2 converges strongly to $0 \in L^2([0, 1])$. -/
theorem example5_2_strong_convergence
    {θ τ : ℕ → ℝ} {ε : ℝ}
    (hθ_cases :
      (∃ δ > 0, (∀ n, θ n ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ n, δ ≤ θ n * (1 - θ n)) ∨
      (∀ n, θ n = 1))
    (hτ : ∀ n, τ n ∈ Set.Ioo ε (2 * (1 / 2 : ℝ) - ε)) (hε : 0 < ε)
    (x₀ x₁ : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    let H := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
    let A := MonotoneOperator.ofFun (fun x : H ↦ (3 / 4 : ℝ) • x)
    let B : H → H := fun x ↦ (1 / 2 : ℝ) • x
    let α : ℕ → ℝ := fun n ↦ 1 / 2 - 1 / (10 * ((n : ℝ) + 1) + 2)
    let β : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    Tendsto (alg2Seq A B θ α β τ x₀ x₁) atTop (𝓝 0) := by
  intro H A B α β
  have hA : MonotoneOperator.IsMaximalMonotone A := isMaximalMonotone_ofFun_smul (by norm_num)
  have hB : IsCocoercive (1 / 2 : ℝ) B := by
    rw [isCocoercive_iff]
    intro x y
    have hdiff : B x - B y = (1 / 2 : ℝ) • (x - y) := by dsimp [B]; module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring_nf
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg _)
  have hz_mem : (0 : H) ∈ nullPointSet A B := by
    rw [mem_nullPointSet_iff, MonotoneOperator.mem_ofFun_iff]; simp [B]
  have hΩ_eq : nullPointSet A B = {(0 : H)} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ mem_singleton_iff.mp hx ▸ hz_mem⟩
    rw [mem_nullPointSet_iff, MonotoneOperator.mem_ofFun_iff] at hx
    rw [mem_singleton_iff]
    have hsmul : (5 / 4 : ℝ) • x = 0 := by
      have h1 : (3 / 4 : ℝ) • x + (1 / 2 : ℝ) • x = 0 := by
        dsimp [B] at hx
        rw [← hx, neg_add_cancel]
      rwa [← add_smul, show (3 / 4 : ℝ) + 1 / 2 = 5 / 4 by norm_num] at h1
    exact (smul_eq_zero.mp hsmul).resolve_left (by norm_num)
  have hproj : Metric.nearestPointProj (nullPointSet A B) 0 = 0 := by
    rw [hΩ_eq]
    exact (eq_nearestPointProj_iff (singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)).mpr ⟨mem_singleton 0, fun y _ ↦ by simp⟩
  have hα : ∀ n, α n ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := fun n ↦ by
    dsimp [α]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 1 / (10 * ((n : ℝ) + 1) + 2) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 0 ≤ 1 / (10 * ((n : ℝ) + 1) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ by dsimp [β]; positivity
  have hαβ : ∀ n, α n + β n < 1 := fun n ↦ by
    dsimp [α, β]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 0 < 1 / (10 * ((n : ℝ) + 1) + 2) := by positivity
    linarith
  have hβ_lim : Tendsto β atTop (𝓝 0) := by
    have hshift : (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) = β := by
      ext n; dsimp [β]; push_cast; ring
    rw [← hshift]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hβ_nsum : ¬ Summable β := by
    rw [← summable_nat_add_iff 2]
    have heq : (fun n : ℕ ↦ β (n + 2)) = (fun n : ℕ ↦ ((n + 4 : ℕ) : ℝ)⁻¹) := by
      ext n; dsimp [β]; push_cast; ring_nf
    rw [heq]
    intro hsum
    exact Real.not_summable_natCast_inv
      ((summable_nat_add_iff 4 (f := fun n : ℕ ↦ (n : ℝ)⁻¹)).mp
        (by simpa [Nat.cast_add] using hsum))
  have hθ_full :
      (∃ δ > 0, (∀ n, θ n ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ n, δ ≤ θ n * (1 - θ n)) ∨
      ((∀ n, θ n = 0) ∧ ¬ Summable (fun k ↦ β (2 * k + 1)) ∧
        ¬ Summable (fun k ↦ β (2 * k + 2))) ∨
      (∀ n, θ n = 1) := by
    rcases hθ_cases with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
  rw [← hproj]
  exact alg2Seq_tendsto_nearestPointProj hA (by norm_num) hB ⟨0, hz_mem⟩
    hθ_full (by norm_num) (by norm_num) hα hβ_pos hαβ hβ_lim hβ_nsum hτ hε x₀ x₁

/-- **Example 5.3** (`arXiv:2109.09082`, Section 5 — Compressed Sensing / LASSO): on
$\mathbb{R}^n$ with sampling operator $T : \mathbb{R}^n \to \mathbb{R}^m$ ($T \neq 0$),
observation $b \in \mathbb{R}^m$, and $\ell^1$-ball $C = \{x \in \mathbb{R}^n : \|x\|_1 \le t\}$
($0 \le t$), the least-squares gradient $Bx = T^*(Tx - b)$ is $(1 / \|T\|^2)$-cocoercive,
minimizers of $\|Tx - b\|_2^2$ on $C$ coincide with `nullPointSet (convexNormalCone C) B`, and
Algorithm 3.2 converges strongly to the minimum-Euclidean-norm LASSO solution. -/
theorem example5_3_lasso_strong_convergence {m n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (hT : T ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 ≤ t)
    (hΩ : {x : EuclideanSpace ℝ (Fin n) |
      x ∈ {u | ∑ i, |u i| ≤ t} ∧
        IsMinOn (fun u ↦ ‖T u - b‖ ^ 2) {u | ∑ i, |u i| ≤ t} x}.Nonempty)
    {θ α β τ : ℕ → ℝ} {ε α_lo α_hi : ℝ}
    (hθ_cases :
      (∃ δ > 0, (∀ k, θ k ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ k, δ ≤ θ k * (1 - θ k)) ∨
      ((∀ k, θ k = 0) ∧ ¬ Summable (fun k ↦ β (2 * k + 1)) ∧
        ¬ Summable (fun k ↦ β (2 * k + 2))) ∨
      (∀ k, θ k = 1))
    (hα_lo : 0 < α_lo) (hα_hi : α_hi < 1) (hα : ∀ k, α k ∈ Set.Icc α_lo α_hi)
    (hβ_pos : ∀ k, 0 < β k) (hαβ : ∀ k, α k + β k < 1)
    (hβ_lim : Tendsto β atTop (𝓝 0)) (hβ_nsum : ¬ Summable β)
    (hτ : ∀ k, τ k ∈ Set.Ioo ε (2 * (1 / ‖T‖ ^ 2) - ε)) (hε : 0 < ε)
    (x₀ x₁ : EuclideanSpace ℝ (Fin n)) :
    let C : Set (EuclideanSpace ℝ (Fin n)) := {u | ∑ i, |u i| ≤ t}
    let B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun u ↦ ContinuousLinearMap.adjoint T (T u - b)
    Tendsto (alg2Seq (VariationalAnalysis.convexNormalCone C) B θ α β τ x₀ x₁) atTop
      (𝓝 (Metric.nearestPointProj
        {x : EuclideanSpace ℝ (Fin n) | x ∈ C ∧ IsMinOn (fun u ↦ ‖T u - b‖ ^ 2) C x} 0)) := by
  intro C B
  have hC_ne : C.Nonempty := ⟨0, by simp [C, ht]⟩
  have hC_closed : IsClosed C := by
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ ∑ i, |u i|) := by
      classical
      refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun i s his ih ↦ ?_
      simp only [Finset.sum_insert his]
      exact (continuous_abs.comp (PiLp.continuous_apply 2 _ i)).add ih
    exact isClosed_le hcont continuous_const
  have hC_conv : Convex ℝ C := by
    intro u hu v hv a b ha hb hab
    simp only [C, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    calc ∑ i, |a * u i + b * v i|
        ≤ ∑ i, (a * |u i| + b * |v i|) := Finset.sum_le_sum fun i _ ↦
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ = a * ∑ i, |u i| + b * ∑ i, |v i| := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a * t + b * t := by nlinarith
      _ = t := by linear_combination t * hab
  have hT_norm_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hB : IsCocoercive (1 / ‖T‖ ^ 2) B := by
    rw [isCocoercive_iff]
    intro x y
    have hdiff : B x - B y = ContinuousLinearMap.adjoint T (T (x - y)) := by
      dsimp [B]
      rw [← map_sub, sub_sub_sub_cancel_right, ← map_sub]
    have hinner : ⟪B x - B y, x - y⟫_ℝ = ‖T (x - y)‖ ^ 2 := by
      rw [hdiff, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    have hnorm : ‖B x - B y‖ ≤ ‖T‖ * ‖T (x - y)‖ := by
      rw [hdiff]
      calc ‖ContinuousLinearMap.adjoint T (T (x - y))‖
          ≤ ‖ContinuousLinearMap.adjoint T‖ * ‖T (x - y)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖T‖ * ‖T (x - y)‖ := by rw [LinearIsometryEquiv.norm_map]
    rw [hinner]
    have hsq : ‖B x - B y‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖T (x - y)‖ ^ 2 := by
      calc ‖B x - B y‖ ^ 2 ≤ (‖T‖ * ‖T (x - y)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = ‖T‖ ^ 2 * ‖T (x - y)‖ ^ 2 := by ring
    have hdiv := div_le_div_of_nonneg_right hsq (sq_nonneg ‖T‖)
    rwa [mul_div_cancel_left₀ _ (sq_pos_of_pos hT_norm_pos).ne', div_eq_inv_mul, ← one_div] at hdiv
  have hsol_eq : {x : EuclideanSpace ℝ (Fin n) |
        x ∈ C ∧ IsMinOn (fun u ↦ ‖T u - b‖ ^ 2) C x} =
      {x : EuclideanSpace ℝ (Fin n) | GameTheory.IsVariationalInequalitySol C B x} := by
    ext x
    dsimp only [mem_ofPred_eq]
    rw [GameTheory.isVariationalInequalitySol_iff]
    refine ⟨fun ⟨hxC, hmin⟩ ↦ ⟨hxC, fun y hyC ↦ ?_⟩, fun ⟨hxC, hvi⟩ ↦ ⟨hxC, fun y hyC ↦ ?_⟩⟩
    · by_cases hxy : y = x
      · simp [hxy]
      · have hTy : ∀ s : ℝ, T (x + s • (y - x)) - b = (T x - b) + s • T (y - x) := fun s ↦ by
          rw [map_add, map_smul]; abel
        have hquad : ∀ s : ℝ, ‖T (x + s • (y - x)) - b‖ ^ 2 - ‖T x - b‖ ^ 2 =
            2 * s * ⟪B x, y - x⟫_ℝ + s ^ 2 * ‖T (y - x)‖ ^ 2 := fun s ↦ by
          rw [hTy s, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left]
          dsimp [B]; ring
        have hnonneg_s : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
            0 ≤ 2 * ⟪B x, y - x⟫_ℝ + s * ‖T (y - x)‖ ^ 2 := fun s hs ↦ by
          have hs_mem : x + s • (y - x) ∈ C := by
            have hcombo : (1 - s) • x + s • y = x + s • (y - x) := by module
            rw [← hcombo]
            exact hC_conv hxC hyC (by linarith [hs.2]) hs.1.le (by ring)
          have h0 : 0 ≤ ‖T (x + s • (y - x)) - b‖ ^ 2 - ‖T x - b‖ ^ 2 :=
            sub_nonneg.mpr (hmin hs_mem)
          rw [hquad s] at h0
          have hfac : s * (2 * ⟪B x, y - x⟫_ℝ + s * ‖T (y - x)‖ ^ 2) ≥ 0 := by linarith
          exact nonneg_of_mul_nonneg_right hfac hs.1
        have hlim : Tendsto (fun s : ℝ ↦ 2 * ⟪B x, y - x⟫_ℝ + s * ‖T (y - x)‖ ^ 2)
            (𝓝[>] 0) (𝓝 (2 * ⟪B x, y - x⟫_ℝ + 0 * ‖T (y - x)‖ ^ 2)) :=
          (tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)).mono_left nhdsWithin_le_nhds
        have h2 := ge_of_tendsto hlim
          (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦ hnonneg_s s hs)
        linarith
    · have hTy : T y - b = (T x - b) + T (y - x) := by rw [map_sub]; abel
      have hquad : ‖T y - b‖ ^ 2 - ‖T x - b‖ ^ 2 =
          2 * ⟪B x, y - x⟫_ℝ + ‖T (y - x)‖ ^ 2 := by
        rw [hTy, norm_add_sq_real, ← ContinuousLinearMap.adjoint_inner_left]
        dsimp [B]; ring
      have hvi_y := hvi y hyC
      have hsq_nn : 0 ≤ ‖T (y - x)‖ ^ 2 := sq_nonneg _
      dsimp only [mem_ofPred_eq]
      linarith
  rw [hsol_eq]
  exact vi_alg2Seq_tendsto_nearestPointProj hC_ne hC_closed hC_conv
    (one_div_pos.mpr (sq_pos_of_pos hT_norm_pos)) hB (hsol_eq ▸ hΩ)
    hθ_cases hα_lo hα_hi hα hβ_pos hαβ hβ_lim hβ_nsum hτ hε x₀ x₁

end NumericalExamples

end Papers.arxiv_2109_09082
