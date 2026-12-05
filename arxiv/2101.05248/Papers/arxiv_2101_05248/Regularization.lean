module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2101_05248.Stability

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Calculus.Gradient

/-!
# Section 3.3, Appendix C.3, and Appendix D.3: Regularization, Rates, and RPS

Formalizes the quadratic regularization scheme of Section 3.3, Appendix C.3, and Appendix D.3
(Rock–Paper–Scissors) of Flokas, Vlatakis-Gkaragkounis, and Piliouras (`arXiv:2101.05248v1`):

1. **Regularized utility and hidden game (`contents/regularization.tex:3-6`)**:
   `regPayoff`, `contDiff_regPayoff`, `strongConvexOn_regPayoff`,
   `strongConcaveOn_regPayoff`, `isConvexConcave_regPayoff`,
   `isStrictlyConvexConcave_regPayoff`, `regHiddenGame`, `partialGradPair`,
   `contDiff_partialGradPair`, `partialGradPair_regPayoff`,
   `mem_vonNeumannSolutions_regPayoff_iff`, `unique_vonNeumannSolutions_regPayoff`.
2. **Invertible Jacobian uniqueness and perturbation (`\label{th:regularization:main}`)**:
   `convex_vonNeumannSolutions`, `unique_vonNeumannSolution_of_invertible_hessian`,
   `th_regularization_main_nhds`, `th_regularization_main`.
3. **Exponential convergence rate (`\label{th:regularization:rate}`)**:
   `hccLyapunovFDeriv_regHiddenGame_le`, `th_regularization_rate`.
4. **Centered regularization and Rock–Paper–Scissors (`appendix/RockPaperScissor.tex`)**:
   `centeredRegPayoff`, `contDiff_centeredRegPayoff`, `strongConvexOn_centeredRegPayoff`,
   `strongConcaveOn_centeredRegPayoff`, `isStrictlyConvexConcave_centeredRegPayoff`,
   `centeredRegHiddenGame`, `th_centered_regularization_rate`,
   `rps_centered_regularization_rate`.

## Source correspondence

Anchored to `arXiv:2101.05248v1`:

* `contents/regularization.tex:3-14`, `contents/theorems/th_regularization.tex`,
  `appendix/convex.tex:410-428`: `regPayoff`, `partialGradPair`,
  `unique_vonNeumannSolution_of_invertible_hessian`, `th_regularization_main`.
* `contents/theorems/th_conv_rate.tex`, `appendix/convex.tex:433-478`:
  `hccLyapunovFDeriv_regHiddenGame_le`, `th_regularization_rate`.
* `appendix/RockPaperScissor.tex:40`: `centeredRegPayoff`, `centeredRegHiddenGame`,
  `th_centered_regularization_rate`, `rps_centered_regularization_rate`.

## Formalization notes

* `appendix/convex.tex:475` writes `\dot{H} \leq -\lambda r(t) \leq -\frac{2\kappa\lambda}{2} H(t)`
  dropping the factor `1/2` from `\dot{H} \leq -\frac{\lambda}{2} r(t)` (`appendix/convex.tex:441`),
  although combining `\dot{H} \leq -(\lambda/2) r(t)` with `H(t) \leq r(t) / (2\kappa)`
  (`appendix/convex.tex:470`) still gives `\dot{H} \leq -\lambda \kappa H(t)` verbatim.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2101_05248

/-! ### 1. Regularized Payoff, Strong Convexity-Concavity, and Gradient Pair -/

section RegPayoffDefs

variable {N M : ℕ}

/-- Quadratically regularized payoff
`L'(x, y) = L x y + (lam / 2) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2`
(`contents/regularization.tex:5`). -/
noncomputable def regPayoff
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  L x y + (lam / 2) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2

/-- Defining equality for `regPayoff`. -/
theorem regPayoff_def
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    regPayoff L lam x y = L x y + (lam / 2) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2 := by
  unfold regPayoff
  rfl

/-- Evaluation formula for `regPayoff`. -/
@[simp, grind =]
theorem regPayoff_apply
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    regPayoff L lam x y = L x y + (lam / 2) * ‖x‖ ^ 2 - (lam / 2) * ‖y‖ ^ 2 := by
  unfold regPayoff
  rfl

/-- `regPayoff L lam` equals `L` at `lam = 0`. -/
@[simp, grind =]
theorem regPayoff_zero
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ) :
    regPayoff L 0 = L := by
  ext x y
  simp

/-- Joint `C^n` regularity of `regPayoff L lam` when `L` is `C^n`. -/
theorem contDiff_regPayoff {n : WithTop ℕ∞}
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hL : ContDiff ℝ n (Function.uncurry L)) (lam : ℝ) :
    ContDiff ℝ n (Function.uncurry (regPayoff L lam)) := by
  have heq : Function.uncurry (regPayoff L lam) =
      fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        Function.uncurry L p + (lam / 2) * ‖p.1‖ ^ 2 - (lam / 2) * ‖p.2‖ ^ 2 := by
    ext ⟨x, y⟩
    simp
  rw [heq]
  have h1 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      (lam / 2) * ‖p.1‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq (𝕜 := ℝ)).comp contDiff_fst)
  have h2 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      (lam / 2) * ‖p.2‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq (𝕜 := ℝ)).comp contDiff_snd)
  exact (hL.add h1).sub h2

/-- For a convex-concave `L`, `x ↦ regPayoff L lam x y` is `lam`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_regPayoff
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hLCC : IsConvexConcave L) (lam : ℝ) (y : EuclideanSpace ℝ (Fin M)) :
    StrongConvexOn Set.univ lam (fun x ↦ regPayoff L lam x y) := by
  have hconv : ConvexOn ℝ Set.univ (fun x ↦ L x y - (lam / 2) * ‖y‖ ^ 2) :=
    ((isConvexConcave_iff.mp hLCC).1 y).add (convexOn_const _ convex_univ)
  have heq : (fun x ↦ regPayoff L lam x y) =
      fun x ↦ (L x y - (lam / 2) * ‖y‖ ^ 2) + lam / 2 * ‖x‖ ^ 2 := by
    ext x
    rw [regPayoff_apply]
    ring
  rw [heq]
  exact strongConvexOn_add_half_norm_sq hconv

/-- For a convex-concave `L`, `y ↦ regPayoff L lam x y` is `lam`-strongly concave on `Set.univ`. -/
theorem strongConcaveOn_regPayoff
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hLCC : IsConvexConcave L) (lam : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    StrongConcaveOn Set.univ lam (fun y ↦ regPayoff L lam x y) := by
  have hconc : ConcaveOn ℝ Set.univ (fun y ↦ L x y + (lam / 2) * ‖x‖ ^ 2) :=
    ((isConvexConcave_iff.mp hLCC).2 x).add (concaveOn_const _ convex_univ)
  have heq : (fun y ↦ regPayoff L lam x y) =
      fun y ↦ (L x y + (lam / 2) * ‖x‖ ^ 2) - lam / 2 * ‖y‖ ^ 2 := by
    ext y
    rw [regPayoff_apply]
  rw [heq]
  exact strongConcaveOn_sub_half_norm_sq hconc

/-- For `0 ≤ lam`, `regPayoff L lam` is convex-concave whenever `L` is convex-concave. -/
theorem isConvexConcave_regPayoff
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hLCC : IsConvexConcave L) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsConvexConcave (regPayoff L lam) := by
  refine isConvexConcave_iff.mpr ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · exact (strongConvexOn_regPayoff hLCC lam y).convexOn fun r ↦ by
      exact mul_nonneg (div_nonneg hlam zero_le_two) (sq_nonneg r)
  · exact (strongConcaveOn_regPayoff hLCC lam x).concaveOn fun r ↦ by
      exact mul_nonneg (div_nonneg hlam zero_le_two) (sq_nonneg r)

/-- For `0 < lam`, `regPayoff L lam` is strictly convex-concave whenever `L` is convex-concave. -/
theorem isStrictlyConvexConcave_regPayoff
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hLCC : IsConvexConcave L) {lam : ℝ} (hlam : 0 < lam) :
    IsStrictlyConvexConcave (regPayoff L lam) :=
  isStrictlyConvexConcave_iff.mpr ⟨isConvexConcave_regPayoff hLCC hlam.le, fun _ y ↦
    Or.inl ((strongConvexOn_regPayoff hLCC lam y).strictConvexOn hlam)⟩

/-- Regularized hidden convex-concave game obtained by replacing `G.L` with `regPayoff G.L lam`
for `0 ≤ lam`. -/
@[expose] noncomputable def regHiddenGame {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁) (lam : ℝ) (hlam : 0 ≤ lam) : HiddenGame N M n₁ m₁ where
  f := G.f
  g := G.g
  L := regPayoff G.L lam
  fContDiff := G.fContDiff
  gContDiff := G.gContDiff
  LContDiff := contDiff_regPayoff G.LContDiff lam
  LConvexConcave := isConvexConcave_regPayoff G.LConvexConcave hlam

@[simp, grind =]
theorem regHiddenGame_f {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁) (lam : ℝ) (hlam : 0 ≤ lam) :
    (regHiddenGame G lam hlam).f = G.f :=
  rfl

@[simp, grind =]
theorem regHiddenGame_g {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁) (lam : ℝ) (hlam : 0 ≤ lam) :
    (regHiddenGame G lam hlam).g = G.g :=
  rfl

@[simp, grind =]
theorem regHiddenGame_L {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁) (lam : ℝ) (hlam : 0 ≤ lam) :
    (regHiddenGame G lam hlam).L = regPayoff G.L lam :=
  rfl

/-- Joint partial-gradient operator `(∇_x L(x, y), ∇_y L(x, y))` on the product space. -/
noncomputable def partialGradPair
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) :=
  (gradient (fun x ↦ L x z.2) z.1, gradient (fun y ↦ L z.1 y) z.2)

/-- Defining equality for `partialGradPair`. -/
theorem partialGradPair_def
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    partialGradPair L z = (gradient (fun x ↦ L x z.2) z.1, gradient (fun y ↦ L z.1 y) z.2) := by
  unfold partialGradPair
  rfl

/-- Componentwise evaluation of `partialGradPair`. -/
@[simp, grind =]
theorem partialGradPair_apply
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    partialGradPair L z = (gradient (fun x ↦ L x z.2) z.1, gradient (fun y ↦ L z.1 y) z.2) := by
  unfold partialGradPair
  rfl

private lemma partialGradPair_eq_toLp
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    partialGradPair L z =
      (WithLp.toLp 2 (fun i ↦ partialMin L z.1 z.2 i),
       WithLp.toLp 2 (fun j ↦ partialMax L z.1 z.2 j)) := by
  ext i <;> simp [partialGradPair_apply, partialMin_apply, partialMax_apply]

/-- When `L` is `C²`, `partialGradPair L` is `C¹` on the product space. -/
theorem contDiff_partialGradPair
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hL : ContDiff ℝ 2 (Function.uncurry L)) :
    ContDiff ℝ 1 (partialGradPair L) := by
  have heq : partialGradPair L = fun z ↦
      (WithLp.toLp 2 (fun i ↦ partialMin L z.1 z.2 i),
       WithLp.toLp 2 (fun j ↦ partialMax L z.1 z.2 j)) :=
    funext partialGradPair_eq_toLp
  rw [heq]
  exact (contDiff_piLp_toLp fun i ↦ contDiff_partialMin hL i).prodMk
    (contDiff_piLp_toLp fun j ↦ contDiff_partialMax hL j)

private lemma differentiableAt_uncurry_fst
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hL : ContDiff ℝ 2 (Function.uncurry L))
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    DifferentiableAt ℝ (fun u ↦ L u y) x :=
  ((hL.differentiable (by decide)).differentiableAt).comp x
    (differentiableAt_id.prodMk (differentiableAt_const y))

private lemma differentiableAt_uncurry_snd
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hL : ContDiff ℝ 2 (Function.uncurry L))
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    DifferentiableAt ℝ (fun v ↦ L x v) y :=
  ((hL.differentiable (by decide)).differentiableAt).comp y
    ((differentiableAt_const x).prodMk differentiableAt_id)

/-- Explicit formula for `partialGradPair (regPayoff L lam)`. -/
theorem partialGradPair_regPayoff
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hL : ContDiff ℝ 2 (Function.uncurry L)) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    partialGradPair (regPayoff L lam) z = partialGradPair L z + (lam • z.1, -(lam • z.2)) := by
  rw [partialGradPair_apply, partialGradPair_apply, Prod.mk_add_mk]
  refine Prod.ext ?_ ?_
  · have heq : (fun x ↦ regPayoff L lam x z.2) =
        (fun x ↦ L x z.2) + fun x ↦ (lam / 2) * ‖x‖ ^ 2 + (-((lam / 2) * ‖z.2‖ ^ 2)) := by
      ext x
      simp [regPayoff_apply]
      ring
    rw [heq, TauCeti.gradient_add (differentiableAt_uncurry_fst hL z.1 z.2)
      ((TauCeti.hasGradientAt_mul_norm_sq_add lam _ z.1).differentiableAt),
      TauCeti.gradient_mul_norm_sq_add]
  · have heq : (fun y ↦ regPayoff L lam z.1 y) =
        (fun y ↦ L z.1 y) + fun y ↦ ((-lam) / 2) * ‖y‖ ^ 2 + (lam / 2) * ‖z.1‖ ^ 2 := by
      ext y
      simp [regPayoff_apply]
      ring
    rw [heq, TauCeti.gradient_add (differentiableAt_uncurry_snd hL z.1 z.2)
      ((TauCeti.hasGradientAt_mul_norm_sq_add (-lam) _ z.2).differentiableAt),
      TauCeti.gradient_mul_norm_sq_add, neg_smul]

/-- Characterization of von Neumann solutions of `regPayoff L lam` for `0 ≤ lam` via
vanishing of `partialGradPair (regPayoff L lam)`. -/
theorem mem_vonNeumannSolutions_regPayoff_iff
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hL : ContDiff ℝ 2 (Function.uncurry L)) (hLCC : IsConvexConcave L)
    {lam : ℝ} (hlam : 0 ≤ lam) {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)} :
    z ∈ vonNeumannSolutions (regPayoff L lam) ↔ partialGradPair (regPayoff L lam) z = 0 := by
  have hLC' : ContDiff ℝ 2 (Function.uncurry (regPayoff L lam)) := contDiff_regPayoff hL lam
  have hLCC' : IsConvexConcave (regPayoff L lam) := isConvexConcave_regPayoff hLCC hlam
  rw [← Prod.mk.eta (p := z),
    mem_vonNeumannSolutions_iff_gradient_eq_zero hLCC'
      (differentiableAt_uncurry_fst hLC' z.1 z.2)
      (differentiableAt_uncurry_snd hLC' z.1 z.2),
    partialGradPair_apply, Prod.mk_eq_zero]

/-- For `0 < lam`, `regPayoff L lam` has at most one von Neumann solution. -/
theorem unique_vonNeumannSolutions_regPayoff
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hLCC : IsConvexConcave L) {lam : ℝ} (hlam : 0 < lam)
    {z₁ z₂ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hz₁ : z₁ ∈ vonNeumannSolutions (regPayoff L lam))
    (hz₂ : z₂ ∈ vonNeumannSolutions (regPayoff L lam)) : z₁ = z₂ := by
  have h1 := (mem_vonNeumannSolutions_iff.mp hz₁) z₂.1 z₂.2
  have h2 := (mem_vonNeumannSolutions_iff.mp hz₂) z₁.1 z₁.2
  have hmin₁ : IsMinOn (fun x ↦ regPayoff L lam x z₁.2) Set.univ z₁.1 :=
    isMinOn_iff.mpr fun x _ ↦ ((mem_vonNeumannSolutions_iff.mp hz₁) x z₁.2).2
  have hmax₁ : IsMaxOn (fun y ↦ regPayoff L lam z₁.1 y) Set.univ z₁.2 :=
    isMaxOn_iff.mpr fun y _ ↦ ((mem_vonNeumannSolutions_iff.mp hz₁) z₁.1 y).1
  have hval : regPayoff L lam z₁.1 z₁.2 = regPayoff L lam z₂.1 z₂.2 :=
    le_antisymm (h1.2.trans h2.1) (h2.2.trans h1.1)
  have hx : z₁.1 = z₂.1 := by
    by_contra hne
    have hsc := (strongConvexOn_regPayoff hLCC lam z₁.2).strictConvexOn hlam
    have hmid := hsc.2 (mem_univ z₁.1) (mem_univ z₂.1) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hlow : regPayoff L lam z₁.1 z₁.2 ≤
        regPayoff L lam ((1 / 2 : ℝ) • z₁.1 + (1 / 2 : ℝ) • z₂.1) z₁.2 := hmin₁ (mem_univ _)
    have hle_z21 : regPayoff L lam z₂.1 z₁.2 ≤ regPayoff L lam z₁.1 z₁.2 := by
      linarith [h1.1, h2.2]
    simp only [smul_eq_mul] at hmid
    linarith
  have hy : z₁.2 = z₂.2 := by
    by_contra hne
    have hsc := (strongConcaveOn_regPayoff hLCC lam z₁.1).strictConcaveOn hlam
    have hmid := hsc.2 (mem_univ z₁.2) (mem_univ z₂.2) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hhi : regPayoff L lam z₁.1 ((1 / 2 : ℝ) • z₁.2 + (1 / 2 : ℝ) • z₂.2) ≤
        regPayoff L lam z₁.1 z₁.2 := hmax₁ (mem_univ _)
    have hge_z12 : regPayoff L lam z₁.1 z₁.2 ≤ regPayoff L lam z₁.1 z₂.2 := by
      have h2' := ((mem_vonNeumannSolutions_iff.mp hz₂) z₁.1 z₁.2).2
      rw [← hx] at h2'
      linarith [hval]
    simp only [smul_eq_mul] at hmid
    linarith
  exact Prod.ext hx hy

end RegPayoffDefs

/-! ### 2. Invertible Hessian Uniqueness and Implicit Function Perturbation -/

section ImplicitPerturbation

variable {N M : ℕ}

/-- The set of von Neumann solutions of a convex-concave payoff `L` is convex
(`contents/regularization.tex:11`). -/
theorem convex_vonNeumannSolutions {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {L : E₁ → E₂ → ℝ} (hLCC : IsConvexConcave L) :
    Convex ℝ (vonNeumannSolutions L) := by
  rintro ⟨p₁, q₁⟩ hpq₁ ⟨p₂, q₂⟩ hpq₂ a b ha hb hab
  have h1 := mem_vonNeumannSolutions_iff.mp hpq₁
  have h2 := mem_vonNeumannSolutions_iff.mp hpq₂
  dsimp only at h1 h2
  have hv : L p₁ q₁ = L p₂ q₂ := le_antisymm
    ((h1 p₂ q₂).2.trans (h2 p₁ q₁).1) ((h2 p₁ q₁).2.trans (h1 p₂ q₂).1)
  have hsum : a * L p₁ q₁ + b * L p₂ q₂ = L p₁ q₁ := by
    rw [← hv, ← add_mul, hab, one_mul]
  refine mem_vonNeumannSolutions_iff.mpr fun x y ↦ ?_
  have hmid_eq : L (a • p₁ + b • p₂) (a • q₁ + b • q₂) = L p₁ q₁ := by
    have hupper : L (a • p₁ + b • p₂) (a • q₁ + b • q₂) ≤ L p₁ q₁ := by
      have hc := ((isConvexConcave_iff.mp hLCC).1 (a • q₁ + b • q₂)).2
        (mem_univ p₁) (mem_univ p₂) ha hb hab
      have hwa : a * L p₁ (a • q₁ + b • q₂) ≤ a * L p₁ q₁ :=
        mul_le_mul_of_nonneg_left (h1 p₁ _).1 ha
      have hwb : b * L p₂ (a • q₁ + b • q₂) ≤ b * L p₂ q₂ :=
        mul_le_mul_of_nonneg_left (h2 p₂ _).1 hb
      simp only [smul_eq_mul] at hc
      linarith
    have hlower : L p₁ q₁ ≤ L (a • p₁ + b • p₂) (a • q₁ + b • q₂) := by
      have hc := ((isConvexConcave_iff.mp hLCC).2 (a • p₁ + b • p₂)).2
        (mem_univ q₁) (mem_univ q₂) ha hb hab
      have hwa : a * L p₁ q₁ ≤ a * L (a • p₁ + b • p₂) q₁ :=
        mul_le_mul_of_nonneg_left (h1 _ q₁).2 ha
      have hwb : b * L p₂ q₂ ≤ b * L (a • p₁ + b • p₂) q₂ :=
        mul_le_mul_of_nonneg_left (h2 _ q₂).2 hb
      simp only [smul_eq_mul] at hc
      linarith
    exact le_antisymm hupper hlower
  change L (a • p₁ + b • p₂) y ≤ L (a • p₁ + b • p₂) (a • q₁ + b • q₂) ∧
    L (a • p₁ + b • p₂) (a • q₁ + b • q₂) ≤ L x (a • q₁ + b • q₂)
  rw [hmid_eq]
  constructor
  · have hc := ((isConvexConcave_iff.mp hLCC).1 y).2 (mem_univ p₁) (mem_univ p₂) ha hb hab
    have hwa : a * L p₁ y ≤ a * L p₁ q₁ := mul_le_mul_of_nonneg_left (h1 p₁ y).1 ha
    have hwb : b * L p₂ y ≤ b * L p₂ q₂ := mul_le_mul_of_nonneg_left (h2 p₂ y).1 hb
    simp only [smul_eq_mul] at hc
    linarith
  · have hc := ((isConvexConcave_iff.mp hLCC).2 x).2 (mem_univ q₁) (mem_univ q₂) ha hb hab
    have hwa : a * L p₁ q₁ ≤ a * L x q₁ := mul_le_mul_of_nonneg_left (h1 x q₁).2 ha
    have hwb : b * L p₂ q₂ ≤ b * L x q₂ := mul_le_mul_of_nonneg_left (h2 x q₂).2 hb
    simp only [smul_eq_mul] at hc
    linarith

/-- **Uniqueness under invertible Hessian (`contents/regularization.tex:11`)**: if `L` is `C²`
convex-concave, `zstar ∈ vonNeumannSolutions L`, and `fderiv ℝ (partialGradPair L) zstar` is
invertible, then `zstar` is the unique element of `vonNeumannSolutions L`. -/
theorem unique_vonNeumannSolution_of_invertible_hessian
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hLCC : IsConvexConcave L)
    {zstar : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hzstar : zstar ∈ vonNeumannSolutions L)
    (hinv : (fderiv ℝ (partialGradPair L) zstar).IsInvertible)
    {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)}
    (hz : z ∈ vonNeumannSolutions L) : z = zstar := by
  let γ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) :=
    fun t ↦ (1 - t) • zstar + t • z
  have hγ0 : γ 0 = zstar := by
    simp [γ]
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ vonNeumannSolutions L := fun t ht ↦
    (convex_vonNeumannSolutions hLCC) hzstar hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, partialGradPair L (γ t) = 0 := fun t ht ↦ by
    have hm := hγ_mem t ht
    have hz_vn : ((γ t).1, (γ t).2) ∈ vonNeumannSolutions L := hm
    have hgrad := (mem_vonNeumannSolutions_iff_gradient_eq_zero hLCC
      (differentiableAt_uncurry_fst hLC (γ t).1 (γ t).2)
      (differentiableAt_uncurry_snd hLC (γ t).1 (γ t).2)).mp hz_vn
    rw [partialGradPair_apply, Prod.mk_eq_zero]
    exact hgrad
  have hγ_deriv : HasDerivAt γ (z - zstar) 0 := by
    have h1 : γ = fun t : ℝ ↦ zstar + t • (z - zstar) := by
      ext t : 1
      dsimp [γ]
      module
    rw [h1]
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (z - zstar)).const_add zstar
  have hf_diff : HasFDerivAt (partialGradPair L) (fderiv ℝ (partialGradPair L) zstar) (γ 0) := by
    rw [hγ0]
    exact ((contDiff_partialGradPair hLC).differentiable one_ne_zero zstar).hasFDerivAt
  have hcomp : HasDerivAt (partialGradPair L ∘ γ)
      ((fderiv ℝ (partialGradPair L) zstar) (z - zstar)) 0 :=
    hf_diff.comp_hasDerivAt 0 hγ_deriv
  have hconst_deriv : HasDerivWithinAt (partialGradPair L ∘ γ) 0 (Set.Icc (0 : ℝ) 1) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (0 : ℝ) 1) (0 :
      EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))).congr
      (fun t ht ↦ hγ_eq t ht) (hγ_eq 0 ⟨le_rfl, zero_le_one⟩)
  have huniq_w : (fderiv ℝ (partialGradPair L) zstar) (z - zstar) = 0 :=
    (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv (Set.Icc (0 : ℝ) 1)
      hcomp.hasDerivWithinAt hconst_deriv
  have hdiff0 : z - zstar = 0 := hinv.injective (huniq_w.trans (map_zero _).symm)
  exact sub_eq_zero.mp hdiff0

/-- **Implicit Function Perturbation Neighborhood Theorem (`\label{th:regularization:main}`)**:
for a `C²` convex-concave utility `L` with nonempty `vonNeumannSolutions L` and invertible
`fderiv ℝ (partialGradPair L) z` at every equilibrium, `L` has a unique equilibrium `z₀`, and for
every `ε > 0` there exists `δ > 0` such that every `lam ∈ Set.Ioo 0 δ` yields a unique equilibrium
`zLam` of `regPayoff L lam` with `dist zLam z₀ < ε`. -/
theorem th_regularization_main_nhds
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hLCC : IsConvexConcave L)
    (hne : (vonNeumannSolutions L).Nonempty)
    (hinv : ∀ z ∈ vonNeumannSolutions L, (fderiv ℝ (partialGradPair L) z).IsInvertible) :
    (∃! z₀, z₀ ∈ vonNeumannSolutions L) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ lam ∈ Set.Ioo 0 δ,
        ∃! zLam, zLam ∈ vonNeumannSolutions (regPayoff L lam) ∧
          ∀ z₀ ∈ vonNeumannSolutions L, dist zLam z₀ < ε := by
  obtain ⟨zstar, hzstar⟩ := hne
  have hz_uniq : ∀ z₀ ∈ vonNeumannSolutions L, z₀ = zstar := fun z₀ hz₀ ↦
    unique_vonNeumannSolution_of_invertible_hessian hLC hLCC hzstar (hinv zstar hzstar) hz₀
  refine ⟨⟨zstar, hzstar, hz_uniq⟩, fun ε hε ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)
  let r : ℝ × E → E := fun p ↦ partialGradPair (regPayoff L p.1) p.2
  have hr_eq : r = fun p : ℝ × E ↦ partialGradPair L p.2 + (p.1 • p.2.1, -(p.1 • p.2.2)) := by
    ext ⟨lam, z⟩ : 1
    exact partialGradPair_regPayoff hLC lam z
  have hr_contDiff : ContDiff ℝ 1 r := by
    rw [hr_eq]
    have h1 : ContDiff ℝ 1 (fun p : ℝ × E ↦ partialGradPair L p.2) :=
      (contDiff_partialGradPair hLC).comp contDiff_snd
    have h2 : ContDiff ℝ 1 (fun p : ℝ × E ↦ p.1 • p.2.1) :=
      contDiff_fst.smul (contDiff_fst.comp contDiff_snd)
    have h3 : ContDiff ℝ 1 (fun p : ℝ × E ↦ -(p.1 • p.2.2)) :=
      (contDiff_fst.smul (contDiff_snd.comp contDiff_snd)).neg
    exact h1.add (h2.prodMk h3)
  have hr_at : ContDiffAt ℝ 1 r (0, zstar) := hr_contDiff.contDiffAt
  have hr_deriv_right :
      (fderiv ℝ r (0, zstar) ∘L ContinuousLinearMap.inr ℝ ℝ E) =
        fderiv ℝ (partialGradPair L) zstar := by
    have hcomp : HasFDerivAt (fun z : E ↦ r (0, z))
        (fderiv ℝ r (0, zstar) ∘L ContinuousLinearMap.inr ℝ ℝ E) zstar :=
      ((hr_contDiff.differentiable one_ne_zero (0, zstar)).hasFDerivAt).comp zstar
        (hasFDerivAt_prodMk_right 0 zstar)
    have hfun : (fun z : E ↦ r (0, z)) = partialGradPair L := by
      ext z : 1
      simp [r]
    rw [hfun] at hcomp
    exact hcomp.fderiv.symm
  have hinv_r : (fderiv ℝ r (0, zstar) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible := by
    rw [hr_deriv_right]
    exact hinv zstar hzstar
  let g := hr_at.implicitFunction one_ne_zero hinv_r
  have hg0 : g 0 = zstar := hr_at.implicitFunction_apply_self one_ne_zero hinv_r
  have hg_cont : ContinuousAt g 0 :=
    (hr_at.contDiffAt_implicitFunction one_ne_zero hinv_r).continuousAt
  have hg_ev : ∀ᶠ lam in 𝓝 (0 : ℝ), r (lam, g lam) = r (0, zstar) :=
    hr_at.eventually_apply_implicitFunction one_ne_zero hinv_r
  have hg_ball : ∀ᶠ lam in 𝓝 (0 : ℝ), dist (g lam) zstar < ε := by
    have hball : Metric.ball zstar ε ∈ 𝓝 (g 0) := by
      rw [hg0]
      exact Metric.ball_mem_nhds zstar hε
    exact hg_cont.eventually hball
  have hr0 : r (0, zstar) = 0 := by
    change partialGradPair (regPayoff L 0) zstar = 0
    rw [regPayoff_zero]
    have hgrad := (mem_vonNeumannSolutions_iff_gradient_eq_zero hLCC
      (differentiableAt_uncurry_fst hLC zstar.1 zstar.2)
      (differentiableAt_uncurry_snd hLC zstar.1 zstar.2)).mp hzstar
    rw [partialGradPair_apply, Prod.mk_eq_zero]
    exact hgrad
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (hg_ev.and hg_ball)
  refine ⟨δ, hδ, fun lam hlam ↦ ?_⟩
  have hdist0 : dist lam 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam.1]
    exact hlam.2
  obtain ⟨hr_lam, hdist_lam⟩ := hδ_prop hdist0
  rw [hr0] at hr_lam
  have hmem_lam : g lam ∈ vonNeumannSolutions (regPayoff L lam) :=
    (mem_vonNeumannSolutions_regPayoff_iff hLC hLCC hlam.1.le).mpr hr_lam
  refine ⟨g lam, ⟨hmem_lam, fun z₀ hz₀ ↦ ?_⟩, fun z' ⟨hz', _⟩ ↦ ?_⟩
  · rw [hz_uniq z₀ hz₀]
    exact hdist_lam
  · exact unique_vonNeumannSolutions_regPayoff hLCC hlam.1 hz' hmem_lam

/-- **Regularization Perturbation Theorem (`\label{th:regularization:main}`)**
(`contents/theorems/th_regularization.tex`, `appendix/convex.tex:410-428`): if `L` is `C²`
convex-concave with nonempty `vonNeumannSolutions L` and invertible Jacobian
`fderiv ℝ (partialGradPair L) z` at every equilibrium `z ∈ vonNeumannSolutions L`, then `L` has a
unique equilibrium and for every `ε > 0` there exists `lam > 0` such that `regPayoff L lam` has a
unique equilibrium within distance `< ε` of every equilibrium of `L`. -/
theorem th_regularization_main
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hLCC : IsConvexConcave L)
    (hne : (vonNeumannSolutions L).Nonempty)
    (hinv : ∀ z ∈ vonNeumannSolutions L, (fderiv ℝ (partialGradPair L) z).IsInvertible) :
    (∃! z₀, z₀ ∈ vonNeumannSolutions L) ∧
      ∀ ε > 0, ∃ lam > 0, ∃! zLam, zLam ∈ vonNeumannSolutions (regPayoff L lam) ∧
        ∀ z₀ ∈ vonNeumannSolutions L, dist zLam z₀ < ε := by
  obtain ⟨huniq, hnhds⟩ := th_regularization_main_nhds hLC hLCC hne hinv
  refine ⟨huniq, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hprop⟩ := hnhds ε hε
  exact ⟨δ / 2, half_pos hδ, hprop (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩⟩

end ImplicitPerturbation

/-! ### 3. Exponential Convergence Rate Under Regularization (`\label{th:regularization:rate}`) -/

section RegularizationRate

variable {N M : ℕ} {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}

/-- Strong-convexity-concavity refinement of the Lyapunov directional derivative bound for
`regHiddenGame G lam hlam`:
`H'(xy)(v(xy)) ≤ -(lam / 2) * (‖xy.1 - p‖ ^ 2 + ‖xy.2 - q‖ ^ 2)`
(`appendix/convex.tex:439-441`). -/
theorem hccLyapunovFDeriv_regHiddenGame_le
    (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {lam : ℝ} (hlam : 0 ≤ lam)
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hsafe : IsSafeInit (regHiddenGame G lam hlam) hf hg θ₀ φ₀ p q)
    (hpq : (p, q) ∈ vonNeumannSolutions (regPayoff G.L lam))
    (xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    hccLyapunovFDeriv (regHiddenGame G lam hlam) hf hg θ₀ φ₀ p q xy
        ((regHiddenGame G lam hlam).transformedVec hf hg θ₀ φ₀ xy) ≤
      -(lam / 2) * (‖xy.1 - p‖ ^ 2 + ‖xy.2 - q‖ ^ 2) := by
  let G' := regHiddenGame G lam hlam
  have hle := hccLyapunovFDeriv_transformedVec_le (G := G') (hf := hf) (hg := hg) hsafe xy
  have hL'_eq : G'.L = regPayoff G.L lam := regHiddenGame_L G lam hlam
  have hLC' : ContDiff ℝ 2 (Function.uncurry G'.L) := G'.LContDiff
  obtain ⟨hgrad_p, hgrad_q⟩ := (mem_vonNeumannSolutions_iff_gradient_eq_zero G'.LConvexConcave
    (differentiableAt_uncurry_fst hLC' p q) (differentiableAt_uncurry_snd hLC' p q)).mp
      (hL'_eq.symm ▸ hpq)
  have hdiff_u : ∀ u : EuclideanSpace ℝ (Fin N),
      HasGradientAt (fun u' ↦ G'.L u' q) (gradient (fun u' ↦ G'.L u' q) u) u := fun u ↦
    (differentiableAt_uncurry_fst hLC' u q).hasGradientAt
  have hdiff_v : ∀ v : EuclideanSpace ℝ (Fin M),
      HasGradientAt (fun v' ↦ G'.L p v') (gradient (fun v' ↦ G'.L p v') v) v := fun v ↦
    (differentiableAt_uncurry_snd hLC' p v).hasGradientAt
  have hsc_x : StrongConvexOn Set.univ lam (fun u' ↦ G'.L u' q) := by
    rw [hL'_eq]
    exact strongConvexOn_regPayoff G.LConvexConcave lam q
  have hsc_y : StrongConcaveOn Set.univ lam (fun v' ↦ G'.L p v') := by
    rw [hL'_eq]
    exact strongConcaveOn_regPayoff G.LConvexConcave lam p
  have hx_bound := (strongConvexOn_iff_tangent_le convex_univ fun u _ ↦ hdiff_u u).mp hsc_x
    p (mem_univ _) xy.1 (mem_univ _)
  have hy_bound := (strongConcaveOn_iff_tangent_le convex_univ fun v _ ↦ hdiff_v v).mp hsc_y
    q (mem_univ _) xy.2 (mem_univ _)
  rw [hgrad_p, inner_zero_left, add_zero] at hx_bound
  rw [hgrad_q, inner_zero_left, add_zero] at hy_bound
  linarith

private lemma coord_grad_sq_bounds_on_sublevel
    {d : ℕ} {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : EuclideanSpace ℝ (Fin d)} (hne : gradient k x₀ ≠ 0)
    {p₀ : ℝ} (hp₀ : p₀ ∈ gradFlowRange k hflow x₀)
    {κ K : ℝ} (hκ_pos : 0 < κ) (hκ_le_K : κ ≤ K) {z₀ : ℝ}
    (hbounds : ∀ u : ℝ, u ∈ gradFlowRange k hflow x₀ →
      hccLyapunovCoord k hflow x₀ p₀ u ≤ hccLyapunovCoord k hflow x₀ p₀ z₀ →
      κ ≤ ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2 ∧
        ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2 ≤ K)
    {z : ℝ} (hz : z ∈ gradFlowRange k hflow x₀)
    (hz_sub : hccLyapunovCoord k hflow x₀ p₀ z ≤ hccLyapunovCoord k hflow x₀ p₀ z₀) :
    (z - p₀) ^ 2 / (2 * K) ≤ hccLyapunovCoord k hflow x₀ p₀ z ∧
      hccLyapunovCoord k hflow x₀ p₀ z ≤ (z - p₀) ^ 2 / (2 * κ) := by
  have hK_pos : 0 < K := hκ_pos.trans_le hκ_le_K
  have hord := ordConnected_gradFlowRange hk hflow x₀
  let Lc : ℝ → ℝ := hccLyapunovCoord k hflow x₀ p₀
  let Dq : ℝ → ℝ := fun u ↦ ‖gradient k (reparamMap k hflow x₀ u)‖ ^ 2
  have hquad_d : ∀ c : ℝ, 0 < c → ∀ u : ℝ,
      HasDerivAt (fun w ↦ (w - p₀) ^ 2 / (2 * c)) ((u - p₀) / c) u := fun c hc u ↦ by
    refine ((((hasDerivAt_id' u).sub_const p₀).pow 2).div_const (2 * c)).congr_deriv ?_
    field_simp [hc.ne']
    ring
  have hLc_d : ∀ u ∈ gradFlowRange k hflow x₀, HasDerivAt Lc ((u - p₀) / Dq u) u :=
    fun u hu ↦ hasDerivAt_hccLyapunovCoord hk hflow hne hp₀ hu
  have hLc_0 : Lc p₀ = 0 := hccLyapunovCoord_self k hflow x₀ p₀
  rcases le_or_gt p₀ z with hpz | hzp
  · have hsub : Set.Icc p₀ z ⊆ gradFlowRange k hflow x₀ := hord.out hp₀ hz
    have hD : ∀ u ∈ Set.Icc p₀ z, κ ≤ Dq u ∧ Dq u ≤ K := fun u hu ↦
      hbounds u (hsub hu)
        (((strictMonoOn_hccLyapunovCoord_Ici hk hflow hne hp₀).monotoneOn
          ⟨hsub hu, hu.1⟩ ⟨hz, hpz⟩ hu.2).trans hz_sub)
    have hlo : (z - p₀) ^ 2 / (2 * K) ≤ Lc z := by
      have hm : MonotoneOn (fun u ↦ Lc u - (u - p₀) ^ 2 / (2 * K)) (Set.Icc p₀ z) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p₀ z)
          (fun u hu ↦
            ((hLc_d u (hsub hu)).sub (hquad_d K hK_pos u)).continuousAt.continuousWithinAt)
          (fun u hu ↦ ((hLc_d u (hsub (interior_subset hu))).sub
            (hquad_d K hK_pos u)).hasDerivWithinAt)
          fun u hu ↦ sub_nonneg.mpr (div_le_div_of_nonneg_left
            (sub_nonneg.mpr (interior_subset hu).1)
            (hκ_pos.trans_le (hD u (interior_subset hu)).1) (hD u (interior_subset hu)).2)
      have hle := hm ⟨le_rfl, hpz⟩ ⟨hpz, le_rfl⟩ hpz
      simp only [hLc_0, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div] at hle
      linarith
    have hhi : Lc z ≤ (z - p₀) ^ 2 / (2 * κ) := by
      have hm : MonotoneOn (fun u ↦ (u - p₀) ^ 2 / (2 * κ) - Lc u) (Set.Icc p₀ z) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p₀ z)
          (fun u hu ↦
            ((hquad_d κ hκ_pos u).sub (hLc_d u (hsub hu))).continuousAt.continuousWithinAt)
          (fun u hu ↦ ((hquad_d κ hκ_pos u).sub
            (hLc_d u (hsub (interior_subset hu)))).hasDerivWithinAt)
          fun u hu ↦ sub_nonneg.mpr (div_le_div_of_nonneg_left
            (sub_nonneg.mpr (interior_subset hu).1) hκ_pos (hD u (interior_subset hu)).1)
      have hle := hm ⟨le_rfl, hpz⟩ ⟨hpz, le_rfl⟩ hpz
      simp only [hLc_0, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div] at hle
      linarith
    exact ⟨hlo, hhi⟩
  · have hsub : Set.Icc z p₀ ⊆ gradFlowRange k hflow x₀ := hord.out hz hp₀
    have hD : ∀ u ∈ Set.Icc z p₀, κ ≤ Dq u ∧ Dq u ≤ K := fun u hu ↦
      hbounds u (hsub hu)
        (((strictAntiOn_hccLyapunovCoord_Iic hk hflow hne hp₀).antitoneOn
          ⟨hz, hzp.le⟩ ⟨hsub hu, hu.2⟩ hu.1).trans hz_sub)
    have hlo : (z - p₀) ^ 2 / (2 * K) ≤ Lc z := by
      have ha : AntitoneOn (fun u ↦ Lc u - (u - p₀) ^ 2 / (2 * K)) (Set.Icc z p₀) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z p₀)
          (fun u hu ↦
            ((hLc_d u (hsub hu)).sub (hquad_d K hK_pos u)).continuousAt.continuousWithinAt)
          (fun u hu ↦ ((hLc_d u (hsub (interior_subset hu))).sub
            (hquad_d K hK_pos u)).hasDerivWithinAt) fun u hu ↦ by
              have hu' := interior_subset hu
              have h1 := div_le_div_of_nonneg_left (sub_nonneg.mpr hu'.2)
                (hκ_pos.trans_le (hD u hu').1) (hD u hu').2
              have : (u - p₀) / K = -((p₀ - u) / K) := by ring
              have : (u - p₀) / Dq u = -((p₀ - u) / Dq u) := by ring
              linarith
      have hle := ha ⟨le_rfl, hzp.le⟩ ⟨hzp.le, le_rfl⟩ hzp.le
      simp only [hLc_0, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div] at hle
      linarith
    have hhi : Lc z ≤ (z - p₀) ^ 2 / (2 * κ) := by
      have ha : AntitoneOn (fun u ↦ (u - p₀) ^ 2 / (2 * κ) - Lc u) (Set.Icc z p₀) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z p₀)
          (fun u hu ↦
            ((hquad_d κ hκ_pos u).sub (hLc_d u (hsub hu))).continuousAt.continuousWithinAt)
          (fun u hu ↦ ((hquad_d κ hκ_pos u).sub
            (hLc_d u (hsub (interior_subset hu)))).hasDerivWithinAt) fun u hu ↦ by
              have hu' := interior_subset hu
              have h1 := div_le_div_of_nonneg_left (sub_nonneg.mpr hu'.2) hκ_pos (hD u hu').1
              have : (u - p₀) / κ = -((p₀ - u) / κ) := by ring
              have : (u - p₀) / Dq u = -((p₀ - u) / Dq u) := by ring
              linarith
      have hle := ha ⟨le_rfl, hzp.le⟩ ⟨hzp.le, le_rfl⟩ hzp.le
      simp only [hLc_0, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div] at hle
      linarith
    exact ⟨hlo, hhi⟩

/-- **Regularization Exponential Convergence Rate (`\label{th:regularization:rate}`)**
(`contents/theorems/th_conv_rate.tex`, `appendix/convex.tex:433-478`): for `lam > 0`, a
von Neumann solution `(p, q)` of `regPayoff G.L lam`, a safe initialization `(θ₀, φ₀)`, and
a global forward GDA trajectory `(θ, φ)` of `regHiddenGame G lam hlam.le`, there exist
initialization-dependent constants `c₀ > 0`, `c₁ > 0` such that
`outputSqDist G p q (θ t) (φ t) ≤ c₀ * Real.exp (-lam * c₁ * t)` for all `t ≥ 0`. -/
theorem th_regularization_rate
    (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {lam : ℝ} (hlam : 0 < lam)
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hpq : (p, q) ∈ vonNeumannSolutions (regPayoff G.L lam))
    (hsafe : IsSafeInit (regHiddenGame G lam hlam.le) hf hg θ₀ φ₀ p q)
    {θ : ℝ → MinParam n₁} {φ : ℝ → MaxParam m₁}
    (hsol : ODE.IsGlobalForwardODESol (regHiddenGame G lam hlam.le).gdaVec Set.univ
      (θ₀, φ₀) (fun t ↦ (θ t, φ t))) :
    ∃ c₀ > 0, ∃ c₁ > 0, ∀ t ≥ 0,
      outputSqDist G p q (θ t) (φ t) ≤ c₀ * Real.exp (-lam * c₁ * t) := by
  classical
  by_cases hNM : N = 0 ∧ M = 0
  · obtain ⟨rfl, rfl⟩ := hNM
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t _ ↦ ?_⟩
    rw [outputSqDist_eq_sum]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mul]
    exact (Real.exp_pos _).le
  · have huniv_ne : (Finset.univ : Finset (Fin N ⊕ Fin M)).Nonempty := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · have hM : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦ hNM ⟨rfl, hM0⟩
        exact ⟨Sum.inr ⟨0, hM⟩, Finset.mem_univ _⟩
      · exact ⟨Sum.inl ⟨0, hN⟩, Finset.mem_univ _⟩
    let G' := regHiddenGame G lam hlam.le
    obtain ⟨hne_f, hne_g, hp_range, hq_range⟩ := isSafeInit_iff.mp hsafe
    obtain ⟨hmem_dom, -, -, htrans_sol⟩ := theorem_reparametrization G' hf hg hsol
    obtain ⟨hderiv_H, -, hanti_H⟩ := lemma_lyapunov_function G' hsafe hpq htrans_sol
    let γ : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) :=
      fun t ↦ (G'.evalMin (θ t), G'.evalMax (φ t))
    let H₀ : ℝ := hccLyapunov G' hf hg θ₀ φ₀ p q (γ 0)
    let Ω : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :=
      {xy ∈ G'.transformedDomain hf hg θ₀ φ₀ | hccLyapunov G' hf hg θ₀ φ₀ p q xy ≤ H₀}
    obtain ⟨hΩ_comp, -⟩ := claim_omega_interior G' hsafe H₀
    have hΩ_ne : Ω.Nonempty := ⟨γ 0, hmem_dom 0 le_rfl, le_rfl⟩
    let D := G'.transformedDomain hf hg θ₀ φ₀
    let gradF_sq : Fin N → (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) → ℝ :=
      fun i xy ↦ ‖gradient (G'.f i) (reparamMap (G'.f i) (hf i) (θ₀ i) (xy.1 i))‖ ^ 2
    let gradG_sq : Fin M → (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) → ℝ :=
      fun j xy ↦ ‖gradient (G'.g j) (reparamMap (G'.g j) (hg j) (φ₀ j) (xy.2 j))‖ ^ 2
    have hcont_f : ∀ i : Fin N, ContinuousOn (gradF_sq i) Ω := fun i ↦ by
      have hcoord : ContinuousOn (fun xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          xy.1 i) D :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) i).continuous.comp continuous_fst).continuousOn
      have hrep : ContinuousOn (fun xy ↦
          reparamMap (G'.f i) (hf i) (θ₀ i) (xy.1 i)) D :=
        (continuousOn_reparamMap (G'.fContDiff i) (hf i) (θ₀ i)).comp hcoord
          fun xy hxy ↦ ((G'.mem_transformedDomain_iff hf hg).mp hxy).1 i
      have hgn : ContinuousOn (gradF_sq i) D :=
        (((G'.fContDiff i).continuous_gradient (by decide)).comp_continuousOn hrep).norm.pow 2
      exact hgn.mono fun _ hxy ↦ hxy.1
    have hcont_g : ∀ j : Fin M, ContinuousOn (gradG_sq j) Ω := fun j ↦ by
      have hcoord : ContinuousOn (fun xy : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          xy.2 j) D :=
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin M ↦ ℝ) j).continuous.comp continuous_snd).continuousOn
      have hrep : ContinuousOn (fun xy ↦
          reparamMap (G'.g j) (hg j) (φ₀ j) (xy.2 j)) D :=
        (continuousOn_reparamMap (G'.gContDiff j) (hg j) (φ₀ j)).comp hcoord
          fun xy hxy ↦ ((G'.mem_transformedDomain_iff hf hg).mp hxy).2 j
      have hgn : ContinuousOn (gradG_sq j) D :=
        (((G'.gContDiff j).continuous_gradient (by decide)).comp_continuousOn hrep).norm.pow 2
      exact hgn.mono fun _ hxy ↦ hxy.1
    choose xf_min hxf_min_Ω hxf_min using
      fun i : Fin N ↦ hΩ_comp.exists_isMinOn hΩ_ne (hcont_f i)
    choose xf_max hxf_max_Ω hxf_max using
      fun i : Fin N ↦ hΩ_comp.exists_isMaxOn hΩ_ne (hcont_f i)
    choose xg_min hxg_min_Ω hxg_min using
      fun j : Fin M ↦ hΩ_comp.exists_isMinOn hΩ_ne (hcont_g j)
    choose xg_max hxg_max_Ω hxg_max using
      fun j : Fin M ↦ hΩ_comp.exists_isMaxOn hΩ_ne (hcont_g j)
    let κ_fn : Fin N ⊕ Fin M → ℝ :=
      Sum.elim (fun i ↦ gradF_sq i (xf_min i)) (fun j ↦ gradG_sq j (xg_min j))
    let K_fn : Fin N ⊕ Fin M → ℝ :=
      Sum.elim (fun i ↦ gradF_sq i (xf_max i)) (fun j ↦ gradG_sq j (xg_max j))
    let κ : ℝ := (Finset.univ : Finset (Fin N ⊕ Fin M)).inf' huniv_ne κ_fn
    let K : ℝ := (Finset.univ : Finset (Fin N ⊕ Fin M)).sup' huniv_ne K_fn
    have hκ_pos : 0 < κ := (Finset.lt_inf'_iff huniv_ne).mpr fun s _ ↦ by
      cases s with
      | inl i =>
          exact sq_pos_of_pos (norm_pos_iff.mpr
            (gradient_reparamMap_ne_zero (G'.fContDiff i) (hf i) (hne_f i) _))
      | inr j =>
          exact sq_pos_of_pos (norm_pos_iff.mpr
            (gradient_reparamMap_ne_zero (G'.gContDiff j) (hg j) (hne_g j) _))
    have hκ_le_K : κ ≤ K := by
      obtain ⟨s₀, hs₀⟩ := huniv_ne
      have h1 : κ ≤ κ_fn s₀ := Finset.inf'_le κ_fn hs₀
      have h2 : κ_fn s₀ ≤ K_fn s₀ := by
        cases s₀ with
        | inl i => exact hxf_min i (hxf_max_Ω i)
        | inr j => exact hxg_min j (hxg_max_Ω j)
      exact (h1.trans h2).trans (Finset.le_sup' K_fn hs₀)
    have hK_pos : 0 < K := hκ_pos.trans_le hκ_le_K
    have hbounds_f : ∀ i : Fin N, ∀ xy ∈ Ω, κ ≤ gradF_sq i xy ∧ gradF_sq i xy ≤ K :=
      fun i xy hxy ↦
        ⟨(Finset.inf'_le κ_fn (Finset.mem_univ (Sum.inl i))).trans (hxf_min i hxy),
         (hxf_max i hxy).trans (Finset.le_sup' K_fn (Finset.mem_univ (Sum.inl i)))⟩
    have hbounds_g : ∀ j : Fin M, ∀ xy ∈ Ω, κ ≤ gradG_sq j xy ∧ gradG_sq j xy ≤ K :=
      fun j xy hxy ↦
        ⟨(Finset.inf'_le κ_fn (Finset.mem_univ (Sum.inr j))).trans (hxg_min j hxy),
         (hxg_max j hxy).trans (Finset.le_sup' K_fn (Finset.mem_univ (Sum.inr j)))⟩
    have hbox_f : ∀ i : Fin N, ∀ u : ℝ, u ∈ gradFlowRange (G'.f i) (hf i) (θ₀ i) →
        hccLyapunovCoord (G'.f i) (hf i) (θ₀ i) (p i) u ≤ H₀ →
        κ ≤ ‖gradient (G'.f i) (reparamMap (G'.f i) (hf i) (θ₀ i) u)‖ ^ 2 ∧
          ‖gradient (G'.f i) (reparamMap (G'.f i) (hf i) (θ₀ i) u)‖ ^ 2 ≤ K := by
      intro i u hu hle_H₀
      let x' : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Function.update p.ofLp i u)
      have hx'_mem : (x', q) ∈ Ω := by
        refine ⟨(G'.mem_transformedDomain_iff hf hg).mpr ⟨fun k ↦ ?_, fun j ↦ hq_range j⟩, ?_⟩
        · by_cases hik : k = i
          · subst hik; simpa [x'] using hu
          · have hk_eq : x' k = p k := by simp [x', Function.update, hik]
            rw [hk_eq]
            exact hp_range k
        · rw [hccLyapunov_def G' hf hg θ₀ φ₀ p q (x', q)]
          have hq_zero : (∑ j : Fin M,
              hccLyapunovCoord (G'.g j) (hg j) (φ₀ j) (q j) (q j)) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            exact hccLyapunovCoord_self (G'.g j) (hg j) (φ₀ j) (q j)
          have hx_sum : (∑ k : Fin N,
              hccLyapunovCoord (G'.f k) (hf k) (θ₀ k) (p k) (x' k)) =
              hccLyapunovCoord (G'.f i) (hf i) (θ₀ i) (p i) u := by
            rw [Finset.sum_eq_single i]
            · simp [x']
            · intro k _ hki
              have heq : x' k = p k := by simp [x', Function.update, hki]
              rw [heq]
              exact hccLyapunovCoord_self (G'.f k) (hf k) (θ₀ k) (p k)
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          rw [hq_zero, add_zero, hx_sum]
          exact hle_H₀
      simpa [gradF_sq, x'] using hbounds_f i (x', q) hx'_mem
    have hbox_g : ∀ j : Fin M, ∀ v : ℝ, v ∈ gradFlowRange (G'.g j) (hg j) (φ₀ j) →
        hccLyapunovCoord (G'.g j) (hg j) (φ₀ j) (q j) v ≤ H₀ →
        κ ≤ ‖gradient (G'.g j) (reparamMap (G'.g j) (hg j) (φ₀ j) v)‖ ^ 2 ∧
          ‖gradient (G'.g j) (reparamMap (G'.g j) (hg j) (φ₀ j) v)‖ ^ 2 ≤ K := by
      intro j v hv hle_H₀
      let y' : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (Function.update q.ofLp j v)
      have hy'_mem : (p, y') ∈ Ω := by
        refine ⟨(G'.mem_transformedDomain_iff hf hg).mpr ⟨fun i ↦ hp_range i, fun k ↦ ?_⟩, ?_⟩
        · by_cases hjk : k = j
          · subst hjk; simpa [y'] using hv
          · have hk_eq : y' k = q k := by simp [y', Function.update, hjk]
            rw [hk_eq]
            exact hq_range k
        · rw [hccLyapunov_def G' hf hg θ₀ φ₀ p q (p, y')]
          have hp_zero : (∑ i : Fin N,
              hccLyapunovCoord (G'.f i) (hf i) (θ₀ i) (p i) (p i)) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            exact hccLyapunovCoord_self (G'.f i) (hf i) (θ₀ i) (p i)
          have hy_sum : (∑ k : Fin M,
              hccLyapunovCoord (G'.g k) (hg k) (φ₀ k) (q k) (y' k)) =
              hccLyapunovCoord (G'.g j) (hg j) (φ₀ j) (q j) v := by
            rw [Finset.sum_eq_single j]
            · simp [y']
            · intro k _ hkj
              have heq : y' k = q k := by simp [y', Function.update, hkj]
              rw [heq]
              exact hccLyapunovCoord_self (G'.g k) (hg k) (φ₀ k) (q k)
            · intro hj; exact (hj (Finset.mem_univ j)).elim
          rw [hp_zero, zero_add, hy_sum]
          exact hle_H₀
      simpa [gradG_sq, y'] using hbounds_g j (p, y') hy'_mem
    have hsand_Ω : ∀ xy ∈ Ω,
        (‖xy.1 - p‖ ^ 2 + ‖xy.2 - q‖ ^ 2) / (2 * K) ≤
          hccLyapunov G' hf hg θ₀ φ₀ p q xy ∧
        hccLyapunov G' hf hg θ₀ φ₀ p q xy ≤
          (‖xy.1 - p‖ ^ 2 + ‖xy.2 - q‖ ^ 2) / (2 * κ) := by
      intro xy ⟨hxy_D, hxy_H₀⟩
      obtain ⟨hx_dom, hy_dom⟩ := (G'.mem_transformedDomain_iff hf hg).mp hxy_D
      have hxy_H₀' : (∑ i : Fin N, hccLyapunovCoord (G'.f i) (hf i) (θ₀ i) (p i) (xy.1 i)) +
          (∑ j : Fin M, hccLyapunovCoord (G'.g j) (hg j) (φ₀ j) (q j) (xy.2 j)) ≤ H₀ := by
        rwa [← hccLyapunov_def G' hf hg θ₀ φ₀ p q xy]
      have hsum_f_nn : 0 ≤ ∑ i : Fin N,
          hccLyapunovCoord (G'.f i) (hf i) (θ₀ i) (p i) (xy.1 i) :=
        Finset.sum_nonneg fun i _ ↦
          hccLyapunovCoord_nonneg (G'.fContDiff i) (hf i) (hne_f i) (hp_range i) (hx_dom i)
      have hsum_g_nn : 0 ≤ ∑ j : Fin M,
          hccLyapunovCoord (G'.g j) (hg j) (φ₀ j) (q j) (xy.2 j) :=
        Finset.sum_nonneg fun j _ ↦
          hccLyapunovCoord_nonneg (G'.gContDiff j) (hg j) (hne_g j) (hq_range j) (hy_dom j)
      have hcoord_f : ∀ i : Fin N,
          (xy.1 i - p i) ^ 2 / (2 * K) ≤
            hccLyapunovCoord (G'.f i) (hf i) (θ₀ i) (p i) (xy.1 i) ∧
          hccLyapunovCoord (G'.f i) (hf i) (θ₀ i) (p i) (xy.1 i) ≤
            (xy.1 i - p i) ^ 2 / (2 * κ) := fun i ↦ by
        have hle_i : hccLyapunovCoord (G'.f i) (hf i) (θ₀ i) (p i) (xy.1 i) ≤ H₀ := by
          have h1 := Finset.single_le_sum (fun k _ ↦
            hccLyapunovCoord_nonneg (G'.fContDiff k) (hf k) (hne_f k) (hp_range k) (hx_dom k))
            (Finset.mem_univ i)
          linarith
        exact coord_grad_sq_bounds_on_sublevel (G'.fContDiff i) (hf i) (hne_f i) (hp_range i)
          hκ_pos hκ_le_K (z₀ := xy.1 i) (fun u hu hle ↦ hbox_f i u hu (hle.trans hle_i))
          (hx_dom i) le_rfl
      have hcoord_g : ∀ j : Fin M,
          (xy.2 j - q j) ^ 2 / (2 * K) ≤
            hccLyapunovCoord (G'.g j) (hg j) (φ₀ j) (q j) (xy.2 j) ∧
          hccLyapunovCoord (G'.g j) (hg j) (φ₀ j) (q j) (xy.2 j) ≤
            (xy.2 j - q j) ^ 2 / (2 * κ) := fun j ↦ by
        have hle_j : hccLyapunovCoord (G'.g j) (hg j) (φ₀ j) (q j) (xy.2 j) ≤ H₀ := by
          have h1 := Finset.single_le_sum (fun k _ ↦
            hccLyapunovCoord_nonneg (G'.gContDiff k) (hg k) (hne_g k) (hq_range k) (hy_dom k))
            (Finset.mem_univ j)
          linarith
        exact coord_grad_sq_bounds_on_sublevel (G'.gContDiff j) (hg j) (hne_g j) (hq_range j)
          hκ_pos hκ_le_K (z₀ := xy.2 j) (fun v hv hle ↦ hbox_g j v hv (hle.trans hle_j))
          (hy_dom j) le_rfl
      have hnorm_x : ‖xy.1 - p‖ ^ 2 = ∑ i : Fin N, (xy.1 i - p i) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        ring
      have hnorm_y : ‖xy.2 - q‖ ^ 2 = ∑ j : Fin M, (xy.2 j - q j) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
        ring
      rw [hnorm_x, hnorm_y, add_div, Finset.sum_div, Finset.sum_div, add_div, Finset.sum_div,
        Finset.sum_div, hccLyapunov_def G' hf hg θ₀ φ₀ p q xy]
      exact ⟨add_le_add (Finset.sum_le_sum fun i _ ↦ (hcoord_f i).1)
          (Finset.sum_le_sum fun j _ ↦ (hcoord_g j).1),
        add_le_add (Finset.sum_le_sum fun i _ ↦ (hcoord_f i).2)
          (Finset.sum_le_sum fun j _ ↦ (hcoord_g j).2)⟩
    have hγ_Ω : ∀ t ≥ 0, γ t ∈ Ω := fun t ht ↦
      ⟨hmem_dom t ht, hanti_H (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht⟩
    let ψ : ℝ → ℝ := fun t ↦ Real.exp (lam * κ * t) * hccLyapunov G' hf hg θ₀ φ₀ p q (γ t)
    have hψ_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt ψ
          (Real.exp (lam * κ * t) *
            (lam * κ * hccLyapunov G' hf hg θ₀ φ₀ p q (γ t) +
              hccLyapunovFDeriv G' hf hg θ₀ φ₀ p q (γ t)
                (G'.transformedVec hf hg θ₀ φ₀ (γ t))))
          (Set.Ici 0) t := fun t ht ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * κ * s))
          (Real.exp (lam * κ * t) * (lam * κ)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ lam * κ * s) (lam * κ) t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (lam * κ)
        exact hlin.exp
      have hd := hexp.hasDerivWithinAt.mul (hderiv_H t ht)
      refine hd.congr_deriv ?_
      ring
    have hψ_nonpos : ∀ t ∈ Set.Ici (0 : ℝ),
        Real.exp (lam * κ * t) *
          (lam * κ * hccLyapunov G' hf hg θ₀ φ₀ p q (γ t) +
            hccLyapunovFDeriv G' hf hg θ₀ φ₀ p q (γ t)
              (G'.transformedVec hf hg θ₀ φ₀ (γ t))) ≤ 0 :=
      fun t ht ↦ by
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        have h1 : hccLyapunovFDeriv G' hf hg θ₀ φ₀ p q (γ t)
            (G'.transformedVec hf hg θ₀ φ₀ (γ t)) ≤
            -(lam / 2) * (‖(γ t).1 - p‖ ^ 2 + ‖(γ t).2 - q‖ ^ 2) :=
          hccLyapunovFDeriv_regHiddenGame_le G hlam.le hsafe hpq (γ t)
        have h2 := (hsand_Ω (γ t) (hγ_Ω t ht)).2
        have hmul : lam * κ * hccLyapunov G' hf hg θ₀ φ₀ p q (γ t) ≤
            lam * κ * ((‖(γ t).1 - p‖ ^ 2 + ‖(γ t).2 - q‖ ^ 2) / (2 * κ)) :=
          mul_le_mul_of_nonneg_left h2 (mul_pos hlam hκ_pos).le
        have hid : lam * κ * ((‖(γ t).1 - p‖ ^ 2 + ‖(γ t).2 - q‖ ^ 2) / (2 * κ)) =
            (lam / 2) * (‖(γ t).1 - p‖ ^ 2 + ‖(γ t).2 - q‖ ^ 2) := by
          field_simp [hκ_pos.ne']
        linarith
    have hψ_anti : AntitoneOn ψ (Set.Ici (0 : ℝ)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t ↦ Real.exp (lam * κ * t) *
          (lam * κ * hccLyapunov G' hf hg θ₀ φ₀ p q (γ t) +
            hccLyapunovFDeriv G' hf hg θ₀ φ₀ p q (γ t)
              (G'.transformedVec hf hg θ₀ φ₀ (γ t))))
        (convex_Ici (0 : ℝ)) (fun t ht ↦ (hψ_deriv t ht).continuousWithinAt) ?_ ?_
      · intro t ht
        rw [interior_Ici] at ht
        exact (hψ_deriv t ht.le).mono interior_subset
      · intro t ht
        rw [interior_Ici] at ht
        exact hψ_nonpos t ht.le
    refine ⟨max (2 * K * H₀) 1, by positivity, κ, hκ_pos, fun t ht ↦ ?_⟩
    have hψ_le : ψ t ≤ ψ 0 := hψ_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    have hψ0_eq : ψ 0 = H₀ := by
      simp [ψ, H₀]
    rw [hψ0_eq] at hψ_le
    have hH_bound : hccLyapunov G' hf hg θ₀ φ₀ p q (γ t) ≤ H₀ * Real.exp (-lam * κ * t) := by
      have hmul := mul_le_mul_of_nonneg_left hψ_le (Real.exp_pos (-(lam * κ * t))).le
      have hleft : Real.exp (-(lam * κ * t)) * ψ t =
          hccLyapunov G' hf hg θ₀ φ₀ p q (γ t) := by
        dsimp only [ψ]
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hleft, show -(lam * κ * t) = -lam * κ * t by ring, mul_comm] at hmul
      exact hmul
    have hr_bound : outputSqDist G p q (θ t) (φ t) ≤
        2 * K * hccLyapunov G' hf hg θ₀ φ₀ p q (γ t) := by
      have hlb := (hsand_Ω (γ t) (hγ_Ω t ht)).1
      have h2K : 0 < 2 * K := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlb h2K.le
      rw [mul_div_cancel₀ _ h2K.ne'] at hmul
      have hr_eq : outputSqDist G p q (θ t) (φ t) = ‖(γ t).1 - p‖ ^ 2 + ‖(γ t).2 - q‖ ^ 2 := by
        rw [outputSqDist_apply]
        have hf_eq : G'.evalMin (θ t) = G.evalMin (θ t) := by
          ext i; simp [HiddenGame.evalMin_apply, G']
        have hg_eq : G'.evalMax (φ t) = G.evalMax (φ t) := by
          ext j; simp [HiddenGame.evalMax_apply, G']
        simp only [γ, hf_eq, hg_eq]
      linarith
    calc outputSqDist G p q (θ t) (φ t)
        ≤ 2 * K * hccLyapunov G' hf hg θ₀ φ₀ p q (γ t) := hr_bound
      _ ≤ 2 * K * (H₀ * Real.exp (-lam * κ * t)) :=
          mul_le_mul_of_nonneg_left hH_bound (by positivity)
      _ = (2 * K * H₀) * Real.exp (-lam * κ * t) := by ring
      _ ≤ max (2 * K * H₀) 1 * Real.exp (-lam * κ * t) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end RegularizationRate

/-! ### 4. Centered Regularization and Rock–Paper–Scissors (`appendix/RockPaperScissor.tex`) -/

section CenteredAndRPS

variable {N M : ℕ}

/-- Centered quadratically regularized payoff
`L(x, y) + (lam / 2) * ‖x - x₀‖ ^ 2 - (lam / 2) * ‖y - y₀‖ ^ 2`
(`appendix/RockPaperScissor.tex:40`). -/
noncomputable def centeredRegPayoff
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin N)) (y₀ : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) : ℝ :=
  L x y + (lam / 2) * ‖x - x₀‖ ^ 2 - (lam / 2) * ‖y - y₀‖ ^ 2

/-- Defining equality for `centeredRegPayoff`. -/
theorem centeredRegPayoff_def
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin N)) (y₀ : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    centeredRegPayoff L lam x₀ y₀ x y =
      L x y + (lam / 2) * ‖x - x₀‖ ^ 2 - (lam / 2) * ‖y - y₀‖ ^ 2 := by
  unfold centeredRegPayoff
  rfl

/-- Evaluation formula for `centeredRegPayoff`. -/
@[simp, grind =]
theorem centeredRegPayoff_apply
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin N)) (y₀ : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    centeredRegPayoff L lam x₀ y₀ x y =
      L x y + (lam / 2) * ‖x - x₀‖ ^ 2 - (lam / 2) * ‖y - y₀‖ ^ 2 := by
  unfold centeredRegPayoff
  rfl

/-- Regularization centered at `(0, 0)` coincides with `regPayoff`. -/
@[simp, grind =]
theorem centeredRegPayoff_zero_zero
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ) (lam : ℝ) :
    centeredRegPayoff L lam 0 0 = regPayoff L lam := by
  ext x y
  simp [centeredRegPayoff_apply, regPayoff_apply]

/-- Joint `C^n` regularity of `centeredRegPayoff L lam x₀ y₀` when `L` is `C^n`. -/
theorem contDiff_centeredRegPayoff {n : WithTop ℕ∞}
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hL : ContDiff ℝ n (Function.uncurry L))
    (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin N)) (y₀ : EuclideanSpace ℝ (Fin M)) :
    ContDiff ℝ n (Function.uncurry (centeredRegPayoff L lam x₀ y₀)) := by
  have heq : Function.uncurry (centeredRegPayoff L lam x₀ y₀) =
      fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        Function.uncurry L p + (lam / 2) * ‖p.1 - x₀‖ ^ 2 - (lam / 2) * ‖p.2 - y₀‖ ^ 2 := by
    ext ⟨x, y⟩
    simp [centeredRegPayoff_apply]
  rw [heq]
  have h1 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      (lam / 2) * ‖p.1 - x₀‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq (𝕜 := ℝ)).comp (contDiff_fst.sub contDiff_const))
  have h2 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
      (lam / 2) * ‖p.2 - y₀‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq (𝕜 := ℝ)).comp (contDiff_snd.sub contDiff_const))
  exact (hL.add h1).sub h2

/-- For convex-concave `L`, `x ↦ centeredRegPayoff L lam x₀ y₀ x y` is `lam`-strongly convex
on `Set.univ`. -/
theorem strongConvexOn_centeredRegPayoff
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hLCC : IsConvexConcave L) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (y₀ y : EuclideanSpace ℝ (Fin M)) :
    StrongConvexOn Set.univ lam (fun x ↦ centeredRegPayoff L lam x₀ y₀ x y) := by
  have hlin : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin N) ↦
      -lam * ⟪x₀, x⟫_ℝ + ((lam / 2) * ‖x₀‖ ^ 2 - (lam / 2) * ‖y - y₀‖ ^ 2)) := by
    have hinner : IsLinearMap ℝ (fun x : EuclideanSpace ℝ (Fin N) ↦ -lam * ⟪x₀, x⟫_ℝ) := by
      refine ⟨fun x₁ x₂ ↦ ?_, fun c x ↦ ?_⟩
      · rw [inner_add_right]
        ring
      · rw [real_inner_smul_right]
        ring
    exact (hinner.mk'.convexOn convex_univ).add (convexOn_const _ convex_univ)
  have hconv : ConvexOn ℝ Set.univ (fun x ↦
      L x y + (-lam * ⟪x₀, x⟫_ℝ + ((lam / 2) * ‖x₀‖ ^ 2 - (lam / 2) * ‖y - y₀‖ ^ 2))) :=
    ((isConvexConcave_iff.mp hLCC).1 y).add hlin
  have heq : (fun x ↦ centeredRegPayoff L lam x₀ y₀ x y) =
      fun x ↦ (L x y + (-lam * ⟪x₀, x⟫_ℝ + ((lam / 2) * ‖x₀‖ ^ 2 - (lam / 2) * ‖y - y₀‖ ^ 2))) +
        lam / 2 * ‖x‖ ^ 2 := by
    ext x
    rw [centeredRegPayoff_apply, norm_sub_sq_real, real_inner_comm x x₀]
    ring
  rw [heq]
  exact strongConvexOn_add_half_norm_sq hconv

/-- For convex-concave `L`, `y ↦ centeredRegPayoff L lam x₀ y₀ x y` is `lam`-strongly concave
on `Set.univ`. -/
theorem strongConcaveOn_centeredRegPayoff
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hLCC : IsConvexConcave L) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (y₀ : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) :
    StrongConcaveOn Set.univ lam (fun y ↦ centeredRegPayoff L lam x₀ y₀ x y) := by
  have hlin : ConcaveOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin M) ↦
      lam * ⟪y₀, y⟫_ℝ + ((lam / 2) * ‖x - x₀‖ ^ 2 - (lam / 2) * ‖y₀‖ ^ 2)) := by
    have hinner : IsLinearMap ℝ (fun y : EuclideanSpace ℝ (Fin M) ↦ lam * ⟪y₀, y⟫_ℝ) := by
      refine ⟨fun y₁ y₂ ↦ ?_, fun c y ↦ ?_⟩
      · rw [inner_add_right]
        ring
      · rw [real_inner_smul_right]
        ring
    exact (hinner.mk'.concaveOn convex_univ).add (concaveOn_const _ convex_univ)
  have hconc : ConcaveOn ℝ Set.univ (fun y ↦
      L x y + (lam * ⟪y₀, y⟫_ℝ + ((lam / 2) * ‖x - x₀‖ ^ 2 - (lam / 2) * ‖y₀‖ ^ 2))) :=
    ((isConvexConcave_iff.mp hLCC).2 x).add hlin
  have heq : (fun y ↦ centeredRegPayoff L lam x₀ y₀ x y) =
      fun y ↦ (L x y + (lam * ⟪y₀, y⟫_ℝ + ((lam / 2) * ‖x - x₀‖ ^ 2 - (lam / 2) * ‖y₀‖ ^ 2))) -
        lam / 2 * ‖y‖ ^ 2 := by
    ext y
    rw [centeredRegPayoff_apply, norm_sub_sq_real y y₀, real_inner_comm y y₀]
    ring
  rw [heq]
  exact strongConcaveOn_sub_half_norm_sq hconc

/-- For `0 ≤ lam`, `centeredRegPayoff L lam x₀ y₀` is convex-concave whenever `L` is
convex-concave. -/
theorem isConvexConcave_centeredRegPayoff
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hLCC : IsConvexConcave L) {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ : EuclideanSpace ℝ (Fin N)) (y₀ : EuclideanSpace ℝ (Fin M)) :
    IsConvexConcave (centeredRegPayoff L lam x₀ y₀) := by
  refine isConvexConcave_iff.mpr ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · exact (strongConvexOn_centeredRegPayoff hLCC lam x₀ y₀ y).convexOn fun r ↦ by
      exact mul_nonneg (div_nonneg hlam zero_le_two) (sq_nonneg r)
  · exact (strongConcaveOn_centeredRegPayoff hLCC lam x₀ y₀ x).concaveOn fun r ↦ by
      exact mul_nonneg (div_nonneg hlam zero_le_two) (sq_nonneg r)

/-- For `0 < lam`, `centeredRegPayoff L lam x₀ y₀` is strictly convex-concave whenever `L` is
convex-concave. -/
theorem isStrictlyConvexConcave_centeredRegPayoff
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    (hLCC : IsConvexConcave L) {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin N)) (y₀ : EuclideanSpace ℝ (Fin M)) :
    IsStrictlyConvexConcave (centeredRegPayoff L lam x₀ y₀) :=
  isStrictlyConvexConcave_iff.mpr
    ⟨isConvexConcave_centeredRegPayoff hLCC hlam.le x₀ y₀, fun _ y ↦
      Or.inl ((strongConvexOn_centeredRegPayoff hLCC lam x₀ y₀ y).strictConvexOn hlam)⟩

/-- Any von Neumann solution `(x₀, y₀)` of `L` remains a von Neumann solution of
`centeredRegPayoff L lam x₀ y₀` for every `lam ≥ 0`. -/
theorem mem_vonNeumannSolutions_centeredRegPayoff_of_mem
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam)
    {x₀ : EuclideanSpace ℝ (Fin N)} {y₀ : EuclideanSpace ℝ (Fin M)}
    (hxy₀ : (x₀, y₀) ∈ vonNeumannSolutions L) :
    (x₀, y₀) ∈ vonNeumannSolutions (centeredRegPayoff L lam x₀ y₀) := by
  intro x y
  obtain ⟨h1, h2⟩ := (mem_vonNeumannSolutions_iff.mp hxy₀) x y
  simp only [centeredRegPayoff_apply, sub_self, norm_zero, sq, mul_zero, add_zero, sub_zero]
  have hlam2 : 0 ≤ lam / 2 := div_nonneg hlam zero_le_two
  exact ⟨by nlinarith [mul_nonneg hlam2 (sq_nonneg ‖y - y₀‖)],
    by nlinarith [mul_nonneg hlam2 (sq_nonneg ‖x - x₀‖)]⟩

/-- Centered regularized hidden convex-concave game replacing `G.L` with
`centeredRegPayoff G.L lam x₀ y₀`. -/
@[expose] noncomputable def centeredRegHiddenGame {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁) (lam : ℝ) (hlam : 0 ≤ lam)
    (x₀ : EuclideanSpace ℝ (Fin N)) (y₀ : EuclideanSpace ℝ (Fin M)) :
    HiddenGame N M n₁ m₁ where
  f := G.f
  g := G.g
  L := centeredRegPayoff G.L lam x₀ y₀
  fContDiff := G.fContDiff
  gContDiff := G.gContDiff
  LContDiff := contDiff_centeredRegPayoff G.LContDiff lam x₀ y₀
  LConvexConcave := isConvexConcave_centeredRegPayoff G.LConvexConcave hlam x₀ y₀

@[simp, grind =]
theorem centeredRegHiddenGame_f {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁) (lam : ℝ) (hlam : 0 ≤ lam)
    (x₀ : EuclideanSpace ℝ (Fin N)) (y₀ : EuclideanSpace ℝ (Fin M)) :
    (centeredRegHiddenGame G lam hlam x₀ y₀).f = G.f :=
  rfl

@[simp, grind =]
theorem centeredRegHiddenGame_g {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁) (lam : ℝ) (hlam : 0 ≤ lam)
    (x₀ : EuclideanSpace ℝ (Fin N)) (y₀ : EuclideanSpace ℝ (Fin M)) :
    (centeredRegHiddenGame G lam hlam x₀ y₀).g = G.g :=
  rfl

@[simp, grind =]
theorem centeredRegHiddenGame_L {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁) (lam : ℝ) (hlam : 0 ≤ lam)
    (x₀ : EuclideanSpace ℝ (Fin N)) (y₀ : EuclideanSpace ℝ (Fin M)) :
    (centeredRegHiddenGame G lam hlam x₀ y₀).L = centeredRegPayoff G.L lam x₀ y₀ :=
  rfl

private lemma gradient_comp_add_const {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F)
    (c x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun u ↦ F (u + c)) x = gradient F (x + c) := by
  have hd : HasFDerivAt F (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (gradient F (x + c))) (x + c) :=
    hasGradientAt_iff_hasFDerivAt.mp ((hF.differentiable (by decide) (x + c)).hasGradientAt)
  have ht : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ u + c)
      (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id _).add_const c
  have hcomp : HasGradientAt (fun u ↦ F (u + c)) (gradient F (x + c)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := hd.comp x ht
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1
  exact hcomp.gradient

/-- **Centered Regularization Exponential Convergence Rate**: when regularized around a saddle
point `(p, q) ∈ vonNeumannSolutions G.L`, safe GDA trajectories of `centeredRegHiddenGame`
converge exponentially to the unmodified equilibrium `(p, q)` via reduction to
`th_regularization_rate` on the shifted payoff `L_shift u v := G.L (u + p) (v + q)`. -/
theorem th_centered_regularization_rate {n₁ : Fin N → ℕ} {m₁ : Fin M → ℕ}
    (G : HiddenGame N M n₁ m₁)
    {hf : ∀ i, HasCompleteGradFlow (G.f i)} {hg : ∀ j, HasCompleteGradFlow (G.g j)}
    {lam : ℝ} (hlam : 0 < lam)
    {θ₀ : MinParam n₁} {φ₀ : MaxParam m₁}
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hpq : (p, q) ∈ vonNeumannSolutions G.L)
    (hsafe : IsSafeInit (centeredRegHiddenGame G lam hlam.le p q) hf hg θ₀ φ₀ p q)
    {θ : ℝ → MinParam n₁} {φ : ℝ → MaxParam m₁}
    (hsol : ODE.IsGlobalForwardODESol (centeredRegHiddenGame G lam hlam.le p q).gdaVec Set.univ
      (θ₀, φ₀) (fun t ↦ (θ t, φ t))) :
    ∃ c₀ > 0, ∃ c₁ > 0, ∀ t ≥ 0,
      outputSqDist G p q (θ t) (φ t) ≤ c₀ * Real.exp (-lam * c₁ * t) := by
  let L_shift : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ :=
    fun u v ↦ G.L (u + p) (v + q)
  have hLC_shift : ContDiff ℝ 2 (Function.uncurry L_shift) :=
    G.LContDiff.comp ((contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const))
  have hLCC_shift : IsConvexConcave L_shift := by
    refine isConvexConcave_iff.mpr ⟨fun v ↦ ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩,
      fun u ↦ ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩⟩
    · have hadd : (a • u₁ + b • u₂) + p = a • (u₁ + p) + b • (u₂ + p) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      simpa only [L_shift, hadd] using ((isConvexConcave_iff.mp G.LConvexConcave).1 (v + q)).2
        (mem_univ (u₁ + p)) (mem_univ (u₂ + p)) ha hb hab
    · have hadd : (a • v₁ + b • v₂) + q = a • (v₁ + q) + b • (v₂ + q) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      simpa only [L_shift, hadd] using ((isConvexConcave_iff.mp G.LConvexConcave).2 (u + p)).2
        (mem_univ (v₁ + q)) (mem_univ (v₂ + q)) ha hb hab
  let G_shift : HiddenGame N M n₁ m₁ := {
    f := fun i x ↦ G.f i x - p i
    g := fun j y ↦ G.g j y - q j
    L := L_shift
    fContDiff := fun i ↦ (G.fContDiff i).sub contDiff_const
    gContDiff := fun j ↦ (G.gContDiff j).sub contDiff_const
    LContDiff := hLC_shift
    LConvexConcave := hLCC_shift
  }
  have hgrad_f : ∀ i x, gradient (G_shift.f i) x = gradient (G.f i) x := fun i x ↦
    (hasGradientAt_iff_hasFDerivAt.mpr ((hasGradientAt_iff_hasFDerivAt.mp
      ((G.fContDiff i).differentiable (by decide) x).hasGradientAt).sub_const (p i))).gradient
  have hgrad_g : ∀ j y, gradient (G_shift.g j) y = gradient (G.g j) y := fun j y ↦
    (hasGradientAt_iff_hasFDerivAt.mpr ((hasGradientAt_iff_hasFDerivAt.mp
      ((G.gContDiff j).differentiable (by decide) y).hasGradientAt).sub_const (q j))).gradient
  have hf_shift : ∀ i, HasCompleteGradFlow (G_shift.f i) := fun i x₀ ↦ by
    obtain ⟨γ, hγ0, hγ⟩ := hf i x₀
    exact ⟨γ, hγ0, fun t ↦ by simpa only [hgrad_f i] using hγ t⟩
  have hg_shift : ∀ j, HasCompleteGradFlow (G_shift.g j) := fun j y₀ ↦ by
    obtain ⟨γ, hγ0, hγ⟩ := hg j y₀
    exact ⟨γ, hγ0, fun t ↦ by simpa only [hgrad_g j] using hγ t⟩
  have h0_vn : ((0 : EuclideanSpace ℝ (Fin N)), (0 : EuclideanSpace ℝ (Fin M))) ∈
      vonNeumannSolutions (regPayoff G_shift.L lam) := by
    intro u v
    obtain ⟨h1, h2⟩ := (mem_vonNeumannSolutions_iff.mp hpq) (u + p) (v + q)
    simp only [regPayoff_apply, G_shift, L_shift, zero_add, norm_zero, sq, mul_zero, add_zero,
      sub_zero] at h1 h2 ⊢
    have hlam2 : 0 ≤ lam / 2 := div_nonneg hlam.le zero_le_two
    exact ⟨by nlinarith [mul_nonneg hlam2 (sq_nonneg ‖v‖)],
      by nlinarith [mul_nonneg hlam2 (sq_nonneg ‖u‖)]⟩
  have hsafe_shift :
      IsSafeInit (regHiddenGame G_shift lam hlam.le) hf_shift hg_shift θ₀ φ₀ 0 0 := by
    obtain ⟨hne_f, hne_g, hp_r, hq_r⟩ := isSafeInit_iff.mp hsafe
    refine isSafeInit_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hne' : gradient (G.f i) (θ₀ i) ≠ 0 := hne_f i
      change gradient (G_shift.f i) (θ₀ i) ≠ 0
      rwa [hgrad_f]
    · have hne' : gradient (G.g j) (φ₀ j) ≠ 0 := hne_g j
      change gradient (G_shift.g j) (φ₀ j) ≠ 0
      rwa [hgrad_g]
    · obtain ⟨t, ht⟩ := hp_r i
      have ht' : G.f i (gradFlow (G.f i) (hf i) (θ₀ i) t) = p i := ht
      have heq_flow : gradFlow (G_shift.f i) (hf_shift i) (θ₀ i) t =
          gradFlow (G.f i) (hf i) (θ₀ i) t :=
        gradFlow_eq_of_hasDerivAt (G.fContDiff i) (hf i) (gradFlow_zero _ _ _)
          (fun s ↦ by simpa only [hgrad_f] using hasDerivAt_gradFlow _ (hf_shift i) (θ₀ i) s) t
      refine ⟨t, ?_⟩
      change G.f i (gradFlow (G_shift.f i) (hf_shift i) (θ₀ i) t) - p i = 0
      rw [heq_flow, ht', sub_self]
    · obtain ⟨t, ht⟩ := hq_r j
      have ht' : G.g j (gradFlow (G.g j) (hg j) (φ₀ j) t) = q j := ht
      have heq_flow : gradFlow (G_shift.g j) (hg_shift j) (φ₀ j) t =
          gradFlow (G.g j) (hg j) (φ₀ j) t :=
        gradFlow_eq_of_hasDerivAt (G.gContDiff j) (hg j) (gradFlow_zero _ _ _)
          (fun s ↦ by simpa only [hgrad_g] using hasDerivAt_gradFlow _ (hg_shift j) (φ₀ j) s) t
      refine ⟨t, ?_⟩
      change G.g j (gradFlow (G_shift.g j) (hg_shift j) (φ₀ j) t) - q j = 0
      rw [heq_flow, ht', sub_self]
  have hvec_eq : ∀ θ₁ φ₁,
      (regHiddenGame G_shift lam hlam.le).gdaVec (θ₁, φ₁) =
        (centeredRegHiddenGame G lam hlam.le p q).gdaVec (θ₁, φ₁) := by
    intro θ₁ φ₁
    have hev_f : (regHiddenGame G_shift lam hlam.le).evalMin θ₁ = G.evalMin θ₁ - p := by
      ext i; simp [HiddenGame.evalMin_apply, G_shift]
    have hev_g : (regHiddenGame G_shift lam hlam.le).evalMax φ₁ = G.evalMax φ₁ - q := by
      ext j; simp [HiddenGame.evalMax_apply, G_shift]
    have hev_fc : (centeredRegHiddenGame G lam hlam.le p q).evalMin θ₁ = G.evalMin θ₁ := by
      ext i; simp [HiddenGame.evalMin_apply]
    have hev_gc : (centeredRegHiddenGame G lam hlam.le p q).evalMax φ₁ = G.evalMax φ₁ := by
      ext j; simp [HiddenGame.evalMax_apply]
    have hL_shift_eq : ∀ u v,
        regPayoff G_shift.L lam u v = centeredRegPayoff G.L lam p q (u + p) (v + q) :=
      fun u v ↦ by simp [regPayoff_apply, centeredRegPayoff_apply, G_shift, L_shift]
    have hLC_cent : ContDiff ℝ 2 (Function.uncurry (centeredRegPayoff G.L lam p q)) :=
      contDiff_centeredRegPayoff G.LContDiff lam p q
    have hpart_min : ∀ i,
        partialMin (regPayoff G_shift.L lam) (G.evalMin θ₁ - p) (G.evalMax φ₁ - q) i =
          partialMin (centeredRegPayoff G.L lam p q) (G.evalMin θ₁) (G.evalMax φ₁) i := by
      intro i
      rw [partialMin_apply, partialMin_apply]
      have hFun : (fun u ↦ regPayoff G_shift.L lam u (G.evalMax φ₁ - q)) =
          fun u ↦ centeredRegPayoff G.L lam p q (u + p) (G.evalMax φ₁) := by
        ext u; rw [hL_shift_eq, sub_add_cancel]
      have hC_sub : ContDiff ℝ 2 (fun x ↦ centeredRegPayoff G.L lam p q x (G.evalMax φ₁)) :=
        hLC_cent.comp (contDiff_id.prodMk contDiff_const)
      rw [hFun, gradient_comp_add_const hC_sub p (G.evalMin θ₁ - p), sub_add_cancel]
    have hpart_max : ∀ j,
        partialMax (regPayoff G_shift.L lam) (G.evalMin θ₁ - p) (G.evalMax φ₁ - q) j =
          partialMax (centeredRegPayoff G.L lam p q) (G.evalMin θ₁) (G.evalMax φ₁) j := by
      intro j
      rw [partialMax_apply, partialMax_apply]
      have hFun : (fun v ↦ regPayoff G_shift.L lam (G.evalMin θ₁ - p) v) =
          fun v ↦ centeredRegPayoff G.L lam p q (G.evalMin θ₁) (v + q) := by
        ext v; rw [hL_shift_eq, sub_add_cancel]
      have hC_sub : ContDiff ℝ 2 (fun y ↦ centeredRegPayoff G.L lam p q (G.evalMin θ₁) y) :=
        hLC_cent.comp (contDiff_const.prodMk contDiff_id)
      rw [hFun, gradient_comp_add_const hC_sub q (G.evalMax φ₁ - q), sub_add_cancel]
    rw [HiddenGame.gdaVec_apply, HiddenGame.gdaVec_apply]
    refine Prod.ext ?_ ?_
    · ext i
      simp only [HiddenGame.gdaMinVec_apply, regHiddenGame_f, regHiddenGame_L,
        centeredRegHiddenGame_f, centeredRegHiddenGame_L, hev_f, hev_g, hev_fc, hev_gc,
        hpart_min, hgrad_f]
    · ext j
      simp only [HiddenGame.gdaMaxVec_apply, regHiddenGame_g, regHiddenGame_L,
        centeredRegHiddenGame_g, centeredRegHiddenGame_L, hev_f, hev_g, hev_fc, hev_gc,
        hpart_max, hgrad_g]
  have hsol_shift : ODE.IsGlobalForwardODESol (regHiddenGame G_shift lam hlam.le).gdaVec
      Set.univ (θ₀, φ₀) (fun t ↦ (θ t, φ t)) :=
    ⟨hsol.apply_zero, hsol.2.1, fun t ht ↦ by
      rw [hvec_eq (θ t) (φ t)]
      exact hsol.hasDerivWithinAt ht⟩
  obtain ⟨c₀, hc₀, c₁, hc₁, hrate⟩ :=
    th_regularization_rate G_shift (hf := hf_shift) (hg := hg_shift) hlam h0_vn hsafe_shift
      hsol_shift
  refine ⟨c₀, hc₀, c₁, hc₁, fun t ht ↦ ?_⟩
  have hdist_eq : outputSqDist G p q (θ t) (φ t) = outputSqDist G_shift 0 0 (θ t) (φ t) := by
    rw [outputSqDist_eq_sum, outputSqDist_eq_sum]
    simp [G_shift]
  rw [hdist_eq]
  exact hrate t ht

/-- **Rock–Paper–Scissors Centered Regularization (`appendix/RockPaperScissor.tex:40`)**:
note that `rpsMatrix *ᵥ (1, 1, 1) = 0`, so `bilinearPayoff rpsMatrix` has a singular Hessian at
`(barycenterVec, barycenterVec)` and `th_regularization_main` does not apply directly; centering
quadratic regularization at `(barycenterVec, barycenterVec)` keeps `(barycenterVec, barycenterVec)`
as the unique equilibrium for all `lam > 0`, makes every initialization `(θ₀, φ₀)` safe in the
sigmoid hidden game, and gives global exponential convergence of `outputSqDist` to
`(barycenterVec, barycenterVec)` at rate `c₀ * Real.exp (-lam * c₁ * t)`. -/
theorem rps_centered_regularization_rate
    {lam : ℝ} (hlam : 0 < lam)
    (θ₀ : MinParam (fun _ : Fin 3 ↦ 1)) (φ₀ : MaxParam (fun _ : Fin 3 ↦ 1)) :
    let G_rps := sigmoidHiddenGame (bilinearPayoff rpsMatrix)
      (contDiff_bilinearPayoff rpsMatrix) (isConvexConcave_bilinearPayoff rpsMatrix)
    let G_reg := centeredRegHiddenGame G_rps lam hlam.le barycenterVec barycenterVec
    (barycenterVec, barycenterVec) ∈
        vonNeumannSolutions (centeredRegPayoff (bilinearPayoff rpsMatrix) lam
          barycenterVec barycenterVec) ∧
    (∃ η : ℝ → MinParam (fun _ : Fin 3 ↦ 1) × MaxParam (fun _ : Fin 3 ↦ 1),
      ODE.IsGlobalForwardODESol G_reg.gdaVec Set.univ (θ₀, φ₀) η ∧
      (∀ ζ : ℝ → MinParam (fun _ : Fin 3 ↦ 1) × MaxParam (fun _ : Fin 3 ↦ 1),
        ODE.IsGlobalForwardODESol G_reg.gdaVec Set.univ (θ₀, φ₀) ζ →
        Set.EqOn ζ η (Set.Ici 0)) ∧
      ∃ c₀ > 0, ∃ c₁ > 0, ∀ t ≥ 0,
        outputSqDist G_rps barycenterVec barycenterVec (η t).1 (η t).2 ≤
          c₀ * Real.exp (-lam * c₁ * t)) := by
  intro G_rps G_reg
  have hvn : (barycenterVec, barycenterVec) ∈
      vonNeumannSolutions (centeredRegPayoff (bilinearPayoff rpsMatrix) lam
        barycenterVec barycenterVec) :=
    mem_vonNeumannSolutions_centeredRegPayoff_of_mem hlam.le
      barycenterVec_mem_vonNeumannSolutions_rps
  have hsafe : IsSafeInit G_reg (fun _ ↦ hasCompleteGradFlow_sigmoidCoord)
      (fun _ ↦ hasCompleteGradFlow_sigmoidCoord) θ₀ φ₀ barycenterVec barycenterVec := by
    refine isSafeInit_iff.mpr ⟨fun i ↦ gradient_sigmoidCoord_ne_zero (θ₀ i),
      fun j ↦ gradient_sigmoidCoord_ne_zero (φ₀ j), fun i ↦ ?_, fun j ↦ ?_⟩
    · change barycenterVec i ∈ gradFlowRange sigmoidCoord hasCompleteGradFlow_sigmoidCoord (θ₀ i)
      rw [gradFlowRange_sigmoidCoord, barycenterVec_apply]
      norm_num
    · change barycenterVec j ∈ gradFlowRange sigmoidCoord hasCompleteGradFlow_sigmoidCoord (φ₀ j)
      rw [gradFlowRange_sigmoidCoord, barycenterVec_apply]
      norm_num
  obtain ⟨η, hη, huniq⟩ := existsUnique_globalForwardODESol_gdaVec G_reg hsafe hvn
  have hη' : ODE.IsGlobalForwardODESol G_reg.gdaVec Set.univ (θ₀, φ₀)
      (fun t ↦ ((η t).1, (η t).2)) := hη
  obtain ⟨c₀, hc₀, c₁, hc₁, hrate⟩ :=
    th_centered_regularization_rate G_rps
      (hf := fun _ ↦ hasCompleteGradFlow_sigmoidCoord)
      (hg := fun _ ↦ hasCompleteGradFlow_sigmoidCoord)
      hlam barycenterVec_mem_vonNeumannSolutions_rps hsafe hη'
  exact ⟨hvn, η, hη, huniq, c₀, hc₀, c₁, hc₁, hrate⟩

end CenteredAndRPS

end Papers.arxiv_2101_05248
