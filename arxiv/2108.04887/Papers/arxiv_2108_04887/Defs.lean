module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Fefferman, "Invariant Curves for
   Degenerate Hyperbolic Maps of the Plane", arXiv:2108.04887, https://arxiv.org/abs/2108.04887.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Hadamard
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Degenerate Hyperbolic Planar Maps: Definitions and Normal Form

Basic definitions for degenerate hyperbolic planar maps of the form (2) and the high-order
normal form (3)–(4) / (11)–(13) from Charles Fefferman, *Invariant Curves for Degenerate
Hyperbolic Maps of the Plane* (`arXiv:2108.04887`).

## Main declarations

- `Papers.arxiv_2108_04887.IsDegenerateHyperbolic`: smooth planar maps
  `Φ : ℝ × ℝ → ℝ × ℝ` on an open neighborhood `U` of `(0, 0)` of the form
  `X = x + x ^ 2 + μ * x * y + O(‖(x, y)‖ ^ 3)`,
  `Y = -y + λ * x * y + O(‖(x, y)‖ ^ 3)` with `λ > 0`.
- `Papers.arxiv_2108_04887.IsNormalForm`: smooth planar maps on an open neighborhood `U` of
  `(0, 0)` in the normal form
  `X = x + x ^ 2 + x ^ 3 * θA(x, y) + y * θB(x, y)`,
  `Y = -y * (1 - λ * x + y * θC(x, y) + x ^ 2 * θD(x, y)) + x ^ N * θE(x, y)`
  with smooth `θA, θB, θC, θD, θE` and `λ > 0`.
- `Papers.arxiv_2108_04887.isNormalForm_three_of_isDegenerateHyperbolic`: every map of the form
  (2) has normal form of order `N = 3` (via third-order Hadamard–Taylor factorization).
- `Papers.arxiv_2108_04887.normalForm_step`: single polynomial shear `(x, y) ↦ (x, y + γ * x ^ N)`
  raising the normal form order from `N` to `N + 1` for `N ≥ 3`.
- `Papers.arxiv_2108_04887.exists_poly_conjugacy_normalForm`: iterated polynomial shear conjugacy
  bringing any map of the form (2) into normal form of arbitrary order `N ≥ 3` via a polynomial
  `P : ℝ → ℝ` with `P(x) = O(x ^ 3)`.
- `Papers.arxiv_2108_04887.graphOn`: the graph `{(x, F(x)) : x ∈ [0, δ]}` of a function on
  `[0, δ]`.

## Source correspondence

Corresponds to `main1.tex`:
- Section 1, equation `(2)` (``): `IsDegenerateHyperbolic`.
- Section 2.1, equations `\eqref{eqn:I11}`–`\eqref{eqn:I13}`, `\eqref{eqn:Yt}`, `\eqref{eqn:Xc}`:
  `IsNormalForm`, `isNormalForm_three_of_isDegenerateHyperbolic`, `normalForm_step`,
  `exists_poly_conjugacy_normalForm`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology Asymptotics
open scoped ContDiff

namespace Papers.arxiv_2108_04887

/-- A planar map `Φ : ℝ × ℝ → ℝ × ℝ` is a **degenerate hyperbolic map** on `U` with parameters
`μ : ℝ` and `lam > 0` if `U` is an open neighborhood of `(0, 0)`, `Φ` is `C^∞` on `U`, and near
`(0, 0)` its components satisfy
`Φ(x, y).1 = x + x ^ 2 + μ * x * y + O(‖(x, y)‖ ^ 3)` and
`Φ(x, y).2 = -y + lam * x * y + O(‖(x, y)‖ ^ 3)`. -/
def IsDegenerateHyperbolic (Φ : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) (μ lam : ℝ) : Prop :=
  IsOpen U ∧ (0, 0) ∈ U ∧ ContDiffOn ℝ ∞ Φ U ∧ 0 < lam ∧
    (fun p : ℝ × ℝ ↦ (Φ p).1 - (p.1 + p.1 ^ 2 + μ * p.1 * p.2)) =O[𝓝 (0, 0)]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) ∧
    (fun p : ℝ × ℝ ↦ (Φ p).2 - (-p.2 + lam * p.1 * p.2)) =O[𝓝 (0, 0)]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3)

theorem isDegenerateHyperbolic_def (Φ : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) (μ lam : ℝ) :
    IsDegenerateHyperbolic Φ U μ lam ↔
      IsOpen U ∧ (0, 0) ∈ U ∧ ContDiffOn ℝ ∞ Φ U ∧ 0 < lam ∧
        (fun p : ℝ × ℝ ↦ (Φ p).1 - (p.1 + p.1 ^ 2 + μ * p.1 * p.2)) =O[𝓝 (0, 0)]
          (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) ∧
        (fun p : ℝ × ℝ ↦ (Φ p).2 - (-p.2 + lam * p.1 * p.2)) =O[𝓝 (0, 0)]
          (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) :=
  Iff.rfl

/-- A planar map `Φ : ℝ × ℝ → ℝ × ℝ` is in **normal form of order `N`** on `U` with parameter
`lam > 0` if `U` is an open neighborhood of `(0, 0)` and there exist `C^∞` functions
`θA, θB, θC, θD, θE : ℝ × ℝ → ℝ` on `U` such that for all `(x, y) ∈ U`,
`Φ(x, y).1 = x + x ^ 2 + x ^ 3 * θA(x, y) + y * θB(x, y)` and
`Φ(x, y).2 = -y * (1 - lam * x + y * θC(x, y) + x ^ 2 * θD(x, y)) + x ^ N * θE(x, y)`. -/
def IsNormalForm (Φ : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) (lam : ℝ) (N : ℕ) : Prop :=
  IsOpen U ∧ (0, 0) ∈ U ∧ 0 < lam ∧
    ∃ θA θB θC θD θE : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ θA U ∧ ContDiffOn ℝ ∞ θB U ∧ ContDiffOn ℝ ∞ θC U ∧
      ContDiffOn ℝ ∞ θD U ∧ ContDiffOn ℝ ∞ θE U ∧
      ∀ p ∈ U,
        (Φ p).1 = p.1 + p.1 ^ 2 + p.1 ^ 3 * θA p + p.2 * θB p ∧
        (Φ p).2 = -p.2 * (1 - lam * p.1 + p.2 * θC p + p.1 ^ 2 * θD p) + p.1 ^ N * θE p

theorem isNormalForm_def (Φ : ℝ × ℝ → ℝ × ℝ) (U : Set (ℝ × ℝ)) (lam : ℝ) (N : ℕ) :
    IsNormalForm Φ U lam N ↔
      IsOpen U ∧ (0, 0) ∈ U ∧ 0 < lam ∧
        ∃ θA θB θC θD θE : ℝ × ℝ → ℝ,
          ContDiffOn ℝ ∞ θA U ∧ ContDiffOn ℝ ∞ θB U ∧ ContDiffOn ℝ ∞ θC U ∧
          ContDiffOn ℝ ∞ θD U ∧ ContDiffOn ℝ ∞ θE U ∧
          ∀ p ∈ U,
            (Φ p).1 = p.1 + p.1 ^ 2 + p.1 ^ 3 * θA p + p.2 * θB p ∧
            (Φ p).2 = -p.2 * (1 - lam * p.1 + p.2 * θC p + p.1 ^ 2 * θD p) + p.1 ^ N * θE p :=
  Iff.rfl

/-- Smoothness of a map in normal form on `U`. -/
theorem IsNormalForm.contDiffOn {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {lam : ℝ} {N : ℕ}
    (hΦ : IsNormalForm Φ U lam N) : ContDiffOn ℝ ∞ Φ U := by
  obtain ⟨_, _, _, θA, θB, θC, θD, θE, hA, hB, hC, hD, hE, hEq⟩ := hΦ
  have hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.1) U := contDiff_fst.contDiffOn
  have hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) U := contDiff_snd.contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
      p.1 + p.1 ^ 2 + p.1 ^ 3 * θA p + p.2 * θB p) U :=
    (((hx.add (hx.pow 2)).add ((hx.pow 3).mul hA)).add (hy.mul hB))
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
      -p.2 * (1 - lam * p.1 + p.2 * θC p + p.1 ^ 2 * θD p) + p.1 ^ N * θE p) U :=
    ((hy.neg.mul (((contDiffOn_const.sub (contDiffOn_const.mul hx)).add (hy.mul hC)).add
      ((hx.pow 2).mul hD))).add ((hx.pow N).mul hE))
  refine (h1.prodMk h2).congr fun p hp ↦ ?_
  ext
  · exact (hEq p hp).1
  · exact (hEq p hp).2

/-- A map in normal form fixes the origin `(0, 0)` when `N ≥ 1`. -/
theorem IsNormalForm.map_zero {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {lam : ℝ} {N : ℕ}
    (hΦ : IsNormalForm Φ U lam N) (hN : 1 ≤ N) : Φ (0, 0) = (0, 0) := by
  obtain ⟨_, h0, _, θA, θB, θC, θD, θE, _, _, _, _, _, hEq⟩ := hΦ
  have ⟨h1, h2⟩ := hEq (0, 0) h0
  ext
  · simpa using h1
  · simp [h2, zero_pow (by omega : N ≠ 0)]

/-- Restricting a normal form to a smaller open neighborhood of `(0, 0)`. -/
theorem IsNormalForm.mono {Φ : ℝ × ℝ → ℝ × ℝ} {U V : Set (ℝ × ℝ)} {lam : ℝ} {N : ℕ}
    (hΦ : IsNormalForm Φ U lam N) (hV : IsOpen V) (h0 : (0, 0) ∈ V) (hVU : V ⊆ U) :
    IsNormalForm Φ V lam N := by
  obtain ⟨_, _, hlam, θA, θB, θC, θD, θE, hA, hB, hC, hD, hE, hEq⟩ := hΦ
  exact ⟨hV, h0, hlam, θA, θB, θC, θD, θE, hA.mono hVU, hB.mono hVU, hC.mono hVU,
    hD.mono hVU, hE.mono hVU, fun p hp ↦ hEq p (hVU hp)⟩

/-- Restricting a degenerate hyperbolic map to a smaller open neighborhood of `(0, 0)`. -/
theorem IsDegenerateHyperbolic.mono {Φ : ℝ × ℝ → ℝ × ℝ} {U V : Set (ℝ × ℝ)} {μ lam : ℝ}
    (hΦ : IsDegenerateHyperbolic Φ U μ lam) (hV : IsOpen V) (h0 : (0, 0) ∈ V) (hVU : V ⊆ U) :
    IsDegenerateHyperbolic Φ V μ lam :=
  ⟨hV, h0, hΦ.2.2.1.mono hVU, hΦ.2.2.2⟩

/-- A degenerate hyperbolic map fixes the origin `(0, 0)`. -/
theorem IsDegenerateHyperbolic.map_zero {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {μ lam : ℝ}
    (hΦ : IsDegenerateHyperbolic Φ U μ lam) : Φ (0, 0) = (0, 0) := by
  obtain ⟨_, _, _, _, hO1, hO2⟩ := hΦ
  have h1 : (Φ (0, 0)).1 = 0 := by
    obtain ⟨C, hC⟩ := hO1.bound
    simpa using hC.self_of_nhds
  have h2 : (Φ (0, 0)).2 = 0 := by
    obtain ⟨C, hC⟩ := hO2.bound
    simpa using hC.self_of_nhds
  exact Prod.ext h1 h2

/-- The graph `{(x, F x) | x ∈ [0, δ]}` of a function `F : ℝ → ℝ` on `[0, δ]`. -/
def graphOn (F : ℝ → ℝ) (δ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 δ ∧ p.2 = F p.1}

@[simp]
theorem mem_graphOn_iff {F : ℝ → ℝ} {δ : ℝ} {p : ℝ × ℝ} :
    p ∈ graphOn F δ ↔ p.1 ∈ Icc 0 δ ∧ p.2 = F p.1 :=
  Iff.rfl

/-- Concrete model map `(x, y) ↦ (x + x ^ 2 + μ * x * y, -y + lam * x * y)` providing an
intended-domain witness for `IsDegenerateHyperbolic` for any `μ : ℝ` and `lam > 0`. -/
def modelMap (μ lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.1 ^ 2 + μ * p.1 * p.2, -p.2 + lam * p.1 * p.2)

/-- The quadratic model map `modelMap μ lam` satisfies `IsDegenerateHyperbolic` on `Set.univ`
for every `μ : ℝ` and `lam > 0`. -/
theorem isDegenerateHyperbolic_modelMap (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsDegenerateHyperbolic (modelMap μ lam) univ μ lam := by
  refine ⟨isOpen_univ, mem_univ _, ?_, hlam, ?_, ?_⟩
  · have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
    have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
    exact (((hx.add (hx.pow 2)).add ((contDiff_const.mul hx).mul hy)).prodMk
      (hy.neg.add ((contDiff_const.mul hx).mul hy))).contDiffOn
  · simpa [modelMap] using (isBigO_zero (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) (𝓝 ((0 : ℝ), (0 : ℝ))))
  · simpa [modelMap] using (isBigO_zero (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) (𝓝 ((0 : ℝ), (0 : ℝ))))

/-! ### Hadamard factorization on convex balls around `(0, 0)` -/

section HadamardLocal

open scoped unitInterval

/-- Smooth radial segment average on an open ball `Metric.ball 0 r` around `0` in `ℝ × ℝ`.
If `g` is `C^∞` on `Metric.ball 0 r` and `w` is continuous on `[0, 1]`, then
`p ↦ ∫ t in 0..1, w t • g (t • p)` is `C^∞` on `Metric.ball 0 r`. -/
private lemma contDiffOn_radialIntegral {r : ℝ} {w : ℝ → ℝ}
    (hw : Continuous w) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × ℝ → F} (hg : ContDiffOn ℝ ∞ g (Metric.ball (0 : ℝ × ℝ) r)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, w t • g (t • p))
      (Metric.ball (0 : ℝ × ℝ) r) := by
  intro p hp
  have hp_lt : ‖p‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have hwi : MeasureTheory.IntegrableOn w (Icc (0 : ℝ) 1) :=
    hw.continuousOn.integrableOn_Icc
  obtain ⟨r₁, hpr₁, hr₁r⟩ := exists_between hp_lt
  have hr₁_pos : 0 < r₁ := (norm_nonneg p).trans_lt hpr₁
  have hcont : ContDiffOn ℝ ∞ (fun p' : ℝ × ℝ ↦
      ∫ t : I, w (t : ℝ) • g ((t : ℝ) • p')) (Metric.ball (0 : ℝ × ℝ) r₁) := by
    refine TauCeti.contDiffOn_integral_smul_of_contDiffOn
      (μ := (MeasureTheory.volume : MeasureTheory.Measure I))
      (P := ℝ)
      (F := fun q : (ℝ × ℝ) × ℝ ↦ g (q.2 • q.1))
      (W := Metric.ball (0 : ℝ × ℝ) r₁ ×ˢ Metric.ball (0 : ℝ) (r / r₁))
      ((MeasureTheory.integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hwi)
      continuous_subtype_val
      (Metric.isOpen_ball.prod Metric.isOpen_ball) ?_ ?_
    · refine hg.comp (contDiff_snd.smul contDiff_fst).contDiffOn ?_
      rintro ⟨q1, q2⟩ ⟨hq1, hq2⟩
      rw [Metric.mem_ball, dist_zero_right] at hq1 ⊢
      rw [norm_smul, Real.norm_eq_abs]
      have hq2_lt : |q2| < r / r₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq2
        exact hq2
      calc |q2| * ‖q1‖ ≤ |q2| * r₁ := mul_le_mul_of_nonneg_left hq1.le (abs_nonneg _)
        _ < (r / r₁) * r₁ := mul_lt_mul_of_pos_right hq2_lt hr₁_pos
        _ = r := div_mul_cancel₀ r hr₁_pos.ne'
    · intro x hx t
      refine ⟨hx, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
      exact t.2.2.trans_lt ((one_lt_div hr₁_pos).mpr hr₁r)
  have heq : EqOn (fun p' : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, w t • g (t • p'))
      (fun p' : ℝ × ℝ ↦ ∫ t : I, w (t : ℝ) • g ((t : ℝ) • p'))
      (Metric.ball (0 : ℝ × ℝ) r₁) := by
    intro p' _
    exact TauCeti.intervalIntegral_eq_integral_unitInterval (f := fun t : ℝ ↦ w t • g (t • p'))
  exact ((hcont.congr heq).contDiffAt (Metric.isOpen_ball.mem_nhds
    (by simpa [Metric.mem_ball, dist_zero_right] using hpr₁))).contDiffWithinAt

/-- Local first-order Hadamard factorization on an open ball around `(0, 0)` in `ℝ × ℝ`:
if `g : ℝ × ℝ → ℝ` is `C^∞` on `Metric.ball 0 r` (`r > 0`) with `g (0, 0) = 0`, then there exist
`C^∞` functions `g₁, g₂ : ℝ × ℝ → ℝ` on `Metric.ball 0 r` such that
`g (x, y) = x * g₁ (x, y) + y * g₂ (x, y)` for all `(x, y) ∈ Metric.ball 0 r`. -/
theorem exists_hadamard_order_one {r : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Metric.ball (0 : ℝ × ℝ) r)) (hg0 : g (0, 0) = 0) :
    ∃ g₁ g₂ : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ g₁ (Metric.ball (0 : ℝ × ℝ) r) ∧
      ContDiffOn ℝ ∞ g₂ (Metric.ball (0 : ℝ × ℝ) r) ∧
      ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r, g p = p.1 * g₁ p + p.2 * g₂ p := by
  let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦ fderiv ℝ g p
  have hL : ContDiffOn ℝ ∞ L (Metric.ball (0 : ℝ × ℝ) r) :=
    hg.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ ∫ t in (0 : ℝ)..1, (1 : ℝ) • (L (t • p) (1, 0))
  let g₂ : ℝ × ℝ → ℝ := fun p ↦ ∫ t in (0 : ℝ)..1, (1 : ℝ) • (L (t • p) (0, 1))
  have hg₁ : ContDiffOn ℝ ∞ g₁ (Metric.ball (0 : ℝ × ℝ) r) :=
    contDiffOn_radialIntegral continuous_const
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hL)
  have hg₂ : ContDiffOn ℝ ∞ g₂ (Metric.ball (0 : ℝ × ℝ) r) :=
    contDiffOn_radialIntegral continuous_const
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hL)
  refine ⟨g₁, g₂, hg₁, hg₂, fun p hp ↦ ?_⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • p ∈ Metric.ball (0 : ℝ × ℝ) r := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hp
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ g (s • p)) (L (t • p) p) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hgAt : HasFDerivAt g (L (t • p)) (t • p) :=
      ((hg.contDiffAt (Metric.isOpen_ball.mem_nhds (hseg t ht))).differentiableAt
        (by simp)).hasFDerivAt
    have hsmul : HasDerivAt (fun s : ℝ ↦ s • p) p t := by
      simpa using (hasDerivAt_id t).smul_const p
    exact hgAt.comp_hasDerivAt t hsmul
  have hcont : ContinuousOn (fun t : ℝ ↦ L (t • p) p) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have h1 : ContinuousOn (fun t : ℝ ↦ L (t • p)) (Icc 0 1) :=
      hL.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hseg
    exact (ContinuousLinearMap.apply ℝ ℝ p).continuous.comp_continuousOn h1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hg0' : g 0 = 0 := hg0
  simp only [one_smul, zero_smul, hg0', sub_zero] at hFTC
  have hp_decomp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hlin : ∀ t : ℝ, L (t • p) p = p.1 * (L (t • p) (1, 0)) + p.2 * (L (t • p) (0, 1)) := by
    intro t
    have := congrArg (L (t • p)) hp_decomp
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    exact this
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ L (t • p) (1, 0)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      (hL.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hseg)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ L (t • p) (0, 1)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
      (hL.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hseg)
  rw [← hFTC]
  simp_rw [hlin, g₁, g₂, one_smul]
  rw [intervalIntegral.integral_add (hint1.const_mul p.1) (hint2.const_mul p.2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- If `g` is `C^∞` on `Metric.ball 0 r` (`r > 0`) and `g(p) = O(‖p‖ ^ 3)` near `(0, 0)`,
then `g` and its first and second Fréchet derivatives vanish at `(0, 0)`. -/
private lemma jet_zero_of_isBigO_cube {r : ℝ} (hr : 0 < r) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Metric.ball (0 : ℝ × ℝ) r))
    (hO : g =O[𝓝 (0, 0)] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3)) :
    g (0, 0) = 0 ∧
    fderiv ℝ g (0, 0) = 0 ∧
    iteratedFDeriv ℝ 2 g (0, 0) = 0 := by
  have hgAt : ContDiffAt ℝ 3 g (0 : ℝ × ℝ) :=
    (hg.contDiffAt (Metric.isOpen_ball.mem_nhds
      (by simpa [Metric.mem_ball, dist_zero_right] using hr))).of_le (by simp)
  have hO0 : g =O[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) := hO
  have hg0 : g 0 = 0 := by
    obtain ⟨C, hC⟩ := hO0.bound
    simpa using hC.self_of_nhds
  have h1 : fderiv ℝ g 0 = 0 := by
    have ho : g =o[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ ↦ ‖p‖) := by
      refine hO0.trans_isLittleO ?_
      rw [isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ)
        (lt_min one_pos (Real.sqrt_pos.mpr hc))] with p hp
      rw [Metric.mem_ball, dist_zero_right] at hp
      have hp_lt : ‖p‖ < Real.sqrt c := hp.trans_le (min_le_right _ _)
      have hsq : ‖p‖ ^ 2 ≤ c := by
        calc ‖p‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := by gcongr
          _ = c := Real.sq_sqrt hc.le
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3),
        Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖p‖ ^ 3 = ‖p‖ ^ 2 * ‖p‖ := by ring
        _ ≤ c * ‖p‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
    have hhas : HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
      rw [hasFDerivAt_iff_isLittleO]
      have ho' : g =o[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ ↦ p) := isLittleO_norm_right.mp ho
      have hfun : (fun x' : ℝ × ℝ ↦ g x' - g 0 - (0 : (ℝ × ℝ) →L[ℝ] ℝ) (x' - 0)) = g := by
        ext p; simp [hg0]
      have hfun2 : (fun x' : ℝ × ℝ ↦ x' - (0 : ℝ × ℝ)) = fun p ↦ p := by ext p <;> simp
      rw [hfun, hfun2]
      exact ho'
    exact hhas.fderiv
  have h2 : iteratedFDeriv ℝ 2 g 0 = 0 := by
    have hdiag : ∀ v : ℝ × ℝ, iteratedFDeriv ℝ 2 g 0 ![v, v] = 0 := by
      intro v
      by_contra hne
      obtain ⟨C, hC_ev⟩ := hO0.bound
      obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hC_ev
      have hM3_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ‖iteratedFDeriv ℝ 3 g p‖) 0 :=
        ((hgAt.iteratedFDeriv_right (m := 0) (by simp)).continuousAt).norm
      obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
        (hM3_cont.eventually (gt_mem_nhds (lt_add_one (‖iteratedFDeriv ℝ 3 g 0‖))))
      let B3 : ℝ := ‖iteratedFDeriv ℝ 3 g 0‖ + 1
      let A : ℝ := |iteratedFDeriv ℝ 2 g 0 ![v, v]|
      have hA_pos : 0 < A := abs_pos.mpr hne
      let K : ℝ := (|C| + B3 + 1) * (‖v‖ ^ 3 + 1)
      have hK_pos : 0 < K := by positivity
      let t : ℝ := min (min (r / (2 * (‖v‖ + 1))) (min (ε₁ / (2 * (‖v‖ + 1)))
        (ε₂ / (2 * (‖v‖ + 1))))) (A / (4 * K))
      have ht_pos : 0 < t := by
        refine lt_min (lt_min (div_pos hr (by positivity))
          (lt_min (div_pos hε₁ (by positivity)) (div_pos hε₂ (by positivity))))
          (div_pos hA_pos (by positivity))
      have htv_norm : ‖t • v‖ < min r (min ε₁ ε₂) := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hv1 : ‖v‖ < ‖v‖ + 1 := lt_add_one _
        have hv1_pos : 0 < ‖v‖ + 1 := by positivity
        refine lt_min ?_ (lt_min ?_ ?_)
        · have ht1 : t ≤ r / (2 * (‖v‖ + 1)) := (min_le_left _ _).trans (min_le_left _ _)
          have : t * (‖v‖ + 1) ≤ r / 2 := by
            calc t * (‖v‖ + 1) ≤ (r / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
                  mul_le_mul_of_nonneg_right ht1 hv1_pos.le
              _ = r / 2 := by field_simp [hv1_pos.ne']
          nlinarith [ht_pos]
        · have ht1 : t ≤ ε₁ / (2 * (‖v‖ + 1)) :=
            (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          have : t * (‖v‖ + 1) ≤ ε₁ / 2 := by
            calc t * (‖v‖ + 1) ≤ (ε₁ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
                  mul_le_mul_of_nonneg_right ht1 hv1_pos.le
              _ = ε₁ / 2 := by field_simp [hv1_pos.ne']
          nlinarith [ht_pos]
        · have ht1 : t ≤ ε₂ / (2 * (‖v‖ + 1)) :=
            (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          have : t * (‖v‖ + 1) ≤ ε₂ / 2 := by
            calc t * (‖v‖ + 1) ≤ (ε₂ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
                  mul_le_mul_of_nonneg_right ht1 hv1_pos.le
              _ = ε₂ / 2 := by field_simp [hv1_pos.ne']
          nlinarith [ht_pos]
      have hseg_r : ∀ s ∈ Icc (0 : ℝ) 1,
          (0 : ℝ × ℝ) + s • (t • v) ∈ Metric.ball (0 : ℝ × ℝ) r := by
        intro s hs
        rw [zero_add, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt
          (htv_norm.trans_le (min_le_left _ _))
      have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := g)
        (x := (0 : ℝ × ℝ)) (y := t • v)
        (fun s hs ↦ (hg.contDiffAt (Metric.isOpen_ball.mem_nhds (hseg_r s hs))).of_le (by simp))
      simp only [zero_add, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        inv_one, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hg0, h1, zero_apply,
        smul_eq_mul, mul_zero, add_zero] at hTaylor
      have hquad : iteratedFDeriv ℝ 2 g 0 (fun _ ↦ t • v) =
          t ^ 2 * iteratedFDeriv ℝ 2 g 0 ![v, v] := by
        have hfun : (fun _ : Fin 2 ↦ t • v) = fun i : Fin 2 ↦ t • (![v, v] i) := by
          funext i; fin_cases i <;> rfl
        rw [hfun, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      rw [hquad] at hTaylor
      have hg_ub : |g (t • v)| ≤ |C| * (t ^ 3 * ‖v‖ ^ 3) := by
        have h1' := hball₁ (y := t • v) (by
          rw [dist_zero_right]
          exact htv_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3),
          norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at h1'
        exact h1'.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      have hrem_ub : |(2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..1,
            (1 - s) ^ 2 * iteratedFDeriv ℝ 3 g (s • (t • v)) (fun _ ↦ t • v)| ≤
          B3 * (t ^ 3 * ‖v‖ ^ 3) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
        have hint_le : ‖∫ s in (0 : ℝ)..1,
            (1 - s) ^ 2 * iteratedFDeriv ℝ 3 g (s • (t • v)) (fun _ ↦ t • v)‖ ≤
            (B3 * (t ^ 3 * ‖v‖ ^ 3)) * |1 - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          rw [uIoc_of_le zero_le_one] at hs
          have hs0 : 0 ≤ s := hs.1.le
          have hs1 : s ≤ 1 := hs.2
          have h1s : (1 - s) ^ 2 ≤ 1 := by nlinarith
          have hball_s : dist (s • (t • v)) (0 : ℝ × ℝ) < ε₂ := by
            rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs0]
            exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans_lt
              (htv_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
          have hM3_s : ‖iteratedFDeriv ℝ 3 g (s • (t • v))‖ ≤ B3 := (hball₂ hball_s).le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]
          have hop := (iteratedFDeriv ℝ 3 g (s • (t • v))).le_opNorm (fun _ ↦ t • v)
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul,
            Real.norm_of_nonneg ht_pos.le, mul_pow] at hop
          calc (1 - s) ^ 2 * ‖iteratedFDeriv ℝ 3 g (s • (t • v)) (fun _ ↦ t • v)‖
              ≤ 1 * (B3 * (t ^ 3 * ‖v‖ ^ 3)) :=
                mul_le_mul h1s (hop.trans (mul_le_mul_of_nonneg_right hM3_s (by positivity)))
                  (norm_nonneg _) zero_le_one
            _ = B3 * (t ^ 3 * ‖v‖ ^ 3) := one_mul _
        rw [Real.norm_eq_abs] at hint_le
        have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
        rw [h10, mul_one] at hint_le
        have hnn : 0 ≤ B3 * (t ^ 3 * ‖v‖ ^ 3) := by positivity
        linarith
      have hmain : (2 : ℝ)⁻¹ * t ^ 2 * A ≤ (|C| + B3) * (t ^ 3 * ‖v‖ ^ 3) := by
        have hEq_term : (2 : ℝ)⁻¹ * (t ^ 2 * iteratedFDeriv ℝ 2 g 0 ![v, v]) =
            g (t • v) - (2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..1,
              (1 - s) ^ 2 * iteratedFDeriv ℝ 3 g (s • (t • v)) (fun _ ↦ t • v) := by
          linarith
        have habs_l : |(2 : ℝ)⁻¹ * (t ^ 2 * iteratedFDeriv ℝ 2 g 0 ![v, v])| =
            (2 : ℝ)⁻¹ * t ^ 2 * A := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
            abs_of_pos (sq_pos_of_pos ht_pos)]
          ring
        rw [← habs_l, hEq_term]
        calc |g (t • v) - (2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..1,
                (1 - s) ^ 2 * iteratedFDeriv ℝ 3 g (s • (t • v)) (fun _ ↦ t • v)|
            ≤ |g (t • v)| + |(2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..1,
                (1 - s) ^ 2 * iteratedFDeriv ℝ 3 g (s • (t • v)) (fun _ ↦ t • v)| := abs_sub _ _
          _ ≤ |C| * (t ^ 3 * ‖v‖ ^ 3) + B3 * (t ^ 3 * ‖v‖ ^ 3) := add_le_add hg_ub hrem_ub
          _ = (|C| + B3) * (t ^ 3 * ‖v‖ ^ 3) := by ring
      have hK_bound : (|C| + B3) * ‖v‖ ^ 3 ≤ K := by
        dsimp only [K]
        have hB3_nn : 0 ≤ B3 := by positivity
        nlinarith [abs_nonneg C, pow_nonneg (norm_nonneg v) 3]
      have ht_le : t ≤ A / (4 * K) := min_le_right _ _
      have hKt : K * t ≤ A / 4 := by
        calc K * t ≤ K * (A / (4 * K)) := mul_le_mul_of_nonneg_left ht_le hK_pos.le
          _ = A / 4 := by field_simp [hK_pos.ne']
      have hmain2 : (2 : ℝ)⁻¹ * A ≤ K * t := by
        have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
        have hmul : (2 : ℝ)⁻¹ * A * t ^ 2 ≤ (K * t) * t ^ 2 := by
          calc (2 : ℝ)⁻¹ * A * t ^ 2 = (2 : ℝ)⁻¹ * t ^ 2 * A := by ring
            _ ≤ (|C| + B3) * (t ^ 3 * ‖v‖ ^ 3) := hmain
            _ = ((|C| + B3) * ‖v‖ ^ 3) * t ^ 3 := by ring
            _ ≤ K * t ^ 3 := mul_le_mul_of_nonneg_right hK_bound (pow_nonneg ht_pos.le 3)
            _ = (K * t) * t ^ 2 := by ring
        exact le_of_mul_le_mul_right hmul ht2_pos
      linarith
    ext m
    have hsymm : ∀ u w : ℝ × ℝ,
        iteratedFDeriv ℝ 2 g 0 ![u, w] = iteratedFDeriv ℝ 2 g 0 ![w, u] := by
      intro u w
      have hdiff1 : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), HasFDerivAt g (fderiv ℝ g x) x := by
        filter_upwards [(hgAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually
          (by norm_num)] with x hx
        exact (hx.differentiableAt (by norm_num)).hasFDerivAt
      have hdiff2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) 0 :=
        ((hgAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have hs := second_derivative_symmetric_of_eventually hdiff1 hdiff2
      simpa [iteratedFDeriv_two_apply] using hs u w
    have hadd : iteratedFDeriv ℝ 2 g 0 ![m 0 + m 1, m 0 + m 1] =
        iteratedFDeriv ℝ 2 g 0 ![m 0, m 0] +
        iteratedFDeriv ℝ 2 g 0 ![m 0, m 1] +
        iteratedFDeriv ℝ 2 g 0 ![m 1, m 0] +
        iteratedFDeriv ℝ 2 g 0 ![m 1, m 1] := by
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_add, add_apply]
      ring
    have hm : m = ![m 0, m 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hm, zero_apply]
    have h0 := hdiag (m 0 + m 1)
    have h1' := hdiag (m 0)
    have h2' := hdiag (m 1)
    have hs := hsymm (m 0) (m 1)
    linarith
  exact ⟨hg0, h1, h2⟩

/-- Third-order local Hadamard factorization on `Metric.ball 0 r` (`r > 0`) in `ℝ × ℝ`:
if `g : ℝ × ℝ → ℝ` is `C^∞` on `Metric.ball 0 r` and `g (p) = O(‖p‖ ^ 3)` near `(0, 0)`, then
there exist `C^∞` functions `hA, hB, hC, hD : ℝ × ℝ → ℝ` on `Metric.ball 0 r` such that
`g (x, y) = x ^ 3 * hA (x, y) + x ^ 2 * y * hB (x, y) + x * y ^ 2 * hC (x, y) + y ^ 3 * hD (x, y)`
for all `(x, y) ∈ Metric.ball 0 r`. -/
theorem exists_hadamard_order_three {r : ℝ} (hr : 0 < r) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Metric.ball (0 : ℝ × ℝ) r))
    (hO : g =O[𝓝 (0, 0)] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3)) :
    ∃ hA hB hC hD : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ hA (Metric.ball (0 : ℝ × ℝ) r) ∧
      ContDiffOn ℝ ∞ hB (Metric.ball (0 : ℝ × ℝ) r) ∧
      ContDiffOn ℝ ∞ hC (Metric.ball (0 : ℝ × ℝ) r) ∧
      ContDiffOn ℝ ∞ hD (Metric.ball (0 : ℝ × ℝ) r) ∧
      ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
        g p = p.1 ^ 3 * hA p + p.1 ^ 2 * p.2 * hB p +
              p.1 * p.2 ^ 2 * hC p + p.2 ^ 3 * hD p := by
  obtain ⟨hg0, hg1, hg2⟩ := jet_zero_of_isBigO_cube hr hg hO
  let M : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ ℝ × ℝ) ℝ :=
    fun p ↦ iteratedFDeriv ℝ 3 g p
  have hM : ContDiffOn ℝ ∞ M (Metric.ball (0 : ℝ × ℝ) r) := fun p hp ↦
    ((hg.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).iteratedFDeriv_right
      (m := ∞) (by simp)).contDiffWithinAt
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  let coeff : (Fin 3 → ℝ × ℝ) → ℝ × ℝ → ℝ := fun v p ↦
    (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 • (M (t • p) v)
  have hcoeff : ∀ v : Fin 3 → ℝ × ℝ, ContDiffOn ℝ ∞ (coeff v) (Metric.ball (0 : ℝ × ℝ) r) := by
    intro v
    have hev : ContDiffOn ℝ ∞ (fun p ↦ M p v) (Metric.ball (0 : ℝ × ℝ) r) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ ℝ × ℝ) ℝ v).contDiff.comp_contDiffOn hM
    exact contDiffOn_const.mul
      (contDiffOn_radialIntegral (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 2) hev)
  let hA : ℝ × ℝ → ℝ := coeff ![e₁, e₁, e₁]
  let hB : ℝ × ℝ → ℝ := fun p ↦
    coeff ![e₁, e₁, e₂] p + coeff ![e₁, e₂, e₁] p + coeff ![e₂, e₁, e₁] p
  let hC : ℝ × ℝ → ℝ := fun p ↦
    coeff ![e₁, e₂, e₂] p + coeff ![e₂, e₁, e₂] p + coeff ![e₂, e₂, e₁] p
  let hD : ℝ × ℝ → ℝ := coeff ![e₂, e₂, e₂]
  refine ⟨hA, hB, hC, hD, hcoeff _,
    ((hcoeff _).add (hcoeff _)).add (hcoeff _),
    ((hcoeff _).add (hcoeff _)).add (hcoeff _),
    hcoeff _, fun p hp ↦ ?_⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • p ∈ Metric.ball (0 : ℝ × ℝ) r := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hp
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := g)
    (x := (0 : ℝ × ℝ)) (y := p)
    (fun t ht ↦ (hg.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hseg t ht))).of_le
      (by simp))
  have hg0' : g 0 = 0 := hg0
  have hg1' : fderiv ℝ g 0 = 0 := hg1
  have hg2' : iteratedFDeriv ℝ 2 g 0 = 0 := hg2
  simp only [zero_add, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    inv_one, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hg0', hg1', hg2',
    zero_apply, smul_eq_mul, mul_zero, add_zero] at hTaylor
  have hTaylor' : g p = (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * M (t • p) (fun _ ↦ p) := by
    simpa [M] using hTaylor
  rw [hTaylor']
  have hexpand : ∀ L : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ ℝ × ℝ) ℝ,
      L (fun _ ↦ p) =
        p.1 ^ 3 * L ![e₁, e₁, e₁] +
        p.1 ^ 2 * p.2 * (L ![e₁, e₁, e₂] + L ![e₁, e₂, e₁] + L ![e₂, e₁, e₁]) +
        p.1 * p.2 ^ 2 * (L ![e₁, e₂, e₂] + L ![e₂, e₁, e₂] + L ![e₂, e₂, e₁]) +
        p.2 ^ 3 * L ![e₂, e₂, e₂] := by
    intro L
    have hp_eq : p = p.1 • e₁ + p.2 • e₂ := by ext <;> simp [e₁, e₂]
    have h0 : (fun _ : Fin 3 ↦ p) = ![p, p, p] := by funext i; fin_cases i <;> rfl
    rw [h0]
    have expand0 (b c : ℝ × ℝ) : L ![p, b, c] = p.1 * L ![e₁, b, c] + p.2 * L ![e₂, b, c] := by
      have hupd : ![p, b, c] = Function.update ![e₁, b, c] 0 (p.1 • e₁ + p.2 • e₂) := by
        funext i; fin_cases i
        · simpa using hp_eq
        · rfl
        · rfl
      rw [hupd, L.map_update_add, L.map_update_smul, L.map_update_smul]
      have h1 : Function.update ![e₁, b, c] 0 e₁ = ![e₁, b, c] := by
        funext i; fin_cases i <;> rfl
      have h2 : Function.update ![e₁, b, c] 0 e₂ = ![e₂, b, c] := by
        funext i; fin_cases i <;> rfl
      rw [h1, h2, smul_eq_mul, smul_eq_mul]
    have expand1 (a c : ℝ × ℝ) : L ![a, p, c] = p.1 * L ![a, e₁, c] + p.2 * L ![a, e₂, c] := by
      have hupd : ![a, p, c] = Function.update ![a, e₁, c] 1 (p.1 • e₁ + p.2 • e₂) := by
        funext i; fin_cases i
        · rfl
        · simpa using hp_eq
        · rfl
      rw [hupd, L.map_update_add, L.map_update_smul, L.map_update_smul]
      have h1 : Function.update ![a, e₁, c] 1 e₁ = ![a, e₁, c] := by
        funext i; fin_cases i <;> rfl
      have h2 : Function.update ![a, e₁, c] 1 e₂ = ![a, e₂, c] := by
        funext i; fin_cases i <;> rfl
      rw [h1, h2, smul_eq_mul, smul_eq_mul]
    have expand2 (a b : ℝ × ℝ) : L ![a, b, p] = p.1 * L ![a, b, e₁] + p.2 * L ![a, b, e₂] := by
      have hupd : ![a, b, p] = Function.update ![a, b, e₁] 2 (p.1 • e₁ + p.2 • e₂) := by
        funext i; fin_cases i
        · rfl
        · rfl
        · simpa using hp_eq
      rw [hupd, L.map_update_add, L.map_update_smul, L.map_update_smul]
      have h1 : Function.update ![a, b, e₁] 2 e₁ = ![a, b, e₁] := by
        funext i; fin_cases i <;> rfl
      have h2 : Function.update ![a, b, e₁] 2 e₂ = ![a, b, e₂] := by
        funext i; fin_cases i <;> rfl
      rw [h1, h2, smul_eq_mul, smul_eq_mul]
    rw [expand0, expand1, expand1, expand2, expand2, expand2, expand2]
    ring
  have hint : ∀ v : Fin 3 → ℝ × ℝ,
      IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ 2 * M (t • p) v) MeasureTheory.volume 0 1 := by
    intro v
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 2).continuousOn.mul
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ ℝ × ℝ) ℝ v).continuous.comp_continuousOn
        (hM.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hseg))
  have hcongr : (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * M (t • p) (fun _ ↦ p)) =
      p.1 ^ 3 * (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * M (t • p) ![e₁, e₁, e₁]) +
      p.1 ^ 2 * p.2 * ((∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * M (t • p) ![e₁, e₁, e₂]) +
        (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * M (t • p) ![e₁, e₂, e₁]) +
        (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * M (t • p) ![e₂, e₁, e₁])) +
      p.1 * p.2 ^ 2 * ((∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * M (t • p) ![e₁, e₂, e₂]) +
        (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * M (t • p) ![e₂, e₁, e₂]) +
        (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * M (t • p) ![e₂, e₂, e₁])) +
      p.2 ^ 3 * (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * M (t • p) ![e₂, e₂, e₂]) := by
    have hpt : ∀ t : ℝ, (1 - t) ^ 2 * M (t • p) (fun _ ↦ p) =
        p.1 ^ 3 * ((1 - t) ^ 2 * M (t • p) ![e₁, e₁, e₁]) +
        p.1 ^ 2 * p.2 * ((1 - t) ^ 2 * M (t • p) ![e₁, e₁, e₂] +
          (1 - t) ^ 2 * M (t • p) ![e₁, e₂, e₁] +
          (1 - t) ^ 2 * M (t • p) ![e₂, e₁, e₁]) +
        p.1 * p.2 ^ 2 * ((1 - t) ^ 2 * M (t • p) ![e₁, e₂, e₂] +
          (1 - t) ^ 2 * M (t • p) ![e₂, e₁, e₂] +
          (1 - t) ^ 2 * M (t • p) ![e₂, e₂, e₁]) +
        p.2 ^ 3 * ((1 - t) ^ 2 * M (t • p) ![e₂, e₂, e₂]) := by
      intro t; rw [hexpand]; ring
    simp_rw [hpt]
    have hI1 := (hint ![e₁, e₁, e₁]).const_mul (p.1 ^ 3)
    have hI2 := (((hint ![e₁, e₁, e₂]).add (hint ![e₁, e₂, e₁])).add
      (hint ![e₂, e₁, e₁])).const_mul (p.1 ^ 2 * p.2)
    have hI3 := (((hint ![e₁, e₂, e₂]).add (hint ![e₂, e₁, e₂])).add
      (hint ![e₂, e₂, e₁])).const_mul (p.1 * p.2 ^ 2)
    have hI4 := (hint ![e₂, e₂, e₂]).const_mul (p.2 ^ 3)
    rw [intervalIntegral.integral_add ((hI1.add hI2).add hI3) hI4,
      intervalIntegral.integral_add (hI1.add hI2) hI3,
      intervalIntegral.integral_add hI1 hI2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hint ![e₁, e₁, e₂]).add (hint ![e₁, e₂, e₁]))
        (hint ![e₂, e₁, e₁]),
      intervalIntegral.integral_add (hint ![e₁, e₁, e₂]) (hint ![e₁, e₂, e₁]),
      intervalIntegral.integral_add ((hint ![e₁, e₂, e₂]).add (hint ![e₂, e₁, e₂]))
        (hint ![e₂, e₂, e₁]),
      intervalIntegral.integral_add (hint ![e₁, e₂, e₂]) (hint ![e₂, e₁, e₂])]
  rw [hcongr]
  simp only [hA, hB, hC, hD, coeff, smul_eq_mul]
  ring

end HadamardLocal

/-! ### Reduction from form (2) to normal form of order `N ≥ 3` (Section 2.1) -/

/-- Every degenerate hyperbolic map of the form (2) on `U` is in normal form of order `N = 3`
on an open ball `Metric.ball (0, 0) r ⊆ U`. -/
theorem isNormalForm_three_of_isDegenerateHyperbolic {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    {μ lam : ℝ} (hΦ : IsDegenerateHyperbolic Φ U μ lam) :
    ∃ r > 0, Metric.ball ((0 : ℝ), (0 : ℝ)) r ⊆ U ∧
      IsNormalForm Φ (Metric.ball ((0 : ℝ), (0 : ℝ)) r) lam 3 := by
  obtain ⟨hU, h0, hsmooth, hlam, hO1, hO2⟩ := hΦ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (0, 0) h0
  let R1 : ℝ × ℝ → ℝ := fun p ↦ (Φ p).1 - (p.1 + p.1 ^ 2 + μ * p.1 * p.2)
  let R2 : ℝ × ℝ → ℝ := fun p ↦ (Φ p).2 - (-p.2 + lam * p.1 * p.2)
  have hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.1) (Metric.ball (0, 0) r) := contDiff_fst.contDiffOn
  have hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) (Metric.ball (0, 0) r) := contDiff_snd.contDiffOn
  have hΦ_ball : ContDiffOn ℝ ∞ Φ (Metric.ball (0, 0) r) := hsmooth.mono hball
  have hR1 : ContDiffOn ℝ ∞ R1 (Metric.ball (0, 0) r) :=
    (contDiff_fst.comp_contDiffOn hΦ_ball).sub
      ((hx.add (hx.pow 2)).add ((contDiffOn_const.mul hx).mul hy))
  have hR2 : ContDiffOn ℝ ∞ R2 (Metric.ball (0, 0) r) :=
    (contDiff_snd.comp_contDiffOn hΦ_ball).sub
      (hy.neg.add ((contDiffOn_const.mul hx).mul hy))
  obtain ⟨aA, aB, aC, aD, haA, haB, haC, haD, hEq1⟩ := exists_hadamard_order_three hr hR1 hO1
  obtain ⟨bA, bB, bC, bD, hbA, hbB, hbC, hbD, hEq2⟩ := exists_hadamard_order_three hr hR2 hO2
  let θA : ℝ × ℝ → ℝ := aA
  let θB : ℝ × ℝ → ℝ := fun p ↦ μ * p.1 + p.1 ^ 2 * aB p + p.1 * p.2 * aC p + p.2 ^ 2 * aD p
  let θC : ℝ × ℝ → ℝ := fun p ↦ -(p.1 * bC p + p.2 * bD p)
  let θD : ℝ × ℝ → ℝ := fun p ↦ -bB p
  let θE : ℝ × ℝ → ℝ := bA
  refine ⟨r, hr, hball, Metric.isOpen_ball,
    by simpa [Metric.mem_ball, dist_zero_right] using hr, hlam,
    θA, θB, θC, θD, θE, haA, ?_, ?_, ?_, hbA, fun p hp ↦ ?_⟩
  · exact ((((contDiffOn_const.mul hx).add ((hx.pow 2).mul haB)).add
      ((hx.mul hy).mul haC)).add ((hy.pow 2).mul haD))
  · exact ((hx.mul hbC).add (hy.mul hbD)).neg
  · exact hbB.neg
  · constructor
    · have h1 := hEq1 p hp
      simp only [R1, θA, θB] at h1 ⊢
      linarith
    · have h2 := hEq2 p hp
      simp only [R2, θC, θD, θE] at h2 ⊢
      linarith

/-- Polynomial shear map `(x, y) ↦ (x, y + P x)` used to conjugate `Φ` in Section 2.1. -/
def polyShear (P : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + P p.1)

@[simp]
theorem polyShear_def (P : ℝ → ℝ) (p : ℝ × ℝ) : polyShear P p = (p.1, p.2 + P p.1) := by
  unfold polyShear
  rfl

/-- Inverse of `polyShear P`: `(x, y) ↦ (x, y - P x)`. -/
def polyShearInv (P : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 - P p.1)

@[simp]
theorem polyShearInv_def (P : ℝ → ℝ) (p : ℝ × ℝ) : polyShearInv P p = (p.1, p.2 - P p.1) := by
  unfold polyShearInv
  rfl

theorem polyShear_polyShearInv (P : ℝ → ℝ) (p : ℝ × ℝ) :
    polyShear P (polyShearInv P p) = p := by
  ext <;> simp [polyShear, polyShearInv]

theorem polyShearInv_polyShear (P : ℝ → ℝ) (p : ℝ × ℝ) :
    polyShearInv P (polyShear P p) = p := by
  ext <;> simp [polyShear, polyShearInv]

/-- Conjugate of a planar map `Φ` by the shear `(x, y) ↦ (x, y + P x)`:
`shearConj P Φ (x, ỹ) = polyShear P (Φ (polyShearInv P (x, ỹ)))`. -/
def shearConj (P : ℝ → ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  polyShear P (Φ (polyShearInv P p))

@[simp]
theorem shearConj_def (P : ℝ → ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    shearConj P Φ p = polyShear P (Φ (polyShearInv P p)) := by
  unfold shearConj
  rfl

/-- Algebraic identity for a binomial-like expansion:
`(a + b) ^ N = a ^ N + N * a ^ (N - 1) * b + b ^ 2 * Q(a, b)` where `Q` is a smooth polynomial. -/
private lemma exists_pow_add_decomp (N : ℕ) (hN : 2 ≤ N) :
    ∃ Q : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Q ∧
      ∀ a b : ℝ, (a + b) ^ N = a ^ N + (N : ℝ) * a ^ (N - 1) * b + b ^ 2 * Q (a, b) := by
  let Q : ℝ × ℝ → ℝ := fun p ↦
    ∑ k ∈ Finset.Icc 2 N, (Nat.choose N k : ℝ) * p.1 ^ (N - k) * p.2 ^ (k - 2)
  refine ⟨Q, ?_, fun a b ↦ ?_⟩
  · refine ContDiff.sum fun k _ ↦ ?_
    exact ((contDiff_const.mul (contDiff_fst.pow (N - k))).mul (contDiff_snd.pow (k - 2)))
  · rw [add_comm, add_pow]
    have hsplit : Finset.range (N + 1) =
        insert 0 (insert 1 (Finset.Icc 2 N)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right]
    dsimp only [Q]
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.Icc 2 N,
        b ^ k * a ^ (N - k) * (N.choose k : ℝ) =
        b ^ 2 * ((N.choose k : ℝ) * a ^ (N - k) * b ^ (k - 2)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hpow : b ^ k = b ^ 2 * b ^ (k - 2) := by
        rw [← pow_add, show 2 + (k - 2) = k by omega]
      rw [hpow]
      ring
    rw [Finset.sum_congr rfl hterm]
    ring

/-- Single change-of-variables step (Section 2.1): if `Φ` is in normal form of order `N ≥ 3` on an
open ball `Metric.ball 0 r`, then there exist `γ : ℝ` and `0 < r' ≤ r` such that the conjugated map
`shearConj (fun x ↦ γ * x ^ N) Φ` is in normal form of order `N + 1` on `Metric.ball 0 r'` and
`polyShearInv (fun x ↦ γ * x ^ N)` maps `Metric.ball 0 r'` into `Metric.ball 0 r`. -/
theorem normalForm_step {Φ : ℝ × ℝ → ℝ × ℝ} {r lam : ℝ} {N : ℕ}
    (hr : 0 < r) (hN : 3 ≤ N)
    (hΦ : IsNormalForm Φ (Metric.ball ((0 : ℝ), (0 : ℝ)) r) lam N) :
    ∃ γ : ℝ, ∃ r' > 0, r' ≤ r ∧
      MapsTo (polyShearInv (fun x ↦ γ * x ^ N)) (Metric.ball ((0 : ℝ), (0 : ℝ)) r')
        (Metric.ball ((0 : ℝ), (0 : ℝ)) r) ∧
      IsNormalForm (shearConj (fun x ↦ γ * x ^ N) Φ)
        (Metric.ball ((0 : ℝ), (0 : ℝ)) r') lam (N + 1) := by
  obtain ⟨_, _, hlam, θA, θB, θC, θD, θE, hA, hB, hC, hD, hE, hEq⟩ := hΦ
  let β : ℝ := θE (0, 0)
  let γ : ℝ := -β / 2
  have hcont_inv : Continuous (polyShearInv (fun x ↦ γ * x ^ N)) := by
    unfold polyShearInv
    fun_prop
  have hmap0 : polyShearInv (fun x ↦ γ * x ^ N) (0, 0) = (0, 0) := by
    simp [polyShearInv, zero_pow (by omega : N ≠ 0)]
  have hpre_open : IsOpen ((polyShearInv (fun x ↦ γ * x ^ N)) ⁻¹' Metric.ball (0, 0) r) :=
    Metric.isOpen_ball.preimage hcont_inv
  have h0_pre : ((0 : ℝ), (0 : ℝ)) ∈
      (polyShearInv (fun x ↦ γ * x ^ N)) ⁻¹' Metric.ball (0, 0) r := by
    simpa [Metric.mem_ball, dist_zero_right, zero_pow (by omega : N ≠ 0)] using hr
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hpre_open (0, 0) h0_pre
  let r' : ℝ := min r r₁
  have hr' : 0 < r' := lt_min hr hr₁
  have hr'_le : r' ≤ r := min_le_left _ _
  have hmaps : MapsTo (polyShearInv (fun x ↦ γ * x ^ N)) (Metric.ball (0, 0) r')
      (Metric.ball (0, 0) r) := fun p hp ↦
    hr₁_sub (Metric.ball_subset_ball (min_le_right _ _) hp)
  have hinv_smooth : ContDiff ℝ ∞ (polyShearInv (fun x ↦ γ * x ^ N)) := by
    unfold polyShearInv
    exact contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const.mul (contDiff_fst.pow N)))
  let ψ := polyShearInv (fun x ↦ γ * x ^ N)
  let tA := θA ∘ ψ
  let tB := θB ∘ ψ
  let tC := θC ∘ ψ
  let tD := θD ∘ ψ
  let tE := θE ∘ ψ
  have htA : ContDiffOn ℝ ∞ tA (Metric.ball (0, 0) r') :=
    hA.comp hinv_smooth.contDiffOn hmaps
  have htB : ContDiffOn ℝ ∞ tB (Metric.ball (0, 0) r') :=
    hB.comp hinv_smooth.contDiffOn hmaps
  have htC : ContDiffOn ℝ ∞ tC (Metric.ball (0, 0) r') :=
    hC.comp hinv_smooth.contDiffOn hmaps
  have htD : ContDiffOn ℝ ∞ tD (Metric.ball (0, 0) r') :=
    hD.comp hinv_smooth.contDiffOn hmaps
  have htE : ContDiffOn ℝ ∞ tE (Metric.ball (0, 0) r') :=
    hE.comp hinv_smooth.contDiffOn hmaps
  have htE0 : tE (0, 0) - β = 0 := by
    simp [tE, ψ, β, zero_pow (by omega : N ≠ 0)]
  obtain ⟨t15, t16, ht15, ht16, htE_eq⟩ := exists_hadamard_order_one
    (htE.sub contDiffOn_const) htE0
  obtain ⟨Q, hQ_smooth, hQ_eq⟩ := exists_pow_add_decomp N (by omega)
  let P1 : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.Icc 1 N, (Nat.choose N k : ℝ) * s ^ (k - 1)
  have hP1_smooth : ContDiff ℝ ∞ P1 :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow (k - 1))
  have hP1_eq : ∀ s : ℝ, (1 + s) ^ N = 1 + s * P1 s := by
    intro s
    rw [add_comm, add_pow]
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, P1]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hpow : s ^ k = s * s ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    rw [hpow]
    ring
  let t8 : ℝ × ℝ → ℝ := fun p ↦ tA p - γ * p.1 ^ (N - 3) * tB p
  let u : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.1 ^ 2 + p.1 ^ 3 * t8 p
  let s : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.1 ^ 2 * t8 p
  let v : ℝ × ℝ → ℝ := fun p ↦ p.2 * tB p
  let θA' : ℝ × ℝ → ℝ := t8
  let θB' : ℝ × ℝ → ℝ := tB
  let θC' : ℝ × ℝ → ℝ := fun p ↦ tC p - γ * tB p ^ 2 * Q (u p, v p)
  let θD' : ℝ × ℝ → ℝ := fun p ↦
    (tD p - 2 * γ * p.1 ^ (N - 2) * tC p) -
      γ * (N : ℝ) * p.1 ^ (N - 3) * (1 + s p) ^ (N - 1) * tB p -
      p.1 ^ (N - 2) * t16 p
  let θE' : ℝ × ℝ → ℝ := fun p ↦
    (-lam * γ - γ ^ 2 * p.1 ^ (N - 1) * tC p + p.1 * γ * tD p) +
      γ * (1 + p.1 * t8 p) * P1 (s p) + t15 p
  have hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.1) (Metric.ball (0, 0) r') := contDiff_fst.contDiffOn
  have hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) (Metric.ball (0, 0) r') := contDiff_snd.contDiffOn
  have ht8 : ContDiffOn ℝ ∞ t8 (Metric.ball (0, 0) r') :=
    htA.sub (((contDiffOn_const.mul (hx.pow (N - 3))).mul htB))
  have hu : ContDiffOn ℝ ∞ u (Metric.ball (0, 0) r') :=
    (hx.add (hx.pow 2)).add ((hx.pow 3).mul ht8)
  have hs : ContDiffOn ℝ ∞ s (Metric.ball (0, 0) r') :=
    hx.add ((hx.pow 2).mul ht8)
  have hv : ContDiffOn ℝ ∞ v (Metric.ball (0, 0) r') := hy.mul htB
  have hθC' : ContDiffOn ℝ ∞ θC' (Metric.ball (0, 0) r') :=
    htC.sub ((contDiffOn_const.mul (htB.pow 2)).mul
      (hQ_smooth.comp_contDiffOn (hu.prodMk hv)))
  have hθD' : ContDiffOn ℝ ∞ θD' (Metric.ball (0, 0) r') :=
    ((htD.sub (((contDiffOn_const.mul (hx.pow (N - 2))).mul htC))).sub
      ((((contDiffOn_const.mul (hx.pow (N - 3))).mul
        ((contDiffOn_const.add hs).pow (N - 1))).mul htB))).sub
      ((hx.pow (N - 2)).mul ht16)
  have hθE' : ContDiffOn ℝ ∞ θE' (Metric.ball (0, 0) r') :=
    (((contDiffOn_const.sub ((contDiffOn_const.mul (hx.pow (N - 1))).mul htC)).add
      ((hx.mul contDiffOn_const).mul htD)).add
      ((contDiffOn_const.mul (contDiffOn_const.add (hx.mul ht8))).mul
        (hP1_smooth.comp_contDiffOn hs))).add ht15
  refine ⟨γ, r', hr', hr'_le, hmaps, Metric.isOpen_ball,
    by simpa [Metric.mem_ball, dist_zero_right] using hr', hlam,
    θA', θB', θC', θD', θE', ht8, htB, hθC', hθD', hθE', fun p hp ↦ ?_⟩
  have hψp := hmaps hp
  obtain ⟨hX, hY⟩ := hEq (ψ p) hψp
  have hN3 : 3 + (N - 3) = N := by omega
  have hN2 : 2 + (N - 2) = N := by omega
  have hN1 : 1 + (N - 1) = N := by omega
  have hN1' : 2 + (N - 3) = N - 1 := by omega
  have hpowN3 : p.1 ^ 3 * p.1 ^ (N - 3) = p.1 ^ N := by rw [← pow_add, hN3]
  have hpowN2 : p.1 ^ 2 * p.1 ^ (N - 2) = p.1 ^ N := by rw [← pow_add, hN2]
  have hpowN1 : p.1 * p.1 ^ (N - 1) = p.1 ^ N := by
    calc p.1 * p.1 ^ (N - 1) = p.1 ^ 1 * p.1 ^ (N - 1) := by rw [pow_one]
      _ = p.1 ^ N := by rw [← pow_add, hN1]
  have hpowN1' : p.1 ^ 2 * p.1 ^ (N - 3) = p.1 ^ (N - 1) := by rw [← pow_add, hN1']
  have htA_p : θA (ψ p) = tA p := rfl
  have htB_p : θB (ψ p) = tB p := rfl
  have htC_p : θC (ψ p) = tC p := rfl
  have htD_p : θD (ψ p) = tD p := rfl
  have htE_p : θE (ψ p) = tE p := rfl
  have hX_eq : (Φ (ψ p)).1 = u p + v p := by
    rw [hX, htA_p, htB_p]
    have hψ1 : (ψ p).1 = p.1 := rfl
    have hψ2 : (ψ p).2 = p.2 - γ * p.1 ^ N := rfl
    rw [hψ1, hψ2]
    dsimp only [u, v, t8]
    linear_combination γ * tB p * hpowN3
  constructor
  · change (Φ (ψ p)).1 = u p + v p
    exact hX_eq
  · change (Φ (ψ p)).2 + γ * (Φ (ψ p)).1 ^ N =
      -p.2 * (1 - lam * p.1 + p.2 * θC' p + p.1 ^ 2 * θD' p) + p.1 ^ (N + 1) * θE' p
    rw [hX_eq, hY, htC_p, htD_p, htE_p, hQ_eq (u p) (v p)]
    have hψ1 : (ψ p).1 = p.1 := rfl
    have hψ2 : (ψ p).2 = p.2 - γ * p.1 ^ N := rfl
    rw [hψ1, hψ2]
    have hu_fac : u p = p.1 * (1 + s p) := by dsimp only [u, s]; ring
    have huN : (u p) ^ N = p.1 ^ N + p.1 ^ (N + 1) * ((1 + p.1 * t8 p) * P1 (s p)) := by
      rw [hu_fac, mul_pow, hP1_eq (s p)]
      have hs_eq : s p = p.1 * (1 + p.1 * t8 p) := by dsimp only [s]; ring
      rw [hs_eq, pow_succ]
      ring
    have huNm1 : (u p) ^ (N - 1) = p.1 ^ (N - 1) * (1 + s p) ^ (N - 1) := by
      rw [hu_fac, mul_pow]
    have htE_val : tE p = β + p.1 * t15 p + p.2 * t16 p := by
      have h1 := htE_eq p hp
      linarith
    have h2γ : 2 * γ + β = 0 := by dsimp only [γ]; ring
    rw [huN, huNm1, htE_val, pow_succ]
    dsimp only [v, θC', θD', θE']
    linear_combination p.1 ^ N * h2γ -
      2 * γ * p.2 * tC p * hpowN2 -
      p.2 * t16 p * hpowN2 +
      γ ^ 2 * p.1 ^ N * tC p * hpowN1 -
      γ * (N : ℝ) * p.2 * (1 + s p) ^ (N - 1) * tB p * hpowN1'

/-- Iterated change of variables (Section 2.1): for every degenerate hyperbolic map `Φ` of the
form (2) on `U` and every target order `N ≥ 3`, there exist a smooth function `q : ℝ → ℝ`
(forming the cubic-vanishing polynomial shear `P(x) = x ^ 3 * q(x)`) and `r > 0` such that
`polyShearInv (fun t ↦ t ^ 3 * q t)` maps `Metric.ball (0, 0) r` into `U` and
`shearConj (fun t ↦ t ^ 3 * q t) Φ` is in normal form of order `N` on `Metric.ball (0, 0) r`. -/
theorem exists_poly_conjugacy_normalForm {Φ : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    {μ lam : ℝ} (hΦ : IsDegenerateHyperbolic Φ U μ lam) (N : ℕ) (hN : 3 ≤ N) :
    ∃ (q : ℝ → ℝ) (r : ℝ), ContDiff ℝ ∞ q ∧ 0 < r ∧
      MapsTo (polyShearInv (fun t ↦ t ^ 3 * q t)) (Metric.ball ((0 : ℝ), (0 : ℝ)) r) U ∧
      IsNormalForm (shearConj (fun t ↦ t ^ 3 * q t) Φ)
        (Metric.ball ((0 : ℝ), (0 : ℝ)) r) lam N := by
  suffices h : ∀ k : ℕ, ∃ (q : ℝ → ℝ) (r : ℝ), ContDiff ℝ ∞ q ∧
      0 < r ∧ MapsTo (polyShearInv (fun t ↦ t ^ 3 * q t)) (Metric.ball ((0 : ℝ), (0 : ℝ)) r) U ∧
      IsNormalForm (shearConj (fun t ↦ t ^ 3 * q t) Φ)
        (Metric.ball ((0 : ℝ), (0 : ℝ)) r) lam (3 + k) by
    obtain ⟨q, r, hq, hr, hmaps, hnf⟩ := h (N - 3)
    have h3 : 3 + (N - 3) = N := by omega
    rw [h3] at hnf
    exact ⟨q, r, hq, hr, hmaps, hnf⟩
  intro k
  induction k with
  | zero =>
    obtain ⟨r, hr, hball, hnf⟩ := isNormalForm_three_of_isDegenerateHyperbolic hΦ
    have hinv0 : polyShearInv (fun t : ℝ ↦ t ^ 3 * (0 : ℝ)) = id := by
      ext p <;> simp [polyShearInv]
    have hconj0 : shearConj (fun t : ℝ ↦ t ^ 3 * (0 : ℝ)) Φ = Φ := by
      ext p <;> simp [shearConj, polyShear, polyShearInv]
    refine ⟨fun _ ↦ 0, r, contDiff_const, hr, ?_, ?_⟩
    · rw [hinv0]; exact hball
    · rw [hconj0]; exact hnf
  | succ k ih =>
    obtain ⟨q, r, hq, hr, hmaps, hnf⟩ := ih
    obtain ⟨γ, r', hr', _, hmaps', hnf'⟩ := normalForm_step hr (by omega : 3 ≤ 3 + k) hnf
    let q' : ℝ → ℝ := fun t ↦ q t + γ * t ^ k
    have hq' : ContDiff ℝ ∞ q' := hq.add (contDiff_const.mul (contDiff_id.pow k))
    have hP_eq : ∀ t : ℝ, t ^ 3 * q' t = t ^ 3 * q t + γ * t ^ (3 + k) := by
      intro t; simp only [q']; rw [pow_add]; ring
    have hinv_comp : ∀ p : ℝ × ℝ,
        polyShearInv (fun t ↦ t ^ 3 * q' t) p =
        polyShearInv (fun t ↦ t ^ 3 * q t) (polyShearInv (fun t ↦ γ * t ^ (3 + k)) p) := by
      intro p
      ext
      · rfl
      · simp only [polyShearInv, hP_eq]
        ring
    have hconj_eq : shearConj (fun t ↦ t ^ 3 * q' t) Φ =
        shearConj (fun t ↦ γ * t ^ (3 + k)) (shearConj (fun t ↦ t ^ 3 * q t) Φ) := by
      funext p
      have hi := hinv_comp p
      simp only [shearConj, polyShear]
      rw [hi]
      ext
      · rfl
      · simp only [hP_eq]
        ring
    refine ⟨q', r', hq', hr', ?_, ?_⟩
    · intro p hp
      rw [hinv_comp]
      exact hmaps (hmaps' hp)
    · rw [hconj_eq, show 3 + (k + 1) = (3 + k) + 1 by omega]
      exact hnf'

end Papers.arxiv_2108_04887

end
