module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Michel Grundland, "Symmetries and
   Riemann Invariants", arXiv:2108.04767 (v1), https://arxiv.org/abs/2108.04767. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2108_04767.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Analysis.ODE.Gronwall

/-!
# Implicit Riemann `k`-Waves, Symmetry Invariance, and Hydrodynamic Reduction

This module formalizes the first part of the symmetry analysis of multiple Riemann waves for
first-order homogeneous hydrodynamic-type PDE systems from A. Michel Grundland, *Symmetries and
Riemann Invariants* (`arXiv:2108.04767v1`, `conference_pavel2021.tex`, lines 323–375).

Starting from `k` linear Riemann invariants `r^s(x, u) = λ^s_i(u) x^i`, we establish:
1. Local existence, `C^n` smoothness (`n ≠ 0`), automatic invertibility of the `k × k` implicit
   Jacobian `φ(x)` near `x = 0`, and local uniqueness of solutions `u(x)` to the implicit Riemann
   `k`-wave equation `u = f(r^1(x, u), ..., r^k(x, u))` without any auxiliary initial-value
   constraint beyond continuity at `0`.
2. The exact implicit-differentiation linear system `φ(x) (Dr/Dx^i) = λ_i(u(x))` and the
   resulting tangent-map formula for `∂u^α/∂x^i`.
3. The differential rank bound `finrank (range (du(x))) ≤ k`.
4. Directional annihilation `(ξ^i_a(u(x))) (∂u^α/∂x^i)(x) = 0` for vector fields orthogonal to
   the wave covectors (`λ^j_i ξ^i_a = 0`), infinitesimal graph tangency under horizontal
   space-shear generators `X_a = ξ^i_a(u) ∂/∂x^i`, exact invariance of linear Riemann invariants
   along space-shear rays, and finite-time autonomous ODE flow invariance of `{(x, u(x))}`.
5. Reduction of the hydrodynamic system `A^i(u(x)) ∂u/∂x^i = 0` along any Riemann `k`-wave to
   the coupled wave-pencil equation
   `(φ(x)^{-1})^ℓ_j λ^j_i(u(x)) A^i(u(x)) (∂f/∂r^ℓ)(r(x, u(x))) = 0`.

All definitions and proofs in this module rely solely on standard Lean axioms.

## Source correspondence

- `kWaveImplicitMap`, `localKWaveSolution`, `localKWaveSolution_zero`,
  `contDiffAt_localKWaveSolution`, `eventually_satisfiesKWaveEq_localKWaveSolution`,
  `eventuallyEq_localKWaveSolution_of_continuousAt`, `eventuallyEq_of_satisfiesKWaveEq_nhds_zero`,
  `exists_open_nhds_satisfiesKWaveEq`: local existence, smoothness, and uniqueness of the implicit
  Riemann `k`-wave near `x = 0` (`eqs. (2.1)–(2.2)`, lines 328–336).
- `eventually_isUnit_phiMatrix_nhds_zero`, `phiMatrix_mulVec_coordDeriv_riemannInvariants`,
  `coordDeriv_riemannInvariants_comp_eq`, `coordDeriv_of_satisfiesKWaveEq_nhds`,
  `coordDeriv_entry_of_satisfiesKWaveEq_nhds`, `coordDeriv_of_satisfiesKWaveEq`: exact tangent-map
  formula for `∂u^α/∂x^i` via `φ(x)^{-1}` (`eqs. (2.3)–(2.4)`, lines 336–340).
- `finrank_range_fderiv_le_of_satisfiesKWaveEq_nhds`,
  `finrank_range_fderiv_le_of_satisfiesKWaveEq`: differential rank of a Riemann `k`-wave solution
  is at most `k` (line 348).
- `sum_smul_coordDeriv_eq_zero_of_waveOrthogonal`,
  `sum_mul_coordDeriv_eq_zero_of_waveOrthogonal`, `isGraphTangentOn_of_waveOrthogonal`,
  `riemannInvariants_affineLine_of_waveOrthogonal`,
  `eq_affineLine_of_integralCurve_spaceShearField`,
  `mem_graph_of_autonomousIntegralCurve_spaceShearField`: directional annihilation and
  infinitesimal as well as finite-time flow invariance of the graph `{(x, u(x))}` under orthogonal
  space-shear vector fields `X_a = ξ^i_a(u) ∂/∂x^i` (`eqs. (2.5), (2.7), (2.8)`, lines 349–361;
  equation label `(2.6)` is absent in the source numbering and line 368 is `%`-commented out).
- `hydrodynamicSum_eq_reducedKWaveSum`, `hydrodynamicSum_entry_eq_reducedKWaveSum`,
  `satisfiesHydrodynamicSystem_iff_reducedKWaveEq`,
  `satisfiesHydrodynamicSystem_of_waveRelation_coordDeriv`: reduction of `A^i(u) u_i = 0` to the
  coupled wave-pencil system (`eq. (2.9)`, lines 370–374).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04767

open scoped Matrix Topology ContDiff

/-! ### Local existence, smoothness, and uniqueness of implicit Riemann `k`-waves -/

/-- Residual map `(x, u) ↦ u - f (riemannInvariants lam x u)` whose zero locus defines solutions
of the implicit Riemann `k`-wave equation. -/
def kWaveImplicitMap {p q k : ℕ} (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (f : (Fin k → ℝ) → (Fin q → ℝ)) (xu : (Fin p → ℝ) × (Fin q → ℝ)) : Fin q → ℝ :=
  xu.2 - f (riemannInvariants lam xu.1 xu.2)

/-- Unapplied functional definition of `kWaveImplicitMap`. -/
theorem kWaveImplicitMap_def {p q k : ℕ} :
    kWaveImplicitMap (p := p) (q := q) (k := k) =
      fun lam f xu ↦ xu.2 - f (riemannInvariants lam xu.1 xu.2) := by
  rfl

/-- Evaluation of `kWaveImplicitMap` on a pair `xu = (x, u)`. -/
@[simp, grind =]
theorem kWaveImplicitMap_apply {p q k : ℕ} (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (f : (Fin k → ℝ) → (Fin q → ℝ)) (xu : (Fin p → ℝ) × (Fin q → ℝ)) :
    kWaveImplicitMap lam f xu = xu.2 - f (riemannInvariants lam xu.1 xu.2) := by
  rfl

/-- Vanishing of `kWaveImplicitMap` characterizes `xu.2 = f (riemannInvariants lam xu.1 xu.2)`. -/
theorem kWaveImplicitMap_eq_zero_iff {p q k : ℕ} (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (f : (Fin k → ℝ) → (Fin q → ℝ)) (xu : (Fin p → ℝ) × (Fin q → ℝ)) :
    kWaveImplicitMap lam f xu = 0 ↔ xu.2 = f (riemannInvariants lam xu.1 xu.2) := by
  rw [kWaveImplicitMap_apply, sub_eq_zero]

/-- At the spatial origin `x = 0`, `kWaveImplicitMap` simplifies to `u ↦ u - f 0`. -/
theorem kWaveImplicitMap_zero_fst {p q k : ℕ} (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (f : (Fin k → ℝ) → (Fin q → ℝ)) (u : Fin q → ℝ) :
    kWaveImplicitMap lam f (0, u) = u - f 0 := by simp

/-- The base point `(0, f 0)` lies in the zero locus of `kWaveImplicitMap lam f`. -/
theorem kWaveImplicitMap_origin {p q k : ℕ} (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (f : (Fin k → ℝ) → (Fin q → ℝ)) :
    kWaveImplicitMap lam f (0, f 0) = 0 := by simp

/-- Joint `C^n` smoothness of the `k`-tuple of linear Riemann invariants `(x, u) ↦ r(x, u)`. -/
theorem contDiffAt_riemannInvariants {p q k : ℕ} {n : ℕ∞ω}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {xu : (Fin p → ℝ) × (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffAt ℝ n (lam s) xu.2) :
    ContDiffAt ℝ n (fun yv : (Fin p → ℝ) × (Fin q → ℝ) ↦
      riemannInvariants lam yv.1 yv.2) xu := by
  have hfun : (fun yv : (Fin p → ℝ) × (Fin q → ℝ) ↦ riemannInvariants lam yv.1 yv.2) =
      fun yv s ↦ ∑ i : Fin p, lam s yv.2 i * yv.1 i := by ext yv s; simp
  rw [hfun, contDiffAt_pi]
  intro s
  refine ContDiffAt.sum fun i _ ↦ ?_
  have hproj_q : ContDiffAt ℝ n (fun w : Fin p → ℝ ↦ w i) (lam s xu.2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).contDiff.contDiffAt
  have hproj_p : ContDiffAt ℝ n (fun y : Fin p → ℝ ↦ y i) xu.1 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).contDiff.contDiffAt
  exact (hproj_q.comp xu ((hlam s).comp xu contDiffAt_snd)).mul
    (hproj_p.comp xu contDiffAt_fst)

/-- Joint `C^n` smoothness of `kWaveImplicitMap lam f` at the base point `(0, f 0)`. -/
theorem contDiffAt_kWaveImplicitMap_origin {p q k : ℕ} {n : ℕ∞ω}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffAt ℝ n (lam s) (f 0)) (hf : ContDiffAt ℝ n f 0) :
    ContDiffAt ℝ n (kWaveImplicitMap lam f) (0, f 0) := by
  rw [kWaveImplicitMap_def]
  have hr := contDiffAt_riemannInvariants (xu := (0, f 0)) hlam
  have hcomp : ContDiffAt ℝ n
      (fun yv : (Fin p → ℝ) × (Fin q → ℝ) ↦ f (riemannInvariants lam yv.1 yv.2)) (0, f 0) :=
    ContDiffAt.comp (0, f 0) (by simpa using hf) hr
  exact contDiffAt_snd.sub hcomp

/-- At `(0, f 0)`, the partial Fréchet derivative of `kWaveImplicitMap lam f` with respect to the
state variable `u` equals the identity operator on `Fin q → ℝ`. -/
theorem fderiv_kWaveImplicitMap_comp_inr_origin {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    (hdiff : DifferentiableAt ℝ (kWaveImplicitMap lam f) (0, f 0)) :
    fderiv ℝ (kWaveImplicitMap lam f) (0, f 0) ∘L
      ContinuousLinearMap.inr ℝ (Fin p → ℝ) (Fin q → ℝ) =
        ContinuousLinearMap.id ℝ (Fin q → ℝ) := by
  have hinr : HasFDerivAt (fun u : Fin q → ℝ ↦ ((0 : Fin p → ℝ), u))
      (ContinuousLinearMap.inr ℝ (Fin p → ℝ) (Fin q → ℝ)) (f 0) :=
    (ContinuousLinearMap.inr ℝ (Fin p → ℝ) (Fin q → ℝ)).hasFDerivAt
  have hcomp : HasFDerivAt (fun u : Fin q → ℝ ↦ kWaveImplicitMap lam f (0, u))
      (fderiv ℝ (kWaveImplicitMap lam f) (0, f 0) ∘L
        ContinuousLinearMap.inr ℝ (Fin p → ℝ) (Fin q → ℝ)) (f 0) :=
    hdiff.hasFDerivAt.comp (f 0) hinr
  have hid : HasFDerivAt (fun u : Fin q → ℝ ↦ u - f 0)
      (ContinuousLinearMap.id ℝ (Fin q → ℝ)) (f 0) :=
    (hasFDerivAt_id (f 0)).sub_const (f 0)
  have hfun : (fun u : Fin q → ℝ ↦ kWaveImplicitMap lam f (0, u)) = fun u ↦ u - f 0 := by
    ext u; simp
  rw [hfun] at hcomp
  exact hcomp.unique hid

/-- Invertibility of the vertical partial Fréchet derivative of `kWaveImplicitMap lam f` at
`(0, f 0)` for `C^n` wave covectors and profile (`n ≠ 0`). -/
theorem isInvertible_fderiv_kWaveImplicitMap_inr_origin {p q k : ℕ} {n : ℕ∞ω}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffAt ℝ n (lam s) (f 0)) (hf : ContDiffAt ℝ n f 0) (hn : n ≠ 0) :
    (fderiv ℝ (kWaveImplicitMap lam f) (0, f 0) ∘L
      ContinuousLinearMap.inr ℝ (Fin p → ℝ) (Fin q → ℝ)).IsInvertible := by
  rw [fderiv_kWaveImplicitMap_comp_inr_origin
    ((contDiffAt_kWaveImplicitMap_origin hlam hf).differentiableAt hn)]
  exact ContinuousLinearMap.IsInvertible.of_inverse (g := .id ℝ (Fin q → ℝ)) rfl rfl

/-- Canonical local Riemann `k`-wave solution `u(x)` around `x = 0` constructed via the Banach
space implicit function theorem applied to `kWaveImplicitMap lam f` at `(0, f 0)`. -/
noncomputable def localKWaveSolution {p q k : ℕ} {n : ℕ∞ω}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffAt ℝ n (lam s) (f 0)) (hf : ContDiffAt ℝ n f 0) (hn : n ≠ 0) :
    (Fin p → ℝ) → (Fin q → ℝ) :=
  (contDiffAt_kWaveImplicitMap_origin hlam hf).implicitFunction hn
    (isInvertible_fderiv_kWaveImplicitMap_inr_origin hlam hf hn)

/-- Unapplied definition of `localKWaveSolution` in terms of `ContDiffAt.implicitFunction`. -/
theorem localKWaveSolution_def {p q k : ℕ} {n : ℕ∞ω}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffAt ℝ n (lam s) (f 0)) (hf : ContDiffAt ℝ n f 0) (hn : n ≠ 0) :
    localKWaveSolution hlam hf hn =
      (contDiffAt_kWaveImplicitMap_origin hlam hf).implicitFunction hn
        (isInvertible_fderiv_kWaveImplicitMap_inr_origin hlam hf hn) := by
  rfl

/-- At the spatial origin `x = 0`, `localKWaveSolution` evaluates to `f 0`. -/
@[simp, grind =]
theorem localKWaveSolution_zero {p q k : ℕ} {n : ℕ∞ω}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffAt ℝ n (lam s) (f 0)) (hf : ContDiffAt ℝ n f 0) (hn : n ≠ 0) :
    localKWaveSolution hlam hf hn 0 = f 0 := by
  rw [localKWaveSolution_def]
  exact (contDiffAt_kWaveImplicitMap_origin hlam hf).implicitFunction_apply_self hn
    (isInvertible_fderiv_kWaveImplicitMap_inr_origin hlam hf hn)

/-- The implicit Riemann `k`-wave `localKWaveSolution` inherits `C^n` smoothness at `0`. -/
theorem contDiffAt_localKWaveSolution {p q k : ℕ} {n : ℕ∞ω}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffAt ℝ n (lam s) (f 0)) (hf : ContDiffAt ℝ n f 0) (hn : n ≠ 0) :
    ContDiffAt ℝ n (localKWaveSolution hlam hf hn) 0 := by
  rw [localKWaveSolution_def]
  exact (contDiffAt_kWaveImplicitMap_origin hlam hf).contDiffAt_implicitFunction hn
    (isInvertible_fderiv_kWaveImplicitMap_inr_origin hlam hf hn)

/-- On a neighborhood of `x = 0`, `localKWaveSolution` satisfies the implicit Riemann `k`-wave
equation `u x = f (riemannInvariants lam x (u x))`. -/
theorem eventually_satisfiesKWaveEq_localKWaveSolution {p q k : ℕ} {n : ℕ∞ω}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffAt ℝ n (lam s) (f 0)) (hf : ContDiffAt ℝ n f 0) (hn : n ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : Fin p → ℝ),
      localKWaveSolution hlam hf hn x =
        f (riemannInvariants lam x (localKWaveSolution hlam hf hn x)) := by
  rw [localKWaveSolution_def]
  have hev := (contDiffAt_kWaveImplicitMap_origin hlam hf).eventually_apply_implicitFunction hn
    (isInvertible_fderiv_kWaveImplicitMap_inr_origin hlam hf hn)
  filter_upwards [hev] with x hx
  rw [kWaveImplicitMap_origin] at hx
  exact (kWaveImplicitMap_eq_zero_iff lam f _).mp hx

/-- Local graph equivalence near `(0, f 0)`: pairs `(x, u)` solving `u = f(r(x, u))` coincide with
the graph of `localKWaveSolution`. -/
theorem eventually_kWaveEq_iff_localKWaveSolution {p q k : ℕ} {n : ℕ∞ω}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffAt ℝ n (lam s) (f 0)) (hf : ContDiffAt ℝ n f 0) (hn : n ≠ 0) :
    ∀ᶠ xu : (Fin p → ℝ) × (Fin q → ℝ) in 𝓝 (0, f 0),
      xu.2 = f (riemannInvariants lam xu.1 xu.2) ↔
        localKWaveSolution hlam hf hn xu.1 = xu.2 := by
  rw [localKWaveSolution_def]
  have cdf := contDiffAt_kWaveImplicitMap_origin hlam hf
  have hev := cdf.eventually_apply_eq_iff_implicitFunction hn
    (isInvertible_fderiv_kWaveImplicitMap_inr_origin hlam hf hn)
  filter_upwards [hev] with xu hxu
  rwa [kWaveImplicitMap_origin, kWaveImplicitMap_eq_zero_iff] at hxu

/-- Any function `u'` continuous at `0` that solves `u' x = f (riemannInvariants lam x (u' x))`
near `0` automatically satisfies `u' 0 = f 0` and agrees with `localKWaveSolution` on a
neighborhood of `0`. -/
theorem eventuallyEq_localKWaveSolution_of_continuousAt {p q k : ℕ} {n : ℕ∞ω}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffAt ℝ n (lam s) (f 0)) (hf : ContDiffAt ℝ n f 0) (hn : n ≠ 0)
    {u' : (Fin p → ℝ) → (Fin q → ℝ)} (hu'c : ContinuousAt u' 0)
    (hu'eq : ∀ᶠ x in 𝓝 (0 : Fin p → ℝ), u' x = f (riemannInvariants lam x (u' x))) :
    u' =ᶠ[𝓝 0] localKWaveSolution hlam hf hn := by
  have hu'0 : u' 0 = f 0 := by simpa using hu'eq.self_of_nhds
  have hpair : ContinuousAt (fun x : Fin p → ℝ ↦ (x, u' x)) 0 := continuousAt_id.prodMk hu'c
  have hpull : ∀ᶠ x in 𝓝 (0 : Fin p → ℝ),
      u' x = f (riemannInvariants lam x (u' x)) ↔ localKWaveSolution hlam hf hn x = u' x := by
    have hnhds := eventually_kWaveEq_iff_localKWaveSolution hlam hf hn
    rw [← hu'0] at hnhds
    exact hpair.eventually hnhds
  filter_upwards [hu'eq, hpull] with x hx hiff using (hiff.mp hx).symm

/-- Local uniqueness near `x = 0`: any two functions continuous at `0` solving the implicit
Riemann `k`-wave equation on neighborhoods of `0` agree eventually near `0`. -/
theorem eventuallyEq_of_satisfiesKWaveEq_nhds_zero {p q k : ℕ} {n : ℕ∞ω}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffAt ℝ n (lam s) (f 0)) (hf : ContDiffAt ℝ n f 0) (hn : n ≠ 0)
    {u₁ u₂ : (Fin p → ℝ) → (Fin q → ℝ)}
    (hu₁c : ContinuousAt u₁ 0) (hu₂c : ContinuousAt u₂ 0)
    (hu₁ : ∀ᶠ x in 𝓝 (0 : Fin p → ℝ), u₁ x = f (riemannInvariants lam x (u₁ x)))
    (hu₂ : ∀ᶠ x in 𝓝 (0 : Fin p → ℝ), u₂ x = f (riemannInvariants lam x (u₂ x))) :
    u₁ =ᶠ[𝓝 0] u₂ :=
  (eventuallyEq_localKWaveSolution_of_continuousAt hlam hf hn hu₁c hu₁).trans
    (eventuallyEq_localKWaveSolution_of_continuousAt hlam hf hn hu₂c hu₂).symm

/-! ### Invertibility of `φ(x)` near `0` and the exact tangent-map formula -/

private lemma one_le_of_ne_zero {n : ℕ∞ω} (hn : n ≠ 0) : (1 : ℕ∞ω) ≤ n := by
  cases n with
  | top => exact le_top
  | coe m =>
    cases m with
    | top => exact WithTop.coe_le_coe.mpr le_top
    | coe k =>
      have hk : k ≠ 0 := fun hk0 ↦ hn (by simp [hk0])
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk

private lemma continuousAt_finset_sum_aux {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    {g : ι → X → ℝ} {x₀ : X} (hg : ∀ i ∈ s, ContinuousAt (g i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, g i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have h := (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
    rw [Pi.add_def] at h
    simpa only [Finset.sum_insert ha] using h

private lemma continuousAt_finset_prod_aux {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    {g : ι → X → ℝ} {x₀ : X} (hg : ∀ i ∈ s, ContinuousAt (g i) x₀) :
    ContinuousAt (fun x ↦ ∏ i ∈ s, g i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    have h := (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
    rw [Pi.mul_def] at h
    simpa only [Finset.prod_insert ha] using h

private lemma continuousAt_coordDeriv_proj {m d : ℕ} {g : (Fin m → ℝ) → (Fin d → ℝ)}
    {z₀ : Fin m → ℝ} (hg : ContDiffAt ℝ 1 g z₀) (c : Fin d) (j : Fin m) :
    ContinuousAt (fun z : Fin m → ℝ ↦ coordDeriv (fun w ↦ g w c) z j) z₀ := by
  have hgc : ContDiffAt ℝ 1 (fun w : Fin m → ℝ ↦ g w c) z₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) c).contDiff.contDiffAt.comp z₀ hg
  have heval : Continuous fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous
  simp_rw [coordDeriv_apply]
  exact heval.continuousAt.comp (hgc.continuousAt_fderiv (by decide))

/-- Because `phiMatrix lam f 0 (u 0) = 1`, continuity of `u` at `0` together with `C^1` smoothness
of `lam` at `u 0` and `f` at `0` guarantees that `phiMatrix lam f x (u x)` is invertible on a
neighborhood of `x = 0`. -/
theorem eventually_isUnit_phiMatrix_nhds_zero {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} (hu : ContinuousAt u 0)
    (hlam : ∀ s : Fin k, ContDiffAt ℝ 1 (lam s) (u 0)) (hf : ContDiffAt ℝ 1 f 0) :
    ∀ᶠ x in 𝓝 (0 : Fin p → ℝ), IsUnit (phiMatrix lam f x (u x)) := by
  have hr_cont : ContinuousAt (fun x : Fin p → ℝ ↦ riemannInvariants lam x (u x)) 0 :=
    (contDiffAt_riemannInvariants (n := 1) hlam).continuousAt.comp (continuousAt_id.prodMk hu)
  have hr0 : riemannInvariants lam 0 (u 0) = 0 := by simp
  have hlam_ev : ∀ i : Fin k, ∀ᶠ x in 𝓝 (0 : Fin p → ℝ), DifferentiableAt ℝ (lam i) (u x) :=
    fun i ↦ (hu.eventually ((hlam i).eventually (by decide))).mono fun _ hx ↦
      hx.differentiableAt_one
  have hentry : ∀ i j : Fin k,
      ContinuousAt (fun x : Fin p → ℝ ↦ phiMatrix lam f x (u x) i j) 0 := by
    intro i j
    have hsurr : ContinuousAt
        (fun x : Fin p → ℝ ↦ (if i = j then (1 : ℝ) else 0) -
          ∑ α : Fin q, (∑ ν : Fin p, coordDeriv (fun v ↦ lam i v ν) (u x) α * x ν) *
            coordDeriv (fun r ↦ f r α) (riemannInvariants lam x (u x)) j) 0 := by
      refine continuousAt_const.sub (continuousAt_finset_sum_aux fun α _ ↦ ?_)
      have hdfα : ContinuousAt (fun r : Fin k → ℝ ↦ coordDeriv (fun w ↦ f w α) r j)
          (riemannInvariants lam 0 (u 0)) := by
        rw [hr0]
        exact continuousAt_coordDeriv_proj hf α j
      have hdr : ContinuousAt
          (fun x : Fin p → ℝ ↦ ∑ ν : Fin p, coordDeriv (fun v ↦ lam i v ν) (u x) α * x ν) 0 :=
        continuousAt_finset_sum_aux fun ν _ ↦
          (ContinuousAt.comp (f := u) (continuousAt_coordDeriv_proj (hlam i) ν α) hu).mul
            (continuous_apply ν).continuousAt
      exact hdr.mul (ContinuousAt.comp (f := fun x ↦ riemannInvariants lam x (u x)) hdfα hr_cont)
    refine hsurr.congr ?_
    filter_upwards [hlam_ev i] with x hx
    rw [phiMatrix_apply]
    congr 1
    exact Finset.sum_congr rfl fun α _ ↦ by rw [coordDeriv_riemannInvariant_state x hx α]
  have hdet : ContinuousAt (fun x : Fin p → ℝ ↦ (phiMatrix lam f x (u x)).det) 0 := by
    have hdet_eq : (fun x : Fin p → ℝ ↦ (phiMatrix lam f x (u x)).det) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin k),
          Equiv.Perm.sign σ • ∏ i : Fin k, phiMatrix lam f x (u x) (σ i) i := by
      ext x; exact Matrix.det_apply _
    rw [hdet_eq]
    exact continuousAt_finset_sum_aux fun σ _ ↦
      (continuousAt_finset_prod_aux fun i _ ↦ hentry (σ i) i).const_smul (Equiv.Perm.sign σ)
  have hdet0 : (phiMatrix lam f 0 (u 0)).det ≠ 0 := by simp
  filter_upwards [hdet.tendsto.eventually_ne hdet0] with x hx
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)

/-- Open-neighborhood packaging of the local Riemann `k`-wave theorem: around `x = 0`, there
exists an open neighborhood `U` of `0` on which `localKWaveSolution` is `C^1`, solves
`SatisfiesKWaveEq`, has everywhere invertible Jacobian `phiMatrix`, and is locally unique among
continuous solutions. -/
theorem exists_open_nhds_satisfiesKWaveEq {p q k : ℕ} {n : ℕ∞ω}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    (hlam : ∀ s : Fin k, ContDiffAt ℝ n (lam s) (f 0)) (hf : ContDiffAt ℝ n f 0) (hn : n ≠ 0) :
    ∃ U : Set (Fin p → ℝ), IsOpen U ∧ (0 : Fin p → ℝ) ∈ U ∧
      SatisfiesKWaveEq lam f (localKWaveSolution hlam hf hn) U ∧
      ContDiffOn ℝ 1 (localKWaveSolution hlam hf hn) U ∧
      (∀ x ∈ U, ∀ s : Fin k, DifferentiableAt ℝ (lam s) (localKWaveSolution hlam hf hn x)) ∧
      (∀ x ∈ U, DifferentiableAt ℝ f
        (riemannInvariants lam x (localKWaveSolution hlam hf hn x))) ∧
      (∀ x ∈ U, IsUnit (phiMatrix lam f x (localKWaveSolution hlam hf hn x))) ∧
      (∀ u' : (Fin p → ℝ) → (Fin q → ℝ), ContinuousAt u' 0 →
        SatisfiesKWaveEq lam f u' U → u' =ᶠ[𝓝 0] localKWaveSolution hlam hf hn) := by
  let u := localKWaveSolution hlam hf hn
  have h1 : (1 : ℕ∞ω) ≤ n := one_le_of_ne_zero hn
  have hu_cd1 : ContDiffAt ℝ 1 u 0 := (contDiffAt_localKWaveSolution hlam hf hn).of_le h1
  have hu0 : u 0 = f 0 := localKWaveSolution_zero hlam hf hn
  have hlam1 : ∀ s : Fin k, ContDiffAt ℝ 1 (lam s) (u 0) := by
    rw [hu0]; exact fun s ↦ (hlam s).of_le h1
  have hf1 : ContDiffAt ℝ 1 f 0 := hf.of_le h1
  have hev_eq := eventually_satisfiesKWaveEq_localKWaveSolution hlam hf hn
  have hev_u : ∀ᶠ x in 𝓝 (0 : Fin p → ℝ), ContDiffAt ℝ 1 u x := hu_cd1.eventually (by decide)
  have hev_lam : ∀ᶠ x in 𝓝 (0 : Fin p → ℝ), ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x) := by
    rw [Filter.eventually_all]
    exact fun s ↦ (hu_cd1.continuousAt.eventually ((hlam1 s).eventually (by decide))).mono
      fun _ hx ↦ hx.differentiableAt_one
  have hev_f : ∀ᶠ x in 𝓝 (0 : Fin p → ℝ),
      DifferentiableAt ℝ f (riemannInvariants lam x (u x)) := by
    have hr : ContinuousAt (fun x : Fin p → ℝ ↦ riemannInvariants lam x (u x)) 0 :=
      (contDiffAt_riemannInvariants (n := 1) hlam1).continuousAt.comp
        (continuousAt_id.prodMk hu_cd1.continuousAt)
    have hf_ev : ∀ᶠ r in 𝓝 (riemannInvariants lam 0 (u 0)), ContDiffAt ℝ 1 f r := by
      simpa using hf1.eventually (by decide)
    exact (hr.eventually hf_ev).mono fun _ hx ↦ hx.differentiableAt_one
  have hev_phi := eventually_isUnit_phiMatrix_nhds_zero hu_cd1.continuousAt hlam1 hf1
  rcases mem_nhds_iff.mp (hev_eq.and (hev_u.and (hev_lam.and (hev_f.and hev_phi)))) with
    ⟨U, hUsub, hUopen, h0U⟩
  refine ⟨U, hUopen, h0U, ?_, fun x hx ↦ ((hUsub hx).2.1).contDiffWithinAt,
    fun x hx ↦ (hUsub hx).2.2.1, fun x hx ↦ (hUsub hx).2.2.2.1,
    fun x hx ↦ (hUsub hx).2.2.2.2, ?_⟩
  · rw [satisfiesKWaveEq_iff]
    exact fun x hx ↦ (hUsub hx).1
  · intro u' hu'c hu'U
    rw [satisfiesKWaveEq_iff] at hu'U
    exact eventuallyEq_localKWaveSolution_of_continuousAt hlam hf hn hu'c
      (Filter.eventually_of_mem (hUopen.mem_nhds h0U) hu'U)

/-- Differentiability of the composite Riemann-invariant map `y ↦ riemannInvariants lam y (u y)`
at `x` when `u` is differentiable at `x` and each `lam s` is differentiable at `u x`. -/
theorem differentiableAt_riemannInvariants_comp {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (hu : DifferentiableAt ℝ u x) (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x)) :
    DifferentiableAt ℝ (fun y ↦ riemannInvariants lam y (u y)) x := by
  have hfun : (fun y ↦ riemannInvariants lam y (u y)) =
      fun y s ↦ ∑ ν : Fin p, lam s (u y) ν * y ν := by ext y s; simp
  rw [hfun, differentiableAt_pi]
  intro s
  have hsum : ∀ ν ∈ (Finset.univ : Finset (Fin p)),
      DifferentiableAt ℝ (fun y : Fin p → ℝ ↦ lam s (u y) ν * y ν) x := fun ν _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) ν).differentiableAt.comp
      (u x) (hlam s)).comp x hu).mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) ν).differentiableAt
  simpa [Finset.sum_fn] using DifferentiableAt.sum hsum

/-- Total spatial derivative of `y ↦ riemannInvariants lam y (u y)` at `x`:
`Dr^m/Dx^i = λ^m_i(u(x)) + ∑ α, (∂r^m/∂u^α)(x, u(x)) (∂u^α/∂x^i)(x)`. -/
theorem coordDeriv_riemannInvariants_comp_apply {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (hu : DifferentiableAt ℝ u x) (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (i : Fin p) (m : Fin k) :
    coordDeriv (fun y ↦ riemannInvariants lam y (u y)) x i m =
      lam m (u x) i +
        ∑ α : Fin q, coordDeriv (riemannInvariant (lam m) x) (u x) α * coordDeriv u x i α := by
  rw [coordDeriv_pi_apply (differentiableAt_riemannInvariants_comp hu hlam) i m]
  have hfun : (fun y : Fin p → ℝ ↦ riemannInvariants lam y (u y) m) =
      fun y ↦ ∑ ν : Fin p, lam m (u y) ν * y ν := by ext y; simp
  rw [hfun]
  have hterm : ∀ ν : Fin p,
      HasFDerivAt (fun y : Fin p → ℝ ↦ lam m (u y) ν * y ν)
        (x ν • fderiv ℝ (fun y ↦ lam m (u y) ν) x +
          lam m (u x) ν • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) ν) x := by
    intro ν
    have hcomp : DifferentiableAt ℝ (fun y : Fin p → ℝ ↦ lam m (u y) ν) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) ν).differentiableAt.comp
        (u x) (hlam m)).comp x hu
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) ν).hasFDerivAt
      (x := x)
    have hprod := hcomp.hasFDerivAt.mul hproj
    rw [Pi.mul_def, add_comm] at hprod
    exact hprod
  have hsum : HasFDerivAt (fun y : Fin p → ℝ ↦ ∑ ν : Fin p, lam m (u y) ν * y ν)
      (∑ ν : Fin p, (x ν • fderiv ℝ (fun y ↦ lam m (u y) ν) x +
        lam m (u x) ν • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) ν)) x := by
    simpa [Finset.sum_fn] using HasFDerivAt.sum fun ν (_ : ν ∈ Finset.univ) ↦ hterm ν
  rw [coordDeriv_of_hasFDerivAt hsum i]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [add_comm]
  congr 1
  have hchain : ∀ ν : Fin p, fderiv ℝ (fun y ↦ lam m (u y) ν) x (Pi.single i 1) =
      ∑ α : Fin q, coordDeriv u x i α * coordDeriv (fun v ↦ lam m v ν) (u x) α := fun ν ↦ by
    have hlam_mν :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) ν).differentiableAt.comp
        (u x) (hlam m)
    simpa [Function.comp_def, smul_eq_mul] using
      coordDeriv_comp (h := fun v ↦ lam m v ν) (g := u) hlam_mν hu i
  calc
    ∑ ν : Fin p, x ν * fderiv ℝ (fun y ↦ lam m (u y) ν) x (Pi.single i 1)
        = ∑ ν : Fin p, ∑ α : Fin q,
            (coordDeriv (fun v ↦ lam m v ν) (u x) α * x ν) * coordDeriv u x i α := by
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [hchain ν, Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ ↦ by ring
    _ = ∑ α : Fin q,
          (∑ ν : Fin p, coordDeriv (fun v ↦ lam m v ν) (u x) α * x ν) * coordDeriv u x i α := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ α : Fin q, coordDeriv (riemannInvariant (lam m) x) (u x) α * coordDeriv u x i α :=
          Finset.sum_congr rfl fun α _ ↦ by rw [coordDeriv_riemannInvariant_state x (hlam m) α]

/-- Linear system satisfied by the total derivatives of the Riemann invariants along any local
solution of `u = f(r(x, u))`:
`phiMatrix lam f x (u x) *ᵥ coordDeriv (fun y ↦ riemannInvariants lam y (u y)) x i =
  fun m ↦ lam m (u x) i`. -/
theorem phiMatrix_mulVec_coordDeriv_riemannInvariants {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (hu_eq : u =ᶠ[𝓝 x] fun y ↦ f (riemannInvariants lam y (u y)))
    (hu : DifferentiableAt ℝ u x) (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariants lam x (u x))) (i : Fin p) :
    phiMatrix lam f x (u x) *ᵥ coordDeriv (fun y ↦ riemannInvariants lam y (u y)) x i =
      fun m ↦ lam m (u x) i := by
  let ρ : (Fin p → ℝ) → (Fin k → ℝ) := fun y ↦ riemannInvariants lam y (u y)
  have hρ : DifferentiableAt ℝ ρ x := differentiableAt_riemannInvariants_comp hu hlam
  have hu_eq' : u =ᶠ[𝓝 x] f ∘ ρ := hu_eq
  have hdu : coordDeriv u x i = ∑ ℓ : Fin k, coordDeriv ρ x i ℓ • coordDeriv f (ρ x) ℓ := by
    rw [coordDeriv_apply, hu_eq'.fderiv_eq, ← coordDeriv_apply]
    exact coordDeriv_comp (h := f) (g := ρ) hf hρ i
  ext m
  simp only [Matrix.mulVec, dotProduct]
  have hdu_α : ∀ α : Fin q, coordDeriv u x i α =
      ∑ ℓ : Fin k, coordDeriv ρ x i ℓ * coordDeriv (fun r ↦ f r α) (ρ x) ℓ := fun α ↦ by
    rw [hdu, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, coordDeriv_pi_apply hf ℓ α]
  have htot := coordDeriv_riemannInvariants_comp_apply hu hlam i m
  change coordDeriv ρ x i m = lam m (u x) i +
    ∑ α : Fin q, coordDeriv (riemannInvariant (lam m) x) (u x) α * coordDeriv u x i α at htot
  calc
    ∑ ℓ : Fin k, phiMatrix lam f x (u x) m ℓ * coordDeriv ρ x i ℓ
        = ∑ ℓ : Fin k,
            ((if m = ℓ then (1 : ℝ) else 0) -
              ∑ α : Fin q, coordDeriv (riemannInvariant (lam m) x) (u x) α *
                coordDeriv (fun r ↦ f r α) (ρ x) ℓ) * coordDeriv ρ x i ℓ :=
          Finset.sum_congr rfl fun ℓ _ ↦ by rw [phiMatrix_apply]
    _ = coordDeriv ρ x i m - ∑ ℓ : Fin k, ∑ α : Fin q,
          coordDeriv (riemannInvariant (lam m) x) (u x) α *
            (coordDeriv ρ x i ℓ * coordDeriv (fun r ↦ f r α) (ρ x) ℓ) := by
          simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
    _ = coordDeriv ρ x i m -
          ∑ α : Fin q, coordDeriv (riemannInvariant (lam m) x) (u x) α * coordDeriv u x i α := by
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ ↦ by rw [← Finset.mul_sum, ← hdu_α α]
    _ = lam m (u x) i := by linarith

/-- Explicit formula for the total spatial partial derivatives of the Riemann invariants along a
local `k`-wave solution when `phiMatrix lam f x (u x)` is invertible:
`Dr^ℓ/Dx^i = ∑ j, (φ(x)⁻¹)^ℓ_j λ^j_i(u(x))`. -/
theorem coordDeriv_riemannInvariants_comp_eq {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (hu_eq : u =ᶠ[𝓝 x] fun y ↦ f (riemannInvariants lam y (u y)))
    (hu : DifferentiableAt ℝ u x) (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariants lam x (u x)))
    (hphi : IsUnit (phiMatrix lam f x (u x))) (i : Fin p) (ℓ : Fin k) :
    coordDeriv (fun y ↦ riemannInvariants lam y (u y)) x i ℓ =
      ∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j * lam j (u x) i := by
  let _ : Invertible (phiMatrix lam f x (u x)) := hphi.invertible
  have hinv := Matrix.inv_mulVec_eq_vec
    (phiMatrix_mulVec_coordDeriv_riemannInvariants hu_eq hu hlam hf i).symm
  simpa [Matrix.mulVec, dotProduct] using (congrFun hinv ℓ).symm

/-- Vector-valued tangent-map formula for a local Riemann `k`-wave solution near `x`:
`∂u/∂x^i = ∑ ℓ, (∑ j, (φ(x)⁻¹)^ℓ_j λ^j_i(u(x))) • (∂f/∂r^ℓ)(r(x, u(x)))`. -/
theorem coordDeriv_of_satisfiesKWaveEq_nhds {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (hu_eq : u =ᶠ[𝓝 x] fun y ↦ f (riemannInvariants lam y (u y)))
    (hu : DifferentiableAt ℝ u x) (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariants lam x (u x)))
    (hphi : IsUnit (phiMatrix lam f x (u x))) (i : Fin p) :
    coordDeriv u x i =
      ∑ ℓ : Fin k, (∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j * lam j (u x) i) •
        coordDeriv f (riemannInvariants lam x (u x)) ℓ := by
  let ρ : (Fin p → ℝ) → (Fin k → ℝ) := fun y ↦ riemannInvariants lam y (u y)
  have hρ : DifferentiableAt ℝ ρ x := differentiableAt_riemannInvariants_comp hu hlam
  have hu_eq' : u =ᶠ[𝓝 x] f ∘ ρ := hu_eq
  rw [coordDeriv_apply, hu_eq'.fderiv_eq, ← coordDeriv_apply]
  simpa only [ρ, coordDeriv_riemannInvariants_comp_eq hu_eq hu hlam hf hphi i] using
    coordDeriv_comp (h := f) (g := ρ) hf hρ i

/-- Componentwise tangent-map formula for `∂u^α/∂x^i` along a local Riemann `k`-wave solution:
`coordDeriv u x i α = ∑ ℓ, ∑ j, (φ(x)⁻¹)^ℓ_j λ^j_i(u(x)) (∂f^α/∂r^ℓ)(r(x, u(x)))`. -/
theorem coordDeriv_entry_of_satisfiesKWaveEq_nhds {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (hu_eq : u =ᶠ[𝓝 x] fun y ↦ f (riemannInvariants lam y (u y)))
    (hu : DifferentiableAt ℝ u x) (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariants lam x (u x)))
    (hphi : IsUnit (phiMatrix lam f x (u x))) (i : Fin p) (α : Fin q) :
    coordDeriv u x i α =
      ∑ ℓ : Fin k, ∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j * lam j (u x) i *
        coordDeriv (fun r ↦ f r α) (riemannInvariants lam x (u x)) ℓ := by
  rw [coordDeriv_of_satisfiesKWaveEq_nhds hu_eq hu hlam hf hphi i, Finset.sum_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [Pi.smul_apply, smul_eq_mul, coordDeriv_pi_apply hf ℓ α, Finset.sum_mul]

/-- Open-domain tangent-map formula for a solution satisfying `SatisfiesKWaveEq lam f u E` on an
open set `E`. -/
theorem coordDeriv_of_satisfiesKWaveEq {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)}
    (hE : IsOpen E) (hwave : SatisfiesKWaveEq lam f u E) {x : Fin p → ℝ} (hx : x ∈ E)
    (hu : DifferentiableAt ℝ u x) (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariants lam x (u x)))
    (hphi : IsUnit (phiMatrix lam f x (u x))) (i : Fin p) (α : Fin q) :
    coordDeriv (fun y ↦ u y α) x i =
      ∑ ℓ : Fin k, ∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j * lam j (u x) i *
        coordDeriv (fun r ↦ f r α) (riemannInvariants lam x (u x)) ℓ := by
  rw [satisfiesKWaveEq_iff] at hwave
  rw [← coordDeriv_pi_apply hu i α]
  exact coordDeriv_entry_of_satisfiesKWaveEq_nhds
    (Filter.eventually_of_mem (hE.mem_nhds hx) hwave) hu hlam hf hphi i α

/-! ### Differential rank bound for Riemann `k`-waves -/

/-- The rank of the Fréchet derivative `fderiv ℝ u x` of any local Riemann `k`-wave solution is
at most `k`. -/
theorem finrank_range_fderiv_le_of_satisfiesKWaveEq_nhds {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (hu_eq : u =ᶠ[𝓝 x] fun y ↦ f (riemannInvariants lam y (u y)))
    (hu : DifferentiableAt ℝ u x) (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariants lam x (u x))) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ u x).toLinearMap) ≤ k := by
  let ρ : (Fin p → ℝ) → (Fin k → ℝ) := fun y ↦ riemannInvariants lam y (u y)
  have hρ : DifferentiableAt ℝ ρ x := differentiableAt_riemannInvariants_comp hu hlam
  have hu_eq' : u =ᶠ[𝓝 x] f ∘ ρ := hu_eq
  have hfd : fderiv ℝ u x = (fderiv ℝ f (ρ x)).comp (fderiv ℝ ρ x) := by
    rw [hu_eq'.fderiv_eq]; exact fderiv_comp x hf hρ
  have hsub : LinearMap.range (fderiv ℝ u x).toLinearMap ≤
      LinearMap.range (fderiv ℝ f (ρ x)).toLinearMap := by
    rw [hfd]; rintro _ ⟨v, rfl⟩; exact ⟨fderiv ℝ ρ x v, rfl⟩
  calc
    Module.finrank ℝ (LinearMap.range (fderiv ℝ u x).toLinearMap)
        ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ f (ρ x)).toLinearMap) :=
          Submodule.finrank_mono hsub
    _ ≤ Module.finrank ℝ (Fin k → ℝ) :=
          LinearMap.finrank_range_le (fderiv ℝ f (ρ x)).toLinearMap
    _ = k := Module.finrank_fin_fun (R := ℝ)

/-- Open-domain differential rank bound: on an open set `E`, any differentiable solution of
`SatisfiesKWaveEq lam f u E` has differential rank at most `k` at every point `x ∈ E`. -/
theorem finrank_range_fderiv_le_of_satisfiesKWaveEq {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)}
    (hE : IsOpen E) (hwave : SatisfiesKWaveEq lam f u E) {x : Fin p → ℝ} (hx : x ∈ E)
    (hu : DifferentiableAt ℝ u x) (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariants lam x (u x))) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ u x).toLinearMap) ≤ k := by
  rw [satisfiesKWaveEq_iff] at hwave
  exact finrank_range_fderiv_le_of_satisfiesKWaveEq_nhds
    (Filter.eventually_of_mem (hE.mem_nhds hx) hwave) hu hlam hf

/-! ### Orthogonal space-shear vector fields and invariance of the solution graph -/

/-- Directional annihilation in vector form: if `xi` is orthogonal to all `k` wave covectors
`lam j (u x)` (`∑ i, lam j (u x) i * xi (u x) i = 0`), then the directional derivative
`∑ i, xi (u x) i • coordDeriv u x i` of a local Riemann `k`-wave vanishes. -/
theorem sum_smul_coordDeriv_eq_zero_of_waveOrthogonal {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {xi : (Fin q → ℝ) → (Fin p → ℝ)} {x : Fin p → ℝ}
    (hu_eq : u =ᶠ[𝓝 x] fun y ↦ f (riemannInvariants lam y (u y)))
    (hu : DifferentiableAt ℝ u x) (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariants lam x (u x)))
    (hphi : IsUnit (phiMatrix lam f x (u x)))
    (horth : ∀ j : Fin k, ∑ i : Fin p, lam j (u x) i * xi (u x) i = 0) :
    ∑ i : Fin p, xi (u x) i • coordDeriv u x i = 0 := by
  calc
    ∑ i : Fin p, xi (u x) i • coordDeriv u x i
        = ∑ i : Fin p, ∑ ℓ : Fin k,
            (xi (u x) i * ∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j * lam j (u x) i) •
              coordDeriv f (riemannInvariants lam x (u x)) ℓ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [coordDeriv_of_satisfiesKWaveEq_nhds hu_eq hu hlam hf hphi i, Finset.smul_sum]
          exact Finset.sum_congr rfl fun ℓ _ ↦ smul_smul _ _ _
    _ = ∑ ℓ : Fin k, (∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j *
          (∑ i : Fin p, lam j (u x) i * xi (u x) i)) •
            coordDeriv f (riemannInvariants lam x (u x)) ℓ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [← Finset.sum_smul]
          congr 1
          calc
            ∑ i : Fin p, xi (u x) i * ∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j * lam j (u x) i
                = ∑ i : Fin p, ∑ j : Fin k,
                    (phiMatrix lam f x (u x))⁻¹ ℓ j * (lam j (u x) i * xi (u x) i) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = ∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j *
                  (∑ i : Fin p, lam j (u x) i * xi (u x) i) := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 0 := Finset.sum_eq_zero fun ℓ _ ↦ by
          have h0 : ∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j *
              (∑ i : Fin p, lam j (u x) i * xi (u x) i) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [horth j, mul_zero]
          rw [h0, zero_smul]

/-- Componentwise directional annihilation for an indexed family of wave-orthogonal vector fields
`xi a` (such as `a : Fin (p - k)`): `∑ i, xi a (u x) i * coordDeriv (fun y ↦ u y α) x i = 0`. -/
theorem sum_mul_coordDeriv_eq_zero_of_waveOrthogonal {p q k : ℕ} {ι : Type*}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {xi : ι → (Fin q → ℝ) → (Fin p → ℝ)} {x : Fin p → ℝ}
    (hu_eq : u =ᶠ[𝓝 x] fun y ↦ f (riemannInvariants lam y (u y)))
    (hu : DifferentiableAt ℝ u x) (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariants lam x (u x)))
    (hphi : IsUnit (phiMatrix lam f x (u x))) (a : ι)
    (horth : ∀ j : Fin k, ∑ i : Fin p, lam j (u x) i * xi a (u x) i = 0) (α : Fin q) :
    ∑ i : Fin p, xi a (u x) i * coordDeriv (fun y ↦ u y α) x i = 0 := by
  have hα :=
    congrFun (sum_smul_coordDeriv_eq_zero_of_waveOrthogonal hu_eq hu hlam hf hphi horth) α
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hα
  simpa only [← coordDeriv_pi_apply hu _ α] using hα

/-- Infinitesimal symmetry invariance of the solution graph `{(x, u x) | x ∈ E}` under any family
of horizontal space-shear vector fields `X_a = spaceShearField (xi a)` orthogonal to the wave
covectors `lam`. -/
theorem isGraphTangentOn_of_waveOrthogonal {p q k : ℕ} {ι : Type*}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {xi : ι → (Fin q → ℝ) → (Fin p → ℝ)}
    {E : Set (Fin p → ℝ)} (hE : IsOpen E) (hwave : SatisfiesKWaveEq lam f u E)
    (hu : ∀ x ∈ E, DifferentiableAt ℝ u x)
    (hlam : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : ∀ x ∈ E, DifferentiableAt ℝ f (riemannInvariants lam x (u x)))
    (hphi : ∀ x ∈ E, IsUnit (phiMatrix lam f x (u x)))
    (horth : ∀ x ∈ E, ∀ a : ι, ∀ j : Fin k, ∑ i : Fin p, lam j (u x) i * xi a (u x) i = 0)
    (a : ι) :
    IsGraphTangentOn (spaceShearField (xi a)) u E := by
  rw [isGraphTangentOn_spaceShearField_iff]
  rw [satisfiesKWaveEq_iff] at hwave
  exact fun x hx ↦ ⟨hu x hx, sum_smul_coordDeriv_eq_zero_of_waveOrthogonal
    (Filter.eventually_of_mem (hE.mem_nhds hx) hwave)
    (hu x hx) (hlam x hx) (hf x hx) (hphi x hx) (horth x hx a)⟩

/-- Exact first-integral invariance of the linear Riemann invariants along any horizontal
space-shear ray `t ↦ (x₀ + t • xi u₀, u₀)` when `xi u₀` is orthogonal to `lam`. -/
theorem riemannInvariants_affineLine_of_waveOrthogonal {p q k : ℕ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {xi : (Fin q → ℝ) → (Fin p → ℝ)}
    (x₀ : Fin p → ℝ) (u₀ : Fin q → ℝ)
    (horth : ∀ j : Fin k, ∑ i : Fin p, lam j u₀ i * xi u₀ i = 0) (t : ℝ) :
    riemannInvariants lam (x₀ + t • xi u₀) u₀ = riemannInvariants lam x₀ u₀ := by
  ext j
  simp only [riemannInvariants_apply, riemannInvariant_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have hzero : ∑ i : Fin p, lam j u₀ i * (t * xi u₀ i) = 0 := by
    calc
      ∑ i : Fin p, lam j u₀ i * (t * xi u₀ i)
          = t * ∑ i : Fin p, lam j u₀ i * xi u₀ i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [horth j, mul_zero]
  rw [hzero, add_zero]

/-- Every affine horizontal ray `t ↦ (x₀ + (t - t₀) • xi u₀, u₀)` is an exact autonomous integral
curve of `spaceShearField xi`. -/
theorem hasDerivAt_affineLine_spaceShearField {p q : ℕ} (xi : (Fin q → ℝ) → (Fin p → ℝ))
    (x₀ : Fin p → ℝ) (u₀ : Fin q → ℝ) (t₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (x₀ + (s - t₀) • xi u₀, u₀))
      (spaceShearField xi (x₀ + (t - t₀) • xi u₀, u₀)) t := by
  rw [spaceShearField_apply]
  have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + (s - t₀) • xi u₀) (xi u₀) t := by
    simpa using (((hasDerivAt_id t).sub_const t₀).smul_const (xi u₀)).const_add x₀
  exact h1.prodMk (hasDerivAt_const t u₀)

private lemma eq_of_hasDerivAt_zero_on_convex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → F} (hg : ∀ r ∈ I, HasDerivAt g 0 r)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) : g t = g t₀ := by
  by_cases htt₀ : t = t₀
  · rw [htt₀]
  · let J : Set ℝ := Set.Icc (min t t₀) (max t t₀)
    have hJI : J ⊆ I :=
      hI.ordConnected.out (min_rec' (· ∈ I) ht ht₀) (max_rec' (· ∈ I) ht ht₀)
    have huniq : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (min_lt_max.mpr htt₀)
    exact (convex_Icc (min t t₀) (max t t₀)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun r hr ↦ (hg r (hJI hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        have hf : HasFDerivWithinAt g (0 : ℝ →L[ℝ] F) J r := by
          simpa using (hg r (hJI hr)).hasFDerivAt.hasFDerivWithinAt
        exact hf.fderivWithin (huniq r hr))
      ⟨min_le_left t t₀, le_max_left t t₀⟩ ⟨min_le_right t t₀, le_max_right t t₀⟩

/-- Characterization of autonomous integral curves of `spaceShearField xi` on a convex time
interval `I`: every integral curve moves with constant state `(γ t₀).2` along the straight line
`(γ t₀).1 + (t - t₀) • xi (γ t₀).2`. -/
theorem eq_affineLine_of_integralCurve_spaceShearField {p q : ℕ}
    {xi : (Fin q → ℝ) → (Fin p → ℝ)} {I : Set ℝ} (hI : Convex ℝ I)
    {γ : ℝ → (Fin p → ℝ) × (Fin q → ℝ)}
    (hγ : ∀ t ∈ I, HasDerivAt γ (spaceShearField xi (γ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {t : ℝ} (ht : t ∈ I) :
    γ t = ((γ t₀).1 + (t - t₀) • xi (γ t₀).2, (γ t₀).2) := by
  have hu_const : ∀ s ∈ I, (γ s).2 = (γ t₀).2 := fun s hs ↦
    eq_of_hasDerivAt_zero_on_convex hI (fun r hr ↦ by
      have h2 : HasDerivAt (fun τ ↦ (γ τ).2) (spaceShearField xi (γ r)).2 r := (hγ r hr).snd
      rwa [spaceShearField_snd] at h2) ht₀ hs
  have hconst := eq_of_hasDerivAt_zero_on_convex hI
    (g := fun τ ↦ (γ τ).1 - ((γ t₀).1 + (τ - t₀) • xi (γ t₀).2)) (fun r hr ↦ by
      have h1 : HasDerivAt (fun τ ↦ (γ τ).1) (xi (γ t₀).2) r := by
        have hfst : HasDerivAt (fun τ ↦ (γ τ).1) (spaceShearField xi (γ r)).1 r := (hγ r hr).fst
        rwa [spaceShearField_fst, hu_const r hr] at hfst
      have h2 : HasDerivAt (fun τ : ℝ ↦ (γ t₀).1 + (τ - t₀) • xi (γ t₀).2) (xi (γ t₀).2) r := by
        simpa using (((hasDerivAt_id r).sub_const t₀).smul_const (xi (γ t₀).2)).const_add (γ t₀).1
      have hsub := h1.sub h2
      rwa [sub_self, Pi.sub_def] at hsub) ht₀ ht
  simp only [sub_self, zero_smul, add_zero] at hconst
  exact Prod.ext (sub_eq_zero.mp hconst) (hu_const t ht)

/-- Finite-time autonomous ODE flow invariance of the graph `{(x, u x) | x ∈ E}` under a `C^1`
horizontal space-shear field `spaceShearField xi`: if `u` is `C^1` on an open set `E` with
`IsGraphTangentOn (spaceShearField xi) u E`, then every autonomous integral curve `γ` of
`spaceShearField xi` on a convex interval `I` with `(γ t).1 ∈ E` that starts on the graph at
`t₀ ∈ I` stays on the graph for all `t ∈ I`. -/
theorem mem_graph_of_autonomousIntegralCurve_spaceShearField {p q : ℕ}
    {xi : (Fin q → ℝ) → (Fin p → ℝ)} (hxi : ContDiff ℝ 1 xi)
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)}
    (hE : IsOpen E) (hu : ContDiffOn ℝ 1 u E) (htan : IsGraphTangentOn (spaceShearField xi) u E)
    {I : Set ℝ} (hI : Convex ℝ I) {γ : ℝ → (Fin p → ℝ) × (Fin q → ℝ)}
    (hγE : ∀ t ∈ I, (γ t).1 ∈ E) (hγ : ∀ t ∈ I, HasDerivAt γ (spaceShearField xi (γ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hinit : (γ t₀).2 = u (γ t₀).1) {t : ℝ} (ht : t ∈ I) :
    (γ t).2 = u (γ t).1 := by
  by_cases htt₀ : t = t₀
  · rw [htt₀, hinit]
  · rw [isGraphTangentOn_iff] at htan
    let J : Set ℝ := Set.Icc (min t t₀) (max t t₀)
    have hJI : J ⊆ I :=
      hI.ordConnected.out (min_rec' (· ∈ I) ht ht₀) (max_rec' (· ∈ I) ht ht₀)
    have hJ_compact : IsCompact J := isCompact_Icc
    have hγ_cont : ContinuousOn γ J := fun s hs ↦ (hγ s (hJI hs)).continuousAt.continuousWithinAt
    have hu_cont : ContinuousOn (fun s ↦ u (γ s).1) J :=
      hu.continuousOn.comp (continuous_fst.comp_continuousOn hγ_cont) fun s hs ↦ hγE s (hJI hs)
    have hdu_cont : ContinuousOn (fun s ↦ fderiv ℝ u (γ s).1) J := by
      have hfderivE : ContinuousOn (fderiv ℝ u) E := fun x hx ↦
        ((hu.contDiffAt (hE.mem_nhds hx)).continuousAt_fderiv (by decide)).continuousWithinAt
      exact hfderivE.comp (continuous_fst.comp_continuousOn hγ_cont) fun s hs ↦ hγE s (hJI hs)
    obtain ⟨M, hM⟩ := hJ_compact.exists_bound_of_continuousOn hdu_cont
    obtain ⟨R₀, hR₀⟩ := hJ_compact.exists_bound_of_continuousOn (hu_cont.sub continuousOn_const)
    let R := max R₀ 0
    let B : Set (Fin q → ℝ) := Metric.closedBall (γ t₀).2 R
    obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (γ t₀).2 R).exists_bound_of_continuousOn
      (hxi.continuous_fderiv (by decide)).continuousOn
    let L := max L₀ 0
    let g : ℝ → (Fin q → ℝ) := fun s ↦ (γ s).2 - u (γ s).1
    let g' : ℝ → (Fin q → ℝ) := fun s ↦ -fderiv ℝ u (γ s).1 (xi (γ s).2)
    have hg_deriv : ∀ s ∈ J, HasDerivWithinAt g (g' s) J s := by
      intro s hs
      have hus : DifferentiableAt ℝ u (γ s).1 := (htan (γ s).1 (hγE s (hJI hs))).1
      have h1 : HasDerivAt (fun τ ↦ (γ τ).1) (xi (γ s).2) s := by
        have hfst : HasDerivAt (fun τ ↦ (γ τ).1) (spaceShearField xi (γ s)).1 s :=
          (hγ s (hJI hs)).fst
        rwa [spaceShearField_fst] at hfst
      have h2 : HasDerivAt (fun τ ↦ (γ τ).2) 0 s := by
        have hsnd : HasDerivAt (fun τ ↦ (γ τ).2) (spaceShearField xi (γ s)).2 s :=
          (hγ s (hJI hs)).snd
        rwa [spaceShearField_snd] at hsnd
      have hsub := h2.sub (hus.hasFDerivAt.comp_hasDerivAt s h1)
      rw [zero_sub, Pi.sub_def] at hsub
      exact hsub.hasDerivWithinAt
    have hbound : ∀ s ∈ J, ‖g' s‖ ≤ (max M 0 * L) * ‖g s‖ := by
      intro s hs
      have htan_s := (htan (γ s).1 (hγE s (hJI hs))).2
      simp only [spaceShearField_apply] at htan_s
      have hγs2 : (γ s).2 = (γ t₀).2 := by
        simpa using congrArg Prod.snd
          (eq_affineLine_of_integralCurve_spaceShearField hI hγ ht₀ (hJI hs))
      have huB : u (γ s).1 ∈ B := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (hR₀ s hs).trans (le_max_left R₀ 0)
      have hγB : (γ s).2 ∈ B := by rw [hγs2]; exact Metric.mem_closedBall_self (le_max_right R₀ 0)
      have hlip : ‖xi (u (γ s).1) - xi (γ s).2‖ ≤ L * ‖u (γ s).1 - (γ s).2‖ :=
        (convex_closedBall (γ t₀).2 R).norm_image_sub_le_of_norm_fderiv_le
          (fun v _ ↦ hxi.differentiable (by decide) v)
          (fun v hv ↦ (hL₀ v hv).trans (le_max_left L₀ 0)) hγB huB
      have hg'eq : g' s = fderiv ℝ u (γ s).1 (xi (u (γ s).1) - xi (γ s).2) := by
        rw [map_sub, htan_s, zero_sub]
      calc
        ‖g' s‖ = ‖fderiv ℝ u (γ s).1 (xi (u (γ s).1) - xi (γ s).2)‖ := by rw [hg'eq]
        _ ≤ ‖fderiv ℝ u (γ s).1‖ * ‖xi (u (γ s).1) - xi (γ s).2‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ max M 0 * (L * ‖u (γ s).1 - (γ s).2‖) :=
              mul_le_mul ((hM s hs).trans (le_max_left M 0)) hlip (norm_nonneg _)
                (le_max_right M 0)
        _ = (max M 0 * L) * ‖g s‖ := by rw [mul_assoc, norm_sub_rev]
    exact sub_eq_zero.mp (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      hg_deriv hbound ⟨min_le_right t t₀, le_max_right t t₀⟩ (sub_eq_zero.mpr hinit) t
      ⟨min_le_left t t₀, le_max_left t t₀⟩)

/-! ### Reduction of the hydrodynamic PDE system along a Riemann `k`-wave -/

/-- Vector-valued reduction of the hydrodynamic operator `∑ i, A i (u x) *ᵥ coordDeriv u x i`
along any local Riemann `k`-wave solution to a linear combination of characteristic wave pencils
acting on `coordDeriv f (riemannInvariants lam x (u x)) ℓ`. -/
theorem hydrodynamicSum_eq_reducedKWaveSum {p q k : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (hu_eq : u =ᶠ[𝓝 x] fun y ↦ f (riemannInvariants lam y (u y)))
    (hu : DifferentiableAt ℝ u x) (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariants lam x (u x)))
    (hphi : IsUnit (phiMatrix lam f x (u x))) :
    ∑ i : Fin p, A i (u x) *ᵥ coordDeriv u x i =
      ∑ ℓ : Fin k, ∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j •
        (wavePencil A (lam j) (u x) *ᵥ coordDeriv f (riemannInvariants lam x (u x)) ℓ) := by
  calc
    ∑ i : Fin p, A i (u x) *ᵥ coordDeriv u x i
        = ∑ i : Fin p, A i (u x) *ᵥ (∑ ℓ : Fin k,
            (∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j * lam j (u x) i) •
              coordDeriv f (riemannInvariants lam x (u x)) ℓ) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [coordDeriv_of_satisfiesKWaveEq_nhds hu_eq hu hlam hf hphi i]
    _ = ∑ ℓ : Fin k, ∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j •
          ∑ i : Fin p,
            lam j (u x) i • (A i (u x) *ᵥ coordDeriv f (riemannInvariants lam x (u x)) ℓ) := by
          simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.smul_sum]
    _ = ∑ ℓ : Fin k, ∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j •
          (wavePencil A (lam j) (u x) *ᵥ coordDeriv f (riemannInvariants lam x (u x)) ℓ) :=
          Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [wavePencil_mulVec]

/-- Componentwise reduction of `∑ i, ∑ α, A i (u x) β α * coordDeriv u x i α` along a local
Riemann `k`-wave solution. -/
theorem hydrodynamicSum_entry_eq_reducedKWaveSum {p q k : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ}
    (hu_eq : u =ᶠ[𝓝 x] fun y ↦ f (riemannInvariants lam y (u y)))
    (hu : DifferentiableAt ℝ u x) (hlam : ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : DifferentiableAt ℝ f (riemannInvariants lam x (u x)))
    (hphi : IsUnit (phiMatrix lam f x (u x))) (β : Fin q) :
    ∑ i : Fin p, ∑ α : Fin q, A i (u x) β α * coordDeriv u x i α =
      ∑ ℓ : Fin k, ∑ j : Fin k, ∑ i : Fin p, ∑ α : Fin q,
        (phiMatrix lam f x (u x))⁻¹ ℓ j * lam j (u x) i * A i (u x) β α *
          coordDeriv (fun r ↦ f r α) (riemannInvariants lam x (u x)) ℓ := by
  have hvec := congrFun (hydrodynamicSum_eq_reducedKWaveSum A hu_eq hu hlam hf hphi) β
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    wavePencil_entry, Finset.sum_mul, Finset.mul_sum] at hvec
  rw [hvec]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [coordDeriv_pi_apply hf ℓ α]
  ring

/-- Characterization of `SatisfiesHydrodynamicSystem A u E` for a Riemann `k`-wave on an open set
`E`: the PDE system `A^i(u) u_i = 0` holds if and only if the reduced wave-pencil combination
vanishes at every `x ∈ E`. -/
theorem satisfiesHydrodynamicSystem_iff_reducedKWaveEq {p q k : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)}
    (hE : IsOpen E) (hwave : SatisfiesKWaveEq lam f u E)
    (hu : ∀ x ∈ E, DifferentiableAt ℝ u x)
    (hlam : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : ∀ x ∈ E, DifferentiableAt ℝ f (riemannInvariants lam x (u x)))
    (hphi : ∀ x ∈ E, IsUnit (phiMatrix lam f x (u x))) :
    SatisfiesHydrodynamicSystem A u E ↔
      ∀ x ∈ E, ∑ ℓ : Fin k, ∑ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j •
        (wavePencil A (lam j) (u x) *ᵥ coordDeriv f (riemannInvariants lam x (u x)) ℓ) = 0 := by
  rw [satisfiesHydrodynamicSystem_iff]
  rw [satisfiesKWaveEq_iff] at hwave
  refine forall₂_congr fun x hx ↦ ?_
  have hu_eq := Filter.eventually_of_mem (hE.mem_nhds hx) hwave
  rw [hydrodynamicSum_eq_reducedKWaveSum A hu_eq (hu x hx) (hlam x hx) (hf x hx) (hphi x hx)]
  exact and_iff_right (hu x hx)

/-- Sufficient condition for a Riemann `k`-wave on an open set `E` to solve the hydrodynamic PDE
system: if each reduced wave-pencil term vanishes at every `x ∈ E`, then
`SatisfiesHydrodynamicSystem A u E` holds. -/
theorem satisfiesHydrodynamicSystem_of_waveRelation_coordDeriv {p q k : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)} {f : (Fin k → ℝ) → (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)}
    (hE : IsOpen E) (hwave : SatisfiesKWaveEq lam f u E)
    (hu : ∀ x ∈ E, DifferentiableAt ℝ u x)
    (hlam : ∀ x ∈ E, ∀ s : Fin k, DifferentiableAt ℝ (lam s) (u x))
    (hf : ∀ x ∈ E, DifferentiableAt ℝ f (riemannInvariants lam x (u x)))
    (hphi : ∀ x ∈ E, IsUnit (phiMatrix lam f x (u x)))
    (hker : ∀ x ∈ E, ∀ ℓ j : Fin k, (phiMatrix lam f x (u x))⁻¹ ℓ j •
      (wavePencil A (lam j) (u x) *ᵥ coordDeriv f (riemannInvariants lam x (u x)) ℓ) = 0) :
    SatisfiesHydrodynamicSystem A u E := by
  rw [satisfiesHydrodynamicSystem_iff_reducedKWaveEq A hE hwave hu hlam hf hphi]
  exact fun x hx ↦ Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun j _ ↦ hker x hx ℓ j

end Papers.arxiv_2108_04767
