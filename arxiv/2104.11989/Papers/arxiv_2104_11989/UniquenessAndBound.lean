module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastranj, "Lie symmetries of a third
   order PDE system", arXiv:2104.11989, https://arxiv.org/abs/2104.11989. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11989.ThirdOrderPartials
public import Papers.arxiv_2104_11989.MaximalSystem
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All-Order Taylor Determination, Global Uniqueness (Theorem 1), and Sharp 10D Bound

Formalizes the remainder of Section 2 and the Abstract of Reza Dastranj, *"Lie symmetries of a
third order PDE system"*, `arXiv:2104.11989` (2021):

1. All-order determination of partial derivatives (`LieSymm.tex` L550–551) via inductive higher
   Pfaffian operators `higherPfaffian` for `iteratedFDeriv ℝ n (initialTaylorCoeffs V) p`, and
   consequences for `(ξ, τ, φ)`.
2. Global uniqueness (`Theorem 1`, ``, L203–208, 550–552) on any connected open domain
   `Ω ⊆ BasePt` via Grönwall uniqueness along line segments in balls and a clopen propagation
   argument, plus the analytic power-series proof on `Ω`.
3. Dimension upper bound (`Abstract` L158): `Module.finrank ℝ ≤ 10` for the symmetry algebra
   restricted to any nonempty connected open `Ω`, and directly for `symmetrySubmodule S` when
   `Ω = Set.univ`.
4. Sharpness and complete characterization of the maximal system `(S_m)` (`L554–583`):
   `Module.finrank ℝ (symmetrySubmodule maximalSystem) = 10`, full surjectivity onto the
   10-parameter family `(272)`, `Submodule.span ℝ (Set.range maximalBasis)` equality, Lie-bracket
   closure on `symmetrySubmodule maximalSystem`, and `Module.finrank ℂ = 10` for `(273)`.

## Main declarations

- `ThirdOrderCRSystem.higherPfaffian`, `contDiffOn_higherPfaffian`,
  `iteratedFDeriv_initialTaylorCoeffs_eq`, `iteratedFDeriv_eq_of_initialTaylorCoeffs_eq`:
  all-order Taylor coefficient determination by `C(p)`.
- `ThirdOrderCRSystem.initialTaylorCoeffs_eq_zero_on`,
  `uniqueness_of_initialTaylorCoeffs_eq`, `eq_of_initialTaylorCoeffs_eq_univ`,
  `analytic_initialTaylorCoeffs_eq_zero_on`: Theorem 1 (``).
- `ThirdOrderCRSystem.symmRestrictMap`, `symmRestrictSubmodule`,
  `finrank_symmRestrictSubmodule_le_ten`, `finrank_symmetrySubmodule_le_ten`: 10D bound.
- `finrank_maximalSymmetrySubmodule`, `isInfinitesimalSymmetryOn_maximal_iff`,
  `mem_symmetrySubmodule_maximal_iff_mem_span`, `lieBracket_mem_symmetrySubmodule_maximal`,
  `finrank_complexMaximalBasis_span`: precision of the 10-dimensional bound on `(S_m)`.

## Source correspondence

- `LieSymm.tex`:
  - Abstract (L157–159): `finrank_symmRestrictSubmodule_le_ten`,
    `finrank_symmetrySubmodule_le_ten`, `finrank_maximalSymmetrySubmodule`.
  - Theorem 1 (``, L203–208) and chain-rule conclusion (L550–552):
    `higherPfaffian`, `iteratedFDeriv_initialTaylorCoeffs_eq`,
    `uniqueness_of_initialTaylorCoeffs_eq`, `eq_of_initialTaylorCoeffs_eq_univ`,
    `analytic_initialTaylorCoeffs_eq_zero_on`.
  - Sharpness `(S_m)` (L554–583): `finrank_maximalSymmetrySubmodule`,
    `isInfinitesimalSymmetryOn_maximal_iff`, `lieBracket_mem_symmetrySubmodule_maximal`,
    `finrank_complexMaximalBasis_span`.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2104_11989

/-! ### 1. All-order partial derivative determination from `C(x, y, u)` -/

namespace ThirdOrderCRSystem

variable {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω)

private noncomputable def higherPfaffianStep (n : ℕ)
    (P : BasePt → (Fin 10 → ℝ) →L[ℝ] (BasePt [×n]→L[ℝ] (Fin 10 → ℝ))) (p : BasePt) :
    (Fin 10 → ℝ) →L[ℝ] (BasePt [×(n + 1)]→L[ℝ] (Fin 10 → ℝ)) :=
  let currySymm : (BasePt →L[ℝ] (BasePt [×n]→L[ℝ] (Fin 10 → ℝ))) →L[ℝ]
      (BasePt [×(n + 1)]→L[ℝ] (Fin 10 → ℝ)) :=
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) ↦ BasePt) (Fin 10 → ℝ)).symm.toLinearIsometry.toContinuousLinearMap
  let compOp : (BasePt →L[ℝ] (Fin 10 → ℝ)) →L[ℝ]
      (BasePt →L[ℝ] (BasePt [×n]→L[ℝ] (Fin 10 → ℝ))) :=
    ContinuousLinearMap.compL ℝ BasePt (Fin 10 → ℝ) (BasePt [×n]→L[ℝ] (Fin 10 → ℝ)) (P p)
  let term1 : (Fin 10 → ℝ) →L[ℝ] (BasePt →L[ℝ] (BasePt [×n]→L[ℝ] (Fin 10 → ℝ))) :=
    compOp.comp (S.pfaffianFDeriv p)
  let term2 : (Fin 10 → ℝ) →L[ℝ] (BasePt →L[ℝ] (BasePt [×n]→L[ℝ] (Fin 10 → ℝ))) :=
    (fderiv ℝ P p).flip
  currySymm.comp (term1 + term2)

/-- Inductive `n`-th order `ℝ`-linear operator `C(p) ↦ D^n C(p)` generated by the closed
Pfaffian system `pfaffianFDeriv`. -/
noncomputable def higherPfaffian :
    (n : ℕ) → BasePt → (Fin 10 → ℝ) →L[ℝ] (BasePt [×n]→L[ℝ] (Fin 10 → ℝ))
  | 0, _ => (continuousMultilinearCurryFin0 ℝ BasePt
      (Fin 10 → ℝ)).symm.toLinearIsometry.toContinuousLinearMap
  | n + 1, p => S.higherPfaffianStep n (higherPfaffian n) p

theorem contDiffOn_higherPfaffian (hΩ : IsOpen Ω) (n : ℕ) :
    ContDiffOn ℝ ∞ (S.higherPfaffian n) Ω := by
  induction n with
  | zero => exact contDiffOn_const
  | succ n ih =>
    let compLCLM : ((Fin 10 → ℝ) →L[ℝ] (BasePt [×n]→L[ℝ] (Fin 10 → ℝ))) →L[ℝ]
        ((BasePt →L[ℝ] (Fin 10 → ℝ)) →L[ℝ]
          (BasePt →L[ℝ] (BasePt [×n]→L[ℝ] (Fin 10 → ℝ)))) :=
      ContinuousLinearMap.compL ℝ BasePt (Fin 10 → ℝ) (BasePt [×n]→L[ℝ] (Fin 10 → ℝ))
    let flipLCLM : (BasePt →L[ℝ] (Fin 10 → ℝ) →L[ℝ] (BasePt [×n]→L[ℝ] (Fin 10 → ℝ))) →L[ℝ]
        ((Fin 10 → ℝ) →L[ℝ] BasePt →L[ℝ] (BasePt [×n]→L[ℝ] (Fin 10 → ℝ))) :=
      (ContinuousLinearMap.flipₗᵢ ℝ BasePt (Fin 10 → ℝ)
        (BasePt [×n]→L[ℝ] (Fin 10 → ℝ))).toLinearIsometry.toContinuousLinearMap
    have hcompOp : ContDiffOn ℝ ∞ (fun p ↦ compLCLM (S.higherPfaffian n p)) Ω :=
      contDiffOn_const.clm_apply ih
    have hterm1 : ContDiffOn ℝ ∞
        (fun p ↦ (compLCLM (S.higherPfaffian n p)).comp (S.pfaffianFDeriv p)) Ω :=
      hcompOp.clm_comp (S.contDiffOn_pfaffianFDeriv hΩ)
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (S.higherPfaffian n)) Ω :=
      ih.fderiv_of_isOpen hΩ (le_refl _)
    have hterm2 : ContDiffOn ℝ ∞ (fun p ↦ flipLCLM (fderiv ℝ (S.higherPfaffian n) p)) Ω :=
      contDiffOn_const.clm_apply hfd
    have hsum : ContDiffOn ℝ ∞ (fun p ↦
        (compLCLM (S.higherPfaffian n p)).comp (S.pfaffianFDeriv p) +
          flipLCLM (fderiv ℝ (S.higherPfaffian n) p)) Ω :=
      hterm1.add hterm2
    exact contDiffOn_const.clm_comp hsum

/-- All-order determination of `iteratedFDeriv ℝ n (initialTaylorCoeffs V) p` in terms of
`initialTaylorCoeffs V p` (`LieSymm.tex` lines 550–551). -/
theorem iteratedFDeriv_initialTaylorCoeffs_eq (hΩ : IsOpen Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : IsInfinitesimalSymmetryOn S V)
    (n : ℕ) {p : BasePt} (hp : p ∈ Ω) :
    iteratedFDeriv ℝ n (initialTaylorCoeffs V) p =
      S.higherPfaffian n p (initialTaylorCoeffs V p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hev : (fun q ↦ iteratedFDeriv ℝ n (initialTaylorCoeffs V) q) =ᶠ[𝓝 p]
        fun q ↦ S.higherPfaffian n q (initialTaylorCoeffs V q) :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) fun q hq ↦ ih hq
    have hP_at : ContDiffAt ℝ ∞ (S.higherPfaffian n) p :=
      (S.contDiffOn_higherPfaffian hΩ n).contDiffAt (hΩ.mem_nhds hp)
    have hC_at : ContDiffAt ℝ ∞ (initialTaylorCoeffs V) p :=
      (contDiff_pi.mpr fun i ↦ contDiff_initialTaylorCoeffs hV.1 i).contDiffAt
    have hdP : HasFDerivAt (S.higherPfaffian n) (fderiv ℝ (S.higherPfaffian n) p) p :=
      (hP_at.differentiableAt (by simp)).hasFDerivAt
    have hdC : HasFDerivAt (initialTaylorCoeffs V)
        (S.pfaffianFDeriv p (initialTaylorCoeffs V p)) p := by
      have hd := (hC_at.differentiableAt (by simp)).hasFDerivAt
      rwa [S.fderiv_initialTaylorCoeffs_eq_pfaffian hΩ hV hp] at hd
    have hprod := hdP.clm_apply hdC
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq, hprod.fderiv]
    ext m
    simp only [higherPfaffian, higherPfaffianStep, ContinuousLinearMap.comp_apply,
      add_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, continuousMultilinearCurryLeftEquiv_symm_apply,
      ContinuousLinearMap.compL_apply]

private lemma iteratedFDeriv_proj_initialTaylorCoeffs (hΩ : IsOpen Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : IsInfinitesimalSymmetryOn S V)
    (n : ℕ) {p : BasePt} (hp : p ∈ Ω) (i : Fin 10) :
    iteratedFDeriv ℝ n (fun q ↦ initialTaylorCoeffs V q i) p =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ)
        i).compContinuousMultilinearMap (S.higherPfaffian n p (initialTaylorCoeffs V p)) := by
  let proj : (Fin 10 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ) i
  have hcomp : (fun q ↦ initialTaylorCoeffs V q i) = proj ∘ initialTaylorCoeffs V := rfl
  have hC : ContDiffAt ℝ ∞ (initialTaylorCoeffs V) p :=
    (contDiff_pi.mpr fun j ↦ contDiff_initialTaylorCoeffs hV.1 j).contDiffAt
  rw [hcomp, proj.iteratedFDeriv_comp_left hC (by simp),
    S.iteratedFDeriv_initialTaylorCoeffs_eq hΩ hV n hp]

/-- All `n`-th order Fréchet derivatives of `ξ` on `Ω` are determined by `C(p)`. -/
theorem iteratedFDeriv_xiOf_eq (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) (n : ℕ) {p : BasePt} (hp : p ∈ Ω) :
    iteratedFDeriv ℝ n (xiOf V) p =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ)
        0).compContinuousMultilinearMap (S.higherPfaffian n p (initialTaylorCoeffs V p)) :=
  S.iteratedFDeriv_proj_initialTaylorCoeffs hΩ hV n hp 0

/-- All `n`-th order Fréchet derivatives of `τ` on `Ω` are determined by `C(p)`. -/
theorem iteratedFDeriv_tauOf_eq (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) (n : ℕ) {p : BasePt} (hp : p ∈ Ω) :
    iteratedFDeriv ℝ n (tauOf V) p =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ)
        1).compContinuousMultilinearMap (S.higherPfaffian n p (initialTaylorCoeffs V p)) :=
  S.iteratedFDeriv_proj_initialTaylorCoeffs hΩ hV n hp 1

/-- All `n`-th order Fréchet derivatives of `φ` on `Ω` are determined by `C(p)`. -/
theorem iteratedFDeriv_phiOf_eq (hΩ : IsOpen Ω) {V : Manifold.ScalarPdeVectorField 2}
    (hV : IsInfinitesimalSymmetryOn S V) (n : ℕ) {p : BasePt} (hp : p ∈ Ω) :
    iteratedFDeriv ℝ n (phiOf V) p =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 ↦ ℝ)
        2).compContinuousMultilinearMap (S.higherPfaffian n p (initialTaylorCoeffs V p)) :=
  S.iteratedFDeriv_proj_initialTaylorCoeffs hΩ hV n hp 2

/-- If two infinitesimal symmetries of `(S)` have equal initial Taylor coefficients at one point
`p ∈ Ω`, then all derivatives of all orders of `C`, `ξ`, `τ`, and `φ` agree at `p`. -/
theorem iteratedFDeriv_eq_of_initialTaylorCoeffs_eq (hΩ : IsOpen Ω)
    {V W : Manifold.ScalarPdeVectorField 2} (hV : IsInfinitesimalSymmetryOn S V)
    (hW : IsInfinitesimalSymmetryOn S W) {p : BasePt} (hp : p ∈ Ω)
    (heq : initialTaylorCoeffs V p = initialTaylorCoeffs W p) (n : ℕ) :
    iteratedFDeriv ℝ n (initialTaylorCoeffs V) p =
        iteratedFDeriv ℝ n (initialTaylorCoeffs W) p ∧
      iteratedFDeriv ℝ n (xiOf V) p = iteratedFDeriv ℝ n (xiOf W) p ∧
      iteratedFDeriv ℝ n (tauOf V) p = iteratedFDeriv ℝ n (tauOf W) p ∧
      iteratedFDeriv ℝ n (phiOf V) p = iteratedFDeriv ℝ n (phiOf W) p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [S.iteratedFDeriv_initialTaylorCoeffs_eq hΩ hV n hp,
      S.iteratedFDeriv_initialTaylorCoeffs_eq hΩ hW n hp, heq]
  · rw [S.iteratedFDeriv_xiOf_eq hΩ hV n hp, S.iteratedFDeriv_xiOf_eq hΩ hW n hp, heq]
  · rw [S.iteratedFDeriv_tauOf_eq hΩ hV n hp, S.iteratedFDeriv_tauOf_eq hΩ hW n hp, heq]
  · rw [S.iteratedFDeriv_phiOf_eq hΩ hV n hp, S.iteratedFDeriv_phiOf_eq hΩ hW n hp, heq]

/-! ### 2. Global uniqueness (`Theorem 1`, ``) on connected open `Ω` -/

private lemma eq_zero_on_ball_of_pfaffian (hΩ : IsOpen Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : IsInfinitesimalSymmetryOn S V)
    {p : BasePt} {r : ℝ} (hr : 0 < r) (hball : Metric.ball p r ⊆ Ω)
    (hp0 : initialTaylorCoeffs V p = 0) :
    ∀ q ∈ Metric.ball p r, initialTaylorCoeffs V q = 0 := by
  intro q hq
  let γ : ℝ → BasePt := fun t ↦ p + t • (q - p)
  let f : ℝ → (Fin 10 → ℝ) := fun t ↦ initialTaylorCoeffs V (γ t)
  let f' : ℝ → (Fin 10 → ℝ) := fun t ↦ S.pfaffianFDeriv (γ t) (f t) (q - p)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ by
    have hseg : γ t = (1 - t) • p + t • q := by
      ext <;> simp [γ] <;> ring
    have hmem_seg : γ t ∈ segment ℝ p q := by
      rw [hseg]
      exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, rfl⟩
    exact hball ((convex_ball p r).segment_subset (Metric.mem_ball_self hr) hq hmem_seg)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hC_smooth : ContDiff ℝ ∞ (initialTaylorCoeffs V) :=
    contDiff_pi.mpr fun i ↦ contDiff_initialTaylorCoeffs hV.1 i
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (hC_smooth.continuous.comp hγ_cont).continuousOn
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (q - p) t := fun t ↦ by
    simpa [γ] using (hasDerivAt_const t p).fun_add ((hasDerivAt_id t).smul_const (q - p))
  have hf_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt f (f' t) (Set.Ici t) t := fun t ht ↦ by
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hdC : HasFDerivAt (initialTaylorCoeffs V)
        (S.pfaffianFDeriv (γ t) (f t)) (γ t) := by
      have hd := (hC_smooth.differentiable (by simp) (γ t)).hasFDerivAt
      rwa [S.fderiv_initialTaylorCoeffs_eq_pfaffian hΩ hV (hγ_mem t ht_icc)] at hd
    exact (hdC.comp_hasDerivAt t (hγ_deriv t)).hasDerivWithinAt
  have hnorm_cont : ContinuousOn (fun t ↦ ‖S.pfaffianFDeriv (γ t)‖) (Set.Icc 0 1) :=
    continuous_norm.comp_continuousOn ((S.contDiffOn_pfaffianFDeriv hΩ).continuousOn.comp
      hγ_cont.continuousOn hγ_mem)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hnorm_cont
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖f' t‖ ≤ (max K 0 * ‖q - p‖) * ‖f t‖ := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hK_le : ‖S.pfaffianFDeriv (γ t)‖ ≤ max K 0 :=
      (le_abs_self _).trans ((hK t ht_icc).trans (le_max_left _ _))
    calc
      ‖f' t‖ = ‖S.pfaffianFDeriv (γ t) (f t) (q - p)‖ := rfl
      _ ≤ ‖S.pfaffianFDeriv (γ t) (f t)‖ * ‖q - p‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖S.pfaffianFDeriv (γ t)‖ * ‖f t‖) * ‖q - p‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = (‖S.pfaffianFDeriv (γ t)‖ * ‖q - p‖) * ‖f t‖ := by ring
      _ ≤ (max K 0 * ‖q - p‖) * ‖f t‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _))
          (norm_nonneg _)
  have hf0 : f 0 = 0 := by simp [f, γ, hp0]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hf_cont hf_deriv hf0 hbound 1 ⟨zero_le_one, le_rfl⟩
  simpa [f, γ] using hzero

/-- Vanishing of `initialTaylorCoeffs V` at a single point `p₀ ∈ Ω` propagates throughout any
connected open set `Ω`. -/
theorem initialTaylorCoeffs_eq_zero_on (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : IsInfinitesimalSymmetryOn S V)
    {p₀ : BasePt} (hp₀ : p₀ ∈ Ω) (hzero : initialTaylorCoeffs V p₀ = 0) :
    ∀ p ∈ Ω, initialTaylorCoeffs V p = 0 := by
  let U₁ : Set BasePt := {p ∈ Ω | initialTaylorCoeffs V p = 0}
  let U₂ : Set BasePt := {p ∈ Ω | initialTaylorCoeffs V p ≠ 0}
  have hU₁ : IsOpen U₁ := Metric.isOpen_iff.mpr fun p hp ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ p hp.1
    exact ⟨r, hr, fun q hq ↦ ⟨hball hq, S.eq_zero_on_ball_of_pfaffian hΩ hV hr hball hp.2 q hq⟩⟩
  have hC_cont : Continuous (initialTaylorCoeffs V) :=
    continuous_pi fun i ↦ (contDiff_initialTaylorCoeffs hV.1 i).continuous
  have hU₂ : IsOpen U₂ := by
    have heq : U₂ = Ω ∩ (initialTaylorCoeffs V) ⁻¹' ({(0 : Fin 10 → ℝ)}ᶜ) := rfl
    rw [heq]
    exact hΩ.inter (isClosed_singleton.isOpen_compl.preimage hC_cont)
  have hsub : Ω ⊆ U₁ ∪ U₂ := fun p hp ↦ by
    by_cases h : initialTaylorCoeffs V p = 0
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨p₁, hp₁, hp₁_ne⟩ := hnot
  obtain ⟨r, -, hr1, hr2⟩ :=
    hΩc U₁ U₂ hU₁ hU₂ hsub ⟨p₀, hp₀, hp₀, hzero⟩ ⟨p₁, hp₁, hp₁, hp₁_ne⟩
  exact hr2.2 hr1.2

/-- Analytic power-series proof of uniqueness (`LieSymm.tex` lines 203–208, 550–552): if
`initialTaylorCoeffs V` is real-analytic on connected open `Ω` and vanishes at `p₀ ∈ Ω`, then
all Taylor derivatives at `p₀` vanish via `higherPfaffian`, so its power series is identically
zero on a neighborhood of `p₀`, hence on all of `Ω` by analytic continuation. -/
theorem analytic_initialTaylorCoeffs_eq_zero_on (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : IsInfinitesimalSymmetryOn S V)
    (hC : AnalyticOnNhd ℝ (initialTaylorCoeffs V) Ω)
    {p₀ : BasePt} (hp₀ : p₀ ∈ Ω) (hzero : initialTaylorCoeffs V p₀ = 0) :
    ∀ p ∈ Ω, initialTaylorCoeffs V p = 0 := by
  obtain ⟨F, r, hr⟩ := hC p₀ hp₀
  have hcoeff : ∀ (n : ℕ) (z : BasePt), F n (fun _ ↦ z) = 0 := fun n z ↦ by
    have hderiv : iteratedFDeriv ℝ n (initialTaylorCoeffs V) p₀ = 0 := by
      rw [S.iteratedFDeriv_initialTaylorCoeffs_eq hΩ hV n hp₀, hzero, map_zero]
    have hsum := hr.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin n ↦ z)
    rw [hderiv, zero_apply] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
    have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsm : (n.factorial : ℝ) • F n (fun _ ↦ z) = 0 := by
      rw [Nat.cast_smul_eq_nsmul ℝ]
      exact hsum.symm
    exact (smul_eq_zero_iff_right hne).mp hsm
  have hev : initialTaylorCoeffs V =ᶠ[𝓝 p₀] 0 := by
    refine Filter.eventually_of_mem (Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr.r_pos))
      fun q hq ↦ ?_
    have hsub := (hr.hasSum_sub hq).tsum_eq
    simp only [hcoeff, tsum_zero] at hsub
    exact hsub.symm
  exact fun p hp ↦ hC.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc hp₀ hev hp

/-- If `initialTaylorCoeffs V p₀ = 0` at one point `p₀ ∈ Ω` of a connected open domain `Ω`, then
`V = 0` throughout `Ω`. -/
theorem eqOn_zero_of_initialTaylorCoeffs_eq_zero (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {V : Manifold.ScalarPdeVectorField 2} (hV : IsInfinitesimalSymmetryOn S V)
    {p₀ : BasePt} (hp₀ : p₀ ∈ Ω) (hzero : initialTaylorCoeffs V p₀ = 0) :
    ∀ p ∈ Ω, xiOf V p = 0 ∧ tauOf V p = 0 ∧ phiOf V p = 0 := fun p hp ↦ by
  have hC := S.initialTaylorCoeffs_eq_zero_on hΩ hΩc hV hp₀ hzero p hp
  exact ⟨congrFun hC 0, congrFun hC 1, congrFun hC 2⟩

/-- **Theorem 1 (``, `LieSymm.tex` L203–208, 550–552)**: on a connected open domain
`Ω`, any infinitesimal Lie symmetry `V` of `(S)` is uniquely determined throughout `Ω` by its
ten initial Taylor coefficients `C(p₀)` at a single base point `p₀ ∈ Ω`. -/
theorem uniqueness_of_initialTaylorCoeffs_eq (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {V W : Manifold.ScalarPdeVectorField 2} (hV : IsInfinitesimalSymmetryOn S V)
    (hW : IsInfinitesimalSymmetryOn S W) {p₀ : BasePt} (hp₀ : p₀ ∈ Ω)
    (heq : initialTaylorCoeffs V p₀ = initialTaylorCoeffs W p₀) :
    ∀ p ∈ Ω, initialTaylorCoeffs V p = initialTaylorCoeffs W p ∧
      xiOf V p = xiOf W p ∧ tauOf V p = tauOf W p ∧ phiOf V p = phiOf W p := by
  have hdiff : V - W ∈ symmetrySubmodule S := sub_mem hV hW
  have h0 : initialTaylorCoeffs (V - W) p₀ = 0 := by
    have hlin := map_sub (initialTaylorCoeffsLinear S p₀) ⟨V, hV⟩ ⟨W, hW⟩
    change initialTaylorCoeffs (V - W) p₀ =
      initialTaylorCoeffs V p₀ - initialTaylorCoeffs W p₀ at hlin
    rw [hlin, heq, sub_self]
  intro p hp
  have hp_zero := S.initialTaylorCoeffs_eq_zero_on hΩ hΩc hdiff hp₀ h0 p hp
  have hlinp := map_sub (initialTaylorCoeffsLinear S p) ⟨V, hV⟩ ⟨W, hW⟩
  change initialTaylorCoeffs (V - W) p =
    initialTaylorCoeffs V p - initialTaylorCoeffs W p at hlinp
  have hC : initialTaylorCoeffs V p = initialTaylorCoeffs W p :=
    sub_eq_zero.mp (hlinp ▸ hp_zero)
  exact ⟨hC, congrFun hC 0, congrFun hC 1, congrFun hC 2⟩

/-- Global uniqueness on `Set.univ`: two infinitesimal symmetries of `(S)` on `BasePt` that share
the same 10 initial Taylor coefficients at one base point `p₀` are identically equal. -/
theorem eq_of_initialTaylorCoeffs_eq_univ (S : ThirdOrderCRSystem Set.univ)
    {V W : Manifold.ScalarPdeVectorField 2} (hV : IsInfinitesimalSymmetryOn S V)
    (hW : IsInfinitesimalSymmetryOn S W) (p₀ : BasePt)
    (heq : initialTaylorCoeffs V p₀ = initialTaylorCoeffs W p₀) : V = W := by
  have h := S.uniqueness_of_initialTaylorCoeffs_eq isOpen_univ isPreconnected_univ
    hV hW (Set.mem_univ p₀) heq
  ext z u i
  · fin_cases i
    · exact (h (z, u) (Set.mem_univ _)).2.1
    · exact (h (z, u) (Set.mem_univ _)).2.2.1
  · exact (h (z, u) (Set.mem_univ _)).2.2.2

/-! ### 3. Ten-dimensional upper bound (`Abstract` L158) -/

/-- Restriction map sending an infinitesimal symmetry `V ∈ symmetrySubmodule S` to its
`(ξ, τ, φ)` coordinate triple on `Ω`. -/
@[expose] noncomputable def symmRestrictMap :
    symmetrySubmodule S →ₗ[ℝ] (Ω → ℝ × ℝ × ℝ) where
  toFun V p := (xiOf V.1 p.1, tauOf V.1 p.1, phiOf V.1 p.1)
  map_add' V W := funext fun p ↦ by
    ext <;> simp [xiOf_add, tauOf_add, phiOf_add]
  map_smul' c V := funext fun p ↦ by
    ext <;> simp [xiOf_smul, tauOf_smul, phiOf_smul]

/-- The `ℝ`-vector space of restrictions `(ξ|_Ω, τ|_Ω, φ|_Ω)` of infinitesimal symmetries of `(S)`
to the domain `Ω`. -/
@[expose] noncomputable def symmRestrictSubmodule :
    Submodule ℝ (Ω → ℝ × ℝ × ℝ) :=
  LinearMap.range S.symmRestrictMap

lemma ker_symmRestrictMap_eq (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {p₀ : BasePt} (hp₀ : p₀ ∈ Ω) :
    LinearMap.ker S.symmRestrictMap = LinearMap.ker (initialTaylorCoeffsLinear S p₀) := by
  ext V
  simp only [LinearMap.mem_ker, initialTaylorCoeffsLinear_apply]
  constructor
  · intro hV
    have hξ : ∀ q ∈ Ω, xiOf V.1 q = 0 := fun q hq ↦
      congrArg Prod.fst (congrFun hV ⟨q, hq⟩)
    have hτ : ∀ q ∈ Ω, tauOf V.1 q = 0 := fun q hq ↦
      congrArg (fun r : ℝ × ℝ × ℝ ↦ r.2.1) (congrFun hV ⟨q, hq⟩)
    have hφ : ∀ q ∈ Ω, phiOf V.1 q = 0 := fun q hq ↦
      congrArg (fun r : ℝ × ℝ × ℝ ↦ r.2.2) (congrFun hV ⟨q, hq⟩)
    have hx_zero : ∀ {f : BasePt → ℝ}, (∀ q ∈ Ω, f q = 0) → partialX f p₀ = 0 := fun hf ↦ by
      rw [partialX_congr_open hΩ hf hp₀, partialX_const]
    have hu_zero : ∀ {f : BasePt → ℝ}, (∀ q ∈ Ω, f q = 0) → partialU f p₀ = 0 := fun hf ↦ by
      rw [partialU_congr_open hΩ hf hp₀, partialU_const]
    have hxx_zero : ∀ {f : BasePt → ℝ}, (∀ q ∈ Ω, f q = 0) →
        partialX (partialX f) p₀ = 0 := fun {f} hf ↦ by
      have h1 : ∀ q ∈ Ω, partialX f q = 0 := fun q hq ↦ by
        rw [partialX_congr_open hΩ hf hq, partialX_const]
      rw [partialX_congr_open hΩ h1 hp₀, partialX_const]
    ext i
    fin_cases i
    · exact hξ p₀ hp₀
    · exact hτ p₀ hp₀
    · exact hφ p₀ hp₀
    · exact hx_zero hξ
    · exact hx_zero hτ
    · exact hx_zero hφ
    · exact hu_zero hφ
    · exact hxx_zero hξ
    · exact hxx_zero hτ
    · exact hxx_zero hφ
  · intro h0
    have h := S.eqOn_zero_of_initialTaylorCoeffs_eq_zero hΩ hΩc V.2 hp₀ h0
    funext ⟨p, hp⟩
    obtain ⟨h1, h2, h3⟩ := h p hp
    exact Prod.ext h1 (Prod.ext h2 h3)

private noncomputable def symmRestrictToFin10 (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {p₀ : BasePt} (hp₀ : p₀ ∈ Ω) :
    S.symmRestrictSubmodule →ₗ[ℝ] (Fin 10 → ℝ) :=
  ((LinearMap.ker S.symmRestrictMap).liftQ (initialTaylorCoeffsLinear S p₀)
    (S.ker_symmRestrictMap_eq hΩ hΩc hp₀).le).comp
      S.symmRestrictMap.quotKerEquivRange.symm.toLinearMap

private lemma injective_symmRestrictToFin10 (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {p₀ : BasePt} (hp₀ : p₀ ∈ Ω) :
    Function.Injective (S.symmRestrictToFin10 hΩ hΩc hp₀) := by
  have hlift : Function.Injective
      ((LinearMap.ker S.symmRestrictMap).liftQ (initialTaylorCoeffsLinear S p₀)
        (S.ker_symmRestrictMap_eq hΩ hΩc hp₀).le) := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (S.ker_symmRestrictMap_eq hΩ hΩc hp₀).symm.le
  exact hlift.comp S.symmRestrictMap.quotKerEquivRange.symm.injective

/-- Finite-dimensionality of the restricted symmetry algebra on any nonempty connected open
domain `Ω`. -/
theorem finite_symmRestrictSubmodule (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {p₀ : BasePt} (hp₀ : p₀ ∈ Ω) :
    Module.Finite ℝ S.symmRestrictSubmodule :=
  Module.Finite.of_injective _ (S.injective_symmRestrictToFin10 hΩ hΩc hp₀)

/-- **Dimension bound (`Abstract`, `LieSymm.tex` L158)**: on any nonempty connected open domain `Ω`,
the Lie symmetry space of `(S)` has dimension at most `10`. -/
theorem finrank_symmRestrictSubmodule_le_ten (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {p₀ : BasePt} (hp₀ : p₀ ∈ Ω) :
    Module.finrank ℝ S.symmRestrictSubmodule ≤ 10 :=
  (LinearMap.finrank_le_finrank_of_injective
    (S.injective_symmRestrictToFin10 hΩ hΩc hp₀)).trans (by simp)

/-- Injectivity of `initialTaylorCoeffsLinear S p₀` when `Ω = Set.univ`. -/
theorem injective_initialTaylorCoeffsLinear (S : ThirdOrderCRSystem Set.univ) (p₀ : BasePt) :
    Function.Injective (initialTaylorCoeffsLinear S p₀) := by
  intro V W hVW
  exact Subtype.ext (S.eq_of_initialTaylorCoeffs_eq_univ V.2 W.2 p₀ hVW)

/-- Finite-dimensionality of `symmetrySubmodule S` when `Ω = Set.univ`. -/
theorem finite_symmetrySubmodule (S : ThirdOrderCRSystem Set.univ) :
    Module.Finite ℝ (symmetrySubmodule S) :=
  Module.Finite.of_injective (initialTaylorCoeffsLinear S (basePt 0 0 0))
    (S.injective_initialTaylorCoeffsLinear (basePt 0 0 0))

/-- **Global dimension bound (`Abstract`, `LieSymm.tex` L158)**: for any third-order CR-type
system `(S)` on `Set.univ`, `Module.finrank ℝ (symmetrySubmodule S) ≤ 10`. -/
theorem finrank_symmetrySubmodule_le_ten (S : ThirdOrderCRSystem Set.univ) :
    Module.finrank ℝ (symmetrySubmodule S) ≤ 10 :=
  (LinearMap.finrank_le_finrank_of_injective
    (S.injective_initialTaylorCoeffsLinear (basePt 0 0 0))).trans (by simp)

end ThirdOrderCRSystem

/-! ### 4. Precision of the 10D bound and full characterization of `(S_m)` -/

/-- Exact sharpness of the 10-dimensional bound (`Abstract` L158, `LieSymm.tex` L554–583):
`Module.finrank ℝ (symmetrySubmodule maximalSystem) = 10`. -/
theorem finrank_maximalSymmetrySubmodule :
    Module.finrank ℝ (symmetrySubmodule maximalSystem) = 10 := by
  have : Module.Finite ℝ (symmetrySubmodule maximalSystem) :=
    ThirdOrderCRSystem.finite_symmetrySubmodule maximalSystem
  have hle : Module.finrank ℝ (symmetrySubmodule maximalSystem) ≤ 10 :=
    ThirdOrderCRSystem.finrank_symmetrySubmodule_le_ten maximalSystem
  have hge : 10 ≤ Module.finrank ℝ (symmetrySubmodule maximalSystem) :=
    ten_le_finrank_submodule_maximalSymmetry maximalBasis_mem_symmetrySubmodule
  exact le_antisymm hle hge

/-- Explicit inverse mapping a 10-jet Taylor vector `t = C(0, 0, 0)` to the parameter vector
`c : Fin 10 → ℝ` of `maximalParamField c`. -/
@[expose] def maximalParamInvert (t : Fin 10 → ℝ) : Fin 10 → ℝ :=
  ![t 7, -4 * t 9, t 8, 2 * t 3 - t 6, t 6, t 4, t 5, t 0, t 1, t 2]

private lemma partialX_xCoord_univ (p : BasePt) : partialX (fun q : BasePt ↦ q.1 0) p = 1 := by
  rw [partialX_def, Manifold.indepPartial_fst_only 0 (fun z : Fin 2 → ℝ ↦ z 0),
    Manifold.spatialPartial_coord_self]

private lemma partialX_yCoord_univ (p : BasePt) : partialX (fun q : BasePt ↦ q.1 1) p = 0 := by
  rw [partialX_def, Manifold.indepPartial_fst_only 0 (fun z : Fin 2 → ℝ ↦ z 1),
    Manifold.spatialPartial_coord]
  simp

private lemma partialX_uCoord_univ (p : BasePt) : partialX (fun q : BasePt ↦ q.2) p = 0 :=
  Manifold.indepPartial_snd_id 0 p.1 p.2

private lemma partialU_xCoord_univ (p : BasePt) : partialU (fun q : BasePt ↦ q.1 0) p = 0 :=
  Manifold.depPartial_fst_only (fun z : Fin 2 → ℝ ↦ z 0) p.1 p.2

private lemma partialU_uCoord_univ (p : BasePt) : partialU (fun q : BasePt ↦ q.2) p = 1 :=
  Manifold.depPartial_snd_id p.1 p.2

private lemma partialX_maximal_eval (a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0 : ℝ) :
    partialX (fun p : BasePt ↦ a_xx * p.1 0 ^ 2 + a_xy * p.1 0 * p.1 1 +
        a_xu * p.1 0 * p.2 + a_yy * p.1 1 ^ 2 + a_yu * p.1 1 * p.2 + a_uu * p.2 ^ 2 +
        a_x * p.1 0 + a_y * p.1 1 + a_u * p.2 + a_0) =
      fun p : BasePt ↦ (2 * a_xx) * p.1 0 + a_xy * p.1 1 + a_xu * p.2 + a_x := by
  have hx : ContDiff ℝ ∞ (fun p : BasePt ↦ p.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ∞ (fun p : BasePt ↦ p.1 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : BasePt ↦ p.2) := contDiff_snd
  ext p
  have dx := hx.differentiable (by simp) p
  have dy := hy.differentiable (by simp) p
  have du := hu.differentiable (by simp) p
  have h1 := partialX_add (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2 + a_yy * q.1 1 ^ 2 +
      a_yu * q.1 1 * q.2 + a_uu * q.2 ^ 2 + a_x * q.1 0 + a_y * q.1 1 + a_u * q.2) p)
    (differentiableAt_const a_0)
  have h2 := partialX_add (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2 + a_yy * q.1 1 ^ 2 +
      a_yu * q.1 1 * q.2 + a_uu * q.2 ^ 2 + a_x * q.1 0 + a_y * q.1 1) p)
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ a_u * q.2) p)
  have h3 := partialX_add (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2 + a_yy * q.1 1 ^ 2 +
      a_yu * q.1 1 * q.2 + a_uu * q.2 ^ 2 + a_x * q.1 0) p)
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ a_y * q.1 1) p)
  have h4 := partialX_add (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2 + a_yy * q.1 1 ^ 2 +
      a_yu * q.1 1 * q.2 + a_uu * q.2 ^ 2) p)
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ a_x * q.1 0) p)
  have h5 := partialX_add (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2 + a_yy * q.1 1 ^ 2 +
      a_yu * q.1 1 * q.2) p)
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ a_uu * q.2 ^ 2) p)
  have h6 := partialX_add (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2 +
      a_yy * q.1 1 ^ 2) p)
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ a_yu * q.1 1 * q.2) p)
  have h7 := partialX_add (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2) p)
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ a_yy * q.1 1 ^ 2) p)
  have h8 := partialX_add (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1) p)
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ a_xu * q.1 0 * q.2) p)
  have h9 := partialX_add (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ a_xx * q.1 0 ^ 2) p)
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ a_xy * q.1 0 * q.1 1) p)
  have hsqx : partialX (fun q : BasePt ↦ q.1 0 ^ 2) p = 2 * p.1 0 := by
    have : (fun q : BasePt ↦ q.1 0 ^ 2) = fun q ↦ q.1 0 * q.1 0 := funext fun q ↦ sq (q.1 0)
    rw [this, partialX_mul dx dx, partialX_xCoord_univ]; ring
  have hsqy : partialX (fun q : BasePt ↦ q.1 1 ^ 2) p = 0 := by
    have : (fun q : BasePt ↦ q.1 1 ^ 2) = fun q ↦ q.1 1 * q.1 1 := funext fun q ↦ sq (q.1 1)
    rw [this, partialX_mul dy dy, partialX_yCoord_univ]; ring
  have hsqu : partialX (fun q : BasePt ↦ q.2 ^ 2) p = 0 := by
    have : (fun q : BasePt ↦ q.2 ^ 2) = fun q ↦ q.2 * q.2 := funext fun q ↦ sq q.2
    rw [this, partialX_mul du du, partialX_uCoord_univ]; ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, partialX_const,
    partialX_smul, partialX_smul, partialX_smul, partialX_smul, partialX_smul, partialX_smul,
    partialX_mul (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ a_xy * q.1 0) p) dy,
    partialX_mul (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ a_xu * q.1 0) p) du,
    partialX_mul (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ a_yu * q.1 1) p) du,
    partialX_smul, partialX_smul, partialX_smul,
    hsqx, hsqy, hsqu, partialX_xCoord_univ, partialX_yCoord_univ, partialX_uCoord_univ]
  ring

private lemma partialX_lin (a_x a_y a_u a_0 : ℝ) (p : BasePt) :
    partialX (fun q : BasePt ↦ a_x * q.1 0 + a_y * q.1 1 + a_u * q.2 + a_0) p = a_x := by
  simpa using congrFun (partialX_maximal_eval 0 0 0 0 0 0 a_x a_y a_u a_0) p

private lemma partialU_phi_maximalParamField (c : Fin 10 → ℝ) (p : BasePt) :
    partialU (phiOf (maximalParamField c)) p = c 0 * p.1 0 - 4 * c 2 * p.2 + c 4 := by
  have hx : ContDiff ℝ ∞ (fun q : BasePt ↦ q.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp contDiff_fst
  have hu : ContDiff ℝ ∞ (fun q : BasePt ↦ q.2) := contDiff_snd
  have dx := hx.differentiable (by simp) p
  have du := hu.differentiable (by simp) p
  rw [phiOf_maximalParamField c]
  have hsimp : (fun q : BasePt ↦ -(c 1 / 8) * q.1 0 ^ 2 + 0 * q.1 0 * q.1 1 +
      c 0 * q.1 0 * q.2 + 0 * q.1 1 ^ 2 + 0 * q.1 1 * q.2 + (-2 * c 2) * q.2 ^ 2 +
      c 6 * q.1 0 + 0 * q.1 1 + c 4 * q.2 + c 9) = fun q : BasePt ↦
        -(c 1 / 8) * q.1 0 ^ 2 + c 0 * q.1 0 * q.2 +
          ((-2 * c 2) * q.2 ^ 2 + c 6 * q.1 0 + c 4 * q.2) + c 9 := by
    ext q; ring
  rw [hsimp]
  have h1 := partialU_add (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦
      -(c 1 / 8) * q.1 0 ^ 2 + c 0 * q.1 0 * q.2 +
        ((-2 * c 2) * q.2 ^ 2 + c 6 * q.1 0 + c 4 * q.2)) p) (differentiableAt_const (c 9))
  have h2 := partialU_add (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦
      -(c 1 / 8) * q.1 0 ^ 2 + c 0 * q.1 0 * q.2) p)
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦
      (-2 * c 2) * q.2 ^ 2 + c 6 * q.1 0 + c 4 * q.2) p)
  have h3 := partialU_add
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ -(c 1 / 8) * q.1 0 ^ 2) p)
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ c 0 * q.1 0 * q.2) p)
  have h4 := partialU_add (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦
      (-2 * c 2) * q.2 ^ 2 + c 6 * q.1 0) p)
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ c 4 * q.2) p)
  have h5 := partialU_add
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ (-2 * c 2) * q.2 ^ 2) p)
    (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ c 6 * q.1 0) p)
  have hsqx : partialU (fun q : BasePt ↦ q.1 0 ^ 2) p = 0 := by
    have : (fun q : BasePt ↦ q.1 0 ^ 2) = fun q ↦ q.1 0 * q.1 0 := funext fun q ↦ sq (q.1 0)
    rw [this, partialU_mul dx dx, partialU_xCoord_univ]; ring
  have hsqu : partialU (fun q : BasePt ↦ q.2 ^ 2) p = 2 * p.2 := by
    have : (fun q : BasePt ↦ q.2 ^ 2) = fun q ↦ q.2 * q.2 := funext fun q ↦ sq q.2
    rw [this, partialU_mul du du, partialU_uCoord_univ]; ring
  rw [h1, h2, h3, h4, h5, partialU_const, partialU_smul,
    partialU_mul (by fun_prop : DifferentiableAt ℝ (fun q : BasePt ↦ c 0 * q.1 0) p) du,
    partialU_smul, partialU_smul, partialU_smul, partialU_smul,
    hsqx, hsqu, partialU_xCoord_univ, partialU_uCoord_univ]
  ring

/-- `maximalParamInvert t` inverts `initialTaylorCoeffs (maximalParamField ·) (basePt 0 0 0)`. -/
lemma initialTaylorCoeffs_maximalParamField_invert (t : Fin 10 → ℝ) :
    initialTaylorCoeffs (maximalParamField (maximalParamInvert t)) (basePt 0 0 0) = t := by
  let c := maximalParamInvert t
  have hξ := xiOf_maximalParamField c
  have hτ := tauOf_maximalParamField c
  have hφ := phiOf_maximalParamField c
  have hξx := partialX_maximal_eval (c 0 / 2) (c 1 / 2) (-2 * c 2) 0 (-2 * c 0) 0
    ((c 3 + c 4) / 2) (-2 * c 6) (-2 * c 5) (c 7)
  have hτx := partialX_maximal_eval (c 2 / 2) (c 0) 0 (c 1 / 2) 0 0 (c 5) (c 3) 0 (c 8)
  have hφx := partialX_maximal_eval (-(c 1 / 8)) 0 (c 0) 0 0 (-2 * c 2) (c 6) 0 (c 4) (c 9)
  ext i
  fin_cases i
  · change xiOf (maximalParamField c) (basePt 0 0 0) = t 0
    rw [hξ, basePt_def]; simp [c, maximalParamInvert]
  · change tauOf (maximalParamField c) (basePt 0 0 0) = t 1
    rw [hτ, basePt_def]; simp [c, maximalParamInvert]
  · change phiOf (maximalParamField c) (basePt 0 0 0) = t 2
    rw [hφ, basePt_def]; simp [c, maximalParamInvert]
  · change partialX (xiOf (maximalParamField c)) (basePt 0 0 0) = t 3
    rw [hξ, hξx, basePt_def]; simp [c, maximalParamInvert]
  · change partialX (tauOf (maximalParamField c)) (basePt 0 0 0) = t 4
    rw [hτ, hτx, basePt_def]; simp [c, maximalParamInvert]
  · change partialX (phiOf (maximalParamField c)) (basePt 0 0 0) = t 5
    rw [hφ, hφx, basePt_def]; simp [c, maximalParamInvert]
  · change partialU (phiOf (maximalParamField c)) (basePt 0 0 0) = t 6
    rw [partialU_phi_maximalParamField, basePt_def]; simp [c, maximalParamInvert]
  · change partialX (partialX (xiOf (maximalParamField c))) (basePt 0 0 0) = t 7
    rw [hξ, hξx, partialX_lin]; simp [c, maximalParamInvert]; ring
  · change partialX (partialX (tauOf (maximalParamField c))) (basePt 0 0 0) = t 8
    rw [hτ, hτx, partialX_lin]; simp [c, maximalParamInvert]; ring
  · change partialX (partialX (phiOf (maximalParamField c))) (basePt 0 0 0) = t 9
    rw [hφ, hφx, partialX_lin]; simp [c, maximalParamInvert]; ring

/-- Complete characterization of infinitesimal Lie symmetries of `(S_m)`: `V` is an infinitesimal
symmetry of `maximalSystem` iff `V = maximalParamField c` (`(272)`) for some `c : Fin 10 → ℝ`. -/
theorem isInfinitesimalSymmetryOn_maximal_iff (V : Manifold.ScalarPdeVectorField 2) :
    IsInfinitesimalSymmetryOn maximalSystem V ↔ ∃ c : Fin 10 → ℝ, V = maximalParamField c := by
  constructor
  · intro hV
    let c := maximalParamInvert (initialTaylorCoeffs V (basePt 0 0 0))
    refine ⟨c, ?_⟩
    exact ThirdOrderCRSystem.eq_of_initialTaylorCoeffs_eq_univ maximalSystem hV
      (isInfinitesimalSymmetryOn_maximalParamField c) (basePt 0 0 0)
      (initialTaylorCoeffs_maximalParamField_invert _).symm
  · rintro ⟨c, rfl⟩
    exact isInfinitesimalSymmetryOn_maximalParamField c

/-- The symmetry subspace of `(S_m)` equals the `ℝ`-span of the 10 basis generators
`maximalBasis` (`(273)`). -/
theorem mem_symmetrySubmodule_maximal_iff_mem_span (V : Manifold.ScalarPdeVectorField 2) :
    V ∈ symmetrySubmodule maximalSystem ↔ V ∈ Submodule.span ℝ (Set.range maximalBasis) := by
  constructor
  · intro hV
    obtain ⟨c, rfl⟩ := (isInfinitesimalSymmetryOn_maximal_iff V).mp hV
    rw [maximalParamField_eq_sum]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hV
    have hle : Submodule.span ℝ (Set.range maximalBasis) ≤ symmetrySubmodule maximalSystem :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr maximalBasis_mem_symmetrySubmodule)
    exact hle hV

/-- The 10-dimensional symmetry space of `(S_m)` is a closed Lie subalgebra under `lieBracket`. -/
theorem lieBracket_mem_symmetrySubmodule_maximal {V W : Manifold.ScalarPdeVectorField 2}
    (hV : V ∈ symmetrySubmodule maximalSystem) (hW : W ∈ symmetrySubmodule maximalSystem) :
    V.lieBracket W ∈ symmetrySubmodule maximalSystem := by
  obtain ⟨c, rfl⟩ := (isInfinitesimalSymmetryOn_maximal_iff V).mp hV
  obtain ⟨d, rfl⟩ := (isInfinitesimalSymmetryOn_maximal_iff W).mp hW
  rw [maximalParamField_lieBracket]
  exact isInfinitesimalSymmetryOn_maximalParamField (bracketParamCoeff c d)

/-- Exact 10-dimensionality of the complex holomorphic Lie algebra spanned by `(273)`
(`complexMaximalBasis`, `LieSymm.tex` L578–583). -/
theorem finrank_complexMaximalBasis_span :
    Module.finrank ℂ (Submodule.span ℂ (Set.range complexMaximalBasis)) = 10 := by
  simpa using finrank_span_eq_card linearIndependent_complexMaximalBasis

end Papers.arxiv_2104_11989
