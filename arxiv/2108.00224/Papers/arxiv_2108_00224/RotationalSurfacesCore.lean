module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Mihriban Alyamaç Külahcı, "The
   Clairaut's theorem on rotational surfaces in pseudo Euclidean 4-space with index 2",
   arXiv:2108.00224, https://arxiv.org/abs/2108.00224. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00224.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Rotational Maps and Moving-Frame Curvature Infrastructure in `E_2^4`

This module formalizes the six Killing rotation generators and three 3-parameter rotational maps
of Section 2, Theorem 3 of `arXiv:2108.00224`, together with shared moving-frame second
fundamental form, Gauss-equation curvature, and mean curvature vector infrastructure on 2-surfaces
in `E_2^4`.

## Main declarations

- Killing rotation generators and 3-parameter rotational maps: `omega1`..`omega6`,
  `isPseudoKillingField_omega1`..`isPseudoKillingField_omega6`, `s14General`, `s23General`,
  `s56General`, `s14General_eq_killingFlow24`, `s23General_eq_killingFlow24`,
  `s56General_eq_killingFlow24`
- Shared moving-frame curvature infrastructure: `surfaceHCoeff`, `surfaceSecondFFExt`,
  `surfaceCurvExt`, `satisfiesGaussEq_surfaceCurvExt`, `surfaceGaussianCurvature_surfaceCurvExt`,
  `meanCurvVec`, `e24Inner_coordPartial_unitTangent_eq_surfaceHCoeff`

## Source correspondence

- `main.tex` (`arXiv:2108.00224`, lines 317--454):
  - `omega1`..`omega6`: the six rotational Killing generators `Ω₁, ..., Ω₆` in `E_2^4`.
  - `s14General`, `s23General`, `s56General`: the three general 3-parameter rotational maps.

## Formalization notes

None in this module (see `RotationalSurface14`, `RotationalSurface23`, `RotationalSurfaces`, and
`ErrataWitnesses` for the curvature and moving-frame errata in Theorem 3).
-/

@[expose] public section

open Bundle Filter Function Manifold Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Matrix Topology

noncomputable section

namespace Papers.arxiv_2108_00224

namespace Internal

/-- Expansion of `e24Inner` on scaled 4-vectors `c • ![a₀, a₁, a₂, a₃]` and
`d • ![b₀, b₁, b₂, b₃]`. -/
theorem e24Inner_smul_vec4 (c d a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    e24Inner (c • ![a₀, a₁, a₂, a₃]) (d • ![b₀, b₁, b₂, b₃]) =
      (c * d) * (-a₀ * b₀ - a₁ * b₁ + a₂ * b₂ + a₃ * b₃) := by
  simp [e24Inner_apply]; ring

/-- Expansion of `e24Inner` on `![a₀, a₁, a₂, a₃]` and `d • ![b₀, b₁, b₂, b₃]`. -/
theorem e24Inner_vec4_smul (d a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    e24Inner ![a₀, a₁, a₂, a₃] (d • ![b₀, b₁, b₂, b₃]) =
      d * (-a₀ * b₀ - a₁ * b₁ + a₂ * b₂ + a₃ * b₃) := by
  simpa using e24Inner_smul_vec4 1 d a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃

/-- Criterion for `e : Fin 4 → Fin 4 → ℝ` to form a pseudo-orthonormal frame in `E_2^4` with
causal signs `η`. -/
theorem isPseudoOrthonormalFrame_fin4 {η : Fin 4 → ℝ} {e : Fin 4 → Fin 4 → ℝ}
    (hη : PseudoEuclidean.IsCausalSignVec η)
    (h00 : e24Inner (e 0) (e 0) = η 0) (h11 : e24Inner (e 1) (e 1) = η 1)
    (h22 : e24Inner (e 2) (e 2) = η 2) (h33 : e24Inner (e 3) (e 3) = η 3)
    (h01 : e24Inner (e 0) (e 1) = 0) (h02 : e24Inner (e 0) (e 2) = 0)
    (h03 : e24Inner (e 0) (e 3) = 0) (h12 : e24Inner (e 1) (e 2) = 0)
    (h13 : e24Inner (e 1) (e 3) = 0) (h23 : e24Inner (e 2) (e 3) = 0) :
    PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign η e := by
  refine ⟨hη, fun a b ↦ ?_⟩
  change e24Inner (e a) (e b) = if a = b then η a else 0
  fin_cases a <;> fin_cases b <;>
    simp only [↓reduceIte]
  · exact h00
  · exact h01
  · exact h02
  · exact h03
  · rw [e24Inner_comm]; exact h01
  · exact h11
  · exact h12
  · exact h13
  · rw [e24Inner_comm]; exact h02
  · rw [e24Inner_comm]; exact h12
  · exact h22
  · exact h23
  · rw [e24Inner_comm]; exact h03
  · rw [e24Inner_comm]; exact h13
  · rw [e24Inner_comm]; exact h23
  · exact h33

end Internal

/-! ### 1. Six Killing Rotations and Three-Parameter Rotational Maps -/

section KillingRotations

/-- Hyperbolic Killing rotation generator `Ω₁ = ϑ ∂ξ + ξ ∂ϑ` in the `(0, 2)` plane. -/
def omega1 : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := killingField24 0 0 1 0 0 0

/-- Hyperbolic Killing rotation generator `Ω₂ = η ∂ξ + ξ ∂η` in the `(0, 3)` plane. -/
def omega2 : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := killingField24 1 0 0 0 0 0

/-- Hyperbolic Killing rotation generator `Ω₃ = ϑ ∂ϱ + ϱ ∂ϑ` in the `(1, 2)` plane. -/
def omega3 : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := killingField24 0 1 0 0 0 0

/-- Hyperbolic Killing rotation generator `Ω₄ = η ∂ϱ + ϱ ∂η` in the `(1, 3)` plane. -/
def omega4 : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := killingField24 0 0 0 1 0 0

/-- Elliptic Killing rotation generator `Ω₅ = ξ ∂ϱ - ϱ ∂ξ` in the `(0, 1)` plane. -/
def omega5 : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := killingField24 0 0 0 0 0 1

/-- Elliptic Killing rotation generator `Ω₆ = ϑ ∂η - η ∂ϑ` in the `(2, 3)` plane. -/
def omega6 : Π x : Fin 4 → ℝ, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := killingField24 0 0 0 0 1 0

theorem omega1_def : omega1 = killingField24 0 0 1 0 0 0 := rfl
theorem omega2_def : omega2 = killingField24 1 0 0 0 0 0 := rfl
theorem omega3_def : omega3 = killingField24 0 1 0 0 0 0 := rfl
theorem omega4_def : omega4 = killingField24 0 0 0 1 0 0 := rfl
theorem omega5_def : omega5 = killingField24 0 0 0 0 0 1 := rfl
theorem omega6_def : omega6 = killingField24 0 0 0 0 1 0 := rfl

theorem isPseudoKillingField_omega1 : e24Metric.IsPseudoKillingField omega1 :=
  isPseudoKillingField_killingField24 0 0 1 0 0 0

theorem isPseudoKillingField_omega2 : e24Metric.IsPseudoKillingField omega2 :=
  isPseudoKillingField_killingField24 1 0 0 0 0 0

theorem isPseudoKillingField_omega3 : e24Metric.IsPseudoKillingField omega3 :=
  isPseudoKillingField_killingField24 0 1 0 0 0 0

theorem isPseudoKillingField_omega4 : e24Metric.IsPseudoKillingField omega4 :=
  isPseudoKillingField_killingField24 0 0 0 1 0 0

theorem isPseudoKillingField_omega5 : e24Metric.IsPseudoKillingField omega5 :=
  isPseudoKillingField_killingField24 0 0 0 0 0 1

theorem isPseudoKillingField_omega6 : e24Metric.IsPseudoKillingField omega6 :=
  isPseudoKillingField_killingField24 0 0 0 0 1 0

/-- General 3-parameter hyperbolic rotational map `S₁₄` generated by `(Ω₁, Ω₄)` acting on `f`. -/
def s14General (f : ℝ → Fin 4 → ℝ) (x α s : ℝ) : Fin 4 → ℝ :=
  ![f s 0 * Real.cosh x + f s 2 * Real.sinh x,
    f s 1 * Real.cosh α + f s 3 * Real.sinh α,
    f s 0 * Real.sinh x + f s 2 * Real.cosh x,
    f s 1 * Real.sinh α + f s 3 * Real.cosh α]

/-- General 3-parameter hyperbolic rotational map `S₂₃` generated by `(Ω₂, Ω₃)` acting on `f`. -/
def s23General (f : ℝ → Fin 4 → ℝ) (y z s : ℝ) : Fin 4 → ℝ :=
  ![f s 0 * Real.cosh y + f s 3 * Real.sinh y,
    f s 1 * Real.cosh z + f s 2 * Real.sinh z,
    f s 1 * Real.sinh z + f s 2 * Real.cosh z,
    f s 0 * Real.sinh y + f s 3 * Real.cosh y]

/-- General 3-parameter elliptic rotational map `S₅₆` generated by `(Ω₅, Ω₆)` acting on `f`. -/
def s56General (f : ℝ → Fin 4 → ℝ) (β θ s : ℝ) : Fin 4 → ℝ :=
  ![f s 0 * Real.cos β + f s 1 * Real.sin β,
    -f s 0 * Real.sin β + f s 1 * Real.cos β,
    f s 2 * Real.cos θ + f s 3 * Real.sin θ,
    -f s 2 * Real.sin θ + f s 3 * Real.cos θ]

theorem s14General_def (f : ℝ → Fin 4 → ℝ) (x α s : ℝ) :
    s14General f x α s =
      ![f s 0 * Real.cosh x + f s 2 * Real.sinh x,
        f s 1 * Real.cosh α + f s 3 * Real.sinh α,
        f s 0 * Real.sinh x + f s 2 * Real.cosh x,
        f s 1 * Real.sinh α + f s 3 * Real.cosh α] := rfl

theorem s23General_def (f : ℝ → Fin 4 → ℝ) (y z s : ℝ) :
    s23General f y z s =
      ![f s 0 * Real.cosh y + f s 3 * Real.sinh y,
        f s 1 * Real.cosh z + f s 2 * Real.sinh z,
        f s 1 * Real.sinh z + f s 2 * Real.cosh z,
        f s 0 * Real.sinh y + f s 3 * Real.cosh y] := rfl

theorem s56General_def (f : ℝ → Fin 4 → ℝ) (β θ s : ℝ) :
    s56General f β θ s =
      ![f s 0 * Real.cos β + f s 1 * Real.sin β,
        -f s 0 * Real.sin β + f s 1 * Real.cos β,
        f s 2 * Real.cos θ + f s 3 * Real.sin θ,
        -f s 2 * Real.sin θ + f s 3 * Real.cos θ] := rfl

private lemma killingFlow24_eq_of_hasDerivAt (a b c d e f : ℝ) (x : Fin 4 → ℝ)
    (g : ℝ → Fin 4 → ℝ) (hg0 : g 0 = x)
    (hderiv : ∀ t : ℝ, HasDerivAt g (killingCLM24 a b c d e f (g t)) t) :
    ∀ t : ℝ, killingFlow24 a b c d e f t x = g t := by
  let A := killingCLM24 a b c d e f
  let F : ℝ → Fin 4 → ℝ := fun t ↦ NormedSpace.exp (t • (-A)) (g t)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (-A)))
        (NormedSpace.exp (t • (-A)) * (-A)) t :=
      hasDerivAt_exp_smul_const (-A) t
    have hclm := hexp.clm_apply (hderiv t)
    have hzero : (NormedSpace.exp (t • (-A)) * (-A)) (g t) +
        NormedSpace.exp (t • (-A)) (A (g t)) = 0 := by
      change NormedSpace.exp (t • (-A)) (-(A (g t))) +
        NormedSpace.exp (t • (-A)) (A (g t)) = 0
      rw [map_neg, neg_add_cancel]
    rwa [hzero] at hclm
  intro t
  have hconst : F t = F 0 := is_const_of_deriv_eq_zero
    (fun r ↦ (hF_deriv r).differentiableAt) (fun r ↦ (hF_deriv r).deriv) t 0
  have hF0 : F 0 = x := by
    simp only [F, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, hg0]
  rw [hF0] at hconst
  have happly := congrArg (fun v ↦ NormedSpace.exp (t • A) v) hconst
  change NormedSpace.exp (t • A) (NormedSpace.exp (t • (-A)) (g t)) =
    killingFlow24 a b c d e f t x at happly
  have hmul : NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      ((Commute.neg_right (Commute.refl A)).smul_left t |>.smul_right t)
      ((NormedSpace.expSeries_radius_eq_top ℝ ((Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ)).symm ▸
        edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ ((Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ)).symm ▸
        edist_lt_top _ _),
      ← smul_add, add_neg_cancel, smul_zero, NormedSpace.exp_zero]
  have hid : NormedSpace.exp (t • A) (NormedSpace.exp (t • (-A)) (g t)) = g t := by
    change (NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A))) (g t) = g t
    rw [hmul]
    rfl
  exact happly.symm.trans hid

private lemma killingFlow24_neg_params_neg_time (a b c d e f t : ℝ) (x : Fin 4 → ℝ) :
    killingFlow24 (-a) (-b) (-c) (-d) (-e) (-f) (-t) x = killingFlow24 a b c d e f t x := by
  have hmat : killingMatrix24 (-a) (-b) (-c) (-d) (-e) (-f) = -killingMatrix24 a b c d e f := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [killingMatrix24_def]
  have hclm : killingCLM24 (-a) (-b) (-c) (-d) (-e) (-f) = -killingCLM24 a b c d e f := by
    ext v i; simp [killingCLM24_apply, hmat, Matrix.neg_mulVec]
  simp only [killingFlow24_apply, hclm, smul_neg, neg_smul, neg_neg]

private lemma hasDerivAt_vec4 {f0 f1 f2 f3 : ℝ → ℝ} {d0 d1 d2 d3 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t)
    (h2 : HasDerivAt f2 d2 t) (h3 : HasDerivAt f3 d3 t) :
    HasDerivAt (fun s ↦ ![f0 s, f1 s, f2 s, f3 s]) ![d0, d1, d2, d3] t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- `s14General f x α s` is obtained by applying the commuting `Ω₄` and `Ω₁` isometric flows
to `f s`. -/
theorem s14General_eq_killingFlow24 (f : ℝ → Fin 4 → ℝ) (x α s : ℝ) :
    s14General f x α s =
      killingFlow24 0 0 1 0 0 0 x (killingFlow24 0 0 0 1 0 0 α (f s)) := by
  have h4 : killingFlow24 0 0 0 1 0 0 α (f s) =
      ![f s 0, f s 1 * Real.cosh α + f s 3 * Real.sinh α,
        f s 2, f s 1 * Real.sinh α + f s 3 * Real.cosh α] := by
    refine killingFlow24_eq_of_hasDerivAt 0 0 0 1 0 0 (f s)
      (fun u ↦ ![f s 0, f s 1 * Real.cosh u + f s 3 * Real.sinh u,
        f s 2, f s 1 * Real.sinh u + f s 3 * Real.cosh u])
      (by ext i; fin_cases i <;> simp) (fun u ↦ ?_) α
    rw [killingCLM24_apply]
    change HasDerivAt _ (killingField24 0 0 0 1 0 0 _) u
    rw [killingField24_apply]
    exact (hasDerivAt_vec4 (hasDerivAt_const u (f s 0))
      (((Real.hasDerivAt_cosh u).const_mul (f s 1)).fun_add
        ((Real.hasDerivAt_sinh u).const_mul (f s 3)))
      (hasDerivAt_const u (f s 2))
      (((Real.hasDerivAt_sinh u).const_mul (f s 1)).fun_add
        ((Real.hasDerivAt_cosh u).const_mul (f s 3)))).congr_deriv
      (by ext i; fin_cases i <;> simp)
  rw [h4]
  symm
  refine killingFlow24_eq_of_hasDerivAt 0 0 1 0 0 0 _
    (fun u ↦ s14General f u α s)
    (by ext i; fin_cases i <;> simp [s14General]) (fun u ↦ ?_) x
  rw [killingCLM24_apply]
  change HasDerivAt _ (killingField24 0 0 1 0 0 0 _) u
  rw [killingField24_apply]
  have heq : (fun u ↦ s14General f u α s) =
      fun u ↦ ![f s 0 * Real.cosh u + f s 2 * Real.sinh u,
        f s 1 * Real.cosh α + f s 3 * Real.sinh α,
        f s 0 * Real.sinh u + f s 2 * Real.cosh u,
        f s 1 * Real.sinh α + f s 3 * Real.cosh α] := rfl
  rw [heq]
  exact (hasDerivAt_vec4
    (((Real.hasDerivAt_cosh u).const_mul (f s 0)).fun_add
      ((Real.hasDerivAt_sinh u).const_mul (f s 2)))
    (hasDerivAt_const u _)
    (((Real.hasDerivAt_sinh u).const_mul (f s 0)).fun_add
      ((Real.hasDerivAt_cosh u).const_mul (f s 2)))
    (hasDerivAt_const u _)).congr_deriv
    (by ext i; fin_cases i <;> simp [s14General])

/-- `s23General f y z s` is obtained by applying the commuting `Ω₃` and `Ω₂` isometric flows
to `f s`. -/
theorem s23General_eq_killingFlow24 (f : ℝ → Fin 4 → ℝ) (y z s : ℝ) :
    s23General f y z s =
      killingFlow24 1 0 0 0 0 0 y (killingFlow24 0 1 0 0 0 0 z (f s)) := by
  have h3 : killingFlow24 0 1 0 0 0 0 z (f s) =
      ![f s 0, f s 1 * Real.cosh z + f s 2 * Real.sinh z,
        f s 1 * Real.sinh z + f s 2 * Real.cosh z, f s 3] := by
    refine killingFlow24_eq_of_hasDerivAt 0 1 0 0 0 0 (f s)
      (fun u ↦ ![f s 0, f s 1 * Real.cosh u + f s 2 * Real.sinh u,
        f s 1 * Real.sinh u + f s 2 * Real.cosh u, f s 3])
      (by ext i; fin_cases i <;> simp) (fun u ↦ ?_) z
    rw [killingCLM24_apply]
    change HasDerivAt _ (killingField24 0 1 0 0 0 0 _) u
    rw [killingField24_apply]
    exact (hasDerivAt_vec4 (hasDerivAt_const u (f s 0))
      (((Real.hasDerivAt_cosh u).const_mul (f s 1)).fun_add
        ((Real.hasDerivAt_sinh u).const_mul (f s 2)))
      (((Real.hasDerivAt_sinh u).const_mul (f s 1)).fun_add
        ((Real.hasDerivAt_cosh u).const_mul (f s 2)))
      (hasDerivAt_const u (f s 3))).congr_deriv
      (by ext i; fin_cases i <;> simp)
  rw [h3]
  symm
  refine killingFlow24_eq_of_hasDerivAt 1 0 0 0 0 0 _
    (fun u ↦ s23General f u z s)
    (by ext i; fin_cases i <;> simp [s23General]) (fun u ↦ ?_) y
  rw [killingCLM24_apply]
  change HasDerivAt _ (killingField24 1 0 0 0 0 0 _) u
  rw [killingField24_apply]
  have heq : (fun u ↦ s23General f u z s) =
      fun u ↦ ![f s 0 * Real.cosh u + f s 3 * Real.sinh u,
        f s 1 * Real.cosh z + f s 2 * Real.sinh z,
        f s 1 * Real.sinh z + f s 2 * Real.cosh z,
        f s 0 * Real.sinh u + f s 3 * Real.cosh u] := rfl
  rw [heq]
  exact (hasDerivAt_vec4
    (((Real.hasDerivAt_cosh u).const_mul (f s 0)).fun_add
      ((Real.hasDerivAt_sinh u).const_mul (f s 3)))
    (hasDerivAt_const u _)
    (hasDerivAt_const u _)
    (((Real.hasDerivAt_sinh u).const_mul (f s 0)).fun_add
      ((Real.hasDerivAt_cosh u).const_mul (f s 3)))).congr_deriv
    (by ext i; fin_cases i <;> simp [s23General])

/-- `s56General f β θ s` is obtained by applying the commuting `Ω₆` and `Ω₅` isometric flows at
negated angles `-θ` and `-β` to `f s`. -/
theorem s56General_eq_killingFlow24 (f : ℝ → Fin 4 → ℝ) (β θ s : ℝ) :
    s56General f β θ s =
      killingFlow24 0 0 0 0 0 1 (-β) (killingFlow24 0 0 0 0 1 0 (-θ) (f s)) := by
  have h6 : killingFlow24 0 0 0 0 (-1) 0 θ (f s) =
      ![f s 0, f s 1, f s 2 * Real.cos θ + f s 3 * Real.sin θ,
        -f s 2 * Real.sin θ + f s 3 * Real.cos θ] := by
    refine killingFlow24_eq_of_hasDerivAt 0 0 0 0 (-1) 0 (f s)
      (fun u ↦ ![f s 0, f s 1, f s 2 * Real.cos u + f s 3 * Real.sin u,
        -f s 2 * Real.sin u + f s 3 * Real.cos u])
      (by ext i; fin_cases i <;> simp) (fun u ↦ ?_) θ
    rw [killingCLM24_apply]
    change HasDerivAt _ (killingField24 0 0 0 0 (-1) 0 _) u
    rw [killingField24_apply]
    refine (hasDerivAt_vec4 (hasDerivAt_const u (f s 0)) (hasDerivAt_const u (f s 1))
      (((Real.hasDerivAt_cos u).const_mul (f s 2)).fun_add
        ((Real.hasDerivAt_sin u).const_mul (f s 3)))
      (((Real.hasDerivAt_sin u).const_mul (-f s 2)).fun_add
        ((Real.hasDerivAt_cos u).const_mul (f s 3)))).congr_deriv ?_
    ext i; fin_cases i <;> simp; ring
  have h6' : killingFlow24 0 0 0 0 1 0 (-θ) (f s) =
      ![f s 0, f s 1, f s 2 * Real.cos θ + f s 3 * Real.sin θ,
        -f s 2 * Real.sin θ + f s 3 * Real.cos θ] := by
    have ht := killingFlow24_neg_params_neg_time 0 0 0 0 (-1) 0 θ (f s)
    simp only [neg_zero, neg_neg] at ht
    exact ht.trans h6
  rw [h6']
  have h5 : killingFlow24 0 0 0 0 0 (-1) β
      ![f s 0, f s 1, f s 2 * Real.cos θ + f s 3 * Real.sin θ,
        -f s 2 * Real.sin θ + f s 3 * Real.cos θ] = s56General f β θ s := by
    refine killingFlow24_eq_of_hasDerivAt 0 0 0 0 0 (-1) _
      (fun u ↦ s56General f u θ s)
      (by ext i; fin_cases i <;> simp [s56General]) (fun u ↦ ?_) β
    rw [killingCLM24_apply]
    change HasDerivAt _ (killingField24 0 0 0 0 0 (-1) _) u
    rw [killingField24_apply]
    have heq : (fun u ↦ s56General f u θ s) =
        fun u ↦ ![f s 0 * Real.cos u + f s 1 * Real.sin u,
          -f s 0 * Real.sin u + f s 1 * Real.cos u,
          f s 2 * Real.cos θ + f s 3 * Real.sin θ,
          -f s 2 * Real.sin θ + f s 3 * Real.cos θ] := rfl
    rw [heq]
    refine (hasDerivAt_vec4
      (((Real.hasDerivAt_cos u).const_mul (f s 0)).fun_add
        ((Real.hasDerivAt_sin u).const_mul (f s 1)))
      (((Real.hasDerivAt_sin u).const_mul (-f s 0)).fun_add
        ((Real.hasDerivAt_cos u).const_mul (f s 1)))
      (hasDerivAt_const u (f s 2 * Real.cos θ + f s 3 * Real.sin θ))
      (hasDerivAt_const u (-f s 2 * Real.sin θ + f s 3 * Real.cos θ))).congr_deriv ?_
    ext i; fin_cases i <;> simp [s56General]; ring
  have h5' : killingFlow24 0 0 0 0 0 1 (-β)
      ![f s 0, f s 1, f s 2 * Real.cos θ + f s 3 * Real.sin θ,
        -f s 2 * Real.sin θ + f s 3 * Real.cos θ] = s56General f β θ s := by
    have ht := killingFlow24_neg_params_neg_time 0 0 0 0 0 (-1) β
      ![f s 0, f s 1, f s 2 * Real.cos θ + f s 3 * Real.sin θ,
        -f s 2 * Real.sin θ + f s 3 * Real.cos θ]
    simp only [neg_zero, neg_neg] at ht
    exact ht.trans h5
  exact h5'.symm

end KillingRotations

/-! ### 2. Shared Moving-Frame Curvature Infrastructure -/

section MovingFrameCurvature

/-- Normalized second fundamental form coefficients
`h_{ij}^r = ⟨∂_i ∂_j Φ(p), e_{2+r}⟩_{E_2^4} / (scale i * scale j)` for a 2-surface `Φ` in
`E_2^4` with orthogonal coordinate speeds `scale 0, scale 1`. -/
def surfaceHCoeff (Φ : (Fin 2 → ℝ) → Fin 4 → ℝ) (scale : Fin 2 → ℝ)
    (frame : Fin 4 → Fin 4 → ℝ) (p : Fin 2 → ℝ) (i j r : Fin 2) : ℝ :=
  e24Inner (PseudoEuclidean.secondPartial i j Φ p) (frame (Fin.natAdd 2 r)) /
    (scale i * scale j)

theorem surfaceHCoeff_def (Φ : (Fin 2 → ℝ) → Fin 4 → ℝ) (scale : Fin 2 → ℝ)
    (frame : Fin 4 → Fin 4 → ℝ) (p : Fin 2 → ℝ) (i j r : Fin 2) :
    surfaceHCoeff Φ scale frame p i j r =
      e24Inner (PseudoEuclidean.secondPartial i j Φ p) (frame (Fin.natAdd 2 r)) /
        (scale i * scale j) := rfl

/-- Symmetry of `surfaceHCoeff` whenever mixed coordinate second partials commute at `p`. -/
theorem isSymmetricSecondFF_surfaceHCoeff {Φ : (Fin 2 → ℝ) → Fin 4 → ℝ}
    {scale : Fin 2 → ℝ} {frame : Fin 4 → Fin 4 → ℝ} {p : Fin 2 → ℝ}
    (hcomm : PseudoEuclidean.secondPartial 0 1 Φ p = PseudoEuclidean.secondPartial 1 0 Φ p) :
    PseudoEuclidean.IsSymmetricSecondFF (surfaceHCoeff Φ scale frame p) := by
  intro i j r
  fin_cases i <;> fin_cases j
  · rfl
  · simp [surfaceHCoeff_def, hcomm, mul_comm]
  · simp [surfaceHCoeff_def, hcomm, mul_comm]
  · rfl

/-- The normal projection of `e_i(e_j) = (scale p i)⁻¹ • ∂_i ((scale · j)⁻¹ • ∂_j Φ)(p)` onto
every normal frame vector `frame (Fin.natAdd 2 r)` coincides with `surfaceHCoeff`. -/
theorem e24Inner_coordPartial_unitTangent_eq_surfaceHCoeff
    {Φ : (Fin 2 → ℝ) → Fin 4 → ℝ} {scale : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {frame : Fin 4 → Fin 4 → ℝ} {p : Fin 2 → ℝ} {i j r : Fin 2}
    (hscale_diff : DifferentiableAt ℝ (fun t ↦ scale (Function.update p i t) j) (p i))
    (hscale_ne : scale p j ≠ 0)
    (hΦ_diff : DifferentiableAt ℝ
      (fun t ↦ PseudoEuclidean.coordPartial j Φ (Function.update p i t)) (p i))
    (horth : e24Inner (PseudoEuclidean.coordPartial j Φ p) (frame (Fin.natAdd 2 r)) = 0) :
    e24Inner (PseudoEuclidean.coordPartial i
        (fun q ↦ (scale q j)⁻¹ • PseudoEuclidean.coordPartial j Φ q) p)
        (frame (Fin.natAdd 2 r)) / scale p i =
      surfaceHCoeff Φ (scale p) frame p i j r := by
  have hinv : DifferentiableAt ℝ (fun t ↦ (scale (Function.update p i t) j)⁻¹) (p i) :=
    hscale_diff.inv (by simpa [Function.update_eq_self] using hscale_ne)
  have hprod : HasDerivAt
      (fun t ↦ (scale (Function.update p i t) j)⁻¹ •
        PseudoEuclidean.coordPartial j Φ (Function.update p i t))
      (deriv (fun t ↦ (scale (Function.update p i t) j)⁻¹) (p i) •
          PseudoEuclidean.coordPartial j Φ p +
        (scale p j)⁻¹ • PseudoEuclidean.secondPartial i j Φ p) (p i) := by
    have h := (hinv.hasDerivAt.fun_smul hΦ_diff.hasDerivAt).congr_deriv (add_comm _ _)
    simpa [Function.update_eq_self, PseudoEuclidean.secondPartial_def,
      PseudoEuclidean.coordPartial_def] using h
  rw [hprod.coordPartial_eq, e24Inner_def, PseudoEuclidean.signedInner_add_left,
    PseudoEuclidean.signedInner_smul_left, PseudoEuclidean.signedInner_smul_left,
    ← e24Inner_def, horth, mul_zero, zero_add, ← e24Inner_def]
  rw [surfaceHCoeff_def, inv_mul_eq_div, div_div, mul_comm (scale p j) (scale p i)]

/-- Bilinear extension of `PseudoEuclidean.secondFFVec` to ambient `Fin 4 → ℝ` vectors via the
tangential dual coframe `dualOneForm e24Sign η e (Fin.castAdd 2 i)`. -/
def surfaceSecondFFExt (η : Fin 4 → ℝ) (e : Fin 4 → Fin 4 → ℝ)
    (hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ) (x y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (PseudoEuclidean.dualOneForm e24Sign η e (Fin.castAdd 2 i) x *
      PseudoEuclidean.dualOneForm e24Sign η e (Fin.castAdd 2 j) y) •
      PseudoEuclidean.secondFFVec η e hCoeff i j

theorem surfaceSecondFFExt_def (η : Fin 4 → ℝ) (e : Fin 4 → Fin 4 → ℝ)
    (hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ) (x y : Fin 4 → ℝ) :
    surfaceSecondFFExt η e hCoeff x y =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (PseudoEuclidean.dualOneForm e24Sign η e (Fin.castAdd 2 i) x *
          PseudoEuclidean.dualOneForm e24Sign η e (Fin.castAdd 2 j) y) •
          PseudoEuclidean.secondFFVec η e hCoeff i j := rfl

/-- On tangential frame vectors `e (Fin.castAdd 2 a)`, `e (Fin.castAdd 2 b)`, `surfaceSecondFFExt`
restricts to `PseudoEuclidean.secondFFVec η e hCoeff a b`. -/
theorem surfaceSecondFFExt_frame {η : Fin 4 → ℝ} {e : Fin 4 → Fin 4 → ℝ}
    (he : PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign η e)
    (hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ) (a b : Fin 2) :
    surfaceSecondFFExt η e hCoeff (e (Fin.castAdd 2 a)) (e (Fin.castAdd 2 b)) =
      PseudoEuclidean.secondFFVec η e hCoeff a b := by
  rw [surfaceSecondFFExt_def, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [PseudoEuclidean.dualOneForm_frame he]
    · intro j _ hjb
      have hne : Fin.castAdd 2 j ≠ Fin.castAdd 2 b := fun h ↦ hjb <| by
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd] at hv; exact Fin.ext hv
      simp [PseudoEuclidean.dualOneForm_frame he, hne]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : Fin.castAdd 2 i ≠ Fin.castAdd 2 a := fun h ↦ hia <| by
      have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd] at hv; exact Fin.ext hv
    simp [PseudoEuclidean.dualOneForm_frame he, hne]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Tangential curvature tensor `R(x, y)z` constructed from `surfaceSecondFFExt` so as to satisfy
the Gauss equation on `(Fin 4 → ℝ, e24Inner)`. -/
def surfaceCurvExt (η : Fin 4 → ℝ) (e : Fin 4 → Fin 4 → ℝ)
    (hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ) (x y z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let h := surfaceSecondFFExt η e hCoeff
  ∑ j : Fin 2, (η (Fin.castAdd 2 j) *
    (e24Inner (h x (e (Fin.castAdd 2 j))) (h y z) -
      e24Inner (h x z) (h y (e (Fin.castAdd 2 j))))) • e (Fin.castAdd 2 j)

theorem surfaceCurvExt_def (η : Fin 4 → ℝ) (e : Fin 4 → Fin 4 → ℝ)
    (hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ) (x y z : Fin 4 → ℝ) :
    surfaceCurvExt η e hCoeff x y z =
      let h := surfaceSecondFFExt η e hCoeff
      ∑ j : Fin 2, (η (Fin.castAdd 2 j) *
        (e24Inner (h x (e (Fin.castAdd 2 j))) (h y z) -
          e24Inner (h x z) (h y (e (Fin.castAdd 2 j))))) • e (Fin.castAdd 2 j) := rfl

private lemma surfaceSecondFFExt_expand_right {η : Fin 4 → ℝ} {e : Fin 4 → Fin 4 → ℝ}
    (he : PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign η e)
    (hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ) (x w : Fin 4 → ℝ) :
    surfaceSecondFFExt η e hCoeff x w =
      ∑ j : Fin 2, PseudoEuclidean.dualOneForm e24Sign η e (Fin.castAdd 2 j) w •
        surfaceSecondFFExt η e hCoeff x (e (Fin.castAdd 2 j)) := by
  have hcol : ∀ j : Fin 2, surfaceSecondFFExt η e hCoeff x (e (Fin.castAdd 2 j)) =
      ∑ i : Fin 2, PseudoEuclidean.dualOneForm e24Sign η e (Fin.castAdd 2 i) x •
        PseudoEuclidean.secondFFVec η e hCoeff i j := fun j ↦ by
    rw [surfaceSecondFFExt_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp [PseudoEuclidean.dualOneForm_frame he]
    · intro k _ hkj
      have hne : Fin.castAdd 2 k ≠ Fin.castAdd 2 j := fun h ↦ hkj <| by
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd] at hv; exact Fin.ext hv
      simp [PseudoEuclidean.dualOneForm_frame he, hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [surfaceSecondFFExt_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcol j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, mul_comm]

/-- `(surfaceCurvExt, surfaceSecondFFExt)` satisfies `PseudoEuclidean.SatisfiesGaussEq` for every
pseudo-orthonormal frame `e` in `E_2^4`. -/
theorem satisfiesGaussEq_surfaceCurvExt {η : Fin 4 → ℝ} {e : Fin 4 → Fin 4 → ℝ}
    (he : PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign η e)
    (hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    PseudoEuclidean.SatisfiesGaussEq e24Inner e24Inner
      (surfaceCurvExt η e hCoeff) (surfaceSecondFFExt η e hCoeff) := by
  intro x y z w
  set h := surfaceSecondFFExt η e hCoeff
  have hlhs : e24Inner (surfaceCurvExt η e hCoeff x y z) w =
      ∑ j : Fin 2, PseudoEuclidean.dualOneForm e24Sign η e (Fin.castAdd 2 j) w *
        (e24Inner (h x (e (Fin.castAdd 2 j))) (h y z) -
          e24Inner (h x z) (h y (e (Fin.castAdd 2 j)))) := by
    rw [surfaceCurvExt_def, e24Inner_def, PseudoEuclidean.signedInner_sum_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PseudoEuclidean.signedInner_smul_left, PseudoEuclidean.dualOneForm_apply,
      PseudoEuclidean.signedInner_comm e24Sign w, ← e24Inner_def]
    ring
  have h1 : e24Inner (h x w) (h y z) =
      ∑ j : Fin 2, PseudoEuclidean.dualOneForm e24Sign η e (Fin.castAdd 2 j) w *
        e24Inner (h x (e (Fin.castAdd 2 j))) (h y z) := by
    conv_lhs => rw [show h x w = surfaceSecondFFExt η e hCoeff x w from rfl,
      surfaceSecondFFExt_expand_right he hCoeff x w, e24Inner_def,
      PseudoEuclidean.signedInner_sum_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PseudoEuclidean.signedInner_smul_left, ← e24Inner_def]
  have h2 : e24Inner (h x z) (h y w) =
      ∑ j : Fin 2, PseudoEuclidean.dualOneForm e24Sign η e (Fin.castAdd 2 j) w *
        e24Inner (h x z) (h y (e (Fin.castAdd 2 j))) := by
    conv_lhs => rw [show h y w = surfaceSecondFFExt η e hCoeff y w from rfl,
      surfaceSecondFFExt_expand_right he hCoeff y w, e24Inner_def,
      PseudoEuclidean.signedInner_sum_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PseudoEuclidean.signedInner_smul_right, ← e24Inner_def]
  rw [hlhs, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact Gaussian curvature formula via `PseudoEuclidean.surfaceGaussianCurvature_secondFFVec_fin2`
for `surfaceCurvExt`. -/
theorem surfaceGaussianCurvature_surfaceCurvExt {η : Fin 4 → ℝ} {e : Fin 4 → Fin 4 → ℝ}
    (he : PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign η e)
    {hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ} (hsym : PseudoEuclidean.IsSymmetricSecondFF hCoeff) :
    PseudoEuclidean.surfaceGaussianCurvature e24Inner (surfaceCurvExt η e hCoeff)
        (η 0) (η 1) (e 0) (e 1) =
      η 0 * η 1 * (η 2 * (hCoeff 0 0 0 * hCoeff 1 1 0 - hCoeff 0 1 0 ^ 2) +
        η 3 * (hCoeff 0 0 1 * hCoeff 1 1 1 - hCoeff 0 1 1 ^ 2)) := by
  have hg : PseudoEuclidean.SatisfiesGaussEq (PseudoEuclidean.signedInner e24Sign)
      (PseudoEuclidean.signedInner e24Sign) (surfaceCurvExt η e hCoeff)
      (surfaceSecondFFExt η e hCoeff) := by
    simpa only [show e24Inner = PseudoEuclidean.signedInner e24Sign from funext₂ e24Inner_def]
      using satisfiesGaussEq_surfaceCurvExt he hCoeff
  have h := PseudoEuclidean.surfaceGaussianCurvature_secondFFVec_fin2 he hg hsym
    (fun i j ↦ surfaceSecondFFExt_frame he hCoeff i j)
  have heq : e24Inner = PseudoEuclidean.signedInner e24Sign := funext₂ e24Inner_def
  rw [heq]
  simpa [Fin.sum_univ_two] using h

/-- Mean curvature vector `H = (1 / 2) ∑_{i=0}^1 η_i h(e_i, e_i)` of a 2-surface in `E_2^4`
along an adapted pseudo-orthonormal frame with causal signs `η`. -/
def meanCurvVec (η : Fin 4 → ℝ) (e : Fin 4 → Fin 4 → ℝ)
    (hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ) : Fin 4 → ℝ :=
  (1 / 2 : ℝ) • ∑ i : Fin 2, η (Fin.castAdd 2 i) • PseudoEuclidean.secondFFVec η e hCoeff i i

theorem meanCurvVec_def (η : Fin 4 → ℝ) (e : Fin 4 → Fin 4 → ℝ)
    (hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    meanCurvVec η e hCoeff =
      (1 / 2 : ℝ) • ∑ i : Fin 2, η (Fin.castAdd 2 i) •
        PseudoEuclidean.secondFFVec η e hCoeff i i := rfl

/-- Coordinate expansion of `meanCurvVec` in the normal frame `{e_2, e_3}`. -/
theorem meanCurvVec_eq_smul_add_smul (η : Fin 4 → ℝ) (e : Fin 4 → Fin 4 → ℝ)
    (hCoeff : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    meanCurvVec η e hCoeff =
      ((η 0 * η 2 * hCoeff 0 0 0 + η 1 * η 2 * hCoeff 1 1 0) / 2) • e 2 +
      ((η 0 * η 3 * hCoeff 0 0 1 + η 1 * η 3 * hCoeff 1 1 1) / 2) • e 3 := by
  simp only [meanCurvVec_def, PseudoEuclidean.secondFFVec_def, Fin.sum_univ_two]
  rw [show Fin.castAdd 2 (0 : Fin 2) = (0 : Fin 4) from rfl,
    show Fin.castAdd 2 (1 : Fin 2) = (1 : Fin 4) from rfl,
    show Fin.natAdd 2 (0 : Fin 2) = (2 : Fin 4) from rfl,
    show Fin.natAdd 2 (1 : Fin 2) = (3 : Fin 4) from rfl]
  module

end MovingFrameCurvature

end Papers.arxiv_2108_00224
