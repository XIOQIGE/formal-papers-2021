module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in
   $\mathbb R^4_2$", arXiv:2108.00585v1, https://arxiv.org/abs/2108.00585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00585.NaturalEquations

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit General Solution of the Natural PDEs, Möbius Equivalence, and Enneper Surfaces

This module completes the formalization of Sections 6 and 7 of `arXiv:2108.00585v1` under standard
Lean axioms:

1. **Theorem 7.1 (``)**:
   - `exists_canWeierstrass_of_naturalSystem`: every solution `(K, κ)` to
     `IsNaturalSystemSolutionOn K κ δ D` is locally represented by formula `(6.9)`
     (`canWeierstrassK`, `canWeierstrassKappa`) for an admissible quadruple
     `IsCanWeierstrassQuad g₁ h₁ g₂ h₂ J₁ J₂`.
   - `isNaturalSystemSolutionOn_of_canWeierstrassQuad`: conversely, every `IsCanWeierstrassQuad`
     generates a solution to `IsNaturalSystemSolutionOn` via `(6.9)`.
   - `theorem7_1_explicitGeneralSolution`: packages both directions together with surface
     realization (`exists_minimalSurface_of_canWeierstrass`) and the `(g_i, -h_i)` invariance.
2. **Theorem 7.2 (``)**:
   `theorem7_2_sameSolution_iff_mobius` characterizes when two admissible quadruples generate the
   exact same solution `(K, κ)` on `isotropDiamond I₁ I₂` via nondegenerate real Möbius
   transformations `(a₁ d₁ - b₁ c₁)(a₂ d₂ - b₂ c₂) ≠ 0`.
3. **Geometric Enneper Examples (Examples 6.1–6.3 & 7.1–7.2)**:
   connects `enneperSurface1`, `enneperSurface2`, and `enneperSurface3` geometrically
   (`gaussCurvature` and `normalCurvature`) on `enneperNegEDomain` to the explicit rational PDE
   solutions `(enneperSol1K, enneperSol1Kappa)` and `(enneperSol3K, enneperSol3Kappa)`, plus a
   joint intended-domain non-vacuity theorem witnessing Types I, II, and III simultaneously.

## Source correspondence

- `main.tex` (`arXiv:2108.00585v1`):
  - §7 Theorem 7.1 (``):
    `exists_canWeierstrass_of_naturalSystem`, `isNaturalSystemSolutionOn_of_canWeierstrassQuad`,
    `theorem7_1_explicitGeneralSolution`.
  - §7 Theorem 7.2 (``):
    `theorem7_2_sameSolution_iff_mobius`.
  - §6 Examples 6.1–6.3 & §7 Examples 7.1–7.2 (``,
    ``, ``,
    ``, ``):
    `gaussCurvature_enneperSurface1`, `gaussCurvature_enneperSurface2`,
    `gaussCurvature_enneperSurface3`, `enneper_joint_domain_nonvacuity`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff
open Filter Set

namespace Papers.arxiv_2108_00585

/-! ### 1. Theorem 7.1: Explicit General Solution of the Natural PDE System -/

section Theorem71

/-- Forward local Weierstrass representation: every solution `(K, κ)` to
`IsNaturalSystemSolutionOn K κ δ D` is locally represented around any `p₀ ∈ D` by the canonical
Weierstrass curvature formulas (`canWeierstrassK`, `canWeierstrassKappa`) for an admissible
quadruple `(g₁, h₁, g₂, h₂)` on isotropic intervals `J₁, J₂` satisfying `g₁' h₁' > 0`. -/
theorem exists_canWeierstrass_of_naturalSystem {K κ : ℝ × ℝ → ℝ} {δ : ℝ} {D : Set (ℝ × ℝ)}
    {p₀ : ℝ × ℝ} (hsol : IsNaturalSystemSolutionOn K κ δ D) (hp₀ : p₀ ∈ D) :
    ∃ r > 0,
      let J₁ := Set.Ioo (p₀.1 + p₀.2 - r) (p₀.1 + p₀.2 + r)
      let J₂ := Set.Ioo (p₀.1 - p₀.2 - r) (p₀.1 - p₀.2 + r)
      isotropDiamond J₁ J₂ ⊆ D ∧
      ∃ g₁ h₁ g₂ h₂ : ℝ → ℝ,
        IsCanWeierstrassQuad g₁ h₁ g₂ h₂ J₁ J₂ ∧
        (∀ t₁ ∈ J₁, 0 < deriv g₁ t₁ * deriv h₁ t₁) ∧
        ∀ p ∈ isotropDiamond J₁ J₂,
          K p = canWeierstrassK δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2) ∧
          κ p = canWeierstrassKappa δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2) := by
  obtain ⟨r, hr, hsub, g₁, h₁, g₂, h₂, hg₁, hh₁, hg₂, hh₂, hgh₁_pos, hgh₂_ne, hsep, _, hKκ⟩ :=
    exists_local_quadruple_of_naturalSystem hsol hp₀
  refine ⟨r, hr, hsub, g₁, h₁, g₂, h₂,
    ⟨hg₁, hh₁, hg₂, hh₂, fun t₁ ht₁ ↦ (mul_pos (hgh₁_pos t₁ ht₁).1 (hgh₁_pos t₁ ht₁).2).ne',
      fun t₂ ht₂ ↦ mul_ne_zero (hgh₂_ne t₂ ht₂).1 (hgh₂_ne t₂ ht₂).2, hsep⟩,
    fun t₁ ht₁ ↦ mul_pos (hgh₁_pos t₁ ht₁).1 (hgh₁_pos t₁ ht₁).2, fun p hp ↦ ?_⟩
  have ht₁ : p.1 + p.2 ∈ Set.Ioo (p₀.1 + p₀.2 - r) (p₀.1 + p₀.2 + r) := hp.1
  have ht₂ : p.1 - p.2 ∈ Set.Ioo (p₀.1 - p₀.2 - r) (p₀.1 - p₀.2 + r) := hp.2
  rw [canWeierstrassK_eq_liouvilleToNatK δ (hsep _ ht₁ _ ht₂).1 (hsep _ ht₁ _ ht₂).2,
    canWeierstrassKappa_eq_liouvilleToNatKappa δ (hsep _ ht₁ _ ht₂).1 (hsep _ ht₁ _ ht₂).2]
  exact hKκ p hp

/-- Converse Weierstrass construction of solutions: every admissible quadruple `(g₁, h₁, g₂, h₂)`
satisfying `IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂` on open sets `I₁, I₂` generates a solution
`(canWeierstrassK δ g₁ h₁ g₂ h₂ (u+v) (u-v), canWeierstrassKappa δ g₁ h₁ g₂ h₂ (u+v) (u-v))` to
`IsNaturalSystemSolutionOn` on `isotropDiamond I₁ I₂` for each sign `δ ∈ {1, -1}`. -/
theorem isNaturalSystemSolutionOn_of_canWeierstrassQuad {I₁ I₂ : Set ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ}
    {δ : ℝ} (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hδ : δ = 1 ∨ δ = -1)
    (hquad : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂) :
    IsNaturalSystemSolutionOn
      (fun p ↦ canWeierstrassK δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2))
      (fun p ↦ canWeierstrassKappa δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2))
      δ (isotropDiamond I₁ I₂) := by
  have hsol := isNaturalSystemSolutionOn_of_quadruple hI₁ hI₂ hδ hquad.1 hquad.2.1 hquad.2.2.1
    hquad.2.2.2.1
    (fun t₁ ht₁ ↦ left_ne_zero_of_mul (hquad.2.2.2.2.1 t₁ ht₁))
    (fun t₁ ht₁ ↦ right_ne_zero_of_mul (hquad.2.2.2.2.1 t₁ ht₁))
    (fun t₂ ht₂ ↦ left_ne_zero_of_mul (hquad.2.2.2.2.2.1 t₂ ht₂))
    (fun t₂ ht₂ ↦ right_ne_zero_of_mul (hquad.2.2.2.2.2.1 t₂ ht₂))
    (fun t₁ ht₁ t₂ ht₂ ↦ (hquad.2.2.2.2.2.2 t₁ ht₁ t₂ ht₂).1)
    (fun t₁ ht₁ t₂ ht₂ ↦ (hquad.2.2.2.2.2.2 t₁ ht₁ t₂ ht₂).2)
  exact hsol.congr
    (fun p hp ↦ (canWeierstrassK_eq_liouvilleToNatK δ (hquad.2.2.2.2.2.2 _ hp.1 _ hp.2).1
      (hquad.2.2.2.2.2.2 _ hp.1 _ hp.2).2).symm)
    (fun p hp ↦ (canWeierstrassKappa_eq_liouvilleToNatKappa δ
      (hquad.2.2.2.2.2.2 _ hp.1 _ hp.2).1 (hquad.2.2.2.2.2.2 _ hp.1 _ hp.2).2).symm)

/-- Complete explicit general solution characterization for the system of natural equations via the
canonical Weierstrass curvature formulas, including geometric canonical-surface realization for
every admissible quadruple (using the `(g_i, -h_i)` sign symmetry when `g₁' h₁' < 0 < g₂' h₂'`). -/
theorem theorem7_1_explicitGeneralSolution :
    (∀ {K κ : ℝ × ℝ → ℝ} {δ : ℝ} {D : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ},
      IsNaturalSystemSolutionOn K κ δ D → p₀ ∈ D →
      ∃ r > 0,
        let J₁ := Set.Ioo (p₀.1 + p₀.2 - r) (p₀.1 + p₀.2 + r)
        let J₂ := Set.Ioo (p₀.1 - p₀.2 - r) (p₀.1 - p₀.2 + r)
        isotropDiamond J₁ J₂ ⊆ D ∧
        ∃ g₁ h₁ g₂ h₂ : ℝ → ℝ,
          IsCanWeierstrassQuad g₁ h₁ g₂ h₂ J₁ J₂ ∧
          (∀ t₁ ∈ J₁, 0 < deriv g₁ t₁ * deriv h₁ t₁) ∧
          ∀ p ∈ isotropDiamond J₁ J₂,
            K p = canWeierstrassK δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2) ∧
            κ p = canWeierstrassKappa δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2)) ∧
    (∀ {I₁ I₂ : Set ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ} {δ : ℝ},
      IsOpen I₁ → IsOpen I₂ → (δ = 1 ∨ δ = -1) →
      IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂ →
      IsNaturalSystemSolutionOn
        (fun p ↦ canWeierstrassK δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2))
        (fun p ↦ canWeierstrassKappa δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2))
        δ (isotropDiamond I₁ I₂)) ∧
    (∀ {I₁ I₂ : Set ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ} {δ : ℝ},
      IsOpen I₁ → IsPreconnected I₁ → I₁.Nonempty →
      IsOpen I₂ → IsPreconnected I₂ → I₂.Nonempty →
      (δ = 1 ∨ δ = -1) → IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂ →
      ∃ x : ℝ × ℝ → Fin 4 → ℝ,
        ContDiffOn ℝ ∞ x (isotropDiamond I₁ I₂) ∧
        IsMinimalSurfaceOn x (isotropDiamond I₁ I₂) ∧
        (∀ p ∈ isotropDiamond I₁ I₂,
          IsCanonicalIsothermalAt x p ∧ 0 < δ * coeffE x p ∧
          gaussCurvature x p = canWeierstrassK δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2) ∧
          normalCurvature x p = canWeierstrassKappa δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2))) := by
  refine ⟨fun hsol hp₀ ↦ exists_canWeierstrass_of_naturalSystem hsol hp₀,
    fun hI₁ hI₂ hδ hquad ↦ isNaturalSystemSolutionOn_of_canWeierstrassQuad hI₁ hI₂ hδ hquad, ?_⟩
  intro I₁ I₂ g₁ h₁ g₂ h₂ δ hI₁ hI₁c hI₁ne hI₂ hI₂c hI₂ne hδ hquad
  have hreal : ∀ {h₁' h₂' : ℝ → ℝ}, IsCanWeierstrassQuad g₁ h₁' g₂ h₂' I₁ I₂ →
      (∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, deriv g₁ t₁ * deriv h₁' t₁ < 0 → deriv g₂ t₂ * deriv h₂' t₂ < 0) →
      ∃ x : ℝ × ℝ → Fin 4 → ℝ,
        ContDiffOn ℝ ∞ x (isotropDiamond I₁ I₂) ∧ IsMinimalSurfaceOn x (isotropDiamond I₁ I₂) ∧
        ∀ p ∈ isotropDiamond I₁ I₂, IsCanonicalIsothermalAt x p ∧ 0 < δ * coeffE x p ∧
          gaussCurvature x p = canWeierstrassK δ g₁ h₁' g₂ h₂' (p.1 + p.2) (p.1 - p.2) ∧
          normalCurvature x p = canWeierstrassKappa δ g₁ h₁' g₂ h₂' (p.1 + p.2) (p.1 - p.2) := by
    intro h₁' h₂' hq' hord'
    obtain ⟨ω₁, ω₂, α₁, α₂, hω₁, hω₂, hα₁, hα₂, _, hmin, hprop, hrep₁, hrep₂⟩ :=
      exists_minimalSurface_of_canWeierstrass hI₁ hI₁c hI₁ne hI₂ hI₂c hI₂ne hq' hord' hδ
    exact ⟨isoSplitting α₁ α₂, contDiffOn_isoSplitting hα₁ hα₂, hmin, fun p hp ↦
      ⟨(hprop p hp).2.1, (hprop p hp).2.2,
        gaussCurvature_isoSplitting_eq_canWeierstrassK hI₁ hI₁c hI₂ hI₂c hα₁ hα₂ hq' hω₁ hω₂ hδ
          hrep₁ hrep₂ hp.1 hp.2 (hprop p hp).2.2,
        normalCurvature_isoSplitting_eq_canWeierstrassKappa hI₁ hI₁c hI₂ hI₂c hα₁ hα₂ hq' hω₁ hω₂
          hδ hrep₁ hrep₂ hp.1 hp.2 (hprop p hp).2.2⟩⟩
  by_cases hord : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
      deriv g₁ t₁ * deriv h₁ t₁ < 0 → deriv g₂ t₂ * deriv h₂ t₂ < 0
  · exact hreal hquad hord
  · push Not at hord
    obtain ⟨t₁₀, ht₁₀, _, _, hneg₁, _⟩ := hord
    have hcont₁ : ContinuousOn (fun t₁ ↦ deriv g₁ t₁ * deriv h₁ t₁) I₁ :=
      (hquad.1.deriv_of_isOpen hI₁ (m := 0) (by simp)).continuousOn.mul
        (hquad.2.1.deriv_of_isOpen hI₁ (m := 0) (by simp)).continuousOn
    have hall₁ : ∀ t₁ ∈ I₁, deriv g₁ t₁ * deriv h₁ t₁ < 0 := fun t₁ ht₁ ↦ by
      by_contra hge
      have hgt := lt_of_le_of_ne (not_lt.mp hge) (hquad.2.2.2.2.1 t₁ ht₁).symm
      obtain ⟨s, hsI₁, hs0⟩ := (hI₁c.image _ hcont₁).ordConnected.out
        ⟨t₁₀, ht₁₀, rfl⟩ ⟨t₁, ht₁, rfl⟩ ⟨hneg₁.le, hgt.le⟩
      exact hquad.2.2.2.2.1 s hsI₁ hs0
    have hdn₁ : ∀ t ∈ I₁, deriv (fun s ↦ -h₁ s) t = -deriv h₁ t := fun t ht ↦
      ((hquad.2.1.contDiffAt (hI₁.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt.neg.deriv
    have hdn₂ : ∀ t ∈ I₂, deriv (fun s ↦ -h₂ s) t = -deriv h₂ t := fun t ht ↦
      ((hquad.2.2.2.1.contDiffAt (hI₂.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt.neg.deriv
    have hquad_neg : IsCanWeierstrassQuad g₁ (fun s ↦ -h₁ s) g₂ (fun s ↦ -h₂ s) I₁ I₂ :=
      ⟨hquad.1, hquad.2.1.neg, hquad.2.2.1, hquad.2.2.2.1.neg,
        fun t₁ ht₁ ↦ by rw [hdn₁ t₁ ht₁, mul_neg]; exact neg_ne_zero.mpr (hquad.2.2.2.2.1 t₁ ht₁),
        fun t₂ ht₂ ↦ by
          rw [hdn₂ t₂ ht₂, mul_neg]; exact neg_ne_zero.mpr (hquad.2.2.2.2.2.1 t₂ ht₂),
        fun t₁ ht₁ t₂ ht₂ ↦ ⟨(hquad.2.2.2.2.2.2 t₁ ht₁ t₂ ht₂).1,
          fun h0 ↦ (hquad.2.2.2.2.2.2 t₁ ht₁ t₂ ht₂).2 (by linarith)⟩⟩
    have hord_neg : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
        deriv g₁ t₁ * deriv (fun s ↦ -h₁ s) t₁ < 0 →
        deriv g₂ t₂ * deriv (fun s ↦ -h₂ s) t₂ < 0 := fun t₁ ht₁ _ _ hlt ↦ by
      rw [hdn₁ t₁ ht₁, mul_neg] at hlt; linarith [hall₁ t₁ ht₁]
    obtain ⟨x, hxcd, hxmin, hxprop⟩ := hreal hquad_neg hord_neg
    refine ⟨x, hxcd, hxmin, fun p hp ↦ ?_⟩
    obtain ⟨hcan, hE, hK, hκ⟩ := hxprop p hp
    exact ⟨hcan, hE, hK.trans (canWeierstrassK_neg_h δ g₁ h₁ g₂ h₂ _ _),
      hκ.trans (canWeierstrassKappa_neg_h δ g₁ h₁ g₂ h₂ _ _)⟩

end Theorem71

/-! ### 2. Theorem 7.2: Möbius Equivalence of Generating Quadruples -/

section Theorem72

/-- Two admissible quadruples `(g₁, h₁, g₂, h₂)` and `(ghat₁, hhat₁, ghat₂, hhat₂)` on nonempty
open preconnected intervals `I₁, I₂` generate the same canonical Weierstrass curvature pair `(K, κ)`
on `isotropDiamond I₁ I₂` if and only if `(ghat_i, hhat_i)` are related to `(g_i, h_i)` by
nondegenerate real linear-fractional (Möbius) transformations with
`(a₁ d₁ - b₁ c₁)(a₂ d₂ - b₂ c₂) ≠ 0`. -/
theorem theorem7_2_sameSolution_iff_mobius {I₁ I₂ : Set ℝ} {δ : ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : IsPreconnected I₁) (hI₁ne : I₁.Nonempty)
    (hI₂ : IsOpen I₂) (hI₂c : IsPreconnected I₂) (hI₂ne : I₂.Nonempty)
    (hδ : δ = 1 ∨ δ = -1) {g₁ h₁ g₂ h₂ ghat₁ hhat₁ ghat₂ hhat₂ : ℝ → ℝ}
    (hquad : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂)
    (hquad_hat : IsCanWeierstrassQuad ghat₁ hhat₁ ghat₂ hhat₂ I₁ I₂) :
    (∀ p ∈ isotropDiamond I₁ I₂,
      canWeierstrassK δ ghat₁ hhat₁ ghat₂ hhat₂ (p.1 + p.2) (p.1 - p.2) =
        canWeierstrassK δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2) ∧
      canWeierstrassKappa δ ghat₁ hhat₁ ghat₂ hhat₂ (p.1 + p.2) (p.1 - p.2) =
        canWeierstrassKappa δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2)) ↔
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ,
        (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) ≠ 0 ∧
        (∀ t₁ ∈ I₁, c₁ * g₁ t₁ + d₁ ≠ 0 ∧ ghat₁ t₁ = mobius a₁ b₁ c₁ d₁ (g₁ t₁) ∧
          c₂ * h₁ t₁ + d₂ ≠ 0 ∧ hhat₁ t₁ = mobius a₂ b₂ c₂ d₂ (h₁ t₁)) ∧
        (∀ t₂ ∈ I₂, c₁ * g₂ t₂ + d₁ ≠ 0 ∧ ghat₂ t₂ = mobius a₁ b₁ c₁ d₁ (g₂ t₂) ∧
          c₂ * h₂ t₂ + d₂ ≠ 0 ∧ hhat₂ t₂ = mobius a₂ b₂ c₂ d₂ (h₂ t₂)) := by
  have hbridge :
      (∀ p ∈ isotropDiamond I₁ I₂,
        canWeierstrassK δ ghat₁ hhat₁ ghat₂ hhat₂ (p.1 + p.2) (p.1 - p.2) =
          canWeierstrassK δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2) ∧
        canWeierstrassKappa δ ghat₁ hhat₁ ghat₂ hhat₂ (p.1 + p.2) (p.1 - p.2) =
          canWeierstrassKappa δ g₁ h₁ g₂ h₂ (p.1 + p.2) (p.1 - p.2)) ↔
      (∀ p ∈ isotropDiamond I₁ I₂,
        liouvilleToNatK δ (liouvilleFrac ghat₁ ghat₂ (p.1 + p.2) (p.1 - p.2))
            (liouvilleFrac hhat₁ hhat₂ (p.1 + p.2) (p.1 - p.2)) =
          liouvilleToNatK δ (liouvilleFrac g₁ g₂ (p.1 + p.2) (p.1 - p.2))
            (liouvilleFrac h₁ h₂ (p.1 + p.2) (p.1 - p.2)) ∧
        liouvilleToNatKappa δ (liouvilleFrac ghat₁ ghat₂ (p.1 + p.2) (p.1 - p.2))
            (liouvilleFrac hhat₁ hhat₂ (p.1 + p.2) (p.1 - p.2)) =
          liouvilleToNatKappa δ (liouvilleFrac g₁ g₂ (p.1 + p.2) (p.1 - p.2))
            (liouvilleFrac h₁ h₂ (p.1 + p.2) (p.1 - p.2))) := by
    refine forall₂_congr fun p hp ↦ ?_
    have ht₁ : p.1 + p.2 ∈ I₁ := hp.1
    have ht₂ : p.1 - p.2 ∈ I₂ := hp.2
    rw [canWeierstrassK_eq_liouvilleToNatK δ (hquad_hat.2.2.2.2.2.2 _ ht₁ _ ht₂).1
        (hquad_hat.2.2.2.2.2.2 _ ht₁ _ ht₂).2,
      canWeierstrassK_eq_liouvilleToNatK δ (hquad.2.2.2.2.2.2 _ ht₁ _ ht₂).1
        (hquad.2.2.2.2.2.2 _ ht₁ _ ht₂).2,
      canWeierstrassKappa_eq_liouvilleToNatKappa δ (hquad_hat.2.2.2.2.2.2 _ ht₁ _ ht₂).1
        (hquad_hat.2.2.2.2.2.2 _ ht₁ _ ht₂).2,
      canWeierstrassKappa_eq_liouvilleToNatKappa δ (hquad.2.2.2.2.2.2 _ ht₁ _ ht₂).1
        (hquad.2.2.2.2.2.2 _ ht₁ _ ht₂).2]
  rw [hbridge, liouvilleToNat_quadruple_eq_iff_mobius hI₁ hI₁c hI₁ne hI₂ hI₂c hI₂ne hδ
    (hquad.1.differentiableOn (by simp)) (hquad.2.1.differentiableOn (by simp))
    (hquad.2.2.1.differentiableOn (by simp)) (hquad.2.2.2.1.differentiableOn (by simp))
    (hquad_hat.1.differentiableOn (by simp)) (hquad_hat.2.1.differentiableOn (by simp))
    (hquad_hat.2.2.1.differentiableOn (by simp)) (hquad_hat.2.2.2.1.differentiableOn (by simp))
    (fun t₁ ht₁ ↦ left_ne_zero_of_mul (hquad.2.2.2.2.1 t₁ ht₁))
    (fun t₁ ht₁ ↦ right_ne_zero_of_mul (hquad.2.2.2.2.1 t₁ ht₁))
    (fun t₂ ht₂ ↦ left_ne_zero_of_mul (hquad.2.2.2.2.2.1 t₂ ht₂))
    (fun t₂ ht₂ ↦ right_ne_zero_of_mul (hquad.2.2.2.2.2.1 t₂ ht₂))
    (fun t₁ ht₁ ↦ left_ne_zero_of_mul (hquad_hat.2.2.2.2.1 t₁ ht₁))
    (fun t₁ ht₁ ↦ right_ne_zero_of_mul (hquad_hat.2.2.2.2.1 t₁ ht₁))
    (fun t₂ ht₂ ↦ left_ne_zero_of_mul (hquad_hat.2.2.2.2.2.1 t₂ ht₂))
    (fun t₂ ht₂ ↦ right_ne_zero_of_mul (hquad_hat.2.2.2.2.2.1 t₂ ht₂))
    (fun t₁ ht₁ t₂ ht₂ ↦ (hquad.2.2.2.2.2.2 t₁ ht₁ t₂ ht₂).1)
    (fun t₁ ht₁ t₂ ht₂ ↦ (hquad.2.2.2.2.2.2 t₁ ht₁ t₂ ht₂).2)
    (fun t₁ ht₁ t₂ ht₂ ↦ (hquad_hat.2.2.2.2.2.2 t₁ ht₁ t₂ ht₂).1)
    (fun t₁ ht₁ t₂ ht₂ ↦ (hquad_hat.2.2.2.2.2.2 t₁ ht₁ t₂ ht₂).2)]
  constructor
  · rintro ⟨⟨a₁, b₁, c₁, d₁, hd1, hg1, hg2⟩, ⟨a₂, b₂, c₂, d₂, hd2, hh1, hh2⟩⟩
    exact ⟨a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, mul_ne_zero hd1 hd2,
      fun t₁ ht₁ ↦ ⟨(hg1 t₁ ht₁).1, (hg1 t₁ ht₁).2, (hh1 t₁ ht₁).1, (hh1 t₁ ht₁).2⟩,
      fun t₂ ht₂ ↦ ⟨(hg2 t₂ ht₂).1, (hg2 t₂ ht₂).2, (hh2 t₂ ht₂).1, (hh2 t₂ ht₂).2⟩⟩
  · rintro ⟨a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, hmul, h1, h2⟩
    exact ⟨⟨a₁, b₁, c₁, d₁, left_ne_zero_of_mul hmul,
        fun t₁ ht₁ ↦ ⟨(h1 t₁ ht₁).1, (h1 t₁ ht₁).2.1⟩,
        fun t₂ ht₂ ↦ ⟨(h2 t₂ ht₂).1, (h2 t₂ ht₂).2.1⟩⟩,
      ⟨a₂, b₂, c₂, d₂, right_ne_zero_of_mul hmul,
        fun t₁ ht₁ ↦ ⟨(h1 t₁ ht₁).2.2.1, (h1 t₁ ht₁).2.2.2⟩,
        fun t₂ ht₂ ↦ ⟨(h2 t₂ ht₂).2.2.1, (h2 t₂ ht₂).2.2.2⟩⟩⟩

end Theorem72

/-! ### 3. Geometric Enneper Curvatures (Examples 6.1–6.3 & 7.1–7.2) and Non-Vacuity -/

section EnneperExamples

private lemma enneperSurface_curvatures_eq_can {ω₁ k₁ l₁ ω₂ k₂ l₂ : ℝ}
    (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1)
    (hk₁ : k₁ ≠ 0) (hl₁ : l₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hl₂ : l₂ ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ enneperNegEDomain ω₁ k₁ l₁ ω₂ k₂ l₂) :
    gaussCurvature (enneperSurface ω₁ k₁ l₁ ω₂ k₂ l₂) p =
      canWeierstrassK (-1) (fun s ↦ k₁ * s) (fun s ↦ l₁ * s)
        (fun s ↦ k₂ * s) (fun s ↦ l₂ * s) (p.1 + p.2) (p.1 - p.2) ∧
    normalCurvature (enneperSurface ω₁ k₁ l₁ ω₂ k₂ l₂) p =
      canWeierstrassKappa (-1) (fun s ↦ k₁ * s) (fun s ↦ l₁ * s)
        (fun s ↦ k₂ * s) (fun s ↦ l₂ * s) (p.1 + p.2) (p.1 - p.2) := by
  have hp_mem := hp
  rw [mem_enneperNegEDomain_iff] at hp_mem
  let t₁₀ : ℝ := p.1 + p.2
  let t₂₀ : ℝ := p.1 - p.2
  have hk_ne₀ : k₁ * t₁₀ - k₂ * t₂₀ ≠ 0 := fun h0 ↦ by
    rw [show k₁ * (p.1 + p.2) - k₂ * (p.1 - p.2) = k₁ * t₁₀ - k₂ * t₂₀ from rfl, h0, mul_zero,
      zero_mul] at hp_mem
    exact lt_irrefl 0 hp_mem
  have hl_ne₀ : l₁ * t₁₀ - l₂ * t₂₀ ≠ 0 := fun h0 ↦ by
    rw [show l₁ * (p.1 + p.2) - l₂ * (p.1 - p.2) = l₁ * t₁₀ - l₂ * t₂₀ from rfl, h0,
      mul_zero] at hp_mem
    exact lt_irrefl 0 hp_mem
  let M : ℝ := max (|k₁| + |k₂|) (|l₁| + |l₂|) + 1
  have hM : 0 < M := by positivity
  let m : ℝ := min |k₁ * t₁₀ - k₂ * t₂₀| |l₁ * t₁₀ - l₂ * t₂₀|
  have hm : 0 < m := lt_min (abs_pos.mpr hk_ne₀) (abs_pos.mpr hl_ne₀)
  let r : ℝ := m / (2 * M)
  have hr : 0 < r := div_pos hm (by positivity)
  let J₁ : Set ℝ := Set.Ioo (t₁₀ - r) (t₁₀ + r)
  let J₂ : Set ℝ := Set.Ioo (t₂₀ - r) (t₂₀ + r)
  have ht₁₀ : t₁₀ ∈ J₁ := ⟨by linarith, by linarith⟩
  have ht₂₀ : t₂₀ ∈ J₂ := ⟨by linarith, by linarith⟩
  have hsep : ∀ t₁ ∈ J₁, ∀ t₂ ∈ J₂, k₁ * t₁ ≠ k₂ * t₂ ∧ l₁ * t₁ ≠ l₂ * t₂ := by
    intro t₁ ht₁ t₂ ht₂
    have hdt₁ : |t₁ - t₁₀| < r := abs_lt.mpr ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
    have hdt₂ : |t₂ - t₂₀| < r := abs_lt.mpr ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    constructor
    · intro heq
      have hdiff : |(k₁ * t₁ - k₂ * t₂) - (k₁ * t₁₀ - k₂ * t₂₀)| ≤
          (|k₁| + |k₂|) * r := by
        calc |(k₁ * t₁ - k₂ * t₂) - (k₁ * t₁₀ - k₂ * t₂₀)|
            = |k₁ * (t₁ - t₁₀) - k₂ * (t₂ - t₂₀)| := by ring_nf
          _ ≤ |k₁ * (t₁ - t₁₀)| + |k₂ * (t₂ - t₂₀)| := abs_sub _ _
          _ = |k₁| * |t₁ - t₁₀| + |k₂| * |t₂ - t₂₀| := by rw [abs_mul, abs_mul]
          _ ≤ |k₁| * r + |k₂| * r :=
              add_le_add (mul_le_mul_of_nonneg_left hdt₁.le (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hdt₂.le (abs_nonneg _))
          _ = (|k₁| + |k₂|) * r := by ring
      have hle_m : (|k₁| + |k₂|) * r ≤ M * r :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_left (|k₁| + |k₂|) (|l₁| + |l₂|)]) hr.le
      have hMr : M * r = m / 2 := by dsimp only [r]; field_simp [hM.ne']
      rw [heq, sub_self, zero_sub, abs_neg] at hdiff
      linarith [min_le_left |k₁ * t₁₀ - k₂ * t₂₀| |l₁ * t₁₀ - l₂ * t₂₀|]
    · intro heq
      have hdiff : |(l₁ * t₁ - l₂ * t₂) - (l₁ * t₁₀ - l₂ * t₂₀)| ≤
          (|l₁| + |l₂|) * r := by
        calc |(l₁ * t₁ - l₂ * t₂) - (l₁ * t₁₀ - l₂ * t₂₀)|
            = |l₁ * (t₁ - t₁₀) - l₂ * (t₂ - t₂₀)| := by ring_nf
          _ ≤ |l₁ * (t₁ - t₁₀)| + |l₂ * (t₂ - t₂₀)| := abs_sub _ _
          _ = |l₁| * |t₁ - t₁₀| + |l₂| * |t₂ - t₂₀| := by rw [abs_mul, abs_mul]
          _ ≤ |l₁| * r + |l₂| * r :=
              add_le_add (mul_le_mul_of_nonneg_left hdt₁.le (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hdt₂.le (abs_nonneg _))
          _ = (|l₁| + |l₂|) * r := by ring
      have hle_m : (|l₁| + |l₂|) * r ≤ M * r :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_right (|k₁| + |k₂|) (|l₁| + |l₂|)]) hr.le
      have hMr : M * r = m / 2 := by dsimp only [r]; field_simp [hM.ne']
      rw [heq, sub_self, zero_sub, abs_neg] at hdiff
      linarith [min_le_right |k₁ * t₁₀ - k₂ * t₂₀| |l₁ * t₁₀ - l₂ * t₂₀|]
  have hdk₁ : ∀ t : ℝ, deriv (fun s : ℝ ↦ k₁ * s) t = k₁ := fun _ ↦ by simp
  have hdl₁ : ∀ t : ℝ, deriv (fun s : ℝ ↦ l₁ * s) t = l₁ := fun _ ↦ by simp
  have hdk₂ : ∀ t : ℝ, deriv (fun s : ℝ ↦ k₂ * s) t = k₂ := fun _ ↦ by simp
  have hdl₂ : ∀ t : ℝ, deriv (fun s : ℝ ↦ l₂ * s) t = l₂ := fun _ ↦ by simp
  have hquad : IsCanWeierstrassQuad (fun s ↦ k₁ * s) (fun s ↦ l₁ * s)
      (fun s ↦ k₂ * s) (fun s ↦ l₂ * s) J₁ J₂ :=
    ⟨contDiffOn_const.mul contDiffOn_id, contDiffOn_const.mul contDiffOn_id,
      contDiffOn_const.mul contDiffOn_id, contDiffOn_const.mul contDiffOn_id,
      fun t₁ _ ↦ by rw [hdk₁, hdl₁]; exact mul_ne_zero hk₁ hl₁,
      fun t₂ _ ↦ by rw [hdk₂, hdl₂]; exact mul_ne_zero hk₂ hl₂, hsep⟩
  have hE := (isMinimalSurfaceOn_enneperSurface hω₁ hω₂ hk₁ hl₁ hk₂ hl₂).2.2.1 p hp
  have hsign : 0 < (-1 : ℝ) * coeffE (isoSplitting (enneperNullCurve ω₁ k₁ l₁)
      (enneperNullCurve ω₂ k₂ l₂)) p := by
    rw [← enneperSurface_def]; linarith
  have hrep₁ : ∀ t₁ ∈ J₁, deriv (enneperNullCurve ω₁ k₁ l₁) t₁ =
      weierstrassNatNullDeriv ω₁ (fun s ↦ k₁ * s) (fun s ↦ l₁ * s) t₁ := fun t₁ _ ↦ by
    rw [deriv_enneperNullCurve, enneperNullCurveDeriv_eq_weierstrassNatNullDeriv]
  have hrep₂ : ∀ t₂ ∈ J₂, deriv (enneperNullCurve ω₂ k₂ l₂) t₂ =
      weierstrassNatNullDeriv ω₂ (fun s ↦ k₂ * s) (fun s ↦ l₂ * s) t₂ := fun t₂ _ ↦ by
    rw [deriv_enneperNullCurve, enneperNullCurveDeriv_eq_weierstrassNatNullDeriv]
  have hcd₁ := (contDiff_enneperNullCurve ω₁ k₁ l₁).contDiffOn (s := J₁)
  have hcd₂ := (contDiff_enneperNullCurve ω₂ k₂ l₂).contDiffOn (s := J₂)
  rw [enneperSurface_def]
  exact ⟨gaussCurvature_isoSplitting_eq_canWeierstrassK isOpen_Ioo isPreconnected_Ioo
      isOpen_Ioo isPreconnected_Ioo hcd₁ hcd₂ hquad hω₁ hω₂ (Or.inr rfl) hrep₁ hrep₂
      ht₁₀ ht₂₀ hsign,
    normalCurvature_isoSplitting_eq_canWeierstrassKappa isOpen_Ioo isPreconnected_Ioo
      isOpen_Ioo isPreconnected_Ioo hcd₁ hcd₂ hquad hω₁ hω₂ (Or.inr rfl) hrep₁ hrep₂
      ht₁₀ ht₂₀ hsign⟩

/-- On `enneperNegEDomain ω₁ 2 1 ω₂ 1 2 ⊆ enneperDom1`, the geometric curvatures of the Type I
Enneper surface `enneperSurface1 ω₁ ω₂` coincide with `(enneperSol1K, enneperSol1Kappa)`. -/
theorem gaussCurvature_enneperSurface1 {ω₁ ω₂ : ℝ} (hω₁ : ω₁ = 1 ∨ ω₁ = -1)
    (hω₂ : ω₂ = 1 ∨ ω₂ = -1) :
    enneperNegEDomain ω₁ 2 1 ω₂ 1 2 ⊆ enneperDom1 ∧
      ∀ p ∈ enneperNegEDomain ω₁ 2 1 ω₂ 1 2,
        gaussCurvature (enneperSurface1 ω₁ ω₂) p = enneperSol1K p ∧
        normalCurvature (enneperSurface1 ω₁ ω₂) p = enneperSol1Kappa p := by
  have hsub : enneperNegEDomain ω₁ 2 1 ω₂ 1 2 ⊆ enneperDom1 := fun p hp ↦ by
    rw [mem_enneperNegEDomain_iff] at hp
    rw [mem_enneperDom1_iff, show p.1 ^ 2 - 9 * p.2 ^ 2 =
        -((2 * (p.1 + p.2) - 1 * (p.1 - p.2)) * (1 * (p.1 + p.2) - 2 * (p.1 - p.2))) by ring]
    intro h0
    rw [neg_eq_zero] at h0
    rcases mul_eq_zero.mp h0 with ha | hb
    · rw [ha, mul_zero, zero_mul] at hp; exact lt_irrefl 0 hp
    · rw [hb, mul_zero] at hp; exact lt_irrefl 0 hp
  refine ⟨hsub, fun p hp ↦ ?_⟩
  have ha : 2 * (p.1 + p.2) - (p.1 - p.2) ≠ 0 := fun h0 ↦ by
    have h0' : 2 * (p.1 + p.2) - 1 * (p.1 - p.2) = 0 := by linarith
    rw [mem_enneperNegEDomain_iff, h0', mul_zero, zero_mul] at hp; exact lt_irrefl 0 hp
  have hb : (p.1 + p.2) - 2 * (p.1 - p.2) ≠ 0 := fun h0 ↦ by
    have h0' : 1 * (p.1 + p.2) - 2 * (p.1 - p.2) = 0 := by linarith
    rw [mem_enneperNegEDomain_iff, h0', mul_zero] at hp; exact lt_irrefl 0 hp
  obtain ⟨hK, hκ⟩ := enneperSurface_curvatures_eq_can hω₁ hω₂ (by norm_num) one_ne_zero one_ne_zero
    (by norm_num) hp
  obtain ⟨hK1, hκ1⟩ := enneperSurface1_curvatures ha hb
  rw [enneperSurface1_def, hK, hκ, hK1, hκ1, enneperSol1K_def, enneperSol1Kappa_def]
  have hden : |((p.1 + p.2) - 2 * (p.1 - p.2)) * (2 * (p.1 + p.2) - (p.1 - p.2))| =
      |p.1 ^ 2 - 9 * p.2 ^ 2| := by
    rw [show ((p.1 + p.2) - 2 * (p.1 - p.2)) * (2 * (p.1 + p.2) - (p.1 - p.2)) =
        -(p.1 ^ 2 - 9 * p.2 ^ 2) by ring, abs_neg]
  rw [hden]
  exact ⟨by congr 1; ring, by congr 1; ring⟩

/-- On `enneperNegEDomain ω₁ 2 (-1) ω₂ 1 (-2) ⊆ enneperDom1`, the Type II Enneper surface
`enneperSurface2 ω₁ ω₂` also has geometric curvatures `(enneperSol1K, enneperSol1Kappa)`. -/
theorem gaussCurvature_enneperSurface2 {ω₁ ω₂ : ℝ} (hω₁ : ω₁ = 1 ∨ ω₁ = -1)
    (hω₂ : ω₂ = 1 ∨ ω₂ = -1) :
    enneperNegEDomain ω₁ 2 (-1) ω₂ 1 (-2) ⊆ enneperDom1 ∧
      ∀ p ∈ enneperNegEDomain ω₁ 2 (-1) ω₂ 1 (-2),
        gaussCurvature (enneperSurface2 ω₁ ω₂) p = enneperSol1K p ∧
        normalCurvature (enneperSurface2 ω₁ ω₂) p = enneperSol1Kappa p := by
  have hsub : enneperNegEDomain ω₁ 2 (-1) ω₂ 1 (-2) ⊆ enneperDom1 := fun p hp ↦ by
    rw [mem_enneperNegEDomain_iff] at hp
    rw [mem_enneperDom1_iff, show p.1 ^ 2 - 9 * p.2 ^ 2 =
        (2 * (p.1 + p.2) - 1 * (p.1 - p.2)) * ((-1) * (p.1 + p.2) - (-2) * (p.1 - p.2)) by ring]
    intro h0
    rcases mul_eq_zero.mp h0 with ha | hb
    · rw [ha, mul_zero, zero_mul] at hp; exact lt_irrefl 0 hp
    · rw [hb, mul_zero] at hp; exact lt_irrefl 0 hp
  refine ⟨hsub, fun p hp ↦ ?_⟩
  have ha : 2 * (p.1 + p.2) - (p.1 - p.2) ≠ 0 := fun h0 ↦ by
    have h0' : 2 * (p.1 + p.2) - 1 * (p.1 - p.2) = 0 := by linarith
    rw [mem_enneperNegEDomain_iff, h0', mul_zero, zero_mul] at hp; exact lt_irrefl 0 hp
  have hb : (p.1 + p.2) - 2 * (p.1 - p.2) ≠ 0 := fun h0 ↦ by
    have h0' : (-1) * (p.1 + p.2) - (-2) * (p.1 - p.2) = 0 := by linarith
    rw [mem_enneperNegEDomain_iff, h0', mul_zero] at hp; exact lt_irrefl 0 hp
  obtain ⟨hK, hκ⟩ := enneperSurface_curvatures_eq_can hω₁ hω₂ (by norm_num) (by norm_num)
    one_ne_zero (by norm_num) hp
  obtain ⟨hK2, hκ2⟩ := enneperSurface2_curvatures ha hb
  rw [enneperSurface2_def, hK, hκ, hK2, hκ2, enneperSol1K_def, enneperSol1Kappa_def]
  have hden : |((p.1 + p.2) - 2 * (p.1 - p.2)) * (2 * (p.1 + p.2) - (p.1 - p.2))| =
      |p.1 ^ 2 - 9 * p.2 ^ 2| := by
    rw [show ((p.1 + p.2) - 2 * (p.1 - p.2)) * (2 * (p.1 + p.2) - (p.1 - p.2)) =
        -(p.1 ^ 2 - 9 * p.2 ^ 2) by ring, abs_neg]
  rw [hden]
  exact ⟨by congr 1; ring, by congr 1; ring⟩

/-- On `enneperNegEDomain ω₁ 2 1 ω₂ 1 (-2) ⊆ enneperDom3`, the geometric curvatures of the Type III
Enneper surface `enneperSurface3 ω₁ ω₂` coincide with `(enneperSol3K, enneperSol3Kappa)`. -/
theorem gaussCurvature_enneperSurface3 {ω₁ ω₂ : ℝ} (hω₁ : ω₁ = 1 ∨ ω₁ = -1)
    (hω₂ : ω₂ = 1 ∨ ω₂ = -1) :
    enneperNegEDomain ω₁ 2 1 ω₂ 1 (-2) ⊆ enneperDom3 ∧
      ∀ p ∈ enneperNegEDomain ω₁ 2 1 ω₂ 1 (-2),
        gaussCurvature (enneperSurface3 ω₁ ω₂) p = enneperSol3K p ∧
        normalCurvature (enneperSurface3 ω₁ ω₂) p = enneperSol3Kappa p := by
  have hsub : enneperNegEDomain ω₁ 2 1 ω₂ 1 (-2) ⊆ enneperDom3 := fun p hp ↦ by
    rw [mem_enneperNegEDomain_iff] at hp
    rw [mem_enneperDom3_iff, show 3 * p.1 ^ 2 + 8 * p.1 * p.2 - 3 * p.2 ^ 2 =
        (2 * (p.1 + p.2) - 1 * (p.1 - p.2)) * (1 * (p.1 + p.2) - (-2) * (p.1 - p.2)) by ring]
    intro h0
    rcases mul_eq_zero.mp h0 with ha | hc
    · rw [ha, mul_zero, zero_mul] at hp; exact lt_irrefl 0 hp
    · rw [hc, mul_zero] at hp; exact lt_irrefl 0 hp
  refine ⟨hsub, fun p hp ↦ ?_⟩
  have ha : 2 * (p.1 + p.2) - (p.1 - p.2) ≠ 0 := fun h0 ↦ by
    have h0' : 2 * (p.1 + p.2) - 1 * (p.1 - p.2) = 0 := by linarith
    rw [mem_enneperNegEDomain_iff, h0', mul_zero, zero_mul] at hp; exact lt_irrefl 0 hp
  have hc : (p.1 + p.2) + 2 * (p.1 - p.2) ≠ 0 := fun h0 ↦ by
    have h0' : 1 * (p.1 + p.2) - (-2) * (p.1 - p.2) = 0 := by linarith
    rw [mem_enneperNegEDomain_iff, h0', mul_zero] at hp; exact lt_irrefl 0 hp
  obtain ⟨hK, hκ⟩ := enneperSurface_curvatures_eq_can hω₁ hω₂ (by norm_num) one_ne_zero
    one_ne_zero (by norm_num) hp
  obtain ⟨hK3, hκ3⟩ := enneperSurface3_curvatures ha hc
  rw [enneperSurface3_def, hK, hκ, hK3, hκ3, enneperSol3K_def, enneperSol3Kappa_def]
  have hden : |((p.1 + p.2) + 2 * (p.1 - p.2)) * (2 * (p.1 + p.2) - (p.1 - p.2))| =
      |3 * p.1 ^ 2 + 8 * p.1 * p.2 - 3 * p.2 ^ 2| := by
    rw [show ((p.1 + p.2) + 2 * (p.1 - p.2)) * (2 * (p.1 + p.2) - (p.1 - p.2)) =
        3 * p.1 ^ 2 + 8 * p.1 * p.2 - 3 * p.2 ^ 2 by ring]
  rw [hden]
  exact ⟨by congr 1; ring, by congr 1; ring⟩

/-- Joint intended-domain non-vacuity check: exhibits concrete non-degenerate Type I
(`enneperSurface1 1 1`), Type II (`enneperSurface2 1 1`), and Type III (`enneperSurface3 1 1`)
canonical minimal Lorentz surfaces jointly satisfying `IsMinimalSurfaceOn`,
`IsCanonicalIsothermalAt`, exact geometric curvature evaluation, and `IsNaturalSystemSolutionOn` on
nonempty open domains (without vacuous or trivial flat witnesses). -/
theorem enneper_joint_domain_nonvacuity :
    (let D₁ := enneperNegEDomain 1 2 1 1 1 2;
      ((1 : ℝ), (1 : ℝ)) ∈ D₁ ∧
      ContDiffOn ℝ ∞ (enneperSurface1 1 1) D₁ ∧
      IsMinimalSurfaceOn (enneperSurface1 1 1) D₁ ∧
      (∀ p ∈ D₁, IsCanonicalIsothermalAt (enneperSurface1 1 1) p ∧
        IsFirstTypeAt (enneperSurface1 1 1) p ∧ coeffE (enneperSurface1 1 1) p < 0 ∧
        gaussCurvature (enneperSurface1 1 1) p = enneperSol1K p ∧
        normalCurvature (enneperSurface1 1 1) p = enneperSol1Kappa p) ∧
      IsNaturalSystemSolutionOn (gaussCurvature (enneperSurface1 1 1))
        (normalCurvature (enneperSurface1 1 1)) (-1) D₁) ∧
    (let D₂ := enneperNegEDomain 1 2 (-1) 1 1 (-2);
      ((1 : ℝ), (0 : ℝ)) ∈ D₂ ∧
      ContDiffOn ℝ ∞ (enneperSurface2 1 1) D₂ ∧
      IsMinimalSurfaceOn (enneperSurface2 1 1) D₂ ∧
      (∀ p ∈ D₂, IsCanonicalIsothermalAt (enneperSurface2 1 1) p ∧
        IsSecondTypeAt (enneperSurface2 1 1) p ∧ coeffE (enneperSurface2 1 1) p < 0 ∧
        gaussCurvature (enneperSurface2 1 1) p = enneperSol1K p ∧
        normalCurvature (enneperSurface2 1 1) p = enneperSol1Kappa p) ∧
      IsNaturalSystemSolutionOn (gaussCurvature (enneperSurface2 1 1))
        (normalCurvature (enneperSurface2 1 1)) (-1) D₂) ∧
    (let D₃ := enneperNegEDomain 1 2 1 1 1 (-2);
      ((1 : ℝ), (1 : ℝ)) ∈ D₃ ∧
      ContDiffOn ℝ ∞ (enneperSurface3 1 1) D₃ ∧
      IsMinimalSurfaceOn (enneperSurface3 1 1) D₃ ∧
      (∀ p ∈ D₃, IsCanonicalIsothermalAt (enneperSurface3 1 1) p ∧
        IsThirdTypeAt (enneperSurface3 1 1) p ∧ coeffE (enneperSurface3 1 1) p < 0 ∧
        gaussCurvature (enneperSurface3 1 1) p = enneperSol3K p ∧
        normalCurvature (enneperSurface3 1 1) p = enneperSol3Kappa p) ∧
      IsNaturalSystemSolutionOn (gaussCurvature (enneperSurface3 1 1))
        (normalCurvature (enneperSurface3 1 1)) (-1) D₃) := by
  obtain ⟨hm1, hcd1, hmin1, hprop1⟩ := isMinimalSurfaceOn_enneperSurface1 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨_, hcurv1⟩ := gaussCurvature_enneperSurface1 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨hm2, hcd2, hmin2, hprop2⟩ := isMinimalSurfaceOn_enneperSurface2 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨_, hcurv2⟩ := gaussCurvature_enneperSurface2 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨hm3, hcd3, hmin3, hprop3⟩ := isMinimalSurfaceOn_enneperSurface3 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨_, hcurv3⟩ := gaussCurvature_enneperSurface3 (Or.inl rfl) (Or.inl rfl)
  refine ⟨⟨hm1, hcd1.contDiffOn, hmin1, fun p hp ↦ ⟨(hprop1 p hp).2.1, (hprop1 p hp).2.2,
      (hprop1 p hp).1, (hcurv1 p hp).1, (hcurv1 p hp).2⟩, ?_⟩,
    ⟨hm2, hcd2.contDiffOn, hmin2, fun p hp ↦ ⟨(hprop2 p hp).2.1, (hprop2 p hp).2.2,
      (hprop2 p hp).1, (hcurv2 p hp).1, (hcurv2 p hp).2⟩, ?_⟩,
    ⟨hm3, hcd3.contDiffOn, hmin3, fun p hp ↦ ⟨(hprop3 p hp).2.1, (hprop3 p hp).2.2,
      (hprop3 p hp).1, (hcurv3 p hp).1, (hcurv3 p hp).2⟩, ?_⟩⟩
  · exact naturalSystem_of_canonicalMinimalSurface (isOpen_enneperNegEDomain _ _ _ _ _ _)
      hcd1.contDiffOn hmin1 (fun p hp ↦ (hprop1 p hp).2.1) (Or.inr rfl)
      (fun p hp ↦ by linarith [(hprop1 p hp).1])
  · exact naturalSystem_of_canonicalMinimalSurface (isOpen_enneperNegEDomain _ _ _ _ _ _)
      hcd2.contDiffOn hmin2 (fun p hp ↦ (hprop2 p hp).2.1) (Or.inr rfl)
      (fun p hp ↦ by linarith [(hprop2 p hp).1])
  · exact naturalSystem_of_canonicalMinimalSurface (isOpen_enneperNegEDomain _ _ _ _ _ _)
      hcd3.contDiffOn hmin3 (fun p hp ↦ (hprop3 p hp).2.1) (Or.inr rfl)
      (fun p hp ↦ by linarith [(hprop3 p hp).1])

end EnneperExamples

end Papers.arxiv_2108_00585
