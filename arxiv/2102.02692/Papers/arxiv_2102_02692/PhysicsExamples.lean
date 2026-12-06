module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. P. Fatelo, N. Martins-Ferreira,
   "Mobility spaces and geodesics for the n-sphere", arXiv:2102.02692v1,
   https://arxiv.org/abs/2102.02692v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2102_02692.ProductConstruction

/-!
# Physical Examples of Mobi Spaces

This module formalizes Subsection 4.3 and the damped-oscillator
non-affineness analysis of Subsection 4.5 of Fatelo and
Martins-Ferreira, *Mobility spaces and geodesics for the n-sphere* (`arXiv:2102.02692v1`),
covering projectile motion with constant acceleration and critically damped, overdamped, and
underdamped harmonic oscillators.

## Main declarations

- `Papers.arxiv_2102_02692.affineMobiSpaceProjectile`: Example 4.3(1), affine mobi space of
  projectile trajectories.
- `Papers.arxiv_2102_02692.affineMobiSpaceCriticalDamping`: Example 4.3(2a), affine mobi space
  of the critically damped harmonic oscillator.
- `Papers.arxiv_2102_02692.mobiSpaceOverdamping`: Example 4.3(2b),
  mobi space of the overdamped harmonic oscillator.
- `Papers.arxiv_2102_02692.not_affine_overdamping`: Subsection 4.5,
  proof that the overdamped harmonic oscillator mobi space is not affine for `α ≠ β`.
- `Papers.arxiv_2102_02692.mobiSpaceUnderdamping`: Example 4.3(2c),
  mobi space of the underdamped harmonic oscillator.
- `Papers.arxiv_2102_02692.not_affine_underdamping`: Subsection 4.5,
  proof that the underdamped harmonic oscillator mobi space is not affine.

## Source correspondence

- Subsection 4.3
- Subsection 4.5 (harmonic oscillator case)
-/

public section

namespace Papers.arxiv_2102_02692

open MobiAlgebra MobiSpace

section PhysicsExamples

/-- Example 4.3(1): projectile motion with constant
acceleration parameter `k : EuclideanSpace ℝ (Fin n)` defines an affine `unitInterval`-mobi
space on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def affineMobiSpaceProjectile {n : ℕ} (k : EuclideanSpace ℝ (Fin n)) :
    AffineMobiSpace unitInterval (EuclideanSpace ℝ (Fin n) × ℝ) where
  q p₁ a p₂ :=
    (p₁.1 + (a : ℝ) • (p₂.1 - p₁.1) + ((a : ℝ) * (1 - (a : ℝ)) * (p₂.2 - p₁.2) ^ 2) • k,
      p₁.2 + (a : ℝ) * (p₂.2 - p₁.2))
  space_0 p₁ p₂ := by
    apply Prod.ext <;> { dsimp; simp }
  space_1 p₁ p₂ := by
    apply Prod.ext <;> { dsimp; simp }
  space_idem p₁ a := by
    apply Prod.ext <;> { dsimp; simp }
  space_cancel {p₁ p₂ p₂'} heq := by
    have hs : p₂.2 = p₂'.2 := by
      have h2 := congrArg Prod.snd heq
      change p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2) = p₁.2 + (1 / 2 : ℝ) * (p₂'.2 - p₁.2) at h2
      linarith
    have hx := congrArg Prod.fst heq
    dsimp at hx
    rw [hs] at hx
    have h1 : (1 / 2 : ℝ) • (p₂.1 - p₁.1) = (1 / 2 : ℝ) • (p₂'.1 - p₁.1) :=
      add_left_cancel (add_right_cancel hx)
    have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • (p₂.1 - p₁.1)) =
        (2 : ℝ) • ((1 / 2 : ℝ) • (p₂'.1 - p₁.1)) := congrArg ((2 : ℝ) • ·) h1
    simp only [smul_smul] at h2
    norm_num at h2
    exact Prod.ext h2 hs
  space_homo p₁ p₂ a b c := by
    apply Prod.ext
    · dsimp
      have hring : ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ)) *
          (1 - ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ))) * (p₂.2 - p₁.2) ^ 2 =
        (1 - (b : ℝ)) * ((a : ℝ) * (1 - (a : ℝ)) * (p₂.2 - p₁.2) ^ 2) +
        (b : ℝ) * ((c : ℝ) * (1 - (c : ℝ)) * (p₂.2 - p₁.2) ^ 2) +
        (b : ℝ) * (1 - (b : ℝ)) * ((p₁.2 + (c : ℝ) * (p₂.2 - p₁.2)) -
          (p₁.2 + (a : ℝ) * (p₂.2 - p₁.2))) ^ 2 := by ring
      rw [hring]
      module
    · dsimp
      ring
  space_affine p₁ p₂ r₁ r₂ a := by
    apply Prod.ext
    · dsimp
      have hk : ((1 - (1 / 2 : ℝ)) * ((a : ℝ) * (1 - (a : ℝ)) * (r₁.2 - p₁.2) ^ 2) +
          (1 / 2 : ℝ) * ((a : ℝ) * (1 - (a : ℝ)) * (r₂.2 - p₂.2) ^ 2) +
          (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * ((p₂.2 + (a : ℝ) * (r₂.2 - p₂.2)) -
            (p₁.2 + (a : ℝ) * (r₁.2 - p₁.2))) ^ 2) • k =
        ((1 - (a : ℝ)) * ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (p₂.2 - p₁.2) ^ 2) +
        (a : ℝ) * ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (r₂.2 - r₁.2) ^ 2) +
        (a : ℝ) * (1 - (a : ℝ)) * ((r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2)) -
          (p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2))) ^ 2) • k := by
        congr 1
        ring
      calc
        p₁.1 + (a : ℝ) • (r₁.1 - p₁.1) + ((a : ℝ) * (1 - (a : ℝ)) * (r₁.2 - p₁.2) ^ 2) • k +
              (1 / 2 : ℝ) • (p₂.1 + (a : ℝ) • (r₂.1 - p₂.1) +
                ((a : ℝ) * (1 - (a : ℝ)) * (r₂.2 - p₂.2) ^ 2) • k -
                (p₁.1 + (a : ℝ) • (r₁.1 - p₁.1) +
                  ((a : ℝ) * (1 - (a : ℝ)) * (r₁.2 - p₁.2) ^ 2) • k)) +
              ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) *
                ((p₂.2 + (a : ℝ) * (r₂.2 - p₂.2)) - (p₁.2 + (a : ℝ) * (r₁.2 - p₁.2))) ^ 2) • k
          = (p₁.1 + (a : ℝ) • (r₁.1 - p₁.1) +
              (1 / 2 : ℝ) • ((p₂.1 + (a : ℝ) • (r₂.1 - p₂.1)) - (p₁.1 + (a : ℝ) • (r₁.1 - p₁.1)))) +
            ((1 - (1 / 2 : ℝ)) * ((a : ℝ) * (1 - (a : ℝ)) * (r₁.2 - p₁.2) ^ 2) +
              (1 / 2 : ℝ) * ((a : ℝ) * (1 - (a : ℝ)) * (r₂.2 - p₂.2) ^ 2) +
              (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * ((p₂.2 + (a : ℝ) * (r₂.2 - p₂.2)) -
                (p₁.2 + (a : ℝ) * (r₁.2 - p₁.2))) ^ 2) • k := by module
        _ = (p₁.1 + (1 / 2 : ℝ) • (p₂.1 - p₁.1) +
              (a : ℝ) • ((r₁.1 + (1 / 2 : ℝ) • (r₂.1 - r₁.1)) -
                (p₁.1 + (1 / 2 : ℝ) • (p₂.1 - p₁.1)))) +
            ((1 - (a : ℝ)) * ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (p₂.2 - p₁.2) ^ 2) +
              (a : ℝ) * ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (r₂.2 - r₁.2) ^ 2) +
              (a : ℝ) * (1 - (a : ℝ)) * ((r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2)) -
                (p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2))) ^ 2) • k := by
            rw [hk]
            module
        _ = p₁.1 + (1 / 2 : ℝ) • (p₂.1 - p₁.1) +
              ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (p₂.2 - p₁.2) ^ 2) • k +
              (a : ℝ) • (r₁.1 + (1 / 2 : ℝ) • (r₂.1 - r₁.1) +
                ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (r₂.2 - r₁.2) ^ 2) • k -
                (p₁.1 + (1 / 2 : ℝ) • (p₂.1 - p₁.1) +
                  ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (p₂.2 - p₁.2) ^ 2) • k)) +
              ((a : ℝ) * (1 - (a : ℝ)) *
                ((r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2)) -
                  (p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2))) ^ 2) • k := by
            module
    · dsimp
      ring

/-- Example 4.3(2a): critically damped harmonic oscillator with
damping parameter `α : ℝ` defines an affine `unitInterval`-mobi space on `ℝ × ℝ`. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def affineMobiSpaceCriticalDamping (α : ℝ) :
    AffineMobiSpace unitInterval (ℝ × ℝ) where
  q p₁ a p₂ :=
    ((1 - (a : ℝ)) * p₁.1 * Real.exp (α * (a : ℝ) * (p₂.2 - p₁.2)) +
      (a : ℝ) * p₂.1 * Real.exp (α * (1 - (a : ℝ)) * (p₁.2 - p₂.2)),
      p₁.2 + (a : ℝ) * (p₂.2 - p₁.2))
  space_0 p₁ p₂ := by
    ext <;> { dsimp; simp }
  space_1 p₁ p₂ := by
    ext <;> { dsimp; simp }
  space_idem p₁ a := by
    ext
    · dsimp
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      ring
    · dsimp
      ring
  space_cancel {p₁ p₂ p₂'} heq := by
    have hs : p₂.2 = p₂'.2 := by
      have h2 := congrArg Prod.snd heq
      dsimp at h2
      linarith
    have hx := congrArg Prod.fst heq
    dsimp at hx
    rw [hs] at hx
    have hexp : Real.exp (α * (1 - (1 / 2 : ℝ)) * (p₁.2 - p₂'.2)) ≠ 0 := Real.exp_ne_zero _
    have hmul : (1 / 2 : ℝ) * p₂.1 * Real.exp (α * (1 - (1 / 2 : ℝ)) * (p₁.2 - p₂'.2)) =
        (1 / 2 : ℝ) * p₂'.1 * Real.exp (α * (1 - (1 / 2 : ℝ)) * (p₁.2 - p₂'.2)) :=
      add_left_cancel hx
    have hx_eq : p₂.1 = p₂'.1 := by
      have h1 := mul_right_cancel₀ hexp hmul
      linarith
    exact Prod.ext hx_eq hs
  space_homo p₁ p₂ a b c := by
    apply Prod.ext
    · dsimp
      have he1 : α * (a : ℝ) * (p₂.2 - p₁.2) +
          α * (b : ℝ) * ((p₁.2 + (c : ℝ) * (p₂.2 - p₁.2)) - (p₁.2 + (a : ℝ) * (p₂.2 - p₁.2))) =
          α * ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ)) * (p₂.2 - p₁.2) := by ring
      have he2 : α * (c : ℝ) * (p₂.2 - p₁.2) +
          α * (1 - (b : ℝ)) *
            ((p₁.2 + (a : ℝ) * (p₂.2 - p₁.2)) - (p₁.2 + (c : ℝ) * (p₂.2 - p₁.2))) =
          α * ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ)) * (p₂.2 - p₁.2) := by ring
      have he3 : α * (1 - (a : ℝ)) * (p₁.2 - p₂.2) +
          α * (b : ℝ) * ((p₁.2 + (c : ℝ) * (p₂.2 - p₁.2)) - (p₁.2 + (a : ℝ) * (p₂.2 - p₁.2))) =
          α * (1 - ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ))) * (p₁.2 - p₂.2) := by ring
      have he4 : α * (1 - (c : ℝ)) * (p₁.2 - p₂.2) +
          α * (1 - (b : ℝ)) *
            ((p₁.2 + (a : ℝ) * (p₂.2 - p₁.2)) - (p₁.2 + (c : ℝ) * (p₂.2 - p₁.2))) =
          α * (1 - ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ))) * (p₁.2 - p₂.2) := by ring
      calc
        (1 - (b : ℝ)) * ((1 - (a : ℝ)) * p₁.1 * Real.exp (α * (a : ℝ) * (p₂.2 - p₁.2)) +
              (a : ℝ) * p₂.1 * Real.exp (α * (1 - (a : ℝ)) * (p₁.2 - p₂.2))) *
              Real.exp (α * (b : ℝ) * ((p₁.2 + (c : ℝ) * (p₂.2 - p₁.2)) -
                (p₁.2 + (a : ℝ) * (p₂.2 - p₁.2)))) +
            (b : ℝ) * ((1 - (c : ℝ)) * p₁.1 * Real.exp (α * (c : ℝ) * (p₂.2 - p₁.2)) +
              (c : ℝ) * p₂.1 * Real.exp (α * (1 - (c : ℝ)) * (p₁.2 - p₂.2))) *
              Real.exp (α * (1 - (b : ℝ)) * ((p₁.2 + (a : ℝ) * (p₂.2 - p₁.2)) -
                (p₁.2 + (c : ℝ) * (p₂.2 - p₁.2))))
          = (1 - (b : ℝ)) * (1 - (a : ℝ)) * p₁.1 *
              Real.exp (α * (a : ℝ) * (p₂.2 - p₁.2) +
                α * (b : ℝ) * ((p₁.2 + (c : ℝ) * (p₂.2 - p₁.2)) -
                  (p₁.2 + (a : ℝ) * (p₂.2 - p₁.2)))) +
            (b : ℝ) * (1 - (c : ℝ)) * p₁.1 *
              Real.exp (α * (c : ℝ) * (p₂.2 - p₁.2) +
                α * (1 - (b : ℝ)) * ((p₁.2 + (a : ℝ) * (p₂.2 - p₁.2)) -
                  (p₁.2 + (c : ℝ) * (p₂.2 - p₁.2)))) +
            (1 - (b : ℝ)) * (a : ℝ) * p₂.1 *
              Real.exp (α * (1 - (a : ℝ)) * (p₁.2 - p₂.2) +
                α * (b : ℝ) * ((p₁.2 + (c : ℝ) * (p₂.2 - p₁.2)) -
                  (p₁.2 + (a : ℝ) * (p₂.2 - p₁.2)))) +
            (b : ℝ) * (c : ℝ) * p₂.1 *
              Real.exp (α * (1 - (c : ℝ)) * (p₁.2 - p₂.2) +
                α * (1 - (b : ℝ)) * ((p₁.2 + (a : ℝ) * (p₂.2 - p₁.2)) -
                  (p₁.2 + (c : ℝ) * (p₂.2 - p₁.2)))) := by
            simp only [Real.exp_add]
            ring
        _ = (1 - ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ))) * p₁.1 *
              Real.exp (α * ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ)) * (p₂.2 - p₁.2)) +
            ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ)) * p₂.1 *
              Real.exp (α * (1 - ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ))) *
                (p₁.2 - p₂.2)) := by
            rw [he1, he2, he3, he4]
            ring
    · dsimp
      ring
  space_affine p₁ p₂ r₁ r₂ a := by
    apply Prod.ext
    · dsimp
      have he1 : α * (a : ℝ) * (r₁.2 - p₁.2) +
          α * (1 / 2 : ℝ) * ((p₂.2 + (a : ℝ) * (r₂.2 - p₂.2)) - (p₁.2 + (a : ℝ) * (r₁.2 - p₁.2))) =
          α * (1 / 2 : ℝ) * (p₂.2 - p₁.2) +
          α * (a : ℝ) * ((r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2)) -
            (p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2))) := by ring
      have he2 : α * (a : ℝ) * (r₂.2 - p₂.2) +
          α * (1 - (1 / 2 : ℝ)) *
            ((p₁.2 + (a : ℝ) * (r₁.2 - p₁.2)) - (p₂.2 + (a : ℝ) * (r₂.2 - p₂.2))) =
          α * (1 - (1 / 2 : ℝ)) * (p₁.2 - p₂.2) +
          α * (a : ℝ) * ((r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2)) -
            (p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2))) := by ring
      have he3 : α * (1 - (a : ℝ)) * (p₁.2 - r₁.2) +
          α * (1 / 2 : ℝ) * ((p₂.2 + (a : ℝ) * (r₂.2 - p₂.2)) - (p₁.2 + (a : ℝ) * (r₁.2 - p₁.2))) =
          α * (1 / 2 : ℝ) * (r₂.2 - r₁.2) +
          α * (1 - (a : ℝ)) * ((p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2)) -
            (r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2))) := by ring
      have he4 : α * (1 - (a : ℝ)) * (p₂.2 - r₂.2) +
          α * (1 - (1 / 2 : ℝ)) *
            ((p₁.2 + (a : ℝ) * (r₁.2 - p₁.2)) - (p₂.2 + (a : ℝ) * (r₂.2 - p₂.2))) =
          α * (1 - (1 / 2 : ℝ)) * (r₁.2 - r₂.2) +
          α * (1 - (a : ℝ)) * ((p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2)) -
            (r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2))) := by ring
      have h1 := congrArg Real.exp he1
      have h2 := congrArg Real.exp he2
      have h3 := congrArg Real.exp he3
      have h4 := congrArg Real.exp he4
      simp only [Real.exp_add] at h1 h2 h3 h4
      calc
        (1 - (1 / 2 : ℝ)) * ((1 - (a : ℝ)) * p₁.1 * Real.exp (α * (a : ℝ) * (r₁.2 - p₁.2)) +
              (a : ℝ) * r₁.1 * Real.exp (α * (1 - (a : ℝ)) * (p₁.2 - r₁.2))) *
              Real.exp (α * (1 / 2 : ℝ) * ((p₂.2 + (a : ℝ) * (r₂.2 - p₂.2)) -
                (p₁.2 + (a : ℝ) * (r₁.2 - p₁.2)))) +
            (1 / 2 : ℝ) * ((1 - (a : ℝ)) * p₂.1 * Real.exp (α * (a : ℝ) * (r₂.2 - p₂.2)) +
              (a : ℝ) * r₂.1 * Real.exp (α * (1 - (a : ℝ)) * (p₂.2 - r₂.2))) *
              Real.exp (α * (1 - (1 / 2 : ℝ)) * ((p₁.2 + (a : ℝ) * (r₁.2 - p₁.2)) -
                (p₂.2 + (a : ℝ) * (r₂.2 - p₂.2))))
          = (1 - (1 / 2 : ℝ)) * (1 - (a : ℝ)) * p₁.1 *
              (Real.exp (α * (a : ℝ) * (r₁.2 - p₁.2)) *
                Real.exp (α * (1 / 2 : ℝ) * ((p₂.2 + (a : ℝ) * (r₂.2 - p₂.2)) -
                  (p₁.2 + (a : ℝ) * (r₁.2 - p₁.2))))) +
            (1 / 2 : ℝ) * (1 - (a : ℝ)) * p₂.1 *
              (Real.exp (α * (a : ℝ) * (r₂.2 - p₂.2)) *
                Real.exp (α * (1 - (1 / 2 : ℝ)) * ((p₁.2 + (a : ℝ) * (r₁.2 - p₁.2)) -
                  (p₂.2 + (a : ℝ) * (r₂.2 - p₂.2))))) +
            (1 - (1 / 2 : ℝ)) * (a : ℝ) * r₁.1 *
              (Real.exp (α * (1 - (a : ℝ)) * (p₁.2 - r₁.2)) *
                Real.exp (α * (1 / 2 : ℝ) * ((p₂.2 + (a : ℝ) * (r₂.2 - p₂.2)) -
                  (p₁.2 + (a : ℝ) * (r₁.2 - p₁.2))))) +
            (1 / 2 : ℝ) * (a : ℝ) * r₂.1 *
              (Real.exp (α * (1 - (a : ℝ)) * (p₂.2 - r₂.2)) *
                Real.exp (α * (1 - (1 / 2 : ℝ)) * ((p₁.2 + (a : ℝ) * (r₁.2 - p₁.2)) -
                  (p₂.2 + (a : ℝ) * (r₂.2 - p₂.2))))) := by ring
        _ = (1 - (a : ℝ)) * ((1 - (1 / 2 : ℝ)) * p₁.1 * Real.exp (α * (1 / 2 : ℝ) * (p₂.2 - p₁.2)) +
              (1 / 2 : ℝ) * p₂.1 * Real.exp (α * (1 - (1 / 2 : ℝ)) * (p₁.2 - p₂.2))) *
              Real.exp (α * (a : ℝ) * ((r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2)) -
                (p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2)))) +
            (a : ℝ) * ((1 - (1 / 2 : ℝ)) * r₁.1 * Real.exp (α * (1 / 2 : ℝ) * (r₂.2 - r₁.2)) +
              (1 / 2 : ℝ) * r₂.1 * Real.exp (α * (1 - (1 / 2 : ℝ)) * (r₁.2 - r₂.2))) *
              Real.exp (α * (1 - (a : ℝ)) * ((p₁.2 + (1 / 2 : ℝ) * (p₂.2 - p₁.2)) -
                (r₁.2 + (1 / 2 : ℝ) * (r₂.2 - r₁.2)))) := by
            rw [h1, h2, h3, h4]
            ring
    · dsimp
      ring

/-- Example 4.3(2b): overdamped harmonic oscillator with `α ≠ β`
defines a `unitInterval`-mobi space on `ℝ × ℝ` via Theorem 3.2 with
`f(t) = exp(α t)` and `g(t) = exp(β t)`. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def mobiSpaceOverdamping {α β : ℝ} (hαβ : α ≠ β) :
    MobiSpace unitInterval (ℝ × (Set.univ : Set ℝ)) :=
  MobiSpace.extraDim (fun t ↦ Real.exp (α * t)) (fun t ↦ Real.exp (β * t)) convex_univ
    (fun s _ t _ hts heq ↦ by
      rw [← Real.exp_add, ← Real.exp_add] at heq
      have hlin := Real.exp_injective heq
      have hfac : (α - β) * (s - t) = 0 := by linear_combination hlin
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hαβ (sub_eq_zero.mp h1)
      · exact hts (sub_eq_zero.mp h2).symm)
    ℝ (fun _ ↦ 0)

/-- Subsection 4.5: Example 4.3(2b) (`mobiSpaceOverdamping` with `α ≠ β`)
is not affine, witnessed at `(0, 0), (1, 1), (0, 1), (0, 0)` with `a = 1/3` and `half = 1/2`. -/
theorem not_affine_overdamping {α β : ℝ} (hαβ : α ≠ β) :
    ¬ ∃ inst : AffineMobiSpace unitInterval (ℝ × (Set.univ : Set ℝ)),
      inst.toMobiSpace = mobiSpaceOverdamping hαβ := by
  rintro ⟨inst, hinst⟩
  let z₀ : (Set.univ : Set ℝ) := ⟨0, trivial⟩
  let z₁ : (Set.univ : Set ℝ) := ⟨1, trivial⟩
  let instI : MobiSpace unitInterval (Set.univ : Set ℝ) :=
    (affineMobiSpaceConvexSet convex_univ).toMobiSpace
  let a₃ : unitInterval := ⟨1 / 3, by norm_num⟩
  have hdet : ∀ (s t : (Set.univ : Set ℝ)), s ≠ t →
      Real.exp (α * (s : ℝ)) * Real.exp (β * (t : ℝ)) ≠
        Real.exp (β * (s : ℝ)) * Real.exp (α * (t : ℝ)) := by
    intro s t hst heq
    rw [← Real.exp_add, ← Real.exp_add] at heq
    have hlin := Real.exp_injective heq
    have hfac : (α - β) * ((s : ℝ) - (t : ℝ)) = 0 := by linear_combination hlin
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hαβ (sub_eq_zero.mp h1)
    · exact hst (Subtype.ext (sub_eq_zero.mp h2))
  have haff := inst.space_affine (0, z₀) (1, z₁) (0, z₁) (0, z₀) a₃
  have hq_eq : ∀ p₁ a p₂, inst.q p₁ a p₂ = (mobiSpaceOverdamping hαβ).q p₁ a p₂ :=
    fun p₁ a p₂ ↦ by rw [← hinst]
  simp only [hq_eq] at haff
  let u : ℝ := Real.exp (α / 6)
  let v : ℝ := Real.exp (β / 6)
  have hu_pos : 0 < u := Real.exp_pos _
  have hv_pos : 0 < v := Real.exp_pos _
  have huv : u ≠ v := fun h ↦ hαβ (by linarith [Real.exp_injective h])
  have hu2 : Real.exp (α * (1 / 3 : ℝ)) = u ^ 2 := by
    dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hu3 : Real.exp (α * (1 / 2 : ℝ)) = u ^ 3 := by
    dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hu4 : Real.exp (α * (2 / 3 : ℝ)) = u ^ 4 := by
    dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hu6 : Real.exp (α * (1 : ℝ)) = u ^ 6 := by
    dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hv2 : Real.exp (β * (1 / 3 : ℝ)) = v ^ 2 := by
    dsimp [v]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hv3 : Real.exp (β * (1 / 2 : ℝ)) = v ^ 3 := by
    dsimp [v]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hv4 : Real.exp (β * (2 / 3 : ℝ)) = v ^ 4 := by
    dsimp [v]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hv6 : Real.exp (β * (1 : ℝ)) = v ^ 6 := by
    dsimp [v]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hz01 : z₀ ≠ z₁ := by
    intro h
    have := congrArg Subtype.val h
    dsimp [z₀, z₁] at this
    norm_num at this
  have h1 : (mobiSpaceOverdamping hαβ).q (0, z₀) a₃ (0, z₁) = (0, ⟨1 / 3, trivial⟩) := by
    apply Prod.ext
    · simp only [MobiSpace.q]
      rw [@prodChi_linear_of_ne unitInterval _ ℝ _ ℝ (Set.univ : Set ℝ) _ _ _ instI _ _
        hdet _ 0 z₀ a₃ 0 z₁ hz01]
      simp [smul_eq_mul]
    · apply Subtype.ext
      change (1 - (1 / 3 : ℝ)) * 0 + (1 / 3 : ℝ) * 1 = 1 / 3
      ring
  have hne6 : u ^ 6 - v ^ 6 ≠ 0 := by
    intro heq
    have h6 : u ^ 6 = v ^ 6 := sub_eq_zero.mp heq
    have h3 : (u ^ 3 - v ^ 3) * (u ^ 3 + v ^ 3) = 0 := by linear_combination h6
    have h30 : u ^ 3 = v ^ 3 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right (by positivity))
    have : u = v := by nlinarith [sq_nonneg (u - v), sq_pos_of_pos hu_pos, sq_pos_of_pos hv_pos]
    exact huv this
  have hne_vu6 : -u ^ 6 + v ^ 6 ≠ 0 := by
    intro h; exact hne6 (by linear_combination -h)
  have h2 : (mobiSpaceOverdamping hαβ).q (1, z₁) a₃ (0, z₀) =
      ((u ^ 4 - v ^ 4) / (u ^ 6 - v ^ 6), ⟨2 / 3, trivial⟩) := by
    apply Prod.ext
    · simp only [MobiSpace.q]
      rw [@prodChi_linear_of_ne unitInterval _ ℝ _ ℝ (Set.univ : Set ℝ) _ _ _ instI _ _
        hdet _ 1 z₁ a₃ 0 z₀ hz01.symm]
      have hmid : (instI.q z₁ a₃ z₀ : ℝ) = 2 / 3 := by
        change (1 - (1 / 3 : ℝ)) * 1 + (1 / 3 : ℝ) * 0 = 2 / 3
        ring
      simp only [hmid, z₀, z₁, mul_zero, Real.exp_zero, hu4, hv4, hu6, hv6,
        smul_eq_mul, one_mul, add_zero]
      ring
    · apply Subtype.ext
      change (1 - (1 / 3 : ℝ)) * 1 + (1 / 3 : ℝ) * 0 = 2 / 3
      ring
  have h3 : (mobiSpaceOverdamping hαβ).q (0, z₀) half (1, z₁) =
      (1 / (u ^ 3 + v ^ 3), ⟨1 / 2, trivial⟩) := by
    apply Prod.ext
    · simp only [MobiSpace.q]
      rw [@prodChi_linear_of_ne unitInterval _ ℝ _ ℝ (Set.univ : Set ℝ) _ _ _ instI _ _
        hdet _ 0 z₀ half 1 z₁ hz01]
      have hmid : (instI.q z₀ half z₁ : ℝ) = 1 / 2 := by
        change (1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 1 = 1 / 2
        ring
      simp only [hmid, z₀, z₁, mul_zero, Real.exp_zero, hu3, hv3, hu6, hv6,
        smul_eq_mul, one_mul, zero_add]
      have hne3 : v ^ 3 - u ^ 3 ≠ 0 := by
        intro heq
        have h3 : u ^ 3 = v ^ 3 := by linarith
        have : u = v := by nlinarith [sq_nonneg (u - v), sq_pos_of_pos hu_pos, sq_pos_of_pos hv_pos]
        exact huv this
      have hne_sum : u ^ 3 + v ^ 3 ≠ 0 := by positivity
      have hne_vu6' : v ^ 6 - u ^ 6 ≠ 0 := by
        intro h; exact hne6 (by linear_combination -h)
      field_simp [hne_sum, hne_vu6']
      ring
    · apply Subtype.ext
      change (1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * 1 = 1 / 2
      ring
  have h4 : (mobiSpaceOverdamping hαβ).q (0, z₁) half (0, z₀) = (0, ⟨1 / 2, trivial⟩) := by
    apply Prod.ext
    · simp only [MobiSpace.q]
      rw [@prodChi_linear_of_ne unitInterval _ ℝ _ ℝ (Set.univ : Set ℝ) _ _ _ instI _ _
        hdet _ 0 z₁ half 0 z₀ hz01.symm]
      simp [smul_eq_mul]
    · apply Subtype.ext
      change (1 - (1 / 2 : ℝ)) * 1 + (1 / 2 : ℝ) * 0 = 1 / 2
      ring
  rw [h1, h2, h3, h4] at haff
  have hfst := congrArg Prod.fst haff
  let w₁ : (Set.univ : Set ℝ) := ⟨1 / 3, trivial⟩
  let w₂ : (Set.univ : Set ℝ) := ⟨2 / 3, trivial⟩
  let w₃ : (Set.univ : Set ℝ) := ⟨1 / 2, trivial⟩
  have hw12 : w₁ ≠ w₂ := by
    intro h
    have := congrArg Subtype.val h
    dsimp [w₁, w₂] at this
    norm_num at this
  have h_lhs : ((mobiSpaceOverdamping hαβ).q (0, w₁) half
      ((u ^ 4 - v ^ 4) / (u ^ 6 - v ^ 6), w₂)).1 =
      ((u ^ 4 - v ^ 4) / (u ^ 6 - v ^ 6)) *
        ((u ^ 2 * v ^ 3 - v ^ 2 * u ^ 3) / (u ^ 2 * v ^ 4 - v ^ 2 * u ^ 4)) := by
    simp only [MobiSpace.q]
    rw [@prodChi_linear_of_ne unitInterval _ ℝ _ ℝ (Set.univ : Set ℝ) _ _ _ instI _ _
      hdet _ 0 w₁ half ((u ^ 4 - v ^ 4) / (u ^ 6 - v ^ 6)) w₂ hw12]
    have hmid : (instI.q w₁ half w₂ : ℝ) = 1 / 2 := by
      change (1 - (1 / 2 : ℝ)) * (1 / 3) + (1 / 2 : ℝ) * (2 / 3) = 1 / 2
      ring
    simp only [hmid, w₁, w₂, hu2, hv2, hu3, hv3, hu4, hv4, smul_eq_mul, zero_add]
    ring
  have h_rhs : ((mobiSpaceOverdamping hαβ).q (1 / (u ^ 3 + v ^ 3), w₃) a₃ (0, w₃)).1 =
      (2 / 3 : ℝ) * (1 / (u ^ 3 + v ^ 3)) := by
    change (@dite _ (w₃ = w₃) (Classical.propDecidable _)
      (fun _ ↦ (1 - (1 / 3 : ℝ)) • (1 / (u ^ 3 + v ^ 3)) + (1 / 3 : ℝ) • (0 : ℝ)) _) =
      (2 / 3 : ℝ) * (1 / (u ^ 3 + v ^ 3))
    rw [dite_eq_left rfl]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring
  change ((mobiSpaceOverdamping hαβ).q (0, w₁) half
      ((u ^ 4 - v ^ 4) / (u ^ 6 - v ^ 6), w₂)).1 =
    ((mobiSpaceOverdamping hαβ).q (1 / (u ^ 3 + v ^ 3), w₃) a₃ (0, w₃)).1 at hfst
  rw [h_lhs, h_rhs] at hfst
  have hne24 : u ^ 2 * v ^ 4 - v ^ 2 * u ^ 4 ≠ 0 := by
    intro heq
    have hfac : u ^ 2 * v ^ 2 * (v - u) * (v + u) = 0 := by linear_combination heq
    have hvu : v - u = 0 := by
      have h1 := (mul_eq_zero.mp hfac).resolve_right (by positivity)
      have h2 := (mul_eq_zero.mp h1).resolve_left (by positivity)
      exact h2
    exact huv (sub_eq_zero.mp hvu).symm
  have hne_vu2 : v ^ 2 - u ^ 2 ≠ 0 := by
    intro h
    have hfac : (v - u) * (v + u) = 0 := by linear_combination h
    have hvu : v - u = 0 := (mul_eq_zero.mp hfac).resolve_right (by positivity)
    exact huv (sub_eq_zero.mp hvu).symm
  have hne_sum : u ^ 3 + v ^ 3 ≠ 0 := by positivity
  field_simp [hne6, hne24, hne_sum, hne_vu2] at hfst
  have hpoly : (u - v) ^ 4 * (u + v) ^ 2 * (u ^ 2 - u * v + v ^ 2) = 0 := by
    linear_combination -hfst
  have huv_sub : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hpos1 : 0 < (u - v) ^ 4 := by positivity
  have hpos2 : 0 < (u + v) ^ 2 := by positivity
  have hpos3 : 0 < u ^ 2 - u * v + v ^ 2 := by
    nlinarith [sq_nonneg (u - v / 2), sq_pos_of_pos hv_pos]
  have hpos : 0 < (u - v) ^ 4 * (u + v) ^ 2 * (u ^ 2 - u * v + v ^ 2) :=
    mul_pos (mul_pos hpos1 hpos2) hpos3
  linarith

lemma underdamping_det (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (s t : Set.Ico (0 : ℝ) (Real.pi / |β|)) (hts : s ≠ t) :
    Real.exp (α * (s : ℝ)) * Real.sin (β * (s : ℝ)) *
        (Real.exp (α * (t : ℝ)) * Real.cos (β * (t : ℝ))) ≠
      Real.exp (α * (s : ℝ)) * Real.cos (β * (s : ℝ)) *
        (Real.exp (α * (t : ℝ)) * Real.sin (β * (t : ℝ))) := by
  intro heq
  have hexp : Real.exp (α * (s : ℝ)) * Real.exp (α * (t : ℝ)) ≠ 0 :=
    mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  have hsin : Real.sin (β * ((s : ℝ) - (t : ℝ))) = 0 := by
    have hsub : Real.exp (α * (s : ℝ)) * Real.exp (α * (t : ℝ)) *
        (Real.sin (β * (s : ℝ)) * Real.cos (β * (t : ℝ)) -
          Real.cos (β * (s : ℝ)) * Real.sin (β * (t : ℝ))) = 0 := by
      linear_combination heq
    have hsin0 := mul_eq_zero.mp hsub |>.resolve_left hexp
    rw [← Real.sin_sub] at hsin0
    convert hsin0 using 2
    ring
  have habs_lt : |β * ((s : ℝ) - (t : ℝ))| < Real.pi := by
    have habs_st : |(s : ℝ) - (t : ℝ)| < Real.pi / |β| := by
      rw [abs_lt]
      constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
    rw [abs_mul]
    exact (lt_div_iff₀' (abs_pos.mpr hβ)).mp habs_st
  have harg_zero : β * ((s : ℝ) - (t : ℝ)) = 0 := by
    rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hk_ne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
      have hpi_le : Real.pi ≤ |β * ((s : ℝ) - (t : ℝ))| := by
        rw [← hk, abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_pos]
      linarith
    subst hk0
    simpa using hk.symm
  exact hts (Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp harg_zero).resolve_left hβ)))

/-- Example 4.3(2c): underdamped harmonic oscillator with `β ≠ 0`
defines a `unitInterval`-mobi space on `ℝ × Set.Ico (0 : ℝ) (Real.pi / |β|)` via Theorem 3.2
with `f(t) = exp(α t) sin(β t)` and `g(t) = exp(α t) cos(β t)`. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def mobiSpaceUnderdamping (α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    MobiSpace unitInterval (ℝ × Set.Ico (0 : ℝ) (Real.pi / |β|)) :=
  MobiSpace.extraDim (fun t ↦ Real.exp (α * t) * Real.sin (β * t))
    (fun t ↦ Real.exp (α * t) * Real.cos (β * t)) (convex_Ico 0 (Real.pi / |β|))
    (fun s hs t ht hts heq ↦ underdamping_det α hβ ⟨s, hs⟩ ⟨t, ht⟩
      (fun h ↦ hts (congrArg Subtype.val h).symm) (heq.trans (by ring)))
    ℝ (fun _ ↦ 0)

/-- Subsection 4.5: Example 4.3(2c) (`mobiSpaceUnderdamping α hβ` on
`ℝ × Set.Ico 0 (π / |β|)`) is not affine for any `α : ℝ` and `β ≠ 0`, witnessed at
`(0, 0), (1, π / (2|β|)), (0, π / (2|β|)), (0, 0)` with `a = 1/3` and `half = 1/2`. -/
theorem not_affine_underdamping (α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    ¬ ∃ inst : AffineMobiSpace unitInterval (ℝ × Set.Ico (0 : ℝ) (Real.pi / |β|)),
      inst.toMobiSpace = mobiSpaceUnderdamping α hβ := by
  rintro ⟨inst, hinst⟩
  have hB_pos : 0 < |β| := abs_pos.mpr hβ
  have hpi_pos : 0 < Real.pi / |β| := div_pos Real.pi_pos hB_pos
  have hpi2_lt : Real.pi / (2 * |β|) < Real.pi / |β| := by
    rw [div_lt_div_iff₀ (by positivity) hB_pos]
    nlinarith [Real.pi_pos]
  have hpi3_lt : Real.pi / (3 * |β|) < Real.pi / |β| := by
    rw [div_lt_div_iff₀ (by positivity) hB_pos]
    nlinarith [Real.pi_pos]
  have hpi4_lt : Real.pi / (4 * |β|) < Real.pi / |β| := by
    rw [div_lt_div_iff₀ (by positivity) hB_pos]
    nlinarith [Real.pi_pos]
  have hpi6_lt : Real.pi / (6 * |β|) < Real.pi / |β| := by
    rw [div_lt_div_iff₀ (by positivity) hB_pos]
    nlinarith [Real.pi_pos]
  let z₀ : Set.Ico (0 : ℝ) (Real.pi / |β|) := ⟨0, ⟨le_rfl, hpi_pos⟩⟩
  let z₁ : Set.Ico (0 : ℝ) (Real.pi / |β|) := ⟨Real.pi / (2 * |β|), ⟨by positivity, hpi2_lt⟩⟩
  let z₆ : Set.Ico (0 : ℝ) (Real.pi / |β|) := ⟨Real.pi / (6 * |β|), ⟨by positivity, hpi6_lt⟩⟩
  let z₃ : Set.Ico (0 : ℝ) (Real.pi / |β|) := ⟨Real.pi / (3 * |β|), ⟨by positivity, hpi3_lt⟩⟩
  let z₄ : Set.Ico (0 : ℝ) (Real.pi / |β|) := ⟨Real.pi / (4 * |β|), ⟨by positivity, hpi4_lt⟩⟩
  let instI : MobiSpace unitInterval (Set.Ico (0 : ℝ) (Real.pi / |β|)) :=
    (affineMobiSpaceConvexSet (convex_Ico 0 (Real.pi / |β|))).toMobiSpace
  let a₃ : unitInterval := ⟨1 / 3, by norm_num⟩
  have haff := inst.space_affine (0, z₀) (1, z₁) (0, z₁) (0, z₀) a₃
  have hq_eq : ∀ p₁ a p₂, inst.q p₁ a p₂ = (mobiSpaceUnderdamping α hβ).q p₁ a p₂ :=
    fun p₁ a p₂ ↦ by rw [← hinst]
  simp only [hq_eq] at haff
  have hz01 : z₀ ≠ z₁ := by
    intro h
    have := congrArg Subtype.val h
    dsimp [z₀, z₁] at this
    have hpos : 0 < Real.pi / (2 * |β|) := by positivity
    linarith
  let s : ℝ := if 0 < β then 1 else -1
  have hs_ne : s ≠ 0 := by dsimp [s]; split_ifs <;> norm_num
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hcos_div : ∀ c : ℝ, Real.cos (β * (c / |β|)) = Real.cos c := by
    intro c
    rcases lt_or_gt_of_ne hβ with hβ_neg | hβ_pos
    · rw [abs_of_neg hβ_neg,
        show β * (c / -β) = -c by field_simp [hβ_neg.ne], Real.cos_neg]
    · rw [abs_of_pos hβ_pos,
        show β * (c / β) = c by field_simp [hβ_pos.ne']]
  have hsin_div : ∀ c : ℝ, Real.sin (β * (c / |β|)) = s * Real.sin c := by
    intro c
    rcases lt_or_gt_of_ne hβ with hβ_neg | hβ_pos
    · have hs' : s = -1 := by dsimp [s]; split_ifs <;> linarith
      rw [hs', abs_of_neg hβ_neg,
        show β * (c / -β) = -c by field_simp [hβ_neg.ne], Real.sin_neg]
      ring
    · have hs' : s = 1 := by dsimp [s]; split_ifs <;> linarith
      rw [hs', abs_of_pos hβ_pos,
        show β * (c / β) = c by field_simp [hβ_pos.ne']]
      ring
  let u : ℝ := Real.exp (α * (Real.pi / (12 * |β|)))
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hu2 : Real.exp (α * (Real.pi / (6 * |β|))) = u ^ 2 := by
    dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hu3 : Real.exp (α * (Real.pi / (4 * |β|))) = u ^ 3 := by
    dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hu4 : Real.exp (α * (Real.pi / (3 * |β|))) = u ^ 4 := by
    dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hu6 : Real.exp (α * (Real.pi / (2 * |β|))) = u ^ 6 := by
    dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hcos_2 : Real.cos (β * (Real.pi / (2 * |β|))) = 0 := by
    rw [show Real.pi / (2 * |β|) = (Real.pi / 2) / |β| by ring, hcos_div, Real.cos_pi_div_two]
  have hsin_2 : Real.sin (β * (Real.pi / (2 * |β|))) = s := by
    rw [show Real.pi / (2 * |β|) = (Real.pi / 2) / |β| by ring, hsin_div, Real.sin_pi_div_two,
      mul_one]
  have hcos_3 : Real.cos (β * (Real.pi / (3 * |β|))) = 1 / 2 := by
    rw [show Real.pi / (3 * |β|) = (Real.pi / 3) / |β| by ring, hcos_div, Real.cos_pi_div_three]
  have hsin_3 : Real.sin (β * (Real.pi / (3 * |β|))) = s * (Real.sqrt 3 / 2) := by
    rw [show Real.pi / (3 * |β|) = (Real.pi / 3) / |β| by ring, hsin_div, Real.sin_pi_div_three]
  have hcos_4 : Real.cos (β * (Real.pi / (4 * |β|))) = Real.sqrt 2 / 2 := by
    rw [show Real.pi / (4 * |β|) = (Real.pi / 4) / |β| by ring, hcos_div, Real.cos_pi_div_four]
  have hsin_4 : Real.sin (β * (Real.pi / (4 * |β|))) = s * (Real.sqrt 2 / 2) := by
    rw [show Real.pi / (4 * |β|) = (Real.pi / 4) / |β| by ring, hsin_div, Real.sin_pi_div_four]
  have hcos_6 : Real.cos (β * (Real.pi / (6 * |β|))) = Real.sqrt 3 / 2 := by
    rw [show Real.pi / (6 * |β|) = (Real.pi / 6) / |β| by ring, hcos_div, Real.cos_pi_div_six]
  have hsin_6 : Real.sin (β * (Real.pi / (6 * |β|))) = s * (1 / 2) := by
    rw [show Real.pi / (6 * |β|) = (Real.pi / 6) / |β| by ring, hsin_div, Real.sin_pi_div_six]
  have h1 : (mobiSpaceUnderdamping α hβ).q (0, z₀) a₃ (0, z₁) = (0, z₆) := by
    apply Prod.ext
    · simp only [MobiSpace.q]
      rw [@prodChi_linear_of_ne unitInterval _ ℝ _ ℝ
        (Set.Ico (0 : ℝ) (Real.pi / |β|)) _ _ _ instI _ _
        (underdamping_det α hβ) _ 0 z₀ a₃ 0 z₁ hz01]
      simp [smul_eq_mul]
    · apply Subtype.ext
      change (1 - (1 / 3 : ℝ)) * 0 + (1 / 3 : ℝ) * (Real.pi / (2 * |β|)) = Real.pi / (6 * |β|)
      ring
  have h2 : (mobiSpaceUnderdamping α hβ).q (1, z₁) a₃ (0, z₀) =
      ((Real.sqrt 3 / 2) / u ^ 2, z₃) := by
    apply Prod.ext
    · simp only [MobiSpace.q]
      rw [@prodChi_linear_of_ne unitInterval _ ℝ _ ℝ
        (Set.Ico (0 : ℝ) (Real.pi / |β|)) _ _ _ instI _ _
        (underdamping_det α hβ) _ 1 z₁ a₃ 0 z₀ hz01.symm]
      have hq_val : (instI.q z₁ a₃ z₀ : ℝ) = Real.pi / (3 * |β|) := by
        change (1 - (1 / 3 : ℝ)) * (Real.pi / (2 * |β|)) + (1 / 3 : ℝ) * 0 =
          Real.pi / (3 * |β|)
        ring
      dsimp [smul_eq_mul, z₀, z₁]
      rw [hq_val]
      simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
      rw [hu4, hu6, hcos_2, hsin_2, hcos_3, hsin_3]
      field_simp [hu_ne, hs_ne]
      ring
    · apply Subtype.ext
      change (1 - (1 / 3 : ℝ)) * (Real.pi / (2 * |β|)) + (1 / 3 : ℝ) * 0 = Real.pi / (3 * |β|)
      ring
  have h3 : (mobiSpaceUnderdamping α hβ).q (0, z₀) half (1, z₁) =
      ((Real.sqrt 2 / 2) / u ^ 3, z₄) := by
    apply Prod.ext
    · simp only [MobiSpace.q]
      rw [@prodChi_linear_of_ne unitInterval _ ℝ _ ℝ
        (Set.Ico (0 : ℝ) (Real.pi / |β|)) _ _ _ instI _ _
        (underdamping_det α hβ) _ 0 z₀ half 1 z₁ hz01]
      have hq_val : (instI.q z₀ half z₁ : ℝ) = Real.pi / (4 * |β|) := by
        change (1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * (Real.pi / (2 * |β|)) =
          Real.pi / (4 * |β|)
        ring
      dsimp [smul_eq_mul, z₀, z₁]
      rw [hq_val]
      simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
      rw [hu3, hu6, hcos_2, hsin_2, hcos_4, hsin_4]
      field_simp [hu_ne, hs_ne]
      ring
    · apply Subtype.ext
      change (1 - (1 / 2 : ℝ)) * 0 + (1 / 2 : ℝ) * (Real.pi / (2 * |β|)) = Real.pi / (4 * |β|)
      ring
  have h4 : (mobiSpaceUnderdamping α hβ).q (0, z₁) half (0, z₀) = (0, z₄) := by
    apply Prod.ext
    · simp only [MobiSpace.q]
      rw [@prodChi_linear_of_ne unitInterval _ ℝ _ ℝ
        (Set.Ico (0 : ℝ) (Real.pi / |β|)) _ _ _ instI _ _
        (underdamping_det α hβ) _ 0 z₁ half 0 z₀ hz01.symm]
      simp [smul_eq_mul]
    · apply Subtype.ext
      change (1 - (1 / 2 : ℝ)) * (Real.pi / (2 * |β|)) + (1 / 2 : ℝ) * 0 = Real.pi / (4 * |β|)
      ring
  rw [h1, h2, h3, h4] at haff
  have hz63 : z₆ ≠ z₃ := by
    intro h
    have hval := congrArg Subtype.val h
    dsimp [z₆, z₃] at hval
    have hmul := congrArg (· * (6 * |β|)) hval
    field_simp [hB_pos.ne'] at hmul
    linarith [Real.pi_pos]
  have h5 : (mobiSpaceUnderdamping α hβ).q (0, z₆) half ((Real.sqrt 3 / 2) / u ^ 2, z₃) =
      (((3 * Real.sqrt 2 - Real.sqrt 6) / 4) / u ^ 3, z₄) := by
    apply Prod.ext
    · simp only [MobiSpace.q]
      rw [@prodChi_linear_of_ne unitInterval _ ℝ _ ℝ
        (Set.Ico (0 : ℝ) (Real.pi / |β|)) _ _ _ instI _ _
        (underdamping_det α hβ) _ 0 z₆ half ((Real.sqrt 3 / 2) / u ^ 2) z₃ hz63]
      have hq_val : (instI.q z₆ half z₃ : ℝ) = Real.pi / (4 * |β|) := by
        change (1 - (1 / 2 : ℝ)) * (Real.pi / (6 * |β|)) +
          (1 / 2 : ℝ) * (Real.pi / (3 * |β|)) = Real.pi / (4 * |β|)
        ring
      dsimp [smul_eq_mul, z₆, z₃]
      rw [hq_val, hu2, hu3, hu4, hcos_6, hsin_6, hcos_3, hsin_3, hcos_4, hsin_4]
      have hsq6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hden_eq : u ^ 2 * (s * (1 / 2)) * (u ^ 4 * (1 / 2)) -
          u ^ 4 * (s * (Real.sqrt 3 / 2)) * (u ^ 2 * (Real.sqrt 3 / 2)) =
          -(u ^ 6 * s / 2) := by
        linear_combination -(u ^ 6 * s / 4) * hsq3
      rw [hden_eq]
      field_simp [hu_ne, hs_ne]
      linear_combination 4 * Real.sqrt 2 * hsq3 - 4 * hsq6
    · apply Subtype.ext
      change (1 - (1 / 2 : ℝ)) * (Real.pi / (6 * |β|)) +
        (1 / 2 : ℝ) * (Real.pi / (3 * |β|)) = Real.pi / (4 * |β|)
      ring
  rw [h5] at haff
  have hfst := congrArg Prod.fst haff
  simp only [MobiSpace.q, prodChi, dite_true] at hfst
  change ((3 * Real.sqrt 2 - Real.sqrt 6) / 4) / u ^ 3 =
    (1 - (1 / 3 : ℝ)) * ((Real.sqrt 2 / 2) / u ^ 3) + (1 / 3 : ℝ) * 0 at hfst
  have hmul := congrArg (· * u ^ 3) hfst
  field_simp [hu_ne] at hmul
  have hlin : 5 * Real.sqrt 2 = 3 * Real.sqrt 6 := by linarith
  have hsq : (5 * Real.sqrt 2) ^ 2 = (3 * Real.sqrt 6) ^ 2 := congrArg (· ^ 2) hlin
  ring_nf at hsq
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end PhysicsExamples

end Papers.arxiv_2102_02692

end
