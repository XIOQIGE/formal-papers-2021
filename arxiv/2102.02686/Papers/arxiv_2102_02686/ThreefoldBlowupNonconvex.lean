module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02686.ThreefoldBlowupSetup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Convex Semi-Chambers and Non-Polyhedral Closures on $\mathrm{Bl}_2(\mathbb{P}^3)$ (§7.2)

Formalization under standard Lean axioms of Section 7.2 (`main.tex` lines 186 and 2470–2474) of
Chi-yu Cheng, *Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`), proving on the
two-point blow-up $\mathrm{Bl}_2(\mathbb{P}^3)$ (`bl2P3Fan`) that:

1. Explicit rational orthogonal projections `-orthProj (toricStateSubspace bl2P3Fan
   (Z.image bl2P3Ray)) (picardRieszDual bl2P3Fan (bl2P3Divisor a₁ a₄ a₅))` hold for all `37`
   unstable ray subsets `Z` (`bl2P3_neg_orthProj_eq_projVec`).
2. The curved quadric locus `Z_{5, 03}` (`(2a₁ - a₄)² + 7a₄² = 7a₅²`) is a genuine type-two wall
   in `ampleCone bl2P3Fan` (`isTypeTwoWall_bl2P3_Z5_03`).
3. The ample divisors `D₁ = bl2P3Divisor 60 22 43` and `D₂ = bl2P3Divisor 100 31 71` lie in the
   same semi-chamber `S` (`bl2P3_same_semiChamber_witness`), while their midpoint
   `(1/2 : ℝ) • D₁ + (1/2 : ℝ) • D₂` crosses into the strict negative side of `Z_{5, 03}` and
   hence lies outside `closure S`.
4. Consequently, some semi-chambers of `bl2P3Fan` are **not convex**
   (`exists_isSemiChamber_not_convex_bl2P3Fan`), and their closures are **not convex** and **not
   polyhedral cones** under either pointed-cone or finite-half-space definitions
   (`exists_isSemiChamber_closure_not_polyhedralCone_bl2P3Fan`).

## Main declarations

- **Projections**: `bl2P3ProjCoeff84`, `bl2P3ProjVec`, `bl2P3_neg_orthProj_eq_projVec`,
  `norm_sq_bl2P3ProjVec_int`.
- **Curved type-two wall**: `bl2P3WallZ5_03`, `wallQuadraticForm_bl2P3_5_03`,
  `isTypeTwoWallPair_bl2P3_5_03`, `isTypeTwoWall_bl2P3_Z5_03`.
- **Non-convexity & non-polyhedral closure**: `bl2P3_same_semiChamber_witness`,
  `exists_isSemiChamber_not_convex_bl2P3Fan`,
  `exists_isSemiChamber_closure_not_polyhedralCone_bl2P3Fan`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`), §1.2 (line 186) and
§7.2 (`\label{blow_up_2_pts}`, lines 2470–2474, figure `Wall_chamber_BlP3_at_two_points.png`).

## Formalization notes

None (note minor prose slip in §1.2 line 186 omitting "not" before "have to be convex", whereas
Theorem A(2) line 153 and §7.2 line 2473 state correctly that some semi-chambers are not convex and
some have closures that are not polyhedral cones).
-/

public section

open Set Topology TauCeti TauCeti.Toric
open scoped Pointwise RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Exact Orthogonal Projections on $\mathrm{Bl}_2(\mathbb{P}^3)$ -/

section Bl2P3Projections

private lemma equiv_symm_bl2P3Ray (k : Fin 6) : bl2P3RayEquiv.symm (bl2P3Ray k) = k := by
  rw [bl2P3Ray_def, Equiv.symm_apply_apply]

private lemma finsupp_symm_apply (g : bl2P3Fan.Ray → ℝ) (ρ : bl2P3Fan.Ray) :
    (Finsupp.equivFunOnFinite.symm g) ρ = g ρ := rfl

private lemma bl2P3_sum_rayGenerator_eq_zero {u : Fin 6 → ℝ}
    (h0 : u 0 = u 3 - u 4) (h1 : u 1 = u 3 - u 4) (h2 : u 2 = u 3 - u 4 + u 5) :
    rayRelationReal bl2P3Fan
      (Finsupp.equivFunOnFinite.symm (WithLp.toLp 2 (u ∘ bl2P3RayEquiv.symm)).ofLp) = 0 := by
  rw [rayRelationReal_eq_zero_iff_sum]
  intro c
  rw [bl2P3_sum_ray, Fin.sum_univ_six]
  simp only [finsupp_symm_apply, Function.comp_apply, equiv_symm_bl2P3Ray, bl2P3Fan_rayGenerator]
  fin_cases c <;>
    simp [bl2P3Rays_zero, bl2P3Rays_one, bl2P3Rays_two, bl2P3Rays_three, bl2P3Rays_four,
      bl2P3Rays_five, h0, h1, h2] <;> ring

/-- Constructor for elements of `OneParamEuclidean bl2P3Fan` from ray coordinates satisfying
`u₀ = u₃ - u₄`, `u₁ = u₃ - u₄`, and `u₂ = u₃ - u₄ + u₅`. -/
noncomputable def bl2P3Vec (u : Fin 6 → ℝ) (h0 : u 0 = u 3 - u 4) (h1 : u 1 = u 3 - u 4)
    (h2 : u 2 = u 3 - u 4 + u 5) : OneParamEuclidean bl2P3Fan :=
  ⟨WithLp.toLp 2 (u ∘ bl2P3RayEquiv.symm),
    (mem_oneParamEuclideanSubmodule_iff bl2P3Fan _).mpr (bl2P3_sum_rayGenerator_eq_zero h0 h1 h2)⟩

@[simp, grind =] theorem bl2P3Vec_ofLp (u : Fin 6 → ℝ) (h0 : u 0 = u 3 - u 4)
    (h1 : u 1 = u 3 - u 4) (h2 : u 2 = u 3 - u 4 + u 5) (k : Fin 6) :
    (bl2P3Vec u h0 h1 h2).1.ofLp (bl2P3Ray k) = u k := by
  change (u ∘ bl2P3RayEquiv.symm) (bl2P3Ray k) = u k
  rw [Function.comp_apply, equiv_symm_bl2P3Ray]

private theorem mem_oneParamEuclidean_bl2P3_rel (w : OneParamEuclidean bl2P3Fan) :
    w.1.ofLp (bl2P3Ray 0) = w.1.ofLp (bl2P3Ray 3) - w.1.ofLp (bl2P3Ray 4) ∧
    w.1.ofLp (bl2P3Ray 1) = w.1.ofLp (bl2P3Ray 3) - w.1.ofLp (bl2P3Ray 4) ∧
    w.1.ofLp (bl2P3Ray 2) =
      w.1.ofLp (bl2P3Ray 3) - w.1.ofLp (bl2P3Ray 4) + w.1.ofLp (bl2P3Ray 5) := by
  have hrel := (rayRelationReal_eq_zero_iff_sum bl2P3Fan _).mp
    ((mem_oneParamEuclideanSubmodule_iff bl2P3Fan w.1).mp w.2)
  have h0 := hrel 0; have h1 := hrel 1; have h2 := hrel 2
  simp only [bl2P3_sum_ray, Fin.sum_univ_six, finsupp_symm_apply,
    bl2P3Fan_rayGenerator, bl2P3Rays_zero, bl2P3Rays_one, bl2P3Rays_two, bl2P3Rays_three,
    bl2P3Rays_four, bl2P3Rays_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Three-entry integer vector helper for `84`-scaled projection matrices on `bl2P3Fan`. -/
@[expose] def p3Vec3 (x₀ x₁ x₂ : ℤ) : Fin 3 → ℤ
  | 0 => x₀ | 1 => x₁ | 2 => x₂

/-- Six-row integer matrix helper for `84`-scaled projection matrices on `bl2P3Fan`. -/
@[expose] def p3Mat6 (r₀ r₁ r₂ r₃ r₄ r₅ : Fin 3 → ℤ) : Fin 6 → Fin 3 → ℤ
  | 0 => r₀ | 1 => r₁ | 2 => r₂ | 3 => r₃ | 4 => r₄ | 5 => r₅

/-- `84`-scaled integer projection coefficients for `-Proj_{W_Z} χ_D^*` on `bl2P3Fan`. -/
@[expose] def bl2P3ProjCoeff84 :
    Bool → Bool → Bool → Bool → Bool → Bool → Fin 6 → Fin 3 → ℤ
  | false, false, false, false, false, false =>
      p3Mat6 (p3Vec3 (-28) 14 14) (p3Vec3 (-28) 14 14) (p3Vec3 (-14) 7 (-35))
        (p3Vec3 (-14) (-35) 7) (p3Vec3 14 (-49) (-7)) (p3Vec3 14 (-7) (-49))
  | true, false, false, false, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
        (p3Vec3 0 (-42) 0) (p3Vec3 0 (-42) 0) (p3Vec3 0 0 (-42))
  | false, true, false, false, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
        (p3Vec3 0 (-42) 0) (p3Vec3 0 (-42) 0) (p3Vec3 0 0 (-42))
  | false, false, true, false, false, false =>
      p3Mat6 (p3Vec3 (-24) 12 24) (p3Vec3 (-24) 12 24) (p3Vec3 0 0 0)
        (p3Vec3 (-12) (-36) 12) (p3Vec3 12 (-48) (-12)) (p3Vec3 24 (-12) (-24))
  | false, false, false, true, false, false =>
      p3Mat6 (p3Vec3 (-24) 24 12) (p3Vec3 (-24) 24 12) (p3Vec3 (-12) 12 (-36))
        (p3Vec3 0 0 0) (p3Vec3 24 (-24) (-12)) (p3Vec3 12 (-12) (-48))
  | false, false, false, false, true, false =>
      p3Mat6 (p3Vec3 (-24) 0 12) (p3Vec3 (-24) 0 12) (p3Vec3 (-12) 0 (-36))
        (p3Vec3 (-24) 0 12) (p3Vec3 0 0 0) (p3Vec3 12 0 (-48))
  | false, false, false, false, false, true =>
      p3Mat6 (p3Vec3 (-24) 12 0) (p3Vec3 (-24) 12 0) (p3Vec3 (-24) 12 0)
        (p3Vec3 (-12) (-36) 0) (p3Vec3 12 (-48) 0) (p3Vec3 0 0 0)
  | true, true, false, false, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
        (p3Vec3 0 (-42) 0) (p3Vec3 0 (-42) 0) (p3Vec3 0 0 (-42))
  | true, false, true, false, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 (-42) 0) (p3Vec3 0 (-42) 0) (p3Vec3 0 0 0)
  | true, false, false, true, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
  | true, false, false, false, true, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
  | true, false, false, false, false, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 (-42) 0) (p3Vec3 0 (-42) 0) (p3Vec3 0 0 0)
  | false, true, true, false, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 (-42) 0) (p3Vec3 0 (-42) 0) (p3Vec3 0 0 0)
  | false, true, false, true, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
  | false, true, false, false, true, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
  | false, true, false, false, false, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 (-42) 0) (p3Vec3 0 (-42) 0) (p3Vec3 0 0 0)
  | false, false, true, true, false, false =>
      p3Mat6 (p3Vec3 (-21) 21 21) (p3Vec3 (-21) 21 21) (p3Vec3 0 0 0)
        (p3Vec3 0 0 0) (p3Vec3 21 (-21) (-21)) (p3Vec3 21 (-21) (-21))
  | false, false, true, false, true, false =>
      p3Mat6 (p3Vec3 (-21) 0 21) (p3Vec3 (-21) 0 21) (p3Vec3 0 0 0)
        (p3Vec3 (-21) 0 21) (p3Vec3 0 0 0) (p3Vec3 21 0 (-21))
  | false, false, true, false, false, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 (-42) 0) (p3Vec3 0 (-42) 0) (p3Vec3 0 0 0)
  | false, false, false, true, true, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
  | false, false, false, true, false, true =>
      p3Mat6 (p3Vec3 (-21) 21 0) (p3Vec3 (-21) 21 0) (p3Vec3 (-21) 21 0)
        (p3Vec3 0 0 0) (p3Vec3 21 (-21) 0) (p3Vec3 0 0 0)
  | false, false, false, false, true, true =>
      p3Mat6 (p3Vec3 (-21) 0 0) (p3Vec3 (-21) 0 0) (p3Vec3 (-21) 0 0)
        (p3Vec3 (-21) 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | true, true, true, false, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 (-42) 0) (p3Vec3 0 (-42) 0) (p3Vec3 0 0 0)
  | true, true, false, true, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
  | true, true, false, false, true, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
  | true, true, false, false, false, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 (-42) 0) (p3Vec3 0 (-42) 0) (p3Vec3 0 0 0)
  | true, false, true, false, false, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 (-42) 0) (p3Vec3 0 (-42) 0) (p3Vec3 0 0 0)
  | true, false, false, true, true, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
  | false, true, true, false, false, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 (-42) 0) (p3Vec3 0 (-42) 0) (p3Vec3 0 0 0)
  | false, true, false, true, true, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
  | true, true, true, false, false, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 (-42) 0) (p3Vec3 0 (-42) 0) (p3Vec3 0 0 0)
  | true, true, false, true, true, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 (-42))
  | _, _, _, _, _, _ => fun _ _ ↦ 0

private def bl2P3Dual84 :
    Bool → Bool → Bool → Bool → Bool → Bool → Fin 6 → Fin 3 → ℤ
  | true, false, false, false, false, false =>
      p3Mat6 (p3Vec3 84 (-42) (-42)) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | false, true, false, false, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 84 (-42) (-42)) (p3Vec3 0 0 0)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | false, false, true, false, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 24 (-12) 60)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | false, false, false, true, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 24 60 (-12)) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | false, false, false, false, true, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 0 0) (p3Vec3 (-24) 84 12) (p3Vec3 0 0 0)
  | false, false, false, false, false, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 (-24) 12 84)
  | true, true, false, false, false, false =>
      p3Mat6 (p3Vec3 84 (-42) (-42)) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | true, false, true, false, false, false =>
      p3Mat6 (p3Vec3 84 (-42) (-84)) (p3Vec3 0 0 0) (p3Vec3 0 0 84)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | true, false, false, true, false, false =>
      p3Mat6 (p3Vec3 84 (-84) (-42)) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 84 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | true, false, false, false, true, false =>
      p3Mat6 (p3Vec3 84 0 (-42)) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 0 0) (p3Vec3 0 84 0) (p3Vec3 0 0 0)
  | true, false, false, false, false, true =>
      p3Mat6 (p3Vec3 84 (-42) 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 84)
  | false, true, true, false, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 84 (-42) (-84)) (p3Vec3 0 0 84)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | false, true, false, true, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 84 (-84) (-42)) (p3Vec3 0 0 0)
        (p3Vec3 0 84 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | false, true, false, false, true, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 84 0 (-42)) (p3Vec3 0 0 0)
        (p3Vec3 0 0 0) (p3Vec3 0 84 0) (p3Vec3 0 0 0)
  | false, true, false, false, false, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 84 (-42) 0) (p3Vec3 0 0 0)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 84)
  | false, false, true, true, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 21 (-21) 63)
        (p3Vec3 21 63 (-21)) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | false, false, true, false, true, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 21 0 63)
        (p3Vec3 0 0 0) (p3Vec3 (-21) 84 21) (p3Vec3 0 0 0)
  | false, false, true, false, false, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 84 (-42) 0)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 (-84) 42 84)
  | false, false, false, true, true, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 84 0 (-42)) (p3Vec3 (-84) 84 42) (p3Vec3 0 0 0)
  | false, false, false, true, false, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 21 63 0) (p3Vec3 0 0 0) (p3Vec3 (-21) 21 84)
  | false, false, false, false, true, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 0 0) (p3Vec3 (-21) 84 0) (p3Vec3 (-21) 0 84)
  | true, true, true, false, false, false =>
      p3Mat6 (p3Vec3 84 (-42) (-84)) (p3Vec3 0 0 0) (p3Vec3 0 0 84)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | true, true, false, true, false, false =>
      p3Mat6 (p3Vec3 84 (-84) (-42)) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 84 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | true, true, false, false, true, false =>
      p3Mat6 (p3Vec3 84 0 (-42)) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 0 0) (p3Vec3 0 84 0) (p3Vec3 0 0 0)
  | true, true, false, false, false, true =>
      p3Mat6 (p3Vec3 84 (-42) 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 84)
  | true, false, true, true, false, false =>
      p3Mat6 (p3Vec3 84 (-84) (-84)) (p3Vec3 0 0 0) (p3Vec3 0 0 84)
        (p3Vec3 0 84 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | true, false, true, false, false, true =>
      p3Mat6 (p3Vec3 84 (-42) (-84)) (p3Vec3 0 0 0) (p3Vec3 0 0 84)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | true, false, false, true, true, false =>
      p3Mat6 (p3Vec3 84 (-84) (-42)) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 84 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | false, true, true, true, false, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 84 (-84) (-84)) (p3Vec3 0 0 84)
        (p3Vec3 0 84 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | false, true, true, false, false, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 84 (-42) (-84)) (p3Vec3 0 0 84)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | false, true, false, true, true, false =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 84 (-84) (-42)) (p3Vec3 0 0 0)
        (p3Vec3 0 84 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | false, false, true, false, true, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 84 0 0)
        (p3Vec3 0 0 0) (p3Vec3 0 84 0) (p3Vec3 (-84) 0 84)
  | false, false, false, true, true, true =>
      p3Mat6 (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 84 0 0) (p3Vec3 (-84) 84 0) (p3Vec3 0 0 84)
  | true, true, true, true, false, false =>
      p3Mat6 (p3Vec3 84 (-84) (-84)) (p3Vec3 0 0 0) (p3Vec3 0 0 84)
        (p3Vec3 0 84 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | true, true, true, false, false, true =>
      p3Mat6 (p3Vec3 84 (-42) (-84)) (p3Vec3 0 0 0) (p3Vec3 0 0 84)
        (p3Vec3 0 0 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | true, true, false, true, true, false =>
      p3Mat6 (p3Vec3 84 (-84) (-42)) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
        (p3Vec3 0 84 0) (p3Vec3 0 0 0) (p3Vec3 0 0 0)
  | _, _, _, _, _, _ => fun _ _ ↦ 0

private lemma bl2P3ProjCoeff84_rel0 :
    ∀ b₀ b₁ b₂ b₃ b₄ b₅ j, bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 0 j =
      bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 3 j - bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 4 j := by
  decide

private lemma bl2P3ProjCoeff84_rel1 :
    ∀ b₀ b₁ b₂ b₃ b₄ b₅ j, bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 1 j =
      bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 3 j - bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 4 j := by
  decide

private lemma bl2P3ProjCoeff84_rel2 :
    ∀ b₀ b₁ b₂ b₃ b₄ b₅ j, bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 2 j =
      bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 3 j - bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 4 j +
        bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 5 j := by
  decide

private lemma bl2P3ProjCoeff84_zero_on :
    ∀ b₀ b₁ b₂ b₃ b₄ b₅ k j,
      (if k = (0 : Fin 6) then b₀ else if k = 1 then b₁ else if k = 2 then b₂ else
        if k = 3 then b₃ else if k = 4 then b₄ else b₅) = true →
      bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ k j = 0 := by
  decide

private lemma bl2P3Dual84_supp :
    ∀ b₀ b₁ b₂ b₃ b₄ b₅ k j,
      (if k = (0 : Fin 6) then b₀ else if k = 1 then b₁ else if k = 2 then b₂ else
        if k = 3 then b₃ else if k = 4 then b₄ else b₅) = false →
      bl2P3Dual84 b₀ b₁ b₂ b₃ b₄ b₅ k j = 0 := by
  decide

private lemma bl2P3Dual84_g3 :
    ∀ b₀ b₁ b₂ b₃ b₄ b₅ j, bl2P3IsUnstableMask6 b₀ b₁ b₂ b₃ b₄ b₅ = true →
      bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 0 j + bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 1 j +
          bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 2 j + bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 3 j +
          (if j = (0 : Fin 3) then 84 else 0) =
        bl2P3Dual84 b₀ b₁ b₂ b₃ b₄ b₅ 0 j + bl2P3Dual84 b₀ b₁ b₂ b₃ b₄ b₅ 1 j +
          bl2P3Dual84 b₀ b₁ b₂ b₃ b₄ b₅ 2 j + bl2P3Dual84 b₀ b₁ b₂ b₃ b₄ b₅ 3 j := by
  decide

private lemma bl2P3Dual84_g4 :
    ∀ b₀ b₁ b₂ b₃ b₄ b₅ j, bl2P3IsUnstableMask6 b₀ b₁ b₂ b₃ b₄ b₅ = true →
      -bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 0 j - bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 1 j -
          bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 2 j + bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 4 j +
          (if j = (0 : Fin 3) then -84 else if j = 1 then 84 else 0) =
        -bl2P3Dual84 b₀ b₁ b₂ b₃ b₄ b₅ 0 j - bl2P3Dual84 b₀ b₁ b₂ b₃ b₄ b₅ 1 j -
          bl2P3Dual84 b₀ b₁ b₂ b₃ b₄ b₅ 2 j + bl2P3Dual84 b₀ b₁ b₂ b₃ b₄ b₅ 4 j := by
  decide

private lemma bl2P3Dual84_g5 :
    ∀ b₀ b₁ b₂ b₃ b₄ b₅ j, bl2P3IsUnstableMask6 b₀ b₁ b₂ b₃ b₄ b₅ = true →
      bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 2 j + bl2P3ProjCoeff84 b₀ b₁ b₂ b₃ b₄ b₅ 5 j +
          (if j = (2 : Fin 3) then 84 else 0) =
        bl2P3Dual84 b₀ b₁ b₂ b₃ b₄ b₅ 2 j + bl2P3Dual84 b₀ b₁ b₂ b₃ b₄ b₅ 5 j := by
  decide

/-- Rational projection coefficient entry `(bl2P3ProjCoeff84 ... k j : ℚ) / 84`. -/
@[expose] def bl2P3ProjCoeffQ (Z : Finset (Fin 6)) (k : Fin 6) (j : Fin 3) : ℚ :=
  (bl2P3ProjCoeff84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) k j : ℚ) / 84

private noncomputable def bl2P3ProjFun (Z : Finset (Fin 6)) (a₁ a₄ a₅ : ℝ) (k : Fin 6) : ℝ :=
  (bl2P3ProjCoeffQ Z k 0 : ℝ) * a₁ + (bl2P3ProjCoeffQ Z k 1 : ℝ) * a₄ +
    (bl2P3ProjCoeffQ Z k 2 : ℝ) * a₅

private lemma bl2P3ProjFun_rel0 (Z : Finset (Fin 6)) (a₁ a₄ a₅ : ℝ) :
    bl2P3ProjFun Z a₁ a₄ a₅ 0 = bl2P3ProjFun Z a₁ a₄ a₅ 3 - bl2P3ProjFun Z a₁ a₄ a₅ 4 := by
  have h (j : Fin 3) : (bl2P3ProjCoeffQ Z 0 j : ℝ) =
      (bl2P3ProjCoeffQ Z 3 j : ℝ) - (bl2P3ProjCoeffQ Z 4 j : ℝ) := by
    simp only [bl2P3ProjCoeffQ, bl2P3ProjCoeff84_rel0]
    push_cast; ring
  simp only [bl2P3ProjFun, h 0, h 1, h 2]; ring

private lemma bl2P3ProjFun_rel1 (Z : Finset (Fin 6)) (a₁ a₄ a₅ : ℝ) :
    bl2P3ProjFun Z a₁ a₄ a₅ 1 = bl2P3ProjFun Z a₁ a₄ a₅ 3 - bl2P3ProjFun Z a₁ a₄ a₅ 4 := by
  have h (j : Fin 3) : (bl2P3ProjCoeffQ Z 1 j : ℝ) =
      (bl2P3ProjCoeffQ Z 3 j : ℝ) - (bl2P3ProjCoeffQ Z 4 j : ℝ) := by
    simp only [bl2P3ProjCoeffQ, bl2P3ProjCoeff84_rel1]
    push_cast; ring
  simp only [bl2P3ProjFun, h 0, h 1, h 2]; ring

private lemma bl2P3ProjFun_rel2 (Z : Finset (Fin 6)) (a₁ a₄ a₅ : ℝ) :
    bl2P3ProjFun Z a₁ a₄ a₅ 2 = bl2P3ProjFun Z a₁ a₄ a₅ 3 - bl2P3ProjFun Z a₁ a₄ a₅ 4 +
      bl2P3ProjFun Z a₁ a₄ a₅ 5 := by
  have h (j : Fin 3) : (bl2P3ProjCoeffQ Z 2 j : ℝ) =
      (bl2P3ProjCoeffQ Z 3 j : ℝ) - (bl2P3ProjCoeffQ Z 4 j : ℝ) +
        (bl2P3ProjCoeffQ Z 5 j : ℝ) := by
    simp only [bl2P3ProjCoeffQ, bl2P3ProjCoeff84_rel2]
    push_cast; ring
  simp only [bl2P3ProjFun, h 0, h 1, h 2]; ring

/-- Closed-form vector representing `-orthProj W_Z χ_D^*` on `bl2P3Fan`. -/
noncomputable def bl2P3ProjVec (Z : Finset (Fin 6)) (a₁ a₄ a₅ : ℝ) :
    OneParamEuclidean bl2P3Fan :=
  bl2P3Vec (bl2P3ProjFun Z a₁ a₄ a₅) (bl2P3ProjFun_rel0 Z a₁ a₄ a₅)
    (bl2P3ProjFun_rel1 Z a₁ a₄ a₅) (bl2P3ProjFun_rel2 Z a₁ a₄ a₅)

@[simp, grind =] theorem bl2P3ProjVec_ofLp (Z : Finset (Fin 6)) (a₁ a₄ a₅ : ℝ) (k : Fin 6) :
    (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray k) =
      (bl2P3ProjCoeffQ Z k 0 : ℝ) * a₁ + (bl2P3ProjCoeffQ Z k 1 : ℝ) * a₄ +
        (bl2P3ProjCoeffQ Z k 2 : ℝ) * a₅ :=
  bl2P3Vec_ofLp _ _ _ _ k

/-- Unified projection theorem for `Bl₂(ℙ³)`: for every `Z ∈ bl2P3UnstableList6` and
`D = bl2P3Divisor a₁ a₄ a₅`, `-orthProj (toricStateSubspace bl2P3Fan (Z.image bl2P3Ray))
(picardRieszDual bl2P3Fan D) = bl2P3ProjVec Z a₁ a₄ a₅`. -/
theorem bl2P3_neg_orthProj_eq_projVec {Z : Finset (Fin 6)} (hZ : Z ∈ bl2P3UnstableList6)
    (a₁ a₄ a₅ : ℝ) :
    -orthProj (toricStateSubspace bl2P3Fan (Z.image bl2P3Ray))
        (picardRieszDual bl2P3Fan (bl2P3Divisor a₁ a₄ a₅)) =
      bl2P3ProjVec Z a₁ a₄ a₅ := by
  rw [neg_eq_iff_eq_neg, eq_comm, eq_orthProj_iff]
  have hmem : bl2P3ProjVec Z a₁ a₄ a₅ ∈ toricStateSubspace bl2P3Fan (Z.image bl2P3Ray) := by
    rw [mem_toricStateSubspace_iff]
    intro ρ hρ; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    rw [bl2P3ProjVec_ofLp]
    have hm : (if k = (0 : Fin 6) then decide ((0 : Fin 6) ∈ Z) else if k = 1 then
        decide ((1 : Fin 6) ∈ Z) else if k = 2 then decide ((2 : Fin 6) ∈ Z) else
        if k = 3 then decide ((3 : Fin 6) ∈ Z) else if k = 4 then decide ((4 : Fin 6) ∈ Z) else
        decide ((5 : Fin 6) ∈ Z)) = true := by
      fin_cases k <;> exact decide_eq_true hk
    simp [bl2P3ProjCoeffQ, bl2P3ProjCoeff84_zero_on _ _ _ _ _ _ k _ hm]
  refine ⟨Submodule.neg_mem _ hmem, fun w hw ↦ ?_⟩
  rw [inner_sub_left, inner_neg_left, inner_picardRieszDual_left, sub_neg_eq_add,
    picardRealFunctional_bl2P3Divisor, oneParamEuclidean_inner_eq_sum, bl2P3_sum_ray,
    Fin.sum_univ_six]
  obtain ⟨hw0, hw1, hw2⟩ := mem_oneParamEuclidean_bl2P3_rel w
  have hwZ (k : Fin 6) (hk : k ∈ Z) : w.1.ofLp (bl2P3Ray k) = 0 :=
    mem_toricStateSubspace_iff.mp hw (bl2P3Ray k) (Finset.mem_image_of_mem bl2P3Ray hk)
  have hmask := (bl2P3_mem_unstableList6_iff Z).mp hZ
  let d (k : Fin 6) : ℝ :=
    ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) k 0 : ℝ) / 84) * a₁ +
    ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) k 1 : ℝ) / 84) * a₄ +
    ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) k 2 : ℝ) / 84) * a₅
  have hd_zero (k : Fin 6) : d k * w.1.ofLp (bl2P3Ray k) = 0 := by
    by_cases hk : k ∈ Z
    · rw [hwZ k hk, mul_zero]
    · have hf : (if k = (0 : Fin 6) then decide ((0 : Fin 6) ∈ Z) else if k = 1 then
          decide ((1 : Fin 6) ∈ Z) else if k = 2 then decide ((2 : Fin 6) ∈ Z) else
          if k = 3 then decide ((3 : Fin 6) ∈ Z) else if k = 4 then decide ((4 : Fin 6) ∈ Z) else
          decide ((5 : Fin 6) ∈ Z)) = false := by
        fin_cases k <;> exact decide_eq_false hk
      simp [d, bl2P3Dual84_supp _ _ _ _ _ _ k _ hf]
  have hg3 (j : Fin 3) : (bl2P3ProjCoeffQ Z 0 j : ℝ) + (bl2P3ProjCoeffQ Z 1 j : ℝ) +
      (bl2P3ProjCoeffQ Z 2 j : ℝ) + (bl2P3ProjCoeffQ Z 3 j : ℝ) +
      (if j = 0 then 1 else 0) =
      ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 0 j : ℝ) / 84) +
      ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 1 j : ℝ) / 84) +
      ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 2 j : ℝ) / 84) +
      ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 3 j : ℝ) / 84) := by
    have hz : ((bl2P3ProjCoeff84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 0 j : ℝ) +
        (bl2P3ProjCoeff84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 1 j : ℝ) +
        (bl2P3ProjCoeff84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 2 j : ℝ) +
        (bl2P3ProjCoeff84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 3 j : ℝ) +
        (if j = 0 then 84 else 0 : ℝ)) =
        ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 0 j : ℝ) +
        (bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 1 j : ℝ) +
        (bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 2 j : ℝ) +
        (bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 3 j : ℝ)) := by
      exact_mod_cast bl2P3Dual84_g3 _ _ _ _ _ _ j hmask
    simp only [bl2P3ProjCoeffQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
    fin_cases j <;> simp at hz ⊢ <;> linarith
  have hg4 (j : Fin 3) : -(bl2P3ProjCoeffQ Z 0 j : ℝ) - (bl2P3ProjCoeffQ Z 1 j : ℝ) -
      (bl2P3ProjCoeffQ Z 2 j : ℝ) + (bl2P3ProjCoeffQ Z 4 j : ℝ) +
      (if j = 0 then -1 else if j = 1 then 1 else 0) =
      -((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 0 j : ℝ) / 84) -
      ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 1 j : ℝ) / 84) -
      ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 2 j : ℝ) / 84) +
      ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 4 j : ℝ) / 84) := by
    have hz : (-(bl2P3ProjCoeff84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 0 j : ℝ) -
        (bl2P3ProjCoeff84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 1 j : ℝ) -
        (bl2P3ProjCoeff84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 2 j : ℝ) +
        (bl2P3ProjCoeff84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 4 j : ℝ) +
        (if j = 0 then -84 else if j = 1 then 84 else 0 : ℝ)) =
        (-((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 0 j : ℝ)) -
        (bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 1 j : ℝ) -
        (bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 2 j : ℝ) +
        (bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 4 j : ℝ)) := by
      exact_mod_cast bl2P3Dual84_g4 _ _ _ _ _ _ j hmask
    simp only [bl2P3ProjCoeffQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
    fin_cases j <;> simp at hz ⊢ <;> linarith
  have hg5 (j : Fin 3) : (bl2P3ProjCoeffQ Z 2 j : ℝ) + (bl2P3ProjCoeffQ Z 5 j : ℝ) +
      (if j = 2 then 1 else 0) =
      ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 2 j : ℝ) / 84) +
      ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 5 j : ℝ) / 84) := by
    have hz : ((bl2P3ProjCoeff84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 2 j : ℝ) +
        (bl2P3ProjCoeff84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 5 j : ℝ) +
        (if j = 2 then 84 else 0 : ℝ)) =
        ((bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 2 j : ℝ) +
        (bl2P3Dual84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) 5 j : ℝ)) := by
      exact_mod_cast bl2P3Dual84_g5 _ _ _ _ _ _ j hmask
    simp only [bl2P3ProjCoeffQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
    fin_cases j <;> simp at hz ⊢ <;> linarith
  have hg3_0 := hg3 0; have hg3_1 := hg3 1; have hg3_2 := hg3 2
  have hg4_0 := hg4 0; have hg4_1 := hg4 1; have hg4_2 := hg4 2
  have hg5_0 := hg5 0; have hg5_1 := hg5 1; have hg5_2 := hg5 2
  norm_num at hg3_0 hg3_1 hg3_2 hg4_0 hg4_1 hg4_2 hg5_0 hg5_1 hg5_2
  have hg3_r : (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 0) +
      (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 1) +
      (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 2) +
      (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 3) + a₁ = d 0 + d 1 + d 2 + d 3 := by
    simp only [bl2P3ProjVec_ofLp, d]; linear_combination a₁ * hg3_0 + a₄ * hg3_1 + a₅ * hg3_2
  have hg4_r : -(bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 0) -
      (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 1) -
      (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 2) +
      (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 4) - a₁ + a₄ =
      -d 0 - d 1 - d 2 + d 4 := by
    simp only [bl2P3ProjVec_ofLp, d]; linear_combination a₁ * hg4_0 + a₄ * hg4_1 + a₅ * hg4_2
  have hg5_r : (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 2) +
      (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 5) + a₅ = d 2 + d 5 := by
    simp only [bl2P3ProjVec_ofLp, d]; linear_combination a₁ * hg5_0 + a₄ * hg5_1 + a₅ * hg5_2
  calc
    a₁ * w.1.ofLp (bl2P3Ray 1) + a₄ * w.1.ofLp (bl2P3Ray 4) + a₅ * w.1.ofLp (bl2P3Ray 5) +
        ((bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 0) * w.1.ofLp (bl2P3Ray 0) +
          (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 1) * w.1.ofLp (bl2P3Ray 1) +
          (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 2) * w.1.ofLp (bl2P3Ray 2) +
          (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 3) * w.1.ofLp (bl2P3Ray 3) +
          (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 4) * w.1.ofLp (bl2P3Ray 4) +
          (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 5) * w.1.ofLp (bl2P3Ray 5))
      = ((bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 0) +
            (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 1) +
            (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 2) +
            (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 3) + a₁) * w.1.ofLp (bl2P3Ray 3) +
          (-(bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 0) -
            (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 1) -
            (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 2) +
            (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 4) - a₁ + a₄) * w.1.ofLp (bl2P3Ray 4) +
          ((bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 2) +
            (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray 5) + a₅) * w.1.ofLp (bl2P3Ray 5) := by
          rw [hw0, hw1, hw2]; ring
    _ = (d 0 + d 1 + d 2 + d 3) * w.1.ofLp (bl2P3Ray 3) +
          (-d 0 - d 1 - d 2 + d 4) * w.1.ofLp (bl2P3Ray 4) +
          (d 2 + d 5) * w.1.ofLp (bl2P3Ray 5) := by rw [hg3_r, hg4_r, hg5_r]
    _ = ∑ k : Fin 6, d k * w.1.ofLp (bl2P3Ray k) := by rw [Fin.sum_univ_six, hw0, hw1, hw2]; ring
    _ = 0 := Finset.sum_eq_zero fun k _ ↦ hd_zero k

end Bl2P3Projections

/-! ### 2. Curved Type-Two Wall $Z_{5, 03}$ and Non-Convex / Non-Polyhedral Semi-Chamber (§7.2) -/

section Bl2P3NonconvexSemiChamber

/-- `84`-scaled integer projection entry for `Z ⊆ Fin 6`, ray `k`, and divisor coordinate `j`. -/
@[expose] def p3C84Z (Z : Finset (Fin 6)) (k : Fin 6) (j : Fin 3) : ℤ :=
  bl2P3ProjCoeff84 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) (5 ∈ Z) k j

/-- `84`-scaled integer evaluation of `-Proj_{W_Z} χ_D^*` at integer divisor `(a₁, a₄, a₅)`. -/
@[expose] def p3Eval84 (Z : Finset (Fin 6)) (a₁ a₄ a₅ : ℤ) (k : Fin 6) : ℤ :=
  p3C84Z Z k 0 * a₁ + p3C84Z Z k 1 * a₄ + p3C84Z Z k 2 * a₅

/-- `7056`-scaled integer squared norm of `-Proj_{W_Z} χ_D^*` at integer divisor `(a₁, a₄, a₅)`. -/
@[expose] def p3EvalQ (Z : Finset (Fin 6)) (a₁ a₄ a₅ : ℤ) : ℤ :=
  ∑ k : Fin 6, (p3Eval84 Z a₁ a₄ a₅ k) ^ 2

private def p3QuadCoeff (Z : Finset (Fin 6)) : Fin 6 → ℤ
  | 0 => ∑ k : Fin 6, (p3C84Z Z k 0) ^ 2
  | 1 => ∑ k : Fin 6, (p3C84Z Z k 1) ^ 2
  | 2 => ∑ k : Fin 6, (p3C84Z Z k 2) ^ 2
  | 3 => ∑ k : Fin 6, 2 * p3C84Z Z k 0 * p3C84Z Z k 1
  | 4 => ∑ k : Fin 6, 2 * p3C84Z Z k 0 * p3C84Z Z k 2
  | 5 => ∑ k : Fin 6, 2 * p3C84Z Z k 1 * p3C84Z Z k 2

private lemma bl2P3_symm_image_cancel' (S' : Finset bl2P3Fan.Ray) :
    (S'.image bl2P3RayEquiv.symm).image bl2P3Ray = S' := by
  ext ν; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ h ▸ by rwa [bl2P3Ray_def, Equiv.apply_symm_apply],
    fun h ↦ ⟨bl2P3RayEquiv.symm ν, ⟨ν, h, rfl⟩,
      by rw [bl2P3Ray_def, Equiv.apply_symm_apply]⟩⟩

private theorem norm_sq_bl2P3ProjVec (Z : Finset (Fin 6)) (a₁ a₄ a₅ : ℝ) :
    7056 * ‖bl2P3ProjVec Z a₁ a₄ a₅‖ ^ 2 =
      (p3QuadCoeff Z 0 : ℝ) * a₁ ^ 2 + (p3QuadCoeff Z 1 : ℝ) * a₄ ^ 2 +
      (p3QuadCoeff Z 2 : ℝ) * a₅ ^ 2 + (p3QuadCoeff Z 3 : ℝ) * (a₁ * a₄) +
      (p3QuadCoeff Z 4 : ℝ) * (a₁ * a₅) + (p3QuadCoeff Z 5 : ℝ) * (a₄ * a₅) := by
  rw [oneParamEuclidean_norm_sq_eq_sum, bl2P3_sum_ray, Fin.sum_univ_six]
  simp only [bl2P3ProjVec_ofLp, bl2P3ProjCoeffQ, p3QuadCoeff, p3C84Z, Fin.sum_univ_six,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]
  ring

/-- `7056`-scaled integer squared-norm identity for `bl2P3ProjVec`. -/
theorem norm_sq_bl2P3ProjVec_int (Z : Finset (Fin 6)) (a₁ a₄ a₅ : ℤ) :
    7056 * ‖bl2P3ProjVec Z a₁ a₄ a₅‖ ^ 2 = (p3EvalQ Z a₁ a₄ a₅ : ℝ) := by
  rw [oneParamEuclidean_norm_sq_eq_sum, bl2P3_sum_ray]
  have hc (k : Fin 6) :
      (bl2P3ProjVec Z a₁ a₄ a₅).1.ofLp (bl2P3Ray k) = (p3Eval84 Z a₁ a₄ a₅ k : ℝ) / 84 := by
    rw [bl2P3ProjVec_ofLp]
    simp only [bl2P3ProjCoeffQ, p3Eval84, p3C84Z, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat,
      Int.cast_add, Int.cast_mul]; ring
  simp_rw [hc, div_pow, ← Finset.sum_div, p3EvalQ, Int.cast_sum, Int.cast_pow]
  norm_num; ring

/-- The curved type-two wall `Z_{5, 03}` in `ampleCone bl2P3Fan`. -/
noncomputable def bl2P3WallZ5_03 : Set (PicardReal bl2P3Fan) :=
  toricProjNormEqualLocus bl2P3Fan (({5} : Finset (Fin 6)).image bl2P3Ray)
    (({0, 3} : Finset (Fin 6)).image bl2P3Ray)

/-- Explicit Lorentzian quadratic form `((2a₁ - a₄)² + 7a₄² - 7a₅²) / 14` of `Z_{5, 03}`. -/
theorem wallQuadraticForm_bl2P3_5_03 (a₁ a₄ a₅ : ℝ) :
    wallQuadraticForm bl2P3Fan (({5} : Finset (Fin 6)).image bl2P3Ray)
        (({0, 3} : Finset (Fin 6)).image bl2P3Ray) (bl2P3Divisor a₁ a₄ a₅) =
      ((2 * a₁ - a₄) ^ 2 + 7 * a₄ ^ 2 - 7 * a₅ ^ 2) / 14 := by
  rw [wallQuadraticForm_apply,
    ← norm_neg (orthProj (toricStateSubspace bl2P3Fan (({5} : Finset (Fin 6)).image bl2P3Ray)) _),
    ← norm_neg (orthProj (toricStateSubspace bl2P3Fan
      (({0, 3} : Finset (Fin 6)).image bl2P3Ray)) _),
    bl2P3_neg_orthProj_eq_projVec (by decide) a₁ a₄ a₅,
    bl2P3_neg_orthProj_eq_projVec (by decide) a₁ a₄ a₅]
  have h1 := norm_sq_bl2P3ProjVec {5} a₁ a₄ a₅
  have h2 := norm_sq_bl2P3ProjVec {0, 3} a₁ a₄ a₅
  have hc1 : ∀ m : Fin 6, p3QuadCoeff {5} m = ![2016, 4032, 0, -2016, 0, 0] m := by decide
  have hc2 : ∀ m : Fin 6, p3QuadCoeff {0, 3} m = ![0, 0, 3528, 0, 0, 0] m := by decide
  simp only [hc1, hc2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
  push_cast at h1 h2
  linear_combination (h1 - h2) / 7056

/-- `({5}.image bl2P3Ray, {0, 3}.image bl2P3Ray)` is a genuine type-two wall pair on `Bl₂(ℙ³)`. -/
theorem isTypeTwoWallPair_bl2P3_5_03 :
    IsTypeTwoWallPair bl2P3Fan (({5} : Finset (Fin 6)).image bl2P3Ray)
      (({0, 3} : Finset (Fin 6)).image bl2P3Ray) := by
  rw [isTypeTwoWallPair_iff]
  refine ⟨(bl2P3_mem_unstableStateFinset_image_iff {5}).mpr (by decide),
    (bl2P3_mem_unstableStateFinset_image_iff {0, 3}).mpr (by decide), ?_, ?_, ?_, ?_⟩
  · intro hle
    have hv : bl2P3ProjVec {5} 3 2 2 ∈
        toricStateSubspace bl2P3Fan (({5} : Finset (Fin 6)).image bl2P3Ray) := by
      rw [← bl2P3_neg_orthProj_eq_projVec (by decide) 3 2 2]
      exact Submodule.neg_mem _ (orthProj_mem _ _)
    have h0 := mem_toricStateSubspace_iff.mp (hle hv) (bl2P3Ray 0)
      (Finset.mem_image_of_mem _ (by decide))
    rw [bl2P3ProjVec_ofLp] at h0
    norm_num [bl2P3ProjCoeffQ, bl2P3ProjCoeff84, p3Mat6, p3Vec3] at h0
  · intro hle
    have hv : bl2P3ProjVec {0, 3} 3 2 2 ∈
        toricStateSubspace bl2P3Fan (({0, 3} : Finset (Fin 6)).image bl2P3Ray) := by
      rw [← bl2P3_neg_orthProj_eq_projVec (by decide) 3 2 2]
      exact Submodule.neg_mem _ (orthProj_mem _ _)
    have h5 := mem_toricStateSubspace_iff.mp (hle hv) (bl2P3Ray 5)
      (Finset.mem_image_of_mem _ (by decide))
    rw [bl2P3ProjVec_ofLp] at h5
    norm_num [bl2P3ProjCoeffQ, bl2P3ProjCoeff84, p3Mat6, p3Vec3] at h5
  · refine ⟨bl2P3Divisor 5 3 4, ?_⟩
    rw [toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone, Set.mem_inter_iff, Set.mem_ofPred_eq,
      wallQuadraticForm_bl2P3_5_03, bl2P3_mem_ampleCone_iff]
    norm_num
  · refine ssubset_iff_subset_ne.mpr ⟨toricProjNormEqualLocus_subset_ampleCone _ _ _, fun heq ↦ ?_⟩
    have hmem : bl2P3Divisor 60 22 43 ∈ ampleCone bl2P3Fan := by
      rw [bl2P3_mem_ampleCone_iff]; norm_num
    rw [← heq, toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone, Set.mem_inter_iff,
      Set.mem_ofPred_eq, wallQuadraticForm_bl2P3_5_03] at hmem
    norm_num at hmem

/-- `bl2P3WallZ5_03` is a genuine type-two wall of `bl2P3Fan`. -/
theorem isTypeTwoWall_bl2P3_Z5_03 : IsTypeTwoWall bl2P3Fan bl2P3WallZ5_03 := by
  have hp := isTypeTwoWallPair_bl2P3_5_03
  rw [isTypeTwoWallPair_iff] at hp
  rw [isTypeTwoWall_def]
  exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2, _, _, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, rfl⟩

private lemma norm_sq_bl2P3ProjVec_bernstein (Z : Finset (Fin 6))
    (x₁ x₄ x₅ y₁ y₄ y₅ : ℤ) (a b : ℝ) :
    7056 * ‖bl2P3ProjVec Z (a * x₁ + b * y₁) (a * x₄ + b * y₄) (a * x₅ + b * y₅)‖ ^ 2 =
      a ^ 2 * (p3EvalQ Z x₁ x₄ x₅ : ℝ) +
      a * b * ((p3EvalQ Z (x₁ + y₁) (x₄ + y₄) (x₅ + y₅) : ℝ) -
        (p3EvalQ Z x₁ x₄ x₅ : ℝ) - (p3EvalQ Z y₁ y₄ y₅ : ℝ)) +
      b ^ 2 * (p3EvalQ Z y₁ y₄ y₅ : ℝ) := by
  have hab := norm_sq_bl2P3ProjVec Z (a * x₁ + b * y₁) (a * x₄ + b * y₄) (a * x₅ + b * y₅)
  have hx := (norm_sq_bl2P3ProjVec_int Z x₁ x₄ x₅).symm.trans (norm_sq_bl2P3ProjVec Z x₁ x₄ x₅)
  have hy := (norm_sq_bl2P3ProjVec_int Z y₁ y₄ y₅).symm.trans (norm_sq_bl2P3ProjVec Z y₁ y₄ y₅)
  have hxy := (norm_sq_bl2P3ProjVec_int Z (x₁ + y₁) (x₄ + y₄) (x₅ + y₅)).symm.trans
    (norm_sq_bl2P3ProjVec Z ((x₁ + y₁ : ℤ) : ℝ) ((x₄ + y₄ : ℤ) : ℝ) ((x₅ + y₅ : ℤ) : ℝ))
  push_cast at hxy
  linear_combination hab - a ^ 2 * hx - b ^ 2 * hy - a * b * (hxy - hx - hy)

private abbrev p3BernsteinOK (x₁ x₄ x₅ y₁ y₄ y₅ : ℤ) : Prop :=
  (∀ Z ∈ bl2P3UnstableList6, ∀ k : Fin 6,
    (p3C84Z Z k 0 = 0 ∧ p3C84Z Z k 1 = 0 ∧ p3C84Z Z k 2 = 0) ∨
    0 < p3Eval84 Z x₁ x₄ x₅ k * p3Eval84 Z y₁ y₄ y₅ k) ∧
  (∀ Z₁ ∈ bl2P3UnstableList6, ∀ Z₂ ∈ bl2P3UnstableList6,
    (∀ m : Fin 6, p3QuadCoeff Z₁ m = p3QuadCoeff Z₂ m) ∨
    let A := p3EvalQ Z₁ x₁ x₄ x₅ - p3EvalQ Z₂ x₁ x₄ x₅
    let B := p3EvalQ Z₁ y₁ y₄ y₅ - p3EvalQ Z₂ y₁ y₄ y₅
    let C := (p3EvalQ Z₁ (x₁ + y₁) (x₄ + y₄) (x₅ + y₅) -
      p3EvalQ Z₂ (x₁ + y₁) (x₄ + y₄) (x₅ + y₅)) - A - B
    (0 < A ∧ 0 ≤ C ∧ 0 < B) ∨ (A < 0 ∧ C ≤ 0 ∧ B < 0))

private lemma bl2P3_bernstein_seg1 : p3BernsteinOK 60 22 43 60 23 43 := by decide

private lemma bl2P3_bernstein_seg2 : p3BernsteinOK 60 23 43 100 31 71 := by decide

private lemma bl2P3_segment_disjoint_walls {x₁ x₄ x₅ y₁ y₄ y₅ : ℤ}
    (hok : p3BernsteinOK x₁ x₄ x₅ y₁ y₄ y₅)
    {D : PicardReal bl2P3Fan}
    (hD : D ∈ segment ℝ (bl2P3Divisor x₁ x₄ x₅) (bl2P3Divisor y₁ y₄ y₅))
    {H : Set (PicardReal bl2P3Fan)} (hH : IsWall bl2P3Fan H) : D ∉ H := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hD
  have hD_eq : a • bl2P3Divisor x₁ x₄ x₅ + b • bl2P3Divisor y₁ y₄ y₅ =
      bl2P3Divisor (a * x₁ + b * y₁) (a * x₄ + b * y₄) (a * x₅ + b * y₅) := by
    rw [bl2P3Divisor_smul, bl2P3Divisor_smul, bl2P3Divisor_add]
  intro hDH
  rw [isWall_def, isTypeOneWall_def, isTypeTwoWall_def] at hH
  rcases hH with ⟨_, hss, Z', ρ, hZ', _, _, rfl⟩ | ⟨_, hss, Z₁', Z₂', hZ₁', hZ₂', _, _, rfl⟩
  · let Z := Z'.image bl2P3RayEquiv.symm
    have hZ : Z ∈ bl2P3UnstableList6 := (bl2P3_mem_unstableStateFinset_iff Z').mp hZ'
    have hZ_eq : Z.image bl2P3Ray = Z' := bl2P3_symm_image_cancel' Z'
    obtain ⟨k, rfl⟩ := bl2P3RayEquiv.surjective ρ
    rw [← bl2P3Ray_def] at hss hDH
    have heval (c₁ c₄ c₅ : ℝ) :
        wallTypeOneFunctional bl2P3Fan Z' (bl2P3Ray k) (bl2P3Divisor c₁ c₄ c₅) =
          -((p3C84Z Z k 0 : ℝ) * c₁ + (p3C84Z Z k 1 : ℝ) * c₄ + (p3C84Z Z k 2 : ℝ) * c₅) / 84 := by
      rw [wallTypeOneFunctional_apply, ← hZ_eq,
        show orthProj (toricStateSubspace bl2P3Fan (Z.image bl2P3Ray))
          (picardRieszDual bl2P3Fan (bl2P3Divisor c₁ c₄ c₅)) =
          -(-orthProj (toricStateSubspace bl2P3Fan (Z.image bl2P3Ray))
            (picardRieszDual bl2P3Fan (bl2P3Divisor c₁ c₄ c₅))) by simp,
        bl2P3_neg_orthProj_eq_projVec hZ]
      change -(bl2P3ProjVec Z c₁ c₄ c₅).1.ofLp (bl2P3Ray k) = _
      rw [bl2P3ProjVec_ofLp]
      simp only [bl2P3ProjCoeffQ, p3C84Z, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
      ring
    rcases hok.1 Z hZ k with hzero | hpos
    · apply wallTypeOneFunctional_ne_zero_of_ssubset hss.ne
      refine LinearMap.ext fun D' ↦ ?_
      obtain ⟨⟨c₁, c₄, c₅⟩, rfl⟩ := bl2P3Divisor_surjective D'
      rw [LinearMap.zero_apply, heval, hzero.1, hzero.2.1, hzero.2.2]
      norm_num
    · rw [toricProjEqualLocus_insert_eq_ker_inter_ampleCone, Set.mem_inter_iff, SetLike.mem_coe,
        LinearMap.mem_ker, hD_eq, heval] at hDH
      let fx : ℝ := (p3C84Z Z k 0 : ℝ) * x₁ + (p3C84Z Z k 1 : ℝ) * x₄ + (p3C84Z Z k 2 : ℝ) * x₅
      let fy : ℝ := (p3C84Z Z k 0 : ℝ) * y₁ + (p3C84Z Z k 1 : ℝ) * y₄ + (p3C84Z Z k 2 : ℝ) * y₅
      have hlin0 : a * fx + b * fy = 0 := by dsimp only [fx, fy]; linarith [hDH.1]
      have hposR : (0 : ℝ) < (p3Eval84 Z x₁ x₄ x₅ k : ℝ) * (p3Eval84 Z y₁ y₄ y₅ k : ℝ) := by
        exact_mod_cast hpos
      simp only [p3Eval84, Int.cast_add, Int.cast_mul] at hposR
      change 0 < fx * fy at hposR
      rcases eq_or_ne a 0 with rfl | ha0
      · have hb1 : b = 1 := by linarith [hab]
        subst hb1
        have hfy0 : fy = 0 := by linarith [hlin0]
        rw [hfy0, mul_zero] at hposR
        exact lt_irrefl 0 hposR
      · have ha_pos : 0 < a := lt_of_le_of_ne ha ha0.symm
        rcases mul_pos_iff.mp hposR with ⟨hfx, hfy⟩ | ⟨hfx, hfy⟩
        · linarith [hlin0, mul_pos ha_pos hfx, mul_nonneg hb hfy.le]
        · linarith [hlin0, mul_neg_of_pos_of_neg ha_pos hfx,
            mul_nonpos_of_nonneg_of_nonpos hb hfy.le]
  · let Z₁ := Z₁'.image bl2P3RayEquiv.symm
    let Z₂ := Z₂'.image bl2P3RayEquiv.symm
    have hZ₁ : Z₁ ∈ bl2P3UnstableList6 := (bl2P3_mem_unstableStateFinset_iff Z₁').mp hZ₁'
    have hZ₂ : Z₂ ∈ bl2P3UnstableList6 := (bl2P3_mem_unstableStateFinset_iff Z₂').mp hZ₂'
    have hZ₁_eq : Z₁.image bl2P3Ray = Z₁' := bl2P3_symm_image_cancel' Z₁'
    have hZ₂_eq : Z₂.image bl2P3Ray = Z₂' := bl2P3_symm_image_cancel' Z₂'
    rcases hok.2 Z₁ hZ₁ Z₂ hZ₂ with heq_coeff | hbern
    · apply hss.ne
      rw [toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone]
      refine Set.inter_eq_right.mpr fun D' _ ↦ ?_
      obtain ⟨⟨c₁, c₄, c₅⟩, rfl⟩ := bl2P3Divisor_surjective D'
      rw [Set.mem_ofPred_eq, wallQuadraticForm_apply, ← hZ₁_eq, ← hZ₂_eq,
        ← norm_neg (orthProj (toricStateSubspace bl2P3Fan (Z₁.image bl2P3Ray)) _),
        ← norm_neg (orthProj (toricStateSubspace bl2P3Fan (Z₂.image bl2P3Ray)) _),
        bl2P3_neg_orthProj_eq_projVec hZ₁, bl2P3_neg_orthProj_eq_projVec hZ₂]
      have hq1 := norm_sq_bl2P3ProjVec Z₁ c₁ c₄ c₅
      have hq2 := norm_sq_bl2P3ProjVec Z₂ c₁ c₄ c₅
      simp only [heq_coeff] at hq1
      linarith
    · rw [toricProjNormEqualLocus_eq_zeroLocus_inter_ampleCone, Set.mem_inter_iff,
        Set.mem_ofPred_eq, hD_eq, wallQuadraticForm_apply, ← hZ₁_eq, ← hZ₂_eq,
        ← norm_neg (orthProj (toricStateSubspace bl2P3Fan (Z₁.image bl2P3Ray)) _),
        ← norm_neg (orthProj (toricStateSubspace bl2P3Fan (Z₂.image bl2P3Ray)) _),
        bl2P3_neg_orthProj_eq_projVec hZ₁, bl2P3_neg_orthProj_eq_projVec hZ₂] at hDH
      have hb1 := norm_sq_bl2P3ProjVec_bernstein Z₁ x₁ x₄ x₅ y₁ y₄ y₅ a b
      have hb2 := norm_sq_bl2P3ProjVec_bernstein Z₂ x₁ x₄ x₅ y₁ y₄ y₅ a b
      let A : ℤ := p3EvalQ Z₁ x₁ x₄ x₅ - p3EvalQ Z₂ x₁ x₄ x₅
      let B : ℤ := p3EvalQ Z₁ y₁ y₄ y₅ - p3EvalQ Z₂ y₁ y₄ y₅
      let C : ℤ := (p3EvalQ Z₁ (x₁ + y₁) (x₄ + y₄) (x₅ + y₅) -
        p3EvalQ Z₂ (x₁ + y₁) (x₄ + y₄) (x₅ + y₅)) - A - B
      have hcomb : a ^ 2 * (A : ℝ) + a * b * (C : ℝ) + b ^ 2 * (B : ℝ) = 0 := by
        dsimp only [A, B, C]; push_cast; linarith [hDH.1, hb1, hb2]
      have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
      rcases eq_or_ne a 0 with rfl | ha0
      · have hb1 : b = 1 := by linarith [hab]
        subst hb1
        norm_num at hcomb
        rcases hbern with ⟨_, _, hB⟩ | ⟨_, _, hB⟩
        · have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
          linarith [hcomb, hBR]
        · have hBR : (B : ℝ) < 0 := by exact_mod_cast hB
          linarith [hcomb, hBR]
      · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha0
        rcases hbern with ⟨hA, hC, hB⟩ | ⟨hA, hC, hB⟩
        · have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
          have hCR : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
          have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
          linarith [hcomb, mul_pos ha2 hAR, mul_nonneg hab_nn hCR,
            mul_nonneg (sq_nonneg b) hBR.le]
        · have hAR : (A : ℝ) < 0 := by exact_mod_cast hA
          have hCR : (C : ℝ) ≤ 0 := by exact_mod_cast hC
          have hBR : (B : ℝ) < 0 := by exact_mod_cast hB
          linarith [hcomb, mul_neg_of_pos_of_neg ha2 hAR,
            mul_nonpos_of_nonneg_of_nonpos hab_nn hCR,
            mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hBR.le]

private lemma bl2P3_mem_same_semiChamber_of_segment {X Y : PicardReal bl2P3Fan}
    (hX : X ∈ ampleCone bl2P3Fan) (hY : Y ∈ ampleCone bl2P3Fan)
    (hdisj : ∀ D ∈ segment ℝ X Y, ∀ H, IsWall bl2P3Fan H → D ∉ H)
    {S₀ : Set (PicardReal bl2P3Fan)} (hS₀ : IsSemiChamber bl2P3Fan S₀) (hXS₀ : X ∈ S₀) :
    Y ∈ S₀ := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal bl2P3Fan)
  let _ := ModuleTopology.continuousSMul ℝ (PicardReal bl2P3Fan)
  let T : Set (PicardReal bl2P3Fan) :=
    ⋃₀ {S : Set (PicardReal bl2P3Fan) | IsSemiChamber bl2P3Fan S ∧ S ≠ S₀}
  have hT_open : IsOpen T := isOpen_sUnion fun _ h ↦ h.1.isOpen
  have hST_disj : Disjoint S₀ T := Set.disjoint_sUnion_right.mpr fun S hS ↦
    pairwise_disjoint_isSemiChamber bl2P3Fan hS₀ hS.1 hS.2.symm
  have hsub : segment ℝ X Y ⊆ S₀ ∪ T := fun D hD ↦ by
    have hmem := (ampleCone_eq_sUnion_walls_union_semiChambers bl2P3Fan).subset
      (segment_subset_ampleCone hX hY hD)
    rcases hmem with ⟨H, hH, hDH⟩ | ⟨S, hS, hDS⟩
    · exact (hdisj D hD H hH hDH).elim
    · by_cases heq : S = S₀
      · exact Or.inl (heq ▸ hDS)
      · exact Or.inr ⟨S, ⟨hS, heq⟩, hDS⟩
  exact (convex_segment X Y).isPreconnected.subset_left_of_subset_union
    hS₀.isOpen hT_open hST_disj hsub ⟨X, left_mem_segment ℝ X Y, hXS₀⟩ (right_mem_segment ℝ X Y)

/-- The ample divisors `D₁ = bl2P3Divisor 60 22 43` and `D₂ = bl2P3Divisor 100 31 71` belong to a
single common semi-chamber `S` of `bl2P3Fan` (connected inside `S` via `P = bl2P3Divisor 60 23 43`).
-/
theorem bl2P3_same_semiChamber_witness :
    ∃ S : Set (PicardReal bl2P3Fan),
      IsSemiChamber bl2P3Fan S ∧
      bl2P3Divisor 60 22 43 ∈ S ∧
      bl2P3Divisor 100 31 71 ∈ S := by
  let D₁ := bl2P3Divisor (60 : ℤ) (22 : ℤ) (43 : ℤ)
  let P := bl2P3Divisor (60 : ℤ) (23 : ℤ) (43 : ℤ)
  let D₂ := bl2P3Divisor (100 : ℤ) (31 : ℤ) (71 : ℤ)
  have hD₁_amp : D₁ ∈ ampleCone bl2P3Fan := by
    change bl2P3Divisor 60 22 43 ∈ ampleCone bl2P3Fan; rw [bl2P3_mem_ampleCone_iff]; norm_num
  have hP_amp : P ∈ ampleCone bl2P3Fan := by
    change bl2P3Divisor 60 23 43 ∈ ampleCone bl2P3Fan; rw [bl2P3_mem_ampleCone_iff]; norm_num
  have hD₂_amp : D₂ ∈ ampleCone bl2P3Fan := by
    change bl2P3Divisor 100 31 71 ∈ ampleCone bl2P3Fan; rw [bl2P3_mem_ampleCone_iff]; norm_num
  have hseg1 : ∀ D ∈ segment ℝ D₁ P, ∀ H, IsWall bl2P3Fan H → D ∉ H :=
    fun _ hD _ hH ↦ bl2P3_segment_disjoint_walls bl2P3_bernstein_seg1 hD hH
  have hseg2 : ∀ D ∈ segment ℝ P D₂, ∀ H, IsWall bl2P3Fan H → D ∉ H :=
    fun _ hD _ hH ↦ bl2P3_segment_disjoint_walls bl2P3_bernstein_seg2 hD hH
  rcases (ampleCone_eq_sUnion_walls_union_semiChambers bl2P3Fan).subset hD₁_amp with
    ⟨H, hH, hDH⟩ | ⟨S₀, hS₀, hD₁S₀⟩
  · exact (hseg1 D₁ (left_mem_segment ℝ D₁ P) H hH hDH).elim
  · have hPS₀ : P ∈ S₀ := bl2P3_mem_same_semiChamber_of_segment hD₁_amp hP_amp hseg1 hS₀ hD₁S₀
    have hD₂S₀ : D₂ ∈ S₀ := bl2P3_mem_same_semiChamber_of_segment hP_amp hD₂_amp hseg2 hS₀ hPS₀
    exact ⟨S₀, hS₀, by simpa [D₁] using hD₁S₀, by simpa [D₂] using hD₂S₀⟩

/-- **Section 7.2 (`\label{blow_up_2_pts}`) — Non-convexity and non-polyhedral closure**:
on `Bl₂(ℙ³)`, there exists a semi-chamber `S` of `ampleCone bl2P3Fan` such that:
1. `S` is **not convex** (`¬ Convex ℝ S`),
2. its topological closure `closure S` is **not convex** (`¬ Convex ℝ (closure S)`),
3. `closure S` is **not a pointed / polyhedral cone** (`closure S ≠ (σ : Set _)` for any
   `σ : PointedCone ℝ (PicardReal bl2P3Fan)`), and
4. `closure S` is **not an intersection of finitely many closed half-spaces**
   (`closure S ≠ ⋂ g ∈ T, closedHalfSpace g`). -/
theorem exists_isSemiChamber_closure_not_polyhedralCone_bl2P3Fan :
    let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal bl2P3Fan)
    ∃ S : Set (PicardReal bl2P3Fan),
      IsSemiChamber bl2P3Fan S ∧
      ¬ Convex ℝ S ∧
      ¬ Convex ℝ (closure S) ∧
      (∀ σ : PointedCone ℝ (PicardReal bl2P3Fan),
        closure S ≠ (σ : Set (PicardReal bl2P3Fan))) ∧
      (∀ T : Finset (Module.Dual ℝ (PicardReal bl2P3Fan)),
        closure S ≠ ⋂ g ∈ T, closedHalfSpace g) := by
  let _ := IsModuleTopology.isTopologicalAddGroup ℝ (PicardReal bl2P3Fan)
  obtain ⟨S, hS, hD₁, hD₂⟩ := bl2P3_same_semiChamber_witness
  let Z₁ := ({5} : Finset (Fin 6)).image bl2P3Ray
  let Z₂ := ({0, 3} : Finset (Fin 6)).image bl2P3Ray
  let Q := wallQuadraticForm bl2P3Fan Z₁ Z₂
  have hQD₁ : 0 < Q (bl2P3Divisor 60 22 43) := by
    change 0 < wallQuadraticForm bl2P3Fan Z₁ Z₂ (bl2P3Divisor 60 22 43)
    rw [wallQuadraticForm_bl2P3_5_03]; norm_num
  have hQ_pos_on_S : ∀ D ∈ S, 0 < Q D := fun D hD ↦ by
    rcases hS.same_sign_typeTwo isTypeTwoWallPair_bl2P3_5_03 hD₁ hD with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · linarith
  have hQ_nonneg_closure : ∀ D ∈ closure S, 0 ≤ Q D := by
    have hclosed : IsClosed {D : PicardReal bl2P3Fan | 0 ≤ Q D} :=
      isClosed_le continuous_const (continuous_wallQuadraticForm bl2P3Fan Z₁ Z₂)
    exact fun D hD ↦ closure_minimal (fun x hx ↦ (hQ_pos_on_S x hx).le) hclosed hD
  let M : PicardReal bl2P3Fan :=
    (1 / 2 : ℝ) • bl2P3Divisor 60 22 43 + (1 / 2 : ℝ) • bl2P3Divisor 100 31 71
  have hM_eq : M = bl2P3Divisor 80 (53 / 2) 57 := by
    simp only [M, bl2P3Divisor_smul, bl2P3Divisor_add]; congr 1 <;> norm_num
  have hQM_neg : Q M < 0 := by
    rw [hM_eq]; change wallQuadraticForm bl2P3Fan Z₁ Z₂ _ < 0
    rw [wallQuadraticForm_bl2P3_5_03]; norm_num
  have hM_not_cl : M ∉ closure S := fun hM ↦ (hQ_nonneg_closure M hM).not_gt hQM_neg
  have hM_not_S : M ∉ S := fun hM ↦ hM_not_cl (subset_closure hM)
  have hnot_conv_cl : ¬ Convex ℝ (closure S) := fun hconv ↦
    hM_not_cl (hconv (subset_closure hD₁) (subset_closure hD₂)
      (by norm_num) (by norm_num) (by norm_num))
  have hnot_conv_S : ¬ Convex ℝ S := fun hconv ↦
    hM_not_S (hconv hD₁ hD₂ (by norm_num) (by norm_num) (by norm_num))
  refine ⟨S, hS, hnot_conv_S, hnot_conv_cl, fun σ hσ ↦ hnot_conv_cl ?_,
    fun T hT ↦ hnot_conv_cl ?_⟩
  · rw [hσ]; exact (σ : ConvexCone ℝ (PicardReal bl2P3Fan)).convex
  · rw [hT]
    refine convex_iInter fun g ↦ convex_iInter fun _ ↦ ?_
    intro x hx y hy a b ha hb _
    simp only [mem_closedHalfSpace_iff] at hx hy ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith

/-- **Section 7.2 (`\label{blow_up_2_pts}`)**: existence of a non-convex semi-chamber in the ample
cone of `Bl₂(ℙ³)`. -/
theorem exists_isSemiChamber_not_convex_bl2P3Fan :
    ∃ S : Set (PicardReal bl2P3Fan), IsSemiChamber bl2P3Fan S ∧ ¬ Convex ℝ S := by
  obtain ⟨S, hS, hnc, -⟩ := exists_isSemiChamber_closure_not_polyhedralCone_bl2P3Fan
  exact ⟨S, hS, hnc⟩

end Bl2P3NonconvexSemiChamber

end Papers.arxiv_2102_02686
