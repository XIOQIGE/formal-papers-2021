module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pantea Haghighatkhah, Wouter Meulemans,
   Bettina Speckman, Jérôme Urhausen, Kevin Verbeek, "Obstructing Classification via
   Projection", arXiv:2105.09047, https://arxiv.org/abs/2105.09047. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Connected.Basic
public import CslibFrontier.MachineLearning.LossMinimization.Hinge

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-!
# Core Definitions for "Obstructing Classification via Projection"

This module defines the geometric, classification, generalized-separability, and overlap-function
notions from Pantea Haghighatkhah, Wouter Meulemans, Bettina Speckmann, Jérôme Urhausen, and
Kevin Verbeek, *Obstructing Classification via Projection* (`arXiv:2105.09047`).

## Main definitions

- `projAlong`, `projAlongLM`, `projAlongFamily`, `projAlongFamilyLM`: orthogonal projection of
  points in `EuclideanSpace ℝ (Fin d)` along one unit vector or an orthonormal family.
- `LinearlySeparableIn`, `StrictlyLinearlySeparableIn`, `LinearlySeparable`,
  `StrictlyLinearlySeparable`: weak and strict linear separability in a subspace or ambient space.
- `posSet`, `negSet`, `labelOf`, `UsesAllLabels`, `Hyperplane`, `IsSeparationPreserving`,
  `IsMultiSeparationPreserving`, `IsSeparabilityPreserving`, `IsWeaklySeparabilityPreserving`:
  binary-labeled point sets and separation- and separability-preserving projections.
- `IsOrderedBCSeparable`, `IsBCSeparable`, `IsOneInftySeparable`, `SepPred`, `IsWellBehaved`,
  `HasHellyBound`, `HasHellyProperty`: generalized `(b, c)`-separability and Helly-type predicates.
- `labelSign`, `intervalOverlap`, `svmLoss`, `svmOverlap`, `IsProjectionable`,
  `IsProjectionMonotone`, `insepValue`, `HasTwoMountainPassLocalMax`,
  `HasSingleLocalMinUpToSign`: overlap functions and local-optima notions from Appendix B.
-/

public section

namespace Papers.arxiv_2105_09047

open Set

section Projections

variable {d : ℕ}

/-- Orthogonal projection of a point `x` in `ℝ^d` along a vector `w`:
`projAlong w x = x - ⟪w, x⟫ • w`. When `‖w‖ = 1`, this is the orthogonal projection onto
`(ℝ ∙ w)ᗮ`. -/
noncomputable def projAlong (w x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - inner ℝ w x • w

/-- Explicit formula for `projAlong w x`. -/
theorem projAlong_eq (w x : EuclideanSpace ℝ (Fin d)) :
    projAlong w x = x - inner ℝ w x • w := by
  rfl

/-- Orthogonal projection along `w` bundled as an `ℝ`-linear map. -/
noncomputable def projAlongLM (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := projAlong w
  map_add' x y := by
    simp only [projAlong, inner_add_right, add_smul]
    abel
  map_smul' c x := by
    simp only [projAlong, inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]

@[simp]
theorem projAlongLM_apply (w x : EuclideanSpace ℝ (Fin d)) :
    projAlongLM w x = projAlong w x := by
  rfl

/-- `projAlong w` is continuous in `x`. -/
@[fun_prop]
theorem continuous_projAlong (w : EuclideanSpace ℝ (Fin d)) :
    Continuous (projAlong w) := by
  unfold projAlong
  fun_prop

/-- `projAlong` is jointly continuous in `(w, x)`. -/
@[fun_prop]
theorem continuous_projAlong_uncurry :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      projAlong p.1 p.2) := by
  unfold projAlong
  fun_prop

/-- When `‖w‖ = 1`, `projAlong w x` is orthogonal to `w`. -/
theorem inner_projAlong_self {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ w (projAlong w x) = 0 := by
  simp only [projAlong, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw,
    one_pow, mul_one, sub_self]

/-- When `‖w‖ = 1`, `projAlong w x` lies in `(ℝ ∙ w)ᗮ`. -/
theorem projAlong_mem_orth {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    projAlong w x ∈ (ℝ ∙ w)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact inner_projAlong_self hw x

/-- If `v` is orthogonal to `w`, then `⟪v, projAlong w x⟫ = ⟪v, x⟫`. -/
theorem inner_projAlong_of_inner_eq_zero {w v : EuclideanSpace ℝ (Fin d)}
    (hvw : inner ℝ v w = 0) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v (projAlong w x) = inner ℝ v x := by
  simp only [projAlong, inner_sub_right, inner_smul_right, hvw, mul_zero, sub_zero]

/-- If `x` is orthogonal to `w`, then `projAlong w x = x`. -/
theorem projAlong_eq_self_of_inner_eq_zero {w x : EuclideanSpace ℝ (Fin d)}
    (hxw : inner ℝ w x = 0) :
    projAlong w x = x := by
  simp only [projAlong, hxw, zero_smul, sub_zero]

/-- When `‖w‖ = 1`, `projAlong w` is idempotent. -/
theorem projAlong_idem {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    projAlong w (projAlong w x) = projAlong w x :=
  projAlong_eq_self_of_inner_eq_zero (inner_projAlong_self hw x)

/-- When `‖w‖ = 1`, `projAlong w` kills `w`. -/
theorem projAlong_self {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    projAlong w w = 0 := by
  simp only [projAlong, real_inner_self_eq_norm_sq, hw, one_pow, one_smul, sub_self]

/-- Negating `w` leaves `projAlong w` unchanged. -/
@[simp]
theorem projAlong_neg (w x : EuclideanSpace ℝ (Fin d)) :
    projAlong (-w) x = projAlong w x := by
  simp only [projAlong, inner_neg_left, neg_smul, smul_neg, neg_neg]

/-- When `‖w‖ = 1`, `‖projAlong w x‖ ^ 2 = ‖x‖ ^ 2 - ⟪w, x⟫ ^ 2`. -/
theorem norm_projAlong_sq {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖projAlong w x‖ ^ 2 = ‖x‖ ^ 2 - (inner ℝ w x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, projAlong, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw, one_pow, real_inner_comm x w]
  simp only [conj_trivial]
  ring

/-- When `‖w‖ = 1`, `‖projAlong w x‖ ≤ ‖x‖`. -/
theorem norm_projAlong_le {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖projAlong w x‖ ≤ ‖x‖ := by
  have hle : ‖projAlong w x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_projAlong_sq hw x]
    nlinarith [sq_nonneg (inner ℝ w x)]
  nlinarith [norm_nonneg (projAlong w x), norm_nonneg x]

/-- When `‖w‖ = 1`, `projAlong w` is self-adjoint with respect to `inner ℝ`. -/
theorem inner_projAlong_left (w x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (projAlong w x) y = inner ℝ x (projAlong w y) := by
  simp only [projAlong, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_comm x w]
  ring

/-- When `‖w‖ = 1`, `projAlong w x = projAlong w y` iff `x - y` is a scalar multiple of `w`. -/
theorem projAlong_eq_iff {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    (x y : EuclideanSpace ℝ (Fin d)) :
    projAlong w x = projAlong w y ↔ ∃ t : ℝ, x - y = t • w := by
  constructor
  · intro h
    refine ⟨inner ℝ w x - inner ℝ w y, ?_⟩
    have h1 : x - inner ℝ w x • w = y - inner ℝ w y • w := h
    rw [sub_smul]
    calc x - y = (x - inner ℝ w x • w) - (y - inner ℝ w y • w) +
          (inner ℝ w x • w - inner ℝ w y • w) := by abel
      _ = inner ℝ w x • w - inner ℝ w y • w := by rw [h1, sub_self, zero_add]
  · rintro ⟨t, ht⟩
    have hx : x = y + t • w := by rw [← ht]; abel
    rw [hx]
    change projAlongLM w (y + t • w) = projAlongLM w y
    rw [map_add, map_smul, projAlongLM_apply, projAlongLM_apply, projAlong_self hw,
      smul_zero, add_zero]

/-- Orthogonal projection of `x` along a finite family of vectors `w : Fin r → ℝ^d`:
`projAlongFamily w x = x - ∑ j, ⟪w j, x⟫ • w j`. When `Orthonormal ℝ w`, this is the orthogonal
projection onto `(Submodule.span ℝ (Set.range w))ᗮ`. -/
noncomputable def projAlongFamily {r : ℕ} (w : Fin r → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - ∑ j : Fin r, inner ℝ (w j) x • w j

/-- Explicit formula for `projAlongFamily w x`. -/
theorem projAlongFamily_eq {r : ℕ} (w : Fin r → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    projAlongFamily w x = x - ∑ j : Fin r, inner ℝ (w j) x • w j := by
  rfl

/-- `projAlongFamily w` bundled as an `ℝ`-linear map. -/
noncomputable def projAlongFamilyLM {r : ℕ} (w : Fin r → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := projAlongFamily w
  map_add' x y := by
    simp only [projAlongFamily, inner_add_right, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [projAlongFamily, inner_smul_right, RingHom.id_apply, smul_sub, Finset.smul_sum,
      smul_smul]

@[simp]
theorem projAlongFamilyLM_apply {r : ℕ} (w : Fin r → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    projAlongFamilyLM w x = projAlongFamily w x := by
  rfl

/-- Projecting along the empty family is the identity. -/
@[simp]
theorem projAlongFamily_zero (w : Fin 0 → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    projAlongFamily w x = x := by
  simp [projAlongFamily]

/-- Projecting along an orthonormal family of length `r + 1` equals projecting along the first `r`
vectors followed by projecting along the last vector. -/
theorem projAlongFamily_succ {r : ℕ} {w : Fin (r + 1) → EuclideanSpace ℝ (Fin d)}
    (hw : Orthonormal ℝ w) (x : EuclideanSpace ℝ (Fin d)) :
    projAlongFamily w x =
      projAlong (w (Fin.last r)) (projAlongFamily (fun j : Fin r ↦ w j.castSucc) x) := by
  have horth : ∀ j : Fin r, inner ℝ (w (Fin.last r)) (w j.castSucc) = 0 := fun j ↦
    hw.2 (Fin.castSucc_ne_last j).symm
  simp only [projAlong, projAlongFamily, Fin.sum_univ_castSucc, inner_sub_right, inner_sum,
    inner_smul_right, horth, mul_zero, Finset.sum_const_zero, sub_zero]
  abel

/-- For an orthonormal family `w`, `projAlongFamily w x` is orthogonal to every `w j`. -/
theorem inner_projAlongFamily_eq_zero {r : ℕ} {w : Fin r → EuclideanSpace ℝ (Fin d)}
    (hw : Orthonormal ℝ w) (j : Fin r) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (w j) (projAlongFamily w x) = 0 := by
  simp only [projAlongFamily, inner_sub_right, inner_sum, inner_smul_right]
  have hsum :
      ∑ i : Fin r, inner ℝ (w i) x * inner ℝ (w j) (w i) = inner ℝ (w j) x := by
    rw [Finset.sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq, hw.1 j, one_pow, mul_one]
    · intro i _ hij
      rw [hw.2 (Ne.symm hij), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [hsum, sub_self]

/-- For an orthonormal family `w`, `projAlongFamily w` equals the orthogonal projection
`Submodule.starProjection` onto `(Submodule.span ℝ (Set.range w))ᗮ`. -/
theorem projAlongFamily_eq_starProjection {r : ℕ} {w : Fin r → EuclideanSpace ℝ (Fin d)}
    (hw : Orthonormal ℝ w) (x : EuclideanSpace ℝ (Fin d)) :
    projAlongFamily w x = (Submodule.span ℝ (Set.range w))ᗮ.starProjection x := by
  have hmem : projAlongFamily w x ∈ (Submodule.span ℝ (Set.range w))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨j, rfl⟩
      exact inner_projAlongFamily_eq_zero hw j x
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [inner_smul_left, ha, mul_zero]
  have hdiff : x - projAlongFamily w x ∈ Submodule.span ℝ (Set.range w) := by
    have hsub : x - projAlongFamily w x = ∑ j : Fin r, inner ℝ (w j) x • w j := by
      simp [projAlongFamily]
    rw [hsub]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨j, rfl⟩
  have hker :
      (Submodule.span ℝ (Set.range w))ᗮ.starProjection (x - projAlongFamily w x) = 0 := by
    have hmem' : x - projAlongFamily w x ∈ (Submodule.span ℝ (Set.range w))ᗮᗮ :=
      Submodule.le_orthogonal_orthogonal _ hdiff
    rw [← Submodule.ker_starProjection] at hmem'
    exact hmem'
  rw [map_sub, sub_eq_zero] at hker
  rw [hker, Submodule.starProjection_eq_self_iff.mpr hmem]

/-- If `v` is orthogonal to every `w j`, then `⟪v, projAlongFamily w x⟫ = ⟪v, x⟫`. -/
theorem inner_projAlongFamily_of_orthogonal {r : ℕ} {w : Fin r → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ j, inner ℝ v (w j) = 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ v (projAlongFamily w x) = inner ℝ v x := by
  simp only [projAlongFamily, inner_sub_right, inner_sum, inner_smul_right, hv, mul_zero,
    Finset.sum_const_zero, sub_zero]

end Projections

section LinearSeparability

variable {d : ℕ}

/-- Two point sets `P, Q ⊆ ℝ^d` are (weakly) linearly separable inside a linear subspace `U` if
there exist a unit vector `v ∈ U` and `c : ℝ` with `⟪v, p⟫ ≤ c` for all `p ∈ P` and
`c ≤ ⟪v, q⟫` for all `q ∈ Q`. -/
def LinearlySeparableIn (U : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (P Q : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (v : EuclideanSpace ℝ (Fin d)) (c : ℝ),
    v ∈ U ∧ ‖v‖ = 1 ∧ (∀ p ∈ P, inner ℝ v p ≤ c) ∧ (∀ q ∈ Q, c ≤ inner ℝ v q)

/-- Characterization of `LinearlySeparableIn`. -/
theorem linearlySeparableIn_iff {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {P Q : Set (EuclideanSpace ℝ (Fin d))} :
    LinearlySeparableIn U P Q ↔
      ∃ (v : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        v ∈ U ∧ ‖v‖ = 1 ∧ (∀ p ∈ P, inner ℝ v p ≤ c) ∧ (∀ q ∈ Q, c ≤ inner ℝ v q) :=
  Iff.rfl

/-- Two point sets `P, Q ⊆ ℝ^d` are strictly linearly separable inside a linear subspace `U` if
there exist a unit vector `v ∈ U` and `c : ℝ` with `⟪v, p⟫ < c` for all `p ∈ P` and
`c < ⟪v, q⟫` for all `q ∈ Q`. -/
def StrictlyLinearlySeparableIn (U : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (P Q : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (v : EuclideanSpace ℝ (Fin d)) (c : ℝ),
    v ∈ U ∧ ‖v‖ = 1 ∧ (∀ p ∈ P, inner ℝ v p < c) ∧ (∀ q ∈ Q, c < inner ℝ v q)

/-- Characterization of `StrictlyLinearlySeparableIn`. -/
theorem strictlyLinearlySeparableIn_iff {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {P Q : Set (EuclideanSpace ℝ (Fin d))} :
    StrictlyLinearlySeparableIn U P Q ↔
      ∃ (v : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        v ∈ U ∧ ‖v‖ = 1 ∧ (∀ p ∈ P, inner ℝ v p < c) ∧ (∀ q ∈ Q, c < inner ℝ v q) :=
  Iff.rfl

/-- Weak linear separability in `ℝ^d`. -/
def LinearlySeparable (P Q : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  LinearlySeparableIn ⊤ P Q

/-- Characterization of `LinearlySeparable`. -/
theorem linearlySeparable_iff {P Q : Set (EuclideanSpace ℝ (Fin d))} :
    LinearlySeparable P Q ↔
      ∃ (v : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        ‖v‖ = 1 ∧ (∀ p ∈ P, inner ℝ v p ≤ c) ∧ (∀ q ∈ Q, c ≤ inner ℝ v q) := by
  constructor
  · rintro ⟨v, c, -, hv, hP, hQ⟩
    exact ⟨v, c, hv, hP, hQ⟩
  · rintro ⟨v, c, hv, hP, hQ⟩
    exact ⟨v, c, Submodule.mem_top, hv, hP, hQ⟩

/-- Strict linear separability in `ℝ^d`. -/
def StrictlyLinearlySeparable (P Q : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  StrictlyLinearlySeparableIn ⊤ P Q

/-- Characterization of `StrictlyLinearlySeparable`. -/
theorem strictlyLinearlySeparable_iff {P Q : Set (EuclideanSpace ℝ (Fin d))} :
    StrictlyLinearlySeparable P Q ↔
      ∃ (v : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        ‖v‖ = 1 ∧ (∀ p ∈ P, inner ℝ v p < c) ∧ (∀ q ∈ Q, c < inner ℝ v q) := by
  constructor
  · rintro ⟨v, c, -, hv, hP, hQ⟩
    exact ⟨v, c, hv, hP, hQ⟩
  · rintro ⟨v, c, hv, hP, hQ⟩
    exact ⟨v, c, Submodule.mem_top, hv, hP, hQ⟩

/-- Strict linear separability implies weak linear separability. -/
theorem StrictlyLinearlySeparableIn.linearlySeparableIn
    {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {P Q : Set (EuclideanSpace ℝ (Fin d))}
    (h : StrictlyLinearlySeparableIn U P Q) : LinearlySeparableIn U P Q := by
  obtain ⟨v, c, hvU, hv1, hP, hQ⟩ := h
  exact ⟨v, c, hvU, hv1, fun p hp ↦ (hP p hp).le, fun q hq ↦ (hQ q hq).le⟩

/-- Strict linear separability implies weak linear separability in `ℝ^d`. -/
theorem StrictlyLinearlySeparable.linearlySeparable {P Q : Set (EuclideanSpace ℝ (Fin d))}
    (h : StrictlyLinearlySeparable P Q) : LinearlySeparable P Q :=
  StrictlyLinearlySeparableIn.linearlySeparableIn h

/-- Symmetry of weak linear separability. -/
theorem LinearlySeparableIn.symm {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {P Q : Set (EuclideanSpace ℝ (Fin d))} (h : LinearlySeparableIn U P Q) :
    LinearlySeparableIn U Q P := by
  obtain ⟨v, c, hvU, hv1, hP, hQ⟩ := h
  refine ⟨-v, -c, U.neg_mem hvU, by simpa using hv1, ?_, ?_⟩
  · intro q hq
    rw [inner_neg_left]
    linarith [hQ q hq]
  · intro p hp
    rw [inner_neg_left]
    linarith [hP p hp]

/-- Symmetry of strict linear separability. -/
theorem StrictlyLinearlySeparableIn.symm {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {P Q : Set (EuclideanSpace ℝ (Fin d))} (h : StrictlyLinearlySeparableIn U P Q) :
    StrictlyLinearlySeparableIn U Q P := by
  obtain ⟨v, c, hvU, hv1, hP, hQ⟩ := h
  refine ⟨-v, -c, U.neg_mem hvU, by simpa using hv1, ?_, ?_⟩
  · intro q hq
    rw [inner_neg_left]
    linarith [hQ q hq]
  · intro p hp
    rw [inner_neg_left]
    linarith [hP p hp]

/-- Monotonicity of weak linear separability under taking subsets. -/
theorem LinearlySeparableIn.mono {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {P P' Q Q' : Set (EuclideanSpace ℝ (Fin d))}
    (hP' : P' ⊆ P) (hQ' : Q' ⊆ Q) (h : LinearlySeparableIn U P Q) :
    LinearlySeparableIn U P' Q' := by
  obtain ⟨v, c, hvU, hv1, hP, hQ⟩ := h
  exact ⟨v, c, hvU, hv1, fun p hp ↦ hP p (hP' hp), fun q hq ↦ hQ q (hQ' hq)⟩

/-- Monotonicity of strict linear separability under taking subsets. -/
theorem StrictlyLinearlySeparableIn.mono {U : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {P P' Q Q' : Set (EuclideanSpace ℝ (Fin d))}
    (hP' : P' ⊆ P) (hQ' : Q' ⊆ Q) (h : StrictlyLinearlySeparableIn U P Q) :
    StrictlyLinearlySeparableIn U P' Q' := by
  obtain ⟨v, c, hvU, hv1, hP, hQ⟩ := h
  exact ⟨v, c, hvU, hv1, fun p hp ↦ hP p (hP' hp), fun q hq ↦ hQ q (hQ' hq)⟩

/-- A separating hyperplane in `ℝ^d`, represented by a unit normal vector and an offset. -/
@[ext]
structure Hyperplane (d : ℕ) where
  /-- Unit normal vector of the hyperplane. -/
  normal : EuclideanSpace ℝ (Fin d)
  /-- Threshold offset `c` of the hyperplane `{x | ⟪normal, x⟫ = c}`. -/
  offset : ℝ
  /-- Unit-norm condition `‖normal‖ = 1`. -/
  norm_eq_one : ‖normal‖ = 1

/-- A hyperplane weakly separates `P` from `Q` if `⟪normal, p⟫ ≤ offset ≤ ⟪normal, q⟫`. -/
def Hyperplane.Separates (H : Hyperplane d)
    (P Q : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ p ∈ P, inner ℝ H.normal p ≤ H.offset) ∧ (∀ q ∈ Q, H.offset ≤ inner ℝ H.normal q)

/-- A hyperplane strictly separates `P` from `Q` if `⟪normal, p⟫ < offset < ⟪normal, q⟫`. -/
def Hyperplane.StrictlySeparates (H : Hyperplane d)
    (P Q : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ p ∈ P, inner ℝ H.normal p < H.offset) ∧ (∀ q ∈ Q, H.offset < inner ℝ H.normal q)

/-- Characterization of `Hyperplane.Separates`. -/
theorem Hyperplane.separates_iff {H : Hyperplane d} {P Q : Set (EuclideanSpace ℝ (Fin d))} :
    H.Separates P Q ↔
      (∀ p ∈ P, inner ℝ H.normal p ≤ H.offset) ∧ (∀ q ∈ Q, H.offset ≤ inner ℝ H.normal q) :=
  Iff.rfl

/-- Characterization of `Hyperplane.StrictlySeparates`. -/
theorem Hyperplane.strictlySeparates_iff {H : Hyperplane d}
    {P Q : Set (EuclideanSpace ℝ (Fin d))} :
    H.StrictlySeparates P Q ↔
      (∀ p ∈ P, inner ℝ H.normal p < H.offset) ∧ (∀ q ∈ Q, H.offset < inner ℝ H.normal q) :=
  Iff.rfl

/-- Points of `P` with property `a` equal to `true` (`+1`). -/
def posSet (P : Set (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d) → Bool) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {p ∈ P | a p = true}

/-- Points of `P` with property `a` equal to `false` (`-1`). -/
def negSet (P : Set (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d) → Bool) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {p ∈ P | a p = false}

@[simp]
theorem mem_posSet {P : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d) → Bool}
    {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ posSet P a ↔ p ∈ P ∧ a p = true := by
  rfl

@[simp]
theorem mem_negSet {P : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d) → Bool}
    {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ negSet P a ↔ p ∈ P ∧ a p = false := by
  rfl

/-- The `k`-bit binary label tuple of a point `p` under properties `a_1, ..., a_k`. -/
def labelOf {k : ℕ} (a : Fin k → EuclideanSpace ℝ (Fin d) → Bool)
    (p : EuclideanSpace ℝ (Fin d)) : Fin k → Bool :=
  fun i ↦ a i p

@[simp]
theorem labelOf_apply {k : ℕ} (a : Fin k → EuclideanSpace ℝ (Fin d) → Bool)
    (p : EuclideanSpace ℝ (Fin d)) (i : Fin k) :
    labelOf a p i = a i p := by
  rfl

/-- A point set `P` uses all `2^k` labels under properties `a`. -/
def UsesAllLabels {k : ℕ} (P : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin k → EuclideanSpace ℝ (Fin d) → Bool) : Prop :=
  SurjOn (labelOf a) P univ

/-- Characterization of `UsesAllLabels`. -/
theorem usesAllLabels_iff {k : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {a : Fin k → EuclideanSpace ℝ (Fin d) → Bool} :
    UsesAllLabels P a ↔ ∀ σ : Fin k → Bool, ∃ p ∈ P, labelOf a p = σ := by
  constructor
  · intro h σ
    obtain ⟨p, hp, hEq⟩ := h (mem_univ σ)
    exact ⟨p, hp, hEq⟩
  · intro h σ _
    obtain ⟨p, hp, hEq⟩ := h σ
    exact ⟨p, hp, hEq⟩

/-- A unit vector `w` is separation-preserving with respect to fixed separating hyperplanes
`H i` (`i ≠ 0`) if `w` is orthogonal to each normal `(H i).normal` (`i ≠ 0`). -/
def IsSeparationPreserving {k : ℕ} (H : Fin k → Hyperplane d)
    (w : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖w‖ = 1 ∧ ∀ i : Fin k, i.1 ≠ 0 → inner ℝ (H i).normal w = 0

/-- Characterization of `IsSeparationPreserving`. -/
theorem isSeparationPreserving_iff {k : ℕ} {H : Fin k → Hyperplane d}
    {w : EuclideanSpace ℝ (Fin d)} :
    IsSeparationPreserving H w ↔ ‖w‖ = 1 ∧ ∀ i : Fin k, i.1 ≠ 0 → inner ℝ (H i).normal w = 0 :=
  Iff.rfl

/-- An orthonormal family `w : Fin r → ℝ^d` is separation-preserving with respect to `H` if every
`w j` is orthogonal to each `(H i).normal` (`i ≠ 0`). -/
def IsMultiSeparationPreserving {k r : ℕ} (H : Fin k → Hyperplane d)
    (w : Fin r → EuclideanSpace ℝ (Fin d)) : Prop :=
  Orthonormal ℝ w ∧ ∀ j : Fin r, ∀ i : Fin k, i.1 ≠ 0 → inner ℝ (H i).normal (w j) = 0

/-- Characterization of `IsMultiSeparationPreserving`. -/
theorem isMultiSeparationPreserving_iff {k r : ℕ} {H : Fin k → Hyperplane d}
    {w : Fin r → EuclideanSpace ℝ (Fin d)} :
    IsMultiSeparationPreserving H w ↔
      Orthonormal ℝ w ∧ ∀ j : Fin r, ∀ i : Fin k, i.1 ≠ 0 → inner ℝ (H i).normal (w j) = 0 :=
  Iff.rfl

/-- A unit vector `w` is (strictly) separability-preserving for properties `a_2, ..., a_k` on `P`
if each property `a_i` (`i ≠ 0`) remains strictly linearly separable in `(ℝ ∙ w)ᗮ` after
projection along `w`. -/
def IsSeparabilityPreserving {k : ℕ} (P : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin k → EuclideanSpace ℝ (Fin d) → Bool) (w : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖w‖ = 1 ∧ ∀ i : Fin k, i.1 ≠ 0 →
    StrictlyLinearlySeparableIn (ℝ ∙ w)ᗮ
      (projAlong w '' negSet P (a i)) (projAlong w '' posSet P (a i))

/-- Characterization of `IsSeparabilityPreserving`. -/
theorem isSeparabilityPreserving_iff {k : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {a : Fin k → EuclideanSpace ℝ (Fin d) → Bool} {w : EuclideanSpace ℝ (Fin d)} :
    IsSeparabilityPreserving P a w ↔
      ‖w‖ = 1 ∧ ∀ i : Fin k, i.1 ≠ 0 →
        StrictlyLinearlySeparableIn (ℝ ∙ w)ᗮ
          (projAlong w '' negSet P (a i)) (projAlong w '' posSet P (a i)) :=
  Iff.rfl

/-- A unit vector `w` is weakly separability-preserving for properties `a_2, ..., a_k` on `P`
if each property `a_i` (`i ≠ 0`) remains linearly separable in `(ℝ ∙ w)ᗮ` after projection along
`w`. This defines the closed feasible domain used in Appendix B (`thm:two_local_optima`). -/
def IsWeaklySeparabilityPreserving {k : ℕ} (P : Set (EuclideanSpace ℝ (Fin d)))
    (a : Fin k → EuclideanSpace ℝ (Fin d) → Bool) (w : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖w‖ = 1 ∧ ∀ i : Fin k, i.1 ≠ 0 →
    LinearlySeparableIn (ℝ ∙ w)ᗮ
      (projAlong w '' negSet P (a i)) (projAlong w '' posSet P (a i))

/-- Characterization of `IsWeaklySeparabilityPreserving`. -/
theorem isWeaklySeparabilityPreserving_iff {k : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {a : Fin k → EuclideanSpace ℝ (Fin d) → Bool} {w : EuclideanSpace ℝ (Fin d)} :
    IsWeaklySeparabilityPreserving P a w ↔
      ‖w‖ = 1 ∧ ∀ i : Fin k, i.1 ≠ 0 →
        LinearlySeparableIn (ℝ ∙ w)ᗮ
          (projAlong w '' negSet P (a i)) (projAlong w '' posSet P (a i)) :=
  Iff.rfl

/-- If `w` is separation-preserving for `H`, then every `H i` (`i ≠ 0`) still strictly separates
the projected `a_i`-classes in `(ℝ ∙ w)ᗮ`. -/
theorem IsSeparationPreserving.preserves_strict {k : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {a : Fin k → EuclideanSpace ℝ (Fin d) → Bool} {H : Fin k → Hyperplane d}
    (hH : ∀ i : Fin k, i.1 ≠ 0 → (H i).StrictlySeparates (negSet P (a i)) (posSet P (a i)))
    {w : EuclideanSpace ℝ (Fin d)} (hw : IsSeparationPreserving H w) :
    IsSeparabilityPreserving P a w := by
  refine ⟨hw.1, fun i hi ↦ ?_⟩
  refine ⟨(H i).normal, (H i).offset, ?_, (H i).norm_eq_one, ?_, ?_⟩
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact hw.2 i hi
  · rintro _ ⟨p, hp, rfl⟩
    rw [inner_projAlong_of_inner_eq_zero (hw.2 i hi)]
    exact (hH i hi).1 p hp
  · rintro _ ⟨q, hq, rfl⟩
    rw [inner_projAlong_of_inner_eq_zero (hw.2 i hi)]
    exact (hH i hi).2 q hq

end LinearSeparability

section GeneralizedSeparability

/-- Ordered `(b, c)`-separability: `P` is covered by `b` convex sets `S_1, ..., S_b` and `Q` is
covered by `c` convex sets `T_1, ..., T_c` whose unions are disjoint. -/
def IsOrderedBCSeparable {d : ℕ} (b c : ℕ)
    (P Q : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (S : Fin b → Set (EuclideanSpace ℝ (Fin d))) (T : Fin c → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, Convex ℝ (S i)) ∧ (∀ j, Convex ℝ (T j)) ∧
      (P ⊆ ⋃ i, S i) ∧ (Q ⊆ ⋃ j, T j) ∧ Disjoint (⋃ i, S i) (⋃ j, T j)

/-- Characterization of `IsOrderedBCSeparable`. -/
theorem isOrderedBCSeparable_iff {d b c : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin d))} :
    IsOrderedBCSeparable b c P Q ↔
      ∃ (S : Fin b → Set (EuclideanSpace ℝ (Fin d))) (T : Fin c → Set (EuclideanSpace ℝ (Fin d))),
        (∀ i, Convex ℝ (S i)) ∧ (∀ j, Convex ℝ (T j)) ∧
          (P ⊆ ⋃ i, S i) ∧ (Q ⊆ ⋃ j, T j) ∧ Disjoint (⋃ i, S i) (⋃ j, T j) :=
  Iff.rfl

/-- Symmetric `(b, c)`-separability (Section 3): either `P` is covered by `b` convex sets and `Q`
by `c` convex sets with disjoint unions, or vice versa. -/
def IsBCSeparable {d : ℕ} (b c : ℕ)
    (P Q : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOrderedBCSeparable b c P Q ∨ IsOrderedBCSeparable c b P Q

/-- Characterization of `IsBCSeparable`. -/
theorem isBCSeparable_iff {d b c : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin d))} :
    IsBCSeparable b c P Q ↔ IsOrderedBCSeparable b c P Q ∨ IsOrderedBCSeparable c b P Q :=
  Iff.rfl

/-- `(1, ∞)`-separability (Section 3): `CH(P) ∩ Q = ∅` or `P ∩ CH(Q) = ∅`. -/
def IsOneInftySeparable {d : ℕ} (P Q : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Disjoint (convexHull ℝ P) Q ∨ Disjoint P (convexHull ℝ Q)

/-- Characterization of `IsOneInftySeparable`. -/
theorem isOneInftySeparable_iff {d : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin d))} :
    IsOneInftySeparable P Q ↔ Disjoint (convexHull ℝ P) Q ∨ Disjoint P (convexHull ℝ Q) :=
  Iff.rfl

/-- Symmetry of `(b, c)`-separability. -/
theorem IsBCSeparable.symm {d b c : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsBCSeparable b c P Q) : IsBCSeparable b c Q P := by
  rcases h with ⟨S, T, hS, hT, hP, hQ, hdisj⟩ | ⟨S, T, hS, hT, hP, hQ, hdisj⟩
  · exact Or.inr ⟨T, S, hT, hS, hQ, hP, hdisj.symm⟩
  · exact Or.inl ⟨T, S, hT, hS, hQ, hP, hdisj.symm⟩

/-- Symmetry of `(1, ∞)`-separability. -/
theorem IsOneInftySeparable.symm {d : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsOneInftySeparable P Q) : IsOneInftySeparable Q P :=
  h.elim (fun h1 ↦ Or.inr h1.symm) (fun h2 ↦ Or.inl h2.symm)

/-- A dimension-independent separation predicate on pairs of point sets in `ℝ^d`. -/
abbrev SepPred : Type :=
  ∀ {d : ℕ}, Set (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) → Prop

/-- A separation predicate `F` is well-behaved (Section 3, Conditions 1–3, with Condition 3
clarified to injective affine maps so that `(b, c)`-separability itself satisfies it). -/
structure IsWellBehaved (F : SepPred) : Prop where
  /-- Condition 1: single unit-vector projection preserves non-separability. -/
  proj_preserved :
    ∀ {d : ℕ} (P Q : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
      ‖w‖ = 1 → ¬ F P Q → ¬ F (projAlong w '' P) (projAlong w '' Q)
  /-- Condition 2: separability is hereditary under subsets. -/
  mono :
    ∀ {d : ℕ} {P P' Q Q' : Set (EuclideanSpace ℝ (Fin d))},
      P' ⊆ P → Q' ⊆ Q → F P Q → F P' Q'
  /-- Condition 3: separability is invariant under injective affine maps across dimensions. -/
  affine_invariant :
    ∀ {d₁ d₂ : ℕ} (A : EuclideanSpace ℝ (Fin d₁) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d₂)),
      Function.Injective A →
        ∀ (P Q : Set (EuclideanSpace ℝ (Fin d₁))), F P Q ↔ F (A '' P) (A '' Q)

/-- A separation predicate `F` has Helly number bounded by `m` in dimension `d` if every
non-separable finite pair `(P, Q)` admits non-separable subsets `P' ⊆ P, Q' ⊆ Q` with
`|P'| + |Q'| ≤ m`. -/
def HasHellyBound (F : SepPred) (d m : ℕ) : Prop :=
  ∀ (P Q : Finset (EuclideanSpace ℝ (Fin d))),
    ¬ F (P : Set (EuclideanSpace ℝ (Fin d))) (Q : Set (EuclideanSpace ℝ (Fin d))) →
      ∃ (P' Q' : Finset (EuclideanSpace ℝ (Fin d))),
        P' ⊆ P ∧ Q' ⊆ Q ∧
          ¬ F (P' : Set (EuclideanSpace ℝ (Fin d))) (Q' : Set (EuclideanSpace ℝ (Fin d))) ∧
          P'.card + Q'.card ≤ m

/-- Characterization of `HasHellyBound`. -/
theorem hasHellyBound_iff {F : SepPred} {d m : ℕ} :
    HasHellyBound F d m ↔
      ∀ (P Q : Finset (EuclideanSpace ℝ (Fin d))),
        ¬ F (P : Set (EuclideanSpace ℝ (Fin d))) (Q : Set (EuclideanSpace ℝ (Fin d))) →
          ∃ (P' Q' : Finset (EuclideanSpace ℝ (Fin d))),
            P' ⊆ P ∧ Q' ⊆ Q ∧
              ¬ F (P' : Set (EuclideanSpace ℝ (Fin d))) (Q' : Set (EuclideanSpace ℝ (Fin d))) ∧
              P'.card + Q'.card ≤ m :=
  Iff.rfl

/-- `F` has the Helly-type property in dimension `d` if it admits a finite Helly bound `m`. -/
def HasHellyProperty (F : SepPred) (d : ℕ) : Prop :=
  ∃ m : ℕ, HasHellyBound F d m

/-- Characterization of `HasHellyProperty`. -/
theorem hasHellyProperty_iff {F : SepPred} {d : ℕ} :
    HasHellyProperty F d ↔ ∃ m : ℕ, HasHellyBound F d m :=
  Iff.rfl

/-- Iterated Condition 1: projecting along an orthonormal family preserves non-separability. -/
theorem IsWellBehaved.projAlongFamily_preserved {F : SepPred} (hF : IsWellBehaved F)
    {d r : ℕ} {w : Fin r → EuclideanSpace ℝ (Fin d)} (hw : Orthonormal ℝ w)
    {P Q : Set (EuclideanSpace ℝ (Fin d))} (hPQ : ¬ F P Q) :
    ¬ F (projAlongFamily w '' P) (projAlongFamily w '' Q) := by
  induction r with
  | zero =>
    have hP : projAlongFamily w '' P = P := by
      ext x; simp [projAlongFamily_zero]
    have hQ : projAlongFamily w '' Q = Q := by
      ext x; simp [projAlongFamily_zero]
    rwa [hP, hQ]
  | succ r ih =>
    let w' : Fin r → EuclideanSpace ℝ (Fin d) := fun j ↦ w j.castSucc
    have hw' : Orthonormal ℝ w' := hw.comp Fin.castSucc (Fin.castSucc_injective r)
    have hprev : ¬ F (projAlongFamily w' '' P) (projAlongFamily w' '' Q) := ih hw'
    have hstep := hF.proj_preserved _ _ (w (Fin.last r)) (hw.1 (Fin.last r)) hprev
    have hP : projAlong (w (Fin.last r)) '' (projAlongFamily w' '' P) =
        projAlongFamily w '' P := by
      rw [← Set.image_comp]
      congr 1
      funext x
      exact (projAlongFamily_succ hw x).symm
    have hQ : projAlong (w (Fin.last r)) '' (projAlongFamily w' '' Q) =
        projAlongFamily w '' Q := by
      rw [← Set.image_comp]
      congr 1
      funext x
      exact (projAlongFamily_succ hw x).symm
    rwa [hP, hQ] at hstep

end GeneralizedSeparability

section OverlapFunctions

/-- Map a Boolean label (`true` / `false`) to its real sign (`+1` / `-1`). -/
def labelSign (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
theorem labelSign_true : labelSign true = 1 := by
  rfl

@[simp]
theorem labelSign_false : labelSign false = -1 := by
  rfl

/-- The interval overlap `g_int(P, v) = |I_- ∩ I_+|` (Appendix B) along vector `v`, where
`I_- = CH({⟪v, p_i⟫ | a i = false})` and `I_+ = CH({⟪v, p_i⟫ | a i = true})`. -/
noncomputable def intervalOverlap {n d : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin d))
    (a : Fin n → Bool) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if (∃ i, a i = false) ∧ (∃ i, a i = true) then
    let sNeg : Set ℝ := (fun i ↦ inner ℝ v (p i)) '' {i : Fin n | a i = false}
    let sPos : Set ℝ := (fun i ↦ inner ℝ v (p i)) '' {i : Fin n | a i = true}
    max 0 (min (sSup sNeg) (sSup sPos) - max (sInf sNeg) (sInf sPos))
  else
    0

/-- Formula for `intervalOverlap`. -/
theorem intervalOverlap_eq {n d : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin d))
    (a : Fin n → Bool) (v : EuclideanSpace ℝ (Fin d)) :
    intervalOverlap p a v =
      if (∃ i, a i = false) ∧ (∃ i, a i = true) then
        let sNeg : Set ℝ := (fun i ↦ inner ℝ v (p i)) '' {i : Fin n | a i = false}
        let sPos : Set ℝ := (fun i ↦ inner ℝ v (p i)) '' {i : Fin n | a i = true}
        max 0 (min (sSup sNeg) (sSup sPos) - max (sInf sNeg) (sInf sPos))
      else
        0 := by
  rfl

/-- Soft-margin SVM loss with regularization `lam`, linear predictor `v`, and bias `b`
(Appendix B): `lam * ‖v‖^2 + (1 / n) * ∑ i, max 0 (1 - a_1(p_i) * (⟪v, p_i⟫ - b))`. -/
noncomputable def svmLoss {n d : ℕ} (lam : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin d))
    (a : Fin n → Bool) (v : EuclideanSpace ℝ (Fin d)) (b : ℝ) : ℝ :=
  lam * ‖v‖ ^ 2 +
    (1 / (n : ℝ)) * ∑ i : Fin n, max 0 (1 - labelSign (a i) * (inner ℝ v (p i) - b))

/-- Formula for `svmLoss`. -/
theorem svmLoss_eq {n d : ℕ} (lam : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin d))
    (a : Fin n → Bool) (v : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    svmLoss lam p a v b =
      lam * ‖v‖ ^ 2 +
        (1 / (n : ℝ)) * ∑ i : Fin n, max 0 (1 - labelSign (a i) * (inner ℝ v (p i) - b)) := by
  rfl

/-- At zero bias `b = 0`, each hinge term in `svmLoss` matches `Cslib.MachineLearning.hingeLoss`. -/
theorem svmLoss_zero_bias_eq_hingeLoss {n d : ℕ} (lam : ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin n → Bool)
    (v : EuclideanSpace ℝ (Fin d)) :
    svmLoss lam p a v 0 =
      lam * ‖v‖ ^ 2 +
        (1 / (n : ℝ)) * ∑ i : Fin n, Cslib.MachineLearning.hingeLoss v (p i) (labelSign (a i)) := by
  simp only [svmLoss, sub_zero, Cslib.MachineLearning.hingeLoss_def]

/-- Soft-margin SVM overlap `g_svm(P, v) = inf_{b ∈ ℝ} svmLoss lam p a v b` (Appendix B). -/
noncomputable def svmOverlap {n d : ℕ} (lam : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin d))
    (a : Fin n → Bool) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (range (svmLoss lam p a v))

/-- Formula for `svmOverlap`. -/
theorem svmOverlap_eq {n d : ℕ} (lam : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin d))
    (a : Fin n → Bool) (v : EuclideanSpace ℝ (Fin d)) :
    svmOverlap lam p a v = sInf (range (svmLoss lam p a v)) := by
  rfl

/-- An overlap function `g(P, v)` is projectionable (Appendix B) if it factors through the tuple
of dot products `i ↦ ⟪v, p_i⟫` and `v`. -/
def IsProjectionable {n d : ℕ}
    (g : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ h : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
    ∀ p v, g p v = h (fun i ↦ inner ℝ v (p i)) v

/-- Characterization of `IsProjectionable`. -/
theorem isProjectionable_iff {n d : ℕ}
    {g : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsProjectionable g ↔
      ∃ h : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
        ∀ p v, g p v = h (fun i ↦ inner ℝ v (p i)) v :=
  Iff.rfl

/-- A projectionable overlap function `g(P, v) = h(v · P, v)` is projection-monotone if
orthogonally projecting its second argument `v` along any unit vector `w` does not increase `h`.
This is the sharp condition ensuring `inf_{v ∈ ℝ^d} g(π_w(P), v) = inf_{v ⊥ w} g(P, v)`. -/
def IsProjectionMonotone {n d : ℕ}
    (g : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ h : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ p v, g p v = h (fun i ↦ inner ℝ v (p i)) v) ∧
      ∀ s v w, ‖w‖ = 1 → h s (projAlong w v) ≤ h s v

/-- Characterization of `IsProjectionMonotone`. -/
theorem isProjectionMonotone_iff {n d : ℕ}
    {g : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsProjectionMonotone g ↔
      ∃ h : (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ p v, g p v = h (fun i ↦ inner ℝ v (p i)) v) ∧
          ∀ s v w, ‖w‖ = 1 → h s (projAlong w v) ≤ h s v :=
  Iff.rfl

/-- The inseparability objective `f(w) = inf_{v ∈ V, v ⊥ w} g(v)` for a fixed point set `P`. -/
noncomputable def insepValue {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (g '' {v ∈ V | inner ℝ v w = 0})

/-- Formula for `insepValue`. -/
theorem insepValue_eq {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)) :
    insepValue g V w = sInf (g '' {v ∈ V | inner ℝ v w = 0}) := by
  rfl

/-- `f` has two distinct mountain-pass-separated local maxima on a domain `D ⊆ S^{d-1}` (up to
sign `w ∼ -w`), matching the proof of Theorem `thm:one_local_max`. -/
def HasTwoMountainPassLocalMax {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ w₁ ∈ D, ∃ w₂ ∈ D, w₁ ≠ w₂ ∧ w₁ ≠ -w₂ ∧
    ∀ γ : Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d),
      Continuous γ → (∀ t, γ t ∈ D) →
        γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = w₁ →
          (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = w₂ ∨
            γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = -w₂) →
            ∃ t, f (γ t) < min (f w₁) (f w₂)

/-- Characterization of `HasTwoMountainPassLocalMax`. -/
theorem hasTwoMountainPassLocalMax_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} :
    HasTwoMountainPassLocalMax f D ↔
      ∃ w₁ ∈ D, ∃ w₂ ∈ D, w₁ ≠ w₂ ∧ w₁ ≠ -w₂ ∧
        ∀ γ : Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d),
          Continuous γ → (∀ t, γ t ∈ D) →
            γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = w₁ →
              (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = w₂ ∨
                γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = -w₂) →
                ∃ t, f (γ t) < min (f w₁) (f w₂) :=
  Iff.rfl

/-- `g` has at most one local minimum on `V` (up to sign `v ∼ -v`) in the sublevel-set
connectedness sense used in the proof of Theorem `thm:one_local_max`: every strict sublevel set
`{v ∈ V | g v < c}` has at most one connected component up to negation. -/
def HasSingleLocalMinUpToSign {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ c : ℝ, ∀ v₁ ∈ {v ∈ V | g v < c}, ∀ v₂ ∈ {v ∈ V | g v < c},
    connectedComponentIn {v ∈ V | g v < c} v₁ = connectedComponentIn {v ∈ V | g v < c} v₂ ∨
      connectedComponentIn {v ∈ V | g v < c} v₁ = connectedComponentIn {v ∈ V | g v < c} (-v₂)

/-- Characterization of `HasSingleLocalMinUpToSign`. -/
theorem hasSingleLocalMinUpToSign_iff {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : Set (EuclideanSpace ℝ (Fin d))} :
    HasSingleLocalMinUpToSign g V ↔
      ∀ c : ℝ, ∀ v₁ ∈ {v ∈ V | g v < c}, ∀ v₂ ∈ {v ∈ V | g v < c},
        connectedComponentIn {v ∈ V | g v < c} v₁ = connectedComponentIn {v ∈ V | g v < c} v₂ ∨
          connectedComponentIn {v ∈ V | g v < c} v₁ =
            connectedComponentIn {v ∈ V | g v < c} (-v₂) :=
  Iff.rfl

end OverlapFunctions

end Papers.arxiv_2105_09047

end
