module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Belabbas Madani, Zohra Bendaoud,
   "Exponential stability of c0-semigroup via Lyapunov inequality in Banach space",
   arXiv:2104.01424, https://arxiv.org/abs/2104.01424. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.RCLike.Basic

/-!
# Conjugate Dual Operators and Hilbert-Space Isomorphism Characterization

This module formalizes Section 2 (`Preliminaries`, Theorem 1) of Belabbas Madani and
Zohra Bendaoud, *Exponential stability of C0-Semigroup via Lyapunov inequality in Banach space*
(`arXiv:2104.01424v1`):

1. **Conjugate dual space and bounded operators `B(X, X^*)`**:
   For a normed space `X` over `𝕜` (`RCLike 𝕜`, covering both `ℝ` and `ℂ`), the conjugate dual
   space `ConjugateDual 𝕜 X := X →SL[starRingEnd 𝕜] 𝕜` consists of bounded conjugate-linear
   functionals on `X`, and `ConjugateDualOp 𝕜 X := X →L[𝕜] ConjugateDual 𝕜 X` is the space of
   bounded `𝕜`-linear operators from `X` into `X^*`.
2. **Symmetry, positivity (`B⁺(X, X^*)`), and strong positivity**:
   `IsSymmetricOp`, `IsPositiveOp`, `positiveOpSet`, and `IsStronglyPositiveOp`, together with
   unfolding lemmas, operator norm estimates, and specializations to `𝕜 = ℝ`.
3. **Hilbert-space isomorphism characterization (Theorem 1)**:
   A Banach space `X` over `𝕜` is topologically `𝕜`-linearly isomorphic to a `𝕜`-Hilbert space if
   and only if there exists a strongly positive operator `P : ConjugateDualOp 𝕜 X` (with or without
   assuming `P` is surjective onto `ConjugateDual 𝕜 X`).

## Main declarations

* `ConjugateDual`, `ConjugateDualOp` — conjugate dual space `X^*` and bounded operators
  `B(X, X^*)`.
* `IsSymmetricOp`, `IsPositiveOp`, `positiveOpSet`, `IsStronglyPositiveOp` — symmetry,
  positivity, positive operator cone `B⁺(X, X^*)`, and strong positivity predicates with `_def`
  and `@[simp, grind =] _iff` lemmas.
* `hilbertPullbackOp`, `hilbertPullbackOp_apply`, `isSymmetricOp_hilbertPullbackOp`,
  `isStronglyPositiveOp_hilbertPullbackOp`, `surjective_hilbertPullbackOp` — pullback of the
  inner product along a topological linear isomorphism onto a Hilbert space.
* `InducedHilbertSpace`, `inducedHilbertEquiv` — Hilbert space induced on a Banach space `X` by
  an arbitrary (not necessarily surjective) strongly positive operator `P : ConjugateDualOp 𝕜 X`.
* `exists_stronglyPositiveOp_iff_isomorphic_hilbert`,
  `exists_surjective_stronglyPositiveOp_iff_isomorphic_hilbert` — Theorem 1 in both
  the general (non-surjective) and surjective formulations.

## Source correspondence

* `MADANI,_EXPONENTIAL_STABILITY_OF_C0-SEMIGROUP_VIA_LYAPUNOV.tex`
  (Section 2, lines 70–81):
  - Lines 72–73 — `ConjugateDual`, `ConjugateDualOp`, `IsSymmetricOp`, `IsPositiveOp`,
    `positiveOpSet`, `IsStronglyPositiveOp`.
  - Theorem 1 (lines 75–78) and non-surjective remark (line 80) —
    `hilbertPullbackOp`, `InducedHilbertSpace`, `inducedHilbertEquiv`,
    `exists_stronglyPositiveOp_iff_isomorphic_hilbert`,
    `exists_surjective_stronglyPositiveOp_iff_isomorphic_hilbert`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

universe u

namespace Papers.arxiv_2104_01424

/-! ### Section 1: Conjugate dual space `X^*` and operators `B(X, X^*)` -/

section Definitions

variable (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The conjugate dual space `X^*` of bounded conjugate-linear (`starRingEnd 𝕜`-semilinear)
functionals on `X`. For `𝕜 = ℝ`, this is definitionally `X →L[ℝ] ℝ`. -/
abbrev ConjugateDual : Type _ :=
  X →SL[starRingEnd 𝕜] 𝕜

/-- The space `B(X, X^*)` of bounded `𝕜`-linear operators from `X` into its conjugate dual
`ConjugateDual 𝕜 X`. -/
abbrev ConjugateDualOp : Type _ :=
  X →L[𝕜] ConjugateDual 𝕜 X

end Definitions

section Predicates

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- An operator `Q : ConjugateDualOp 𝕜 X` is **symmetric** (Hermitian) if
`Q y x = star (Q x y)` for all `x, y : X`. Over `𝕜 = ℝ`, this reduces to `Q y x = Q x y`. -/
def IsSymmetricOp (Q : ConjugateDualOp 𝕜 X) : Prop :=
  ∀ x y : X, Q y x = star (Q x y)

/-- Definitional unfolding of `IsSymmetricOp`. -/
theorem isSymmetricOp_def (Q : ConjugateDualOp 𝕜 X) :
    IsSymmetricOp Q = (∀ x y : X, Q y x = star (Q x y)) := by
  dsimp only [IsSymmetricOp]

/-- Logical unfolding of `IsSymmetricOp`. -/
@[simp, grind =]
theorem isSymmetricOp_iff (Q : ConjugateDualOp 𝕜 X) :
    IsSymmetricOp Q ↔ ∀ x y : X, Q y x = star (Q x y) :=
  Iff.rfl

/-- An operator `Q : ConjugateDualOp 𝕜 X` is **positive** if `Q x x` is real and nonnegative
(`0 ≤ RCLike.re (Q x x)` and `RCLike.im (Q x x) = 0`) for every `x : X`. -/
def IsPositiveOp (Q : ConjugateDualOp 𝕜 X) : Prop :=
  ∀ x : X, 0 ≤ RCLike.re (Q x x) ∧ RCLike.im (Q x x) = 0

/-- Definitional unfolding of `IsPositiveOp`. -/
theorem isPositiveOp_def (Q : ConjugateDualOp 𝕜 X) :
    IsPositiveOp Q = (∀ x : X, 0 ≤ RCLike.re (Q x x) ∧ RCLike.im (Q x x) = 0) := by
  dsimp only [IsPositiveOp]

/-- Logical unfolding of `IsPositiveOp`. -/
@[simp, grind =]
theorem isPositiveOp_iff (Q : ConjugateDualOp 𝕜 X) :
    IsPositiveOp Q ↔ ∀ x : X, 0 ≤ RCLike.re (Q x x) ∧ RCLike.im (Q x x) = 0 :=
  Iff.rfl

/-- The positive operator cone `B⁺(X, X^*)` of all positive bounded operators from `X` to `X^*`. -/
def positiveOpSet : Set (ConjugateDualOp 𝕜 X) :=
  {Q | IsPositiveOp Q}

/-- Membership in `positiveOpSet` is equivalent to `IsPositiveOp`. -/
@[simp, grind =]
theorem mem_positiveOpSet_iff (Q : ConjugateDualOp 𝕜 X) :
    Q ∈ positiveOpSet ↔ IsPositiveOp Q := by
  simp [positiveOpSet]

/-- An operator `Q : ConjugateDualOp 𝕜 X` is **strongly positive** if there exists `θ > 0` such
that `Q x x` is real and `θ * ‖x‖ ^ 2 ≤ RCLike.re (Q x x)` for all `x : X`. -/
def IsStronglyPositiveOp (Q : ConjugateDualOp 𝕜 X) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∀ x : X, θ * ‖x‖ ^ 2 ≤ RCLike.re (Q x x) ∧ RCLike.im (Q x x) = 0

/-- Definitional unfolding of `IsStronglyPositiveOp`. -/
theorem isStronglyPositiveOp_def (Q : ConjugateDualOp 𝕜 X) :
    IsStronglyPositiveOp Q =
      (∃ θ : ℝ, 0 < θ ∧ ∀ x : X, θ * ‖x‖ ^ 2 ≤ RCLike.re (Q x x) ∧ RCLike.im (Q x x) = 0) := by
  dsimp only [IsStronglyPositiveOp]

/-- Logical unfolding of `IsStronglyPositiveOp`. -/
@[simp, grind =]
theorem isStronglyPositiveOp_iff (Q : ConjugateDualOp 𝕜 X) :
    IsStronglyPositiveOp Q ↔
      ∃ θ : ℝ, 0 < θ ∧ ∀ x : X, θ * ‖x‖ ^ 2 ≤ RCLike.re (Q x x) ∧ RCLike.im (Q x x) = 0 :=
  Iff.rfl

/-- Norm bound `‖Q x y‖ ≤ ‖Q‖ * ‖x‖ * ‖y‖` for `Q : ConjugateDualOp 𝕜 X`. -/
theorem norm_conjugateDualOp_apply_le (Q : ConjugateDualOp 𝕜 X) (x y : X) :
    ‖Q x y‖ ≤ ‖Q‖ * ‖x‖ * ‖y‖ := by
  calc ‖Q x y‖
      ≤ ‖Q x‖ * ‖y‖ := (Q x).le_opNorm y
    _ ≤ (‖Q‖ * ‖x‖) * ‖y‖ := mul_le_mul_of_nonneg_right (Q.le_opNorm x) (norm_nonneg y)
    _ = ‖Q‖ * ‖x‖ * ‖y‖ := by ring

/-- Upper bound `RCLike.re (Q x x) ≤ ‖Q‖ * ‖x‖ ^ 2` for `Q : ConjugateDualOp 𝕜 X`. -/
theorem re_conjugateDualOp_self_le (Q : ConjugateDualOp 𝕜 X) (x : X) :
    RCLike.re (Q x x) ≤ ‖Q‖ * ‖x‖ ^ 2 := by
  calc RCLike.re (Q x x)
      ≤ ‖Q x x‖ := RCLike.re_le_norm (Q x x)
    _ ≤ ‖Q‖ * ‖x‖ * ‖x‖ := norm_conjugateDualOp_apply_le Q x x
    _ = ‖Q‖ * ‖x‖ ^ 2 := by ring

/-- Every positive operator satisfies `0 ≤ RCLike.re (Q x x)`. -/
theorem IsPositiveOp.re_nonneg {Q : ConjugateDualOp 𝕜 X} (hQ : IsPositiveOp Q) (x : X) :
    0 ≤ RCLike.re (Q x x) :=
  (hQ x).1

/-- Every positive operator satisfies `RCLike.im (Q x x) = 0`. -/
theorem IsPositiveOp.im_eq_zero {Q : ConjugateDualOp 𝕜 X} (hQ : IsPositiveOp Q) (x : X) :
    RCLike.im (Q x x) = 0 :=
  (hQ x).2

/-- For a positive operator `Q`, `((RCLike.re (Q x x) : ℝ) : 𝕜) = Q x x`. -/
theorem IsPositiveOp.coe_re_eq {Q : ConjugateDualOp 𝕜 X} (hQ : IsPositiveOp Q) (x : X) :
    ((RCLike.re (Q x x) : ℝ) : 𝕜) = Q x x := by
  apply RCLike.ext
  · simp
  · simp [hQ.im_eq_zero x]

/-- Every strongly positive operator is positive. -/
theorem IsStronglyPositiveOp.isPositiveOp {Q : ConjugateDualOp 𝕜 X}
    (hQ : IsStronglyPositiveOp Q) : IsPositiveOp Q := by
  obtain ⟨θ, hθ, hbound⟩ := hQ
  intro x
  refine ⟨?_, (hbound x).2⟩
  exact le_trans (mul_nonneg hθ.le (sq_nonneg _)) (hbound x).1

/-- On a nontrivial normed space, every strongly positive operator has `0 < ‖Q‖`. -/
theorem IsStronglyPositiveOp.opNorm_pos [Nontrivial X] {Q : ConjugateDualOp 𝕜 X}
    (hQ : IsStronglyPositiveOp Q) : 0 < ‖Q‖ := by
  obtain ⟨θ, hθ, hbound⟩ := hQ
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have h1 : θ * ‖x‖ ^ 2 ≤ ‖Q‖ * ‖x‖ ^ 2 :=
    (hbound x).1.trans (re_conjugateDualOp_self_le Q x)
  have h2 : θ ≤ ‖Q‖ := le_of_mul_le_mul_right h1 hx_pos
  exact hθ.trans_le h2

/-- Nonnegative real scalar multiples preserve positivity of `ConjugateDualOp 𝕜 X`. -/
theorem IsPositiveOp.smul_real {Q : ConjugateDualOp 𝕜 X} (hQ : IsPositiveOp Q)
    {c : ℝ} (hc : 0 ≤ c) : IsPositiveOp ((c : 𝕜) • Q) := by
  intro x
  have happly : ((c : 𝕜) • Q) x x = (c : 𝕜) * Q x x := rfl
  rw [happly, RCLike.re_ofReal_mul, RCLike.im_ofReal_mul]
  exact ⟨mul_nonneg hc (hQ x).1, by rw [(hQ x).2, mul_zero]⟩

end Predicates

section RealSimplifications

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Over `ℝ`, symmetry of `Q : X →L[ℝ] (X →L[ℝ] ℝ)` is `∀ x y, Q y x = Q x y`. -/
theorem isSymmetricOp_real_iff (Q : ConjugateDualOp ℝ X) :
    IsSymmetricOp Q ↔ ∀ x y : X, Q y x = Q x y := by
  simp [IsSymmetricOp]

/-- Over `ℝ`, positivity of `Q : X →L[ℝ] (X →L[ℝ] ℝ)` is `∀ x, 0 ≤ Q x x`. -/
theorem isPositiveOp_real_iff (Q : ConjugateDualOp ℝ X) :
    IsPositiveOp Q ↔ ∀ x : X, 0 ≤ Q x x := by
  simp [IsPositiveOp]

/-- Over `ℝ`, strong positivity of `Q : X →L[ℝ] (X →L[ℝ] ℝ)` is
`∃ θ > 0, ∀ x, θ * ‖x‖ ^ 2 ≤ Q x x`. -/
theorem isStronglyPositiveOp_real_iff (Q : ConjugateDualOp ℝ X) :
    IsStronglyPositiveOp Q ↔ ∃ θ : ℝ, 0 < θ ∧ ∀ x : X, θ * ‖x‖ ^ 2 ≤ Q x x := by
  simp [IsStronglyPositiveOp]

end RealSimplifications

/-! ### Section 2: Forward direction of Theorem 1 — pullback from a Hilbert space -/

section HilbertPullback

variable {𝕜 : Type*} [RCLike 𝕜] {X H : Type*}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private def hilbertPullbackFunctional (e : X ≃L[𝕜] H) (x : X) : ConjugateDual 𝕜 X where
  toLinearMap :=
    { toFun := fun y ↦ inner 𝕜 (e y) (e x)
      map_add' := fun y₁ y₂ ↦ by rw [map_add, inner_add_left]
      map_smul' := fun c y ↦ by rw [map_smul, inner_smul_left]; rfl }
  cont := continuous_inner.comp ((e.continuous.comp continuous_id).prodMk continuous_const)

/-- The canonical operator `P ∈ B(X, X^*)` induced by a topological `𝕜`-linear isomorphism
`e : X ≃L[𝕜] H` onto an inner product space `H`, given by `⟨P x, y⟩ = ⟪e y, e x⟫_H`. -/
def hilbertPullbackOp (e : X ≃L[𝕜] H) : ConjugateDualOp 𝕜 X :=
  LinearMap.mkContinuous
    { toFun := hilbertPullbackFunctional e
      map_add' := fun x₁ x₂ ↦ by
        ext y
        change inner 𝕜 (e y) (e (x₁ + x₂)) = inner 𝕜 (e y) (e x₁) + inner 𝕜 (e y) (e x₂)
        rw [map_add, inner_add_right]
      map_smul' := fun c x ↦ by
        ext y
        change inner 𝕜 (e y) (e (c • x)) = c * inner 𝕜 (e y) (e x)
        rw [map_smul, inner_smul_right] }
    (‖(e : X →L[𝕜] H)‖ ^ 2)
    (fun x ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      change ‖inner 𝕜 (e y) (e x)‖ ≤ ‖(e : X →L[𝕜] H)‖ ^ 2 * ‖x‖ * ‖y‖
      calc ‖inner 𝕜 (e y) (e x)‖
          ≤ ‖e y‖ * ‖e x‖ := norm_inner_le_norm (e y) (e x)
        _ ≤ (‖(e : X →L[𝕜] H)‖ * ‖y‖) * (‖(e : X →L[𝕜] H)‖ * ‖x‖) :=
            mul_le_mul ((e : X →L[𝕜] H).le_opNorm y) ((e : X →L[𝕜] H).le_opNorm x)
              (norm_nonneg _) (by positivity)
        _ = ‖(e : X →L[𝕜] H)‖ ^ 2 * ‖x‖ * ‖y‖ := by ring)

/-- Evaluation formula for `hilbertPullbackOp e`. -/
@[simp]
theorem hilbertPullbackOp_apply (e : X ≃L[𝕜] H) (x y : X) :
    hilbertPullbackOp e x y = inner 𝕜 (e y) (e x) := by
  dsimp only [hilbertPullbackOp, LinearMap.mkContinuous_apply, hilbertPullbackFunctional]
  rfl

/-- `hilbertPullbackOp e` is symmetric (Hermitian). -/
theorem isSymmetricOp_hilbertPullbackOp (e : X ≃L[𝕜] H) :
    IsSymmetricOp (hilbertPullbackOp e) := by
  intro x y
  simp only [hilbertPullbackOp_apply]
  rw [RCLike.star_def]
  exact (inner_conj_symm (e x) (e y) :
    starRingEnd 𝕜 (inner 𝕜 (e y) (e x)) = inner 𝕜 (e x) (e y)).symm

/-- `hilbertPullbackOp e` is strongly positive. -/
theorem isStronglyPositiveOp_hilbertPullbackOp (e : X ≃L[𝕜] H) :
    IsStronglyPositiveOp (hilbertPullbackOp e) := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0]
    simp
  · have he_symm_pos : 0 < ‖(e.symm : H →L[𝕜] X)‖ := by
      by_contra hle
      have h0 : ‖(e.symm : H →L[𝕜] X)‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [ContinuousLinearMap.opNorm_zero_iff] at h0
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      have hex : (e.symm : H →L[𝕜] X) (e x) = 0 := by rw [h0]; simp
      rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hex
      exact hx hex
    set θ : ℝ := (‖(e.symm : H →L[𝕜] X)‖ ^ 2)⁻¹
    have hθ : 0 < θ := inv_pos.mpr (sq_pos_of_pos he_symm_pos)
    refine ⟨θ, hθ, fun x ↦ ?_⟩
    have hx_le : ‖x‖ ≤ ‖(e.symm : H →L[𝕜] X)‖ * ‖e x‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
        (e.symm : H →L[𝕜] X).le_opNorm (e x)
    have hsq : ‖x‖ ^ 2 ≤ ‖(e.symm : H →L[𝕜] X)‖ ^ 2 * ‖e x‖ ^ 2 := by
      calc ‖x‖ ^ 2
          ≤ (‖(e.symm : H →L[𝕜] X)‖ * ‖e x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_le 2
        _ = ‖(e.symm : H →L[𝕜] X)‖ ^ 2 * ‖e x‖ ^ 2 := mul_pow _ _ 2
    have hinner : hilbertPullbackOp e x x = ((‖e x‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [hilbertPullbackOp_apply, RCLike.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (e x)
    refine ⟨?_, ?_⟩
    · rw [hinner, RCLike.ofReal_re]
      dsimp only [θ]
      rw [inv_mul_eq_div, div_le_iff₀' (sq_pos_of_pos he_symm_pos)]
      exact hsq
    · rw [hinner, RCLike.ofReal_im]

/-- When `H` is complete (a Hilbert space), `hilbertPullbackOp e` is surjective onto
`ConjugateDual 𝕜 X`. -/
theorem surjective_hilbertPullbackOp [CompleteSpace H] (e : X ≃L[𝕜] H) :
    Function.Surjective (hilbertPullbackOp e) := by
  intro φ
  let ψ : H →L[𝕜] 𝕜 :=
    { toLinearMap :=
        { toFun := fun h ↦ star (φ (e.symm h))
          map_add' := fun h₁ h₂ ↦ by rw [map_add, map_add, star_add]
          map_smul' := fun c h ↦ by
            rw [map_smul, map_smulₛₗ, smul_eq_mul, star_mul, RCLike.star_def,
              starRingEnd_self_apply, RingHom.id_apply, smul_eq_mul, mul_comm] }
      cont := continuous_star.comp (φ.continuous.comp e.symm.continuous) }
  let h₀ : H := (InnerProductSpace.toDual 𝕜 H).symm ψ
  refine ⟨e.symm h₀, ?_⟩
  ext y
  have hinner : inner 𝕜 h₀ (e y) = ψ (e y) := by
    have h1 := (InnerProductSpace.toDual 𝕜 H).apply_symm_apply ψ
    exact DFunLike.congr_fun h1 (e y)
  simp only [hilbertPullbackOp_apply, ContinuousLinearEquiv.apply_symm_apply]
  calc inner 𝕜 (e y) h₀
      = star (inner 𝕜 h₀ (e y)) := by
        rw [RCLike.star_def]
        exact (inner_conj_symm (e y) h₀ :
          starRingEnd 𝕜 (inner 𝕜 h₀ (e y)) = inner 𝕜 (e y) h₀).symm
    _ = star (ψ (e y)) := by rw [hinner]
    _ = star (star (φ (e.symm (e y)))) := rfl
    _ = φ y := by simp

end HilbertPullback

/-! ### Section 3: Converse of Theorem 1 — Hilbert space induced by `P` -/

section InducedHilbert

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Wrapper equipping `X` with the Hilbert space inner product induced by a strongly positive
operator `P : ConjugateDualOp 𝕜 X`. -/
@[ext]
structure InducedHilbertSpace (_P : ConjugateDualOp 𝕜 X) (_hP : IsStronglyPositiveOp _P) where
  /-- Underlying vector in `X`. -/
  toX : X

namespace InducedHilbertSpace

variable (P : ConjugateDualOp 𝕜 X) (hP : IsStronglyPositiveOp P)

/-- Additive commutative group structure inherited from `X` on `InducedHilbertSpace P hP`. -/
local instance instRawAddCommGroup : AddCommGroup (InducedHilbertSpace P hP) where
  add x y := ⟨x.toX + y.toX⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toX⟩
  sub x y := ⟨x.toX - y.toX⟩
  nsmul n x := ⟨n • x.toX⟩
  zsmul n x := ⟨n • x.toX⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.toX
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.toX
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _

/-- `𝕜`-module structure inherited from `X` on `InducedHilbertSpace P hP`. -/
local instance instRawModule : Module 𝕜 (InducedHilbertSpace P hP) where
  smul c x := ⟨c • x.toX⟩
  one_smul x := by ext; exact one_smul _ _
  mul_smul c₁ c₂ x := by ext; exact mul_smul _ _ _
  smul_zero c := by ext; exact smul_zero _
  smul_add c x y := by ext; exact smul_add _ _ _
  add_smul c₁ c₂ x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

/-- Symmetrized sesquilinear pairing `((2 : ℝ)⁻¹ : 𝕜) * (P y x + star (P x y))` on `X`. -/
def symmPairing (x y : X) : 𝕜 :=
  ((2 : ℝ)⁻¹ : 𝕜) * (P y x + star (P x y))

private lemma symmPairing_self_eq_coe_re (x : X) :
    symmPairing P x x = ((RCLike.re (P x x) : ℝ) : 𝕜) := by
  dsimp only [symmPairing]
  apply RCLike.ext
  · have hre : RCLike.re (((2 : ℝ)⁻¹ : 𝕜) * (P x x + star (P x x))) =
        (2 : ℝ)⁻¹ * RCLike.re (P x x + star (P x x)) := by
      simpa only [RCLike.ofReal_inv, RCLike.ofReal_ofNat] using
        RCLike.re_ofReal_mul (2 : ℝ)⁻¹ (P x x + star (P x x))
    rw [hre, map_add, RCLike.star_def, RCLike.conj_re, RCLike.ofReal_re]
    ring
  · have him : RCLike.im (((2 : ℝ)⁻¹ : 𝕜) * (P x x + star (P x x))) =
        (2 : ℝ)⁻¹ * RCLike.im (P x x + star (P x x)) := by
      simpa only [RCLike.ofReal_inv, RCLike.ofReal_ofNat] using
        RCLike.im_ofReal_mul (2 : ℝ)⁻¹ (P x x + star (P x x))
    rw [him, map_add, RCLike.star_def, RCLike.conj_im, RCLike.ofReal_im]
    ring

/-- Pre-inner-product core on `InducedHilbertSpace P hP` induced by `symmPairing P`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core 𝕜 (InducedHilbertSpace P hP) where
  inner x y := symmPairing P x.toX y.toX
  conj_inner_symm x y := by
    simp [symmPairing, add_comm]
  re_inner_nonneg x := by
    rw [symmPairing_self_eq_coe_re, RCLike.ofReal_re]
    exact hP.isPositiveOp.re_nonneg x.toX
  definite x hx := by
    rw [symmPairing_self_eq_coe_re] at hx
    obtain ⟨θ, hθ, hbound⟩ := hP
    have hre : RCLike.re (P x.toX x.toX) = 0 := by
      have := congrArg RCLike.re hx
      simpa only [RCLike.ofReal_re, map_zero] using this
    have hle : θ * ‖x.toX‖ ^ 2 ≤ 0 := by linarith [(hbound x.toX).1]
    have hnorm0 : ‖x.toX‖ = 0 := by
      by_contra hne
      have hpos : 0 < θ * ‖x.toX‖ ^ 2 := mul_pos hθ (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _)
        (Ne.symm hne)))
      linarith
    ext
    exact norm_eq_zero.mp hnorm0
  add_left x y z := by
    dsimp only [symmPairing]
    have hadd : (x + y).toX = x.toX + y.toX := rfl
    have hlin : (P z.toX) (x.toX + y.toX) = (P z.toX) x.toX + (P z.toX) y.toX :=
      map_add (P z.toX) x.toX y.toX
    have hop : P (x.toX + y.toX) z.toX = P x.toX z.toX + P y.toX z.toX := by
      rw [map_add]
      rfl
    rw [hadd, hlin, hop, star_add]
    ring
  smul_left x y r := by
    dsimp only [symmPairing]
    have hsmul : (r • x).toX = r • x.toX := rfl
    have h1 : (P y.toX) (r • x.toX) = starRingEnd 𝕜 r * (P y.toX) x.toX := by
      rw [map_smulₛₗ (P y.toX) r x.toX, smul_eq_mul]
    have h2 : P (r • x.toX) y.toX = r * P x.toX y.toX := by
      rw [map_smul]
      rfl
    rw [hsmul, h1, h2, star_mul, RCLike.star_def]
    ring

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (InducedHilbertSpace P hP) :=
  (innerCore P hP).toNormedAddCommGroup

noncomputable instance instInnerProductSpace : InnerProductSpace 𝕜 (InducedHilbertSpace P hP) :=
  InnerProductSpace.ofCore (innerCore P hP).toCore

private lemma toX_sub (x y : InducedHilbertSpace P hP) : (x - y).toX = x.toX - y.toX := rfl

private lemma norm_sq_eq (x : InducedHilbertSpace P hP) :
    ‖x‖ ^ 2 = RCLike.re (P x.toX x.toX) := by
  have h1 : ‖x‖ ^ 2 = RCLike.re (inner 𝕜 x x) :=
    (inner_self_eq_norm_sq (𝕜 := 𝕜) x).symm
  rw [h1]
  change RCLike.re (symmPairing P x.toX x.toX) = RCLike.re (P x.toX x.toX)
  rw [symmPairing_self_eq_coe_re, RCLike.ofReal_re]

private lemma norm_le_sqrt_opNorm_mul (x : InducedHilbertSpace P hP) :
    ‖x‖ ≤ Real.sqrt ‖P‖ * ‖x.toX‖ := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt ‖P‖ * ‖x.toX‖) ^ 2 := by
    rw [norm_sq_eq, mul_pow, Real.sq_sqrt (norm_nonneg P)]
    exact re_conjugateDualOp_self_le P x.toX
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma exists_coercivity_norm_le :
    ∃ θ : ℝ, 0 < θ ∧ ∀ x : InducedHilbertSpace P hP, Real.sqrt θ * ‖x.toX‖ ≤ ‖x‖ := by
  refine ⟨hP.choose, hP.choose_spec.1, fun x ↦ ?_⟩
  have hsq : (Real.sqrt hP.choose * ‖x.toX‖) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq, mul_pow, Real.sq_sqrt hP.choose_spec.1.le]
    exact (hP.choose_spec.2 x.toX).1
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- The linear isomorphism identifying `X` with `InducedHilbertSpace P hP`. -/
def linearEquiv : X ≃ₗ[𝕜] InducedHilbertSpace P hP where
  toFun x := ⟨x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := x.toX
  left_inv _ := rfl
  right_inv _ := rfl

/-- The topological `𝕜`-linear isomorphism `X ≃L[𝕜] InducedHilbertSpace P hP`. -/
noncomputable def continuousLinearEquiv : X ≃L[𝕜] InducedHilbertSpace P hP :=
  { linearEquiv P hP with
    continuous_toFun := by
      refine AddMonoidHomClass.continuous_of_bound (linearEquiv P hP).toLinearMap
        (Real.sqrt ‖P‖) fun x ↦ ?_
      exact norm_le_sqrt_opNorm_mul P hP ⟨x⟩
    continuous_invFun := by
      obtain ⟨θ, hθ, hlower⟩ := exists_coercivity_norm_le P hP
      refine AddMonoidHomClass.continuous_of_bound (linearEquiv P hP).symm.toLinearMap
        ((Real.sqrt θ)⁻¹) fun x ↦ ?_
      have h := hlower x
      rw [inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr hθ)]
      exact h }

instance instCompleteSpace [CompleteSpace X] : CompleteSpace (InducedHilbertSpace P hP) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨θ, hθ, hlower⟩ := exists_coercivity_norm_le P hP
  have hθ_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have huX : CauchySeq (fun n ↦ (u n).toX) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (Real.sqrt θ * ε) (mul_pos hθ_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : ‖u m - u n‖ < Real.sqrt θ * ε := by
      simpa only [dist_eq_norm] using hN m hm n hn
    have hlow : Real.sqrt θ * ‖(u m).toX - (u n).toX‖ ≤ ‖u m - u n‖ := by
      simpa only [toX_sub] using hlower (u m - u n)
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hlow hdist) hθ_pos.le
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete huX
  refine ⟨⟨x⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  rcases eq_or_ne (Real.sqrt ‖P‖) 0 with hP0 | hP_ne
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hle : ‖u n - ⟨x⟩‖ ≤ 0 := by
      simpa only [hP0, zero_mul] using norm_le_sqrt_opNorm_mul P hP (u n - ⟨x⟩)
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hle hε
  · have hP_pos : 0 < Real.sqrt ‖P‖ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hP_ne)
    obtain ⟨N, hN⟩ := hx (ε / Real.sqrt ‖P‖) (div_pos hε hP_pos)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist : ‖(u n).toX - x‖ < ε / Real.sqrt ‖P‖ := by
      simpa only [dist_eq_norm] using hN n hn
    rw [dist_eq_norm]
    have hbound : ‖u n - ⟨x⟩‖ ≤ Real.sqrt ‖P‖ * ‖(u n).toX - x‖ := by
      simpa only [toX_sub] using norm_le_sqrt_opNorm_mul P hP (u n - ⟨x⟩)
    calc ‖u n - ⟨x⟩‖
        ≤ Real.sqrt ‖P‖ * ‖(u n).toX - x‖ := hbound
      _ < Real.sqrt ‖P‖ * (ε / Real.sqrt ‖P‖) := mul_lt_mul_of_pos_left hdist hP_pos
      _ = ε := mul_div_cancel₀ ε hP_pos.ne'

end InducedHilbertSpace

/-- Canonical topological `𝕜`-linear isomorphism from a Banach space `X` onto the Hilbert space
induced by a strongly positive operator `P : ConjugateDualOp 𝕜 X`. -/
def inducedHilbertEquiv (P : ConjugateDualOp 𝕜 X) (hP : IsStronglyPositiveOp P) :
    X ≃L[𝕜] InducedHilbertSpace P hP :=
  InducedHilbertSpace.continuousLinearEquiv P hP

/-- Evaluation of `inducedHilbertEquiv P hP` on `x : X`. -/
@[simp]
theorem inducedHilbertEquiv_apply_toX (P : ConjugateDualOp 𝕜 X) (hP : IsStronglyPositiveOp P)
    (x : X) :
    (inducedHilbertEquiv P hP x).toX = x := by
  dsimp only [inducedHilbertEquiv, InducedHilbertSpace.continuousLinearEquiv,
    InducedHilbertSpace.linearEquiv]
  rfl

/-- Evaluation of `(inducedHilbertEquiv P hP).symm` on `x : InducedHilbertSpace P hP`. -/
@[simp]
theorem inducedHilbertEquiv_symm_apply (P : ConjugateDualOp 𝕜 X) (hP : IsStronglyPositiveOp P)
    (x : InducedHilbertSpace P hP) :
    (inducedHilbertEquiv P hP).symm x = x.toX := by
  dsimp only [inducedHilbertEquiv, InducedHilbertSpace.continuousLinearEquiv,
    InducedHilbertSpace.linearEquiv]
  rfl

/-! ### Section 4: Theorem 1 — equivalence with Hilbert-space isomorphism -/

/-- **Theorem 1 (general version without surjectivity)**: a `𝕜`-Banach space `X`
admits a strongly positive bounded operator `P : B(X, X^*)` (not assumed surjective) if and only
if `X` is topologically `𝕜`-linearly isomorphic to a `𝕜`-Hilbert space. -/
theorem exists_stronglyPositiveOp_iff_isomorphic_hilbert [CompleteSpace X] :
    (∃ P : ConjugateDualOp 𝕜 X, IsStronglyPositiveOp P) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H), Nonempty (X ≃L[𝕜] H) := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨InducedHilbertSpace P hP, inferInstance, inferInstance, inferInstance,
      ⟨inducedHilbertEquiv P hP⟩⟩
  · rintro ⟨H, _, _, _, ⟨e⟩⟩
    exact ⟨hilbertPullbackOp e, isStronglyPositiveOp_hilbertPullbackOp e⟩

/-- **Theorem 1 (surjective version)**: a `𝕜`-Banach space `X` admits a surjective
strongly positive bounded operator `P : B(X, X^*)` if and only if `X` is topologically
`𝕜`-linearly isomorphic to a `𝕜`-Hilbert space. -/
theorem exists_surjective_stronglyPositiveOp_iff_isomorphic_hilbert [CompleteSpace X] :
    (∃ P : ConjugateDualOp 𝕜 X, Function.Surjective P ∧ IsStronglyPositiveOp P) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
        (_ : CompleteSpace H), Nonempty (X ≃L[𝕜] H) := by
  constructor
  · rintro ⟨P, -, hP⟩
    exact ⟨InducedHilbertSpace P hP, inferInstance, inferInstance, inferInstance,
      ⟨inducedHilbertEquiv P hP⟩⟩
  · rintro ⟨H, _, _, _, ⟨e⟩⟩
    exact ⟨hilbertPullbackOp e, surjective_hilbertPullbackOp e,
      isStronglyPositiveOp_hilbertPullbackOp e⟩

end InducedHilbert

end Papers.arxiv_2104_01424

end
