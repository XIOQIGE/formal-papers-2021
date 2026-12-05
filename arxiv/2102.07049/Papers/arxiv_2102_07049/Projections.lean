module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luther Rinehart, "Eigenstates of C*-Algebras", arXiv:2102.07049,
https://arxiv.org/abs/2102.07049. Original paper copyright (c) 2021 Luther Rinehart, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Projection
public import Papers.arxiv_2102_07049.Basic

import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Eigenstates of Projection Operators

This module formalizes the characterization of eigenstates of self-adjoint projections in a
unital complex $C^*$-algebra `A` via the Lüders projection map `E ↦ pE` defined by
`pE x = E (p * x * p) / E p`:

* `Papers.arxiv_2102_07049.projState`: the projected functional `x ↦ E (p * x * p) / E p`.
* `Papers.arxiv_2102_07049.projState_mem_stateSpace`: when `p` is a star projection, `E` is a
  state, and `E p ≠ 0`, `projState p E` is a state of `A` (and an eigenstate of `p` with
  eigenvalue `1`).
* `Papers.arxiv_2102_07049.isEigenstate_one_iff_apply_eq_one`: a state `E` is an eigenstate of
  a star projection `p` with eigenvalue `1` if and only if `E p = 1`.
* `Papers.arxiv_2102_07049.projState_eq_self_tfae`: for any state `E`, the three conditions
  `projState p E = E`, `IsEigenstate E p 1`, and `E p = 1` are equivalent.

## Main declarations

* `Papers.arxiv_2102_07049.projState`, `Papers.arxiv_2102_07049.projState_def`,
  `Papers.arxiv_2102_07049.projState_apply`
* `Papers.arxiv_2102_07049.projState_mem_stateSpace`
* `Papers.arxiv_2102_07049.projState_isEigenstate_one`
* `Papers.arxiv_2102_07049.isEigenstate_one_iff_apply_eq_one`
* `Papers.arxiv_2102_07049.projState_eq_self_tfae`,
  `Papers.arxiv_2102_07049.projState_eq_self_iff_isEigenstate`,
  `Papers.arxiv_2102_07049.projState_eq_self_iff_apply_eq_one`

## Source correspondence

All references are to `main.tex` (`arXiv:2102.07049`):
* Theorem 8 (lines 93–111): `Papers.arxiv_2102_07049.projState`,
  `Papers.arxiv_2102_07049.projState_mem_stateSpace`,
  `Papers.arxiv_2102_07049.projState_isEigenstate_one`,
  `Papers.arxiv_2102_07049.isEigenstate_one_iff_apply_eq_one`,
  `Papers.arxiv_2102_07049.projState_eq_self_tfae`.

## Formalization Notes

Theorem 8 (`main.tex` lines 93–103) assumes an arbitrary state `E` and star projection `p` and
defines `pE(x) = E(p x p) / E(p)` as a state (and in the proof of `(1) ⇒ (2)` asserts `pE` is
an eigenstate of `p` with eigenvalue `1`). When `E p = 0`, `E(p x p) / E(p)` has zero
denominator and `projState p E` is not a state. Adding `E p ≠ 0` in
`Papers.arxiv_2102_07049.projState_mem_stateSpace` and
`Papers.arxiv_2102_07049.projState_isEigenstate_one` ensures `projState p E` is a state and
an eigenstate of `p` with eigenvalue `1`, whereas
`Papers.arxiv_2102_07049.projState_eq_self_tfae` holds for every state `E`.
-/

public section

namespace Papers.arxiv_2102_07049

open scoped ComplexOrder CStarAlgebra

section Projections

variable {A : Type*} [CStarAlgebra A]

/-- The projected functional `x ↦ E (p * x * p) / E p` associated with `p : A` and
`E : WeakDual ℂ A`. When `p` is a star projection, `E ∈ TauCeti.stateSpace A`, and `E p ≠ 0`,
this defines the projected state `pE`. -/
noncomputable def projState (p : A) (E : WeakDual ℂ A) : WeakDual ℂ A :=
  ((E p)⁻¹ : ℂ) •
    StrongDual.toWeakDual
      ((WeakDual.toStrongDual E).comp (ContinuousLinearMap.mulLeftRight ℂ A p p))

/-- Definitional equation for `Papers.arxiv_2102_07049.projState`. -/
theorem projState_def (p : A) (E : WeakDual ℂ A) (x : A) :
    projState p E x = E (p * x * p) / E p := by
  change (E p)⁻¹ * E (p * x * p) = E (p * x * p) / E p
  rw [div_eq_inv_mul]

/-- Evaluation formula for `Papers.arxiv_2102_07049.projState`. -/
@[simp, grind =]
theorem projState_apply (p : A) (E : WeakDual ℂ A) (x : A) :
    projState p E x = E (p * x * p) / E p :=
  projState_def p E x

variable [PartialOrder A] [StarOrderedRing A]

private lemma map_star_of_mem_stateSpace {E : WeakDual ℂ A} (hE : E ∈ TauCeti.stateSpace A)
    (a : A) : E (star a) = star (E a) := by
  let ω : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ (WeakDual.toStrongDual E).toLinearMap
    fun _ ha ↦ TauCeti.map_nonneg_of_mem_stateSpace hE ha
  exact map_star ω a

/-- If `p : A` is a star projection, `E` is a state, and `E p ≠ 0`, then `projState p E` is a
state of `A`. -/
theorem projState_mem_stateSpace {p : A} (hp : IsStarProjection p)
    {E : WeakDual ℂ A} (hE : E ∈ TauCeti.stateSpace A) (hEp : E p ≠ 0) :
    projState p E ∈ TauCeti.stateSpace A := by
  have hEp_nn : 0 ≤ E p := TauCeti.map_nonneg_of_mem_stateSpace hE hp.nonneg
  have hEp_re_pos : 0 < (E p).re := by
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hEp_nn
    refine hre.lt_of_ne' fun h0 ↦ hEp ?_
    exact Complex.ext h0 him.symm
  have hEp_im : (E p).im = 0 := (Complex.nonneg_iff.mp hEp_nn).2.symm
  refine TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun a ha ↦ ?_, ?_⟩
  · rw [projState_apply]
    have hpxp_nn : 0 ≤ p * a * p := hp.isSelfAdjoint.conjugate_nonneg ha
    have hE_pxp_nn : 0 ≤ E (p * a * p) := TauCeti.map_nonneg_of_mem_stateSpace hE hpxp_nn
    obtain ⟨h_re, h_im⟩ := Complex.nonneg_iff.mp hE_pxp_nn
    have hEq1 : E (p * a * p) = ((E (p * a * p)).re : ℂ) := Complex.ext rfl h_im.symm
    have hEq2 : E p = ((E p).re : ℂ) := Complex.ext rfl hEp_im
    rw [hEq1, hEq2, ← Complex.ofReal_div]
    exact Complex.zero_le_real.mpr (div_nonneg h_re hEp_re_pos.le)
  · rw [projState_apply, mul_one, hp.isIdempotentElem.eq, div_self hEp]

/-- For a star projection `p`, a state `E` with `E p ≠ 0` projects to an eigenstate
`projState p E` of `p` with eigenvalue `1`. -/
theorem projState_isEigenstate_one {p : A} (hp : IsStarProjection p)
    {E : WeakDual ℂ A} (hE : E ∈ TauCeti.stateSpace A) (hEp : E p ≠ 0) :
    IsEigenstate (projState p E) p 1 := by
  refine isEigenstate_iff.mpr ⟨projState_mem_stateSpace hp hE hEp, fun y ↦ ?_⟩
  rw [projState_apply, projState_apply, one_mul, mul_assoc p (y * p) p,
    show y * p * p = y * (p * p) by rw [mul_assoc], hp.isIdempotentElem.eq, ← mul_assoc p y p]

/-- A state `E` on `A` is an eigenstate of a star projection `p` with eigenvalue `1` if and only
if `E p = 1`. -/
theorem isEigenstate_one_iff_apply_eq_one {p : A} (hp : IsStarProjection p)
    {E : WeakDual ℂ A} (hE : E ∈ TauCeti.stateSpace A) :
    IsEigenstate E p 1 ↔ E p = 1 := by
  constructor
  · intro h
    exact h.apply_self
  · intro hEp1
    rw [isEigenstate_iff_map_star_mul_self_eq_zero hE]
    have hid : star (p - algebraMap ℂ A 1) * (p - algebraMap ℂ A 1) = 1 - p := by
      rw [map_one, star_sub, star_one, hp.isSelfAdjoint.star_eq]
      calc
        (p - 1) * (p - 1) = p * p - p - p + 1 := by noncomm_ring
        _ = p - p - p + 1 := by rw [hp.isIdempotentElem.eq]
        _ = 1 - p := by abel
    rw [hid, map_sub, TauCeti.map_one_of_mem_stateSpace hE, hEp1, sub_self]

/-- Characterization of eigenstates of a star projection `p`: for any state `E`,
the following are equivalent:
1. `projState p E = E`
2. `E` is an eigenstate of `p` with eigenvalue `1`
3. `E p = 1` -/
theorem projState_eq_self_tfae {p : A} (hp : IsStarProjection p)
    {E : WeakDual ℂ A} (hE : E ∈ TauCeti.stateSpace A) :
    List.TFAE [projState p E = E, IsEigenstate E p 1, E p = 1] := by
  tfae_have 1 → 2 := fun h ↦ by
    have hEp : E p ≠ 0 := by
      intro hEp0
      have h1 : E 1 = 0 := by
        calc
          E 1 = projState p E 1 := by rw [h]
          _ = E (p * 1 * p) / E p := projState_apply p E 1
          _ = 0 := by rw [hEp0, div_zero]
      exact one_ne_zero ((TauCeti.map_one_of_mem_stateSpace hE).symm.trans h1)
    rw [← h]
    exact projState_isEigenstate_one hp hE hEp
  tfae_have 2 ↔ 3 := isEigenstate_one_iff_apply_eq_one hp hE
  tfae_have 2 → 1 := fun h ↦ by
    have hEp1 : E p = 1 := h.apply_self
    have hleft : ∀ x : A, E (p * x) = E x := fun x ↦ by
      have hstar := h.apply_mul (star x)
      rw [one_mul] at hstar
      have hconj := congrArg star hstar
      rw [← map_star_of_mem_stateSpace hE, ← map_star_of_mem_stateSpace hE, star_mul,
        hp.isSelfAdjoint.star_eq, star_star] at hconj
      exact hconj
    refine DFunLike.ext _ _ fun x ↦ ?_
    rw [projState_apply, hEp1, div_one, mul_assoc, hleft, ← one_mul (E x)]
    exact h.apply_mul x
  tfae_finish

/-- For a star projection `p` and state `E`, `projState p E = E` if and only if
`E` is an eigenstate of `p` with eigenvalue `1`. -/
theorem projState_eq_self_iff_isEigenstate {p : A} (hp : IsStarProjection p)
    {E : WeakDual ℂ A} (hE : E ∈ TauCeti.stateSpace A) :
    projState p E = E ↔ IsEigenstate E p 1 :=
  (projState_eq_self_tfae hp hE).out 1 2

/-- For a star projection `p` and state `E`, `projState p E = E` if and only if
`E p = 1`. -/
theorem projState_eq_self_iff_apply_eq_one {p : A} (hp : IsStarProjection p)
    {E : WeakDual ℂ A} (hE : E ∈ TauCeti.stateSpace A) :
    projState p E = E ↔ E p = 1 :=
  (projState_eq_self_tfae hp hE).out 1 3

end Projections

end Papers.arxiv_2102_07049
