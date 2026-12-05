module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristiano Bocci and Enrico Carlini, "Hadamard products of hypersurfaces", arXiv:2109.09548 (v2),
https://arxiv.org/abs/2109.09548 (DOI: 10.1016/j.jpaa.2022.107078). Original paper copyright (c)
2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.Groebner.MinimalBasis
public import Papers.arxiv_2109_09548.Defs
public import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# Hadamard Transformations, Point Quotients, and Ideal/Gröbner Basis Transport

This module formalizes the coordinatewise reciprocal `1 / P` and quotient `Q / P` for points
`P ∈ ℙ^n \ Δ_{n - 1}` (equivalently `P ∉ coordHyperplaneUnion`), the Hadamard transformation
`f^{⋆ P}` of a polynomial `f`, its involutive and zero-locus properties, the membership criterion
for `P ⋆ V`, and the transport of vanishing ideals, Gröbner bases, and minimal Gröbner bases
from `I(V)` to `I(P ⋆ V)`. To make `f^{⋆ P}` independent of homogeneous coordinate scaling on
`P ∈ ℙ^n \ Δ_{n - 1}`, we evaluate on the `0`-th-normalized coordinates
`normCoord P i = P.rep i / P.rep 0` (`normCoord (invPt P hP) = (normCoord P)⁻¹`), while recording
the explicit scalar bridge `hadamardTransform_mk_of_isHomogeneous` to arbitrary representatives.

## Main declarations

All declarations live in `namespace Papers.arxiv_2109_09548`:

* **Reciprocal and quotient points**: `normCoord`, `invPt`, `divPt`, `invPt_invPt`,
  `hadamardDefined_of_notMem_coordHyperplaneUnion_left`,
  `hadamardDefined_of_notMem_coordHyperplaneUnion_right`, `hadamardPt_divPt_right`,
  `divPt_hadamardPt_left`.
* **Hadamard transformation `f^{⋆ P}`**: `hadamardTransform`, `hadamardTransformAlgHom`,
  `hadamardTransformEquiv`, `coeff_hadamardTransform`, `isHomogeneous_hadamardTransform`,
  `hadamardTransform_mk_of_isHomogeneous`, `hadamardTransform_invPt_hadamardTransform`,
  `hadamardTransform_hadamardTransform_invPt`, `mem_hypersurfaceLocus_hadamardTransform_iff`,
  `eval_hadamardPt_hadamardTransform_eq_zero_iff`.
* **Point–variety Hadamard membership and ideal/Gröbner transport**:
  `ptHadamardProd_eq_image_hadamardPt`, `ptHadamardProd_invPt_ptHadamardProd`,
  `mem_ptHadamardProd_iff`, `divPt_mem_of_mem_ptHadamardProd`, `projVanishingIdeal_ptHadamardProd`,
  `projVanishingIdeal_ptHadamardProd_eq_span`, `isGroebnerBasis_image_rescale_iff`,
  `isGroebnerBasis_hadamardTransform_iff`, `hadamardTransform_minimal_properties`,
  `isMinimalGroebnerBasis_monicNormalize_hadamardTransform`.

## Source correspondence

Corresponds to `main.tex`, Section `\label{preliminary}`
(lines 177–291):
* Coordinatewise reciprocal `1 / P` and quotient `Q / P` (lines 181–182, 232): `invPt`, `divPt`.
* Definition 3.1 (eq. `\eqref{Hadtransformation}`, lines 185–190): `hadamardTransform`,
  `coeff_hadamardTransform_div`, `hadamardTransform_mk_of_isHomogeneous`.
* Lemma 3.2 (`\label{polylem1}`, lines 193–211): `hadamardTransform_invPt_hadamardTransform`,
  `hadamardTransform_hadamardTransform_invPt`.
* Lemma 3.3 (`\label{polylem2}`, lines 217–230): `mem_hypersurfaceLocus_hadamardTransform_iff`,
  `eval_hadamardPt_hadamardTransform_eq_zero_iff`.
* Lemma 3.4 (`\label{polylem3}`, lines 234–240): `ptHadamardProd_invPt_ptHadamardProd`,
  `divPt_mem_projZariskiClosure_of_mem_ptHadamardProd`, `divPt_mem_of_mem_ptHadamardProd`.
* Theorem 3.5 (`\label{ThmGens}`, lines 243–287): `projVanishingIdeal_ptHadamardProd_eq_span`,
  `projVanishingIdeal_ptHadamardProd_eq_span_range`, `isGroebnerBasis_hadamardTransform_iff`,
  `isGroebnerBasis_hadamardTransform_of_isGroebnerBasis`.
* Remark 3.6 (line 289): `hadamardTransform_minimal_properties`,
  `isMinimalGroebnerBasis_monicNormalize_hadamardTransform`.
-/

@[expose] public section

open Set
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2109_09548

open Projectivization

/-! ### Part 1: Normalized coordinates, reciprocal `1 / P`, and quotient `Q / P` -/

section ReciprocalAndQuotient

variable {K : Type*} [Field K] {n : ℕ}

/-- The canonical homogeneous coordinate vector of `P ∈ ℙ K (Fin (n + 1) → K)` obtained by
normalizing by the `0`-th coordinate of `P.rep`. When `P ∉ coordHyperplaneUnion`, this gives a
representative of `P` with `0`-th entry `1` that commutes with coordinatewise inversion and
Hadamard multiplication. -/
noncomputable def normCoord (P : ℙ K (Fin (n + 1) → K)) : Fin (n + 1) → K :=
  fun i ↦ P.rep i / P.rep 0

/-- Definitional unfolding of `Papers.arxiv_2109_09548.normCoord`. -/
theorem normCoord_def (P : ℙ K (Fin (n + 1) → K)) :
    normCoord P = fun i ↦ P.rep i / P.rep 0 := rfl

/-- Normalized coordinates of `[p]` in terms of any nonzero representative `p`. -/
theorem normCoord_mk {p : Fin (n + 1) → K} (hp : p ≠ 0) (i : Fin (n + 1)) :
    normCoord (mk K p hp) i = p i / p 0 := by
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep K p hp
  rw [normCoord_def, ← hc]
  simp [Units.smul_def, mul_div_mul_left _ _ c.ne_zero]

/-- For `P ∉ coordHyperplaneUnion`, `normCoord P 0 = 1`. -/
@[simp]
theorem normCoord_apply_zero {P : ℙ K (Fin (n + 1) → K)} (hP : P ∉ coordHyperplaneUnion) :
    normCoord P 0 = 1 := by
  rw [normCoord_def]; exact div_self ((notMem_coordHyperplaneUnion_iff.mp hP) 0)

/-- For `P ∉ coordHyperplaneUnion`, every entry of `normCoord P` is nonzero. -/
theorem normCoord_ne_zero {P : ℙ K (Fin (n + 1) → K)} (hP : P ∉ coordHyperplaneUnion)
    (i : Fin (n + 1)) : normCoord P i ≠ 0 :=
  div_ne_zero ((notMem_coordHyperplaneUnion_iff.mp hP) i)
    ((notMem_coordHyperplaneUnion_iff.mp hP) 0)

/-- For `P ∉ coordHyperplaneUnion`, `normCoord P` is a nonzero vector. -/
theorem normCoord_vec_ne_zero {P : ℙ K (Fin (n + 1) → K)} (hP : P ∉ coordHyperplaneUnion) :
    normCoord P ≠ 0 :=
  Function.ne_iff.mpr ⟨0, normCoord_ne_zero hP 0⟩

/-- `normCoord P` is an actual homogeneous coordinate representative of `P` when
`P ∉ coordHyperplaneUnion`. -/
@[simp]
theorem mk_normCoord {P : ℙ K (Fin (n + 1) → K)} (hP : P ∉ coordHyperplaneUnion) :
    mk K (normCoord P) (normCoord_vec_ne_zero hP) = P := by
  conv_rhs => rw [← P.mk_rep]
  rw [mk_eq_mk_iff']
  refine ⟨(P.rep 0)⁻¹, funext fun i ↦ ?_⟩
  simp [normCoord_def, div_eq_inv_mul]

/-- The normalized coordinates of `hadamardOne` are identically `1`. -/
@[simp]
theorem normCoord_hadamardOne :
    normCoord (hadamardOne : ℙ K (Fin (n + 1) → K)) = 1 := by
  ext i
  rw [hadamardOne_def, normCoord_mk]
  simp

/-- The coordinatewise reciprocal point `1 / P = [p₀⁻¹ : … : pₙ⁻¹]` for
`P ∉ coordHyperplaneUnion`. -/
noncomputable def invPt (P : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion) :
    ℙ K (Fin (n + 1) → K) :=
  mk K (P.rep)⁻¹ (Function.ne_iff.mpr ⟨0, by simp [(notMem_coordHyperplaneUnion_iff.mp hP) 0]⟩)

/-- Definitional unfolding of `Papers.arxiv_2109_09548.invPt`. -/
theorem invPt_def (P : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion)
    (h : (P.rep)⁻¹ ≠ 0) : invPt P hP = mk K (P.rep)⁻¹ h := rfl

/-- Computation of `invPt` on homogeneous coordinates `[p]`. -/
theorem invPt_mk {p : Fin (n + 1) → K} (hp : p ≠ 0) (hP : mk K p hp ∉ coordHyperplaneUnion)
    (hp_inv : p⁻¹ ≠ 0) : invPt (mk K p hp) hP = mk K p⁻¹ hp_inv := by
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep K p hp
  have h' : ((mk K p hp).rep)⁻¹ ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by simp [(notMem_coordHyperplaneUnion_iff.mp hP) 0]⟩
  rw [invPt_def (mk K p hp) hP h', mk_eq_mk_iff']
  refine ⟨((c⁻¹ : Kˣ) : K), ?_⟩
  rw [← hc]
  ext i; simp [Units.smul_def, mul_comm]

/-- If `P ∉ coordHyperplaneUnion`, then `invPt P hP ∉ coordHyperplaneUnion`. -/
theorem invPt_notMem_coordHyperplaneUnion (P : ℙ K (Fin (n + 1) → K))
    (hP : P ∉ coordHyperplaneUnion) : invPt P hP ∉ coordHyperplaneUnion := by
  have h' : (P.rep)⁻¹ ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by simp [(notMem_coordHyperplaneUnion_iff.mp hP) 0]⟩
  rw [invPt_def P hP h', mk_notMem_coordHyperplaneUnion_iff]
  intro i
  simp [(notMem_coordHyperplaneUnion_iff.mp hP) i]

/-- Normalized coordinates commute with `invPt`. -/
@[simp]
theorem normCoord_invPt (P : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion) :
    normCoord (invPt P hP) = (normCoord P)⁻¹ := by
  have h' : (P.rep)⁻¹ ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by simp [(notMem_coordHyperplaneUnion_iff.mp hP) 0]⟩
  ext i
  rw [invPt_def P hP h', normCoord_mk, Pi.inv_apply, Pi.inv_apply, Pi.inv_apply, normCoord_def]
  field_simp

/-- Coordinatewise inversion on `ℙ^n \ coordHyperplaneUnion` is an involution. -/
@[simp]
theorem invPt_invPt (P : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion) :
    invPt (invPt P hP) (invPt_notMem_coordHyperplaneUnion P hP) = P := by
  have h' : (P.rep)⁻¹ ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by simp [(notMem_coordHyperplaneUnion_iff.mp hP) 0]⟩
  have h'' : ((invPt P hP).rep)⁻¹ ≠ 0 := Function.ne_iff.mpr ⟨0, by
    simp [(notMem_coordHyperplaneUnion_iff.mp (invPt_notMem_coordHyperplaneUnion P hP)) 0]⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep K (P.rep)⁻¹ h'
  rw [← invPt_def P hP h'] at hc
  rw [invPt_def _ _ h'']
  conv_rhs => rw [← P.mk_rep]
  rw [mk_eq_mk_iff']
  refine ⟨((c⁻¹ : Kˣ) : K), ?_⟩
  rw [← hc]
  ext i; simp [Units.smul_def, mul_comm]

/-- `invPt hadamardOne = hadamardOne`. -/
@[simp]
theorem invPt_hadamardOne :
    invPt (hadamardOne : ℙ K (Fin (n + 1) → K))
      (by rw [hadamardOne_def, mk_notMem_coordHyperplaneUnion_iff]; simp) = hadamardOne := by
  have hP : (mk K (1 : Fin (n + 1) → K) one_ne_zero : ℙ K (Fin (n + 1) → K)) ∉
      coordHyperplaneUnion := by rw [mk_notMem_coordHyperplaneUnion_iff]; simp
  simpa [hadamardOne_def] using invPt_mk one_ne_zero hP (by simp)

/-- If `P ∉ coordHyperplaneUnion`, then `P ⋆ Q` is defined for every `Q`. -/
theorem hadamardDefined_of_notMem_coordHyperplaneUnion_left {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) (Q : ℙ K (Fin (n + 1) → K)) : HadamardDefined P Q :=
  hadamardDefined_of_forall_ne_zero_left (notMem_coordHyperplaneUnion_iff.mp hP) Q

/-- If `P ∉ coordHyperplaneUnion`, then `Q ⋆ P` is defined for every `Q`. -/
theorem hadamardDefined_of_notMem_coordHyperplaneUnion_right (Q : ℙ K (Fin (n + 1) → K))
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∉ coordHyperplaneUnion) : HadamardDefined Q P :=
  hadamardDefined_of_forall_ne_zero_right Q (notMem_coordHyperplaneUnion_iff.mp hP)

/-- The Hadamard product of two points outside `coordHyperplaneUnion` lies outside
`coordHyperplaneUnion`. -/
theorem hadamardPt_notMem_coordHyperplaneUnion {P Q : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) (hQ : Q ∉ coordHyperplaneUnion)
    (h : HadamardDefined P Q := hadamardDefined_of_notMem_coordHyperplaneUnion_left hP Q) :
    hadamardPt P Q h ∉ coordHyperplaneUnion := by
  have h' : P.rep * Q.rep ≠ 0 := h
  rw [hadamardPt_def]
  change mk K (P.rep * Q.rep) h' ∉ coordHyperplaneUnion
  rw [mk_notMem_coordHyperplaneUnion_iff]
  intro i
  exact mul_ne_zero (notMem_coordHyperplaneUnion_iff.mp hP i)
    (notMem_coordHyperplaneUnion_iff.mp hQ i)

/-- Normalized coordinates are multiplicative under `hadamardPt` when `P ∉ coordHyperplaneUnion`. -/
theorem normCoord_hadamardPt {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) (Q : ℙ K (Fin (n + 1) → K))
    (h : HadamardDefined P Q := hadamardDefined_of_notMem_coordHyperplaneUnion_left hP Q) :
    normCoord (hadamardPt P Q h) = normCoord P * normCoord Q := by
  have h' : P.rep * Q.rep ≠ 0 := h
  ext i
  rw [hadamardPt_def]
  change normCoord (mk K (P.rep * Q.rep) h') i = (normCoord P * normCoord Q) i
  rw [normCoord_mk, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, normCoord_def, normCoord_def]
  field_simp

/-- `P ⋆ (1 / P) = hadamardOne`. -/
@[simp]
theorem hadamardPt_invPt_self (P : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion) :
    hadamardPt P (invPt P hP)
      (hadamardDefined_of_notMem_coordHyperplaneUnion_left hP (invPt P hP)) = hadamardOne := by
  have h' : (P.rep)⁻¹ ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by simp [(notMem_coordHyperplaneUnion_iff.mp hP) 0]⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep K (P.rep)⁻¹ h'
  rw [← invPt_def P hP h'] at hc
  have hdef : P.rep * (invPt P hP).rep ≠ 0 :=
    hadamardDefined_of_notMem_coordHyperplaneUnion_left hP (invPt P hP)
  change mk K (P.rep * (invPt P hP).rep) hdef = hadamardOne
  rw [hadamardOne_def, mk_eq_mk_iff']
  refine ⟨(c : K), ?_⟩
  rw [← hc]
  ext i
  simp [Units.smul_def, mul_left_comm, mul_inv_cancel₀ (notMem_coordHyperplaneUnion_iff.mp hP i)]

/-- `(1 / P) ⋆ P = hadamardOne`. -/
@[simp]
theorem hadamardPt_self_invPt (P : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion) :
    hadamardPt (invPt P hP) P
      (hadamardDefined_of_notMem_coordHyperplaneUnion_right (invPt P hP) hP) = hadamardOne := by
  rw [hadamardPt_comm]
  exact hadamardPt_invPt_self P hP

/-- The Hadamard quotient `Q / P = Q ⋆ (1 / P)` for `P ∉ coordHyperplaneUnion`. -/
noncomputable def divPt (Q P : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion) :
    ℙ K (Fin (n + 1) → K) :=
  hadamardPt Q (invPt P hP)
    (hadamardDefined_of_notMem_coordHyperplaneUnion_right Q
      (invPt_notMem_coordHyperplaneUnion P hP))

/-- Definitional unfolding of `Papers.arxiv_2109_09548.divPt`. -/
theorem divPt_def (Q P : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion) :
    divPt Q P hP = hadamardPt Q (invPt P hP)
      (hadamardDefined_of_notMem_coordHyperplaneUnion_right Q
        (invPt_notMem_coordHyperplaneUnion P hP)) := rfl

/-- Computation of `divPt` on homogeneous coordinates. -/
theorem divPt_mk {q p : Fin (n + 1) → K} (hq : q ≠ 0) (hp : p ≠ 0)
    (hP : mk K p hp ∉ coordHyperplaneUnion) (hqp : q * p⁻¹ ≠ 0) :
    divPt (mk K q hq) (mk K p hp) hP = mk K (q * p⁻¹) hqp := by
  have hinv_ne : p⁻¹ ≠ 0 := by
    rw [mk_notMem_coordHyperplaneUnion_iff] at hP
    exact Function.ne_iff.mpr ⟨0, inv_ne_zero (hP 0)⟩
  rw [divPt_def]
  have h1 := hadamardPt_mk hq hinv_ne
    ((mk_hadamardDefined_mk_iff hq hinv_ne).mpr hqp) hqp
  simpa only [← invPt_mk hp hP hinv_ne] using h1

/-- `(Q / P) ⋆ P = Q`. -/
@[simp]
theorem hadamardPt_divPt_right (Q P : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion) :
    hadamardPt (divPt Q P hP) P
      (hadamardDefined_of_notMem_coordHyperplaneUnion_right _ hP) = Q := by
  have h' : (P.rep)⁻¹ ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by simp [(notMem_coordHyperplaneUnion_iff.mp hP) 0]⟩
  obtain ⟨c₁, hc₁⟩ := exists_smul_eq_mk_rep K (P.rep)⁻¹ h'
  rw [← invPt_def P hP h'] at hc₁
  have hqinv : Q.rep * (invPt P hP).rep ≠ 0 :=
    hadamardDefined_of_notMem_coordHyperplaneUnion_right Q
      (invPt_notMem_coordHyperplaneUnion P hP)
  obtain ⟨c₂, hc₂⟩ := exists_smul_eq_mk_rep K (Q.rep * (invPt P hP).rep) hqinv
  change c₂ • (Q.rep * (invPt P hP).rep) = (divPt Q P hP).rep at hc₂
  have hdef : (divPt Q P hP).rep * P.rep ≠ 0 :=
    hadamardDefined_of_notMem_coordHyperplaneUnion_right _ hP
  change mk K ((divPt Q P hP).rep * P.rep) hdef = Q
  conv_rhs => rw [← Q.mk_rep]
  rw [mk_eq_mk_iff']
  refine ⟨((c₁ * c₂ : Kˣ) : K), ?_⟩
  rw [← hc₂, ← hc₁]
  ext i
  simp [Units.smul_def, mul_assoc, mul_left_comm,
    inv_mul_cancel₀ (notMem_coordHyperplaneUnion_iff.mp hP i)]

/-- `P ⋆ (Q / P) = Q`. -/
@[simp]
theorem hadamardPt_divPt_left (Q P : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion) :
    hadamardPt P (divPt Q P hP) (hadamardDefined_of_notMem_coordHyperplaneUnion_left hP _) = Q := by
  rw [hadamardPt_comm]
  exact hadamardPt_divPt_right Q P hP

/-- `(P ⋆ Q) / P = Q`. -/
@[simp]
theorem divPt_hadamardPt_left (P Q : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion)
    (h : HadamardDefined P Q := hadamardDefined_of_notMem_coordHyperplaneUnion_left hP Q) :
    divPt (hadamardPt P Q h) P hP = Q := by
  have h' : (P.rep)⁻¹ ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by simp [(notMem_coordHyperplaneUnion_iff.mp hP) 0]⟩
  obtain ⟨c₁, hc₁⟩ := exists_smul_eq_mk_rep K (P.rep)⁻¹ h'
  rw [← invPt_def P hP h'] at hc₁
  have hpq : P.rep * Q.rep ≠ 0 := h
  obtain ⟨c₂, hc₂⟩ := exists_smul_eq_mk_rep K (P.rep * Q.rep) hpq
  change c₂ • (P.rep * Q.rep) = (hadamardPt P Q h).rep at hc₂
  have hdef : (hadamardPt P Q h).rep * (invPt P hP).rep ≠ 0 :=
    hadamardDefined_of_notMem_coordHyperplaneUnion_right _
      (invPt_notMem_coordHyperplaneUnion P hP)
  rw [divPt_def]
  change mk K ((hadamardPt P Q h).rep * (invPt P hP).rep) hdef = Q
  conv_rhs => rw [← Q.mk_rep]
  rw [mk_eq_mk_iff']
  refine ⟨((c₁ * c₂ : Kˣ) : K), ?_⟩
  rw [← hc₂, ← hc₁]
  ext i
  simp only [Pi.smul_apply, Pi.mul_apply, Units.smul_def, Pi.inv_apply, smul_eq_mul]
  field_simp [notMem_coordHyperplaneUnion_iff.mp hP i]
  simp only [Units.val_mul]
  ring

/-- `(Q ⋆ P) / P = Q`. -/
@[simp]
theorem divPt_hadamardPt_right (Q P : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion)
    (h : HadamardDefined Q P := hadamardDefined_of_notMem_coordHyperplaneUnion_right Q hP) :
    divPt (hadamardPt Q P h) P hP = Q := by
  rw [hadamardPt_comm]
  exact divPt_hadamardPt_left P Q hP h.symm

/-- Dividing by `1 / P` multiplies by `P`: `Q / (1 / P) = P ⋆ Q`. -/
theorem divPt_invPt (Q P : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion) :
    divPt Q (invPt P hP) (invPt_notMem_coordHyperplaneUnion P hP) =
      hadamardPt P Q (hadamardDefined_of_notMem_coordHyperplaneUnion_left hP Q) := by
  rw [divPt_def]
  have hdef1 : Q.rep * (invPt (invPt P hP) (invPt_notMem_coordHyperplaneUnion P hP)).rep ≠ 0 :=
    hadamardDefined_of_notMem_coordHyperplaneUnion_right Q
      (invPt_notMem_coordHyperplaneUnion _ (invPt_notMem_coordHyperplaneUnion P hP))
  have hdef2 : P.rep * Q.rep ≠ 0 := hadamardDefined_of_notMem_coordHyperplaneUnion_left hP Q
  change mk K (Q.rep * (invPt (invPt P hP) _).rep) hdef1 = mk K (P.rep * Q.rep) hdef2
  have hinv := invPt_invPt P hP
  refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, ?_⟩
  simp [hinv, mul_comm]

end ReciprocalAndQuotient

/-! ### Part 2: Hadamard transformation `f^{⋆ P}` and point–variety transport -/

section HadamardTransform

variable {K : Type*} [Field K] {n : ℕ}

/-- The Hadamard transformation `f^{⋆ P}` of a polynomial `f ∈ K[x₀, …, xₙ]` by a point
`P ∈ ℙ K (Fin (n + 1) → K)` (intended for `P ∉ coordHyperplaneUnion`), defined using the
normalized coordinates `normCoord P` as `MvPolynomial.rescale (normCoord P)⁻¹ f`. -/
noncomputable def hadamardTransform (P : ℙ K (Fin (n + 1) → K))
    (f : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin (n + 1)) K :=
  MvPolynomial.rescale (normCoord P)⁻¹ f

/-- Definitional unfolding of `Papers.arxiv_2109_09548.hadamardTransform`. -/
theorem hadamardTransform_def (P : ℙ K (Fin (n + 1) → K))
    (f : MvPolynomial (Fin (n + 1)) K) :
    hadamardTransform P f = MvPolynomial.rescale (normCoord P)⁻¹ f := rfl

/-- The Hadamard transformation `f ↦ f^{⋆ P}` packaged as a `K`-algebra endomorphism. -/
noncomputable def hadamardTransformAlgHom (P : ℙ K (Fin (n + 1) → K)) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  MvPolynomial.rescale (normCoord P)⁻¹

/-- Evaluation of `hadamardTransformAlgHom`. -/
@[simp]
theorem hadamardTransformAlgHom_apply (P : ℙ K (Fin (n + 1) → K))
    (f : MvPolynomial (Fin (n + 1)) K) :
    hadamardTransformAlgHom P f = hadamardTransform P f := rfl

/-- When `P ∉ coordHyperplaneUnion`, the Hadamard transformation `f ↦ f^{⋆ P}` is a `K`-algebra
automorphism with inverse `hadamardTransform (invPt P hP)`. -/
noncomputable def hadamardTransformEquiv (P : ℙ K (Fin (n + 1) → K))
    (hP : P ∉ coordHyperplaneUnion) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  MvPolynomial.rescaleEquiv fun i ↦ (Units.mk0 (normCoord P i) (normCoord_ne_zero hP i))⁻¹

/-- Application of `hadamardTransformEquiv` equals `hadamardTransform P`. -/
@[simp]
theorem hadamardTransformEquiv_apply (P : ℙ K (Fin (n + 1) → K)) (hP : P ∉ coordHyperplaneUnion)
    (f : MvPolynomial (Fin (n + 1)) K) :
    hadamardTransformEquiv P hP f = hadamardTransform P f := by
  rw [hadamardTransformEquiv, MvPolynomial.rescaleEquiv_apply, hadamardTransform_def]
  congr 1

/-- Application of `(hadamardTransformEquiv P hP).symm` equals `hadamardTransform (invPt P hP)`. -/
@[simp]
theorem hadamardTransformEquiv_symm_apply (P : ℙ K (Fin (n + 1) → K))
    (hP : P ∉ coordHyperplaneUnion) (f : MvPolynomial (Fin (n + 1)) K) :
    (hadamardTransformEquiv P hP).symm f = hadamardTransform (invPt P hP) f := by
  rw [hadamardTransformEquiv, MvPolynomial.rescaleEquiv_symm, MvPolynomial.rescaleEquiv_apply,
    hadamardTransform_def, normCoord_invPt, inv_inv]
  congr 1

/-- Coefficient formula for `hadamardTransform P f`. -/
@[simp]
theorem coeff_hadamardTransform (P : ℙ K (Fin (n + 1) → K)) (f : MvPolynomial (Fin (n + 1)) K)
    (I : Fin (n + 1) →₀ ℕ) :
    (hadamardTransform P f).coeff I = (I.prod fun i k ↦ (normCoord P i)⁻¹ ^ k) * f.coeff I :=
  MvPolynomial.coeff_rescale (normCoord P)⁻¹ f I

/-- For any point `P` and multi-index `I`, `(hadamardTransform P f).coeff I` equals `f.coeff I`
divided by `X^I` evaluated at `normCoord P`. -/
theorem coeff_hadamardTransform_div (P : ℙ K (Fin (n + 1) → K))
    (f : MvPolynomial (Fin (n + 1)) K) (I : Fin (n + 1) →₀ ℕ) :
    (hadamardTransform P f).coeff I =
      f.coeff I / MvPolynomial.eval (normCoord P) (MvPolynomial.monomial I 1) := by
  rw [coeff_hadamardTransform, MvPolynomial.eval_monomial, one_mul, div_eq_inv_mul]
  congr 1
  simp only [Finsupp.prod, inv_pow, Finset.prod_inv_distrib]

/-- `hadamardTransform` preserves homogeneity of degree `d`. -/
theorem isHomogeneous_hadamardTransform {P : ℙ K (Fin (n + 1) → K)} {d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d) :
    (hadamardTransform P f).IsHomogeneous d := by
  intro I hI
  exact hf (MvPolynomial.mem_support_iff.mp
    (MvPolynomial.support_rescale_subset _ f (MvPolynomial.mem_support_iff.mpr hI)))

/-- Bridge to arbitrary homogeneous coordinate tuples `p` of `P`: if `f` is homogeneous of degree
`d`, then `(mk K p hp).hadamardTransform f = C (p 0 ^ d) * MvPolynomial.rescale p⁻¹ f`. -/
theorem hadamardTransform_mk_of_isHomogeneous {p : Fin (n + 1) → K} (hp : p ≠ 0)
    {d : ℕ} {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d) :
    hadamardTransform (mk K p hp) f = MvPolynomial.C (p 0 ^ d) * MvPolynomial.rescale p⁻¹ f := by
  ext I
  rw [coeff_hadamardTransform, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_rescale]
  by_cases hI : I ∈ f.support
  · have hdeg : ∑ i ∈ I.support, I i = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hf (MvPolynomial.mem_support_iff.mp hI)
    have hprod : (I.prod fun i k ↦ (normCoord (mk K p hp) i)⁻¹ ^ k) =
        p 0 ^ d * I.prod fun i k ↦ (p i)⁻¹ ^ k := by
      simp only [Finsupp.prod, normCoord_mk hp]
      calc ∏ i ∈ I.support, (p i / p 0)⁻¹ ^ I i
          = ∏ i ∈ I.support, (p 0 ^ I i * (p i)⁻¹ ^ I i) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [inv_div, div_eq_mul_inv, mul_pow]
        _ = (∏ i ∈ I.support, p 0 ^ I i) * ∏ i ∈ I.support, (p i)⁻¹ ^ I i :=
              Finset.prod_mul_distrib
        _ = p 0 ^ (∑ i ∈ I.support, I i) * ∏ i ∈ I.support, (p i)⁻¹ ^ I i := by
              rw [Finset.prod_pow_eq_pow_sum]
        _ = p 0 ^ d * ∏ i ∈ I.support, (p i)⁻¹ ^ I i := by rw [hdeg]
    rw [hprod, mul_assoc]
    simp only [Pi.inv_apply]
  · simp [MvPolynomial.notMem_support_iff.mp hI]

/-- If `p 0 = 1`, then `(mk K p hp).hadamardTransform f = MvPolynomial.rescale p⁻¹ f` without
homogeneity assumptions. -/
theorem hadamardTransform_mk_of_apply_zero_eq_one {p : Fin (n + 1) → K} (hp : p ≠ 0)
    (hp0 : p 0 = 1) (f : MvPolynomial (Fin (n + 1)) K) :
    hadamardTransform (mk K p hp) f = MvPolynomial.rescale p⁻¹ f := by
  rw [hadamardTransform_def]
  congr 1
  ext i
  simp [normCoord_mk hp, hp0]

/-- Transforming by `hadamardOne` is the identity. -/
@[simp]
theorem hadamardTransform_hadamardOne (f : MvPolynomial (Fin (n + 1)) K) :
    hadamardTransform (hadamardOne : ℙ K (Fin (n + 1) → K)) f = f := by
  rw [hadamardTransform_def, normCoord_hadamardOne, inv_one, MvPolynomial.rescale_one,
    AlgHom.id_apply]

/-- `(f^{⋆ P})^{⋆ (1 / P)} = f` for any `P ∉ coordHyperplaneUnion` and any polynomial `f`. -/
theorem hadamardTransform_invPt_hadamardTransform {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) (f : MvPolynomial (Fin (n + 1)) K) :
    hadamardTransform (invPt P hP) (hadamardTransform P f) = f := by
  rw [hadamardTransform_def, hadamardTransform_def, normCoord_invPt, inv_inv]
  exact MvPolynomial.rescale_rescale_of_mul_eq_one
    (fun i ↦ inv_mul_cancel₀ (normCoord_ne_zero hP i)) f

/-- `(f^{⋆ (1 / P)})^{⋆ P} = f` for any `P ∉ coordHyperplaneUnion` and any polynomial `f`. -/
theorem hadamardTransform_hadamardTransform_invPt {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) (f : MvPolynomial (Fin (n + 1)) K) :
    hadamardTransform P (hadamardTransform (invPt P hP) f) = f := by
  rw [hadamardTransform_def, hadamardTransform_def, normCoord_invPt, inv_inv]
  exact MvPolynomial.rescale_rescale_of_mul_eq_one
    (fun i ↦ mul_inv_cancel₀ (normCoord_ne_zero hP i)) f

/-- Vanishing equivalence for Hadamard transforms: for `P ∉ coordHyperplaneUnion`,
`P ⋆ Q ∈ Z(f^{⋆ P})` if and only if `Q ∈ Z(f)`. -/
theorem mem_hypersurfaceLocus_hadamardTransform_iff {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) (Q : ℙ K (Fin (n + 1) → K))
    (f : MvPolynomial (Fin (n + 1)) K) :
    hadamardPt P Q (hadamardDefined_of_notMem_coordHyperplaneUnion_left hP Q) ∈
        (hadamardTransform P f).hypersurfaceLocus ↔ Q ∈ f.hypersurfaceLocus := by
  have hdef_norm : normCoord P * Q.rep ≠ 0 := by
    intro h0
    have h1 : HadamardDefined (mk K (normCoord P) (normCoord_vec_ne_zero hP))
        (mk K Q.rep Q.rep_ne_zero) := by
      rw [mk_normCoord hP, Q.mk_rep]
      exact hadamardDefined_of_notMem_coordHyperplaneUnion_left hP Q
    rw [mk_hadamardDefined_mk_iff] at h1
    exact h1 h0
  have hPQ : hadamardPt P Q (hadamardDefined_of_notMem_coordHyperplaneUnion_left hP Q) =
      mk K (normCoord P * Q.rep) hdef_norm := by
    have hdef' : P.rep * Q.rep ≠ 0 := hadamardDefined_of_notMem_coordHyperplaneUnion_left hP Q
    rw [hadamardPt_def]
    change mk K (P.rep * Q.rep) hdef' = mk K (normCoord P * Q.rep) hdef_norm
    rw [mk_eq_mk_iff']
    refine ⟨P.rep 0, funext fun j ↦ ?_⟩
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, normCoord_def]
    rw [← mul_assoc, mul_div_cancel₀ _ ((notMem_coordHyperplaneUnion_iff.mp hP) 0)]
  rw [hPQ, MvPolynomial.mem_hypersurfaceLocus_iff, MvPolynomial.mem_hypersurfaceLocus_iff]
  simp only [submodule_mk, Submodule.mem_span_singleton, forall_exists_index,
    forall_apply_eq_imp_iff]
  have hev (c : K) : MvPolynomial.eval (c • (normCoord P * Q.rep)) (hadamardTransform P f) =
      MvPolynomial.eval (c • Q.rep) f := by
    rw [hadamardTransform_def, ← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_rescale,
      MvPolynomial.aeval_eq_eval]
    refine congrArg (fun v ↦ MvPolynomial.eval v f) (funext fun j ↦ ?_)
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.inv_apply, smul_eq_mul]
    field_simp [normCoord_ne_zero hP j]
  simp only [hev]
  constructor
  · intro h v hv
    rw [Projectivization.submodule_eq] at hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact h c
  · intro h c
    have hmem : c • Q.rep ∈ Q.submodule := by
      rw [Projectivization.submodule_eq]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
    exact h (c • Q.rep) hmem

/-- Evaluation equivalence on representatives for `P ∉ coordHyperplaneUnion` and homogeneous `f`:
`f^{⋆ P}((P ⋆ Q).rep) = 0` if and only if `f(Q.rep) = 0`. -/
theorem eval_hadamardPt_hadamardTransform_eq_zero_iff {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) (Q : ℙ K (Fin (n + 1) → K)) {d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d) :
    MvPolynomial.eval
        (hadamardPt P Q (hadamardDefined_of_notMem_coordHyperplaneUnion_left hP Q)).rep
        (hadamardTransform P f) = 0 ↔ MvPolynomial.eval Q.rep f = 0 := by
  rw [← MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_hadamardTransform hf),
    ← MvPolynomial.mem_hypersurfaceLocus_iff_eval_rep hf]
  exact mem_hypersurfaceLocus_hadamardTransform_iff hP Q f

/-- For `P ∉ coordHyperplaneUnion`, `P ⋆ V` is the image of `projZariskiClosure V` under
pointwise Hadamard multiplication by `P`. -/
theorem ptHadamardProd_eq_image_hadamardPt {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) (V : Set (ℙ K (Fin (n + 1) → K))) :
    ptHadamardProd P V =
      (fun Q ↦ hadamardPt P Q (hadamardDefined_of_notMem_coordHyperplaneUnion_left hP Q)) ''
        projZariskiClosure V := by
  let e : (Fin (n + 1) → K) ≃ₗ[K] (Fin (n + 1) → K) :=
    { toFun := fun v i ↦ P.rep i * v i
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm]
      invFun := fun v i ↦ (P.rep i)⁻¹ * v i
      left_inv := fun v ↦ by
        ext i; dsimp; rw [← mul_assoc, inv_mul_cancel₀ (notMem_coordHyperplaneUnion_iff.mp hP i),
          one_mul]
      right_inv := fun v ↦ by
        ext i; dsimp; rw [← mul_assoc, mul_inv_cancel₀ (notMem_coordHyperplaneUnion_iff.mp hP i),
          one_mul] }
  have hmap (Q : ℙ K (Fin (n + 1) → K)) :
      Projectivization.map e.toLinearMap e.injective Q =
        hadamardPt P Q (hadamardDefined_of_notMem_coordHyperplaneUnion_left hP Q) := by
    conv_lhs => rw [← Q.mk_rep, map_mk]
    have hne : e.toLinearMap Q.rep ≠ 0 := by
      intro h0; apply Q.rep_ne_zero; exact e.injective (by simpa using h0)
    have hdef : P.rep * Q.rep ≠ 0 := hadamardDefined_of_notMem_coordHyperplaneUnion_left hP Q
    rw [hadamardPt_def]
    change mk K (e.toLinearMap Q.rep) hne = mk K (P.rep * Q.rep) hdef
    rfl
  have hlocus : {r | ∃ p ∈ ({P} : Set (ℙ K (Fin (n + 1) → K))), ∃ q ∈ V,
      ∃ h : HadamardDefined p q, r = hadamardPt p q h} =
      Projectivization.map e.toLinearMap e.injective '' V := by
    ext r; constructor
    · rintro ⟨p, hp, q, hq, hdef, rfl⟩
      rw [Set.mem_singleton_iff] at hp; subst hp
      exact ⟨q, hq, hmap q⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨P, rfl, q, hq, hadamardDefined_of_notMem_coordHyperplaneUnion_left hP q, hmap q⟩
  rw [ptHadamardProd_def, hadamardProd_def, hlocus, projZariskiClosure_image_map_linearEquiv]
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨Q, hQ, rfl⟩; exact ⟨Q, hQ, (hmap Q).symm⟩
  · rintro ⟨Q, hQ, rfl⟩; exact ⟨Q, hQ, hmap Q⟩

/-- `(1 / P) ⋆ (P ⋆ V) = projZariskiClosure V` for `P ∉ coordHyperplaneUnion`. -/
theorem ptHadamardProd_invPt_ptHadamardProd {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) (V : Set (ℙ K (Fin (n + 1) → K))) :
    ptHadamardProd (invPt P hP) (ptHadamardProd P V) = projZariskiClosure V := by
  rw [ptHadamardProd_def, ptHadamardProd_def, ← hadamardProd_assoc]
  have h1 : hadamardProd ({invPt P hP} : Set (ℙ K (Fin (n + 1) → K))) {P} = {hadamardOne} := by
    rw [hadamardProd_def]
    have hl : {r | ∃ p ∈ ({invPt P hP} : Set (ℙ K (Fin (n + 1) → K))),
        ∃ q ∈ ({P} : Set (ℙ K (Fin (n + 1) → K))),
        ∃ h : HadamardDefined p q, r = hadamardPt p q h} = {hadamardOne} := by
      ext r; constructor
      · rintro ⟨p, hp, q, hq, hdef, rfl⟩
        rw [Set.mem_singleton_iff] at hp hq; subst hp; subst hq
        simp
      · intro hr; rw [Set.mem_singleton_iff] at hr; subst hr
        exact ⟨invPt P hP, rfl, P, rfl,
          hadamardDefined_of_notMem_coordHyperplaneUnion_right (invPt P hP) hP,
          (hadamardPt_self_invPt P hP).symm⟩
    rw [hl, projZariskiClosure_singleton]
  rw [h1, hadamardProd_singleton_hadamardOne_left]

/-- Exact membership characterization for `P ⋆ V` when `P ∉ coordHyperplaneUnion`:
`Q ∈ P ⋆ V ↔ Q / P ∈ projZariskiClosure V`. -/
theorem mem_ptHadamardProd_iff {P Q : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) (V : Set (ℙ K (Fin (n + 1) → K))) :
    Q ∈ ptHadamardProd P V ↔ divPt Q P hP ∈ projZariskiClosure V := by
  rw [ptHadamardProd_eq_image_hadamardPt hP]
  constructor
  · rintro ⟨R, hR, rfl⟩
    simpa using hR
  · intro hQ
    exact ⟨divPt Q P hP, hQ, hadamardPt_divPt_left Q P hP⟩

/-- Exact membership characterization for `P ⋆ V` when `P ∉ coordHyperplaneUnion` and `V` is Zariski
closed: `Q ∈ P ⋆ V ↔ Q / P ∈ V`. -/
theorem mem_ptHadamardProd_iff_of_isClosed {P Q : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) {V : Set (ℙ K (Fin (n + 1) → K))}
    (hV : @IsClosed (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1))) V) :
    Q ∈ ptHadamardProd P V ↔ divPt Q P hP ∈ V := by
  rw [mem_ptHadamardProd_iff hP V, isClosed_projZariski_iff.mp hV]

/-- If `Q ∈ P ⋆ V` and `P ∉ coordHyperplaneUnion`, then `Q / P ∈ projZariskiClosure V`. -/
theorem divPt_mem_projZariskiClosure_of_mem_ptHadamardProd {P Q : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) {V : Set (ℙ K (Fin (n + 1) → K))}
    (hQ : Q ∈ ptHadamardProd P V) : divPt Q P hP ∈ projZariskiClosure V :=
  (mem_ptHadamardProd_iff hP V).mp hQ

/-- If `Q ∈ P ⋆ V` for a Zariski-closed variety `V` and `P ∉ coordHyperplaneUnion`, then
`Q / P ∈ V`. -/
theorem divPt_mem_of_mem_ptHadamardProd {P Q : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) {V : Set (ℙ K (Fin (n + 1) → K))}
    (hV : @IsClosed (ℙ K (Fin (n + 1) → K)) (projZariskiTopology K (Fin (n + 1))) V)
    (hQ : Q ∈ ptHadamardProd P V) : divPt Q P hP ∈ V :=
  (mem_ptHadamardProd_iff_of_isClosed hP hV).mp hQ

end HadamardTransform

/-! ### Part 3: Leading terms under unit rescaling, ideal/Gröbner transport, and minimal bases -/

section Rescale

variable {σ R : Type*} [CommRing R] (m : MonomialOrder σ)

private lemma support_rescale_eq_of_isUnit {a : σ → R} (ha : ∀ i, IsUnit (a i))
    (f : MvPolynomial σ R) : (MvPolynomial.rescale a f).support = f.support := by
  ext s
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_rescale]
  have hunit : IsUnit (s.prod fun i k ↦ a i ^ k) := by
    rw [Finsupp.prod]
    exact IsUnit.prod_iff.mpr fun i _ ↦ (ha i).pow _
  exact (hunit.mul_right_eq_zero).not

/-- Rescaling variables by units preserves the leading exponent `m.degree`. -/
theorem degree_rescale_of_forall_isUnit {a : σ → R} (ha : ∀ i, IsUnit (a i))
    (f : MvPolynomial σ R) : m.degree (MvPolynomial.rescale a f) = m.degree f := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  have hne : MvPolynomial.rescale a f ≠ 0 := by
    intro h0
    have := support_rescale_eq_of_isUnit ha f
    rw [h0, MvPolynomial.support_zero] at this
    exact hf0 (MvPolynomial.support_eq_empty.mp this.symm)
  refine m.toSyn.injective (le_antisymm (m.degree_le_iff.mpr fun s hs ↦ ?_) (m.le_degree ?_))
  · rw [support_rescale_eq_of_isUnit ha f] at hs
    exact m.le_degree hs
  · rw [support_rescale_eq_of_isUnit ha f]
    exact m.degree_mem_support hf0

/-- Leading coefficient of a unit-rescaled polynomial. -/
theorem leadingCoeff_rescale_of_forall_isUnit {a : σ → R} (ha : ∀ i, IsUnit (a i))
    (f : MvPolynomial σ R) :
    m.leadingCoeff (MvPolynomial.rescale a f) =
      ((m.degree f).prod fun i k ↦ a i ^ k) * m.leadingCoeff f := by
  rw [MonomialOrder.leadingCoeff, degree_rescale_of_forall_isUnit m ha f,
    MvPolynomial.coeff_rescale, MonomialOrder.leadingCoeff]

/-- Leading term of a unit-rescaled polynomial is a unit scalar multiple of the original leading
term. -/
theorem leadingTerm_rescale_of_forall_isUnit {a : σ → R} (ha : ∀ i, IsUnit (a i))
    (f : MvPolynomial σ R) :
    m.leadingTerm (MvPolynomial.rescale a f) =
      MvPolynomial.C ((m.degree f).prod fun i k ↦ a i ^ k) * m.leadingTerm f := by
  rw [MonomialOrder.leadingTerm, MonomialOrder.leadingTerm, degree_rescale_of_forall_isUnit m ha f,
    leadingCoeff_rescale_of_forall_isUnit m ha f, MvPolynomial.C_mul_monomial]

private lemma span_leadingTerm_image_rescale {a : σ → R} (ha : ∀ i, IsUnit (a i))
    (S : Set (MvPolynomial σ R)) :
    Ideal.span (m.leadingTerm '' (MvPolynomial.rescale a '' S)) =
      Ideal.span (m.leadingTerm '' S) := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, leadingTerm_rescale_of_forall_isUnit m ha f]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, hf, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    have hunit : IsUnit ((m.degree f).prod fun i k ↦ a i ^ k) := by
      rw [Finsupp.prod]
      exact IsUnit.prod_iff.mpr fun i _ ↦ (ha i).pow _
    obtain ⟨u, hu⟩ := hunit
    have heq : m.leadingTerm f =
        MvPolynomial.C ((u⁻¹ : Rˣ) : R) * m.leadingTerm (MvPolynomial.rescale a f) := by
      rw [leadingTerm_rescale_of_forall_isUnit m ha f, ← mul_assoc, ← MvPolynomial.C_mul,
        ← hu, Units.inv_mul, map_one, one_mul]
    rw [SetLike.mem_coe, heq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨MvPolynomial.rescale a f, ⟨f, hf, rfl⟩, rfl⟩)

/-- Unit rescaling preserves Gröbner bases: `rescaleEquiv u '' G` is a Gröbner basis of
`I.map (rescaleEquiv u)` iff `G` is a Gröbner basis of `I`. -/
theorem isGroebnerBasis_image_rescale_iff (u : σ → Rˣ) (G : Set (MvPolynomial σ R))
    (I : Ideal (MvPolynomial σ R)) :
    m.IsGroebnerBasis (MvPolynomial.rescaleEquiv u '' G)
        (I.map (MvPolynomial.rescaleEquiv u).toRingEquiv.toRingHom) ↔
      m.IsGroebnerBasis G I := by
  have ha : ∀ i, IsUnit ((u i : R)) := fun i ↦ (u i).isUnit
  have himg_I :
      (I.map (MvPolynomial.rescaleEquiv u).toRingEquiv.toRingHom : Set (MvPolynomial σ R)) =
        MvPolynomial.rescale (fun i ↦ (u i : R)) '' I := by
    ext g
    rw [SetLike.mem_coe,
      Ideal.mem_map_iff_of_surjective (MvPolynomial.rescaleEquiv u).toRingEquiv.toRingHom
        (MvPolynomial.rescaleEquiv u).surjective]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, hf, (MvPolynomial.rescaleEquiv_apply u f).symm⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, hf, MvPolynomial.rescaleEquiv_apply u f⟩
  have himg_G : MvPolynomial.rescaleEquiv u '' G =
      MvPolynomial.rescale (fun i ↦ (u i : R)) '' G := by
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, (MvPolynomial.rescaleEquiv_apply u f).symm⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, MvPolynomial.rescaleEquiv_apply u f⟩
  rw [MonomialOrder.isGroebnerBasis_iff, MonomialOrder.isGroebnerBasis_iff, himg_I, himg_G,
    span_leadingTerm_image_rescale m ha (I : Set (MvPolynomial σ R)),
    span_leadingTerm_image_rescale m ha G]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h g hg ↦ by
      obtain ⟨f, hf, hfg⟩ := h ⟨g, hg, rfl⟩
      exact (MvPolynomial.rescaleEquiv u).injective
        (by simpa [MvPolynomial.rescaleEquiv_apply] using hfg.symm) ▸ hf,
    fun h ↦ by rintro _ ⟨g, hg, rfl⟩; exact ⟨g, h hg, rfl⟩⟩

end Rescale

section IdealAndGroebner

variable {K : Type*} [Field K] {n : ℕ}

/-- The projective vanishing ideal of `P ⋆ V` is the image of `projVanishingIdeal K V` under
the algebra automorphism `hadamardTransform P` when `P ∉ coordHyperplaneUnion`. -/
theorem projVanishingIdeal_ptHadamardProd {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) (V : Set (ℙ K (Fin (n + 1) → K))) :
    projVanishingIdeal K (ptHadamardProd P V) =
      (projVanishingIdeal K V).map (hadamardTransformAlgHom P).toRingHom := by
  let u : Fin (n + 1) → Kˣ := fun i ↦ Units.mk0 (normCoord P i) (normCoord_ne_zero hP i)
  let e : MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K :=
    MvPolynomial.rescaleEquiv u⁻¹
  have he_eq : e.toRingEquiv.toRingHom = (hadamardTransformAlgHom P).toRingHom := by
    refine RingHom.ext fun x ↦ ?_
    change e x = hadamardTransformAlgHom P x
    rw [hadamardTransformAlgHom_apply, hadamardTransform_def]
    simp only [e, MvPolynomial.rescaleEquiv_apply]
    rfl
  rw [← he_eq]
  ext g
  rw [Ideal.mem_map_iff_of_surjective e.toRingEquiv.toRingHom e.surjective]
  have hcone : affineCone (ptHadamardProd P V) =
      MvPolynomial.zariskiClosure K (Set.image2 (· * ·) (affineCone {P}) (affineCone V)) := by
    rw [ptHadamardProd_def, affineCone_hadamardProd]
  have himg : Set.image2 (· * ·) (affineCone {P}) (affineCone V) =
      (fun v ↦ normCoord P * v) '' affineCone V := by
    ext w; constructor
    · rintro ⟨a, ha, v, hv, rfl⟩
      by_cases ha0 : a = 0
      · subst ha0; refine ⟨0, zero_mem_affineCone V, ?_⟩; simp
      · have hmk : mk K a ha0 = P :=
          Set.mem_singleton_iff.mp ((mem_affineCone_iff_mk_mem ha0).mp ha)
        obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp (hmk.trans (mk_normCoord hP).symm)
        refine ⟨c • v, smul_mem_affineCone c hv, ?_⟩
        ext i; have hci := congrFun hc i
        simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hci ⊢
        rw [← hci]; ring
    · rintro ⟨v, hv, rfl⟩
      exact ⟨normCoord P, (mem_affineCone_iff_mk_mem (normCoord_vec_ne_zero hP)).mpr
        (by rw [mk_normCoord hP]; rfl), v, hv, rfl⟩
  rw [mem_projVanishingIdeal_iff, projVanishingIdeal_def, hcone, himg]
  constructor
  · intro hg
    refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro v hv
    have hg' : MvPolynomial.eval (normCoord P * v) g = 0 := by
      have hmem : normCoord P * v ∈
          MvPolynomial.zariskiClosure K ((fun v ↦ normCoord P * v) '' affineCone V) :=
        (MvPolynomial.zariskiClosure K).le_closure _ ⟨v, hv, rfl⟩
      exact hg (normCoord P * v) hmem
    have hev : MvPolynomial.eval v (e.symm g) = MvPolynomial.eval (normCoord P * v) g := by
      simp only [e, MvPolynomial.rescaleEquiv_symm, inv_inv, MvPolynomial.rescaleEquiv_apply,
        Units.val_mk0, u]
      rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_rescale, MvPolynomial.aeval_eq_eval]
      rfl
    rw [MvPolynomial.aeval_eq_eval, hev, hg']
  · rintro ⟨f, hf, rfl⟩ w hw
    rw [MvPolynomial.mem_zariskiClosure_iff] at hw
    have hg0 : MvPolynomial.aeval w (e f) = 0 := hw (e f) (by
      rintro _ ⟨v, hv, rfl⟩
      simp only [e, MvPolynomial.rescaleEquiv_apply, Pi.inv_apply, Units.val_inv_eq_inv_val,
        Units.val_mk0, u]
      rw [MvPolynomial.aeval_rescale, MvPolynomial.aeval_eq_eval]
      have hmul : (fun i ↦ (normCoord P i)⁻¹ • (normCoord P * v) i) = v := by
        ext i; dsimp
        rw [← mul_assoc, inv_mul_cancel₀ (normCoord_ne_zero hP i), one_mul]
      rw [hmul]
      exact (mem_projVanishingIdeal_iff.mp hf) v hv)
    simpa [MvPolynomial.aeval_eq_eval] using hg0

/-- For `P ∉ coordHyperplaneUnion`, if `I(V)` is generated by `S`, then `I(P ⋆ V)` is generated by
`hadamardTransform P '' S`. -/
theorem projVanishingIdeal_ptHadamardProd_eq_span {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) {V : Set (ℙ K (Fin (n + 1) → K))}
    {S : Set (MvPolynomial (Fin (n + 1)) K)} (hS : projVanishingIdeal K V = Ideal.span S) :
    projVanishingIdeal K (ptHadamardProd P V) = Ideal.span (hadamardTransform P '' S) := by
  rw [projVanishingIdeal_ptHadamardProd hP V, hS, Ideal.map_span]
  rfl

/-- Indexed family version for `P ∉ coordHyperplaneUnion`: if `I(V) = Ideal.span (Set.range f)`,
then `I(P ⋆ V) = Ideal.span (Set.range fun i ↦ hadamardTransform P (f i))`. -/
theorem projVanishingIdeal_ptHadamardProd_eq_span_range {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) {V : Set (ℙ K (Fin (n + 1) → K))} {ι : Type*}
    {f : ι → MvPolynomial (Fin (n + 1)) K}
    (hf : projVanishingIdeal K V = Ideal.span (Set.range f)) :
    projVanishingIdeal K (ptHadamardProd P V) =
      Ideal.span (Set.range fun i ↦ hadamardTransform P (f i)) := by
  have hrg : (Set.range fun i ↦ hadamardTransform P (f i)) =
      hadamardTransform P '' Set.range f := by
    ext; simp [eq_comm]
  rw [projVanishingIdeal_ptHadamardProd_eq_span hP hf, hrg]

/-- For `P ∉ coordHyperplaneUnion`, `hadamardTransform P` preserves the leading monomial
`m.degree` for every monomial order `m`. -/
theorem degree_hadamardTransform (m : MonomialOrder (Fin (n + 1)))
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∉ coordHyperplaneUnion)
    (f : MvPolynomial (Fin (n + 1)) K) :
    m.degree (hadamardTransform P f) = m.degree f :=
  degree_rescale_of_forall_isUnit m (fun i ↦ (inv_ne_zero (normCoord_ne_zero hP i)).isUnit) f

/-- For `P ∉ coordHyperplaneUnion`, the leading term of `hadamardTransform P f` is a nonzero
scalar multiple of `m.leadingTerm f`. -/
theorem leadingTerm_hadamardTransform (m : MonomialOrder (Fin (n + 1)))
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∉ coordHyperplaneUnion)
    (f : MvPolynomial (Fin (n + 1)) K) :
    m.leadingTerm (hadamardTransform P f) =
      MvPolynomial.C ((m.degree f).prod fun i k ↦ (normCoord P i)⁻¹ ^ k) * m.leadingTerm f :=
  leadingTerm_rescale_of_forall_isUnit m (fun i ↦ (inv_ne_zero (normCoord_ne_zero hP i)).isUnit) f

/-- For `P ∉ coordHyperplaneUnion`, `hadamardTransform P '' G` is a Gröbner basis of `I(P ⋆ V)`
iff `G` is a Gröbner basis of `I(V)`. -/
theorem isGroebnerBasis_hadamardTransform_iff (m : MonomialOrder (Fin (n + 1)))
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∉ coordHyperplaneUnion)
    (G : Set (MvPolynomial (Fin (n + 1)) K)) (V : Set (ℙ K (Fin (n + 1) → K))) :
    m.IsGroebnerBasis (hadamardTransform P '' G) (projVanishingIdeal K (ptHadamardProd P V)) ↔
      m.IsGroebnerBasis G (projVanishingIdeal K V) := by
  let u : Fin (n + 1) → Kˣ := fun i ↦ Units.mk0 (normCoord P i) (normCoord_ne_zero hP i)
  have he_eq : (MvPolynomial.rescaleEquiv u⁻¹).toRingEquiv.toRingHom =
      (hadamardTransformAlgHom P).toRingHom := by
    refine RingHom.ext fun x ↦ ?_
    change (MvPolynomial.rescaleEquiv u⁻¹) x = hadamardTransformAlgHom P x
    rw [hadamardTransformAlgHom_apply, hadamardTransform_def, MvPolynomial.rescaleEquiv_apply]
    rfl
  have hG_eq : MvPolynomial.rescaleEquiv u⁻¹ '' G = hadamardTransform P '' G := by
    ext g
    simp only [Set.mem_image, MvPolynomial.rescaleEquiv_apply, hadamardTransform_def]
    have hfun : (fun i ↦ ((u⁻¹ i : Kˣ) : K)) = (normCoord P)⁻¹ := by ext i; simp [u]
    rw [hfun]
  rw [projVanishingIdeal_ptHadamardProd hP V, ← he_eq, ← hG_eq]
  exact isGroebnerBasis_image_rescale_iff m u⁻¹ G (projVanishingIdeal K V)

/-- If `G` is a Gröbner basis of `I(V)` and `P ∉ coordHyperplaneUnion`, then
`hadamardTransform P '' G` is a Gröbner basis of `I(P ⋆ V)`. -/
theorem isGroebnerBasis_hadamardTransform_of_isGroebnerBasis
    (m : MonomialOrder (Fin (n + 1))) {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) {G : Set (MvPolynomial (Fin (n + 1)) K)}
    {V : Set (ℙ K (Fin (n + 1) → K))}
    (hG : m.IsGroebnerBasis G (projVanishingIdeal K V)) :
    m.IsGroebnerBasis (hadamardTransform P '' G) (projVanishingIdeal K (ptHadamardProd P V)) :=
  (isGroebnerBasis_hadamardTransform_iff m hP G V).mpr hG

/-- Indexed family version of Gröbner basis preservation under `hadamardTransform P` for
`P ∉ coordHyperplaneUnion`. -/
theorem isGroebnerBasis_hadamardTransform_range_of_isGroebnerBasis
    (m : MonomialOrder (Fin (n + 1))) {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) {ι : Type*} {f : ι → MvPolynomial (Fin (n + 1)) K}
    {V : Set (ℙ K (Fin (n + 1) → K))}
    (hf : m.IsGroebnerBasis (Set.range f) (projVanishingIdeal K V)) :
    m.IsGroebnerBasis (Set.range fun i ↦ hadamardTransform P (f i))
      (projVanishingIdeal K (ptHadamardProd P V)) := by
  have hrg : (Set.range fun i ↦ hadamardTransform P (f i)) =
      hadamardTransform P '' Set.range f := by
    ext; simp [eq_comm]
  rw [hrg]
  exact isGroebnerBasis_hadamardTransform_of_isGroebnerBasis m hP hf

/-- If `G` is a minimal Gröbner basis of `I(V)` and `P ∉ coordHyperplaneUnion`, then
`hadamardTransform P '' G` is a Gröbner basis of `I(P ⋆ V)` consisting of nonzero elements whose
leading monomials are pairwise non-divisible. -/
theorem hadamardTransform_minimal_properties (m : MonomialOrder (Fin (n + 1)))
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∉ coordHyperplaneUnion)
    {G : Set (MvPolynomial (Fin (n + 1)) K)} {V : Set (ℙ K (Fin (n + 1) → K))}
    (hG : m.IsMinimalGroebnerBasis G (projVanishingIdeal K V)) :
    m.IsGroebnerBasis (hadamardTransform P '' G) (projVanishingIdeal K (ptHadamardProd P V)) ∧
      (∀ g ∈ hadamardTransform P '' G, g ≠ 0) ∧
      ∀ g ∈ hadamardTransform P '' G, ∀ h ∈ hadamardTransform P '' G,
        g ≠ h → ¬ m.degree h ≤ m.degree g := by
  refine ⟨isGroebnerBasis_hadamardTransform_of_isGroebnerBasis m hP hG.isGroebnerBasis, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    have h0 := hG.ne_zero_of_mem hg
    intro hzero
    apply h0
    have hinv := hadamardTransform_invPt_hadamardTransform hP g
    rw [hzero, hadamardTransform_def, map_zero] at hinv
    exact hinv.symm
  · rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩ hne hle
    rw [degree_hadamardTransform m hP g₁, degree_hadamardTransform m hP g₂] at hle
    exact hne (congrArg (hadamardTransform P) (hG.eq_of_degree_le hg₁ hg₂ hle))

/-- Monic normalization of `hadamardTransform P '' G` yields an exact `IsMinimalGroebnerBasis`
of `I(P ⋆ V)` whenever `G` is a minimal Gröbner basis of `I(V)` and
`P ∉ coordHyperplaneUnion`. -/
theorem isMinimalGroebnerBasis_monicNormalize_hadamardTransform
    (m : MonomialOrder (Fin (n + 1))) {P : ℙ K (Fin (n + 1) → K)}
    (hP : P ∉ coordHyperplaneUnion) {G : Set (MvPolynomial (Fin (n + 1)) K)}
    {V : Set (ℙ K (Fin (n + 1) → K))}
    (hG : m.IsMinimalGroebnerBasis G (projVanishingIdeal K V)) :
    m.IsMinimalGroebnerBasis (m.monicNormalize '' (hadamardTransform P '' G))
      (projVanishingIdeal K (ptHadamardProd P V)) := by
  obtain ⟨hgb, hne0, hndiv⟩ := hadamardTransform_minimal_properties m hP hG
  rw [MonomialOrder.isMinimalGroebnerBasis_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [MonomialOrder.isGroebnerBasis_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      rw [MonomialOrder.monicNormalize_def]
      exact (projVanishingIdeal K (ptHadamardProd P V)).mul_mem_left _ (hgb.subset hg)
    · rw [hgb.span_leadingTerm_image]
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨g, hg, rfl⟩
        have hlt : m.leadingTerm g = MvPolynomial.C (m.leadingCoeff g) *
            m.leadingTerm (m.monicNormalize g) := by
          rcases eq_or_ne g 0 with rfl | hg0
          · simp
          · rw [MonomialOrder.leadingTerm_monicNormalize_of_ne_zero hg0,
              MonomialOrder.leadingTerm, MvPolynomial.C_mul_monomial, mul_one]
        rw [SetLike.mem_coe, hlt]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m.monicNormalize g, ⟨g, hg, rfl⟩, rfl⟩)
      · rw [Ideal.span_le]
        rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        rw [SetLike.mem_coe, MonomialOrder.leadingTerm_monicNormalize,
          MonomialOrder.monicNormalize_def]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, hg, rfl⟩)
  · rintro _ ⟨g, hg, rfl⟩
    have hg0 := hne0 g hg
    exact ⟨MonomialOrder.monicNormalize_eq_zero_iff.not.mpr hg0,
      (MonomialOrder.monic_monicNormalize hg0).leadingCoeff_eq_one⟩
  · rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩ hne hle
    rw [MonomialOrder.degree_monicNormalize, MonomialOrder.degree_monicNormalize] at hle
    have hneq : g₁ ≠ g₂ := fun heq ↦ hne (congrArg m.monicNormalize heq)
    exact hndiv g₁ hg₁ g₂ hg₂ hneq hle

end IdealAndGroebner

end Papers.arxiv_2109_09548
