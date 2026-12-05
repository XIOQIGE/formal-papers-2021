module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang,
   "Centers of multilinear forms and applications", arXiv:2110.07915,
   https://arxiv.org/abs/2110.07915, DOI: https://doi.org/10.1016/j.laa.2023.05.012. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07915.AbsoluteIndecomposable
public import Papers.arxiv_2110_07915.PolynomialCenter
public import Papers.arxiv_2110_07915.SymmetricEquivalence

import Mathlib.Analysis.Complex.Polynomial.Basic
import Papers.arxiv_2110_07915.LocalAlgebraUnits

/-!
# Symmetric Equivalence Classification and Donagi's Torelli Theorem

This module completes the classification of symmetric equivalence of `d`-linear maps and forms via
their center algebras and deduces Donagi's Torelli theorem for homogeneous polynomials:

1. **Multi-slot center products and invariance of absolute indecomposability**:
   When `center Θ hd` (`3 ≤ d`) is commutative (for instance when `Θ` is jointly nondegenerate or
   `center Θ hd` is a local ring over a field), applying a tuple `c : Fin d → center Θ hd`
   slot-by-slot equals applying `∏ i, c i` in any single slot `i₀`. Moreover, symmetric equivalence
   over any field preserves both indecomposability and absolute indecomposability.
2. **Symmetric equivalence of absolutely indecomposable and algebraically closed `d`-linear maps**:
   Over a field `k` with `3 ≤ d` and `ringChar k = 0 ∨ (ringChar k).Coprime d`, if `Θ` is
   absolutely indecomposable on a finite-dimensional space `V`, then `Δ` is symmetrically equivalent
   to `Θ` if and only if `Δ` is isomorphic to `(a : k) • Θ` for some `a : kˣ`. Over an algebraically
   closed field `k`, symmetric equivalence coincides with isomorphism (and congruence for forms).
3. **Complex and real classifications**:
   Over `ℂ` (`3 ≤ d`), and over `ℝ` when `3 ≤ d` is odd, two `d`-linear maps on finite-dimensional
   spaces are isomorphic if and only if they are symmetrically equivalent. When `3 ≤ d` is even over
   `ℝ`, symmetrically equivalent `d`-linear maps `Δ` and `Θ` split into binary direct sums
   `Δ ≅ Δ₁ ⊕ Δ₂` and `Θ ≅ Θ₁ ⊕ Θ₂` with `Δ₁ ≅ Θ₁` and `Δ₂ ≅ -Θ₂`.
4. **Donagi's Torelli theorem and sharpness/non-vacuity witnesses**:
   Over an algebraically closed field `k` with `3 ≤ d` and `ringChar k = 0 ∨ d < ringChar k`, any
   two homogeneous polynomials `f, g : MvPolynomial σ k` of degree `d` with the same Jacobian ideal
   are related by an invertible linear change of variables `g = MvPolynomial.linearSubst M.1 f`.
   Intended-domain non-vacuity and hypothesis-sharpness are witnessed on non-proportional smooth
   complex ternary cubics, non-isomorphic rational unary cubics with equal Jacobian ideals, and
   even-degree real `4`-linear forms that are symmetrically equivalent yet not congruent.

## Main declarations

* `IsJointNondegenerate.map_prod_center`, `map_prod_center_of_isLocalRing`
* `IsSymmetricallyEquivalent.isIndecomposable_iff`,
  `IsSymmetricallyEquivalent.isAbsolutelyIndecomposable_iff`
* `isSymmetricallyEquivalentWith_iff_exists_units_smul_isIsomorphicWith`,
  `isFormSymmetricallyEquivalent_iff_exists_units_smul_isCongruent`,
  `isSymmetricallyEquivalent_iff_exists_units_smul_isIsomorphic`
* `isIsomorphicWith_units_smul_iff_of_isAlgClosed`,
  `isSymmetricallyEquivalentWith_iff_isIsomorphicWith`,
  `isFormSymmetricallyEquivalent_iff_isCongruent`,
  `isSymmetricallyEquivalent_iff_isIsomorphic`
* `isIsomorphicWith_iff_isSymmetricallyEquivalentWith_complex`,
  `isCongruent_iff_isFormSymmetricallyEquivalent_complex`,
  `isIsomorphic_iff_isSymmetricallyEquivalent_complex`
* `isIsomorphicWith_iff_isSymmetricallyEquivalentWith_of_odd_real`,
  `isCongruent_iff_isFormSymmetricallyEquivalent_of_odd_real`,
  `isIsomorphic_iff_isSymmetricallyEquivalent_of_odd_real`
* `isIsomorphicWith_or_neg_of_isIndecomposable_of_even_real`,
  `exists_binaryDirectSum_isIsomorphicWith_and_neg_of_even_real`,
  `exists_outerDirectSum_isCongruent_and_neg_of_even_real`,
  `exists_outerDirectSum_isIsomorphic_and_neg_of_even_real`,
  `exists_even_real_isFormSymmetricallyEquivalent_and_not_isCongruent`
* `exists_units_matrix_linearSubst_of_jacobianIdeal_eq`,
  `exists_isUnit_det_linearSubst_of_jacobianIdeal_eq`,
  `donagiTorelli_cubic_complex_witness`,
  `not_exists_linearSubst_of_jacobianIdeal_eq_rat`

## Source correspondence

Corresponds to `main.tex`:
* `\label{sm}` (2) (lines 320, 338–347):
  `isSymmetricallyEquivalentWith_iff_exists_units_smul_isIsomorphicWith`,
  `isFormSymmetricallyEquivalent_iff_exists_units_smul_isCongruent`,
  `isSymmetricallyEquivalent_iff_exists_units_smul_isIsomorphic`,
  `IsSymmetricallyEquivalent.isAbsolutelyIndecomposable_iff`.
* `\label{sm}` (3) (lines 321, 349–350):
  `isSymmetricallyEquivalentWith_iff_isIsomorphicWith`,
  `isFormSymmetricallyEquivalent_iff_isCongruent`,
  `isSymmetricallyEquivalent_iff_isIsomorphic`.
* Complex and real symmetric-equivalence classifications (lines 353–370):
  `isIsomorphicWith_iff_isSymmetricallyEquivalentWith_complex`,
  `isCongruent_iff_isFormSymmetricallyEquivalent_complex`,
  `isIsomorphic_iff_isSymmetricallyEquivalent_complex`,
  `isIsomorphicWith_iff_isSymmetricallyEquivalentWith_of_odd_real`,
  `isCongruent_iff_isFormSymmetricallyEquivalent_of_odd_real`,
  `isIsomorphic_iff_isSymmetricallyEquivalent_of_odd_real`,
  `isIsomorphicWith_or_neg_of_isIndecomposable_of_even_real`,
  `exists_binaryDirectSum_isIsomorphicWith_and_neg_of_even_real`,
  `exists_outerDirectSum_isCongruent_and_neg_of_even_real`,
  `exists_outerDirectSum_isIsomorphic_and_neg_of_even_real`.
* `\label{do}` (lines 111–113, 389–405):
  `exists_units_matrix_linearSubst_of_jacobianIdeal_eq`,
  `exists_isUnit_det_linearSubst_of_jacobianIdeal_eq`.
-/

public section

open scoped Polynomial TensorProduct

universe u

namespace Papers.arxiv_2110_07915

open MvPolynomial

/-! ### 1. Multi-slot center products and symmetric-equivalence invariance -/

section CenterProd

private theorem map_prod_center_aux {k V T : Type*} {d : ℕ} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup T] [Module k T]
    {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d)
    (hmul_comm : ∀ a b : center Θ hd, a * b = b * a)
    (c : Fin d → center Θ hd) (i₀ : Fin d) (w : Fin d → V) :
    let _ : CommRing (center Θ hd) :=
      { __ := (inferInstance : Ring (center Θ hd)), mul_comm := hmul_comm }
    Θ (fun i ↦ (c i : Module.End k V) (w i)) =
      Θ (Function.update w i₀ (((∏ i : Fin d, c i : center Θ hd) : Module.End k V) (w i₀))) := by
  let _ : CommRing (center Θ hd) :=
    { __ := (inferInstance : Ring (center Θ hd)), mul_comm := hmul_comm }
  have hfin : ∀ (s : Finset (Fin d)) (v : Fin d → V),
      Θ (fun r ↦ if r ∈ s then (c r : Module.End k V) (v r) else v r) =
        Θ (Function.update v i₀ (((∏ r ∈ s, c r : center Θ hd) : Module.End k V) (v i₀))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro v
      simp
    | insert j t hj ih =>
      intro v
      have hfun : (fun r ↦ if r ∈ insert j t then (c r : Module.End k V) (v r) else v r) =
          fun r ↦
            if r ∈ t then (c r : Module.End k V) (Function.update v j ((c j).1 (v j)) r)
            else Function.update v j ((c j).1 (v j)) r := by
        ext r
        rcases eq_or_ne r j with rfl | hrj
        · simp [hj]
        · simp [hrj]
      rw [hfun, ih (Function.update v j ((c j).1 (v j))), Finset.prod_insert hj]
      rcases eq_or_ne j i₀ with rfl | hji
      · rw [Function.update_self, Function.update_idem, hmul_comm (c j) (∏ r ∈ t, c r),
          Subalgebra.coe_mul]
        simp only [mul_apply_eq_comp]
      · rw [Function.update_of_ne hji.symm, Function.update_comm hji]
        have hcj : (c j).1 (v j) =
            (c j).1 (Function.update v i₀ (((∏ r ∈ t, c r : center Θ hd)).1 (v i₀)) j) := by
          rw [Function.update_of_ne hji]
        rw [hcj, mem_center_iff.mp (c j).2 j i₀, Function.update_self, Function.update_idem,
          Subalgebra.coe_mul]
        simp only [mul_apply_eq_comp]
  simpa using hfin Finset.univ w

/-- For a jointly nondegenerate `d`-linear map `Θ` (`3 ≤ d`), applying a tuple
`c : Fin d → center Θ hd` slot-by-slot equals applying the product `∏ i, c i` in a single slot
`i₀` (and in particular `b ^ d` when `c` is constant). -/
theorem IsJointNondegenerate.map_prod_center {k V T : Type*} {d : ℕ} [CommRing k]
    [AddCommGroup V] [Module k V] [AddCommGroup T] [Module k T]
    {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d) (hnd : IsJointNondegenerate Θ)
    (c : Fin d → center Θ hd) (i₀ : Fin d) (w : Fin d → V) :
    let _ : CommRing (center Θ hd) := IsJointNondegenerate.commRingCenter hd hnd
    Θ (fun i ↦ (c i : Module.End k V) (w i)) =
      Θ (Function.update w i₀ (((∏ i : Fin d, c i : center Θ hd) : Module.End k V) (w i₀))) :=
  map_prod_center_aux hd (center_mul_comm hd hnd) c i₀ w

/-- Over a field `k`, when `center Θ hd` (`3 ≤ d`) is a local ring, applying a tuple
`c : Fin d → center Θ hd` slot-by-slot equals applying the product `∏ i, c i` in a single slot
`i₀` (and in particular `b ^ d` when `c` is constant). -/
theorem map_prod_center_of_isLocalRing {k V T : Type*} {d : ℕ} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup T] [Module k T]
    {Θ : (Fin d → V) →ₘₗ[k] T} (hd : 3 ≤ d) (hloc : IsLocalRing (center Θ hd))
    (c : Fin d → center Θ hd) (i₀ : Fin d) (w : Fin d → V) :
    let _ : CommRing (center Θ hd) := commRingCenterOfIsLocalRing hd hloc
    Θ (fun i ↦ (c i : Module.End k V) (w i)) =
      Θ (Function.update w i₀ (((∏ i : Fin d, c i : center Θ hd) : Module.End k V) (w i₀))) :=
  map_prod_center_aux hd (mul_comm_of_isLocalRing_center hd hloc) c i₀ w

end CenterProd

section AbsoluteIndecomposableTransfer

private theorem IsSymmetricallyEquivalent.baseChange {k U V S T : Type*} {d : ℕ}
    [CommSemiring k] [AddCommMonoid U] [Module k U] [AddCommMonoid V] [Module k V]
    [AddCommMonoid S] [Module k S] [AddCommMonoid T] [Module k T]
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
    (h : IsSymmetricallyEquivalent Δ Θ) (A : Type*) [CommSemiring A] [Algebra k A] :
    IsSymmetricallyEquivalent (Δ.baseChange A) (Θ.baseChange A) := by
  obtain ⟨φ, ψ, hφ⟩ := h
  refine ⟨fun i ↦ (φ i).baseChange k A U V, ψ.baseChange k A S T, fun σ ↦ ?_⟩
  have hcomp : ψ.toLinearMap.compMultilinearMap Δ =
      Θ.compLinearMap (fun i ↦ (φ (σ i)).toLinearMap) := by
    ext u
    exact hφ σ u
  have hbc := congrArg (MultilinearMap.baseChange A) hcomp
  rw [← MultilinearMap.baseChange_compMultilinearMap,
    ← MultilinearMap.baseChange_compLinearMap] at hbc
  intro u
  exact DFunLike.congr_fun hbc u

private theorem isIndecomposable_of_isSymmetricallyEquivalent_aux {k U V S T : Type*} {d : ℕ}
    [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T] (hd : 3 ≤ d)
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
    (h : IsSymmetricallyEquivalent Δ Θ) (hΔ : IsIndecomposable Δ) :
    IsIndecomposable Θ := by
  rcases hΔ.isJointNondegenerate_or_eq_zero_and_finrank_eq_one (by omega) with hndΔ | ⟨_, hdim1⟩
  · have hndΘ : IsJointNondegenerate Θ := (h.isJointNondegenerate_iff (by omega)).mp hndΔ
    obtain ⟨φ, ψ, hφ⟩ := h
    let ev : center Δ hd ≃ₐ[k] center Θ hd :=
      centerEquivOfSymmetricallyEquivalent hd hndΔ hndΘ hφ
    obtain ⟨hntΔ, hidemΔ⟩ :=
      (isIndecomposable_iff_nontrivial_and_forall_isIdempotentElem_center hd).mp hΔ
    refine (isIndecomposable_iff_nontrivial_and_forall_isIdempotentElem_center hd).mpr
      ⟨ev.toEquiv.nontrivial_congr.mp hntΔ, fun e he ↦ ?_⟩
    rcases hidemΔ (ev.symm e) (he.map ev.symm.toRingEquiv) with h0 | h1
    · exact Or.inl (ev.symm.injective (h0.trans (_root_.map_zero ev.symm).symm))
    · exact Or.inr (ev.symm.injective (h1.trans (_root_.map_one ev.symm).symm))
  · obtain ⟨φ, _, _⟩ := h
    have hdimV : Module.finrank k V = 1 :=
      ((φ ⟨0, by omega⟩).symm.finrank_eq).trans hdim1
    exact isIndecomposable_of_finrank_eq_one Θ hdimV

/-- Over a field `k` (`3 ≤ d`), symmetrically equivalent `d`-linear maps are simultaneously
indecomposable or not. -/
theorem IsSymmetricallyEquivalent.isIndecomposable_iff {k U V S T : Type*} {d : ℕ}
    [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T] (hd : 3 ≤ d)
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
    (h : IsSymmetricallyEquivalent Δ Θ) :
    IsIndecomposable Δ ↔ IsIndecomposable Θ :=
  ⟨isIndecomposable_of_isSymmetricallyEquivalent_aux hd h,
    isIndecomposable_of_isSymmetricallyEquivalent_aux hd h.symm⟩

/-- Over a field `k` (`3 ≤ d`), symmetrically equivalent `d`-linear maps are simultaneously
absolutely indecomposable or not. -/
theorem IsSymmetricallyEquivalent.isAbsolutelyIndecomposable_iff
    {k : Type u} {U V S T : Type*} {d : ℕ}
    [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T] (hd : 3 ≤ d)
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
    (h : IsSymmetricallyEquivalent Δ Θ) :
    IsAbsolutelyIndecomposable Δ ↔ IsAbsolutelyIndecomposable Θ := by
  rw [isAbsolutelyIndecomposable_def Δ, isAbsolutelyIndecomposable_def Θ]
  exact forall_congr' fun k' ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    (h.baseChange k').isIndecomposable_iff hd

end AbsoluteIndecomposableTransfer

/-! ### 2. Symmetric equivalence of absolutely indecomposable and algebraically closed maps -/

section SharedHelpers

private def centerUnitLinearEquiv {k V T : Type*} {d : ℕ} [CommSemiring k]
    [AddCommMonoid V] [Module k V] [AddCommMonoid T] [Module k T]
    {Θ : (Fin d → V) →ₘₗ[k] T} {hd : 3 ≤ d} (b : (center Θ hd)ˣ) : V ≃ₗ[k] V where
  toLinearMap := (b : center Θ hd).1
  invFun := ((b⁻¹ : (center Θ hd)ˣ) : center Θ hd).1
  left_inv v := DFunLike.congr_fun (congrArg Subtype.val b.inv_mul) v
  right_inv v := DFunLike.congr_fun (congrArg Subtype.val b.mul_inv) v

private def unitsSmulEquiv {k U V : Type*} [CommSemiring k] [AddCommMonoid U] [Module k U]
    [AddCommMonoid V] [Module k V] (c : kˣ) (φ : U ≃ₗ[k] V) : U ≃ₗ[k] V where
  toLinearMap := (c : k) • φ.toLinearMap
  invFun v := (↑c⁻¹ : k) • φ.symm v
  left_inv u := by simp [smul_smul]
  right_inv v := by simp [smul_smul]

private theorem isIsomorphicWith_smul_of_prod_slotRatio_eq {k U V S T : Type*} {d : ℕ}
    [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    {ψ : S ≃ₗ[k] T} {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
    {φ : Fin d → (U ≃ₗ[k] V)} (hd : 3 ≤ d) (hloc : IsLocalRing (center Θ hd))
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) (u : Fin d → U), ψ (Δ u) = Θ (fun i ↦ φ (σ i) (u i)))
    (s : k) (b : (center Θ hd)ˣ)
    (hb :
      let _ : CommRing (center Θ hd) := commRingCenterOfIsLocalRing hd hloc
      ((∏ i : Fin d, slotRatioCenterUnit hd hφ i ⟨0, by omega⟩ : (center Θ hd)ˣ) :
        center Θ hd) = algebraMap k (center Θ hd) s * (b : center Θ hd) ^ d) :
    IsIsomorphicWith ψ Δ (s • Θ) := by
  let _ : CommRing (center Θ hd) := commRingCenterOfIsLocalRing hd hloc
  let i₀ : Fin d := ⟨0, by omega⟩
  let c : Fin d → (center Θ hd)ˣ := fun i ↦ slotRatioCenterUnit hd hφ i i₀
  refine ⟨(φ i₀).trans (centerUnitLinearEquiv b), fun u ↦ ?_⟩
  let w : Fin d → V := fun i ↦ φ i₀ (u i)
  have h1 : ψ (Δ u) = Θ (fun i ↦ ((c i : center Θ hd) : Module.End k V) (w i)) := by
    rw [hφ 1 u]
    refine congrArg Θ (funext fun i ↦ ?_)
    change φ i (u i) = (((slotRatioCenterUnit hd hφ i i₀ : (center Θ hd)ˣ) : center Θ hd) :
      Module.End k V) (φ i₀ (u i))
    rw [slotRatioCenterUnit_apply, LinearEquiv.symm_apply_apply]
  have hprod_coe : (∏ i : Fin d, (c i : center Θ hd)) =
      ((∏ i : Fin d, c i : (center Θ hd)ˣ) : center Θ hd) :=
    (_root_.map_prod (Units.coeHom (center Θ hd)) c Finset.univ).symm
  have hact :
      (((∏ i : Fin d, c i : (center Θ hd)ˣ) : center Θ hd) : Module.End k V) (w i₀) =
        s • (((b : center Θ hd) ^ d : center Θ hd) : Module.End k V) (w i₀) := by
    have hval := DFunLike.congr_fun (congrArg Subtype.val hb) (w i₀)
    simpa [Algebra.algebraMap_eq_smul_one] using hval
  rw [h1, map_prod_center_of_isLocalRing hd hloc (fun i ↦ (c i : center Θ hd)) i₀ w,
    hprod_coe, hact, Θ.map_update_smul, ← map_pow_mem_center hd (b : center Θ hd) i₀ w,
    smul_apply]
  rfl

private theorem isIsomorphicWith_of_indecomposable_step {k U V S T : Type*} {d : ℕ}
    [Field k] [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    (hd : 3 ≤ d) {ψ : S ≃ₗ[k] T} {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
    (h : IsSymmetricallyEquivalentWith ψ Δ Θ)
    (hstep : ∀ (W_U : Submodule k U) (W_V : Submodule k V),
      IsIndecomposable (restrictSubmodule Θ W_V) →
      IsSymmetricallyEquivalentWith ψ (restrictSubmodule Δ W_U) (restrictSubmodule Θ W_V) →
      IsIsomorphicWith ψ (restrictSubmodule Δ W_U) (restrictSubmodule Θ W_V)) :
    IsIsomorphicWith ψ Δ Θ := by
  obtain ⟨r, W_U, W_V, e₀, eU, eV, hΔ_eq, hΘ_eq, _, hindV, hsym⟩ :=
    exists_zero_and_indecomposable_decomposition_of_isSymmetricallyEquivalentWith hd h
  have hiso0 : IsIsomorphicWith ψ
      (0 : (Fin d → jointRadical Δ) →ₘₗ[k] S) (0 : (Fin d → jointRadical Θ) →ₘₗ[k] T) :=
    ⟨e₀, fun _ ↦ by simp⟩
  have hiso_pi : IsIsomorphicWith ψ
      (piDirectSum (fun i ↦ W_U i) (fun i ↦ restrictSubmodule Δ (W_U i)))
      (piDirectSum (fun i ↦ W_V i) (fun i ↦ restrictSubmodule Θ (W_V i))) :=
    IsIsomorphicWith.piDirectSum fun i ↦ hstep (W_U i) (W_V i) (hindV i).1 (hsym i)
  obtain ⟨φ_mid, hφ_mid⟩ := hiso0.outerDirectSum hiso_pi
  refine ⟨eU.symm.trans (φ_mid.trans eV), fun u ↦ ?_⟩
  have hu : ψ ((Δ.compLinearMap fun _ ↦ eU.toLinearMap) (fun s ↦ eU.symm (u s))) =
      (Θ.compLinearMap fun _ ↦ eV.toLinearMap) (fun s ↦ φ_mid (eU.symm (u s))) := by
    rw [hΔ_eq, hΘ_eq]
    exact hφ_mid (fun s ↦ eU.symm (u s))
  simpa [MultilinearMap.compLinearMap_apply] using hu

end SharedHelpers

section AbsolutelyIndecomposableField

variable {k U V S T : Type*} {d : ℕ} [Field k]
  [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]

/-- Over a field `k` with `3 ≤ d` and `ringChar k = 0 ∨ (ringChar k).Coprime d`, if `Θ` is an
absolutely indecomposable `d`-linear map on a finite-dimensional space `V`, then `Δ` is
symmetrically equivalent to `Θ` with respect to `ψ` if and only if `Δ` is isomorphic with respect
to `ψ` to `(a : k) • Θ` for some `a : kˣ`. -/
theorem isSymmetricallyEquivalentWith_iff_exists_units_smul_isIsomorphicWith
    (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d)
    {ψ : S ≃ₗ[k] T} {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
    (hΘ : IsAbsolutelyIndecomposable Θ) :
    IsSymmetricallyEquivalentWith ψ Δ Θ ↔
      ∃ a : kˣ, IsIsomorphicWith ψ Δ ((a : k) • Θ) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨a, ha⟩ ↦
    isSymmetricallyEquivalentWith_of_isIsomorphicWith_units_smul (by omega) a ha⟩
  have hloc : IsLocalRing (center Θ hd) :=
    (isIndecomposable_iff_isLocalRing_center Θ hd).mp hΘ.isIndecomposable
  let _ : CommRing (center Θ hd) := commRingCenterOfIsLocalRing hd hloc
  obtain ⟨a, b, hab⟩ := hΘ.exists_eq_units_map_mul_pow_center hd hchar
    (∏ i : Fin d, slotRatioCenterUnit hd hφ i ⟨0, by omega⟩)
  refine ⟨a, isIsomorphicWith_smul_of_prod_slotRatio_eq hd hloc hφ (a : k) b ?_⟩
  have hval := congrArg Units.val hab
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using hval

/-- Fixed-target specialization: over a field `k` with `3 ≤ d` and
`ringChar k = 0 ∨ (ringChar k).Coprime d`, if `Θ` is absolutely indecomposable on
finite-dimensional `V`, then `IsFormSymmetricallyEquivalent Δ Θ` holds if and only if `Δ` is
congruent to `(a : k) • Θ` for some `a : kˣ`. -/
theorem isFormSymmetricallyEquivalent_iff_exists_units_smul_isCongruent
    (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d)
    {Δ : (Fin d → U) →ₘₗ[k] T} {Θ : (Fin d → V) →ₘₗ[k] T}
    (hΘ : IsAbsolutelyIndecomposable Θ) :
    IsFormSymmetricallyEquivalent Δ Θ ↔ ∃ a : kˣ, IsCongruent Δ ((a : k) • Θ) := by
  rw [isFormSymmetricallyEquivalent_iff_with_refl]
  simp_rw [isCongruent_iff_with_refl]
  exact isSymmetricallyEquivalentWith_iff_exists_units_smul_isIsomorphicWith hd hchar hΘ

/-- Variable-target specialization: over a field `k` with `3 ≤ d` and
`ringChar k = 0 ∨ (ringChar k).Coprime d`, if `Θ` is absolutely indecomposable on
finite-dimensional `V`, then `IsSymmetricallyEquivalent Δ Θ` holds if and only if `Δ` is isomorphic
to `(a : k) • Θ` for some `a : kˣ`. -/
theorem isSymmetricallyEquivalent_iff_exists_units_smul_isIsomorphic
    (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d)
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T}
    (hΘ : IsAbsolutelyIndecomposable Θ) :
    IsSymmetricallyEquivalent Δ Θ ↔ ∃ a : kˣ, IsIsomorphic Δ ((a : k) • Θ) := by
  rw [isSymmetricallyEquivalent_iff_exists_with]
  simp_rw [isSymmetricallyEquivalentWith_iff_exists_units_smul_isIsomorphicWith hd hchar hΘ,
    isIsomorphic_iff_exists_with]
  exact exists_comm

end AbsolutelyIndecomposableField

section AlgClosedField

/-- Over an algebraically closed field `k` (`1 ≤ d`), scaling `Θ` by any unit `a : kˣ` does not
change `IsIsomorphicWith ψ Δ`. -/
theorem isIsomorphicWith_units_smul_iff_of_isAlgClosed {k U V S T : Type*} {d : ℕ}
    [Field k] [IsAlgClosed k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
    (hd : 1 ≤ d) (a : kˣ) {ψ : S ≃ₗ[k] T}
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsIsomorphicWith ψ Δ ((a : k) • Θ) ↔ IsIsomorphicWith ψ Δ Θ := by
  have hd0 : 0 < d := by omega
  have hdeg : (Polynomial.X ^ d - Polynomial.C (a : k)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hd0 (a : k), ne_eq, Nat.cast_eq_zero]
    exact hd0.ne'
  obtain ⟨b₀, hb₀⟩ := IsAlgClosed.exists_root (Polynomial.X ^ d - Polynomial.C (a : k)) hdeg
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hb₀
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ a.ne_zero (by rw [← hb₀, h0, zero_pow hd0.ne'])
  let b : kˣ := Units.mk0 b₀ hb₀_ne
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨unitsSmulEquiv b φ, fun u ↦ ?_⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨unitsSmulEquiv b⁻¹ φ, fun u ↦ ?_⟩⟩
  · change ψ (Δ u) = Θ (fun i ↦ (b : k) • φ (u i))
    rw [Θ.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change ψ (Δ u) = b₀ ^ d • Θ (fun i ↦ φ (u i))
    rw [hb₀, hφ u, smul_apply]
  · rw [smul_apply]
    change ψ (Δ u) = (a : k) • Θ (fun i ↦ (↑b⁻¹ : k) • φ (u i))
    rw [Θ.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      RingHom.id_apply, smul_smul]
    have hinv : (a : k) * (↑b⁻¹ : k) ^ d = 1 := by
      rw [Units.val_inv_eq_inv_val, inv_pow]
      change (a : k) * (b₀ ^ d)⁻¹ = 1
      rw [hb₀, mul_inv_cancel₀ a.ne_zero]
    rw [hinv, one_smul, hφ u]

variable {k U V S T : Type*} {d : ℕ} [Field k] [IsAlgClosed k]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]

/-- Over an algebraically closed field `k` with `3 ≤ d` and
`ringChar k = 0 ∨ (ringChar k).Coprime d`, two `d`-linear maps on finite-dimensional vector spaces
are symmetrically equivalent with respect to `ψ` if and only if they are isomorphic with respect to
`ψ`. -/
theorem isSymmetricallyEquivalentWith_iff_isIsomorphicWith
    (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d)
    {ψ : S ≃ₗ[k] T} {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsSymmetricallyEquivalentWith ψ Δ Θ ↔ IsIsomorphicWith ψ Δ Θ := by
  refine ⟨fun h ↦ isIsomorphicWith_of_indecomposable_step hd h fun W_U W_V hindV hsym ↦ ?_,
    IsIsomorphicWith.isSymmetricallyEquivalentWith⟩
  have habs : IsAbsolutelyIndecomposable (restrictSubmodule Θ W_V) :=
    (isAbsolutelyIndecomposable_iff_isIndecomposable_of_isAlgClosed _ hd).mpr hindV
  obtain ⟨a, ha⟩ :=
    (isSymmetricallyEquivalentWith_iff_exists_units_smul_isIsomorphicWith hd hchar habs).mp hsym
  exact (isIsomorphicWith_units_smul_iff_of_isAlgClosed (by omega) a).mp ha

/-- Over an algebraically closed field `k` with `3 ≤ d` and
`ringChar k = 0 ∨ (ringChar k).Coprime d`, fixed-target symmetric equivalence and congruence of
`d`-linear maps on finite-dimensional spaces coincide. -/
theorem isFormSymmetricallyEquivalent_iff_isCongruent
    (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d)
    {Δ : (Fin d → U) →ₘₗ[k] T} {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsFormSymmetricallyEquivalent Δ Θ ↔ IsCongruent Δ Θ := by
  rw [isFormSymmetricallyEquivalent_iff_with_refl, isCongruent_iff_with_refl]
  exact isSymmetricallyEquivalentWith_iff_isIsomorphicWith hd hchar

/-- Over an algebraically closed field `k` with `3 ≤ d` and
`ringChar k = 0 ∨ (ringChar k).Coprime d`, two `d`-linear maps on finite-dimensional spaces are
symmetrically equivalent if and only if they are isomorphic. -/
theorem isSymmetricallyEquivalent_iff_isIsomorphic
    (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d)
    {Δ : (Fin d → U) →ₘₗ[k] S} {Θ : (Fin d → V) →ₘₗ[k] T} :
    IsSymmetricallyEquivalent Δ Θ ↔ IsIsomorphic Δ Θ := by
  rw [isSymmetricallyEquivalent_iff_exists_with, isIsomorphic_iff_exists_with]
  exact exists_congr fun ψ ↦ isSymmetricallyEquivalentWith_iff_isIsomorphicWith hd hchar

end AlgClosedField

/-! ### 3. Complex and real classifications -/

section ComplexClassification

variable {U V S T : Type*} {d : ℕ}
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]

/-- Over `ℂ` (`3 ≤ d`), two `d`-linear maps on finite-dimensional spaces are isomorphic with
respect to `ψ` if and only if they are symmetrically equivalent with respect to `ψ`. -/
theorem isIsomorphicWith_iff_isSymmetricallyEquivalentWith_complex
    (hd : 3 ≤ d) {ψ : S ≃ₗ[ℂ] T} {Δ : (Fin d → U) →ₘₗ[ℂ] S} {Θ : (Fin d → V) →ₘₗ[ℂ] T} :
    IsIsomorphicWith ψ Δ Θ ↔ IsSymmetricallyEquivalentWith ψ Δ Θ :=
  (isSymmetricallyEquivalentWith_iff_isIsomorphicWith hd (Or.inl (ringChar.eq ℂ 0))).symm

/-- Over `ℂ` (`3 ≤ d`), two `d`-linear maps with common target `T` on finite-dimensional spaces are
congruent if and only if they are symmetrically equivalent with fixed target. -/
theorem isCongruent_iff_isFormSymmetricallyEquivalent_complex
    (hd : 3 ≤ d) {Δ : (Fin d → U) →ₘₗ[ℂ] T} {Θ : (Fin d → V) →ₘₗ[ℂ] T} :
    IsCongruent Δ Θ ↔ IsFormSymmetricallyEquivalent Δ Θ :=
  (isFormSymmetricallyEquivalent_iff_isCongruent hd (Or.inl (ringChar.eq ℂ 0))).symm

/-- Over `ℂ` (`3 ≤ d`), two `d`-linear maps on finite-dimensional spaces are isomorphic if and only
if they are symmetrically equivalent. -/
theorem isIsomorphic_iff_isSymmetricallyEquivalent_complex
    (hd : 3 ≤ d) {Δ : (Fin d → U) →ₘₗ[ℂ] S} {Θ : (Fin d → V) →ₘₗ[ℂ] T} :
    IsIsomorphic Δ Θ ↔ IsSymmetricallyEquivalent Δ Θ :=
  (isSymmetricallyEquivalent_iff_isIsomorphic hd (Or.inl (ringChar.eq ℂ 0))).symm

end ComplexClassification

section RealOddClassification

variable {U V S T : Type*} {d : ℕ}
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℝ T]

/-- Over `ℝ`, when `3 ≤ d` and `d` is odd, two `d`-linear maps on finite-dimensional spaces are
isomorphic with respect to `ψ` if and only if they are symmetrically equivalent with respect to
`ψ`. -/
theorem isIsomorphicWith_iff_isSymmetricallyEquivalentWith_of_odd_real
    (hd : 3 ≤ d) (hodd : Odd d) {ψ : S ≃ₗ[ℝ] T}
    {Δ : (Fin d → U) →ₘₗ[ℝ] S} {Θ : (Fin d → V) →ₘₗ[ℝ] T} :
    IsIsomorphicWith ψ Δ Θ ↔ IsSymmetricallyEquivalentWith ψ Δ Θ := by
  refine ⟨IsIsomorphicWith.isSymmetricallyEquivalentWith,
    fun h ↦ isIsomorphicWith_of_indecomposable_step hd h fun W_U W_V hindV ⟨φ, hφ⟩ ↦ ?_⟩
  let Θ' := restrictSubmodule Θ W_V
  have hloc : IsLocalRing (center Θ' hd) :=
    (isIndecomposable_iff_isLocalRing_center Θ' hd).mp hindV
  let _ : CommRing (center Θ' hd) := commRingCenterOfIsLocalRing hd hloc
  have _ : IsLocalRing (center Θ' hd) := hloc
  have _ : FiniteDimensional ℝ (center Θ' hd) :=
    inferInstanceAs (Module.Finite ℝ (center Θ' hd).toSubmodule)
  obtain ⟨b, hb⟩ := exists_pow_eq_of_odd_real hodd
    (∏ i : Fin d, slotRatioCenterUnit hd hφ i ⟨0, by omega⟩)
  have hiso1 : IsIsomorphicWith ψ (restrictSubmodule Δ W_U) ((1 : ℝ) • Θ') :=
    isIsomorphicWith_smul_of_prod_slotRatio_eq hd hloc hφ 1 b <| by
      rw [map_one, one_mul, ← Units.val_pow_eq_pow_val, hb]
  simpa only [one_smul] using hiso1

/-- Over `ℝ`, when `3 ≤ d` and `d` is odd, two `d`-linear maps with common target `T` on
finite-dimensional spaces are congruent if and only if they are symmetrically equivalent with fixed
target. -/
theorem isCongruent_iff_isFormSymmetricallyEquivalent_of_odd_real
    (hd : 3 ≤ d) (hodd : Odd d) {Δ : (Fin d → U) →ₘₗ[ℝ] T} {Θ : (Fin d → V) →ₘₗ[ℝ] T} :
    IsCongruent Δ Θ ↔ IsFormSymmetricallyEquivalent Δ Θ := by
  rw [isCongruent_iff_with_refl, isFormSymmetricallyEquivalent_iff_with_refl]
  exact isIsomorphicWith_iff_isSymmetricallyEquivalentWith_of_odd_real hd hodd

/-- Over `ℝ`, when `3 ≤ d` and `d` is odd, two `d`-linear maps on finite-dimensional spaces are
isomorphic if and only if they are symmetrically equivalent. -/
theorem isIsomorphic_iff_isSymmetricallyEquivalent_of_odd_real
    (hd : 3 ≤ d) (hodd : Odd d) {Δ : (Fin d → U) →ₘₗ[ℝ] S} {Θ : (Fin d → V) →ₘₗ[ℝ] T} :
    IsIsomorphic Δ Θ ↔ IsSymmetricallyEquivalent Δ Θ := by
  rw [isIsomorphic_iff_exists_with, isSymmetricallyEquivalent_iff_exists_with]
  exact exists_congr fun ψ ↦
    isIsomorphicWith_iff_isSymmetricallyEquivalentWith_of_odd_real hd hodd

end RealOddClassification

section RealEvenClassification

/-- Over `ℝ`, when `3 ≤ d` is even and `Θ` is indecomposable on a finite-dimensional space `V`,
symmetric equivalence between `Δ` and `Θ` with respect to `ψ` implies that `Δ` is isomorphic with
respect to `ψ` to either `Θ` or `-Θ`. -/
theorem isIsomorphicWith_or_neg_of_isIndecomposable_of_even_real
    {U V S T : Type*} {d : ℕ} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℝ T]
    (hd : 3 ≤ d) (heven : Even d) {ψ : S ≃ₗ[ℝ] T}
    {Δ : (Fin d → U) →ₘₗ[ℝ] S} {Θ : (Fin d → V) →ₘₗ[ℝ] T}
    (hΘ : IsIndecomposable Θ) (h : IsSymmetricallyEquivalentWith ψ Δ Θ) :
    IsIsomorphicWith ψ Δ Θ ∨ IsIsomorphicWith ψ Δ (-Θ) := by
  obtain ⟨φ, hφ⟩ := h
  have hloc : IsLocalRing (center Θ hd) :=
    (isIndecomposable_iff_isLocalRing_center Θ hd).mp hΘ
  let _ : CommRing (center Θ hd) := commRingCenterOfIsLocalRing hd hloc
  have _ : IsLocalRing (center Θ hd) := hloc
  have _ : FiniteDimensional ℝ (center Θ hd) :=
    inferInstanceAs (Module.Finite ℝ (center Θ hd).toSubmodule)
  let u : (center Θ hd)ˣ := ∏ i : Fin d, slotRatioCenterUnit hd hφ i ⟨0, by omega⟩
  rcases exists_pow_eq_or_neg_of_even_real (by omega) heven u with ⟨b, hb⟩ | ⟨b, hb⟩
  · left
    have hiso := isIsomorphicWith_smul_of_prod_slotRatio_eq hd hloc hφ 1 b <| by
      rw [map_one, one_mul, ← Units.val_pow_eq_pow_val, hb]
    simpa only [one_smul] using hiso
  · right
    have hiso := isIsomorphicWith_smul_of_prod_slotRatio_eq hd hloc hφ (-1) b <| by
      rw [map_neg, map_one, neg_one_mul, ← Units.val_pow_eq_pow_val, hb, Units.val_neg, neg_neg]
    simpa only [neg_one_smul] using hiso

section ModelGrouping

private def posSubmodule {r : ℕ} (R₀ : Type*) (W : Fin r → Type*) [AddCommGroup R₀] [Module ℝ R₀]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)] (P : Fin r → Prop) :
    Submodule ℝ (R₀ × (∀ i : Fin r, W i)) where
  carrier := {x | ∀ i : Fin r, ¬ P i → x.2 i = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' c _ hx i hi := by simp [hx i hi]

private def negSubmodule {r : ℕ} (R₀ : Type*) (W : Fin r → Type*) [AddCommGroup R₀] [Module ℝ R₀]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)] (P : Fin r → Prop) :
    Submodule ℝ (R₀ × (∀ i : Fin r, W i)) where
  carrier := {x | x.1 = 0 ∧ ∀ i : Fin r, P i → x.2 i = 0}
  zero_mem' := ⟨rfl, fun _ _ ↦ rfl⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], fun i hi ↦ by simp [hx.2 i hi, hy.2 i hi]⟩
  smul_mem' c _ hx := ⟨by simp [hx.1], fun i hi ↦ by simp [hx.2 i hi]⟩

private theorem isBinaryDirectSum_pos_neg {r d : ℕ} {R₀ P_cod : Type*} {W : Fin r → Type*}
    [AddCommGroup R₀] [Module ℝ R₀] [AddCommGroup P_cod] [Module ℝ P_cod]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (Ξ : ∀ i : Fin r, (Fin d → W i) →ₘₗ[ℝ] P_cod) (P : Fin r → Prop) :
    IsBinaryDirectSum (outerDirectSum (0 : (Fin d → R₀) →ₘₗ[ℝ] P_cod) (piDirectSum W Ξ))
      (posSubmodule R₀ W P) (negSubmodule R₀ W P) := by
  classical
  refine ⟨⟨Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩, fun v ⟨s₁, s₂, hs₁, hs₂⟩ ↦ ?_⟩
  · refine Prod.ext hx₂.1 (funext fun i ↦ ?_)
    by_cases hP : P i
    · exact hx₂.2 i hP
    · exact hx₁ i hP
  · let x₁ : R₀ × (∀ i : Fin r, W i) := (x.1, fun i ↦ if P i then x.2 i else 0)
    let x₂ : R₀ × (∀ i : Fin r, W i) := (0, fun i ↦ if P i then 0 else x.2 i)
    have hx₁ : x₁ ∈ posSubmodule R₀ W P := fun i hi ↦ by simp [x₁, hi]
    have hx₂ : x₂ ∈ negSubmodule R₀ W P := ⟨rfl, fun i hi ↦ by simp [x₂, hi]⟩
    have hsum : x₁ + x₂ = x := Prod.ext (add_zero x.1) (funext fun i ↦ by
      by_cases hP : P i <;> simp [x₁, x₂, hP])
    exact hsum ▸ Submodule.add_mem_sup hx₁ hx₂
  · rw [outerDirectSum_apply, zero_apply, zero_add, piDirectSum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hP : P i
    · exact (Ξ i).map_coord_zero s₂ (hs₂.2 i hP)
    · exact (Ξ i).map_coord_zero s₁ (hs₁ i hP)

private noncomputable def posSubmoduleEquiv {r : ℕ} (R₀ : Type*) (W : Fin r → Type*)
    [AddCommGroup R₀] [Module ℝ R₀] [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (P : Fin r → Prop) :
    (R₀ × (∀ i : {i : Fin r // P i}, W i.1)) ≃ₗ[ℝ] posSubmodule R₀ W P := by
  classical
  exact
    { toFun := fun y ↦ ⟨(y.1, fun i ↦ if hP : P i then y.2 ⟨i, hP⟩ else 0),
        fun i hi ↦ by simp [hi]⟩
      invFun := fun x ↦ (x.1.1, fun i ↦ x.1.2 i.1)
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| Prod.ext rfl <| funext fun i ↦ by
        by_cases hP : P i <;> simp [hP]
      map_smul' := fun c y ↦ Subtype.ext <| Prod.ext rfl <| funext fun i ↦ by
        by_cases hP : P i <;> simp [hP]
      left_inv := fun y ↦ Prod.ext rfl <| funext fun ⟨i, hP⟩ ↦ by simp [hP]
      right_inv := fun x ↦ Subtype.ext <| Prod.ext rfl <| funext fun i ↦ by
        by_cases hP : P i
        · simp [hP]
        · simp [hP, x.2 i hP] }

private theorem posSubmoduleEquiv_snd_of_pos {r : ℕ} {R₀ : Type*} {W : Fin r → Type*}
    [AddCommGroup R₀] [Module ℝ R₀] [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    {P : Fin r → Prop} (y : R₀ × (∀ i : {i : Fin r // P i}, W i.1))
    (i : Fin r) (hP : P i) :
    ((posSubmoduleEquiv R₀ W P y : posSubmodule R₀ W P) : R₀ × (∀ j : Fin r, W j)).2 i =
      y.2 ⟨i, hP⟩ :=
  congrArg (fun z : R₀ × (∀ j : {j : Fin r // P j}, W j.1) ↦ z.2 ⟨i, hP⟩)
    ((posSubmoduleEquiv R₀ W P).symm_apply_apply y)

private noncomputable def negSubmoduleEquiv {r : ℕ} (R₀ : Type*) (W : Fin r → Type*)
    [AddCommGroup R₀] [Module ℝ R₀] [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (P : Fin r → Prop) :
    (∀ i : {i : Fin r // ¬ P i}, W i.1) ≃ₗ[ℝ] negSubmodule R₀ W P := by
  classical
  exact
    { toFun := fun y ↦ ⟨(0, fun i ↦ if hP : P i then 0 else y ⟨i, hP⟩),
        rfl, fun i hi ↦ by simp [hi]⟩
      invFun := fun x ↦ fun i ↦ x.1.2 i.1
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| Prod.ext (add_zero 0).symm <| funext fun i ↦ by
        by_cases hP : P i <;> simp [hP]
      map_smul' := fun c y ↦ Subtype.ext <| Prod.ext (smul_zero c).symm <| funext fun i ↦ by
        by_cases hP : P i <;> simp [hP]
      left_inv := fun y ↦ funext fun ⟨i, hnP⟩ ↦ by simp [hnP]
      right_inv := fun x ↦ Subtype.ext <| Prod.ext x.2.1.symm <| funext fun i ↦ by
        by_cases hP : P i
        · simp [hP, x.2.2 i hP]
        · simp [hP] }

private theorem negSubmoduleEquiv_snd_of_neg {r : ℕ} {R₀ : Type*} {W : Fin r → Type*}
    [AddCommGroup R₀] [Module ℝ R₀] [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    {P : Fin r → Prop} (y : ∀ i : {i : Fin r // ¬ P i}, W i.1)
    (i : Fin r) (hnP : ¬ P i) :
    ((negSubmoduleEquiv R₀ W P y : negSubmodule R₀ W P) : R₀ × (∀ j : Fin r, W j)).2 i =
      y ⟨i, hnP⟩ :=
  congrFun ((negSubmoduleEquiv R₀ W P).symm_apply_apply y) ⟨i, hnP⟩

private theorem restrict_posSubmodule_comp {r d : ℕ} {R₀ P_cod : Type*} {W : Fin r → Type*}
    [AddCommGroup R₀] [Module ℝ R₀] [AddCommGroup P_cod] [Module ℝ P_cod]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)] (hd : 1 ≤ d)
    (Ξ : ∀ i : Fin r, (Fin d → W i) →ₘₗ[ℝ] P_cod) (P : Fin r → Prop) [DecidablePred P] :
    (restrictSubmodule (outerDirectSum (0 : (Fin d → R₀) →ₘₗ[ℝ] P_cod) (piDirectSum W Ξ))
        (posSubmodule R₀ W P)).compLinearMap (fun _ ↦ (posSubmoduleEquiv R₀ W P).toLinearMap) =
      outerDirectSum (0 : (Fin d → R₀) →ₘₗ[ℝ] P_cod)
        (piDirectSum (fun i : {i : Fin r // P i} ↦ W i.1) (fun i ↦ Ξ i.1)) := by
  ext v
  simp only [MultilinearMap.compLinearMap_apply, LinearEquiv.coe_coe, restrictSubmodule_apply,
    outerDirectSum_apply, zero_apply, zero_add, piDirectSum_apply, Function.comp_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ P i),
      Ξ i (fun t ↦ ((posSubmoduleEquiv R₀ W P (v t) : posSubmodule R₀ W P) :
        R₀ × (∀ j, W j)).2 i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ (Ξ i).map_coord_zero ⟨0, hd⟩
      ((posSubmoduleEquiv R₀ W P (v ⟨0, hd⟩)).2 i (Finset.mem_filter.mp hi).2)
  rw [hzero, add_zero]
  exact (Finset.sum_bij (fun (j : {i : Fin r // P i}) _ ↦ j.1)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ congrArg (Ξ j.1)
      (funext fun t ↦ (posSubmoduleEquiv_snd_of_pos (v t) j.1 j.2).symm))).symm

private theorem restrict_negSubmodule_comp {r d : ℕ} {R₀ P_cod : Type*} {W : Fin r → Type*}
    [AddCommGroup R₀] [Module ℝ R₀] [AddCommGroup P_cod] [Module ℝ P_cod]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)] (hd : 1 ≤ d)
    (Ξ : ∀ i : Fin r, (Fin d → W i) →ₘₗ[ℝ] P_cod) (P : Fin r → Prop) [DecidablePred P] :
    (restrictSubmodule (outerDirectSum (0 : (Fin d → R₀) →ₘₗ[ℝ] P_cod) (piDirectSum W Ξ))
        (negSubmodule R₀ W P)).compLinearMap (fun _ ↦ (negSubmoduleEquiv R₀ W P).toLinearMap) =
      piDirectSum (fun i : {i : Fin r // ¬ P i} ↦ W i.1) (fun i ↦ Ξ i.1) := by
  ext v
  simp only [MultilinearMap.compLinearMap_apply, LinearEquiv.coe_coe, restrictSubmodule_apply,
    outerDirectSum_apply, zero_apply, zero_add, piDirectSum_apply, Function.comp_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hzero : (∑ i ∈ Finset.univ.filter P,
      Ξ i (fun t ↦ ((negSubmoduleEquiv R₀ W P (v t) : negSubmodule R₀ W P) :
        R₀ × (∀ j, W j)).2 i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ (Ξ i).map_coord_zero ⟨0, hd⟩
      ((negSubmoduleEquiv R₀ W P (v ⟨0, hd⟩)).2.2 i (Finset.mem_filter.mp hi).2)
  rw [hzero, zero_add]
  exact (Finset.sum_bij (fun (j : {i : Fin r // ¬ P i}) _ ↦ j.1)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun j _ ↦ congrArg (Ξ j.1)
      (funext fun t ↦ (negSubmoduleEquiv_snd_of_neg (v t) j.1 j.2).symm))).symm

end ModelGrouping

variable {U V S T : Type*} {d : ℕ}
  [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℝ T]

/-- Over `ℝ`, when `3 ≤ d` and `d` is even, any two `d`-linear maps `Δ` and `Θ` on
finite-dimensional spaces that are symmetrically equivalent with respect to `ψ` split into inner
binary direct sums `U = U₁ ⊕ U₂` and `V = V₁ ⊕ V₂` with `Δ|_{U₁}` isomorphic with respect to `ψ` to
`Θ|_{V₁}` and `Δ|_{U₂}` isomorphic with respect to `ψ` to `-Θ|_{V₂}`. -/
theorem exists_binaryDirectSum_isIsomorphicWith_and_neg_of_even_real
    (hd : 3 ≤ d) (heven : Even d) {ψ : S ≃ₗ[ℝ] T}
    {Δ : (Fin d → U) →ₘₗ[ℝ] S} {Θ : (Fin d → V) →ₘₗ[ℝ] T}
    (h : IsSymmetricallyEquivalentWith ψ Δ Θ) :
    ∃ (U₁ U₂ : Submodule ℝ U) (V₁ V₂ : Submodule ℝ V),
      IsBinaryDirectSum Δ U₁ U₂ ∧
      IsBinaryDirectSum Θ V₁ V₂ ∧
      IsIsomorphicWith ψ (restrictSubmodule Δ U₁) (restrictSubmodule Θ V₁) ∧
      IsIsomorphicWith ψ (restrictSubmodule Δ U₂) (-restrictSubmodule Θ V₂) := by
  classical
  obtain ⟨r, W_U, W_V, e₀, eU, eV, hΔ_eq, hΘ_eq, _, hindV, hsym⟩ :=
    exists_zero_and_indecomposable_decomposition_of_isSymmetricallyEquivalentWith hd h
  let P : Fin r → Prop := fun i ↦
    IsIsomorphicWith ψ (restrictSubmodule Δ (W_U i)) (restrictSubmodule Θ (W_V i))
  have hneg (i : {i : Fin r // ¬ P i}) :
      IsIsomorphicWith ψ (restrictSubmodule Δ (W_U i.1)) (-restrictSubmodule Θ (W_V i.1)) :=
    (isIsomorphicWith_or_neg_of_isIndecomposable_of_even_real hd heven (hindV i.1).1
      (hsym i.1)).resolve_left i.2
  let P_U₁ := posSubmodule (jointRadical Δ) (fun i ↦ W_U i) P
  let P_U₂ := negSubmodule (jointRadical Δ) (fun i ↦ W_U i) P
  let P_V₁ := posSubmodule (jointRadical Θ) (fun i ↦ W_V i) P
  let P_V₂ := negSubmodule (jointRadical Θ) (fun i ↦ W_V i) P
  have hBinU' : IsBinaryDirectSum (Δ.compLinearMap fun _ ↦ eU.toLinearMap) P_U₁ P_U₂ :=
    hΔ_eq ▸ isBinaryDirectSum_pos_neg _ P
  have hBinV' : IsBinaryDirectSum (Θ.compLinearMap fun _ ↦ eV.toLinearMap) P_V₁ P_V₂ :=
    hΘ_eq ▸ isBinaryDirectSum_pos_neg _ P
  let U₁ : Submodule ℝ U := P_U₁.map (eU : _ →ₗ[ℝ] U)
  let U₂ : Submodule ℝ U := P_U₂.map (eU : _ →ₗ[ℝ] U)
  let V₁ : Submodule ℝ V := P_V₁.map (eV : _ →ₗ[ℝ] V)
  let V₂ : Submodule ℝ V := P_V₂.map (eV : _ →ₗ[ℝ] V)
  refine ⟨U₁, U₂, V₁, V₂,
    (isBinaryDirectSum_compLinearMap_equiv eU Δ P_U₁ P_U₂).mp hBinU',
    (isBinaryDirectSum_compLinearMap_equiv eV Θ P_V₁ P_V₂).mp hBinV', ?_, ?_⟩
  · have hiso0 : IsIsomorphicWith ψ
        (0 : (Fin d → jointRadical Δ) →ₘₗ[ℝ] S) (0 : (Fin d → jointRadical Θ) →ₘₗ[ℝ] T) :=
      ⟨e₀, fun _ ↦ by simp⟩
    obtain ⟨φ₁, hφ₁⟩ := hiso0.outerDirectSum (IsIsomorphicWith.piDirectSum fun i : {i // P i} ↦ i.2)
    let eqvPosU := posSubmoduleEquiv (jointRadical Δ) (fun i ↦ W_U i) P
    let eqvPosV := posSubmoduleEquiv (jointRadical Θ) (fun i ↦ W_V i) P
    let αU₁ : U₁ ≃ₗ[ℝ] (jointRadical Δ × (∀ i : {i : Fin r // P i}, W_U i.1)) :=
      (eU.submoduleMap P_U₁).symm.trans eqvPosU.symm
    let αV₁ : (jointRadical Θ × (∀ i : {i : Fin r // P i}, W_V i.1)) ≃ₗ[ℝ] V₁ :=
      eqvPosV.trans (eV.submoduleMap P_V₁)
    refine ⟨αU₁.trans (φ₁.trans αV₁), fun u ↦ ?_⟩
    have hlhs := DFunLike.congr_fun
      (hΔ_eq ▸ restrict_posSubmodule_comp (by omega) (fun i ↦ restrictSubmodule Δ (W_U i)) P)
      (fun s ↦ αU₁ (u s))
    have hrhs := DFunLike.congr_fun
      (hΘ_eq ▸ restrict_posSubmodule_comp (by omega) (fun i ↦ restrictSubmodule Θ (W_V i)) P)
      (fun s ↦ φ₁ (αU₁ (u s)))
    have hmid := hφ₁ (fun s ↦ αU₁ (u s))
    rw [← hlhs, ← hrhs] at hmid
    have hU_coe :
        (fun s ↦ eU ((posSubmoduleEquiv (jointRadical Δ) (fun i ↦ W_U i) P) (αU₁ (u s)) : _)) =
          fun s ↦ (u s : U) := by
      ext s
      simp only [αU₁, eqvPosU, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      exact congrArg Subtype.val ((eU.submoduleMap P_U₁).apply_symm_apply (u s))
    have hV_coe :
        (fun s ↦ eV ((posSubmoduleEquiv (jointRadical Θ) (fun i ↦ W_V i) P) (φ₁ (αU₁ (u s))) : _)) =
          fun s ↦ ((αU₁.trans (φ₁.trans αV₁)) (u s) : V) := by
      ext s; rfl
    simpa only [MultilinearMap.compLinearMap_apply, LinearEquiv.coe_coe, restrictSubmodule_apply,
      hU_coe, hV_coe] using hmid
  · obtain ⟨φ₂, hφ₂⟩ := IsIsomorphicWith.piDirectSum hneg
    let eqvNegU := negSubmoduleEquiv (jointRadical Δ) (fun i ↦ W_U i) P
    let eqvNegV := negSubmoduleEquiv (jointRadical Θ) (fun i ↦ W_V i) P
    let αU₂ : U₂ ≃ₗ[ℝ] (∀ i : {i : Fin r // ¬ P i}, W_U i.1) :=
      (eU.submoduleMap P_U₂).symm.trans eqvNegU.symm
    let αV₂ : (∀ i : {i : Fin r // ¬ P i}, W_V i.1) ≃ₗ[ℝ] V₂ :=
      eqvNegV.trans (eV.submoduleMap P_V₂)
    refine ⟨αU₂.trans (φ₂.trans αV₂), fun u ↦ ?_⟩
    have hlhs := DFunLike.congr_fun
      (hΔ_eq ▸ restrict_negSubmodule_comp (by omega) (fun i ↦ restrictSubmodule Δ (W_U i)) P)
      (fun s ↦ αU₂ (u s))
    have hrhs := DFunLike.congr_fun
      (hΘ_eq ▸ restrict_negSubmodule_comp (by omega) (fun i ↦ restrictSubmodule Θ (W_V i)) P)
      (fun s ↦ φ₂ (αU₂ (u s)))
    have hpi_neg :
        piDirectSum (fun i : {i : Fin r // ¬ P i} ↦ W_V i.1)
            (fun i ↦ -restrictSubmodule Θ (W_V i.1)) =
          -piDirectSum (fun i : {i : Fin r // ¬ P i} ↦ W_V i.1)
            (fun i ↦ restrictSubmodule Θ (W_V i.1)) := by
      ext v; simp [piDirectSum_apply]
    have hmid := hφ₂ (fun s ↦ αU₂ (u s))
    rw [hpi_neg, neg_apply, ← hlhs, ← hrhs] at hmid
    have hU_coe :
        (fun s ↦ eU ((negSubmoduleEquiv (jointRadical Δ) (fun i ↦ W_U i) P) (αU₂ (u s)) : _)) =
          fun s ↦ (u s : U) := by
      ext s
      simp only [αU₂, eqvNegU, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      exact congrArg Subtype.val ((eU.submoduleMap P_U₂).apply_symm_apply (u s))
    have hV_coe :
        (fun s ↦ eV ((negSubmoduleEquiv (jointRadical Θ) (fun i ↦ W_V i) P) (φ₂ (αU₂ (u s))) : _)) =
          fun s ↦ ((αU₂.trans (φ₂.trans αV₂)) (u s) : V) := by
      ext s; rfl
    simpa only [MultilinearMap.compLinearMap_apply, LinearEquiv.coe_coe, restrictSubmodule_apply,
      neg_apply, hU_coe, hV_coe] using hmid

/-- Fixed-target outer-direct-sum specialization: over `ℝ`, when `3 ≤ d` is even and
`IsFormSymmetricallyEquivalent Δ Θ` on finite-dimensional spaces, `Δ` and `Θ` are congruent to
outer direct sums `(Δ|_{U₁}) ⊕ (Δ|_{U₂})` and `(Θ|_{V₁}) ⊕ (Θ|_{V₂})` with `Δ|_{U₁}` congruent to
`Θ|_{V₁}` and `Δ|_{U₂}` congruent to `-Θ|_{V₂}`. -/
theorem exists_outerDirectSum_isCongruent_and_neg_of_even_real
    (hd : 3 ≤ d) (heven : Even d) {Δ : (Fin d → U) →ₘₗ[ℝ] T} {Θ : (Fin d → V) →ₘₗ[ℝ] T}
    (h : IsFormSymmetricallyEquivalent Δ Θ) :
    ∃ (U₁ U₂ : Submodule ℝ U) (V₁ V₂ : Submodule ℝ V),
      IsCongruent Δ (outerDirectSum (restrictSubmodule Δ U₁) (restrictSubmodule Δ U₂)) ∧
      IsCongruent Θ (outerDirectSum (restrictSubmodule Θ V₁) (restrictSubmodule Θ V₂)) ∧
      IsCongruent (restrictSubmodule Δ U₁) (restrictSubmodule Θ V₁) ∧
      IsCongruent (restrictSubmodule Δ U₂) (-restrictSubmodule Θ V₂) := by
  obtain ⟨U₁, U₂, V₁, V₂, hBinU, hBinV, hiso₁, hiso₂⟩ :=
    exists_binaryDirectSum_isIsomorphicWith_and_neg_of_even_real hd heven
      (isFormSymmetricallyEquivalent_iff_with_refl.mp h)
  have hCongU : IsCongruent Δ
      (outerDirectSum (restrictSubmodule Δ U₁) (restrictSubmodule Δ U₂)) := by
    rw [← hBinU.compLinearMap_prodEquivOfIsCompl (by omega)]
    exact (isCongruent_compLinearMap_equiv (U₁.prodEquivOfIsCompl U₂ hBinU.1) Δ).symm
  have hCongV : IsCongruent Θ
      (outerDirectSum (restrictSubmodule Θ V₁) (restrictSubmodule Θ V₂)) := by
    rw [← hBinV.compLinearMap_prodEquivOfIsCompl (by omega)]
    exact (isCongruent_compLinearMap_equiv (V₁.prodEquivOfIsCompl V₂ hBinV.1) Θ).symm
  exact ⟨U₁, U₂, V₁, V₂, hCongU, hCongV, hiso₁, hiso₂⟩

/-- Variable-target outer-direct-sum specialization: over `ℝ`, when `3 ≤ d` is even and
`IsSymmetricallyEquivalent Δ Θ` on finite-dimensional spaces, `Δ` and `Θ` are isomorphic to outer
direct sums `(Δ|_{U₁}) ⊕ (Δ|_{U₂})` and `(Θ|_{V₁}) ⊕ (Θ|_{V₂})` with `Δ|_{U₁}` isomorphic to
`Θ|_{V₁}` and `Δ|_{U₂}` isomorphic to `-Θ|_{V₂}`. -/
theorem exists_outerDirectSum_isIsomorphic_and_neg_of_even_real
    (hd : 3 ≤ d) (heven : Even d) {Δ : (Fin d → U) →ₘₗ[ℝ] S} {Θ : (Fin d → V) →ₘₗ[ℝ] T}
    (h : IsSymmetricallyEquivalent Δ Θ) :
    ∃ (U₁ U₂ : Submodule ℝ U) (V₁ V₂ : Submodule ℝ V),
      IsIsomorphic Δ (outerDirectSum (restrictSubmodule Δ U₁) (restrictSubmodule Δ U₂)) ∧
      IsIsomorphic Θ (outerDirectSum (restrictSubmodule Θ V₁) (restrictSubmodule Θ V₂)) ∧
      IsIsomorphic (restrictSubmodule Δ U₁) (restrictSubmodule Θ V₁) ∧
      IsIsomorphic (restrictSubmodule Δ U₂) (-restrictSubmodule Θ V₂) := by
  obtain ⟨ψ, hψ⟩ := isSymmetricallyEquivalent_iff_exists_with.mp h
  obtain ⟨U₁, U₂, V₁, V₂, hBinU, hBinV, hiso₁, hiso₂⟩ :=
    exists_binaryDirectSum_isIsomorphicWith_and_neg_of_even_real hd heven hψ
  have hIsoU : IsIsomorphic Δ
      (outerDirectSum (restrictSubmodule Δ U₁) (restrictSubmodule Δ U₂)) := by
    rw [← hBinU.compLinearMap_prodEquivOfIsCompl (by omega)]
    exact (isCongruent_compLinearMap_equiv (U₁.prodEquivOfIsCompl U₂ hBinU.1) Δ).symm.isIsomorphic
  have hIsoV : IsIsomorphic Θ
      (outerDirectSum (restrictSubmodule Θ V₁) (restrictSubmodule Θ V₂)) := by
    rw [← hBinV.compLinearMap_prodEquivOfIsCompl (by omega)]
    exact (isCongruent_compLinearMap_equiv (V₁.prodEquivOfIsCompl V₂ hBinV.1) Θ).symm.isIsomorphic
  exact ⟨U₁, U₂, V₁, V₂, hIsoU, hIsoV, hiso₁.isIsomorphic, hiso₂.isIsomorphic⟩

end RealEvenClassification


/-! ### 4. Donagi's Torelli theorem (`\label{do}`) -/


section DonagiTorelliHelpers

private theorem char_zero_or_coprime_of_lt {k : Type*} [Field k] {d : ℕ} (hd1 : 1 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) :
    ringChar k = 0 ∨ (ringChar k).Coprime d := by
  rcases hchar with h0 | hlt
  · exact Or.inl h0
  · rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
    · exact Or.inr (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ (Nat.le_of_dvd hd1 hdvd).not_gt hlt)
    · exact Or.inl h0

private theorem pderiv_rename_equiv {τ σ k : Type*} [CommRing k]
    (e : τ ≃ σ) (i : τ) (p : MvPolynomial σ k) :
    pderiv i (rename e.symm p) = rename e.symm (pderiv (e i) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, rename_X, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, rename_X, hp, pderiv_X]
    have hij : (e.symm j = i) ↔ (j = e i) := e.symm_apply_eq
    by_cases h : j = e i
    · simp [h]
    · simp [h, mt hij.mp h]

private theorem jacobianIdeal_rename_symm_eq {τ σ k : Type*} [CommRing k]
    (e : τ ≃ σ) {f g : MvPolynomial σ k}
    (hJ : MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g) :
    MvPolynomial.jacobianIdeal (rename e.symm f) =
      MvPolynomial.jacobianIdeal (rename e.symm g) := by
  let renHom : MvPolynomial σ k →+* MvPolynomial τ k :=
    (rename e.symm : MvPolynomial σ k →ₐ[k] MvPolynomial τ k).toRingHom
  have hmap (p : MvPolynomial σ k) :
      MvPolynomial.jacobianIdeal (rename e.symm p) =
        Ideal.map renHom (MvPolynomial.jacobianIdeal p) := by
    change RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) (rename e.symm p) =
      Ideal.map renHom (RingTheory.jacobianIdeal (MvPolynomial.pderiv (R := k)) p)
    rw [RingTheory.jacobianIdeal_def, RingTheory.jacobianIdeal_def, Ideal.map_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      change pderiv i (rename e.symm p) ∈ _
      rw [pderiv_rename_equiv e i p]
      exact Ideal.subset_span ⟨pderiv (e i) p, ⟨e i, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      change rename e.symm (pderiv j p) ∈ _
      have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
      rw [hj, ← pderiv_rename_equiv e (e.symm j) p]
      exact Ideal.subset_span ⟨e.symm j, rfl⟩
  rw [hmap f, hmap g, hJ]

private theorem rename_linearSubst_rename_symm {τ σ k : Type*} [CommRing k]
    [Fintype τ] [Fintype σ]
    (e : τ ≃ σ) (M : Matrix τ τ k) (p : MvPolynomial σ k) :
    rename e (linearSubst M (rename e.symm p)) =
      linearSubst (Matrix.reindex e e M) p := by
  have hcomp :
      (rename e).comp ((linearSubst M).comp (rename e.symm)) =
        linearSubst (Matrix.reindex e e M) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, rename_X, linearSubst_X, map_sum, map_mul, rename_C,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    refine (Equiv.sum_comp e fun l : σ ↦ C (M (e.symm i) (e.symm l)) * X l).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ ?_) |> Eq.symm
    simp
  exact DFunLike.congr_fun hcomp p

private noncomputable def unitsMatrixToLinearEquiv {σ k : Type*} [CommRing k]
    [Fintype σ] [DecidableEq σ] (A : (Matrix σ σ k)ˣ) : (σ → k) ≃ₗ[k] (σ → k) where
  toLinearMap := Matrix.toLin' A.1
  invFun := Matrix.toLin' (A⁻¹ : (Matrix σ σ k)ˣ).1
  left_inv v := by
    change (Matrix.toLin' (A⁻¹ : (Matrix σ σ k)ˣ).1 ∘ₗ Matrix.toLin' A.1) v = v
    rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one, LinearMap.id_apply]
  right_inv v := by
    change (Matrix.toLin' A.1 ∘ₗ Matrix.toLin' (A⁻¹ : (Matrix σ σ k)ˣ).1) v = v
    rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one, LinearMap.id_apply]

private noncomputable def linearEquivToUnitsMatrix {σ k : Type*} [CommRing k]
    [Fintype σ] [DecidableEq σ] (φ : (σ → k) ≃ₗ[k] (σ → k)) : (Matrix σ σ k)ˣ :=
  Units.map
    (Matrix.toLinAlgEquiv' : Matrix σ σ k ≃ₐ[k] Module.End k (σ → k)).symm.toAlgHom.toMonoidHom
    { val := φ.toLinearMap
      inv := φ.symm.toLinearMap
      val_inv := LinearMap.ext φ.apply_symm_apply
      inv_val := LinearMap.ext φ.symm_apply_apply }

private theorem toLin'_linearEquivToUnitsMatrix {σ k : Type*} [CommRing k]
    [Fintype σ] [DecidableEq σ] (φ : (σ → k) ≃ₗ[k] (σ → k)) :
    Matrix.toLin' (linearEquivToUnitsMatrix φ).1 = φ.toLinearMap :=
  Matrix.toLinAlgEquiv'.apply_symm_apply φ.toLinearMap

private theorem nondegenerate_case_donagi {σ k : Type*} [Field k] [IsAlgClosed k]
    [Fintype σ] [DecidableEq σ] {d : ℕ} (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k)
    {f g : MvPolynomial σ k} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hnd : IsJointNondegenerate (associatedSymmetricForm d f))
    (hJ : MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g) :
    ∃ M : (Matrix σ σ k)ˣ, g = MvPolynomial.linearSubst M.1 f := by
  obtain ⟨_, A, hjac⟩ := exists_gl_matrix_pderiv_of_jacobianIdeal_eq hf hg (by omega) hchar hnd hJ
  let i₀ : Fin d := ⟨0, by omega⟩
  let φ : Fin d → ((σ → k) ≃ₗ[k] (σ → k)) :=
    Function.update (fun _ ↦ LinearEquiv.refl k (σ → k)) i₀ (unitsMatrixToLinearEquiv A)
  have hsym : IsFormSymmetricallyEquivalent (associatedSymmetricForm d g)
      (associatedSymmetricForm d f) := by
    refine ⟨φ, fun π v ↦ ?_⟩
    rw [associatedSymmetricForm_eq_comp_perm_toLin' hf (by omega) hchar hjac π v]
    refine congrArg (associatedSymmetricForm d f) (funext fun s ↦ ?_)
    rcases eq_or_ne (π s) i₀ with h0 | hne
    · simp [i₀, φ, h0, unitsMatrixToLinearEquiv]
    · simp [i₀, φ, hne]
  obtain ⟨φ₀, hφ₀⟩ := (isFormSymmetricallyEquivalent_iff_isCongruent hd
    (char_zero_or_coprime_of_lt (by omega) hchar)).mp hsym
  let M : (Matrix σ σ k)ˣ := linearEquivToUnitsMatrix φ₀
  refine ⟨M, (eq_linearSubst_iff_associatedSymmetricForm_eq hf hg hchar M.1).mpr ?_⟩
  ext v
  rw [MultilinearMap.compLinearMap_apply, toLin'_linearEquivToUnitsMatrix, hφ₀ v]
  rfl

private theorem pderiv_linearSubst_eq_directionalPDeriv {σ k : Type*} [CommRing k]
    [Fintype σ] [DecidableEq σ] (M : Matrix σ σ k) (j : σ) (p : MvPolynomial σ k) :
    pderiv j (linearSubst M p) =
      linearSubst M (directionalPDeriv p (Matrix.toLin' M (Pi.single j 1))) := by
  rw [pderiv_linearSubst, directionalPDeriv_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, algHom_C, algebraMap_eq]
  simp [Matrix.toLin'_apply]

private theorem linearSubst_fromBlocks_rename_inl {r s : ℕ} {k : Type*} [CommRing k]
    (M₀ : Matrix (Fin r) (Fin r) k) (q : MvPolynomial (Fin r) k) :
    linearSubst (Matrix.fromBlocks M₀ (0 : Matrix (Fin r) (Fin s) k)
        (0 : Matrix (Fin s) (Fin r) k) (1 : Matrix (Fin s) (Fin s) k))
      (rename Sum.inl q) = rename Sum.inl (linearSubst M₀ q) := by
  let B := Matrix.fromBlocks M₀ (0 : Matrix (Fin r) (Fin s) k)
    (0 : Matrix (Fin s) (Fin r) k) (1 : Matrix (Fin s) (Fin s) k)
  have hcomp : (linearSubst B).comp (rename Sum.inl) =
      (rename (Sum.inl : Fin r → Fin r ⊕ Fin s)).comp (linearSubst M₀) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, rename_X, linearSubst_X, Fintype.sum_sum_type, B,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, map_zero, zero_mul,
      Finset.sum_const_zero, add_zero, map_sum, map_mul, rename_C]
  exact DFunLike.congr_fun hcomp q

private theorem exists_units_matrix_linearSubst_fin {k : Type*} [Field k] [IsAlgClosed k] {d : ℕ}
    (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) :
    ∀ (n : ℕ) {f g : MvPolynomial (Fin n) k},
      f.IsHomogeneous d → g.IsHomogeneous d →
      MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g →
      ∃ M : (Matrix (Fin n) (Fin n) k)ˣ, g = MvPolynomial.linearSubst M.1 f := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f g hf hg hJ
    by_cases hnd : IsJointNondegenerate (associatedSymmetricForm d f)
    · exact nondegenerate_case_donagi hd hchar hf hg hnd hJ
    · have hrad_ne : jointRadical (associatedSymmetricForm d f) ≠ ⊥ := hnd
      let K : Submodule k (Fin n → k) := LinearMap.ker (directionalPDeriv f)
      have hK_eq : K = jointRadical (associatedSymmetricForm d f) :=
        ker_directionalPDeriv_eq_jointRadical hf (by omega) hchar
      have hK_nt : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr (hK_eq ▸ hrad_ne)
      have hs_pos : 0 < Module.finrank k K := Module.finrank_pos_iff.mpr hK_nt
      obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K
      let r : ℕ := Module.finrank k W
      let s : ℕ := Module.finrank k K
      have hrs : r + s = n := by
        calc r + s = Module.finrank k (W × K) := (Module.finrank_prod).symm
          _ = Module.finrank k (Fin n → k) := (W.prodEquivOfIsCompl K hKW.symm).finrank_eq
          _ = n := by simp
      have hr_lt : r < n := by omega
      let eIdx : Fin r ⊕ Fin s ≃ Fin n := finSumFinEquiv.trans (finCongr hrs)
      let f₁ : MvPolynomial (Fin r ⊕ Fin s) k := rename eIdx.symm f
      let g₁ : MvPolynomial (Fin r ⊕ Fin s) k := rename eIdx.symm g
      have hf₁ : f₁.IsHomogeneous d := hf.rename_isHomogeneous
      have hg₁ : g₁.IsHomogeneous d := hg.rename_isHomogeneous
      have hJ₁ : MvPolynomial.jacobianIdeal f₁ = MvPolynomial.jacobianIdeal g₁ :=
        jacobianIdeal_rename_symm_eq eIdx hJ
      let K₁ : Submodule k ((Fin r ⊕ Fin s) → k) := LinearMap.ker (directionalPDeriv f₁)
      have hdir_f₁ (u : (Fin r ⊕ Fin s) → k) :
          directionalPDeriv f₁ u = rename eIdx.symm (directionalPDeriv f (u ∘ eIdx.symm)) := by
        rw [directionalPDeriv_apply, directionalPDeriv_apply, map_sum]
        refine (Equiv.sum_comp eIdx.symm _).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [map_mul, rename_C]
        have hp := pderiv_rename_equiv eIdx (eIdx.symm j) f
        rw [eIdx.apply_symm_apply] at hp
        rw [hp]
        rfl
      let eK : K ≃ₗ[k] K₁ :=
        { toFun := fun v ↦ ⟨v.1 ∘ eIdx, by
            rw [LinearMap.mem_ker, hdir_f₁]
            have hcomp : (v.1 ∘ eIdx) ∘ eIdx.symm = v.1 := by ext j; simp
            rw [hcomp, LinearMap.mem_ker.mp v.2, map_zero]⟩
          invFun := fun u ↦ ⟨u.1 ∘ eIdx.symm, by
            rw [LinearMap.mem_ker]
            have hu := u.2
            rw [LinearMap.mem_ker, hdir_f₁] at hu
            exact (rename_injective eIdx.symm eIdx.symm.injective) (hu.trans (map_zero _).symm)⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun v ↦ Subtype.ext <| funext fun j ↦ by simp
          right_inv := fun u ↦ Subtype.ext <| funext fun x ↦ by simp }
      have hs₁ : Module.finrank k K₁ = s := eK.symm.finrank_eq
      obtain ⟨W₁, hKW₁⟩ := Submodule.exists_isCompl K₁
      have hr₁ : Module.finrank k W₁ = r := by
        have htot : Module.finrank k W₁ + s = r + s := by
          calc Module.finrank k W₁ + s
              = Module.finrank k W₁ + Module.finrank k K₁ := by rw [hs₁]
            _ = Module.finrank k (W₁ × K₁) := (Module.finrank_prod).symm
            _ = Module.finrank k ((Fin r ⊕ Fin s) → k) :=
                (W₁.prodEquivOfIsCompl K₁ hKW₁.symm).finrank_eq
            _ = r + s := by simp
        omega
      let bW₁ : Module.Basis (Fin r) k W₁ := (Module.finBasis k W₁).reindex (finCongr hr₁)
      let bK₁ : Module.Basis (Fin s) k K₁ := (Module.finBasis k K₁).reindex (finCongr hs₁)
      let eVec₁ : ((Fin r ⊕ Fin s) → k) ≃ₗ[k] ((Fin r ⊕ Fin s) → k) :=
        (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin s) k k).trans
          ((bW₁.equivFun.symm.prodCongr bK₁.equivFun.symm).trans
            (W₁.prodEquivOfIsCompl K₁ hKW₁.symm))
      let P : (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) k)ˣ := linearEquivToUnitsMatrix eVec₁
      have hP_inr (j : Fin s) :
          Matrix.toLin' P.1 (Pi.single (Sum.inr j) 1) ∈ K₁ := by
        rw [toLin'_linearEquivToUnitsMatrix]
        have hinl : (Pi.single (Sum.inr j) (1 : k) : Fin r ⊕ Fin s → k) ∘ Sum.inl = 0 := by
          ext i; simp
        have hinr : (Pi.single (Sum.inr j) (1 : k) : Fin r ⊕ Fin s → k) ∘ Sum.inr =
            Pi.single j 1 := by
          ext l; simp [Pi.single_apply]
        change ((W₁.prodEquivOfIsCompl K₁ hKW₁.symm)
          (bW₁.equivFun.symm (Pi.single (Sum.inr j) 1 ∘ Sum.inl),
           bK₁.equivFun.symm (Pi.single (Sum.inr j) 1 ∘ Sum.inr)) : Fin r ⊕ Fin s → k) ∈ K₁
        rw [hinl, hinr, map_zero, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, zero_add]
        exact (bK₁.equivFun.symm (Pi.single j 1)).2
      let f₂ := linearSubst P.1 f₁
      let g₂ := linearSubst P.1 g₁
      have hf₂ : f₂.IsHomogeneous d := hf₁.linearSubst P.1
      have hg₂ : g₂.IsHomogeneous d := hg₁.linearSubst P.1
      have hJ₂ : MvPolynomial.jacobianIdeal f₂ = MvPolynomial.jacobianIdeal g₂ :=
        (jacobianIdeal_linearSubst_eq_iff ((Matrix.isUnit_iff_isUnit_det P.1).mp P.isUnit)).mpr hJ₁
      have hf₂_inr (j : Fin s) : pderiv (Sum.inr j) f₂ = 0 := by
        rw [pderiv_linearSubst_eq_directionalPDeriv, LinearMap.mem_ker.mp (hP_inr j), map_zero]
      obtain ⟨_, hf₂_ren, hg₂_ren, hJ_red⟩ :=
        eq_rename_and_jacobianIdeal_aeval_sumElim_eq hf₂ hg₂ (by omega) hchar hf₂_inr hJ₂
      let π : MvPolynomial (Fin r ⊕ Fin s) k →ₐ[k] MvPolynomial (Fin r) k :=
        aeval (Sum.elim (X : Fin r → MvPolynomial (Fin r) k) 0)
      obtain ⟨M₀, hM₀⟩ :=
        ih r hr_lt (isHomogeneous_aeval_sumElim_zero hf₂)
          (isHomogeneous_aeval_sumElim_zero hg₂) hJ_red
      let M_blk : (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) k)ˣ :=
        { val := Matrix.fromBlocks M₀.1 0 0 1
          inv := Matrix.fromBlocks (M₀⁻¹ : (Matrix (Fin r) (Fin r) k)ˣ).1 0 0 1
          val_inv := by simp [Matrix.fromBlocks_multiply]
          inv_val := by simp [Matrix.fromBlocks_multiply] }
      have hg₂_eq : g₂ = linearSubst M_blk.1 f₂ := by
        calc g₂ = rename Sum.inl (π g₂) := hg₂_ren
          _ = rename Sum.inl (linearSubst M₀.1 (π f₂)) := by rw [hM₀]
          _ = linearSubst M_blk.1 (rename Sum.inl (π f₂)) :=
              (linearSubst_fromBlocks_rename_inl M₀.1 (π f₂)).symm
          _ = linearSubst M_blk.1 f₂ := by rw [← hf₂_ren]
      let M₁ : (Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) k)ˣ := P * M_blk * P⁻¹
      have hg₁_eq : g₁ = linearSubst M₁.1 f₁ := by
        have h1 : linearSubst (P⁻¹ : (Matrix _ _ k)ˣ).1 g₂ = g₁ := by
          dsimp only [g₂]
          rw [← linearSubst_mul_apply, Units.mul_inv, linearSubst_one, AlgHom.id_apply]
        rw [← h1, hg₂_eq]
        dsimp only [f₂, M₁]
        rw [Units.val_mul, Units.val_mul, linearSubst_mul_apply, linearSubst_mul_apply]
      let M : (Matrix (Fin n) (Fin n) k)ˣ :=
        Units.map (Matrix.reindexAlgEquiv k k eIdx).toAlgHom.toMonoidHom M₁
      refine ⟨M, ?_⟩
      have hren_g : rename eIdx g₁ = g := by
        dsimp only [g₁]
        rw [rename_rename, show eIdx ∘ eIdx.symm = id from funext eIdx.apply_symm_apply, rename_id,
          AlgHom.id_apply]
      rw [← hren_g, hg₁_eq]
      exact rename_linearSubst_rename_symm eIdx M₁.1 f

end DonagiTorelliHelpers

/-- **Donagi's Torelli theorem**: over an algebraically closed field `k` with `3 ≤ d` and
`ringChar k = 0 ∨ d < ringChar k`, if two homogeneous polynomials `f, g : MvPolynomial σ k` of
degree `d` in finitely many variables have the same Jacobian ideal, then `g` is obtained from `f`
by an invertible linear change of variables `M : (Matrix σ σ k)ˣ`. -/
theorem exists_units_matrix_linearSubst_of_jacobianIdeal_eq
    {σ k : Type*} [Field k] [IsAlgClosed k] [Fintype σ] [DecidableEq σ] {d : ℕ}
    (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k)
    {f g : MvPolynomial σ k} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hJ : MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g) :
    ∃ M : (Matrix σ σ k)ˣ, g = MvPolynomial.linearSubst M.1 f := by
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  obtain ⟨M₀, hM₀⟩ := exists_units_matrix_linearSubst_fin hd hchar (Fintype.card σ)
    hf.rename_isHomogeneous hg.rename_isHomogeneous (jacobianIdeal_rename_symm_eq e hJ)
  refine ⟨Units.map (Matrix.reindexAlgEquiv k k e).toAlgHom.toMonoidHom M₀, ?_⟩
  have hg_ren : rename e (rename e.symm g) = g := by
    rw [rename_rename, show e ∘ e.symm = id from funext e.apply_symm_apply, rename_id,
      AlgHom.id_apply]
  rw [← hg_ren, hM₀]
  exact rename_linearSubst_rename_symm e M₀.1 f

/-- Determinant-unit formulation of Donagi's Torelli theorem: over an algebraically closed field
`k` with `3 ≤ d` and `ringChar k = 0 ∨ d < ringChar k`, homogeneous degree-`d` polynomials `f` and
`g` with `jacobianIdeal f = jacobianIdeal g` satisfy `g = linearSubst M f` for a matrix `M` with
`IsUnit M.det`. -/
theorem exists_isUnit_det_linearSubst_of_jacobianIdeal_eq
    {σ k : Type*} [Field k] [IsAlgClosed k] [Fintype σ] [DecidableEq σ] {d : ℕ}
    (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k)
    {f g : MvPolynomial σ k} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hJ : MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g) :
    ∃ M : Matrix σ σ k, IsUnit M.det ∧ g = MvPolynomial.linearSubst M f := by
  obtain ⟨M, hM⟩ := exists_units_matrix_linearSubst_of_jacobianIdeal_eq hd hchar hf hg hJ
  exact ⟨M.1, (Matrix.isUnit_iff_isUnit_det M.1).mp M.isUnit, hM⟩


/-! ### 5. Joint intended-domain non-vacuity and hypothesis-sharpness witnesses -/


section PolynomialWitnesses

/-- Joint intended-domain non-vacuity witness on smooth complex ternary cubics (`d = 3`,
`MvPolynomial (Fin 3) ℂ`): `f = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3` and
`g = C 2 * X 0 ^ 3 + C 3 * X 1 ^ 3 + C 5 * X 2 ^ 3` are homogeneous of degree `3`, jointly
nondegenerate, not scalar multiples of one another, share the same Jacobian ideal, and are related
by an invertible linear substitution. -/
theorem donagiTorelli_cubic_complex_witness :
    let f : MvPolynomial (Fin 3) ℂ := X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3
    let g : MvPolynomial (Fin 3) ℂ := C 2 * X 0 ^ 3 + C 3 * X 1 ^ 3 + C 5 * X 2 ^ 3
    f.IsHomogeneous 3 ∧
      g.IsHomogeneous 3 ∧
      IsJointNondegenerate (associatedSymmetricForm 3 f) ∧
      IsJointNondegenerate (associatedSymmetricForm 3 g) ∧
      MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g ∧
      (∀ c : ℂ, g ≠ C c * f) ∧
      ∃ M : (Matrix (Fin 3) (Fin 3) ℂ)ˣ, g = MvPolynomial.linearSubst M.1 f := by
  intro f g
  have hf : f.IsHomogeneous 3 :=
    (((isHomogeneous_X ℂ (0 : Fin 3)).pow 3).add ((isHomogeneous_X ℂ (1 : Fin 3)).pow 3)).add
      ((isHomogeneous_X ℂ (2 : Fin 3)).pow 3)
  have hg : g.IsHomogeneous 3 :=
    ((((isHomogeneous_X ℂ (0 : Fin 3)).pow 3).C_mul 2).add
      (((isHomogeneous_X ℂ (1 : Fin 3)).pow 3).C_mul 3)).add
      (((isHomogeneous_X ℂ (2 : Fin 3)).pow 3).C_mul 5)
  have hchar : ringChar ℂ = 0 ∨ 3 < ringChar ℂ := Or.inl (ringChar.eq ℂ 0)
  have hpf (i : Fin 3) : pderiv i f = C 3 * X i ^ 2 := by
    fin_cases i <;> simp [f, pderiv_X, map_ofNat]
  let c3 : Fin 3 → ℂ := ![2, 3, 5]
  have hc3_ne (i : Fin 3) : c3 i ≠ 0 := by fin_cases i <;> norm_num [c3]
  have hpg (i : Fin 3) : pderiv i g = C (c3 i) * pderiv i f := by
    fin_cases i <;> (rw [hpf]; simp [g, c3, pderiv_X]; simp only [map_ofNat])
  have hJ : MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g := by
    refine le_antisymm (RingTheory.jacobianIdeal_le_iff.mpr fun i ↦ ?_)
      (RingTheory.jacobianIdeal_le_iff.mpr fun i ↦ ?_)
    · have hm := Ideal.mul_mem_left (MvPolynomial.jacobianIdeal g) (C (c3 i)⁻¹)
        (RingTheory.derivation_mem_jacobianIdeal _ g i)
      change C (c3 i)⁻¹ * pderiv i g ∈ _ at hm
      rwa [hpg i, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc3_ne i), map_one, one_mul] at hm
    · change pderiv i g ∈ _
      rw [hpg i]
      exact Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ f i)
  have hnd_f : IsJointNondegenerate (associatedSymmetricForm 3 f) := by
    rw [isJointNondegenerate_def,
      ← ker_directionalPDeriv_eq_jointRadical hf (by decide) hchar, eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, directionalPDeriv_apply, Fin.sum_univ_three, hpf 0, hpf 1, hpf 2] at hu
    have he0 : u 0 = 0 := by simpa using congrArg (eval ![1, 0, 0]) hu
    have he1 : u 1 = 0 := by simpa using congrArg (eval ![0, 1, 0]) hu
    have he2 : u 2 = 0 := by simpa using congrArg (eval ![0, 0, 1]) hu
    rw [Submodule.mem_bot]
    ext i; fin_cases i <;> assumption
  have hnd_g : IsJointNondegenerate (associatedSymmetricForm 3 g) :=
    (exists_gl_matrix_pderiv_of_jacobianIdeal_eq hf hg (by decide) hchar hnd_f hJ).1
  have hnot_smul (c : ℂ) (hc : g = C c * f) : False := by
    have h0 : (2 : ℂ) = c := by simpa [f, g] using congrArg (eval ![1, 0, 0]) hc
    have h1 : (3 : ℂ) = c := by simpa [f, g] using congrArg (eval ![0, 1, 0]) hc
    norm_num [← h0] at h1
  exact ⟨hf, hg, hnd_f, hnd_g, hJ, hnot_smul,
    exists_units_matrix_linearSubst_of_jacobianIdeal_eq (by decide) hchar hf hg hJ⟩

/-- Sharpness of `[IsAlgClosed k]` in Donagi's Torelli theorem: over `ℚ` (`ringChar ℚ = 0`),
`f = X 0 ^ 3 : MvPolynomial (Fin 1) ℚ` and `g = C 2 * X 0 ^ 3` are homogeneous of degree `3`,
jointly nondegenerate, and have the same Jacobian ideal, yet no `M : Matrix (Fin 1) (Fin 1) ℚ`
satisfies `g = MvPolynomial.linearSubst M f`. -/
theorem not_exists_linearSubst_of_jacobianIdeal_eq_rat :
    let f : MvPolynomial (Fin 1) ℚ := X 0 ^ 3
    let g : MvPolynomial (Fin 1) ℚ := C 2 * X 0 ^ 3
    f.IsHomogeneous 3 ∧
      g.IsHomogeneous 3 ∧
      IsJointNondegenerate (associatedSymmetricForm 3 f) ∧
      MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g ∧
      ¬ ∃ M : Matrix (Fin 1) (Fin 1) ℚ, g = MvPolynomial.linearSubst M f := by
  intro f g
  have hf : f.IsHomogeneous 3 := (isHomogeneous_X ℚ (0 : Fin 1)).pow 3
  have hg : g.IsHomogeneous 3 := hf.C_mul 2
  have hchar : ringChar ℚ = 0 ∨ 3 < ringChar ℚ := Or.inl ringChar.eq_zero
  have hpf0 : pderiv (0 : Fin 1) f = C 3 * X 0 ^ 2 := by simp [f, pderiv_X, map_ofNat]
  have hpg0 : pderiv (0 : Fin 1) g = C 2 * pderiv (0 : Fin 1) f := by
    rw [hpf0]; simp [g, pderiv_X]; simp only [map_ofNat]
  have hJ : MvPolynomial.jacobianIdeal f = MvPolynomial.jacobianIdeal g := by
    refine le_antisymm (RingTheory.jacobianIdeal_le_iff.mpr fun i ↦ ?_)
      (RingTheory.jacobianIdeal_le_iff.mpr fun i ↦ ?_)
    · fin_cases i
      have hm := Ideal.mul_mem_left (MvPolynomial.jacobianIdeal g) (C (2⁻¹ : ℚ))
        (RingTheory.derivation_mem_jacobianIdeal _ g (0 : Fin 1))
      change C (2⁻¹ : ℚ) * pderiv (0 : Fin 1) g ∈ _ at hm
      rwa [hpg0, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul] at hm
    · fin_cases i
      change pderiv (0 : Fin 1) g ∈ _
      rw [hpg0]
      exact Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ f 0)
  have hnd : IsJointNondegenerate (associatedSymmetricForm 3 f) := by
    rw [isJointNondegenerate_def,
      ← ker_directionalPDeriv_eq_jointRadical hf (by decide) hchar, eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, directionalPDeriv_apply, Fin.sum_univ_one, hpf0] at hu
    have he : u 0 = 0 := by simpa using congrArg (eval ![1]) hu
    rw [Submodule.mem_bot]
    ext i; fin_cases i; exact he
  refine ⟨hf, hg, hnd, hJ, ?_⟩
  rintro ⟨M, hM⟩
  set q : ℚ := M 0 0
  have hq3 : q ^ 3 = 2 := by
    have heval := congrArg (eval (fun _ : Fin 1 ↦ (1 : ℚ))) hM
    rw [eval_linearSubst] at heval
    simpa [q, f, g, Matrix.mulVec, dotProduct] using heval.symm
  have hmul : (q * (q.den : ℚ)) ^ 3 = (q.num : ℚ) ^ 3 := by rw [Rat.mul_den_eq_num]
  rw [mul_pow, hq3] at hmul
  have hint : 2 * (q.den : ℤ) ^ 3 = q.num ^ 3 := by exact_mod_cast hmul
  have hdvd2 : ∀ z : ℤ, (2 : ℤ) ∣ z ^ 3 → (2 : ℤ) ∣ z := fun z hz ↦ by
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | hodd
    · exact ⟨k, (two_mul k).symm⟩
    · obtain ⟨k, hk⟩ := hodd.pow (n := 3)
      obtain ⟨m, hm⟩ := hz
      omega
  obtain ⟨m, hm⟩ := hdvd2 q.num ⟨(q.den : ℤ) ^ 3, hint.symm⟩
  have hden_eq : (q.den : ℤ) ^ 3 = 2 * (2 * m ^ 3) := by rw [hm] at hint; linarith
  have hdvd_den : (2 : ℤ) ∣ (q.den : ℤ) := hdvd2 (q.den : ℤ) ⟨2 * m ^ 3, hden_eq⟩
  have h2_num : 2 ∣ q.num.natAbs := Int.natAbs_dvd_natAbs.mpr ⟨m, hm⟩
  have h2_den : 2 ∣ q.den := Int.ofNat_dvd.mp hdvd_den
  have h1 : 2 ∣ 1 := q.reduced ▸ Nat.dvd_gcd h2_num h2_den
  omega

end PolynomialWitnesses



/-- Non-vacuity of the `-Θ₂` sign summand for even `d` over `ℝ`: on `Fin 2 → ℝ` with `d = 4`,
`Δ v = ∏ s, v s 0 + ∏ s, v s 1` and `Θ v = ∏ s, v s 0 - ∏ s, v s 1` are jointly nondegenerate and
symmetrically equivalent with fixed target, yet not congruent over `ℝ`. -/
theorem exists_even_real_isFormSymmetricallyEquivalent_and_not_isCongruent :
    let projForm (j : Fin 2) : (Fin 4 → (Fin 2 → ℝ)) →ₘₗ[ℝ] ℝ :=
      (MultilinearMap.mkPiAlgebraFin ℝ 4 ℝ).compLinearMap (fun _ ↦ LinearMap.proj j)
    let Δ : (Fin 4 → (Fin 2 → ℝ)) →ₘₗ[ℝ] ℝ := projForm 0 + projForm 1
    let Θ : (Fin 4 → (Fin 2 → ℝ)) →ₘₗ[ℝ] ℝ := projForm 0 - projForm 1
    Even 4 ∧
      (∀ v, Δ v = (∏ s : Fin 4, v s 0) + ∏ s : Fin 4, v s 1) ∧
      (∀ v, Θ v = (∏ s : Fin 4, v s 0) - ∏ s : Fin 4, v s 1) ∧
      IsJointNondegenerate Δ ∧
      IsJointNondegenerate Θ ∧
      IsFormSymmetricallyEquivalent Δ Θ ∧
      ¬ IsCongruent Δ Θ := by
  intro projForm Δ Θ
  have hproj (j : Fin 2) (v : Fin 4 → (Fin 2 → ℝ)) : projForm j v = ∏ s : Fin 4, v s j := by
    rw [Fin.prod_univ_four]; simp [projForm]; ring
  have hΔ (v : Fin 4 → (Fin 2 → ℝ)) : Δ v = (∏ s : Fin 4, v s 0) + ∏ s : Fin 4, v s 1 := by
    simp [Δ, hproj]
  have hΘ (v : Fin 4 → (Fin 2 → ℝ)) : Θ v = (∏ s : Fin 4, v s 0) - ∏ s : Fin 4, v s 1 := by
    simp [Θ, hproj]
  let flip1 : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ ![x 0, -x 1]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp; ring
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp
      invFun := fun x ↦ ![x 0, -x 1]
      left_inv := fun x ↦ by ext j; fin_cases j <;> simp
      right_inv := fun x ↦ by ext j; fin_cases j <;> simp }
  have hsym : IsFormSymmetricallyEquivalent Δ Θ := by
    let φ : Fin 4 → ((Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) :=
      Function.update (fun _ ↦ LinearEquiv.refl ℝ (Fin 2 → ℝ)) 0 flip1
    refine ⟨φ, fun σ u ↦ ?_⟩
    rw [hΔ, hΘ]
    have h0 : (∏ s : Fin 4, φ (σ s) (u s) 0) = ∏ s : Fin 4, u s 0 := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rcases eq_or_ne (σ s) 0 with hs | hs <;> simp [φ, flip1, hs]
    have h1 : (∏ s : Fin 4, φ (σ s) (u s) 1) = -∏ s : Fin 4, u s 1 := by
      let r : Fin 4 := σ.symm 0
      have hfun : (fun s : Fin 4 ↦ φ (σ s) (u s) 1) =
          Function.update (fun s : Fin 4 ↦ u s 1) r (-u r 1) := by
        ext s
        rcases eq_or_ne s r with rfl | hsr
        · simp [r, φ, flip1]
        · have hσ : σ s ≠ 0 := fun hc ↦ hsr (by rw [← σ.symm_apply_apply s, hc])
          simp [φ, hσ, hsr]
      rw [hfun, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
        Function.update_self, neg_mul]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ (fun s : Fin 4 ↦ u s 1) (Finset.mem_univ r)]
      congr 1
      exact Finset.prod_congr rfl fun s hs ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hs) _ _
    rw [h0, h1, sub_neg_eq_add]
  have hndΔ : IsJointNondegenerate Δ := by
    rw [isJointNondegenerate_iff]
    intro u hu
    have h0 : u 0 = 0 := by
      have h := hu 0 (fun _ ↦ ![1, 0])
      rw [hΔ, Fin.prod_univ_four, Fin.prod_univ_four] at h
      simpa using h
    have h1 : u 1 = 0 := by
      have h := hu 0 (fun _ ↦ ![0, 1])
      rw [hΔ, Fin.prod_univ_four, Fin.prod_univ_four] at h
      simpa using h
    ext j; fin_cases j <;> assumption
  have hndΘ : IsJointNondegenerate Θ :=
    (hsym.isSymmetricallyEquivalent.isJointNondegenerate_iff (by decide)).mp hndΔ
  refine ⟨by decide, hΔ, hΘ, hndΔ, hndΘ, hsym, ?_⟩
  rintro ⟨φ, hφ⟩
  let u₀ : Fin 2 → ℝ := φ.symm ![0, 1]
  have hu := hφ (fun _ ↦ u₀)
  rw [hΔ, hΘ] at hu
  simp only [u₀, LinearEquiv.apply_symm_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hu
  have hnonneg : 0 ≤ (φ.symm ![0, 1] 0) ^ 4 + (φ.symm ![0, 1] 1) ^ 4 := by positivity
  norm_num at hu
  linarith


end Papers.arxiv_2110_07915
