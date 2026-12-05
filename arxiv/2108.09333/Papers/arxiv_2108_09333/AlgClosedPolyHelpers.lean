module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John R. Doyle, Paul Fili, Trevor Hyde,
   "Dynatomic polynomials, necklace operators, and universal relations for dynamical units",
   arXiv:2108.09333 (v1), https://arxiv.org/abs/2108.09333. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Separable

/-!
# Algebraic-Closure Divisibility Helpers for Separable Polynomials

This module provides two helper lemmas relating divisibility over a field $F$ to roots in
`AlgebraicClosure F` for separable polynomials.

## Main declarations
- `Papers.arxiv_2108_09333.dvd_of_separable_of_aeval_eq_zero`
- `Papers.arxiv_2108_09333.aeval_ne_zero_of_separable_mul_dvd`
-/

public section

namespace Papers.arxiv_2108_09333

open scoped Polynomial

/-- Over a field `F`, if `Q` is separable and every root `α` of `Q` in `AlgebraicClosure F` is a
root of `D`, then `Q ∣ D` in `F[X]`. -/
lemma dvd_of_separable_of_aeval_eq_zero {F : Type*} [Field F] {Q D : F[X]}
    (hQ : Q.Separable) (hroots : ∀ α : AlgebraicClosure F,
      Polynomial.aeval α Q = 0 → Polynomial.aeval α D = 0) :
    Q ∣ D := by
  let E := AlgebraicClosure F
  let φ : F →+* E := algebraMap F E
  have hinj : Function.Injective φ := φ.injective
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  let Q₁ := Q * Polynomial.C Q.leadingCoeff⁻¹
  have hQ₁_monic : Q₁.Monic := Polynomial.monic_mul_leadingCoeff_inv hQ0
  have hQ₁_sep : Q₁.Separable :=
    (Associated.separable_iff ⟨IsUnit.unit (Polynomial.isUnit_C.mpr
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ0)).isUnit), rfl⟩).mp hQ
  suffices Q₁ ∣ D from dvd_trans (dvd_mul_right Q _) this
  rw [← Polynomial.map_dvd_map φ hinj hQ₁_monic]
  have hQm0 : Q₁.map φ ≠ 0 := Polynomial.map_ne_zero hQ₁_monic.ne_zero
  have hsplits : (Q₁.map φ).Splits := IsAlgClosed.splits (Q₁.map φ)
  rw [hsplits.eq_prod_roots]
  have hprod_dvd : ∀ ms : Multiset E, ms.Nodup →
      (∀ α ∈ ms, Polynomial.X - Polynomial.C α ∣ D.map φ) →
      (ms.map fun α ↦ Polynomial.X - Polynomial.C α).prod ∣ D.map φ := by
    intro ms hnd hms
    induction ms using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.nodup_cons] at hnd
      rw [Multiset.map_cons, Multiset.prod_cons]
      have ha_dvd := hms a (Multiset.mem_cons_self a s)
      have hs_dvd := ih hnd.2 fun b hb ↦ hms b (Multiset.mem_cons_of_mem hb)
      have hcop : IsCoprime (Polynomial.X - Polynomial.C a)
          (s.map fun b ↦ Polynomial.X - Polynomial.C b).prod := by
        have ha_not : a ∉ s := hnd.1
        clear ih hs_dvd hms hnd
        induction s using Multiset.induction_on with
        | empty => exact isCoprime_one_right
        | cons b t iht =>
          rw [Multiset.mem_cons, not_or] at ha_not
          rw [Multiset.map_cons, Multiset.prod_cons]
          exact IsCoprime.mul_right
            (Polynomial.pairwise_coprime_X_sub_C (fun x y hxy ↦ hxy) ha_not.1)
            (iht ha_not.2)
      exact hcop.mul_dvd ha_dvd hs_dvd
  have hdvd_roots := hprod_dvd _ (Polynomial.nodup_roots hQ₁_sep.map) fun α hα ↦ by
    rw [Polynomial.mem_roots hQm0, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hα
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    have hQα : Polynomial.aeval α Q = 0 := by
      have hQ₁α : Polynomial.aeval α Q₁ = 0 := hα
      dsimp only [Q₁] at hQ₁α
      rw [map_mul, Polynomial.aeval_C, mul_eq_zero] at hQ₁α
      refine hQ₁α.resolve_right ?_
      exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap F E).injective
        (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ0)))
    exact hroots α hQα
  exact (Polynomial.isUnit_C.mpr
    (Polynomial.leadingCoeff_ne_zero.mpr hQm0).isUnit).mul_left_dvd.mpr hdvd_roots

/-- Over a field `F`, if `Q` is separable and `Q * R ∣ D` where `D` is separable, then `Q` and `R`
share no common root in `AlgebraicClosure F`. -/
lemma aeval_ne_zero_of_separable_mul_dvd {F : Type*} [Field F] {Q R D : F[X]}
    (hD : D.Separable) (hdvd : Q * R ∣ D) {α : AlgebraicClosure F}
    (hQα : Polynomial.aeval α Q = 0) : Polynomial.aeval α R ≠ 0 := by
  intro hRα
  have hlinQ : Polynomial.X - Polynomial.C α ∣ Q.map (algebraMap F (AlgebraicClosure F)) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact hQα
  have hlinR : Polynomial.X - Polynomial.C α ∣ R.map (algebraMap F (AlgebraicClosure F)) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact hRα
  have hsq : (Polynomial.X - Polynomial.C α) ^ 2 ∣ D.map (algebraMap F (AlgebraicClosure F)) := by
    rw [sq]
    exact dvd_trans (mul_dvd_mul hlinQ hlinR)
      (by rw [← Polynomial.map_mul]; exact Polynomial.map_dvd _ hdvd)
  have hunit := Polynomial.isUnit_of_self_mul_dvd_separable hD.map (by rwa [← sq])
  exact Polynomial.not_isUnit_X_sub_C α hunit

end Papers.arxiv_2108_09333
