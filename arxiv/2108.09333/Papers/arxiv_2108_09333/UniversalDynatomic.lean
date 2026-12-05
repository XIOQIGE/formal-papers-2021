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

public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_2108_09333.DynatomicField
public import Papers.arxiv_2108_09333.GenericDynatomic

import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Papers.arxiv_2108_09333.AlgClosedPolyHelpers

/-!
# Universal Localized Dynatomic Polynomials

This module constructs the universal localized base ring
$\mathbb{Z}[a_0, \dots, a_k, a_k^{-1}]$, the universal generic degree-$k$ polynomial, and the
universal dynatomic and generalized dynatomic polynomials $\Phi_{f,n}^{\mathrm{univ}}(x)$ and
$\Phi_{f,m,n}^{\mathrm{univ}}(x)$ for specialization to arbitrary commutative rings.

## Main declarations
- `Papers.arxiv_2108_09333.UnivPolyRing`, `Papers.arxiv_2108_09333.UnivBaseRing`,
  `Papers.arxiv_2108_09333.UnivField`: the universal polynomial ring, localized base ring, and
  fraction field.
- `Papers.arxiv_2108_09333.univDynatomicPoly`,
  `Papers.arxiv_2108_09333.univGenDynatomicPoly`: the universal dynatomic and generalized
  dynatomic polynomials over `UnivBaseRing k`.
- `Papers.arxiv_2108_09333.univEvalHomOfDeg`: evaluation homomorphism `UnivBaseRing k →+* R`.

## Source correspondence
- Section 2.4 (``): universal localized construction descending to
  arbitrary commutative rings in `DynatomicPolynomials.lean`.
-/

public section

namespace Papers.arxiv_2108_09333

open scoped Polynomial

section UniversalDescent

/-- Universal polynomial ring `ℤ[a_0, ..., a_k]`. -/
abbrev UnivPolyRing (k : ℕ) := MvPolynomial (Fin (k + 1)) ℤ

/-- The leading variable `a_k` in `ℤ[a_0, ..., a_k]`. -/
@[expose]
noncomputable def univLeadingVar (k : ℕ) : UnivPolyRing k :=
  MvPolynomial.X ⟨k, Nat.lt_succ_self k⟩

/-- Universal base ring `ℤ[a_0, ..., a_k, a_k⁻¹]`. -/
abbrev UnivBaseRing (k : ℕ) := Localization.Away (univLeadingVar k)

/-- Universal fraction field `ℚ(a_0, ..., a_k)`. -/
abbrev UnivField (k : ℕ) := FractionRing (UnivBaseRing k)

/-- The generic degree-`k` polynomial over `UnivBaseRing k`. -/
@[expose]
noncomputable def univGenericPoly (k : ℕ) : (UnivBaseRing k)[X] :=
  (genericPoly ℤ k).map (algebraMap (UnivPolyRing k) (UnivBaseRing k))

/-- The generic degree-`k` polynomial over `UnivField k`. -/
@[expose]
noncomputable def univGenericPolyField (k : ℕ) : (UnivField k)[X] :=
  (univGenericPoly k).map (algebraMap (UnivBaseRing k) (UnivField k))

private lemma univLeadingVar_ne_zero (k : ℕ) : univLeadingVar k ≠ 0 :=
  MvPolynomial.X_ne_zero _

scoped instance instIsDomain_UnivBaseRing (k : ℕ) : IsDomain (UnivBaseRing k) :=
  IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (univLeadingVar_ne_zero k)))

private instance instUniqueFactorizationMonoid_UnivBaseRing (k : ℕ) :
    UniqueFactorizationMonoid (UnivBaseRing k) :=
  UniqueFactorizationMonoid.of_isLocalization
    (Submonoid.powers (univLeadingVar k)) (UnivBaseRing k)

private lemma isPrimitive_of_isUnit_leadingCoeff {R : Type*} [CommRing R] {p : R[X]}
    (hp : IsUnit p.leadingCoeff) : p.IsPrimitive := by
  intro r ⟨q, hq⟩
  have hlc : p.leadingCoeff = r * q.coeff p.natDegree := by
    rw [Polynomial.leadingCoeff, hq, Polynomial.coeff_C_mul]
  rw [hlc] at hp
  exact isUnit_of_mul_isUnit_left hp

lemma leadingCoeff_sub_of_natDegree_lt {R : Type*} [CommRing R] {p q : R[X]}
    (hlt : q.natDegree < p.natDegree) : (p - q).leadingCoeff = p.leadingCoeff := by
  have hdeg_sub : (p - q).natDegree = p.natDegree :=
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
  rw [Polynomial.leadingCoeff, hdeg_sub, Polynomial.coeff_sub,
    Polynomial.coeff_eq_zero_of_natDegree_lt hlt, sub_zero, ← Polynomial.leadingCoeff]

lemma isUnit_leadingCoeff_right_of_mul {R : Type*} [CommRing R] {p q r : R[X]}
    (hmul : p * q = r) (hp : IsUnit p.leadingCoeff) (hr : IsUnit r.leadingCoeff) :
    IsUnit q.leadingCoeff := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  · have hq0 : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hmul
      exact hr.ne_zero (by rw [← hmul, Polynomial.leadingCoeff_zero])
    have hpq0 : p.leadingCoeff * q.leadingCoeff ≠ 0 := by
      intro h0
      have hq_lc0 : q.leadingCoeff = 0 := by
        have h1 := congr_arg (fun x ↦ (↑(IsUnit.unit hp)⁻¹ : R) * x) h0
        simpa [← mul_assoc] using h1
      exact Polynomial.leadingCoeff_ne_zero.mpr hq0 hq_lc0
    have hlc : p.leadingCoeff * q.leadingCoeff = r.leadingCoeff := by
      rw [← Polynomial.leadingCoeff_mul' hpq0, hmul]
    rw [← hlc] at hr
    exact isUnit_of_mul_isUnit_right hr

lemma isUnit_leadingCoeff_map_of_isUnit {A R : Type*} [CommRing A] [CommRing R]
    (φ : A →+* R) {P : A[X]} (hP : IsUnit P.leadingCoeff) :
    IsUnit (P.map φ).leadingCoeff := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  · have hφ_lc : φ P.leadingCoeff ≠ 0 := (hP.map φ).ne_zero
    have hdeg : (P.map φ).natDegree = P.natDegree := by
      refine le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff]
      exact hφ_lc
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_map, ← Polynomial.leadingCoeff]
    exact hP.map φ

lemma monic_right_of_mul {R : Type*} [CommRing R] {p q r : R[X]}
    (hmul : p * q = r) (hp : p.Monic) (hr : r.Monic) : q.Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hq0 : q ≠ 0 := fun hq0 ↦ by
      rw [hq0, mul_zero] at hmul
      have h1 := hr.leadingCoeff
      rw [← hmul, Polynomial.leadingCoeff_zero] at h1
      exact zero_ne_one h1
    have hpq0 : p.leadingCoeff * q.leadingCoeff ≠ 0 := by
      rw [hp.leadingCoeff, one_mul]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq0
    rw [Polynomial.Monic]
    calc q.leadingCoeff = 1 * q.leadingCoeff := (one_mul _).symm
      _ = p.leadingCoeff * q.leadingCoeff := by rw [hp.leadingCoeff]
      _ = (p * q).leadingCoeff := (Polynomial.leadingCoeff_mul' hpq0).symm
      _ = r.leadingCoeff := by rw [hmul]
      _ = 1 := hr.leadingCoeff

lemma monic_and_natDegree_polyIterate {R : Type*} [CommRing R] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic) (r : ℕ) :
    (f.polyIterate r).Monic ∧ (f.polyIterate r).natDegree = f.natDegree ^ r := by
  have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
  have : Nontrivial R := ⟨⟨f.leadingCoeff, 0, Polynomial.leadingCoeff_ne_zero.mpr hf0⟩⟩
  induction r with
  | zero =>
    rw [Polynomial.polyIterate_zero, Polynomial.natDegree_X, pow_zero]
    exact ⟨Polynomial.monic_X, rfl⟩
  | succ r ih =>
    rw [Polynomial.polyIterate_succ]
    have hdeg : (f.comp (f.polyIterate r)).natDegree =
        f.natDegree * (f.polyIterate r).natDegree :=
      Polynomial.natDegree_comp_eq_of_mul_ne_zero
        (by simp [hf_monic.leadingCoeff, ih.1.leadingCoeff])
    refine ⟨hf_monic.comp ih.1 (by rw [ih.2]; exact (Nat.pow_pos (by omega)).ne'), ?_⟩
    rw [hdeg, ih.2, pow_succ']

lemma univGenericPoly_natDegree (k : ℕ) : (univGenericPoly k).natDegree = k := by
  dsimp only [univGenericPoly]
  rw [Polynomial.natDegree_map_eq_of_injective
    (IsLocalization.injective (UnivBaseRing k)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (univLeadingVar_ne_zero k)))),
    natDegree_genericPoly]

lemma univGenericPoly_leadingCoeff_isUnit (k : ℕ) :
    IsUnit (univGenericPoly k).leadingCoeff := by
  dsimp only [univGenericPoly]
  rw [Polynomial.leadingCoeff_map_of_injective
    (IsLocalization.injective (UnivBaseRing k)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (univLeadingVar_ne_zero k)))),
    leadingCoeff_genericPoly]
  exact IsLocalization.map_units (UnivBaseRing k) ⟨univLeadingVar k, Submonoid.mem_powers _⟩

lemma univGenericPolyField_natDegree (k : ℕ) : (univGenericPolyField k).natDegree = k := by
  dsimp only [univGenericPolyField]
  rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective _ _),
    univGenericPoly_natDegree]

private lemma univGenericPolyField_iterate_sub_separable {k : ℕ} (hk : 2 ≤ k)
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((univGenericPolyField k).polyIterate (m + n) -
      (univGenericPolyField k).polyIterate m).Separable := by
  let Rℚ := MvPolynomial (Fin (k + 1)) ℚ
  let Lℚ := FractionRing Rℚ
  have hsepℚ := genericPoly_iterate_sub_separable (K := ℚ) hk m hn
  dsimp only at hsepℚ
  let gφ : UnivPolyRing k →+* Lℚ :=
    (algebraMap Rℚ Lℚ).comp (MvPolynomial.map (Int.castRingHom ℚ))
  have hgφ_xk : IsUnit (gφ (univLeadingVar k)) := by
    dsimp only [gφ, univLeadingVar]
    rw [RingHom.comp_apply, MvPolynomial.map_X]
    exact IsUnit.mk0 _ (map_ne_zero_of_mem_nonZeroDivisors _
      (FaithfulSMul.algebraMap_injective Rℚ Lℚ)
      (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero _)))
  let φ : UnivBaseRing k →+* Lℚ := IsLocalization.Away.lift (univLeadingVar k) hgφ_xk
  have hφ_inj : Function.Injective φ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    obtain ⟨⟨a, ⟨_, r, rfl⟩⟩, hxa⟩ :=
      IsLocalization.surj (Submonoid.powers (univLeadingVar k)) x
    have hmul0 :
        φ (x * algebraMap (UnivPolyRing k) (UnivBaseRing k) (univLeadingVar k ^ r)) = 0 := by
      rw [map_mul, hx, zero_mul]
    rw [hxa, IsLocalization.Away.lift_eq] at hmul0
    have ha0 : MvPolynomial.map (Int.castRingHom ℚ) a = 0 :=
      (FaithfulSMul.algebraMap_injective Rℚ Lℚ) (hmul0.trans (map_zero _).symm)
    have ha0' : a = 0 :=
      MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        (ha0.trans (map_zero _).symm)
    have hmul_x : x * algebraMap (UnivPolyRing k) (UnivBaseRing k) (univLeadingVar k ^ r) = 0 := by
      rw [hxa, ha0', map_zero]
    exact (mul_eq_zero.mp hmul_x).resolve_right (by
      rw [map_pow]
      exact pow_ne_zero r (IsLocalization.map_units (UnivBaseRing k)
        ⟨univLeadingVar k, Submonoid.mem_powers _⟩).ne_zero)
  let ψ : UnivField k →+* Lℚ := IsFractionRing.lift hφ_inj
  have hmap_gen : (univGenericPolyField k).map ψ =
      (genericPoly ℚ k).map (algebraMap Rℚ Lℚ) := by
    dsimp only [univGenericPolyField, univGenericPoly]
    rw [Polynomial.map_map, Polynomial.map_map]
    ext i
    simp only [Polynomial.coeff_map, RingHom.comp_apply, ψ, φ, gφ,
      IsFractionRing.lift_algebraMap, IsLocalization.Away.lift_eq]
    by_cases hi : i ≤ k
    · rw [coeff_genericPoly_of_le ℤ k hi, coeff_genericPoly_of_le ℚ k hi, MvPolynomial.map_X]
    · push Not at hi
      rw [coeff_genericPoly_of_gt ℤ k hi, coeff_genericPoly_of_gt ℚ k hi, map_zero, map_zero]
  rw [← Polynomial.separable_map ψ, Polynomial.map_sub, ← polyIterate_map,
    ← polyIterate_map, hmap_gen]
  exact hsepℚ

lemma univ_dynatomicNegProd_dvd_dynatomicPosProd {k : ℕ} (hk : 2 ≤ k)
    {n : ℕ} (hn : 1 ≤ n) :
    dynatomicNegProd (univGenericPoly k) n ∣ dynatomicPosProd (univGenericPoly k) n := by
  have hprim : (dynatomicNegProd (univGenericPoly k) n).IsPrimitive :=
    isPrimitive_of_isUnit_leadingCoeff (isUnit_leadingCoeff_dynatomicNegProd
      (by rw [univGenericPoly_natDegree]; exact hk) (univGenericPoly_leadingCoeff_isUnit k) hn)
  refine hprim.dvd_of_fraction_map_dvd_fraction_map (K := UnivField k) ?_
  have hmap_poly :
      (univGenericPoly k).map (algebraMap (UnivBaseRing k) (UnivField k)) =
        univGenericPolyField k := rfl
  rw [dynatomicNegProd_map, dynatomicPosProd_map, hmap_poly]
  exact ⟨dynatomicPolyField (univGenericPolyField k) n,
    (dynatomicNegProd_mul_dynatomicPolyField
      (by rw [univGenericPolyField_natDegree]; exact hk) hn).symm⟩

/-- Universal `n`-th dynatomic polynomial over `UnivBaseRing k`. -/
noncomputable def univDynatomicPoly {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : (UnivBaseRing k)[X] := by
  classical
  exact if hn : 1 ≤ n then
    Classical.choose (univ_dynatomicNegProd_dvd_dynatomicPosProd hk hn)
  else 0

lemma univ_dynatomicNegProd_mul_dynatomicPoly {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    dynatomicNegProd (univGenericPoly k) n * univDynatomicPoly hk n =
      dynatomicPosProd (univGenericPoly k) n := by
  dsimp only [univDynatomicPoly]
  rw [dite_eq_left hn]
  exact (Classical.choose_spec (univ_dynatomicNegProd_dvd_dynatomicPosProd hk hn)).symm

lemma univDynatomicPoly_map_field {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    (univDynatomicPoly hk n).map (algebraMap (UnivBaseRing k) (UnivField k)) =
      dynatomicPolyField (univGenericPolyField k) n := by
  let ι := algebraMap (UnivBaseRing k) (UnivField k)
  have hmap_poly : (univGenericPoly k).map ι = univGenericPolyField k := rfl
  have hmul : dynatomicNegProd (univGenericPolyField k) n * (univDynatomicPoly hk n).map ι =
      dynatomicPosProd (univGenericPolyField k) n := by
    rw [← hmap_poly, ← dynatomicNegProd_map, ← Polynomial.map_mul,
      univ_dynatomicNegProd_mul_dynatomicPoly hk hn, dynatomicPosProd_map]
  have hD_unit : IsUnit (dynatomicNegProd (univGenericPolyField k) n).leadingCoeff := by
    refine isUnit_leadingCoeff_dynatomicNegProd
      (by rw [univGenericPolyField_natDegree]; exact hk) ?_ hn
    rw [← hmap_poly]
    exact isUnit_leadingCoeff_map_of_isUnit ι (univGenericPoly_leadingCoeff_isUnit k)
  have hD0 : dynatomicNegProd (univGenericPolyField k) n ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mp hD_unit.ne_zero
  exact mul_left_cancel₀ hD0
    (hmul.trans (dynatomicNegProd_mul_dynatomicPolyField
      (by rw [univGenericPolyField_natDegree]; exact hk) hn).symm)

lemma univDynatomicPoly_leadingCoeff_isUnit {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (univDynatomicPoly hk n).leadingCoeff := by
  have hmul := univ_dynatomicNegProd_mul_dynatomicPoly hk hn
  have hN_unit := isUnit_leadingCoeff_dynatomicPosProd
    (by rw [univGenericPoly_natDegree]; exact hk) (univGenericPoly_leadingCoeff_isUnit k) hn
  have hD_unit := isUnit_leadingCoeff_dynatomicNegProd
    (by rw [univGenericPoly_natDegree]; exact hk) (univGenericPoly_leadingCoeff_isUnit k) hn
  exact isUnit_leadingCoeff_right_of_mul hmul hD_unit hN_unit

private lemma univDynatomicPoly_dvd_comp {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    univDynatomicPoly hk n ∣ (univDynatomicPoly hk n).comp (univGenericPoly k) := by
  have hprim : (univDynatomicPoly hk n).IsPrimitive :=
    isPrimitive_of_isUnit_leadingCoeff (univDynatomicPoly_leadingCoeff_isUnit hk hn)
  refine hprim.dvd_of_fraction_map_dvd_fraction_map (K := UnivField k) ?_
  rw [Polynomial.map_comp, univDynatomicPoly_map_field hk hn]
  let fL := univGenericPolyField k
  have hfL_deg : 2 ≤ fL.natDegree := by
    dsimp only [fL]
    rw [univGenericPolyField_natDegree]
    exact hk
  have hsep_n : (fL.polyIterate n - Polynomial.X).Separable := by
    simpa only [zero_add, Polynomial.polyIterate_zero] using
      univGenericPolyField_iterate_sub_separable hk 0 hn
  have hdvd_n : dynatomicPolyField fL n ∣ fL.polyIterate n - Polynomial.X := by
    rw [← prod_dynatomicPolyField hfL_deg hn]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩)
  refine dvd_of_separable_of_aeval_eq_zero (hsep_n.of_dvd hdvd_n) fun α hα ↦ ?_
  rw [Polynomial.aeval_comp]
  have hα_n : Polynomial.aeval α (fL.polyIterate n - Polynomial.X) = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd_n
    rw [hQ, map_mul, hα, zero_mul]
  rw [map_sub, Polynomial.aeval_X, sub_eq_zero] at hα_n
  have hfα_n :
      Polynomial.aeval (Polynomial.aeval α fL) (fL.polyIterate n - Polynomial.X) = 0 := by
    rw [map_sub, Polynomial.aeval_X, ← Polynomial.aeval_comp,
      ← Polynomial.polyIterate_succ_right, Polynomial.polyIterate_succ,
      Polynomial.aeval_comp, hα_n, sub_self]
  rw [← prod_dynatomicPolyField hfL_deg hn, map_prod, Finset.prod_eq_zero_iff] at hfα_n
  obtain ⟨d, hd, hα_d⟩ := hfα_n
  by_cases hdn : d = n
  · rwa [← hdn]
  · exfalso
    have hd_dvd_n : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hα_d_sub : Polynomial.aeval α (fL.polyIterate d - Polynomial.X) = 0 := by
      have hfα_d : Polynomial.aeval (Polynomial.aeval α fL)
          (fL.polyIterate d - Polynomial.X) = 0 := by
        rw [← prod_dynatomicPolyField hfL_deg hd_pos, map_prod]
        exact Finset.prod_eq_zero (Nat.mem_divisors.mpr ⟨dvd_refl d, by omega⟩) hα_d
      rw [map_sub, Polynomial.aeval_X, ← Polynomial.aeval_comp,
        ← Polynomial.polyIterate_succ_right, Polynomial.polyIterate_succ,
        Polynomial.aeval_comp, sub_eq_zero] at hfα_d
      have hcomm : n - 1 + (d + 1) = d + n := by omega
      have h_step : Polynomial.aeval α (fL.polyIterate (n - 1 + (d + 1))) =
          Polynomial.aeval α (fL.polyIterate (n - 1 + 1)) := by
        calc Polynomial.aeval α (fL.polyIterate (n - 1 + (d + 1)))
            = Polynomial.aeval α ((fL.polyIterate (n - 1)).comp (fL.polyIterate (d + 1))) := by
                rw [Polynomial.polyIterate_add]
          _ = Polynomial.aeval (Polynomial.aeval α (fL.polyIterate (d + 1)))
                (fL.polyIterate (n - 1)) := by rw [Polynomial.aeval_comp]
          _ = Polynomial.aeval (Polynomial.aeval (Polynomial.aeval α (fL.polyIterate d)) fL)
                (fL.polyIterate (n - 1)) := by
                rw [Polynomial.polyIterate_succ, Polynomial.aeval_comp]
          _ = Polynomial.aeval (Polynomial.aeval α fL) (fL.polyIterate (n - 1)) := by
                rw [hfα_d]
          _ = Polynomial.aeval α ((fL.polyIterate (n - 1)).comp fL) := by
                rw [← Polynomial.aeval_comp]
          _ = Polynomial.aeval α (fL.polyIterate (n - 1 + 1)) := by
                rw [← Polynomial.polyIterate_succ_right]
      rw [Nat.sub_add_cancel hn, hα_n, hcomm, Polynomial.polyIterate_add,
        Polynomial.aeval_comp, hα_n] at h_step
      rw [map_sub, Polynomial.aeval_X, sub_eq_zero]
      exact h_step
    have hmul_dvd : dynatomicPolyField fL n * (fL.polyIterate d - Polynomial.X) ∣
        fL.polyIterate n - Polynomial.X := by
      rw [← prod_dynatomicPolyField hfL_deg hn, ← prod_dynatomicPolyField hfL_deg hd_pos]
      have hsub_div : d.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd (by omega) hd_dvd_n
      have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
      have hn_not_d : n ∉ d.divisors := fun hmem ↦
        hdn (dvd_antisymm hd_dvd_n (Nat.dvd_of_mem_divisors hmem))
      have hrest_dvd : (∏ j ∈ n.divisors.erase n, dynatomicPolyField fL j) ∣
          ∏ j ∈ n.divisors, dynatomicPolyField fL j :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset n n.divisors)
      have hd_sub_erase : d.divisors ⊆ n.divisors.erase n := by
        intro x hx
        rw [Finset.mem_erase]
        exact ⟨fun hxn ↦ hn_not_d (hxn ▸ hx), hsub_div hx⟩
      have hd_dvd_erase : (∏ j ∈ d.divisors, dynatomicPolyField fL j) ∣
          ∏ j ∈ n.divisors.erase n, dynatomicPolyField fL j :=
        Finset.prod_dvd_prod_of_subset _ _ _ hd_sub_erase
      rw [← Finset.mul_prod_erase n.divisors _ hn_mem]
      exact mul_dvd_mul_left _ hd_dvd_erase
    exact aeval_ne_zero_of_separable_mul_dvd hsep_n hmul_dvd hα hα_d_sub

lemma univDynatomicPoly_dvd_comp_iterate {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) :
    (univDynatomicPoly hk n).comp ((univGenericPoly k).polyIterate m) ∣
      (univDynatomicPoly hk n).comp ((univGenericPoly k).polyIterate (m + 1)) := by
  rw [Polynomial.polyIterate_succ, ← Polynomial.comp_assoc]
  obtain ⟨Q, hQ⟩ := univDynatomicPoly_dvd_comp hk hn
  refine ⟨Q.comp ((univGenericPoly k).polyIterate m), ?_⟩
  rw [hQ, Polynomial.mul_comp]

/-- Universal `(m, n)`-th generalized dynatomic polynomial over `UnivBaseRing k`. -/
@[expose]
noncomputable def univGenDynatomicPoly {k : ℕ} (hk : 2 ≤ k) (m n : ℕ) :
    (UnivBaseRing k)[X] := by
  classical
  exact match m with
  | 0 => univDynatomicPoly hk n
  | m + 1 =>
    if hn : 1 ≤ n then
      Classical.choose (univDynatomicPoly_dvd_comp_iterate hk hn m)
    else 0

lemma univGenDynatomicPoly_zero {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    univGenDynatomicPoly hk 0 n = univDynatomicPoly hk n :=
  rfl

lemma univ_mul_genDynatomicPoly_succ {k : ℕ} (hk : 2 ≤ k) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (univDynatomicPoly hk n).comp ((univGenericPoly k).polyIterate m) *
      univGenDynatomicPoly hk (m + 1) n =
      (univDynatomicPoly hk n).comp ((univGenericPoly k).polyIterate (m + 1)) := by
  dsimp only [univGenDynatomicPoly]
  rw [dite_eq_left hn]
  exact (Classical.choose_spec (univDynatomicPoly_dvd_comp_iterate hk hn m)).symm

lemma univGenDynatomicPoly_leadingCoeff_isUnit {k : ℕ} (hk : 2 ≤ k) (m : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (univGenDynatomicPoly hk m n).leadingCoeff := by
  have hinj : Function.Injective (algebraMap (UnivBaseRing k) (UnivField k)) :=
    FaithfulSMul.algebraMap_injective _ _
  have hprod_dyn : ∀ d : ℕ, 1 ≤ d →
      ∏ j ∈ d.divisors, univDynatomicPoly hk j =
        (univGenericPoly k).polyIterate d - Polynomial.X := by
    intro d hd
    apply Polynomial.map_injective _ hinj
    rw [Polynomial.map_prod, Polynomial.map_sub, ← polyIterate_map, Polynomial.map_X]
    have hprod_eq : ∏ j ∈ d.divisors,
        (univDynatomicPoly hk j).map
          (algebraMap (UnivBaseRing k) (UnivField k)) =
        ∏ j ∈ d.divisors, dynatomicPolyField (univGenericPolyField k) j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      exact univDynatomicPoly_map_field hk (Nat.pos_of_mem_divisors hj)
    rw [hprod_eq]
    exact prod_dynatomicPolyField (by rw [univGenericPolyField_natDegree]; exact hk) hd
  have hprod_range : ∀ r : ℕ, {j : ℕ} → 1 ≤ j →
      ∏ i ∈ Finset.range (r + 1), univGenDynatomicPoly hk i j =
        (univDynatomicPoly hk j).comp ((univGenericPoly k).polyIterate r) := by
    intro r
    induction r with
    | zero =>
      intro j _
      rw [Finset.range_one, Finset.prod_singleton]
      dsimp only [univGenDynatomicPoly]
      rw [Polynomial.polyIterate_zero, Polynomial.comp_X]
    | succ r ih =>
      intro j hj
      rw [Finset.prod_range_succ, ih hj, univ_mul_genDynatomicPoly_succ hk r hj]
  have hprod_iter :
      (univGenericPoly k).polyIterate (m + n) - (univGenericPoly k).polyIterate m =
        ∏ i ∈ Finset.range (m + 1), ∏ j ∈ n.divisors, univGenDynatomicPoly hk i j := by
    rw [Finset.prod_comm]
    have hinner : ∏ j ∈ n.divisors, ∏ i ∈ Finset.range (m + 1), univGenDynatomicPoly hk i j =
        ∏ j ∈ n.divisors, (univDynatomicPoly hk j).comp ((univGenericPoly k).polyIterate m) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      exact hprod_range m (Nat.pos_of_mem_divisors hj)
    rw [hinner, ← Polynomial.prod_comp, hprod_dyn n hn,
      Polynomial.sub_comp, Polynomial.X_comp, ← Polynomial.polyIterate_add, Nat.add_comm n m]
  have hf_deg : 2 ≤ (univGenericPoly k).natDegree := by
    rw [univGenericPoly_natDegree]; exact hk
  have hf_lc := univGenericPoly_leadingCoeff_isUnit k
  have hsub_unit :
      IsUnit ((univGenericPoly k).polyIterate (m + n) -
        (univGenericPoly k).polyIterate m).leadingCoeff := by
    have hdeg_mn : ((univGenericPoly k).polyIterate (m + n)).natDegree =
        (univGenericPoly k).natDegree ^ (m + n) :=
      Polynomial.natDegree_polyIterate _ (m + n)
    have hdeg_m : ((univGenericPoly k).polyIterate m).natDegree =
        (univGenericPoly k).natDegree ^ m :=
      Polynomial.natDegree_polyIterate _ m
    have hlt : ((univGenericPoly k).polyIterate m).natDegree <
        ((univGenericPoly k).polyIterate (m + n)).natDegree := by
      rw [hdeg_mn, hdeg_m]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    rw [leadingCoeff_sub_of_natDegree_lt hlt]
    have h1 := (isUnit_leadingCoeff_polyIterate_sub_X hf_deg hf_lc (by omega : 1 ≤ m + n)).1
    have hltX : (Polynomial.X (R := UnivBaseRing k)).natDegree <
        ((univGenericPoly k).polyIterate (m + n)).natDegree := by
      rw [Polynomial.natDegree_X, hdeg_mn]
      have : 2 ≤ (univGenericPoly k).natDegree ^ (m + n) :=
        le_trans hf_deg (Nat.le_self_pow (by omega) _)
      omega
    rwa [leadingCoeff_sub_of_natDegree_lt hltX] at h1
  rw [hprod_iter] at hsub_unit
  have hdvd : univGenDynatomicPoly hk m n ∣
      ∏ i ∈ Finset.range (m + 1), ∏ j ∈ n.divisors, univGenDynatomicPoly hk i j := by
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.self_mem_range_succ m))
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩)
  obtain ⟨Q, hQ⟩ := hdvd
  rw [hQ, Polynomial.leadingCoeff_mul] at hsub_unit
  exact isUnit_of_mul_isUnit_left hsub_unit

/-- Evaluation homomorphism `UnivBaseRing k →+* R` specializing `a_i ↦ f.coeff i`. -/
@[expose]
noncomputable def univEvalHomOfDeg {R : Type*} [CommRing R] (k : ℕ) (f : R[X])
    (hf_lc : IsUnit (f.coeff k)) :
    UnivBaseRing k →+* R :=
  IsLocalization.Away.lift (univLeadingVar k) (by simpa [univLeadingVar] using hf_lc)
    (g := MvPolynomial.eval₂Hom (Int.castRingHom R)
      fun i : Fin (k + 1) ↦ f.coeff i.val)

lemma univEvalHomOfDeg_algebraMap_X {R : Type*} [CommRing R] (k : ℕ) (f : R[X])
    (hf_lc : IsUnit (f.coeff k)) (i : Fin (k + 1)) :
    univEvalHomOfDeg k f hf_lc
      (algebraMap (UnivPolyRing k) (UnivBaseRing k) (MvPolynomial.X i)) = f.coeff i.val := by
  dsimp only [univEvalHomOfDeg]
  rw [IsLocalization.Away.lift_eq, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

lemma univEvalHomOfDeg_comp_algebraMap {R : Type*} [CommRing R] (k : ℕ) (f : R[X])
    (hf_lc : IsUnit (f.coeff k)) :
    (univEvalHomOfDeg k f hf_lc).comp (algebraMap (UnivPolyRing k) (UnivBaseRing k)) =
      MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i : Fin (k + 1) ↦ f.coeff i.val) := by
  dsimp only [univEvalHomOfDeg]
  rw [IsLocalization.Away.lift_comp]

lemma univGenericPoly_map_univEvalHomOfDeg {R : Type*} [CommRing R] (k : ℕ) (f : R[X])
    (hf_deg : f.natDegree ≤ k) (hf_lc : IsUnit (f.coeff k)) :
    (univGenericPoly k).map (univEvalHomOfDeg k f hf_lc) = f := by
  dsimp only [univGenericPoly, univEvalHomOfDeg]
  rw [Polynomial.map_map]
  ext i
  simp only [Polynomial.coeff_map, RingHom.comp_apply, IsLocalization.Away.lift_eq]
  by_cases hi : i ≤ k
  · rw [coeff_genericPoly_of_le ℤ k hi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  · push Not at hi
    rw [coeff_genericPoly_of_gt ℤ k hi, map_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf_deg hi)]

end UniversalDescent

end Papers.arxiv_2108_09333
