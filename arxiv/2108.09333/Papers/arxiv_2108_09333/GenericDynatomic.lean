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

public import PaperLib.Dynamics.Polynomial.IterateTaylorCongruence
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Generic Separability of Polynomial Iterates

This module formalizes Lemma 2.13 (``) of Doyle–Fili–Hyde:
for any field $K$, any degree $k \ge 2$, and any integers $m \ge 0$ and $n \ge 1$, the polynomial
$f^{m+n}(x) - f^m(x)$ is separable over $K(a_0, \dots, a_k)$ for the generic degree-$k$
polynomial $f(x) = a_k x^k + \dots + a_0 \in K(a_0, \dots, a_k)[x]$. (The algebraic-closure
divisibility helpers and discriminant corollary appear in `AlgClosedPolyHelpers.lean` and
`GenericDiscriminant.lean`.)

## Main declarations
- `Papers.arxiv_2108_09333.genericPoly`: the generic degree-$k$ polynomial
  $\sum_{i=0}^k a_i X^i \in R[a_0, \dots, a_k][X]$.
- `Papers.arxiv_2108_09333.specialize_X_pow_add_X_separable`: separability of
  $f_t^{m+n}(x) - f_t^m(x)$ for $f_t(x) = x^k + t x \in K(t)[x]$
  when $\mathrm{char}(K) \mid k$.
- `Papers.arxiv_2108_09333.specialize_X_pow_add_C_separable`: separability of
  $f_t^{m+n}(x) - f_t^m(x)$ for $f_t(x) = x^k + t \in K(t)[x]$ when $\mathrm{char}(K) \nmid k$
  via Morton's valuation argument.
- `Papers.arxiv_2108_09333.genericPoly_iterate_sub_separable`: separability part of
  Lemma 2.13 over $K(a_0, \dots, a_k)$.

## Source correspondence
- Section 2.4 (``): `genericPoly`,
  `specialize_X_pow_add_X_separable`, `specialize_X_pow_add_C_separable`,
  `genericPoly_iterate_sub_separable`.
-/

public section

namespace Papers.arxiv_2108_09333

open scoped Polynomial

/-! ### Auxiliary polynomial iteration, separability, and divisibility lemmas -/

lemma polyIterate_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (f : R[X]) (n : ℕ) :
    (f.map φ).polyIterate n = (f.polyIterate n).map φ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Polynomial.polyIterate_succ, Polynomial.polyIterate_succ, ih, Polynomial.map_comp]

private lemma sub_dvd_comp_sub_comp_gd {R : Type*} [CommRing R] (P A B : R[X]) :
    A - B ∣ P.comp A - P.comp B := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.add_comp, add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n c =>
    rw [Polynomial.monomial_comp, Polynomial.monomial_comp, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow A B n) _

lemma polyIterate_sub_dvd_of_dvd {R : Type*} [CommRing R] (f : R[X]) {a b : ℕ} (hab : a ∣ b) :
    f.polyIterate a - Polynomial.X ∣ f.polyIterate b - Polynomial.X := by
  obtain ⟨t, rfl⟩ := hab
  have hstep : ∀ (P : R[X]) (r : ℕ), P - Polynomial.X ∣ P.polyIterate r - Polynomial.X := by
    intro P r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Polynomial.polyIterate_succ]
      have hsplit : P.comp (P.polyIterate r) - Polynomial.X =
          (P.comp (P.polyIterate r) - P.comp Polynomial.X) + (P - Polynomial.X) := by
        rw [Polynomial.comp_X]
        ring
      rw [hsplit]
      exact dvd_add (dvd_trans ih (sub_dvd_comp_sub_comp_gd P _ _)) (dvd_refl _)
  rw [Polynomial.polyIterate_mul]
  exact hstep (f.polyIterate a) t

private lemma map_resultant_gd {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (P Q : A[X]) (m n : ℕ) :
    (P.map φ).resultant (Q.map φ) m n = φ (P.resultant Q m n) := by
  simp only [Polynomial.resultant]
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.sylvester, Polynomial.sylvester,
    Matrix.of_apply, Matrix.of_apply]
  cases j using Fin.addCases <;> simp [Polynomial.coeff_map, apply_ite φ]

private lemma separable_of_discr_ne_zero_gd {F : Type*} [Field F] {P : F[X]}
    (hdeg : 0 < P.degree) (hdiscr : P.discr ≠ 0) : P.Separable := by
  have hres := Polynomial.resultant_deriv hdeg
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_degree_gt hdeg
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hsign : ((-1 : F) ^ (P.natDegree * (P.natDegree - 1) / 2)) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hres0 : Polynomial.resultant P P.derivative P.natDegree (P.natDegree - 1) ≠ 0 := by
    rw [hres]
    exact mul_ne_zero (mul_ne_zero hsign hlc) hdiscr
  have hres0' : Polynomial.resultant P P.derivative ≠ 0 := by
    have hderiv_deg : P.derivative.natDegree ≤ P.natDegree - 1 :=
      Polynomial.natDegree_derivative_le P
    by_contra h0
    have h_eq : Polynomial.resultant P P.derivative P.natDegree (P.natDegree - 1) =
        P.leadingCoeff ^ ((P.natDegree - 1) - P.derivative.natDegree) *
          Polynomial.resultant P P.derivative := by
      have hadd := Polynomial.resultant_add_right_deg P P.derivative P.natDegree
        P.derivative.natDegree ((P.natDegree - 1) - P.derivative.natDegree) le_rfl
      rw [Nat.add_sub_of_le hderiv_deg] at hadd
      exact hadd
    rw [h_eq, h0, mul_zero] at hres0
    exact hres0 rfl
  by_contra hsep
  exact hres0' (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hP0, hsep⟩)

/-! ### Lemma 2.13: Generic separability in all characteristics -/

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- The generic degree-`k` polynomial `∑_{i=0}^k a_i X^i ∈ R[a_0, ..., a_k][X]`. -/
@[expose]
noncomputable def genericPoly (R : Type*) [CommRing R] (k : ℕ) :
    (MvPolynomial (Fin (k + 1)) R)[X] :=
  ∑ i : Fin (k + 1), Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i.val

lemma coeff_genericPoly_of_le (R : Type*) [CommRing R] (k : ℕ) {i : ℕ} (hi : i ≤ k) :
    (genericPoly R k).coeff i = MvPolynomial.X ⟨i, Nat.lt_succ_of_le hi⟩ := by
  unfold genericPoly
  rw [coeff_finset_sum]
  rw [Finset.sum_eq_single ⟨i, Nat.lt_succ_of_le hi⟩]
  · simp
  · intro j _ hj
    have hji : i ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
    simp [hji]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

lemma coeff_genericPoly_of_gt (R : Type*) [CommRing R] (k : ℕ) {i : ℕ} (hi : k < i) :
    (genericPoly R k).coeff i = 0 := by
  unfold genericPoly
  rw [coeff_finset_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hji : i ≠ j.val := by omega
  simp [hji]

lemma natDegree_genericPoly (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    (genericPoly R k).natDegree = k := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    exact coeff_genericPoly_of_gt R k hi
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_genericPoly_of_le R k le_rfl]
    exact MvPolynomial.X_ne_zero _

lemma leadingCoeff_genericPoly (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    (genericPoly R k).leadingCoeff = MvPolynomial.X ⟨k, Nat.lt_succ_self k⟩ := by
  rw [Polynomial.leadingCoeff, natDegree_genericPoly, coeff_genericPoly_of_le R k le_rfl]

lemma genericPoly_map_eval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {k : ℕ} (f : S[X]) (hf : f.natDegree ≤ k) :
    (genericPoly R k).map (MvPolynomial.eval₂Hom φ fun i : Fin (k + 1) ↦ f.coeff i.val) = f := by
  ext i
  rw [Polynomial.coeff_map]
  by_cases hi : i ≤ k
  · rw [coeff_genericPoly_of_le R k hi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  · push Not at hi
    rw [coeff_genericPoly_of_gt R k hi, map_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hi)]

/-- Case `p ∣ k` (`(k : K) = 0`) of Lemma 2.13: for `f_t(x) = x^k + t x ∈ K(t)[x]`,
`f_t^{m+n}(x) - f_t^m(x)` has constant nonzero derivative `t^{m+n} - t^m`, hence is separable. -/
theorem specialize_X_pow_add_X_separable {K : Type*} [Field K] {k : ℕ}
    (hk0 : (k : K) = 0) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let F := RatFunc K
    let ft : F[X] := Polynomial.X ^ k + Polynomial.C RatFunc.X * Polynomial.X
    (ft.polyIterate (m + n) - ft.polyIterate m).Separable := by
  intro F ft
  have hkF : (k : F) = 0 := by
    rw [show (k : F) = algebraMap K F (k : K) by simp, hk0, map_zero]
  have hderiv_ft : ft.derivative = Polynomial.C RatFunc.X := by
    dsimp only [ft]
    rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X,
      hkF, map_zero, zero_mul, zero_add]
  have hderiv_iter : ∀ r : ℕ, (ft.polyIterate r).derivative = Polynomial.C (RatFunc.X ^ r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Polynomial.polyIterate_succ, Polynomial.derivative_comp, hderiv_ft, ih,
        Polynomial.C_comp, ← map_mul, mul_comm, ← pow_succ']
  rw [Polynomial.separable_def', Polynomial.derivative_sub, hderiv_iter, hderiv_iter,
    ← Polynomial.C_sub]
  have hne : (RatFunc.X : F) ^ (m + n) - RatFunc.X ^ m ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    have hX : (RatFunc.X : F) = algebraMap K[X] F Polynomial.X := rfl
    rw [hX, ← map_pow, ← map_pow] at heq
    have hpoly := FaithfulSMul.algebraMap_injective K[X] F heq
    have hdeg := congr_arg Polynomial.natDegree hpoly
    simp only [Polynomial.natDegree_X_pow] at hdeg
    omega
  refine ⟨0, Polynomial.C ((RatFunc.X ^ (m + n) - RatFunc.X ^ m)⁻¹), ?_⟩
  rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ hne, Polynomial.C_1]

/-- Helper: for `f_t(x) = x^k + t ∈ R[x]`, `(f_t^r)'(x) = k^r ∏_{i < r} (f_t^i(x))^{k-1}`. -/
private lemma derivative_polyIterate_X_pow_add_C {R : Type*} [CommRing R] (k : ℕ) (t : R) (r : ℕ) :
    ((Polynomial.X ^ k + Polynomial.C t : R[X]).polyIterate r).derivative =
      Polynomial.C ((k : R) ^ r) *
        ∏ i ∈ Finset.range r,
          ((Polynomial.X ^ k + Polynomial.C t : R[X]).polyIterate i) ^ (k - 1) := by
  set ft : R[X] := Polynomial.X ^ k + Polynomial.C t
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Polynomial.polyIterate_succ, Polynomial.derivative_comp, ih]
    have hft : ft.derivative = Polynomial.C (k : R) * Polynomial.X ^ (k - 1) := by
      dsimp only [ft]
      rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero]
    rw [hft, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
      Finset.prod_range_succ, pow_succ']
    simp only [map_mul]
    ring

/-- Case `p ∤ k` (`(k : K) ≠ 0`) of Lemma 2.13: for `f_t(x) = x^k + t ∈ K(t)[x]`,
`f_t^{m+n}(x) - f_t^m(x)` is separable over `K(t)`. -/
theorem specialize_X_pow_add_C_separable {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (hk0 : (k : K) ≠ 0) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let F := RatFunc K
    let ft : F[X] := Polynomial.X ^ k + Polynomial.C RatFunc.X
    (ft.polyIterate (m + n) - ft.polyIterate m).Separable := by
  intro F ft
  let E := AlgebraicClosure F
  let t : E := algebraMap F E RatFunc.X
  have ht_not_alg : ¬ IsAlgebraic K t := by
    rintro ⟨p, hp0, hpeval⟩
    have hmap_eq : Polynomial.aeval t p = algebraMap F E (algebraMap K[X] F p) := by
      clear hp0 hpeval
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq => simp [ihp, ihq]
      | monomial i a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
          map_mul, map_pow, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply K F E]
    rw [hmap_eq] at hpeval
    have hpF : algebraMap K[X] F p = 0 :=
      (algebraMap F E).injective (hpeval.trans (map_zero _).symm)
    exact hp0 (FaithfulSMul.algebraMap_injective K[X] F (hpF.trans (map_zero _).symm))
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (by omega : 0 < k)
  have hs_ne : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hs
    exact ht_not_alg (hs ▸ isAlgebraic_zero)
  let A : Subring E := (Polynomial.aeval s⁻¹ : K[X] →ₐ[K] E).toRingHom.range
  let I : Ideal A := Ideal.span {⟨s⁻¹, ⟨Polynomial.X, by simp⟩⟩}
  have hI_ne_top : I ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨⟨_, P, rfl⟩, hu⟩
    have hu_eq : s⁻¹ * Polynomial.aeval s⁻¹ P = 1 := (congr_arg Subtype.val hu).symm
    let N := P.natDegree
    let Q : K[X] := Polynomial.X ^ (N + 1) -
      ∑ i ∈ Finset.range (N + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (N - i)
    have hQ_monic : Q.Monic := by
      refine Polynomial.monic_X_pow_sub ?_
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      dsimp only [N]
      rw [Finset.sup_lt_iff]
      · intro i hi
        rw [Finset.mem_range] at hi
        exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.sub_lt_succ P.natDegree i))
      · exact WithBot.bot_lt_coe (P.natDegree + 1)
    have hQ_eval : Polynomial.aeval s Q = 0 := by
      dsimp only [Q]
      rw [map_sub, map_sum, Polynomial.aeval_X_pow]
      have hmul : s ^ (N + 1) * (s⁻¹ * Polynomial.aeval s⁻¹ P) = s ^ (N + 1) := by
        rw [hu_eq, mul_one]
      dsimp only [N] at hmul ⊢
      have hsum_eq : ∑ i ∈ Finset.range (P.natDegree + 1),
          s ^ (P.natDegree + 1) * (s⁻¹ * (algebraMap K E (P.coeff i) * (s⁻¹) ^ i)) =
          ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.aeval s
            (Polynomial.C (P.coeff i) * Polynomial.X ^ (P.natDegree - i)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, inv_pow]
        have hpow : s ^ (P.natDegree + 1) * (s⁻¹ * (s ^ i)⁻¹) = s ^ (P.natDegree - i) := by
          have hsub : P.natDegree + 1 = (P.natDegree - i) + (i + 1) := by omega
          rw [hsub, pow_add, pow_succ']
          calc s ^ (P.natDegree - i) * (s * s ^ i) * (s⁻¹ * (s ^ i)⁻¹)
              = s ^ (P.natDegree - i) * ((s * s⁻¹) * (s ^ i * (s ^ i)⁻¹)) := by ring
            _ = s ^ (P.natDegree - i) := by
              rw [mul_inv_cancel₀ hs_ne, mul_inv_cancel₀ (pow_ne_zero i hs_ne), mul_one, mul_one]
        calc s ^ (P.natDegree + 1) * (s⁻¹ * (algebraMap K E (P.coeff i) * (s ^ i)⁻¹))
            = algebraMap K E (P.coeff i) * (s ^ (P.natDegree + 1) * (s⁻¹ * (s ^ i)⁻¹)) := by ring
          _ = algebraMap K E (P.coeff i) * s ^ (P.natDegree - i) := by rw [hpow]
      have hmul' : ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.aeval s
          (Polynomial.C (P.coeff i) * Polynomial.X ^ (P.natDegree - i)) =
          s ^ (P.natDegree + 1) := by
        rw [← hsum_eq, ← Finset.mul_sum, ← Finset.mul_sum]
        simpa only [Polynomial.aeval_eq_sum_range, Algebra.smul_def] using hmul
      exact sub_eq_zero.mpr hmul'.symm
    have hs_alg : IsAlgebraic K s := ⟨Q, hQ_monic.ne_zero, hQ_eval⟩
    have ht_alg : IsAlgebraic K t := by
      rw [← hs]
      exact hs_alg.pow k
    exact ht_not_alg ht_alg
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI_ne_top
  let v := B.valuation
  have hsinv_nonunit : s⁻¹ ∈ B.nonunits :=
    hIB ⟨⟨s⁻¹, ⟨Polynomial.X, by simp⟩⟩, Ideal.subset_span rfl, rfl⟩
  have hvs_inv : v s⁻¹ < 1 := B.mem_nonunits_iff.mp hsinv_nonunit
  have hvs_gt : 1 < v s := by
    have hpos : 0 < v s⁻¹ := lt_of_le_of_ne zero_le fun h0 ↦
      inv_ne_zero hs_ne ((Valuation.zero_iff v).mp h0.symm)
    have h1 : 1 < (v s⁻¹)⁻¹ := (one_lt_inv₀ hpos).mpr hvs_inv
    rwa [map_inv₀, inv_inv] at h1
  have hvt : v t = v s ^ k := by
    rw [← hs, map_pow]
  have hvt_gt : v s < v t := by
    rw [hvt]
    exact lt_self_pow₀ hvs_gt (by omega)
  let G : F[X] := ft.polyIterate (m + n) - ft.polyIterate m
  have hG_deg : G.natDegree = k ^ (m + n) := by
    have hft_deg : ft.natDegree = k := by
      dsimp only [ft]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow k
      · rw [Polynomial.natDegree_X_pow k, Polynomial.natDegree_C]
        omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_polyIterate, hft_deg]
    · rw [Polynomial.natDegree_polyIterate, Polynomial.natDegree_polyIterate, hft_deg]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hG_pos : 0 < G.degree := by
    rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by
      simp [h0] at hG_deg
      have := Nat.pow_pos (a := k) (n := m + n) (by omega)
      omega), hG_deg]
    exact WithBot.coe_lt_coe.mpr (Nat.pow_pos (by omega))
  by_contra hnot_sep
  have hG_map_not_sep : ¬ (G.map (algebraMap F E)).Separable := fun h ↦
    hnot_sep ((Polynomial.separable_map (algebraMap F E)).mp h)
  have hG_map_pos : 0 < (G.map (algebraMap F E)).degree := by
    rwa [Polynomial.degree_map_eq_of_injective (algebraMap F E).injective]
  have hdiscr0 : (G.map (algebraMap F E)).discr = 0 := by
    by_contra hd0
    exact hG_map_not_sep (separable_of_discr_ne_zero_gd hG_map_pos hd0)
  have hres0 : Polynomial.resultant (G.map (algebraMap F E))
      (G.map (algebraMap F E)).derivative = 0 := by
    have hderiv_deg : (G.map (algebraMap F E)).derivative.natDegree ≤
        (G.map (algebraMap F E)).natDegree - 1 := Polynomial.natDegree_derivative_le _
    have hres := Polynomial.resultant_deriv hG_map_pos
    rw [hdiscr0, mul_zero] at hres
    have hadd := Polynomial.resultant_add_right_deg (G.map (algebraMap F E))
      (G.map (algebraMap F E)).derivative (G.map (algebraMap F E)).natDegree
      (G.map (algebraMap F E)).derivative.natDegree
      ((G.map (algebraMap F E)).natDegree - 1 - (G.map (algebraMap F E)).derivative.natDegree)
      le_rfl
    rw [Nat.add_sub_of_le hderiv_deg, hres] at hadd
    have hlc_ne : (G.map (algebraMap F E)).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_degree_gt hG_map_pos)
    exact (mul_eq_zero.mp hadd.symm).resolve_left (pow_ne_zero _ hlc_ne)
  have hnot_coprime : ¬ IsCoprime (G.map (algebraMap F E)) (G.map (algebraMap F E)).derivative :=
    (Polynomial.resultant_eq_zero_iff.mp hres0).2
  have hsplits : (G.map (algebraMap F E)).Splits := IsAlgClosed.splits _
  obtain ⟨α, hα_root, hα_deriv⟩ : ∃ α : E,
      Polynomial.eval α (G.map (algebraMap F E)) = 0 ∧
      Polynomial.eval α (G.map (algebraMap F E)).derivative = 0 := by
    by_contra hno
    push Not at hno
    apply hnot_coprime
    conv_lhs => rw [hsplits.eq_prod_roots]
    refine IsCoprime.mul_left ?_ ?_
    · have hlc_ne : (G.map (algebraMap F E)).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_degree_gt hG_map_pos)
      exact ⟨Polynomial.C ((G.map (algebraMap F E)).leadingCoeff⁻¹), 0, by
        rw [zero_mul, add_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hlc_ne, Polynomial.C_1]⟩
    · have hprod_coprime : ∀ ms : Multiset E,
          (∀ a ∈ ms, IsCoprime (Polynomial.X - Polynomial.C a)
            (G.map (algebraMap F E)).derivative) →
          IsCoprime (ms.map fun a ↦ Polynomial.X - Polynomial.C a).prod
            (G.map (algebraMap F E)).derivative := by
        intro ms hms
        induction ms using Multiset.induction_on with
        | empty => exact isCoprime_one_left
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons]
          exact IsCoprime.mul_left
            (hms a (Multiset.mem_cons_self a s))
            (ih fun b hb ↦ hms b (Multiset.mem_cons_of_mem hb))
      refine hprod_coprime _ fun a ha ↦ ?_
      rw [Polynomial.mem_roots (Polynomial.ne_zero_of_degree_gt hG_map_pos),
        Polynomial.IsRoot.def] at ha
      exact (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr fun hdvd ↦
        hno a ha (Polynomial.dvd_iff_isRoot.mp hdvd)
  let x : ℕ → E := fun r ↦ Polynomial.aeval α (ft.polyIterate r)
  have hx_succ : ∀ r : ℕ, x (r + 1) = x r ^ k + t := by
    intro r
    dsimp only [x, ft, t]
    rw [Polynomial.polyIterate_succ, Polynomial.aeval_comp, map_add, Polynomial.aeval_X_pow,
      Polynomial.aeval_C]
  have hx_periodic : ∀ j : ℕ, m ≤ j → x (j + n) = x j := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      have hsub : Polynomial.aeval α G = 0 := by
        rw [← Polynomial.eval_map_algebraMap]
        exact hα_root
      dsimp only [G] at hsub
      rw [map_sub, sub_eq_zero] at hsub
      exact hsub
    | succ d ih =>
      have h1 : m + (d + 1) + n = (m + d + n) + 1 := by omega
      have h2 : m + (d + 1) = (m + d) + 1 := by omega
      rw [h1, h2, hx_succ, hx_succ, ih (by omega)]
  have hv_lt_step : ∀ r : ℕ, v (x r) < v s → v (x (r + 1)) = v t := by
    intro r hr
    rw [hx_succ]
    have hpow_lt : v (x r ^ k) < v t := by
      rw [map_pow, hvt]
      exact pow_lt_pow_left₀ hr zero_le (by omega)
    rw [add_comm]
    exact (Valuation.map_add_of_distinct_val v (ne_of_gt hpow_lt)).trans
      (max_eq_left_of_lt hpow_lt)
  have hv_gt_step : ∀ r : ℕ, v s < v (x r) → v s < v (x (r + 1)) ∧ v (x r) < v (x (r + 1)) := by
    intro r hr
    rw [hx_succ]
    have hpow_gt : v t < v (x r ^ k) := by
      rw [map_pow, hvt]
      exact pow_lt_pow_left₀ hr zero_le (by omega)
    have hv_eq : v (x r ^ k + t) = v (x r) ^ k := by
      rw [Valuation.map_add_of_distinct_val v (ne_of_gt hpow_gt),
        max_eq_left_of_lt hpow_gt, map_pow]
    rw [hv_eq]
    refine ⟨lt_trans hvt_gt (by rwa [map_pow] at hpow_gt), ?_⟩
    exact lt_self_pow₀ (lt_trans hvs_gt hr) (by omega)
  have hv_gt_mono : ∀ R : ℕ, v s < v (x R) → ∀ j : ℕ, R ≤ j → v (x j) < v (x (j + 1)) := by
    intro R hR
    have h_all : ∀ d : ℕ, v s < v (x (R + d)) := by
      intro d
      induction d with
      | zero => simpa using hR
      | succ d ih =>
        rw [← Nat.add_assoc]
        exact (hv_gt_step (R + d) ih).1
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact (hv_gt_step (R + d) (h_all d)).2
  have hv_eq_s : ∀ r : ℕ, v (x r) = v s := by
    intro r
    by_contra hne
    have hex_R : ∃ R : ℕ, v s < v (x R) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨r + 1, ?_⟩
        rw [hv_lt_step r hlt]
        exact hvt_gt
      · exact ⟨r, hgt⟩
    obtain ⟨R, hR⟩ := hex_R
    let j := max m R
    have hj_strict : ∀ d : ℕ, v (x j) < v (x (j + (d + 1))) := by
      intro d
      induction d with
      | zero => exact hv_gt_mono R hR j (le_max_right m R)
      | succ d ih =>
        have hstep := hv_gt_mono R hR (j + (d + 1))
          (le_trans (le_max_right m R) (Nat.le_add_right _ _))
        rw [← Nat.add_assoc] at hstep
        exact lt_trans ih hstep
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hlt := hj_strict n'
    rw [hx_periodic j (le_max_left m R)] at hlt
    exact lt_irrefl _ hlt
  have hderiv_eq : (k : E) ^ (m + n) * ∏ i ∈ Finset.range (m + n), x i ^ (k - 1) =
      (k : E) ^ m * ∏ i ∈ Finset.range m, x i ^ (k - 1) := by
    have hsub : Polynomial.aeval α G.derivative = 0 := by
      rw [← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map]
      exact hα_deriv
    dsimp only [G] at hsub
    rw [Polynomial.derivative_sub, map_sub, sub_eq_zero] at hsub
    have h1 := congr_arg (Polynomial.aeval α)
      (derivative_polyIterate_X_pow_add_C k (RatFunc.X : F) (m + n))
    have h2 := congr_arg (Polynomial.aeval α)
      (derivative_polyIterate_X_pow_add_C k (RatFunc.X : F) m)
    simp only [map_mul, map_natCast, map_pow, map_prod] at h1 h2
    exact h1.symm.trans (hsub.trans h2)
  have hvk : v (k : E) = 1 := by
    have hkB : (k : E) ∈ B := hAB ⟨Polynomial.C (k : K), by simp⟩
    have hkinvB : algebraMap K E ((k : K)⁻¹) ∈ B := hAB ⟨Polynomial.C ((k : K)⁻¹), by simp⟩
    have hle1 : v (k : E) ≤ 1 := (B.valuation_le_one_iff _).mpr hkB
    have hle2 : v (algebraMap K E ((k : K)⁻¹)) ≤ 1 := (B.valuation_le_one_iff _).mpr hkinvB
    have hmul : (k : E) * algebraMap K E ((k : K)⁻¹) = 1 := by
      have hk_eq : (k : E) = algebraMap K E (k : K) := by simp
      rw [hk_eq, ← map_mul, mul_inv_cancel₀ hk0, map_one]
    have hv_mul : v (k : E) * v (algebraMap K E ((k : K)⁻¹)) = 1 := by
      rw [← map_mul, hmul, map_one]
    have hge1 : 1 ≤ v (k : E) := by
      have h1 : v (k : E) * v (algebraMap K E ((k : K)⁻¹)) ≤ v (k : E) * 1 :=
        mul_le_mul_of_nonneg_left hle2 zero_le
      rwa [hv_mul, mul_one] at h1
    exact le_antisymm hle1 hge1
  have hv_deriv := congr_arg v hderiv_eq
  simp only [map_mul, map_pow, hvk, one_pow, one_mul, map_prod, hv_eq_s] at hv_deriv
  rw [Finset.prod_const, Finset.card_range, Finset.prod_const, Finset.card_range,
    ← pow_mul, ← pow_mul] at hv_deriv
  have hpow_ne : ((v s) ^ ((k - 1) * (m + n))) ≠ ((v s) ^ ((k - 1) * m)) := by
    refine ne_of_gt (pow_lt_pow_right₀ hvs_gt ?_)
    have hk1 : 1 ≤ k - 1 := by omega
    have hlt_mul : (k - 1) * m < (k - 1) * (m + n) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  exact hpow_ne hv_deriv

/-- Lemma 2.13 (``): Over any field `K`, for the generic
degree-`k` polynomial `f(x) = a_k x^k + ... + a_0 ∈ K(a_0, ..., a_k)[x]` (`k ≥ 2`) and any
`m ≥ 0`, `n ≥ 1`, `f^{m+n}(x) - f^m(x)` is separable over `K(a_0, ..., a_k)`. -/
theorem genericPoly_iterate_sub_separable {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let R := MvPolynomial (Fin (k + 1)) K
    let L := FractionRing R
    let fL : L[X] := (genericPoly K k).map (algebraMap R L)
    (fL.polyIterate (m + n) - fL.polyIterate m).Separable := by
  dsimp only
  let R := MvPolynomial (Fin (k + 1)) K
  let L := FractionRing R
  let fL : L[X] := (genericPoly K k).map (algebraMap R L)
  let P : R[X] := (genericPoly K k).polyIterate (m + n) - (genericPoly K k).polyIterate m
  have hPL : fL.polyIterate (m + n) - fL.polyIterate m = P.map (algebraMap R L) := by
    dsimp only [fL, P]
    rw [Polynomial.map_sub, polyIterate_map, polyIterate_map]
  rw [hPL]
  have hP_deg : P.natDegree = k ^ (m + n) := by
    have hgen_deg : (genericPoly K k).natDegree = k := natDegree_genericPoly K k
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_polyIterate, hgen_deg]
    · rw [Polynomial.natDegree_polyIterate, Polynomial.natDegree_polyIterate, hgen_deg]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hL_deg : (P.map (algebraMap R L)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R L) P
  have hL_deriv_deg : (P.map (algebraMap R L)).derivative.natDegree = P.derivative.natDegree := by
    rw [Polynomial.derivative_map]
    exact Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R L) _
  suffices hres_ne : Polynomial.resultant (P.map (algebraMap R L))
      (P.map (algebraMap R L)).derivative ≠ 0 by
    by_contra hnot_sep
    have hL_ne : P.map (algebraMap R L) ≠ 0 := by
      intro hp0
      have hdeg0 : (P.map (algebraMap R L)).natDegree = 0 := by rw [hp0, Polynomial.natDegree_zero]
      rw [hL_deg, hP_deg] at hdeg0
      have hpos : 0 < k ^ (m + n) := Nat.pow_pos (by omega)
      omega
    exact hres_ne (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hL_ne, hnot_sep⟩)
  have hres_L_eq : Polynomial.resultant (P.map (algebraMap R L))
      (P.map (algebraMap R L)).derivative =
      algebraMap R L (Polynomial.resultant P P.derivative P.natDegree P.derivative.natDegree) := by
    change (P.map (algebraMap R L)).resultant (P.map (algebraMap R L)).derivative
      (P.map (algebraMap R L)).natDegree (P.map (algebraMap R L)).derivative.natDegree = _
    rw [hL_deg, hL_deriv_deg, Polynomial.derivative_map, map_resultant_gd]
  rw [hres_L_eq]
  refine map_ne_zero_of_mem_nonZeroDivisors _ (FaithfulSMul.algebraMap_injective R L)
    (mem_nonZeroDivisors_of_ne_zero ?_)
  have hspec : ∀ (ft : (RatFunc K)[X]), ft.natDegree = k →
      (ft.polyIterate (m + n) - ft.polyIterate m).Separable →
      Polynomial.resultant P P.derivative P.natDegree P.derivative.natDegree ≠ 0 := by
    intro ft hft_deg hsep_ft
    let F := RatFunc K
    let φ : R →+* F := MvPolynomial.eval₂Hom (algebraMap K F) fun i : Fin (k + 1) ↦ ft.coeff i.val
    have hmap_gen : (genericPoly K k).map φ = ft :=
      genericPoly_map_eval (algebraMap K F) ft (le_of_eq hft_deg)
    have hP_map : P.map φ = ft.polyIterate (m + n) - ft.polyIterate m := by
      dsimp only [P]
      rw [Polynomial.map_sub, ← polyIterate_map, ← polyIterate_map, hmap_gen]
    have hP_map_deg : (P.map φ).natDegree = P.natDegree := by
      rw [hP_map, hP_deg, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_polyIterate, hft_deg]
      · rw [Polynomial.natDegree_polyIterate, Polynomial.natDegree_polyIterate, hft_deg]
        exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hsep_φ : (P.map φ).Separable := by
      rwa [hP_map]
    have hres_φ0 : Polynomial.resultant (P.map φ) (P.map φ).derivative ≠ 0 := by
      intro h0
      exact (Polynomial.resultant_eq_zero_iff.mp h0).2 hsep_φ
    have hderiv_le : (P.map φ).derivative.natDegree ≤ P.derivative.natDegree := by
      rw [Polynomial.derivative_map]
      exact Polynomial.natDegree_map_le
    have hres_pad : Polynomial.resultant (P.map φ) (P.map φ).derivative P.natDegree
        P.derivative.natDegree =
        (P.map φ).leadingCoeff ^ (P.derivative.natDegree - (P.map φ).derivative.natDegree) *
          Polynomial.resultant (P.map φ) (P.map φ).derivative := by
      have hadd := Polynomial.resultant_add_right_deg (P.map φ) (P.map φ).derivative
        (P.map φ).natDegree (P.map φ).derivative.natDegree
        (P.derivative.natDegree - (P.map φ).derivative.natDegree) le_rfl
      rw [Nat.add_sub_of_le hderiv_le, ← Polynomial.leadingCoeff] at hadd
      conv_lhs at hadd => rw [hP_map_deg]
      exact hadd
    have hφ_res : φ (Polynomial.resultant P P.derivative P.natDegree P.derivative.natDegree) =
        Polynomial.resultant (P.map φ) (P.map φ).derivative P.natDegree P.derivative.natDegree := by
      rw [← map_resultant_gd, Polynomial.derivative_map]
    intro h0
    rw [h0, map_zero] at hφ_res
    rw [← hφ_res, zero_eq_mul] at hres_pad
    have hlc_ne : (P.map φ).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (by
        intro hp0
        rw [hp0, Polynomial.natDegree_zero] at hP_map_deg
        rw [hP_deg] at hP_map_deg
        have hpos : 0 < k ^ (m + n) := Nat.pow_pos (by omega)
        omega)
    rcases hres_pad with hpow1 | hres1
    · exact pow_ne_zero _ hlc_ne hpow1
    · exact hres_φ0 hres1
  by_cases hk0 : (k : K) = 0
  · refine hspec (Polynomial.X ^ k + Polynomial.C RatFunc.X * Polynomial.X) ?_
      (specialize_X_pow_add_X_separable hk0 m hn)
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow k
    · rw [Polynomial.natDegree_X_pow k,
        @Polynomial.natDegree_C_mul_X _ _ (RatFunc.X : RatFunc K) (RatFunc.X_ne_zero (K := K))]
      omega
  · refine hspec (Polynomial.X ^ k + Polynomial.C RatFunc.X) ?_
      (specialize_X_pow_add_C_separable hk hk0 m hn)
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow k
    · rw [Polynomial.natDegree_X_pow k, Polynomial.natDegree_C]
      omega

end Papers.arxiv_2108_09333
