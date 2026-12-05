module

/- Source paper attribution (adapted work):
Zhengheng Bao and Zinovy Reichstein, "A non-commutative Nullstellensatz",
arXiv:2108.03306, https://arxiv.org/abs/2108.03306 (published in Journal of Algebra and
Its Applications, 2022, DOI: 10.1142/s0219498823500925).
Copyright (c) 2021 Zhengheng Bao, Zinovy Reichstein.
Licensed under CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties (CC BY 4.0, Section 5).
Adapted into an AI-generated Lean 4 formalization; no endorsement by the authors is implied. -/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Polarization Identity and Spanning by `s`-th Powers

This module formalizes the polarization identity and the spanning result for `s`-th powers used
in Section 3 of Bao–Reichstein's *A non-commutative Nullstellensatz* (`arXiv:2108.03306`).

For any commutative ring `R`, any `s : ℕ`, and any family `t : Fin s → R`, the integral
polarization identity states
$$
  s! \prod_{i=1}^{s} t_i
    = \sum_{I \subseteq \{1,\ldots,s\}} (-1)^{s - |I|} \left(\sum_{i \in I} t_i\right)^s.
$$
When `R` is a commutative algebra over a field `K` whose characteristic does not divide `s!`,
dividing by `s!` and specializing `t_1 = f`, `t_2 = \cdots = t_s = 1` (for `s ≥ 1`) expresses
every `f ∈ R` explicitly as a `K`-linear combination of `s`-th powers in `R`. In particular,
the `s`-th powers span any commutative polynomial ring `K[y_1, …, y_m]` as a `K`-vector space,
and any finite tuple of elements in `R` lies in the `K`-span of a common finite list of `s`-th
powers. Finally, we verify that the characteristic hypothesis is sharp: over `ℤ/2ℤ`, the linear
indeterminate `X_0` does not lie in the span of squares in `(ℤ/2ℤ)[X_0]`.

## Main declarations

* `Papers.arxiv_2108_03306.polarization_mul_factorial`: the integral polarization identity over
  an arbitrary commutative ring `R`.
* `Papers.arxiv_2108_03306.natCast_factorial_ne_zero_iff` and
  `Papers.arxiv_2108_03306.natCast_factorial_ne_zero_of_not_dvd`: equivalence between
  `(s! : K) ≠ 0` and `¬ ringChar K ∣ s!` in any field `K` (unifying characteristic `0` and
  positive characteristic).
* `Papers.arxiv_2108_03306.polarization_identity`: the divided polarization identity in any
  commutative `K`-algebra `R` when `¬ ringChar K ∣ s!`.
* `Papers.arxiv_2108_03306.polarization_identity_field`: specialization of
  `polarization_identity` to `R = K`.
* `Papers.arxiv_2108_03306.eq_linear_combination_pow`: explicit polarization expression writing
  any `f : R` as a `K`-linear combination of `s`-th powers (`1 ≤ s`, `¬ ringChar K ∣ s!`).
* `Papers.arxiv_2108_03306.mem_span_range_pow` and
  `Papers.arxiv_2108_03306.span_range_pow_eq_top`: the `s`-th powers span any commutative
  `K`-algebra `R` as a `K`-vector space when `1 ≤ s` and `¬ ringChar K ∣ s!`.
* `Papers.arxiv_2108_03306.mvPolynomial_span_pow_eq_top`: spanning of `MvPolynomial σ K` by
  `s`-th powers.
* `Papers.arxiv_2108_03306.prop_polynomial`: explicit finite linear combination form for
  `MvPolynomial (Fin m) K`.
* `Papers.arxiv_2108_03306.exists_common_pow_linear_combination`: simultaneous representation of a
  finite tuple `f : Fin k → R` as `K`-linear combinations of a common finite family of `s`-th
  powers.
* `Papers.arxiv_2108_03306.not_mem_span_sq_zmod_two`: sharpness witness showing that `X 0` is not
  in the `(ℤ/2ℤ)`-span of squares in `MvPolynomial (Fin 1) (ZMod 2)`.

## Source correspondence

* Equation `\label{e.polarization}`: `Papers.arxiv_2108_03306.polarization_mul_factorial` and
  `Papers.arxiv_2108_03306.polarization_identity`.
* Proposition `\label{prop.polynomial}`: `Papers.arxiv_2108_03306.mvPolynomial_span_pow_eq_top`
  and `Papers.arxiv_2108_03306.prop_polynomial`.
* Simultaneous common-basis representation (used in the proof of `\label{thm.main}`(b)):
  `Papers.arxiv_2108_03306.exists_common_pow_linear_combination`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_03306

/-- **Integral polarization identity.** In any commutative ring `R`, for any `s : ℕ` and
`t : Fin s → R`,
`s! * ∏ i, t i = ∑ I : Finset (Fin s), (-1)^(s - |I|) * (∑ i ∈ I, t i)^s`. -/
theorem polarization_mul_factorial {R : Type*} [CommRing R] {s : ℕ} (t : Fin s → R) :
    (s.factorial : R) * ∏ i : Fin s, t i =
      ∑ I : Finset (Fin s), (-1 : R) ^ (s - I.card) * (∑ i ∈ I, t i) ^ s := by
  have hpol := MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl
    (MultilinearMap.mkPiAlgebra R (Fin s) R) t
  have hrhs : ∑ σ : Equiv.Perm (Fin s),
      MultilinearMap.mkPiAlgebra R (Fin s) R (fun i ↦ t (σ i)) =
      (s.factorial : R) * ∏ i : Fin s, t i := by
    simp only [MultilinearMap.mkPiAlgebra_apply]
    have hperm : ∀ σ : Equiv.Perm (Fin s), ∏ i : Fin s, t (σ i) = ∏ i : Fin s, t i :=
      fun σ ↦ Equiv.prod_comp σ t
    simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hlhs : ∑ S : Finset (Fin s), (-1 : R) ^ S.card •
      MultilinearMap.mkPiAlgebra R (Fin s) R (fun _ ↦ ∑ i ∈ Sᶜ, t i) =
      ∑ I : Finset (Fin s), (-1 : R) ^ (s - I.card) * (∑ i ∈ I, t i) ^ s := by
    refine Finset.sum_bij (fun S _ ↦ Sᶜ) (fun _ _ ↦ Finset.mem_univ _)
      (fun S₁ _ S₂ _ h ↦ compl_injective h)
      (fun I _ ↦ ⟨Iᶜ, Finset.mem_univ _, compl_compl I⟩) (fun S _ ↦ ?_)
    simp only [MultilinearMap.mkPiAlgebra_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have hcard : S.card = s - Sᶜ.card := by
      have hsum := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at hsum
      omega
    rw [hcard]
  rw [← hrhs, ← hpol, hlhs]

/-- In any field `K`, the natural-number cast `(s! : K)` is nonzero if and only if
`ringChar K` does not divide `s!`. This holds uniformly in both characteristic `0` (where
`0 ∣ s!` is always false since `s! ≠ 0`) and positive characteristic `p`. -/
theorem natCast_factorial_ne_zero_iff {K : Type*} [Field K] {s : ℕ} :
    (s.factorial : K) ≠ 0 ↔ ¬ ringChar K ∣ s.factorial :=
  not_congr (ringChar.spec K s.factorial)

/-- If `ringChar K` does not divide `s!`, then `(s! : K) ≠ 0`. -/
theorem natCast_factorial_ne_zero_of_not_dvd {K : Type*} [Field K] {s : ℕ}
    (hchar : ¬ ringChar K ∣ s.factorial) : (s.factorial : K) ≠ 0 :=
  natCast_factorial_ne_zero_iff.mpr hchar

/-- **Polarization identity in a commutative algebra.** Let `K` be a field whose characteristic
does not divide `s!`, and let `R` be a commutative `K`-algebra. For any `t : Fin s → R`,
`∏ i, t i = (s! : K)⁻¹ • ∑ I : Finset (Fin s), (-1)^(s - |I|) * (∑ i ∈ I, t i)^s`. -/
theorem polarization_identity {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {s : ℕ} (hchar : ¬ ringChar K ∣ s.factorial) (t : Fin s → R) :
    ∏ i : Fin s, t i =
      ((s.factorial : K)⁻¹) •
        ∑ I : Finset (Fin s), (-1 : R) ^ (s - I.card) * (∑ i ∈ I, t i) ^ s := by
  have hne : (s.factorial : K) ≠ 0 := natCast_factorial_ne_zero_of_not_dvd hchar
  rw [← polarization_mul_factorial t]
  have hcast : (s.factorial : R) * ∏ i : Fin s, t i = (s.factorial : K) • ∏ i : Fin s, t i := by
    rw [Algebra.smul_def, map_natCast]
  rw [hcast, inv_smul_smul₀ hne]

/-- **Polarization identity in a field.** Specialization of `polarization_identity` to `R = K`. -/
theorem polarization_identity_field {K : Type*} [Field K]
    {s : ℕ} (hchar : ¬ ringChar K ∣ s.factorial) (t : Fin s → K) :
    ∏ i : Fin s, t i =
      (s.factorial : K)⁻¹ *
        ∑ I : Finset (Fin s), (-1 : K) ^ (s - I.card) * (∑ i ∈ I, t i) ^ s := by
  simpa [smul_eq_mul] using polarization_identity (K := K) (R := K) hchar t

/-- **Explicit representation as a linear combination of `s`-th powers.** In any commutative
`K`-algebra `R`, when `1 ≤ s` and `¬ ringChar K ∣ s!`, substituting `t 0 = f` and `t i = 1`
for `i ≠ 0` into the polarization identity writes `f` explicitly as a `K`-linear combination of
`s`-th powers in `R`. -/
theorem eq_linear_combination_pow {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {s : ℕ} (hs : 1 ≤ s) (hchar : ¬ ringChar K ∣ s.factorial) (f : R) :
    f = ((s.factorial : K)⁻¹) •
      ∑ I : Finset (Fin s),
        (-1 : R) ^ (s - I.card) * (∑ i ∈ I, if i.val = 0 then f else (1 : R)) ^ s := by
  let t : Fin s → R := fun i ↦ if i.val = 0 then f else 1
  have hprod : ∏ i : Fin s, t i = f := by
    have h0 : (⟨0, hs⟩ : Fin s) ∈ (Finset.univ : Finset (Fin s)) := Finset.mem_univ _
    rw [← Finset.mul_prod_erase Finset.univ t h0]
    have hrest : ∏ i ∈ Finset.univ.erase ⟨0, hs⟩, t i = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne : i.val ≠ 0 := by
        intro hval
        exact (Finset.mem_erase.mp hi).1 (Fin.ext hval)
      simp [t, hne]
    simp [t, hrest]
  simpa [hprod] using polarization_identity (K := K) (R := R) hchar t

/-- Every element of a commutative `K`-algebra `R` lies in the `K`-linear span of `s`-th powers
when `1 ≤ s` and `¬ ringChar K ∣ s!`. -/
theorem mem_span_range_pow {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {s : ℕ} (hs : 1 ≤ s) (hchar : ¬ ringChar K ∣ s.factorial) (f : R) :
    f ∈ Submodule.span K (Set.range fun g : R ↦ g ^ s) := by
  rw [eq_linear_combination_pow (K := K) hs hchar f]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun I _ ↦ ?_)
  have hcoeff : (-1 : R) ^ (s - I.card) * (∑ i ∈ I, if i.val = 0 then f else (1 : R)) ^ s =
      ((-1 : K) ^ (s - I.card)) • (∑ i ∈ I, if i.val = 0 then f else (1 : R)) ^ s := by
    rw [Algebra.smul_def, map_pow, map_neg, map_one]
  rw [hcoeff]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- **Spanning by `s`-th powers in a commutative algebra.** Let `K` be a field and `s ≥ 1` an
integer such that `ringChar K` does not divide `s!`. Then the `s`-th powers span any commutative
`K`-algebra `R` as a `K`-vector space. -/
theorem span_range_pow_eq_top {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {s : ℕ} (hs : 1 ≤ s) (hchar : ¬ ringChar K ∣ s.factorial) :
    Submodule.span K (Set.range fun g : R ↦ g ^ s) = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ mem_span_range_pow hs hchar f

/-- **Spanning of multivariate polynomial rings by `s`-th powers.** For any field `K`, any
variable index type `σ`, and any `s ≥ 1` with `¬ ringChar K ∣ s!`, the `s`-th powers span
`MvPolynomial σ K` as a `K`-vector space. -/
theorem mvPolynomial_span_pow_eq_top {K : Type*} [Field K] (σ : Type*)
    {s : ℕ} (hs : 1 ≤ s) (hchar : ¬ ringChar K ∣ s.factorial) :
    Submodule.span K (Set.range fun g : MvPolynomial σ K ↦ g ^ s) = ⊤ :=
  span_range_pow_eq_top (K := K) (R := MvPolynomial σ K) hs hchar

/-- **Finite linear combination of `s`-th powers in `K[y₁, …, yₘ]`.** If `K` is a field and
`s ≥ 1` satisfies `¬ ringChar K ∣ s!`, then every polynomial `f ∈ MvPolynomial (Fin m) K` can be
written as a finite `K`-linear combination `∑ j : Fin l, c j • g j ^ s` of `s`-th powers. -/
theorem prop_polynomial {K : Type*} [Field K] {m s : ℕ}
    (hs : 1 ≤ s) (hchar : ¬ ringChar K ∣ s.factorial) (f : MvPolynomial (Fin m) K) :
    ∃ (l : ℕ) (c : Fin l → K) (g : Fin l → MvPolynomial (Fin m) K),
      f = ∑ j : Fin l, c j • g j ^ s := by
  let e : Fin (Fintype.card (Finset (Fin s))) ≃ Finset (Fin s) :=
    (Fintype.equivFin (Finset (Fin s))).symm
  refine ⟨Fintype.card (Finset (Fin s)),
    fun j ↦ (s.factorial : K)⁻¹ * (-1 : K) ^ (s - (e j).card),
    fun j ↦ ∑ i ∈ e j, if i.val = 0 then f else (1 : MvPolynomial (Fin m) K), ?_⟩
  conv_lhs => rw [eq_linear_combination_pow (K := K) hs hchar f, Finset.smul_sum]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul, Algebra.smul_def ((-1 : K) ^ (s - (e j).card)), map_pow, map_neg, map_one]

/-- **Simultaneous common basis of `s`-th powers.** Let `K` be a field, `R` a commutative
`K`-algebra, and `s ≥ 1` with `¬ ringChar K ∣ s!`. For any finite family `f : Fin k → R`, there
exist a common finite family `g : Fin l → R` and scalar coefficients `c : Fin k → Fin l → K`
such that `f i = ∑ j, c i j • g j ^ s` for every `i : Fin k`. -/
theorem exists_common_pow_linear_combination {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {s : ℕ} (hs : 1 ≤ s) (hchar : ¬ ringChar K ∣ s.factorial) {k : ℕ} (f : Fin k → R) :
    ∃ (l : ℕ) (g : Fin l → R) (c : Fin k → Fin l → K),
      ∀ i : Fin k, f i = ∑ j : Fin l, c i j • g j ^ s := by
  let N : ℕ := Fintype.card (Finset (Fin s))
  let eS : Fin N ≃ Finset (Fin s) := (Fintype.equivFin (Finset (Fin s))).symm
  let eP : Fin (k * N) ≃ Fin k × Fin N := finProdFinEquiv.symm
  refine ⟨k * N,
    fun j ↦ ∑ u ∈ eS (eP j).2, if u.val = 0 then f (eP j).1 else (1 : R),
    fun i j ↦ if (eP j).1 = i then (s.factorial : K)⁻¹ * (-1 : K) ^ (s - (eS (eP j).2).card)
      else 0,
    fun i ↦ ?_⟩
  conv_lhs => rw [eq_linear_combination_pow (K := K) hs hchar (f i), Finset.smul_sum]
  dsimp only
  rw [Equiv.sum_comp eP (fun p : Fin k × Fin N ↦
    (if p.1 = i then (s.factorial : K)⁻¹ * (-1 : K) ^ (s - (eS p.2).card) else 0) •
      (∑ u ∈ eS p.2, if u.val = 0 then f p.1 else (1 : R)) ^ s), Fintype.sum_prod_type]
  have houter : ∀ a : Fin k,
      (∑ b : Fin N,
        (if a = i then (s.factorial : K)⁻¹ * (-1 : K) ^ (s - (eS b).card) else 0) •
          (∑ u ∈ eS b, if u.val = 0 then f a else (1 : R)) ^ s) =
      if a = i then
        ∑ b : Fin N,
          ((s.factorial : K)⁻¹ * (-1 : K) ^ (s - (eS b).card)) •
            (∑ u ∈ eS b, if u.val = 0 then f i else (1 : R)) ^ s
      else 0 := by
    intro a
    by_cases ha : a = i
    · subst ha
      simp
    · simp [ha]
  simp only [houter, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Equiv.sum_comp eS]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_smul, Algebra.smul_def ((-1 : K) ^ (s - (eS b).card)), map_pow, map_neg, map_one]

/-- Over `ZMod 2`, the coefficient of the linear monomial `X 0` in any square `g ^ 2` vanishes. -/
private lemma coeff_sq_single_one_zmod_two (g : MvPolynomial (Fin 1) (ZMod 2)) :
    (g ^ 2).coeff (Finsupp.single (0 : Fin 1) 1) = 0 := by
  classical
  rw [sq, MvPolynomial.coeff_mul]
  have hanti : Finset.antidiagonal (Finsupp.single (0 : Fin 1) 1) =
      {(0, Finsupp.single 0 1), (Finsupp.single 0 1, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      have h0 : a 0 + b 0 = 1 := by
        simpa using DFunLike.congr_fun h 0
      have ha_eq : ∀ d : Fin 1 →₀ ℕ, d 0 = 0 → d = 0 := by
        intro d hd
        refine Finsupp.ext fun i ↦ ?_
        fin_cases i
        simpa using hd
      have hb_eq : ∀ d : Fin 1 →₀ ℕ, d 0 = 1 → d = Finsupp.single 0 1 := by
        intro d hd
        refine Finsupp.ext fun i ↦ ?_
        fin_cases i
        simpa using hd
      rcases Nat.add_eq_one_iff.mp h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨ha_eq a ha, hb_eq b hb⟩
      · exact Or.inr ⟨hb_eq a ha, ha_eq b hb⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [hanti]
  have hne : ((0 : Fin 1 →₀ ℕ), Finsupp.single (0 : Fin 1) 1) ≠
      (Finsupp.single (0 : Fin 1) 1, 0) := by
    intro h
    have h0 := DFunLike.congr_fun (Prod.mk.inj h).1 0
    simp at h0
  rw [Finset.sum_pair hne, mul_comm (g.coeff (Finsupp.single 0 1))]
  have htwo : ∀ x : ZMod 2, x + x = 0 := by decide
  exact htwo _

/-- **Sharpness of the characteristic hypothesis.** Over `ZMod 2` (where `ringChar (ZMod 2) = 2`
divides `2!`), the indeterminate `X 0` does not lie in the `(ZMod 2)`-linear span of squares in
`MvPolynomial (Fin 1) (ZMod 2)`. -/
theorem not_mem_span_sq_zmod_two :
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ∉
      Submodule.span (ZMod 2) (Set.range fun g : MvPolynomial (Fin 1) (ZMod 2) ↦ g ^ 2) := by
  intro hmem
  let φ : MvPolynomial (Fin 1) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    MvPolynomial.lcoeff (ZMod 2) (Finsupp.single (0 : Fin 1) 1)
  have hsub : Submodule.span (ZMod 2)
      (Set.range fun g : MvPolynomial (Fin 1) (ZMod 2) ↦ g ^ 2) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact coeff_sq_single_one_zmod_two g
  have hzero : φ (MvPolynomial.X 0) = 0 := hsub hmem
  have hone : φ (MvPolynomial.X 0) = 1 := MvPolynomial.coeff_X_same (0 : Fin 1)
  rw [hone] at hzero
  exact one_ne_zero hzero

end Papers.arxiv_2108_03306
