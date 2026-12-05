module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Noncommutative
   Henselizations", arXiv:2101.08098 (v1), https://arxiv.org/abs/2101.08098. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Jacobson.Radical
public import Papers.arxiv_2101_08098.OppositePolynomials

import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Coprime Polynomials, Right-Ideal Euclidean Division, and Jacobson Lifting

This module formalizes Subsections 2.2, 2.3, and 2.4 of Masood Aryapoor,
*Noncommutative Henselizations* (`arXiv:2101.08098v1`), over arbitrary unital associative rings:

1. **Left and right coprime polynomials** (Subsection 2.2): `IsLeftCoprime`
   ($A[x]F_1(x) + A[x]F_2(x) = A[x]$) and `IsRightCoprime` ($F_1(x)A[x] + F_2(x)A[x] = A[x]$),
   Bézout characterizations, opposite-ring duality, and commutative comparison equivalences.
2. **Right-ideal Euclidean division and monic lifting** (Subsection 2.3): right Euclidean division
   of $G \in I[x]$ by a monic polynomial $F \in A[x]$ inside $I[x]$ for any right ideal
   `I : Submodule Aᵐᵒᵖ A` (`exists_eq_mul_add_of_monic_of_mem_rightIdeal`, Lemma 2.2), its
   two-sided ideal specialization, and monic degree-preserving lifting along surjective ring
   homomorphisms (`exists_monic_map_eq_of_surjective`).
3. **Coprime lifting over Jacobson pairs** (Subsection 2.4): Nakayama lifting of left and right
   coprimality from $(A/I)[x]$ to $A[x]$ for monic polynomials whenever $I \le \mathrm{rad}(A)$
   (`isLeftCoprime_iff_map_quotient`, `isRightCoprime_iff_map_quotient`, Lemma 2.3).

## Main declarations

* `Papers.«arxiv-2101.08098».IsLeftCoprime`, `Papers.«arxiv-2101.08098».IsRightCoprime`:
  left and right coprimality of polynomials over a general ring `A`.
* `Papers.«arxiv-2101.08098».isLeftCoprime_iff_exists`,
  `Papers.«arxiv-2101.08098».isRightCoprime_iff_exists`,
  `Papers.«arxiv-2101.08098».isRightCoprime_iff_mulOpposite`,
  `Papers.«arxiv-2101.08098».isLeftCoprime_iff_isCoprime`,
  `Papers.«arxiv-2101.08098».isRightCoprime_iff_isCoprime`: Bézout, opposite-ring, and commutative
  characterizations of left and right coprimality.
* `Papers.«arxiv-2101.08098».exists_eq_mul_add_of_monic_of_mem_rightIdeal`,
  `Papers.«arxiv-2101.08098».exists_eq_mul_add_of_monic_of_mem_twoSidedIdeal`: Euclidean division in
  $I[x]$ by a monic polynomial for right ideals and two-sided ideals.
* `Papers.«arxiv-2101.08098».exists_monic_map_eq_of_surjective`: monic degree-preserving
  polynomial lifting along any surjective ring homomorphism.
* `Papers.«arxiv-2101.08098».isLeftCoprime_iff_map_quotient`,
  `Papers.«arxiv-2101.08098».isRightCoprime_iff_map_quotient`: equivalence of coprimality in $A[x]$
  and in $(A/I)[x]$ for monic polynomials over a Jacobson pair `I ≤ Ring.jacobson A`.

## Source correspondence

* `Noncommutative_Henselization_Masood_Arxiv.tex`
  (`arXiv:2101.08098v1`):
  - Subsection 2.2 (*Coprime polynomials*): `IsLeftCoprime`, `IsRightCoprime`,
    `isLeftCoprime_iff_exists`, `isRightCoprime_iff_exists`, `isRightCoprime_iff_mulOpposite`.
  - Subsection 2.3 (`\label{EuclidAlg}`): `exists_eq_mul_add_of_monic_of_mem_rightIdeal`,
    `exists_eq_mul_add_of_monic_of_mem_twoSidedIdeal`.
  - Subsection 2.4 (`\label{coprime-reduction}`): `isLeftCoprime_iff_map_quotient_of_monic_left`,
    `isLeftCoprime_iff_map_quotient`, `isRightCoprime_iff_map_quotient_of_monic_left`,
    `isRightCoprime_iff_map_quotient`.
-/

@[expose] public section

namespace Papers.arxiv_2101_08098

open Polynomial MulOpposite

/-! ### 1. Left and right coprime polynomials (Subsection 2.2) -/

section CoprimeRing

variable {A B : Type*} [Ring A] [Ring B]

/-- Two polynomials `F₁, F₂ : A[X]` over a ring `A` are *left coprime* if the left ideals they
generate sum to the whole polynomial ring: $A[x]F_1(x) + A[x]F_2(x) = A[x]$. -/
def IsLeftCoprime (F₁ F₂ : A[X]) : Prop :=
  Ideal.span {F₁} ⊔ Ideal.span {F₂} = (⊤ : Ideal A[X])

/-- Unfolding equation for `IsLeftCoprime`. -/
theorem isLeftCoprime_def (F₁ F₂ : A[X]) :
    IsLeftCoprime F₁ F₂ = (Ideal.span {F₁} ⊔ Ideal.span {F₂} = (⊤ : Ideal A[X])) :=
  rfl

/-- Two polynomials `F₁, F₂ : A[X]` over a ring `A` are *right coprime* if the right ideals they
generate sum to the whole polynomial ring: $F_1(x)A[x] + F_2(x)A[x] = A[x]$. -/
def IsRightCoprime (F₁ F₂ : A[X]) : Prop :=
  Submodule.span (A[X])ᵐᵒᵖ {F₁} ⊔ Submodule.span (A[X])ᵐᵒᵖ {F₂} =
    (⊤ : Submodule (A[X])ᵐᵒᵖ A[X])

/-- Unfolding equation for `IsRightCoprime`. -/
theorem isRightCoprime_def (F₁ F₂ : A[X]) :
    IsRightCoprime F₁ F₂ =
      (Submodule.span (A[X])ᵐᵒᵖ {F₁} ⊔ Submodule.span (A[X])ᵐᵒᵖ {F₂} =
        (⊤ : Submodule (A[X])ᵐᵒᵖ A[X])) :=
  rfl

/-- Left coprimality of polynomials is symmetric. -/
@[symm]
theorem IsLeftCoprime.symm {F₁ F₂ : A[X]} (h : IsLeftCoprime F₁ F₂) :
    IsLeftCoprime F₂ F₁ := by
  rw [IsLeftCoprime, sup_comm]
  exact h

/-- Symmetry equivalence for `IsLeftCoprime`. -/
theorem isLeftCoprime_comm {F₁ F₂ : A[X]} :
    IsLeftCoprime F₁ F₂ ↔ IsLeftCoprime F₂ F₁ :=
  ⟨IsLeftCoprime.symm, IsLeftCoprime.symm⟩

/-- Right coprimality of polynomials is symmetric. -/
@[symm]
theorem IsRightCoprime.symm {F₁ F₂ : A[X]} (h : IsRightCoprime F₁ F₂) :
    IsRightCoprime F₂ F₁ := by
  rw [IsRightCoprime, sup_comm]
  exact h

/-- Symmetry equivalence for `IsRightCoprime`. -/
theorem isRightCoprime_comm {F₁ F₂ : A[X]} :
    IsRightCoprime F₁ F₂ ↔ IsRightCoprime F₂ F₁ :=
  ⟨IsRightCoprime.symm, IsRightCoprime.symm⟩

/-- Bézout characterization of left coprime polynomials: `IsLeftCoprime F₁ F₂` holds if and only if
there exist `G₁, G₂ : A[X]` such that `G₁ * F₁ + G₂ * F₂ = 1`. -/
theorem isLeftCoprime_iff_exists {F₁ F₂ : A[X]} :
    IsLeftCoprime F₁ F₂ ↔ ∃ G₁ G₂ : A[X], G₁ * F₁ + G₂ * F₂ = 1 := by
  rw [IsLeftCoprime, Ideal.eq_top_iff_one, Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨G₁, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    obtain ⟨G₂, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    exact ⟨G₁, G₂, huv⟩
  · rintro ⟨G₁, G₂, h⟩
    exact ⟨G₁ * F₁, Ideal.mem_span_singleton'.mpr ⟨G₁, rfl⟩,
      G₂ * F₂, Ideal.mem_span_singleton'.mpr ⟨G₂, rfl⟩, h⟩

/-- Bézout characterization of right coprime polynomials: `IsRightCoprime F₁ F₂` holds if and only
if there exist `G₁, G₂ : A[X]` such that `F₁ * G₁ + F₂ * G₂ = 1`. -/
theorem isRightCoprime_iff_exists {F₁ F₂ : A[X]} :
    IsRightCoprime F₁ F₂ ↔ ∃ G₁ G₂ : A[X], F₁ * G₁ + F₂ * G₂ = 1 := by
  rw [IsRightCoprime, Submodule.eq_top_iff']
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (h 1)
    obtain ⟨g₁, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨g₂, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨unop g₁, unop g₂, huv⟩
  · rintro ⟨G₁, G₂, h⟩ p
    refine Submodule.mem_sup.mpr ⟨F₁ * (G₁ * p),
      Submodule.mem_span_singleton.mpr ⟨op (G₁ * p), rfl⟩,
      F₂ * (G₂ * p), Submodule.mem_span_singleton.mpr ⟨op (G₂ * p), rfl⟩, ?_⟩
    calc
      F₁ * (G₁ * p) + F₂ * (G₂ * p) = (F₁ * G₁ + F₂ * G₂) * p := by
        rw [add_mul, mul_assoc, mul_assoc]
      _ = p := by rw [h, one_mul]

/-- Left coprimality is preserved by `Polynomial.map` along any ring homomorphism `f : A →+* B`. -/
theorem IsLeftCoprime.map (f : A →+* B) {F₁ F₂ : A[X]} (h : IsLeftCoprime F₁ F₂) :
    IsLeftCoprime (F₁.map f) (F₂.map f) := by
  obtain ⟨G₁, G₂, hG⟩ := isLeftCoprime_iff_exists.mp h
  refine isLeftCoprime_iff_exists.mpr ⟨G₁.map f, G₂.map f, ?_⟩
  simpa [Polynomial.map_add, Polynomial.map_mul] using congr_arg (Polynomial.map f) hG

/-- Right coprimality is preserved by `Polynomial.map` along any ring homomorphism `f : A →+* B`. -/
theorem IsRightCoprime.map (f : A →+* B) {F₁ F₂ : A[X]} (h : IsRightCoprime F₁ F₂) :
    IsRightCoprime (F₁.map f) (F₂.map f) := by
  obtain ⟨G₁, G₂, hG⟩ := isRightCoprime_iff_exists.mp h
  refine isRightCoprime_iff_exists.mpr ⟨G₁.map f, G₂.map f, ?_⟩
  simpa [Polynomial.map_add, Polynomial.map_mul] using congr_arg (Polynomial.map f) hG

/-- Left coprimality is invariant under `Polynomial.map` along a ring equivalence `e : A ≃+* B`. -/
theorem isLeftCoprime_map_ringEquiv_iff (e : A ≃+* B) {F₁ F₂ : A[X]} :
    IsLeftCoprime (F₁.map (e : A →+* B)) (F₂.map (e : A →+* B)) ↔ IsLeftCoprime F₁ F₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (e : A →+* B)⟩
  have h' := h.map (e.symm : B →+* A)
  simpa [Polynomial.map_map] using h'

/-- Right coprimality is invariant under `Polynomial.map` along a ring equivalence `e : A ≃+* B`. -/
theorem isRightCoprime_map_ringEquiv_iff (e : A ≃+* B) {F₁ F₂ : A[X]} :
    IsRightCoprime (F₁.map (e : A →+* B)) (F₂.map (e : A →+* B)) ↔ IsRightCoprime F₁ F₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (e : A →+* B)⟩
  have h' := h.map (e.symm : B →+* A)
  simpa [Polynomial.map_map] using h'

/-- Opposite-ring duality between right and left coprimality: `F₁, F₂ : A[X]` are right coprime if
and only if their images in `(Aᵐᵒᵖ)[X]` under `mulOppositeRingEquiv` are left coprime. -/
theorem isRightCoprime_iff_mulOpposite {F₁ F₂ : A[X]} :
    IsRightCoprime F₁ F₂ ↔
      IsLeftCoprime (mulOppositeRingEquiv A (op F₁)) (mulOppositeRingEquiv A (op F₂)) := by
  rw [isRightCoprime_iff_exists, isLeftCoprime_iff_exists]
  constructor
  · rintro ⟨G₁, G₂, h⟩
    refine ⟨mulOppositeRingEquiv A (op G₁), mulOppositeRingEquiv A (op G₂), ?_⟩
    rw [← map_mul, ← map_mul, ← map_add, ← op_mul, ← op_mul, ← op_add, h, op_one, map_one]
  · rintro ⟨H₁, H₂, h⟩
    refine ⟨unop ((mulOppositeRingEquiv A).symm H₁),
      unop ((mulOppositeRingEquiv A).symm H₂), ?_⟩
    apply op_injective
    apply (mulOppositeRingEquiv A).injective
    simpa [op_add, op_mul] using h

private lemma poly_mul_comm_of_mul_comm (hcomm : ∀ a b : A, a * b = b * a) (P Q : A[X]) :
    P * Q = Q * P := by
  have h0 : P * Q - Q * P = 0 := by
    ext n
    rw [coeff_zero, coeff_commutator_eq_sum_antidiagonal]
    exact Finset.sum_eq_zero fun uv _ ↦ sub_eq_zero.mpr (hcomm _ _)
  exact sub_eq_zero.mp h0

/-- Whenever multiplication in `A` is commutative (`∀ a b : A, a * b = b * a`), left coprimality
and right coprimality in `A[X]` coincide. -/
theorem isLeftCoprime_iff_isRightCoprime_of_mul_comm (hcomm : ∀ a b : A, a * b = b * a)
    {F₁ F₂ : A[X]} : IsLeftCoprime F₁ F₂ ↔ IsRightCoprime F₁ F₂ := by
  rw [isLeftCoprime_iff_exists, isRightCoprime_iff_exists]
  constructor
  · rintro ⟨G₁, G₂, h⟩
    exact ⟨G₁, G₂, by rwa [poly_mul_comm_of_mul_comm hcomm F₁ G₁,
      poly_mul_comm_of_mul_comm hcomm F₂ G₂]⟩
  · rintro ⟨G₁, G₂, h⟩
    exact ⟨G₁, G₂, by rwa [poly_mul_comm_of_mul_comm hcomm G₁ F₁,
      poly_mul_comm_of_mul_comm hcomm G₂ F₂]⟩

end CoprimeRing

section CoprimeCommRing

variable {A : Type*} [CommRing A]

/-- Over a commutative ring `A`, `IsLeftCoprime` coincides with `IsCoprime`. -/
theorem isLeftCoprime_iff_isCoprime {F₁ F₂ : A[X]} :
    IsLeftCoprime F₁ F₂ ↔ IsCoprime F₁ F₂ :=
  isLeftCoprime_iff_exists

/-- Over a commutative ring `A`, `IsRightCoprime` coincides with `IsCoprime`. -/
theorem isRightCoprime_iff_isCoprime {F₁ F₂ : A[X]} :
    IsRightCoprime F₁ F₂ ↔ IsCoprime F₁ F₂ :=
  (isLeftCoprime_iff_isRightCoprime_of_mul_comm mul_comm).symm.trans isLeftCoprime_iff_isCoprime

end CoprimeCommRing

/-! ### 2. Right-ideal Euclidean division and monic lifting (Subsection 2.3) -/

section EuclideanDivision

/-- **Lemma 2.2 (`\label{EuclidAlg}`)**: right-ideal Euclidean algorithm over a nontrivial ring
`A`: for every right ideal `I : Submodule Aᵐᵒᵖ A`, every monic polynomial `F : A[X]`, and every
polynomial `G : A[X]` with coefficients in `I`, there exist `Q, R : A[X]` with coefficients in `I`
such that `G = Q * F + R` and `R.degree < F.degree`. -/
theorem exists_eq_mul_add_of_monic_of_mem_rightIdeal {A : Type*} [Ring A] [Nontrivial A]
    (I : Submodule Aᵐᵒᵖ A) {F G : A[X]} (hF : F.Monic) (hG : MemCoeffs (I : Set A) G) :
    ∃ Q R : A[X], MemCoeffs (I : Set A) Q ∧ MemCoeffs (I : Set A) R ∧
      G = Q * F + R ∧ R.degree < F.degree := by
  suffices ∀ (d : WithBot ℕ) (G : A[X]), G.degree = d → MemCoeffs (I : Set A) G →
      ∃ Q R : A[X], MemCoeffs (I : Set A) Q ∧ MemCoeffs (I : Set A) R ∧
        G = Q * F + R ∧ R.degree < F.degree from this G.degree G rfl hG
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro G hd hG
    by_cases hlt : G.degree < F.degree
    · exact ⟨0, G, memCoeffs_zero I.zero_mem, hG, by simp, hlt⟩
    · have hle : F.degree ≤ G.degree := not_lt.mp hlt
      have hF0 : F ≠ 0 := hF.ne_zero
      have hG0 : G ≠ 0 := by
        intro h0
        rw [h0, degree_zero, degree_eq_natDegree hF0] at hle
        exact not_le_of_gt (WithBot.bot_lt_coe F.natDegree) hle
      have hnat : F.natDegree ≤ G.natDegree := by
        rwa [degree_eq_natDegree hF0, degree_eq_natDegree hG0, Nat.cast_le] at hle
      let m := G.natDegree
      let n := F.natDegree
      let bm := G.leadingCoeff
      have hbm0 : bm ≠ 0 := leadingCoeff_ne_zero.mpr hG0
      have hbmI : bm ∈ I := hG m
      let T : A[X] := monomial (m - n) bm
      have hTI : MemCoeffs (I : Set A) T := memCoeffs_monomial I.zero_mem (m - n) hbmI
      have hTFI : MemCoeffs (I : Set A) (T * F) := hTI.mul_right I F
      let G₁ : A[X] := G - T * F
      have hG₁I : MemCoeffs (I : Set A) G₁ :=
        MemCoeffs.sub_of_addSubgroupClass I hG hTFI
      have hdegTF : (T * F).degree = G.degree := by
        rw [hF.degree_mul, degree_monomial _ hbm0, degree_eq_natDegree hF0,
          degree_eq_natDegree hG0, ← Nat.cast_add, Nat.sub_add_cancel hnat]
      have hlcTF : (T * F).leadingCoeff = G.leadingCoeff := by
        rw [leadingCoeff_mul_monic hF, leadingCoeff_monomial]
      have hdegG₁ : G₁.degree < d := by
        rw [← hd]
        exact degree_sub_lt_left hdegTF.symm hG0 hlcTF.symm
      obtain ⟨Q₁, R, hQ₁I, hRI, hG₁eq, hRdeg⟩ := ih G₁.degree hdegG₁ G₁ rfl hG₁I
      refine ⟨T + Q₁, R, MemCoeffs.add_of_addSubmonoidClass I hTI hQ₁I, hRI, ?_, hRdeg⟩
      rw [add_mul, add_assoc, ← hG₁eq]
      exact (add_sub_cancel (T * F) G).symm

/-- Two-sided ideal specialization of right-ideal Euclidean division: for `(I : Ideal A)` with
`[I.IsTwoSided]`, monic `F : A[X]`, and `G ∈ I[X]`, there exist `Q, R ∈ I[X]` with
`G = Q * F + R` and `R.degree < F.degree`. -/
theorem exists_eq_mul_add_of_monic_of_mem_twoSidedIdeal {A : Type*} [Ring A] [Nontrivial A]
    (I : Ideal A) [I.IsTwoSided] {F G : A[X]} (hF : F.Monic) (hG : MemCoeffs (I : Set A) G) :
    ∃ Q R : A[X], MemCoeffs (I : Set A) Q ∧ MemCoeffs (I : Set A) R ∧
      G = Q * F + R ∧ R.degree < F.degree := by
  let Iright : Submodule Aᵐᵒᵖ A :=
    { carrier := I
      add_mem' := I.add_mem
      zero_mem' := I.zero_mem
      smul_mem' := fun r _ hx ↦ I.mul_mem_right (unop r) hx }
  exact exists_eq_mul_add_of_monic_of_mem_rightIdeal Iright hF hG

/-- Monic lifting along a surjective ring homomorphism: for surjective `f : A →+* B` and monic
`g : B[X]`, there exists a monic polynomial `G : A[X]` with `G.natDegree = g.natDegree` and
`G.map f = g`. -/
theorem exists_monic_map_eq_of_surjective {A B : Type*} [Ring A] [Ring B] {f : A →+* B}
    (hf : Function.Surjective f) {g : B[X]} (hg : g.Monic) :
    ∃ G : A[X], G.Monic ∧ G.natDegree = g.natDegree ∧ G.map f = g := by
  rcases subsingleton_or_nontrivial B with _ | _
  · refine ⟨1, monic_one, ?_, Subsingleton.elim _ _⟩
    rw [natDegree_one, Subsingleton.elim g 0, natDegree_zero]
  · have : Nontrivial A := f.domain_nontrivial
    let d := g.natDegree
    choose a ha using fun i : ℕ ↦ hf (g.coeff i)
    let R : A[X] := ∑ i ∈ Finset.range d, C (a i) * X ^ i
    have hRcoeff_lt : ∀ {k : ℕ}, k < d → R.coeff k = a k := by
      intro k hk
      rw [finsetSum_coeff]
      simp [Finset.mem_range.mpr hk]
    have hRcoeff_ge : ∀ {k : ℕ}, d ≤ k → R.coeff k = 0 := by
      intro k hk
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : k ≠ i := (Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)).symm
      simp [hne]
    have hRdeg : R.degree < (X ^ d : A[X]).degree := by
      rw [degree_X_pow, degree_lt_iff_coeff_zero]
      exact fun k hk ↦ hRcoeff_ge hk
    let G : A[X] := X ^ d + R
    have hGdeg : G.degree = d := by
      rw [degree_add_eq_left_of_degree_lt hRdeg, degree_X_pow]
    have hGnat : G.natDegree = d := natDegree_eq_of_degree_eq_some hGdeg
    have hGmonic : G.Monic := by
      rw [Monic.def, leadingCoeff, hGnat, coeff_add, coeff_X_pow_self, hRcoeff_ge le_rfl,
        add_zero]
    refine ⟨G, hGmonic, hGnat, ?_⟩
    ext k
    rw [coeff_map, coeff_add, coeff_X_pow]
    rcases lt_trichotomy k d with hlt | rfl | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, zero_add, hRcoeff_lt hlt, ha]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hRcoeff_ge le_rfl, add_zero, map_one]
      exact hg.leadingCoeff.symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne', zero_add, hRcoeff_ge hgt.le, map_zero,
        coeff_eq_zero_of_natDegree_lt hgt]

end EuclideanDivision

/-! ### 3. Coprime lifting over Jacobson pairs (Subsection 2.4) -/

section JacobsonPairs

private lemma mem_smul_top_of_memCoeffs {A : Type*} [Ring A] (J : Ideal A) {P : A[X]}
    (hP : MemCoeffs (J : Set A) P) :
    P ∈ J • (⊤ : Submodule A A[X]) := by
  rw [P.as_sum_range_C_mul_X_pow]
  refine sum_mem fun k _ ↦ ?_
  rw [C_mul']
  exact Submodule.smul_mem_smul (hP k) Submodule.mem_top

/-- Over a Jacobson pair `(A, I)` (`I ≤ Ring.jacobson A`), if `F₁ : A[X]` is monic, then
`F₁, F₂ : A[X]` are left coprime if and only if their reductions in `(A ⧸ I)[X]` are left
coprime. -/
theorem isLeftCoprime_iff_map_quotient_of_monic_left {A : Type*} [Ring A] {I : Ideal A}
    [I.IsTwoSided] (hI : I ≤ Ring.jacobson A) {F₁ F₂ : A[X]} (hF₁ : F₁.Monic) :
    IsLeftCoprime F₁ F₂ ↔
      IsLeftCoprime (F₁.map (Ideal.Quotient.mk I)) (F₂.map (Ideal.Quotient.mk I)) := by
  refine ⟨fun h ↦ h.map (Ideal.Quotient.mk I), fun hbar ↦ ?_⟩
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  · classical
    obtain ⟨g₁, g₂, hg⟩ := isLeftCoprime_iff_exists.mp hbar
    obtain ⟨G₁, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective g₁
    obtain ⟨G₂, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective g₂
    let H : A[X] := 1 - (G₁ * F₁ + G₂ * F₂)
    have hHI : MemCoeffs (I : Set A) H := by
      rw [← map_quotient_mk_eq_zero_iff]
      simp [H, hg]
    let L₁ : Submodule A A[X] := (Ideal.span {F₁}).restrictScalars A
    let L₁₂ : Submodule A A[X] := (Ideal.span {F₁} ⊔ Ideal.span {F₂}).restrictScalars A
    let N : Submodule A (A[X] ⧸ L₁) := L₁₂.map L₁.mkQ
    have hMfg : (⊤ : Submodule A (A[X] ⧸ L₁)).FG := by
      refine ⟨(Finset.range F₁.natDegree).image (fun k ↦ L₁.mkQ (X ^ k)), ?_⟩
      rw [Submodule.eq_top_iff']
      intro m
      obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective L₁ m
      obtain ⟨Q, R, -, -, hpQR, hRdeg⟩ :=
        exists_eq_mul_add_of_monic_of_mem_rightIdeal (⊤ : Submodule Aᵐᵒᵖ A) hF₁
          (fun _ ↦ Submodule.mem_top) (G := p)
      have hQF₁ : L₁.mkQ (Q * F₁) = 0 :=
        (Submodule.Quotient.mk_eq_zero L₁).mpr (Ideal.mem_span_singleton'.mpr ⟨Q, rfl⟩)
      rw [hpQR, map_add, hQF₁, zero_add]
      have hRsum : R = ∑ k ∈ Finset.range F₁.natDegree, R.coeff k • (X ^ k : A[X]) := by
        ext k
        rw [finsetSum_coeff]
        simp_rw [← C_mul']
        by_cases hk : k < F₁.natDegree
        · simp [Finset.mem_range.mpr hk]
        · rw [Finset.sum_eq_zero fun j hj ↦ by
            have hne : k ≠ j := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hk))
            simp [hne]]
          refine coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hRdeg ?_)
          rw [degree_eq_natDegree hF₁.ne_zero]
          exact WithBot.coe_le_coe.mpr (not_lt.mp hk)
      rw [hRsum, map_sum]
      refine sum_mem fun k hk ↦ ?_
      rw [LinearMap.map_smul]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_image_of_mem _ hk))
    have hMNfg : (⊤ : Submodule A ((A[X] ⧸ L₁) ⧸ N)).FG := by
      have htop : (⊤ : Submodule A ((A[X] ⧸ L₁) ⧸ N)) =
          (⊤ : Submodule A (A[X] ⧸ L₁)).map N.mkQ := by
        rw [Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective N)]
      rw [htop]
      exact hMfg.map N.mkQ
    have hle : (⊤ : Submodule A ((A[X] ⧸ L₁) ⧸ N)) ≤
        Ring.jacobson A • (⊤ : Submodule A ((A[X] ⧸ L₁) ⧸ N)) := by
      intro x _
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N x
      obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective L₁ m
      let u : A[X] := (p * G₁) * F₁ + (p * G₂) * F₂
      have hp : p = u + p * H := by
        dsimp [u, H]
        rw [mul_sub, mul_one, mul_add, mul_assoc, mul_assoc, add_sub_cancel]
      have huL₁₂ : u ∈ L₁₂ := Submodule.mem_sup.mpr
        ⟨(p * G₁) * F₁, Ideal.mem_span_singleton'.mpr ⟨p * G₁, rfl⟩,
         (p * G₂) * F₂, Ideal.mem_span_singleton'.mpr ⟨p * G₂, rfl⟩, rfl⟩
      have huN : N.mkQ (L₁.mkQ u) = 0 :=
        (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.mem_map_of_mem huL₁₂)
      have hpHJ : p * H ∈ (Ring.jacobson A) • (⊤ : Submodule A A[X]) :=
        mem_smul_top_of_memCoeffs (Ring.jacobson A) ((hHI.mul_left I p).mono hI)
      rw [hp, map_add, map_add, huN, zero_add]
      have hmap :
          Submodule.map (N.mkQ.comp L₁.mkQ) (Ring.jacobson A • (⊤ : Submodule A A[X])) ≤
            Ring.jacobson A • (⊤ : Submodule A ((A[X] ⧸ L₁) ⧸ N)) := by
        rw [Submodule.map_smul'']
        exact Submodule.smul_le.mpr fun r hr y _ ↦ Submodule.smul_mem_smul hr Submodule.mem_top
      exact hmap (Submodule.mem_map_of_mem hpHJ)
    have hbot : (⊤ : Submodule A ((A[X] ⧸ L₁) ⧸ N)) = ⊥ :=
      Submodule.FG.eq_bot_of_le_jacobson_smul hMNfg hle
    have h1zero : N.mkQ (L₁.mkQ 1) = 0 := by
      rw [← Submodule.mem_bot (R := A), ← hbot]
      exact Submodule.mem_top
    have h1N : L₁.mkQ 1 ∈ N := (Submodule.Quotient.mk_eq_zero N).mp h1zero
    obtain ⟨q, hqL₁₂, hq1⟩ := Submodule.mem_map.mp h1N
    have hsubL₁ : 1 - q ∈ L₁ := (Submodule.Quotient.eq L₁).mp hq1.symm
    have hL₁_le : L₁ ≤ L₁₂ := fun _ hx ↦
      (le_sup_left : Ideal.span {F₁} ≤ Ideal.span {F₁} ⊔ Ideal.span {F₂}) hx
    have h1L₁₂ : (1 : A[X]) ∈ Ideal.span {F₁} ⊔ Ideal.span {F₂} := by
      change (1 : A[X]) ∈ L₁₂
      rw [← sub_add_cancel 1 q]
      exact L₁₂.add_mem (hL₁_le hsubL₁) hqL₁₂
    exact (Ideal.eq_top_iff_one _).mpr h1L₁₂

/-- **Lemma 2.3 (`\label{coprime-reduction}`, left case)**: over a Jacobson pair `(A, I)`
(`I ≤ Ring.jacobson A`), monic polynomials `F₁, F₂ : A[X]` are left coprime in `A[X]` if and
only if their reductions in `(A ⧸ I)[X]` are left coprime. -/
theorem isLeftCoprime_iff_map_quotient {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson A) {F₁ F₂ : A[X]} (hF₁ : F₁.Monic) (hF₂ : F₂.Monic) :
    IsLeftCoprime F₁ F₂ ↔
      IsLeftCoprime (F₁.map (Ideal.Quotient.mk I)) (F₂.map (Ideal.Quotient.mk I)) := by
  rcases le_total F₁.natDegree F₂.natDegree with _ | _
  · exact isLeftCoprime_iff_map_quotient_of_monic_left hI hF₁
  · rw [isLeftCoprime_comm (F₁ := F₁),
      isLeftCoprime_comm (F₁ := F₁.map (Ideal.Quotient.mk I))]
    exact isLeftCoprime_iff_map_quotient_of_monic_left hI hF₂

/-- Over a Jacobson pair `(A, I)` (`I ≤ Ring.jacobson A`), if `F₁ : A[X]` is monic, then
`F₁, F₂ : A[X]` are right coprime if and only if their reductions in `(A ⧸ I)[X]` are right
coprime. -/
theorem isRightCoprime_iff_map_quotient_of_monic_left {A : Type*} [Ring A] {I : Ideal A}
    [I.IsTwoSided] (hI : I ≤ Ring.jacobson A) {F₁ F₂ : A[X]} (hF₁ : F₁.Monic) :
    IsRightCoprime F₁ F₂ ↔
      IsRightCoprime (F₁.map (Ideal.Quotient.mk I)) (F₂.map (Ideal.Quotient.mk I)) := by
  let J : Ideal Aᵐᵒᵖ := I.toTwoSided.op.asIdeal
  have hJ : J ≤ Ring.jacobson Aᵐᵒᵖ := fun x hx ↦
    TauCeti.Ring.mem_jacobson_mulOpposite_iff.mpr (hI (by simpa [J] using hx))
  have hF₁' : (mulOppositeRingEquiv A (op F₁)).Monic :=
    monic_mulOppositeRingEquiv_iff.mpr hF₁
  rw [isRightCoprime_iff_mulOpposite, isRightCoprime_iff_mulOpposite,
    isLeftCoprime_iff_map_quotient_of_monic_left hJ hF₁',
    ← isLeftCoprime_map_ringEquiv_iff (quotientMulOppositeRingEquiv I),
    map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv,
    map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv]

/-- **Lemma 2.3 (`\label{coprime-reduction}`, right case)**: over a Jacobson pair `(A, I)`
(`I ≤ Ring.jacobson A`), monic polynomials `F₁, F₂ : A[X]` are right coprime in `A[X]` if and
only if their reductions in `(A ⧸ I)[X]` are right coprime. -/
theorem isRightCoprime_iff_map_quotient {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (hI : I ≤ Ring.jacobson A) {F₁ F₂ : A[X]} (hF₁ : F₁.Monic) (hF₂ : F₂.Monic) :
    IsRightCoprime F₁ F₂ ↔
      IsRightCoprime (F₁.map (Ideal.Quotient.mk I)) (F₂.map (Ideal.Quotient.mk I)) := by
  rcases le_total F₁.natDegree F₂.natDegree with _ | _
  · exact isRightCoprime_iff_map_quotient_of_monic_left hI hF₁
  · rw [isRightCoprime_comm (F₁ := F₁),
      isRightCoprime_comm (F₁ := F₁.map (Ideal.Quotient.mk I))]
    exact isRightCoprime_iff_map_quotient_of_monic_left hI hF₂

end JacobsonPairs

end Papers.arxiv_2101_08098
