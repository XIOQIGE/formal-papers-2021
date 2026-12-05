module

/- Source paper attribution (adapted work):
   Adapted from: Alexander L. Gavrilyuk, Klaus Metsch, and Francesco Pavese,
   "A modular equality for m-ovoids of elliptic quadrics",
   arXiv:2111.07350 (v1), https://arxiv.org/abs/2111.07350.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2111_07350.MOvoid
public import Papers.arxiv_2111_07350.WeightedOvoid

/-!
# Modular Equality for $m$-Ovoids of Elliptic Quadrics $Q^-(2r+1, q)$

This module formalizes the polar-subspace specialization for $m$-ovoids and Section 3 of
Gavrilyuk–Metsch–Pavese (2021), proving the modular equality
`ellipticModularPoly r (Nat.card F) m ≡ 0 [ZMOD (Nat.card F : ℤ) + 1]` for every $m$-ovoid of an
elliptic quadric $Q^-(2r+1, q)$ in arbitrary characteristic and rank, connecting it with the
admissible-$m$ counts from `Papers.arxiv_2111_07350.SolutionCount`, and instantiating the theory
on $Q^-(5, 2)$.

## Main declarations

- **Characteristic weight and polar-subspace specialization**:
  `Papers.arxiv_2111_07350.indicatorWeight`, `Papers.arxiv_2111_07350.indicatorWeight_def`,
  `Papers.arxiv_2111_07350.indicatorWeight_of_mem`,
  `Papers.arxiv_2111_07350.indicatorWeight_of_notMem`,
  `Papers.arxiv_2111_07350.indicatorWeight_sq`,
  `Papers.arxiv_2111_07350.pointWeightSum_indicatorWeight`,
  `Papers.arxiv_2111_07350.weightedNormSq_indicatorWeight`,
  `Papers.arxiv_2111_07350.isWeightedMOvoid_indicator`,
  `Papers.arxiv_2111_07350.ncard_polarSubspace_inter_of_isMOvoid`,
  `Papers.arxiv_2111_07350.ncard_polarSubspace_inter_of_isMOvoid_rat`.
- **Quotient-weight norm identities and modular equality**:
  `Papers.arxiv_2111_07350.weightedNormSq_quotientWeight_indicator`,
  `Papers.arxiv_2111_07350.weightedNormSq_quotientWeight_indicator_modEq`,
  `Papers.arxiv_2111_07350.ellipticQuadric_mOvoid_modular`.
- **Admissible-$m$ counts**:
  `Papers.arxiv_2111_07350.ellipticQuadric_mOvoid_mem_Icc_filter`,
  `Papers.arxiv_2111_07350.ellipticQuadric_nontrivial_mOvoid_mem_Ico_filter`,
  `Papers.arxiv_2111_07350.card_admissible_m_of_ellipticQuadric`,
  `Papers.arxiv_2111_07350.card_nontrivial_admissible_m_of_ellipticQuadric`.
- **Concrete non-vacuity and application witnesses on $Q^-(5, 2)$**:
  `Papers.arxiv_2111_07350.isEllipticQuadricForm_qminus5_zmod_two`,
  `Papers.arxiv_2111_07350.no_nontrivial_mOvoid_qminus5_zmod_two`,
  `Papers.arxiv_2111_07350.qminus5_zmod_two_modular_witness`.

## Source correspondence

- `text12.tex` (`arXiv:2111.07350v1`):
  - Polar-subspace specialization for $m$-ovoids (`\label{sect:prelim}`, lines 233–236):
    `Papers.arxiv_2111_07350.indicatorWeight`,
    `Papers.arxiv_2111_07350.isWeightedMOvoid_indicator`,
    `Papers.arxiv_2111_07350.ncard_polarSubspace_inter_of_isMOvoid`,
    `Papers.arxiv_2111_07350.ncard_polarSubspace_inter_of_isMOvoid_rat`.
  - Section `\label{sect:eq}`, Lemma `\ref{lines}` (`\eqref{eq:doublecount}`, lines 735–745):
    `Papers.arxiv_2111_07350.weightedNormSq_quotientWeight_indicator`.
  - Section `\label{sect:eq}`, Lemma `\ref{lines_modular}` (`\eqref{eq:modcount}`, lines 760–775):
    `Papers.arxiv_2111_07350.weightedNormSq_quotientWeight_indicator_modEq`.
  - Theorem `\ref{th:1}` (`\eqref{eq:main}`, lines 34–56 and 866–897):
    `Papers.arxiv_2111_07350.ellipticQuadric_mOvoid_modular`.
  - Admissible-$m$ counts (lines 925–930):
    `Papers.arxiv_2111_07350.ellipticQuadric_mOvoid_mem_Icc_filter`,
    `Papers.arxiv_2111_07350.ellipticQuadric_nontrivial_mOvoid_mem_Ico_filter`,
    `Papers.arxiv_2111_07350.card_admissible_m_of_ellipticQuadric`,
    `Papers.arxiv_2111_07350.card_nontrivial_admissible_m_of_ellipticQuadric`.

## Formalization Notes

- In `text12.tex` (`arXiv:2111.07350v1`), lines 925–930 state that
  the number of admissible values of $m$ for an $m$-ovoid of $\mathcal{Q}^-(2r+1, q)$ equals
  `paperDisplayedAdmissibleCount q r`. Because both trivial values $m = 0$ (empty) and
  $m = (q^r - 1)/(q - 1)$ (all points) satisfy $F(m) \equiv 0 \pmod{q + 1}$
  (`ellipticModularPoly_zero_modEq` and `ellipticModularPoly_generatorPointCard_modEq`),
  `paperDisplayedAdmissibleCount q r` actually counts solutions in the half-open interval
  $0 \le m < (q^r - 1)/(q - 1)$ (`card_Ico_ellipticModularPoly_modEq_zero`), omitting the upper
  endpoint $m = (q^r - 1)/(q - 1)$:
  - Over all admissible values $0 \le m \le (q^r - 1)/(q - 1)$, the count is
    `paperDisplayedAdmissibleCount q r + 1` (`card_Icc_ellipticModularPoly_modEq_zero`,
    `card_admissible_m_of_ellipticQuadric`).
  - Over nontrivial values $1 \le m < (q^r - 1)/(q - 1)$, the count is
    `paperDisplayedAdmissibleCount q r - 1` (`card_Ico_one_ellipticModularPoly_modEq_zero`,
    `card_nontrivial_admissible_m_of_ellipticQuadric`).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2111_07350

open Projectivization

/-! ### 1. Characteristic weight and polar-subspace specialization -/

section IndicatorWeight

/-- The `(0, 1)`-characteristic weight function on `α` taking `1` on `O` and `0` off `O`. -/
noncomputable def indicatorWeight {α : Type*} (O : Set α) (x : α) : ℤ := by
  classical exact if x ∈ O then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2111_07350.indicatorWeight`. -/
theorem indicatorWeight_def {α : Type*} (O : Set α) (x : α) :
    indicatorWeight O x = by classical exact if x ∈ O then 1 else 0 := rfl

/-- Evaluating `indicatorWeight O` at a member `x ∈ O` yields `1`. -/
@[simp, grind =]
theorem indicatorWeight_of_mem {α : Type*} {O : Set α} {x : α} (hx : x ∈ O) :
    indicatorWeight O x = 1 := by
  classical
  simp [indicatorWeight_def, hx]

/-- Evaluating `indicatorWeight O` outside `O` yields `0`. -/
@[simp, grind =]
theorem indicatorWeight_of_notMem {α : Type*} {O : Set α} {x : α} (hx : x ∉ O) :
    indicatorWeight O x = 0 := by
  classical
  simp [indicatorWeight_def, hx]

/-- The characteristic weight `indicatorWeight O x` is idempotent: its square equals itself. -/
@[simp, grind =]
theorem indicatorWeight_sq {α : Type*} (O : Set α) (x : α) :
    (indicatorWeight O x) ^ 2 = indicatorWeight O x := by
  by_cases hx : x ∈ O <;> simp [hx]

/-- On a finite projective space `ℙ K V`, `pointWeightSum (indicatorWeight O) X` equals
`((X ∩ O).ncard : ℤ)`. -/
theorem pointWeightSum_indicatorWeight {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Finite (ℙ K V)] (O X : Set (ℙ K V)) :
    pointWeightSum (indicatorWeight O) X = ((X ∩ O).ncard : ℤ) := by
  classical
  cases nonempty_fintype (ℙ K V)
  rw [pointWeightSum_def, finsum_eq_sum_of_fintype]
  have hite : (∑ P : ℙ K V, if P ∈ X then indicatorWeight O P else 0) =
      ∑ P : ℙ K V, if P ∈ X ∩ O then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases hPX : P ∈ X <;> by_cases hPO : P ∈ O <;> simp [hPX, hPO]
  rw [hite, Finset.sum_boole]
  norm_cast
  rw [← Set.ncard_coe_finset]
  congr 1
  ext P
  simp

/-- On a finite projective space `ℙ K V`, `weightedNormSq (indicatorWeight O)` equals
`(O.ncard : ℤ)`. -/
theorem weightedNormSq_indicatorWeight {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Finite (ℙ K V)] (O : Set (ℙ K V)) :
    weightedNormSq (indicatorWeight O) = (O.ncard : ℤ) := by
  have heq : weightedNormSq (indicatorWeight O) = pointWeightSum (indicatorWeight O) Set.univ := by
    classical
    rw [weightedNormSq_def, pointWeightSum_def]
    congr 1
    ext P
    simp [indicatorWeight_sq]
  rw [heq, pointWeightSum_indicatorWeight, Set.univ_inter]

/-- The `(0, 1)`-characteristic function `indicatorWeight O` of an `m`-ovoid `O` of a finite
elliptic quadric `Q` of rank `r ≥ 1` is a weighted `m`-ovoid of `Q`. -/
theorem isWeightedMOvoid_indicator {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) :
    IsWeightedMOvoid Q r (indicatorWeight O) m := by
  classical
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  rw [isWeightedMOvoid_iff]
  refine ⟨fun P hPQ ↦ indicatorWeight_of_notMem fun hPO ↦ hPQ (hO.1 hPO), fun P hPQ ↦ ?_⟩
  rw [pointWeightSum_indicatorWeight, ncard_pointPolarHyperplane_inter_of_isMOvoid hQ hr hO hPQ]
  by_cases hPO : P ∈ O
  · have hm : 1 ≤ m := hO.one_le_of_mem hQ hPO
    simp only [hPO, ↓reduceIte, indicatorWeight_of_mem hPO, mul_one]
    zify [hm]
    ring
  · simp only [hPO, ↓reduceIte, indicatorWeight_of_notMem hPO, mul_zero, add_zero]
    push_cast
    ring

/-- Polar-subspace intersection identity for an `m`-ovoid: for a finite elliptic quadric `Q` of
rank `r ≥ 1`, an `m`-ovoid `O` of `Q`, and any projective `j`-space `L`
(`Module.finrank F L.submodule = j + 1`) with `j ≤ r`, we have
`((polarSubspace Q L : Set (ℙ F V)) ∩ O).ncard`
`+ Nat.card F ^ (r - j) * ((L : Set (ℙ F V)) ∩ O).ncard = m * (Nat.card F ^ (r - j) + 1)`. -/
theorem ncard_polarSubspace_inter_of_isMOvoid
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m)
    {j : ℕ} (hj : j ≤ r) {L : Projectivization.Subspace F V}
    (hL : Module.finrank F L.submodule = j + 1) :
    ((polarSubspace Q L : Set (ℙ F V)) ∩ O).ncard +
      Nat.card F ^ (r - j) * ((L : Set (ℙ F V)) ∩ O).ncard =
      m * (Nat.card F ^ (r - j) + 1) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  have h := (isWeightedMOvoid_indicator hQ hr hO).pointWeightSum_polarSubspace_int hQ hr hj hL
  rw [pointWeightSum_indicatorWeight, pointWeightSum_indicatorWeight] at h
  exact_mod_cast h

/-- Rational polar-subspace intersection identity for an `m`-ovoid (`text12.tex`, lines 233–236)
for any projective `j`-space `L` (`Module.finrank F L.submodule = j + 1`), without assuming `j ≤ r`:
`|(L^\perp ∩ O)| + q^(r - j : ℤ) * |(L ∩ O)| = m * (q^(r - j : ℤ) + 1)` in `ℚ`. -/
theorem ncard_polarSubspace_inter_of_isMOvoid_rat
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m)
    {j : ℕ} {L : Projectivization.Subspace F V} (hL : Module.finrank F L.submodule = j + 1) :
    (((polarSubspace Q L : Set (ℙ F V)) ∩ O).ncard : ℚ) +
      (Nat.card F : ℚ) ^ ((r : ℤ) - (j : ℤ)) * (((L : Set (ℙ F V)) ∩ O).ncard : ℚ) =
      (m : ℚ) * ((Nat.card F : ℚ) ^ ((r : ℤ) - (j : ℤ)) + 1) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  have h := (isWeightedMOvoid_indicator hQ hr hO).pointWeightSum_polarSubspace_rat hQ hr hL
  rw [pointWeightSum_indicatorWeight, pointWeightSum_indicatorWeight] at h
  simpa using h

end IndicatorWeight

/-! ### 2. Quotient-weight identities and the modular equality -/

section ModularEqualityProof

/-- Exact squared-norm formula for `quotientWeight hP₀ (indicatorWeight O)` of an `m`-ovoid `O`
at a quadric point `P₀ ∈ projectiveQuadric Q` when `1 ≤ r`. -/
theorem weightedNormSq_quotientWeight_indicator
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 1 ≤ r)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m)
    {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q) :
    weightedNormSq (quotientWeight hP₀ (indicatorWeight O)) =
      indicatorWeight O P₀ + (indicatorWeight O P₀ + (m : ℤ) * ((Nat.card F : ℤ) - 1)) ^ 2 -
        indicatorWeight O P₀ * ((Nat.card F : ℤ) + 1) * ((Nat.card F : ℤ) ^ r + 1) +
        (m : ℤ) * ((Nat.card F : ℤ) ^ r + (Nat.card F : ℤ)) := by
  have : FiniteDimensional F V := hQ.finiteDimensional
  have : Finite V := Module.finite_of_finite F
  have : Finite (ℙ F V) := Quotient.finite _
  have hμ : IsWeightedMOvoid Q r (indicatorWeight O) m := isWeightedMOvoid_indicator hQ hr hO
  have hrec := weightedNormSq_eq_quotient hμ hQ hr hP₀
  have hfun : (fun P ↦ (indicatorWeight O P) ^ 2) = indicatorWeight O :=
    funext (indicatorWeight_sq O)
  have hnorm : weightedNormSq (indicatorWeight O) =
      (m : ℤ) * ((Nat.card F : ℤ) ^ (r + 1) + 1) := by
    rw [weightedNormSq_eq_pointWeightSum_quadric hμ.1, hfun, hμ.pointWeightSum_quadric hQ hr]
  have hP₀H : P₀ ∈ (pointPolarHyperplane Q P₀ : Set (ℙ F V)) :=
    mem_pointPolarHyperplane_iff.mpr (arePolarOrthogonal_self_of_mem_projectiveQuadric hP₀)
  have hperp : pointWeightSum (fun P ↦ (indicatorWeight O P) ^ 2)
        ((pointPolarHyperplane Q P₀ : Set (ℙ F V)) \ {P₀}) =
      (m : ℤ) * ((Nat.card F : ℤ) ^ r + 1) -
        ((Nat.card F : ℤ) ^ r + 1) * indicatorWeight O P₀ := by
    rw [hfun, pointWeightSum_sdiff _ (Set.singleton_subset_iff.mpr hP₀H),
      pointWeightSum_singleton]
    linarith [hμ.2 P₀ hP₀]
  have hsq : (indicatorWeight O P₀) ^ 2 = indicatorWeight O P₀ := indicatorWeight_sq O P₀
  have hpow : (Nat.card F : ℤ) ^ (r + 1) = (Nat.card F : ℤ) * (Nat.card F : ℤ) ^ r := by ring
  rw [hnorm, hperp, hsq, hpow] at hrec
  linear_combination hrec

/-- Modular congruence modulo `2 * (Nat.card F + 1)` for
`weightedNormSq (quotientWeight hP₀ (indicatorWeight O))` when `2 ≤ r`. -/
theorem weightedNormSq_quotientWeight_indicator_modEq
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) (hr : 2 ≤ r)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m)
    {P₀ : ℙ F V} (hP₀ : P₀ ∈ projectiveQuadric Q) :
    weightedNormSq (quotientWeight hP₀ (indicatorWeight O)) ≡
      (if Odd r then
        -2 * (Nat.card F : ℤ) * ((m : ℤ) - indicatorWeight O P₀) ^ 2 +
          ((Nat.card F : ℤ) + 1) * ((Nat.card F : ℤ) ^ (r - 1) + 1) *
            ((m : ℤ) - indicatorWeight O P₀)
      else
        ((Nat.card F : ℤ) ^ 2 + 1) * ((m : ℤ) - indicatorWeight O P₀) ^ 2)
      [ZMOD 2 * ((Nat.card F : ℤ) + 1)] := by
  have hμ : IsWeightedMOvoid Q r (indicatorWeight O) m :=
    isWeightedMOvoid_indicator hQ (by omega) hO
  have hμ' := isWeightedMOvoid_quotientWeight hμ hQ (by omega) hP₀
  have hQ' := isEllipticQuadricForm_quotientQuadricForm hQ (by omega) hP₀
  have hmod := weightedNormSq_modEq hμ' hQ' (by omega)
  have hev_iff : Even (r - 1) ↔ Odd r := by
    rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk1 : 1 ≤ k := by omega
      have hnot_ev : ¬ Even (r - 1) := fun ⟨t, ht⟩ ↦ by omega
      have hnot_odd : ¬ Odd r := Nat.not_odd_iff_even.mpr ⟨k, hk⟩
      exact iff_of_false hnot_ev hnot_odd
    · have hev : Even (r - 1) := ⟨k, by omega⟩
      exact iff_of_true hev ⟨k, hk⟩
  simpa only [hev_iff] using hmod

private lemma even_int_mul_pred_self (a : ℤ) : Even (a * (a - 1)) := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * ((k + k) - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by ring⟩

private lemma even_int_sq_sub_self (a : ℤ) : Even (a ^ 2 - a) := by
  simpa [sq, mul_sub, mul_one] using even_int_mul_pred_self a

private lemma dvd_two_mul_add_one_pow_sub_sq (q : ℤ) {r : ℕ} (hr : 2 ≤ r) (hro : Odd r) :
    2 * (q + 1) ∣ q ^ (r - 1) - q ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r - 1 = 2 + 2 * k := by
    obtain ⟨t, rfl⟩ := hro
    exact ⟨t - 1, by omega⟩
  rw [hk, pow_add, pow_mul]
  have hdvd : q ^ 2 - 1 ∣ (q ^ 2) ^ k - 1 := by
    simpa [one_pow] using sub_dvd_pow_sub_pow (q ^ 2) 1 k
  obtain ⟨s, hs⟩ := hdvd
  obtain ⟨u, hu⟩ := even_int_mul_pred_self q
  have heq : q ^ 2 * (q ^ 2) ^ k - q ^ 2 = (q + 1) * (q * (q - 1)) * (q * s) := by
    calc q ^ 2 * (q ^ 2) ^ k - q ^ 2 = q ^ 2 * ((q ^ 2) ^ k - 1) := by ring
      _ = q ^ 2 * ((q ^ 2 - 1) * s) := by rw [hs]
      _ = (q + 1) * (q * (q - 1)) * (q * s) := by ring
  rw [heq, hu]
  exact ⟨u * (q * s), by ring⟩

private lemma geom_sum_neg_mul_add_one_of_odd (q : ℤ) {n : ℕ} (hn : Odd n) :
    (∑ i ∈ Finset.range n, (-q) ^ i) * (q + 1) = q ^ n + 1 := by
  have hg := geom_sum_mul (-q) n
  have hpow : (-q) ^ n = -(q ^ n) := hn.neg_pow q
  rw [hpow] at hg
  linear_combination -hg

private lemma odd_geom_sum_neg_of_odd_of_odd {q : ℕ} (hq : Odd q) {n : ℕ} (hn : Odd n) :
    Odd (∑ i ∈ Finset.range n, (-(q : ℤ)) ^ i) := by
  have h2q : (2 : ℤ) ∣ -(q : ℤ) - 1 := by
    obtain ⟨k, rfl⟩ := hq
    exact ⟨-(k : ℤ) - 1, by push_cast; ring⟩
  have hdiff : (2 : ℤ) ∣ (∑ i ∈ Finset.range n, (-(q : ℤ)) ^ i) - (n : ℤ) := by
    have hsum_one : (n : ℤ) = ∑ _i ∈ Finset.range n, (1 : ℤ) := by simp
    rw [hsum_one, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ ↦ ?_
    exact dvd_trans h2q (by simpa [one_pow] using sub_dvd_pow_sub_pow (-(q : ℤ)) 1 i)
  obtain ⟨t, ht⟩ := hdiff
  obtain ⟨k, rfl⟩ := hn
  refine ⟨t + k, ?_⟩
  push_cast at ht
  linarith

/-- **Modular equality for $m$-ovoids of elliptic quadrics**: if `Q` is an elliptic quadric form
of rank `r` over a finite field `F` of cardinality `q = Nat.card F` and `O` is an `m`-ovoid of `Q`,
then `ellipticModularPoly r q m ≡ 0 [ZMOD q + 1]`. -/
theorem ellipticQuadric_mOvoid_modular
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) :
    ellipticModularPoly r (Nat.card F) m ≡ 0 [ZMOD ((Nat.card F : ℤ) + 1)] := by
  set q : ℕ := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr2
  · obtain rfl : r = 0 := by omega
    obtain ⟨_, rfl⟩ := hO.eq_empty_and_zero_of_rank_zero hQ
    exact ellipticModularPoly_zero_modEq 0 q
  · have hm_le : m ≤ generatorPointCard q 1 := hO.le_generatorPointCard hQ
    have hgen1 : generatorPointCard q 1 = 1 := by
      rw [generatorPointCard_eq_sum_range hq]
      simp
    rw [hgen1] at hm_le
    rw [ellipticModularPoly_of_odd (by decide : Odd 1)]
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp [Int.ModEq]
  · by_cases hfull : O = projectiveQuadric Q
    · have hm : m = generatorPointCard q r :=
        (hO.eq_quadric_iff_generatorPointCard hQ).mp hfull
      rw [hm]
      exact ellipticModularPoly_generatorPointCard_modEq hq
    · have hex : ∃ P₀ ∈ projectiveQuadric Q, P₀ ∉ O := by
        by_contra hno
        push Not at hno
        exact hfull (Set.Subset.antisymm hO.1 hno)
      obtain ⟨P₀, hP₀Q, hP₀O⟩ := hex
      have hzero : indicatorWeight O P₀ = 0 := indicatorWeight_of_notMem hP₀O
      have heq := weightedNormSq_quotientWeight_indicator hQ (by omega) hO hP₀Q
      have hmod := weightedNormSq_quotientWeight_indicator_modEq hQ hr2 hO hP₀Q
      rw [hzero] at heq hmod
      rw [heq] at hmod
      have hpow_r : (q : ℤ) ^ r = (q : ℤ) * (q : ℤ) ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']
      by_cases hro : Odd r
      · simp only [hro, ↓reduceIte] at hmod
        have hdvd1 : 2 * ((q : ℤ) + 1) ∣
            ((q : ℤ) ^ 2 + 1) * (m : ℤ) ^ 2 - ((q : ℤ) ^ (r - 1) + 1) * (m : ℤ) := by
          have hsub := Int.modEq_iff_dvd.mp hmod.symm
          convert hsub using 1
          rw [hpow_r]
          ring
        obtain ⟨u, hu⟩ := even_int_sq_sub_self (m : ℤ)
        have hdvd2 : 2 * ((q : ℤ) + 1) ∣
            ((q : ℤ) + 1) * ((q : ℤ) - 1) * ((m : ℤ) ^ 2 - (m : ℤ)) := by
          rw [hu]
          exact ⟨((q : ℤ) - 1) * u, by ring⟩
        have hdvd3 : 2 * ((q : ℤ) + 1) ∣ ((q : ℤ) ^ (r - 1) - (q : ℤ) ^ 2) * (m : ℤ) :=
          dvd_mul_of_dvd_left (dvd_two_mul_add_one_pow_sub_sq (q : ℤ) hr2 hro) (m : ℤ)
        have hcomb : 2 * ((q : ℤ) + 1) ∣ 2 * ((m : ℤ) ^ 2 - (m : ℤ)) := by
          have hid : 2 * ((m : ℤ) ^ 2 - (m : ℤ)) =
              (((q : ℤ) ^ 2 + 1) * (m : ℤ) ^ 2 - ((q : ℤ) ^ (r - 1) + 1) * (m : ℤ)) -
                ((q : ℤ) + 1) * ((q : ℤ) - 1) * ((m : ℤ) ^ 2 - (m : ℤ)) +
                ((q : ℤ) ^ (r - 1) - (q : ℤ) ^ 2) * (m : ℤ) := by ring
          rw [hid]
          exact dvd_add (dvd_sub hdvd1 hdvd2) hdvd3
        have hdvd_fin : (q : ℤ) + 1 ∣ (m : ℤ) ^ 2 - (m : ℤ) :=
          Int.dvd_of_mul_dvd_mul_left (by norm_num : (2 : ℤ) ≠ 0) (by
            simpa [mul_assoc] using hcomb)
        rw [ellipticModularPoly_of_odd hro]
        exact Int.modEq_zero_iff_dvd.mpr hdvd_fin
      · have hre : Even r := Nat.not_odd_iff_even.mp hro
        simp only [hro, ↓reduceIte] at hmod
        have hdvd_main : 2 * ((q : ℤ) + 1) ∣
            2 * (m : ℤ) ^ 2 + ((q : ℤ) ^ r + (q : ℤ)) * (m : ℤ) := by
          have hsub : 2 * ((q : ℤ) + 1) ∣
              (0 + (0 + (m : ℤ) * ((q : ℤ) - 1)) ^ 2 -
                0 * ((q : ℤ) + 1) * ((q : ℤ) ^ r + 1) +
                (m : ℤ) * ((q : ℤ) ^ r + (q : ℤ))) -
              ((q : ℤ) ^ 2 + 1) * ((m : ℤ) - 0) ^ 2 :=
            Int.modEq_iff_dvd.mp hmod.symm
          have hid : 2 * (m : ℤ) ^ 2 + ((q : ℤ) ^ r + (q : ℤ)) * (m : ℤ) =
              ((0 + (0 + (m : ℤ) * ((q : ℤ) - 1)) ^ 2 -
                0 * ((q : ℤ) + 1) * ((q : ℤ) ^ r + 1) +
                (m : ℤ) * ((q : ℤ) ^ r + (q : ℤ))) -
                ((q : ℤ) ^ 2 + 1) * ((m : ℤ) - 0) ^ 2) +
                2 * ((q : ℤ) + 1) * (m : ℤ) ^ 2 := by ring
          rw [hid]
          exact dvd_add hsub ⟨(m : ℤ) ^ 2, by ring⟩
        have hr1_odd : Odd (r - 1) := by
          obtain ⟨k, hk⟩ := hre
          exact ⟨k - 1, by omega⟩
        let S : ℤ := ∑ i ∈ Finset.range (r - 1), (-(q : ℤ)) ^ i
        have hS : S * ((q : ℤ) + 1) = (q : ℤ) ^ (r - 1) + 1 :=
          geom_sum_neg_mul_add_one_of_odd (q : ℤ) hr1_odd
        have hq_fac : (q : ℤ) ^ r + (q : ℤ) = ((q : ℤ) * S) * ((q : ℤ) + 1) := by
          calc (q : ℤ) ^ r + (q : ℤ) = (q : ℤ) * ((q : ℤ) ^ (r - 1) + 1) := by
                rw [hpow_r]; ring
            _ = (q : ℤ) * (S * ((q : ℤ) + 1)) := by rw [← hS]
            _ = ((q : ℤ) * S) * ((q : ℤ) + 1) := by ring
        by_cases hqe : Even q
        · have h2q : (2 : ℤ) ∣ (q : ℤ) := by
            obtain ⟨c, hc⟩ := hqe
            exact ⟨(c : ℤ), by exact_mod_cast (by omega : q = 2 * c)⟩
          have hdvd_tail : 2 * ((q : ℤ) + 1) ∣ ((q : ℤ) ^ r + (q : ℤ)) * (m : ℤ) := by
            obtain ⟨t, ht⟩ := h2q
            rw [hq_fac, ht]
            exact ⟨t * S * (m : ℤ), by ring⟩
          have hdvd2 : 2 * ((q : ℤ) + 1) ∣ 2 * (m : ℤ) ^ 2 := by
            have h := dvd_sub hdvd_main hdvd_tail
            simpa using h
          have hdvd_fin : (q : ℤ) + 1 ∣ (m : ℤ) ^ 2 :=
            Int.dvd_of_mul_dvd_mul_left (by norm_num : (2 : ℤ) ≠ 0) (by
              simpa [mul_assoc] using hdvd2)
          rw [ellipticModularPoly_of_even_of_even hre hqe]
          exact Int.modEq_zero_iff_dvd.mpr hdvd_fin
        · have hqo : Odd q := Nat.not_even_iff_odd.mp hqe
          have hSodd : Odd S := odd_geom_sum_neg_of_odd_of_odd hqo hr1_odd
          have hqodd : Odd (q : ℤ) := by
            obtain ⟨c, hc⟩ := hqo
            exact ⟨(c : ℤ), by exact_mod_cast (by omega : q = 2 * c + 1)⟩
          obtain ⟨v, hv⟩ := hqodd.mul hSodd
          have hq_split : (q : ℤ) ^ r + (q : ℤ) =
              2 * ((q : ℤ) + 1) * v + ((q : ℤ) + 1) := by
            rw [hq_fac, hv]; ring
          rw [hq_split] at hdvd_main
          have hdvd_half : 2 * ((q : ℤ) + 1) ∣
              2 * (m : ℤ) ^ 2 + ((q : ℤ) + 1) * (m : ℤ) := by
            have h := dvd_sub hdvd_main (⟨v * (m : ℤ), by ring⟩ :
              2 * ((q : ℤ) + 1) ∣ (2 * ((q : ℤ) + 1) * v) * (m : ℤ))
            have hid : 2 * (m : ℤ) ^ 2 + ((q : ℤ) + 1) * (m : ℤ) =
                2 * (m : ℤ) ^ 2 + (2 * ((q : ℤ) + 1) * v + ((q : ℤ) + 1)) * (m : ℤ) -
                  (2 * ((q : ℤ) + 1) * v) * (m : ℤ) := by ring
            rwa [← hid] at h
          have h2div : 2 * (((q : ℤ) + 1) / 2) = (q : ℤ) + 1 := by
            obtain ⟨c, hc⟩ := hqo
            have hq_cast : (q : ℤ) = 2 * (c : ℤ) + 1 := by exact_mod_cast (by omega : q = 2 * c + 1)
            omega
          have hdvd_mul2 : 2 * ((q : ℤ) + 1) ∣
              2 * ((m : ℤ) ^ 2 + (((q : ℤ) + 1) / 2) * (m : ℤ)) := by
            have hid : 2 * ((m : ℤ) ^ 2 + (((q : ℤ) + 1) / 2) * (m : ℤ)) =
                2 * (m : ℤ) ^ 2 + (2 * (((q : ℤ) + 1) / 2)) * (m : ℤ) := by ring
            rw [hid, h2div]
            exact hdvd_half
          have hdvd_fin : (q : ℤ) + 1 ∣ (m : ℤ) ^ 2 + (((q : ℤ) + 1) / 2) * (m : ℤ) :=
            Int.dvd_of_mul_dvd_mul_left (by norm_num : (2 : ℤ) ≠ 0) (by
              simpa [mul_assoc] using hdvd_mul2)
          rw [ellipticModularPoly_of_even_of_odd hre hqo]
          exact Int.modEq_zero_iff_dvd.mpr hdvd_fin

end ModularEqualityProof

/-! ### 3. Admissible-$m$ count bounds -/

section AdmissibleCounts

/-- Every `m`-ovoid parameter `m` of a finite elliptic quadric `Q` of rank `r` belongs to the
closed admissible-parameter filter on `Finset.Icc (0 : ℤ) (generatorPointCard (Nat.card F) r)`. -/
theorem ellipticQuadric_mOvoid_mem_Icc_filter
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m) :
    (m : ℤ) ∈ (Finset.Icc (0 : ℤ) (generatorPointCard (Nat.card F) r)).filter
      (fun k ↦ ellipticModularPoly r (Nat.card F) k ≡ 0 [ZMOD ((Nat.card F : ℤ) + 1)]) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natCast_nonneg m, ?_⟩, ?_⟩
  · exact_mod_cast hO.le_generatorPointCard hQ
  · exact ellipticQuadric_mOvoid_modular hQ hO

/-- Every parameter `m` of a nontrivial `m`-ovoid (`O.Nonempty ∧ O ≠ projectiveQuadric Q`) of a
finite elliptic quadric `Q` of rank `r` belongs to the open-top admissible-parameter filter on
`Finset.Ico (1 : ℤ) (generatorPointCard (Nat.card F) r)`. -/
theorem ellipticQuadric_nontrivial_mOvoid_mem_Ico_filter
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q)
    {O : Set (ℙ F V)} {m : ℕ} (hO : IsMOvoid Q O m)
    (hnontriv : O.Nonempty ∧ O ≠ projectiveQuadric Q) :
    (m : ℤ) ∈ (Finset.Ico (1 : ℤ) (generatorPointCard (Nat.card F) r)).filter
      (fun k ↦ ellipticModularPoly r (Nat.card F) k ≡ 0 [ZMOD ((Nat.card F : ℤ) + 1)]) := by
  obtain ⟨hm_pos, hm_lt⟩ := (hO.nontrivial_iff hQ).mp hnontriv
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
  · exact_mod_cast hm_lt
  · exact ellipticQuadric_mOvoid_modular hQ hO

/-- The number of parameters `m : ℕ` for which a finite elliptic quadric `Q` of rank `r`
possesses an `m`-ovoid is at most `paperDisplayedAdmissibleCount (Nat.card F) r + 1`. -/
theorem card_admissible_m_of_ellipticQuadric
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) :
    {m : ℕ | ∃ O : Set (ℙ F V), IsMOvoid Q O m}.ncard ≤
      paperDisplayedAdmissibleCount (Nat.card F) r + 1 := by
  let S : Finset ℤ := (Finset.Icc (0 : ℤ) (generatorPointCard (Nat.card F) r)).filter
    (fun k ↦ ellipticModularPoly r (Nat.card F) k ≡ 0 [ZMOD ((Nat.card F : ℤ) + 1)])
  let M : Set ℕ := {m : ℕ | ∃ O : Set (ℙ F V), IsMOvoid Q O m}
  have himg_sub : (Int.ofNat '' M) ⊆ (S : Set ℤ) := by
    rintro z ⟨m, ⟨O, hO⟩, rfl⟩
    exact ellipticQuadric_mOvoid_mem_Icc_filter hQ hO
  have hinj : Function.Injective Int.ofNat := fun a b h ↦ Int.ofNat.inj h
  calc M.ncard = (Int.ofNat '' M).ncard := (Set.ncard_image_of_injective M hinj).symm
    _ ≤ (S : Set ℤ).ncard := Set.ncard_le_ncard himg_sub S.finite_toSet
    _ = S.card := Set.ncard_coe_finset S
    _ = paperDisplayedAdmissibleCount (Nat.card F) r + 1 :=
      card_Icc_ellipticModularPoly_modEq_zero Finite.one_lt_card

/-- The number of nontrivial `m`-ovoid parameters `m : ℕ` (with `O.Nonempty` and
`O ≠ projectiveQuadric Q`) for a finite elliptic quadric `Q` of rank `r` is at most
`paperDisplayedAdmissibleCount (Nat.card F) r - 1`. -/
theorem card_nontrivial_admissible_m_of_ellipticQuadric
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {r : ℕ} {Q : QuadraticForm F V} (hQ : IsEllipticQuadricForm r Q) :
    {m : ℕ | ∃ O : Set (ℙ F V), IsMOvoid Q O m ∧ O.Nonempty ∧ O ≠ projectiveQuadric Q}.ncard ≤
      paperDisplayedAdmissibleCount (Nat.card F) r - 1 := by
  let M : Set ℕ :=
    {m : ℕ | ∃ O : Set (ℙ F V), IsMOvoid Q O m ∧ O.Nonempty ∧ O ≠ projectiveQuadric Q}
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hM : M = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun m ⟨O, hO, hOne, _⟩ ↦ by
      obtain ⟨rfl, _⟩ := hO.eq_empty_and_zero_of_rank_zero hQ
      exact hOne.ne_empty rfl
    change M.ncard ≤ _
    rw [hM, Set.ncard_empty]
    exact Nat.zero_le _
  · let S : Finset ℤ := (Finset.Ico (1 : ℤ) (generatorPointCard (Nat.card F) r)).filter
      (fun k ↦ ellipticModularPoly r (Nat.card F) k ≡ 0 [ZMOD ((Nat.card F : ℤ) + 1)])
    have himg_sub : (Int.ofNat '' M) ⊆ (S : Set ℤ) := by
      rintro z ⟨m, ⟨O, hO, hnontriv⟩, rfl⟩
      exact ellipticQuadric_nontrivial_mOvoid_mem_Ico_filter hQ hO hnontriv
    have hinj : Function.Injective Int.ofNat := fun a b h ↦ Int.ofNat.inj h
    calc M.ncard = (Int.ofNat '' M).ncard := (Set.ncard_image_of_injective M hinj).symm
      _ ≤ (S : Set ℤ).ncard := Set.ncard_le_ncard himg_sub S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
      _ = paperDisplayedAdmissibleCount (Nat.card F) r - 1 :=
        card_Ico_one_ellipticModularPoly_modEq_zero Finite.one_lt_card hr

end AdmissibleCounts

/-! ### 4. Non-vacuity and application witnesses on $Q^-(5, 2)$ -/

section WitnessQMinus5

private lemma anisotropic_anisoBinaryForm_one_one_zmod_two :
    (anisoBinaryForm (1 : ZMod 2) 1).Anisotropic := by
  rintro ⟨x, y⟩ hxy
  rw [anisoBinaryForm_apply] at hxy
  fin_cases x <;> fin_cases y
  · rfl
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)

/-- The standard coordinate form `stdEllipticQuadricForm (K := ZMod 2) 2 1 1` is an elliptic
quadric form of rank `2` representing $Q^-(5, 2)$. -/
theorem isEllipticQuadricForm_qminus5_zmod_two :
    IsEllipticQuadricForm 2 (stdEllipticQuadricForm (K := ZMod 2) 2 1 1) :=
  isEllipticQuadricForm_stdEllipticQuadricForm 2 (by decide)
    anisotropic_anisoBinaryForm_one_one_zmod_two

/-- Non-existence of nontrivial `m`-ovoids on $Q^-(5, 2)$: any `m`-ovoid of
`stdEllipticQuadricForm (K := ZMod 2) 2 1 1` has `m = 0` (empty) or `m = 3` (all points), so no
nontrivial `m`-ovoid exists. -/
theorem no_nontrivial_mOvoid_qminus5_zmod_two
    {O : Set (ℙ (ZMod 2) (Fin 6 → ZMod 2))} {m : ℕ}
    (hO : IsMOvoid (stdEllipticQuadricForm (K := ZMod 2) 2 1 1) O m) :
    (m = 0 ∨ m = 3) ∧
      ¬ (O.Nonempty ∧ O ≠ projectiveQuadric (stdEllipticQuadricForm (K := ZMod 2) 2 1 1)) := by
  have hQ : IsEllipticQuadricForm 2 (stdEllipticQuadricForm (K := ZMod 2) 2 1 1) :=
    isEllipticQuadricForm_qminus5_zmod_two
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hm_le : m ≤ 3 := by
    have hle := hO.le_generatorPointCard hQ
    have hgen : generatorPointCard (Nat.card (ZMod 2)) 2 = 3 := by
      rw [hq, generatorPointCard_def]
      decide
    omega
  have hmod := ellipticQuadric_mOvoid_modular hQ hO
  rw [hq, ellipticModularPoly_of_even_of_even (by decide) (by decide)] at hmod
  have hdvd : (3 : ℤ) ∣ (m : ℤ) ^ 2 := by
    simpa using Int.modEq_zero_iff_dvd.mp hmod
  have hm03 : m = 0 ∨ m = 3 := by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hdvd (by decide)
    · exact absurd hdvd (by decide)
    · exact Or.inr rfl
  refine ⟨hm03, fun hnontriv ↦ ?_⟩
  have hnt := (hO.nontrivial_iff hQ).mp hnontriv
  have hgen : generatorPointCard (Nat.card (ZMod 2)) 2 = 3 := by
    rw [hq, generatorPointCard_def]
    decide
  rw [hgen] at hnt
  omega

/-- Concrete $Q^-(5, 2)$ witness verifying `IsEllipticQuadricForm`, `IsMOvoid`, the quotient-weight
norm identity, its congruence modulo `2 * (q + 1) = 6`, and the modular equality modulo `q + 1 = 3`
for both the empty `0`-ovoid and the full `3`-ovoid. -/
theorem qminus5_zmod_two_modular_witness :
    ∃ (P₀ : ℙ (ZMod 2) (Fin 6 → ZMod 2))
      (hP₀ : P₀ ∈ projectiveQuadric (stdEllipticQuadricForm (K := ZMod 2) 2 1 1)),
      IsEllipticQuadricForm 2 (stdEllipticQuadricForm (K := ZMod 2) 2 1 1) ∧
      IsMOvoid (stdEllipticQuadricForm (K := ZMod 2) 2 1 1) ∅ 0 ∧
      IsMOvoid (stdEllipticQuadricForm (K := ZMod 2) 2 1 1)
        (projectiveQuadric (stdEllipticQuadricForm (K := ZMod 2) 2 1 1)) 3 ∧
      weightedNormSq (quotientWeight hP₀ (indicatorWeight ∅)) = 0 ∧
      weightedNormSq (quotientWeight hP₀
        (indicatorWeight (projectiveQuadric (stdEllipticQuadricForm (K := ZMod 2) 2 1 1)))) =
        20 ∧
      weightedNormSq (quotientWeight hP₀
        (indicatorWeight (projectiveQuadric (stdEllipticQuadricForm (K := ZMod 2) 2 1 1)))) ≡
        ((Nat.card (ZMod 2) : ℤ) ^ 2 + 1) * ((3 : ℤ) - 1) ^ 2
          [ZMOD 2 * ((Nat.card (ZMod 2) : ℤ) + 1)] ∧
      ellipticModularPoly 2 (Nat.card (ZMod 2)) 3 ≡ 0 [ZMOD ((Nat.card (ZMod 2) : ℤ) + 1)] := by
  let Q := stdEllipticQuadricForm (K := ZMod 2) 2 1 1
  have hQ : IsEllipticQuadricForm 2 Q := isEllipticQuadricForm_qminus5_zmod_two
  let P₀ : ℙ (ZMod 2) (Fin 6 → ZMod 2) :=
    mk (ZMod 2) ![1, 0, 0, 0, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))
  have hP₀Q : P₀ ∈ projectiveQuadric Q := by
    rw [mk_mem_projectiveQuadric_iff, stdEllipticQuadricForm_apply]
    decide
  have hO₀ : IsMOvoid Q ∅ 0 := isMOvoid_empty Q
  have hq : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hgen : generatorPointCard (Nat.card (ZMod 2)) 2 = 3 := by
    rw [hq, generatorPointCard_def]
    decide
  have hO₃ : IsMOvoid Q (projectiveQuadric Q) 3 := by
    have h := isMOvoid_projectiveQuadric hQ
    rwa [hgen] at h
  have hnorm0 : weightedNormSq (quotientWeight hP₀Q (indicatorWeight ∅)) = 0 := by
    have h := weightedNormSq_quotientWeight_indicator hQ (by omega) hO₀ hP₀Q
    rw [indicatorWeight_of_notMem (Set.notMem_empty P₀)] at h
    simpa using h
  have hnorm3 :
      weightedNormSq (quotientWeight hP₀Q (indicatorWeight (projectiveQuadric Q))) = 20 := by
    have h := weightedNormSq_quotientWeight_indicator hQ (by omega) hO₃ hP₀Q
    rw [indicatorWeight_of_mem hP₀Q, hq] at h
    norm_num at h
    exact h
  have hmod3 :
      weightedNormSq (quotientWeight hP₀Q (indicatorWeight (projectiveQuadric Q))) ≡
        ((Nat.card (ZMod 2) : ℤ) ^ 2 + 1) * ((3 : ℤ) - 1) ^ 2
          [ZMOD 2 * ((Nat.card (ZMod 2) : ℤ) + 1)] := by
    have h := weightedNormSq_quotientWeight_indicator_modEq hQ (le_refl 2) hO₃ hP₀Q
    simp only [show ¬ Odd 2 by decide, ↓reduceIte, indicatorWeight_of_mem hP₀Q] at h
    exact h
  have hth3 : ellipticModularPoly 2 (Nat.card (ZMod 2)) 3 ≡
      0 [ZMOD ((Nat.card (ZMod 2) : ℤ) + 1)] :=
    ellipticQuadric_mOvoid_modular hQ hO₃
  exact ⟨P₀, hP₀Q, hQ, hO₀, hO₃, hnorm0, hnorm3, hmod3, hth3⟩

end WitnessQMinus5

end Papers.arxiv_2111_07350
