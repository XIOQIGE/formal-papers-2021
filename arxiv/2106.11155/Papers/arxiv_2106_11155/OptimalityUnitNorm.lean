module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daebeom Choi and Seewoo Lee,
   "Non-archimedean Sendov's Conjecture", arXiv:2106.11155 (v2),
   https://arxiv.org/abs/2106.11155 (DOI: 10.1134/S2070046622010058). Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11155.NonArchimedeanSendov

/-!
# Optimality Criterion in the Unit-Norm Degree Case

This module formalizes the residue-field non-divisibility criterion characterizing attainment of
the optimal non-archimedean Sendov bound when `‖(f.natDegree : K)‖ = 1`, together with concrete
`p`-adic optimal and non-optimal quadratic witnesses over `PadicAlgCl p`, in Lean with standard
axioms:

1. **Valuation-subring polynomial lift and residue-field reduction
   (`Papers.arxiv_2106_11155.Polynomial.liftToValuationSubring`,
   `Papers.arxiv_2106_11155.Polynomial.residuePoly`,
   `Papers.arxiv_2106_11155.Polynomial.isRoot_residuePoly_iff_exists_isRoot`)**:
   congruence in the residue field of `(NormedField.valuation (K := K)).valuationSubring` via
   `‖(x : K) - (y : K)‖ < 1`, canonical lifting of `g : K[X]` with integral coefficients to the
   valuation subring, compatibility with formal differentiation, preservation of monicity and
   degree under reduction modulo the maximal ideal, and exact equality between the root set of the
   reduced polynomial and the reduced root set of `g` whenever `‖g.leadingCoeff‖ = 1` over an
   algebraically closed ultrametric normed field.
2. **Unit-norm optimality criterion
   (`Papers.arxiv_2106_11155.Polynomial.dvd_pow_natDegree_iff_forall_isRoot`,
   `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_map_subtype_iff_not_dvd`,
   `Polynomial.achievesNonarchSendovBound_iff_not_dvd_residuePoly_derivative_pow`,
   `Polynomial.achievesNonarchSendovBound_iff_not_dvd_derivative_residuePoly_pow`)**:
   equivalence between `P ∣ Q ^ P.natDegree` and root inclusion `∀ r, P.IsRoot r → Q.IsRoot r` for
   nonzero split polynomials over any field, and the necessary and sufficient condition that a
   monic polynomial `f : K[X]` of degree `n ≥ 2` with unit-disk roots and `‖(n : K)‖ = 1` achieves
   `f.AchievesNonarchSendovBound` (`f.sendovRadius = 1`) if and only if the reduced polynomial
   `f.residuePoly _` does not divide `(f.derivative.residuePoly _) ^ n` (proven without assuming
   characteristic zero).
3. **Sub-optimal and optimal quadratic witnesses over `PadicAlgCl p`
   (`Papers.arxiv_2106_11155.Polynomial.example3Poly`,
   `Papers.arxiv_2106_11155.Polynomial.residuePoly_dvd_derivative_sq_example3Poly`,
   `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example3Poly`,
   `Papers.arxiv_2106_11155.Polynomial.not_achievesNonarchSendovBound_example3Poly`,
   `Papers.arxiv_2106_11155.Polynomial.not_hasUnitDiskRoots_example3Poly_two`,
   `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_X_sq_sub_one_padicAlgCl`)**:
   for any odd prime `p`, the quadratic `X ^ 2 + X + C ((1 - p ^ 2) / 4)` over `PadicAlgCl p` has
   unit-disk roots `(-1 ± p) / 2` and critical point `-1 / 2`, satisfies residue divisibility
   `(f')^2 ≡ 4 f (mod 𝔪_K)`, and has strict sub-optimal Sendov radius `p⁻¹ < 1` (while for `p = 2`,
   its constant coefficient has `2`-adic norm `4 > 1` and its roots leave the closed unit disk);
   conversely, `X ^ 2 - 1` satisfies residue non-divisibility and achieves the optimal Sendov
   radius `1`.

## Main declarations

* `Papers.arxiv_2106_11155.Polynomial.residue_eq_residue_iff_norm_sub_lt_one`,
  `Papers.arxiv_2106_11155.Polynomial.liftToValuationSubring`,
  `Papers.arxiv_2106_11155.Polynomial.liftToValuationSubring_def`,
  `Papers.arxiv_2106_11155.Polynomial.coeff_liftToValuationSubring`,
  `Papers.arxiv_2106_11155.Polynomial.map_subtype_liftToValuationSubring`,
  `Papers.arxiv_2106_11155.Polynomial.forall_coeff_derivative_mem_valuationSubring`,
  `Papers.arxiv_2106_11155.Polynomial.liftToValuationSubring_derivative`.
* `Papers.arxiv_2106_11155.Polynomial.residuePoly`,
  `Papers.arxiv_2106_11155.Polynomial.residuePoly_def`,
  `Papers.arxiv_2106_11155.Polynomial.coeff_residuePoly`,
  `Papers.arxiv_2106_11155.Polynomial.residuePoly_derivative`,
  `Papers.arxiv_2106_11155.Polynomial.monic_residuePoly`,
  `Papers.arxiv_2106_11155.Polynomial.natDegree_residuePoly_of_monic`,
  `Papers.arxiv_2106_11155.Polynomial.norm_le_one_of_isRoot_of_norm_leadingCoeff_eq_one`,
  `Papers.arxiv_2106_11155.Polynomial.mem_valuationSubring_of_isRoot_of_norm_leadingCoeff_eq_one`,
  `Papers.arxiv_2106_11155.Polynomial.isRoot_residuePoly_iff_exists_isRoot`.
* `Papers.arxiv_2106_11155.Polynomial.dvd_pow_natDegree_iff_forall_isRoot`,
  `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_map_subtype_iff_not_dvd`,
  `Polynomial.achievesNonarchSendovBound_iff_not_dvd_residuePoly_derivative_pow`,
  `Polynomial.achievesNonarchSendovBound_iff_not_dvd_derivative_residuePoly_pow`.
* `Papers.arxiv_2106_11155.Polynomial.norm_two_padicAlgCl_eq_one`,
  `Papers.arxiv_2106_11155.Polynomial.norm_four_padicAlgCl_eq_one`,
  `Papers.arxiv_2106_11155.Polynomial.example3Poly`,
  `Papers.arxiv_2106_11155.Polynomial.example3Poly_def`,
  `Papers.arxiv_2106_11155.Polynomial.example3Poly_eq_mul`,
  `Papers.arxiv_2106_11155.Polynomial.monic_example3Poly`,
  `Papers.arxiv_2106_11155.Polynomial.natDegree_example3Poly`,
  `Papers.arxiv_2106_11155.Polynomial.hasUnitDiskRoots_example3Poly`,
  `Papers.arxiv_2106_11155.Polynomial.not_hasUnitDiskRoots_example3Poly_two`,
  `Papers.arxiv_2106_11155.Polynomial.derivative_example3Poly`,
  `Papers.arxiv_2106_11155.Polynomial.residuePoly_dvd_derivative_sq_example3Poly`,
  `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example3Poly`,
  `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example3Poly_lt_one`,
  `Papers.arxiv_2106_11155.Polynomial.not_achievesNonarchSendovBound_example3Poly`.
* `Papers.arxiv_2106_11155.Polynomial.hasUnitDiskRoots_X_sq_sub_one`,
  `Papers.arxiv_2106_11155.Polynomial.monic_X_sq_sub_one_padicAlgCl`,
  `Papers.arxiv_2106_11155.Polynomial.not_residuePoly_dvd_derivative_sq_X_sq_sub_one_padicAlgCl`,
  `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_X_sq_sub_one_padicAlgCl`,
  `Papers.arxiv_2106_11155.Polynomial.sendovRadius_X_sq_sub_one_padicAlgCl`.

## Paper correspondence

* `main.tex` (`arXiv:2106.11155v2`):
  - Section 3, residue-field reduction setup and root-reduction identity (lines 239–241, 247–248):
    `Papers.arxiv_2106_11155.Polynomial.residue_eq_residue_iff_norm_sub_lt_one`,
    `Papers.arxiv_2106_11155.Polynomial.liftToValuationSubring`,
    `Papers.arxiv_2106_11155.Polynomial.residuePoly`,
    `Papers.arxiv_2106_11155.Polynomial.norm_le_one_of_isRoot_of_norm_leadingCoeff_eq_one`,
    `Papers.arxiv_2106_11155.Polynomial.mem_valuationSubring_of_isRoot_of_norm_leadingCoeff_eq_one`,
    `Papers.arxiv_2106_11155.Polynomial.isRoot_residuePoly_iff_exists_isRoot`.
  - Section 3, Theorem 3 (lines 242–249):
    `Papers.arxiv_2106_11155.Polynomial.dvd_pow_natDegree_iff_forall_isRoot`,
    `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_map_subtype_iff_not_dvd`,
    `Polynomial.achievesNonarchSendovBound_iff_not_dvd_residuePoly_derivative_pow`,
    `Polynomial.achievesNonarchSendovBound_iff_not_dvd_derivative_residuePoly_pow`.
  - Section 3, Example 3 and optimal unit-norm benchmark (lines 252–257):
    `Papers.arxiv_2106_11155.Polynomial.norm_two_padicAlgCl_eq_one`,
    `Papers.arxiv_2106_11155.Polynomial.norm_four_padicAlgCl_eq_one`,
    `Papers.arxiv_2106_11155.Polynomial.example3Poly`,
    `Papers.arxiv_2106_11155.Polynomial.example3Poly_eq_mul`,
    `Papers.arxiv_2106_11155.Polynomial.not_hasUnitDiskRoots_example3Poly_two`,
    `Papers.arxiv_2106_11155.Polynomial.residuePoly_dvd_derivative_sq_example3Poly`,
    `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example3Poly`,
    `Papers.arxiv_2106_11155.Polynomial.sendovRadius_example3Poly_lt_one`,
    `Papers.arxiv_2106_11155.Polynomial.not_achievesNonarchSendovBound_example3Poly`,
    `Papers.arxiv_2106_11155.Polynomial.not_residuePoly_dvd_derivative_sq_X_sq_sub_one_padicAlgCl`,
    `Papers.arxiv_2106_11155.Polynomial.achievesNonarchSendovBound_X_sq_sub_one_padicAlgCl`,
    `Papers.arxiv_2106_11155.Polynomial.sendovRadius_X_sq_sub_one_padicAlgCl`.

## Boundary notes

* In Example 3 (`main.tex`, lines 252–256), the polynomial `f(z) = z^2 + z + (1 - p^2) / 4` over
  `K = \overline{\mathbb{Q}_p}` stands under Theorem 3's assumption `|n|_p = |2|_p = 1` and
  Section 3's unit-disk hypothesis, forcing `p ≠ 2` (for `p = 2`, `|(1 - 4) / 4|_2 = 4 > 1` and
  `|2|_2 = 1 / 2 < 1`, verified in
  `Papers.arxiv_2106_11155.Polynomial.not_hasUnitDiskRoots_example3Poly_two`). All Example 3
  statements requiring valuation-subring membership carry `(hp2 : p ≠ 2)` explicitly.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_11155

open _root_.Polynomial

namespace Polynomial

/-! ### 1. Valuation-Subring Lift and Residue-Field Reduction -/

section ResidueReduction

section Ultrametric

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private lemma mem_valuationSubring_normedField_iff (x : K) :
    x ∈ (NormedField.valuation (K := K)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnNorm, NNReal.coe_one]

private lemma residue_eq_zero_iff_norm_lt_one
    (x : (NormedField.valuation (K := K)).valuationSubring) :
    IsLocalRing.residue _ x = 0 ↔ ‖(x : K)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff,
    NormedField.valuation_apply, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]

/-- Two elements `x, y` of `(NormedField.valuation (K := K)).valuationSubring` have equal images in
the residue field if and only if `‖(x : K) - (y : K)‖ < 1`. -/
theorem residue_eq_residue_iff_norm_sub_lt_one
    (x y : (NormedField.valuation (K := K)).valuationSubring) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ ‖(x : K) - (y : K)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_norm_lt_one]
  rfl

/-- Lift a polynomial `g : K[X]` whose coefficients belong to
`(NormedField.valuation (K := K)).valuationSubring` to a polynomial over that valuation subring. -/
@[expose] noncomputable def liftToValuationSubring (g : K[X])
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring) :
    (NormedField.valuation (K := K)).valuationSubring[X] :=
  ∑ i ∈ g.support, monomial i ⟨g.coeff i, hg i⟩

/-- Definitional unfolding equation for
`Papers.arxiv_2106_11155.Polynomial.liftToValuationSubring`. -/
theorem liftToValuationSubring_def (g : K[X])
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring) :
    liftToValuationSubring g hg = ∑ i ∈ g.support, monomial i ⟨g.coeff i, hg i⟩ :=
  rfl

private lemma coeff_liftToValuationSubring_eq_mk (g : K[X])
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring) (i : ℕ) :
    (liftToValuationSubring g hg).coeff i = ⟨g.coeff i, hg i⟩ := by
  rw [liftToValuationSubring_def, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · ext
    exact (notMem_support_iff.mp hi).symm

/-- Each coerced coefficient of `liftToValuationSubring g hg` recovers `g.coeff i`. -/
@[simp, grind =]
theorem coeff_liftToValuationSubring (g : K[X])
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring) (i : ℕ) :
    ((liftToValuationSubring g hg).coeff i : K) = g.coeff i := by
  rw [coeff_liftToValuationSubring_eq_mk]

/-- Mapping `liftToValuationSubring g hg` along the valuation-subring inclusion recovers `g`. -/
@[simp, grind =]
theorem map_subtype_liftToValuationSubring (g : K[X])
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring) :
    (liftToValuationSubring g hg).map (NormedField.valuation (K := K)).valuationSubring.subtype =
      g := by
  ext i
  rw [coeff_map]
  exact coeff_liftToValuationSubring g hg i

private lemma natDegree_liftToValuationSubring (g : K[X])
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring) :
    (liftToValuationSubring g hg).natDegree = g.natDegree := by
  have hinj : Function.Injective (NormedField.valuation (K := K)).valuationSubring.subtype :=
    Subtype.coe_injective
  simpa [map_subtype_liftToValuationSubring] using
    (natDegree_map_eq_of_injective hinj (liftToValuationSubring g hg)).symm

private lemma monic_liftToValuationSubring {g : K[X]}
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring)
    (hmonic : g.Monic) :
    (liftToValuationSubring g hg).Monic := by
  rw [Monic.def, leadingCoeff, natDegree_liftToValuationSubring,
    coeff_liftToValuationSubring_eq_mk]
  ext
  exact hmonic.coeff_natDegree

/-- If all coefficients of `g : K[X]` belong to `(NormedField.valuation (K := K)).valuationSubring`,
then so do all coefficients of `g.derivative`. -/
theorem forall_coeff_derivative_mem_valuationSubring {g : K[X]}
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring) :
    ∀ i : ℕ, g.derivative.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring := by
  intro i
  rw [coeff_derivative]
  exact mul_mem (hg (i + 1)) (add_mem (natCast_mem _ i) (one_mem _))

/-- Lifting to the valuation subring commutes with formal polynomial differentiation. -/
@[simp]
theorem liftToValuationSubring_derivative (g : K[X])
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring) :
    liftToValuationSubring g.derivative (forall_coeff_derivative_mem_valuationSubring hg) =
      (liftToValuationSubring g hg).derivative := by
  apply _root_.Polynomial.map_injective (NormedField.valuation (K := K)).valuationSubring.subtype
    Subtype.coe_injective
  rw [map_subtype_liftToValuationSubring, ← derivative_map, map_subtype_liftToValuationSubring]

/-- Reduction of `g : K[X]` with coefficients in `(NormedField.valuation (K := K)).valuationSubring`
to a polynomial over the residue field of that valuation subring. -/
@[expose] noncomputable def residuePoly (g : K[X])
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring) :
    (IsLocalRing.ResidueField (NormedField.valuation (K := K)).valuationSubring)[X] :=
  (liftToValuationSubring g hg).map
    (IsLocalRing.residue (NormedField.valuation (K := K)).valuationSubring)

/-- Definitional unfolding equation for `Papers.arxiv_2106_11155.Polynomial.residuePoly`. -/
theorem residuePoly_def (g : K[X])
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring) :
    residuePoly g hg =
      (liftToValuationSubring g hg).map
        (IsLocalRing.residue (NormedField.valuation (K := K)).valuationSubring) :=
  rfl

/-- The `i`-th coefficient of `residuePoly g hg` is the residue of `⟨g.coeff i, hg i⟩`. -/
@[simp, grind =]
theorem coeff_residuePoly (g : K[X])
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring) (i : ℕ) :
    (residuePoly g hg).coeff i =
      IsLocalRing.residue (NormedField.valuation (K := K)).valuationSubring
        ⟨g.coeff i, hg i⟩ := by
  rw [residuePoly_def, coeff_map, coeff_liftToValuationSubring_eq_mk]

/-- Residue-field polynomial reduction commutes with formal differentiation. -/
@[simp, grind =]
theorem residuePoly_derivative (g : K[X])
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring) :
    residuePoly g.derivative (forall_coeff_derivative_mem_valuationSubring hg) =
      (residuePoly g hg).derivative := by
  rw [residuePoly_def, residuePoly_def, liftToValuationSubring_derivative, derivative_map]

/-- If `g : K[X]` is monic with valuation-subring coefficients, then `residuePoly g hg` is monic. -/
theorem monic_residuePoly {g : K[X]}
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring)
    (hmonic : g.Monic) :
    (residuePoly g hg).Monic :=
  (monic_liftToValuationSubring hg hmonic).map _

/-- If `g : K[X]` is monic with valuation-subring coefficients, then `residuePoly g hg` has the
same `natDegree` as `g`. -/
theorem natDegree_residuePoly_of_monic {g : K[X]}
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring)
    (hmonic : g.Monic) :
    (residuePoly g hg).natDegree = g.natDegree := by
  rw [residuePoly_def, (monic_liftToValuationSubring hg hmonic).natDegree_map,
    natDegree_liftToValuationSubring]

end Ultrametric

section AlgClosedReduction

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]

/-- Over an algebraically closed ultrametric normed field `K`, if all coefficients of `g : K[X]`
belong to `(NormedField.valuation (K := K)).valuationSubring` and `‖g.leadingCoeff‖ = 1`, then
every root `z : K` of `g` satisfies `‖z‖ ≤ 1`. -/
theorem norm_le_one_of_isRoot_of_norm_leadingCoeff_eq_one {g : K[X]}
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring)
    (hlc : ‖g.leadingCoeff‖ = 1) {z : K} (hz : g.IsRoot z) :
    ‖z‖ ≤ 1 := by
  have hlc_ne : g.leadingCoeff ≠ 0 := fun h0 ↦ by simp [h0] at hlc
  have hg_ne : g ≠ 0 := leadingCoeff_ne_zero.mp hlc_ne
  let h : K[X] := C g.leadingCoeff⁻¹ * g
  have hh_monic : h.Monic := by
    simpa [h, mul_comm] using monic_mul_leadingCoeff_inv hg_ne
  have hh_roots : h.HasUnitDiskRoots := by
    refine (Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one hh_monic).mpr fun i _ ↦ ?_
    rw [show h = C g.leadingCoeff⁻¹ * g from rfl, coeff_C_mul, norm_mul, norm_inv, hlc, inv_one,
      one_mul]
    exact (mem_valuationSubring_normedField_iff (g.coeff i)).mp (hg i)
  have hg_roots : g.HasUnitDiskRoots :=
    (hasUnitDiskRoots_C_mul (inv_ne_zero hlc_ne) g).mp hh_roots
  exact (hasUnitDiskRoots_def g).mp hg_roots z hz

/-- Over an algebraically closed ultrametric normed field `K`, if all coefficients of `g : K[X]`
belong to `(NormedField.valuation (K := K)).valuationSubring` and `‖g.leadingCoeff‖ = 1`, then
every root `z : K` of `g` belongs to `(NormedField.valuation (K := K)).valuationSubring`. -/
theorem mem_valuationSubring_of_isRoot_of_norm_leadingCoeff_eq_one {g : K[X]}
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring)
    (hlc : ‖g.leadingCoeff‖ = 1) {z : K} (hz : g.IsRoot z) :
    z ∈ (NormedField.valuation (K := K)).valuationSubring :=
  (mem_valuationSubring_normedField_iff z).mpr
    (norm_le_one_of_isRoot_of_norm_leadingCoeff_eq_one hg hlc hz)

private lemma residuePoly_eq_C_mul_multiset_prod {g : K[X]}
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring)
    (hlc : ‖g.leadingCoeff‖ = 1) :
    have hg_ne : g ≠ 0 := leadingCoeff_ne_zero.mp (fun h0 ↦ by simp [h0] at hlc)
    residuePoly g hg =
      C (IsLocalRing.residue _ ⟨g.leadingCoeff, hg g.natDegree⟩) *
        (g.roots.attach.map fun α ↦
          X - C (IsLocalRing.residue _
            ⟨α.1, mem_valuationSubring_of_isRoot_of_norm_leadingCoeff_eq_one hg hlc
              ((mem_roots hg_ne).mp α.2)⟩)).prod := by
  intro hg_ne
  let O_K := (NormedField.valuation (K := K)).valuationSubring
  have hmem : ∀ α ∈ g.roots, α ∈ O_K := fun α hα ↦
    mem_valuationSubring_of_isRoot_of_norm_leadingCoeff_eq_one hg hlc ((mem_roots hg_ne).mp hα)
  have hlift_eq : liftToValuationSubring g hg =
      C ⟨g.leadingCoeff, hg g.natDegree⟩ *
        (g.roots.attach.map fun α ↦ X - C ⟨α.1, hmem α.1 α.2⟩).prod := by
    apply _root_.Polynomial.map_injective O_K.subtype Subtype.coe_injective
    rw [map_subtype_liftToValuationSubring, _root_.Polynomial.map_mul, map_C,
      _root_.Polynomial.map_multiset_prod, Multiset.map_map]
    conv_lhs => rw [(IsAlgClosed.splits g).eq_prod_roots]
    congr 1
    have hmap :
        (g.roots.attach.map
            (_root_.Polynomial.map O_K.subtype ∘ fun α ↦ X - C ⟨α.1, hmem α.1 α.2⟩)) =
          g.roots.map (fun α ↦ X - C α) := by
      conv_rhs => rw [← Multiset.attach_map_val g.roots, Multiset.map_map]
      refine Multiset.map_congr rfl fun α _ ↦ ?_
      simp [Function.comp_apply]
    rw [hmap]
  rw [residuePoly_def, hlift_eq, _root_.Polynomial.map_mul, map_C,
    _root_.Polynomial.map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun α _ ↦ ?_
  simp [Function.comp_apply]

private lemma splits_multiset_prod_X_sub_C {F : Type*} [CommRing F] (s : Multiset F) :
    (s.map fun r ↦ X - C r).prod.Splits := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero]
    exact Splits.one
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact Splits.mul (Splits.X_sub_C a) ih

private lemma splits_residuePoly_of_norm_leadingCoeff_eq_one {g : K[X]}
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring)
    (hlc : ‖g.leadingCoeff‖ = 1) :
    (residuePoly g hg).Splits := by
  have hg_ne : g ≠ 0 := leadingCoeff_ne_zero.mp (fun h0 ↦ by simp [h0] at hlc)
  rw [residuePoly_eq_C_mul_multiset_prod hg hlc]
  refine Splits.mul (Splits.C _) ?_
  let rMap : {x // x ∈ g.roots} →
      IsLocalRing.ResidueField (NormedField.valuation (K := K)).valuationSubring :=
    fun α ↦ IsLocalRing.residue _
      ⟨α.1, mem_valuationSubring_of_isRoot_of_norm_leadingCoeff_eq_one hg hlc
        ((mem_roots hg_ne).mp α.2)⟩
  have hmap_eq :
      (g.roots.attach.map fun α ↦ X - C (rMap α)) =
        (g.roots.attach.map rMap).map (fun r ↦ X - C r) := by
    rw [Multiset.map_map]
    rfl
  change (g.roots.attach.map fun α ↦ X - C (rMap α)).prod.Splits
  rw [hmap_eq]
  exact splits_multiset_prod_X_sub_C _

/-- **Root-reduction lemma**: over an algebraically closed ultrametric normed field `K`, for any
polynomial `g : K[X]` whose coefficients lie in `(NormedField.valuation (K := K)).valuationSubring`
with `‖g.leadingCoeff‖ = 1`, an element `r` of the residue field is a root of `residuePoly g hg`
if and only if `r` is the residue of some root `z : K` of `g`. -/
theorem isRoot_residuePoly_iff_exists_isRoot {g : K[X]}
    (hg : ∀ i : ℕ, g.coeff i ∈ (NormedField.valuation (K := K)).valuationSubring)
    (hlc : ‖g.leadingCoeff‖ = 1)
    (r : IsLocalRing.ResidueField (NormedField.valuation (K := K)).valuationSubring) :
    (residuePoly g hg).IsRoot r ↔
      ∃ z : K, g.IsRoot z ∧
        ∃ hz : z ∈ (NormedField.valuation (K := K)).valuationSubring,
          IsLocalRing.residue _ ⟨z, hz⟩ = r := by
  have hg_ne : g ≠ 0 := leadingCoeff_ne_zero.mp (fun h0 ↦ by simp [h0] at hlc)
  have hlc_res_ne :
      IsLocalRing.residue (NormedField.valuation (K := K)).valuationSubring
        ⟨g.leadingCoeff, hg g.natDegree⟩ ≠ 0 := by
    rw [ne_eq, residue_eq_zero_iff_norm_lt_one, hlc]
    exact lt_irrefl 1
  rw [IsRoot.def, residuePoly_eq_C_mul_multiset_prod hg hlc, eval_mul, eval_C,
    mul_eq_zero_iff_left hlc_res_ne, eval_multiset_prod, Multiset.map_map,
    Multiset.prod_eq_zero_iff, Multiset.mem_map]
  constructor
  · rintro ⟨⟨z, hz_mem_roots⟩, -, hzero⟩
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero] at hzero
    have hz_root : g.IsRoot z := (mem_roots hg_ne).mp hz_mem_roots
    exact ⟨z, hz_root,
      mem_valuationSubring_of_isRoot_of_norm_leadingCoeff_eq_one hg hlc hz_root, hzero.symm⟩
  · rintro ⟨z, hz_root, hz_mem, hres⟩
    have hz_roots : z ∈ g.roots := (mem_roots hg_ne).mpr hz_root
    refine ⟨⟨z, hz_roots⟩, Multiset.mem_attach _ _, ?_⟩
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero]
    exact hres.symm

end AlgClosedReduction

end ResidueReduction

/-! ### 2. Unit-Norm Optimality Criterion -/

section OptimalityUnitNorm

private lemma multiset_prod_X_sub_C_dvd_pow {F : Type*} [CommRing F] (s : Multiset F) (Q : F[X])
    (hs : ∀ r ∈ s, X - C r ∣ Q) :
    (s.map fun r ↦ X - C r).prod ∣ Q ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (hs a (Multiset.mem_cons_self a t))
      (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))

/-- Over any field `F`, a nonzero split polynomial `P : F[X]` divides `Q ^ P.natDegree` if and
only if every root of `P` in `F` is a root of `Q`. -/
theorem dvd_pow_natDegree_iff_forall_isRoot {F : Type*} [Field F] {P Q : F[X]}
    (hP : P ≠ 0) (hsplit : P.Splits) :
    P ∣ Q ^ P.natDegree ↔ ∀ r : F, P.IsRoot r → Q.IsRoot r := by
  constructor
  · intro hdvd r hr
    obtain ⟨R, hR⟩ := hdvd
    rcases eq_or_ne P.natDegree 0 with hdeg0 | hdeg_ne
    · have hP_eq : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : P.coeff 0 ≠ 0 := fun hc ↦ hP (by rw [hP_eq, hc, map_zero])
      rw [IsRoot.def, hP_eq, eval_C] at hr
      exact False.elim (hc0 hr)
    · have hev : (Q.eval r) ^ P.natDegree = 0 := by
        rw [← eval_pow, hR, eval_mul, hr.eq_zero, zero_mul]
      exact (pow_eq_zero_iff hdeg_ne).mp hev
  · intro hroots
    have hlc_ne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    have hcard : P.roots.card = P.natDegree := hsplit.natDegree_eq_card_roots.symm
    have hprod_dvd : (P.roots.map fun r ↦ X - C r).prod ∣ Q ^ P.natDegree := by
      rw [← hcard]
      exact multiset_prod_X_sub_C_dvd_pow P.roots Q fun r hr ↦
        dvd_iff_isRoot.mpr (hroots r ((mem_roots hP).mp hr))
    obtain ⟨R, hR⟩ := hprod_dvd
    refine ⟨C P.leadingCoeff⁻¹ * R, ?_⟩
    rw [hR]
    calc
      (P.roots.map fun r ↦ X - C r).prod * R =
          C (P.leadingCoeff * P.leadingCoeff⁻¹) *
            ((P.roots.map fun r ↦ X - C r).prod * R) := by
        rw [mul_inv_cancel₀ hlc_ne, map_one, one_mul]
      _ = C P.leadingCoeff * (P.roots.map fun r ↦ X - C r).prod *
            (C P.leadingCoeff⁻¹ * R) := by
        rw [map_mul]
        ring
      _ = P * (C P.leadingCoeff⁻¹ * R) := by
        congr 1
        exact hsplit.eq_prod_roots.symm

private lemma natDegree_derivative_of_cast_ne_zero {K : Type*} [Field K] {f : K[X]}
    (hf : 2 ≤ f.natDegree) (hn0 : (f.natDegree : K) ≠ 0) :
    f.derivative.natDegree = f.natDegree - 1 ∧
      f.derivative.leadingCoeff = f.leadingCoeff * (f.natDegree : K) := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  have hd_coeff : f.derivative.coeff (f.natDegree - 1) = f.leadingCoeff * (f.natDegree : K) := by
    rw [coeff_derivative, show f.natDegree - 1 + 1 = f.natDegree by omega, coeff_natDegree]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ f.natDegree), Nat.cast_one, sub_add_cancel]
  have hd_coeff_ne : f.derivative.coeff (f.natDegree - 1) ≠ 0 :=
    hd_coeff ▸ mul_ne_zero hlc_ne hn0
  have hd_deg : f.derivative.natDegree = f.natDegree - 1 :=
    le_antisymm f.natDegree_derivative_le (le_natDegree_of_ne_zero hd_coeff_ne)
  exact ⟨hd_deg, by rw [leadingCoeff, hd_deg, hd_coeff]⟩

section AlgClosedUltra

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]

private lemma sendovRadius_eq_one_iff_exists_forall_one_le {f : K[X]} (hf : 2 ≤ f.natDegree)
    (hroots : f.HasUnitDiskRoots) (hn : ‖(f.natDegree : K)‖ = 1) :
    f.sendovRadius = 1 ↔
      ∃ z : K, f.IsRoot z ∧ ∀ w : K, f.derivative.IsRoot w → 1 ≤ ‖w - z‖ := by
  have hn0 : (f.natDegree : K) ≠ 0 := fun h0 ↦ by simp [h0] at hn
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  obtain ⟨hd_deg, -⟩ := natDegree_derivative_of_cast_ne_zero hf hn0
  have hd_pos : 1 ≤ f.derivative.natDegree := by omega
  have hd_ne : f.derivative ≠ 0 := fun h0 ↦ by simp [h0] at hd_pos
  have hS_ne :
      ((fun z ↦ sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K)) '' f.rootSet K).Nonempty :=
    (rootSet_nonempty (K := K) (f := f) (by omega)).image _
  have hS_fin :
      ((fun z ↦ sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K)) '' f.rootSet K).Finite :=
    (f.rootSet_finite K).image _
  have hD_ne : ∀ z : K, ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K).Nonempty :=
    fun _ ↦ (rootSet_nonempty (K := K) (f := f.derivative) hd_pos).image _
  have hD_bdd : ∀ z : K, BddBelow ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K) :=
    fun _ ↦ ((f.derivative.rootSet_finite K).image _).bddBelow
  have hbound : f.SatisfiesSendovBound 1 :=
    satisfiesSendovBound_one_of_norm_natDegree_eq_one hf hroots hn
  have hrad_le_one : f.sendovRadius ≤ 1 := by
    rw [sendovRadius_def, csSup_le_iff hS_fin.bddAbove hS_ne]
    rintro _ ⟨z, hz_mem, rfl⟩
    have hz : f.IsRoot z := by
      rwa [mem_rootSet_of_ne hf_ne, coe_aeval_eq_eval, ← IsRoot.def] at hz_mem
    obtain ⟨w, hw, hw_le⟩ := (satisfiesSendovBound_def f 1).mp hbound z hz
    have hw_mem : w ∈ f.derivative.rootSet K := by
      rwa [mem_rootSet_of_ne hd_ne, coe_aeval_eq_eval, ← IsRoot.def]
    exact (csInf_le (hD_bdd z) ⟨w, hw_mem, rfl⟩).trans hw_le
  constructor
  · intro hrad_eq
    obtain ⟨z, hz_mem, hz_sup⟩ := hS_ne.csSup_mem hS_fin
    dsimp only at hz_sup
    rw [← sendovRadius_def, hrad_eq] at hz_sup
    have hz : f.IsRoot z := by
      rwa [mem_rootSet_of_ne hf_ne, coe_aeval_eq_eval, ← IsRoot.def] at hz_mem
    refine ⟨z, hz, fun w hw ↦ ?_⟩
    have hw_mem : w ∈ f.derivative.rootSet K := by
      rwa [mem_rootSet_of_ne hd_ne, coe_aeval_eq_eval, ← IsRoot.def]
    rw [← hz_sup]
    exact csInf_le (hD_bdd z) ⟨w, hw_mem, rfl⟩
  · rintro ⟨z, hz, hall⟩
    refine le_antisymm hrad_le_one ?_
    have hz_mem : z ∈ f.rootSet K := by
      rwa [mem_rootSet_of_ne hf_ne, coe_aeval_eq_eval, ← IsRoot.def]
    have hinf : 1 ≤ sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K) := by
      refine le_csInf (hD_ne z) ?_
      rintro _ ⟨w, hw_mem, rfl⟩
      have hw : f.derivative.IsRoot w := by
        rwa [mem_rootSet_of_ne hd_ne, coe_aeval_eq_eval, ← IsRoot.def] at hw_mem
      exact hall w hw
    rw [sendovRadius_def]
    exact hinf.trans (le_csSup hS_fin.bddAbove ⟨z, hz_mem, rfl⟩)

/-- **Unit-norm optimality criterion**: over an algebraically closed ultrametric normed field `K`
(of arbitrary characteristic), a monic polynomial `f : K[X]` of degree `n ≥ 2` with unit-disk roots
and `‖(n : K)‖ = 1` achieves the optimal non-archimedean Sendov bound if and only if its residue
polynomial does not divide the `n`-th power of the residue polynomial of `f.derivative`. -/
theorem achievesNonarchSendovBound_iff_not_dvd_residuePoly_derivative_pow
    {f : K[X]} (hmonic : f.Monic) (hroots : f.HasUnitDiskRoots)
    (hdeg : 2 ≤ f.natDegree) (hn : ‖(f.natDegree : K)‖ = 1) :
    AchievesNonarchSendovBound f ↔
      ¬ (residuePoly f
            ((Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring hmonic).mp hroots) ∣
          (residuePoly f.derivative
            (forall_coeff_derivative_mem_valuationSubring
              ((Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring hmonic).mp hroots))) ^
            f.natDegree) := by
  let hf_mem := (Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring hmonic).mp hroots
  let hd_mem := forall_coeff_derivative_mem_valuationSubring hf_mem
  have hn0 : (f.natDegree : K) ≠ 0 := fun h0 ↦ by simp [h0] at hn
  have hlc_f : ‖f.leadingCoeff‖ = 1 := by rw [hmonic.leadingCoeff, norm_one]
  obtain ⟨-, hd_lc⟩ := natDegree_derivative_of_cast_ne_zero hdeg hn0
  have hlc_d : ‖f.derivative.leadingCoeff‖ = 1 := by
    rw [hd_lc, hmonic.leadingCoeff, one_mul, hn]
  have hr1 : nonarchSendovBound K f.natDegree = 1 := by
    rw [nonarchSendovBound_def, hn, Real.one_rpow]
  rw [achievesNonarchSendovBound_def, hr1,
    sendovRadius_eq_one_iff_exists_forall_one_le hdeg hroots hn]
  have hnot_iff :
      (∃ z : K, f.IsRoot z ∧ ∀ w : K, f.derivative.IsRoot w → 1 ≤ ‖w - z‖) ↔
        ¬ (∀ z : K, f.IsRoot z → ∃ w : K, f.derivative.IsRoot w ∧ ‖w - z‖ < 1) := by
    push Not
    rfl
  rw [hnot_iff]
  apply not_iff_not.mpr
  have hf_res_ne : residuePoly f hf_mem ≠ 0 := (monic_residuePoly hf_mem hmonic).ne_zero
  have hf_res_deg : (residuePoly f hf_mem).natDegree = f.natDegree :=
    natDegree_residuePoly_of_monic hf_mem hmonic
  have hf_res_split : (residuePoly f hf_mem).Splits :=
    splits_residuePoly_of_norm_leadingCoeff_eq_one hf_mem hlc_f
  rw [← hf_res_deg, dvd_pow_natDegree_iff_forall_isRoot hf_res_ne hf_res_split]
  constructor
  · intro hall r hr
    obtain ⟨z, hz, hz_mem, rfl⟩ :=
      (isRoot_residuePoly_iff_exists_isRoot hf_mem hlc_f r).mp hr
    obtain ⟨w, hw, hw_lt⟩ := hall z hz
    have hw_mem : w ∈ (NormedField.valuation (K := K)).valuationSubring :=
      mem_valuationSubring_of_isRoot_of_norm_leadingCoeff_eq_one hd_mem hlc_d hw
    have hres_eq :=
      (residue_eq_residue_iff_norm_sub_lt_one (K := K) ⟨w, hw_mem⟩ ⟨z, hz_mem⟩).mpr hw_lt
    exact (isRoot_residuePoly_iff_exists_isRoot hd_mem hlc_d _).mpr ⟨w, hw, hw_mem, hres_eq⟩
  · intro hinc z hz
    have hz_mem : z ∈ (NormedField.valuation (K := K)).valuationSubring :=
      mem_valuationSubring_of_isRoot_of_norm_leadingCoeff_eq_one hf_mem hlc_f hz
    have hz_res : (residuePoly f hf_mem).IsRoot (IsLocalRing.residue _ ⟨z, hz_mem⟩) :=
      (isRoot_residuePoly_iff_exists_isRoot hf_mem hlc_f _).mpr ⟨z, hz, hz_mem, rfl⟩
    obtain ⟨w, hw, hw_mem, hres_eq⟩ :=
      (isRoot_residuePoly_iff_exists_isRoot hd_mem hlc_d _).mp (hinc _ hz_res)
    exact ⟨w, hw,
      (residue_eq_residue_iff_norm_sub_lt_one (K := K) ⟨w, hw_mem⟩ ⟨z, hz_mem⟩).mp hres_eq⟩

/-- Companion formulation of `achievesNonarchSendovBound_iff_not_dvd_residuePoly_derivative_pow`
expressed directly in terms of the formal derivative `(residuePoly f _).derivative` over the
residue field. -/
theorem achievesNonarchSendovBound_iff_not_dvd_derivative_residuePoly_pow
    {f : K[X]} (hmonic : f.Monic) (hroots : f.HasUnitDiskRoots)
    (hdeg : 2 ≤ f.natDegree) (hn : ‖(f.natDegree : K)‖ = 1) :
    AchievesNonarchSendovBound f ↔
      ¬ (residuePoly f
            ((Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring hmonic).mp hroots) ∣
          (residuePoly f
            ((Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring hmonic).mp
              hroots)).derivative ^
            f.natDegree) := by
  rw [achievesNonarchSendovBound_iff_not_dvd_residuePoly_derivative_pow hmonic hroots hdeg hn,
    residuePoly_derivative]

/-- Valuation-subring formulation of the unit-norm optimality criterion: for a monic polynomial
`g : (NormedField.valuation (K := K)).valuationSubring[X]` of degree `n ≥ 2` with
`‖(n : K)‖ = 1`, its image in `K[X]` achieves the optimal non-archimedean Sendov bound if and only
if `g.map (IsLocalRing.residue _)` does not divide
`(g.derivative.map (IsLocalRing.residue _)) ^ g.natDegree`. -/
theorem achievesNonarchSendovBound_map_subtype_iff_not_dvd
    {g : (NormedField.valuation (K := K)).valuationSubring[X]}
    (hg_monic : g.Monic) (hdeg : 2 ≤ g.natDegree) (hn : ‖(g.natDegree : K)‖ = 1) :
    AchievesNonarchSendovBound (g.map (NormedField.valuation (K := K)).valuationSubring.subtype) ↔
      ¬ (g.map (IsLocalRing.residue _) ∣
          (g.derivative.map (IsLocalRing.residue _)) ^ g.natDegree) := by
  let O_K := (NormedField.valuation (K := K)).valuationSubring
  let f : K[X] := g.map O_K.subtype
  have hf_monic : f.Monic := hg_monic.map O_K.subtype
  have hf_deg_eq : f.natDegree = g.natDegree :=
    natDegree_map_eq_of_injective Subtype.coe_injective g
  have hf_deg : 2 ≤ f.natDegree := hf_deg_eq ▸ hdeg
  have hf_n : ‖(f.natDegree : K)‖ = 1 := hf_deg_eq ▸ hn
  have hf_coeff : ∀ i : ℕ, f.coeff i ∈ O_K := fun i ↦ by
    rw [show f = g.map O_K.subtype from rfl, coeff_map]
    exact (g.coeff i).2
  have hf_roots : f.HasUnitDiskRoots :=
    (Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring hf_monic).mpr hf_coeff
  let hf_mem := (Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring hf_monic).mp hf_roots
  have hlift_f : liftToValuationSubring f hf_mem = g := by
    apply _root_.Polynomial.map_injective O_K.subtype Subtype.coe_injective
    exact map_subtype_liftToValuationSubring f hf_mem
  have hres_f : residuePoly f hf_mem = g.map (IsLocalRing.residue O_K) := by
    rw [residuePoly_def, hlift_f]
  have hres_d :
      residuePoly f.derivative (forall_coeff_derivative_mem_valuationSubring hf_mem) =
        g.derivative.map (IsLocalRing.residue O_K) := by
    rw [residuePoly_derivative f hf_mem, hres_f, derivative_map]
  rw [show g.map O_K.subtype = f from rfl,
    achievesNonarchSendovBound_iff_not_dvd_residuePoly_derivative_pow hf_monic hf_roots hf_deg
      hf_n,
    hres_f, hres_d, hf_deg_eq]

end AlgClosedUltra

end OptimalityUnitNorm

/-! ### 3. Concrete Quadratic Witnesses over `PadicAlgCl p` -/

section PadicExamples

section OddPrimeNorms

variable {p : ℕ} [Fact p.Prime]

private lemma norm_p_padicAlgCl : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap', Padic.norm_p]

/-- Over `PadicAlgCl p` for any prime `p ≠ 2`, `‖(2 : PadicAlgCl p)‖ = 1`. -/
theorem norm_two_padicAlgCl_eq_one (hp2 : p ≠ 2) : ‖(2 : PadicAlgCl p)‖ = 1 := by
  have hcast : ((2 : ℕ) : PadicAlgCl p) = 2 := Nat.cast_two
  rw [← hcast, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) 2, norm_algebraMap',
    Padic.norm_natCast_eq_one_iff]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdvd)

/-- Over `PadicAlgCl p` for any prime `p ≠ 2`, `‖(4 : PadicAlgCl p)‖ = 1`. -/
theorem norm_four_padicAlgCl_eq_one (hp2 : p ≠ 2) : ‖(4 : PadicAlgCl p)‖ = 1 := by
  rw [show (4 : PadicAlgCl p) = 2 * 2 by norm_num, norm_mul, norm_two_padicAlgCl_eq_one hp2,
    mul_one]

end OddPrimeNorms

section SuboptimalQuadratic

/-- The quadratic polynomial `X ^ 2 + X + C ((1 - p ^ 2) / 4)` over `PadicAlgCl p`. -/
@[expose] noncomputable def example3Poly (p : ℕ) [Fact p.Prime] : (PadicAlgCl p)[X] :=
  X ^ 2 + X + C ((1 - (p : PadicAlgCl p) ^ 2) / 4)

/-- Definitional unfolding equation for
`Papers.arxiv_2106_11155.Polynomial.example3Poly`. -/
theorem example3Poly_def (p : ℕ) [Fact p.Prime] :
    example3Poly p = X ^ 2 + X + C ((1 - (p : PadicAlgCl p) ^ 2) / 4) :=
  rfl

/-- Linear factorization of `example3Poly p` as
`(X + C ((p + 1) / 2)) * (X - C ((p - 1) / 2))` over `PadicAlgCl p`. -/
theorem example3Poly_eq_mul (p : ℕ) [Fact p.Prime] :
    example3Poly p =
      (X + C (((p : PadicAlgCl p) + 1) / 2)) * (X - C (((p : PadicAlgCl p) - 1) / 2)) := by
  have hconst : ((1 - (p : PadicAlgCl p) ^ 2) / 4) =
      -(((p : PadicAlgCl p) + 1) / 2 * (((p : PadicAlgCl p) - 1) / 2)) := by
    ring
  have hlin : (((p : PadicAlgCl p) + 1) / 2) - (((p : PadicAlgCl p) - 1) / 2) = 1 := by
    ring
  rw [example3Poly_def, hconst, map_neg, map_mul]
  calc
    X ^ 2 + X + -(C (((p : PadicAlgCl p) + 1) / 2) * C (((p : PadicAlgCl p) - 1) / 2)) =
        X ^ 2 + C ((((p : PadicAlgCl p) + 1) / 2) - (((p : PadicAlgCl p) - 1) / 2)) * X -
          C (((p : PadicAlgCl p) + 1) / 2) * C (((p : PadicAlgCl p) - 1) / 2) := by
      rw [hlin, map_one, one_mul, ← sub_eq_add_neg]
    _ = (X + C (((p : PadicAlgCl p) + 1) / 2)) * (X - C (((p : PadicAlgCl p) - 1) / 2)) := by
      rw [map_sub]
      ring

/-- `example3Poly p` is monic for every prime `p`. -/
theorem monic_example3Poly (p : ℕ) [Fact p.Prime] : (example3Poly p).Monic := by
  rw [example3Poly_eq_mul]
  exact (monic_X_add_C _).mul (monic_X_sub_C _)

/-- `example3Poly p` has degree `2` for every prime `p`. -/
@[simp]
theorem natDegree_example3Poly (p : ℕ) [Fact p.Prime] : (example3Poly p).natDegree = 2 := by
  rw [example3Poly_eq_mul, (monic_X_add_C _).natDegree_mul (monic_X_sub_C _),
    natDegree_X_add_C, natDegree_X_sub_C]

/-- For every prime `p ≠ 2`, all roots of `example3Poly p` lie in the closed unit disk of
`PadicAlgCl p`. -/
theorem hasUnitDiskRoots_example3Poly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (example3Poly p).HasUnitDiskRoots := by
  have hp_le : ‖(p : PadicAlgCl p)‖ ≤ 1 := by
    rw [norm_p_padicAlgCl]
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Fact.out : p.Prime).pos)
  rw [example3Poly_eq_mul,
    show X + C (((p : PadicAlgCl p) + 1) / 2) = X - C (-(((p : PadicAlgCl p) + 1) / 2)) by
      rw [map_neg, sub_neg_eq_add],
    hasUnitDiskRoots_mul_iff, hasUnitDiskRoots_X_sub_C_iff, hasUnitDiskRoots_X_sub_C_iff]
  refine ⟨?_, ?_⟩
  · rw [norm_neg, norm_div, norm_two_padicAlgCl_eq_one hp2, div_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp_le (by simp))
  · rw [norm_div, norm_two_padicAlgCl_eq_one hp2, div_one, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp_le (by simp))

/-- At `p = 2`, the constant coefficient `(1 - 2 ^ 2) / 4 = -3 / 4` of `example3Poly 2` has
`2`-adic norm `4 > 1`, so `example3Poly 2` does not have all roots in the closed unit disk. -/
theorem not_hasUnitDiskRoots_example3Poly_two :
    ‖((example3Poly 2).coeff 0)‖ = 4 ∧ ¬ (example3Poly 2).HasUnitDiskRoots := by
  have hcoeff0 : (example3Poly 2).coeff 0 = -(3 : PadicAlgCl 2) / 4 := by
    rw [example3Poly_def, coeff_add, coeff_add, coeff_X_pow, coeff_X_zero, coeff_C_zero]
    norm_num
  have hnorm3 : ‖(3 : PadicAlgCl 2)‖ = 1 := by
    have hcast : ((3 : ℕ) : PadicAlgCl 2) = 3 := by norm_num
    rw [← hcast, ← map_natCast (algebraMap ℚ_[2] (PadicAlgCl 2)) 3, norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]
    decide
  have hnorm4 : ‖(4 : PadicAlgCl 2)‖ = (4 : ℝ)⁻¹ := by
    have h4 : (4 : PadicAlgCl 2) = ((2 : ℕ) : PadicAlgCl 2) ^ 2 := by norm_num
    rw [h4, norm_pow, norm_p_padicAlgCl (p := 2)]
    norm_num
  have hnorm_coeff : ‖(example3Poly 2).coeff 0‖ = 4 := by
    rw [hcoeff0, norm_div, norm_neg, hnorm3, hnorm4]
    norm_num
  refine ⟨hnorm_coeff, fun hroots ↦ ?_⟩
  have hle :=
    (Monic.hasUnitDiskRoots_iff_forall_norm_coeff_le_one (monic_example3Poly 2)).mp hroots 0
      (by simp)
  linarith

/-- Formal derivative of `example3Poly p`: `(example3Poly p).derivative = C 2 * X + 1`. -/
@[simp]
theorem derivative_example3Poly (p : ℕ) [Fact p.Prime] :
    (example3Poly p).derivative = C 2 * X + 1 := by
  rw [example3Poly_def, derivative_add, derivative_add, derivative_X_pow, derivative_X,
    derivative_C, add_zero]
  simp

/-- For every prime `p ≠ 2`, the residue polynomial of `example3Poly p` divides the square of the
residue polynomial of `(example3Poly p).derivative`, reflecting `(2X + 1)^2 - 4 f(X) = p^2 ≡ 0`
modulo the maximal ideal of `(NormedField.valuation (K := PadicAlgCl p)).valuationSubring`. -/
theorem residuePoly_dvd_derivative_sq_example3Poly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    residuePoly (example3Poly p)
        ((Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring (monic_example3Poly p)).mp
          (hasUnitDiskRoots_example3Poly hp2)) ∣
      (residuePoly (example3Poly p).derivative
        (forall_coeff_derivative_mem_valuationSubring
          ((Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring (monic_example3Poly p)).mp
            (hasUnitDiskRoots_example3Poly hp2)))) ^ 2 := by
  let O_K := (NormedField.valuation (K := PadicAlgCl p)).valuationSubring
  let hf_mem :=
    (Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring (monic_example3Poly p)).mp
      (hasUnitDiskRoots_example3Poly hp2)
  let hd_mem := forall_coeff_derivative_mem_valuationSubring hf_mem
  have hp_lt : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [norm_p_padicAlgCl]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
  have hfour_mem : (4 : PadicAlgCl p) ∈ O_K :=
    (mem_valuationSubring_normedField_iff _).mpr (norm_four_padicAlgCl_eq_one hp2).le
  have hp_mem : (p : PadicAlgCl p) ∈ O_K :=
    (mem_valuationSubring_normedField_iff _).mpr hp_lt.le
  let four_O : O_K := ⟨4, hfour_mem⟩
  let p_O : O_K := ⟨p, hp_mem⟩
  have hlift_id :
      (liftToValuationSubring (example3Poly p).derivative hd_mem) ^ 2 =
        liftToValuationSubring (example3Poly p) hf_mem * C four_O + C (p_O ^ 2) := by
    apply _root_.Polynomial.map_injective O_K.subtype Subtype.coe_injective
    rw [_root_.Polynomial.map_pow, _root_.Polynomial.map_add, _root_.Polynomial.map_mul, map_C,
      map_C, map_subtype_liftToValuationSubring, map_subtype_liftToValuationSubring,
      derivative_example3Poly, example3Poly_def]
    have h4 : (O_K.subtype four_O : PadicAlgCl p) = 4 := rfl
    have hp_coe : (O_K.subtype (p_O ^ 2) : PadicAlgCl p) = (p : PadicAlgCl p) ^ 2 := by
      rw [map_pow]
      rfl
    rw [h4, hp_coe]
    have hconst : C (((1 - (p : PadicAlgCl p) ^ 2) / 4)) * C 4 +
        C ((p : PadicAlgCl p) ^ 2) = 1 := by
      rw [← map_mul, ← map_add,
        show ((1 - (p : PadicAlgCl p) ^ 2) / 4) * 4 + (p : PadicAlgCl p) ^ 2 = 1 by ring,
        map_one]
    calc
      (C (2 : PadicAlgCl p) * X + 1) ^ 2 = ((2 : (PadicAlgCl p)[X]) * X + 1) ^ 2 := by
        rw [map_ofNat]
      _ = (X ^ 2 + X) * (4 : (PadicAlgCl p)[X]) + 1 := by ring
      _ = (X ^ 2 + X) * C (4 : PadicAlgCl p) +
            (C (((1 - (p : PadicAlgCl p) ^ 2) / 4)) * C 4 + C ((p : PadicAlgCl p) ^ 2)) := by
        rw [hconst, map_ofNat]
      _ = (X ^ 2 + X + C ((1 - (p : PadicAlgCl p) ^ 2) / 4)) * C 4 +
            C ((p : PadicAlgCl p) ^ 2) := by
        ring
  have hp_res_zero : IsLocalRing.residue O_K p_O = 0 :=
    (residue_eq_zero_iff_norm_lt_one p_O).mpr hp_lt
  refine ⟨C (IsLocalRing.residue O_K four_O), ?_⟩
  rw [residuePoly_def, residuePoly_def, ← _root_.Polynomial.map_pow, hlift_id,
    _root_.Polynomial.map_add, _root_.Polynomial.map_mul, map_C, map_C, map_pow, hp_res_zero,
    zero_pow (by decide : 2 ≠ 0), map_zero, add_zero]

private lemma isRoot_example3Poly_iff {p : ℕ} [Fact p.Prime] {z : PadicAlgCl p} :
    (example3Poly p).IsRoot z ↔
      z = -(((p : PadicAlgCl p) + 1) / 2) ∨ z = ((p : PadicAlgCl p) - 1) / 2 := by
  rw [IsRoot.def, example3Poly_eq_mul, eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_C,
    mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero]

private lemma isRoot_derivative_example3Poly_iff {p : ℕ} [Fact p.Prime] {w : PadicAlgCl p} :
    (example3Poly p).derivative.IsRoot w ↔ w = -(1 / 2 : PadicAlgCl p) := by
  have h2 : (2 : PadicAlgCl p) ≠ 0 := two_ne_zero
  rw [IsRoot.def, derivative_example3Poly, eval_add, eval_mul, eval_C, eval_X, eval_one]
  constructor
  · intro h
    apply mul_left_cancel₀ h2
    linear_combination h
  · rintro rfl
    ring

private lemma norm_sub_isRoot_example3Poly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {z w : PadicAlgCl p} (hz : (example3Poly p).IsRoot z)
    (hw : (example3Poly p).derivative.IsRoot w) :
    ‖w - z‖ = (p : ℝ)⁻¹ := by
  rw [isRoot_derivative_example3Poly_iff] at hw
  subst hw
  rcases isRoot_example3Poly_iff.mp hz with rfl | rfl
  · have hdiff : -(1 / 2 : PadicAlgCl p) - -(((p : PadicAlgCl p) + 1) / 2) =
        (p : PadicAlgCl p) / 2 := by ring
    rw [hdiff, norm_div, norm_p_padicAlgCl, norm_two_padicAlgCl_eq_one hp2, div_one]
  · have hdiff : -(1 / 2 : PadicAlgCl p) - (((p : PadicAlgCl p) - 1) / 2) =
        -((p : PadicAlgCl p) / 2) := by ring
    rw [hdiff, norm_neg, norm_div, norm_p_padicAlgCl, norm_two_padicAlgCl_eq_one hp2, div_one]

/-- For every prime `p ≠ 2`, `(example3Poly p).sendovRadius = (p : ℝ)⁻¹`. -/
theorem sendovRadius_example3Poly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (example3Poly p).sendovRadius = (p : ℝ)⁻¹ := by
  have hdeg : 2 ≤ (example3Poly p).natDegree := by simp
  rw [sendovRadius_eq_iff hdeg]
  refine ⟨fun z hz ↦ ⟨-(1 / 2 : PadicAlgCl p), isRoot_derivative_example3Poly_iff.mpr rfl,
      (norm_sub_isRoot_example3Poly hp2 hz (isRoot_derivative_example3Poly_iff.mpr rfl)).le⟩,
    ((p : PadicAlgCl p) - 1) / 2, isRoot_example3Poly_iff.mpr (Or.inr rfl), fun w hw ↦
      (norm_sub_isRoot_example3Poly hp2 (isRoot_example3Poly_iff.mpr (Or.inr rfl)) hw).ge⟩

/-- For every prime `p ≠ 2`, `(example3Poly p).sendovRadius < 1`. -/
theorem sendovRadius_example3Poly_lt_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (example3Poly p).sendovRadius < 1 := by
  rw [sendovRadius_example3Poly hp2]
  exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)

/-- For every prime `p ≠ 2`, `example3Poly p` does not achieve the optimal non-archimedean Sendov
bound. -/
theorem not_achievesNonarchSendovBound_example3Poly {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ AchievesNonarchSendovBound (example3Poly p) := by
  have hdeg : 2 ≤ (example3Poly p).natDegree := by simp
  have hn : ‖((example3Poly p).natDegree : PadicAlgCl p)‖ = 1 := by
    rw [natDegree_example3Poly, Nat.cast_two]
    exact norm_two_padicAlgCl_eq_one hp2
  rw [achievesNonarchSendovBound_iff_not_dvd_residuePoly_derivative_pow (monic_example3Poly p)
      (hasUnitDiskRoots_example3Poly hp2) hdeg hn,
    not_not, natDegree_example3Poly]
  exact residuePoly_dvd_derivative_sq_example3Poly hp2

end SuboptimalQuadratic

section OptimalQuadratic

/-- Over any normed field `K`, all roots of `X ^ 2 - 1 : K[X]` lie in the closed unit disk. -/
theorem hasUnitDiskRoots_X_sq_sub_one {K : Type*} [NormedField K] :
    (X ^ 2 - 1 : K[X]).HasUnitDiskRoots := by
  rw [hasUnitDiskRoots_def]
  intro z hz
  have hz2 : z ^ 2 = 1 := sub_eq_zero.mp (by simpa [IsRoot.def] using hz)
  have hnorm2 : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz2, norm_one]
  exact ((pow_eq_one_iff_of_nonneg (norm_nonneg z) (by decide : 2 ≠ 0)).mp hnorm2).le

/-- Over `PadicAlgCl p`, the polynomial `X ^ 2 - 1` is monic. -/
theorem monic_X_sq_sub_one_padicAlgCl (p : ℕ) [Fact p.Prime] :
    (X ^ 2 - 1 : (PadicAlgCl p)[X]).Monic := by
  rw [← C_1]
  exact monic_X_pow_sub_C 1 (by decide : 2 ≠ 0)

private lemma natDegree_X_sq_sub_one_poly {R : Type*} [CommRing R] [Nontrivial R] :
    (X ^ 2 - 1 : R[X]).natDegree = 2 := by
  rw [← C_1]
  exact natDegree_X_pow_sub_C (R := R) (n := 2) (a := 1)

/-- Over `PadicAlgCl p` for any prime `p ≠ 2`, the residue polynomial of `X ^ 2 - 1` does not
divide the square of the residue polynomial of `(X ^ 2 - 1).derivative`. -/
theorem not_residuePoly_dvd_derivative_sq_X_sq_sub_one_padicAlgCl {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    ¬ (residuePoly (X ^ 2 - 1 : (PadicAlgCl p)[X])
          ((Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring
              (monic_X_sq_sub_one_padicAlgCl p)).mp
            hasUnitDiskRoots_X_sq_sub_one) ∣
        (residuePoly (X ^ 2 - 1 : (PadicAlgCl p)[X]).derivative
          (forall_coeff_derivative_mem_valuationSubring
            ((Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring
                (monic_X_sq_sub_one_padicAlgCl p)).mp
              hasUnitDiskRoots_X_sq_sub_one))) ^ 2) := by
  let O_K := (NormedField.valuation (K := PadicAlgCl p)).valuationSubring
  let f : (PadicAlgCl p)[X] := X ^ 2 - 1
  let hf_mem :=
    (Monic.hasUnitDiskRoots_iff_forall_coeff_mem_valuationSubring
        (monic_X_sq_sub_one_padicAlgCl p)).mp
      (hasUnitDiskRoots_X_sq_sub_one (K := PadicAlgCl p))
  let hd_mem := forall_coeff_derivative_mem_valuationSubring hf_mem
  intro hdvd
  have hf_res_ne : residuePoly f hf_mem ≠ 0 :=
    (monic_residuePoly hf_mem (monic_X_sq_sub_one_padicAlgCl p)).ne_zero
  have hf_res_deg : (residuePoly f hf_mem).natDegree = 2 :=
    (natDegree_residuePoly_of_monic hf_mem (monic_X_sq_sub_one_padicAlgCl p)).trans
      natDegree_X_sq_sub_one_poly
  have hlc_f : ‖f.leadingCoeff‖ = 1 := by
    rw [(monic_X_sq_sub_one_padicAlgCl p : f.Monic).leadingCoeff, norm_one]
  have hf_res_split : (residuePoly f hf_mem).Splits :=
    splits_residuePoly_of_norm_leadingCoeff_eq_one hf_mem hlc_f
  have hdvd' : residuePoly f hf_mem ∣
      (residuePoly f.derivative hd_mem) ^ (residuePoly f hf_mem).natDegree := by
    rw [hf_res_deg]
    exact hdvd
  have hinc := (dvd_pow_natDegree_iff_forall_isRoot hf_res_ne hf_res_split).mp hdvd'
  have h1_root_f : f.IsRoot 1 := by simp [f, IsRoot.def]
  have h1_res_root : (residuePoly f hf_mem).IsRoot 1 :=
    (isRoot_residuePoly_iff_exists_isRoot hf_mem hlc_f 1).mpr ⟨1, h1_root_f, one_mem O_K, map_one _⟩
  have hd_eq : f.derivative = C 2 * X := by
    rw [show f = X ^ 2 - 1 from rfl, derivative_sub, derivative_X_pow, derivative_one, sub_zero,
      Nat.cast_two, pow_one]
  have hlc_d : ‖f.derivative.leadingCoeff‖ = 1 := by
    rw [hd_eq, leadingCoeff_C_mul_X, norm_two_padicAlgCl_eq_one hp2]
  obtain ⟨w, hw, hw_mem, hres_w⟩ :=
    (isRoot_residuePoly_iff_exists_isRoot hd_mem hlc_d 1).mp (hinc 1 h1_res_root)
  have hw0 : w = 0 := by
    rw [IsRoot.def, hd_eq, eval_mul, eval_C, eval_X, mul_eq_zero] at hw
    exact hw.resolve_left two_ne_zero
  have hzero_eq_one : (0 : IsLocalRing.ResidueField O_K) = 1 := by
    have h0 : (⟨w, hw_mem⟩ : O_K) = 0 := Subtype.ext hw0
    rw [h0, map_zero] at hres_w
    exact hres_w
  exact zero_ne_one hzero_eq_one

/-- Over `PadicAlgCl p` for any prime `p ≠ 2`, the polynomial `X ^ 2 - 1` achieves the optimal
non-archimedean Sendov bound via the residue-field non-divisibility criterion. -/
theorem achievesNonarchSendovBound_X_sq_sub_one_padicAlgCl {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    AchievesNonarchSendovBound (X ^ 2 - 1 : (PadicAlgCl p)[X]) := by
  have hdeg : 2 ≤ (X ^ 2 - 1 : (PadicAlgCl p)[X]).natDegree := by
    rw [natDegree_X_sq_sub_one_poly]
  have hn : ‖((X ^ 2 - 1 : (PadicAlgCl p)[X]).natDegree : PadicAlgCl p)‖ = 1 := by
    rw [natDegree_X_sq_sub_one_poly, Nat.cast_two]
    exact norm_two_padicAlgCl_eq_one hp2
  rw [achievesNonarchSendovBound_iff_not_dvd_residuePoly_derivative_pow
      (monic_X_sq_sub_one_padicAlgCl p) hasUnitDiskRoots_X_sq_sub_one hdeg hn,
    natDegree_X_sq_sub_one_poly]
  exact not_residuePoly_dvd_derivative_sq_X_sq_sub_one_padicAlgCl hp2

/-- Over `PadicAlgCl p` for any prime `p ≠ 2`,
`(X ^ 2 - 1 : (PadicAlgCl p)[X]).sendovRadius = 1`. -/
theorem sendovRadius_X_sq_sub_one_padicAlgCl {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (X ^ 2 - 1 : (PadicAlgCl p)[X]).sendovRadius = 1 := by
  have h := (achievesNonarchSendovBound_def _).mp
    (achievesNonarchSendovBound_X_sq_sub_one_padicAlgCl hp2)
  rw [h, natDegree_X_sq_sub_one_poly,
    (nonarchSendovBound_eq_one_iff (K := PadicAlgCl p) (by decide : 2 ≤ 2)).mpr]
  rw [Nat.cast_two]
  exact norm_two_padicAlgCl_eq_one hp2

end OptimalQuadratic

end PadicExamples

end Polynomial

end Papers.arxiv_2106_11155
