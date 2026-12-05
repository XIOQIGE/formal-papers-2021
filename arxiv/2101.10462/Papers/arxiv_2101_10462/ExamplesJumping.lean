module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Dongre, Benjamin Drabkin, Josiah
   Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu, Tingting Tang, "Computing
   real powers of monomial ideals", arXiv:2101.10462, https://arxiv.org/abs/2101.10462. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10462.JumpingNumbers
public import Papers.arxiv_2101_10462.JumpingNumbersRational
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Worked Jumping-Number Examples (Examples 5.5 and 5.10)

This module formalizes the worked jumping-number examples of Section 5 of
Dongre–Drabkin–Lim–Partida–Roy–Ruff–Seceleanu–Tang (`arXiv:2101.10462`) under standard Lean
axioms: Example 5.5 on `I = (x^4, x^2 y, x y^3)` at `r = 1 / 3` and `r = 1 / 2`, and
Example 5.10 on `I = (x^9, x^4 y^3, x^2 y^5, y^8)`, establishing the exact facet monoids
`S2`, `S3`, `S4`, equation `(5.4)` for `jumpingNumbers I`, and all 34 constant-value intervals on
`(0, 1]`.

## Main declarations

- `idealEx55`, `isNonnegMatrixPresentation_idealEx55`, `not_isJumpingNumber_idealEx55_one_third`,
  `isJumpingNumber_idealEx55_one_half`, `realPower_idealEx55_one_third`,
  `realPowerGt_idealEx55_one_third`, `realPower_idealEx55_one_half`,
  `realPowerGt_idealEx55_one_half`: Example 5.5.
- `idealEx510`, `isNonnegMatrixPresentation_idealEx510`, `semigroupEx510_S2_eq`,
  `semigroupEx510_S3_eq`, `semigroupEx510_S4_eq`, `jumpingFacetSubmonoid_matrixEx510_1_eq`,
  `jumpingFacetSubmonoid_matrixEx510_2_eq`, `jumpingFacetSubmonoid_matrixEx510_3_eq`,
  `ex510_irredundant_presentation_joint_witness`, `jumpingNumbers_idealEx510`: Example 5.10
  semigroups, irredundant presentation witness, and equation `(5.4)`.
- `realPower_ex510_Ioc_01` through `realPower_ex510_Ioc_34`: all 34 interval formulas for
  `realPower idealEx510 r` on `(0, 1]`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.10462`):
- Section 5 (`\label{s:jumping}`), Example 5.5 (`main.tex:1289-1328`), and Example 5.10
  (`main.tex:1477-1664`, `fig:coloredboundaries`, equation `(5.4)` `\label{eq:jump}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_10462

open MvPolynomial
open scoped Pointwise Matrix BigOperators

/-! ### 1. Private exponent helpers -/

section JumpingHelpers

private noncomputable def jExp2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma jExp2_apply_zero (a b : ℕ) : jExp2 a b 0 = a := by
  simp [jExp2]

private lemma jExp2_apply_one (a b : ℕ) : jExp2 a b 1 = b := by
  simp [jExp2]

private lemma jExp2_le_iff {a b c d : ℕ} : jExp2 a b ≤ jExp2 c d ↔ a ≤ c ∧ b ≤ d := by
  rw [Finsupp.le_def]
  constructor
  · intro h
    exact ⟨by simpa [jExp2] using h 0, by simpa [jExp2] using h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i <;> simpa [jExp2]

private lemma jExp2_eta (α : Fin 2 →₀ ℕ) : jExp2 (α 0) (α 1) = α := by
  ext i
  fin_cases i <;> simp [jExp2]

private lemma monomial_jExp2 (a b : ℕ) :
    monomial (jExp2 a b) (1 : ℚ) = X 0 ^ a * X 1 ^ b := by
  rw [jExp2, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

private lemma convex_dot_ge {d : ℕ} (w : Fin d → ℝ) (c : ℝ) :
    Convex ℝ {y : Fin d → ℝ | c ≤ w ⬝ᵥ y} := by
  intro u hu v hv a b ha hb hab
  rw [Set.mem_ofPred_eq] at hu hv ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    _ ≤ a * (w ⬝ᵥ u) + b * (w ⬝ᵥ v) :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)

end JumpingHelpers

/-! ### 2. Example 5.5: `(x^4, x^2 y, x y^3)` at `1 / 3` and `1 / 2` -/

section Example55

/-- The ideal `I₅₅ = (x^4, x^2 y, x y^3)` of Example 5.5 in `ℚ[x, y]`. -/
noncomputable def idealEx55 : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 4, X 0 ^ 2 * X 1, X 0 * X 1 ^ 3}

lemma idealEx55_def :
    idealEx55 = Ideal.span {X 0 ^ 4, X 0 ^ 2 * X 1, X 0 * X 1 ^ 3} := by rfl

private lemma idealEx55_eq_span_jExp2 :
    idealEx55 = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      ({jExp2 4 0, jExp2 2 1, jExp2 1 3} : Finset (Fin 2 →₀ ℕ))) := by
  rw [idealEx55_def]
  congr 1
  ext f
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, monomial_jExp2, pow_zero, mul_one, pow_one, Set.mem_insert_iff,
    Set.mem_singleton_iff]

lemma isMonomialIdeal_idealEx55 : IsMonomialIdeal idealEx55 := by
  rw [idealEx55_eq_span_jExp2]
  exact isMonomialIdeal_span_monomial_image _

lemma idealEx55_ne_bot : idealEx55 ≠ ⊥ := by
  intro h
  have hmem : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 4 ∈ idealEx55 :=
    Ideal.subset_span (by simp)
  rw [h, Ideal.mem_bot, MvPolynomial.X_pow_eq_monomial] at hmem
  have h1 : (monomial (Finsupp.single (0 : Fin 2) 4) (1 : ℚ)).coeff
      (Finsupp.single (0 : Fin 2) 4) = 0 := by rw [hmem]; simp
  simp at h1

private lemma minimalMonomialFinset_idealEx55 :
    minimalMonomialFinset idealEx55 = {jExp2 4 0, jExp2 2 1, jExp2 1 3} := by
  rw [← Finset.coe_inj, coe_minimalMonomialFinset]
  symm
  refine (isMonomialIdeal_idealEx55.eq_minimalMonomialExponents_iff).mpr ⟨?_, ?_⟩
  · intro a ha b hb hne hle
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp_all [jExp2_le_iff]
  · simpa using idealEx55_eq_span_jExp2

/-- Facet matrix for `NP(idealEx55)` with rows `(1,0), (0,1), (1,2), (2,1)`. -/
def matrixEx55 : Matrix (Fin 4) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => 1
    | 2, 0 => 1 | 2, 1 => 2
    | 3, 0 => 2 | 3, 1 => 1

/-- Right-hand side vector `![1, 0, 4, 5]` for `NP(idealEx55)`. -/
def rhsEx55 : Fin 4 → ℕ :=
  fun i ↦ match i with
    | 0 => 1
    | 1 => 0
    | 2 => 4
    | 3 => 5

private lemma dot_matrixEx55 (i : Fin 4) (x : Fin 2 → ℝ) :
    (fun j ↦ (matrixEx55 i j : ℝ)) ⬝ᵥ x =
      match i with
      | 0 => x 0
      | 1 => x 1
      | 2 => x 0 + 2 * x 1
      | 3 => 2 * x 0 + x 1 := by
  fin_cases i <;> simp [matrixEx55, dotProduct, Fin.sum_univ_two]

theorem isNonnegMatrixPresentation_idealEx55 :
    IsNonnegMatrixPresentation idealEx55 matrixEx55 rhsEx55 := by
  rw [isNonnegMatrixPresentation_iff]
  ext x
  refine ⟨fun hx ↦ ⟨newtonPolyhedron_subset_nonnegOrthant idealEx55 hx, fun i ↦ ?_⟩, ?_⟩
  · have hnp_sub : newtonPolytope idealEx55 ⊆
        {y : Fin 2 → ℝ | (rhsEx55 i : ℝ) ≤ (fun j ↦ (matrixEx55 i j : ℝ)) ⬝ᵥ y} := by
      rw [newtonPolytope_def]
      refine convexHull_min ?_ (convex_dot_ge _ _)
      rintro _ ⟨α, hα, rfl⟩
      have hα' : α ∈ minimalMonomialFinset idealEx55 := mem_minimalMonomialFinset_iff.mpr hα
      rw [minimalMonomialFinset_idealEx55] at hα'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hα'
      rcases hα' with rfl | rfl | rfl <;> fin_cases i <;>
        simp only [Set.mem_ofPred_eq, dot_matrixEx55, rhsEx55, expToReal_apply,
          jExp2_apply_zero, jExp2_apply_one, Nat.cast_zero, Nat.cast_one,
          Nat.cast_ofNat] <;> norm_num
    obtain ⟨b, hb, hbx⟩ := mem_newtonPolyhedron_iff_exists_le.mp hx
    exact (hnp_sub hb).trans (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hbx j) (Nat.cast_nonneg _))
  · rintro ⟨hx_orth, hAx⟩
    have hx1 : 0 ≤ x 1 := mem_nonnegOrthant_iff.mp hx_orth 1
    have h0 := hAx 0; have h2 := hAx 2; have h3 := hAx 3
    rw [dot_matrixEx55] at h0 h2 h3
    simp only [rhsEx55, Nat.cast_one, Nat.cast_ofNat] at h0 h2 h3
    have hv1 : expToReal (jExp2 4 0) ∈ newtonPolytope idealEx55 :=
      expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp
        (by rw [minimalMonomialFinset_idealEx55]; simp))
    have hv2 : expToReal (jExp2 2 1) ∈ newtonPolytope idealEx55 :=
      expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp
        (by rw [minimalMonomialFinset_idealEx55]; simp))
    have hv3 : expToReal (jExp2 1 3) ∈ newtonPolytope idealEx55 :=
      expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp
        (by rw [minimalMonomialFinset_idealEx55]; simp))
    rw [mem_newtonPolyhedron_iff_exists_le]
    by_cases hy3 : 3 ≤ x 1
    · refine ⟨expToReal (jExp2 1 3), hv3, fun j ↦ ?_⟩
      fin_cases j <;> simp [jExp2_apply_zero, jExp2_apply_one, h0, hy3]
    · by_cases hy1 : 1 ≤ x 1
      · let t : ℝ := (x 1 - 1) / 2
        have ht0 : 0 ≤ t := by dsimp [t]; linarith
        have ht1 : t ≤ 1 := by dsimp [t]; linarith
        refine ⟨t • expToReal (jExp2 1 3) + (1 - t) • expToReal (jExp2 2 1),
          (convex_newtonPolytope idealEx55) hv3 hv2 ht0 (sub_nonneg.mpr ht1) (by ring),
          fun j ↦ ?_⟩
        fin_cases j <;> simp [t, jExp2_apply_zero, jExp2_apply_one] <;> linarith
      · let t : ℝ := x 1
        have ht0 : 0 ≤ t := hx1
        have ht1 : t ≤ 1 := by dsimp [t]; linarith
        refine ⟨t • expToReal (jExp2 2 1) + (1 - t) • expToReal (jExp2 4 0),
          (convex_newtonPolytope idealEx55) hv2 hv1 ht0 (sub_nonneg.mpr ht1) (by ring),
          fun j ↦ ?_⟩
        fin_cases j <;> simp [t, jExp2_apply_zero, jExp2_apply_one]
        linarith

private lemma mem_realPower_idealEx55_iff {r : ℝ} (hr : 0 < r) {α : Fin 2 →₀ ℕ} :
    monomial α (1 : ℚ) ∈ realPower idealEx55 r ↔
      r ≤ (α 0 : ℝ) ∧ 4 * r ≤ (α 0 : ℝ) + 2 * (α 1 : ℝ) ∧
        5 * r ≤ 2 * (α 0 : ℝ) + (α 1 : ℝ) := by
  rw [mem_realPower_iff_of_isNonnegMatrixPresentation isNonnegMatrixPresentation_idealEx55 hr]
  constructor
  · intro h
    have h0 := h 0; have h2 := h 2; have h3 := h 3
    rw [dot_matrixEx55] at h0 h2 h3
    simp only [rhsEx55, expToReal_apply, Nat.cast_one, Nat.cast_ofNat, mul_one] at h0 h2 h3
    exact ⟨h0, by linarith, by linarith⟩
  · rintro ⟨h0, h2, h3⟩ i
    rw [dot_matrixEx55]
    fin_cases i <;> simp only [rhsEx55, expToReal_apply, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, mul_zero, mul_one]
    · exact h0
    · exact Nat.cast_nonneg _
    · linarith
    · linarith

theorem not_isJumpingNumber_idealEx55_one_third :
    ¬ IsJumpingNumber idealEx55 ((1 : ℝ) / 3) := by
  rw [isJumpingNumber_iff_exists_facet_eq_of_pos isNonnegMatrixPresentation_idealEx55
    (by norm_num : (0 : ℝ) < 1 / 3)]
  rintro ⟨i, hci, α, heq, _⟩
  rw [dot_matrixEx55] at heq
  fin_cases i
  · simp only [rhsEx55, expToReal_apply, Nat.cast_one, mul_one] at heq
    have : 3 * α 0 = 1 := by exact_mod_cast (by linarith : 3 * (α 0 : ℝ) = 1)
    omega
  · simp [rhsEx55] at hci
  · simp only [rhsEx55, expToReal_apply, Nat.cast_ofNat] at heq
    have : 3 * α 0 + 6 * α 1 = 4 := by
      exact_mod_cast (by linarith : 3 * (α 0 : ℝ) + 6 * (α 1 : ℝ) = 4)
    omega
  · simp only [rhsEx55, expToReal_apply, Nat.cast_ofNat] at heq
    have : 6 * α 0 + 3 * α 1 = 5 := by
      exact_mod_cast (by linarith : 6 * (α 0 : ℝ) + 3 * (α 1 : ℝ) = 5)
    omega

theorem isJumpingNumber_idealEx55_one_half :
    IsJumpingNumber idealEx55 ((1 : ℝ) / 2) := by
  rw [isJumpingNumber_iff_exists_facet_eq_of_pos isNonnegMatrixPresentation_idealEx55
    (by norm_num : (0 : ℝ) < 1 / 2)]
  refine ⟨2, by simp [rhsEx55], jExp2 2 0, ?_, fun j hj ↦ ?_⟩
  · rw [dot_matrixEx55]
    simp only [rhsEx55, expToReal_apply, jExp2_apply_zero, jExp2_apply_one,
      Nat.cast_ofNat, Nat.cast_zero, mul_zero, add_zero]
    norm_num
  · rw [dot_matrixEx55]
    fin_cases j <;> simp only [rhsEx55, expToReal_apply, jExp2_apply_zero,
      jExp2_apply_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;> norm_num

private lemma realPower_idealEx55_eq_span_two {r : ℝ} (hr : 0 < r) (k : ℕ) (hk1 : 1 ≤ k)
    (hlo : (k : ℝ) - 1 < 4 * r) (hhi4 : 4 * r ≤ k) (hhi5 : 5 * r ≤ 2 * k) (hr3 : r ≤ 3 / 5) :
    realPower idealEx55 r = Ideal.span {X 0 ^ k, X 0 * X 1} := by
  refine le_antisymm ?_ ?_
  · rw [realPower_def, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    have hmem : monomial α (1 : ℚ) ∈ realPower idealEx55 r := by
      rw [monomial_one_mem_realPower_iff_of_pos hr]; exact hα
    rw [mem_realPower_idealEx55_iff hr] at hmem
    obtain ⟨h0, h2, _⟩ := hmem
    have ha0 : 1 ≤ α 0 := by
      by_contra h; push Not at h
      have h0' : α 0 = 0 := by omega
      simp [h0'] at h0; linarith
    by_cases ha1 : 1 ≤ α 1
    · have hle : jExp2 1 1 ≤ α := by rw [← jExp2_eta α, jExp2_le_iff]; exact ⟨ha0, ha1⟩
      have h11 : (monomial (jExp2 1 1) (1 : ℚ)) ∈
          Ideal.span ({X 0 ^ k, X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ)) := by
        rw [monomial_jExp2, pow_one, pow_one]; exact Ideal.subset_span (by simp)
      exact monomial_one_mem_of_le hle h11
    · have ha1_0 : α 1 = 0 := by omega
      have ha0_k : k ≤ α 0 := by
        by_contra h; push Not at h
        have hle : (α 0 : ℝ) ≤ (k : ℝ) - 1 := by
          have : α 0 ≤ k - 1 := by omega
          have hcast : ((α 0 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
          rwa [Nat.cast_sub hk1, Nat.cast_one] at hcast
        simp [ha1_0] at h2; linarith
      have hle : jExp2 k 0 ≤ α := by
        rw [← jExp2_eta α, jExp2_le_iff]; exact ⟨ha0_k, Nat.zero_le _⟩
      have hk0 : (monomial (jExp2 k 0) (1 : ℚ)) ∈
          Ideal.span ({X 0 ^ k, X 0 * X 1} : Set (MvPolynomial (Fin 2) ℚ)) := by
        rw [monomial_jExp2, pow_zero, mul_one]; exact Ideal.subset_span (by simp)
      exact monomial_one_mem_of_le hle hk0
  · rw [Ideal.span_le]
    rintro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · change (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ k ∈ realPower idealEx55 r
      rw [← mul_one ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ k), ← pow_zero (X 1),
        ← monomial_jExp2 k 0, mem_realPower_idealEx55_iff hr]
      simp only [jExp2_apply_zero, jExp2_apply_one, Nat.cast_zero, mul_zero, add_zero]
      exact ⟨by linarith, hhi4, hhi5⟩
    · change (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 ∈ realPower idealEx55 r
      rw [← pow_one (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ), ← pow_one (X 1),
        ← monomial_jExp2 1 1, mem_realPower_idealEx55_iff hr]
      simp only [jExp2_apply_zero, jExp2_apply_one, Nat.cast_one]
      exact ⟨by linarith, by linarith, by linarith⟩

theorem realPower_idealEx55_one_third :
    realPower idealEx55 ((1 : ℝ) / 3) = Ideal.span {X 0 ^ 2, X 0 * X 1} :=
  realPower_idealEx55_eq_span_two (by norm_num) 2 (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem realPowerGt_idealEx55_one_third :
    realPowerGt idealEx55 ((1 : ℝ) / 3) = Ideal.span {X 0 ^ 2, X 0 * X 1} := by
  rw [← realPower_idealEx55_one_third]
  by_contra hne
  exact not_isJumpingNumber_idealEx55_one_third
    (isJumpingNumber_iff.mpr ⟨by norm_num, fun heq ↦ hne heq.symm⟩)

theorem realPower_idealEx55_one_half :
    realPower idealEx55 ((1 : ℝ) / 2) = Ideal.span {X 0 ^ 2, X 0 * X 1} :=
  realPower_idealEx55_eq_span_two (by norm_num) 2 (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem realPowerGt_idealEx55_one_half :
    realPowerGt idealEx55 ((1 : ℝ) / 2) = Ideal.span {X 0 ^ 3, X 0 * X 1} := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_Ioc_realPower_eq_realPowerGt idealEx55
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let s : ℝ := min (1 / 2 + δ) (3 / 5)
  have hs_gt : (1 : ℝ) / 2 < s := lt_min (by linarith) (by norm_num)
  have hs_le : s ≤ 1 / 2 + δ := min_le_left _ _
  have hs_le35 : s ≤ 3 / 5 := min_le_right _ _
  rw [← hδ s ⟨hs_gt, hs_le⟩]
  exact realPower_idealEx55_eq_span_two (by linarith) 3 (by omega) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith) hs_le35

end Example55

/-! ### 3. Example 5.10: `(x^9, x^4 y^3, x^2 y^5, y^8)`, semigroups, Eq `(5.4)`, 34 intervals -/

section Example510

/-- The ideal `I₅₁₀ = (x^9, x^4 y^3, x^2 y^5, y^8)` of Example 5.10 in `ℚ[x, y]`. -/
noncomputable def idealEx510 : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 9, X 0 ^ 4 * X 1 ^ 3, X 0 ^ 2 * X 1 ^ 5, X 1 ^ 8}

lemma idealEx510_def :
    idealEx510 = Ideal.span {X 0 ^ 9, X 0 ^ 4 * X 1 ^ 3, X 0 ^ 2 * X 1 ^ 5, X 1 ^ 8} := by rfl

private lemma idealEx510_eq_span_jExp2 :
    idealEx510 = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      ({jExp2 9 0, jExp2 4 3, jExp2 2 5, jExp2 0 8} : Finset (Fin 2 →₀ ℕ))) := by
  rw [idealEx510_def]
  congr 1
  ext f
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, monomial_jExp2, pow_zero, mul_one, one_mul, Set.mem_insert_iff,
    Set.mem_singleton_iff]

lemma isMonomialIdeal_idealEx510 : IsMonomialIdeal idealEx510 := by
  rw [idealEx510_eq_span_jExp2]
  exact isMonomialIdeal_span_monomial_image _

lemma idealEx510_ne_bot : idealEx510 ≠ ⊥ := by
  intro h
  have hmem : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 9 ∈ idealEx510 :=
    Ideal.subset_span (by simp)
  rw [h, Ideal.mem_bot, MvPolynomial.X_pow_eq_monomial] at hmem
  have h1 : (monomial (Finsupp.single (0 : Fin 2) 9) (1 : ℚ)).coeff
      (Finsupp.single (0 : Fin 2) 9) = 0 := by rw [hmem]; simp
  simp at h1

lemma idealEx510_ne_top : idealEx510 ≠ ⊤ := by
  intro h
  have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈ idealEx510 := by rw [h]; exact Submodule.mem_top
  have hle : idealEx510 ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) := by
    rw [idealEx510_def, Ideal.span_le]
    rintro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [RingHom.mem_ker]
  have hev := hle h1
  simp [RingHom.mem_ker] at hev

private lemma minimalMonomialFinset_idealEx510 :
    minimalMonomialFinset idealEx510 = {jExp2 9 0, jExp2 4 3, jExp2 2 5, jExp2 0 8} := by
  rw [← Finset.coe_inj, coe_minimalMonomialFinset]
  symm
  refine (isMonomialIdeal_idealEx510.eq_minimalMonomialExponents_iff).mpr ⟨?_, ?_⟩
  · intro a ha b hb hne hle
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp_all [jExp2_le_iff]
  · simpa using idealEx510_eq_span_jExp2

/-- Facet matrix for `NP(idealEx510)` with rows `(1,0), (3,2), (1,1), (3,5), (0,1)`. -/
def matrixEx510 : Matrix (Fin 5) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 3 | 1, 1 => 2
    | 2, 0 => 1 | 2, 1 => 1
    | 3, 0 => 3 | 3, 1 => 5
    | 4, 0 => 0 | 4, 1 => 1

/-- Right-hand side vector `![0, 16, 7, 27, 0]` for `NP(idealEx510)`. -/
def rhsEx510 : Fin 5 → ℕ :=
  fun i ↦ match i with
    | 0 => 0
    | 1 => 16
    | 2 => 7
    | 3 => 27
    | 4 => 0

private lemma dot_matrixEx510 (i : Fin 5) (x : Fin 2 → ℝ) :
    (fun j ↦ (matrixEx510 i j : ℝ)) ⬝ᵥ x =
      match i with
      | 0 => x 0
      | 1 => 3 * x 0 + 2 * x 1
      | 2 => x 0 + x 1
      | 3 => 3 * x 0 + 5 * x 1
      | 4 => x 1 := by
  fin_cases i <;> simp [matrixEx510, dotProduct, Fin.sum_univ_two]

theorem isNonnegMatrixPresentation_idealEx510 :
    IsNonnegMatrixPresentation idealEx510 matrixEx510 rhsEx510 := by
  rw [isNonnegMatrixPresentation_iff]
  ext x
  refine ⟨fun hx ↦ ⟨newtonPolyhedron_subset_nonnegOrthant idealEx510 hx, fun i ↦ ?_⟩, ?_⟩
  · have hnp_sub : newtonPolytope idealEx510 ⊆
        {y : Fin 2 → ℝ | (rhsEx510 i : ℝ) ≤ (fun j ↦ (matrixEx510 i j : ℝ)) ⬝ᵥ y} := by
      rw [newtonPolytope_def]
      refine convexHull_min ?_ (convex_dot_ge _ _)
      rintro _ ⟨α, hα, rfl⟩
      have hα' : α ∈ minimalMonomialFinset idealEx510 := mem_minimalMonomialFinset_iff.mpr hα
      rw [minimalMonomialFinset_idealEx510] at hα'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hα'
      rcases hα' with rfl | rfl | rfl | rfl <;> fin_cases i <;>
        simp only [Set.mem_ofPred_eq, dot_matrixEx510, rhsEx510, expToReal_apply,
          jExp2_apply_zero, jExp2_apply_one, Nat.cast_zero, Nat.cast_ofNat] <;> norm_num
    obtain ⟨b, hb, hbx⟩ := mem_newtonPolyhedron_iff_exists_le.mp hx
    exact (hnp_sub hb).trans (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hbx j) (Nat.cast_nonneg _))
  · rintro ⟨hx_orth, hAx⟩
    have hx0 : 0 ≤ x 0 := mem_nonnegOrthant_iff.mp hx_orth 0
    have hx1 : 0 ≤ x 1 := mem_nonnegOrthant_iff.mp hx_orth 1
    have h1 := hAx 1; have h2 := hAx 2; have h3 := hAx 3
    rw [dot_matrixEx510] at h1 h2 h3
    simp only [rhsEx510, Nat.cast_ofNat] at h1 h2 h3
    have hv1 : expToReal (jExp2 9 0) ∈ newtonPolytope idealEx510 :=
      expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp
        (by rw [minimalMonomialFinset_idealEx510]; simp))
    have hv2 : expToReal (jExp2 4 3) ∈ newtonPolytope idealEx510 :=
      expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp
        (by rw [minimalMonomialFinset_idealEx510]; simp))
    have hv3 : expToReal (jExp2 2 5) ∈ newtonPolytope idealEx510 :=
      expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp
        (by rw [minimalMonomialFinset_idealEx510]; simp))
    have hv4 : expToReal (jExp2 0 8) ∈ newtonPolytope idealEx510 :=
      expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp
        (by rw [minimalMonomialFinset_idealEx510]; simp))
    rw [mem_newtonPolyhedron_iff_exists_le]
    by_cases hy8 : 8 ≤ x 1
    · refine ⟨expToReal (jExp2 0 8), hv4, fun j ↦ ?_⟩
      fin_cases j <;> simp [jExp2_apply_zero, jExp2_apply_one, hx0, hy8]
    · by_cases hy5 : 5 ≤ x 1
      · let t : ℝ := (x 1 - 5) / 3
        have ht0 : 0 ≤ t := by dsimp [t]; linarith
        have ht1 : t ≤ 1 := by dsimp [t]; linarith
        refine ⟨t • expToReal (jExp2 0 8) + (1 - t) • expToReal (jExp2 2 5),
          (convex_newtonPolytope idealEx510) hv4 hv3 ht0 (sub_nonneg.mpr ht1) (by ring),
          fun j ↦ ?_⟩
        fin_cases j
        · simp [t, jExp2_apply_zero]; linarith
        · simp [t, jExp2_apply_one]; linarith
      · by_cases hy3 : 3 ≤ x 1
        · let t : ℝ := (x 1 - 3) / 2
          have ht0 : 0 ≤ t := by dsimp [t]; linarith
          have ht1 : t ≤ 1 := by dsimp [t]; linarith
          refine ⟨t • expToReal (jExp2 2 5) + (1 - t) • expToReal (jExp2 4 3),
            (convex_newtonPolytope idealEx510) hv3 hv2 ht0 (sub_nonneg.mpr ht1) (by ring),
            fun j ↦ ?_⟩
          fin_cases j
          · simp [t, jExp2_apply_zero]; linarith
          · simp [t, jExp2_apply_one]; linarith
        · let t : ℝ := x 1 / 3
          have ht0 : 0 ≤ t := by dsimp [t]; linarith
          have ht1 : t ≤ 1 := by dsimp [t]; linarith
          refine ⟨t • expToReal (jExp2 4 3) + (1 - t) • expToReal (jExp2 9 0),
            (convex_newtonPolytope idealEx510) hv2 hv1 ht0 (sub_nonneg.mpr ht1) (by ring),
            fun j ↦ ?_⟩
          fin_cases j
          · simp [t, jExp2_apply_zero]; linarith
          · simp [t, jExp2_apply_one]

private lemma mem_realPower_idealEx510_iff {r : ℝ} (hr : 0 < r) {α : Fin 2 →₀ ℕ} :
    monomial α (1 : ℚ) ∈ realPower idealEx510 r ↔
      16 * r ≤ 3 * (α 0 : ℝ) + 2 * (α 1 : ℝ) ∧
        7 * r ≤ (α 0 : ℝ) + (α 1 : ℝ) ∧
        27 * r ≤ 3 * (α 0 : ℝ) + 5 * (α 1 : ℝ) := by
  rw [mem_realPower_iff_of_isNonnegMatrixPresentation isNonnegMatrixPresentation_idealEx510 hr]
  constructor
  · intro h
    have h1 := h 1; have h2 := h 2; have h3 := h 3
    rw [dot_matrixEx510] at h1 h2 h3
    simp only [rhsEx510, expToReal_apply, Nat.cast_ofNat] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩ i
    rw [dot_matrixEx510]
    fin_cases i <;> simp only [rhsEx510, expToReal_apply, Nat.cast_zero, Nat.cast_ofNat, mul_zero]
    · exact Nat.cast_nonneg _
    · linarith
    · linarith
    · linarith
    · exact Nat.cast_nonneg _

theorem semigroupEx510_S2_eq :
    {m : ℕ | ∃ p q : ℕ, 3 * p + 2 * q = m ∧ 7 * m ≤ 16 * (p + q) ∧
        27 * m ≤ 16 * (3 * p + 5 * q)} =
      (AddSubmonoid.closure ({2, 9} : Set ℕ) : Set ℕ) := by
  have h2 : (2 : ℕ) ∈ AddSubmonoid.closure ({2, 9} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have h9 : (9 : ℕ) ∈ AddSubmonoid.closure ({2, 9} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  ext m
  constructor
  · rintro ⟨p, q, hm, h7, _⟩
    have hm_bound : 8 * p ≤ m := by omega
    by_cases hm_even : m % 2 = 0
    · rw [show m = (m / 2) • 2 by rw [smul_eq_mul]; omega]
      exact AddSubmonoid.nsmul_mem _ h2 _
    · have hp0 : p ≠ 0 := by intro hp; subst hp; omega
      have hm9 : 9 ≤ m := by omega
      rw [show m = 9 + ((m - 9) / 2) • 2 by rw [smul_eq_mul]; omega]
      exact AddSubmonoid.add_mem _ h9 (AddSubmonoid.nsmul_mem _ h2 _)
  · intro hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨0, 1, by omega⟩
      · exact ⟨1, 3, by omega⟩
    | zero => exact ⟨0, 0, by omega⟩
    | add x y _ _ hx hy =>
      obtain ⟨p₁, q₁, h1, h2', h3⟩ := hx
      obtain ⟨p₂, q₂, g1, g2, g3⟩ := hy
      exact ⟨p₁ + p₂, q₁ + q₂, by omega, by omega, by omega⟩

theorem semigroupEx510_S3_eq :
    {m : ℕ | ∃ p q : ℕ, p + q = m ∧ 16 * m ≤ 7 * (3 * p + 2 * q) ∧
        27 * m ≤ 7 * (3 * p + 5 * q)} =
      (AddSubmonoid.closure ({2, 3} : Set ℕ) : Set ℕ) := by
  have h2 : (2 : ℕ) ∈ AddSubmonoid.closure ({2, 3} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have h3 : (3 : ℕ) ∈ AddSubmonoid.closure ({2, 3} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  ext m
  constructor
  · rintro ⟨p, q, hm, h16, h27⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact AddSubmonoid.zero_mem _
    · have hm2 : 2 ≤ m := by omega
      by_cases hm_even : m % 2 = 0
      · rw [show m = (m / 2) • 2 by rw [smul_eq_mul]; omega]
        exact AddSubmonoid.nsmul_mem _ h2 _
      · rw [show m = 3 + ((m - 3) / 2) • 2 by rw [smul_eq_mul]; omega]
        exact AddSubmonoid.add_mem _ h3 (AddSubmonoid.nsmul_mem _ h2 _)
  · intro hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨1, 1, by omega⟩
      · exact ⟨1, 2, by omega⟩
    | zero => exact ⟨0, 0, by omega⟩
    | add x y _ _ hx hy =>
      obtain ⟨p₁, q₁, h1, h2', h3'⟩ := hx
      obtain ⟨p₂, q₂, g1, g2, g3⟩ := hy
      exact ⟨p₁ + p₂, q₁ + q₂, by omega, by omega, by omega⟩

theorem semigroupEx510_S4_eq :
    {m : ℕ | ∃ p q : ℕ, 3 * p + 5 * q = m ∧ 16 * m ≤ 27 * (3 * p + 2 * q) ∧
        7 * m ≤ 27 * (p + q)} =
      (AddSubmonoid.closure ({3, 11, 19} : Set ℕ) : Set ℕ) := by
  have h3 : (3 : ℕ) ∈ AddSubmonoid.closure ({3, 11, 19} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have h11 : (11 : ℕ) ∈ AddSubmonoid.closure ({3, 11, 19} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have h19 : (19 : ℕ) ∈ AddSubmonoid.closure ({3, 11, 19} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  ext m
  constructor
  · rintro ⟨p, q, hm, _, h7⟩
    have h4q : 4 * q ≤ 3 * p := by omega
    have hmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · rw [show m = (p + 5 * (q / 3)) • 3 by rw [smul_eq_mul]; omega]
      exact AddSubmonoid.nsmul_mem _ h3 _
    · have hp2 : 2 ≤ p := by omega
      rw [show m = (p - 2 + 5 * (q / 3)) • 3 + 11 by rw [smul_eq_mul]; omega]
      exact AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ h3 _) h11
    · have hp3 : 3 ≤ p := by omega
      rw [show m = (p - 3 + 5 * (q / 3)) • 3 + 19 by rw [smul_eq_mul]; omega]
      exact AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ h3 _) h19
  · intro hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, by omega⟩
      · exact ⟨2, 1, by omega⟩
      · exact ⟨3, 2, by omega⟩
    | zero => exact ⟨0, 0, by omega⟩
    | add x y _ _ hx hy =>
      obtain ⟨p₁, q₁, h1, h2, h3'⟩ := hx
      obtain ⟨p₂, q₂, g1, g2, g3⟩ := hy
      exact ⟨p₁ + p₂, q₁ + q₂, by omega, by omega, by omega⟩

/-- Direct identification of `jumpingFacetSubmonoid matrixEx510 rhsEx510 1` (`S₂`) with `⟨2, 9⟩`.
-/
theorem jumpingFacetSubmonoid_matrixEx510_1_eq :
    jumpingFacetSubmonoid matrixEx510 rhsEx510 1 = AddSubmonoid.closure ({2, 9} : Set ℕ) := by
  ext m
  rw [mem_jumpingFacetSubmonoid_iff, ← SetLike.mem_coe, ← semigroupEx510_S2_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hle⟩
    have h2 := hle 2
    have h3 := hle 3
    simp only [Fin.sum_univ_two, matrixEx510, rhsEx510, Matrix.of_apply] at hx h2 h3
    exact ⟨x 0, x 1, by omega, by omega, by omega⟩
  · rintro ⟨p, q, hm, h7, h27⟩
    refine ⟨![p, q], ?_, fun l ↦ ?_⟩
    · simp [Fin.sum_univ_two, matrixEx510]; omega
    · fin_cases l <;> simp [Fin.sum_univ_two, matrixEx510, rhsEx510] <;> omega

/-- Direct identification of `jumpingFacetSubmonoid matrixEx510 rhsEx510 2` (`S₃`) with `⟨2, 3⟩`.
-/
theorem jumpingFacetSubmonoid_matrixEx510_2_eq :
    jumpingFacetSubmonoid matrixEx510 rhsEx510 2 = AddSubmonoid.closure ({2, 3} : Set ℕ) := by
  ext m
  rw [mem_jumpingFacetSubmonoid_iff, ← SetLike.mem_coe, ← semigroupEx510_S3_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hle⟩
    have h1 := hle 1
    have h3 := hle 3
    simp only [Fin.sum_univ_two, matrixEx510, rhsEx510, Matrix.of_apply] at hx h1 h3
    exact ⟨x 0, x 1, by omega, by omega, by omega⟩
  · rintro ⟨p, q, hm, h16, h27⟩
    refine ⟨![p, q], ?_, fun l ↦ ?_⟩
    · simp [Fin.sum_univ_two, matrixEx510]; omega
    · fin_cases l <;> simp [Fin.sum_univ_two, matrixEx510, rhsEx510] <;> omega

/-- Direct identification of `jumpingFacetSubmonoid matrixEx510 rhsEx510 3` (`S₄`) with
`⟨3, 11, 19⟩`. -/
theorem jumpingFacetSubmonoid_matrixEx510_3_eq :
    jumpingFacetSubmonoid matrixEx510 rhsEx510 3 =
      AddSubmonoid.closure ({3, 11, 19} : Set ℕ) := by
  ext m
  rw [mem_jumpingFacetSubmonoid_iff, ← SetLike.mem_coe, ← semigroupEx510_S4_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hle⟩
    have h1 := hle 1
    have h2 := hle 2
    simp only [Fin.sum_univ_two, matrixEx510, rhsEx510, Matrix.of_apply] at hx h1 h2
    exact ⟨x 0, x 1, by omega, by omega, by omega⟩
  · rintro ⟨p, q, hm, h16, h7⟩
    refine ⟨![p, q], ?_, fun l ↦ ?_⟩
    · simp [Fin.sum_univ_two, matrixEx510]; omega
    · fin_cases l <;> simp [Fin.sum_univ_two, matrixEx510, rhsEx510] <;> omega

private lemma jExp2_mem_newtonFacet_ex510 (i : Fin 5) (a b : ℕ)
    (heq : (fun j ↦ (matrixEx510 i j : ℝ)) ⬝ᵥ expToReal (jExp2 a b) = (rhsEx510 i : ℝ))
    (hle : ∀ j : Fin 5,
      (rhsEx510 j : ℝ) ≤ (fun k ↦ (matrixEx510 j k : ℝ)) ⬝ᵥ expToReal (jExp2 a b)) :
    expToReal (jExp2 a b) ∈ newtonFacet matrixEx510 rhsEx510 i :=
  mem_newtonFacet_iff.mpr ⟨expToReal_nonneg _, heq, hle⟩

private lemma jExp2_2_5_mem_facet1_ex510 :
    expToReal (jExp2 2 5) ∈ newtonFacet matrixEx510 rhsEx510 1 := by
  refine jExp2_mem_newtonFacet_ex510 1 2 5 ?_ fun j ↦ ?_
  · rw [dot_matrixEx510]
    simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one, Nat.cast_ofNat]
    norm_num
  · rw [dot_matrixEx510]
    fin_cases j <;> simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one,
      Nat.cast_zero, Nat.cast_ofNat] <;> norm_num

private lemma jExp2_4_3_mem_facet2_ex510 :
    expToReal (jExp2 4 3) ∈ newtonFacet matrixEx510 rhsEx510 2 := by
  refine jExp2_mem_newtonFacet_ex510 2 4 3 ?_ fun j ↦ ?_
  · rw [dot_matrixEx510]
    simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one, Nat.cast_ofNat]
    norm_num
  · rw [dot_matrixEx510]
    fin_cases j <;> simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one,
      Nat.cast_zero, Nat.cast_ofNat] <;> norm_num

private lemma jExp2_4_3_mem_facet3_ex510 :
    expToReal (jExp2 4 3) ∈ newtonFacet matrixEx510 rhsEx510 3 := by
  refine jExp2_mem_newtonFacet_ex510 3 4 3 ?_ fun j ↦ ?_
  · rw [dot_matrixEx510]
    simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one, Nat.cast_ofNat]
    norm_num
  · rw [dot_matrixEx510]
    fin_cases j <;> simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one,
      Nat.cast_zero, Nat.cast_ofNat] <;> norm_num

/-- Unconditional non-degenerate joint-hypothesis witness on Example 5.10 verifying properness,
nonempty facets, row primitivity, and numerical-semigroup facet row closures. -/
theorem ex510_irredundant_presentation_joint_witness :
    IsMonomialIdeal idealEx510 ∧ idealEx510 ≠ ⊥ ∧ idealEx510 ≠ ⊤ ∧
      IsNonnegMatrixPresentation idealEx510 matrixEx510 rhsEx510 ∧
      (∀ i : Fin 5, (newtonFacet matrixEx510 rhsEx510 i).Nonempty) ∧
      (∀ i : Fin 5, rhsEx510 i ≠ 0 →
        IsPrimitiveRow (matrixEx510 i) (rhsEx510 i) ∧
          (AddSubmonoid.closure (Set.range (matrixEx510 i))).IsNumericalSemigroup) := by
  refine ⟨isMonomialIdeal_idealEx510, idealEx510_ne_bot, idealEx510_ne_top,
    isNonnegMatrixPresentation_idealEx510, fun i ↦ ?_, fun i hci ↦ ?_⟩
  · fin_cases i
    · refine ⟨expToReal (jExp2 0 8), jExp2_mem_newtonFacet_ex510 0 0 8 ?_ fun j ↦ ?_⟩
      · rw [dot_matrixEx510]
        simp [rhsEx510, jExp2_apply_zero]
      · rw [dot_matrixEx510]
        fin_cases j <;> simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one,
          Nat.cast_zero, Nat.cast_ofNat] <;> norm_num
    · exact ⟨expToReal (jExp2 2 5), jExp2_2_5_mem_facet1_ex510⟩
    · exact ⟨expToReal (jExp2 4 3), jExp2_4_3_mem_facet2_ex510⟩
    · exact ⟨expToReal (jExp2 4 3), jExp2_4_3_mem_facet3_ex510⟩
    · refine ⟨expToReal (jExp2 9 0), jExp2_mem_newtonFacet_ex510 4 9 0 ?_ fun j ↦ ?_⟩
      · rw [dot_matrixEx510]
        simp [rhsEx510, jExp2_apply_one]
      · rw [dot_matrixEx510]
        fin_cases j <;> simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one,
          Nat.cast_zero, Nat.cast_ofNat] <;> norm_num
  · fin_cases i
    · simp [rhsEx510] at hci
    · have hprim : IsPrimitiveRow (matrixEx510 1) (rhsEx510 1) := by
        rw [isPrimitiveRow_def, rowFinsetGcd_def]; decide
      exact ⟨hprim, isNumericalSemigroup_closure_row_of_exists_mem_newtonFacet
        hprim ⟨jExp2 2 5, jExp2_2_5_mem_facet1_ex510⟩⟩
    · have hprim : IsPrimitiveRow (matrixEx510 2) (rhsEx510 2) := by
        rw [isPrimitiveRow_def, rowFinsetGcd_def]; decide
      exact ⟨hprim, isNumericalSemigroup_closure_row_of_exists_mem_newtonFacet
        hprim ⟨jExp2 4 3, jExp2_4_3_mem_facet2_ex510⟩⟩
    · have hprim : IsPrimitiveRow (matrixEx510 3) (rhsEx510 3) := by
        rw [isPrimitiveRow_def, rowFinsetGcd_def]; decide
      exact ⟨hprim, isNumericalSemigroup_closure_row_of_exists_mem_newtonFacet
        hprim ⟨jExp2 4 3, jExp2_4_3_mem_facet3_ex510⟩⟩
    · simp [rhsEx510] at hci

private lemma mem_closure_2_9_pos_iff {j : ℕ} (hj : 0 < j) :
    j ∈ AddSubmonoid.closure ({2, 9} : Set ℕ) ↔
      j ∈ ({2, 4, 6} : Finset ℕ) ∨ 8 ≤ j := by
  have h2 : (2 : ℕ) ∈ AddSubmonoid.closure ({2, 9} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have h9 : (9 : ℕ) ∈ AddSubmonoid.closure ({2, 9} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  constructor
  · intro hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> simp
    | zero => omega
    | add x y _ _ hx hy =>
      rcases Nat.eq_zero_or_pos x with rfl | hx_pos
      · simpa using hy (by omega)
      · rcases Nat.eq_zero_or_pos y with rfl | hy_pos
        · simpa using hx (by omega)
        · rcases hx hx_pos with hx' | hx' <;> rcases hy hy_pos with hy' | hy' <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at * <;> omega
  · intro h
    rcases h with h | h8
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact h2
      · rw [show (4 : ℕ) = 2 • 2 by rw [smul_eq_mul]]; exact AddSubmonoid.nsmul_mem _ h2 _
      · rw [show (6 : ℕ) = 3 • 2 by rw [smul_eq_mul]]; exact AddSubmonoid.nsmul_mem _ h2 _
    · by_cases hev : j % 2 = 0
      · rw [show j = (j / 2) • 2 by rw [smul_eq_mul]; omega]; exact AddSubmonoid.nsmul_mem _ h2 _
      · rw [show j = 9 + ((j - 9) / 2) • 2 by rw [smul_eq_mul]; omega]
        exact AddSubmonoid.add_mem _ h9 (AddSubmonoid.nsmul_mem _ h2 _)

private lemma mem_closure_2_3_pos_iff {i : ℕ} (hi : 0 < i) :
    i ∈ AddSubmonoid.closure ({2, 3} : Set ℕ) ↔ 2 ≤ i := by
  have h2 : (2 : ℕ) ∈ AddSubmonoid.closure ({2, 3} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have h3 : (3 : ℕ) ∈ AddSubmonoid.closure ({2, 3} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  constructor
  · intro hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> omega
    | zero => omega
    | add x y _ _ hx hy =>
      rcases Nat.eq_zero_or_pos x with rfl | hx_pos
      · simpa using hy (by omega)
      · rcases Nat.eq_zero_or_pos y with rfl | hy_pos
        · simpa using hx (by omega)
        · have := hx hx_pos; have := hy hy_pos; omega
  · intro h2i
    by_cases hev : i % 2 = 0
    · rw [show i = (i / 2) • 2 by rw [smul_eq_mul]; omega]; exact AddSubmonoid.nsmul_mem _ h2 _
    · rw [show i = 3 + ((i - 3) / 2) • 2 by rw [smul_eq_mul]; omega]
      exact AddSubmonoid.add_mem _ h3 (AddSubmonoid.nsmul_mem _ h2 _)

private lemma mem_closure_3_11_19_pos_iff {k : ℕ} (hk : 0 < k) :
    k ∈ AddSubmonoid.closure ({3, 11, 19} : Set ℕ) ↔
      k ∈ ({3, 6, 9, 11, 12, 14, 15} : Finset ℕ) ∨ 17 ≤ k := by
  have h3 : (3 : ℕ) ∈ AddSubmonoid.closure ({3, 11, 19} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have h11 : (11 : ℕ) ∈ AddSubmonoid.closure ({3, 11, 19} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have h19 : (19 : ℕ) ∈ AddSubmonoid.closure ({3, 11, 19} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  constructor
  · intro hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> simp
    | zero => omega
    | add x y _ _ hx hy =>
      rcases Nat.eq_zero_or_pos x with rfl | hx_pos
      · simpa using hy (by omega)
      · rcases Nat.eq_zero_or_pos y with rfl | hy_pos
        · simpa using hx (by omega)
        · rcases hx hx_pos with hx' | hx' <;> rcases hy hy_pos with hy' | hy' <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at * <;> omega
  · intro h
    rcases h with h | h17
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3
      · rw [show (6 : ℕ) = 2 • 3 by rw [smul_eq_mul]]; exact AddSubmonoid.nsmul_mem _ h3 _
      · rw [show (9 : ℕ) = 3 • 3 by rw [smul_eq_mul]]; exact AddSubmonoid.nsmul_mem _ h3 _
      · exact h11
      · rw [show (12 : ℕ) = 4 • 3 by rw [smul_eq_mul]]; exact AddSubmonoid.nsmul_mem _ h3 _
      · rw [show (14 : ℕ) = 3 + 11 by omega]; exact AddSubmonoid.add_mem _ h3 h11
      · rw [show (15 : ℕ) = 5 • 3 by rw [smul_eq_mul]]; exact AddSubmonoid.nsmul_mem _ h3 _
    · have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · rw [show k = (k / 3) • 3 by rw [smul_eq_mul]; omega]; exact AddSubmonoid.nsmul_mem _ h3 _
      · have hk19 : 19 ≤ k := by omega
        rw [show k = ((k - 19) / 3) • 3 + 19 by rw [smul_eq_mul]; omega]
        exact AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ h3 _) h19
      · rw [show k = ((k - 11) / 3) • 3 + 11 by rw [smul_eq_mul]; omega]
        exact AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ h3 _) h11

/-- Equation `(5.4)` (`\label{eq:jump}`): exact description of `jumpingNumbers idealEx510`. -/
theorem jumpingNumbers_idealEx510 :
    jumpingNumbers idealEx510 =
      ({0} : Set ℝ) ∪
        ((fun i : ℕ ↦ (i : ℝ) / 7) '' {i | 2 ≤ i}) ∪
        ((fun j : ℕ ↦ (j : ℝ) / 16) '' {j | j ∈ ({2, 4, 6} : Finset ℕ) ∨ 8 ≤ j}) ∪
        ((fun k : ℕ ↦ (k : ℝ) / 27) ''
          {k | k ∈ ({3, 6, 9, 11, 12, 14, 15} : Finset ℕ) ∨ 17 ≤ k}) := by
  ext r
  rw [mem_jumpingNumbers_iff]
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro hr_jump
    rw [isJumpingNumber_iff] at hr_jump
    rcases hr_jump.1.eq_or_lt with rfl | hr_pos
    · left; left; left; rfl
    · rw [← isJumpingNumber_iff,
        isJumpingNumber_iff_exists_facet_eq_of_pos isNonnegMatrixPresentation_idealEx510 hr_pos]
        at hr_jump
      obtain ⟨idx, hidx, α, heq, hle⟩ := hr_jump
      rw [dot_matrixEx510] at heq
      fin_cases idx
      · simp [rhsEx510] at hidx
      · simp only [rhsEx510, expToReal_apply, Nat.cast_ofNat] at heq
        have h2 := hle 2 (by decide); have h3 := hle 3 (by decide)
        rw [dot_matrixEx510] at h2 h3
        simp only [rhsEx510, expToReal_apply, Nat.cast_ofNat] at h2 h3
        let j : ℕ := 3 * α 0 + 2 * α 1
        have hj_eq : (j : ℝ) = 16 * r := by dsimp [j]; push_cast; linarith
        have hj_pos : 0 < j := by exact_mod_cast (by linarith : (0 : ℝ) < j)
        have hj_S2 : j ∈ (AddSubmonoid.closure ({2, 9} : Set ℕ) : Set ℕ) := by
          rw [← semigroupEx510_S2_eq]
          exact ⟨α 0, α 1, rfl,
            by exact_mod_cast (by linarith : 7 * (3 * (α 0 : ℝ) + 2 * α 1) ≤ 16 * (α 0 + α 1)),
            by exact_mod_cast
              (by linarith : 27 * (3 * (α 0 : ℝ) + 2 * α 1) ≤ 16 * (3 * α 0 + 5 * α 1))⟩
        left; right; exact ⟨j, (mem_closure_2_9_pos_iff hj_pos).mp hj_S2, by linarith⟩
      · simp only [rhsEx510, expToReal_apply, Nat.cast_ofNat] at heq
        have h1 := hle 1 (by decide); have h3 := hle 3 (by decide)
        rw [dot_matrixEx510] at h1 h3
        simp only [rhsEx510, expToReal_apply, Nat.cast_ofNat] at h1 h3
        let i : ℕ := α 0 + α 1
        have hi_eq : (i : ℝ) = 7 * r := by dsimp [i]; push_cast; linarith
        have hi_pos : 0 < i := by exact_mod_cast (by linarith : (0 : ℝ) < i)
        have hi_S3 : i ∈ (AddSubmonoid.closure ({2, 3} : Set ℕ) : Set ℕ) := by
          rw [← semigroupEx510_S3_eq]
          exact ⟨α 0, α 1, rfl,
            by exact_mod_cast (by linarith : 16 * ((α 0 : ℝ) + α 1) ≤ 7 * (3 * α 0 + 2 * α 1)),
            by exact_mod_cast (by linarith : 27 * ((α 0 : ℝ) + α 1) ≤ 7 * (3 * α 0 + 5 * α 1))⟩
        left; left; right; exact ⟨i, (mem_closure_2_3_pos_iff hi_pos).mp hi_S3, by linarith⟩
      · simp only [rhsEx510, expToReal_apply, Nat.cast_ofNat] at heq
        have h1 := hle 1 (by decide); have h2 := hle 2 (by decide)
        rw [dot_matrixEx510] at h1 h2
        simp only [rhsEx510, expToReal_apply, Nat.cast_ofNat] at h1 h2
        let k : ℕ := 3 * α 0 + 5 * α 1
        have hk_eq : (k : ℝ) = 27 * r := by dsimp [k]; push_cast; linarith
        have hk_pos : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
        have hk_S4 : k ∈ (AddSubmonoid.closure ({3, 11, 19} : Set ℕ) : Set ℕ) := by
          rw [← semigroupEx510_S4_eq]
          exact ⟨α 0, α 1, rfl,
            by exact_mod_cast
              (by linarith : 16 * (3 * (α 0 : ℝ) + 5 * α 1) ≤ 27 * (3 * α 0 + 2 * α 1)),
            by exact_mod_cast (by linarith : 7 * (3 * (α 0 : ℝ) + 5 * α 1) ≤ 27 * (α 0 + α 1))⟩
        right; exact ⟨k, (mem_closure_3_11_19_pos_iff hk_pos).mp hk_S4, by linarith⟩
      · simp [rhsEx510] at hidx
  · rintro (((rfl | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨k, hk, rfl⟩)
    · exact zero_mem_jumpingNumbers isMonomialIdeal_idealEx510 idealEx510_ne_bot idealEx510_ne_top
    · have hi_S3 : i ∈ (AddSubmonoid.closure ({2, 3} : Set ℕ) : Set ℕ) :=
        (mem_closure_2_3_pos_iff (by omega)).mpr hi
      rw [← semigroupEx510_S3_eq] at hi_S3
      obtain ⟨p, q, hpq, h16, h27⟩ := hi_S3
      rw [isJumpingNumber_iff_exists_facet_eq_of_pos isNonnegMatrixPresentation_idealEx510
        (by positivity : (0 : ℝ) < (i : ℝ) / 7)]
      refine ⟨2, by simp [rhsEx510], jExp2 p q, ?_, fun l hl ↦ ?_⟩
      · rw [dot_matrixEx510]
        simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one, Nat.cast_ofNat]
        rw [div_mul_cancel₀ _ (by norm_num)]
        exact_mod_cast hpq
      · rw [dot_matrixEx510]
        fin_cases l <;> simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one,
          Nat.cast_zero, Nat.cast_ofNat, mul_zero]
        · exact Nat.cast_nonneg _
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
          exact_mod_cast (by omega : i * 16 ≤ (3 * p + 2 * q) * 7)
        · exact absurd rfl hl
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
          exact_mod_cast (by omega : i * 27 ≤ (3 * p + 5 * q) * 7)
        · exact Nat.cast_nonneg _
    · have hj_pos : 0 < j := by
        rcases hj with hj | hj <;> [simp only [Finset.mem_insert, Finset.mem_singleton] at hj;
          skip] <;> omega
      have hj_S2 : j ∈ (AddSubmonoid.closure ({2, 9} : Set ℕ) : Set ℕ) :=
        (mem_closure_2_9_pos_iff hj_pos).mpr hj
      rw [← semigroupEx510_S2_eq] at hj_S2
      obtain ⟨p, q, hpq, h7, h27⟩ := hj_S2
      rw [isJumpingNumber_iff_exists_facet_eq_of_pos isNonnegMatrixPresentation_idealEx510
        (by positivity : (0 : ℝ) < (j : ℝ) / 16)]
      refine ⟨1, by simp [rhsEx510], jExp2 p q, ?_, fun l hl ↦ ?_⟩
      · rw [dot_matrixEx510]
        simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one, Nat.cast_ofNat]
        rw [div_mul_cancel₀ _ (by norm_num)]
        exact_mod_cast hpq
      · rw [dot_matrixEx510]
        fin_cases l <;> simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one,
          Nat.cast_zero, Nat.cast_ofNat, mul_zero]
        · exact Nat.cast_nonneg _
        · exact absurd rfl hl
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
          exact_mod_cast (by omega : j * 7 ≤ (p + q) * 16)
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
          exact_mod_cast (by omega : j * 27 ≤ (3 * p + 5 * q) * 16)
        · exact Nat.cast_nonneg _
    · have hk_pos : 0 < k := by
        rcases hk with hk | hk <;> [simp only [Finset.mem_insert, Finset.mem_singleton] at hk;
          skip] <;> omega
      have hk_S4 : k ∈ (AddSubmonoid.closure ({3, 11, 19} : Set ℕ) : Set ℕ) :=
        (mem_closure_3_11_19_pos_iff hk_pos).mpr hk
      rw [← semigroupEx510_S4_eq] at hk_S4
      obtain ⟨p, q, hpq, h16, h7⟩ := hk_S4
      rw [isJumpingNumber_iff_exists_facet_eq_of_pos isNonnegMatrixPresentation_idealEx510
        (by positivity : (0 : ℝ) < (k : ℝ) / 27)]
      refine ⟨3, by simp [rhsEx510], jExp2 p q, ?_, fun l hl ↦ ?_⟩
      · rw [dot_matrixEx510]
        simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one, Nat.cast_ofNat]
        rw [div_mul_cancel₀ _ (by norm_num)]
        exact_mod_cast hpq
      · rw [dot_matrixEx510]
        fin_cases l <;> simp only [rhsEx510, expToReal_apply, jExp2_apply_zero, jExp2_apply_one,
          Nat.cast_zero, Nat.cast_ofNat, mul_zero]
        · exact Nat.cast_nonneg _
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
          exact_mod_cast (by omega : k * 16 ≤ (3 * p + 2 * q) * 27)
        · rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
          exact_mod_cast (by omega : k * 7 ≤ (p + q) * 27)
        · exact absurd rfl hl
        · exact Nat.cast_nonneg _

private def jumpsEx510Pairs : Finset (ℕ × ℕ) :=
  {(1, 9), (1, 8), (2, 9), (1, 4), (2, 7), (1, 3), (3, 8), (11, 27), (3, 7),
   (4, 9), (1, 2), (14, 27), (5, 9), (9, 16), (4, 7), (5, 8), (17, 27), (2, 3),
   (11, 16), (19, 27), (5, 7), (20, 27), (3, 4), (7, 9), (13, 16), (22, 27),
   (23, 27), (6, 7), (7, 8), (8, 9), (25, 27), (15, 16), (26, 27), (1, 1)}

private lemma isJumpingNumber_ex510_imp_mem_jumps {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hjump : IsJumpingNumber idealEx510 u) :
    ∃ q ∈ jumpsEx510Pairs, 0 < q.2 ∧ (q.1 : ℝ) / q.2 = u := by
  have hu_mem : u ∈ jumpingNumbers idealEx510 := mem_jumpingNumbers_iff.mpr hjump
  rw [jumpingNumbers_idealEx510] at hu_mem
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq] at hu_mem
  rcases hu_mem with (((rfl | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨k, hk, rfl⟩)
  · exact absurd rfl hu0.ne'
  · have hi7 : i ≤ 7 := by exact_mod_cast (by linarith : (i : ℝ) ≤ 7)
    have hdec : ∀ x : Fin 8, 2 ≤ x.1 →
        ∃ q ∈ jumpsEx510Pairs, 0 < q.2 ∧ q.1 * 7 = x.1 * q.2 := by decide
    obtain ⟨q, hq_mem, hq_pos, hq_mul⟩ := hdec ⟨i, by omega⟩ hi
    refine ⟨q, hq_mem, hq_pos, ?_⟩
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hq_pos.ne') (by norm_num)]; exact_mod_cast hq_mul
  · have hj16 : j ≤ 16 := by exact_mod_cast (by linarith : (j : ℝ) ≤ 16)
    have hdec : ∀ x : Fin 17, (x.1 ∈ ({2, 4, 6} : Finset ℕ) ∨ 8 ≤ x.1) →
        ∃ q ∈ jumpsEx510Pairs, 0 < q.2 ∧ q.1 * 16 = x.1 * q.2 := by decide
    obtain ⟨q, hq_mem, hq_pos, hq_mul⟩ := hdec ⟨j, by omega⟩ hj
    refine ⟨q, hq_mem, hq_pos, ?_⟩
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hq_pos.ne') (by norm_num)]; exact_mod_cast hq_mul
  · have hk27 : k ≤ 27 := by exact_mod_cast (by linarith : (k : ℝ) ≤ 27)
    have hdec : ∀ x : Fin 28,
        (x.1 ∈ ({3, 6, 9, 11, 12, 14, 15} : Finset ℕ) ∨ 17 ≤ x.1) →
        ∃ q ∈ jumpsEx510Pairs, 0 < q.2 ∧ q.1 * 27 = x.1 * q.2 := by decide
    obtain ⟨q, hq_mem, hq_pos, hq_mul⟩ := hdec ⟨k, by omega⟩ hk
    refine ⟨q, hq_mem, hq_pos, ?_⟩
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hq_pos.ne') (by norm_num)]; exact_mod_cast hq_mul

private lemma realPower_ex510_eqOn_Ioc_of_box (an ad bn bd : ℕ) (G : Finset (ℕ × ℕ))
    (hcond : 0 < ad ∧ 0 < bd ∧ an * bd < bn * ad ∧ bn ≤ bd ∧
      (∀ g ∈ G, 16 * bn ≤ (3 * g.1 + 2 * g.2) * bd ∧ 7 * bn ≤ (g.1 + g.2) * bd ∧
        27 * bn ≤ (3 * g.1 + 5 * g.2) * bd) ∧
      (∀ p : Fin 10 × Fin 9,
        (16 * bn ≤ (3 * p.1.1 + 2 * p.2.1) * bd ∧ 7 * bn ≤ (p.1.1 + p.2.1) * bd ∧
          27 * bn ≤ (3 * p.1.1 + 5 * p.2.1) * bd) →
        ∃ g ∈ G, g.1 ≤ p.1.1 ∧ g.2 ≤ p.2.1) ∧
      (∃ p₀ < 10, (p₀, 0) ∈ G) ∧ (∃ q₀ < 9, (0, q₀) ∈ G) ∧
      (∀ q ∈ jumpsEx510Pairs, ¬ (an * q.2 < q.1 * ad ∧ q.1 * bd < bn * q.2)))
    {r : ℝ} (hr : r ∈ Set.Ioc ((an : ℝ) / ad) ((bn : ℝ) / bd)) :
    realPower idealEx510 r =
      Ideal.span ((fun p : ℕ × ℕ ↦ X 0 ^ p.1 * X 1 ^ p.2) '' (G : Set (ℕ × ℕ))) := by
  obtain ⟨had, hbd, hab, hb1, hG, hbox, ⟨p₀, hp₀_lt, hp₀_mem⟩, ⟨q₀, hq₀_lt, hq₀_mem⟩, hno⟩ :=
    hcond
  have hadR : (0 : ℝ) < ad := Nat.cast_pos.mpr had
  have hbdR : (0 : ℝ) < bd := Nat.cast_pos.mpr hbd
  have ha_nonneg : (0 : ℝ) ≤ (an : ℝ) / ad := by positivity
  have habR : (an : ℝ) / ad < (bn : ℝ) / bd := by
    rw [div_lt_div_iff₀ hadR hbdR]; exact_mod_cast hab
  have hb_pos : (0 : ℝ) < (bn : ℝ) / bd := ha_nonneg.trans_lt habR
  have hb_le1 : (bn : ℝ) / bd ≤ 1 := by rw [div_le_one hbdR]; exact_mod_cast hb1
  have hno_jump : ∀ u : ℝ, (an : ℝ) / ad < u → u < (bn : ℝ) / bd →
      ¬ IsJumpingNumber idealEx510 u := by
    intro u hau hub hjump
    obtain ⟨q, hq_mem, hq_pos, rfl⟩ :=
      isJumpingNumber_ex510_imp_mem_jumps (ha_nonneg.trans_lt hau) (hub.le.trans hb_le1) hjump
    have hq_posR : (0 : ℝ) < q.2 := Nat.cast_pos.mpr hq_pos
    rw [div_lt_div_iff₀ hadR hq_posR] at hau
    rw [div_lt_div_iff₀ hq_posR hbdR] at hub
    exact hno q hq_mem ⟨by exact_mod_cast hau, by exact_mod_cast hub⟩
  rw [realPower_eqOn_Ioc_of_no_jumpingNumbers idealEx510 ha_nonneg habR hno_jump r hr]
  refine le_antisymm ?_ ?_
  · rw [realPower_def, Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    have hmem : monomial α (1 : ℚ) ∈ realPower idealEx510 ((bn : ℝ) / bd) := by
      rw [monomial_one_mem_realPower_iff_of_pos hb_pos]; exact hα
    rw [mem_realPower_idealEx510_iff hb_pos] at hmem
    obtain ⟨h1, h2, h3⟩ := hmem
    by_cases hp : p₀ ≤ α 0
    · exact monomial_one_mem_of_le
        (by rw [← jExp2_eta α, jExp2_le_iff]; exact ⟨hp, Nat.zero_le _⟩)
        (by rw [monomial_jExp2, pow_zero, mul_one]; exact Ideal.subset_span ⟨_, hp₀_mem, by simp⟩)
    · by_cases hq : q₀ ≤ α 1
      · exact monomial_one_mem_of_le
          (by rw [← jExp2_eta α, jExp2_le_iff]; exact ⟨Nat.zero_le _, hq⟩)
          (by rw [monomial_jExp2, pow_zero, one_mul]
              exact Ideal.subset_span ⟨_, hq₀_mem, by simp⟩)
      · have hcast : ∀ m l : ℕ, (m : ℝ) * ((bn : ℝ) / bd) ≤ l → m * bn ≤ l * bd := fun m l h ↦ by
          exact_mod_cast (by
            have hm := mul_le_mul_of_nonneg_right h hbdR.le
            rwa [mul_assoc, div_mul_cancel₀ _ hbdR.ne'] at hm : (m * bn : ℝ) ≤ l * bd)
        obtain ⟨g, hg_mem, hg1, hg2⟩ := hbox (⟨α 0, by omega⟩, ⟨α 1, by omega⟩)
          ⟨hcast 16 (3 * α 0 + 2 * α 1) (by push_cast; linarith),
           hcast 7 (α 0 + α 1) (by push_cast; linarith),
           hcast 27 (3 * α 0 + 5 * α 1) (by push_cast; linarith)⟩
        exact monomial_one_mem_of_le
          (by rw [← jExp2_eta α, jExp2_le_iff]; exact ⟨hg1, hg2⟩)
          (by rw [monomial_jExp2]; exact Ideal.subset_span ⟨g, hg_mem, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    change (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ g.1 * X 1 ^ g.2 ∈
      realPower idealEx510 ((bn : ℝ) / bd)
    rw [← monomial_jExp2 g.1 g.2, mem_realPower_idealEx510_iff hb_pos]
    simp only [jExp2_apply_zero, jExp2_apply_one]
    obtain ⟨h1n, h2n, h3n⟩ := hG g hg
    refine ⟨?_, ?_, ?_⟩ <;> rw [mul_div_assoc', div_le_iff₀ hbdR]
    · exact_mod_cast h1n
    · exact_mod_cast h2n
    · exact_mod_cast h3n

private abbrev ex510Box := @realPower_ex510_eqOn_Ioc_of_box

theorem realPower_ex510_Ioc_01 :
    ∀ r ∈ Set.Ioc (0 : ℝ) (1 / 9), realPower idealEx510 r = Ideal.span {X 1, X 0} := fun r hr ↦
  (ex510Box 0 1 1 9 {(0, 1), (1, 0)} (by decide) (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_02 :
    ∀ r ∈ Set.Ioc ((1 : ℝ) / 9) (1 / 8),
      realPower idealEx510 r = Ideal.span {X 1, X 0 ^ 2} := fun r hr ↦
  (ex510Box 1 9 1 8 {(0, 1), (2, 0)} (by decide) (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_03 :
    ∀ r ∈ Set.Ioc ((1 : ℝ) / 8) (2 / 9),
      realPower idealEx510 r = Ideal.span {X 1 ^ 2, X 0 * X 1, X 0 ^ 2} := fun r hr ↦
  (ex510Box 1 8 2 9 {(0, 2), (1, 1), (2, 0)} (by decide) (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_04 :
    ∀ r ∈ Set.Ioc ((2 : ℝ) / 9) (1 / 4),
      realPower idealEx510 r = Ideal.span {X 1 ^ 2, X 0 * X 1, X 0 ^ 3} := fun r hr ↦
  (ex510Box 2 9 1 4 {(0, 2), (1, 1), (3, 0)} (by decide) (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_05 :
    ∀ r ∈ Set.Ioc ((1 : ℝ) / 4) (2 / 7),
      realPower idealEx510 r = Ideal.span {X 1 ^ 3, X 0 * X 1, X 0 ^ 3} := fun r hr ↦
  (ex510Box 1 4 2 7 {(0, 3), (1, 1), (3, 0)} (by decide) (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_06 :
    ∀ r ∈ Set.Ioc ((2 : ℝ) / 7) (1 / 3),
      realPower idealEx510 r = Ideal.span {X 1 ^ 3, X 0 * X 1 ^ 2, X 0 ^ 2 * X 1, X 0 ^ 3} :=
  fun r hr ↦ (ex510Box 2 7 1 3 {(0, 3), (1, 2), (2, 1), (3, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_07 :
    ∀ r ∈ Set.Ioc ((1 : ℝ) / 3) (3 / 8),
      realPower idealEx510 r = Ideal.span {X 1 ^ 3, X 0 * X 1 ^ 2, X 0 ^ 2 * X 1, X 0 ^ 4} :=
  fun r hr ↦ (ex510Box 1 3 3 8 {(0, 3), (1, 2), (2, 1), (4, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_08 :
    ∀ r ∈ Set.Ioc ((3 : ℝ) / 8) (11 / 27),
      realPower idealEx510 r = Ideal.span {X 1 ^ 4, X 0 * X 1 ^ 2, X 0 ^ 2 * X 1, X 0 ^ 4} :=
  fun r hr ↦ (ex510Box 3 8 11 27 {(0, 4), (1, 2), (2, 1), (4, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_09 :
    ∀ r ∈ Set.Ioc ((11 : ℝ) / 27) (3 / 7),
      realPower idealEx510 r = Ideal.span {X 1 ^ 4, X 0 * X 1 ^ 2, X 0 ^ 3 * X 1, X 0 ^ 4} :=
  fun r hr ↦ (ex510Box 11 27 3 7 {(0, 4), (1, 2), (3, 1), (4, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_10 :
    ∀ r ∈ Set.Ioc ((3 : ℝ) / 7) (4 / 9),
      realPower idealEx510 r =
        Ideal.span {X 1 ^ 4, X 0 * X 1 ^ 3, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 3 * X 1, X 0 ^ 4} :=
  fun r hr ↦ (ex510Box 3 7 4 9 {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_11 :
    ∀ r ∈ Set.Ioc ((4 : ℝ) / 9) (1 / 2),
      realPower idealEx510 r =
        Ideal.span {X 1 ^ 4, X 0 * X 1 ^ 3, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 3 * X 1, X 0 ^ 5} :=
  fun r hr ↦ (ex510Box 4 9 1 2 {(0, 4), (1, 3), (2, 2), (3, 1), (5, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_12 :
    ∀ r ∈ Set.Ioc ((1 : ℝ) / 2) (14 / 27),
      realPower idealEx510 r =
        Ideal.span {X 1 ^ 5, X 0 * X 1 ^ 3, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 3 * X 1, X 0 ^ 5} :=
  fun r hr ↦ (ex510Box 1 2 14 27 {(0, 5), (1, 3), (2, 2), (3, 1), (5, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_13 :
    ∀ r ∈ Set.Ioc ((14 : ℝ) / 27) (5 / 9),
      realPower idealEx510 r =
        Ideal.span {X 1 ^ 5, X 0 * X 1 ^ 3, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 4 * X 1, X 0 ^ 5} :=
  fun r hr ↦ (ex510Box 14 27 5 9 {(0, 5), (1, 3), (2, 2), (4, 1), (5, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_14 :
    ∀ r ∈ Set.Ioc ((5 : ℝ) / 9) (9 / 16),
      realPower idealEx510 r =
        Ideal.span {X 1 ^ 5, X 0 * X 1 ^ 3, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 4 * X 1, X 0 ^ 6} :=
  fun r hr ↦ (ex510Box 5 9 9 16 {(0, 5), (1, 3), (2, 2), (4, 1), (6, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_15 :
    ∀ r ∈ Set.Ioc ((9 : ℝ) / 16) (4 / 7),
      realPower idealEx510 r =
        Ideal.span {X 1 ^ 5, X 0 * X 1 ^ 4, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 4 * X 1, X 0 ^ 6} :=
  fun r hr ↦ (ex510Box 9 16 4 7 {(0, 5), (1, 4), (2, 2), (4, 1), (6, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_16 :
    ∀ r ∈ Set.Ioc ((4 : ℝ) / 7) (5 / 8), realPower idealEx510 r = Ideal.span
      {X 1 ^ 5, X 0 * X 1 ^ 4, X 0 ^ 2 * X 1 ^ 3, X 0 ^ 3 * X 1 ^ 2, X 0 ^ 4 * X 1, X 0 ^ 6} :=
  fun r hr ↦ (ex510Box 4 7 5 8 {(0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (6, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_17 :
    ∀ r ∈ Set.Ioc ((5 : ℝ) / 8) (17 / 27), realPower idealEx510 r = Ideal.span
      {X 1 ^ 6, X 0 * X 1 ^ 4, X 0 ^ 2 * X 1 ^ 3, X 0 ^ 3 * X 1 ^ 2, X 0 ^ 4 * X 1, X 0 ^ 6} :=
  fun r hr ↦ (ex510Box 5 8 17 27 {(0, 6), (1, 4), (2, 3), (3, 2), (4, 1), (6, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_18 :
    ∀ r ∈ Set.Ioc ((17 : ℝ) / 27) (2 / 3), realPower idealEx510 r = Ideal.span
      {X 1 ^ 6, X 0 * X 1 ^ 4, X 0 ^ 2 * X 1 ^ 3, X 0 ^ 3 * X 1 ^ 2, X 0 ^ 5 * X 1, X 0 ^ 6} :=
  fun r hr ↦ (ex510Box 17 27 2 3 {(0, 6), (1, 4), (2, 3), (3, 2), (5, 1), (6, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_19 :
    ∀ r ∈ Set.Ioc ((2 : ℝ) / 3) (11 / 16), realPower idealEx510 r = Ideal.span
      {X 1 ^ 6, X 0 * X 1 ^ 4, X 0 ^ 2 * X 1 ^ 3, X 0 ^ 3 * X 1 ^ 2, X 0 ^ 5 * X 1, X 0 ^ 7} :=
  fun r hr ↦ (ex510Box 2 3 11 16 {(0, 6), (1, 4), (2, 3), (3, 2), (5, 1), (7, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_20 :
    ∀ r ∈ Set.Ioc ((11 : ℝ) / 16) (19 / 27), realPower idealEx510 r = Ideal.span
      {X 1 ^ 6, X 0 * X 1 ^ 5, X 0 ^ 2 * X 1 ^ 3, X 0 ^ 3 * X 1 ^ 2, X 0 ^ 5 * X 1, X 0 ^ 7} :=
  fun r hr ↦ (ex510Box 11 16 19 27 {(0, 6), (1, 5), (2, 3), (3, 2), (5, 1), (7, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_21 :
    ∀ r ∈ Set.Ioc ((19 : ℝ) / 27) (5 / 7), realPower idealEx510 r = Ideal.span
      {X 1 ^ 6, X 0 * X 1 ^ 5, X 0 ^ 2 * X 1 ^ 3, X 0 ^ 4 * X 1 ^ 2, X 0 ^ 5 * X 1, X 0 ^ 7} :=
  fun r hr ↦ (ex510Box 19 27 5 7 {(0, 6), (1, 5), (2, 3), (4, 2), (5, 1), (7, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_22 :
    ∀ r ∈ Set.Ioc ((5 : ℝ) / 7) (20 / 27),
      realPower idealEx510 r = Ideal.span {X 1 ^ 6, X 0 * X 1 ^ 5, X 0 ^ 2 * X 1 ^ 4,
        X 0 ^ 3 * X 1 ^ 3, X 0 ^ 4 * X 1 ^ 2, X 0 ^ 5 * X 1, X 0 ^ 7} := fun r hr ↦
  (ex510Box 5 7 20 27 {(0, 6), (1, 5), (2, 4), (3, 3), (4, 2), (5, 1), (7, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_23 :
    ∀ r ∈ Set.Ioc ((20 : ℝ) / 27) (3 / 4),
      realPower idealEx510 r = Ideal.span {X 1 ^ 6, X 0 * X 1 ^ 5, X 0 ^ 2 * X 1 ^ 4,
        X 0 ^ 3 * X 1 ^ 3, X 0 ^ 4 * X 1 ^ 2, X 0 ^ 6 * X 1, X 0 ^ 7} := fun r hr ↦
  (ex510Box 20 27 3 4 {(0, 6), (1, 5), (2, 4), (3, 3), (4, 2), (6, 1), (7, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_24 :
    ∀ r ∈ Set.Ioc ((3 : ℝ) / 4) (7 / 9),
      realPower idealEx510 r = Ideal.span {X 1 ^ 7, X 0 * X 1 ^ 5, X 0 ^ 2 * X 1 ^ 4,
        X 0 ^ 3 * X 1 ^ 3, X 0 ^ 4 * X 1 ^ 2, X 0 ^ 6 * X 1, X 0 ^ 7} := fun r hr ↦
  (ex510Box 3 4 7 9 {(0, 7), (1, 5), (2, 4), (3, 3), (4, 2), (6, 1), (7, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_25 :
    ∀ r ∈ Set.Ioc ((7 : ℝ) / 9) (13 / 16),
      realPower idealEx510 r = Ideal.span {X 1 ^ 7, X 0 * X 1 ^ 5, X 0 ^ 2 * X 1 ^ 4,
        X 0 ^ 3 * X 1 ^ 3, X 0 ^ 4 * X 1 ^ 2, X 0 ^ 6 * X 1, X 0 ^ 8} := fun r hr ↦
  (ex510Box 7 9 13 16 {(0, 7), (1, 5), (2, 4), (3, 3), (4, 2), (6, 1), (8, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_26 :
    ∀ r ∈ Set.Ioc ((13 : ℝ) / 16) (22 / 27),
      realPower idealEx510 r = Ideal.span {X 1 ^ 7, X 0 * X 1 ^ 6, X 0 ^ 2 * X 1 ^ 4,
        X 0 ^ 3 * X 1 ^ 3, X 0 ^ 4 * X 1 ^ 2, X 0 ^ 6 * X 1, X 0 ^ 8} := fun r hr ↦
  (ex510Box 13 16 22 27 {(0, 7), (1, 6), (2, 4), (3, 3), (4, 2), (6, 1), (8, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_27 :
    ∀ r ∈ Set.Ioc ((22 : ℝ) / 27) (23 / 27),
      realPower idealEx510 r = Ideal.span {X 1 ^ 7, X 0 * X 1 ^ 6, X 0 ^ 2 * X 1 ^ 4,
        X 0 ^ 3 * X 1 ^ 3, X 0 ^ 5 * X 1 ^ 2, X 0 ^ 6 * X 1, X 0 ^ 8} := fun r hr ↦
  (ex510Box 22 27 23 27 {(0, 7), (1, 6), (2, 4), (3, 3), (5, 2), (6, 1), (8, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_28 :
    ∀ r ∈ Set.Ioc ((23 : ℝ) / 27) (6 / 7),
      realPower idealEx510 r = Ideal.span {X 1 ^ 7, X 0 * X 1 ^ 6, X 0 ^ 2 * X 1 ^ 4,
        X 0 ^ 3 * X 1 ^ 3, X 0 ^ 5 * X 1 ^ 2, X 0 ^ 7 * X 1, X 0 ^ 8} := fun r hr ↦
  (ex510Box 23 27 6 7 {(0, 7), (1, 6), (2, 4), (3, 3), (5, 2), (7, 1), (8, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_29 :
    ∀ r ∈ Set.Ioc ((6 : ℝ) / 7) (7 / 8),
      realPower idealEx510 r = Ideal.span {X 1 ^ 7, X 0 * X 1 ^ 6, X 0 ^ 2 * X 1 ^ 5,
        X 0 ^ 3 * X 1 ^ 4, X 0 ^ 4 * X 1 ^ 3, X 0 ^ 5 * X 1 ^ 2, X 0 ^ 7 * X 1, X 0 ^ 8} :=
  fun r hr ↦ (ex510Box 6 7 7 8
    {(0, 7), (1, 6), (2, 5), (3, 4), (4, 3), (5, 2), (7, 1), (8, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_30 :
    ∀ r ∈ Set.Ioc ((7 : ℝ) / 8) (8 / 9),
      realPower idealEx510 r = Ideal.span {X 1 ^ 8, X 0 * X 1 ^ 6, X 0 ^ 2 * X 1 ^ 5,
        X 0 ^ 3 * X 1 ^ 4, X 0 ^ 4 * X 1 ^ 3, X 0 ^ 5 * X 1 ^ 2, X 0 ^ 7 * X 1, X 0 ^ 8} :=
  fun r hr ↦ (ex510Box 7 8 8 9
    {(0, 8), (1, 6), (2, 5), (3, 4), (4, 3), (5, 2), (7, 1), (8, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_31 :
    ∀ r ∈ Set.Ioc ((8 : ℝ) / 9) (25 / 27),
      realPower idealEx510 r = Ideal.span {X 1 ^ 8, X 0 * X 1 ^ 6, X 0 ^ 2 * X 1 ^ 5,
        X 0 ^ 3 * X 1 ^ 4, X 0 ^ 4 * X 1 ^ 3, X 0 ^ 5 * X 1 ^ 2, X 0 ^ 7 * X 1, X 0 ^ 9} :=
  fun r hr ↦ (ex510Box 8 9 25 27
    {(0, 8), (1, 6), (2, 5), (3, 4), (4, 3), (5, 2), (7, 1), (9, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_32 :
    ∀ r ∈ Set.Ioc ((25 : ℝ) / 27) (15 / 16),
      realPower idealEx510 r = Ideal.span {X 1 ^ 8, X 0 * X 1 ^ 6, X 0 ^ 2 * X 1 ^ 5,
        X 0 ^ 3 * X 1 ^ 4, X 0 ^ 4 * X 1 ^ 3, X 0 ^ 6 * X 1 ^ 2, X 0 ^ 7 * X 1, X 0 ^ 9} :=
  fun r hr ↦ (ex510Box 25 27 15 16
    {(0, 8), (1, 6), (2, 5), (3, 4), (4, 3), (6, 2), (7, 1), (9, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_33 :
    ∀ r ∈ Set.Ioc ((15 : ℝ) / 16) (26 / 27),
      realPower idealEx510 r = Ideal.span {X 1 ^ 8, X 0 * X 1 ^ 7, X 0 ^ 2 * X 1 ^ 5,
        X 0 ^ 3 * X 1 ^ 4, X 0 ^ 4 * X 1 ^ 3, X 0 ^ 6 * X 1 ^ 2, X 0 ^ 7 * X 1, X 0 ^ 9} :=
  fun r hr ↦ (ex510Box 15 16 26 27
    {(0, 8), (1, 7), (2, 5), (3, 4), (4, 3), (6, 2), (7, 1), (9, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

theorem realPower_ex510_Ioc_34 :
    ∀ r ∈ Set.Ioc ((26 : ℝ) / 27) 1,
      realPower idealEx510 r = Ideal.span {X 1 ^ 8, X 0 * X 1 ^ 7, X 0 ^ 2 * X 1 ^ 5,
        X 0 ^ 3 * X 1 ^ 4, X 0 ^ 4 * X 1 ^ 3, X 0 ^ 6 * X 1 ^ 2, X 0 ^ 8 * X 1, X 0 ^ 9} :=
  fun r hr ↦ (ex510Box 26 27 1 1
    {(0, 8), (1, 7), (2, 5), (3, 4), (4, 3), (6, 2), (8, 1), (9, 0)} (by decide)
    (by simpa using hr)).trans (by simp)

end Example510

end Papers.arxiv_2101_10462
