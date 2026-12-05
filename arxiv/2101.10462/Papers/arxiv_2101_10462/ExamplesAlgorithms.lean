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

public import Papers.arxiv_2101_10462.MinkowskiAlgorithm
public import Papers.arxiv_2101_10462.PolyhedralFacets
public import Papers.arxiv_2101_10462.StaircaseAlgorithm

import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Worked Algorithmic Examples for Real Powers of Monomial Ideals

This module formalizes the 2-dimensional worked algorithmic examples in Section 4 of
Dongre–Drabkin–Lim–Partida–Roy–Ruff–Seceleanu–Tang (`arXiv:2101.10462`) under standard Lean
axioms: Examples 4.3, 4.7, 4.8, and 4.9 on `I = (x y^5, x^2 y^2, x^4 y)` at `r = 4 / 3`
(see `ExamplesStaircase3D` for Example 4.10 in `ℚ[x, y, z]`).

## Main declarations

- `idealEx43`, `isNonnegMatrixPresentation_idealEx43`, `minimalMonomialFinset_idealEx43`:
  ideal `(x y^5, x^2 y^2, x^4 y)`, its minimal generators, and irredundant facet presentation.
- `minkowskiGeneratorExponents_idealEx43`, `realPower_idealEx43_four_thirds`,
  `minimalMonomialFinset_realPower_idealEx43_four_thirds`: Example 4.3 (`minkowskiRegion` lattice
  points, ideal identity, and minimal generators).
- `hyperrectGeneratorExponents_idealEx43`, `not_subset_minkowskiRegion_hyperrect_idealEx43`,
  `not_subset_hyperrect_minkowskiRegion_idealEx43`,
  `minimalMonomialFinset_realPower_subset_minkowski_inter_hyperrect`,
  `exp2_34_mem_minkowski_inter_hyperrect_and_not_mem_minimal_idealEx43`,
  `minimalMonomialFinset_realPower_ssubset_minkowski_inter_hyperrect_idealEx43`: Example 4.7,
  incomparability of `C(I, 4/3)` and `hype(I, 4/3)`, and strict containment of `G(\ov{I^r})`.
- `improvedHyperrectGeneratorExponents_idealEx43`: Example 4.8 (Algorithm 3 output).
- `staircaseStartPoints_idealEx43`, `staircasePath_idealEx43`, `staircaseIntPath_idealEx43`,
  `staircaseExtPath_idealEx43`, `staircaseGeneratorExponents_idealEx43`: Example 4.9 (Algorithm 4
  starting point, traversal paths, and output on `I₄₃`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.10462`):
- Example 4.3 (`\label{ex:Minkowski}`, `fig:mink-alg-2`), Example 4.7 (`fig:hyperrect-alg-2`
  left), incomparability remark (`main.tex:814-817`), Example 4.8 (`fig:hyperrect-alg-2` right),
  and Example 4.9 (`fig:stair-alg-2`).

## Formalization notes

In Example 4.3 (`main.tex:553`), the prose omits `x^5 y^4` from the list of 14 monomials
generating `(x y^5, x^2 y^2, x^4 y)^{4/3}`, whereas `(5, 4)` appears in `fig:mink-alg-2`; both
sets generate the same ideal since `x^4 y^2 ∣ x^5 y^4`.
-/

public section

namespace Papers.arxiv_2101_10462

open MvPolynomial
open scoped Pointwise Matrix BigOperators

/-! ### 1. Coordinate exponent helpers -/

section Helpers

/-- Exponent vector `(a, b) : Fin 2 →₀ ℕ`. -/
noncomputable def exp2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

lemma exp2_def (a b : ℕ) : exp2 a b = Finsupp.single 0 a + Finsupp.single 1 b := by rfl

@[simp]
lemma exp2_apply_zero (a b : ℕ) : exp2 a b 0 = a := by simp [exp2]

@[simp]
lemma exp2_apply_one (a b : ℕ) : exp2 a b 1 = b := by simp [exp2]

lemma exp2_eq_iff {a b c d : ℕ} : exp2 a b = exp2 c d ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h,
    by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

lemma exp2_le_iff {a b c d : ℕ} : exp2 a b ≤ exp2 c d ↔ a ≤ c ∧ b ≤ d := by
  rw [Finsupp.le_def]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
    fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> simpa⟩

lemma exp2_eta (α : Fin 2 →₀ ℕ) : exp2 (α 0) (α 1) = α := by ext i; fin_cases i <;> simp

lemma monomial_exp2 (a b : ℕ) : monomial (exp2 a b) (1 : ℚ) = X 0 ^ a * X 1 ^ b := by
  rw [exp2_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

lemma expToReal_exp2 (a b : ℕ) : expToReal (exp2 a b) = ![(a : ℝ), (b : ℝ)] := by
  ext i; fin_cases i <;> simp

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma np_subset_of_matrix {d m : ℕ} {I : Ideal (MvPolynomial (Fin d) ℚ)}
    (A : Matrix (Fin m) (Fin d) ℕ) (c : Fin m → ℕ)
    (hmin : ∀ α ∈ minimalMonomialFinset I, ∀ i : Fin m, c i ≤ ∑ j : Fin d, A i j * α j)
    {x : Fin d → ℝ} (hx : x ∈ newtonPolyhedron I) :
    x ∈ nonnegOrthant d ∧ ∀ i : Fin m, (c i : ℝ) ≤ (fun j ↦ (A i j : ℝ)) ⬝ᵥ x := by
  refine ⟨newtonPolyhedron_subset_nonnegOrthant I hx, fun i ↦ ?_⟩
  have hconv : Convex ℝ {y : Fin d → ℝ | (c i : ℝ) ≤ (fun j ↦ (A i j : ℝ)) ⬝ᵥ y} := by
    intro u hu v hv a b ha hb hab
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc (c i : ℝ) = a * (c i : ℝ) + b * (c i : ℝ) := by rw [← add_mul, hab, one_mul]
      _ ≤ a * ((fun j ↦ (A i j : ℝ)) ⬝ᵥ u) + b * ((fun j ↦ (A i j : ℝ)) ⬝ᵥ v) :=
          add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
  have hnp_sub : newtonPolytope I ⊆
      {y : Fin d → ℝ | (c i : ℝ) ≤ (fun j ↦ (A i j : ℝ)) ⬝ᵥ y} := by
    rw [newtonPolytope_def]; refine convexHull_min ?_ hconv
    rintro _ ⟨α, hα, rfl⟩
    rw [Set.mem_ofPred_eq, dotProduct]; simp only [expToReal_apply]
    exact_mod_cast hmin α (mem_minimalMonomialFinset_iff.mpr hα) i
  obtain ⟨b, hb, hbx⟩ := mem_newtonPolyhedron_iff_exists_le.mp hx
  exact (hnp_sub hb).trans (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hbx j) (Nat.cast_nonneg _))

end Helpers

/-! ### 2. Example 4.3, 4.7, 4.8, 4.9: `(x y^5, x^2 y^2, x^4 y)` at `r = 4 / 3` -/

section Ex43Setup

/-- The ideal `I₄₃ = (x y^5, x^2 y^2, x^4 y)` in `ℚ[x, y]`. -/
noncomputable def idealEx43 : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 * X 1 ^ 5, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 4 * X 1}

lemma idealEx43_def :
    idealEx43 = Ideal.span {X 0 * X 1 ^ 5, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 4 * X 1} := by rfl

lemma idealEx43_eq_span_exp2 :
    idealEx43 = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      ({exp2 1 5, exp2 2 2, exp2 4 1} : Finset (Fin 2 →₀ ℕ))) := by
  rw [idealEx43_def]; congr 1; ext f
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, monomial_exp2, pow_one, Set.mem_insert_iff, Set.mem_singleton_iff]

lemma isMonomialIdeal_idealEx43 : IsMonomialIdeal idealEx43 := by
  rw [idealEx43_eq_span_exp2]; exact isMonomialIdeal_span_monomial_image _

lemma idealEx43_ne_bot : idealEx43 ≠ ⊥ := by
  intro h
  have hmem : X 0 * X 1 ^ 5 ∈ idealEx43 := Ideal.subset_span (by simp)
  rw [h, Ideal.mem_bot, ← pow_one (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ),
    ← monomial_exp2 1 5] at hmem
  have h1 : (monomial (exp2 1 5) (1 : ℚ)).coeff (exp2 1 5) = 0 := by rw [hmem]; simp
  simp at h1

theorem minimalMonomialFinset_idealEx43 :
    minimalMonomialFinset idealEx43 = {exp2 1 5, exp2 2 2, exp2 4 1} := by
  rw [← Finset.coe_inj, coe_minimalMonomialFinset]; symm
  refine (isMonomialIdeal_idealEx43.eq_minimalMonomialExponents_iff).mpr ⟨?_, ?_⟩
  · intro a ha b hb _ _
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp_all [exp2_le_iff]
  · simpa using idealEx43_eq_span_exp2

/-- The irredundant `4 × 2` facet matrix for `NP(idealEx43)`. -/
def matrixEx43 : Matrix (Fin 4) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
    | 2, 0 => 3 | 2, 1 => 1 | 3, 0 => 1 | 3, 1 => 2

/-- The irredundant facet right-hand side vector `![1, 1, 8, 6]` for `NP(idealEx43)`. -/
def rhsEx43 : Fin 4 → ℕ :=
  fun i ↦ match i with | 0 => 1 | 1 => 1 | 2 => 8 | 3 => 6

lemma dot_matrixEx43 (i : Fin 4) (x : Fin 2 → ℝ) :
    (fun j ↦ (matrixEx43 i j : ℝ)) ⬝ᵥ x =
      match i with | 0 => x 0 | 1 => x 1 | 2 => 3 * x 0 + x 1 | 3 => x 0 + 2 * x 1 := by
  fin_cases i <;> simp [matrixEx43, dotProduct, Fin.sum_univ_two]

lemma isNonnegMatrixPresentation_idealEx43 :
    IsNonnegMatrixPresentation idealEx43 matrixEx43 rhsEx43 := by
  rw [isNonnegMatrixPresentation_iff]; ext x
  refine ⟨fun hx ↦ np_subset_of_matrix matrixEx43 rhsEx43 (fun α hα i ↦ ?_) hx, ?_⟩
  · rw [minimalMonomialFinset_idealEx43] at hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl <;> fin_cases i <;>
      simp [matrixEx43, rhsEx43, Fin.sum_univ_two]
  · rintro ⟨_, hAx⟩
    have h0 := hAx 0; have h1 := hAx 1; have h2 := hAx 2; have h3 := hAx 3
    simp only [dot_matrixEx43, rhsEx43, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3
    have hv : ∀ a b, exp2 a b ∈ minimalMonomialFinset idealEx43 →
        expToReal (exp2 a b) ∈ newtonPolytope idealEx43 := fun a b h ↦
      expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp h)
    have hv1 := hv 1 5 (by rw [minimalMonomialFinset_idealEx43]; simp)
    have hv2 := hv 2 2 (by rw [minimalMonomialFinset_idealEx43]; simp)
    have hv3 := hv 4 1 (by rw [minimalMonomialFinset_idealEx43]; simp)
    rw [mem_newtonPolyhedron_iff_exists_le]
    by_cases hy5 : 5 ≤ x 1
    · exact ⟨expToReal (exp2 1 5), hv1, fun j ↦ by fin_cases j <;> simp [h0, hy5]⟩
    · by_cases hy2 : 2 ≤ x 1
      · refine ⟨((x 1 - 2) / 3) • expToReal (exp2 1 5) +
            (1 - (x 1 - 2) / 3) • expToReal (exp2 2 2),
          (convex_newtonPolytope idealEx43) hv1 hv2 (by linarith) (by linarith) (by ring),
          fun j ↦ by fin_cases j <;> simp <;> linarith⟩
      · refine ⟨(x 1 - 1) • expToReal (exp2 2 2) + (1 - (x 1 - 1)) • expToReal (exp2 4 1),
          (convex_newtonPolytope idealEx43) hv2 hv3 (by linarith) (by linarith) (by ring),
          fun j ↦ by fin_cases j <;> simp <;> linarith⟩

lemma mem_smul_newtonPolyhedron_idealEx43_four_thirds {x : Fin 2 → ℝ} :
    x ∈ ((4 : ℝ) / 3) • newtonPolyhedron idealEx43 ↔
      4 / 3 ≤ x 0 ∧ 4 / 3 ≤ x 1 ∧ 32 / 3 ≤ 3 * x 0 + x 1 ∧ 8 ≤ x 0 + 2 * x 1 := by
  rw [mem_smul_newtonPolyhedron_iff_of_isNonnegMatrixPresentation
    isNonnegMatrixPresentation_idealEx43 (by norm_num : (0 : ℝ) < 4 / 3)]
  constructor
  · rintro ⟨_, hAx⟩
    have h0 := hAx 0; have h1 := hAx 1; have h2 := hAx 2; have h3 := hAx 3
    simp only [dot_matrixEx43, rhsEx43, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨mem_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i <;> simp <;> linarith,
      fun i ↦ ?_⟩
    fin_cases i <;> simp only [dot_matrixEx43, rhsEx43, Nat.cast_one, Nat.cast_ofNat] <;> linarith

end Ex43Setup

/-! ### 3. Example 4.3: Minkowski algorithm on `I₄₃` at `r = 4 / 3` -/

section Example43

private lemma mem_minkowskiRegion_idealEx43_of {a b t₁ t₂ t₃ u₀ u₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (htsum : t₁ + t₂ + t₃ = 1)
    (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) (husum : u₀ + u₁ ≤ 5 / 3)
    (ha : (4 : ℝ) / 3 * (t₁ + 2 * t₂ + 4 * t₃) + u₀ = a)
    (hb : (4 : ℝ) / 3 * (5 * t₁ + 2 * t₂ + t₃) + u₁ = b) :
    ![a, b] ∈ minkowskiRegion idealEx43 4 3 := by
  have hv : ∀ p q, exp2 p q ∈ minimalMonomialFinset idealEx43 →
      expToReal (exp2 p q) ∈ newtonPolytope idealEx43 := fun p q h ↦
    expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp h)
  have hv1 := hv 1 5 (by rw [minimalMonomialFinset_idealEx43]; simp)
  have hv2 := hv 2 2 (by rw [minimalMonomialFinset_idealEx43]; simp)
  have hv3 := hv 4 1 (by rw [minimalMonomialFinset_idealEx43]; simp)
  have hz_np : t₁ • expToReal (exp2 1 5) + t₂ • expToReal (exp2 2 2) +
      t₃ • expToReal (exp2 4 1) ∈ newtonPolytope idealEx43 := by
    by_cases h12 : t₁ + t₂ = 0
    · simpa [show t₁ = 0 by linarith, show t₂ = 0 by linarith, show t₃ = 1 by linarith] using hv3
    · have h12_pos : 0 < t₁ + t₂ := lt_of_le_of_ne (add_nonneg ht₁ ht₂) (Ne.symm h12)
      let w := (t₁ / (t₁ + t₂)) • expToReal (exp2 1 5) +
        (t₂ / (t₁ + t₂)) • expToReal (exp2 2 2)
      have hw : w ∈ newtonPolytope idealEx43 :=
        (convex_newtonPolytope idealEx43) hv1 hv2 (div_nonneg ht₁ h12_pos.le)
          (div_nonneg ht₂ h12_pos.le) (by field_simp [h12])
      have hcomb : t₁ • expToReal (exp2 1 5) + t₂ • expToReal (exp2 2 2) +
          t₃ • expToReal (exp2 4 1) = (t₁ + t₂) • w + t₃ • expToReal (exp2 4 1) := by
        ext i; simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [h12]
      rw [hcomb]; exact (convex_newtonPolytope idealEx43) hw hv3 h12_pos.le ht₃ htsum
  let u : Fin 2 → ℝ := ![(3 / 5) * u₀, (3 / 5) * u₁]
  have hu : u ∈ unitSimplex 2 := by
    rw [mem_unitSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases fin2_eq i with rfl | rfl <;> dsimp [u] <;> positivity
    · rw [Fin.sum_univ_two]; dsimp [u]; linarith
  have hd_eq : ((2 : ℕ) : ℝ) - 1 / ((3 : ℕ) : ℝ) = 5 / 3 := by norm_num
  rw [mem_minkowskiRegion_iff, Set.mem_add]
  refine ⟨(((4 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) •
      (t₁ • expToReal (exp2 1 5) + t₂ • expToReal (exp2 2 2) + t₃ • expToReal (exp2 4 1)),
    Set.mem_smul_set.mpr ⟨_, hz_np, rfl⟩,
    (((2 : ℕ) : ℝ) - 1 / ((3 : ℕ) : ℝ)) • u,
    Set.mem_smul_set.mpr ⟨u, hu, rfl⟩, ?_⟩
  rw [hd_eq]; ext i
  rcases fin2_eq i with rfl | rfl <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, expToReal_apply, exp2_apply_zero,
      exp2_apply_one, u, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one,
      Nat.cast_ofNat] <;> linarith

private lemma exp2_mem_ex43 (a b : ℕ) (t₁ t₂ t₃ u₀ u₁ : ℝ)
    (h : 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ 0 ≤ t₃ ∧ t₁ + t₂ + t₃ = 1 ∧ 0 ≤ u₀ ∧ 0 ≤ u₁ ∧ u₀ + u₁ ≤ 5 / 3 ∧
      (4 : ℝ) / 3 * (t₁ + 2 * t₂ + 4 * t₃) + u₀ = a ∧
      (4 : ℝ) / 3 * (5 * t₁ + 2 * t₂ + t₃) + u₁ = b) :
    expToReal (exp2 a b) ∈ minkowskiRegion idealEx43 4 3 := by
  rw [expToReal_exp2]
  exact mem_minkowskiRegion_idealEx43_of h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2

private lemma minkowskiRegion_idealEx43_upper_bounds {x : Fin 2 → ℝ}
    (hx : x ∈ minkowskiRegion idealEx43 4 3) :
    4 * x 0 + 3 * x 1 ≤ 32 ∧ x 0 + x 1 ≤ 29 / 3 := by
  rw [minkowskiRegion_def, Set.mem_add] at hx
  obtain ⟨_, ⟨z, hz, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩ := hx
  rw [mem_unitSimplex_iff, Fin.sum_univ_two] at hu
  have hz_bnd : 4 * z 0 + 3 * z 1 ≤ 19 ∧ z 0 + z 1 ≤ 6 := by
    let S : Set (Fin 2 → ℝ) := {y | 4 * y 0 + 3 * y 1 ≤ 19 ∧ y 0 + y 1 ≤ 6}
    have hconv : Convex ℝ S := fun p hp q hq a b ha hb hab ↦ by
      rw [Set.mem_ofPred_eq] at hp hq ⊢; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩
    have hsub : newtonPolytope idealEx43 ⊆ S := by
      rw [newtonPolytope_def]; refine convexHull_min ?_ hconv
      rintro _ ⟨α, hα, rfl⟩
      have hα' : α ∈ minimalMonomialFinset idealEx43 := mem_minimalMonomialFinset_iff.mpr hα
      rw [minimalMonomialFinset_idealEx43] at hα'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hα'
      rcases hα' with rfl | rfl | rfl <;>
        simp only [S, Set.mem_ofPred_eq, expToReal_apply, exp2_apply_zero, exp2_apply_one,
          Nat.cast_one, Nat.cast_ofNat] <;> constructor <;> norm_num
    exact hsub hz
  have hu0 := hu.1 0; have hu1 := hu.1 1; have husum := hu.2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat]
  exact ⟨by nlinarith [hz_bnd.1], by nlinarith [hz_bnd.2]⟩

/-- The 15 lattice exponent vectors returned by Algorithm 1 (Minkowski algorithm) on
`idealEx43 = (x y^5, x^2 y^2, x^4 y)` at `r = 4 / 3` (`fig:mink-alg-2`). -/
def minkowskiEx43Points : Finset (ℕ × ℕ) :=
  {(2, 5), (2, 6), (2, 7), (3, 3), (3, 4), (3, 5), (3, 6),
   (4, 2), (4, 3), (4, 4), (4, 5), (5, 2), (5, 3), (5, 4), (6, 2)}

theorem minkowskiGeneratorExponents_idealEx43 :
    minkowskiGeneratorExponents idealEx43 4 3 =
      minkowskiEx43Points.image (fun p ↦ exp2 p.1 p.2) := by
  ext α
  rw [mem_minkowskiGeneratorExponents_iff, Finset.mem_image]
  constructor
  · intro hα
    have hNP := minkowskiRegion_subset_smul_newtonPolyhedron (by omega : 0 < 2)
      (by omega : 0 < 4) (by omega : 0 < 3) hα
    have hlo := mem_smul_newtonPolyhedron_idealEx43_four_thirds.mp (by simpa using hNP)
    have hhi := minkowskiRegion_idealEx43_upper_bounds hα
    simp only [expToReal_apply] at hlo hhi
    have ha0 : 2 ≤ α 0 := by
      by_contra h; linarith [hlo.1, (by exact_mod_cast (by omega : α 0 ≤ 1) : (α 0 : ℝ) ≤ 1)]
    have hb0 : 2 ≤ α 1 := by
      by_contra h; linarith [hlo.2.1, (by exact_mod_cast (by omega : α 1 ≤ 1) : (α 1 : ℝ) ≤ 1)]
    have h3ab : 11 ≤ 3 * α 0 + α 1 := by
      by_contra h
      have t : ((3 * α 0 + α 1 : ℕ) : ℝ) ≤ 10 := by
        exact_mod_cast (by omega : 3 * α 0 + α 1 ≤ 10)
      push_cast at t; linarith [hlo.2.2.1]
    have ha2b : 8 ≤ α 0 + 2 * α 1 :=
      Nat.cast_le (α := ℝ).mp (by push_cast; linarith [hlo.2.2.2])
    have h4a3b : 4 * α 0 + 3 * α 1 ≤ 32 :=
      Nat.cast_le (α := ℝ).mp (by push_cast; linarith [hhi.1])
    have hab9 : α 0 + α 1 ≤ 9 := by
      by_contra h
      have t : (10 : ℝ) ≤ ((α 0 + α 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ α 0 + α 1)
      push_cast at t; linarith [hhi.2]
    have hdec : ∀ p : Fin 8 × Fin 8,
        (2 ≤ p.1.1 ∧ 2 ≤ p.2.1 ∧ 11 ≤ 3 * p.1.1 + p.2.1 ∧ 8 ≤ p.1.1 + 2 * p.2.1 ∧
          4 * p.1.1 + 3 * p.2.1 ≤ 32 ∧ p.1.1 + p.2.1 ≤ 9) →
        (p.1.1, p.2.1) ∈ minkowskiEx43Points := by decide
    exact ⟨(α 0, α 1),
      hdec (⟨α 0, by omega⟩, ⟨α 1, by omega⟩) ⟨ha0, hb0, h3ab, ha2b, h4a3b, hab9⟩, exp2_eta α⟩
  · rintro ⟨⟨a, b⟩, hmem, rfl⟩
    simp only [minkowskiEx43Points, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact exp2_mem_ex43 _ _ (1/2) (1/2) 0 0 (1/3) (by norm_num)
    · exact exp2_mem_ex43 _ _ (3/4) (1/4) 0 (1/3) (1/3) (by norm_num)
    · exact exp2_mem_ex43 _ _ 1 0 0 (2/3) (1/3) (by norm_num)
    · exact exp2_mem_ex43 _ _ 0 1 0 (1/3) (1/3) (by norm_num)
    · exact exp2_mem_ex43 _ _ (1/4) (3/4) 0 (2/3) (1/3) (by norm_num)
    · exact exp2_mem_ex43 _ _ (1/2) (1/2) 0 1 (1/3) (by norm_num)
    · exact exp2_mem_ex43 _ _ (3/4) (1/4) 0 (4/3) (1/3) (by norm_num)
    · exact exp2_mem_ex43 _ _ 0 (1/2) (1/2) 0 0 (by norm_num)
    · exact exp2_mem_ex43 _ _ 0 1 0 (4/3) (1/3) (by norm_num)
    · exact exp2_mem_ex43 _ _ (1/4) (1/2) (1/4) 1 (2/3) (by norm_num)
    · exact exp2_mem_ex43 _ _ (1/2) 0 (1/2) (2/3) 1 (by norm_num)
    · exact exp2_mem_ex43 _ _ 0 (1/4) (3/4) (1/3) (1/3) (by norm_num)
    · exact exp2_mem_ex43 _ _ (1/4) 0 (3/4) (2/3) (1/3) (by norm_num)
    · exact exp2_mem_ex43 _ _ (1/2) 0 (1/2) (5/3) 0 (by norm_num)
    · exact exp2_mem_ex43 _ _ 0 0 1 (2/3) (2/3) (by norm_num)

theorem card_minkowskiGeneratorExponents_idealEx43 :
    (minkowskiGeneratorExponents idealEx43 4 3).card = 15 := by
  rw [minkowskiGeneratorExponents_idealEx43, Finset.card_image_of_injective]
  · decide
  · intro p₁ p₂ hp; ext <;> simp [exp2_eq_iff] at hp <;> tauto

theorem realPower_idealEx43_four_thirds :
    realPower idealEx43 ((4 : ℝ) / 3) =
      Ideal.span {X 0 ^ 2 * X 1 ^ 5, X 0 ^ 2 * X 1 ^ 6, X 0 ^ 2 * X 1 ^ 7,
        X 0 ^ 3 * X 1 ^ 3, X 0 ^ 3 * X 1 ^ 4, X 0 ^ 3 * X 1 ^ 5, X 0 ^ 3 * X 1 ^ 6,
        X 0 ^ 4 * X 1 ^ 2, X 0 ^ 4 * X 1 ^ 3, X 0 ^ 4 * X 1 ^ 4, X 0 ^ 4 * X 1 ^ 5,
        X 0 ^ 5 * X 1 ^ 2, X 0 ^ 5 * X 1 ^ 3, X 0 ^ 6 * X 1 ^ 2} := by
  have h15 : realPower idealEx43 ((4 : ℝ) / 3) =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        ((minkowskiEx43Points.image (fun p ↦ exp2 p.1 p.2) : Finset (Fin 2 →₀ ℕ)) :
          Set (Fin 2 →₀ ℕ))) := by
    rw [← minkowskiGeneratorExponents_idealEx43, ← coe_minkowskiGenerators,
      ideal_span_minkowskiGenerators_eq_realPower (by omega : 0 < 2) isMonomialIdeal_idealEx43 4
        (by omega : 0 < 3)]
    norm_num
  rw [h15]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]; rintro _ ⟨α, hα, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hα
    rcases hα with ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only; rw [monomial_exp2]
    simp only [minkowskiEx43Points, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | solve
        | refine Ideal.subset_span ?_
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
      | rw [show (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 5 * X 1 ^ 4 =
            (X 0 * X 1 ^ 2) * (X 0 ^ 4 * X 1 ^ 2) by ring]
        exact Ideal.mul_mem_left _ _ <| Ideal.subset_span (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])
  · have hmem15 : ∀ a b, (a, b) ∈ minkowskiEx43Points →
        (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ a * X 1 ^ b ∈ Ideal.span
          ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
            ((minkowskiEx43Points.image (fun p ↦ exp2 p.1 p.2) :
              Finset (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ))) :=
      fun a b h ↦ Ideal.subset_span ⟨exp2 a b,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ h), monomial_exp2 a b⟩
    rw [Ideal.span_le]; rintro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
    all_goals exact hmem15 _ _ (by decide)

theorem minimalMonomialFinset_realPower_idealEx43_four_thirds :
    minimalMonomialFinset (realPower idealEx43 ((4 : ℝ) / 3)) =
      {exp2 2 5, exp2 3 3, exp2 4 2} := by
  rw [← Finset.coe_inj, coe_minimalMonomialFinset]; symm
  refine ((isMonomialIdeal_realPower idealEx43 ((4 : ℝ) / 3)).eq_minimalMonomialExponents_iff).mpr
      ⟨?_, ?_⟩
  · intro a ha b hb _ _
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all [exp2_le_iff]
  · rw [realPower_idealEx43_four_thirds]
    let S := Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      (({exp2 2 5, exp2 3 3, exp2 4 2} : Finset (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ)))
    have hmem : ∀ a b, (a, b) ∈ ({(2, 5), (3, 3), (4, 2)} : Finset (ℕ × ℕ)) →
        (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ a * X 1 ^ b ∈ S := fun a b hab ↦
      Ideal.subset_span ⟨exp2 a b, by simpa [exp2_eq_iff] using hab, monomial_exp2 a b⟩
    have h25 := hmem 2 5 (by simp); have h33 := hmem 3 3 (by simp); have h42 := hmem 4 2 (by simp)
    have mul_eq : ∀ {p q : MvPolynomial (Fin 2) ℚ},
        p ∈ S → ∀ k, q = k * p → q ∈ S := fun hp k e ↦ e ▸ Ideal.mul_mem_left _ k hp
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]; rintro f hf
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl
      · exact h25
      · exact mul_eq h25 (X 1) (by ring)
      · exact mul_eq h25 (X 1 ^ 2) (by ring)
      · exact h33
      · exact mul_eq h33 (X 1) (by ring)
      · exact mul_eq h33 (X 1 ^ 2) (by ring)
      · exact mul_eq h33 (X 1 ^ 3) (by ring)
      · exact h42
      · exact mul_eq h42 (X 1) (by ring)
      · exact mul_eq h42 (X 1 ^ 2) (by ring)
      · exact mul_eq h42 (X 1 ^ 3) (by ring)
      · exact mul_eq h42 (X 0) (by ring)
      · exact mul_eq h42 (X 0 * X 1) (by ring)
      · exact mul_eq h42 (X 0 ^ 2) (by ring)
    · rw [Ideal.span_le]; rintro _ ⟨α, hα, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hα
      rcases hα with rfl | rfl | rfl <;>
        exact Ideal.subset_span (by dsimp only; rw [monomial_exp2]; simp)

end Example43

/-! ### 4. Example 4.7: Hyperrectangle algorithm and incomparability on `I₄₃` -/

section Example47

private lemma natCeilVec_four_thirds (a b ca cb : ℕ)
    (ha : (⌈(4 : ℝ) / 3 * (a : ℝ)⌉).toNat = ca)
    (hb : (⌈(4 : ℝ) / 3 * (b : ℝ)⌉).toNat = cb) :
    natCeilVec (((4 : ℝ) / 3) • expToReal (exp2 a b)) = exp2 ca cb := by
  ext i
  rcases fin2_eq i with rfl | rfl
  · simpa [natCeilVec_apply] using ha
  · simpa [natCeilVec_apply] using hb

private lemma ceil_four_thirds (a ca : ℕ) (h1 : 4 * a ≤ 3 * ca) (h2 : 3 * ca < 4 * a + 3) :
    (⌈(4 : ℝ) / 3 * (a : ℝ)⌉).toNat = ca := by
  have h1R : 4 * (a : ℝ) ≤ 3 * (ca : ℝ) := by exact_mod_cast h1
  have h2R : 3 * (ca : ℝ) < 4 * (a : ℝ) + 3 := by exact_mod_cast h2
  have hc : (⌈(4 : ℝ) / 3 * (a : ℝ)⌉ : ℤ) = ca :=
    Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hc]; rfl

theorem scaledVertices_idealEx43 :
    scaledVertices idealEx43 ((4 : ℝ) / 3) = {exp2 2 7, exp2 3 3, exp2 6 2} := by
  rw [scaledVertices_def, minimalMonomialFinset_idealEx43]
  simp only [Finset.image_insert, Finset.image_singleton,
    natCeilVec_four_thirds 1 5 2 7 (ceil_four_thirds 1 2 (by omega) (by omega))
      (ceil_four_thirds 5 7 (by omega) (by omega)),
    natCeilVec_four_thirds 2 2 3 3 (ceil_four_thirds 2 3 (by omega) (by omega))
      (ceil_four_thirds 2 3 (by omega) (by omega)),
    natCeilVec_four_thirds 4 1 6 2 (ceil_four_thirds 4 6 (by omega) (by omega))
      (ceil_four_thirds 1 2 (by omega) (by omega))]

theorem minScaledVertexCoord_idealEx43_zero :
    minScaledVertexCoord idealEx43 ((4 : ℝ) / 3) 0 = 2 := by
  rw [minScaledVertexCoord_eq_inf' (by rw [scaledVertices_idealEx43]; simp)]
  simp [scaledVertices_idealEx43]

theorem minScaledVertexCoord_idealEx43_one :
    minScaledVertexCoord idealEx43 ((4 : ℝ) / 3) 1 = 2 := by
  rw [minScaledVertexCoord_eq_inf' (by rw [scaledVertices_idealEx43]; simp)]
  simp [scaledVertices_idealEx43]

theorem maxScaledVertexCoord_idealEx43_zero :
    maxScaledVertexCoord idealEx43 ((4 : ℝ) / 3) 0 = 6 := by
  rw [maxScaledVertexCoord_def, scaledVertices_idealEx43]; simp

theorem maxScaledVertexCoord_idealEx43_one :
    maxScaledVertexCoord idealEx43 ((4 : ℝ) / 3) 1 = 7 := by
  rw [maxScaledVertexCoord_def, scaledVertices_idealEx43]; simp

lemma mem_hyperrectLatticePoints_idealEx43_iff {α : Fin 2 →₀ ℕ} :
    α ∈ hyperrectLatticePoints idealEx43 ((4 : ℝ) / 3) ↔
      2 ≤ α 0 ∧ α 0 ≤ 6 ∧ 2 ≤ α 1 ∧ α 1 ≤ 7 := by
  rw [mem_hyperrectLatticePoints_iff_bounds, Fin.forall_fin_two,
    minScaledVertexCoord_idealEx43_zero, minScaledVertexCoord_idealEx43_one,
    maxScaledVertexCoord_idealEx43_zero, maxScaledVertexCoord_idealEx43_one]
  exact ⟨fun h ↦ ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩,
    fun h ↦ ⟨by rw [scaledVertices_idealEx43]; simp, ⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩⟩

theorem hyperrectLatticePoints_idealEx43 :
    hyperrectLatticePoints idealEx43 ((4 : ℝ) / 3) =
      (Finset.Icc 2 6 ×ˢ Finset.Icc 2 7).image (fun p ↦ exp2 p.1 p.2) := by
  ext α
  rw [mem_hyperrectLatticePoints_idealEx43_iff, Finset.mem_image]
  refine ⟨fun h ↦ ⟨(α 0, α 1), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2⟩⟩, exp2_eta α⟩, ?_⟩
  rintro ⟨⟨a, b⟩, hab, rfl⟩
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  rw [Finset.mem_Icc] at ha hb
  simpa using ⟨ha.1, ha.2, hb.1, hb.2⟩

theorem card_hyperrectLatticePoints_idealEx43 :
    (hyperrectLatticePoints idealEx43 ((4 : ℝ) / 3)).card = 30 := by
  rw [hyperrectLatticePoints_idealEx43, Finset.card_image_of_injective]
  · decide
  · intro p₁ p₂ hp; ext <;> simp [exp2_eq_iff] at hp <;> tauto

theorem hyperrectGeneratorExponents_idealEx43 :
    hyperrectGeneratorExponents idealEx43 ((4 : ℝ) / 3) =
      ((Finset.Icc 2 6 ×ˢ Finset.Icc 2 7).filter
        (fun p ↦ 11 ≤ 3 * p.1 + p.2 ∧ 8 ≤ p.1 + 2 * p.2)).image (fun p ↦ exp2 p.1 p.2) := by
  ext α
  rw [mem_hyperrectGeneratorExponents_iff, Set.mem_inter_iff,
    mem_smul_newtonPolyhedron_idealEx43_four_thirds, ← mem_hyperrectLatticePoints_iff,
    mem_hyperrectLatticePoints_idealEx43_iff, Finset.mem_image]
  constructor
  · rintro ⟨hNP, ha_lo, ha_hi, hb_lo, hb_hi⟩
    simp only [expToReal_apply] at hNP
    have h3 : 11 ≤ 3 * α 0 + α 1 := by
      by_contra h
      have t : ((3 * α 0 + α 1 : ℕ) : ℝ) ≤ 10 := by
        exact_mod_cast (by omega : 3 * α 0 + α 1 ≤ 10)
      push_cast at t; linarith [hNP.2.2.1]
    have h8 : 8 ≤ α 0 + 2 * α 1 :=
      Nat.cast_le (α := ℝ).mp (by push_cast; linarith [hNP.2.2.2])
    exact ⟨(α 0, α 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha_lo, ha_hi⟩, Finset.mem_Icc.mpr ⟨hb_lo, hb_hi⟩⟩, h3, h8⟩,
      exp2_eta α⟩
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    obtain ⟨hprod, h3, h8⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
    rw [Finset.mem_Icc] at ha hb
    refine ⟨?_, by simpa using ha.1, by simpa using ha.2, by simpa using hb.1,
      by simpa using hb.2⟩
    simp only [expToReal_apply, exp2_apply_zero, exp2_apply_one]
    have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha.1
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb.1
    have h3R : (11 : ℝ) ≤ 3 * (a : ℝ) + b := by exact_mod_cast h3
    have h8R : (8 : ℝ) ≤ (a : ℝ) + 2 * (b : ℝ) := by exact_mod_cast h8
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem card_hyperrectGeneratorExponents_idealEx43 :
    (hyperrectGeneratorExponents idealEx43 ((4 : ℝ) / 3)).card = 26 := by
  rw [hyperrectGeneratorExponents_idealEx43, Finset.card_image_of_injective]
  · decide
  · intro p₁ p₂ hp; ext <;> simp [exp2_eq_iff] at hp <;> tauto

theorem exp2_55_mem_hyperrect_and_not_mem_minkowskiRegion_idealEx43 :
    expToReal (exp2 5 5) ∈ hyperrect idealEx43 ((4 : ℝ) / 3) ∩
      ((4 : ℝ) / 3) • newtonPolyhedron idealEx43 ∧
      expToReal (exp2 5 5) ∉ minkowskiRegion idealEx43 4 3 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← mem_hyperrectLatticePoints_iff, mem_hyperrectLatticePoints_idealEx43_iff]; simp
  · rw [mem_smul_newtonPolyhedron_idealEx43_four_thirds]
    simp only [expToReal_apply, exp2_apply_zero, exp2_apply_one, Nat.cast_ofNat]; norm_num
  · intro hmem
    have hhi := (minkowskiRegion_idealEx43_upper_bounds hmem).2
    simp only [expToReal_apply, exp2_apply_zero, exp2_apply_one, Nat.cast_ofNat] at hhi
    norm_num at hhi

theorem exp2_22_mem_hyperrect_and_not_mem_minkowskiRegion_idealEx43 :
    expToReal (exp2 2 2) ∈ hyperrect idealEx43 ((4 : ℝ) / 3) ∧
      expToReal (exp2 2 2) ∉ minkowskiRegion idealEx43 4 3 := by
  refine ⟨?_, ?_⟩
  · rw [← mem_hyperrectLatticePoints_iff, mem_hyperrectLatticePoints_idealEx43_iff]; simp
  · intro hmem
    have hNP := minkowskiRegion_subset_smul_newtonPolyhedron (by omega : 0 < 2)
      (by omega : 0 < 4) (by omega : 0 < 3) hmem
    have hlo := (mem_smul_newtonPolyhedron_idealEx43_four_thirds.mp (by simpa using hNP)).2.2.1
    simp only [expToReal_apply, exp2_apply_zero, exp2_apply_one, Nat.cast_ofNat] at hlo
    norm_num at hlo

theorem not_subset_minkowskiRegion_hyperrect_idealEx43 :
    ¬ hyperrect idealEx43 ((4 : ℝ) / 3) ⊆ minkowskiRegion idealEx43 4 3 :=
  fun hsub ↦ exp2_55_mem_hyperrect_and_not_mem_minkowskiRegion_idealEx43.2
    (hsub exp2_55_mem_hyperrect_and_not_mem_minkowskiRegion_idealEx43.1.1)

theorem point_mem_minkowskiRegion_and_not_mem_hyperrect_idealEx43 :
    ![(4 : ℝ) / 3, 20 / 3] ∈ minkowskiRegion idealEx43 4 3 ∧
      ![(4 : ℝ) / 3, 20 / 3] ∉ hyperrect idealEx43 ((4 : ℝ) / 3) := by
  refine ⟨mem_minkowskiRegion_idealEx43_of (t₁ := 1) (t₂ := 0) (t₃ := 0) (u₀ := 0) (u₁ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), fun hmem ↦ ?_⟩
  rw [mem_hyperrect_iff] at hmem
  have h0 := (hmem.2 0).1
  rw [minScaledVertexCoord_idealEx43_zero] at h0
  simp at h0; norm_num at h0

theorem not_subset_hyperrect_minkowskiRegion_idealEx43 :
    ¬ minkowskiRegion idealEx43 4 3 ⊆ hyperrect idealEx43 ((4 : ℝ) / 3) :=
  fun hsub ↦ point_mem_minkowskiRegion_and_not_mem_hyperrect_idealEx43.2
    (hsub point_mem_minkowskiRegion_and_not_mem_hyperrect_idealEx43.1)

/-- On `idealEx43` at `r = 4 / 3`, `hyperrectGeneratorExponents idealEx43 (4 / 3)` is not a
subset of `minkowskiGeneratorExponents idealEx43 4 3`, witnessed by `(5, 5)`. -/
theorem not_subset_hyperrectGeneratorExponents_minkowskiGeneratorExponents_idealEx43 :
    ¬ hyperrectGeneratorExponents idealEx43 ((4 : ℝ) / 3) ⊆
      minkowskiGeneratorExponents idealEx43 4 3 := by
  intro hsub
  have hmem : exp2 5 5 ∈ hyperrectGeneratorExponents idealEx43 ((4 : ℝ) / 3) := by
    rw [mem_hyperrectGeneratorExponents_iff]
    exact ⟨exp2_55_mem_hyperrect_and_not_mem_minkowskiRegion_idealEx43.1.2,
      exp2_55_mem_hyperrect_and_not_mem_minkowskiRegion_idealEx43.1.1⟩
  exact exp2_55_mem_hyperrect_and_not_mem_minkowskiRegion_idealEx43.2
    (mem_minkowskiGeneratorExponents_iff.mp (hsub hmem))

/-- On `idealEx43` at `r = 4 / 3`, `hyperrectLatticePoints idealEx43 (4 / 3)` (`hype ∩ ℕ^2`) is
not a subset of `minkowskiGeneratorExponents idealEx43 4 3` (`C ∩ ℕ^2`), witnessed by `(5, 5)`. -/
theorem not_subset_hyperrectLatticePoints_minkowskiGeneratorExponents_idealEx43 :
    ¬ hyperrectLatticePoints idealEx43 ((4 : ℝ) / 3) ⊆
      minkowskiGeneratorExponents idealEx43 4 3 := by
  intro hsub
  have hmem : exp2 5 5 ∈ hyperrectLatticePoints idealEx43 ((4 : ℝ) / 3) :=
    mem_hyperrectLatticePoints_iff.mpr
      exp2_55_mem_hyperrect_and_not_mem_minkowskiRegion_idealEx43.1.1
  exact exp2_55_mem_hyperrect_and_not_mem_minkowskiRegion_idealEx43.2
    (mem_minkowskiGeneratorExponents_iff.mp (hsub hmem))

/-- There exist a proper nonzero monomial ideal `I` and positive rational exponent `p / q` such
that `minkowskiGeneratorExponents I p q` (`C(I, r) ∩ ℕ^2`) is not a subset of
`hyperrectLatticePoints I (p / q)` (`hype(I, r) ∩ ℕ^2`), witnessed by `I = (X_0^2, X_1^2)` at
`r = 1 / 2` and lattice point `(2, 0)`. -/
theorem exists_not_subset_minkowskiGeneratorExponents_hyperrectLatticePoints :
    ∃ (I : Ideal (MvPolynomial (Fin 2) ℚ)) (p q : ℕ),
      IsMonomialIdeal I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧ 0 < p ∧ 0 < q ∧
        ¬ minkowskiGeneratorExponents I p q ⊆ hyperrectLatticePoints I ((p : ℝ) / q) := by
  let e20 : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 0]
  let e02 : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 2]
  let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) '' {e20, e02})
  have hI : IsMonomialIdeal I := isMonomialIdeal_span_monomial_image _
  have hne_bot : I ≠ ⊥ := by
    intro hbot
    have hmem : monomial e20 (1 : ℚ) ∈ I :=
      Ideal.subset_span ⟨e20, Set.mem_insert _ _, rfl⟩
    rw [hbot, Ideal.mem_bot] at hmem
    exact (monomial_eq_zero.not.mpr one_ne_zero) hmem
  have hne_top : I ≠ ⊤ := by
    intro htop
    have h1 : monomial (0 : Fin 2 →₀ ℕ) (1 : ℚ) ∈ I := by
      rw [htop]; exact Submodule.mem_top
    rw [mem_ideal_span_monomial_image] at h1
    have hsupp : (0 : Fin 2 →₀ ℕ) ∈ (monomial (0 : Fin 2 →₀ ℕ) (1 : ℚ)).support := by
      simp
    obtain ⟨α, hα, hle⟩ := h1 0 hsupp
    rcases hα with rfl | rfl
    · have h0 := hle 0; simp [e20] at h0
    · have h1' := hle 1; simp [e02] at h1'
  have hanti : IsAntichain (· ≤ ·) ({e20, e02} : Set (Fin 2 →₀ ℕ)) := by
    intro a ha b hb hne hle
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hne rfl
    · have h0 := hle 0; simp [e20, e02] at h0
    · have h1 := hle 1; simp [e02, e20] at h1
    · exact hne rfl
  have hmin : minimalMonomialExponents I = {e20, e02} :=
    ((hI.eq_minimalMonomialExponents_iff).mpr ⟨hanti, rfl⟩).symm
  have he20_np : expToReal e20 ∈ newtonPolytope I :=
    expToReal_mem_newtonPolytope (hmin ▸ Set.mem_insert _ _)
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then (2 : ℝ) / 3 else 0
  have hu_simp : u ∈ unitSimplex 2 := by
    rw [mem_unitSimplex_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [u], ?_⟩
    simp [u]; norm_num
  have he20_mink : e20 ∈ minkowskiGeneratorExponents I 1 2 := by
    rw [mem_minkowskiGeneratorExponents_iff, minkowskiRegion_def, Set.mem_add]
    refine ⟨(((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) • expToReal e20,
      Set.mem_smul_set.mpr ⟨_, he20_np, rfl⟩,
      (((2 : ℕ) : ℝ) - 1 / ((2 : ℕ) : ℝ)) • u, Set.mem_smul_set.mpr ⟨u, hu_simp, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [u, e20]; norm_num
  have he20_not_hype : e20 ∉ hyperrectLatticePoints I ((1 : ℝ) / 2) := by
    rw [mem_hyperrectLatticePoints_iff, mem_hyperrect_iff]
    rintro ⟨_, hle⟩
    have hmax0 := (hle 0).2
    have hmax_le : maxScaledVertexCoord I ((1 : ℝ) / 2) 0 ≤ 1 := by
      rw [maxScaledVertexCoord_def]
      refine Finset.sup_le fun v hv ↦ ?_
      rw [mem_scaledVertices_iff] at hv
      obtain ⟨α, hα, rfl⟩ := hv
      rw [mem_minimalMonomialFinset_iff, hmin] at hα
      rcases hα with rfl | rfl
      · simp only [natCeilVec_apply, Pi.smul_apply, smul_eq_mul, expToReal_apply, e20,
          Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero]
        norm_num
      · simp only [natCeilVec_apply, Pi.smul_apply, smul_eq_mul, expToReal_apply, e02,
          Finsupp.coe_equivFunOnFinite_symm, Matrix.cons_val_zero]
        norm_num
    have hmax_leR : (maxScaledVertexCoord I ((1 : ℝ) / 2) 0 : ℝ) ≤ 1 := by exact_mod_cast hmax_le
    have hge2 : (expToReal e20) 0 = 2 := by simp [e20]
    linarith
  exact ⟨I, 1, 2, hI, hne_bot, hne_top, by omega, by omega,
    fun hsub ↦ he20_not_hype (by simpa using hsub he20_mink)⟩

/-- There exist a proper nonzero monomial ideal `I` and positive rational exponent `p / q` such
that `minkowskiGeneratorExponents I p q` is not a subset of
`hyperrectGeneratorExponents I (p / q)`. -/
theorem exists_not_subset_minkowskiGeneratorExponents_hyperrectGeneratorExponents :
    ∃ (I : Ideal (MvPolynomial (Fin 2) ℚ)) (p q : ℕ),
      IsMonomialIdeal I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧ 0 < p ∧ 0 < q ∧
        ¬ minkowskiGeneratorExponents I p q ⊆ hyperrectGeneratorExponents I ((p : ℝ) / q) := by
  obtain ⟨I, p, q, hI, hne_bot, hne_top, hp, hq, hnot⟩ :=
    exists_not_subset_minkowskiGeneratorExponents_hyperrectLatticePoints
  refine ⟨I, p, q, hI, hne_bot, hne_top, hp, hq, fun hsub ↦ hnot (fun α hα ↦ ?_)⟩
  exact mem_hyperrectLatticePoints_iff.mpr
    (mem_hyperrectGeneratorExponents_iff.mp (hsub hα)).2

/-- Minimal monomial generator exponents of `realPower I (p / q)` lie in
`minkowskiGeneratorExponents I p q ∩ hyperrectGeneratorExponents I (p / q)`. -/
theorem minimalMonomialFinset_realPower_subset_minkowski_inter_hyperrect {d : ℕ} {K : Type*}
    [CommRing K] [IsDomain K] (hd : 0 < d) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : IsMonomialIdeal I) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    minimalMonomialFinset (realPower I ((p : ℝ) / (q : ℝ))) ⊆
      minkowskiGeneratorExponents I p q ∩ hyperrectGeneratorExponents I ((p : ℝ) / (q : ℝ)) :=
  Finset.subset_inter
    (minimalMonomialFinset_realPower_subset_minkowskiGeneratorExponents hd hI hp hq)
    (minimalMonomialFinset_realPower_subset_hyperrectGeneratorExponents hI (by positivity))

/-- Witness on `idealEx43` at `r = 4 / 3` (`main.tex:816-817`): `exp2 3 4` belongs to
`minkowskiGeneratorExponents ∩ hyperrectGeneratorExponents` (and `C(I, 4/3) ∩ hype(I, 4/3)`)
while not belonging to `minimalMonomialFinset (realPower idealEx43 (4 / 3))`. -/
theorem exp2_34_mem_minkowski_inter_hyperrect_and_not_mem_minimal_idealEx43 :
    exp2 3 4 ∈ minkowskiGeneratorExponents idealEx43 4 3 ∩
        hyperrectGeneratorExponents idealEx43 ((4 : ℝ) / 3) ∧
      expToReal (exp2 3 4) ∈ minkowskiRegion idealEx43 4 3 ∩ hyperrect idealEx43 ((4 : ℝ) / 3) ∧
      exp2 3 4 ∉ minimalMonomialFinset (realPower idealEx43 ((4 : ℝ) / 3)) := by
  have hmink : exp2 3 4 ∈ minkowskiGeneratorExponents idealEx43 4 3 := by
    rw [minkowskiGeneratorExponents_idealEx43]
    exact Finset.mem_image.mpr ⟨(3, 4), by decide, rfl⟩
  have hhyp : exp2 3 4 ∈ hyperrectGeneratorExponents idealEx43 ((4 : ℝ) / 3) := by
    rw [hyperrectGeneratorExponents_idealEx43]
    exact Finset.mem_image.mpr ⟨(3, 4), by decide, rfl⟩
  refine ⟨Finset.mem_inter.mpr ⟨hmink, hhyp⟩,
    ⟨mem_minkowskiGeneratorExponents_iff.mp hmink,
      (mem_hyperrectGeneratorExponents_iff.mp hhyp).2⟩, ?_⟩
  rw [minimalMonomialFinset_realPower_idealEx43_four_thirds]
  simp [exp2_eq_iff]

/-- Properness of the containment in `main.tex:816-817` on `idealEx43` at `r = 4 / 3`. -/
theorem minimalMonomialFinset_realPower_ssubset_minkowski_inter_hyperrect_idealEx43 :
    minimalMonomialFinset (realPower idealEx43 ((4 : ℝ) / 3)) ⊂
      minkowskiGeneratorExponents idealEx43 4 3 ∩
        hyperrectGeneratorExponents idealEx43 ((4 : ℝ) / 3) :=
  (Finset.ssubset_iff_of_subset
    (minimalMonomialFinset_realPower_subset_minkowski_inter_hyperrect
      (by omega : 0 < 2) isMonomialIdeal_idealEx43 (by omega : 0 < 4) (by omega : 0 < 3))).mpr
    ⟨exp2 3 4, exp2_34_mem_minkowski_inter_hyperrect_and_not_mem_minimal_idealEx43.1,
      exp2_34_mem_minkowski_inter_hyperrect_and_not_mem_minimal_idealEx43.2.2⟩

end Example47

/-! ### 5. Example 4.8: Improved hyperrectangle algorithm on `I₄₃` -/

section Example48

theorem improvedHyperrectStartPoints_idealEx43 :
    improvedHyperrectStartPoints idealEx43 ((4 : ℝ) / 3) (by omega) =
      {exp2 2 2, exp2 3 2, exp2 4 2, exp2 5 2, exp2 6 2} := by
  ext α
  rw [mem_improvedHyperrectStartPoints_iff, mem_hyperrectLatticePoints_idealEx43_iff,
    show lastCoord (by omega : 0 < 2) = 1 from Fin.ext (by simp),
    minScaledVertexCoord_idealEx43_one]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩
  rintro ⟨⟨ha0, ha1, _, _⟩, h1⟩
  have hα : α = exp2 (α 0) 2 := by ext i; fin_cases i <;> simp [h1]
  rw [hα]; interval_cases (α 0) <;> simp

private lemma lastCoord_two : lastCoord (by omega : 0 < 2) = 1 := Fin.ext (by simp)

private lemma secondLastCoord_two : secondLastCoord (by omega : 2 ≤ 2) = 0 := Fin.ext (by simp)

private lemma updateCoord_exp2_one (a b k : ℕ) :
    updateCoord (exp2 a b) (lastCoord (by omega : 0 < 2)) k = exp2 a k := by
  ext i; fin_cases i <;> simp [lastCoord_two]

private lemma improvedHyperrectMoveUp_ex43_of {a k : ℕ} (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hmem : expToReal (exp2 a k) ∈ ((4 : ℝ) / 3) • newtonPolyhedron idealEx43)
    (hmin : ∀ m, 2 ≤ m → m < k →
      expToReal (exp2 a m) ∉ ((4 : ℝ) / 3) • newtonPolyhedron idealEx43) :
    improvedHyperrectMoveUp idealEx43 ((4 : ℝ) / 3) (by omega) (exp2 a 2) = some (exp2 a k) := by
  refine (improvedHyperrectMoveUp_eq_some_iff (by norm_num) (by omega)
    (by rw [lastCoord_two, maxScaledVertexCoord_idealEx43_one]; simp)).mpr
    ⟨k, Finset.mem_Icc.mpr ⟨by rw [lastCoord_two]; simp [hk2],
      by rw [lastCoord_two, maxScaledVertexCoord_idealEx43_one]; simp [hk7]⟩,
    by rwa [updateCoord_exp2_one], fun m hm1 hm2 ↦ ?_, (updateCoord_exp2_one a 2 k).symm⟩
  rw [lastCoord_two, exp2_apply_one] at hm1
  rw [updateCoord_exp2_one]
  exact hmin m hm1 hm2

private lemma improvedHyperrectMoveUp_idealEx43_22 :
    improvedHyperrectMoveUp idealEx43 ((4 : ℝ) / 3) (by omega) (exp2 2 2) = some (exp2 2 5) :=
  improvedHyperrectMoveUp_ex43_of (by omega) (by omega)
    (mem_smul_newtonPolyhedron_idealEx43_four_thirds.mpr (by
      simp only [expToReal_apply, exp2_apply_zero, exp2_apply_one, Nat.cast_ofNat]; norm_num))
    fun m _ hm hmem ↦ by
      rw [mem_smul_newtonPolyhedron_idealEx43_four_thirds] at hmem
      have hmR : (m : ℝ) ≤ 4 := by exact_mod_cast (by omega : m ≤ 4)
      simp at hmem; linarith

private lemma improvedHyperrectMoveUp_idealEx43_32 :
    improvedHyperrectMoveUp idealEx43 ((4 : ℝ) / 3) (by omega) (exp2 3 2) = some (exp2 3 3) :=
  improvedHyperrectMoveUp_ex43_of (by omega) (by omega)
    (mem_smul_newtonPolyhedron_idealEx43_four_thirds.mpr (by
      simp only [expToReal_apply, exp2_apply_zero, exp2_apply_one, Nat.cast_ofNat]; norm_num))
    fun m hm1 hm2 hmem ↦ by
      rw [mem_smul_newtonPolyhedron_idealEx43_four_thirds] at hmem
      obtain rfl : m = 2 := by omega
      simp at hmem; norm_num at hmem

private lemma improvedHyperrectMoveUp_idealEx43_ge4 {a : ℕ} (ha4 : 4 ≤ a) :
    improvedHyperrectMoveUp idealEx43 ((4 : ℝ) / 3) (by omega) (exp2 a 2) = some (exp2 a 2) :=
  improvedHyperrectMoveUp_ex43_of le_rfl (by omega)
    (mem_smul_newtonPolyhedron_idealEx43_four_thirds.mpr (by
      have haR : (4 : ℝ) ≤ a := by exact_mod_cast ha4
      simp only [expToReal_apply, exp2_apply_zero, exp2_apply_one, Nat.cast_ofNat]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩))
    fun m hm1 hm2 _ ↦ by omega

theorem improvedHyperrectGeneratorExponents_idealEx43 :
    improvedHyperrectGeneratorExponents idealEx43 ((4 : ℝ) / 3) (by omega) =
      {exp2 2 5, exp2 3 3, exp2 4 2, exp2 5 2, exp2 6 2} := by
  rw [improvedHyperrectGeneratorExponents_def, improvedHyperrectStartPoints_idealEx43]
  ext α
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Option.mem_toFinset,
    Option.mem_def]
  constructor
  · rintro ⟨b, rfl | rfl | rfl | rfl | rfl, hb⟩
    · rw [improvedHyperrectMoveUp_idealEx43_22, Option.some.injEq] at hb; subst hb; simp
    · rw [improvedHyperrectMoveUp_idealEx43_32, Option.some.injEq] at hb; subst hb; simp
    · rw [improvedHyperrectMoveUp_idealEx43_ge4 (a := 4) le_rfl, Option.some.injEq] at hb
      subst hb; simp
    · rw [improvedHyperrectMoveUp_idealEx43_ge4 (a := 5) (by omega), Option.some.injEq] at hb
      subst hb; simp
    · rw [improvedHyperrectMoveUp_idealEx43_ge4 (a := 6) (by omega), Option.some.injEq] at hb
      subst hb; simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨exp2 2 2, by simp, improvedHyperrectMoveUp_idealEx43_22⟩
    · exact ⟨exp2 3 2, by simp, improvedHyperrectMoveUp_idealEx43_32⟩
    · exact ⟨exp2 4 2, by simp, improvedHyperrectMoveUp_idealEx43_ge4 (a := 4) le_rfl⟩
    · exact ⟨exp2 5 2, by simp, improvedHyperrectMoveUp_idealEx43_ge4 (a := 5) (by omega)⟩
    · exact ⟨exp2 6 2, by simp, improvedHyperrectMoveUp_idealEx43_ge4 (a := 6) (by omega)⟩

end Example48

/-! ### 6. Example 4.9: Staircase algorithm on `I₄₃` (`fig:stair-alg-2`) -/

section Example49

theorem staircaseStartPoints_idealEx43 :
    staircaseStartPoints idealEx43 ((4 : ℝ) / 3) (by omega) = {exp2 2 7} := by
  ext α
  rw [mem_staircaseStartPoints_iff, mem_hyperrectLatticePoints_idealEx43_iff,
    secondLastCoord_two, lastCoord_two, minScaledVertexCoord_idealEx43_zero,
    maxScaledVertexCoord_idealEx43_one, Finset.mem_singleton]
  refine ⟨fun ⟨_, h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1], fun h ↦ by subst h; simp⟩

theorem staircaseGeneratorExponents_idealEx43 :
    staircaseGeneratorExponents idealEx43 ((4 : ℝ) / 3) (by omega) =
      {exp2 2 5, exp2 3 3, exp2 4 2} := by
  rw [staircaseGeneratorExponents_eq_minimalMonomialFinset_two isMonomialIdeal_idealEx43
    (by norm_num : (0 : ℝ) ≤ 4 / 3), minimalMonomialFinset_realPower_idealEx43_four_thirds]

private lemma stepDown_int2 (x y : ℤ) :
    stepDown (by omega : 2 ≤ 2) ![x, y] = ![x, y - 1] := by
  ext i; fin_cases i <;> simp [stepDown_apply, lastCoord_two]

private lemma stepRight_int2 (x y : ℤ) :
    stepRight (by omega : 2 ≤ 2) ![x, y] = ![x + 1, y] := by
  ext i; fin_cases i <;> simp [stepRight_apply, secondLastCoord_two]

private lemma ex43_int2_hyp_iff (x y : ℤ) :
    intToReal ![x, y] ∈ hyperrect idealEx43 ((4 : ℝ) / 3) ↔
      2 ≤ x ∧ x ≤ 6 ∧ 2 ≤ y ∧ y ≤ 7 := by
  rw [mem_hyperrect_iff, Fin.forall_fin_two,
    minScaledVertexCoord_idealEx43_zero, maxScaledVertexCoord_idealEx43_zero,
    minScaledVertexCoord_idealEx43_one, maxScaledVertexCoord_idealEx43_one]
  simp only [intToReal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  refine ⟨fun ⟨_, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨?_, ?_, ?_, ?_⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by rw [scaledVertices_idealEx43]; simp, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · exact_mod_cast (show ((2 : ℤ) : ℝ) ≤ (x : ℝ) from by push_cast; exact h1)
  · exact_mod_cast (show (x : ℝ) ≤ ((6 : ℤ) : ℝ) from by push_cast; exact h2)
  · exact_mod_cast (show ((2 : ℤ) : ℝ) ≤ (y : ℝ) from by push_cast; exact h3)
  · exact_mod_cast (show (y : ℝ) ≤ ((7 : ℤ) : ℝ) from by push_cast; exact h4)
  · have h := (Int.cast_le (R := ℝ)).mpr h1; push_cast at h; exact h
  · have h := (Int.cast_le (R := ℝ)).mpr h2; push_cast at h; exact h
  · have h := (Int.cast_le (R := ℝ)).mpr h3; push_cast at h; exact h
  · have h := (Int.cast_le (R := ℝ)).mpr h4; push_cast at h; exact h

private lemma ex43_int2_np_iff (x y : ℤ) :
    intToReal ![x, y] ∈ ((4 : ℝ) / 3) • newtonPolyhedron idealEx43 ↔
      2 ≤ x ∧ 2 ≤ y ∧ 11 ≤ 3 * x + y ∧ 8 ≤ x + 2 * y := by
  rw [mem_smul_newtonPolyhedron_idealEx43_four_thirds]
  simp only [intToReal_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h0, h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · by_contra hlt; have : (x : ℝ) ≤ 1 := by exact_mod_cast (by omega : x ≤ 1)
    linarith
  · by_contra hlt; have : (y : ℝ) ≤ 1 := by exact_mod_cast (by omega : y ≤ 1)
    linarith
  · by_contra hlt
    have : ((3 * x + y : ℤ) : ℝ) ≤ 10 := by exact_mod_cast (by omega : 3 * x + y ≤ 10)
    push_cast at this; linarith
  · have : (8 : ℝ) ≤ ((x + 2 * y : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : (2 : ℝ) ≤ x := by exact_mod_cast h0
    linarith
  · have : (2 : ℝ) ≤ y := by exact_mod_cast h1
    linarith
  · have : (11 : ℝ) ≤ 3 * (x : ℝ) + y := by exact_mod_cast h2
    linarith
  · have : (8 : ℝ) ≤ (x : ℝ) + 2 * (y : ℝ) := by exact_mod_cast h3
    linarith

private lemma staircaseLoopRun_idealEx43_path :
    staircaseLoopPath idealEx43 ((4 : ℝ) / 3) (by omega) ![2, 7] ![2, 7] =
      {![2, 7], ![2, 6], ![2, 5], ![2, 4], ![3, 4], ![3, 3], ![3, 2], ![4, 2]} := by
  have hyp : ∀ x y : ℤ, 2 ≤ x → x ≤ 6 → 2 ≤ y → y ≤ 7 →
      intToReal ![x, y] ∈ hyperrect idealEx43 ((4 : ℝ) / 3) := fun x y hx1 hx2 hy1 hy2 ↦
    (ex43_int2_hyp_iff x y).mpr ⟨hx1, hx2, hy1, hy2⟩
  have np : ∀ x y : ℤ, 2 ≤ x → 2 ≤ y → 11 ≤ 3 * x + y → 8 ≤ x + 2 * y →
      intToReal ![x, y] ∈ ((4 : ℝ) / 3) • newtonPolyhedron idealEx43 := fun x y h1 h2 h3 h4 ↦
    (ex43_int2_np_iff x y).mpr ⟨h1, h2, h3, h4⟩
  have hrun :
      staircaseLoopRun idealEx43 ((4 : ℝ) / 3) (by omega) ![2, 7] ![2, 7] =
        (insert (nonnegIntToExp ![2, 5])
          (insert (nonnegIntToExp ![3, 3]) {nonnegIntToExp ![4, 2]}),
          {![2, 7], ![2, 6], ![2, 5], ![2, 4], ![3, 4], ![3, 3], ![3, 2], ![4, 2]}) := by
    rw [staircaseLoopRun_step_int (hyp 2 7 (by omega) (by omega) (by omega) (by omega))
        (np 2 7 (by omega) (by omega) (by omega) (by omega)), stepDown_int2]
    simp only [Int.reduceSub]
    rw [staircaseLoopRun_step_int (hyp 2 6 (by omega) (by omega) (by omega) (by omega))
        (np 2 6 (by omega) (by omega) (by omega) (by omega)), stepDown_int2]
    simp only [Int.reduceSub]
    rw [staircaseLoopRun_step_int (hyp 2 5 (by omega) (by omega) (by omega) (by omega))
        (np 2 5 (by omega) (by omega) (by omega) (by omega)), stepDown_int2]
    simp only [Int.reduceSub]
    rw [staircaseLoopRun_step_ext_of_mem (hyp 2 4 (by omega) (by omega) (by omega) (by omega))
        (by rw [ex43_int2_np_iff]; omega) (np 2 5 (by omega) (by omega) (by omega) (by omega)),
        stepRight_int2]
    simp only [Int.reduceAdd]
    rw [staircaseLoopRun_step_int (hyp 3 4 (by omega) (by omega) (by omega) (by omega))
        (np 3 4 (by omega) (by omega) (by omega) (by omega)), stepDown_int2]
    simp only [Int.reduceSub]
    rw [staircaseLoopRun_step_int (hyp 3 3 (by omega) (by omega) (by omega) (by omega))
        (np 3 3 (by omega) (by omega) (by omega) (by omega)), stepDown_int2]
    simp only [Int.reduceSub]
    rw [staircaseLoopRun_step_ext_of_mem (hyp 3 2 (by omega) (by omega) (by omega) (by omega))
        (by rw [ex43_int2_np_iff]; omega) (np 3 3 (by omega) (by omega) (by omega) (by omega)),
        stepRight_int2]
    simp only [Int.reduceAdd]
    rw [staircaseLoopRun_step_int (hyp 4 2 (by omega) (by omega) (by omega) (by omega))
        (np 4 2 (by omega) (by omega) (by omega) (by omega)), stepDown_int2]
    simp only [Int.reduceSub]
    rw [staircaseLoopRun_step_out_of_mem (by rw [ex43_int2_hyp_iff]; omega)
        (np 4 2 (by omega) (by omega) (by omega) (by omega))]
    dsimp only
    refine Prod.ext ?_ ?_ <;>
      (ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false])
  rw [staircaseLoopPath_def, hrun]

/-- Algorithm 4 traversal path `\mathcal{P}(I₄₃, 4/3)` in Example 4.9 (`fig:stair-alg-2`). -/
theorem staircasePath_idealEx43 :
    staircasePath idealEx43 ((4 : ℝ) / 3) (by omega) =
      {![2, 7], ![2, 6], ![2, 5], ![2, 4], ![3, 4], ![3, 3], ![3, 2], ![4, 2]} := by
  rw [staircasePath_def, staircaseStartPoints_idealEx43, Finset.singleton_biUnion,
    show (fun i ↦ ((exp2 2 7 i : ℕ) : ℤ)) = ![2, 7] from by ext i; fin_cases i <;> simp,
    staircaseLoopRun_idealEx43_path]

/-- Interior path `\mathcal{P}_{int}(I₄₃, 4/3)` in Example 4.9 (`fig:stair-alg-2`). -/
theorem staircaseIntPath_idealEx43 :
    staircaseIntPath idealEx43 ((4 : ℝ) / 3) (by omega) =
      {![2, 7], ![2, 6], ![2, 5], ![3, 4], ![3, 3], ![4, 2]} := by
  ext a
  rw [mem_staircaseIntPath_iff, staircasePath_idealEx43]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, ha⟩
    all_goals try exact absurd ha (by rw [ex43_int2_np_iff]; omega)
    all_goals simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨by simp, (ex43_int2_np_iff _ _).mpr (by omega)⟩

/-- Exterior path `\mathcal{P}_{ext}(I₄₃, 4/3)` in Example 4.9 (`fig:stair-alg-2`). -/
theorem staircaseExtPath_idealEx43 :
    staircaseExtPath idealEx43 ((4 : ℝ) / 3) (by omega) = {![2, 4], ![3, 2]} := by
  ext a
  rw [mem_staircaseExtPath_iff, staircasePath_idealEx43]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, ha⟩
    all_goals try exact absurd ((ex43_int2_np_iff _ _).mpr (by omega)) ha
    all_goals simp
  · rintro (rfl | rfl) <;> exact ⟨by simp, by rw [ex43_int2_np_iff]; omega⟩

end Example49

end Papers.arxiv_2101_10462
