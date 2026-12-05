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

public import Papers.arxiv_2101_10462.PolyhedralFacets
public import Papers.arxiv_2101_10462.StaircaseAlgorithm

import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Worked 3-Dimensional Staircase Example (Example 4.10)

This module formalizes Example 4.10 of Dongre–Drabkin–Lim–Partida–Roy–Ruff–Seceleanu–Tang
(`arXiv:2101.10462`) under standard Lean axioms, covering both the figure ideal
`I_fig = (y^3, y^2 z^5, x^2 y^2, x^3 z^3)` plotted in `fig:3dstaircase` and the prose ideal
`I_text = (y^3, y^2 z^5, x^2 y^2, x^2 z^3)` at exponent `r = 1`.

## Main declarations

- `idealEx410Fig`, `isNonnegMatrixPresentation_idealEx410Fig`, `realPower_idealEx410Fig_one`,
  `minimalMonomialFinset_realPower_idealEx410Fig_one`, `staircaseStartPoints_idealEx410Fig_one`,
  `staircaseIntPath_idealEx410Fig_one`, `staircaseExtPath_idealEx410Fig_one`,
  `staircaseGeneratorExponents_idealEx410Fig_one`,
  `ideal_span_staircaseGenerators_idealEx410Fig_one`: Example 4.10 for `I_fig` in `ℚ[x, y, z]`.
- `idealEx410Text`, `isNonnegMatrixPresentation_idealEx410Text`, `realPower_idealEx410Text_one`,
  `minimalMonomialFinset_realPower_idealEx410Text_one`, `staircaseStartPoints_idealEx410Text_one`,
  `staircaseGeneratorExponents_idealEx410Text_one`,
  `ideal_span_staircaseGenerators_idealEx410Text_one`: Example 4.10 for `I_text` in `ℚ[x, y, z]`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.10462`):
- Section 4.3, Example 4.10 (`main.tex:1152-1226`, Figure `\label{fig:3dstaircase}`).

## Formalization notes

In Example 4.10 (`main.tex:1153`), the prose writes `(y^3, y^2 z^5, x^2 y^2, x^2 z^3)` while
Figure `\label{fig:3dstaircase}` plots the staircase traversal for
`(y^3, y^2 z^5, x^2 y^2, x^3 z^3)`; both ideals and their Algorithm 4 outputs are formalized here.
-/

public section

namespace Papers.arxiv_2101_10462

open MvPolynomial
open scoped Pointwise Matrix BigOperators

/-! ### 1. 3-dimensional exponent and polyhedral helpers -/

section Helpers3D

/-- Exponent vector `(a, b, c) : Fin 3 →₀ ℕ`. -/
noncomputable def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

lemma exp3_def (a b c : ℕ) :
    exp3 a b c = Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c := by rfl

@[simp]
lemma exp3_apply_zero (a b c : ℕ) : exp3 a b c 0 = a := by simp [exp3]

@[simp]
lemma exp3_apply_one (a b c : ℕ) : exp3 a b c 1 = b := by simp [exp3]

@[simp]
lemma exp3_apply_two (a b c : ℕ) : exp3 a b c 2 = c := by simp [exp3]

lemma exp3_le_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} :
    exp3 a₁ b₁ c₁ ≤ exp3 a₂ b₂ c₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂ := by
  rw [Finsupp.le_def]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩,
    fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> simpa⟩

lemma exp3_eta (α : Fin 3 →₀ ℕ) : exp3 (α 0) (α 1) (α 2) = α := by
  ext i; fin_cases i <;> simp

lemma monomial_exp3 (a b c : ℕ) :
    monomial (exp3 a b c) (1 : ℚ) = X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  rw [exp3_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  match i with
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl) | ⟨2, _⟩ => Or.inr (Or.inr rfl)

private lemma forall_fin_three (P : Fin 3 → Prop) : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by
    rcases fin3_eq i with rfl | rfl | rfl <;> assumption⟩

private lemma forall_fin_seven (P : Fin 7 → Prop) :
    (∀ i : Fin 7, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩, fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ i ↦ ?_⟩
  fin_cases i <;> assumption

private lemma natCeilVec_one_exp3 (α : Fin 3 →₀ ℕ) : natCeilVec ((1 : ℝ) • expToReal α) = α := by
  ext i; simp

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

private lemma mem_np_of_conv3 {I : Ideal (MvPolynomial (Fin 3) ℚ)}
    {v₀ v₁ v₂ x : Fin 3 → ℝ} (hv₀ : v₀ ∈ newtonPolytope I)
    (hv₁ : v₁ ∈ newtonPolytope I) (hv₂ : v₂ ∈ newtonPolytope I)
    (t₀ t₁ t₂ : ℝ) (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (htsum : t₀ + t₁ + t₂ = 1) (hle : ∀ j : Fin 3, t₀ * v₀ j + t₁ * v₁ j + t₂ * v₂ j ≤ x j) :
    x ∈ newtonPolyhedron I := by
  have hconv : t₀ • v₀ + t₁ • v₁ + t₂ • v₂ ∈ newtonPolytope I := by
    by_cases h01 : t₀ + t₁ = 0
    · have h0 : t₀ = 0 := by linarith
      have h1 : t₁ = 0 := by linarith
      have h2 : t₂ = 1 := by linarith
      simpa [h0, h1, h2] using hv₂
    · have h01_pos : 0 < t₀ + t₁ := lt_of_le_of_ne (add_nonneg ht₀ ht₁) (Ne.symm h01)
      let w := (t₀ / (t₀ + t₁)) • v₀ + (t₁ / (t₀ + t₁)) • v₁
      have hw : w ∈ newtonPolytope I :=
        (convex_newtonPolytope I) hv₀ hv₁ (div_nonneg ht₀ h01_pos.le)
          (div_nonneg ht₁ h01_pos.le) (by field_simp [h01])
      have hcomb : t₀ • v₀ + t₁ • v₁ + t₂ • v₂ = (t₀ + t₁) • w + t₂ • v₂ := by
        ext i; simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [h01]
      rw [hcomb]; exact (convex_newtonPolytope I) hw hv₂ h01_pos.le ht₂ htsum
  exact mem_newtonPolyhedron_iff_exists_le.mpr ⟨_, hconv, fun j ↦ by simpa using hle j⟩

private lemma realPower_one_of_matrix73 {I : Ideal (MvPolynomial (Fin 3) ℚ)}
    {A : Matrix (Fin 7) (Fin 3) ℕ} {c : Fin 7 → ℕ}
    (hpres : IsNonnegMatrixPresentation I A c) (G : Finset (ℕ × ℕ × ℕ))
    (hanti : ∀ p ∈ G, ∀ q ∈ G, p ≠ q → ¬ (p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2))
    (hmemG : ∀ p ∈ G, ∀ i : Fin 7, c i ≤ A i 0 * p.1 + A i 1 * p.2.1 + A i 2 * p.2.2)
    (hclamp : ∀ α : Fin 3 →₀ ℕ,
      (∀ i : Fin 7, c i ≤ A i 0 * α 0 + A i 1 * α 1 + A i 2 * α 2) →
      ∃ p ∈ G, p.1 ≤ α 0 ∧ p.2.1 ≤ α 1 ∧ p.2.2 ≤ α 2) :
    realPower I 1 = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        ((G.image (fun p ↦ exp3 p.1 p.2.1 p.2.2) : Finset (Fin 3 →₀ ℕ)) :
          Set (Fin 3 →₀ ℕ))) ∧
      minimalMonomialFinset (realPower I 1) = G.image (fun p ↦ exp3 p.1 p.2.1 p.2.2) := by
  have hspan : realPower I 1 = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      ((G.image (fun p ↦ exp3 p.1 p.2.1 p.2.2) : Finset (Fin 3 →₀ ℕ)) :
        Set (Fin 3 →₀ ℕ))) := by
    refine le_antisymm ?_ ?_
    · rw [realPower_def, Ideal.span_le]; rintro _ ⟨α, hα, rfl⟩
      have hmem : monomial α (1 : ℚ) ∈ realPower I 1 := by
        rw [monomial_one_mem_realPower_iff_of_pos one_pos]; exact hα
      rw [mem_realPower_iff_of_isNonnegMatrixPresentation hpres one_pos] at hmem
      have hnat : ∀ i : Fin 7, c i ≤ A i 0 * α 0 + A i 1 * α 1 + A i 2 * α 2 := fun i ↦ by
        have hi := hmem i
        simp only [one_mul, dotProduct, Fin.sum_univ_three, expToReal_apply] at hi
        exact_mod_cast hi
      obtain ⟨p, hpG, h0, h1, h2⟩ := hclamp α hnat
      exact monomial_one_mem_of_le (by rw [← exp3_eta α, exp3_le_iff]; exact ⟨h0, h1, h2⟩)
        (Ideal.subset_span ⟨exp3 p.1 p.2.1 p.2.2,
          by simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]; exact ⟨p, hpG, rfl⟩,
          rfl⟩)
    · rw [Ideal.span_le]; rintro _ ⟨α, hα, rfl⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hα
      obtain ⟨p, hpG, rfl⟩ := hα
      change monomial (exp3 p.1 p.2.1 p.2.2) (1 : ℚ) ∈ realPower I 1
      rw [mem_realPower_iff_of_isNonnegMatrixPresentation hpres one_pos]
      intro i
      simp only [one_mul, dotProduct, Fin.sum_univ_three, expToReal_apply,
        exp3_apply_zero, exp3_apply_one, exp3_apply_two]
      exact_mod_cast hmemG p hpG i
  refine ⟨hspan, ?_⟩
  rw [← Finset.coe_inj, coe_minimalMonomialFinset]; symm
  refine ((isMonomialIdeal_realPower I 1).eq_minimalMonomialExponents_iff).mpr ⟨?_, hspan⟩
  intro a ha b hb hne hle
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
  obtain ⟨p, hpG, rfl⟩ := ha; obtain ⟨q, hqG, rfl⟩ := hb
  exact hanti p hpG q hqG (fun heq ↦ hne (heq ▸ rfl)) (exp3_le_iff.mp hle)

private lemma minimalMonomialFinset_four_exp3 {I : Ideal (MvPolynomial (Fin 3) ℚ)}
    {v₀ v₁ v₂ v₃ : Fin 3 →₀ ℕ}
    (hspan : I = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      (({v₀, v₁, v₂, v₃} : Finset (Fin 3 →₀ ℕ)) : Set (Fin 3 →₀ ℕ))))
    (hanti : ∀ a ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin 3 →₀ ℕ)),
      ∀ b ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin 3 →₀ ℕ)), a ≠ b → ¬ a ≤ b) :
    minimalMonomialFinset I = {v₀, v₁, v₂, v₃} := by
  have hI : IsMonomialIdeal I := hspan ▸ isMonomialIdeal_span_monomial_image _
  rw [← Finset.coe_inj, coe_minimalMonomialFinset]; symm
  refine (hI.eq_minimalMonomialExponents_iff).mpr ⟨fun a ha b hb hne hle ↦
    hanti a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne hle, by simpa using hspan⟩

private lemma ex410StartPoints {I : Ideal (MvPolynomial (Fin 3) ℚ)}
    {v₀ v₁ v₂ v₃ : Fin 3 →₀ ℕ} (hmin : minimalMonomialFinset I = {v₀, v₁, v₂, v₃})
    (xMax : ℕ)
    (hmin0 : v₀ 0 ⊓ (v₁ 0 ⊓ (v₂ 0 ⊓ v₃ 0)) = 0)
    (hmax0 : v₀ 0 ⊔ (v₁ 0 ⊔ (v₂ 0 ⊔ v₃ 0)) = xMax)
    (hmin1 : v₀ 1 ⊓ (v₁ 1 ⊓ (v₂ 1 ⊓ v₃ 1)) = 0)
    (hmax1 : v₀ 1 ⊔ (v₁ 1 ⊔ (v₂ 1 ⊔ v₃ 1)) = 3)
    (hmin2 : v₀ 2 ⊓ (v₁ 2 ⊓ (v₂ 2 ⊓ v₃ 2)) = 0)
    (hmax2 : v₀ 2 ⊔ (v₁ 2 ⊔ (v₂ 2 ⊔ v₃ 2)) = 5)
    {S : Finset (Fin 3 →₀ ℕ)}
    (hS : ∀ α : Fin 3 →₀ ℕ, α ∈ S ↔ α 0 ≤ xMax ∧ α 1 = 0 ∧ α 2 = 5) :
    staircaseStartPoints I 1 (by omega) = S := by
  have hsv : scaledVertices I 1 = {v₀, v₁, v₂, v₃} := by
    rw [scaledVertices_def, hmin]
    simp only [Finset.image_insert, Finset.image_singleton, natCeilVec_one_exp3]
  have hne : (scaledVertices I 1).Nonempty := by rw [hsv]; simp
  have hlo : ∀ k, v₀ k ⊓ (v₁ k ⊓ (v₂ k ⊓ v₃ k)) = 0 → minScaledVertexCoord I 1 k = 0 :=
    fun k hk ↦ by rw [minScaledVertexCoord_eq_inf' hne]; simp [hsv, hk]
  have hhi : ∀ k m, v₀ k ⊔ (v₁ k ⊔ (v₂ k ⊔ v₃ k)) = m → maxScaledVertexCoord I 1 k = m :=
    fun k m hm ↦ by rw [maxScaledVertexCoord_def, hsv]; simpa using hm
  ext α
  rw [mem_staircaseStartPoints_iff, mem_hyperrectLatticePoints_iff_bounds, forall_fin_three,
    show secondLastCoord (by omega : 2 ≤ 3) = 1 from Fin.ext (by simp),
    show lastCoord (by omega : 0 < 3) = 2 from Fin.ext (by simp),
    hlo 0 hmin0, hhi 0 xMax hmax0, hlo 1 hmin1, hhi 1 3 hmax1, hlo 2 hmin2, hhi 2 5 hmax2, hS]
  constructor
  · rintro ⟨⟨_, ⟨_, h0⟩, _, _⟩, h1, h2⟩; exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩; refine ⟨⟨hne, ⟨Nat.zero_le _, h0⟩, ?_, ?_⟩, h1, h2⟩ <;> omega

end Helpers3D

/-! ### 2. Computable 3-dimensional staircase loop bridge -/

section StaircaseBridge3D

private def simLoop3 (k : ℕ) (xMax : ℤ) (inNP : ℤ × ℤ × ℤ → Bool) (a b : ℤ × ℤ × ℤ) :
    List (ℕ × ℕ × ℕ) × List (ℤ × ℤ × ℤ) :=
  match k with
  | 0 => ([], [])
  | k + 1 =>
    if 0 ≤ a.1 ∧ a.1 ≤ xMax ∧ 0 ≤ a.2.1 ∧ a.2.1 ≤ 3 ∧ 0 ≤ a.2.2 ∧ a.2.2 ≤ 5 then
      if inNP a then
        let res := simLoop3 k xMax inNP (a.1, a.2.1, a.2.2 - 1) a
        (res.1, a :: res.2)
      else
        let res := simLoop3 k xMax inNP (a.1, a.2.1 + 1, a.2.2) a
        (if inNP b then (b.1.toNat, b.2.1.toNat, b.2.2.toNat) :: res.1 else res.1, a :: res.2)
    else
      (if inNP b then [(b.1.toNat, b.2.1.toNat, b.2.2.toNat)] else [], [])

private lemma staircaseLoopRun_eq_simLoop3 {I : Ideal (MvPolynomial (Fin 3) ℚ)}
    (xMax : ℕ) (inNP : ℤ × ℤ × ℤ → Bool)
    (hhyp : ∀ a : Fin 3 → ℤ, intToReal a ∈ hyperrect I 1 ↔
      0 ≤ a 0 ∧ a 0 ≤ (xMax : ℤ) ∧ 0 ≤ a 1 ∧ a 1 ≤ 3 ∧ 0 ≤ a 2 ∧ a 2 ≤ 5)
    (hnp : ∀ a : Fin 3 → ℤ, intToReal a ∈ (1 : ℝ) • newtonPolyhedron I ↔
      inNP (a 0, a 1, a 2) = true) :
    ∀ (k : ℕ) (a b : Fin 3 → ℤ), Int.toNat (4 - a 1) + Int.toNat (a 2 + 1) < k →
      (∀ α : Fin 3 →₀ ℕ, α ∈ (staircaseLoopRun I 1 (by omega) a b).1 ↔
        ∃ p ∈ (simLoop3 k xMax inNP (a 0, a 1, a 2) (b 0, b 1, b 2)).1,
          exp3 p.1 p.2.1 p.2.2 = α) ∧
      (∀ x : Fin 3 → ℤ, x ∈ (staircaseLoopRun I 1 (by omega) a b).2 ↔
        ∃ q ∈ (simLoop3 k xMax inNP (a 0, a 1, a 2) (b 0, b 1, b 2)).2,
          ![q.1, q.2.1, q.2.2] = x) := by
  have hvec : ∀ x : Fin 3 → ℤ, ![x 0, x 1, x 2] = x := fun x ↦ by
    ext i; rcases fin3_eq i with rfl | rfl | rfl <;> rfl
  have hnonneg : ∀ x : Fin 3 → ℤ, nonnegIntToExp x = exp3 (x 0).toNat (x 1).toNat (x 2).toNat :=
    fun x ↦ by ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp
  have hdown : ∀ x : Fin 3 → ℤ,
      (stepDown (by omega : 2 ≤ 3) x 0, stepDown (by omega : 2 ≤ 3) x 1,
        stepDown (by omega : 2 ≤ 3) x 2) = (x 0, x 1, x 2 - 1) := fun x ↦ by
    simp [stepDown_apply, show lastCoord (by omega : 0 < 3) = 2 from Fin.ext (by simp)]
  have hright : ∀ x : Fin 3 → ℤ,
      (stepRight (by omega : 2 ≤ 3) x 0, stepRight (by omega : 2 ≤ 3) x 1,
        stepRight (by omega : 2 ≤ 3) x 2) = (x 0, x 1 + 1, x 2) := fun x ↦ by
    simp [stepRight_apply, show secondLastCoord (by omega : 2 ≤ 3) = 1 from Fin.ext (by simp)]
  intro k
  induction k with
  | zero => intro a b hk; omega
  | succ k ih =>
    intro a b hk
    by_cases ha_in : 0 ≤ a 0 ∧ a 0 ≤ (xMax : ℤ) ∧ 0 ≤ a 1 ∧ a 1 ≤ 3 ∧ 0 ≤ a 2 ∧ a 2 ≤ 5
    · have ha_hyp : intToReal a ∈ hyperrect I 1 := (hhyp a).mpr ha_in
      have hc : 0 ≤ (a 0, a 1, a 2).1 ∧ (a 0, a 1, a 2).1 ≤ (xMax : ℤ) ∧
          0 ≤ (a 0, a 1, a 2).2.1 ∧ (a 0, a 1, a 2).2.1 ≤ 3 ∧
          0 ≤ (a 0, a 1, a 2).2.2 ∧ (a 0, a 1, a 2).2.2 ≤ 5 := ha_in
      by_cases hain : inNP (a 0, a 1, a 2) = true
      · have ih' := ih (stepDown (by omega : 2 ≤ 3) a) a (by
          rw [show stepDown (by omega : 2 ≤ 3) a 1 = a 1 from by
            simp [stepDown_apply, show lastCoord (by omega : 0 < 3) = 2 from Fin.ext (by simp)],
            show stepDown (by omega : 2 ≤ 3) a 2 = a 2 - 1 from by
            simp [stepDown_apply, show lastCoord (by omega : 0 < 3) = 2 from Fin.ext (by simp)]]
          omega)
        rw [hdown] at ih'
        rw [staircaseLoopRun_step_int ha_hyp ((hnp a).mpr hain)]
        simp only [simLoop3, hc, hain, and_self, ↓reduceIte]
        refine ⟨ih'.1, fun x ↦ ?_⟩
        rw [Finset.mem_insert, ih'.2]
        simp only [List.mem_cons]
        constructor
        · rintro (hx_eq | ⟨q, hq_mem, hq_eq⟩)
          · exact ⟨(a 0, a 1, a 2), Or.inl rfl, (hvec a).trans hx_eq.symm⟩
          · exact ⟨q, Or.inr hq_mem, hq_eq⟩
        · rintro ⟨q, rfl | hq_mem, rfl⟩
          · exact Or.inl (by dsimp only; exact hvec a)
          · exact Or.inr ⟨q, hq_mem, rfl⟩
      · have han : intToReal a ∉ (1 : ℝ) • newtonPolyhedron I := fun h ↦ hain ((hnp a).mp h)
        have ih' := ih (stepRight (by omega : 2 ≤ 3) a) a (by
          rw [show stepRight (by omega : 2 ≤ 3) a 1 = a 1 + 1 from by
            simp [stepRight_apply, show secondLastCoord (by omega : 2 ≤ 3) = 1 from
              Fin.ext (by simp)],
            show stepRight (by omega : 2 ≤ 3) a 2 = a 2 from by
            simp [stepRight_apply, show secondLastCoord (by omega : 2 ≤ 3) = 1 from
              Fin.ext (by simp)]]
          omega)
        rw [hright] at ih'
        by_cases hbin : inNP (b 0, b 1, b 2) = true
        · rw [staircaseLoopRun_step_ext_of_mem ha_hyp han ((hnp b).mpr hbin)]
          simp only [simLoop3, hc, hain, hbin, and_self, ↓reduceIte, Bool.false_eq_true]
          refine ⟨fun α ↦ ?_, fun x ↦ ?_⟩
          · rw [Finset.mem_insert, ih'.1]
            simp only [List.mem_cons]
            constructor
            · rintro (hα_eq | ⟨p, hp_mem, hp_eq⟩)
              · exact ⟨((b 0).toNat, (b 1).toNat, (b 2).toNat), Or.inl rfl,
                  by dsimp only; exact (hnonneg b).symm.trans hα_eq.symm⟩
              · exact ⟨p, Or.inr hp_mem, hp_eq⟩
            · rintro ⟨p, rfl | hp_mem, rfl⟩
              · exact Or.inl (by dsimp only; exact (hnonneg b).symm)
              · exact Or.inr ⟨p, hp_mem, rfl⟩
          · rw [Finset.mem_insert, ih'.2]
            simp only [List.mem_cons]
            constructor
            · rintro (hx_eq | ⟨q, hq_mem, hq_eq⟩)
              · exact ⟨(a 0, a 1, a 2), Or.inl rfl, (hvec a).trans hx_eq.symm⟩
              · exact ⟨q, Or.inr hq_mem, hq_eq⟩
            · rintro ⟨q, rfl | hq_mem, rfl⟩
              · exact Or.inl (by dsimp only; exact hvec a)
              · exact Or.inr ⟨q, hq_mem, rfl⟩
        · have hbn : intToReal b ∉ (1 : ℝ) • newtonPolyhedron I := fun h ↦ hbin ((hnp b).mp h)
          rw [staircaseLoopRun_step_ext_of_notMem ha_hyp han hbn]
          simp only [simLoop3, hc, hain, hbin, and_self, ↓reduceIte, Bool.false_eq_true]
          refine ⟨ih'.1, fun x ↦ ?_⟩
          rw [Finset.mem_insert, ih'.2]
          simp only [List.mem_cons]
          constructor
          · rintro (hx_eq | ⟨q, hq_mem, hq_eq⟩)
            · exact ⟨(a 0, a 1, a 2), Or.inl rfl, (hvec a).trans hx_eq.symm⟩
            · exact ⟨q, Or.inr hq_mem, hq_eq⟩
          · rintro ⟨q, rfl | hq_mem, rfl⟩
            · exact Or.inl (by dsimp only; exact hvec a)
            · exact Or.inr ⟨q, hq_mem, rfl⟩
    · have ha_hyp : intToReal a ∉ hyperrect I 1 := by rwa [hhyp]
      have hc : ¬ (0 ≤ (a 0, a 1, a 2).1 ∧ (a 0, a 1, a 2).1 ≤ (xMax : ℤ) ∧
          0 ≤ (a 0, a 1, a 2).2.1 ∧ (a 0, a 1, a 2).2.1 ≤ 3 ∧
          0 ≤ (a 0, a 1, a 2).2.2 ∧ (a 0, a 1, a 2).2.2 ≤ 5) := ha_in
      by_cases hbin : inNP (b 0, b 1, b 2) = true
      · rw [staircaseLoopRun_step_out_of_mem ha_hyp ((hnp b).mpr hbin)]
        simp [simLoop3, hc, hbin, hnonneg, eq_comm]
      · have hbn : intToReal b ∉ (1 : ℝ) • newtonPolyhedron I := fun h ↦ hbin ((hnp b).mp h)
        rw [staircaseLoopRun_step_out_of_notMem ha_hyp hbn]
        simp [simLoop3, hc, hbin]

private lemma ex410Hyperrect_iff {I : Ideal (MvPolynomial (Fin 3) ℚ)}
    {v₀ v₁ v₂ v₃ : Fin 3 →₀ ℕ} (hmin : minimalMonomialFinset I = {v₀, v₁, v₂, v₃}) (xMax : ℕ)
    (hmin0 : v₀ 0 ⊓ (v₁ 0 ⊓ (v₂ 0 ⊓ v₃ 0)) = 0)
    (hmax0 : v₀ 0 ⊔ (v₁ 0 ⊔ (v₂ 0 ⊔ v₃ 0)) = xMax)
    (hmin1 : v₀ 1 ⊓ (v₁ 1 ⊓ (v₂ 1 ⊓ v₃ 1)) = 0) (hmax1 : v₀ 1 ⊔ (v₁ 1 ⊔ (v₂ 1 ⊔ v₃ 1)) = 3)
    (hmin2 : v₀ 2 ⊓ (v₁ 2 ⊓ (v₂ 2 ⊓ v₃ 2)) = 0) (hmax2 : v₀ 2 ⊔ (v₁ 2 ⊔ (v₂ 2 ⊔ v₃ 2)) = 5)
    (a : Fin 3 → ℤ) :
    intToReal a ∈ hyperrect I 1 ↔
      0 ≤ a 0 ∧ a 0 ≤ (xMax : ℤ) ∧ 0 ≤ a 1 ∧ a 1 ≤ 3 ∧ 0 ≤ a 2 ∧ a 2 ≤ 5 := by
  have hsv : scaledVertices I 1 = {v₀, v₁, v₂, v₃} := by
    rw [scaledVertices_def, hmin]
    simp only [Finset.image_insert, Finset.image_singleton, natCeilVec_one_exp3]
  have hne : (scaledVertices I 1).Nonempty := by rw [hsv]; simp
  have hlo : ∀ k, v₀ k ⊓ (v₁ k ⊓ (v₂ k ⊓ v₃ k)) = 0 → minScaledVertexCoord I 1 k = 0 :=
    fun k hk ↦ by rw [minScaledVertexCoord_eq_inf' hne]; simp [hsv, hk]
  have hhi : ∀ k m, v₀ k ⊔ (v₁ k ⊔ (v₂ k ⊔ v₃ k)) = m → maxScaledVertexCoord I 1 k = m :=
    fun k m hm ↦ by rw [maxScaledVertexCoord_def, hsv]; simpa using hm
  rw [mem_hyperrect_iff, forall_fin_three, hlo 0 hmin0, hhi 0 xMax hmax0,
    hlo 1 hmin1, hhi 1 3 hmax1, hlo 2 hmin2, hhi 2 5 hmax2]
  simp only [hne, true_and, intToReal_apply, Nat.cast_zero]
  constructor
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    exact ⟨by exact_mod_cast h0l, by exact_mod_cast h0u,
      by exact_mod_cast (show ((0 : ℤ) : ℝ) ≤ (a 1 : ℝ) from by push_cast; exact h1l),
      by exact_mod_cast (show (a 1 : ℝ) ≤ ((3 : ℤ) : ℝ) from by push_cast; exact h1u),
      by exact_mod_cast (show ((0 : ℤ) : ℝ) ≤ (a 2 : ℝ) from by push_cast; exact h2l),
      by exact_mod_cast (show (a 2 : ℝ) ≤ ((5 : ℤ) : ℝ) from by push_cast; exact h2u)⟩
  · rintro ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩
    exact ⟨⟨by exact_mod_cast h0l, by exact_mod_cast h0u⟩,
      ⟨by exact_mod_cast h1l, by exact_mod_cast h1u⟩,
      ⟨by exact_mod_cast h2l, by exact_mod_cast h2u⟩⟩

private lemma cast_exp3_x05 (x : ℤ) (hx : 0 ≤ x) :
    (fun i : Fin 3 ↦ ((exp3 x.toNat 0 5 i : ℕ) : ℤ)) = ![x, 0, 5] := by
  ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp [Int.toNat_of_nonneg hx]

private lemma ex410_path_eq {I : Ideal (MvPolynomial (Fin 3) ℚ)}
    (xMax : ℕ) (xs : List ℤ) (inNP : ℤ × ℤ × ℤ → Bool)
    (hxs : ∀ x ∈ xs, 0 ≤ x)
    (hstart : ∀ a₀ : Fin 3 →₀ ℕ, a₀ ∈ staircaseStartPoints I 1 (by omega) ↔
      ∃ x ∈ xs, 0 ≤ x ∧ exp3 x.toNat 0 5 = a₀)
    (hhyp : ∀ a : Fin 3 → ℤ, intToReal a ∈ hyperrect I 1 ↔
      0 ≤ a 0 ∧ a 0 ≤ (xMax : ℤ) ∧ 0 ≤ a 1 ∧ a 1 ≤ 3 ∧ 0 ≤ a 2 ∧ a 2 ≤ 5)
    (hnp : ∀ a : Fin 3 → ℤ, intToReal a ∈ (1 : ℝ) • newtonPolyhedron I ↔
      inNP (a 0, a 1, a 2) = true)
    (y : Fin 3 → ℤ) :
    y ∈ staircasePath I 1 (by omega) ↔
      ∃ x ∈ xs, ∃ q ∈ (simLoop3 11 xMax inNP (x, 0, 5) (x, 0, 5)).2,
        ![q.1, q.2.1, q.2.2] = y := by
  have hbridge := staircaseLoopRun_eq_simLoop3 xMax inNP hhyp hnp
  rw [mem_staircasePath_iff]
  constructor
  · rintro ⟨a₀, ha₀, hy⟩
    obtain ⟨x, hx, hx0, rfl⟩ := (hstart a₀).mp ha₀
    rw [staircaseLoopPath_def, cast_exp3_x05 x hx0] at hy
    obtain ⟨q, hq, rfl⟩ := (hbridge 11 ![x, 0, 5] ![x, 0, 5] (by simp)).2 y |>.mp hy
    exact ⟨x, hx, q, hq, rfl⟩
  · rintro ⟨x, hx, q, hq, rfl⟩
    have hx0 := hxs x hx
    refine ⟨exp3 x.toNat 0 5, (hstart _).mpr ⟨x, hx, hx0, rfl⟩, ?_⟩
    rw [staircaseLoopPath_def, cast_exp3_x05 x hx0]
    exact (hbridge 11 ![x, 0, 5] ![x, 0, 5] (by simp)).2 _ |>.mpr ⟨q, hq, rfl⟩

private lemma ex410_path_filter_eq {I : Ideal (MvPolynomial (Fin 3) ℚ)}
    (xMax : ℕ) (xs : List ℤ) (inNP : ℤ × ℤ × ℤ → Bool) (keep : ℤ × ℤ × ℤ → Bool)
    (P : Finset (Fin 3 → ℤ))
    (hP : ∀ y : Fin 3 → ℤ, y ∈ P ↔
      y ∈ staircasePath I 1 (by omega) ∧ keep (y 0, y 1, y 2) = true)
    (hxs : ∀ x ∈ xs, 0 ≤ x)
    (hstart : ∀ a₀ : Fin 3 →₀ ℕ, a₀ ∈ staircaseStartPoints I 1 (by omega) ↔
      ∃ x ∈ xs, 0 ≤ x ∧ exp3 x.toNat 0 5 = a₀)
    (hhyp : ∀ a : Fin 3 → ℤ, intToReal a ∈ hyperrect I 1 ↔
      0 ≤ a 0 ∧ a 0 ≤ (xMax : ℤ) ∧ 0 ≤ a 1 ∧ a 1 ≤ 3 ∧ 0 ≤ a 2 ∧ a 2 ≤ 5)
    (hnp : ∀ a : Fin 3 → ℤ, intToReal a ∈ (1 : ℝ) • newtonPolyhedron I ↔
      inNP (a 0, a 1, a 2) = true)
    (L : Finset (ℤ × ℤ × ℤ))
    (hdec : (xs.flatMap fun x ↦
      ((simLoop3 11 xMax inNP (x, 0, 5) (x, 0, 5)).2.filter keep)).toFinset = L) :
    P = L.image (fun q ↦ ![q.1, q.2.1, q.2.2]) := by
  ext y
  rw [hP, ex410_path_eq xMax xs inNP hxs hstart hhyp hnp, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, q, hq, rfl⟩, hqk⟩
    refine ⟨q, ?_, rfl⟩
    rw [← hdec, List.mem_toFinset, List.mem_flatMap]
    exact ⟨x, hx, List.mem_filter.mpr ⟨hq, by simpa using hqk⟩⟩
  · rintro ⟨q, hqL, rfl⟩
    rw [← hdec, List.mem_toFinset, List.mem_flatMap] at hqL
    obtain ⟨x, hx, hqf⟩ := hqL
    obtain ⟨hq, hqk⟩ := List.mem_filter.mp hqf
    exact ⟨⟨x, hx, q, hq, rfl⟩, by simpa using hqk⟩

private lemma ex410_gens_eq {I : Ideal (MvPolynomial (Fin 3) ℚ)}
    (xMax : ℕ) (xs : List ℤ) (inNP : ℤ × ℤ × ℤ → Bool)
    (hxs : ∀ x ∈ xs, 0 ≤ x)
    (hstart : ∀ a₀ : Fin 3 →₀ ℕ, a₀ ∈ staircaseStartPoints I 1 (by omega) ↔
      ∃ x ∈ xs, 0 ≤ x ∧ exp3 x.toNat 0 5 = a₀)
    (hhyp : ∀ a : Fin 3 → ℤ, intToReal a ∈ hyperrect I 1 ↔
      0 ≤ a 0 ∧ a 0 ≤ (xMax : ℤ) ∧ 0 ≤ a 1 ∧ a 1 ≤ 3 ∧ 0 ≤ a 2 ∧ a 2 ≤ 5)
    (hnp : ∀ a : Fin 3 → ℤ, intToReal a ∈ (1 : ℝ) • newtonPolyhedron I ↔
      inNP (a 0, a 1, a 2) = true)
    (G : Finset (ℕ × ℕ × ℕ))
    (hdec : (xs.flatMap fun x ↦
      (simLoop3 11 xMax inNP (x, 0, 5) (x, 0, 5)).1).toFinset = G) :
    staircaseGeneratorExponents I 1 (by omega) = G.image (fun p ↦ exp3 p.1 p.2.1 p.2.2) := by
  have hbridge := staircaseLoopRun_eq_simLoop3 xMax inNP hhyp hnp
  ext α
  rw [staircaseGeneratorExponents_eq_of_two_le I 1 (by omega), Finset.mem_biUnion,
    Finset.mem_image]
  constructor
  · rintro ⟨a₀, ha₀, hα⟩
    obtain ⟨x, hx, hx0, rfl⟩ := (hstart a₀).mp ha₀
    rw [staircaseLoopGens_def, cast_exp3_x05 x hx0] at hα
    obtain ⟨p, hp, rfl⟩ := (hbridge 11 ![x, 0, 5] ![x, 0, 5] (by simp)).1 α |>.mp hα
    exact ⟨p, by rw [← hdec, List.mem_toFinset, List.mem_flatMap]; exact ⟨x, hx, hp⟩, rfl⟩
  · rintro ⟨p, hpG, rfl⟩
    rw [← hdec, List.mem_toFinset, List.mem_flatMap] at hpG
    obtain ⟨x, hx, hp⟩ := hpG
    have hx0 := hxs x hx
    refine ⟨exp3 x.toNat 0 5, (hstart _).mpr ⟨x, hx, hx0, rfl⟩, ?_⟩
    rw [staircaseLoopGens_def, cast_exp3_x05 x hx0]
    exact (hbridge 11 ![x, 0, 5] ![x, 0, 5] (by simp)).1 _ |>.mpr ⟨p, hp, rfl⟩

end StaircaseBridge3D

/-! ### 3. Figure ideal `I_fig = (y^3, y^2 z^5, x^2 y^2, x^3 z^3)` -/

section Example410Fig

/-- The figure ideal `I_fig = (y^3, y^2 z^5, x^2 y^2, x^3 z^3)` of Example 4.10. -/
noncomputable def idealEx410Fig : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 1 ^ 3, X 1 ^ 2 * X 2 ^ 5, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 3 * X 2 ^ 3}

lemma idealEx410Fig_def :
    idealEx410Fig =
      Ideal.span {X 1 ^ 3, X 1 ^ 2 * X 2 ^ 5, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 3 * X 2 ^ 3} := by rfl

lemma idealEx410Fig_eq_span_exp3 :
    idealEx410Fig = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      ({exp3 0 3 0, exp3 0 2 5, exp3 2 2 0, exp3 3 0 3} : Finset (Fin 3 →₀ ℕ))) := by
  rw [idealEx410Fig_def]; congr 1; ext f
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, monomial_exp3, pow_zero, one_mul, mul_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]

lemma isMonomialIdeal_idealEx410Fig : IsMonomialIdeal idealEx410Fig := by
  rw [idealEx410Fig_eq_span_exp3]; exact isMonomialIdeal_span_monomial_image _

theorem minimalMonomialFinset_idealEx410Fig :
    minimalMonomialFinset idealEx410Fig =
      {exp3 0 3 0, exp3 0 2 5, exp3 2 2 0, exp3 3 0 3} := by
  refine minimalMonomialFinset_four_exp3 idealEx410Fig_eq_span_exp3 fun a ha b hb _ _ ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp_all [exp3_le_iff]

/-- Facet matrix for `NP(idealEx410Fig)`. -/
def matrixEx410Fig : Matrix (Fin 7) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 3, 0 => 0 | 3, 1 => 3 | 3, 2 => 2
    | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 1 | 5, 0 => 2 | 5, 1 => 3 | 5, 2 => 0
    | 6, 0 => 4 | 6, 1 => 5 | 6, 2 => 1

/-- Facet right-hand side `![0, 0, 0, 6, 6, 6, 15]` for `NP(idealEx410Fig)`. -/
def rhsEx410Fig : Fin 7 → ℕ :=
  fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 6 | 4 => 6 | 5 => 6 | 6 => 15

theorem isNonnegMatrixPresentation_idealEx410Fig :
    IsNonnegMatrixPresentation idealEx410Fig matrixEx410Fig rhsEx410Fig := by
  rw [isNonnegMatrixPresentation_iff]; ext x
  refine ⟨fun hx ↦ np_subset_of_matrix matrixEx410Fig rhsEx410Fig (fun α hα i ↦ ?_) hx, ?_⟩
  · rw [minimalMonomialFinset_idealEx410Fig] at hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [matrixEx410Fig, rhsEx410Fig, Fin.sum_univ_three]
  · rintro ⟨hx_orth, hAx⟩
    have hx0 := mem_nonnegOrthant_iff.mp hx_orth 0
    have hx1 := mem_nonnegOrthant_iff.mp hx_orth 1
    have hx2 := mem_nonnegOrthant_iff.mp hx_orth 2
    have h3 := hAx 3; have h4 := hAx 4; have h5 := hAx 5; have h6 := hAx 6
    simp only [matrixEx410Fig, rhsEx410Fig, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero]
      at h3 h4 h5 h6
    have hv : ∀ a b c, exp3 a b c ∈ minimalMonomialFinset idealEx410Fig →
        expToReal (exp3 a b c) ∈ newtonPolytope idealEx410Fig := fun a b c h ↦
      expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp h)
    have hv0 := hv 0 3 0 (by rw [minimalMonomialFinset_idealEx410Fig]; simp)
    have hv1 := hv 0 2 5 (by rw [minimalMonomialFinset_idealEx410Fig]; simp)
    have hv2 := hv 2 2 0 (by rw [minimalMonomialFinset_idealEx410Fig]; simp)
    have hv3 := hv 3 0 3 (by rw [minimalMonomialFinset_idealEx410Fig]; simp)
    have hmax : ∀ a b c : ℝ, 0 ≤ b → a ≤ b → 0 ≤ c → a ≤ c →
        max 0 a ≤ b ∧ max 0 a ≤ c ∧ a ≤ max 0 a := fun _ _ _ hb0 hb hc0 hc ↦
      ⟨max_le hb0 hb, max_le hc0 hc, le_max_right _ _⟩
    by_cases h1 : 3 ≤ x 0 ∧ 3 ≤ x 2
    · exact mem_newtonPolyhedron_iff_exists_le.mpr ⟨expToReal (exp3 3 0 3), hv3,
        fun j ↦ by rcases fin3_eq j with rfl | rfl | rfl <;> simp [hx1, h1.1, h1.2]⟩
    · by_cases h2 : x 0 ≤ x 2
      · have hx0_le : x 0 ≤ 3 := by by_contra hgt; push Not at hgt; exact h1 ⟨hgt.le, by linarith⟩
        obtain ⟨hm1, hm2, hmR⟩ := hmax (3 - x 0 - x 1) (1 - x 0 / 3) ((x 2 - x 0) / 5)
          (by linarith) (by linarith) (by linarith) (by linarith)
        refine mem_np_of_conv3 hv0 hv1 hv3 (1 - x 0 / 3 - max 0 (3 - x 0 - x 1))
          (max 0 (3 - x 0 - x 1)) (x 0 / 3) (sub_nonneg.mpr hm1) (le_max_left _ _)
          (div_nonneg hx0 (by norm_num)) (by ring) fun j ↦ ?_
        rcases fin3_eq j with rfl | rfl | rfl <;> simp <;> linarith
      · have hx2_le : x 2 ≤ 3 := by by_contra hgt; push Not at hgt; exact h1 ⟨by linarith, hgt.le⟩
        obtain ⟨hm1, hm2, hmR⟩ := hmax ((6 + x 2 - 3 * x 0) / 6) (1 - x 2 / 3)
          ((3 * x 1 + 2 * x 2 - 6) / 3) (by linarith) (by linarith) (by linarith) (by linarith)
        refine mem_np_of_conv3 hv0 hv2 hv3 (max 0 ((6 + x 2 - 3 * x 0) / 6))
          (1 - x 2 / 3 - max 0 ((6 + x 2 - 3 * x 0) / 6)) (x 2 / 3) (le_max_left _ _)
          (sub_nonneg.mpr hm1) (div_nonneg hx2 (by norm_num)) (by ring) fun j ↦ ?_
        rcases fin3_eq j with rfl | rfl | rfl <;> simp <;> linarith

private lemma realPower_idealEx410Fig_aux :
    realPower idealEx410Fig 1 = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        ((({(0, 2, 5), (0, 3, 0), (1, 2, 1), (2, 1, 2), (2, 2, 0), (3, 0, 3)} :
            Finset (ℕ × ℕ × ℕ)).image (fun p ↦ exp3 p.1 p.2.1 p.2.2) :
            Finset (Fin 3 →₀ ℕ)) : Set (Fin 3 →₀ ℕ))) ∧
      minimalMonomialFinset (realPower idealEx410Fig 1) =
        ({(0, 2, 5), (0, 3, 0), (1, 2, 1), (2, 1, 2), (2, 2, 0), (3, 0, 3)} :
          Finset (ℕ × ℕ × ℕ)).image (fun p ↦ exp3 p.1 p.2.1 p.2.2) := by
  refine realPower_one_of_matrix73 isNonnegMatrixPresentation_idealEx410Fig
    {(0, 2, 5), (0, 3, 0), (1, 2, 1), (2, 1, 2), (2, 2, 0), (3, 0, 3)}
    (by decide) (by decide) fun α hnat ↦ ?_
  have h3 := hnat 3; have h4 := hnat 4; have h5 := hnat 5; have h6 := hnat 6
  simp only [matrixEx410Fig, rhsEx410Fig, Matrix.of_apply] at h3 h4 h5 h6
  have hdec : ∀ a : Fin 4, ∀ b : Fin 4, ∀ c : Fin 6,
      (6 ≤ 3 * b.1 + 2 * c.1 ∧ 6 ≤ a.1 + 2 * b.1 + c.1 ∧
        6 ≤ 2 * a.1 + 3 * b.1 ∧ 15 ≤ 4 * a.1 + 5 * b.1 + c.1) →
      ∃ q ∈ ({(0, 2, 5), (0, 3, 0), (1, 2, 1), (2, 1, 2), (2, 2, 0), (3, 0, 3)} :
        Finset (ℕ × ℕ × ℕ)), q.1 ≤ a.1 ∧ q.2.1 ≤ b.1 ∧ q.2.2 ≤ c.1 := by decide
  obtain ⟨q, hqG, h0, h1, h2⟩ := hdec ⟨min (α 0) 3, Nat.lt_succ_of_le (min_le_right _ _)⟩
    ⟨min (α 1) 3, Nat.lt_succ_of_le (min_le_right _ _)⟩
    ⟨min (α 2) 5, Nat.lt_succ_of_le (min_le_right _ _)⟩
    ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  exact ⟨q, hqG, le_trans h0 (min_le_left _ _), le_trans h1 (min_le_left _ _),
    le_trans h2 (min_le_left _ _)⟩

theorem minimalMonomialFinset_realPower_idealEx410Fig_one :
    minimalMonomialFinset (realPower idealEx410Fig 1) =
      {exp3 0 2 5, exp3 0 3 0, exp3 1 2 1, exp3 2 1 2, exp3 2 2 0, exp3 3 0 3} := by
  rw [realPower_idealEx410Fig_aux.2]; simp only [Finset.image_insert, Finset.image_singleton]

theorem realPower_idealEx410Fig_one :
    realPower idealEx410Fig 1 = Ideal.span
      {X 1 ^ 2 * X 2 ^ 5, X 1 ^ 3, X 0 * X 1 ^ 2 * X 2, X 0 ^ 2 * X 1 * X 2 ^ 2,
        X 0 ^ 2 * X 1 ^ 2, X 0 ^ 3 * X 2 ^ 3} := by
  rw [realPower_idealEx410Fig_aux.1]; congr 1; ext f
  simp only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, monomial_exp3, pow_zero, pow_one, one_mul, mul_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]

theorem staircaseStartPoints_idealEx410Fig_one :
    staircaseStartPoints idealEx410Fig 1 (by omega) =
      {exp3 0 0 5, exp3 1 0 5, exp3 2 0 5, exp3 3 0 5} := by
  refine ex410StartPoints minimalMonomialFinset_idealEx410Fig 3
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) fun α ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · rintro (rfl | rfl | rfl | rfl) <;> simp
  · have hα : α = exp3 (α 0) 0 5 := by
      ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp [h1, h2]
    rw [hα]; interval_cases (α 0) <;> simp

private def npEx410Fig (p : ℤ × ℤ × ℤ) : Bool :=
  decide (0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
    6 ≤ 3 * p.2.1 + 2 * p.2.2 ∧ 6 ≤ p.1 + 2 * p.2.1 + p.2.2 ∧
    6 ≤ 2 * p.1 + 3 * p.2.1 ∧ 15 ≤ 4 * p.1 + 5 * p.2.1 + p.2.2)

private lemma ex410Fig_np_iff (a : Fin 3 → ℤ) :
    intToReal a ∈ (1 : ℝ) • newtonPolyhedron idealEx410Fig ↔
      npEx410Fig (a 0, a 1, a 2) = true := by
  rw [mem_smul_newtonPolyhedron_iff_of_isNonnegMatrixPresentation
    isNonnegMatrixPresentation_idealEx410Fig one_pos, mem_nonnegOrthant_iff, forall_fin_three,
    forall_fin_seven]
  simp only [npEx410Fig, decide_eq_true_eq, one_mul, intToReal_apply, dotProduct,
    Fin.sum_univ_three, matrixEx410Fig, rhsEx410Fig, Matrix.of_apply, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, _, _, _, h3, h4, h5, h6⟩
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2,
      by exact_mod_cast (show ((6 : ℤ) : ℝ) ≤ ((3 * a 1 + 2 * a 2 : ℤ) : ℝ) from by
        push_cast; linarith),
      by exact_mod_cast (show ((6 : ℤ) : ℝ) ≤ ((a 0 + 2 * a 1 + a 2 : ℤ) : ℝ) from by
        push_cast; linarith),
      by exact_mod_cast (show ((6 : ℤ) : ℝ) ≤ ((2 * a 0 + 3 * a 1 : ℤ) : ℝ) from by
        push_cast; linarith),
      by exact_mod_cast (show ((15 : ℤ) : ℝ) ≤ ((4 * a 0 + 5 * a 1 + a 2 : ℤ) : ℝ) from by
        push_cast; linarith)⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩,
      by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2,
      by have hz := (Int.cast_le (R := ℝ)).mpr h3; push_cast at hz; linarith,
      by have hz := (Int.cast_le (R := ℝ)).mpr h4; push_cast at hz; linarith,
      by have hz := (Int.cast_le (R := ℝ)).mpr h5; push_cast at hz; linarith,
      by have hz := (Int.cast_le (R := ℝ)).mpr h6; push_cast at hz; linarith⟩

private lemma ex410Fig_start_iff (a₀ : Fin 3 →₀ ℕ) :
    a₀ ∈ staircaseStartPoints idealEx410Fig 1 (by omega) ↔
      ∃ x ∈ ([0, 1, 2, 3] : List ℤ), 0 ≤ x ∧ exp3 x.toNat 0 5 = a₀ := by
  rw [staircaseStartPoints_idealEx410Fig_one]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, le_rfl, rfl⟩
    · exact ⟨1, Or.inr (Or.inl rfl), by omega, rfl⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inl rfl)), by omega, rfl⟩
    · exact ⟨3, Or.inr (Or.inr (Or.inr rfl)), by omega, rfl⟩
  · rintro ⟨x, rfl | rfl | rfl | rfl, _, rfl⟩ <;> simp

private lemma ex410Fig_hyp_iff :
    ∀ a : Fin 3 → ℤ, intToReal a ∈ hyperrect idealEx410Fig 1 ↔
      0 ≤ a 0 ∧ a 0 ≤ (3 : ℤ) ∧ 0 ≤ a 1 ∧ a 1 ≤ 3 ∧ 0 ≤ a 2 ∧ a 2 ≤ 5 :=
  ex410Hyperrect_iff minimalMonomialFinset_idealEx410Fig 3
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Exact set of 24 interior path points `\mathcal{P}_{int}(I_fig, 1)` plotted in
`\label{fig:3dstaircase}`. -/
theorem staircaseIntPath_idealEx410Fig_one :
    staircaseIntPath idealEx410Fig 1 (by omega) =
      {![0, 2, 5], ![0, 3, 4], ![0, 3, 3], ![0, 3, 2], ![0, 3, 1], ![0, 3, 0],
       ![1, 2, 5], ![1, 2, 4], ![1, 2, 3], ![1, 2, 2], ![1, 2, 1], ![1, 3, 0],
       ![2, 1, 5], ![2, 1, 4], ![2, 1, 3], ![2, 1, 2], ![2, 2, 1], ![2, 2, 0],
       ![3, 0, 5], ![3, 0, 4], ![3, 0, 3], ![3, 1, 2], ![3, 2, 1], ![3, 2, 0]} := by
  let L : Finset (ℤ × ℤ × ℤ) :=
    {(0, 2, 5), (0, 3, 4), (0, 3, 3), (0, 3, 2), (0, 3, 1), (0, 3, 0),
     (1, 2, 5), (1, 2, 4), (1, 2, 3), (1, 2, 2), (1, 2, 1), (1, 3, 0),
     (2, 1, 5), (2, 1, 4), (2, 1, 3), (2, 1, 2), (2, 2, 1), (2, 2, 0),
     (3, 0, 5), (3, 0, 4), (3, 0, 3), (3, 1, 2), (3, 2, 1), (3, 2, 0)}
  have hpeq := ex410_path_filter_eq 3 [0, 1, 2, 3] npEx410Fig npEx410Fig
    (staircaseIntPath idealEx410Fig 1 (by omega))
    (fun y ↦ by rw [mem_staircaseIntPath_iff, ex410Fig_np_iff])
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega)
    ex410Fig_start_iff ex410Fig_hyp_iff ex410Fig_np_iff L (by decide)
  rw [hpeq]
  simp only [L, Finset.image_insert, Finset.image_singleton]

/-- Exact set of 10 exterior path points `\mathcal{P}_{ext}(I_fig, 1)` plotted in
`\label{fig:3dstaircase}`. -/
theorem staircaseExtPath_idealEx410Fig_one :
    staircaseExtPath idealEx410Fig 1 (by omega) =
      {![0, 0, 5], ![0, 1, 5], ![0, 2, 4], ![1, 0, 5], ![1, 1, 5],
       ![1, 2, 0], ![2, 0, 5], ![2, 1, 1], ![3, 0, 2], ![3, 1, 1]} := by
  let L : Finset (ℤ × ℤ × ℤ) :=
    {(0, 0, 5), (0, 1, 5), (0, 2, 4), (1, 0, 5), (1, 1, 5),
     (1, 2, 0), (2, 0, 5), (2, 1, 1), (3, 0, 2), (3, 1, 1)}
  have hpeq := ex410_path_filter_eq 3 [0, 1, 2, 3] npEx410Fig (fun q ↦ !npEx410Fig q)
    (staircaseExtPath idealEx410Fig 1 (by omega))
    (fun y ↦ by rw [mem_staircaseExtPath_iff, ex410Fig_np_iff]; simp)
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega)
    ex410Fig_start_iff ex410Fig_hyp_iff ex410Fig_np_iff L (by decide)
  rw [hpeq]
  simp only [L, Finset.image_insert, Finset.image_singleton]

/-- Exact output of Algorithm 4 on `I_fig` at `r = 1`, containing the 6 minimal generators plus
the 3 non-minimal slice generators `(1, 3, 0)`, `(3, 1, 2)`, `(3, 2, 0)`. -/
theorem staircaseGeneratorExponents_idealEx410Fig_one :
    staircaseGeneratorExponents idealEx410Fig 1 (by omega) =
      {exp3 0 2 5, exp3 0 3 0, exp3 1 2 1, exp3 1 3 0, exp3 2 1 2,
       exp3 2 2 0, exp3 3 0 3, exp3 3 1 2, exp3 3 2 0} := by
  let G : Finset (ℕ × ℕ × ℕ) :=
    {(0, 2, 5), (0, 3, 0), (1, 2, 1), (1, 3, 0), (2, 1, 2),
     (2, 2, 0), (3, 0, 3), (3, 1, 2), (3, 2, 0)}
  have hgeq := ex410_gens_eq 3 [0, 1, 2, 3] npEx410Fig
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega)
    ex410Fig_start_iff ex410Fig_hyp_iff ex410Fig_np_iff G (by decide)
  rw [hgeq]
  simp only [G, Finset.image_insert, Finset.image_singleton]

theorem ideal_span_staircaseGenerators_idealEx410Fig_one :
    Ideal.span (staircaseGenerators idealEx410Fig 1 (by omega) : Set (MvPolynomial (Fin 3) ℚ)) =
      realPower idealEx410Fig 1 :=
  ideal_span_staircaseGenerators_eq_realPower (by omega) isMonomialIdeal_idealEx410Fig zero_le_one

end Example410Fig

/-! ### 4. Text ideal `I_text = (y^3, y^2 z^5, x^2 y^2, x^2 z^3)` -/

section Example410Text

/-- The text ideal `I_text = (y^3, y^2 z^5, x^2 y^2, x^2 z^3)` of Example 4.10. -/
noncomputable def idealEx410Text : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 1 ^ 3, X 1 ^ 2 * X 2 ^ 5, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 2 * X 2 ^ 3}

lemma idealEx410Text_def :
    idealEx410Text =
      Ideal.span {X 1 ^ 3, X 1 ^ 2 * X 2 ^ 5, X 0 ^ 2 * X 1 ^ 2, X 0 ^ 2 * X 2 ^ 3} := by rfl

lemma idealEx410Text_eq_span_exp3 :
    idealEx410Text = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      ({exp3 0 3 0, exp3 0 2 5, exp3 2 2 0, exp3 2 0 3} : Finset (Fin 3 →₀ ℕ))) := by
  rw [idealEx410Text_def]; congr 1; ext f
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, monomial_exp3, pow_zero, one_mul, mul_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]

lemma isMonomialIdeal_idealEx410Text : IsMonomialIdeal idealEx410Text := by
  rw [idealEx410Text_eq_span_exp3]; exact isMonomialIdeal_span_monomial_image _

theorem minimalMonomialFinset_idealEx410Text :
    minimalMonomialFinset idealEx410Text =
      {exp3 0 3 0, exp3 0 2 5, exp3 2 2 0, exp3 2 0 3} := by
  refine minimalMonomialFinset_four_exp3 idealEx410Text_eq_span_exp3 fun a ha b hb _ _ ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp_all [exp3_le_iff]

/-- Facet matrix for `NP(idealEx410Text)`. -/
def matrixEx410Text : Matrix (Fin 7) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 3, 0 => 0 | 3, 1 => 3 | 3, 2 => 2
    | 4, 0 => 1 | 4, 1 => 1 | 4, 2 => 0 | 5, 0 => 3 | 5, 1 => 6 | 5, 2 => 4
    | 6, 0 => 6 | 6, 1 => 5 | 6, 2 => 1

/-- Facet right-hand side `![0, 0, 0, 6, 2, 18, 15]` for `NP(idealEx410Text)`. -/
def rhsEx410Text : Fin 7 → ℕ :=
  fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 6 | 4 => 2 | 5 => 18 | 6 => 15

theorem isNonnegMatrixPresentation_idealEx410Text :
    IsNonnegMatrixPresentation idealEx410Text matrixEx410Text rhsEx410Text := by
  rw [isNonnegMatrixPresentation_iff]; ext x
  refine ⟨fun hx ↦ np_subset_of_matrix matrixEx410Text rhsEx410Text (fun α hα i ↦ ?_) hx, ?_⟩
  · rw [minimalMonomialFinset_idealEx410Text] at hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl <;> fin_cases i <;>
      simp [matrixEx410Text, rhsEx410Text, Fin.sum_univ_three]
  · rintro ⟨hx_orth, hAx⟩
    have hx0 := mem_nonnegOrthant_iff.mp hx_orth 0
    have hx1 := mem_nonnegOrthant_iff.mp hx_orth 1
    have hx2 := mem_nonnegOrthant_iff.mp hx_orth 2
    have h3 := hAx 3; have h4 := hAx 4; have h5 := hAx 5; have h6 := hAx 6
    simp only [matrixEx410Text, rhsEx410Text, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero]
      at h3 h4 h5 h6
    have hv : ∀ a b c, exp3 a b c ∈ minimalMonomialFinset idealEx410Text →
        expToReal (exp3 a b c) ∈ newtonPolytope idealEx410Text := fun a b c h ↦
      expToReal_mem_newtonPolytope (mem_minimalMonomialFinset_iff.mp h)
    have hv0 := hv 0 3 0 (by rw [minimalMonomialFinset_idealEx410Text]; simp)
    have hv1 := hv 0 2 5 (by rw [minimalMonomialFinset_idealEx410Text]; simp)
    have hv2 := hv 2 2 0 (by rw [minimalMonomialFinset_idealEx410Text]; simp)
    have hv3 := hv 2 0 3 (by rw [minimalMonomialFinset_idealEx410Text]; simp)
    have hmax : ∀ a b c : ℝ, 0 ≤ b → a ≤ b → 0 ≤ c → a ≤ c →
        max 0 a ≤ b ∧ max 0 a ≤ c ∧ a ≤ max 0 a := fun _ _ _ hb0 hb hc0 hc ↦
      ⟨max_le hb0 hb, max_le hc0 hc, le_max_right _ _⟩
    by_cases h1 : 2 ≤ x 0 ∧ 3 ≤ x 2
    · exact mem_newtonPolyhedron_iff_exists_le.mpr ⟨expToReal (exp3 2 0 3), hv3,
        fun j ↦ by rcases fin3_eq j with rfl | rfl | rfl <;> simp [hx1, h1.1, h1.2]⟩
    · by_cases h2 : 3 * x 0 ≤ 2 * x 2
      · have hx0_le : x 0 ≤ 2 := by by_contra hgt; push Not at hgt; exact h1 ⟨hgt.le, by linarith⟩
        obtain ⟨hm1, hm2, hmR⟩ := hmax (3 - 3 * x 0 / 2 - x 1) (1 - x 0 / 2)
          ((x 2 - 3 * x 0 / 2) / 5) (by linarith) (by linarith) (by linarith) (by linarith)
        refine mem_np_of_conv3 hv0 hv1 hv3 (1 - x 0 / 2 - max 0 (3 - 3 * x 0 / 2 - x 1))
          (max 0 (3 - 3 * x 0 / 2 - x 1)) (x 0 / 2) (sub_nonneg.mpr hm1) (le_max_left _ _)
          (div_nonneg hx0 (by norm_num)) (by ring) fun j ↦ ?_
        rcases fin3_eq j with rfl | rfl | rfl <;> simp <;> linarith
      · have hx2_le : x 2 ≤ 3 := by by_contra hgt; push Not at hgt; exact h1 ⟨by linarith, hgt.le⟩
        obtain ⟨hm1, hm2, hmR⟩ := hmax (1 - x 0 / 2) (1 - x 2 / 3)
          ((3 * x 1 + 2 * x 2 - 6) / 3) (by linarith) (by linarith) (by linarith) (by linarith)
        refine mem_np_of_conv3 hv0 hv2 hv3 (max 0 (1 - x 0 / 2))
          (1 - x 2 / 3 - max 0 (1 - x 0 / 2)) (x 2 / 3) (le_max_left _ _)
          (sub_nonneg.mpr hm1) (div_nonneg hx2 (by norm_num)) (by ring) fun j ↦ ?_
        rcases fin3_eq j with rfl | rfl | rfl <;> simp <;> linarith

private lemma realPower_idealEx410Text_aux :
    realPower idealEx410Text 1 = Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        ((({(0, 2, 5), (0, 3, 0), (1, 1, 4), (1, 2, 1), (2, 0, 3), (2, 1, 2), (2, 2, 0)} :
            Finset (ℕ × ℕ × ℕ)).image (fun p ↦ exp3 p.1 p.2.1 p.2.2) :
            Finset (Fin 3 →₀ ℕ)) : Set (Fin 3 →₀ ℕ))) ∧
      minimalMonomialFinset (realPower idealEx410Text 1) =
        ({(0, 2, 5), (0, 3, 0), (1, 1, 4), (1, 2, 1), (2, 0, 3), (2, 1, 2), (2, 2, 0)} :
          Finset (ℕ × ℕ × ℕ)).image (fun p ↦ exp3 p.1 p.2.1 p.2.2) := by
  refine realPower_one_of_matrix73 isNonnegMatrixPresentation_idealEx410Text
    {(0, 2, 5), (0, 3, 0), (1, 1, 4), (1, 2, 1), (2, 0, 3), (2, 1, 2), (2, 2, 0)}
    (by decide) (by decide) fun α hnat ↦ ?_
  have h3 := hnat 3; have h4 := hnat 4; have h5 := hnat 5; have h6 := hnat 6
  simp only [matrixEx410Text, rhsEx410Text, Matrix.of_apply] at h3 h4 h5 h6
  have hdec : ∀ a : Fin 3, ∀ b : Fin 4, ∀ c : Fin 6,
      (6 ≤ 3 * b.1 + 2 * c.1 ∧ 2 ≤ a.1 + b.1 ∧
        18 ≤ 3 * a.1 + 6 * b.1 + 4 * c.1 ∧ 15 ≤ 6 * a.1 + 5 * b.1 + c.1) →
      ∃ q ∈ ({(0, 2, 5), (0, 3, 0), (1, 1, 4), (1, 2, 1), (2, 0, 3), (2, 1, 2), (2, 2, 0)} :
        Finset (ℕ × ℕ × ℕ)), q.1 ≤ a.1 ∧ q.2.1 ≤ b.1 ∧ q.2.2 ≤ c.1 := by decide
  obtain ⟨q, hqG, h0, h1, h2⟩ := hdec ⟨min (α 0) 2, Nat.lt_succ_of_le (min_le_right _ _)⟩
    ⟨min (α 1) 3, Nat.lt_succ_of_le (min_le_right _ _)⟩
    ⟨min (α 2) 5, Nat.lt_succ_of_le (min_le_right _ _)⟩
    ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  exact ⟨q, hqG, le_trans h0 (min_le_left _ _), le_trans h1 (min_le_left _ _),
    le_trans h2 (min_le_left _ _)⟩

theorem minimalMonomialFinset_realPower_idealEx410Text_one :
    minimalMonomialFinset (realPower idealEx410Text 1) =
      {exp3 0 2 5, exp3 0 3 0, exp3 1 1 4, exp3 1 2 1, exp3 2 0 3, exp3 2 1 2, exp3 2 2 0} := by
  rw [realPower_idealEx410Text_aux.2]; simp only [Finset.image_insert, Finset.image_singleton]

theorem realPower_idealEx410Text_one :
    realPower idealEx410Text 1 = Ideal.span
      {X 1 ^ 2 * X 2 ^ 5, X 1 ^ 3, X 0 * X 1 * X 2 ^ 4, X 0 * X 1 ^ 2 * X 2,
        X 0 ^ 2 * X 2 ^ 3, X 0 ^ 2 * X 1 * X 2 ^ 2, X 0 ^ 2 * X 1 ^ 2} := by
  rw [realPower_idealEx410Text_aux.1]; congr 1; ext f
  simp only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, monomial_exp3, pow_zero, pow_one, one_mul, mul_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]

theorem staircaseStartPoints_idealEx410Text_one :
    staircaseStartPoints idealEx410Text 1 (by omega) =
      {exp3 0 0 5, exp3 1 0 5, exp3 2 0 5} := by
  refine ex410StartPoints minimalMonomialFinset_idealEx410Text 2
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) fun α ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · rintro (rfl | rfl | rfl) <;> simp
  · have hα : α = exp3 (α 0) 0 5 := by
      ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp [h1, h2]
    rw [hα]; interval_cases (α 0) <;> simp

private def npEx410Text (p : ℤ × ℤ × ℤ) : Bool :=
  decide (0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
    6 ≤ 3 * p.2.1 + 2 * p.2.2 ∧ 2 ≤ p.1 + p.2.1 ∧
    18 ≤ 3 * p.1 + 6 * p.2.1 + 4 * p.2.2 ∧ 15 ≤ 6 * p.1 + 5 * p.2.1 + p.2.2)

private lemma ex410Text_np_iff (a : Fin 3 → ℤ) :
    intToReal a ∈ (1 : ℝ) • newtonPolyhedron idealEx410Text ↔
      npEx410Text (a 0, a 1, a 2) = true := by
  rw [mem_smul_newtonPolyhedron_iff_of_isNonnegMatrixPresentation
    isNonnegMatrixPresentation_idealEx410Text one_pos, mem_nonnegOrthant_iff, forall_fin_three,
    forall_fin_seven]
  simp only [npEx410Text, decide_eq_true_eq, one_mul, intToReal_apply, dotProduct,
    Fin.sum_univ_three, matrixEx410Text, rhsEx410Text, Matrix.of_apply, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, zero_add, add_zero]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, _, _, _, h3, h4, h5, h6⟩
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2,
      by exact_mod_cast (show ((6 : ℤ) : ℝ) ≤ ((3 * a 1 + 2 * a 2 : ℤ) : ℝ) from by
        push_cast; linarith),
      by exact_mod_cast (show ((2 : ℤ) : ℝ) ≤ ((a 0 + a 1 : ℤ) : ℝ) from by
        push_cast; linarith),
      by exact_mod_cast (show ((18 : ℤ) : ℝ) ≤ ((3 * a 0 + 6 * a 1 + 4 * a 2 : ℤ) : ℝ) from by
        push_cast; linarith),
      by exact_mod_cast (show ((15 : ℤ) : ℝ) ≤ ((6 * a 0 + 5 * a 1 + a 2 : ℤ) : ℝ) from by
        push_cast; linarith)⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩,
      by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2,
      by have hz := (Int.cast_le (R := ℝ)).mpr h3; push_cast at hz; linarith,
      by have hz := (Int.cast_le (R := ℝ)).mpr h4; push_cast at hz; linarith,
      by have hz := (Int.cast_le (R := ℝ)).mpr h5; push_cast at hz; linarith,
      by have hz := (Int.cast_le (R := ℝ)).mpr h6; push_cast at hz; linarith⟩

private lemma ex410Text_start_iff (a₀ : Fin 3 →₀ ℕ) :
    a₀ ∈ staircaseStartPoints idealEx410Text 1 (by omega) ↔
      ∃ x ∈ ([0, 1, 2] : List ℤ), 0 ≤ x ∧ exp3 x.toNat 0 5 = a₀ := by
  rw [staircaseStartPoints_idealEx410Text_one]
  simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, le_rfl, rfl⟩
    · exact ⟨1, Or.inr (Or.inl rfl), by omega, rfl⟩
    · exact ⟨2, Or.inr (Or.inr rfl), by omega, rfl⟩
  · rintro ⟨x, rfl | rfl | rfl, _, rfl⟩ <;> simp

private lemma ex410Text_hyp_iff :
    ∀ a : Fin 3 → ℤ, intToReal a ∈ hyperrect idealEx410Text 1 ↔
      0 ≤ a 0 ∧ a 0 ≤ (2 : ℤ) ∧ 0 ≤ a 1 ∧ a 1 ≤ 3 ∧ 0 ≤ a 2 ∧ a 2 ≤ 5 :=
  ex410Hyperrect_iff minimalMonomialFinset_idealEx410Text 2
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Exact output of Algorithm 4 on `I_text` at `r = 1`, containing the 7 minimal generators plus
the non-minimal slice generator `(1, 3, 0)`. -/
theorem staircaseGeneratorExponents_idealEx410Text_one :
    staircaseGeneratorExponents idealEx410Text 1 (by omega) =
      {exp3 0 2 5, exp3 0 3 0, exp3 1 1 4, exp3 1 2 1,
       exp3 1 3 0, exp3 2 0 3, exp3 2 1 2, exp3 2 2 0} := by
  let G : Finset (ℕ × ℕ × ℕ) :=
    {(0, 2, 5), (0, 3, 0), (1, 1, 4), (1, 2, 1),
     (1, 3, 0), (2, 0, 3), (2, 1, 2), (2, 2, 0)}
  have hgeq := ex410_gens_eq 2 [0, 1, 2] npEx410Text
    (fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega)
    ex410Text_start_iff ex410Text_hyp_iff ex410Text_np_iff G (by decide)
  rw [hgeq]
  simp only [G, Finset.image_insert, Finset.image_singleton]

theorem ideal_span_staircaseGenerators_idealEx410Text_one :
    Ideal.span
        (staircaseGenerators idealEx410Text 1 (by omega) : Set (MvPolynomial (Fin 3) ℚ)) =
      realPower idealEx410Text 1 :=
  ideal_span_staircaseGenerators_eq_realPower
    (by omega) isMonomialIdeal_idealEx410Text zero_le_one

end Example410Text

end Papers.arxiv_2101_10462
