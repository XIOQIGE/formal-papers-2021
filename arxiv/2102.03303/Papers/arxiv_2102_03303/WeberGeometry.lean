module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Yu. Uteshev and Elizaveta A. Semenova,
   "Length of a Full Steiner Tree as a Function of Terminal Coordinates", arXiv:2102.03303 (v1),
   https://arxiv.org/abs/2102.03303 (2021). Original paper copyright (c) 2021 Alexei Yu. Uteshev
   and Elizaveta A. Semenova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_03303.PlanarFoundations

import Mathlib.Geometry.Euclidean.Sphere.Ptolemy

/-!
# Multifacility Weber Objectives, Weight Triangles, and Launhardt–Pick Geometry

Formalizes Section 1 (`\label{F_Weber_m}`) and the geometric/trigonometric Launhardt–Pick theory
of Section 5 (`\label{Weber_uni}`, `\label{Q1}`, `\label{Q1_alt}`, `\label{k}`, `\label{cosine}`,
`\label{sine}`, `\label{SimTr}`, `\label{F_Weber}`, `\label{Cost4}`, `\label{Cost42}`) of Uteshev
and Semenova (`arXiv:2102.03303v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2102_03303

open scoped EuclideanGeometry RealInnerProductSpace
open EuclideanGeometry

/-! ### Section 1: Multifacility, Unifacility, and Bifacility Weber Objectives -/

/-- Multifacility Weber cost `\label{F_Weber_m}` summing terminal and facility pairs `k < r`. -/
noncomputable def weberCost {ℓ n : ℕ} (mT : Fin ℓ → Fin n → ℝ) (mF : Fin ℓ → Fin ℓ → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (W : Fin ℓ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ j : Fin n, ∑ r : Fin ℓ, mT r j * dist (W r) (P j)) +
    ∑ k : Fin ℓ, ∑ r ∈ Finset.univ.filter (k < ·), mF r k * dist (W r) (W k)

theorem weberCost_def {ℓ n : ℕ} (mT : Fin ℓ → Fin n → ℝ) (mF : Fin ℓ → Fin ℓ → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (W : Fin ℓ → EuclideanSpace ℝ (Fin 2)) :
    weberCost mT mF P W = (∑ j : Fin n, ∑ r : Fin ℓ, mT r j * dist (W r) (P j)) +
      ∑ k : Fin ℓ, ∑ r ∈ Finset.univ.filter (k < ·), mF r k * dist (W r) (W k) := by rfl

/-- Unifacility Weber cost `\label{Weber_uni}` / `\label{GFTn}` for `n` terminals. -/
noncomputable def unifacilityWeberCost {n : ℕ} (m : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (W : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin n, m j * dist W (P j)

theorem unifacilityWeberCost_def {n : ℕ} (m : Fin n → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2))
    (W : EuclideanSpace ℝ (Fin 2)) : unifacilityWeberCost m P W = ∑ j : Fin n,
        m j * dist W (P j) := by
  rfl

@[simp, grind =]
theorem unifacilityWeberCost_three (m₁ m₂ m₃ : ℝ) (P₁ P₂ P₃ W : EuclideanSpace ℝ (Fin 2)) :
    unifacilityWeberCost ![m₁, m₂, m₃] ![P₁, P₂, P₃] W =
      m₁ * dist W P₁ + m₂ * dist W P₂ + m₃ * dist W P₃ := by
  simp [unifacilityWeberCost_def, Fin.sum_univ_three, add_assoc]

theorem unifacilityWeberCost_eq_weberCost {n : ℕ} (m : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (W : EuclideanSpace ℝ (Fin 2)) :
    unifacilityWeberCost m P W = weberCost (ℓ := 1) (fun _ j ↦ m j) 0 P (fun _ ↦ W) := by
  simp [unifacilityWeberCost_def, weberCost_def]

/-- Bifacility four-terminal Weber cost `\label{F_Weber}`. -/
noncomputable def bifacilityWeberCost (m₁ m₂ m₃ m₄ m : ℝ)
    (P₁ P₂ P₃ P₄ W₁ W₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  m₁ * dist W₁ P₁ + m₂ * dist W₁ P₂ + m₃ * dist W₂ P₃ + m₄ * dist W₂ P₄ + m * dist W₁ W₂

theorem bifacilityWeberCost_def (m₁ m₂ m₃ m₄ m : ℝ)
    (P₁ P₂ P₃ P₄ W₁ W₂ : EuclideanSpace ℝ (Fin 2)) :
    bifacilityWeberCost m₁ m₂ m₃ m₄ m P₁ P₂ P₃ P₄ W₁ W₂ = m₁ * dist W₁ P₁ +
      m₂ * dist W₁ P₂ + m₃ * dist W₂ P₃ + m₄ * dist W₂ P₄ + m * dist W₁ W₂ := by rfl

theorem bifacilityWeberCost_eq_weberCost (m₁ m₂ m₃ m₄ m : ℝ)
    (P₁ P₂ P₃ P₄ W₁ W₂ : EuclideanSpace ℝ (Fin 2)) :
    bifacilityWeberCost m₁ m₂ m₃ m₄ m P₁ P₂ P₃ P₄ W₁ W₂ =
      weberCost ![![m₁, m₂, 0, 0], ![0, 0, m₃, m₄]] ![![0, 0], ![m, 0]]
        ![P₁, P₂, P₃, P₄] ![W₁, W₂] := by
  have h0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
  have h1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
  rw [bifacilityWeberCost_def, weberCost_def]; simp only [Fin.sum_univ_four, Fin.sum_univ_two,
    h0, h1, Finset.sum_singleton, Finset.sum_empty]; dsimp; rw [dist_comm W₂ W₁]; ring

/-- Printed multifacility Weber cost (line 73 of `arXiv:2102.03303v1`), where `r ≤ ℓ - 1`
(0-indexed `r.val + 1 < ℓ`) omits `r = ℓ - 1`. -/
noncomputable def weberCostPrinted {ℓ n : ℕ} (mT : Fin ℓ → Fin n → ℝ) (mF : Fin ℓ → Fin ℓ → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (W : Fin ℓ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ j : Fin n, ∑ r : Fin ℓ, mT r j * dist (W r) (P j)) +
    ∑ k : Fin ℓ, ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ k.val < r.val ∧ r.val + 1 < ℓ),
      mF r k * dist (W r) (W k)

theorem weberCostPrinted_def {ℓ n : ℕ} (mT : Fin ℓ → Fin n → ℝ) (mF : Fin ℓ → Fin ℓ → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (W : Fin ℓ → EuclideanSpace ℝ (Fin 2)) :
    weberCostPrinted mT mF P W = (∑ j : Fin n, ∑ r : Fin ℓ, mT r j * dist (W r) (P j)) +
      ∑ k : Fin ℓ, ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ k.val < r.val ∧ r.val + 1 < ℓ),
        mF r k * dist (W r) (W k) := by rfl

theorem weberCostPrinted_two_eq {n : ℕ} (mT : Fin 2 → Fin n → ℝ) (mF : Fin 2 → Fin 2 → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (W : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    weberCostPrinted mT mF P W = ∑ j : Fin n, ∑ r : Fin 2, mT r j * dist (W r) (P j) := by
  have hflt : ∀ k : Fin 2,
      Finset.univ.filter (fun r : Fin 2 ↦ k.val < r.val ∧ r.val + 1 < 2) = ∅ :=
    fun k ↦ by fin_cases k <;> decide
  rw [weberCostPrinted_def, Fin.sum_univ_two, hflt 0, hflt 1]; simp

/-- Line 73 erratum: for `ℓ = 2`, `mF 1 0 > 0`, and `W 0 ≠ W 1`,
    `weberCostPrinted < weberCost`. -/
theorem weberCostPrinted_lt_weberCost_two {n : ℕ} (mT : Fin 2 → Fin n → ℝ)
    (mF : Fin 2 → Fin 2 → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2))
    (W : Fin 2 → EuclideanSpace ℝ (Fin 2)) (hm : 0 < mF 1 0) (hW : W 0 ≠ W 1) :
    weberCostPrinted mT mF P W < weberCost mT mF P W := by
  have h0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
  have h1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
  rw [weberCostPrinted_two_eq, weberCost_def, Fin.sum_univ_two, h0, h1]
  simp only [Finset.sum_singleton, Finset.sum_empty, add_zero]
  linarith [mul_pos hm (dist_pos.mpr hW.symm)]

theorem weberCostPrinted_two_erratum_witness :
    weberCostPrinted (ℓ := 2) (n := 3) ![![1, 1, 0], ![0, 0, 1]] ![![0, 0], ![1, 0]]
      ![planarCoord 0 0, planarCoord 2 0, planarCoord 1 2]
      ![planarCoord 0 1, planarCoord 2 1] <
    weberCost (ℓ := 2) (n := 3) ![![1, 1, 0], ![0, 0, 1]] ![![0, 0], ![1, 0]]
      ![planarCoord 0 0, planarCoord 2 0, planarCoord 1 2]
      ![planarCoord 0 1, planarCoord 2 1] := by
  refine weberCostPrinted_lt_weberCost_two _ _ _ _ (by simp) fun h ↦ ?_
  have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; norm_num at h0

/-! ### Section 2: Weight Triangles, Launhardt Auxiliary Point, Weighted Ptolemy & Pick -/

/-- Heron discriminant `\label{k}` of weight parameters `m₁, m₂, m₃`. -/
def weightHeronK (m₁ m₂ m₃ : ℝ) : ℝ :=
  (m₁ + m₂ + m₃) * (-m₁ + m₂ + m₃) * (m₁ - m₂ + m₃) * (m₁ + m₂ - m₃)

theorem weightHeronK_def (m₁ m₂ m₃ : ℝ) : weightHeronK m₁ m₂ m₃ =
    (m₁ + m₂ + m₃) * (-m₁ + m₂ + m₃) * (m₁ - m₂ + m₃) * (m₁ + m₂ - m₃) := by rfl

theorem weightHeronK_cyc (m₁ m₂ m₃ : ℝ) : weightHeronK m₁ m₂ m₃ = weightHeronK m₂ m₃ m₁ := by
  simp only [weightHeronK_def]; ring

theorem weightHeronK_swap (m₁ m₂ m₃ : ℝ) : weightHeronK m₁ m₂ m₃ = weightHeronK m₂ m₁ m₃ := by
  simp only [weightHeronK_def]; ring

theorem weightHeronK_eq_sub_sq (a b c : ℝ) :
    weightHeronK a b c = 4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by
  simp only [weightHeronK_def]; ring

/-- Predicate asserting that `m₁, m₂, m₃` are positive side lengths of a weight triangle. -/
def IsWeightTriangle (m₁ m₂ m₃ : ℝ) : Prop :=
  0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ ∧ m₁ < m₂ + m₃ ∧ m₂ < m₁ + m₃ ∧ m₃ < m₁ + m₂

theorem isWeightTriangle_def (m₁ m₂ m₃ : ℝ) : IsWeightTriangle m₁ m₂ m₃ ↔
    0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ ∧ m₁ < m₂ + m₃ ∧ m₂ < m₁ + m₃ ∧ m₃ < m₁ + m₂ := Iff.rfl

@[simp, grind =]
theorem isWeightTriangle_iff (m₁ m₂ m₃ : ℝ) : IsWeightTriangle m₁ m₂ m₃ ↔
    0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ ∧ m₁ < m₂ + m₃ ∧ m₂ < m₁ + m₃ ∧ m₃ < m₁ + m₂ := Iff.rfl

theorem isWeightTriangle_one : IsWeightTriangle 1 1 1 := by simp

/-- Cosine `\label{cosine}` of the weight-triangle angle opposite side `a`. -/
noncomputable def weightAngleCos (a b c : ℝ) : ℝ := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)

theorem weightAngleCos_def (a b c : ℝ) :
    weightAngleCos a b c = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) := by rfl

/-- Sine `\label{sine}` of the weight-triangle angle opposite side `a`. -/
noncomputable def weightAngleSin (a b c : ℝ) : ℝ := Real.sqrt (weightHeronK a b c) / (2 * b * c)

theorem weightAngleSin_def (a b c : ℝ) :
    weightAngleSin a b c = Real.sqrt (weightHeronK a b c) / (2 * b * c) := by rfl

/-- Interior angle opposite side `a` in a weight triangle `(a, b, c)`. -/
noncomputable def weightAngle (a b c : ℝ) : ℝ := Real.arccos (weightAngleCos a b c)

theorem weightAngle_def (a b c : ℝ) : weightAngle a b c = Real.arccos (weightAngleCos a b c) := by
  rfl

/-- Triple `(α₁, α₂, α₃)` of interior angles of the weight triangle `(m₁, m₂, m₃)`. -/
noncomputable def weightAngles (m₁ m₂ m₃ : ℝ) : ℝ × ℝ × ℝ :=
  (weightAngle m₁ m₂ m₃, weightAngle m₂ m₃ m₁, weightAngle m₃ m₁ m₂)

theorem weightAngles_def (m₁ m₂ m₃ : ℝ) : weightAngles m₁ m₂ m₃ =
    (weightAngle m₁ m₂ m₃, weightAngle m₂ m₃ m₁, weightAngle m₃ m₁ m₂) := by rfl

section WeightTri

variable {m₁ m₂ m₃ a b c : ℝ}

theorem isWeightTriangle_cyc (h : IsWeightTriangle m₁ m₂ m₃) : IsWeightTriangle m₂ m₃ m₁ := by
  rcases h with ⟨h1, h2, h3, h12, h23, h31⟩; exact ⟨h2, h3, h1, by linarith, by linarith, h12⟩

theorem isWeightTriangle_swap (h : IsWeightTriangle m₁ m₂ m₃) : IsWeightTriangle m₂ m₁ m₃ := by
  rcases h with ⟨h1, h2, h3, h12, h23, h31⟩
  exact ⟨h2, h1, h3, by linarith, by linarith, by linarith⟩

theorem weightHeronK_pos (h : IsWeightTriangle m₁ m₂ m₃) : 0 < weightHeronK m₁ m₂ m₃ := by
  rcases h with ⟨h1, h2, h3, h12, h23, h31⟩; rw [weightHeronK_def]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

theorem weightAngleCos_sq_add_weightAngleSin_sq (h : IsWeightTriangle a b c) :
    weightAngleCos a b c ^ 2 + weightAngleSin a b c ^ 2 = 1 := by
  rw [weightAngleCos_def, weightAngleSin_def, div_pow, div_pow,
    Real.sq_sqrt (weightHeronK_pos h).le, weightHeronK_eq_sub_sq]
  field_simp [h.2.1.ne', h.2.2.1.ne']; ring

theorem weightAngleSin_pos (h : IsWeightTriangle a b c) : 0 < weightAngleSin a b c :=
  div_pos (Real.sqrt_pos.mpr (weightHeronK_pos h)) (by linarith [mul_pos h.2.1 h.2.2.1])

theorem abs_weightAngleCos_lt_one (h : IsWeightTriangle a b c) : |weightAngleCos a b c| < 1 := by
  have hsq : weightAngleCos a b c ^ 2 < 1 := by
    nlinarith [sq_pos_of_pos (weightAngleSin_pos h), weightAngleCos_sq_add_weightAngleSin_sq h]
  rwa [sq_lt_one_iff_abs_lt_one] at hsq

theorem weightAngle_mem_Ioo (h : IsWeightTriangle a b c) :
    weightAngle a b c ∈ Set.Ioo 0 Real.pi := by
  have habs := abs_lt.mp (abs_weightAngleCos_lt_one h); rw [weightAngle_def]
  exact ⟨Real.arccos_pos.mpr habs.2, Real.arccos_lt_pi.mpr habs.1⟩

theorem cos_weightAngle (h : IsWeightTriangle a b c) :
    Real.cos (weightAngle a b c) = weightAngleCos a b c := by
  have habs := abs_lt.mp (abs_weightAngleCos_lt_one h)
  rw [weightAngle_def, Real.cos_arccos habs.1.le habs.2.le]

theorem sin_weightAngle (h : IsWeightTriangle a b c) :
    Real.sin (weightAngle a b c) = weightAngleSin a b c := by
  have hsq := weightAngleCos_sq_add_weightAngleSin_sq h; rw [weightAngle_def, Real.sin_arccos,
    show 1 - weightAngleCos a b c ^ 2 = weightAngleSin a b c ^ 2 by linarith]
  exact Real.sqrt_sq (weightAngleSin_pos h).le

/-- All three weight angles `(α₁, α₂, α₃)` lie strictly in `(0, π)` and sum to `π`. -/
theorem weightAngles_spec (h : IsWeightTriangle m₁ m₂ m₃) :
    let α := weightAngles m₁ m₂ m₃
    α.1 ∈ Set.Ioo 0 Real.pi ∧ α.2.1 ∈ Set.Ioo 0 Real.pi ∧ α.2.2 ∈ Set.Ioo 0 Real.pi ∧
      α.1 + α.2.1 + α.2.2 = Real.pi := by
  intro α; have h2 := isWeightTriangle_cyc h; have h3 := isWeightTriangle_cyc h2
  have ha1 : α.1 ∈ Set.Ioo 0 Real.pi := weightAngle_mem_Ioo h
  have ha2 : α.2.1 ∈ Set.Ioo 0 Real.pi := weightAngle_mem_Ioo h2
  have ha3 : α.2.2 ∈ Set.Ioo 0 Real.pi := weightAngle_mem_Ioo h3
  have hm1 := h.1.ne'; have hm2 := h.2.1.ne'; have hm3 := h.2.2.1.ne'
  have hk_sq := Real.sq_sqrt (weightHeronK_pos h).le
  have hcos_sum : Real.cos (α.1 + α.2.1) = Real.cos (Real.pi - α.2.2) := by
    dsimp only [α, weightAngles]; rw [Real.cos_add, Real.cos_pi_sub, cos_weightAngle h,
      cos_weightAngle h2, sin_weightAngle h, sin_weightAngle h2, cos_weightAngle h3,
      weightAngleCos_def, weightAngleCos_def, weightAngleCos_def, weightAngleSin_def,
      weightAngleSin_def, ← weightHeronK_cyc m₁ m₂ m₃]
    have hk_eq := weightHeronK_eq_sub_sq m₃ m₁ m₂; rw [weightHeronK_cyc m₃ m₁ m₂] at hk_eq
    field_simp [hm1, hm2, hm3]; nlinarith [hk_sq, hk_eq]
  have hsin_sum : 0 < Real.sin (α.1 + α.2.1) := by
    dsimp only [α, weightAngles]; rw [Real.sin_add, sin_weightAngle h, cos_weightAngle h2,
      cos_weightAngle h, sin_weightAngle h2, weightAngleCos_def, weightAngleCos_def,
      weightAngleSin_def, weightAngleSin_def, ← weightHeronK_cyc m₁ m₂ m₃,
      show Real.sqrt (weightHeronK m₁ m₂ m₃) / (2 * m₂ * m₃) *
          ((m₃ ^ 2 + m₁ ^ 2 - m₂ ^ 2) / (2 * m₃ * m₁)) +
        (m₂ ^ 2 + m₃ ^ 2 - m₁ ^ 2) / (2 * m₂ * m₃) *
          (Real.sqrt (weightHeronK m₁ m₂ m₃) / (2 * m₃ * m₁)) =
        Real.sqrt (weightHeronK m₁ m₂ m₃) / (2 * m₁ * m₂) by field_simp [hm1, hm2, hm3]; ring]
    exact div_pos (Real.sqrt_pos.mpr (weightHeronK_pos h)) (by linarith [mul_pos h.1 h.2.1])
  have hsum_lt_pi : α.1 + α.2.1 < Real.pi := by
    by_contra hge
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (x := α.1 + α.2.1 - Real.pi)
      (by linarith) (by linarith [ha1.2, ha2.2])
    rw [Real.sin_sub_pi] at hsn; linarith
  have heq := Real.injOn_cos ⟨by linarith [ha1.1, ha2.1], hsum_lt_pi.le⟩
    ⟨by linarith [ha3.2], by linarith [ha3.1]⟩ hcos_sum
  exact ⟨ha1, ha2, ha3, by linarith⟩

end WeightTri

/-- Launhardt auxiliary point `Q₁` (`\label{Q1}`) for `(m₁, m₂, m₃)` and `P₁, P₂`. -/
noncomputable def launhardtAuxPoint (m₁ m₂ m₃ : ℝ)
    (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let k := weightHeronK m₁ m₂ m₃
  planarCoord ((P₁ 0 + P₂ 0) / 2 + ((m₁ ^ 2 - m₂ ^ 2) * (P₁ 0 - P₂ 0) -
      Real.sqrt k * (P₁ 1 - P₂ 1)) / (2 * m₃ ^ 2))
    ((P₁ 1 + P₂ 1) / 2 + ((m₁ ^ 2 - m₂ ^ 2) * (P₁ 1 - P₂ 1) +
      Real.sqrt k * (P₁ 0 - P₂ 0)) / (2 * m₃ ^ 2))

theorem launhardtAuxPoint_def (m₁ m₂ m₃ : ℝ) (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    launhardtAuxPoint m₁ m₂ m₃ P₁ P₂ = planarCoord
      ((P₁ 0 + P₂ 0) / 2 + ((m₁ ^ 2 - m₂ ^ 2) * (P₁ 0 - P₂ 0) -
        Real.sqrt (weightHeronK m₁ m₂ m₃) * (P₁ 1 - P₂ 1)) / (2 * m₃ ^ 2))
      ((P₁ 1 + P₂ 1) / 2 + ((m₁ ^ 2 - m₂ ^ 2) * (P₁ 1 - P₂ 1) +
        Real.sqrt (weightHeronK m₁ m₂ m₃) * (P₁ 0 - P₂ 0)) / (2 * m₃ ^ 2)) := by rfl

/-- Complex representation `\label{Q1_alt}` of the Launhardt auxiliary point. -/
noncomputable def launhardtAuxComplex (m₁ m₂ m₃ : ℝ) (z₁ z₂ : ℂ) : ℂ :=
  (1 / (2 * (m₃ : ℂ) ^ 2)) *
    (((m₃ ^ 2 + m₁ ^ 2 - m₂ ^ 2 : ℝ) + Complex.I * Real.sqrt (weightHeronK m₁ m₂ m₃)) * z₁ +
      ((m₃ ^ 2 - m₁ ^ 2 + m₂ ^ 2 : ℝ) - Complex.I * Real.sqrt (weightHeronK m₁ m₂ m₃)) * z₂)

theorem launhardtAuxComplex_def (m₁ m₂ m₃ : ℝ) (z₁ z₂ : ℂ) : launhardtAuxComplex m₁ m₂ m₃ z₁ z₂ =
    (1 / (2 * (m₃ : ℂ) ^ 2)) *
      (((m₃ ^ 2 + m₁ ^ 2 - m₂ ^ 2 : ℝ) + Complex.I * Real.sqrt (weightHeronK m₁ m₂ m₃)) * z₁ +
        ((m₃ ^ 2 - m₁ ^ 2 + m₂ ^ 2 : ℝ) -
          Complex.I * Real.sqrt (weightHeronK m₁ m₂ m₃)) * z₂) := by rfl

@[simp, grind =]
theorem planarToComplex_launhardtAuxPoint {m₁ m₂ m₃ : ℝ} (hm3 : m₃ ≠ 0)
    (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) =
      launhardtAuxComplex m₁ m₂ m₃ (planarToComplex P₁) (planarToComplex P₂) := by
  rw [launhardtAuxPoint_def, launhardtAuxComplex_def, planarToComplex_planarCoord,
    show (1 / (2 * (m₃ : ℂ) ^ 2)) = ((1 / (2 * m₃ ^ 2) : ℝ) : ℂ) by push_cast; ring]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, planarToComplex_re, planarToComplex_im] <;> field_simp [hm3] <;> ring

theorem launhardtAuxPoint_one_eq_torricelliAuxPoint :
    launhardtAuxPoint 1 1 1 = torricelliAuxPoint := by
  funext P₁ P₂; have hk : weightHeronK 1 1 1 = 3 := by simp [weightHeronK_def]; norm_num
  rw [launhardtAuxPoint_def, torricelliAuxPoint_def, hk]; congr 1 <;> ring

/-- Trigonometric form of `launhardtAuxComplex` (equation (516) of `arXiv:2102.03303v1`). -/
theorem launhardtAuxComplex_eq_trig {m₁ m₂ m₃ : ℝ} (h : IsWeightTriangle m₁ m₂ m₃) (z₁ z₂ : ℂ) :
    let α := weightAngles m₁ m₂ m₃
    launhardtAuxComplex m₁ m₂ m₃ z₁ z₂ = (1 / (m₃ : ℂ)) *
      ((m₁ : ℂ) * (Real.cos α.2.1 + Complex.I * Real.sin α.2.1) * z₁ +
        (m₂ : ℂ) * (Real.cos α.1 - Complex.I * Real.sin α.1) * z₂) := by
  intro α; have hm1 := Complex.ofReal_ne_zero.mpr h.1.ne'
  have hm2 := Complex.ofReal_ne_zero.mpr h.2.1.ne'
  have hm3 := Complex.ofReal_ne_zero.mpr h.2.2.1.ne'
  rw [launhardtAuxComplex_def]; dsimp only [α, weightAngles]
  rw [cos_weightAngle h, sin_weightAngle h, cos_weightAngle (isWeightTriangle_cyc h),
    sin_weightAngle (isWeightTriangle_cyc h), weightAngleCos_def, weightAngleCos_def,
    weightAngleSin_def, weightAngleSin_def, ← weightHeronK_cyc m₁ m₂ m₃]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_ofNat]; field_simp [hm1, hm2, hm3]; ring

theorem launhardt_coeff_sum {m₁ m₂ m₃ : ℝ} (h : IsWeightTriangle m₁ m₂ m₃) :
    let α := weightAngles m₁ m₂ m₃
    (m₁ : ℂ) * (Real.cos α.2.1 + Complex.I * Real.sin α.2.1) +
      (m₂ : ℂ) * (Real.cos α.1 - Complex.I * Real.sin α.1) = m₃ := by
  have hm3 : (m₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.2.1.ne'
  have h1 : launhardtAuxComplex m₁ m₂ m₃ 1 1 = 1 := by
    rw [launhardtAuxComplex_def]; simp only [Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_pow]; field_simp [hm3]; ring
  have h2 := congr_arg ((m₃ : ℂ) * ·) (h1.symm.trans (launhardtAuxComplex_eq_trig h 1 1))
  field_simp [hm3] at h2; linear_combination h2.symm

private lemma norm_cos_add_I_sin (θ : ℝ) : ‖(Real.cos θ : ℂ) + Complex.I * Real.sin θ‖ = 1 := by
  rw [show (Real.cos θ : ℂ) + Complex.I * Real.sin θ = Complex.exp ((θ : ℂ) * Complex.I) by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring]
  exact Complex.norm_exp_ofReal_mul_I θ

private lemma norm_cos_sub_I_sin (θ : ℝ) : ‖(Real.cos θ : ℂ) - Complex.I * Real.sin θ‖ = 1 := by
  simpa [Real.cos_neg, Real.sin_neg, sub_eq_add_neg, mul_neg] using norm_cos_add_I_sin (-θ)

section WeightPick

variable {m₁ m₂ m₃ m₄ m : ℝ} {P₁ P₂ P₃ P₄ W W₁ W₂ : EuclideanSpace ℝ (Fin 2)}

/-- First similarity ratio `\label{SimTr}`: `dist P₁ Q₁ = (m₂ / m₃) * dist P₁ P₂`. -/
theorem dist_left_launhardtAuxPoint (h : IsWeightTriangle m₁ m₂ m₃)
    (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    dist P₁ (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) = (m₂ / m₃) * dist P₁ P₂ := by
  have hm3 : (m₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.2.1.ne'
  rw [← dist_planarToComplex, ← dist_planarToComplex,
    planarToComplex_launhardtAuxPoint h.2.2.1.ne', dist_eq_norm, dist_eq_norm]
  set α := weightAngles m₁ m₂ m₃
  have hsub : planarToComplex P₁ -
      launhardtAuxComplex m₁ m₂ m₃ (planarToComplex P₁) (planarToComplex P₂) =
      ((m₂ / m₃ : ℝ) : ℂ) * (Real.cos α.1 - Complex.I * Real.sin α.1) *
        (planarToComplex P₁ - planarToComplex P₂) := by
    apply mul_left_cancel₀ hm3; rw [launhardtAuxComplex_eq_trig h, mul_sub, ← mul_assoc,
      mul_one_div_cancel hm3, one_mul, Complex.ofReal_div, show (m₃ : ℂ) *
        (((m₂ : ℂ) / (m₃ : ℂ)) * (Real.cos α.1 - Complex.I * Real.sin α.1) *
        (planarToComplex P₁ - planarToComplex P₂)) = (m₂ : ℂ) *
        (Real.cos α.1 - Complex.I * Real.sin α.1) * (planarToComplex P₁ - planarToComplex P₂) by
      field_simp [hm3]]
    linear_combination -(planarToComplex P₁) * launhardt_coeff_sum h
  rw [hsub, norm_mul, norm_mul, norm_cos_sub_I_sin α.1, mul_one,
    Complex.norm_of_nonneg (div_pos h.2.1 h.2.2.1).le]

/-- Second similarity ratio `\label{SimTr}`: `dist P₂ Q₁ = (m₁ / m₃) * dist P₁ P₂`. -/
theorem dist_right_launhardtAuxPoint (h : IsWeightTriangle m₁ m₂ m₃)
    (P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    dist P₂ (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) = (m₁ / m₃) * dist P₁ P₂ := by
  have hm3 : (m₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.2.1.ne'
  rw [← dist_planarToComplex, ← dist_planarToComplex,
    planarToComplex_launhardtAuxPoint h.2.2.1.ne', dist_eq_norm, dist_eq_norm]
  set α := weightAngles m₁ m₂ m₃
  have hsub : planarToComplex P₂ -
      launhardtAuxComplex m₁ m₂ m₃ (planarToComplex P₁) (planarToComplex P₂) =
      -((m₁ / m₃ : ℝ) : ℂ) * (Real.cos α.2.1 + Complex.I * Real.sin α.2.1) *
        (planarToComplex P₁ - planarToComplex P₂) := by
    apply mul_left_cancel₀ hm3; rw [launhardtAuxComplex_eq_trig h, mul_sub, ← mul_assoc,
      mul_one_div_cancel hm3, one_mul, Complex.ofReal_div, show (m₃ : ℂ) *
        (-((m₁ : ℂ) / (m₃ : ℂ)) * (Real.cos α.2.1 + Complex.I * Real.sin α.2.1) *
        (planarToComplex P₁ - planarToComplex P₂)) = -(m₁ : ℂ) *
        (Real.cos α.2.1 + Complex.I * Real.sin α.2.1) *
        (planarToComplex P₁ - planarToComplex P₂) by field_simp [hm3]]
    linear_combination -(planarToComplex P₂) * launhardt_coeff_sum h
  rw [hsub, norm_mul, norm_mul, norm_neg, norm_cos_add_I_sin α.2.1, mul_one,
    Complex.norm_of_nonneg (div_pos h.1 h.2.2.1).le]

private lemma weighted_ptolemy_bridge (h : IsWeightTriangle m₁ m₂ m₃)
    (P₁ P₂ W : EuclideanSpace ℝ (Fin 2)) :
    m₃ * (dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) W * dist P₁ P₂) =
      dist P₁ P₂ * (m₃ * dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) W) ∧
    m₃ * (dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) P₁ * dist W P₂ +
        dist P₁ W * dist P₂ (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂)) =
      dist P₁ P₂ * (m₁ * dist P₁ W + m₂ * dist P₂ W) := by
  rw [dist_comm _ P₁, dist_left_launhardtAuxPoint h, dist_right_launhardtAuxPoint h,
      dist_comm W P₂]
  have hm3 := h.2.2.1.ne'; exact ⟨by ring, by field_simp [hm3]; ring⟩

/-- **Weighted Ptolemy Inequality**: `m₃ * dist Q₁ W ≤ m₁ * dist P₁ W + m₂ * dist P₂ W`. -/
theorem weighted_ptolemy_ineq (h : IsWeightTriangle m₁ m₂ m₃)
    (P₁ P₂ W : EuclideanSpace ℝ (Fin 2)) :
    m₃ * dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) W ≤ m₁ * dist P₁ W + m₂ * dist P₂ W := by
  by_cases hP : P₁ = P₂
  · subst hP; have hQ₁ : launhardtAuxPoint m₁ m₂ m₃ P₁ P₁ = P₁ := by
      apply planarToComplex.injective; rw [planarToComplex_launhardtAuxPoint h.2.2.1.ne',
        launhardtAuxComplex_def]
      have hm3c : (m₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.2.1.ne'
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow]; field_simp [hm3c]
      ring
    rw [hQ₁]; nlinarith [h.2.2.2.2.2, dist_nonneg (x := P₁) (y := W)]
  · have ⟨hl, hr⟩ := weighted_ptolemy_bridge h P₁ P₂ W
    have hptol :=
      planar_mul_dist_le_mul_dist_add_mul_dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) P₁ W P₂
    exact le_of_mul_le_mul_left (by nlinarith [h.2.2.1]) (dist_pos.mpr hP)

/-- **Weighted Ptolemy Concyclicity Theorem**: in convex quadrilateral order `(Q₁, P₁, W,
    P₂)`. -/
theorem cospherical_iff_weighted_ptolemy (h : IsWeightTriangle m₁ m₂ m₃)
    (hq : IsConvexPlanarQuad (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) P₁ W P₂) :
    Cospherical ({P₁, P₂, launhardtAuxPoint m₁ m₂ m₃ P₁ P₂, W} :
      Set (EuclideanSpace ℝ (Fin 2))) ↔
      m₃ * dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) W = m₁ * dist P₁ W + m₂ * dist P₂ W := by
  have hd_pos : 0 < dist P₁ P₂ := by
    rcases hq with ⟨_, p, _, hp⟩; exact dist_pos.mpr hp.left_ne_right
  have ⟨hl, hr⟩ := weighted_ptolemy_bridge h P₁ P₂ W
  have hset : ({P₁, P₂, launhardtAuxPoint m₁ m₂ m₃ P₁ P₂, W} :
      Set (EuclideanSpace ℝ (Fin 2))) = {launhardtAuxPoint m₁ m₂ m₃ P₁ P₂, P₁, W, P₂} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hset, cospherical_iff_ptolemy hq]
  exact ⟨fun heq ↦ mul_left_cancel₀ hd_pos.ne' (by linarith [congr_arg (m₃ * ·) heq]),
    fun heq ↦ mul_left_cancel₀ h.2.2.1.ne' (by linarith [congr_arg (dist P₁ P₂ * ·) heq])⟩

/-- Weighted Ptolemy equality from concyclicity and intersecting diagonals `Q₁ W` and `P₁ P₂`. -/
theorem weighted_ptolemy_eq_of_cospherical_of_sbtw (h : IsWeightTriangle m₁ m₂ m₃)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hcosph : Cospherical ({P₁, P₂, launhardtAuxPoint m₁ m₂ m₃ P₁ P₂, W} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hQW : Sbtw ℝ (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) p W) (hPP : Sbtw ℝ P₁ p P₂) :
    m₃ * dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) W = m₁ * dist P₁ W + m₂ * dist P₂ W := by
  have hcosph' : Cospherical ({launhardtAuxPoint m₁ m₂ m₃ P₁ P₂, P₁, W, P₂} :
      Set (EuclideanSpace ℝ (Fin 2))) :=
    hcosph.subset (fun x hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> simp)
  have hptol := mul_dist_add_mul_dist_eq_mul_dist_of_cospherical hcosph'
    hQW.angle₁₂₃_eq_pi hPP.angle₁₂₃_eq_pi
  have ⟨hl, hr⟩ := weighted_ptolemy_bridge h P₁ P₂ W
  refine mul_left_cancel₀ (dist_pos.mpr hPP.left_ne_right).ne' ?_
  calc dist P₁ P₂ * (m₃ * dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) W)
      = m₃ * (dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) W * dist P₁ P₂) := hl.symm
    _ = m₃ * (dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) P₁ * dist W P₂ +
          dist P₁ W * dist P₂ (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂)) := by rw [hptol]
    _ = dist P₁ P₂ * (m₁ * dist P₁ W + m₂ * dist P₂ W) := hr

/-- Global lower bound for the 3-terminal unifacility Weber problem (`\label{Weber_uni}`). -/
theorem unifacilityWeberCost_three_ge (h : IsWeightTriangle m₁ m₂ m₃)
    (P₁ P₂ P₃ W : EuclideanSpace ℝ (Fin 2)) :
    m₃ * dist P₃ (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) ≤
      unifacilityWeberCost ![m₁, m₂, m₃] ![P₁, P₂, P₃] W := by
  rw [unifacilityWeberCost_three, dist_comm W P₁, dist_comm W P₂, dist_comm P₃]
  nlinarith [h.2.2.1, dist_triangle (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) W P₃,
    weighted_ptolemy_ineq h P₁ P₂ W]

theorem unifacilityWeberCost_three_eq_iff (h : IsWeightTriangle m₁ m₂ m₃)
    (P₁ P₂ P₃ W : EuclideanSpace ℝ (Fin 2)) :
    unifacilityWeberCost ![m₁, m₂, m₃] ![P₁, P₂, P₃] W =
        m₃ * dist P₃ (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) ↔
      Wbtw ℝ (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) W P₃ ∧
        m₃ * dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) W = m₁ * dist P₁ W + m₂ * dist P₂ W := by
  rw [unifacilityWeberCost_three, dist_comm W P₁, dist_comm W P₂, ← dist_add_dist_eq_iff,
    dist_comm P₃]; have hpt := weighted_ptolemy_ineq h P₁ P₂ W
  have htri := dist_triangle (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) W P₃
  refine ⟨fun heq ↦ ?_, fun ⟨hd_eq, hpt_eq⟩ ↦ by linarith [congr_arg (m₃ * ·) hd_eq]⟩
  have hd_eq : dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) W + dist W P₃ =
      dist (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) P₃ :=
    le_antisymm (le_of_mul_le_mul_left (by linarith) h.2.2.1) htri
  exact ⟨hd_eq, by linarith [congr_arg (m₃ * ·) hd_eq]⟩

/-- Pick 3-terminal optimality theorem (`\label{Weber_uni}`). -/
theorem unifacilityWeberCost_three_min_of_cospherical (h : IsWeightTriangle m₁ m₂ m₃)
    {p : EuclideanSpace ℝ (Fin 2)} (hwbtw : Wbtw ℝ (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) W P₃)
    (hcosph : Cospherical ({P₁, P₂, launhardtAuxPoint m₁ m₂ m₃ P₁ P₂, W} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hQW : Sbtw ℝ (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) p W) (hPP : Sbtw ℝ P₁ p P₂) :
    unifacilityWeberCost ![m₁, m₂, m₃] ![P₁, P₂, P₃] W =
        m₃ * dist P₃ (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) ∧
      ∀ W' : EuclideanSpace ℝ (Fin 2),
        unifacilityWeberCost ![m₁, m₂, m₃] ![P₁, P₂, P₃] W ≤
          unifacilityWeberCost ![m₁, m₂, m₃] ![P₁, P₂, P₃] W' := by
  have heq := (unifacilityWeberCost_three_eq_iff h P₁ P₂ P₃ W).mpr
    ⟨hwbtw, weighted_ptolemy_eq_of_cospherical_of_sbtw h hcosph hQW hPP⟩
  exact ⟨heq, fun W' ↦ heq ▸ unifacilityWeberCost_three_ge h P₁ P₂ P₃ W'⟩

/-- Complex trigonometric formula for the 3-terminal Weber minimal cost (lines 520–524). -/
theorem launhardt_three_cost_eq_norm_trig (h : IsWeightTriangle m₁ m₂ m₃)
    (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    let α := weightAngles m₁ m₂ m₃
    let z₁ := planarToComplex P₁; let z₂ := planarToComplex P₂; let z₃ := planarToComplex P₃
    m₃ * dist P₃ (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) =
      ‖(m₃ : ℂ) * z₃ +
          (m₂ : ℂ) * z₂ * (Real.cos (Real.pi - α.1) + Complex.I * Real.sin (Real.pi - α.1)) +
          (m₁ : ℂ) * z₁ * (Real.cos (2 * Real.pi - α.1 - α.2.2) +
            Complex.I * Real.sin (2 * Real.pi - α.1 - α.2.2))‖ := by
  intro α z₁ z₂ z₃; have hsum : α.1 + α.2.1 + α.2.2 = Real.pi := (weightAngles_spec h).2.2.2
  have hm3 : (m₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.2.1.ne'
  have hlhs : m₃ * dist P₃ (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂) =
      ‖(m₃ : ℂ) * (z₃ - planarToComplex (launhardtAuxPoint m₁ m₂ m₃ P₁ P₂))‖ := by
    rw [norm_mul, Complex.norm_of_nonneg h.2.2.1.le, ← dist_eq_norm, dist_planarToComplex]
  rw [hlhs, planarToComplex_launhardtAuxPoint h.2.2.1.ne', launhardtAuxComplex_eq_trig h]
  congr 1; rw [Real.cos_pi_sub, Real.sin_pi_sub,
    show 2 * Real.pi - α.1 - α.2.2 = α.2.1 + Real.pi by linarith, Real.cos_add_pi,
    Real.sin_add_pi]; simp only [Complex.ofReal_neg]; field_simp [hm3]; ring

/-- Global lower bound for the 4-terminal bifacility Weber problem (`\label{F_Weber}`). -/
theorem bifacilityWeberCost_ge (h₁₂ : IsWeightTriangle m₁ m₂ m) (h₃₄ : IsWeightTriangle m₃ m₄ m)
    (P₁ P₂ P₃ P₄ W₁ W₂ : EuclideanSpace ℝ (Fin 2)) :
    m * dist (launhardtAuxPoint m₁ m₂ m P₁ P₂) (launhardtAuxPoint m₃ m₄ m P₃ P₄) ≤
      bifacilityWeberCost m₁ m₂ m₃ m₄ m P₁ P₂ P₃ P₄ W₁ W₂ := by
  set Q₁ := launhardtAuxPoint m₁ m₂ m P₁ P₂; set Q₂ := launhardtAuxPoint m₃ m₄ m P₃ P₄
  have htri : dist Q₁ Q₂ ≤ dist Q₁ W₁ + dist W₁ W₂ + dist Q₂ W₂ := by
    rw [dist_comm Q₂ W₂]; linarith [dist_triangle Q₁ W₁ W₂, dist_triangle Q₁ W₂ Q₂]
  rw [bifacilityWeberCost_def, dist_comm W₁ P₁, dist_comm W₁ P₂, dist_comm W₂ P₃,
      dist_comm W₂ P₄]
  nlinarith [h₁₂.2.2.1, weighted_ptolemy_ineq h₁₂ P₁ P₂ W₁, weighted_ptolemy_ineq h₃₄ P₃ P₄ W₂]

/-- Pick 4-terminal bifacility optimality theorem (`\label{F_Weber}`). -/
theorem bifacilityWeberCost_min_of_cospherical (h₁₂ : IsWeightTriangle m₁ m₂ m)
    (h₃₄ : IsWeightTriangle m₃ m₄ m) {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hw1 : Wbtw ℝ (launhardtAuxPoint m₁ m₂ m P₁ P₂) W₁ W₂)
    (hw2 : Wbtw ℝ (launhardtAuxPoint m₁ m₂ m P₁ P₂) W₂ (launhardtAuxPoint m₃ m₄ m P₃ P₄))
    (hcosph1 : Cospherical ({P₁, P₂, launhardtAuxPoint m₁ m₂ m P₁ P₂, W₁} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hQW1 : Sbtw ℝ (launhardtAuxPoint m₁ m₂ m P₁ P₂) p₁ W₁) (hPP1 : Sbtw ℝ P₁ p₁ P₂)
    (hcosph2 : Cospherical ({P₃, P₄, launhardtAuxPoint m₃ m₄ m P₃ P₄, W₂} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hQW2 : Sbtw ℝ (launhardtAuxPoint m₃ m₄ m P₃ P₄) p₂ W₂) (hPP2 : Sbtw ℝ P₃ p₂ P₄) :
    bifacilityWeberCost m₁ m₂ m₃ m₄ m P₁ P₂ P₃ P₄ W₁ W₂ =
        m * dist (launhardtAuxPoint m₁ m₂ m P₁ P₂) (launhardtAuxPoint m₃ m₄ m P₃ P₄) ∧
      ∀ W₁' W₂' : EuclideanSpace ℝ (Fin 2),
        bifacilityWeberCost m₁ m₂ m₃ m₄ m P₁ P₂ P₃ P₄ W₁ W₂ ≤
          bifacilityWeberCost m₁ m₂ m₃ m₄ m P₁ P₂ P₃ P₄ W₁' W₂' := by
  have hd12 := dist_add_dist_eq_iff.mpr hw1; have hd24 := dist_add_dist_eq_iff.mpr hw2
  have hp1 := weighted_ptolemy_eq_of_cospherical_of_sbtw h₁₂ hcosph1 hQW1 hPP1
  have hp2 := weighted_ptolemy_eq_of_cospherical_of_sbtw h₃₄ hcosph2 hQW2 hPP2
  have heq : bifacilityWeberCost m₁ m₂ m₃ m₄ m P₁ P₂ P₃ P₄ W₁ W₂ =
      m * dist (launhardtAuxPoint m₁ m₂ m P₁ P₂) (launhardtAuxPoint m₃ m₄ m P₃ P₄) := by
    rw [bifacilityWeberCost_def, dist_comm W₁ P₁, dist_comm W₁ P₂, dist_comm W₂ P₃,
      dist_comm W₂ P₄]; rw [dist_comm W₂ (launhardtAuxPoint m₃ m₄ m P₃ P₄)] at hd24
    linarith [congr_arg (m * ·) (by linarith :
      dist (launhardtAuxPoint m₁ m₂ m P₁ P₂) W₁ + dist W₁ W₂ +
        dist (launhardtAuxPoint m₃ m₄ m P₃ P₄) W₂ =
      dist (launhardtAuxPoint m₁ m₂ m P₁ P₂) (launhardtAuxPoint m₃ m₄ m P₃ P₄))]
  exact ⟨heq, fun W₁' W₂' ↦ heq ▸ bifacilityWeberCost_ge h₁₂ h₃₄ P₁ P₂ P₃ P₄ W₁' W₂'⟩

private lemma im_mul_conj_eq_zero_of_norm_add_eq {A B : ℂ} (h : ‖A + B‖ = ‖A‖ + ‖B‖) :
    (A * starRingEnd ℂ B).im = 0 := by
  have hsq : ‖A + B‖ ^ 2 = (‖A‖ + ‖B‖) ^ 2 := by rw [h]
  have hre : (A * starRingEnd ℂ B).re = ‖A‖ * ‖B‖ := by
    have hAB : ‖A + B‖ ^ 2 = A.re ^ 2 + A.im ^ 2 + B.re ^ 2 + B.im ^ 2 +
        2 * (A * starRingEnd ℂ B).re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im, Complex.mul_re]; ring
    have hA : ‖A‖ ^ 2 = A.re ^ 2 + A.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hB : ‖B‖ ^ 2 = B.re ^ 2 + B.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    linarith [hsq, hAB, hA, hB]
  have hnorm : (A * starRingEnd ℂ B).re ^ 2 + (A * starRingEnd ℂ B).im ^ 2 =
      (‖A‖ * ‖B‖) ^ 2 := by
    have hmul := Complex.sq_norm (A * starRingEnd ℂ B)
    rw [Complex.normSq_apply, norm_mul, Complex.norm_conj] at hmul
    linarith [hmul]
  rw [hre] at hnorm
  exact sq_eq_zero_iff.mp (by linarith)

private lemma launhardtAuxPoint_sub_mul_conj_im_pos (h : IsWeightTriangle m₁ m₂ m)
    {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (hP : P₁ ≠ P₂) :
    0 < ((planarToComplex (launhardtAuxPoint m₁ m₂ m P₁ P₂) - planarToComplex P₁) *
      starRingEnd ℂ (planarToComplex (launhardtAuxPoint m₁ m₂ m P₁ P₂) -
        planarToComplex P₂)).im := by
  set z₁ := planarToComplex P₁; set z₂ := planarToComplex P₂
  have hm : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.2.1.ne'
  rw [planarToComplex_launhardtAuxPoint h.2.2.1.ne' P₁ P₂, launhardtAuxComplex_def]
  set k := Real.sqrt (weightHeronK m₁ m₂ m)
  have h1 : (1 / (2 * (m : ℂ) ^ 2)) *
      (((m ^ 2 + m₁ ^ 2 - m₂ ^ 2 : ℝ) + Complex.I * k) * z₁ +
        ((m ^ 2 - m₁ ^ 2 + m₂ ^ 2 : ℝ) - Complex.I * k) * z₂) - z₁ =
      (((m₁ ^ 2 - m₂ ^ 2 - m ^ 2 : ℝ) + Complex.I * k) / (2 * (m : ℂ) ^ 2)) * (z₁ - z₂) := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow]
    field_simp [hm]; ring
  have h2 : (1 / (2 * (m : ℂ) ^ 2)) *
      (((m ^ 2 + m₁ ^ 2 - m₂ ^ 2 : ℝ) + Complex.I * k) * z₁ +
        ((m ^ 2 - m₁ ^ 2 + m₂ ^ 2 : ℝ) - Complex.I * k) * z₂) - z₂ =
      (((m ^ 2 + m₁ ^ 2 - m₂ ^ 2 : ℝ) + Complex.I * k) / (2 * (m : ℂ) ^ 2)) * (z₁ - z₂) := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow]
    field_simp [hm]; ring
  rw [h1, h2]
  have him : ((((m₁ ^ 2 - m₂ ^ 2 - m ^ 2 : ℝ) + Complex.I * k) / (2 * (m : ℂ) ^ 2)) * (z₁ - z₂) *
      starRingEnd ℂ ((((m ^ 2 + m₁ ^ 2 - m₂ ^ 2 : ℝ) + Complex.I * k) / (2 * (m : ℂ) ^ 2)) *
        (z₁ - z₂))).im = (k / (2 * m ^ 2)) * ‖z₁ - z₂‖ ^ 2 := by
    have hmul : ((((m₁ ^ 2 - m₂ ^ 2 - m ^ 2 : ℝ) + Complex.I * k) / (2 * (m : ℂ) ^ 2)) *
        (z₁ - z₂)) * starRingEnd ℂ ((((m ^ 2 + m₁ ^ 2 - m₂ ^ 2 : ℝ) + Complex.I * k) /
          (2 * (m : ℂ) ^ 2)) * (z₁ - z₂)) =
        ((((m₁ ^ 2 - m₂ ^ 2 - m ^ 2 : ℝ) + Complex.I * k) *
          ((m ^ 2 + m₁ ^ 2 - m₂ ^ 2 : ℝ) - Complex.I * k)) * ((‖z₁ - z₂‖ ^ 2 : ℝ) : ℂ)) /
          ((4 * m ^ 4 : ℝ) : ℂ) := by
      have hcc : (z₁ - z₂) * starRingEnd ℂ (z₁ - z₂) = ((‖z₁ - z₂‖ ^ 2 : ℝ) : ℂ) := by
        simpa using Complex.mul_conj' (z₁ - z₂)
      simp only [map_mul, map_div₀, map_add, map_pow, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I]
      have hlin : ((m₁ ^ 2 - m₂ ^ 2 - m ^ 2 : ℝ) + Complex.I * k) / (2 * (m : ℂ) ^ 2) *
          (z₁ - z₂) * ((((m ^ 2 + m₁ ^ 2 - m₂ ^ 2 : ℝ) + -Complex.I * k) / (2 * (m : ℂ) ^ 2)) *
            starRingEnd ℂ (z₁ - z₂)) =
          (((m₁ ^ 2 - m₂ ^ 2 - m ^ 2 : ℝ) + Complex.I * k) *
            ((m ^ 2 + m₁ ^ 2 - m₂ ^ 2 : ℝ) - Complex.I * k) *
            ((z₁ - z₂) * starRingEnd ℂ (z₁ - z₂))) / (4 * (m : ℂ) ^ 4) := by
        field_simp [hm]; ring
      rw [hlin, hcc]; push_cast; ring
    rw [hmul, Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add]
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [h.2.2.1.ne']; ring
  rw [him]
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (weightHeronK_pos h)
  have hd_pos : 0 < ‖z₁ - z₂‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (planarToComplex.injective.ne hP))
  have hm_pos : 0 < m := h.2.2.1
  positivity

private lemma eq_of_weighted_ptolemy_eq_on_line (h : IsWeightTriangle m₁ m₂ m)
    {P₁ P₂ u W₁ W : EuclideanSpace ℝ (Fin 2)} (hP : P₁ ≠ P₂) (hu : u ≠ 0)
    {t₁ t : ℝ} (ht₁ : t₁ ≠ 0)
    (hW₁_eq : W₁ = launhardtAuxPoint m₁ m₂ m P₁ P₂ + t₁ • u)
    (hW_eq : W = launhardtAuxPoint m₁ m₂ m P₁ P₂ + t • u)
    (hpt₁ : m * dist (launhardtAuxPoint m₁ m₂ m P₁ P₂) W₁ = m₁ * dist P₁ W₁ + m₂ * dist P₂ W₁)
    (hpt : m * dist (launhardtAuxPoint m₁ m₂ m P₁ P₂) W = m₁ * dist P₁ W + m₂ * dist P₂ W) :
    W = W₁ := by
  set Q := launhardtAuxPoint m₁ m₂ m P₁ P₂
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hW_eq; subst hW_eq
    rw [dist_self, mul_zero, dist_left_launhardtAuxPoint h, dist_right_launhardtAuxPoint h] at hpt
    have hd : 0 < dist P₁ P₂ := dist_pos.mpr hP
    have hpos : 0 < m₁ * (m₂ / m * dist P₁ P₂) + m₂ * (m₁ / m * dist P₁ P₂) := by
      have hm1 := h.1; have hm2 := h.2.1; have hm := h.2.2.1; positivity
    linarith
  set z₁ := planarToComplex P₁; set z₂ := planarToComplex P₂
  set q := planarToComplex Q; set v := planarToComplex u
  set a := q - z₁; set b := q - z₂
  have hpoly : ∀ (s : ℝ) (X : EuclideanSpace ℝ (Fin 2)), X = Q + s • u →
      m * dist Q X = m₁ * dist P₁ X + m₂ * dist P₂ X →
      s * ((a.re ^ 2 + a.im ^ 2) * (starRingEnd ℂ b * v).im +
          (b.re ^ 2 + b.im ^ 2) * (a * starRingEnd ℂ v).im) +
        s ^ 2 * (v.re ^ 2 + v.im ^ 2) * (a * starRingEnd ℂ b).im = 0 := by
    intro s X hX hptX
    have ⟨hl, hr⟩ := weighted_ptolemy_bridge h P₁ P₂ X
    have hptol : dist Q X * dist P₁ P₂ = dist Q P₁ * dist X P₂ + dist P₁ X * dist P₂ Q :=
      mul_left_cancel₀ h.2.2.1.ne' (by linarith [congr_arg (dist P₁ P₂ * ·) hptX])
    have hwX : planarToComplex X = q + (s : ℂ) * v := by
      rw [hX, map_add, map_smul, Complex.real_smul]
    set A : ℂ := a * (b + (s : ℂ) * v)
    set B : ℂ := (-b) * (a + (s : ℂ) * v)
    have hAB : ‖A + B‖ = ‖A‖ + ‖B‖ := by
      have hsum : A + B = ((s : ℂ) * v) * (z₂ - z₁) := by dsimp only [A, B, a, b]; ring
      rw [hsum, norm_mul ((s : ℂ) * v)]
      dsimp only [A, B]
      rw [norm_mul a, norm_mul (-b), norm_neg]
      have h1 : ‖(s : ℂ) * v‖ = dist Q X := by
        rw [← dist_planarToComplex, hwX, dist_eq_norm,
          show q - (q + (s : ℂ) * v) = -((s : ℂ) * v) by ring, norm_neg]
      have h2 : ‖z₂ - z₁‖ = dist P₁ P₂ := by
        rw [← dist_planarToComplex, dist_eq_norm, norm_sub_rev]
      have h3 : ‖a‖ = dist Q P₁ := by rw [← dist_planarToComplex, dist_eq_norm]
      have h4 : ‖b + (s : ℂ) * v‖ = dist X P₂ := by
        rw [← dist_planarToComplex, hwX, dist_eq_norm]; congr 1; dsimp only [b]; ring
      have h5 : ‖b‖ = dist P₂ Q := by
        rw [← dist_planarToComplex, dist_eq_norm, norm_sub_rev]
      have h6 : ‖a + (s : ℂ) * v‖ = dist P₁ X := by
        rw [← dist_planarToComplex, hwX, dist_eq_norm, norm_sub_rev]; congr 1; dsimp only [a]; ring
      rw [h1, h2, h3, h4, h5, h6]; linarith
    have him0 := im_mul_conj_eq_zero_of_norm_add_eq hAB
    have hexp : (A * starRingEnd ℂ B).im =
        -(s * ((a.re ^ 2 + a.im ^ 2) * (starRingEnd ℂ b * v).im +
            (b.re ^ 2 + b.im ^ 2) * (a * starRingEnd ℂ v).im) +
          s ^ 2 * (v.re ^ 2 + v.im ^ 2) * (a * starRingEnd ℂ b).im) := by
      dsimp only [A, B]
      simp only [map_mul, map_neg, map_add, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
        Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    linarith
  have heq1 := hpoly t₁ W₁ hW₁_eq hpt₁
  have heq2 := hpoly t W hW_eq hpt
  have hv_pos : 0 < v.re ^ 2 + v.im ^ 2 := by
    have hv_ne : v ≠ 0 := planarToComplex.map_ne_zero_iff.mpr hu
    have hns : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    rw [Complex.sq_norm, Complex.normSq_apply] at hns; linarith
  have hab_pos : 0 < (a * starRingEnd ℂ b).im := launhardtAuxPoint_sub_mul_conj_im_pos h hP
  have hlin1 : (a.re ^ 2 + a.im ^ 2) * (starRingEnd ℂ b * v).im +
      (b.re ^ 2 + b.im ^ 2) * (a * starRingEnd ℂ v).im +
      t₁ * ((v.re ^ 2 + v.im ^ 2) * (a * starRingEnd ℂ b).im) = 0 :=
    mul_left_cancel₀ ht₁ (by linarith)
  have hlin2 : (a.re ^ 2 + a.im ^ 2) * (starRingEnd ℂ b * v).im +
      (b.re ^ 2 + b.im ^ 2) * (a * starRingEnd ℂ v).im +
      t * ((v.re ^ 2 + v.im ^ 2) * (a * starRingEnd ℂ b).im) = 0 :=
    mul_left_cancel₀ ht (by linarith)
  have ht_eq : t = t₁ := by
    have hdiff : (t - t₁) * ((v.re ^ 2 + v.im ^ 2) * (a * starRingEnd ℂ b).im) = 0 := by linarith
    have hpos : 0 < (v.re ^ 2 + v.im ^ 2) * (a * starRingEnd ℂ b).im := mul_pos hv_pos hab_pos
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')
  rw [hW_eq, hW₁_eq, ht_eq]

/-- Under a proper Pick bifacility realization with `W₁ ≠ W₂`, the bifacility minimal cost is
strictly smaller than every four-terminal unifacility cost. -/
theorem bifacilityWeberCost_lt_unifacility_of_pick
    (h₁₂ : IsWeightTriangle m₁ m₂ m) (h₃₄ : IsWeightTriangle m₃ m₄ m)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hw1 : Wbtw ℝ (launhardtAuxPoint m₁ m₂ m P₁ P₂) W₁ W₂)
    (hw2 : Wbtw ℝ (launhardtAuxPoint m₁ m₂ m P₁ P₂) W₂ (launhardtAuxPoint m₃ m₄ m P₃ P₄))
    (hW12 : W₁ ≠ W₂)
    (hcosph1 : Cospherical ({P₁, P₂, launhardtAuxPoint m₁ m₂ m P₁ P₂, W₁} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hQW1 : Sbtw ℝ (launhardtAuxPoint m₁ m₂ m P₁ P₂) p₁ W₁) (hPP1 : Sbtw ℝ P₁ p₁ P₂)
    (hcosph2 : Cospherical ({P₃, P₄, launhardtAuxPoint m₃ m₄ m P₃ P₄, W₂} :
      Set (EuclideanSpace ℝ (Fin 2))))
    (hQW2 : Sbtw ℝ (launhardtAuxPoint m₃ m₄ m P₃ P₄) p₂ W₂) (hPP2 : Sbtw ℝ P₃ p₂ P₄)
    (W : EuclideanSpace ℝ (Fin 2)) :
    bifacilityWeberCost m₁ m₂ m₃ m₄ m P₁ P₂ P₃ P₄ W₁ W₂ <
      unifacilityWeberCost ![m₁, m₂, m₃, m₄] ![P₁, P₂, P₃, P₄] W := by
  set Q₁ := launhardtAuxPoint m₁ m₂ m P₁ P₂
  set Q₂ := launhardtAuxPoint m₃ m₄ m P₃ P₄
  have hmin := (bifacilityWeberCost_min_of_cospherical h₁₂ h₃₄ hw1 hw2
    hcosph1 hQW1 hPP1 hcosph2 hQW2 hPP2).1
  have huni : unifacilityWeberCost ![m₁, m₂, m₃, m₄] ![P₁, P₂, P₃, P₄] W =
      (m₁ * dist P₁ W + m₂ * dist P₂ W) + (m₃ * dist P₃ W + m₄ * dist P₄ W) := by
    rw [unifacilityWeberCost_def, Fin.sum_univ_four]
    dsimp; simp only [dist_comm W]; ring
  have hp1W := weighted_ptolemy_ineq h₁₂ P₁ P₂ W
  have hp2W := weighted_ptolemy_ineq h₃₄ P₃ P₄ W
  have htri : dist Q₁ Q₂ ≤ dist Q₁ W + dist W Q₂ := dist_triangle Q₁ W Q₂
  have hle : bifacilityWeberCost m₁ m₂ m₃ m₄ m P₁ P₂ P₃ P₄ W₁ W₂ ≤
      unifacilityWeberCost ![m₁, m₂, m₃, m₄] ![P₁, P₂, P₃, P₄] W := by
    rw [hmin, huni]; rw [dist_comm W Q₂] at htri; nlinarith [h₁₂.2.2.1]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [hmin, huni] at heq
  have htri_eq : dist Q₁ W + dist W Q₂ = dist Q₁ Q₂ := by
    have h1 : m * (dist Q₁ W + dist W Q₂) ≤ m * dist Q₁ Q₂ := by
      rw [dist_comm W Q₂]; linarith
    exact le_antisymm (le_of_mul_le_mul_left h1 h₁₂.2.2.1) htri
  have hwW : Wbtw ℝ Q₁ W Q₂ := dist_add_dist_eq_iff.mp htri_eq
  have hptW1 : m * dist Q₁ W = m₁ * dist P₁ W + m₂ * dist P₂ W := by
    have hm_eq : m * dist Q₁ W + m * dist Q₂ W = m * dist Q₁ Q₂ := by
      rw [dist_comm Q₂ W]; linarith [congr_arg (m * ·) htri_eq]
    linarith
  have hptW2 : m * dist Q₂ W = m₃ * dist P₃ W + m₄ * dist P₄ W := by
    have hm_eq : m * dist Q₁ W + m * dist Q₂ W = m * dist Q₁ Q₂ := by
      rw [dist_comm Q₂ W]; linarith [congr_arg (m * ·) htri_eq]
    linarith
  have hQ12 : Q₁ ≠ Q₂ := by
    rintro hQeq; rw [← hQeq] at hw2
    rcases hw2 with ⟨s, _, hs⟩; rw [AffineMap.lineMap_apply, vsub_self, smul_zero, zero_vadd] at hs
    rw [← hs] at hw1
    rcases hw1 with ⟨r, _, hr⟩; rw [AffineMap.lineMap_apply, vsub_self, smul_zero, zero_vadd] at hr
    exact hW12 (hr.symm.trans hs)
  have hu : Q₂ - Q₁ ≠ 0 := sub_ne_zero.mpr hQ12.symm
  rcases hw2 with ⟨s₂, _, hs₂⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] at hs₂
  rcases hw1 with ⟨r, _, hr⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm, ← hs₂] at hr
  have hW₁_eq : W₁ = Q₁ + (r * s₂) • (Q₂ - Q₁) := by
    rw [← hr, add_sub_cancel_left, smul_smul]
  rcases hwW with ⟨t, _, ht⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] at ht
  have ht₁ : r * s₂ ≠ 0 := by
    intro h0; rw [h0, zero_smul, add_zero] at hW₁_eq
    exact hQW1.left_ne_right hW₁_eq.symm
  have hW_eq_W₁ : W = W₁ := eq_of_weighted_ptolemy_eq_on_line h₁₂ hPP1.left_ne_right hu ht₁
    hW₁_eq ht.symm (weighted_ptolemy_eq_of_cospherical_of_sbtw h₁₂ hcosph1 hQW1 hPP1) hptW1
  have hW₂_eq : W₂ = Q₂ + (1 - s₂) • (Q₁ - Q₂) := by rw [← hs₂]; module
  have hW_eq2 : W = Q₂ + (1 - t) • (Q₁ - Q₂) := by rw [← ht]; module
  have ht₂ : 1 - s₂ ≠ 0 := by
    intro h0; rw [h0, zero_smul, add_zero] at hW₂_eq
    exact hQW2.left_ne_right hW₂_eq.symm
  have hW_eq_W₂ : W = W₂ := eq_of_weighted_ptolemy_eq_on_line h₃₄ hPP2.left_ne_right
    (sub_ne_zero.mpr hQ12) ht₂ hW₂_eq hW_eq2
    (weighted_ptolemy_eq_of_cospherical_of_sbtw h₃₄ hcosph2 hQW2 hPP2) hptW2
  exact hW12 (hW_eq_W₁.symm.trans hW_eq_W₂)

/-- Complex 4-terminal minimal cost formula (`\label{Cost4}`). -/
theorem launhardt_four_cost_eq_norm_trig (h₁₂ : IsWeightTriangle m₁ m₂ m)
    (h₃₄ : IsWeightTriangle m₃ m₄ m) (P₁ P₂ P₃ P₄ : EuclideanSpace ℝ (Fin 2)) :
    let α := weightAngles m₁ m₂ m; let β := weightAngles m₃ m₄ m
    let z₁ := planarToComplex P₁; let z₂ := planarToComplex P₂
    let z₃ := planarToComplex P₃; let z₄ := planarToComplex P₄
    m * dist (launhardtAuxPoint m₁ m₂ m P₁ P₂) (launhardtAuxPoint m₃ m₄ m P₃ P₄) =
      ‖(m₁ : ℂ) * z₁ * (Real.cos α.2.1 + Complex.I * Real.sin α.2.1) +
        (m₂ : ℂ) * z₂ * (Real.cos α.1 - Complex.I * Real.sin α.1) -
        (m₃ : ℂ) * z₃ * (Real.cos β.2.1 + Complex.I * Real.sin β.2.1) -
        (m₄ : ℂ) * z₄ * (Real.cos β.1 - Complex.I * Real.sin β.1)‖ := by
  intro α β z₁ z₂ z₃ z₄; have hm : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁₂.2.2.1.ne'
  have hlhs : m * dist (launhardtAuxPoint m₁ m₂ m P₁ P₂) (launhardtAuxPoint m₃ m₄ m P₃ P₄) =
      ‖(m : ℂ) * (planarToComplex (launhardtAuxPoint m₁ m₂ m P₁ P₂) -
        planarToComplex (launhardtAuxPoint m₃ m₄ m P₃ P₄))‖ := by
    rw [norm_mul, Complex.norm_of_nonneg h₁₂.2.2.1.le, ← dist_eq_norm, dist_planarToComplex]
  rw [hlhs, planarToComplex_launhardtAuxPoint h₁₂.2.2.1.ne',
    planarToComplex_launhardtAuxPoint h₁₂.2.2.1.ne', launhardtAuxComplex_eq_trig h₁₂,
    launhardtAuxComplex_eq_trig h₃₄]; congr 1; field_simp [hm]; ring

/-- Uniformized complex 4-terminal minimal cost formula (`\label{Cost42}`). -/
theorem launhardt_four_cost_eq_norm_uniform_trig (h₁₂ : IsWeightTriangle m₁ m₂ m)
    (h₃₄ : IsWeightTriangle m₃ m₄ m) (P₁ P₂ P₃ P₄ : EuclideanSpace ℝ (Fin 2)) :
    let α := weightAngles m₁ m₂ m; let β := weightAngles m₃ m₄ m
    let z₁ := planarToComplex P₁; let z₂ := planarToComplex P₂
    let z₃ := planarToComplex P₃; let z₄ := planarToComplex P₄
    m * dist (launhardtAuxPoint m₁ m₂ m P₁ P₂) (launhardtAuxPoint m₃ m₄ m P₃ P₄) =
      ‖(m₁ : ℂ) * (Real.cos α.2.1 + Complex.I * Real.sin α.2.1) * z₁ +
        (m₄ : ℂ) * z₄ * (Real.cos (Real.pi - β.1) + Complex.I * Real.sin (Real.pi - β.1)) +
        (m₃ : ℂ) * z₃ * (Real.cos (Real.pi + β.2.1) + Complex.I * Real.sin (Real.pi + β.2.1)) +
        (m₂ : ℂ) * z₂ * (Real.cos (2 * Real.pi - α.1) +
          Complex.I * Real.sin (2 * Real.pi - α.1))‖ := by
  rw [launhardt_four_cost_eq_norm_trig h₁₂ h₃₄ P₁ P₂ P₃ P₄]; congr 1
  rw [Real.cos_pi_sub, Real.sin_pi_sub, add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_two_pi_sub, Real.sin_two_pi_sub]; simp only [Complex.ofReal_neg]; ring

end WeightPick

end Papers.arxiv_2102_03303
