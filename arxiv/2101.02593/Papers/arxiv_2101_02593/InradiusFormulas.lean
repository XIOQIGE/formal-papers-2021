module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "Relationships Between
   Circles Inscribed in Triangles and Related Curvilinear Triangles", arXiv:2101.02593 (v1),
   https://arxiv.org/abs/2101.02593. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02593.PlaneGeometry

/-!
# Inradius Ratio Formulas for Skewed Sectors

This module establishes Theorems 2.2 and 2.3 of `arXiv:2101.02593v1`:

* `wrFormula2` (Theorem 2.3, `thm:wrFormula2`): `w / r = 1 + tan(α / 2) * tan(θ₁ / 4)`.
* `wrFormula` (Theorem 2.2, `thm:wrFormula`): `w / r = cos(θ₂ / 4) / (cos(α / 2) * cos(θ₁ / 4))`.

## Main declarations

* `Papers.arxiv_2101_02593.wrFormula2`
* `Papers.arxiv_2101_02593.wrFormula`

## Source correspondence

* `sixCurvilinears.tex` (`arXiv:2101.02593v1`, Section 2):
  - Theorem 2.2 (``, Figure `fig:wrFormula`).
  - Theorem 2.3 (``).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Affine EuclideanGeometry Real RealInnerProductSpace
open Affine AffineSubspace EuclideanGeometry

namespace Papers.arxiv_2101_02593

private lemma poly_norm_helper (s c x₀ y₀ d S L r2 U : ℝ) :
    (s ^ 2 * 2 * d + (1 - c) * (L - (x₀ ^ 2 - s ^ 2 + d ^ 2))) *
        ((U ^ 2 + d ^ 2 * S ^ 2 - s ^ 2 * 2 ^ 2 * d ^ 2) *
          (s ^ 2 * 2 * d + (1 - c) * (L - (x₀ ^ 2 - s ^ 2 + d ^ 2))) +
          s ^ 2 * 2 ^ 2 * d * (S + s * 2) * (x₀ * U + y₀ * d * S + s * 2 * d)) -
      s ^ 4 * 2 ^ 2 * d ^ 2 * (S + s * 2) ^ 2 * (1 - r2) =
    (U ^ 2 + (S * d) ^ 2 - (2 * s * d) ^ 2) *
        (2 * s ^ 2 * d + (1 - c) * (L - (x₀ ^ 2 - s ^ 2 + d ^ 2))) ^ 2 +
      4 * s ^ 2 * d * (S + 2 * s) * (x₀ * U + y₀ * (S * d) + 2 * s * d) *
        (2 * s ^ 2 * d + (1 - c) * (L - (x₀ ^ 2 - s ^ 2 + d ^ 2))) -
      4 * s ^ 2 * d ^ 2 * (1 - r2) * (s * (S + 2 * s)) ^ 2 := by ring

private lemma poly_rem_const_alg (c x2 d : ℝ) :
    let s2 := 1 - c ^ 2
    let M := (s2 + x2 + d ^ 2) ^ 2 - 4 * s2 * x2
    let P := 2 * s2 * d - (1 - c) * (x2 - s2 + d ^ 2)
    let Q := 4 * s2 * x2 - 2 * x2 * (s2 + x2 + d ^ 2) +
      2 * (c - d) * d * (s2 + x2 + d ^ 2) + 4 * s2 * d
    (2 * M - 4 * s2 * d ^ 2) * (P ^ 2 + (1 - c) ^ 2 * M) -
      4 * (1 - c) * (s2 - x2 - d ^ 2) * P * M +
      4 * s2 * d * (Q * P + (-2 * x2 + 2 * (c - d) * d) * (1 - c) * M) -
      4 * s2 * d ^ 2 * (1 - (x2 + (c - d) ^ 2)) *
        (s2 * (6 * s2 + 2 * x2 + 2 * d ^ 2)) = 0 := by
  intro s2 M P Q
  dsimp only [s2, M, P, Q]
  ring

private lemma poly_rem_L_alg (c x2 d : ℝ) :
    let s2 := 1 - c ^ 2
    let M := (s2 + x2 + d ^ 2) ^ 2 - 4 * s2 * x2
    let P := 2 * s2 * d - (1 - c) * (x2 - s2 + d ^ 2)
    let Q := 4 * s2 * x2 - 2 * x2 * (s2 + x2 + d ^ 2) +
      2 * (c - d) * d * (s2 + x2 + d ^ 2) + 4 * s2 * d
    ((2 * M - 4 * s2 * d ^ 2) * (2 * (1 - c) * P) -
        2 * (s2 - x2 - d ^ 2) * (P ^ 2 + (1 - c) ^ 2 * M)) +
      4 * s2 * d * (Q * (1 - c) + (-2 * x2 + 2 * (c - d) * d) * P) -
      8 * s2 ^ 2 * d ^ 2 * (1 - (x2 + (c - d) ^ 2)) = 0 := by
  intro s2 M P Q
  dsimp only [s2, M, P, Q]
  ring

private lemma poly_rem_L (s c x₀ d : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) :
    ((2 * (((s + x₀) ^ 2 + d ^ 2) * ((s - x₀) ^ 2 + d ^ 2)) - 4 * s ^ 2 * d ^ 2) *
          (2 * (1 - c) * (2 * s ^ 2 * d - (1 - c) * (x₀ ^ 2 - s ^ 2 + d ^ 2))) -
        2 * (s ^ 2 - x₀ ^ 2 - d ^ 2) *
          ((2 * s ^ 2 * d - (1 - c) * (x₀ ^ 2 - s ^ 2 + d ^ 2)) ^ 2 +
            (1 - c) ^ 2 * (((s + x₀) ^ 2 + d ^ 2) * ((s - x₀) ^ 2 + d ^ 2)))) +
      4 * s ^ 2 * d *
        (((x₀ * (s - x₀) + (c - d) * d) * ((s + x₀) ^ 2 + d ^ 2) +
            (-x₀ * (s + x₀) + (c - d) * d) * ((s - x₀) ^ 2 + d ^ 2) + 4 * s ^ 2 * d) *
            (1 - c) +
          (-2 * x₀ ^ 2 + 2 * (c - d) * d) *
            (2 * s ^ 2 * d - (1 - c) * (x₀ ^ 2 - s ^ 2 + d ^ 2))) -
      8 * s ^ 4 * d ^ 2 * (1 - (x₀ ^ 2 + (c - d) ^ 2)) = 0 := by
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hs4 : s ^ 4 = (s ^ 2) ^ 2 := by ring
  have hM : ((s + x₀) ^ 2 + d ^ 2) * ((s - x₀) ^ 2 + d ^ 2) =
      (s ^ 2 + x₀ ^ 2 + d ^ 2) ^ 2 - 4 * s ^ 2 * x₀ ^ 2 := by ring
  have hQ : (x₀ * (s - x₀) + (c - d) * d) * ((s + x₀) ^ 2 + d ^ 2) +
      (-x₀ * (s + x₀) + (c - d) * d) * ((s - x₀) ^ 2 + d ^ 2) + 4 * s ^ 2 * d =
      4 * s ^ 2 * x₀ ^ 2 - 2 * x₀ ^ 2 * (s ^ 2 + x₀ ^ 2 + d ^ 2) +
        2 * (c - d) * d * (s ^ 2 + x₀ ^ 2 + d ^ 2) + 4 * s ^ 2 * d := by ring
  rw [hM, hQ, hs4, hs2]
  exact poly_rem_L_alg c (x₀ ^ 2) d

private lemma poly_rem_LA (s c x₀ d : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) :
    4 * s ^ 2 * d *
        ((2 * s * (x₀ * (s - x₀) + (c - d) * d) + 2 * s * d) *
            (2 * s ^ 2 * d - (1 - c) * (x₀ ^ 2 - s ^ 2 + d ^ 2)) +
          (2 * s * (-x₀ * (s + x₀) + (c - d) * d) + 2 * s * d) *
            ((1 - c) * ((s - x₀) ^ 2 + d ^ 2))) -
      16 * s ^ 5 * d ^ 2 * (1 - (x₀ ^ 2 + (c - d) ^ 2)) = 0 := by
  have hfac :
      4 * s ^ 2 * d *
          ((2 * s * (x₀ * (s - x₀) + (c - d) * d) + 2 * s * d) *
              (2 * s ^ 2 * d - (1 - c) * (x₀ ^ 2 - s ^ 2 + d ^ 2)) +
            (2 * s * (-x₀ * (s + x₀) + (c - d) * d) + 2 * s * d) *
              ((1 - c) * ((s - x₀) ^ 2 + d ^ 2))) -
        16 * s ^ 5 * d ^ 2 * (1 - (x₀ ^ 2 + (c - d) ^ 2)) =
      16 * s ^ 4 * d ^ 2 * x₀ * (s ^ 2 + c ^ 2 - 1) := by
    ring
  rw [hfac, hsc, sub_self, mul_zero]

private lemma poly_rem_LB (s c x₀ d : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) :
    4 * s ^ 2 * d *
        ((2 * s * (-x₀ * (s + x₀) + (c - d) * d) + 2 * s * d) *
            (2 * s ^ 2 * d - (1 - c) * (x₀ ^ 2 - s ^ 2 + d ^ 2)) +
          (2 * s * (x₀ * (s - x₀) + (c - d) * d) + 2 * s * d) *
            ((1 - c) * ((s + x₀) ^ 2 + d ^ 2))) -
      16 * s ^ 5 * d ^ 2 * (1 - (x₀ ^ 2 + (c - d) ^ 2)) = 0 := by
  have hfac :
      4 * s ^ 2 * d *
          ((2 * s * (-x₀ * (s + x₀) + (c - d) * d) + 2 * s * d) *
              (2 * s ^ 2 * d - (1 - c) * (x₀ ^ 2 - s ^ 2 + d ^ 2)) +
            (2 * s * (x₀ * (s - x₀) + (c - d) * d) + 2 * s * d) *
              ((1 - c) * ((s + x₀) ^ 2 + d ^ 2))) -
        16 * s ^ 5 * d ^ 2 * (1 - (x₀ ^ 2 + (c - d) ^ 2)) =
      -16 * s ^ 4 * d ^ 2 * x₀ * (s ^ 2 + c ^ 2 - 1) := by
    ring
  rw [hfac, hsc, sub_self, mul_zero]

private lemma poly_rem_helper (s c x₀ y₀ LA LB d S L r2 : ℝ)
    (hsc : s ^ 2 + c ^ 2 = 1)
    (hy : y₀ = c - d) (hr2 : r2 = x₀ ^ 2 + (c - d) ^ 2) (hS : S = LA + LB)
    (hL_eq : LA * LB = L)
    (hLA_sq : LA ^ 2 = (s + x₀) ^ 2 + d ^ 2)
    (hLB_sq : LB ^ 2 = (s - x₀) ^ 2 + d ^ 2) :
    (2 * ((s - x₀) ^ 2 + d ^ 2) * ((s + x₀) ^ 2 + d ^ 2) -
        2 * (s ^ 2 - x₀ ^ 2 - d ^ 2) * L - 4 * s ^ 2 * d ^ 2) *
        ((2 * s ^ 2 * d - (1 - c) * (x₀ ^ 2 - s ^ 2 + d ^ 2)) ^ 2 +
          2 * (1 - c) * (2 * s ^ 2 * d - (1 - c) * (x₀ ^ 2 - s ^ 2 + d ^ 2)) * L +
          (1 - c) ^ 2 * (((s + x₀) ^ 2 + d ^ 2) * ((s - x₀) ^ 2 + d ^ 2))) +
      4 * s ^ 2 * d * (S + 2 * s) *
        (x₀ * ((s - x₀) * LA - (s + x₀) * LB) + y₀ * (S * d) + 2 * s * d) *
        (2 * s ^ 2 * d + (1 - c) * (L - (x₀ ^ 2 - s ^ 2 + d ^ 2))) -
      4 * s ^ 2 * d ^ 2 * (1 - r2) *
        (s ^ 2 * (((s + x₀) ^ 2 + d ^ 2) + ((s - x₀) ^ 2 + d ^ 2) +
          4 * s * S + 4 * s ^ 2 + 2 * L)) = 0 := by
  have hL_sq : L ^ 2 = ((s + x₀) ^ 2 + d ^ 2) * ((s - x₀) ^ 2 + d ^ 2) := by
    rw [← hL_eq, mul_pow, hLA_sq, hLB_sq]
  have hLA_L : LA * L = ((s + x₀) ^ 2 + d ^ 2) * LB := by
    calc
      LA * L = LA * (LA * LB) := by rw [hL_eq]
      _ = LA ^ 2 * LB := by ring
      _ = ((s + x₀) ^ 2 + d ^ 2) * LB := by rw [hLA_sq]
  have hLB_L : LB * L = ((s - x₀) ^ 2 + d ^ 2) * LA := by
    calc
      LB * L = LB * (LA * LB) := by rw [hL_eq]
      _ = LB ^ 2 * LA := by ring
      _ = ((s - x₀) ^ 2 + d ^ 2) * LA := by rw [hLB_sq]
  set K1 := 2 * (((s + x₀) ^ 2 + d ^ 2) * ((s - x₀) ^ 2 + d ^ 2)) - 4 * s ^ 2 * d ^ 2
  set K2 := 2 * (s ^ 2 - x₀ ^ 2 - d ^ 2)
  set P₀ := 2 * s ^ 2 * d - (1 - c) * (x₀ ^ 2 - s ^ 2 + d ^ 2)
  set M := ((s + x₀) ^ 2 + d ^ 2) * ((s - x₀) ^ 2 + d ^ 2)
  have hK1 :
      (2 * ((s - x₀) ^ 2 + d ^ 2) * ((s + x₀) ^ 2 + d ^ 2) -
          2 * (s ^ 2 - x₀ ^ 2 - d ^ 2) * L - 4 * s ^ 2 * d ^ 2) = K1 - K2 * L := by
    dsimp only [K1, K2]; ring
  have ha :
      (K1 - K2 * L) * (P₀ ^ 2 + 2 * (1 - c) * P₀ * L + (1 - c) ^ 2 * M) =
      K1 * (P₀ ^ 2 + (1 - c) ^ 2 * M) +
        (K1 * (2 * (1 - c) * P₀) - K2 * (P₀ ^ 2 + (1 - c) ^ 2 * M)) * L -
        2 * (1 - c) * K2 * P₀ * L ^ 2 := by
    ring
  rw [hK1, ha, hL_sq, hy, hr2, hS]
  have hb :
      (LA + LB + 2 * s) *
        (x₀ * ((s - x₀) * LA - (s + x₀) * LB) + (c - d) * ((LA + LB) * d) + 2 * s * d) =
      (x₀ * (s - x₀) + (c - d) * d) * LA ^ 2 +
        (-x₀ * (s + x₀) + (c - d) * d) * LB ^ 2 +
        (-2 * x₀ ^ 2 + 2 * (c - d) * d) * (LA * LB) +
        (2 * s * (x₀ * (s - x₀) + (c - d) * d) + 2 * s * d) * LA +
        (2 * s * (-x₀ * (s + x₀) + (c - d) * d) + 2 * s * d) * LB +
        4 * s ^ 2 * d := by
    ring
  rw [mul_assoc (4 * s ^ 2 * d), hb, hLA_sq, hLB_sq, hL_eq]
  set Q₀ := (x₀ * (s - x₀) + (c - d) * d) * ((s + x₀) ^ 2 + d ^ 2) +
    (-x₀ * (s + x₀) + (c - d) * d) * ((s - x₀) ^ 2 + d ^ 2) + 4 * s ^ 2 * d
  set qL := -2 * x₀ ^ 2 + 2 * (c - d) * d
  set qA := 2 * s * (x₀ * (s - x₀) + (c - d) * d) + 2 * s * d
  set qB := 2 * s * (-x₀ * (s + x₀) + (c - d) * d) + 2 * s * d
  have hQ_eq :
      (x₀ * (s - x₀) + (c - d) * d) * ((s + x₀) ^ 2 + d ^ 2) +
        (-x₀ * (s + x₀) + (c - d) * d) * ((s - x₀) ^ 2 + d ^ 2) +
        qL * L + qA * LA + qB * LB + 4 * s ^ 2 * d =
      Q₀ + qL * L + qA * LA + qB * LB := by
    dsimp only [Q₀]; ring
  have hP_shift : 2 * s ^ 2 * d + (1 - c) * (L - (x₀ ^ 2 - s ^ 2 + d ^ 2)) =
      P₀ + (1 - c) * L := by
    dsimp only [P₀]; ring
  rw [hQ_eq, hP_shift, mul_assoc (4 * s ^ 2 * d)]
  have hqp :
      (Q₀ + qL * L + qA * LA + qB * LB) * (P₀ + (1 - c) * L) =
      Q₀ * P₀ + (Q₀ * (1 - c) + qL * P₀) * L + qL * (1 - c) * L ^ 2 +
        qA * P₀ * LA + qA * (1 - c) * (LA * L) +
        qB * P₀ * LB + qB * (1 - c) * (LB * L) := by
    ring
  rw [hqp, hL_sq, hLA_L, hLB_L]
  have hsplit :
      K1 * (P₀ ^ 2 + (1 - c) ^ 2 * M) +
        (K1 * (2 * (1 - c) * P₀) - K2 * (P₀ ^ 2 + (1 - c) ^ 2 * M)) * L -
        2 * (1 - c) * K2 * P₀ * M +
        4 * s ^ 2 * d *
          (Q₀ * P₀ + (Q₀ * (1 - c) + qL * P₀) * L + qL * (1 - c) * M +
            qA * P₀ * LA + qA * (1 - c) * (((s + x₀) ^ 2 + d ^ 2) * LB) +
            qB * P₀ * LB + qB * (1 - c) * (((s - x₀) ^ 2 + d ^ 2) * LA)) -
        4 * s ^ 2 * d ^ 2 * (1 - (x₀ ^ 2 + (c - d) ^ 2)) *
          (s ^ 2 * (((s + x₀) ^ 2 + d ^ 2) + ((s - x₀) ^ 2 + d ^ 2) +
            4 * s * (LA + LB) + 4 * s ^ 2 + 2 * L)) =
      (K1 * (P₀ ^ 2 + (1 - c) ^ 2 * M) - 2 * (1 - c) * K2 * P₀ * M +
          4 * s ^ 2 * d * (Q₀ * P₀ + qL * (1 - c) * M) -
          4 * s ^ 2 * d ^ 2 * (1 - (x₀ ^ 2 + (c - d) ^ 2)) *
            (s ^ 2 * (((s + x₀) ^ 2 + d ^ 2) + ((s - x₀) ^ 2 + d ^ 2) + 4 * s ^ 2))) +
        ((K1 * (2 * (1 - c) * P₀) - K2 * (P₀ ^ 2 + (1 - c) ^ 2 * M)) +
          4 * s ^ 2 * d * (Q₀ * (1 - c) + qL * P₀) -
          8 * s ^ 4 * d ^ 2 * (1 - (x₀ ^ 2 + (c - d) ^ 2))) * L +
        (4 * s ^ 2 * d * (qA * P₀ + qB * ((1 - c) * ((s - x₀) ^ 2 + d ^ 2))) -
          16 * s ^ 5 * d ^ 2 * (1 - (x₀ ^ 2 + (c - d) ^ 2))) * LA +
        (4 * s ^ 2 * d * (qB * P₀ + qA * ((1 - c) * ((s + x₀) ^ 2 + d ^ 2))) -
          16 * s ^ 5 * d ^ 2 * (1 - (x₀ ^ 2 + (c - d) ^ 2))) * LB := by
    ring
  rw [hsplit]
  have hc0 : K1 * (P₀ ^ 2 + (1 - c) ^ 2 * M) - 2 * (1 - c) * K2 * P₀ * M +
      4 * s ^ 2 * d * (Q₀ * P₀ + qL * (1 - c) * M) -
      4 * s ^ 2 * d ^ 2 * (1 - (x₀ ^ 2 + (c - d) ^ 2)) *
        (s ^ 2 * (((s + x₀) ^ 2 + d ^ 2) + ((s - x₀) ^ 2 + d ^ 2) + 4 * s ^ 2)) = 0 := by
    have hqL_eq : Q₀ * P₀ + qL * (1 - c) * M =
        ((x₀ * (s - x₀) + (c - d) * d) * ((s + x₀) ^ 2 + d ^ 2) +
          (-x₀ * (s + x₀) + (c - d) * d) * ((s - x₀) ^ 2 + d ^ 2) + 4 * s ^ 2 * d) *
          (2 * s ^ 2 * d - (1 - c) * (x₀ ^ 2 - s ^ 2 + d ^ 2)) +
        (-2 * x₀ ^ 2 + 2 * (c - d) * d) * (1 - c) *
          (((s + x₀) ^ 2 + d ^ 2) * ((s - x₀) ^ 2 + d ^ 2)) := rfl
    dsimp only [K1, K2, P₀, M] at hqL_eq ⊢
    rw [hqL_eq]
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
    have hM2 : ((s + x₀) ^ 2 + d ^ 2) * ((s - x₀) ^ 2 + d ^ 2) =
        (s ^ 2 + x₀ ^ 2 + d ^ 2) ^ 2 - 4 * s ^ 2 * x₀ ^ 2 := by ring
    have hQ2 : (x₀ * (s - x₀) + (c - d) * d) * ((s + x₀) ^ 2 + d ^ 2) +
        (-x₀ * (s + x₀) + (c - d) * d) * ((s - x₀) ^ 2 + d ^ 2) + 4 * s ^ 2 * d =
        4 * s ^ 2 * x₀ ^ 2 - 2 * x₀ ^ 2 * (s ^ 2 + x₀ ^ 2 + d ^ 2) +
          2 * (c - d) * d * (s ^ 2 + x₀ ^ 2 + d ^ 2) + 4 * s ^ 2 * d := by ring
    have hK2 : 2 * (1 - c) * (2 * (s ^ 2 - x₀ ^ 2 - d ^ 2)) =
        4 * (1 - c) * (s ^ 2 - x₀ ^ 2 - d ^ 2) := by ring
    have hR2 : ((s + x₀) ^ 2 + d ^ 2) + ((s - x₀) ^ 2 + d ^ 2) + 4 * s ^ 2 =
        6 * s ^ 2 + 2 * x₀ ^ 2 + 2 * d ^ 2 := by ring
    rw [hK2, hM2, hQ2, hR2, hs2]
    exact poly_rem_const_alg c (x₀ ^ 2) d
  rw [hc0, poly_rem_L s c x₀ d hsc, poly_rem_LA s c x₀ d hsc, poly_rem_LB s c x₀ d hsc]
  ring

private lemma std_wcand_quad {s c x₀ y₀ LA LB : ℝ}
    (hs : 0 < s) (hsc : s ^ 2 + c ^ 2 = 1) (hcy : 0 < c - y₀)
    (hLA : 0 < LA) (hLB : 0 < LB)
    (hLA_sq : LA ^ 2 = (s + x₀) ^ 2 + (c - y₀) ^ 2)
    (hLB_sq : LB ^ 2 = (s - x₀) ^ 2 + (c - y₀) ^ 2) :
    let ux := ((s - x₀) * LA - (s + x₀) * LB) / (2 * s * (c - y₀))
    let uy := (LA + LB) / (2 * s)
    let Aq := ux ^ 2 + uy ^ 2 - 1
    let Bq := x₀ * ux + y₀ * uy + 1
    let Cq := 1 - (x₀ ^ 2 + y₀ ^ 2)
    let w := (2 * s ^ 2 * (c - y₀) + (1 - c) * (LA * LB - (x₀ ^ 2 - s ^ 2 + (c - y₀) ^ 2))) /
      (s * (LA + LB + 2 * s))
    Aq * w ^ 2 + 2 * Bq * w - Cq = 0 := by
  intro ux uy Aq Bq Cq w
  have hden1 : (2 * s * (c - y₀)) ≠ 0 := by positivity
  have hden2 : (2 * s) ≠ 0 := by positivity
  have hden3 : s * (LA + LB + 2 * s) ≠ 0 := by positivity
  have hAq_num : ((s - x₀) * LA - (s + x₀) * LB) ^ 2 + ((LA + LB) * (c - y₀)) ^ 2 -
      (2 * s * (c - y₀)) ^ 2 =
      2 * ((s - x₀) ^ 2 + (c - y₀) ^ 2) * ((s + x₀) ^ 2 + (c - y₀) ^ 2) -
        2 * (s ^ 2 - x₀ ^ 2 - (c - y₀) ^ 2) * (LA * LB) - 4 * s ^ 2 * (c - y₀) ^ 2 := by
    have h1 : ((s - x₀) * LA - (s + x₀) * LB) ^ 2 + ((LA + LB) * (c - y₀)) ^ 2 -
        (2 * s * (c - y₀)) ^ 2 =
        ((s - x₀) ^ 2 + (c - y₀) ^ 2) * LA ^ 2 + ((s + x₀) ^ 2 + (c - y₀) ^ 2) * LB ^ 2 -
          2 * (s ^ 2 - x₀ ^ 2 - (c - y₀) ^ 2) * (LA * LB) - 4 * s ^ 2 * (c - y₀) ^ 2 := by ring
    rw [h1, hLA_sq, hLB_sq]
    ring
  have hP_sq : (2 * s ^ 2 * (c - y₀) + (1 - c) * (LA * LB - (x₀ ^ 2 - s ^ 2 + (c - y₀) ^ 2))) ^ 2 =
      (2 * s ^ 2 * (c - y₀) - (1 - c) * (x₀ ^ 2 - s ^ 2 + (c - y₀) ^ 2)) ^ 2 +
        2 * (1 - c) * (2 * s ^ 2 * (c - y₀) - (1 - c) * (x₀ ^ 2 - s ^ 2 + (c - y₀) ^ 2)) *
          (LA * LB) + (1 - c) ^ 2 * (LA ^ 2 * LB ^ 2) := by ring
  rw [hLA_sq, hLB_sq] at hP_sq
  have hQ_sq : (s * (LA + LB + 2 * s)) ^ 2 =
      s ^ 2 * (((s + x₀) ^ 2 + (c - y₀) ^ 2) + ((s - x₀) ^ 2 + (c - y₀) ^ 2) +
        4 * s * (LA + LB) + 4 * s ^ 2 + 2 * (LA * LB)) := by
    have h1 : (s * (LA + LB + 2 * s)) ^ 2 =
        s ^ 2 * (LA ^ 2 + LB ^ 2 + 4 * s * (LA + LB) + 4 * s ^ 2 + 2 * (LA * LB)) := by ring
    rw [h1, hLA_sq, hLB_sq]
  dsimp only [Aq, Bq, Cq, ux, uy, w]
  field_simp [hden1, hden2, hden3]
  rw [poly_norm_helper s c x₀ y₀ (c - y₀) (LA + LB) (LA * LB) (x₀ ^ 2 + y₀ ^ 2)
      ((s - x₀) * LA - (s + x₀) * LB),
    hAq_num, hP_sq, hQ_sq,
    poly_rem_helper s c x₀ y₀ LA LB (c - y₀) (LA + LB) (LA * LB) (x₀ ^ 2 + y₀ ^ 2)
      hsc (by ring) (by ring) rfl rfl hLA_sq hLB_sq]
  ring

private lemma std_wrFormula2 {φ x₀ y₀ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π)
    (hP_disk : x₀ ^ 2 + y₀ ^ 2 ≤ 1) (hP_below : y₀ < Real.cos φ)
    (h0 : IsSkewedSector ⟨mkPlane 0 0, 1⟩
      (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ))
      (mkPlane x₀ y₀)) :
    skewedSectorInradius ⟨mkPlane 0 0, 1⟩
      (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ))
      (mkPlane x₀ y₀) =
      (mkTriangle h0.not_collinear).inradius *
        (1 + Real.tan (∠ (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane x₀ y₀)
            (mkPlane (Real.sin φ) (Real.cos φ)) / 2) *
          Real.tan (arcAngle ⟨mkPlane 0 0, 1⟩
            (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ))
            (mkPlane x₀ y₀) / 4)) := by
  set s := Real.sin φ
  set c := Real.cos φ
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hcy : 0 < c - y₀ := sub_pos.2 hP_below
  set A₀ := mkPlane (-s) c
  set B₀ := mkPlane s c
  set P₀ := mkPlane x₀ y₀
  set C₀ : Sphere Plane := ⟨mkPlane 0 0, 1⟩
  set LA := dist A₀ P₀
  set LB := dist B₀ P₀
  have hLA_pos : 0 < LA := dist_pos.2 h0.ne_left.symm
  have hLB_pos : 0 < LB := dist_pos.2 h0.ne_right.symm
  have hLA_sq : LA ^ 2 = (s + x₀) ^ 2 + (c - y₀) ^ 2 := by
    dsimp only [LA, A₀, P₀]; rw [dist_sq_plane]; simp only [mkPlane_zero, mkPlane_one]; ring
  have hLB_sq : LB ^ 2 = (s - x₀) ^ 2 + (c - y₀) ^ 2 := by
    dsimp only [LB, B₀, P₀]; rw [dist_sq_plane]; simp only [mkPlane_zero, mkPlane_one]
  have hAB : dist A₀ B₀ = 2 * s := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_plane]
    simp only [A₀, B₀, mkPlane_zero, mkPlane_one]; ring
  have hdet : |(A₀ 0 - P₀ 0) * (B₀ 1 - P₀ 1) - (A₀ 1 - P₀ 1) * (B₀ 0 - P₀ 0)| =
      2 * s * (c - y₀) := by
    simp only [A₀, B₀, P₀, mkPlane_zero, mkPlane_one]
    have h1 : (-s - x₀) * (c - y₀) - (c - y₀) * (s - x₀) = -(2 * s * (c - y₀)) := by ring
    rw [h1, abs_neg, abs_of_pos (by positivity)]
  have hinner : ⟪A₀ -ᵥ P₀, B₀ -ᵥ P₀⟫ = x₀ ^ 2 - s ^ 2 + (c - y₀) ^ 2 := by
    rw [inner_plane]
    simp only [vsub_eq_sub, PiLp.sub_apply, A₀, B₀, P₀, mkPlane_zero, mkPlane_one]; ring
  have hr₀ : (mkTriangle h0.not_collinear).inradius = 2 * s * (c - y₀) / (LA + LB + 2 * s) := by
    rw [mkTriangle_inradius_eq h0.not_collinear, hdet, hAB]
    dsimp only [LA, LB]; ring
  have hrtan : (mkTriangle h0.not_collinear).inradius * Real.tan (∠ A₀ P₀ B₀ / 2) =
      (LA * LB - (x₀ ^ 2 - s ^ 2 + (c - y₀) ^ 2)) / (LA + LB + 2 * s) := by
    rw [mkTriangle_inradius_mul_tan_half_angle h0.not_collinear, hinner, hAB]
    dsimp only [LA, LB]; ring
  have htan_arc : Real.tan (arcAngle C₀ A₀ B₀ P₀ / 4) = (1 - c) / s := by
    rw [std_arcAngle hφ0 hφπ hP_below]
    have hdiv : 2 * φ / 4 = φ / 2 := by ring
    have hcos_ne : Real.cos (φ / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    rw [hdiv, Real.tan_eq_sin_div_cos, div_eq_div_iff hcos_ne hs.ne']
    have hs2 := Real.sin_two_mul (φ / 2)
    have hc2 := Real.cos_two_mul (φ / 2)
    have hsc2 := Real.sin_sq_add_cos_sq (φ / 2)
    have hφ2 : 2 * (φ / 2) = φ := by ring
    rw [hφ2] at hs2 hc2
    dsimp only [s, c]
    rw [hs2, hc2]
    linear_combination 2 * Real.cos (φ / 2) * hsc2
  set w_rhs := (mkTriangle h0.not_collinear).inradius *
    (1 + Real.tan (∠ A₀ P₀ B₀ / 2) * Real.tan (arcAngle C₀ A₀ B₀ P₀ / 4))
  have hw_rhs_eq : w_rhs =
      (2 * s ^ 2 * (c - y₀) + (1 - c) * (LA * LB - (x₀ ^ 2 - s ^ 2 + (c - y₀) ^ 2))) /
        (s * (LA + LB + 2 * s)) := by
    dsimp only [w_rhs]
    rw [mul_add, mul_one, ← mul_assoc, hrtan, hr₀, htan_arc]
    have hden_ne : s * (LA + LB + 2 * s) ≠ 0 := by positivity
    field_simp [hs.ne', hden_ne]
  have hw_rhs_pos : 0 < w_rhs := by
    dsimp only [w_rhs]
    have hr_pos : 0 < (mkTriangle h0.not_collinear).inradius := Affine.Simplex.inradius_pos _
    have ht1_pos : 0 < Real.tan (∠ A₀ P₀ B₀ / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two
        (half_pos h0.angle_pos) ((div_lt_iff₀ zero_lt_two).2 (by linarith [h0.angle_lt_pi]))
    have ht2_pos : 0 < Real.tan (arcAngle C₀ A₀ B₀ P₀ / 4) := by
      rw [htan_arc]
      have hc_lt1 : c < 1 := by
        by_contra hge; push Not at hge
        have : 1 ≤ c ^ 2 := one_le_pow₀ hge
        linarith [sq_pos_of_ne_zero hs.ne']
      exact div_pos (sub_pos.2 hc_lt1) hs
    positivity
  set ux := ((s - x₀) * LA - (s + x₀) * LB) / (2 * s * (c - y₀))
  set uy := (LA + LB) / (2 * s)
  set Aq := ux ^ 2 + uy ^ 2 - 1
  set Bq := x₀ * ux + y₀ * uy + 1
  set Cq := 1 - (x₀ ^ 2 + y₀ ^ 2)
  have hquad : Aq * w_rhs ^ 2 + 2 * Bq * w_rhs - Cq = 0 := by
    rw [hw_rhs_eq]
    exact std_wcand_quad hs hsc hcy hLA_pos hLB_pos hLA_sq hLB_sq
  have hCq_nonneg : 0 ≤ Cq := sub_nonneg.2 hP_disk
  have hAq_pos : 0 < Aq := by
    have h1 : s + x₀ < LA := by
      have : (s + x₀) ^ 2 < LA ^ 2 := by linarith [sq_pos_of_ne_zero hcy.ne']
      by_contra hle; push Not at hle
      have : LA ^ 2 ≤ (s + x₀) ^ 2 := pow_le_pow_left₀ hLA_pos.le hle 2
      linarith
    have h2 : s - x₀ < LB := by
      have : (s - x₀) ^ 2 < LB ^ 2 := by linarith [sq_pos_of_ne_zero hcy.ne']
      by_contra hle; push Not at hle
      have : LB ^ 2 ≤ (s - x₀) ^ 2 := pow_le_pow_left₀ hLB_pos.le hle 2
      linarith
    have huy : 1 < uy := by
      dsimp only [uy]; rw [one_lt_div (by positivity)]; linarith
    dsimp only [Aq]; nlinarith [sq_nonneg ux]
  set w₀ := skewedSectorInradius C₀ A₀ B₀ P₀
  have hw₀_pos : 0 < w₀ := skewedSectorInradius_pos h0
  have hw₀_spec := skewedSectorIncircle_spec h0
  have hw₀_quad : Aq * w₀ ^ 2 + 2 * Bq * w₀ - Cq = 0 := by
    rcases hw₀_spec with ⟨_, hsameA, hsameB, hinfA, hinfB, htan, _⟩
    set wx := (skewedSectorIncircle C₀ A₀ B₀ P₀).center 0
    set wy := (skewedSectorIncircle C₀ A₀ B₀ P₀).center 1
    have hPA_ne : 0 < (-s - x₀) ^ 2 + (c - y₀) ^ 2 := by positivity
    have hPB_ne : 0 < (s - x₀) ^ 2 + (c - y₀) ^ 2 := by positivity
    have hLA_r : √((-s - x₀) ^ 2 + (c - y₀) ^ 2) = LA := by
      rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) hLA_pos.le, Real.sq_sqrt (by positivity), hLA_sq]; ring
    have hLB_r : √((s - x₀) ^ 2 + (c - y₀) ^ 2) = LB := by
      rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) hLB_pos.le, Real.sq_sqrt (by positivity), hLB_sq]
    have hW_c : (skewedSectorIncircle C₀ A₀ B₀ P₀).center = mkPlane wx wy := plane_ext rfl rfl
    rw [hW_c, std_line_sSameSide hPA_ne] at hsameA
    rw [hW_c, std_line_sSameSide hPB_ne] at hsameB
    rw [hW_c, std_line_infDist hPA_ne, hLA_r] at hinfA
    rw [hW_c, std_line_infDist hPB_ne, hLB_r] at hinfB
    rw [hW_c] at htan
    have hB_side : (c - y₀) * (s - x₀) - (-s - x₀) * (c - y₀) = 2 * s * (c - y₀) := by ring
    have hA_side : (c - y₀) * (-s - x₀) - (s - x₀) * (c - y₀) = -(2 * s * (c - y₀)) := by ring
    rw [hB_side] at hsameA
    rw [hA_side] at hsameB
    have hFA_pos : 0 < (c - y₀) * (wx - x₀) - (-s - x₀) * (wy - y₀) := by
      have : 0 < 2 * s * (c - y₀) := by positivity
      by_contra hle; push Not at hle
      have : ((c - y₀) * (wx - x₀) - (-s - x₀) * (wy - y₀)) * (2 * s * (c - y₀)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle this.le
      linarith
    have hFB_neg : (c - y₀) * (wx - x₀) - (s - x₀) * (wy - y₀) < 0 := by
      have : 0 < 2 * s * (c - y₀) := by positivity
      by_contra hge; push Not at hge
      have : ((c - y₀) * (wx - x₀) - (s - x₀) * (wy - y₀)) * -(2 * s * (c - y₀)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hge (by linarith)
      linarith
    rw [abs_of_pos hFA_pos, div_eq_iff hLA_pos.ne'] at hinfA
    rw [abs_of_neg hFB_neg, div_eq_iff hLB_pos.ne'] at hinfB
    change (c - y₀) * (wx - x₀) - (-s - x₀) * (wy - y₀) = w₀ * LA at hinfA
    change -((c - y₀) * (wx - x₀) - (s - x₀) * (wy - y₀)) = w₀ * LB at hinfB
    have hwy_eq : wy = y₀ + w₀ * uy := by
      have hsum : 2 * s * (wy - y₀) = w₀ * (LA + LB) := by linear_combination hinfA + hinfB
      dsimp only [uy]; field_simp [hs.ne']; linarith
    have hwx_eq : wx = x₀ + w₀ * ux := by
      have hdiff : 2 * s * (c - y₀) * (wx - x₀) = w₀ * ((s - x₀) * LA - (s + x₀) * LB) := by
        linear_combination (s - x₀) * hinfA - (s + x₀) * hinfB
      dsimp only [ux]; field_simp [hs.ne', hcy.ne']; linarith
    have hd_eq : dist (mkPlane wx wy) (mkPlane 0 0) = 1 - w₀ := by
      have h1 : dist (mkPlane wx wy) (mkPlane 0 0) + w₀ = 1 := htan
      linarith
    have hd_sq : dist (mkPlane wx wy) (mkPlane 0 0) ^ 2 = (1 - w₀) ^ 2 := by rw [hd_eq]
    rw [dist_sq_plane] at hd_sq
    simp only [mkPlane_zero, mkPlane_one, sub_zero] at hd_sq
    rw [hwx_eq, hwy_eq] at hd_sq
    dsimp only [Aq, Bq, Cq]; linarith
  have hdiff_quad : (w₀ - w_rhs) * (Aq * (w₀ + w_rhs) + 2 * Bq) = 0 := by
    linear_combination hw₀_quad - hquad
  rcases mul_eq_zero.1 hdiff_quad with heq0 | hsum0
  · exact sub_eq_zero.1 heq0
  · exfalso
    have hprod : Aq * (w₀ * w_rhs) + Cq = 0 := by
      generalize hw_gen : w_rhs = wr at hquad hsum0 ⊢
      linear_combination -(1 / 2 : ℝ) * hw₀_quad - (1 / 2 : ℝ) * hquad +
        (1 / 2 : ℝ) * (w₀ + wr) * hsum0
    have hpos : 0 < Aq * (w₀ * w_rhs) := mul_pos hAq_pos (mul_pos hw₀_pos hw_rhs_pos)
    linarith

/-- **Theorem 2.3** (`arXiv:2101.02593v1`, Section 2, `thm:wrFormula2`): for any skewed sector
`APB` with vertex angle `α = ∠ A P B` and arc angle `θ₁ = arcAngle C A B P`,
`w / r = 1 + tan(α / 2) * tan(θ₁ / 4)`. -/
theorem wrFormula2 {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P) :
    skewedSectorInradius C A B P / (mkTriangle h.not_collinear).inradius =
      1 + Real.tan (∠ A P B / 2) * Real.tan (arcAngle C A B P / 4) := by
  obtain ⟨T, φ, x₀, y₀, hφ0, hφπ, hP_disk, hP_below, hTC, hTA, hTB, hTP⟩ := exists_std_position h
  have hr_pos : 0 < C.radius := h.radius_pos
  have hrinv_pos : 0 < C.radius⁻¹ := inv_pos.2 hr_pos
  set H := AffineMap.homothety C.center C.radius⁻¹
  have hH_center : H C.center = C.center := AffineMap.homothety_apply_same C.center C.radius⁻¹
  have hH_sph : (⟨H C.center, (1 : ℝ)⟩ : Sphere Plane) = ⟨C.center, 1⟩ :=
    Sphere.ext hH_center rfl
  have h1 : IsSkewedSector ⟨H C.center, 1⟩ (H A) (H B) (H P) := by
    have hs := (isSkewedSector_homothety_iff C.center hrinv_pos C A B P).2 h
    rw [hH_center]
    simpa [H, inv_mul_cancel₀ hr_pos.ne'] using hs
  have hC_std : (⟨T (H C.center), (1 : ℝ)⟩ : Sphere Plane) = ⟨mkPlane 0 0, 1⟩ :=
    Sphere.ext (by rw [hH_center, hTC]) rfl
  have h0 : IsSkewedSector ⟨mkPlane 0 0, 1⟩
      (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ))
      (mkPlane x₀ y₀) := by
    have hs := (isSkewedSector_map_iff T ⟨H C.center, 1⟩ (H A) (H B) (H P)).2 h1
    rwa [hC_std, hTA, hTB, hTP] at hs
  have hw_rel : skewedSectorInradius C A B P =
      C.radius * skewedSectorInradius ⟨mkPlane 0 0, 1⟩
        (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ))
        (mkPlane x₀ y₀) := by
    have hw1 : skewedSectorInradius ⟨C.center, 1⟩ (H A) (H B) (H P) =
        C.radius⁻¹ * skewedSectorInradius C A B P := by
      have hs := skewedSectorInradius_homothety C.center hrinv_pos h
      simpa [H, inv_mul_cancel₀ hr_pos.ne'] using hs
    have hw0 := skewedSectorInradius_map T h1
    rw [hH_sph] at hw0
    dsimp only at hw0
    rw [hTC, hTA, hTB, hTP] at hw0
    rw [hw0, hw1, mul_inv_cancel_left₀ hr_pos.ne']
  have htri_rel : (mkTriangle h.not_collinear).inradius =
      C.radius * (mkTriangle h0.not_collinear).inradius := by
    have htri1 : (mkTriangle h1.not_collinear).inradius =
        C.radius⁻¹ * (mkTriangle h.not_collinear).inradius :=
      mkTriangle_inradius_homothety C.center hrinv_pos h.not_collinear h1.not_collinear
    have h1' : ¬ Collinear ℝ ({T (H A), T (H B), T (H P)} : Set Plane) := by
      rw [hTA, hTB, hTP]; exact h0.not_collinear
    have heq : mkTriangle h0.not_collinear = mkTriangle h1' := by
      ext i j; fin_cases i <;> simp [hTA, hTB, hTP]
    rw [heq, mkTriangle_inradius_map T h1.not_collinear h1', htri1, mul_inv_cancel_left₀ hr_pos.ne']
  have hang_rel : ∠ A P B =
      ∠ (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane x₀ y₀)
        (mkPlane (Real.sin φ) (Real.cos φ)) := by
    rw [← hTA, ← hTB, ← hTP, affineIsometryEquiv_angle_map, angle_homothety C.center hrinv_pos]
  have harc_rel : arcAngle C A B P =
      arcAngle ⟨mkPlane 0 0, 1⟩
        (mkPlane (-Real.sin φ) (Real.cos φ)) (mkPlane (Real.sin φ) (Real.cos φ))
        (mkPlane x₀ y₀) := by
    have harcH : arcAngle ⟨C.center, 1⟩ (H A) (H B) (H P) = arcAngle C A B P := by
      have hsph : (⟨C.center, (1 : ℝ)⟩ : Sphere Plane) =
          ⟨AffineMap.homothety C.center C.radius⁻¹ C.center, C.radius⁻¹ * C.radius⟩ :=
        Sphere.ext hH_center.symm (inv_mul_cancel₀ hr_pos.ne').symm
      rw [hsph]
      exact arcAngle_homothety C.center hrinv_pos C A B P
    have harcT := arcAngle_map T ⟨H C.center, 1⟩ (H A) (H B) (H P)
    rw [hH_sph] at harcT
    dsimp only at harcT
    rw [hTC, hTA, hTB, hTP] at harcT
    rw [harcT, harcH]
  rw [hw_rel, htri_rel, hang_rel, harc_rel, std_wrFormula2 hφ0 hφπ hP_disk hP_below h0]
  have hr₀_ne : (mkTriangle h0.not_collinear).inradius ≠ 0 :=
    (Affine.Simplex.inradius_pos _).ne'
  field_simp [hr_pos.ne', hr₀_ne]

/-- **Theorem 2.2** (`arXiv:2101.02593v1`, Section 2, `thm:wrFormula`): when `P` lies strictly
inside `C`, let `θ₁` be the arc angle of skewed sector `APB` and `θ₂` be the arc angle of the
opposite skewed sector `A'PB'`. Then `w / r = cos(θ₂ / 4) / (cos(α / 2) * cos(θ₁ / 4))`. -/
theorem wrFormula {C : Sphere Plane} {A B P : Plane} (h : IsSkewedSector C A B P)
    (hP_in : dist P C.center < C.radius) :
    skewedSectorInradius C A B P / (mkTriangle h.not_collinear).inradius =
      Real.cos (arcAngle C (C.secondInter A (P -ᵥ A)) (C.secondInter B (P -ᵥ B)) P / 4) /
        (Real.cos (∠ A P B / 2) * Real.cos (arcAngle C A B P / 4)) := by
  obtain ⟨hAPA', hA'_mem⟩ := secondInter_sbtw_of_dist_lt h.left_mem hP_in
  obtain ⟨hBPB', hB'_mem⟩ := secondInter_sbtw_of_dist_lt h.right_mem hP_in
  generalize hA'_def : C.secondInter A (P -ᵥ A) = A' at hAPA' hA'_mem ⊢
  generalize hB'_def : C.secondInter B (P -ᵥ B) = B' at hBPB' hB'_mem ⊢
  have hnot_col' : ¬ Collinear ℝ ({A', B', P} : Set Plane) := by
    intro hcol
    apply h.not_collinear
    have hP_mem : P ∈ ({A', B', P} : Set Plane) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [collinear_iff_of_mem hP_mem] at hcol
    rcases hcol with ⟨v, hv⟩
    have hP_mem' : P ∈ ({A, B, P} : Set Plane) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [collinear_iff_of_mem hP_mem']
    rcases hv A' (by simp) with ⟨t₁, ht₁⟩
    rcases hv B' (by simp) with ⟨t₂, ht₂⟩
    have hmemA : A ∈ line[ℝ, P, A'] := by
      rw [affineSpan_pair_comm]; exact hAPA'.left_mem_affineSpan
    have hmemB : B ∈ line[ℝ, P, B'] := by
      rw [affineSpan_pair_comm]; exact hBPB'.left_mem_affineSpan
    rw [← vsub_vadd A P, vadd_left_mem_affineSpan_pair] at hmemA
    rw [← vsub_vadd B P, vadd_left_mem_affineSpan_pair] at hmemB
    rcases hmemA with ⟨r₁, hr₁⟩
    rcases hmemB with ⟨r₂, hr₂⟩
    refine ⟨v, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxA | hxB | hxP
    · rw [hxA]
      refine ⟨r₁ * t₁, ?_⟩
      rw [← vsub_vadd A P, ← hr₁, ← vsub_vadd A' P, ht₁]; simp [vsub_eq_sub, smul_smul]
    · rw [hxB]
      refine ⟨r₂ * t₂, ?_⟩
      rw [← vsub_vadd B P, ← hr₂, ← vsub_vadd B' P, ht₂]; simp [vsub_eq_sub, smul_smul]
    · rw [hxP]
      exact ⟨0, by simp⟩
  have h' : IsSkewedSector C A' B' P :=
    ⟨h.radius_pos, hA'_mem, hB'_mem, hP_in.le, hnot_col'⟩
  have hθ₁ : arcAngle C A B P = 2 * ∠ A B' B :=
    arcAngle_eq_two_mul_inscribed_angle h hB'_mem hBPB'
  have hθ₂ : arcAngle C A' B' P = 2 * ∠ A' A B' := by
    rw [← arcAngle_symm h']
    rw [angle_comm A' A B']
    exact arcAngle_eq_two_mul_inscribed_angle h'.symm h.left_mem hAPA'.symm
  have hnot_col_APB' : ¬ Collinear ℝ ({A, P, B'} : Set Plane) := by
    intro hcol
    apply h.not_collinear
    have hP_mem : P ∈ ({A, P, B'} : Set Plane) :=
      Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    rw [collinear_iff_of_mem hP_mem] at hcol
    rcases hcol with ⟨v, hv⟩
    have hP_mem' : P ∈ ({A, B, P} : Set Plane) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [collinear_iff_of_mem hP_mem']
    rcases hv A (by simp) with ⟨t₁, ht₁⟩
    rcases hv B' (by simp) with ⟨t₂, ht₂⟩
    have hmemB : B ∈ line[ℝ, P, B'] := by
      rw [affineSpan_pair_comm]; exact hBPB'.left_mem_affineSpan
    rw [← vsub_vadd B P, vadd_left_mem_affineSpan_pair] at hmemB
    rcases hmemB with ⟨r₂, hr₂⟩
    refine ⟨v, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hxA | hxB | hxP
    · rw [hxA]; exact ⟨t₁, ht₁⟩
    · rw [hxB]
      refine ⟨r₂ * t₂, ?_⟩
      rw [← vsub_vadd B P, ← hr₂, ← vsub_vadd B' P, ht₂]; simp [vsub_eq_sub, smul_smul]
    · rw [hxP]; exact ⟨0, by simp⟩
  have hB'P_ne : B' ≠ P := hBPB'.right_ne
  have hsum_tri : ∠ A P B' + ∠ P A B' + ∠ A B' P = π := by
    have hs := EuclideanGeometry.angle_add_angle_add_angle_eq_pi A hB'P_ne
    linarith [angle_comm A P B', angle_comm P A B', angle_comm A B' P]
  have hsupp : ∠ A P B + ∠ A P B' = π := by
    rw [angle_comm A P B, angle_comm A P B']
    exact sbtw_angle_add_angle_eq_pi hBPB' A
  have hang_B' : ∠ A B' B = ∠ A B' P := by
    rw [angle_comm A B' B, angle_comm A B' P]
    exact (Sbtw.angle_eq_left A hBPB'.symm).symm
  have hang_A : ∠ A' A B' = ∠ P A B' := by
    rw [angle_comm A' A B', angle_comm P A B']
    exact (Sbtw.angle_eq_right B' hAPA').symm
  have hα_rel : ∠ A P B = arcAngle C A' B' P / 2 + arcAngle C A B P / 2 := by
    rw [hθ₁, hθ₂, hang_B', hang_A]
    linarith
  have hθ₂_sub : arcAngle C A' B' P / 4 = ∠ A P B / 2 - arcAngle C A B P / 4 := by
    linarith
  have hcos_α : Real.cos (∠ A P B / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [h.angle_pos, Real.pi_pos],
      by linarith [h.angle_lt_pi, Real.pi_pos]⟩).ne'
  have hcos_θ₁ : Real.cos (arcAngle C A B P / 4) ≠ 0 := by
    rw [hθ₁, hang_B']
    have hε_pos : 0 < ∠ A B' P := by
      refine lt_of_le_of_ne (angle_nonneg A B' P) fun h0 ↦ hnot_col_APB' ?_
      have h0' : ∠ A B' P = 0 := h0.symm
      unfold EuclideanGeometry.angle at h0'
      rw [InnerProductGeometry.angle_eq_zero_iff] at h0'
      rcases h0'.2 with ⟨r, _, hr⟩
      have hmem : B' ∈ ({A, P, B'} : Set Plane) :=
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [collinear_iff_of_mem hmem]
      refine ⟨A -ᵥ B', fun x hx ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxA | hxP | hxB'
      · rw [hxA]; exact ⟨1, by simp⟩
      · rw [hxP]; exact ⟨r, by rw [← hr, vsub_vadd]⟩
      · rw [hxB']; exact ⟨0, by simp⟩
    have hε_lt : ∠ A B' P < π := by
      have h1 : ∠ A B' P ≤ ∠ A B' P + ∠ P A B' := le_add_of_nonneg_right (angle_nonneg P A B')
      have h2 : ∠ A B' P + ∠ P A B' = ∠ A P B := by linarith
      exact lt_of_le_of_lt (h2 ▸ h1) h.angle_lt_pi
    have hdiv : 2 * ∠ A B' P / 4 = ∠ A B' P / 2 := by ring
    rw [hdiv]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  rw [wrFormula2 h, hθ₂_sub, Real.cos_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp [hcos_α, hcos_θ₁]

end Papers.arxiv_2101_02593
