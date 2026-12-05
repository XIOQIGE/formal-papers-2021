module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Ji, "Several special cases of a square
   problem", arXiv:2105.05250 (v1), https://arxiv.org/abs/2105.05250. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RationalDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.PythagoreanTriples

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Scaling, Parity, Diagonals, and Pythagorean Parameterization

Foundational definitions and preliminary lemmas for Yang Ji's paper *Several special cases of a
square problem* (`arXiv:2105.05250v1`):
1. Vertices of the unit square and side-`$s$` square in `EuclideanSpace ℝ (Fin 2)`, together
   with `HasFourRationalVertexDistances` and its equivalence with
   `EuclideanGeometry.IsRationalDistanceSet` on pairs of opposite vertices.
2. Scaling a point $P \in \mathbb{R}^2$ with four rational distances to the unit square's
   vertices to a minimal positive integer side-length $z > 0$ and coprime integer coordinates
   $(x, y, z)$ with `HasFourIntegralVertexDistances x y z`.
3. Parity constraints (`2 ∣ z` and opposite parities of $x, y$) and the non-existence of points
   with four rational vertex distances on either diagonal line $x = y$ or $x + y = 1$.
4. The double Pythagorean triple parameterization $x = 2abcd$, $y = a^2c^2 - b^2d^2$,
   $z - y = b^2c^2 - a^2d^2$, $z = (a^2 + b^2)(c^2 - d^2)$ with $a, b$ of opposite parity and
   $c, d$ odd.

## Main declarations

* `Papers.arxiv_2105_05250.squareVertex₀₀`, `Papers.arxiv_2105_05250.squareVertex₀₁`,
  `Papers.arxiv_2105_05250.squareVertex₁₁`, `Papers.arxiv_2105_05250.squareVertex₁₀`,
  `Papers.arxiv_2105_05250.unitSquareSet`.
* `Papers.arxiv_2105_05250.HasFourRationalVertexDistances`,
  `Papers.arxiv_2105_05250.HasFourIntegralVertexDistances`,
  `Papers.arxiv_2105_05250.IsPrimitiveIntegralSquareSolution`.
* `Papers.arxiv_2105_05250.exists_primitive_integral_square_of_rational`.
* `Papers.arxiv_2105_05250.IsPrimitiveIntegralSquareSolution.even_z_and_opposite_parity`.
* `Papers.arxiv_2105_05250.no_four_rational_distances_on_diagonal_lines`,
  `Papers.arxiv_2105_05250.no_four_rational_distances_on_unit_square_diagonals`.
* `Papers.arxiv_2105_05250.exists_abcd_of_primitive_integral_square`.

## Source correspondence
* `Several_special_cases_of_a_square_problem_revised_version.tex`: Figure 1 (lines 38–41),
  Section 1 "Preliminary knowledge" (lines 43–57), Abstract / Introduction / Section 2 /
  Conclusion diagonal claims (lines 25–36, 51, 61, 269), and Remark 1 (line 263).

## Formalization notes
None in this module; see `README.md` (`## Formalization Notes`) for Theorem 3 proof notes.
-/

@[expose] public section

namespace Papers.arxiv_2105_05250

open EuclideanGeometry PaperLib.EuclideanGeometry

/-! ### Square Vertices and Rational-Distance Predicates -/

/-- Constructor for planar points in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planePoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

theorem planePoint_def (x y : ℝ) :
    planePoint x y = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] := rfl

@[simp] theorem planePoint_apply_zero (x y : ℝ) : planePoint x y 0 = x := rfl
@[simp] theorem planePoint_apply_one (x y : ℝ) : planePoint x y 1 = y := rfl

/-- Bottom-left vertex $(0, 0)$ of the square of side length $s$. -/
noncomputable def squareVertex₀₀ (_s : ℝ) : EuclideanSpace ℝ (Fin 2) := planePoint 0 0

/-- Top-left vertex $(0, s)$ of the square of side length $s$. -/
noncomputable def squareVertex₀₁ (s : ℝ) : EuclideanSpace ℝ (Fin 2) := planePoint 0 s

/-- Top-right vertex $(s, s)$ of the square of side length $s$. -/
noncomputable def squareVertex₁₁ (s : ℝ) : EuclideanSpace ℝ (Fin 2) := planePoint s s

/-- Bottom-right vertex $(s, 0)$ of the square of side length $s$. -/
noncomputable def squareVertex₁₀ (s : ℝ) : EuclideanSpace ℝ (Fin 2) := planePoint s 0

@[simp] theorem squareVertex₀₀_apply_zero (s : ℝ) : squareVertex₀₀ s 0 = 0 := rfl
@[simp] theorem squareVertex₀₀_apply_one (s : ℝ) : squareVertex₀₀ s 1 = 0 := rfl
@[simp] theorem squareVertex₀₁_apply_zero (s : ℝ) : squareVertex₀₁ s 0 = 0 := rfl
@[simp] theorem squareVertex₀₁_apply_one (s : ℝ) : squareVertex₀₁ s 1 = s := rfl
@[simp] theorem squareVertex₁₁_apply_zero (s : ℝ) : squareVertex₁₁ s 0 = s := rfl
@[simp] theorem squareVertex₁₁_apply_one (s : ℝ) : squareVertex₁₁ s 1 = s := rfl
@[simp] theorem squareVertex₁₀_apply_zero (s : ℝ) : squareVertex₁₀ s 0 = s := rfl
@[simp] theorem squareVertex₁₀_apply_one (s : ℝ) : squareVertex₁₀ s 1 = 0 := rfl

/-- The closed unit square $[0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquareSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | 0 ≤ P 0 ∧ P 0 ≤ 1 ∧ 0 ≤ P 1 ∧ P 1 ≤ 1}

theorem unitSquareSet_def :
    unitSquareSet = {P | 0 ≤ P 0 ∧ P 0 ≤ 1 ∧ 0 ≤ P 1 ∧ P 1 ≤ 1} := rfl

@[simp] theorem mem_unitSquareSet_iff {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ unitSquareSet ↔ 0 ≤ P 0 ∧ P 0 ≤ 1 ∧ 0 ≤ P 1 ∧ P 1 ≤ 1 := Iff.rfl

/-- A point $P \in \mathbb{R}^2$ has **four rational distances to the vertices** of the unit
square $[0, 1]^2$ if its Euclidean distances to $(0,0)$, $(0,1)$, $(1,1)$, and $(1,0)$ are all
rational numbers. -/
def HasFourRationalVertexDistances (P : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∃ q₁ : ℚ, dist P (squareVertex₀₀ 1) = q₁) ∧
  (∃ q₂ : ℚ, dist P (squareVertex₀₁ 1) = q₂) ∧
  (∃ q₃ : ℚ, dist P (squareVertex₁₁ 1) = q₃) ∧
  (∃ q₄ : ℚ, dist P (squareVertex₁₀ 1) = q₄)

theorem hasFourRationalVertexDistances_def (P : EuclideanSpace ℝ (Fin 2)) :
    HasFourRationalVertexDistances P =
      ((∃ q₁ : ℚ, dist P (squareVertex₀₀ 1) = q₁) ∧
       (∃ q₂ : ℚ, dist P (squareVertex₀₁ 1) = q₂) ∧
       (∃ q₃ : ℚ, dist P (squareVertex₁₁ 1) = q₃) ∧
       (∃ q₄ : ℚ, dist P (squareVertex₁₀ 1) = q₄)) := rfl

@[simp] theorem hasFourRationalVertexDistances_iff {P : EuclideanSpace ℝ (Fin 2)} :
    HasFourRationalVertexDistances P ↔
      (∃ q₁ : ℚ, dist P (squareVertex₀₀ 1) = q₁) ∧
      (∃ q₂ : ℚ, dist P (squareVertex₀₁ 1) = q₂) ∧
      (∃ q₃ : ℚ, dist P (squareVertex₁₁ 1) = q₃) ∧
      (∃ q₄ : ℚ, dist P (squareVertex₁₀ 1) = q₄) := Iff.rfl

/-- Squared Euclidean distance formula on `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_sq_eq (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq, sq_abs]

/-- Bridge to `EuclideanGeometry.IsRationalDistanceSet`: `HasFourRationalVertexDistances P`
holds iff the two three-point sets `{P, (0,0), (1,0)}` and `{P, (0,1), (1,1)}` are rational
distance sets. -/
theorem hasFourRationalVertexDistances_iff_isRationalDistanceSet
    (P : EuclideanSpace ℝ (Fin 2)) :
    HasFourRationalVertexDistances P ↔
      IsRationalDistanceSet ({P, squareVertex₀₀ 1, squareVertex₁₀ 1} :
        Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsRationalDistanceSet ({P, squareVertex₀₁ 1, squareVertex₁₁ 1} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  have hd0010 : dist (squareVertex₀₀ 1) (squareVertex₁₀ 1) = (1 : ℚ) := by
    have hsq : dist (squareVertex₀₀ 1) (squareVertex₁₀ 1) ^ 2 = 1 := by
      rw [dist_sq_eq]; simp
    have hnn : 0 ≤ dist (squareVertex₀₀ 1) (squareVertex₁₀ 1) := dist_nonneg
    norm_num
    nlinarith
  have hd0111 : dist (squareVertex₀₁ 1) (squareVertex₁₁ 1) = (1 : ℚ) := by
    have hsq : dist (squareVertex₀₁ 1) (squareVertex₁₁ 1) ^ 2 = 1 := by
      rw [dist_sq_eq]; simp
    have hnn : 0 ≤ dist (squareVertex₀₁ 1) (squareVertex₁₁ 1) := dist_nonneg
    norm_num
    nlinarith
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact h1
      · exact h4
      · rcases h1 with ⟨q, hq⟩; exact ⟨q, by rw [dist_comm]; exact hq⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, hd0010⟩
      · rcases h4 with ⟨q, hq⟩; exact ⟨q, by rw [dist_comm]; exact hq⟩
      · exact ⟨1, by rw [dist_comm]; exact hd0010⟩
      · exact ⟨0, by simp⟩
    · intro x hx y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact h2
      · exact h3
      · rcases h2 with ⟨q, hq⟩; exact ⟨q, by rw [dist_comm]; exact hq⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, hd0111⟩
      · rcases h3 with ⟨q, hq⟩; exact ⟨q, by rw [dist_comm]; exact hq⟩
      · exact ⟨1, by rw [dist_comm]; exact hd0111⟩
      · exact ⟨0, by simp⟩
  · rintro ⟨hA, hB⟩
    exact ⟨hA (by simp) (by simp), hB (by simp) (by simp),
      hB (by simp) (by simp), hA (by simp) (by simp)⟩

/-! ### Integer Scaling and Minimality -/

/-- Integer-scaled condition for a point $(x, y) \in \mathbb{Z}^2$ relative to the square of
side length $z \in \mathbb{Z}$: all four squared vertex distances are integer squares. -/
def HasFourIntegralVertexDistances (x y z : ℤ) : Prop :=
  (∃ r₁ : ℤ, x ^ 2 + y ^ 2 = r₁ ^ 2) ∧
  (∃ r₂ : ℤ, x ^ 2 + (z - y) ^ 2 = r₂ ^ 2) ∧
  (∃ r₃ : ℤ, (z - x) ^ 2 + (z - y) ^ 2 = r₃ ^ 2) ∧
  (∃ r₄ : ℤ, (z - x) ^ 2 + y ^ 2 = r₄ ^ 2)

theorem hasFourIntegralVertexDistances_def (x y z : ℤ) :
    HasFourIntegralVertexDistances x y z =
      ((∃ r₁ : ℤ, x ^ 2 + y ^ 2 = r₁ ^ 2) ∧
       (∃ r₂ : ℤ, x ^ 2 + (z - y) ^ 2 = r₂ ^ 2) ∧
       (∃ r₃ : ℤ, (z - x) ^ 2 + (z - y) ^ 2 = r₃ ^ 2) ∧
       (∃ r₄ : ℤ, (z - x) ^ 2 + y ^ 2 = r₄ ^ 2)) := rfl

@[simp] theorem hasFourIntegralVertexDistances_iff {x y z : ℤ} :
    HasFourIntegralVertexDistances x y z ↔
      (∃ r₁ : ℤ, x ^ 2 + y ^ 2 = r₁ ^ 2) ∧
      (∃ r₂ : ℤ, x ^ 2 + (z - y) ^ 2 = r₂ ^ 2) ∧
      (∃ r₃ : ℤ, (z - x) ^ 2 + (z - y) ^ 2 = r₃ ^ 2) ∧
      (∃ r₄ : ℤ, (z - x) ^ 2 + y ^ 2 = r₄ ^ 2) := Iff.rfl

/-- A primitive integer square configuration: $z > 0$, $\gcd(x, y, z) = 1$, and $(x, y)$ has
four integer distances to the vertices of the $z \times z$ square. -/
def IsPrimitiveIntegralSquareSolution (x y z : ℤ) : Prop :=
  0 < z ∧ Int.gcd x (Int.gcd y z) = 1 ∧ HasFourIntegralVertexDistances x y z

theorem isPrimitiveIntegralSquareSolution_def (x y z : ℤ) :
    IsPrimitiveIntegralSquareSolution x y z =
      (0 < z ∧ Int.gcd x (Int.gcd y z) = 1 ∧ HasFourIntegralVertexDistances x y z) := rfl

@[simp] theorem isPrimitiveIntegralSquareSolution_iff {x y z : ℤ} :
    IsPrimitiveIntegralSquareSolution x y z ↔
      0 < z ∧ Int.gcd x (Int.gcd y z) = 1 ∧ HasFourIntegralVertexDistances x y z := Iff.rfl

/-- Swapping $(x, y) \mapsto (y, x)$ preserves `HasFourIntegralVertexDistances`. -/
theorem HasFourIntegralVertexDistances.swap {x y z : ℤ}
    (h : HasFourIntegralVertexDistances x y z) :
    HasFourIntegralVertexDistances y x z := by
  rcases h with ⟨⟨r₁, h1⟩, ⟨r₂, h2⟩, ⟨r₃, h3⟩, ⟨r₄, h4⟩⟩
  exact ⟨⟨r₁, by linarith⟩, ⟨r₄, by linarith⟩, ⟨r₃, by linarith⟩, ⟨r₂, by linarith⟩⟩

/-- Reflecting $x \mapsto z - x$ preserves `HasFourIntegralVertexDistances`. -/
theorem HasFourIntegralVertexDistances.reflect_fst {x y z : ℤ}
    (h : HasFourIntegralVertexDistances x y z) :
    HasFourIntegralVertexDistances (z - x) y z := by
  rcases h with ⟨⟨r₁, h1⟩, ⟨r₂, h2⟩, ⟨r₃, h3⟩, ⟨r₄, h4⟩⟩
  exact ⟨⟨r₄, h4⟩, ⟨r₃, h3⟩, ⟨r₂, by simpa [sub_sub_cancel] using h2⟩,
    ⟨r₁, by simpa [sub_sub_cancel] using h1⟩⟩

/-- Reflecting $y \mapsto z - y$ preserves `HasFourIntegralVertexDistances`. -/
theorem HasFourIntegralVertexDistances.reflect_snd {x y z : ℤ}
    (h : HasFourIntegralVertexDistances x y z) :
    HasFourIntegralVertexDistances x (z - y) z := by
  rcases h with ⟨⟨r₁, h1⟩, ⟨r₂, h2⟩, ⟨r₃, h3⟩, ⟨r₄, h4⟩⟩
  exact ⟨⟨r₂, h2⟩, ⟨r₁, by simpa [sub_sub_cancel] using h1⟩,
    ⟨r₄, by simpa [sub_sub_cancel] using h4⟩, ⟨r₃, h3⟩⟩

private lemma gcd_three_swap (x y z : ℤ) :
    Int.gcd y (Int.gcd x z) = Int.gcd x (Int.gcd y z) := by
  apply Nat.dvd_antisymm
  · have hx : (Int.gcd y (Int.gcd x z) : ℤ) ∣ x :=
      dvd_trans (Int.gcd_dvd_right y (Int.gcd x z)) (Int.gcd_dvd_left x z)
    have hy : (Int.gcd y (Int.gcd x z) : ℤ) ∣ y := Int.gcd_dvd_left y (Int.gcd x z)
    have hz : (Int.gcd y (Int.gcd x z) : ℤ) ∣ z :=
      dvd_trans (Int.gcd_dvd_right y (Int.gcd x z)) (Int.gcd_dvd_right x z)
    exact Int.dvd_gcd hx (Int.ofNat_dvd.mpr (Int.dvd_gcd hy hz))
  · have hy : (Int.gcd x (Int.gcd y z) : ℤ) ∣ y :=
      dvd_trans (Int.gcd_dvd_right x (Int.gcd y z)) (Int.gcd_dvd_left y z)
    have hx : (Int.gcd x (Int.gcd y z) : ℤ) ∣ x := Int.gcd_dvd_left x (Int.gcd y z)
    have hz : (Int.gcd x (Int.gcd y z) : ℤ) ∣ z :=
      dvd_trans (Int.gcd_dvd_right x (Int.gcd y z)) (Int.gcd_dvd_right y z)
    exact Int.dvd_gcd hy (Int.ofNat_dvd.mpr (Int.dvd_gcd hx hz))

private lemma gcd_three_sub_fst (x y z : ℤ) :
    Int.gcd (z - x) (Int.gcd y z) = Int.gcd x (Int.gcd y z) := by
  apply Nat.dvd_antisymm
  · have hd1 : (Int.gcd (z - x) (Int.gcd y z) : ℤ) ∣ z - x := Int.gcd_dvd_left (z - x) (Int.gcd y z)
    have hyz : (Int.gcd (z - x) (Int.gcd y z) : ℤ) ∣ (Int.gcd y z : ℤ) :=
      Int.gcd_dvd_right (z - x) (Int.gcd y z)
    have hd2 : (Int.gcd (z - x) (Int.gcd y z) : ℤ) ∣ z := dvd_trans hyz (Int.gcd_dvd_right y z)
    have hsub := dvd_sub hd2 hd1
    rw [sub_sub_cancel] at hsub
    exact Int.dvd_gcd hsub hyz
  · have hd1 : (Int.gcd x (Int.gcd y z) : ℤ) ∣ x := Int.gcd_dvd_left x (Int.gcd y z)
    have hyz : (Int.gcd x (Int.gcd y z) : ℤ) ∣ (Int.gcd y z : ℤ) :=
      Int.gcd_dvd_right x (Int.gcd y z)
    have hd2 : (Int.gcd x (Int.gcd y z) : ℤ) ∣ z := dvd_trans hyz (Int.gcd_dvd_right y z)
    exact Int.dvd_gcd (dvd_sub hd2 hd1) hyz

/-- Swapping coordinates preserves `IsPrimitiveIntegralSquareSolution`. -/
theorem IsPrimitiveIntegralSquareSolution.swap {x y z : ℤ}
    (h : IsPrimitiveIntegralSquareSolution x y z) :
    IsPrimitiveIntegralSquareSolution y x z :=
  ⟨h.1, by rw [gcd_three_swap]; exact h.2.1, h.2.2.swap⟩

/-- Reflecting $x \mapsto z - x$ preserves `IsPrimitiveIntegralSquareSolution`. -/
theorem IsPrimitiveIntegralSquareSolution.reflect_fst {x y z : ℤ}
    (h : IsPrimitiveIntegralSquareSolution x y z) :
    IsPrimitiveIntegralSquareSolution (z - x) y z :=
  ⟨h.1, by rw [gcd_three_sub_fst]; exact h.2.1, h.2.2.reflect_fst⟩

/-- Reflecting $y \mapsto z - y$ preserves `IsPrimitiveIntegralSquareSolution`. -/
theorem IsPrimitiveIntegralSquareSolution.reflect_snd {x y z : ℤ}
    (h : IsPrimitiveIntegralSquareSolution x y z) :
    IsPrimitiveIntegralSquareSolution x (z - y) z :=
  (h.swap.reflect_fst).swap

private lemma int_dvd_of_sq_dvd_sq {g r s : ℤ} (h : g ^ 2 * s = r ^ 2) : g ∣ r := by
  have hd : g ^ 2 ∣ r ^ 2 := ⟨s, h.symm⟩
  exact (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd

private lemma clear_rat_den (q : ℚ) (M : ℕ) :
    ∃ x : ℤ, (x : ℚ) = ((q.den * M : ℕ) : ℤ) * q := by
  refine ⟨q.num * (M : ℤ), ?_⟩
  simp only [Int.cast_natCast, Int.cast_mul, Nat.cast_mul]
  calc (q.num : ℚ) * (M : ℚ) = (q * (q.den : ℚ)) * (M : ℚ) := by rw [Rat.mul_den_eq_num]
    _ = (q.den : ℚ) * (M : ℚ) * q := by ring

/-- **Section 1 Scaling & Minimality Reduction**: If $P \in \mathbb{R}^2$ has four rational
distances to the vertices of the unit square $[0, 1]^2$, then there exist integers $x, y, z$ with
$z > 0$, $\gcd(x, y, z) = 1$, $P = (x/z, y/z)$, and `HasFourIntegralVertexDistances x y z`. -/
theorem exists_primitive_integral_square_of_rational {P : EuclideanSpace ℝ (Fin 2)}
    (hP : HasFourRationalVertexDistances P) :
    ∃ x y z : ℤ, IsPrimitiveIntegralSquareSolution x y z ∧
      P 0 = (x : ℝ) / (z : ℝ) ∧ P 1 = (y : ℝ) / (z : ℝ) := by
  rcases hP with ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, ⟨q₃, hq₃⟩, ⟨q₄, hq₄⟩⟩
  have hd1 : P 0 ^ 2 + P 1 ^ 2 = (q₁ : ℝ) ^ 2 := by
    have h := congrArg (· ^ 2) hq₁; rw [dist_sq_eq] at h; simpa using h
  have hd2 : P 0 ^ 2 + (P 1 - 1) ^ 2 = (q₂ : ℝ) ^ 2 := by
    have h := congrArg (· ^ 2) hq₂; rw [dist_sq_eq] at h; simpa using h
  have hd3 : (P 0 - 1) ^ 2 + (P 1 - 1) ^ 2 = (q₃ : ℝ) ^ 2 := by
    have h := congrArg (· ^ 2) hq₃; rw [dist_sq_eq] at h; simpa using h
  have hd4 : (P 0 - 1) ^ 2 + P 1 ^ 2 = (q₄ : ℝ) ^ 2 := by
    have h := congrArg (· ^ 2) hq₄; rw [dist_sq_eq] at h; simpa using h
  set qu : ℚ := (q₁ ^ 2 - q₄ ^ 2 + 1) / 2
  set qv : ℚ := (q₁ ^ 2 - q₂ ^ 2 + 1) / 2
  have hP0 : P 0 = (qu : ℝ) := by
    have : 2 * P 0 - 1 = (q₁ : ℝ) ^ 2 - (q₄ : ℝ) ^ 2 := by linarith
    simp only [qu, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_one,
      Rat.cast_ofNat]
    linarith
  have hP1 : P 1 = (qv : ℝ) := by
    have : 2 * P 1 - 1 = (q₁ : ℝ) ^ 2 - (q₂ : ℝ) ^ 2 := by linarith
    simp only [qv, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_pow, Rat.cast_one,
      Rat.cast_ofNat]
    linarith
  let N : ℕ := qu.den * qv.den * q₁.den * q₂.den * q₃.den * q₄.den
  have hN_pos : 0 < N := by
    dsimp [N]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos qu.pos qv.pos) q₁.pos) q₂.pos) q₃.pos) q₄.pos
  let z₀ : ℤ := (N : ℤ)
  have hz₀_pos : 0 < z₀ := Int.natCast_pos.mpr hN_pos
  obtain ⟨x₀, hx₀⟩ := clear_rat_den qu (qv.den * q₁.den * q₂.den * q₃.den * q₄.den)
  have hx₀' : (x₀ : ℚ) = (z₀ : ℚ) * qu := by rw [hx₀]; dsimp [z₀, N]; push_cast; ring
  obtain ⟨y₀, hy₀⟩ := clear_rat_den qv (qu.den * q₁.den * q₂.den * q₃.den * q₄.den)
  have hy₀' : (y₀ : ℚ) = (z₀ : ℚ) * qv := by rw [hy₀]; dsimp [z₀, N]; push_cast; ring
  obtain ⟨s₁, hs₁⟩ := clear_rat_den q₁ (qu.den * qv.den * q₂.den * q₃.den * q₄.den)
  have hs₁' : (s₁ : ℚ) = (z₀ : ℚ) * q₁ := by rw [hs₁]; dsimp [z₀, N]; push_cast; ring
  obtain ⟨s₂, hs₂⟩ := clear_rat_den q₂ (qu.den * qv.den * q₁.den * q₃.den * q₄.den)
  have hs₂' : (s₂ : ℚ) = (z₀ : ℚ) * q₂ := by rw [hs₂]; dsimp [z₀, N]; push_cast; ring
  obtain ⟨s₃, hs₃⟩ := clear_rat_den q₃ (qu.den * qv.den * q₁.den * q₂.den * q₄.den)
  have hs₃' : (s₃ : ℚ) = (z₀ : ℚ) * q₃ := by rw [hs₃]; dsimp [z₀, N]; push_cast; ring
  obtain ⟨s₄, hs₄⟩ := clear_rat_den q₄ (qu.den * qv.den * q₁.den * q₂.den * q₃.den)
  have hs₄' : (s₄ : ℚ) = (z₀ : ℚ) * q₄ := by rw [hs₄]; dsimp [z₀, N]; push_cast; ring
  have hx₀R : (x₀ : ℝ) = (z₀ : ℝ) * P 0 := by rw [hP0]; exact_mod_cast hx₀'
  have hy₀R : (y₀ : ℝ) = (z₀ : ℝ) * P 1 := by rw [hP1]; exact_mod_cast hy₀'
  have heq1 : x₀ ^ 2 + y₀ ^ 2 = s₁ ^ 2 := Int.cast_injective (α := ℝ) (by
    have hs : (s₁ : ℝ) = (z₀ : ℝ) * (q₁ : ℝ) := by exact_mod_cast hs₁'
    push_cast; rw [hx₀R, hy₀R, hs]; linear_combination (z₀ : ℝ) ^ 2 * hd1)
  have heq2 : x₀ ^ 2 + (z₀ - y₀) ^ 2 = s₂ ^ 2 := Int.cast_injective (α := ℝ) (by
    have hs : (s₂ : ℝ) = (z₀ : ℝ) * (q₂ : ℝ) := by exact_mod_cast hs₂'
    push_cast; rw [hx₀R, hy₀R, hs]; linear_combination (z₀ : ℝ) ^ 2 * hd2)
  have heq3 : (z₀ - x₀) ^ 2 + (z₀ - y₀) ^ 2 = s₃ ^ 2 := Int.cast_injective (α := ℝ) (by
    have hs : (s₃ : ℝ) = (z₀ : ℝ) * (q₃ : ℝ) := by exact_mod_cast hs₃'
    push_cast; rw [hx₀R, hy₀R, hs]; linear_combination (z₀ : ℝ) ^ 2 * hd3)
  have heq4 : (z₀ - x₀) ^ 2 + y₀ ^ 2 = s₄ ^ 2 := Int.cast_injective (α := ℝ) (by
    have hs : (s₄ : ℝ) = (z₀ : ℝ) * (q₄ : ℝ) := by exact_mod_cast hs₄'
    push_cast; rw [hx₀R, hy₀R, hs]; linear_combination (z₀ : ℝ) ^ 2 * hd4)
  let g : ℕ := Int.gcd x₀ (Int.gcd y₀ z₀)
  have hg_pos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    have hzd : (g : ℤ) ∣ z₀ :=
      dvd_trans (Int.gcd_dvd_right x₀ (Int.gcd y₀ z₀)) (Int.gcd_dvd_right y₀ z₀)
    rw [hg0] at hzd; norm_num at hzd; omega
  obtain ⟨x, hx⟩ : (g : ℤ) ∣ x₀ := Int.gcd_dvd_left x₀ (Int.gcd y₀ z₀)
  obtain ⟨y, hy⟩ : (g : ℤ) ∣ y₀ :=
    dvd_trans (Int.gcd_dvd_right x₀ (Int.gcd y₀ z₀)) (Int.gcd_dvd_left y₀ z₀)
  obtain ⟨z, hz⟩ : (g : ℤ) ∣ z₀ :=
    dvd_trans (Int.gcd_dvd_right x₀ (Int.gcd y₀ z₀)) (Int.gcd_dvd_right y₀ z₀)
  have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
  have hz_pos : 0 < z := by
    have : (0 : ℤ) < (g : ℤ) * z := by rw [← hz]; exact hz₀_pos
    exact pos_of_mul_pos_right this (Int.natCast_nonneg g)
  have hgcd_prim : Int.gcd x (Int.gcd y z) = 1 := by
    have h1 : Int.gcd ((g : ℤ) * x) (Int.gcd ((g : ℤ) * y) ((g : ℤ) * z)) =
        g * Int.gcd x (Int.gcd y z) := by
      rw [Int.gcd_mul_left (g : ℤ) y z, Int.natAbs_natCast, Nat.cast_mul,
        Int.gcd_mul_left (g : ℤ) x (Int.gcd y z), Int.natAbs_natCast]
    have h2 : Int.gcd ((g : ℤ) * x) (Int.gcd ((g : ℤ) * y) ((g : ℤ) * z)) = g * 1 := by
      rw [← hx, ← hy, ← hz, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (h1.symm.trans h2)
  obtain ⟨r₁, hr₁⟩ : (g : ℤ) ∣ s₁ := int_dvd_of_sq_dvd_sq (s := x ^ 2 + y ^ 2) (by
    calc (g : ℤ) ^ 2 * (x ^ 2 + y ^ 2) = ((g : ℤ) * x) ^ 2 + ((g : ℤ) * y) ^ 2 := by ring
      _ = s₁ ^ 2 := by rw [← hx, ← hy, heq1])
  obtain ⟨r₂, hr₂⟩ : (g : ℤ) ∣ s₂ := int_dvd_of_sq_dvd_sq (s := x ^ 2 + (z - y) ^ 2) (by
    calc (g : ℤ) ^ 2 * (x ^ 2 + (z - y) ^ 2)
        = ((g : ℤ) * x) ^ 2 + ((g : ℤ) * z - (g : ℤ) * y) ^ 2 := by ring
      _ = s₂ ^ 2 := by rw [← hx, ← hy, ← hz, heq2])
  obtain ⟨r₃, hr₃⟩ : (g : ℤ) ∣ s₃ :=
    int_dvd_of_sq_dvd_sq (s := (z - x) ^ 2 + (z - y) ^ 2) (by
      calc (g : ℤ) ^ 2 * ((z - x) ^ 2 + (z - y) ^ 2)
          = ((g : ℤ) * z - (g : ℤ) * x) ^ 2 + ((g : ℤ) * z - (g : ℤ) * y) ^ 2 := by ring
        _ = s₃ ^ 2 := by rw [← hx, ← hy, ← hz, heq3])
  obtain ⟨r₄, hr₄⟩ : (g : ℤ) ∣ s₄ := int_dvd_of_sq_dvd_sq (s := (z - x) ^ 2 + y ^ 2) (by
    calc (g : ℤ) ^ 2 * ((z - x) ^ 2 + y ^ 2)
        = ((g : ℤ) * z - (g : ℤ) * x) ^ 2 + ((g : ℤ) * y) ^ 2 := by ring
      _ = s₄ ^ 2 := by rw [← hx, ← hy, ← hz, heq4])
  have hg2_ne : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg_ne
  have hz_ne : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hz_pos)
  have hg_ne' : (g : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hg_ne
  refine ⟨x, y, z, ⟨hz_pos, hgcd_prim, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨r₁, mul_left_cancel₀ hg2_ne ?_⟩
    calc (g : ℤ) ^ 2 * (x ^ 2 + y ^ 2) = ((g : ℤ) * x) ^ 2 + ((g : ℤ) * y) ^ 2 := by ring
      _ = (g : ℤ) ^ 2 * r₁ ^ 2 := by rw [← hx, ← hy, heq1, hr₁]; ring
  · refine ⟨r₂, mul_left_cancel₀ hg2_ne ?_⟩
    calc (g : ℤ) ^ 2 * (x ^ 2 + (z - y) ^ 2)
        = ((g : ℤ) * x) ^ 2 + ((g : ℤ) * z - (g : ℤ) * y) ^ 2 := by ring
      _ = (g : ℤ) ^ 2 * r₂ ^ 2 := by rw [← hx, ← hy, ← hz, heq2, hr₂]; ring
  · refine ⟨r₃, mul_left_cancel₀ hg2_ne ?_⟩
    calc (g : ℤ) ^ 2 * ((z - x) ^ 2 + (z - y) ^ 2)
        = ((g : ℤ) * z - (g : ℤ) * x) ^ 2 + ((g : ℤ) * z - (g : ℤ) * y) ^ 2 := by ring
      _ = (g : ℤ) ^ 2 * r₃ ^ 2 := by rw [← hx, ← hy, ← hz, heq3, hr₃]; ring
  · refine ⟨r₄, mul_left_cancel₀ hg2_ne ?_⟩
    calc (g : ℤ) ^ 2 * ((z - x) ^ 2 + y ^ 2)
        = ((g : ℤ) * z - (g : ℤ) * x) ^ 2 + ((g : ℤ) * y) ^ 2 := by ring
      _ = (g : ℤ) ^ 2 * r₄ ^ 2 := by rw [← hx, ← hy, ← hz, heq4, hr₄]; ring
  · rw [eq_div_iff hz_ne]
    apply mul_left_cancel₀ hg_ne'
    have hx' : (x₀ : ℝ) = (g : ℝ) * (x : ℝ) := by exact_mod_cast hx
    have hz' : (z₀ : ℝ) = (g : ℝ) * (z : ℝ) := by exact_mod_cast hz
    calc (g : ℝ) * (P 0 * (z : ℝ)) = P 0 * ((g : ℝ) * (z : ℝ)) := by ring
      _ = (z₀ : ℝ) * P 0 := by rw [← hz', mul_comm]
      _ = (x₀ : ℝ) := hx₀R.symm
      _ = (g : ℝ) * (x : ℝ) := hx'
  · rw [eq_div_iff hz_ne]
    apply mul_left_cancel₀ hg_ne'
    have hy' : (y₀ : ℝ) = (g : ℝ) * (y : ℝ) := by exact_mod_cast hy
    have hz' : (z₀ : ℝ) = (g : ℝ) * (z : ℝ) := by exact_mod_cast hz
    calc (g : ℝ) * (P 1 * (z : ℝ)) = P 1 * ((g : ℝ) * (z : ℝ)) := by ring
      _ = (z₀ : ℝ) * P 1 := by rw [← hz', mul_comm]
      _ = (y₀ : ℝ) := hy₀R.symm
      _ = (g : ℝ) * (y : ℝ) := hy'

/-! ### Parity Constraints and the Diagonal Theorem -/

/-- The sum of two odd squares is never an integer square (`u^2 + v^2 ≡ 2 (mod 4)`). -/
theorem not_sq_add_sq_eq_sq_of_odd {u v r : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1) :
    u ^ 2 + v ^ 2 ≠ r ^ 2 := by
  intro h
  obtain ⟨ku, rfl⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
  obtain ⟨kv, rfl⟩ : ∃ k, v = 2 * k + 1 := ⟨v / 2, by omega⟩
  rcases Int.emod_two_eq_zero_or_one r with hr0 | hr1
  · obtain ⟨kr, rfl⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
    set Q : ℤ := ku ^ 2 + ku + kv ^ 2 + kv - kr ^ 2
    have hid : (2 * ku + 1) ^ 2 + (2 * kv + 1) ^ 2 - (2 * kr) ^ 2 = 4 * Q + 2 := by
      dsimp [Q]; ring
    omega
  · obtain ⟨kr, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
    set Q : ℤ := ku ^ 2 + ku + kv ^ 2 + kv - kr ^ 2 - kr
    have hid : (2 * ku + 1) ^ 2 + (2 * kv + 1) ^ 2 - (2 * kr + 1) ^ 2 = 4 * Q + 1 := by
      dsimp [Q]; ring
    omega

/-- **Section 1 Parity Lemma**: In any primitive integer square solution $(x, y, z)$, the
side-length $z$ is even and the coordinates $x, y$ have opposite parities. -/
theorem IsPrimitiveIntegralSquareSolution.even_z_and_opposite_parity {x y z : ℤ}
    (h : IsPrimitiveIntegralSquareSolution x y z) :
    2 ∣ z ∧ (x % 2 = 0 ∧ y % 2 = 1 ∨ x % 2 = 1 ∧ y % 2 = 0) := by
  rcases h with ⟨_, hgcd, ⟨r₁, h1⟩, ⟨r₂, h2⟩, ⟨r₃, h3⟩, ⟨r₄, h4⟩⟩
  have hxy_opp : x % 2 = 0 ∧ y % 2 = 1 ∨ x % 2 = 1 ∧ y % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1 <;>
      rcases Int.emod_two_eq_zero_or_one y with hy0 | hy1
    · exfalso
      have hz_odd : z % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one z with hz0 | hz1
        · have h2yz : (2 : ℕ) ∣ Int.gcd y z :=
            Int.dvd_gcd (Int.dvd_of_emod_eq_zero hy0) (Int.dvd_of_emod_eq_zero hz0)
          have h2dvd : (2 : ℕ) ∣ Int.gcd x (Int.gcd y z) :=
            Int.dvd_gcd (Int.dvd_of_emod_eq_zero hx0) (Int.ofNat_dvd_left.mpr h2yz)
          rw [hgcd] at h2dvd; omega
        · exact hz1
      exact not_sq_add_sq_eq_sq_of_odd (u := z - x) (v := z - y) (r := r₃)
        (by omega) (by omega) h3
    · exact Or.inl ⟨hx0, hy1⟩
    · exact Or.inr ⟨hx1, hy0⟩
    · exact False.elim (not_sq_add_sq_eq_sq_of_odd hx1 hy1 h1)
  refine ⟨?_, hxy_opp⟩
  apply Int.dvd_of_emod_eq_zero
  rcases Int.emod_two_eq_zero_or_one z with hz0 | hz1
  · exact hz0
  · exfalso
    rcases hxy_opp with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
    · exact not_sq_add_sq_eq_sq_of_odd (u := z - x) (v := y) (r := r₄)
        (by omega) hy1 h4
    · exact not_sq_add_sq_eq_sq_of_odd (u := x) (v := z - y) (r := r₂)
        hx1 (by omega) h2

/-- **Diagonal Theorem (Whole Plane, Remark 1)**: No point $P \in \mathbb{R}^2$ lying on
either diagonal line $P\ 0 = P\ 1$ or $P\ 0 + P\ 1 = 1$ of the unit square has four rational
distances to the vertices of the unit square. -/
theorem no_four_rational_distances_on_diagonal_lines {P : EuclideanSpace ℝ (Fin 2)}
    (hdiag : P 0 = P 1 ∨ P 0 + P 1 = 1) :
    ¬ HasFourRationalVertexDistances P := by
  intro hP
  obtain ⟨x, y, z, hprim, hxP, hyP⟩ := exists_primitive_integral_square_of_rational hP
  obtain ⟨hz_even, hxy_opp⟩ := hprim.even_z_and_opposite_parity
  have hz_ne : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hprim.1)
  rcases hdiag with heq | hsum
  · have hxy_eq : x = y := by
      apply Int.cast_injective (α := ℝ)
      apply mul_right_cancel₀ hz_ne
      calc (x : ℝ) * (z : ℝ) = ((x : ℝ) / (z : ℝ)) * (z : ℝ) ^ 2 := by field_simp [hz_ne]
        _ = P 0 * (z : ℝ) ^ 2 := by rw [hxP]
        _ = P 1 * (z : ℝ) ^ 2 := by rw [heq]
        _ = ((y : ℝ) / (z : ℝ)) * (z : ℝ) ^ 2 := by rw [hyP]
        _ = (y : ℝ) * (z : ℝ) := by field_simp [hz_ne]
    omega
  · have hxy_sum : x + y = z := by
      apply Int.cast_injective (α := ℝ)
      rw [hxP, hyP] at hsum
      have h1 : (x : ℝ) + (y : ℝ) = (z : ℝ) := by
        calc (x : ℝ) + (y : ℝ) = ((x : ℝ) / (z : ℝ) + (y : ℝ) / (z : ℝ)) * (z : ℝ) := by
              field_simp [hz_ne]
          _ = 1 * (z : ℝ) := by rw [hsum]
          _ = (z : ℝ) := one_mul _
      exact_mod_cast h1
    obtain ⟨k, rfl⟩ := hz_even
    omega

/-- **Diagonal Theorem (Unit Square)**: No point on the diagonals of the unit square
$[0, 1]^2$ has four rational distances to the vertices. -/
theorem no_four_rational_distances_on_unit_square_diagonals {P : EuclideanSpace ℝ (Fin 2)}
    (_hmem : P ∈ unitSquareSet) (hdiag : P 0 = P 1 ∨ P 0 + P 1 = 1) :
    ¬ HasFourRationalVertexDistances P :=
  no_four_rational_distances_on_diagonal_lines hdiag

/-! ### Double Pythagorean Triple Parameterization -/

private lemma exists_coprime_factorization_of_mul_eq {u v w t : ℤ}
    (huv : Int.gcd u v = 1) (hwt : Int.gcd w t = 1) (heq : u * v = w * t) :
    ∃ a b c d : ℤ,
      Int.gcd a b = 1 ∧ Int.gcd c d = 1 ∧
      u = a * c ∧ v = b * d ∧ w = b * c ∧ t = a * d := by
  let a : ℤ := (Int.gcd u t : ℤ)
  by_cases ha0 : a = 0
  · have ha_nat : Int.gcd u t = 0 := Int.ofNat_eq_zero.mp ha0
    have hu0 : u = 0 := (Int.gcd_eq_zero_iff.mp ha_nat).1
    have ht0 : t = 0 := (Int.gcd_eq_zero_iff.mp ha_nat).2
    rw [hu0] at huv; rw [ht0] at hwt
    simp only [Int.gcd_zero_left, Int.gcd_zero_right] at huv hwt
    have hv_cases : v = 1 ∨ v = -1 := Int.natAbs_eq_iff.mp huv
    have hw_cases : w = 1 ∨ w = -1 := Int.natAbs_eq_iff.mp hwt
    rcases hv_cases with rfl | rfl <;> rcases hw_cases with rfl | rfl
    · exact ⟨0, 1, 1, 1, by simp, by simp, by simp [hu0], by simp, by simp, by simp [ht0]⟩
    · exact ⟨0, -1, 1, -1, by simp, by simp, by simp [hu0], by simp, by simp, by simp [ht0]⟩
    · exact ⟨0, 1, 1, -1, by simp, by simp, by simp [hu0], by simp, by simp, by simp [ht0]⟩
    · exact ⟨0, -1, 1, 1, by simp, by simp, by simp [hu0], by simp, by simp, by simp [ht0]⟩
  · have ha_dvd_u : a ∣ u := Int.gcd_dvd_left u t
    have ha_dvd_t : a ∣ t := Int.gcd_dvd_right u t
    obtain ⟨c, hc⟩ := ha_dvd_u
    obtain ⟨d, hd⟩ := ha_dvd_t
    have ha_pos : 0 < Int.gcd u t := Nat.pos_of_ne_zero (Int.ofNat_ne_zero.mp ha0)
    have hcd : Int.gcd c d = 1 := by
      have h1 : Int.gcd ((Int.gcd u t : ℤ) * c) ((Int.gcd u t : ℤ) * d) =
          Int.gcd u t * Int.gcd c d := by
        rw [Int.gcd_mul_left (Int.gcd u t : ℤ) c d, Int.natAbs_natCast]
      have h2 : Int.gcd ((Int.gcd u t : ℤ) * c) ((Int.gcd u t : ℤ) * d) = Int.gcd u t * 1 := by
        rw [← hc, ← hd, mul_one]
      exact Nat.eq_of_mul_eq_mul_left ha_pos (h1.symm.trans h2)
    by_cases hc0 : c = 0
    · have hu0 : u = 0 := by rw [hc, hc0, mul_zero]
      have hw0 : w = 0 := by
        have h1 : w * d = 0 := mul_left_cancel₀ ha0 (by
          calc a * (w * d) = w * (a * d) := by ring
            _ = w * t := by rw [← hd]
            _ = u * v := heq.symm
            _ = 0 := by rw [hu0, zero_mul]
            _ = a * 0 := by ring)
        rcases mul_eq_zero.mp h1 with hw | hd0
        · exact hw
        · exfalso; rw [hc0, hd0] at hcd; simp at hcd
      rw [hw0] at hwt; simp only [Int.gcd_zero_left] at hwt
      have ht1 : t = 1 ∨ t = -1 := Int.natAbs_eq_iff.mp hwt
      have hd1 : d = 1 ∨ d = -1 := by
        rw [hc0] at hcd
        simp only [Int.gcd_zero_left] at hcd
        exact Int.natAbs_eq_iff.mp hcd
      have hd_sq : d * d = 1 := by rcases hd1 with rfl | rfl <;> norm_num
      have hab' : Int.gcd a (v * d) = 1 := by
        have ha1 : a = 1 := by
          dsimp [a]; rw [hu0, Int.gcd_zero_left]
          rcases ht1 with rfl | rfl <;> decide
        rw [ha1]; simp
      exact ⟨a, v * d, c, d, hab', hcd, hc, by rw [mul_assoc, hd_sq, mul_one],
        by rw [hc0, mul_zero, hw0], hd⟩
    · have hc_dvd_w : c ∣ w := by
        have h1 : w * d = c * v := mul_left_cancel₀ ha0 (by
          calc a * (w * d) = w * (a * d) := by ring
            _ = w * t := by rw [← hd]
            _ = u * v := heq.symm
            _ = (a * c) * v := by rw [hc]
            _ = a * (c * v) := by ring)
        exact (Int.isCoprime_iff_gcd_eq_one.mpr hcd).dvd_of_dvd_mul_right ⟨v, h1⟩
      obtain ⟨b, hb⟩ := hc_dvd_w
      have hv_eq : v = b * d := by
        apply mul_left_cancel₀ (mul_ne_zero ha0 hc0)
        calc (a * c) * v = u * v := by rw [← hc]
          _ = w * t := heq
          _ = (c * b) * (a * d) := by rw [hb, hd]
          _ = (a * c) * (b * d) := by ring
      have hab : Int.gcd a b = 1 := by
        apply Int.isCoprime_iff_gcd_eq_one.mp
        have huv_cop : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr huv
        rw [hc, hv_eq] at huv_cop
        exact huv_cop.of_mul_left_left.of_mul_right_left
      exact ⟨a, b, c, d, hab, hcd, hc, hv_eq, by rw [hb, mul_comm], hd⟩

private lemma pythagorean_even_odd_params {x y r : ℤ}
    (hpyth : PythagoreanTriple x y r) (hgcd : Int.gcd x y = 1) (hy_odd : y % 2 = 1) :
    ∃ u v : ℤ,
      Int.gcd u v = 1 ∧
      (u % 2 = 0 ∧ v % 2 = 1 ∨ u % 2 = 1 ∧ v % 2 = 0) ∧
      x = 2 * u * v ∧ y = u ^ 2 - v ^ 2 := by
  obtain ⟨u, v, hxy, _, huv_gcd, huv_par⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpyth, hgcd⟩
  rcases hxy with ⟨_, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
  · exfalso
    rw [hy_eq, mul_assoc, Int.mul_emod_right] at hy_odd
    exact zero_ne_one hy_odd
  · exact ⟨u, v, huv_gcd, huv_par, hx_eq, hy_eq⟩

private lemma odd_factors_of_mul_odd {p q : ℤ} (hpq : (p * q) % 2 = 1) :
    p % 2 = 1 ∧ q % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one p with hp0 | hp1 <;>
    rcases Int.emod_two_eq_zero_or_one q with hq0 | hq1
  · obtain ⟨kp, rfl⟩ : ∃ k, p = 2 * k := ⟨p / 2, by omega⟩
    have hid : 2 * kp * q = 2 * (kp * q) := by ring
    omega
  · obtain ⟨kp, rfl⟩ : ∃ k, p = 2 * k := ⟨p / 2, by omega⟩
    have hid : 2 * kp * q = 2 * (kp * q) := by ring
    omega
  · obtain ⟨kq, rfl⟩ : ∃ k, q = 2 * k := ⟨q / 2, by omega⟩
    have hid : p * (2 * kq) = 2 * (p * kq) := by ring
    omega
  · exact ⟨hp1, hq1⟩

/-- **Section 1 Double Pythagorean Triple Parameterization**: For any primitive integer square
solution $(x, y, z)$ with $\gcd(x, y) = 1$, $\gcd(x, z - y) = 1$, $x$ even, $y$ odd, and $4 \mid z$,
there exist integers $a, b, c, d$ with $\gcd(a, b) = 1$, $\gcd(c, d) = 1$, $c$ and $d$ odd, $a$ and
$b$ of opposite parity, $x = 2abcd$, $y = a^2 c^2 - b^2 d^2$, $z - y = b^2 c^2 - a^2 d^2$, and
$z = (a^2 + b^2)(c^2 - d^2)$. -/
theorem exists_abcd_of_primitive_integral_square {x y z : ℤ}
    (h : IsPrimitiveIntegralSquareSolution x y z) (hxy : Int.gcd x y = 1)
    (hxzy : Int.gcd x (z - y) = 1)
    (_hx_even : x % 2 = 0) (hy_odd : y % 2 = 1) (hz4 : (4 : ℤ) ∣ z) :
    ∃ a b c d : ℤ,
      Int.gcd a b = 1 ∧ Int.gcd c d = 1 ∧
      (a % 2 = 0 ∧ b % 2 = 1 ∨ a % 2 = 1 ∧ b % 2 = 0) ∧
      c % 2 = 1 ∧ d % 2 = 1 ∧
      x = 2 * a * b * c * d ∧
      y = a ^ 2 * c ^ 2 - b ^ 2 * d ^ 2 ∧
      z - y = b ^ 2 * c ^ 2 - a ^ 2 * d ^ 2 ∧
      z = (a ^ 2 + b ^ 2) * (c ^ 2 - d ^ 2) := by
  rcases h with ⟨_, _, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, _, _⟩
  obtain ⟨kz, rfl⟩ := hz4
  have hzy_odd : (4 * kz - y) % 2 = 1 := by omega
  have hpyth₁ : PythagoreanTriple x y r₁ := by
    change x * x + y * y = r₁ * r₁; linear_combination hr₁
  have hpyth₂ : PythagoreanTriple x (4 * kz - y) r₂ := by
    change x * x + (4 * kz - y) * (4 * kz - y) = r₂ * r₂; linear_combination hr₂
  obtain ⟨u, v, huv_gcd, huv_par, hx_uv, hy_uv⟩ :=
    pythagorean_even_odd_params hpyth₁ hxy hy_odd
  obtain ⟨w, t, hwt_gcd, hwt_par, hx_wt, hzy_wt⟩ :=
    pythagorean_even_odd_params hpyth₂ hxzy hzy_odd
  have huv_eq_wt : u * v = w * t := by linarith
  obtain ⟨a, b, c, d, hab, hcd, rfl, rfl, rfl, rfl⟩ :=
    exists_coprime_factorization_of_mul_eq huv_gcd hwt_gcd huv_eq_wt
  have hz_eq : 4 * kz = (a ^ 2 + b ^ 2) * (c ^ 2 - d ^ 2) := by
    calc 4 * kz = y + (4 * kz - y) := by ring
      _ = ((a * c) ^ 2 - (b * d) ^ 2) + ((b * c) ^ 2 - (a * d) ^ 2) :=
            congrArg₂ (· + ·) hy_uv hzy_wt
      _ = (a ^ 2 + b ^ 2) * (c ^ 2 - d ^ 2) := by ring
  have hc_odd : c % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one c with hc0 | hc1
    · exfalso
      obtain ⟨kc, rfl⟩ : ∃ k, c = 2 * k := ⟨c / 2, by omega⟩
      have hac_even : (a * (2 * kc)) % 2 = 0 := by
        have hid : a * (2 * kc) = 2 * (a * kc) := by ring
        omega
      have hbc_even : (b * (2 * kc)) % 2 = 0 := by
        have hid : b * (2 * kc) = 2 * (b * kc) := by ring
        omega
      have hbd_odd : (b * d) % 2 = 1 := by omega
      have had_odd : (a * d) % 2 = 1 := by omega
      obtain ⟨hb_odd, hd_odd⟩ := odd_factors_of_mul_odd hbd_odd
      obtain ⟨ha_odd, _⟩ := odd_factors_of_mul_odd had_odd
      obtain ⟨ka, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
      obtain ⟨kb, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
      obtain ⟨kd, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
      set Q1 : ℤ := 2 * ka ^ 2 + 2 * ka + 2 * kb ^ 2 + 2 * kb + 1
      set Q2 : ℤ := 2 * kc ^ 2 - 2 * kd ^ 2 - 2 * kd
      have hmod4 : ((2 * ka + 1) ^ 2 + (2 * kb + 1) ^ 2) * ((2 * kc) ^ 2 - (2 * kd + 1) ^ 2) =
          4 * (Q1 * Q2 - (ka ^ 2 + ka + kb ^ 2 + kb)) - 2 := by
        dsimp [Q1, Q2]; ring
      omega
    · exact hc1
  have hd_odd : d % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one d with hd0 | hd1
    · exfalso
      obtain ⟨kd, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
      have hbd_even : (b * (2 * kd)) % 2 = 0 := by
        have hid : b * (2 * kd) = 2 * (b * kd) := by ring
        omega
      have had_even : (a * (2 * kd)) % 2 = 0 := by
        have hid : a * (2 * kd) = 2 * (a * kd) := by ring
        omega
      have hac_odd : (a * c) % 2 = 1 := by omega
      have hbc_odd : (b * c) % 2 = 1 := by omega
      obtain ⟨ha_odd, _⟩ := odd_factors_of_mul_odd hac_odd
      obtain ⟨hb_odd, _⟩ := odd_factors_of_mul_odd hbc_odd
      obtain ⟨ka, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
      obtain ⟨kb, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
      obtain ⟨kc, rfl⟩ : ∃ k, c = 2 * k + 1 := ⟨c / 2, by omega⟩
      set Q1 : ℤ := 2 * ka ^ 2 + 2 * ka + 2 * kb ^ 2 + 2 * kb + 1
      set Q2 : ℤ := 2 * kc ^ 2 + 2 * kc - 2 * kd ^ 2
      have hmod4 : ((2 * ka + 1) ^ 2 + (2 * kb + 1) ^ 2) * ((2 * kc + 1) ^ 2 - (2 * kd) ^ 2) =
          4 * (Q1 * Q2 + (ka ^ 2 + ka + kb ^ 2 + kb)) + 2 := by
        dsimp [Q1, Q2]; ring
      omega
    · exact hd1
  have hab_par : a % 2 = 0 ∧ b % 2 = 1 ∨ a % 2 = 1 ∧ b % 2 = 0 := by
    obtain ⟨kc, rfl⟩ : ∃ k, c = 2 * k + 1 := ⟨c / 2, by omega⟩
    obtain ⟨kd, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
    rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1 <;>
      rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1
    · exfalso
      have h2dvd : (2 : ℕ) ∣ Int.gcd a b :=
        Int.dvd_gcd (Int.dvd_of_emod_eq_zero ha0) (Int.dvd_of_emod_eq_zero hb0)
      rw [hab] at h2dvd; omega
    · exact Or.inl ⟨ha0, hb1⟩
    · exact Or.inr ⟨ha1, hb0⟩
    · exfalso
      obtain ⟨ka, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
      obtain ⟨kb, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
      have h1 : ((2 * ka + 1) * (2 * kc + 1)) % 2 = 1 := by
        have hid : (2 * ka + 1) * (2 * kc + 1) = 2 * (2 * ka * kc + ka + kc) + 1 := by ring
        omega
      have h2 : ((2 * kb + 1) * (2 * kd + 1)) % 2 = 1 := by
        have hid : (2 * kb + 1) * (2 * kd + 1) = 2 * (2 * kb * kd + kb + kd) + 1 := by ring
        omega
      omega
  refine ⟨a, b, c, d, hab, hcd, hab_par, hc_odd, hd_odd, ?_, ?_, ?_, hz_eq⟩
  · calc x = 2 * (a * c) * (b * d) := hx_uv
      _ = 2 * a * b * c * d := by ring
  · calc y = (a * c) ^ 2 - (b * d) ^ 2 := hy_uv
      _ = a ^ 2 * c ^ 2 - b ^ 2 * d ^ 2 := by ring
  · calc 4 * kz - y = (b * c) ^ 2 - (a * d) ^ 2 := hzy_wt
      _ = b ^ 2 * c ^ 2 - a ^ 2 * d ^ 2 := by ring

end Papers.arxiv_2105_05250
