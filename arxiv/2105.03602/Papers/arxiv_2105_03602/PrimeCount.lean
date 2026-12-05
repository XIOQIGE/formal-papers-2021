module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bohra, A. Satyanarayana Reddy,
   "Permanents of $3\times3$ Invertible Matrices Modulo $n$", arXiv:2105.03602 (v1),
   https://arxiv.org/abs/2105.03602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03602.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Enumeration of `g(p, 0)` for Odd Primes

This module formalizes Section 4 (`sec:g(p,0)`), Subsection 4.1 (`Role of Quadratic Residues`),
and Theorem 4 (`thm:th4`) of Bohra and Reddy (`arXiv:2105.03602v1`), partitioning $G_3(p, 0)$ for
an odd prime $p$ into seven row-1 / row-2 zero-pattern strata and analyzing the cross-ratio
condition (`eq:theta`) governed by the Legendre symbol $\left(\frac{p-3}{p}\right)$.

## Main declarations
- `Papers.arxiv_2105_03602.rowNzCount`: count of nonzero entries in a row of a $3 \times 3$
  matrix.
- `Papers.arxiv_2105_03602.row1_one_nz`, `row1_two_row2_one_nz`, `row1_two_row2_two_nz`,
  `row1_two_row2_three_nz`, `row1_three_row2_one_nz`, `row1_three_row2_two_nz`,
  `row1_three_row2_three_nz`: the seven row-1 / row-2 zero-pattern strata of `permSet p 0`.
- `Papers.arxiv_2105_03602.card_row1_one_nz`, `card_row1_two_row2_one_nz`,
  `card_row1_two_row2_two_nz`, `card_row1_two_row2_three_nz`, `card_row1_three_row2_one_nz`,
  `card_row1_three_row2_two_nz`, `card_row1_three_row2_three_nz`: exact cardinalities of the
  seven strata.
- `Papers.arxiv_2105_03602.permCount_eq_sum_strata`: decomposition of `permCount p 0` as the sum
  of the seven stratum cardinalities.
- `Papers.arxiv_2105_03602.crossRatioProp_iff`, `card_crossRatio_solutions`: algebraic
  characterization and solution count of the cross-ratio equations (`eq:theta`).
- `Papers.arxiv_2105_03602.permCount_odd_prime_zero`: **Theorem 4** (`thm:th4`), evaluating
  $g(p, 0)$ for every odd prime $p$.

## Source correspondence
- `arXiv:2105.03602v1`, Section 4 (`sec:g(p,0)`), table of seven row-1 / row-2 zero-pattern
  strata and case-by-case derivations.
- `arXiv:2105.03602v1`, Subsection 4.1 (`Role of Quadratic Residues`), `eq:theta`, cross-ratio
  cubic reduction, and Euler's criterion for $(p - 3) \pmod{p}$.
- `arXiv:2105.03602v1`, Section 1 & Section 4, Theorem 4 (`thm:th4`).

## Formalization Notes
- In `arXiv:2105.03602v1`, Section 4 table (row "Only one entry in 1st row is zero", subcondition
  "Only one entry in 2nd row is zero"), the table prints $6p(p-1)^5 + 3p(p-1)^4$, which is a
  typographical error for the true stratum cardinality $9p(p-1)^5 + 3p(p-1)^4 = 3(p^2(p-1)^4 +
  2p(p-1)^5)$ (confirmed by the paper's own sum $3p^2(p-1)^4(p+1)$ of the three row-1-one-zero
  subcases in the display immediately following the list).
-/

public section

namespace Papers.arxiv_2105_03602

open Matrix

private abbrev GL3 (p : ℕ) := Matrix.GeneralLinearGroup (Fin 3) (ZMod p)
private abbrev Mat3 (p : ℕ) := Matrix (Fin 3) (Fin 3) (ZMod p)

private theorem two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out; intro h2
  exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2)).symm

private theorem three_le_of_odd_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : 3 ≤ p := by
  have hp : p.Prime := Fact.out; have := hp.two_le; omega

private theorem two_mul_sq_ne_zero {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    {x y z : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    2 * x * y * z ^ 2 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hx) hy) (pow_ne_zero 2 hz)

private noncomputable def nzZMod (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := by
  classical
  exact Finset.univ.erase 0

private theorem mem_nzZMod {p : ℕ} [Fact p.Prime] {x : ZMod p} : x ∈ nzZMod p ↔ x ≠ 0 := by
  unfold nzZMod; simp

private theorem card_nzZMod (p : ℕ) [Fact p.Prime] : (nzZMod p).card = p - 1 := by
  unfold nzZMod; simp [ZMod.card]

private theorem gl3_det_ne_zero {p : ℕ} [Fact p.Prime] (M : GL3 p) :
    Matrix.det (M : Mat3 p) ≠ 0 := by
  simpa using (Matrix.GeneralLinearGroup.det M).ne_zero

private theorem det_mat3 {R : Type*} [CommRing R] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    Matrix.det (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]) =
      a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
        a02 * (a10 * a21 - a11 * a20) := by
  simp [Matrix.det_fin_three]; ring

private theorem perm_mat3 {R : Type*} [CommRing R] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    Matrix.permanent (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]) =
      a00 * (a11 * a22 + a12 * a21) + a01 * (a10 * a22 + a12 * a20) +
        a02 * (a10 * a21 + a11 * a20) := by
  simp [perm_fin_three]; ring

private theorem solve2x2 {p : ℕ} [Fact p.Prime] {u₁ v₁ u₂ v₂ r₁ r₂ : ZMod p}
    (hΔ : u₁ * v₂ - u₂ * v₁ ≠ 0) (s t : ZMod p) :
    (u₁ * s + v₁ * t = r₁ ∧ u₂ * s + v₂ * t = r₂) ↔
      s = (r₁ * v₂ - r₂ * v₁) * (u₁ * v₂ - u₂ * v₁)⁻¹ ∧
        t = (u₁ * r₂ - u₂ * r₁) * (u₁ * v₂ - u₂ * v₁)⁻¹ := by
  set Δ := u₁ * v₂ - u₂ * v₁
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨mul_right_cancel₀ hΔ ?_, mul_right_cancel₀ hΔ ?_⟩
    · rw [inv_mul_cancel_right₀ hΔ]
      calc s * Δ = (u₁ * s + v₁ * t) * v₂ - (u₂ * s + v₂ * t) * v₁ := by dsimp [Δ]; ring
        _ = r₁ * v₂ - r₂ * v₁ := by rw [h1, h2]
    · rw [inv_mul_cancel_right₀ hΔ]
      calc t * Δ = u₁ * (u₂ * s + v₂ * t) - u₂ * (u₁ * s + v₁ * t) := by dsimp [Δ]; ring
        _ = u₁ * r₂ - u₂ * r₁ := by rw [h1, h2]
  · rintro ⟨rfl, rfl⟩
    refine ⟨mul_right_cancel₀ hΔ ?_, mul_right_cancel₀ hΔ ?_⟩
    · calc (u₁ * ((r₁ * v₂ - r₂ * v₁) * Δ⁻¹) + v₁ * ((u₁ * r₂ - u₂ * r₁) * Δ⁻¹)) * Δ
          = (u₁ * (r₁ * v₂ - r₂ * v₁) + v₁ * (u₁ * r₂ - u₂ * r₁)) * (Δ⁻¹ * Δ) := by ring
        _ = r₁ * Δ := by rw [inv_mul_cancel₀ hΔ]; dsimp [Δ]; ring
    · calc (u₂ * ((r₁ * v₂ - r₂ * v₁) * Δ⁻¹) + v₂ * ((u₁ * r₂ - u₂ * r₁) * Δ⁻¹)) * Δ
          = (u₂ * (r₁ * v₂ - r₂ * v₁) + v₂ * (u₁ * r₂ - u₂ * r₁)) * (Δ⁻¹ * Δ) := by ring
        _ = r₂ * Δ := by rw [inv_mul_cancel₀ hΔ]; dsimp [Δ]; ring

private theorem card_bij_of_retract {α β : Type*}
    (s : Finset α) (t : Finset β) (proj : α → β) (build : β → α)
    (hs : ∀ a ∈ s, proj a ∈ t) (hl : ∀ a ∈ s, build (proj a) = a)
    (hr : ∀ b ∈ t, build b ∈ s ∧ proj (build b) = b) : s.card = t.card :=
  Finset.card_bij (fun a _ ↦ proj a) hs
    (fun a₁ h₁ a₂ h₂ h ↦ by rw [← hl a₁ h₁, ← hl a₂ h₂, h])
    (fun b hb ↦ ⟨build b, (hr b hb).1, (hr b hb).2⟩)

/-- Number of nonzero entries in row `i` of a $3 \times 3$ matrix `A`. -/
def rowNzCount {R : Type*} [Zero R] [DecidableEq R] (A : Matrix (Fin 3) (Fin 3) R)
    (i : Fin 3) : ℕ :=
  (Finset.univ.filter fun j : Fin 3 ↦ A i j ≠ 0).card

private theorem rowNzCount_eq_one_iff {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin 3) (Fin 3) R) (i : Fin 3) :
    rowNzCount A i = 1 ↔ (A i 0 ≠ 0 ∧ A i 1 = 0 ∧ A i 2 = 0) ∨
      (A i 0 = 0 ∧ A i 1 ≠ 0 ∧ A i 2 = 0) ∨ (A i 0 = 0 ∧ A i 1 = 0 ∧ A i 2 ≠ 0) := by
  unfold rowNzCount; rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  by_cases h0 : A i 0 = 0 <;> by_cases h1 : A i 1 = 0 <;> by_cases h2 : A i 2 = 0 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1, h2]

private theorem rowNzCount_eq_two_iff {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin 3) (Fin 3) R) (i : Fin 3) :
    rowNzCount A i = 2 ↔ (A i 0 = 0 ∧ A i 1 ≠ 0 ∧ A i 2 ≠ 0) ∨
      (A i 0 ≠ 0 ∧ A i 1 = 0 ∧ A i 2 ≠ 0) ∨ (A i 0 ≠ 0 ∧ A i 1 ≠ 0 ∧ A i 2 = 0) := by
  unfold rowNzCount; rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  by_cases h0 : A i 0 = 0 <;> by_cases h1 : A i 1 = 0 <;> by_cases h2 : A i 2 = 0 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1, h2]

private theorem rowNzCount_eq_three_iff {R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix (Fin 3) (Fin 3) R) (i : Fin 3) :
    rowNzCount A i = 3 ↔ A i 0 ≠ 0 ∧ A i 1 ≠ 0 ∧ A i 2 ≠ 0 := by
  unfold rowNzCount; rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  by_cases h0 : A i 0 = 0 <;> by_cases h1 : A i 1 = 0 <;> by_cases h2 : A i 2 = 0 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1, h2]

private theorem rowNzCount_bounds_of_gl {p : ℕ} [Fact p.Prime] (M : GL3 p) (i : Fin 3) :
    1 ≤ rowNzCount (M : Mat3 p) i ∧ rowNzCount (M : Mat3 p) i ≤ 3 := by
  refine ⟨?_, (Finset.card_le_univ _).trans (by simp)⟩
  by_contra hlt; push Not at hlt
  have h0 : rowNzCount (M : Mat3 p) i = 0 := by omega
  unfold rowNzCount at h0; rw [Finset.card_eq_zero] at h0
  have hrow : ∀ j : Fin 3, (M : Mat3 p) i j = 0 := fun j ↦ by
    by_contra hj
    have hmem : j ∈ Finset.univ.filter fun k : Fin 3 ↦ (M : Mat3 p) i k ≠ 0 := by simp [hj]
    rw [h0] at hmem; exact Finset.notMem_empty j hmem
  apply gl3_det_ne_zero M; rw [Matrix.det_fin_three]
  fin_cases i <;>
    (have r0 := hrow 0; have r1 := hrow 1; have r2 := hrow 2; dsimp at r0 r1 r2;
     rw [r0, r1, r2]; ring)

private theorem perm3_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 * Equiv.swap 1 2 := by
  revert σ; decide

private theorem det_submatrix_col_perm {R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) (σ : Equiv.Perm (Fin 3)) :
    Matrix.det (A.submatrix id σ) = A.det ∨ Matrix.det (A.submatrix id σ) = -A.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]; simp only [Matrix.submatrix_apply, id_eq]
  have hs01 : Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 ∧
      Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hs02 : Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ Equiv.swap (0 : Fin 3) 2 1 = 1 ∧
      Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have hs12 : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
      Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · left; simp
  · right; simp [hs01]; ring
  · right; simp [hs02]; ring
  · right; simp [hs12]; ring
  · left; simp [hs01, hs12]; ring
  · left; simp [hs02, hs12]; ring

private noncomputable def permCols {p : ℕ} [Fact p.Prime] (σ : Equiv.Perm (Fin 3)) :
    GL3 p ≃ GL3 p where
  toFun M := Matrix.GeneralLinearGroup.mkOfDetNeZero ((M : Mat3 p).submatrix id σ) (by
    rcases det_submatrix_col_perm (M : Mat3 p) σ with h | h <;> simp [h, gl3_det_ne_zero M])
  invFun M := Matrix.GeneralLinearGroup.mkOfDetNeZero ((M : Mat3 p).submatrix id σ.symm) (by
    rcases det_submatrix_col_perm (M : Mat3 p) σ.symm with h | h <;> simp [h, gl3_det_ne_zero M])
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp

private theorem permCols_apply {p : ℕ} [Fact p.Prime] (σ : Equiv.Perm (Fin 3))
    (M : GL3 p) (i j : Fin 3) :
    ((permCols σ M : GL3 p) : Mat3 p) i j = (M : Mat3 p) i (σ j) := rfl

private theorem perm_permCols {p : ℕ} [Fact p.Prime] (σ : Equiv.Perm (Fin 3)) (M : GL3 p) :
    Matrix.permanent ((permCols σ M : GL3 p) : Mat3 p) = Matrix.permanent (M : Mat3 p) := by
  rw [perm_fin_three, perm_fin_three]; simp only [permCols_apply]
  have hs01 : Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 ∧
      Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hs02 : Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ Equiv.swap (0 : Fin 3) 2 1 = 1 ∧
      Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have hs12 : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
      Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  rcases perm3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp [hs01]; ring
  · simp [hs02]; ring
  · simp [hs12]; ring
  · simp [hs01, hs12]; ring
  · simp [hs02, hs12]; ring

private theorem mem_permCols_permSet {p : ℕ} [Fact p.Prime] (σ : Equiv.Perm (Fin 3)) (M : GL3 p) :
    permCols σ M ∈ permSet p 0 ↔ M ∈ permSet p 0 := by
  simp only [mem_permSet_iff, perm_permCols]

private theorem rowNzCount_permCols {p : ℕ} [Fact p.Prime] (σ : Equiv.Perm (Fin 3))
    (M : GL3 p) (i : Fin 3) :
    rowNzCount ((permCols σ M : GL3 p) : Mat3 p) i = rowNzCount (M : Mat3 p) i := by
  unfold rowNzCount
  refine Finset.card_bij (fun j _ ↦ σ j)
    (fun _ hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [permCols_apply] using (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun k hk ↦ ⟨σ.symm k, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [permCols_apply] using (Finset.mem_filter.mp hk).2⟩,
      σ.apply_symm_apply k⟩)

private noncomputable def mkGL3 {p : ℕ} [Fact p.Prime]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ZMod p)
    (hdet : Matrix.det (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]) ≠ 0) :
    GL3 p :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]) hdet

private theorem mkGL3_val {p : ℕ} [Fact p.Prime] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ZMod p)
    (hdet : Matrix.det (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]) ≠ 0) :
    ((mkGL3 a00 a01 a02 a10 a11 a12 a20 a21 a22 hdet : GL3 p) : Mat3 p) =
      Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] := rfl

private theorem perm_mkGL3 {p : ℕ} [Fact p.Prime] (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ZMod p)
    (hdet : Matrix.det (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]) ≠ 0) :
    Matrix.permanent ((mkGL3 a00 a01 a02 a10 a11 a12 a20 a21 a22 hdet : GL3 p) : Mat3 p) =
      a00 * (a11 * a22 + a12 * a21) + a01 * (a10 * a22 + a12 * a20) +
        a02 * (a10 * a21 + a11 * a20) := by
  rw [mkGL3_val, perm_mat3]

/-- Stratum 1 of Section 4: matrices in $G_3(p, 0)$ whose first row has 1 nonzero entry. -/
noncomputable def row1_one_nz (p : ℕ) [Fact p.Prime] :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) := by
  classical
  exact (permSet p 0).filter fun M ↦ rowNzCount (M : Mat3 p) 0 = 1

/-- Stratum 2 of Section 4: matrices in $G_3(p, 0)$ whose first row has 2 nonzero entries and
second row has 1 nonzero entry. -/
noncomputable def row1_two_row2_one_nz (p : ℕ) [Fact p.Prime] :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) := by
  classical
  exact (permSet p 0).filter fun M ↦ rowNzCount (M : Mat3 p) 0 = 2 ∧ rowNzCount (M : Mat3 p) 1 = 1

/-- Stratum 3 of Section 4: matrices in $G_3(p, 0)$ whose first row has 2 nonzero entries and
second row has 2 nonzero entries. -/
noncomputable def row1_two_row2_two_nz (p : ℕ) [Fact p.Prime] :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) := by
  classical
  exact (permSet p 0).filter fun M ↦ rowNzCount (M : Mat3 p) 0 = 2 ∧ rowNzCount (M : Mat3 p) 1 = 2

/-- Stratum 4 of Section 4: matrices in $G_3(p, 0)$ whose first row has 2 nonzero entries and
second row has 3 nonzero entries. -/
noncomputable def row1_two_row2_three_nz (p : ℕ) [Fact p.Prime] :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) := by
  classical
  exact (permSet p 0).filter fun M ↦ rowNzCount (M : Mat3 p) 0 = 2 ∧ rowNzCount (M : Mat3 p) 1 = 3

/-- Stratum 5 of Section 4: matrices in $G_3(p, 0)$ whose first row has 3 nonzero entries and
second row has 1 nonzero entry. -/
noncomputable def row1_three_row2_one_nz (p : ℕ) [Fact p.Prime] :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) := by
  classical
  exact (permSet p 0).filter fun M ↦ rowNzCount (M : Mat3 p) 0 = 3 ∧ rowNzCount (M : Mat3 p) 1 = 1

/-- Stratum 6 of Section 4: matrices in $G_3(p, 0)$ whose first row has 3 nonzero entries and
second row has 2 nonzero entries. -/
noncomputable def row1_three_row2_two_nz (p : ℕ) [Fact p.Prime] :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) := by
  classical
  exact (permSet p 0).filter fun M ↦ rowNzCount (M : Mat3 p) 0 = 3 ∧ rowNzCount (M : Mat3 p) 1 = 2

/-- Stratum 7 of Section 4: matrices in $G_3(p, 0)$ whose first and second rows both have 3
nonzero entries. -/
noncomputable def row1_three_row2_three_nz (p : ℕ) [Fact p.Prime] :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) := by
  classical
  exact (permSet p 0).filter fun M ↦ rowNzCount (M : Mat3 p) 0 = 3 ∧ rowNzCount (M : Mat3 p) 1 = 3

/-- Decomposition of $g(p, 0)$ into the seven row-1 / row-2 zero-pattern strata. -/
theorem permCount_eq_sum_strata (p : ℕ) [Fact p.Prime] :
    permCount p 0 = (row1_one_nz p).card + (row1_two_row2_one_nz p).card +
      (row1_two_row2_two_nz p).card + (row1_two_row2_three_nz p).card +
      (row1_three_row2_one_nz p).card + (row1_three_row2_two_nz p).card +
      (row1_three_row2_three_nz p).card := by
  rw [permCount_def, Finset.card_eq_sum_ones, row1_one_nz, row1_two_row2_one_nz,
    row1_two_row2_two_nz, row1_two_row2_three_nz, row1_three_row2_one_nz,
    row1_three_row2_two_nz, row1_three_row2_three_nz,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, Finset.card_filter, Finset.card_filter]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  obtain ⟨h0l, h0u⟩ := rowNzCount_bounds_of_gl M 0
  obtain ⟨h1l, h1u⟩ := rowNzCount_bounds_of_gl M 1
  generalize rowNzCount (M : Mat3 p) 0 = c0 at h0l h0u ⊢
  generalize rowNzCount (M : Mat3 p) 1 = c1 at h1l h1u ⊢
  interval_cases c0 <;> interval_cases c1 <;> simp

private theorem card_split_three_of_col_swap {p : ℕ} [Fact p.Prime] (S : Finset (GL3 p))
    (P0 P1 P2 : GL3 p → Prop) [DecidablePred P0]
    (σ₁ σ₂ : Equiv.Perm (Fin 3)) (hσ₁ : σ₁ * σ₁ = 1) (hσ₂ : σ₂ * σ₂ = 1)
    (hS_inv : ∀ σ : Equiv.Perm (Fin 3), ∀ M, permCols σ M ∈ S ↔ M ∈ S)
    (hpart : ∀ M ∈ S, (P0 M ∧ ¬ P1 M ∧ ¬ P2 M) ∨
      (¬ P0 M ∧ P1 M ∧ ¬ P2 M) ∨ (¬ P0 M ∧ ¬ P1 M ∧ P2 M))
    (h01 : ∀ M, P0 M ↔ P1 (permCols σ₁ M)) (h02 : ∀ M, P0 M ↔ P2 (permCols σ₂ M)) :
    S.card = 3 * (S.filter P0).card := by
  classical
  have hU : S = S.filter P0 ∪ (S.filter P1 ∪ S.filter P2) := by
    ext M; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hM ↦ by rcases hpart M hM with _ | _ | _ <;> tauto,
      by rintro (⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hM, _⟩) <;> exact hM⟩
  have hd : Disjoint (S.filter P0) (S.filter P1 ∪ S.filter P2) ∧
      Disjoint (S.filter P1) (S.filter P2) := by
    refine ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩ <;>
      (rw [Finset.disjoint_filter]; intro M hM _ _; rcases hpart M hM with _ | _ | _ <;> tauto)
  have hswap : ∀ (σ : Equiv.Perm (Fin 3)) (hσ : σ * σ = 1) (Pj : GL3 p → Prop) [DecidablePred Pj],
      (∀ M, P0 M ↔ Pj (permCols σ M)) → (S.filter P0).card = (S.filter Pj).card := by
    intro σ hσ Pj _ h0j
    have hinvol : ∀ N : GL3 p, permCols σ (permCols σ N) = N := fun N ↦ by
      ext a b; simp only [permCols_apply]
      simpa [Equiv.Perm.mul_apply] using
        congrArg ((N : Mat3 p) a) (congrFun (congrArg DFunLike.coe hσ) b)
    refine Finset.card_bij (fun M _ ↦ permCols σ M)
      (fun M hM ↦ by rw [Finset.mem_filter] at hM ⊢; exact ⟨(hS_inv _ M).mpr hM.1, (h0j M).mp hM.2⟩)
      (fun _ _ _ _ h ↦ (permCols σ).injective h)
      (fun N hN ↦ by
        rw [Finset.mem_filter] at hN
        exact ⟨permCols σ N, Finset.mem_filter.mpr ⟨(hS_inv _ N).mpr hN.1,
          (h0j _).mpr ((hinvol N).symm ▸ hN.2)⟩, hinvol N⟩)
  conv_lhs => rw [hU]
  rw [Finset.card_union_of_disjoint hd.1, Finset.card_union_of_disjoint hd.2,
    ← hswap σ₁ hσ₁ P1 h01, ← hswap σ₂ hσ₂ P2 h02]; ring

private theorem card_split_row_one_nz {p : ℕ} [Fact p.Prime] (S : Finset (GL3 p)) (r : Fin 3)
    (hS_inv : ∀ σ : Equiv.Perm (Fin 3), ∀ M, permCols σ M ∈ S ↔ M ∈ S)
    (hrow : ∀ M ∈ S, rowNzCount (M : Mat3 p) r = 1) :
    S.card = 3 * (S.filter fun M : GL3 p ↦
      (M : Mat3 p) r 0 ≠ 0 ∧ (M : Mat3 p) r 1 = 0 ∧ (M : Mat3 p) r 2 = 0).card := by
  classical
  have hs01 : Equiv.swap (0 : Fin 3) 1 0 = 1 ∧ Equiv.swap (0 : Fin 3) 1 1 = 0 ∧
      Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hs02 : Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ Equiv.swap (0 : Fin 3) 2 1 = 1 ∧
      Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  refine card_split_three_of_col_swap S
    (fun M ↦ (M : Mat3 p) r 0 ≠ 0 ∧ (M : Mat3 p) r 1 = 0 ∧ (M : Mat3 p) r 2 = 0)
    (fun M ↦ (M : Mat3 p) r 0 = 0 ∧ (M : Mat3 p) r 1 ≠ 0 ∧ (M : Mat3 p) r 2 = 0)
    (fun M ↦ (M : Mat3 p) r 0 = 0 ∧ (M : Mat3 p) r 1 = 0 ∧ (M : Mat3 p) r 2 ≠ 0)
    (Equiv.swap 0 1) (Equiv.swap 0 2) (by decide) (by decide) hS_inv
    (fun M hM ↦ by rcases (rowNzCount_eq_one_iff _ r).mp (hrow M hM) with h | h | h <;> tauto)
    (fun M ↦ by simp only [permCols_apply, hs01]; tauto)
    (fun M ↦ by simp only [permCols_apply, hs02]; tauto)

private theorem card_split_row_two_nz {p : ℕ} [Fact p.Prime] (S : Finset (GL3 p)) (r : Fin 3)
    (hS_inv : ∀ σ : Equiv.Perm (Fin 3), ∀ M, permCols σ M ∈ S ↔ M ∈ S)
    (hrow : ∀ M ∈ S, rowNzCount (M : Mat3 p) r = 2) :
    S.card = 3 * (S.filter fun M : GL3 p ↦
      (M : Mat3 p) r 0 ≠ 0 ∧ (M : Mat3 p) r 1 ≠ 0 ∧ (M : Mat3 p) r 2 = 0).card := by
  classical
  have hs02 : Equiv.swap (0 : Fin 3) 2 0 = 2 ∧ Equiv.swap (0 : Fin 3) 2 1 = 1 ∧
      Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have hs12 : Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
      Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  refine card_split_three_of_col_swap S
    (fun M ↦ (M : Mat3 p) r 0 ≠ 0 ∧ (M : Mat3 p) r 1 ≠ 0 ∧ (M : Mat3 p) r 2 = 0)
    (fun M ↦ (M : Mat3 p) r 0 = 0 ∧ (M : Mat3 p) r 1 ≠ 0 ∧ (M : Mat3 p) r 2 ≠ 0)
    (fun M ↦ (M : Mat3 p) r 0 ≠ 0 ∧ (M : Mat3 p) r 1 = 0 ∧ (M : Mat3 p) r 2 ≠ 0)
    (Equiv.swap 0 2) (Equiv.swap 1 2) (by decide) (by decide) hS_inv
    (fun M hM ↦ by rcases (rowNzCount_eq_two_iff _ r).mp (hrow M hM) with h | h | h <;> tauto)
    (fun M ↦ by simp only [permCols_apply, hs02]; tauto)
    (fun M ↦ by simp only [permCols_apply, hs12]; tauto)

private theorem card_linear_pair_solutions {p : ℕ} [Fact p.Prime] (u₁ v₁ w₁ u₂ v₂ w₂ : ZMod p)
    (hΔ : u₁ * v₂ - u₂ * v₁ ≠ 0) :
    ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter fun xyz ↦
      u₁ * xyz.1 + v₁ * xyz.2.1 + w₁ * xyz.2.2 = 0 ∧
        u₂ * xyz.1 + v₂ * xyz.2.1 + w₂ * xyz.2.2 ≠ 0).card = p * (p - 1) := by
  classical
  let T := (Finset.univ : Finset (ZMod p)) ×ˢ nzZMod p
  have hT : T.card = p * (p - 1) := by
    simp only [T, Finset.card_product, Finset.card_univ, ZMod.card, card_nzZMod]
  rw [← hT]
  refine card_bij_of_retract _ T
    (fun xyz ↦ (xyz.2.2, u₂ * xyz.1 + v₂ * xyz.2.1 + w₂ * xyz.2.2))
    (fun zd ↦
      (((-(w₁ * zd.1)) * v₂ - (zd.2 - w₂ * zd.1) * v₁) * (u₁ * v₂ - u₂ * v₁)⁻¹,
       (u₁ * (zd.2 - w₂ * zd.1) - u₂ * (-(w₁ * zd.1))) * (u₁ * v₂ - u₂ * v₁)⁻¹, zd.1))
    (fun xyz h ↦ by
      rw [Finset.mem_filter] at h
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_nzZMod.mpr h.2.2⟩)
    (fun xyz h ↦ by
      rw [Finset.mem_filter] at h
      set d := u₂ * xyz.1 + v₂ * xyz.2.1 + w₂ * xyz.2.2
      have hx : ((-(w₁ * xyz.2.2)) * v₂ - (d - w₂ * xyz.2.2) * v₁) *
          (u₁ * v₂ - u₂ * v₁)⁻¹ = xyz.1 := by
        apply mul_right_cancel₀ hΔ
        rw [inv_mul_cancel_right₀ hΔ]
        dsimp only [d]; linear_combination -v₂ * h.2.1
      have hy : (u₁ * (d - w₂ * xyz.2.2) - u₂ * (-(w₁ * xyz.2.2))) *
          (u₁ * v₂ - u₂ * v₁)⁻¹ = xyz.2.1 := by
        apply mul_right_cancel₀ hΔ
        rw [inv_mul_cancel_right₀ hΔ]
        dsimp only [d]; linear_combination u₂ * h.2.1
      exact Prod.ext hx (Prod.ext hy rfl))
    (fun zd hzd ↦ by
      let s := ((-(w₁ * zd.1)) * v₂ - (zd.2 - w₂ * zd.1) * v₁) * (u₁ * v₂ - u₂ * v₁)⁻¹
      let t := (u₁ * (zd.2 - w₂ * zd.1) - u₂ * (-(w₁ * zd.1))) * (u₁ * v₂ - u₂ * v₁)⁻¹
      obtain ⟨hx, hy⟩ := (solve2x2 hΔ s t).mpr ⟨rfl, rfl⟩
      have hd_eq : u₂ * s + v₂ * t + w₂ * zd.1 = zd.2 := by linear_combination hy
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linear_combination hx, ?_⟩,
        Prod.ext rfl hd_eq⟩
      rw [hd_eq]; exact mem_nzZMod.mp (Finset.mem_product.mp hzd).2)

private noncomputable def fibRow3 (p : ℕ) [Fact p.Prime]
    (t : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p × ZMod p) :
    Finset (ZMod p × ZMod p × ZMod p) := by
  classical
  exact Finset.univ.filter fun xyz ↦
    t.1 * (t.2.2.2.2.1 * xyz.2.2 + t.2.2.2.2.2 * xyz.2.1) +
      t.2.1 * (t.2.2.2.1 * xyz.2.2 + t.2.2.2.2.2 * xyz.1) +
      t.2.2.1 * (t.2.2.2.1 * xyz.2.1 + t.2.2.2.2.1 * xyz.1) = 0 ∧
    t.1 * (t.2.2.2.2.1 * xyz.2.2 - t.2.2.2.2.2 * xyz.2.1) -
      t.2.1 * (t.2.2.2.1 * xyz.2.2 - t.2.2.2.2.2 * xyz.1) +
      t.2.2.1 * (t.2.2.2.1 * xyz.2.1 - t.2.2.2.2.1 * xyz.1) ≠ 0

private theorem card_row3_fiber_of_minor_ne_zero {p : ℕ} [Fact p.Prime]
    (a00 a01 a02 a10 a11 a12 : ZMod p)
    (hminor :
      let p31 := a01 * a12 + a02 * a11; let p32 := a00 * a12 + a02 * a10
      let p33 := a00 * a11 + a01 * a10; let d31 := a01 * a12 - a02 * a11
      let d32 := a00 * a12 - a02 * a10; let d33 := a00 * a11 - a01 * a10
      p31 * (-d32) - p32 * d31 ≠ 0 ∨ p31 * d33 - p33 * d31 ≠ 0 ∨
        p32 * d33 - (-d32) * p33 ≠ 0) :
    (fibRow3 p (a00, a01, a02, a10, a11, a12)).card = p * (p - 1) := by
  classical
  set p31 := a01 * a12 + a02 * a11; set p32 := a00 * a12 + a02 * a10
  set p33 := a00 * a11 + a01 * a10; set d31 := a01 * a12 - a02 * a11
  set d32 := a00 * a12 - a02 * a10; set d33 := a00 * a11 - a01 * a10
  have hlin : ∀ x y z : ZMod p,
      (a00 * (a11 * z + a12 * y) + a01 * (a10 * z + a12 * x) +
        a02 * (a10 * y + a11 * x) = p31 * x + p32 * y + p33 * z) ∧
      (a00 * (a11 * z - a12 * y) - a01 * (a10 * z - a12 * x) +
        a02 * (a10 * y - a11 * x) = d31 * x + (-d32) * y + d33 * z) := fun x y z ↦
    ⟨by dsimp [p31, p32, p33]; ring, by dsimp [d31, d32, d33]; ring⟩
  rcases hminor with hm12 | hm13 | hm23
  · rw [← card_linear_pair_solutions p31 p32 p33 d31 (-d32) d33 (by simpa [mul_comm] using hm12)]
    congr 1; ext ⟨x, y, z⟩; simp only [fibRow3, Finset.mem_filter, Finset.mem_univ, true_and, hlin]
  · rw [← card_linear_pair_solutions p31 p33 p32 d31 d33 (-d32) (by simpa [mul_comm] using hm13)]
    refine card_bij_of_retract _ _ (fun xyz ↦ (xyz.1, xyz.2.2, xyz.2.1))
      (fun xzy ↦ (xzy.1, xzy.2.2, xzy.2.1))
      (fun ⟨x, y, z⟩ h ↦ by
        simp only [fibRow3, Finset.mem_filter, Finset.mem_univ, true_and, hlin] at h ⊢
        exact ⟨by linear_combination h.1, fun h0 ↦ h.2 (by linear_combination h0)⟩)
      (fun _ _ ↦ rfl)
      (fun ⟨x, z, y⟩ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact ⟨by
          simp only [fibRow3, Finset.mem_filter, Finset.mem_univ, true_and, hlin]
          exact ⟨by linear_combination h.1, fun h0 ↦ h.2 (by linear_combination h0)⟩, rfl⟩)
  · rw [← card_linear_pair_solutions p32 p33 p31 (-d32) d33 d31 hm23]
    refine card_bij_of_retract _ _ (fun xyz ↦ (xyz.2.1, xyz.2.2, xyz.1))
      (fun yzx ↦ (yzx.2.2, yzx.1, yzx.2.1))
      (fun ⟨x, y, z⟩ h ↦ by
        simp only [fibRow3, Finset.mem_filter, Finset.mem_univ, true_and, hlin] at h ⊢
        exact ⟨by linear_combination h.1, fun h0 ↦ h.2 (by linear_combination h0)⟩)
      (fun _ _ ↦ rfl)
      (fun ⟨y, z, x⟩ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact ⟨by
          simp only [fibRow3, Finset.mem_filter, Finset.mem_univ, true_and, hlin]
          exact ⟨by linear_combination h.1, fun h0 ↦ h.2 (by linear_combination h0)⟩, rfl⟩)

private theorem card_gl3_by_row12_fibers {p : ℕ} [Fact p.Prime] (S : Finset (GL3 p))
    (R12 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → Prop)
    (hS : ∀ M, M ∈ S ↔ M ∈ permSet p 0 ∧
      R12 (M.1 0 0) (M.1 0 1) (M.1 0 2) (M.1 1 0) (M.1 1 1) (M.1 1 2))
    (U12 : Finset (ZMod p × ZMod p × ZMod p × ZMod p × ZMod p × ZMod p))
    (hU12 : ∀ t, t ∈ U12 ↔ R12 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) :
    S.card = ∑ t ∈ U12, (fibRow3 p t).card := by
  classical
  have hmap : ∀ M ∈ S, ⟨(M.1 0 0, M.1 0 1, M.1 0 2, M.1 1 0, M.1 1 1, M.1 1 2),
      (M.1 2 0, M.1 2 1, M.1 2 2)⟩ ∈ U12.sigma (fibRow3 p) := by
    intro M hM; obtain ⟨hperm, hR⟩ := (hS M).mp hM
    rw [mem_permSet_iff, perm_fin_three] at hperm
    have hdet := gl3_det_ne_zero M; rw [Matrix.det_fin_three] at hdet
    rw [Finset.mem_sigma, fibRow3, Finset.mem_filter]
    exact ⟨(hU12 _).mpr hR, Finset.mem_univ _,
      by linear_combination hperm, fun h0 ↦ hdet (by linear_combination h0)⟩
  rw [← Finset.card_sigma]
  refine card_bij_of_retract S (U12.sigma (fibRow3 p))
    (fun M ↦ ⟨(M.1 0 0, M.1 0 1, M.1 0 2, M.1 1 0, M.1 1 1, M.1 1 2), (M.1 2 0, M.1 2 1, M.1 2 2)⟩)
    (fun s ↦ if hs : s ∈ U12.sigma (fibRow3 p) then
      mkGL3 s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2.1 s.1.2.2.2.2.1 s.1.2.2.2.2.2 s.2.1 s.2.2.1 s.2.2.2
        (by rw [det_mat3]; have h := (Finset.mem_sigma.mp hs).2
            rw [fibRow3, Finset.mem_filter] at h; exact h.2.2)
      else 1)
    hmap
    (fun M hM ↦ by
      simp only [hmap M hM, ↓reduceDIte]; ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (fun s hs ↦ by
      simp only [hs, ↓reduceDIte]; rcases Finset.mem_sigma.mp hs with ⟨ht, hxyz⟩
      rw [fibRow3, Finset.mem_filter] at hxyz
      refine ⟨(hS _).mpr ⟨?_, (hU12 _).mp ht⟩, ?_⟩
      · rw [mem_permSet_iff, perm_mkGL3]; exact hxyz.2.1
      · rcases s with ⟨⟨_, _, _, _, _, _⟩, ⟨_, _, _⟩⟩; rfl)

private theorem card_gl3_of_row12_embed {p : ℕ} [Fact p.Prime] {α : Type*}
    (S : Finset (GL3 p)) (U : Finset α)
    (embed : α → ZMod p × ZMod p × ZMod p × ZMod p × ZMod p × ZMod p)
    (hinj : Function.Injective embed)
    (hS : ∀ M, M ∈ S ↔ M ∈ permSet p 0 ∧
      ∃ u ∈ U, (M.1 0 0, M.1 0 1, M.1 0 2, M.1 1 0, M.1 1 1, M.1 1 2) = embed u)
    (hminor : ∀ u ∈ U,
      let t := embed u; let a00 := t.1; let a01 := t.2.1; let a02 := t.2.2.1
      let a10 := t.2.2.2.1; let a11 := t.2.2.2.2.1; let a12 := t.2.2.2.2.2
      let p31 := a01 * a12 + a02 * a11; let p32 := a00 * a12 + a02 * a10
      let p33 := a00 * a11 + a01 * a10; let d31 := a01 * a12 - a02 * a11
      let d32 := a00 * a12 - a02 * a10; let d33 := a00 * a11 - a01 * a10
      p31 * (-d32) - p32 * d31 ≠ 0 ∨ p31 * d33 - p33 * d31 ≠ 0 ∨ p32 * d33 - (-d32) * p33 ≠ 0) :
    S.card = U.card * (p * (p - 1)) := by
  classical
  rw [card_gl3_by_row12_fibers S
    (fun a00 a01 a02 a10 a11 a12 ↦ ∃ u ∈ U, (a00, a01, a02, a10, a11, a12) = embed u)
    hS (U.image embed) (fun t ↦ by simp [eq_comm]),
    Finset.sum_image (fun x _ y _ h ↦ hinj h),
    Finset.sum_congr rfl (fun u hu ↦ card_row3_fiber_of_minor_ne_zero _ _ _ _ _ _ (hminor u hu)),
    Finset.sum_const, smul_eq_mul]

private theorem mem_row12_permCols {p : ℕ} [Fact p.Prime] (c0 c1 : ℕ)
    (σ : Equiv.Perm (Fin 3)) (M : GL3 p) :
    permCols σ M ∈ ((permSet p 0).filter fun N : GL3 p ↦
      rowNzCount (N : Mat3 p) 0 = c0 ∧ rowNzCount (N : Mat3 p) 1 = c1) ↔
      M ∈ ((permSet p 0).filter fun N : GL3 p ↦
        rowNzCount (N : Mat3 p) 0 = c0 ∧ rowNzCount (N : Mat3 p) 1 = c1) := by
  classical
  simp only [Finset.mem_filter, mem_permCols_permSet, rowNzCount_permCols]

/-- Cardinality of Stratum 1: $3p^2(p-1)^4$. -/
theorem card_row1_one_nz (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (row1_one_nz p).card = 3 * p ^ 2 * (p - 1) ^ 4 := by
  classical
  rw [card_split_row_one_nz (row1_one_nz p) 0
    (fun σ M ↦ by
      rw [row1_one_nz, Finset.mem_filter, Finset.mem_filter, mem_permCols_permSet,
        rowNzCount_permCols])
    (fun M hM ↦ by rw [row1_one_nz, Finset.mem_filter] at hM; exact hM.2)]
  let T := nzZMod p ×ˢ ((Finset.univ : Finset (ZMod p)) ×ˢ
    ((Finset.univ : Finset (ZMod p)) ×ˢ permSet2 p 0))
  have hT : T.card = p ^ 2 * (p - 1) ^ 4 := by
    simp only [T, Finset.card_product, card_nzZMod, Finset.card_univ, ZMod.card,
      ← permCount2_def, permCount2_prime_zero p hp2]; ring
  let proj : GL3 p → ZMod p × ZMod p × ZMod p ×
      Matrix.GeneralLinearGroup (Fin 2) (ZMod p) := fun M ↦
    ((M : Mat3 p) 0 0, ((M : Mat3 p) 1 0, ((M : Mat3 p) 2 0,
      if hM : (M : Mat3 p) 0 1 = 0 ∧ (M : Mat3 p) 0 2 = 0 then
        Matrix.GeneralLinearGroup.mkOfDetNeZero
          (Matrix.of ![![(M : Mat3 p) 1 1, (M : Mat3 p) 1 2],
                       ![(M : Mat3 p) 2 1, (M : Mat3 p) 2 2]]) (by
            have hd := gl3_det_ne_zero M; rw [Matrix.det_fin_three, hM.1, hM.2] at hd
            rw [Matrix.det_fin_two_of]; intro hsub; apply hd
            calc _ = (M : Mat3 p) 0 0 * ((M : Mat3 p) 1 1 * (M : Mat3 p) 2 2 -
                  (M : Mat3 p) 1 2 * (M : Mat3 p) 2 1) := by ring
              _ = 0 := by rw [hsub, mul_zero])
      else 1)))
  have hproj : ∀ M ∈ (row1_one_nz p).filter (fun M : GL3 p ↦
      (M : Mat3 p) 0 0 ≠ 0 ∧ (M : Mat3 p) 0 1 = 0 ∧ (M : Mat3 p) 0 2 = 0), proj M ∈ T := by
    intro M hM
    rw [Finset.mem_filter, row1_one_nz, Finset.mem_filter, mem_permSet_iff, perm_fin_three] at hM
    rcases hM with ⟨⟨hperm, _⟩, hP⟩; rw [hP.2.1, hP.2.2] at hperm
    have hp0 : (M : Mat3 p) 0 0 * ((M : Mat3 p) 1 1 * (M : Mat3 p) 2 2 +
        (M : Mat3 p) 1 2 * (M : Mat3 p) 2 1) = 0 := by linear_combination hperm
    simp only [proj, T, Finset.mem_product, mem_nzZMod, Finset.mem_univ, true_and,
      hP.2.1, hP.2.2, and_self, ↓reduceDIte, mem_permSet2_iff, perm_fin_two]
    exact ⟨hP.1, (mul_eq_zero.mp hp0).resolve_left hP.1⟩
  have hbij : ((row1_one_nz p).filter fun M : GL3 p ↦
      (M : Mat3 p) 0 0 ≠ 0 ∧ (M : Mat3 p) 0 1 = 0 ∧ (M : Mat3 p) 0 2 = 0).card = T.card := by
    refine card_bij_of_retract _ T proj
      (fun t ↦
        let b00 := (t.2.2.2 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0
        let b01 := (t.2.2.2 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1
        let b10 := (t.2.2.2 : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0
        let b11 := (t.2.2.2 : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1
        if ht : t ∈ T then
          mkGL3 t.1 0 0 t.2.1 b00 b01 t.2.2.1 b10 b11 (by
            simp only [T, Finset.mem_product, mem_nzZMod, Finset.mem_univ, true_and] at ht
            have hd : Matrix.det (t.2.2.2 : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠ 0 := by
              simpa using (Matrix.GeneralLinearGroup.det t.2.2.2).ne_zero
            rw [Matrix.det_fin_two] at hd; rw [det_mat3]
            calc _ = t.1 * (b00 * b11 - b01 * b10) := by ring
              _ ≠ 0 := mul_ne_zero ht.1 hd)
        else 1)
      hproj
      (fun M hM ↦ by
        have ht := hproj M hM; have hP := (Finset.mem_filter.mp hM).2
        dsimp only; simp only [ht, ↓reduceDIte]
        dsimp only [proj]; simp only [hP.2.1, hP.2.2, and_self, ↓reduceDIte]
        ext i j; fin_cases i <;> fin_cases j <;> simp [mkGL3_val, hP.2.1, hP.2.2])
      (fun t hy ↦ by
        have hy' := hy
        simp only [T, Finset.mem_product, mem_nzZMod, Finset.mem_univ, true_and, mem_permSet2_iff,
          perm_fin_two] at hy
        dsimp only; simp only [hy', ↓reduceDIte]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_filter, row1_one_nz, Finset.mem_filter, mem_permSet_iff, mkGL3_val,
            perm_mat3]
          refine ⟨⟨by calc _ = t.1 * ((t.2.2.2 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 *
              (t.2.2.2 : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 +
              (t.2.2.2 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 *
              (t.2.2.2 : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0) := by ring
            _ = 0 := by rw [hy.2, mul_zero],
            by rw [rowNzCount_eq_one_iff]; left; exact ⟨hy.1, rfl, rfl⟩⟩, hy.1, rfl, rfl⟩
        · dsimp only [proj]
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
          split_ifs with h0
          · ext i j; fin_cases i <;> fin_cases j <;> rfl
          · exact absurd ⟨rfl, rfl⟩ h0)
  rw [hbij, hT]; ring

/-- Cardinality of Stratum 2: $3p(p-1)^4$. -/
theorem card_row1_two_row2_one_nz (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (row1_two_row2_one_nz p).card = 3 * p * (p - 1) ^ 4 := by
  classical
  have h2 := two_ne_zero_zmod p hp2
  rw [card_split_row_two_nz (row1_two_row2_one_nz p) 0
    (fun σ M ↦ by rw [row1_two_row2_one_nz]; exact mem_row12_permCols 2 1 σ M)
    (fun M hM ↦ by rw [row1_two_row2_one_nz, Finset.mem_filter] at hM; exact hM.2.1),
    card_gl3_of_row12_embed _ (nzZMod p ×ˢ (nzZMod p ×ˢ nzZMod p))
      (fun q ↦ (q.1, q.2.1, 0, 0, 0, q.2.2))
      (fun _ _ h ↦ by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.2.2.2))
      (fun M ↦ by
        simp only [row1_two_row2_one_nz, Finset.mem_filter, rowNzCount_eq_two_iff,
          rowNzCount_eq_one_iff, Finset.mem_product, mem_nzZMod, Prod.exists]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨hperm0, _, hr1⟩, ha, hb, h02⟩
          have hperm := hperm0; rw [mem_permSet_iff, perm_fin_three] at hperm
          have hdet := gl3_det_ne_zero M; rw [Matrix.det_fin_three] at hdet
          rcases hr1 with ⟨h10, h11, h12⟩ | ⟨h10, h11, h12⟩ | ⟨h10, h11, h12⟩
          · exfalso; rw [h02, h11, h12] at hperm hdet
            have hz : (M : Mat3 p) 2 2 = 0 := (mul_eq_zero.mp
              ((mul_eq_zero.mp (by linear_combination hperm)).resolve_left hb)).resolve_left h10
            exact hdet (by rw [hz]; ring)
          · exfalso; rw [h02, h10, h12] at hperm hdet
            have hz : (M : Mat3 p) 2 2 = 0 := (mul_eq_zero.mp
              ((mul_eq_zero.mp (by linear_combination hperm)).resolve_left ha)).resolve_left h11
            exact hdet (by rw [hz]; ring)
          · exact ⟨hperm0, (M : Mat3 p) 0 0, (M : Mat3 p) 0 1, (M : Mat3 p) 1 2, ⟨ha, hb, h12⟩,
              by simp [h02, h10, h11]⟩
        · rintro ⟨hperm, a, b, c, ⟨ha, hb, hc⟩, heq⟩
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, h02, h10, h11, rfl⟩
          exact ⟨⟨hperm, Or.inr (Or.inr ⟨ha, hb, h02⟩), Or.inr (Or.inr ⟨h10, h11, hc⟩)⟩,
            ha, hb, h02⟩)
      (fun q hq ↦ by
        simp only [Finset.mem_product, mem_nzZMod] at hq
        refine Or.inl (by
          have h : (q.2.1 * q.2.2 + 0 * 0) * -(q.1 * q.2.2 - 0 * 0) -
              (q.1 * q.2.2 + 0 * 0) * (q.2.1 * q.2.2 - 0 * 0) =
              -(2 * q.1 * q.2.1 * q.2.2 ^ 2) := by ring
          rw [h]; exact neg_ne_zero.mpr (two_mul_sq_ne_zero h2 hq.1 hq.2.1 hq.2.2))),
    Finset.card_product, Finset.card_product, card_nzZMod]; ring

private theorem card_row1_two_row2_two_S0a (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((row1_two_row2_two_nz p).filter fun M : GL3 p ↦
      ((M : Mat3 p) 0 0 ≠ 0 ∧ (M : Mat3 p) 0 1 ≠ 0 ∧ (M : Mat3 p) 0 2 = 0) ∧
        (M : Mat3 p) 1 2 = 0).card = p ^ 2 * (p - 1) ^ 4 := by
  classical
  have h2 := two_ne_zero_zmod p hp2
  let U := nzZMod p ×ˢ (nzZMod p ×ˢ (nzZMod p ×ˢ (nzZMod p ×ˢ
    ((Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))))))
  have hU : U.card = p ^ 2 * (p - 1) ^ 4 := by
    simp only [U, Finset.card_product, card_nzZMod, Finset.card_univ, ZMod.card]; ring
  rw [← hU]
  refine card_bij_of_retract _ U
    (fun M ↦ ((M : Mat3 p) 0 0, ((M : Mat3 p) 0 1, ((M : Mat3 p) 1 0,
      ((M : Mat3 p) 2 2, ((M : Mat3 p) 2 0, (M : Mat3 p) 2 1))))))
    (fun u ↦ if hu : u ∈ U then
      mkGL3 u.1 u.2.1 0 u.2.2.1 (-(u.2.1 * u.2.2.1) * u.1⁻¹) 0
        u.2.2.2.2.1 u.2.2.2.2.2 u.2.2.2.1 (by
          simp only [U, Finset.mem_product, mem_nzZMod, Finset.mem_univ, and_true] at hu
          rcases hu with ⟨ha, hb, hα, hz⟩; rw [det_mat3]
          have h : u.1 * (-(u.2.1 * u.2.2.1) * u.1⁻¹ * u.2.2.2.1 - 0 * u.2.2.2.2.2) -
              u.2.1 * (u.2.2.1 * u.2.2.2.1 - 0 * u.2.2.2.2.1) +
              0 * (u.2.2.1 * u.2.2.2.2.2 - -(u.2.1 * u.2.2.1) * u.1⁻¹ * u.2.2.2.2.1) =
              -(2 * u.2.1 * u.2.2.1 * u.2.2.2.1) +
                u.2.1 * u.2.2.1 * u.2.2.2.1 * (1 - u.1 * u.1⁻¹) := by ring
          rw [h, mul_inv_cancel₀ ha, sub_self, mul_zero, add_zero]
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hb) hα) hz))
      else 1)
    (fun M hM ↦ by
      simp only [row1_two_row2_two_nz, Finset.mem_filter, rowNzCount_eq_two_iff] at hM
      rcases hM with ⟨⟨_, _, hr1⟩, ⟨ha, hb, h02⟩, h12⟩
      have hdet := gl3_det_ne_zero M; rw [Matrix.det_fin_three, h02, h12] at hdet
      simp only [U, Finset.mem_product, mem_nzZMod, Finset.mem_univ, and_true]
      rcases hr1 with ⟨_, _, h2'⟩ | ⟨_, _, h2'⟩ | ⟨h10, _, _⟩
      · exact absurd h12 h2'
      · exact absurd h12 h2'
      · exact ⟨ha, hb, h10, fun hz0 ↦ hdet (by rw [hz0]; ring)⟩)
    (fun M hM ↦ by
      simp only [row1_two_row2_two_nz, Finset.mem_filter, mem_permSet_iff, perm_fin_three,
        rowNzCount_eq_two_iff] at hM
      rcases hM with ⟨⟨hperm, _, hr1⟩, ⟨ha, hb, h02⟩, h12⟩
      have hdet := gl3_det_ne_zero M
      rw [Matrix.det_fin_three, h02, h12] at hdet; rw [h02, h12] at hperm
      have hz : (M : Mat3 p) 2 2 ≠ 0 := fun hz0 ↦ hdet (by rw [hz0]; ring)
      have h10 : (M : Mat3 p) 1 0 ≠ 0 := by
        rcases hr1 with ⟨_, _, h2'⟩ | ⟨_, _, h2'⟩ | ⟨h, _, _⟩ <;>
          [exact absurd h12 h2'; exact absurd h12 h2'; exact h]
      have hu : ((M : Mat3 p) 0 0, ((M : Mat3 p) 0 1, ((M : Mat3 p) 1 0,
          ((M : Mat3 p) 2 2, ((M : Mat3 p) 2 0, (M : Mat3 p) 2 1))))) ∈ U := by
        simp only [U, Finset.mem_product, mem_nzZMod, Finset.mem_univ, and_true]
        exact ⟨ha, hb, h10, hz⟩
      have hlin : (M : Mat3 p) 0 0 * (M : Mat3 p) 1 1 + (M : Mat3 p) 0 1 * (M : Mat3 p) 1 0 = 0 :=
        (mul_eq_zero.mp (by linear_combination hperm)).resolve_right hz
      have hβ : (M : Mat3 p) 1 1 =
          -((M : Mat3 p) 0 1 * (M : Mat3 p) 1 0) * ((M : Mat3 p) 0 0)⁻¹ := by
        apply mul_left_cancel₀ ha
        calc (M : Mat3 p) 0 0 * (M : Mat3 p) 1 1 = -((M : Mat3 p) 0 1 * (M : Mat3 p) 1 0) := by
              linear_combination hlin
          _ = -((M : Mat3 p) 0 1 * (M : Mat3 p) 1 0) *
                ((M : Mat3 p) 0 0 * ((M : Mat3 p) 0 0)⁻¹) := by
              rw [mul_inv_cancel₀ ha, mul_one]
          _ = (M : Mat3 p) 0 0 * (-((M : Mat3 p) 0 1 * (M : Mat3 p) 1 0) *
                ((M : Mat3 p) 0 0)⁻¹) := by ring
      simp only [hu, ↓reduceDIte]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [mkGL3_val, h02, h12, hβ])
    (fun ⟨a, b, α, z, x, y⟩ hy ↦ by
      have hy' := hy
      simp only [U, Finset.mem_product, mem_nzZMod, Finset.mem_univ, and_true] at hy
      rcases hy with ⟨ha, hb, hα, hz⟩; simp only [hy', ↓reduceDIte]
      have hβne : -(b * α) * a⁻¹ ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hb hα)) (inv_ne_zero ha)
      refine ⟨?_, rfl⟩
      simp only [row1_two_row2_two_nz, Finset.mem_filter, mem_permSet_iff,
        rowNzCount_eq_two_iff, mkGL3_val, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      refine ⟨⟨?_, Or.inr (Or.inr ⟨ha, hb, rfl⟩), Or.inr (Or.inr ⟨hα, hβne, rfl⟩)⟩,
        ⟨ha, hb, rfl⟩, rfl⟩
      rw [perm_mat3]
      calc _ = b * α * z * (1 - a * a⁻¹) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ ha]; ring)

/-- Cardinality of Stratum 3: $9p(p-1)^5 + 3p(p-1)^4$. -/
theorem card_row1_two_row2_two_nz (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (row1_two_row2_two_nz p).card = 9 * p * (p - 1) ^ 5 + 3 * p * (p - 1) ^ 4 := by
  classical
  have hp : p.Prime := Fact.out; have h2 := two_ne_zero_zmod p hp2
  rw [card_split_row_two_nz (row1_two_row2_two_nz p) 0
    (fun σ M ↦ by rw [row1_two_row2_two_nz]; exact mem_row12_permCols 2 2 σ M)
    (fun M hM ↦ by rw [row1_two_row2_two_nz, Finset.mem_filter] at hM; exact hM.2.1)]
  let S0 := (row1_two_row2_two_nz p).filter fun M : GL3 p ↦
    (M : Mat3 p) 0 0 ≠ 0 ∧ (M : Mat3 p) 0 1 ≠ 0 ∧ (M : Mat3 p) 0 2 = 0
  let S0a := S0.filter fun M : GL3 p ↦ (M : Mat3 p) 1 2 = 0
  let S0b := S0.filter fun M : GL3 p ↦ (M : Mat3 p) 1 1 = 0
  let S0c := S0.filter fun M : GL3 p ↦ (M : Mat3 p) 1 0 = 0
  have hS0_union : S0 = S0a ∪ (S0b ∪ S0c) := by
    ext M; simp only [S0a, S0b, S0c, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hM ↦ ?_, by rintro (⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hM, _⟩) <;> exact hM⟩
    have hr1 := (Finset.mem_filter.mp hM).1
    simp only [row1_two_row2_two_nz, Finset.mem_filter, rowNzCount_eq_two_iff] at hr1
    rcases hr1.2.2 with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2'⟩ <;> tauto
  have hdisj : Disjoint S0a (S0b ∪ S0c) ∧ Disjoint S0b S0c := by
    refine ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩ <;>
      (rw [Finset.disjoint_filter]; intro M hM _ _; have hr1 := (Finset.mem_filter.mp hM).1;
       simp only [row1_two_row2_two_nz, Finset.mem_filter, rowNzCount_eq_two_iff] at hr1;
       rcases hr1.2.2 with _ | _ | _ <;> simp_all)
  have hS0a_card : S0a.card = p ^ 2 * (p - 1) ^ 4 := by
    have heq : S0a = (row1_two_row2_two_nz p).filter fun M : GL3 p ↦
        ((M : Mat3 p) 0 0 ≠ 0 ∧ (M : Mat3 p) 0 1 ≠ 0 ∧ (M : Mat3 p) 0 2 = 0) ∧
          (M : Mat3 p) 1 2 = 0 := by ext M; simp [S0a, S0, and_assoc]
    rw [heq]; exact card_row1_two_row2_two_S0a p hp2
  have hS0b_card : S0b.card = p * (p - 1) ^ 5 := by
    rw [card_gl3_of_row12_embed S0b (nzZMod p ×ˢ (nzZMod p ×ˢ (nzZMod p ×ˢ nzZMod p)))
      (fun q ↦ (q.1, q.2.1, 0, q.2.2.1, 0, q.2.2.2))
      (fun _ _ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.2.1 h.2.2.2.2.2)))
      (fun M ↦ by
        simp only [S0b, S0, row1_two_row2_two_nz, Finset.mem_filter, rowNzCount_eq_two_iff,
          Finset.mem_product, mem_nzZMod, Prod.exists]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨⟨hperm, _, hr1⟩, ha, hb, h02⟩, h11⟩
          rcases hr1 with ⟨_, hn1, _⟩ | ⟨h10, _, h12⟩ | ⟨_, hn1, _⟩
          · exact absurd h11 hn1
          · exact ⟨hperm, (M : Mat3 p) 0 0, (M : Mat3 p) 0 1, (M : Mat3 p) 1 0, (M : Mat3 p) 1 2,
              ⟨ha, hb, h10, h12⟩, by simp [h02, h11]⟩
          · exact absurd h11 hn1
        · rintro ⟨hperm, a, b, α, γ, ⟨ha, hb, hα, hγ⟩, heq⟩
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, h02, rfl, h11, rfl⟩
          exact ⟨⟨⟨hperm, Or.inr (Or.inr ⟨ha, hb, h02⟩), Or.inr (Or.inl ⟨hα, h11, hγ⟩)⟩,
            ha, hb, h02⟩, h11⟩)
      (fun q hq ↦ by
        simp only [Finset.mem_product, mem_nzZMod] at hq
        refine Or.inl (by
          have h : (q.2.1 * q.2.2.2 + 0 * 0) * -(q.1 * q.2.2.2 - 0 * q.2.2.1) -
              (q.1 * q.2.2.2 + 0 * q.2.2.1) * (q.2.1 * q.2.2.2 - 0 * 0) =
              -(2 * q.1 * q.2.1 * q.2.2.2 ^ 2) := by ring
          rw [h]; exact neg_ne_zero.mpr (two_mul_sq_ne_zero h2 hq.1 hq.2.1 hq.2.2.2))),
      Finset.card_product, Finset.card_product, Finset.card_product, card_nzZMod]; ring
  have hS0c_card : S0c.card = p * (p - 1) ^ 5 := by
    rw [card_gl3_of_row12_embed S0c (nzZMod p ×ˢ (nzZMod p ×ˢ (nzZMod p ×ˢ nzZMod p)))
      (fun q ↦ (q.1, q.2.1, 0, 0, q.2.2.1, q.2.2.2))
      (fun _ _ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.2.2.1 h.2.2.2.2.2)))
      (fun M ↦ by
        simp only [S0c, S0, row1_two_row2_two_nz, Finset.mem_filter, rowNzCount_eq_two_iff,
          Finset.mem_product, mem_nzZMod, Prod.exists]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨⟨hperm, _, hr1⟩, ha, hb, h02⟩, h10⟩
          rcases hr1 with ⟨_, h11, h12⟩ | ⟨hn0, _, _⟩ | ⟨hn0, _, _⟩
          · exact ⟨hperm, (M : Mat3 p) 0 0, (M : Mat3 p) 0 1, (M : Mat3 p) 1 1, (M : Mat3 p) 1 2,
              ⟨ha, hb, h11, h12⟩, by simp [h02, h10]⟩
          · exact absurd h10 hn0
          · exact absurd h10 hn0
        · rintro ⟨hperm, a, b, β, γ, ⟨ha, hb, hβ, hγ⟩, heq⟩
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, h02, h10, rfl, rfl⟩
          exact ⟨⟨⟨hperm, Or.inr (Or.inr ⟨ha, hb, h02⟩), Or.inl ⟨h10, hβ, hγ⟩⟩, ha, hb, h02⟩, h10⟩)
      (fun q hq ↦ by
        simp only [Finset.mem_product, mem_nzZMod] at hq
        refine Or.inr (Or.inr (by
          have h : (q.1 * q.2.2.2 + 0 * 0) * (q.1 * q.2.2.1 - q.2.1 * 0) -
              -(q.1 * q.2.2.2 - 0 * 0) * (q.1 * q.2.2.1 + q.2.1 * 0) =
              2 * q.2.2.1 * q.2.2.2 * q.1 ^ 2 := by ring
          rw [h]; exact two_mul_sq_ne_zero h2 hq.2.2.1 hq.2.2.2 hq.1))),
      Finset.card_product, Finset.card_product, Finset.card_product, card_nzZMod]; ring
  have hS0_card : S0.card = p ^ 2 * (p - 1) ^ 4 + p * (p - 1) ^ 5 + p * (p - 1) ^ 5 := by
    rw [hS0_union, Finset.card_union_of_disjoint hdisj.1, Finset.card_union_of_disjoint hdisj.2,
      hS0a_card, hS0b_card, hS0c_card]; ring
  change 3 * S0.card = _; rw [hS0_card]; zify [hp.one_lt.le]; ring

/-- Cardinality of Stratum 4: $3p(p-1)^6$. -/
theorem card_row1_two_row2_three_nz (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (row1_two_row2_three_nz p).card = 3 * p * (p - 1) ^ 6 := by
  classical
  have h2 := two_ne_zero_zmod p hp2
  rw [card_split_row_two_nz (row1_two_row2_three_nz p) 0
    (fun σ M ↦ by rw [row1_two_row2_three_nz]; exact mem_row12_permCols 2 3 σ M)
    (fun M hM ↦ by rw [row1_two_row2_three_nz, Finset.mem_filter] at hM; exact hM.2.1),
    card_gl3_of_row12_embed _ (nzZMod p ×ˢ (nzZMod p ×ˢ (nzZMod p ×ˢ (nzZMod p ×ˢ nzZMod p))))
      (fun q ↦ (q.1, q.2.1, 0, q.2.2.1, q.2.2.2.1, q.2.2.2.2))
      (fun _ _ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.2.1
          (Prod.ext h.2.2.2.2.1 h.2.2.2.2.2))))
      (fun M ↦ by
        simp only [row1_two_row2_three_nz, Finset.mem_filter, rowNzCount_eq_two_iff,
          rowNzCount_eq_three_iff, Finset.mem_product, mem_nzZMod, Prod.exists]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨hperm, _, h10, h11, h12⟩, ha, hb, h02⟩
          exact ⟨hperm, (M : Mat3 p) 0 0, (M : Mat3 p) 0 1, (M : Mat3 p) 1 0, (M : Mat3 p) 1 1,
            (M : Mat3 p) 1 2, ⟨ha, hb, h10, h11, h12⟩, by simp [h02]⟩
        · rintro ⟨hperm, a, b, α, β, γ, ⟨ha, hb, hα, hβ, hγ⟩, heq⟩
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, h02, rfl, rfl, rfl⟩
          exact ⟨⟨hperm, Or.inr (Or.inr ⟨ha, hb, h02⟩), ⟨hα, hβ, hγ⟩⟩, ha, hb, h02⟩)
      (fun q hq ↦ by
        simp only [Finset.mem_product, mem_nzZMod] at hq
        refine Or.inl (by
          have h : (q.2.1 * q.2.2.2.2 + 0 * q.2.2.2.1) * -(q.1 * q.2.2.2.2 - 0 * q.2.2.1) -
              (q.1 * q.2.2.2.2 + 0 * q.2.2.1) * (q.2.1 * q.2.2.2.2 - 0 * q.2.2.2.1) =
              -(2 * q.1 * q.2.1 * q.2.2.2.2 ^ 2) := by ring
          rw [h]; exact neg_ne_zero.mpr (two_mul_sq_ne_zero h2 hq.1 hq.2.1 hq.2.2.2.2))),
    Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product, card_nzZMod]
  ring

/-- Cardinality of Stratum 5: $3p(p-1)^5$. -/
theorem card_row1_three_row2_one_nz (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (row1_three_row2_one_nz p).card = 3 * p * (p - 1) ^ 5 := by
  classical
  have h2 := two_ne_zero_zmod p hp2
  rw [card_split_row_one_nz (row1_three_row2_one_nz p) 1
    (fun σ M ↦ by rw [row1_three_row2_one_nz]; exact mem_row12_permCols 3 1 σ M)
    (fun M hM ↦ by rw [row1_three_row2_one_nz, Finset.mem_filter] at hM; exact hM.2.2),
    card_gl3_of_row12_embed _ (nzZMod p ×ˢ (nzZMod p ×ˢ (nzZMod p ×ˢ nzZMod p)))
      (fun q ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2, 0, 0))
      (fun _ _ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2.1)))
      (fun M ↦ by
        simp only [row1_three_row2_one_nz, Finset.mem_filter, rowNzCount_eq_three_iff,
          rowNzCount_eq_one_iff, Finset.mem_product, mem_nzZMod, Prod.exists]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨hperm, ⟨ha, hb, hc⟩, _⟩, hα, h11, h12⟩
          exact ⟨hperm, (M : Mat3 p) 0 0, (M : Mat3 p) 0 1, (M : Mat3 p) 0 2, (M : Mat3 p) 1 0,
            ⟨ha, hb, hc, hα⟩, by simp [h11, h12]⟩
        · rintro ⟨hperm, a, b, c, α, ⟨ha, hb, hc, hα⟩, heq⟩
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl, h11, h12⟩
          exact ⟨⟨hperm, ⟨ha, hb, hc⟩, Or.inl ⟨hα, h11, h12⟩⟩, hα, h11, h12⟩)
      (fun q hq ↦ by
        simp only [Finset.mem_product, mem_nzZMod] at hq
        refine Or.inr (Or.inr (by
          have h : (q.1 * 0 + q.2.2.1 * q.2.2.2) * (q.1 * 0 - q.2.1 * q.2.2.2) -
              -(q.1 * 0 - q.2.2.1 * q.2.2.2) * (q.1 * 0 + q.2.1 * q.2.2.2) =
              -(2 * q.2.1 * q.2.2.1 * q.2.2.2 ^ 2) := by ring
          rw [h]; exact neg_ne_zero.mpr (two_mul_sq_ne_zero h2 hq.2.1 hq.2.2.1 hq.2.2.2)))),
    Finset.card_product, Finset.card_product, Finset.card_product, card_nzZMod]; ring

/-- Cardinality of Stratum 6: $3p(p-1)^6$. -/
theorem card_row1_three_row2_two_nz (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (row1_three_row2_two_nz p).card = 3 * p * (p - 1) ^ 6 := by
  classical
  have h2 := two_ne_zero_zmod p hp2
  rw [card_split_row_two_nz (row1_three_row2_two_nz p) 1
    (fun σ M ↦ by rw [row1_three_row2_two_nz]; exact mem_row12_permCols 3 2 σ M)
    (fun M hM ↦ by rw [row1_three_row2_two_nz, Finset.mem_filter] at hM; exact hM.2.2),
    card_gl3_of_row12_embed _ (nzZMod p ×ˢ (nzZMod p ×ˢ (nzZMod p ×ˢ (nzZMod p ×ˢ nzZMod p))))
      (fun q ↦ (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, 0))
      (fun _ _ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1
          (Prod.ext h.2.2.2.1 h.2.2.2.2.1))))
      (fun M ↦ by
        simp only [row1_three_row2_two_nz, Finset.mem_filter, rowNzCount_eq_three_iff,
          rowNzCount_eq_two_iff, Finset.mem_product, mem_nzZMod, Prod.exists]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨hperm, ⟨ha, hb, hc⟩, _⟩, hα, hβ, h12⟩
          exact ⟨hperm, (M : Mat3 p) 0 0, (M : Mat3 p) 0 1, (M : Mat3 p) 0 2, (M : Mat3 p) 1 0,
            (M : Mat3 p) 1 1, ⟨ha, hb, hc, hα, hβ⟩, by simp [h12]⟩
        · rintro ⟨hperm, a, b, c, α, β, ⟨ha, hb, hc, hα, hβ⟩, heq⟩
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, h12⟩
          exact ⟨⟨hperm, ⟨ha, hb, hc⟩, Or.inr (Or.inr ⟨hα, hβ, h12⟩)⟩, hα, hβ, h12⟩)
      (fun q hq ↦ by
        simp only [Finset.mem_product, mem_nzZMod] at hq
        refine Or.inl (by
          have h : (q.2.1 * 0 + q.2.2.1 * q.2.2.2.2) * -(q.1 * 0 - q.2.2.1 * q.2.2.2.1) -
              (q.1 * 0 + q.2.2.1 * q.2.2.2.1) * (q.2.1 * 0 - q.2.2.1 * q.2.2.2.2) =
              2 * q.2.2.2.1 * q.2.2.2.2 * q.2.2.1 ^ 2 := by ring
          rw [h]; exact two_mul_sq_ne_zero h2 hq.2.2.2.1 hq.2.2.2.2 hq.2.2.1)),
    Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product, card_nzZMod]
  ring

/-- Algebraic characterization of the cross-ratio condition (`eq:theta` in Subsection 4.1) for
nonzero entries $a, b, c, \alpha, \beta, \gamma \in \mathbb{Z}/p\mathbb{Z}$ with
$b\gamma - c\beta \ne 0$. -/
theorem crossRatioProp_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {a b c α β γ : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hdet : b * γ - c * β ≠ 0) :
    ((b * γ + c * β) * (c * α - a * γ) = (c * α + a * γ) * (b * γ - c * β) ∧
      (b * γ + c * β) * (a * β - b * α) = (a * β + b * α) * (b * γ - c * β)) ↔
      (α = a * b * γ ^ 2 * c⁻¹ ^ 2 * β⁻¹ ∧
        β ^ 2 + (b * γ * c⁻¹) * β + (b * γ * c⁻¹) ^ 2 = 0) := by
  have hne_all : b ≠ 0 ∧ α ≠ 0 ∧ γ ≠ 0 := ⟨hb, hα, hγ⟩
  clear hne_all
  have h2 := two_ne_zero_zmod p hp2
  set r := b * γ * c⁻¹
  have hr_ne : β - r ≠ 0 := fun h0 ↦ hdet (by
    rw [sub_eq_zero.mp h0]; dsimp [r]
    calc b * γ - c * (b * γ * c⁻¹) = b * γ * (1 - c * c⁻¹) := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hc]; ring)
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2'⟩
    have heq1 : c ^ 2 * α * β = a * b * γ ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show 2 * (c ^ 2 * α * β - a * b * γ ^ 2) = 0 by linear_combination h1)).resolve_left h2)
    have hα_eq : α = a * b * γ ^ 2 * c⁻¹ ^ 2 * β⁻¹ := by
      apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hc) hβ)
      calc α * (c ^ 2 * β) = a * b * γ ^ 2 * (c * c⁻¹) ^ 2 * (β * β⁻¹) := by
            rw [mul_inv_cancel₀ hc, mul_inv_cancel₀ hβ]; linear_combination heq1
        _ = (a * b * γ ^ 2 * c⁻¹ ^ 2 * β⁻¹) * (c ^ 2 * β) := by ring
    have heq2 : a * c * β ^ 2 = b ^ 2 * α * γ := sub_eq_zero.mp ((mul_eq_zero.mp
      (show 2 * (a * c * β ^ 2 - b ^ 2 * α * γ) = 0 by linear_combination h2')).resolve_left h2)
    have hcube : a * c ^ 3 * (β ^ 3 - r ^ 3) = 0 := by
      have hsub1 : c ^ 2 * β * (a * c * β ^ 2) = b ^ 2 * γ * (c ^ 2 * α * β) := by rw [heq2]; ring
      rw [heq1] at hsub1; dsimp [r]
      calc a * c ^ 3 * (β ^ 3 - (b * γ * c⁻¹) ^ 3)
          = c ^ 2 * β * (a * c * β ^ 2) - b ^ 2 * γ * (a * b * γ ^ 2) * (c * c⁻¹) ^ 3 := by ring
        _ = 0 := by rw [hsub1, mul_inv_cancel₀ hc]; ring
    have hβ3 : β ^ 3 - r ^ 3 = 0 :=
      (mul_eq_zero.mp hcube).resolve_left (mul_ne_zero ha (pow_ne_zero 3 hc))
    have hfac : (β - r) * (β ^ 2 + r * β + r ^ 2) = 0 := by linear_combination hβ3
    exact ⟨hα_eq, (mul_eq_zero.mp hfac).resolve_left hr_ne⟩
  · rintro ⟨hα_eq, hquad⟩
    have heq1 : c ^ 2 * α * β = a * b * γ ^ 2 := by
      rw [hα_eq]
      calc c ^ 2 * (a * b * γ ^ 2 * c⁻¹ ^ 2 * β⁻¹) * β
          = a * b * γ ^ 2 * (c * c⁻¹) ^ 2 * (β * β⁻¹) := by ring
        _ = a * b * γ ^ 2 := by rw [mul_inv_cancel₀ hc, mul_inv_cancel₀ hβ]; ring
    have hβ3 : β ^ 3 = r ^ 3 := sub_eq_zero.mp
      (by calc β ^ 3 - r ^ 3 = (β - r) * (β ^ 2 + r * β + r ^ 2) := by ring
            _ = 0 := by rw [hquad, mul_zero])
    have heq2 : a * c * β ^ 2 = b ^ 2 * α * γ := by
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hc) hβ)
      have hcβ3 : c ^ 3 * β ^ 3 = b ^ 3 * γ ^ 3 := by
        rw [hβ3]; dsimp [r]
        calc c ^ 3 * (b * γ * c⁻¹) ^ 3 = b ^ 3 * γ ^ 3 * (c * c⁻¹) ^ 3 := by ring
          _ = b ^ 3 * γ ^ 3 := by rw [mul_inv_cancel₀ hc]; ring
      calc c ^ 2 * β * (a * c * β ^ 2) = a * (c ^ 3 * β ^ 3) := by ring
        _ = b ^ 2 * γ * (c ^ 2 * α * β) := by rw [hcβ3, heq1]; ring
        _ = c ^ 2 * β * (b ^ 2 * α * γ) := by ring
    refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
    · calc (b * γ + c * β) * (c * α - a * γ) - (c * α + a * γ) * (b * γ - c * β)
          = 2 * (c ^ 2 * α * β - a * b * γ ^ 2) := by ring
        _ = 0 := by rw [heq1, sub_self, mul_zero]
    · calc (b * γ + c * β) * (a * β - b * α) - (a * β + b * α) * (b * γ - c * β)
          = 2 * (a * c * β ^ 2 - b ^ 2 * α * γ) := by ring
        _ = 0 := by rw [heq2, sub_self, mul_zero]

/-- Solution count of the cross-ratio equations (`eq:theta`) in Subsection 4.1: for each nonzero
$(a, b, c, \gamma)$, there are $2$ solutions $(\alpha, \beta)$ with $b\gamma - c\beta \ne 0$ when
$(p - 3)$ is a quadratic residue modulo $p$, and $0$ otherwise. -/
theorem card_crossRatio_solutions (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {a b c γ : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hγ : γ ≠ 0) :
    ((Finset.univ.filter fun q : ZMod p × ZMod p ↦
      q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ b * γ - c * q.2 ≠ 0 ∧
        (b * γ + c * q.2) * (c * q.1 - a * γ) = (c * q.1 + a * γ) * (b * γ - c * q.2) ∧
        (b * γ + c * q.2) * (a * q.2 - b * q.1) = (a * q.2 + b * q.1) * (b * γ - c * q.2))).card =
      if legendreSym p ((p : ℤ) - 3) = 1 then 2 else 0 := by
  classical
  have hp : p.Prime := Fact.out; have h2 := two_ne_zero_zmod p hp2
  set r := b * γ * c⁻¹
  have hr : r ≠ 0 := mul_ne_zero (mul_ne_zero hb hγ) (inv_ne_zero hc)
  let S := Finset.univ.filter fun q : ZMod p × ZMod p ↦
    q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ b * γ - c * q.2 ≠ 0 ∧
      (b * γ + c * q.2) * (c * q.1 - a * γ) = (c * q.1 + a * γ) * (b * γ - c * q.2) ∧
      (b * γ + c * q.2) * (a * q.2 - b * q.1) = (a * q.2 + b * q.1) * (b * γ - c * q.2)
  have hS_iff : ∀ q : ZMod p × ZMod p, q ∈ S ↔
      q.2 ≠ r ∧ q.2 ^ 2 + r * q.2 + r ^ 2 = 0 ∧ q.1 = a * b * γ ^ 2 * c⁻¹ ^ 2 * q.2⁻¹ := by
    intro q; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdet_iff : b * γ - c * q.2 ≠ 0 ↔ q.2 ≠ r := by
      rw [ne_eq, ne_eq, not_iff_not, sub_eq_zero]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · calc q.2 = (c * q.2) * c⁻¹ := by rw [mul_comm c, mul_assoc, mul_inv_cancel₀ hc, mul_one]
          _ = r := by rw [← h]
      · calc b * γ = c * r := by dsimp [r]; rw [mul_comm c, mul_assoc, inv_mul_cancel₀ hc, mul_one]
          _ = c * q.2 := by rw [h]
    refine ⟨?_, ?_⟩
    · rintro ⟨hq1, hq2, hdet, hcr1, hcr2⟩
      obtain ⟨hα, hquad⟩ := (crossRatioProp_iff p hp2 ha hb hc hq1 hq2 hγ hdet).mp ⟨hcr1, hcr2⟩
      exact ⟨hdet_iff.mp hdet, hquad, hα⟩
    · rintro ⟨hqr, hquad, hα⟩
      have hq2 : q.2 ≠ 0 := fun h0 ↦ hr (sq_eq_zero_iff.mp (by rw [h0] at hquad; simpa using hquad))
      have hq1 : q.1 ≠ 0 := by
        rw [hα]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 hγ))
          (pow_ne_zero 2 (inv_ne_zero hc))) (inv_ne_zero hq2)
      obtain ⟨hcr1, hcr2⟩ :=
        (crossRatioProp_iff p hp2 ha hb hc hq1 hq2 hγ (hdet_iff.mpr hqr)).mpr ⟨hα, hquad⟩
      exact ⟨hq1, hq2, hdet_iff.mpr hqr, hcr1, hcr2⟩
  by_cases hp3 : p = 3
  · subst hp3
    rw [ite_eq_right_iff.mpr (fun h ↦ by simp at h), Finset.card_eq_zero]; ext q
    rw [hS_iff]; simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hqr, hquad, _⟩; apply hqr
    have hsq : (q.2 - r) ^ 2 = 0 := by
      have h3 : (3 : ZMod 3) = 0 := rfl
      calc (q.2 - r) ^ 2 = (q.2 ^ 2 + r * q.2 + r ^ 2) - (3 : ZMod 3) * r * q.2 := by ring
        _ = 0 := by rw [hquad, h3]; ring
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · have h3_ne : (3 : ZMod p) ≠ 0 := fun h3 ↦
      hp3 ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h3)).symm
    let R := {u : ZMod p | u ^ 2 = ((-3 : ℤ) : ZMod p)}.toFinset
    have hbij : S.card = R.card := by
      refine card_bij_of_retract S R (fun q ↦ (2 * q.2 + r) * r⁻¹)
        (fun u ↦ let β := (u * r - r) * 2⁻¹; (a * b * γ ^ 2 * c⁻¹ ^ 2 * β⁻¹, β))
        (fun q hq ↦ by
          obtain ⟨_, hquad, _⟩ := (hS_iff q).mp hq
          simp only [R, Set.mem_toFinset, Set.mem_ofPred_eq, Int.cast_neg, Int.cast_ofNat]
          calc ((2 * q.2 + r) * r⁻¹) ^ 2
              = (4 * (q.2 ^ 2 + r * q.2 + r ^ 2) - 3 * r ^ 2) * r⁻¹ ^ 2 := by ring
            _ = -3 * (r * r⁻¹) ^ 2 := by rw [hquad]; ring
            _ = -3 := by rw [mul_inv_cancel₀ hr]; ring)
        (fun q hq ↦ by
          obtain ⟨_, _, hα⟩ := (hS_iff q).mp hq
          have hβ : ((2 * q.2 + r) * r⁻¹ * r - r) * 2⁻¹ = q.2 := by
            calc ((2 * q.2 + r) * r⁻¹ * r - r) * 2⁻¹
                = (2 * q.2 * (r⁻¹ * r) + r * (r⁻¹ * r - 1)) * 2⁻¹ := by ring
              _ = q.2 := by rw [inv_mul_cancel₀ hr]; ring_nf; exact inv_mul_cancel_right₀ h2 q.2
          exact Prod.ext (by rw [hβ, hα]) hβ)
        (fun u hu ↦ by
          simp only [R, Set.mem_toFinset, Set.mem_ofPred_eq, Int.cast_neg, Int.cast_ofNat] at hu
          let β := (u * r - r) * 2⁻¹
          have h2sq : 4 * (2⁻¹ : ZMod p) ^ 2 = 1 := by
            calc 4 * (2⁻¹ : ZMod p) ^ 2 = (2 * 2⁻¹) ^ 2 := by ring
              _ = 1 := by rw [mul_inv_cancel₀ h2, one_pow]
          have hquad : β ^ 2 + r * β + r ^ 2 = 0 := by
            calc β ^ 2 + r * β + r ^ 2 = (u ^ 2 + 3) * r ^ 2 * 2⁻¹ ^ 2 +
                (u * r - r) * r * 2⁻¹ * (1 - 2 * 2⁻¹) + r ^ 2 * (1 - 4 * 2⁻¹ ^ 2) := by
                  dsimp [β]; ring
              _ = 0 := by rw [hu, mul_inv_cancel₀ h2, h2sq]; ring
          have hqr : β ≠ r := fun hβr ↦ (mul_eq_zero.mp (show (3 : ZMod p) * r ^ 2 = 0 by
            rw [hβr] at hquad; linear_combination hquad)).elim h3_ne (pow_ne_zero 2 hr)
          have hu_back : (2 * β + r) * r⁻¹ = u := by
            calc (2 * β + r) * r⁻¹
                = (u * r * (2 * 2⁻¹) + r * (1 - 2 * 2⁻¹)) * r⁻¹ := by dsimp [β]; ring
              _ = u := by rw [mul_inv_cancel₀ h2]; ring_nf; exact mul_inv_cancel_right₀ hr u
          exact ⟨(hS_iff _).mpr ⟨hqr, hquad, rfl⟩, hu_back⟩)
    have hleg_mod : legendreSym p ((p : ℤ) - 3) = legendreSym p (-3) := by
      rw [legendreSym.mod p ((p : ℤ) - 3), legendreSym.mod p (-3), Int.sub_emod_left]
    have hcard_R : (R.card : ℤ) = legendreSym p ((p : ℤ) - 3) + 1 := by
      rw [hleg_mod]; exact legendreSym.card_sqrts (p := p) hp2 (-3)
    have hm3_ne : ((-3 : ℤ) : ZMod p) ≠ 0 := by simpa using neg_ne_zero.mpr h3_ne
    rw [hbij]; split_ifs with hleg
    · omega
    · rcases legendreSym.eq_one_or_neg_one (p := p) hm3_ne with h1 | hm1
      · exact absurd (hleg_mod.trans h1) hleg
      · rw [hleg_mod, hm1] at hcard_R; omega

private def badTriple {p : ℕ} [Fact p.Prime] (a b c α β γ : ZMod p) : Prop :=
  (b * γ + c * β) * (a * γ - c * α) + (a * γ + c * α) * (b * γ - c * β) = 0 ∧
    (b * γ + c * β) * (a * β - b * α) - (a * β + b * α) * (b * γ - c * β) = 0 ∧
    (a * γ + c * α) * (a * β - b * α) + (a * β + b * α) * (a * γ - c * α) = 0

private theorem badTriple_fiber_card_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a b c α β γ : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hγ : γ ≠ 0)
    (hbad : badTriple a b c α β γ) :
    (fibRow3 p (a, b, c, α, β, γ)).card = 0 := by
  classical
  have h2 := two_ne_zero_zmod p hp2
  rw [fibRow3, Finset.card_eq_zero]; ext ⟨x, y, z⟩
  simp only [Finset.notMem_empty, iff_false, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨hp0, hd_ne⟩
  set p31 := b * γ + c * β; set p32 := a * γ + c * α; set p33 := a * β + b * α
  set d31 := b * γ - c * β; set d32 := a * γ - c * α; set d33 := a * β - b * α
  have hp31_ne : p31 ≠ 0 := by
    intro hp31_0
    have hd31_ne : d31 ≠ 0 := by
      have hs : p31 + d31 = 2 * b * γ := by dsimp [p31, d31]; ring
      rw [hp31_0, zero_add] at hs; exact hs ▸ mul_ne_zero (mul_ne_zero h2 hb) hγ
    rcases hbad with ⟨hb1, hb2, _⟩
    change p31 * d32 + p32 * d31 = 0 at hb1; change p31 * d33 - p33 * d31 = 0 at hb2
    rw [hp31_0, zero_mul, zero_add] at hb1; rw [hp31_0, zero_mul, zero_sub, neg_eq_zero] at hb2
    have hp32_0 := (mul_eq_zero.mp hb1).resolve_right hd31_ne
    have hp33_0 := (mul_eq_zero.mp hb2).resolve_right hd31_ne
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ha) hb) hγ
    calc 2 * a * b * γ = b * p32 + a * p31 - c * p33 := by dsimp [p31, p32, p33]; ring
      _ = 0 := by rw [hp31_0, hp32_0, hp33_0]; ring
  set lam := d31 * p31⁻¹
  have hlam1 : d31 = lam * p31 := by dsimp [lam]; rw [inv_mul_cancel_right₀ hp31_ne]
  have hlam2 : -d32 = lam * p32 := mul_right_cancel₀ hp31_ne
    (by calc -d32 * p31 = -(p31 * d32 + p32 * d31) + p32 * d31 := by ring
      _ = lam * p32 * p31 := by rw [hbad.1, hlam1]; ring)
  have hlam3 : d33 = lam * p33 := mul_right_cancel₀ hp31_ne
    (by calc d33 * p31 = (p31 * d33 - p33 * d31) + p33 * d31 := by ring
      _ = lam * p33 * p31 := by rw [hbad.2.1, hlam1]; ring)
  apply hd_ne
  calc a * (β * z - γ * y) - b * (α * z - γ * x) + c * (α * y - β * x)
      = d31 * x + (-d32) * y + d33 * z := by dsimp [d31, d32, d33]; ring
    _ = lam * (a * (β * z + γ * y) + b * (α * z + γ * x) + c * (α * y + β * x)) := by
          rw [hlam1, hlam2, hlam3]; dsimp [p31, p32, p33]; ring
    _ = 0 := by rw [hp0, mul_zero]

private theorem badTriple_fiber_card_eq_mul {p : ℕ} [Fact p.Prime]
    {a b c α β γ : ZMod p} (hnot : ¬ badTriple a b c α β γ) :
    (fibRow3 p (a, b, c, α, β, γ)).card = p * (p - 1) := by
  refine card_row3_fiber_of_minor_ne_zero a b c α β γ ?_
  by_contra hnone
  rw [not_or, not_or, not_ne_iff, not_ne_iff, not_ne_iff] at hnone
  rcases hnone with ⟨hm12, hm13, hm23⟩
  exact hnot ⟨by linear_combination -hm12, hm13, by linear_combination hm23⟩

/-- Cardinality of Stratum 7:
$p(p-1)^5(p^2 - 2p - 2)$ if $(p-3)$ is a quadratic residue modulo $p$, and $p^2(p-1)^5(p-2)$
otherwise. -/
theorem card_row1_three_row2_three_nz (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (row1_three_row2_three_nz p).card =
      if legendreSym p ((p : ℤ) - 3) = 1 then
        p * (p - 1) ^ 5 * (p ^ 2 - 2 * p - 2)
      else
        p ^ 2 * (p - 1) ^ 5 * (p - 2) := by
  classical
  have h2 := two_ne_zero_zmod p hp2
  have hp3 := three_le_of_odd_prime p hp2
  let U6 := nzZMod p ×ˢ (nzZMod p ×ˢ (nzZMod p ×ˢ (nzZMod p ×ˢ (nzZMod p ×ˢ nzZMod p))))
  have hU6_card : U6.card = (p - 1) ^ 6 := by
    simp only [U6, Finset.card_product, card_nzZMod]; ring
  let B6 := U6.filter fun t ↦ badTriple t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
  have hfib_sum : (∑ t ∈ U6, (fibRow3 p t).card) = (U6.card - B6.card) * (p * (p - 1)) := by
    have hcongr : ∀ t ∈ U6, (fibRow3 p t).card =
        if badTriple t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 then
          0 else p * (p - 1) := by
      intro t ht; simp only [U6, Finset.mem_product, mem_nzZMod] at ht
      rcases ht with ⟨ha, hb, _, _, _, hγ⟩
      split_ifs with hbad
      · exact badTriple_fiber_card_eq_zero hp2 ha hb hγ hbad
      · exact badTriple_fiber_card_eq_mul hbad
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, smul_eq_mul]
    congr 1
    exact Nat.eq_sub_of_add_eq' (Finset.card_filter_add_card_filter_not
      (fun t ↦ badTriple t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) (s := U6))
  rw [card_gl3_by_row12_fibers (row1_three_row2_three_nz p)
    (fun a b c α β γ ↦ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0)
    (fun M ↦ by
      simp only [row1_three_row2_three_nz, Finset.mem_filter, rowNzCount_eq_three_iff]; tauto)
    U6 (fun t ↦ by simp only [U6, Finset.mem_product, mem_nzZMod]), hfib_sum]
  let U4 := nzZMod p ×ˢ (nzZMod p ×ˢ (nzZMod p ×ˢ nzZMod p))
  have hU4 : U4.card = (p - 1) ^ 4 := by
    simp only [U4, Finset.card_product, card_nzZMod]; ring
  let B6_zero := B6.filter fun t ↦ t.2.1 * t.2.2.2.2.2 - t.2.2.1 * t.2.2.2.2.1 = 0
  let B6_nz := B6.filter fun t ↦ t.2.1 * t.2.2.2.2.2 - t.2.2.1 * t.2.2.2.2.1 ≠ 0
  have hB6_zero : B6_zero.card = (p - 1) ^ 4 := by
    rw [← hU4]
    refine card_bij_of_retract B6_zero U4
      (fun t ↦ (t.1, t.2.1, t.2.2.1, t.2.2.2.1 * t.1⁻¹))
      (fun q ↦ (q.1, q.2.1, q.2.2.1, q.1 * q.2.2.2, q.2.1 * q.2.2.2, q.2.2.1 * q.2.2.2))
      (fun t ht ↦ by
        rw [Finset.mem_filter, Finset.mem_filter] at ht
        simp only [U6, U4, Finset.mem_product, mem_nzZMod] at ht ⊢
        rcases ht with ⟨⟨⟨ha, hb, hc, hα, _, _⟩, _⟩, _⟩
        exact ⟨ha, hb, hc, mul_ne_zero hα (inv_ne_zero ha)⟩)
      (fun t ht ↦ by
        rw [Finset.mem_filter, Finset.mem_filter] at ht
        simp only [U6, Finset.mem_product, mem_nzZMod] at ht
        rcases ht with ⟨⟨⟨ha, hb, hc, _, _, hγ⟩, hbad⟩, hd31⟩
        have hp31 : t.2.1 * t.2.2.2.2.2 + t.2.2.1 * t.2.2.2.2.1 ≠ 0 := by
          have hs : (t.2.1 * t.2.2.2.2.2 + t.2.2.1 * t.2.2.2.2.1) +
              (t.2.1 * t.2.2.2.2.2 - t.2.2.1 * t.2.2.2.2.1) = 2 * t.2.1 * t.2.2.2.2.2 := by ring
          rw [hd31, add_zero] at hs; exact hs ▸ mul_ne_zero (mul_ne_zero h2 hb) hγ
        rcases hbad with ⟨hb1, hb2, _⟩
        rw [hd31, mul_zero, add_zero] at hb1; rw [hd31, mul_zero, sub_zero] at hb2
        have hd32 := sub_eq_zero.mp ((mul_eq_zero.mp hb1).resolve_left hp31)
        have hd33 := sub_eq_zero.mp ((mul_eq_zero.mp hb2).resolve_left hp31)
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))))
        · calc t.1 * (t.2.2.2.1 * t.1⁻¹) = t.2.2.2.1 * (t.1 * t.1⁻¹) := by ring
            _ = t.2.2.2.1 := by rw [mul_inv_cancel₀ ha, mul_one]
        · apply mul_left_cancel₀ ha
          calc t.1 * (t.2.1 * (t.2.2.2.1 * t.1⁻¹)) = t.2.1 * t.2.2.2.1 * (t.1 * t.1⁻¹) := by ring
            _ = t.1 * t.2.2.2.2.1 := by rw [mul_inv_cancel₀ ha, mul_one, ← hd33]
        · apply mul_left_cancel₀ ha
          calc t.1 * (t.2.2.1 * (t.2.2.2.1 * t.1⁻¹))
              = t.2.2.1 * t.2.2.2.1 * (t.1 * t.1⁻¹) := by ring
            _ = t.1 * t.2.2.2.2.2 := by rw [mul_inv_cancel₀ ha, mul_one, ← hd32])
      (fun q hq ↦ by
        simp only [U4, Finset.mem_product, mem_nzZMod] at hq
        rcases hq with ⟨ha, hb, hc, hs⟩
        refine ⟨?_, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))⟩
        · rw [Finset.mem_filter, Finset.mem_filter]
          simp only [U6, Finset.mem_product, mem_nzZMod, badTriple]
          exact ⟨⟨⟨ha, hb, hc, mul_ne_zero ha hs, mul_ne_zero hb hs, mul_ne_zero hc hs⟩,
            by ring, by ring, by ring⟩, by ring⟩
        · calc q.1 * q.2.2.2 * q.1⁻¹ = q.2.2.2 * (q.1 * q.1⁻¹) := by ring
            _ = q.2.2.2 := by rw [mul_inv_cancel₀ ha, mul_one])
  have hB6_nz : B6_nz.card = if legendreSym p ((p : ℤ) - 3) = 1 then 2 * (p - 1) ^ 4 else 0 := by
    let fibCR : (ZMod p × ZMod p × ZMod p × ZMod p) → Finset (ZMod p × ZMod p) := fun q ↦
      Finset.univ.filter fun αβ : ZMod p × ZMod p ↦
        αβ.1 ≠ 0 ∧ αβ.2 ≠ 0 ∧ q.2.1 * q.2.2.2 - q.2.2.1 * αβ.2 ≠ 0 ∧
          (q.2.1 * q.2.2.2 + q.2.2.1 * αβ.2) * (q.2.2.1 * αβ.1 - q.1 * q.2.2.2) =
            (q.2.2.1 * αβ.1 + q.1 * q.2.2.2) * (q.2.1 * q.2.2.2 - q.2.2.1 * αβ.2) ∧
          (q.2.1 * q.2.2.2 + q.2.2.1 * αβ.2) * (q.1 * αβ.2 - q.2.1 * αβ.1) =
            (q.1 * αβ.2 + q.2.1 * αβ.1) * (q.2.1 * q.2.2.2 - q.2.2.1 * αβ.2)
    have hbij : B6_nz.card = (U4.sigma fibCR).card := by
      refine card_bij_of_retract B6_nz (U4.sigma fibCR)
        (fun t ↦ ⟨(t.1, t.2.1, t.2.2.1, t.2.2.2.2.2), (t.2.2.2.1, t.2.2.2.2.1)⟩)
        (fun s ↦ (s.1.1, s.1.2.1, s.1.2.2.1, s.2.1, s.2.2, s.1.2.2.2))
        (fun t ht ↦ by
          rw [Finset.mem_filter, Finset.mem_filter] at ht
          simp only [U6, Finset.mem_product, mem_nzZMod, badTriple] at ht
          rcases ht with ⟨⟨⟨ha, hb, hc, hα, hβ, hγ⟩, hb1, hb2, _⟩, hd31⟩
          rw [Finset.mem_sigma]
          refine ⟨Finset.mem_product.mpr ⟨mem_nzZMod.mpr ha, Finset.mem_product.mpr
            ⟨mem_nzZMod.mpr hb, Finset.mem_product.mpr ⟨mem_nzZMod.mpr hc, mem_nzZMod.mpr hγ⟩⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα, hβ, hd31,
              sub_eq_zero.mp (by linear_combination -hb1), sub_eq_zero.mp hb2⟩⟩)
        (fun _ _ ↦ rfl)
        (fun s hs ↦ by
          rcases Finset.mem_sigma.mp hs with ⟨hq, hαβ⟩
          simp only [U4, Finset.mem_product, mem_nzZMod] at hq
          rcases hq with ⟨ha, hb, hc, hγ⟩
          simp only [fibCR, Finset.mem_filter, Finset.mem_univ, true_and] at hαβ
          rcases hαβ with ⟨hα, hβ, hd31, hcr1, hcr2⟩
          refine ⟨?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [U6, Finset.mem_product, mem_nzZMod, badTriple]
          refine ⟨⟨⟨ha, hb, hc, hα, hβ, hγ⟩, sub_eq_zero.mp (by linear_combination -hcr1),
            sub_eq_zero.mpr hcr2, ?_⟩, hd31⟩
          obtain ⟨hα_eq, hq2⟩ := (crossRatioProp_iff p hp2 ha hb hc hα hβ hγ hd31).mp ⟨hcr1, hcr2⟩
          set a := s.1.1; set b := s.1.2.1; set c := s.1.2.2.1; set γ := s.1.2.2.2; set β := s.2.2
          rw [hα_eq]
          have hβ3 : β ^ 3 - (b * γ * c⁻¹) ^ 3 = 0 := by
            calc β ^ 3 - (b * γ * c⁻¹) ^ 3 = (β - b * γ * c⁻¹) *
                (β ^ 2 + b * γ * c⁻¹ * β + (b * γ * c⁻¹) ^ 2) := by ring
              _ = 0 := by rw [hq2, mul_zero]
          calc (a * γ + c * (a * b * γ ^ 2 * c⁻¹ ^ 2 * β⁻¹)) *
                (a * β - b * (a * b * γ ^ 2 * c⁻¹ ^ 2 * β⁻¹)) +
              (a * β + b * (a * b * γ ^ 2 * c⁻¹ ^ 2 * β⁻¹)) *
                (a * γ - c * (a * b * γ ^ 2 * c⁻¹ ^ 2 * β⁻¹))
              = 2 * a ^ 2 * γ * β⁻¹ ^ 2 * (β ^ 3 - (b * γ * c⁻¹) ^ 3) *
                  (β * β⁻¹) ^ 2 * (c * c⁻¹) +
                2 * a ^ 2 * γ * β * (1 - (β * β⁻¹) ^ 2 * (c * c⁻¹)) +
                2 * a ^ 2 * b ^ 3 * γ ^ 4 * c⁻¹ ^ 3 * β⁻¹ ^ 2 *
                  (c * c⁻¹) * ((β * β⁻¹) ^ 2 - 1) -
                2 * a ^ 2 * γ * (c * c⁻¹) * β ^ 3 * β⁻¹ ^ 2 * ((β * β⁻¹) ^ 2 - 1) := by ring
            _ = 0 := by rw [hβ3, mul_inv_cancel₀ hβ, mul_inv_cancel₀ hc]; ring)
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl (fun q hq ↦ by
      simp only [U4, Finset.mem_product, mem_nzZMod] at hq
      rcases hq with ⟨ha, hb, hc, hγ⟩; exact card_crossRatio_solutions p hp2 ha hb hc hγ),
      Finset.sum_const, hU4, smul_eq_mul]
    split_ifs <;> ring
  have hB6 : B6.card = (p - 1) ^ 4 +
      if legendreSym p ((p : ℤ) - 3) = 1 then 2 * (p - 1) ^ 4 else 0 := by
    have hp := Finset.card_filter_add_card_filter_not
      (fun t ↦ t.2.1 * t.2.2.2.2.2 - t.2.2.1 * t.2.2.2.2.1 = 0) (s := B6)
    change B6_zero.card + B6_nz.card = B6.card at hp
    rw [← hp, hB6_zero, hB6_nz]
  rw [hB6, hU6_card]
  have hge : 2 * p + 2 ≤ p ^ 2 := by nlinarith
  split_ifs with hleg
  · have hsub : (p - 1) ^ 6 - ((p - 1) ^ 4 + 2 * (p - 1) ^ 4) =
        (p - 1) ^ 4 * (p ^ 2 - 2 * p - 2) := by
      refine Nat.sub_eq_of_eq_add ?_
      zify [show 1 ≤ p by omega, show 2 * p ≤ p ^ 2 by omega,
        show 2 ≤ p ^ 2 - 2 * p by omega]; ring
    rw [hsub]; ring
  · have hsub : (p - 1) ^ 6 - ((p - 1) ^ 4 + 0) = p * (p - 1) ^ 4 * (p - 2) := by
      refine Nat.sub_eq_of_eq_add ?_
      zify [show 1 ≤ p by omega, show 2 ≤ p by omega]; ring
    rw [hsub]; ring

/-- **Theorem 4** (`thm:th4`): for any odd prime $p$,
$$g(p, 0) = \begin{cases}
  p(p-1)^4[(p+1)^3 + 1] & \text{if } (p-3) \text{ is a quadratic residue modulo } p, \\
  p^2(p-1)^4(p^2 + 3p + 5) & \text{otherwise.}
\end{cases}$$ -/
theorem permCount_odd_prime_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    permCount p 0 =
      if legendreSym p ((p : ℤ) - 3) = 1 then
        p * (p - 1) ^ 4 * ((p + 1) ^ 3 + 1)
      else
        p ^ 2 * (p - 1) ^ 4 * (p ^ 2 + 3 * p + 5) := by
  have hp : p.Prime := Fact.out; have hp3 := three_le_of_odd_prime p hp2
  have hge : 2 * p + 2 ≤ p ^ 2 := by nlinarith
  rw [permCount_eq_sum_strata, card_row1_one_nz p hp2, card_row1_two_row2_one_nz p hp2,
    card_row1_two_row2_two_nz p hp2, card_row1_two_row2_three_nz p hp2,
    card_row1_three_row2_one_nz p hp2, card_row1_three_row2_two_nz p hp2,
    card_row1_three_row2_three_nz p hp2]
  split_ifs with hleg
  · zify [show 1 ≤ p by omega, show 2 * p ≤ p ^ 2 by omega,
      show 2 ≤ p ^ 2 - 2 * p by omega]; ring
  · zify [show 1 ≤ p by omega, show 2 ≤ p by omega]; ring

end Papers.arxiv_2105_03602
