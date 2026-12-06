module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xenia Fisenko, Sotiris Konstantinou-Rizos,
   Pavlos Xenitidis, "A discrete Darboux-Lax scheme for integrable difference equations",
   arXiv:2109.10372 (v1), https://arxiv.org/abs/2109.10372, DOI:
   https://doi.org/10.1016/j.chaos.2022.112059. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10372.DiscreteDarbouxLax
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Adler-Yamilov System and Linear Darboux Spectral Expansion

Formalization of Section 4 (introductory part) and Subsection 4.1 (Darboux-Lax scheme and
spectral expansion Eq. (17)–Eq. (25)) of Fisenko, Konstantinou-Rizos,
and Xenitidis (`arXiv:2109.10372v1`).

## Main declarations

- `Papers.arxiv_2109_10372.mat2`: explicit `2 × 2` matrix constructor over any type.
- `Papers.arxiv_2109_10372.IsAdlerYamilovNondeg`,
  `Papers.arxiv_2109_10372.IsAdlerYamilovSolution`: the Adler-Yamilov system Eq. (14) on `ℤ × ℤ`.
- `Papers.arxiv_2109_10372.ayLaxL1`, `Papers.arxiv_2109_10372.ayLaxL2`,
  `Papers.arxiv_2109_10372.ayLaxMatrix`, `Papers.arxiv_2109_10372.ayLaxPair`: the `2 × 2`
  spectral Lax pair Eq. (15) and its determinant `λ + a`.
- `Papers.arxiv_2109_10372.ayLaxPair_compatibility_iff_solution`,
  `Papers.arxiv_2109_10372.ayLaxPair_commutator_poly`: equivalence between zero-curvature
  compatibility Eq. (4) and the Adler-Yamilov system Eq. (14), and polynomiality in `λ`.
- `Papers.arxiv_2109_10372.ay_linear_darboux_coeff_equations`,
  `Papers.arxiv_2109_10372.ay_linear_darboux_coeff_equations_of_covariance`,
  `Papers.arxiv_2109_10372.ay_det_B_4_linear_coeff_const`: spectral-parameter expansion
  deriving Eq. (18), Eq. (19), Eq. (20), Eq. (22), corrected Eq. (23), and Eq. (24) from
  Eq. (17).
- `Papers.arxiv_2109_10372.ay_det_B_3a_printed_sign_counterexample`: real counterexample to the
  printed `+` signs in Eq. (23).

## Source correspondence

- `FKX_2021.tex` (`arXiv:2109.10372v1`), Section 4 and Subsection 4.1:
  Eq. (14), Eq. (15), Eq. (17), and Eq. (18)–Eq. (25).

## Formalization Notes

In Eq. (23) (Subsection 4.1, lines 337–338), the printed `+` signs inside
`p_{10} + p_{00}(α + p_{00} q_{10})`, `p̃_{10} + p̃_{00}(α + p̃_{00} q̃_{10})`,
`p_{01} + p_{00}(β + p_{00} q_{01})`, and `p̃_{01} + p̃_{00}(β + p̃_{00} q̃_{01})` should be `-`
signs; see `ay_linear_darboux_coeff_equations` and `ay_det_B_3a_printed_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2109_10372

section Mat2Helpers

variable {R : Type*}

/-- Construct a `2 × 2` matrix from its four entries `a, b, c, d`. -/
@[expose, nolint defsWithUnderscore]
def mat2 (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => a
    | ⟨0, _⟩, ⟨1, _⟩ => b
    | ⟨1, _⟩, ⟨0, _⟩ => c
    | ⟨1, _⟩, ⟨1, _⟩ => d

@[simp]
theorem mat2_zero_zero (a b c d : R) : mat2 a b c d 0 0 = a :=
  rfl

@[simp]
theorem mat2_zero_one (a b c d : R) : mat2 a b c d 0 1 = b :=
  rfl

@[simp]
theorem mat2_one_zero (a b c d : R) : mat2 a b c d 1 0 = c :=
  rfl

@[simp]
theorem mat2_one_one (a b c d : R) : mat2 a b c d 1 1 = d :=
  rfl

/-- Entrywise characterization of equality for `2 × 2` matrices built via `mat2`. -/
theorem mat2_eq_iff (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ = mat2 a₂ b₂ c₂ d₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨ha, hb, hc, hd⟩ ↦ by subst ha hb hc hd; rfl⟩
  · exact congrFun (congrFun h 0) 0
  · exact congrFun (congrFun h 0) 1
  · exact congrFun (congrFun h 1) 0
  · exact congrFun (congrFun h 1) 1

@[simp]
theorem mat2_add [Add R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ + mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mat2_smul [SMul R R] (s a b c d : R) :
    s • mat2 a b c d = mat2 (s • a) (s • b) (s • c) (s • d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mat2_mul [NonUnitalNonAssocSemiring R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
           (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mat2]

theorem mat2_one [Zero R] [One R] : (1 : Matrix (Fin 2) (Fin 2) R) = mat2 1 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem mat2_det [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

end Mat2Helpers

section AdlerYamilovSystem

variable {𝕜 : Type*} [Field 𝕜]

/-- Nondegeneracy condition `1 + p_{00} q_{11} ≠ 0` ensuring the rational terms in the
Adler-Yamilov system Eq. (14) have nonvanishing denominators on every lattice quadrilateral. -/
@[expose, nolint defsWithUnderscore]
def IsAdlerYamilovNondeg (p q : ℤ × ℤ → 𝕜) : Prop :=
  ∀ n m : ℤ, 1 + p (n, m) * q (n + 1, m + 1) ≠ 0

/-- Eq. (14): a pair of lattice fields `(p, q)` on `ℤ × ℤ` solves the
Adler-Yamilov system with parameters `(α, β)` when `1 + p_{00} q_{11} ≠ 0` and
`p_{10} - p_{01} - ((α - β) / (1 + p_{00} q_{11})) p_{00} = 0`,
`q_{10} - q_{01} + ((α - β) / (1 + p_{00} q_{11})) q_{11} = 0` hold at all `(n, m)`. -/
@[expose, nolint defsWithUnderscore]
def IsAdlerYamilovSolution (α β : 𝕜) (p q : ℤ × ℤ → 𝕜) : Prop :=
  IsAdlerYamilovNondeg p q ∧
  (∀ n m : ℤ,
    p (n + 1, m) - p (n, m + 1) - (α - β) / (1 + p (n, m) * q (n + 1, m + 1)) * p (n, m) = 0) ∧
  (∀ n m : ℤ,
    q (n + 1, m) - q (n, m + 1) +
      (α - β) / (1 + p (n, m) * q (n + 1, m + 1)) * q (n + 1, m + 1) = 0)

/-- Constant spectral coefficient matrix `L⁽¹⁾ = diag(1, 0)` of the Adler-Yamilov Lax pair
Eq. (15). -/
@[expose, nolint defsWithUnderscore]
def ayLaxL1 : Matrix (Fin 2) (Fin 2) 𝕜 :=
  mat2 1 0 0 0

/-- Field-dependent matrix `L⁽²⁾(f, g; a)` of the Adler-Yamilov Lax pair Eq. (15). -/
@[expose, nolint defsWithUnderscore]
def ayLaxL2 (f g a : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  mat2 (a + f * g) f g 1

/-- Adler-Yamilov Lax matrix `L(f, g; a, λ) = λ L⁽¹⁾ + L⁽²⁾(f, g; a)` from Section 4
(lines 255-263). -/
@[expose, nolint defsWithUnderscore]
def ayLaxMatrix (f g a lam : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  lam • ayLaxL1 + ayLaxL2 f g a

theorem ayLaxMatrix_eq (f g a lam : 𝕜) :
    ayLaxMatrix f g a lam = mat2 (lam + a + f * g) f g 1 := by
  simp only [ayLaxMatrix, ayLaxL1, ayLaxL2, mat2_smul, smul_eq_mul, mul_one, mul_zero,
    mat2_add]
  rw [mat2_eq_iff]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Determinant of the Adler-Yamilov Lax matrix: `det L(f, g; a, λ) = λ + a`, which is independent
of the lattice fields `(f, g)` (Section 2, line 137). -/
@[simp]
theorem ayLaxMatrix_det (f g a lam : 𝕜) :
    (ayLaxMatrix f g a lam).det = lam + a := by
  rw [ayLaxMatrix_eq, mat2_det]
  ring

/-- The Adler-Yamilov discrete Lax pair Eq. (15) with spatial parameter `α` and
second-direction parameter `β`. -/
@[expose, nolint defsWithUnderscore]
def ayLaxPair (α β : 𝕜) : DiscreteLaxPair 𝕜 (𝕜 × 𝕜) 2 where
  L u v lam := ayLaxMatrix u.1 v.2 α lam
  M u v lam := ayLaxMatrix u.1 v.2 β lam

/-- Lax representation theorem for Eq. (14) and Eq. (15): under nondegeneracy
`1 + p_{00} q_{11} ≠ 0`, the discrete zero-curvature compatibility condition Eq. (4) holds for
all `λ ∈ 𝕜` if and only if `(p, q)` solves the Adler-Yamilov system Eq. (14). -/
theorem ayLaxPair_compatibility_iff_solution (α β : 𝕜) (p q : ℤ × ℤ → 𝕜)
    (hnd : IsAdlerYamilovNondeg p q) :
    (ayLaxPair α β).SatisfiesCompatibility (fun x ↦ (p x, q x)) ↔
      IsAdlerYamilovSolution α β p q := by
  constructor
  · intro hcomp
    refine ⟨hnd, fun n m ↦ ?_, fun n m ↦ ?_⟩
    · have h0 := hcomp 0 n m
      simp only [ayLaxPair, ayLaxMatrix_eq, zero_add, mat2_mul, mat2_eq_iff] at h0
      rcases h0 with ⟨_, h12, _, _⟩
      have hd : 1 + p (n, m) * q (n + 1, m + 1) ≠ 0 := hnd n m
      rw [sub_eq_zero]
      field_simp [hd]
      linear_combination -h12
    · have h0 := hcomp 0 n m
      simp only [ayLaxPair, ayLaxMatrix_eq, zero_add, mat2_mul, mat2_eq_iff] at h0
      rcases h0 with ⟨_, _, h21, _⟩
      have hd : 1 + p (n, m) * q (n + 1, m + 1) ≠ 0 := hnd n m
      rw [add_eq_zero_iff_eq_neg]
      field_simp [hd]
      linear_combination -h21
  · rintro ⟨_, hp, hq⟩ lam n m
    have hd : 1 + p (n, m) * q (n + 1, m + 1) ≠ 0 := hnd n m
    have hp10 : p (n + 1, m) =
        p (n, m + 1) + (α - β) / (1 + p (n, m) * q (n + 1, m + 1)) * p (n, m) := by
      linear_combination hp n m
    have hq10 : q (n + 1, m) =
        q (n, m + 1) - (α - β) / (1 + p (n, m) * q (n + 1, m + 1)) * q (n + 1, m + 1) := by
      linear_combination hq n m
    have hdenP :
        p (n + 1, m) * (1 + p (n, m) * q (n + 1, m + 1)) =
          p (n, m + 1) * (1 + p (n, m) * q (n + 1, m + 1)) + (α - β) * p (n, m) := by
      rw [hp10, add_mul, mul_comm ((α - β) / (1 + p (n, m) * q (n + 1, m + 1))),
        mul_assoc, div_mul_cancel₀ _ hd, mul_comm (p (n, m)) (α - β)]
    have hdenQ :
        q (n + 1, m) * (1 + p (n, m) * q (n + 1, m + 1)) =
          q (n, m + 1) * (1 + p (n, m) * q (n + 1, m + 1)) - (α - β) * q (n + 1, m + 1) := by
      rw [hq10, sub_mul, mul_comm ((α - β) / (1 + p (n, m) * q (n + 1, m + 1))),
        mul_assoc, div_mul_cancel₀ _ hd, mul_comm (q (n + 1, m + 1)) (α - β)]
    simp only [ayLaxPair, ayLaxMatrix_eq, mat2_mul, mat2_eq_iff]
    refine ⟨?_, ?_, ?_, trivial⟩
    · have hmul :
          ((lam + β + p (n + 1, m) * q (n + 1, m + 1)) *
              (lam + α + p (n, m) * q (n + 1, m)) +
              p (n + 1, m) * q (n + 1, m)) * (1 + p (n, m) * q (n + 1, m + 1)) =
          (lam + β) * (lam + α) * (1 + p (n, m) * q (n + 1, m + 1)) +
            (lam + β) * p (n, m) * (q (n + 1, m) * (1 + p (n, m) * q (n + 1, m + 1))) +
            (lam + α) * q (n + 1, m + 1) *
              (p (n + 1, m) * (1 + p (n, m) * q (n + 1, m + 1))) +
            (p (n + 1, m) * (1 + p (n, m) * q (n + 1, m + 1))) *
              (q (n + 1, m) * (1 + p (n, m) * q (n + 1, m + 1))) := by
        ring
      have h11 :
          ((lam + α + p (n, m + 1) * q (n + 1, m + 1)) * (lam + β + p (n, m) * q (n, m + 1)) +
              p (n, m + 1) * q (n, m + 1)) * (1 + p (n, m) * q (n + 1, m + 1)) =
          ((lam + β + p (n + 1, m) * q (n + 1, m + 1)) *
              (lam + α + p (n, m) * q (n + 1, m)) +
              p (n + 1, m) * q (n + 1, m)) * (1 + p (n, m) * q (n + 1, m + 1)) := by
        rw [hmul, hdenP, hdenQ]
        ring
      exact mul_right_cancel₀ hd h11
    · have h12 :
          ((lam + α + p (n, m + 1) * q (n + 1, m + 1)) * p (n, m) + p (n, m + 1) * 1) *
              (1 + p (n, m) * q (n + 1, m + 1)) =
          ((lam + β + p (n + 1, m) * q (n + 1, m + 1)) * p (n, m) + p (n + 1, m) * 1) *
              (1 + p (n, m) * q (n + 1, m + 1)) := by
        have hstep :
            ((lam + β + p (n + 1, m) * q (n + 1, m + 1)) * p (n, m) + p (n + 1, m) * 1) *
                (1 + p (n, m) * q (n + 1, m + 1)) =
              (lam + β) * p (n, m) * (1 + p (n, m) * q (n + 1, m + 1)) +
                (1 + p (n, m) * q (n + 1, m + 1)) *
                  (p (n + 1, m) * (1 + p (n, m) * q (n + 1, m + 1))) := by
          ring
        rw [hstep, hdenP]
        ring
      exact mul_right_cancel₀ hd h12
    · have h21 :
          (q (n + 1, m + 1) * (lam + β + p (n, m) * q (n, m + 1)) + 1 * q (n, m + 1)) *
              (1 + p (n, m) * q (n + 1, m + 1)) =
          (q (n + 1, m + 1) * (lam + α + p (n, m) * q (n + 1, m)) + 1 * q (n + 1, m)) *
              (1 + p (n, m) * q (n + 1, m + 1)) := by
        have hstep :
            (q (n + 1, m + 1) * (lam + α + p (n, m) * q (n + 1, m)) + 1 * q (n + 1, m)) *
                (1 + p (n, m) * q (n + 1, m + 1)) =
              q (n + 1, m + 1) * (lam + α) * (1 + p (n, m) * q (n + 1, m + 1)) +
                (1 + p (n, m) * q (n + 1, m + 1)) *
                  (q (n + 1, m) * (1 + p (n, m) * q (n + 1, m + 1))) := by
          ring
        rw [hstep, hdenQ]
        ring
      exact mul_right_cancel₀ hd h21

/-- Each matrix entry of the Adler-Yamilov zero-curvature commutator is polynomial in the
spectral parameter `λ`. -/
theorem ayLaxPair_commutator_poly (α β : 𝕜) (f : ℤ × ℤ → 𝕜 × 𝕜) (n m : ℤ) (i j : Fin 2) :
    ∃ P : Polynomial 𝕜, ∀ lam : 𝕜,
      ((ayLaxPair α β).L (f (n, m + 1)) (f (n + 1, m + 1)) lam *
          (ayLaxPair α β).M (f (n, m)) (f (n, m + 1)) lam -
        (ayLaxPair α β).M (f (n + 1, m)) (f (n + 1, m + 1)) lam *
          (ayLaxPair α β).L (f (n, m)) (f (n + 1, m)) lam) i j = P.eval lam := by
  fin_cases i <;> fin_cases j
  · refine ⟨Polynomial.C
        ((α + (f (n, m + 1)).1 * (f (n + 1, m + 1)).2) * (β + (f (n, m)).1 * (f (n, m + 1)).2) +
          (f (n, m + 1)).1 * (f (n, m + 1)).2 -
          ((β + (f (n + 1, m)).1 * (f (n + 1, m + 1)).2) * (α + (f (n, m)).1 * (f (n + 1, m)).2) +
            (f (n + 1, m)).1 * (f (n + 1, m)).2)) +
        Polynomial.C
          ((α + (f (n, m + 1)).1 * (f (n + 1, m + 1)).2) + (β + (f (n, m)).1 * (f (n, m + 1)).2) -
            ((β + (f (n + 1, m)).1 * (f (n + 1, m + 1)).2) +
              (α + (f (n, m)).1 * (f (n + 1, m)).2))) *
          Polynomial.X, fun lam ↦ ?_⟩
    simp only [ayLaxPair, ayLaxMatrix_eq, Matrix.sub_apply,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [mat2_mul, mat2_mul]
    dsimp only [mat2, Matrix.of_apply]
    ring
  · refine ⟨Polynomial.C
        ((α + (f (n, m + 1)).1 * (f (n + 1, m + 1)).2) * (f (n, m)).1 + (f (n, m + 1)).1 -
          ((β + (f (n + 1, m)).1 * (f (n + 1, m + 1)).2) * (f (n, m)).1 + (f (n + 1, m)).1)),
      fun lam ↦ ?_⟩
    simp only [ayLaxPair, ayLaxMatrix_eq, Matrix.sub_apply, Polynomial.eval_C]
    rw [mat2_mul, mat2_mul]
    dsimp only [mat2, Matrix.of_apply]
    ring
  · refine ⟨Polynomial.C
        ((f (n + 1, m + 1)).2 * (β + (f (n, m)).1 * (f (n, m + 1)).2) + (f (n, m + 1)).2 -
          ((f (n + 1, m + 1)).2 * (α + (f (n, m)).1 * (f (n + 1, m)).2) + (f (n + 1, m)).2)),
      fun lam ↦ ?_⟩
    simp only [ayLaxPair, ayLaxMatrix_eq, Matrix.sub_apply, Polynomial.eval_C]
    rw [mat2_mul, mat2_mul]
    dsimp only [mat2, Matrix.of_apply]
    ring
  · refine ⟨Polynomial.C
        ((f (n + 1, m + 1)).2 * (f (n, m)).1 + 1 - ((f (n + 1, m + 1)).2 * (f (n, m)).1 + 1)),
      fun lam ↦ ?_⟩
    simp only [ayLaxPair, ayLaxMatrix_eq, Matrix.sub_apply, Polynomial.eval_C]
    rw [mat2_mul, mat2_mul]
    dsimp only [mat2, Matrix.of_apply]
    ring

end AdlerYamilovSystem

section LinearDarbouxAnsatz

variable {𝕜 : Type*} [Field 𝕜]

omit [Field 𝕜] in
private theorem lattice_const_of_diff_zero (f : ℤ × ℤ → 𝕜)
    (hn : ∀ n m : ℤ, f (n + 1, m) = f (n, m))
    (hm : ∀ n m : ℤ, f (n, m + 1) = f (n, m)) (n m : ℤ) :
    f (n, m) = f (0, 0) := by
  have hN : ∀ i : ℤ, f (i, m) = f (0, m) := by
    intro i
    induction i using Int.induction_on with
    | zero => rfl
    | succ a ih => rw [hn, ih]
    | pred a ih =>
      have ha : (-a : ℤ) = (-a - 1) + 1 := by ring
      have hs := hn (-a - 1) m
      rw [← ha] at hs
      exact hs.symm.trans ih
  have hM : ∀ j : ℤ, f (0, j) = f (0, 0) := by
    intro j
    induction j using Int.induction_on with
    | zero => rfl
    | succ a ih => rw [hm, ih]
    | pred a ih =>
      have ha : (-a : ℤ) = (-a - 1) + 1 := by ring
      have hs := hm 0 (-a - 1)
      rw [← ha] at hs
      exact hs.symm.trans ih
  exact (hN n).trans (hM m)

/-- Spectral-parameter polynomial coefficient extraction from the linear-in-`λ` Darboux
determining equations Eq. (17) (Subsection 4.1, lines 292-363): over any field `𝕜`
with `2 ≠ 0` (so three spectral points `λ = 0, 1, -1` separate quadratic polynomials), if
`B(λ) = λ B⁽¹⁾ + B⁽⁰⁾` satisfies Eq. (17) for all `λ ∈ 𝕜`, then
1. `f⁽²⁾ = f⁽³⁾ = 0`, `f⁽¹⁾ = c₁`, `f⁽⁴⁾ = c₂` are lattice constants (Eq. (18), Eq. (19)),
2. `g⁽²⁾ = c₁ p - c₂ p̃` and `g⁽³⁾ = c₁ q̃ - c₂ q` (Eq. (19)),
3. `(𝒮 - 1)(g⁽¹⁾) = c₁(p̃_{00} q̃_{10} - p_{00} q_{10})` and
   `(𝒯 - 1)(g⁽¹⁾) = c₁(p̃_{00} q̃_{01} - p_{00} q_{01})` (Eq. (20)),
4. `(𝒮 - 1)(g⁽⁴⁾) = c₂(p_{00} q_{10} - p̃_{00} q̃_{10})` and
   `(𝒯 - 1)(g⁽⁴⁾) = c₂(p_{00} q_{01} - p̃_{00} q̃_{01})` (Eq. (22)),
5. the corrected algebraic and difference relations for Eq. (23) hold (with `-` in
   place of the printed `+` before `p_{00}(α + p_{00} q_{10})`, `p̃_{00}(α + p̃_{00} q̃_{10})`,
   `p_{00}(β + p_{00} q_{01})`, and `p̃_{00}(β + p̃_{00} q̃_{01})`), and
6. the determinant expansion Eq. (24) holds. -/
theorem ay_linear_darboux_coeff_equations [NeZero (2 : 𝕜)] (α β : 𝕜)
    (p q ptilde qtilde f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : ℤ × ℤ → 𝕜)
    (hdetN : ∀ (lam : 𝕜) (n m : ℤ),
      ayLaxMatrix (ptilde (n, m)) (qtilde (n + 1, m)) α lam *
        linearDarbouxMatrix (mat2 (f₁ (n, m)) (f₂ (n, m)) (f₃ (n, m)) (f₄ (n, m)))
          (mat2 (g₁ (n, m)) (g₂ (n, m)) (g₃ (n, m)) (g₄ (n, m))) lam =
      linearDarbouxMatrix (mat2 (f₁ (n + 1, m)) (f₂ (n + 1, m)) (f₃ (n + 1, m)) (f₄ (n + 1, m)))
        (mat2 (g₁ (n + 1, m)) (g₂ (n + 1, m)) (g₃ (n + 1, m)) (g₄ (n + 1, m))) lam *
        ayLaxMatrix (p (n, m)) (q (n + 1, m)) α lam)
    (hdetM : ∀ (lam : 𝕜) (n m : ℤ),
      ayLaxMatrix (ptilde (n, m)) (qtilde (n, m + 1)) β lam *
        linearDarbouxMatrix (mat2 (f₁ (n, m)) (f₂ (n, m)) (f₃ (n, m)) (f₄ (n, m)))
          (mat2 (g₁ (n, m)) (g₂ (n, m)) (g₃ (n, m)) (g₄ (n, m))) lam =
      linearDarbouxMatrix (mat2 (f₁ (n, m + 1)) (f₂ (n, m + 1)) (f₃ (n, m + 1)) (f₄ (n, m + 1)))
        (mat2 (g₁ (n, m + 1)) (g₂ (n, m + 1)) (g₃ (n, m + 1)) (g₄ (n, m + 1))) lam *
        ayLaxMatrix (p (n, m)) (q (n, m + 1)) β lam) :
    let c₁ := f₁ (0, 0)
    let c₂ := f₄ (0, 0)
    (∀ n m : ℤ, f₁ (n, m) = c₁ ∧ f₂ (n, m) = 0 ∧ f₃ (n, m) = 0 ∧ f₄ (n, m) = c₂) ∧
    (∀ n m : ℤ,
      g₂ (n, m) = c₁ * p (n, m) - c₂ * ptilde (n, m) ∧
      g₃ (n, m) = c₁ * qtilde (n, m) - c₂ * q (n, m)) ∧
    (∀ n m : ℤ,
      diffN g₁ (n, m) = c₁ * (ptilde (n, m) * qtilde (n + 1, m) - p (n, m) * q (n + 1, m)) ∧
      diffM g₁ (n, m) = c₁ * (ptilde (n, m) * qtilde (n, m + 1) - p (n, m) * q (n, m + 1))) ∧
    (∀ n m : ℤ,
      diffN g₄ (n, m) = c₂ * (p (n, m) * q (n + 1, m) - ptilde (n, m) * qtilde (n + 1, m)) ∧
      diffM g₄ (n, m) = c₂ * (p (n, m) * q (n, m + 1) - ptilde (n, m) * qtilde (n, m + 1))) ∧
    (∀ n m : ℤ,
      c₁ * (p (n + 1, m) - p (n, m) * (α + p (n, m) * q (n + 1, m))) -
        c₂ * (ptilde (n + 1, m) - ptilde (n, m) * (α + ptilde (n, m) * qtilde (n + 1, m))) =
        g₄ (n, m) * ptilde (n, m) - g₁ (n, m) * p (n, m) ∧
      c₁ * (p (n, m + 1) - p (n, m) * (β + p (n, m) * q (n, m + 1))) -
        c₂ * (ptilde (n, m + 1) - ptilde (n, m) * (β + ptilde (n, m) * qtilde (n, m + 1))) =
        g₄ (n, m) * ptilde (n, m) - g₁ (n, m) * p (n, m) ∧
      qtilde (n + 1, m) * (c₁ * (α + p (n, m) * q (n + 1, m)) -
          c₂ * ptilde (n, m) * q (n + 1, m) - g₁ (n, m)) =
        c₁ * qtilde (n, m) - c₂ * (q (n, m) - α * q (n + 1, m)) - g₄ (n, m) * q (n + 1, m) ∧
      qtilde (n, m + 1) * (c₁ * (β + p (n, m) * q (n, m + 1)) -
          c₂ * ptilde (n, m) * q (n, m + 1) - g₁ (n, m)) =
        c₁ * qtilde (n, m) - c₂ * (q (n, m) - β * q (n, m + 1)) - g₄ (n, m) * q (n, m + 1)) ∧
    (∀ (lam : 𝕜) (n m : ℤ),
      (linearDarbouxMatrix (mat2 (f₁ (n, m)) (f₂ (n, m)) (f₃ (n, m)) (f₄ (n, m)))
        (mat2 (g₁ (n, m)) (g₂ (n, m)) (g₃ (n, m)) (g₄ (n, m))) lam).det =
      c₁ * c₂ * lam ^ 2 + (c₂ * g₁ (n, m) + c₁ * g₄ (n, m)) * lam +
        (g₁ (n, m) * g₄ (n, m) -
          (c₁ * p (n, m) - c₂ * ptilde (n, m)) * (c₁ * qtilde (n, m) - c₂ * q (n, m)))) := by
  have h2 : (2 : 𝕜) ≠ 0 := NeZero.ne 2
  have evalN : ∀ (lam : 𝕜) (n m : ℤ),
      (lam + α + ptilde (n, m) * qtilde (n + 1, m)) * (lam * f₁ (n, m) + g₁ (n, m)) +
        ptilde (n, m) * (lam * f₃ (n, m) + g₃ (n, m)) =
      (lam * f₁ (n + 1, m) + g₁ (n + 1, m)) * (lam + α + p (n, m) * q (n + 1, m)) +
        (lam * f₂ (n + 1, m) + g₂ (n + 1, m)) * q (n + 1, m) ∧
      (lam + α + ptilde (n, m) * qtilde (n + 1, m)) * (lam * f₂ (n, m) + g₂ (n, m)) +
        ptilde (n, m) * (lam * f₄ (n, m) + g₄ (n, m)) =
      (lam * f₁ (n + 1, m) + g₁ (n + 1, m)) * p (n, m) +
        (lam * f₂ (n + 1, m) + g₂ (n + 1, m)) ∧
      qtilde (n + 1, m) * (lam * f₁ (n, m) + g₁ (n, m)) + (lam * f₃ (n, m) + g₃ (n, m)) =
      (lam * f₃ (n + 1, m) + g₃ (n + 1, m)) * (lam + α + p (n, m) * q (n + 1, m)) +
        (lam * f₄ (n + 1, m) + g₄ (n + 1, m)) * q (n + 1, m) ∧
      qtilde (n + 1, m) * (lam * f₂ (n, m) + g₂ (n, m)) + (lam * f₄ (n, m) + g₄ (n, m)) =
      (lam * f₃ (n + 1, m) + g₃ (n + 1, m)) * p (n, m) +
        (lam * f₄ (n + 1, m) + g₄ (n + 1, m)) := by
    intro lam n m
    have h := hdetN lam n m
    simp only [ayLaxMatrix_eq, linearDarbouxMatrix_apply, mat2_smul, smul_eq_mul, mat2_add,
      mat2_mul, mat2_eq_iff, one_mul, mul_one] at h
    exact h
  have evalM : ∀ (lam : 𝕜) (n m : ℤ),
      (lam + β + ptilde (n, m) * qtilde (n, m + 1)) * (lam * f₁ (n, m) + g₁ (n, m)) +
        ptilde (n, m) * (lam * f₃ (n, m) + g₃ (n, m)) =
      (lam * f₁ (n, m + 1) + g₁ (n, m + 1)) * (lam + β + p (n, m) * q (n, m + 1)) +
        (lam * f₂ (n, m + 1) + g₂ (n, m + 1)) * q (n, m + 1) ∧
      (lam + β + ptilde (n, m) * qtilde (n, m + 1)) * (lam * f₂ (n, m) + g₂ (n, m)) +
        ptilde (n, m) * (lam * f₄ (n, m) + g₄ (n, m)) =
      (lam * f₁ (n, m + 1) + g₁ (n, m + 1)) * p (n, m) +
        (lam * f₂ (n, m + 1) + g₂ (n, m + 1)) ∧
      qtilde (n, m + 1) * (lam * f₁ (n, m) + g₁ (n, m)) + (lam * f₃ (n, m) + g₃ (n, m)) =
      (lam * f₃ (n, m + 1) + g₃ (n, m + 1)) * (lam + β + p (n, m) * q (n, m + 1)) +
        (lam * f₄ (n, m + 1) + g₄ (n, m + 1)) * q (n, m + 1) ∧
      qtilde (n, m + 1) * (lam * f₂ (n, m) + g₂ (n, m)) + (lam * f₄ (n, m) + g₄ (n, m)) =
      (lam * f₃ (n, m + 1) + g₃ (n, m + 1)) * p (n, m) +
        (lam * f₄ (n, m + 1) + g₄ (n, m + 1)) := by
    intro lam n m
    have h := hdetM lam n m
    simp only [ayLaxMatrix_eq, linearDarbouxMatrix_apply, mat2_smul, smul_eq_mul, mat2_add,
      mat2_mul, mat2_eq_iff, one_mul, mul_one] at h
    exact h
  have hf2 : ∀ n m : ℤ, f₂ (n, m) = 0 := by
    intro n m
    have e0 := (evalN 0 n m).2.1
    have e1 := (evalN 1 n m).2.1
    have em1 := (evalN (-1) n m).2.1
    have hquad : 2 * f₂ (n, m) = 0 := by linear_combination e1 + em1 - 2 * e0
    exact (mul_eq_zero.mp hquad).resolve_left h2
  have hf3_shift : ∀ n m : ℤ, f₃ (n + 1, m) = 0 := by
    intro n m
    have e0 := (evalN 0 n m).2.2.1
    have e1 := (evalN 1 n m).2.2.1
    have em1 := (evalN (-1) n m).2.2.1
    have hquad : 2 * f₃ (n + 1, m) = 0 := by linear_combination -(e1 + em1 - 2 * e0)
    exact (mul_eq_zero.mp hquad).resolve_left h2
  have hf3 : ∀ n m : ℤ, f₃ (n, m) = 0 := by
    intro n m
    have h := hf3_shift (n - 1) m
    rwa [sub_add_cancel] at h
  have hf1_n : ∀ n m : ℤ, f₁ (n + 1, m) = f₁ (n, m) := by
    intro n m
    have e0 := (evalN 0 n m).1
    have e1 := (evalN 1 n m).1
    have em1 := (evalN (-1) n m).1
    have hquad : 2 * (f₁ (n, m) - f₁ (n + 1, m)) = 0 := by
      linear_combination e1 + em1 - 2 * e0
    have hdiff : f₁ (n, m) - f₁ (n + 1, m) = 0 :=
      (mul_eq_zero.mp hquad).resolve_left h2
    linear_combination -hdiff
  have hf1_m : ∀ n m : ℤ, f₁ (n, m + 1) = f₁ (n, m) := by
    intro n m
    have e0 := (evalM 0 n m).1
    have e1 := (evalM 1 n m).1
    have em1 := (evalM (-1) n m).1
    have hquad : 2 * (f₁ (n, m) - f₁ (n, m + 1)) = 0 := by
      linear_combination e1 + em1 - 2 * e0
    have hdiff : f₁ (n, m) - f₁ (n, m + 1) = 0 :=
      (mul_eq_zero.mp hquad).resolve_left h2
    linear_combination -hdiff
  have hf1_const : ∀ n m : ℤ, f₁ (n, m) = f₁ (0, 0) :=
    lattice_const_of_diff_zero f₁ hf1_n hf1_m
  have hf4_n : ∀ n m : ℤ, f₄ (n + 1, m) = f₄ (n, m) := by
    intro n m
    have e0 := (evalN 0 n m).2.2.2
    have e1 := (evalN 1 n m).2.2.2
    rw [hf2, hf3] at e0 e1
    linear_combination -(e1 - e0)
  have hf4_m : ∀ n m : ℤ, f₄ (n, m + 1) = f₄ (n, m) := by
    intro n m
    have e0 := (evalM 0 n m).2.2.2
    have e1 := (evalM 1 n m).2.2.2
    rw [hf2, hf3] at e0 e1
    linear_combination -(e1 - e0)
  have hf4_const : ∀ n m : ℤ, f₄ (n, m) = f₄ (0, 0) :=
    lattice_const_of_diff_zero f₄ hf4_n hf4_m
  have hg2 : ∀ n m : ℤ, g₂ (n, m) = f₁ (0, 0) * p (n, m) - f₄ (0, 0) * ptilde (n, m) := by
    intro n m
    have e0 := (evalN 0 n m).2.1
    have e1 := (evalN 1 n m).2.1
    rw [hf2, hf2, hf1_const (n + 1) m, hf4_const n m] at e0 e1
    linear_combination e1 - e0
  have hg3_shift : ∀ n m : ℤ,
      g₃ (n + 1, m) = f₁ (0, 0) * qtilde (n + 1, m) - f₄ (0, 0) * q (n + 1, m) := by
    intro n m
    have e0 := (evalN 0 n m).2.2.1
    have e1 := (evalN 1 n m).2.2.1
    rw [hf3, hf3, hf1_const n m, hf4_const (n + 1) m] at e0 e1
    linear_combination -(e1 - e0)
  have hg3 : ∀ n m : ℤ, g₃ (n, m) = f₁ (0, 0) * qtilde (n, m) - f₄ (0, 0) * q (n, m) := by
    intro n m
    have h := hg3_shift (n - 1) m
    rwa [sub_add_cancel] at h
  have hdg1_n : ∀ n m : ℤ,
      diffN g₁ (n, m) =
        f₁ (0, 0) * (ptilde (n, m) * qtilde (n + 1, m) - p (n, m) * q (n + 1, m)) := by
    intro n m
    have e0 := (evalN 0 n m).1
    have e1 := (evalN 1 n m).1
    rw [hf2, hf3, hf1_const n m, hf1_const (n + 1) m, hg2 (n + 1) m, hg3 n m] at e0 e1
    simp only [diffN_apply]
    linear_combination -(e1 - e0)
  have hdg1_m : ∀ n m : ℤ,
      diffM g₁ (n, m) =
        f₁ (0, 0) * (ptilde (n, m) * qtilde (n, m + 1) - p (n, m) * q (n, m + 1)) := by
    intro n m
    have e0 := (evalM 0 n m).1
    have e1 := (evalM 1 n m).1
    rw [hf2, hf3, hf1_const n m, hf1_const n (m + 1), hg2 n (m + 1), hg3 n m] at e0 e1
    simp only [diffM_apply]
    linear_combination -(e1 - e0)
  have hdg4_n : ∀ n m : ℤ,
      diffN g₄ (n, m) =
        f₄ (0, 0) * (p (n, m) * q (n + 1, m) - ptilde (n, m) * qtilde (n + 1, m)) := by
    intro n m
    have e0 := (evalN 0 n m).2.2.2
    rw [hf2, hf3, hg2, hg3_shift] at e0
    simp only [diffN_apply]
    linear_combination -e0
  have hdg4_m : ∀ n m : ℤ,
      diffM g₄ (n, m) =
        f₄ (0, 0) * (p (n, m) * q (n, m + 1) - ptilde (n, m) * qtilde (n, m + 1)) := by
    intro n m
    have e0 := (evalM 0 n m).2.2.2
    have hg3_m : g₃ (n, m + 1) = f₁ (0, 0) * qtilde (n, m + 1) - f₄ (0, 0) * q (n, m + 1) :=
      hg3 n (m + 1)
    rw [hf2, hf3, hg2, hg3_m] at e0
    simp only [diffM_apply]
    linear_combination -e0
  refine ⟨fun n m ↦ ⟨hf1_const n m, hf2 n m, hf3 n m, hf4_const n m⟩,
    fun n m ↦ ⟨hg2 n m, hg3 n m⟩,
    fun n m ↦ ⟨hdg1_n n m, hdg1_m n m⟩,
    fun n m ↦ ⟨hdg4_n n m, hdg4_m n m⟩,
    fun n m ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun lam n m ↦ ?_⟩
  · have e0 := (evalN 0 n m).2.1
    have hg1_10 : g₁ (n + 1, m) =
        g₁ (n, m) +
          f₁ (0, 0) * (ptilde (n, m) * qtilde (n + 1, m) - p (n, m) * q (n + 1, m)) := by
      have := hdg1_n n m; simp only [diffN_apply] at this; linear_combination this
    rw [hf1_const (n + 1) m, hf2 n m, hf2 (n + 1) m, hf4_const n m,
      hg2 n m, hg2 (n + 1) m, hg1_10] at e0
    linear_combination -e0
  · have e0 := (evalM 0 n m).2.1
    have hg1_01 : g₁ (n, m + 1) =
        g₁ (n, m) +
          f₁ (0, 0) * (ptilde (n, m) * qtilde (n, m + 1) - p (n, m) * q (n, m + 1)) := by
      have := hdg1_m n m; simp only [diffM_apply] at this; linear_combination this
    rw [hf1_const n (m + 1), hf2 n m, hf2 n (m + 1), hf4_const n m,
      hg2 n m, hg2 n (m + 1), hg1_01] at e0
    linear_combination -e0
  · have e0 := (evalN 0 n m).2.2.1
    have hg4_10 : g₄ (n + 1, m) =
        g₄ (n, m) +
          f₄ (0, 0) * (p (n, m) * q (n + 1, m) - ptilde (n, m) * qtilde (n + 1, m)) := by
      have := hdg4_n n m; simp only [diffN_apply] at this; linear_combination this
    rw [hf1_const n m, hf3 n m, hf3 (n + 1) m, hf4_const (n + 1) m,
      hg3 n m, hg3_shift n m, hg4_10] at e0
    linear_combination -e0
  · have e0 := (evalM 0 n m).2.2.1
    have hg4_01 : g₄ (n, m + 1) =
        g₄ (n, m) +
          f₄ (0, 0) * (p (n, m) * q (n, m + 1) - ptilde (n, m) * qtilde (n, m + 1)) := by
      have := hdg4_m n m; simp only [diffM_apply] at this; linear_combination this
    rw [hf1_const n m, hf3 n m, hf3 n (m + 1), hf4_const n (m + 1),
      hg3 n m, hg3 n (m + 1), hg4_01] at e0
    linear_combination -e0
  · simp only [linearDarbouxMatrix_apply, mat2_smul, smul_eq_mul, mat2_add, mat2_det]
    rw [hf1_const n m, hf2 n m, hf3 n m, hf4_const n m, hg2 n m, hg3 n m]
    ring

/-- The same coefficient extraction as `ay_linear_darboux_coeff_equations`, phrased directly in
terms of `(ayLaxPair α β).IsDarbouxCovariance` from Section 3. -/
theorem ay_linear_darboux_coeff_equations_of_covariance [NeZero (2 : 𝕜)] (α β : 𝕜)
    (p q ptilde qtilde f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : ℤ × ℤ → 𝕜)
    (hcov : (ayLaxPair α β).IsDarbouxCovariance
      (fun x ↦ (p x, q x)) (fun x ↦ (ptilde x, qtilde x))
      (fun lam x ↦ linearDarbouxMatrix
        (mat2 (f₁ x) (f₂ x) (f₃ x) (f₄ x)) (mat2 (g₁ x) (g₂ x) (g₃ x) (g₄ x)) lam)) :
    let c₁ := f₁ (0, 0)
    let c₂ := f₄ (0, 0)
    (∀ n m : ℤ, f₁ (n, m) = c₁ ∧ f₂ (n, m) = 0 ∧ f₃ (n, m) = 0 ∧ f₄ (n, m) = c₂) ∧
    (∀ n m : ℤ,
      g₂ (n, m) = c₁ * p (n, m) - c₂ * ptilde (n, m) ∧
      g₃ (n, m) = c₁ * qtilde (n, m) - c₂ * q (n, m)) ∧
    (∀ n m : ℤ,
      diffN g₁ (n, m) = c₁ * (ptilde (n, m) * qtilde (n + 1, m) - p (n, m) * q (n + 1, m)) ∧
      diffM g₁ (n, m) = c₁ * (ptilde (n, m) * qtilde (n, m + 1) - p (n, m) * q (n, m + 1))) ∧
    (∀ n m : ℤ,
      diffN g₄ (n, m) = c₂ * (p (n, m) * q (n + 1, m) - ptilde (n, m) * qtilde (n + 1, m)) ∧
      diffM g₄ (n, m) = c₂ * (p (n, m) * q (n, m + 1) - ptilde (n, m) * qtilde (n, m + 1))) ∧
    (∀ n m : ℤ,
      c₁ * (p (n + 1, m) - p (n, m) * (α + p (n, m) * q (n + 1, m))) -
        c₂ * (ptilde (n + 1, m) - ptilde (n, m) * (α + ptilde (n, m) * qtilde (n + 1, m))) =
        g₄ (n, m) * ptilde (n, m) - g₁ (n, m) * p (n, m) ∧
      c₁ * (p (n, m + 1) - p (n, m) * (β + p (n, m) * q (n, m + 1))) -
        c₂ * (ptilde (n, m + 1) - ptilde (n, m) * (β + ptilde (n, m) * qtilde (n, m + 1))) =
        g₄ (n, m) * ptilde (n, m) - g₁ (n, m) * p (n, m) ∧
      qtilde (n + 1, m) * (c₁ * (α + p (n, m) * q (n + 1, m)) -
          c₂ * ptilde (n, m) * q (n + 1, m) - g₁ (n, m)) =
        c₁ * qtilde (n, m) - c₂ * (q (n, m) - α * q (n + 1, m)) - g₄ (n, m) * q (n + 1, m) ∧
      qtilde (n, m + 1) * (c₁ * (β + p (n, m) * q (n, m + 1)) -
          c₂ * ptilde (n, m) * q (n, m + 1) - g₁ (n, m)) =
        c₁ * qtilde (n, m) - c₂ * (q (n, m) - β * q (n, m + 1)) - g₄ (n, m) * q (n, m + 1)) ∧
    (∀ (lam : 𝕜) (n m : ℤ),
      (linearDarbouxMatrix (mat2 (f₁ (n, m)) (f₂ (n, m)) (f₃ (n, m)) (f₄ (n, m)))
        (mat2 (g₁ (n, m)) (g₂ (n, m)) (g₃ (n, m)) (g₄ (n, m))) lam).det =
      c₁ * c₂ * lam ^ 2 + (c₂ * g₁ (n, m) + c₁ * g₄ (n, m)) * lam +
        (g₁ (n, m) * g₄ (n, m) -
          (c₁ * p (n, m) - c₂ * ptilde (n, m)) * (c₁ * qtilde (n, m) - c₂ * q (n, m)))) :=
  ay_linear_darboux_coeff_equations α β p q ptilde qtilde f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄
    hcov.1 hcov.2

/-- Remark after Eq. (24) (Subsection 4.1, line 350): the constancy of
`c₂ g⁽¹⁾_{00} + c₁ g⁽⁴⁾_{00}` is a direct consequence of Eq. (20) and Eq. (22). -/
theorem ay_det_B_4_linear_coeff_const (c₁ c₂ : 𝕜) (p q ptilde qtilde g₁ g₄ : ℤ × ℤ → 𝕜)
    (hg₁ : ∀ n m : ℤ,
      diffN g₁ (n, m) = c₁ * (ptilde (n, m) * qtilde (n + 1, m) - p (n, m) * q (n + 1, m)) ∧
      diffM g₁ (n, m) = c₁ * (ptilde (n, m) * qtilde (n, m + 1) - p (n, m) * q (n, m + 1)))
    (hg₄ : ∀ n m : ℤ,
      diffN g₄ (n, m) = c₂ * (p (n, m) * q (n + 1, m) - ptilde (n, m) * qtilde (n + 1, m)) ∧
      diffM g₄ (n, m) = c₂ * (p (n, m) * q (n, m + 1) - ptilde (n, m) * qtilde (n, m + 1)))
    (n m : ℤ) :
    c₂ * g₁ (n, m) + c₁ * g₄ (n, m) = c₂ * g₁ (0, 0) + c₁ * g₄ (0, 0) := by
  refine lattice_const_of_diff_zero (fun x ↦ c₂ * g₁ x + c₁ * g₄ x) (fun i j ↦ ?_)
    (fun i j ↦ ?_) n m
  · have h1 := (hg₁ i j).1
    have h4 := (hg₄ i j).1
    simp only [diffN_apply] at h1 h4
    linear_combination c₂ * h1 + c₁ * h4
  · have h1 := (hg₁ i j).2
    have h4 := (hg₄ i j).2
    simp only [diffM_apply] at h1 h4
    linear_combination c₂ * h1 + c₁ * h4

/-- Counterexample to the printed `+` signs in Eq. (23) (Subsection 4.1,
lines 337–338): for parameters `(α, β, ε) = (2, 3, 1)` over `ℝ`, the pair
`(p, q) = (0, 0)` and `(p̃, q̃) = ((n, m) ↦ 2^m, 0)` solves the Adler-Yamilov system Eq. (14)
and satisfies the Darboux determining equations Eq. (17)
with `c₁ = 0`, `c₂ = 1`, `g₁ = 1`, `g₂ = -p̃`, `g₃ = 0`, `g₄ = 1` (constant determinant `λ + 1`),
yet both printed `+`-sign equations of Eq. (23) fail at `(0, 0)`. -/
theorem ay_det_B_3a_printed_sign_counterexample :
    ∃ (α β : ℝ) (p q ptilde qtilde f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : ℤ × ℤ → ℝ),
      IsAdlerYamilovSolution α β p q ∧
      IsAdlerYamilovSolution α β ptilde qtilde ∧
      (∀ (lam : ℝ) (n m : ℤ),
        ayLaxMatrix (ptilde (n, m)) (qtilde (n + 1, m)) α lam *
          linearDarbouxMatrix (mat2 (f₁ (n, m)) (f₂ (n, m)) (f₃ (n, m)) (f₄ (n, m)))
            (mat2 (g₁ (n, m)) (g₂ (n, m)) (g₃ (n, m)) (g₄ (n, m))) lam =
        linearDarbouxMatrix (mat2 (f₁ (n + 1, m)) (f₂ (n + 1, m)) (f₃ (n + 1, m)) (f₄ (n + 1, m)))
          (mat2 (g₁ (n + 1, m)) (g₂ (n + 1, m)) (g₃ (n + 1, m)) (g₄ (n + 1, m))) lam *
          ayLaxMatrix (p (n, m)) (q (n + 1, m)) α lam) ∧
      (∀ (lam : ℝ) (n m : ℤ),
        ayLaxMatrix (ptilde (n, m)) (qtilde (n, m + 1)) β lam *
          linearDarbouxMatrix (mat2 (f₁ (n, m)) (f₂ (n, m)) (f₃ (n, m)) (f₄ (n, m)))
            (mat2 (g₁ (n, m)) (g₂ (n, m)) (g₃ (n, m)) (g₄ (n, m))) lam =
        linearDarbouxMatrix (mat2 (f₁ (n, m + 1)) (f₂ (n, m + 1)) (f₃ (n, m + 1)) (f₄ (n, m + 1)))
          (mat2 (g₁ (n, m + 1)) (g₂ (n, m + 1)) (g₃ (n, m + 1)) (g₄ (n, m + 1))) lam *
          ayLaxMatrix (p (n, m)) (q (n, m + 1)) β lam) ∧
      f₁ (0, 0) * (p (1, 0) + p (0, 0) * (α + p (0, 0) * q (1, 0))) -
        f₄ (0, 0) * (ptilde (1, 0) + ptilde (0, 0) * (α + ptilde (0, 0) * qtilde (1, 0))) ≠
        g₄ (0, 0) * ptilde (0, 0) - g₁ (0, 0) * p (0, 0) ∧
      f₁ (0, 0) * (p (0, 1) + p (0, 0) * (β + p (0, 0) * q (0, 1))) -
        f₄ (0, 0) * (ptilde (0, 1) + ptilde (0, 0) * (β + ptilde (0, 0) * qtilde (0, 1))) ≠
        g₄ (0, 0) * ptilde (0, 0) - g₁ (0, 0) * p (0, 0) := by
  refine ⟨2, 3, fun _ ↦ 0, fun _ ↦ 0, fun x ↦ (2 : ℝ) ^ x.2, fun _ ↦ 0,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1,
    fun _ ↦ 1, fun x ↦ -((2 : ℝ) ^ x.2), fun _ ↦ 0, fun _ ↦ 1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun n m ↦ by norm_num, fun n m ↦ by norm_num, fun n m ↦ by norm_num⟩
  · refine ⟨fun n m ↦ by norm_num, fun n m ↦ ?_, fun n m ↦ by norm_num⟩
    dsimp only
    rw [mul_zero, add_zero, div_one, zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num), zpow_one]
    ring
  · intro lam n m
    simp only [ayLaxMatrix_eq, linearDarbouxMatrix_apply, mat2_smul, smul_eq_mul, mat2_add,
      mat2_mul, mat2_eq_iff]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · intro lam n m
    simp only [ayLaxMatrix_eq, linearDarbouxMatrix_apply, mat2_smul, smul_eq_mul, mat2_add,
      mat2_mul, mat2_eq_iff, zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num), zpow_one]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · norm_num
  · norm_num

end LinearDarbouxAnsatz

end Papers.arxiv_2109_10372
