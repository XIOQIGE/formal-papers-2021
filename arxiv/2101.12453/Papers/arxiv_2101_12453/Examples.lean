module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Wu, Changbo Chen, "A Companion
   Curve Tracing Method for Rank-deficient Polynomial Systems", arXiv:2101.12453v1,
   https://arxiv.org/abs/2101.12453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2101_12453.Defs
public import Papers.arxiv_2101_12453.Embeddings

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Worked Rank-Deficient Polynomial Curve Examples

Formalization of the rank-deficient examples from Wu and Chen (`arXiv:2101.12453v1`, Section 3,
Section 6.2, and Section 7): introductory cubic curve, Lax matrix discriminant, `ex7`, `ex8`,
and Choi–Lam quartic.
-/

public section

noncomputable section

open MvPolynomial Set
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2101_12453

private lemma rankDeficient_of_nonneg {n : ℕ} (hn : 2 ≤ n) (P : MvPolynomial (Fin n) ℝ)
    (hnonneg : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ evalPoly P x) :
    ∀ p ∈ realVariety ![P], ¬ IsFullRowRankAt ![P] p ∧ HasNullityGeTwo ![P] p := by
  intro p hp
  have hp0 : evalPoly P p = 0 := by simpa using (mem_realVariety_iff ![P] p).mp hp 0
  have hfderiv : fderiv ℝ (evalPoly P) p = 0 :=
    IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun x ↦ by linarith [hnonneg x])
  have hpderiv : ∀ j : Fin n, evalPoly (pderiv j P) p = 0 := fun j ↦ by
    let e : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ) : Fin n → ℝ)
    have h0 := congrArg (fun L ↦ L e) hfderiv
    simp only [fderiv_evalPoly_apply, zero_apply] at h0
    have hsum : (∑ k : Fin n, evalPoly (pderiv k P) p * e k) = evalPoly (pderiv j P) p := by
      simp [e, Pi.single_apply]
    linarith
  have hnot : ¬ IsFullRowRankAt ![P] p := by
    intro hfull; obtain ⟨v, hv⟩ := hfull (fun _ : Fin 1 ↦ 1)
    have h0 := congrFun hv 0
    simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply,
      Matrix.cons_val_fin_one] at h0
    have hzero : (∑ j : Fin n, MvPolynomial.eval p.ofLp (pderiv j P) * v j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simpa [evalPoly_def] using mul_eq_zero_of_left (hpderiv j) (v j)
    linarith
  exact ⟨hnot, hasNullityGeTwo_of_not_isFullRowRankAt_one ![P] p hn hnot⟩

section IntroductoryExample

/-- Polynomial `(x₀³ - x₁)²` defining the rank-deficient cubic curve. -/
def introExPoly : MvPolynomial (Fin 2) ℝ := (X 0 ^ 3 - X 1) ^ 2

theorem introExPoly_def : introExPoly = (X 0 ^ 3 - X 1) ^ 2 := by unfold introExPoly; rfl

@[simp]
theorem evalPoly_introExPoly (x : EuclideanSpace ℝ (Fin 2)) :
    evalPoly introExPoly x = (x 0 ^ 3 - x 1) ^ 2 := by simp [introExPoly_def, evalPoly_def]

/-- The real variety of `introExPoly` is the cubic curve `x₁ = x₀³`. -/
theorem introEx_variety_eq (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ realVariety ![introExPoly] ↔ x 1 = x 0 ^ 3 := by
  rw [mem_realVariety_iff, Fin.forall_fin_one, Matrix.cons_val_zero, evalPoly_introExPoly,
    sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- `![introExPoly]` fails full row rank and has Jacobian nullity `≥ 2` on `V_ℝ(introExPoly)`. -/
theorem introEx_rankDeficient :
    ∀ p ∈ realVariety ![introExPoly],
      ¬ IsFullRowRankAt ![introExPoly] p ∧ HasNullityGeTwo ![introExPoly] p :=
  rankDeficient_of_nonneg (by decide) introExPoly fun x ↦ by
    rw [evalPoly_introExPoly]; exact sq_nonneg _

private lemma introEx_witness_entries :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-8296 / 10000, -5982 / 10000]
    let M := symmTracingMatrix ![introExPoly] 10000 x
    (1887721 / 10000 : ℝ) < M 0 0 ∧ M 0 0 < 1887722 / 10000 ∧
      (-919182 / 10000 : ℝ) < M 0 1 ∧ M 0 1 < -919181 / 10000 ∧ M 1 0 = M 0 1 ∧
      (455187 / 10000 : ℝ) < M 1 1 ∧ M 1 1 < 455188 / 10000 := by
  intro x M
  have hsym : M 1 0 = M 0 1 := by
    have h := congrFun (congrFun (symmTracingMatrix_isHermitian ![introExPoly] 10000 x).eq 1) 0
    simpa [M] using h.symm
  have hp0 : pderiv (0 : Fin 2) introExPoly = C 6 * X 0 ^ 2 * (X 0 ^ 3 - X 1) := by
    apply MvPolynomial.funext; intro v; rw [introExPoly_def, pderiv_pow]
    simp only [map_sub, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      map_mul, map_pow, map_natCast, map_one, map_zero, eval_X, eval_C]; ring
  have hp1 : pderiv (1 : Fin 2) introExPoly = C (-2) * (X 0 ^ 3 - X 1) := by
    apply MvPolynomial.funext; intro v; rw [introExPoly_def, pderiv_pow]
    simp only [map_sub, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      map_mul, map_pow, map_natCast, map_one, map_zero, eval_X, eval_C]; ring
  have h00 : pderiv (0 : Fin 2) (pderiv 0 introExPoly) = C 30 * X 0 ^ 4 - C 12 * X 0 * X 1 := by
    apply MvPolynomial.funext; intro v; rw [hp0]
    simp only [pderiv_mul, pderiv_pow, pderiv_C, map_sub, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_add, map_mul, map_pow, map_natCast,
      map_one, map_zero, eval_X, eval_C]; ring
  have h10 : pderiv (1 : Fin 2) (pderiv 0 introExPoly) = C (-6) * X 0 ^ 2 := by
    apply MvPolynomial.funext; intro v; rw [hp0]
    simp only [pderiv_mul, pderiv_pow, pderiv_C, map_sub, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_add, map_mul, map_pow, map_natCast,
      map_one, map_zero, eval_X, eval_C]; ring
  have h11 : pderiv (1 : Fin 2) (pderiv 1 introExPoly) = C 2 := by
    apply MvPolynomial.funext; intro v; rw [hp1]
    simp only [pderiv_mul, pderiv_C, map_sub, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_add, map_mul, map_pow, map_natCast,
      map_one, map_zero, eval_X, eval_C]; ring
  have hM00 : M 0 0 = 10000 * ((30 * x 0 ^ 4 - 12 * x 0 * x 1) * (x 0 ^ 3 - x 1) ^ 2 +
      (6 * x 0 ^ 2 * (x 0 ^ 3 - x 1)) ^ 2) + 1 := by
    rw [show M 0 0 = symmTracingMatrix ![introExPoly] 10000 x 0 0 from rfl,
      symmTracingMatrix_apply, Fin.sum_univ_one, Matrix.cons_val_zero, h00, hp0,
      evalPoly_introExPoly]
    simp only [evalPoly_def, map_sub, map_mul, map_pow, eval_X, eval_C, ↓reduceIte]; ring
  have hM01 : M 0 1 = 10000 * ((-6 * x 0 ^ 2) * (x 0 ^ 3 - x 1) ^ 2 +
      (6 * x 0 ^ 2 * (x 0 ^ 3 - x 1)) * (-2 * (x 0 ^ 3 - x 1))) := by
    rw [show M 0 1 = symmTracingMatrix ![introExPoly] 10000 x 0 1 from rfl,
      symmTracingMatrix_apply, Fin.sum_univ_one, Matrix.cons_val_zero, h10, hp0, hp1,
      evalPoly_introExPoly]
    simp only [evalPoly_def, map_sub, map_mul, map_pow, eval_X, eval_C,
      show ((0 : Fin 2) = 1) = False from by decide, ↓reduceIte]; ring
  have hM11 : M 1 1 = 10000 * (2 * (x 0 ^ 3 - x 1) ^ 2 + (-2 * (x 0 ^ 3 - x 1)) ^ 2) + 1 := by
    rw [show M 1 1 = symmTracingMatrix ![introExPoly] 10000 x 1 1 from rfl,
      symmTracingMatrix_apply, Fin.sum_univ_one, Matrix.cons_val_zero, h11, hp1,
      evalPoly_introExPoly]
    simp only [evalPoly_def, map_sub, map_mul, map_pow, eval_X, eval_C, ↓reduceIte]; ring
  rw [hsym, hM00, hM01, hM11, show x 0 = -8296 / 10000 from rfl,
    show x 1 = -5982 / 10000 from rfl]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, rfl, by norm_num, by norm_num⟩

private lemma charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    M.charpoly.eval t = (t - M 0 0) * (t - M 1 1) - M 0 1 * M 1 0 := by
  rw [Matrix.charpoly, Matrix.det_fin_two,
    Matrix.charmatrix_apply_ne (M := M) (i := 0) (j := 1) (by decide),
    Matrix.charmatrix_apply_ne (M := M) (i := 1) (j := 0) (by decide)]
  simp only [Matrix.charmatrix_apply_eq, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_C]; ring

private lemma quadratic_roots_intervals {a b c d r₀ r₁ : ℝ} (hle : r₀ ≤ r₁)
    (hprod : ∀ t : ℝ, (t - a) * (t - b) - c * d = (t - r₀) * (t - r₁))
    (ha0 : 1887721 / 10000 < a) (ha1 : a < 1887722 / 10000)
    (hc0 : -919182 / 10000 < c) (hc1 : c < -919181 / 10000) (hd : d = c)
    (hb0 : 455187 / 10000 < b) (hb1 : b < 455188 / 10000) :
    (614 / 1000 < r₀ ∧ r₀ < 616 / 1000) ∧ (233675 / 1000 < r₁ ∧ r₁ < 233677 / 1000) := by
  rw [hd] at hprod
  have hcsq0 : (919181 / 10000 : ℝ) ^ 2 < c ^ 2 := by nlinarith
  have hcsq1 : c ^ 2 < (919182 / 10000 : ℝ) ^ 2 := by nlinarith
  have hp1 : 0 < (614 / 1000 - r₀) * (614 / 1000 - r₁) := by rw [← hprod]; nlinarith
  have hp2 : (616 / 1000 - r₀) * (616 / 1000 - r₁) < 0 := by rw [← hprod]; nlinarith
  have hp3 : (233675 / 1000 - r₀) * (233675 / 1000 - r₁) < 0 := by rw [← hprod]; nlinarith
  have hp4 : 0 < (233677 / 1000 - r₀) * (233677 / 1000 - r₁) := by rw [← hprod]; nlinarith
  have hr0_lt : r₀ < 616 / 1000 := by by_contra h; push Not at h; nlinarith
  have hr1_gt1 : 616 / 1000 < r₁ := by by_contra h; push Not at h; nlinarith
  exact ⟨⟨by nlinarith, hr0_lt⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- At witness `(-0.8296, -0.5982)` with `β = 10000`, `symmTracingMatrix ![introExPoly]` is
Hermitian, satisfies the reported entry intervals, and has eigenvalues in `(0.614, 0.616)` and
`(233.675, 233.677)`. -/
theorem introEx_symmTracingMatrix_at_witness :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-8296 / 10000, -5982 / 10000]
    let M := symmTracingMatrix ![introExPoly] 10000 x
    let hM := symmTracingMatrix_isHermitian ![introExPoly] 10000 x
    M.IsHermitian ∧
      ((1887721 / 10000 : ℝ) < M 0 0 ∧ M 0 0 < 1887722 / 10000) ∧
      ((-919182 / 10000 : ℝ) < M 0 1 ∧ M 0 1 < -919181 / 10000) ∧
      M 1 0 = M 0 1 ∧ ((455187 / 10000 : ℝ) < M 1 1 ∧ M 1 1 < 455188 / 10000) ∧
      ((614 / 1000 < hM.eigenvalues 0 ∧ hM.eigenvalues 0 < 616 / 1000 ∧
          233675 / 1000 < hM.eigenvalues 1 ∧ hM.eigenvalues 1 < 233677 / 1000) ∨
        (614 / 1000 < hM.eigenvalues 1 ∧ hM.eigenvalues 1 < 616 / 1000 ∧
          233675 / 1000 < hM.eigenvalues 0 ∧ hM.eigenvalues 0 < 233677 / 1000)) := by
  intro x M hM; obtain ⟨ha0, ha1, hc0, hc1, hsym, hb0, hb1⟩ := introEx_witness_entries
  have hcp : ∀ t : ℝ, (t - M 0 0) * (t - M 1 1) - M 0 1 * M 1 0 =
      (t - min (hM.eigenvalues 0) (hM.eigenvalues 1)) *
        (t - max (hM.eigenvalues 0) (hM.eigenvalues 1)) := fun t ↦ by
    have heq := congrArg (Polynomial.eval t) hM.charpoly_eq
    rw [charpoly_fin_two, Fin.prod_univ_two] at heq
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at heq; rw [heq]
    rcases le_total (hM.eigenvalues 0) (hM.eigenvalues 1) with hle | hle
    · simp [min_eq_left hle, max_eq_right hle]
    · simp [min_eq_right hle, max_eq_left hle]; ring
  obtain ⟨hs0, hs1⟩ := quadratic_roots_intervals min_le_max hcp ha0 ha1 hc0 hc1 hsym hb0 hb1
  refine ⟨hM, ⟨ha0, ha1⟩, ⟨hc0, hc1⟩, hsym, ⟨hb0, hb1⟩, ?_⟩
  rcases le_total (hM.eigenvalues 0) (hM.eigenvalues 1) with hle | hle
  · left; simp only [min_eq_left hle, max_eq_right hle] at hs0 hs1
    exact ⟨hs0.1, hs0.2, hs1.1, hs1.2⟩
  · right; simp only [min_eq_right hle, max_eq_left hle] at hs0 hs1
    exact ⟨hs0.1, hs0.2, hs1.1, hs1.2⟩

private lemma introEx_res_scalar {m00 m01 m11 : ℝ}
    (ha0 : 1887721 / 10000 < m00) (ha1 : m00 < 1887722 / 10000)
    (hc0 : -919182 / 10000 < m01) (hc1 : m01 < -919181 / 10000)
    (hb0 : 455187 / 10000 < m11) (hb1 : m11 < 455188 / 10000) :
    (m00 * (4389 / 10000) + m01 * (8985 / 10000) - 615 / 1000 * (4389 / 10000)) ^ 2 +
      (m01 * (4389 / 10000) + m11 * (8985 / 10000) - 615 / 1000 * (8985 / 10000)) ^ 2 <
      (1 / 100) ^ 2 := by
  have h0a : (-7 / 1000 : ℝ) < m00 * (4389 / 10000) + m01 * (8985 / 10000) -
      615 / 1000 * (4389 / 10000) := by linarith
  have h0b : m00 * (4389 / 10000) + m01 * (8985 / 10000) -
      615 / 1000 * (4389 / 10000) < 7 / 1000 := by linarith
  have h1a : (-7 / 1000 : ℝ) < m01 * (4389 / 10000) + m11 * (8985 / 10000) -
      615 / 1000 * (8985 / 10000) := by linarith
  have h1b : m01 * (4389 / 10000) + m11 * (8985 / 10000) -
      615 / 1000 * (8985 / 10000) < 7 / 1000 := by linarith
  nlinarith [h0a, h0b, h1a, h1b]

private lemma introEx_eigvec_align_scalar {m00 m01 lam u0 u1 t1 : ℝ}
    (ha0 : 1887721 / 10000 < m00) (ha1 : m00 < 1887722 / 10000)
    (hc0 : -919182 / 10000 < m01) (hc1 : m01 < -919181 / 10000)
    (hl0 : 614 / 1000 < lam) (hl1 : lam < 616 / 1000) (ht1 : t1 = 3 * (-8296 / 10000) ^ 2)
    (hu_sq : u0 ^ 2 + u1 ^ 2 = 1) (hrow : (m00 - lam) * u0 + m01 * u1 = 0) :
    (u0 * t1 - u1) ^ 2 < 5 / 10000 := by
  have hca : (-2 : ℝ) < t1 * m01 + (m00 - lam) := by rw [ht1]; norm_num at *; linarith
  have hcb : t1 * m01 + (m00 - lam) < 2 := by rw [ht1]; norm_num at *; linarith
  have hid : m01 * (u0 * t1 - u1) = (t1 * m01 + (m00 - lam)) * u0 := by
    have hmul : m01 * u1 = -(m00 - lam) * u0 := by linarith
    linear_combination -hmul
  have hu0_sq : u0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg u1]
  have h1 : (m01 * (u0 * t1 - u1)) ^ 2 = (t1 * m01 + (m00 - lam)) ^ 2 * u0 ^ 2 := by
    rw [hid]; ring
  have h2 : (t1 * m01 + (m00 - lam)) ^ 2 < 4 := by nlinarith [hca, hcb]
  have h3 : (8000 : ℝ) < m01 ^ 2 := by nlinarith [hc1]
  nlinarith [sq_nonneg (u0 * t1 - u1)]

/-- Tangent alignment at `x = (-0.8296, -0.5982)`: `tVec = (1, 3 x₀²)` is orthogonal to
`∇(x₀³ - x₁)`, `(0.4389, 0.8985)` approximates a `0.615`-eigenvector aligned with `tVec`, and the
true unit eigenvector for the near-1 eigenvalue satisfies `⟪u, tVec⟫² > 0.9999 · ‖tVec‖²`. -/
theorem introEx_witness_tangent_alignment :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-8296 / 10000, -5982 / 10000]
    let M := symmTracingMatrix ![introExPoly] 10000 x
    let hM := symmTracingMatrix_isHermitian ![introExPoly] 10000 x
    let vApprox : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4389 / 10000, 8985 / 10000]
    let tVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 3 * x 0 ^ 2]
    inner ℝ (WithLp.toLp 2 ![3 * x 0 ^ 2, -1]) tVec = 0 ∧
      (99998 / 100000 : ℝ) * (‖vApprox‖ ^ 2 * ‖tVec‖ ^ 2) < (inner ℝ vApprox tVec) ^ 2 ∧
      ‖WithLp.toLp 2 (M *ᵥ vApprox.ofLp) - (615 / 1000 : ℝ) • vApprox‖ < 1 / 100 ∧
      ∃ i : Fin 2, 614 / 1000 < hM.eigenvalues i ∧ hM.eigenvalues i < 616 / 1000 ∧
        (9999 / 10000 : ℝ) * ‖tVec‖ ^ 2 < (inner ℝ (hM.eigenvectorBasis i) tVec) ^ 2 := by
  intro x M hM vApprox tVec
  obtain ⟨_, ⟨ha0, ha1⟩, ⟨hc0, hc1⟩, hsym, ⟨hb0, hb1⟩, heigs⟩ :=
    introEx_symmTracingMatrix_at_witness
  have hnorm_sq : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ‖u‖ ^ 2 * ‖v‖ ^ 2 = (inner ℝ u v) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 := fun u v ↦ by
    simp only [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]; ring
  have hperp : inner ℝ (WithLp.toLp 2 ![3 * x 0 ^ 2, -1]) tVec = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hcos_approx : (99998 / 100000 : ℝ) * (‖vApprox‖ ^ 2 * ‖tVec‖ ^ 2) <
      (inner ℝ vApprox tVec) ^ 2 := by
    rw [hnorm_sq vApprox tVec]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, vApprox, tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show x 0 = -8296 / 10000 from rfl]; norm_num
  have hres : ‖WithLp.toLp 2 (M *ᵥ vApprox.ofLp) - (615 / 1000 : ℝ) • vApprox‖ < 1 / 100 := by
    have hsq : ‖WithLp.toLp 2 (M *ᵥ vApprox.ofLp) - (615 / 1000 : ℝ) • vApprox‖ ^ 2 <
        (1 / 100 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change (M 0 0 * (4389 / 10000) + M 0 1 * (8985 / 10000) -
          615 / 1000 * (4389 / 10000)) ^ 2 + (M 1 0 * (4389 / 10000) + M 1 1 * (8985 / 10000) -
          615 / 1000 * (8985 / 10000)) ^ 2 < (1 / 100 : ℝ) ^ 2
      rw [show M 1 0 = M 0 1 from hsym]; exact introEx_res_scalar ha0 ha1 hc0 hc1 hb0 hb1
    nlinarith [norm_nonneg (WithLp.toLp 2 (M *ᵥ vApprox.ofLp) - (615 / 1000 : ℝ) • vApprox)]
  obtain ⟨i, hi0, hi1⟩ : ∃ i : Fin 2,
      614 / 1000 < hM.eigenvalues i ∧ hM.eigenvalues i < 616 / 1000 := by
    rcases heigs with h | h <;> exact ⟨_, h.1, h.2.1⟩
  refine ⟨hperp, hcos_approx, hres, i, hi0, hi1, ?_⟩
  let u := hM.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hrow0 : (M 0 0 - hM.eigenvalues i) * u 0 + M 0 1 * u 1 = 0 := by
    have h0 := congrFun (hM.mulVec_eigenvectorBasis i) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0
    linarith
  have hcross_sq : (u 0 * tVec 1 - u 1 * tVec 0) ^ 2 < 5 / 10000 := by
    rw [show tVec 0 = 1 from rfl, mul_one]
    exact introEx_eigvec_align_scalar ha0 ha1 hc0 hc1 hi0 hi1 rfl hu_sq hrow0
  have htsq : 5 < ‖tVec‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, show tVec 0 = 1 from rfl,
      show tVec 1 = 3 * (-8296 / 10000 : ℝ) ^ 2 from rfl]; norm_num
  have hns := hnorm_sq u tVec; rw [hu_norm, one_pow, one_mul] at hns
  linarith only [hns, hcross_sq, htsq]

end IntroductoryExample

section LaxExample

/-- Symmetric `3 × 3` matrix `[[x₀, 1, 1], [1, x₁, 1], [1, 1, x₂]]` from Lax's example. -/
def laxMatrix (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![x 0, 1, 1], ![1, x 1, 1], ![1, 1, x 2]]

theorem laxMatrix_def (x : Fin 3 → ℝ) :
    laxMatrix x = Matrix.of ![![x 0, 1, 1], ![1, x 1, 1], ![1, 1, x 2]] := by
  unfold laxMatrix; rfl

@[simp]
theorem laxMatrix_apply (x : Fin 3 → ℝ) (i j : Fin 3) :
    laxMatrix x i j = ![![x 0, 1, 1], ![1, x 1, 1], ![1, 1, x 2]] i j := by unfold laxMatrix; rfl

/-- `laxMatrix x` is Hermitian (real symmetric) for every `x : Fin 3 → ℝ`. -/
theorem laxMatrix_isHermitian (x : Fin 3 → ℝ) : (laxMatrix x).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [laxMatrix_apply]

/-- Discriminant of `(laxMatrix x).charpoly` as a polynomial in `ℝ[x₀, x₁, x₂]`. -/
def laxPoly : MvPolynomial (Fin 3) ℝ :=
  let a₂ : MvPolynomial (Fin 3) ℝ := -(X 0 + X 1 + X 2)
  let a₁ : MvPolynomial (Fin 3) ℝ := X 0 * X 1 + X 0 * X 2 + X 1 * X 2 - 3
  let a₀ : MvPolynomial (Fin 3) ℝ := -(X 0 * X 1 * X 2 - X 0 - X 1 - X 2 + 2)
  a₁ ^ 2 * a₂ ^ 2 - 4 * a₀ * a₂ ^ 3 - 4 * a₁ ^ 3 + 18 * a₀ * a₁ * a₂ - 27 * a₀ ^ 2

theorem laxPoly_def :
    laxPoly =
      let a₂ : MvPolynomial (Fin 3) ℝ := -(X 0 + X 1 + X 2)
      let a₁ : MvPolynomial (Fin 3) ℝ := X 0 * X 1 + X 0 * X 2 + X 1 * X 2 - 3
      let a₀ : MvPolynomial (Fin 3) ℝ := -(X 0 * X 1 * X 2 - X 0 - X 1 - X 2 + 2)
      a₁ ^ 2 * a₂ ^ 2 - 4 * a₀ * a₂ ^ 3 - 4 * a₁ ^ 3 + 18 * a₀ * a₁ * a₂ - 27 * a₀ ^ 2 := by
  unfold laxPoly; rfl

@[simp]
theorem evalPoly_laxPoly (x : EuclideanSpace ℝ (Fin 3)) :
    evalPoly laxPoly x =
      (x 0 * x 1 + x 0 * x 2 + x 1 * x 2 - 3) ^ 2 * (-(x 0 + x 1 + x 2)) ^ 2 -
        4 * (-(x 0 * x 1 * x 2 - x 0 - x 1 - x 2 + 2)) * (-(x 0 + x 1 + x 2)) ^ 3 -
        4 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2 - 3) ^ 3 +
        18 * (-(x 0 * x 1 * x 2 - x 0 - x 1 - x 2 + 2)) *
          (x 0 * x 1 + x 0 * x 2 + x 1 * x 2 - 3) * (-(x 0 + x 1 + x 2)) -
        27 * (-(x 0 * x 1 * x 2 - x 0 - x 1 - x 2 + 2)) ^ 2 := by
  simp [laxPoly_def, evalPoly_def]

/-- Explicit coefficients of `(laxMatrix x).charpoly`. -/
theorem laxPoly_charpoly_coeff (x : Fin 3 → ℝ) :
    (laxMatrix x).charpoly =
      Polynomial.X ^ 3 + Polynomial.C (-(x 0 + x 1 + x 2)) * Polynomial.X ^ 2 +
        Polynomial.C (x 0 * x 1 + x 0 * x 2 + x 1 * x 2 - 3) * Polynomial.X +
        Polynomial.C (-(x 0 * x 1 * x 2 - x 0 - x 1 - x 2 + 2)) := by
  let M := laxMatrix x; change M.charpoly = _
  have hne : ∀ {i j : Fin 3}, i ≠ j → M.charmatrix i j = -Polynomial.C 1 := fun {i j} hij ↦ by
    rw [Matrix.charmatrix_apply_ne (M := M) i j hij]
    have hij1 : M i j = 1 := by fin_cases i <;> fin_cases j <;> simp_all [M, laxMatrix_apply]
    rw [hij1]
  rw [Matrix.charpoly, Matrix.det_fin_three,
    hne (by decide : (0 : Fin 3) ≠ 1), hne (by decide : (0 : Fin 3) ≠ 2),
    hne (by decide : (1 : Fin 3) ≠ 0), hne (by decide : (1 : Fin 3) ≠ 2),
    hne (by decide : (2 : Fin 3) ≠ 0), hne (by decide : (2 : Fin 3) ≠ 1)]
  simp only [Matrix.charmatrix_apply_eq, show M 0 0 = x 0 from rfl, show M 1 1 = x 1 from rfl,
    show M 2 2 = x 2 from rfl, Polynomial.C_1, Polynomial.C_neg, Polynomial.C_add,
    Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_ofNat]; ring

/-- `evalPoly laxPoly` equals the squared difference product of `laxMatrix x`'s eigenvalues. -/
theorem laxPoly_eq_prod_eigenvalues_sq (x : Fin 3 → ℝ) :
    let lam := (laxMatrix_isHermitian x).eigenvalues
    evalPoly laxPoly (WithLp.toLp 2 x) =
      (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) ^ 2 * (lam 1 - lam 2) ^ 2 := by
  intro lam; have hcp := (laxMatrix_isHermitian x).charpoly_eq
  rw [laxPoly_charpoly_coeff, Fin.prod_univ_three] at hcp
  change _ = (Polynomial.X - Polynomial.C (lam 0)) * (Polynomial.X - Polynomial.C (lam 1)) *
      (Polynomial.X - Polynomial.C (lam 2)) at hcp
  have hcp_exp : (Polynomial.X - Polynomial.C (lam 0)) * (Polynomial.X - Polynomial.C (lam 1)) *
      (Polynomial.X - Polynomial.C (lam 2)) =
      Polynomial.X ^ 3 + Polynomial.C (-(lam 0 + lam 1 + lam 2)) * Polynomial.X ^ 2 +
        Polynomial.C (lam 0 * lam 1 + lam 0 * lam 2 + lam 1 * lam 2) * Polynomial.X +
        Polynomial.C (-(lam 0 * lam 1 * lam 2)) := by
    simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul]; ring
  rw [hcp_exp] at hcp
  have hc2 := congrArg (·.coeff 2) hcp; have hc1 := congrArg (·.coeff 1) hcp
  have hc0 := congrArg (·.coeff 0) hcp
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true, ite_false,
    show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide,
    show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide,
    add_zero, zero_add] at hc2 hc1 hc0
  rw [evalPoly_laxPoly, hc2, hc1, hc0]; ring

/-- Sum-of-squares decomposition of `16 * evalPoly laxPoly x` in `u = x₀ + x₁ - 2 x₂` and
`v = x₀ - x₁`. -/
theorem laxPoly_sos (x : EuclideanSpace ℝ (Fin 3)) :
    let u := x 0 + x 1 - 2 * x 2
    let v := x 0 - x 1
    16 * evalPoly laxPoly x =
      (v * (v ^ 2 - u ^ 2 + 6)) ^ 2 + 24 * v ^ 4 +
        36 * v ^ 2 * ((u - 2) ^ 2 + 7) + 4 * u ^ 2 * ((u + 2) ^ 2 + 32) := by
  rw [evalPoly_laxPoly]; dsimp only; ring

private lemma laxPoly_sos_pieces (u v : ℝ) :
    0 ≤ (v * (v ^ 2 - u ^ 2 + 6)) ^ 2 ∧ 0 ≤ 24 * v ^ 4 ∧
      0 ≤ 36 * v ^ 2 * ((u - 2) ^ 2 + 7) ∧ 128 * u ^ 2 ≤ 4 * u ^ 2 * ((u + 2) ^ 2 + 32) := by
  refine ⟨sq_nonneg _, by positivity, by positivity, ?_⟩
  have h : 0 ≤ 4 * u ^ 2 * (u + 2) ^ 2 := by positivity
  linarith

/-- `laxPoly` is everywhere nonnegative on `EuclideanSpace ℝ (Fin 3)`. -/
theorem laxPoly_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ evalPoly laxPoly x := by
  have hs := laxPoly_sos x; dsimp only at hs
  obtain ⟨h0, h1, h2, h3⟩ := laxPoly_sos_pieces (x 0 + x 1 - 2 * x 2) (x 0 - x 1)
  linarith only [hs, h0, h1, h2, h3, sq_nonneg (x 0 + x 1 - 2 * x 2)]

/-- The real variety of `laxPoly` is the diagonal line `x₀ = x₁ = x₂`. -/
theorem lax_variety_eq (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ realVariety ![laxPoly] ↔ x 0 = x 1 ∧ x 1 = x 2 := by
  rw [mem_realVariety_iff, Fin.forall_fin_one, Matrix.cons_val_zero]
  have hs := laxPoly_sos x; dsimp only at hs
  obtain ⟨h0, h1, h2, h3⟩ := laxPoly_sos_pieces (x 0 + x 1 - 2 * x 2) (x 0 - x 1)
  constructor
  · intro hx; rw [hx, mul_zero] at hs
    have hu_nn : 0 ≤ (x 0 + x 1 - 2 * x 2) ^ 2 := sq_nonneg _
    have hv : x 0 - x 1 = 0 :=
      eq_zero_of_pow_eq_zero (n := 4) (by linarith only [hs, h0, h1, h2, h3, hu_nn])
    have hu : x 0 + x 1 - 2 * x 2 = 0 :=
      sq_eq_zero_iff.mp (by linarith only [hs, h0, h1, h2, h3, hu_nn])
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h01, h12⟩
    rw [show x 0 - x 1 = 0 by linarith, show x 0 + x 1 - 2 * x 2 = 0 by linarith] at hs; linarith

/-- `![laxPoly]` is rank-deficient with Jacobian nullity `≥ 2` on `V_ℝ(laxPoly)`. -/
theorem lax_rankDeficient :
    ∀ p ∈ realVariety ![laxPoly],
      ¬ IsFullRowRankAt ![laxPoly] p ∧ HasNullityGeTwo ![laxPoly] p :=
  rankDeficient_of_nonneg (by decide) laxPoly laxPoly_nonneg

end LaxExample

section Ex7

/-- Two-equation polynomial system in four variables from `ex7`. -/
def ex7Sys : Fin 2 → MvPolynomial (Fin 4) ℝ :=
  ![3 * X 3 * X 0 ^ 3 + 100 * X 1 ^ 4 - 119 * X 2 ^ 2 * X 1 ^ 2 - 6 * X 3 ^ 2 * X 2 * X 1 +
      36 * X 2 ^ 4 + 9 * X 3 ^ 4 + 3 * X 3 * X 0 ^ 2 - 40 * X 1 ^ 2 * X 0 -
      16 * X 2 * X 1 * X 0 + 24 * X 2 ^ 2 * X 0 + 48 * X 3 ^ 2 * X 0 + 71 * X 0 ^ 2 -
      7 * X 1 * X 0 - 20 * X 1 ^ 2 + 2 * X 2 * X 1 + 12 * X 2 ^ 2 - 6 * X 3 ^ 2 - 8 * X 0 -
      7 * X 1 + 3,
    9 * X 3 ^ 4 - 6 * X 3 ^ 2 * X 2 * X 1 + 3 * X 3 * X 0 ^ 3 + 36 * X 2 ^ 4 -
      119 * X 2 ^ 2 * X 1 ^ 2 + 100 * X 1 ^ 4 + 48 * X 3 ^ 2 * X 0 - 3 * X 3 * X 0 ^ 2 +
      24 * X 2 ^ 2 * X 0 - 16 * X 2 * X 1 * X 0 - 40 * X 1 ^ 2 * X 0 - 6 * X 3 ^ 2 +
      12 * X 2 ^ 2 + 2 * X 2 * X 1 - 20 * X 1 ^ 2 - 7 * X 1 * X 0 + 71 * X 0 ^ 2 + 7 * X 1 -
      14 * X 0 + 1]

/-- First generator in the sum-of-squares factorization of `ex7Sys`. -/
def ex7_q1 : MvPolynomial (Fin 4) ℝ := 3 * X 3 ^ 2 + 8 * X 0 - X 1 * X 2 - 1

/-- Second generator in the sum-of-squares factorization of `ex7Sys`. -/
def ex7_q2 : MvPolynomial (Fin 4) ℝ := 10 * X 1 ^ 2 - 6 * X 2 ^ 2 - 2 * X 0 - 1

/-- Third generator in the sum-of-squares factorization of `ex7Sys`. -/
def ex7_q3 : MvPolynomial (Fin 4) ℝ := 3 * X 0 ^ 2 * X 3 + 3 * X 0 - 7 * X 1 + 1

theorem ex7_q1_def : ex7_q1 = 3 * X 3 ^ 2 + 8 * X 0 - X 1 * X 2 - 1 := by unfold ex7_q1; rfl

theorem ex7_q2_def : ex7_q2 = 10 * X 1 ^ 2 - 6 * X 2 ^ 2 - 2 * X 0 - 1 := by unfold ex7_q2; rfl

theorem ex7_q3_def : ex7_q3 = 3 * X 0 ^ 2 * X 3 + 3 * X 0 - 7 * X 1 + 1 := by unfold ex7_q3; rfl

/-- Exact polynomial factorization `ex7Sys 0 = q₁² + q₂² + (x₀ + 1) q₃` and
`ex7Sys 1 = q₁² + q₂² + (x₀ - 1) q₃`. -/
theorem ex7_decomp :
    ex7Sys 0 = ex7_q1 ^ 2 + ex7_q2 ^ 2 + (X 0 + 1) * ex7_q3 ∧
      ex7Sys 1 = ex7_q1 ^ 2 + ex7_q2 ^ 2 + (X 0 - 1) * ex7_q3 := by
  constructor <;>
    · apply MvPolynomial.funext; intro v; unfold ex7Sys
      rw [ex7_q1_def, ex7_q2_def, ex7_q3_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul, map_pow,
        map_ofNat, map_one, eval_X]; ring

/-- The real variety of `ex7Sys` coincides with `V_ℝ(ex7_q1, ex7_q2, ex7_q3)`. -/
theorem ex7_variety_eq : realVariety ex7Sys = realVariety ![ex7_q1, ex7_q2, ex7_q3] := by
  ext x; simp only [mem_realVariety_iff, evalPoly_def]
  have h0 := congrArg (MvPolynomial.eval x.ofLp) ex7_decomp.1
  have h1 := congrArg (MvPolynomial.eval x.ofLp) ex7_decomp.2
  simp only [map_add, map_sub, map_mul, map_pow, eval_X, map_one] at h0 h1
  constructor
  · intro hf; have hf0 := hf 0; have hf1 := hf 1
    have hq3 : MvPolynomial.eval x.ofLp ex7_q3 = 0 := by linarith
    rw [hq3, mul_zero, add_zero] at h0
    have hq1 : MvPolynomial.eval x.ofLp ex7_q1 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [h0, hf0, sq_nonneg (MvPolynomial.eval x.ofLp ex7_q2)])
    have hq2 : MvPolynomial.eval x.ofLp ex7_q2 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [h0, hf0, sq_nonneg (MvPolynomial.eval x.ofLp ex7_q1)])
    intro i; fin_cases i <;> simp [hq1, hq2, hq3]
  · intro hq i
    have hq1 : MvPolynomial.eval x.ofLp ex7_q1 = 0 := hq 0
    have hq2 : MvPolynomial.eval x.ofLp ex7_q2 = 0 := hq 1
    have hq3 : MvPolynomial.eval x.ofLp ex7_q3 = 0 := hq 2
    fin_cases i
    · change MvPolynomial.eval x.ofLp (ex7Sys 0) = 0; rw [h0, hq1, hq2, hq3]; ring
    · change MvPolynomial.eval x.ofLp (ex7Sys 1) = 0; rw [h1, hq1, hq2, hq3]; ring

/-- Every point of `ℝ⁴` gives Jacobian nullity `≥ 2` for `ex7Sys` since `2 + 2 ≤ 4`. -/
theorem ex7_hasNullityGeTwo : ∀ p : EuclideanSpace ℝ (Fin 4), HasNullityGeTwo ex7Sys p :=
  fun p ↦ hasNullityGeTwo_of_add_two_le ex7Sys p (by decide)

/-- At every point `p ∈ V_ℝ(ex7Sys)`, both Jacobian rows are scalar multiples of `∇ ex7_q3(p)`,
so the Jacobian nullity is at least `3`. -/
theorem ex7_nullity_ge_three_on_variety :
    ∀ p ∈ realVariety ex7Sys,
      3 ≤ Module.finrank ℝ (LinearMap.ker (TauCeti.jacobiMatrixAt ex7Sys p.ofLp).mulVecLin) := by
  intro p hp
  have hpq := (mem_realVariety_iff ![ex7_q1, ex7_q2, ex7_q3] p).mp (ex7_variety_eq ▸ hp)
  have hq1 : MvPolynomial.eval p.ofLp ex7_q1 = 0 := hpq 0
  have hq2 : MvPolynomial.eval p.ofLp ex7_q2 = 0 := hpq 1
  have hq3 : MvPolynomial.eval p.ofLp ex7_q3 = 0 := hpq 2
  have hrow : ∀ j : Fin 4,
      TauCeti.jacobiMatrixAt ex7Sys p.ofLp 0 j =
        (p 0 + 1) * MvPolynomial.eval p.ofLp (pderiv j ex7_q3) ∧
      TauCeti.jacobiMatrixAt ex7Sys p.ofLp 1 j =
        (p 0 - 1) * MvPolynomial.eval p.ofLp (pderiv j ex7_q3) := fun j ↦ by
    have hd0 := congrArg (fun q ↦ MvPolynomial.eval p.ofLp (pderiv j q)) ex7_decomp.1
    have hd1 := congrArg (fun q ↦ MvPolynomial.eval p.ofLp (pderiv j q)) ex7_decomp.2
    simp only [sq, map_add, map_sub, map_mul, pderiv_mul, eval_X, map_one, hq1, hq2, hq3,
      mul_zero, zero_mul, add_zero, zero_add] at hd0 hd1
    exact ⟨by simpa [TauCeti.jacobiMatrixAt_apply] using hd0,
      by simpa [TauCeti.jacobiMatrixAt_apply] using hd1⟩
  let T := (TauCeti.jacobiMatrixAt ex7Sys p.ofLp).mulVecLin
  have hrange : LinearMap.range T ≤
      Submodule.span ℝ ({![p 0 + 1, p 0 - 1]} : Set (Fin 2 → ℝ)) := by
    rintro y ⟨v, rfl⟩; rw [Submodule.mem_span_singleton]
    refine ⟨∑ j : Fin 4, MvPolynomial.eval p.ofLp (pderiv j ex7_q3) * v j, ?_⟩
    ext i; simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    fin_cases i
    · exact Finset.sum_congr rfl fun j _ ↦ by
        change _ * ![p 0 + 1, p 0 - 1] 0 = TauCeti.jacobiMatrixAt ex7Sys p.ofLp 0 j * v j
        rw [(hrow j).1]; simp; ring
    · exact Finset.sum_congr rfl fun j _ ↦ by
        change _ * ![p 0 + 1, p 0 - 1] 1 = TauCeti.jacobiMatrixAt ex7Sys p.ofLp 1 j * v j
        rw [(hrow j).2]; simp; ring
  have hrle : Module.finrank ℝ (LinearMap.range T) ≤ 1 :=
    (Submodule.finrank_mono hrange).trans ((finrank_span_le_card _).trans (by simp))
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hdom : Module.finrank ℝ (Fin 4 → ℝ) = 4 := Module.finrank_fin_fun ℝ
  dsimp only [T] at hrle hrn; omega

/-- `V_ℝ(ex7Sys)` is nonempty (via IVT on `x₁ ∈ [0, 1 / 3]` with `x₂ = 0`). -/
theorem ex7_nonempty : (realVariety ex7Sys).Nonempty := by
  let g : ℝ → ℝ := fun t ↦
    3 * (5 * t ^ 2 - 1 / 2) ^ 2 * Real.sqrt ((5 - 40 * t ^ 2) / 3) +
      3 * (5 * t ^ 2 - 1 / 2) - 7 * t + 1
  have hcont : Continuous g :=
    ((((continuous_const.mul (continuous_pow 2)).sub continuous_const).pow 2).const_mul 3 |>.mul
      (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).div_const 3).sqrt)).add
      ((continuous_const.mul (continuous_pow 2)).sub continuous_const |>.const_mul 3) |>.sub
      (continuous_const.mul continuous_id) |>.add continuous_const
  have hg0 : 0 < g 0 := by
    have hsqrt : (2 / 3 : ℝ) < Real.sqrt (5 / 3) := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 / 3 : ℝ) ^ 2 < 5 / 3)
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)] using h
    have heq : g 0 = 3 / 4 * Real.sqrt (5 / 3) - 1 / 2 := by
      dsimp only [g]; rw [show (5 - 40 * (0 : ℝ) ^ 2) / 3 = 5 / 3 by norm_num]; ring
    linarith
  have hg13 : g (1 / 3) < 0 := by
    have hsqrt : Real.sqrt (5 / 27) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have heq : g (1 / 3) =
        3 * (1 / 18 : ℝ) ^ 2 * Real.sqrt (5 / 27) + 3 * (1 / 18) - 7 / 3 + 1 := by
      dsimp only [g]; rw [show (5 - 40 * (1 / 3 : ℝ) ^ 2) / 3 = 5 / 27 by norm_num]; ring
    nlinarith [heq, hsqrt, Real.sqrt_nonneg (5 / 27)]
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 3)
    hcont.continuousOn (⟨hg13.le, hg0.le⟩ : (0 : ℝ) ∈ Set.Icc (g (1 / 3)) (g 0))
  have hsqrt_sq : Real.sqrt ((5 - 40 * t ^ 2) / 3) ^ 2 = (5 - 40 * t ^ 2) / 3 :=
    Real.sq_sqrt (by nlinarith [ht.1, ht.2])
  let x : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![5 * t ^ 2 - 1 / 2, t, 0, Real.sqrt ((5 - 40 * t ^ 2) / 3)]
  have hq1 : evalPoly ex7_q1 x = 0 := by
    simp only [evalPoly_def, ex7_q1_def, map_sub, map_add, map_mul, map_pow, map_ofNat,
      map_one, eval_X]
    change 3 * Real.sqrt ((5 - 40 * t ^ 2) / 3) ^ 2 + 8 * (5 * t ^ 2 - 1 / 2) - t * 0 - 1 = 0
    rw [hsqrt_sq]; ring
  have hq2 : evalPoly ex7_q2 x = 0 := by
    simp only [evalPoly_def, ex7_q2_def, map_sub, map_mul, map_pow, map_ofNat, map_one, eval_X]
    change 10 * t ^ 2 - 6 * (0 : ℝ) ^ 2 - 2 * (5 * t ^ 2 - 1 / 2) - 1 = 0; ring
  have hq3 : evalPoly ex7_q3 x = 0 := by
    simp only [evalPoly_def, ex7_q3_def, map_add, map_sub, map_mul, map_pow, map_ofNat,
      map_one, eval_X]; exact hgt
  refine ⟨x, ex7_variety_eq.symm ▸ (mem_realVariety_iff ![ex7_q1, ex7_q2, ex7_q3] x).mpr ?_⟩
  intro i; fin_cases i <;> [exact hq1; exact hq2; exact hq3]

end Ex7

section Ex8

/-- Four-equation polynomial system in six variables from `ex8`. -/
def ex8Sys : Fin 4 → MvPolynomial (Fin 6) ℝ :=
  ![X 0 ^ 3 - 16 * X 2 * X 0 ^ 2 + 100 * X 1 ^ 2 * X 0 + 160 * X 3 * X 1 * X 0 +
      64 * X 2 ^ 2 * X 0 + 64 * X 3 ^ 2 * X 0 - 14 * X 0 ^ 2 + 20 * X 1 * X 0 +
      112 * X 2 * X 0 + 16 * X 3 * X 0 - 4 * X 2 * X 4 - 3 * X 3 * X 4 + 50 * X 0 -
      8 * X 2 + 1,
    X 1 * X 0 ^ 3 - 16 * X 2 * X 1 * X 0 ^ 2 + 100 * X 1 ^ 3 * X 0 + 160 * X 3 * X 1 ^ 2 * X 0 +
      64 * X 2 ^ 2 * X 1 * X 0 + 64 * X 3 ^ 2 * X 1 * X 0 - 14 * X 1 * X 0 ^ 2 +
      20 * X 1 ^ 2 * X 0 + 112 * X 2 * X 1 * X 0 + 16 * X 3 * X 1 * X 0 - 4 * X 1 * X 2 * X 4 -
      3 * X 1 * X 3 * X 4 - X 0 ^ 2 + 50 * X 1 * X 0 + 16 * X 2 * X 0 - 100 * X 1 ^ 2 -
      8 * X 2 * X 1 - 160 * X 3 * X 1 - 64 * X 2 ^ 2 - 64 * X 3 ^ 2 + 14 * X 0 - 19 * X 1 -
      112 * X 2 - 16 * X 3 - 50,
    -6 * X 3 * X 0 + 2 * X 1 - 7 * X 4 + 1, -2 * X 5 * X 0 - 4 * X 3 * X 2 + 3 * X 4 + 1]

/-- Every point of `ℝ⁶` gives Jacobian nullity `≥ 2` for `ex8Sys` since `4 + 2 ≤ 6`. -/
theorem ex8_hasNullityGeTwo : ∀ p : EuclideanSpace ℝ (Fin 6), HasNullityGeTwo ex8Sys p :=
  fun p ↦ hasNullityGeTwo_of_add_two_le ex8Sys p (by decide)

/-- Polynomial elimination identity between the first two equations of `ex8Sys`. -/
theorem ex8_elim_identity :
    ex8Sys 1 - X 1 * ex8Sys 0 =
      -((X 0 - 8 * X 2 - 7) ^ 2 + (10 * X 1 + 8 * X 3 + 1) ^ 2) := by
  apply MvPolynomial.funext; intro v; unfold ex8Sys
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul, map_pow,
    map_neg, map_ofNat, map_one, eval_X]; ring

/-- At every point `p ∈ V_ℝ(ex8Sys)`, row `1` of the Jacobian equals `p 1` times row `0`, so
the Jacobian nullity is at least `3`. -/
theorem ex8_nullity_ge_three_on_variety :
    ∀ p ∈ realVariety ex8Sys,
      3 ≤ Module.finrank ℝ (LinearMap.ker (TauCeti.jacobiMatrixAt ex8Sys p.ofLp).mulVecLin) := by
  intro p hp
  have hp' := (mem_realVariety_iff ex8Sys p).mp hp
  have hf0 : MvPolynomial.eval p.ofLp (ex8Sys 0) = 0 := by simpa [evalPoly_def] using hp' 0
  have hf1 : MvPolynomial.eval p.ofLp (ex8Sys 1) = 0 := by simpa [evalPoly_def] using hp' 1
  have helim_eval := congrArg (MvPolynomial.eval p.ofLp) ex8_elim_identity
  simp only [map_sub, map_mul, map_neg, map_add, map_pow, eval_X, map_ofNat, map_one,
    hf0, hf1, mul_zero, sub_zero] at helim_eval
  have ha0 : p.ofLp 0 - 8 * p.ofLp 2 - 7 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [helim_eval, sq_nonneg (10 * p.ofLp 1 + 8 * p.ofLp 3 + 1)])
  have hb0 : 10 * p.ofLp 1 + 8 * p.ofLp 3 + 1 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [helim_eval, sq_nonneg (p.ofLp 0 - 8 * p.ofLp 2 - 7)])
  have hrow : ∀ j : Fin 6,
      TauCeti.jacobiMatrixAt ex8Sys p.ofLp 1 j =
        p 1 * TauCeti.jacobiMatrixAt ex8Sys p.ofLp 0 j := fun j ↦ by
    have hd := congrArg (fun q ↦ MvPolynomial.eval p.ofLp (pderiv j q)) ex8_elim_identity
    simp only [sq, map_sub, map_neg, map_add, map_mul, pderiv_mul, eval_X, map_ofNat, map_one,
      hf0, ha0, hb0, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at hd
    simpa [TauCeti.jacobiMatrixAt_apply] using eq_of_sub_eq_zero hd
  let T := (TauCeti.jacobiMatrixAt ex8Sys p.ofLp).mulVecLin
  let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ y 1 - p 1 * y 0
      map_add' := fun u v ↦ by simp; ring
      map_smul' := fun c u ↦ by simp; ring }
  have hrange : LinearMap.range T ≤ LinearMap.ker φ := by
    rintro y ⟨v, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, φ, T,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hrow]
    have hsum : (∑ j : Fin 6, p 1 * TauCeti.jacobiMatrixAt ex8Sys p.ofLp 0 j * v j) =
        p 1 * ∑ j : Fin 6, TauCeti.jacobiMatrixAt ex8Sys p.ofLp 0 j * v j := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    exact sub_eq_zero.mpr hsum
  have hker_phi : Module.finrank ℝ (LinearMap.ker φ) = 3 := by
    have hsurj : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun r _ ↦ ⟨![0, r, 0, 0], by simp [φ]⟩
    have hrn_phi := LinearMap.finrank_range_add_finrank_ker φ
    have hcod_phi : Module.finrank ℝ (Fin 4 → ℝ) = 4 := Module.finrank_fin_fun ℝ
    have hr_phi : Module.finrank ℝ (LinearMap.range φ) = 1 := by
      rw [hsurj, finrank_top, Module.finrank_self]
    omega
  have hrle : Module.finrank ℝ (LinearMap.range T) ≤ 3 :=
    (Submodule.finrank_mono hrange).trans hker_phi.le
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hdom : Module.finrank ℝ (Fin 6 → ℝ) = 6 := Module.finrank_fin_fun ℝ
  dsimp only [T] at hrle hrn; omega

/-- Exact rational witness point in `V_ℝ(ex8Sys)`. -/
theorem ex8_point_mem :
    WithLp.toLp 2 ![294 / 37, -1 / 10, 35 / 296, 0, 4 / 35, (47 / 35) / (588 / 37)] ∈
      realVariety ex8Sys := by
  rw [mem_realVariety_iff]; intro i; simp only [evalPoly_toLp]; unfold ex8Sys
  fin_cases i
  · simp [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, eval_X]; norm_num
  · simp [map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X]; norm_num
  · simp [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one, eval_X]; norm_num
  · simp [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one, eval_X]; norm_num

/-- `V_ℝ(ex8Sys)` is nonempty. -/
theorem ex8_nonempty : (realVariety ex8Sys).Nonempty := ⟨_, ex8_point_mem⟩

end Ex8

section ChoiLam

/-- Choi–Lam quartic polynomial `x₀² x₁² + x₀² x₂² + x₁² x₂² - 4 x₀ x₁ x₂ + 1`. -/
def choiLamPoly : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2 - 4 * X 0 * X 1 * X 2 + 1

theorem choiLamPoly_def :
    choiLamPoly =
      X 0 ^ 2 * X 1 ^ 2 + X 0 ^ 2 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 2 - 4 * X 0 * X 1 * X 2 + 1 := by
  unfold choiLamPoly; rfl

@[simp]
theorem evalPoly_choiLamPoly (p : EuclideanSpace ℝ (Fin 3)) :
    evalPoly choiLamPoly p =
      p 0 ^ 2 * p 1 ^ 2 + p 0 ^ 2 * p 2 ^ 2 + p 1 ^ 2 * p 2 ^ 2 - 4 * p 0 * p 1 * p 2 + 1 := by
  simp [choiLamPoly_def, evalPoly_def]

/-- Exact sum-of-squares-and-excess decomposition of `choiLamPoly` in absolute values. -/
theorem choiLam_abs_eq (p : EuclideanSpace ℝ (Fin 3)) :
    evalPoly choiLamPoly p =
      (|p 0| * |p 1| - |p 0| * |p 2|) ^ 2 + (|p 1| * |p 2| - 1) ^ 2 +
        2 * (|p 1| * |p 2|) * (|p 0| - 1) ^ 2 +
        4 * (|p 0| * |p 1| * |p 2| - p 0 * p 1 * p 2) := by
  rw [evalPoly_choiLamPoly]; ring_nf; simp only [sq_abs]

/-- The Choi–Lam polynomial is everywhere nonnegative on `EuclideanSpace ℝ (Fin 3)`. -/
theorem choiLam_nonneg (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ evalPoly choiLamPoly p := by
  rw [choiLam_abs_eq]
  have h1 : 0 ≤ (|p 0| * |p 1| - |p 0| * |p 2|) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (|p 1| * |p 2| - 1) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ 2 * (|p 1| * |p 2|) * (|p 0| - 1) ^ 2 := by positivity
  have h4 : p 0 * p 1 * p 2 ≤ |p 0| * |p 1| * |p 2| := by
    simpa [abs_mul] using le_abs_self (p 0 * p 1 * p 2)
  linarith only [h1, h2, h3, h4]

/-- The real variety of `choiLamPoly` consists of the four isolated points
`{(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)}`. -/
theorem choiLam_variety_eq (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ realVariety ![choiLamPoly] ↔
      p ∈ ({WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, -1, -1],
        WithLp.toLp 2 ![-1, 1, -1], WithLp.toLp 2 ![-1, -1, 1]} :
          Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [mem_realVariety_iff, Fin.forall_fin_one, Matrix.cons_val_zero]
  constructor
  · intro hp; rw [choiLam_abs_eq] at hp
    have h1 : 0 ≤ (|p 0| * |p 1| - |p 0| * |p 2|) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (|p 1| * |p 2| - 1) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ 2 * (|p 1| * |p 2|) * (|p 0| - 1) ^ 2 := by positivity
    have h4 : 0 ≤ 4 * (|p 0| * |p 1| * |p 2| - p 0 * p 1 * p 2) := by
      linarith [show p 0 * p 1 * p 2 ≤ |p 0| * |p 1| * |p 2| by
        simpa [abs_mul] using le_abs_self (p 0 * p 1 * p 2)]
    have hbc1 : |p 1| * |p 2| = 1 := by
      linarith [sq_eq_zero_iff.mp (by linarith : (|p 1| * |p 2| - 1) ^ 2 = 0)]
    have ha1 : |p 0| = 1 := by
      have hsq : 2 * (|p 1| * |p 2|) * (|p 0| - 1) ^ 2 = 0 := by linarith
      rw [hbc1, mul_one] at hsq
      linarith [sq_eq_zero_iff.mp (by linarith : (|p 0| - 1) ^ 2 = 0)]
    have hbc_eq : |p 1| = |p 2| := by
      have hsq : (|p 0| * |p 1| - |p 0| * |p 2|) ^ 2 = 0 := by linarith
      rw [ha1, one_mul, one_mul] at hsq; linarith [sq_eq_zero_iff.mp hsq]
    have hb1 : |p 1| = 1 := by nlinarith [hbc1, hbc_eq, abs_nonneg (p 1)]
    have hc1 : |p 2| = 1 := hbc_eq.symm.trans hb1
    have hprod : p 0 * p 1 * p 2 = 1 := by
      have h4z : 4 * (|p 0| * |p 1| * |p 2| - p 0 * p 1 * p 2) = 0 := by linarith
      rw [ha1, hb1, hc1] at h4z; linarith
    have hpt : ∀ a b c : ℝ, p 0 = a → p 1 = b → p 2 = c → p = WithLp.toLp 2 ![a, b, c] :=
      fun a b c h0 h1 h2 ↦ by ext i; fin_cases i <;> simp [h0, h1, h2]
    rcases (abs_eq zero_le_one).mp ha1 with hp0 | hp0 <;>
      rcases (abs_eq zero_le_one).mp hb1 with hp1 | hp1 <;>
      rcases (abs_eq zero_le_one).mp hc1 with hp2 | hp2 <;>
      first
      | (rw [hp0, hp1, hp2] at hprod; linarith)
      | (left; exact hpt _ _ _ hp0 hp1 hp2)
      | (right; left; exact hpt _ _ _ hp0 hp1 hp2)
      | (right; right; left; exact hpt _ _ _ hp0 hp1 hp2)
      | (right; right; right; exact hpt _ _ _ hp0 hp1 hp2)
  · intro hp; rcases hp with rfl | rfl | rfl | rfl <;> (rw [evalPoly_choiLamPoly]; norm_num)

/-- `![choiLamPoly]` fails full row rank and has Jacobian nullity `≥ 2` at all four points of its
real variety. -/
theorem choiLam_rankDeficient :
    ∀ p ∈ realVariety ![choiLamPoly],
      ¬ IsFullRowRankAt ![choiLamPoly] p ∧ HasNullityGeTwo ![choiLamPoly] p :=
  rankDeficient_of_nonneg (by decide) choiLamPoly choiLam_nonneg

end ChoiLam

end Papers.arxiv_2101_12453
