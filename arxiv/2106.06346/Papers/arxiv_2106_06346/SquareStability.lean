module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihong Xia, Tingjie Zhou, "Symmetry in
   n-body problem via group representations", arXiv:2106.06346,
   https://arxiv.org/abs/2106.06346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06346.SquareStabilityBlocks
public import Papers.arxiv_2106_06346.SquareStabilityHessian

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Spectral Instability and 6D Elliptic Direction of the Four-Body Square

This module completes the linear stability analysis of the equal-mass planar four-body square
relative equilibrium from Zhihong Xia and Tingjie Zhou, *Symmetry in $n$-body problem via group
representations* (`arXiv:2106.06346`), under standard Lean axioms, building on
`Papers.«arxiv-2106.06346».SquareStabilityBlocks`.

## Main declarations

- `squareStabEig_re_signs`, `squareStabEig_nonzero_re`, `squareLinMat16_spectrally_unstable`,
  `squareLinMat16_exponentially_growing_solution`: spectral instability via positive real-part
  roots and an explicit exponentially growing linearized ODE trajectory.
- `squareStabEig_elliptic_pure_imag`, `squareLinMat16_elliptic_count`,
  `finrank_ker_squareLinMat16_elliptic`, `finrank_ker_squareLinMat16_gen_elliptic`: algebraic
  count $6$ of nonzero purely imaginary eigenvalues and exact $6$-dimensional generalized elliptic
  subspace (with $4$-dimensional non-secular elliptic eigenspace).

## Source correspondence

From `main_rev.tex` (`arXiv:2106.06346`, §4.2, lines 1375–1381):
- Instability and $6$-dimensional elliptic direction: `squareStabEig_re_signs`,
  `squareStabEig_nonzero_re`, `squareLinMat16_spectrally_unstable`,
  `squareLinMat16_exponentially_growing_solution`, `squareStabEig_elliptic_pure_imag`,
  `squareLinMat16_elliptic_count`, `finrank_ker_squareLinMat16_elliptic`,
  `finrank_ker_squareLinMat16_gen_elliptic`.
-/

public section

namespace Papers.arxiv_2106_06346

open scoped BigOperators InnerProductSpace Matrix Polynomial

private lemma sqrt2_pos' : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two

private lemma e22s0 : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 := by decide
private lemma e22s1 : (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 := by decide
private lemma e22s2 : (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 := by decide
private lemma e22s3 : (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 := by decide

/-! ### Linear/Spectral Instability, Exponentially Growing Solution, and 6D Elliptic Direction -/

/-- Exact sign and vanishing classification of the real parts of the sixteen eigenvalues
`squareStabEig`: indices $4, 6, 13, 15$ have strictly positive real part, indices $5, 7, 12, 14$
have strictly negative real part, and indices $0, 1, 2, 3, 8, 9, 10, 11$ have zero real part. -/
theorem squareStabEig_re_signs :
    (∀ k ∈ ({4, 6, 13, 15} : Finset (Fin 16)), 0 < (squareStabEig k).re) ∧
      (∀ k ∈ ({5, 7, 12, 14} : Finset (Fin 16)), (squareStabEig k).re < 0) ∧
      (∀ k ∈ ({0, 1, 2, 3, 8, 9, 10, 11} : Finset (Fin 16)), (squareStabEig k).re = 0) := by
  have hp : 0 < squareMode2RootPlus.re := squareMode2RootPlus_re_pos
  have hm : 0 < squareMode2RootMinus.re := squareMode2RootMinus_re_pos
  have hrpow : 0 < Real.rpow 2 (1 / 4 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  have hsimp_eig : ∀ j : Fin 16, (squareStabEig j).re =
      ![0, 0, 0, 0,
        squareMode2RootPlus.re / 8,
        -(squareMode2RootPlus.re / 8),
        squareMode2RootMinus.re / 8,
        -(squareMode2RootMinus.re / 8),
        0, 0, 0, 0,
        -(Real.rpow 2 (1 / 4 : ℝ) / 4),
        Real.rpow 2 (1 / 4 : ℝ) / 4,
        -(Real.rpow 2 (1 / 4 : ℝ) / 4),
        Real.rpow 2 (1 / 4 : ℝ) / 4] j := by
    intro j; fin_cases j <;> simp [squareStabEig_def]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [hsimp_eig]
    fin_cases k <;> simp at hk
    · change 0 < squareMode2RootPlus.re / 8; positivity
    · change 0 < squareMode2RootMinus.re / 8; positivity
    · change 0 < Real.rpow 2 (1 / 4 : ℝ) / 4; positivity
    · change 0 < Real.rpow 2 (1 / 4 : ℝ) / 4; positivity
  · intro k hk
    rw [hsimp_eig]
    fin_cases k <;> simp at hk
    · change -(squareMode2RootPlus.re / 8) < 0; linarith [hp]
    · change -(squareMode2RootMinus.re / 8) < 0; linarith [hm]
    · change -(Real.rpow 2 (1 / 4 : ℝ) / 4) < 0; linarith [hrpow]
    · change -(Real.rpow 2 (1 / 4 : ℝ) / 4) < 0; linarith [hrpow]
  · intro k hk
    rw [hsimp_eig]
    fin_cases k <;> simp at hk
    all_goals rfl

/-- All eight hyperbolic/loxo-dromic eigenvalues $\lambda_5', \lambda_6', \lambda_7', \lambda_8'$
and $\lambda_{13}', \lambda_{14}', \lambda_{15}', \lambda_{16}'$ have nonzero real parts. -/
theorem squareStabEig_nonzero_re (k : Fin 16)
    (hk : k ∈ ({4, 5, 6, 7, 12, 13, 14, 15} : Finset (Fin 16))) :
    (squareStabEig k).re ≠ 0 := by
  obtain ⟨hpos, hneg, _⟩ := squareStabEig_re_signs
  fin_cases k <;> simp at hk
  · exact (hpos 4 (by simp)).ne'
  · exact (hneg 5 (by simp)).ne
  · exact (hpos 6 (by simp)).ne'
  · exact (hneg 7 (by simp)).ne
  · exact (hneg 12 (by simp)).ne
  · exact (hpos 13 (by simp)).ne'
  · exact (hneg 14 (by simp)).ne
  · exact (hpos 15 (by simp)).ne'

/-- Spectral instability of the linearized rotating-frame square relative equilibrium: there exists
a complex root $\lambda$ of the characteristic polynomial with strictly positive real part
$0 < \lambda.\mathrm{re}$ (witnessed explicitly by $\lambda_{14}' = \frac{2^{1/4}}{4} +
\frac{\sqrt{2 + 4\sqrt{2}}}{8} i$). -/
theorem squareLinMat16_spectrally_unstable :
    ∃ lam : ℂ, (squareLinMat16.map Complex.ofRealHom).charpoly.IsRoot lam ∧ 0 < lam.re := by
  refine ⟨squareStabEig 13, ?_, squareStabEig_re_signs.1 13 (by simp)⟩
  rw [charpoly_squareLinMat16_complex, Polynomial.IsRoot.def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (13 : Fin 16)) (by simp)

private lemma blockB4_ode_sol (t : ℝ) :
    let r : ℝ := Real.rpow 2 (1 / 4 : ℝ) / 4
    let w : ℝ := squareAngularVel
    let y : Fin 4 → ℝ := ![Real.exp (r * t) * Real.cos (w * t),
      -Real.exp (r * t) * Real.sin (w * t),
      Real.exp (r * t) * (r * Real.cos (w * t) - w * Real.sin (w * t)),
      Real.exp (r * t) * (-r * Real.sin (w * t) - w * Real.cos (w * t))]
    HasDerivAt (fun s : ℝ ↦
      ![Real.exp (r * s) * Real.cos (w * s),
        -Real.exp (r * s) * Real.sin (w * s),
        Real.exp (r * s) * (r * Real.cos (w * s) - w * Real.sin (w * s)),
        Real.exp (r * s) * (-r * Real.sin (w * s) - w * Real.cos (w * s))])
      (squareBlockB4 *ᵥ y) t := by
  set r : ℝ := Real.rpow 2 (1 / 4 : ℝ) / 4
  set w : ℝ := squareAngularVel
  have hr2 : r ^ 2 = Real.sqrt 2 / 16 := by
    rw [show r = Real.rpow 2 (1 / 4 : ℝ) / 4 from rfl, div_pow, rpow_fourth_sq]; norm_num
  have hcos : HasDerivAt (fun s ↦ Real.cos (w * s)) (-(w * Real.sin (w * t))) t := by
    have hl : HasDerivAt (fun s ↦ w * s) w t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul w
    exact (Real.hasDerivAt_cos (w * t)).comp t hl |>.congr_deriv (by ring)
  have hsin : HasDerivAt (fun s ↦ Real.sin (w * s)) (w * Real.cos (w * t)) t := by
    have hl : HasDerivAt (fun s ↦ w * s) w t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul w
    exact (Real.hasDerivAt_sin (w * t)).comp t hl |>.congr_deriv (by ring)
  have hexp : HasDerivAt (fun s ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t := by
    have hl : HasDerivAt (fun s ↦ r * s) r t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul r
    exact (Real.hasDerivAt_exp (r * t)).comp t hl |>.congr_deriv (by ring)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · change HasDerivAt (fun s ↦ Real.exp (r * s) * Real.cos (w * s)) _ t
    refine (hexp.mul hcos).congr_deriv ?_
    simp [squareBlockB4_def, squareBlock4_def, squareL4'_def, planarJ_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, Matrix.reindex_apply, Matrix.submatrix_apply, e22s0, e22s1,
      e22s2, e22s3, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    ring
  · change HasDerivAt (fun s ↦ -Real.exp (r * s) * Real.sin (w * s)) _ t
    refine (hexp.neg.mul hsin).congr_deriv ?_
    simp [squareBlockB4_def, squareBlock4_def, squareL4'_def, planarJ_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, Matrix.reindex_apply, Matrix.submatrix_apply, e22s0, e22s1,
      e22s2, e22s3, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    ring
  · change HasDerivAt (fun s ↦ Real.exp (r * s) * (r * Real.cos (w * s) - w * Real.sin (w * s)))
      _ t
    have hsub := (hcos.const_mul r).sub (hsin.const_mul w)
    refine (hexp.mul hsub).congr_deriv ?_
    simp [squareBlockB4_def, squareBlock4_def, squareL4'_def, planarJ_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, Matrix.reindex_apply, Matrix.submatrix_apply, e22s0, e22s1,
      e22s2, e22s3, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    linear_combination Real.exp (r * t) * Real.cos (w * t) * hr2
  · change HasDerivAt
      (fun s ↦ Real.exp (r * s) * (-r * Real.sin (w * s) - w * Real.cos (w * s))) _ t
    have hsub := (hsin.const_mul (-r)).sub (hcos.const_mul w)
    refine (hexp.mul hsub).congr_deriv ?_
    simp [squareBlockB4_def, squareBlock4_def, squareL4'_def, planarJ_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four, Matrix.reindex_apply, Matrix.submatrix_apply, e22s0, e22s1,
      e22s2, e22s3, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    linear_combination -Real.exp (r * t) * Real.sin (w * t) * hr2

/-- Explicit nonzero real solution $z : \mathbb{R} \to (\mathrm{Fin}\, 16 \to \mathbb{R})$ to the
linearized ODE $\dot{z}(t) = A_{16} z(t)$ with $z(0) \ne 0$ whose Euclidean norm grows
exponentially as $e^{(2^{1/4}/4) t} \|z(0)\|$, making the norm unbounded as $t \to +\infty$. -/
theorem squareLinMat16_exponentially_growing_solution :
    ∃ z : ℝ → (Fin 16 → ℝ),
      (∀ t : ℝ, HasDerivAt z (squareLinMat16 *ᵥ z t) t) ∧
      z 0 ≠ 0 ∧
      (∀ t : ℝ, ∑ i : Fin 16, (z t i) ^ 2 =
        Real.exp ((Real.rpow 2 (1 / 4 : ℝ) / 4) * (2 * t)) * ∑ i : Fin 16, (z 0 i) ^ 2) ∧
      (∀ B : ℝ, ∃ t : ℝ, 0 ≤ t ∧ B < ∑ i : Fin 16, (z t i) ^ 2) := by
  set r : ℝ := Real.rpow 2 (1 / 4 : ℝ) / 4
  set w : ℝ := squareAngularVel
  let y4 : ℝ → (Fin 4 → ℝ) := fun t ↦
    ![Real.exp (r * t) * Real.cos (w * t),
      -Real.exp (r * t) * Real.sin (w * t),
      Real.exp (r * t) * (r * Real.cos (w * t) - w * Real.sin (w * t)),
      Real.exp (r * t) * (-r * Real.sin (w * t) - w * Real.cos (w * t))]
  let z_blk : ℝ → (Fin 16 → ℝ) := fun t idx ↦
    let p := perm4x4To16.symm idx
    if p.2 = 3 then y4 t p.1 else 0
  let z : ℝ → (Fin 16 → ℝ) := fun t ↦ squareStabBasis16 *ᵥ z_blk t
  have hz_blk_deriv : ∀ t : ℝ, HasDerivAt z_blk
      (Matrix.reindex perm4x4To16 perm4x4To16 (Matrix.blockDiagonal squareBlockFam) *ᵥ z_blk t)
      t := fun t ↦ by
    rw [hasDerivAt_pi]
    intro idx
    by_cases h3 : (perm4x4To16.symm idx).2 = 3
    · have hfn : (fun s ↦ z_blk s idx) = fun s ↦ y4 s (perm4x4To16.symm idx).1 := by
        ext s; simp [z_blk, h3]
      rw [hfn]
      have hd := (hasDerivAt_pi.mp (blockB4_ode_sol t)) (perm4x4To16.symm idx).1
      refine hd.congr_deriv ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← perm4x4To16.sum_comp, Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single (3 : Fin 4)
        (fun b _ hb3 ↦ Finset.sum_eq_zero fun j _ ↦ by simp [z_blk, hb3])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [z_blk, Equiv.symm_apply_apply, Matrix.blockDiagonal_apply, h3, ↓reduceIte,
        squareBlockFam_three, squareBlockB4_def]
      congr 1
    · have hfn : (fun s ↦ z_blk s idx) = fun _ ↦ 0 := by ext s; simp [z_blk, h3]
      rw [hfn]
      refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      symm
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← perm4x4To16.sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hb3 : b = 3
      · subst hb3
        simp [Matrix.blockDiagonal_apply, h3]
      · simp [z_blk, hb3]
  have hlin_conj : squareLinMat16 * squareStabBasis16 =
      squareStabBasis16 *
        Matrix.reindex perm4x4To16 perm4x4To16 (Matrix.blockDiagonal squareBlockFam) := by
    calc
      squareLinMat16 * squareStabBasis16
          = (squareStabBasis16 * squareStabBasis16ᵀ) * (squareLinMat16 * squareStabBasis16) := by
            rw [squareStabBasis16_mul_transpose_self, Matrix.one_mul]
      _ = squareStabBasis16 * (squareStabBasis16ᵀ * squareLinMat16 * squareStabBasis16) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [squareStabBasis16_conj_squareLinMat16]
  have hnorm_orth : ∀ v : Fin 16 → ℝ,
      ∑ i : Fin 16, ((squareStabBasis16 *ᵥ v) i) ^ 2 = ∑ i : Fin 16, (v i) ^ 2 := fun v ↦ by
    have hdot : (squareStabBasis16 *ᵥ v) ⬝ᵥ (squareStabBasis16 *ᵥ v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        squareStabBasis16_transpose_mul_self, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  have hsum_blk : ∀ t : ℝ, ∑ i : Fin 16, (z_blk t i) ^ 2 =
      Real.exp (r * (2 * t)) * (1 + r ^ 2 + w ^ 2) := fun t ↦ by
    rw [← perm4x4To16.sum_comp, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single (3 : Fin 4)
      (fun b _ hb3 ↦ Finset.sum_eq_zero fun j _ ↦ by simp [z_blk, hb3])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have h4 : ∑ j : Fin 4, z_blk t (perm4x4To16 (j, 3)) ^ 2 =
        y4 t 0 ^ 2 + y4 t 1 ^ 2 + y4 t 2 ^ 2 + y4 t 3 ^ 2 := by
      rw [Fin.sum_univ_four]
      simp [z_blk]
    rw [h4]
    simp only [y4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    have hcs := Real.cos_sq_add_sin_sq (w * t)
    have hexp2 : Real.exp (r * t) ^ 2 = Real.exp (r * (2 * t)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc
      (Real.exp (r * t) * Real.cos (w * t)) ^ 2 +
          (-Real.exp (r * t) * Real.sin (w * t)) ^ 2 +
          (Real.exp (r * t) * (r * Real.cos (w * t) - w * Real.sin (w * t))) ^ 2 +
          (Real.exp (r * t) * (-r * Real.sin (w * t) - w * Real.cos (w * t))) ^ 2
          = Real.exp (r * t) ^ 2 * ((Real.cos (w * t) ^ 2 + Real.sin (w * t) ^ 2) *
              (1 + r ^ 2 + w ^ 2)) := by ring
      _ = Real.exp (r * (2 * t)) * (1 + r ^ 2 + w ^ 2) := by rw [hcs, one_mul, hexp2]
  have hnorm_eq : ∀ t : ℝ, ∑ i : Fin 16, (z t i) ^ 2 =
      Real.exp (r * (2 * t)) * ∑ i : Fin 16, (z 0 i) ^ 2 := fun t ↦ by
    change ∑ i : Fin 16, ((squareStabBasis16 *ᵥ z_blk t) i) ^ 2 =
      Real.exp (r * (2 * t)) * ∑ i : Fin 16, ((squareStabBasis16 *ᵥ z_blk 0) i) ^ 2
    rw [hnorm_orth, hnorm_orth, hsum_blk t, hsum_blk 0]
    simp [mul_zero, Real.exp_zero]
  refine ⟨z, fun t ↦ ?_, ?_, hnorm_eq, ?_⟩
  · have hlin := (Matrix.mulVecLin squareStabBasis16).toContinuousLinearMap.hasFDerivAt
      |>.comp_hasDerivAt t (hz_blk_deriv t)
    refine hlin.congr_deriv ?_
    change squareStabBasis16 *ᵥ
        (Matrix.reindex perm4x4To16 perm4x4To16 (Matrix.blockDiagonal squareBlockFam) *ᵥ z_blk t) =
      squareLinMat16 *ᵥ (squareStabBasis16 *ᵥ z_blk t)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hlin_conj]
  · intro hz0
    have h0 : z_blk 0 = 0 := by
      have h1 := congrArg (fun v ↦ squareStabBasis16ᵀ *ᵥ v) hz0
      simpa [z, Matrix.mulVec_mulVec, squareStabBasis16_transpose_mul_self] using h1
    have h00 := congrFun h0 (perm4x4To16 (0, 3))
    simp [z_blk, y4] at h00
  · intro B
    have hr_pos : 0 < r := div_pos (Real.rpow_pos_of_pos zero_lt_two _) (by norm_num)
    set c : ℝ := ∑ i : Fin 16, (z 0 i) ^ 2
    have hsum0 : 0 < c := by
      change 0 < ∑ i : Fin 16, ((squareStabBasis16 *ᵥ z_blk 0) i) ^ 2
      rw [hnorm_orth, hsum_blk 0]
      simp only [mul_zero, Real.exp_zero, one_mul]
      have hw0 : 0 ≤ r ^ 2 + w ^ 2 := by positivity
      linarith
    obtain ⟨t, ht0, htexp⟩ : ∃ t ≥ 0, B / c < Real.exp (r * (2 * t)) := by
      rcases le_or_gt (B / c) 0 with hle | hpos
      · exact ⟨0, le_rfl, lt_of_le_of_lt hle (Real.exp_pos _)⟩
      · refine ⟨Real.log (B / c + 1) / (2 * r),
          div_nonneg (Real.log_nonneg (by linarith)) (by positivity), ?_⟩
        have hmul : r * (2 * (Real.log (B / c + 1) / (2 * r))) = Real.log (B / c + 1) := by
          field_simp [hr_pos.ne']
        rw [hmul, Real.exp_log (by linarith)]
        linarith
    refine ⟨t, ht0, ?_⟩
    rw [hnorm_eq t]
    calc
      B = (B / c) * c := by field_simp [hsum0.ne']
      _ < Real.exp (r * (2 * t)) * c := mul_lt_mul_of_pos_right htexp hsum0

/-- The six elliptic eigenvalues $\lambda_3', \lambda_4', \lambda_9', \lambda_{10}',
\lambda_{11}', \lambda_{12}'$ are nonzero purely imaginary numbers, while $\lambda_1' = \lambda_2'
= 0$. -/
theorem squareStabEig_elliptic_pure_imag :
    squareStabEig 0 = 0 ∧ squareStabEig 1 = 0 ∧
      ∀ k ∈ ({2, 3, 8, 9, 10, 11} : Finset (Fin 16)),
        (squareStabEig k).re = 0 ∧ (squareStabEig k).im ≠ 0 := by
  have hw : Real.sqrt (2 + 4 * Real.sqrt 2) / 8 ≠ 0 := by
    rw [← squareAngularVel_eq]; exact squareAngularVel_pos.ne'
  refine ⟨by simp [squareStabEig_def], by simp [squareStabEig_def], fun k hk ↦ ?_⟩
  fin_cases k <;> simp at hk
  all_goals simp [squareStabEig_def, hw]

/-- Sum of algebraic multiplicities of all nonzero purely imaginary eigenvalues of
`squareLinMat16` equals $6$. -/
theorem squareLinMat16_elliptic_count :
    ((squareLinMat16.map Complex.ofRealHom).charpoly.roots.filter
      fun z : ℂ ↦ z.re = 0 ∧ z.im ≠ 0).card = 6 := by
  classical
  have hcp := charpoly_squareLinMat16_complex
  have hroots : (squareLinMat16.map Complex.ofRealHom).charpoly.roots =
      Finset.univ.val.map squareStabEig := by
    rw [hcp]
    change (∏ k ∈ Finset.univ, (Polynomial.X - Polynomial.C (squareStabEig k))).roots = _
    rw [Finset.prod_eq_multiset_prod]
    exact Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map squareStabEig)
  rw [hroots, Multiset.filter_map, Multiset.card_map]
  have hpred : ∀ k : Fin 16,
      ((squareStabEig k).re = 0 ∧ (squareStabEig k).im ≠ 0) ↔
        k ∈ ({2, 3, 8, 9, 10, 11} : Finset (Fin 16)) := by
    intro k
    by_cases hk : k ∈ ({2, 3, 8, 9, 10, 11} : Finset (Fin 16))
    · simp [hk, squareStabEig_elliptic_pure_imag.2.2 k hk]
    · simp only [hk, iff_false, not_and]
      intro hre him
      have hp : 0 < squareMode2RootPlus.re := squareMode2RootPlus_re_pos
      have hm : 0 < squareMode2RootMinus.re := squareMode2RootMinus_re_pos
      have hr : 0 < Real.rpow 2 (1 / 4 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
      fin_cases k <;> simp [squareStabEig_def] at hk hre him
      all_goals linarith
  have heq_fin : Finset.filter (fun k : Fin 16 ↦ (squareStabEig k).re = 0 ∧
        (squareStabEig k).im ≠ 0) Finset.univ = ({2, 3, 8, 9, 10, 11} : Finset (Fin 16)) := by
    ext k; simp [hpred]
  have hset : Multiset.card
      (Multiset.filter (fun k : Fin 16 ↦ (squareStabEig k).re = 0 ∧ (squareStabEig k).im ≠ 0)
        Finset.univ.val) =
      (Finset.filter (fun k : Fin 16 ↦ (squareStabEig k).re = 0 ∧ (squareStabEig k).im ≠ 0)
        Finset.univ).card := rfl
  change (Multiset.filter (fun k : Fin 16 ↦ (squareStabEig k).re = 0 ∧
      (squareStabEig k).im ≠ 0) Finset.univ.val).card = 6
  rw [hset, heq_fin]
  decide

private noncomputable def blockEllipticMat (L : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  squareBlock4 L ^ 2 + squareAngularVel ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ)

private lemma blockEllipticMat_eq (L : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ)
    (hL : L = Matrix.diagonal ![a, b]) :
    blockEllipticMat L =
      Matrix.of
        ![![squareAngularVel ^ 2 + (squareAngularVel ^ 2 + a), 0, 0, 2 * squareAngularVel],
          ![0, squareAngularVel ^ 2 + (squareAngularVel ^ 2 + b), -(2 * squareAngularVel), 0],
          ![0, 2 * squareAngularVel * (squareAngularVel ^ 2 + b),
            (squareAngularVel ^ 2 + a) - 3 * squareAngularVel ^ 2, 0],
          ![-(2 * squareAngularVel) * (squareAngularVel ^ 2 + a), 0, 0,
            (squareAngularVel ^ 2 + b) - 3 * squareAngularVel ^ 2]] := by
  have hsq : squareBlock4 L ^ 2 = squareBlock4 L * squareBlock4 L := sq _
  rw [blockEllipticMat, hsq, squareBlock4_def, hL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      e22s0, e22s1, e22s2, e22s3, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      planarJ_def] <;>
    ring

private lemma blockEllipticMat_diag_mulVec_apply (L : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ)
    (hL : L = Matrix.diagonal ![a, b]) (v : Fin 4 → ℝ) (hv : blockEllipticMat L *ᵥ v = 0) :
    (squareAngularVel ^ 2 + (squareAngularVel ^ 2 + a)) * v 0 +
        (2 * squareAngularVel) * v 3 = 0 ∧
      (squareAngularVel ^ 2 + (squareAngularVel ^ 2 + b)) * v 1 +
        (-(2 * squareAngularVel)) * v 2 = 0 ∧
      2 * squareAngularVel * (squareAngularVel ^ 2 + b) * v 1 +
        ((squareAngularVel ^ 2 + a) - 3 * squareAngularVel ^ 2) * v 2 = 0 ∧
      -(2 * squareAngularVel) * (squareAngularVel ^ 2 + a) * v 0 +
        ((squareAngularVel ^ 2 + b) - 3 * squareAngularVel ^ 2) * v 3 = 0 := by
  rw [blockEllipticMat_eq L a b hL] at hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrFun hv 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h
    linarith
  · have h := congrFun hv 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h
    linarith
  · have h := congrFun hv 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h
    linarith
  · have h := congrFun hv 3
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h
    linarith

private lemma det2_zero_system {a b c d x y : ℝ} (hdet : a * d - b * c ≠ 0)
    (h1 : a * x + b * y = 0) (h2 : c * x + d * y = 0) : x = 0 ∧ y = 0 := by
  have hx : (a * d - b * c) * x = 0 := by linear_combination d * h1 - b * h2
  have hy : (a * d - b * c) * y = 0 := by linear_combination -c * h1 + a * h2
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

private lemma blockEllipticMat_B2_inj :
    LinearMap.ker (blockEllipticMat squareL2').mulVecLin = ⊥ := by
  have hw2 : squareAngularVel ^ 2 = Real.sqrt 2 / 16 + 1 / 32 := sq_squareAngularVel
  rw [eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  obtain ⟨h0, h1, h2, h3⟩ :=
    blockEllipticMat_diag_mulVec_apply squareL2' (1 / 16 - Real.sqrt 2 / 16)
      (-1 / 32 + Real.sqrt 2 / 8) squareL2'_def v hv
  have ha : squareAngularVel ^ 2 + (1 / 16 - Real.sqrt 2 / 16) = 3 / 32 := by linarith [hw2]
  have hb : squareAngularVel ^ 2 + (-1 / 32 + Real.sqrt 2 / 8) = 3 * Real.sqrt 2 / 16 := by
    linarith [hw2]
  have hdet03 :
      (squareAngularVel ^ 2 + (3 / 32)) * (3 * Real.sqrt 2 / 16 - 3 * squareAngularVel ^ 2) -
        (2 * squareAngularVel) * (-(2 * squareAngularVel) * (3 / 32)) ≠ 0 := by
    have hsimp :
        (squareAngularVel ^ 2 + 3 / 32) * (3 * Real.sqrt 2 / 16 - 3 * squareAngularVel ^ 2) -
          (2 * squareAngularVel) * (-(2 * squareAngularVel) * (3 / 32)) =
          9 * Real.sqrt 2 / 512 := by
      have hw4 : squareAngularVel ^ 4 = (Real.sqrt 2 / 16 + 1 / 32) ^ 2 := by
        rw [show squareAngularVel ^ 4 = (squareAngularVel ^ 2) ^ 2 by ring, hw2]
      calc
        (squareAngularVel ^ 2 + 3 / 32) * (3 * Real.sqrt 2 / 16 - 3 * squareAngularVel ^ 2) -
            (2 * squareAngularVel) * (-(2 * squareAngularVel) * (3 / 32))
            = (3 * Real.sqrt 2 / 16 + 3 / 32) * squareAngularVel ^ 2 -
                3 * squareAngularVel ^ 4 + 9 * Real.sqrt 2 / 512 := by ring
        _ = (3 * Real.sqrt 2 / 16 + 3 / 32) * (Real.sqrt 2 / 16 + 1 / 32) -
              3 * (Real.sqrt 2 / 16 + 1 / 32) ^ 2 + 9 * Real.sqrt 2 / 512 := by
              rw [hw2, hw4]
        _ = 9 * Real.sqrt 2 / 512 := by ring
    rw [hsimp]; positivity [sqrt2_pos']
  have hdet12 :
      (squareAngularVel ^ 2 + 3 * Real.sqrt 2 / 16) * (3 / 32 - 3 * squareAngularVel ^ 2) -
        (-(2 * squareAngularVel)) * (2 * squareAngularVel * (3 * Real.sqrt 2 / 16)) ≠ 0 := by
    have hsimp :
        (squareAngularVel ^ 2 + 3 * Real.sqrt 2 / 16) * (3 / 32 - 3 * squareAngularVel ^ 2) -
          (-(2 * squareAngularVel)) * (2 * squareAngularVel * (3 * Real.sqrt 2 / 16)) =
          9 * Real.sqrt 2 / 512 := by
      have hw4 : squareAngularVel ^ 4 = (Real.sqrt 2 / 16 + 1 / 32) ^ 2 := by
        rw [show squareAngularVel ^ 4 = (squareAngularVel ^ 2) ^ 2 by ring, hw2]
      calc
        (squareAngularVel ^ 2 + 3 * Real.sqrt 2 / 16) * (3 / 32 - 3 * squareAngularVel ^ 2) -
            (-(2 * squareAngularVel)) * (2 * squareAngularVel * (3 * Real.sqrt 2 / 16))
            = (3 * Real.sqrt 2 / 16 + 3 / 32) * squareAngularVel ^ 2 -
                3 * squareAngularVel ^ 4 + 9 * Real.sqrt 2 / 512 := by ring
        _ = (3 * Real.sqrt 2 / 16 + 3 / 32) * (Real.sqrt 2 / 16 + 1 / 32) -
              3 * (Real.sqrt 2 / 16 + 1 / 32) ^ 2 + 9 * Real.sqrt 2 / 512 := by
              rw [hw2, hw4]
        _ = 9 * Real.sqrt 2 / 512 := by ring
    rw [hsimp]; positivity [sqrt2_pos']
  have h0' : (squareAngularVel ^ 2 + 3 / 32) * v 0 + 2 * squareAngularVel * v 3 = 0 := by
    linear_combination h0 - v 0 * ha
  have h1' : (squareAngularVel ^ 2 + 3 * Real.sqrt 2 / 16) * v 1 +
      -(2 * squareAngularVel) * v 2 = 0 := by
    linear_combination h1 - v 1 * hb
  have h2' : 2 * squareAngularVel * (3 * Real.sqrt 2 / 16) * v 1 +
      (3 / 32 - 3 * squareAngularVel ^ 2) * v 2 = 0 := by
    linear_combination h2 - (2 * squareAngularVel * v 1) * hb - v 2 * ha
  have h3' : -(2 * squareAngularVel) * (3 / 32) * v 0 +
      (3 * Real.sqrt 2 / 16 - 3 * squareAngularVel ^ 2) * v 3 = 0 := by
    linear_combination h3 + (2 * squareAngularVel * v 0) * ha - v 3 * hb
  obtain ⟨hv0, hv3⟩ := det2_zero_system hdet03 h0' h3'
  obtain ⟨hv1, hv2⟩ := det2_zero_system hdet12 h1' h2'
  ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3]

private lemma blockEllipticMat_B4_inj :
    LinearMap.ker (blockEllipticMat squareL4').mulVecLin = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  obtain ⟨h0, h1, h2, h3⟩ :=
    blockEllipticMat_diag_mulVec_apply squareL4' (Real.sqrt 2 / 16) (Real.sqrt 2 / 16)
      squareL4'_def v hv
  have hdet03 :
      (squareAngularVel ^ 2 + (squareAngularVel ^ 2 + Real.sqrt 2 / 16)) *
          ((squareAngularVel ^ 2 + Real.sqrt 2 / 16) - 3 * squareAngularVel ^ 2) -
        (2 * squareAngularVel) *
          (-(2 * squareAngularVel) * (squareAngularVel ^ 2 + Real.sqrt 2 / 16)) ≠ 0 := by
    have hsimp :
        (squareAngularVel ^ 2 + (squareAngularVel ^ 2 + Real.sqrt 2 / 16)) *
            ((squareAngularVel ^ 2 + Real.sqrt 2 / 16) - 3 * squareAngularVel ^ 2) -
          (2 * squareAngularVel) *
            (-(2 * squareAngularVel) * (squareAngularVel ^ 2 + Real.sqrt 2 / 16)) =
          (Real.sqrt 2 / 16) ^ 2 + 4 * squareAngularVel ^ 2 * (Real.sqrt 2 / 16) := by ring
    rw [hsimp]; positivity [sqrt2_pos', squareAngularVel_pos]
  have hdet12 :
      (squareAngularVel ^ 2 + (squareAngularVel ^ 2 + Real.sqrt 2 / 16)) *
          ((squareAngularVel ^ 2 + Real.sqrt 2 / 16) - 3 * squareAngularVel ^ 2) -
        (-(2 * squareAngularVel)) *
          (2 * squareAngularVel * (squareAngularVel ^ 2 + Real.sqrt 2 / 16)) ≠ 0 := by
    have hsimp :
        (squareAngularVel ^ 2 + (squareAngularVel ^ 2 + Real.sqrt 2 / 16)) *
            ((squareAngularVel ^ 2 + Real.sqrt 2 / 16) - 3 * squareAngularVel ^ 2) -
          (-(2 * squareAngularVel)) *
            (2 * squareAngularVel * (squareAngularVel ^ 2 + Real.sqrt 2 / 16)) =
          (Real.sqrt 2 / 16) ^ 2 + 4 * squareAngularVel ^ 2 * (Real.sqrt 2 / 16) := by ring
    rw [hsimp]; positivity [sqrt2_pos', squareAngularVel_pos]
  obtain ⟨hv0, hv3⟩ := det2_zero_system hdet03 h0 h3
  obtain ⟨hv1, hv2⟩ := det2_zero_system hdet12 h1 h2
  ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3]

private lemma ker_sq_eq_ker_of_inj {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Module.End ℝ E) (hT : LinearMap.ker T = ⊥) :
    LinearMap.ker (T ^ 2) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, sq, mul_apply_eq_comp] at hv
  have hTv : T v = 0 := (LinearMap.ker_eq_bot'.mp hT) (T v) hv
  exact (LinearMap.ker_eq_bot'.mp hT) v hTv

private lemma blockEllipticMat_B1_sq :
    blockEllipticMat squareL1' ^ 2 = squareAngularVel ^ 2 • blockEllipticMat squareL1' := by
  have hw2 : squareAngularVel ^ 2 = Real.sqrt 2 / 16 + 1 / 32 := sq_squareAngularVel
  have h1 : squareAngularVel ^ 2 + (1 / 16 + Real.sqrt 2 / 8) = 3 * squareAngularVel ^ 2 := by
    linarith [hw2]
  have h2 : squareAngularVel ^ 2 + (-1 / 32 - Real.sqrt 2 / 16) = 0 := by linarith [hw2]
  have hmat := blockEllipticMat_eq squareL1' (1 / 16 + Real.sqrt 2 / 8)
    (-1 / 32 - Real.sqrt 2 / 16) squareL1'_def
  rw [h1, h2] at hmat
  rw [sq, hmat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

private lemma blockEllipticMat_B1_ker_iff (v : Fin 4 → ℝ) :
    blockEllipticMat squareL1' *ᵥ v = 0 ↔
      v 2 = (squareAngularVel / 2) * v 1 ∧ v 3 = -(2 * squareAngularVel) * v 0 := by
  have hw : squareAngularVel ≠ 0 := squareAngularVel_pos.ne'
  have hw2 : squareAngularVel ^ 2 = Real.sqrt 2 / 16 + 1 / 32 := sq_squareAngularVel
  have h1 : squareAngularVel ^ 2 + (1 / 16 + Real.sqrt 2 / 8) = 3 * squareAngularVel ^ 2 := by
    linarith [hw2]
  have h2 : squareAngularVel ^ 2 + (-1 / 32 - Real.sqrt 2 / 16) = 0 := by linarith [hw2]
  constructor
  · intro hv
    obtain ⟨r0, r1, _, _⟩ :=
      blockEllipticMat_diag_mulVec_apply squareL1' (1 / 16 + Real.sqrt 2 / 8)
        (-1 / 32 - Real.sqrt 2 / 16) squareL1'_def v hv
    have r0' : (squareAngularVel ^ 2 + 3 * squareAngularVel ^ 2) * v 0 +
        2 * squareAngularVel * v 3 = 0 := by
      linear_combination r0 - v 0 * h1
    have r1' : (squareAngularVel ^ 2 + 0) * v 1 + -(2 * squareAngularVel) * v 2 = 0 := by
      linear_combination r1 - v 1 * h2
    have hv2 : squareAngularVel * (squareAngularVel * v 1 - 2 * v 2) = 0 := by
      linear_combination r1'
    have hv3 : 2 * squareAngularVel * (2 * squareAngularVel * v 0 + v 3) = 0 := by
      linear_combination r0'
    have h20 : squareAngularVel * v 1 - 2 * v 2 = 0 := (mul_eq_zero.mp hv2).resolve_left hw
    have h30 : 2 * squareAngularVel * v 0 + v 3 = 0 :=
      (mul_eq_zero.mp hv3).resolve_left (mul_ne_zero two_ne_zero hw)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hv2, hv3⟩
    have hmat := blockEllipticMat_eq squareL1' (1 / 16 + Real.sqrt 2 / 8)
      (-1 / 32 - Real.sqrt 2 / 16) squareL1'_def
    rw [h1, h2] at hmat
    rw [hmat]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv2, hv3] <;>
      ring

private lemma finrank_ker_blockEllipticMat_B1 :
    Module.finrank ℝ (LinearMap.ker (blockEllipticMat squareL1').mulVecLin) = 2 := by
  let b : Fin 2 → (Fin 4 → ℝ) :=
    ![![1, 0, 0, -(2 * squareAngularVel)], ![0, 1, squareAngularVel / 2, 0]]
  have hspan : LinearMap.ker (blockEllipticMat squareL1').mulVecLin =
      Submodule.span ℝ (Set.range b) := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, blockEllipticMat_B1_ker_iff] at hv
      have hv_eq : v = v 0 • b 0 + v 1 • b 1 := by
        ext i; fin_cases i <;> simp [b, hv.1, hv.2] <;> ring
      rw [hv_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro v ⟨k, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, blockEllipticMat_B1_ker_iff]
      fin_cases k <;> simp [b]
  have hind : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at h0 h1
    intro k; fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  rw [hspan, finrank_span_eq_card hind, Fintype.card_fin]

private lemma finrank_ker_blockEllipticMat_B1_sq :
    Module.finrank ℝ (LinearMap.ker ((blockEllipticMat squareL1') ^ 2).mulVecLin) = 2 := by
  have hker : LinearMap.ker ((blockEllipticMat squareL1') ^ 2).mulVecLin =
      LinearMap.ker (blockEllipticMat squareL1').mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      blockEllipticMat_B1_sq, Matrix.smul_mulVec, smul_eq_zero,
      or_iff_right (pow_ne_zero 2 squareAngularVel_pos.ne')]
  rw [hker, finrank_ker_blockEllipticMat_B1]

private lemma blockEllipticMat_B3_sq :
    blockEllipticMat squareL3' ^ 2 = 0 := by
  have hmat := blockEllipticMat_eq squareL3' 0 0 squareL3'_def
  rw [sq, hmat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

private lemma blockEllipticMat_B3_ker_iff (v : Fin 4 → ℝ) :
    blockEllipticMat squareL3' *ᵥ v = 0 ↔
      v 3 = -squareAngularVel * v 0 ∧ v 2 = squareAngularVel * v 1 := by
  have hw : squareAngularVel ≠ 0 := squareAngularVel_pos.ne'
  constructor
  · intro hv
    obtain ⟨r0, r1, _, _⟩ := blockEllipticMat_diag_mulVec_apply squareL3' 0 0 squareL3'_def v hv
    have h0' : 2 * squareAngularVel * (squareAngularVel * v 0 + v 3) = 0 := by
      linear_combination r0
    have h1' : 2 * squareAngularVel * (squareAngularVel * v 1 - v 2) = 0 := by
      linear_combination r1
    have h0'' : squareAngularVel * v 0 + v 3 = 0 :=
      (mul_eq_zero.mp h0').resolve_left (mul_ne_zero two_ne_zero hw)
    have h1'' : squareAngularVel * v 1 - v 2 = 0 :=
      (mul_eq_zero.mp h1').resolve_left (mul_ne_zero two_ne_zero hw)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hv3, hv2⟩
    have hmat := blockEllipticMat_eq squareL3' 0 0 squareL3'_def
    rw [hmat]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv2, hv3] <;>
      ring

private lemma finrank_ker_blockEllipticMat_B3 :
    Module.finrank ℝ (LinearMap.ker (blockEllipticMat squareL3').mulVecLin) = 2 := by
  let b : Fin 2 → (Fin 4 → ℝ) :=
    ![![1, 0, 0, -squareAngularVel], ![0, 1, squareAngularVel, 0]]
  have hspan : LinearMap.ker (blockEllipticMat squareL3').mulVecLin =
      Submodule.span ℝ (Set.range b) := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, blockEllipticMat_B3_ker_iff] at hv
      have hv_eq : v = v 0 • b 0 + v 1 • b 1 := by
        ext i; fin_cases i <;> simp [b, hv.1, hv.2] <;> ring
      rw [hv_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro v ⟨k, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, blockEllipticMat_B3_ker_iff]
      fin_cases k <;> simp [b]
  have hind : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at h0 h1
    intro k; fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  rw [hspan, finrank_span_eq_card hind, Fintype.card_fin]

private lemma finrank_ker_blockEllipticMat_B3_sq :
    Module.finrank ℝ (LinearMap.ker ((blockEllipticMat squareL3') ^ 2).mulVecLin) = 4 := by
  have htop : LinearMap.ker ((blockEllipticMat squareL3') ^ 2).mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, blockEllipticMat_B3_sq, Matrix.zero_mulVec]
  rw [htop, finrank_top, Module.finrank_fin_fun]

private lemma blockEllipticMat_fam (k : Fin 4) :
    squareBlockFam k ^ 2 + squareAngularVel ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) =
      blockEllipticMat (squareLBlock k) := by
  fin_cases k
  · change squareBlockFam 0 ^ 2 + squareAngularVel ^ 2 • 1 = blockEllipticMat (squareLBlock 0)
    rw [squareBlockFam_zero, squareLBlock_zero, squareBlockB1_def]; rfl
  · change squareBlockFam 1 ^ 2 + squareAngularVel ^ 2 • 1 = blockEllipticMat (squareLBlock 1)
    rw [squareBlockFam_one, squareLBlock_one, squareBlockB2_def]; rfl
  · change squareBlockFam 2 ^ 2 + squareAngularVel ^ 2 • 1 = blockEllipticMat (squareLBlock 2)
    rw [squareBlockFam_two, squareLBlock_two, squareBlockB3_def]; rfl
  · change squareBlockFam 3 ^ 2 + squareAngularVel ^ 2 • 1 = blockEllipticMat (squareLBlock 3)
    rw [squareBlockFam_three, squareLBlock_three, squareBlockB4_def]; rfl

private lemma reindex_mul_reindex' {α l m n p q r : Type*}
    [Fintype m] [Fintype q] [AddCommMonoid α] [Mul α]
    (e₁ : l ≃ p) (e₂ : m ≃ q) (e₃ : n ≃ r)
    (M : Matrix l m α) (N : Matrix m n α) :
    Matrix.reindex e₁ e₂ M * Matrix.reindex e₂ e₃ N = Matrix.reindex e₁ e₃ (M * N) := by
  simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private lemma reindex_one_equiv' {α l m : Type*} [DecidableEq l] [DecidableEq m]
    [Zero α] [One α] (e : l ≃ m) :
    Matrix.reindex e e (1 : Matrix l l α) = 1 := by
  simp [Matrix.reindex_apply]

private lemma reindex_add_equiv {α l m : Type*} [Add α] (e₁ : l ≃ m) (e₂ : l ≃ m)
    (M N : Matrix l l α) :
    Matrix.reindex e₁ e₂ (M + N) = Matrix.reindex e₁ e₂ M + Matrix.reindex e₁ e₂ N := rfl

private lemma reindex_smul_equiv {R α l m : Type*} [SMul R α] (e₁ : l ≃ m) (e₂ : l ≃ m)
    (c : R) (M : Matrix l l α) :
    Matrix.reindex e₁ e₂ (c • M) = c • Matrix.reindex e₁ e₂ M := rfl

private lemma squareLinMat16_elliptic_matrix_conj :
    squareStabBasis16ᵀ * (squareLinMat16 ^ 2 + squareAngularVel ^ 2 • 1) * squareStabBasis16 =
      Matrix.reindex perm4x4To16 perm4x4To16
        (Matrix.blockDiagonal fun k ↦ blockEllipticMat (squareLBlock k)) := by
  have h1 : squareStabBasis16ᵀ * (squareLinMat16 ^ 2 + squareAngularVel ^ 2 • 1) *
      squareStabBasis16 =
      (squareStabBasis16ᵀ * squareLinMat16 * squareStabBasis16) ^ 2 +
        squareAngularVel ^ 2 • 1 := by
    have hsq : squareStabBasis16ᵀ * squareLinMat16 ^ 2 * squareStabBasis16 =
        (squareStabBasis16ᵀ * squareLinMat16 * squareStabBasis16) ^ 2 := by
      rw [sq, sq]
      calc
        squareStabBasis16ᵀ * (squareLinMat16 * squareLinMat16) * squareStabBasis16
            = squareStabBasis16ᵀ * squareLinMat16 * (squareStabBasis16 * squareStabBasis16ᵀ) *
                squareLinMat16 * squareStabBasis16 := by
              rw [squareStabBasis16_mul_transpose_self, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = (squareStabBasis16ᵀ * squareLinMat16 * squareStabBasis16) *
              (squareStabBasis16ᵀ * squareLinMat16 * squareStabBasis16) := by
              simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.add_mul, hsq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      squareStabBasis16_transpose_mul_self]
  rw [h1, squareStabBasis16_conj_squareLinMat16, sq, reindex_mul_reindex',
    ← Matrix.blockDiagonal_mul, ← reindex_one_equiv' perm4x4To16, ← reindex_smul_equiv,
    ← reindex_add_equiv, ← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_smul,
    ← Matrix.blockDiagonal_add]
  refine congrArg (Matrix.reindex perm4x4To16 perm4x4To16) ?_
  refine congrArg Matrix.blockDiagonal (funext fun k ↦ ?_)
  change squareBlockFam k * squareBlockFam k + squareAngularVel ^ 2 • 1 =
    blockEllipticMat (squareLBlock k)
  rw [← sq, blockEllipticMat_fam]

private lemma squareLinMat16_elliptic_sq_matrix_conj :
    squareStabBasis16ᵀ * (squareLinMat16 ^ 2 + squareAngularVel ^ 2 • 1) ^ 2 *
        squareStabBasis16 =
      Matrix.reindex perm4x4To16 perm4x4To16
        (Matrix.blockDiagonal fun k ↦ blockEllipticMat (squareLBlock k) ^ 2) := by
  set M := squareLinMat16 ^ 2 + squareAngularVel ^ 2 • (1 : Matrix (Fin 16) (Fin 16) ℝ)
  have hsq : squareStabBasis16ᵀ * M ^ 2 * squareStabBasis16 =
      (squareStabBasis16ᵀ * M * squareStabBasis16) ^ 2 := by
    rw [sq, sq]
    calc
      squareStabBasis16ᵀ * (M * M) * squareStabBasis16
          = squareStabBasis16ᵀ * M * (squareStabBasis16 * squareStabBasis16ᵀ) *
              M * squareStabBasis16 := by
            rw [squareStabBasis16_mul_transpose_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (squareStabBasis16ᵀ * M * squareStabBasis16) *
            (squareStabBasis16ᵀ * M * squareStabBasis16) := by
            simp only [Matrix.mul_assoc]
  rw [hsq, squareLinMat16_elliptic_matrix_conj, sq, reindex_mul_reindex',
    ← Matrix.blockDiagonal_mul]
  refine congrArg (Matrix.reindex perm4x4To16 perm4x4To16) ?_
  refine congrArg Matrix.blockDiagonal (funext fun k ↦ ?_)
  change blockEllipticMat (squareLBlock k) * blockEllipticMat (squareLBlock k) =
    blockEllipticMat (squareLBlock k) ^ 2
  rw [sq]

private lemma finrank_ker_conj_blockDiagonal (B : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (M : Matrix (Fin 16) (Fin 16) ℝ)
    (hconj : squareStabBasis16ᵀ * M * squareStabBasis16 =
      Matrix.reindex perm4x4To16 perm4x4To16 (Matrix.blockDiagonal B)) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
      ∑ k : Fin 4, Module.finrank ℝ (LinearMap.ker (B k).mulVecLin) := by
  have h16_right : ∀ u : Fin 16 → ℝ, squareStabBasis16 *ᵥ (squareStabBasis16ᵀ *ᵥ u) = u :=
    fun u ↦ by
      rw [Matrix.mulVec_mulVec, squareStabBasis16_mul_transpose_self, Matrix.one_mulVec]
  let P : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) :=
    { toFun := fun v k i ↦ (squareStabBasis16ᵀ *ᵥ v) (perm4x4To16 (i, k))
      invFun := fun f ↦ squareStabBasis16 *ᵥ fun idx ↦ f (perm4x4To16.symm idx).2
        (perm4x4To16.symm idx).1
      map_add' := fun u v ↦ by ext k i; simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by ext k i; simp [Matrix.mulVec_smul]
      left_inv := fun v ↦ by
        have hcomp : (fun idx : Fin 16 ↦
            (squareStabBasis16ᵀ *ᵥ v) (perm4x4To16 ((perm4x4To16.symm idx).1,
              (perm4x4To16.symm idx).2))) = squareStabBasis16ᵀ *ᵥ v := by
          ext idx; simp
        change squareStabBasis16 *ᵥ _ = v
        rw [hcomp, h16_right]
      right_inv := fun f ↦ by
        ext k i
        simp [Matrix.mulVec_mulVec, squareStabBasis16_transpose_mul_self] }
  let hpi_e : ↥(Submodule.pi Set.univ fun k : Fin 4 ↦ LinearMap.ker (B k).mulVecLin) ≃ₗ[ℝ]
      ∀ k : Fin 4, ↥(LinearMap.ker (B k).mulVecLin) :=
    { toFun := fun ⟨f, hf⟩ k ↦ ⟨f k, hf k (Set.mem_univ k)⟩
      invFun := fun g ↦ ⟨fun k ↦ (g k).1, fun k _ ↦ (g k).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hker_map : (LinearMap.ker M.mulVecLin).map P.toLinearMap =
      Submodule.pi Set.univ fun k : Fin 4 ↦ LinearMap.ker (B k).mulVecLin := by
    ext f
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, Submodule.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨v, hv, rfl⟩ k
      ext i
      have hMv : (squareStabBasis16ᵀ * M * squareStabBasis16) *ᵥ (squareStabBasis16ᵀ *ᵥ v) = 0 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h16_right v, hv, Matrix.mulVec_zero]
      rw [hconj] at hMv
      have hrow := congrFun hMv (perm4x4To16 (i, k))
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Pi.zero_apply] at hrow
      rw [← perm4x4To16.sum_comp, Fintype.sum_prod_type_right] at hrow
      rw [Finset.sum_eq_single k
        (fun k' _ hk' ↦ Finset.sum_eq_zero fun j _ ↦ by
          simp [Matrix.blockDiagonal_apply, Ne.symm hk'])
        (fun hk ↦ absurd (Finset.mem_univ _) hk)] at hrow
      simpa [Matrix.mulVec, dotProduct, P] using hrow
    · intro hf
      refine ⟨P.symm f, ?_, P.apply_symm_apply f⟩
      have hMv : (squareStabBasis16ᵀ * M * squareStabBasis16) *ᵥ
          (fun idx ↦ f (perm4x4To16.symm idx).2 (perm4x4To16.symm idx).1) = 0 := by
        rw [hconj]
        ext idx
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Pi.zero_apply]
        rw [← perm4x4To16.sum_comp, Fintype.sum_prod_type_right]
        rw [Finset.sum_eq_single (perm4x4To16.symm idx).2
          (fun k' _ hk' ↦ Finset.sum_eq_zero fun j _ ↦ by
            simp [Matrix.blockDiagonal_apply, Ne.symm hk'])
          (fun hk ↦ absurd (Finset.mem_univ _) hk)]
        have hk := congrFun (hf (perm4x4To16.symm idx).2) (perm4x4To16.symm idx).1
        simpa [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply] using hk
      have hM : M *ᵥ P.symm f = 0 := by
        have h1 := congrArg (fun u ↦ squareStabBasis16 *ᵥ u) hMv
        simp only [P, LinearEquiv.coe_symm_mk, Matrix.mulVec_zero] at h1 ⊢
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h16_right] at h1
        exact h1
      exact hM
  rw [← P.finrank_map_eq (LinearMap.ker M.mulVecLin), hker_map, hpi_e.finrank_eq,
    Module.finrank_pi_fintype]

private lemma squareEllipticEnd_eq_mulVecLin :
    (Matrix.mulVecLin squareLinMat16 ^ 2 + squareAngularVel ^ 2 • LinearMap.id) =
      (squareLinMat16 ^ 2 + squareAngularVel ^ 2 • 1).mulVecLin := by
  ext v i
  simp [sq]

private lemma squareEllipticGenEnd_eq_mulVecLin :
    ((Matrix.mulVecLin squareLinMat16 ^ 2 + squareAngularVel ^ 2 • LinearMap.id) ^ 2) =
      ((squareLinMat16 ^ 2 + squareAngularVel ^ 2 • 1) ^ 2).mulVecLin := by
  ext v i
  simp [sq]

/-- The real $4$-dimensional elliptic eigenspace
$\ker(A_{16}^2 + \omega'^2 I_{16})$ has dimension $4$ (strictly less than $6$ because the $i = 3$
translation mode carries a $2 \times 2$ Jordan block at $\pm \omega' i$). -/
theorem finrank_ker_squareLinMat16_elliptic :
    Module.finrank ℝ (LinearMap.ker
      (Matrix.mulVecLin squareLinMat16 ^ 2 + squareAngularVel ^ 2 • LinearMap.id)) = 4 := by
  rw [squareEllipticEnd_eq_mulVecLin, finrank_ker_conj_blockDiagonal
    (fun k ↦ blockEllipticMat (squareLBlock k)) _ squareLinMat16_elliptic_matrix_conj,
    Fin.sum_univ_four]
  rw [squareLBlock_zero, squareLBlock_one, squareLBlock_two, squareLBlock_three]
  rw [finrank_ker_blockEllipticMat_B1, blockEllipticMat_B2_inj,
    finrank_ker_blockEllipticMat_B3, blockEllipticMat_B4_inj, finrank_bot]

/-- The real generalized elliptic subspace
$\ker((A_{16}^2 + \omega'^2 I_{16})^2)$ is `squareLinMat16`-invariant and has exact dimension
$6$ (matching the algebraic multiplicity $6$ of nonzero purely imaginary eigenvalues). -/
theorem finrank_ker_squareLinMat16_gen_elliptic :
    let E := LinearMap.ker
      ((Matrix.mulVecLin squareLinMat16 ^ 2 + squareAngularVel ^ 2 • LinearMap.id) ^ 2)
    (∀ z ∈ E, squareLinMat16 *ᵥ z ∈ E) ∧ Module.finrank ℝ E = 6 := by
  intro E
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [LinearMap.mem_ker] at hz ⊢
    let p : Module.End ℝ (Fin 16 → ℝ) :=
      (Matrix.mulVecLin squareLinMat16 ^ 2 + squareAngularVel ^ 2 • LinearMap.id) ^ 2
    have hcomm : Commute (Matrix.mulVecLin squareLinMat16) p :=
      (((Commute.refl (Matrix.mulVecLin squareLinMat16)).pow_right 2).add_right
        (Commute.smul_right (Commute.one_right _) _)).pow_right 2
    change p (Matrix.mulVecLin squareLinMat16 z) = 0
    rw [← mul_apply_eq_comp, ← hcomm.eq, mul_apply_eq_comp, hz, map_zero]
  · change Module.finrank ℝ (LinearMap.ker
      ((Matrix.mulVecLin squareLinMat16 ^ 2 + squareAngularVel ^ 2 • LinearMap.id) ^ 2)) = 6
    rw [squareEllipticGenEnd_eq_mulVecLin, finrank_ker_conj_blockDiagonal
      (fun k ↦ blockEllipticMat (squareLBlock k) ^ 2) _ squareLinMat16_elliptic_sq_matrix_conj,
      Fin.sum_univ_four]
    rw [squareLBlock_zero, squareLBlock_one, squareLBlock_two, squareLBlock_three]
    have hk1 : LinearMap.ker ((blockEllipticMat squareL2') ^ 2).mulVecLin = ⊥ := by
      rw [sq, Matrix.mulVecLin_mul]
      exact ker_sq_eq_ker_of_inj _ blockEllipticMat_B2_inj
    have hk3 : LinearMap.ker ((blockEllipticMat squareL4') ^ 2).mulVecLin = ⊥ := by
      rw [sq, Matrix.mulVecLin_mul]
      exact ker_sq_eq_ker_of_inj _ blockEllipticMat_B4_inj
    rw [finrank_ker_blockEllipticMat_B1_sq, hk1, finrank_ker_blockEllipticMat_B3_sq, hk3,
      finrank_bot]

end Papers.arxiv_2106_06346
