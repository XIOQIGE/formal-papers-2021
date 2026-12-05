module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.CirculantVCycleProjector

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Instances.Matrix

/-!
# Block-Circulant V-Cycle Non-Normal Counterexample and Level-Independent Contraction

Formalization of the non-normal $d = 2$ counterexample to literal Lemma 4.7
(`\label{lem:convergence_vcycle}`) and end-to-end level-independent V-cycle convergence in Section
4.2 (`\label{sec:condition_Vcycle}`, lines 1063–1285) of Bolten, Donatelli, Ferrari, and Furci
(`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `exists_counterexample_vcycle_nonnormal`: compiling `d = 2` lower-triangular non-normal
  counterexample satisfying all literal hypotheses of Lemma 4.7 and `\eqref{eq:final_bound_vcycle}`
  while `‖galerkinProjector (blockCirculant (2 * 2^t) f) (circulantProjector (2^t) p)‖` diverges.
* `blockCirculantVGrid`, `hermitianOpNorm_mgmIterMatrix_blockCirculant_le`: end-to-end
  level-independent block-circulant V-cycle contraction `< 1` via `VCycle` and
  `CirculantVCycleProjector`.

## Formalization notes

* Line 1070 writes $P_{n_\ell, k_\ell}$ on the right instead of $P_{n_\ell, k_\ell}^{\mathrm{H}}$,
  and lines 1135–1136 write $\mathbf{p}(\theta)^{\mathrm{H}}$ inside the expanded $Z_{2,2}(\theta)$
  bound.
* Lemma 4.7 (`\label{lem:convergence_vcycle}`, lines 1268–1285): on non-normal `d = 2` symbols,
  the eigenvalue limit `\eqref{eq:final_bound_vcycle}` does not control off-diagonal aliasing,
  leaving `‖galerkinProjector (blockCirculant (2 * 2^t) f) (circulantProjector (2^t) p)‖`
  unbounded (`exists_counterexample_vcycle_nonnormal`).
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

section LemmaFourSeven

/-- **Counterexample to literal Lemma 4.7 (`\label{lem:convergence_vcycle}`, lines 1268–1285)**:
on `d = 2`, `θ₀ = π / 3` (which avoids all dyadic Fourier grid points `2π j / 2^t`, so
`A = blockCirculant (2 * 2^t) f` AND every `coarseSymbol f p (fourierGridPoint (2^t) i)`
are strictly positive definite at every level `t ≥ 1`), `q₀ = ![1, 0]`,
`f θ = diagonal ![2 - 2 * cos(θ - θ₀), 1]`, and shifted lower-triangular
`p θ = p_0 (θ - θ₀)` with `p_0 t = ![![(1 + exp(i t))², 0], ![exp(i t) - exp(-i t), 2]]`:
`f` satisfies `SatisfiesSingleZeroSymbol f θ₀ q₀`, `p` satisfies Conditions `(i)` and `(ii)`
(with `p θ₀ *ᵥ q₀ = 4 • q₀`, `p (θ₀ + π) *ᵥ q₀ = 0`), and `\eqref{eq:final_bound_vcycle}` holds
with ratio `≡ 1` (since the eigenvalues of `p (θ + π)` are `(1 - exp(i(θ - θ₀)))²` and `2`), yet
`‖galerkinProjector (blockCirculant (2 * 2^t) f) (circulantProjector (2^t) p)‖` is unbounded across
`t : ℕ` because of the off-diagonal aliasing term `(exp(i(θ - θ₀)) - exp(-i(θ - θ₀)))`. -/
theorem exists_counterexample_vcycle_nonnormal :
    let θ₀ : ℝ := Real.pi / 3
    let q₀ : Fin 2 → ℂ := ![1, 0]
    let f : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun θ ↦ diagonal ![((2 - 2 * Real.cos (θ - θ₀) : ℝ) : ℂ), 1]
    let p : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ ↦
      of ![![(1 + Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ))) ^ 2, 0],
           ![Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) -
               Complex.exp (-Complex.I * ((θ - θ₀ : ℝ) : ℂ)), 2]]
    SatisfiesSingleZeroSymbol f θ₀ q₀ ∧ SatisfiesSymbolConditionI p ∧
      SatisfiesSymbolConditionII p θ₀ q₀ ∧
      p θ₀ *ᵥ q₀ = (4 : ℂ) • q₀ ∧ p (θ₀ + Real.pi) *ᵥ q₀ = 0 ∧
      (∀ θ : ℝ, Module.End.HasEigenvalue (toLin' (p (θ + Real.pi)))
        ((1 - Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ))) ^ 2) ∧
        ‖(1 - Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ))) ^ 2‖ = 2 - 2 * Real.cos (θ - θ₀)) ∧
      (∀ t : ℕ, 1 ≤ t → (blockCirculant (2 * 2 ^ t) f).PosDef ∧
        Function.Injective (circulantProjector (2 ^ t) p).mulVec) ∧
      ∀ C : ℝ, ∃ t : ℕ, 1 ≤ t ∧
        C < ‖galerkinProjector (blockCirculant (2 * 2 ^ t) f) (circulantProjector (2 ^ t) p)‖ := by
  dsimp only
  let θ₀ : ℝ := Real.pi / 3
  let q₀ : Fin 2 → ℂ := ![1, 0]
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun θ ↦ diagonal ![((2 - 2 * Real.cos (θ - θ₀) : ℝ) : ℂ), 1]
  let p : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ ↦
    of ![![(1 + Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ))) ^ 2, 0],
         ![Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) -
             Complex.exp (-Complex.I * ((θ - θ₀ : ℝ) : ℂ)), 2]]
  have hcos_ge : ∀ t : ℝ, 0 ≤ 2 - 2 * Real.cos t := fun t ↦ by linarith [Real.cos_le_one t]
  have hf_herm : ∀ θ : ℝ, (f θ).IsHermitian := fun θ ↦ by
    dsimp only [f]
    rw [isHermitian_diagonal_iff]
    intro i; fin_cases i
    · change (starRingEnd ℂ) ((2 - 2 * Real.cos (θ - θ₀) : ℝ) : ℂ) = _
      exact Complex.conj_ofReal _
    · exact Complex.conj_ofReal 1
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
    dsimp only [f]
    rw [show θ + 2 * Real.pi - θ₀ = (θ - θ₀) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hf_cont : Continuous f := by
    refine continuous_matrix fun i j ↦ ?_; fin_cases i <;> fin_cases j
    · exact Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
          (continuous_id.sub continuous_const))))
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have hp_per : Function.Periodic p (2 * Real.pi) := fun θ ↦ by
    have hexp_per1 : ∀ φ : ℝ, Complex.exp (Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (φ : ℂ)) := fun φ ↦ by
      rw [show Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (φ : ℂ) + (2 * ↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hexp_per2 : ∀ φ : ℝ, Complex.exp (-Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (φ : ℂ)) := fun φ ↦ by
      rw [show -Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ) =
          -Complex.I * (φ : ℂ) - (2 * ↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    dsimp only [p]
    rw [show θ + 2 * Real.pi - θ₀ = (θ - θ₀) + 2 * Real.pi by ring, hexp_per1, hexp_per2]
  have hp_cont : Continuous p := by
    refine continuous_matrix fun i j ↦ ?_; fin_cases i <;> fin_cases j
    · exact (continuous_const.add (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.sub continuous_const))))).pow 2
    · exact continuous_const
    · exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))).sub
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))))
    · exact continuous_const
  have hf_single : SatisfiesSingleZeroSymbol f θ₀ q₀ := by
    rw [satisfiesSingleZeroSymbol_iff]
    refine ⟨hf_per, hf_cont, fun θ ↦ ?_, ?_, ?_, ?_, fun θ hθ ↦ ?_⟩
    · rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨hf_herm θ, fun v ↦ RCLike.nonneg_iff.mpr
        ⟨?_, (hf_herm θ).im_star_dotProduct_mulVec_self v⟩⟩
      simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, Fin.isValue, Pi.star_apply, f,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def]
      have h0 : (starRingEnd ℂ (v 0) * (((2 - 2 * Real.cos (θ - θ₀) : ℝ) : ℂ) * v 0)).re =
          (2 - 2 * Real.cos (θ - θ₀)) * ‖v 0‖ ^ 2 := by
        rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re, mul_comm]
      have h1 : (starRingEnd ℂ (v 1) * (1 * v 1)).re = ‖v 1‖ ^ 2 := by
        rw [one_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [RCLike.re_to_complex, Complex.add_re, h0, h1]
      exact add_nonneg (mul_nonneg (hcos_ge _) (sq_nonneg _)) (sq_nonneg _)
    · rw [EuclideanSpace.norm_eq]; simp [q₀]
    · ext i; fin_cases i <;> simp [f, q₀, mulVec, dotProduct, Fin.sum_univ_two]
    · intro v hv
      have hv1 : v 1 = 0 := by
        have h := congr_fun hv 1
        simpa [f, mulVec, dotProduct, Fin.sum_univ_two] using h
      refine ⟨v 0, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [q₀, hv1]
    · rw [posDef_iff_dotProduct_mulVec]
      refine ⟨hf_herm θ, fun v hv ↦ RCLike.pos_iff.mpr
        ⟨?_, (hf_herm θ).im_star_dotProduct_mulVec_self v⟩⟩
      have h2cos : 0 < 2 - 2 * Real.cos (θ - θ₀) := by
        refine lt_of_le_of_ne (hcos_ge _) fun h0 ↦ ?_
        obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (θ - θ₀)).mp (by linarith)
        exact hθ m (by linarith)
      simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, Fin.isValue, Pi.star_apply, f,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def]
      have h0 : (starRingEnd ℂ (v 0) * (((2 - 2 * Real.cos (θ - θ₀) : ℝ) : ℂ) * v 0)).re =
          (2 - 2 * Real.cos (θ - θ₀)) * ‖v 0‖ ^ 2 := by
        rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re, mul_comm]
      have h1 : (starRingEnd ℂ (v 1) * (1 * v 1)).re = ‖v 1‖ ^ 2 := by
        rw [one_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [RCLike.re_to_complex, Complex.add_re, h0, h1]
      by_cases hv0 : v 0 ≠ 0
      · exact add_pos_of_pos_of_nonneg (mul_pos h2cos (sq_pos_of_pos (norm_pos_iff.mpr hv0)))
          (sq_nonneg _)
      · push Not at hv0
        have hv1 : v 1 ≠ 0 := fun h10 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
        exact add_pos_of_nonneg_of_pos (mul_nonneg (hcos_ge _) (sq_nonneg _))
          (sq_pos_of_pos (norm_pos_iff.mpr hv1))
  have hnorm_plus_sq : ∀ φ : ℝ, ‖1 + Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 =
      2 + 2 * Real.cos φ := fun φ ↦ by
    have hexp : 1 + Complex.exp (Complex.I * (φ : ℂ)) =
        ((1 + Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I]; push_cast; ring
    rw [hexp, Complex.sq_norm, Complex.normSq_add_mul_I]
    linarith [Real.sin_sq_add_cos_sq φ]
  have hnorm_minus_sq : ∀ φ : ℝ, ‖1 - Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 =
      2 - 2 * Real.cos φ := fun φ ↦ by
    have hexp : 1 - Complex.exp (Complex.I * (φ : ℂ)) =
        ((1 - Real.cos φ : ℝ) : ℂ) + ((-Real.sin φ : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I]; push_cast; ring
    rw [hexp, Complex.sq_norm, Complex.normSq_add_mul_I]
    linarith [Real.sin_sq_add_cos_sq φ]
  have hp_gram : SatisfiesSymbolConditionI p := by
    rw [satisfiesSymbolConditionI_iff]
    intro θ
    set φ : ℝ := θ - θ₀
    have hshift_pi : θ + Real.pi - θ₀ = φ + Real.pi := by dsimp only [φ]; ring
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_symbolGram p θ, fun v hv ↦ RCLike.pos_iff.mpr
      ⟨?_, (isHermitian_symbolGram p θ).im_star_dotProduct_mulVec_self v⟩⟩
    have hre_g : RCLike.re (star v ⬝ᵥ symbolGram p θ *ᵥ v) =
        ‖WithLp.toLp 2 (p θ *ᵥ v)‖ ^ 2 + ‖WithLp.toLp 2 (p (θ + Real.pi) *ᵥ v)‖ ^ 2 := by
      have h1 := hermitianNormSq_one (I := Fin 2) (𝕜 := ℂ) (p θ *ᵥ v)
      have h2 := hermitianNormSq_one (I := Fin 2) (𝕜 := ℂ) (p (θ + Real.pi) *ᵥ v)
      rw [hermitianNormSq_def, one_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec] at h1 h2
      rw [symbolGram_def, add_mulVec, dotProduct_add, map_add, h1, h2]
    rw [hre_g, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hlow : (4 : ℝ) * ‖v 1‖ ^ 2 +
        ‖(1 + Complex.exp (Complex.I * (φ : ℂ))) ^ 2‖ ^ 2 * ‖v 0‖ ^ 2 +
        ‖(1 - Complex.exp (Complex.I * (φ : ℂ))) ^ 2‖ ^ 2 * ‖v 0‖ ^ 2 ≤
        ‖(p θ *ᵥ v) 0‖ ^ 2 + ‖(p θ *ᵥ v) 1‖ ^ 2 +
          (‖(p (θ + Real.pi) *ᵥ v) 0‖ ^ 2 + ‖(p (θ + Real.pi) *ᵥ v) 1‖ ^ 2) := by
      have hexp_pi : Complex.exp (Complex.I * ((θ + Real.pi - θ₀ : ℝ) : ℂ)) =
          -Complex.exp (Complex.I * (φ : ℂ)) := by
        rw [hshift_pi, show Complex.I * ((φ + Real.pi : ℝ) : ℂ) =
            Complex.I * (φ : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I]; ring
      have hexp_npi : Complex.exp (-Complex.I * ((θ + Real.pi - θ₀ : ℝ) : ℂ)) =
          -Complex.exp (-Complex.I * (φ : ℂ)) := by
        rw [hshift_pi, show -Complex.I * ((φ + Real.pi : ℝ) : ℂ) =
            -Complex.I * (φ : ℂ) - (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
      have hp00 : (p θ *ᵥ v) 0 = (1 + Complex.exp (Complex.I * (φ : ℂ))) ^ 2 * v 0 := by
        simp [p, φ, mulVec, dotProduct, Fin.sum_univ_two]
      have hppi0 : (p (θ + Real.pi) *ᵥ v) 0 =
          (1 - Complex.exp (Complex.I * (φ : ℂ))) ^ 2 * v 0 := by
        dsimp only [p]
        rw [hexp_pi]
        simp [mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
      have hp1 : (p θ *ᵥ v) 1 =
          (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))) * v 0 +
            2 * v 1 := by
        simp [p, φ, mulVec, dotProduct, Fin.sum_univ_two]
      have hppi1 : (p (θ + Real.pi) *ᵥ v) 1 =
          -(Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))) * v 0 +
            2 * v 1 := by
        dsimp only [p]
        rw [hexp_pi, hexp_npi]
        simp only [of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, mulVec, dotProduct,
          Fin.sum_univ_two, Fin.isValue]
        ring
      have hpar1 : ‖(p θ *ᵥ v) 1‖ ^ 2 + ‖(p (θ + Real.pi) *ᵥ v) 1‖ ^ 2 ≥ 8 * ‖v 1‖ ^ 2 := by
        set a : ℂ :=
          (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))) * v 0
        set b : ℂ := 2 * v 1
        have h1 : (p θ *ᵥ v) 1 = b + a := by rw [hp1]; ring
        have h2 : (p (θ + Real.pi) *ᵥ v) 1 = b - a := by rw [hppi1]; ring
        rw [h1, h2]
        have hsq := parallelogram_law_with_norm ℂ b a
        have hb2 : ‖b‖ ^ 2 = 4 * ‖v 1‖ ^ 2 := by
          dsimp only [b]; rw [norm_mul, mul_pow, show (‖(2 : ℂ)‖ ^ 2 : ℝ) = 4 by norm_num]
        nlinarith [sq_nonneg ‖a‖, hb2]
      rw [hp00, hppi0, norm_mul, mul_pow, norm_mul, mul_pow]
      linarith [hpar1, sq_nonneg ‖v 1‖]
    have hnorm_sum_pos :
        0 < (4 : ℝ) * ‖v 1‖ ^ 2 +
          ‖(1 + Complex.exp (Complex.I * (φ : ℂ))) ^ 2‖ ^ 2 * ‖v 0‖ ^ 2 +
          ‖(1 - Complex.exp (Complex.I * (φ : ℂ))) ^ 2‖ ^ 2 * ‖v 0‖ ^ 2 := by
      by_cases hv0 : v 0 ≠ 0
      · have h2p : ‖(1 + Complex.exp (Complex.I * (φ : ℂ))) ^ 2‖ ^ 2 +
            ‖(1 - Complex.exp (Complex.I * (φ : ℂ))) ^ 2‖ ^ 2 ≥ 2 := by
          rw [norm_pow, norm_pow, ← pow_mul, ← pow_mul, show (2 : ℕ) * 2 = 2 * 2 from rfl,
            pow_mul, pow_mul, hnorm_plus_sq, hnorm_minus_sq]
          nlinarith [sq_nonneg (Real.cos φ)]
        have hv0_sq : 0 < ‖v 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
        nlinarith [sq_nonneg ‖v 1‖]
      · push Not at hv0
        have hv1 : v 1 ≠ 0 := fun h10 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
        have hv1_sq : 0 < ‖v 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv1)
        positivity
    linarith
  have hp0 : p θ₀ *ᵥ q₀ = (4 : ℂ) • q₀ := by
    ext i; fin_cases i <;> simp [p, q₀, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hppi0 : p (θ₀ + Real.pi) *ᵥ q₀ = 0 := by
    dsimp only [p]
    rw [show θ₀ + Real.pi - θ₀ = Real.pi by ring]
    ext i; fin_cases i <;>
      simp [q₀, mulVec, dotProduct, Fin.sum_univ_two, mul_comm Complex.I (Real.pi : ℂ),
        Complex.exp_pi_mul_I]
  have hp_ii : SatisfiesSymbolConditionII p θ₀ q₀ :=
    satisfiesSymbolConditionII_of_mulVec hp_gram ⟨4, hp0⟩ hppi0
  have heig : ∀ θ : ℝ, Module.End.HasEigenvalue (toLin' (p (θ + Real.pi)))
      ((1 - Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ))) ^ 2) ∧
      ‖(1 - Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ))) ^ 2‖ = 2 - 2 * Real.cos (θ - θ₀) :=
    fun θ ↦ by
      set φ : ℝ := θ - θ₀
      have hshift_pi : θ + Real.pi - θ₀ = φ + Real.pi := by dsimp only [φ]; ring
      have hexp_pi : Complex.exp (Complex.I * ((θ + Real.pi - θ₀ : ℝ) : ℂ)) =
          -Complex.exp (Complex.I * (φ : ℂ)) := by
        rw [hshift_pi, show Complex.I * ((φ + Real.pi : ℝ) : ℂ) =
            Complex.I * (φ : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I]; ring
      have hexp_npi : Complex.exp (-Complex.I * ((θ + Real.pi - θ₀ : ℝ) : ℂ)) =
          -Complex.exp (-Complex.I * (φ : ℂ)) := by
        rw [hshift_pi, show -Complex.I * ((φ + Real.pi : ℝ) : ℂ) =
            -Complex.I * (φ : ℂ) - (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
      have hnorm_eq : ‖(1 - Complex.exp (Complex.I * (φ : ℂ))) ^ 2‖ = 2 - 2 * Real.cos φ := by
        rw [norm_pow, hnorm_minus_sq]
      refine ⟨?_, hnorm_eq⟩
      set μ : ℂ := (1 - Complex.exp (Complex.I * (φ : ℂ))) ^ 2
      set δ : ℂ := Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))
      let u : Fin 2 → ℂ := ![μ - 2, -δ]
      have hu_ne : u ≠ 0 := fun h0 ↦ by
        have h1 := congr_fun h0 0
        dsimp only [u, Matrix.cons_val_zero, Pi.zero_apply] at h1
        have h2eq : (2 : ℂ) = μ := (sub_eq_zero.mp h1).symm
        have hmu_norm : ‖μ‖ = 2 - 2 * Real.cos φ := hnorm_eq
        rw [← h2eq] at hmu_norm
        have hcos0 : Real.cos φ = 0 := by
          have : ‖(2 : ℂ)‖ = 2 := by simp
          rw [this] at hmu_norm; linarith
        have hz : Complex.exp (Complex.I * (φ : ℂ)) = (Real.sin φ : ℂ) * Complex.I := by
          rw [mul_comm Complex.I (φ : ℂ), Complex.exp_ofReal_mul_I, hcos0]; simp
        have hsin_sq : (Real.sin φ : ℂ) ^ 2 = 1 := by
          have h1 : Real.sin φ ^ 2 = 1 := by
            nlinarith [Real.sin_sq_add_cos_sq φ, hcos0]
          rw [← Complex.ofReal_pow, h1, Complex.ofReal_one]
        have hmu_eq : μ = ((-2 * Real.sin φ : ℝ) : ℂ) * Complex.I := by
          dsimp only [μ]
          rw [hz]
          calc (1 - (Real.sin φ : ℂ) * Complex.I) ^ 2
              = 1 - 2 * (Real.sin φ : ℂ) * Complex.I +
                  (Real.sin φ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
            _ = ((-2 * Real.sin φ : ℝ) : ℂ) * Complex.I := by
                rw [hsin_sq, Complex.I_sq]; push_cast; ring
        have hre := congrArg Complex.re h2eq
        rw [hmu_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im] at hre
        norm_num at hre
      have hp_pi : p (θ + Real.pi) = of ![![μ, 0], ![-δ, 2]] := by
        dsimp only [p]
        rw [hexp_pi, hexp_npi]
        ext a b; fin_cases a <;> fin_cases b <;> simp [μ, δ] <;> ring
      refine Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr ?_, hu_ne⟩
      rw [hp_pi]
      ext i; fin_cases i <;> simp [u, μ, δ, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hgrid_avoid_pi : ∀ t : ℕ, ∀ (j : Fin (2 * 2 ^ t)) (m : ℤ),
      fourierGridPoint (2 * 2 ^ t) j ≠ θ₀ + (m : ℝ) * Real.pi := fun t j m heq ↦ by
    have hval : ((j.val : ℝ) / ((2 * 2 ^ t : ℕ) : ℝ)) * (2 * Real.pi) =
        Real.pi / 3 + (m : ℝ) * Real.pi := by
      rw [fourierGridPoint_def] at heq
      have h1 : 2 * Real.pi * (j.val : ℝ) / ((2 * 2 ^ t : ℕ) : ℝ) =
          ((j.val : ℝ) / ((2 * 2 ^ t : ℕ) : ℝ)) * (2 * Real.pi) := by ring
      rw [← h1]
      exact heq
    have hcancel : (j.val : ℝ) * 6 = (1 + 3 * (m : ℝ)) * ((2 * 2 ^ t : ℕ) : ℝ) := by
      have hden : ((2 * 2 ^ t : ℕ) : ℝ) ≠ 0 := by positivity
      have hmul := congrArg (fun x ↦ x * (3 * ((2 * 2 ^ t : ℕ) : ℝ))) hval
      field_simp [hden] at hmul
      linarith
    have hint : (j.val : ℤ) * 6 = (1 + 3 * m) * ((2 * 2 ^ t : ℕ) : ℤ) := by
      exact_mod_cast hcancel
    have hdvd3 : (3 : ℤ) ∣ (1 + 3 * m) * ((2 * 2 ^ t : ℕ) : ℤ) :=
      ⟨2 * (j.val : ℤ), by linarith⟩
    have hcop : IsCoprime (3 : ℤ) (1 + 3 * m) := ⟨-m, 1, by ring⟩
    have hdvd_pow : (3 : ℤ) ∣ ((2 * 2 ^ t : ℕ) : ℤ) := hcop.dvd_of_dvd_mul_left hdvd3
    have hdvd_nat : 3 ∣ 2 * 2 ^ t := by exact_mod_cast hdvd_pow
    have hpow_dvd : 3 ∣ 2 ^ (t + 1) := by simpa [pow_succ'] using hdvd_nat
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hpow_dvd) (by decide)
  have hgrid_avoid : ∀ t : ℕ, ∀ (j : Fin (2 * 2 ^ t)) (m : ℤ),
      fourierGridPoint (2 * 2 ^ t) j ≠ θ₀ + (m : ℝ) * (2 * Real.pi) := fun t j m heq ↦
    hgrid_avoid_pi t j (2 * m) (by rw [heq]; push_cast; ring)
  have hcs_single : SatisfiesSingleZeroSymbol (coarseSymbol f p) (2 * θ₀) q₀ :=
    satisfiesSingleZeroSymbol_coarseSymbol hf_single hp_gram hp_cont hp_per
      (by norm_num : (4 : ℂ) ≠ 0) hp0 hppi0
  have hcoarse_grid_pd : ∀ t : ℕ, ∀ i : Fin (2 ^ t),
      (coarseSymbol f p (fourierGridPoint (2 ^ t) i)).PosDef := fun t i ↦ by
    refine ((satisfiesSingleZeroSymbol_iff _ _ _).mp hcs_single).2.2.2.2.2.2 _ fun m hm ↦ ?_
    have hk_pos : 0 < 2 ^ t := pow_pos two_pos t
    have : NeZero (2 ^ t) := ⟨hk_pos.ne'⟩
    have hdiv2 : fourierGridPoint (2 ^ t) i / 2 =
        fourierGridPoint (2 * 2 ^ t) ⟨i.val, by omega⟩ := fourierGridPoint_div_two i
    refine hgrid_avoid_pi t ⟨i.val, by omega⟩ m ?_
    rw [← hdiv2, hm]; ring
  have hpos_all : ∀ t : ℕ, 1 ≤ t → (blockCirculant (2 * 2 ^ t) f).PosDef ∧
      Function.Injective (circulantProjector (2 ^ t) p).mulVec := fun t ht ↦ by
    have hk_pos : 0 < 2 ^ t := pow_pos two_pos t
    have : NeZero (2 ^ t) := ⟨hk_pos.ne'⟩
    have : NeZero (2 * 2 ^ t) := ⟨by positivity⟩
    refine ⟨?_, hp_gram.injective_circulantProjector (2 ^ t)⟩
    rw [posDef_blockCirculant_iff]
    intro j
    exact ((satisfiesSingleZeroSymbol_iff _ _ _).mp hf_single).2.2.2.2.2.2 _ (hgrid_avoid t j)
  have hcoarse_eq : ∀ θ : ℝ, coarseSymbol f p (2 * θ) =
      diagonal ![((12 * Real.sin (θ - θ₀) ^ 2 : ℝ) : ℂ), 4] := fun θ ↦ by
    set φ : ℝ := θ - θ₀
    have hshift_pi : θ + Real.pi - θ₀ = φ + Real.pi := by dsimp only [φ]; ring
    have hexp_pi : Complex.exp (Complex.I * ((θ + Real.pi - θ₀ : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * (φ : ℂ)) := by
      rw [hshift_pi, show Complex.I * ((φ + Real.pi : ℝ) : ℂ) =
          Complex.I * (φ : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have hexp_npi : Complex.exp (-Complex.I * ((θ + Real.pi - θ₀ : ℝ) : ℂ)) =
        -Complex.exp (-Complex.I * (φ : ℂ)) := by
      rw [hshift_pi, show -Complex.I * ((φ + Real.pi : ℝ) : ℂ) =
          -Complex.I * (φ : ℂ) - (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    have hconj1 : star (1 + Complex.exp (Complex.I * (φ : ℂ))) *
        (1 + Complex.exp (Complex.I * (φ : ℂ))) = ((2 + 2 * Real.cos φ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hnorm_plus_sq]
    have hconj2 : star (1 - Complex.exp (Complex.I * (φ : ℂ))) *
        (1 - Complex.exp (Complex.I * (φ : ℂ))) = ((2 - 2 * Real.cos φ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hnorm_minus_sq]
    have hdelta_sq : star (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))) *
        (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))) =
        ((4 * Real.sin φ ^ 2 : ℝ) : ℂ) := by
      have h2i : Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ)) =
          2 * Complex.I * (Real.sin φ : ℂ) := by
        rw [mul_comm Complex.I (φ : ℂ), show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        rw [← Complex.ofReal_sin]
        ring
      rw [h2i, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, norm_mul, norm_mul,
        RCLike.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
      congr 1; ring
    have hcs00 : (2 + 2 * Real.cos φ) ^ 2 * (2 - 2 * Real.cos φ) +
        (2 - 2 * Real.cos φ) ^ 2 * (2 + 2 * Real.cos φ) + 8 * Real.sin φ ^ 2 =
        24 * Real.sin φ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq φ]
    set a := (1 + Complex.exp (Complex.I * (φ : ℂ))) ^ 2
    set b := (1 - Complex.exp (Complex.I * (φ : ℂ))) ^ 2
    set δ := Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))
    have hp0_eq : p θ = of ![![a, 0], ![δ, 2]] := rfl
    have hp1_eq : p (θ + Real.pi) = of ![![b, 0], ![-δ, 2]] := by
      dsimp only [p]; rw [hexp_pi, hexp_npi]
      ext i j; fin_cases i <;> fin_cases j <;> simp [b, δ] <;> ring
    have hf0_eq : f θ = diagonal ![((2 - 2 * Real.cos φ : ℝ) : ℂ), 1] := rfl
    have hf1_eq : f (θ + Real.pi) = diagonal ![((2 + 2 * Real.cos φ : ℝ) : ℂ), 1] := by
      dsimp only [f]; rw [hshift_pi, Real.cos_add_pi]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [coarseSymbol_def, show 2 * θ / 2 = θ by ring, hp0_eq, hp1_eq, hf0_eq, hf1_eq]
    have h00_val : (2⁻¹ : ℂ) * (star a * ((2 - 2 * Real.cos φ : ℝ) : ℂ) * a + star δ * δ +
        (star b * ((2 + 2 * Real.cos φ : ℝ) : ℂ) * b + star (-δ) * -δ)) =
        ((12 * Real.sin φ ^ 2 : ℝ) : ℂ) := by
      have hsq1 : star a * (((2 - 2 * Real.cos φ : ℝ) : ℂ) * a) =
          ((2 + 2 * Real.cos φ : ℝ) : ℂ) ^ 2 * ((2 - 2 * Real.cos φ : ℝ) : ℂ) := by
        dsimp only [a]; rw [star_pow, ← hconj1]; ring
      have hsq2 : star b * (((2 + 2 * Real.cos φ : ℝ) : ℂ) * b) =
          ((2 - 2 * Real.cos φ : ℝ) : ℂ) ^ 2 * ((2 + 2 * Real.cos φ : ℝ) : ℂ) := by
        dsimp only [b]; rw [star_pow, ← hconj2]; ring
      have hd1 : star δ * δ + star (-δ) * -δ = ((8 * Real.sin φ ^ 2 : ℝ) : ℂ) := by
        rw [star_neg, neg_mul_neg, hdelta_sq, ← two_mul,
          ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
        congr 1; ring
      have hLHS : 2⁻¹ * (star a * ((2 - 2 * Real.cos φ : ℝ) : ℂ) * a + star δ * δ +
            (star b * ((2 + 2 * Real.cos φ : ℝ) : ℂ) * b + star (-δ) * -δ)) =
          2⁻¹ * (((2 + 2 * Real.cos φ : ℝ) : ℂ) ^ 2 * ((2 - 2 * Real.cos φ : ℝ) : ℂ) +
            ((2 - 2 * Real.cos φ : ℝ) : ℂ) ^ 2 * ((2 + 2 * Real.cos φ : ℝ) : ℂ) +
            ((8 * Real.sin φ ^ 2 : ℝ) : ℂ)) := by
        rw [mul_assoc (star a), mul_assoc (star b), hsq1, hsq2]
        linear_combination 2⁻¹ * hd1
      rw [hLHS, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        ← Complex.ofReal_add, ← Complex.ofReal_mul]
      congr 1; linarith [hcs00]
    have hprod0 : (of ![![a, 0], ![δ, 2]])ᴴ * diagonal ![((2 - 2 * Real.cos φ : ℝ) : ℂ), 1] *
        of ![![a, 0], ![δ, 2]] =
        of ![![star a * ((2 - 2 * Real.cos φ : ℝ) : ℂ) * a + star δ * δ, 2 * star δ],
             ![2 * δ, 4]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> ring
    have hprod1 : (of ![![b, 0], ![-δ, 2]])ᴴ * diagonal ![((2 + 2 * Real.cos φ : ℝ) : ℂ), 1] *
        of ![![b, 0], ![-δ, 2]] =
        of ![![star b * ((2 + 2 * Real.cos φ : ℝ) : ℂ) * b + star (-δ) * -δ, 2 * star (-δ)],
             ![2 * (-δ), 4]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> ring
    rw [hprod0, hprod1]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using h00_val
    · simp [star_neg]
    · simp
    · simp; norm_num
  have hunbounded : ∀ C : ℝ, ∃ t : ℕ, 1 ≤ t ∧
      C < ‖galerkinProjector (blockCirculant (2 * 2 ^ t) f) (circulantProjector (2 ^ t) p)‖ := by
    intro C
    obtain ⟨t, ht⟩ := exists_nat_gt (12 * max C 0 + 1)
    let t' : ℕ := max t 4
    have ht'_ge1 : 1 ≤ t' := by omega
    have ht'_ge4 : 4 ≤ t' := le_max_right _ _
    let k : ℕ := 2 ^ t'
    have hk_pos : 0 < k := pow_pos two_pos t'
    have : NeZero k := ⟨hk_pos.ne'⟩
    have hcoarse_unit : ∀ i : Fin k, IsUnit (coarseSymbol f p (fourierGridPoint k i)).det :=
      fun i ↦ (coarseSymbol f p (fourierGridPoint k i)).isUnit_iff_isUnit_det.mp
        (hcoarse_grid_pd t' i).isUnit
    have hchoose : ∃ i_star : Fin k,
        |((i_star.val : ℝ) / (k : ℝ) - 1 / 3)| = 1 / (3 * (k : ℝ)) := by
      have hmod0 : k % 3 ≠ 0 := fun hdvd0 ↦ by
        have h3dvd : 3 ∣ 2 ^ t' := Nat.dvd_of_mod_eq_zero hdvd0
        exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3dvd) (by decide)
      have hcases : k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hk_gt2 : 4 ≤ k := by
        have : 2 ^ 4 ≤ 2 ^ t' := Nat.pow_le_pow_right two_pos ht'_ge4
        change 16 ≤ k at this; omega
      rcases hcases with h1 | h2
      · let i_star : Fin k := ⟨k / 3, Nat.div_lt_self hk_pos (by decide)⟩
        refine ⟨i_star, ?_⟩
        have hrel : 3 * i_star.val + 1 = k := by dsimp only [i_star]; omega
        have hrelR : 3 * (i_star.val : ℝ) - (k : ℝ) = -1 := by
          have : (3 * (i_star.val : ℝ) + 1 : ℝ) = (k : ℝ) := by exact_mod_cast hrel
          linarith
        have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        rw [show (i_star.val : ℝ) / (k : ℝ) - 1 / 3 = (3 * (i_star.val : ℝ) - (k : ℝ)) /
            (3 * (k : ℝ)) by field_simp [hk_posR.ne'],
          hrelR, neg_div, abs_neg]
        exact abs_of_pos (by positivity)
      · let i_star : Fin k := ⟨k / 3 + 1, by omega⟩
        refine ⟨i_star, ?_⟩
        have hrel : 3 * i_star.val = k + 1 := by dsimp only [i_star]; omega
        have hrelR : 3 * (i_star.val : ℝ) - (k : ℝ) = 1 := by
          have : (3 * (i_star.val : ℝ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hrel
          linarith
        have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        rw [show (i_star.val : ℝ) / (k : ℝ) - 1 / 3 = (3 * (i_star.val : ℝ) - (k : ℝ)) /
            (3 * (k : ℝ)) by field_simp [hk_posR.ne'], hrelR]
        exact abs_of_pos (by positivity)
    obtain ⟨i_star, hi_star⟩ := hchoose
    let θ_s : ℝ := fourierGridPoint (2 * k) ⟨i_star.val, by omega⟩
    let φ : ℝ := θ_s - θ₀
    have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hθ_s_eq : θ_s = ((i_star.val : ℝ) / (k : ℝ)) * Real.pi := by
      dsimp only [θ_s]; rw [fourierGridPoint_def]; push_cast; field_simp [hk_posR.ne']
    have hφ_abs : |φ| = Real.pi / (3 * (k : ℝ)) := by
      dsimp only [φ]; rw [hθ_s_eq, show θ₀ = (1 / 3 : ℝ) * Real.pi by dsimp [θ₀]; ring,
        ← sub_mul, abs_mul, abs_of_pos Real.pi_pos, hi_star, one_div_mul_eq_div]
    have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by
      have h4 : 2 ^ 4 ≤ 2 ^ t' := Nat.pow_le_pow_right two_pos ht'_ge4
      have h4' : 4 ≤ k := by change 16 ≤ k at h4; omega
      exact_mod_cast h4'
    have hφ_le_pi6 : |φ| ≤ Real.pi / 6 := by
      rw [hφ_abs]
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    have hsin_ne : Real.sin φ ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      rcases h0 with ⟨m, hm⟩
      have hpi := Real.pi_pos
      have hm_abs : |(m : ℝ)| ≤ 1 / 6 := by
        have h1 : |(m : ℝ)| * Real.pi ≤ (1 / 6) * Real.pi := by
          calc |(m : ℝ)| * Real.pi = |(m : ℝ) * Real.pi| := by
                rw [abs_mul, abs_of_pos Real.pi_pos]
            _ = |φ| := by rw [hm]
            _ ≤ Real.pi / 6 := hφ_le_pi6
            _ = (1 / 6) * Real.pi := by ring
        nlinarith [Real.pi_pos]
      have hm0 : m = 0 := by
        rcases lt_trichotomy m 0 with hlt | rfl | hgt
        · have hml : m ≤ -1 := by omega
          have hmr : (m : ℝ) ≤ -1 := by exact_mod_cast hml
          rw [abs_of_neg (by linarith)] at hm_abs
          linarith
        · rfl
        · have hml : 1 ≤ m := by omega
          have hmr : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hml
          rw [abs_of_pos (by linarith)] at hm_abs
          linarith
      rw [hm0, Int.cast_zero, zero_mul] at hm
      have hφ0 : |φ| = 0 := by rw [← hm, abs_zero]
      rw [hφ_abs] at hφ0
      have hpos_div : (0 : ℝ) < Real.pi / (3 * (k : ℝ)) := by positivity
      exact hpos_div.ne' hφ0
    have hinv_diag : (coarseSymbol f p (2 * θ_s))⁻¹ =
        diagonal ![(((12 * Real.sin φ ^ 2)⁻¹ : ℝ) : ℂ), 4⁻¹] := by
      rw [hcoarse_eq θ_s]
      refine Matrix.inv_eq_right_inv ?_
      rw [diagonal_mul_diagonal]
      ext a b; fin_cases a <;> fin_cases b <;> simp [φ]
      have hsin_c : (Complex.sin ((θ_s : ℂ) - (θ₀ : ℂ))) ≠ 0 := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hsin_ne
      field_simp [hsin_c]
    have hentry_norm : ‖vCycleSymbolProjector f p θ_s (0, 0) (0, 1)‖ =
        (2 + 2 * Real.cos φ) / (12 * |Real.sin φ|) := by
      have hshift_pi : θ_s + Real.pi - θ₀ = φ + Real.pi := by dsimp only [φ]; ring
      have hexp_pi : Complex.exp (Complex.I * ((θ_s + Real.pi - θ₀ : ℝ) : ℂ)) =
          -Complex.exp (Complex.I * (φ : ℂ)) := by
        rw [hshift_pi, show Complex.I * ((φ + Real.pi : ℝ) : ℂ) =
            Complex.I * (φ : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I]; ring
      have hexp_npi : Complex.exp (-Complex.I * ((θ_s + Real.pi - θ₀ : ℝ) : ℂ)) =
          -Complex.exp (-Complex.I * (φ : ℂ)) := by
        rw [hshift_pi, show -Complex.I * ((φ + Real.pi : ℝ) : ℂ) =
            -Complex.I * (φ : ℂ) - (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
      set a := (1 + Complex.exp (Complex.I * (φ : ℂ))) ^ 2
      set b := (1 - Complex.exp (Complex.I * (φ : ℂ))) ^ 2
      set δ := Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-Complex.I * (φ : ℂ))
      have hp0_eq : p θ_s = of ![![a, 0], ![δ, 2]] := rfl
      have hp1_eq : p (θ_s + Real.pi) = of ![![b, 0], ![-δ, 2]] := by
        dsimp only [p]; rw [hexp_pi, hexp_npi]
        ext i j; fin_cases i <;> fin_cases j <;> simp [b, δ] <;> ring
      have hf0_eq : f θ_s = diagonal ![((2 - 2 * Real.cos φ : ℝ) : ℂ), 1] := rfl
      have hf1_eq : f (θ_s + Real.pi) = diagonal ![((2 + 2 * Real.cos φ : ℝ) : ℂ), 1] := by
        dsimp only [f]; rw [hshift_pi, Real.cos_add_pi]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have heq_entry : vCycleSymbolProjector f p θ_s (0, 0) (0, 1) =
          (2⁻¹ : ℂ) * (a * (((12 * Real.sin φ ^ 2)⁻¹ : ℝ) : ℂ) * star δ) := by
        rw [vCycleSymbolProjector_def, Matrix.smul_apply, smul_eq_mul, hinv_diag]
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
          aliasingBlockCol_apply, aliasingBlockDiag_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
          conjTranspose_apply, hp0_eq, hp1_eq, hf0_eq, hf1_eq, of_apply, diagonal_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
          add_zero, zero_add, mul_one]
      rw [heq_entry, norm_mul, norm_mul, norm_mul,
        show ‖(2⁻¹ : ℂ)‖ = 2⁻¹ by norm_num, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 12 * Real.sin φ ^ 2), norm_star]
      have hsq_p : ‖a‖ = 2 + 2 * Real.cos φ := by
        dsimp only [a]; rw [norm_pow, hnorm_plus_sq]
      have hdelta : ‖δ‖ = 2 * |Real.sin φ| := by
        have h2i : δ = 2 * Complex.I * (Real.sin φ : ℂ) := by
          dsimp only [δ]
          rw [mul_comm Complex.I (φ : ℂ), show -Complex.I * (φ : ℂ) =
            ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I]
          simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
          rw [← Complex.ofReal_sin]
          ring
        rw [h2i, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hsq_p, hdelta]
      have hsin_abs_ne : |Real.sin φ| ≠ 0 := abs_ne_zero.mpr hsin_ne
      rw [← sq_abs (Real.sin φ)]
      field_simp [hsin_abs_ne]
    have hcos_ge_zero : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc
      (abs_le.mp (hφ_le_pi6.trans (by linarith [Real.pi_pos])))
    have hsin_le_abs : |Real.sin φ| ≤ Real.pi / (3 * (k : ℝ)) :=
      Real.abs_sin_le_abs.trans_eq hφ_abs
    have hsin_abs_pos : 0 < |Real.sin φ| := abs_pos.mpr hsin_ne
    have hnorm_v_ge : ‖vCycleSymbolProjector f p θ_s‖ ≥
        ‖vCycleSymbolProjector f p θ_s (0, 0) (0, 1)‖ := by
      let e₁ : Fin 2 × Fin 2 → ℂ := Pi.single (0, 1) 1
      have he₁_norm : ‖WithLp.toLp 2 e₁‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Finset.sum_eq_single ((0 : Fin 2), (1 : Fin 2))]
        · simp [e₁]
        · intro u _ hu; simp [e₁, hu]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcomp : ‖vCycleSymbolProjector f p θ_s (0, 0) (0, 1)‖ ≤
          ‖WithLp.toLp 2 (vCycleSymbolProjector f p θ_s *ᵥ e₁)‖ := by
        have hval : (vCycleSymbolProjector f p θ_s *ᵥ e₁) (0, 0) =
            vCycleSymbolProjector f p θ_s (0, 0) (0, 1) := by
          rw [mulVec, dotProduct, Finset.sum_eq_single ((0 : Fin 2), (1 : Fin 2))]
          · simp [e₁]
          · intro u _ hu; simp [e₁, hu]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hval]
        exact PiLp.norm_apply_le (WithLp.toLp 2 (vCycleSymbolProjector f p θ_s *ᵥ e₁)) (0, 0)
      exact hcomp.trans
        ((l2_opNorm_mulVec _ (WithLp.toLp 2 e₁)).trans_eq (by rw [he₁_norm, mul_one]))
    have hpi_le_4 : Real.pi < 4 := Real.pi_lt_four
    have hge_C : C < (2 + 2 * Real.cos φ) / (12 * |Real.sin φ|) := by
      have hnum_ge : (2 : ℝ) ≤ 2 + 2 * Real.cos φ := by linarith
      have hden_le : 12 * |Real.sin φ| ≤ 16 / (k : ℝ) := by
        calc 12 * |Real.sin φ| ≤ 12 * (Real.pi / (3 * (k : ℝ))) := by linarith
          _ = 4 * Real.pi / (k : ℝ) := by ring
          _ ≤ 16 / (k : ℝ) := div_le_div_of_nonneg_right (by linarith) hk_posR.le
      have hk_ge_t : (t : ℝ) < (k : ℝ) := by
        have ht1 : t' < 2 ^ t' := Nat.lt_pow_self (le_refl 2)
        have hlt : t < k := (le_max_left t 4).trans_lt ht1
        exact_mod_cast hlt
      have hk_gt_C : C < (k : ℝ) / 8 := by
        have h1 : (12 * max C 0 + 1 : ℝ) < (t : ℝ) := ht
        have hk_ge_12t : 2 * t' ≤ k := by
          have hpow : ∀ n : ℕ, 4 ≤ n → 2 * n ≤ 2 ^ n := fun n ↦ by
            induction n with
            | zero => intro h; omega
            | succ m ih =>
                intro h
                rcases le_or_gt 4 m with hm | hm
                · have h4 : 4 ≤ 2 ^ m := (by norm_num : 4 ≤ 2 ^ 4).trans
                    (Nat.pow_le_pow_right two_pos hm)
                  have ih' := ih hm
                  rw [pow_succ']
                  omega
                · have hm3 : m = 3 := by omega
                  subst hm3; decide
          exact hpow t' ht'_ge4
        have hk_ge_2t : 2 * (t : ℝ) ≤ (k : ℝ) := by
          have : 2 * t ≤ k := (Nat.mul_le_mul_left 2 (le_max_left t 4)).trans hk_ge_12t
          exact_mod_cast this
        have h2 : max C 0 < (k : ℝ) / 8 := by linarith
        exact (le_max_left C 0).trans_lt h2
      calc C < (k : ℝ) / 8 := hk_gt_C
        _ = 2 / (16 / (k : ℝ)) := by field_simp [hk_posR.ne']; norm_num
        _ ≤ (2 + 2 * Real.cos φ) / (12 * |Real.sin φ|) :=
            div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le
    refine ⟨t', ht'_ge1, ?_⟩
    rw [l2_opNorm_galerkinProjector_circulant_eq_max_grid k f p hcoarse_unit]
    have hle_sup := Finset.le_sup' (fun i : Fin k ↦
      ‖vCycleSymbolProjector f p (fourierGridPoint (2 * k) ⟨i.val, by omega⟩)‖)
      (Finset.mem_univ i_star)
    exact hge_C.trans_le (hentry_norm.symm.trans_le (hnorm_v_ge.trans hle_sup))
  exact ⟨hf_single, hp_gram, hp_ii, hp0, hppi0, heig, hpos_all, hunbounded⟩

/-- **Block-circulant V-cycle hierarchy grid types**: `n ℓ := Fin (n₀ / 2 ^ ℓ) × Fin d`,
using `n₀` divisible by `2 ^ L` across levels `0 ≤ ℓ ≤ L`. -/
abbrev blockCirculantVGrid (n₀ d : ℕ) (ℓ : ℕ) : Type := Fin (n₀ / 2 ^ ℓ) × Fin d

/-- **End-to-end level-independent V-cycle contraction theorem (Sections 2.2 & 4.2)**:
for a block-circulant multigrid hierarchy on levels `0 ≤ ℓ < L` with matrix size `n₀ = 2 ^ t * k₀`
(`L ≤ t`), if each level `ℓ` has `A ℓ = blockCirculant (n₀ / 2^ℓ) (f_ℓ)` positive definite,
prolongation `P ℓ = circulantProjector (n₀ / 2^(ℓ+1)) p` injective and nonzero, damped
Richardson smoother `V ℓ = 1 - ω_ℓ • A ℓ` with `0 < ω_ℓ < 2 / C_ℓ` (`‖A ℓ‖ ≤ C_ℓ`), uniform
two-grid contraction `σ_ℓ ≤ σ_max < 1`, and uniform Galerkin projector norm
`‖galerkinProjector (A ℓ) (P ℓ)‖ ≤ δ_pi` with `(1 - σ_max) / τ_max > 0` where
`τ_max = (2 * ν / (2 - ω_max * C_max)) * δ_pi ^ 2` (by Lemma 2.2 `VCycle.lean`), then
`hermitianOpNorm (A 0) (mgmIterMatrix L A V ν P 0) ≤ 1 - δ_v < 1` and
`(spectralRadius ℂ (mgmIterMatrix L A V ν P 0)).toReal ≤ 1 - δ_v < 1` independently of `L` and
`n₀`. -/
theorem hermitianOpNorm_mgmIterMatrix_blockCirculant_le
    {d : ℕ} {L : ℕ} (hL : 0 < L) (n₀ : ℕ)
    (A : ∀ ℓ, Matrix (blockCirculantVGrid n₀ d ℓ) (blockCirculantVGrid n₀ d ℓ) ℂ)
    (P : ∀ ℓ, Matrix (blockCirculantVGrid n₀ d ℓ) (blockCirculantVGrid n₀ d (ℓ + 1)) ℂ)
    {C ω : ℕ → ℝ} {C_max σ_max δ_pi : ℝ} (ν : ℕ) (hν : 1 ≤ ν)
    (hGal : ∀ ℓ < L, A (ℓ + 1) = amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))
    (hA_pd : ∀ ℓ < L, (A ℓ).PosDef)
    (hP_inj : ∀ ℓ < L, Function.Injective (P ℓ).mulVec)
    (hP_ne : ∀ ℓ < L, P ℓ ≠ 0)
    (hAC : ∀ ℓ < L, ‖A ℓ‖ ≤ C ℓ)
    (hω0 : ∀ ℓ < L, 0 < ω ℓ)
    (hωC : ∀ ℓ < L, ω ℓ < 2 / C ℓ)
    (hω_prod : ∀ ℓ < L, ω ℓ * C ℓ ≤ C_max)
    (hC_max : C_max < 2)
    (hσ_max : σ_max < 1)
    (hδ_pi : 0 < δ_pi)
    (hTGM : ∀ ℓ < L, hermitianOpNorm (A ℓ)
      (tgmIterMatrix (A ℓ) (1 - ((ω ℓ : ℝ) : ℂ) • A ℓ) ν
        (1 - ((ω ℓ : ℝ) : ℂ) • A ℓ) ν (P ℓ)) ≤ σ_max)
    (hPi : ∀ ℓ < L, ‖galerkinProjector (A ℓ) (P ℓ)‖ ≤ δ_pi) :
    let V : ∀ ℓ, Matrix (blockCirculantVGrid n₀ d ℓ) (blockCirculantVGrid n₀ d ℓ) ℂ :=
      fun ℓ ↦ 1 - ((ω ℓ : ℝ) : ℂ) • A ℓ
    let τ_max : ℝ := (2 * (ν : ℝ) / (2 - C_max)) * δ_pi ^ 2
    let δ_v : ℝ := (1 - σ_max) / τ_max
    0 < δ_v ∧
      hermitianOpNorm (A 0) (mgmIterMatrix L A V ν P 0) ≤ 1 - δ_v ∧ 1 - δ_v < 1 ∧
      (spectralRadius ℂ (mgmIterMatrix L A V ν P 0)).toReal ≤ 1 - δ_v ∧
      (spectralRadius ℂ (mgmIterMatrix L A V ν P 0)).toReal < 1 := by
  dsimp only
  let V : ∀ ℓ, Matrix (blockCirculantVGrid n₀ d ℓ) (blockCirculantVGrid n₀ d ℓ) ℂ :=
    fun ℓ ↦ 1 - ((ω ℓ : ℝ) : ℂ) • A ℓ
  let τ_max : ℝ := (2 * (ν : ℝ) / (2 - C_max)) * δ_pi ^ 2
  let δ_v : ℝ := (1 - σ_max) / τ_max
  have hτ_pos : 0 < τ_max := by
    have hν1 : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden : 0 < 2 - C_max := sub_pos.mpr hC_max
    positivity
  have hδ_pos : 0 < δ_v := div_pos (sub_pos.mpr hσ_max) hτ_pos
  have hSA : ∀ ℓ < L, A ℓ * V ℓ = (V ℓ)ᴴ * A ℓ := fun ℓ hℓ ↦ by
    dsimp only [V]
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, (hA_pd ℓ hℓ).isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hV_lt : ∀ ℓ < L, hermitianOpNorm (A ℓ) (V ℓ ^ ν) < 1 := fun ℓ hℓ ↦ by
    have hC_pos : 0 < C ℓ := lt_of_le_of_ne ((norm_nonneg _).trans (hAC ℓ hℓ))
      (fun h0 ↦ by have h := hωC ℓ hℓ; rw [← h0, div_zero] at h; linarith [hω0 ℓ hℓ])
    by_cases hne : Nonempty (blockCirculantVGrid n₀ d ℓ)
    · have hS_det :=
        (CFC.sqrt (A ℓ)).isUnit_iff_isUnit_det.mp (hA_pd ℓ hℓ).isStrictlyPositive.isUnit_cfcSqrt
      have hcomm : CFC.sqrt (A ℓ) * V ℓ * (CFC.sqrt (A ℓ))⁻¹ = V ℓ := by
        dsimp only [V]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_nonsing_inv _ hS_det,
          Matrix.mul_smul, Matrix.smul_mul]
        congr 1; congr 1
        calc CFC.sqrt (A ℓ) * A ℓ * (CFC.sqrt (A ℓ))⁻¹
            = CFC.sqrt (A ℓ) * (CFC.sqrt (A ℓ) * CFC.sqrt (A ℓ)) * (CFC.sqrt (A ℓ))⁻¹ := by
              rw [CFC.sqrt_mul_sqrt_self (A ℓ) (hA_pd ℓ hℓ).posSemidef.nonneg]
          _ = A ℓ := by
              simp only [Matrix.mul_assoc, mul_nonsing_inv _ hS_det, Matrix.mul_one]
              exact CFC.sqrt_mul_sqrt_self (A ℓ) (hA_pd ℓ hℓ).posSemidef.nonneg
      rw [hermitianOpNorm_def, ← sqrt_conj_pow (hA_pd ℓ hℓ), hcomm]
      have hV_herm : (V ℓ).IsHermitian := by
        dsimp only [V]
        rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, (hA_pd ℓ hℓ).isHermitian.eq]
      have hV_norm : ‖V ℓ‖ < 1 := by
        rw [hV_herm.l2_opNorm_eq_norm_eigenvalues]
        let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖hV_herm.eigenvalues i‖)
        have hM0 : 0 ≤ M := (norm_nonneg (hV_herm.eigenvalues hne.some)).trans
          (Finset.le_sup' (fun i ↦ ‖hV_herm.eigenvalues i‖) (Finset.mem_univ hne.some))
        have hleM : ‖hV_herm.eigenvalues‖ ≤ M :=
          (pi_norm_le_iff_of_nonneg hM0).mpr fun i ↦
            Finset.le_sup' (fun j ↦ ‖hV_herm.eigenvalues j‖) (Finset.mem_univ i)
        have hM_lt : M < 1 := by
          rw [Finset.sup'_lt_iff]
          intro i _
          have hV_spec : V ℓ =
              Unitary.conjStarAlgAut ℂ _ (hA_pd ℓ hℓ).isHermitian.eigenvectorUnitary
                (diagonal (RCLike.ofReal ∘
                  fun j ↦ 1 - ω ℓ * (hA_pd ℓ hℓ).isHermitian.eigenvalues j)) := by
            have h1 := (hA_pd ℓ hℓ).isHermitian.one_sub_smul_eq_conjStarAlgAut_diagonal
              ((ω ℓ : ℝ) : ℂ)
            dsimp only [V]; rw [h1]
            congr 1; ext j k; by_cases hj : j = k <;> simp [hj, Function.comp_def]
          have hmem : ((hV_herm.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ (V ℓ) :=
            spectrum.algebraMap_mem ℂ (hV_herm.eigenvalues_mem_spectrum_real i)
          have hspec_eq : spectrum ℂ (V ℓ) = spectrum ℂ
              ((Unitary.conjStarAlgAut ℂ _
                (hA_pd ℓ hℓ).isHermitian.eigenvectorUnitary).toAlgEquiv
                (diagonal (RCLike.ofReal ∘
                  fun j ↦ 1 - ω ℓ * (hA_pd ℓ hℓ).isHermitian.eigenvalues j))) := by
            change spectrum ℂ (V ℓ) = spectrum ℂ (Unitary.conjStarAlgAut ℂ _
              (hA_pd ℓ hℓ).isHermitian.eigenvectorUnitary _)
            rw [hV_spec]
          rw [hspec_eq, AlgEquiv.spectrum_eq, spectrum_diagonal] at hmem
          rcases Set.mem_range.mp hmem with ⟨j, hj⟩
          have hjr : hV_herm.eigenvalues i =
              1 - ω ℓ * (hA_pd ℓ hℓ).isHermitian.eigenvalues j := by
            simpa [Function.comp_apply] using congrArg Complex.re hj.symm
          have ht0 : 0 < (hA_pd ℓ hℓ).isHermitian.eigenvalues j :=
            (hA_pd ℓ hℓ).eigenvalues_pos j
          have htC : (hA_pd ℓ hℓ).isHermitian.eigenvalues j ≤ C ℓ :=
            (le_abs_self _).trans <|
              ((Real.norm_eq_abs _ ▸
                norm_le_pi_norm (hA_pd ℓ hℓ).isHermitian.eigenvalues j).trans_eq
                (hA_pd ℓ hℓ).isHermitian.l2_opNorm_eq_norm_eigenvalues.symm).trans (hAC ℓ hℓ)
          have hωC_lt : ω ℓ * C ℓ < 2 := (lt_div_iff₀ hC_pos).mp (hωC ℓ hℓ)
          rw [hjr, Real.norm_eq_abs, abs_lt]
          exact ⟨by nlinarith [mul_le_mul_of_nonneg_left htC (hω0 ℓ hℓ).le],
            by nlinarith [mul_pos (hω0 ℓ hℓ) ht0]⟩
        exact hleM.trans_lt hM_lt
      have hpow_le : ‖V ℓ ^ ν‖ ≤ ‖V ℓ‖ ^ ν := by
        have hpow_all : ∀ m : ℕ, 1 ≤ m → ‖V ℓ ^ m‖ ≤ ‖V ℓ‖ ^ m := fun m hm ↦ by
          induction m with
          | zero => omega
          | succ k ih =>
              rcases eq_or_lt_of_le (Nat.zero_le k) with hk | hk
              · simp [← hk]
              · calc ‖V ℓ ^ (k + 1)‖ = ‖V ℓ ^ k * V ℓ‖ := by rw [pow_succ]
                  _ ≤ ‖V ℓ ^ k‖ * ‖V ℓ‖ := l2_opNorm_mul _ _
                  _ ≤ ‖V ℓ‖ ^ k * ‖V ℓ‖ := mul_le_mul_of_nonneg_right (ih hk) (norm_nonneg _)
                  _ = ‖V ℓ‖ ^ (k + 1) := by rw [pow_succ]
        exact hpow_all ν hν
      exact hpow_le.trans_lt (pow_lt_one₀ (norm_nonneg _) hV_norm (by omega))
    · exfalso; apply hP_ne ℓ hℓ; ext i _; exact (hne ⟨i⟩).elim
  have hPi_le : ∀ ℓ < L,
      hermitianOpNorm (A ℓ * (1 - V ℓ ^ (2 * ν))⁻¹) (galerkinProjector (A ℓ) (P ℓ)) ^ 2 ≤
        τ_max := fun ℓ hℓ ↦ by
    have hlem22 := hermitianOpNorm_galerkinProjector_richardson_nu_sq_le
      (hA_pd ℓ hℓ) (hAC ℓ hℓ) (hω0 ℓ hℓ) (hωC ℓ hℓ) hν (P ℓ)
    have hden_pos : 0 < 2 - C_max := sub_pos.mpr hC_max
    have hfrac : 2 * (ν : ℝ) / (2 - ω ℓ * C ℓ) ≤ 2 * (ν : ℝ) / (2 - C_max) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith [hω_prod ℓ hℓ])
    have hpi_sq : ‖galerkinProjector (A ℓ) (P ℓ)‖ ^ 2 ≤ δ_pi ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hPi ℓ hℓ) 2
    exact hlem22.trans (mul_le_mul hfrac hpi_sq (sq_nonneg _) (by positivity))
  have hnorm_bd := hermitianOpNorm_mgmIterMatrix_le hL A V ν P hGal hA_pd hP_inj hP_ne hSA hV_lt
    hTGM (fun _ _ ↦ hσ_max) hPi_le (fun _ _ ↦ hτ_pos) hδ_pos (fun _ _ ↦ le_rfl)
  have hrad_bd := spectralRadius_mgmIterMatrix_le hL A V ν P hGal hA_pd hP_inj hP_ne hSA hV_lt
    hTGM (fun _ _ ↦ hσ_max) hPi_le (fun _ _ ↦ hτ_pos) hδ_pos (fun _ _ ↦ le_rfl)
  exact ⟨hδ_pos, hnorm_bd.1, hnorm_bd.2, hrad_bd.1, hrad_bd.2⟩

end LemmaFourSeven

end Papers.arxiv_2101_06434
