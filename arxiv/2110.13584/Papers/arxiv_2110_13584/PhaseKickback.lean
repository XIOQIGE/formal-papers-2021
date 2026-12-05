module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Clinton, Johannes Bausch, Joel
   Klassen, Toby Cubitt, "Phase Estimation of Local Hamiltonians on NISQ Hardware",
   arXiv:2110.13584, https://arxiv.org/abs/2110.13584. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2110_13584.SubCircuitModel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Phase Kickback, Time-Series Data, and Local-Control Cat-State Protocol

This module formalizes Section 2.2 (`subsec:phaseEst-by-cpp`) and Section 4.1
(`subsec:subcicuit-soln-QEEP`) of Laura Clinton, Johannes Bausch, Joel Klassen, and Toby Cubitt,
*Phase Estimation of Local Hamiltonians on NISQ Hardware* (`arXiv:2110.13584`).

## Main definitions

* `Papers.arxiv_2110_13584.paperFourier`, `paperInvFourier`, `reflection`: the Fourier
  transform conventions of Section 2.2 (`main.tex:358-369`).
* `Papers.arxiv_2110_13584.timeSeries`: spectral time-series data
  `g(t) = Tr (ρ exp (i t H))` (`eq:g(t)`, `main.tex:375-377`).
* `Papers.arxiv_2110_13584.phaseKickbackState`: the controlled time-evolution state `ρ_{CI}`
  on control and input registers (`main.tex:434`).
* `Papers.arxiv_2110_13584.augmentedHamiltonian`: the locally controlled augmented Hamiltonian
  `H' = ∑_a α_a Z_{a'} ⊗ h_a` (`main.tex:639`).
* `Papers.arxiv_2110_13584.catStateVector` and `uncomputeCatMatrix`: the cat-state initial
  state (`main.tex:643`) and its uncomputation CNOT cascade (`fig:local-time-series`,
  `main.tex:695-696`).

## Main results

* `Papers.arxiv_2110_13584.paperInvFourier_eq_two_pi_mul_paperFourier_reflection` and
  `counterexample_paperInvFourier_ne_paperFourier_reflection`: exact relation `ℱ⁻¹ = 2π ℱ ℛ`
  under the paper's normalization (noting the dropped `2π` factor in `main.tex:369`).
* `Papers.arxiv_2110_13584.timeSeries_eq_spectral_sum`, `norm_timeSeries_le_one`,
  `timeSeries_neg_eq_conj`: spectral expansion `g(t) = ∑_n e^{i λ_n t} ⟨φ_n|ρ|φ_n⟩`, unit
  bound `‖g(t)‖ ≤ 1`, and conjugate symmetry `g(-t) = g(t)*`.
* `Papers.arxiv_2110_13584.phaseKickback_expect_X_add_I_Y`: exact phase-kickback identity
  `⟨X_C + i Y_C⟩ = Tr (ρ exp (-i t H)) = g(-t) = g(t)*` (`eq:gk`, `main.tex:438-439`).
* `Papers.arxiv_2110_13584.catState_evolved_eq`: exact evolution under `exp (i (t/2) H')`
  (`main.tex:647`).
* `Papers.arxiv_2110_13584.localControl_after_uncompute_expect`: recovering `g(t)` (via
  `X_{1'} - i Y_{1'}`) and `g(-t)` (via `X_{1'} + i Y_{1'}`) after cat-state uncomputation
  (`fig:local-time-series`), paired with `counterexample_catState_without_uncompute_expect_zero`.
-/

public section

namespace Papers.arxiv_2110_13584

open Matrix Cslib.Quantum MeasureTheory
open scoped Kronecker ComplexOrder InnerProductSpace

private theorem toEuclideanLin_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp :=
  rfl

/-! ### Fourier transform conventions (`main.tex:358-369`) -/

/-- Forward Fourier transform convention of Section 2.2 (`main.tex:359`):
`ℱ[f](w) = (1 / 2π) ∫ f(t) exp (-i w t) dt`. -/
noncomputable def paperFourier (f : ℝ → ℂ) (w : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t : ℝ, f t * Complex.exp (-Complex.I * (w : ℂ) * (t : ℂ))

/-- Unfolding identity for `paperFourier`. -/
theorem paperFourier_eq (f : ℝ → ℂ) (w : ℝ) :
    paperFourier f w =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, f t * Complex.exp (-Complex.I * (w : ℂ) * (t : ℂ)) := by
  rfl

/-- Inverse Fourier transform convention of Section 2.2 (`main.tex:361`):
`ℱ⁻¹[F](t) = ∫ F(w) exp (i w t) dw`. -/
noncomputable def paperInvFourier (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ w : ℝ, F w * Complex.exp (Complex.I * (w : ℂ) * (t : ℂ))

/-- Reflection functional `ℛ[f](t) = f(-t)` (`main.tex:369`). -/
def reflection (f : ℝ → ℂ) (t : ℝ) : ℂ := f (-t)

/-- Under the asymmetric Fourier normalization of `main.tex:359-361`, the inverse transform
satisfies `ℱ⁻¹[F](t) = 2π · ℱ[ℛ[F]](t)`. -/
theorem paperInvFourier_eq_two_pi_mul_paperFourier_reflection (F : ℝ → ℂ) (t : ℝ) :
    paperInvFourier F t = ((2 * Real.pi : ℝ) : ℂ) * paperFourier (reflection F) t := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  simp only [paperInvFourier, paperFourier, reflection, ← mul_assoc, mul_inv_cancel₀ hpi,
    one_mul]
  have hneg := Measure.integral_comp_mul_left
    (fun w : ℝ ↦ F w * Complex.exp (Complex.I * (w : ℂ) * (t : ℂ))) (-1 : ℝ)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
  rw [← hneg]
  congr 1
  ext w
  push_cast
  ring_nf

/-- Counterexample to the literal remark `ℱ⁻¹ = ℱ ℛ` in `main.tex:369` (which omits the
factor `2π` under `main.tex:359-361`): for `F = 1_{[0,1]}` at `t = 0`,
`ℱ⁻¹[F](0) = 1 ≠ (2π)⁻¹ = ℱ[ℛ[F]](0)`. -/
theorem counterexample_paperInvFourier_ne_paperFourier_reflection :
    let F : ℝ → ℂ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
    paperInvFourier F 0 ≠ paperFourier (reflection F) 0 := by
  intro F
  have hinv : paperInvFourier F 0 = 1 := by
    simp only [paperInvFourier, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, F,
      integral_indicator measurableSet_Icc, integral_const, Measure.real_def,
      Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_smul]
  have hrel := paperInvFourier_eq_two_pi_mul_paperFourier_reflection F 0
  intro heq
  rw [← heq, hinv, mul_one] at hrel
  have hpi_real : 1 = 2 * Real.pi := by exact_mod_cast hrel
  linarith [Real.pi_gt_three]

/-! ### Spectral time-series function `g(t)` (`eq:g(t)`, `main.tex:375-377`) -/

/-- Spectral time-series function `g(t) := Tr (ρ exp (i t H))` (`eq:g(t)`, `main.tex:375-377`). -/
noncomputable def timeSeries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H ρ : Matrix ι ι ℂ) (t : ℝ) : ℂ :=
  (ρ * NormedSpace.exp ((Complex.I * (t : ℂ)) • H)).trace

/-- Spectral diagonalization of the unitary time evolution `exp (i t H)` for Hermitian `H`. -/
theorem exp_mul_I_eq_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun n ↦ Complex.exp (Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ))) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU_mul' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  let u : (Matrix ι ι ℂ)ˣ := ⟨star U, U, hU_mul', hU_mul⟩
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hsmul :
      (Complex.I * (t : ℂ)) • H =
        ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) *
          Matrix.diagonal (fun n ↦ Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) *
          ((u : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
    calc
      (Complex.I * (t : ℂ)) • H
        = (Complex.I * (t : ℂ)) •
            (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) :=
          congrArg ((Complex.I * (t : ℂ)) • ·) hspec
      _ = U * ((Complex.I * (t : ℂ)) • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) *
            star U := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) *
            Matrix.diagonal (fun n ↦ Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) *
            ((u : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
          change U * ((Complex.I * (t : ℂ)) • Matrix.diagonal _) * star U =
            U * Matrix.diagonal _ * star U
          congr 2
          ext a b
          by_cases hab : a = b
          · subst hab
            simp only [Matrix.smul_apply, Matrix.diagonal_apply, ite_true, smul_eq_mul,
              Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
            ring
          · simp [hab]
  rw [hsmul, Matrix.exp_units_conj', Matrix.exp_diagonal]
  simp only [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  rfl

/-- Spectral representation of the time-series function (`eq:g(t)`, `main.tex:376`):
`g(t) = ∑_n e^{i λ_n t} ⟨φ_n | ρ | φ_n⟩`. -/
theorem timeSeries_eq_spectral_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (t : ℝ) :
    timeSeries H ρ t =
      ∑ n : ι, Complex.exp (Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) *
        ⟪hH.eigenvectorBasis n, ρ.toEuclideanLin (hH.eigenvectorBasis n)⟫_ℂ := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ :=
    Matrix.diagonal fun n ↦ Complex.exp (Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ))
  have hexp : NormedSpace.exp ((Complex.I * (t : ℂ)) • H) = U * D * star U :=
    exp_mul_I_eq_conj_diagonal hH t
  rw [timeSeries, hexp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hdiag : ((star U * (ρ * (U * D))) n n) =
      ((star U * ρ * U) n n) *
        Complex.exp (Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_apply]
    rw [Finset.sum_eq_single n]
    · simp [D]
    · intro k _ hkn
      simp [D, hkn]
    · intro hn
      exact (hn (Finset.mem_univ n)).elim
  rw [hdiag, mul_comm]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply, toEuclideanLin_ofLp, Matrix.mulVec, dotProduct]
  have hU_col : ∀ k, U k n = (hH.eigenvectorBasis n).ofLp k := fun k ↦
    hH.eigenvectorUnitary_apply k n
  rw [hU_col i, mul_comm]
  congr 1

/-- At `t = 0`, `g(0) = 1` for any density matrix `ρ`. -/
theorem timeSeries_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    timeSeries H ρ 0 = 1 := by
  simp [timeSeries, NormedSpace.exp_zero, hρ.trace_eq_one]

/-- Conjugate symmetry `g(-t) = g(t)*` (`eq:gk`, `main.tex:439`) for Hermitian `H` and `ρ`. -/
theorem timeSeries_neg_eq_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hρ : ρ.IsHermitian) (t : ℝ) :
    timeSeries H ρ (-t) = star (timeSeries H ρ t) := by
  rw [timeSeries, timeSeries]
  have hstar_exp :
      (NormedSpace.exp ((Complex.I * (t : ℂ)) • H))ᴴ =
        NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • H) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq, star_mul',
      RCLike.star_def, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast
    ring
  rw [← hstar_exp, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq,
    Matrix.trace_mul_comm]

/-- Spectral weights `⟨φ_n | ρ | φ_n⟩` are real and nonnegative for any density matrix `ρ`,
and sum to `1`. -/
private theorem spectral_weight_nonneg_and_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (∀ n : ι,
      0 ≤ ⟪hH.eigenvectorBasis n, ρ.toEuclideanLin (hH.eigenvectorBasis n)⟫_ℂ) ∧
      ∑ n : ι, ⟪hH.eigenvectorBasis n, ρ.toEuclideanLin (hH.eigenvectorBasis n)⟫_ℂ = 1 := by
  constructor
  · intro n
    rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp]
    simpa [dotProduct, Matrix.mulVec, mul_comm] using
      hρ.posSemidef.dotProduct_mulVec_nonneg (hH.eigenvectorBasis n).ofLp
  · have h0 := timeSeries_eq_spectral_sum hH ρ 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h0
    rw [← h0, timeSeries_zero H hρ]

/-- Boundedness of the time-series data: `‖g(t)‖ ≤ 1` (`main.tex:993`). -/
theorem norm_timeSeries_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (t : ℝ) :
    ‖timeSeries H ρ t‖ ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := spectral_weight_nonneg_and_sum hH hρ
  rw [timeSeries_eq_spectral_sum hH ρ t]
  calc
    ‖∑ n : ι, Complex.exp (Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) *
        ⟪hH.eigenvectorBasis n, ρ.toEuclideanLin (hH.eigenvectorBasis n)⟫_ℂ‖
      ≤ ∑ n : ι, ‖Complex.exp (Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) *
          ⟪hH.eigenvectorBasis n, ρ.toEuclideanLin (hH.eigenvectorBasis n)⟫_ℂ‖ :=
      norm_sum_le _ _
    _ = ∑ n : ι,
        (⟪hH.eigenvectorBasis n, ρ.toEuclideanLin (hH.eigenvectorBasis n)⟫_ℂ).re := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ))‖ = 1 := by
        rw [show Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ) =
            ((hH.eigenvalues n * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp1, one_mul]
      set z := ⟪hH.eigenvectorBasis n, ρ.toEuclideanLin (hH.eigenvectorBasis n)⟫_ℂ
      have hre : 0 ≤ z.re := (Complex.le_def.mp (hnn n)).1
      have him : z.im = 0 := (Complex.le_def.mp (hnn n)).2.symm
      have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre, Complex.ofReal_re]
    _ = 1 := by
      have hre := congrArg Complex.re hsum
      simpa using hre

/-- Time-series function for the maximally mixed state `ρ = I / 2^Q`:
`g(t) = 2^{-Q} ∑_n e^{i λ_n t}`. -/
theorem timeSeries_maximallyMixed {Q : ℕ}
    {H : Matrix (Fin Q → Bool) (Fin Q → Bool) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    timeSeries H (maximallyMixed Q) t =
      ((2 ^ Q : ℂ)⁻¹) *
        ∑ n : Fin Q → Bool, Complex.exp (Complex.I * (hH.eigenvalues n : ℂ) * (t : ℂ)) := by
  rw [timeSeries_eq_spectral_sum hH (maximallyMixed Q) t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h1 : (maximallyMixed Q).toEuclideanLin (hH.eigenvectorBasis n) =
      ((2 ^ Q : ℂ)⁻¹) • (hH.eigenvectorBasis n) := by
    ext i
    rw [toEuclideanLin_ofLp, maximallyMixed_eq]
    simp [Matrix.smul_mulVec]
  have hnorm1 : ⟪hH.eigenvectorBasis n, hH.eigenvectorBasis n⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 n]
    simp
  rw [h1, inner_smul_right, hnorm1, mul_one, mul_comm]

/-! ### Phase kickback without QFT (`eq:gk`, `main.tex:434-440`) -/

/-- The single-qubit `|+⟩⟨+|` density matrix `(1 / 2) [[1, 1], [1, 1]]`. -/
noncomputable def plusState : Matrix Bool Bool ℂ :=
  (2 : ℂ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℂ)

/-- `|+⟩⟨+|` is a density matrix. -/
theorem isDensityMatrix_plusState : IsDensityMatrix plusState := by
  let ψ : EuclideanSpace ℂ Bool := WithLp.toLp 2 fun _ ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [ψ]
    nlinarith [norm_nonneg ψ]
  have hpure : pureState ψ = plusState := by
    ext b c
    simp only [pureState_apply, plusState, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      mul_one, ψ, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [← hpure]
  exact isDensityMatrix_pureState hnorm

/-- Controlled unitary evolution `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U` on `Bool × ι`. -/
def controlledEvolutionMatrix {ι : Type*} [DecidableEq ι] (U : Matrix ι ι ℂ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      if p.1 then U p.2 q.2 else (1 : Matrix ι ι ℂ) p.2 q.2
    else 0

/-- Controlled unitary evolution is unitary whenever `U` is unitary. -/
theorem controlledEvolutionMatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    controlledEvolutionMatrix U ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  ext ⟨b, i⟩ ⟨c, j⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, controlledEvolutionMatrix,
    Matrix.of_apply]
  cases b <;> cases c
  · simp only [Prod.mk.injEq, true_and]
    rw [Finset.sum_eq_single false]
    · simp [Matrix.one_apply, eq_comm]
    · intro k _ hk; cases k <;> simp at hk ⊢
    · intro h; exact (h (Finset.mem_univ false)).elim
  · simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq, false_and]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k <;> simp
  · simp only [Bool.true_eq_false, ite_false, Prod.mk.injEq, false_and]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k <;> simp
  · simp only [Prod.mk.injEq, true_and]
    rw [Finset.sum_eq_single true]
    · have hij := congrFun (congrFun hU i) j
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] using hij
    · intro k _ hk; cases k <;> simp at hk ⊢
    · intro h; exact (h (Finset.mem_univ true)).elim

/-- Joint control-input state `ρ_{CI}(t)` after controlled evolution `U(t) = exp (-i t H)`
from `|+⟩⟨+| ⊗ ρ` (`main.tex:434`). -/
noncomputable def phaseKickbackState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H ρ : Matrix ι ι ℂ) (t : ℝ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  let U := NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • H)
  let cU := controlledEvolutionMatrix U
  cU * (plusState ⊗ₖ ρ) * cUᴴ

/-- `phaseKickbackState H ρ t` is a density matrix for Hermitian `H` and density matrix `ρ`. -/
theorem isDensityMatrix_phaseKickbackState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hρ : IsDensityMatrix ρ) (t : ℝ) :
    IsDensityMatrix (phaseKickbackState H ρ t) := by
  have hprod : IsDensityMatrix (plusState ⊗ₖ ρ) :=
    ⟨isDensityMatrix_plusState.posSemidef.kronecker hρ.posSemidef, by
      rw [Matrix.trace_kronecker, isDensityMatrix_plusState.trace_eq_one, hρ.trace_eq_one,
        mul_one]⟩
  exact hprod.conj_unitary (controlledEvolutionMatrix_mem_unitaryGroup
    (expI_mem_unitaryGroup H hH (-t)))

/-- Reduced control state `Tr_I (ρ_{CI}(t))` after phase kickback: diagonal entries are `1 / 2`,
`(0, 1)` entry is `g(t) / 2`, and `(1, 0)` entry is `g(-t) / 2`. -/
theorem partialTraceRight_phaseKickbackState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hρ : IsDensityMatrix ρ) (t : ℝ)
    (b c : Bool) :
    partialTraceRight (phaseKickbackState H ρ t) b c =
      (2 : ℂ)⁻¹ *
        match b, c with
        | false, false => 1
        | false, true => timeSeries H ρ t
        | true, false => timeSeries H ρ (-t)
        | true, true => 1 := by
  set U : Matrix ι ι ℂ := NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • H)
  have hU_unit : U ∈ Matrix.unitaryGroup ι ℂ := expI_mem_unitaryGroup H hH (-t)
  have hU_star : Uᴴ = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq, star_mul',
      RCLike.star_def, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast
    ring
  have hblock : ∀ x y : Bool, ∀ i j : ι,
      phaseKickbackState H ρ t (x, i) (y, j) =
        (2 : ℂ)⁻¹ *
          ((if x then U else 1) * ρ * (if y then Uᴴ else 1)) i j := by
    intro x y i j
    change (controlledEvolutionMatrix U * (plusState ⊗ₖ ρ) *
        (controlledEvolutionMatrix U)ᴴ) (x, i) (y, j) = _
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      controlledEvolutionMatrix, Matrix.of_apply, Matrix.kroneckerMap_apply, plusState,
      Matrix.smul_apply, smul_eq_mul, mul_one]
    rw [Finset.sum_eq_single y]
    · simp only [ite_true]
      trans ∑ k : ι,
          ((∑ l : ι,
              (if x then U i l else (1 : Matrix ι ι ℂ) i l) * ((2 : ℂ)⁻¹ * ρ l k)) *
            star (if y then U j k else (1 : Matrix ι ι ℂ) j k))
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [Finset.sum_eq_single x]
        · simp
        · intro a _ hax
          have hxa : x ≠ a := Ne.symm hax
          simp [hxa]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      · cases x <;> cases y <;>
          simp [Finset.mul_sum, Finset.sum_mul, Matrix.conjTranspose_apply,
            Matrix.one_apply, mul_assoc, mul_left_comm, mul_comm]
    · intro a _ hay
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [Ne.symm hay]
    · intro hy
      exact (hy (Finset.mem_univ y)).elim
  rw [partialTraceRight_apply]
  simp_rw [hblock, ← Finset.mul_sum]
  congr 1
  cases b <;> cases c
  · simpa [Matrix.trace, Matrix.diag_apply] using hρ.trace_eq_one
  · simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, hU_star]
    rfl
  · simp only [Bool.false_eq_true, ite_false, ite_true, mul_one]
    change (U * ρ).trace = (ρ * U).trace
    exact Matrix.trace_mul_comm U ρ
  · simp only [ite_true]
    change (U * ρ * Uᴴ).trace = 1
    rw [Matrix.trace_mul_cycle,
      show Uᴴ * U = 1 by simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hU_unit,
      one_mul, hρ.trace_eq_one]

/-- Exact phase-kickback expectation identity (`eq:gk`, `main.tex:438-439`):
`⟨X_C + i Y_C⟩ = Tr (ρ exp (-i t H)) = g(-t) = g(t)*`. -/
theorem phaseKickback_expect_X_add_I_Y {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hρ : IsDensityMatrix ρ) (t : ℝ) :
    (((pauliX + Complex.I • pauliY) ⊗ₖ (1 : Matrix ι ι ℂ)) *
        phaseKickbackState H ρ t).trace = timeSeries H ρ (-t) ∧
      timeSeries H ρ (-t) = star (timeSeries H ρ t) := by
  have hXY : pauliX + Complex.I • pauliY =
      Matrix.of fun b c : Bool ↦ if b = false ∧ c = true then (2 : ℂ) else 0 := by
    ext b c
    cases b <;> cases c <;> simp [Matrix.add_apply, Matrix.smul_apply]
    · norm_num
  have htr :
      (((pauliX + Complex.I • pauliY) ⊗ₖ (1 : Matrix ι ι ℂ)) *
          phaseKickbackState H ρ t).trace =
        ((pauliX + Complex.I • pauliY) *
          partialTraceRight (phaseKickbackState H ρ t)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, partialTraceRight_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  constructor
  · rw [htr, hXY, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_bool]
    have htf := partialTraceRight_phaseKickbackState hH hρ t true false
    simp only [Bool.true_eq_false, Bool.false_eq_true, false_and, and_false, ite_false,
      zero_mul, add_zero, and_self, ite_true, zero_add]
    rw [htf]
    ring
  · exact timeSeries_neg_eq_conj hH hρ.posSemidef.isHermitian t

/-! ### Local-control augmented Hamiltonian and cat-state protocol (`main.tex:637-703`) -/

/-- Single-ancilla Pauli `Z` operator acting on ancilla wire `k : Fin K`. -/
def ancillaZ {K : ℕ} (k : Fin K) : Matrix (Fin K → Bool) (Fin K → Bool) ℂ :=
  Matrix.diagonal fun b ↦ if b k then -1 else 1

/-- Augmented Hamiltonian `H' := ∑_a α_a Z_{a'} ⊗ h_a` acting on `K` local control ancillas
and the data system `ι` (`main.tex:639`). -/
def augmentedHamiltonian {K m : ℕ} {ι : Type*}
    (α : Fin m → ℝ) (h : Fin m → Matrix ι ι ℂ) (anc : Fin m → Fin K) :
    Matrix ((Fin K → Bool) × ι) ((Fin K → Bool) × ι) ℂ :=
  ∑ a : Fin m, (α a : ℂ) • (ancillaZ (anc a) ⊗ₖ h a)

/-- The data-register Hamiltonian `H = ∑_a α_a h_a`. -/
def localHamiltonian {m : ℕ} {ι : Type*}
    (α : Fin m → ℝ) (h : Fin m → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ a : Fin m, (α a : ℂ) • h a

/-- Conditional Hamiltonian block `H_b = ∑_a (±1) α_a h_a` selected by ancilla string `b`. -/
def ancillaBlockHamiltonian {K m : ℕ} {ι : Type*}
    (α : Fin m → ℝ) (h : Fin m → Matrix ι ι ℂ)
    (anc : Fin m → Fin K) (b : Fin K → Bool) : Matrix ι ι ℂ :=
  ∑ a : Fin m, ((if b (anc a) then (-1 : ℂ) else 1) * (α a : ℂ)) • h a

/-- On the all-zero ancilla state `|0⋯0⟩`, the conditional block equals `+H`. -/
theorem ancillaBlockHamiltonian_allFalse {K m : ℕ} {ι : Type*}
    (α : Fin m → ℝ) (h : Fin m → Matrix ι ι ℂ) (anc : Fin m → Fin K) :
    ancillaBlockHamiltonian α h anc (fun _ ↦ false) = localHamiltonian α h := by
  simp [ancillaBlockHamiltonian, localHamiltonian]

/-- On the all-one ancilla state `|1⋯1⟩`, the conditional block equals `-H`. -/
theorem ancillaBlockHamiltonian_allTrue {K m : ℕ} {ι : Type*}
    (α : Fin m → ℝ) (h : Fin m → Matrix ι ι ℂ) (anc : Fin m → Fin K) :
    ancillaBlockHamiltonian α h anc (fun _ ↦ true) = -localHamiltonian α h := by
  simp [ancillaBlockHamiltonian, localHamiltonian, Finset.sum_neg_distrib]

/-- The augmented Hamiltonian is Hermitian whenever each local term `h a` is Hermitian. -/
theorem augmentedHamiltonian_isHermitian {K m : ℕ} {ι : Type*}
    (α : Fin m → ℝ) (h : Fin m → Matrix ι ι ℂ) (hh : ∀ a, (h a).IsHermitian)
    (anc : Fin m → Fin K) :
    (augmentedHamiltonian α h anc).IsHermitian := by
  rw [augmentedHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_kronecker, (hh a).eq]
  congr 2
  ext b c
  by_cases hbc : b = c
  · subst hbc
    by_cases hbk : b (anc a) <;> simp [ancillaZ, Matrix.conjTranspose_apply, hbk]
  · simp [ancillaZ, Matrix.conjTranspose_apply, hbc, Ne.symm hbc]

/-- Entrywise block-diagonal structure of `c • H'`. -/
private theorem smul_augmentedHamiltonian_apply {K m : ℕ} {ι : Type*}
    (α : Fin m → ℝ) (h : Fin m → Matrix ι ι ℂ) (anc : Fin m → Fin K) (c : ℂ)
    (b b' : Fin K → Bool) (i j : ι) :
    (c • augmentedHamiltonian α h anc) (b, i) (b', j) =
      if b = b' then (c • ancillaBlockHamiltonian α h anc b) i j else 0 := by
  simp only [Matrix.smul_apply, augmentedHamiltonian, ancillaBlockHamiltonian, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, ancillaZ, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hbb' : b = b'
  · subst hbb'
    simp only [ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  · simp [hbb']

/-- Powers of a block-diagonal matrix `(b, i), (b', j) ↦ if b = b' then B b i j else 0` remain
block-diagonal with blocks `(B b)^r`. -/
private theorem pow_blockDiagLeft_apply {β ι : Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι]
    (M : Matrix (β × ι) (β × ι) ℂ) (B : β → Matrix ι ι ℂ)
    (hM : ∀ b b' i j, M (b, i) (b', j) = if b = b' then B b i j else 0) (r : ℕ)
    (b b' : β) (i j : ι) :
    (M ^ r) (b, i) (b', j) = if b = b' then (B b ^ r) i j else 0 := by
  induction r generalizing b b' i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq]
    by_cases hbb' : b = b' <;> simp [hbb']
  | succ r ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hbb' : b = b'
    · subst hbb'
      simp only [ite_true, Matrix.mul_apply]
      rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ih b b i k, hM b b k j]
        simp
      · intro a _ hab
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hM a b k j]
        simp [hab]
      · intro hb
        exact (hb (Finset.mem_univ b)).elim
    · simp only [hbb', ite_false]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ih b a i k, hM a b' k j]
      by_cases hba : b = a
      · subst hba; simp [hbb']
      · simp [hba]

/-- Matrix exponential of `c • H'` is block-diagonal across ancilla basis states `b`,
with block `exp (c • H_b)` (`main.tex:645-648`). -/
theorem exp_smul_augmentedHamiltonian_apply {K m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Fin m → ℝ) (h : Fin m → Matrix ι ι ℂ) (anc : Fin m → Fin K) (c : ℂ)
    (b b' : Fin K → Bool) (i j : ι) :
    NormedSpace.exp (c • augmentedHamiltonian α h anc) (b, i) (b', j) =
      if b = b' then NormedSpace.exp (c • ancillaBlockHamiltonian α h anc b) i j else 0 := by
  have hpow := pow_blockDiagLeft_apply (c • augmentedHamiltonian α h anc)
    (fun a ↦ c • ancillaBlockHamiltonian α h anc a)
    (smul_augmentedHamiltonian_apply α h anc c)
  by_cases hbb' : b = b'
  · subst hbb'
    simp only [ite_true]
    exact Matrix.exp_apply_eq_of_forall_pow_apply_eq _ _ (b, i) (b, j) i j
      (fun r ↦ by simpa using hpow r b b i j)
  · simp only [hbb', ite_false]
    have hsum := Matrix.exp_series_hasSum_exp_apply
      (c • augmentedHamiltonian α h anc) (b, i) (b', j)
    have hzero : (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ •
        ((c • augmentedHamiltonian α h anc) ^ k) (b, i) (b', j))) = fun _ ↦ 0 := by
      ext k
      rw [hpow k b b' i j]
      simp [hbb']
    rw [hzero] at hsum
    exact hsum.unique hasSum_zero

/-- Cat-state initial vector `|ψ(0)⟩_{CI} = (1 / √2) (|0⋯0⟩ + |1⋯1⟩) ⊗ |ψ⟩` (`main.tex:643`). -/
noncomputable def catStateVector {ι : Type*} (K : ℕ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ((Fin K → Bool) × ι) :=
  WithLp.toLp 2 fun p ↦
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((if p.1 = fun _ ↦ false then (1 : ℂ) else 0) +
        (if p.1 = fun _ ↦ true then (1 : ℂ) else 0)) *
      ψ.ofLp p.2

/-- Exact evolution of the cat-state initial input under `U'_c(t) = exp (i t H' / 2)`
(`main.tex:647`): `U'_c(t) |ψ(0)⟩_{CI}` equals
`(1 / √2) (|0⋯0⟩ ⊗ e^{i t H / 2} |ψ⟩ + |1⋯1⟩ ⊗ e^{-i t H / 2} |ψ⟩)`. -/
theorem catState_evolved_eq {K m : ℕ} (hK : 0 < K) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Fin m → ℝ) (h : Fin m → Matrix ι ι ℂ) (anc : Fin m → Fin K)
    (ψ : EuclideanSpace ℂ ι) (t : ℝ) :
    let H := localHamiltonian α h
    let H' := augmentedHamiltonian α h anc
    let Uc := NormedSpace.exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • H')
    (Uc *ᵥ (catStateVector K ψ).ofLp) = fun p ↦
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((if p.1 = fun _ ↦ false then
            (NormedSpace.exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • H) *ᵥ ψ.ofLp) p.2
          else 0) +
          (if p.1 = fun _ ↦ true then
            (NormedSpace.exp ((Complex.I * ((-(t / 2) : ℝ) : ℂ)) • H) *ᵥ ψ.ofLp) p.2
          else 0)) := by
  intro H H' Uc
  have hne : (fun _ : Fin K ↦ false) ≠ (fun _ : Fin K ↦ true) := by
    intro heq
    have h0 := congrFun heq ⟨0, hK⟩
    simp at h0
  ext ⟨b, i⟩
  change ∑ p : (Fin K → Bool) × ι,
    NormedSpace.exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • augmentedHamiltonian α h anc) (b, i) p *
      (catStateVector K ψ).ofLp p = _
  rw [Fintype.sum_prod_type]
  simp_rw [exp_smul_augmentedHamiltonian_apply]
  rw [Finset.sum_eq_single b]
  · simp only [ite_true, catStateVector]
    by_cases hb0 : b = fun _ ↦ false
    · subst hb0
      simp only [ite_true, hne, ite_false, add_zero, ancillaBlockHamiltonian_allFalse]
      change ∑ j : ι,
        NormedSpace.exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • H) i j *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1 * ψ.ofLp j) = _
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · by_cases hb1 : b = fun _ ↦ true
      · subst hb1
        simp only [ite_true, hne.symm, ite_false, zero_add, ancillaBlockHamiltonian_allTrue]
        have hneg :
            (Complex.I * ((t / 2 : ℝ) : ℂ)) • (-H) =
              (Complex.I * ((-(t / 2) : ℝ) : ℂ)) • H := by
          rw [smul_neg, ← neg_smul]
          congr 1
          push_cast
          ring
        change ∑ j : ι,
          NormedSpace.exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • (-H)) i j *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 1 * ψ.ofLp j) = _
        rw [hneg]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · simp [hb0, hb1]
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Ne.symm hb']
  · intro hb
    exact (hb (Finset.mem_univ b)).elim

/-- Ancilla bit-flip permutation corresponding to the CNOT cascade from ancilla `0` to all
ancillas `k ≠ 0` (`fig:local-time-series`, `main.tex:695-696`). -/
def uncomputeCatPerm {K : ℕ} (hK : 0 < K) (b : Fin K → Bool) : Fin K → Bool :=
  fun k ↦ if k = ⟨0, hK⟩ then b k else xor (b k) (b ⟨0, hK⟩)

/-- `uncomputeCatPerm` is an involution. -/
theorem uncomputeCatPerm_involutive {K : ℕ} (hK : 0 < K) :
    Function.Involutive (uncomputeCatPerm hK) := by
  intro b
  ext k
  by_cases hk : k = ⟨0, hK⟩
  · subst hk; simp [uncomputeCatPerm]
  · simp [uncomputeCatPerm, hk]

/-- Unitary permutation matrix of the cat-state uncomputation CNOT cascade on `Fin K → Bool`. -/
def uncomputeCatMatrix {K : ℕ} (hK : 0 < K) :
    Matrix (Fin K → Bool) (Fin K → Bool) ℂ :=
  Matrix.of fun b c ↦ if b = uncomputeCatPerm hK c then 1 else 0

/-- Single-ancilla observable `A` placed on the first ancilla wire `0 : Fin K`. -/
def firstAncillaObs {K : ℕ} (hK : 0 < K) (A : Matrix Bool Bool ℂ) :
    Matrix (Fin K → Bool) (Fin K → Bool) ℂ :=
  Matrix.of fun b c ↦
    if ∀ k : Fin K, k ≠ ⟨0, hK⟩ → b k = c k then A (b ⟨0, hK⟩) (c ⟨0, hK⟩) else 0

/-- Uncomputing the cat state via the CNOT cascade of `fig:local-time-series` (`main.tex:695-696`)
and measuring `X_{1'} - i Y_{1'}` on the first ancilla recovers `g(t) = ⟨ψ | exp (i t H) | ψ⟩`
exactly; measuring `X_{1'} + i Y_{1'}` recovers `g(-t) = ⟨ψ | exp (-i t H) | ψ⟩ = g(t)*`. -/
theorem localControl_after_uncompute_expect {K m : ℕ} (hK : 0 < K)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Fin m → ℝ) (h : Fin m → Matrix ι ι ℂ) (hh : ∀ a, (h a).IsHermitian)
    (anc : Fin m → Fin K) (ψ : EuclideanSpace ℂ ι) (t : ℝ) :
    let H := localHamiltonian α h
    let H' := augmentedHamiltonian α h anc
    let Uc := NormedSpace.exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • H')
    let W : Matrix ((Fin K → Bool) × ι) ((Fin K → Bool) × ι) ℂ :=
      uncomputeCatMatrix hK ⊗ₖ (1 : Matrix ι ι ℂ)
    let φ : EuclideanSpace ℂ ((Fin K → Bool) × ι) :=
      WithLp.toLp 2 (W *ᵥ (Uc *ᵥ (catStateVector K ψ).ofLp))
    let ρt := pureState φ
    (((firstAncillaObs hK (pauliX - Complex.I • pauliY) ⊗ₖ
        (1 : Matrix ι ι ℂ)) * ρt).trace = timeSeries H (pureState ψ) t) ∧
      (((firstAncillaObs hK (pauliX + Complex.I • pauliY) ⊗ₖ
          (1 : Matrix ι ι ℂ)) * ρt).trace = timeSeries H (pureState ψ) (-t)) := by
  intro H H' Uc W φ ρt
  have hH_herm : H.IsHermitian := by
    rw [show H = localHamiltonian α h from rfl, localHamiltonian, Matrix.IsHermitian,
      Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, (hh a).eq]
  let e0 : Fin K → Bool := fun _ ↦ false
  let e1 : Fin K → Bool := fun k ↦ k == ⟨0, hK⟩
  have he0_ne_e1 : e0 ≠ e1 := by
    intro heq
    have h0 := congrFun heq ⟨0, hK⟩
    simp [e0, e1] at h0
  have hperm_false : uncomputeCatPerm hK (fun _ ↦ false) = e0 := by
    ext k; by_cases hk : k = ⟨0, hK⟩ <;> simp [uncomputeCatPerm, e0, hk]
  have hperm_true : uncomputeCatPerm hK (fun _ ↦ true) = e1 := by
    ext k; by_cases hk : k = ⟨0, hK⟩ <;> simp [uncomputeCatPerm, e1, hk]
  have hφ : ∀ b i,
      φ.ofLp (b, i) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((if b = e0 then
              (NormedSpace.exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • H) *ᵥ ψ.ofLp) i
            else 0) +
            (if b = e1 then
              (NormedSpace.exp ((Complex.I * ((-(t / 2) : ℝ) : ℂ)) • H) *ᵥ ψ.ofLp) i
            else 0)) := by
    intro b i
    change (W *ᵥ (Uc *ᵥ (catStateVector K ψ).ofLp)) (b, i) = _
    rw [catState_evolved_eq hK α h anc ψ t, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [W, Matrix.kroneckerMap_apply, uncomputeCatMatrix, Matrix.of_apply, Matrix.one_apply]
    have hbij : ∀ c : Fin K → Bool,
        (b = uncomputeCatPerm hK c) ↔ (c = uncomputeCatPerm hK b) := by
      intro c
      constructor
      · intro hbc; rw [hbc, uncomputeCatPerm_involutive hK]
      · intro hcb; rw [hcb, uncomputeCatPerm_involutive hK]
    simp_rw [hbij]
    rw [Finset.sum_eq_single (uncomputeCatPerm hK b)]
    · rw [Finset.sum_eq_single i]
      · simp only [ite_true, mul_one, one_mul]
        have h0_iff : (uncomputeCatPerm hK b = fun _ ↦ false) ↔ b = e0 := by
          constructor
          · intro h1
            have := congrArg (uncomputeCatPerm hK) h1
            rwa [uncomputeCatPerm_involutive hK, hperm_false] at this
          · intro h1; rw [h1, ← hperm_false, uncomputeCatPerm_involutive hK]
        have h1_iff : (uncomputeCatPerm hK b = fun _ ↦ true) ↔ b = e1 := by
          constructor
          · intro h1
            have := congrArg (uncomputeCatPerm hK) h1
            rwa [uncomputeCatPerm_involutive hK, hperm_true] at this
          · intro h1; rw [h1, ← hperm_true, uncomputeCatPerm_involutive hK]
        simp only [h0_iff, h1_iff]
        rfl
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro c _ hcb
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hcb]
    · intro hb; exact (hb (Finset.mem_univ _)).elim
  have hsqrt :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have htr_obs : ∀ A : Matrix Bool Bool ℂ,
      (((firstAncillaObs hK A ⊗ₖ (1 : Matrix ι ι ℂ)) * ρt).trace) =
        ∑ b : Fin K → Bool, ∑ c : Fin K → Bool,
          firstAncillaObs hK A b c * (∑ i : ι, φ.ofLp (c, i) * star (φ.ofLp (b, i))) := by
    intro A
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ρt, pureState_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hU_half_star : ∀ s : ℝ,
      (NormedSpace.exp ((Complex.I * (s : ℂ)) • H))ᴴ =
        NormedSpace.exp ((Complex.I * ((-s : ℝ) : ℂ)) • H) := by
    intro s
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH_herm.eq, star_mul',
      RCLike.star_def, Complex.conj_ofReal, Complex.conj_I]
    congr 2; push_cast; ring
  have hU_double : ∀ s : ℝ,
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H) *
        NormedSpace.exp ((Complex.I * (s : ℂ)) • H) =
        NormedSpace.exp ((Complex.I * ((2 * s : ℝ) : ℂ)) • H) := by
    intro s
    rw [← sq, ← Matrix.exp_nsmul 2, two_smul, ← add_smul]
    congr 2; push_cast; ring
  have hinner_exp : ∀ s : ℝ,
      ∑ i : ι, (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) *ᵥ ψ.ofLp) i *
          star ((NormedSpace.exp ((Complex.I * ((-s : ℝ) : ℂ)) • H) *ᵥ ψ.ofLp) i) =
        timeSeries H (pureState ψ) (2 * s) := by
    intro s
    set E := NormedSpace.exp ((Complex.I * (s : ℂ)) • H)
    set Em := NormedSpace.exp ((Complex.I * ((-s : ℝ) : ℂ)) • H)
    have hEm_star : Emᴴ = E := by
      simpa [E, Em] using hU_half_star (-s)
    calc
      ∑ i : ι, (E *ᵥ ψ.ofLp) i * star ((Em *ᵥ ψ.ofLp) i)
        = ∑ i : ι,
            (∑ j : ι, E i j * ψ.ofLp j) * (∑ k : ι, star (ψ.ofLp k) * Emᴴ k i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.conjTranspose_apply]
          exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      _ = ∑ j : ι, ∑ k : ι, (ψ.ofLp j * star (ψ.ofLp k)) * (Emᴴ * E) k j := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = (pureState ψ * (E * E)).trace := by
          rw [hEm_star, Matrix.trace]
          simp only [Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
      _ = timeSeries H (pureState ψ) (2 * s) := by
          rw [hU_double s]; rfl
  have hscale : ∀ u v : ι → ℂ,
      2 * ∑ i : ι,
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u i) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (v i)) =
        ∑ i : ι, u i * star (v i) := by
    intro u v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * u i * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (v i)))
        = (2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) *
            (u i * star (v i)) := by ring
      _ = u i * star (v i) := by rw [hsqrt]; simp
  constructor
  · -- Part 1: `X_{1'} - i Y_{1'} = 2 |1⟩⟨0|` gives `g(t)`
    have hXYm : pauliX - Complex.I • pauliY =
        Matrix.of fun b c : Bool ↦ if b = true ∧ c = false then (2 : ℂ) else 0 := by
      ext b c; cases b <;> cases c <;> simp [Matrix.sub_apply, Matrix.smul_apply]
      · norm_num
    rw [htr_obs, hXYm]
    rw [Finset.sum_eq_single e1]
    · rw [Finset.sum_eq_single e0]
      · have hobs : firstAncillaObs hK
            (Matrix.of fun b c : Bool ↦ if b = true ∧ c = false then (2 : ℂ) else 0) e1 e0 =
            2 := by
          simp [firstAncillaObs, e1, e0]
        rw [hobs]
        simp_rw [hφ]
        simp only [ite_true, he0_ne_e1, he0_ne_e1.symm, ite_false, add_zero, zero_add,
          star_mul', RCLike.star_def, Complex.conj_ofReal]
        simp_rw [← Complex.star_def]
        rw [hscale, hinner_exp (t / 2), show 2 * (t / 2) = t by ring]
      · intro c _ hc0
        have hzero : firstAncillaObs hK
            (Matrix.of fun b c : Bool ↦ if b = true ∧ c = false then (2 : ℂ) else 0) e1 c =
            0 := by
          simp only [firstAncillaObs, Matrix.of_apply]
          split_ifs with hrest hbc
          · exfalso
            apply hc0
            ext k
            by_cases hk : k = ⟨0, hK⟩
            · subst hk; simpa [e0] using hbc.2
            · rw [← hrest k hk]; simp [e1, e0, hk]
          · rfl
          · rfl
        rw [hzero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb1
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hb0 : b = e0
      · subst hb0
        have hzero : firstAncillaObs hK
            (Matrix.of fun b c : Bool ↦ if b = true ∧ c = false then (2 : ℂ) else 0) e0 c =
            0 := by
          simp [firstAncillaObs, e0]
        rw [hzero, zero_mul]
      · have hφ0 : ∀ i, φ.ofLp (b, i) = 0 := fun i ↦ by simp [hφ, hb0, hb1]
        simp [hφ0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · -- Part 2: `X_{1'} + i Y_{1'} = 2 |0⟩⟨1|` gives `g(-t)`
    have hXYp : pauliX + Complex.I • pauliY =
        Matrix.of fun b c : Bool ↦ if b = false ∧ c = true then (2 : ℂ) else 0 := by
      ext b c; cases b <;> cases c <;> simp [Matrix.add_apply, Matrix.smul_apply]
      · norm_num
    rw [htr_obs, hXYp]
    rw [Finset.sum_eq_single e0]
    · rw [Finset.sum_eq_single e1]
      · have hobs : firstAncillaObs hK
            (Matrix.of fun b c : Bool ↦ if b = false ∧ c = true then (2 : ℂ) else 0) e0 e1 =
            2 := by
          simp [firstAncillaObs, e1, e0]
        rw [hobs]
        simp_rw [hφ]
        simp only [ite_true, he0_ne_e1, he0_ne_e1.symm, ite_false, add_zero, zero_add,
          star_mul', RCLike.star_def, Complex.conj_ofReal]
        simp_rw [← Complex.star_def]
        rw [hscale]
        simpa [neg_neg, show 2 * -(t / 2) = -t by ring] using hinner_exp (-(t / 2))
      · intro c _ hc1
        have hzero : firstAncillaObs hK
            (Matrix.of fun b c : Bool ↦ if b = false ∧ c = true then (2 : ℂ) else 0) e0 c =
            0 := by
          simp only [firstAncillaObs, Matrix.of_apply]
          split_ifs with hrest hbc
          · exfalso
            apply hc1
            ext k
            by_cases hk : k = ⟨0, hK⟩
            · subst hk; simpa [e1] using hbc.2
            · rw [← hrest k hk]; simp [e1, e0, hk]
          · rfl
          · rfl
        rw [hzero, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb0
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hb1 : b = e1
      · subst hb1
        have hzero : firstAncillaObs hK
            (Matrix.of fun b c : Bool ↦ if b = false ∧ c = true then (2 : ℂ) else 0) e1 c =
            0 := by
          simp [firstAncillaObs, e1]
        rw [hzero, zero_mul]
      · have hφ0 : ∀ i, φ.ofLp (b, i) = 0 := fun i ↦ by simp [hφ, hb0, hb1]
        simp [hφ0]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- For `K ≥ 2` local ancillas, measuring `X_{1'} + i Y_{1'}` directly on the evolved cat state
`ρ(t) = |ψ(t)⟩⟨ψ(t)|` (`main.tex:647, 650`) *without* first applying the cat-state uncomputation
CNOTs depicted in `fig:local-time-series` (`main.tex:695-696`) always yields `0`, because
`X_{1'} + i Y_{1'}` maps `|11⋯1⟩` to `2|01⋯1⟩`, which is orthogonal to `|00⋯0⟩`. -/
theorem counterexample_catState_without_uncompute_expect_zero {K m : ℕ} (hK : 2 ≤ K)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Fin m → ℝ) (h : Fin m → Matrix ι ι ℂ) (anc : Fin m → Fin K)
    (ψ : EuclideanSpace ℂ ι) (t : ℝ) :
    let H' := augmentedHamiltonian α h anc
    let Uc := NormedSpace.exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • H')
    let ψt : EuclideanSpace ℂ ((Fin K → Bool) × ι) :=
      WithLp.toLp 2 (Uc *ᵥ (catStateVector K ψ).ofLp)
    (((firstAncillaObs (by omega : 0 < K) (pauliX + Complex.I • pauliY) ⊗ₖ
        (1 : Matrix ι ι ℂ)) * pureState ψt).trace) = 0 := by
  intro H' Uc ψt
  have hK0 : 0 < K := by omega
  have hXYp : pauliX + Complex.I • pauliY =
      Matrix.of fun b c : Bool ↦ if b = false ∧ c = true then (2 : ℂ) else 0 := by
    ext b c; cases b <;> cases c <;> simp [Matrix.add_apply, Matrix.smul_apply]
    · norm_num
  rw [hXYp, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, pureState_apply]
  refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hψt : ∀ x k, x ≠ (fun _ ↦ false) → x ≠ (fun _ ↦ true) → ψt.ofLp (x, k) = 0 := by
    intro x k hx0 hx1
    change (Uc *ᵥ (catStateVector K ψ).ofLp) (x, k) = 0
    rw [catState_evolved_eq hK0 α h anc ψ t]
    simp [hx0, hx1]
  by_cases hb0 : b = fun _ ↦ false
  · subst hb0
    by_cases hc1 : c = fun _ ↦ true
    · subst hc1
      have hnot : ¬∀ k : Fin K, k ≠ ⟨0, hK0⟩ → (fun _ : Fin K ↦ false) k = true := by
        intro hrest
        have h1 : (⟨1, by omega⟩ : Fin K) ≠ ⟨0, hK0⟩ := by simp [Fin.ext_iff]
        have := hrest ⟨1, by omega⟩ h1
        simp at this
      have hobs0 : firstAncillaObs hK0
          (Matrix.of fun b c : Bool ↦ if b = false ∧ c = true then (2 : ℂ) else 0)
          (fun _ ↦ false) (fun _ ↦ true) = 0 := by
        simp only [firstAncillaObs, Matrix.of_apply]
        exact ite_eq_right_iff.mpr fun hrest ↦ (hnot hrest).elim
      rw [hobs0]
      simp
    · by_cases hc0 : c = fun _ ↦ false
      · subst hc0
        simp [firstAncillaObs]
      · simp [hψt c j hc0 hc1]
  · by_cases hb1 : b = fun _ ↦ true
    · subst hb1
      simp [firstAncillaObs]
    · simp [hψt b i hb0 hb1]

/-- Non-degenerate intended-domain witness for `PhaseKickback`: a 1-qubit Hamiltonian
`H = (1 / 4) • Z`, pure state `|+⟩`, and unit-bounded spectral time series. -/
theorem exists_phaseKickback_witness :
    ∃ (H ρ : Matrix Bool Bool ℂ),
      H.IsHermitian ∧ IsDensityMatrix ρ ∧
      timeSeries H ρ 0 = 1 ∧ ‖timeSeries H ρ 1‖ ≤ 1 := by
  refine ⟨((1 / 4 : ℝ) : ℂ) • pauliZ, plusState, ?_, isDensityMatrix_plusState,
    timeSeries_zero _ isDensityMatrix_plusState, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      pauliZ_isHermitian.eq]
  · exact norm_timeSeries_le_one
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def,
        Complex.conj_ofReal, pauliZ_isHermitian.eq])
      isDensityMatrix_plusState 1

end Papers.arxiv_2110_13584
