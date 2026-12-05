module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raja Selvarajan, Vivek Dixit, Xingshan Cui,
   Travis S. Humble, Sabre Kais, "Prime Factorization Using Quantum Variational Imaginary Time
   Evolution", arXiv:2107.10196, https://arxiv.org/abs/2107.10196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2107_10196.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quantum Imaginary Time Evolution Dynamics and Rotation Derivatives

Formalizes Section 2 of *Prime Factorization Using Quantum Variational Imaginary Time Evolution*
(`arXiv:2107.10196`, `main.tex:68–110`) together with the large-imaginary-time ground-state
convergence property (`main.tex:69, 131–134`).

## Main definitions

- `gibbsState`: thermal Gibbs state `ρ(τ) = exp(-τ H) / Tr[exp(-τ H)]` (`main.tex:69`).
- `qiteUnnorm`, `qiteNormFactor`, `qiteState`: unnormalized and normalized imaginary-time-evolved
  states `|ψ(τ)⟩ = N(τ) exp(-τ H) |ψ₀⟩` (Eq. (1), `main.tex:73–75`).

## Main results

- `inner_toEuclideanCLM_hermitian_symm`, `inner_toEuclideanCLM_hermitian_real`,
  `hasDerivAt_expectation`: Hermiticity symmetry and real-derivative calculus for `expectation`.
- `isDensityMatrix_gibbsState`, `gibbsState_zero`: Gibbs state `ρ(τ) = exp(-τ H) / Tr[exp(-τ H)]`
  is a valid density matrix reducing to the maximally mixed state at `τ = 0` (`main.tex:69`).
- `norm_qiteState`, `qiteState_zero`: unit normalization of `|ψ(τ)⟩ = N(τ) exp(-τ H) |ψ₀⟩`
  (Eq. (1), `main.tex:73–75`).
- `hasDerivAt_qiteState`: Wick-rotated Schrödinger equation
  `d|ψ(τ)⟩/dτ = -(H - E_τ)|ψ(τ)⟩` (Eq. (2), `main.tex:76–79`).
- `hasDerivAt_expectation_qiteState`, `antitone_expectation_qiteState`: monotonicity of energy
  `dE_τ/dτ = -2 ‖(H - E_τ)|ψ(τ)⟩‖² ≤ 0`.
- `tendsto_qiteState_groundProj`, `tendsto_expectation_qiteState_groundEnergy`,
  `tendsto_measureProb_qiteState_diagonal`, `tendsto_qiteState_diagonal_unique`:
  convergence of QITE to the ground-state eigenspace as `τ → +∞` (`main.tex:69, 131–134`).
- `rotX_eq_exp`, `rotY_eq_exp`, `rotZ_eq_exp`, `hasDerivAt_toEuclideanCLM_rotX`,
  `hasDerivAt_toEuclideanCLM_rotY`, `hasDerivAt_toEuclideanCLM_rotZ`: exponential representation
  and `π`-shift derivative of Pauli rotations (`main.tex:103`).
-/

public section

namespace Papers.arxiv_2107_10196

open scoped InnerProductSpace Matrix ComplexOrder
open Cslib.Quantum Filter Topology

private theorem tendsto_finset_sum_local {α E : Type*} {l : Filter α}
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {ι : Type*} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert j t hjt ih =>
    have hj : Tendsto (f j) l (𝓝 (a j)) := h j (Finset.mem_insert_self j t)
    have ht : Tendsto (fun x ↦ ∑ i ∈ t, f i x) l (𝓝 (∑ i ∈ t, a i)) :=
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hjt] using hj.add ht

private theorem exp_pi_apply {ι : Type*} (v : ι → ℂ) (i : ι) :
    NormedSpace.exp v i = Complex.exp (v i) := by
  rw [NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
  have hsumm : Summable (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • v ^ k) := by
    rw [Pi.summable]
    intro j
    have hs : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ : ℝ) • (v j) ^ k) := by
      have h1 := NormedSpace.expSeries_summable (𝕂 := ℝ) (x := v j)
      simpa [NormedSpace.expSeries_apply_eq] using h1
    refine hs.congr fun k ↦ ?_
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    simp [Pi.pow_apply]
  have hmap := hsumm.hasSum.map (Pi.evalAddMonoidHom (fun _ : ι ↦ ℂ) i) (continuous_apply i)
  exact hmap.tsum_eq.symm

section ComplexInnerCalculus

variable {ι : Type*} [Fintype ι]

/-- Real derivative of a complex inner product `t ↦ ⟪f t, g t⟫_ℂ` in `EuclideanSpace ℂ ι`. -/
theorem hasDerivAt_inner_complex {f g : ℝ → EuclideanSpace ℂ ι} {f' g' : EuclideanSpace ℂ ι}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ⟪f s, g s⟫_ℂ) (⟪f', g t⟫_ℂ + ⟪f t, g'⟫_ℂ) t := by
  have hcoord : ∀ x : ι,
      HasDerivAt (fun s ↦ (g s).ofLp x * (starRingEnd ℂ) ((f s).ofLp x))
        ((g').ofLp x * (starRingEnd ℂ) ((f t).ofLp x) +
          (g t).ofLp x * (starRingEnd ℂ) ((f').ofLp x)) t := by
    intro x
    let proj : EuclideanSpace ℂ ι →L[ℝ] ℂ :=
      (EuclideanSpace.proj (𝕜 := ℂ) x).restrictScalars ℝ
    have hf_x : HasDerivAt (fun s ↦ (f s).ofLp x) (f'.ofLp x) t :=
      proj.hasFDerivAt.comp_hasDerivAt t hf
    have hg_x : HasDerivAt (fun s ↦ (g s).ofLp x) (g'.ofLp x) t :=
      proj.hasFDerivAt.comp_hasDerivAt t hg
    have hconj : HasDerivAt (fun s ↦ (starRingEnd ℂ) ((f s).ofLp x))
        ((starRingEnd ℂ) (f'.ofLp x)) t :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf_x
    exact hg_x.mul hconj
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ ↦ hcoord x)
  have hfun : (fun s ↦ ⟪f s, g s⟫_ℂ) =
      fun s ↦ ∑ x : ι, (g s).ofLp x * (starRingEnd ℂ) ((f s).ofLp x) := by
    funext s
    simp [PiLp.inner_apply, RCLike.inner_apply]
  have hval : ⟪f', g t⟫_ℂ + ⟪f t, g'⟫_ℂ =
      ∑ x : ι, ((g').ofLp x * (starRingEnd ℂ) ((f t).ofLp x) +
        (g t).ofLp x * (starRingEnd ℂ) ((f').ofLp x)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Finset.sum_add_distrib, add_comm]
  rw [hfun, hval]
  exact hsum

/-- Real derivative of the squared norm `t ↦ ‖f t‖²` for a curve in `EuclideanSpace ℂ ι`. -/
theorem hasDerivAt_norm_sq_complex {f : ℝ → EuclideanSpace ℂ ι} {f' : EuclideanSpace ℂ ι}
    {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (⟪f t, f'⟫_ℂ).re) t := by
  have h1 : HasDerivAt (fun s ↦ (⟪f s, f s⟫_ℂ).re)
      ((⟪f', f t⟫_ℂ + ⟪f t, f'⟫_ℂ).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_inner_complex hf hf)
  have hfun : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (⟪f s, f s⟫_ℂ).re := by
    funext s
    have hsq : ⟪f s, f s⟫_ℂ = ((‖f s‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [hsq, Complex.ofReal_re]
  have hval : (⟪f', f t⟫_ℂ + ⟪f t, f'⟫_ℂ).re = 2 * (⟪f t, f'⟫_ℂ).re := by
    rw [Complex.add_re, ← inner_conj_symm (f t) f', Complex.conj_re]
    ring
  rw [hfun, ← hval]
  exact h1

end ComplexInnerCalculus

section HermitianCalculusHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetry of a Hermitian matrix inside the complex inner product on `EuclideanSpace ℂ ι`. -/
theorem inner_toEuclideanCLM_hermitian_symm {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (φ ψ : EuclideanSpace ℂ ι) :
    ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H φ, ψ⟫_ℂ =
      ⟪φ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H ψ⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM, hH.eq]

/-- For Hermitian `H`, the quadratic form `⟪ψ, H ψ⟫_ℂ` is purely real and equals
`(expectation H ψ : ℂ)`. -/
theorem inner_toEuclideanCLM_hermitian_real {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) :
    ⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H ψ⟫_ℂ = (expectation H ψ : ℂ) := by
  apply Complex.ext
  · rfl
  · have hconj : (starRingEnd ℂ) ⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H ψ⟫_ℂ =
        ⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H ψ⟫_ℂ := by
      rw [inner_conj_symm, inner_toEuclideanCLM_hermitian_symm hH]
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im, Complex.ofReal_im] at him ⊢
    linarith

/-- Real derivative of the expectation value `t ↦ ⟨f t | H | f t⟩` for Hermitian `H`. -/
theorem hasDerivAt_expectation {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {f : ℝ → EuclideanSpace ℂ ι} {f' : EuclideanSpace ℂ ι} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ expectation H (f s))
      (2 * (⟪f t, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H f'⟫_ℂ).re) t := by
  let Hclm : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H).restrictScalars ℝ
  have hHf : HasDerivAt (fun s ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (f s))
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H f') t :=
    Hclm.hasFDerivAt.comp_hasDerivAt t hf
  have h1 : HasDerivAt (fun s ↦ expectation H (f s))
      ((⟪f', Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (f t)⟫_ℂ +
        ⟪f t, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H f'⟫_ℂ).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_inner_complex hf hHf)
  have hval : (⟪f', Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (f t)⟫_ℂ +
      ⟪f t, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H f'⟫_ℂ).re =
      2 * (⟪f t, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H f'⟫_ℂ).re := by
    rw [Complex.add_re, ← inner_toEuclideanCLM_hermitian_symm hH, ← inner_conj_symm,
      Complex.conj_re]
    ring
  rwa [hval] at h1

/-- Compatibility of `Matrix.toEuclideanCLM` with `NormedSpace.exp`. -/
theorem toEuclideanCLM_exp (A : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) := by
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
  have hsum : Summable (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (e A) ^ k) := by
    have hR : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ : ℝ) • (e A) ^ k) := by
      have h1 := NormedSpace.expSeries_summable (𝕂 := ℝ) (x := e A)
      simpa [NormedSpace.expSeries_apply_eq] using h1
    refine hR.congr fun k ↦ ?_
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    simp
  have hs_mat : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • A ^ k)
      (e.symm (∑' k : ℕ, (k.factorial : ℚ)⁻¹ • (e A) ^ k)) := by
    have h := hsum.hasSum.map e.symm.toAddMonoidHom Matrix.continuous_toEuclideanCLM_symm
    refine h.congr_fun fun k ↦ ?_
    change (k.factorial : ℚ)⁻¹ • A ^ k = e.symm ((k.factorial : ℚ)⁻¹ • (e A) ^ k)
    rw [map_rat_smul, map_pow, StarAlgEquiv.symm_apply_apply]
  dsimp only
  rw [hs_mat.tsum_eq, StarAlgEquiv.apply_symm_apply]

/-- Spectral diagonalization of `exp(t H)` for a Hermitian matrix `H` and real scalar `t`. -/
theorem exp_smul_hermitian_eq_conj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • H) =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦ (Real.exp (t * hH.eigenvalues i) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU_mul' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hU_unit : IsUnit U := isUnit_iff_exists.mpr ⟨star U, hU_mul, hU_mul'⟩
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU_mul
  have hH_eq : (t : ℂ) • H =
      U * Matrix.diagonal (fun i ↦ ((t * hH.eigenvalues i : ℝ) : ℂ)) * U⁻¹ := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    rw [hU_inv]
    calc
      (t : ℂ) • H = (t : ℂ) • (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) := by
        rw [← hspec]
      _ = U * ((t : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * star U := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = U * Matrix.diagonal (fun i ↦ ((t * hH.eigenvalues i : ℝ) : ℂ)) * star U := by
        congr 2
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [Complex.ofReal_mul]
        · simp [hij]
  rw [hH_eq, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, exp_pi_apply, Complex.ofReal_exp]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- For Hermitian `H` and real `t`, `exp(t H)` is Hermitian. -/
theorem exp_smul_hermitian_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((t : ℂ) • H)).IsHermitian := by
  apply Matrix.IsHermitian.exp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq]

/-- For Hermitian `H` and real `t`, `exp(t H)` is positive definite. -/
theorem exp_smul_hermitian_posDef {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((t : ℂ) • H)).PosDef := by
  rw [exp_smul_hermitian_eq_conj hH t]
  have hdiag : (Matrix.diagonal (fun i ↦ (Real.exp (t * hH.eigenvalues i) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact Complex.zero_lt_real.mpr (Real.exp_pos (t * hH.eigenvalues i))
  have hU_mul : (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU_mul' : star (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hU_unit : IsUnit (hH.eigenvectorUnitary : Matrix ι ι ℂ) :=
    isUnit_iff_exists.mpr ⟨star _, hU_mul, hU_mul'⟩
  simpa only [Matrix.star_eq_conjTranspose] using
    hdiag.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hU_unit)

/-- Trace of `exp(t H)` as the sum of exponentials of eigenvalues. -/
theorem trace_exp_smul_hermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((t : ℂ) • H)).trace =
      ∑ i : ι, (Real.exp (t * hH.eigenvalues i) : ℂ) := by
  rw [exp_smul_hermitian_eq_conj hH t, Matrix.trace_mul_cycle]
  have hU_mul' : star (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  rw [hU_mul', Matrix.one_mul, Matrix.trace_diagonal]

/-- Multiplication law `exp(s H) * exp(t H) = exp((s + t) H)` for real scalars `s, t`. -/
theorem exp_smul_mul_exp_smul (H : Matrix ι ι ℂ) (s t : ℝ) :
    NormedSpace.exp ((s : ℂ) • H) * NormedSpace.exp ((t : ℂ) • H) =
      NormedSpace.exp (((s + t : ℝ) : ℂ) • H) := by
  have hcomm : Commute ((s : ℂ) • H) ((t : ℂ) • H) :=
    ((Commute.refl H).smul_left (s : ℂ)).smul_right (t : ℂ)
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, Complex.ofReal_add]

end HermitianCalculusHelpers

section GibbsAndQiteDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Thermal Gibbs state `ρ(τ) = exp(-τ H) / Tr[exp(-τ H)]` at inverse temperature `τ`
(Section 2, `main.tex:69`). -/
@[expose] noncomputable def gibbsState (H : Matrix ι ι ℂ) (τ : ℝ) : Matrix ι ι ℂ :=
  ((NormedSpace.exp ((-τ : ℂ) • H)).trace)⁻¹ • NormedSpace.exp ((-τ : ℂ) • H)

/-- Unnormalized imaginary-time-evolved state `exp(-τ H) |ψ₀⟩` (Section 2, `main.tex:73`). -/
@[expose] noncomputable def qiteUnnorm (H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (τ : ℝ) :
    EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-τ : ℂ) • H)) ψ₀

/-- Normalization factor `N(τ) = 1 / √⟨ψ₀ | exp(-2τ H) | ψ₀⟩` (Section 2, Eq. (1),
`main.tex:75`). -/
@[expose] noncomputable def qiteNormFactor (H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι)
    (τ : ℝ) : ℝ :=
  (Real.sqrt
    (⟪ψ₀, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
      (NormedSpace.exp (((-2 * τ : ℝ) : ℂ) • H)) ψ₀⟫_ℂ).re)⁻¹

/-- Normalized quantum imaginary time evolution state `|ψ(τ)⟩ = N(τ) exp(-τ H) |ψ₀⟩`
(Section 2, Eq. (1), `main.tex:73`). -/
@[expose] noncomputable def qiteState (H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (τ : ℝ) :
    EuclideanSpace ℂ ι :=
  (qiteNormFactor H ψ₀ τ : ℂ) • qiteUnnorm H ψ₀ τ

/-- The thermal Gibbs state `ρ(τ) = exp(-τ H) / Tr[exp(-τ H)]` is a valid density matrix for
every Hermitian Hamiltonian `H` on a nonempty finite Hilbert space (Section 2, `main.tex:69`). -/
theorem isDensityMatrix_gibbsState [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (τ : ℝ) :
    IsDensityMatrix (gibbsState H τ) := by
  have htr_real : (NormedSpace.exp ((-τ : ℂ) • H)).trace =
      ((∑ i : ι, Real.exp (-τ * hH.eigenvalues i) : ℝ) : ℂ) := by
    simpa [Complex.ofReal_sum] using trace_exp_smul_hermitian hH (-τ)
  have hsum_pos : 0 < ∑ i : ι, Real.exp (-τ * hH.eigenvalues i) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have htr_ne : (NormedSpace.exp ((-τ : ℂ) • H)).trace ≠ 0 := by
    rw [htr_real]
    exact_mod_cast hsum_pos.ne'
  refine ⟨?_, ?_⟩
  · have hpos : (NormedSpace.exp ((-τ : ℂ) • H)).PosDef := by
      simpa using exp_smul_hermitian_posDef hH (-τ)
    let c : ℝ := (∑ i : ι, Real.exp (-τ * hH.eigenvalues i))⁻¹
    have hc : 0 ≤ c := inv_nonneg.mpr hsum_pos.le
    have hsmul_eq : (c : ℂ) • NormedSpace.exp ((-τ : ℂ) • H) =
        c • NormedSpace.exp ((-τ : ℂ) • H) := by
      ext i j; simp [Complex.real_smul]
    rw [gibbsState, htr_real, ← Complex.ofReal_inv]
    change ((c : ℂ) • NormedSpace.exp ((-τ : ℂ) • H)).PosSemidef
    rw [hsmul_eq]
    exact hpos.posSemidef.smul hc
  · rw [gibbsState, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]

/-- At `τ = 0`, the Gibbs state reduces to the maximally mixed state `(|ι|⁻¹) I`
(Section 2, `main.tex:69`). -/
theorem gibbsState_zero (H : Matrix ι ι ℂ) :
    gibbsState H 0 = ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) := by
  simp [gibbsState, NormedSpace.exp_zero, Matrix.trace_one]

/-- Squared norm of the unnormalized QITE state equals `Re⟨ψ₀ | exp(-2τ H) | ψ₀⟩`
(Section 2, Eq. (1), `main.tex:75`). -/
theorem norm_sq_qiteUnnorm {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ ι) (τ : ℝ) :
    ‖qiteUnnorm H ψ₀ τ‖ ^ 2 =
      (⟪ψ₀, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (NormedSpace.exp (((-2 * τ : ℝ) : ℂ) • H)) ψ₀⟫_ℂ).re := by
  have hHexp : (NormedSpace.exp ((-τ : ℂ) • H)).IsHermitian := by
    simpa using exp_smul_hermitian_isHermitian hH (-τ)
  have hmul : NormedSpace.exp ((-τ : ℂ) • H) * NormedSpace.exp ((-τ : ℂ) • H) =
      NormedSpace.exp (((-2 * τ : ℝ) : ℂ) • H) := by
    have h := exp_smul_mul_exp_smul H (-τ) (-τ)
    have h2 : -τ + -τ = -2 * τ := by ring
    simpa [h2] using h
  have hinner : ⟪qiteUnnorm H ψ₀ τ, qiteUnnorm H ψ₀ τ⟫_ℂ =
      ⟪ψ₀, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (NormedSpace.exp (((-2 * τ : ℝ) : ℂ) • H)) ψ₀⟫_ℂ := by
    calc
      ⟪qiteUnnorm H ψ₀ τ, qiteUnnorm H ψ₀ τ⟫_ℂ
          = ⟪ψ₀, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
              (NormedSpace.exp ((-τ : ℂ) • H)) (qiteUnnorm H ψ₀ τ)⟫_ℂ :=
            inner_toEuclideanCLM_hermitian_symm hHexp _ _
      _ = ⟪ψ₀, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (NormedSpace.exp ((-τ : ℂ) • H) * NormedSpace.exp ((-τ : ℂ) • H)) ψ₀⟫_ℂ := by
            simp [qiteUnnorm, map_mul]
      _ = ⟪ψ₀, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (NormedSpace.exp (((-2 * τ : ℝ) : ℂ) • H)) ψ₀⟫_ℂ := by
            rw [hmul]
  have hsq : ⟪qiteUnnorm H ψ₀ τ, qiteUnnorm H ψ₀ τ⟫_ℂ = ((‖qiteUnnorm H ψ₀ τ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [← hinner, hsq, Complex.ofReal_re]

/-- The unnormalized QITE state `exp(-τ H) |ψ₀⟩` never vanishes when `|ψ₀⟩ ≠ 0`. -/
theorem qiteUnnorm_ne_zero (H : Matrix ι ι ℂ) {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ψ₀ ≠ 0) (τ : ℝ) :
    qiteUnnorm H ψ₀ τ ≠ 0 := by
  intro h0
  have hinv := congrArg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((τ : ℂ) • H))) h0
  rw [map_zero] at hinv
  change (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((τ : ℂ) • H)) *
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-τ : ℂ) • H))) ψ₀ = 0 at hinv
  rw [← map_mul, ← Complex.ofReal_neg, exp_smul_mul_exp_smul, add_neg_cancel, Complex.ofReal_zero,
    zero_smul, NormedSpace.exp_zero, map_one] at hinv
  exact hψ₀ hinv

/-- The normalization factor `N(τ)` equals `‖exp(-τ H) |ψ₀⟩‖⁻¹` (Section 2, Eq. (1),
`main.tex:75`). -/
theorem qiteNormFactor_eq_inv_norm {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ ι) (τ : ℝ) :
    qiteNormFactor H ψ₀ τ = ‖qiteUnnorm H ψ₀ τ‖⁻¹ := by
  rw [qiteNormFactor, ← norm_sq_qiteUnnorm hH ψ₀ τ, Real.sqrt_sq (norm_nonneg _)]

/-- Normalized QITE state written explicitly in terms of the inverse norm of `qiteUnnorm`. -/
theorem qiteState_eq_inv_norm_smul {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ ι) (τ : ℝ) :
    qiteState H ψ₀ τ = ((‖qiteUnnorm H ψ₀ τ‖⁻¹ : ℝ) : ℂ) • qiteUnnorm H ψ₀ τ := by
  rw [qiteState, qiteNormFactor_eq_inv_norm hH]

/-- The QITE state `|ψ(τ)⟩` has unit norm for every real `τ` when `H` is Hermitian and `ψ₀ ≠ 0`
(Section 2, Eq. (1), `main.tex:73–75`). -/
theorem norm_qiteState {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ψ₀ ≠ 0) (τ : ℝ) :
    ‖qiteState H ψ₀ τ‖ = 1 := by
  have hne : ‖qiteUnnorm H ψ₀ τ‖ ≠ 0 := norm_ne_zero_iff.mpr (qiteUnnorm_ne_zero H hψ₀ τ)
  rw [qiteState, qiteNormFactor_eq_inv_norm hH, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hne]

/-- At `τ = 0`, the QITE state coincides with a normalized initial state `ψ₀`. -/
theorem qiteState_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    qiteState H ψ₀ 0 = ψ₀ := by
  rw [qiteState, qiteNormFactor_eq_inv_norm hH]
  simp [qiteUnnorm, NormedSpace.exp_zero, hψ₀]

/-- Derivative of the unnormalized QITE state: `d/dτ (exp(-τ H) |ψ₀⟩) = -H exp(-τ H) |ψ₀⟩`. -/
theorem hasDerivAt_qiteUnnorm (H : Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) (τ : ℝ) :
    HasDerivAt (qiteUnnorm H ψ₀)
      (-(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (qiteUnnorm H ψ₀ τ))) τ := by
  let Hclm : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-Hclm)))
      ((-Hclm) * NormedSpace.exp (τ • (-Hclm))) τ :=
    hasDerivAt_exp_smul_const' (-Hclm) τ
  let evalΨ : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℝ] EuclideanSpace ℂ ι :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) ψ₀).restrictScalars ℝ
  have hcomp : HasDerivAt (fun s : ℝ ↦ evalΨ (NormedSpace.exp (s • (-Hclm))))
      (evalΨ ((-Hclm) * NormedSpace.exp (τ • (-Hclm)))) τ :=
    evalΨ.hasFDerivAt.comp_hasDerivAt τ hexp
  have hfun : (fun s : ℝ ↦ evalΨ (NormedSpace.exp (s • (-Hclm)))) = qiteUnnorm H ψ₀ := by
    funext s
    change NormedSpace.exp (s • (-Hclm)) ψ₀ =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-s : ℂ) • H)) ψ₀
    rw [toEuclideanCLM_exp]
    congr 2
    rw [smul_neg, neg_smul, map_neg, map_smul]
    rfl
  have hval : evalΨ ((-Hclm) * NormedSpace.exp (τ • (-Hclm))) =
      -(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (qiteUnnorm H ψ₀ τ)) := by
    have hτ : NormedSpace.exp (τ • (-Hclm)) ψ₀ = qiteUnnorm H ψ₀ τ := congrFun hfun τ
    change -(Hclm (NormedSpace.exp (τ • (-Hclm)) ψ₀)) = _
    rw [hτ]
  rwa [hfun, hval] at hcomp

/-- Derivative of the normalization factor: `dN(τ)/dτ = N(τ) E_τ`. -/
theorem hasDerivAt_qiteNormFactor {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ψ₀ ≠ 0) (τ : ℝ) :
    HasDerivAt (qiteNormFactor H ψ₀)
      (qiteNormFactor H ψ₀ τ * expectation H (qiteState H ψ₀ τ)) τ := by
  have hu := hasDerivAt_qiteUnnorm H ψ₀ τ
  have hnorm_sq : HasDerivAt (fun s ↦ ‖qiteUnnorm H ψ₀ s‖ ^ 2)
      (-2 * expectation H (qiteUnnorm H ψ₀ τ)) τ := by
    have h1 := hasDerivAt_norm_sq_complex hu
    have hval : 2 * (⟪qiteUnnorm H ψ₀ τ,
        -(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (qiteUnnorm H ψ₀ τ))⟫_ℂ).re =
        -2 * expectation H (qiteUnnorm H ψ₀ τ) := by
      rw [inner_neg_right, inner_toEuclideanCLM_hermitian_real hH, Complex.neg_re,
        Complex.ofReal_re]
      ring
    rwa [hval] at h1
  have hpos : 0 < ‖qiteUnnorm H ψ₀ τ‖ := norm_pos_iff.mpr (qiteUnnorm_ne_zero H hψ₀ τ)
  have hsq_ne : ‖qiteUnnorm H ψ₀ τ‖ ^ 2 ≠ 0 := (pow_pos hpos 2).ne'
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (‖qiteUnnorm H ψ₀ s‖ ^ 2))
      ((-2 * expectation H (qiteUnnorm H ψ₀ τ)) / (2 * Real.sqrt (‖qiteUnnorm H ψ₀ τ‖ ^ 2))) τ :=
    hnorm_sq.sqrt hsq_ne
  have hsqrt_ne : Real.sqrt (‖qiteUnnorm H ψ₀ τ‖ ^ 2) ≠ 0 := by
    rw [Real.sqrt_sq hpos.le]; exact hpos.ne'
  have hinv := hsqrt.inv hsqrt_ne
  have hfun : (fun s ↦ (Real.sqrt (‖qiteUnnorm H ψ₀ s‖ ^ 2))⁻¹) = qiteNormFactor H ψ₀ := by
    funext s
    rw [qiteNormFactor_eq_inv_norm hH, Real.sqrt_sq (norm_nonneg _)]
  have hExp_scale : expectation H (qiteState H ψ₀ τ) =
      (qiteNormFactor H ψ₀ τ) ^ 2 * expectation H (qiteUnnorm H ψ₀ τ) := by
    rw [qiteState, expectation_smul_real]
  have hval : -((-2 * expectation H (qiteUnnorm H ψ₀ τ)) /
      (2 * Real.sqrt (‖qiteUnnorm H ψ₀ τ‖ ^ 2))) /
      Real.sqrt (‖qiteUnnorm H ψ₀ τ‖ ^ 2) ^ 2 =
      qiteNormFactor H ψ₀ τ * expectation H (qiteState H ψ₀ τ) := by
    rw [Real.sqrt_sq hpos.le, hExp_scale, qiteNormFactor_eq_inv_norm hH]
    field_simp [hpos.ne']
  rw [hval] at hinv
  exact hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s ↦ congrFun hfun.symm s))

/-- **Wick-rotated Schrödinger equation** (Section 2, Eq. (2) `\eqref{eq:evol}`, `main.tex:76–79`):
for every Hermitian Hamiltonian `H` and nonzero initial state `|ψ₀⟩`, the normalized QITE state
`|ψ(τ)⟩ = N(τ) exp(-τ H) |ψ₀⟩` satisfies `d|ψ(τ)⟩/dτ = -(H - E_τ)|ψ(τ)⟩` where
`E_τ = ⟨ψ(τ) | H | ψ(τ)⟩`. -/
theorem hasDerivAt_qiteState {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ψ₀ ≠ 0) (τ : ℝ) :
    HasDerivAt (qiteState H ψ₀)
      (-(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (qiteState H ψ₀ τ) -
        (expectation H (qiteState H ψ₀ τ) : ℂ) • qiteState H ψ₀ τ)) τ := by
  have hN := hasDerivAt_qiteNormFactor hH hψ₀ τ
  have hu := hasDerivAt_qiteUnnorm H ψ₀ τ
  have hprod : HasDerivAt (fun s : ℝ ↦ qiteNormFactor H ψ₀ s • qiteUnnorm H ψ₀ s)
      (qiteNormFactor H ψ₀ τ •
          (-(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (qiteUnnorm H ψ₀ τ))) +
        (qiteNormFactor H ψ₀ τ * expectation H (qiteState H ψ₀ τ)) • qiteUnnorm H ψ₀ τ) τ :=
    hN.fun_smul hu
  have hfun : (fun s : ℝ ↦ qiteNormFactor H ψ₀ s • qiteUnnorm H ψ₀ s) = qiteState H ψ₀ := by
    funext s; rfl
  have hval :
      qiteNormFactor H ψ₀ τ •
          (-(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (qiteUnnorm H ψ₀ τ))) +
        (qiteNormFactor H ψ₀ τ * expectation H (qiteState H ψ₀ τ)) • qiteUnnorm H ψ₀ τ =
      -(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (qiteState H ψ₀ τ) -
        (expectation H (qiteState H ψ₀ τ) : ℂ) • qiteState H ψ₀ τ) := by
    change (qiteNormFactor H ψ₀ τ : ℂ) •
        (-(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (qiteUnnorm H ψ₀ τ))) +
      ((qiteNormFactor H ψ₀ τ * expectation H (qiteState H ψ₀ τ) : ℝ) : ℂ) •
        qiteUnnorm H ψ₀ τ = _
    simp only [qiteState, map_smul, Complex.ofReal_mul, smul_neg, smul_smul]
    rw [mul_comm (qiteNormFactor H ψ₀ τ : ℂ) (expectation H _ : ℂ)]
    abel
  rwa [hfun, hval] at hprod

/-- Exact energy dissipation rate under QITE:
`dE_τ/dτ = -2 ‖(H - E_τ)|ψ(τ)⟩‖² ≤ 0`. -/
theorem hasDerivAt_expectation_qiteState {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ψ₀ ≠ 0) (τ : ℝ) :
    HasDerivAt (fun s ↦ expectation H (qiteState H ψ₀ s))
      (-2 * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (qiteState H ψ₀ τ) -
        (expectation H (qiteState H ψ₀ τ) : ℂ) • qiteState H ψ₀ τ‖ ^ 2) τ := by
  have hψ := hasDerivAt_qiteState hH hψ₀ τ
  have hE := hasDerivAt_expectation hH hψ
  set ψ := qiteState H ψ₀ τ
  set E := expectation H ψ
  set Hψ := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H ψ
  have hnorm1 : ‖ψ‖ = 1 := norm_qiteState hH hψ₀ τ
  have hinner_ψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm1]; simp
  have hinner_Hψ : ⟪ψ, Hψ⟫_ℂ = (E : ℂ) := inner_toEuclideanCLM_hermitian_real hH ψ
  have hinner_Hψ_left : ⟪Hψ, ψ⟫_ℂ = (E : ℂ) := by
    rw [← inner_conj_symm, hinner_Hψ, Complex.conj_ofReal]
  have hvar : ‖Hψ - (E : ℂ) • ψ‖ ^ 2 = (⟪Hψ, Hψ⟫_ℂ).re - E ^ 2 := by
    have h1 : (⟪Hψ - (E : ℂ) • ψ, Hψ - (E : ℂ) • ψ⟫_ℂ).re = ‖Hψ - (E : ℂ) • ψ‖ ^ 2 := by
      have hsq : ⟪Hψ - (E : ℂ) • ψ, Hψ - (E : ℂ) • ψ⟫_ℂ =
          ((‖Hψ - (E : ℂ) • ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      rw [hsq, Complex.ofReal_re]
    rw [← h1, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hinner_Hψ, hinner_Hψ_left, hinner_ψ]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_one]
    ring
  have hderiv_val :
      2 * (⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (-(Hψ - (E : ℂ) • ψ))⟫_ℂ).re =
      -2 * ‖Hψ - (E : ℂ) • ψ‖ ^ 2 := by
    rw [hvar, map_neg, inner_neg_right, map_sub, map_smul, inner_sub_right, inner_smul_right,
      ← inner_toEuclideanCLM_hermitian_symm hH ψ Hψ, hinner_Hψ]
    simp only [Complex.neg_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rwa [hderiv_val] at hE

/-- Energy expectation `E_τ = ⟨ψ(τ) | H | ψ(τ)⟩` is monotonically non-increasing in imaginary
time `τ`. -/
theorem antitone_expectation_qiteState {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ψ₀ ≠ 0) :
    Antitone (fun τ ↦ expectation H (qiteState H ψ₀ τ)) := by
  apply antitone_of_deriv_nonpos
  · intro τ
    exact (hasDerivAt_expectation_qiteState hH hψ₀ τ).differentiableAt
  · intro τ
    rw [(hasDerivAt_expectation_qiteState hH hψ₀ τ).deriv]
    nlinarith [sq_nonneg ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (qiteState H ψ₀ τ) -
      (expectation H (qiteState H ψ₀ τ) : ℂ) • qiteState H ψ₀ τ‖]

end GibbsAndQiteDynamics

section GroundStateConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Minimum eigenvalue (ground-state energy) of a Hermitian matrix `H` on a nonempty finite
index type `ι`. -/
@[expose] noncomputable def groundEnergy [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

/-- Orthogonal projection of `ψ` onto the ground-state eigenspace of `H`. -/
@[expose] noncomputable def groundProj [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ hH.eigenvalues i = groundEnergy hH),
    ⟪hH.eigenvectorBasis i, ψ⟫_ℂ • hH.eigenvectorBasis i

/-- Spectral expansion of `qiteUnnorm H ψ₀ τ` in the orthonormal eigenbasis of `H`. -/
theorem qiteUnnorm_spectral_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ₀ : EuclideanSpace ℂ ι) (τ : ℝ) :
    qiteUnnorm H ψ₀ τ =
      ∑ i : ι, ((Real.exp (-τ * hH.eigenvalues i) : ℝ) : ℂ) •
        (⟪hH.eigenvectorBasis i, ψ₀⟫_ℂ • hH.eigenvectorBasis i) := by
  have hexp_eig : ∀ i : ι,
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-τ : ℂ) • H))
        (hH.eigenvectorBasis i) =
      ((Real.exp (-τ * hH.eigenvalues i) : ℝ) : ℂ) • hH.eigenvectorBasis i := by
    intro i
    have hspec : NormedSpace.exp ((-τ : ℂ) • H) =
        (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (fun j ↦ (Real.exp (-τ * hH.eigenvalues j) : ℂ)) *
          star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
      simpa using exp_smul_hermitian_eq_conj hH (-τ)
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM, hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hstar : star (hH.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ (hH.eigenvectorBasis i).ofLp =
        Pi.single i 1 := hH.star_eigenvectorUnitary_mulVec i
    have hU : (hH.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ Pi.single i 1 =
        (hH.eigenvectorBasis i).ofLp := hH.eigenvectorUnitary_mulVec i
    have hsing : Pi.single i ((Real.exp (-τ * hH.eigenvalues i) : ℝ) : ℂ) =
        ((Real.exp (-τ * hH.eigenvalues i) : ℝ) : ℂ) • Pi.single i (1 : ℂ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hstar, Matrix.diagonal_mulVec_single, mul_one, hsing, Matrix.mulVec_smul, hU]
    rfl
  conv_lhs =>
    rw [qiteUnnorm, ← hH.eigenvectorBasis.sum_repr' ψ₀]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hexp_eig i, smul_comm]

/-- Rescaled unnormalized QITE state converges to the ground-state projection as `τ → +∞`. -/
theorem tendsto_exp_smul_qiteUnnorm_groundProj [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (ψ₀ : EuclideanSpace ℂ ι) :
    Tendsto (fun τ : ℝ ↦ ((Real.exp (τ * groundEnergy hH) : ℝ) : ℂ) • qiteUnnorm H ψ₀ τ)
      atTop (𝓝 (groundProj hH ψ₀)) := by
  have hfun : ∀ τ : ℝ,
      ((Real.exp (τ * groundEnergy hH) : ℝ) : ℂ) • qiteUnnorm H ψ₀ τ =
      ∑ i : ι, ((Real.exp (-τ * (hH.eigenvalues i - groundEnergy hH)) : ℝ) : ℂ) •
        (⟪hH.eigenvectorBasis i, ψ₀⟫_ℂ • hH.eigenvectorBasis i) := by
    intro τ
    rw [qiteUnnorm_spectral_eq hH ψ₀ τ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    have harg : τ * groundEnergy hH + -τ * hH.eigenvalues i =
        -τ * (hH.eigenvalues i - groundEnergy hH) := by ring
    rw [harg]
  have hlim_term : ∀ i : ι,
      Tendsto (fun τ : ℝ ↦ ((Real.exp (-τ * (hH.eigenvalues i - groundEnergy hH)) : ℝ) : ℂ) •
          (⟪hH.eigenvectorBasis i, ψ₀⟫_ℂ • hH.eigenvectorBasis i))
        atTop
        (𝓝 (if hH.eigenvalues i = groundEnergy hH
            then ⟪hH.eigenvectorBasis i, ψ₀⟫_ℂ • hH.eigenvectorBasis i else 0)) := by
    intro i
    have hle : groundEnergy hH ≤ hH.eigenvalues i :=
      Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)
    by_cases heq : hH.eigenvalues i = groundEnergy hH
    · simp only [heq, sub_self, mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul, ↓reduceIte]
      exact tendsto_const_nhds
    · have hgap : 0 < hH.eigenvalues i - groundEnergy hH :=
        sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm heq))
      simp only [heq, ↓reduceIte]
      have hexp0 : Tendsto (fun τ : ℝ ↦ Real.exp (-τ * (hH.eigenvalues i - groundEnergy hH)))
          atTop (𝓝 0) := by
        have hlin : Tendsto (fun τ : ℝ ↦ -τ * (hH.eigenvalues i - groundEnergy hH))
            atTop atBot := by
          have : (fun τ : ℝ ↦ -τ * (hH.eigenvalues i - groundEnergy hH)) =
              fun τ ↦ -(τ * (hH.eigenvalues i - groundEnergy hH)) := by funext τ; ring
          rw [this]
          exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hgap)
        exact Real.tendsto_exp_atBot.comp hlin
      have hC : Tendsto
          (fun τ : ℝ ↦ ((Real.exp (-τ * (hH.eigenvalues i - groundEnergy hH)) : ℝ) : ℂ))
          atTop (𝓝 (0 : ℂ)) := by
        have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
        rw [← h0]
        exact (Complex.continuous_ofReal.continuousAt.tendsto).comp hexp0
      simpa only [zero_smul] using
        hC.smul_const (⟪hH.eigenvectorBasis i, ψ₀⟫_ℂ • hH.eigenvectorBasis i)
  have hsum := tendsto_finset_sum_local Finset.univ (fun i _ ↦ hlim_term i)
  have htarget : (∑ i : ι, if hH.eigenvalues i = groundEnergy hH
      then ⟪hH.eigenvectorBasis i, ψ₀⟫_ℂ • hH.eigenvectorBasis i else 0) = groundProj hH ψ₀ := by
    rw [groundProj, Finset.sum_filter]
  rw [htarget] at hsum
  exact hsum.congr (fun τ ↦ (hfun τ).symm)

/-- **Large-imaginary-time ground-state convergence** (Sections 2 & 3, `main.tex:69, 131–134`):
if the initial state `ψ₀` has nonzero overlap with the ground-state eigenspace of Hermitian `H`,
then `qiteState H ψ₀ τ` converges as `τ → +∞` to the normalized ground-state projection. -/
theorem tendsto_qiteState_groundProj [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ ι} (hproj : groundProj hH ψ₀ ≠ 0) :
    Tendsto (qiteState H ψ₀) atTop
      (𝓝 (((‖groundProj hH ψ₀‖⁻¹ : ℝ) : ℂ) • groundProj hH ψ₀)) := by
  let g : ℝ → EuclideanSpace ℂ ι :=
    fun τ ↦ ((Real.exp (τ * groundEnergy hH) : ℝ) : ℂ) • qiteUnnorm H ψ₀ τ
  have hg : Tendsto g atTop (𝓝 (groundProj hH ψ₀)) :=
    tendsto_exp_smul_qiteUnnorm_groundProj hH ψ₀
  have hnorm : Tendsto (fun τ ↦ ‖g τ‖) atTop (𝓝 ‖groundProj hH ψ₀‖) := hg.norm
  have hinv : Tendsto (fun τ ↦ ((‖g τ‖⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((‖groundProj hH ψ₀‖⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hnorm.inv₀ (norm_ne_zero_iff.mpr hproj))
  have hsmul := hinv.smul hg
  refine hsmul.congr fun τ ↦ ?_
  have hepos : 0 < Real.exp (τ * groundEnergy hH) := Real.exp_pos _
  have hgnorm : ‖g τ‖ = Real.exp (τ * groundEnergy hH) * ‖qiteUnnorm H ψ₀ τ‖ := by
    simp only [g, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hepos]
  rw [qiteState, qiteNormFactor_eq_inv_norm hH, hgnorm, mul_inv]
  simp only [g, smul_smul, ← Complex.ofReal_mul]
  congr 2
  have hene : Real.exp (τ * groundEnergy hH) ≠ 0 := hepos.ne'
  field_simp [hene]

/-- The energy expectation `E_τ` converges to the ground-state energy `E₀` as `τ → +∞`. -/
theorem tendsto_expectation_qiteState_groundEnergy [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {ψ₀ : EuclideanSpace ℂ ι} (hproj : groundProj hH ψ₀ ≠ 0) :
    Tendsto (fun τ ↦ expectation H (qiteState H ψ₀ τ)) atTop (𝓝 (groundEnergy hH)) := by
  have hlim := tendsto_qiteState_groundProj hH hproj
  have hcont : Continuous (fun ψ : EuclideanSpace ℂ ι ↦ expectation H ψ) := by
    refine Complex.continuous_re.comp ?_
    exact Continuous.inner continuous_id (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H).continuous
  have h1 := hcont.continuousAt.tendsto.comp hlim
  have hHp : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (groundProj hH ψ₀) =
      (groundEnergy hH : ℂ) • groundProj hH ψ₀ := by
    rw [groundProj, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hei : hH.eigenvalues i = groundEnergy hH := (Finset.mem_filter.mp hi).2
    rw [map_smul]
    have hmul : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H (hH.eigenvectorBasis i) =
        (groundEnergy hH : ℂ) • hH.eigenvectorBasis i := by
      apply WithLp.ofLp_injective 2
      rw [Matrix.ofLp_toEuclideanCLM, hH.mulVec_eigenvectorBasis i, hei]
      rfl
    rw [hmul, smul_comm]
  have hval : expectation H (((‖groundProj hH ψ₀‖⁻¹ : ℝ) : ℂ) • groundProj hH ψ₀) =
      groundEnergy hH := by
    have hne : ‖groundProj hH ψ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hproj
    rw [expectation_smul_real, expectation_of_eigenvector hHp]
    field_simp [hne]
  simpa only [Function.comp_def, hval] using h1

/-- Entrywise formula for `qiteUnnorm` under a real diagonal Hamiltonian `H = diag(f)`. -/
theorem qiteUnnorm_diagonal_apply (f : ι → ℝ) (ψ₀ : EuclideanSpace ℂ ι) (τ : ℝ) (x : ι) :
    (qiteUnnorm (Matrix.diagonal fun y ↦ (f y : ℂ)) ψ₀ τ).ofLp x =
      (Real.exp (-τ * f x) : ℂ) * ψ₀.ofLp x := by
  have hsmul : (-τ : ℂ) • Matrix.diagonal (fun y ↦ (f y : ℂ)) =
      Matrix.diagonal (fun y ↦ ((-τ * f y : ℝ) : ℂ)) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Complex.ofReal_mul]
    · simp [hab]
  rw [qiteUnnorm, hsmul, Matrix.exp_diagonal, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal,
    exp_pi_apply, Complex.ofReal_exp]

/-- For a real diagonal Hamiltonian `H = diag(f)`, the probability of measuring a ground state
converges to `1` as `τ → +∞` whenever `ψ₀` has nonzero amplitude on the ground-state set `S`
(Section 3, Eq. (10), `main.tex:131–134`). -/
theorem tendsto_measureProb_qiteState_diagonal [Nonempty ι] (f : ι → ℝ)
    (ψ₀ : EuclideanSpace ℂ ι)
    (hsupp : ∃ x : ι, f x = Finset.univ.inf' Finset.univ_nonempty f ∧ ψ₀.ofLp x ≠ 0) :
    Tendsto
      (fun τ ↦ measureProb (qiteState (Matrix.diagonal fun y ↦ (f y : ℂ)) ψ₀ τ)
        (Finset.univ.filter fun y ↦ f y = Finset.univ.inf' Finset.univ_nonempty f))
      atTop (𝓝 1) := by
  let H : Matrix ι ι ℂ := Matrix.diagonal fun y ↦ (f y : ℂ)
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian]
    change (Matrix.diagonal fun y ↦ (f y : ℂ))ᴴ = Matrix.diagonal fun y ↦ (f y : ℂ)
    rw [Matrix.diagonal_conjTranspose]
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  let E₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty f
  let S : Finset ι := Finset.univ.filter fun y ↦ f y = E₀
  let a : ℝ := ∑ x ∈ S, ‖ψ₀.ofLp x‖ ^ 2
  have ha_pos : 0 < a := by
    rcases hsupp with ⟨x₀, hx₀, hne⟩
    refine Finset.sum_pos' (fun x _ ↦ sq_nonneg _)
      ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩, pow_pos (norm_pos_iff.mpr hne) 2⟩
  let g : ℝ → ℝ := fun τ ↦ ∑ x ∈ Sᶜ, Real.exp (-2 * τ * (f x - E₀)) * ‖ψ₀.ofLp x‖ ^ 2
  have hg_zero : Tendsto g atTop (𝓝 0) := by
    have hterm : ∀ x ∈ Sᶜ,
        Tendsto (fun τ : ℝ ↦ Real.exp (-2 * τ * (f x - E₀)) * ‖ψ₀.ofLp x‖ ^ 2) atTop (𝓝 0) := by
      intro x hx
      have hne : f x ≠ E₀ := by
        simpa [S, Finset.mem_compl, Finset.mem_filter] using hx
      have hle : E₀ ≤ f x := Finset.inf'_le f (Finset.mem_univ x)
      have hgap : 0 < 2 * (f x - E₀) := by linarith [lt_of_le_of_ne hle (Ne.symm hne)]
      have hexp0 : Tendsto (fun τ : ℝ ↦ Real.exp (-2 * τ * (f x - E₀))) atTop (𝓝 0) := by
        have hlin : Tendsto (fun τ : ℝ ↦ -2 * τ * (f x - E₀)) atTop atBot := by
          have : (fun τ : ℝ ↦ -2 * τ * (f x - E₀)) = fun τ ↦ -(τ * (2 * (f x - E₀))) := by
            funext τ; ring
          rw [this]
          exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hgap)
        exact Real.tendsto_exp_atBot.comp hlin
      simpa using hexp0.mul_const (‖ψ₀.ofLp x‖ ^ 2)
    simpa [g] using tendsto_finset_sum_local Sᶜ hterm
  have hdiv : Tendsto (fun τ ↦ a / (a + g τ)) atTop (𝓝 (a / (a + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hg_zero) (by linarith)
  rw [add_zero, div_self ha_pos.ne'] at hdiv
  refine hdiv.congr fun τ ↦ ?_
  have hepos : 0 < Real.exp (-2 * τ * E₀) := Real.exp_pos _
  have hunnorm_sq : ∀ x : ι, ‖(qiteUnnorm H ψ₀ τ).ofLp x‖ ^ 2 =
      Real.exp (-2 * τ * f x) * ‖ψ₀.ofLp x‖ ^ 2 := by
    intro x
    dsimp only [H]
    rw [qiteUnnorm_diagonal_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    congr 2; ring
  have hsumS : ∑ x ∈ S, ‖(qiteUnnorm H ψ₀ τ).ofLp x‖ ^ 2 = Real.exp (-2 * τ * E₀) * a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hunnorm_sq x, (Finset.mem_filter.mp hx).2]
  have hsumSc : ∑ x ∈ Sᶜ, ‖(qiteUnnorm H ψ₀ τ).ofLp x‖ ^ 2 = Real.exp (-2 * τ * E₀) * g τ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hunnorm_sq x, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have htot : ‖qiteUnnorm H ψ₀ τ‖ ^ 2 = Real.exp (-2 * τ * E₀) * (a + g τ) := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_sum_compl S, hsumS, hsumSc, ← mul_add]
  have hprob : measureProb (qiteState H ψ₀ τ) S =
      (∑ x ∈ S, ‖(qiteUnnorm H ψ₀ τ).ofLp x‖ ^ 2) / ‖qiteUnnorm H ψ₀ τ‖ ^ 2 := by
    rw [qiteState, qiteNormFactor_eq_inv_norm hH, measureProb_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_pow,
      inv_mul_eq_div, measureProb]
  rw [hprob, hsumS, htot, mul_div_mul_left _ _ hepos.ne']

/-- When a real diagonal Hamiltonian `H = diag(f)` has a unique ground state `x₀` and `ψ₀` has
strictly positive real amplitude at `x₀`, `qiteState H ψ₀ τ` converges in norm to `|x₀⟩`
(Sections 3 & 4, Eq. (10) & Eq. (13), `main.tex:133, 173`). -/
theorem tendsto_qiteState_diagonal_unique (f : ι → ℝ) (ψ₀ : EuclideanSpace ℂ ι) (x₀ : ι)
    (hmin : ∀ y : ι, y ≠ x₀ → f x₀ < f y)
    (hpos : 0 < (ψ₀.ofLp x₀).re ∧ (ψ₀.ofLp x₀).im = 0) :
    Tendsto (qiteState (Matrix.diagonal fun y ↦ (f y : ℂ)) ψ₀) atTop (𝓝 (ket x₀)) := by
  let H : Matrix ι ι ℂ := Matrix.diagonal fun y ↦ (f y : ℂ)
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian]
    change (Matrix.diagonal fun y ↦ (f y : ℂ))ᴴ = Matrix.diagonal fun y ↦ (f y : ℂ)
    rw [Matrix.diagonal_conjTranspose]
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  let g : ℝ → EuclideanSpace ℂ ι :=
    fun τ ↦ ((Real.exp (τ * f x₀) : ℝ) : ℂ) • qiteUnnorm H ψ₀ τ
  have hg_pi : Tendsto (fun τ y ↦ (g τ).ofLp y) atTop
      (𝓝 (fun y ↦ ((ψ₀.ofLp x₀) • ket x₀).ofLp y)) := by
    rw [tendsto_pi_nhds]
    intro y
    have hcoord : ∀ τ : ℝ, (g τ).ofLp y = (Real.exp (-τ * (f y - f x₀)) : ℂ) * ψ₀.ofLp y := by
      intro τ
      dsimp only [g, H]
      rw [PiLp.smul_apply, smul_eq_mul, qiteUnnorm_diagonal_apply, ← mul_assoc,
        ← Complex.ofReal_mul, ← Real.exp_add]
      have harg : τ * f x₀ + -τ * f y = -τ * (f y - f x₀) := by ring
      rw [harg]
    by_cases hy : y = x₀
    · subst hy
      have hconst : ∀ τ : ℝ, (g τ).ofLp y = ((ψ₀.ofLp y) • ket y).ofLp y := by
        intro τ
        rw [hcoord τ]
        simp [ket_apply]
      simp [hconst]
    · have hgap : 0 < f y - f x₀ := sub_pos.mpr (hmin y hy)
      have hexp0 : Tendsto (fun τ : ℝ ↦ Real.exp (-τ * (f y - f x₀))) atTop (𝓝 0) := by
        have hlin : Tendsto (fun τ : ℝ ↦ -τ * (f y - f x₀)) atTop atBot := by
          have : (fun τ : ℝ ↦ -τ * (f y - f x₀)) = fun τ ↦ -(τ * (f y - f x₀)) := by
            funext τ; ring
          rw [this]
          exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hgap)
        exact Real.tendsto_exp_atBot.comp hlin
      have hC : Tendsto (fun τ : ℝ ↦ ((Real.exp (-τ * (f y - f x₀)) : ℝ) : ℂ) * ψ₀.ofLp y)
          atTop (𝓝 0) := by
        have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
        have h1 : Tendsto (fun τ : ℝ ↦ ((Real.exp (-τ * (f y - f x₀)) : ℝ) : ℂ))
            atTop (𝓝 (0 : ℂ)) := by
          rw [← h0]
          exact (Complex.continuous_ofReal.continuousAt.tendsto).comp hexp0
        simpa only [zero_mul] using h1.mul_const (ψ₀.ofLp y)
      have hket0 : ((ψ₀.ofLp x₀) • ket x₀).ofLp y = 0 := by
        simp [ket_apply, hy]
      rw [hket0]
      exact hC.congr fun τ ↦ (hcoord τ).symm
  have hg : Tendsto g atTop (𝓝 ((ψ₀.ofLp x₀) • ket x₀)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℂ)).continuousAt.tendsto.comp hg_pi
  set r : ℝ := (ψ₀.ofLp x₀).re
  have hr_pos : 0 < r := hpos.1
  have hψx_eq : ψ₀.ofLp x₀ = (r : ℂ) := by
    apply Complex.ext <;> simp [r, hpos.2]
  have hnorm_lim : ‖(ψ₀.ofLp x₀) • ket x₀‖ = r := by
    rw [hψx_eq, norm_smul, norm_ket, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr_pos]
  have hne_lim : ‖(ψ₀.ofLp x₀) • ket x₀‖ ≠ 0 := by rw [hnorm_lim]; exact hr_pos.ne'
  have hinv : Tendsto (fun τ ↦ ((‖g τ‖⁻¹ : ℝ) : ℂ)) atTop
      (𝓝 ((‖(ψ₀.ofLp x₀) • ket x₀‖⁻¹ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hg.norm.inv₀ hne_lim)
  have hsmul := hinv.smul hg
  have htarget : ((‖(ψ₀.ofLp x₀) • ket x₀‖⁻¹ : ℝ) : ℂ) • ((ψ₀.ofLp x₀) • ket x₀) = ket x₀ := by
    rw [hnorm_lim, hψx_eq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr_pos.ne',
      Complex.ofReal_one, one_smul]
  rw [htarget] at hsmul
  refine hsmul.congr fun τ ↦ ?_
  have hepos : 0 < Real.exp (τ * f x₀) := Real.exp_pos _
  have hgnorm : ‖g τ‖ = Real.exp (τ * f x₀) * ‖qiteUnnorm H ψ₀ τ‖ := by
    simp only [g, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hepos]
  rw [qiteState, qiteNormFactor_eq_inv_norm hH, hgnorm, mul_inv]
  simp only [g, smul_smul, ← Complex.ofReal_mul]
  congr 2
  have hene : Real.exp (τ * f x₀) ≠ 0 := hepos.ne'
  field_simp [hene]

end GroundStateConvergence

section RotationGateCalculus

/-- General Euler-exponential identity for an involutive `2 × 2` Pauli matrix `P` (`P * P = 1`):
`exp(-i t P) = cos(t) I - i sin(t) P`. -/
private theorem exp_neg_I_smul_of_mul_self (P : Matrix Bool Bool ℂ) (hP : P * P = 1) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • P) =
      ((Real.cos t : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
        (Complex.I * ((Real.sin t : ℝ) : ℂ)) • P := by
  let Pclm : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool :=
    Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) P
  have hPclm : Pclm * Pclm = 1 := by
    rw [← map_mul, hP, map_one]
  let g : ℝ → EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool := fun s ↦
    NormedSpace.exp (s • (Complex.I • Pclm)) *
      (((Real.cos s : ℝ) : ℂ) • (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
        (Complex.I * ((Real.sin s : ℝ) : ℂ)) • Pclm)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (Complex.I • Pclm)))
        (NormedSpace.exp (s • (Complex.I • Pclm)) * (Complex.I • Pclm)) s :=
      hasDerivAt_exp_smul_const (Complex.I • Pclm) s
    have hcos : HasDerivAt (fun u : ℝ ↦ ((Real.cos u : ℝ) : ℂ))
        ((-(Real.sin s) : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_cos s)
    have hsin : HasDerivAt (fun u : ℝ ↦ Complex.I * ((Real.sin u : ℝ) : ℂ))
        (Complex.I * ((Real.cos s : ℝ) : ℂ)) s := by
      simpa using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_sin s)).const_mul
          Complex.I
    have h2 : HasDerivAt
        (fun u : ℝ ↦ ((Real.cos u : ℝ) : ℂ) •
            (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
          (Complex.I * ((Real.sin u : ℝ) : ℂ)) • Pclm)
        (((-(Real.sin s) : ℝ) : ℂ) •
            (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
          (Complex.I * ((Real.cos s : ℝ) : ℂ)) • Pclm) s :=
      (hcos.smul_const 1).fun_sub (hsin.smul_const Pclm)
    have hprod : HasDerivAt g
        ((NormedSpace.exp (s • (Complex.I • Pclm)) * (Complex.I • Pclm)) *
            (((Real.cos s : ℝ) : ℂ) • (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
              (Complex.I * ((Real.sin s : ℝ) : ℂ)) • Pclm) +
          NormedSpace.exp (s • (Complex.I • Pclm)) *
            ((((-(Real.sin s) : ℝ) : ℂ) •
                (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
              (Complex.I * ((Real.cos s : ℝ) : ℂ)) • Pclm))) s :=
      h1.fun_mul h2
    have hzero :
        (NormedSpace.exp (s • (Complex.I • Pclm)) * (Complex.I • Pclm)) *
            (((Real.cos s : ℝ) : ℂ) • (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
              (Complex.I * ((Real.sin s : ℝ) : ℂ)) • Pclm) +
          NormedSpace.exp (s • (Complex.I • Pclm)) *
            ((((-(Real.sin s) : ℝ) : ℂ) •
                (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
              (Complex.I * ((Real.cos s : ℝ) : ℂ)) • Pclm)) = 0 := by
      rw [mul_assoc, ← mul_add]
      have hinner :
          (Complex.I • Pclm) *
              (((Real.cos s : ℝ) : ℂ) • (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
                (Complex.I * ((Real.sin s : ℝ) : ℂ)) • Pclm) +
            ((((-(Real.sin s) : ℝ) : ℂ) •
                (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
              (Complex.I * ((Real.cos s : ℝ) : ℂ)) • Pclm)) = 0 := by
        rw [mul_sub, smul_mul_smul_comm, smul_mul_smul_comm, mul_one, hPclm]
        have hI : Complex.I * (Complex.I * ((Real.sin s : ℝ) : ℂ)) =
            -((Real.sin s : ℝ) : ℂ) := by
          rw [← mul_assoc, Complex.I_mul_I]; ring
        rw [hI, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
        abel
      rw [hinner, mul_zero]
    rwa [hzero] at hprod
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = 1 := by simp [g, NormedSpace.exp_zero]
  rw [hg0] at hg_const
  have hinj : Function.Injective (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)) :=
    (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)).injective
  apply hinj
  rw [toEuclideanCLM_exp, map_sub, map_smul, map_smul, map_one]
  have hcancel_mat : NormedSpace.exp ((-Complex.I * (t : ℂ)) • P) *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • P) = 1 := by
    have hcomm : Commute ((-Complex.I * (t : ℂ)) • P) ((Complex.I * (t : ℂ)) • P) :=
      ((Commute.refl P).smul_left (-Complex.I * (t : ℂ))).smul_right (Complex.I * (t : ℂ))
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    have h0 : -Complex.I * (t : ℂ) + Complex.I * (t : ℂ) = 0 := by ring
    rw [h0, zero_smul, NormedSpace.exp_zero]
  have hcancel : NormedSpace.exp ((-Complex.I * (t : ℂ)) • Pclm) *
      NormedSpace.exp (t • (Complex.I • Pclm)) = 1 := by
    have h := congrArg (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)) hcancel_mat
    rw [map_mul, toEuclideanCLM_exp, toEuclideanCLM_exp, map_one, map_smul, map_smul] at h
    have hsmul : (Complex.I * (t : ℂ)) • Pclm = t • (Complex.I • Pclm) := by
      ext ψ i
      simp only [smul_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    simpa only [Pclm, hsmul] using h
  have hmul : NormedSpace.exp ((-Complex.I * (t : ℂ)) • Pclm) * g t =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • Pclm) := by
    rw [hg_const, mul_one]
  have hLHS : NormedSpace.exp ((-Complex.I * (t : ℂ)) • Pclm) * g t =
      ((Real.cos t : ℝ) : ℂ) • (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
        (Complex.I * ((Real.sin t : ℝ) : ℂ)) • Pclm := by
    dsimp only [g]
    rw [← mul_assoc, hcancel, one_mul]
  rw [hLHS] at hmul
  simpa only [Pclm, map_smul] using hmul.symm

/-- `R_x(θ) = exp(-i (θ/2) X)` (Section 2, `main.tex:103`). -/
theorem rotX_eq_exp (θ : ℝ) :
    rotX θ = NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliX) :=
  (exp_neg_I_smul_of_mul_self pauliX pauliX_mul_self (θ / 2)).symm

/-- `R_y(θ) = exp(-i (θ/2) Y)` (Section 2, `main.tex:103`). -/
theorem rotY_eq_exp (θ : ℝ) :
    rotY θ = NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliY) :=
  (exp_neg_I_smul_of_mul_self pauliY pauliY_mul_self (θ / 2)).symm

/-- `R_z(θ) = exp(-i (θ/2) Z)` (Section 2, `main.tex:103`). -/
theorem rotZ_eq_exp (θ : ℝ) :
    rotZ θ = NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliZ) :=
  (exp_neg_I_smul_of_mul_self pauliZ pauliZ_mul_self (θ / 2)).symm

/-- General `π`-shift derivative for Pauli rotation operators `θ ↦ cos(θ/2) I - i sin(θ/2) P`
in `EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool` (Section 2, `main.tex:103`). -/
private theorem hasDerivAt_toEuclideanCLM_pauliRot (P : Matrix Bool Bool ℂ) (θ : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (((Real.cos (u / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
          (Complex.I * ((Real.sin (u / 2) : ℝ) : ℂ)) • P))
      ((1 / 2 : ℂ) • Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (((Real.cos ((θ + Real.pi) / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
          (Complex.I * ((Real.sin ((θ + Real.pi) / 2) : ℝ) : ℂ)) • P)) θ := by
  let Pclm : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool :=
    Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) P
  have hhalf : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) θ := by
    simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
  have hcosR : HasDerivAt (fun u : ℝ ↦ Real.cos (u / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ :=
    hhalf.cos
  have hsinR : HasDerivAt (fun u : ℝ ↦ Real.sin (u / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
    hhalf.sin
  have hcos : HasDerivAt (fun u : ℝ ↦ ((Real.cos (u / 2) : ℝ) : ℂ))
      (((-Real.sin (θ / 2) * (1 / 2) : ℝ) : ℂ)) θ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hcosR
  have hsin : HasDerivAt (fun u : ℝ ↦ Complex.I * ((Real.sin (u / 2) : ℝ) : ℂ))
      (Complex.I * ((Real.cos (θ / 2) * (1 / 2) : ℝ) : ℂ)) θ := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hsinR).const_mul Complex.I
  have hmat := (hcos.smul_const (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool)).fun_sub
    (hsin.smul_const Pclm)
  have hshift_cos : Real.cos ((θ + Real.pi) / 2) = -Real.sin (θ / 2) := by
    rw [add_div, Real.cos_add_pi_div_two]
  have hshift_sin : Real.sin ((θ + Real.pi) / 2) = Real.cos (θ / 2) := by
    rw [add_div, Real.sin_add_pi_div_two]
  have hfun : (fun u : ℝ ↦ ((Real.cos (u / 2) : ℝ) : ℂ) •
        (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
      (Complex.I * ((Real.sin (u / 2) : ℝ) : ℂ)) • Pclm) =
      fun u : ℝ ↦ Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (((Real.cos (u / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
          (Complex.I * ((Real.sin (u / 2) : ℝ) : ℂ)) • P) := by
    funext u
    simp [Pclm, map_sub, map_smul, map_one]
  have heq :
      (((-Real.sin (θ / 2) * (1 / 2) : ℝ) : ℂ)) •
          (1 : EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) -
        (Complex.I * ((Real.cos (θ / 2) * (1 / 2) : ℝ) : ℂ)) • Pclm =
      (1 / 2 : ℂ) • Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (((Real.cos ((θ + Real.pi) / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
          (Complex.I * ((Real.sin ((θ + Real.pi) / 2) : ℝ) : ℂ)) • P) := by
    rw [map_sub, map_smul, map_smul, map_one, hshift_cos, hshift_sin, smul_sub, smul_smul,
      smul_smul]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rwa [hfun, heq] at hmat

/-- Derivative of `R_x(θ)` as an operator is `(1/2) R_x(θ + π)` (parameter-shift by `π`,
Section 2, `main.tex:103`). -/
theorem hasDerivAt_toEuclideanCLM_rotX (θ : ℝ) :
    HasDerivAt (fun u ↦ Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotX u))
      ((1 / 2 : ℂ) • Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotX (θ + Real.pi))) θ :=
  hasDerivAt_toEuclideanCLM_pauliRot pauliX θ

/-- Derivative of `R_y(θ)` as an operator is `(1/2) R_y(θ + π)` (parameter-shift by `π`,
Section 2, `main.tex:103`). -/
theorem hasDerivAt_toEuclideanCLM_rotY (θ : ℝ) :
    HasDerivAt (fun u ↦ Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotY u))
      ((1 / 2 : ℂ) • Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotY (θ + Real.pi))) θ :=
  hasDerivAt_toEuclideanCLM_pauliRot pauliY θ

/-- Derivative of `R_z(θ)` as an operator is `(1/2) R_z(θ + π)` (parameter-shift by `π`,
Section 2, `main.tex:103`). -/
theorem hasDerivAt_toEuclideanCLM_rotZ (θ : ℝ) :
    HasDerivAt (fun u ↦ Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotZ u))
      ((1 / 2 : ℂ) • Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotZ (θ + Real.pi))) θ :=
  hasDerivAt_toEuclideanCLM_pauliRot pauliZ θ

/-- Entrywise derivative of `R_y(θ)`: `d/dθ (R_y(θ)_{bc}) = (1/2) R_y(θ + π)_{bc}`
(Section 2, `main.tex:103`). -/
theorem hasDerivAt_rotY_apply (θ : ℝ) (b c : Bool) :
    HasDerivAt (fun u ↦ rotY u b c) ((1 / 2 : ℂ) * rotY (θ + Real.pi) b c) θ := by
  have h := hasDerivAt_toEuclideanCLM_rotY θ
  let eval_bc : (EuclideanSpace ℂ Bool →L[ℂ] EuclideanSpace ℂ Bool) →L[ℝ] ℂ :=
    ((EuclideanSpace.proj (𝕜 := ℂ) b).comp
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ Bool) (ket c))).restrictScalars ℝ
  have hcomp := eval_bc.hasFDerivAt.comp_hasDerivAt θ h
  have hfun : (fun u ↦ eval_bc (Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotY u))) =
      fun u ↦ rotY u b c := by
    funext u
    change ((Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotY u)) (ket c)).ofLp b = rotY u b c
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec]
    simp [dotProduct, ket_apply]
  have hval : eval_bc
      ((1 / 2 : ℂ) • Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotY (θ + Real.pi))) =
      (1 / 2 : ℂ) * rotY (θ + Real.pi) b c := by
    change (((1 / 2 : ℂ) • Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ) (rotY (θ + Real.pi)))
      (ket c)).ofLp b = _
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec]
    simp [dotProduct, ket_apply]
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ congrFun hfun.symm u)
    |>.congr_deriv hval

end RotationGateCalculus

end Papers.arxiv_2107_10196
