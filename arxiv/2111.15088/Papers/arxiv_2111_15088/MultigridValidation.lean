module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, "A novel multigrid method for
   elliptic distributed control problems", arXiv:2111.15088 (v1), https://arxiv.org/abs/2111.15088.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15088.ControlDiscretization
public import Papers.arxiv_2111_15088.TwoGridBounds

/-!
# Discrete LFA Sampling Grids, Empirical Multigrid Diagnostics, and Intended-Domain Witness

This module formalizes under standard Lean axioms the numerical local Fourier analysis (LFA)
sampling grid, empirical multigrid convergence-rate diagnostics, residual-stopping bounds, and
joint intended-domain non-vacuity witness for Yunhui He, *"A novel multigrid method for elliptic
distributed control problems"*, `arXiv:2111.15088v1`:

1. **$32 \times 32$ discrete LFA sampling grid and benchmark enclosures**:
   - Evenly spaced sampling grid `lfaSampleFreq32` with step $\tau = \pi / 64$ in
     $[-\pi / 2 + \tau, \pi / 2 - \tau]^2 \subseteq T^{\mathrm{low}} \setminus \{(0, 0)\}$,
     verified nonsingularity of all four harmonic blocks of `stiffnessBSRPrecondSymbol` and of
     `galerkinCoarseSymbol` at every grid node, and powers `μ ^ ν` ($\nu = 1, 2, 3, 4$) of the
     optimal stiffness-based BSR smoothing factor (`1/3`, `1/9`, `1/27`, `1/81`) enclosed within
     $5 \times 10^{-4}$ of the 3-digit decimal predictions (`0.333`, `0.111`, `0.037`, `0.012`)
     alongside exact corner two-grid radii and lower bounds on `lfaTwoGridFactor`.
2. **Empirical multigrid convergence factor and iteration-count bounds**:
   - Concrete $n$-step residual-ratio root
     `measuredConvergenceFactor d₀ dₙ n = (‖dₙ‖₂ / ‖d₀‖₂) ^ (1 / n)`, guarded power reconstruction
     for `d₀ ≠ 0`, geometric one-step contraction bound, guarded residual stopping equivalence
     `measuredConvergenceFactor d₀ dₙ n < ε ^ (1 / n) ↔ ‖dₙ‖₂ / ‖d₀‖₂ < ε`, stationary
     preconditioned residual propagation `residual_relaxationStep`, and relative-residual bounds
     `‖d₁₉‖₂ / ‖d₀‖₂ < 10⁻¹⁰` when `measuredConvergenceFactor d₀ d₁₉ 19 ≤ 0.28` and
     `‖d₁₀‖₂ / ‖d₀‖₂ < 10⁻¹⁰` when `measuredConvergenceFactor d₀ d₁₀ 10 ≤ 0.095`.
3. **Joint intended-domain non-vacuity witness (`m = 4`, `h = 1 / 5`, `β = 10⁻²`)**:
   - Simultaneous concrete instantiation `intendedDomainWitness_m4` inhabiting the continuous
     optimal control problem on `(0, 1)^2` with nonzero target `piecewiseBiquadraticTargetLp`,
     the discrete $Q_1$ saddle-point matrix `q1ControlSaddleMatrix 4 (1 / 5) (1 / 100)`, the
     stiffness-based and Jacobi BSR preconditioners, the matrix-inversion-free Schur complement,
     the optimal high-frequency smoothing factor `1 / 3 < 5 / 7`, the finite-box `4 × 4` DST-I
     spectral bridges, universal coarse-grid nonsingularity, and unconditional low-frequency
     two-grid spectral boundedness and `(1 / 3) ^ (ν₁ + ν₂)` lower bounds on both
     `lowFreqDomain \ {(0, 0)}` and `lowFreqDomain`.

## Main declarations

- `Papers.arxiv_2111_15088.lfaSampleFreq32`,
  `Papers.arxiv_2111_15088.lfaSampleFreq32_eq_tau`,
  `Papers.arxiv_2111_15088.lfaSampleFreq32_mem_shifted_cube`,
  `Papers.arxiv_2111_15088.lfaSampleFreq32_mem_lowFreqDomain`,
  `Papers.arxiv_2111_15088.lfaSampleFreq32_ne_zero`,
  `Papers.arxiv_2111_15088.isUnit_stiffnessBSRPrecondSymbol_lfaSampleFreq32`,
  `Papers.arxiv_2111_15088.isUnit_galerkinCoarseSymbol_lfaSampleFreq32`,
  `Papers.arxiv_2111_15088.exactStiffnessBSR_pow_mem_decimal_intervals`.
- `Papers.arxiv_2111_15088.measuredConvergenceFactor`,
  `Papers.arxiv_2111_15088.measuredConvergenceFactor_nonneg`,
  `Papers.arxiv_2111_15088.measuredConvergenceFactor_pow`,
  `Papers.arxiv_2111_15088.measuredConvergenceFactor_le_of_step`,
  `Papers.arxiv_2111_15088.measuredConvergenceFactor_lt_rpow_iff_div_lt`,
  `Papers.arxiv_2111_15088.residual_relaxationStep`,
  `Papers.arxiv_2111_15088.residual_div_lt_ten_neg_ten_of_measuredConvergenceFactor_nineteen_le`,
  `Papers.arxiv_2111_15088.residual_div_lt_ten_neg_ten_of_measuredConvergenceFactor_ten_le`.
- `Papers.arxiv_2111_15088.intendedDomainWitness_m4`.

## Source correspondence

- `mass_control.tex` (`arXiv:2111.15088v1`, Section
  ):
  - Subsection 4.1 (`LFA predictions`, lines 513–549, Tables  and
    ): `lfaSampleFreq32`, `lfaSampleFreq32_eq_tau`,
    `lfaSampleFreq32_mem_shifted_cube`, `lfaSampleFreq32_mem_lowFreqDomain`,
    `lfaSampleFreq32_ne_zero`, `isUnit_stiffnessBSRPrecondSymbol_lfaSampleFreq32`,
    `isUnit_galerkinCoarseSymbol_lfaSampleFreq32`, `exactStiffnessBSR_pow_mem_decimal_intervals`.
  - Subsection 4.2 (`Multigrid performance`, lines 553–706, $\hat{\rho}_h =
    (\|d_h^{(n)}\|_2 / \|d_h^{(0)}\|_2)^{1/n}$, stopping rule
    $\|d_h^{(n)}\|_2 / \|d_h^{(0)}\|_2 < 10^{-10}$, Tables
    –):
    `measuredConvergenceFactor`, `measuredConvergenceFactor_nonneg`,
    `measuredConvergenceFactor_pow`, `measuredConvergenceFactor_le_of_step`,
    `measuredConvergenceFactor_lt_rpow_iff_div_lt`, `residual_relaxationStep`,
    `residual_div_lt_ten_neg_ten_of_measuredConvergenceFactor_nineteen_le`,
    `residual_div_lt_ten_neg_ten_of_measuredConvergenceFactor_ten_le`,
    `intendedDomainWitness_m4`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2111_15088

/-! ### 1. $32 \times 32$ LFA Sampling Grid and Benchmark Enclosures -/

section DiscreteLFASampling

/-- Discrete $32 \times 32$ Fourier sampling frequency in $[-\pi/2 + \tau, \pi/2 - \tau]^2$ with
step $\tau = \pi / 64$ and $(i_1, i_2) \in \mathrm{Fin}\,32 \times \mathrm{Fin}\,32$:
$\theta_{i_k} = -\pi/2 + \tau + i_k \cdot 2\tau = \pi (2 i_k - 31) / 64$. -/
noncomputable def lfaSampleFreq32 (idx : Fin 32 × Fin 32) : ℝ × ℝ :=
  (Real.pi * (2 * (idx.1.1 : ℝ) - 31) / 64, Real.pi * (2 * (idx.2.1 : ℝ) - 31) / 64)

/-- Definitional expansion of `lfaSampleFreq32`. -/
theorem lfaSampleFreq32_def (idx : Fin 32 × Fin 32) :
    lfaSampleFreq32 idx =
      (Real.pi * (2 * (idx.1.1 : ℝ) - 31) / 64, Real.pi * (2 * (idx.2.1 : ℝ) - 31) / 64) := rfl

/-- Step-size $\tau = \pi / 64$ representation of `lfaSampleFreq32 idx`. -/
theorem lfaSampleFreq32_eq_tau (idx : Fin 32 × Fin 32) :
    let τ := Real.pi / 64
    lfaSampleFreq32 idx =
      (-Real.pi / 2 + τ + (idx.1.1 : ℝ) * (2 * τ),
        -Real.pi / 2 + τ + (idx.2.1 : ℝ) * (2 * τ)) := by
  simp only [lfaSampleFreq32_def]
  ext <;> ring

/-- Every $32 \times 32$ sample frequency lies inside the shifted compact cube
$[-\pi/2 + \pi/64, \pi/2 - \pi/64]^2$. -/
theorem lfaSampleFreq32_mem_shifted_cube (idx : Fin 32 × Fin 32) :
    let τ := Real.pi / 64
    (lfaSampleFreq32 idx).1 ∈ Icc (-Real.pi / 2 + τ) (Real.pi / 2 - τ) ∧
      (lfaSampleFreq32 idx).2 ∈ Icc (-Real.pi / 2 + τ) (Real.pi / 2 - τ) := by
  have hpi := Real.pi_pos
  have h1 : (idx.1.1 : ℝ) ≤ 31 := by exact_mod_cast Nat.le_of_lt_succ idx.1.isLt
  have h2 : (idx.2.1 : ℝ) ≤ 31 := by exact_mod_cast Nat.le_of_lt_succ idx.2.isLt
  have h10 : (0 : ℝ) ≤ idx.1.1 := Nat.cast_nonneg _
  have h20 : (0 : ℝ) ≤ idx.2.1 := Nat.cast_nonneg _
  simp only [lfaSampleFreq32_def, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- Every $32 \times 32$ sample frequency lies in `lowFreqDomain = [-π/2, π/2)^2`. -/
theorem lfaSampleFreq32_mem_lowFreqDomain (idx : Fin 32 × Fin 32) :
    lfaSampleFreq32 idx ∈ lowFreqDomain := by
  have hpi := Real.pi_pos
  have hc := lfaSampleFreq32_mem_shifted_cube idx
  rw [mem_lowFreqDomain_iff]
  exact ⟨⟨by linarith [hc.1.1], by linarith [hc.1.2]⟩, ⟨by linarith [hc.2.1], by linarith [hc.2.2]⟩⟩

/-- Every $32 \times 32$ sample frequency avoids `(0, 0)` because `2 * i - 31 ≠ 0` for integers
`i`. -/
theorem lfaSampleFreq32_ne_zero (idx : Fin 32 × Fin 32) :
    lfaSampleFreq32 idx ≠ (0, 0) := by
  intro heq
  have h1 : Real.pi * (2 * (idx.1.1 : ℝ) - 31) / 64 = 0 := congrArg Prod.fst heq
  have h2 : (2 * (idx.1.1 : ℝ) - 31) = 0 := by
    have hmul : Real.pi * (2 * (idx.1.1 : ℝ) - 31) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left Real.pi_ne_zero
  have hint : (2 * (idx.1.1 : ℤ) - 31 : ℝ) = 0 := by push_cast; exact h2
  have hint0 : 2 * (idx.1.1 : ℤ) - 31 = 0 := by exact_mod_cast hint
  omega

/-- Every harmonic block of `stiffnessBSRPrecondSymbol` is invertible at every node of the
$32 \times 32$ sampling grid `lfaSampleFreq32` whenever `α_B ≠ 0`, `0 < β`, and `h ≠ 0`. -/
theorem isUnit_stiffnessBSRPrecondSymbol_lfaSampleFreq32 {α_B β h : ℝ} (hαB : α_B ≠ 0)
    (hβ : 0 < β) (hh : h ≠ 0) (idx : Fin 32 × Fin 32) (α : Fin 2 × Fin 2) :
    IsUnit (stiffnessBSRPrecondSymbol α_B β h (harmonicFreq (lfaSampleFreq32 idx) α)) :=
  isUnit_stiffnessBSRPrecondSymbol_harmonicFreq hαB hβ hh (lfaSampleFreq32_mem_lowFreqDomain idx)
    (lfaSampleFreq32_ne_zero idx) α

/-- The $3 \times 3$ Galerkin coarse-grid symbol `galerkinCoarseSymbol β h` is invertible at every
node of the $32 \times 32$ sampling grid `lfaSampleFreq32` whenever `0 < β` and `0 < h`. -/
theorem isUnit_galerkinCoarseSymbol_lfaSampleFreq32 {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (idx : Fin 32 × Fin 32) :
    IsUnit (galerkinCoarseSymbol β h (lfaSampleFreq32 idx)) :=
  isUnit_galerkinCoarseSymbol hβ hh (lfaSampleFreq32 idx)

/-- Powers `μ ^ ν` (`ν = 1, 2, 3, 4`) of the optimal stiffness-based BSR LFA smoothing factor
`μ = optimalLFASmoothingFactor (exactStiffnessBSRErrorSymbol β h) Set.univ`, their 3-digit decimal
enclosures (`0.333`, `0.111`, `0.037`, `0.012`), exact corner two-grid spectral radii at
`(-π / 2, -π / 2)`, and unconditional lower bounds on `lfaTwoGridFactor`. -/
theorem exactStiffnessBSR_pow_mem_decimal_intervals {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    let μ := optimalLFASmoothingFactor (exactStiffnessBSRErrorSymbol β h) Set.univ
    (μ ^ 1 = 1 / 3 ∧ |μ ^ 1 - (333 / 1000 : ℝ)| < 5 / 10000 ∧
      matrixSpectralRadius (twoGridSymbol 1 β h (3 / 4) 1 0 (-Real.pi / 2, -Real.pi / 2)) =
        1 / 3 ∧
      1 / 3 ≤ lfaTwoGridFactor (twoGridSymbol 1 β h (3 / 4) 1 0)) ∧
    (μ ^ 2 = 1 / 9 ∧ |μ ^ 2 - (111 / 1000 : ℝ)| < 5 / 10000 ∧
      matrixSpectralRadius (twoGridSymbol 1 β h (3 / 4) 2 0 (-Real.pi / 2, -Real.pi / 2)) =
        1 / 9 ∧
      1 / 9 ≤ lfaTwoGridFactor (twoGridSymbol 1 β h (3 / 4) 2 0)) ∧
    (μ ^ 3 = 1 / 27 ∧ |μ ^ 3 - (37 / 1000 : ℝ)| < 5 / 10000 ∧
      matrixSpectralRadius (twoGridSymbol 1 β h (3 / 4) 3 0 (-Real.pi / 2, -Real.pi / 2)) =
        1 / 27 ∧
      1 / 27 ≤ lfaTwoGridFactor (twoGridSymbol 1 β h (3 / 4) 3 0)) ∧
    (μ ^ 4 = 1 / 81 ∧ |μ ^ 4 - (12 / 1000 : ℝ)| < 5 / 10000 ∧
      matrixSpectralRadius (twoGridSymbol 1 β h (3 / 4) 4 0 (-Real.pi / 2, -Real.pi / 2)) =
        1 / 81 ∧
      1 / 81 ≤ lfaTwoGridFactor (twoGridSymbol 1 β h (3 / 4) 4 0)) := by
  intro μ
  have hμ : μ = 1 / 3 := optimalLFASmoothingFactor_exactStiffnessBSRErrorSymbol hβ hh
  have hr1 := matrixSpectralRadius_twoGridSymbol_neg_half_pi_pair hβ hh 1 0
  have hr2 := matrixSpectralRadius_twoGridSymbol_neg_half_pi_pair hβ hh 2 0
  have hr3 := matrixSpectralRadius_twoGridSymbol_neg_half_pi_pair hβ hh 3 0
  have hr4 := matrixSpectralRadius_twoGridSymbol_neg_half_pi_pair hβ hh 4 0
  have hl1 := one_third_pow_le_lfaTwoGridFactor hβ hh 1 0
  have hl2 := one_third_pow_le_lfaTwoGridFactor hβ hh 2 0
  have hl3 := one_third_pow_le_lfaTwoGridFactor hβ hh 3 0
  have hl4 := one_third_pow_le_lfaTwoGridFactor hβ hh 4 0
  rw [hμ, hr1, hr2, hr3, hr4]
  norm_num at hl1 hl2 hl3 hl4 ⊢
  exact ⟨hl1, hl2, hl3, hl4⟩

end DiscreteLFASampling

/-! ### 2. Empirical Convergence Factor $\hat{\rho}_h$ and Iteration-Count Bounds -/

section EmpiricalConvergence

/-- Measured empirical $n$-step multigrid convergence factor
$\hat{\rho}_h = (\|d_h^{(n)}\|_2 / \|d_h^{(0)}\|_2)^{1/n}$. -/
noncomputable def measuredConvergenceFactor {J : Type*} [Fintype J]
    (d₀ dₙ : J → ℝ) (n : ℕ) : ℝ :=
  (‖WithLp.toLp 2 dₙ‖ / ‖WithLp.toLp 2 d₀‖) ^ ((n : ℝ)⁻¹)

/-- Definitional expansion of `measuredConvergenceFactor`. -/
theorem measuredConvergenceFactor_def {J : Type*} [Fintype J] (d₀ dₙ : J → ℝ) (n : ℕ) :
    measuredConvergenceFactor d₀ dₙ n =
      (‖WithLp.toLp 2 dₙ‖ / ‖WithLp.toLp 2 d₀‖) ^ ((n : ℝ)⁻¹) := rfl

/-- Nonnegativity of `measuredConvergenceFactor d₀ dₙ n`. -/
theorem measuredConvergenceFactor_nonneg {J : Type*} [Fintype J] (d₀ dₙ : J → ℝ) (n : ℕ) :
    0 ≤ measuredConvergenceFactor d₀ dₙ n := by
  rw [measuredConvergenceFactor_def]
  exact Real.rpow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _

private lemma norm_toLp_pos_of_ne_zero {J : Type*} [Fintype J] {d₀ : J → ℝ} (hd₀ : d₀ ≠ 0) :
    0 < ‖WithLp.toLp 2 d₀‖ := by
  refine norm_pos_iff.mpr fun h ↦ hd₀ ?_
  ext j; exact congrArg (fun v : EuclideanSpace ℝ J ↦ v j) h

/-- Exact power reconstruction `(measuredConvergenceFactor d₀ dₙ n) ^ n = ‖dₙ‖₂ / ‖d₀‖₂`
for `d₀ ≠ 0` and `0 < n`. -/
theorem measuredConvergenceFactor_pow {J : Type*} [Fintype J] {d₀ : J → ℝ} (hd₀ : d₀ ≠ 0)
    (dₙ : J → ℝ) {n : ℕ} (hn : 0 < n) :
    measuredConvergenceFactor d₀ dₙ n ^ n = ‖WithLp.toLp 2 dₙ‖ / ‖WithLp.toLp 2 d₀‖ := by
  have hnorm0 : 0 < ‖WithLp.toLp 2 d₀‖ := norm_toLp_pos_of_ne_zero hd₀
  rw [eq_div_iff hnorm0.ne', measuredConvergenceFactor_def,
    Real.div_rpow (norm_nonneg _) hnorm0.le, div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hnorm0.le,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one, Real.rpow_one,
    div_mul_cancel₀ _ hnorm0.ne']

/-- Exact geometric bound from one-step operator contraction: if `‖d_{k+1}‖₂ ≤ ρ * ‖d_k‖₂`
for all `k < n` with `0 ≤ ρ` and `d₀ ≠ 0`, then `measuredConvergenceFactor d₀ dₙ n ≤ ρ`. -/
theorem measuredConvergenceFactor_le_of_step {J : Type*} [Fintype J]
    (d : ℕ → J → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hd0 : d 0 ≠ 0)
    (hstep : ∀ k, ‖WithLp.toLp 2 (d (k + 1))‖ ≤ ρ * ‖WithLp.toLp 2 (d k)‖)
    {n : ℕ} (hn : 0 < n) :
    measuredConvergenceFactor (d 0) (d n) n ≤ ρ := by
  have hnorm0 : 0 < ‖WithLp.toLp 2 (d 0)‖ := norm_toLp_pos_of_ne_zero hd0
  have hdecay : ∀ m : ℕ, ‖WithLp.toLp 2 (d m)‖ ≤ ρ ^ m * ‖WithLp.toLp 2 (d 0)‖ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc ‖WithLp.toLp 2 (d (m + 1))‖ ≤ ρ * ‖WithLp.toLp 2 (d m)‖ := hstep m
        _ ≤ ρ * (ρ ^ m * ‖WithLp.toLp 2 (d 0)‖) := mul_le_mul_of_nonneg_left ih hρ
        _ = ρ ^ (m + 1) * ‖WithLp.toLp 2 (d 0)‖ := by rw [← mul_assoc, ← pow_succ']
  have hpow_le : measuredConvergenceFactor (d 0) (d n) n ^ n ≤ ρ ^ n := by
    rw [measuredConvergenceFactor_pow hd0 _ hn, div_le_iff₀ hnorm0]
    exact hdecay n
  exact le_of_pow_le_pow_left₀ hn.ne' hρ hpow_le

/-- Residual stopping criterion equivalence: for `d₀ ≠ 0`, `0 < n`, and `0 < ε`,
`measuredConvergenceFactor d₀ dₙ n < ε ^ (1 / n) ↔ ‖dₙ‖₂ / ‖d₀‖₂ < ε`. -/
theorem measuredConvergenceFactor_lt_rpow_iff_div_lt {J : Type*} [Fintype J]
    {d₀ : J → ℝ} (hd₀ : d₀ ≠ 0) (dₙ : J → ℝ) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    measuredConvergenceFactor d₀ dₙ n < ε ^ ((n : ℝ)⁻¹) ↔
      ‖WithLp.toLp 2 dₙ‖ / ‖WithLp.toLp 2 d₀‖ < ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← measuredConvergenceFactor_pow hd₀ dₙ hn, ← Real.rpow_natCast]
  have hε_eq : ε = (ε ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) := by
    rw [← Real.rpow_mul hε.le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  conv_rhs => rw [hε_eq]
  exact (Real.rpow_lt_rpow_iff (measuredConvergenceFactor_nonneg d₀ dₙ n)
    (Real.rpow_nonneg hε.le _) hn_pos).symm

/-- Stationary preconditioned residual propagation identity for `relaxationStep`:
`b - L *ᵥ relaxationStep L K_inv ω b z = (1 - ω • (L * K_inv)) *ᵥ (b - L *ᵥ z)`. -/
theorem residual_relaxationStep {J : Type*} [Fintype J] [DecidableEq J]
    (L K_inv : Matrix J J ℝ) (ω : ℝ) (b z : J → ℝ) :
    b - L *ᵥ relaxationStep L K_inv ω b z =
      (1 - ω • (L * K_inv)) *ᵥ (b - L *ᵥ z) := by
  rw [relaxationStep_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  abel

private lemma pow_nineteen_lt_ten_neg_ten_of_le {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ 28 / 100) :
    ρ ^ 19 < (10 : ℝ)⁻¹ ^ 10 := by
  have h1 : ρ ^ 19 ≤ (28 / 100 : ℝ) ^ 19 := pow_le_pow_left₀ h0 hρ 19
  have h2 : (28 / 100 : ℝ) ^ 19 < (10 : ℝ)⁻¹ ^ 10 := by norm_num
  exact h1.trans_lt h2

private lemma pow_ten_lt_ten_neg_ten_of_le {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ 95 / 1000) :
    ρ ^ 10 < (10 : ℝ)⁻¹ ^ 10 := by
  have h1 : ρ ^ 10 ≤ (95 / 1000 : ℝ) ^ 10 := pow_le_pow_left₀ h0 hρ 10
  have h2 : (95 / 1000 : ℝ) ^ 10 < (10 : ℝ)⁻¹ ^ 10 := by norm_num
  exact h1.trans_lt h2

/-- Relative-residual stopping bound at smoothing count `ν = 1`: if `d₀ ≠ 0` and
`measuredConvergenceFactor d₀ d₁₉ 19 ≤ 28 / 100`, then `‖d₁₉‖₂ / ‖d₀‖₂ < 10⁻¹⁰`. -/
theorem residual_div_lt_ten_neg_ten_of_measuredConvergenceFactor_nineteen_le
    {J : Type*} [Fintype J] {d₀ d₁₉ : J → ℝ} (hd₀ : d₀ ≠ 0)
    (hρ : measuredConvergenceFactor d₀ d₁₉ 19 ≤ 28 / 100) :
    ‖WithLp.toLp 2 d₁₉‖ / ‖WithLp.toLp 2 d₀‖ < (10 : ℝ)⁻¹ ^ 10 := by
  rw [← measuredConvergenceFactor_pow hd₀ d₁₉ (by decide : 0 < 19)]
  exact pow_nineteen_lt_ten_neg_ten_of_le (measuredConvergenceFactor_nonneg d₀ d₁₉ 19) hρ

/-- Relative-residual stopping bound at smoothing count `ν = 2`: if `d₀ ≠ 0` and
`measuredConvergenceFactor d₀ d₁₀ 10 ≤ 95 / 1000`, then `‖d₁₀‖₂ / ‖d₀‖₂ < 10⁻¹⁰`. -/
theorem residual_div_lt_ten_neg_ten_of_measuredConvergenceFactor_ten_le
    {J : Type*} [Fintype J] {d₀ d₁₀ : J → ℝ} (hd₀ : d₀ ≠ 0)
    (hρ : measuredConvergenceFactor d₀ d₁₀ 10 ≤ 95 / 1000) :
    ‖WithLp.toLp 2 d₁₀‖ / ‖WithLp.toLp 2 d₀‖ < (10 : ℝ)⁻¹ ^ 10 := by
  rw [← measuredConvergenceFactor_pow hd₀ d₁₀ (by decide : 0 < 10)]
  exact pow_ten_lt_ten_neg_ten_of_le (measuredConvergenceFactor_nonneg d₀ d₁₀ 10) hρ

end EmpiricalConvergence

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness (`m = 4`, `h = 1 / 5`, `β = 10⁻²`) -/

section IntendedDomainWitness

/-- **Joint intended-domain witness (`m = 4`, `h = 1 / 5`, `β = 10⁻²`, `ω_B = 3 / 4`, `α_B = 1`)**:
simultaneously witnesses (1) unique optimal control solvability on `(0, 1)^2` with nonzero target
`piecewiseBiquadraticTargetLp`, (2) nonsingularity of the 2D $Q_1$ saddle-point matrix
`q1ControlSaddleMatrix 4 (1 / 5) (1 / 100)` and its stiffness-based and Jacobi BSR preconditioners,
(3) exact matrix-inversion-free Schur complement formula with `A_fd`, (4) optimal high-frequency
LFA smoothing factor `1 / 3` uniquely attained at `ω_B = 3 / 4` and `1 / 3 < 5 / 7` superiority
over diagonal-mass Jacobi BSR, (5) finite-box `4 × 4` DST-I spectral bridges for `Matrix.q1Mass2D`,
`Matrix.q1Stiffness2D`, and `Matrix.laplacian2D`, and (6) universal Galerkin coarse-grid
nonsingularity for all `θ : ℝ × ℝ`, four-harmonic preconditioner nonsingularity, exact corner
spectral radius `(1 / 3) ^ (ν₁ + ν₂)` at `(-π / 2, -π / 2)`, uniform spectral boundedness
(`BddAbove`) on `lowFreqDomain`, and unconditional `(1 / 3) ^ (ν₁ + ν₂)` lower bounds on both
`lfaTwoGridFactorOn ... (lowFreqDomain \ {(0, 0)})` and `lfaTwoGridFactor`. -/
theorem intendedDomainWitness_m4 :
    let h : ℝ := 1 / 5
    let β : ℝ := 1 / 100
    (∃! p : TauCeti.W1p volume openUnitSquare2D 2 ×
        Lp ℝ 2 (volume.restrict (openUnitSquare2D : Set (EuclideanSpace ℝ (Fin 2)))),
      IsWeakPoissonState openUnitSquare2D 0 p.1 p.2 ∧
        ∀ u f, IsWeakPoissonState openUnitSquare2D 0 u f →
          controlCostFunctional openUnitSquare2D piecewiseBiquadraticTargetLp β p.1 p.2 ≤
            controlCostFunctional openUnitSquare2D piecewiseBiquadraticTargetLp β u f) ∧
      piecewiseBiquadraticTargetLp ≠ 0 ∧
      IsUnit (q1ControlSaddleMatrix 4 h β) ∧
      IsUnit (q1StiffnessBSRPrecond 1 β 4 h) ∧
      IsUnit (q1JacobiBSRPrecond β 4 h) ∧
      controlConstraintBlock (Matrix.q1Mass2D 4 h) (Matrix.q1Stiffness2D 4 h) *
        (stiffnessApproxBlock β (Matrix.laplacian2D 4 h))⁻¹ *
        (controlConstraintBlock (Matrix.q1Mass2D 4 h) (Matrix.q1Stiffness2D 4 h))ᵀ =
          (1 / (2 * β)) •
            (Matrix.q1Mass2D 4 h * Matrix.laplacian2D 4 h * (Matrix.q1Mass2D 4 h)ᵀ) +
          Matrix.q1Stiffness2D 4 h * Matrix.laplacian2D 4 h * (Matrix.q1Stiffness2D 4 h)ᵀ ∧
      lfaSmoothingFactor (exactStiffnessBSRErrorSymbol β h) (3 / 4) = 1 / 3 ∧
      optimalLFASmoothingFactor (exactStiffnessBSRErrorSymbol β h) Set.univ <
        optimalLFASmoothingFactor (jacobiBSRErrorSymbol β h) Set.univ ∧
      (∀ k : Fin 4 × Fin 4,
        Matrix.q1Mass2DEigenvalue 4 h k = q1MassSymbol2D h (dirichletFreq2D 4 k) ∧
        Matrix.q1Stiffness2DEigenvalue 4 h k = q1StiffnessSymbol2D (dirichletFreq2D 4 k) ∧
        Matrix.laplacian2DEigenvalue 4 h k = fdLaplacianSymbol2D h (dirichletFreq2D 4 k)) ∧
      ((∀ θ : ℝ × ℝ, IsUnit (galerkinCoarseSymbol β h θ)) ∧
        (∀ α : Fin 2 × Fin 2,
          IsUnit (stiffnessBSRPrecondSymbol 1 β h
            (harmonicFreq (-Real.pi / 2, -Real.pi / 2) α))) ∧
        (∀ ν₁ ν₂ : ℕ,
          matrixSpectralRadius
            (twoGridSymbol 1 β h (3 / 4) ν₁ ν₂ (-Real.pi / 2, -Real.pi / 2)) =
            (1 / 3 : ℝ) ^ (ν₁ + ν₂) ∧
          BddAbove ((fun θ ↦ matrixSpectralRadius
            (twoGridSymbol 1 β h (3 / 4) ν₁ ν₂ θ)) '' lowFreqDomain) ∧
          (1 / 3 : ℝ) ^ (ν₁ + ν₂) ≤
            lfaTwoGridFactorOn (twoGridSymbol 1 β h (3 / 4) ν₁ ν₂)
              (lowFreqDomain \ {(0, 0)}) ∧
          (1 / 3 : ℝ) ^ (ν₁ + ν₂) ≤
            lfaTwoGridFactor (twoGridSymbol 1 β h (3 / 4) ν₁ ν₂))) := by
  intro h β
  have hh : 0 < h := by norm_num
  have hβ : 0 < β := by norm_num
  refine ⟨existsUnique_optimalControlPair openUnitSquare2D_subset_slab 0
      piecewiseBiquadraticTargetLp hβ,
    piecewiseBiquadraticTargetLp_ne_zero,
    isUnit_q1ControlSaddleMatrix 4 hh hβ,
    isUnit_q1StiffnessBSRPrecond 4 zero_lt_one hβ hh,
    isUnit_q1JacobiBSRPrecond 4 hβ hh,
    schur_stiffnessApproxBlock hβ (Matrix.posDef_laplacian2D 4 hh.ne').isUnit
      (Matrix.q1Mass2D 4 h) (Matrix.q1Stiffness2D 4 h),
    lfaSmoothingFactor_exactStiffnessBSRErrorSymbol_three_quarters hβ hh,
    optimalLFASmoothingFactor_exactStiffnessBSR_lt_jacobiBSR hβ hh,
    fun k ↦ ⟨q1Mass2DEigenvalue_eq_q1MassSymbol2D 4 h k,
      q1Stiffness2DEigenvalue_eq_q1StiffnessSymbol2D 4 hh.ne' k,
      laplacian2DEigenvalue_eq_fdLaplacianSymbol2D 4 h k⟩,
    isUnit_galerkinCoarseSymbol hβ hh,
    fun α ↦ isUnit_stiffnessBSRPrecondSymbol_harmonicFreq one_ne_zero hβ hh.ne'
      neg_half_pi_pair_mem_lowFreqDomain neg_half_pi_pair_ne_zero α,
    fun ν₁ ν₂ ↦ ⟨matrixSpectralRadius_twoGridSymbol_neg_half_pi_pair hβ hh ν₁ ν₂,
      bddAbove_twoGridSymbol_lowFreqDomain one_ne_zero hβ hh (3 / 4) ν₁ ν₂,
      one_third_pow_le_lfaTwoGridFactorOn_punctured hβ hh ν₁ ν₂,
      one_third_pow_le_lfaTwoGridFactor hβ hh ν₁ ν₂⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2111_15088
