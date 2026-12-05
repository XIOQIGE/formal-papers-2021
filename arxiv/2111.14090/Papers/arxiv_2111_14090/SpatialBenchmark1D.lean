module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Numerical solution
   of the heat conduction problem with memory", arXiv:2111.14090 (v1),
   https://arxiv.org/abs/2111.14090. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_14090.SingleModeHierarchy
public import Papers.arxiv_2111_14090.SpatialOperator1D
public import Papers.arxiv_2111_14090.TwoLevelScheme

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Qualitative Memory Phenomena and 499-Node Benchmark Instantiation

Formalization under standard Lean axioms of the qualitative model comparison and benchmark
instantiation of Section 5 of Petr N. Vabishchevich, *"Numerical solution of the heat conduction
problem with memory"* (`arXiv:2111.14090v1`):

* Positivity preservation for the classical memoryless implicit scheme;
* Continuous-time damped sinusoidal oscillation and sign reversal for heat-flux memory (including
  strictly negative nodal temperatures at `t = 1 / 10` for `μ = 1, α = 10, N = 499` starting from
  strictly positive initial data) and discrete implicit sign reversal;
* Strictly overdamped non-oscillatory modal decay and discrete positivity preservation for
  heat-capacity memory;
* End-to-end joint instantiation of the continuous and discrete theories at `N = 499`,
  `h = 2 * 10⁻³`, `τ = 5 * 10⁻⁵`, `σ = 1`, `T = 1 / 10`, `α = β = 5`, and `μ = ν = 1`.

## Main declarations

* `Papers.arxiv_2111_14090.classical_implicit_nonneg_1D`,
  `Papers.arxiv_2111_14090.fluxMemory_sign_reversal_1D`,
  `Papers.arxiv_2111_14090.fluxMemory_499_negative_at_tenth`,
  `Papers.arxiv_2111_14090.implicit_fluxMemory_negative_value_1D`,
  `Papers.arxiv_2111_14090.capacityMemory_overdamped_no_oscillation`,
  `Papers.arxiv_2111_14090.capacityMemory_implicit_nonneg_1D`,
  `Papers.arxiv_2111_14090.vabishchevich_benchmark_499_instantiation`.

## Source correspondence

* Section 5 (`\label{s:5}`, `arxiv.tex` lines 483--538):
  * Model 1 (`\label{f-1}`, `arxiv.tex` lines 486, 490--495): `classical_implicit_nonneg_1D`.
  * Model 2 (`\label{f-3}`, `arxiv.tex` lines 504--520, including negative
    temperatures at `t = 0.1, α = 10, μ = 1`): `fluxMemory_sign_reversal_1D`,
    `fluxMemory_499_negative_at_tenth`, `implicit_fluxMemory_negative_value_1D`.
  * Model 3 (`\label{f-5}`, `arxiv.tex` lines 522--537):
    `capacityMemory_overdamped_no_oscillation`, `capacityMemory_implicit_nonneg_1D`.
  * Model 4 benchmark instantiation (`\label{f-2}`, `arxiv.tex` lines 483--502):
    `vabishchevich_benchmark_499_instantiation`.
    (Note: the figure image files `1`--`6` referenced by `\includegraphics` were omitted from the
    `arXiv:2111.14090v1` source archive; all model parameters and qualitative properties stated in
    the compiled text and captions are proved analytically above.)

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2111_14090

/-! ### 1. Classical Memoryless Positivity Preservation -/

section QualitativeMemoryPhenomena

private theorem nonneg_of_smul_add_dirichletLaplacian1DCLM_nonneg {N : ℕ} {c d : ℝ}
    (hc : 0 < c) (hd : 0 ≤ d) {y : GridSpace1D N}
    (hrhs : ∀ i : Fin N, 0 ≤ c * y i + d * (dirichletLaplacian1DCLM N y) i) :
    ∀ i : Fin N, 0 ≤ y i := by
  intro i
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun j : Fin N ↦ y j)
    ⟨i, Finset.mem_univ i⟩
  have hmin : ∀ j : Fin N, y i₀ ≤ y j := fun j ↦ hi₀_min j (Finset.mem_univ j)
  by_contra hneg
  push Not at hneg
  have hy₀ : y i₀ < 0 := (hmin i).trans_lt hneg
  have hext_ge : ∀ k : ℤ, y i₀ ≤ zeroExtendGrid1D y k := fun k ↦ by
    rw [zeroExtendGrid1D_def]; split_ifs <;> [exact hmin _; exact hy₀.le]
  have hstenc_nonneg : 0 ≤ zeroExtendGrid1D y ((i₀.1 : ℤ) + 2) -
      2 * zeroExtendGrid1D y ((i₀.1 : ℤ) + 1) + zeroExtendGrid1D y (i₀.1 : ℤ) := by
    rw [zeroExtendGrid1D_interior]; linarith [hext_ge ((i₀.1 : ℤ) + 2), hext_ge (i₀.1 : ℤ)]
  have hAy_nonpos : (dirichletLaplacian1DCLM N y) i₀ ≤ 0 := by
    rw [dirichletLaplacian1DCLM_apply_eq_stencil, centeredSecondDiff1DApply_def]
    have hpos : 0 < 1 / meshStep1D N ^ 2 := by have := meshStep1D_pos N; positivity
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hstenc_nonneg
  have hdAy : d * (dirichletLaplacian1DCLM N y) i₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hd hAy_nonpos
  linarith [hrhs i₀, mul_neg_of_pos_of_neg hc hy₀]

/-- **Discrete positivity preservation for classical memoryless heat conduction (`α = β = 0`,
`σ = 1`)**: for any grid size `N`, step size `τ > 0`, nonnegative initial profile `u₀ ≥ 0`, and
nonnegative forcing `φ ≥ 0`, every iterate `u n` of the purely implicit scheme stays pointwise
nonnegative on `[0, 1]`. -/
theorem classical_implicit_nonneg_1D {N m l : ℕ} {α μ : Fin m → ℝ} {β ν : Fin l → ℝ}
    (hα : ∀ k, α k = 0) (hβ : ∀ j, β j = 0) {τ : ℝ} (hτ : 0 < τ)
    {u₀ : GridSpace1D N} (hu₀ : ∀ i : Fin N, 0 ≤ u₀ i)
    {φ u : ℕ → GridSpace1D N} (hφ : ∀ n (i : Fin N), 0 ≤ φ n i)
    {v : Fin m → ℕ → GridSpace1D N} {w : Fin l → ℕ → GridSpace1D N}
    (hsol : IsTwoLevelSchemeSolution (dirichletLaplacian1DCLM N) α μ β ν τ 1 u₀ φ u v w) :
    ∀ (n : ℕ) (i : Fin N), 0 ≤ u n i := by
  intro n
  induction n with
  | zero => intro i; rw [hsol.init_u]; exact hu₀ i
  | succ n ih =>
    refine nonneg_of_smul_add_dirichletLaplacian1DCLM_nonneg one_pos hτ.le fun i ↦ ?_
    have heq := congrArg (fun z : GridSpace1D N ↦ z i) ((hsol.step n).eq_u_mul_tau hτ.ne')
    simp only [hα, hβ, zero_mul, mul_zero, Finset.sum_const_zero, zero_smul, add_zero, sub_zero,
      weightedState_one_weight, NumericalAnalysis.DiscreteL2Space.add_apply,
      NumericalAnalysis.DiscreteL2Space.sub_apply,
      NumericalAnalysis.DiscreteL2Space.smul_apply] at heq
    have hlin : 1 * u (n + 1) i + τ * (dirichletLaplacian1DCLM N (u (n + 1))) i =
        u n i + τ * φ n i := by
      rw [dirichletLaplacian1DCLM_apply] at heq ⊢; linarith
    rw [hlin]
    exact add_nonneg (ih i) (mul_nonneg hτ.le (hφ n i))

/-! ### 2. Modal ODE Helpers and Heat-Flux Memory Oscillations / Sign Reversal -/

private theorem smul_isGlobalSingleModeSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →L[ℝ] H} {α μ β ν : ℝ} {u₀ : H} {u v w : ℝ → H}
    (r : ℝ) (h : IsGlobalSingleModeSolution A α μ β ν u₀ 0 u v w) :
    IsGlobalSingleModeSolution A α μ β ν (r • u₀) 0
      (fun t ↦ r • u t) (fun t ↦ r • v t) (fun t ↦ r • w t) :=
  IsGlobalSingleModeSolution.of_hasDerivAt
    (fun t ↦ ((h.hasDerivAt_u t).const_smul r).congr_deriv (by
      simp only [Pi.zero_apply, smul_sub, smul_add, map_smul, smul_comm r, zero_sub]
      module))
    (fun t ↦ ((h.hasDerivAt_v t).const_smul r).congr_deriv
      (by simp only [smul_sub, smul_comm r]))
    (fun t ↦ ((h.hasDerivAt_w t).const_smul r).congr_deriv
      (by simp only [smul_sub, smul_comm r]))
    (by rw [h.init_u]) (by rw [h.init_v, smul_zero]) (by rw [h.init_w, smul_zero])

private theorem add_isGlobalSingleModeSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →L[ℝ] H} {α μ β ν : ℝ} {u₁₀ u₂₀ : H}
    {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ → H}
    (h₁ : IsGlobalSingleModeSolution A α μ β ν u₁₀ 0 u₁ v₁ w₁)
    (h₂ : IsGlobalSingleModeSolution A α μ β ν u₂₀ 0 u₂ v₂ w₂) :
    IsGlobalSingleModeSolution A α μ β ν (u₁₀ + u₂₀) 0
      (fun t ↦ u₁ t + u₂ t) (fun t ↦ v₁ t + v₂ t) (fun t ↦ w₁ t + w₂ t) :=
  IsGlobalSingleModeSolution.of_hasDerivAt
    (fun t ↦ ((h₁.hasDerivAt_u t).add (h₂.hasDerivAt_u t)).congr_deriv
      (by simp only [Pi.zero_apply, smul_add, map_add]; abel))
    (fun t ↦ ((h₁.hasDerivAt_v t).add (h₂.hasDerivAt_v t)).congr_deriv
      (by simp only [smul_add]; abel))
    (fun t ↦ ((h₁.hasDerivAt_w t).add (h₂.hasDerivAt_w t)).congr_deriv
      (by simp only [smul_add]; abel))
    (by rw [h₁.init_u, h₂.init_u])
    (by rw [h₁.init_v, h₂.init_v, add_zero])
    (by rw [h₁.init_w, h₂.init_w, add_zero])

private def twoExpAmp (a₁ a₂ γ₁ γ₂ t : ℝ) : ℝ :=
  a₁ * Real.exp (-γ₁ * t) + a₂ * Real.exp (-γ₂ * t)

private theorem twoExpAmp_ode {a₁ a₂ γ₁ γ₂ p q v₀ : ℝ}
    (hsum : a₁ + a₂ = 1) (hvel : -(γ₁ * a₁ + γ₂ * a₂) = v₀)
    (hr₁ : γ₁ ^ 2 - p * γ₁ + q = 0) (hr₂ : γ₂ ^ 2 - p * γ₂ + q = 0) :
    ContDiff ℝ 2 (twoExpAmp a₁ a₂ γ₁ γ₂) ∧
      twoExpAmp a₁ a₂ γ₁ γ₂ 0 = 1 ∧
      deriv (twoExpAmp a₁ a₂ γ₁ γ₂) 0 = v₀ ∧
      ∀ t, iteratedDeriv 2 (twoExpAmp a₁ a₂ γ₁ γ₂) t + p * deriv (twoExpAmp a₁ a₂ γ₁ γ₂) t +
        q * twoExpAmp a₁ a₂ γ₁ γ₂ t = 0 := by
  have hc_c2 : ContDiff ℝ 2 (twoExpAmp a₁ a₂ γ₁ γ₂) :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  have hdc : ∀ t, HasDerivAt (twoExpAmp a₁ a₂ γ₁ γ₂)
      (-γ₁ * a₁ * Real.exp (-γ₁ * t) - γ₂ * a₂ * Real.exp (-γ₂ * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ a₁ * Real.exp (-γ₁ * s)) (-γ₁ * a₁ * Real.exp (-γ₁ * t)) t :=
      ((((hasDerivAt_id' t).const_mul (-γ₁)).exp).const_mul a₁).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ a₂ * Real.exp (-γ₂ * s)) (-γ₂ * a₂ * Real.exp (-γ₂ * t)) t :=
      ((((hasDerivAt_id' t).const_mul (-γ₂)).exp).const_mul a₂).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by ring)
  have hd_eq : deriv (twoExpAmp a₁ a₂ γ₁ γ₂) =
      fun t ↦ -γ₁ * a₁ * Real.exp (-γ₁ * t) - γ₂ * a₂ * Real.exp (-γ₂ * t) :=
    funext fun t ↦ (hdc t).deriv
  have hd2c : ∀ t, HasDerivAt (deriv (twoExpAmp a₁ a₂ γ₁ γ₂))
      (γ₁ ^ 2 * a₁ * Real.exp (-γ₁ * t) + γ₂ ^ 2 * a₂ * Real.exp (-γ₂ * t)) t := fun t ↦ by
    rw [hd_eq]
    have h1 : HasDerivAt (fun s ↦ -γ₁ * a₁ * Real.exp (-γ₁ * s))
        (γ₁ ^ 2 * a₁ * Real.exp (-γ₁ * t)) t :=
      ((((hasDerivAt_id' t).const_mul (-γ₁)).exp).const_mul (-γ₁ * a₁)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ γ₂ * a₂ * Real.exp (-γ₂ * s))
        (-γ₂ ^ 2 * a₂ * Real.exp (-γ₂ * t)) t :=
      ((((hasDerivAt_id' t).const_mul (-γ₂)).exp).const_mul (γ₂ * a₂)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  refine ⟨hc_c2, by simp [twoExpAmp, hsum], ?_, fun t ↦ ?_⟩
  · rw [(hdc 0).deriv]; simp; linarith
  · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, (hd2c t).deriv,
      (hdc t).deriv]
    calc γ₁ ^ 2 * a₁ * Real.exp (-γ₁ * t) + γ₂ ^ 2 * a₂ * Real.exp (-γ₂ * t) +
          p * (-γ₁ * a₁ * Real.exp (-γ₁ * t) - γ₂ * a₂ * Real.exp (-γ₂ * t)) +
          q * twoExpAmp a₁ a₂ γ₁ γ₂ t
        = (γ₁ ^ 2 - p * γ₁ + q) * a₁ * Real.exp (-γ₁ * t) +
            (γ₂ ^ 2 - p * γ₂ + q) * a₂ * Real.exp (-γ₂ * t) := by dsimp [twoExpAmp]; ring
      _ = 0 := by rw [hr₁, hr₂]; ring

private def dampedSinAmp (γ ω κ t : ℝ) : ℝ :=
  Real.exp (-γ * t) * (Real.cos (ω * t) + κ * Real.sin (ω * t))

private theorem dampedSinAmp_ode {γ ω κ p q v₀ : ℝ}
    (hp : p = 2 * γ) (hq : q = γ ^ 2 + ω ^ 2) (hvel : -γ + κ * ω = v₀) :
    ContDiff ℝ 2 (dampedSinAmp γ ω κ) ∧
      dampedSinAmp γ ω κ 0 = 1 ∧
      deriv (dampedSinAmp γ ω κ) 0 = v₀ ∧
      ∀ t, iteratedDeriv 2 (dampedSinAmp γ ω κ) t + p * deriv (dampedSinAmp γ ω κ) t +
        q * dampedSinAmp γ ω κ t = 0 := by
  have hc_c2 : ContDiff ℝ 2 (dampedSinAmp γ ω κ) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).add
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  have htrig : ∀ (a b t : ℝ),
      HasDerivAt (fun s ↦ Real.exp (-γ * s) * (a * Real.cos (ω * s) + b * Real.sin (ω * s)))
        (Real.exp (-γ * t) *
          ((-γ * a + b * ω) * Real.cos (ω * t) + (-γ * b - a * ω) * Real.sin (ω * t))) t := by
    intro a b t
    have hexp : HasDerivAt (fun s ↦ Real.exp (-γ * s)) (Real.exp (-γ * t) * (-γ)) t :=
      (((hasDerivAt_id' t).const_mul (-γ)).exp).congr_deriv (by ring)
    have hcos : HasDerivAt (fun s ↦ a * Real.cos (ω * s)) (a * (-Real.sin (ω * t) * ω)) t :=
      ((((hasDerivAt_id' t).const_mul ω).cos).const_mul a).congr_deriv (by ring)
    have hsin : HasDerivAt (fun s ↦ b * Real.sin (ω * s)) (b * (Real.cos (ω * t) * ω)) t :=
      ((((hasDerivAt_id' t).const_mul ω).sin).const_mul b).congr_deriv (by ring)
    refine (hexp.mul (hcos.add hsin)).congr_deriv ?_
    simp only [Pi.add_apply]; ring
  have hdc : ∀ t, HasDerivAt (dampedSinAmp γ ω κ)
      (Real.exp (-γ * t) *
        ((-γ + κ * ω) * Real.cos (ω * t) + (-γ * κ - ω) * Real.sin (ω * t))) t := fun t ↦ by
    have h1 := htrig 1 κ t
    have hfn : (fun s ↦ Real.exp (-γ * s) * (1 * Real.cos (ω * s) + κ * Real.sin (ω * s))) =
        dampedSinAmp γ ω κ := funext fun s ↦ by dsimp only [dampedSinAmp]; ring
    rw [hfn] at h1
    exact h1.congr_deriv (by ring)
  have hd_eq : deriv (dampedSinAmp γ ω κ) = fun t ↦ Real.exp (-γ * t) *
      ((-γ + κ * ω) * Real.cos (ω * t) + (-γ * κ - ω) * Real.sin (ω * t)) :=
    funext fun t ↦ (hdc t).deriv
  have hd2c := fun t ↦ (htrig (-γ + κ * ω) (-γ * κ - ω) t)
  refine ⟨hc_c2, by simp [dampedSinAmp], ?_, fun t ↦ ?_⟩
  · rw [(hdc 0).deriv]; simp [hvel]
  · have hd2_val : iteratedDeriv 2 (dampedSinAmp γ ω κ) t = Real.exp (-γ * t) *
        (((-γ * (-γ + κ * ω) + (-γ * κ - ω) * ω) * Real.cos (ω * t)) +
          ((-γ * (-γ * κ - ω) - (-γ + κ * ω) * ω) * Real.sin (ω * t))) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd_eq,
        (hd2c t).deriv]
    rw [hd2_val, (hdc t).deriv, hp, hq]
    dsimp only [dampedSinAmp]; ring

private theorem lift_eigenvector_telegraph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →L[ℝ] H} {e : H} {lam : ℝ} (he : A e = lam • e)
    {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c) (hc0 : c 0 = 1) :
    ContDiff ℝ 2 (fun t ↦ c t • e) ∧
      (fun t ↦ c t • e) 0 = e ∧
      deriv (fun t ↦ c t • e) 0 = deriv c 0 • e ∧
      ∀ (a b t : ℝ),
        iteratedDeriv 2 (fun s ↦ c s • e) t +
            (a • (1 : H →L[ℝ] H) + A) (deriv (fun s ↦ c s • e) t) +
            b • A (c t • e) =
          (iteratedDeriv 2 c t + (a + lam) * deriv c t + b * lam * c t) • e := by
  have hu_c2 : ContDiff ℝ 2 (fun t ↦ c t • e) := hc.smul contDiff_const
  have hc1 : Differentiable ℝ c := hc.differentiable (by norm_num)
  have hdu : ∀ t, deriv (fun s ↦ c s • e) t = deriv c t • e := fun t ↦
    (((hc1 t).hasDerivAt).smul_const e).deriv
  have hdc1 : Differentiable ℝ (deriv c) := by
    have hc_nat : ContDiff ℝ (1 + 1 : ℕ) c := by simpa using hc
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hc_nat
    exact hc_nat.2.2.differentiable (by simp)
  have hd2u : ∀ t, iteratedDeriv 2 (fun s ↦ c s • e) t = iteratedDeriv 2 c t • e := fun t ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      funext hdu, (((hdc1 t).hasDerivAt).smul_const e).deriv,
      iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨hu_c2, by dsimp; rw [hc0, one_smul], hdu 0, fun a b t ↦ ?_⟩
  rw [hd2u t, hdu t, add_apply, smul_apply, one_apply_eq_self, map_smul, map_smul, he,
    smul_smul, smul_smul, smul_smul]
  module

private theorem fluxMemory_underdamped_mode_solution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H} {e : H} {lam α μ ν : ℝ}
    (he : A e = lam • e) (hdisc : (μ - lam) ^ 2 < 4 * α * lam) :
    let γ : ℝ := (μ + lam) / 2
    let ω : ℝ := Real.sqrt (4 * α * lam - (μ - lam) ^ 2) / 2
    let κ : ℝ := (μ - lam) / (2 * ω)
    0 < ω ∧
      ∀ u v w : ℝ → H,
        IsGlobalSingleModeSolution A α μ 0 ν e 0 u v w →
        ∀ t : ℝ, u t = dampedSinAmp γ ω κ t • e := by
  intro γ ω κ
  have hpos_rad : 0 < 4 * α * lam - (μ - lam) ^ 2 := sub_pos.mpr hdisc
  have hω_pos : 0 < ω := div_pos (Real.sqrt_pos.mpr hpos_rad) two_pos
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hω_sq : ω ^ 2 = (4 * α * lam - (μ - lam) ^ 2) / 4 := by
    dsimp only [ω]; rw [div_pow, Real.sq_sqrt hpos_rad.le]; norm_num
  have hκω : κ * ω = (μ - lam) / 2 := by dsimp only [κ]; field_simp
  obtain ⟨hc_c2, hc0, hdc0, hode⟩ := dampedSinAmp_ode (γ := γ) (ω := ω) (κ := κ)
    (p := μ + lam) (q := (μ + α) * lam) (v₀ := -lam)
    (by dsimp only [γ]; ring) (by rw [hω_sq]; dsimp only [γ]; ring)
    (by rw [hκω]; dsimp only [γ]; ring)
  obtain ⟨hu_c2, hu0, hdu0, hlift⟩ := lift_eigenvector_telegraph he hc_c2 hc0
  have hsol_lift : IsGlobalSingleModeSolution A α μ 0 ν e 0
      (fun t ↦ dampedSinAmp γ ω κ t • e)
      (expHistoryIntegral μ (fun t ↦ dampedSinAmp γ ω κ t • e))
      (expHistoryIntegral ν (fun t ↦ dampedSinAmp γ ω κ t • e)) := by
    refine isGlobalSingleModeSolution_of_fluxMemory_telegraph (differentiable_const 0)
      hu_c2 hu0 ?_ fun t ↦ ?_
    · rw [hdu0, hdc0, Pi.zero_apply, zero_sub, he, neg_smul]
    · rw [hlift μ (μ + α) t, hode t, zero_smul]
      have hd0 : deriv (0 : ℝ → H) t = 0 := deriv_const t (0 : H)
      rw [hd0, Pi.zero_apply, smul_zero, add_zero]
  exact ⟨hω_pos, fun u v w hsol t ↦ congrFun (hsol.unique hsol_lift).1 t⟩

private theorem fluxMemory_overdamped_mode_solution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H} {e : H} {lam α μ ν : ℝ}
    (he : A e = lam • e) (hdisc : 4 * α * lam < (μ - lam) ^ 2) :
    let s : ℝ := Real.sqrt ((μ - lam) ^ 2 - 4 * α * lam)
    let γ₁ : ℝ := (μ + lam - s) / 2
    let γ₂ : ℝ := (μ + lam + s) / 2
    0 < s ∧
      ∀ u v w : ℝ → H,
        IsGlobalSingleModeSolution A α μ 0 ν e 0 u v w →
        ∀ t : ℝ, u t = twoExpAmp ((γ₂ - lam) / s) ((lam - γ₁) / s) γ₁ γ₂ t • e := by
  intro s γ₁ γ₂
  have hpos_rad : 0 < (μ - lam) ^ 2 - 4 * α * lam := sub_pos.mpr hdisc
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos_rad
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = (μ - lam) ^ 2 - 4 * α * lam := Real.sq_sqrt hpos_rad.le
  obtain ⟨hc_c2, hc0, hdc0, hode⟩ := twoExpAmp_ode
    (a₁ := (γ₂ - lam) / s) (a₂ := (lam - γ₁) / s) (γ₁ := γ₁) (γ₂ := γ₂)
    (p := μ + lam) (q := (μ + α) * lam) (v₀ := -lam)
    (by dsimp only [γ₁, γ₂]; field_simp; ring)
    (by dsimp only [γ₁, γ₂]; field_simp; ring)
    (by dsimp only [γ₁]; calc
      ((μ + lam - s) / 2) ^ 2 - (μ + lam) * ((μ + lam - s) / 2) + (μ + α) * lam
          = (s ^ 2 - ((μ - lam) ^ 2 - 4 * α * lam)) / 4 := by ring
        _ = 0 := by rw [hs_sq]; ring)
    (by dsimp only [γ₂]; calc
      ((μ + lam + s) / 2) ^ 2 - (μ + lam) * ((μ + lam + s) / 2) + (μ + α) * lam
          = (s ^ 2 - ((μ - lam) ^ 2 - 4 * α * lam)) / 4 := by ring
        _ = 0 := by rw [hs_sq]; ring)
  obtain ⟨hu_c2, hu0, hdu0, hlift⟩ := lift_eigenvector_telegraph he hc_c2 hc0
  let u_m : ℝ → H := fun t ↦ twoExpAmp ((γ₂ - lam) / s) ((lam - γ₁) / s) γ₁ γ₂ t • e
  have hsol_lift : IsGlobalSingleModeSolution A α μ 0 ν e 0 u_m
      (expHistoryIntegral μ u_m) (expHistoryIntegral ν u_m) := by
    refine isGlobalSingleModeSolution_of_fluxMemory_telegraph (differentiable_const 0)
      hu_c2 hu0 ?_ fun t ↦ ?_
    · rw [hdu0, hdc0, Pi.zero_apply, zero_sub, he, neg_smul]
    · dsimp only [u_m]; rw [hlift μ (μ + α) t, hode t, zero_smul]
      have hd0 : deriv (0 : ℝ → H) t = 0 := deriv_const t (0 : H)
      rw [hd0, Pi.zero_apply, smul_zero, add_zero]
  exact ⟨hs_pos, fun u v w hsol t ↦ congrFun (hsol.unique hsol_lift).1 t⟩

/-- **Continuous-time oscillatory sign-reversal theorem for heat-flux memory (`β = 0`)**:
for the strictly positive fundamental mode `u₀ = gridSineMode1D N ⟨0, hN⟩` (`∀ i, 0 < u₀ i`),
whenever `(μ - λ₀) ^ 2 < 4 * α * λ₀`, the unique global solution is a damped sinusoid with
frequency `ω > 0` that becomes strictly negative simultaneously at every interior grid node at
`t = π / ω > 0` and alternates sign infinitely often at `t_m = m π / ω`. -/
theorem fluxMemory_sign_reversal_1D {N : ℕ} (hN : 1 ≤ N) {α μ ν : ℝ}
    (hdisc : (μ - dirichletEigenvalue1D N ⟨0, hN⟩) ^ 2 <
      4 * α * dirichletEigenvalue1D N ⟨0, hN⟩) :
    let u₀ : GridSpace1D N := gridSineMode1D N ⟨0, hN⟩
    let lam : ℝ := dirichletEigenvalue1D N ⟨0, hN⟩
    let γ : ℝ := (μ + lam) / 2
    let ω : ℝ := Real.sqrt (4 * α * lam - (μ - lam) ^ 2) / 2
    let κ : ℝ := (μ - lam) / (2 * ω)
    (∀ i : Fin N, 0 < u₀ i) ∧ 0 < ω ∧
      ∀ u v w : ℝ → GridSpace1D N,
        IsGlobalSingleModeSolution (dirichletLaplacian1DCLM N) α μ 0 ν u₀ 0 u v w →
        (∀ t : ℝ, u t = (Real.exp (-γ * t) * (Real.cos (ω * t) + κ * Real.sin (ω * t))) • u₀) ∧
        0 < Real.pi / ω ∧
        (∀ i : Fin N, u (Real.pi / ω) i < 0) ∧
        ∀ m : ℕ, ∀ i : Fin N,
          0 < u (((2 * (m : ℝ)) * Real.pi) / ω) i ∧
          u (((2 * (m : ℝ) + 1) * Real.pi) / ω) i < 0 := by
  intro u₀ lam γ ω κ
  obtain ⟨hω_pos, hmode⟩ := fluxMemory_underdamped_mode_solution
    (A := dirichletLaplacian1DCLM N) (ν := ν)
    (dirichletLaplacian1DCLM_eigenmode N ⟨0, hN⟩) hdisc
  have hu₀_pos : ∀ i : Fin N, 0 < u₀ i := gridSineMode1D_zero_pos hN
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  refine ⟨hu₀_pos, hω_pos, fun u v w hsol ↦ ?_⟩
  have hu_eq : ∀ t : ℝ,
      u t = (Real.exp (-γ * t) * (Real.cos (ω * t) + κ * Real.sin (ω * t))) • u₀ :=
    fun t ↦ hmode u v w hsol t
  refine ⟨hu_eq, div_pos Real.pi_pos hω_pos, fun i ↦ ?_, fun m i ↦ ⟨?_, ?_⟩⟩
  · rw [hu_eq (Real.pi / ω), NumericalAnalysis.DiscreteL2Space.smul_apply,
      mul_div_cancel₀ _ hω_ne, Real.cos_pi, Real.sin_pi, mul_zero, add_zero, mul_neg_one]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (hu₀_pos i)
  · have harg : ω * (((2 * (m : ℝ)) * Real.pi) / ω) = ((2 * m : ℕ) : ℝ) * Real.pi := by
      push_cast; field_simp
    have heven : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hu_eq, NumericalAnalysis.DiscreteL2Space.smul_apply, harg, Real.cos_nat_mul_pi,
      Real.sin_nat_mul_pi, heven, mul_zero, add_zero, mul_one]
    exact mul_pos (Real.exp_pos _) (hu₀_pos i)
  · have harg : ω * (((2 * (m : ℝ) + 1) * Real.pi) / ω) = ((2 * m + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; field_simp
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    rw [hu_eq, NumericalAnalysis.DiscreteL2Space.smul_apply, harg, Real.cos_nat_mul_pi,
      Real.sin_nat_mul_pi, hodd, mul_zero, add_zero, mul_neg_one]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (hu₀_pos i)

private theorem exp_neg_le_of_mul_neg {z : ℝ} {n : ℕ} (h : (n : ℝ) ≤ z) :
    Real.exp (-z) ≤ (0.37 : ℝ) ^ n := by
  have h1 : Real.exp (-z) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
    rw [← Real.exp_nat_mul, mul_neg_one]
  exact h1.trans (h2 ▸ pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_neg_one_lt_d9.le.trans (by norm_num)) n)

private theorem pow_le_exp_neg_of_le_mul {z : ℝ} {n : ℕ} (h : z ≤ (n : ℝ)) :
    (0.367 : ℝ) ^ n ≤ Real.exp (-z) := by
  have h1 : Real.exp (-(n : ℝ)) ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
    rw [← Real.exp_nat_mul, mul_neg_one]
  exact (pow_le_pow_left₀ (by norm_num)
    ((by norm_num : (0.367 : ℝ) ≤ 0.36787944116).trans Real.exp_neg_one_gt_d9.le) n).trans
    (h2 ▸ h1)

private theorem dirichletEigenvalue1D_499_enclosure (k : Fin 499) {s_lo a_hi l_lo l_hi : ℝ}
    (h_alo : 0 < s_lo)
    (h_sin_lo : s_lo < ((k.1 + 1 : ℝ) * Real.pi) / 1000 - a_hi ^ 3 / 6)
    (h_ahi : ((k.1 + 1 : ℝ) * Real.pi) / 1000 < a_hi)
    (h_llo : l_lo ≤ 1000000 * s_lo ^ 2) (h_lhi : 1000000 * a_hi ^ 2 ≤ l_hi) :
    l_lo < dirichletEigenvalue1D 499 k ∧ dirichletEigenvalue1D 499 k < l_hi := by
  have h4h2 : (4 : ℝ) / meshStep1D 499 ^ 2 = 1000000 := by rw [meshStep1D_def]; norm_num
  let a : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((499 : ℝ) + 1))
  have ha_eq : a = ((k.1 + 1 : ℝ) * Real.pi) / 1000 := by dsimp only [a]; norm_num
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha_lt : a < a_hi := ha_eq ▸ h_ahi
  have hsin_lo : s_lo < Real.sin a := by
    have hc := Real.sin_gt_sub_cube ha_pos
    have ha3 : a ^ 3 < a_hi ^ 3 := pow_lt_pow_left₀ ha_lt ha_pos.le (by omega)
    rw [← ha_eq] at h_sin_lo
    linarith
  have hsin_hi : Real.sin a < a_hi := (Real.sin_lt ha_pos).trans ha_lt
  have hsq_lo : s_lo ^ 2 < Real.sin a ^ 2 := pow_lt_pow_left₀ hsin_lo h_alo.le (by omega)
  have hsq_hi : Real.sin a ^ 2 < a_hi ^ 2 :=
    pow_lt_pow_left₀ hsin_hi (h_alo.trans hsin_lo).le (by omega)
  rw [dirichletEigenvalue1D_eq_four_sin_sq, h4h2]
  change l_lo < 1000000 * Real.sin a ^ 2 ∧ 1000000 * Real.sin a ^ 2 < l_hi
  exact ⟨by linarith, by linarith⟩

private theorem mode0_amp_bound {lam₀ : ℝ} (hlo : (9.86 : ℝ) < lam₀) (hhi : lam₀ < 9.88) :
    let γ₀ := (1 + lam₀) / 2
    let ω₀ := Real.sqrt (4 * 10 * lam₀ - (1 - lam₀) ^ 2) / 2
    let κ₀ := (1 - lam₀) / (2 * ω₀)
    5 * dampedSinAmp γ₀ ω₀ κ₀ (1 / 10) < (0.785 : ℝ) := by
  intro γ₀ ω₀ κ₀
  have hd_lo : (17.7 : ℝ) ^ 2 < 4 * 10 * lam₀ - (1 - lam₀) ^ 2 := by nlinarith
  have hd_hi : 4 * 10 * lam₀ - (1 - lam₀) ^ 2 < (17.9 : ℝ) ^ 2 := by nlinarith
  have h2ω_lo : (17.7 : ℝ) < 2 * ω₀ := by
    dsimp only [ω₀]; linarith [(Real.lt_sqrt (by norm_num)).mpr hd_lo]
  have h2ω_hi : 2 * ω₀ < (17.9 : ℝ) := by
    dsimp only [ω₀]; linarith [(Real.sqrt_lt' (by norm_num)).mpr hd_hi]
  let x₀ := ω₀ * (1 / 10)
  have hx₀_lo : (0.885 : ℝ) < x₀ := by dsimp only [x₀]; linarith
  have hx₀_hi : x₀ < (0.895 : ℝ) := by dsimp only [x₀]; linarith
  have hsin_half : (0.427 : ℝ) < Real.sin (x₀ / 2) := by
    have hc := Real.sin_gt_sub_cube (by linarith : 0 < x₀ / 2)
    have hx3 : (x₀ / 2) ^ 3 < (0.448 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
    linarith
  have hcos_hi : Real.cos x₀ < (0.636 : ℝ) := by
    have hid := Real.sin_sq_eq_half_sub (x₀ / 2)
    rw [show 2 * (x₀ / 2) = x₀ by ring] at hid
    have hsq : (0.427 : ℝ) ^ 2 < Real.sin (x₀ / 2) ^ 2 :=
      pow_lt_pow_left₀ hsin_half (by norm_num) (by omega)
    linarith
  have hsin_lo : (0.765 : ℝ) < Real.sin x₀ := by
    have hc := Real.sin_gt_sub_cube (by linarith : 0 < x₀)
    have hx3 : x₀ ^ 3 < (0.895 : ℝ) ^ 3 := pow_lt_pow_left₀ hx₀_hi (by linarith) (by omega)
    linarith
  have hκ_hi : κ₀ < (-0.494 : ℝ) := by
    dsimp only [κ₀]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hbr_hi : Real.cos x₀ + κ₀ * Real.sin x₀ < (0.259 : ℝ) := by
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    nlinarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < x₀)
      (by linarith : x₀ < Real.pi)]
  have hexp_hi : Real.exp (-γ₀ * (1 / 10)) ≤ (0.6066 : ℝ) := by
    have hz : (0.5 : ℝ) ≤ γ₀ * (1 / 10) := by dsimp only [γ₀]; linarith
    have hmon : Real.exp (-(γ₀ * (1 / 10))) ≤ Real.exp (-(1 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsq : Real.exp (-(1 / 2 : ℝ)) ^ 2 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlt : Real.exp (-(1 / 2 : ℝ)) < (0.6066 : ℝ) := by
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ)), Real.exp_neg_one_lt_d9, hsq]
    rw [show -γ₀ * (1 / 10) = -(γ₀ * (1 / 10)) by ring]
    exact hmon.trans hlt.le
  dsimp only [dampedSinAmp, x₀]
  rcases le_or_gt (Real.cos (ω₀ * (1 / 10)) + κ₀ * Real.sin (ω₀ * (1 / 10))) 0 with hle | hgt
  · linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg (-γ₀ * (1 / 10))) hle]
  · nlinarith [Real.exp_pos (-γ₀ * (1 / 10))]

private theorem mode1_amp_bound {lam₁ : ℝ} (hlo : (39.47 : ℝ) < lam₁) (hhi : lam₁ < 39.48) :
    let γ₁ := (1 + lam₁) / 2
    let ω₁ := Real.sqrt (4 * 10 * lam₁ - (1 - lam₁) ^ 2) / 2
    let κ₁ := (1 - lam₁) / (2 * ω₁)
    dampedSinAmp γ₁ ω₁ κ₁ (1 / 10) < (-0.11 : ℝ) := by
  intro γ₁ ω₁ κ₁
  have hd_lo : (9.9 : ℝ) ^ 2 < 4 * 10 * lam₁ - (1 - lam₁) ^ 2 := by nlinarith
  have hd_hi : 4 * 10 * lam₁ - (1 - lam₁) ^ 2 < (10 : ℝ) ^ 2 := by nlinarith
  have h2ω_lo : (9.9 : ℝ) < 2 * ω₁ := by
    have hs := (Real.lt_sqrt (by norm_num)).mpr hd_lo
    dsimp only [ω₁]; linarith
  have h2ω_hi : 2 * ω₁ < (10 : ℝ) := by
    have hs : Real.sqrt (4 * 10 * lam₁ - (1 - lam₁) ^ 2) < 10 :=
      (Real.sqrt_lt' (by norm_num)).mpr hd_hi
    have hmul : 2 * ω₁ = Real.sqrt (4 * 10 * lam₁ - (1 - lam₁) ^ 2) := by
      dsimp only [ω₁]; ring
    linarith
  let x₁ := ω₁ * (1 / 10)
  have hx₁_lo : (0.495 : ℝ) < x₁ := by dsimp only [x₁]; linarith
  have hx₁_hi : x₁ < (0.5 : ℝ) := by dsimp only [x₁]; linarith
  have hsin_lo : (0.474 : ℝ) < Real.sin x₁ := by
    have hc := Real.sin_gt_sub_cube (by linarith : 0 < x₁)
    have hx3 : x₁ ^ 3 < (0.5 : ℝ) ^ 3 := pow_lt_pow_left₀ hx₁_hi (by linarith) (by omega)
    linarith
  have hκ_hi : κ₁ < (-3.847 : ℝ) := by
    dsimp only [κ₁]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hbr_hi : Real.cos x₁ + κ₁ * Real.sin x₁ < (-0.823 : ℝ) := by
    have hcos_le := Real.cos_le_one x₁
    nlinarith
  have hexp_lo : (0.131 : ℝ) ≤ Real.exp (-γ₁ * (1 / 10)) := by
    have hz : γ₁ * (1 / 10) ≤ (2.024 : ℝ) := by dsimp only [γ₁]; linarith
    have hsq : (0.367 : ℝ) ^ 2 ≤ Real.exp (-2) :=
      pow_le_exp_neg_of_le_mul (z := 2) (n := 2) (by norm_num)
    have htail : (0.976 : ℝ) ≤ Real.exp (-0.024) := by
      linarith [Real.add_one_le_exp (-0.024 : ℝ)]
    have hsplit : Real.exp (-(2.024 : ℝ)) = Real.exp (-2) * Real.exp (-0.024) := by
      rw [← Real.exp_add]; ring_nf
    have hlo : (0.131 : ℝ) ≤ Real.exp (-(2.024 : ℝ)) := by
      rw [hsplit]
      nlinarith [Real.exp_pos (-2 : ℝ), Real.exp_pos (-0.024 : ℝ)]
    have hmon : Real.exp (-(2.024 : ℝ)) ≤ Real.exp (-(γ₁ * (1 / 10))) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [show -γ₁ * (1 / 10) = -(γ₁ * (1 / 10)) by ring]
    exact hlo.trans hmon
  have hsin_half : (0.244 : ℝ) < Real.sin (x₁ / 2) := by
    have hc := Real.sin_gt_sub_cube (by linarith : 0 < x₁ / 2)
    have hx3 : (x₁ / 2) ^ 3 < (0.25 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
    linarith
  have hcos_hi : Real.cos x₁ < (0.881 : ℝ) := by
    have hid := Real.sin_sq_eq_half_sub (x₁ / 2)
    rw [show 2 * (x₁ / 2) = x₁ by ring] at hid
    have hsq : (0.244 : ℝ) ^ 2 < Real.sin (x₁ / 2) ^ 2 :=
      pow_lt_pow_left₀ hsin_half (by norm_num) (by omega)
    linarith
  have hbr_hi' : Real.cos x₁ + κ₁ * Real.sin x₁ < (-0.942 : ℝ) := by nlinarith
  dsimp only [dampedSinAmp]; nlinarith [Real.exp_pos (-γ₁ * (1 / 10))]

private theorem mode2_amp_neg {lam₂ : ℝ} (hlo : (88.8 : ℝ) < lam₂) (hhi : lam₂ < 88.9) :
    let sq₂ := Real.sqrt ((1 - lam₂) ^ 2 - 4 * 10 * lam₂)
    let g₁ := (1 + lam₂ - sq₂) / 2
    let g₂ := (1 + lam₂ + sq₂) / 2
    twoExpAmp ((g₂ - lam₂) / sq₂) ((lam₂ - g₁) / sq₂) g₁ g₂ (1 / 10) < 0 := by
  intro sq₂ g₁ g₂
  have hd_lo : (64 : ℝ) ^ 2 < (1 - lam₂) ^ 2 - 4 * 10 * lam₂ := by nlinarith
  have hd_hi : (1 - lam₂) ^ 2 - 4 * 10 * lam₂ < (65 : ℝ) ^ 2 := by nlinarith
  have hsq_lo : (64 : ℝ) < sq₂ := (Real.lt_sqrt (by norm_num)).mpr hd_lo
  have hsq_hi : sq₂ < (65 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr hd_hi
  have hg₁_hi : g₁ < 13 := by dsimp only [g₁]; linarith
  have hg₂_lo : 76 < g₂ := by dsimp only [g₂]; linarith
  have hg₂_hi : g₂ < 77.5 := by dsimp only [g₂]; linarith
  have ha₁_hi : (g₂ - lam₂) / sq₂ < (-0.17 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have ha₂_hi : (lam₂ - g₁) / sq₂ < (1.21 : ℝ) := by
    have hg₁_lo : 12 < g₁ := by dsimp only [g₁]; linarith
    have hnum : lam₂ - g₁ < 1.21 * sq₂ := by linarith
    exact (div_lt_iff₀ (by linarith)).mpr hnum
  have hexp₁_lo : (0.25 : ℝ) ≤ Real.exp (-g₁ * (1 / 10)) := by
    have h1 : (0.367 : ℝ) ^ 1 ≤ Real.exp (-1) :=
      pow_le_exp_neg_of_le_mul (z := 1) (n := 1) (by norm_num)
    have htail : (0.7 : ℝ) ≤ Real.exp (-0.3) := by linarith [Real.add_one_le_exp (-0.3 : ℝ)]
    have hsplit : Real.exp (-(1.3 : ℝ)) = Real.exp (-1) * Real.exp (-0.3) := by
      rw [← Real.exp_add]; ring_nf
    have hlow : (0.25 : ℝ) ≤ Real.exp (-(1.3 : ℝ)) := by
      rw [hsplit]; nlinarith [Real.exp_pos (-1 : ℝ), Real.exp_pos (-0.3 : ℝ)]
    have hmon : Real.exp (-(1.3 : ℝ)) ≤ Real.exp (-(g₁ * (1 / 10))) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [show -g₁ * (1 / 10) = -(g₁ * (1 / 10)) by ring]
    exact hlow.trans hmon
  have hexp₂_hi : Real.exp (-g₂ * (1 / 10)) ≤ (0.002 : ℝ) := by
    have h7 := exp_neg_le_of_mul_neg (z := g₂ * (1 / 10)) (n := 7) (by linarith)
    rw [show -g₂ * (1 / 10) = -(g₂ * (1 / 10)) by ring]
    exact h7.trans (by norm_num)
  have ha₂_pos : 0 < (lam₂ - g₁) / sq₂ := div_pos (by linarith) (by linarith)
  dsimp only [twoExpAmp]
  nlinarith [Real.exp_pos (-g₂ * (1 / 10))]

/-- **Concrete negative temperature at `t = 1 / 10`, `α = 10`, `μ = 1` on the 499-node 1D grid**:
on `GridSpace1D 499`, the positive three-mode profile `u₀ = 5 • e₀ + 4 • e₁ + e₂` satisfies
`0 < u₀ i` at **every** interior node `i : Fin 499`, both leading modes `k = 0, 1` lie in the
underdamped oscillatory regime `(1 - λ_k) ^ 2 < 40 * λ_k`, and the unique global heat-flux memory
(`β = 0`) solution at `μ = 1, α = 10` satisfies `u (1 / 10) ⟨0, _⟩ < 0` at `t = 1 / 10`. -/
theorem fluxMemory_499_negative_at_tenth (ν : ℝ) :
    let e₀ : GridSpace1D 499 := gridSineMode1D 499 ⟨0, by omega⟩
    let e₁ : GridSpace1D 499 := gridSineMode1D 499 ⟨1, by omega⟩
    let e₂ : GridSpace1D 499 := gridSineMode1D 499 ⟨2, by omega⟩
    let u₀ : GridSpace1D 499 := (5 : ℝ) • e₀ + (4 : ℝ) • e₁ + e₂
    (∀ i : Fin 499, 0 < u₀ i) ∧
      (1 - dirichletEigenvalue1D 499 ⟨0, by omega⟩) ^ 2 <
        4 * 10 * dirichletEigenvalue1D 499 ⟨0, by omega⟩ ∧
      (1 - dirichletEigenvalue1D 499 ⟨1, by omega⟩) ^ 2 <
        4 * 10 * dirichletEigenvalue1D 499 ⟨1, by omega⟩ ∧
      ∀ u v w : ℝ → GridSpace1D 499,
        IsGlobalSingleModeSolution (dirichletLaplacian1DCLM 499) 10 1 0 ν u₀ 0 u v w →
        u (1 / 10) ⟨0, by omega⟩ < 0 := by
  intro e₀ e₁ e₂ u₀
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hu₀_pos : ∀ i : Fin 499, 0 < u₀ i := fun i ↦ by
    let θ : ℝ := (((i.1 + 1 : ℕ) : ℝ) * Real.pi) / ((499 : ℝ) + 1)
    have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
    have hθ_lt : θ < Real.pi := by
      dsimp only [θ]; rw [div_lt_iff₀ (by positivity)]
      have hi : ((i.1 + 1 : ℕ) : ℝ) < (499 : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
      nlinarith
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hcos_gt : -1 < Real.cos θ := by
      have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos.le le_rfl hθ_lt
      rwa [Real.cos_pi] at hc
    have he₀_i : e₀ i = Real.sin θ := by
      change Matrix.discreteSineMode 499 ⟨0, _⟩ i = Real.sin θ
      rw [Matrix.discreteSineMode_apply]; dsimp only [θ]; congr 1; push_cast; ring
    have he₁_i : e₁ i = Real.sin (2 * θ) := by
      change Matrix.discreteSineMode 499 ⟨1, _⟩ i = Real.sin (2 * θ)
      rw [Matrix.discreteSineMode_apply]; dsimp only [θ]; congr 1; push_cast; ring
    have he₂_i : e₂ i = Real.sin (3 * θ) := by
      change Matrix.discreteSineMode 499 ⟨2, _⟩ i = Real.sin (3 * θ)
      rw [Matrix.discreteSineMode_apply]; dsimp only [θ]; congr 1; push_cast; ring
    have htrig : 5 * Real.sin θ + 4 * Real.sin (2 * θ) + Real.sin (3 * θ) =
        4 * Real.sin θ * (1 + Real.cos θ) ^ 2 := by
      rw [show (3 : ℝ) * θ = 2 * θ + θ by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
      ring
    change 5 * e₀ i + 4 * e₁ i + e₂ i > 0
    rw [he₀_i, he₁_i, he₂_i, htrig]
    have h1cos : 0 < 1 + Real.cos θ := by linarith
    positivity
  let lam₀ := dirichletEigenvalue1D 499 ⟨0, by omega⟩
  let lam₁ := dirichletEigenvalue1D 499 ⟨1, by omega⟩
  let lam₂ := dirichletEigenvalue1D 499 ⟨2, by omega⟩
  have hlam₀_bounds : (9.86 : ℝ) < lam₀ ∧ lam₀ < 9.88 :=
    dirichletEigenvalue1D_499_enclosure ⟨0, by omega⟩ (s_lo := 0.0031414) (a_hi := 0.0031416)
      (by norm_num) (by simp only [Nat.cast_zero]; linarith)
      (by simp only [Nat.cast_zero]; linarith) (by norm_num) (by norm_num)
  have hlam₁_bounds : (39.47 : ℝ) < lam₁ ∧ lam₁ < 39.48 :=
    dirichletEigenvalue1D_499_enclosure ⟨1, by omega⟩ (s_lo := 0.0062829) (a_hi := 0.0062832)
      (by norm_num) (by simp only [Nat.cast_one]; linarith)
      (by simp only [Nat.cast_one]; linarith) (by norm_num) (by norm_num)
  have hlam₂_bounds : (88.8 : ℝ) < lam₂ ∧ lam₂ < 88.9 :=
    dirichletEigenvalue1D_499_enclosure ⟨2, by omega⟩ (s_lo := 0.0094243) (a_hi := 0.0094248)
      (by norm_num) (by simp only [Nat.cast_ofNat]; linarith)
      (by simp only [Nat.cast_ofNat]; linarith) (by norm_num) (by norm_num)
  have hdisc₀ : (1 - lam₀) ^ 2 < 4 * 10 * lam₀ := by nlinarith [hlam₀_bounds.1, hlam₀_bounds.2]
  have hdisc₁ : (1 - lam₁) ^ 2 < 4 * 10 * lam₁ := by nlinarith [hlam₁_bounds.1, hlam₁_bounds.2]
  have hdisc₂ : 4 * 10 * lam₂ < (1 - lam₂) ^ 2 := by nlinarith [hlam₂_bounds.1, hlam₂_bounds.2]
  refine ⟨hu₀_pos, hdisc₀, hdisc₁, fun u v w hsol ↦ ?_⟩
  obtain ⟨s₀, v₀, w₀, hs₀⟩ := exists_isGlobalSingleModeSolution
    (dirichletLaplacian1DCLM 499) 10 1 0 ν e₀ (continuous_const : Continuous (0 : ℝ → _))
  obtain ⟨s₁, v₁, w₁, hs₁⟩ := exists_isGlobalSingleModeSolution
    (dirichletLaplacian1DCLM 499) 10 1 0 ν e₁ (continuous_const : Continuous (0 : ℝ → _))
  obtain ⟨s₂, v₂, w₂, hs₂⟩ := exists_isGlobalSingleModeSolution
    (dirichletLaplacian1DCLM 499) 10 1 0 ν e₂ (continuous_const : Continuous (0 : ℝ → _))
  have hsum_sol := add_isGlobalSingleModeSolution
    (add_isGlobalSingleModeSolution (smul_isGlobalSingleModeSolution 5 hs₀)
      (smul_isGlobalSingleModeSolution 4 hs₁)) hs₂
  have hu_decomp : u (1 / 10) = (5 : ℝ) • s₀ (1 / 10) + (4 : ℝ) • s₁ (1 / 10) + s₂ (1 / 10) :=
    congrFun (hsol.unique hsum_sol).1 (1 / 10)
  obtain ⟨_, hm₀⟩ := fluxMemory_underdamped_mode_solution (ν := ν)
    (dirichletLaplacian1DCLM_eigenmode 499 ⟨0, by omega⟩) hdisc₀
  obtain ⟨_, hm₁⟩ := fluxMemory_underdamped_mode_solution (ν := ν)
    (dirichletLaplacian1DCLM_eigenmode 499 ⟨1, by omega⟩) hdisc₁
  obtain ⟨_, hm₂⟩ := fluxMemory_overdamped_mode_solution (ν := ν)
    (dirichletLaplacian1DCLM_eigenmode 499 ⟨2, by omega⟩) hdisc₂
  let γ₀ := (1 + lam₀) / 2
  let ω₀ := Real.sqrt (4 * 10 * lam₀ - (1 - lam₀) ^ 2) / 2
  let κ₀ := (1 - lam₀) / (2 * ω₀)
  let c₀ := dampedSinAmp γ₀ ω₀ κ₀ (1 / 10)
  let γ₁ := (1 + lam₁) / 2
  let ω₁ := Real.sqrt (4 * 10 * lam₁ - (1 - lam₁) ^ 2) / 2
  let κ₁ := (1 - lam₁) / (2 * ω₁)
  let c₁ := dampedSinAmp γ₁ ω₁ κ₁ (1 / 10)
  let sq₂ := Real.sqrt ((1 - lam₂) ^ 2 - 4 * 10 * lam₂)
  let g₁ := (1 + lam₂ - sq₂) / 2
  let g₂ := (1 + lam₂ + sq₂) / 2
  let c₂ := twoExpAmp ((g₂ - lam₂) / sq₂) ((lam₂ - g₁) / sq₂) g₁ g₂ (1 / 10)
  have hc₀_hi : 5 * c₀ < (0.785 : ℝ) := mode0_amp_bound hlam₀_bounds.1 hlam₀_bounds.2
  have hc₁_hi : c₁ < (-0.11 : ℝ) := mode1_amp_bound hlam₁_bounds.1 hlam₁_bounds.2
  have hc₂_neg : c₂ < 0 := mode2_amp_neg hlam₂_bounds.1 hlam₂_bounds.2
  let θ₀ : ℝ := Real.pi / 500
  have hθ₀_pos : 0 < θ₀ := by dsimp only [θ₀]; positivity
  have hθ₀_hi : θ₀ < (0.0063 : ℝ) := by dsimp only [θ₀]; linarith
  have hsin_θ₀_pos : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [hpi_lo])
  have hsin_3θ₀_pos : 0 < Real.sin (3 * θ₀) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hpi_lo])
  have hcos_θ₀_lo : (0.999 : ℝ) < Real.cos θ₀ := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := θ₀)
    have hsq : θ₀ ^ 2 < (0.0063 : ℝ) ^ 2 := pow_lt_pow_left₀ hθ₀_hi hθ₀_pos.le (by omega)
    linarith
  have hs₀_eq : s₀ (1 / 10) ⟨0, by omega⟩ = c₀ * Real.sin θ₀ := by
    rw [hm₀ s₀ v₀ w₀ hs₀ (1 / 10), NumericalAnalysis.DiscreteL2Space.smul_apply]
    congr 1; change Matrix.discreteSineMode 499 ⟨0, _⟩ ⟨0, _⟩ = Real.sin θ₀
    rw [Matrix.discreteSineMode_apply]; dsimp only [θ₀]; congr 1; norm_num
  have hs₁_eq : s₁ (1 / 10) ⟨0, by omega⟩ = c₁ * (2 * Real.sin θ₀ * Real.cos θ₀) := by
    rw [hm₁ s₁ v₁ w₁ hs₁ (1 / 10), NumericalAnalysis.DiscreteL2Space.smul_apply,
      ← Real.sin_two_mul]
    congr 1; change Matrix.discreteSineMode 499 ⟨1, _⟩ ⟨0, _⟩ = Real.sin (2 * θ₀)
    rw [Matrix.discreteSineMode_apply]; dsimp only [θ₀]; congr 1; norm_num; ring
  have hs₂_eq : s₂ (1 / 10) ⟨0, by omega⟩ = c₂ * Real.sin (3 * θ₀) := by
    rw [hm₂ s₂ v₂ w₂ hs₂ (1 / 10), NumericalAnalysis.DiscreteL2Space.smul_apply]
    congr 1; change Matrix.discreteSineMode 499 ⟨2, _⟩ ⟨0, _⟩ = Real.sin (3 * θ₀)
    rw [Matrix.discreteSineMode_apply]; dsimp only [θ₀]; congr 1; norm_num; ring
  rw [congrArg (fun z : GridSpace1D 499 ↦ z ⟨0, by omega⟩) hu_decomp]
  simp only [NumericalAnalysis.DiscreteL2Space.add_apply,
    NumericalAnalysis.DiscreteL2Space.smul_apply, hs₀_eq, hs₁_eq, hs₂_eq]
  have h58 : 5 * c₀ + 8 * Real.cos θ₀ * c₁ < 0 := by nlinarith
  have hmain : (5 * c₀ + 8 * Real.cos θ₀ * c₁) * Real.sin θ₀ < 0 :=
    mul_neg_of_neg_of_pos h58 hsin_θ₀_pos
  have htail : c₂ * Real.sin (3 * θ₀) < 0 := mul_neg_of_neg_of_pos hc₂_neg hsin_3θ₀_pos
  linarith

/-- **Discrete purely implicit (`σ = 1`) negative-value theorem for heat-flux memory (`β = 0`)**:
starting from the strictly positive fundamental sine mode `u₀ = gridSineMode1D N ⟨0, hN⟩`
(`∀ i : Fin N, 0 < u₀ i`), whenever `(1 + μ * τ) ^ 2 < τ ^ 2 * α * λ₀` (large `α`), the unique
discrete solution `(u, v, w)` of the `σ = 1` two-level scheme produces **strictly negative nodal
temperatures at every interior grid node** at step `n = 2` (`∀ i : Fin N, u 2 i < 0`). -/
theorem implicit_fluxMemory_negative_value_1D {N : ℕ} (hN : 1 ≤ N) {α μ ν τ : ℝ}
    (hα : 0 ≤ α) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hτ : 0 < τ)
    (hosc : (1 + μ * τ) ^ 2 < τ ^ 2 * α * dirichletEigenvalue1D N ⟨0, hN⟩) :
    let u₀ : GridSpace1D N := gridSineMode1D N ⟨0, hN⟩
    (∀ i : Fin N, 0 < u₀ i) ∧
      ∀ (u : ℕ → GridSpace1D N) (v w : Fin 1 → ℕ → GridSpace1D N),
        IsTwoLevelSchemeSolution (dirichletLaplacian1DCLM N)
          (fun _ ↦ α) (fun _ ↦ μ) (fun _ ↦ 0) (fun _ ↦ ν) τ 1 u₀ 0 u v w →
        ∀ i : Fin N, u 2 i < 0 := by
  intro u₀
  let A := dirichletLaplacian1DCLM N
  let lam := dirichletEigenvalue1D N ⟨0, hN⟩
  have hAu₀ : A u₀ = lam • u₀ := dirichletLaplacian1DCLM_eigenmode N ⟨0, hN⟩
  have hlam_pos : 0 < lam := dirichletEigenvalue1D_pos N ⟨0, hN⟩
  have hA_pos : A.IsPositive := isPositive_dirichletLaplacian1DCLM N
  have hden_μ : 0 < 1 + μ * τ := by nlinarith
  have hden_ν : 0 < 1 + ν * τ := by nlinarith
  have hd_μ : ∀ _ : Fin 1, 1 + 1 * μ * τ ≠ 0 := fun _ ↦ by linarith
  have hd_ν : ∀ _ : Fin 1, 1 + 1 * ν * τ ≠ 0 := fun _ ↦ by linarith
  let bA : ℝ := 1 + τ * (α / (1 + μ * τ))
  have hbA_pos : 0 < bA := by dsimp only [bA]; positivity
  let D : ℝ := 1 + τ * bA * lam
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hB_smul : ∀ r : ℝ,
      schurStepOp A (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ μ)
        (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ ν) τ 1 (r • u₀) = (D * r) • u₀ := fun r ↦ by
    rw [schurStepOp_apply, schurCoeffI_def, schurCoeffA_def]
    simp only [Fin.sum_univ_one, zero_div, mul_zero, add_zero, one_mul, map_smul, hAu₀,
      smul_smul, ← add_smul]
    congr 1; dsimp only [D, bA]; ring
  let c₁ : ℝ := 1 / D
  let p₁ : ℝ := τ / ((1 + μ * τ) * D)
  let c₂ : ℝ := ((1 + μ * τ) ^ 2 - τ ^ 2 * α * lam) / ((1 + μ * τ) ^ 2 * D ^ 2)
  refine ⟨gridSineMode1D_zero_pos hN, fun u v w hsol i ↦ ?_⟩
  obtain ⟨hB₀, hv₀, _⟩ := (isTwoLevelStep_iff_schur A (fun _ ↦ α) (fun _ ↦ μ)
    (fun _ ↦ 0) (fun _ ↦ ν) hτ.ne' hd_μ hd_ν 0 (u 0) (u 1)
    (fun k ↦ v k 0) (fun k ↦ v k 1) (fun j ↦ w j 0) (fun j ↦ w j 1)).mp (hsol.step 0)
  have hRHS₀ : schurStepRHS A (fun _ ↦ α) (fun _ ↦ μ) (fun _ ↦ 0) (fun _ ↦ ν) τ 1
      0 (u 0) (fun k ↦ v k 0) (fun j ↦ w j 0) = (D * c₁) • u₀ := by
    rw [schurStepRHS_one_weight, hsol.init_u]
    simp only [Fin.sum_univ_one, hsol.init_v 0, hsol.init_w 0, smul_zero, map_zero,
      add_zero, sub_zero]
    dsimp only [c₁]; rw [mul_one_div_cancel hD_pos.ne', one_smul]
  have hu₁ : u 1 = c₁ • u₀ := injective_schurStepOp hA_pos hτ.le zero_le_one
    (fun _ ↦ hα) (fun _ ↦ hμ) (fun _ ↦ le_rfl) (fun _ ↦ hν) (by rw [hB₀, hRHS₀, hB_smul])
  have hv₁ : v 0 1 = p₁ • u₀ := by
    rw [hv₀ 0, auxHistoryUpdate_def, auxHistoryCarry_one_weight, hsol.init_v 0, hu₁]
    simp only [one_mul, smul_zero, add_zero, smul_smul]
    congr 1; dsimp only [p₁, c₁]; have := hden_μ.ne'; have := hD_pos.ne'; field_simp
  obtain ⟨hB₁, _, _⟩ := (isTwoLevelStep_iff_schur A (fun _ ↦ α) (fun _ ↦ μ)
    (fun _ ↦ 0) (fun _ ↦ ν) hτ.ne' hd_μ hd_ν 0 (u 1) (u 2)
    (fun k ↦ v k 1) (fun k ↦ v k 2) (fun j ↦ w j 1) (fun j ↦ w j 2)).mp (hsol.step 1)
  have hRHS₁ : schurStepRHS A (fun _ ↦ α) (fun _ ↦ μ) (fun _ ↦ 0) (fun _ ↦ ν) τ 1
      0 (u 1) (fun k ↦ v k 1) (fun j ↦ w j 1) = (D * c₂) • u₀ := by
    rw [schurStepRHS_one_weight, hu₁]
    simp only [Fin.sum_univ_one, zero_mul, zero_div, zero_smul, smul_zero, add_zero, hv₁,
      map_smul, hAu₀, smul_smul, ← sub_smul]
    congr 1; dsimp only [c₁, c₂, p₁, D, bA]
    have := hden_μ.ne'; have := hD_pos.ne'; field_simp
  have hu₂ : u 2 = c₂ • u₀ := injective_schurStepOp hA_pos hτ.le zero_le_one
    (fun _ ↦ hα) (fun _ ↦ hμ) (fun _ ↦ le_rfl) (fun _ ↦ hν) (by rw [hB₁, hRHS₁, hB_smul])
  have hc₂_neg : c₂ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hosc) (by positivity)
  rw [hu₂, NumericalAnalysis.DiscreteL2Space.smul_apply]
  exact mul_neg_of_neg_of_pos hc₂_neg (gridSineMode1D_zero_pos hN i)

/-! ### 3. Heat-Capacity Memory Overdamped Decay and Nonnegativity -/

/-- **Overdamped non-oscillatory modal decay for heat-capacity memory (`α = 0`, `β > 0`,
`ν > 0`)**:
for every eigenvalue `λ > 0` of `A` and every `β > 0, ν > 0`, the characteristic discriminant
`(β + ν + λ) ^ 2 - 4 * ν * λ = (λ - ν) ^ 2 + β ^ 2 + 2 * β * (λ + ν)` is strictly positive, both
characteristic roots `-γ₁, -γ₂` are strictly negative real numbers (`0 < γ₁ < γ₂`), and the unique
global homogeneous solution starting from `A e = λ • e` is a **strictly positive, strictly
decreasing convex combination of real decaying exponentials** — never oscillating or changing
sign. -/
theorem capacityMemory_overdamped_no_oscillation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H} {e : H} {lam μ β ν : ℝ}
    (he : A e = lam • e) (hlam : 0 < lam) (hβ : 0 < β) (hν : 0 < ν) :
    let Δ : ℝ := (β + ν + lam) ^ 2 - 4 * ν * lam
    let γ₁ : ℝ := (β + ν + lam - Real.sqrt Δ) / 2
    let γ₂ : ℝ := (β + ν + lam + Real.sqrt Δ) / 2
    let a₁ : ℝ := (γ₂ - (β + lam)) / (γ₂ - γ₁)
    let a₂ : ℝ := ((β + lam) - γ₁) / (γ₂ - γ₁)
    let amp : ℝ → ℝ := fun t ↦ a₁ * Real.exp (-γ₁ * t) + a₂ * Real.exp (-γ₂ * t)
    Δ = (lam - ν) ^ 2 + β ^ 2 + 2 * β * (lam + ν) ∧
      0 < Δ ∧ 0 < γ₁ ∧ γ₁ < γ₂ ∧
      (-γ₁) ^ 2 + (β + ν + lam) * (-γ₁) + ν * lam = 0 ∧
      (-γ₂) ^ 2 + (β + ν + lam) * (-γ₂) + ν * lam = 0 ∧
      0 < a₁ ∧ 0 < a₂ ∧ a₁ + a₂ = 1 ∧
      (∀ t : ℝ, 0 < amp t) ∧ StrictAnti amp ∧
      ∀ u v w : ℝ → H,
        IsGlobalSingleModeSolution A 0 μ β ν e 0 u v w →
        ∀ t : ℝ, u t = amp t • e := by
  intro Δ γ₁ γ₂ a₁ a₂ amp
  have hΔ_id : Δ = (lam - ν) ^ 2 + β ^ 2 + 2 * β * (lam + ν) := by dsimp only [Δ]; ring
  have hΔ_pos : 0 < Δ := by rw [hΔ_id]; positivity
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hΔ_sq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  have hsqrt_lt : Real.sqrt Δ < β + ν + lam :=
    (Real.sqrt_lt' (by positivity)).mpr (by dsimp only [Δ]; nlinarith)
  have hγ₁_pos : 0 < γ₁ := by dsimp only [γ₁]; linarith
  have hγ₁_lt_γ₂ : γ₁ < γ₂ := by dsimp only [γ₁, γ₂]; linarith
  have hdiff_γ : γ₂ - γ₁ = Real.sqrt Δ := by dsimp only [γ₁, γ₂]; ring
  have hr₁ : (-γ₁) ^ 2 + (β + ν + lam) * (-γ₁) + ν * lam = 0 := by
    dsimp only [γ₁]
    calc (-((β + ν + lam - Real.sqrt Δ) / 2)) ^ 2 +
            (β + ν + lam) * (-((β + ν + lam - Real.sqrt Δ) / 2)) + ν * lam
        = (Real.sqrt Δ ^ 2 - Δ) / 4 := by dsimp only [Δ]; ring
      _ = 0 := by rw [hΔ_sq, sub_self, zero_div]
  have hr₂ : (-γ₂) ^ 2 + (β + ν + lam) * (-γ₂) + ν * lam = 0 := by
    dsimp only [γ₂]
    calc (-((β + ν + lam + Real.sqrt Δ) / 2)) ^ 2 +
            (β + ν + lam) * (-((β + ν + lam + Real.sqrt Δ) / 2)) + ν * lam
        = (Real.sqrt Δ ^ 2 - Δ) / 4 := by dsimp only [Δ]; ring
      _ = 0 := by rw [hΔ_sq, sub_self, zero_div]
  have hgap : (β + lam - ν) ^ 2 < Δ := by
    have hid : Δ - (β + lam - ν) ^ 2 = 4 * β * ν := by dsimp only [Δ]; ring
    linarith [show 0 < 4 * β * ν by positivity]
  have habs_lt : |β + lam - ν| < Real.sqrt Δ :=
    (Real.lt_sqrt (abs_nonneg (β + lam - ν))).mpr (by rwa [sq_abs])
  have habs_bounds := abs_lt.mp habs_lt
  have ha₁_pos : 0 < a₁ := by
    dsimp only [a₁]; rw [hdiff_γ]; refine div_pos ?_ hsqrt_pos
    dsimp only [γ₂]; linarith [habs_bounds.2]
  have ha₂_pos : 0 < a₂ := by
    dsimp only [a₂]; rw [hdiff_γ]; refine div_pos ?_ hsqrt_pos
    dsimp only [γ₁]; linarith [habs_bounds.1]
  have ha_sum : a₁ + a₂ = 1 := by
    dsimp only [a₁, a₂]; rw [hdiff_γ]; have := hsqrt_pos.ne'; field_simp; ring
  have ha_vel : -(γ₁ * a₁ + γ₂ * a₂) = -(β + lam) := by
    dsimp only [a₁, a₂]; rw [hdiff_γ]; have := hsqrt_pos.ne'; field_simp; ring
  have hamp_pos : ∀ t : ℝ, 0 < amp t := fun t ↦ by dsimp only [amp]; positivity
  have hamp_anti : StrictAnti amp := fun s t hst ↦ by
    dsimp only [amp]
    have hγ₂_pos : 0 < γ₂ := hγ₁_pos.trans hγ₁_lt_γ₂
    exact add_lt_add
      (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) ha₁_pos)
      (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) ha₂_pos)
  obtain ⟨hc_c2, hc0, hdc0, hode⟩ := twoExpAmp_ode (a₁ := a₁) (a₂ := a₂) (γ₁ := γ₁) (γ₂ := γ₂)
    (p := β + ν + lam) (q := ν * lam) (v₀ := -(β + lam)) ha_sum ha_vel
    (by linarith [hr₁]) (by linarith [hr₂])
  obtain ⟨hu_c2, hu0, hdu0, hlift⟩ := lift_eigenvector_telegraph he hc_c2 hc0
  have hsol_lift : IsGlobalSingleModeSolution A 0 μ β ν e 0 (fun t ↦ amp t • e)
      (expHistoryIntegral μ (fun t ↦ amp t • e)) (expHistoryIntegral ν (fun t ↦ amp t • e)) := by
    change IsGlobalSingleModeSolution A 0 μ β ν e 0 (fun t ↦ twoExpAmp a₁ a₂ γ₁ γ₂ t • e)
      (expHistoryIntegral μ (fun t ↦ twoExpAmp a₁ a₂ γ₁ γ₂ t • e))
      (expHistoryIntegral ν (fun t ↦ twoExpAmp a₁ a₂ γ₁ γ₂ t • e))
    refine isGlobalSingleModeSolution_of_capacityMemory_telegraph (differentiable_const 0)
      hu_c2 hu0 ?_ fun t ↦ ?_
    · rw [hdu0, hdc0, capacityMemoryInitialVel_def, Pi.zero_apply, zero_sub,
        add_apply, smul_apply, one_apply_eq_self, he, ← add_smul, neg_smul]
    · rw [hlift (β + ν) ν t, show β + ν + lam = β + ν + lam from rfl, hode t, zero_smul]
      have hd0 : deriv (0 : ℝ → H) t = 0 := deriv_const t (0 : H)
      rw [hd0, Pi.zero_apply, smul_zero, add_zero]
  exact ⟨hΔ_id, hΔ_pos, hγ₁_pos, hγ₁_lt_γ₂, hr₁, hr₂, ha₁_pos, ha₂_pos, ha_sum,
    hamp_pos, hamp_anti, fun u v w hsol t ↦ congrFun (hsol.unique hsol_lift).1 t⟩

/-- **Discrete positivity preservation for heat-capacity memory (`α = 0`, `β ≥ 0`, `ν ≥ 0`,
`σ = 1`)**: for any grid size `N`, step size `τ > 0`, nonnegative initial profile `u₀ ≥ 0`, and
nonnegative forcing `φ ≥ 0`, every iterate `(u n, w j n)` of the purely implicit heat-capacity
memory scheme stays pointwise nonnegative on `[0, 1]`. -/
theorem capacityMemory_implicit_nonneg_1D {N m l : ℕ} {α μ : Fin m → ℝ} {β ν : Fin l → ℝ}
    (hα : ∀ k, α k = 0) (hβ : ∀ j, 0 ≤ β j) (hν : ∀ j, 0 ≤ ν j) {τ : ℝ} (hτ : 0 < τ)
    {u₀ : GridSpace1D N} (hu₀ : ∀ i : Fin N, 0 ≤ u₀ i)
    {φ u : ℕ → GridSpace1D N} (hφ : ∀ n (i : Fin N), 0 ≤ φ n i)
    {v : Fin m → ℕ → GridSpace1D N} {w : Fin l → ℕ → GridSpace1D N}
    (hsol : IsTwoLevelSchemeSolution (dirichletLaplacian1DCLM N) α μ β ν τ 1 u₀ φ u v w) :
    ∀ n : ℕ, (∀ i : Fin N, 0 ≤ u n i) ∧ ∀ (j : Fin l) (i : Fin N), 0 ≤ w j n i := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun i ↦ ?_, fun j i ↦ ?_⟩
    · rw [hsol.init_u]; exact hu₀ i
    · rw [hsol.init_w j, NumericalAnalysis.DiscreteL2Space.zero_apply]
  | succ n ih =>
    rcases ih with ⟨ihu, ihw⟩
    have hw_eq : ∀ (j : Fin l) (i : Fin N),
        w j (n + 1) i = (w j n i + τ * u (n + 1) i) / (1 + ν j * τ) := fun j i ↦ by
      have heqw := congrArg (fun z : GridSpace1D N ↦ z i) ((hsol.step n).eq_w_mul_tau hτ.ne' j)
      simp only [weightedState_one_weight, NumericalAnalysis.DiscreteL2Space.add_apply,
        NumericalAnalysis.DiscreteL2Space.sub_apply, NumericalAnalysis.DiscreteL2Space.smul_apply,
        NumericalAnalysis.DiscreteL2Space.zero_apply] at heqw
      have hden : 0 < 1 + ν j * τ := by nlinarith [hν j]
      rw [eq_div_iff hden.ne']; linarith
    let c : ℝ := 1 + ∑ j : Fin l, (τ * β j) / (1 + ν j * τ)
    have hc_pos : 0 < c := by
      dsimp only [c]
      refine add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ ↦ ?_)
      exact div_nonneg (mul_nonneg hτ.le (hβ j)) (by nlinarith [hν j])
    have hu_next : ∀ i : Fin N, 0 ≤ u (n + 1) i := by
      refine nonneg_of_smul_add_dirichletLaplacian1DCLM_nonneg hc_pos hτ.le fun i ↦ ?_
      have hequ := congrArg (fun z : GridSpace1D N ↦ z i) ((hsol.step n).eq_u_mul_tau hτ.ne')
      simp only [hα, mul_zero, zero_smul, Finset.sum_const_zero, add_zero,
        weightedState_one_weight] at hequ
      have hsum_app : ∀ (g : Fin l → GridSpace1D N),
          (∑ j : Fin l, g j) i = ∑ j : Fin l, g j i := fun g ↦ by
        change NumericalAnalysis.DiscreteL2Space.toFunLinearEquiv (∑ j, g j) i = _
        rw [map_sum, Finset.sum_apply]; rfl
      simp only [NumericalAnalysis.DiscreteL2Space.add_apply,
        NumericalAnalysis.DiscreteL2Space.sub_apply,
        NumericalAnalysis.DiscreteL2Space.smul_apply, hsum_app] at hequ
      set u1 := u (n + 1) i
      set Au1 := (dirichletLaplacian1DCLM N (u (n + 1))) i
      have hcomb : (τ * ∑ j : Fin l, β j) * u1 -
          (∑ j : Fin l, (τ * (β j * ν j)) * w j (n + 1) i) =
          (∑ j : Fin l, (τ * β j) / (1 + ν j * τ)) * u1 -
            ∑ j : Fin l, ((τ * (β j * ν j)) / (1 + ν j * τ)) * w j n i := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hden : 1 + ν j * τ ≠ 0 := by nlinarith [hν j]
        have hwj : w j (n + 1) i = (w j n i + τ * u1) / (1 + ν j * τ) := hw_eq j i
        change (τ * β j) * u1 - (τ * (β j * ν j)) * w j (n + 1) i =
          ((τ * β j) / (1 + ν j * τ)) * u1 - ((τ * (β j * ν j)) / (1 + ν j * τ)) * w j n i
        rw [hwj]
        set w0 := w j n i
        have hid : β j * u1 - β j * ν j * ((w0 + τ * u1) / (1 + ν j * τ)) =
            β j * u1 / (1 + ν j * τ) - β j * ν j * w0 / (1 + ν j * τ) := by
          field_simp; ring
        calc (τ * β j) * u1 - (τ * (β j * ν j)) * ((w0 + τ * u1) / (1 + ν j * τ))
            = τ * (β j * u1 - β j * ν j * ((w0 + τ * u1) / (1 + ν j * τ))) := by ring
          _ = τ * (β j * u1 / (1 + ν j * τ) - β j * ν j * w0 / (1 + ν j * τ)) :=
              congrArg (τ * ·) hid
          _ = (τ * β j / (1 + ν j * τ)) * u1 - (τ * (β j * ν j) / (1 + ν j * τ)) * w0 := by ring
      have hrhs_eq : c * u1 + τ * Au1 =
          u n i + τ * φ n i +
            ∑ j : Fin l, ((τ * (β j * ν j)) / (1 + ν j * τ)) * w j n i := by
        have hequ' : u1 - u n i + (τ * ∑ j : Fin l, β j) * u1 + τ * Au1 -
            ∑ x : Fin l, (τ * (β x * ν x)) * w x (n + 1) i = τ * φ n i := hequ
        dsimp only [c]; linarith
      rw [hrhs_eq]
      refine add_nonneg (add_nonneg (ihu i) (mul_nonneg hτ.le (hφ n i)))
        (Finset.sum_nonneg fun j _ ↦ ?_)
      exact mul_nonneg (div_nonneg (by have := hβ j; have := hν j; positivity)
        (by nlinarith [hν j])) (ihw j i)
    refine ⟨hu_next, fun j i ↦ ?_⟩
    rw [hw_eq j i]
    exact div_nonneg (add_nonneg (ihw j i) (mul_nonneg hτ.le (hu_next i))) (by nlinarith [hν j])

end QualitativeMemoryPhenomena

/-! ### 4. End-to-End Joint Instantiation at the Paper's Exact Benchmark Parameters -/

section BenchmarkInstantiation

/-- **End-to-end joint instantiation at the paper's exact 1D benchmark parameters**:
`N = 499`, `h = meshStep1D 499 = 2 * 10⁻³`, `τ = 5 * 10⁻⁵`, `σ = 1`, `T = 1 / 10` (`2000` steps),
piecewise-linear initial profile `u₀ = benchmarkInitial1D 499`, and two-kernel parameters
`α = 5, β = 5, μ = 1, ν = 1` on `GridSpace1D 499` with `A = dirichletLaplacian1DCLM 499`. -/
theorem vabishchevich_benchmark_499_instantiation :
    let N : ℕ := 499
    let h : ℝ := meshStep1D N
    let τ : ℝ := 5 * (10 : ℝ) ^ (-5 : ℤ)
    let σ : ℝ := 1
    let A : GridSpace1D N →L[ℝ] GridSpace1D N := dirichletLaplacian1DCLM N
    let u₀ : GridSpace1D N := benchmarkInitial1D N
    let α_vec : Fin 1 → ℝ := fun _ ↦ 5
    let μ_vec : Fin 1 → ℝ := fun _ ↦ 1
    let β_vec : Fin 1 → ℝ := fun _ ↦ 5
    let ν_vec : Fin 1 → ℝ := fun _ ↦ 1
    h = 2 * (10 : ℝ) ^ (-3 : ℤ) ∧
      timeGridNode τ 2000 = (1 / 10 : ℝ) ∧
      (∀ i : Fin N, 0 ≤ u₀ i) ∧ u₀ ≠ 0 ∧ 0 < ‖u₀‖ ∧
      Module.finrank ℝ (GridSpace1D N) = 499 ∧
      IsStrictlyPositive A ∧ (∀ c : ℝ, A ≠ c • 1) ∧
      Module.finrank ℝ (OperatorHilbertSpace A) = 499 ∧
      (∃ u_cont v_cont w_cont : ℝ → GridSpace1D N,
        IsGlobalSingleModeSolution A 5 1 5 1 u₀ 0 u_cont v_cont w_cont ∧
        (∀ u' v' w' : ℝ → GridSpace1D N,
          IsGlobalSingleModeSolution A 5 1 5 1 u₀ 0 u' v' w' →
          u' = u_cont ∧ v' = v_cont ∧ w' = w_cont) ∧
        IsVolterraCauchySolution A (fun t ↦ 5 * Real.exp (-1 * t))
          (fun t ↦ 5 * Real.exp (-1 * t)) u₀ 0 u_cont ∧
        ContDiff ℝ 3 u_cont ∧ u_cont 0 = u₀ ∧
        deriv u_cont 0 = capacityMemoryInitialVel A 5 u₀ 0 ∧
        iteratedDeriv 2 u_cont 0 =
          generalMemoryInitialAccel A 5 5 1 u₀ (capacityMemoryInitialVel A 5 u₀ 0) 0 ∧
        (∀ t : ℝ,
          iteratedDeriv 3 u_cont t +
            (((1 : ℝ) + 1 + 5) • (1 : GridSpace1D N →L[ℝ] GridSpace1D N) + A)
              (iteratedDeriv 2 u_cont t) +
            (((1 : ℝ) + 1) • ((5 : ℝ) • (1 : GridSpace1D N →L[ℝ] GridSpace1D N) + A) +
              ((1 : ℝ) * (1 - 5)) • (1 : GridSpace1D N →L[ℝ] GridSpace1D N) + (5 : ℝ) • A)
              (deriv u_cont t) +
            ((1 : ℝ) * (1 + 5)) • A (u_cont t) = 0) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) (1 / 10),
          ‖u_cont t‖ ≤
            memoryEnergyNorm A α_vec β_vec ν_vec (u_cont t)
              (fun _ ↦ v_cont t) (fun _ ↦ w_cont t) ∧
          memoryEnergyNorm A α_vec β_vec ν_vec (u_cont t)
              (fun _ ↦ v_cont t) (fun _ ↦ w_cont t) ≤ ‖u₀‖) ∧
      IsStrictlyPositive (schurStepOp A α_vec μ_vec β_vec ν_vec τ σ) ∧
      (∃ (u_disc : ℕ → GridSpace1D N) (v_disc w_disc : Fin 1 → ℕ → GridSpace1D N),
        IsTwoLevelSchemeSolution A α_vec μ_vec β_vec ν_vec τ σ u₀ 0 u_disc v_disc w_disc ∧
        (∀ (u' : ℕ → GridSpace1D N) (v' w' : Fin 1 → ℕ → GridSpace1D N),
          IsTwoLevelSchemeSolution A α_vec μ_vec β_vec ν_vec τ σ u₀ 0 u' v' w' →
          u' = u_disc ∧ v' = v_disc ∧ w' = w_disc) ∧
        (∀ n : ℕ,
          ‖u_disc n‖ ≤
            memoryEnergyNorm A α_vec β_vec ν_vec (u_disc n)
              (fun i ↦ v_disc i n) (fun j ↦ w_disc j n) ∧
          memoryEnergyNorm A α_vec β_vec ν_vec (u_disc n)
              (fun i ↦ v_disc i n) (fun j ↦ w_disc j n) ≤ ‖u₀‖) ∧
        ‖u_disc 2000‖ ≤ ‖u₀‖) := by
  intro N h τ σ A u₀ α_vec μ_vec β_vec ν_vec
  have hh : h = 2 * (10 : ℝ) ^ (-3 : ℤ) := meshStep1D_499
  have ht2000 : timeGridNode τ 2000 = (1 / 10 : ℝ) := by
    rw [timeGridNode_def]; dsimp only [τ]; norm_num
  have hτ_pos : 0 < τ := by dsimp only [τ]; norm_num
  have hσ_nonneg : 0 ≤ σ := by dsimp only [σ]; norm_num
  have hσ_half : (1 / 2 : ℝ) ≤ σ := by dsimp only [σ]; norm_num
  have hA_sp : IsStrictlyPositive A := isStrictlyPositive_dirichletLaplacian1DCLM 499
  have hA_pos : A.IsPositive := isPositive_dirichletLaplacian1DCLM 499
  have hα_pos : ∀ i, 0 < α_vec i := fun _ ↦ by dsimp only [α_vec]; norm_num
  have hμ_pos : ∀ i, 0 < μ_vec i := fun _ ↦ by dsimp only [μ_vec]; norm_num
  have hβ_pos : ∀ j, 0 < β_vec j := fun _ ↦ by dsimp only [β_vec]; norm_num
  have hν_pos : ∀ j, 0 < ν_vec j := fun _ ↦ by dsimp only [ν_vec]; norm_num
  have hf0_cont : Continuous (0 : ℝ → GridSpace1D N) := continuous_const
  have hf0_c2 : ContDiff ℝ 2 (0 : ℝ → GridSpace1D N) := contDiff_const
  obtain ⟨u_cont, v_cont, w_cont, hsol_c⟩ :=
    exists_isGlobalSingleModeSolution A 5 1 5 1 u₀ hf0_cont
  obtain ⟨hu3, hu0_c, hdu0_c, hd2u0_c, heq3⟩ :=
    (generalMemory_thirdOrder_iff A 5 1 5 1 u₀ hf0_c2 u_cont).mp ⟨v_cont, w_cont, hsol_c⟩
  have hcont_stab : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 10),
      ‖u_cont t‖ ≤ memoryEnergyNorm A α_vec β_vec ν_vec (u_cont t)
          (fun _ ↦ v_cont t) (fun _ ↦ w_cont t) ∧
        memoryEnergyNorm A α_vec β_vec ν_vec (u_cont t)
          (fun _ ↦ v_cont t) (fun _ ↦ w_cont t) ≤ ‖u₀‖ := by
    intro t ht
    refine ⟨norm_le_memoryEnergyNorm A (fun i ↦ (hα_pos i).le) (fun j ↦ (hβ_pos j).le)
      (fun j ↦ (hν_pos j).le) (u_cont t) (fun _ ↦ v_cont t) (fun _ ↦ w_cont t), ?_⟩
    have hint0 : MeasureTheory.IntegrableOn (fun s ↦ ‖(0 : ℝ → GridSpace1D N) s‖)
        (Set.Icc 0 t) := by
      simpa only [Pi.zero_apply, norm_zero] using MeasureTheory.integrableOn_zero
    have hst := singleMode_cauchy_stability hA_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hsol_c.isSingleModeCauchySolution ht.1 hint0
    rw [memoryEnergyNorm_fin_one]
    simpa using hst
  let u_disc : ℕ → GridSpace1D N :=
    fun n ↦ (twoLevelRollout A α_vec μ_vec β_vec ν_vec τ σ u₀ 0 n).1
  let v_disc : Fin 1 → ℕ → GridSpace1D N :=
    fun i n ↦ (twoLevelRollout A α_vec μ_vec β_vec ν_vec τ σ u₀ 0 n).2.1 i
  let w_disc : Fin 1 → ℕ → GridSpace1D N :=
    fun j n ↦ (twoLevelRollout A α_vec μ_vec β_vec ν_vec τ σ u₀ 0 n).2.2 j
  have hsol_d := isTwoLevelSchemeSolution_twoLevelRollout hA_pos hτ_pos hσ_nonneg
    (fun i ↦ (hα_pos i).le) (fun i ↦ (hμ_pos i).le) (fun j ↦ (hβ_pos j).le)
    (fun j ↦ (hν_pos j).le) u₀ 0
  have hdisc_stab : ∀ n : ℕ,
      ‖u_disc n‖ ≤ memoryEnergyNorm A α_vec β_vec ν_vec (u_disc n)
          (fun i ↦ v_disc i n) (fun j ↦ w_disc j n) ∧
        memoryEnergyNorm A α_vec β_vec ν_vec (u_disc n)
          (fun i ↦ v_disc i n) (fun j ↦ w_disc j n) ≤ ‖u₀‖ := fun n ↦
    ⟨norm_le_memoryEnergyNorm A (fun i ↦ (hα_pos i).le) (fun j ↦ (hβ_pos j).le)
      (fun j ↦ (hν_pos j).le) (u_disc n) (fun i ↦ v_disc i n) (fun j ↦ w_disc j n),
      (twoLevel_scheme_homogeneous_stability hA_pos hτ_pos hσ_half
        hα_pos hμ_pos hβ_pos hν_pos hsol_d n).2.1⟩
  exact ⟨hh, ht2000, benchmarkInitial1D_nonneg 499,
    benchmarkInitial1D_ne_zero (by omega), benchmarkInitial1D_norm_pos (by omega),
    finrank_gridSpace1D 499, hA_sp, dirichletLaplacian1DCLM_ne_smul_one (by omega),
    finrank_operatorHilbertSpace_dirichletLaplacian1DCLM 499,
    ⟨u_cont, v_cont, w_cont, hsol_c, fun _ _ _ h' ↦ h'.unique hsol_c,
      hsol_c.isSingleModeCauchySolution.isVolterraCauchySolution,
      hu3, hu0_c, hdu0_c, by simpa using hd2u0_c, fun t ↦ by simpa using heq3 t, hcont_stab⟩,
    isStrictlyPositive_schurStepOp hA_pos hτ_pos.le hσ_nonneg
      (fun i ↦ (hα_pos i).le) (fun i ↦ (hμ_pos i).le) (fun j ↦ (hβ_pos j).le)
      (fun j ↦ (hν_pos j).le),
    ⟨u_disc, v_disc, w_disc, hsol_d,
      fun _ _ _ h' ↦ twoLevelSchemeSolution_unique hA_pos hτ_pos hσ_nonneg
        (fun i ↦ (hα_pos i).le) (fun i ↦ (hμ_pos i).le) (fun j ↦ (hβ_pos j).le)
        (fun j ↦ (hν_pos j).le) h' hsol_d,
      hdisc_stab, (hdisc_stab 2000).1.trans (hdisc_stab 2000).2⟩⟩

end BenchmarkInstantiation

end Papers.arxiv_2111_14090
