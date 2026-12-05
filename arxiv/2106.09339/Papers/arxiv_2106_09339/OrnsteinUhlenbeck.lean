module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Assyr Abdulle, Lia Gander, and Giacomo Rosilho de Souza, "Optimal explicit stabilized postprocessed
tau-leap method for the simulation of chemical kinetics", arXiv:2106.09339 (v1),
https://arxiv.org/abs/2106.09339. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import Papers.arxiv_2106_09339.Defs

import TauCeti.Probability.Moments.Variance

/-!
# Ornstein--Uhlenbeck postprocessor motivation

Formalization of the Section 3.2 Ornstein--Uhlenbeck SDE postprocessor motivation of
`arXiv:2106.09339v1` (`src/method.tex`, lines 50–69):

* Continuous-time Ornstein--Uhlenbeck Gaussian law and asymptotic mean and variance limits for
  `dX(t) = λ X(t) dt + σ dW(t)` (`λ < 0`) on the canonical `PaperLib` carriers
  `ProbabilityTheory.ornsteinUhlenbeckKernel`, `ProbabilityTheory.ornsteinUhlenbeckMean`, and
  `ProbabilityTheory.ornsteinUhlenbeckVar`.
* Discrete-time Runge--Kutta iterates `X_{n+1} = A X_n + B √τ σ ξ_n` and postprocessed iterates
  `X̄_n = C X_n + D √τ σ ξ_n`, their exact step-`n` expectations and variances, asymptotic limits
  under `|A| < 1`, invariant-measure order equivalences, and zero-damping SK-τ-ROCK / PSK-τ-ROCK
  variance factors.

## Main declarations

* `Papers.arxiv_2106_09339.tendsto_ou_exact_mean`,
  `Papers.arxiv_2106_09339.tendsto_ou_exact_var`,
  `Papers.arxiv_2106_09339.ornsteinUhlenbeckKernel_isGaussian`,
  `Papers.arxiv_2106_09339.tendsto_integral_ornsteinUhlenbeckKernel`,
  `Papers.arxiv_2106_09339.tendsto_variance_ornsteinUhlenbeckKernel`: continuous-time
  Ornstein--Uhlenbeck Gaussian law and asymptotic mean/variance limits.
* `Papers.arxiv_2106_09339.ouVarianceFactor`, `Papers.arxiv_2106_09339.ouPostVarianceFactor`,
  `Papers.arxiv_2106_09339.ouIterate`, `Papers.arxiv_2106_09339.ouPostIterate`: discrete-time
  iterates and variance amplification factors.
* `Papers.arxiv_2106_09339.integral_ouIterate`,
  `Papers.arxiv_2106_09339.integral_ouPostIterate`,
  `Papers.arxiv_2106_09339.variance_ouIterate`,
  `Papers.arxiv_2106_09339.variance_ouIterate_eq_geom`,
  `Papers.arxiv_2106_09339.variance_ouPostIterate`,
  `Papers.arxiv_2106_09339.tendsto_integral_ouIterate`,
  `Papers.arxiv_2106_09339.tendsto_integral_ouPostIterate`,
  `Papers.arxiv_2106_09339.tendsto_variance_ouIterate`,
  `Papers.arxiv_2106_09339.tendsto_variance_ouPostIterate`: moment formulas and limits.
* `Papers.arxiv_2106_09339.isBigO_ouVariance_iff`,
  `Papers.arxiv_2106_09339.isBigO_ouPostVariance_iff`,
  `Papers.arxiv_2106_09339.ouVarianceFactor_stabA_stabB_zero_damping`,
  `Papers.arxiv_2106_09339.ouPostVarianceFactor_stabA_stabB_zero_damping`: order equivalences and
  zero-damping Chebyshev evaluations.

## Source correspondence

* Continuous-time Ornstein--Uhlenbeck SDE (``, `src/method.tex` lines 52–58):
  `tendsto_ou_exact_mean`, `tendsto_ou_exact_var`, `ornsteinUhlenbeckKernel_isGaussian`,
  `tendsto_integral_ornsteinUhlenbeckKernel`, `tendsto_variance_ornsteinUhlenbeckKernel`.
* Discrete-time iterates and postprocessor motivation (``, `src/method.tex`
  lines 59–69): `ouVarianceFactor`, `ouPostVarianceFactor`, `ouIterate`, `ouPostIterate`,
  `integral_ouIterate`, `integral_ouPostIterate`, `variance_ouIterate`,
  `variance_ouIterate_eq_geom`, `variance_ouPostIterate`, `tendsto_integral_ouIterate`,
  `tendsto_integral_ouPostIterate`, `tendsto_variance_ouIterate`,
  `tendsto_variance_ouPostIterate`, `isBigO_ouVariance_iff`, `isBigO_ouPostVariance_iff`,
  `ouVarianceFactor_stabA_stabB_zero_damping`, `ouPostVarianceFactor_stabA_stabB_zero_damping`.
-/

public section

open Filter MeasureTheory NumericalAnalysis Polynomial Polynomial.Chebyshev ProbabilityTheory
open scoped Asymptotics Topology

namespace Papers.arxiv_2106_09339

/-! ### Continuous-time Ornstein--Uhlenbeck asymptotic mean and variance -/

/-- Exact asymptotic mean of the Ornstein--Uhlenbeck SDE `dX(t) = λ X(t) dt + σ dW(t)` with
`λ < 0` and deterministic initial state `X₀`: `E[X(t)] → 0` as `t → ∞`. -/
theorem tendsto_ou_exact_mean {lam : ℝ} (hlam : lam < 0) (X₀ : ℝ) :
    Tendsto (fun t ↦ ProbabilityTheory.ornsteinUhlenbeckMean (-lam) 0 t X₀) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t ↦ Real.exp (lam * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hlam tendsto_id)
  have hfn : (fun t ↦ ProbabilityTheory.ornsteinUhlenbeckMean (-lam) 0 t X₀) =
      fun t ↦ Real.exp (lam * t) * X₀ := by
    ext t
    rw [ProbabilityTheory.ornsteinUhlenbeckMean_apply]
    simp
  rw [hfn]
  simpa using hexp.mul_const X₀

/-- Exact asymptotic variance of the Ornstein--Uhlenbeck SDE `dX(t) = λ X(t) dt + σ dW(t)` with
`λ < 0`: `Var(X(t)) → σ² / (2 |λ|)` as `t → ∞`. -/
theorem tendsto_ou_exact_var {lam : ℝ} (hlam : lam < 0) (σ : ℝ) :
    Tendsto (fun t ↦ (ProbabilityTheory.ornsteinUhlenbeckVar (-lam) σ t : ℝ)) atTop
      (𝓝 (σ ^ 2 / (2 * |lam|))) := by
  have hγ : 0 < -lam := neg_pos.mpr hlam
  have h2lam : 2 * lam < 0 := by linarith
  have hexp : Tendsto (fun t ↦ Real.exp ((2 * lam) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg h2lam tendsto_id)
  have hlim : Tendsto (fun t ↦ σ ^ 2 / (2 * |lam|) * (1 - Real.exp ((2 * lam) * t))) atTop
      (𝓝 (σ ^ 2 / (2 * |lam|))) := by
    simpa only [sub_zero, mul_one] using
      tendsto_const_nhds.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [ProbabilityTheory.coe_ornsteinUhlenbeckVar hγ ht σ, abs_of_neg hlam]
  ring_nf

/-- Exact law of the Ornstein--Uhlenbeck SDE `dX(t) = λ X(t) dt + σ dW(t)` starting at `X₀`:
the transition measure at time `t` is Gaussian with mean `ornsteinUhlenbeckMean (-lam) 0 t X₀`
and variance `ornsteinUhlenbeckVar (-lam) σ t`. -/
theorem ornsteinUhlenbeckKernel_isGaussian (lam σ t X₀ : ℝ) :
    ProbabilityTheory.ornsteinUhlenbeckKernel (-lam) 0 σ t X₀ =
      ProbabilityTheory.gaussianReal (ProbabilityTheory.ornsteinUhlenbeckMean (-lam) 0 t X₀)
        (ProbabilityTheory.ornsteinUhlenbeckVar (-lam) σ t) :=
  ProbabilityTheory.ornsteinUhlenbeckKernel_apply (-lam) 0 σ t X₀

/-- Exact asymptotic mean of the Ornstein--Uhlenbeck transition law for `λ < 0`:
`∫ y, y ∂(ornsteinUhlenbeckKernel (-lam) 0 σ t X₀) → 0` as `t → ∞`. -/
theorem tendsto_integral_ornsteinUhlenbeckKernel {lam : ℝ} (hlam : lam < 0) (σ X₀ : ℝ) :
    Tendsto (fun t ↦ ∫ y, y ∂(ProbabilityTheory.ornsteinUhlenbeckKernel (-lam) 0 σ t X₀))
      atTop (𝓝 0) := by
  simp_rw [ornsteinUhlenbeckKernel_isGaussian, ProbabilityTheory.integral_id_gaussianReal]
  exact tendsto_ou_exact_mean hlam X₀

/-- Exact asymptotic variance of the Ornstein--Uhlenbeck transition law for `λ < 0`:
`Var[id; ornsteinUhlenbeckKernel (-lam) 0 σ t X₀] → σ² / (2 |λ|)` as `t → ∞`. -/
theorem tendsto_variance_ornsteinUhlenbeckKernel {lam : ℝ} (hlam : lam < 0) (σ X₀ : ℝ) :
    Tendsto
      (fun t ↦ ProbabilityTheory.variance id
        (ProbabilityTheory.ornsteinUhlenbeckKernel (-lam) 0 σ t X₀))
      atTop (𝓝 (σ ^ 2 / (2 * |lam|))) := by
  simp_rw [ornsteinUhlenbeckKernel_isGaussian, ProbabilityTheory.variance_id_gaussianReal]
  exact tendsto_ou_exact_var hlam σ

/-! ### Discrete-time Ornstein--Uhlenbeck iterates and variance amplification factors -/

/-- Asymptotic variance amplification factor `R(z) = -2 z B² / (1 - A²)` of a one-step method
applied to the Ornstein--Uhlenbeck SDE. -/
noncomputable def ouVarianceFactor (A B z : ℝ) : ℝ := -2 * z * B ^ 2 / (1 - A ^ 2)

theorem ouVarianceFactor_def (A B z : ℝ) :
    ouVarianceFactor A B z = -2 * z * B ^ 2 / (1 - A ^ 2) := by rfl

/-- Postprocessed asymptotic variance amplification factor `C² R(z) - 2 z D²` for the
Ornstein--Uhlenbeck SDE. -/
noncomputable def ouPostVarianceFactor (A B C D z : ℝ) : ℝ :=
  C ^ 2 * ouVarianceFactor A B z - 2 * z * D ^ 2

theorem ouPostVarianceFactor_def (A B C D z : ℝ) :
    ouPostVarianceFactor A B C D z = C ^ 2 * ouVarianceFactor A B z - 2 * z * D ^ 2 := by rfl

section OUIterates
variable {Ω : Type*} (A B τ σ X₀ : ℝ) (ξ : ℕ → Ω → ℝ)

/-- Discrete-time numerical iterates `X_{n+1} = A X_n + B √τ σ ξ_n` for the Ornstein--Uhlenbeck
SDE driven by noise sequence `ξ`. -/
noncomputable def ouIterate : ℕ → Ω → ℝ
  | 0, _ => X₀
  | n + 1, ω => A * ouIterate n ω + B * Real.sqrt τ * σ * ξ n ω

@[simp, grind =]
theorem ouIterate_zero (ω : Ω) : ouIterate A B τ σ X₀ ξ 0 ω = X₀ := by rfl

@[simp, grind =]
theorem ouIterate_succ (n : ℕ) (ω : Ω) :
    ouIterate A B τ σ X₀ ξ (n + 1) ω =
      A * ouIterate A B τ σ X₀ ξ n ω + B * Real.sqrt τ * σ * ξ n ω := by rfl

/-- Closed-form Duhamel expansion `X_n = Aⁿ X₀ + ∑_{k < n} (B √τ σ A^{n - 1 - k}) ξ_k`. -/
theorem ouIterate_eq_sum (n : ℕ) (ω : Ω) :
    ouIterate A B τ σ X₀ ξ n ω =
      A ^ n * X₀ + ∑ k : Fin n, (B * Real.sqrt τ * σ * A ^ (n - 1 - k.1)) * ξ k.1 ω := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ouIterate_succ, ih, Fin.sum_univ_castSucc]
    have hshift :
        A * ∑ k : Fin m, (B * Real.sqrt τ * σ * A ^ (m - 1 - k.1)) * ξ k.1 ω =
          ∑ k : Fin m, (B * Real.sqrt τ * σ * A ^ (m - k.1)) * ξ k.1 ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : m - k.1 = (m - 1 - k.1) + 1 := by omega
      rw [hk, pow_succ']; ring
    simp only [Fin.val_castSucc, Nat.add_sub_cancel, Fin.val_last, Nat.sub_self, pow_zero, mul_one,
      pow_succ']
    linear_combination hshift

end OUIterates

/-- Postprocessed discrete-time iterates `X̄_n = C X_n + D √τ σ ξ_n` for the
Ornstein--Uhlenbeck SDE. -/
noncomputable def ouPostIterate {Ω : Type*} (C D τ σ : ℝ) (X ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ℝ :=
  C * X n ω + D * Real.sqrt τ * σ * ξ n ω

theorem ouPostIterate_def {Ω : Type*} (C D τ σ : ℝ) (X ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ouPostIterate C D τ σ X ξ n ω = C * X n ω + D * Real.sqrt τ * σ * ξ n ω := by rfl

private lemma aestronglyMeasurable_weighted_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ξ : ℕ → Ω → ℝ} (hξ_mem : ∀ k, MemLp (ξ k) 2 P) (a : Fin n → ℝ) :
    AEStronglyMeasurable (fun ω ↦ ∑ k : Fin n, a k * ξ k.1 ω) P :=
  Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
    ((hξ_mem k.1).const_mul (a k)).aestronglyMeasurable

private lemma integrable_weighted_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} {ξ : ℕ → Ω → ℝ} (hξ_mem : ∀ k, MemLp (ξ k) 2 P)
    (a : Fin n → ℝ) :
    Integrable (fun ω ↦ ∑ k : Fin n, a k * ξ k.1 ω) P :=
  integrable_finsetSum Finset.univ fun k _ ↦ ((hξ_mem k.1).integrable one_le_two).const_mul (a k)

private lemma ou_variance_limit_eq {A B τ σ lam : ℝ} (hA : |A| < 1) (hlam : lam < 0) :
    B ^ 2 * τ * σ ^ 2 * (1 / (1 - A ^ 2)) =
      σ ^ 2 / (2 * |lam|) * ouVarianceFactor A B (τ * lam) := by
  have hA2 : A ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg A]
  rw [ouVarianceFactor_def, abs_of_neg hlam]; field_simp [sub_ne_zero.mpr hA2.ne', hlam.ne]

section OUMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Expectation of `ouIterate` at step `n` for centered noise: `E[X_n] = Aⁿ X₀`. -/
theorem integral_ouIterate (A B τ σ X₀ : ℝ) {ξ : ℕ → Ω → ℝ}
    (hξ_mem : ∀ k, MemLp (ξ k) 2 P) (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂P = 0) (n : ℕ) :
    ∫ ω, ouIterate A B τ σ X₀ ξ n ω ∂P = A ^ n * X₀ := by
  let a : Fin n → ℝ := fun k ↦ B * Real.sqrt τ * σ * A ^ (n - 1 - k.1)
  rw [show ouIterate A B τ σ X₀ ξ n = fun ω ↦ A ^ n * X₀ + ∑ k : Fin n, a k * ξ k.1 ω from
      funext (ouIterate_eq_sum A B τ σ X₀ ξ n),
    integral_add (integrable_const _) (integrable_weighted_sum hξ_mem a), integral_const,
    probReal_univ, one_smul, integral_finsetSum Finset.univ fun k _ ↦
      ((hξ_mem k.1).integrable one_le_two).const_mul (a k)]
  simp_rw [integral_const_mul, hξ_mean, mul_zero, Finset.sum_const_zero, add_zero]

/-- Expectation of `ouPostIterate` at step `n` for centered noise: `E[X̄_n] = C Aⁿ X₀`. -/
theorem integral_ouPostIterate (A B C D τ σ X₀ : ℝ) {ξ : ℕ → Ω → ℝ}
    (hξ_mem : ∀ k, MemLp (ξ k) 2 P) (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂P = 0) (n : ℕ) :
    ∫ ω, ouPostIterate C D τ σ (ouIterate A B τ σ X₀ ξ) ξ n ω ∂P = C * A ^ n * X₀ := by
  let a : Fin n → ℝ := fun k ↦ B * Real.sqrt τ * σ * A ^ (n - 1 - k.1)
  have hmem_X : Integrable (ouIterate A B τ σ X₀ ξ n) P := by
    rw [show ouIterate A B τ σ X₀ ξ n = fun ω ↦ A ^ n * X₀ + ∑ k : Fin n, a k * ξ k.1 ω from
      funext (ouIterate_eq_sum A B τ σ X₀ ξ n)]
    exact (integrable_const _).add (integrable_weighted_sum hξ_mem a)
  rw [show ouPostIterate C D τ σ (ouIterate A B τ σ X₀ ξ) ξ n =
      fun ω ↦ C * ouIterate A B τ σ X₀ ξ n ω + (D * Real.sqrt τ * σ) * ξ n ω from
    funext (ouPostIterate_def C D τ σ (ouIterate A B τ σ X₀ ξ) ξ n),
    integral_add (hmem_X.const_mul C) (((hξ_mem n).integrable one_le_two).const_mul _),
    integral_const_mul, integral_const_mul, integral_ouIterate A B τ σ X₀ hξ_mem hξ_mean n,
    hξ_mean n]
  ring

/-- Variance of `ouIterate` at step `n` for pairwise independent unit-variance noise (`τ ≥ 0`):
`Var(X_n) = B² τ σ² ∑_{k=0}^{n-1} (A²)^k`. -/
theorem variance_ouIterate (A B : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (σ X₀ : ℝ) {ξ : ℕ → Ω → ℝ}
    (hξ_mem : ∀ k, MemLp (ξ k) 2 P) (hξ_var : ∀ k, Var[ξ k; P] = 1)
    (hξ_indep : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) P) (n : ℕ) :
    Var[ouIterate A B τ σ X₀ ξ n; P] = B ^ 2 * τ * σ ^ 2 * ∑ k ∈ Finset.range n, (A ^ 2) ^ k := by
  set a : Fin n → ℝ := fun k ↦ B * Real.sqrt τ * σ * A ^ (n - 1 - k.1)
  have hindep_fin : Pairwise fun i j : Fin n ↦ IndepFun (ξ i.1) (ξ j.1) P := fun i j hij ↦
    hξ_indep (fun heq ↦ hij (Fin.ext heq))
  have hpow : ∀ k : ℕ, (A ^ k) ^ 2 = (A ^ 2) ^ k := fun k ↦ pow_right_comm A k 2
  rw [show ouIterate A B τ σ X₀ ξ n = fun ω ↦ A ^ n * X₀ + ∑ k : Fin n, a k * ξ k.1 ω from
      funext (ouIterate_eq_sum A B τ σ X₀ ξ n),
    variance_const_add (aestronglyMeasurable_weighted_sum hξ_mem a),
    TauCeti.Probability.variance_weighted_coordinate_sum a (fun k ↦ hξ_mem k.1) hindep_fin]
  dsimp only [a]; simp_rw [hξ_var, mul_one, mul_pow, Real.sq_sqrt hτ]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ (A ^ (n - 1 - k)) ^ 2) n,
    Finset.sum_range_reflect (fun k ↦ (A ^ k) ^ 2) n]
  simp_rw [hpow]

/-- Closed-form geometric-series variance of `ouIterate` when `A² ≠ 1` and `τ ≥ 0`:
`Var(X_n) = B² τ σ² (1 - (A²)ⁿ) / (1 - A²)`. -/
theorem variance_ouIterate_eq_geom {A : ℝ} (hA : A ^ 2 ≠ 1) (B : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (σ X₀ : ℝ) {ξ : ℕ → Ω → ℝ} (hξ_mem : ∀ k, MemLp (ξ k) 2 P)
    (hξ_var : ∀ k, Var[ξ k; P] = 1)
    (hξ_indep : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) P) (n : ℕ) :
    Var[ouIterate A B τ σ X₀ ξ n; P] = B ^ 2 * τ * σ ^ 2 * ((1 - (A ^ 2) ^ n) / (1 - A ^ 2)) := by
  rw [variance_ouIterate A B hτ σ X₀ hξ_mem hξ_var hξ_indep n, geom_sum_eq hA]
  field_simp [sub_ne_zero.mpr hA.symm, sub_ne_zero.mpr hA]; ring

/-- Variance of `ouPostIterate` at step `n` (`τ ≥ 0`): `Var(X̄_n) = C² Var(X_n) + D² τ σ²`. -/
theorem variance_ouPostIterate (A B C D : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (σ X₀ : ℝ) {ξ : ℕ → Ω → ℝ}
    (hξ_mem : ∀ k, MemLp (ξ k) 2 P) (hξ_var : ∀ k, Var[ξ k; P] = 1)
    (hξ_indep : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) P) (n : ℕ) :
    Var[ouPostIterate C D τ σ (ouIterate A B τ σ X₀ ξ) ξ n; P] =
      C ^ 2 * Var[ouIterate A B τ σ X₀ ξ n; P] + D ^ 2 * τ * σ ^ 2 := by
  set a : Fin n → ℝ := fun k ↦ C * (B * Real.sqrt τ * σ * A ^ (n - 1 - k.1))
  set b : Fin (n + 1) → ℝ := Fin.snoc a (D * Real.sqrt τ * σ)
  have hsnoc : ∀ k : Fin n, b k.castSucc = a k := fun k ↦ by simp [b]
  have hlast : b (Fin.last n) = D * Real.sqrt τ * σ := by simp [b]
  have hfun : ouPostIterate C D τ σ (ouIterate A B τ σ X₀ ξ) ξ n =
      fun ω ↦ C * A ^ n * X₀ + ∑ k : Fin (n + 1), b k * ξ k.1 ω := by
    ext ω; rw [ouPostIterate_def, ouIterate_eq_sum, Fin.sum_univ_castSucc]
    simp_rw [hsnoc, hlast, Fin.val_castSucc, Fin.val_last]
    dsimp only [a]; simp_rw [mul_assoc, ← Finset.mul_sum]; ring
  have hindep_fin : Pairwise fun i j : Fin (n + 1) ↦ IndepFun (ξ i.1) (ξ j.1) P :=
    fun i j hij ↦ hξ_indep (fun heq ↦ hij (Fin.ext heq))
  have hpow : ∀ k : ℕ, (A ^ k) ^ 2 = (A ^ 2) ^ k := fun k ↦ pow_right_comm A k 2
  rw [hfun, variance_const_add (aestronglyMeasurable_weighted_sum hξ_mem b),
    TauCeti.Probability.variance_weighted_coordinate_sum b (fun k ↦ hξ_mem k.1) hindep_fin,
    Fin.sum_univ_castSucc]
  simp_rw [hξ_var, mul_one, hsnoc, hlast]; dsimp only [a]
  simp_rw [mul_pow, Real.sq_sqrt hτ, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (A ^ (n - 1 - k)) ^ 2) n,
    Finset.sum_range_reflect (fun k ↦ (A ^ k) ^ 2) n]
  simp_rw [hpow]; rw [variance_ouIterate A B hτ σ X₀ hξ_mem hξ_var hξ_indep n]

/-- Convergence of the mean of `ouIterate` to `0` when `|A| < 1`. -/
theorem tendsto_integral_ouIterate {A : ℝ} (hA : |A| < 1) (B τ σ X₀ : ℝ) {ξ : ℕ → Ω → ℝ}
    (hξ_mem : ∀ k, MemLp (ξ k) 2 P) (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂P = 0) :
    Tendsto (fun n ↦ ∫ ω, ouIterate A B τ σ X₀ ξ n ω ∂P) atTop (𝓝 0) := by
  simp_rw [integral_ouIterate A B τ σ X₀ hξ_mem hξ_mean]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hA).mul_const X₀

/-- Convergence of the mean of `ouPostIterate` to `0` when `|A| < 1`. -/
theorem tendsto_integral_ouPostIterate {A : ℝ} (hA : |A| < 1) (B C D τ σ X₀ : ℝ)
    {ξ : ℕ → Ω → ℝ} (hξ_mem : ∀ k, MemLp (ξ k) 2 P) (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂P = 0) :
    Tendsto (fun n ↦ ∫ ω, ouPostIterate C D τ σ (ouIterate A B τ σ X₀ ξ) ξ n ω ∂P)
      atTop (𝓝 0) := by
  simp_rw [integral_ouPostIterate A B C D τ σ X₀ hξ_mem hξ_mean]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hA).const_mul C).mul_const X₀

/-- Convergence of the variance of `ouIterate` to `(σ² / (2 |λ|)) R(τ λ)` when `|A| < 1`,
`τ ≥ 0`, and `λ < 0`. -/
theorem tendsto_variance_ouIterate {A : ℝ} (hA : |A| < 1) (B : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (σ : ℝ) {lam : ℝ} (hlam : lam < 0) (X₀ : ℝ) {ξ : ℕ → Ω → ℝ}
    (hξ_mem : ∀ k, MemLp (ξ k) 2 P) (hξ_var : ∀ k, Var[ξ k; P] = 1)
    (hξ_indep : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) P) :
    Tendsto (fun n ↦ Var[ouIterate A B τ σ X₀ ξ n; P]) atTop
      (𝓝 (σ ^ 2 / (2 * |lam|) * ouVarianceFactor A B (τ * lam))) := by
  have hA2_lt : |A ^ 2| < 1 := by rw [abs_pow]; nlinarith [abs_nonneg A]
  have hA2_ne : A ^ 2 ≠ 1 := fun h ↦ by rw [h, abs_one] at hA2_lt; exact lt_irrefl 1 hA2_lt
  simp_rw [variance_ouIterate_eq_geom hA2_ne B hτ σ X₀ hξ_mem hξ_var hξ_indep]
  rw [← ou_variance_limit_eq hA hlam]
  simpa only [sub_zero] using tendsto_const_nhds.mul (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hA2_lt)).div_const (1 - A ^ 2))

/-- Convergence of the variance of `ouPostIterate` to
`(σ² / (2 |λ|)) (C² R(τ λ) - 2 (τ λ) D²)` when `|A| < 1`, `τ ≥ 0`, and `λ < 0`. -/
theorem tendsto_variance_ouPostIterate {A : ℝ} (hA : |A| < 1) (B C D : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (σ : ℝ) {lam : ℝ} (hlam : lam < 0) (X₀ : ℝ) {ξ : ℕ → Ω → ℝ}
    (hξ_mem : ∀ k, MemLp (ξ k) 2 P) (hξ_var : ∀ k, Var[ξ k; P] = 1)
    (hξ_indep : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) P) :
    Tendsto (fun n ↦ Var[ouPostIterate C D τ σ (ouIterate A B τ σ X₀ ξ) ξ n; P]) atTop
      (𝓝 (σ ^ 2 / (2 * |lam|) * ouPostVarianceFactor A B C D (τ * lam))) := by
  simp_rw [variance_ouPostIterate A B C D hτ σ X₀ hξ_mem hξ_var hξ_indep]
  have hlim := tendsto_variance_ouIterate hA B hτ σ hlam X₀ hξ_mem hξ_var hξ_indep
  convert ((tendsto_const_nhds (x := C ^ 2)).mul hlim).add
    (tendsto_const_nhds (x := D ^ 2 * τ * σ ^ 2)) using 2
  rw [ouPostVarianceFactor_def, abs_of_neg hlam]; field_simp [hlam.ne]; ring

end OUMoments

/-! ### Invariant-measure order equivalences and zero-damping evaluations -/

private lemma isBigO_const_mul_sub_iff {l : Filter ℝ} {f g : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) :
    (fun z ↦ c * f z - c) =O[l] g ↔ (fun z ↦ f z - 1) =O[l] g := by
  have hfact : (fun z ↦ c * f z - c) = fun z ↦ c * (f z - 1) := by ext z; ring
  rw [hfact]
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul_left c⟩
  simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h.const_mul_left c⁻¹

/-- Order equivalence for the unpostprocessed Ornstein--Uhlenbeck invariant-measure error:
for `σ ≠ 0` and `λ ≠ 0`, `|(σ² / (2 |λ|)) R(z) - σ² / (2 |λ|)| = O(g(z))` iff
`|R(z) - 1| = O(g(z))`. -/
theorem isBigO_ouVariance_iff {l : Filter ℝ} {A B g : ℝ → ℝ} {σ lam : ℝ} (hσ : σ ≠ 0)
    (hlam : lam ≠ 0) :
    (fun z ↦ σ ^ 2 / (2 * |lam|) * ouVarianceFactor (A z) (B z) z - σ ^ 2 / (2 * |lam|))
        =O[l] g ↔
      (fun z ↦ ouVarianceFactor (A z) (B z) z - 1) =O[l] g :=
  isBigO_const_mul_sub_iff
    (div_ne_zero (pow_ne_zero 2 hσ) (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hlam)))

/-- Order equivalence for the postprocessed Ornstein--Uhlenbeck invariant-measure error:
for `σ ≠ 0` and `λ ≠ 0`, `|(σ² / (2 |λ|)) (C² R(z) - 2 z D²) - σ² / (2 |λ|)| = O(g(z))` iff
`|C² R(z) - 2 z D² - 1| = O(g(z))`. -/
theorem isBigO_ouPostVariance_iff {l : Filter ℝ} {A B C D g : ℝ → ℝ} {σ lam : ℝ} (hσ : σ ≠ 0)
    (hlam : lam ≠ 0) :
    (fun z ↦
        σ ^ 2 / (2 * |lam|) * ouPostVarianceFactor (A z) (B z) (C z) (D z) z -
          σ ^ 2 / (2 * |lam|)) =O[l] g ↔
      (fun z ↦ ouPostVarianceFactor (A z) (B z) (C z) (D z) z - 1) =O[l] g :=
  isBigO_const_mul_sub_iff
    (div_ne_zero (pow_ne_zero 2 hσ) (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hlam)))

private lemma stabA_zero_damping_aux (s : ℕ) (z : ℝ) :
    stabA s 0 z = (T ℝ s).eval (1 + z / (s : ℝ) ^ 2) := by
  rw [stabA_def, rkcStabilityPoly_zero_damping]

private lemma stabB_zero_damping_aux {s : ℕ} (hs : 1 ≤ s) (z : ℝ) :
    stabB s 0 z =
      (1 / (s : ℝ)) * (U ℝ (s - 1 : ℕ)).eval (1 + z / (s : ℝ) ^ 2) *
        (1 + z / (2 * (s : ℝ) ^ 2)) := by
  rw [stabB_def, rkcOmegaZero_zero_damping, rkcOmegaOne_zero_damping]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hU_one : (U ℝ (s - 1 : ℕ)).eval 1 = (s : ℝ) := by
    have hcast : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
      have : s - 1 + 1 = s := Nat.sub_add_cancel hs
      exact_mod_cast this
    simp [U_eval_one, hcast]
  rw [hU_one]; field_simp [hs_ne]

private lemma pskAlpha_zero_damping_aux (s : ℕ) : pskAlpha s 0 = 1 / (2 * (s : ℝ)) := by
  rw [pskAlpha_def, rkcOmegaOne_zero_damping, rkcOmegaZero_zero_damping, div_one]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [one_div, ← inv_pow, Real.sqrt_sq (inv_nonneg.mpr (Nat.cast_nonneg s))]; ring

/-- At zero damping (`ε = 0`), the Chebyshev Pell identity `one_sub_sq_mul_eval_U_sq` gives
`ouVarianceFactor (A_s(z)) (B_s(z)) z = 1 + z / (2 s²)` wherever `A_s(z)² ≠ 1`. -/
theorem ouVarianceFactor_stabA_stabB_zero_damping {s : ℕ} (hs : 1 ≤ s) {z : ℝ}
    (hA : stabA s 0 z ^ 2 ≠ 1) :
    ouVarianceFactor (stabA s 0 z) (stabB s 0 z) z = 1 + z / (2 * (s : ℝ) ^ 2) := by
  rw [ouVarianceFactor_def, stabA_zero_damping_aux, stabB_zero_damping_aux hs]
  set x : ℝ := 1 + z / (s : ℝ) ^ 2
  set u : ℝ := (U ℝ (s - 1 : ℕ)).eval x
  have hpell : (1 - x ^ 2) * u ^ 2 = 1 - ((T ℝ s).eval x) ^ 2 := by
    have h := one_sub_sq_mul_eval_U_sq ℝ (s : ℤ) x
    have hcast : ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) := by omega
    simpa [hcast] using h
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : 1 - ((T ℝ s).eval x) ^ 2 ≠ 0 := by
    rw [← stabA_zero_damping_aux s z]; exact sub_ne_zero.mpr hA.symm
  have hz_ne : z ≠ 0 := fun hz0 ↦ by simp [x, hz0] at hden_ne
  have hU_ne : u ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, mul_zero] at hpell; exact hden_ne hpell.symm
  have hfac_ne : 1 + z / (2 * (s : ℝ) ^ 2) ≠ 0 := fun h0 ↦ by
    have hz_eq : z = -(2 * (s : ℝ) ^ 2) := by field_simp [hs_ne] at h0; linarith
    have hx_eq : x = -1 := by dsimp only [x]; rw [hz_eq]; field_simp [hs_ne]; ring
    have h1x : 1 - x ^ 2 = 0 := by rw [hx_eq]; norm_num
    rw [h1x, zero_mul] at hpell; exact hden_ne hpell.symm
  have hdiff : 1 - ((T ℝ s).eval x) ^ 2 =
      -(2 * z / (s : ℝ) ^ 2) * (1 + z / (2 * (s : ℝ) ^ 2)) * u ^ 2 := by
    rw [← hpell]; dsimp only [x]; field_simp [hs_ne]; ring
  rw [hdiff]; field_simp [hs_ne, hU_ne, hfac_ne, hz_ne]

/-- At zero damping (`ε = 0`), postprocessing with `C = 1` and `D = α(s, 0) = 1 / (2 s)`
recovers the exact variance factor `1` wherever `A_s(z)² ≠ 1`. -/
theorem ouPostVarianceFactor_stabA_stabB_zero_damping {s : ℕ} (hs : 1 ≤ s) {z : ℝ}
    (hA : stabA s 0 z ^ 2 ≠ 1) :
    ouPostVarianceFactor (stabA s 0 z) (stabB s 0 z) 1 (pskAlpha s 0) z = 1 := by
  rw [ouPostVarianceFactor_def, ouVarianceFactor_stabA_stabB_zero_damping hs hA,
    pskAlpha_zero_damping_aux]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hs_ne]; ring

end Papers.arxiv_2106_09339
