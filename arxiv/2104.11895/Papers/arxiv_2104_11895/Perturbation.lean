module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Liang, Ruoyu Sun, R. Srikant,
   "Achieving Small Test Error in Mildly Overparameterized Neural Networks", arXiv:2104.11895
   (v1), https://arxiv.org/abs/2104.11895. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11895.Defs

import Mathlib.Tactic

/-!
# Inactive-Neuron Perturbation and Exhaustive Dual Search

Formalization of the dual correlation objective `dualCorr`, the inactive-neuron perturbation lemma
(`lemma::perturbation`, Appendix D), and the repaired exhaustive dual search grid
(`algo::perturb`, Section 4 and Appendix G) of *Achieving Small Test Error in Mildly
Overparameterized Neural Networks* (`arXiv:2104.11895v1`).

## Main declarations

- `Papers.arxiv_2104_11895.dualCorr`: dual correlation objective `G(u; ψ, θ)`.
- `Papers.arxiv_2104_11895.perturbationSign`, `Papers.arxiv_2104_11895.perturbNeuronA`,
  `Papers.arxiv_2104_11895.perturbNeuronU`: inactive-neuron rank-one perturbation.
- `Papers.arxiv_2104_11895.perturbation_loss_decrease`: `lemma::perturbation`, proving the
  objective decrease `- G(v; φ_{j₀}, θ) / λ₀ + 4` when `|a_{j₀}| ≤ 1 / √(4n)` and `λ₀ ≥ √n`.
- `Papers.arxiv_2104_11895.approxUnitBallGrid`,
  `Papers.arxiv_2104_11895.approxDualMaximizer`: repaired symmetric normalized exhaustive-search
  grid `𝒜` and unit-norm approximate maximizer `v*` achieving error at most `λ₀` on `‖u‖ ≤ 1`.

## Source correspondence

- Section 4 (`algo::perturb`, `text.tex:642-661`) and Appendix D (`lemma::perturbation`,
  `text.tex:1354-1424`).
- Section 4 (`text.tex:723-729`) and Appendix G (`text.tex:1654-1662`): exhaustive search over
  the active mask support.

## Formalization Notes

- `lemma::perturbation` (`text.tex:1366-1367`): the paper writes `sgn(S)`, which vanishes at
  `S = 0` and breaks `‖ũ_{j₀}‖ = 1`. Using `perturbationSign S = if 0 ≤ S then 1 else -1`
  preserves `‖ũ_{j₀}‖ = 1` everywhere and agrees with `sgn S` whenever `S ≠ 0` (including on
  `algo::perturb`, where `|S| > 5 λ₀ > 0`).
- Appendix G (`text.tex:726, 1657`): the paper's grid `𝒜_s` uses only nonnegative coordinates
  `h λ₀ / n` (`0 ≤ h ≤ ⌈λ₀⌉`), failing when an optimal vector has negative entries or when
  `λ₀ < √n`. `approxUnitBallGrid` repairs this using symmetric signed coordinates `g / K` with
  `g ∈ [-K, K]` and `K = max 1 ⌈n √r / λ₀⌉`, retaining cardinality `≤ (2K + 1)^r`.
-/

public section

noncomputable section

open scoped Real InnerProductSpace BigOperators
open Finset

namespace Papers.arxiv_2104_11895

/-! ### Dual Correlation Objective `G(u; ψ, θ)` -/

/-- Dual correlation objective
`G(u; ψ, θ) = |∑ i, ℓ'(-y_i f(x_i; θ)) y_i (⟪u, x_i ⊙ ψ⟫)_+|` (`text.tex:724, 1657`). -/
@[nolint defsWithUnderscore]
def dualCorr {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (θ : NetParams d m) (ψ : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) * y i *
    relu ⟪u, maskProd (x i) ψ⟫_ℝ|

lemma dualCorr_def {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (θ : NetParams d m)
    (ψ : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    dualCorr ℓ φ x y θ ψ u = |∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) * y i *
      relu ⟪u, maskProd (x i) ψ⟫_ℝ| := by rw [dualCorr]

lemma dualCorr_nonneg {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (θ : NetParams d m)
    (ψ : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dualCorr ℓ φ x y θ ψ u := by rw [dualCorr_def]; exact abs_nonneg _

@[simp]
lemma dualCorr_zero {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (θ : NetParams d m) (ψ : Fin d → ℝ) : dualCorr ℓ φ x y θ ψ 0 = 0 := by simp [dualCorr_def]

lemma dualCorr_smul_nonneg {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (θ : NetParams d m)
    (ψ : Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ (Fin d)) :
    dualCorr ℓ φ x y θ ψ (c • u) = c * dualCorr ℓ φ x y θ ψ u := by
  rw [dualCorr_def, dualCorr_def, ← abs_of_nonneg hc, ← abs_mul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [abs_of_nonneg hc, real_inner_smul_left, relu_mul_nonneg hc]; ring

private lemma inner_maskProd_left_eq {d : ℕ} {ψ : Fin d → ℝ} (hψ : ∀ k, ψ k = 0 ∨ ψ k = 1)
    (u x : EuclideanSpace ℝ (Fin d)) : ⟪maskProd u ψ, maskProd x ψ⟫_ℝ = ⟪u, maskProd x ψ⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, maskProd_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rcases hψ k with hk | hk <;> simp [hk]

lemma dualCorr_maskProd {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (θ : NetParams d m)
    {ψ : Fin d → ℝ} (hψ : ∀ k, ψ k = 0 ∨ ψ k = 1) (u : EuclideanSpace ℝ (Fin d)) :
    dualCorr ℓ φ x y θ ψ (maskProd u ψ) = dualCorr ℓ φ x y θ ψ u := by
  rw [dualCorr_def, dualCorr_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_maskProd_left_eq hψ u (x i)]

/-- Lipschitz continuity of `u ↦ dualCorr ℓ φ x y θ ψ u` with constant
`∑ i, ℓ'(-y_i f(x_i; θ))`. -/
lemma dualCorr_sub_le {d n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hLoss : LossAssumptions ℓ a_loss) (φ : ℕ → Fin d → ℝ)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    (θ : NetParams d m) {ψ : Fin d → ℝ} (hψ : ∀ k, ψ k = 0 ∨ ψ k = 1)
    (u v : EuclideanSpace ℝ (Fin d)) :
    |dualCorr ℓ φ x y θ ψ u - dualCorr ℓ φ x y θ ψ v| ≤
      (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i)))) * ‖u - v‖ := by
  rw [dualCorr_def, dualCorr_def]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hd_nn := hLoss.deriv_nonneg (-(y i * reluNet φ θ (x i)))
  have hy_abs : |y i| = 1 := by rcases hy i with h | h <;> simp [h]
  have hmask : ‖maskProd (x i) ψ‖ ≤ 1 := (norm_maskProd_le (x i) ψ hψ).trans (hx i)
  have hlip : |relu ⟪u, maskProd (x i) ψ⟫_ℝ - relu ⟪v, maskProd (x i) ψ⟫_ℝ| ≤ ‖u - v‖ :=
    (abs_relu_sub_relu_le _ _).trans <| by
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hmask)
  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hd_nn, hy_abs, mul_one]
  exact mul_le_mul_of_nonneg_left hlip hd_nn

/-! ### Inactive-Neuron Perturbation (`lemma::perturbation`) -/

/-- Nonvanishing sign choice `if 0 ≤ S then 1 else -1` for inactive-neuron perturbation,
agreeing with `sgn S` whenever `S ≠ 0` while preserving unit-norm weights at `S = 0`. -/
@[nolint defsWithUnderscore]
def perturbationSign (S : ℝ) : ℝ := if 0 ≤ S then 1 else -1

lemma perturbationSign_def (S : ℝ) :
    perturbationSign S = if 0 ≤ S then 1 else -1 := by rw [perturbationSign]

@[simp] lemma perturbationSign_nonneg {S : ℝ} (hS : 0 ≤ S) : perturbationSign S = 1 := by
  simp [perturbationSign_def, hS]

@[simp] lemma perturbationSign_neg {S : ℝ} (hS : S < 0) : perturbationSign S = -1 := by
  simp [perturbationSign_def, not_le.mpr hS]

@[simp] lemma perturbationSign_sq (S : ℝ) : perturbationSign S ^ 2 = 1 := by
  rcases le_or_gt 0 S with hS | hS <;> simp [hS]

@[simp] lemma abs_perturbationSign (S : ℝ) : |perturbationSign S| = 1 := by
  rcases le_or_gt 0 S with hS | hS <;> simp [hS]

lemma perturbationSign_ne_zero (S : ℝ) : perturbationSign S ≠ 0 := by
  rcases le_or_gt 0 S with hS | hS <;> simp [hS]

lemma perturbationSign_mul_self_eq_abs (S : ℝ) : perturbationSign S * S = |S| := by
  rcases le_or_gt 0 S with hS | hS <;> simp [hS, abs_of_nonneg, abs_of_neg]

lemma perturbationSign_eq_sgn {S : ℝ} (hS : S ≠ 0) : perturbationSign S = sgn S := by
  rcases lt_or_gt_of_ne hS with hlt | hgt
  · simp [hlt]
  · simp [hgt.le, sgn_pos hgt]

/-- Perturbed second-layer weights `ã` replacing `a_{j₀}` by `perturbationSign S / √λ₀`. -/
@[nolint defsWithUnderscore]
def perturbNeuronA {m : ℕ} (a : Fin m → ℝ) (j₀ : Fin m) (lambda0 S : ℝ) : Fin m → ℝ :=
  Function.update a j₀ (perturbationSign S / Real.sqrt lambda0)

lemma perturbNeuronA_def {m : ℕ} (a : Fin m → ℝ) (j₀ : Fin m) (lambda0 S : ℝ) :
    perturbNeuronA a j₀ lambda0 S =
      Function.update a j₀ (perturbationSign S / Real.sqrt lambda0) := by rw [perturbNeuronA]

@[simp] lemma perturbNeuronA_apply {m : ℕ} (a : Fin m → ℝ) (j₀ : Fin m) (lambda0 S : ℝ)
    (j : Fin m) : perturbNeuronA a j₀ lambda0 S j =
      Function.update a j₀ (perturbationSign S / Real.sqrt lambda0) j := by
  rw [perturbNeuronA_def]

lemma perturbNeuronA_self {m : ℕ} (a : Fin m → ℝ) (j₀ : Fin m) (lambda0 S : ℝ) :
    perturbNeuronA a j₀ lambda0 S j₀ = perturbationSign S / Real.sqrt lambda0 := by simp

lemma perturbNeuronA_ne {m : ℕ} (a : Fin m → ℝ) {j₀ j : Fin m} (hj : j ≠ j₀)
    (lambda0 S : ℝ) : perturbNeuronA a j₀ lambda0 S j = a j := by simp [hj]

/-- Perturbed unit directions `ũ` replacing `u_{j₀}` by `perturbationSign S • v`. -/
@[nolint defsWithUnderscore]
def perturbNeuronU {d m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) (j₀ : Fin m)
    (S : ℝ) (v : EuclideanSpace ℝ (Fin d)) : Fin m → EuclideanSpace ℝ (Fin d) :=
  Function.update u j₀ (perturbationSign S • v)

lemma perturbNeuronU_def {d m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) (j₀ : Fin m)
    (S : ℝ) (v : EuclideanSpace ℝ (Fin d)) : perturbNeuronU u j₀ S v =
      Function.update u j₀ (perturbationSign S • v) := by rw [perturbNeuronU]

@[simp] lemma perturbNeuronU_apply {d m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d))
    (j₀ : Fin m) (S : ℝ) (v : EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    perturbNeuronU u j₀ S v j = Function.update u j₀ (perturbationSign S • v) j := by
  rw [perturbNeuronU_def]

lemma perturbNeuronU_self {d m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) (j₀ : Fin m)
    (S : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    perturbNeuronU u j₀ S v j₀ = perturbationSign S • v := by simp

lemma perturbNeuronU_ne {d m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin d)) {j₀ j : Fin m}
    (hj : j ≠ j₀) (S : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    perturbNeuronU u j₀ S v j = u j := by simp [hj]

lemma norm_perturbNeuronU {d m : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin d)} (j₀ : Fin m)
    (S : ℝ) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hu : ∀ j, ‖u j‖ = 1) :
    ∀ j, ‖perturbNeuronU u j₀ S v j‖ = 1 := fun j ↦ by
  by_cases hj : j = j₀
  · subst hj; simp [norm_smul, hv]
  · simp [hj, hu j]

/-- **Lemma `lemma::perturbation` (Appendix D, `text.tex:1362-1424`)**: perturbing an inactive
neuron `|a_{j₀}| ≤ 1 / √(4n)` toward direction `v` with `‖v‖ ≤ 1` decreases the balanced
regularized empirical loss by at least `dualCorr ... v / λ₀ - 4`, whenever `λ₀ ≥ √n` and
`λ_j ∈ [0, λ₀]`. -/
theorem perturbation_loss_decrease {d n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hn : 0 < n) (hLoss : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ}
    (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    {lam : Fin m → ℝ} {lambda0 : ℝ} (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0)
    (hlam : ∀ j, lam j ∈ Set.Icc 0 lambda0)
    {u : Fin m → EuclideanSpace ℝ (Fin d)} (hu : ∀ j, ‖u j‖ = 1)
    {a : Fin m → ℝ} (j₀ : Fin m) (ha : |a j₀| ≤ 1 / Real.sqrt (4 * (n : ℝ)))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1) :
    let S : ℝ :=
      ∑ i : Fin n, deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) * y i *
        relu ⟪v, maskProd (x i) (φ j₀.1)⟫_ℝ
    balancedEmpiricalLoss ℓ φ x y lam (perturbNeuronU u j₀ S v)
        (perturbNeuronA a j₀ lambda0 S) -
      balancedEmpiricalLoss ℓ φ x y lam u a ≤
        -(dualCorr ℓ φ x y (mkBalancedParams a u) (φ j₀.1) v) / lambda0 + 4 := by
  intro S
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlam0_pos : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr hn_pos) hlam0
  let ã := perturbNeuronA a j₀ lambda0 S; let ũ := perturbNeuronU u j₀ S v
  let σ := perturbationSign S
  let f := reluNet φ (mkBalancedParams a u); let ftilde := reluNet φ (mkBalancedParams ã ũ)
  let A : Fin n → ℝ := fun i ↦ ã j₀ * relu ⟪ã j₀ • ũ j₀, maskProd (x i) (φ j₀.1)⟫_ℝ
  let B : Fin n → ℝ := fun i ↦ a j₀ * relu ⟪a j₀ • u j₀, maskProd (x i) (φ j₀.1)⟫_ℝ
  let ell' : Fin n → ℝ := fun i ↦ deriv ℓ (-(y i * f (x i)))
  have hã_sq : ã j₀ ^ 2 = 1 / lambda0 := by
    dsimp [ã]; rw [perturbNeuronA_self, div_pow, perturbationSign_sq, Real.sq_sqrt hlam0_pos.le]
  have hA_eq : ∀ i, A i = (σ / lambda0) * relu ⟪v, maskProd (x i) (φ j₀.1)⟫_ℝ := fun i ↦ by
    have hvec : ã j₀ • ũ j₀ = (1 / Real.sqrt lambda0) • v := by
      dsimp [ã, ũ]; rw [perturbNeuronA_self, perturbNeuronU_self, smul_smul,
        div_mul_eq_mul_div, ← sq, perturbationSign_sq]
    dsimp [A, ã]; rw [hvec, real_inner_smul_left, relu_mul_nonneg (by positivity),
      perturbNeuronA_self, ← mul_assoc, div_mul_div_comm, mul_one,
      Real.mul_self_sqrt hlam0_pos.le]
  have hf_diff : ∀ i, ftilde (x i) - f (x i) = A i - B i := fun i ↦ by
    dsimp [ftilde, f]; rw [reluNet_def, reluNet_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [ã, ũ, hj])
      (fun h ↦ absurd (mem_univ _) h)
  have hreg_diff : (∑ j : Fin m, lam j * ã j ^ 2) - (∑ j : Fin m, lam j * a j ^ 2) =
      lam j₀ * ã j₀ ^ 2 - lam j₀ * a j₀ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [ã, hj]) (fun h ↦ absurd (mem_univ _) h)
  have htaylor : (∑ i : Fin n, ℓ (-(y i * ftilde (x i)))) -
      (∑ i : Fin n, ℓ (-(y i * f (x i)))) ≤ ∑ i : Fin n,
        (-(ell' i * y i * A i) + ell' i * y i * B i + (1 / 2 : ℝ) * (A i - B i) ^ 2) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have ht := hLoss.sub_le_taylor (-(y i * f (x i))) (-(y i * ftilde (x i)))
    have hysq : y i ^ 2 = 1 := by rcases hy i with h | h <;> simp [h]
    rw [show -(y i * ftilde (x i)) - -(y i * f (x i)) = -(y i * (A i - B i)) by
      rw [← hf_diff i]; ring, neg_sq, mul_pow, hysq, one_mul] at ht; linarith
  simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at htaylor
  have hI1 : -(∑ i : Fin n, ell' i * y i * A i) + lam j₀ * ã j₀ ^ 2 ≤
      -(dualCorr ℓ φ x y (mkBalancedParams a u) (φ j₀.1) v) / lambda0 + 1 := by
    have hsumA : ∑ i : Fin n, ell' i * y i * A i = (σ / lambda0) * S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hA_eq i]; dsimp [S, ell', f]; ring
    rw [hsumA, dualCorr_def, div_mul_eq_mul_div, perturbationSign_mul_self_eq_abs, neg_div]
    linarith [show lam j₀ * ã j₀ ^ 2 ≤ 1 by
      rw [hã_sq, mul_one_div, div_le_one hlam0_pos]; exact (hlam j₀).2]
  have hmask_le : ∀ i : Fin n, ‖maskProd (x i) (φ j₀.1)‖ ≤ 1 := fun i ↦
    (norm_maskProd_le (x i) (φ j₀.1) (hφ j₀.1)).trans (hx i)
  have hB_abs : ∀ i : Fin n, |B i| ≤ 1 / (4 * (n : ℝ)) := fun i ↦ by
    have hrelu : relu ⟪a j₀ • u j₀, maskProd (x i) (φ j₀.1)⟫_ℝ ≤ |a j₀| :=
      (relu_le_abs _).trans <| (abs_real_inner_le_norm _ _).trans <| by
        rw [norm_smul, Real.norm_eq_abs, hu j₀, mul_one]
        exact mul_le_of_le_one_right (abs_nonneg _) (hmask_le i)
    have hB : |B i| ≤ |a j₀| ^ 2 := by
      dsimp [B]; rw [abs_mul, abs_of_nonneg (relu_nonneg _), sq]
      exact mul_le_mul_of_nonneg_left hrelu (abs_nonneg _)
    have hp := pow_le_pow_left₀ (abs_nonneg (a j₀)) ha 2
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hp; exact hB.trans hp
  have hA_abs : ∀ i : Fin n, |A i| ≤ 1 / lambda0 := fun i ↦ by
    rw [hA_eq i, abs_mul, abs_div, abs_perturbationSign, abs_of_pos hlam0_pos,
      abs_of_nonneg (relu_nonneg _)]
    exact mul_le_of_le_one_right (by positivity) <| (relu_le_abs _).trans <|
      (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans (by simpa using hmask_le i)
  have hI2 : (∑ i : Fin n, ell' i * y i * B i) - lam j₀ * a j₀ ^ 2 ≤ 1 / 4 := by
    have hsumB : ∑ i : Fin n, ell' i * y i * B i ≤ ∑ _i : Fin n, (1 / (4 * (n : ℝ))) :=
      Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans <| by
        have hy_abs : |y i| = 1 := by rcases hy i with h | h <;> simp [h]
        rw [abs_mul, abs_mul, abs_of_nonneg (hLoss.deriv_nonneg _), hy_abs, mul_one]
        exact (mul_le_mul_of_nonneg_right (hLoss.deriv_le_one _) (abs_nonneg _)).trans
          (by simpa using hB_abs i)
    linarith [mul_nonneg (hlam j₀).1 (sq_nonneg (a j₀)),
      show (∑ _i : Fin n, (1 / (4 * (n : ℝ)))) = 1 / 4 by
        simp [Finset.sum_const, nsmul_eq_mul]; field_simp]
  have hI3 : (1 / 2 : ℝ) * ∑ i : Fin n, (A i - B i) ^ 2 ≤ 2 := by
    have hlam0_sq : (n : ℝ) ≤ lambda0 ^ 2 := by
      simpa [Real.sq_sqrt hn_pos.le] using pow_le_pow_left₀ (Real.sqrt_nonneg n) hlam0 2
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ ↦ show (1 / 2 : ℝ) * (A i - B i) ^ 2 ≤ 2 / (n : ℝ) from ?_)
      |>.trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp)
    have hAsq : A i ^ 2 ≤ 1 / (n : ℝ) := by
      have hp := pow_le_pow_left₀ (abs_nonneg (A i)) (hA_abs i) 2
      rw [sq_abs, div_pow, one_pow] at hp
      exact hp.trans (one_div_le_one_div_of_le hn_pos hlam0_sq)
    have hBsq : B i ^ 2 ≤ 1 / (n : ℝ) := by
      have hp := pow_le_pow_left₀ (abs_nonneg (B i)) (hB_abs i) 2
      rw [sq_abs, div_pow, one_pow] at hp
      exact hp.trans (one_div_le_one_div_of_le hn_pos (by nlinarith [hn_ge]))
    nlinarith [sq_nonneg (A i + B i), show 1 / (n : ℝ) + 1 / (n : ℝ) = 2 / (n : ℝ) by ring]
  change ((∑ i : Fin n, ℓ (-(y i * ftilde (x i)))) + ∑ j : Fin m, lam j * ã j ^ 2) -
      ((∑ i : Fin n, ℓ (-(y i * f (x i)))) + ∑ j : Fin m, lam j * a j ^ 2) ≤ _
  linarith

/-! ### Repaired Exhaustive Dual Search Grid (Section 4 & Appendix G) -/

/-- Repaired symmetric normalized finite grid `𝒜` over the support
`{k : Fin d | ψ k = 1}` with step `1 / K`, where `K = max 1 ⌈n √r / λ₀⌉`
(repairing `text.tex:726, 1657`). -/
@[nolint defsWithUnderscore]
def approxUnitBallGrid (d r n : ℕ) (lambda0 : ℝ) (ψ : Fin d → ℝ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  let K : ℕ := max 1 (Nat.ceil ((n : ℝ) * Real.sqrt (r : ℝ) / lambda0))
  let F : Fin d → Finset ℤ := fun k ↦
    if ψ k = 1 then Finset.Icc (-(K : ℤ)) (K : ℤ) else {0}
  ((Fintype.piFinset F).image fun g : Fin d → ℤ ↦
    WithLp.toLp 2 fun k : Fin d ↦ (g k : ℝ) / (K : ℝ)).filter fun u ↦ ‖u‖ ≤ 1

lemma approxUnitBallGrid_def (d r n : ℕ) (lambda0 : ℝ) (ψ : Fin d → ℝ) :
    approxUnitBallGrid d r n lambda0 ψ =
      let K : ℕ := max 1 (Nat.ceil ((n : ℝ) * Real.sqrt (r : ℝ) / lambda0))
      let F : Fin d → Finset ℤ := fun k ↦
        if ψ k = 1 then Finset.Icc (-(K : ℤ)) (K : ℤ) else {0}
      ((Fintype.piFinset F).image fun g : Fin d → ℤ ↦
        WithLp.toLp 2 fun k : Fin d ↦ (g k : ℝ) / (K : ℝ)).filter fun u ↦ ‖u‖ ≤ 1 := by
  rw [approxUnitBallGrid]

lemma zero_mem_approxUnitBallGrid (d r n : ℕ) (lambda0 : ℝ) (ψ : Fin d → ℝ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ approxUnitBallGrid d r n lambda0 ψ := by
  rw [approxUnitBallGrid_def]
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun _ ↦ 0, ?_, ?_⟩, by simp⟩
  · refine Fintype.mem_piFinset.mpr fun k ↦ ?_; split_ifs <;> simp [Finset.mem_Icc]
  · ext k; simp

lemma approxUnitBallGrid_nonempty (d r n : ℕ) (lambda0 : ℝ) (ψ : Fin d → ℝ) :
    (approxUnitBallGrid d r n lambda0 ψ).Nonempty :=
  ⟨0, zero_mem_approxUnitBallGrid d r n lambda0 ψ⟩

lemma norm_le_one_of_mem_approxUnitBallGrid {d r n : ℕ} {lambda0 : ℝ} {ψ : Fin d → ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ approxUnitBallGrid d r n lambda0 ψ) : ‖u‖ ≤ 1 := by
  rw [approxUnitBallGrid_def] at hu; exact (Finset.mem_filter.mp hu).2

lemma eq_zero_of_mem_approxUnitBallGrid {d r n : ℕ} {lambda0 : ℝ} {ψ : Fin d → ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ approxUnitBallGrid d r n lambda0 ψ)
    {k : Fin d} (hk : ψ k ≠ 1) : u k = 0 := by
  rw [approxUnitBallGrid_def] at hu
  rcases Finset.mem_image.mp (Finset.mem_filter.mp hu).1 with ⟨g, hg, rfl⟩
  have hgk := Fintype.mem_piFinset.mp hg k; simp [hk] at hgk; simp [hgk]

lemma card_approxUnitBallGrid_le_support (d r n : ℕ) (lambda0 : ℝ) (ψ : Fin d → ℝ) :
    (approxUnitBallGrid d r n lambda0 ψ).card ≤
      (2 * max 1 (Nat.ceil ((n : ℝ) * Real.sqrt (r : ℝ) / lambda0)) + 1) ^
        (Finset.univ.filter fun k : Fin d ↦ ψ k = 1).card := by
  rw [approxUnitBallGrid_def]
  set K : ℕ := max 1 (Nat.ceil ((n : ℝ) * Real.sqrt (r : ℝ) / lambda0))
  let F : Fin d → Finset ℤ := fun k ↦ if ψ k = 1 then Finset.Icc (-(K : ℤ)) (K : ℤ) else {0}
  refine ((Finset.card_filter_le _ _).trans Finset.card_image_le).trans_eq ?_
  rw [Fintype.card_piFinset, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun k : Fin d ↦ ψ k = 1) (fun k ↦ (F k).card),
    show (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ ψ k = 1), (F k).card) =
        (2 * K + 1) ^ (Finset.univ.filter fun k : Fin d ↦ ψ k = 1).card from
      (Finset.prod_congr rfl fun k hk ↦ by
        simp only [F, (Finset.mem_filter.mp hk).2, ↓reduceIte, Int.card_Icc]; omega).trans
        (Finset.prod_const _),
    Finset.prod_eq_one fun k hk ↦ by simp [F, (Finset.mem_filter.mp hk).2], mul_one]

lemma card_approxUnitBallGrid_le {d r n : ℕ} (lambda0 : ℝ) {ψ : Fin d → ℝ}
    (hcard : (Finset.univ.filter fun k : Fin d ↦ ψ k = 1).card ≤ r) :
    (approxUnitBallGrid d r n lambda0 ψ).card ≤
      (2 * max 1 (Nat.ceil ((n : ℝ) * Real.sqrt (r : ℝ) / lambda0)) + 1) ^ r :=
  (card_approxUnitBallGrid_le_support d r n lambda0 ψ).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hcard)

private lemma truncPos_spec {K : ℕ} (hK : 0 < K) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (0 ≤ ⌊(K : ℝ) * s⌋ ∧ ⌊(K : ℝ) * s⌋ ≤ (K : ℤ)) ∧ (⌊(K : ℝ) * s⌋ : ℝ) / (K : ℝ) ≤ s ∧
      |s - (⌊(K : ℝ) * s⌋ : ℝ) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hle : (⌊(K : ℝ) * s⌋ : ℝ) ≤ (K : ℝ) * s := Int.floor_le _
  have hlt := Int.lt_floor_add_one ((K : ℝ) * s)
  refine ⟨⟨Int.floor_nonneg.mpr (mul_nonneg hK_pos.le hs0),
    Int.cast_le.mp (by simpa using hle.trans (mul_le_of_le_one_right hK_pos.le hs1))⟩,
    (div_le_iff₀ hK_pos).mpr (hle.trans_eq (mul_comm _ _)), ?_⟩
  rw [show s - (⌊(K : ℝ) * s⌋ : ℝ) / K = ((K : ℝ) * s - ⌊(K : ℝ) * s⌋) / K by field_simp,
    abs_of_nonneg (div_nonneg (by linarith) hK_pos.le)]
  exact div_le_div_of_nonneg_right (by linarith) hK_pos.le

private lemma truncGridCoord_spec {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : |t| ≤ 1) :
    let g : ℤ := if 0 ≤ t then ⌊(K : ℝ) * t⌋ else -⌊(K : ℝ) * (-t)⌋
    (-(K : ℤ) ≤ g ∧ g ≤ (K : ℤ)) ∧ |(g : ℝ) / (K : ℝ)| ≤ |t| ∧
      |t - (g : ℝ) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  intro g
  by_cases htn : 0 ≤ t
  · obtain ⟨hbd, hle, hdiff⟩ := truncPos_spec hK htn ((le_abs_self _).trans ht)
    rw [show g = ⌊(K : ℝ) * t⌋ by dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd htn h],
      abs_of_nonneg (div_nonneg (by exact_mod_cast hbd.1) hK_pos.le), abs_of_nonneg htn]
    exact ⟨⟨by omega, hbd.2⟩, hle, hdiff⟩
  · have hlt : t < 0 := lt_of_not_ge htn
    obtain ⟨hbd, hle, hdiff⟩ := truncPos_spec hK (neg_nonneg.mpr hlt.le) ((neg_le_abs _).trans ht)
    rw [show g = -⌊(K : ℝ) * (-t)⌋ by dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h htn],
      Int.cast_neg, neg_div, abs_neg,
      abs_of_nonneg (div_nonneg (by exact_mod_cast hbd.1) hK_pos.le), abs_of_neg hlt,
      sub_neg_eq_add]
    exact ⟨⟨by omega, by omega⟩, hle, by
      rwa [show t + (⌊(K : ℝ) * (-t)⌋ : ℝ) / K = -(-t - (⌊(K : ℝ) * (-t)⌋ : ℝ) / K) by ring,
        abs_neg]⟩

/-- Every projected unit-ball vector `maskProd u ψ` lies within Euclidean distance `λ₀ / n` of
some point in `approxUnitBallGrid d r n lambda0 ψ`. -/
theorem exists_approxUnitBallGrid_close {d r n : ℕ} (hn : 0 < n) {lambda0 : ℝ}
    (hlam0 : 0 < lambda0) {ψ : Fin d → ℝ} (hψ : ∀ k, ψ k = 0 ∨ ψ k = 1)
    (hcard : (Finset.univ.filter fun k : Fin d ↦ ψ k = 1).card ≤ r)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) :
    ∃ v ∈ approxUnitBallGrid d r n lambda0 ψ, ‖maskProd u ψ - v‖ ≤ lambda0 / (n : ℝ) := by
  set K : ℕ := max 1 (Nat.ceil ((n : ℝ) * Real.sqrt (r : ℝ) / lambda0))
  have hK_lt : 0 < K := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_lt
  let g : Fin d → ℤ := fun k ↦
    if ψ k = 1 then if 0 ≤ u k then ⌊(K : ℝ) * u k⌋ else -⌊(K : ℝ) * (-u k)⌋ else 0
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k : Fin d ↦ (g k : ℝ) / (K : ℝ)
  have hsp : ∀ k : Fin d, ψ k = 1 → (-(K : ℤ) ≤ g k ∧ g k ≤ (K : ℤ)) ∧
      |(g k : ℝ) / (K : ℝ)| ≤ |u k| ∧ |u k - (g k : ℝ) / (K : ℝ)| ≤ 1 / (K : ℝ) := fun k hk ↦ by
    simpa [g, hk] using truncGridCoord_spec hK_lt ((PiLp.norm_apply_le u k).trans hu)
  have hv_mem : v ∈ approxUnitBallGrid d r n lambda0 ψ := by
    have hv_norm : ‖v‖ ≤ 1 := by
      nlinarith [norm_nonneg v, show ‖v‖ ^ 2 ≤ 1 ^ 2 by
        rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_le_sum fun k _ ↦ ?_).trans ((EuclideanSpace.norm_sq_eq _).symm.trans_le
          ((pow_le_pow_left₀ (norm_nonneg _) (norm_maskProd_le u ψ hψ) 2).trans
            (pow_le_pow_left₀ (norm_nonneg _) hu 2)))
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hk : ψ k = 1
        · exact pow_le_pow_left₀ (abs_nonneg _)
            (by simpa [v, maskProd_apply, hk] using (hsp k hk).2.1) 2
        · simp [v, g, hk, sq_nonneg]]
    rw [approxUnitBallGrid_def]
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr fun k ↦ ?_,
      rfl⟩, hv_norm⟩
    by_cases hk : ψ k = 1
    · simp only [hk, ↓reduceIte, Finset.mem_Icc]; exact (hsp k hk).1
    · simp [g, hk]
  have hnorm_sq : ‖maskProd u ψ - v‖ ^ 2 ≤ (r : ℝ) / (K : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k : Fin d, ‖(maskProd u ψ - v) k‖ ^ 2
        ≤ ∑ k : Fin d, (if ψ k = 1 then (1 / (K : ℝ)) ^ 2 else 0) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [PiLp.sub_apply, Real.norm_eq_abs, maskProd_apply]
            by_cases hk : ψ k = 1
            · simp only [hk, ↓reduceIte, mul_one]
              exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [v] using (hsp k hk).2.2) 2
            · simp [(hψ k).resolve_right hk, v, g]
      _ = ∑ _k ∈ Finset.univ.filter fun k : Fin d ↦ ψ k = 1, (1 / (K : ℝ)) ^ 2 := by
          rw [← Finset.sum_filter]
      _ ≤ (r : ℝ) / (K : ℝ) ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, div_pow, one_pow, mul_one_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  have hnorm_le : ‖maskProd u ψ - v‖ ≤ Real.sqrt (r : ℝ) / (K : ℝ) := by
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (Nat.cast_nonneg r),
      Real.sqrt_sq hK_pos.le] using Real.sqrt_le_sqrt hnorm_sq
  refine ⟨v, hv_mem, hnorm_le.trans <| (div_le_div_iff₀ hK_pos (Nat.cast_pos.mpr hn)).mpr ?_⟩
  have hK_ge : (n : ℝ) * Real.sqrt (r : ℝ) / lambda0 ≤ K :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  calc Real.sqrt (r : ℝ) * n = ((n : ℝ) * Real.sqrt (r : ℝ) / lambda0) * lambda0 := by field_simp
    _ ≤ K * lambda0 := mul_le_mul_of_nonneg_right hK_ge hlam0.le
    _ = lambda0 * K := mul_comm _ _

theorem exists_approxUnitBallGrid_dualCorr_le {d r n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hn : 0 < n) {lambda0 : ℝ} (hlam0 : 0 < lambda0) (hLoss : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    {θ : NetParams d m} {ψ : Fin d → ℝ} (hψ : ∀ k, ψ k = 0 ∨ ψ k = 1)
    (hcard : (Finset.univ.filter fun k : Fin d ↦ ψ k = 1).card ≤ r)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) :
    ∃ v ∈ approxUnitBallGrid d r n lambda0 ψ,
      dualCorr ℓ φ x y θ ψ u ≤ dualCorr ℓ φ x y θ ψ v + lambda0 := by
  obtain ⟨v, hv, hdist⟩ := exists_approxUnitBallGrid_close hn hlam0 hψ hcard hu
  have hdiff := (le_abs_self _).trans (dualCorr_sub_le hLoss φ hx hy θ hψ (maskProd u ψ) v)
  have herr : (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i)))) * ‖maskProd u ψ - v‖ ≤
      lambda0 := (mul_le_mul ((Finset.sum_le_sum fun i _ ↦ hLoss.deriv_le_one _).trans_eq
        (by simp)) hdist (norm_nonneg _) (Nat.cast_nonneg n)).trans_eq
    (by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; field_simp)
  rw [dualCorr_maskProd ℓ φ x y θ hψ u] at hdiff; exact ⟨v, hv, by linarith⟩

/-- Unit-norm approximate maximizer `v*` of `dualCorr ℓ φ x y θ ψ` over `‖u‖ ≤ 1`,
computed by maximizing over `approxUnitBallGrid d r n lambda0 ψ` and normalizing. -/
@[nolint defsWithUnderscore]
def approxDualMaximizer {d n m : ℕ} [NeZero d] (r : ℕ) (lambda0 : ℝ)
    (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (θ : NetParams d m) (ψ : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  let v₀ := Classical.choose ((approxUnitBallGrid d r n lambda0 ψ).exists_max_image
    (dualCorr ℓ φ x y θ ψ) (approxUnitBallGrid_nonempty d r n lambda0 ψ))
  if v₀ = 0 then EuclideanSpace.single 0 1 else ‖v₀‖⁻¹ • v₀

lemma approxDualMaximizer_def {d n m : ℕ} [NeZero d] (r : ℕ) (lambda0 : ℝ)
    (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (θ : NetParams d m) (ψ : Fin d → ℝ) :
    approxDualMaximizer r lambda0 ℓ φ x y θ ψ =
      let v₀ := Classical.choose ((approxUnitBallGrid d r n lambda0 ψ).exists_max_image
        (dualCorr ℓ φ x y θ ψ) (approxUnitBallGrid_nonempty d r n lambda0 ψ))
      if v₀ = 0 then EuclideanSpace.single 0 1 else ‖v₀‖⁻¹ • v₀ := by rw [approxDualMaximizer]

lemma norm_approxDualMaximizer_eq_one {d n m : ℕ} [NeZero d] (r : ℕ) (lambda0 : ℝ)
    (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (θ : NetParams d m) (ψ : Fin d → ℝ) :
    ‖approxDualMaximizer r lambda0 ℓ φ x y θ ψ‖ = 1 := by
  rw [approxDualMaximizer_def]; dsimp only
  split_ifs with hv₀
  · simp [PiLp.norm_single]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]

/-- Optimality guarantee for `approxDualMaximizer` (`text.tex:728, 1661`): for every `u` with
`‖u‖ ≤ 1`, `G(u; ψ, θ) ≤ G(v*; ψ, θ) + λ₀`. -/
theorem approxDualMaximizer_spec {d n m : ℕ} [NeZero d] (r : ℕ)
    (hn : 0 < n) {lambda0 : ℝ} (hlam0 : 0 < lambda0)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hLoss : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    {θ : NetParams d m} {ψ : Fin d → ℝ} (hψ : ∀ k, ψ k = 0 ∨ ψ k = 1)
    (hcard : (Finset.univ.filter fun k : Fin d ↦ ψ k = 1).card ≤ r)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) :
    dualCorr ℓ φ x y θ ψ u ≤
      dualCorr ℓ φ x y θ ψ (approxDualMaximizer r lambda0 ℓ φ x y θ ψ) + lambda0 := by
  let hex := (approxUnitBallGrid d r n lambda0 ψ).exists_max_image
    (dualCorr ℓ φ x y θ ψ) (approxUnitBallGrid_nonempty d r n lambda0 ψ)
  have hmax := Classical.choose_spec hex; set v₀ := Classical.choose hex
  have hv₀_le_star : dualCorr ℓ φ x y θ ψ v₀ ≤
      dualCorr ℓ φ x y θ ψ (approxDualMaximizer r lambda0 ℓ φ x y θ ψ) := by
    rw [approxDualMaximizer_def]; dsimp only
    split_ifs with hv₀
    · rw [show v₀ = 0 from hv₀, dualCorr_zero]; exact dualCorr_nonneg _ _ _ _ _ _ _
    · have hnorm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
      rw [dualCorr_smul_nonneg _ _ _ _ _ _ (inv_nonneg.mpr hnorm_pos.le)]
      exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((one_le_inv₀ hnorm_pos).mpr (norm_le_one_of_mem_approxUnitBallGrid hmax.1))
        (dualCorr_nonneg _ _ _ _ _ _ _))
  obtain ⟨v, hv_mem, huv⟩ :=
    exists_approxUnitBallGrid_dualCorr_le hn hlam0 hLoss hx hy hψ hcard hu
  linarith [hmax.2 v hv_mem, hv₀_le_star]

end Papers.arxiv_2104_11895
