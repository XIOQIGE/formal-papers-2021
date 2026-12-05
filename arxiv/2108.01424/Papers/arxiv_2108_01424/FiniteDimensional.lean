module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otmane Benchiheb, Fatimaezzahra Sadek,
   Mohamed Amouch, "On super-rigid and uniformly super-rigid operators", arXiv:2108.01424,
   https://arxiv.org/abs/2108.01424. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2108_01424.UniformlySuperRigid
public import TauCeti.Analysis.Normed.Module.Complexification

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import PaperLib.LinearAlgebra.Eigenspace.Dual
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Finite-Dimensional Complex Characterization and Spectral Theory (`arXiv:2108.01424v1`, Section 4)

Formalization of the complex finite-dimensional theorem and shared spectral/Jordan-obstruction
machinery for Section 4 of *On super-rigid and uniformly super-rigid operators* by Otmane
Benchiheb, Fatimaezzahra Sadek, and Mohamed Amouch (`arXiv:2108.01424v1`, submitted 2021-08-03;
`main.tex` lines 664–832).

We prove the `(1) ⇒ (4)` direction directly under standard Lean axioms by showing that any
super-recurrent operator on a finite-dimensional normed space is invertible, cannot admit two dual
eigenvectors of distinct eigenvalue moduli, and cannot admit a length-`2` dual Jordan chain.

## Main declarations

- **Finite-dimensional invertibility and spectral semisimplicity**:
  `Papers.arxiv_2108_01424.isUnit_of_isSuperRecurrent_finiteDimensional`,
  `Papers.arxiv_2108_01424.superRecurrent_spectral_and_semisimple_of_dual_lift`,
  `Papers.arxiv_2108_01424.similarity_toEuclideanLin_transfer`,
  `Papers.arxiv_2108_01424.finrank_eigenspace_complexify_conj`,
  `Papers.arxiv_2108_01424.real_superRecurrent_spectral_and_complex_semisimple`.
- **Complex finite-dimensional characterization & item `(4)` counterexamples (`main.tex:673–691`)**:
  `Papers.arxiv_2108_01424.tfae_superRecurrent_complex_euclidean`,
  `Papers.arxiv_2108_01424.complex_diagonal_same_arg_not_superRecurrent`,
  `Papers.arxiv_2108_01424.complex_zero_diagonal_not_superRecurrent`.

## Source correspondence

Corresponds to Section 4 of `main.tex` (`arXiv:2108.01424v1`,
lines 664–755):

- Complex finite-dimensional theorem (`main.tex:673–691`):
  `Papers.arxiv_2108_01424.tfae_superRecurrent_complex_euclidean`,
  `Papers.arxiv_2108_01424.complex_diagonal_same_arg_not_superRecurrent`,
  `Papers.arxiv_2108_01424.complex_zero_diagonal_not_superRecurrent`.
- Shared dual/spectral ingredients for both complex and real finite-dimensional cases:
  `Papers.arxiv_2108_01424.isUnit_of_isSuperRecurrent_finiteDimensional`,
  `Papers.arxiv_2108_01424.superRecurrent_spectral_and_semisimple_of_dual_lift`,
  `Papers.arxiv_2108_01424.similarity_toEuclideanLin_transfer`,
  `Papers.arxiv_2108_01424.finrank_eigenspace_complexify_conj`,
  `Papers.arxiv_2108_01424.real_superRecurrent_spectral_and_complex_semisimple`.

## Formalization notes

1. Terminology at `main.tex:407, 456, 689` (`arXiv:2108.01424v1`): item `(4)` at `main.tex:689`
   writes "entries of the same argument" instead of equal positive modulus `‖z‖ = R > 0`
   (`main.tex:696`). On $\mathbb{C}^2$, $\mathrm{diag}(1, 2)$ has nonzero entries of equal
   `Complex.arg` (`0`) yet is not super-recurrent, whereas $\mathrm{diag}(1, -1)$ is uniformly
   super-rigid despite distinct arguments `0 ≠ π`
   (`complex_diagonal_same_arg_not_superRecurrent`); and on $\mathbb{C}^1$, $\mathrm{diag}(0)$
   has constant modulus $R = 0$ and equal argument yet is not super-recurrent
   (`complex_zero_diagonal_not_superRecurrent`).
2. Typo at `main.tex:753` (`arXiv:2108.01424v1`): writes `n_k λ_{j_0 - 1}^{n_k}` instead of
   `n_k λ_{j_0}^{n_k - 1}`.
-/

@[expose] public section

namespace Papers.arxiv_2108_01424

open Dynamics

section FiniteDimensionalSpectral

/-- On a finite-dimensional normed space over `[RCLike 𝕜]`, every super-recurrent operator is a
unit in `X →L[𝕜] X`. -/
lemma isUnit_of_isSuperRecurrent_finiteDimensional
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [FiniteDimensional 𝕜 X] {T : X →L[𝕜] X} (hT : IsSuperRecurrent T) :
    IsUnit T := by
  have hrange : LinearMap.range T.toLinearMap = ⊤ := by
    by_contra hne
    let W : Submodule 𝕜 X := LinearMap.range T.toLinearMap
    have hclosed : IsClosed (W : Set X) := Submodule.isClosed_of_finiteDimensional W
    have hopen : IsOpen (W : Set X)ᶜ := hclosed.isOpen_compl
    have hne_set : (W : Set X)ᶜ.Nonempty := by
      rw [Set.nonempty_compl]
      intro huniv
      apply hne
      rw [eq_top_iff]
      intro x _
      exact Set.eq_univ_iff_forall.mp huniv x
    obtain ⟨c, n, hn, x, _, hmem⟩ := isSuperRecurrent_iff_exists.mp hT _ hopen hne_set
    have hpow_mem : (T ^ n) x ∈ W := by
      have hn_eq : n = 1 + (n - 1) := by omega
      rw [hn_eq, pow_add, pow_one, mul_apply_eq_comp]
      exact ⟨(T ^ (n - 1)) x, rfl⟩
    exact hmem (W.smul_mem c hpow_mem)
  have hsurj : Function.Surjective T.toLinearMap := LinearMap.range_eq_top.mp hrange
  have hinj : Function.Injective T.toLinearMap := LinearMap.injective_iff_surjective.mpr hsurj
  let eₗ : X ≃ₗ[𝕜] X := LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩
  let e : X ≃L[𝕜] X := eₗ.toContinuousLinearEquiv
  refine ⟨⟨(e : X →L[𝕜] X), (e.symm : X →L[𝕜] X), ?_, ?_⟩, ?_⟩
  · ext x; simp [e]
  · ext x; simp [e]
  · ext x; rfl

private lemma same_modulus_of_dual_eigenvectors_lt
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {T : X →L[𝕜] X} (hT : IsSuperRecurrent T)
    {Φ₁ Φ₂ : X →L[𝕜] ℂ} (h1_ne : Φ₁ ≠ 0) (h2_ne : Φ₂ ≠ 0)
    {ν₁ ν₂ : ℂ} (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0)
    (h1 : ∀ x : X, Φ₁ (T x) = ν₁ * Φ₁ x) (h2 : ∀ x : X, Φ₂ (T x) = ν₂ * Φ₂ x)
    (hlt : ‖ν₁‖ < ‖ν₂‖) :
    False := by
  have hx₁ : ∃ x₁ : X, Φ₁ x₁ ≠ 0 := by
    by_contra h0; push Not at h0; exact h1_ne (ContinuousLinearMap.ext h0)
  have hx₂ : ∃ x₂ : X, Φ₂ x₂ ≠ 0 := by
    by_contra h0; push Not at h0; exact h2_ne (ContinuousLinearMap.ext h0)
  obtain ⟨x₁, hx₁⟩ := hx₁
  obtain ⟨x₂, hx₂⟩ := hx₂
  have hx₀ : ∃ x₀ : X, Φ₁ x₀ ≠ 0 ∧ Φ₂ x₀ ≠ 0 := by
    by_cases h21 : Φ₂ x₁ ≠ 0
    · exact ⟨x₁, hx₁, h21⟩
    · push Not at h21
      by_cases h12 : Φ₁ x₂ ≠ 0
      · exact ⟨x₂, h12, hx₂⟩
      · push Not at h12
        refine ⟨x₁ + x₂, ?_, ?_⟩
        · rw [map_add, h12, add_zero]; exact hx₁
        · rw [map_add, h21, zero_add]; exact hx₂
  obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hx₀
  have hν₁_pos : 0 < ‖ν₁‖ := norm_pos_iff.mpr hν₁
  have hν₂_pos : 0 < ‖ν₂‖ := norm_pos_iff.mpr hν₂
  let δ : ℝ := (‖ν₂‖ - ‖ν₁‖) / (4 * (‖ν₂‖ + ‖ν₁‖))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_one (by positivity)]
    linarith
  have hδ_sq : (1 + δ) ^ 2 * ‖ν₁‖ < (1 - δ) ^ 2 * ‖ν₂‖ := by
    have hid : (1 - δ) ^ 2 * ‖ν₂‖ - (1 + δ) ^ 2 * ‖ν₁‖ =
        (‖ν₂‖ - ‖ν₁‖) + δ ^ 2 * (‖ν₂‖ - ‖ν₁‖) - 2 * δ * (‖ν₂‖ + ‖ν₁‖) := by ring
    have h2δ : 2 * δ * (‖ν₂‖ + ‖ν₁‖) = (‖ν₂‖ - ‖ν₁‖) / 2 := by
      dsimp only [δ]
      have hne_sum : ‖ν₂‖ + ‖ν₁‖ ≠ 0 := by positivity
      field_simp [hne_sum]
      ring
    have hdiff_pos : 0 < ‖ν₂‖ - ‖ν₁‖ := sub_pos.mpr hlt
    have hsq_pos : 0 ≤ δ ^ 2 * (‖ν₂‖ - ‖ν₁‖) := mul_nonneg (sq_nonneg δ) hdiff_pos.le
    linarith
  let U : Set X :=
    {x : X | ‖Φ₁ x - Φ₁ x₀‖ < δ * ‖Φ₁ x₀‖ ∧ ‖Φ₂ x - Φ₂ x₀‖ < δ * ‖Φ₂ x₀‖}
  have hU_open : IsOpen U :=
    (isOpen_lt (Φ₁.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt (Φ₂.continuous.sub continuous_const).norm continuous_const)
  have hU_ne : U.Nonempty := ⟨x₀, by
    simp only [U, Set.mem_ofPred_eq, sub_self, norm_zero]
    exact ⟨mul_pos hδ_pos (norm_pos_iff.mpr hx₀₁), mul_pos hδ_pos (norm_pos_iff.mpr hx₀₂)⟩⟩
  obtain ⟨c, n, hn, x, hxU, hyU⟩ := isSuperRecurrent_iff_exists.mp hT U hU_open hU_ne
  let y : X := c • (T ^ n) x
  have hpow₁ : ∀ m : ℕ, Φ₁ ((T ^ m) x) = ν₁ ^ m * Φ₁ x := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, h1, ih, pow_succ']
      ring
  have hpow₂ : ∀ m : ℕ, Φ₂ ((T ^ m) x) = ν₂ ^ m * Φ₂ x := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, h2, ih, pow_succ']
      ring
  have hnorm_y₁ : ‖Φ₁ y‖ = ‖c‖ * ‖ν₁‖ ^ n * ‖Φ₁ x‖ := by
    dsimp only [y]
    rw [map_smul, hpow₁, norm_smul, norm_mul, norm_pow, mul_assoc]
  have hnorm_y₂ : ‖Φ₂ y‖ = ‖c‖ * ‖ν₂‖ ^ n * ‖Φ₂ x‖ := by
    dsimp only [y]
    rw [map_smul, hpow₂, norm_smul, norm_mul, norm_pow, mul_assoc]
  have hcross : ‖ν₁‖ ^ n * ‖Φ₂ y‖ * ‖Φ₁ x‖ = ‖ν₂‖ ^ n * ‖Φ₁ y‖ * ‖Φ₂ x‖ := by
    rw [hnorm_y₁, hnorm_y₂]
    ring
  have hbounds : ∀ {Φ : X →L[𝕜] ℂ} {z : X},
      ‖Φ z - Φ x₀‖ < δ * ‖Φ x₀‖ →
      (1 - δ) * ‖Φ x₀‖ < ‖Φ z‖ ∧ ‖Φ z‖ < (1 + δ) * ‖Φ x₀‖ := fun {Φ z} hz ↦ by
    have h1_le : ‖Φ x₀‖ - ‖Φ z‖ ≤ ‖Φ z - Φ x₀‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (Φ x₀) (Φ z)
    have h2_le : ‖Φ z‖ - ‖Φ x₀‖ ≤ ‖Φ z - Φ x₀‖ := norm_sub_norm_le (Φ z) (Φ x₀)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hx₁_lo, hx₁_hi⟩ := hbounds hxU.1
  obtain ⟨hx₂_lo, hx₂_hi⟩ := hbounds hxU.2
  obtain ⟨hy₁_lo, _⟩ := hbounds hyU.1
  obtain ⟨_, hy₂_hi⟩ := hbounds hyU.2
  have h1d_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hrhs_pos : 0 < (1 - δ) * ‖Φ₂ x₀‖ := mul_pos h1d_pos (norm_pos_iff.mpr hx₀₂)
  have hx₁_pos : 0 < ‖Φ₁ x‖ :=
    (mul_pos h1d_pos (norm_pos_iff.mpr hx₀₁)).trans hx₁_lo
  have hprod_hi : ‖Φ₂ y‖ * ‖Φ₁ x‖ < (1 + δ) ^ 2 * (‖Φ₂ x₀‖ * ‖Φ₁ x₀‖) := by
    have hm := mul_lt_mul hy₂_hi hx₁_hi.le hx₁_pos (by positivity)
    linarith
  have hprod_lo : (1 - δ) ^ 2 * (‖Φ₂ x₀‖ * ‖Φ₁ x₀‖) < ‖Φ₁ y‖ * ‖Φ₂ x‖ := by
    have hm := mul_lt_mul hy₁_lo hx₂_lo.le hrhs_pos (norm_nonneg _)
    linarith
  have hpow_ratio : (1 + δ) ^ 2 * ‖ν₁‖ ^ n < (1 - δ) ^ 2 * ‖ν₂‖ ^ n := by
    have hn_eq : n = 1 + (n - 1) := by omega
    rw [hn_eq, pow_add, pow_one, pow_add, pow_one]
    have hpow_le : ‖ν₁‖ ^ (n - 1) ≤ ‖ν₂‖ ^ (n - 1) :=
      pow_le_pow_left₀ hν₁_pos.le hlt.le (n - 1)
    have hpos_pow : 0 < ‖ν₁‖ ^ (n - 1) := pow_pos hν₁_pos _
    calc
      (1 + δ) ^ 2 * (‖ν₁‖ * ‖ν₁‖ ^ (n - 1))
          = ((1 + δ) ^ 2 * ‖ν₁‖) * ‖ν₁‖ ^ (n - 1) := by ring
      _ < ((1 - δ) ^ 2 * ‖ν₂‖) * ‖ν₁‖ ^ (n - 1) :=
          mul_lt_mul_of_pos_right hδ_sq hpos_pow
      _ ≤ ((1 - δ) ^ 2 * ‖ν₂‖) * ‖ν₂‖ ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (1 - δ) ^ 2 * (‖ν₂‖ * ‖ν₂‖ ^ (n - 1)) := by ring
  have hA_pos : 0 < ‖Φ₂ x₀‖ * ‖Φ₁ x₀‖ :=
    mul_pos (norm_pos_iff.mpr hx₀₂) (norm_pos_iff.mpr hx₀₁)
  have hleft : ‖ν₁‖ ^ n * (‖Φ₂ y‖ * ‖Φ₁ x‖) <
      ‖ν₁‖ ^ n * ((1 + δ) ^ 2 * (‖Φ₂ x₀‖ * ‖Φ₁ x₀‖)) :=
    mul_lt_mul_of_pos_left hprod_hi (pow_pos hν₁_pos n)
  have hmid : ‖ν₁‖ ^ n * ((1 + δ) ^ 2 * (‖Φ₂ x₀‖ * ‖Φ₁ x₀‖)) <
      ‖ν₂‖ ^ n * ((1 - δ) ^ 2 * (‖Φ₂ x₀‖ * ‖Φ₁ x₀‖)) := by
    have := mul_lt_mul_of_pos_right hpow_ratio hA_pos
    linarith
  have hright : ‖ν₂‖ ^ n * ((1 - δ) ^ 2 * (‖Φ₂ x₀‖ * ‖Φ₁ x₀‖)) <
      ‖ν₂‖ ^ n * (‖Φ₁ y‖ * ‖Φ₂ x‖) :=
    mul_lt_mul_of_pos_left hprod_lo (pow_pos hν₂_pos n)
  linarith

private lemma same_modulus_of_dual_eigenvectors
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {T : X →L[𝕜] X} (hT : IsSuperRecurrent T)
    {Ψ₁ Ψ₂ : X →L[𝕜] ℂ} (hΨ₁_ne : Ψ₁ ≠ 0) (hΨ₂_ne : Ψ₂ ≠ 0)
    {μ₁ μ₂ : ℂ} (hμ₁_ne : μ₁ ≠ 0) (hμ₂_ne : μ₂ ≠ 0)
    (hΨ₁ : ∀ x : X, Ψ₁ (T x) = μ₁ * Ψ₁ x) (hΨ₂ : ∀ x : X, Ψ₂ (T x) = μ₂ * Ψ₂ x) :
    ‖μ₁‖ = ‖μ₂‖ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h12 | h21
  · exact same_modulus_of_dual_eigenvectors_lt hT hΨ₁_ne hΨ₂_ne hμ₁_ne hμ₂_ne hΨ₁ hΨ₂ h12
  · exact same_modulus_of_dual_eigenvectors_lt hT hΨ₂_ne hΨ₁_ne hμ₂_ne hμ₁_ne hΨ₂ hΨ₁ h21

private lemma no_jordan_block_of_dual_chain
    {𝕜 X : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {T : X →L[𝕜] X} (hT : IsSuperRecurrent T)
    {Ψ Φ : X →L[𝕜] ℂ} (hΨ_ne : Ψ ≠ 0) {μ : ℂ} (hμ : μ ≠ 0)
    (hΨ : ∀ x : X, Ψ (T x) = μ * Ψ x) (hΦ : ∀ x : X, Φ (T x) = μ * Φ x + Ψ x) :
    False := by
  have hx₀ : ∃ x₀ : X, Ψ x₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hΨ_ne (ContinuousLinearMap.ext h0)
  obtain ⟨x₀, hx₀⟩ := hx₀
  let q : ℂ := Φ x₀ / Ψ x₀
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  have hΨ₀_pos : 0 < ‖Ψ x₀‖ := norm_pos_iff.mpr hx₀
  let ε : ℝ := ‖Ψ x₀‖ / (4 * ‖μ‖)
  have hε_pos : 0 < ε := by positivity
  let U : Set X := {x : X | ‖Ψ x - Ψ x₀‖ < ‖Ψ x₀‖ / 2 ∧ ‖Φ x - q * Ψ x‖ < ε}
  have hU_open : IsOpen U :=
    (isOpen_lt (Ψ.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt (Φ.continuous.sub (continuous_const.mul Ψ.continuous)).norm continuous_const)
  have hU_ne : U.Nonempty := ⟨x₀, by
    simp only [U, Set.mem_ofPred_eq, sub_self, norm_zero, q, div_mul_cancel₀ _ hx₀]
    exact ⟨half_pos hΨ₀_pos, hε_pos⟩⟩
  obtain ⟨c, n, hn, x, hxU, hyU⟩ := isSuperRecurrent_iff_exists.mp hT U hU_open hU_ne
  let y : X := c • (T ^ n) x
  have hpowΨ : ∀ m : ℕ, Ψ ((T ^ m) x) = μ ^ m * Ψ x := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, hΨ, ih, pow_succ']
      ring
  have hpowΦ : ∀ m : ℕ, μ * Φ ((T ^ m) x) = μ ^ (m + 1) * Φ x + (m : ℂ) * μ ^ m * Ψ x :=
    fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, hΦ, hpowΨ]
        push_cast
        linear_combination μ * ih
  have hcΨ : Ψ y = algebraMap 𝕜 ℂ c * (μ ^ n * Ψ x) := by
    dsimp only [y]
    rw [map_smul, hpowΨ]
    exact Algebra.smul_def c _
  have hμΦy : μ * Φ y = algebraMap 𝕜 ℂ c * (μ ^ (n + 1) * Φ x + (n : ℂ) * μ ^ n * Ψ x) := by
    dsimp only [y]
    rw [map_smul, Algebra.smul_def]
    calc
      μ * (algebraMap 𝕜 ℂ c * Φ ((T ^ n) x)) = algebraMap 𝕜 ℂ c * (μ * Φ ((T ^ n) x)) := by ring
      _ = algebraMap 𝕜 ℂ c * (μ ^ (n + 1) * Φ x + (n : ℂ) * μ ^ n * Ψ x) := by rw [hpowΦ]
  have halg : μ * (Φ y * Ψ x - Φ x * Ψ y) = (n : ℂ) * Ψ y * Ψ x := by
    calc
      μ * (Φ y * Ψ x - Φ x * Ψ y) = (μ * Φ y) * Ψ x - μ * Φ x * Ψ y := by ring
      _ = algebraMap 𝕜 ℂ c * (μ ^ (n + 1) * Φ x + (n : ℂ) * μ ^ n * Ψ x) * Ψ x -
          μ * Φ x * (algebraMap 𝕜 ℂ c * (μ ^ n * Ψ x)) := by rw [hμΦy, hcΨ]
      _ = (n : ℂ) * (algebraMap 𝕜 ℂ c * (μ ^ n * Ψ x)) * Ψ x := by ring
      _ = (n : ℂ) * Ψ y * Ψ x := by rw [← hcΨ]
  have hdiff : Φ y * Ψ x - Φ x * Ψ y =
      (Φ y - q * Ψ y) * Ψ x - (Φ x - q * Ψ x) * Ψ y := by ring
  have hx_lb : ‖Ψ x₀‖ / 2 < ‖Ψ x‖ := by
    have h := norm_sub_norm_le (Ψ x₀) (Ψ x)
    rw [norm_sub_rev] at h
    linarith [hxU.1]
  have hy_lb : ‖Ψ x₀‖ / 2 < ‖Ψ y‖ := by
    have h := norm_sub_norm_le (Ψ x₀) (Ψ y)
    rw [norm_sub_rev] at h
    linarith [hyU.1]
  have hΨx_pos : 0 < ‖Ψ x‖ := by linarith
  have hΨy_pos : 0 < ‖Ψ y‖ := by linarith
  have hnorm_lhs : ‖μ * (Φ y * Ψ x - Φ x * Ψ y)‖ = (n : ℝ) * ‖Ψ y‖ * ‖Ψ x‖ := by
    rw [halg, norm_mul, norm_mul, Complex.norm_natCast]
  have hnorm_rhs : ‖μ * (Φ y * Ψ x - Φ x * Ψ y)‖ <
      ‖μ‖ * (ε * ‖Ψ x‖ + ε * ‖Ψ y‖) := by
    rw [norm_mul, hdiff]
    refine mul_lt_mul_of_pos_left ?_ hμ_pos
    calc
      ‖(Φ y - q * Ψ y) * Ψ x - (Φ x - q * Ψ x) * Ψ y‖
          ≤ ‖(Φ y - q * Ψ y) * Ψ x‖ + ‖(Φ x - q * Ψ x) * Ψ y‖ := norm_sub_le _ _
      _ = ‖Φ y - q * Ψ y‖ * ‖Ψ x‖ + ‖Φ x - q * Ψ x‖ * ‖Ψ y‖ := by rw [norm_mul, norm_mul]
      _ < ε * ‖Ψ x‖ + ε * ‖Ψ y‖ :=
          add_lt_add (mul_lt_mul_of_pos_right hyU.2 hΨx_pos)
            (mul_lt_mul_of_pos_right hxU.2 hΨy_pos)
  have hμε : ‖μ‖ * (ε * ‖Ψ x‖ + ε * ‖Ψ y‖) = (‖Ψ x₀‖ / 4) * (‖Ψ x‖ + ‖Ψ y‖) := by
    dsimp only [ε]
    field_simp [hμ_pos.ne']
  have hcmp : (‖Ψ x₀‖ / 4) * (‖Ψ x‖ + ‖Ψ y‖) < ‖Ψ y‖ * ‖Ψ x‖ := by nlinarith
  have hn_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hge : ‖Ψ y‖ * ‖Ψ x‖ ≤ (n : ℝ) * ‖Ψ y‖ * ‖Ψ x‖ := by
    simpa [one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hn_le (mul_nonneg hΨy_pos.le hΨx_pos.le)
  linarith

private lemma genEigenspace_le_eigenspace_of_genEigenspace_two_le
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (μ : K) (h2 : f.genEigenspace μ 2 ≤ f.genEigenspace μ 1)
    (k : ℕ) : f.genEigenspace μ k ≤ f.genEigenspace μ 1 := by
  induction k with
  | zero =>
    intro x hx
    rw [Module.End.mem_genEigenspace_nat, pow_zero, LinearMap.mem_ker] at hx
    change x = 0 at hx
    subst hx
    exact Submodule.zero_mem _
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · exact le_rfl
    · intro x hx
      rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hx
      have hx2 : ((f - μ • 1) ^ (k - 1)) x ∈ f.genEigenspace μ (2 : ℕ) := by
        rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_add]
        have hsum : 2 + (k - 1) = k + 1 := by omega
        rwa [hsum]
      have hx1 : ((f - μ • 1) ^ (k - 1)) x ∈ f.genEigenspace μ (1 : ℕ) := h2 hx2
      rw [Module.End.mem_genEigenspace_nat, pow_one, LinearMap.mem_ker] at hx1
      have hxk : x ∈ f.genEigenspace μ k := by
        rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker,
          show k = 1 + (k - 1) by omega, pow_add, pow_one, mul_apply_eq_comp]
        exact hx1
      exact ih hxk

private lemma iSup_eigenspace_eq_top_of_no_length_two_chain
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f : Module.End ℂ V)
    (hchain : ∀ μ : ℂ, f.genEigenspace μ 2 ≤ f.genEigenspace μ 1) :
    ⨆ μ : ℂ, f.eigenspace μ = ⊤ := by
  have htop : ⨆ μ : ℂ, f.maxGenEigenspace μ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top f
  rw [eq_top_iff, ← htop]
  refine iSup_mono fun μ ↦ ?_
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
  exact genEigenspace_le_eigenspace_of_genEigenspace_two_le f μ (hchain μ) _

/-- Given a super-recurrent operator `T` on a `[RCLike 𝕜]` normed space `X`, a complex finite-
dimensional endomorphism `f : Module.End ℂ V` without eigenvalue `0`, and an intertwining lift
from `Module.Dual ℂ V` to `X →L[𝕜] ℂ`, all complex eigenvalues of `f` share a single positive
modulus `R > 0` and the complex eigenspaces of `f` span `V`. -/
lemma superRecurrent_spectral_and_semisimple_of_dual_lift
    {𝕜 X V : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : X →L[𝕜] X} (hT : IsSuperRecurrent T)
    (f : Module.End ℂ V) (h0 : ¬ f.HasEigenvalue 0)
    (ι : X → V) (lift : Module.Dual ℂ V → (X →L[𝕜] ℂ))
    (hlift_apply : ∀ φ x, lift φ x = φ (ι x))
    (hlift_inj : ∀ φ : Module.Dual ℂ V, lift φ = 0 → φ = 0)
    (hι_comm : ∀ x : X, f (ι x) = ι (T x)) :
    (∃ R : ℝ, 0 < R ∧ ∀ μ : ℂ, f.HasEigenvalue μ → ‖μ‖ = R) ∧
      ⨆ μ : ℂ, f.eigenspace μ = ⊤ := by
  let fDual : Module.End ℂ (Module.Dual ℂ V) := f.dualMap
  have hsame : ∀ μ₁ μ₂ : ℂ, f.HasEigenvalue μ₁ → f.HasEigenvalue μ₂ → ‖μ₁‖ = ‖μ₂‖ := by
    intro μ₁ μ₂ hμ₁ hμ₂
    have h1d : fDual.HasEigenvalue μ₁ := (Module.End.hasEigenvalue_dualMap_iff f μ₁).mpr hμ₁
    have h2d : fDual.HasEigenvalue μ₂ := (Module.End.hasEigenvalue_dualMap_iff f μ₂).mpr hμ₂
    obtain ⟨φ₁, hφ₁⟩ := h1d.exists_hasEigenvector
    obtain ⟨φ₂, hφ₂⟩ := h2d.exists_hasEigenvector
    have hΨ₁_ne : lift φ₁ ≠ 0 := fun hz ↦ hφ₁.2 (hlift_inj φ₁ hz)
    have hΨ₂_ne : lift φ₂ ≠ 0 := fun hz ↦ hφ₂.2 (hlift_inj φ₂ hz)
    have hμ₁_ne : μ₁ ≠ 0 := fun hz ↦ h0 (hz ▸ hμ₁)
    have hμ₂_ne : μ₂ ≠ 0 := fun hz ↦ h0 (hz ▸ hμ₂)
    have h1_act : ∀ x, lift φ₁ (T x) = μ₁ * lift φ₁ x := fun x ↦ by
      rw [hlift_apply, hlift_apply, ← hι_comm]
      exact DFunLike.congr_fun hφ₁.apply_eq_smul (ι x)
    have h2_act : ∀ x, lift φ₂ (T x) = μ₂ * lift φ₂ x := fun x ↦ by
      rw [hlift_apply, hlift_apply, ← hι_comm]
      exact DFunLike.congr_fun hφ₂.apply_eq_smul (ι x)
    exact same_modulus_of_dual_eigenvectors hT hΨ₁_ne hΨ₂_ne hμ₁_ne hμ₂_ne h1_act h2_act
  have hspec : ∃ R : ℝ, 0 < R ∧ ∀ μ : ℂ, f.HasEigenvalue μ → ‖μ‖ = R := by
    by_cases hex : ∃ μ₀ : ℂ, f.HasEigenvalue μ₀
    · obtain ⟨μ₀, hμ₀⟩ := hex
      have hμ₀_ne : μ₀ ≠ 0 := fun hz ↦ h0 (hz ▸ hμ₀)
      exact ⟨‖μ₀‖, norm_pos_iff.mpr hμ₀_ne, fun μ hμ ↦ hsame μ μ₀ hμ hμ₀⟩
    · push Not at hex
      exact ⟨1, one_pos, fun μ hμ ↦ absurd hμ (hex μ)⟩
  have hsemi : ⨆ μ : ℂ, f.eigenspace μ = ⊤ := by
    refine iSup_eigenspace_eq_top_of_no_length_two_chain f fun μ x hx ↦ ?_
    by_contra hx1
    have hlt : f.genEigenspace μ 1 < f.genEigenspace μ 2 :=
      lt_of_le_of_ne ((f.genEigenspace μ).monotone (by norm_num : (1 : ℕ∞) ≤ 2))
        (fun heq ↦ hx1 (heq ▸ hx))
    have hlt_dual : Module.End.genEigenspace fDual μ 1 <
        Module.End.genEigenspace fDual μ 2 := by
      rw [lt_iff_le_and_ne]
      exact ⟨(Module.End.genEigenspace_dualMap_le_iff f μ 1 2).mpr hlt.le,
        fun heq ↦ hlt.ne ((Module.End.genEigenspace_dualMap_eq_iff f μ 1 2).mp heq)⟩
    obtain ⟨φ, hφ₂, hφ₁⟩ := IsConcreteLE.exists_of_lt hlt_dual
    rw [← Nat.cast_two, Module.End.mem_genEigenspace_nat] at hφ₂
    rw [← Nat.cast_one, Module.End.mem_genEigenspace_nat, pow_one] at hφ₁
    let ψ : Module.Dual ℂ V := (fDual - μ • 1) φ
    have hψ_ne : ψ ≠ 0 := by simpa [ψ] using hφ₁
    have hψ_eig : (fDual - μ • 1) ψ = 0 := by
      rw [LinearMap.mem_ker, sq, mul_apply_eq_comp] at hφ₂
      exact hφ₂
    have hdual_eig : fDual.HasEigenvalue μ := by
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hψ_ne⟩
      rw [Module.End.mem_eigenspace_iff]
      exact sub_eq_zero.mp hψ_eig
    have hμ_ne : μ ≠ 0 := fun hz ↦
      h0 ((Module.End.hasEigenvalue_dualMap_iff f μ).mp hdual_eig |> (hz ▸ ·))
    have hΨ_ne : lift ψ ≠ 0 := fun hz ↦ hψ_ne (hlift_inj ψ hz)
    have hΨ_act : ∀ y, lift ψ (T y) = μ * lift ψ y := fun y ↦ by
      rw [hlift_apply, hlift_apply, ← hι_comm]
      exact DFunLike.congr_fun (sub_eq_zero.mp hψ_eig) (ι y)
    have hΦ_act : ∀ y, lift φ (T y) = μ * lift φ y + lift ψ y := fun y ↦ by
      rw [hlift_apply, hlift_apply, hlift_apply, ← hι_comm]
      have h' : φ (f (ι y)) - μ * φ (ι y) = ψ (ι y) :=
        DFunLike.congr_fun (show fDual φ - μ • φ = ψ from rfl) (ι y)
      exact (sub_eq_iff_eq_add.mp h').trans (add_comm _ _)
    exact no_jordan_block_of_dual_chain hT hΨ_ne hμ_ne hΨ_act hΦ_act
  exact ⟨hspec, hsemi⟩

/-- Matrix similarity over `[RCLike 𝕜]` on `EuclideanSpace 𝕜 (Fin d)` transfers uniform
super-rigidity from the target matrix `B` back to `T`. -/
lemma similarity_toEuclideanLin_transfer
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {T : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)}
    {P B : Matrix (Fin d) (Fin d) 𝕜} (hP : IsUnit P.det)
    (hsim : P⁻¹ * LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis
      (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis T.toLinearMap * P = B)
    (hB : IsUniformlySuperRigid B.toEuclideanLin.toContinuousLinearMap) :
    IsUniformlySuperRigid T := by
  let std := (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis
  let A := LinearMap.toMatrix std std T.toLinearMap
  have hAT : A.toEuclideanLin.toContinuousLinearMap = T := by
    ext x i
    have h1 : A.toEuclideanLin = T.toLinearMap := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact Matrix.toLin_toMatrix std std T.toLinearMap
    exact congrArg (fun v : EuclideanSpace 𝕜 (Fin d) ↦ v i) (DFunLike.congr_fun h1 x)
  have hAP : A * P = P * B := by
    calc
      A * P = (P * P⁻¹) * (A * P) := by rw [Matrix.mul_nonsing_inv P hP, Matrix.one_mul]
      _ = P * (P⁻¹ * A * P) := by simp only [Matrix.mul_assoc]
      _ = P * B := by rw [hsim]
  have hmul : ∀ X Y : Matrix (Fin d) (Fin d) 𝕜,
      (X * Y).toEuclideanLin = X.toEuclideanLin.comp Y.toEuclideanLin := fun X Y ↦ by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_mul std std std]
  have hone : (1 : Matrix (Fin d) (Fin d) 𝕜).toEuclideanLin = LinearMap.id := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  let eₗ : EuclideanSpace 𝕜 (Fin d) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin d) :=
    { P.toEuclideanLin with
      invFun := P⁻¹.toEuclideanLin
      left_inv := fun x ↦ by
        change (P⁻¹.toEuclideanLin.comp P.toEuclideanLin) x = x
        rw [← hmul, Matrix.nonsing_inv_mul P hP, hone, LinearMap.id_apply]
      right_inv := fun x ↦ by
        change (P.toEuclideanLin.comp P⁻¹.toEuclideanLin) x = x
        rw [← hmul, Matrix.mul_nonsing_inv P hP, hone, LinearMap.id_apply] }
  let e : EuclideanSpace 𝕜 (Fin d) ≃L[𝕜] EuclideanSpace 𝕜 (Fin d) := eₗ.toContinuousLinearEquiv
  have hconj : T ∘L (e : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) =
      (e : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) ∘L
        B.toEuclideanLin.toContinuousLinearMap := by
    rw [← hAT]
    ext x i
    have hcomp :
        A.toEuclideanLin.comp P.toEuclideanLin = P.toEuclideanLin.comp B.toEuclideanLin := by
      rw [← hmul, hAP, hmul]
    exact congrArg (fun v : EuclideanSpace 𝕜 (Fin d) ↦ v i) (LinearMap.congr_fun hcomp x)
  exact (uniformlySuperRigid_iff_of_similar hconj).mp hB

end FiniteDimensionalSpectral

section ComplexFiniteDimensional

private lemma finset_eigenspace_sum_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    (S : Finset ℂ) (g : ℂ → V) (hg_mem : ∀ μ ∈ S, g μ ∈ f.eigenspace μ)
    (hsum : ∑ μ ∈ S, g μ = 0) :
    ∀ μ ∈ S, g μ = 0 := by
  intro μ hμ
  have hind : iSupIndep f.eigenspace := Module.End.eigenspaces_iSupIndep f
  rw [iSupIndep_def] at hind
  have hdisj := hind μ
  have h1 : g μ ∈ f.eigenspace μ := hg_mem μ hμ
  have heq : g μ = - ∑ ν ∈ S.erase μ, g ν := by
    have hsplit : g μ + ∑ ν ∈ S.erase μ, g ν = 0 := by
      simpa only [Finset.add_sum_erase S g hμ] using hsum
    exact eq_neg_of_add_eq_zero_left hsplit
  have h2 : g μ ∈ ⨆ (ν : ℂ) (_ : ν ≠ μ), f.eigenspace ν := by
    rw [heq]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun ν hν ↦ ?_)
    have hν_ne : ν ≠ μ := Finset.ne_of_mem_erase hν
    have hν_mem : ν ∈ S := Finset.mem_of_mem_erase hν
    exact Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν_ne (hg_mem ν hν_mem))
  exact Submodule.disjoint_def.mp hdisj (g μ) h1 h2

/-- Four-way equivalence in Section 4 (`main.tex:673–691`): for $T \in \mathcal{B}(\mathbb{C}^d)$,
super-recurrence, super-rigidity, uniform super-rigidity, and similarity of its standard matrix $A$
to a complex diagonal matrix with entries of equal positive modulus $R > 0$ are equivalent. -/
theorem tfae_superRecurrent_complex_euclidean (d : ℕ)
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    List.TFAE [
      IsSuperRecurrent T,
      IsSuperRigid T,
      IsUniformlySuperRigid T,
      ∃ (P : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℂ) (R : ℝ),
        IsUnit P.det ∧ 0 < R ∧ (∀ i : Fin d, ‖lam i‖ = R) ∧
        P⁻¹ * LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin d) ℂ).toBasis T.toLinearMap * P =
          Matrix.diagonal lam
    ] := by
  tfae_have 3 → 2 := fun h ↦ h.isSuperRigid
  tfae_have 2 → 1 := fun h ↦ h.isSuperRecurrent
  tfae_have 4 → 3 := by
    rintro ⟨P, lam, R, hP, hR, hlam, hsim⟩
    exact similarity_toEuclideanLin_transfer hP hsim
      (isUniformlySuperRigid_toEuclideanLin_diagonal hR hlam)
  tfae_have 1 → 4 := by
    intro hT
    have hunit : IsUnit T := isUnit_of_isSuperRecurrent_finiteDimensional hT
    let f : Module.End ℂ (EuclideanSpace ℂ (Fin d)) := T.toLinearMap
    have h0 : ¬ f.HasEigenvalue 0 := by
      intro h
      obtain ⟨v, hv⟩ := h.exists_hasEigenvector
      have hTv : T v = 0 := by simpa [f] using hv.apply_eq_smul
      obtain ⟨u, hu⟩ := hunit
      have hv0 : v = 0 := by
        calc
          v = (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) v := rfl
          _ = ((u.inv : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) * T) v := by
              rw [← hu]; simp
          _ = u.inv (T v) := rfl
          _ = 0 := by rw [hTv, map_zero]
      exact hv.2 hv0
    let lift : Module.Dual ℂ (EuclideanSpace ℂ (Fin d)) →
        (EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ) :=
      fun φ ↦ ⟨φ, LinearMap.continuous_of_finiteDimensional φ⟩
    obtain ⟨⟨R, hR, hcircle⟩, hsemi⟩ := superRecurrent_spectral_and_semisimple_of_dual_lift
      hT f h0 id lift (fun _ _ ↦ rfl)
      (fun φ hz ↦ LinearMap.ext fun x ↦ DFunLike.congr_fun hz x) (fun _ ↦ rfl)
    let E : Finset ℂ := (Module.End.finite_hasEigenvalue f).toFinset
    have hE_top : ⨆ μ : E, f.eigenspace μ.1 = ⊤ := by
      refine top_le_iff.mp ?_
      rw [← hsemi]
      refine iSup_le fun μ ↦ ?_
      by_cases hμ : μ ∈ E
      · exact le_iSup (fun ν : E ↦ f.eigenspace ν.1) ⟨μ, hμ⟩
      · have hbot : f.eigenspace μ = ⊥ := by
          by_contra hne
          exact hμ ((Set.Finite.mem_toFinset _).mpr hne)
        rw [hbot]
        exact bot_le
    let e : Fin E.card ≃ E := E.equivFin.symm
    let dims : Fin E.card → ℕ := fun k ↦ Module.finrank ℂ (f.eigenspace (e k).1)
    have hind : iSupIndep (fun μ : E ↦ f.eigenspace μ.1) :=
      (Module.End.eigenspaces_iSupIndep f).comp Subtype.coe_injective
    have hsum_d : (∑ k : Fin E.card, dims k) = d := by
      have hfin := TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind
      rw [hE_top, finrank_top, finrank_euclideanSpace_fin] at hfin
      calc
        ∑ k : Fin E.card, dims k
            = ∑ μ : E, Module.finrank ℂ (f.eigenspace μ.1) :=
              Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
        _ = d := hfin.symm
    let idx : Fin d ≃ Σ k : Fin E.card, Fin (dims k) :=
      (finCongr hsum_d.symm).trans finSigmaFinEquiv.symm
    let lam : Fin d → ℂ := fun i ↦ (e (idx i).1).1
    let vec : Fin d → EuclideanSpace ℂ (Fin d) := fun i ↦
      (Module.finBasis ℂ (f.eigenspace (e (idx i).1).1) (idx i).2 : EuclideanSpace ℂ (Fin d))
    have hvec_lin : LinearIndependent ℂ vec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      let g : ℂ → EuclideanSpace ℂ (Fin d) := fun μ ↦
        ∑ j : Fin d, if lam j = μ then c j • vec j else 0
      have hg_mem : ∀ μ ∈ E, g μ ∈ f.eigenspace μ := fun μ _ ↦ by
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        split_ifs with hlam_j
        · rw [← hlam_j]
          exact Submodule.smul_mem _ _
            (Module.finBasis ℂ (f.eigenspace (e (idx j).1).1) (idx j).2).2
        · exact Submodule.zero_mem _
      have hsum_g : ∑ μ ∈ E, g μ = 0 := by
        calc
          ∑ μ ∈ E, g μ = ∑ j : Fin d, ∑ μ ∈ E, (if lam j = μ then c j • vec j else 0) :=
            Finset.sum_comm
          _ = ∑ j : Fin d, c j • vec j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_ite_eq]
            exact ite_eq_left (e (idx j).1).2
          _ = 0 := hc
      have hkill := finset_eigenspace_sum_eq_zero f E g hg_mem hsum_g
        (e (idx i).1).1 (e (idx i).1).2
      have hlam_eq : ∀ j : Fin d, lam j = (e (idx i).1).1 ↔ (idx j).1 = (idx i).1 := fun j ↦
        ⟨fun h ↦ e.injective (Subtype.ext h), fun h ↦ by simp [lam, h]⟩
      have hkill' : ∑ p : Fin (dims (idx i).1), c (idx.symm ⟨(idx i).1, p⟩) •
          (Module.finBasis ℂ (f.eigenspace (e (idx i).1).1) p :
            EuclideanSpace ℂ (Fin d)) = 0 := by
        rw [← hkill]
        dsimp only [g]
        rw [← idx.symm.sum_comp
            (fun x ↦ if lam x = (e (idx i).1).1 then c x • vec x else 0),
          Fintype.sum_sigma, Fintype.sum_eq_single (idx i).1]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hmem : lam (idx.symm ⟨(idx i).1, p⟩) = (e (idx i).1).1 := by simp [lam]
          rw [ite_eq_left hmem]
          dsimp only [vec]
          generalize hq : idx (idx.symm ⟨(idx i).1, p⟩) = q
          have hq' : q = ⟨(idx i).1, p⟩ := hq.symm.trans (idx.apply_symm_apply _)
          subst hq'
          rfl
        · intro k hk
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hne : lam (idx.symm ⟨k, p⟩) ≠ (e (idx i).1).1 := by
            intro heq
            exact hk ((hlam_eq _).mp heq |>.symm.trans (by simp)).symm
          exact ite_eq_right hne
      have hsum_zero : ∑ p : Fin (dims (idx i).1),
          c (idx.symm ⟨(idx i).1, p⟩) •
            Module.finBasis ℂ (f.eigenspace (e (idx i).1).1) p = 0 :=
        Subtype.ext (by simpa using hkill')
      have hcoeff := Fintype.linearIndependent_iff.mp
        (Module.finBasis ℂ (f.eigenspace (e (idx i).1).1)).linearIndependent
        (fun p ↦ c (idx.symm ⟨(idx i).1, p⟩)) hsum_zero (idx i).2
      simpa using hcoeff
    let b : Module.Basis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
      basisOfLinearIndependentOfCardEqFinrank' vec hvec_lin (by simp)
    let std := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
    let P : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b std LinearMap.id
    let Q : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix std b LinearMap.id
    have hPQ : P * Q = 1 := by
      dsimp only [P, Q]
      rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]
    have hQP : Q * P = 1 := by
      dsimp only [P, Q]
      rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]
    have hP_unit : IsUnit P.det :=
      (Matrix.isUnit_iff_isUnit_det P).mp ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
    have hQ_eq : P⁻¹ = Q := by
      calc
        P⁻¹ = P⁻¹ * (P * Q) := by rw [hPQ, Matrix.mul_one]
        _ = (P⁻¹ * P) * Q := by rw [Matrix.mul_assoc]
        _ = Q := by rw [Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mul]
    have hT_vec : ∀ j : Fin d, T (b j) = lam j • b j := fun j ↦ by
      have hbj : b j = vec j := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' vec _ _) j
      rw [hbj]
      have hmem := (Module.finBasis ℂ (f.eigenspace (e (idx j).1).1) (idx j).2).2
      rw [Module.End.mem_eigenspace_iff] at hmem
      exact hmem
    have hmat_b : LinearMap.toMatrix b b f = Matrix.diagonal lam := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      change b.repr (T (b j)) i = Matrix.diagonal lam i j
      rw [hT_vec j, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    refine ⟨P, lam, R, hP_unit, hR, fun i ↦ ?_, ?_⟩
    · have heig : f.HasEigenvalue (lam i) := by
        have hmem := (e (idx i).1).2
        simp only [E, Set.Finite.mem_toFinset] at hmem
        exact hmem
      exact hcircle (lam i) heig
    · rw [hQ_eq]
      dsimp only [P, Q]
      rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.id_comp,
        LinearMap.comp_id, hmat_b]
  tfae_finish

/-- Counterexample for the literal wording of item `(4)` in `main.tex:689`
(`arXiv:2108.01424v1`, "entries of the same argument"):
1. On `EuclideanSpace ℂ (Fin 2)`, `T₁ = diag(1, 2)` is invertible and similar (`P = 1`) to a
   diagonal matrix whose entries are nonzero with equal `Complex.arg` (`0`), yet `¬ IsSuperRecurrent
   T₁`.
2. Conversely, `T₂ = diag(1, -1)` is uniformly super-rigid (and hence super-recurrent) even though
   its diagonal entries have distinct arguments (`Complex.arg 1 = 0 ≠ π = Complex.arg (-1)`). -/
theorem complex_diagonal_same_arg_not_superRecurrent :
    let lam₁ : Fin 2 → ℂ := ![(1 : ℂ), 2]
    let T₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.diagonal lam₁).toEuclideanLin.toContinuousLinearMap
    let lam₂ : Fin 2 → ℂ := ![(1 : ℂ), -1]
    let T₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.diagonal lam₂).toEuclideanLin.toContinuousLinearMap
    (∀ i : Fin 2, lam₁ i ≠ 0 ∧ Complex.arg (lam₁ i) = 0) ∧
      (∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P.det ∧
        P⁻¹ * LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis T₁.toLinearMap * P =
          Matrix.diagonal lam₁) ∧
      IsUnit T₁ ∧ ¬ IsSuperRecurrent T₁ ∧
      IsUniformlySuperRigid T₂ ∧ IsSuperRecurrent T₂ ∧
      Complex.arg (lam₂ 0) ≠ Complex.arg (lam₂ 1) := by
  intro lam₁ T₁ lam₂ T₂
  have harg₁ : ∀ i : Fin 2, lam₁ i ≠ 0 ∧ Complex.arg (lam₁ i) = 0 := fun i ↦ by
    fin_cases i
    · refine ⟨by norm_num [lam₁], ?_⟩
      change Complex.arg ((1 : ℝ) : ℂ) = 0
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
    · refine ⟨by norm_num [lam₁], ?_⟩
      change Complex.arg ((2 : ℝ) : ℂ) = 0
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
  have hsim₁ : ∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P.det ∧
      P⁻¹ * LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis T₁.toLinearMap * P =
        Matrix.diagonal lam₁ := by
    refine ⟨1, by simp, ?_⟩
    rw [LinearMap.coe_toContinuousLinearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin, inv_one, Matrix.one_mul, Matrix.mul_one]
  have hunit₁ : IsUnit T₁ := by
    let S₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.diagonal ![(1 : ℂ), (2⁻¹ : ℂ)]).toEuclideanLin.toContinuousLinearMap
    refine ⟨⟨T₁, S₁, ?_, ?_⟩, rfl⟩
    · ext x i
      fin_cases i <;> simp [T₁, S₁, lam₁, mul_apply_eq_comp, Matrix.mulVec_diagonal]
    · ext x i
      fin_cases i <;> simp [T₁, S₁, lam₁, mul_apply_eq_comp, Matrix.mulVec_diagonal]
  have hnot_sr₁ : ¬ IsSuperRecurrent T₁ := by
    intro hsr
    have hsuper : IsSuperRigid T₁ :=
      ((List.tfae_cons_cons.mp (tfae_superRecurrent_complex_euclidean 2 T₁)).1).mp hsr
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
      have hz := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
      simp [e₀] at hz
    have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
      have hz := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0
      simp [e₁] at hz
    have heig₁ : Module.End.HasEigenvalue T₁.toLinearMap (1 : ℂ) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, he₀_ne⟩
      rw [Module.End.mem_eigenspace_iff]
      ext i
      fin_cases i <;> simp [T₁, lam₁, e₀, EuclideanSpace.single]
    have heig₂ : Module.End.HasEigenvalue T₁.toLinearMap (2 : ℂ) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, he₁_ne⟩
      rw [Module.End.mem_eigenspace_iff]
      ext i
      fin_cases i <;> simp [T₁, lam₁, e₁, EuclideanSpace.single]
    have hnorm_eq := hsuper.norm_eq_of_hasEigenvalue heig₁ heig₂
    norm_num at hnorm_eq
  have husr₂ : IsUniformlySuperRigid T₂ :=
    isUniformlySuperRigid_toEuclideanLin_diagonal (R := 1) one_pos fun i ↦ by
      fin_cases i <;> norm_num [lam₂]
  have harg₂ : Complex.arg (lam₂ 0) ≠ Complex.arg (lam₂ 1) := by
    have h0 : Complex.arg (lam₂ 0) = 0 := by simp [lam₂]
    have h1 : Complex.arg (lam₂ 1) = Real.pi := by simp [lam₂]
    rw [h0, h1]
    exact Real.pi_ne_zero.symm
  exact ⟨harg₁, hsim₁, hunit₁, hnot_sr₁, husr₂, husr₂.isSuperRigid.isSuperRecurrent, harg₂⟩

/-- Counterexample showing necessity of $0 < R$ in `tfae_superRecurrent_complex_euclidean`:
on `EuclideanSpace ℂ (Fin 1)`, the zero diagonal matrix $\mathrm{diag}(0)$ has constant modulus
$R = 0$ and equal `Complex.arg`, yet is not super-recurrent. -/
theorem complex_zero_diagonal_not_superRecurrent :
    let lam₀ : Fin 1 → ℂ := fun _ ↦ 0
    let T₀ : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
      (Matrix.diagonal lam₀).toEuclideanLin.toContinuousLinearMap
    (∀ i : Fin 1, ‖lam₀ i‖ = 0 ∧ Complex.arg (lam₀ i) = 0) ∧
      (∃ P : Matrix (Fin 1) (Fin 1) ℂ, IsUnit P.det ∧
        P⁻¹ * LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 1) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin 1) ℂ).toBasis T₀.toLinearMap * P =
          Matrix.diagonal lam₀) ∧
      ¬ IsSuperRecurrent T₀ := by
  intro lam₀ T₀
  refine ⟨fun _ ↦ ⟨norm_zero, Complex.arg_zero⟩, ⟨1, by simp, ?_⟩, ?_⟩
  · rw [LinearMap.coe_toContinuousLinearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin, inv_one, Matrix.one_mul, Matrix.mul_one]
  · intro hsr
    have hunit := isUnit_of_isSuperRecurrent_finiteDimensional hsr
    let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (1 : ℂ)
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
      have hz := congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v 0) h0
      simp [e₀] at hz
    have hT₀ : T₀ e₀ = 0 := by
      ext i
      fin_cases i
      simp [T₀, lam₀, e₀]
    obtain ⟨u, hu⟩ := hunit
    have hv0 : e₀ = 0 := by
      calc
        e₀ = ((u.inv : _) * (u : _)) e₀ := by simp
        _ = u.inv ((u : EuclideanSpace ℂ (Fin 1) →L[ℂ] _) e₀) := rfl
        _ = u.inv 0 := by rw [hu, hT₀]
        _ = 0 := map_zero _
    exact he₀_ne hv0

end ComplexFiniteDimensional

section RealComplexificationSpectral

/-- Conjugation preserves the dimension of complex eigenspaces of `T.complexify`. -/
lemma finrank_eigenspace_complexify_conj {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℂ (TauCeti.Complexification X)]
    (T : X →L[ℝ] X) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace T.complexify.toLinearMap (starRingEnd ℂ μ)) =
      Module.finrank ℂ (Module.End.eigenspace T.complexify.toLinearMap μ) := by
  let f : Module.End ℂ (TauCeti.Complexification X) := T.complexify.toLinearMap
  have hmem_conj : ∀ {ν : ℂ} {z : TauCeti.Complexification X},
      z ∈ f.eigenspace ν →
      TauCeti.Complexification.conj X z ∈ f.eigenspace (starRingEnd ℂ ν) := fun {ν z} hz ↦ by
    change z ∈ f.genEigenspace ν 1 at hz
    change TauCeti.Complexification.conj X z ∈ f.genEigenspace (starRingEnd ℂ ν) 1
    exact (ContinuousLinearMap.conj_mem_genEigenspace_complexify_iff T ν 1 z).mpr hz
  let n : ℕ := Module.finrank ℂ (f.eigenspace μ)
  let b := Module.finBasis ℂ (f.eigenspace μ)
  let v : Fin n → f.eigenspace (starRingEnd ℂ μ) :=
    fun i ↦ ⟨TauCeti.Complexification.conj X (b i : TauCeti.Complexification X), hmem_conj (b i).2⟩
  have hlin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc_val : ∑ j : Fin n, c j • (v j : TauCeti.Complexification X) = 0 := by
      simpa using congrArg Subtype.val hc
    have hc_conj := congrArg (TauCeti.Complexification.conj X) hc_val
    simp only [map_sum, map_smulₛₗ, map_zero, v] at hc_conj
    have hconj_eq : ∑ j : Fin n, starRingEnd ℂ (c j) • (b j : TauCeti.Complexification X) = 0 := by
      simpa [TauCeti.Complexification.conj_conj] using hc_conj
    have hsub : ∑ j : Fin n, starRingEnd ℂ (c j) • b j = 0 := by
      apply Subtype.ext
      simpa using hconj_eq
    have hzero := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsub i
    exact (starRingEnd ℂ).injective (by simpa using hzero)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro y _
    let y' : f.eigenspace μ := ⟨TauCeti.Complexification.conj X (y : TauCeti.Complexification X), by
      have h := hmem_conj y.2
      simpa using h⟩
    have hy_eq : y = ∑ j : Fin n, starRingEnd ℂ (b.repr y' j) • v j := by
      apply Subtype.ext
      have h1' : (∑ j : Fin n, b.repr y' j • b j) = y' := b.sum_repr y'
      have h1 : (y' : TauCeti.Complexification X) =
          ∑ j : Fin n, b.repr y' j • (b j : TauCeti.Complexification X) := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val h1'.symm
      have h2 := congrArg (TauCeti.Complexification.conj X) h1
      simp only [y', TauCeti.Complexification.conj_conj, map_sum, map_smulₛₗ] at h2
      simpa [v] using h2
    rw [hy_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let b' : Module.Basis (Fin n) ℂ (f.eigenspace (starRingEnd ℂ μ)) := Module.Basis.mk hlin hspan
  rw [Module.finrank_eq_card_basis b', Fintype.card_fin]

private noncomputable def restrictComplexDualToReal {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (φ : Module.Dual ℂ (TauCeti.Complexification X)) :
    X →L[ℝ] ℂ :=
  let L : X →ₗ[ℝ] ℂ :=
    { toFun := fun x ↦ φ (TauCeti.Complexification.ofReal x)
      map_add' := fun x y ↦ by
        have h : TauCeti.Complexification.ofReal (x + y) =
            TauCeti.Complexification.ofReal x + TauCeti.Complexification.ofReal y := by
          ext <;> simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]
        rw [h, map_add]
      map_smul' := fun r x ↦ by
        have h : TauCeti.Complexification.ofReal (r • x) =
            (r : ℂ) • TauCeti.Complexification.ofReal x := by
          ext <;> simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]
        rw [h, map_smul, RingHom.id_apply, smul_eq_mul, Complex.real_smul] }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

private lemma restrictComplexDualToReal_eq_zero_iff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (φ : Module.Dual ℂ (TauCeti.Complexification X)) :
    restrictComplexDualToReal φ = 0 ↔ φ = 0 := by
  constructor
  · intro h
    apply TauCeti.Complexification.ext_ofReal
    intro x
    exact DFunLike.congr_fun h x
  · rintro rfl
    ext x
    simp [restrictComplexDualToReal]

/-- For a super-recurrent real operator `T` on `EuclideanSpace ℝ (Fin d)`, all complex
eigenvalues of `T.complexify` share a common modulus `R > 0` and the complex eigenspaces of
`T.complexify` span the complexification. -/
lemma real_superRecurrent_spectral_and_complex_semisimple {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hT : IsSuperRecurrent T) :
    (∃ R : ℝ, 0 < R ∧ ∀ μ : ℂ,
      Module.End.HasEigenvalue T.complexify.toLinearMap μ → ‖μ‖ = R) ∧
      ⨆ μ : ℂ, Module.End.eigenspace T.complexify.toLinearMap μ = ⊤ := by
  have : FiniteDimensional ℂ (TauCeti.Complexification (EuclideanSpace ℝ (Fin d))) :=
    (TauCeti.Complexification.finiteDimensional_iff _).mpr inferInstance
  let f : Module.End ℂ (TauCeti.Complexification (EuclideanSpace ℝ (Fin d))) :=
    T.complexify.toLinearMap
  have hunit : IsUnit T := isUnit_of_isSuperRecurrent_finiteDimensional hT
  have hunit_c : IsUnit T.complexify := ContinuousLinearMap.isUnit_complexify_iff.mpr hunit
  have h0 : ¬ f.HasEigenvalue 0 := by
    intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have hTv : T.complexify v = 0 := by simpa [f] using hv.apply_eq_smul
    obtain ⟨u, hu⟩ := hunit_c
    have hv0 : v = 0 := by
      calc
        v = (1 : TauCeti.Complexification (EuclideanSpace ℝ (Fin d)) →L[ℂ]
              TauCeti.Complexification (EuclideanSpace ℝ (Fin d))) v := rfl
        _ = ((u.inv : _) * T.complexify) v := by rw [← hu]; simp
        _ = u.inv (T.complexify v) := rfl
        _ = 0 := by rw [hTv, map_zero]
    exact hv.2 hv0
  exact superRecurrent_spectral_and_semisimple_of_dual_lift hT f h0
    TauCeti.Complexification.ofReal restrictComplexDualToReal
    (fun _ _ ↦ rfl)
    (fun φ hz ↦ (restrictComplexDualToReal_eq_zero_iff φ).mp hz)
    (fun x ↦ ContinuousLinearMap.complexify_ofReal T x)

end RealComplexificationSpectral

end Papers.arxiv_2108_01424
