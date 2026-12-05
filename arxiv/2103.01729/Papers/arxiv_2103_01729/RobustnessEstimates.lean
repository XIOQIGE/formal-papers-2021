module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Mančinska, Jitendra Prakash,
   Christopher Schafhauser, "Constant-sized robust self-tests for states and measurements of
   unbounded dimension", arXiv:2103.01729 (v1), https://arxiv.org/abs/2103.01729. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01729.Defs

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# Spectral-Gap, Expectation, and Projection Robustness Estimates (`§6.7–§6.9`)

This module formalizes the three quantitative linear-algebraic and Hilbert-space estimates from
Section 6 of Laura Mančinska, Jitendra Prakash, and Christopher Schafhauser,
*"Constant-sized robust self-tests for states and measurements of unbounded dimension"*
(`arXiv:2103.01729v1`), used in the proof of the main robust self-testing theorem under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.01729».approx_eigenvector_proj_norm_sq`,
  `Papers.«arxiv-2103.01729».approx_eigenspace_proj_norm_sq`,
  `Papers.«arxiv-2103.01729».approx_eigenvector_proj_norm_sq_of_operator`,
  `Papers.«arxiv-2103.01729».sum_rankOne_filter_apply_orthonormalBasis`: spectral-gap lower
  bounds on the projection of an approximate top eigenvector onto the top eigenspace (`§6`,
  Lemma 6.7).
- `Papers.«arxiv-2103.01729».expectation_tensor_sub_le`,
  `Papers.«arxiv-2103.01729».norm_tensor_sub_le`,
  `Papers.«arxiv-2103.01729».expectation_tensor_sub_le_clm`,
  `Papers.«arxiv-2103.01729».norm_tensor_sub_le_clm`: state-seminorm perturbation bounds for
  tensor-product expectations and vectors (`§6`, Lemma 6.8, `(6.10)`–`(6.11)`).
- `Papers.«arxiv-2103.01729».near_vectors_of_proj`: norm-proximity estimate from a projection
  error and squared-norm difference (`§6`, Lemma 6.9).

## Source correspondence

Corresponds to `Self-testing_v17_arxiv_v1.tex`
(`arXiv:2103.01729v1`), Section 6 (L677–728):
- Lemma 6.7 (L679–689):
  `approx_eigenvector_proj_norm_sq`, `approx_eigenspace_proj_norm_sq`,
  `approx_eigenvector_proj_norm_sq_of_operator`.
- Lemma 6.8 (L692–715):
  `expectation_tensor_sub_le`, `norm_tensor_sub_le`.
- Lemma 6.9 (L718–728): `near_vectors_of_proj`.
-/

public noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2103_01729

open InnerProductSpace

local notation "ℂ^[" d "]" => EuclideanSpace ℂ (Fin d)
local notation "idCLM[" d "]" => (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
local notation "Mat[" d₁ ", " d₂ "]" => Matrix (Fin d₁) (Fin d₂) ℂ
local notation "tpL" => TensorProduct.mapL

section SpectralGap

private theorem inner_self_starProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H} (hP : IsStarProjection P)
    (ξ : H) :
    ⟪ξ, P ξ⟫_ℂ = (‖P ξ‖ ^ 2 : ℂ) := by
  calc
    ⟪ξ, P ξ⟫_ℂ = ⟪ξ, (P * P) ξ⟫_ℂ := by rw [hP.isIdempotentElem.eq]
    _ = ⟪P.adjoint ξ, P ξ⟫_ℂ := by
      rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪P ξ, P ξ⟫_ℂ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq]
    _ = (‖P ξ‖ ^ 2 : ℂ) := inner_self_eq_norm_sq_to_K (P ξ)

private theorem norm_sq_eq_proj_add_one_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H} (hP : IsStarProjection P)
    (η : H) :
    ‖η‖ ^ 2 = ‖P η‖ ^ 2 + ‖(1 - P) η‖ ^ 2 := by
  have horth : ⟪P η, (1 - P) η⟫_ℂ = 0 := by
    calc
      ⟪P η, (1 - P) η⟫_ℂ = ⟪P.adjoint η, (1 - P) η⟫_ℂ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq]
      _ = ⟪η, (P * (1 - P)) η⟫_ℂ := by
        rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left]
      _ = 0 := by
        rw [hP.isIdempotentElem.mul_one_sub_self, zero_apply, inner_zero_right]
  have hsum : P η + (1 - P) η = η := by
    rw [sub_apply, one_apply_eq_self, add_sub_cancel]
  simpa only [sq, hsum] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P η) ((1 - P) η) horth

private theorem spectral_gap_algebra {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (μ : ι → ℝ) {lam1 lam2 : ℝ} (hgap : lam2 < lam1)
    (hμ : ∀ i, μ i = lam1 ∨ μ i ≤ lam2)
    {ε : ℝ} (hle : lam1 - ε ≤ ∑ i, μ i * w i) :
    1 - ε / (lam1 - lam2) ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ μ i = lam1), w i := by
  classical
  set sTop := Finset.univ.filter (fun i ↦ μ i = lam1)
  set sBot := Finset.univ.filter (fun i ↦ μ i ≠ lam1)
  have hpart_w : ∑ i ∈ sTop, w i + ∑ i ∈ sBot, w i = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hw_sum]
  have hsum_diff : lam1 - ∑ i, μ i * w i = ∑ i, (lam1 - μ i) * w i := by
    calc
      lam1 - ∑ i, μ i * w i = lam1 * (∑ i, w i) - ∑ i, μ i * w i := by rw [hw_sum, mul_one]
      _ = ∑ i, lam1 * w i - ∑ i, μ i * w i := by rw [Finset.mul_sum]
      _ = ∑ i, (lam1 - μ i) * w i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
  have hsplit : ∑ i, (lam1 - μ i) * w i = ∑ i ∈ sBot, (lam1 - μ i) * w i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ μ i = lam1)]
    have hzero : ∑ i ∈ sTop, (lam1 - μ i) * w i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, sub_self, zero_mul]
    rw [hzero, zero_add]
  have hlow : (lam1 - lam2) * ∑ i ∈ sBot, w i ≤ ∑ i ∈ sBot, (lam1 - μ i) * w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hne : μ i ≠ lam1 := (Finset.mem_filter.mp hi).2
    have hle2 : μ i ≤ lam2 := (hμ i).resolve_left hne
    exact mul_le_mul_of_nonneg_right (by linarith) (hw_nonneg i)
  have hcomb : (lam1 - lam2) * (1 - ∑ i ∈ sTop, w i) ≤ ε := by
    have hbot : 1 - ∑ i ∈ sTop, w i = ∑ i ∈ sBot, w i := by linarith
    rw [hbot]
    linarith
  have hpos : 0 < lam1 - lam2 := sub_pos.mpr hgap
  have hdiv : 1 - ∑ i ∈ sTop, w i ≤ ε / (lam1 - lam2) := (le_div_iff₀' hpos).mpr hcomb
  linarith

/-- **Lemma 6.7 (L679–689)**: Hilbert-space spectral-gap lower
bound for a finite orthogonal resolution of the identity `∑ i, Q i = 1` and strictly decreasing
eigenvalues `lam 0 > lam 1 > ...`. Positivity `0 ≤ lam i` is not needed. -/
theorem approx_eigenvector_proj_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : ℕ} [NeZero l] (hl : 2 ≤ l)
    {lam : Fin l → ℝ} (hlam : StrictAnti lam) {Q : Fin l → (H →L[ℂ] H)}
    (hQ_proj : ∀ i, IsStarProjection (Q i))
    (hQ_orth : ∀ i j, i ≠ j → Q i * Q j = 0) (hQ_sum : ∑ i, Q i = 1)
    {A : H →L[ℂ] H} (hA : A = ∑ i, (lam i : ℂ) • Q i) {ξ : H} (hξ : ‖ξ‖ = 1)
    {ε : ℝ} (_hε : 0 ≤ ε) (hle : lam 0 - ε ≤ (⟪ξ, A ξ⟫_ℂ).re) :
    1 - ε / (lam 0 - lam 1) ≤ ‖Q 0 ξ‖ ^ 2 := by
  have horth : ∀ i j, i ≠ j → ⟪Q i ξ, Q j ξ⟫_ℂ = 0 := fun i j hij ↦ by
    calc
      ⟪Q i ξ, Q j ξ⟫_ℂ = ⟪(Q i).adjoint ξ, Q j ξ⟫_ℂ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, (hQ_proj i).isSelfAdjoint.star_eq]
      _ = ⟪ξ, (Q i * Q j) ξ⟫_ℂ := by
        rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left]
      _ = 0 := by rw [hQ_orth i j hij, zero_apply, inner_zero_right]
  have hsum_ξ : ∑ i, Q i ξ = ξ := by
    rw [← sum_apply, hQ_sum, one_apply_eq_self]
  have hnorm_sum : ∑ i, ‖Q i ξ‖ ^ 2 = 1 := by
    have hsq : ‖∑ i, Q i ξ‖ ^ 2 = ∑ i, ‖Q i ξ‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_inner, map_sum, Finset.sum_eq_single i]
      · rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
      · intro j _ hji
        rw [horth j i hji, map_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simpa only [hsum_ξ, hξ, one_pow] using hsq.symm
  have hexp : (⟪ξ, A ξ⟫_ℂ).re = ∑ i, lam i * ‖Q i ξ‖ ^ 2 := by
    rw [hA, sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, inner_smul_right, inner_self_starProjection (hQ_proj i)]
    norm_cast
  have h1_val : ((1 : Fin l) : ℕ) = 1 := by
    change 1 % l = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hlt01 : (0 : Fin l) < 1 := by
    rw [Fin.lt_def, Fin.val_zero, h1_val]
    exact zero_lt_one
  have hgap : lam 1 < lam 0 := hlam hlt01
  have hμ : ∀ i, lam i = lam 0 ∨ lam i ≤ lam 1 := fun i ↦ by
    by_cases hi : i = 0
    · exact Or.inl (congrArg lam hi)
    · right
      have h1i : (1 : Fin l) ≤ i := by
        rw [Fin.le_def, h1_val]
        have hi0 : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv)
        omega
      exact hlam.antitone h1i
  have hfilter : Finset.univ.filter (fun i ↦ lam i = lam 0) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ hlam.injective h, fun h ↦ congrArg lam h⟩
  have hmain := spectral_gap_algebra (fun i ↦ ‖Q i ξ‖ ^ 2) (fun _ ↦ sq_nonneg _) hnorm_sum
    lam hgap hμ (hexp ▸ hle)
  rwa [hfilter, Finset.sum_singleton] at hmain

/-- Orthogonality action of a filtered sum of rank-one projections on an orthonormal basis. -/
theorem sum_rankOne_filter_apply_orthonormalBasis {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : OrthonormalBasis ι ℂ H)
    (p : ι → Prop) [DecidablePred p] (j : ι) :
    (∑ k ∈ Finset.univ.filter p, InnerProductSpace.rankOne ℂ (b k) (b k)) (b j) =
      if p j then b j else 0 := by
  classical
  rw [sum_apply]
  by_cases hj : p j
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim), Finset.sum_eq_single j]
    · simp [InnerProductSpace.rankOne_apply]
    · intro k _ hkj
      simp [InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp b.orthonormal k j, hkj]
    · intro hmem
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := fun heq ↦ hj (heq ▸ (Finset.mem_filter.mp hk).2)
    simp [InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp b.orthonormal k j, hkj]

/-- **Lemma 6.7 (orthonormal-eigenbasis form)**: if `T` is diagonal in an orthonormal basis `b`
with eigenvalues `μ k` satisfying `μ k = lam1 ∨ μ k ≤ lam2` (`lam2 < lam1`), and `Q` acts on `b`
as the orthogonal projection onto the `lam1`-eigenspace, then `1 - ε / (lam1 - lam2) ≤ ‖Q ξ‖ ^ 2`
for every unit vector `ξ` with `lam1 - ε ≤ Re ⟪ξ, T ξ⟫`. -/
theorem approx_eigenspace_proj_norm_sq {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : OrthonormalBasis ι ℂ H) (μ : ι → ℝ) {T Q : H →L[ℂ] H}
    (hT : ∀ k, T (b k) = (μ k : ℂ) • b k)
    {lam1 lam2 : ℝ} (hgap : lam2 < lam1) (hμ : ∀ k, μ k = lam1 ∨ μ k ≤ lam2)
    (hQ : ∀ k, Q (b k) = if μ k = lam1 then b k else 0)
    {ξ : H} (hξ : ‖ξ‖ = 1) {ε : ℝ} (_hε : 0 ≤ ε)
    (hle : lam1 - ε ≤ (⟪ξ, T ξ⟫_ℂ).re) :
    1 - ε / (lam1 - lam2) ≤ ‖Q ξ‖ ^ 2 := by
  classical
  have hQ_eq : ∀ k, Q (b k) = ((if μ k = lam1 then (1 : ℝ) else 0 : ℝ) : ℂ) • b k := fun k ↦ by
    rw [hQ k]
    split_ifs <;> simp
  have hT_exp := (orthonormalBasis_diagonal_re_and_norm_sq b μ T hT ξ).1
  have hQ_exp := (orthonormalBasis_diagonal_re_and_norm_sq b
    (fun k ↦ if μ k = lam1 then (1 : ℝ) else 0) Q hQ_eq ξ).2
  have hw_sum : ∑ k, ‖b.repr ξ k‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map, hξ, one_pow]
  have hQ_sum : ‖Q ξ‖ ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k ↦ μ k = lam1), ‖b.repr ξ k‖ ^ 2 := by
    rw [hQ_exp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  rw [hQ_sum]
  exact spectral_gap_algebra (fun k ↦ ‖b.repr ξ k‖ ^ 2) (fun _ ↦ sq_nonneg _) hw_sum
    μ hgap hμ (hT_exp ▸ hle)

/-- **Lemma 6.7 (finite-dimensional symmetric operator form)**: spectral-gap lower bound for
any symmetric operator `T : H →L[ℂ] H` on a finite-dimensional inner product space `H`, using
the orthogonal projection `(LinearMap.ker (T - lam1 • 1)).starProjection` onto the
`lam1`-eigenspace. -/
theorem approx_eigenvector_proj_norm_sq_of_operator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {T : H →L[ℂ] H} (hT : (T : H →ₗ[ℂ] H).IsSymmetric)
    {lam1 lam2 : ℝ} (hgap : lam2 < lam1)
    (heig : ∀ μ : ℝ, Module.End.HasEigenvalue (T : H →ₗ[ℂ] H) (μ : ℂ) →
      μ = lam1 ∨ μ ≤ lam2)
    {ξ : H} (hξ : ‖ξ‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hle : lam1 - ε ≤ (⟪ξ, T ξ⟫_ℂ).re) :
    1 - ε / (lam1 - lam2) ≤
      ‖(LinearMap.ker ((T : H →ₗ[ℂ] H) - (lam1 : ℂ) • LinearMap.id)).starProjection ξ‖ ^ 2 := by
  let b := hT.eigenvectorBasis rfl
  let μ := hT.eigenvalues rfl
  let K : Submodule ℂ H := LinearMap.ker ((T : H →ₗ[ℂ] H) - (lam1 : ℂ) • LinearMap.id)
  have hQ_apply : ∀ k, K.starProjection (b k) = if μ k = lam1 then b k else 0 := fun k ↦ by
    have hbk : T (b k) = (μ k : ℂ) • b k := hT.apply_eigenvectorBasis rfl k
    by_cases hk : μ k = lam1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), Submodule.starProjection_eq_self_iff]
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe, hbk, hk, sub_self]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), Submodule.starProjection_apply_eq_zero_iff]
      intro w hw
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe, sub_eq_zero] at hw
      have hsymm : ⟪T (b k), w⟫_ℂ = ⟪b k, T w⟫_ℂ := hT (b k) w
      rw [hbk, hw, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsymm
      have hdiff : ((μ k : ℂ) - (lam1 : ℂ)) * ⟪b k, w⟫_ℂ = 0 := by linear_combination hsymm
      have hne : (μ k : ℂ) - (lam1 : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne hk)
      rw [inner_eq_zero_symm]
      exact (mul_eq_zero.mp hdiff).resolve_left hne
  exact approx_eigenspace_proj_norm_sq b μ (fun k ↦ hT.apply_eigenvectorBasis rfl k) hgap
    (fun k ↦ heig (μ k) (hT.hasEigenvalue_eigenvalues rfl k)) hQ_apply hξ hε hle

end SpectralGap

section ExpectationEstimate

private theorem mapL_sub_left {E F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f₁ f₂ : E →L[ℂ] F) (g : G →L[ℂ] H) :
    tpL (f₁ - f₂) g = tpL f₁ g - tpL f₂ g := by
  rw [sub_eq_add_neg, TensorProduct.mapL_add_left, ← neg_one_smul ℂ f₂,
    TensorProduct.mapL_smul_left, neg_one_smul, sub_eq_add_neg]

private theorem mapL_sub_right {E F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : E →L[ℂ] F) (g₁ g₂ : G →L[ℂ] H) :
    tpL f (g₁ - g₂) = tpL f g₁ - tpL f g₂ := by
  rw [sub_eq_add_neg, TensorProduct.mapL_add_right, ← neg_one_smul ℂ g₂,
    TensorProduct.mapL_smul_right, neg_one_smul, sub_eq_add_neg]

private theorem tensor_sub_decomp {dA dB : ℕ} (ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB])
    (X₁ X₂ : ℂ^[dA] →L[ℂ] ℂ^[dA]) (Y₁ Y₂ : ℂ^[dB] →L[ℂ] ℂ^[dB]) :
    tpL X₁ Y₁ ψ - tpL X₂ Y₂ ψ =
      tpL idCLM[dA] Y₂ (tpL (X₁ - X₂) idCLM[dB] ψ) +
      tpL X₁ idCLM[dB] (tpL idCLM[dA] (Y₁ - Y₂) ψ) := by
  have h1 : tpL idCLM[dA] Y₂ (tpL (X₁ - X₂) idCLM[dB] ψ) = tpL (X₁ - X₂) Y₂ ψ := by
    rw [← ContinuousLinearMap.comp_apply, ← TensorProduct.mapL_comp,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, one_mul, mul_one]
  have h2 : tpL X₁ idCLM[dB] (tpL idCLM[dA] (Y₁ - Y₂) ψ) = tpL X₁ (Y₁ - Y₂) ψ := by
    rw [← ContinuousLinearMap.comp_apply, ← TensorProduct.mapL_comp,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, mul_one, one_mul]
  rw [h1, h2, mapL_sub_left, mapL_sub_right, sub_apply, sub_apply]
  abel

/-- **Lemma 6.8 (`(6.10)`, CLM form)**: bipartite expectation difference bound in
terms of reduced-density state seminorms. -/
theorem expectation_tensor_sub_le_clm {dA dB : ℕ} (ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB])
    (X₁ X₂ : ℂ^[dA] →L[ℂ] ℂ^[dA]) (Y₁ Y₂ : ℂ^[dB] →L[ℂ] ℂ^[dB]) :
    ‖⟪ψ, tpL X₁ Y₁ ψ - tpL X₂ Y₂ ψ⟫_ℂ‖ ≤
      stateSeminorm (reducedDensityLeft ψ) (clmToMatrix (X₁ - X₂)) *
        stateSeminorm (reducedDensityRight ψ) (clmToMatrix Y₂.adjoint) +
      stateSeminorm (reducedDensityRight ψ) (clmToMatrix (Y₁ - Y₂)) *
        stateSeminorm (reducedDensityLeft ψ) (clmToMatrix X₁.adjoint) := by
  have hterm1 : ‖⟪ψ, tpL idCLM[dA] Y₂ (tpL (X₁ - X₂) idCLM[dB] ψ)⟫_ℂ‖ ≤
      stateSeminorm (reducedDensityLeft ψ) (clmToMatrix (X₁ - X₂)) *
        stateSeminorm (reducedDensityRight ψ) (clmToMatrix Y₂.adjoint) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, TensorProduct.adjoint_mapL,
      ContinuousLinearMap.adjoint_one]
    calc
      ‖⟪tpL idCLM[dA] Y₂.adjoint ψ, tpL (X₁ - X₂) idCLM[dB] ψ⟫_ℂ‖ ≤
          ‖tpL idCLM[dA] Y₂.adjoint ψ‖ * ‖tpL (X₁ - X₂) idCLM[dB] ψ‖ :=
        norm_inner_le_norm _ _
      _ = stateSeminorm (reducedDensityLeft ψ) (clmToMatrix (X₁ - X₂)) *
          stateSeminorm (reducedDensityRight ψ) (clmToMatrix Y₂.adjoint) := by
        rw [stateSeminorm_reducedDensityRight_clm, stateSeminorm_reducedDensityLeft_clm, mul_comm]
  have hterm2 : ‖⟪ψ, tpL X₁ idCLM[dB] (tpL idCLM[dA] (Y₁ - Y₂) ψ)⟫_ℂ‖ ≤
      stateSeminorm (reducedDensityRight ψ) (clmToMatrix (Y₁ - Y₂)) *
        stateSeminorm (reducedDensityLeft ψ) (clmToMatrix X₁.adjoint) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, TensorProduct.adjoint_mapL,
      ContinuousLinearMap.adjoint_one]
    calc
      ‖⟪tpL X₁.adjoint idCLM[dB] ψ, tpL idCLM[dA] (Y₁ - Y₂) ψ⟫_ℂ‖ ≤
          ‖tpL X₁.adjoint idCLM[dB] ψ‖ * ‖tpL idCLM[dA] (Y₁ - Y₂) ψ‖ :=
        norm_inner_le_norm _ _
      _ = stateSeminorm (reducedDensityRight ψ) (clmToMatrix (Y₁ - Y₂)) *
          stateSeminorm (reducedDensityLeft ψ) (clmToMatrix X₁.adjoint) := by
        rw [stateSeminorm_reducedDensityLeft_clm, stateSeminorm_reducedDensityRight_clm, mul_comm]
  rw [tensor_sub_decomp, inner_add_right]
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- **Lemma 6.8 (`(6.10)`, L695)**: expectation perturbation bound for tensor
products of matrices in terms of the reduced-density state seminorms. -/
theorem expectation_tensor_sub_le {dA dB : ℕ} (ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB])
    (X₁ X₂ : Mat[dA, dA]) (Y₁ Y₂ : Mat[dB, dB]) :
    ‖⟪ψ, tpL (matrixToCLM X₁) (matrixToCLM Y₁) ψ -
        tpL (matrixToCLM X₂) (matrixToCLM Y₂) ψ⟫_ℂ‖ ≤
      stateSeminorm (reducedDensityLeft ψ) (X₁ - X₂) *
        stateSeminorm (reducedDensityRight ψ) Y₂ᴴ +
      stateSeminorm (reducedDensityRight ψ) (Y₁ - Y₂) *
        stateSeminorm (reducedDensityLeft ψ) X₁ᴴ := by
  have h := expectation_tensor_sub_le_clm ψ (matrixToCLM X₁) (matrixToCLM X₂)
    (matrixToCLM Y₁) (matrixToCLM Y₂)
  simpa only [← matrixToCLM_sub, ← matrixToCLM_conjTranspose, clmToMatrix_matrixToCLM] using h

/-- **Lemma 6.8 (`(6.11)`, CLM form)**: vector norm perturbation bound for tensor
products of operators in terms of reduced-density state seminorms and operator norms. -/
theorem norm_tensor_sub_le_clm {dA dB : ℕ} (ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB])
    (X₁ X₂ : ℂ^[dA] →L[ℂ] ℂ^[dA]) (Y₁ Y₂ : ℂ^[dB] →L[ℂ] ℂ^[dB]) :
    ‖tpL X₁ Y₁ ψ - tpL X₂ Y₂ ψ‖ ≤
      stateSeminorm (reducedDensityLeft ψ) (clmToMatrix (X₁ - X₂)) * ‖Y₂‖ +
      stateSeminorm (reducedDensityRight ψ) (clmToMatrix (Y₁ - Y₂)) * ‖X₁‖ := by
  have hterm1 : ‖tpL idCLM[dA] Y₂ (tpL (X₁ - X₂) idCLM[dB] ψ)‖ ≤
      stateSeminorm (reducedDensityLeft ψ) (clmToMatrix (X₁ - X₂)) * ‖Y₂‖ := by
    calc
      ‖tpL idCLM[dA] Y₂ (tpL (X₁ - X₂) idCLM[dB] ψ)‖ ≤
          ‖tpL idCLM[dA] Y₂‖ * ‖tpL (X₁ - X₂) idCLM[dB] ψ‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖Y₂‖ * ‖tpL (X₁ - X₂) idCLM[dB] ψ‖ :=
        mul_le_mul_of_nonneg_right (norm_tensorL_one_left_le Y₂) (norm_nonneg _)
      _ = stateSeminorm (reducedDensityLeft ψ) (clmToMatrix (X₁ - X₂)) * ‖Y₂‖ := by
        rw [stateSeminorm_reducedDensityLeft_clm, mul_comm]
  have hterm2 : ‖tpL X₁ idCLM[dB] (tpL idCLM[dA] (Y₁ - Y₂) ψ)‖ ≤
      stateSeminorm (reducedDensityRight ψ) (clmToMatrix (Y₁ - Y₂)) * ‖X₁‖ := by
    calc
      ‖tpL X₁ idCLM[dB] (tpL idCLM[dA] (Y₁ - Y₂) ψ)‖ ≤
          ‖tpL X₁ idCLM[dB]‖ * ‖tpL idCLM[dA] (Y₁ - Y₂) ψ‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖X₁‖ * ‖tpL idCLM[dA] (Y₁ - Y₂) ψ‖ :=
        mul_le_mul_of_nonneg_right (norm_tensorL_one_right_le X₁) (norm_nonneg _)
      _ = stateSeminorm (reducedDensityRight ψ) (clmToMatrix (Y₁ - Y₂)) * ‖X₁‖ := by
        rw [stateSeminorm_reducedDensityRight_clm, mul_comm]
  rw [tensor_sub_decomp]
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- **Lemma 6.8 (`(6.11)`, L697)**: vector norm perturbation bound for tensor
products of matrices in terms of reduced-density state seminorms and operator norms. -/
theorem norm_tensor_sub_le {dA dB : ℕ} (ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB])
    (X₁ X₂ : Mat[dA, dA]) (Y₁ Y₂ : Mat[dB, dB]) :
    ‖tpL (matrixToCLM X₁) (matrixToCLM Y₁) ψ -
        tpL (matrixToCLM X₂) (matrixToCLM Y₂) ψ‖ ≤
      stateSeminorm (reducedDensityLeft ψ) (X₁ - X₂) * ‖matrixToCLM Y₂‖ +
      stateSeminorm (reducedDensityRight ψ) (Y₁ - Y₂) * ‖matrixToCLM X₁‖ := by
  have h := norm_tensor_sub_le_clm ψ (matrixToCLM X₁) (matrixToCLM X₂)
    (matrixToCLM Y₁) (matrixToCLM Y₂)
  simpa only [← matrixToCLM_sub, clmToMatrix_matrixToCLM] using h

end ExpectationEstimate

section NearVectors

/-- **Lemma 6.9 (L718–728)**: if `P` is an orthogonal projection and
`|‖ξ‖ ^ 2 - ‖η‖ ^ 2| ≤ ε₁`, `‖ξ - P η‖ ≤ ε₂`, then
`‖ξ - η‖ ≤ ε₂ + Real.sqrt (ε₁ + (‖ξ‖ + ‖η‖) * ε₂)`. -/
theorem near_vectors_of_proj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ξ η : H} {P : H →L[ℂ] H} (hP : IsStarProjection P)
    {ε₁ ε₂ : ℝ} (_hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hnorm : |‖ξ‖ ^ 2 - ‖η‖ ^ 2| ≤ ε₁) (hproj : ‖ξ - P η‖ ≤ ε₂) :
    ‖ξ - η‖ ≤ ε₂ + Real.sqrt (ε₁ + (‖ξ‖ + ‖η‖) * ε₂) := by
  have hpyth : ‖η‖ ^ 2 = ‖P η‖ ^ 2 + ‖(1 - P) η‖ ^ 2 := norm_sq_eq_proj_add_one_sub hP η
  have hPη_le : ‖P η‖ ≤ ‖η‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    linarith [sq_nonneg ‖(1 - P) η‖])
  have hη_sq_le : ‖η‖ ^ 2 ≤ ‖ξ‖ ^ 2 + ε₁ := by
    have hneg : ‖η‖ ^ 2 - ‖ξ‖ ^ 2 ≤ ε₁ :=
      le_of_abs_le ((abs_sub_comm (‖ξ‖ ^ 2) (‖η‖ ^ 2)) ▸ hnorm)
    linarith
  have hsub_le : ‖ξ‖ - ‖P η‖ ≤ ε₂ := (norm_sub_norm_le ξ (P η)).trans hproj
  have hperp_sq : ‖(1 - P) η‖ ^ 2 ≤ ε₁ + (‖ξ‖ + ‖η‖) * ε₂ := by
    have h1 : ‖(1 - P) η‖ ^ 2 ≤ ε₁ + (‖ξ‖ + ‖P η‖) * (‖ξ‖ - ‖P η‖) := by linarith
    have h2 : (‖ξ‖ + ‖P η‖) * (‖ξ‖ - ‖P η‖) ≤ (‖ξ‖ + ‖P η‖) * ε₂ :=
      mul_le_mul_of_nonneg_left hsub_le (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have h3 : (‖ξ‖ + ‖P η‖) * ε₂ ≤ (‖ξ‖ + ‖η‖) * ε₂ :=
      mul_le_mul_of_nonneg_right (add_le_add_right hPη_le ‖ξ‖) hε₂
    linarith
  have hperp : ‖(1 - P) η‖ ≤ Real.sqrt (ε₁ + (‖ξ‖ + ‖η‖) * ε₂) :=
    Real.le_sqrt_of_sq_le hperp_sq
  have hdiff : ξ - η = (ξ - P η) - (1 - P) η := by
    rw [sub_apply, one_apply_eq_self]
    abel
  rw [hdiff]
  exact (norm_sub_le _ _).trans (add_le_add hproj hperp)

end NearVectors

end Papers.arxiv_2103_01729
