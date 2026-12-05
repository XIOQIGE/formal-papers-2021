module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Bárány, Jozsef Solymosi, "Smaller
   Gershgorin disks for multiple eigenvalues for complex matrices", arXiv:2109.09000,
   https://arxiv.org/abs/2109.09000. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2109_09000.RowMedian

/-!
# Smaller Gershgorin Disks for Close Eigenvalues of Real Normal Matrices

This module formalizes Section 5 (`\label{sec:normal}`) of Imre Bárány and József Solymosi,
*Smaller Gershgorin disks for multiple eigenvalues for complex matrices* (`arXiv:2109.09000`,
`Gersh2022Oct.tex`), proving that any two distinct eigenvalues
`μ₁, μ₂ ∈ ℂ` of a real normal `n × n` matrix `A` simultaneously lie in a single enlarged reduced
Gershgorin disk `Metric.closedBall (A i i : ℂ) (reducedGershgorinRadius A i + √n * ‖μ₁ - μ₂‖)` for
some row index `i : Fin n`:

1. **Normality of symmetric matrices and complexification**: every symmetric square matrix over a
   star-ring with trivial involution satisfies `IsStarNormal`, and complexifying a real normal
   matrix via `A.map (algebraMap ℝ ℂ)` preserves `IsStarNormal`.
2. **Adjoint eigenvectors and Hermitian orthogonality**: for a complex normal matrix `B`, every
   eigenvector `B *ᵥ v = μ • v` satisfies `Bᴴ *ᵥ v = star μ • v`; eigenvectors attached to distinct
   eigenvalues satisfy `star v ⬝ᵥ w = 0` and hence obey the Pythagorean `ℓ₂` norm-square identity
   `∑ j, ‖α * v j + β * w j‖ ^ 2 = ∑ j, ‖α * v j‖ ^ 2 + ∑ j, ‖β * w j‖ ^ 2`.
3. **Zero-sum `ℓ_∞`-normalized combinations of orthogonal nonzero vectors**: for any
   `v, w : Fin n → ℂ` with `v ≠ 0`, `w ≠ 0`, and `star v ⬝ᵥ w = 0`, there exist scalars `α, β : ℂ`
   and a maximizing coordinate `i : Fin n` such that `∑ j, (α * v j + β * w j) = 0`,
   `α * v i + β * w i = 1`, `‖α * v j + β * w j‖ ≤ 1` for all `j`,
   `∑ j, ‖α * v j‖ ^ 2 ≤ n` and `∑ j, ‖β * w j‖ ^ 2 ≤ n`, and consequently
   `‖α * v j‖ ≤ √n` and `‖β * w j‖ ≤ √n` for all `j`.
4. **Simultaneous reduced Gershgorin disk inclusion**: combining the row-`i` expansion of
   `A.map (algebraMap ℝ ℂ) *ᵥ t` with `norm_offDiag_dot_le_reducedGershgorinRadius` yields the main
   normal-matrix bound for arbitrary complex eigenvalues, together with specializations to real
   eigenvalues and real symmetric matrices, and an explicit non-symmetric `3 × 3` real normal matrix
   witness with non-real eigenvalues `±i`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2109_09000`:

- `isStarNormal_of_isSymm`, `isStarNormal_map_algebraMap_complex`,
  `hasEigenvalue_map_algebraMap_complex_of_real`.
- `conjTranspose_mulVec_eq_star_smul_of_isStarNormal`,
  `star_dotProduct_eq_zero_of_isStarNormal_of_ne`,
  `sum_norm_sq_add_of_star_dotProduct_eq_zero`.
- `exists_zero_sum_eq_one_sum_sq_le_of_star_dotProduct_eq_zero`,
  `exists_zero_sum_eq_one_norm_le_one_of_star_dotProduct_eq_zero`.
- `exists_mem_closedBall_reducedRadius_of_isStarNormal`,
  `exists_mem_closedBall_reducedRadius_of_isStarNormal_real`,
  `exists_mem_closedBall_reducedRadius_of_isSymm`,
  `exists_mem_closedBall_reducedRadius_of_isSymm_real`.
- `normalBlockRotationMatrix`, `normalBlockRotationMatrix_def`,
  `isStarNormal_normalBlockRotationMatrix`, `not_isSymm_normalBlockRotationMatrix`,
  `hasEigenvalue_I_normalBlockRotationMatrix`, `hasEigenvalue_neg_I_normalBlockRotationMatrix`,
  `exists_mem_closedBall_reducedRadius_normalBlockRotationMatrix`.

## Source correspondence

- `Gersh2022Oct.tex` (`arXiv:2109.09000`), Section 5
  (`\label{sec:normal}`):
  - Normality of real symmetric matrices and complexification (`line 304`):
    `isStarNormal_of_isSymm`, `isStarNormal_map_algebraMap_complex`.
  - Orthogonality of eigenvectors for distinct eigenvalues and Pythagorean `ℓ₂` identity
    (`lines 304, 329–333`):
    `conjTranspose_mulVec_eq_star_smul_of_isStarNormal`,
    `star_dotProduct_eq_zero_of_isStarNormal_of_ne`,
    `sum_norm_sq_add_of_star_dotProduct_eq_zero`.
  - Zero-sum `ℓ_∞`-normalized linear combination and `√n` error bound (`lines 311–314, 329–333`):
    `exists_zero_sum_eq_one_sum_sq_le_of_star_dotProduct_eq_zero`,
    `exists_zero_sum_eq_one_norm_le_one_of_star_dotProduct_eq_zero`.
  - Main reduced Gershgorin disk theorem for real normal matrices (`\label{th:norm}`,
    `lines 306–334`):
    `exists_mem_closedBall_reducedRadius_of_isStarNormal`,
    `exists_mem_closedBall_reducedRadius_of_isStarNormal_real`,
    `exists_mem_closedBall_reducedRadius_of_isSymm`,
    `exists_mem_closedBall_reducedRadius_of_isSymm_real`.
-/

public section

namespace Papers.arxiv_2109_09000

open Matrix

/-! ### Real symmetric normality and complexification of real normal matrices -/

section Normality

/-- Every symmetric square matrix `A` over a star-ring with trivial star involution satisfies
`IsStarNormal A`, since `star A = Aᴴ = Aᵀ = A`. -/
theorem isStarNormal_of_isSymm {ι R : Type*} [Fintype ι] [Semiring R] [StarRing R]
    [TrivialStar R] {A : Matrix ι ι R} (hA : A.IsSymm) : IsStarNormal A :=
  ⟨by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hA.eq]⟩

/-- Mapping a real normal matrix `A : Matrix ι ι ℝ` entrywise into `ℂ` via `algebraMap ℝ ℂ`
produces a complex normal matrix. -/
theorem isStarNormal_map_algebraMap_complex {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) [IsStarNormal A] :
    IsStarNormal (A.map (algebraMap ℝ ℂ)) := by
  refine ⟨?_⟩
  have hconj : (A.map (algebraMap ℝ ℂ))ᴴ = Aᵀ.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  have hcomm : Aᵀ * A = A * Aᵀ := by
    have h := star_comm_self' A
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  rw [commute_iff_eq, star_eq_conjTranspose, hconj, ← Matrix.map_mul, hcomm, Matrix.map_mul]

/-- If `μ : ℝ` is an eigenvalue of `Matrix.toLin' A` for a real matrix `A`, then `(μ : ℂ)` is an
eigenvalue of `Matrix.toLin' (A.map (algebraMap ℝ ℂ))`. -/
theorem hasEigenvalue_map_algebraMap_complex_of_real {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) (μ : ℂ) := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_eq : A *ᵥ v = μ • v := by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul
  let vC : Fin n → ℂ := (algebraMap ℝ ℂ) ∘ v
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := vC) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    ext j
    have hj := (RingHom.map_mulVec (algebraMap ℝ ℂ) A v j).symm
    rw [hv_eq] at hj
    simpa [vC] using hj
  · intro hvC0
    apply hv.2
    ext j
    have hj : ((v j : ℝ) : ℂ) = 0 := congr_fun hvC0 j
    exact Complex.ofReal_eq_zero.mp hj

end Normality

/-! ### Adjoint eigenvectors and Hermitian orthogonality for complex normal matrices -/

section NormalEigenvectors

private lemma eq_zero_of_star_dotProduct_self_eq_zero {ι : Type*} [Fintype ι] {z : ι → ℂ}
    (hz : star z ⬝ᵥ z = 0) : z = 0 := by
  have hre : (star z ⬝ᵥ z).re = 0 := by rw [hz, Complex.zero_re]
  have hsum : (∑ j : ι, Complex.normSq (z j)) = 0 := by
    rw [← hre]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Complex.normSq_nonneg (z j)).mp hsum
  ext j
  exact Complex.normSq_eq_zero.mp (hall j (Finset.mem_univ j))

/-- If `v : ι → ℂ` satisfies `B *ᵥ v = μ • v` for a complex normal matrix `B`, then `v` is also an
eigenvector of the conjugate transpose `Bᴴ` with conjugate eigenvalue `star μ`. -/
theorem conjTranspose_mulVec_eq_star_smul_of_isStarNormal {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℂ} [IsStarNormal B] {μ : ℂ} {v : ι → ℂ} (hv : B *ᵥ v = μ • v) :
    Bᴴ *ᵥ v = star μ • v := by
  classical
  let M : Matrix ι ι ℂ := B - μ • 1
  have hMv : M *ᵥ v = 0 := by
    simp [M, sub_mulVec, smul_mulVec, one_mulVec, hv]
  have hMH : Mᴴ = Bᴴ - star μ • 1 := by
    simp [M, conjTranspose_sub, conjTranspose_smul, conjTranspose_one]
  have hcommB : Commute Bᴴ B := by
    simpa only [star_eq_conjTranspose] using star_comm_self (x := B)
  have hcommM : M * Mᴴ = Mᴴ * M := by
    have hc : Commute Mᴴ M := by
      rw [hMH]
      exact (hcommB.sub_right ((Commute.one_right Bᴴ).smul_right μ)).sub_left
        (((Commute.one_left B).sub_right
          ((Commute.one_left (1 : Matrix ι ι ℂ)).smul_right μ)).smul_left (star μ))
    exact hc.eq.symm
  have hdot : star (Mᴴ *ᵥ v) ⬝ᵥ (Mᴴ *ᵥ v) = 0 := by
    calc
      star (Mᴴ *ᵥ v) ⬝ᵥ (Mᴴ *ᵥ v)
        = (star v ᵥ* M) ⬝ᵥ (Mᴴ *ᵥ v) := by rw [star_mulVec, conjTranspose_conjTranspose]
      _ = star v ⬝ᵥ ((M * Mᴴ) *ᵥ v) := by rw [← dotProduct_mulVec, mulVec_mulVec]
      _ = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by rw [hcommM]
      _ = star v ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ v)) := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hMv, mulVec_zero, dotProduct_zero]
  have hMHv : Mᴴ *ᵥ v = 0 := eq_zero_of_star_dotProduct_self_eq_zero hdot
  rw [hMH, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hMHv
  exact hMHv

/-- Eigenvectors of a complex normal matrix `B` belonging to distinct eigenvalues `μ₁ ≠ μ₂` are
orthogonal with respect to the Hermitian dot product `star v ⬝ᵥ w`. -/
theorem star_dotProduct_eq_zero_of_isStarNormal_of_ne {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℂ} [IsStarNormal B] {μ₁ μ₂ : ℂ} {v w : ι → ℂ}
    (hv : B *ᵥ v = μ₁ • v) (hw : B *ᵥ w = μ₂ • w) (hne : μ₁ ≠ μ₂) :
    star v ⬝ᵥ w = 0 := by
  have hwH : Bᴴ *ᵥ w = star μ₂ • w := conjTranspose_mulVec_eq_star_smul_of_isStarNormal hw
  have heq : star μ₁ * (star v ⬝ᵥ w) = star μ₂ * (star v ⬝ᵥ w) := by
    calc
      star μ₁ * (star v ⬝ᵥ w)
        = star (μ₁ • v) ⬝ᵥ w := by rw [star_smul, smul_dotProduct, smul_eq_mul]
      _ = star (B *ᵥ v) ⬝ᵥ w := by rw [hv]
      _ = (star v ᵥ* Bᴴ) ⬝ᵥ w := by rw [star_mulVec]
      _ = star v ⬝ᵥ (Bᴴ *ᵥ w) := by rw [← dotProduct_mulVec]
      _ = star v ⬝ᵥ (star μ₂ • w) := by rw [hwH]
      _ = star μ₂ * (star v ⬝ᵥ w) := by rw [dotProduct_smul, smul_eq_mul]
  have hsub : (star μ₁ - star μ₂) * (star v ⬝ᵥ w) = 0 := by
    rw [sub_mul, sub_eq_zero]
    exact heq
  have hstar_ne : star μ₁ - star μ₂ ≠ 0 :=
    sub_ne_zero.mpr (star_injective.ne hne)
  exact (mul_eq_zero.mp hsub).resolve_left hstar_ne

/-- **Pythagorean `ℓ₂` identity on `ι → ℂ`**: if `star v ⬝ᵥ w = 0`, then for every pair of complex
scalars `α, β : ℂ`, `∑ j, ‖α * v j + β * w j‖ ^ 2 = ∑ j, ‖α * v j‖ ^ 2 + ∑ j, ‖β * w j‖ ^ 2`. -/
theorem sum_norm_sq_add_of_star_dotProduct_eq_zero {ι : Type*} [Fintype ι] {v w : ι → ℂ}
    (horth : star v ⬝ᵥ w = 0) (α β : ℂ) :
    (∑ j : ι, ‖α * v j + β * w j‖ ^ 2) =
      (∑ j : ι, ‖α * v j‖ ^ 2) + ∑ j : ι, ‖β * w j‖ ^ 2 := by
  let u : ι → ℂ := fun j ↦ α * v j + β * w j
  have hnorm_dot : ∀ z : ι → ℂ, (∑ j : ι, ‖z j‖ ^ 2) = (star z ⬝ᵥ z).re := fun z ↦ by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have horth_wv : star w ⬝ᵥ v = 0 := by
    have h := congr_arg star horth
    rwa [star_dotProduct, star_star, star_zero] at h
  have hu_dot : star u ⬝ᵥ u =
      star (fun j ↦ α * v j) ⬝ᵥ (fun j ↦ α * v j) +
        star (fun j ↦ β * w j) ⬝ᵥ (fun j ↦ β * w j) := by
    have hu_eq : u = α • v + β • w := rfl
    have hav : (fun j ↦ α * v j) = α • v := rfl
    have hbw : (fun j ↦ β * w j) = β • w := rfl
    rw [hu_eq, hav, hbw, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [star_smul, smul_dotProduct, dotProduct_smul, horth, horth_wv, smul_zero,
      add_zero, zero_add]
  change (∑ j : ι, ‖u j‖ ^ 2) =
    (∑ j : ι, ‖(fun j ↦ α * v j) j‖ ^ 2) + ∑ j : ι, ‖(fun j ↦ β * w j) j‖ ^ 2
  rw [hnorm_dot u, hnorm_dot (fun j ↦ α * v j), hnorm_dot (fun j ↦ β * w j), hu_dot,
    Complex.add_re]

end NormalEigenvectors

/-! ### Zero-sum `ℓ_∞`-normalized combination of orthogonal nonzero vectors -/

section ZeroSumCombination

/-- Given nonzero complex vectors `v, w : Fin n → ℂ` that are orthogonal (`star v ⬝ᵥ w = 0`), there
exist scalars `α, β : ℂ` and a coordinate index `i : Fin n` such that:
1. the linear combination `t j = α * v j + β * w j` has coordinate sum `0`,
2. `t i = 1`,
3. `‖t j‖ ≤ 1` for all `j : Fin n`, and
4. `∑ j, ‖α * v j‖ ^ 2 ≤ n` and `∑ j, ‖β * w j‖ ^ 2 ≤ n`. -/
theorem exists_zero_sum_eq_one_sum_sq_le_of_star_dotProduct_eq_zero {n : ℕ}
    {v w : Fin n → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) (horth : star v ⬝ᵥ w = 0) :
    ∃ (α β : ℂ) (i : Fin n),
      (∑ j : Fin n, (α * v j + β * w j) = 0) ∧
        α * v i + β * w i = 1 ∧
        (∀ j : Fin n, ‖α * v j + β * w j‖ ≤ 1) ∧
        (∑ j : Fin n, ‖α * v j‖ ^ 2 ≤ (n : ℝ)) ∧
        (∑ j : Fin n, ‖β * w j‖ ^ 2 ≤ (n : ℝ)) := by
  let sv : ℂ := ∑ j : Fin n, v j
  let sw : ℂ := ∑ j : Fin n, w j
  let α₀ : ℂ := if sv = 0 then 1 else -sw
  let β₀ : ℂ := if sv = 0 then 0 else sv
  let u : Fin n → ℂ := fun j ↦ α₀ * v j + β₀ * w j
  have hu_sum : ∑ j : Fin n, u j = 0 := by
    simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum]
    change α₀ * sv + β₀ * sw = 0
    by_cases hsv : sv = 0
    · simp [α₀, β₀, hsv]
    · simp only [α₀, β₀, hsv, ↓reduceIte]
      ring
  have hu_ne : u ≠ 0 := by
    intro hu0
    by_cases hsv : sv = 0
    · apply hv
      ext j
      have hj := congr_fun hu0 j
      simpa [u, α₀, β₀, hsv] using hj
    · have horth_wv : star w ⬝ᵥ v = 0 := by
        have h := congr_arg star horth
        rwa [star_dotProduct, star_star, star_zero] at h
      have hwu : star w ⬝ᵥ u = 0 := by rw [hu0, dotProduct_zero]
      have hu_smul : u = α₀ • v + β₀ • w := rfl
      rw [hu_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, horth_wv, smul_zero, zero_add,
        smul_eq_mul] at hwu
      have hβ₀_ne : β₀ ≠ 0 := by simp [β₀, hsv]
      have hww : star w ⬝ᵥ w = 0 := (mul_eq_zero.mp hwu).resolve_left hβ₀_ne
      exact hw (eq_zero_of_star_dotProduct_self_eq_zero hww)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu_ne
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  obtain ⟨i, -, hi_max⟩ := Finset.exists_mem_eq_sup' huniv_ne (fun j : Fin n ↦ ‖u j‖)
  have hi_ge : ∀ j : Fin n, ‖u j‖ ≤ ‖u i‖ := fun j ↦ by
    rw [← hi_max]
    exact Finset.le_sup' (fun k : Fin n ↦ ‖u k‖) (Finset.mem_univ j)
  have hui_pos : 0 < ‖u i‖ := (norm_pos_iff.mpr hj₀).trans_le (hi_ge j₀)
  have hui_ne : u i ≠ 0 := norm_ne_zero_iff.mp hui_pos.ne'
  let α : ℂ := α₀ / u i
  let β : ℂ := β₀ / u i
  have ht_eq : ∀ j : Fin n, α * v j + β * w j = u j / u i := fun j ↦ by
    dsimp only [α, β, u]
    ring
  have ht_sum : ∑ j : Fin n, (α * v j + β * w j) = 0 := by
    simp_rw [ht_eq, div_eq_mul_inv, ← Finset.sum_mul, hu_sum, zero_mul]
  have hti : α * v i + β * w i = 1 := by
    rw [ht_eq i, div_self hui_ne]
  have ht_le : ∀ j : Fin n, ‖α * v j + β * w j‖ ≤ 1 := fun j ↦ by
    rw [ht_eq j, norm_div]
    exact (div_le_one hui_pos).mpr (hi_ge j)
  have hpyth := sum_norm_sq_add_of_star_dotProduct_eq_zero horth α β
  have hsum_le_n : (∑ j : Fin n, ‖α * v j + β * w j‖ ^ 2) ≤ (n : ℝ) := by
    calc
      (∑ j : Fin n, ‖α * v j + β * w j‖ ^ 2)
        ≤ ∑ _j : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          nlinarith [ht_le j, norm_nonneg (α * v j + β * w j)]
      _ = (n : ℝ) := by simp
  have hsum_v_nonneg : 0 ≤ ∑ j : Fin n, ‖α * v j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_w_nonneg : 0 ≤ ∑ j : Fin n, ‖β * w j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨α, β, i, ht_sum, hti, ht_le, by linarith, by linarith⟩

/-- Given nonzero complex vectors `v, w : Fin n → ℂ` that are orthogonal (`star v ⬝ᵥ w = 0`), there
exist scalars `α, β : ℂ` and a coordinate index `i : Fin n` such that:
1. the linear combination `t j = α * v j + β * w j` has coordinate sum `0`,
2. `t i = 1`,
3. `‖t j‖ ≤ 1` for all `j : Fin n`, and
4. `‖α * v j‖ ≤ √n` and `‖β * w j‖ ≤ √n` for all `j : Fin n`. -/
theorem exists_zero_sum_eq_one_norm_le_one_of_star_dotProduct_eq_zero {n : ℕ}
    {v w : Fin n → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) (horth : star v ⬝ᵥ w = 0) :
    ∃ (α β : ℂ) (i : Fin n),
      (∑ j : Fin n, (α * v j + β * w j) = 0) ∧
        α * v i + β * w i = 1 ∧
        (∀ j : Fin n, ‖α * v j + β * w j‖ ≤ 1) ∧
        (∀ j : Fin n, ‖α * v j‖ ≤ Real.sqrt n) ∧
        (∀ j : Fin n, ‖β * w j‖ ≤ Real.sqrt n) := by
  obtain ⟨α, β, i, ht_sum, hti, ht_le, hsum_v, hsum_w⟩ :=
    exists_zero_sum_eq_one_sum_sq_le_of_star_dotProduct_eq_zero hv hw horth
  have hv_le : ∀ j : Fin n, ‖α * v j‖ ≤ Real.sqrt n := fun j ↦ by
    have hsq_le : ‖α * v j‖ ^ 2 ≤ (n : ℝ) :=
      (Finset.single_le_sum (f := fun k : Fin n ↦ ‖α * v k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j)).trans hsum_v
    rw [← Real.sqrt_sq (norm_nonneg (α * v j))]
    exact Real.sqrt_le_sqrt hsq_le
  have hw_le : ∀ j : Fin n, ‖β * w j‖ ≤ Real.sqrt n := fun j ↦ by
    have hsq_le : ‖β * w j‖ ^ 2 ≤ (n : ℝ) :=
      (Finset.single_le_sum (f := fun k : Fin n ↦ ‖β * w k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j)).trans hsum_w
    rw [← Real.sqrt_sq (norm_nonneg (β * w j))]
    exact Real.sqrt_le_sqrt hsq_le
  exact ⟨α, β, i, ht_sum, hti, ht_le, hv_le, hw_le⟩

end ZeroSumCombination

/-! ### Simultaneous reduced Gershgorin disk theorem for real normal matrices -/

section ReducedDiskNormal

/-- If `μ₁` and `μ₂` are distinct complex eigenvalues of a real normal `n × n` matrix `A` (viewed
on `ℂ^n` via `A.map (algebraMap ℝ ℂ)`), then there exists a single row index `i : Fin n` such that
both `μ₁` and `μ₂` lie in the closed disk centered at `A i i` of radius
`reducedGershgorinRadius A i + √n * ‖μ₁ - μ₂‖`. -/
theorem exists_mem_closedBall_reducedRadius_of_isStarNormal {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) [IsStarNormal A] {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂)
    (hμ₁ : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ₁)
    (hμ₂ : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ₂) :
    ∃ i : Fin n,
      μ₁ ∈ Metric.closedBall (A i i : ℂ)
        (reducedGershgorinRadius A i + Real.sqrt n * ‖μ₁ - μ₂‖) ∧
      μ₂ ∈ Metric.closedBall (A i i : ℂ)
        (reducedGershgorinRadius A i + Real.sqrt n * ‖μ₁ - μ₂‖) := by
  let B : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  have instB : IsStarNormal B := isStarNormal_map_algebraMap_complex A
  obtain ⟨v, hv_eig⟩ := hμ₁.exists_hasEigenvector
  obtain ⟨w, hw_eig⟩ := hμ₂.exists_hasEigenvector
  have hv_eq : B *ᵥ v = μ₁ • v := by simpa [B, Matrix.toLin'_apply] using hv_eig.apply_eq_smul
  have hw_eq : B *ᵥ w = μ₂ • w := by simpa [B, Matrix.toLin'_apply] using hw_eig.apply_eq_smul
  have horth : star v ⬝ᵥ w = 0 :=
    star_dotProduct_eq_zero_of_isStarNormal_of_ne hv_eq hw_eq hne
  obtain ⟨α, β, i, ht_sum, hti, ht_le, hv_le, hw_le⟩ :=
    exists_zero_sum_eq_one_norm_le_one_of_star_dotProduct_eq_zero hv_eig.2 hw_eig.2 horth
  let t : Fin n → ℂ := fun j ↦ α * v j + β * w j
  let S : ℂ := ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * t j
  have hS_le : ‖S‖ ≤ reducedGershgorinRadius A i :=
    norm_offDiag_dot_le_reducedGershgorinRadius A i ht_sum ht_le
  have hrow_lhs : (B *ᵥ t) i = (A i i : ℂ) + S := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ B i j * t j) (Finset.mem_univ i)
    have hti' : t i = 1 := hti
    have hB_apply : ∀ j : Fin n, B i j = (A i j : ℂ) := fun _ ↦ rfl
    change (∑ j : Fin n, B i j * t j) = (A i i : ℂ) + S
    rw [← hsplit, hB_apply i, hti', mul_one]
    rfl
  have hrow_rhs : (B *ᵥ t) i = μ₁ * (α * v i) + μ₂ * (β * w i) := by
    have ht_lin : t = α • v + β • w := rfl
    have hBt : B *ᵥ t = α • (μ₁ • v) + β • (μ₂ • w) := by
      rw [ht_lin, mulVec_add, mulVec_smul, mulVec_smul, hv_eq, hw_eq]
    have hi := congr_fun hBt i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    linear_combination hi
  have hμ₁_id : μ₁ - (A i i : ℂ) = S - (μ₂ - μ₁) * (β * w i) := by
    have hcomb : (A i i : ℂ) + S = μ₁ * (α * v i + β * w i) + (μ₂ - μ₁) * (β * w i) := by
      calc
        (A i i : ℂ) + S = (B *ᵥ t) i := hrow_lhs.symm
        _ = μ₁ * (α * v i) + μ₂ * (β * w i) := hrow_rhs
        _ = μ₁ * (α * v i + β * w i) + (μ₂ - μ₁) * (β * w i) := by ring
    rw [hti, mul_one] at hcomb
    linear_combination -hcomb
  have hμ₂_id : μ₂ - (A i i : ℂ) = S - (μ₁ - μ₂) * (α * v i) := by
    have hcomb : (A i i : ℂ) + S = μ₂ * (α * v i + β * w i) + (μ₁ - μ₂) * (α * v i) := by
      calc
        (A i i : ℂ) + S = (B *ᵥ t) i := hrow_lhs.symm
        _ = μ₁ * (α * v i) + μ₂ * (β * w i) := hrow_rhs
        _ = μ₂ * (α * v i + β * w i) + (μ₁ - μ₂) * (α * v i) := by ring
    rw [hti, mul_one] at hcomb
    linear_combination -hcomb
  refine ⟨i, Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
  · rw [Complex.dist_eq, hμ₁_id]
    calc
      ‖S - (μ₂ - μ₁) * (β * w i)‖
        ≤ ‖S‖ + ‖(μ₂ - μ₁) * (β * w i)‖ := norm_sub_le _ _
      _ = ‖S‖ + ‖μ₁ - μ₂‖ * ‖β * w i‖ := by rw [norm_mul, norm_sub_rev]
      _ ≤ reducedGershgorinRadius A i + ‖μ₁ - μ₂‖ * Real.sqrt n :=
        add_le_add hS_le (mul_le_mul_of_nonneg_left (hw_le i) (norm_nonneg _))
      _ = reducedGershgorinRadius A i + Real.sqrt n * ‖μ₁ - μ₂‖ := by ring
  · rw [Complex.dist_eq, hμ₂_id]
    calc
      ‖S - (μ₁ - μ₂) * (α * v i)‖
        ≤ ‖S‖ + ‖(μ₁ - μ₂) * (α * v i)‖ := norm_sub_le _ _
      _ = ‖S‖ + ‖μ₁ - μ₂‖ * ‖α * v i‖ := by rw [norm_mul]
      _ ≤ reducedGershgorinRadius A i + ‖μ₁ - μ₂‖ * Real.sqrt n :=
        add_le_add hS_le (mul_le_mul_of_nonneg_left (hv_le i) (norm_nonneg _))
      _ = reducedGershgorinRadius A i + Real.sqrt n * ‖μ₁ - μ₂‖ := by ring

/-- Specialization of `exists_mem_closedBall_reducedRadius_of_isStarNormal` to distinct real
eigenvalues `μ₁, μ₂ : ℝ` of `Matrix.toLin' A`: both lie in the real closed interval (ball)
`Metric.closedBall (A i i) (reducedGershgorinRadius A i + √n * |μ₁ - μ₂|)` for a common row `i`. -/
theorem exists_mem_closedBall_reducedRadius_of_isStarNormal_real {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) [IsStarNormal A] {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂)
    (hμ₁ : Module.End.HasEigenvalue (Matrix.toLin' A) μ₁)
    (hμ₂ : Module.End.HasEigenvalue (Matrix.toLin' A) μ₂) :
    ∃ i : Fin n,
      μ₁ ∈ Metric.closedBall (A i i) (reducedGershgorinRadius A i + Real.sqrt n * |μ₁ - μ₂|) ∧
      μ₂ ∈ Metric.closedBall (A i i) (reducedGershgorinRadius A i + Real.sqrt n * |μ₁ - μ₂|) := by
  have hneC : (μ₁ : ℂ) ≠ (μ₂ : ℂ) := Complex.ofReal_injective.ne hne
  obtain ⟨i, h₁, h₂⟩ := exists_mem_closedBall_reducedRadius_of_isStarNormal A hneC
    (hasEigenvalue_map_algebraMap_complex_of_real hμ₁)
    (hasEigenvalue_map_algebraMap_complex_of_real hμ₂)
  have hdist : ∀ a b : ℝ, dist (a : ℂ) (b : ℂ) = dist a b := fun a b ↦ by
    rw [Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hnorm : ‖(μ₁ : ℂ) - (μ₂ : ℂ)‖ = |μ₁ - μ₂| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨i, ?_, ?_⟩
  · simpa only [Metric.mem_closedBall, hdist, hnorm] using h₁
  · simpa only [Metric.mem_closedBall, hdist, hnorm] using h₂

/-- Corollary of `exists_mem_closedBall_reducedRadius_of_isStarNormal` for real symmetric
matrices `A : Matrix (Fin n) (Fin n) ℝ` with distinct complex eigenvalues. -/
theorem exists_mem_closedBall_reducedRadius_of_isSymm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂)
    (hμ₁ : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ₁)
    (hμ₂ : Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ₂) :
    ∃ i : Fin n,
      μ₁ ∈ Metric.closedBall (A i i : ℂ)
        (reducedGershgorinRadius A i + Real.sqrt n * ‖μ₁ - μ₂‖) ∧
      μ₂ ∈ Metric.closedBall (A i i : ℂ)
        (reducedGershgorinRadius A i + Real.sqrt n * ‖μ₁ - μ₂‖) := by
  have instA : IsStarNormal A := isStarNormal_of_isSymm hA
  exact exists_mem_closedBall_reducedRadius_of_isStarNormal A hne hμ₁ hμ₂

/-- Corollary of `exists_mem_closedBall_reducedRadius_of_isStarNormal_real` for real symmetric
matrices `A : Matrix (Fin n) (Fin n) ℝ` with distinct real eigenvalues. -/
theorem exists_mem_closedBall_reducedRadius_of_isSymm_real {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂)
    (hμ₁ : Module.End.HasEigenvalue (Matrix.toLin' A) μ₁)
    (hμ₂ : Module.End.HasEigenvalue (Matrix.toLin' A) μ₂) :
    ∃ i : Fin n,
      μ₁ ∈ Metric.closedBall (A i i) (reducedGershgorinRadius A i + Real.sqrt n * |μ₁ - μ₂|) ∧
      μ₂ ∈ Metric.closedBall (A i i) (reducedGershgorinRadius A i + Real.sqrt n * |μ₁ - μ₂|) := by
  have instA : IsStarNormal A := isStarNormal_of_isSymm hA
  exact exists_mem_closedBall_reducedRadius_of_isStarNormal_real A hne hμ₁ hμ₂

end ReducedDiskNormal

/-! ### Non-symmetric `3 × 3` real normal matrix witness with non-real eigenvalues -/

section Witness

/-- Explicit `3 × 3` real block-rotation matrix `[[0, 1, 0], [-1, 0, 0], [0, 0, 2]]`, which is
normal over `ℝ` (`Aᵀ * A = A * Aᵀ = diag(1, 1, 4)`) without being symmetric, and has distinct
non-real eigenvalues `i` and `-i`. -/
def normalBlockRotationMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => -1
    | 2, 2 => 2
    | _, _ => 0

/-- Definitional expansion of `normalBlockRotationMatrix`. -/
theorem normalBlockRotationMatrix_def :
    normalBlockRotationMatrix =
      Matrix.of fun (i j : Fin 3) ↦
        match i, j with
        | 0, 1 => (1 : ℝ)
        | 1, 0 => -1
        | 2, 2 => 2
        | _, _ => 0 := by rfl

/-- `normalBlockRotationMatrix` is normal (`IsStarNormal`). -/
theorem isStarNormal_normalBlockRotationMatrix : IsStarNormal normalBlockRotationMatrix := by
  refine ⟨?_⟩
  rw [commute_iff_eq, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalBlockRotationMatrix_def, Matrix.mul_apply, Function.swap, Fin.sum_univ_three]

/-- `normalBlockRotationMatrix` is not symmetric. -/
theorem not_isSymm_normalBlockRotationMatrix : ¬ normalBlockRotationMatrix.IsSymm := by
  intro hsymm
  have h01 := hsymm.apply 0 1
  norm_num [normalBlockRotationMatrix_def] at h01

/-- `Complex.I` is an eigenvalue of `normalBlockRotationMatrix` over `ℂ` (with eigenvector
`(1, i, 0)`). -/
theorem hasEigenvalue_I_normalBlockRotationMatrix :
    Module.End.HasEigenvalue
      (Matrix.toLin' (normalBlockRotationMatrix.map (algebraMap ℝ ℂ))) Complex.I := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, Complex.I, 0]) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;>
      simp [normalBlockRotationMatrix_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  · intro h
    have h0 : (![1, Complex.I, 0] : Fin 3 → ℂ) 0 = 0 := congr_fun h 0
    norm_num at h0

/-- `-Complex.I` is an eigenvalue of `normalBlockRotationMatrix` over `ℂ` (with eigenvector
`(1, -i, 0)`). -/
theorem hasEigenvalue_neg_I_normalBlockRotationMatrix :
    Module.End.HasEigenvalue
      (Matrix.toLin' (normalBlockRotationMatrix.map (algebraMap ℝ ℂ))) (-Complex.I) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, -Complex.I, 0]) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;>
      simp [normalBlockRotationMatrix_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  · intro h
    have h0 : (![1, -Complex.I, 0] : Fin 3 → ℂ) 0 = 0 := congr_fun h 0
    norm_num at h0

/-- Intended-domain non-vacuity witness for `exists_mem_closedBall_reducedRadius_of_isStarNormal`:
`normalBlockRotationMatrix` is a non-symmetric `3 × 3` real normal matrix with distinct non-real
eigenvalues `Complex.I` and `-Complex.I`, both belonging to a common reduced Gershgorin disk of
radius `reducedGershgorinRadius normalBlockRotationMatrix i + √3 * ‖i - (-i)‖`. -/
theorem exists_mem_closedBall_reducedRadius_normalBlockRotationMatrix :
    let A := normalBlockRotationMatrix
    IsStarNormal A ∧
      ¬ A.IsSymm ∧
      Complex.I ≠ -Complex.I ∧
      Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) Complex.I ∧
      Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) (-Complex.I) ∧
      ∃ i : Fin 3,
        Complex.I ∈ Metric.closedBall (A i i : ℂ)
          (reducedGershgorinRadius A i + Real.sqrt (3 : ℕ) * ‖Complex.I - (-Complex.I)‖) ∧
        -Complex.I ∈ Metric.closedBall (A i i : ℂ)
          (reducedGershgorinRadius A i + Real.sqrt (3 : ℕ) * ‖Complex.I - (-Complex.I)‖) := by
  have hI_ne : (Complex.I : ℂ) ≠ -Complex.I := by
    intro h
    have him := congr_arg Complex.im h
    norm_num at him
  have instA : IsStarNormal normalBlockRotationMatrix := isStarNormal_normalBlockRotationMatrix
  exact ⟨instA, not_isSymm_normalBlockRotationMatrix, hI_ne,
    hasEigenvalue_I_normalBlockRotationMatrix, hasEigenvalue_neg_I_normalBlockRotationMatrix,
    exists_mem_closedBall_reducedRadius_of_isStarNormal normalBlockRotationMatrix hI_ne
      hasEigenvalue_I_normalBlockRotationMatrix hasEigenvalue_neg_I_normalBlockRotationMatrix⟩

end Witness

end Papers.arxiv_2109_09000
