module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinsheng Liu, Yiwei Yan, Li You, Wenji
   Wang, Hongtao Duan, "Spatial Covariance Matrix Reconstruction for DOA Estimation in Hybrid
   Massive MIMO Systems with Multiple Radio Frequency Chains", arXiv:2106.10709 (v1),
   https://arxiv.org/abs/2106.10709. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2106_10709.SignalModel

/-!
# Low-Complexity Toeplitz Compression and Sample-Count Lower Bound

This module formalizes Section IV-A and the discrete linear-convolution representation in
Section IV-B of Yinsheng Liu, Yiwei Yan, Li You, Wenji Wang, and Hongtao Duan, *Spatial
Covariance Matrix Reconstruction for DOA Estimation in Hybrid Massive MIMO Systems with Multiple
Radio Frequency Chains* (`arXiv:2106.10709v1`).

## Main declarations

- `Papers.arxiv_2106_10709.toeplitzFromLagVec`,
  `Papers.arxiv_2106_10709.lagVecOfToeplitz`,
  `Papers.arxiv_2106_10709.toeplitzFromLagVec_lagVecOfToeplitz`,
  `Papers.arxiv_2106_10709.lagVecOfToeplitz_toeplitzFromLagVec`: bijection between
  $(M/N) \times (M/N)$ Toeplitz matrices and $(2M/N - 1)$-dimensional non-repeated lag vectors
  $\boldsymbol{\gamma}_{n_1, n_2}$.
- `Papers.arxiv_2106_10709.toeplitzExpansionMatrix`,
  `Papers.arxiv_2106_10709.vec_toeplitzFromLagVec_eq_mulVec`: duplication matrix $\mathbf{E}$
  satisfying $\mathrm{vec}(\mathbf{R}_{n_1, n_2}) = \mathbf{E} \boldsymbol{\gamma}_{n_1, n_2}$.
- `Papers.arxiv_2106_10709.compressedSteering`,
  `Papers.arxiv_2106_10709.compressedSensingMatrix`,
  `Papers.arxiv_2106_10709.compressedSensingMatrix_mulVec`: low-complexity compressed steering
  vectors $\mathbf{b}_{n_1, n_2}^{(q)}$ and measurement matrix $\mathbf{B}_{n_1, n_2}$.
- `Papers.arxiv_2106_10709.lowerWindowBound`, `Papers.arxiv_2106_10709.upperWindowBound`,
  `Papers.arxiv_2106_10709.paddedSubarraySteering`,
  `Papers.arxiv_2106_10709.compressedSteering_apply_eq_padded_sum`,
  `Papers.arxiv_2106_10709.compressedSteering_apply_eq_sum`: zero-padded sequence
  $\widetilde{a}_{m,n}$ and discrete linear-convolution representation of
  $b_{n_1, n_2}^{(q)}[m_0]$.
- `Papers.arxiv_2106_10709.gramMatrix_det_eq_zero_of_lt`: necessity of the bound
  $Q \ge 2M/N - 1$ (singularity of $\mathbf{B}_{n_1, n_2}^{\mathrm{H}} \mathbf{B}_{n_1, n_2}$
  for any DOA grid with $Q < 2M/N - 1$).

## Source correspondence

- `lagVecOfToeplitz`, `toeplitzFromLagVec`, `toeplitzExpansionMatrix`,
  `vec_toeplitzFromLagVec_eq_mulVec`: Equations (22)–(24) (`manuscript_double.tex:214-238`).
- `compressedSteering`, `compressedSensingMatrix`, `compressedSensingMatrix_mulVec`: Equations
  (25)–(28) (`manuscript_double.tex:241-254`).
- `gramMatrix_det_eq_zero_of_lt`: sample-count necessity bound $Q \ge 2M/N - 1$
  (`manuscript_double.tex:275-279`, `386`).
- `paddedSubarraySteering`, `compressedSteering_apply_eq_padded_sum`, `lowerWindowBound`,
  `upperWindowBound`, `compressedSteering_apply_eq_sum`: Equations (33)–(38)
  (`manuscript_double.tex:293-334`).
-/

public section

namespace Papers.arxiv_2106_10709

open Complex Real Matrix

/-- Construct the $(M/N) \times (M/N)$ Toeplitz matrix from its $(2M/N - 1)$-entry lag vector
$\boldsymbol{\gamma} = (\gamma[1 - M/N], \dots, \gamma[M/N - 1])^{\mathrm{T}}$. -/
noncomputable def toeplitzFromLagVec (M N : ℕ) (γ : Fin (2 * (M / N) - 1) → ℂ) :
    Matrix (Fin (M / N)) (Fin (M / N)) ℂ :=
  Matrix.toeplitz (M / N) fun k : ℤ ↦
    if h : 0 ≤ k + ((M / N : ℤ) - 1) ∧ (k + ((M / N : ℤ) - 1)).toNat < 2 * (M / N) - 1 then
      γ ⟨(k + ((M / N : ℤ) - 1)).toNat, h.2⟩
    else 0

theorem toeplitzFromLagVec_def (M N : ℕ) (γ : Fin (2 * (M / N) - 1) → ℂ) :
    toeplitzFromLagVec M N γ =
      Matrix.toeplitz (M / N) fun k : ℤ ↦
        if h : 0 ≤ k + ((M / N : ℤ) - 1) ∧ (k + ((M / N : ℤ) - 1)).toNat < 2 * (M / N) - 1 then
          γ ⟨(k + ((M / N : ℤ) - 1)).toNat, h.2⟩
        else 0 := by
  unfold toeplitzFromLagVec; rfl

theorem toeplitzFromLagVec_apply {M N : ℕ} (hK : 0 < M / N)
    (γ : Fin (2 * (M / N) - 1) → ℂ) (m₁ m₂ : Fin (M / N)) :
    toeplitzFromLagVec M N γ m₁ m₂ =
      γ ⟨(M / N - 1 - m₂.1) + m₁.1, by omega⟩ := by
  unfold toeplitzFromLagVec
  rw [Matrix.toeplitz_apply]
  have h1 : 0 ≤ ((m₁ : ℤ) - (m₂ : ℤ)) + ((M / N : ℤ) - 1) := by omega
  have h2 : (((m₁ : ℤ) - (m₂ : ℤ)) + ((M / N : ℤ) - 1)).toNat = (M / N - 1 - m₂.1) + m₁.1 := by
    omega
  have h3 : (((m₁ : ℤ) - (m₂ : ℤ)) + ((M / N : ℤ) - 1)).toNat < 2 * (M / N) - 1 := by omega
  have hcond : 0 ≤ ((m₁ : ℤ) - (m₂ : ℤ)) + ((M / N : ℤ) - 1) ∧
      (((m₁ : ℤ) - (m₂ : ℤ)) + ((M / N : ℤ) - 1)).toNat < 2 * (M / N) - 1 := ⟨h1, h3⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  simp only [h2]

/-- Every matrix constructed by `toeplitzFromLagVec` is Toeplitz. -/
theorem isToeplitz_toeplitzFromLagVec (M N : ℕ) (γ : Fin (2 * (M / N) - 1) → ℂ) :
    (toeplitzFromLagVec M N γ).IsToeplitz := by
  unfold toeplitzFromLagVec
  exact Matrix.isToeplitz_toeplitz _ _

/-- Extract the $(2M/N - 1)$-entry lag vector $\boldsymbol{\gamma}$ from an $(M/N) \times (M/N)$
Toeplitz matrix $\mathbf{R}$. -/
def lagVecOfToeplitz (M N : ℕ) (R : Matrix (Fin (M / N)) (Fin (M / N)) ℂ) :
    Fin (2 * (M / N) - 1) → ℂ :=
  fun d ↦
    if h : d.1 ≤ M / N - 1 then
      R ⟨0, by omega⟩ ⟨M / N - 1 - d.1, by omega⟩
    else
      R ⟨d.1 - (M / N - 1), by omega⟩ ⟨0, by omega⟩

theorem lagVecOfToeplitz_def (M N : ℕ) (R : Matrix (Fin (M / N)) (Fin (M / N)) ℂ) :
    lagVecOfToeplitz M N R =
      fun d ↦
        if h : d.1 ≤ M / N - 1 then
          R ⟨0, by omega⟩ ⟨M / N - 1 - d.1, by omega⟩
        else
          R ⟨d.1 - (M / N - 1), by omega⟩ ⟨0, by omega⟩ := by
  unfold lagVecOfToeplitz; rfl

/-- Left inverse identity: reconstructing a Toeplitz matrix from `lagVecOfToeplitz M N R`
recovers $\mathbf{R}$ identically whenever $\mathbf{R}$ is Toeplitz and $0 < M/N$. -/
theorem toeplitzFromLagVec_lagVecOfToeplitz {M N : ℕ} (hK : 0 < M / N)
    {R : Matrix (Fin (M / N)) (Fin (M / N)) ℂ} (hR : R.IsToeplitz) :
    toeplitzFromLagVec M N (lagVecOfToeplitz M N R) = R := by
  ext m₁ m₂
  rw [toeplitzFromLagVec_apply hK]
  unfold lagVecOfToeplitz
  dsimp only
  split_ifs with h
  · apply hR
    dsimp only
    omega
  · apply hR
    dsimp only
    omega

/-- Right inverse identity: extracting the lag vector of `toeplitzFromLagVec M N γ` recovers
$\boldsymbol{\gamma}$ identically whenever $0 < M/N$. -/
theorem lagVecOfToeplitz_toeplitzFromLagVec {M N : ℕ} (hK : 0 < M / N)
    (γ : Fin (2 * (M / N) - 1) → ℂ) :
    lagVecOfToeplitz M N (toeplitzFromLagVec M N γ) = γ := by
  ext d
  unfold lagVecOfToeplitz
  split_ifs with h
  · rw [toeplitzFromLagVec_apply hK]
    congr 1; ext; dsimp only; omega
  · rw [toeplitzFromLagVec_apply hK]
    congr 1; ext; dsimp only; omega

/-- Toeplitz duplication matrix $\mathbf{E} \in \mathbb{C}^{(M/N)^2 \times (2M/N - 1)}$ mapping
the non-repeated lag vector $\boldsymbol{\gamma}_{n_1, n_2}$ to
$\mathrm{vec}(\mathbf{R}_{n_1, n_2})$. -/
def toeplitzExpansionMatrix (M N : ℕ) :
    Matrix (Fin (M / N) × Fin (M / N)) (Fin (2 * (M / N) - 1)) ℂ :=
  Matrix.of fun ji d ↦ if (M / N - 1 - ji.1.1) + ji.2.1 = d.1 then 1 else 0

theorem toeplitzExpansionMatrix_def (M N : ℕ) :
    toeplitzExpansionMatrix M N =
      Matrix.of fun ji d ↦ if (M / N - 1 - ji.1.1) + ji.2.1 = d.1 then 1 else 0 := by
  unfold toeplitzExpansionMatrix; rfl

@[simp]
theorem toeplitzExpansionMatrix_apply (M N : ℕ) (j i : Fin (M / N))
    (d : Fin (2 * (M / N) - 1)) :
    toeplitzExpansionMatrix M N (j, i) d =
      if (M / N - 1 - j.1) + i.1 = d.1 then 1 else 0 := by
  unfold toeplitzExpansionMatrix; rfl

/-- Exact compression identity: $\mathrm{vec}(\mathbf{R}_{n_1, n_2}) =
\mathbf{E} \boldsymbol{\gamma}_{n_1, n_2}$ for any Toeplitz sub-SCM generated by
$\boldsymbol{\gamma}_{n_1, n_2}$. -/
theorem vec_toeplitzFromLagVec_eq_mulVec {M N : ℕ} (hK : 0 < M / N)
    (γ : Fin (2 * (M / N) - 1) → ℂ) :
    Matrix.vec (toeplitzFromLagVec M N γ) = toeplitzExpansionMatrix M N *ᵥ γ := by
  ext ⟨j, i⟩
  rw [Matrix.vec_eq_uncurry, Function.uncurry_apply_pair, toeplitzFromLagVec_apply hK]
  simp only [Matrix.mulVec, dotProduct, toeplitzExpansionMatrix_apply, ite_mul, one_mul, zero_mul]
  let d₀ : Fin (2 * (M / N) - 1) := ⟨(M / N - 1 - j.1) + i.1, by omega⟩
  have huniq : ∀ x : Fin (2 * (M / N) - 1), ((M / N - 1 - j.1) + i.1 = x.1) ↔ x = d₀ := by
    intro x
    constructor
    · intro h; ext; exact h.symm
    · rintro rfl; rfl
  simp_rw [huniq]
  simp [d₀]

/-- Compressed beam-sweeping steering vector
$\mathbf{b}_{n_1, n_2}^{(q)} = \mathbf{E}^{\mathrm{T}} \mathbf{a}_{n_1, n_2}^{(q)} \in
\mathbb{C}^{2M/N - 1}$. -/
noncomputable def compressedSteering (M N : ℕ) (n₁ n₂ : Fin N) (θq : ℝ) :
    Fin (2 * (M / N) - 1) → ℂ :=
  (toeplitzExpansionMatrix M N)ᵀ *ᵥ kroneckerSteering M N n₁ n₂ θq

theorem compressedSteering_def (M N : ℕ) (n₁ n₂ : Fin N) (θq : ℝ) :
    compressedSteering M N n₁ n₂ θq =
      (toeplitzExpansionMatrix M N)ᵀ *ᵥ kroneckerSteering M N n₁ n₂ θq := by
  unfold compressedSteering; rfl

/-- Low-complexity $Q \times (2M/N - 1)$ compressed sensing matrix $\mathbf{B}_{n_1, n_2}$
whose $q$-th row is $(\mathbf{b}_{n_1, n_2}^{(q)})^{\mathrm{T}}$. -/
noncomputable def compressedSensingMatrix {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (θ : Fin Q → ℝ) :
    Matrix (Fin Q) (Fin (2 * (M / N) - 1)) ℂ :=
  Matrix.of fun q m₀ ↦ compressedSteering M N n₁ n₂ (θ q) m₀

theorem compressedSensingMatrix_def {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (θ : Fin Q → ℝ) :
    compressedSensingMatrix M N n₁ n₂ θ =
      Matrix.of fun q m₀ ↦ compressedSteering M N n₁ n₂ (θ q) m₀ := by
  unfold compressedSensingMatrix; rfl

@[simp]
theorem compressedSensingMatrix_apply {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (θ : Fin Q → ℝ)
    (q : Fin Q) (m₀ : Fin (2 * (M / N) - 1)) :
    compressedSensingMatrix M N n₁ n₂ θ q m₀ = compressedSteering M N n₁ n₂ (θ q) m₀ := by
  unfold compressedSensingMatrix; rfl

/-- Equivalence of the full and compressed beam-sweeping linear equations:
$\mathbf{B}_{n_1, n_2} \boldsymbol{\gamma}_{n_1, n_2} =
\mathbf{A}_{n_1, n_2} \mathrm{vec}(\mathbf{R}_{n_1, n_2})$. -/
theorem compressedSensingMatrix_mulVec {Q M N : ℕ} (hK : 0 < M / N) (n₁ n₂ : Fin N)
    (θ : Fin Q → ℝ) (γ : Fin (2 * (M / N) - 1) → ℂ) :
    compressedSensingMatrix M N n₁ n₂ θ *ᵥ γ =
      beamSweepingMatrix M N n₁ n₂ θ *ᵥ Matrix.vec (toeplitzFromLagVec M N γ) := by
  rw [vec_toeplitzFromLagVec_eq_mulVec hK]
  ext q
  simp only [Matrix.mulVec, dotProduct, compressedSensingMatrix_apply, compressedSteering_def,
    Matrix.transpose_apply, beamSweepingMatrix_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ji _ ↦ ?_
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Lower summation index $U^-(m_0) = \max\{0, m_0 - (M/N - 1)\}$ for the discrete linear
convolution representation of $b_{n_1, n_2}^{(q)}[m_0]$. -/
def lowerWindowBound (M N : ℕ) (m₀ : Fin (2 * (M / N) - 1)) : ℕ :=
  max 0 (m₀.1 + 1 - M / N)

theorem lowerWindowBound_def (M N : ℕ) (m₀ : Fin (2 * (M / N) - 1)) :
    lowerWindowBound M N m₀ = max 0 (m₀.1 + 1 - M / N) := by
  unfold lowerWindowBound; rfl

/-- Integer form of the lower window bound $U^-(m_0) = \max\{0, m_0 - (M/N - 1)\}$ matching
Equation (37) (`manuscript_double.tex:330`). -/
theorem lowerWindowBound_cast_int {M N : ℕ} (hK : 0 < M / N) (m₀ : Fin (2 * (M / N) - 1)) :
    (lowerWindowBound M N m₀ : ℤ) = max 0 ((m₀.1 : ℤ) - ((M / N : ℤ) - 1)) := by
  rw [lowerWindowBound_def]
  omega

/-- Upper summation index $U^+(m_0) = \min\{m_0, M/N - 1\}$ for the discrete linear
convolution representation of $b_{n_1, n_2}^{(q)}[m_0]$. -/
def upperWindowBound (M N : ℕ) (m₀ : Fin (2 * (M / N) - 1)) : ℕ :=
  min m₀.1 (M / N - 1)

theorem upperWindowBound_def (M N : ℕ) (m₀ : Fin (2 * (M / N) - 1)) :
    upperWindowBound M N m₀ = min m₀.1 (M / N - 1) := by
  unfold upperWindowBound; rfl

/-- Zero-padded infinite steering sequence $\widetilde{a}_{m, n}(\theta^{(q)})$ equal to
$a_{m, n}(\theta^{(q)})$ for $0 \le m < M/N$ and $0$ otherwise (Equation (34)). -/
noncomputable def paddedSubarraySteering (M N : ℕ) (n : Fin N) (θq : ℝ) (m : ℤ) : ℂ :=
  if h : 0 ≤ m ∧ m < (M / N : ℤ) then
    subarraySteering M N n θq ⟨m.toNat, by omega⟩
  else 0

theorem paddedSubarraySteering_def (M N : ℕ) (n : Fin N) (θq : ℝ) (m : ℤ) :
    paddedSubarraySteering M N n θq m =
      if h : 0 ≤ m ∧ m < (M / N : ℤ) then
        subarraySteering M N n θq ⟨m.toNat, by omega⟩
      else 0 := by
  unfold paddedSubarraySteering; rfl

@[simp]
theorem paddedSubarraySteering_of_fin (M N : ℕ) (n : Fin N) (θq : ℝ) (m : Fin (M / N)) :
    paddedSubarraySteering M N n θq (m.1 : ℤ) = subarraySteering M N n θq m := by
  rw [paddedSubarraySteering_def]
  have h : 0 ≤ (m.1 : ℤ) ∧ (m.1 : ℤ) < (M / N : ℤ) := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr m.2⟩
  simp only [h, and_self, ↓reduceDIte]
  congr 1

theorem paddedSubarraySteering_eq_zero_of_not_mem (M N : ℕ) (n : Fin N) (θq : ℝ) {m : ℤ}
    (hm : ¬ (0 ≤ m ∧ m < (M / N : ℤ))) :
    paddedSubarraySteering M N n θq m = 0 := by
  rw [paddedSubarraySteering_def]
  simp only [hm, ↓reduceDIte]

/-- Antenna index $i \in \mathrm{Fin}\,(M/N)$ within the discrete convolution window
$[U^-(m_0), U^+(m_0)]$. -/
def elemIdx {M N : ℕ} (m₀ : Fin (2 * (M / N) - 1)) (i : ℕ)
    (hi : lowerWindowBound M N m₀ ≤ i ∧ i ≤ upperWindowBound M N m₀) : Fin (M / N) :=
  ⟨i, by simp only [upperWindowBound_def] at hi; omega⟩

@[simp]
theorem elemIdx_val {M N : ℕ} (m₀ : Fin (2 * (M / N) - 1)) (i : ℕ)
    (hi : lowerWindowBound M N m₀ ≤ i ∧ i ≤ upperWindowBound M N m₀) :
    (elemIdx m₀ i hi).1 = i := by
  unfold elemIdx; rfl

/-- Shifted convolution partner index $(M/N - 1) + i - m_0 \in \mathrm{Fin}\,(M/N)$ within the
discrete convolution window $[U^-(m_0), U^+(m_0)]$. -/
def convIdx {M N : ℕ} (hK : 0 < M / N) (m₀ : Fin (2 * (M / N) - 1)) (i : ℕ)
    (hi : lowerWindowBound M N m₀ ≤ i ∧ i ≤ upperWindowBound M N m₀) : Fin (M / N) :=
  ⟨(M / N - 1) + i - m₀.1, by
    simp only [lowerWindowBound_def, upperWindowBound_def] at hi; omega⟩

@[simp]
theorem convIdx_val {M N : ℕ} (hK : 0 < M / N) (m₀ : Fin (2 * (M / N) - 1)) (i : ℕ)
    (hi : lowerWindowBound M N m₀ ≤ i ∧ i ≤ upperWindowBound M N m₀) :
    (convIdx hK m₀ i hi).1 = (M / N - 1) + i - m₀.1 := by
  unfold convIdx; rfl

private lemma sum_toeplitzExpansion_row {M N : ℕ} (hK : 0 < M / N)
    (m₀ : Fin (2 * (M / N) - 1)) (i : Fin (M / N)) (f : Fin (M / N) → ℂ) :
    (∑ j : Fin (M / N), toeplitzExpansionMatrix M N (j, i) m₀ * f j) =
      if hi : lowerWindowBound M N m₀ ≤ i.1 ∧ i.1 ≤ upperWindowBound M N m₀ then
        f (convIdx hK m₀ i.1 hi)
      else 0 := by
  simp only [toeplitzExpansionMatrix_apply, ite_mul, one_mul, zero_mul]
  by_cases hi : lowerWindowBound M N m₀ ≤ i.1 ∧ i.1 ≤ upperWindowBound M N m₀
  · simp only [hi, and_self, ↓reduceDIte]
    have huniq :
        ∀ j : Fin (M / N), ((M / N - 1 - j.1) + i.1 = m₀.1) ↔ j = convIdx hK m₀ i.1 hi := by
      intro j
      simp only [lowerWindowBound_def, upperWindowBound_def] at hi
      constructor
      · intro heq; ext; simp only [convIdx_val]; omega
      · rintro rfl; simp only [convIdx_val]; omega
    simp_rw [huniq]
    simp
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : ¬ ((M / N - 1 - j.1) + i.1 = m₀.1) := by
      simp only [lowerWindowBound_def, upperWindowBound_def] at hi
      omega
    simp [hne]

/-- Zero-padded linear convolution formula for the compressed steering entry (Equation (35)):
$b_{n_1, n_2}^{(q)}[m_0] = \sum_{m = 0}^{M/N - 1}
\widetilde{a}_{M/N - 1 - m_0 + m, n_2}(\theta^{(q)}) \,
\widetilde{a}_{m, n_1}^*(\theta^{(q)})$. -/
theorem compressedSteering_apply_eq_padded_sum {M N : ℕ} (hK : 0 < M / N) (n₁ n₂ : Fin N)
    (θq : ℝ) (m₀ : Fin (2 * (M / N) - 1)) :
    compressedSteering M N n₁ n₂ θq m₀ =
      ∑ m : Fin (M / N),
        paddedSubarraySteering M N n₂ θq (((M / N : ℤ) - 1) - (m₀.1 : ℤ) + (m.1 : ℤ)) *
          star (paddedSubarraySteering M N n₁ θq (m.1 : ℤ)) := by
  unfold compressedSteering
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [kroneckerSteering_apply, sum_toeplitzExpansion_row hK m₀]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [paddedSubarraySteering_of_fin]
  by_cases hi : lowerWindowBound M N m₀ ≤ m.1 ∧ m.1 ≤ upperWindowBound M N m₀
  · simp only [hi, and_self, ↓reduceDIte]
    have hmem : 0 ≤ (((M / N : ℤ) - 1) - (m₀.1 : ℤ) + (m.1 : ℤ)) ∧
        (((M / N : ℤ) - 1) - (m₀.1 : ℤ) + (m.1 : ℤ)) < (M / N : ℤ) := by
      simp only [lowerWindowBound_def, upperWindowBound_def] at hi
      omega
    rw [paddedSubarraySteering_def]
    simp only [hmem, and_self, ↓reduceDIte]
    congr 2
    ext
    simp only [convIdx_val]
    simp only [lowerWindowBound_def, upperWindowBound_def] at hi
    omega
  · simp only [hi, ↓reduceDIte]
    have hnot : ¬ (0 ≤ (((M / N : ℤ) - 1) - (m₀.1 : ℤ) + (m.1 : ℤ)) ∧
        (((M / N : ℤ) - 1) - (m₀.1 : ℤ) + (m.1 : ℤ)) < (M / N : ℤ)) := by
      simp only [lowerWindowBound_def, upperWindowBound_def] at hi
      omega
    rw [paddedSubarraySteering_eq_zero_of_not_mem _ _ _ _ hnot, zero_mul]

/-- Discrete linear-convolution representation of the compressed steering entry
$b_{n_1, n_2}^{(q)}[m_0] = \sum_{i = U^-(m_0)}^{U^+(m_0)}
a_{M/N - 1 - m_0 + i, n_2}(\theta^{(q)}) \, a_{i, n_1}^*(\theta^{(q)})$. -/
theorem compressedSteering_apply_eq_sum {M N : ℕ} (hK : 0 < M / N) (n₁ n₂ : Fin N) (θq : ℝ)
    (m₀ : Fin (2 * (M / N) - 1)) :
    compressedSteering M N n₁ n₂ θq m₀ =
      ∑ i ∈ (Finset.Icc (lowerWindowBound M N m₀) (upperWindowBound M N m₀)).attach,
        subarraySteering M N n₂ θq (convIdx hK m₀ i.1 (Finset.mem_Icc.mp i.2)) *
          star (subarraySteering M N n₁ θq (elemIdx m₀ i.1 (Finset.mem_Icc.mp i.2))) := by
  unfold compressedSteering
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [kroneckerSteering_apply, sum_toeplitzExpansion_row hK m₀]
  have hsub :
      (∑ x : Fin (M / N),
          if hi : lowerWindowBound M N m₀ ≤ x.1 ∧ x.1 ≤ upperWindowBound M N m₀ then
            subarraySteering M N n₂ θq (convIdx hK m₀ x.1 hi) *
              star (subarraySteering M N n₁ θq x)
          else 0) =
        ∑ x ∈ Finset.univ.filter
            (fun i : Fin (M / N) ↦ lowerWindowBound M N m₀ ≤ i.1 ∧ i.1 ≤ upperWindowBound M N m₀),
          if hi : lowerWindowBound M N m₀ ≤ x.1 ∧ x.1 ≤ upperWindowBound M N m₀ then
            subarraySteering M N n₂ θq (convIdx hK m₀ x.1 hi) *
              star (subarraySteering M N n₁ θq x)
          else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [hx, ↓reduceDIte]
  rw [hsub]
  symm
  refine Finset.sum_bij
    (fun (i : {x // x ∈ Finset.Icc (lowerWindowBound M N m₀) (upperWindowBound M N m₀)}) _ ↦
      elemIdx m₀ i.1 (Finset.mem_Icc.mp i.2))
    ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, elemIdx_val]
    exact Finset.mem_Icc.mp i.2
  · intro i₁ _ i₂ _ h
    ext
    exact congrArg Fin.val h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1, Finset.mem_Icc.mpr hi⟩, Finset.mem_univ _, ?_⟩
    ext; simp [elemIdx_val]
  · intro i _
    have hi : lowerWindowBound M N m₀ ≤ i.1 ∧ i.1 ≤ upperWindowBound M N m₀ :=
      Finset.mem_Icc.mp i.2
    simp only [elemIdx_val, hi, and_self, ↓reduceDIte]

/-- Necessity of the sample-count lower bound $Q \ge 2M/N - 1$: whenever $Q < 2M/N - 1$, the
Gram matrix $\mathbf{B}_{n_1, n_2}^{\mathrm{H}} \mathbf{B}_{n_1, n_2}$ is singular for every
choice of predetermined DOAs $\theta$. -/
theorem gramMatrix_det_eq_zero_of_lt {Q M N : ℕ} (hQ : Q < 2 * (M / N) - 1)
    (n₁ n₂ : Fin N) (θ : Fin Q → ℝ) :
    ((compressedSensingMatrix M N n₁ n₂ θ)ᴴ *
      compressedSensingMatrix M N n₁ n₂ θ).det = 0 := by
  let B := compressedSensingMatrix M N n₁ n₂ θ
  have hlt : Module.finrank ℂ (Fin Q → ℂ) < Module.finrank ℂ (Fin (2 * (M / N) - 1) → ℂ) := by
    simpa [Module.finrank_fin_fun] using hQ
  have hker : LinearMap.ker B.mulVecLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker with ⟨v, hvker, hvne⟩
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, hvne, ?_⟩
  rw [← Matrix.mulVec_mulVec]
  have hBv : B *ᵥ v = 0 := by simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hvker
  rw [hBv, Matrix.mulVec_zero]

end Papers.arxiv_2106_10709

end
