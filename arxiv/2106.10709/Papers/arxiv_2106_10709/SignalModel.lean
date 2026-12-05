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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Analysis.Toeplitz.Basic

/-!
# Hybrid Massive MIMO Signal Model and Kronecker Beam-Sweeping Equations

This module formalizes Section II and Section III of Yinsheng Liu, Yiwei Yan, Li You, Wenji
Wang, and Hongtao Duan, *Spatial Covariance Matrix Reconstruction for DOA Estimation in Hybrid
Massive MIMO Systems with Multiple Radio Frequency Chains* (`arXiv:2106.10709v1`).

## Main declarations

- `Papers.arxiv_2106_10709.subarraySteering`: subarray steering vector $\mathbf{a}_n(\theta)$
  for a half-wavelength uniform linear array (`d = \lambda/2`) partitioned across $N$ RF chains.
- `Papers.arxiv_2106_10709.arraySteering`: full array steering vector $\mathbf{a}(\theta)$.
- `Papers.arxiv_2106_10709.subarraySignal`, `Papers.arxiv_2106_10709.overallSignal`,
  `Papers.arxiv_2106_10709.overallSignal_block`: received subarray and full-array signal
  models $\mathbf{y}_n(t)$ and $\mathbf{y}(t)$.
- `Papers.arxiv_2106_10709.subSCM`, `Papers.arxiv_2106_10709.overallSCM`,
  `Papers.arxiv_2106_10709.integral_subarraySignal_mul_conj`,
  `Papers.arxiv_2106_10709.integral_overallSignal_mul_conj`: theoretical $(n_1, n_2)$-th
  sub-SCM $\mathbf{R}_{n_1, n_2}$ and overall spatial covariance matrix $\mathbf{R}$, derived
  as exact second moments of the received signals under uncorrelated zero-mean sources and
  spatially white noise.
- `Papers.arxiv_2106_10709.overallSCM_block`: block partition identity expressing $\mathbf{R}$
  in terms of its sub-SCMs $\mathbf{R}_{n_1, n_2}$.
- `Papers.arxiv_2106_10709.isToeplitz_subSCM`: Toeplitz invariance of every sub-SCM
  $\mathbf{R}_{n_1, n_2}$ under uncorrelated far-field sources and spatially white noise.
- `Papers.arxiv_2106_10709.isHermitian_overallSCM`,
  `Papers.arxiv_2106_10709.noiseSubspace_orth_steering`: Hermitian symmetry of $\mathbf{R}$ and
  orthogonality of the $N_0$-eigenspace (noise subspace) to every true source steering vector
  $\mathbf{a}(\theta_l)$ underlying the MUSIC pseudospectrum.
- `Papers.arxiv_2106_10709.sampleCorrelation_eq_quadratic`: exact quadratic-form representation
  of the sample beamformer output correlation $P_{n_1, n_2}^{(q)}$.
- `Papers.arxiv_2106_10709.quadratic_eq_kronecker_dot` and
  `Papers.arxiv_2106_10709.beamSweepingMatrix_mulVec`: Kronecker-product vectorization of the
  beam-sweeping measurement equations $\mathbf{A}_{n_1, n_2} \mathbf{r}_{n_1, n_2} =
  \mathbf{p}_{n_1, n_2}$ using `Matrix.vec`.
- `Papers.arxiv_2106_10709.unvec`, `Papers.arxiv_2106_10709.isUnit_diagLoadedGram`, and
  `Papers.arxiv_2106_10709.basicBeamSweepingEstimate`: invertibility of the diagonally loaded
  normal matrix $\mathbf{A}_{n_1, n_2}^{\mathrm{H}} \mathbf{A}_{n_1, n_2} + \sigma^2 \mathbf{I}$
  for $\sigma^2 > 0$ and the basic beam-sweeping sub-SCM estimator.

## Source correspondence

- `subarraySignal`, `overallSignal`, `overallSignal_block`: Equations (1), (3)–(6)
  (`manuscript_double.tex:62-76`).
- `subarraySteering`: Equation (2) (`manuscript_double.tex:66`) with $d = \lambda / 2$.
- `arraySteering`, `arraySteering_block`: Equation (4) (`manuscript_double.tex:71`).
- `subSCM`, `overallSCM`, `overallSCM_block`, `integral_subarraySignal_mul_conj`,
  `integral_overallSignal_mul_conj`: Equations (7)–(9) (`manuscript_double.tex:80-92`).
- `isHermitian_overallSCM`, `noiseSubspace_orth_steering`: Section II-B MUSIC eigendecomposition
  and Equation (11) (`manuscript_double.tex:107-114`).
- `isToeplitz_subSCM`: Toeplitz structure used in Section IV-A (`manuscript_double.tex:211`).
- `beamformerSample`, `sampleCorrelation`, `sampleCorrelation_eq_quadratic`: Equations (12)–(14)
  (`manuscript_double.tex:126-135`).
- `kroneckerSteering`, `quadratic_eq_kronecker_dot`, `beamSweepingMatrix_mulVec`:
  Equations (15)–(20) (`manuscript_double.tex:139-163`).
- `unvec`, `isUnit_diagLoadedGram`, `basicBeamSweepingEstimate`: Equation (21) and following
  unvectorization (`manuscript_double.tex:184-191`).
-/

public section

namespace Papers.arxiv_2106_10709

open Complex Real Matrix
open scoped Kronecker

/-- Subarray steering vector $\mathbf{a}_n(\theta) \in \mathbb{C}^{M/N}$ for the $n$-th RF chain
in a half-wavelength ($d = \lambda/2$) uniform linear array with $M$ antennas and $N$ RF chains,
with $m$-th entry $\exp(j \pi \sin\theta \cdot (n \cdot (M/N) + m))$. -/
noncomputable def subarraySteering (M N : ℕ) (n : Fin N) (θ : ℝ) : Fin (M / N) → ℂ :=
  fun m ↦ Complex.exp (Complex.I * ↑Real.pi * ↑(Real.sin θ) * ↑(n.1 * (M / N) + m.1))

theorem subarraySteering_def (M N : ℕ) (n : Fin N) (θ : ℝ) :
    subarraySteering M N n θ =
      fun m ↦ Complex.exp (Complex.I * ↑Real.pi * ↑(Real.sin θ) * ↑(n.1 * (M / N) + m.1)) := by
  unfold subarraySteering; rfl

@[simp]
theorem subarraySteering_apply (M N : ℕ) (n : Fin N) (θ : ℝ) (m : Fin (M / N)) :
    subarraySteering M N n θ m =
      Complex.exp (Complex.I * ↑Real.pi * ↑(Real.sin θ) * ↑(n.1 * (M / N) + m.1)) := by
  unfold subarraySteering; rfl

/-- Full array steering vector $\mathbf{a}(\theta) \in \mathbb{C}^M$ of a half-wavelength
($d = \lambda/2$) uniform linear array with $M$ antennas. -/
noncomputable def arraySteering (M : ℕ) (θ : ℝ) : Fin M → ℂ :=
  fun i ↦ Complex.exp (Complex.I * ↑Real.pi * ↑(Real.sin θ) * ↑i.1)

theorem arraySteering_def (M : ℕ) (θ : ℝ) :
    arraySteering M θ = fun i ↦ Complex.exp (Complex.I * ↑Real.pi * ↑(Real.sin θ) * ↑i.1) := by
  unfold arraySteering; rfl

@[simp]
theorem arraySteering_apply (M : ℕ) (θ : ℝ) (i : Fin M) :
    arraySteering M θ i = Complex.exp (Complex.I * ↑Real.pi * ↑(Real.sin θ) * ↑i.1) := by
  unfold arraySteering; rfl

/-- Global antenna index $n \cdot (M/N) + m \in \mathrm{Fin}\,M$ corresponding to local antenna
$m \in \mathrm{Fin}\,(M/N)$ of the $n$-th RF chain when $N \mid M$. -/
def blockIdx {M N : ℕ} (hdiv : N ∣ M) (n : Fin N) (m : Fin (M / N)) : Fin M :=
  ⟨n.1 * (M / N) + m.1, by
    have h1 : n.1 * (M / N) + m.1 < (n.1 + 1) * (M / N) := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left m.2 _
    calc
      n.1 * (M / N) + m.1 < (n.1 + 1) * (M / N) := h1
      _ ≤ N * (M / N) := Nat.mul_le_mul_right _ n.2
      _ = M := Nat.mul_div_cancel' hdiv⟩

@[simp]
theorem blockIdx_val {M N : ℕ} (hdiv : N ∣ M) (n : Fin N) (m : Fin (M / N)) :
    (blockIdx hdiv n m).1 = n.1 * (M / N) + m.1 := by
  unfold blockIdx; rfl

/-- Compatibility between the full array steering vector $\mathbf{a}(\theta)$ and the
$n$-th subarray steering vector $\mathbf{a}_n(\theta)$ at global antenna index
$n \cdot (M/N) + m$. -/
theorem arraySteering_block {M N : ℕ} (hdiv : N ∣ M) (n : Fin N) (m : Fin (M / N)) (θ : ℝ) :
    arraySteering M θ (blockIdx hdiv n m) = subarraySteering M N n θ m := by
  simp [blockIdx]

/-- Received signal vector $\mathbf{y}_n = \sum_{l=0}^{L-1} \mathbf{a}_n(\theta_l) x_l +
\mathbf{z}_n$ at the $n$-th RF chain (Equation (1)). -/
noncomputable def subarraySignal {L : ℕ} (M N : ℕ) (n : Fin N) (θ : Fin L → ℝ)
    (x : Fin L → ℂ) (z : Fin (M / N) → ℂ) : Fin (M / N) → ℂ :=
  fun m ↦ (∑ l : Fin L, subarraySteering M N n (θ l) m * x l) + z m

theorem subarraySignal_def {L : ℕ} (M N : ℕ) (n : Fin N) (θ : Fin L → ℝ)
    (x : Fin L → ℂ) (z : Fin (M / N) → ℂ) :
    subarraySignal M N n θ x z =
      fun m ↦ (∑ l : Fin L, subarraySteering M N n (θ l) m * x l) + z m := by
  unfold subarraySignal; rfl

@[simp]
theorem subarraySignal_apply {L : ℕ} (M N : ℕ) (n : Fin N) (θ : Fin L → ℝ)
    (x : Fin L → ℂ) (z : Fin (M / N) → ℂ) (m : Fin (M / N)) :
    subarraySignal M N n θ x z m =
      (∑ l : Fin L, subarraySteering M N n (θ l) m * x l) + z m := by
  unfold subarraySignal; rfl

/-- Overall received signal vector $\mathbf{y} = \sum_{l=0}^{L-1} \mathbf{a}(\theta_l) x_l +
\mathbf{z}$ across all $M$ antennas (Equation (6)). -/
noncomputable def overallSignal {L : ℕ} (M : ℕ) (θ : Fin L → ℝ)
    (x : Fin L → ℂ) (z : Fin M → ℂ) : Fin M → ℂ :=
  fun i ↦ (∑ l : Fin L, arraySteering M (θ l) i * x l) + z i

theorem overallSignal_def {L : ℕ} (M : ℕ) (θ : Fin L → ℝ) (x : Fin L → ℂ) (z : Fin M → ℂ) :
    overallSignal M θ x z =
      fun i ↦ (∑ l : Fin L, arraySteering M (θ l) i * x l) + z i := by
  unfold overallSignal; rfl

@[simp]
theorem overallSignal_apply {L : ℕ} (M : ℕ) (θ : Fin L → ℝ) (x : Fin L → ℂ) (z : Fin M → ℂ)
    (i : Fin M) :
    overallSignal M θ x z i = (∑ l : Fin L, arraySteering M (θ l) i * x l) + z i := by
  unfold overallSignal; rfl

/-- Block-stacking compatibility of the overall received signal $\mathbf{y}$ with the subarray
received signals $\mathbf{y}_n$ (Equations (3)–(6)). -/
theorem overallSignal_block {L M N : ℕ} (hdiv : N ∣ M) (θ : Fin L → ℝ)
    (x : Fin L → ℂ) (z : Fin M → ℂ) (n : Fin N) (m : Fin (M / N)) :
    overallSignal M θ x z (blockIdx hdiv n m) =
      subarraySignal M N n θ x (fun m' ↦ z (blockIdx hdiv n m')) m := by
  simp

/-- Theoretical $(n_1, n_2)$-th sub-spatial covariance matrix
$\mathbf{R}_{n_1, n_2} = \sum_{l=0}^{L-1} \sigma_l^2 \mathbf{a}_{n_1}(\theta_l)
\mathbf{a}_{n_2}^{\mathrm{H}}(\theta_l) + \delta_{n_1, n_2} N_0 \mathbf{I}_{M/N}$. -/
noncomputable def subSCM {L : ℕ} (M N : ℕ) (θ : Fin L → ℝ) (σSq : Fin L → ℝ) (N₀ : ℝ)
    (n₁ n₂ : Fin N) : Matrix (Fin (M / N)) (Fin (M / N)) ℂ :=
  Matrix.of fun m₁ m₂ ↦
    (∑ l : Fin L, (σSq l : ℂ) * subarraySteering M N n₁ (θ l) m₁ *
      star (subarraySteering M N n₂ (θ l) m₂)) +
      if n₁ = n₂ ∧ m₁ = m₂ then (N₀ : ℂ) else 0

theorem subSCM_def {L : ℕ} (M N : ℕ) (θ : Fin L → ℝ) (σSq : Fin L → ℝ) (N₀ : ℝ)
    (n₁ n₂ : Fin N) :
    subSCM M N θ σSq N₀ n₁ n₂ =
      Matrix.of fun m₁ m₂ ↦
        (∑ l : Fin L, (σSq l : ℂ) * subarraySteering M N n₁ (θ l) m₁ *
          star (subarraySteering M N n₂ (θ l) m₂)) +
          if n₁ = n₂ ∧ m₁ = m₂ then (N₀ : ℂ) else 0 := by
  unfold subSCM; rfl

@[simp]
theorem subSCM_apply {L : ℕ} (M N : ℕ) (θ : Fin L → ℝ) (σSq : Fin L → ℝ) (N₀ : ℝ)
    (n₁ n₂ : Fin N) (m₁ m₂ : Fin (M / N)) :
    subSCM M N θ σSq N₀ n₁ n₂ m₁ m₂ =
      (∑ l : Fin L, (σSq l : ℂ) * subarraySteering M N n₁ (θ l) m₁ *
        star (subarraySteering M N n₂ (θ l) m₂)) +
        if n₁ = n₂ ∧ m₁ = m₂ then (N₀ : ℂ) else 0 := by
  unfold subSCM; rfl

/-- Overall theoretical spatial covariance matrix
$\mathbf{R} = \sum_{l=0}^{L-1} \sigma_l^2 \mathbf{a}(\theta_l) \mathbf{a}^{\mathrm{H}}(\theta_l)
+ N_0 \mathbf{I}_M$. -/
noncomputable def overallSCM {L : ℕ} (M : ℕ) (θ : Fin L → ℝ) (σSq : Fin L → ℝ) (N₀ : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦
    (∑ l : Fin L, (σSq l : ℂ) * arraySteering M (θ l) i *
      star (arraySteering M (θ l) j)) +
      if i = j then (N₀ : ℂ) else 0

theorem overallSCM_def {L : ℕ} (M : ℕ) (θ : Fin L → ℝ) (σSq : Fin L → ℝ) (N₀ : ℝ) :
    overallSCM M θ σSq N₀ =
      Matrix.of fun i j ↦
        (∑ l : Fin L, (σSq l : ℂ) * arraySteering M (θ l) i *
          star (arraySteering M (θ l) j)) +
          if i = j then (N₀ : ℂ) else 0 := by
  unfold overallSCM; rfl

@[simp]
theorem overallSCM_apply {L : ℕ} (M : ℕ) (θ : Fin L → ℝ) (σSq : Fin L → ℝ) (N₀ : ℝ)
    (i j : Fin M) :
    overallSCM M θ σSq N₀ i j =
      (∑ l : Fin L, (σSq l : ℂ) * arraySteering M (θ l) i *
        star (arraySteering M (θ l) j)) +
        if i = j then (N₀ : ℂ) else 0 := by
  unfold overallSCM; rfl

/-- Block partition identity: the $(n_1, n_2)$-th $(M/N) \times (M/N)$ block of the overall
spatial covariance matrix $\mathbf{R}$ equals $\mathbf{R}_{n_1, n_2}$. -/
theorem overallSCM_block {L M N : ℕ} (hdiv : N ∣ M) (θ : Fin L → ℝ) (σSq : Fin L → ℝ)
    (N₀ : ℝ) (n₁ n₂ : Fin N) (m₁ m₂ : Fin (M / N)) :
    overallSCM M θ σSq N₀ (blockIdx hdiv n₁ m₁) (blockIdx hdiv n₂ m₂) =
      subSCM M N θ σSq N₀ n₁ n₂ m₁ m₂ := by
  simp only [overallSCM_apply, subSCM_apply, arraySteering_apply, subarraySteering_apply, blockIdx]
  congr 1
  have hiff : n₁.1 * (M / N) + m₁.1 = n₂.1 * (M / N) + m₂.1 ↔ n₁ = n₂ ∧ m₁ = m₂ := by
    constructor
    · intro h
      have hn : n₁.1 = n₂.1 := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have : n₁.1 * (M / N) + m₁.1 < n₂.1 * (M / N) + m₂.1 := by
            calc
              n₁.1 * (M / N) + m₁.1 < (n₁.1 + 1) * (M / N) := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left m₁.2 _
              _ ≤ n₂.1 * (M / N) := Nat.mul_le_mul_right _ hlt
              _ ≤ n₂.1 * (M / N) + m₂.1 := Nat.le_add_right _ _
          omega
        · have : n₂.1 * (M / N) + m₂.1 < n₁.1 * (M / N) + m₁.1 := by
            calc
              n₂.1 * (M / N) + m₂.1 < (n₂.1 + 1) * (M / N) := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left m₂.2 _
              _ ≤ n₁.1 * (M / N) := Nat.mul_le_mul_right _ hgt
              _ ≤ n₁.1 * (M / N) + m₁.1 := Nat.le_add_right _ _
          omega
      have hm : m₁.1 = m₂.1 := by
        rw [hn] at h
        exact Nat.add_left_cancel h
      exact ⟨Fin.ext hn, Fin.ext hm⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  by_cases h : n₁ = n₂ ∧ m₁ = m₂
  · simp only [h, and_self, ↓reduceIte]
  · have h' : ¬ (blockIdx hdiv n₁ m₁ = blockIdx hdiv n₂ m₂) := by
      intro heq
      apply h
      exact hiff.mp (congrArg Fin.val heq)
    simp only [blockIdx] at h'
    simp only [h', h, ↓reduceIte]

/-- Every theoretical sub-SCM $\mathbf{R}_{n_1, n_2}$ is a Toeplitz matrix: its $(m_1, m_2)$-th
entry depends only on the difference $m_1 - m_2 \in \mathbb{Z}$. -/
theorem isToeplitz_subSCM {L : ℕ} (M N : ℕ) (θ : Fin L → ℝ) (σSq : Fin L → ℝ) (N₀ : ℝ)
    (n₁ n₂ : Fin N) :
    (subSCM M N θ σSq N₀ n₁ n₂).IsToeplitz := by
  rw [Matrix.isToeplitz_iff]
  intro m₁ m₂ m₁' m₂' hdiff
  simp only [subSCM_apply, subarraySteering_apply]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [mul_assoc]
    refine congrArg (fun z ↦ (σSq l : ℂ) * z) ?_
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
      ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, conj_natCast]
    have hm : (m₁.1 : ℂ) - (m₂.1 : ℂ) = (m₁'.1 : ℂ) - (m₂'.1 : ℂ) := by
      exact_mod_cast hdiff
    calc
      Complex.I * (↑Real.pi * (↑(Real.sin (θ l)) * (↑(n₁.1 * (M / N) + m₁.1) : ℂ))) +
          -Complex.I * (↑Real.pi * (↑(Real.sin (θ l)) * (↑(n₂.1 * (M / N) + m₂.1) : ℂ)))
        = Complex.I * ↑Real.pi * ↑(Real.sin (θ l)) *
            ((↑(n₁.1 * (M / N)) : ℂ) - ↑(n₂.1 * (M / N)) + ((m₁.1 : ℂ) - (m₂.1 : ℂ))) := by
          push_cast; ring
      _ = Complex.I * ↑Real.pi * ↑(Real.sin (θ l)) *
            ((↑(n₁.1 * (M / N)) : ℂ) - ↑(n₂.1 * (M / N)) + ((m₁'.1 : ℂ) - (m₂'.1 : ℂ))) := by
          rw [hm]
      _ = Complex.I * (↑Real.pi * (↑(Real.sin (θ l)) * (↑(n₁.1 * (M / N) + m₁'.1) : ℂ))) +
            -Complex.I * (↑Real.pi * (↑(Real.sin (θ l)) * (↑(n₂.1 * (M / N) + m₂'.1) : ℂ))) := by
          push_cast; ring
  · have hm : m₁ = m₂ ↔ m₁' = m₂' := by
      constructor <;> intro h <;> subst h <;> ext <;> omega
    by_cases h : n₁ = n₂ ∧ m₁ = m₂
    · have h' : n₁ = n₂ ∧ m₁' = m₂' := ⟨h.1, hm.mp h.2⟩
      simp only [h, h']
    · have h' : ¬ (n₁ = n₂ ∧ m₁' = m₂') := fun ⟨hn, hm'⟩ ↦ h ⟨hn, hm.mpr hm'⟩
      simp only [h, h']

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih hf')

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s hf'), ih hf']

/-- Statistical derivation of the $(n_1, n_2)$-th sub-SCM (Equation (8)): under uncorrelated
zero-mean signals with power $\mathbb{E}[|x_l|^2] = \sigma_l^2$, spatially white noise with
covariance $N_0 \mathbf{I}$, and zero signal-noise cross-correlation,
$\mathbb{E}[y_{m_1, n_1} y_{m_2, n_2}^*] = (\mathbf{R}_{n_1, n_2})_{m_1, m_2}$. -/
theorem integral_subarraySignal_mul_conj {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {L M N : ℕ} (θ : Fin L → ℝ) (σSq : Fin L → ℝ) (N₀ : ℝ)
    (x : Ω → Fin L → ℂ) (z : Ω → Fin N → Fin (M / N) → ℂ)
    (n₁ n₂ : Fin N) (m₁ m₂ : Fin (M / N))
    (hxx_int : ∀ l₁ l₂ : Fin L, MeasureTheory.Integrable (fun ω ↦ x ω l₁ * star (x ω l₂)) μ)
    (hxz_int : ∀ l : Fin L,
      MeasureTheory.Integrable (fun ω ↦ x ω l * star (z ω n₂ m₂)) μ)
    (hzx_int : ∀ l : Fin L,
      MeasureTheory.Integrable (fun ω ↦ z ω n₁ m₁ * star (x ω l)) μ)
    (hzz_int : MeasureTheory.Integrable (fun ω ↦ z ω n₁ m₁ * star (z ω n₂ m₂)) μ)
    (hxx : ∀ l₁ l₂ : Fin L,
      ∫ ω, x ω l₁ * star (x ω l₂) ∂μ = if l₁ = l₂ then (σSq l₁ : ℂ) else 0)
    (hxz : ∀ l : Fin L, ∫ ω, x ω l * star (z ω n₂ m₂) ∂μ = 0)
    (hzx : ∀ l : Fin L, ∫ ω, z ω n₁ m₁ * star (x ω l) ∂μ = 0)
    (hzz : ∫ ω, z ω n₁ m₁ * star (z ω n₂ m₂) ∂μ =
      if n₁ = n₂ ∧ m₁ = m₂ then (N₀ : ℂ) else 0) :
    ∫ ω, subarraySignal M N n₁ θ (x ω) (z ω n₁) m₁ *
        star (subarraySignal M N n₂ θ (x ω) (z ω n₂) m₂) ∂μ =
      subSCM M N θ σSq N₀ n₁ n₂ m₁ m₂ := by
  let f1 : Ω → ℂ := fun ω ↦
    ∑ l₁ : Fin L, ∑ l₂ : Fin L,
      (subarraySteering M N n₁ (θ l₁) m₁ * star (subarraySteering M N n₂ (θ l₂) m₂)) *
        (x ω l₁ * star (x ω l₂))
  let f2 : Ω → ℂ := fun ω ↦
    ∑ l : Fin L, subarraySteering M N n₁ (θ l) m₁ * (x ω l * star (z ω n₂ m₂))
  let f3 : Ω → ℂ := fun ω ↦
    ∑ l : Fin L, star (subarraySteering M N n₂ (θ l) m₂) * (z ω n₁ m₁ * star (x ω l))
  let f4 : Ω → ℂ := fun ω ↦ z ω n₁ m₁ * star (z ω n₂ m₂)
  have hexp : ∀ ω : Ω,
      subarraySignal M N n₁ θ (x ω) (z ω n₁) m₁ *
        star (subarraySignal M N n₂ θ (x ω) (z ω n₂) m₂) =
      f1 ω + f2 ω + f3 ω + f4 ω := by
    intro ω
    dsimp only [f1, f2, f3, f4]
    simp only [subarraySignal_apply, star_add, star_sum, star_mul']
    have hsplit :
        ((∑ l₁ : Fin L, subarraySteering M N n₁ (θ l₁) m₁ * x ω l₁) + z ω n₁ m₁) *
          ((∑ l₂ : Fin L, star (subarraySteering M N n₂ (θ l₂) m₂) * star (x ω l₂)) +
            star (z ω n₂ m₂)) =
        (∑ l₁ : Fin L, subarraySteering M N n₁ (θ l₁) m₁ * x ω l₁) *
          (∑ l₂ : Fin L, star (subarraySteering M N n₂ (θ l₂) m₂) * star (x ω l₂)) +
        (∑ l₁ : Fin L, subarraySteering M N n₁ (θ l₁) m₁ * x ω l₁) * star (z ω n₂ m₂) +
        z ω n₁ m₁ * (∑ l₂ : Fin L, star (subarraySteering M N n₂ (θ l₂) m₂) * star (x ω l₂)) +
        z ω n₁ m₁ * star (z ω n₂ m₂) := by ring
    rw [hsplit]
    congr 1
    congr 1
    · congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₂ _ ↦ ?_; ring
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  simp_rw [hexp]
  have hint1 : MeasureTheory.Integrable f1 μ :=
    integrable_finset_sum_aux _ fun l₁ _ ↦
      integrable_finset_sum_aux _ fun l₂ _ ↦ (hxx_int l₁ l₂).const_mul _
  have hint2 : MeasureTheory.Integrable f2 μ :=
    integrable_finset_sum_aux _ fun l _ ↦ (hxz_int l).const_mul _
  have hint3 : MeasureTheory.Integrable f3 μ :=
    integrable_finset_sum_aux _ fun l _ ↦ (hzx_int l).const_mul _
  have hint4 : MeasureTheory.Integrable f4 μ := hzz_int
  have hint12 : MeasureTheory.Integrable (fun ω ↦ f1 ω + f2 ω) μ := hint1.add hint2
  have hint123 : MeasureTheory.Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) μ := hint12.add hint3
  rw [MeasureTheory.integral_add hint123 hint4,
    MeasureTheory.integral_add hint12 hint3,
    MeasureTheory.integral_add hint1 hint2]
  have hi1 : ∫ ω, f1 ω ∂μ =
      ∑ l : Fin L, (σSq l : ℂ) * subarraySteering M N n₁ (θ l) m₁ *
        star (subarraySteering M N n₂ (θ l) m₂) := by
    dsimp only [f1]
    rw [integral_finset_sum_aux _ (fun l₁ _ ↦
      integrable_finset_sum_aux _ fun l₂ _ ↦ (hxx_int l₁ l₂).const_mul _)]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [integral_finset_sum_aux _ (fun l₂ _ ↦ (hxx_int l₁ l₂).const_mul _)]
    simp_rw [MeasureTheory.integral_const_mul, hxx, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hi2 : ∫ ω, f2 ω ∂μ = 0 := by
    dsimp only [f2]
    rw [integral_finset_sum_aux _ (fun l _ ↦ (hxz_int l).const_mul _)]
    simp_rw [MeasureTheory.integral_const_mul, hxz, mul_zero, Finset.sum_const_zero]
  have hi3 : ∫ ω, f3 ω ∂μ = 0 := by
    dsimp only [f3]
    rw [integral_finset_sum_aux _ (fun l _ ↦ (hzx_int l).const_mul _)]
    simp_rw [MeasureTheory.integral_const_mul, hzx, mul_zero, Finset.sum_const_zero]
  rw [hi1, hi2, hi3, add_zero, add_zero, subSCM_apply]
  exact congrArg _ hzz

/-- Statistical derivation of the overall SCM (Equation (9)): under uncorrelated zero-mean
signals with power $\mathbb{E}[|x_l|^2] = \sigma_l^2$, spatially white noise with covariance
$N_0 \mathbf{I}_M$, and zero signal-noise cross-correlation,
$\mathbb{E}[y_i y_j^*] = \mathbf{R}_{i, j}$. -/
theorem integral_overallSignal_mul_conj {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {L M : ℕ} (θ : Fin L → ℝ) (σSq : Fin L → ℝ) (N₀ : ℝ)
    (x : Ω → Fin L → ℂ) (z : Ω → Fin M → ℂ) (i j : Fin M)
    (hxx_int : ∀ l₁ l₂ : Fin L, MeasureTheory.Integrable (fun ω ↦ x ω l₁ * star (x ω l₂)) μ)
    (hxz_int : ∀ l : Fin L, MeasureTheory.Integrable (fun ω ↦ x ω l * star (z ω j)) μ)
    (hzx_int : ∀ l : Fin L, MeasureTheory.Integrable (fun ω ↦ z ω i * star (x ω l)) μ)
    (hzz_int : MeasureTheory.Integrable (fun ω ↦ z ω i * star (z ω j)) μ)
    (hxx : ∀ l₁ l₂ : Fin L,
      ∫ ω, x ω l₁ * star (x ω l₂) ∂μ = if l₁ = l₂ then (σSq l₁ : ℂ) else 0)
    (hxz : ∀ l : Fin L, ∫ ω, x ω l * star (z ω j) ∂μ = 0)
    (hzx : ∀ l : Fin L, ∫ ω, z ω i * star (x ω l) ∂μ = 0)
    (hzz : ∫ ω, z ω i * star (z ω j) ∂μ = if i = j then (N₀ : ℂ) else 0) :
    ∫ ω, overallSignal M θ (x ω) (z ω) i * star (overallSignal M θ (x ω) (z ω) j) ∂μ =
      overallSCM M θ σSq N₀ i j := by
  have h1 := integral_subarraySignal_mul_conj μ (M := M) (N := 1) θ σSq N₀ x
    (fun ω _ m ↦ z ω ⟨m.1, by simpa [Nat.div_one] using m.2⟩) ⟨0, by decide⟩ ⟨0, by decide⟩
    ⟨i.1, by simp [Nat.div_one]⟩ ⟨j.1, by simp [Nat.div_one]⟩
    hxx_int hxz_int hzx_int hzz_int hxx hxz hzx (by simpa [Fin.ext_iff] using hzz)
  convert h1 using 1
  · congr 1; ext ω
    simp [overallSignal_apply, subarraySignal_apply, arraySteering_apply, subarraySteering_apply]
  · simp [overallSCM_apply, subSCM_apply, arraySteering_apply, subarraySteering_apply, Fin.ext_iff]

/-- The theoretical overall spatial covariance matrix $\mathbf{R}$ is Hermitian. -/
theorem isHermitian_overallSCM {L M : ℕ} (θ : Fin L → ℝ) (σSq : Fin L → ℝ) (N₀ : ℝ) :
    (overallSCM M θ σSq N₀).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, overallSCM_apply, star_add, star_sum, star_mul',
    star_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  · by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := fun heq ↦ h heq.symm
      simp [h, h']

/-- MUSIC noise-subspace orthogonality (Section II-B, Equation (11)): when all $L$ source powers
are strictly positive ($\sigma_l^2 > 0$), every noise-subspace eigenvector $\mathbf{u}$ satisfying
$\mathbf{R} \mathbf{u} = N_0 \mathbf{u}$ is orthogonal to every true source steering vector
$\mathbf{a}(\theta_l)$. -/
theorem noiseSubspace_orth_steering {L M : ℕ} (θ : Fin L → ℝ) (σSq : Fin L → ℝ) (N₀ : ℝ)
    (hσ : ∀ l : Fin L, 0 < σSq l) {u : Fin M → ℂ}
    (hu : overallSCM M θ σSq N₀ *ᵥ u = (N₀ : ℂ) • u) :
    ∀ l : Fin L, star u ⬝ᵥ arraySteering M (θ l) = 0 := by
  have hquad : star u ⬝ᵥ (overallSCM M θ σSq N₀ *ᵥ u) = (N₀ : ℂ) * (star u ⬝ᵥ u) := by
    rw [hu, dotProduct_smul, smul_eq_mul]
  have hdecomp : star u ⬝ᵥ (overallSCM M θ σSq N₀ *ᵥ u) =
      (∑ l : Fin L, (σSq l : ℂ) * (star (star u ⬝ᵥ arraySteering M (θ l)) *
          (star u ⬝ᵥ arraySteering M (θ l)))) + (N₀ : ℂ) * (star u ⬝ᵥ u) := by
    have hlhs : star u ⬝ᵥ (overallSCM M θ σSq N₀ *ᵥ u) =
        (∑ i : Fin M, ∑ j : Fin M, ∑ l : Fin L,
            star (u i) * ((σSq l : ℂ) * arraySteering M (θ l) i *
              star (arraySteering M (θ l) j)) * u j) +
        (N₀ : ℂ) * (star u ⬝ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec, overallSCM_apply, Pi.star_apply]
      calc
        ∑ i : Fin M, star (u i) * ∑ j : Fin M,
            ((∑ l : Fin L, (σSq l : ℂ) * arraySteering M (θ l) i *
                star (arraySteering M (θ l) j)) +
              (if i = j then (N₀ : ℂ) else 0)) * u j
          = ∑ i : Fin M, ((∑ j : Fin M, ∑ l : Fin L,
                star (u i) * ((σSq l : ℂ) * arraySteering M (θ l) i *
                  star (arraySteering M (θ l) j)) * u j) +
              (N₀ : ℂ) * (star (u i) * u i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ite_true, mul_add, Finset.mul_sum, Finset.sum_mul]
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
            · ring
        _ = (∑ i : Fin M, ∑ j : Fin M, ∑ l : Fin L,
                star (u i) * ((σSq l : ℂ) * arraySteering M (θ l) i *
                  star (arraySteering M (θ l) j)) * u j) +
            (N₀ : ℂ) * ∑ i : Fin M, star (u i) * u i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlhs]
    congr 1
    calc
      (∑ i : Fin M, ∑ j : Fin M, ∑ l : Fin L,
          star (u i) * ((σSq l : ℂ) * arraySteering M (θ l) i *
            star (arraySteering M (θ l) j)) * u j)
        = ∑ l : Fin L, ∑ i : Fin M, ∑ j : Fin M,
            star (u i) * ((σSq l : ℂ) * arraySteering M (θ l) i *
              star (arraySteering M (θ l) j)) * u j := by
          trans (∑ i : Fin M, ∑ l : Fin L, ∑ j : Fin M,
              star (u i) * ((σSq l : ℂ) * arraySteering M (θ l) i *
                star (arraySteering M (θ l) j)) * u j)
          · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ l : Fin L, (σSq l : ℂ) * (star (star u ⬝ᵥ arraySteering M (θ l)) *
            (star u ⬝ᵥ arraySteering M (θ l))) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  rw [hdecomp] at hquad
  have hsum0 : (∑ l : Fin L, (σSq l : ℂ) * (star (star u ⬝ᵥ arraySteering M (θ l)) *
      (star u ⬝ᵥ arraySteering M (θ l)))) = 0 := by
    linear_combination hquad
  have hre := congrArg Complex.re hsum0
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re] at hre
  intro l
  have hle : σSq l * ‖star u ⬝ᵥ arraySteering M (θ l)‖ ^ 2 ≤
      ∑ k : Fin L, σSq k * ‖star u ⬝ᵥ arraySteering M (θ k)‖ ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ σSq k * ‖star u ⬝ᵥ arraySteering M (θ k)‖ ^ 2)
      (fun k _ ↦ mul_nonneg (le_of_lt (hσ k)) (sq_nonneg _)) (Finset.mem_univ l)
  have hnonneg : 0 ≤ σSq l * ‖star u ⬝ᵥ arraySteering M (θ l)‖ ^ 2 :=
    mul_nonneg (le_of_lt (hσ l)) (sq_nonneg _)
  have hprod0 : σSq l * ‖star u ⬝ᵥ arraySteering M (θ l)‖ ^ 2 = 0 := by linarith
  have hsq0 : ‖star u ⬝ᵥ arraySteering M (θ l)‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt (hσ l))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Discrete-time output $c_n^{(q)}[k] = \mathbf{a}_n^{\mathrm{H}}(\theta^{(q)}) \mathbf{y}_n[k]$
of the $n$-th analog beamformer steered toward predetermined direction $\theta^{(q)}$. -/
noncomputable def beamformerSample (M N : ℕ) (n : Fin N) (θq : ℝ)
    (y : Fin (M / N) → ℂ) : ℂ :=
  ∑ m : Fin (M / N), star (subarraySteering M N n θq m) * y m

theorem beamformerSample_def (M N : ℕ) (n : Fin N) (θq : ℝ) (y : Fin (M / N) → ℂ) :
    beamformerSample M N n θq y =
      ∑ m : Fin (M / N), star (subarraySteering M N n θq m) * y m := by
  unfold beamformerSample; rfl

/-- Sample cross-correlation $P_{n_1, n_2}^{(q)} = \frac{1}{K} \sum_{k=0}^{K-1}
c_{n_1}^{(q)}[k] (c_{n_2}^{(q)}[k])^*$ between the $n_1$-th and $n_2$-th beamformer outputs. -/
noncomputable def sampleCorrelation {K : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (θq : ℝ)
    (y : Fin N → Fin K → Fin (M / N) → ℂ) : ℂ :=
  ((K : ℂ)⁻¹) *
    ∑ k : Fin K, beamformerSample M N n₁ θq (y n₁ k) * star (beamformerSample M N n₂ θq (y n₂ k))

theorem sampleCorrelation_def {K : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (θq : ℝ)
    (y : Fin N → Fin K → Fin (M / N) → ℂ) :
    sampleCorrelation M N n₁ n₂ θq y =
      ((K : ℂ)⁻¹) *
        ∑ k : Fin K,
          beamformerSample M N n₁ θq (y n₁ k) * star (beamformerSample M N n₂ θq (y n₂ k)) := by
  unfold sampleCorrelation; rfl

/-- Sample $(n_1, n_2)$-th sub-SCM $\frac{1}{K} \sum_{k=0}^{K-1}
\mathbf{y}_{n_1}[k] \mathbf{y}_{n_2}^{\mathrm{H}}[k]$. -/
noncomputable def sampleSubSCM {K : ℕ} (M N : ℕ) (n₁ n₂ : Fin N)
    (y : Fin N → Fin K → Fin (M / N) → ℂ) : Matrix (Fin (M / N)) (Fin (M / N)) ℂ :=
  Matrix.of fun m₁ m₂ ↦ ((K : ℂ)⁻¹) * ∑ k : Fin K, y n₁ k m₁ * star (y n₂ k m₂)

theorem sampleSubSCM_def {K : ℕ} (M N : ℕ) (n₁ n₂ : Fin N)
    (y : Fin N → Fin K → Fin (M / N) → ℂ) :
    sampleSubSCM M N n₁ n₂ y =
      Matrix.of fun m₁ m₂ ↦ ((K : ℂ)⁻¹) * ∑ k : Fin K, y n₁ k m₁ * star (y n₂ k m₂) := by
  unfold sampleSubSCM; rfl

@[simp]
theorem sampleSubSCM_apply {K : ℕ} (M N : ℕ) (n₁ n₂ : Fin N)
    (y : Fin N → Fin K → Fin (M / N) → ℂ) (m₁ m₂ : Fin (M / N)) :
    sampleSubSCM M N n₁ n₂ y m₁ m₂ = ((K : ℂ)⁻¹) * ∑ k : Fin K, y n₁ k m₁ * star (y n₂ k m₂) := by
  unfold sampleSubSCM; rfl

/-- Exact quadratic-form identity for the sample beamformer output correlation:
$P_{n_1, n_2}^{(q)} = \mathbf{a}_{n_1}^{\mathrm{H}}(\theta^{(q)})
\widehat{\mathbf{R}}_{n_1, n_2}^{\mathrm{samp}} \mathbf{a}_{n_2}(\theta^{(q)})$. -/
theorem sampleCorrelation_eq_quadratic {K : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (θq : ℝ)
    (y : Fin N → Fin K → Fin (M / N) → ℂ) :
    sampleCorrelation M N n₁ n₂ θq y =
      ∑ m₁ : Fin (M / N), ∑ m₂ : Fin (M / N),
        star (subarraySteering M N n₁ θq m₁) *
          sampleSubSCM M N n₁ n₂ y m₁ m₂ *
          subarraySteering M N n₂ θq m₂ := by
  simp only [sampleCorrelation_def, beamformerSample_def, sampleSubSCM_apply, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (β := ℂ) (s := (Finset.univ : Finset (Fin K)))
    (t := (Finset.univ : Finset (Fin (M / N))))]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [Finset.sum_comm (β := ℂ) (s := (Finset.univ : Finset (Fin K)))
    (t := (Finset.univ : Finset (Fin (M / N))))]
  refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_star]
  ring

/-- Kronecker-product steering vector
$\mathbf{a}_{n_1, n_2}^{(q)} = \mathbf{a}_{n_2}(\theta^{(q)}) \otimes
\mathbf{a}_{n_1}^*(\theta^{(q)})$. -/
noncomputable def kroneckerSteering (M N : ℕ) (n₁ n₂ : Fin N) (θq : ℝ) :
    Fin (M / N) × Fin (M / N) → ℂ :=
  fun ji ↦
    (Matrix.replicateCol Unit (subarraySteering M N n₂ θq) ⊗ₖ
      Matrix.replicateCol Unit (fun m ↦ star (subarraySteering M N n₁ θq m)))
      (ji.1, ji.2) ((), ())

theorem kroneckerSteering_def (M N : ℕ) (n₁ n₂ : Fin N) (θq : ℝ) :
    kroneckerSteering M N n₁ n₂ θq =
      fun ji ↦
        (Matrix.replicateCol Unit (subarraySteering M N n₂ θq) ⊗ₖ
          Matrix.replicateCol Unit (fun m ↦ star (subarraySteering M N n₁ θq m)))
          (ji.1, ji.2) ((), ()) := by
  unfold kroneckerSteering; rfl

@[simp]
theorem kroneckerSteering_apply (M N : ℕ) (n₁ n₂ : Fin N) (θq : ℝ)
    (j i : Fin (M / N)) :
    kroneckerSteering M N n₁ n₂ θq (j, i) =
      subarraySteering M N n₂ θq j * star (subarraySteering M N n₁ θq i) := by
  simp [kroneckerSteering_def]

/-- Kronecker-product vectorization identity for a bilinear steering form:
$\mathbf{a}_{n_1}^{\mathrm{H}}(\theta^{(q)}) \mathbf{R}_{n_1, n_2} \mathbf{a}_{n_2}(\theta^{(q)})
= (\mathbf{a}_{n_1, n_2}^{(q)})^{\mathrm{T}} \mathrm{vec}(\mathbf{R}_{n_1, n_2})$. -/
theorem quadratic_eq_kronecker_dot (M N : ℕ) (n₁ n₂ : Fin N) (θq : ℝ)
    (R : Matrix (Fin (M / N)) (Fin (M / N)) ℂ) :
    (∑ m₁ : Fin (M / N), ∑ m₂ : Fin (M / N),
      star (subarraySteering M N n₁ θq m₁) * R m₁ m₂ * subarraySteering M N n₂ θq m₂) =
      ∑ ji : Fin (M / N) × Fin (M / N), kroneckerSteering M N n₁ n₂ θq ji * Matrix.vec R ji := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
  simp only [kroneckerSteering_apply, Matrix.vec_eq_uncurry, Function.uncurry_apply_pair]
  ring

/-- Full $Q \times (M/N)^2$ beam-sweeping sensing matrix $\mathbf{A}_{n_1, n_2}$ whose $q$-th row
is $(\mathbf{a}_{n_1, n_2}^{(q)})^{\mathrm{T}}$. -/
noncomputable def beamSweepingMatrix {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (θ : Fin Q → ℝ) :
    Matrix (Fin Q) (Fin (M / N) × Fin (M / N)) ℂ :=
  Matrix.of fun q ji ↦ kroneckerSteering M N n₁ n₂ (θ q) ji

theorem beamSweepingMatrix_def {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (θ : Fin Q → ℝ) :
    beamSweepingMatrix M N n₁ n₂ θ = Matrix.of fun q ji ↦ kroneckerSteering M N n₁ n₂ (θ q) ji := by
  unfold beamSweepingMatrix; rfl

@[simp]
theorem beamSweepingMatrix_apply {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (θ : Fin Q → ℝ)
    (q : Fin Q) (ji : Fin (M / N) × Fin (M / N)) :
    beamSweepingMatrix M N n₁ n₂ θ q ji = kroneckerSteering M N n₁ n₂ (θ q) ji := by
  unfold beamSweepingMatrix; rfl

/-- Matrix-vector beam-sweeping equation: when $p_q = \mathbf{a}_{n_1}^{\mathrm{H}}(\theta^{(q)})
\mathbf{R}_{n_1, n_2} \mathbf{a}_{n_2}(\theta^{(q)})$ for each $q$, we have
$\mathbf{A}_{n_1, n_2} \mathrm{vec}(\mathbf{R}_{n_1, n_2}) = \mathbf{p}$. -/
theorem beamSweepingMatrix_mulVec {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (θ : Fin Q → ℝ)
    (R : Matrix (Fin (M / N)) (Fin (M / N)) ℂ) :
    beamSweepingMatrix M N n₁ n₂ θ *ᵥ Matrix.vec R =
      fun q ↦ ∑ m₁ : Fin (M / N), ∑ m₂ : Fin (M / N),
        star (subarraySteering M N n₁ (θ q) m₁) * R m₁ m₂ * subarraySteering M N n₂ (θ q) m₂ := by
  ext q
  simp only [Matrix.mulVec, dotProduct, beamSweepingMatrix_apply]
  exact (quadratic_eq_kronecker_dot M N n₁ n₂ (θ q) R).symm

/-- Inverse column-major unvectorization $\mathrm{unvec}(\mathbf{v})$ mapping a length-$rc$
vector indexed by $\mathrm{Fin}\,c \times \mathrm{Fin}\,r$ back to an $r \times c$ matrix. -/
def unvec {r c : ℕ} {α : Type*} (v : Fin c × Fin r → α) : Matrix (Fin r) (Fin c) α :=
  Matrix.of fun i j ↦ v (j, i)

theorem unvec_def {r c : ℕ} {α : Type*} (v : Fin c × Fin r → α) :
    unvec v = Matrix.of fun i j ↦ v (j, i) := by
  unfold unvec; rfl

@[simp]
theorem unvec_apply {r c : ℕ} {α : Type*} (v : Fin c × Fin r → α) (i : Fin r) (j : Fin c) :
    unvec v i j = v (j, i) := by
  unfold unvec; rfl

@[simp]
theorem unvec_vec {r c : ℕ} {α : Type*} (C : Matrix (Fin r) (Fin c) α) :
    unvec (Matrix.vec C) = C := by
  ext i j
  simp [Matrix.vec_eq_uncurry]

@[simp]
theorem vec_unvec {r c : ℕ} {α : Type*} (v : Fin c × Fin r → α) :
    Matrix.vec (unvec v) = v := by
  ext ⟨j, i⟩
  simp

/-- Invertibility of the diagonally loaded normal matrix
$\mathbf{A}_{n_1, n_2}^{\mathrm{H}} \mathbf{A}_{n_1, n_2} + \sigma^2 \mathbf{I}_{(M/N)^2}$
for every strictly positive diagonal loading coefficient $\sigma^2 > 0$. -/
theorem isUnit_diagLoadedGram {Q M N : ℕ} (n₁ n₂ : Fin N) (θ : Fin Q → ℝ)
    {σSq : ℝ} (hσ : 0 < σSq) :
    IsUnit ((beamSweepingMatrix M N n₁ n₂ θ)ᴴ * beamSweepingMatrix M N n₁ n₂ θ +
      (σSq : ℂ) • (1 : Matrix (Fin (M / N) × Fin (M / N)) (Fin (M / N) × Fin (M / N)) ℂ)) := by
  let A := beamSweepingMatrix M N n₁ n₂ θ
  let G := Aᴴ * A + (σSq : ℂ) • 1
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hvne, hv0⟩
  have hquad : star v ⬝ᵥ (G *ᵥ v) = 0 := by rw [hv0, dotProduct_zero]
  have hsplit : star v ⬝ᵥ (G *ᵥ v) =
      star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) + (σSq : ℂ) * (star v ⬝ᵥ v) := by
    simp only [G, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      star_star]
  rw [hsplit] at hquad
  have hre := congrArg Complex.re hquad
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re] at hre
  have hnormSq : ∀ {ι : Type} [Fintype ι] (w : ι → ℂ),
      (star w ⬝ᵥ w).re = ∑ i : ι, ‖w i‖ ^ 2 := by
    intro ι _ w
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hnormSq, hnormSq] at hre
  have h1 : 0 ≤ ∑ q : Fin Q, ‖(A *ᵥ v) q‖ ^ 2 :=
    Finset.sum_nonneg fun q _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin (M / N) × Fin (M / N), ‖v i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hvsum : ∑ i : Fin (M / N) × Fin (M / N), ‖v i‖ ^ 2 = 0 := by
    nlinarith
  have hvzero : v = 0 := by
    ext i
    have hi : ‖v i‖ ^ 2 = 0 := by
      have hle : ‖v i‖ ^ 2 ≤ ∑ j : Fin (M / N) × Fin (M / N), ‖v j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i)
      linarith [sq_nonneg ‖v i‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  exact hvne hvzero

/-- Basic diagonally loaded beam-sweeping sub-SCM estimator
$\widehat{\mathbf{R}}_{n_1, n_2} = \mathrm{unvec}((\mathbf{A}_{n_1, n_2}^{\mathrm{H}}
\mathbf{A}_{n_1, n_2} + \sigma^2 \mathbf{I})^{-1} \mathbf{A}_{n_1, n_2}^{\mathrm{H}}
\mathbf{p}_{n_1, n_2})$. -/
noncomputable def basicBeamSweepingEstimate {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (θ : Fin Q → ℝ)
    (σSq : ℝ) (p : Fin Q → ℂ) : Matrix (Fin (M / N)) (Fin (M / N)) ℂ :=
  let A := beamSweepingMatrix M N n₁ n₂ θ
  unvec ((Aᴴ * A + (σSq : ℂ) • 1)⁻¹ *ᵥ (Aᴴ *ᵥ p))

theorem basicBeamSweepingEstimate_def {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (θ : Fin Q → ℝ)
    (σSq : ℝ) (p : Fin Q → ℂ) :
    basicBeamSweepingEstimate M N n₁ n₂ θ σSq p =
      unvec (((beamSweepingMatrix M N n₁ n₂ θ)ᴴ * beamSweepingMatrix M N n₁ n₂ θ +
        (σSq : ℂ) • 1)⁻¹ *ᵥ ((beamSweepingMatrix M N n₁ n₂ θ)ᴴ *ᵥ p)) := by
  unfold basicBeamSweepingEstimate; rfl

end Papers.arxiv_2106_10709

end
