module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessia Cattabriga, Elisa Ercolessi, Riccardo Gozzi, and Erika Meucci, "Kraus operators and
symmetric groups", arXiv:2102.00506, https://arxiv.org/abs/2102.00506 (DOI:
10.1142/S0219887821501425). Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum States, GKLS Generators, and Kraus Channels

Formalizes Section 1 of Alessia Cattabriga, Elisa Ercolessi, Riccardo Gozzi, and Erika Meucci,
*Kraus operators and symmetric groups* (`arXiv:2102.00506`,
`Time_orbit_def.tex`):

1. Pure density matrices (`Papers.arxiv_2102_00506.IsPureDensityMatrix`), ray representatives
   $\rho_v = v v^\dagger / \|v\|^2$ (`Papers.arxiv_2102_00506.rankOneDensity`), convex mixtures
   of density matrices, characterization of pure states as extreme points of the density-matrix
   cone (`Papers.arxiv_2102_00506.isPureDensityMatrix_iff_mem_extremePoints`), and the
   partial-trace separability criterion for bipartite pure states
   (`Papers.arxiv_2102_00506.isPureDensityMatrix_partialTraceRight_rankOne_iff`).
2. Unitary time evolution of closed quantum systems (`Papers.arxiv_2102_00506.unitaryEvolution`),
   spectral diagonalization of finite-dimensional density matrices, and the GKLS generator
   (`Papers.arxiv_2102_00506.gklsGenerator`) with trace annihilation and unitary covariance.
3. Universal dynamical maps / Kraus channels (`Papers.arxiv_2102_00506.krausChannel`), complete
   positivity via `CStarMatrix.krausMap` and Kronecker block positivity, trace preservation vs.
   unitality, and a counterexample showing that eq. (``) alone does not preserve
   trace.

## Main declarations

- `Papers.arxiv_2102_00506.IsPureDensityMatrix`, `Papers.arxiv_2102_00506.rankOneDensity`,
  `Papers.arxiv_2102_00506.rankOneDensity_smul`,
  `Papers.arxiv_2102_00506.isPureDensityMatrix_rankOne`,
  `Papers.arxiv_2102_00506.isDensityMatrix_sum_smul`,
  `Papers.arxiv_2102_00506.isDensityMatrix_diagonal_ofReal`,
  `Papers.arxiv_2102_00506.isPureDensityMatrix_iff_mem_extremePoints`,
  `Papers.arxiv_2102_00506.not_isPureDensityMatrix_openSegment`,
  `Papers.arxiv_2102_00506.isPureDensityMatrix_partialTraceRight_rankOne_iff`: pure/mixed states,
  extreme points, and bipartite partial-trace purity.
- `Papers.arxiv_2102_00506.unitaryEvolution`,
  `Papers.arxiv_2102_00506.exp_neg_I_smul_mem_unitaryGroup`,
  `Papers.arxiv_2102_00506.exists_unitary_conj_diagonal_of_isDensityMatrix`,
  `Papers.arxiv_2102_00506.gklsGenerator`, `Papers.arxiv_2102_00506.trace_gklsGenerator`,
  `Papers.arxiv_2102_00506.gklsGenerator_unitary_conj`,
  `Papers.arxiv_2102_00506.gklsGenerator_zero_hamiltonian`: closed unitary dynamics,
  diagonalization, and GKLS generators.
- `Papers.arxiv_2102_00506.krausChannel`, `Papers.arxiv_2102_00506.krausChannelLin`,
  `Papers.arxiv_2102_00506.krausCStarMap`, `Papers.arxiv_2102_00506.posSemidef_krausChannel`,
  `Papers.arxiv_2102_00506.posSemidef_krausChannel_kronecker`,
  `Papers.arxiv_2102_00506.trace_krausChannel_eq_trace`,
  `Papers.arxiv_2102_00506.krausChannel_one_eq_one`,
  `Papers.arxiv_2102_00506.isDensityMatrix_krausChannel`,
  `Papers.arxiv_2102_00506.exists_kraus_sum_mul_conjTranspose_eq_one_trace_ne_one`: Kraus
  channels, complete positivity, trace preservation, unitality, and eq. (``) witness.

## Source correspondence

- `Time_orbit_def.tex`, Section 1:
  - Pure states, eq. ``, and ray invariance: `IsPureDensityMatrix`, `rankOneDensity`,
    `rankOneDensity_smul`, `isPureDensityMatrix_rankOne`.
  - Mixed states, eq. ``, and extremal points: `isDensityMatrix_sum_smul`,
    `isPureDensityMatrix_iff_mem_extremePoints`, `not_isPureDensityMatrix_openSegment`.
  - Bipartite partial trace purity iff separable:
    `isPureDensityMatrix_partialTraceRight_rankOne_iff`.
  - Closed unitary evolution, eq. ``, and diagonalization: `unitaryEvolution`,
    `exp_neg_I_smul_mem_unitaryGroup`, `exists_unitary_conj_diagonal_of_isDensityMatrix`.
  - GKLS generators, eqs. `` and ``: `gklsGenerator`,
    `trace_gklsGenerator`, `gklsGenerator_unitary_conj`, `gklsGenerator_zero_hamiltonian`.
  - Kraus channels, eqs. `` and ``: `krausChannel`, `krausCStarMap`,
    `posSemidef_krausChannel_kronecker`, `trace_krausChannel_eq_trace`,
    `krausChannel_one_eq_one`, `isDensityMatrix_krausChannel`,
    `exists_kraus_sum_mul_conjTranspose_eq_one_trace_ne_one`.

## Formalization notes

See `Papers/arxiv_2102_00506/README.md` (`## Formalization Notes`,
`exists_kraus_sum_mul_conjTranspose_eq_one_trace_ne_one` for eq. ``).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2102_00506

section PureAndMixedStates

variable {ι : Type*} [Fintype ι]

/-- A matrix $\rho \in M_n(\mathbb{C})$ is a *pure density matrix* if it is a density matrix
(positive semidefinite with unit trace) satisfying the idempotence condition $\rho^2 = \rho$. -/
def IsPureDensityMatrix (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.IsDensityMatrix ∧ ρ * ρ = ρ

/-- Definitional expansion of `IsPureDensityMatrix`. -/
theorem isPureDensityMatrix_def (ρ : Matrix ι ι ℂ) :
    IsPureDensityMatrix ρ = (ρ.IsDensityMatrix ∧ ρ * ρ = ρ) := by rfl

/-- Characterization of `IsPureDensityMatrix`. -/
@[simp, grind =]
theorem isPureDensityMatrix_iff (ρ : Matrix ι ι ℂ) :
    IsPureDensityMatrix ρ ↔ ρ.IsDensityMatrix ∧ ρ * ρ = ρ := by rfl

/-- Accessing the underlying density-matrix property of a pure density matrix. -/
theorem IsPureDensityMatrix.isDensityMatrix {ρ : Matrix ι ι ℂ} (hρ : IsPureDensityMatrix ρ) :
    ρ.IsDensityMatrix := hρ.1

/-- Accessing the idempotence $\rho^2 = \rho$ of a pure density matrix. -/
theorem IsPureDensityMatrix.mul_self {ρ : Matrix ι ι ℂ} (hρ : IsPureDensityMatrix ρ) :
    ρ * ρ = ρ := hρ.2

/-- The rank-one density matrix $\rho_v = v v^\dagger / \|v\|^2$ associated to a vector
$v \in \mathbb{C}^n$. -/
def rankOneDensity (v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ • Matrix.vecMulVec v.ofLp (star v.ofLp)

/-- Definitional expansion of `rankOneDensity`. -/
theorem rankOneDensity_def (v : EuclideanSpace ℂ ι) :
    rankOneDensity v = ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ • Matrix.vecMulVec v.ofLp (star v.ofLp) := by rfl

/-- Entrywise evaluation of `rankOneDensity`. -/
@[simp, grind =]
theorem rankOneDensity_apply (v : EuclideanSpace ℂ ι) (i j : ι) :
    rankOneDensity v i j = ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * (v.ofLp i * star (v.ofLp j)) := by rfl

/-- Projective ray invariance: scaling $v$ by $\lambda \in \mathbb{C} \setminus \{0\}$ leaves
$\rho_v = v v^\dagger / \|v\|^2$ unchanged. -/
theorem rankOneDensity_smul {c : ℂ} (hc : c ≠ 0) (v : EuclideanSpace ℂ ι) :
    rankOneDensity (c • v) = rankOneDensity v := by
  ext i j
  simp only [rankOneDensity_apply, PiLp.smul_apply, smul_eq_mul, norm_smul,
    mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, star_mul']
  have hc2 : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos (norm_pos_iff.mpr hc) 2).ne'
  have hcs : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnum : c * v.ofLp i * (star c * star (v.ofLp j)) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * (v.ofLp i * star (v.ofLp j)) := by
    calc c * v.ofLp i * (star c * star (v.ofLp j))
        = (c * star c) * (v.ofLp i * star (v.ofLp j)) := by ring
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (v.ofLp i * star (v.ofLp j)) := by rw [hcs]
  rw [hnum]
  by_cases hv : v = 0
  · subst hv; simp
  · have hv2 : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_pos (norm_pos_iff.mpr hv) 2).ne'
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
    field_simp [hc2, hv2]

/-- For every nonzero vector $v \in \mathbb{C}^n$, the normalized rank-one projector
$\rho_v = v v^\dagger / \|v\|^2$ is a pure density matrix. -/
theorem isPureDensityMatrix_rankOne {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    IsPureDensityMatrix (rankOneDensity v) := by
  have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hnorm_ne : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hsum : ∑ i : ι, v.ofLp i * star (v.ofLp i) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ‖v‖ ^ 2 = ∑ i : ι, ‖v.ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq v
    rw [hsq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isDensityMatrix_iff]
    refine ⟨?_, ?_⟩
    · rw [rankOneDensity_def]
      have hinv : (0 : ℂ) ≤ (((‖v‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) :=
        Complex.zero_le_real.mpr (inv_nonneg.mpr hnorm_pos.le)
      simpa [Complex.ofReal_inv] using (Matrix.posSemidef_vecMulVec_self_star v.ofLp).smul hinv
    · rw [Matrix.trace, rankOneDensity_def]
      simp only [Matrix.diag_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        ← Finset.mul_sum]
      exact (congrArg (((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * ·) hsum).trans (inv_mul_cancel₀ hnorm_ne)
  · ext i j
    simp only [Matrix.mul_apply, rankOneDensity_apply]
    have hfac : ∑ k : ι,
        ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * (v.ofLp i * star (v.ofLp k)) *
        (((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * (v.ofLp k * star (v.ofLp j))) =
        ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖v‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        (v.ofLp i * star (v.ofLp j)) * (∑ k : ι, v.ofLp k * star (v.ofLp k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac, hsum]
    field_simp [hnorm_ne]

/-- Any finite convex combination $\sum_j p_j \rho_j$ of density matrices with probabilities
$p_j \ge 0$ and $\sum_j p_j = 1$ is again a density matrix. -/
theorem isDensityMatrix_sum_smul {α : Type*} [Fintype α]
    {p : α → ℝ} {ρ : α → Matrix ι ι ℂ}
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1)
    (hρ : ∀ j, (ρ j).IsDensityMatrix) :
    (∑ j, (p j : ℂ) • ρ j).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_sum Finset.univ fun j _ ↦
    (hρ j).posSemidef.smul (Complex.zero_le_real.mpr (hp_nonneg j)), ?_⟩
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, smul_eq_mul, (hρ _).trace, mul_one, ← Complex.ofReal_sum, hp_sum,
    Complex.ofReal_one]

/-- A diagonal matrix $\mathrm{diag}(\lambda_1, \dots, \lambda_n)$ with nonnegative real entries
summing to $1$ is a density matrix. -/
theorem isDensityMatrix_diagonal_ofReal [DecidableEq ι] {lam : ι → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    (Matrix.diagonal fun i ↦ (lam i : ℂ)).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Complex.zero_le_real.mpr (hnonneg i), ?_⟩
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]

section SpectralAndExtreme

/-- Spectral diagonalization: every finite-dimensional density matrix $\rho$ can be
unitarily diagonalized as $U \rho U^\dagger = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$ with
$\lambda_i \ge 0$ and $\sum_i \lambda_i = 1$. -/
theorem exists_unitary_conj_diagonal_of_isDensityMatrix [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ∃ (U : Matrix.unitaryGroup ι ℂ) (lam : ι → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
      (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
  have hH : ρ.IsHermitian := hρ.isHermitian
  let U0 : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU0_star : U0ᴴ * U0 = 1 := by
    simpa [U0, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let U : Matrix.unitaryGroup ι ℂ :=
    ⟨U0ᴴ, Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using hU0_star)⟩
  have hspec : ρ = U0 * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * U0ᴴ := by
    have hst := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    simpa [U0, Matrix.star_eq_conjTranspose, Function.comp_def] using hst
  refine ⟨U, hH.eigenvalues, hρ.posSemidef.eigenvalues_nonneg, ?_, ?_⟩
  · have htr : (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))).trace = 1 := by
      calc (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))).trace
          = (U0 * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * U0ᴴ).trace := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU0_star, Matrix.one_mul]
        _ = ρ.trace := by rw [← hspec]
        _ = 1 := hρ.trace
    rw [Matrix.trace_diagonal] at htr
    simpa using congrArg Complex.re htr
  · have hconj : U0ᴴ * ρ * U0 = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
      conv_lhs => rw [hspec]
      calc U0ᴴ * (U0 * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * U0ᴴ) * U0
          = (U0ᴴ * U0) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * (U0ᴴ * U0) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
            rw [hU0_star, Matrix.one_mul, Matrix.mul_one]
    simpa [U] using hconj

private lemma rankOneDensity_eigenvector_of_isPure {ρ : Matrix ι ι ℂ}
    (hρ : IsPureDensityMatrix ρ) :
    ∃ v : EuclideanSpace ℂ ι, ‖v‖ = 1 ∧ ρ = rankOneDensity v := by
  classical
  have hH : ρ.IsHermitian := hρ.isDensityMatrix.isHermitian
  let U0 : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU0_star : U0ᴴ * U0 = 1 := by
    simpa [U0, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU0_mul : U0 * U0ᴴ = 1 := by
    simpa [U0, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec0 : ρ = U0 * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * U0ᴴ := by
    have hst := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    simpa [U0, Matrix.star_eq_conjTranspose, Function.comp_def] using hst
  have hspec : U0ᴴ * ρ * U0 = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
    conv_lhs => rw [hspec0]
    calc U0ᴴ * (U0 * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * U0ᴴ) * U0
        = (U0ᴴ * U0) * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * (U0ᴴ * U0) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
          rw [hU0_star, Matrix.one_mul, Matrix.mul_one]
  have hdiag_idem :
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
        Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) =
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
    calc Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))
        = (U0ᴴ * ρ * U0) * (U0ᴴ * ρ * U0) := by rw [hspec]
      _ = U0ᴴ * ρ * (U0 * U0ᴴ) * ρ * U0 := by simp only [Matrix.mul_assoc]
      _ = U0ᴴ * (ρ * ρ) * U0 := by rw [hU0_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U0ᴴ * ρ * U0 := by rw [hρ.mul_self]
      _ = Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := hspec
  have heig_zero_one : ∀ k : ι, hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := by
    intro k
    have hk := congrArg (fun M : Matrix ι ι ℂ ↦ M k k) hdiag_idem
    rw [Matrix.diagonal_mul_diagonal] at hk
    simp only [Matrix.diagonal_apply_eq] at hk
    have hkr := congrArg Complex.re hk
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hkr
    have hmul : hH.eigenvalues k * (hH.eigenvalues k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsum_one : ∑ k : ι, hH.eigenvalues k = 1 := by
    have htr : (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))).trace = 1 := by
      calc (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))).trace
          = (U0 * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * U0ᴴ).trace := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU0_star, Matrix.one_mul]
        _ = ρ.trace := by rw [← hspec0]
        _ = 1 := hρ.isDensityMatrix.trace
    rw [Matrix.trace_diagonal] at htr
    simpa using congrArg Complex.re htr
  have hex_one : ∃ k₀ : ι, hH.eigenvalues k₀ = 1 := by
    by_contra hno
    push Not at hno
    have hall0 : ∀ k : ι, hH.eigenvalues k = 0 := fun k ↦ (heig_zero_one k).resolve_right (hno k)
    have : ∑ k : ι, hH.eigenvalues k = 0 := Finset.sum_eq_zero fun k _ ↦ hall0 k
    linarith
  obtain ⟨k₀, hk₀⟩ := hex_one
  have hother0 : ∀ k : ι, k ≠ k₀ → hH.eigenvalues k = 0 := by
    intro k hne
    rcases heig_zero_one k with hk0 | hk1
    · exact hk0
    · exfalso
      have hge : hH.eigenvalues k₀ + hH.eigenvalues k ≤ ∑ j : ι, hH.eigenvalues j := by
        have hsub : ({k₀, k} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
          hρ.isDensityMatrix.posSemidef.eigenvalues_nonneg j
        simpa [Finset.sum_pair hne.symm] using hle
      linarith
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ U0 i k₀)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hU0_k0 : (U0ᴴ * U0) k₀ k₀ = 1 := by rw [hU0_star, Matrix.one_apply_eq]
      have hre := congrArg Complex.re hU0_k0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
      have hsum_sq : ∑ i : ι, ‖v.ofLp i‖ ^ 2 =
          ∑ i : ι, ((U0 i k₀).re * (U0 i k₀).re - -(U0 i k₀).im * (U0 i k₀).im) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ‖U0 j k₀‖ ^ 2 = _
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [hsum_sq]
      simpa [sub_neg_eq_add] using hre
    nlinarith [norm_nonneg v]
  refine ⟨v, hv_norm, ?_⟩
  ext i j
  rw [hH.apply_eq_sum_eigenvalues i j]
  rw [Finset.sum_eq_single k₀]
  · simp [rankOneDensity_apply, v, hk₀, U0]
  · intro k _ hkne
    simp [hother0 k hkne]
  · intro hk; exact absurd (Finset.mem_univ k₀) hk

private lemma isPureDensityMatrix_mem_extremePoints {ρ : Matrix ι ι ℂ}
    (hρ : IsPureDensityMatrix ρ) :
    ρ ∈ Set.extremePoints ℝ {σ : Matrix ι ι ℂ | σ.IsDensityMatrix} := by
  classical
  refine ⟨hρ.isDensityMatrix, fun σ₁ hσ₁ σ₂ hσ₂ hopen ↦ ?_⟩
  rw [openSegment_eq_image₂ ℝ σ₁ σ₂] at hopen
  obtain ⟨⟨a, b⟩, ⟨ha, hb, _⟩, hcomb⟩ := hopen
  obtain ⟨v, hv_norm, hv_eq⟩ := rankOneDensity_eigenvector_of_isPure hρ
  have hρ_conj : ∀ σ : Matrix ι ι ℂ, σ.IsDensityMatrix →
      (1 - ρ) * σ * (1 - ρ) = 0 → σ = ρ := by
    intro σ hσ hQσQ
    have hQ_herm : (1 - ρ)ᴴ = 1 - ρ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hρ.isDensityMatrix.isHermitian.eq]
    have hQσ_mul : (1 - ρ) * σ = 0 := by
      obtain ⟨U, lam, hnonneg, _, hdiag⟩ := exists_unitary_conj_diagonal_of_isDensityMatrix hσ
      have hσ_eq : σ = (U : Matrix ι ι ℂ)ᴴ * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
          (U : Matrix ι ι ℂ) := by
        have hU_star : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
        calc σ = ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * σ *
              ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) := by
              rw [hU_star, Matrix.one_mul, Matrix.mul_one]
          _ = (U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * σ * (U : Matrix ι ι ℂ)ᴴ) *
              (U : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
          _ = (U : Matrix ι ι ℂ)ᴴ * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
              (U : Matrix ι ι ℂ) := by rw [hdiag]
      let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ))
      have hD_herm : Dᴴ = D := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [D]
        · simp [D, hij, Ne.symm hij]
      have hD_sq : D * D = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
            ← Complex.ofReal_mul, Real.mul_self_sqrt (hnonneg i)]
        · simp [D, hij]
      let R : Matrix ι ι ℂ := D * (U : Matrix ι ι ℂ)
      have hRR : Rᴴ * R = σ := by
        calc Rᴴ * R = ((U : Matrix ι ι ℂ)ᴴ * Dᴴ) * (D * (U : Matrix ι ι ℂ)) := by
              simp only [R, Matrix.conjTranspose_mul]
          _ = (U : Matrix ι ι ℂ)ᴴ * (D * D) * (U : Matrix ι ι ℂ) := by
              rw [hD_herm]; simp only [Matrix.mul_assoc]
          _ = σ := by rw [hD_sq, ← hσ_eq]
      have hQR_adj : ((1 - ρ) * Rᴴ)ᴴ = R * (1 - ρ) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ_herm]
      have hQR_prod : ((1 - ρ) * Rᴴ) * ((1 - ρ) * Rᴴ)ᴴ = 0 := by
        calc ((1 - ρ) * Rᴴ) * ((1 - ρ) * Rᴴ)ᴴ
            = (1 - ρ) * Rᴴ * (R * (1 - ρ)) := by rw [hQR_adj]
          _ = (1 - ρ) * (Rᴴ * R) * (1 - ρ) := by simp only [Matrix.mul_assoc]
          _ = (1 - ρ) * σ * (1 - ρ) := by rw [hRR]
          _ = 0 := hQσQ
      have hQR : (1 - ρ) * Rᴴ = 0 := by
        ext i j
        have hdiag0 := congrArg (fun M : Matrix ι ι ℂ ↦ M i i) hQR_prod
        rw [Matrix.mul_apply, Matrix.zero_apply] at hdiag0
        have hsum_zero : ∑ k : ι, ‖((1 - ρ) * Rᴴ) i k‖ ^ 2 = 0 := by
          have hre := congrArg Complex.re hdiag0
          simp only [Complex.zero_re, Complex.re_sum, Matrix.conjTranspose_apply,
            Complex.star_def] at hre
          convert hre using 2 with k
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have hj0 := Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _) |>.mp
          hsum_zero j (Finset.mem_univ j)
        rw [sq_eq_zero_iff, norm_eq_zero] at hj0
        exact hj0
      calc (1 - ρ) * σ = (1 - ρ) * (Rᴴ * R) := by rw [hRR]
        _ = ((1 - ρ) * Rᴴ) * R := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hQR, Matrix.zero_mul]
    have hρσ : ρ * σ = σ := by
      have : σ - ρ * σ = 0 := by simpa [sub_mul, one_mul] using hQσ_mul
      exact (sub_eq_zero.mp this).symm
    have hσρ : σ * ρ = σ := by
      have h := congrArg Matrix.conjTranspose hρσ
      simpa [Matrix.conjTranspose_mul, hσ.isHermitian.eq, hρ.isDensityMatrix.isHermitian.eq]
        using h
    have hρσρ : ρ * σ * ρ = σ := by rw [hρσ, hσρ]
    have hrank : ∀ X : Matrix ι ι ℂ,
        ρ * X * ρ = (∑ i, ∑ j, star (v.ofLp i) * X i j * v.ofLp j) • ρ := by
      intro X
      ext p q
      simp only [hv_eq, rankOneDensity_apply, hv_norm, one_pow, Complex.ofReal_one, inv_one,
        one_mul, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      calc ∑ k, (∑ l, v.ofLp p * star (v.ofLp l) * X l k) * (v.ofLp k * star (v.ofLp q))
          = ∑ k, ∑ l, v.ofLp p * star (v.ofLp l) * X l k * v.ofLp k * star (v.ofLp q) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = (∑ l, ∑ k, star (v.ofLp l) * X l k * v.ofLp k) * (v.ofLp p * star (v.ofLp q)) := by
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hscalar := hρσρ.symm.trans (hrank σ)
    have htr := congrArg Matrix.trace hscalar
    rw [Matrix.trace_smul, hσ.trace, hρ.isDensityMatrix.trace, smul_eq_mul, mul_one] at htr
    rw [hscalar, ← htr, one_smul]
  have htr_zero : ((1 - ρ) * ρ * (1 - ρ)).trace = 0 := by
    have hzero : (1 - ρ) * ρ * (1 - ρ) = 0 := by
      rw [sub_mul, one_mul, hρ.mul_self, sub_self, zero_mul]
    rw [hzero, Matrix.trace_zero]
  have hcomb_mat : (1 - ρ) * ρ * (1 - ρ) =
      (a : ℂ) • ((1 - ρ) * σ₁ * (1 - ρ)) + (b : ℂ) • ((1 - ρ) * σ₂ * (1 - ρ)) := by
    have hc : a • σ₁ + b • σ₂ = ρ := hcomb
    have hc' : (a : ℂ) • σ₁ + (b : ℂ) • σ₂ = ρ := by
      simpa [Complex.real_smul] using hc
    rw [← hc']
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hQ_herm : (1 - ρ)ᴴ = 1 - ρ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hρ.isDensityMatrix.isHermitian.eq]
  have hP1 : ((1 - ρ) * σ₁ * (1 - ρ)).PosSemidef := by
    rw [show (1 - ρ) * σ₁ * (1 - ρ) = (1 - ρ) * σ₁ * (1 - ρ)ᴴ by rw [hQ_herm]]
    exact hσ₁.posSemidef.mul_mul_conjTranspose_same (1 - ρ)
  have hP2 : ((1 - ρ) * σ₂ * (1 - ρ)).PosSemidef := by
    rw [show (1 - ρ) * σ₂ * (1 - ρ) = (1 - ρ) * σ₂ * (1 - ρ)ᴴ by rw [hQ_herm]]
    exact hσ₂.posSemidef.mul_mul_conjTranspose_same (1 - ρ)
  have htr12 : a * RCLike.re ((1 - ρ) * σ₁ * (1 - ρ)).trace +
      b * RCLike.re ((1 - ρ) * σ₂ * (1 - ρ)).trace = 0 := by
    have htrc := congrArg Matrix.trace hcomb_mat
    rw [htr_zero, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul] at htrc
    have hre := congrArg Complex.re htrc
    simpa using hre.symm
  have htr_nonneg1 : 0 ≤ RCLike.re ((1 - ρ) * σ₁ * (1 - ρ)).trace := by
    rw [hP1.1.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using hP1.eigenvalues_nonneg i
  have htr_nonneg2 : 0 ≤ RCLike.re ((1 - ρ) * σ₂ * (1 - ρ)).trace := by
    rw [hP2.1.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using hP2.eigenvalues_nonneg i
  have ha_zero : RCLike.re ((1 - ρ) * σ₁ * (1 - ρ)).trace = 0 := by nlinarith
  have hQ1 : (1 - ρ) * σ₁ * (1 - ρ) = 0 := hP1.re_trace_eq_zero_iff.mp ha_zero
  exact hρ_conj σ₁ hσ₁ hQ1

private lemma isPureDensityMatrix_of_mem_extremePoints {ρ : Matrix ι ι ℂ}
    (hex : ρ ∈ Set.extremePoints ℝ {σ : Matrix ι ι ℂ | σ.IsDensityMatrix}) :
    IsPureDensityMatrix ρ := by
  classical
  have hρ : ρ.IsDensityMatrix := hex.1
  have hH : ρ.IsHermitian := hρ.isHermitian
  let U0 : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU0_star : U0ᴴ * U0 = 1 := by
    simpa [U0, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let P : ι → Matrix ι ι ℂ := fun k ↦
    rankOneDensity (WithLp.toLp 2 fun i ↦ U0 i k)
  have hP_pure : ∀ k, IsPureDensityMatrix (P k) := fun k ↦ by
    refine isPureDensityMatrix_rankOne ?_
    intro hv0
    have hU0_k : (U0ᴴ * U0) k k = 1 := by rw [hU0_star, Matrix.one_apply_eq]
    have hv_entry : ∀ i, U0 i k = 0 := fun i ↦
      congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i) hv0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hv_entry] at hU0_k
  have hP_norm : ∀ k, ‖(WithLp.toLp 2 fun i ↦ U0 i k : EuclideanSpace ℂ ι)‖ = 1 := fun k ↦ by
    have hsq : ‖(WithLp.toLp 2 fun i ↦ U0 i k : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hU0_k : (U0ᴴ * U0) k k = 1 := by rw [hU0_star, Matrix.one_apply_eq]
      have hre := congrArg Complex.re hU0_k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (by simpa [sub_neg_eq_add] using hre)
      change ‖U0 j k‖ ^ 2 = _
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [norm_nonneg (WithLp.toLp 2 fun i ↦ U0 i k : EuclideanSpace ℂ ι)]
  have hdecomp : ρ = ∑ k : ι, (hH.eigenvalues k : ℂ) • P k := by
    ext i j
    rw [hH.apply_eq_sum_eigenvalues i j]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, P, rankOneDensity_apply,
      hP_norm, one_pow, Complex.ofReal_one, inv_one, one_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc]
    rfl
  have hsum_eig : ∑ k : ι, hH.eigenvalues k = 1 := by
    have htr := congrArg Matrix.trace hdecomp
    rw [hρ.trace, Matrix.trace_sum] at htr
    simp_rw [Matrix.trace_smul, smul_eq_mul, (hP_pure _).isDensityMatrix.trace, mul_one] at htr
    simpa using (congrArg Complex.re htr).symm
  have hnonneg : ∀ k, 0 ≤ hH.eigenvalues k := hρ.posSemidef.eigenvalues_nonneg
  have hex_pos : ∃ k₀ : ι, 0 < hH.eigenvalues k₀ := by
    by_contra hno
    push Not at hno
    have hall0 : ∀ k, hH.eigenvalues k = 0 := fun k ↦ le_antisymm (hno k) (hnonneg k)
    have : ∑ k : ι, hH.eigenvalues k = 0 := Finset.sum_eq_zero fun k _ ↦ hall0 k
    linarith
  obtain ⟨k₀, hk₀_pos⟩ := hex_pos
  have hk₀_le : hH.eigenvalues k₀ ≤ 1 := by
    have hle : hH.eigenvalues k₀ ≤ ∑ k : ι, hH.eigenvalues k :=
      Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ k₀)
    linarith
  rcases hk₀_le.eq_or_lt with hk₀_eq | hk₀_lt
  · have hother0 : ∀ k, k ≠ k₀ → hH.eigenvalues k = 0 := by
      intro k hkne
      have hle : hH.eigenvalues k₀ + hH.eigenvalues k ≤ ∑ j : ι, hH.eigenvalues j := by
        have hs := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({k₀, k} : Finset ι)) fun j _ _ ↦ hnonneg j
        rwa [Finset.sum_pair hkne.symm] at hs
      linarith [hnonneg k]
    have hρ_eq : ρ = P k₀ := by
      rw [hdecomp, Finset.sum_eq_single k₀]
      · simp [hk₀_eq]
      · intro k _ hkne; simp [hother0 k hkne]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    rw [hρ_eq]
    exact hP_pure k₀
  · let a : ℝ := hH.eigenvalues k₀
    let b : ℝ := 1 - a
    have hb_pos : 0 < b := sub_pos.mpr hk₀_lt
    let σ₂ : Matrix ι ι ℂ := (b⁻¹ : ℂ) • ∑ k ∈ Finset.univ.erase k₀, (hH.eigenvalues k : ℂ) • P k
    have hσ₂_dm : σ₂.IsDensityMatrix := by
      have hsum_er : ∑ k ∈ Finset.univ.erase k₀, hH.eigenvalues k = b := by
        have := Finset.add_sum_erase Finset.univ hH.eigenvalues (Finset.mem_univ k₀)
        linarith
      have hσ₂_eq : σ₂ = ∑ k : ι,
          ((if k = k₀ then (0 : ℝ) else b⁻¹ * hH.eigenvalues k : ℝ) : ℂ) • P k := by
        simp only [σ₂, Finset.smul_sum, smul_smul]
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        simp only [↓reduceIte, Complex.ofReal_zero, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
        simp [hne, Complex.ofReal_mul, Complex.ofReal_inv]
      rw [hσ₂_eq]
      refine isDensityMatrix_sum_smul (fun k ↦ ?_) ?_ (fun k ↦ (hP_pure k).isDensityMatrix)
      · split_ifs
        · exact le_rfl
        · exact mul_nonneg (inv_nonneg.mpr hb_pos.le) (hnonneg k)
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        simp only [↓reduceIte, zero_add]
        have hsum_er2 : ∑ k ∈ Finset.univ.erase k₀, (if k = k₀ then 0 else b⁻¹ * hH.eigenvalues k) =
            b⁻¹ * ∑ k ∈ Finset.univ.erase k₀, hH.eigenvalues k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          simp [(Finset.mem_erase.mp hk).1]
        rw [hsum_er2, hsum_er, inv_mul_cancel₀ hb_pos.ne']
    have hopen : ρ ∈ openSegment ℝ (P k₀) σ₂ := by
      rw [openSegment_eq_image₂]
      refine ⟨(a, b), ⟨hk₀_pos, hb_pos, by ring⟩, ?_⟩
      have hdecomp2 : ρ = (a : ℂ) • P k₀ + (b : ℂ) • σ₂ := by
        rw [hdecomp, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        congr 1
        simp only [σ₂, smul_smul]
        have hbc : (b : ℂ) * (b : ℂ)⁻¹ = 1 :=
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb_pos.ne')
        rw [hbc, one_smul]
      simpa [Complex.real_smul] using hdecomp2.symm
    have hPk₀_eq := hex.2 (hP_pure k₀).isDensityMatrix hσ₂_dm hopen
    rw [← hPk₀_eq]
    exact hP_pure k₀

/-- Pure density matrices are precisely the extreme points of the convex set of density
matrices. -/
theorem isPureDensityMatrix_iff_mem_extremePoints (ρ : Matrix ι ι ℂ) :
    IsPureDensityMatrix ρ ↔ ρ ∈ Set.extremePoints ℝ {σ : Matrix ι ι ℂ | σ.IsDensityMatrix} := by
  classical
  exact ⟨fun hρ ↦ isPureDensityMatrix_mem_extremePoints hρ,
    fun hex ↦ isPureDensityMatrix_of_mem_extremePoints hex⟩

/-- Any strict convex combination $a \rho_1 + b \rho_2$ ($0 < a, b$, $a + b = 1$) of two distinct
density matrices $\rho_1 \ne \rho_2$ is a mixed density matrix satisfying $\rho^2 \ne \rho$. -/
theorem not_isPureDensityMatrix_openSegment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {ρ₁ ρ₂ : Matrix ι ι ℂ} (hρ₁ : ρ₁.IsDensityMatrix) (hρ₂ : ρ₂.IsDensityMatrix)
    (hne : ρ₁ ≠ ρ₂) :
    let ρ : Matrix ι ι ℂ := (a : ℂ) • ρ₁ + (b : ℂ) • ρ₂
    ρ.IsDensityMatrix ∧ ρ * ρ ≠ ρ := by
  have hdm : ((a : ℂ) • ρ₁ + (b : ℂ) • ρ₂).IsDensityMatrix := by
    have hconv := Matrix.convex_setOf_isDensityMatrix hρ₁ hρ₂ ha.le hb.le hab
    simpa [Complex.real_smul] using hconv
  refine ⟨hdm, fun hmul ↦ hne ?_⟩
  have hex := (isPureDensityMatrix_iff_mem_extremePoints _).mp ⟨hdm, hmul⟩
  have hopen : (a : ℂ) • ρ₁ + (b : ℂ) • ρ₂ ∈ openSegment ℝ ρ₁ ρ₂ := by
    rw [openSegment_eq_image₂]
    refine ⟨(a, b), ⟨ha, hb, hab⟩, ?_⟩
    simp
  have h1 : ρ₁ = (a : ℂ) • ρ₁ + (b : ℂ) • ρ₂ := hex.2 hρ₁ hρ₂ hopen
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hdiff : (b : ℂ) • (ρ₁ - ρ₂) = 0 := by
    have h1a : (1 : ℂ) - (a : ℂ) = (b : ℂ) := by exact_mod_cast (eq_sub_of_add_eq' hab).symm
    calc (b : ℂ) • (ρ₁ - ρ₂)
        = ((1 : ℂ) - (a : ℂ)) • ρ₁ - (b : ℂ) • ρ₂ := by rw [h1a, smul_sub]
      _ = ρ₁ - ((a : ℂ) • ρ₁ + (b : ℂ) • ρ₂) := by rw [sub_smul, one_smul]; abel
      _ = 0 := sub_eq_zero.mpr h1
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hb0)

end SpectralAndExtreme

section BipartitePartialTrace

variable {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]

/-- Bipartite partial-trace purity vs. separability: for a normalized bipartite state
$\psi_{AB} \in \mathcal{H}_A \otimes \mathcal{H}_B$, the reduced density matrix
$\rho_A = \mathrm{Tr}_B[\rho_{\psi_{AB}}]$ is pure if and only if $\psi_{AB}$ is a product state
$\mathbf{v}_A \otimes \mathbf{v}_B$. -/
theorem isPureDensityMatrix_partialTraceRight_rankOne_iff
    {ψ : EuclideanSpace ℂ (ιA × ιB)} (hψ : ‖ψ‖ = 1) :
    IsPureDensityMatrix (Matrix.partialTraceRight (rankOneDensity ψ)) ↔
      ∃ (vA : EuclideanSpace ℂ ιA) (vB : EuclideanSpace ℂ ιB),
        ∀ i j, ψ.ofLp (i, j) = vA.ofLp i * vB.ofLp j := by
  classical
  let Ψ : Matrix ιA ιB ℂ := Matrix.of fun i j ↦ ψ.ofLp (i, j)
  have hρA_eq : Matrix.partialTraceRight (rankOneDensity ψ) = Ψ * Ψᴴ := by
    ext i₁ i₂
    simp only [Matrix.partialTraceRight_apply, rankOneDensity_apply, hψ, one_pow,
      Complex.ofReal_one, inv_one, one_mul, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Ψ]
  constructor
  · intro hpure
    obtain ⟨vA, hvA_norm, hvA_eq⟩ := rankOneDensity_eigenvector_of_isPure hpure
    have hρA_psd : (Matrix.partialTraceRight (rankOneDensity ψ)).PosSemidef :=
      hpure.isDensityMatrix.posSemidef
    let Q : Matrix ιA ιA ℂ := 1 - Matrix.partialTraceRight (rankOneDensity ψ)
    have hQ_herm : Qᴴ = Q := by
      simp [Q, Matrix.conjTranspose_sub, hρA_psd.isHermitian.eq]
    have hQΨ_prod : (Q * Ψ) * (Q * Ψ)ᴴ = 0 := by
      calc (Q * Ψ) * (Q * Ψ)ᴴ
          = Q * (Ψ * Ψᴴ) * Qᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = Q * Matrix.partialTraceRight (rankOneDensity ψ) * Q := by rw [← hρA_eq, hQ_herm]
        _ = (1 - Matrix.partialTraceRight (rankOneDensity ψ)) *
              Matrix.partialTraceRight (rankOneDensity ψ) * Q := rfl
        _ = 0 := by
            rw [sub_mul, one_mul, hpure.mul_self, sub_self, zero_mul]
    have hQΨ : Q * Ψ = 0 := by
      ext i j
      have hdiag := congrArg (fun M : Matrix ιA ιA ℂ ↦ M i i) hQΨ_prod
      rw [Matrix.mul_apply, Matrix.zero_apply] at hdiag
      have hsum_zero : ∑ k : ιB, ‖(Q * Ψ) i k‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re hdiag
        simp only [Complex.zero_re, Complex.re_sum, Matrix.conjTranspose_apply,
          Complex.star_def] at hre
        convert hre using 2 with k
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hj0 := Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _) |>.mp
        hsum_zero j (Finset.mem_univ j)
      rw [sq_eq_zero_iff, norm_eq_zero] at hj0
      exact hj0
    have hΨ_proj : Ψ = rankOneDensity vA * Ψ := by
      have h1 : Ψ - Matrix.partialTraceRight (rankOneDensity ψ) * Ψ = 0 := by
        change (1 - Matrix.partialTraceRight (rankOneDensity ψ)) * Ψ = 0 at hQΨ
        rwa [Matrix.sub_mul, Matrix.one_mul] at hQΨ
      rw [← hvA_eq]
      exact sub_eq_zero.mp h1
    let vB : EuclideanSpace ℂ ιB := WithLp.toLp 2 fun j ↦ ∑ a : ιA, star (vA.ofLp a) * ψ.ofLp (a, j)
    refine ⟨vA, vB, fun i j ↦ ?_⟩
    have hij := congrArg (fun M : Matrix ιA ιB ℂ ↦ M i j) hΨ_proj
    simp only [Ψ, Matrix.of_apply, Matrix.mul_apply, rankOneDensity_apply, hvA_norm, one_pow,
      Complex.ofReal_one, inv_one, one_mul, vB] at hij ⊢
    rw [hij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  · rintro ⟨vA, vB, hsep⟩
    have hv_norm_sq : ((‖vA‖ ^ 2 : ℝ) : ℂ) * ((‖vB‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have hsum_ψ : ∑ p : ιA × ιB, ‖ψ.ofLp p‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq ψ, hψ, one_pow]
      have hsumA : ∑ i : ιA, ‖vA.ofLp i‖ ^ 2 = ‖vA‖ ^ 2 := (EuclideanSpace.norm_sq_eq vA).symm
      have hsumB : ∑ j : ιB, ‖vB.ofLp j‖ ^ 2 = ‖vB‖ ^ 2 := (EuclideanSpace.norm_sq_eq vB).symm
      have hreal : ‖vA‖ ^ 2 * ‖vB‖ ^ 2 = 1 := by
        rw [← hsumA, ← hsumB, Finset.sum_mul]
        simp_rw [Finset.mul_sum, ← mul_pow, ← norm_mul, ← hsep]
        rw [← Fintype.sum_prod_type', hsum_ψ]
      exact_mod_cast hreal
    have hvA_ne : vA ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at hv_norm_sq
      simp at hv_norm_sq
    have hsumB_star : ∑ k : ιB, vB.ofLp k * star (vB.ofLp k) = ((‖vB‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hρA_rank : Matrix.partialTraceRight (rankOneDensity ψ) = rankOneDensity vA := by
      rw [hρA_eq]
      ext i₁ i₂
      simp only [Ψ, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, hsep, star_mul',
        rankOneDensity_apply]
      have hfac : ∑ k : ιB, (vA.ofLp i₁ * vB.ofLp k) * (star (vA.ofLp i₂) * star (vB.ofLp k)) =
          (vA.ofLp i₁ * star (vA.ofLp i₂)) * ∑ k : ιB, vB.ofLp k * star (vB.ofLp k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfac, hsumB_star]
      have hinv : ((‖vB‖ ^ 2 : ℝ) : ℂ) = ((‖vA‖ ^ 2 : ℝ) : ℂ)⁻¹ :=
        eq_inv_of_mul_eq_one_right hv_norm_sq
      rw [hinv, mul_comm]
    rw [hρA_rank]
    exact isPureDensityMatrix_rankOne hvA_ne

end BipartitePartialTrace

end PureAndMixedStates

section DynamicsAndChannels

variable {ι : Type*} [Fintype ι]

/-- Closed quantum evolution $\rho \mapsto U \rho U^\dagger$ by a unitary matrix $U \in U(n)$. -/
def unitaryEvolution [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ

/-- Definitional expansion of `unitaryEvolution`. -/
theorem unitaryEvolution_def [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    unitaryEvolution U ρ = (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ := by rfl

/-- Closed unitary evolution preserves density matrices. -/
theorem isDensityMatrix_unitaryEvolution [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) : (unitaryEvolution U ρ).IsDensityMatrix := by
  have hU_star : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  exact hρ.conj_of_conjTranspose_mul_self hU_star

/-- Closed unitary evolution preserves purity of density matrices. -/
theorem isPureDensityMatrix_unitaryEvolution [DecidableEq ι] (U : Matrix.unitaryGroup ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : IsPureDensityMatrix ρ) :
    IsPureDensityMatrix (unitaryEvolution U ρ) := by
  have hU_star : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  refine ⟨isDensityMatrix_unitaryEvolution U hρ.isDensityMatrix, ?_⟩
  rw [unitaryEvolution_def]
  calc ((U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ) *
          ((U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ)
      = (U : Matrix ι ι ℂ) * ρ * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * ρ *
          (U : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix ι ι ℂ) * (ρ * ρ) * (U : Matrix ι ι ℂ)ᴴ := by
        rw [hU_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ := by rw [hρ.mul_self]

/-- For any Hermitian Hamiltonian $H$ and real parameter $t$, $U(t) = \exp(-i t H)$ belongs to
the unitary group $U(n)$. -/
theorem exp_neg_I_smul_mem_unitaryGroup [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    simp
  rw [hstar]
  have hcomm : Commute ((-Complex.I * (t : ℂ)) • H) ((Complex.I * (t : ℂ)) • H) := by
    simp [Commute, SemiconjBy, smul_smul, mul_comm]
  open scoped Matrix.Norms.L2Operator in
  rw [← Matrix.exp_add_of_commute _ _ hcomm]
  simp

/-- The finite-dimensional Gorini–Kossakowski–Sudarshan–Lindblad (GKLS) generator
$\mathbf{L}(\rho) = -i [H, \rho] - \frac{1}{2} \sum_j \{V_j^\dagger V_j, \rho\} +
\sum_j V_j \rho V_j^\dagger$. -/
def gklsGenerator {α : Type*} [Fintype α]
    (H : Matrix ι ι ℂ) (V : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (-Complex.I) • (H * ρ - ρ * H) -
    ((2 : ℂ)⁻¹) • ∑ j : α, ((V j)ᴴ * V j * ρ + ρ * ((V j)ᴴ * V j)) +
    ∑ j : α, V j * ρ * (V j)ᴴ

/-- Definitional expansion of `gklsGenerator`. -/
theorem gklsGenerator_def {α : Type*} [Fintype α]
    (H : Matrix ι ι ℂ) (V : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    gklsGenerator H V ρ =
      (-Complex.I) • (H * ρ - ρ * H) -
        ((2 : ℂ)⁻¹) • ∑ j : α, ((V j)ᴴ * V j * ρ + ρ * ((V j)ᴴ * V j)) +
        ∑ j : α, V j * ρ * (V j)ᴴ := by rfl

/-- The GKLS generator is trace-annihilating: $\mathrm{Tr}(\mathbf{L}(\rho)) = 0$. -/
theorem trace_gklsGenerator {α : Type*} [Fintype α]
    (H : Matrix ι ι ℂ) (V : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (gklsGenerator H V ρ).trace = 0 := by
  rw [gklsGenerator_def, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H ρ, sub_self, smul_zero,
    zero_sub, Matrix.trace_sum, Matrix.trace_sum]
  have hsum :
      ∑ j : α, ((V j)ᴴ * V j * ρ + ρ * ((V j)ᴴ * V j)).trace =
        (2 : ℂ) * ∑ j : α, (V j * ρ * (V j)ᴴ).trace := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.trace_add, Matrix.trace_mul_comm ρ ((V j)ᴴ * V j), ← two_mul]
    congr 1
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm (V j)ᴴ (V j * ρ), Matrix.mul_assoc]
  rw [hsum, smul_eq_mul]
  ring

/-- The GKLS generator is covariant under unitary conjugation:
$\mathbf{L}_{U H U^\dagger, U V U^\dagger}(U \rho U^\dagger) =
U \mathbf{L}_{H, V}(\rho) U^\dagger$. -/
theorem gklsGenerator_unitary_conj [DecidableEq ι] {α : Type*} [Fintype α]
    (U : Matrix.unitaryGroup ι ℂ) (H : Matrix ι ι ℂ) (V : α → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) :
    gklsGenerator ((U : Matrix ι ι ℂ) * H * (U : Matrix ι ι ℂ)ᴴ)
      (fun j ↦ (U : Matrix ι ι ℂ) * V j * (U : Matrix ι ι ℂ)ᴴ)
      ((U : Matrix ι ι ℂ) * ρ * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * gklsGenerator H V ρ * (U : Matrix ι ι ℂ)ᴴ := by
  have hU_star : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hconj_mul : ∀ A B : Matrix ι ι ℂ,
      ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) *
        ((U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)ᴴ) =
        (U : Matrix ι ι ℂ) * (A * B) * (U : Matrix ι ι ℂ)ᴴ := fun A B ↦ by
    calc ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) *
            ((U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)ᴴ)
        = (U : Matrix ι ι ℂ) * A * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * B *
            (U : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * (A * B) * (U : Matrix ι ι ℂ)ᴴ := by
          rw [hU_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hconj_adj : ∀ A : Matrix ι ι ℂ,
      ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)ᴴ =
        (U : Matrix ι ι ℂ) * Aᴴ * (U : Matrix ι ι ℂ)ᴴ := fun A ↦ by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [gklsGenerator_def, gklsGenerator_def]
  simp_rw [hconj_adj, hconj_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

/-- Setting the Hamiltonian to $0$ yields the purely dissipative GKLS generator. -/
theorem gklsGenerator_zero_hamiltonian {α : Type*} [Fintype α]
    (V : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    gklsGenerator (0 : Matrix ι ι ℂ) V ρ =
      -((2 : ℂ)⁻¹) • ∑ j : α, ((V j)ᴴ * V j * ρ + ρ * ((V j)ᴴ * V j)) +
        ∑ j : α, V j * ρ * (V j)ᴴ := by
  simp [gklsGenerator_def]

/-- The Kraus operator channel $\mathcal{E}_K(\rho) = \sum_\alpha K_\alpha \rho K_\alpha^\dagger$
associated to a finite family of Kraus matrices $K : \alpha \to M_n(\mathbb{C})$. -/
def krausChannel {α : Type*} [Fintype α]
    (K : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ a : α, K a * ρ * (K a)ᴴ

/-- Definitional expansion of `krausChannel`. -/
theorem krausChannel_def {α : Type*} [Fintype α]
    (K : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    krausChannel K ρ = ∑ a : α, K a * ρ * (K a)ᴴ := by rfl

/-- Evaluation of `krausChannel` as a bundled $\mathbb{C}$-linear map. -/
def krausChannelLin {α : Type*} [Fintype α]
    (K : α → Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := krausChannel K
  map_add' ρ₁ ρ₂ := by
    simp only [krausChannel_def, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [krausChannel_def, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply,
      Finset.smul_sum]

/-- Evaluation identity for `krausChannelLin`. -/
@[simp, grind =]
theorem krausChannelLin_apply {α : Type*} [Fintype α]
    (K : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    krausChannelLin K ρ = krausChannel K ρ := by rfl

/-- Any Kraus channel packaged as a bundled `CompletelyPositiveMap`
(`CStarMatrix ι ι ℂ →CP CStarMatrix ι ι ℂ`) via `CStarMatrix.krausMap`. -/
def krausCStarMap {α : Type*} [Fintype α] (K : α → Matrix ι ι ℂ) :
    CStarMatrix ι ι ℂ →CP CStarMatrix ι ι ℂ :=
  CStarMatrix.krausMap (fun a ↦ CStarMatrix.ofMatrix (K a)ᴴ)

/-- Evaluation of `krausCStarMap` equals `krausChannel`. -/
@[simp, grind =]
theorem krausCStarMap_apply {α : Type*} [Fintype α]
    (K : α → Matrix ι ι ℂ) (ρ : CStarMatrix ι ι ℂ) :
    CStarMatrix.ofMatrix.symm (krausCStarMap K ρ) =
      krausChannel K (CStarMatrix.ofMatrix.symm ρ) := by
  simp only [krausCStarMap, CStarMatrix.krausMap_apply, krausChannel_def]
  ext i j
  change (∑ a : α, (CStarMatrix.ofMatrix (K a)ᴴ).conjTranspose * ρ *
      CStarMatrix.ofMatrix (K a)ᴴ) i j =
    (∑ a : α, K a * CStarMatrix.ofMatrix.symm ρ * (K a)ᴴ) i j
  simp only [CStarMatrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [CStarMatrix.mul_apply, Matrix.mul_apply, CStarMatrix.conjTranspose_apply,
    Matrix.conjTranspose_apply]

/-- Every Kraus channel preserves positive semidefiniteness. -/
theorem posSemidef_krausChannel {α : Type*} [Fintype α]
    (K : α → Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (krausChannel K ρ).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun a _ ↦ hρ.mul_mul_conjTranspose_same (K a)

/-- Complete positivity on arbitrary finite extensions $\mathcal{H}_A \otimes \mathcal{H}_B$:
for every finite index type $\beta$, the extended map $\mathcal{E}_K \otimes \mathrm{id}_\beta$
sends every positive semidefinite matrix $M \in M_{\iota \times \beta}(\mathbb{C})$ to a
positive semidefinite matrix. -/
theorem posSemidef_krausChannel_kronecker {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (K : α → Matrix ι ι ℂ) {M : Matrix (ι × β) (ι × β) ℂ} (hM : M.PosSemidef) :
    (∑ a : α, (K a ⊗ₖ (1 : Matrix β β ℂ)) * M * (K a ⊗ₖ (1 : Matrix β β ℂ))ᴴ).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun a _ ↦
    hM.mul_mul_conjTranspose_same (K a ⊗ₖ (1 : Matrix β β ℂ))

/-- Under the trace-preserving completeness relation $\sum_\alpha K_\alpha^\dagger K_\alpha = I$,
the Kraus channel preserves trace: $\mathrm{Tr}(\mathcal{E}_K(\rho)) = \mathrm{Tr}(\rho)$. -/
theorem trace_krausChannel_eq_trace [DecidableEq ι] {α : Type*} [Fintype α]
    {K : α → Matrix ι ι ℂ} (hK : ∑ a : α, (K a)ᴴ * K a = 1) (ρ : Matrix ι ι ℂ) :
    (krausChannel K ρ).trace = ρ.trace := by
  rw [krausChannel_def, Matrix.trace_sum]
  have hterm : ∀ a : α, (K a * ρ * (K a)ᴴ).trace = ((K a)ᴴ * K a * ρ).trace := fun a ↦ by
    rw [Matrix.trace_mul_comm (K a * ρ) (K a)ᴴ, Matrix.mul_assoc]
  simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

/-- Under the unitality condition $\sum_\alpha K_\alpha K_\alpha^\dagger = I$, the Kraus channel
preserves the identity matrix: $\mathcal{E}_K(I) = I$. -/
theorem krausChannel_one_eq_one [DecidableEq ι] {α : Type*} [Fintype α]
    {K : α → Matrix ι ι ℂ} (hK : ∑ a : α, K a * (K a)ᴴ = 1) :
    krausChannel K 1 = 1 := by
  simpa [krausChannel_def] using hK

/-- A trace-preserving Kraus channel ($\sum_\alpha K_\alpha^\dagger K_\alpha = I$) maps density
matrices to density matrices. -/
theorem isDensityMatrix_krausChannel [DecidableEq ι] {α : Type*} [Fintype α]
    {K : α → Matrix ι ι ℂ} (hK : ∑ a : α, (K a)ᴴ * K a = 1)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (krausChannel K ρ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨posSemidef_krausChannel K hρ.posSemidef,
    (trace_krausChannel_eq_trace hK ρ).trans hρ.trace⟩

/-- Counterexample showing that the unitality condition $\sum_\alpha K_\alpha K_\alpha^\dagger = I$
alone does not imply $\mathrm{Tr}(\mathcal{E}_K(\rho)) = 1$ for a diagonal density matrix $\rho$
on $\mathbb{C}^2$. -/
theorem exists_kraus_sum_mul_conjTranspose_eq_one_trace_ne_one :
    ∃ (K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ),
      ρ.IsDensityMatrix ∧ (∑ a : Fin 2, K a * (K a)ᴴ = 1) ∧
        (krausChannel K ρ).trace ≠ 1 := by
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun a ↦ Matrix.single a 0 (1 : ℂ)
  let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  refine ⟨K, ρ, ?_, ?_, ?_⟩
  · exact isDensityMatrix_diagonal_ofReal (fun i ↦ by fin_cases i <;> norm_num [lam])
      (by simp [lam])
  · ext i j
    simp only [Matrix.sum_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      K, Matrix.single_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  · have htr : (krausChannel K ρ).trace = 2 := by
      simp only [krausChannel_def, Matrix.trace, Matrix.diag, Matrix.sum_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.conjTranspose_apply, K, ρ, lam, Matrix.single_apply,
        Matrix.diagonal_apply]
      norm_num
    rw [htr]
    norm_num

end DynamicsAndChannels

end Papers.arxiv_2102_00506
