module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congzhou M Sha, Nikolay V Dokholyan,
   "Simple exponential acceleration of the power iteration algorithm", arXiv:2109.10884 (v1),
   https://arxiv.org/abs/2109.10884. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2109_10884.ExponentialAcceleration

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Multi-Eigenpair Spectral Synthesis, Complexity Speedup, and Non-Vacuity Witnesses

This module synthesizes iterative Hermitian rank-one deflation with standard and exponentially
accelerated power iteration to extract multiple dominant eigenpairs across every deflation stage,
establishes logarithmic iteration bounds and exponential asymptotic arithmetic speedup, and
verifies joint hypothesis inhabitation across all deflation stages on a non-diagonal $3 \times 3$
real symmetric positive-definite benchmark matrix, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_10884.hermitianDeflationStage`,
  `Papers.arxiv_2109_10884.hermitian_deflation_stage_convergence`, and
  `Papers.arxiv_2109_10884.posSemidef_deflation_stage_convergence`: stage-$i$ deflated Hermitian
  matrix and end-to-end multi-eigenpair Rayleigh, projector, and stopping-criterion convergence at
  every deflation stage over $\mathbb{R}$ and $\mathbb{C}$.
* `Papers.arxiv_2109_10884.powerIterScalarMuls`,
  `Papers.arxiv_2109_10884.expPowerIterScalarMuls`,
  `Papers.arxiv_2109_10884.pow_two_pow_le_of_pow_le`,
  `Papers.arxiv_2109_10884.pow_two_pow_le_of_log_le`,
  `Papers.arxiv_2109_10884.expPowerIterScalarMuls_lt_powerIterScalarMuls_iff`,
  `Papers.arxiv_2109_10884.expPowerIterScalarMuls_benchmark_100`, and
  `Papers.arxiv_2109_10884.tendsto_expPowerIterScalarMuls_div_powerIterScalarMuls`: logarithmic
  squaring step bounds, exact scalar-multiplication crossover, $n = 100$ benchmark comparison, and
  asymptotic $O(n^3 j + n^2) / (n^2 2^j) \to 0$ speedup.
* `Papers.arxiv_2109_10884.benchmarkOrthog3`, `Papers.arxiv_2109_10884.benchmarkOrthog3Unit`,
  `Papers.arxiv_2109_10884.benchmarkDiag3`, `Papers.arxiv_2109_10884.benchmarkSymmMatrix3`,
  `Papers.arxiv_2109_10884.benchmarkInit3`,
  `Papers.arxiv_2109_10884.benchmarkSymmMatrix3_joint_nonvacuity`, and
  `Papers.arxiv_2109_10884.benchmarkSymmMatrix3_inhabits_deflation_stage_convergence`:
  non-diagonal $3 \times 3$ real symmetric positive-definite matrix with spectrum $\{6, 3, 1\}$
  inhabiting every hypothesis and conclusion of multi-stage Hermitian and positive-semidefinite
  deflation across all three stages $s = 0, 1, 2$.

## Source correspondence

* `arXiv:2109.10884v1`, Section 2.1, Algorithm 4 (``, `sd_xxx21.tex` lines 105–133)
  and Section 4 (`sd_xxx21.tex` line 196): `hermitianDeflationStage`,
  `hermitian_deflation_stage_convergence`, `posSemidef_deflation_stage_convergence`,
  `benchmarkSymmMatrix3_joint_nonvacuity`, and
  `benchmarkSymmMatrix3_inhabits_deflation_stage_convergence`.
* `arXiv:2109.10884v1`, Section 3 (`sd_xxx21.tex` line 137, $n = 100$ and $\le 20$ iterations) and
  Section 4 (`sd_xxx21.tex` line 194, $O(n^3 \lg k)$ vs. $O(n^2 k)$ time and $O(\lg k)$ steps):
  `powerIterScalarMuls`, `expPowerIterScalarMuls`, `pow_two_pow_le_of_pow_le`,
  `pow_two_pow_le_of_log_le`, `expPowerIterScalarMuls_lt_powerIterScalarMuls_iff`,
  `expPowerIterScalarMuls_benchmark_100`, and
  `tendsto_expPowerIterScalarMuls_div_powerIterScalarMuls`.

## Formalization Notes

None in this synthesis module beyond the stopping-test and modulus-ordering conditions documented in
`PowerIteration`, `HermitianDeflation`, and `ExponentialAcceleration`: for general indefinite
Hermitian matrices, `hermitian_deflation_stage_convergence` extracts modes in strict modulus order
and establishes stopping-test termination via normalized repeated squaring, while for
positive-semidefinite matrices `posSemidef_deflation_stage_convergence` establishes signed-order
extraction and stopping-test termination for both standard power iteration and normalized repeated
squaring.
-/

public section

namespace Papers.arxiv_2109_10884

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

/-! ### End-to-end Hermitian multi-eigenpair extraction via iterative deflation -/

section HermitianMultiEigenpair

private lemma scheduleEigval_algebraMap_comp {n 𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (eig : n → ℝ)
    (idx : Fin m ↪ n) (j : ℕ) :
    scheduleEigval (algebraMap ℝ 𝕜 ∘ eig) idx j =
      algebraMap ℝ 𝕜 (scheduleEigval eig idx j) := by
  by_cases hj : j < m
  · rw [scheduleEigval_of_lt _ idx hj, scheduleEigval_of_lt _ idx hj, Function.comp_apply]
  · have hge : m ≤ j := Nat.le_of_not_lt hj
    rw [scheduleEigval_of_ge _ idx hge, scheduleEigval_of_ge _ idx hge, map_zero]

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Stage-$i$ deflated matrix along an injective spectral schedule `idx : Fin m ↪ n` of a
Hermitian matrix $A$. -/
noncomputable def hermitianDeflationStage {A : Matrix n n 𝕜} (hA : A.IsHermitian) {m : ℕ}
    (idx : Fin m ↪ n) (i : ℕ) : Matrix n n 𝕜 :=
  iteratedDeflate A (scheduleEigval (algebraMap ℝ 𝕜 ∘ hA.eigenvalues) idx)
    (scheduleEigvec (hermitianUnitaryUnit hA : Matrix n n 𝕜) idx) i

/-- Definitional unfolding of `hermitianDeflationStage`. -/
theorem hermitianDeflationStage_def {A : Matrix n n 𝕜} (hA : A.IsHermitian) {m : ℕ}
    (idx : Fin m ↪ n) (i : ℕ) :
    hermitianDeflationStage hA idx i =
      iteratedDeflate A (scheduleEigval (algebraMap ℝ 𝕜 ∘ hA.eigenvalues) idx)
        (scheduleEigvec (hermitianUnitaryUnit hA : Matrix n n 𝕜) idx) i := by rfl

@[simp, grind =]
theorem hermitianDeflationStage_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian) {m : ℕ}
    (idx : Fin m ↪ n) : hermitianDeflationStage hA idx 0 = A := by
  rw [hermitianDeflationStage_def, iteratedDeflate_zero]

@[simp, grind =]
theorem hermitianDeflationStage_succ {A : Matrix n n 𝕜} (hA : A.IsHermitian) {m : ℕ}
    (idx : Fin m ↪ n) (i : ℕ) :
    hermitianDeflationStage hA idx (i + 1) =
      deflate (hermitianDeflationStage hA idx i)
        (scheduleEigval (algebraMap ℝ 𝕜 ∘ hA.eigenvalues) idx i)
        (scheduleEigvec (hermitianUnitaryUnit hA : Matrix n n 𝕜) idx i) := by
  rw [hermitianDeflationStage_def, hermitianDeflationStage_def, iteratedDeflate_succ]

private lemma inv_hermitianUnitaryUnit_mulVec_apply {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (x₀ : n → 𝕜) (r : n) :
    ((↑(hermitianUnitaryUnit hA)⁻¹ : Matrix n n 𝕜) *ᵥ x₀) r =
      dotProduct (star ((hermitianUnitaryUnit hA : Matrix n n 𝕜)ᵀ r)) x₀ := by
  rw [inv_hermitianUnitaryUnit_eq_conjTranspose hA]
  simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

/-- **End-to-End Hermitian Multi-Eigenpair Extraction**: for any Hermitian matrix $A$ and any
schedule `idx : Fin m ↪ n` of strictly dominant-modulus nonzero eigenmodes, at every deflation
stage $s \in \mathrm{Fin}\ m$ and for every initial vector $x_0$ not orthogonal to the $s$-th
orthonormal eigenvector column of `hermitianUnitaryUnit hA`:
1. the stage-$s$ deflated matrix remains Hermitian;
2. standard normalized power-iteration Rayleigh quotients converge to $\lambda_{\mathrm{idx}(s)}$;
3. normalized repeated-squaring Rayleigh quotients converge to $\lambda_{\mathrm{idx}(s)}$;
4. normalized repeated-squaring matrices converge and satisfy the stopping test
   $\|A_{f+1} - A_f\| \le \mathrm{tol}$ for every $\mathrm{tol} > 0$ (even for negative eigenvalues
   of indefinite Hermitian matrices). -/
theorem hermitian_deflation_stage_convergence {A : Matrix n n 𝕜} (hA : A.IsHermitian) {m : ℕ}
    {idx : Fin m ↪ n}
    (h_top_order : ∀ a b : Fin m, a < b → |hA.eigenvalues (idx b)| < |hA.eigenvalues (idx a)|)
    (h_rest : ∀ (a : Fin m) (r : n), r ∉ Set.range idx →
      |hA.eigenvalues r| < |hA.eigenvalues (idx a)|)
    (h_nz : ∀ a : Fin m, hA.eigenvalues (idx a) ≠ 0)
    (s : Fin m) {x₀ : n → 𝕜}
    (hx₀ : dotProduct (star ((hermitianUnitaryUnit hA : Matrix n n 𝕜)ᵀ (idx s))) x₀ ≠ 0) :
    (hermitianDeflationStage hA idx s.val).IsHermitian ∧
      Filter.Tendsto
        (fun k : ℕ ↦ rayleighQuotient (hermitianDeflationStage hA idx s.val)
          (powerIterVec (hermitianDeflationStage hA idx s.val) x₀ k))
        Filter.atTop (nhds (algebraMap ℝ 𝕜 (hA.eigenvalues (idx s)))) ∧
      Filter.Tendsto
        (fun j : ℕ ↦ maxExpPowerIterRayleigh (hermitianDeflationStage hA idx s.val) x₀ j)
        Filter.atTop (nhds (algebraMap ℝ 𝕜 (hA.eigenvalues (idx s)))) ∧
      Filter.Tendsto (maxNormSquareMat (hermitianDeflationStage hA idx s.val)) Filter.atTop
        (nhds ((‖spectralProjector (hermitianUnitaryUnit hA) (idx s)‖⁻¹ : ℝ) •
          spectralProjector (hermitianUnitaryUnit hA) (idx s))) ∧
      ∀ tol : ℝ, 0 < tol →
        ∃ f : ℕ, ‖maxNormSquareMat (hermitianDeflationStage hA idx s.val) (f + 1) -
          maxNormSquareMat (hermitianDeflationStage hA idx s.val) f‖ ≤ tol := by
  let d : n → 𝕜 := algebraMap ℝ 𝕜 ∘ hA.eigenvalues
  have hnorm_d : ∀ r : n, ‖d r‖ = |hA.eigenvalues r| := fun r ↦ by
    simp [d, RCLike.algebraMap_eq_ofReal]
  have hd_top : ∀ a b : Fin m, a < b → ‖d (idx b)‖ < ‖d (idx a)‖ := fun a b hab ↦ by
    rw [hnorm_d, hnorm_d]; exact h_top_order a b hab
  have hd_rest : ∀ (a : Fin m) (r : n), r ∉ Set.range idx → ‖d r‖ < ‖d (idx a)‖ :=
    fun a r hr ↦ by rw [hnorm_d, hnorm_d]; exact h_rest a r hr
  have hd_nz : ∀ a : Fin m, d (idx a) ≠ 0 := fun a ↦ by
    simp only [d, Function.comp_apply, RCLike.algebraMap_eq_ofReal, ne_eq, RCLike.ofReal_eq_zero]
    exact h_nz a
  obtain ⟨hd_self, hd_s_nz, hd_dom⟩ := dominant_mode_deflatedDiag_stage hd_top hd_rest hd_nz s
  have hconj : hermitianDeflationStage hA idx s.val =
      (hermitianUnitaryUnit hA : Matrix n n 𝕜) *
        Matrix.diagonal (deflatedDiag d idx s.val) *
        (↑(hermitianUnitaryUnit hA)⁻¹ : Matrix n n 𝕜) :=
    isHermitian_iteratedDeflate_eq_conj_diagonal hA idx s.val
  have hx₀_coord : ((↑(hermitianUnitaryUnit hA)⁻¹ : Matrix n n 𝕜) *ᵥ x₀) (idx s) ≠ 0 := by
    rwa [inv_hermitianUnitaryUnit_mulVec_apply hA x₀ (idx s)]
  have hHerm : (hermitianDeflationStage hA idx s.val).IsHermitian := by
    rw [hermitianDeflationStage_def, funext (scheduleEigval_algebraMap_comp hA.eigenvalues idx)]
    exact isHermitian_iteratedDeflate hA (scheduleEigval hA.eigenvalues idx) _ s.val
  have hrq1 := tendsto_rayleighQuotient_powerIterVec hconj hd_s_nz hd_dom hx₀_coord
  have hrq3 := tendsto_maxExpPowerIterRayleigh hconj hd_s_nz hd_dom hx₀_coord
  rw [hd_self] at hrq1 hrq3
  exact ⟨hHerm, hrq1, hrq3,
    by
      rw [funext (maxNormSquareMat_def _)]
      exact tendsto_normSquareMat_of_real_ne_zero hconj hd_self (h_nz s) hd_dom,
    fun _ htol ↦ by
      simp_rw [maxNormSquareMat_def]
      exact exists_normSquareMat_stop_of_real_ne_zero hconj hd_self (h_nz s) hd_dom htol⟩

open scoped ComplexOrder in
/-- **Positive-Semidefinite Multi-Eigenpair Corollary**: for a positive-semidefinite matrix $A$ and
strictly decreasing positive scheduled eigenvalues, every stage $s \in \mathrm{Fin}\ m$ remains
positive semidefinite and BOTH standard normalized power iteration (`powerIterVec`) and normalized
repeated squaring (`maxNormSquareMat`) satisfy their stopping criteria for every $\mathrm{tol} > 0$.
-/
theorem posSemidef_deflation_stage_convergence {A : Matrix n n 𝕜} (hA : A.PosSemidef) {m : ℕ}
    {idx : Fin m ↪ n}
    (h_top_order : ∀ a b : Fin m, a < b →
      hA.isHermitian.eigenvalues (idx b) < hA.isHermitian.eigenvalues (idx a))
    (h_rest : ∀ (a : Fin m) (r : n), r ∉ Set.range idx →
      hA.isHermitian.eigenvalues r < hA.isHermitian.eigenvalues (idx a))
    (h_pos : ∀ a : Fin m, 0 < hA.isHermitian.eigenvalues (idx a))
    (s : Fin m) {x₀ : n → 𝕜}
    (hx₀ : dotProduct (star ((hermitianUnitaryUnit hA.isHermitian : Matrix n n 𝕜)ᵀ (idx s)))
      x₀ ≠ 0) :
    (hermitianDeflationStage hA.isHermitian idx s.val).PosSemidef ∧
      Filter.Tendsto
        (fun j : ℕ ↦ maxExpPowerIterRayleigh (hermitianDeflationStage hA.isHermitian idx s.val)
          x₀ j)
        Filter.atTop (nhds (algebraMap ℝ 𝕜 (hA.isHermitian.eigenvalues (idx s)))) ∧
      (∀ tol : ℝ, 0 < tol →
        ∃ f : ℕ,
          ‖powerIterVec (hermitianDeflationStage hA.isHermitian idx s.val) x₀ (f + 1) -
            powerIterVec (hermitianDeflationStage hA.isHermitian idx s.val) x₀ f‖ ≤ tol) ∧
      (∀ tol : ℝ, 0 < tol →
        ∃ f : ℕ,
          ‖maxNormSquareMat (hermitianDeflationStage hA.isHermitian idx s.val) (f + 1) -
            maxNormSquareMat (hermitianDeflationStage hA.isHermitian idx s.val) f‖ ≤ tol) := by
  have hconj : hermitianDeflationStage hA.isHermitian idx s.val =
      (hermitianUnitaryUnit hA.isHermitian : Matrix n n 𝕜) *
        Matrix.diagonal (deflatedDiag (algebraMap ℝ 𝕜 ∘ hA.isHermitian.eigenvalues) idx s.val) *
        (↑(hermitianUnitaryUnit hA.isHermitian)⁻¹ : Matrix n n 𝕜) :=
    isHermitian_iteratedDeflate_eq_conj_diagonal hA.isHermitian idx s.val
  have hd_dom : ∀ r : n, r ≠ idx s →
      ‖deflatedDiag (algebraMap ℝ 𝕜 ∘ hA.isHermitian.eigenvalues) idx s.val r‖ <
        ‖deflatedDiag (algebraMap ℝ 𝕜 ∘ hA.isHermitian.eigenvalues) idx s.val (idx s)‖ :=
    fun _ hr ↦ norm_deflatedDiag_eigenvalues_lt_dominant_of_posSemidef hA h_top_order h_rest h_pos
      s hr
  have hd_self : deflatedDiag (algebraMap ℝ 𝕜 ∘ hA.isHermitian.eigenvalues) idx s.val (idx s) =
      algebraMap ℝ 𝕜 (hA.isHermitian.eigenvalues (idx s)) := deflatedDiag_idx_self _ idx s
  have hd_nz : deflatedDiag (algebraMap ℝ 𝕜 ∘ hA.isHermitian.eigenvalues) idx s.val (idx s) ≠ 0 :=
    by rw [hd_self, RCLike.algebraMap_eq_ofReal, ne_eq, RCLike.ofReal_eq_zero]; exact (h_pos s).ne'
  have hx₀_coord :
      ((↑(hermitianUnitaryUnit hA.isHermitian)⁻¹ : Matrix n n 𝕜) *ᵥ x₀) (idx s) ≠ 0 := by
    rwa [inv_hermitianUnitaryUnit_mulVec_apply hA.isHermitian x₀ (idx s)]
  have hrq3 := tendsto_maxExpPowerIterRayleigh hconj hd_nz hd_dom hx₀_coord
  rw [hd_self] at hrq3
  exact ⟨posSemidef_iteratedDeflate_hermitian hA idx s.val, hrq3,
    fun _ htol ↦ exists_powerIterVec_stop_of_pos hconj hd_self (h_pos s) hd_dom hx₀_coord htol,
    fun _ htol ↦ by
      simp_rw [maxNormSquareMat_def]
      exact exists_normSquareMat_stop_of_real_ne_zero hconj hd_self (h_pos s).ne' hd_dom htol⟩

end HermitianMultiEigenpair

/-! ### Quantitative exponential speedup and arithmetic complexity comparison -/

section ComplexityComparison

/-- Scalar multiplication count $n^2 k$ of $k$ standard matrix-vector power-iteration steps for an
$n \times n$ matrix. -/
def powerIterScalarMuls (n k : ℕ) : ℕ := n ^ 2 * k

/-- Definitional unfolding of `powerIterScalarMuls`. -/
theorem powerIterScalarMuls_def (n k : ℕ) : powerIterScalarMuls n k = n ^ 2 * k := by rfl

@[simp, grind =]
theorem powerIterScalarMuls_zero_left (k : ℕ) : powerIterScalarMuls 0 k = 0 := by
  simp [powerIterScalarMuls_def]

@[simp, grind =]
theorem powerIterScalarMuls_zero_right (n : ℕ) : powerIterScalarMuls n 0 = 0 := by
  simp [powerIterScalarMuls_def]

/-- Scalar multiplication count $n^3 j + n^2$ of $j$ naive $n \times n$ matrix squarings followed
by one final matrix-vector projection $A_j x_0$. -/
def expPowerIterScalarMuls (n j : ℕ) : ℕ := n ^ 3 * j + n ^ 2

/-- Definitional unfolding of `expPowerIterScalarMuls`. -/
theorem expPowerIterScalarMuls_def (n j : ℕ) : expPowerIterScalarMuls n j = n ^ 3 * j + n ^ 2 := by
  rfl

@[simp, grind =]
theorem expPowerIterScalarMuls_zero_left (j : ℕ) : expPowerIterScalarMuls 0 j = 0 := by
  simp [expPowerIterScalarMuls_def]

@[simp, grind =]
theorem expPowerIterScalarMuls_zero_right (n : ℕ) : expPowerIterScalarMuls n 0 = n ^ 2 := by
  simp [expPowerIterScalarMuls_def]

/-- Whenever $k \le 2^j$ and $0 \le \rho \le 1$, $j$ squaring steps achieve a subdominant
suppression factor $\rho^{2^j}$ at least as small as $k$ standard power-iteration steps:
$\rho^{2^j} \le \rho^k \le \varepsilon$. -/
theorem pow_two_pow_le_of_pow_le {ρ ε : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {k j : ℕ}
    (hk : k ≤ 2 ^ j) (hε : ρ ^ k ≤ ε) : ρ ^ (2 ^ j) ≤ ε :=
  (pow_le_pow_of_le_one hρ₀ hρ₁ hk).trans hε

/-- Logarithmic step count for target spectral suppression $\varepsilon \in (0, 1)$: for any
contraction ratio $\rho \in (0, 1)$, every step count $j \in \mathbb{N}$ satisfying
$\log(\log \varepsilon / \log \rho) / \log 2 \le j$ achieves $\rho^{2^j} \le \varepsilon$. -/
theorem pow_two_pow_le_of_log_le {ρ ε : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {j : ℕ}
    (hj : Real.log (Real.log ε / Real.log ρ) / Real.log 2 ≤ (j : ℝ)) :
    ρ ^ (2 ^ j) ≤ ε := by
  have hlog_ρ : Real.log ρ < 0 := Real.log_neg hρ₀ hρ₁
  have hlog_ε : Real.log ε < 0 := Real.log_neg hε₀ hε₁
  have h1 : Real.log (Real.log ε / Real.log ρ) ≤ Real.log ((2 : ℝ) ^ j) := by
    rw [Real.log_pow]; exact (div_le_iff₀ (Real.log_pos (by norm_num))).mp hj
  have h2 : Real.log ε / Real.log ρ ≤ (2 : ℝ) ^ j :=
    (Real.log_le_log_iff (div_pos_of_neg_of_neg hlog_ε hlog_ρ) (by positivity)).mp h1
  have h3 : Real.log (ρ ^ (2 ^ j)) ≤ Real.log ε := by
    rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]; exact (div_le_iff_of_neg hlog_ρ).mp h2
  exact (Real.log_le_log_iff (pow_pos hρ₀ (2 ^ j)) hε₀).mp h3

/-- Exact arithmetic work crossover: for $n \ge 1$, $j$ normalized matrix squarings plus one
matrix-vector product use strictly fewer scalar multiplications than $2^j$ matrix-vector products
if and only if $n j + 1 < 2^j$. -/
theorem expPowerIterScalarMuls_lt_powerIterScalarMuls_iff {n j : ℕ} (hn : 1 ≤ n) :
    expPowerIterScalarMuls n j < powerIterScalarMuls n (2 ^ j) ↔ n * j + 1 < 2 ^ j := by
  have hfac : expPowerIterScalarMuls n j = n ^ 2 * (n * j + 1) := by
    rw [expPowerIterScalarMuls_def]; ring
  rw [hfac, powerIterScalarMuls_def]
  exact Nat.mul_lt_mul_left (Nat.pow_pos hn)

/-- Concrete benchmark crossover at matrix dimension $n = 100$: by $j = 11$ squaring steps
($2^{11} = 2048$ effective steps) and at $j = 20$ squaring steps ($2^{20} = 1{,}048{,}576$
effective steps), `expPowerIterScalarMuls` is strictly smaller than `powerIterScalarMuls`. -/
theorem expPowerIterScalarMuls_benchmark_100 :
    expPowerIterScalarMuls 100 11 < powerIterScalarMuls 100 (2 ^ 11) ∧
      expPowerIterScalarMuls 100 20 < powerIterScalarMuls 100 (2 ^ 20) := by
  rw [expPowerIterScalarMuls_lt_powerIterScalarMuls_iff (by norm_num),
    expPowerIterScalarMuls_lt_powerIterScalarMuls_iff (by norm_num)]
  norm_num

private lemma nat_sq_le_four_mul_two_pow (j : ℕ) : (j : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ m ih =>
    rcases lt_or_ge m 3 with hm | hm
    · interval_cases m <;> norm_num
    · have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
      calc
        ((↑(m + 1) : ℝ)) ^ 2 = ((m : ℝ) + 1) ^ 2 := by push_cast; rfl
        _ ≤ 2 * (m : ℝ) ^ 2 := by nlinarith [sq_nonneg ((m : ℝ) - 3)]
        _ ≤ 2 * (4 * (2 : ℝ) ^ m) := by linarith
        _ = 4 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

/-- Exponential asymptotic speedup: for every fixed matrix dimension $n \ge 1$, the ratio of scalar
multiplications $\mathrm{expPowerIterScalarMuls}(n, j) / \mathrm{powerIterScalarMuls}(n, 2^j)$
converges to $0$ as $j \to \infty$. -/
theorem tendsto_expPowerIterScalarMuls_div_powerIterScalarMuls {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun j : ℕ ↦ (expPowerIterScalarMuls n j : ℝ) / (powerIterScalarMuls n (2 ^ j) : ℝ))
      Filter.atTop (nhds 0) := by
  have hn_ne : (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hj_div : Filter.Tendsto (fun j : ℕ ↦ (j : ℝ) / (2 : ℝ) ^ j) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun j : ℕ ↦ (4 : ℝ) * (j : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).const_mul (4 : ℝ)
    refine squeeze_zero' (Filter.Eventually.of_forall fun j ↦ by positivity) ?_ hinv
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
    calc
      (j : ℝ) = (j : ℝ)⁻¹ * (j : ℝ) ^ 2 := by field_simp
      _ ≤ (j : ℝ)⁻¹ * (4 * (2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left (nat_sq_le_four_mul_two_pow j) (inv_nonneg.mpr hj_pos.le)
      _ = 4 * (j : ℝ)⁻¹ * (2 : ℝ) ^ j := by ring
  have hhalf : Filter.Tendsto (fun j : ℕ ↦ ((2 : ℝ) ^ j)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have hcomb : Filter.Tendsto
      (fun j : ℕ ↦ (n : ℝ) * ((j : ℝ) / (2 : ℝ) ^ j) + ((2 : ℝ) ^ j)⁻¹)
      Filter.atTop (nhds 0) := by simpa using (hj_div.const_mul (n : ℝ)).add hhalf
  refine hcomb.congr fun j ↦ ?_
  rw [expPowerIterScalarMuls_def, powerIterScalarMuls_def]; push_cast; field_simp [hn_ne]

end ComplexityComparison

/-! ### Non-diagonal $3 \times 3$ symmetric positive-definite joint non-vacuity witness -/

section BenchmarkSymmMatrix3

open scoped ComplexOrder

/-- Exact rational $3 \times 3$ orthogonal rotation matrix mixing the first two coordinates with
Pythagorean triple $(3/5, 4/5)$. -/
noncomputable def benchmarkOrthog3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![3 / 5, -4 / 5, 0], ![4 / 5, 3 / 5, 0], ![0, 0, 1]]

/-- Definitional unfolding of `benchmarkOrthog3`. -/
theorem benchmarkOrthog3_def :
    benchmarkOrthog3 = Matrix.of ![![3 / 5, -4 / 5, 0], ![4 / 5, 3 / 5, 0], ![0, 0, 1]] := by rfl

@[simp, grind =]
theorem benchmarkOrthog3_apply (r c : Fin 3) :
    benchmarkOrthog3 r c = ![![3 / 5, -4 / 5, 0], ![4 / 5, 3 / 5, 0], ![0, 0, 1]] r c := by rfl

/-- Right orthogonality identity $P P^{\mathsf{T}} = I_3$ for `benchmarkOrthog3`. -/
theorem benchmarkOrthog3_mul_transpose : benchmarkOrthog3 * benchmarkOrthog3ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Left orthogonality identity $P^{\mathsf{T}} P = I_3$ for `benchmarkOrthog3`. -/
theorem benchmarkOrthog3_transpose_mul : benchmarkOrthog3ᵀ * benchmarkOrthog3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- `benchmarkOrthog3` packaged as an invertible matrix unit with inverse `benchmarkOrthog3ᵀ`. -/
noncomputable def benchmarkOrthog3Unit : (Matrix (Fin 3) (Fin 3) ℝ)ˣ where
  val := benchmarkOrthog3
  inv := benchmarkOrthog3ᵀ
  val_inv := benchmarkOrthog3_mul_transpose
  inv_val := benchmarkOrthog3_transpose_mul

/-- Definitional unfolding of `benchmarkOrthog3Unit`. -/
theorem benchmarkOrthog3Unit_def :
    benchmarkOrthog3Unit =
      ⟨benchmarkOrthog3, benchmarkOrthog3ᵀ, benchmarkOrthog3_mul_transpose,
        benchmarkOrthog3_transpose_mul⟩ := by rfl

@[simp, grind =]
theorem coe_benchmarkOrthog3Unit :
    (benchmarkOrthog3Unit : Matrix (Fin 3) (Fin 3) ℝ) = benchmarkOrthog3 := by rfl

/-- The inverse of `benchmarkOrthog3Unit` as a matrix equals `benchmarkOrthog3ᵀ`. -/
@[grind =]
theorem coe_inv_benchmarkOrthog3Unit :
    (↑benchmarkOrthog3Unit⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = benchmarkOrthog3ᵀ := by rfl

/-- Distinct positive eigenvalue profile $(6, 3, 1)$ for `benchmarkSymmMatrix3`. -/
def benchmarkDiag3 : Fin 3 → ℝ := ![6, 3, 1]

/-- Definitional unfolding of `benchmarkDiag3`. -/
theorem benchmarkDiag3_def : benchmarkDiag3 = ![6, 3, 1] := by rfl

@[simp, grind =]
theorem benchmarkDiag3_zero : benchmarkDiag3 0 = 6 := by rfl

@[simp, grind =]
theorem benchmarkDiag3_one : benchmarkDiag3 1 = 3 := by rfl

@[simp, grind =]
theorem benchmarkDiag3_two : benchmarkDiag3 2 = 1 := by rfl

/-- Non-diagonal $3 \times 3$ real symmetric positive-definite matrix
$P \mathrm{diag}(6, 3, 1) P^{\mathsf{T}}$ with off-diagonal entry $(0, 1)$ equal to $36/25$. -/
noncomputable def benchmarkSymmMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  benchmarkOrthog3 * Matrix.diagonal benchmarkDiag3 * benchmarkOrthog3ᵀ

/-- Definitional unfolding of `benchmarkSymmMatrix3`. -/
theorem benchmarkSymmMatrix3_def :
    benchmarkSymmMatrix3 =
      benchmarkOrthog3 * Matrix.diagonal benchmarkDiag3 * benchmarkOrthog3ᵀ := by rfl

/-- Initial vector $[1, 1, 1]^{\mathsf{T}} \in \mathbb{R}^3$ having nonzero spectral coordinates
$(7/5, -1/5, 1)$ along all three orthonormal eigenvectors of `benchmarkSymmMatrix3`. -/
def benchmarkInit3 : Fin 3 → ℝ := ![1, 1, 1]

/-- Definitional unfolding of `benchmarkInit3`. -/
theorem benchmarkInit3_def : benchmarkInit3 = ![1, 1, 1] := by rfl

@[simp, grind =]
theorem benchmarkInit3_apply (i : Fin 3) : benchmarkInit3 i = 1 := by fin_cases i <;> rfl

/-- Off-diagonal entry `(0, 1)` of `benchmarkSymmMatrix3` equals $36/25$. -/
theorem benchmarkSymmMatrix3_zero_one : benchmarkSymmMatrix3 0 1 = 36 / 25 := by
  rw [benchmarkSymmMatrix3_def]
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply]; norm_num

/-- `benchmarkSymmMatrix3` is genuinely non-diagonal. -/
theorem not_isDiag_benchmarkSymmMatrix3 : ¬ Matrix.IsDiag benchmarkSymmMatrix3 := by
  intro hdiag
  have h01 : benchmarkSymmMatrix3 0 1 = 0 := hdiag (by decide : (0 : Fin 3) ≠ 1)
  rw [benchmarkSymmMatrix3_zero_one] at h01; norm_num at h01

/-- `benchmarkSymmMatrix3` is Hermitian (real symmetric). -/
theorem isHermitian_benchmarkSymmMatrix3 : benchmarkSymmMatrix3.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, benchmarkSymmMatrix3_def,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, mul_assoc]

/-- `benchmarkSymmMatrix3` is positive definite. -/
theorem posDef_benchmarkSymmMatrix3 : benchmarkSymmMatrix3.PosDef := by
  have hunit : IsUnit benchmarkOrthog3 := ⟨benchmarkOrthog3Unit, rfl⟩
  have hdiag : (Matrix.diagonal benchmarkDiag3).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> simp
  have hconj : benchmarkSymmMatrix3 =
      benchmarkOrthog3 * Matrix.diagonal benchmarkDiag3 * star benchmarkOrthog3 := by
    rw [benchmarkSymmMatrix3_def, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hconj]; exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hunit).mpr hdiag

/-- Joint intended-domain non-vacuity certificate on the non-diagonal $3 \times 3$ real symmetric
positive-definite matrix `benchmarkSymmMatrix3` with initial vector `benchmarkInit3 = [1, 1, 1]`:
1. `benchmarkSymmMatrix3` is non-diagonal, Hermitian, and positive definite;
2. both standard power-iteration and normalized repeated-squaring Rayleigh quotients converge to the
   dominant eigenvalue $6$;
3. both standard power iteration and normalized repeated squaring satisfy their stopping tests for
   every $\mathrm{tol} > 0$;
4. after deflating the dominant eigenmode $(6, P^{\mathsf{T}} 0)$, the deflated matrix has strictly
   dominant eigenvalue $3$ and normalized repeated squaring on the deflated matrix converges to $3$
   and terminates for every $\mathrm{tol} > 0$. -/
theorem benchmarkSymmMatrix3_joint_nonvacuity :
    ¬ Matrix.IsDiag benchmarkSymmMatrix3 ∧
      benchmarkSymmMatrix3.IsHermitian ∧
      benchmarkSymmMatrix3.PosDef ∧
      Filter.Tendsto
        (fun k : ℕ ↦
          rayleighQuotient benchmarkSymmMatrix3
            (powerIterVec benchmarkSymmMatrix3 benchmarkInit3 k))
        Filter.atTop (nhds (6 : ℝ)) ∧
      Filter.Tendsto
        (fun j : ℕ ↦ maxExpPowerIterRayleigh benchmarkSymmMatrix3 benchmarkInit3 j)
        Filter.atTop (nhds (6 : ℝ)) ∧
      (∀ tol : ℝ, 0 < tol →
        ∃ f : ℕ,
          ‖powerIterVec benchmarkSymmMatrix3 benchmarkInit3 (f + 1) -
            powerIterVec benchmarkSymmMatrix3 benchmarkInit3 f‖ ≤ tol) ∧
      (∀ tol : ℝ, 0 < tol →
        ∃ f : ℕ,
          ‖maxNormSquareMat benchmarkSymmMatrix3 (f + 1) -
            maxNormSquareMat benchmarkSymmMatrix3 f‖ ≤ tol) ∧
      Filter.Tendsto
        (fun j : ℕ ↦
          maxExpPowerIterRayleigh (deflate benchmarkSymmMatrix3 6 (benchmarkOrthog3ᵀ 0))
            benchmarkInit3 j)
        Filter.atTop (nhds (3 : ℝ)) ∧
      (∀ tol : ℝ, 0 < tol →
        ∃ f : ℕ,
          ‖maxNormSquareMat (deflate benchmarkSymmMatrix3 6 (benchmarkOrthog3ᵀ 0)) (f + 1) -
            maxNormSquareMat (deflate benchmarkSymmMatrix3 6 (benchmarkOrthog3ᵀ 0)) f‖ ≤ tol) := by
  have hsim : benchmarkSymmMatrix3 =
      (benchmarkOrthog3Unit : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal benchmarkDiag3 *
        (↑benchmarkOrthog3Unit⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [coe_benchmarkOrthog3Unit, coe_inv_benchmarkOrthog3Unit, benchmarkSymmMatrix3_def]
  have hd_dom : ∀ i ≠ (0 : Fin 3), ‖benchmarkDiag3 i‖ < ‖benchmarkDiag3 0‖ := by
    intro i hi; fin_cases i
    · exact False.elim (hi rfl)
    · norm_num [benchmarkDiag3_def]
    · norm_num [benchmarkDiag3_def]
  have hx0 : ((↑benchmarkOrthog3Unit⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ benchmarkInit3) 0 ≠ 0 := by
    rw [coe_inv_benchmarkOrthog3Unit]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hd0_pos : (0 : ℝ) < benchmarkDiag3 0 := by norm_num [benchmarkDiag3_def]
  have hrq1 := tendsto_rayleighQuotient_powerIterVec hsim hd0_pos.ne' hd_dom hx0
  have hrq3 := tendsto_maxExpPowerIterRayleigh hsim hd0_pos.ne' hd_dom hx0
  rw [benchmarkDiag3_zero] at hrq1 hrq3
  let idx1 : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
  have hu_conj : (↑benchmarkOrthog3Unit⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) =
      (benchmarkOrthog3Unit : Matrix (Fin 3) (Fin 3) ℝ)ᴴ := by
    rw [coe_inv_benchmarkOrthog3Unit, coe_benchmarkOrthog3Unit,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdef_step :
      deflate benchmarkSymmMatrix3 6 (benchmarkOrthog3ᵀ 0) =
        iteratedDeflate benchmarkSymmMatrix3 (scheduleEigval benchmarkDiag3 idx1)
          (scheduleEigvec (benchmarkOrthog3Unit : Matrix (Fin 3) (Fin 3) ℝ) idx1) 1 := by
    rw [iteratedDeflate_succ, iteratedDeflate_zero, scheduleEigval_of_lt _ idx1 Nat.zero_lt_one,
      scheduleEigvec_of_lt _ idx1 Nat.zero_lt_one, coe_benchmarkOrthog3Unit]
    rfl
  have hdef_sim :
      deflate benchmarkSymmMatrix3 6 (benchmarkOrthog3ᵀ 0) =
        (benchmarkOrthog3Unit : Matrix (Fin 3) (Fin 3) ℝ) *
          Matrix.diagonal (deflatedDiag benchmarkDiag3 idx1 1) *
          (↑benchmarkOrthog3Unit⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hdef_step]; exact iteratedDeflate_eq_mul_diagonal_deflatedDiag hu_conj hsim idx1 1
  have hdef_val1 : deflatedDiag benchmarkDiag3 idx1 1 1 = 3 := by
    rw [deflatedDiag_of_forall_ne benchmarkDiag3 idx1 (fun j _ ↦ by fin_cases j; decide)]
    exact benchmarkDiag3_one
  have hdef_val0 : deflatedDiag benchmarkDiag3 idx1 1 0 = 0 :=
    deflatedDiag_of_lt benchmarkDiag3 idx1 (j := ⟨0, Nat.zero_lt_one⟩) Nat.zero_lt_one
  have hdef_val2 : deflatedDiag benchmarkDiag3 idx1 1 2 = 1 := by
    rw [deflatedDiag_of_forall_ne benchmarkDiag3 idx1 (fun j _ ↦ by fin_cases j; decide)]
    exact benchmarkDiag3_two
  have hdef_dom1 : ∀ i ≠ (1 : Fin 3),
      ‖deflatedDiag benchmarkDiag3 idx1 1 i‖ < ‖deflatedDiag benchmarkDiag3 idx1 1 1‖ := by
    rw [hdef_val1]; intro i hi; fin_cases i
    · change ‖deflatedDiag benchmarkDiag3 idx1 1 0‖ < ‖(3 : ℝ)‖; rw [hdef_val0]; norm_num
    · exact False.elim (hi rfl)
    · change ‖deflatedDiag benchmarkDiag3 idx1 1 2‖ < ‖(3 : ℝ)‖; rw [hdef_val2]; norm_num
  have hx1 : ((↑benchmarkOrthog3Unit⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ benchmarkInit3) 1 ≠ 0 := by
    rw [coe_inv_benchmarkOrthog3Unit]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hdef_nz1 : deflatedDiag benchmarkDiag3 idx1 1 1 ≠ 0 := by rw [hdef_val1]; norm_num
  have hdef_rq3 := tendsto_maxExpPowerIterRayleigh hdef_sim hdef_nz1 hdef_dom1 hx1
  rw [hdef_val1] at hdef_rq3
  refine ⟨not_isDiag_benchmarkSymmMatrix3, isHermitian_benchmarkSymmMatrix3,
    posDef_benchmarkSymmMatrix3, hrq1, hrq3,
    fun tol htol ↦ exists_powerIterVec_stop_real_of_pos hsim hd0_pos hd_dom hx0 htol,
    fun tol htol ↦ by
      simp_rw [maxNormSquareMat_def]
      exact exists_normSquareMat_stop_of_real_ne_zero hsim (i₀ := 0) (μ := 6)
        benchmarkDiag3_zero (by norm_num) hd_dom htol,
    hdef_rq3,
    fun tol htol ↦ by
      simp_rw [maxNormSquareMat_def]
      exact exists_normSquareMat_stop_of_real_ne_zero hdef_sim (i₀ := 1) (μ := 3)
        hdef_val1 (by norm_num) hdef_dom1 htol⟩

/-- Full intended-domain inhabitation of `hermitian_deflation_stage_convergence` and
`posSemidef_deflation_stage_convergence` across all three stages $s = 0, 1, 2$ on the non-diagonal
$3 \times 3$ positive-definite matrix `benchmarkSymmMatrix3` with initial vector `benchmarkInit3`:
there exists a spectral schedule `idx : Fin 3 ↪ Fin 3` ordering `eigenvalues` as $(6, 3, 1)$,
satisfying every ordering, positivity, nonvanishing, and non-orthogonality hypothesis of both
multi-stage deflation theorems at all three stages, and realizing their full conclusions at every
stage $s \in \mathrm{Fin}\ 3$. -/
theorem benchmarkSymmMatrix3_inhabits_deflation_stage_convergence :
    ∃ idx : Fin 3 ↪ Fin 3,
      (isHermitian_benchmarkSymmMatrix3.eigenvalues (idx 0) = 6 ∧
        isHermitian_benchmarkSymmMatrix3.eigenvalues (idx 1) = 3 ∧
        isHermitian_benchmarkSymmMatrix3.eigenvalues (idx 2) = 1) ∧
      (∀ a b : Fin 3, a < b →
        |isHermitian_benchmarkSymmMatrix3.eigenvalues (idx b)| <
          |isHermitian_benchmarkSymmMatrix3.eigenvalues (idx a)|) ∧
      (∀ (a : Fin 3) (r : Fin 3), r ∉ Set.range idx →
        |isHermitian_benchmarkSymmMatrix3.eigenvalues r| <
          |isHermitian_benchmarkSymmMatrix3.eigenvalues (idx a)|) ∧
      (∀ a : Fin 3, isHermitian_benchmarkSymmMatrix3.eigenvalues (idx a) ≠ 0) ∧
      (∀ a b : Fin 3, a < b →
        posDef_benchmarkSymmMatrix3.posSemidef.isHermitian.eigenvalues (idx b) <
          posDef_benchmarkSymmMatrix3.posSemidef.isHermitian.eigenvalues (idx a)) ∧
      (∀ (a : Fin 3) (r : Fin 3), r ∉ Set.range idx →
        posDef_benchmarkSymmMatrix3.posSemidef.isHermitian.eigenvalues r <
          posDef_benchmarkSymmMatrix3.posSemidef.isHermitian.eigenvalues (idx a)) ∧
      (∀ a : Fin 3,
        0 < posDef_benchmarkSymmMatrix3.posSemidef.isHermitian.eigenvalues (idx a)) ∧
      (∀ s : Fin 3,
        dotProduct
          (star ((hermitianUnitaryUnit isHermitian_benchmarkSymmMatrix3 :
            Matrix (Fin 3) (Fin 3) ℝ)ᵀ (idx s)))
          benchmarkInit3 ≠ 0) ∧
      (∀ s : Fin 3,
        (hermitianDeflationStage posDef_benchmarkSymmMatrix3.posSemidef.isHermitian
            idx s.val).PosSemidef ∧
          Filter.Tendsto
            (fun j : ℕ ↦
              maxExpPowerIterRayleigh
                (hermitianDeflationStage posDef_benchmarkSymmMatrix3.posSemidef.isHermitian
                  idx s.val)
                benchmarkInit3 j)
            Filter.atTop
            (nhds (algebraMap ℝ ℝ
              (posDef_benchmarkSymmMatrix3.posSemidef.isHermitian.eigenvalues (idx s)))) ∧
          (∀ tol : ℝ, 0 < tol →
            ∃ f : ℕ,
              ‖powerIterVec
                  (hermitianDeflationStage posDef_benchmarkSymmMatrix3.posSemidef.isHermitian
                    idx s.val)
                  benchmarkInit3 (f + 1) -
                powerIterVec
                  (hermitianDeflationStage posDef_benchmarkSymmMatrix3.posSemidef.isHermitian
                    idx s.val)
                  benchmarkInit3 f‖ ≤ tol) ∧
          (∀ tol : ℝ, 0 < tol →
            ∃ f : ℕ,
              ‖maxNormSquareMat
                  (hermitianDeflationStage posDef_benchmarkSymmMatrix3.posSemidef.isHermitian
                    idx s.val)
                  (f + 1) -
                maxNormSquareMat
                  (hermitianDeflationStage posDef_benchmarkSymmMatrix3.posSemidef.isHermitian
                    idx s.val)
                  f‖ ≤ tol)) := by
  let hA := isHermitian_benchmarkSymmMatrix3
  let hPSD := posDef_benchmarkSymmMatrix3.posSemidef
  let U : (Matrix (Fin 3) (Fin 3) ℝ)ˣ := hermitianUnitaryUnit hA
  have hsim : benchmarkSymmMatrix3 =
      (benchmarkOrthog3Unit : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal benchmarkDiag3 *
        (↑benchmarkOrthog3Unit⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [coe_benchmarkOrthog3Unit, coe_inv_benchmarkOrthog3Unit, benchmarkSymmMatrix3_def]
  have hp_eig : ∀ s : Fin 3,
      benchmarkSymmMatrix3 *ᵥ benchmarkOrthog3ᵀ s = benchmarkDiag3 s • benchmarkOrthog3ᵀ s := by
    intro s; simpa [coe_benchmarkOrthog3Unit] using mulVec_col_unit_eq_smul hsim s
  have hp_nz : ∀ s : Fin 3, benchmarkOrthog3ᵀ s ≠ 0 := by
    intro s; simpa [coe_benchmarkOrthog3Unit] using col_unit_ne_zero benchmarkOrthog3Unit s
  have hu_sim : benchmarkSymmMatrix3 =
      (U : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal hA.eigenvalues *
        (↑U⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) :=
    isHermitian_eq_unitary_conj_diagonal hA
  have hu_eig : ∀ r : Fin 3,
      benchmarkSymmMatrix3 *ᵥ (U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ r =
        hA.eigenvalues r • (U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ r :=
    mulVec_col_unit_eq_smul hu_sim
  have hu_nz : ∀ r : Fin 3, (U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ r ≠ 0 := col_unit_ne_zero U
  have hex : ∀ s : Fin 3, ∃ r : Fin 3, hA.eigenvalues r = benchmarkDiag3 s := fun s ↦ by
    by_contra h_none
    apply hp_nz s
    rw [eq_sum_inv_mulVec_smul_col U (benchmarkOrthog3ᵀ s)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : hA.eigenvalues r ≠ benchmarkDiag3 s := fun h_eq ↦ h_none ⟨r, h_eq⟩
    rw [inv_hermitianUnitaryUnit_mulVec_apply hA (benchmarkOrthog3ᵀ s) r,
      dotProduct_star_eq_zero_of_isHermitian_of_ne hA (hu_eig r) (hp_eig s) hne, zero_smul]
  let f : Fin 3 → Fin 3 := fun s ↦ (hex s).choose
  have hf_val : ∀ s : Fin 3, hA.eigenvalues (f s) = benchmarkDiag3 s :=
    fun s ↦ (hex s).choose_spec
  have hf_inj : Function.Injective f := by
    intro a b hab
    have heq : benchmarkDiag3 a = benchmarkDiag3 b := by rw [← hf_val a, ← hf_val b, hab]
    fin_cases a <;> fin_cases b <;> simp [benchmarkDiag3_def] at heq <;> rfl
  let idx : Fin 3 ↪ Fin 3 := ⟨f, hf_inj⟩
  have hidx_val : ∀ s : Fin 3, hA.eigenvalues (idx s) = benchmarkDiag3 s := hf_val
  have hidx_surj : Function.Surjective idx :=
    (Fintype.bijective_iff_injective_and_card idx).mpr ⟨idx.injective, rfl⟩ |>.2
  have h_signed_order : ∀ a b : Fin 3, a < b →
      hA.eigenvalues (idx b) < hA.eigenvalues (idx a) := by
    intro a b hab
    rw [hidx_val a, hidx_val b]
    fin_cases a <;> fin_cases b <;> simp [benchmarkDiag3_def] at hab ⊢; norm_num
  have h_pos : ∀ a : Fin 3, 0 < hA.eigenvalues (idx a) := by
    intro a; rw [hidx_val a]; fin_cases a <;> simp
  have h_abs_order : ∀ a b : Fin 3, a < b →
      |hA.eigenvalues (idx b)| < |hA.eigenvalues (idx a)| := fun a b hab ↦ by
    rw [abs_of_pos (h_pos b), abs_of_pos (h_pos a)]; exact h_signed_order a b hab
  have h_nz : ∀ a : Fin 3, hA.eigenvalues (idx a) ≠ 0 := fun a ↦ (h_pos a).ne'
  have h_rest_abs : ∀ (a : Fin 3) (r : Fin 3), r ∉ Set.range idx →
      |hA.eigenvalues r| < |hA.eigenvalues (idx a)| :=
    fun _ r hr ↦ False.elim (hr (hidx_surj r))
  have h_rest_signed : ∀ (a : Fin 3) (r : Fin 3), r ∉ Set.range idx →
      hA.eigenvalues r < hA.eigenvalues (idx a) :=
    fun _ r hr ↦ False.elim (hr (hidx_surj r))
  have hu_col_eq : ∀ s : Fin 3, ∃ c : ℝ, c ≠ 0 ∧
      (U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ (idx s) = c • benchmarkOrthog3ᵀ s := fun s ↦ by
    let v : Fin 3 → ℝ := (U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ (idx s)
    let c : ℝ := ((↑benchmarkOrthog3Unit⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) s
    have hv_sum : v = c • benchmarkOrthog3ᵀ s := by
      conv_lhs => rw [eq_sum_inv_mulVec_smul_col benchmarkOrthog3Unit v]
      rw [Finset.sum_eq_single s]
      · rw [coe_benchmarkOrthog3Unit]
      · intro t _ hts
        have hne_eig : benchmarkDiag3 t ≠ hA.eigenvalues (idx s) := by
          rw [hidx_val s]; fin_cases t <;> fin_cases s <;> simp [benchmarkDiag3_def] at hts ⊢
        have horth : ((↑benchmarkOrthog3Unit⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) t = 0 := by
          have hdot_eq : ((↑benchmarkOrthog3Unit⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) t =
              dotProduct (star (benchmarkOrthog3ᵀ t)) v := by
            rw [coe_inv_benchmarkOrthog3Unit, star_trivial]; rfl
          rw [hdot_eq]
          exact dotProduct_star_eq_zero_of_isHermitian_of_ne hA (hp_eig t) (hu_eig (idx s)) hne_eig
        rw [horth, zero_smul]
      · intro hs; exact False.elim (hs (Finset.mem_univ s))
    have hc_nz : c ≠ 0 := by
      intro hc0; apply hu_nz (idx s); change v = 0; rw [hv_sum, hc0, zero_smul]
    exact ⟨c, hc_nz, hv_sum⟩
  have hp_init_nz : ∀ s : Fin 3, dotProduct (star (benchmarkOrthog3ᵀ s)) benchmarkInit3 ≠ 0 := by
    intro s; fin_cases s <;> simp [dotProduct, Fin.sum_univ_three] <;> norm_num
  have hu_init_nz : ∀ s : Fin 3,
      dotProduct (star ((U : Matrix (Fin 3) (Fin 3) ℝ)ᵀ (idx s))) benchmarkInit3 ≠ 0 := by
    intro s
    obtain ⟨c, hc_nz, hcol⟩ := hu_col_eq s
    rw [hcol, star_smul, smul_dotProduct, star_trivial, smul_eq_mul]
    exact mul_ne_zero hc_nz (hp_init_nz s)
  refine ⟨idx,
    ⟨(hidx_val 0).trans benchmarkDiag3_zero, (hidx_val 1).trans benchmarkDiag3_one,
      (hidx_val 2).trans benchmarkDiag3_two⟩,
    h_abs_order, h_rest_abs, h_nz, h_signed_order, h_rest_signed, h_pos, hu_init_nz,
    fun s ↦ posSemidef_deflation_stage_convergence hPSD h_signed_order h_rest_signed h_pos s
      (hu_init_nz s)⟩

end BenchmarkSymmMatrix3

end Papers.arxiv_2109_10884
