module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Prasse, Karel Devriendt, Piet Van
   Mieghem, "Clustering for epidemics on networks: a geometric approach", arXiv:2102.13151 (v1),
   https://arxiv.org/abs/2102.13151, DOI: https://doi.org/10.1063/5.0048779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2102_13151.DynamicsDecomposition
public import Papers.arxiv_2102_13151.EndemicEquilibrium

import PaperLib.LinearAlgebra.Matrix.PerronReducible
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.Tanh
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Closed-Form NIMFA Solution on the Complete Graph (Theorem 4 and Appendix F)

This module formalizes Theorem 4 (`\label{theorem:complete_graph_solution}`) and Appendix F of
Bastian Prasse, Karel Devriendt, and Piet Van Mieghem, *"Clustering for epidemics on networks: a
geometric approach"* (`arXiv:2102.13151v1`), under standard Lean axioms:

1. **Complete-graph setup and orthogonal splitting**:
   - Complete-graph infection rate matrix `completeGraphMatrix N β` ($B = \beta u u^T$),
     single-cell partition `trivialSingleCellPartition`, quotient parameters
     $(S^\pi, B^\pi) = (\delta, N \beta)$,
     steady-state formula `completeEndemicVec` agreeing with `endemicEquilibrium` when $R_0 > 1$,
     and kernel projection `completeKerProj` ($v_{\mathrm{ker}}(0) = (I - \frac{1}{N} u u^T) v_0$).
2. **Closed-form solution across all regimes (`complete_graph_solution_global`)**:
   - Exact closed-form trajectories `completeGlobalAvg`, `completeGlobalC2`, and
     `completeGlobalSol` valid on $[0, \infty)$ for all $N \ge 1$, $\delta > 0$, $\beta > 0$, and
     every initial condition $v_0 \in [0, 1]^N$ (including $R_0 \le 1$, $a_0 = 0$,
     $a_0 \ge 1 - \delta/(\beta N)$, and $v_{\mathrm{ker}}(0) = 0$).
3. **Hyperbolic form on the valid domain (`complete_graph_solution_tanh`) and errata**:
   - Exact algebraic equivalence with `completeC1` ($\tanh/\mathrm{artanh}$) and `completeC2`
     ($e^{-\Phi t} \mathrm{sech}$) on the valid domain $R_0 > 1$,
     $0 < a_0 < 1 - \delta/(\beta N)$, and $v_{\mathrm{ker}}(0) \ne 0$, plus explicit
     counterexamples (`theorem4_domain_errata_counterexamples`) showing where the unguarded
     hyperbolic formula in `main.tex:540-564` fails outside that domain.

## Main declarations

* `Papers.«arxiv-2102.13151».completeGraphMatrix`, `Papers.«arxiv-2102.13151».completeKerProj`,
  `Papers.«arxiv-2102.13151».completeEndemicVec`
* `Papers.«arxiv-2102.13151».completeViralSlope`, `Papers.«arxiv-2102.13151».completeUpsilon1`,
  `Papers.«arxiv-2102.13151».completePhi`, `Papers.«arxiv-2102.13151».completeUpsilon2`,
  `Papers.«arxiv-2102.13151».completeC1`, `Papers.«arxiv-2102.13151».completeC2`
* `Papers.«arxiv-2102.13151».completeGlobalAvg`, `Papers.«arxiv-2102.13151».completeGlobalC2`,
  `Papers.«arxiv-2102.13151».completeGlobalSol`
* `Papers.«arxiv-2102.13151».complete_graph_solution_global`,
  `Papers.«arxiv-2102.13151».complete_graph_global_eq_tanh_on_valid_domain`,
  `Papers.«arxiv-2102.13151».complete_graph_solution_tanh`,
  `Papers.«arxiv-2102.13151».theorem4_domain_errata_counterexamples`

## Source correspondence

* `\label{theorem:complete_graph_solution}`, `\label{c_1_closedform}`, `\label{c_2_closedform}`,
  `\label{kjbnkjnsdfaserwfaerfaedrfaerf}`, `\label{appendix:complete_graph_solution}`
  (`main.tex:540-568, 1852-1943`): `completeGraphMatrix`, `completeKerProj`,
  `completeEndemicVec`, `completeViralSlope`, `completeUpsilon1`, `completePhi`,
  `completeUpsilon2`, `completeC1`, `completeC2`, `complete_graph_solution_tanh`,
  `complete_graph_solution_global`, `complete_graph_global_eq_tanh_on_valid_domain`,
  `theorem4_domain_errata_counterexamples`

## Formalization notes

* In `\label{theorem:complete_graph_solution}` (`main.tex:540-564`), the stated
  $\tanh/\mathrm{artanh}/\mathrm{sech}$ formula is claimed for all initial states
  $v(0) \in [0, 1]^N$ without restricting $R_0 > 1$, $0 < a_0 < 1 - \delta / (\beta N)$, or
  $v_{\mathrm{ker}}(0) \ne 0$. Outside this domain, `Real.artanh` is evaluated outside $(-1, 1)$,
  `completeEndemicVec` has nonpositive entries when $R_0 \le 1$, or
  $\|v_{\mathrm{ker}}(0)\|_2^2 = 0$ (`theorem4_domain_errata_counterexamples`), whereas
  `complete_graph_solution_global` provides an exact closed-form solution on all of $[0, 1]^N$
  for all $\delta > 0$, $\beta > 0$, and $N \ge 1$.
* In the proof (`main.tex:1875`), the argument of $\mathrm{artanh}$ is printed as the vector ratio
  $2 \frac{v(0)}{v_\infty} - 1$ rather than $2 \frac{v_\infty^T v(0)}{\|v_\infty\|_2^2} - 1$.
-/

public section

namespace Papers.arxiv_2102_13151

open Set Matrix Filter
open scoped RealInnerProductSpace

/-! ### Complete graph matrix, single-cell partition, and projections -/

/-- Complete-graph infection rate matrix $B = \beta u u^T \in \mathbb{R}^{N \times N}$ with
entries $B_{ij} = \beta$ for all $i, j$. -/
def completeGraphMatrix (N : ℕ) (β : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ ↦ β

theorem completeGraphMatrix_def (N : ℕ) (β : ℝ) :
    completeGraphMatrix N β = Matrix.of fun _ _ ↦ β := by rfl

@[simp, grind =]
theorem completeGraphMatrix_apply (N : ℕ) (β : ℝ) (i j : Fin N) :
    completeGraphMatrix N β i j = β := by rfl

/-- The complete-graph infection rate matrix is symmetric. -/
theorem isSymm_completeGraphMatrix (N : ℕ) (β : ℝ) :
    (completeGraphMatrix N β).IsSymm := by
  ext i j; rfl

/-- For $\beta > 0$, `completeGraphMatrix N β` is irreducible. -/
theorem isIrreducible_completeGraphMatrix {N : ℕ} {β : ℝ} (hβ : 0 < β) :
    (completeGraphMatrix N β).IsIrreducible := by
  have hnn : ∀ i j : Fin N, 0 ≤ completeGraphMatrix N β i j := fun _ _ ↦ hβ.le
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j; refine ⟨1, Nat.one_pos, ?_⟩
  simpa [completeGraphMatrix_apply] using hβ

/-- Linear action of the complete-graph matrix:
$B x = \left(\beta \sum_{j=1}^N x_j\right) u$. -/
theorem toEuclideanLin_completeGraphMatrix {N : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    (completeGraphMatrix N β).toEuclideanLin x = (β * ∑ j : Fin N, x j) • allOnesVec N := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- Single-cell partition $\pi = \{\{1, \dots, N\}\}$ on $N > 0$ nodes. -/
def trivialSingleCellPartition (N : ℕ) (hN : 0 < N) : NodePartition N 1 where
  cell := fun _ ↦ Finset.univ
  isNodePartition :=
    ⟨fun _ ↦ Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN),
      fun l p hne ↦ absurd (Subsingleton.elim l p) hne,
      by ext i; simp⟩

/-- `completeGraphMatrix N β` is block-constant for the single-cell partition. -/
theorem isBlockConstantMatrix_completeGraphMatrix {N : ℕ} (hN : 0 < N) (β : ℝ) :
    (trivialSingleCellPartition N hN).IsBlockConstantMatrix (completeGraphMatrix N β) := by
  rw [NodePartition.isBlockConstantMatrix_iff]
  intro _ _ _ _ _ _ _ _ _ _; rfl

/-- The single-cell partition is equitable for `completeGraphMatrix N β`. -/
theorem isEquitable_completeGraphMatrix {N : ℕ} (hN : 0 < N) (β : ℝ) :
    (trivialSingleCellPartition N hN).IsEquitable (completeGraphMatrix N β) :=
  (isBlockConstantMatrix_completeGraphMatrix hN β).isEquitable

/-- The $1 \times 1$ quotient matrix of `completeGraphMatrix N β` equals $(N \beta)$. -/
theorem quotientMatrix_completeGraphMatrix {N : ℕ} (hN : 0 < N) (β : ℝ) :
    (trivialSingleCellPartition N hN).quotientMatrix (completeGraphMatrix N β) =
      Matrix.of fun _ _ ↦ (N : ℝ) * β := by
  ext p l
  rw [NodePartition.quotientMatrix_apply]
  simp [trivialSingleCellPartition, completeGraphMatrix_apply]

/-- Orthogonally projected initial kernel component
$v_{\mathrm{ker}}(0) = \left(I - \frac{1}{N} u u^T\right) v_0$. -/
noncomputable def completeKerProj {N : ℕ} (v₀ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  v₀ - ((N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i) • allOnesVec N

theorem completeKerProj_def {N : ℕ} (v₀ : EuclideanSpace ℝ (Fin N)) :
    completeKerProj v₀ = v₀ - ((N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i) • allOnesVec N := by rfl

@[simp, grind =]
theorem completeKerProj_apply {N : ℕ} (v₀ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    completeKerProj v₀ i = v₀ i - (N : ℝ)⁻¹ * ∑ j : Fin N, v₀ j := by
  rw [completeKerProj_def, PiLp.sub_apply, PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one]

/-- When $N > 0$, `completeKerProj v₀` is orthogonal to the all-ones vector $u$, i.e., its
coordinates sum to zero. -/
theorem inner_allOnesVec_completeKerProj {N : ℕ} (hN : 0 < N) (v₀ : EuclideanSpace ℝ (Fin N)) :
    ⟪allOnesVec N, completeKerProj v₀⟫ = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, allOnesVec_apply, mul_one, completeKerProj_apply,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hNne]
  ring

/-- When $N > 0$, `completeKerProj v₀` lies in the kernel of `completeGraphMatrix N β`. -/
theorem toEuclideanLin_completeGraphMatrix_completeKerProj {N : ℕ} (hN : 0 < N) (β : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin N)) :
    (completeGraphMatrix N β).toEuclideanLin (completeKerProj v₀) = 0 := by
  have hsum : ∑ j : Fin N, completeKerProj v₀ j = 0 := by
    have h := inner_allOnesVec_completeKerProj hN v₀
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using h
  rw [toEuclideanLin_completeGraphMatrix, hsum, mul_zero, zero_smul]

/-- Inner product identity $\langle v_{\mathrm{ker}}(0), v_0 \rangle = \|v_{\mathrm{ker}}(0)\|_2^2$
for $N > 0$. -/
theorem inner_completeKerProj_self {N : ℕ} (hN : 0 < N) (v₀ : EuclideanSpace ℝ (Fin N)) :
    ⟪completeKerProj v₀, v₀⟫ = ‖completeKerProj v₀‖ ^ 2 := by
  let a₀ : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i
  have hsplit : v₀ = a₀ • allOnesVec N + completeKerProj v₀ := by
    ext i; simp [a₀, completeKerProj_apply]
  nth_rw 2 [hsplit]
  have h0 : ⟪completeKerProj v₀, allOnesVec N⟫ = 0 := by
    rw [real_inner_comm]; exact inner_allOnesVec_completeKerProj hN v₀
  rw [inner_add_right, inner_smul_right, h0, mul_zero, zero_add, real_inner_self_eq_norm_sq]

/-- For $N > 0$, $\delta > 0$, $\beta > 0$, the basic reproduction number on the complete graph
equals $R_0 = \beta N / \delta$. -/
theorem nimfaBasicReproductionNumber_completeGraphMatrix {N : ℕ} (hN : 0 < N) {δ β : ℝ}
    (hδ : 0 < δ) (hβ : 0 < β) :
    nimfaBasicReproductionNumber (fun _ : Fin N ↦ δ) (completeGraphMatrix N β) =
      (β * N) / δ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hB_irr := isIrreducible_completeGraphMatrix (N := N) hβ
  have hM_irr := isIrreducible_inv_curingMatrix_mul (fun _ ↦ hδ) hB_irr
  have hMeig : ((curingMatrix (fun _ : Fin N ↦ δ))⁻¹ * completeGraphMatrix N β) *ᵥ
      (fun _ : Fin N ↦ (1 : ℝ)) = ((β * N) / δ) • (fun _ : Fin N ↦ (1 : ℝ)) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, inv_curingMatrix_mul_apply (fun _ ↦ hδ.ne'),
      completeGraphMatrix_apply, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Pi.smul_apply, smul_eq_mul]
    field_simp [hδ.ne']
  rw [nimfaBasicReproductionNumber_def, ← Matrix.perronRoot_def]
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hM_irr (by positivity)
    (fun _ ↦ zero_lt_one) hMeig

/-! ### Theorem 4 scalar parameters and endemic vector -/

/-- Candidate endemic steady-state vector $v_\infty = \left(1 - \frac{\delta}{\beta N}\right) u$
displayed in Theorem 4 (`main.tex:545`). -/
noncomputable def completeEndemicVec (N : ℕ) (δ β : ℝ) : EuclideanSpace ℝ (Fin N) :=
  (1 - δ / (β * N)) • allOnesVec N

theorem completeEndemicVec_def (N : ℕ) (δ β : ℝ) :
    completeEndemicVec N δ β = (1 - δ / (β * N)) • allOnesVec N := by rfl

@[simp, grind =]
theorem completeEndemicVec_apply (N : ℕ) (δ β : ℝ) (i : Fin N) :
    completeEndemicVec N δ β i = 1 - δ / (β * N) := by
  rw [completeEndemicVec_def, PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one]

/-- When $\delta > 0$, $\beta > 0$, and $R_0 > 1$ ($\delta < \beta N$),
`completeEndemicVec N δ β` coincides with
`endemicEquilibrium (fun _ ↦ δ) (completeGraphMatrix N β)`. -/
theorem completeEndemicVec_eq_endemicEquilibrium {N : ℕ} {δ β : ℝ}
    (hδ : 0 < δ) (hβ : 0 < β)
    (hR0 : 1 < nimfaBasicReproductionNumber (fun _ : Fin N ↦ δ) (completeGraphMatrix N β)) :
    completeEndemicVec N δ β =
      endemicEquilibrium (fun _ : Fin N ↦ δ) (completeGraphMatrix N β) := by
  have hrow (i : Fin N) : ∑ k : Fin N, completeGraphMatrix N β i k = β * N := by
    simp [completeGraphMatrix_apply, Finset.sum_const, nsmul_eq_mul, mul_comm]
  obtain ⟨_, _, hformula⟩ := endemicEquilibrium_of_isRegularMatrix hδ
    (isIrreducible_completeGraphMatrix hβ) hrow hR0
  exact hformula.symm

/-- Projection identity from `main.tex:1895-1904`:
$v_{\mathrm{ker}}(0) = v_0 - \frac{\langle v_\infty, v_0 \rangle}{\|v_\infty\|_2^2} v_\infty$
whenever $N > 0$, $\beta \ne 0$, and $\beta N \ne \delta$. -/
theorem completeKerProj_eq_sub_proj {N : ℕ} (hN : 0 < N) {δ β : ℝ} (hβ : β ≠ 0)
    (hw : β * N - δ ≠ 0) (v₀ : EuclideanSpace ℝ (Fin N)) :
    completeKerProj v₀ =
      v₀ - (⟪completeEndemicVec N δ β, v₀⟫ / ‖completeEndemicVec N δ β‖ ^ 2) •
        completeEndemicVec N δ β := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hvstar_ne : 1 - δ / (β * N) ≠ 0 := by
    rw [ne_eq, sub_eq_zero, eq_comm, div_eq_iff (mul_ne_zero hβ hNne)]
    intro heq; exact hw (by linarith)
  have hinner : ⟪completeEndemicVec N δ β, v₀⟫ = (1 - δ / (β * N)) * ∑ i : Fin N, v₀ i := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, completeEndemicVec_apply]
    rw [← Finset.sum_mul, mul_comm]
  have hnorm : ‖completeEndemicVec N δ β‖ ^ 2 = (1 - δ / (β * N)) ^ 2 * N := by
    rw [completeEndemicVec_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_allOnesVec_sq]
  ext i
  simp only [completeKerProj_apply, PiLp.sub_apply, PiLp.smul_apply, completeEndemicVec_apply,
    smul_eq_mul]
  rw [hinner, hnorm]
  have hc (vstar : ℝ) (hvs : vstar ≠ 0) :
      v₀ i - vstar * (∑ j : Fin N, v₀ j) / (vstar ^ 2 * N) * vstar =
        v₀ i - (N : ℝ)⁻¹ * ∑ j : Fin N, v₀ j := by
    field_simp [hNne, hvs]
  exact (hc _ hvstar_ne).symm

/-- The viral slope $w = \beta N - \delta$. -/
def completeViralSlope (N : ℕ) (δ β : ℝ) : ℝ :=
  β * N - δ

theorem completeViralSlope_def (N : ℕ) (δ β : ℝ) :
    completeViralSlope N δ β = β * N - δ := by rfl

/-- The initial phase constant
$\Upsilon_1(0) = \mathrm{artanh}\left(2 \frac{\langle v_\infty, v_0 \rangle}
{\|v_\infty\|_2^2} - 1\right)$
of Theorem 4 (`main.tex:555`). -/
noncomputable def completeUpsilon1 (N : ℕ) (δ β : ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.artanh (2 * (⟪completeEndemicVec N δ β, v₀⟫ / ‖completeEndemicVec N δ β‖ ^ 2) - 1)

theorem completeUpsilon1_def (N : ℕ) (δ β : ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) :
    completeUpsilon1 N δ β v₀ =
      Real.artanh (2 * (⟪completeEndemicVec N δ β, v₀⟫ / ‖completeEndemicVec N δ β‖ ^ 2) - 1) :=
  by rfl

/-- Algebraic simplification of the `artanh` argument in `completeUpsilon1`:
$2 \frac{\langle v_\infty, v_0 \rangle}{\|v_\infty\|_2^2} - 1 = 2 \frac{a_0}{v_*} - 1$, where
$a_0 = \frac{1}{N} \sum_i v_0(i)$ and $v_* = 1 - \frac{\delta}{\beta N}$. -/
theorem completeUpsilon1_arg_eq {N : ℕ} (hN : 0 < N) {δ β : ℝ} (hβ : β ≠ 0) (hw : β * N - δ ≠ 0)
    (v₀ : EuclideanSpace ℝ (Fin N)) :
    2 * (⟪completeEndemicVec N δ β, v₀⟫ / ‖completeEndemicVec N δ β‖ ^ 2) - 1 =
      2 * (((N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i) / (1 - δ / (β * N))) - 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hvstar_ne : 1 - δ / (β * N) ≠ 0 := by
    rw [ne_eq, sub_eq_zero, eq_comm, div_eq_iff (mul_ne_zero hβ hNne)]
    intro heq; exact hw (by linarith)
  have hinner : ⟪completeEndemicVec N δ β, v₀⟫ = (1 - δ / (β * N)) * ∑ i : Fin N, v₀ i := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, completeEndemicVec_apply]
    rw [← Finset.sum_mul, mul_comm]
  have hnorm : ‖completeEndemicVec N δ β‖ ^ 2 = (1 - δ / (β * N)) ^ 2 * N := by
    rw [completeEndemicVec_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_allOnesVec_sq]
  rw [hinner, hnorm]
  have hc (vstar : ℝ) (hvs : vstar ≠ 0) :
      2 * (vstar * (∑ i : Fin N, v₀ i) / (vstar ^ 2 * N)) - 1 =
        2 * ((N : ℝ)⁻¹ * (∑ i : Fin N, v₀ i) / vstar) - 1 := by
    field_simp [hNne, hvs]
  exact hc _ hvstar_ne

/-- Membership of the `artanh` argument in $(-1, 1)$ when $R_0 > 1$ ($\delta < \beta N$) and
$0 < a_0 < 1 - \delta / (\beta N)$. -/
theorem completeUpsilon1_arg_mem_Ioo {N : ℕ} (hN : 0 < N) {δ β : ℝ} (hβ : 0 < β)
    (hsub : δ < β * N) {v₀ : EuclideanSpace ℝ (Fin N)}
    (ha0 : 0 < (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i)
    (ha1 : (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i < 1 - δ / (β * N)) :
    2 * (⟪completeEndemicVec N δ β, v₀⟫ / ‖completeEndemicVec N δ β‖ ^ 2) - 1 ∈ Ioo (-1 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [completeUpsilon1_arg_eq hN hβ.ne' (sub_ne_zero.mpr hsub.ne') v₀]
  have hvstar_pos : 0 < 1 - δ / (β * N) := by
    rw [sub_pos, div_lt_one (mul_pos hβ hNpos)]; exact hsub
  have hfrac_pos : 0 < ((N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i) / (1 - δ / (β * N)) :=
    div_pos ha0 hvstar_pos
  have hfrac_lt : ((N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i) / (1 - δ / (β * N)) < 1 :=
    (div_lt_one hvstar_pos).mpr ha1
  exact ⟨by linarith, by linarith⟩

/-- Scalar coefficient
$c_1(t) = \frac{1}{2}\left(1 + \tanh\left(\frac{w}{2} t + \Upsilon_1(0)\right)\right)$
of Theorem 4 (`\label{c_1_closedform}`, `main.tex:551`). -/
noncomputable def completeC1 (N : ℕ) (δ β : ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + Real.tanh ((completeViralSlope N δ β / 2) * t + completeUpsilon1 N δ β v₀))

theorem completeC1_def (N : ℕ) (δ β : ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    completeC1 N δ β v₀ t =
      (1 / 2 : ℝ) *
        (1 + Real.tanh ((completeViralSlope N δ β / 2) * t + completeUpsilon1 N δ β v₀)) := by
  rfl

/-- Decay rate $\Phi = \beta N v_{\infty, i} / 2 + \delta$ of Theorem 4 (`main.tex:561`). -/
noncomputable def completePhi (N : ℕ) (δ β : ℝ) : ℝ :=
  β * N * (1 - δ / (β * N)) / 2 + δ

theorem completePhi_def (N : ℕ) (δ β : ℝ) :
    completePhi N δ β = β * N * (1 - δ / (β * N)) / 2 + δ := by rfl

/-- Simplification $\Phi = \frac{\beta N + \delta}{2} = \frac{w}{2} + \delta$ when $N > 0$ and
$\beta \ne 0$. -/
theorem completePhi_eq {N : ℕ} (hN : 0 < N) {δ β : ℝ} (hβ : β ≠ 0) :
    completePhi N δ β = completeViralSlope N δ β / 2 + δ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [completePhi_def, completeViralSlope_def]
  field_simp [hβ, hNne]

/-- Kernel amplitude constant
$\Upsilon_2(0) = \frac{\langle v_{\mathrm{ker}}(0), v_0 \rangle}{\|v_{\mathrm{ker}}(0)\|_2^2}
\cosh(\Upsilon_1(0))$
of Theorem 4 (`\label{kjbnkjnsdfaserwfaerfaedrfaerf}`, `main.tex:563`). -/
noncomputable def completeUpsilon2 (N : ℕ) (δ β : ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (⟪completeKerProj v₀, v₀⟫ / ‖completeKerProj v₀‖ ^ 2) * Real.cosh (completeUpsilon1 N δ β v₀)

theorem completeUpsilon2_def (N : ℕ) (δ β : ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) :
    completeUpsilon2 N δ β v₀ =
      (⟪completeKerProj v₀, v₀⟫ / ‖completeKerProj v₀‖ ^ 2) *
        Real.cosh (completeUpsilon1 N δ β v₀) := by rfl

/-- Scalar kernel coefficient
$c_2(t) = \Upsilon_2(0) e^{-\Phi t} \mathrm{sech}\left(\frac{w}{2} t + \Upsilon_1(0)\right)$
of Theorem 4 (`\label{c_2_closedform}`, `main.tex:559`). -/
noncomputable def completeC2 (N : ℕ) (δ β : ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  completeUpsilon2 N δ β v₀ * Real.exp (-completePhi N δ β * t) *
    (Real.cosh ((completeViralSlope N δ β / 2) * t + completeUpsilon1 N δ β v₀))⁻¹

theorem completeC2_def (N : ℕ) (δ β : ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    completeC2 N δ β v₀ t =
      completeUpsilon2 N δ β v₀ * Real.exp (-completePhi N δ β * t) *
        (Real.cosh ((completeViralSlope N δ β / 2) * t + completeUpsilon1 N δ β v₀))⁻¹ := by
  rfl

/-! ### Global closed-form solution on all of $[0, 1]^N$ for all $\delta, \beta > 0$ -/

/-- Global closed-form scalar cell average $a(t) = \frac{1}{N} \sum_{i=1}^N v_i(t)$ on the
complete graph for all $N \ge 1$, $\delta > 0$, $\beta > 0$, and $v_0 \in [0, 1]^N$:
- for $w = \beta N - \delta = 0$ ($R_0 = 1$): $a(t) = \frac{a_0}{1 + \beta N a_0 t}$;
- for $w \ne 0$ ($R_0 \ne 1$):
  $a(t) = \frac{w a_0 e^{w t}}{w + \beta N a_0 (e^{w t} - 1)}$. -/
noncomputable def completeGlobalAvg (N : ℕ) (δ β : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  let a₀ : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i
  let w : ℝ := β * N - δ
  if w = 0 then a₀ / (1 + β * N * a₀ * t)
  else (w * a₀ * Real.exp (w * t)) / (w + β * N * a₀ * (Real.exp (w * t) - 1))

theorem completeGlobalAvg_def (N : ℕ) (δ β : ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    completeGlobalAvg N δ β v₀ t =
      let a₀ : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i
      let w : ℝ := β * N - δ
      if w = 0 then a₀ / (1 + β * N * a₀ * t)
      else (w * a₀ * Real.exp (w * t)) / (w + β * N * a₀ * (Real.exp (w * t) - 1)) := by rfl

/-- Global closed-form kernel decay factor $c_{2,\mathrm{glob}}(t)$ for all $N \ge 1$,
$\delta > 0$, $\beta > 0$, and $v_0 \in [0, 1]^N$:
- for $w = \beta N - \delta = 0$: $e^{-\delta t} / (1 + \beta N a_0 t)$;
- for $w \ne 0$: $w e^{-\delta t} / (w + \beta N a_0 (e^{w t} - 1))$. -/
noncomputable def completeGlobalC2 (N : ℕ) (δ β : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  let a₀ : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i
  let w : ℝ := β * N - δ
  if w = 0 then Real.exp (-δ * t) / (1 + β * N * a₀ * t)
  else (w * Real.exp (-δ * t)) / (w + β * N * a₀ * (Real.exp (w * t) - 1))

theorem completeGlobalC2_def (N : ℕ) (δ β : ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    completeGlobalC2 N δ β v₀ t =
      let a₀ : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i
      let w : ℝ := β * N - δ
      if w = 0 then Real.exp (-δ * t) / (1 + β * N * a₀ * t)
      else (w * Real.exp (-δ * t)) / (w + β * N * a₀ * (Real.exp (w * t) - 1)) := by rfl

/-- Global closed-form trajectory $v_{\mathrm{glob}}(t) = a(t) u + c_{2,\mathrm{glob}}(t)
v_{\mathrm{ker}}(0)$ on the complete graph across all regimes ($R_0 < 1$, $R_0 = 1$, $R_0 > 1$)
and every $v_0 \in [0, 1]^N$. -/
noncomputable def completeGlobalSol (N : ℕ) (δ β : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  completeGlobalAvg N δ β v₀ t • allOnesVec N +
    completeGlobalC2 N δ β v₀ t • completeKerProj v₀

theorem completeGlobalSol_def (N : ℕ) (δ β : ℝ) (v₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    completeGlobalSol N δ β v₀ t =
      completeGlobalAvg N δ β v₀ t • allOnesVec N +
        completeGlobalC2 N δ β v₀ t • completeKerProj v₀ := by rfl

private theorem avg_mem_Icc_of_mem_Icc {N : ℕ} (hN : 0 < N) {v₀ : EuclideanSpace ℝ (Fin N)}
    (hv₀ : ∀ i, v₀ i ∈ Icc (0 : ℝ) 1) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i ∈ Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun i _ ↦ (hv₀ i).1), ?_⟩
  have hsum : ∑ i : Fin N, v₀ i ≤ N := by
    calc ∑ i : Fin N, v₀ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hv₀ i).2
      _ = N := by simp
  calc (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i ≤ (N : ℝ)⁻¹ * N :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
    _ = 1 := inv_mul_cancel₀ hNpos.ne'

private theorem denom_crit_ne_zero {N : ℕ} (_hN : 0 < N) {β a₀ t : ℝ} (hβ : 0 < β)
    (ha₀ : 0 ≤ a₀) (ht : 0 ≤ t) :
    1 + β * N * a₀ * t ≠ 0 := by
  have hprod : 0 ≤ β * N * a₀ * t :=
    mul_nonneg (mul_nonneg (mul_nonneg hβ.le (Nat.cast_nonneg N)) ha₀) ht
  linarith

private theorem denom_noncrit_ne_zero {N : ℕ} {δ β a₀ t : ℝ} (_hδ : 0 < δ) (hβ : 0 < β)
    (ha₀ : 0 ≤ a₀) (hw : β * N - δ ≠ 0) (ht : 0 ≤ t) :
    (β * N - δ) + β * N * a₀ * (Real.exp ((β * N - δ) * t) - 1) ≠ 0 := by
  set w : ℝ := β * N - δ
  rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
  · have hexp_le : Real.exp (w * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hw_neg.le ht)
    have hterm : β * N * a₀ * (Real.exp (w * t) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hβ.le (Nat.cast_nonneg N)) ha₀)
        (sub_nonpos.mpr hexp_le)
    linarith
  · have hexp_ge : 1 ≤ Real.exp (w * t) := Real.one_le_exp (mul_nonneg hw_pos.le ht)
    have hterm : 0 ≤ β * N * a₀ * (Real.exp (w * t) - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hβ.le (Nat.cast_nonneg N)) ha₀) (sub_nonneg.mpr hexp_ge)
    linarith

private theorem hasDerivAt_completeGlobalAvg {N : ℕ} (hN : 0 < N) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : 0 < β) {v₀ : EuclideanSpace ℝ (Fin N)} (hv₀ : ∀ i, v₀ i ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (completeGlobalAvg N δ β v₀)
      (-δ * completeGlobalAvg N δ β v₀ t +
        (1 - completeGlobalAvg N δ β v₀ t) * (β * N * completeGlobalAvg N δ β v₀ t)) t := by
  set a₀ : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i
  have ha₀_mem := avg_mem_Icc_of_mem_Icc hN hv₀
  set w : ℝ := β * N - δ
  by_cases hw : w = 0
  · have hfn : completeGlobalAvg N δ β v₀ = fun s ↦ a₀ / (1 + β * N * a₀ * s) := by
      ext s; simp [completeGlobalAvg_def, a₀, w, hw]
    rw [hfn]
    have hden_ne : 1 + β * N * a₀ * t ≠ 0 := denom_crit_ne_zero hN hβ ha₀_mem.1 ht
    have hden_deriv : HasDerivAt (fun s : ℝ ↦ 1 + β * N * a₀ * s) (β * N * a₀) t := by
      simpa using ((hasDerivAt_id t).const_mul (β * N * a₀)).const_add 1
    refine ((hasDerivAt_const t a₀).div hden_deriv hden_ne).congr_deriv ?_
    have hw' : δ = β * N := by linarith
    rw [hw']
    field_simp [hden_ne]
    ring
  · have hfn : completeGlobalAvg N δ β v₀ =
        fun s ↦ (w * a₀ * Real.exp (w * s)) / (w + β * N * a₀ * (Real.exp (w * s) - 1)) := by
      ext s; simp [completeGlobalAvg_def, a₀, w, hw]
    rw [hfn]
    have hden_ne := denom_noncrit_ne_zero hδ hβ ha₀_mem.1 hw ht
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (w * s)) (Real.exp (w * t) * w) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul w).exp
    have hnum : HasDerivAt (fun s : ℝ ↦ w * a₀ * Real.exp (w * s))
        (w * a₀ * (Real.exp (w * t) * w)) t := hexp.const_mul (w * a₀)
    have hden : HasDerivAt (fun s : ℝ ↦ w + β * N * a₀ * (Real.exp (w * s) - 1))
        (β * N * a₀ * (Real.exp (w * t) * w)) t :=
      ((hexp.sub_const 1).const_mul (β * N * a₀)).const_add w
    have hδ_eq : δ = β * N - w := by ring
    have h_alg (e d : ℝ) (hd : d ≠ 0) :
        (w * a₀ * (e * w) * d - w * a₀ * e * (β * N * a₀ * (e * w))) / d ^ 2 =
          -(β * N - w) * (w * a₀ * e / d) +
            (1 - w * a₀ * e / d) * (β * N * (w * a₀ * e / d)) := by
      field_simp; ring
    rw [hδ_eq]
    exact (hnum.div hden hden_ne).congr_deriv (h_alg _ _ hden_ne)

private theorem hasDerivAt_completeGlobalC2 {N : ℕ} (hN : 0 < N) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : 0 < β) {v₀ : EuclideanSpace ℝ (Fin N)} (hv₀ : ∀ i, v₀ i ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (completeGlobalC2 N δ β v₀)
      (-(δ + β * N * completeGlobalAvg N δ β v₀ t) * completeGlobalC2 N δ β v₀ t) t := by
  set a₀ : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i
  have ha₀_mem := avg_mem_Icc_of_mem_Icc hN hv₀
  set w : ℝ := β * N - δ
  by_cases hw : w = 0
  · have hfnC2 : completeGlobalC2 N δ β v₀ =
        fun s ↦ Real.exp (-δ * s) / (1 + β * N * a₀ * s) := by
      ext s; simp [completeGlobalC2_def, a₀, w, hw]
    have havg : completeGlobalAvg N δ β v₀ t = a₀ / (1 + β * N * a₀ * t) := by
      simp [completeGlobalAvg_def, a₀, w, hw]
    rw [hfnC2, havg]
    have hden_ne : 1 + β * N * a₀ * t ≠ 0 := denom_crit_ne_zero hN hβ ha₀_mem.1 ht
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-δ * s)) (Real.exp (-δ * t) * (-δ)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-δ)).exp
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + β * N * a₀ * s) (β * N * a₀) t := by
      simpa using ((hasDerivAt_id t).const_mul (β * N * a₀)).const_add 1
    have h_alg (e d : ℝ) (hd : d ≠ 0) :
        (e * -δ * d - e * (β * N * a₀)) / d ^ 2 = -(δ + β * N * (a₀ / d)) * (e / d) := by
      field_simp; ring
    exact (hexp.div hden hden_ne).congr_deriv (h_alg _ _ hden_ne)
  · have hfnC2 : completeGlobalC2 N δ β v₀ =
        fun s ↦ (w * Real.exp (-δ * s)) / (w + β * N * a₀ * (Real.exp (w * s) - 1)) := by
      ext s; simp [completeGlobalC2_def, a₀, w, hw]
    have havg : completeGlobalAvg N δ β v₀ t =
        (w * a₀ * Real.exp (w * t)) / (w + β * N * a₀ * (Real.exp (w * t) - 1)) := by
      simp [completeGlobalAvg_def, a₀, w, hw]
    rw [hfnC2, havg]
    have hden_ne := denom_noncrit_ne_zero hδ hβ ha₀_mem.1 hw ht
    have hexp_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-δ * s))
        (Real.exp (-δ * t) * (-δ)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-δ)).exp
    have hexp_w : HasDerivAt (fun s : ℝ ↦ Real.exp (w * s)) (Real.exp (w * t) * w) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul w).exp
    have hnum := hexp_neg.const_mul w
    have hden : HasDerivAt (fun s : ℝ ↦ w + β * N * a₀ * (Real.exp (w * s) - 1))
        (β * N * a₀ * (Real.exp (w * t) * w)) t :=
      ((hexp_w.sub_const 1).const_mul (β * N * a₀)).const_add w
    have h_alg (e₁ e₂ d : ℝ) (hd : d ≠ 0) :
        (w * (e₁ * -δ) * d - w * e₁ * (β * N * a₀ * (e₂ * w))) / d ^ 2 =
          -(δ + β * N * (w * a₀ * e₂ / d)) * (w * e₁ / d) := by
      field_simp; ring
    exact (hnum.div hden hden_ne).congr_deriv (h_alg _ _ _ hden_ne)

/-- **Global closed-form solution of NIMFA on the complete graph**: for every $N \ge 1$,
$\delta > 0$, $\beta > 0$, and every initial viral state $v_0 \in [0, 1]^N$ (in all regimes
$R_0 < 1$, $R_0 = 1$, and $R_0 > 1$, including $a_0 = 0$, $a_0 \ge 1 - \delta/(\beta N)$, and
$v_{\mathrm{ker}}(0) = 0$), `completeGlobalSol N δ β v₀` satisfies $v(0) = v_0$, remains in
$[0, 1]^N$ for all $t \ge 0$, solves NIMFA on $[0, \infty)$ with projections onto
$\mathcal{V}_\pi$ and $\mathcal{V}_\pi^\perp = \ker B$ equal to `completeGlobalAvg` and
`completeGlobalC2 • completeKerProj v₀`, and agrees on $[0, \infty)$ with every NIMFA trajectory
starting from $v_0$. -/
theorem complete_graph_solution_global {N : ℕ} (hN : 0 < N) {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    {v₀ : EuclideanSpace ℝ (Fin N)} (hv₀ : ∀ i, v₀ i ∈ Icc (0 : ℝ) 1) :
    let B := completeGraphMatrix N β
    let δvec : Fin N → ℝ := fun _ ↦ δ
    let v_glob := completeGlobalSol N δ β v₀
    let π := trivialSingleCellPartition N hN
    v_glob 0 = v₀ ∧
      IsNimfaSolutionOn δvec B v_glob (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N, v_glob t i ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ici (0 : ℝ),
        π.partitionSubspace.starProjection (v_glob t) =
          completeGlobalAvg N δ β v₀ t • allOnesVec N ∧
        v_glob t - π.partitionSubspace.starProjection (v_glob t) =
          completeGlobalC2 N δ β v₀ t • completeKerProj v₀) ∧
      (∀ v : ℝ → EuclideanSpace ℝ (Fin N),
        v 0 = v₀ → IsNimfaSolutionOn δvec B v (Ici 0) → EqOn v v_glob (Ici 0)) := by
  intro B δvec v_glob π
  have havg0 : completeGlobalAvg N δ β v₀ 0 = (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i := by
    by_cases hw : β * N - δ = 0 <;> simp [completeGlobalAvg_def, hw]
  have hc20 : completeGlobalC2 N δ β v₀ 0 = 1 := by
    by_cases hw : β * N - δ = 0 <;> simp [completeGlobalC2_def, hw]
  have hv0_eq : v_glob 0 = v₀ := by
    ext i
    simp [v_glob, completeGlobalSol_def, havg0, hc20, completeKerProj_apply]
  have hsol : IsNimfaSolutionOn δvec B v_glob (Ici 0) := by
    rw [isNimfaSolutionOn_iff]
    intro t (ht : 0 ≤ t)
    have hda := hasDerivAt_completeGlobalAvg hN hδ hβ hv₀ ht
    have hdc2 := hasDerivAt_completeGlobalC2 hN hδ hβ hv₀ ht
    have hdv := (hda.smul_const (allOnesVec N)).add (hdc2.smul_const (completeKerProj v₀))
    have hsum_ker : ∑ j : Fin N, completeKerProj v₀ j = 0 := by
      have h := inner_allOnesVec_completeKerProj hN v₀
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using h
    have hfield : nimfaField δvec B (v_glob t) =
        (-δ * completeGlobalAvg N δ β v₀ t +
          (1 - completeGlobalAvg N δ β v₀ t) * (β * N * completeGlobalAvg N δ β v₀ t)) •
            allOnesVec N +
        (-(δ + β * N * completeGlobalAvg N δ β v₀ t) * completeGlobalC2 N δ β v₀ t) •
            completeKerProj v₀ := by
      ext i
      have hsum : ∑ j : Fin N, B i j * v_glob t j = β * N * completeGlobalAvg N δ β v₀ t := by
        simp only [B, completeGraphMatrix_apply, v_glob, completeGlobalSol_def, PiLp.add_apply,
          PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one, ← Finset.mul_sum,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_ker,
          mul_zero, add_zero]
        ring
      rw [nimfaField_apply, hsum]
      simp only [δvec, v_glob, completeGlobalSol_def, PiLp.add_apply, PiLp.smul_apply,
        allOnesVec_apply, smul_eq_mul, mul_one]
      ring
    exact (hfield ▸ hdv).hasDerivWithinAt
  have hmem_Icc : ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin N, v_glob t i ∈ Icc (0 : ℝ) 1 := fun t ht i ↦
    mem_Icc_of_isNimfaSolution_Ioo (fun _ ↦ hδ.le) (fun _ _ ↦ hβ.le)
      (hsol.continuousOn.mono Icc_subset_Ici_self) (fun _ hs ↦ hsol.hasDerivAt_Ioi hs.1)
      (hv0_eq ▸ hv₀) t ⟨ht, le_rfl⟩ i
  have hproj : ∀ t ∈ Ici (0 : ℝ),
      π.partitionSubspace.starProjection (v_glob t) =
        completeGlobalAvg N δ β v₀ t • allOnesVec N ∧
      v_glob t - π.partitionSubspace.starProjection (v_glob t) =
        completeGlobalC2 N δ β v₀ t • completeKerProj v₀ := by
    intro t _
    have h1_mem : completeGlobalAvg N δ β v₀ t • allOnesVec N ∈ π.partitionSubspace := by
      rw [NodePartition.mem_partitionSubspace_iff, NodePartition.isCellConstantVec_iff]
      intro _ _ _ _ _; simp [allOnesVec_apply]
    have hker_orth : completeGlobalC2 N δ β v₀ t • completeKerProj v₀ ∈ π.partitionSubspaceᗮ := by
      refine (Submodule.mem_orthogonal' π.partitionSubspace _).mpr fun x hx ↦ ?_
      rw [NodePartition.mem_partitionSubspace_iff, NodePartition.isCellConstantVec_iff] at hx
      have hrep_eq : x = x ⟨0, hN⟩ • allOnesVec N := by
        ext i; simp [hx 0 i (Finset.mem_univ i) ⟨0, hN⟩ (Finset.mem_univ _)]
      rw [hrep_eq, real_inner_smul_left, real_inner_smul_right, real_inner_comm (allOnesVec N),
        inner_allOnesVec_completeKerProj hN v₀, mul_zero, mul_zero]
    have hp : π.partitionSubspace.starProjection (v_glob t) =
        completeGlobalAvg N δ β v₀ t • allOnesVec N := by
      dsimp only [v_glob]
      rw [completeGlobalSol_def, map_add, Submodule.starProjection_eq_self_iff.mpr h1_mem,
        (Submodule.starProjection_apply_eq_zero_iff π.partitionSubspace).mpr hker_orth, add_zero]
    refine ⟨hp, ?_⟩
    dsimp only [v_glob]
    rw [hp, completeGlobalSol_def, add_sub_cancel_left]
  exact ⟨hv0_eq, hsol, hmem_Icc, hproj,
    fun v hv0 hv_sol ↦ eqOn_of_isNimfaSolutionOn_Ici hv_sol hsol (hv0.trans hv0_eq.symm)⟩

/-! ### Equivalence with Theorem 4 hyperbolic form on its valid domain -/

/-- Exact equality between the global closed form (`completeGlobalAvg`, `completeGlobalC2`,
`completeGlobalSol`) and the hyperbolic formulas of Theorem 4 (`completeC1`, `completeC2`) on the
valid domain $R_0 > 1$ ($\delta < \beta N$), $0 < a_0 < 1 - \delta / (\beta N)$, and
$v_{\mathrm{ker}}(0) \ne 0$. -/
theorem complete_graph_global_eq_tanh_on_valid_domain {N : ℕ} (hN : 0 < N) {δ β : ℝ}
    (hβ : 0 < β) (hsub : δ < β * N) {v₀ : EuclideanSpace ℝ (Fin N)}
    (ha0 : 0 < (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i)
    (ha1 : (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i < 1 - δ / (β * N)) (t : ℝ) :
    completeGlobalAvg N δ β v₀ t • allOnesVec N =
      completeC1 N δ β v₀ t • completeEndemicVec N δ β ∧
    (completeKerProj v₀ ≠ 0 → completeGlobalC2 N δ β v₀ t = completeC2 N δ β v₀ t) ∧
    completeGlobalSol N δ β v₀ t =
      completeC1 N δ β v₀ t • completeEndemicVec N δ β +
        completeC2 N δ β v₀ t • completeKerProj v₀ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set a₀ : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i
  set w : ℝ := β * N - δ
  have hw_pos : 0 < w := sub_pos.mpr hsub
  have hvstar_pos : 0 < 1 - δ / (β * N) := by
    rw [sub_pos, div_lt_one (mul_pos hβ hNpos)]; exact hsub
  set vstar : ℝ := 1 - δ / (β * N)
  have hw_eq : w = β * N * vstar := by
    dsimp only [w, vstar]; field_simp [hβ.ne', hNpos.ne']
  have harg_Ioo := completeUpsilon1_arg_mem_Ioo hN hβ hsub ha0 ha1
  have htanh_up1 : Real.tanh (completeUpsilon1 N δ β v₀) = 2 * (a₀ / vstar) - 1 := by
    rw [completeUpsilon1_def, Real.tanh_artanh harg_Ioo,
      completeUpsilon1_arg_eq hN hβ.ne' hw_pos.ne' v₀]
  set s : ℝ := (w / 2) * t
  have h2s : 2 * s = w * t := by ring
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hexp_neg_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hcosh_s_pos : 0 < Real.cosh s := Real.cosh_pos s
  have hcosh_up1_pos : 0 < Real.cosh (completeUpsilon1 N δ β v₀) := Real.cosh_pos _
  have hexp_sq : Real.exp (w * t) = Real.exp s * Real.exp s := by
    rw [← Real.exp_add, ← two_mul, h2s]
  have hexp_inv : Real.exp (-s) = (Real.exp s)⁻¹ := Real.exp_neg s
  have htanh_s : Real.tanh s = (Real.exp (w * t) - 1) / (Real.exp (w * t) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hexp_inv, hexp_sq]
    field_simp [hexp_pos.ne']
  have hden_glob_pos : 0 < w + β * N * a₀ * (Real.exp (w * t) - 1) := by
    have h1 : w + β * N * a₀ * (Real.exp (w * t) - 1) =
        β * N * (vstar + a₀ * (Real.exp (w * t) - 1)) := by rw [hw_eq]; ring
    have h2 : vstar + a₀ * (Real.exp (w * t) - 1) =
        (vstar - a₀) + a₀ * Real.exp (w * t) := by ring
    have h3 : 0 < vstar - a₀ := sub_pos.mpr ha1
    have h4 : 0 < a₀ * Real.exp (w * t) := mul_pos ha0 (Real.exp_pos _)
    rw [h1, h2]; exact mul_pos (mul_pos hβ hNpos) (add_pos h3 h4)
  have hden_tanh_pos : 0 < 1 + Real.tanh s * Real.tanh (completeUpsilon1 N δ β v₀) := by
    have h1 : 0 < 1 - Real.tanh s := sub_pos.mpr (Real.tanh_lt_one s)
    have h2 : 0 < 1 - Real.tanh (completeUpsilon1 N δ β v₀) := sub_pos.mpr (Real.tanh_lt_one _)
    have h3 : 0 < 1 + Real.tanh s := by linarith [Real.neg_one_lt_tanh s]
    have h4 : 0 < 1 + Real.tanh (completeUpsilon1 N δ β v₀) := by
      linarith [Real.neg_one_lt_tanh (completeUpsilon1 N δ β v₀)]
    linarith [mul_pos h1 h2, mul_pos h3 h4]
  have havg_eq : completeGlobalAvg N δ β v₀ t = completeC1 N δ β v₀ t * vstar := by
    have hglob : completeGlobalAvg N δ β v₀ t =
        (w * a₀ * Real.exp (w * t)) / (w + β * N * a₀ * (Real.exp (w * t) - 1)) := by
      simp [completeGlobalAvg_def, a₀, w, hw_pos.ne']
    rw [hglob, completeC1_def, completeViralSlope_def, show w / 2 * t = s from rfl,
      Real.tanh_add, htanh_s, htanh_up1]
    have h_nz1 : Real.exp (w * t) + 1 ≠ 0 := by positivity
    have h_nz2 :
        1 + (Real.exp (w * t) - 1) / (Real.exp (w * t) + 1) * (2 * (a₀ / vstar) - 1) ≠ 0 := by
      rw [← htanh_s, ← htanh_up1]; exact hden_tanh_pos.ne'
    have h_alg (e : ℝ) (hep1 : e + 1 ≠ 0) (hd1 : w + β * N * a₀ * (e - 1) ≠ 0)
        (hd2 : 1 + (e - 1) / (e + 1) * (2 * (a₀ / vstar) - 1) ≠ 0) :
        w * a₀ * e / (w + β * N * a₀ * (e - 1)) =
          1 / 2 * (1 + ((e - 1) / (e + 1) + (2 * (a₀ / vstar) - 1)) /
            (1 + (e - 1) / (e + 1) * (2 * (a₀ / vstar) - 1))) * vstar := by
      have hden_rhs : 2 * (1 + (e - 1) / (e + 1) * (2 * (a₀ / vstar) - 1)) ≠ 0 :=
        mul_ne_zero two_ne_zero hd2
      have hrhs_rw : 1 / 2 * (1 + ((e - 1) / (e + 1) + (2 * (a₀ / vstar) - 1)) /
              (1 + (e - 1) / (e + 1) * (2 * (a₀ / vstar) - 1))) * vstar =
          (vstar * ((1 + (e - 1) / (e + 1) * (2 * (a₀ / vstar) - 1)) +
              ((e - 1) / (e + 1) + (2 * (a₀ / vstar) - 1)))) /
            (2 * (1 + (e - 1) / (e + 1) * (2 * (a₀ / vstar) - 1))) := by
        have h_one_half (A B : ℝ) (hB : B ≠ 0) :
            1 / 2 * (1 + A / B) * vstar = vstar * (B + A) / (2 * B) := by
          rw [one_add_div hB]; field_simp
        exact h_one_half _ _ hd2
      have hnum_e : (e + 1) * vstar * ((1 + (e - 1) / (e + 1) * (2 * (a₀ / vstar) - 1)) +
              ((e - 1) / (e + 1) + (2 * (a₀ / vstar) - 1))) = 4 * a₀ * e := by
        calc (e + 1) * vstar * ((1 + (e - 1) / (e + 1) * (2 * (a₀ / vstar) - 1)) +
                ((e - 1) / (e + 1) + (2 * (a₀ / vstar) - 1)))
          _ = vstar * ((e + 1) + ((e + 1) * ((e - 1) / (e + 1))) * (2 * (a₀ / vstar) - 1) +
                ((e + 1) * ((e - 1) / (e + 1)) + (e + 1) * (2 * (a₀ / vstar) - 1))) := by ring
          _ = vstar * ((e + 1) + (e - 1) * (2 * (a₀ / vstar) - 1) +
                ((e - 1) + (e + 1) * (2 * (a₀ / vstar) - 1))) := by
              rw [mul_div_cancel₀ _ hep1]
          _ = 2 * e * (2 * (vstar * (a₀ / vstar))) := by ring
          _ = 4 * a₀ * e := by rw [mul_div_cancel₀ _ hvstar_pos.ne']; ring
      have hden_e : (e + 1) * vstar * (2 * (1 + (e - 1) / (e + 1) * (2 * (a₀ / vstar) - 1))) =
          4 * (vstar + a₀ * (e - 1)) := by
        calc (e + 1) * vstar * (2 * (1 + (e - 1) / (e + 1) * (2 * (a₀ / vstar) - 1)))
          _ = 2 * vstar * ((e + 1) + ((e + 1) * ((e - 1) / (e + 1))) *
                (2 * (a₀ / vstar) - 1)) := by ring
          _ = 2 * vstar * ((e + 1) + (e - 1) * (2 * (a₀ / vstar) - 1)) := by
              rw [mul_div_cancel₀ _ hep1]
          _ = 2 * (vstar * (e + 1) + (e - 1) * (2 * (vstar * (a₀ / vstar)) - vstar)) := by ring
          _ = 2 * (vstar * (e + 1) + (e - 1) * (2 * a₀ - vstar)) := by
              rw [mul_div_cancel₀ _ hvstar_pos.ne']
          _ = 4 * (vstar + a₀ * (e - 1)) := by ring
      rw [hrhs_rw, div_eq_div_iff hd1 hden_rhs]
      apply mul_left_cancel₀ (mul_ne_zero hep1 hvstar_pos.ne')
      calc (e + 1) * vstar *
              (w * a₀ * e * (2 * (1 + (e - 1) / (e + 1) * (2 * (a₀ / vstar) - 1))))
        _ = w * a₀ * e * ((e + 1) * vstar *
              (2 * (1 + (e - 1) / (e + 1) * (2 * (a₀ / vstar) - 1)))) := by ring
        _ = (β * N * vstar) * a₀ * e * (4 * (vstar + a₀ * (e - 1))) := by rw [hden_e, hw_eq]
        _ = vstar * (4 * a₀ * e) * (w + β * N * a₀ * (e - 1)) := by rw [hw_eq]; ring
        _ = (e + 1) * vstar * (vstar * ((1 + (e - 1) / (e + 1) * (2 * (a₀ / vstar) - 1)) +
              ((e - 1) / (e + 1) + (2 * (a₀ / vstar) - 1))) *
              (w + β * N * a₀ * (e - 1))) := by
            rw [← hnum_e]; ring
    exact h_alg (Real.exp (w * t)) h_nz1 hden_glob_pos.ne' h_nz2
  have hc1_vec : completeGlobalAvg N δ β v₀ t • allOnesVec N =
      completeC1 N δ β v₀ t • completeEndemicVec N δ β := by
    rw [havg_eq, completeEndemicVec_def, smul_smul]
  have hc2_eq : completeKerProj v₀ ≠ 0 → completeGlobalC2 N δ β v₀ t = completeC2 N δ β v₀ t := by
    intro hker_ne
    have hglob : completeGlobalC2 N δ β v₀ t =
        (w * Real.exp (-δ * t)) / (w + β * N * a₀ * (Real.exp (w * t) - 1)) := by
      simp [completeGlobalC2_def, a₀, w, hw_pos.ne']
    have hu2_eq : completeUpsilon2 N δ β v₀ = Real.cosh (completeUpsilon1 N δ β v₀) := by
      rw [completeUpsilon2_def, inner_completeKerProj_self hN v₀,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hker_ne)), one_mul]
    have hcosh_sum : Real.cosh (s + completeUpsilon1 N δ β v₀) =
        Real.cosh s * Real.cosh (completeUpsilon1 N δ β v₀) *
          (1 + Real.tanh s * Real.tanh (completeUpsilon1 N δ β v₀)) := by
      rw [Real.cosh_add, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
      field_simp [hcosh_s_pos.ne', hcosh_up1_pos.ne']
    have hcosh_s_eq : Real.exp s * Real.cosh s = (Real.exp (w * t) + 1) / 2 := by
      rw [Real.cosh_eq, hexp_inv, mul_div_assoc', mul_add, ← hexp_sq,
        mul_inv_cancel₀ hexp_pos.ne']
    have hexp_phi : Real.exp (-completePhi N δ β * t) = Real.exp (-δ * t) * (Real.exp s)⁻¹ := by
      rw [completePhi_eq hN hβ.ne', completeViralSlope_def, show (β * N - δ) / 2 = w / 2 from rfl,
        ← Real.exp_neg s, ← Real.exp_add]
      congr 1; dsimp only [s]; ring
    rw [hglob, completeC2_def, completeViralSlope_def, hu2_eq, hexp_phi,
      show (β * N - δ) / 2 * t = s from rfl, hcosh_sum, htanh_s, htanh_up1]
    have h_nz1 : Real.exp (w * t) + 1 ≠ 0 := by positivity
    have h_nz2 :
        1 + (Real.exp (w * t) - 1) / (Real.exp (w * t) + 1) * (2 * (a₀ / vstar) - 1) ≠ 0 := by
      rw [← htanh_s, ← htanh_up1]; exact hden_tanh_pos.ne'
    have hden_rhs : Real.cosh s * Real.cosh (completeUpsilon1 N δ β v₀) *
        (1 + (Real.exp (w * t) - 1) / (Real.exp (w * t) + 1) * (2 * (a₀ / vstar) - 1)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hcosh_s_pos.ne' hcosh_up1_pos.ne') h_nz2
    have h_alg (e_wt e_s ch_s ch_u1 e_neg : ℝ) (he_s : e_s ≠ 0) (hch_u1 : ch_u1 ≠ 0)
        (hep1 : e_wt + 1 ≠ 0) (hd1 : w + β * N * a₀ * (e_wt - 1) ≠ 0)
        (hd2 : 1 + (e_wt - 1) / (e_wt + 1) * (2 * (a₀ / vstar) - 1) ≠ 0)
        (hrhs : ch_s * ch_u1 * (1 + (e_wt - 1) / (e_wt + 1) * (2 * (a₀ / vstar) - 1)) ≠ 0)
        (hprod : e_s * ch_s = (e_wt + 1) / 2) :
        w * e_neg / (w + β * N * a₀ * (e_wt - 1)) =
          ch_u1 * (e_neg * e_s⁻¹) *
            (ch_s * ch_u1 * (1 + (e_wt - 1) / (e_wt + 1) * (2 * (a₀ / vstar) - 1)))⁻¹ := by
      have h1 : (e_wt + 1) * (1 + (e_wt - 1) / (e_wt + 1) * (2 * (a₀ / vstar) - 1)) =
          (e_wt + 1) + (e_wt - 1) * (2 * (a₀ / vstar) - 1) := by
        calc (e_wt + 1) * (1 + (e_wt - 1) / (e_wt + 1) * (2 * (a₀ / vstar) - 1))
          _ = (e_wt + 1) + ((e_wt + 1) * ((e_wt - 1) / (e_wt + 1))) *
                (2 * (a₀ / vstar) - 1) := by ring
          _ = (e_wt + 1) + (e_wt - 1) * (2 * (a₀ / vstar) - 1) := by
              rw [mul_div_cancel₀ _ hep1]
      have h2 : vstar * ((e_wt + 1) + (e_wt - 1) * (2 * (a₀ / vstar) - 1)) =
          2 * (vstar + a₀ * (e_wt - 1)) := by
        calc vstar * ((e_wt + 1) + (e_wt - 1) * (2 * (a₀ / vstar) - 1))
          _ = vstar * (e_wt + 1) + (e_wt - 1) * (2 * (vstar * (a₀ / vstar)) - vstar) := by ring
          _ = vstar * (e_wt + 1) + (e_wt - 1) * (2 * a₀ - vstar) := by
              rw [mul_div_cancel₀ _ hvstar_pos.ne']
          _ = 2 * (vstar + a₀ * (e_wt - 1)) := by ring
      have hch_eq : ch_s = (e_wt + 1) / (2 * e_s) :=
        eq_div_of_mul_eq (mul_ne_zero two_ne_zero he_s) (by linarith [hprod])
      rw [← div_eq_mul_inv (ch_u1 * (e_neg * e_s⁻¹)), div_eq_div_iff hd1 hrhs, hch_eq]
      calc w * e_neg * ((e_wt + 1) / (2 * e_s) * ch_u1 *
              (1 + (e_wt - 1) / (e_wt + 1) * (2 * (a₀ / vstar) - 1)))
        _ = (β * N * vstar) * e_neg * ch_u1 / (2 * e_s) *
              ((e_wt + 1) * (1 + (e_wt - 1) / (e_wt + 1) * (2 * (a₀ / vstar) - 1))) := by
            rw [hw_eq]; ring
        _ = (β * N) * e_neg * ch_u1 / (2 * e_s) *
              (vstar * ((e_wt + 1) + (e_wt - 1) * (2 * (a₀ / vstar) - 1))) := by
            rw [h1]; ring
        _ = (β * N) * e_neg * ch_u1 / (2 * e_s) * (2 * (vstar + a₀ * (e_wt - 1))) := by
            rw [h2]
        _ = ch_u1 * (e_neg * e_s⁻¹) * (w + β * N * a₀ * (e_wt - 1)) := by
            rw [hw_eq]; field_simp [he_s]
    exact h_alg (Real.exp (w * t)) (Real.exp s) (Real.cosh s)
      (Real.cosh (completeUpsilon1 N δ β v₀)) (Real.exp (-δ * t)) hexp_pos.ne' hcosh_up1_pos.ne'
      h_nz1 hden_glob_pos.ne' h_nz2 hden_rhs hcosh_s_eq
  refine ⟨hc1_vec, hc2_eq, ?_⟩
  rw [completeGlobalSol_def, hc1_vec]
  by_cases hker : completeKerProj v₀ = 0
  · simp [hker]
  · rw [hc2_eq hker]

/-- **Theorem 4 on its valid domain** (`\label{theorem:complete_graph_solution}`,
`main.tex:540-568`, `1852-1943`): for the complete graph $B = \beta u u^T$ ($N \ge 1, \beta > 0$)
with homogeneous curing rates $\delta > 0$, in the supercritical regime
$R_0 = \beta N / \delta > 1$, for every
initial viral state $v_0 \in [0, 1]^N$ satisfying $0 < a_0 < 1 - \delta / (\beta N)$ (where
$a_0 = \frac{1}{N} \sum_i v_0(i)$) and $v_{\mathrm{ker}}(0) \ne 0$:
1. `completeEndemicVec N δ β` equals `endemicEquilibrium (fun _ ↦ δ) (completeGraphMatrix N β)`,
   the argument of `Real.artanh` lies in $(-1, 1)$, and $\|v_{\mathrm{ker}}(0)\|_2^2 \ne 0$;
2. there exists a unique NIMFA trajectory $v$ on $[0, \infty)$ starting at $v_0$, and for every
   such trajectory and every $t \ge 0$,
   $$v(t) = c_1(t) v_\infty + c_2(t) v_{\mathrm{ker}}(0),$$
   with orthogonal projections $\tilde{v}(t) = c_1(t) v_\infty$ and
   $v_{\mathrm{ker}}(t) = c_2(t) v_{\mathrm{ker}}(0)$. -/
theorem complete_graph_solution_tanh {N : ℕ} (hN : 0 < N) {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    (hR0 : 1 < nimfaBasicReproductionNumber (fun _ : Fin N ↦ δ) (completeGraphMatrix N β))
    {v₀ : EuclideanSpace ℝ (Fin N)} (hv₀ : ∀ i, v₀ i ∈ Icc (0 : ℝ) 1)
    (ha0 : 0 < (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i)
    (ha1 : (N : ℝ)⁻¹ * ∑ i : Fin N, v₀ i < 1 - δ / (β * N))
    (hker : completeKerProj v₀ ≠ 0) :
    let B := completeGraphMatrix N β
    let δvec : Fin N → ℝ := fun _ ↦ δ
    let π := trivialSingleCellPartition N hN
    let v_inf := completeEndemicVec N δ β
    let w_ker := completeKerProj v₀
    v_inf = endemicEquilibrium δvec B ∧
      2 * (⟪v_inf, v₀⟫ / ‖v_inf‖ ^ 2) - 1 ∈ Ioo (-1 : ℝ) 1 ∧
      ‖w_ker‖ ^ 2 ≠ 0 ∧
      (∃ v : ℝ → EuclideanSpace ℝ (Fin N),
        v 0 = v₀ ∧ IsNimfaSolutionOn δvec B v (Ici 0)) ∧
      ∀ v : ℝ → EuclideanSpace ℝ (Fin N),
        v 0 = v₀ → IsNimfaSolutionOn δvec B v (Ici 0) →
          ∀ t ∈ Ici (0 : ℝ),
            v t = completeC1 N δ β v₀ t • v_inf + completeC2 N δ β v₀ t • w_ker ∧
            π.partitionSubspace.starProjection (v t) = completeC1 N δ β v₀ t • v_inf ∧
            v t - π.partitionSubspace.starProjection (v t) = completeC2 N δ β v₀ t • w_ker := by
  intro B δvec π v_inf w_ker
  have hR0_eq := nimfaBasicReproductionNumber_completeGraphMatrix hN hδ hβ
  have hsub : δ < β * N := by rw [hR0_eq, one_lt_div hδ] at hR0; exact hR0
  obtain ⟨hv_glob0, hglob_sol, _, hglob_proj, huniq⟩ :=
    complete_graph_solution_global hN hδ hβ hv₀
  refine ⟨completeEndemicVec_eq_endemicEquilibrium hδ hβ hR0,
    completeUpsilon1_arg_mem_Ioo hN hβ hsub ha0 ha1,
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hker),
    ⟨completeGlobalSol N δ β v₀, hv_glob0, hglob_sol⟩, fun v hv0 hv_sol t ht ↦ ?_⟩
  have hveq : v t = completeGlobalSol N δ β v₀ t := huniq v hv0 hv_sol ht
  obtain ⟨hc1, hc2, hsol_eq⟩ :=
    complete_graph_global_eq_tanh_on_valid_domain hN hβ hsub ha0 ha1 t
  obtain ⟨hp1, hp2⟩ := hglob_proj t ht
  refine ⟨hveq.trans hsol_eq, ?_, ?_⟩
  · rw [hveq, hp1, hc1]
  · rw [hveq, hp2, hc2 hker]

/-- **Errata counterexamples for Theorem 4 (`\label{theorem:complete_graph_solution}`,
`main.tex:540-564`)**: the paper claims the $\tanh/\mathrm{artanh}/\mathrm{sech}$ formula
for all $\delta > 0$, $\beta > 0$, and arbitrary $v(0) \in [0, 1]^N$, without domain restrictions.
On $N = 2$:
1. **Subcritical regime ($R_0 = 1/2 \le 1$)**: $\beta = 1/4, \delta = 1$,
   $v_0 = (1/2, 1/2)^T \in [0, 1]^2$ gives $v_\infty = (-1, -1)^T \notin [0, 1]^2$,
   $\mathrm{artanh}$ argument $-2 \notin (-1, 1)$, and
   $\frac{1}{2}(1 + \tanh u_1) v_\infty + u_2 v_{\mathrm{ker}}(0) \ne v_0$ for all
   $u_1, u_2 \in \mathbb{R}$.
2. **Above endemic equilibrium ($R_0 = 2 > 1, a_0 > 1 - \delta/(\beta N)$)**:
   $\beta = 1, \delta = 1, v_0 = (3/4, 3/4)^T \in [0, 1]^2$ gives $\mathrm{artanh}$ argument
   $2 \notin (-1, 1)$ and $\frac{1}{2}(1 + \tanh u_1) v_\infty + u_2 v_{\mathrm{ker}}(0) \ne v_0$
   for all $u_1, u_2 \in \mathbb{R}$.
3. **Homogeneous initial state ($v_{\mathrm{ker}}(0) = 0$)**:
   $\beta = 1, \delta = 1, v_0 = (1/4, 1/4)^T \in [0, 1]^2$ satisfies
   $0 < a_0 = 1/4 < 1/2 = 1 - \delta/(\beta N)$, yet $v_{\mathrm{ker}}(0) = 0$ makes the
   denominator $\|v_{\mathrm{ker}}(0)\|_2^2 = 0$ vanish, rendering the displayed ratio defining
   $\Upsilon_2(0)$ undefined on homogeneous initial states. -/
theorem theorem4_domain_errata_counterexamples :
    (let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
     (∀ i, v₀ i ∈ Icc (0 : ℝ) 1) ∧
       nimfaBasicReproductionNumber (fun _ : Fin 2 ↦ (1 : ℝ)) (completeGraphMatrix 2 (1 / 4)) =
         1 / 2 ∧
       (∀ i : Fin 2, completeEndemicVec 2 1 (1 / 4) i = -1) ∧
       2 * (⟪completeEndemicVec 2 1 (1 / 4), v₀⟫ /
         ‖completeEndemicVec 2 1 (1 / 4)‖ ^ 2) - 1 = -2 ∧
       (2 * (⟪completeEndemicVec 2 1 (1 / 4), v₀⟫ /
         ‖completeEndemicVec 2 1 (1 / 4)‖ ^ 2) - 1) ∉ Ioo (-1 : ℝ) 1 ∧
       ∀ u₁ u₂ : ℝ,
         ((1 / 2 : ℝ) * (1 + Real.tanh u₁)) • completeEndemicVec 2 1 (1 / 4) +
           u₂ • completeKerProj v₀ ≠ v₀) ∧
    (let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 3 / 4]
     (∀ i, v₀ i ∈ Icc (0 : ℝ) 1) ∧
       nimfaBasicReproductionNumber (fun _ : Fin 2 ↦ (1 : ℝ)) (completeGraphMatrix 2 1) = 2 ∧
       2 * (⟪completeEndemicVec 2 1 1, v₀⟫ / ‖completeEndemicVec 2 1 1‖ ^ 2) - 1 = 2 ∧
       (2 * (⟪completeEndemicVec 2 1 1, v₀⟫ /
         ‖completeEndemicVec 2 1 1‖ ^ 2) - 1) ∉ Ioo (-1 : ℝ) 1 ∧
       ∀ u₁ u₂ : ℝ,
         ((1 / 2 : ℝ) * (1 + Real.tanh u₁)) • completeEndemicVec 2 1 1 +
           u₂ • completeKerProj v₀ ≠ v₀) ∧
    (let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
     (∀ i, v₀ i ∈ Icc (0 : ℝ) 1) ∧
       0 < ((2 : ℝ)⁻¹ * ∑ i : Fin 2, v₀ i) ∧
       ((2 : ℝ)⁻¹ * ∑ i : Fin 2, v₀ i) < 1 - 1 / (1 * 2) ∧
       completeKerProj v₀ = 0 ∧ ‖completeKerProj v₀‖ ^ 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    have hv₀_mem : ∀ i : Fin 2, v₀ i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
      fin_cases i <;> norm_num [v₀]
    have hR0 : nimfaBasicReproductionNumber (fun _ : Fin 2 ↦ (1 : ℝ))
        (completeGraphMatrix 2 (1 / 4)) = 1 / 2 := by
      rw [nimfaBasicReproductionNumber_completeGraphMatrix (by norm_num) zero_lt_one
        (by norm_num)]
      norm_num
    have hvinf : ∀ i : Fin 2, completeEndemicVec 2 1 (1 / 4) i = -1 := fun i ↦ by
      rw [completeEndemicVec_apply]; norm_num
    have harg : 2 * (⟪completeEndemicVec 2 1 (1 / 4), v₀⟫ /
        ‖completeEndemicVec 2 1 (1 / 4)‖ ^ 2) - 1 = -2 := by
      rw [completeUpsilon1_arg_eq (by norm_num) (by norm_num) (by norm_num) v₀]
      simp [v₀, Fin.sum_univ_two]; norm_num
    have hnot_Ioo : (2 * (⟪completeEndemicVec 2 1 (1 / 4), v₀⟫ /
        ‖completeEndemicVec 2 1 (1 / 4)‖ ^ 2) - 1) ∉ Ioo (-1 : ℝ) 1 := by
      rw [harg, mem_Ioo]; norm_num
    have hker : completeKerProj v₀ = 0 := by
      ext i; fin_cases i <;> simp [completeKerProj_apply, v₀, Fin.sum_univ_two] <;> norm_num
    have hne : ∀ u₁ u₂ : ℝ,
        ((1 / 2 : ℝ) * (1 + Real.tanh u₁)) • completeEndemicVec 2 1 (1 / 4) +
          u₂ • completeKerProj v₀ ≠ v₀ := by
      intro u₁ u₂ heq
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hker, PiLp.zero_apply, mul_zero,
        add_zero, hvinf 0] at h0
      have ht : -1 < Real.tanh u₁ := Real.neg_one_lt_tanh u₁
      have hv₀0 : v₀ 0 = 1 / 2 := by simp [v₀]
      linarith
    exact ⟨hv₀_mem, hR0, hvinf, harg, hnot_Ioo, hne⟩
  · let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 3 / 4]
    have hv₀_mem : ∀ i : Fin 2, v₀ i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
      fin_cases i <;> norm_num [v₀]
    have hR0 : nimfaBasicReproductionNumber (fun _ : Fin 2 ↦ (1 : ℝ))
        (completeGraphMatrix 2 1) = 2 := by
      rw [nimfaBasicReproductionNumber_completeGraphMatrix (by norm_num) zero_lt_one one_pos]
      norm_num
    have harg : 2 * (⟪completeEndemicVec 2 1 1, v₀⟫ /
        ‖completeEndemicVec 2 1 1‖ ^ 2) - 1 = 2 := by
      rw [completeUpsilon1_arg_eq (by norm_num) one_ne_zero (by norm_num) v₀]
      simp [v₀, Fin.sum_univ_two]; norm_num
    have hnot_Ioo : (2 * (⟪completeEndemicVec 2 1 1, v₀⟫ /
        ‖completeEndemicVec 2 1 1‖ ^ 2) - 1) ∉ Ioo (-1 : ℝ) 1 := by
      rw [harg, mem_Ioo]; norm_num
    have hker : completeKerProj v₀ = 0 := by
      ext i; fin_cases i <;> simp [completeKerProj_apply, v₀, Fin.sum_univ_two] <;> norm_num
    have hne : ∀ u₁ u₂ : ℝ,
        ((1 / 2 : ℝ) * (1 + Real.tanh u₁)) • completeEndemicVec 2 1 1 +
          u₂ • completeKerProj v₀ ≠ v₀ := by
      intro u₁ u₂ heq
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hker, PiLp.zero_apply, mul_zero,
        add_zero, completeEndemicVec_apply] at h0
      have ht : Real.tanh u₁ < 1 := Real.tanh_lt_one u₁
      have hv₀0 : v₀ 0 = 3 / 4 := by simp [v₀]
      norm_num at h0
      linarith
    exact ⟨hv₀_mem, hR0, harg, hnot_Ioo, hne⟩
  · let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
    have hv₀_mem : ∀ i : Fin 2, v₀ i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
      fin_cases i <;> norm_num [v₀]
    have ha0 : 0 < ((2 : ℝ)⁻¹ * ∑ i : Fin 2, v₀ i) := by
      simp [v₀, Fin.sum_univ_two]
    have ha1 : ((2 : ℝ)⁻¹ * ∑ i : Fin 2, v₀ i) < 1 - 1 / (1 * 2) := by
      simp [v₀, Fin.sum_univ_two]; norm_num
    have hker : completeKerProj v₀ = 0 := by
      ext i; fin_cases i <;> simp [completeKerProj_apply, v₀, Fin.sum_univ_two] <;> norm_num
    have hnorm : ‖completeKerProj v₀‖ ^ 2 = 0 := by rw [hker, norm_zero]; norm_num
    exact ⟨hv₀_mem, ha0, ha1, hker, hnorm⟩

end Papers.arxiv_2102_13151
