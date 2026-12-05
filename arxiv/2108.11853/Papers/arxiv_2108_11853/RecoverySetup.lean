module

/-
Source paper attribution (adapted work):
  Title: Lower bounds for integration and recovery in L_2
  Authors: Aicke Hinrichs, David Krieg, Erich Novak, and Jan Vybíral
  Source: arXiv:2108.11853v2, https://arxiv.org/abs/2108.11853v2
    (Journal of Complexity 72 (2022), 101662, DOI: 10.1016/j.jco.2022.101662)
  Copyright © 2022 Aicke Hinrichs, David Krieg, Erich Novak, and Jan Vybíral.
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: Provided without warranties of any kind; see Section 5 of CC BY 4.0.
  Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
  Non-endorsement: Nothing herein constitutes or implies endorsement by the original authors.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import PaperLib.Analysis.PositiveDefinite.Aronszajn
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Foundations for $L_2$-Recovery, Sampling Numbers, and Quadrature in RKHS

This module develops the functional-analytic and matrix-theoretic setup for deterministic worst-case
$L_2$-approximation and weighted numerical integration in reproducing kernel Hilbert spaces over
`[RCLike 𝕜]`:

1. **Vybíral's Schur-product rank-one lower bound**
   (`Papers.arxiv_2108_11853.posSemidef_vybiral_hadamard_conj`,
   `Papers.arxiv_2108_11853.posSemidef_hadamard_map_star_sub_vecMulVec_diag`): for any finite
   positive semidefinite matrix $M$, the entrywise modulus-squared matrix
   $(M_{jk}\overline{M_{jk}})_{j,k}$ dominates $(\# \iota)^{-1} (M_{jj} M_{kk})_{j,k}$ in the
   Loewner order.
2. **Reproducing kernel Hilbert spaces embedded in $L_2(D, \mu)$**
   (`Papers.arxiv_2108_11853.IsEmbeddedRKHS`, `Papers.arxiv_2108_11853.toLpLinearMap`,
   `Papers.arxiv_2108_11853.toLpCLM`): Closed Graph Theorem continuity of the natural mapping
   $H \to L_2(D, \mu)$, together with canonical instances on closed subspaces, finite discrete
   domains, and the infinite-dimensional identity-kernel space on $\mathbb{N}$.
3. **General linear algorithms and approximation numbers** (`Papers.arxiv_2108_11853.linearAlgCLM`,
   `Papers.arxiv_2108_11853.worstCaseApproxError`, `Papers.arxiv_2108_11853.approxNumber`,
   `Papers.arxiv_2108_11853.approxNumber_eq_iInf_linearAlg`): identification of singular values
   $a_n(H, L_2)$ with the minimal worst-case $L_2$-error over $n$-functional linear algorithms.
4. **Sampling algorithms and sampling numbers** (`Papers.arxiv_2108_11853.samplingAlgCLM`,
   `samplingNumber`, `approxNumber_le_samplingNumber`):
   minimal worst-case $L_2$-error using $n$ function evaluations and the comparison
   $a_n(H, L_2) \le g_n(H, L_2)$.
5. **Weighted integration, quadrature rules, and positive-semidefinite lower bounds**
   (`Papers.arxiv_2108_11853.quadRuleCLM`, `Papers.arxiv_2108_11853.worstCaseQuadError`,
   `Papers.arxiv_2108_11853.quadError`, `Papers.arxiv_2108_11853.intFunctional`,
   `Papers.arxiv_2108_11853.intRepresenter`, `Papers.arxiv_2108_11853.intQuadError`,
   `Papers.arxiv_2108_11853.intQuadError_le_samplingNumber`,
   `Papers.arxiv_2108_11853.sq_quadError_ge_iff_posSemidef`,
   `Papers.arxiv_2108_11853.sq_intQuadError_ge_iff_posSemidef`,
   `Papers.arxiv_2108_11853.quadError_le_of_clm_coe_eq_norm_le`,
   `Papers.arxiv_2108_11853.quadError_le_of_extension_on_set`): the integration reduction
   $e_n(H, \mathrm{INT}_h) \le g_n(H, L_2)$ for $\|h\|_2 \le 1$, the kernel-matrix
   positive-semidefiniteness equivalence for squared quadrature error lower bounds, and
   contractive/zero-extension transfer inequalities.
6. **Eventual asymptotic comparison relations** (`Papers.arxiv_2108_11853.asympLe`,
   `Papers.arxiv_2108_11853.asympGe`, `Papers.arxiv_2108_11853.asympEq`): order-of-growth relations
   $\preccurlyeq$, $\succcurlyeq$, $\asymp$ on $\mathbb{N} \to \mathbb{R}$, stability under square
   roots and squaring, and bridges to `=O[Filter.atTop]` and `=Θ[Filter.atTop]`.

## Main declarations

* `Papers.arxiv_2108_11853.posSemidef_vybiral_hadamard_conj`,
  `Papers.arxiv_2108_11853.posSemidef_hadamard_map_star_sub_vecMulVec_diag`
* `Papers.arxiv_2108_11853.IsEmbeddedRKHS`, `Papers.arxiv_2108_11853.toLpLinearMap`,
  `Papers.arxiv_2108_11853.toLpCLM`, `Papers.arxiv_2108_11853.coeFn_toLpCLM`,
  `Papers.arxiv_2108_11853.subsingleton_of_isEmpty`
* `Papers.arxiv_2108_11853.linearAlgCLM`, `Papers.arxiv_2108_11853.worstCaseApproxError`,
  `Papers.arxiv_2108_11853.worstCaseApproxError_eq_sSup`, `Papers.arxiv_2108_11853.approxNumber`,
  `Papers.arxiv_2108_11853.approxNumber_eq_iInf_linearAlg`
* `Papers.arxiv_2108_11853.samplingAlgCLM`, `Papers.arxiv_2108_11853.samplingNumber`,
  `Papers.arxiv_2108_11853.approxNumber_le_samplingNumber`
* `Papers.arxiv_2108_11853.quadRuleCLM`, `Papers.arxiv_2108_11853.worstCaseQuadError`,
  `Papers.arxiv_2108_11853.quadError`, `Papers.arxiv_2108_11853.intFunctional`,
  `Papers.arxiv_2108_11853.intRepresenter`, `Papers.arxiv_2108_11853.intQuadError`,
  `Papers.arxiv_2108_11853.intQuadError_le_samplingNumber`,
  `Papers.arxiv_2108_11853.sq_quadError_ge_iff_posSemidef`,
  `Papers.arxiv_2108_11853.sq_intQuadError_ge_iff_posSemidef`,
  `Papers.arxiv_2108_11853.quadError_le_of_clm_coe_eq_norm_le`,
  `Papers.arxiv_2108_11853.quadError_le_of_extension_on_set`
* `Papers.arxiv_2108_11853.asympLe`, `Papers.arxiv_2108_11853.asympGe`,
  `Papers.arxiv_2108_11853.asympEq`, `Papers.arxiv_2108_11853.asympLe_iff_isBigO`,
  `Papers.arxiv_2108_11853.asympEq_iff_isTheta`

## Source correspondence

* `main.tex` (arXiv:2108.11853v2):
  - Lines 95–129 (general linear and sampling algorithms, $e(A_n)$, $a_n(H, L_2)$, $g_n(H, L_2)$):
    `Papers.arxiv_2108_11853.IsEmbeddedRKHS`, `Papers.arxiv_2108_11853.toLpCLM`,
    `Papers.arxiv_2108_11853.linearAlgCLM`, `Papers.arxiv_2108_11853.worstCaseApproxError`,
    `Papers.arxiv_2108_11853.worstCaseApproxError_eq_sSup`, `Papers.arxiv_2108_11853.approxNumber`,
    `Papers.arxiv_2108_11853.approxNumber_eq_iInf_linearAlg`,
    `Papers.arxiv_2108_11853.samplingAlgCLM`, `Papers.arxiv_2108_11853.samplingNumber`.
  - Line 155 ($g_n(H, L_2) \ge a_n(H, L_2)$):
    `Papers.arxiv_2108_11853.approxNumber_le_samplingNumber`.
  - Lines 173–196 ($\mathrm{INT}_h$, quadrature formulas $Q_n$, $e_n(H, \mathrm{INT}_h)$, and
    `\label{eq:bound}`): `Papers.arxiv_2108_11853.quadRuleCLM`,
    `Papers.arxiv_2108_11853.worstCaseQuadError`, `Papers.arxiv_2108_11853.quadError`,
    `Papers.arxiv_2108_11853.intFunctional`, `Papers.arxiv_2108_11853.intRepresenter`,
    `Papers.arxiv_2108_11853.intQuadError`,
    `Papers.arxiv_2108_11853.intQuadError_le_samplingNumber`,
    `Papers.arxiv_2108_11853.intQuadError_le_samplingNumber_of_norm_eq_one`.
  - Lines 197–209 and 559–565 (`[HKNV, Proposition 1]`):
    `Papers.arxiv_2108_11853.sq_quadError_ge_iff_posSemidef`,
    `Papers.arxiv_2108_11853.sq_intQuadError_ge_iff_posSemidef`.
  - Lines 209–215 and 551–558 (`[V, Theorem 1]`):
    `Papers.arxiv_2108_11853.posSemidef_vybiral_hadamard_conj`,
    `Papers.arxiv_2108_11853.posSemidef_hadamard_map_star_sub_vecMulVec_diag`.
  - Lines 343–346 ($\asymp$, $\preccurlyeq$, $\succcurlyeq$): `Papers.arxiv_2108_11853.asympLe`,
    `Papers.arxiv_2108_11853.asympGe`, `Papers.arxiv_2108_11853.asympEq`.
  - Lines 648–651, 1280–1285, and 1331–1335 (quadrature monotonicity under norm-contractive
    inclusions and zero-extended domain embeddings):
    `Papers.arxiv_2108_11853.quadError_le_of_clm_coe_eq_norm_le`,
    `Papers.arxiv_2108_11853.quadError_le_of_extension_on_set`,
    `Papers.arxiv_2108_11853.quadError_smul`.

## Formalization notes

* In the introductory overview (`main.tex` line 202), the displayed equivalence omits the exponent
  $2$ on the left-hand side, writing $e_n(H, \mathrm{INT}_h) \ge \|h\|_H^2 - \alpha^{-1}$ rather
  than $e_n(H, \mathrm{INT}_h)^2 \ge \|h\|_H^2 - \alpha^{-1}$; the squared form is stated and used
  in `main.tex` lines 559–565 and formalized in
  `Papers.arxiv_2108_11853.sq_quadError_ge_iff_posSemidef` and
  `Papers.arxiv_2108_11853.sq_intQuadError_ge_iff_posSemidef`.
-/

public section

namespace Papers.arxiv_2108_11853

open Filter MeasureTheory ContinuousLinearMap InnerProductSpace _root_.RKHS
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix NNReal Topology

/-! ### 1. Vybíral's Schur-product rank-one lower bound -/

/-- **Vybíral's Schur-product lower bound**: for any finite positive semidefinite matrix `M` over
`𝕜`, the matrix with `(j, k)` entry `M j k * star (M j k) - (Fintype.card ι : 𝕜)⁻¹ * M j j * M k k`
is positive semidefinite. -/
theorem posSemidef_vybiral_hadamard_conj {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {M : Matrix ι ι 𝕜} (hM : M.PosSemidef) :
    (Matrix.of fun j k : ι ↦
      M j k * star (M j k) - (Fintype.card ι : 𝕜)⁻¹ * M j j * M k k).PosSemidef := by
  classical
  let A : Matrix ι ι 𝕜 := Matrix.of fun j k : ι ↦
    M j k * star (M j k) - (Fintype.card ι : 𝕜)⁻¹ * M j j * M k k
  have hdiag (j : ι) : star (M j j) = M j j := hM.isHermitian.apply j j
  have hHerm : A.IsHermitian := by
    ext j k
    simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul, star_star,
      star_inv₀, star_natCast, hdiag j, hdiag k]
    have hkj : M k j = star (M j k) := (hM.isHermitian.apply k j).symm
    rw [hkj, star_star]
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun c ↦ ?_
  obtain ⟨B, hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hM
  let Z : Matrix ι ι 𝕜 := B * Matrix.diagonal c * Bᴴ
  have hZ_entry (b a : ι) : Z b a = ∑ k : ι, B b k * c k * star (B a k) := by
    dsimp only [Z]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have hM_entry (j k : ι) : M j k = ∑ b : ι, star (B b j) * B b k := by
    simp only [hB, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hM_star (j k : ι) : star (M j k) = ∑ a : ι, B a j * star (B a k) := by
    rw [hM_entry, star_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [star_mul, star_star, mul_comm]
  have hterm1 : (∑ j : ι, ∑ k : ι, star (c j) * (M j k * star (M j k)) * c k) =
      ((∑ a : ι, ∑ b : ι, ‖Z b a‖ ^ 2 : ℝ) : 𝕜) := by
    push_cast
    simp_rw [← RCLike.conj_mul, RCLike.star_def.symm]
    calc (∑ j : ι, ∑ k : ι, star (c j) * (M j k * star (M j k)) * c k)
        = ∑ j : ι, ∑ k : ι, ∑ b : ι, ∑ a : ι,
            (star (B b j) * star (c j) * B a j) * (B b k * c k * star (B a k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hM_star j k, hM_entry j k, Finset.sum_mul, Finset.mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          ring
      _ = ∑ a : ι, ∑ b : ι,
            (∑ j : ι, star (B b j) * star (c j) * B a j) *
              (∑ k : ι, B b k * c k * star (B a k)) := by
          conv_lhs => arg 2; ext j; arg 2; ext k; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; arg 2; ext j; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ a : ι, ∑ b : ι, star (Z b a) * Z b a := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hZ_entry b a, star_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [star_mul, star_mul, star_star]
          ring
  have hZ_trace : Z.trace = ∑ k : ι, c k * M k k := by
    simp only [Matrix.trace, Matrix.diag_apply, hZ_entry, hM_entry]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hZ_trace_star : star Z.trace = ∑ j : ι, star (c j) * M j j := by
    rw [hZ_trace, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul, hdiag j, mul_comm]
  have hterm2 : (∑ j : ι, ∑ k : ι,
        star (c j) * ((Fintype.card ι : 𝕜)⁻¹ * M j j * M k k) * c k) =
      (((Fintype.card ι : ℝ)⁻¹ * ‖Z.trace‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_mul, RCLike.ofReal_pow, ← RCLike.conj_mul, ← RCLike.star_def,
      hZ_trace_star, hZ_trace, RCLike.ofReal_inv, RCLike.ofReal_natCast, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hquad : star c ⬝ᵥ (A *ᵥ c) =
      (((∑ a : ι, ∑ b : ι, ‖Z b a‖ ^ 2) -
        (Fintype.card ι : ℝ)⁻¹ * ‖Z.trace‖ ^ 2 : ℝ) : 𝕜) := by
    simp only [dotProduct, Matrix.mulVec, A, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    have hsplit : (∑ j : ι, ∑ k : ι,
          star (c j) * ((M j k * star (M j k) - (Fintype.card ι : 𝕜)⁻¹ * M j j * M k k) * c k)) =
        (∑ j : ι, ∑ k : ι, star (c j) * (M j k * star (M j k)) * c k) -
          ∑ j : ι, ∑ k : ι, star (c j) * ((Fintype.card ι : 𝕜)⁻¹ * M j j * M k k) * c k := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsplit, hterm1, hterm2, RCLike.ofReal_sub]
  rw [hquad, RCLike.ofReal_nonneg, sub_nonneg]
  have hcs : ‖Z.trace‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ a : ι, ‖Z a a‖ ^ 2 := by
    calc ‖Z.trace‖ ^ 2 = ‖∑ a : ι, Z a a‖ ^ 2 := rfl
      _ ≤ (∑ a : ι, ‖Z a a‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ fun a ↦ Z a a) 2
      _ = (∑ a : ι, (1 : ℝ) * ‖Z a a‖) ^ 2 := by simp
      _ ≤ (∑ _a : ι, (1 : ℝ) ^ 2) * ∑ a : ι, ‖Z a a‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun a ↦ ‖Z a a‖)
      _ = (Fintype.card ι : ℝ) * ∑ a : ι, ‖Z a a‖ ^ 2 := by simp
  have hinv : (Fintype.card ι : ℝ)⁻¹ * ‖Z.trace‖ ^ 2 ≤ ∑ a : ι, ‖Z a a‖ ^ 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
      simp
    · have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hpos
      calc (Fintype.card ι : ℝ)⁻¹ * ‖Z.trace‖ ^ 2
          ≤ (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * ∑ a : ι, ‖Z a a‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hcard.le)
        _ = ∑ a : ι, ‖Z a a‖ ^ 2 := inv_mul_cancel_left₀ hcard.ne' _
  exact hinv.trans (Finset.sum_le_sum fun a _ ↦
    Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖Z b a‖) (Finset.mem_univ a))

/-- Hadamard and rank-one outer-product formulation of Vybíral's Schur-product lower bound:
for `hM : M.PosSemidef`, `M ⊙ M.map star - (Fintype.card ι : 𝕜)⁻¹ • vecMulVec M.diag (star M.diag)`
is positive semidefinite. -/
theorem posSemidef_hadamard_map_star_sub_vecMulVec_diag {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {M : Matrix ι ι 𝕜} (hM : M.PosSemidef) :
    (M ⊙ M.map star -
      (Fintype.card ι : 𝕜)⁻¹ • Matrix.vecMulVec M.diag (star M.diag)).PosSemidef := by
  have heq : M ⊙ M.map star -
      (Fintype.card ι : 𝕜)⁻¹ • Matrix.vecMulVec M.diag (star M.diag) =
      Matrix.of fun j k : ι ↦
        M j k * star (M j k) - (Fintype.card ι : 𝕜)⁻¹ * M j j * M k k := by
    ext j k
    have hdiag : star (M k k) = M k k := hM.isHermitian.apply k k
    simp [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.diag_apply, hdiag, mul_assoc]
  rw [heq]
  exact posSemidef_vybiral_hadamard_conj hM

/-! ### 2. Reproducing kernel Hilbert spaces embedded in $L_2(D, \mu)$ -/

section EmbeddedRKHS

/-- Predicate asserting that every function in the scalar reproducing kernel Hilbert space `H` on
`D` defines an element of `ℒ²(D, μ)`. -/
class IsEmbeddedRKHS (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (D : Type*) [MeasurableSpace D] [RKHS 𝕜 H D 𝕜]
    (μ : Measure D) : Prop where
  /-- Every element `f : H` is `2`-integrable with respect to `μ`. -/
  memLp (f : H) : MemLp (fun x ↦ f x) 2 μ

/-- An RKHS on an empty domain is a subsingleton. -/
theorem subsingleton_of_isEmpty {𝕜 H D V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H D V]
    [IsEmpty D] : Subsingleton H :=
  ⟨fun _ _ ↦ RKHS.ext fun x ↦ isEmptyElim x⟩

/-- Any complete submodule of an RKHS embedded in `L_2(D, μ)` is also embedded in `L_2(D, μ)`. -/
instance instIsEmbeddedRKHSSubmodule {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [MeasurableSpace D] [RKHS 𝕜 H D 𝕜]
    {μ : Measure D} [IsEmbeddedRKHS 𝕜 H D μ] (H₀ : Submodule 𝕜 H) [CompleteSpace H₀] :
    IsEmbeddedRKHS 𝕜 H₀ D μ where
  memLp f := IsEmbeddedRKHS.memLp (𝕜 := 𝕜) (H := H) (D := D) (μ := μ) (f : H)

/-- On a finite discrete measurable domain equipped with a finite measure, every scalar RKHS is
embedded in `L_2(D, μ)`. -/
instance instIsEmbeddedRKHSOfFinite {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [MeasurableSpace D] [DiscreteMeasurableSpace D]
    [Finite D] [RKHS 𝕜 H D 𝕜] (μ : Measure D) [IsFiniteMeasure μ] :
    IsEmbeddedRKHS 𝕜 H D μ where
  memLp f := by
    have := Fintype.ofFinite D
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
      ((Finset.univ.sup fun x : D ↦ ‖f x‖₊ : ℝ≥0) : ℝ) (ae_of_all μ fun x ↦ ?_)
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun y : D ↦ ‖f y‖₊) (Finset.mem_univ x))

/-- On a compact space equipped with an opens-measurable structure and a finite measure, any scalar
RKHS with continuous kernel is embedded in `L_2(D, μ)`. -/
theorem IsEmbeddedRKHS.of_continuous_kernel {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] [RKHS 𝕜 H D 𝕜] (μ : Measure D)
    [IsFiniteMeasure μ] (hK : Continuous fun p : D × D ↦ kernel H p.1 p.2) :
    IsEmbeddedRKHS 𝕜 H D μ where
  memLp f := by
    have hf : Continuous f := continuous_of_continuous_kernel hK f
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all μ fun x ↦ hC x (Set.mem_univ x))

/-- Positivity of the operator-valued identity kernel on `ℕ`. -/
local instance instFactPosSemidefOneNat {𝕜 : Type*} [RCLike 𝕜] :
    Fact (TauCeti.positiveDefiniteKernelOperator (1 : Matrix ℕ ℕ 𝕜)).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator Matrix.PosSemidef.one⟩

/-- The canonical infinite-dimensional RKHS associated with the identity kernel on `ℕ` is embedded
in `L_2(ℕ, Measure.count)`. -/
instance instIsEmbeddedRKHSOfKernelOneNat (𝕜 : Type*) [RCLike 𝕜] :
    IsEmbeddedRKHS 𝕜 (OfKernel (TauCeti.positiveDefiniteKernelOperator (1 : Matrix ℕ ℕ 𝕜))) ℕ
      Measure.count where
  memLp f := by
    let K := TauCeti.positiveDefiniteKernelOperator (1 : Matrix ℕ ℕ 𝕜)
    let H := OfKernel K
    have hon : Orthonormal 𝕜 (fun n : ℕ ↦ kerFun H n 1) := by
      rw [orthonormal_iff_ite]
      intro i j
      have hk : kernel H i j 1 = (1 : Matrix ℕ ℕ 𝕜) i j := by
        rw [OfKernel.kernel_ofKernel]
        exact (TauCeti.positiveDefiniteKernelOperator_apply (1 : Matrix ℕ ℕ 𝕜) i j 1).trans
          (mul_one _)
      have hin : ⟪kerFun H i 1, kerFun H j 1⟫_𝕜 = (1 : Matrix ℕ ℕ 𝕜) i j := by
        have h := kernel_inner H j i (1 : 𝕜) 1
        have hadj : ((kernel H j i).adjoint 1 : 𝕜) = kernel H i j 1 :=
          congrArg (fun T : 𝕜 →L[𝕜] 𝕜 ↦ T 1) ((isHermitian_kernel H).apply i j)
        have hadj' := ContinuousLinearMap.adjoint_inner_right (kernel H j i) 1 1
        rw [hadj] at hadj'
        rw [← h, ← hadj', RCLike.inner_apply', map_one, one_mul, hk]
      rw [hin, Matrix.one_apply]
    have hsum : Summable fun n : ℕ ↦ ‖⟪kerFun H n 1, f⟫_𝕜‖ ^ 2 :=
      hon.inner_products_summable f
    have heval (n : ℕ) : ⟪kerFun H n 1, f⟫_𝕜 = f n := by
      rw [kerFun_inner, RCLike.inner_apply, map_one, mul_one]
    simp_rw [heval] at hsum
    rw [memLp_two_iff_integrable_sq_norm Measurable.of_discrete.aestronglyMeasurable,
      integrable_count_iff]
    simpa using hsum

variable (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] (D : Type*) [MeasurableSpace D] [RKHS 𝕜 H D 𝕜] (μ : Measure D)
  [IsEmbeddedRKHS 𝕜 H D μ]

/-- Algebraic linear map sending `f : H` to its equivalence class in `Lp 𝕜 2 μ`. -/
noncomputable def toLpLinearMap : H →ₗ[𝕜] Lp 𝕜 2 μ where
  toFun f := (IsEmbeddedRKHS.memLp (𝕜 := 𝕜) (H := H) (D := D) (μ := μ) f).toLp (fun x ↦ f x)
  map_add' f g := by
    let hf : MemLp (fun x ↦ (f x : 𝕜)) 2 μ :=
      IsEmbeddedRKHS.memLp (𝕜 := 𝕜) (H := H) (D := D) (μ := μ) f
    let hg : MemLp (fun x ↦ (g x : 𝕜)) 2 μ :=
      IsEmbeddedRKHS.memLp (𝕜 := 𝕜) (H := H) (D := D) (μ := μ) g
    let hfg : MemLp (fun x ↦ ((f + g) x : 𝕜)) 2 μ :=
      IsEmbeddedRKHS.memLp (𝕜 := 𝕜) (H := H) (D := D) (μ := μ) (f + g)
    rw [Lp.ext_iff]
    filter_upwards [hfg.coeFn_toLp,
      Lp.coeFn_add (hf.toLp (fun x ↦ f x)) (hg.toLp (fun x ↦ g x)),
      hf.coeFn_toLp, hg.coeFn_toLp] with x hfg_x hadd_x hf_x hg_x
    rw [hfg_x, coe_add, Pi.add_apply, hadd_x, Pi.add_apply, hf_x, hg_x]
  map_smul' c f := by
    let hf : MemLp (fun x ↦ (f x : 𝕜)) 2 μ :=
      IsEmbeddedRKHS.memLp (𝕜 := 𝕜) (H := H) (D := D) (μ := μ) f
    let hcf : MemLp (fun x ↦ ((c • f) x : 𝕜)) 2 μ :=
      IsEmbeddedRKHS.memLp (𝕜 := 𝕜) (H := H) (D := D) (μ := μ) (c • f)
    rw [RingHom.id_apply, Lp.ext_iff]
    filter_upwards [hcf.coeFn_toLp, Lp.coeFn_smul c (hf.toLp (fun x ↦ f x)),
      hf.coeFn_toLp] with x hcf_x hsmul_x hf_x
    rw [hcf_x, coe_smul, Pi.smul_apply, hsmul_x, Pi.smul_apply, hf_x]

/-- Unfolding equation for `Papers.arxiv_2108_11853.toLpLinearMap`. -/
theorem toLpLinearMap_apply (f : H) :
    toLpLinearMap 𝕜 H D μ f =
      (IsEmbeddedRKHS.memLp (𝕜 := 𝕜) (H := H) (D := D) (μ := μ) f).toLp (fun x ↦ f x) := by
  rfl

/-- Continuous linear embedding map `H →L[𝕜] Lp 𝕜 2 μ` obtained from `toLpLinearMap` via Banach's
Closed Graph Theorem. -/
noncomputable def toLpCLM : H →L[𝕜] Lp 𝕜 2 μ :=
  ContinuousLinearMap.ofSeqClosedGraph (g := toLpLinearMap 𝕜 H D μ) fun u f g hu hg ↦ by
    obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
    have hae_u : ∀ᵐ x ∂μ, ∀ i : ℕ, (toLpLinearMap 𝕜 H D μ (u (ns i)) : D → 𝕜) x = u (ns i) x :=
      ae_all_iff.mpr fun i ↦ by
        let hi : MemLp (fun x ↦ (u (ns i) x : 𝕜)) 2 μ :=
          IsEmbeddedRKHS.memLp (𝕜 := 𝕜) (H := H) (D := D) (μ := μ) (u (ns i))
        exact hi.coeFn_toLp
    have hae_f : (toLpLinearMap 𝕜 H D μ f : D → 𝕜) =ᵐ[μ] fun x ↦ f x := by
      let hf : MemLp (fun x ↦ (f x : 𝕜)) 2 μ :=
        IsEmbeddedRKHS.memLp (𝕜 := 𝕜) (H := H) (D := D) (μ := μ) f
      exact hf.coeFn_toLp
    rw [Lp.ext_iff]
    filter_upwards [hlim, hae_u, hae_f] with x hx_lim hx_u hx_f
    have hpt : Tendsto (fun i ↦ u (ns i) x) atTop (𝓝 (f x)) := by
      simpa only [Function.comp_def, eval_apply] using
        ((eval H x).continuous.tendsto f).comp (hu.comp hns.tendsto_atTop)
    have hpt' : Tendsto (fun i ↦ u (ns i) x) atTop (𝓝 (g x)) := by
      simpa only [Function.comp_apply, hx_u] using hx_lim
    rw [hx_f]
    exact tendsto_nhds_unique hpt' hpt

/-- Unfolding equation relating `toLpCLM` to `toLpLinearMap`. -/
theorem toLpCLM_def : (toLpCLM 𝕜 H D μ : H →ₗ[𝕜] Lp 𝕜 2 μ) = toLpLinearMap 𝕜 H D μ := by
  rw [toLpCLM, ContinuousLinearMap.coe_ofSeqClosedGraph]

/-- For every `f : H`, `toLpCLM 𝕜 H D μ f` agrees `μ`-almost everywhere with `f`. -/
theorem coeFn_toLpCLM (f : H) : (toLpCLM 𝕜 H D μ f : D → 𝕜) =ᶠ[ae μ] fun x ↦ f x := by
  let hf : MemLp (fun x ↦ (f x : 𝕜)) 2 μ :=
    IsEmbeddedRKHS.memLp (𝕜 := 𝕜) (H := H) (D := D) (μ := μ) f
  have hcoe : (toLpCLM 𝕜 H D μ f : Lp 𝕜 2 μ) = hf.toLp (fun x ↦ f x) := by
    rw [toLpCLM, ContinuousLinearMap.coeFn_ofSeqClosedGraph, toLpLinearMap_apply]
  rw [hcoe]
  exact hf.coeFn_toLp

end EmbeddedRKHS

/-! ### 3. General linear algorithms, worst-case error, and approximation numbers -/

section LinearAlgorithms

private lemma sum_fin_pad {M : Type*} [AddCommMonoid M] {m n : ℕ} (hmn : m ≤ n) (F : Fin m → M) :
    (∑ i : Fin n, if hi : i.1 < m then F ⟨i.1, hi⟩ else 0) = ∑ j : Fin m, F j := by
  induction hmn with
  | refl => exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  | @step k hmk ih => simp [Fin.sum_univ_castSucc, Nat.not_lt.mpr hmk, ih]

private lemma opNorm_eq_sSup_closedUnitBall {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) :
    ‖T‖ = sSup {r : ℝ | ∃ f : E, ‖f‖ ≤ 1 ∧ r = ‖T f‖} := by
  let S : Set ℝ := {r : ℝ | ∃ f : E, ‖f‖ ≤ 1 ∧ r = ‖T f‖}
  have h0 : (0 : ℝ) ∈ S := ⟨0, by simp, by simp⟩
  have hbdd : BddAbove S := by
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    calc ‖T f‖ ≤ ‖T‖ * ‖f‖ := T.le_opNorm f
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hf (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  refine le_antisymm ?_ (csSup_le ⟨0, h0⟩ ?_)
  · refine T.opNorm_le_bound (le_csSup hbdd h0) fun f ↦ ?_
    rcases eq_or_ne f 0 with rfl | hf0
    · simp
    · have hfnz : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf0
      let u : E := (‖f‖ : 𝕜)⁻¹ • f
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg f),
          inv_mul_cancel₀ hfnz]
      have hu_mem : ‖T u‖ ∈ S := ⟨u, hu_norm, rfl⟩
      have hTu : T f = (‖f‖ : 𝕜) • T u := by
        have hc : (‖f‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hfnz
        simp [u, smul_smul, hc]
      rw [hTu, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg f), mul_comm]
      exact mul_le_mul_of_nonneg_right (le_csSup hbdd hu_mem) (norm_nonneg f)
  · rintro _ ⟨f, hf, rfl⟩
    calc ‖T f‖ ≤ ‖T‖ * ‖f‖ := T.le_opNorm f
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hf (norm_nonneg T)
      _ = ‖T‖ := mul_one _

/-- General `n`-functional linear recovery algorithm `A_n(f) = ∑ i, L_i(f) • g_i`. -/
noncomputable def linearAlgCLM {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace D] {μ : Measure D} {n : ℕ}
    (L : Fin n → (H →L[𝕜] 𝕜)) (g : Fin n → Lp 𝕜 2 μ) : H →L[𝕜] Lp 𝕜 2 μ :=
  ∑ i, (L i).smulRight (g i)

/-- Unfolding equation for `Papers.arxiv_2108_11853.linearAlgCLM`. -/
theorem linearAlgCLM_def {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace D] {μ : Measure D} {n : ℕ}
    (L : Fin n → (H →L[𝕜] 𝕜)) (g : Fin n → Lp 𝕜 2 μ) :
    linearAlgCLM L g = ∑ i, (L i).smulRight (g i) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2108_11853.linearAlgCLM`. -/
@[simp, grind =]
theorem linearAlgCLM_apply {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace D] {μ : Measure D} {n : ℕ}
    (L : Fin n → (H →L[𝕜] 𝕜)) (g : Fin n → Lp 𝕜 2 μ) (f : H) :
    linearAlgCLM L g f = ∑ i, L i f • g i := by
  simp [linearAlgCLM]

variable (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] (D : Type*) [MeasurableSpace D] [RKHS 𝕜 H D 𝕜] (μ : Measure D)
  [IsEmbeddedRKHS 𝕜 H D μ]

/-- Worst-case $L_2$-approximation error `e(A) = ‖toLpCLM 𝕜 H D μ - A‖` of a continuous linear
recovery operator `A : H →L[𝕜] Lp 𝕜 2 μ`. -/
noncomputable def worstCaseApproxError (A : H →L[𝕜] Lp 𝕜 2 μ) : ℝ :=
  ‖toLpCLM 𝕜 H D μ - A‖

/-- Unfolding equation for `Papers.arxiv_2108_11853.worstCaseApproxError`. -/
theorem worstCaseApproxError_def (A : H →L[𝕜] Lp 𝕜 2 μ) :
    worstCaseApproxError 𝕜 H D μ A = ‖toLpCLM 𝕜 H D μ - A‖ := by rfl

/-- Unit-ball supremum representation `e(A) = sup_{‖f‖ ≤ 1} ‖toLp f - A f‖` of the worst-case
$L_2$-approximation error. -/
theorem worstCaseApproxError_eq_sSup (A : H →L[𝕜] Lp 𝕜 2 μ) :
    worstCaseApproxError 𝕜 H D μ A =
      sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = ‖toLpCLM 𝕜 H D μ f - A f‖} := by
  simpa only [worstCaseApproxError_def, sub_apply] using
    opNorm_eq_sSup_closedUnitBall (toLpCLM 𝕜 H D μ - A)

/-- The `n`-th approximation number `a_n(H, L_2)` of the embedding `H →L[𝕜] Lp 𝕜 2 μ`. -/
noncomputable def approxNumber (n : ℕ) : ℝ :=
  ((toLpCLM 𝕜 H D μ).singularValue n : ℝ)

/-- Unfolding equation for `Papers.arxiv_2108_11853.approxNumber`. -/
theorem approxNumber_def (n : ℕ) :
    approxNumber 𝕜 H D μ n = ((toLpCLM 𝕜 H D μ).singularValue n : ℝ) := by rfl

/-- Approximation numbers `a_n(H, L_2)` are nonnegative. -/
theorem approxNumber_nonneg (n : ℕ) : 0 ≤ approxNumber 𝕜 H D μ n :=
  NNReal.coe_nonneg _

/-- The zeroth approximation number `a_0(H, L_2)` equals the operator norm of `toLpCLM`. -/
@[simp]
theorem approxNumber_zero : approxNumber 𝕜 H D μ 0 = ‖toLpCLM 𝕜 H D μ‖ := by
  simp [approxNumber]

/-- The approximation numbers `n ↦ a_n(H, L_2)` form an antitone sequence. -/
theorem antitone_approxNumber : Antitone (approxNumber 𝕜 H D μ) :=
  fun _ _ hmn ↦ NNReal.coe_le_coe.mpr ((toLpCLM 𝕜 H D μ).antitone_singularValue hmn)

/-- **Variational characterization of approximation numbers**: `a_n(H, L_2)` equals the infimum of
the worst-case $L_2$-approximation error over all `n`-functional linear algorithms
`linearAlgCLM L g`. -/
theorem approxNumber_eq_iInf_linearAlg (n : ℕ) :
    approxNumber 𝕜 H D μ n =
      ⨅ p : (Fin n → (H →L[𝕜] 𝕜)) × (Fin n → Lp 𝕜 2 μ),
        worstCaseApproxError 𝕜 H D μ (linearAlgCLM p.1 p.2) := by
  classical
  let P := (Fin n → (H →L[𝕜] 𝕜)) × (Fin n → Lp 𝕜 2 μ)
  let hP : Nonempty P := ⟨(0, 0)⟩
  have hbdd : BddBelow (Set.range fun p : P ↦
      worstCaseApproxError 𝕜 H D μ (linearAlgCLM p.1 p.2)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact norm_nonneg _
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun p ↦ ?_
    have hsub : LinearMap.range (linearAlgCLM p.1 p.2 : H →ₗ[𝕜] Lp 𝕜 2 μ) ≤
        Submodule.span 𝕜 ((Finset.univ.image p.2 : Finset (Lp 𝕜 2 μ)) : Set (Lp 𝕜 2 μ)) := by
      rintro _ ⟨f, rfl⟩
      change linearAlgCLM p.1 p.2 f ∈ _
      rw [linearAlgCLM_apply]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem p.2 (Finset.mem_univ i))
    have hrank : (linearAlgCLM p.1 p.2).rank ≤ n :=
      (Submodule.rank_mono hsub).trans
        ((rank_span_finset_le _).trans (by exact_mod_cast Finset.card_image_le.trans (by simp)))
    exact NNReal.coe_le_coe.mpr ((toLpCLM 𝕜 H D μ).singularValue_le_nnnorm_sub hrank)
  · have hinf_nonneg : 0 ≤ ⨅ p : P, worstCaseApproxError 𝕜 H D μ (linearAlgCLM p.1 p.2) :=
      Real.iInf_nonneg fun _ ↦ norm_nonneg _
    let c : ℝ≥0 := ⟨⨅ p : P, worstCaseApproxError 𝕜 H D μ (linearAlgCLM p.1 p.2), hinf_nonneg⟩
    suffices hc : c ≤ (toLpCLM 𝕜 H D μ).singularValue n from NNReal.coe_le_coe.mpr hc
    rw [ContinuousLinearMap.le_singularValue_iff]
    intro R hR
    let W : Submodule 𝕜 (Lp 𝕜 2 μ) := LinearMap.range (R : H →ₗ[𝕜] Lp 𝕜 2 μ)
    have hW_fin : Module.Finite 𝕜 W :=
      Module.rank_lt_aleph0_iff.mp (hR.trans_lt Cardinal.natCast_lt_aleph0)
    let d := Module.finrank 𝕜 W
    have hd_le : d ≤ n := by
      have hd_card : (d : Cardinal) ≤ n := (Module.finrank_eq_rank 𝕜 W) ▸ hR
      exact_mod_cast hd_card
    let b : OrthonormalBasis (Fin d) 𝕜 W := stdOrthonormalBasis 𝕜 W
    let L : Fin n → (H →L[𝕜] 𝕜) := fun i ↦
      if hi : i.1 < d then (innerSL 𝕜 (b ⟨i.1, hi⟩ : Lp 𝕜 2 μ)).comp R else 0
    let g : Fin n → Lp 𝕜 2 μ := fun i ↦
      if hi : i.1 < d then (b ⟨i.1, hi⟩ : Lp 𝕜 2 μ) else 0
    have hR_eq : R = linearAlgCLM L g := by
      ext1 f
      rw [linearAlgCLM_apply]
      let rf : W := ⟨R f, LinearMap.mem_range_self (R : H →ₗ[𝕜] Lp 𝕜 2 μ) f⟩
      have hrepr : (∑ j : Fin d, ⟪(b j : Lp 𝕜 2 μ), R f⟫_𝕜 • (b j : Lp 𝕜 2 μ)) = R f := by
        simpa [rf] using congrArg Subtype.val (b.sum_repr' rf)
      rw [← hrepr]
      symm
      calc (∑ i : Fin n, L i f • g i)
          = ∑ i : Fin n,
              if hi : i.1 < d then
                ⟪(b ⟨i.1, hi⟩ : Lp 𝕜 2 μ), R f⟫_𝕜 • (b ⟨i.1, hi⟩ : Lp 𝕜 2 μ)
              else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i.1 < d <;> simp [L, g, hi]
        _ = ∑ j : Fin d, ⟪(b j : Lp 𝕜 2 μ), R f⟫_𝕜 • (b j : Lp 𝕜 2 μ) :=
            sum_fin_pad hd_le fun j ↦ ⟪(b j : Lp 𝕜 2 μ), R f⟫_𝕜 • (b j : Lp 𝕜 2 μ)
    rw [← NNReal.coe_le_coe]
    change (⨅ p : P, worstCaseApproxError 𝕜 H D μ (linearAlgCLM p.1 p.2)) ≤
      ‖toLpCLM 𝕜 H D μ - R‖
    rw [hR_eq, ← worstCaseApproxError_def]
    exact ciInf_le hbdd (L, g)

end LinearAlgorithms

/-! ### 4. Sampling algorithms and sampling numbers -/

section SamplingNumbers

/-- Sampling recovery algorithm `S_n(f) = ∑ i, f(x_i) • g_i` using `n` point evaluations in `H`. -/
noncomputable def samplingAlgCLM {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace D] [RKHS 𝕜 H D 𝕜] {μ : Measure D} {n : ℕ}
    (x : Fin n → D) (g : Fin n → Lp 𝕜 2 μ) : H →L[𝕜] Lp 𝕜 2 μ :=
  ∑ i, (eval H (x i)).smulRight (g i)

/-- Unfolding equation for `Papers.arxiv_2108_11853.samplingAlgCLM`. -/
theorem samplingAlgCLM_def {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace D] [RKHS 𝕜 H D 𝕜] {μ : Measure D} {n : ℕ}
    (x : Fin n → D) (g : Fin n → Lp 𝕜 2 μ) :
    (samplingAlgCLM x g : H →L[𝕜] Lp 𝕜 2 μ) = ∑ i, (eval H (x i)).smulRight (g i) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2108_11853.samplingAlgCLM`. -/
@[simp, grind =]
theorem samplingAlgCLM_apply {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace D] [RKHS 𝕜 H D 𝕜] {μ : Measure D} {n : ℕ}
    (x : Fin n → D) (g : Fin n → Lp 𝕜 2 μ) (f : H) :
    samplingAlgCLM x g f = ∑ i, f (x i) • g i := by
  simp [samplingAlgCLM]

/-- Every `n`-point sampling algorithm is a special case of an `n`-functional linear algorithm. -/
theorem samplingAlgCLM_eq_linearAlgCLM {𝕜 H D : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [MeasurableSpace D] [RKHS 𝕜 H D 𝕜] {μ : Measure D} {n : ℕ}
    (x : Fin n → D) (g : Fin n → Lp 𝕜 2 μ) :
    (samplingAlgCLM x g : H →L[𝕜] Lp 𝕜 2 μ) = linearAlgCLM (fun i ↦ eval H (x i)) g := by
  rw [samplingAlgCLM_def, linearAlgCLM_def]

variable (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] (D : Type*) [MeasurableSpace D] [RKHS 𝕜 H D 𝕜] (μ : Measure D)
  [IsEmbeddedRKHS 𝕜 H D μ]

/-- The `n`-th sampling number `g_n(H, L_2)`, defined as the infimum of the worst-case
$L_2$-approximation error over all `n`-point sampling algorithms `samplingAlgCLM x g`. -/
noncomputable def samplingNumber (n : ℕ) : ℝ :=
  ⨅ p : (Fin n → D) × (Fin n → Lp 𝕜 2 μ),
    worstCaseApproxError 𝕜 H D μ (samplingAlgCLM p.1 p.2)

/-- Unfolding equation for `Papers.arxiv_2108_11853.samplingNumber`. -/
theorem samplingNumber_def (n : ℕ) :
    samplingNumber 𝕜 H D μ n =
      ⨅ p : (Fin n → D) × (Fin n → Lp 𝕜 2 μ),
        worstCaseApproxError 𝕜 H D μ (samplingAlgCLM p.1 p.2) := by rfl

/-- Sampling numbers `g_n(H, L_2)` are nonnegative. -/
theorem samplingNumber_nonneg (n : ℕ) : 0 ≤ samplingNumber 𝕜 H D μ n :=
  Real.iInf_nonneg fun _ ↦ norm_nonneg _

/-- The zeroth sampling number `g_0(H, L_2)` equals the operator norm of `toLpCLM`. -/
@[simp]
theorem samplingNumber_zero : samplingNumber 𝕜 H D μ 0 = ‖toLpCLM 𝕜 H D μ‖ := by
  let h0 : Nonempty ((Fin 0 → D) × (Fin 0 → Lp 𝕜 2 μ)) := ⟨(Fin.elim0, Fin.elim0)⟩
  have hconst (p : (Fin 0 → D) × (Fin 0 → Lp 𝕜 2 μ)) :
      worstCaseApproxError 𝕜 H D μ (samplingAlgCLM p.1 p.2) = ‖toLpCLM 𝕜 H D μ‖ := by
    have hzero : (samplingAlgCLM p.1 p.2 : H →L[𝕜] Lp 𝕜 2 μ) = 0 := by ext f; simp
    simp [worstCaseApproxError_def, hzero]
  simp_rw [samplingNumber_def, hconst, ciInf_const]

variable {𝕜 H D μ} in
/-- Every `n`-point sampling algorithm bounds `samplingNumber 𝕜 H D μ n` from above. -/
theorem samplingNumber_le_worstCaseApproxError {n : ℕ} (x : Fin n → D) (g : Fin n → Lp 𝕜 2 μ) :
    samplingNumber 𝕜 H D μ n ≤ worstCaseApproxError 𝕜 H D μ (samplingAlgCLM x g) := by
  refine ciInf_le ⟨0, ?_⟩ (x, g)
  rintro _ ⟨p, rfl⟩
  exact norm_nonneg _

private lemma samplingNumber_eq_zero_of_isEmpty [IsEmpty D] (n : ℕ) :
    samplingNumber 𝕜 H D μ n = 0 := by
  have : Subsingleton H := subsingleton_of_isEmpty (H := H) (D := D)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hT : toLpCLM 𝕜 H D μ = 0 := Subsingleton.elim _ _
    rw [samplingNumber_zero, hT, norm_zero]
  · have : IsEmpty ((Fin n → D) × (Fin n → Lp 𝕜 2 μ)) := ⟨fun p ↦ isEmptyElim (p.1 ⟨0, hn⟩)⟩
    simp [samplingNumber]

/-- The sampling numbers `n ↦ g_n(H, L_2)` form an antitone sequence. -/
theorem antitone_samplingNumber : Antitone (samplingNumber 𝕜 H D μ) := by
  intro m n hmn
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [samplingNumber_eq_zero_of_isEmpty]
  · obtain ⟨d₀⟩ := hD
    let hm : Nonempty ((Fin m → D) × (Fin m → Lp 𝕜 2 μ)) := ⟨(fun _ ↦ d₀, 0)⟩
    refine le_ciInf fun p ↦ ?_
    let x' : Fin n → D := fun i ↦ if hi : i.1 < m then p.1 ⟨i.1, hi⟩ else d₀
    let g' : Fin n → Lp 𝕜 2 μ := fun i ↦ if hi : i.1 < m then p.2 ⟨i.1, hi⟩ else 0
    have halg : (samplingAlgCLM x' g' : H →L[𝕜] Lp 𝕜 2 μ) = samplingAlgCLM p.1 p.2 := by
      ext1 f
      rw [samplingAlgCLM_apply, samplingAlgCLM_apply]
      calc (∑ i : Fin n, f (x' i) • g' i)
          = ∑ i : Fin n, if hi : i.1 < m then f (p.1 ⟨i.1, hi⟩) • p.2 ⟨i.1, hi⟩ else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i.1 < m <;> simp [x', g', hi]
        _ = ∑ j : Fin m, f (p.1 j) • p.2 j := sum_fin_pad hmn fun j ↦ f (p.1 j) • p.2 j
    rw [← halg]
    exact samplingNumber_le_worstCaseApproxError x' g'

/-- **Lower bound of sampling numbers by approximation numbers**: `a_n(H, L_2) ≤ g_n(H, L_2)` for
every `n : ℕ`. -/
theorem approxNumber_le_samplingNumber (n : ℕ) :
    approxNumber 𝕜 H D μ n ≤ samplingNumber 𝕜 H D μ n := by
  rcases isEmpty_or_nonempty D with hD | hD
  · have : Subsingleton H := subsingleton_of_isEmpty (H := H) (D := D)
    have hT : toLpCLM 𝕜 H D μ = 0 := Subsingleton.elim _ _
    simp [approxNumber, hT, samplingNumber_nonneg]
  · obtain ⟨d₀⟩ := hD
    let hn : Nonempty ((Fin n → D) × (Fin n → Lp 𝕜 2 μ)) := ⟨(fun _ ↦ d₀, 0)⟩
    rw [approxNumber_eq_iInf_linearAlg, samplingNumber_def]
    refine le_ciInf fun p ↦ ?_
    rw [samplingAlgCLM_eq_linearAlgCLM]
    refine ciInf_le ⟨0, ?_⟩ (fun i ↦ eval H (p.1 i), p.2)
    rintro _ ⟨q, rfl⟩
    exact norm_nonneg _

end SamplingNumbers

/-! ### 5. Weighted integration, quadrature rules, and positive-semidefinite lower bounds -/

section Quadrature

section RulesAndError

variable (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Quadrature rule `Q_n(f) = ∑ i, w_i * f(x_i)` using `n` sample nodes `x` and scalar weights
`w`. -/
def quadRuleCLM {D : Type*} [RKHS 𝕜 H D 𝕜] {n : ℕ} (x : Fin n → D) (w : Fin n → 𝕜) :
    H →L[𝕜] 𝕜 :=
  ∑ i, w i • eval H (x i)

/-- Unfolding equation for `RKHS.quadRuleCLM`. -/
theorem quadRuleCLM_def {D : Type*} [RKHS 𝕜 H D 𝕜] {n : ℕ} (x : Fin n → D) (w : Fin n → 𝕜) :
    quadRuleCLM 𝕜 H x w = ∑ i, w i • eval H (x i) := by rfl

/-- Pointwise evaluation of `RKHS.quadRuleCLM`. -/
@[simp, grind =]
theorem quadRuleCLM_apply {D : Type*} [RKHS 𝕜 H D 𝕜] {n : ℕ} (x : Fin n → D) (w : Fin n → 𝕜)
    (f : H) :
    quadRuleCLM 𝕜 H x w f = ∑ i, w i * f (x i) := by
  simp [quadRuleCLM]

variable {𝕜 H} in
/-- Worst-case quadrature error `e(Q) = ‖I - Q‖` for approximating a continuous linear functional
`I : H →L[𝕜] 𝕜` by `Q : H →L[𝕜] 𝕜`. -/
noncomputable def worstCaseQuadError (I Q : H →L[𝕜] 𝕜) : ℝ :=
  ‖I - Q‖

variable {𝕜 H} in
/-- Unfolding equation for `Papers.arxiv_2108_11853.worstCaseQuadError`. -/
theorem worstCaseQuadError_def (I Q : H →L[𝕜] 𝕜) :
    worstCaseQuadError I Q = ‖I - Q‖ := by rfl

variable {𝕜 H} in
/-- Unit-ball supremum representation `e(Q) = sup_{‖f‖ ≤ 1} ‖I f - Q f‖` of the worst-case
quadrature error. -/
theorem worstCaseQuadError_eq_sSup (I Q : H →L[𝕜] 𝕜) :
    worstCaseQuadError I Q = sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = ‖I f - Q f‖} := by
  simpa only [worstCaseQuadError_def, sub_apply] using opNorm_eq_sSup_closedUnitBall (I - Q)

variable (D : Type*) [RKHS 𝕜 H D 𝕜]

/-- Minimal `n`-point worst-case quadrature error `e_n(H, I)` for approximating `I : H →L[𝕜] 𝕜`. -/
noncomputable def quadError (I : H →L[𝕜] 𝕜) (n : ℕ) : ℝ :=
  ⨅ p : (Fin n → D) × (Fin n → 𝕜), worstCaseQuadError I (quadRuleCLM 𝕜 H p.1 p.2)

/-- Unfolding equation for `Papers.arxiv_2108_11853.quadError`. -/
theorem quadError_def (I : H →L[𝕜] 𝕜) (n : ℕ) :
    quadError 𝕜 H D I n =
      ⨅ p : (Fin n → D) × (Fin n → 𝕜), worstCaseQuadError I (quadRuleCLM 𝕜 H p.1 p.2) := by rfl

/-- Minimal quadrature errors `e_n(H, I)` are nonnegative. -/
theorem quadError_nonneg (I : H →L[𝕜] 𝕜) (n : ℕ) : 0 ≤ quadError 𝕜 H D I n :=
  Real.iInf_nonneg fun _ ↦ norm_nonneg _

/-- The initial quadrature error `e_0(H, I)` equals the functional norm `‖I‖`. -/
@[simp]
theorem quadError_zero (I : H →L[𝕜] 𝕜) : quadError 𝕜 H D I 0 = ‖I‖ := by
  let h0 : Nonempty ((Fin 0 → D) × (Fin 0 → 𝕜)) := ⟨(Fin.elim0, Fin.elim0)⟩
  have hconst (p : (Fin 0 → D) × (Fin 0 → 𝕜)) :
      worstCaseQuadError I (quadRuleCLM 𝕜 H p.1 p.2) = ‖I‖ := by
    have hzero : quadRuleCLM 𝕜 H p.1 p.2 = 0 := by ext f; simp
    simp [worstCaseQuadError_def, hzero]
  simp_rw [quadError_def, hconst, ciInf_const]

variable {𝕜 H D} in
/-- Every `n`-point quadrature rule bounds `quadError 𝕜 H D I n` from above. -/
theorem quadError_le_worstCaseQuadError {n : ℕ} (I : H →L[𝕜] 𝕜) (x : Fin n → D) (w : Fin n → 𝕜) :
    quadError 𝕜 H D I n ≤ worstCaseQuadError I (quadRuleCLM 𝕜 H x w) := by
  refine ciInf_le ⟨0, ?_⟩ (x, w)
  rintro _ ⟨p, rfl⟩
  exact norm_nonneg _

variable {𝕜 H D} in
private lemma quadError_eq_zero_of_isEmpty [IsEmpty D] (I : H →L[𝕜] 𝕜) (n : ℕ) :
    quadError 𝕜 H D I n = 0 := by
  have : Subsingleton H := subsingleton_of_isEmpty (H := H) (D := D)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hI : I = 0 := Subsingleton.elim _ _
    rw [quadError_zero, hI, norm_zero]
  · have : IsEmpty ((Fin n → D) × (Fin n → 𝕜)) := ⟨fun p ↦ isEmptyElim (p.1 ⟨0, hn⟩)⟩
    simp [quadError]

/-- Minimal quadrature errors `n ↦ e_n(H, I)` form an antitone sequence. -/
theorem antitone_quadError (I : H →L[𝕜] 𝕜) : Antitone (quadError 𝕜 H D I) := by
  intro m n hmn
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [quadError_eq_zero_of_isEmpty]
  · obtain ⟨d₀⟩ := hD
    let hm : Nonempty ((Fin m → D) × (Fin m → 𝕜)) := ⟨(fun _ ↦ d₀, 0)⟩
    refine le_ciInf fun p ↦ ?_
    let x' : Fin n → D := fun i ↦ if hi : i.1 < m then p.1 ⟨i.1, hi⟩ else d₀
    let w' : Fin n → 𝕜 := fun i ↦ if hi : i.1 < m then p.2 ⟨i.1, hi⟩ else 0
    have hq : quadRuleCLM 𝕜 H x' w' = quadRuleCLM 𝕜 H p.1 p.2 := by
      ext1 f
      rw [quadRuleCLM_apply, quadRuleCLM_apply]
      calc (∑ i : Fin n, w' i * f (x' i))
          = ∑ i : Fin n, if hi : i.1 < m then p.2 ⟨i.1, hi⟩ * f (p.1 ⟨i.1, hi⟩) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i.1 < m <;> simp [x', w', hi]
        _ = ∑ j : Fin m, p.2 j * f (p.1 j) := sum_fin_pad hmn fun j ↦ p.2 j * f (p.1 j)
    rw [← hq]
    exact quadError_le_worstCaseQuadError I x' w'

/-- Scalar homogeneity `e_n(H, c • I) = ‖c‖ * e_n(H, I)` of the minimal quadrature error. -/
theorem quadError_smul (c : 𝕜) (I : H →L[𝕜] 𝕜) (n : ℕ) :
    quadError 𝕜 H D (c • I) n = ‖c‖ * quadError 𝕜 H D I n := by
  have hle (a : 𝕜) (J : H →L[𝕜] 𝕜) : quadError 𝕜 H D (a • J) n ≤ ‖a‖ * quadError 𝕜 H D J n := by
    rcases isEmpty_or_nonempty ((Fin n → D) × (Fin n → 𝕜)) with hemp | hne
    · simp [quadError]
    · rw [quadError_def 𝕜 H D J n, Real.mul_iInf_of_nonneg (norm_nonneg a)]
      refine le_ciInf fun p ↦ ?_
      have hsmul : quadRuleCLM 𝕜 H p.1 (a • p.2) = a • quadRuleCLM 𝕜 H p.1 p.2 := by
        ext f; simp [Finset.mul_sum, mul_assoc]
      calc quadError 𝕜 H D (a • J) n
          ≤ worstCaseQuadError (a • J) (quadRuleCLM 𝕜 H p.1 (a • p.2)) :=
            quadError_le_worstCaseQuadError (a • J) p.1 (a • p.2)
        _ = ‖a • (J - quadRuleCLM 𝕜 H p.1 p.2)‖ := by rw [worstCaseQuadError_def, hsmul, smul_sub]
        _ = ‖a‖ * worstCaseQuadError J (quadRuleCLM 𝕜 H p.1 p.2) := by
            rw [norm_smul, worstCaseQuadError_def]
  refine (hle c I).antisymm ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [quadError_nonneg]
  · calc ‖c‖ * quadError 𝕜 H D I n
        = ‖c‖ * quadError 𝕜 H D (c⁻¹ • (c • I)) n := by rw [inv_smul_smul₀ hc]
      _ ≤ ‖c‖ * (‖c⁻¹‖ * quadError 𝕜 H D (c • I) n) :=
          mul_le_mul_of_nonneg_left (hle c⁻¹ (c • I)) (norm_nonneg c)
      _ = quadError 𝕜 H D (c • I) n := by
          rw [← mul_assoc, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

end RulesAndError

/-- **Quadrature monotonicity along a norm-contractive function-preserving map**: if
`J : H₁ →L[𝕜] H₂` satisfies `∀ f x, J f x = f x` and `‖J‖ ≤ 1`, then
`e_n(H₁, I ∘ J) ≤ e_n(H₂, I)`. -/
theorem quadError_le_of_clm_coe_eq_norm_le {𝕜 D H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ D 𝕜]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ D 𝕜]
    {J : H₁ →L[𝕜] H₂} (hJ_coe : ∀ (f : H₁) (x : D), J f x = f x) (hJ_norm : ‖J‖ ≤ 1)
    (I : H₂ →L[𝕜] 𝕜) (n : ℕ) :
    quadError 𝕜 H₁ D (I.comp J) n ≤ quadError 𝕜 H₂ D I n := by
  rcases isEmpty_or_nonempty ((Fin n → D) × (Fin n → 𝕜)) with hemp | hne
  · simp [quadError]
  · refine le_ciInf fun p ↦ ?_
    have hq : quadRuleCLM 𝕜 H₁ p.1 p.2 = (quadRuleCLM 𝕜 H₂ p.1 p.2).comp J := by
      ext f; simp [hJ_coe]
    calc quadError 𝕜 H₁ D (I.comp J) n
        ≤ worstCaseQuadError (I.comp J) (quadRuleCLM 𝕜 H₁ p.1 p.2) :=
          quadError_le_worstCaseQuadError (I.comp J) p.1 p.2
      _ = ‖(I - quadRuleCLM 𝕜 H₂ p.1 p.2).comp J‖ := by
          rw [worstCaseQuadError_def, hq, ← ContinuousLinearMap.sub_comp]
      _ ≤ ‖I - quadRuleCLM 𝕜 H₂ p.1 p.2‖ * ‖J‖ := opNorm_comp_le _ _
      _ ≤ ‖I - quadRuleCLM 𝕜 H₂ p.1 p.2‖ * 1 :=
          mul_le_mul_of_nonneg_left hJ_norm (norm_nonneg _)
      _ = worstCaseQuadError I (quadRuleCLM 𝕜 H₂ p.1 p.2) := by
          rw [mul_one, worstCaseQuadError_def]

/-- **Quadrature monotonicity under norm-contractive zero-extension from a nonempty subset**:
if `s : Set D` is nonempty and `J : H₁ →L[𝕜] H₂` satisfies `‖J‖ ≤ 1`, agrees with `f` on `s`,
and vanishes outside `s`, then `e_n(H₁, I ∘ J) ≤ e_n(H₂, I)`. -/
theorem quadError_le_of_extension_on_set {𝕜 D H₁ H₂ : Type*} [RCLike 𝕜] {s : Set D}
    (hs : s.Nonempty) [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ s 𝕜]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ D 𝕜]
    {J : H₁ →L[𝕜] H₂} (hJ_norm : ‖J‖ ≤ 1)
    (hJ_in : ∀ (f : H₁) (x : s), J f x.1 = f x)
    (hJ_out : ∀ (f : H₁) (x : D), x ∉ s → J f x = 0)
    (I : H₂ →L[𝕜] 𝕜) (n : ℕ) :
    quadError 𝕜 H₁ s (I.comp J) n ≤ quadError 𝕜 H₂ D I n := by
  classical
  obtain ⟨d₀, hd₀⟩ := hs
  let s₀ : s := ⟨d₀, hd₀⟩
  let hne : Nonempty ((Fin n → D) × (Fin n → 𝕜)) := ⟨(fun _ ↦ d₀, 0)⟩
  refine le_ciInf fun p ↦ ?_
  let x' : Fin n → s := fun i ↦ if hx : p.1 i ∈ s then ⟨p.1 i, hx⟩ else s₀
  let w' : Fin n → 𝕜 := fun i ↦ if p.1 i ∈ s then p.2 i else 0
  have hq : quadRuleCLM 𝕜 H₁ x' w' = (quadRuleCLM 𝕜 H₂ p.1 p.2).comp J := by
    ext1 f
    rw [quadRuleCLM_apply, ContinuousLinearMap.comp_apply, quadRuleCLM_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : p.1 i ∈ s
    · simp [x', w', hx, hJ_in f ⟨p.1 i, hx⟩]
    · simp [w', hx, hJ_out f (p.1 i) hx]
  calc quadError 𝕜 H₁ s (I.comp J) n
      ≤ worstCaseQuadError (I.comp J) (quadRuleCLM 𝕜 H₁ x' w') :=
        quadError_le_worstCaseQuadError (I.comp J) x' w'
    _ = ‖(I - quadRuleCLM 𝕜 H₂ p.1 p.2).comp J‖ := by
        rw [worstCaseQuadError_def, hq, ← ContinuousLinearMap.sub_comp]
    _ ≤ ‖I - quadRuleCLM 𝕜 H₂ p.1 p.2‖ * ‖J‖ := opNorm_comp_le _ _
    _ ≤ ‖I - quadRuleCLM 𝕜 H₂ p.1 p.2‖ * 1 :=
        mul_le_mul_of_nonneg_left hJ_norm (norm_nonneg _)
    _ = worstCaseQuadError I (quadRuleCLM 𝕜 H₂ p.1 p.2) := by
        rw [mul_one, worstCaseQuadError_def]

section WeightedIntegration

variable (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] (D : Type*) [MeasurableSpace D] [RKHS 𝕜 H D 𝕜] (μ : Measure D)
  [IsEmbeddedRKHS 𝕜 H D μ]

/-- Weighted integration functional `INT_h(f) = ⟪h, toLpCLM 𝕜 H D μ f⟫ = ∫ x, f x * conj (h x) ∂μ`
for `h : Lp 𝕜 2 μ`. -/
noncomputable def intFunctional (h : Lp 𝕜 2 μ) : H →L[𝕜] 𝕜 :=
  (innerSL 𝕜 h).comp (toLpCLM 𝕜 H D μ)

/-- Unfolding equation for `Papers.arxiv_2108_11853.intFunctional`. -/
theorem intFunctional_def (h : Lp 𝕜 2 μ) :
    intFunctional 𝕜 H D μ h = (innerSL 𝕜 h).comp (toLpCLM 𝕜 H D μ) := by rfl

/-- Integral representation `INT_h(f) = ∫ x, f x * starRingEnd 𝕜 (h x) ∂μ` of `intFunctional`. -/
theorem intFunctional_apply (h : Lp 𝕜 2 μ) (f : H) :
    intFunctional 𝕜 H D μ h f = ∫ x, f x * starRingEnd 𝕜 (h x) ∂μ := by
  rw [intFunctional_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLpCLM 𝕜 H D μ f] with x hx
  rw [hx, RCLike.inner_apply]

/-- Riesz representer `h_rep ∈ H` of the weighted integration functional `INT_h`. -/
noncomputable def intRepresenter (h : Lp 𝕜 2 μ) : H :=
  (InnerProductSpace.toDual 𝕜 H).symm (intFunctional 𝕜 H D μ h)

/-- Unfolding equation for `Papers.arxiv_2108_11853.intRepresenter`. -/
theorem intRepresenter_def (h : Lp 𝕜 2 μ) :
    intRepresenter 𝕜 H D μ h = (InnerProductSpace.toDual 𝕜 H).symm (intFunctional 𝕜 H D μ h) := by
  rfl

/-- Taking the inner product against `intRepresenter 𝕜 H D μ h` evaluates `intFunctional`. -/
@[simp]
theorem inner_intRepresenter (h : Lp 𝕜 2 μ) (f : H) :
    ⟪intRepresenter 𝕜 H D μ h, f⟫_𝕜 = intFunctional 𝕜 H D μ h f :=
  InnerProductSpace.toDual_symm_apply

/-- The `H`-norm of `intRepresenter` equals the operator norm of `intFunctional`. -/
theorem norm_intRepresenter (h : Lp 𝕜 2 μ) :
    ‖intRepresenter 𝕜 H D μ h‖ = ‖intFunctional 𝕜 H D μ h‖ :=
  (InnerProductSpace.toDual 𝕜 H).symm.norm_map _

/-- Minimal `n`-point worst-case quadrature error `e_n(H, INT_h)` for weighted integration against
`h : Lp 𝕜 2 μ`. -/
noncomputable def intQuadError (h : Lp 𝕜 2 μ) (n : ℕ) : ℝ :=
  quadError 𝕜 H D (intFunctional 𝕜 H D μ h) n

/-- Unfolding equation for `Papers.arxiv_2108_11853.intQuadError`. -/
theorem intQuadError_def (h : Lp 𝕜 2 μ) (n : ℕ) :
    intQuadError 𝕜 H D μ h n = quadError 𝕜 H D (intFunctional 𝕜 H D μ h) n := by rfl

/-- The initial weighted integration error `e_0(H, INT_h)` equals `‖intRepresenter 𝕜 H D μ h‖`. -/
@[simp]
theorem intQuadError_zero (h : Lp 𝕜 2 μ) :
    intQuadError 𝕜 H D μ h 0 = ‖intRepresenter 𝕜 H D μ h‖ := by
  rw [intQuadError_def, quadError_zero, norm_intRepresenter]

/-- **Integration lower bound for sampling numbers** (`eq:bound`): for every `h : Lp 𝕜 2 μ` with
`‖h‖ ≤ 1`, `e_n(H, INT_h) ≤ g_n(H, L_2)`. -/
theorem intQuadError_le_samplingNumber {h : Lp 𝕜 2 μ} (hh : ‖h‖ ≤ 1) (n : ℕ) :
    intQuadError 𝕜 H D μ h n ≤ samplingNumber 𝕜 H D μ n := by
  rcases isEmpty_or_nonempty ((Fin n → D) × (Fin n → Lp 𝕜 2 μ)) with hemp | hne
  · have : IsEmpty ((Fin n → D) × (Fin n → 𝕜)) := ⟨fun p ↦ hemp.false (p.1, 0)⟩
    simp [intQuadError, quadError, samplingNumber]
  · refine le_ciInf fun p ↦ ?_
    let w : Fin n → 𝕜 := fun i ↦ innerSL 𝕜 h (p.2 i)
    have hq : quadRuleCLM 𝕜 H p.1 w = (innerSL 𝕜 h).comp (samplingAlgCLM p.1 p.2) := by
      ext1 f
      rw [quadRuleCLM_apply, ContinuousLinearMap.comp_apply, samplingAlgCLM_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    calc intQuadError 𝕜 H D μ h n
        ≤ worstCaseQuadError (intFunctional 𝕜 H D μ h) (quadRuleCLM 𝕜 H p.1 w) :=
          quadError_le_worstCaseQuadError _ p.1 w
      _ = ‖(innerSL 𝕜 h).comp (toLpCLM 𝕜 H D μ - samplingAlgCLM p.1 p.2)‖ := by
          rw [worstCaseQuadError_def, intFunctional_def, hq, ← ContinuousLinearMap.comp_sub]
      _ ≤ ‖innerSL 𝕜 h‖ * ‖toLpCLM 𝕜 H D μ - samplingAlgCLM p.1 p.2‖ := opNorm_comp_le _ _
      _ = ‖h‖ * worstCaseApproxError 𝕜 H D μ (samplingAlgCLM p.1 p.2) := by
          rw [innerSL_apply_norm, worstCaseApproxError_def]
      _ ≤ 1 * worstCaseApproxError 𝕜 H D μ (samplingAlgCLM p.1 p.2) :=
          mul_le_mul_of_nonneg_right hh (norm_nonneg _)
      _ = worstCaseApproxError 𝕜 H D μ (samplingAlgCLM p.1 p.2) := one_mul _

/-- Unit-norm specialization of `intQuadError_le_samplingNumber`: when `‖h‖ = 1`,
`e_n(H, INT_h) ≤ g_n(H, L_2)`. -/
theorem intQuadError_le_samplingNumber_of_norm_eq_one {h : Lp 𝕜 2 μ} (hh : ‖h‖ = 1) (n : ℕ) :
    intQuadError 𝕜 H D μ h n ≤ samplingNumber 𝕜 H D μ n :=
  intQuadError_le_samplingNumber 𝕜 H D μ hh.le n

end WeightedIntegration

section PosSemidefLowerBound

private lemma le_sq_ciInf_iff {ι : Type*} [Nonempty ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {b : ℝ} :
    b ≤ (⨅ i, f i) ^ 2 ↔ ∀ i, b ≤ (f i) ^ 2 := by
  have hbdd : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hf i
  have hinf_nonneg : 0 ≤ ⨅ i, f i := Real.iInf_nonneg hf
  rcases le_or_gt b 0 with hb | hb
  · exact ⟨fun _ i ↦ hb.trans (sq_nonneg (f i)), fun _ ↦ hb.trans (sq_nonneg _)⟩
  · have hsqrt : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
    rw [← hsqrt, sq_le_sq₀ (Real.sqrt_nonneg b) hinf_nonneg, le_ciInf_iff hbdd]
    exact forall_congr' fun i ↦ (sq_le_sq₀ (Real.sqrt_nonneg b) (hf i)).symm

private lemma orthogonal_pullbackKer_eq_sampleSubspace {𝕜 H D : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H D 𝕜]
    {n : ℕ} (x : Fin n → D) :
    (pullbackKer H x)ᗮ = sampleSubspace H x := by
  have hspan : Submodule.span 𝕜 {kerFun H (x i) v | (i : Fin n) (v : 𝕜)} = sampleSubspace H x := by
    rw [sampleSubspace_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨i, v, rfl⟩
      have hv : kerFun H (x i) v = v • kerFun H (x i) 1 := by
        simpa using (kerFun H (x i)).map_smul v (1 : 𝕜)
      rw [hv]
      exact Submodule.smul_mem _ v (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨i, 1, rfl⟩
  rw [orthogonal_pullbackKer, hspan]
  exact (instIsClosedSampleSubspace H x).submodule_topologicalClosure_eq

/-- **Kernel-matrix positive-semidefiniteness characterization of squared quadrature lower bounds**:
for any `I : H →L[𝕜] 𝕜` with Riesz representer `h_rep = (toDual 𝕜 H).symm I`, any `n : ℕ`, and any
`α > 0`, `‖h_rep‖ ^ 2 - α⁻¹ ≤ (quadError 𝕜 H D I n) ^ 2` holds if and only if for every
`x : Fin n → D` the matrix `(kernel H (x j) (x k) 1 - α * h_rep (x j) * conj (h_rep (x k)))_{j, k}`
is positive semidefinite. -/
theorem sq_quadError_ge_iff_posSemidef (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (D : Type*) [RKHS 𝕜 H D 𝕜]
    (I : H →L[𝕜] 𝕜) (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ‖(InnerProductSpace.toDual 𝕜 H).symm I‖ ^ 2 - α⁻¹ ≤ (quadError 𝕜 H D I n) ^ 2 ↔
      ∀ x : Fin n → D,
        (Matrix.of fun j k : Fin n ↦
          kernel H (x j) (x k) 1 -
            (α : 𝕜) * ((InnerProductSpace.toDual 𝕜 H).symm I) (x j) *
              starRingEnd 𝕜 (((InnerProductSpace.toDual 𝕜 H).symm I) (x k))).PosSemidef := by
  let h_rep : H := (InnerProductSpace.toDual 𝕜 H).symm I
  change ‖h_rep‖ ^ 2 - α⁻¹ ≤ (quadError 𝕜 H D I n) ^ 2 ↔
    ∀ x : Fin n → D,
      (Matrix.of fun j k : Fin n ↦
        kernel H (x j) (x k) 1 -
          (α : 𝕜) * h_rep (x j) * starRingEnd 𝕜 (h_rep (x k))).PosSemidef
  rcases isEmpty_or_nonempty (Fin n → D) with hemp | hne
  · refine ⟨fun _ x ↦ (hemp.false x).elim, fun _ ↦ ?_⟩
    have hD : IsEmpty D := ⟨fun d ↦ hemp.false (fun _ ↦ d)⟩
    have : Subsingleton H := subsingleton_of_isEmpty (H := H) (D := D)
    have h0 : h_rep = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, quadError_eq_zero_of_isEmpty]
    have hinv : 0 < α⁻¹ := inv_pos.mpr hα
    nlinarith
  · let hneP : Nonempty ((Fin n → D) × (Fin n → 𝕜)) := ⟨(hne.some, 0)⟩
    have hnn (p : (Fin n → D) × (Fin n → 𝕜)) :
        0 ≤ worstCaseQuadError I (quadRuleCLM 𝕜 H p.1 p.2) := norm_nonneg _
    rw [quadError_def, le_sq_ciInf_iff hnn, Prod.forall]
    refine forall_congr' fun x ↦ ?_
    let p : H := (sampleSubspace H x).starProjection h_rep
    have hp_mem_sub : p ∈ sampleSubspace H x := (sampleSubspace H x).starProjection_apply_mem h_rep
    have hdual_ker (i : Fin n) :
        (InnerProductSpace.toDual 𝕜 H) (kerFun H (x i) 1) = eval H (x i) := by
      ext f
      rw [InnerProductSpace.toDual_apply_apply, kerFun_inner, RCLike.inner_apply, map_one,
        mul_one, eval_apply]
    have hnorm_w (w : Fin n → 𝕜) :
        worstCaseQuadError I (quadRuleCLM 𝕜 H x w) =
          ‖h_rep - ∑ i : Fin n, starRingEnd 𝕜 (w i) • kerFun H (x i) 1‖ := by
      have hmap : (InnerProductSpace.toDual 𝕜 H)
            (h_rep - ∑ i : Fin n, starRingEnd 𝕜 (w i) • kerFun H (x i) 1) =
          I - quadRuleCLM 𝕜 H x w := by
        rw [map_sub, LinearIsometryEquiv.apply_symm_apply, map_sum]
        congr 1
        rw [quadRuleCLM_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearIsometryEquiv.map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply,
          hdual_ker]
      rw [worstCaseQuadError_def, ← hmap, LinearIsometryEquiv.norm_map]
    have hpyth_p : ‖h_rep - p‖ ^ 2 + ‖p‖ ^ 2 = ‖h_rep‖ ^ 2 := by
      have horth : ⟪h_rep - p, p⟫_𝕜 = 0 :=
        (sampleSubspace H x).starProjection_inner_eq_zero h_rep p hp_mem_sub
      have hsum := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (h_rep - p) p horth
      simpa only [sub_add_cancel, ← sq] using hsum.symm
    have hforall_w : (∀ w : Fin n → 𝕜,
          ‖h_rep‖ ^ 2 - α⁻¹ ≤ worstCaseQuadError I (quadRuleCLM 𝕜 H x w) ^ 2) ↔
        ‖p‖ ^ 2 ≤ α⁻¹ := by
      constructor
      · intro hw
        have hp_span : p ∈ Submodule.span 𝕜 (Set.range fun i : Fin n ↦ kerFun H (x i) 1) := by
          rw [← sampleSubspace_def]
          exact hp_mem_sub
        obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun 𝕜 |>.mp hp_span
        let w : Fin n → 𝕜 := fun i ↦ starRingEnd 𝕜 (c i)
        have hw_eq : (∑ i : Fin n, starRingEnd 𝕜 (w i) • kerFun H (x i) 1) = p := by
          simpa [w, p] using hc
        have h1 := hw w
        rw [hnorm_w, hw_eq] at h1
        linarith
      · intro hp w
        rw [hnorm_w]
        let v : H := ∑ i : Fin n, starRingEnd 𝕜 (w i) • kerFun H (x i) 1
        have hv_mem : v ∈ sampleSubspace H x :=
          Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (kerFun_one_mem_sampleSubspace x i)
        have horth : ⟪h_rep - p, p - v⟫_𝕜 = 0 :=
          (sampleSubspace H x).starProjection_inner_eq_zero h_rep (p - v)
            (Submodule.sub_mem _ hp_mem_sub hv_mem)
        have hdecomp : h_rep - v = (h_rep - p) + (p - v) := by abel
        have hsq : ‖h_rep - v‖ ^ 2 = ‖h_rep - p‖ ^ 2 + ‖p - v‖ ^ 2 := by
          rw [hdecomp]
          simpa only [← sq] using
            norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (h_rep - p) (p - v) horth
        have hpv : 0 ≤ ‖p - v‖ ^ 2 := sq_nonneg _
        linarith
    rw [hforall_w]
    have hp_eq_proj : p = (pullbackKer H x)ᗮ.starProjection h_rep := by
      have hp_mem : p ∈ (pullbackKer H x)ᗮ := by
        rw [orthogonal_pullbackKer_eq_sampleSubspace]
        exact hp_mem_sub
      refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem fun v hv ↦ ?_).symm
      rw [orthogonal_pullbackKer_eq_sampleSubspace] at hv
      exact (sampleSubspace H x).starProjection_inner_eq_zero h_rep v hv
    have hp_norm : ‖p‖ = ‖(Submodule.Quotient.mk h_rep : PullbackSpace H x)‖ := by
      rw [hp_eq_proj, ← norm_mk_pullbackSpace_eq_norm_starProjection]
    have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα
    have hnorm_iff : ‖p‖ ^ 2 ≤ α⁻¹ ↔
        ‖(Submodule.Quotient.mk h_rep : PullbackSpace H x)‖ ≤ Real.sqrt α⁻¹ := by
      conv_lhs => rw [hp_norm, ← Real.sq_sqrt hinv_pos.le]
      exact sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)
    rw [hnorm_iff]
    let g : Fin n → 𝕜 := fun j ↦ h_rep (x j)
    have hexists_iff : ‖(Submodule.Quotient.mk h_rep : PullbackSpace H x)‖ ≤ Real.sqrt α⁻¹ ↔
        ∃ f' : PullbackSpace H x, (∀ j : Fin n, f' j = g j) ∧ ‖f'‖ ≤ Real.sqrt α⁻¹ := by
      refine ⟨fun hle ↦
        ⟨Submodule.Quotient.mk h_rep, fun j ↦ pullbackSpace_mk_apply x h_rep j, hle⟩,
        fun ⟨f', hf', hle⟩ ↦ ?_⟩
      have heq : f' = (Submodule.Quotient.mk h_rep : PullbackSpace H x) :=
        RKHS.ext fun j ↦ (hf' j).trans (pullbackSpace_mk_apply x h_rep j).symm
      rwa [← heq]
    rw [hexists_iff, exists_coe_eq_and_norm_le_iff_posSemidef (Real.sqrt_nonneg _)]
    -- Bridge operator-valued PosSemidef on `PullbackSpace H x` to scalar `Matrix.PosSemidef`
    let M_op : Matrix (Fin n) (Fin n) (𝕜 →L[𝕜] 𝕜) :=
      (Real.sqrt α⁻¹ : 𝕜) ^ 2 • kernel (PullbackSpace H x) - outerKernel 𝕜 g
    let G : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun j k : Fin n ↦
      kernel H (x j) (x k) 1 - (α : 𝕜) * h_rep (x j) * starRingEnd 𝕜 (h_rep (x k))
    have hker_conj (j k : Fin n) : star (kernel H (x k) (x j) 1) = kernel H (x j) (x k) 1 := by
      have hadj : ((kernel H (x k) (x j)).adjoint 1 : 𝕜) = kernel H (x j) (x k) 1 :=
        congrArg (fun T : 𝕜 →L[𝕜] 𝕜 ↦ T 1) ((isHermitian_kernel H).apply (x j) (x k))
      have hin := ContinuousLinearMap.adjoint_inner_right (kernel H (x k) (x j)) 1 1
      rw [hadj] at hin
      simpa [RCLike.inner_apply, RCLike.star_def] using hin.symm
    have hG_herm : G.IsHermitian := by
      ext j k
      simp only [G, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul, hker_conj,
        RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, RCLike.conj_ofReal]
      ring
    have hM_herm : M_op.IsHermitian := by
      have hcsa : IsSelfAdjoint ((Real.sqrt α⁻¹ : 𝕜) ^ 2) := by
        rw [← RCLike.ofReal_pow]
        exact IsSelfAdjoint.of_nonneg (RCLike.ofReal_nonneg.mpr (sq_nonneg _))
      exact ((isHermitian_kernel (PullbackSpace H x)).smul hcsa).sub
        (posSemidef_outerKernel 𝕜 g).isHermitian
    have hα_sqrt : (α : 𝕜) * (Real.sqrt α⁻¹ : 𝕜) ^ 2 = 1 := by
      rw [← RCLike.ofReal_pow, Real.sq_sqrt hinv_pos.le, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ hα.ne', RCLike.ofReal_one]
    have hentry (j k : Fin n) (w w' : 𝕜) :
        (α : 𝕜) * ⟪M_op k j w, w'⟫_𝕜 = star w * G j k * w' := by
      have hk1 : ⟪kernel (PullbackSpace H x) k j w, w'⟫_𝕜 =
          star w * kernel H (x j) (x k) 1 * w' := by
        rw [kernel_pullbackSpace]
        have hw : kernel H (x k) (x j) w = w * kernel H (x k) (x j) 1 := by
          simpa using (kernel H (x k) (x j)).map_smul w (1 : 𝕜)
        rw [hw, RCLike.inner_apply, ← RCLike.star_def, star_mul, hker_conj]
        ring
      have hk2 : ⟪outerKernel 𝕜 g k j w, w'⟫_𝕜 =
          star w * (h_rep (x j) * starRingEnd 𝕜 (h_rep (x k))) * w' := by
        rw [outerKernel_inner, RCLike.inner_apply, RCLike.inner_apply, map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply, RCLike.star_def]
        simp only [g]
        ring
      simp only [M_op, Matrix.sub_apply, Matrix.smul_apply, sub_apply, smul_apply, inner_sub_left,
        inner_smul_left, hk1, hk2, G, Matrix.of_apply]
      have hconj_c : conj ((Real.sqrt α⁻¹ : 𝕜) ^ 2) = (Real.sqrt α⁻¹ : 𝕜) ^ 2 := by
        rw [← RCLike.ofReal_pow, RCLike.conj_ofReal]
      rw [hconj_c, mul_sub, ← mul_assoc (α : 𝕜) ((Real.sqrt α⁻¹ : 𝕜) ^ 2), hα_sqrt, one_mul]
      ring
    rw [show ((Real.sqrt α⁻¹ : 𝕜) ^ 2 • kernel (PullbackSpace H x) - outerKernel 𝕜 g) = M_op
      from rfl,
      show (Matrix.of fun j k : Fin n ↦
        kernel H (x j) (x k) 1 - (α : 𝕜) * h_rep (x j) * starRingEnd 𝕜 (h_rep (x k))) = G from rfl,
      posSemidef_iff_re_sum_kernel', Matrix.posSemidef_iff_dotProduct_mulVec]
    simp only [hM_herm, hG_herm, true_and]
    rw [← Finsupp.equivFunOnFinite.forall_congr_right]
    refine forall_congr' fun vv ↦ ?_
    let z : Fin n → 𝕜 := Finsupp.equivFunOnFinite vv
    have hsum_eq : (α : 𝕜) * (vv.sum fun j w ↦ vv.sum fun k w' ↦ ⟪M_op k j w, w'⟫_𝕜) =
        star z ⬝ᵥ (G *ᵥ z) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      conv_lhs =>
        arg 2; arg 2; ext j
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      rw [Finset.mul_sum]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, z, Finsupp.equivFunOnFinite_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hentry j k (vv j) (vv k)]
      ring
    have hconj : star (star z ⬝ᵥ (G *ᵥ z)) = star z ⬝ᵥ (G *ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul,
        star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hkj : star (G k j) = G j k := hG_herm.apply j k
      rw [hkj]
      ring
    have him : RCLike.im (star z ⬝ᵥ (G *ᵥ z)) = 0 := by
      rw [RCLike.star_def] at hconj
      exact RCLike.conj_eq_iff_im.mp hconj
    have hre := congrArg RCLike.re hsum_eq
    rw [RCLike.re_ofReal_mul] at hre
    refine ⟨fun h ↦ RCLike.nonneg_iff.mpr ⟨hre ▸ mul_nonneg hα.le h, him⟩, fun h ↦ ?_⟩
    have hre_nn : 0 ≤ RCLike.re (star z ⬝ᵥ (G *ᵥ z)) := (RCLike.nonneg_iff.mp h).1
    rw [← hre] at hre_nn
    exact nonneg_of_mul_nonneg_right hre_nn hα

/-- Weighted-integration specialization of `sq_quadError_ge_iff_posSemidef`: for any `h : Lp 𝕜 2 μ`,
`n : ℕ`, and `α > 0`, `‖intRepresenter 𝕜 H D μ h‖ ^ 2 - α⁻¹ ≤ (intQuadError 𝕜 H D μ h n) ^ 2`
holds if and only if for every `x : Fin n → D` the matrix
`(kernel H (x j) (x k) 1 - α * h_rep (x j) * conj (h_rep (x k)))_{j, k}` is positive
semidefinite. -/
theorem sq_intQuadError_ge_iff_posSemidef (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (D : Type*) [MeasurableSpace D] [RKHS 𝕜 H D 𝕜]
    (μ : Measure D) [IsEmbeddedRKHS 𝕜 H D μ] (h : Lp 𝕜 2 μ) (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ‖intRepresenter 𝕜 H D μ h‖ ^ 2 - α⁻¹ ≤ (intQuadError 𝕜 H D μ h n) ^ 2 ↔
      ∀ x : Fin n → D,
        (Matrix.of fun j k : Fin n ↦
          kernel H (x j) (x k) 1 -
            (α : 𝕜) * intRepresenter 𝕜 H D μ h (x j) *
              starRingEnd 𝕜 (intRepresenter 𝕜 H D μ h (x k))).PosSemidef :=
  sq_quadError_ge_iff_posSemidef 𝕜 H D (intFunctional 𝕜 H D μ h) n hα

end PosSemidefLowerBound

end Quadrature

/-! ### 6. Eventual asymptotic comparison relations -/

/-- Eventual asymptotic upper bound `u ≼ v`: there exists `C > 0` such that `u n ≤ C * v n` for
all sufficiently large `n`. -/
def asympLe (u v : ℕ → ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ n in Filter.atTop, u n ≤ C * v n

/-- Unfolding equivalence for `Papers.arxiv_2108_11853.asympLe`. -/
theorem asympLe_def (u v : ℕ → ℝ) :
    asympLe u v ↔ ∃ C > 0, ∀ᶠ n in Filter.atTop, u n ≤ C * v n := by rfl

/-- Eventual asymptotic lower bound `u ≽ v`, defined as `asympLe v u`. -/
def asympGe (u v : ℕ → ℝ) : Prop :=
  asympLe v u

/-- Unfolding equivalence for `Papers.arxiv_2108_11853.asympGe`. -/
theorem asympGe_def (u v : ℕ → ℝ) : asympGe u v ↔ asympLe v u := by rfl

/-- Eventual asymptotic equivalence `u ≍ v`, defined as `asympLe u v ∧ asympLe v u`. -/
def asympEq (u v : ℕ → ℝ) : Prop :=
  asympLe u v ∧ asympLe v u

/-- Unfolding equivalence for `Papers.arxiv_2108_11853.asympEq`. -/
theorem asympEq_def (u v : ℕ → ℝ) : asympEq u v ↔ asympLe u v ∧ asympLe v u := by rfl

/-- Reflexivity of `asympLe`. -/
@[refl]
theorem asympLe_refl (u : ℕ → ℝ) : asympLe u u :=
  ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ by rw [one_mul]⟩

/-- Transitivity of `asympLe`. -/
@[trans]
theorem asympLe.trans {u v w : ℕ → ℝ} (h₁ : asympLe u v) (h₂ : asympLe v w) : asympLe u w := by
  obtain ⟨C₁, hC₁, huv⟩ := h₁
  obtain ⟨C₂, hC₂, hvw⟩ := h₂
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [huv, hvw] with n hn₁ hn₂
  calc u n ≤ C₁ * v n := hn₁
    _ ≤ C₁ * (C₂ * w n) := mul_le_mul_of_nonneg_left hn₂ hC₁.le
    _ = (C₁ * C₂) * w n := (mul_assoc C₁ C₂ (w n)).symm

/-- Reflexivity of `asympGe`. -/
@[refl]
theorem asympGe_refl (u : ℕ → ℝ) : asympGe u u :=
  asympLe_refl u

/-- Transitivity of `asympGe`. -/
@[trans]
theorem asympGe.trans {u v w : ℕ → ℝ} (h₁ : asympGe u v) (h₂ : asympGe v w) : asympGe u w :=
  asympLe.trans h₂ h₁

/-- Reflexivity of `asympEq`. -/
@[refl]
theorem asympEq_refl (u : ℕ → ℝ) : asympEq u u :=
  ⟨asympLe_refl u, asympLe_refl u⟩

/-- Symmetry of `asympEq`. -/
@[symm]
theorem asympEq.symm {u v : ℕ → ℝ} (h : asympEq u v) : asympEq v u :=
  ⟨h.2, h.1⟩

/-- Symmetry equivalence for `asympEq`. -/
theorem asympEq_comm {u v : ℕ → ℝ} : asympEq u v ↔ asympEq v u :=
  ⟨asympEq.symm, asympEq.symm⟩

/-- Transitivity of `asympEq`. -/
@[trans]
theorem asympEq.trans {u v w : ℕ → ℝ} (h₁ : asympEq u v) (h₂ : asympEq v w) : asympEq u w :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Monotonicity of `asympLe` under `Real.sqrt`. -/
theorem asympLe.sqrt {u v : ℕ → ℝ} (h : asympLe u v) :
    asympLe (fun n ↦ Real.sqrt (u n)) (fun n ↦ Real.sqrt (v n)) := by
  obtain ⟨C, hC, huv⟩ := h
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [huv] with n hn
  rw [← Real.sqrt_mul hC.le]
  exact Real.sqrt_le_sqrt hn

/-- Monotonicity of `asympEq` under `Real.sqrt`. -/
theorem asympEq.sqrt {u v : ℕ → ℝ} (h : asympEq u v) :
    asympEq (fun n ↦ Real.sqrt (u n)) (fun n ↦ Real.sqrt (v n)) :=
  ⟨h.1.sqrt, h.2.sqrt⟩

/-- Monotonicity of `asympLe` under squaring when `u` is eventually nonnegative. -/
theorem asympLe.sq {u v : ℕ → ℝ} (hu : ∀ᶠ n in Filter.atTop, 0 ≤ u n) (h : asympLe u v) :
    asympLe (fun n ↦ u n ^ 2) (fun n ↦ v n ^ 2) := by
  obtain ⟨C, hC, huv⟩ := h
  refine ⟨C ^ 2, pow_pos hC 2, ?_⟩
  filter_upwards [hu, huv] with n hnu hnuv
  calc u n ^ 2 ≤ (C * v n) ^ 2 := pow_le_pow_left₀ hnu hnuv 2
    _ = C ^ 2 * v n ^ 2 := mul_pow C (v n) 2

/-- For eventually nonnegative sequences `u` and `v`, squaring preserves and reflects `asympLe`. -/
theorem asympLe_sq_iff {u v : ℕ → ℝ} (hu : ∀ᶠ n in Filter.atTop, 0 ≤ u n)
    (hv : ∀ᶠ n in Filter.atTop, 0 ≤ v n) :
    asympLe (fun n ↦ u n ^ 2) (fun n ↦ v n ^ 2) ↔ asympLe u v := by
  refine ⟨fun h ↦ ?_, asympLe.sq hu⟩
  obtain ⟨C, hC, hsq⟩ := h.sqrt
  refine ⟨C, hC, ?_⟩
  filter_upwards [hu, hv, hsq] with n hnu hnv hn
  rwa [Real.sqrt_sq hnu, Real.sqrt_sq hnv] at hn

/-- For eventually nonnegative sequences `u` and `v`, squaring preserves and reflects `asympEq`. -/
theorem asympEq_sq_iff {u v : ℕ → ℝ} (hu : ∀ᶠ n in Filter.atTop, 0 ≤ u n)
    (hv : ∀ᶠ n in Filter.atTop, 0 ≤ v n) :
    asympEq (fun n ↦ u n ^ 2) (fun n ↦ v n ^ 2) ↔ asympEq u v :=
  and_congr (asympLe_sq_iff hu hv) (asympLe_sq_iff hv hu)

/-- For eventually nonnegative sequences `u` and `v`, `Real.sqrt` preserves and reflects
`asympLe`. -/
theorem asympLe_sqrt_iff {u v : ℕ → ℝ} (hu : ∀ᶠ n in Filter.atTop, 0 ≤ u n)
    (hv : ∀ᶠ n in Filter.atTop, 0 ≤ v n) :
    asympLe (fun n ↦ Real.sqrt (u n)) (fun n ↦ Real.sqrt (v n)) ↔ asympLe u v := by
  refine ⟨fun h ↦ ?_, asympLe.sqrt⟩
  obtain ⟨C, hC, hsq⟩ := h.sq (Eventually.of_forall fun n ↦ Real.sqrt_nonneg (u n))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hu, hv, hsq] with n hnu hnv hn
  rwa [Real.sq_sqrt hnu, Real.sq_sqrt hnv] at hn

/-- For eventually nonnegative sequences `u` and `v`, `Real.sqrt` preserves and reflects
`asympEq`. -/
theorem asympEq_sqrt_iff {u v : ℕ → ℝ} (hu : ∀ᶠ n in Filter.atTop, 0 ≤ u n)
    (hv : ∀ᶠ n in Filter.atTop, 0 ≤ v n) :
    asympEq (fun n ↦ Real.sqrt (u n)) (fun n ↦ Real.sqrt (v n)) ↔ asympEq u v :=
  and_congr (asympLe_sqrt_iff hu hv) (asympLe_sqrt_iff hv hu)

/-- For eventually nonnegative sequences `u` and `v`, `asympLe u v` is equivalent to
`u =O[Filter.atTop] v`. -/
theorem asympLe_iff_isBigO {u v : ℕ → ℝ} (hu : ∀ᶠ n in Filter.atTop, 0 ≤ u n)
    (hv : ∀ᶠ n in Filter.atTop, 0 ≤ v n) :
    asympLe u v ↔ u =O[Filter.atTop] v := by
  rw [asympLe_def, Asymptotics.isBigO_iff']
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [hu, hv, h] with n hnu hnv hn
    rwa [Real.norm_of_nonneg hnu, Real.norm_of_nonneg hnv]
  · filter_upwards [hu, hv, h] with n hnu hnv hn
    rwa [Real.norm_of_nonneg hnu, Real.norm_of_nonneg hnv] at hn

/-- For eventually nonnegative sequences `u` and `v`, `asympEq u v` is equivalent to
`u =Θ[Filter.atTop] v`. -/
theorem asympEq_iff_isTheta {u v : ℕ → ℝ} (hu : ∀ᶠ n in Filter.atTop, 0 ≤ u n)
    (hv : ∀ᶠ n in Filter.atTop, 0 ≤ v n) :
    asympEq u v ↔ u =Θ[Filter.atTop] v :=
  and_congr (asympLe_iff_isBigO hu hv) (asympLe_iff_isBigO hv hu)

end Papers.arxiv_2108_11853
