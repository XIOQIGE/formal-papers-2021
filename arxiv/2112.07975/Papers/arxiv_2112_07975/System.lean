module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Damianos Iosifidis, "Solving Linear Tensor Equations II: Including Parity Odd Terms in
4-dimensions", arXiv:2112.07975 (staged 2021-12-15), https://arxiv.org/abs/2112.07975.
Original paper copyright (c) 2021 Damianos Iosifidis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2112_07975.Contractions

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The 15×15 System, Exact Unique Solution, and Orientation Parity Invariance

This module formalizes the complete algebraic solution (Theorem 1 and its Corollary) of Section 3
of Damianos Iosifidis, *"Solving Linear Tensor Equations II: Including Parity Odd Terms in
$4$-dimensions"* (`arXiv:2112.07975`, staged 2021-12-15), on any $4$-dimensional real vector space
`(V, g, o)` with `g` symmetric nondegenerate, `Module.finrank ℝ V = 4`, and
`o : Orientation ℝ V (Fin 4)`, together with its pointwise lift to rank-$3$ covariant tensor fields
on any $4$-dimensional oriented smooth pseudo-Riemannian manifold `(M, g, o)`:

- The reduced source tensors `hatB` ($\hat{B}_{\alpha\mu\nu}$), corrected `breveB`
  ($\breve{B}_{\alpha\mu\nu}$), corrected `barB` ($\bar{B}_{\alpha\mu\nu}$), and corrected
  `ringB` ($\mathring{B}_{\alpha\mu\nu}$).
- The $15$-component tensor columns `Nvec` ($\mathcal{N}$) and `Bvec` ($\mathcal{B}$), and the
  exact matrix system `systemMatrix_mulVec_Nvec` ($A\mathcal{N} = \mathcal{B}$) when
  $\det(\Gamma) \neq 0$.
- The exact solution operator `solutionN` corresponding to `\label{NNN}`, the finite-dimensional
  injectivity-to-bijectivity equivalence `linearTensorOp_eq_iff_eq_solutionN` (`∃! N`), the
  homogeneous corollary `eq_zero_of_linearTensorOp_eq_zero`, orientation-reversal invariance
  `solutionN_neg_orientation`, and the pointwise manifold-field theorems
  `existsUnique_linearTensorOp_eq_manifold` and `eq_zero_of_linearTensorOp_eq_zero_manifold`.

## Main declarations

- `Papers.arxiv_2112_07975.hatB`, `Papers.arxiv_2112_07975.breveB`,
  `Papers.arxiv_2112_07975.barB`, `Papers.arxiv_2112_07975.ringB`: reduced source tensor
  builders from `B` and `traceVec B`.
- `Papers.arxiv_2112_07975.Nvec`, `Papers.arxiv_2112_07975.Bvec`: $15$-component system
  vectors.
- `Papers.arxiv_2112_07975.linearTensorOp_zero_traces_eq_hatB`,
  `Papers.arxiv_2112_07975.systemMatrix_mulVec_Nvec`: trace elimination `\label{eq2}` and the
  $15 \times 15$ system $A\mathcal{N} = \mathcal{B}$.
- `Papers.arxiv_2112_07975.solutionN`,
  `Papers.arxiv_2112_07975.eq_solutionN_of_linearTensorOp_eq`,
  `Papers.arxiv_2112_07975.linearTensorOp_injective`,
  `Papers.arxiv_2112_07975.linearTensorOp_bijective`,
  `Papers.arxiv_2112_07975.existsUnique_linearTensorOp_eq`,
  `Papers.arxiv_2112_07975.linearTensorOp_eq_iff_eq_solutionN`,
  `Papers.arxiv_2112_07975.linearTensorOp_solutionN`,
  `Papers.arxiv_2112_07975.eq_zero_of_linearTensorOp_eq_zero`: Theorem 1 and its Corollary.
- `Papers.arxiv_2112_07975.hatB_neg_orientation`,
  `Papers.arxiv_2112_07975.breveB_neg_orientation`,
  `Papers.arxiv_2112_07975.barB_neg_orientation`,
  `Papers.arxiv_2112_07975.ringB_neg_orientation`,
  `Papers.arxiv_2112_07975.solutionN_neg_orientation`: invariance under
  `(o, bmat, b, c) ↦ (-o, -bmat, -b, -c)`.
- `Papers.arxiv_2112_07975.existsUnique_linearTensorOp_eq_manifold`,
  `Papers.arxiv_2112_07975.eq_zero_of_linearTensorOp_eq_zero_manifold`: pointwise lifting to
  rank-$3$ covariant tensor fields on any $4$-dimensional oriented smooth pseudo-Riemannian
  manifold.

## Source correspondence

- Section 2–3, Theorem 1 (lines 112–175, `\label{NNN}` lines 318–322): `solutionN`,
  `existsUnique_linearTensorOp_eq`, `linearTensorOp_eq_iff_eq_solutionN`,
  `existsUnique_linearTensorOp_eq_manifold`.
- Section 3, proof equations `\label{1}`–`\label{6}` (lines 225–230), `\label{e1}`–`\label{e3}`
  (lines 239–257), and `\label{ee1}`–`\label{ee6}` (lines 259–289): `systemMatrix_mulVec_Nvec`.
- Section 3, Corollary (lines 339–341): `eq_zero_of_linearTensorOp_eq_zero`,
  `eq_zero_of_linearTensorOp_eq_zero_manifold`.

## Formalization Notes

- Section 3 (lines 166 and 245, `\breve{B}`): the printed formula writes `- 2 (-1)^s` in place of
  the corrected `+ 2 (-1)^s` (`breveB`).
- Section 3 (lines 169 and 292, `\bar{B}`): the printed formula writes
  `B^{(j)}_{[\alpha} g_{\mu]\nu}` in place of the corrected `B^{(j)}_{[\alpha} g_{\nu]\mu}`
  (`barB`).
- Section 3 (lines 172 and 296, `\mathring{B}`): the printed formula writes
  `\mathring{B}_{\alpha\beta\gamma}` on the right-hand side instead of
  `\hat{B}_{\alpha\beta\gamma}` (`ringB`).
- Section 3 (lines 226–227): `(a_4, a_5, a_6)` permutation ordering corrected in `systemMatrix`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2112_07975

noncomputable section

section SourceBuilders

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {g : LinearMap.BilinForm ℝ V} (hnd : g.Nondegenerate)
  (hdim : Module.finrank ℝ V = 4) (o : Orientation ℝ V (Fin 4))

private lemma volumeForm_swap01 (a b c d : V) :
    g.volumeForm hdim o ![a, b, c, d] = -g.volumeForm hdim o ![b, a, c, d] := by
  have h : ![a, b, c, d] = ![b, a, c, d] ∘ Equiv.swap (0 : Fin 4) 1 := by
    ext k; fin_cases k <;> rfl
  rw [h, (g.volumeForm hdim o).map_swap _ (by decide : (0 : Fin 4) ≠ 1)]

private lemma traceVec_neg_orientation (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (j : Fin 4) :
    traceVec hnd hdim (-o) B j = signDiag4 j j • traceVec hnd hdim o B j := by
  fin_cases j <;> simp [signDiag4_apply]

private lemma signDiag4_conj_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (signDiag4 * M * signDiag4) i j = signDiag4 i i * M i j * signDiag4 j j := by
  rw [signDiag4_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp

private lemma volumeForm_zero0 (u v w : V) :
    g.volumeForm hdim o ![0, u, v, w] = 0 := by
  simpa only [alt4ToLinear_apply, LinearMap.zero_apply] using
    congrArg (fun T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ ↦ T u v w)
      (alt4ToLinear (g.volumeForm hdim o)).map_zero

private lemma vec4_0 {α : Type*} (x₀ x₁ x₂ x₃ : α) : ![x₀, x₁, x₂, x₃] 0 = x₀ := rfl
private lemma vec4_1 {α : Type*} (x₀ x₁ x₂ x₃ : α) : ![x₀, x₁, x₂, x₃] 1 = x₁ := rfl
private lemma vec4_2 {α : Type*} (x₀ x₁ x₂ x₃ : α) : ![x₀, x₁, x₂, x₃] 2 = x₂ := rfl
private lemma vec4_3 {α : Type*} (x₀ x₁ x₂ x₃ : α) : ![x₀, x₁, x₂, x₃] 3 = x₃ := rfl
private lemma castSucc_0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
private lemma castSucc_1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
private lemma castSucc_2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl

private lemma epsContract₁₂_neg_orientation (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    epsContract₁₂ hnd hdim (-o) T = -epsContract₁₂ hnd hdim o T := by
  ext u v w
  simp [epsContract₁₂_def]

/-- Reduced source tensor `\hat{B}` obtained by eliminating the four tensor traces via
`\Gamma⁻¹`. -/
def hatB (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  let Γinv := (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c)⁻¹
  let a₇₄ : Fin 4 → ℝ := ![a₇ 0, a₇ 1, a₇ 2, c 0]
  let a₈₄ : Fin 4 → ℝ := ![a₈ 0, a₈ 1, a₈ 2, c 1]
  let a₉₄ : Fin 4 → ℝ := ![a₉ 0, a₉ 1, a₉ 2, c 2]
  let tr : Fin 4 → ((V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ V) :=
    ![trace1 g hnd, trace2 g hnd, trace3 g hnd, axialTrace g hnd hdim o]
  LinearMap.id -
    ∑ i : Fin 4, ∑ j : Fin 4,
      ((a₇₄ i * Γinv i j) • (covectorMetric1 g).comp (tr j) +
       (a₈₄ i * Γinv i j) • (covectorMetric2 g).comp (tr j) +
       (a₉₄ i * Γinv i j) • (covectorMetric3 g).comp (tr j)) -
    ∑ i : Fin 3, ∑ j : Fin 4,
      (b i * Γinv i.castSucc j) • (epsCovector g hnd hdim o).comp (tr j)

/-- Evaluation formula for `hatB`. -/
@[simp, grind =]
theorem hatB_apply (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    hatB hnd hdim o a a₇ a₈ a₉ bmat b c B u v w =
      let Γinv := (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c)⁻¹;
      let a₇₄ : Fin 4 → ℝ := ![a₇ 0, a₇ 1, a₇ 2, c 0];
      let a₈₄ : Fin 4 → ℝ := ![a₈ 0, a₈ 1, a₈ 2, c 1];
      let a₉₄ : Fin 4 → ℝ := ![a₉ 0, a₉ 1, a₉ 2, c 2];
      let Btr := traceVec hnd hdim o B;
      B u v w -
        ∑ i : Fin 4, ∑ j : Fin 4,
          (a₇₄ i * Γinv i j * Btr j v * g u w +
           a₈₄ i * Γinv i j * Btr j w * g u v +
           a₉₄ i * Γinv i j * Btr j u * g v w) -
        ∑ i : Fin 3, ∑ j : Fin 4,
          b i * Γinv i.castSucc j *
            g.volumeForm hdim o ![g.metricSharp hnd (Btr j), u, v, w] := by
  have htr (j : Fin 4) :
      ![trace1 g hnd, trace2 g hnd, trace3 g hnd, axialTrace g hnd hdim o] j B =
        traceVec hnd hdim o B j := by fin_cases j <;> rfl
  simp only [hatB, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, htr,
    covectorMetric1_apply, covectorMetric2_apply, covectorMetric3_apply, epsCovector_apply,
    smul_eq_mul, mul_assoc]

/-- `hatB` is invariant under reversing orientation `o ↦ -o` and negating pseudo-scalars
`(bmat, b, c) ↦ (-bmat, -b, -c)`. -/
theorem hatB_neg_orientation (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    hatB hnd hdim (-o) a a₇ a₈ a₉ (-bmat) (-b) (-c) =
      hatB hnd hdim o a a₇ a₈ a₉ bmat b c := by
  ext B u v w
  simp only [hatB_apply, inv_traceMatrix_neg_pseudoScalars, Pi.neg_apply]
  have heps (j : Fin 4) :
      g.volumeForm hdim (-o) ![g.metricSharp hnd (traceVec hnd hdim (-o) B j), u, v, w] =
        -signDiag4 j j *
          g.volumeForm hdim o ![g.metricSharp hnd (traceVec hnd hdim o B j), u, v, w] := by
    rw [traceVec_neg_orientation, LinearMap.BilinForm.volumeForm_neg_orientation, _root_.neg_apply]
    have h1 := (epsCovector g hnd hdim o).map_smul (signDiag4 j j) (traceVec hnd hdim o B j)
    have h2 := congrArg (fun T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ ↦ T u v w) h1
    simp only [epsCovector_apply, LinearMap.smul_apply, smul_eq_mul] at h2
    rw [h2]; ring
  simp_rw [heps]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, castSucc_0, castSucc_1, castSucc_2,
    traceVec_neg_orientation, signDiag4_conj_apply, LinearMap.smul_apply, smul_eq_mul,
    signDiag4_apply, Matrix.diagonal_apply_eq, vec4_0, vec4_1, vec4_2, vec4_3]
  ring

/-- First dual-contracted reduced source tensor `\breve{B}` built from `hatB` and the trace
correction with sign `+ 2(-1)^s`. -/
def breveB (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  let Γinv := (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c)⁻¹
  let sgn : ℝ := (-1 : ℝ) ^ sigNeg g.toQuadraticMap
  let tr : Fin 4 → ((V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ V) :=
    ![trace1 g hnd, trace2 g hnd, trace3 g hnd, axialTrace g hnd hdim o]
  (epsContract₁₂ hnd hdim o).comp (hatB hnd hdim o a a₇ a₈ a₉ bmat b c) +
    (2 * sgn) • ∑ j : Fin 4,
      ((bmat 1 0 + bmat 1 2 + bmat 2 0 + bmat 2 2) * Γinv 0 j +
       (bmat 0 0 + bmat 0 2 - bmat 2 0 - bmat 2 2) * Γinv 1 j -
       (bmat 0 0 + bmat 0 2 + bmat 1 0 + bmat 1 2) * Γinv 2 j) •
        ((1 / 2 : ℝ) • ((covectorMetric3 g - covectorMetric1 g).comp (tr j)))

/-- Evaluation formula for `breveB`. -/
@[simp, grind =]
theorem breveB_apply (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    breveB hnd hdim o a a₇ a₈ a₉ bmat b c B u v w =
      let Γinv := (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c)⁻¹;
      let Btr := traceVec hnd hdim o B;
      let sgn : ℝ := (-1 : ℝ) ^ sigNeg g.toQuadraticMap;
      epsContract₁₂ hnd hdim o (hatB hnd hdim o a a₇ a₈ a₉ bmat b c B) u v w +
        sgn * ∑ j : Fin 4,
          ((bmat 1 0 + bmat 1 2 + bmat 2 0 + bmat 2 2) * Γinv 0 j +
           (bmat 0 0 + bmat 0 2 - bmat 2 0 - bmat 2 2) * Γinv 1 j -
           (bmat 0 0 + bmat 0 2 + bmat 1 0 + bmat 1 2) * Γinv 2 j) *
            (Btr j u * g v w - Btr j v * g u w) := by
  have htr (j : Fin 4) :
      ![trace1 g hnd, trace2 g hnd, trace3 g hnd, axialTrace g hnd hdim o] j B =
        traceVec hnd hdim o B j := by fin_cases j <;> rfl
  simp only [breveB, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sub_apply, htr, covectorMetric3_apply,
    covectorMetric1_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- `breveB` negates under reversing orientation `o ↦ -o` and negating pseudo-scalars
`(bmat, b, c) ↦ (-bmat, -b, -c)`. -/
theorem breveB_neg_orientation (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    breveB hnd hdim (-o) a a₇ a₈ a₉ (-bmat) (-b) (-c) =
      -breveB hnd hdim o a a₇ a₈ a₉ bmat b c := by
  ext B u v w
  simp only [breveB_apply, LinearMap.neg_apply, hatB_neg_orientation,
    epsContract₁₂_neg_orientation, inv_traceMatrix_neg_pseudoScalars, Pi.neg_apply]
  simp only [Fin.sum_univ_four, traceVec_neg_orientation, signDiag4_conj_apply,
    LinearMap.smul_apply, smul_eq_mul, signDiag4_apply, Matrix.diagonal_apply_eq,
    vec4_0, vec4_1, vec4_2, vec4_3]
  ring

/-- Second dual-contracted reduced source tensor `\bar{B}` built from `hatB` and the
antisymmetrized metric combination `B^{(j)}_{[\alpha} g_{\nu]\mu}`. -/
def barB (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  let Γinv := (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c)⁻¹
  let sgn : ℝ := (-1 : ℝ) ^ sigNeg g.toQuadraticMap
  let tr : Fin 4 → ((V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ V) :=
    ![trace1 g hnd, trace2 g hnd, trace3 g hnd, axialTrace g hnd hdim o]
  perm3Op.comp ((epsContract₁₂ hnd hdim o).comp
    (perm3Op.comp (hatB hnd hdim o a a₇ a₈ a₉ bmat b c))) -
    (2 * sgn) • ∑ j : Fin 4,
      ((bmat 1 0 + bmat 1 1 + bmat 2 0 + bmat 2 1) * Γinv 0 j +
       (bmat 0 0 + bmat 0 1 - bmat 2 0 - bmat 2 1) * Γinv 1 j -
       (bmat 0 0 + bmat 0 1 + bmat 1 0 + bmat 1 1) * Γinv 2 j) •
        ((1 / 2 : ℝ) • ((covectorMetric3 g - covectorMetric2 g).comp (tr j)))

/-- Evaluation formula for `barB`. -/
@[simp, grind =]
theorem barB_apply (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    barB hnd hdim o a a₇ a₈ a₉ bmat b c B u v w =
      let Γinv := (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c)⁻¹;
      let Btr := traceVec hnd hdim o B;
      let sgn : ℝ := (-1 : ℝ) ^ sigNeg g.toQuadraticMap;
      epsContract₁₂ hnd hdim o (perm3Op (hatB hnd hdim o a a₇ a₈ a₉ bmat b c B)) u w v -
        sgn * ∑ j : Fin 4,
          ((bmat 1 0 + bmat 1 1 + bmat 2 0 + bmat 2 1) * Γinv 0 j +
           (bmat 0 0 + bmat 0 1 - bmat 2 0 - bmat 2 1) * Γinv 1 j -
           (bmat 0 0 + bmat 0 1 + bmat 1 0 + bmat 1 1) * Γinv 2 j) *
            (Btr j u * g v w - Btr j w * g u v) := by
  have htr (j : Fin 4) :
      ![trace1 g hnd, trace2 g hnd, trace3 g hnd, axialTrace g hnd hdim o] j B =
        traceVec hnd hdim o B j := by fin_cases j <;> rfl
  simp only [barB, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, perm3Op_apply, htr, covectorMetric3_apply,
    covectorMetric2_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- `barB` negates under reversing orientation `o ↦ -o` and negating pseudo-scalars
`(bmat, b, c) ↦ (-bmat, -b, -c)`. -/
theorem barB_neg_orientation (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    barB hnd hdim (-o) a a₇ a₈ a₉ (-bmat) (-b) (-c) =
      -barB hnd hdim o a a₇ a₈ a₉ bmat b c := by
  ext B u v w
  simp only [barB_apply, LinearMap.neg_apply, hatB_neg_orientation,
    epsContract₁₂_neg_orientation, inv_traceMatrix_neg_pseudoScalars, Pi.neg_apply]
  simp only [Fin.sum_univ_four, traceVec_neg_orientation, signDiag4_conj_apply,
    LinearMap.smul_apply, smul_eq_mul, signDiag4_apply, Matrix.diagonal_apply_eq,
    vec4_0, vec4_1, vec4_2, vec4_3]
  ring

/-- Third dual-contracted reduced source tensor `\mathring{B}` built from `hatB` and the
antisymmetrized metric combination `B^{(j)}_{[\mu} g_{\nu]\alpha}`. -/
def ringB (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  let Γinv := (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c)⁻¹
  let sgn1 : ℝ := (-1 : ℝ) ^ (sigNeg g.toQuadraticMap + 1)
  let tr : Fin 4 → ((V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ V) :=
    ![trace1 g hnd, trace2 g hnd, trace3 g hnd, axialTrace g hnd hdim o]
  perm2Op.comp ((epsContract₁₂ hnd hdim o).comp
    (perm1Op.comp (hatB hnd hdim o a a₇ a₈ a₉ bmat b c))) -
    (2 * sgn1) • ∑ j : Fin 4,
      ((bmat 1 1 + bmat 1 2 + bmat 2 1 + bmat 2 2) * Γinv 0 j +
       (bmat 0 1 + bmat 0 2 - bmat 2 1 - bmat 2 2) * Γinv 1 j -
       (bmat 1 1 + bmat 1 2 + bmat 0 1 + bmat 0 2) * Γinv 2 j) •
        ((1 / 2 : ℝ) • ((covectorMetric1 g - covectorMetric2 g).comp (tr j)))

/-- Evaluation formula for `ringB`. -/
@[simp, grind =]
theorem ringB_apply (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    ringB hnd hdim o a a₇ a₈ a₉ bmat b c B u v w =
      let Γinv := (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c)⁻¹;
      let Btr := traceVec hnd hdim o B;
      let sgn : ℝ := (-1 : ℝ) ^ sigNeg g.toQuadraticMap;
      epsContract₁₂ hnd hdim o (perm1Op (hatB hnd hdim o a a₇ a₈ a₉ bmat b c B)) v w u +
        sgn * ∑ j : Fin 4,
          ((bmat 1 1 + bmat 1 2 + bmat 2 1 + bmat 2 2) * Γinv 0 j +
           (bmat 0 1 + bmat 0 2 - bmat 2 1 - bmat 2 2) * Γinv 1 j -
           (bmat 1 1 + bmat 1 2 + bmat 0 1 + bmat 0 2) * Γinv 2 j) *
            (Btr j v * g u w - Btr j w * g u v) := by
  have htr (j : Fin 4) :
      ![trace1 g hnd, trace2 g hnd, trace3 g hnd, axialTrace g hnd hdim o] j B =
        traceVec hnd hdim o B j := by fin_cases j <;> rfl
  simp only [ringB, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, perm2Op_apply, htr, covectorMetric1_apply,
    covectorMetric2_apply, smul_eq_mul, Finset.mul_sum, pow_succ]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- `ringB` negates under reversing orientation `o ↦ -o` and negating pseudo-scalars
`(bmat, b, c) ↦ (-bmat, -b, -c)`. -/
theorem ringB_neg_orientation (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    ringB hnd hdim (-o) a a₇ a₈ a₉ (-bmat) (-b) (-c) =
      -ringB hnd hdim o a a₇ a₈ a₉ bmat b c := by
  ext B u v w
  simp only [ringB_apply, LinearMap.neg_apply, hatB_neg_orientation,
    epsContract₁₂_neg_orientation, inv_traceMatrix_neg_pseudoScalars, Pi.neg_apply]
  simp only [Fin.sum_univ_four, traceVec_neg_orientation, signDiag4_conj_apply,
    LinearMap.smul_apply, smul_eq_mul, signDiag4_apply, Matrix.diagonal_apply_eq,
    vec4_0, vec4_1, vec4_2, vec4_3]
  ring

end SourceBuilders

section SystemVectors

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {g : LinearMap.BilinForm ℝ V} (hnd : g.Nondegenerate)
  (hdim : Module.finrank ℝ V = 4) (o : Orientation ℝ V (Fin 4))

/-- The $15$-component unknown tensor column `\mathcal{N}` of index permutations of `N` and
cyclic permutations of its three parity-odd dualizations `M^{(1)}, M^{(2)}, M^{(3)}`. -/
def Nvec (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    Fin 15 → (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  let M₁ := parityDual1 g hnd hdim o N
  let M₂ := parityDual2 g hnd hdim o N
  let M₃ := parityDual3 g hnd hdim o N
  ![N, perm1Op N, perm2Op N, perm3Op N, perm4Op N, perm5Op N,
    M₁, perm1Op M₁, perm2Op M₁,
    M₂, perm1Op M₂, perm2Op M₂,
    M₃, perm1Op M₃, perm2Op M₃]

/-- Unfolding identity for `Nvec`. -/
theorem Nvec_def (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    Nvec hnd hdim o N =
      let M₁ := parityDual1 g hnd hdim o N;
      let M₂ := parityDual2 g hnd hdim o N;
      let M₃ := parityDual3 g hnd hdim o N;
      ![N, perm1Op N, perm2Op N, perm3Op N, perm4Op N, perm5Op N,
        M₁, perm1Op M₁, perm2Op M₁, M₂, perm1Op M₂, perm2Op M₂, M₃, perm1Op M₃, perm2Op M₃] :=
  rfl

/-- The $15$-component reduced source tensor column `\mathcal{B}` built from permutations of
`hatB`, `breveB`, `barB`, and `ringB`. -/
def Bvec (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    Fin 15 → (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  let hB := hatB hnd hdim o a a₇ a₈ a₉ bmat b c B
  let brB := breveB hnd hdim o a a₇ a₈ a₉ bmat b c B
  let baB := barB hnd hdim o a a₇ a₈ a₉ bmat b c B
  let riB := ringB hnd hdim o a a₇ a₈ a₉ bmat b c B
  ![hB, perm1Op hB, perm2Op hB, perm3Op hB, perm4Op hB, perm5Op hB,
    brB, perm2Op brB, perm1Op brB,
    baB, perm2Op baB, perm1Op baB,
    riB, perm2Op riB, perm1Op riB]

/-- Unfolding identity for `Bvec`. -/
theorem Bvec_def (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    Bvec hnd hdim o a a₇ a₈ a₉ bmat b c B =
      let hB := hatB hnd hdim o a a₇ a₈ a₉ bmat b c B;
      let brB := breveB hnd hdim o a a₇ a₈ a₉ bmat b c B;
      let baB := barB hnd hdim o a a₇ a₈ a₉ bmat b c B;
      let riB := ringB hnd hdim o a a₇ a₈ a₉ bmat b c B;
      ![hB, perm1Op hB, perm2Op hB, perm3Op hB, perm4Op hB, perm5Op hB,
        brB, perm2Op brB, perm1Op brB,
        baB, perm2Op baB, perm1Op baB,
        riB, perm2Op riB, perm1Op riB] :=
  rfl

/-- `Bvec` transforms via `signDiag15` under orientation reversal and negating pseudo-scalars. -/
theorem Bvec_neg_orientation (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (i : Fin 15) :
    Bvec hnd hdim (-o) a a₇ a₈ a₉ (-bmat) (-b) (-c) B i =
      signDiag15 i i • Bvec hnd hdim o a a₇ a₈ a₉ bmat b c B i := by
  ext u v w
  fin_cases i <;>
    simp [Bvec_def, hatB_neg_orientation, breveB_neg_orientation, barB_neg_orientation,
      ringB_neg_orientation, signDiag15_apply]

end SystemVectors

section SystemProof

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
  (hdim : Module.finrank ℝ V = 4) (o : Orientation ℝ V (Fin 4))

include hg in
private lemma trace1_eq_inv (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) :
    trace1 g hnd N x =
      ∑ j : Fin 4, (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
        a a₇ a₈ a₉ bmat b c)⁻¹ 0 j *
        traceVec hnd hdim o (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) j x :=
  traceVec_eq_inv_mulVec hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma rfl 0 x

include hg in
private lemma trace2_eq_inv (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) :
    trace2 g hnd N x =
      ∑ j : Fin 4, (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
        a a₇ a₈ a₉ bmat b c)⁻¹ 1 j *
        traceVec hnd hdim o (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) j x :=
  traceVec_eq_inv_mulVec hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma rfl 1 x

include hg in
private lemma trace3_eq_inv (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) :
    trace3 g hnd N x =
      ∑ j : Fin 4, (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
        a a₇ a₈ a₉ bmat b c)⁻¹ 2 j *
        traceVec hnd hdim o (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) j x :=
  traceVec_eq_inv_mulVec hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma rfl 2 x

include hg in
private lemma axialTrace_eq_inv (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) :
    axialTrace g hnd hdim o N x =
      ∑ j : Fin 4, (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
        a a₇ a₈ a₉ bmat b c)⁻¹ 3 j *
        traceVec hnd hdim o (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) j x :=
  traceVec_eq_inv_mulVec hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma rfl 3 x

include hg in
/-- Trace-eliminated tensor equation: when `det(\Gamma) \neq 0`, the trace-free part of
`linearTensorOp` on `N` equals `hatB ... (linearTensorOp ... N)`. -/
theorem linearTensorOp_zero_traces_eq_hatB (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    linearTensorOp g hnd hdim o a 0 0 0 bmat 0 0 N =
      hatB hnd hdim o a a₇ a₈ a₉ bmat b c (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) := by
  let B := linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N
  have htr0 := trace1_eq_inv hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  have htr1 := trace2_eq_inv hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  have htr2 := trace3_eq_inv hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  have htr3 := axialTrace_eq_inv hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  have htr_lin (i : Fin 3) : traceFin3 g hnd i N =
      ∑ j : Fin 4, (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
        a a₇ a₈ a₉ bmat b c)⁻¹ i.castSucc j • traceVec hnd hdim o B j := by
    ext x
    fin_cases i
    · change trace1 g hnd N x = (∑ j : Fin 4, (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
          a a₇ a₈ a₉ bmat b c)⁻¹ 0 j • traceVec hnd hdim o B j) x
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using htr0 x
    · change trace2 g hnd N x = (∑ j : Fin 4, (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
          a a₇ a₈ a₉ bmat b c)⁻¹ 1 j • traceVec hnd hdim o B j) x
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using htr1 x
    · change trace3 g hnd N x = (∑ j : Fin 4, (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
          a a₇ a₈ a₉ bmat b c)⁻¹ 2 j • traceVec hnd hdim o B j) x
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using htr2 x
  have heps (i : Fin 3) (u v w : V) :
      g.volumeForm hdim o ![g.metricSharp hnd (traceFin3 g hnd i N), u, v, w] =
        ∑ j : Fin 4, (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
          a a₇ a₈ a₉ bmat b c)⁻¹ i.castSucc j *
          g.volumeForm hdim o ![g.metricSharp hnd (traceVec hnd hdim o B j), u, v, w] := by
    have hl : epsCovector g hnd hdim o (traceFin3 g hnd i N) =
        ∑ j : Fin 4, (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
          a a₇ a₈ a₉ bmat b c)⁻¹ i.castSucc j •
            epsCovector g hnd hdim o (traceVec hnd hdim o B j) := by
      rw [htr_lin i, map_sum]; simp_rw [map_smul]
    simpa only [epsCovector_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
      congrArg (fun T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ ↦ T u v w) hl
  ext u v w
  change linearTensorOp g hnd hdim o a 0 0 0 bmat 0 0 N u v w =
    hatB hnd hdim o a a₇ a₈ a₉ bmat b c B u v w
  rw [hatB_apply]
  have hB : B u v w = linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N u v w := rfl
  have heps_sum :
      g.volumeForm hdim o ![g.metricSharp hnd (∑ i : Fin 3, b i • traceFin3 g hnd i N), u, v, w] =
        ∑ i : Fin 3, b i *
          g.volumeForm hdim o ![g.metricSharp hnd (traceFin3 g hnd i N), u, v, w] := by
    have hl : epsCovector g hnd hdim o (∑ i : Fin 3, b i • traceFin3 g hnd i N) =
        ∑ i : Fin 3, b i • epsCovector g hnd hdim o (traceFin3 g hnd i N) := by
      simp only [map_sum, map_smul]
    simpa only [epsCovector_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
      congrArg (fun T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ ↦ T u v w) hl
  rw [hB, linearTensorOp_apply, linearTensorOp_apply, heps_sum]
  simp_rw [heps]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, castSucc_0, castSucc_1, castSucc_2,
    traceFin3_zero, traceFin3_one, traceFin3_two, vec4_0, vec4_1, vec4_2, vec4_3,
    Pi.zero_apply, zero_mul, add_zero, zero_smul, Finset.sum_const_zero, map_zero,
    volumeForm_zero0, htr0, htr1, htr2, htr3]
  ring

include hg in
private lemma epsContract₁₂_eq2 (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    epsContract₁₂ hnd hdim o (linearTensorOp g hnd hdim o a 0 0 0 bmat 0 0 N) u v w =
      let sgn : ℝ := (-1 : ℝ) ^ sigNeg g.toQuadraticMap;
      let c₁ := sgn * (2 * bmat 0 1 - bmat 0 0 - bmat 0 2);
      let c₂ := sgn * (2 * bmat 1 1 - bmat 1 0 - bmat 1 2);
      let c₃ := sgn * (2 * bmat 2 1 - bmat 2 0 - bmat 2 2);
      (c₁ * N u v w + c₃ * N w u v - c₂ * N v w u +
       c₂ * N u w v - c₃ * N w v u - c₁ * N v u w +
       (a 0 - a 5) * parityDual1 g hnd hdim o N w u v +
       (a 3 - a 2) * parityDual2 g hnd hdim o N w u v +
       (a 1 - a 4) * parityDual3 g hnd hdim o N w u v) -
        sgn * (((bmat 1 0 + bmat 1 2 + bmat 2 0 + bmat 2 2) *
                  (trace1 g hnd N u * g v w - trace1 g hnd N v * g u w)) +
               ((bmat 0 0 + bmat 0 2 - bmat 2 0 - bmat 2 2) *
                  (trace2 g hnd N u * g v w - trace2 g hnd N v * g u w)) -
               ((bmat 0 0 + bmat 0 2 + bmat 1 0 + bmat 1 2) *
                  (trace3 g hnd N u * g v w - trace3 g hnd N v * g u w))) := by
  rw [linearTensorOp_eq]
  simp only [Pi.zero_apply, zero_smul, add_zero, Finset.sum_const_zero, map_add, map_smul,
    map_sum]
  simp_rw [epsContract₁₂_perm2Op_parityDualFin3 hnd hdim o hg]
  simp only [Fin.sum_univ_three, parityDualFin3_zero, parityDualFin3_one, parityDualFin3_two,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [epsContract₁₂_parityDual1 hnd hdim o hg, epsContract₁₂_parityDual2 hnd hdim o hg,
    epsContract₁₂_parityDual3 hnd hdim o hg, epsContract₁₂_perm1Op_parityDual1 hnd hdim o hg,
    epsContract₁₂_perm1Op_parityDual2 hnd hdim o hg,
    epsContract₁₂_perm1Op_parityDual3 hnd hdim o hg]
  simp only [epsContract₁₂_perm1Op, epsContract₁₂_perm2Op, epsContract₁₂_perm3Op,
    epsContract₁₂_perm4Op, epsContract₁₂_perm5Op]
  rw [epsContract₁₂_id hnd hdim o N]
  simp only [LinearMap.neg_apply, perm1Op_apply, pow_succ]
  ring

private lemma parityDual1_perm3Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    parityDual1 g hnd hdim o (perm3Op N) = parityDual2 g hnd hdim o N := by
  rw [parityDual2_def, LinearMap.comp_apply]

private lemma parityDual2_perm3Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    parityDual2 g hnd hdim o (perm3Op N) = parityDual1 g hnd hdim o N := by
  ext w u v
  rw [parityDual2_eq_sum_dualBasis g hnd hdim o _ (Module.finBasis ℝ V),
    parityDual1_eq_sum_dualBasis g hnd hdim o N (Module.finBasis ℝ V)]
  rfl

private lemma parityDual3_perm3Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    parityDual3 g hnd hdim o (perm3Op N) = -parityDual3 g hnd hdim o N := by
  ext w u v
  simp only [LinearMap.neg_apply]
  rw [parityDual3_eq_sum_dualBasis g hnd hdim o _ (Module.finBasis ℝ V),
    parityDual3_eq_sum_dualBasis g hnd hdim o N (Module.finBasis ℝ V),
    Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [perm3Op_apply]
  rw [volumeForm_swap01 hdim o (Module.finBasis ℝ V j) (Module.finBasis ℝ V i) u v]
  ring

private lemma parityDual1_perm1Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    parityDual1 g hnd hdim o (perm1Op N) = parityDual3 g hnd hdim o N := by
  rw [parityDual3_def, LinearMap.comp_apply]

private lemma parityDual2_perm1Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    parityDual2 g hnd hdim o (perm1Op N) = -parityDual1 g hnd hdim o N := by
  ext w u v
  simp only [LinearMap.neg_apply]
  rw [parityDual2_eq_sum_dualBasis g hnd hdim o _ (Module.finBasis ℝ V),
    parityDual1_eq_sum_dualBasis g hnd hdim o N (Module.finBasis ℝ V),
    Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [perm1Op_apply]
  rw [volumeForm_swap01 hdim o (Module.finBasis ℝ V j) (Module.finBasis ℝ V i) u v]
  ring

private lemma parityDual3_perm1Op (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    parityDual3 g hnd hdim o (perm1Op N) = -parityDual2 g hnd hdim o N := by
  ext w u v
  simp only [LinearMap.neg_apply]
  rw [parityDual3_eq_sum_dualBasis g hnd hdim o _ (Module.finBasis ℝ V),
    parityDual2_eq_sum_dualBasis g hnd hdim o N (Module.finBasis ℝ V),
    Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [perm1Op_apply]
  rw [volumeForm_swap01 hdim o (Module.finBasis ℝ V j) (Module.finBasis ℝ V i) u v]
  ring

private lemma perm3Op_eq2 (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    perm3Op (linearTensorOp g hnd hdim o a 0 0 0 bmat 0 0 N) =
      linearTensorOp g hnd hdim o ![a 0, a 2, a 1, a 3, a 5, a 4] 0 0 0
        ![![-bmat 1 0, -bmat 1 2, -bmat 1 1],
          ![-bmat 0 0, -bmat 0 2, -bmat 0 1],
          ![bmat 2 0, bmat 2 2, bmat 2 1]] 0 0 (perm3Op N) := by
  ext u v w
  simp only [perm3Op_apply, linearTensorOp_apply, Pi.zero_apply, zero_mul, add_zero, zero_smul,
    Finset.sum_const_zero, map_zero, volumeForm_zero0, Fin.sum_univ_three, parityDualFin3_zero,
    parityDualFin3_one, parityDualFin3_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, parityDual1_perm3Op, parityDual2_perm3Op, parityDual3_perm3Op,
    LinearMap.neg_apply]
  rw [parityDual1_swap g hnd hdim o N u v w, parityDual1_swap g hnd hdim o N v w u,
    parityDual1_swap g hnd hdim o N w u v, parityDual2_swap g hnd hdim o N u v w,
    parityDual2_swap g hnd hdim o N v w u, parityDual2_swap g hnd hdim o N w u v,
    parityDual3_swap g hnd hdim o N u v w, parityDual3_swap g hnd hdim o N v w u,
    parityDual3_swap g hnd hdim o N w u v]
  ring

private lemma perm1Op_eq2 (a : Fin 6 → ℝ) (bmat : Fin 3 → Fin 3 → ℝ)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    perm1Op (linearTensorOp g hnd hdim o a 0 0 0 bmat 0 0 N) =
      linearTensorOp g hnd hdim o ![a 0, a 1, a 2, a 4, a 5, a 3] 0 0 0
        ![![bmat 2 2, bmat 2 0, bmat 2 1],
          ![-bmat 0 2, -bmat 0 0, -bmat 0 1],
          ![-bmat 1 2, -bmat 1 0, -bmat 1 1]] 0 0 (perm1Op N) := by
  ext u v w
  simp only [perm1Op_apply, linearTensorOp_apply, Pi.zero_apply, zero_mul, add_zero, zero_smul,
    Finset.sum_const_zero, map_zero, volumeForm_zero0, Fin.sum_univ_three, parityDualFin3_zero,
    parityDualFin3_one, parityDualFin3_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, parityDual1_perm1Op, parityDual2_perm1Op, parityDual3_perm1Op,
    LinearMap.neg_apply]
  ring

include hg in
private lemma systemRow_eq_hatB_perm (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    ∀ k : Fin 6,
      (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
          (fun j ↦ Nvec hnd hdim o N j u v w) (Fin.castAdd 9 k) =
        Bvec hnd hdim o a a₇ a₈ a₉ bmat b c
          (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) (Fin.castAdd 9 k) u v w := by
  have heq := linearTensorOp_zero_traces_eq_hatB hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  have hval (x y z : V) :
      linearTensorOp g hnd hdim o a 0 0 0 bmat 0 0 N x y z =
        hatB hnd hdim o a a₇ a₈ a₉ bmat b c
          (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) x y z :=
    congrArg (fun T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ ↦ T x y z) heq
  intro k
  fin_cases k
  · change (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 0 =
      hatB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) u v w
    have h0 := hval u v w
    simp only [linearTensorOp_apply, Pi.zero_apply, zero_mul, add_zero, zero_smul,
      Finset.sum_const_zero, map_zero, volumeForm_zero0, Fin.sum_univ_three, parityDualFin3_zero,
      parityDualFin3_one, parityDualFin3_two] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_0, Nvec_def, perm1Op_apply, perm2Op_apply, perm3Op_apply,
      perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [← h0]; ring
  · change (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 1 =
      perm1Op (hatB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N)) u v w
    have h1 := hval w u v
    simp only [linearTensorOp_apply, Pi.zero_apply, zero_mul, add_zero, zero_smul,
      Finset.sum_const_zero, map_zero, volumeForm_zero0, Fin.sum_univ_three, parityDualFin3_zero,
      parityDualFin3_one, parityDualFin3_two] at h1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_1, Nvec_def, perm1Op_apply, perm2Op_apply, perm3Op_apply,
      perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [← h1]; ring
  · change (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 2 =
      perm2Op (hatB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N)) u v w
    have h2 := hval v w u
    simp only [linearTensorOp_apply, Pi.zero_apply, zero_mul, add_zero, zero_smul,
      Finset.sum_const_zero, map_zero, volumeForm_zero0, Fin.sum_univ_three, parityDualFin3_zero,
      parityDualFin3_one, parityDualFin3_two] at h2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_2, Nvec_def, perm1Op_apply, perm2Op_apply, perm3Op_apply,
      perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [← h2]; ring
  · change (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 3 =
      perm3Op (hatB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N)) u v w
    have h3 := hval u w v
    simp only [linearTensorOp_apply, Pi.zero_apply, zero_mul, add_zero, zero_smul,
      Finset.sum_const_zero, map_zero, volumeForm_zero0, Fin.sum_univ_three, parityDualFin3_zero,
      parityDualFin3_one, parityDualFin3_two] at h3
    rw [parityDual1_swap g hnd hdim o N u w v, parityDual1_swap g hnd hdim o N v u w,
      parityDual1_swap g hnd hdim o N w v u, parityDual2_swap g hnd hdim o N u w v,
      parityDual2_swap g hnd hdim o N v u w, parityDual2_swap g hnd hdim o N w v u,
      parityDual3_swap g hnd hdim o N u w v, parityDual3_swap g hnd hdim o N v u w,
      parityDual3_swap g hnd hdim o N w v u] at h3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_3, Nvec_def, perm3Op_apply, perm1Op_apply, perm2Op_apply,
      perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [← h3]
    ring
  · change (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 4 =
      perm4Op (hatB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N)) u v w
    have h4 := hval w v u
    simp only [linearTensorOp_apply, Pi.zero_apply, zero_mul, add_zero, zero_smul,
      Finset.sum_const_zero, map_zero, volumeForm_zero0, Fin.sum_univ_three, parityDualFin3_zero,
      parityDualFin3_one, parityDualFin3_two] at h4
    rw [parityDual1_swap g hnd hdim o N u w v, parityDual1_swap g hnd hdim o N v u w,
      parityDual1_swap g hnd hdim o N w v u, parityDual2_swap g hnd hdim o N u w v,
      parityDual2_swap g hnd hdim o N v u w, parityDual2_swap g hnd hdim o N w v u,
      parityDual3_swap g hnd hdim o N u w v, parityDual3_swap g hnd hdim o N v u w,
      parityDual3_swap g hnd hdim o N w v u] at h4
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_4, Nvec_def, perm4Op_apply, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm5Op_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [← h4]
    ring
  · change (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 5 =
      perm5Op (hatB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N)) u v w
    have h5 := hval v u w
    simp only [linearTensorOp_apply, Pi.zero_apply, zero_mul, add_zero, zero_smul,
      Finset.sum_const_zero, map_zero, volumeForm_zero0, Fin.sum_univ_three, parityDualFin3_zero,
      parityDualFin3_one, parityDualFin3_two] at h5
    rw [parityDual1_swap g hnd hdim o N u w v, parityDual1_swap g hnd hdim o N v u w,
      parityDual1_swap g hnd hdim o N w v u, parityDual2_swap g hnd hdim o N u w v,
      parityDual2_swap g hnd hdim o N v u w, parityDual2_swap g hnd hdim o N w v u,
      parityDual3_swap g hnd hdim o N u w v, parityDual3_swap g hnd hdim o N v u w,
      parityDual3_swap g hnd hdim o N w v u] at h5
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_5, Nvec_def, perm5Op_apply, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm4Op_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [← h5]
    ring

include hg in
private lemma systemRow_6_eq (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 6 =
      breveB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) u v w := by
  have heq := congrArg (epsContract₁₂ hnd hdim o)
    (linearTensorOp_zero_traces_eq_hatB hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N)
  have hpt := congrArg (fun T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ ↦ T u v w) heq
  rw [epsContract₁₂_eq2 hg hnd hdim o] at hpt
  have htr0 := trace1_eq_inv hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  have htr1 := trace2_eq_inv hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  have htr2 := trace3_eq_inv hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  rw [breveB_apply, ← hpt]
  simp only [htr0 u, htr0 v, htr1 u, htr1 v, htr2 u, htr2 v, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, systemMatrix_apply,
    systemRow_6, Nvec_def, perm1Op_apply, perm2Op_apply, perm3Op_apply, perm4Op_apply,
    perm5Op_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  generalize linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N = B₀
  generalize (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c)⁻¹ = Γi
  generalize (-1 : ℝ) ^ sigNeg g.toQuadraticMap = sgn₀
  ring

include hg in
private lemma systemRow_9_eq (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 9 =
      barB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) u v w := by
  have heq := congrArg (fun T ↦ epsContract₁₂ hnd hdim o (perm3Op T))
    (linearTensorOp_zero_traces_eq_hatB hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N)
  have hpt := congrArg (fun T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ ↦ T u w v) heq
  rw [perm3Op_eq2, epsContract₁₂_eq2 hg hnd hdim o] at hpt
  have htr0 := trace1_eq_inv hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  have htr1 := trace2_eq_inv hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  have htr2 := trace3_eq_inv hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  rw [barB_apply, ← hpt]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, perm3Op_apply,
    trace1_perm3Op, trace2_perm3Op, trace3_perm3Op hnd hg, parityDual1_perm3Op,
    parityDual2_perm3Op, parityDual3_perm3Op, LinearMap.neg_apply, hg.eq w v,
    Fin.sum_univ_succ, Fin.sum_univ_zero, htr0 u, htr0 w, htr1 u, htr1 w, htr2 u, htr2 w]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, systemMatrix_apply,
    systemRow_9, Nvec_def, perm1Op_apply, perm2Op_apply, perm3Op_apply, perm4Op_apply,
    perm5Op_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [parityDual1_swap g hnd hdim o N v u w, parityDual2_swap g hnd hdim o N v u w,
    parityDual3_swap g hnd hdim o N v u w]
  generalize linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N = B₀
  generalize (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c)⁻¹ = Γi
  generalize (-1 : ℝ) ^ sigNeg g.toQuadraticMap = sgn₀
  ring

include hg in
private lemma systemRow_12_eq (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 12 =
      ringB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) u v w := by
  have heq := congrArg (fun T ↦ epsContract₁₂ hnd hdim o (perm1Op T))
    (linearTensorOp_zero_traces_eq_hatB hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N)
  have hpt := congrArg (fun T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ ↦ T v w u) heq
  rw [perm1Op_eq2, epsContract₁₂_eq2 hg hnd hdim o] at hpt
  have htr0 := trace1_eq_inv hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  have htr1 := trace2_eq_inv hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  have htr2 := trace3_eq_inv hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N
  rw [ringB_apply, ← hpt]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, perm1Op_apply,
    trace1_perm1Op, trace2_perm1Op hnd hg, trace3_perm1Op hnd hg, parityDual1_perm1Op,
    parityDual2_perm1Op, parityDual3_perm1Op, LinearMap.neg_apply, hg.eq w u, hg.eq v u,
    Fin.sum_univ_succ, Fin.sum_univ_zero, htr0 v, htr0 w, htr1 v, htr1 w, htr2 v, htr2 w]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, systemMatrix_apply,
    systemRow_12, Nvec_def, perm1Op_apply, perm2Op_apply, perm3Op_apply, perm4Op_apply,
    perm5Op_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  generalize linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N = B₀
  generalize (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a a₇ a₈ a₉ bmat b c)⁻¹ = Γi
  generalize (-1 : ℝ) ^ sigNeg g.toQuadraticMap = sgn₀
  ring

include hg in
/-- Main $15 \times 15$ linear system identity `A \mathcal{N} = \mathcal{B}` when
`det(\Gamma) \neq 0`. -/
theorem systemMatrix_mulVec_Nvec (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) =
      fun i ↦ Bvec hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N) i u v w := by
  ext i
  fin_cases i
  · exact systemRow_eq_hatB_perm hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N u v w 0
  · exact systemRow_eq_hatB_perm hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N u v w 1
  · exact systemRow_eq_hatB_perm hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N u v w 2
  · exact systemRow_eq_hatB_perm hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N u v w 3
  · exact systemRow_eq_hatB_perm hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N u v w 4
  · exact systemRow_eq_hatB_perm hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N u v w 5
  · exact systemRow_6_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N u v w
  · have h := systemRow_6_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N v w u
    change (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 7 =
      perm2Op (breveB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N)) u v w
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_6, Nvec_def, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at h
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_7, Nvec_def, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    rw [← h]; ring
  · have h := systemRow_6_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N w u v
    change (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 8 =
      perm1Op (breveB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N)) u v w
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_6, Nvec_def, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at h
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_8, Nvec_def, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    rw [← h]; ring
  · exact systemRow_9_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N u v w
  · have h := systemRow_9_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N v w u
    change (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 10 =
      perm2Op (barB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N)) u v w
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_9, Nvec_def, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at h
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_10, Nvec_def, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    rw [← h]; ring
  · have h := systemRow_9_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N w u v
    change (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 11 =
      perm1Op (barB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N)) u v w
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_9, Nvec_def, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at h
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_11, Nvec_def, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    rw [← h]; ring
  · exact systemRow_12_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N u v w
  · have h := systemRow_12_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N v w u
    change (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 13 =
      perm2Op (ringB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N)) u v w
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_12, Nvec_def, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at h
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_13, Nvec_def, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    rw [← h]; ring
  · have h := systemRow_12_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N w u v
    change (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).mulVec
        (fun j ↦ Nvec hnd hdim o N j u v w) 14 =
      perm1Op (ringB hnd hdim o a a₇ a₈ a₉ bmat b c
        (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N)) u v w
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_12, Nvec_def, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at h
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      systemMatrix_apply, systemRow_14, Nvec_def, perm1Op_apply, perm2Op_apply,
      perm3Op_apply, perm4Op_apply, perm5Op_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    rw [← h]; ring

end SystemProof

section MainTheorem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
  (hdim : Module.finrank ℝ V = 4) (o : Orientation ℝ V (Fin 4))

/-- Exact closed-form solution operator mapping the source tensor `B` to
`∑ j : Fin 15, (A⁻¹ 0 j) • Bvec ... B j`. -/
def solutionN (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  let Ainv := (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat)⁻¹
  let hB := hatB hnd hdim o a a₇ a₈ a₉ bmat b c
  let brB := breveB hnd hdim o a a₇ a₈ a₉ bmat b c
  let baB := barB hnd hdim o a a₇ a₈ a₉ bmat b c
  let riB := ringB hnd hdim o a a₇ a₈ a₉ bmat b c
  let bv : Fin 15 → ((V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)) :=
    ![hB, perm1Op.comp hB, perm2Op.comp hB, perm3Op.comp hB, perm4Op.comp hB, perm5Op.comp hB,
      brB, perm2Op.comp brB, perm1Op.comp brB,
      baB, perm2Op.comp baB, perm1Op.comp baB,
      riB, perm2Op.comp riB, perm1Op.comp riB]
  ∑ j : Fin 15, Ainv 0 j • bv j

/-- Pointwise evaluation formula expanding `solutionN` along the first row of `A⁻¹`. -/
@[simp, grind =]
theorem solutionN_apply (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w : V) :
    solutionN hnd hdim o a a₇ a₈ a₉ bmat b c B u v w =
      let Ainv := (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat)⁻¹;
      ∑ j : Fin 15, Ainv 0 j * Bvec hnd hdim o a a₇ a₈ a₉ bmat b c B j u v w := by
  have hbv (j : Fin 15) :
      ![hatB hnd hdim o a a₇ a₈ a₉ bmat b c,
        perm1Op.comp (hatB hnd hdim o a a₇ a₈ a₉ bmat b c),
        perm2Op.comp (hatB hnd hdim o a a₇ a₈ a₉ bmat b c),
        perm3Op.comp (hatB hnd hdim o a a₇ a₈ a₉ bmat b c),
        perm4Op.comp (hatB hnd hdim o a a₇ a₈ a₉ bmat b c),
        perm5Op.comp (hatB hnd hdim o a a₇ a₈ a₉ bmat b c),
        breveB hnd hdim o a a₇ a₈ a₉ bmat b c,
        perm2Op.comp (breveB hnd hdim o a a₇ a₈ a₉ bmat b c),
        perm1Op.comp (breveB hnd hdim o a a₇ a₈ a₉ bmat b c),
        barB hnd hdim o a a₇ a₈ a₉ bmat b c,
        perm2Op.comp (barB hnd hdim o a a₇ a₈ a₉ bmat b c),
        perm1Op.comp (barB hnd hdim o a a₇ a₈ a₉ bmat b c),
        ringB hnd hdim o a a₇ a₈ a₉ bmat b c,
        perm2Op.comp (ringB hnd hdim o a a₇ a₈ a₉ bmat b c),
        perm1Op.comp (ringB hnd hdim o a a₇ a₈ a₉ bmat b c)] j B =
        Bvec hnd hdim o a a₇ a₈ a₉ bmat b c B j := by
    fin_cases j <;> rfl
  simp only [solutionN, LinearMap.sum_apply, LinearMap.smul_apply, hbv, smul_eq_mul]

/-- `solutionN` is invariant under reversing orientation `o ↦ -o` and negating pseudo-scalars
`(bmat, b, c) ↦ (-bmat, -b, -c)`. -/
theorem solutionN_neg_orientation (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ) :
    solutionN hnd hdim (-o) a a₇ a₈ a₉ (-bmat) (-b) (-c) =
      solutionN hnd hdim o a a₇ a₈ a₉ bmat b c := by
  ext B u v w
  simp only [solutionN_apply, inv_systemMatrix_neg_pseudoScalars, Bvec_neg_orientation]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmat :
      (signDiag15 * (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat)⁻¹ * signDiag15) 0 j =
        (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat)⁻¹ 0 j * signDiag15 j j := by
    rw [signDiag15_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp
  have hsq : signDiag15 j j * signDiag15 j j = 1 := by
    by_cases hj : (j : ℕ) < 6 <;> simp [signDiag15_apply, hj]
  rw [hmat]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  linear_combination
    (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat)⁻¹ 0 j *
      Bvec hnd hdim o a a₇ a₈ a₉ bmat b c B j u v w * hsq

include hg in
/-- Inversion identity: if `det(\Gamma) \neq 0`, `det(A) \neq 0`, and
`linearTensorOp ... N = B`, then `N = solutionN ... B`. -/
theorem eq_solutionN_of_linearTensorOp_eq (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (hA : (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).det ≠ 0)
    {N B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (heq : linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N = B) :
    N = solutionN hnd hdim o a a₇ a₈ a₉ bmat b c B := by
  let A := systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat
  ext u v w
  have hmul : A.mulVec (fun j ↦ Nvec hnd hdim o N j u v w) =
      fun i ↦ Bvec hnd hdim o a a₇ a₈ a₉ bmat b c B i u v w := by
    rw [← heq]
    exact systemMatrix_mulVec_Nvec hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma N u v w
  have hinv := congrArg (fun x ↦ A⁻¹.mulVec x 0) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA),
    Matrix.one_mulVec] at hinv
  change N u v w = ∑ j : Fin 15, A⁻¹ 0 j * Bvec hnd hdim o a a₇ a₈ a₉ bmat b c B j u v w at hinv
  rw [solutionN_apply]
  exact hinv

include hg in
/-- Injectivity of `linearTensorOp` under `det(\Gamma) \neq 0` and `det(A) \neq 0`. -/
theorem linearTensorOp_injective (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (hA : (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).det ≠ 0) :
    Function.Injective (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c) := by
  intro N₁ N₂ h
  have h1 := eq_solutionN_of_linearTensorOp_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma hA h
  have h2 := eq_solutionN_of_linearTensorOp_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma hA
    (N := N₂) rfl
  exact h1.trans h2.symm

include hg in
/-- Bijectivity of `linearTensorOp` on the finite-dimensional space of rank-$3$ covariant tensors
under `det(\Gamma) \neq 0` and `det(A) \neq 0`. -/
theorem linearTensorOp_bijective (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (hA : (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).det ≠ 0) :
    Function.Bijective (linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c) :=
  have hinj := linearTensorOp_injective hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma hA
  ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

include hg in
/-- Forward verification: `solutionN` is a right inverse to `linearTensorOp` when
`det(\Gamma) \neq 0` and `det(A) \neq 0`. -/
theorem linearTensorOp_solutionN (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (hA : (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).det ≠ 0)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c
        (solutionN hnd hdim o a a₇ a₈ a₉ bmat b c B) = B := by
  obtain ⟨N₀, hN₀⟩ :=
    (linearTensorOp_bijective hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma hA).2 B
  have hsol := eq_solutionN_of_linearTensorOp_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma hA hN₀
  rw [← hsol, hN₀]

include hg in
/-- Main theorem (equivalence form): under `det(\Gamma) \neq 0` and `det(A) \neq 0`, a rank-$3$
tensor `N` solves `linearTensorOp ... N = B` if and only if `N = solutionN ... B`. -/
theorem linearTensorOp_eq_iff_eq_solutionN (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (hA : (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).det ≠ 0)
    (N B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N = B ↔
      N = solutionN hnd hdim o a a₇ a₈ a₉ bmat b c B :=
  ⟨eq_solutionN_of_linearTensorOp_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma hA,
   fun h ↦ h ▸ linearTensorOp_solutionN hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma hA B⟩

include hg in
/-- Main theorem (existence and uniqueness): under `det(\Gamma) \neq 0` and `det(A) \neq 0`, for
every source tensor `B` there exists a unique tensor `N` solving `linearTensorOp ... N = B`, given
explicitly by `solutionN ... B`. -/
theorem existsUnique_linearTensorOp_eq (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (hA : (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).det ≠ 0)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∃! N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N = B :=
  ⟨solutionN hnd hdim o a a₇ a₈ a₉ bmat b c B,
   linearTensorOp_solutionN hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma hA B,
   fun _ hN ↦ eq_solutionN_of_linearTensorOp_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma hA hN⟩

include hg in
/-- Homogeneous vanishing corollary: if `det(\Gamma) \neq 0`, `det(A) \neq 0`, and
`linearTensorOp ... N = 0`, then `N = 0`. -/
theorem eq_zero_of_linearTensorOp_eq_zero (a : Fin 6 → ℝ) (a₇ a₈ a₉ : Fin 3 → ℝ)
    (bmat : Fin 3 → Fin 3 → ℝ) (b c : Fin 3 → ℝ)
    (hGamma : (traceMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap)
      a a₇ a₈ a₉ bmat b c).det ≠ 0)
    (hA : (systemMatrix ((-1 : ℝ) ^ sigNeg g.toQuadraticMap) a bmat).det ≠ 0)
    {N : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (heq : linearTensorOp g hnd hdim o a a₇ a₈ a₉ bmat b c N = 0) :
    N = 0 := by
  have hsol := eq_solutionN_of_linearTensorOp_eq hg hnd hdim o a a₇ a₈ a₉ bmat b c hGamma hA heq
  rw [map_zero] at hsol
  exact hsol

end MainTheorem

section ManifoldLift

open scoped ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
  (o : TauCeti.Manifold.Orientation I M (Fin 4))

private lemma existsUnique_pi {α : Type*} {β : α → Type*} {P : ∀ x, β x → Prop}
    (h : ∀ x, ∃! y, P x y) : ∃! f : ∀ x, β x, ∀ x, P x (f x) :=
  ⟨fun x ↦ (h x).choose, fun x ↦ (h x).choose_spec.1,
   fun _ hf ↦ funext fun x ↦ (h x).choose_spec.2 _ (hf x)⟩

/-- Pointwise manifold lift of the main theorem: on any $4$-dimensional oriented smooth
pseudo-Riemannian manifold `(M, g, o)`, if the scalar/pseudo-scalar coefficient fields satisfy
`det(\Gamma(x)) \neq 0` and `det(A(x)) \neq 0` at every `x : M`, then for every rank-$3$ covariant
tensor field `B` on `M` there exists a unique rank-$3$ covariant tensor field `N` solving the
$30$-parameter linear tensor equation fiberwise on every tangent space `TangentSpace I x`. -/
theorem existsUnique_linearTensorOp_eq_manifold
    (a : M → Fin 6 → ℝ) (a₇ a₈ a₉ : M → Fin 3 → ℝ)
    (bmat : M → Fin 3 → Fin 3 → ℝ) (b c : M → Fin 3 → ℝ)
    (hGamma : ∀ x : M, (traceMatrix ((-1 : ℝ) ^ sigNeg (g x).toBilinForm.toQuadraticMap)
      (a x) (a₇ x) (a₈ x) (a₉ x) (bmat x) (b x) (c x)).det ≠ 0)
    (hA : ∀ x : M, (systemMatrix ((-1 : ℝ) ^ sigNeg (g x).toBilinForm.toQuadraticMap)
      (a x) (bmat x)).det ≠ 0)
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    ∃! N : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ,
      ∀ x : M,
        linearTensorOp (g x).toBilinForm (g.nondegenerate x)
          ((o.finrank_tangentSpace_eq x).trans (Fintype.card_fin 4)) (o.orientationAt x)
          (a x) (a₇ x) (a₈ x) (a₉ x) (bmat x) (b x) (c x) (N x) = B x :=
  existsUnique_pi fun x ↦
    @existsUnique_linearTensorOp_eq (TangentSpace I x) _ _ _ (g x).toBilinForm
      (g.symm x) (g.nondegenerate x)
      ((o.finrank_tangentSpace_eq x).trans (Fintype.card_fin 4)) (o.orientationAt x)
      (a x) (a₇ x) (a₈ x) (a₉ x) (bmat x) (b x) (c x) (hGamma x) (hA x) (B x)

/-- Pointwise manifold lift of the homogeneous vanishing corollary: on any $4$-dimensional oriented
smooth pseudo-Riemannian manifold `(M, g, o)`, if `det(\Gamma(x)) \neq 0` and `det(A(x)) \neq 0`
at every `x : M`, then the zero tensor field is the unique solution to the homogeneous equation. -/
theorem eq_zero_of_linearTensorOp_eq_zero_manifold
    (a : M → Fin 6 → ℝ) (a₇ a₈ a₉ : M → Fin 3 → ℝ)
    (bmat : M → Fin 3 → Fin 3 → ℝ) (b c : M → Fin 3 → ℝ)
    (hGamma : ∀ x : M, (traceMatrix ((-1 : ℝ) ^ sigNeg (g x).toBilinForm.toQuadraticMap)
      (a x) (a₇ x) (a₈ x) (a₉ x) (bmat x) (b x) (c x)).det ≠ 0)
    (hA : ∀ x : M, (systemMatrix ((-1 : ℝ) ^ sigNeg (g x).toBilinForm.toQuadraticMap)
      (a x) (bmat x)).det ≠ 0)
    {N : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ}
    (heq : ∀ x : M,
      linearTensorOp (g x).toBilinForm (g.nondegenerate x)
        ((o.finrank_tangentSpace_eq x).trans (Fintype.card_fin 4)) (o.orientationAt x)
        (a x) (a₇ x) (a₈ x) (a₉ x) (bmat x) (b x) (c x) (N x) = 0) :
    ∀ x : M, N x = 0 :=
  fun x ↦ @eq_zero_of_linearTensorOp_eq_zero (TangentSpace I x) _ _ _ (g x).toBilinForm
    (g.symm x) (g.nondegenerate x)
    ((o.finrank_tangentSpace_eq x).trans (Fintype.card_fin 4)) (o.orientationAt x)
    (a x) (a₇ x) (a₈ x) (a₉ x) (bmat x) (b x) (c x) (hGamma x) (hA x) (N x) (heq x)

end ManifoldLift

end

end Papers.arxiv_2112_07975
