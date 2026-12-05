module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Balisacan, Monique Chyba, Corey
   Shanbrom, George Wilkens, "Geometric methods for efficient planar swimming of copepod
   nauplii", arXiv:2104.09610 (v1), https://arxiv.org/abs/2104.09610, DOI:
   https://doi.org/10.3390/mi12060706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09610.LieBrackets
public import Papers.arxiv_2104_09610.OneLegAndTriangle
public import Papers.arxiv_2104_09610.MaximumPrinciple

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abnormal Hamiltonian, Non-Axis Motions, and Off-Singular Hamiltonian Reduction

This module formalizes the abnormal Pontryagin Hamiltonian `H_a`, the abnormal orthogonality
equations (`eq: abnormal1`–`eq: abnormal4`), Proposition 3.7, Corollary 3.8, and Proposition 3.9
from Section 3.2 of `arXiv:2104.09610v1`.

## Main declarations
- `Papers.arxiv_2104_09610.abnormalHamiltonian`: abnormal Pontryagin Hamiltonian
  `H_a(q, p, u) = H(q, u, p, 0) = u₁ ⟪p, F₁(q)⟫ + u₂ ⟪p, F₂(q)⟫`.
- `Papers.arxiv_2104_09610.SatisfiesAbnormalEquations`,
  `Papers.arxiv_2104_09610.IsAbnormalExtremalOn`,
  `Papers.arxiv_2104_09610.abnormalEquations_of_diff`: abnormal extremal equations
  (`eq: abnormal1`–`eq: abnormal4`) and their derivation by differentiating `⟪p, F_i(q)⟫ = 0`.
- `Papers.arxiv_2104_09610.neither_control_zero_along_abnormal`,
  `Papers.arxiv_2104_09610.triangleStroke_not_abnormal`,
  `Papers.arxiv_2104_09610.boxBoundary_not_abnormal`: nonvanishing of controls along
  non-stationary abnormal extremals (Proposition 3.7) and non-abnormality of the triangular
  stroke and constraint-box boundary edges (Corollary 3.8).
- `Papers.arxiv_2104_09610.reducedAbnormalHamiltonian`,
  `Papers.arxiv_2104_09610.off_singular_exists_nonzero_F4_or_F5`,
  `Papers.arxiv_2104_09610.off_singular_abnormal_reduced_hamiltonian`: reduced control-free
  abnormal Hamiltonian `H̃_a` off the singular locus `S` (Proposition 3.9).

## Source correspondence
- `copepod_draft_v.arxiv.afterreviews.tex`: Section 3.2 (`\label{subsec: abnormal}`,
  lines 538–553 and 616–661).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2104_09610

open Filter MeasureTheory Real Set
open scoped Topology

public section

/-! ### Abnormal Hamiltonian and Abnormal Extremal Equations (`eq: abnormal1`–`eq: abnormal4`) -/

/-- Abnormal Pontryagin Hamiltonian `H_a(q, p, u) = H(q, u, p, 0)` obtained by setting `p₀ = 0`
in `copepodHamiltonian` (Section 3.2). -/
@[expose] noncomputable def abnormalHamiltonian (q p : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ) : ℝ :=
  copepodHamiltonian q u p 0

/-- Definitional unfolding of `abnormalHamiltonian`. -/
theorem abnormalHamiltonian_def (q p : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ) :
    abnormalHamiltonian q p u = copepodHamiltonian q u p 0 :=
  rfl

/-- Expanded evaluation `H_a(q, p, u) = u₁ ⟪p, F₁(q)⟫ + u₂ ⟪p, F₂(q)⟫`. -/
@[simp]
theorem abnormalHamiltonian_apply (q p : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ) :
    abnormalHamiltonian q p u = u.1 * inner ℝ p (copepodF1 q) + u.2 * inner ℝ p (copepodF2 q) := by
  simp only [abnormalHamiltonian, copepodHamiltonian_apply, zero_mul, add_zero]

/-- Algebraic abnormal orthogonality equations (`eq: abnormal1`–`eq: abnormal4`):
`⟪p, F₁(q)⟫ = 0`, `⟪p, F₂(q)⟫ = 0`, `⟪p, F₃(q)⟫ = 0`, and
`u₁ ⟪p, F₄(q)⟫ + u₂ ⟪p, F₅(q)⟫ = 0`. -/
@[expose] def SatisfiesAbnormalEquations (q p : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ) : Prop :=
  inner ℝ p (copepodF1 q) = 0 ∧
    inner ℝ p (copepodF2 q) = 0 ∧
    inner ℝ p (copepodF3 q) = 0 ∧
    u.1 * inner ℝ p (copepodF4 q) + u.2 * inner ℝ p (copepodF5 q) = 0

/-- Definitional unfolding of `SatisfiesAbnormalEquations`. -/
theorem satisfiesAbnormalEquations_def (q p : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ) :
    SatisfiesAbnormalEquations q p u =
      (inner ℝ p (copepodF1 q) = 0 ∧
        inner ℝ p (copepodF2 q) = 0 ∧
        inner ℝ p (copepodF3 q) = 0 ∧
        u.1 * inner ℝ p (copepodF4 q) + u.2 * inner ℝ p (copepodF5 q) = 0) :=
  rfl

/-- Characterization of `SatisfiesAbnormalEquations`. -/
@[simp]
theorem satisfiesAbnormalEquations_iff (q p : EuclideanSpace ℝ (Fin 5)) (u : ℝ × ℝ) :
    SatisfiesAbnormalEquations q p u ↔
      inner ℝ p (copepodF1 q) = 0 ∧
        inner ℝ p (copepodF2 q) = 0 ∧
        inner ℝ p (copepodF3 q) = 0 ∧
        u.1 * inner ℝ p (copepodF4 q) + u.2 * inner ℝ p (copepodF5 q) = 0 :=
  Iff.rfl

/-- Predicate stating that `(q, p, u)` is an abnormal extremal on `s ⊆ ℝ`: at every `t ∈ s`,
`p(t) ≠ 0`, `(q, p)` solves Hamilton's equations for `H_a`, and `SatisfiesAbnormalEquations`
holds (`Section 3.2`). -/
@[expose] def IsAbnormalExtremalOn (q p : ℝ → EuclideanSpace ℝ (Fin 5)) (u : ℝ → ℝ × ℝ)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    p t ≠ 0 ∧
      HasDerivAt q ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)) t ∧
      (∀ i : Fin 5,
        HasDerivAt (fun τ ↦ p τ i)
          (-((u t).1 * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
              (u t).2 * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)))) t) ∧
      SatisfiesAbnormalEquations (q t) (p t) (u t)

/-- Definitional unfolding of `IsAbnormalExtremalOn`. -/
theorem isAbnormalExtremalOn_def (q p : ℝ → EuclideanSpace ℝ (Fin 5)) (u : ℝ → ℝ × ℝ)
    (s : Set ℝ) :
    IsAbnormalExtremalOn q p u s =
      (∀ t ∈ s,
        p t ≠ 0 ∧
          HasDerivAt q ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)) t ∧
          (∀ i : Fin 5,
            HasDerivAt (fun τ ↦ p τ i)
              (-((u t).1 * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
                  (u t).2 *
                    inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)))) t) ∧
          SatisfiesAbnormalEquations (q t) (p t) (u t)) :=
  rfl

private lemma inner_euclidean5_eq_sum (x y : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ x y = ∑ i : Fin 5, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma sum_coord_smul_single (v : EuclideanSpace ℝ (Fin 5)) :
    (∑ i : Fin 5, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_five, EuclideanSpace.single]

private lemma inner_single_one_left (i : Fin 5) (v : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) v = v i := by
  rw [inner_euclidean5_eq_sum, Fin.sum_univ_five]
  fin_cases i <;> simp [EuclideanSpace.single]

private lemma hasDerivAt_coord5 {q : ℝ → EuclideanSpace ℝ (Fin 5)}
    {v : EuclideanSpace ℝ (Fin 5)} {t : ℝ} (hq : HasDerivAt q v t) (i : Fin 5) :
    HasDerivAt (fun τ ↦ q τ i) (v i) t := by
  have h := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t hq
  simpa only [Function.comp_def, innerSL_apply_apply, inner_single_one_left] using h

private lemma hasDerivAt_inner_costate_vf
    {q p : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → ℝ × ℝ} {t : ℝ}
    (hq : HasDerivAt q ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)) t)
    (hp : ∀ i : Fin 5,
      HasDerivAt (fun τ ↦ p τ i)
        (-((u t).1 * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
            (u t).2 * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)))) t)
    {V : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)}
    (hV : DifferentiableAt ℝ V (q t)) :
    HasDerivAt (fun τ ↦ inner ℝ (p τ) (V (q τ)))
      ((u t).1 * inner ℝ (p t) (VectorField.lieBracket ℝ copepodF1 V (q t)) +
        (u t).2 * inner ℝ (p t) (VectorField.lieBracket ℝ copepodF2 V (q t))) t := by
  have heq : (fun τ ↦ inner ℝ (p τ) (V (q τ))) = fun τ ↦ ∑ i : Fin 5, p τ i * V (q τ) i := by
    ext τ; exact inner_euclidean5_eq_sum (p τ) (V (q τ))
  rw [heq]
  have hVq : HasDerivAt (fun τ ↦ V (q τ))
      (fderiv ℝ V (q t) ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t))) t :=
    hV.hasFDerivAt.comp_hasDerivAt t hq
  have hterm : ∀ i : Fin 5,
      HasDerivAt (fun τ ↦ p τ i * V (q τ) i)
        ((-((u t).1 * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
              (u t).2 * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)))) *
            V (q t) i +
          p t i *
            (fderiv ℝ V (q t) ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)) i)) t :=
    fun i ↦ (hp i).mul (hasDerivAt_coord5 hVq i)
  rw [← Finset.sum_fn]
  convert HasDerivAt.sum fun i _ ↦ hterm i using 1
  have hsum1 :
      (∑ i : Fin 5,
        V (q t) i * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1))) =
      inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (V (q t))) := by
    have h1 :
        (∑ i : Fin 5,
          V (q t) i * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1))) =
        ∑ i : Fin 5,
          inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (V (q t) i • EuclideanSpace.single i 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, inner_smul_right, mul_comm]
    rw [h1, ← inner_sum, ← map_sum, sum_coord_smul_single]
  have hsum2 :
      (∑ i : Fin 5,
        V (q t) i * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1))) =
      inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (V (q t))) := by
    have h1 :
        (∑ i : Fin 5,
          V (q t) i * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1))) =
        ∑ i : Fin 5,
          inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (V (q t) i • EuclideanSpace.single i 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, inner_smul_right, mul_comm]
    rw [h1, ← inner_sum, ← map_sum, sum_coord_smul_single]
  have hsumV :
      (∑ i : Fin 5,
        p t i * (fderiv ℝ V (q t) ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)) i)) =
      (u t).1 * inner ℝ (p t) (fderiv ℝ V (q t) (copepodF1 (q t))) +
        (u t).2 * inner ℝ (p t) (fderiv ℝ V (q t) (copepodF2 (q t))) := by
    rw [← inner_euclidean5_eq_sum, map_add, map_smul, map_smul, inner_add_right,
      inner_smul_right, inner_smul_right]
  rw [VectorField.lieBracket_eq, VectorField.lieBracket_eq, inner_sub_right, inner_sub_right]
  symm
  calc
    (∑ i : Fin 5,
      ((-((u t).1 * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
            (u t).2 * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)))) *
          V (q t) i +
        p t i *
          (fderiv ℝ V (q t) ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)) i))) =
      -((u t).1 *
          (∑ i : Fin 5,
            V (q t) i * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1))) +
        (u t).2 *
          (∑ i : Fin 5,
            V (q t) i * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)))) +
      (∑ i : Fin 5,
        p t i * (fderiv ℝ V (q t) ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)) i)) := by
      rw [Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ rfl
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    _ = _ := by rw [hsum1, hsum2, hsumV]; ring

private lemma differentiableAt_bisectorVF {wx wy ω : ℝ → ℝ} (a b : ℝ)
    (q : EuclideanSpace ℝ (Fin 5))
    (hwx : DifferentiableAt ℝ wx (q 3 - q 4))
    (hwy : DifferentiableAt ℝ wy (q 3 - q 4))
    (hω : DifferentiableAt ℝ ω (q 3 - q 4)) :
    DifferentiableAt ℝ (bisectorVF wx wy ω a b) q := by
  let E := EuclideanSpace ℝ (Fin 5)
  have hc : ∀ i : Fin 5, DifferentiableAt ℝ (fun x : E ↦ x i) q := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hψ : DifferentiableAt ℝ (fun x : E ↦ x 3 - x 4) q := (hc 3).fun_sub (hc 4)
  have h34 : DifferentiableAt ℝ (fun x : E ↦ x 3 + x 4) q := (hc 3).fun_add (hc 4)
  have hχ0 : DifferentiableAt ℝ (fun x : E ↦ (x 3 + x 4) / 2) q := by
    simpa only [div_eq_mul_inv] using h34.fun_mul (differentiableAt_const (2 : ℝ)⁻¹)
  have hχ : DifferentiableAt ℝ (fun x : E ↦ (x 3 + x 4) / 2 + x 2) q := hχ0.fun_add (hc 2)
  have hcos : DifferentiableAt ℝ (fun x : E ↦ Real.cos ((x 3 + x 4) / 2 + x 2)) q :=
    Real.differentiable_cos.differentiableAt.comp q hχ
  have hsin : DifferentiableAt ℝ (fun x : E ↦ Real.sin ((x 3 + x 4) / 2 + x 2)) q :=
    Real.differentiable_sin.differentiableAt.comp q hχ
  have hwx' : DifferentiableAt ℝ (fun x : E ↦ wx (x 3 - x 4)) q := hwx.comp q hψ
  have hwy' : DifferentiableAt ℝ (fun x : E ↦ wy (x 3 - x 4)) q := hwy.comp q hψ
  have hω' : DifferentiableAt ℝ (fun x : E ↦ ω (x 3 - x 4)) q := hω.comp q hψ
  have hpi : DifferentiableAt ℝ (fun x : E ↦ (bisectorVF wx wy ω a b x).ofLp) q := by
    rw [differentiableAt_pi]
    intro i; fin_cases i
    · exact (hcos.fun_mul hwx').fun_sub (hsin.fun_mul hwy')
    · exact (hsin.fun_mul hwx').fun_add (hcos.fun_mul hwy')
    · exact hω'
    · exact differentiableAt_const a
    · exact differentiableAt_const b
  exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.differentiableAt.comp q hpi

private lemma differentiableAt_halfTrig_poly (q : EuclideanSpace ℝ (Fin 5)) :
    DifferentiableAt ℝ (fun ψ ↦ Real.sin (ψ / 2)) (q 3 - q 4) ∧
      DifferentiableAt ℝ (fun ψ ↦ Real.cos (ψ / 2)) (q 3 - q 4) ∧
      DifferentiableAt ℝ (fun ψ ↦ 2 - Real.cos (ψ / 2) ^ 2) (q 3 - q 4) ∧
      2 - Real.cos ((q 3 - q 4) / 2) ^ 2 ≠ 0 := by
  have hhalf : DifferentiableAt ℝ (fun ψ : ℝ ↦ ψ / 2) (q 3 - q 4) :=
    differentiableAt_id.div_const (2 : ℝ)
  have hs : DifferentiableAt ℝ (fun ψ ↦ Real.sin (ψ / 2)) (q 3 - q 4) :=
    Real.differentiable_sin.differentiableAt.comp (q 3 - q 4) hhalf
  have hc : DifferentiableAt ℝ (fun ψ ↦ Real.cos (ψ / 2)) (q 3 - q 4) :=
    Real.differentiable_cos.differentiableAt.comp (q 3 - q 4) hhalf
  have hden : DifferentiableAt ℝ (fun ψ ↦ 2 - Real.cos (ψ / 2) ^ 2) (q 3 - q 4) :=
    (differentiableAt_const (2 : ℝ)).fun_sub (hc.fun_pow 2)
  have hne : 2 - Real.cos ((q 3 - q 4) / 2) ^ 2 ≠ 0 := by
    have hle : Real.cos ((q 3 - q 4) / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    linarith
  exact ⟨hs, hc, hden, hne⟩

private lemma differentiableAt_copepodF3 (q : EuclideanSpace ℝ (Fin 5)) :
    DifferentiableAt ℝ copepodF3 q := by
  obtain ⟨hs, hc, hden, hne⟩ := differentiableAt_halfTrig_poly q
  rw [copepodF3_eq_bisectorVF]
  refine differentiableAt_bisectorVF 0 0 q (differentiableAt_const (0 : ℝ)) ?_ ?_
  · exact DifferentiableAt.div
      (DifferentiableAt.mul hs
        (DifferentiableAt.sub (differentiableAt_const (1 : ℝ))
          (DifferentiableAt.const_mul (DifferentiableAt.pow hc 2) (2 : ℝ))))
      (DifferentiableAt.const_mul hden (6 : ℝ)) (mul_ne_zero (by norm_num) hne)
  · exact DifferentiableAt.div_const (DifferentiableAt.mul (DifferentiableAt.neg hs) hc) (3 : ℝ)

private lemma differentiableAt_copepodF4 (q : EuclideanSpace ℝ (Fin 5)) :
    DifferentiableAt ℝ copepodF4 q := by
  obtain ⟨hs, hc, hden, hne⟩ := differentiableAt_halfTrig_poly q
  rw [copepodF4_eq_bisectorVF]
  refine differentiableAt_bisectorVF 0 0 q ?_ ?_ ?_
  · exact DifferentiableAt.div
      (DifferentiableAt.mul hs
        (DifferentiableAt.add (differentiableAt_const (-1 : ℝ))
          (DifferentiableAt.const_mul (DifferentiableAt.pow hc 2) (5 : ℝ))))
      (DifferentiableAt.const_mul hden (36 : ℝ)) (mul_ne_zero (by norm_num) hne)
  · exact DifferentiableAt.div
      (DifferentiableAt.mul hc
        (DifferentiableAt.add
          (DifferentiableAt.sub (differentiableAt_const (12 : ℝ))
            (DifferentiableAt.const_mul (DifferentiableAt.pow hc 2) (17 : ℝ)))
          (DifferentiableAt.const_mul (DifferentiableAt.pow hc 4) (4 : ℝ))))
      (DifferentiableAt.const_mul (DifferentiableAt.pow hden 2) (12 : ℝ))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hne))
  · exact DifferentiableAt.div_const
      (DifferentiableAt.sub (differentiableAt_const (1 : ℝ))
        (DifferentiableAt.const_mul (DifferentiableAt.pow hc 2) (2 : ℝ))) (6 : ℝ)

private lemma differentiableAt_copepodF5 (q : EuclideanSpace ℝ (Fin 5)) :
    DifferentiableAt ℝ copepodF5 q := by
  obtain ⟨hs, hc, hden, hne⟩ := differentiableAt_halfTrig_poly q
  rw [copepodF5_eq_bisectorVF]
  refine differentiableAt_bisectorVF 0 0 q ?_ ?_ ?_
  · exact DifferentiableAt.div
      (DifferentiableAt.mul hs
        (DifferentiableAt.add (differentiableAt_const (-1 : ℝ))
          (DifferentiableAt.const_mul (DifferentiableAt.pow hc 2) (5 : ℝ))))
      (DifferentiableAt.const_mul hden (36 : ℝ)) (mul_ne_zero (by norm_num) hne)
  · exact DifferentiableAt.div
      (DifferentiableAt.mul (DifferentiableAt.neg hc)
        (DifferentiableAt.add
          (DifferentiableAt.sub (differentiableAt_const (12 : ℝ))
            (DifferentiableAt.const_mul (DifferentiableAt.pow hc 2) (17 : ℝ)))
          (DifferentiableAt.const_mul (DifferentiableAt.pow hc 4) (4 : ℝ))))
      (DifferentiableAt.const_mul (DifferentiableAt.pow hden 2) (12 : ℝ))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hne))
  · exact DifferentiableAt.div_const
      (DifferentiableAt.add (differentiableAt_const (-1 : ℝ))
        (DifferentiableAt.const_mul (DifferentiableAt.pow hc 2) (2 : ℝ))) (6 : ℝ)

/-- **Differentiation of abnormal constraints (`eq: abnormal3`–`eq: abnormal4`)**:
along any non-stationary solution `(q, p, u)` of Hamilton's equations for `H_a` on `s` satisfying
`⟪p, F₁(q)⟫ = 0` and `⟪p, F₂(q)⟫ = 0`, differentiating in time at any interior point
`t ∈ interior s` forces `⟪p(t), F₃(q(t))⟫ = 0` and
`u₁(t) ⟪p(t), F₄(q(t))⟫ + u₂(t) ⟪p(t), F₅(q(t))⟫ = 0`. -/
theorem abnormalEquations_of_diff
    {q p : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hs : t ∈ interior s)
    (hq : ∀ τ ∈ s, HasDerivAt q ((u τ).1 • copepodF1 (q τ) + (u τ).2 • copepodF2 (q τ)) τ)
    (hp : ∀ τ ∈ s, ∀ i : Fin 5,
      HasDerivAt (fun r ↦ p r i)
        (-((u τ).1 * inner ℝ (p τ) (fderiv ℝ copepodF1 (q τ) (EuclideanSpace.single i 1)) +
            (u τ).2 * inner ℝ (p τ) (fderiv ℝ copepodF2 (q τ) (EuclideanSpace.single i 1)))) τ)
    (hu : ∀ τ ∈ s, (u τ).1 ≠ 0 ∨ (u τ).2 ≠ 0)
    (h12 : ∀ τ ∈ s, inner ℝ (p τ) (copepodF1 (q τ)) = 0 ∧ inner ℝ (p τ) (copepodF2 (q τ)) = 0) :
    inner ℝ (p t) (copepodF3 (q t)) = 0 ∧
      (u t).1 * inner ℝ (p t) (copepodF4 (q t)) +
        (u t).2 * inner ℝ (p t) (copepodF5 (q t)) = 0 := by
  have hF3_on : ∀ τ ∈ interior s, inner ℝ (p τ) (copepodF3 (q τ)) = 0 := by
    intro τ hτ
    have hτs : τ ∈ s := interior_subset hτ
    have hnhds : s ∈ nhds τ := mem_interior_iff_mem_nhds.mp hτ
    have hd1 := hasDerivAt_inner_costate_vf (hq τ hτs) (hp τ hτs)
      (contDiff_copepodF1.differentiable (by simp) (q τ))
    have hd2 := hasDerivAt_inner_costate_vf (hq τ hτs) (hp τ hτs)
      (contDiff_copepodF2.differentiable (by simp) (q τ))
    have hbr11 : VectorField.lieBracket ℝ copepodF1 copepodF1 (q τ) = 0 := by
      rw [VectorField.lieBracket_eq]; dsimp only; exact sub_self _
    have hbr21 : VectorField.lieBracket ℝ copepodF2 copepodF1 (q τ) = -copepodF3 (q τ) := by
      rw [copepodF3_def, VectorField.lieBracket_eq]; dsimp only
      exact (neg_sub (fderiv ℝ copepodF2 (q τ) (copepodF1 (q τ)))
        (fderiv ℝ copepodF1 (q τ) (copepodF2 (q τ)))).symm
    have hbr12 : VectorField.lieBracket ℝ copepodF1 copepodF2 (q τ) = copepodF3 (q τ) := by
      rw [copepodF3_def]
    have hbr22 : VectorField.lieBracket ℝ copepodF2 copepodF2 (q τ) = 0 := by
      rw [VectorField.lieBracket_eq]; dsimp only; exact sub_self _
    rw [hbr11, hbr21, inner_zero_right, inner_neg_right] at hd1
    rw [hbr12, hbr22, inner_zero_right] at hd2
    have hev1 : (fun r ↦ inner ℝ (p r) (copepodF1 (q r))) =ᶠ[nhds τ] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem hnhds fun r hr ↦ (h12 r hr).1
    have hev2 : (fun r ↦ inner ℝ (p r) (copepodF2 (q r))) =ᶠ[nhds τ] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem hnhds fun r hr ↦ (h12 r hr).2
    have hz1 := (hasDerivAt_const τ (0 : ℝ)).unique (hd1.congr_of_eventuallyEq hev1.symm)
    have hz2 := (hasDerivAt_const τ (0 : ℝ)).unique (hd2.congr_of_eventuallyEq hev2.symm)
    rcases hu τ hτs with hu1 | hu2
    · exact (mul_eq_zero.mp (by linarith)).resolve_left hu1
    · exact (mul_eq_zero.mp (by linarith)).resolve_left hu2
  have hts : t ∈ s := interior_subset hs
  have hd3 := hasDerivAt_inner_costate_vf (hq t hts) (hp t hts) (differentiableAt_copepodF3 (q t))
  rw [← copepodF4_def, ← copepodF5_def] at hd3
  have hev3 : (fun r ↦ inner ℝ (p r) (copepodF3 (q r))) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hs) fun r hr ↦ hF3_on r hr
  have hz3 := (hasDerivAt_const t (0 : ℝ)).unique (hd3.congr_of_eventuallyEq hev3.symm)
  exact ⟨hF3_on t hs, by linarith⟩

/-! ### Proposition 3.7 & Corollary 3.8: Neither Control Vanishes Along Abnormal Extremals -/

private noncomputable def swap34 (q : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  mkState5 (q 0) (q 1) (q 2) (q 4) (q 3)

private lemma swap34_swap34 (q : EuclideanSpace ℝ (Fin 5)) : swap34 (swap34 q) = q := by
  apply state5_ext <;> rfl

private lemma inner_swap34 (x y : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ (swap34 x) (swap34 y) = inner ℝ x y := by
  rw [inner_euclidean5_eq_sum, inner_euclidean5_eq_sum, Fin.sum_univ_five, Fin.sum_univ_five]
  dsimp only [swap34, mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two,
    mkState5_apply_three, mkState5_apply_four]
  ring

private lemma swap34_linear_map :
    ∃ L : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5),
      ∀ q, L q = swap34 q := by
  let L0 : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
    { toFun := swap34
      map_add' := fun x y ↦ by apply state5_ext <;> rfl
      map_smul' := fun c x ↦ by apply state5_ext <;> rfl }
  exact ⟨L0.toContinuousLinearMap, fun _ ↦ rfl⟩

private lemma copepodF1_swap34 (q : EuclideanSpace ℝ (Fin 5)) :
    copepodF1 (swap34 q) = swap34 (copepodF2 q) := by
  have h := copepodF1_swap_legs (q 0) (q 1) (q 2) (q 3) (q 4)
  have hq : mkState5 (q 0) (q 1) (q 2) (q 3) (q 4) = q := (state5_eq_mkState5 q).symm
  dsimp only at h; rw [hq] at h
  have h1 : copepodF2 q = swap34 (copepodF1 (swap34 q)) := by rw [h]; apply state5_ext <;> rfl
  rw [h1, swap34_swap34]

private lemma copepodF2_swap34 (q : EuclideanSpace ℝ (Fin 5)) :
    copepodF2 (swap34 q) = swap34 (copepodF1 q) := by
  have h := congrArg swap34 (copepodF1_swap34 (swap34 q))
  simp only [swap34_swap34] at h
  exact h.symm

private lemma fderiv_copepodF_swap34 (q v : EuclideanSpace ℝ (Fin 5)) :
    fderiv ℝ copepodF1 (swap34 q) (swap34 v) = swap34 (fderiv ℝ copepodF2 q v) ∧
      fderiv ℝ copepodF2 (swap34 q) (swap34 v) = swap34 (fderiv ℝ copepodF1 q v) := by
  obtain ⟨L, hL⟩ := swap34_linear_map
  have hd1 : DifferentiableAt ℝ copepodF1 (swap34 q) :=
    contDiff_copepodF1.differentiable (by simp) _
  have hd2 : DifferentiableAt ℝ copepodF2 (swap34 q) :=
    contDiff_copepodF2.differentiable (by simp) _
  have hd1' : DifferentiableAt ℝ copepodF1 q := contDiff_copepodF1.differentiable (by simp) _
  have hd2' : DifferentiableAt ℝ copepodF2 q := contDiff_copepodF2.differentiable (by simp) _
  have hf1 : fderiv ℝ (fun x ↦ copepodF1 (L x)) q v = fderiv ℝ copepodF1 (swap34 q) (swap34 v) := by
    rw [fderiv_fun_comp q (by simpa only [hL] using hd1) L.differentiableAt]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, L.fderiv, hL]
  have hg1 : fderiv ℝ (fun x ↦ L (copepodF2 x)) q v = swap34 (fderiv ℝ copepodF2 q v) := by
    rw [fderiv_fun_comp q L.differentiableAt hd2']
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, L.fderiv, hL]
  have hf2 : fderiv ℝ (fun x ↦ copepodF2 (L x)) q v = fderiv ℝ copepodF2 (swap34 q) (swap34 v) := by
    rw [fderiv_fun_comp q (by simpa only [hL] using hd2) L.differentiableAt]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, L.fderiv, hL]
  have hg2 : fderiv ℝ (fun x ↦ L (copepodF1 x)) q v = swap34 (fderiv ℝ copepodF1 q v) := by
    rw [fderiv_fun_comp q L.differentiableAt hd1']
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, L.fderiv, hL]
  have heq1 : (fun x ↦ copepodF1 (L x)) = fun x ↦ L (copepodF2 x) :=
    funext fun x ↦ by simp only [hL, copepodF1_swap34]
  have heq2 : (fun x ↦ copepodF2 (L x)) = fun x ↦ L (copepodF1 x) :=
    funext fun x ↦ by simp only [hL, copepodF2_swap34]
  exact ⟨by rw [← hf1, heq1, hg1], by rw [← hf2, heq2, hg2]⟩

private lemma copepodF3_swap34 (q : EuclideanSpace ℝ (Fin 5)) :
    copepodF3 (swap34 q) = -swap34 (copepodF3 q) := by
  have h1 : fderiv ℝ copepodF2 (swap34 q) (copepodF1 (swap34 q)) =
      swap34 (fderiv ℝ copepodF1 q (copepodF2 q)) := by
    rw [copepodF1_swap34, (fderiv_copepodF_swap34 q (copepodF2 q)).2]
  have h2 : fderiv ℝ copepodF1 (swap34 q) (copepodF2 (swap34 q)) =
      swap34 (fderiv ℝ copepodF2 q (copepodF1 q)) := by
    rw [copepodF2_swap34, (fderiv_copepodF_swap34 q (copepodF1 q)).1]
  rw [copepodF3_def, VectorField.lieBracket_eq]; dsimp only; rw [h1, h2]
  apply state5_ext <;>
    simp only [swap34, mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two,
      mkState5_apply_three, mkState5_apply_four, WithLp.ofLp_neg, WithLp.ofLp_sub,
      Pi.neg_apply, Pi.sub_apply] <;> ring

private lemma copepodF4_F5_swap34 (q : EuclideanSpace ℝ (Fin 5)) :
    copepodF4 (swap34 q) = -swap34 (copepodF5 q) ∧
      copepodF5 (swap34 q) = -swap34 (copepodF4 q) := by
  obtain ⟨L, hL⟩ := swap34_linear_map
  have hd3 : DifferentiableAt ℝ copepodF3 (swap34 q) := differentiableAt_copepodF3 _
  have hd3' : DifferentiableAt ℝ copepodF3 q := differentiableAt_copepodF3 q
  have heq3 : (fun x ↦ copepodF3 (L x)) = fun x ↦ -(L (copepodF3 x)) :=
    funext fun x ↦ by simp only [hL, copepodF3_swap34]
  have hf3 : ∀ v, fderiv ℝ copepodF3 (swap34 q) (swap34 v) =
      -swap34 (fderiv ℝ copepodF3 q v) := by
    intro v
    have h1 : fderiv ℝ (fun x ↦ copepodF3 (L x)) q v =
        fderiv ℝ copepodF3 (swap34 q) (swap34 v) := by
      rw [fderiv_fun_comp q (by simpa only [hL] using hd3) L.differentiableAt]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, L.fderiv, hL]
    have h2 : fderiv ℝ (fun x ↦ -(L (copepodF3 x))) q v = -swap34 (fderiv ℝ copepodF3 q v) := by
      have hdneg : HasFDerivAt (fun x ↦ -(L (copepodF3 x)))
          (-(L.comp (fderiv ℝ copepodF3 q))) q :=
        (L.hasFDerivAt.comp q hd3'.hasFDerivAt).neg
      rw [hdneg.fderiv]
      simp only [neg_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, hL]
    rw [← h1, heq3, h2]
  have hF4 : copepodF4 (swap34 q) = -swap34 (copepodF5 q) := by
    rw [copepodF4_def, copepodF5_def, VectorField.lieBracket_eq, VectorField.lieBracket_eq]
    dsimp only
    rw [copepodF1_swap34, copepodF3_swap34, hf3]
    have h1 : fderiv ℝ copepodF1 (swap34 q) (-swap34 (copepodF3 q)) =
        -swap34 (fderiv ℝ copepodF2 q (copepodF3 q)) := by
      rw [map_neg, (fderiv_copepodF_swap34 q (copepodF3 q)).1]
    rw [h1]
    apply state5_ext <;>
      simp only [swap34, mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two,
        mkState5_apply_three, mkState5_apply_four, WithLp.ofLp_neg, WithLp.ofLp_sub,
        Pi.neg_apply, Pi.sub_apply] <;> ring
  have hF5 : copepodF5 (swap34 q) = -swap34 (copepodF4 q) := by
    rw [copepodF5_def, copepodF4_def, VectorField.lieBracket_eq, VectorField.lieBracket_eq]
    dsimp only
    rw [copepodF2_swap34, copepodF3_swap34, hf3]
    have h1 : fderiv ℝ copepodF2 (swap34 q) (-swap34 (copepodF3 q)) =
        -swap34 (fderiv ℝ copepodF1 q (copepodF3 q)) := by
      rw [map_neg, (fderiv_copepodF_swap34 q (copepodF3 q)).2]
    rw [h1]
    apply state5_ext <;>
      simp only [swap34, mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two,
        mkState5_apply_three, mkState5_apply_four, WithLp.ofLp_neg, WithLp.ofLp_sub,
        Pi.neg_apply, Pi.sub_apply] <;> ring
  exact ⟨hF4, hF5⟩

private lemma isAbnormalExtremalOn_swap34
    {q p : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → ℝ × ℝ} {s : Set ℝ}
    (hext : IsAbnormalExtremalOn q p u s) :
    IsAbnormalExtremalOn (fun t ↦ swap34 (q t)) (fun t ↦ swap34 (p t))
      (fun t ↦ ((u t).2, (u t).1)) s := by
  obtain ⟨L, hL⟩ := swap34_linear_map
  intro t ht
  obtain ⟨hp0, hq, hp, h1, h2, h3, h45⟩ := hext t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hsp0
    dsimp only at hsp0
    apply hp0
    rw [← swap34_swap34 (p t), hsp0]
    apply state5_ext <;> rfl
  · have hq' : HasDerivAt (fun τ ↦ L (q τ))
        (L ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t))) t :=
      L.hasFDerivAt.comp_hasDerivAt t hq
    simp only [hL] at hq'
    convert hq' using 1
    have heq : swap34 ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)) =
        (u t).2 • copepodF1 (swap34 (q t)) + (u t).1 • copepodF2 (swap34 (q t)) := by
      rw [← hL ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)),
        map_add, map_smul, map_smul, hL, hL, copepodF1_swap34, copepodF2_swap34, add_comm]
    exact heq.symm
  · intro i
    have hidx : ∀ (j k : Fin 5),
        (fun τ ↦ swap34 (p τ) j) = (fun τ ↦ p τ k) →
        swap34 (EuclideanSpace.single j (1 : ℝ)) = EuclideanSpace.single k (1 : ℝ) →
        HasDerivAt (fun τ ↦ swap34 (p τ) j)
          (-((u t).2 * inner ℝ (swap34 (p t))
              (fderiv ℝ copepodF1 (swap34 (q t)) (EuclideanSpace.single j 1)) +
            (u t).1 * inner ℝ (swap34 (p t))
              (fderiv ℝ copepodF2 (swap34 (q t)) (EuclideanSpace.single j 1)))) t := by
      intro j k hfun hsing
      have hsing' :
          EuclideanSpace.single j (1 : ℝ) = swap34 (EuclideanSpace.single k (1 : ℝ)) := by
        rw [← hsing, swap34_swap34]
      rw [hfun]
      convert hp k using 1
      rw [hsing', (fderiv_copepodF_swap34 (q t) (EuclideanSpace.single k 1)).1,
        (fderiv_copepodF_swap34 (q t) (EuclideanSpace.single k 1)).2, inner_swap34, inner_swap34]
      ring
    fin_cases i
    · exact hidx 0 0 rfl (by apply state5_ext <;> rfl)
    · exact hidx 1 1 rfl (by apply state5_ext <;> rfl)
    · exact hidx 2 2 rfl (by apply state5_ext <;> rfl)
    · exact hidx 3 4 rfl (by apply state5_ext <;> rfl)
    · exact hidx 4 3 rfl (by apply state5_ext <;> rfl)
  · obtain ⟨hF4s, hF5s⟩ := copepodF4_F5_swap34 (q t)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [copepodF1_swap34, inner_swap34, h2]
    · rw [copepodF2_swap34, inner_swap34, h1]
    · rw [copepodF3_swap34, inner_neg_right, inner_swap34, h3, neg_zero]
    · dsimp only
      rw [hF4s, hF5s, inner_neg_right, inner_neg_right, inner_swap34, inner_swap34]
      linarith

private lemma top4_orthog_eq_zero {q p : EuclideanSpace ℝ (Fin 5)}
    (hsin : Real.sin (q 3 - q 4) ≠ 0)
    (h1 : inner ℝ p (copepodF1 q) = 0)
    (h3 : inner ℝ p (copepodF3 q) = 0)
    (h4 : inner ℝ p (copepodF4 q) = 0)
    (h6 : inner ℝ p (copepodF6 q) = 0) :
    p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j : Fin 4 ↦ (![copepodF1 q, copepodF3 q, copepodF4 q, copepodF6 q] j) i.castSucc
  let w : Fin 4 → ℝ := fun i ↦ p i.castSucc
  have hF1_4 : copepodF1 q 4 = 0 := copepodF1_apply_four q
  have hF3_4 : copepodF3 q 4 = 0 := by rw [copepodF3_eq_bisectorVF]; rfl
  have hF4_4 : copepodF4 q 4 = 0 := by rw [copepodF4_eq_bisectorVF]; rfl
  have hF6_4 : copepodF6 q 4 = 0 := by rw [copepodF6_eq_bisectorVF]; rfl
  have hmul : A.transpose.mulVec w = 0 := by
    ext j
    simp only [A, w, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
      Fin.sum_univ_four, Matrix.of_apply]
    fin_cases j
    · change (copepodF1 q) 0 * p 0 + (copepodF1 q) 1 * p 1 + (copepodF1 q) 2 * p 2 +
          (copepodF1 q) 3 * p 3 = 0
      rw [inner_euclidean5_eq_sum, Fin.sum_univ_five, hF1_4] at h1; linear_combination h1
    · change (copepodF3 q) 0 * p 0 + (copepodF3 q) 1 * p 1 + (copepodF3 q) 2 * p 2 +
          (copepodF3 q) 3 * p 3 = 0
      rw [inner_euclidean5_eq_sum, Fin.sum_univ_five, hF3_4] at h3; linear_combination h3
    · change (copepodF4 q) 0 * p 0 + (copepodF4 q) 1 * p 1 + (copepodF4 q) 2 * p 2 +
          (copepodF4 q) 3 * p 3 = 0
      rw [inner_euclidean5_eq_sum, Fin.sum_univ_five, hF4_4] at h4; linear_combination h4
    · change (copepodF6 q) 0 * p 0 + (copepodF6 q) 1 * p 1 + (copepodF6 q) 2 * p 2 +
          (copepodF6 q) 3 * p 3 = 0
      rw [inner_euclidean5_eq_sum, Fin.sum_univ_five, hF6_4] at h6; linear_combination h6
  have hdet_ne : A.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact top4Det_F1_F3_F4_F6_ne_zero q hsin
  have hw0 : w = 0 := by
    have hadj := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M.mulVec w)
      (Matrix.adjugate_mul A.transpose)
    rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hadj
    exact (smul_eq_zero.mp hadj.symm).resolve_left hdet_ne
  exact ⟨congrFun hw0 0, congrFun hw0 1, congrFun hw0 2, congrFun hw0 3⟩

private lemma neither_control_zero_second
    {a b : ℝ} (hab : a < b) {q p : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → ℝ × ℝ}
    (hext : IsAbnormalExtremalOn q p u (Set.Icc a b))
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu2 : ∀ t ∈ Set.Icc a b, (u t).2 = 0) :
    ∀ t ∈ Set.Icc a b, (u t).1 = 0 := by
  intro t₀ ht₀
  by_contra hu1_ne
  have hu1_cont : ContinuousOn (fun t ↦ (u t).1) (Set.Icc a b) :=
    continuous_fst.comp_continuousOn hu_cont
  have hex_Ioo : ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ ∀ t ∈ Set.Ioo c d, (u t).1 ≠ 0 := by
    have hnhds : (fun t ↦ (u t).1) ⁻¹' {y : ℝ | y ≠ 0} ∈ nhdsWithin t₀ (Set.Icc a b) :=
      (hu1_cont t₀ ht₀).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hu1_ne)
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnhds
    obtain ⟨U, hU_nhds, hsub⟩ := hnhds
    obtain ⟨V, hVU, hV_open, ht₀V⟩ := mem_nhds_iff.mp hU_nhds
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open t₀ ht₀V
    by_cases ht₀_lt_b : t₀ < b
    · refine ⟨t₀, min b (t₀ + ε / 2), ht₀.1, lt_min ht₀_lt_b (by linarith), min_le_left _ _, ?_⟩
      intro t ht
      have hmem : t ∈ U ∩ Set.Icc a b := by
        refine ⟨hVU (hball ?_), ⟨by linarith [ht.1, ht₀.1], le_trans ht.2.le (min_le_left _ _)⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hlt2 : t < t₀ + ε / 2 := lt_of_lt_of_le ht.2 (min_le_right _ _)
        constructor <;> linarith [ht.1]
      exact hsub hmem
    · have ht₀_eq_b : t₀ = b := le_antisymm ht₀.2 (not_lt.mp ht₀_lt_b)
      refine ⟨max a (b - ε / 2), b, le_max_left _ _, max_lt hab (by linarith), le_rfl, ?_⟩
      intro t ht
      have hmem : t ∈ U ∩ Set.Icc a b := by
        refine ⟨hVU (hball ?_), ⟨le_trans (le_max_left _ _) ht.1.le, ht.2.le⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hgt2 : b - ε / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
        constructor <;> linarith [ht.2, ht₀_eq_b]
      exact hsub hmem
  obtain ⟨c, d, hac, hcd, hdb, hu1_ne_Ioo⟩ := hex_Ioo
  have hIoo_sub : Set.Ioo c d ⊆ Set.Icc a b := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hF4_Ioo : ∀ t ∈ Set.Ioo c d, inner ℝ (p t) (copepodF4 (q t)) = 0 := by
    intro t ht
    obtain ⟨_, _, _, _, _, _, h45⟩ := hext t (hIoo_sub ht)
    rw [hu2 t (hIoo_sub ht), zero_mul, add_zero] at h45
    exact (mul_eq_zero.mp h45).resolve_left (hu1_ne_Ioo t ht)
  have hex_sin : ∃ t₁ ∈ Set.Ioo c d, Real.sin (q t₁ 3 - q t₁ 4) ≠ 0 := by
    by_contra hall_sin
    push Not at hall_sin
    let tmid := (c + d) / 2
    have htmid : tmid ∈ Set.Ioo c d := ⟨by dsimp [tmid]; linarith, by dsimp [tmid]; linarith⟩
    have hθ1 : ∀ t ∈ Set.Ioo c d, HasDerivAt (fun τ ↦ q τ 3) ((u t).1) t := by
      intro t ht
      obtain ⟨_, hq, _, _⟩ := hext t (hIoo_sub ht)
      have h := hasDerivAt_coord5 hq 3
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
        copepodF1_apply_three, copepodF2_apply_three, smul_eq_mul, mul_one, mul_zero,
        add_zero] at h
      exact h
    have hθ2 : ∀ t ∈ Set.Ioo c d, HasDerivAt (fun τ ↦ q τ 4) 0 t := by
      intro t ht
      obtain ⟨_, hq, _, _⟩ := hext t (hIoo_sub ht)
      have h := hasDerivAt_coord5 hq 4
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
        copepodF1_apply_four, copepodF2_apply_four, hu2 t (hIoo_sub ht), smul_eq_mul,
        mul_zero, mul_one, add_zero] at h
      exact h
    have hsin_d : HasDerivAt (fun τ ↦ Real.sin (q τ 3 - q τ 4))
        (Real.cos (q tmid 3 - q tmid 4) * ((u tmid).1 - 0)) tmid := by
      convert (Real.hasDerivAt_sin (q tmid 3 - q tmid 4)).comp tmid
        ((hθ1 tmid htmid).sub (hθ2 tmid htmid)) using 1
      rfl
    have hev_sin : (fun τ ↦ Real.sin (q τ 3 - q τ 4)) =ᶠ[nhds tmid] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds htmid.1 htmid.2) fun τ hτ ↦ hall_sin τ hτ
    have hzero_d :=
      (hasDerivAt_const tmid (0 : ℝ)).unique (hsin_d.congr_of_eventuallyEq hev_sin.symm)
    have hcsq : Real.cos (q tmid 3 - q tmid 4) ^ 2 = 1 := by
      have hpyth := Real.sin_sq_add_cos_sq (q tmid 3 - q tmid 4)
      rw [hall_sin tmid htmid] at hpyth; linarith
    have hcos_ne : Real.cos (q tmid 3 - q tmid 4) ≠ 0 := by
      intro h0; rw [h0] at hcsq; norm_num at hcsq
    rw [sub_zero] at hzero_d
    exact hu1_ne_Ioo tmid htmid ((mul_eq_zero.mp hzero_d.symm).resolve_left hcos_ne)
  obtain ⟨t₁, ht₁, hsin_ne⟩ := hex_sin
  obtain ⟨hp1_ne, hq1, hp1, hF1, hF2, hF3, _⟩ := hext t₁ (hIoo_sub ht₁)
  have hd4 := hasDerivAt_inner_costate_vf hq1 hp1 (differentiableAt_copepodF4 (q t₁))
  rw [← copepodF6_def, ← copepodF8_def, hu2 t₁ (hIoo_sub ht₁), zero_mul, add_zero] at hd4
  have hev4 : (fun τ ↦ inner ℝ (p τ) (copepodF4 (q τ))) =ᶠ[nhds t₁] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht₁.1 ht₁.2) fun τ hτ ↦ hF4_Ioo τ hτ
  have hz4 := (hasDerivAt_const t₁ (0 : ℝ)).unique (hd4.congr_of_eventuallyEq hev4.symm)
  have hF6 : inner ℝ (p t₁) (copepodF6 (q t₁)) = 0 :=
    (mul_eq_zero.mp hz4.symm).resolve_left (hu1_ne_Ioo t₁ ht₁)
  obtain ⟨hp0, hp1_c, hp2, hp3⟩ := top4_orthog_eq_zero hsin_ne hF1 hF3 (hF4_Ioo t₁ ht₁) hF6
  have hp4 : p t₁ 4 = 0 := by
    rw [inner_euclidean5_eq_sum, Fin.sum_univ_five, copepodF2_apply_four,
      hp0, hp1_c, hp2, hp3] at hF2
    linarith
  exact hp1_ne (state5_ext hp0 hp1_c hp2 hp3 hp4)

/-- **Proposition 3.7**: along any abnormal extremal
`(q, p, u)` with continuous controls on `[a, b]` (`a < b`), neither control component can vanish
identically unless the other also vanishes (i.e., `q` is stationary). -/
theorem neither_control_zero_along_abnormal
    {a b : ℝ} (hab : a < b) {q p : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → ℝ × ℝ}
    (hext : IsAbnormalExtremalOn q p u (Set.Icc a b))
    (hu_cont : ContinuousOn u (Set.Icc a b)) :
    ((∀ t ∈ Set.Icc a b, (u t).2 = 0) → ∀ t ∈ Set.Icc a b, (u t).1 = 0) ∧
      ((∀ t ∈ Set.Icc a b, (u t).1 = 0) → ∀ t ∈ Set.Icc a b, (u t).2 = 0) := by
  refine ⟨neither_control_zero_second hab hext hu_cont, ?_⟩
  intro hu1
  have hswap := isAbnormalExtremalOn_swap34 hext
  have hu_swap_cont : ContinuousOn (fun t ↦ ((u t).2, (u t).1)) (Set.Icc a b) :=
    (continuous_snd.comp_continuousOn hu_cont).prodMk
      (continuous_fst.comp_continuousOn hu_cont)
  exact neither_control_zero_second hab hswap hu_swap_cont hu1

/-- **Corollary 3.8 (Part 1, Leg 2)**: on any nontrivial closed interval `[a, b] ⊆ (π, 3π/2)`
(where the triangular stroke of Example 3.2 is smooth), the triangular stroke cannot satisfy the
abnormal extremal conditions for any costate `p` (`u₂ = 0`, `u₁ = -2 ≠ 0`). -/
theorem triangleStroke_leg2_not_abnormal {a b : ℝ} (ha : Real.pi < a) (hab : a < b)
    (hb : b < 3 * Real.pi / 2) (x y : ℝ → ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 5)) :
    ¬ IsAbnormalExtremalOn
      (fun t ↦ mkState5 (x t) (y t) (trianglePhi t) (triangleTheta1 t) (triangleTheta2 t))
      p (fun t ↦ (triangleU1 t, triangleU2 t)) (Set.Icc a b) := by
  intro hext
  have hu_eq : ∀ t ∈ Set.Icc a b, (triangleU1 t, triangleU2 t) = (-2, 0) := by
    intro t ht
    have ht1 : Real.pi ≤ t := ha.le.trans ht.1
    have ht2 : t < 3 * Real.pi / 2 := ht.2.trans_lt hb
    exact Prod.ext (triangleU1_leg2 ht1 ht2) (triangleU2_leg2 ht1 ht2)
  have hu_cont : ContinuousOn (fun t ↦ (triangleU1 t, triangleU2 t)) (Set.Icc a b) :=
    continuousOn_const.congr fun t ht ↦ hu_eq t ht
  have hu2 : ∀ t ∈ Set.Icc a b, ((triangleU1 t, triangleU2 t)).2 = 0 := fun t ht ↦ by
    rw [hu_eq t ht]
  have hu1_zero := (neither_control_zero_along_abnormal hab hext hu_cont).1 hu2 a
    (Set.left_mem_Icc.mpr hab.le)
  rw [hu_eq a (Set.left_mem_Icc.mpr hab.le)] at hu1_zero
  norm_num at hu1_zero

/-- **Corollary 3.8 (Part 1, Leg 3)**: on any nontrivial closed interval `[a, b] ⊆ (3π/2, 2π)`
(where the triangular stroke of Example 3.2 is smooth), the triangular stroke cannot satisfy the
abnormal extremal conditions for any costate `p` (`u₁ = 0`, `u₂ = -2 ≠ 0`). -/
theorem triangleStroke_leg3_not_abnormal {a b : ℝ} (ha : 3 * Real.pi / 2 < a) (hab : a < b)
    (x y : ℝ → ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 5)) :
    ¬ IsAbnormalExtremalOn
      (fun t ↦ mkState5 (x t) (y t) (trianglePhi t) (triangleTheta1 t) (triangleTheta2 t))
      p (fun t ↦ (triangleU1 t, triangleU2 t)) (Set.Icc a b) := by
  intro hext
  have hu_eq : ∀ t ∈ Set.Icc a b, (triangleU1 t, triangleU2 t) = (0, -2) := by
    intro t ht
    have ht1 : 3 * Real.pi / 2 ≤ t := ha.le.trans ht.1
    exact Prod.ext (triangleU1_leg3 ht1) (triangleU2_leg3 ht1)
  have hu_cont : ContinuousOn (fun t ↦ (triangleU1 t, triangleU2 t)) (Set.Icc a b) :=
    continuousOn_const.congr fun t ht ↦ hu_eq t ht
  have hu1 : ∀ t ∈ Set.Icc a b, ((triangleU1 t, triangleU2 t)).1 = 0 := fun t ht ↦ by
    rw [hu_eq t ht]
  have hu2_zero := (neither_control_zero_along_abnormal hab hext hu_cont).2 hu1 a
    (Set.left_mem_Icc.mpr hab.le)
  rw [hu_eq a (Set.left_mem_Icc.mpr hab.le)] at hu2_zero
  norm_num at hu2_zero

/-- **Corollary 3.8 (Part 1)**: the piecewise-linear triangular stroke of Example 3.2 is not an
abnormal extremal on `[0, 2π]` (ruled out on its smooth
horizontal and vertical segments by `triangleStroke_leg2_not_abnormal` and
`triangleStroke_leg3_not_abnormal`). -/
theorem triangleStroke_not_abnormal (x y : ℝ → ℝ) (p : ℝ → EuclideanSpace ℝ (Fin 5)) :
    ¬ IsAbnormalExtremalOn
      (fun t ↦ mkState5 (x t) (y t) (trianglePhi t) (triangleTheta1 t) (triangleTheta2 t))
      p (fun t ↦ (triangleU1 t, triangleU2 t)) (Set.Icc 0 (2 * Real.pi)) := by
  intro hext
  have hpi := Real.pi_pos
  have hsub : Set.Icc (5 * Real.pi / 4) (11 * Real.pi / 8) ⊆ Set.Icc 0 (2 * Real.pi) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact triangleStroke_leg2_not_abnormal (by linarith) (by linarith) (by linarith) x y p
    (fun t ht ↦ hext t (hsub ht))

/-- **Corollary 3.8 (Part 2)**: any abnormal extremal with continuous controls on `[a, b]`
(`a < b`) lying along any of the four boundary edges `θ₁ = 0`, `θ₁ = π`, `θ₂ = π`, or `θ₂ = 2π`
of the constraint box (`eq: constraint 2 legs`) has `u(t) = (0, 0)` identically (i.e., `q` is
stationary). -/
theorem boxBoundary_not_abnormal
    {a b : ℝ} (hab : a < b) {q p : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → ℝ × ℝ}
    (hext : IsAbnormalExtremalOn q p u (Set.Icc a b))
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hedge : (∀ t ∈ Set.Icc a b, q t 3 = 0) ∨
      (∀ t ∈ Set.Icc a b, q t 3 = Real.pi) ∨
      (∀ t ∈ Set.Icc a b, q t 4 = Real.pi) ∨
      (∀ t ∈ Set.Icc a b, q t 4 = 2 * Real.pi)) :
    ∀ t ∈ Set.Icc a b, u t = (0, 0) := by
  have hconst_u1 : ∀ c : ℝ, (∀ t ∈ Set.Icc a b, q t 3 = c) → ∀ t ∈ Set.Icc a b, (u t).1 = 0 := by
    intro c hc
    have hu1_Ioo : Set.EqOn (fun t ↦ (u t).1) (fun _ ↦ 0) (Set.Ioo a b) := by
      intro t ht
      obtain ⟨_, hq, _, _⟩ := hext t ⟨ht.1.le, ht.2.le⟩
      have hd := hasDerivAt_coord5 hq 3
      have hev : (fun τ ↦ q τ 3) =ᶠ[nhds t] fun _ ↦ c :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ ↦ hc τ ⟨hτ.1.le, hτ.2.le⟩
      have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const t c)
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
        copepodF1_apply_three, copepodF2_apply_three, smul_eq_mul, mul_one, mul_zero,
        add_zero] at h0
      exact h0
    have hu1_cont : ContinuousOn (fun t ↦ (u t).1) (Set.Icc a b) :=
      continuous_fst.comp_continuousOn hu_cont
    have hcl : Set.Icc a b ⊆ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]
    exact fun t ht ↦ hu1_Ioo.of_subset_closure hu1_cont continuousOn_const
      Set.Ioo_subset_Icc_self hcl ht
  have hconst_u2 : ∀ c : ℝ, (∀ t ∈ Set.Icc a b, q t 4 = c) → ∀ t ∈ Set.Icc a b, (u t).2 = 0 := by
    intro c hc
    have hu2_Ioo : Set.EqOn (fun t ↦ (u t).2) (fun _ ↦ 0) (Set.Ioo a b) := by
      intro t ht
      obtain ⟨_, hq, _, _⟩ := hext t ⟨ht.1.le, ht.2.le⟩
      have hd := hasDerivAt_coord5 hq 4
      have hev : (fun τ ↦ q τ 4) =ᶠ[nhds t] fun _ ↦ c :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ ↦ hc τ ⟨hτ.1.le, hτ.2.le⟩
      have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const t c)
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
        copepodF1_apply_four, copepodF2_apply_four, smul_eq_mul, mul_zero, mul_one,
        zero_add] at h0
      exact h0
    have hu2_cont : ContinuousOn (fun t ↦ (u t).2) (Set.Icc a b) :=
      continuous_snd.comp_continuousOn hu_cont
    have hcl : Set.Icc a b ⊆ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]
    exact fun t ht ↦ hu2_Ioo.of_subset_closure hu2_cont continuousOn_const
      Set.Ioo_subset_Icc_self hcl ht
  rcases hedge with h0 | hpi1 | hpi2 | h2pi
  · have hu1 := hconst_u1 0 h0
    have hu2 := (neither_control_zero_along_abnormal hab hext hu_cont).2 hu1
    exact fun t ht ↦ Prod.ext (hu1 t ht) (hu2 t ht)
  · have hu1 := hconst_u1 Real.pi hpi1
    have hu2 := (neither_control_zero_along_abnormal hab hext hu_cont).2 hu1
    exact fun t ht ↦ Prod.ext (hu1 t ht) (hu2 t ht)
  · have hu2 := hconst_u2 Real.pi hpi2
    have hu1 := (neither_control_zero_along_abnormal hab hext hu_cont).1 hu2
    exact fun t ht ↦ Prod.ext (hu1 t ht) (hu2 t ht)
  · have hu2 := hconst_u2 (2 * Real.pi) h2pi
    have hu1 := (neither_control_zero_along_abnormal hab hext hu_cont).1 hu2
    exact fun t ht ↦ Prod.ext (hu1 t ht) (hu2 t ht)

/-! ### Proposition 3.9: Reduced Control-Free Abnormal Hamiltonian Off the Singular Locus -/

/-- Control-free reduced abnormal Hamiltonian
`H̃_a(q, p) = ⟪p, F₁(q)⟫ ⟪p, F₅(q)⟫ - ⟪p, F₂(q)⟫ ⟪p, F₄(q)⟫` (Proposition 3.9). -/
@[expose] noncomputable def reducedAbnormalHamiltonian (q p : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  inner ℝ p (copepodF1 q) * inner ℝ p (copepodF5 q) -
    inner ℝ p (copepodF2 q) * inner ℝ p (copepodF4 q)

/-- Definitional unfolding of `reducedAbnormalHamiltonian`. -/
theorem reducedAbnormalHamiltonian_def (q p : EuclideanSpace ℝ (Fin 5)) :
    reducedAbnormalHamiltonian q p =
      inner ℝ p (copepodF1 q) * inner ℝ p (copepodF5 q) -
        inner ℝ p (copepodF2 q) * inner ℝ p (copepodF4 q) :=
  rfl

/-- Evaluation lemma for `reducedAbnormalHamiltonian`. -/
@[simp]
theorem reducedAbnormalHamiltonian_apply (q p : EuclideanSpace ℝ (Fin 5)) :
    reducedAbnormalHamiltonian q p =
      inner ℝ p (copepodF1 q) * inner ℝ p (copepodF5 q) -
        inner ℝ p (copepodF2 q) * inner ℝ p (copepodF4 q) :=
  rfl

/-- Off the singular locus `S = S₁ ∪ S₂`, any nonzero covector `p` orthogonal to
`F₁(q), F₂(q), F₃(q)` cannot be orthogonal to both `F₄(q)` and `F₅(q)` (Proposition 3.9). -/
theorem off_singular_exists_nonzero_F4_or_F5 {q p : EuclideanSpace ℝ (Fin 5)}
    (hp : p ≠ 0)
    (hS : Real.sin ((q 3 - q 4) / 2) ≠ 0 ∧ Real.cos ((q 3 - q 4) / 2) ^ 2 ≠ 1 / 5)
    (h1 : inner ℝ p (copepodF1 q) = 0)
    (h2 : inner ℝ p (copepodF2 q) = 0)
    (h3 : inner ℝ p (copepodF3 q) = 0) :
    inner ℝ p (copepodF4 q) ≠ 0 ∨ inner ℝ p (copepodF5 q) ≠ 0 := by
  by_contra hboth
  push Not at hboth
  let A : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i j : Fin 5 ↦
      (![copepodF1 q, copepodF2 q, copepodF3 q, copepodF4 q, copepodF5 q] j) i
  let w : Fin 5 → ℝ := fun i ↦ p i
  have hmul : A.transpose.mulVec w = 0 := by
    ext j
    simp only [A, w, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
      Fin.sum_univ_five, Matrix.of_apply]
    fin_cases j
    · change (copepodF1 q) 0 * p 0 + (copepodF1 q) 1 * p 1 + (copepodF1 q) 2 * p 2 +
          (copepodF1 q) 3 * p 3 + (copepodF1 q) 4 * p 4 = 0
      rw [inner_euclidean5_eq_sum, Fin.sum_univ_five] at h1; linear_combination h1
    · change (copepodF2 q) 0 * p 0 + (copepodF2 q) 1 * p 1 + (copepodF2 q) 2 * p 2 +
          (copepodF2 q) 3 * p 3 + (copepodF2 q) 4 * p 4 = 0
      rw [inner_euclidean5_eq_sum, Fin.sum_univ_five] at h2; linear_combination h2
    · change (copepodF3 q) 0 * p 0 + (copepodF3 q) 1 * p 1 + (copepodF3 q) 2 * p 2 +
          (copepodF3 q) 3 * p 3 + (copepodF3 q) 4 * p 4 = 0
      rw [inner_euclidean5_eq_sum, Fin.sum_univ_five] at h3; linear_combination h3
    · change (copepodF4 q) 0 * p 0 + (copepodF4 q) 1 * p 1 + (copepodF4 q) 2 * p 2 +
          (copepodF4 q) 3 * p 3 + (copepodF4 q) 4 * p 4 = 0
      have h4 := hboth.1
      rw [inner_euclidean5_eq_sum, Fin.sum_univ_five] at h4; linear_combination h4
    · change (copepodF5 q) 0 * p 0 + (copepodF5 q) 1 * p 1 + (copepodF5 q) 2 * p 2 +
          (copepodF5 q) 3 * p 3 + (copepodF5 q) 4 * p 4 = 0
      have h5 := hboth.2
      rw [inner_euclidean5_eq_sum, Fin.sum_univ_five] at h5; linear_combination h5
  have hdet_ne : A.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    intro hdet0
    rcases (frameDet5_F1_F2_F3_F4_F5_eq_zero_iff q).mp hdet0 with hS2 | hS1
    · exact hS.1 hS2
    · exact hS.2 hS1
  have hw0 : w = 0 := by
    have hadj := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M.mulVec w)
      (Matrix.adjugate_mul A.transpose)
    rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hadj
    exact (smul_eq_zero.mp hadj.symm).resolve_left hdet_ne
  exact hp (state5_ext (congrFun hw0 0) (congrFun hw0 1) (congrFun hw0 2)
    (congrFun hw0 3) (congrFun hw0 4))

private lemma reducedAbnormalHamiltonian_fderiv_q
    {q p : EuclideanSpace ℝ (Fin 5)}
    (h1 : inner ℝ p (copepodF1 q) = 0) (h2 : inner ℝ p (copepodF2 q) = 0) (i : Fin 5) :
    fderiv ℝ (fun q' ↦ reducedAbnormalHamiltonian q' p) q (EuclideanSpace.single i 1) =
      inner ℝ p (fderiv ℝ copepodF1 q (EuclideanSpace.single i 1)) * inner ℝ p (copepodF5 q) -
        inner ℝ p (fderiv ℝ copepodF2 q (EuclideanSpace.single i 1)) * inner ℝ p (copepodF4 q) := by
  let L := innerSL ℝ p
  have hf1 : HasFDerivAt (fun q' ↦ inner ℝ p (copepodF1 q'))
      (L.comp (fderiv ℝ copepodF1 q)) q :=
    L.hasFDerivAt.comp _ (contDiff_copepodF1.differentiable (by simp) q).hasFDerivAt
  have hf2 : HasFDerivAt (fun q' ↦ inner ℝ p (copepodF2 q'))
      (L.comp (fderiv ℝ copepodF2 q)) q :=
    L.hasFDerivAt.comp _ (contDiff_copepodF2.differentiable (by simp) q).hasFDerivAt
  have hf4 : HasFDerivAt (fun q' ↦ inner ℝ p (copepodF4 q'))
      (L.comp (fderiv ℝ copepodF4 q)) q :=
    L.hasFDerivAt.comp _ (differentiableAt_copepodF4 q).hasFDerivAt
  have hf5 : HasFDerivAt (fun q' ↦ inner ℝ p (copepodF5 q'))
      (L.comp (fderiv ℝ copepodF5 q)) q :=
    L.hasFDerivAt.comp _ (differentiableAt_copepodF5 q).hasFDerivAt
  have hred_q := (hf1.mul hf5).sub (hf2.mul hf4)
  have hfun_q : (fun q' ↦ reducedAbnormalHamiltonian q' p) =
      ((fun q' ↦ inner ℝ p (copepodF1 q')) * fun q' ↦ inner ℝ p (copepodF5 q')) -
        (fun q' ↦ inner ℝ p (copepodF2 q')) * fun q' ↦ inner ℝ p (copepodF4 q') := by
    ext q'; simp only [Pi.sub_apply, Pi.mul_apply, reducedAbnormalHamiltonian_apply]
  rw [hfun_q, hred_q.fderiv]
  simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply, smul_eq_mul, L,
    h1, h2]
  ring

private lemma reducedAbnormalHamiltonian_fderiv_p
    {q p : EuclideanSpace ℝ (Fin 5)}
    (h1 : inner ℝ p (copepodF1 q) = 0) (h2 : inner ℝ p (copepodF2 q) = 0)
    (w : EuclideanSpace ℝ (Fin 5)) :
    fderiv ℝ (fun p' ↦ reducedAbnormalHamiltonian q p') p w =
      inner ℝ w (inner ℝ p (copepodF5 q) • copepodF1 q -
        inner ℝ p (copepodF4 q) • copepodF2 q) := by
  have hg1 : HasFDerivAt (fun p' ↦ inner ℝ p' (copepodF1 q))
      (innerSL ℝ (copepodF1 q)) p := by
    have h : (fun p' ↦ inner ℝ p' (copepodF1 q)) =
        fun p' ↦ inner ℝ (copepodF1 q) p' := funext fun p' ↦ real_inner_comm _ _
    rw [h]; exact (innerSL ℝ (copepodF1 q)).hasFDerivAt
  have hg2 : HasFDerivAt (fun p' ↦ inner ℝ p' (copepodF2 q))
      (innerSL ℝ (copepodF2 q)) p := by
    have h : (fun p' ↦ inner ℝ p' (copepodF2 q)) =
        fun p' ↦ inner ℝ (copepodF2 q) p' := funext fun p' ↦ real_inner_comm _ _
    rw [h]; exact (innerSL ℝ (copepodF2 q)).hasFDerivAt
  have hg4 : HasFDerivAt (fun p' ↦ inner ℝ p' (copepodF4 q))
      (innerSL ℝ (copepodF4 q)) p := by
    have h : (fun p' ↦ inner ℝ p' (copepodF4 q)) =
        fun p' ↦ inner ℝ (copepodF4 q) p' := funext fun p' ↦ real_inner_comm _ _
    rw [h]; exact (innerSL ℝ (copepodF4 q)).hasFDerivAt
  have hg5 : HasFDerivAt (fun p' ↦ inner ℝ p' (copepodF5 q))
      (innerSL ℝ (copepodF5 q)) p := by
    have h : (fun p' ↦ inner ℝ p' (copepodF5 q)) =
        fun p' ↦ inner ℝ (copepodF5 q) p' := funext fun p' ↦ real_inner_comm _ _
    rw [h]; exact (innerSL ℝ (copepodF5 q)).hasFDerivAt
  have hred_p := (hg1.mul hg5).sub (hg2.mul hg4)
  have hfun_p : (fun p' ↦ reducedAbnormalHamiltonian q p') =
      ((fun p' ↦ inner ℝ p' (copepodF1 q)) * fun p' ↦ inner ℝ p' (copepodF5 q)) -
        (fun p' ↦ inner ℝ p' (copepodF2 q)) * fun p' ↦ inner ℝ p' (copepodF4 q) := by
    ext p'; simp only [Pi.sub_apply, Pi.mul_apply, reducedAbnormalHamiltonian_apply]
  rw [hfun_p, hred_p.fderiv]
  simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul, inner_sub_right, inner_smul_right, h1, h2]
  rw [real_inner_comm (copepodF1 q) w, real_inner_comm (copepodF2 q) w]
  ring

/-- **Proposition 3.9 (`reducedAbnormalHamiltonian` off `S`, `⟪p, F₄⟫ ≠ 0` case)**: along an
abnormal extremal `(q, p, u)` at any point `t ∈ s` where `⟪p(t), F₄(q(t))⟫ ≠ 0`, the control ratio
satisfies `u₁(t) ⟪p(t), F₄(q(t))⟫ = -u₂(t) ⟪p(t), F₅(q(t))⟫` (equivalently
`u₁(t) = -u₂(t) ⟪p(t), F₅(q(t))⟫ / ⟪p(t), F₄(q(t))⟫`), and scaling the Hamiltonian vector field
of `H_a` by `⟪p(t), F₄(q(t))⟫` matches `-u₂(t)` times the Hamiltonian vector field of
`reducedAbnormalHamiltonian` in both state (`q̇`) and costate (`ṗ`) components. -/
theorem off_singular_abnormal_reduced_hamiltonian
    {q p : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hext : IsAbnormalExtremalOn q p u s) (ht : t ∈ s)
    (hF4 : inner ℝ (p t) (copepodF4 (q t)) ≠ 0) :
    (u t).1 * inner ℝ (p t) (copepodF4 (q t)) = -(u t).2 * inner ℝ (p t) (copepodF5 (q t)) ∧
      (u t).1 = -(u t).2 *
        (inner ℝ (p t) (copepodF5 (q t)) / inner ℝ (p t) (copepodF4 (q t))) ∧
      inner ℝ (p t) (copepodF4 (q t)) •
          ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)) =
        (-(u t).2) •
          (inner ℝ (p t) (copepodF5 (q t)) • copepodF1 (q t) -
            inner ℝ (p t) (copepodF4 (q t)) • copepodF2 (q t)) ∧
      (∀ i : Fin 5,
        inner ℝ (p t) (copepodF4 (q t)) *
            (-((u t).1 * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
                (u t).2 * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)))) =
          (-(u t).2) *
            (-fderiv ℝ (fun q' ↦ reducedAbnormalHamiltonian q' (p t)) (q t)
              (EuclideanSpace.single i 1))) ∧
      (∀ w : EuclideanSpace ℝ (Fin 5),
        fderiv ℝ (fun p' ↦ reducedAbnormalHamiltonian (q t) p') (p t) w =
          inner ℝ w
            (inner ℝ (p t) (copepodF5 (q t)) • copepodF1 (q t) -
              inner ℝ (p t) (copepodF4 (q t)) • copepodF2 (q t))) := by
  obtain ⟨_, _, _, h1, h2, _, h45⟩ := hext t ht
  have hratio :
      (u t).1 * inner ℝ (p t) (copepodF4 (q t)) = -(u t).2 * inner ℝ (p t) (copepodF5 (q t)) := by
    linarith
  have hdiv :
      (u t).1 = -(u t).2 *
        (inner ℝ (p t) (copepodF5 (q t)) / inner ℝ (p t) (copepodF4 (q t))) := by
    rw [← mul_div_assoc, eq_div_iff hF4]; exact hratio
  have hq_scaled :
      inner ℝ (p t) (copepodF4 (q t)) •
          ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)) =
        (-(u t).2) •
          (inner ℝ (p t) (copepodF5 (q t)) • copepodF1 (q t) -
            inner ℝ (p t) (copepodF4 (q t)) • copepodF2 (q t)) := by
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (copepodF1 (q t) i) * hratio
  have hp_scaled :
      ∀ i : Fin 5,
        inner ℝ (p t) (copepodF4 (q t)) *
            (-((u t).1 * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
                (u t).2 * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)))) =
          (-(u t).2) *
            (-fderiv ℝ (fun q' ↦ reducedAbnormalHamiltonian q' (p t)) (q t)
              (EuclideanSpace.single i 1)) := by
    intro i
    rw [reducedAbnormalHamiltonian_fderiv_q h1 h2 i]
    calc
      inner ℝ (p t) (copepodF4 (q t)) *
          (-((u t).1 * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
              (u t).2 * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)))) =
        -((u t).1 * inner ℝ (p t) (copepodF4 (q t)) *
            inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
          (u t).2 * inner ℝ (p t) (copepodF4 (q t)) *
            inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1))) := by ring
      _ = (-(u t).2) *
          (-(inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) *
              inner ℝ (p t) (copepodF5 (q t)) -
            inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)) *
              inner ℝ (p t) (copepodF4 (q t)))) := by rw [hratio]; ring
  exact ⟨hratio, hdiv, hq_scaled, hp_scaled, reducedAbnormalHamiltonian_fderiv_p h1 h2⟩

/-- **Proposition 3.9 (`reducedAbnormalHamiltonian` off `S`, `⟪p, F₅⟫ ≠ 0` case)**: along an
abnormal extremal `(q, p, u)` at any point `t ∈ s` where `⟪p(t), F₅(q(t))⟫ ≠ 0`,
`u₂(t) = -u₁(t) ⟪p(t), F₄(q(t))⟫ / ⟪p(t), F₅(q(t))⟫` and scaling the Hamiltonian vector field
of `H_a` by `⟪p(t), F₅(q(t))⟫` matches `u₁(t)` times the Hamiltonian vector field of
`reducedAbnormalHamiltonian`. -/
theorem off_singular_abnormal_reduced_hamiltonian_of_F5
    {q p : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hext : IsAbnormalExtremalOn q p u s) (ht : t ∈ s)
    (hF5 : inner ℝ (p t) (copepodF5 (q t)) ≠ 0) :
    (u t).2 * inner ℝ (p t) (copepodF5 (q t)) = -(u t).1 * inner ℝ (p t) (copepodF4 (q t)) ∧
      (u t).2 = -(u t).1 *
        (inner ℝ (p t) (copepodF4 (q t)) / inner ℝ (p t) (copepodF5 (q t))) ∧
      inner ℝ (p t) (copepodF5 (q t)) •
          ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)) =
        (u t).1 •
          (inner ℝ (p t) (copepodF5 (q t)) • copepodF1 (q t) -
            inner ℝ (p t) (copepodF4 (q t)) • copepodF2 (q t)) ∧
      (∀ i : Fin 5,
        inner ℝ (p t) (copepodF5 (q t)) *
            (-((u t).1 * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
                (u t).2 * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)))) =
          (u t).1 *
            (-fderiv ℝ (fun q' ↦ reducedAbnormalHamiltonian q' (p t)) (q t)
              (EuclideanSpace.single i 1))) ∧
      (∀ w : EuclideanSpace ℝ (Fin 5),
        fderiv ℝ (fun p' ↦ reducedAbnormalHamiltonian (q t) p') (p t) w =
          inner ℝ w
            (inner ℝ (p t) (copepodF5 (q t)) • copepodF1 (q t) -
              inner ℝ (p t) (copepodF4 (q t)) • copepodF2 (q t))) := by
  obtain ⟨_, _, _, h1, h2, _, h45⟩ := hext t ht
  have hratio :
      (u t).2 * inner ℝ (p t) (copepodF5 (q t)) = -(u t).1 * inner ℝ (p t) (copepodF4 (q t)) := by
    linarith
  have hdiv :
      (u t).2 = -(u t).1 *
        (inner ℝ (p t) (copepodF4 (q t)) / inner ℝ (p t) (copepodF5 (q t))) := by
    rw [← mul_div_assoc, eq_div_iff hF5]; exact hratio
  have hq_scaled :
      inner ℝ (p t) (copepodF5 (q t)) •
          ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)) =
        (u t).1 •
          (inner ℝ (p t) (copepodF5 (q t)) • copepodF1 (q t) -
            inner ℝ (p t) (copepodF4 (q t)) • copepodF2 (q t)) := by
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (copepodF2 (q t) i) * hratio
  have hp_scaled :
      ∀ i : Fin 5,
        inner ℝ (p t) (copepodF5 (q t)) *
            (-((u t).1 * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
                (u t).2 * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)))) =
          (u t).1 *
            (-fderiv ℝ (fun q' ↦ reducedAbnormalHamiltonian q' (p t)) (q t)
              (EuclideanSpace.single i 1)) := by
    intro i
    rw [reducedAbnormalHamiltonian_fderiv_q h1 h2 i]
    calc
      inner ℝ (p t) (copepodF5 (q t)) *
          (-((u t).1 * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
              (u t).2 * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)))) =
        -((u t).1 * inner ℝ (p t) (copepodF5 (q t)) *
            inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
          (u t).2 * inner ℝ (p t) (copepodF5 (q t)) *
            inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1))) := by ring
      _ = (u t).1 *
          (-(inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) *
              inner ℝ (p t) (copepodF5 (q t)) -
            inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)) *
              inner ℝ (p t) (copepodF4 (q t)))) := by rw [hratio]; ring
  exact ⟨hratio, hdiv, hq_scaled, hp_scaled, reducedAbnormalHamiltonian_fderiv_p h1 h2⟩

/-- **Proposition 3.9 (Combined reduced Hamiltonian off `S`)**: at any point `t ∈ s` along an
abnormal extremal `(q, p, u)` with `q(t) ∉ S`, there exists a nonzero scalar `α` and a multiplier
`β` such that `(α • q̇(t), α • ṗ(t)) = β • (∂H̃_a/∂p, -∂H̃_a/∂q)`. -/
theorem off_singular_abnormal_reduced_hamiltonian_exists_scaling
    {q p : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hext : IsAbnormalExtremalOn q p u s) (ht : t ∈ s)
    (hS : Real.sin ((q t 3 - q t 4) / 2) ≠ 0 ∧ Real.cos ((q t 3 - q t 4) / 2) ^ 2 ≠ 1 / 5) :
    ∃ α β : ℝ, α ≠ 0 ∧
      α • ((u t).1 • copepodF1 (q t) + (u t).2 • copepodF2 (q t)) =
        β • (inner ℝ (p t) (copepodF5 (q t)) • copepodF1 (q t) -
          inner ℝ (p t) (copepodF4 (q t)) • copepodF2 (q t)) ∧
      (∀ i : Fin 5,
        α * (-((u t).1 * inner ℝ (p t) (fderiv ℝ copepodF1 (q t) (EuclideanSpace.single i 1)) +
            (u t).2 * inner ℝ (p t) (fderiv ℝ copepodF2 (q t) (EuclideanSpace.single i 1)))) =
          β * (-fderiv ℝ (fun q' ↦ reducedAbnormalHamiltonian q' (p t)) (q t)
            (EuclideanSpace.single i 1))) := by
  obtain ⟨hp0, _, _, h1, h2, h3, _⟩ := hext t ht
  rcases off_singular_exists_nonzero_F4_or_F5 hp0 hS h1 h2 h3 with hF4 | hF5
  · obtain ⟨_, _, hq_s, hp_s, _⟩ := off_singular_abnormal_reduced_hamiltonian hext ht hF4
    exact ⟨inner ℝ (p t) (copepodF4 (q t)), -(u t).2, hF4, hq_s, hp_s⟩
  · obtain ⟨_, _, hq_s, hp_s, _⟩ := off_singular_abnormal_reduced_hamiltonian_of_F5 hext ht hF5
    exact ⟨inner ℝ (p t) (copepodF5 (q t)), (u t).1, hF5, hq_s, hp_s⟩

/-- **Proposition 3.9 (Converse, solutions to Hamilton's equations for `H̃_a`)**: any solution
`(q, p)` of Hamilton's equations `q̇ = ∂H̃_a/∂p`, `ṗ = -∂H̃_a/∂q` for
`reducedAbnormalHamiltonian` on `s` satisfying `p ≠ 0` and the abnormal orthogonality constraints
`⟪p, F₁⟫ = ⟪p, F₂⟫ = ⟪p, F₃⟫ = 0` is an abnormal extremal with controls
`u(t) = (⟪p(t), F₅(q(t))⟫, -⟪p(t), F₄(q(t))⟫)`. -/
theorem abnormalExtremal_of_reducedAbnormalHamiltonian
    {q p : ℝ → EuclideanSpace ℝ (Fin 5)} {s : Set ℝ}
    (hp_ne : ∀ t ∈ s, p t ≠ 0)
    (h123 : ∀ t ∈ s,
      inner ℝ (p t) (copepodF1 (q t)) = 0 ∧
      inner ℝ (p t) (copepodF2 (q t)) = 0 ∧
      inner ℝ (p t) (copepodF3 (q t)) = 0)
    (hq_ham : ∀ t ∈ s,
      HasDerivAt q
        (inner ℝ (p t) (copepodF5 (q t)) • copepodF1 (q t) -
          inner ℝ (p t) (copepodF4 (q t)) • copepodF2 (q t)) t)
    (hp_ham : ∀ t ∈ s, ∀ i : Fin 5,
      HasDerivAt (fun τ ↦ p τ i)
        (-fderiv ℝ (fun q' ↦ reducedAbnormalHamiltonian q' (p t)) (q t)
          (EuclideanSpace.single i 1)) t) :
    IsAbnormalExtremalOn q p
      (fun t ↦ (inner ℝ (p t) (copepodF5 (q t)), -inner ℝ (p t) (copepodF4 (q t)))) s := by
  intro t ht
  obtain ⟨h1, h2, h3⟩ := h123 t ht
  refine ⟨hp_ne t ht, ?_, ?_, h1, h2, h3, ?_⟩
  · convert hq_ham t ht using 2
    rw [sub_eq_add_neg, neg_smul]
  · intro i
    convert hp_ham t ht i using 2
    rw [reducedAbnormalHamiltonian_fderiv_q h1 h2 i]
    ring
  · dsimp only; ring

end

end Papers.arxiv_2104_09610
