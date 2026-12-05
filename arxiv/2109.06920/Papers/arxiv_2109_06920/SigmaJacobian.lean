module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Altavilla, Samuele Mongodi, "Slice
   regular functions as covering maps and global $\star$-roots", arXiv:2109.06920,
   https://arxiv.org/abs/2109.06920, DOI: https://doi.org/10.1007/s12220-022-00945-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.IsLocalHomeomorph
public import Papers.arxiv_2109_06920.PowerPolynomials

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Papers.arxiv_2109_06920.CoveringHelpers

/-!
# Complex Smoothness and Jacobian Determinant of the Power Map $\sigma_k$

Section 4 (`\label{secpower}`, Lemma `\label{lmm_jacobianpower}`, lines 681--760) of
A. Altavilla and S. Mongodi, *Slice regular functions as covering maps and global $\star$-roots*
(`arXiv:2109.06920`): complex analyticity (`ContDiff ℂ ⊤`) of `sigmaMap k`, the repaired complex
Jacobian determinant identity
$$\det D\sigma_k(z) = k^2 (N(z)^2)^{k - 1} [p_1^{k-1}(z_0, \underline{z}^2)]^2,$$
and the resulting characterization of `ContinuousLinearMap.IsInvertible (fderiv ℂ (sigmaMap k) z)`
and local homeomorphism on the non-critical locus.

## Main declarations

* `Papers.«arxiv-2109.06920».contDiff_sigmaMap`,
  `Papers.«arxiv-2109.06920».differentiable_sigmaMap`: complex smoothness and differentiability of
  `sigmaMap k : (Fin 4 → ℂ) → (Fin 4 → ℂ)`.
* `Papers.«arxiv-2109.06920».det_fderiv_sigmaMap`: repaired Lemma 4.1 giving the exact complex
  Jacobian determinant formula $\det D\sigma_k(z) = k^2 (N(z)^2)^{k - 1}
  [p_1^{k-1}(z_0, \underline{z}^2)]^2$.
* `Papers.«arxiv-2109.06920».isInvertible_fderiv_sigmaMap_iff`,
  `Papers.«arxiv-2109.06920».isInvertible_fderiv_sigmaMap_iff_of_two_le`,
  `Papers.«arxiv-2109.06920».isLocalHomeomorphOn_sigmaMap`: invertibility criteria for
  $D\sigma_k(z)$ and local homeomorphism on the non-singular locus.

## Source correspondence

`main.tex` (Section 4, Lemma `\label{lmm_jacobianpower}`,
lines 681--760).

## Formalization notes

In `\label{lmm_jacobianpower}` (`main.tex` lines 683 and 755), the stated formula writes
$D\sigma_k(z) = k^2 N(z)^2 [p_1^{k-1}(z_0, \underline{z}^2)]^2$, omitting the exponent $(k - 1)$
on $N(z)^2$ (note line 754 of `main.tex` derives the homogeneous factor $N(z)^{2(k-1)}$
before dropping the exponent on line 755). `det_fderiv_sigmaMap` formalizes the corrected
formula $k^2 (N(z)^2)^{k - 1} [p_1^{k-1}(z_0, \underline{z}^2)]^2$.
-/

@[expose] public section

namespace Papers.arxiv_2109_06920

section Jacobian

private lemma contDiff_p01Poly (k : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℂ n (fun p : ℂ × ℂ ↦ p0Poly k p.1 p.2) ∧
      ContDiff ℂ n (fun p : ℂ × ℂ ↦ p1Poly k p.1 p.2) := by
  induction k with
  | zero => exact ⟨contDiff_const, contDiff_const⟩
  | succ k ih =>
    constructor
    · simp only [p0Poly_succ]
      exact (contDiff_fst.mul ih.1).sub (contDiff_snd.mul ih.2)
    · simp only [p1Poly_succ]
      exact ih.1.add (contDiff_fst.mul ih.2)

/-- For every `k : ℕ`, the coordinate power map `sigmaMap k` is complex analytic (`ContDiff ℂ ⊤`).
-/
@[fun_prop]
theorem contDiff_sigmaMap (k : ℕ) : ContDiff ℂ (⊤ : WithTop ℕ∞) (sigmaMap k) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hc0 : ContDiff ℂ (⊤ : WithTop ℕ∞) (fun z : Fin 4 → ℂ ↦ z 0) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 0).contDiff
  have hc1 : ContDiff ℂ (⊤ : WithTop ℕ∞) (fun z : Fin 4 → ℂ ↦ z 1) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 1).contDiff
  have hc2 : ContDiff ℂ (⊤ : WithTop ℕ∞) (fun z : Fin 4 → ℂ ↦ z 2) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 2).contDiff
  have hc3 : ContDiff ℂ (⊤ : WithTop ℕ∞) (fun z : Fin 4 → ℂ ↦ z 3) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 3).contDiff
  have hvec : ContDiff ℂ (⊤ : WithTop ℕ∞) vecSq := by
    change ContDiff ℂ (⊤ : WithTop ℕ∞) (fun z : Fin 4 → ℂ ↦ z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)
    exact ((hc1.pow 2).add (hc2.pow 2)).add (hc3.pow 2)
  have hp : ContDiff ℂ (⊤ : WithTop ℕ∞) (fun z : Fin 4 → ℂ ↦ (z 0, vecSq z)) :=
    hc0.prodMk hvec
  have hp0 : ContDiff ℂ (⊤ : WithTop ℕ∞) (fun z : Fin 4 → ℂ ↦ p0Poly k (z 0) (vecSq z)) :=
    (contDiff_p01Poly k ⊤).1.comp hp
  have hp1 : ContDiff ℂ (⊤ : WithTop ℕ∞) (fun z : Fin 4 → ℂ ↦ p1Poly k (z 0) (vecSq z)) :=
    (contDiff_p01Poly k ⊤).2.comp hp
  fin_cases i
  · exact hp0
  · exact hc1.mul hp1
  · exact hc2.mul hp1
  · exact hc3.mul hp1

/-- For every `k : ℕ`, `sigmaMap k` is complex differentiable on `Fin 4 → ℂ`. -/
@[fun_prop]
theorem differentiable_sigmaMap (k : ℕ) : Differentiable ℂ (sigmaMap k) :=
  (contDiff_sigmaMap k).differentiable (by simp)

private def dP0ds : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 0
  | k + 1, x, s => x * dP0ds k x s - (p1Poly k x s + s * dP1ds k x s)
where
  dP1ds : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 0
  | k + 1, x, s => dP0ds k x s + x * dP1ds k x s

private lemma hasDerivAt_p01_x (k : ℕ) (x s : ℂ) :
    (1 ≤ k → HasDerivAt (fun t ↦ p0Poly k t s) ((k : ℂ) * p0Poly (k - 1) x s) x) ∧
      (1 ≤ k → HasDerivAt (fun t ↦ p1Poly k t s) ((k : ℂ) * p1Poly (k - 1) x s) x) := by
  have hid : HasDerivAt (fun t : ℂ ↦ t) 1 x := hasDerivAt_id x
  induction k with
  | zero => exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · constructor <;> intro _
      · simpa using hid
      · simpa using hasDerivAt_const x (1 : ℂ)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      obtain ⟨ih0, ih1⟩ := ih
      have hd0 := ih0 hk1
      have hd1 := ih1 hk1
      constructor <;> intro _
      · simp only [p0Poly_succ]
        have h := (hid.mul hd0).sub (hd1.const_mul s)
        refine h.congr_deriv ?_
        simp only [one_mul, Nat.add_sub_cancel]
        have hrec := p0Poly_succ (k - 1) x s
        rw [Nat.sub_add_cancel hk1] at hrec
        rw [hrec]
        push_cast
        ring
      · simp only [p1Poly_succ]
        have h := hd0.add (hid.mul hd1)
        refine h.congr_deriv ?_
        simp only [one_mul, Nat.add_sub_cancel]
        have hrec := p1Poly_succ (k - 1) x s
        rw [Nat.sub_add_cancel hk1] at hrec
        rw [hrec]
        push_cast
        ring

private lemma hasDerivAt_p01_s (k : ℕ) (x s : ℂ) :
    HasDerivAt (fun t ↦ p0Poly k x t) (dP0ds k x s) s ∧
      HasDerivAt (fun t ↦ p1Poly k x t) (dP0ds.dP1ds k x s) s := by
  have hid : HasDerivAt (fun t : ℂ ↦ t) 1 s := hasDerivAt_id s
  induction k with
  | zero => exact ⟨hasDerivAt_const s (1 : ℂ), hasDerivAt_const s (0 : ℂ)⟩
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    constructor
    · simp only [p0Poly_succ, dP0ds]
      have h := (ih0.const_mul x).sub (hid.mul ih1)
      refine h.congr_deriv ?_
      simp only [one_mul]
    · simp only [p1Poly_succ, dP0ds.dP1ds]
      exact ih0.add (ih1.const_mul x)

private lemma dP01ds_relations (k : ℕ) (x s : ℂ) :
    (1 ≤ k → 2 * dP0ds k x s = -(k : ℂ) * p1Poly (k - 1) x s) ∧
      (1 ≤ k → p1Poly k x s + 2 * s * dP0ds.dP1ds k x s = (k : ℂ) * p0Poly (k - 1) x s) := by
  induction k with
  | zero => exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · constructor <;> intro _ <;> simp [dP0ds, dP0ds.dP1ds]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      obtain ⟨ih0, ih1⟩ := ih
      have h0 := ih0 hk1
      have h1 := ih1 hk1
      have hp0 := p0Poly_succ (k - 1) x s
      have hp1 := p1Poly_succ (k - 1) x s
      rw [Nat.sub_add_cancel hk1] at hp0 hp1
      constructor <;> intro _
      · rw [dP0ds, Nat.add_sub_cancel]
        push_cast
        linear_combination x * h0 - h1 + (k : ℂ) * hp1
      · rw [p1Poly_succ, dP0ds.dP1ds, Nat.add_sub_cancel]
        push_cast
        linear_combination s * h0 + x * h1 - (k : ℂ) * hp0

private lemma det_four_by_four_block (A B Q C z₁ z₂ z₃ : ℂ) :
    Matrix.det (Matrix.of (fun i j : Fin 4 ↦
      if i = 0 then
        if j = 0 then A else if j = 1 then B * z₁ else if j = 2 then B * z₂ else B * z₃
      else if i = 1 then
        if j = 0 then -B * z₁ else
          if j = 1 then Q + C * z₁ * z₁ else if j = 2 then C * z₁ * z₂ else C * z₁ * z₃
      else if i = 2 then
        if j = 0 then -B * z₂ else
          if j = 1 then C * z₂ * z₁ else if j = 2 then Q + C * z₂ * z₂ else C * z₂ * z₃
      else
        if j = 0 then -B * z₃ else
          if j = 1 then C * z₃ * z₁ else if j = 2 then C * z₃ * z₂ else Q + C * z₃ * z₃)) =
      Q ^ 2 * (A * (Q + (z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2) * C) + (z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2) * B ^ 2) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
    neg_mul, Fin.val_two, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove_zero]
  norm_num [Fin.succAbove]
  ring

private lemma hasFDerivAt_prod_of_partials {f : ℂ × ℂ → ℂ} {a b fx fs : ℂ}
    (hf : DifferentiableAt ℂ f (a, b))
    (hx : HasDerivAt (fun t ↦ f (t, b)) fx a)
    (hs : HasDerivAt (fun t ↦ f (a, t)) fs b) :
    HasFDerivAt f (fx • ContinuousLinearMap.fst ℂ ℂ ℂ + fs • ContinuousLinearMap.snd ℂ ℂ ℂ)
      (a, b) := by
  have hderiv := hf.hasFDerivAt
  have h1 : HasFDerivAt (fun t : ℂ ↦ (t, b))
      ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) a :=
    (hasFDerivAt_id (𝕜 := ℂ) a).prodMk (hasFDerivAt_const (𝕜 := ℂ) b a)
  have h2 : HasFDerivAt (fun t : ℂ ↦ (a, t))
      ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) b :=
    (hasFDerivAt_const (𝕜 := ℂ) a b).prodMk (hasFDerivAt_id (𝕜 := ℂ) b)
  have hfst : fderiv ℂ f (a, b) (1, 0) = fx := by
    have hu := (hderiv.comp a h1).hasDerivAt.unique hx
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using hu
  have hsnd : fderiv ℂ f (a, b) (0, 1) = fs := by
    have hu := (hderiv.comp b h2).hasDerivAt.unique hs
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using hu
  refine hderiv.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨v1, v2⟩
  have hv : (v1, v2) = v1 • ((1 : ℂ), (0 : ℂ)) + v2 • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, hfst, hsnd, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

private lemma hasFDerivAt_comp_p01 (k : ℕ) (z : Fin 4 → ℂ) :
    HasFDerivAt (fun w : Fin 4 → ℂ ↦ p0Poly k (w 0) (vecSq w))
      ((if 1 ≤ k then (k : ℂ) * p0Poly (k - 1) (z 0) (vecSq z) else 0) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 0 +
        (2 * dP0ds k (z 0) (vecSq z)) •
          (z 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 1 +
            z 2 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 2 +
            z 3 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 3)) z ∧
      HasFDerivAt (fun w : Fin 4 → ℂ ↦ p1Poly k (w 0) (vecSq w))
        ((if 1 ≤ k then (k : ℂ) * p1Poly (k - 1) (z 0) (vecSq z) else 0) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 0 +
          (2 * dP0ds.dP1ds k (z 0) (vecSq z)) •
            (z 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 1 +
              z 2 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 2 +
              z 3 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 3)) z := by
  have hvec : HasFDerivAt vecSq
      ((2 * z 1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 1 +
        (2 * z 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 2 +
        (2 * z 3) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 3) z := by
    have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 1).hasFDerivAt
      (x := z)).pow 2
    have h2 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 2).hasFDerivAt
      (x := z)).pow 2
    have h3 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 3).hasFDerivAt
      (x := z)).pow 2
    change HasFDerivAt (fun w : Fin 4 → ℂ ↦ w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) _ z
    refine ((h1.add h2).add h3).congr_fderiv ?_
    ext v
    simp [mul_comm (2 : ℂ), mul_assoc]
  have hp0 : HasFDerivAt (fun p : ℂ × ℂ ↦ p0Poly k p.1 p.2)
      ((if 1 ≤ k then (k : ℂ) * p0Poly (k - 1) (z 0) (vecSq z) else 0) •
          ContinuousLinearMap.fst ℂ ℂ ℂ +
        dP0ds k (z 0) (vecSq z) • ContinuousLinearMap.snd ℂ ℂ ℂ) (z 0, vecSq z) := by
    rcases eq_or_ne k 0 with rfl | hk
    · refine (hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) (z 0, vecSq z)).congr_fderiv ?_
      simp [dP0ds, zero_smul, add_zero]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hdiff0 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p0Poly k p.1 p.2) (z 0, vecSq z) :=
        ((contDiff_p01Poly k 1).1.differentiable (by simp)) (z 0, vecSq z)
      simpa only [hk1, ↓reduceIte] using hasFDerivAt_prod_of_partials hdiff0
        ((hasDerivAt_p01_x k (z 0) (vecSq z)).1 hk1)
        ((hasDerivAt_p01_s k (z 0) (vecSq z)).1)
  have hp1 : HasFDerivAt (fun p : ℂ × ℂ ↦ p1Poly k p.1 p.2)
      ((if 1 ≤ k then (k : ℂ) * p1Poly (k - 1) (z 0) (vecSq z) else 0) •
          ContinuousLinearMap.fst ℂ ℂ ℂ +
        dP0ds.dP1ds k (z 0) (vecSq z) • ContinuousLinearMap.snd ℂ ℂ ℂ) (z 0, vecSq z) := by
    rcases eq_or_ne k 0 with rfl | hk
    · refine (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (z 0, vecSq z)).congr_fderiv ?_
      simp [dP0ds.dP1ds, zero_smul, add_zero]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hdiff1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p1Poly k p.1 p.2) (z 0, vecSq z) :=
        ((contDiff_p01Poly k 1).2.differentiable (by simp)) (z 0, vecSq z)
      simpa only [hk1, ↓reduceIte] using hasFDerivAt_prod_of_partials hdiff1
        ((hasDerivAt_p01_x k (z 0) (vecSq z)).2 hk1)
        ((hasDerivAt_p01_s k (z 0) (vecSq z)).2)
  have hpair :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 0).hasFDerivAt
      (x := z)).prodMk hvec
  refine ⟨?_, ?_⟩
  · refine (hp0.comp z hpair).congr_fderiv ?_
    ext v
    split_ifs <;> simp [smul_eq_mul] <;> ring
  · refine (hp1.comp z hpair).congr_fderiv ?_
    ext v
    split_ifs <;> simp [smul_eq_mul] <;> ring

/-- **Complex Jacobian determinant of $\sigma_k$** (repaired Lemma 4.1): for `1 ≤ k` and every
`z : Fin 4 → ℂ`,
$$\det D\sigma_k(z) = k^2 (N(z)^2)^{k - 1} [p_1^{k-1}(z_0, \underline{z}^2)]^2.$$ -/
theorem det_fderiv_sigmaMap {k : ℕ} (hk : 1 ≤ k) (z : Fin 4 → ℂ) :
    LinearMap.det ((fderiv ℂ (sigmaMap k) z).toLinearMap) =
      (k : ℂ) ^ 2 * quadNormSq z ^ (k - 1) * p1Poly k (z 0) (vecSq z) ^ 2 := by
  let A : ℂ := (k : ℂ) * p0Poly (k - 1) (z 0) (vecSq z)
  let B : ℂ := -(k : ℂ) * p1Poly (k - 1) (z 0) (vecSq z)
  let Q : ℂ := p1Poly k (z 0) (vecSq z)
  let C : ℂ := 2 * dP0ds.dP1ds k (z 0) (vecSq z)
  have hB : 2 * dP0ds k (z 0) (vecSq z) = B := (dP01ds_relations k (z 0) (vecSq z)).1 hk
  have hQAC : Q + vecSq z * C = A := by
    have h := (dP01ds_relations k (z 0) (vecSq z)).2 hk
    dsimp only [Q, C, A]
    linear_combination h
  obtain ⟨hp0, hp1⟩ := hasFDerivAt_comp_p01 k z
  simp only [hk, ↓reduceIte, hB] at hp0 hp1
  let L0 : (Fin 4 → ℂ) →L[ℂ] ℂ :=
    A • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 0 +
      B • (z 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 1 +
        z 2 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 2 +
        z 3 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 3)
  let Lm (m : Fin 3) : (Fin 4 → ℂ) →L[ℂ] ℂ :=
    Q • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) m.succ +
      z m.succ • (((k : ℂ) * p1Poly (k - 1) (z 0) (vecSq z)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 0 +
        C • (z 1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 1 +
          z 2 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 2 +
          z 3 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) 3))
  let L : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ Fin.cases L0 Lm i
  have hL : HasFDerivAt (sigmaMap k) L z := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · exact hp0
    · refine (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 1).hasFDerivAt
        (x := z)).mul hp1).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      change z 1 * ((k : ℂ) * p1Poly (k - 1) (z 0) (vecSq z) * v 0 +
          2 * dP0ds.dP1ds k (z 0) (vecSq z) * (z 1 * v 1 + z 2 * v 2 + z 3 * v 3)) +
          p1Poly k (z 0) (vecSq z) * v 1 = Lm 0 v
      dsimp only [Lm, Q, C]
      simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Fin.succ_zero_eq_one]
      ring
    · refine (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 2).hasFDerivAt
        (x := z)).mul hp1).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      change z 2 * ((k : ℂ) * p1Poly (k - 1) (z 0) (vecSq z) * v 0 +
          2 * dP0ds.dP1ds k (z 0) (vecSq z) * (z 1 * v 1 + z 2 * v 2 + z 3 * v 3)) +
          p1Poly k (z 0) (vecSq z) * v 2 = Lm 1 v
      dsimp only [Lm, Q, C]
      simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Fin.succ_one_eq_two]
      ring
    · refine (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) 3).hasFDerivAt
        (x := z)).mul hp1).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      change z 3 * ((k : ℂ) * p1Poly (k - 1) (z 0) (vecSq z) * v 0 +
          2 * dP0ds.dP1ds k (z 0) (vecSq z) * (z 1 * v 1 + z 2 * v 2 + z 3 * v 3)) +
          p1Poly k (z 0) (vecSq z) * v 3 = Lm 2 v
      dsimp only [Lm, Q, C]
      simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        show (2 : Fin 3).succ = 3 from rfl]
      ring
  rw [hL.fderiv, ← LinearMap.det_toMatrix']
  have hmat : LinearMap.toMatrix' L.toLinearMap = Matrix.of (fun i j : Fin 4 ↦
      if i = 0 then
        if j = 0 then A else if j = 1 then B * z 1 else if j = 2 then B * z 2 else B * z 3
      else if i = 1 then
        if j = 0 then -B * z 1 else
          if j = 1 then Q + C * z 1 * z 1 else if j = 2 then C * z 1 * z 2 else C * z 1 * z 3
      else if i = 2 then
        if j = 0 then -B * z 2 else
          if j = 1 then C * z 2 * z 1 else if j = 2 then Q + C * z 2 * z 2 else C * z 2 * z 3
      else
        if j = 0 then -B * z 3 else
          if j = 1 then C * z 3 * z 1 else if j = 2 then C * z 3 * z 2 else Q + C * z 3 * z 3) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.of_apply]
    change L (Pi.single j 1) i = _
    dsimp only [L, ContinuousLinearMap.pi_apply]
    fin_cases i <;> fin_cases j <;>
    · simp only [Fin.isValue]
      first | change L0 (Pi.single _ 1) = _ | change Lm _ (Pi.single _ 1) = _
      simp only [L0, Lm, B, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, Pi.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        Fin.val_succ]
      norm_num
      first | done | ring
  rw [hmat, det_four_by_four_block]
  change Q ^ 2 * (A * (Q + vecSq z * C) + vecSq z * B ^ 2) = _
  rw [hQAC]
  have hPell : p0Poly (k - 1) (z 0) (vecSq z) ^ 2 + vecSq z * p1Poly (k - 1) (z 0) (vecSq z) ^ 2 =
      quadNormSq z ^ (k - 1) := by
    rw [p0Poly_sq_add_mul_p1Poly_sq, quadNormSq_def]
  calc
    Q ^ 2 * (A * A + vecSq z * B ^ 2)
      = Q ^ 2 * ((k : ℂ) ^ 2 *
          (p0Poly (k - 1) (z 0) (vecSq z) ^ 2 + vecSq z * p1Poly (k - 1) (z 0) (vecSq z) ^ 2)) := by
        dsimp only [A, B]; ring
    _ = (k : ℂ) ^ 2 * quadNormSq z ^ (k - 1) * p1Poly k (z 0) (vecSq z) ^ 2 := by
        rw [hPell]; dsimp only [Q]; ring

/-- Invertibility criterion for $D\sigma_k(z)$ when `1 ≤ k`: `fderiv ℂ (sigmaMap k) z` is
invertible iff `(quadNormSq z) ^ (k - 1) ≠ 0` and `p1Poly k (z 0) (vecSq z) ≠ 0`. -/
theorem isInvertible_fderiv_sigmaMap_iff {k : ℕ} (hk : 1 ≤ k) (z : Fin 4 → ℂ) :
    (fderiv ℂ (sigmaMap k) z).IsInvertible ↔
      quadNormSq z ^ (k - 1) ≠ 0 ∧ p1Poly k (z 0) (vecSq z) ≠ 0 := by
  rw [isInvertible_iff_det_ne_zero, det_fderiv_sigmaMap hk z, mul_ne_zero_iff, mul_ne_zero_iff]
  have hkC : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  simp [hkC, pow_eq_zero_iff (by norm_num : 2 ≠ 0)]

/-- Invertibility criterion for $D\sigma_k(z)$ when `2 ≤ k`: `fderiv ℂ (sigmaMap k) z` is
invertible iff `quadNormSq z ≠ 0` and `p1Poly k (z 0) (vecSq z) ≠ 0`. -/
theorem isInvertible_fderiv_sigmaMap_iff_of_two_le {k : ℕ} (hk : 2 ≤ k) (z : Fin 4 → ℂ) :
    (fderiv ℂ (sigmaMap k) z).IsInvertible ↔
      quadNormSq z ≠ 0 ∧ p1Poly k (z 0) (vecSq z) ≠ 0 := by
  rw [isInvertible_fderiv_sigmaMap_iff (by omega) z, pow_ne_zero_iff (by omega)]

/-- On any open set where `(quadNormSq z) ^ (k - 1) ≠ 0` and `p1Poly k (z 0) (vecSq z) ≠ 0`,
`sigmaMap k` is a local homeomorphism. -/
theorem isLocalHomeomorphOn_sigmaMap {k : ℕ} (hk : 1 ≤ k) {U : Set (Fin 4 → ℂ)}
    (hU : IsOpen U) (hinv : ∀ z ∈ U, quadNormSq z ^ (k - 1) ≠ 0 ∧ p1Poly k (z 0) (vecSq z) ≠ 0) :
    IsLocalHomeomorphOn (sigmaMap k) U :=
  isLocalHomeomorphOn_of_contDiffOn_isInvertible hU ((contDiff_sigmaMap k).contDiffOn.of_le le_top)
    fun z hz ↦ (isInvertible_fderiv_sigmaMap_iff hk z).mpr (hinv z hz)

end Jacobian

end Papers.arxiv_2109_06920
