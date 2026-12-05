module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cheng, Jiantang Zhang, Min Zhong,
   "Extract the information from the big data with randomly distributed noise",
   arXiv:2102.09128 (v1), https://arxiv.org/abs/2102.09128v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09128.ExistenceUniqueness

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

import all Papers.arxiv_2102_09128.ExistenceUniqueness

/-!
# Monomial-Basis Equivalence for the Polynomial Spline System

This module formalizes under standard Lean axioms the monomial-basis representation and unique
solvability of the `(2k + 1) M` spline equations in Theorem 3.1 (`\eqref{polynomial}`–
`\eqref{formula}`, lines 315–327) of Cheng, Zhang, and Zhong (`arXiv:2102.09128v1`):

1. **Cellwise monomial polynomial evaluation**: `splineCellMonomialPoly` evaluates
   `c₁^i + c₂^i x + ⋯ + c_{2k+1}^i x^{2k}` on the `i`-th coarse cell.
2. **Explicit Taylor-to-monomial change of basis**: `taylorToMonomialCoeffs` constructs a linear
   isomorphism `SplineCoeffs M k ≃ₗ[ℝ] SplineCoeffs M k` relating normalized Taylor coefficients at
   `x_{i-1}` to monomial coefficients in powers of `x`, preserving cellwise polynomials and all
   iterated derivatives.
3. **Monomial collocation system**: `splineSystemMonomialMap` expresses the `(2k + 1) M`
   continuity, differential, and boundary equations directly in terms of
   `splineCellMonomialPoly`, proved bijective (`splineSystemMonomialMap_bijective`) with unique
   solution (`existsUnique_solveSplineMonomialSystem`) for `1 ≤ k < M` and `0 < α`.

## Main declarations

* `Papers.«arxiv-2102.09128».splineCellMonomialPoly`,
  `Papers.«arxiv-2102.09128».iteratedDeriv_splineCellPoly`,
  `Papers.«arxiv-2102.09128».taylorToMonomialCoeffs`,
  `Papers.«arxiv-2102.09128».splineCellMonomialPoly_taylorToMonomialCoeffs`,
  `Papers.«arxiv-2102.09128».splineCellPoly_taylorToMonomialCoeffs_symm`,
  `Papers.«arxiv-2102.09128».iteratedDeriv_splineCellMonomialPoly`,
  `Papers.«arxiv-2102.09128».iteratedDeriv_two_mul_splineCellMonomialPoly`,
  `Papers.«arxiv-2102.09128».splineSystemMonomialMap`,
  `Papers.«arxiv-2102.09128».splineSystemMonomialMap_apply`,
  `Papers.«arxiv-2102.09128».splineSystemMonomialMap_bijective`,
  `Papers.«arxiv-2102.09128».existsUnique_solveSplineMonomialSystem`

## Source correspondence

* `stochastic_submit.tex` (`arXiv:2102.09128v1`):
  * Section 3, Theorem 3.1, `\eqref{polynomial}`–`\eqref{formula}` (lines 315–327):
    `splineCellMonomialPoly`, `taylorToMonomialCoeffs`, `splineSystemMonomialMap`,
    `splineSystemMonomialMap_bijective`, `existsUnique_solveSplineMonomialSystem`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Polynomial Topology

namespace Papers.arxiv_2102_09128

/-- Cellwise polynomial on cell `i` evaluated in the monomial basis `1, x, …, x^(2k)`:
`∑ s, mCoeffs i s * x ^ s.val`. -/
@[expose] def splineCellMonomialPoly (M k : ℕ) (mCoeffs : SplineCoeffs M k) (i : Fin M)
    (x : ℝ) : ℝ :=
  ∑ s : Fin (2 * k + 1), mCoeffs i s * x ^ s.val

theorem splineCellMonomialPoly_def (M k : ℕ) (mCoeffs : SplineCoeffs M k) (i : Fin M) (x : ℝ) :
    splineCellMonomialPoly M k mCoeffs i x =
      ∑ s : Fin (2 * k + 1), mCoeffs i s * x ^ s.val := rfl

theorem splineCellMonomialPoly_add (M k : ℕ) (m₁ m₂ : SplineCoeffs M k) (i : Fin M) (x : ℝ) :
    splineCellMonomialPoly M k (m₁ + m₂) i x =
      splineCellMonomialPoly M k m₁ i x + splineCellMonomialPoly M k m₂ i x := by
  simp only [splineCellMonomialPoly_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem splineCellMonomialPoly_smul (M k : ℕ) (a : ℝ) (m : SplineCoeffs M k) (i : Fin M)
    (x : ℝ) :
    splineCellMonomialPoly M k (a • m) i x = a * splineCellMonomialPoly M k m i x := by
  simp only [splineCellMonomialPoly_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem continuous_splineCellMonomialPoly (M k : ℕ) (m : SplineCoeffs M k) (i : Fin M) :
    Continuous (splineCellMonomialPoly M k m i) := by
  unfold splineCellMonomialPoly
  fun_prop

private def taylorToMonomialFun (M k : ℕ) (c : SplineCoeffs M k) : SplineCoeffs M k :=
  fun i s ↦
    ∑ r : Fin (2 * k + 1),
      if s.val ≤ r.val then
        c i r * (r.val.choose s.val : ℝ) * (-coarseGrid M i.val) ^ (r.val - s.val) /
          (r.val.factorial : ℝ)
      else 0

private def monomialToTaylorFun (M k : ℕ) (m : SplineCoeffs M k) : SplineCoeffs M k :=
  fun i r ↦
    ∑ s : Fin (2 * k + 1),
      if r.val ≤ s.val then
        m i s * (r.val.factorial : ℝ) * (s.val.choose r.val : ℝ) *
          (coarseGrid M i.val) ^ (s.val - r.val)
      else 0

private lemma sum_fin_ite_le {n : ℕ} (m : ℕ) (hm : m < n) (f : ℕ → ℝ) :
    (∑ j : Fin n, if j.val ≤ m then f j.val else 0) = ∑ j ∈ Finset.range (m + 1), f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j ≤ m then f j else 0) n,
    ← Finset.sum_sdiff (Finset.range_mono hm)]
  have hz : ∑ j ∈ Finset.range n \ Finset.range (m + 1), (if j ≤ m then f j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hj
      simp [show ¬ j ≤ m by omega]
  have heq : ∑ j ∈ Finset.range (m + 1), (if j ≤ m then f j else 0) =
      ∑ j ∈ Finset.range (m + 1), f j := Finset.sum_congr rfl fun j hj ↦ by
    simp [show j ≤ m from Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
  rw [hz, heq, zero_add]

private lemma splineCellMonomialPoly_taylorToMonomialFun (M k : ℕ) (c : SplineCoeffs M k)
    (i : Fin M) (x : ℝ) :
    splineCellMonomialPoly M k (taylorToMonomialFun M k c) i x = splineCellPoly M k c i x := by
  change (∑ s : Fin (2 * k + 1), taylorToMonomialFun M k c i s * x ^ s.val) =
    ∑ r : Fin (2 * k + 1), c i r * (x - coarseGrid M i.val) ^ r.val / (r.val.factorial : ℝ)
  have hmul : ∀ s : Fin (2 * k + 1), taylorToMonomialFun M k c i s * x ^ s.val =
      ∑ r : Fin (2 * k + 1), if s.val ≤ r.val then c i r * (x ^ s.val *
        (-coarseGrid M i.val) ^ (r.val - s.val) * (r.val.choose s.val : ℝ)) /
        (r.val.factorial : ℝ) else 0 := fun s ↦ by
    change (∑ r : Fin (2 * k + 1), if s.val ≤ r.val then c i r * (r.val.choose s.val : ℝ) *
        (-coarseGrid M i.val) ^ (r.val - s.val) / (r.val.factorial : ℝ) else 0) * x ^ s.val = _
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
  simp_rw [hmul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hbinom : (x - coarseGrid M i.val) ^ r.val = ∑ s ∈ Finset.range (r.val + 1),
      x ^ s * (-coarseGrid M i.val) ^ (r.val - s) * (r.val.choose s : ℝ) := by
    rw [sub_eq_add_neg, add_pow]
  have hsum := sum_fin_ite_le r.val r.isLt fun s ↦
    c i r * (x ^ s * (-coarseGrid M i.val) ^ (r.val - s) * (r.val.choose s : ℝ)) /
      (r.val.factorial : ℝ)
  rw [hsum, ← Finset.sum_div, ← Finset.mul_sum, ← hbinom]

private lemma splineCellPoly_monomialToTaylorFun (M k : ℕ) (m : SplineCoeffs M k) (i : Fin M)
    (x : ℝ) :
    splineCellPoly M k (monomialToTaylorFun M k m) i x = splineCellMonomialPoly M k m i x := by
  change (∑ r : Fin (2 * k + 1), monomialToTaylorFun M k m i r *
      (x - coarseGrid M i.val) ^ r.val / (r.val.factorial : ℝ)) =
    ∑ s : Fin (2 * k + 1), m i s * x ^ s.val
  have hmul : ∀ r : Fin (2 * k + 1),
      monomialToTaylorFun M k m i r * (x - coarseGrid M i.val) ^ r.val / (r.val.factorial : ℝ) =
      ∑ s : Fin (2 * k + 1), if r.val ≤ s.val then m i s * ((x - coarseGrid M i.val) ^ r.val *
        (coarseGrid M i.val) ^ (s.val - r.val) * (s.val.choose r.val : ℝ)) else 0 := fun r ↦ by
    change (∑ s : Fin (2 * k + 1), if r.val ≤ s.val then m i s * (r.val.factorial : ℝ) *
        (s.val.choose r.val : ℝ) * (coarseGrid M i.val) ^ (s.val - r.val) else 0) *
        (x - coarseGrid M i.val) ^ r.val / (r.val.factorial : ℝ) = _
    have hfac : (r.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> [field_simp [hfac]; simp]
  simp_rw [hmul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hbinom : x ^ s.val = ∑ r ∈ Finset.range (s.val + 1), (x - coarseGrid M i.val) ^ r *
      (coarseGrid M i.val) ^ (s.val - r) * (s.val.choose r : ℝ) := by
    have hx : x = (x - coarseGrid M i.val) + coarseGrid M i.val := by ring
    conv_lhs => rw [hx, add_pow]
  have hsum := sum_fin_ite_le s.val s.isLt fun r ↦ m i s * ((x - coarseGrid M i.val) ^ r *
    (coarseGrid M i.val) ^ (s.val - r) * (s.val.choose r : ℝ))
  rw [hsum, ← Finset.mul_sum, ← hbinom]

private lemma splineCellDerivPoly_eq_iteratedDeriv (M k : ℕ) (c : SplineCoeffs M k) (i : Fin M)
    (j : ℕ) :
    iteratedDeriv j (splineCellPoly M k c i) = splineCellDerivPoly M k c i j := by
  induction j with
  | zero => ext x; rw [iteratedDeriv_zero, splineCellDerivPoly_zero]
  | succ j ih => ext x; rw [iteratedDeriv_succ, ih, deriv_splineCellDerivPoly]

/-- For every `j`, the `j`-th iterated derivative of `splineCellPoly M k c i` equals
`splineCellDerivPoly M k c i j`. -/
theorem iteratedDeriv_splineCellPoly (M k : ℕ) (c : SplineCoeffs M k) (i : Fin M) (j : ℕ)
    (x : ℝ) :
    iteratedDeriv j (splineCellPoly M k c i) x = splineCellDerivPoly M k c i j x :=
  congrFun (splineCellDerivPoly_eq_iteratedDeriv M k c i j) x

private lemma splineCellPoly_injective_cell (M k : ℕ) (i : Fin M) {c₁ c₂ : SplineCoeffs M k}
    (h : ∀ x : ℝ, splineCellPoly M k c₁ i x = splineCellPoly M k c₂ i x) :
    ∀ r : Fin (2 * k + 1), c₁ i r = c₂ i r := by
  intro r
  have hiter := congrFun (congrArg (iteratedDeriv r.val) (funext h)) (coarseGrid M i.val)
  rw [iteratedDeriv_splineCellPoly, iteratedDeriv_splineCellPoly,
    splineCellDerivPoly_left, splineCellDerivPoly_left] at hiter
  simpa only [r.isLt, ↓reduceDIte] using hiter

private lemma splineCellMonomialPoly_injective_cell (M k : ℕ) (i : Fin M)
    {m₁ m₂ : SplineCoeffs M k}
    (h : ∀ x : ℝ, splineCellMonomialPoly M k m₁ i x = splineCellMonomialPoly M k m₂ i x) :
    ∀ s : Fin (2 * k + 1), m₁ i s = m₂ i s := by
  let P : ℝ[X] := ∑ s : Fin (2 * k + 1), Polynomial.C (m₁ i s - m₂ i s) * Polynomial.X ^ s.val
  have hP0 : ∀ x : ℝ, P.eval x = 0 := fun x ↦ by
    have hdiff : splineCellMonomialPoly M k m₁ i x - splineCellMonomialPoly M k m₂ i x = 0 :=
      sub_eq_zero.mpr (h x)
    rw [splineCellMonomialPoly_def, splineCellMonomialPoly_def, ← Finset.sum_sub_distrib] at hdiff
    change Polynomial.evalRingHom x P = 0
    simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X]
    convert hdiff using 1; refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hPzero : P = 0 := by
    by_contra hne
    let Z : Finset ℝ := (Finset.range (P.natDegree + 1)).image (fun n : ℕ ↦ (n : ℝ))
    have hZcard : Z.card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub : Z.val ⊆ P.roots := fun x hx ↦ by
      rw [Finset.mem_val, Finset.mem_image] at hx; rcases hx with ⟨n, _, rfl⟩
      exact (Polynomial.mem_roots hne).mpr (hP0 (n : ℝ))
    have hcard : Z.card ≤ P.natDegree :=
      (Multiset.card_le_card ((Multiset.le_iff_subset Z.nodup).mpr hsub)).trans
        (Polynomial.card_roots' P)
    omega
  intro s
  have hcoeff : P.coeff s.val = 0 := by rw [hPzero, Polynomial.coeff_zero]
  change (Polynomial.lcoeff ℝ s.val) P = 0 at hcoeff
  simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single s] at hcoeff
  · simp only [↓reduceIte] at hcoeff; exact sub_eq_zero.mp hcoeff
  · intro t _ hts; simp [show s.val ≠ t.val from fun heq ↦ hts (Fin.ext heq.symm)]
  · intro hs; exact absurd (Finset.mem_univ s) hs

/-- Explicit linear equivalence between normalized Taylor coefficients `SplineCoeffs M k` and
monomial coefficients `(c₁^i, …, c_{2k+1}^i)` on each coarse cell. -/
def taylorToMonomialCoeffs (M k : ℕ) : SplineCoeffs M k ≃ₗ[ℝ] SplineCoeffs M k where
  toFun := taylorToMonomialFun M k
  invFun := monomialToTaylorFun M k
  map_add' c₁ c₂ := by
    ext i s; simp only [taylorToMonomialFun, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
  map_smul' a c := by
    ext i s; simp only [taylorToMonomialFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
  left_inv c := by
    ext i r; refine splineCellPoly_injective_cell M k i (fun x ↦ ?_) r
    rw [splineCellPoly_monomialToTaylorFun, splineCellMonomialPoly_taylorToMonomialFun]
  right_inv m := by
    ext i s; refine splineCellMonomialPoly_injective_cell M k i (fun x ↦ ?_) s
    rw [splineCellMonomialPoly_taylorToMonomialFun, splineCellPoly_monomialToTaylorFun]

/-- Evaluating the monomial-basis cell polynomial at `taylorToMonomialCoeffs M k c` reproduces
`splineCellPoly M k c` identically on `ℝ`. -/
theorem splineCellMonomialPoly_taylorToMonomialCoeffs (M k : ℕ) (c : SplineCoeffs M k)
    (i : Fin M) (x : ℝ) :
    splineCellMonomialPoly M k (taylorToMonomialCoeffs M k c) i x = splineCellPoly M k c i x :=
  splineCellMonomialPoly_taylorToMonomialFun M k c i x

/-- Evaluating `splineCellPoly` at `(taylorToMonomialCoeffs M k).symm mCoeffs` reproduces
`splineCellMonomialPoly M k mCoeffs` identically on `ℝ`. -/
theorem splineCellPoly_taylorToMonomialCoeffs_symm (M k : ℕ) (mCoeffs : SplineCoeffs M k)
    (i : Fin M) (x : ℝ) :
    splineCellPoly M k ((taylorToMonomialCoeffs M k).symm mCoeffs) i x =
      splineCellMonomialPoly M k mCoeffs i x :=
  splineCellPoly_monomialToTaylorFun M k mCoeffs i x

/-- Every iterated derivative of `splineCellMonomialPoly M k mCoeffs i` matches the corresponding
`splineCellDerivPoly` of the Taylor coefficients `(taylorToMonomialCoeffs M k).symm mCoeffs`. -/
theorem iteratedDeriv_splineCellMonomialPoly (M k : ℕ) (mCoeffs : SplineCoeffs M k)
    (i : Fin M) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (splineCellMonomialPoly M k mCoeffs i) x =
      splineCellDerivPoly M k ((taylorToMonomialCoeffs M k).symm mCoeffs) i j x := by
  have hfun : splineCellMonomialPoly M k mCoeffs i =
      splineCellPoly M k ((taylorToMonomialCoeffs M k).symm mCoeffs) i :=
    funext fun t ↦ (splineCellPoly_taylorToMonomialCoeffs_symm M k mCoeffs i t).symm
  rw [hfun, iteratedDeriv_splineCellPoly]

/-- The `(2k)`-th derivative of `splineCellMonomialPoly M k mCoeffs i` is constant and equals
`(2k)! * mCoeffs i ⟨2k, _⟩`. -/
theorem iteratedDeriv_two_mul_splineCellMonomialPoly (M k : ℕ) (mCoeffs : SplineCoeffs M k)
    (i : Fin M) (x : ℝ) :
    iteratedDeriv (2 * k) (splineCellMonomialPoly M k mCoeffs i) x =
      ((2 * k).factorial : ℝ) * mCoeffs i ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ := by
  rw [iteratedDeriv_splineCellMonomialPoly, splineCellDerivPoly_two_mul]
  change monomialToTaylorFun M k mCoeffs i ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ = _
  unfold monomialToTaylorFun
  rw [Finset.sum_eq_single (⟨2 * k, Nat.lt_succ_self (2 * k)⟩ : Fin (2 * k + 1))]
  · simp; ring
  · intro s _ hs; simp [show ¬ 2 * k ≤ s.val from fun hle ↦ hs (Fin.ext (by dsimp; omega))]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Linear operator `SplineCoeffs M k →ₗ[ℝ] SplineSystemRHS M k` expressing the `(2k + 1) M`
spline collocation and boundary equations in the monomial basis. -/
def splineSystemMonomialMap (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (α : ℝ) :
    SplineCoeffs M k →ₗ[ℝ] SplineSystemRHS M k :=
  (splineSystemMap M k hM hk α).comp (taylorToMonomialCoeffs M k).symm.toLinearMap

theorem splineSystemMonomialMap_apply {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (α : ℝ)
    (mCoeffs : SplineCoeffs M k) :
    splineSystemMonomialMap M k hM hk α mCoeffs =
      (fun i j ↦
          iteratedDeriv j.val (splineCellMonomialPoly M k mCoeffs ⟨i.val + 1, by omega⟩)
              (coarseGrid M (i.val + 1)) -
            iteratedDeriv j.val (splineCellMonomialPoly M k mCoeffs ⟨i.val, by omega⟩)
              (coarseGrid M (i.val + 1)),
        fun i ↦
          iteratedDeriv (2 * k) (splineCellMonomialPoly M k mCoeffs i) 0 +
            ((-1 : ℝ) ^ k / α) * ((1 / coarseMesh M) *
              ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
                splineCellMonomialPoly M k mCoeffs i x),
        fun j ↦ iteratedDeriv (k + j.val) (splineCellMonomialPoly M k mCoeffs ⟨0, hM⟩) 0,
        fun j ↦
          iteratedDeriv (k + j.val)
            (splineCellMonomialPoly M k mCoeffs ⟨M - 1, by omega⟩) 1,
        (splineCellMonomialPoly M k mCoeffs ⟨0, hM⟩ 0,
          splineCellMonomialPoly M k mCoeffs ⟨M - 1, by omega⟩ 1)) := by
  let c := (taylorToMonomialCoeffs M k).symm mCoeffs
  change splineSystemMap M k hM hk α c = _
  ext i j <;> dsimp only
  · change splineCellDerivPoly M k c ⟨i.val + 1, by omega⟩ j.val (coarseGrid M (i.val + 1)) -
        splineCellDerivPoly M k c ⟨i.val, by omega⟩ j.val (coarseGrid M (i.val + 1)) = _
    rw [iteratedDeriv_splineCellMonomialPoly, iteratedDeriv_splineCellMonomialPoly]
  · change c i ⟨2 * k, Nat.lt_succ_self (2 * k)⟩ + ((-1 : ℝ) ^ k / α) * splineCellAvg M k c i = _
    rw [iteratedDeriv_splineCellMonomialPoly, splineCellDerivPoly_two_mul,
      splineCellAvg_eq_integral hM k c i]
    rw [intervalIntegral.integral_congr fun x _ ↦
      splineCellPoly_taylorToMonomialCoeffs_symm M k mCoeffs i x]
  · change c ⟨0, hM⟩ ⟨k + i.val, by omega⟩ = _
    rw [iteratedDeriv_splineCellMonomialPoly]
    have hleft := splineCellDerivPoly_left M k c ⟨0, hM⟩ (k + i.val)
    rw [coarseGrid_zero] at hleft; rw [hleft]; split_ifs <;> [rfl; omega]
  · change splineCellDerivPoly M k c ⟨M - 1, by omega⟩ (k + i.val) 1 = _
    rw [iteratedDeriv_splineCellMonomialPoly]
  · change c ⟨0, hM⟩ ⟨0, by omega⟩ = _
    rw [← splineCellPoly_taylorToMonomialCoeffs_symm M k mCoeffs ⟨0, hM⟩ 0,
      ← splineCellDerivPoly_zero]
    have hleft := splineCellDerivPoly_left M k c ⟨0, hM⟩ 0
    rw [coarseGrid_zero] at hleft; rw [hleft]; split_ifs <;> [rfl; omega]
  · exact splineCellPoly_taylorToMonomialCoeffs_symm M k mCoeffs ⟨M - 1, by omega⟩ 1

/-- Unique solvability of the `(2k + 1) M` spline equations in the monomial basis for
`1 ≤ k < M` and `0 < α`. -/
theorem splineSystemMonomialMap_bijective {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hMk : k < M)
    {α : ℝ} (hα : 0 < α) : Function.Bijective (splineSystemMonomialMap M k hM hk α) := by
  unfold splineSystemMonomialMap
  exact (splineSystemMap_bijective hM hk hMk hα).comp
    (taylorToMonomialCoeffs M k).symm.bijective

/-- For `1 ≤ k < M`, `0 < α`, endpoint data `(y₀, y₁)`, and grouped means `yTilde`, there exists
a unique monomial-basis coefficient table solving the `(2k + 1) M` spline equations, and it is
given by `taylorToMonomialCoeffs M k (solveSplineSystem ...)`. -/
theorem existsUnique_solveSplineMonomialSystem {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hMk : k < M)
    {α : ℝ} (hα : 0 < α) (y₀ y₁ : ℝ) (yTilde : Fin M → ℝ) :
    ∃! mCoeffs : SplineCoeffs M k,
      splineSystemMonomialMap M k hM hk α mCoeffs = tikhonovRHS M k α y₀ y₁ yTilde := by
  refine ⟨taylorToMonomialCoeffs M k (solveSplineSystem M k hM hk hMk α hα y₀ y₁ yTilde), ?_, ?_⟩
  · change splineSystemMap M k hM hk α
        ((taylorToMonomialCoeffs M k).symm
          (taylorToMonomialCoeffs M k (solveSplineSystem M k hM hk hMk α hα y₀ y₁ yTilde))) =
      tikhonovRHS M k α y₀ y₁ yTilde
    rw [(taylorToMonomialCoeffs M k).symm_apply_apply]
    exact splineSystemMap_solveSplineSystem hM hk hMk hα y₀ y₁ yTilde
  · intro m hm
    apply (splineSystemMonomialMap_bijective hM hk hMk hα).injective
    rw [hm]
    change _ = splineSystemMap M k hM hk α
      ((taylorToMonomialCoeffs M k).symm
        (taylorToMonomialCoeffs M k (solveSplineSystem M k hM hk hMk α hα y₀ y₁ yTilde)))
    rw [(taylorToMonomialCoeffs M k).symm_apply_apply]
    exact (splineSystemMap_solveSplineSystem hM hk hMk hα y₀ y₁ yTilde).symm

end Papers.arxiv_2102_09128

end
