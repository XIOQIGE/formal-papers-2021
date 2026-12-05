module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Danyang Liu, Rong Hu, and Yaping Fang,
"Solvability of a Regular Polynomial Vector Optimization Problem without Convexity",
arXiv:2101.03739 (v1), https://arxiv.org/abs/2101.03739.
Original paper copyright (c) 2021 Danyang Liu, Rong Hu, and Yaping Fang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03739.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity Conditions and Complementarity Characterizations for Non-Convex PVOP

This module formalizes all results of Section 3 (Subsections 3.1 and 3.2) of Danyang Liu, Rong Hu,
and Yaping Fang, *Solvability of a Regular Polynomial Vector Optimization Problem without Convexity*
(`arXiv:2101.03739v1`, compiled source `polynomial-arxiv.tex`,
lines 118–292):

- **Subsection 3.1 (Conditions for regularity)**:
  - Empty-solution characterization (`weakParetoSolSet_asymptoticCone_eq_empty_iff` and scalar
    analogue `polyScalarSolSet_asymptoticCone_eq_empty_iff`), plus the bivariate cubic/quadratic
    wedge example `example_emptyex_weakParetoSolSet_eq_empty`.
  - Positive-cone structure of asymptotic solution sets
    (`smul_mem_weakParetoSolSet_asymptoticCone`, `isPosCone_weakParetoSolSet_asymptoticCone`,
    `smul_mem_paretoSolSet_asymptoticCone`, `isPosCone_paretoSolSet_asymptoticCone`).
  - Regularity dichotomies (`isStronglyRegular_iff_subset_singleton_zero`,
    `isStronglyRegular_iff_empty_or_singleton_zero`, `isWeaklyRegular_iff_subset_singleton_zero`,
    `isWeaklyRegular_iff_empty_or_singleton_zero`).
  - Unboundedness below from empty asymptotic weak Pareto set
    (`eval_recessionPoly_nonneg_of_bddBelow` and
    `not_bddBelow_of_weakParetoSolSet_asymptoticCone_eq_empty`), and origin Pareto efficiency
    under lower boundedness (`zero_mem_paretoSolSet_asymptoticCone_of_isVecBoundedBelowOn`).
  - Componentwise scalar-regularity equivalences
    (`weakParetoSolSet_asymptoticCone_eq_singleton_zero_iff`,
    `nonempty_polyScalarSolSet_asymptoticCone_of_paretoSolSet_eq_singleton_zero`), separating
    example (`example_paretoSolSet_singleton_zero_not_scalar_singleton_zero`), and simultaneous
    strong regularity + lower boundedness characterization
    (`isStronglyRegular_and_isVecBoundedBelowOn_iff`).
- **Subsection 3.2 (Regularity and $R_0$-property)**:
  - First-order weak variational inequality for convex weak Pareto optima
    (`weakVariationalInequality_of_mem_weakParetoSolSet`) and inclusion in `wvcpSolSet`
    (`mem_wvcpSolSet_of_mem_weakParetoSolSet`).
  - Type-$R_0$ complementarity criteria (`isWVCPTypeR0_of_weakParetoSolSet_eq_singleton_zero`,
    `isStronglyRegular_of_isWVCPTypeR0`, `isWVCPTypeR0_and_isStronglyRegular_of_convex`), the
    lower-bounded Pareto specialization
    (`paretoSolSet_asymptoticCone_eq_singleton_zero_of_isWVCPTypeR0`),
    and illustrative/separating examples (`example_isWVCPTypeR0_isStronglyRegular`,
    `example_paretoSolSet_singleton_zero_not_isWVCPTypeR0`).

## Main declarations

In namespace `Papers.«arxiv-2101.03739»`:

- `weakParetoSolSet_asymptoticCone_eq_empty_iff`,
  `polyScalarSolSet_asymptoticCone_eq_empty_iff`,
  `smul_mem_weakParetoSolSet_asymptoticCone`,
  `isPosCone_weakParetoSolSet_asymptoticCone`,
  `smul_mem_paretoSolSet_asymptoticCone`,
  `isPosCone_paretoSolSet_asymptoticCone`,
  `isStronglyRegular_iff_subset_singleton_zero`,
  `isStronglyRegular_iff_empty_or_singleton_zero`,
  `isWeaklyRegular_iff_subset_singleton_zero`,
  `isWeaklyRegular_iff_empty_or_singleton_zero`,
  `eval_recessionPoly_nonneg_of_bddBelow`,
  `not_bddBelow_of_weakParetoSolSet_asymptoticCone_eq_empty`,
  `zero_mem_paretoSolSet_asymptoticCone_of_isVecBoundedBelowOn`,
  `weakParetoSolSet_asymptoticCone_eq_singleton_zero_iff`,
  `nonempty_polyScalarSolSet_asymptoticCone_of_paretoSolSet_eq_singleton_zero`,
  `isStronglyRegular_and_isVecBoundedBelowOn_iff`,
  `weakVariationalInequality_of_mem_weakParetoSolSet`,
  `mem_wvcpSolSet_of_mem_weakParetoSolSet`,
  `isWVCPTypeR0_of_weakParetoSolSet_eq_singleton_zero`,
  `isStronglyRegular_of_isWVCPTypeR0`,
  `isWVCPTypeR0_and_isStronglyRegular_of_convex`,
  `paretoSolSet_asymptoticCone_eq_singleton_zero_of_isWVCPTypeR0`.

## Source correspondence

Anchored to `polynomial-arxiv.tex` (`arXiv:2101.03739v1`,
lines 118–292):

- §3.1 Proposition 3.1 (`\label{necessary}`):
  `weakParetoSolSet_asymptoticCone_eq_empty_iff`, `polyScalarSolSet_asymptoticCone_eq_empty_iff`.
- §3.1 Example 3.1 (`\label{emptyex}`): `example_emptyex_weakParetoSolSet_eq_empty`.
- §3.1 Proposition 3.2 (`\label{cones}`): `smul_mem_weakParetoSolSet_asymptoticCone`,
  `isPosCone_weakParetoSolSet_asymptoticCone`, `smul_mem_paretoSolSet_asymptoticCone`,
  `isPosCone_paretoSolSet_asymptoticCone`.
- §3.1 Remark 3.1 (`\label{RE}`): `isStronglyRegular_iff_subset_singleton_zero`,
  `isStronglyRegular_iff_empty_or_singleton_zero`, `isWeaklyRegular_iff_subset_singleton_zero`,
  `isWeaklyRegular_iff_empty_or_singleton_zero`.
- §3.1 Proposition 3.3 (`\label{notbounded}`): `eval_recessionPoly_nonneg_of_bddBelow`,
  `not_bddBelow_of_weakParetoSolSet_asymptoticCone_eq_empty`.
- §3.1 Proposition 3.4 (`\label{weakpro}`):
  `zero_mem_paretoSolSet_asymptoticCone_of_isVecBoundedBelowOn`.
- §3.1 Theorem 3.1 (`\label{gpro}`): `weakParetoSolSet_asymptoticCone_eq_singleton_zero_iff`,
  `nonempty_polyScalarSolSet_asymptoticCone_of_paretoSolSet_eq_singleton_zero`.
- §3.1 Remark 3.2 & Example 3.2 (lines 220–231):
  `example_paretoSolSet_singleton_zero_not_scalar_singleton_zero`.
- §3.1 Proposition 3.5 (`\label{eqcondition}`):
  `isStronglyRegular_and_isVecBoundedBelowOn_iff`.
- §3.2 Theorem 3.2 (`\label{sufficiently}`):
  `weakVariationalInequality_of_mem_weakParetoSolSet`, `mem_wvcpSolSet_of_mem_weakParetoSolSet`,
  `isWVCPTypeR0_of_weakParetoSolSet_eq_singleton_zero`, `isStronglyRegular_of_isWVCPTypeR0`,
  `isWVCPTypeR0_and_isStronglyRegular_of_convex`.
- §3.2 Example 3.3 (lines 277–281): `example_isWVCPTypeR0_isStronglyRegular`.
- §3.2 Remark 3.3 (`\label{3.10}`):
  `paretoSolSet_asymptoticCone_eq_singleton_zero_of_isWVCPTypeR0`.
- §3.2 Example 3.4 (`\label{3.7}`): `example_paretoSolSet_singleton_zero_not_isWVCPTypeR0`.
-/

@[expose] public section

namespace Papers.arxiv_2101_03739

open Filter Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Subsection 3.1: Conditions for regularity -/

section ConditionsForRegularity

/-- Characterization of emptiness of the weak Pareto solution set `SOL^w(K_∞, f^∞)`: when `K` is
nonempty and every component of `f` has degree at least `1`, `SOL^w(K_∞, f^∞) = ∅` if and only if
`0 ∉ SOL^w(K_∞, f^∞)`. -/
theorem weakParetoSolSet_asymptoticCone_eq_empty_iff {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hdeg : ∀ i, 1 ≤ (f i).totalDegree) :
    weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅ ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∉
        weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := by
  constructor
  · intro hempty h0
    rw [hempty] at h0
    exact h0
  · intro h0
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ asymptoticCone ℝ K :=
      zero_mem_asymptoticCone.mpr hKne
    rw [mem_weakParetoSolSet_iff_sub_not_mem] at h0
    push Not at h0
    obtain ⟨v₀, hv₀K, hv₀lt⟩ := h0 h0K
    have hv₀_neg : ∀ i, evalVecPoly (vecRecessionPoly f) v₀ i < 0 := fun i ↦ by
      have hi := hv₀lt i
      rwa [evalVecPoly_vecRecessionPoly_zero (hdeg i), sub_zero] at hi
    have hev_coord : ∀ i : Fin s, ∀ᶠ t : ℝ in atTop,
        t ^ (f i).totalDegree * evalVecPoly (vecRecessionPoly f) v₀ i <
          evalVecPoly (vecRecessionPoly f) v i := fun i ↦ by
      have hpow : Tendsto (fun t : ℝ ↦ t ^ (f i).totalDegree) atTop atTop :=
        tendsto_pow_atTop (Nat.one_le_iff_ne_zero.mp (hdeg i))
      have hbot : Tendsto (fun t : ℝ ↦
          t ^ (f i).totalDegree * evalVecPoly (vecRecessionPoly f) v₀ i) atTop atBot :=
        hpow.atTop_mul_const_of_neg (hv₀_neg i)
      exact hbot.eventually (eventually_lt_atBot (evalVecPoly (vecRecessionPoly f) v i))
    have hev_all : ∀ᶠ t : ℝ in atTop,
        ∀ i : Fin s, evalVecPoly (vecRecessionPoly f) (t • v₀) i <
          evalVecPoly (vecRecessionPoly f) v i := by
      filter_upwards [Filter.eventually_all.mpr hev_coord] with t ht i
      rw [evalVecPoly_vecRecessionPoly_smul]
      exact ht i
    obtain ⟨t, ht_pos, ht_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and hev_all).exists
    have htv₀K : t • v₀ ∈ asymptoticCone ℝ K := smul_mem_asymptoticCone ht_pos.le hv₀K
    obtain ⟨i, hi⟩ := (mem_weakParetoSolSet_iff.mp hv).2 (t • v₀) htv₀K
    exact not_lt_of_ge hi (ht_lt i)

/-- Scalar version of the empty-solution characterization: when `K` is nonempty and
`1 ≤ p.totalDegree`, `SOL(K_∞, p^∞) = ∅` if and only if `0 ∉ SOL(K_∞, p^∞)`. -/
theorem polyScalarSolSet_asymptoticCone_eq_empty_iff {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {p : MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hdeg : 1 ≤ p.totalDegree) :
    polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly p) = ∅ ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∉
        polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly p) := by
  let f : Fin 1 → MvPolynomial (Fin n) ℝ := fun _ ↦ p
  have h := weakParetoSolSet_asymptoticCone_eq_empty_iff hKne (f := f) (fun _ ↦ hdeg)
  simpa only [weakParetoSolSet_fin_one_eq_polyScalarSolSet, vecRecessionPoly_fin_one] using h

/-- Positive dilation closure of the weak Pareto solution set `SOL^w(K_∞, f^∞)`. -/
theorem smul_mem_weakParetoSolSet_asymptoticCone {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f))
    {t : ℝ} (ht : 0 < t) :
    t • v ∈ weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := by
  rw [mem_weakParetoSolSet_iff] at hv ⊢
  refine ⟨smul_mem_asymptoticCone ht.le hv.1, fun x hx ↦ ?_⟩
  have hxinv : t⁻¹ • x ∈ asymptoticCone ℝ K :=
    smul_mem_asymptoticCone (inv_pos.mpr ht).le hx
  obtain ⟨i, hi⟩ := hv.2 (t⁻¹ • x) hxinv
  refine ⟨i, ?_⟩
  rw [evalVecPoly_vecRecessionPoly_smul]
  have hmul : t ^ (f i).totalDegree * evalVecPoly (vecRecessionPoly f) v i ≤
      t ^ (f i).totalDegree * evalVecPoly (vecRecessionPoly f) (t⁻¹ • x) i :=
    mul_le_mul_of_nonneg_left hi (pow_nonneg ht.le _)
  rwa [evalVecPoly_vecRecessionPoly_smul, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ ht.ne', one_pow, one_mul] at hmul

/-- Whenever `SOL^w(K_∞, f^∞)` is nonempty, it is a positive cone. -/
theorem isPosCone_weakParetoSolSet_asymptoticCone {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hne : (weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f)).Nonempty) :
    IsPosCone (weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f)) :=
  ⟨hne, fun _ hv _ ht ↦ smul_mem_weakParetoSolSet_asymptoticCone hv ht⟩

/-- Positive dilation closure of the Pareto efficient solution set `SOL^s(K_∞, f^∞)`. -/
theorem smul_mem_paretoSolSet_asymptoticCone {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f))
    {t : ℝ} (ht : 0 < t) :
    t • v ∈ paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := by
  rw [mem_paretoSolSet_iff] at hv ⊢
  refine ⟨smul_mem_asymptoticCone ht.le hv.1, fun x hx ⟨hle, i₀, hlt⟩ ↦ ?_⟩
  have hxinv : t⁻¹ • x ∈ asymptoticCone ℝ K :=
    smul_mem_asymptoticCone (inv_pos.mpr ht).le hx
  refine hv.2 (t⁻¹ • x) hxinv ⟨fun i ↦ ?_, i₀, ?_⟩
  · rw [evalVecPoly_vecRecessionPoly_smul]
    have hmul : (t⁻¹) ^ (f i).totalDegree * evalVecPoly (vecRecessionPoly f) x i ≤
        (t⁻¹) ^ (f i).totalDegree * evalVecPoly (vecRecessionPoly f) (t • v) i :=
      mul_le_mul_of_nonneg_left (hle i) (pow_nonneg (inv_pos.mpr ht).le _)
    rwa [evalVecPoly_vecRecessionPoly_smul, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ ht.ne', one_pow, one_mul] at hmul
  · rw [evalVecPoly_vecRecessionPoly_smul]
    have hmul : (t⁻¹) ^ (f i₀).totalDegree * evalVecPoly (vecRecessionPoly f) x i₀ <
        (t⁻¹) ^ (f i₀).totalDegree * evalVecPoly (vecRecessionPoly f) (t • v) i₀ :=
      mul_lt_mul_of_pos_left hlt (pow_pos (inv_pos.mpr ht) _)
    rwa [evalVecPoly_vecRecessionPoly_smul, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ ht.ne', one_pow, one_mul] at hmul

/-- Whenever `SOL^s(K_∞, f^∞)` is nonempty, it is a positive cone. -/
theorem isPosCone_paretoSolSet_asymptoticCone {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hne : (paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f)).Nonempty) :
    IsPosCone (paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f)) :=
  ⟨hne, fun _ hv _ ht ↦ smul_mem_paretoSolSet_asymptoticCone hv ht⟩

private lemma subset_singleton_zero_of_isBounded_of_pos_smul {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hbdd : Bornology.IsBounded S)
    (hsmul : ∀ v ∈ S, ∀ t : ℝ, 0 < t → t • v ∈ S) :
    S ⊆ {0} := by
  intro v hv
  by_contra hv0
  rw [Set.mem_singleton_iff] at hv0
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max C 0 + 1) / ‖v‖
  have ht_pos : 0 < t := div_pos (by linarith [le_max_right C 0]) hv_pos
  have htv : t • v ∈ S := hsmul v hv t ht_pos
  have hnorm : ‖t • v‖ ≤ C := hC (t • v) htv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at hnorm
  dsimp [t] at hnorm
  rw [div_mul_cancel₀ _ hv_pos.ne'] at hnorm
  linarith [le_max_left C 0]

/-- `PVOP(K, f)` is strongly regular if and only if `SOL^w(K_∞, f^∞) ⊆ {0}`. -/
theorem isStronglyRegular_iff_subset_singleton_zero {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ} :
    IsStronglyRegular K f ↔
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) ⊆ {0} := by
  rw [isStronglyRegular_iff]
  constructor
  · intro hbdd
    exact subset_singleton_zero_of_isBounded_of_pos_smul hbdd
      fun _ hv _ ht ↦ smul_mem_weakParetoSolSet_asymptoticCone hv ht
  · intro hsub
    exact Bornology.isBounded_singleton.subset hsub

/-- When `K` is nonempty and every component of `f` has degree at least `1`, `PVOP(K, f)` is
strongly regular if and only if `SOL^w(K_∞, f^∞)` is either empty or equal to `{0}`. -/
theorem isStronglyRegular_iff_empty_or_singleton_zero {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hdeg : ∀ i, 1 ≤ (f i).totalDegree) :
    IsStronglyRegular K f ↔
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅ ∨
        weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} := by
  constructor
  · intro hreg
    by_cases hempty : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅
    · exact Or.inl hempty
    · refine Or.inr ?_
      have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈
          weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) :=
        not_not.mp ((weakParetoSolSet_asymptoticCone_eq_empty_iff hKne hdeg).not.mp hempty)
      exact Set.Subset.antisymm (isStronglyRegular_iff_subset_singleton_zero.mp hreg)
        (Set.singleton_subset_iff.mpr h0)
  · rintro (h | h) <;> rw [isStronglyRegular_iff, h]
    · exact Bornology.isBounded_empty
    · exact Bornology.isBounded_singleton

/-- `PVOP(K, f)` is weakly regular if and only if `SOL^s(K_∞, f^∞) ⊆ {0}`. -/
theorem isWeaklyRegular_iff_subset_singleton_zero {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ} :
    IsWeaklyRegular K f ↔
      paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) ⊆ {0} := by
  rw [isWeaklyRegular_iff]
  constructor
  · intro hbdd
    exact subset_singleton_zero_of_isBounded_of_pos_smul hbdd
      fun _ hv _ ht ↦ smul_mem_paretoSolSet_asymptoticCone hv ht
  · intro hsub
    exact Bornology.isBounded_singleton.subset hsub

/-- `PVOP(K, f)` is weakly regular if and only if `SOL^s(K_∞, f^∞)` is either empty or `{0}`. -/
theorem isWeaklyRegular_iff_empty_or_singleton_zero {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ} :
    IsWeaklyRegular K f ↔
      paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅ ∨
        paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} :=
  isWeaklyRegular_iff_subset_singleton_zero.trans Set.subset_singleton_iff_eq

/-- If a polynomial `p` of degree at least `1` is bounded from below on `K`, then its recession
polynomial `recessionPoly p` is nonnegative on the asymptotic cone `K_∞`. -/
theorem eval_recessionPoly_nonneg_of_bddBelow {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {p : MvPolynomial (Fin n) ℝ}
    (hbdd : BddBelow ((fun x ↦ MvPolynomial.eval (WithLp.ofLp x) p) '' K))
    (hdeg : 1 ≤ p.totalDegree) :
    ∀ v ∈ asymptoticCone ℝ K,
      0 ≤ MvPolynomial.eval (WithLp.ofLp v) (MvPolynomial.recessionPoly p) := by
  intro v hv
  obtain ⟨l, hl⟩ := hbdd
  obtain ⟨t, x, ht_pos, ht_top, hxK, hx_tend⟩ := mem_asymptoticCone_iff_seq.mp hv
  have hlim_rhs : Tendsto (fun k ↦ MvPolynomial.eval (WithLp.ofLp (x k)) p / t k ^ p.totalDegree)
      atTop (𝓝 (MvPolynomial.eval (WithLp.ofLp v) (MvPolynomial.recessionPoly p))) := by
    let f1 : Fin 1 → MvPolynomial (Fin n) ℝ := fun _ ↦ p
    have h1 := tendsto_evalVecPoly_div_pow_vecRecessionPoly_of_tendsto f1 ht_top hx_tend 0
    simpa only [f1, evalVecPoly_apply, vecRecessionPoly_apply] using h1
  have hpow_top : Tendsto (fun k ↦ t k ^ p.totalDegree) atTop atTop :=
    (tendsto_pow_atTop (Nat.one_le_iff_ne_zero.mp hdeg)).comp ht_top
  have hlim_lhs : Tendsto (fun k ↦ l / t k ^ p.totalDegree) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow_top
  refine le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun k ↦ ?_
  have hle : l ≤ MvPolynomial.eval (WithLp.ofLp (x k)) p := hl ⟨x k, hxK k, rfl⟩
  exact div_le_div_of_nonneg_right hle (pow_nonneg (ht_pos k).le _)

/-- If `K` is nonempty, every component of `f` has degree at least `1`, and
`SOL^w(K_∞, f^∞) = ∅`, then every component `f i` is unbounded from below on `K`. -/
theorem not_bddBelow_of_weakParetoSolSet_asymptoticCone_eq_empty {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hempty : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅) :
    ∀ i : Fin s, ¬ BddBelow ((fun x ↦ evalVecPoly f x i) '' K) := by
  intro i hbdd
  have hbdd' : BddBelow ((fun x ↦ MvPolynomial.eval (WithLp.ofLp x) (f i)) '' K) := by
    simpa only [evalVecPoly_apply] using hbdd
  have hnonneg := eval_recessionPoly_nonneg_of_bddBelow hbdd' (hdeg i)
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ asymptoticCone ℝ K :=
    zero_mem_asymptoticCone.mpr hKne
  have h0_scalar : (0 : EuclideanSpace ℝ (Fin n)) ∈
      polyScalarSolSet (asymptoticCone ℝ K) (vecRecessionPoly f i) := by
    rw [mem_polyScalarSolSet_iff_forall_le]
    refine ⟨h0K, fun v hv ↦ ?_⟩
    rw [← evalVecPoly_apply (vecRecessionPoly f) 0 i, evalVecPoly_vecRecessionPoly_zero (hdeg i)]
    simpa only [vecRecessionPoly_apply] using hnonneg v hv
  have h0_weak : (0 : EuclideanSpace ℝ (Fin n)) ∈
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) :=
    polyScalarSolSet_subset_weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) i h0_scalar
  rw [hempty] at h0_weak
  exact h0_weak

/-- If `K` is nonempty, every component of `f` has degree at least `1`, and `f` is bounded from
below on `K`, then `0 ∈ SOL^s(K_∞, f^∞)`. -/
theorem zero_mem_paretoSolSet_asymptoticCone_of_isVecBoundedBelowOn {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hbdd : IsVecBoundedBelowOn K (evalVecPoly f)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := by
  have hcomp_bdd := isVecBoundedBelowOn_iff_forall_bddBelow.mp hbdd
  have hnonneg : ∀ v ∈ asymptoticCone ℝ K, ∀ i : Fin s,
      0 ≤ evalVecPoly (vecRecessionPoly f) v i := by
    intro v hv i
    have hi : BddBelow ((fun x ↦ MvPolynomial.eval (WithLp.ofLp x) (f i)) '' K) := by
      simpa only [evalVecPoly_apply] using hcomp_bdd i
    simpa only [evalVecPoly_apply, vecRecessionPoly_apply] using
      eval_recessionPoly_nonneg_of_bddBelow hi (hdeg i) v hv
  rw [mem_paretoSolSet_iff]
  refine ⟨zero_mem_asymptoticCone.mpr hKne, fun v hv ⟨_, i, hlt⟩ ↦ ?_⟩
  rw [evalVecPoly_vecRecessionPoly_zero (hdeg i)] at hlt
  exact not_lt_of_ge (hnonneg v hv i) hlt

private lemma nonempty_polyScalarSolSet_of_sub_zero_of_nonpos_eq_zero {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ asymptoticCone ℝ K)
    (hsub : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) ⊆ {0})
    (hnonpos : ∀ xStar ∈ asymptoticCone ℝ K,
      (∀ i, evalVecPoly (vecRecessionPoly f) xStar i ≤ 0) → xStar = 0) :
    ∀ i : Fin s,
      (polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i))).Nonempty := by
  have hKne : K.Nonempty := by
    obtain ⟨_, xSeq, _, _, hxK, _⟩ := mem_asymptoticCone_iff_seq.mp h0K
    exact ⟨xSeq 0, hxK 0⟩
  intro i₀
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty] at hnot
  have h0_not : (0 : EuclideanSpace ℝ (Fin n)) ∉
      polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i₀)) :=
    (polyScalarSolSet_asymptoticCone_eq_empty_iff hKne (hdeg i₀)).mp hnot
  rw [mem_polyScalarSolSet_iff_forall_le] at h0_not
  push Not at h0_not
  obtain ⟨v₀, hv₀K, hv₀lt⟩ := h0_not h0K
  have hv₀_neg : evalVecPoly (vecRecessionPoly f) v₀ i₀ < 0 := by
    simpa only [evalVecPoly_apply, vecRecessionPoly_apply, WithLp.ofLp_zero,
      MvPolynomial.eval_recessionPoly_zero (lt_of_lt_of_le Nat.zero_lt_one (hdeg i₀))] using hv₀lt
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    sublevelSection (asymptoticCone ℝ K) (vecRecessionPoly f) v₀
  have hv₀S : v₀ ∈ S := self_mem_sublevelSection (vecRecessionPoly f) hv₀K
  have hScl : IsClosed S :=
    isClosed_sublevelSection isClosed_asymptoticCone (vecRecessionPoly f) v₀
  have hSbdd : Bornology.IsBounded S := by
    by_contra hSnb
    obtain ⟨xSeq, xStar, hxS, hxne, hxtop, hxStar_coneS, hxStar_norm, hx_unit⟩ :=
      Multiobjective.exists_unit_asymptotic_dir_of_not_isBounded hSnb
    have hSK : S ⊆ asymptoticCone ℝ K :=
      sublevelSection_subset (asymptoticCone ℝ K) (vecRecessionPoly f) v₀
    have hxStar_coneK : xStar ∈ asymptoticCone ℝ K := by
      have hxStar_idem : xStar ∈ asymptoticCone ℝ (asymptoticCone ℝ K) :=
        asymptoticCone_mono hSK hxStar_coneS
      rwa [asymptoticCone_idem] at hxStar_idem
    have hxStar_nonpos : ∀ i : Fin s, evalVecPoly (vecRecessionPoly f) xStar i ≤ 0 := by
      intro i
      have hcont_i : Continuous (fun z ↦ evalVecPoly (vecRecessionPoly f) z i) :=
        (continuous_apply i).comp (continuous_evalVecPoly (vecRecessionPoly f))
      have hlim_lhs : Tendsto (fun k ↦ evalVecPoly (vecRecessionPoly f) (‖xSeq k‖⁻¹ • xSeq k) i)
          atTop (𝓝 (evalVecPoly (vecRecessionPoly f) xStar i)) :=
        (hcont_i.continuousAt.tendsto).comp hx_unit
      have hpow_top : Tendsto (fun k ↦ ‖xSeq k‖ ^ (f i).totalDegree) atTop atTop :=
        (tendsto_pow_atTop (Nat.one_le_iff_ne_zero.mp (hdeg i))).comp hxtop
      have hlim_rhs : Tendsto
          (fun k ↦ evalVecPoly (vecRecessionPoly f) v₀ i / ‖xSeq k‖ ^ (f i).totalDegree)
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hpow_top
      refine le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun k ↦ ?_
      have hxk_le : evalVecPoly (vecRecessionPoly f) (xSeq k) i ≤
          evalVecPoly (vecRecessionPoly f) v₀ i := (mem_sublevelSection_iff.mp (hxS k)).2 i
      have hxk_pos : 0 < ‖xSeq k‖ := norm_pos_iff.mpr (hxne k)
      rw [evalVecPoly_vecRecessionPoly_smul, inv_pow, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hxk_le (pow_nonneg hxk_pos.le _)
    have hxStar_zero : xStar = 0 := hnonpos xStar hxStar_coneK hxStar_nonpos
    rw [hxStar_zero, norm_zero] at hxStar_norm
    norm_num at hxStar_norm
  have hScomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hScl hSbdd
  let F : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ∑ j : Fin s, (1 : ℝ) * evalVecPoly (vecRecessionPoly f) x j
  have hFcont : Continuous F :=
    continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp (continuous_evalVecPoly (vecRecessionPoly f)))
  obtain ⟨yStar, hyS, hyMin⟩ := hScomp.exists_isMinOn ⟨v₀, hv₀S⟩ hFcont.continuousOn
  have hy_pareto : yStar ∈ paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) :=
    mem_paretoSolSet_of_mem_scalarSolSet_sublevelSection (fun _ ↦ zero_lt_one)
      (mem_scalarSolSet_iff.mpr ⟨hyS, hyMin⟩)
  have hy_zero : yStar = 0 := Set.mem_singleton_iff.mp (hsub hy_pareto)
  have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := hy_zero ▸ hyS
  have h0_le : evalVecPoly (vecRecessionPoly f) 0 i₀ ≤ evalVecPoly (vecRecessionPoly f) v₀ i₀ :=
    (mem_sublevelSection_iff.mp h0S).2 i₀
  rw [evalVecPoly_vecRecessionPoly_zero (hdeg i₀)] at h0_le
  exact not_lt_of_ge h0_le hv₀_neg

/-- Componentwise scalar characterization of `SOL^w(K_∞, f^∞) = {0}`: for `s ≥ 1` and
componentwise degrees at least `1`, `SOL^w(K_∞, f^∞) = {0}` if and only if
`SOL(K_∞, f_i^∞) = {0}` for every `i`. -/
theorem weakParetoSolSet_asymptoticCone_eq_singleton_zero_iff {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hdeg : ∀ i, 1 ≤ (f i).totalDegree) :
    weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} ↔
      ∀ i : Fin s,
        polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i)) = {0} := by
  constructor
  · intro hweak
    have h0_weak : (0 : EuclideanSpace ℝ (Fin n)) ∈
        weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := hweak ▸ rfl
    have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ asymptoticCone ℝ K :=
      (weakParetoSolSet_subset _ _) h0_weak
    have hsub : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) ⊆ {0} :=
      (paretoSolSet_subset_weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f)).trans
        hweak.subset
    have hnonpos : ∀ xStar ∈ asymptoticCone ℝ K,
        (∀ i, evalVecPoly (vecRecessionPoly f) xStar i ≤ 0) → xStar = 0 := by
      intro xStar hxStar_cone hxStar_le
      have hxStar_weak : xStar ∈ weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := by
        rw [mem_weakParetoSolSet_iff]
        refine ⟨hxStar_cone, fun y hy ↦ ?_⟩
        obtain ⟨i, hi⟩ := (mem_weakParetoSolSet_iff.mp h0_weak).2 y hy
        rw [evalVecPoly_vecRecessionPoly_zero (hdeg i)] at hi
        exact ⟨i, (hxStar_le i).trans hi⟩
      rw [hweak] at hxStar_weak
      exact Set.mem_singleton_iff.mp hxStar_weak
    have hne := nonempty_polyScalarSolSet_of_sub_zero_of_nonpos_eq_zero hdeg h0K hsub hnonpos
    intro i
    have hsub_i : polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i)) ⊆ {0} :=
      (polyScalarSolSet_subset_weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) i).trans
        hweak.subset
    obtain ⟨z, hz⟩ := hne i
    have hz0 : z = 0 := Set.mem_singleton_iff.mp (hsub_i hz)
    exact Set.Subset.antisymm hsub_i (Set.singleton_subset_iff.mpr (hz0 ▸ hz))
  · intro hscalar
    have h0_scalar : ∀ i : Fin s, (0 : EuclideanSpace ℝ (Fin n)) ∈
        polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i)) := fun i ↦
      (hscalar i) ▸ rfl
    have h0_weak : (0 : EuclideanSpace ℝ (Fin n)) ∈
        weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) :=
      polyScalarSolSet_subset_weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) 0
        (h0_scalar 0)
    refine Set.Subset.antisymm (fun v₀ hv₀ ↦ ?_) (Set.singleton_subset_iff.mpr h0_weak)
    have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ asymptoticCone ℝ K :=
      (polyScalarSolSet_subset _ _) (h0_scalar 0)
    obtain ⟨i₀, hi₀⟩ := (mem_weakParetoSolSet_iff.mp hv₀).2 0 h0K
    have hv₀_scalar : v₀ ∈
        polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i₀)) := by
      rw [mem_polyScalarSolSet_iff_forall_le]
      refine ⟨hv₀.1, fun y hy ↦ ?_⟩
      have h0_min := (mem_polyScalarSolSet_iff_forall_le.mp (h0_scalar i₀)).2 y hy
      exact le_trans hi₀ h0_min
    rw [hscalar i₀] at hv₀_scalar
    exact hv₀_scalar

/-- If every component of `f` has degree at least `1` and `SOL^s(K_∞, f^∞) = {0}`, then every
scalar asymptotic subproblem `SOL(K_∞, f_i^∞)` is nonempty. -/
theorem nonempty_polyScalarSolSet_asymptoticCone_of_paretoSolSet_eq_singleton_zero {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hsol : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}) :
    ∀ i : Fin s,
      (polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i))).Nonempty := by
  have h0_pareto : (0 : EuclideanSpace ℝ (Fin n)) ∈
      paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := hsol ▸ rfl
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ asymptoticCone ℝ K :=
    (paretoSolSet_subset _ _) h0_pareto
  refine nonempty_polyScalarSolSet_of_sub_zero_of_nonpos_eq_zero hdeg h0K hsol.subset ?_
  intro xStar hxStar_cone hxStar_le
  have hxStar_eq : ∀ i, evalVecPoly (vecRecessionPoly f) xStar i = 0 := by
    intro i
    refine le_antisymm (hxStar_le i) ?_
    by_contra hlt
    push Not at hlt
    refine (mem_paretoSolSet_iff.mp h0_pareto).2 xStar hxStar_cone ⟨fun j ↦ ?_, i, ?_⟩
    · rw [evalVecPoly_vecRecessionPoly_zero (hdeg j)]
      exact hxStar_le j
    · rw [evalVecPoly_vecRecessionPoly_zero (hdeg i)]
      exact hlt
  have hxStar_pareto : xStar ∈ paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := by
    rw [mem_paretoSolSet_iff]
    refine ⟨hxStar_cone, fun y hy ⟨hle, i, hlt⟩ ↦ ?_⟩
    refine (mem_paretoSolSet_iff.mp h0_pareto).2 y hy ⟨fun j ↦ ?_, i, ?_⟩
    · rw [evalVecPoly_vecRecessionPoly_zero (hdeg j), ← hxStar_eq j]
      exact hle j
    · rw [evalVecPoly_vecRecessionPoly_zero (hdeg i), ← hxStar_eq i]
      exact hlt
  rw [hsol] at hxStar_pareto
  exact Set.mem_singleton_iff.mp hxStar_pareto

/-- Characterization of simultaneous strong regularity and lower boundedness: when `K` is nonempty
and closed, `s ≥ 1`, and every component of `f` has degree at least `1`, `PVOP(K, f)` is strongly
regular and `f` is bounded from below on `K` if and only if `SOL(K_∞, f_i^∞) = {0}` for all
`i`. -/
theorem isStronglyRegular_and_isVecBoundedBelowOn_iff {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree) :
    (IsStronglyRegular K f ∧ IsVecBoundedBelowOn K (evalVecPoly f)) ↔
      ∀ i : Fin s,
        polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i)) = {0} := by
  constructor
  · rintro ⟨hreg, hbdd⟩
    have h0_pareto := zero_mem_paretoSolSet_asymptoticCone_of_isVecBoundedBelowOn hKne hdeg hbdd
    have h0_weak := paretoSolSet_subset_weakParetoSolSet _ _ h0_pareto
    have hne : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ⟨0, h0_weak⟩
    have hweak_eq : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} :=
      ((isStronglyRegular_iff_empty_or_singleton_zero hKne hdeg).mp hreg).resolve_left hne
    exact (weakParetoSolSet_asymptoticCone_eq_singleton_zero_iff hdeg).mp hweak_eq
  · intro hscalar
    have hweak_eq := (weakParetoSolSet_asymptoticCone_eq_singleton_zero_iff hdeg).mpr hscalar
    refine ⟨(isStronglyRegular_iff_empty_or_singleton_zero hKne hdeg).mpr (Or.inr hweak_eq), ?_⟩
    rw [isVecBoundedBelowOn_iff_forall_bddBelow]
    intro i₀
    by_contra hnot_bdd
    have hex : ∀ k : ℕ, ∃ x ∈ K, evalVecPoly f x i₀ ≤ -(k : ℝ) := by
      intro k
      by_contra h
      push Not at h
      refine hnot_bdd ⟨-(k : ℝ), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (h x hx).le
    choose xSeq hxK hx_le using hex
    by_cases hrange_bdd : Bornology.IsBounded (Set.range xSeq)
    · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hrange_bdd
      have hKball_cl : IsClosed (K ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
        hKcl.inter Metric.isClosed_closedBall
      have hKball_bdd : Bornology.IsBounded
          (K ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
        Metric.isBounded_closedBall.subset Set.inter_subset_right
      have hKball_comp : IsCompact (K ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
        Metric.isCompact_of_isClosed_isBounded hKball_cl hKball_bdd
      have hcont : Continuous (fun z ↦ evalVecPoly f z i₀) :=
        (continuous_apply i₀).comp (continuous_evalVecPoly f)
      obtain ⟨C, hC⟩ := hKball_comp.bddBelow_image hcont.continuousOn
      obtain ⟨k, hk⟩ := exists_nat_gt (-C)
      have hxk_mem : xSeq k ∈ K ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
        refine ⟨hxK k, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hR (xSeq k) ⟨k, rfl⟩
      have hC_le : C ≤ evalVecPoly f (xSeq k) i₀ := hC ⟨xSeq k, hxk_mem, rfl⟩
      linarith [hx_le k]
    · obtain ⟨ySeq, v, hy_range, hy_ne, hy_top, hv_cone_range, hv_norm, hy_unit⟩ :=
        Multiobjective.exists_unit_asymptotic_dir_of_not_isBounded hrange_bdd
      have hrange_sub : Set.range xSeq ⊆ K := by
        rintro _ ⟨k, rfl⟩
        exact hxK k
      have hv_coneK : v ∈ asymptoticCone ℝ K := asymptoticCone_mono hrange_sub hv_cone_range
      have hlim_div : Tendsto (fun m ↦ evalVecPoly f (ySeq m) i₀ / ‖ySeq m‖ ^ (f i₀).totalDegree)
          atTop (𝓝 (evalVecPoly (vecRecessionPoly f) v i₀)) :=
        tendsto_evalVecPoly_div_pow_vecRecessionPoly_of_tendsto f hy_top hy_unit i₀
      have hdiv_nonpos : ∀ m : ℕ,
          evalVecPoly f (ySeq m) i₀ / ‖ySeq m‖ ^ (f i₀).totalDegree ≤ 0 := fun m ↦ by
        obtain ⟨k, hk⟩ := hy_range m
        have hym_nonpos : evalVecPoly f (ySeq m) i₀ ≤ 0 := by
          rw [← hk]
          exact (hx_le k).trans (neg_nonpos.mpr (Nat.cast_nonneg k))
        exact div_nonpos_of_nonpos_of_nonneg hym_nonpos (pow_nonneg (norm_nonneg _) _)
      have hv_nonpos : evalVecPoly (vecRecessionPoly f) v i₀ ≤ 0 :=
        le_of_tendsto hlim_div (Eventually.of_forall hdiv_nonpos)
      have h0_scalar : (0 : EuclideanSpace ℝ (Fin n)) ∈
          polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i₀)) :=
        (hscalar i₀) ▸ rfl
      have hv_scalar : v ∈
          polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i₀)) := by
        rw [mem_polyScalarSolSet_iff_forall_le]
        refine ⟨hv_coneK, fun y hy ↦ ?_⟩
        have h0_le : MvPolynomial.eval (WithLp.ofLp 0) (MvPolynomial.recessionPoly (f i₀)) ≤
            MvPolynomial.eval (WithLp.ofLp y) (MvPolynomial.recessionPoly (f i₀)) :=
          (mem_polyScalarSolSet_iff_forall_le.mp h0_scalar).2 y hy
        rw [WithLp.ofLp_zero, MvPolynomial.eval_recessionPoly_zero
          (lt_of_lt_of_le Nat.zero_lt_one (hdeg i₀))] at h0_le
        simpa only [evalVecPoly_apply, vecRecessionPoly_apply] using hv_nonpos.trans h0_le
      rw [hscalar i₀, Set.mem_singleton_iff] at hv_scalar
      rw [hv_scalar, norm_zero] at hv_norm
      norm_num at hv_norm

end ConditionsForRegularity

/-! ### Subsection 3.2: Regularity and `R₀`-property -/

section RegularityAndR0Property

/-- First-order weak variational inequality for convex weak Pareto optima: if `C` is convex and
`vStar ∈ SOL^w(C, p)`, then for every `x ∈ C`, `∇p(vStar)(x - vStar) ∉ -int ℝ^s_+`. -/
theorem weakVariationalInequality_of_mem_weakParetoSolSet {n s : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCconv : Convex ℝ C)
    {p : Fin s → MvPolynomial (Fin n) ℝ} {vStar : EuclideanSpace ℝ (Fin n)}
    (hv : vStar ∈ weakParetoSolSet C p) :
    ∀ x ∈ C, ¬ ∀ i : Fin s, gradVecPoly p vStar (x - vStar) i < 0 := by
  intro x hx hneg
  have hev_i : ∀ i : Fin s, ∀ᶠ t : ℝ in 𝓝[>] 0,
      evalVecPoly p (vStar + t • (x - vStar)) i < evalVecPoly p vStar i := fun i ↦ by
    have hpath : HasDerivAt (fun t : ℝ ↦ vStar + t • (x - vStar)) (x - vStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - vStar)).const_add vStar
    have hcomp := (MvPolynomial.differentiable_eval_euclidean
      (p i) vStar).hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)
    have hslope := hcomp.tendsto_slope_zero_right
    have hsl_neg : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ * (evalVecPoly p (vStar + t • (x - vStar)) i - evalVecPoly p vStar i) < 0 := by
      have hlt : gradVecPoly p vStar (x - vStar) i < 0 := hneg i
      rw [gradVecPoly_apply] at hlt
      simpa only [Function.comp_apply, evalVecPoly_apply, smul_eq_mul, zero_add, add_zero,
        zero_smul] using hslope.eventually (Iio_mem_nhds hlt)
    filter_upwards [hsl_neg, self_mem_nhdsWithin] with t ht_neg ht_pos
    have hsub_neg : evalVecPoly p (vStar + t • (x - vStar)) i - evalVecPoly p vStar i < 0 := by
      nlinarith [inv_pos.mpr ht_pos, mul_inv_cancel₀ ht_pos.ne']
    linarith
  have hev_all : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ i : Fin s, evalVecPoly p (vStar + t • (x - vStar)) i < evalVecPoly p vStar i :=
    Filter.eventually_all.mpr hev_i
  obtain ⟨t, ht_Ioo, ht_lt⟩ := Filter.Eventually.exists
    (Filter.inter_mem (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)) hev_all)
  have hmemC : vStar + t • (x - vStar) ∈ C := by
    have heq : vStar + t • (x - vStar) = (1 - t) • vStar + t • x := by module
    rw [heq]
    exact hCconv hv.1 hx (sub_nonneg.mpr ht_Ioo.2.le) ht_Ioo.1.le (sub_add_cancel 1 t)
  obtain ⟨i, hi⟩ := (mem_weakParetoSolSet_iff.mp hv).2 (vStar + t • (x - vStar)) hmemC
  exact not_lt_of_ge hi (ht_lt i)

/-- Under convexity of `K`, every weak Pareto efficient direction `vStar ∈ SOL^w(K_∞, f^∞)` is a
solution of `WVCP(K_∞, ∇f^∞)`. -/
theorem mem_wvcpSolSet_of_mem_weakParetoSolSet {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKconv : Convex ℝ K) {vStar : EuclideanSpace ℝ (Fin n)}
    (hv : vStar ∈ weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f)) :
    vStar ∈ wvcpSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := by
  have hCconv : Convex ℝ (asymptoticCone ℝ K) := hKconv.asymptoticCone
  rw [mem_wvcpSolSet_iff]
  refine ⟨hv.1, ?_, ?_⟩
  · rw [mem_weakDualCone_iff]
    intro y hy
    have hsum_mem : vStar + y ∈ asymptoticCone ℝ K := by
      have hmid : (1 / 2 : ℝ) • vStar + (1 / 2 : ℝ) • y ∈ asymptoticCone ℝ K :=
        hCconv hv.1 hy (by norm_num) (by norm_num) (by norm_num)
      have h2 := smul_mem_asymptoticCone (by norm_num : (0 : ℝ) ≤ 2) hmid
      have heq : (2 : ℝ) • ((1 / 2 : ℝ) • vStar + (1 / 2 : ℝ) • y) = vStar + y := by module
      rwa [heq] at h2
    have hvi := weakVariationalInequality_of_mem_weakParetoSolSet hCconv hv (vStar + y) hsum_mem
    simpa only [add_sub_cancel_left] using hvi
  · have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ asymptoticCone ℝ K := by
      simpa only [zero_smul] using smul_mem_asymptoticCone (le_refl (0 : ℝ)) hv.1
    have hvi := weakVariationalInequality_of_mem_weakParetoSolSet hCconv hv 0 h0_mem
    simpa only [zero_sub, map_neg, neg_apply, Pi.neg_apply, neg_lt_zero] using hvi

/-- For `s ≥ 1` and componentwise degrees at least `1`, if `SOL^w(K_∞, f^∞) = {0}`, then
`WVCP(K_∞, ∇f^∞)` is of type `R₀` (even without convexity of `K`). -/
theorem isWVCPTypeR0_of_weakParetoSolSet_eq_singleton_zero {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hsol : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}) :
    IsWVCPTypeR0 K f := by
  have hscalar := (weakParetoSolSet_asymptoticCone_eq_singleton_zero_iff hdeg).mp hsol
  have h0_weak : (0 : EuclideanSpace ℝ (Fin n)) ∈
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := hsol ▸ rfl
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ asymptoticCone ℝ K :=
    (weakParetoSolSet_subset _ _) h0_weak
  rw [isWVCPTypeR0_iff]
  refine Set.Subset.antisymm (fun v hv ↦ ?_) ?_
  · by_contra hv0
    rw [Set.mem_singleton_iff] at hv0
    rw [mem_wvcpSolSet_iff] at hv
    refine hv.2.2 fun i ↦ ?_
    rw [gradVecPoly_vecRecessionPoly_self]
    have h0_sc : (0 : EuclideanSpace ℝ (Fin n)) ∈
        polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i)) :=
      (hscalar i) ▸ rfl
    have hv_not_sc : v ∉
        polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i)) := by
      rw [hscalar i]
      exact hv0
    have hv_gt : 0 < evalVecPoly (vecRecessionPoly f) v i := by
      by_contra hle
      push Not at hle
      refine hv_not_sc ?_
      rw [mem_polyScalarSolSet_iff_forall_le]
      refine ⟨hv.1, fun y hy ↦ ?_⟩
      have h0_le : MvPolynomial.eval (WithLp.ofLp 0) (MvPolynomial.recessionPoly (f i)) ≤
          MvPolynomial.eval (WithLp.ofLp y) (MvPolynomial.recessionPoly (f i)) :=
        (mem_polyScalarSolSet_iff_forall_le.mp h0_sc).2 y hy
      rw [WithLp.ofLp_zero, MvPolynomial.eval_recessionPoly_zero
        (lt_of_lt_of_le Nat.zero_lt_one (hdeg i))] at h0_le
      simpa only [evalVecPoly_apply, vecRecessionPoly_apply] using hle.trans h0_le
    have hdeg_pos : (0 : ℝ) < ((f i).totalDegree : ℝ) := Nat.cast_pos.mpr (hdeg i)
    exact mul_pos hdeg_pos hv_gt
  · rw [Set.singleton_subset_iff, mem_wvcpSolSet_iff]
    refine ⟨h0K, ?_, ?_⟩
    · rw [mem_weakDualCone_iff]
      intro y hy
      have hy_nonneg : ∀ i : Fin s, 0 ≤ (gradVecPoly (vecRecessionPoly f) 0) y i := by
        intro i
        have hpath : HasDerivAt (fun t : ℝ ↦ (0 : EuclideanSpace ℝ (Fin n)) + t • y) y 0 := by
          simpa using
            ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add (0 : EuclideanSpace ℝ (Fin n))
        have hcomp := (MvPolynomial.differentiable_eval_euclidean
          (vecRecessionPoly f i) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)
        have hslope := hcomp.tendsto_slope_zero_right
        have h0_sc : (0 : EuclideanSpace ℝ (Fin n)) ∈
            polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f i)) :=
          (hscalar i) ▸ rfl
        have hev_nonneg : ∀ᶠ t : ℝ in 𝓝[>] 0,
            0 ≤ t⁻¹ * (evalVecPoly (vecRecessionPoly f) (0 + t • y) i -
              evalVecPoly (vecRecessionPoly f) 0 i) := by
          filter_upwards [self_mem_nhdsWithin] with t ht_pos
          have hty_mem : t • y ∈ asymptoticCone ℝ K := smul_mem_asymptoticCone ht_pos.le hy
          have h0_le := (mem_polyScalarSolSet_iff_forall_le.mp h0_sc).2 (t • y) hty_mem
          rw [WithLp.ofLp_zero, MvPolynomial.eval_recessionPoly_zero
            (lt_of_lt_of_le Nat.zero_lt_one (hdeg i))] at h0_le
          rw [zero_add, evalVecPoly_vecRecessionPoly_zero (hdeg i), sub_zero,
            evalVecPoly_apply, vecRecessionPoly_apply]
          exact mul_nonneg (inv_pos.mpr ht_pos).le h0_le
        rw [gradVecPoly_apply, vecRecessionPoly_apply]
        refine ge_of_tendsto ?_ hev_nonneg
        simpa only [Function.comp_apply, evalVecPoly_apply, vecRecessionPoly_apply, smul_eq_mul,
          zero_add, add_zero, zero_smul] using hslope
      intro hlt
      exact not_lt_of_ge (hy_nonneg 0) (hlt 0)
    · intro hpos
      have h0 := hpos 0
      simp only [map_zero, Pi.zero_apply, lt_self_iff_false] at h0

/-- Under convexity of `K`, if `WVCP(K_∞, ∇f^∞)` is of type `R₀`, then `PVOP(K, f)` is
strongly regular. -/
theorem isStronglyRegular_of_isWVCPTypeR0 {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKconv : Convex ℝ K) (hR0 : IsWVCPTypeR0 K f) :
    IsStronglyRegular K f := by
  rw [isStronglyRegular_iff_subset_singleton_zero]
  intro vStar hv
  have hwvcp := mem_wvcpSolSet_of_mem_weakParetoSolSet hKconv hv
  rwa [isWVCPTypeR0_iff.mp hR0] at hwvcp

/-- Combined complementarity regularity criterion under convexity of `K`: if `SOL^w(K_∞, f^∞) = {0}`
then `WVCP(K_∞, ∇f^∞)` is of type `R₀`, and conversely if `WVCP(K_∞, ∇f^∞)` is of type `R₀` then
`PVOP(K, f)` is strongly regular. -/
theorem isWVCPTypeR0_and_isStronglyRegular_of_convex {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKconv : Convex ℝ K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree) :
    (weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} → IsWVCPTypeR0 K f) ∧
      (IsWVCPTypeR0 K f → IsStronglyRegular K f) :=
  ⟨isWVCPTypeR0_of_weakParetoSolSet_eq_singleton_zero hdeg,
    isStronglyRegular_of_isWVCPTypeR0 hKconv⟩

/-- When `K` is nonempty and convex, every component of `f` has degree at least `1`, `f` is
bounded from below on `K`, and `WVCP(K_∞, ∇f^∞)` is of type `R₀`, we have `SOL^s(K_∞, f^∞) = {0}`.
-/
theorem paretoSolSet_asymptoticCone_eq_singleton_zero_of_isWVCPTypeR0 {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (hKne : K.Nonempty) (hKconv : Convex ℝ K) (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hbdd : IsVecBoundedBelowOn K (evalVecPoly f)) (hR0 : IsWVCPTypeR0 K f) :
    paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} := by
  have hs_ne : s ≠ 0 := by
    intro hs
    subst hs
    have h0_wvcp : (0 : EuclideanSpace ℝ (Fin n)) ∈
        wvcpSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := (isWVCPTypeR0_iff.mp hR0) ▸ rfl
    have hnot := (mem_wvcpSolSet_iff.mp h0_wvcp).2.2
    exact hnot (fun i ↦ Fin.elim0 i)
  let _ : NeZero s := ⟨hs_ne⟩
  have hweak : IsWeaklyRegular K f := (isStronglyRegular_of_isWVCPTypeR0 hKconv hR0).isWeaklyRegular
  have hsub := isWeaklyRegular_iff_subset_singleton_zero.mp hweak
  have h0_pareto := zero_mem_paretoSolSet_asymptoticCone_of_isVecBoundedBelowOn hKne hdeg hbdd
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr h0_pareto)

end RegularityAndR0Property

/-! ### Illustrative and separating examples (§3) -/

section Section3Examples

private lemma recessionPoly_add_tail_eq {n : ℕ} {pLead pTail : MvPolynomial (Fin n) ℝ} {d : ℕ}
    (hpLead_hom : pLead.IsHomogeneous d) (hpLead_ne : pLead ≠ 0)
    (hpTail_deg : pTail.totalDegree < d) :
    (pLead + pTail).totalDegree = d ∧ MvPolynomial.recessionPoly (pLead + pTail) = pLead := by
  have hpLead_deg : pLead.totalDegree = d := hpLead_hom.totalDegree hpLead_ne
  have hlt : pTail.totalDegree < pLead.totalDegree := hpLead_deg ▸ hpTail_deg
  refine ⟨(MvPolynomial.totalDegree_add_eq_left_of_lt hlt).trans hpLead_deg, ?_⟩
  rw [MvPolynomial.recessionPoly_add_of_totalDegree_lt hlt,
    MvPolynomial.recessionPoly_eq_self_of_isHomogeneous hpLead_hom hpLead_ne]

private lemma totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree ≤ p.totalDegree := by
  simpa only [neg_one_smul] using MvPolynomial.totalDegree_smul_le (-1 : ℝ) p

private lemma totalDegree_sub_le_max {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ (totalDegree_neg_le q))

private lemma asymptoticCone_eq_self_of_nonempty_closed_convex_cone {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    (hKadd : ∀ x ∈ K, ∀ v ∈ K, ∀ t : ℝ, 0 ≤ t → x + t • v ∈ K) :
    asymptoticCone ℝ K = K := by
  have heq := (asymptoticCone_eq_recessionCone_of_convex ⟨0, hK0⟩ hKcl hKconv).2
  rw [heq]
  ext v
  simp only [SetLike.mem_coe, Set.mem_recessionCone]
  constructor
  · intro hv
    simpa only [zero_add, one_smul] using hv 0 hK0 1 zero_le_one
  · intro hv x hx t ht
    exact hKadd x hx v hv t ht

private lemma convex_and_asymptoticCone_nonnegOrthant :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    Convex ℝ K ∧ asymptoticCone ℝ K = K := by
  intro K
  have hKconv : Convex ℝ K := fun x hx y hy a b ha hb _ ↦
    ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  refine ⟨hKconv, ?_⟩
  refine asymptoticCone_eq_self_of_nonempty_closed_convex_cone (by simp [K]) ?_ hKconv ?_
  · have heq : K = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩
        {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} := rfl
    rw [heq]
    exact (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
  · intro x hx v hv t ht
    exact ⟨add_nonneg hx.1 (mul_nonneg ht hv.1), add_nonneg hx.2 (mul_nonneg ht hv.2)⟩

/-- Concrete bivariate example with empty weak Pareto asymptotic solution set `SOL^w(K_∞, f^∞) = ∅`:
`f(x₁, x₂) = (x₁³ - x₁² x₂ - 3x₁ + 2x₂ + 1, -x₂² - x₁ x₂ + x₁ - 1)` on
`K = {(x₁, x₂) : x₁ ≥ 0, x₂ - x₁ ≥ 0}`. -/
theorem example_emptyex_weakParetoSolSet_eq_empty :
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![
      MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
        MvPolynomial.C 3 * MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 +
        MvPolynomial.C 1,
      -(MvPolynomial.X 1 ^ 2) - MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 0 - MvPolynomial.C 1]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 - x 0}
    asymptoticCone ℝ K = K ∧
      vecRecessionPoly f 0 = MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ∧
      vecRecessionPoly f 1 = -(MvPolynomial.X 1 ^ 2) - MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉
        weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) ∧
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅ := by
  intro f K
  have hK_cone : asymptoticCone ℝ K = K := by
    refine asymptoticCone_eq_self_of_nonempty_closed_convex_cone (by simp [K]) ?_ ?_ ?_
    · have heq : K = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩
          {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 - x 0} := rfl
      rw [heq]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
      · exact isClosed_le continuous_const
          ((EuclideanSpace.proj (1 : Fin 2)).continuous.sub
            (EuclideanSpace.proj (0 : Fin 2)).continuous)
    · intro x hx y hy a b ha hb _
      refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.2, hy.2]
    · intro x hx v hv t ht
      refine ⟨?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg hx.1 (mul_nonneg ht hv.1)
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [hx.2, hv.2]
  have hrec0 : (f 0).totalDegree = 3 ∧
      vecRecessionPoly f 0 = MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := by
    let pLead : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1
    let pTail : MvPolynomial (Fin 2) ℝ :=
      -(MvPolynomial.C 3 * MvPolynomial.X 0) + MvPolynomial.C 2 * MvPolynomial.X 1 +
        MvPolynomial.C 1
    have hsplit : f 0 = pLead + pTail := by
      simp only [f, Matrix.cons_val_zero, pLead, pTail]
      ring
    have hhom : pLead.IsHomogeneous 3 :=
      (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 3).sub
        ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 2).mul (MvPolynomial.isHomogeneous_X ℝ 1))
    have hne : pLead ≠ 0 := by
      intro h0
      have h0' : MvPolynomial.eval (![(1 : ℝ), 2]) pLead = 0 := by
        rw [h0]; simp
      simp only [pLead, map_sub, map_pow, map_mul, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0'
      norm_num at h0'
    have htail : pTail.totalDegree < 3 := by
      have h1 : (-(MvPolynomial.C 3 * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ)).totalDegree ≤
          1 := by
        refine (totalDegree_neg_le _).trans ?_
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      have h2 : (MvPolynomial.C 2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤
          1 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      have h3 : (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have hle : pTail.totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_add _ _).trans
          (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)) h3)
      omega
    rw [vecRecessionPoly_apply, hsplit]
    exact recessionPoly_add_tail_eq hhom hne htail
  have hrec1 : (f 1).totalDegree = 2 ∧
      vecRecessionPoly f 1 = -(MvPolynomial.X 1 ^ 2) - MvPolynomial.X 0 * MvPolynomial.X 1 := by
    let pLead : MvPolynomial (Fin 2) ℝ :=
      -(MvPolynomial.X 1 ^ 2) - MvPolynomial.X 0 * MvPolynomial.X 1
    let pTail : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.C 1
    have hsplit : f 1 = pLead + pTail := by
      simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, pLead, pTail]
      ring
    have hhom : pLead.IsHomogeneous 2 :=
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 2).neg.sub
        ((MvPolynomial.isHomogeneous_X ℝ 0).mul (MvPolynomial.isHomogeneous_X ℝ 1))
    have hne : pLead ≠ 0 := by
      intro h0
      have h0' : MvPolynomial.eval (![(1 : ℝ), 2]) pLead = 0 := by
        rw [h0]; simp
      simp only [pLead, map_sub, map_neg, map_pow, map_mul, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0'
      norm_num at h0'
    have htail : pTail.totalDegree < 2 := by
      have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have h2 : (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have hle : pTail.totalDegree ≤ 1 := (totalDegree_sub_le_max _ _).trans (max_le h1 h2)
      omega
    rw [vecRecessionPoly_apply, hsplit]
    exact recessionPoly_add_tail_eq hhom hne htail
  have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := by
    intro h0
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    have hvK : v ∈ asymptoticCone ℝ K := by
      rw [hK_cone]
      simp only [K, Set.mem_ofPred_eq, v, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    obtain ⟨i, hi⟩ := (mem_weakParetoSolSet_iff.mp h0).2 v hvK
    fin_cases i
    · simp only [Fin.zero_eta, evalVecPoly_apply, hrec0.2, map_sub, map_pow, map_mul,
        MvPolynomial.eval_X, WithLp.ofLp_zero, Pi.zero_apply, v, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hi
      norm_num at hi
    · simp only [Fin.mk_one, evalVecPoly_apply, hrec1.2, map_sub, map_neg, map_pow, map_mul,
        MvPolynomial.eval_X, WithLp.ofLp_zero, Pi.zero_apply, v, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hi
      norm_num at hi
  have hdeg : ∀ i : Fin 2, 1 ≤ (f i).totalDegree := fun i ↦ by
    fin_cases i
    · simp [hrec0.1]
    · simp [hrec1.1]
  have hempty : weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = ∅ :=
    (weakParetoSolSet_asymptoticCone_eq_empty_iff ⟨0, by simp [K]⟩ hdeg).mpr h0_not
  exact ⟨hK_cone, hrec0.2, hrec1.2, h0_not, hempty⟩

/-- Concrete example showing `SOL^s(K_∞, f^∞) = {0}` does not imply `SOL(K_∞, f_i^∞) = {0}` for
every `i`: `f(x₁, x₂) = (x₁³ - x₂ + 1, x₂³ - x₁ - 1)` on `K = ℝ²_+`. -/
theorem example_paretoSolSet_singleton_zero_not_scalar_singleton_zero :
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![
      MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 + MvPolynomial.C 1,
      MvPolynomial.X 1 ^ 3 - MvPolynomial.X 0 - MvPolynomial.C 1]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    asymptoticCone ℝ K = K ∧
      vecRecessionPoly f 0 = MvPolynomial.X 0 ^ 3 ∧
      vecRecessionPoly f 1 = MvPolynomial.X 1 ^ 3 ∧
      paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} ∧
      polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f 0)) ≠ {0} ∧
      polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f 1)) ≠ {0} := by
  intro f K
  have hK_cone : asymptoticCone ℝ K = K := convex_and_asymptoticCone_nonnegOrthant.2
  have hrec0 : vecRecessionPoly f 0 = MvPolynomial.X 0 ^ 3 := by
    let pLead : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 3
    let pTail : MvPolynomial (Fin 2) ℝ := -MvPolynomial.X 1 + MvPolynomial.C 1
    have hsplit : f 0 = pLead + pTail := by
      simp only [f, Matrix.cons_val_zero, pLead, pTail]; ring
    have hhom : pLead.IsHomogeneous 3 := MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 3
    have hne : pLead ≠ 0 := by
      intro h0
      have h0' : MvPolynomial.eval (![(1 : ℝ), 0]) pLead = 0 := by rw [h0]; simp
      simp only [pLead, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero] at h0'
      norm_num at h0'
    have htail : pTail.totalDegree < 3 := by
      have h1 : (-MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
        (totalDegree_neg_le _).trans (by simp)
      have h2 : (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have hle : pTail.totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)
      omega
    rw [vecRecessionPoly_apply, hsplit]
    exact (recessionPoly_add_tail_eq hhom hne htail).2
  have hrec1 : vecRecessionPoly f 1 = MvPolynomial.X 1 ^ 3 := by
    let pLead : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 ^ 3
    let pTail : MvPolynomial (Fin 2) ℝ := -MvPolynomial.X 0 - MvPolynomial.C 1
    have hsplit : f 1 = pLead + pTail := by
      simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, pLead, pTail]; ring
    have hhom : pLead.IsHomogeneous 3 := MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 3
    have hne : pLead ≠ 0 := by
      intro h0
      have h0' : MvPolynomial.eval (![(0 : ℝ), 1]) pLead = 0 := by rw [h0]; simp
      simp only [pLead, map_pow, MvPolynomial.eval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h0'
      norm_num at h0'
    have htail : pTail.totalDegree < 3 := by
      have h1 : (-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
        (totalDegree_neg_le _).trans (by simp)
      have h2 : (MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp
      have hle : pTail.totalDegree ≤ 1 := (totalDegree_sub_le_max _ _).trans (max_le h1 h2)
      omega
    rw [vecRecessionPoly_apply, hsplit]
    exact (recessionPoly_add_tail_eq hhom hne htail).2
  have hpareto : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} := by
    rw [hK_cone]
    ext x
    rw [mem_paretoSolSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxK, hnot⟩
      by_contra hx0
      have hle : ∀ i : Fin 2, evalVecPoly (vecRecessionPoly f) 0 i ≤
          evalVecPoly (vecRecessionPoly f) x i := fun i ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, evalVecPoly_apply, hrec0, map_pow, MvPolynomial.eval_X,
            WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          exact pow_nonneg hxK.1 3
        · simp only [Fin.mk_one, evalVecPoly_apply, hrec1, map_pow, MvPolynomial.eval_X,
            WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          exact pow_nonneg hxK.2 3
      have hex_lt : ∃ i : Fin 2, evalVecPoly (vecRecessionPoly f) 0 i <
          evalVecPoly (vecRecessionPoly f) x i := by
        by_cases hx0_zero : x 0 = 0
        · refine ⟨1, ?_⟩
          have hx1_ne : x 1 ≠ 0 := fun hx1_zero ↦ hx0 (by
            ext i; fin_cases i <;> simp [hx0_zero, hx1_zero])
          have hx1_pos : 0 < x 1 := lt_of_le_of_ne hxK.2 (Ne.symm hx1_ne)
          simp only [evalVecPoly_apply, hrec1, map_pow, MvPolynomial.eval_X,
            WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          exact pow_pos hx1_pos 3
        · refine ⟨0, ?_⟩
          have hx0_pos : 0 < x 0 := lt_of_le_of_ne hxK.1 (Ne.symm hx0_zero)
          simp only [evalVecPoly_apply, hrec0, map_pow, MvPolynomial.eval_X,
            WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          exact pow_pos hx0_pos 3
      exact hnot 0 (by simp [K]) ⟨hle, hex_lt⟩
    · rintro rfl
      refine ⟨by simp [K], fun y hy ⟨_, i, hlt⟩ ↦ ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, evalVecPoly_apply, hrec0, map_pow, MvPolynomial.eval_X,
          WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] at hlt
        linarith [pow_nonneg hy.1 3]
      · simp only [Fin.mk_one, evalVecPoly_apply, hrec1, map_pow, MvPolynomial.eval_X,
          WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] at hlt
        linarith [pow_nonneg hy.2 3]
  have hnot0 : polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f 0)) ≠ {0} := by
    intro h
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁_mem : e₁ ∈ polyScalarSolSet (asymptoticCone ℝ K)
        (MvPolynomial.recessionPoly (f 0)) := by
      rw [hK_cone, mem_polyScalarSolSet_iff_forall_le]
      refine ⟨by simp [K, e₁], fun y hy ↦ ?_⟩
      rw [← vecRecessionPoly_apply, hrec0]
      simp only [map_pow, MvPolynomial.eval_X, e₁, Matrix.cons_val_zero]
      norm_num
      exact pow_nonneg hy.1 3
    rw [h, Set.mem_singleton_iff] at he₁_mem
    have h1 := congrFun (congrArg WithLp.ofLp he₁_mem) 1
    simp [e₁] at h1
  have hnot1 : polyScalarSolSet (asymptoticCone ℝ K) (MvPolynomial.recessionPoly (f 1)) ≠ {0} := by
    intro h
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀_mem : e₀ ∈ polyScalarSolSet (asymptoticCone ℝ K)
        (MvPolynomial.recessionPoly (f 1)) := by
      rw [hK_cone, mem_polyScalarSolSet_iff_forall_le]
      refine ⟨by simp [K, e₀], fun y hy ↦ ?_⟩
      rw [← vecRecessionPoly_apply, hrec1]
      simp only [map_pow, MvPolynomial.eval_X, e₀, Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_num
      exact pow_nonneg hy.2 3
    rw [h, Set.mem_singleton_iff] at he₀_mem
    have h0 := congrFun (congrArg WithLp.ofLp he₀_mem) 0
    simp [e₀] at h0
  exact ⟨hK_cone, hrec0, hrec1, hpareto, hnot0, hnot1⟩

/-- Concrete example illustrating the `R₀` complementarity criterion for strong regularity:
`f(x₁, x₂) = (x₁² + x₂², x₂²)` on `K = {(x₁, x₂) : 0 ≤ x₁ ≤ x₂}` has `WVCP(K_∞, ∇f^∞)` of type
`R₀` and `PVOP(K, f)` strongly regular. -/
theorem example_isWVCPTypeR0_isStronglyRegular :
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 1 ^ 2]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ x 1}
    asymptoticCone ℝ K = K ∧ IsWVCPTypeR0 K f ∧ IsStronglyRegular K f := by
  intro f K
  have hKconv : Convex ℝ K := by
    intro x hx y hy a b ha hb _
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hx.2, hy.2]
  have hK_cone : asymptoticCone ℝ K = K := by
    refine asymptoticCone_eq_self_of_nonempty_closed_convex_cone (by simp [K]) ?_ hKconv ?_
    · have heq : K = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩
          {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ x 1} := rfl
      rw [heq]
      exact (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous
          (EuclideanSpace.proj (1 : Fin 2)).continuous)
    · intro x hx v hv t ht
      refine ⟨add_nonneg hx.1 (mul_nonneg ht hv.1), ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.2, hv.2]
  have hhom0 : (f 0).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 2).add
      (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 2)
  have hne0 : f 0 ≠ 0 := by
    intro h0
    have h0' : MvPolynomial.eval (![(1 : ℝ), 0]) (f 0) = 0 := by rw [h0]; simp
    simp only [f, Matrix.cons_val_zero, map_add, map_pow, MvPolynomial.eval_X] at h0'
    norm_num at h0'
  have hhom1 : (f 1).IsHomogeneous 2 := MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 2
  have hne1 : f 1 ≠ 0 := by
    intro h0
    have h0' : MvPolynomial.eval (![(0 : ℝ), 1]) (f 1) = 0 := by rw [h0]; simp
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, map_pow, MvPolynomial.eval_X] at h0'
    norm_num at h0'
  have hrec : vecRecessionPoly f = f := by
    funext i
    fin_cases i
    · exact MvPolynomial.recessionPoly_eq_self_of_isHomogeneous hhom0 hne0
    · exact MvPolynomial.recessionPoly_eq_self_of_isHomogeneous hhom1 hne1
  have hdeg0 : (f 0).totalDegree = 2 := hhom0.totalDegree hne0
  have hdeg1 : (f 1).totalDegree = 2 := hhom1.totalDegree hne1
  have h0_weak : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := by
    rw [hK_cone, mem_weakParetoSolSet_iff]
    refine ⟨by simp [K], fun x _ ↦ ⟨1, ?_⟩⟩
    simp only [evalVecPoly_apply, hrec, f, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_pow, MvPolynomial.eval_X, WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact sq_nonneg (x 1)
  have h0_wvcp := mem_wvcpSolSet_of_mem_weakParetoSolSet hKconv h0_weak
  have hR0 : IsWVCPTypeR0 K f := by
    rw [isWVCPTypeR0_iff]
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr h0_wvcp)
    rw [Set.mem_singleton_iff]
    rw [mem_wvcpSolSet_iff, hK_cone] at hx
    have hx_not_pos := hx.2.2
    have hself0 : (gradVecPoly (vecRecessionPoly f) x) x 0 = 2 * (x 0 ^ 2 + x 1 ^ 2) := by
      rw [gradVecPoly_vecRecessionPoly_self, hdeg0, evalVecPoly_apply, hrec]
      simp [f]
    have hself1 : (gradVecPoly (vecRecessionPoly f) x) x 1 = 2 * x 1 ^ 2 := by
      rw [gradVecPoly_vecRecessionPoly_self, hdeg1, evalVecPoly_apply, hrec]
      simp [f]
    have hx1_zero : x 1 = 0 := by
      by_contra hx1_ne
      apply hx_not_pos
      intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [hself0]
        positivity
      · rw [hself1]
        positivity
    have hx0_zero : x 0 = 0 := le_antisymm (hx1_zero ▸ hx.1.2) hx.1.1
    ext i
    fin_cases i <;> simp [hx0_zero, hx1_zero]
  exact ⟨hK_cone, hR0, isStronglyRegular_of_isWVCPTypeR0 hKconv hR0⟩

/-- Concrete example showing that type `R₀` is strictly stronger than `SOL^s(K_∞, f^∞) = {0}`
even under convexity and lower boundedness: `f(x₁, x₂) = (x₁², x₂²)` on `K = ℝ²_+` satisfies
`SOL^s(K_∞, f^∞) = {0}` and lower boundedness on `K`, yet `(0, 1) ≠ 0` belongs to
`SOL_{WVCP}(K_∞, ∇f^∞)`, so `WVCP(K_∞, ∇f^∞)` is not of type `R₀`. -/
theorem example_paretoSolSet_singleton_zero_not_isWVCPTypeR0 :
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ := ![
      MvPolynomial.X 0 ^ 2,
      MvPolynomial.X 1 ^ 2]
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    Convex ℝ K ∧
      asymptoticCone ℝ K = K ∧
      IsVecBoundedBelowOn K (evalVecPoly f) ∧
      paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} ∧
      (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ∈
        wvcpSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) \ {0} ∧
      ¬ IsWVCPTypeR0 K f := by
  intro f K
  have hKconv : Convex ℝ K := convex_and_asymptoticCone_nonnegOrthant.1
  have hK_cone : asymptoticCone ℝ K = K := convex_and_asymptoticCone_nonnegOrthant.2
  have hhom0 : (f 0).IsHomogeneous 2 := MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) 2
  have hne0 : f 0 ≠ 0 := by
    intro h0
    have h0' : MvPolynomial.eval (![(1 : ℝ), 0]) (f 0) = 0 := by rw [h0]; simp
    simp only [f, Matrix.cons_val_zero, map_pow, MvPolynomial.eval_X] at h0'
    norm_num at h0'
  have hhom1 : (f 1).IsHomogeneous 2 := MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) 2
  have hne1 : f 1 ≠ 0 := by
    intro h0
    have h0' : MvPolynomial.eval (![(0 : ℝ), 1]) (f 1) = 0 := by rw [h0]; simp
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, map_pow, MvPolynomial.eval_X] at h0'
    norm_num at h0'
  have hrec : vecRecessionPoly f = f := by
    funext i
    fin_cases i
    · exact MvPolynomial.recessionPoly_eq_self_of_isHomogeneous hhom0 hne0
    · exact MvPolynomial.recessionPoly_eq_self_of_isHomogeneous hhom1 hne1
  have hbdd : IsVecBoundedBelowOn K (evalVecPoly f) := by
    refine ⟨0, fun x _ i ↦ ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, evalVecPoly_apply, f,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_pow, MvPolynomial.eval_X, Pi.zero_apply]
    · exact sq_nonneg (x 0)
    · exact sq_nonneg (x 1)
  have hpareto : paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} := by
    rw [hK_cone, hrec]
    ext x
    rw [mem_paretoSolSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxK, hnot⟩
      by_contra hx0
      have hle : ∀ i : Fin 2, evalVecPoly f 0 i ≤ evalVecPoly f x i := fun i ↦ by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, evalVecPoly_apply, f,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_pow, MvPolynomial.eval_X,
          WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        · exact sq_nonneg (x 0)
        · exact sq_nonneg (x 1)
      have hex_lt : ∃ i : Fin 2, evalVecPoly f 0 i < evalVecPoly f x i := by
        by_cases hx0_zero : x 0 = 0
        · refine ⟨1, ?_⟩
          have hx1_ne : x 1 ≠ 0 := fun hx1_zero ↦ hx0 (by
            ext i; fin_cases i <;> simp [hx0_zero, hx1_zero])
          simp only [evalVecPoly_apply, f, Matrix.cons_val_one, Matrix.cons_val_zero, map_pow,
            MvPolynomial.eval_X, WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          exact sq_pos_of_ne_zero hx1_ne
        · refine ⟨0, ?_⟩
          simp only [evalVecPoly_apply, f, Matrix.cons_val_zero, map_pow, MvPolynomial.eval_X,
            WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          exact sq_pos_of_ne_zero hx0_zero
      exact hnot 0 (by simp [K]) ⟨hle, hex_lt⟩
    · rintro rfl
      refine ⟨by simp [K], fun y _ ⟨_, i, hlt⟩ ↦ ?_⟩
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, evalVecPoly_apply, f,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_pow, MvPolynomial.eval_X,
        WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hlt
      · linarith [sq_nonneg (y 0)]
      · linarith [sq_nonneg (y 1)]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) 1
    simp [x₀] at h1
  have hgrad0 : ∀ w : EuclideanSpace ℝ (Fin 2),
      (gradVecPoly (vecRecessionPoly f) x₀) w 0 = 0 := by
    intro w
    rw [gradVecPoly_apply, hrec]
    have hfd := MvPolynomial.hasFDerivAt_eval_euclidean (f 0) x₀
    rw [hfd.fderiv]
    simp only [f, Matrix.cons_val_zero, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.proj_apply]
    have hpd0 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) =
        2 * MvPolynomial.X 0 := by
      rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      simp [two_mul]
    have hpd1 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) =
        0 := by
      rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      simp
    rw [Fin.sum_univ_two, hpd0, hpd1]
    simp [x₀]
  have hx₀_wvcp : x₀ ∈ wvcpSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) := by
    rw [mem_wvcpSolSet_iff, hK_cone]
    refine ⟨by simp [K, x₀], ?_, ?_⟩
    · rw [mem_weakDualCone_iff]
      intro w _ hlt
      have h0 := hlt 0
      rw [hgrad0 w] at h0
      exact lt_irrefl 0 h0
    · intro hpos
      have h0 := hpos 0
      rw [hgrad0 x₀] at h0
      exact lt_irrefl 0 h0
  have hnot_R0 : ¬ IsWVCPTypeR0 K f := by
    intro hR0
    rw [isWVCPTypeR0_iff] at hR0
    rw [hR0] at hx₀_wvcp
    exact hx₀_ne hx₀_wvcp
  exact ⟨hKconv, hK_cone, hbdd, hpareto, ⟨hx₀_wvcp, hx₀_ne⟩, hnot_R0⟩

end Section3Examples

end Papers.arxiv_2101_03739
