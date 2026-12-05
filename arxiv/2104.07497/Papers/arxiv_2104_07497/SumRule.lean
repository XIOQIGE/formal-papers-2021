module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Debnath, Debdas Ghosh, Radko
   Mesiar, Ram Surat Chauhan, "Generalized-Hukuhara Subgradient and its Application in
   Optimization Problem with Interval-valued Functions", arXiv:2104.07497 (v1),
   https://arxiv.org/abs/2104.07497. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07497.ChainRule

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minkowski-Sum Calculus Rule for `gH`-Subdifferentials

This module formalizes Theorem 3.8 (``, Section 3, lines 1025--1052) of Debnath, Ghosh,
Mesiar, and Chauhan (`arXiv:2104.07497v1`) under standard Lean axioms:

* Counterexample `exists_sum_subdiff_disjoint` showing that when summand interval widths change in
  opposite directions, `ghSubdiffVec (F₁ + F₂) univ 0` and
  `ghSubdiffVec F₁ univ 0 + ghSubdiffVec F₂ univ 0` can be disjoint.
* Repaired sum rules under concordant interval-width changes
  (`markovSub_sum_eq_of_length_concordant`, `sum_mem_ghSubdiffVec_of_length_concordant`) and for
  real-valued convex functions (`ghSubdiffVec_add_pure_subset`, `ghSubdiffVec_add_pure_fin_one`).

## Main declarations

* `Papers.arxiv_2104_07497.exists_sum_subdiff_disjoint`.
* `Papers.arxiv_2104_07497.markovSub_sum_eq_of_length_concordant`,
  `Papers.arxiv_2104_07497.sum_mem_ghSubdiffVec_of_length_concordant`.
* `Papers.arxiv_2104_07497.ghSubdiffVec_add_pure_subset`,
  `Papers.arxiv_2104_07497.ghSubdiffVec_add_pure_fin_one`.

## Source correspondence

* Theorem 3.8 (``): `exists_sum_subdiff_disjoint`,
  `markovSub_sum_eq_of_length_concordant`, `sum_mem_ghSubdiffVec_of_length_concordant`,
  `ghSubdiffVec_add_pure_subset`, `ghSubdiffVec_add_pure_fin_one`.

## Formalization Notes

* Theorem 3.8 (``): both inclusions of `∂(∑ F_i)(x₀) = ∑ ∂F_i(x₀)` fail when
  `markovSub` width orientations cross (`exists_sum_subdiff_disjoint`); repaired under
  interval-width concordance (`markovSub_sum_eq_of_length_concordant`,
  `sum_mem_ghSubdiffVec_of_length_concordant`) and on real-valued convex functions
  (`ghSubdiffVec_add_pure_subset`, `ghSubdiffVec_add_pure_fin_one`).
-/

@[expose] public section

open Set Filter Topology NonemptyInterval
open scoped Pointwise

namespace Papers.arxiv_2104_07497

private lemma convexOn_fin1_sq {X : Set (EuclideanSpace ℝ (Fin 1))} (hX : Convex ℝ X) :
    ConvexOn ℝ X (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2) :=
  ⟨hX, fun x _ y _ a b ha hb hab ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsq : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
        a * b * (x 0 - y 0) ^ 2 := by
      calc a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2
          = (a + b) * (a * (x 0) ^ 2 + b * (y 0) ^ 2) - (a * x 0 + b * y 0) ^ 2 := by
              rw [hab, one_mul]
        _ = a * b * (x 0 - y 0) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]⟩

private lemma convexOn_fin1_lin {X : Set (EuclideanSpace ℝ (Fin 1))} (hX : Convex ℝ X) (c : ℝ) :
    ConvexOn ℝ X (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * x 0) :=
  ⟨hX, fun x _ y _ a b _ _ _ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩

/-- Counterexample to the naive Minkowski-sum subdifferential rule: on `EuclideanSpace ℝ (Fin 1)`,
`F₁(x) = [x₀, x₀² + 2x₀ + 1]` and `F₂(x) = [2x₀, x₀² + x₀ + 1]` are convex on `univ` with
`ghSubdiffVec F₁ univ 0 = {[1, 2]}` and `ghSubdiffVec F₂ univ 0 = {[1, 2]}`, yet
`ghSubdiffVec (F₁ + F₂) univ 0 = {[3, 3]}` is disjoint from
`ghSubdiffVec F₁ univ 0 + ghSubdiffVec F₂ univ 0 = {[2, 4]}`. -/
theorem exists_sum_subdiff_disjoint :
    ∃ F₁ F₂ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ,
      IsConvexIVF univ F₁ ∧ IsConvexIVF univ F₂ ∧
      ghSubdiffVec F₁ univ 0 = {fun _ ↦ ⟨(1, 2), by norm_num⟩} ∧
      ghSubdiffVec F₂ univ 0 = {fun _ ↦ ⟨(1, 2), by norm_num⟩} ∧
      ghSubdiffVec (F₁ + F₂) univ 0 = {fun _ ↦ NonemptyInterval.pure 3} ∧
      Disjoint (ghSubdiffVec (F₁ + F₂) univ 0)
        (ghSubdiffVec F₁ univ 0 + ghSubdiffVec F₂ univ 0) := by
  let f₁ : ℝ → NonemptyInterval ℝ := fun t ↦
    ⟨(t, t ^ 2 + 2 * t + 1), by nlinarith [sq_nonneg (t + 1 / 2)]⟩
  let f₂ : ℝ → NonemptyInterval ℝ := fun t ↦
    ⟨(2 * t, t ^ 2 + t + 1), by nlinarith [sq_nonneg (t - 1 / 2)]⟩
  let F₁ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ f₁ (x 0)
  let F₂ : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ f₂ (x 0)
  have h1conv : IsConvexIVF univ F₁ := isConvexIVF_iff_endpoints.mpr
    ⟨(convexOn_fin1_lin convex_univ 1).congr fun x _ ↦ by simp [F₁, f₁],
     ((convexOn_fin1_sq convex_univ).add (convexOn_fin1_lin convex_univ 2)).add
       (convexOn_const 1 convex_univ) |>.congr fun x _ ↦ by simp [F₁, f₁]⟩
  have h2conv : IsConvexIVF univ F₂ := isConvexIVF_iff_endpoints.mpr
    ⟨convexOn_fin1_lin convex_univ 2,
     ((convexOn_fin1_sq convex_univ).add (convexOn_fin1_lin convex_univ 1)).add
       (convexOn_const 1 convex_univ) |>.congr fun x _ ↦ by simp [F₂, f₂]⟩
  have hgh1 : HasGHDiffAt F₁ (fun _ ↦ ⟨(1, 2), by norm_num⟩) 0 := by
    have hEq : F₁ = fun x : EuclideanSpace ℝ (Fin 1) ↦ f₁ (x 0) := rfl
    rw [hEq, hasGHDiffAt_fin_one_iff_hasMarkovDerivAt]
    have hfst : HasDerivAt (fun t : ℝ ↦ (f₁ t).fst) 1 0 := hasDerivAt_id (0 : ℝ)
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (↑2 * (0 : ℝ) ^ (2 - 1) * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).pow 2
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := hasDerivAt_const_mul (2 : ℝ)
    have h1c : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
    have hsnd : HasDerivAt (fun t : ℝ ↦ (f₁ t).snd) 2 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 2 * t + 1)
          (↑2 * (0 : ℝ) ^ (2 - 1) * 1 + 2 + 0) 0 :=
        HasDerivAt.add (HasDerivAt.add hsq h2t) h1c
      simpa [f₁] using hd.congr_deriv (by norm_num)
    simpa [unordered_of_le (by norm_num : (1 : ℝ) ≤ 2)] using
      HasMarkovDerivAt.of_endpoints hfst hsnd
  have hgh2 : HasGHDiffAt F₂ (fun _ ↦ ⟨(1, 2), by norm_num⟩) 0 := by
    have hEq : F₂ = fun x : EuclideanSpace ℝ (Fin 1) ↦ f₂ (x 0) := rfl
    rw [hEq, hasGHDiffAt_fin_one_iff_hasMarkovDerivAt]
    have hfst : HasDerivAt (fun t : ℝ ↦ (f₂ t).fst) 2 0 := hasDerivAt_const_mul (2 : ℝ)
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (↑2 * (0 : ℝ) ^ (2 - 1) * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).pow 2
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id (0 : ℝ)
    have h1c : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
    have hsnd : HasDerivAt (fun t : ℝ ↦ (f₂ t).snd) 1 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t + 1)
          (↑2 * (0 : ℝ) ^ (2 - 1) * 1 + 1 + 0) 0 :=
        HasDerivAt.add (HasDerivAt.add hsq hid) h1c
      simpa [f₂] using hd.congr_deriv (by norm_num)
    simpa [unordered_of_ge (by norm_num : (1 : ℝ) ≤ 2)] using
      HasMarkovDerivAt.of_endpoints hfst hsnd
  have hghsum : HasGHDiffAt (F₁ + F₂) (fun _ ↦ NonemptyInterval.pure 3) 0 := by
    have hEq : F₁ + F₂ = fun x : EuclideanSpace ℝ (Fin 1) ↦ (f₁ + f₂) (x 0) := rfl
    rw [hEq, hasGHDiffAt_fin_one_iff_hasMarkovDerivAt]
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id (0 : ℝ)
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := hasDerivAt_const_mul (2 : ℝ)
    have hfst : HasDerivAt (fun t : ℝ ↦ ((f₁ + f₂) t).fst) 3 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ t + 2 * t) (1 + 2) 0 := HasDerivAt.add hid h2t
      simpa [f₁, f₂] using hd.congr_deriv (by norm_num)
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (↑2 * (0 : ℝ) ^ (2 - 1) * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).pow 2
    have h1c : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
    have h1 : HasDerivAt (fun t : ℝ ↦ (f₁ t).snd) 2 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 2 * t + 1)
          (↑2 * (0 : ℝ) ^ (2 - 1) * 1 + 2 + 0) 0 :=
        HasDerivAt.add (HasDerivAt.add hsq h2t) h1c
      simpa [f₁] using hd.congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ ↦ (f₂ t).snd) 1 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t + 1)
          (↑2 * (0 : ℝ) ^ (2 - 1) * 1 + 1 + 0) 0 :=
        HasDerivAt.add (HasDerivAt.add hsq hid) h1c
      simpa [f₂] using hd.congr_deriv (by norm_num)
    have hsnd : HasDerivAt (fun t : ℝ ↦ ((f₁ + f₂) t).snd) 3 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ (f₁ t).snd + (f₂ t).snd) (2 + 1) 0 :=
        HasDerivAt.add h1 h2
      exact hd.congr_deriv (by norm_num)
    simpa using HasMarkovDerivAt.of_endpoints hfst hsnd
  have hsum_conv : IsConvexIVF univ (F₁ + F₂) := isConvexIVF_iff_endpoints.mpr
    ⟨(isConvexIVF_iff_endpoints.mp h1conv).1.add (isConvexIVF_iff_endpoints.mp h2conv).1,
     (isConvexIVF_iff_endpoints.mp h1conv).2.add (isConvexIVF_iff_endpoints.mp h2conv).2⟩
  have h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior univ := by simp
  have heq1 : ghSubdiffVec F₁ univ 0 = {fun _ ↦ ⟨(1, 2), by norm_num⟩} := by
    rw [ghSubdiffVec_eq_singleton_intervalGrad h1conv h0_int ⟨_, hgh1⟩, hgh1.intervalGrad_eq]
  have heq2 : ghSubdiffVec F₂ univ 0 = {fun _ ↦ ⟨(1, 2), by norm_num⟩} := by
    rw [ghSubdiffVec_eq_singleton_intervalGrad h2conv h0_int ⟨_, hgh2⟩, hgh2.intervalGrad_eq]
  have heq12 : ghSubdiffVec (F₁ + F₂) univ 0 = {fun _ ↦ NonemptyInterval.pure 3} := by
    rw [ghSubdiffVec_eq_singleton_intervalGrad hsum_conv h0_int ⟨_, hghsum⟩,
      hghsum.intervalGrad_eq]
  refine ⟨F₁, F₂, h1conv, h2conv, heq1, heq2, heq12, ?_⟩
  rw [heq12, heq1, heq2, Set.singleton_add_singleton, Set.disjoint_singleton]
  intro h
  have h1 := congrArg (fun q : NonemptyInterval ℝ ↦ q.fst) (congrFun h 0)
  change (3 : ℝ) = 1 + 1 at h1
  norm_num at h1

private lemma fst_sum_nonemptyInterval {ι : Type*} (s : Finset ι)
    (f : ι → NonemptyInterval ℝ) : (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma snd_sum_nonemptyInterval {ι : Type*} (s : Finset ι)
    (f : ι → NonemptyInterval ℝ) : (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma length_eq_snd_sub_fst (a : NonemptyInterval ℝ) :
    a.length = a.snd - a.fst := rfl

/-- Additivity of `markovSub` over finite Minkowski sums under concordant interval widths: if
either `(B i).length ≤ (A i).length` for all `i ∈ s` or `(A i).length ≤ (B i).length` for all
`i ∈ s`, then `markovSub (∑ i ∈ s, A i) (∑ i ∈ s, B i) = ∑ i ∈ s, markovSub (A i) (B i)`. -/
theorem markovSub_sum_eq_of_length_concordant {ι : Type*} (s : Finset ι)
    (A B : ι → NonemptyInterval ℝ)
    (h : (∀ i ∈ s, (B i).length ≤ (A i).length) ∨
      (∀ i ∈ s, (A i).length ≤ (B i).length)) :
    markovSub (∑ i ∈ s, A i) (∑ i ∈ s, B i) = ∑ i ∈ s, markovSub (A i) (B i) := by
  rcases h with hle | hge
  · have hsum_le : (∑ i ∈ s, A i).fst - (∑ i ∈ s, B i).fst ≤
        (∑ i ∈ s, A i).snd - (∑ i ∈ s, B i).snd := by
      have hslen : (∑ i ∈ s, B i).length ≤ (∑ i ∈ s, A i).length := by
        rw [NonemptyInterval.length_sum, NonemptyInterval.length_sum]
        exact Finset.sum_le_sum hle
      rw [length_eq_snd_sub_fst, length_eq_snd_sub_fst] at hslen
      linarith
    ext
    · rw [fst_markovSub, min_eq_left hsum_le, fst_sum_nonemptyInterval,
        fst_sum_nonemptyInterval, fst_sum_nonemptyInterval, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := hle i hi
      rw [length_eq_snd_sub_fst, length_eq_snd_sub_fst] at hi'
      rw [fst_markovSub, min_eq_left (by linarith)]
    · rw [snd_markovSub, max_eq_right hsum_le, snd_sum_nonemptyInterval,
        snd_sum_nonemptyInterval, snd_sum_nonemptyInterval, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := hle i hi
      rw [length_eq_snd_sub_fst, length_eq_snd_sub_fst] at hi'
      rw [snd_markovSub, max_eq_right (by linarith)]
  · have hsum_ge : (∑ i ∈ s, A i).snd - (∑ i ∈ s, B i).snd ≤
        (∑ i ∈ s, A i).fst - (∑ i ∈ s, B i).fst := by
      have hslen : (∑ i ∈ s, A i).length ≤ (∑ i ∈ s, B i).length := by
        rw [NonemptyInterval.length_sum, NonemptyInterval.length_sum]
        exact Finset.sum_le_sum hge
      rw [length_eq_snd_sub_fst, length_eq_snd_sub_fst] at hslen
      linarith
    ext
    · rw [fst_markovSub, min_eq_right hsum_ge, snd_sum_nonemptyInterval,
        snd_sum_nonemptyInterval, fst_sum_nonemptyInterval, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := hge i hi
      rw [length_eq_snd_sub_fst, length_eq_snd_sub_fst] at hi'
      rw [fst_markovSub, min_eq_right (by linarith)]
    · rw [snd_markovSub, max_eq_left hsum_ge, fst_sum_nonemptyInterval,
        fst_sum_nonemptyInterval, snd_sum_nonemptyInterval, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := hge i hi
      rw [length_eq_snd_sub_fst, length_eq_snd_sub_fst] at hi'
      rw [snd_markovSub, max_eq_left (by linarith)]

/-- Finite sum rule for `ghSubdiffVec` under interval-width concordance: if `x₀ ∈ X`, at every
`y ∈ X` the widths `(F i y).length` and `(F i x₀).length` are concordant across `i : ι`, and
`G i ∈ ghSubdiffVec (F i) X x₀` for every `i`, then
`(∑ i, G i) ∈ ghSubdiffVec (∑ i, F i) X x₀`. -/
theorem sum_mem_ghSubdiffVec_of_length_concordant {ι : Type*} [Fintype ι] {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : ι → EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {G : ι → Fin n → NonemptyInterval ℝ}
    (hx₀ : x₀ ∈ X)
    (hwidth : ∀ y ∈ X, (∀ i : ι, (F i x₀).length ≤ (F i y).length) ∨
      (∀ i : ι, (F i y).length ≤ (F i x₀).length))
    (hG : ∀ i : ι, G i ∈ ghSubdiffVec (F i) X x₀) :
    (∑ i : ι, G i) ∈ ghSubdiffVec (∑ i : ι, F i) X x₀ := by
  refine mem_ghSubdiffVec_iff.mpr ((isGHSubgradientVec_def _ _ _ _).mpr ⟨hx₀, fun y hy ↦ ?_⟩)
  have hdot_sum : ∀ s : Finset ι,
      intervalDot (y - x₀) (∑ i ∈ s, G i) = ∑ i ∈ s, intervalDot (y - x₀) (G i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, intervalDot_add_right, ih]
  have hle_sum : ∀ s : Finset ι,
      compLe (∑ i ∈ s, intervalDot (y - x₀) (G i))
        (∑ i ∈ s, markovSub (F i y) (F i x₀)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact compLe_add
        (((isGHSubgradientVec_def _ _ _ _).mp (mem_ghSubdiffVec_iff.mp (hG i))).2 y hy) ih
  have hm_eq : markovSub ((∑ i : ι, F i) y) ((∑ i : ι, F i) x₀) =
      ∑ i : ι, markovSub (F i y) (F i x₀) := by
    rw [Finset.sum_apply, Finset.sum_apply]
    exact markovSub_sum_eq_of_length_concordant Finset.univ (fun i ↦ F i y) (fun i ↦ F i x₀)
      ((hwidth y hy).imp (fun h i _ ↦ h i) (fun h i _ ↦ h i))
  rw [hdot_sum Finset.univ, hm_eq]
  exact hle_sum Finset.univ

/-- Subdifferential sum inclusion for singleton-embedded real-valued functions in arbitrary
dimension `n`: `ghSubdiffVec (pure ∘ f₁) X x₀ + ghSubdiffVec (pure ∘ f₂) X x₀` is contained in
`ghSubdiffVec (fun x ↦ pure (f₁ x + f₂ x)) X x₀`. -/
theorem ghSubdiffVec_add_pure_subset {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    ghSubdiffVec (fun x ↦ pure (f₁ x)) X x₀ + ghSubdiffVec (fun x ↦ pure (f₂ x)) X x₀ ⊆
      ghSubdiffVec (fun x ↦ pure (f₁ x + f₂ x)) X x₀ := by
  rintro _ ⟨G₁, hG₁, G₂, hG₂, rfl⟩
  have hx₀ : x₀ ∈ X := ((isGHSubgradientVec_def _ _ _ _).mp (mem_ghSubdiffVec_iff.mp hG₁)).1
  let F : Bool → EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ :=
    fun b x ↦ if b then pure (f₁ x) else pure (f₂ x)
  let G : Bool → Fin n → NonemptyInterval ℝ := fun b ↦ if b then G₁ else G₂
  have hmem := sum_mem_ghSubdiffVec_of_length_concordant (F := F) (G := G) hx₀
    (fun _ _ ↦ .inl fun b ↦ by cases b <;> simp [F])
    (fun b ↦ by cases b <;> assumption)
  have hFsum : (∑ b : Bool, F b) = fun x ↦ pure (f₁ x + f₂ x) := by
    ext x <;> simp [F, NonemptyInterval.pure_add_pure]
  have hGsum : (∑ b : Bool, G b) = G₁ + G₂ := by simp [G]
  rwa [hFsum, hGsum] at hmem

private lemma subdiff_fin1_interval_iff
    {S : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ S g) {t₀ δ : ℝ} (hδ : 0 < δ)
    (hS_nhds : ∀ s : ℝ, |s - t₀| < δ → s ∈ S) (A : NonemptyInterval ℝ)
    {X : Set (EuclideanSpace ℝ (Fin 1))} (hSX : S = {t : ℝ | EuclideanSpace.single 0 t ∈ X})
    {x₀ : EuclideanSpace ℝ (Fin 1)} (ht₀_eq : t₀ = x₀ 0) :
    (∀ y ∈ X, compLe (intervalDot (y - x₀) (fun _ ↦ A))
      (markovSub (pure (g (y 0))) (pure (g t₀)))) ↔
    (∀ s ∈ Ioo (t₀ - δ) t₀, (g t₀ - g s) / (t₀ - s) ≤ A.fst) ∧
    (∀ s ∈ Ioo t₀ (t₀ + δ), A.snd ≤ (g s - g t₀) / (s - t₀)) := by
  have hsingle : ∀ x : EuclideanSpace ℝ (Fin 1), EuclideanSpace.single 0 (x 0) = x := fun x ↦ by
    ext i; fin_cases i; simp
  have ht₀ : t₀ ∈ S := hS_nhds t₀ (by simpa using hδ)
  constructor
  · intro hA
    constructor
    · intro s hs
      have hsX : EuclideanSpace.single (0 : Fin 1) s ∈ X := by
        have hmem := hS_nhds s (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        rwa [hSX] at hmem
      have hy := hA (EuclideanSpace.single 0 s) hsX
      have hd : (EuclideanSpace.single (0 : Fin 1) s - x₀) 0 = s - t₀ := by simp [ht₀_eq]
      have hdot : intervalDot (EuclideanSpace.single (0 : Fin 1) s - x₀) (fun _ ↦ A) =
          (s - t₀) • A := by
        rw [intervalDot_def, Fin.sum_univ_one, hd]
      have hsing0 : (EuclideanSpace.single (0 : Fin 1) s) 0 = s := by simp
      rw [hdot, smul_of_nonpos (by linarith [hs.2]), hsing0, markovSub_pure, compLe_def] at hy
      change (s - t₀) * A.snd ≤ g s - g t₀ ∧ (s - t₀) * A.fst ≤ g s - g t₀ at hy
      rw [div_le_iff₀ (sub_pos.mpr hs.2)]
      linarith [hy.2]
    · intro s hs
      have hsX : EuclideanSpace.single (0 : Fin 1) s ∈ X := by
        have hmem := hS_nhds s (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        rwa [hSX] at hmem
      have hy := hA (EuclideanSpace.single 0 s) hsX
      have hd : (EuclideanSpace.single (0 : Fin 1) s - x₀) 0 = s - t₀ := by simp [ht₀_eq]
      have hdot : intervalDot (EuclideanSpace.single (0 : Fin 1) s - x₀) (fun _ ↦ A) =
          (s - t₀) • A := by
        rw [intervalDot_def, Fin.sum_univ_one, hd]
      have hsing0 : (EuclideanSpace.single (0 : Fin 1) s) 0 = s := by simp
      rw [hdot, smul_of_nonneg (by linarith [hs.1]), hsing0, markovSub_pure, compLe_def] at hy
      change (s - t₀) * A.fst ≤ g s - g t₀ ∧ (s - t₀) * A.snd ≤ g s - g t₀ at hy
      rw [le_div_iff₀ (sub_pos.mpr hs.1)]
      linarith [hy.2]
  · rintro ⟨hl, hr⟩ y hy
    have hyS : y 0 ∈ S := by rw [hSX]; exact (hsingle y).symm ▸ hy
    have hd : intervalDot (y - x₀) (fun _ ↦ A) = (y 0 - t₀) • A := by
      rw [intervalDot_def, Fin.sum_univ_one, PiLp.sub_apply, ht₀_eq]
    rw [hd, markovSub_pure, compLe_def]
    rcases lt_trichotomy (y 0) t₀ with hlt | heq | hgt
    · rw [smul_of_nonpos (sub_nonpos.mpr hlt.le)]
      let u : ℝ := max (y 0) (t₀ - δ / 2)
      have hu_mem : u ∈ Ioo (t₀ - δ) t₀ := ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
        max_lt hlt (by linarith)⟩
      have hu_S : u ∈ S := hS_nhds u (abs_lt.mpr ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩)
      have hsec := hg.secant_mono ht₀ hyS hu_S hlt.ne hu_mem.2.ne (le_max_left _ _)
      have hslope_le : (g t₀ - g (y 0)) / (t₀ - y 0) ≤ A.fst := by
        calc (g t₀ - g (y 0)) / (t₀ - y 0)
            = (g (y 0) - g t₀) / (y 0 - t₀) := by rw [← neg_div_neg_eq, neg_sub, neg_sub]
          _ ≤ (g u - g t₀) / (u - t₀) := hsec
          _ = (g t₀ - g u) / (t₀ - u) := by rw [← neg_div_neg_eq, neg_sub, neg_sub]
          _ ≤ A.fst := hl u hu_mem
      have hprod : g t₀ - g (y 0) ≤ (t₀ - y 0) * A.fst :=
        ((div_le_iff₀ (sub_pos.mpr hlt)).mp hslope_le).trans_eq (mul_comm _ _)
      have hprod2 : g t₀ - g (y 0) ≤ (t₀ - y 0) * A.snd :=
        hprod.trans (mul_le_mul_of_nonneg_left A.fst_le_snd (sub_pos.mpr hlt).le)
      change (y 0 - t₀) * A.snd ≤ g (y 0) - g t₀ ∧ (y 0 - t₀) * A.fst ≤ g (y 0) - g t₀
      exact ⟨by linarith, by linarith⟩
    · rw [heq, sub_self, NonemptyInterval.zero_smul]
      simp
    · rw [smul_of_nonneg (sub_nonneg.mpr hgt.le)]
      let u : ℝ := min (y 0) (t₀ + δ / 2)
      have hu_mem : u ∈ Ioo t₀ (t₀ + δ) := ⟨lt_min hgt (by linarith),
        lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      have hu_S : u ∈ S := hS_nhds u (abs_lt.mpr ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩)
      have hsec := hg.secant_mono ht₀ hu_S hyS hu_mem.1.ne' hgt.ne' (min_le_left _ _)
      have hle_slope : A.snd ≤ (g (y 0) - g t₀) / (y 0 - t₀) := (hr u hu_mem).trans hsec
      have hprod : (y 0 - t₀) * A.snd ≤ g (y 0) - g t₀ :=
        (mul_comm _ _).le.trans ((le_div_iff₀ (sub_pos.mpr hgt)).mp hle_slope)
      have hprod2 : (y 0 - t₀) * A.fst ≤ g (y 0) - g t₀ :=
        (mul_le_mul_of_nonneg_left A.fst_le_snd (sub_pos.mpr hgt).le).trans hprod
      change (y 0 - t₀) * A.fst ≤ g (y 0) - g t₀ ∧ (y 0 - t₀) * A.snd ≤ g (y 0) - g t₀
      exact ⟨hprod2, hprod⟩

/-- Exact one-dimensional sum rule for real-valued convex functions at an interior point
`x₀ ∈ interior X`: `ghSubdiffVec (fun x ↦ pure (f₁ x + f₂ x)) X x₀` equals the Minkowski sum
`ghSubdiffVec (fun x ↦ pure (f₁ x)) X x₀ + ghSubdiffVec (fun x ↦ pure (f₂ x)) X x₀`. -/
theorem ghSubdiffVec_add_pure_fin_one
    {X : Set (EuclideanSpace ℝ (Fin 1))} {f₁ f₂ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf₁ : ConvexOn ℝ X f₁) (hf₂ : ConvexOn ℝ X f₂)
    {x₀ : EuclideanSpace ℝ (Fin 1)} (hx₀ : x₀ ∈ interior X) :
    ghSubdiffVec (fun x ↦ pure (f₁ x + f₂ x)) X x₀ =
      ghSubdiffVec (fun x ↦ pure (f₁ x)) X x₀ + ghSubdiffVec (fun x ↦ pure (f₂ x)) X x₀ := by
  refine Subset.antisymm (fun G hGmem ↦ ?_) ghSubdiffVec_add_pure_subset
  rcases (isGHSubgradientVec_def _ _ _ _).mp (mem_ghSubdiffVec_iff.mp hGmem) with ⟨hx₀X, hG⟩
  let g₁ : ℝ → ℝ := fun t ↦ f₁ (EuclideanSpace.single 0 t)
  let g₂ : ℝ → ℝ := fun t ↦ f₂ (EuclideanSpace.single 0 t)
  let t₀ : ℝ := x₀ 0
  let S : Set ℝ := {t : ℝ | EuclideanSpace.single (0 : Fin 1) t ∈ X}
  have hsingle : ∀ x : EuclideanSpace ℝ (Fin 1), EuclideanSpace.single 0 (x 0) = x := fun x ↦ by
    ext i; fin_cases i; simp
  have hS_conv : Convex ℝ S := by
    intro a ha b hb u v hu hv huv
    change EuclideanSpace.single 0 (u * a + v * b) ∈ X
    rw [show EuclideanSpace.single (0 : Fin 1) (u * a + v * b) =
        u • EuclideanSpace.single 0 a + v • EuclideanSpace.single 0 b by
      ext i; fin_cases i; simp]
    exact hf₁.1 ha hb hu hv huv
  have hg₁ : ConvexOn ℝ S g₁ := ⟨hS_conv, fun a ha b hb u v hu hv huv ↦ by
    dsimp [g₁]
    change f₁ (EuclideanSpace.single 0 (u * a + v * b)) ≤
      u * f₁ (EuclideanSpace.single 0 a) + v * f₁ (EuclideanSpace.single 0 b)
    rw [show EuclideanSpace.single (0 : Fin 1) (u * a + v * b) =
        u • EuclideanSpace.single 0 a + v • EuclideanSpace.single 0 b by
      ext i; fin_cases i; simp]
    exact hf₁.2 ha hb hu hv huv⟩
  have hg₂ : ConvexOn ℝ S g₂ := ⟨hS_conv, fun a ha b hb u v hu hv huv ↦ by
    dsimp [g₂]
    change f₂ (EuclideanSpace.single 0 (u * a + v * b)) ≤
      u * f₂ (EuclideanSpace.single 0 a) + v * f₂ (EuclideanSpace.single 0 b)
    rw [show EuclideanSpace.single (0 : Fin 1) (u * a + v * b) =
        u • EuclideanSpace.single 0 a + v • EuclideanSpace.single 0 b by
      ext i; fin_cases i; simp]
    exact hf₂.2 ha hb hu hv huv⟩
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hS_nhds : ∀ s : ℝ, |s - t₀| < δ → s ∈ S := fun s hs ↦ by
    change EuclideanSpace.single (0 : Fin 1) s ∈ X
    refine interior_subset (hδball ?_)
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    have h0 : (EuclideanSpace.single (0 : Fin 1) s - x₀) 0 = s - t₀ := by simp [t₀]
    rw [h0, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
    exact hs
  have ht₀ : t₀ ∈ S := hS_nhds t₀ (by simpa using hδ)
  let L₁ : ℝ := sSup ((fun s ↦ (g₁ t₀ - g₁ s) / (t₀ - s)) '' Ioo (t₀ - δ) t₀)
  let R₁ : ℝ := sInf ((fun s ↦ (g₁ s - g₁ t₀) / (s - t₀)) '' Ioo t₀ (t₀ + δ))
  let L₂ : ℝ := sSup ((fun s ↦ (g₂ t₀ - g₂ s) / (t₀ - s)) '' Ioo (t₀ - δ) t₀)
  let R₂ : ℝ := sInf ((fun s ↦ (g₂ s - g₂ t₀) / (s - t₀)) '' Ioo t₀ (t₀ + δ))
  have hL_le_R : ∀ (g : ℝ → ℝ), ConvexOn ℝ S g →
      ∀ l ∈ (fun s ↦ (g t₀ - g s) / (t₀ - s)) '' Ioo (t₀ - δ) t₀,
      ∀ r ∈ (fun s ↦ (g s - g t₀) / (s - t₀)) '' Ioo t₀ (t₀ + δ), l ≤ r := by
    rintro g hg _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    have hs₁_S : s₁ ∈ S := hS_nhds s₁ (abs_lt.mpr ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩)
    have hs₂_S : s₂ ∈ S := hS_nhds s₂ (abs_lt.mpr ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩)
    have hsec := hg.secant_mono ht₀ hs₁_S hs₂_S hs₁.2.ne hs₂.1.ne' (hs₁.2.le.trans hs₂.1.le)
    rwa [show (g s₁ - g t₀) / (s₁ - t₀) = (g t₀ - g s₁) / (t₀ - s₁) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]] at hsec
  have hbdd_sup : ∀ (g : ℝ → ℝ), ConvexOn ℝ S g →
      BddAbove ((fun s ↦ (g t₀ - g s) / (t₀ - s)) '' Ioo (t₀ - δ) t₀) := fun g hg ↦
    ⟨(g (t₀ + δ / 2) - g t₀) / (t₀ + δ / 2 - t₀), fun l hl ↦
      hL_le_R g hg l hl _ ⟨t₀ + δ / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
  have hbdd_inf : ∀ (g : ℝ → ℝ), ConvexOn ℝ S g →
      BddBelow ((fun s ↦ (g s - g t₀) / (s - t₀)) '' Ioo t₀ (t₀ + δ)) := fun g hg ↦
    ⟨(g t₀ - g (t₀ - δ / 2)) / (t₀ - (t₀ - δ / 2)), fun r hr ↦
      hL_le_R g hg _ ⟨t₀ - δ / 2, ⟨by linarith, by linarith⟩, rfl⟩ r hr⟩
  have hne_l : (Ioo (t₀ - δ) t₀).Nonempty := ⟨t₀ - δ / 2, by linarith, by linarith⟩
  have hne_r : (Ioo t₀ (t₀ + δ)).Nonempty := ⟨t₀ + δ / 2, by linarith, by linarith⟩
  have hLR₁ : L₁ ≤ R₁ := le_csInf (hne_r.image _) fun r hr ↦
    csSup_le (hne_l.image _) fun l hl ↦ hL_le_R g₁ hg₁ l hl r hr
  have hLR₂ : L₂ ≤ R₂ := le_csInf (hne_r.image _) fun r hr ↦
    csSup_le (hne_l.image _) fun l hl ↦ hL_le_R g₂ hg₂ l hl r hr
  have hsub_LR : ∀ (g : ℝ → ℝ) (hg : ConvexOn ℝ S g) (A : NonemptyInterval ℝ),
      ((∀ s ∈ Ioo (t₀ - δ) t₀, (g t₀ - g s) / (t₀ - s) ≤ A.fst) ∧
       (∀ s ∈ Ioo t₀ (t₀ + δ), A.snd ≤ (g s - g t₀) / (s - t₀))) ↔
      (sSup ((fun s ↦ (g t₀ - g s) / (t₀ - s)) '' Ioo (t₀ - δ) t₀) ≤ A.fst ∧
       A.snd ≤ sInf ((fun s ↦ (g s - g t₀) / (s - t₀)) '' Ioo t₀ (t₀ + δ))) := by
    intro g hg A
    exact ⟨fun ⟨hl, hr⟩ ↦ ⟨csSup_le (hne_l.image _) (by rintro _ ⟨s, hs, rfl⟩; exact hl s hs),
        le_csInf (hne_r.image _) (by rintro _ ⟨s, hs, rfl⟩; exact hr s hs)⟩,
      fun ⟨hL, hR⟩ ↦ ⟨fun s hs ↦ (le_csSup (hbdd_sup g hg) ⟨s, hs, rfl⟩).trans hL,
        fun s hs ↦ hR.trans (csInf_le (hbdd_inf g hg) ⟨s, hs, rfl⟩)⟩⟩
  have hg12_conv : ConvexOn ℝ S (fun t ↦ g₁ t + g₂ t) := hg₁.add hg₂
  have hl_slope_eq : ∀ s : ℝ, ((g₁ t₀ + g₂ t₀) - (g₁ s + g₂ s)) / (t₀ - s) =
      (g₁ t₀ - g₁ s) / (t₀ - s) + (g₂ t₀ - g₂ s) / (t₀ - s) := fun s ↦ by ring
  have hr_slope_eq : ∀ s : ℝ, ((g₁ s + g₂ s) - (g₁ t₀ + g₂ t₀)) / (s - t₀) =
      (g₁ s - g₁ t₀) / (s - t₀) + (g₂ s - g₂ t₀) / (s - t₀) := fun s ↦ by ring
  have hL_sum : sSup ((fun s ↦ ((g₁ t₀ + g₂ t₀) - (g₁ s + g₂ s)) / (t₀ - s)) ''
      Ioo (t₀ - δ) t₀) = L₁ + L₂ := by
    let M : ℝ := sSup ((fun s ↦ ((g₁ t₀ + g₂ t₀) - (g₁ s + g₂ s)) / (t₀ - s)) ''
      Ioo (t₀ - δ) t₀)
    apply le_antisymm
    · refine csSup_le (hne_l.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact (hl_slope_eq s).trans_le (add_le_add (le_csSup (hbdd_sup g₁ hg₁) ⟨s, hs, rfl⟩)
        (le_csSup (hbdd_sup g₂ hg₂) ⟨s, hs, rfl⟩))
    · have hpair : ∀ s₁ ∈ Ioo (t₀ - δ) t₀, ∀ s₂ ∈ Ioo (t₀ - δ) t₀,
          (g₁ t₀ - g₁ s₁) / (t₀ - s₁) + (g₂ t₀ - g₂ s₂) / (t₀ - s₂) ≤ M := by
        intro s₁ hs₁ s₂ hs₂
        let s : ℝ := max s₁ s₂
        have hs_mem : s ∈ Ioo (t₀ - δ) t₀ :=
          ⟨lt_of_lt_of_le hs₁.1 (le_max_left _ _), max_lt hs₁.2 hs₂.2⟩
        have hs₁_S : s₁ ∈ S := hS_nhds s₁ (abs_lt.mpr ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩)
        have hs₂_S : s₂ ∈ S := hS_nhds s₂ (abs_lt.mpr ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩)
        have hs_S : s ∈ S := hS_nhds s (abs_lt.mpr
          ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩)
        have hm1 : (g₁ t₀ - g₁ s₁) / (t₀ - s₁) ≤ (g₁ t₀ - g₁ s) / (t₀ - s) := by
          have hsec := hg₁.secant_mono ht₀ hs₁_S hs_S hs₁.2.ne hs_mem.2.ne (le_max_left _ _)
          simpa only [show ∀ x : ℝ, (g₁ x - g₁ t₀) / (x - t₀) = (g₁ t₀ - g₁ x) / (t₀ - x) from
            fun x ↦ by rw [← neg_div_neg_eq, neg_sub, neg_sub]] using hsec
        have hm2 : (g₂ t₀ - g₂ s₂) / (t₀ - s₂) ≤ (g₂ t₀ - g₂ s) / (t₀ - s) := by
          have hsec := hg₂.secant_mono ht₀ hs₂_S hs_S hs₂.2.ne hs_mem.2.ne (le_max_right _ _)
          simpa only [show ∀ x : ℝ, (g₂ x - g₂ t₀) / (x - t₀) = (g₂ t₀ - g₂ x) / (t₀ - x) from
            fun x ↦ by rw [← neg_div_neg_eq, neg_sub, neg_sub]] using hsec
        have hbd : (g₁ t₀ + g₂ t₀ - (g₁ s + g₂ s)) / (t₀ - s) ≤ M :=
          le_csSup (hbdd_sup (fun t ↦ g₁ t + g₂ t) hg12_conv) ⟨s, hs_mem, rfl⟩
        rw [hl_slope_eq] at hbd
        linarith
      have hmid : ∀ s₁ ∈ Ioo (t₀ - δ) t₀, (g₁ t₀ - g₁ s₁) / (t₀ - s₁) + L₂ ≤ M :=
        fun s₁ hs₁ ↦ by
          have hL2 : L₂ ≤ M - (g₁ t₀ - g₁ s₁) / (t₀ - s₁) := by
            refine csSup_le (hne_l.image _) ?_
            rintro _ ⟨s₂, hs₂, rfl⟩
            linarith [hpair s₁ hs₁ s₂ hs₂]
          linarith
      have hL1 : L₁ ≤ M - L₂ := by
        refine csSup_le (hne_l.image _) ?_
        rintro _ ⟨s₁, hs₁, rfl⟩
        linarith [hmid s₁ hs₁]
      linarith
  have hR_sum : sInf ((fun s ↦ ((g₁ s + g₂ s) - (g₁ t₀ + g₂ t₀)) / (s - t₀)) ''
      Ioo t₀ (t₀ + δ)) = R₁ + R₂ := by
    let m : ℝ := sInf ((fun s ↦ ((g₁ s + g₂ s) - (g₁ t₀ + g₂ t₀)) / (s - t₀)) ''
      Ioo t₀ (t₀ + δ))
    apply le_antisymm
    · have hpair : ∀ s₁ ∈ Ioo t₀ (t₀ + δ), ∀ s₂ ∈ Ioo t₀ (t₀ + δ),
          m ≤ (g₁ s₁ - g₁ t₀) / (s₁ - t₀) + (g₂ s₂ - g₂ t₀) / (s₂ - t₀) := by
        intro s₁ hs₁ s₂ hs₂
        let s : ℝ := min s₁ s₂
        have hs_mem : s ∈ Ioo t₀ (t₀ + δ) :=
          ⟨lt_min hs₁.1 hs₂.1, lt_of_le_of_lt (min_le_left _ _) hs₁.2⟩
        have hs₁_S : s₁ ∈ S := hS_nhds s₁ (abs_lt.mpr ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩)
        have hs₂_S : s₂ ∈ S := hS_nhds s₂ (abs_lt.mpr ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩)
        have hs_S : s ∈ S := hS_nhds s (abs_lt.mpr
          ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩)
        have hm1 : (g₁ s - g₁ t₀) / (s - t₀) ≤ (g₁ s₁ - g₁ t₀) / (s₁ - t₀) :=
          hg₁.secant_mono ht₀ hs_S hs₁_S hs_mem.1.ne' hs₁.1.ne' (min_le_left _ _)
        have hm2 : (g₂ s - g₂ t₀) / (s - t₀) ≤ (g₂ s₂ - g₂ t₀) / (s₂ - t₀) :=
          hg₂.secant_mono ht₀ hs_S hs₂_S hs_mem.1.ne' hs₂.1.ne' (min_le_right _ _)
        have hbd : m ≤ (g₁ s + g₂ s - (g₁ t₀ + g₂ t₀)) / (s - t₀) :=
          csInf_le (hbdd_inf (fun t ↦ g₁ t + g₂ t) hg12_conv) ⟨s, hs_mem, rfl⟩
        rw [hr_slope_eq] at hbd
        linarith
      have hmid : ∀ s₁ ∈ Ioo t₀ (t₀ + δ), m ≤ (g₁ s₁ - g₁ t₀) / (s₁ - t₀) + R₂ :=
        fun s₁ hs₁ ↦ by
          have hR2 : m - (g₁ s₁ - g₁ t₀) / (s₁ - t₀) ≤ R₂ := by
            refine le_csInf (hne_r.image _) ?_
            rintro _ ⟨s₂, hs₂, rfl⟩
            linarith [hpair s₁ hs₁ s₂ hs₂]
          linarith
      have hR1 : m - R₂ ≤ R₁ := by
        refine le_csInf (hne_r.image _) ?_
        rintro _ ⟨s₁, hs₁, rfl⟩
        linarith [hmid s₁ hs₁]
      linarith
    · refine le_csInf (hne_r.image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact (hr_slope_eq s).ge.trans' (add_le_add (csInf_le (hbdd_inf g₁ hg₁) ⟨s, hs, rfl⟩)
        (csInf_le (hbdd_inf g₂ hg₂) ⟨s, hs, rfl⟩))
  have hG_eq : G = fun _ ↦ G 0 := by ext i <;> (fin_cases i; rfl)
  have hG' := (subdiff_fin1_interval_iff hg12_conv hδ hS_nhds (G 0) rfl rfl).mp
    (fun y hy ↦ by
      have h1 := hG y hy
      rw [← hG_eq]
      simpa only [g₁, g₂, t₀, hsingle y, hsingle x₀] using h1)
  rw [hsub_LR _ hg12_conv, hL_sum, hR_sum] at hG'
  rcases hG' with ⟨hL_le, h_le_R⟩
  let a : ℝ := (G 0).fst
  let b : ℝ := (G 0).snd
  have hab : a ≤ b := (G 0).fst_le_snd
  let a₁ : ℝ := min R₁ (a - L₂)
  let a₂ : ℝ := a - a₁
  have ha₁_L : L₁ ≤ a₁ := le_min hLR₁ (by linarith)
  have ha₁_R : a₁ ≤ R₁ := min_le_left _ _
  have ha₂_L : L₂ ≤ a₂ := by dsimp [a₂, a₁]; linarith [min_le_right R₁ (a - L₂)]
  have ha₂_R : a₂ ≤ R₂ := by
    dsimp [a₂, a₁]
    rcases le_total R₁ (a - L₂) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  let b₁ : ℝ := min R₁ (b - a₂)
  let b₂ : ℝ := b - b₁
  have ha₁_b₁ : a₁ ≤ b₁ := le_min ha₁_R (by dsimp [a₂]; linarith)
  have hb₁_R : b₁ ≤ R₁ := min_le_left _ _
  have ha₂_b₂ : a₂ ≤ b₂ := by dsimp [b₂, b₁]; linarith [min_le_right R₁ (b - a₂)]
  have hb₂_R : b₂ ≤ R₂ := by
    dsimp [b₂, b₁]
    rcases le_total R₁ (b - a₂) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  let A₁ : NonemptyInterval ℝ := ⟨(a₁, b₁), ha₁_b₁⟩
  let A₂ : NonemptyInterval ℝ := ⟨(a₂, b₂), ha₂_b₂⟩
  have hA₁_sub : ∀ y ∈ X, compLe (intervalDot (y - x₀) (fun _ ↦ A₁))
      (markovSub (pure (f₁ y)) (pure (f₁ x₀))) := fun y hy ↦ by
    have hA₁ := (subdiff_fin1_interval_iff hg₁ hδ hS_nhds A₁ rfl rfl).mpr
      ((hsub_LR g₁ hg₁ A₁).mpr ⟨ha₁_L, hb₁_R⟩) y hy
    dsimp only [g₁, t₀] at hA₁
    rwa [hsingle y, hsingle x₀] at hA₁
  have hA₂_sub : ∀ y ∈ X, compLe (intervalDot (y - x₀) (fun _ ↦ A₂))
      (markovSub (pure (f₂ y)) (pure (f₂ x₀))) := fun y hy ↦ by
    have hA₂ := (subdiff_fin1_interval_iff hg₂ hδ hS_nhds A₂ rfl rfl).mpr
      ((hsub_LR g₂ hg₂ A₂).mpr ⟨ha₂_L, hb₂_R⟩) y hy
    dsimp only [g₂, t₀] at hA₂
    rwa [hsingle y, hsingle x₀] at hA₂
  have hG_sum : (fun _ : Fin 1 ↦ A₁) + (fun _ ↦ A₂) = G := by
    ext i
    · fin_cases i; change a₁ + a₂ = (G 0).fst; dsimp [a₂]; ring
    · fin_cases i; change b₁ + b₂ = (G 0).snd; dsimp [b₂]; ring
  exact Set.mem_add.mpr
    ⟨fun _ ↦ A₁, mem_ghSubdiffVec_iff.mpr ((isGHSubgradientVec_def _ _ _ _).mpr ⟨hx₀X, hA₁_sub⟩),
     fun _ ↦ A₂, mem_ghSubdiffVec_iff.mpr ((isGHSubgradientVec_def _ _ _ _).mpr ⟨hx₀X, hA₂_sub⟩),
     hG_sum⟩


end Papers.arxiv_2104_07497
