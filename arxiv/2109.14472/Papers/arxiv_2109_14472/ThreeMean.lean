module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "A four-mean
   theorem and its application to pseudospectra", arXiv:2109.14472,
   https://arxiv.org/abs/2109.14472. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Order.Compact

/-!
# Three-Mean Theorem

This module formalizes Section 2 ("Three-mean theorem") of Thomas Ransford and Nathan Walsh,
*"A four-mean theorem and its application to pseudospectra"* (`arXiv:2109.14472`, `paper_v6.tex`).

## Main declarations

- `Papers.arxiv_2109_14472.threeMeanConstraints`: the constraints of the normalized three-mean
  optimization problem, together with `threeMeanConstraints_def` and `threeMeanConstraints_iff`.
- `Papers.arxiv_2109_14472.threeMeanProblem_soln`: solution of the normalized optimization
  problem showing that the maximum of `x 0` is `N - 1`, attained uniquely when `x j = 0` for
  `j ≠ 0` and all but one `y j` equal `1` with the remaining one equal to `0`.
- `Papers.arxiv_2109_14472.threeMeanTheorem`: the three-mean inequality
  `max_j x_j ≤ (N - 1) max_j y_j` for `N ≥ 3` and nonnegative `x, y : Fin N → ℝ` with equal sums
  and products, together with the exact characterization of equality.

## Source correspondence

- `threeMeanTheorem` corresponds to `T:3mean` in Section 2 (`paper_v6.tex`).
- `threeMeanConstraints` corresponds to `Pb:3mean` and equation `(E:constraints3mean)`.
- `threeMeanProblem_soln` corresponds to `T:soln3mean`.

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2109_14472

open Finset

/-- The constraint predicate for the normalized three-mean optimization problem:
`x_j ≥ 0` for all `j`, `y_0 = 1`, `0 ≤ y_j ≤ 1` for `j ≠ 0`, `∑ x_j = ∑ y_j`, and
`∏ x_j = ∏ y_j`. -/
def threeMeanConstraints {N : ℕ} (hN : 0 < N) (x y : Fin N → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ y ⟨0, hN⟩ = 1 ∧ (∀ j, j ≠ ⟨0, hN⟩ → 0 ≤ y j ∧ y j ≤ 1) ∧
    (∑ j, x j = ∑ j, y j) ∧ (∏ j, x j = ∏ j, y j)

/-- Definitional unfolding of `threeMeanConstraints`. -/
theorem threeMeanConstraints_def {N : ℕ} (hN : 0 < N) (x y : Fin N → ℝ) :
    threeMeanConstraints hN x y ↔
      (∀ j, 0 ≤ x j) ∧ y ⟨0, hN⟩ = 1 ∧ (∀ j, j ≠ ⟨0, hN⟩ → 0 ≤ y j ∧ y j ≤ 1) ∧
        (∑ j, x j = ∑ j, y j) ∧ (∏ j, x j = ∏ j, y j) :=
  Iff.rfl

/-- Characterization of `threeMeanConstraints` with `0 ≤ y j ≤ 1` for all indices `j`. -/
@[simp]
theorem threeMeanConstraints_iff {N : ℕ} (hN : 0 < N) (x y : Fin N → ℝ) :
    threeMeanConstraints hN x y ↔
      (∀ j, 0 ≤ x j) ∧ y ⟨0, hN⟩ = 1 ∧ (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
        (∑ j, x j = ∑ j, y j) ∧ (∏ j, x j = ∏ j, y j) := by
  refine ⟨fun h => ⟨h.1, h.2.1, fun j => ?_, h.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, fun j _ => h.2.2.1 j, h.2.2.2⟩⟩
  by_cases hj : j = ⟨0, hN⟩
  · subst hj
    rw [h.2.1]
    norm_num
  · exact h.2.2.1 j hj

private def canonicalExtremizerX (N : ℕ) (hN : 0 < N) : Fin N → ℝ :=
  fun j => if j = ⟨0, hN⟩ then (N : ℝ) - 1 else 0

private def canonicalExtremizerY (N : ℕ) (k : Fin N) : Fin N → ℝ :=
  fun j => if j = k then 0 else 1

private lemma canonicalExtremizer_mem {N : ℕ} (hN : 3 ≤ N) {k : Fin N}
    (hk : k ≠ ⟨0, by omega⟩) :
    threeMeanConstraints (by omega) (canonicalExtremizerX N (by omega))
      (canonicalExtremizerY N k) := by
  have hN_pos : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  rw [threeMeanConstraints_iff]
  refine ⟨fun j => ?_, ?_, fun j => ?_, ?_, ?_⟩
  · dsimp [canonicalExtremizerX]
    split_ifs <;> linarith
  · simp [canonicalExtremizerY, hk.symm]
  · dsimp [canonicalExtremizerY]
    split_ifs <;> norm_num
  · have hxsum : ∑ j : Fin N, canonicalExtremizerX N hN_pos j = (N : ℝ) - 1 := by
      simp [canonicalExtremizerX]
    have hysum : ∑ j : Fin N, canonicalExtremizerY N k j = (N : ℝ) - 1 := by
      have hy : ∑ j : Fin N, canonicalExtremizerY N k j =
          ∑ j : Fin N, ((1 : ℝ) - if j = k then 1 else 0) := by
        refine sum_congr rfl fun j _ => ?_
        dsimp [canonicalExtremizerY]
        split_ifs <;> norm_num
      rw [hy, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp
    rw [hxsum, hysum]
  · have hxprod : ∏ j : Fin N, canonicalExtremizerX N hN_pos j = 0 := by
      refine prod_eq_zero (mem_univ ⟨1, by omega⟩) ?_
      have h10 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, hN_pos⟩ := by simp [Fin.ext_iff]
      simp [canonicalExtremizerX, h10]
    have hyprod : ∏ j : Fin N, canonicalExtremizerY N k j = 0 :=
      prod_eq_zero (mem_univ k) (by simp [canonicalExtremizerY])
    rw [hxprod, hyprod]

private lemma isCompact_threeMeanSet {N : ℕ} (hN : 0 < N) :
    IsCompact {p : (Fin N → ℝ) × (Fin N → ℝ) | threeMeanConstraints hN p.1 p.2} := by
  let S : Set ((Fin N → ℝ) × (Fin N → ℝ)) := {p | threeMeanConstraints hN p.1 p.2}
  let K : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
    (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) N) ×ˢ
      (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hSK : S ⊆ K := by
    intro p hp
    rcases (threeMeanConstraints_iff hN p.1 p.2).1 hp with ⟨hx0, _, hy01, hsum, _⟩
    refine ⟨fun j _ => ⟨hx0 j, ?_⟩, fun j _ => hy01 j⟩
    have hxj_le : p.1 j ≤ ∑ i, p.1 i := single_le_sum (fun i _ => hx0 i) (mem_univ j)
    have hy_le : ∑ i, p.2 i ≤ (N : ℝ) := by
      calc ∑ i, p.2 i ≤ ∑ _i : Fin N, (1 : ℝ) := sum_le_sum fun i _ => (hy01 i).2
        _ = (N : ℝ) := by simp
    linarith
  have hS_closed : IsClosed S := by
    have hEq : S =
        (⋂ j : Fin N, (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.1 j) ⁻¹' Set.Ici 0) ∩
        ((fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.2 ⟨0, hN⟩) ⁻¹' {1}) ∩
        (⋂ j : Fin N, (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.2 j) ⁻¹' Set.Icc 0 1) ∩
        {p : (Fin N → ℝ) × (Fin N → ℝ) | ∑ j, p.1 j = ∑ j, p.2 j} ∩
        {p : (Fin N → ℝ) × (Fin N → ℝ) | ∏ j, p.1 j = ∏ j, p.2 j} := by
      ext p
      simp [S, threeMeanConstraints_iff, Set.mem_iInter, Set.mem_Icc, Set.mem_Ici, and_assoc]
    rw [hEq]
    have hcx : ∀ j : Fin N, Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.1 j) :=
      fun j => (continuous_apply j).comp continuous_fst
    have hcy : ∀ j : Fin N, Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) => p.2 j) :=
      fun j => (continuous_apply j).comp continuous_snd
    have hcs1 : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) => ∑ j, p.1 j) := by fun_prop
    have hcs2 : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) => ∑ j, p.2 j) := by fun_prop
    have hcp1 : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) => ∏ j, p.1 j) := by fun_prop
    have hcp2 : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) => ∏ j, p.2 j) := by fun_prop
    exact (((((isClosed_iInter fun j => isClosed_Ici.preimage (hcx j)).inter
      (isClosed_singleton.preimage (hcy ⟨0, hN⟩))).inter
      (isClosed_iInter fun j => isClosed_Icc.preimage (hcy j))).inter
      (isClosed_eq hcs1 hcs2)).inter
      (isClosed_eq hcp1 hcp2))
  exact hK.of_isClosed_subset hS_closed hSK

private lemma isMaxOn_exists_zero {N : ℕ} (hN : 3 ≤ N)
    {p : (Fin N → ℝ) × (Fin N → ℝ)}
    (hp : threeMeanConstraints (by omega) p.1 p.2)
    (hmax : IsMaxOn (fun q => q.1 ⟨0, by omega⟩)
      {q | threeMeanConstraints (by omega) q.1 q.2} p) :
    ∃ j : Fin N, p.1 j = 0 ∨ p.2 j = 0 := by
  classical
  by_contra! hne
  have hN0 : 0 < N := by omega
  rcases (threeMeanConstraints_iff hN0 p.1 p.2).1 hp with ⟨hx0, hy0, hy01, hsum, hprod⟩
  have hxp : ∀ j, 0 < p.1 j := fun j => lt_of_le_of_ne (hx0 j) (hne j).1.symm
  have hyp : ∀ j, 0 < p.2 j := fun j => lt_of_le_of_ne (hy01 j).1 (hne j).2.symm
  have h_lower : (N : ℝ) - 1 ≤ p.1 ⟨0, hN0⟩ := by
    have hk : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, hN0⟩ := by simp [Fin.ext_iff]
    have hmem : (canonicalExtremizerX N hN0, canonicalExtremizerY N ⟨1, by omega⟩) ∈
        {q : (Fin N → ℝ) × (Fin N → ℝ) | threeMeanConstraints hN0 q.1 q.2} :=
      canonicalExtremizer_mem hN hk
    have hle := hmax hmem
    simpa [canonicalExtremizerX] using hle
  let E := (Fin N → ℝ) × (Fin N → ℝ)
  let Lx (j : Fin N) : StrongDual ℝ E :=
    (ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))
  let Ly (j : Fin N) : StrongDual ℝ E :=
    (ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))
  have hLx (i : Fin N) (a b : Fin N → ℝ) : Lx i (a, b) = a i := rfl
  have hLy (i : Fin N) (a b : Fin N → ℝ) : Ly i (a, b) = b i := rfl
  let J : Finset (Fin N) := Finset.univ.filter (fun j => p.2 j = 1)
  have h0J : ⟨0, hN0⟩ ∈ J := by simp [J, hy0]
  let ι := Fin 2 ⊕ {j : Fin N // j ∈ J}
  let f : ι → E → ℝ := fun i q =>
    match i with
    | Sum.inl 0 => ∑ j, q.1 j - ∑ j, q.2 j
    | Sum.inl 1 => ∑ j, Real.log (q.1 j) - ∑ j, Real.log (q.2 j)
    | Sum.inr j => q.2 j.1
  let f' : ι → StrongDual ℝ E := fun i =>
    match i with
    | Sum.inl 0 => ∑ j, Lx j - ∑ j, Ly j
    | Sum.inl 1 => ∑ j, (p.1 j)⁻¹ • Lx j - ∑ j, (p.2 j)⁻¹ • Ly j
    | Sum.inr j => Ly j.1
  have hf' : ∀ i : ι, HasStrictFDerivAt (f i) (f' i) p := by
    intro i
    rcases i with k | j
    · fin_cases k
      · exact (HasStrictFDerivAt.fun_sum fun j _ => (Lx j).hasStrictFDerivAt).fun_sub
          (HasStrictFDerivAt.fun_sum fun j _ => (Ly j).hasStrictFDerivAt)
      · exact (HasStrictFDerivAt.fun_sum fun j _ =>
            (Real.hasStrictDerivAt_log_of_pos (hxp j)).comp_hasStrictFDerivAt p
              (Lx j).hasStrictFDerivAt).fun_sub
          (HasStrictFDerivAt.fun_sum fun j _ =>
            (Real.hasStrictDerivAt_log_of_pos (hyp j)).comp_hasStrictFDerivAt p
              (Ly j).hasStrictFDerivAt)
    · exact (Ly j.1).hasStrictFDerivAt
  let φ : E → ℝ := fun q => q.1 ⟨0, hN0⟩
  let φ' : StrongDual ℝ E := Lx ⟨0, hN0⟩
  have hφ' : HasStrictFDerivAt φ φ' p := (Lx ⟨0, hN0⟩).hasStrictFDerivAt
  let U : Set E :=
    {q | (∀ j, 0 < q.1 j) ∧ (∀ j, j ∉ J → 0 < q.2 j ∧ q.2 j < 1)}
  have hU_open : IsOpen U := by
    have hUeq : U =
        (⋂ j : Fin N, (fun q : E => q.1 j) ⁻¹' Set.Ioi 0) ∩
        (⋂ j : {j : Fin N // j ∉ J}, (fun q : E => q.2 j.1) ⁻¹' Set.Ioo 0 1) := by
      ext q
      simp [U, Set.mem_iInter, Set.mem_Ioo, Set.mem_Ioi]
    rw [hUeq]
    refine (isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage ?_).inter
      (isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage ?_)
    · exact (continuous_apply j).comp continuous_fst
    · exact (continuous_apply j.1).comp continuous_snd
  have hpU : p ∈ U := by
    refine ⟨hxp, fun j hj => ⟨hyp j, ?_⟩⟩
    have hne1 : p.2 j ≠ 1 := by
      intro h1
      exact hj (Finset.mem_filter.2 ⟨mem_univ j, h1⟩)
    exact lt_of_le_of_ne (hy01 j).2 hne1
  have hU_sub : U ∩ {q : E | ∀ i, f i q = f i p} ⊆
      {q : E | threeMeanConstraints hN0 q.1 q.2} := by
    intro q ⟨hqU, hfq⟩
    rw [Set.mem_ofPred_eq, threeMeanConstraints_iff]
    have hqxp : ∀ j, 0 < q.1 j := hqU.1
    have hqy0 : q.2 ⟨0, hN0⟩ = 1 := by
      have h := hfq (Sum.inr ⟨⟨0, hN0⟩, h0J⟩)
      simpa [f, hy0] using h
    have hqy01 : ∀ j, 0 ≤ q.2 j ∧ q.2 j ≤ 1 := by
      intro j
      by_cases hj : j ∈ J
      · have h := hfq (Sum.inr ⟨j, hj⟩)
        have hpj : p.2 j = 1 := (Finset.mem_filter.1 hj).2
        have hqj : q.2 j = 1 := by simpa [f, hpj] using h
        rw [hqj]
        norm_num
      · exact ⟨(hqU.2 j hj).1.le, (hqU.2 j hj).2.le⟩
    have hqyp : ∀ j, 0 < q.2 j := by
      intro j
      by_cases hj : j ∈ J
      · have h := hfq (Sum.inr ⟨j, hj⟩)
        have hpj : p.2 j = 1 := (Finset.mem_filter.1 hj).2
        have hqj : q.2 j = 1 := by simpa [f, hpj] using h
        linarith
      · exact (hqU.2 j hj).1
    have hqsum : ∑ j, q.1 j = ∑ j, q.2 j := by
      have h := hfq (Sum.inl 0)
      have hp0 : f (Sum.inl 0) p = 0 := sub_eq_zero.2 hsum
      dsimp [f] at h hp0
      linarith
    have hqprod : ∏ j, q.1 j = ∏ j, q.2 j := by
      have h := hfq (Sum.inl 1)
      have hplog : ∑ j, Real.log (p.1 j) = ∑ j, Real.log (p.2 j) := by
        rw [← Real.log_prod (fun j _ => (hxp j).ne'),
          ← Real.log_prod (fun j _ => (hyp j).ne'), hprod]
      have hqlog : ∑ j, Real.log (q.1 j) = ∑ j, Real.log (q.2 j) := by
        dsimp [f] at h
        linarith
      calc ∏ j, q.1 j = ∏ j, Real.exp (Real.log (q.1 j)) :=
            prod_congr rfl fun j _ => (Real.exp_log (hqxp j)).symm
        _ = Real.exp (∑ j, Real.log (q.1 j)) := (Real.exp_sum _ _).symm
        _ = Real.exp (∑ j, Real.log (q.2 j)) := by rw [hqlog]
        _ = ∏ j, Real.exp (Real.log (q.2 j)) := Real.exp_sum _ _
        _ = ∏ j, q.2 j := prod_congr rfl fun j _ => Real.exp_log (hqyp j)
    exact ⟨fun j => (hqxp j).le, hqy0, hqy01, hqsum, hqprod⟩
  have hextr : IsLocalExtrOn φ {q : E | ∀ i, f i q = f i p} p :=
    Or.inr (Filter.eventually_iff_exists_mem.2 ⟨{q : E | ∀ i, f i q = f i p} ∩ U,
      inter_mem_nhdsWithin _ (hU_open.mem_nhds hpU),
      fun _ hq => hmax (hU_sub ⟨hq.2, hq.1⟩)⟩)
  obtain ⟨Λ, Λ₀, hΛ_nz, hΛ_eq⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt hf' hφ'
  let α : ℝ := Λ (Sum.inl 0)
  let β : ℝ := Λ (Sum.inl 1)
  have h_eval_x : ∀ j : Fin N,
      α + β * (p.1 j)⁻¹ + (if j = ⟨0, hN0⟩ then Λ₀ else 0) = 0 := by
    intro j
    have h := congrArg (fun L : StrongDual ℝ E => L (Pi.single j 1, 0)) hΛ_eq
    rw [add_apply, sum_apply, Fintype.sum_sum_type, Fin.sum_univ_two, zero_apply] at h
    dsimp [f', φ'] at h
    have h0 : (Λ (Sum.inl 0) • (∑ i, Lx i - ∑ i, Ly i)) (Pi.single j 1, 0) = α := by
      simp [α, smul_apply, sub_apply, sum_apply, hLx, hLy, Pi.single_apply]
    have h1 : (Λ (Sum.inl 1) • (∑ i, (p.1 i)⁻¹ • Lx i - ∑ i, (p.2 i)⁻¹ • Ly i))
        (Pi.single j 1, 0) = β * (p.1 j)⁻¹ := by
      simp [β, smul_apply, sub_apply, sum_apply, hLx, hLy, Pi.single_apply, mul_ite]
    have hinr : ∑ k ∈ J.attach, (Λ (Sum.inr k) • Ly k.1) (Pi.single j 1, 0) = 0 :=
      sum_eq_zero fun k _ => by rw [smul_apply, smul_eq_mul, hLy, Pi.zero_apply, mul_zero]
    have hφe : (Λ₀ • Lx ⟨0, hN0⟩) (Pi.single j 1, 0) = if j = ⟨0, hN0⟩ then Λ₀ else 0 := by
      rw [smul_apply, smul_eq_mul, hLx, Pi.single_apply]
      by_cases hj : j = ⟨0, hN0⟩
      · simp [hj]
      · simp [hj, Ne.symm hj]
    rw [h0, h1, hinr, hφe, add_zero] at h
    exact h
  have h_eval_y : ∀ j : Fin N, j ∉ J → α + β * (p.2 j)⁻¹ = 0 := by
    intro j hj
    have h := congrArg (fun L : StrongDual ℝ E => L (0, Pi.single j 1)) hΛ_eq
    rw [add_apply, sum_apply, Fintype.sum_sum_type, Fin.sum_univ_two, zero_apply] at h
    dsimp [f', φ'] at h
    have h0 : (Λ (Sum.inl 0) • (∑ i, Lx i - ∑ i, Ly i)) (0, Pi.single j 1) = -α := by
      simp [α, smul_apply, sub_apply, sum_apply, hLx, hLy, Pi.single_apply]
    have h1 : (Λ (Sum.inl 1) • (∑ i, (p.1 i)⁻¹ • Lx i - ∑ i, (p.2 i)⁻¹ • Ly i))
        (0, Pi.single j 1) = -(β * (p.2 j)⁻¹) := by
      simp [β, smul_apply, sub_apply, sum_apply, hLx, hLy, Pi.single_apply, mul_ite]
    have hinr : ∑ k ∈ J.attach, (Λ (Sum.inr k) • Ly k.1) (0, Pi.single j 1) = 0 := by
      refine sum_eq_zero fun k _ => ?_
      have hkj : k.1 ≠ j := fun heq => hj (heq ▸ k.2)
      rw [smul_apply, smul_eq_mul, hLy, Pi.single_eq_of_ne hkj, mul_zero]
    have hφe : (Λ₀ • Lx ⟨0, hN0⟩) (0, Pi.single j 1) = 0 := by
      rw [smul_apply, smul_eq_mul, hLx, Pi.zero_apply, mul_zero]
    rw [h0, h1, hinr, hφe, add_zero, add_zero] at h
    linarith
  have h_eval_yJ : ∀ j : {j : Fin N // j ∈ J},
      Λ (Sum.inr j) = α + β * (p.2 j.1)⁻¹ := by
    intro j
    have h := congrArg (fun L : StrongDual ℝ E => L (0, Pi.single j.1 1)) hΛ_eq
    rw [add_apply, sum_apply, Fintype.sum_sum_type, Fin.sum_univ_two, zero_apply] at h
    dsimp [f', φ'] at h
    have h0 : (Λ (Sum.inl 0) • (∑ i, Lx i - ∑ i, Ly i)) (0, Pi.single j.1 1) = -α := by
      simp [α, smul_apply, sub_apply, sum_apply, hLx, hLy, Pi.single_apply]
    have h1 : (Λ (Sum.inl 1) • (∑ i, (p.1 i)⁻¹ • Lx i - ∑ i, (p.2 i)⁻¹ • Ly i))
        (0, Pi.single j.1 1) = -(β * (p.2 j.1)⁻¹) := by
      simp [β, smul_apply, sub_apply, sum_apply, hLx, hLy, Pi.single_apply, mul_ite]
    have hinr : ∑ k ∈ J.attach,
        (Λ (Sum.inr k) • Ly k.1) (0, Pi.single j.1 1) = Λ (Sum.inr j) := by
      rw [sum_eq_single j]
      · rw [smul_apply, smul_eq_mul, hLy, Pi.single_eq_same, mul_one]
      · intro k _ hkj
        have hne_val : k.1 ≠ j.1 := fun heq => hkj (Subtype.ext heq)
        rw [smul_apply, smul_eq_mul, hLy, Pi.single_eq_of_ne hne_val, mul_zero]
      · intro hmem
        exact (hmem (mem_attach _ j)).elim
    have hφe : (Λ₀ • Lx ⟨0, hN0⟩) (0, Pi.single j.1 1) = 0 := by
      rw [smul_apply, smul_eq_mul, hLx, Pi.zero_apply, mul_zero]
    rw [h0, h1, hinr, hφe, add_zero] at h
    linarith
  have hΛ₀ : Λ₀ ≠ 0 := by
    intro h0
    have h_all : ∀ j : Fin N, α + β * (p.1 j)⁻¹ = 0 := by
      intro j
      have hj := h_eval_x j
      rw [h0, ite_self, add_zero] at hj
      exact hj
    by_cases hβ : β = 0
    · have hα : α = 0 := by
        have := h_all ⟨0, hN0⟩
        rwa [hβ, zero_mul, add_zero] at this
      apply hΛ_nz
      change (Λ, Λ₀) = (0, 0)
      congr 1
      funext i
      rcases i with k | j
      · fin_cases k
        · exact hα
        · exact hβ
      · rw [h_eval_yJ j, hα, hβ, zero_mul, add_zero]; rfl
    · have hx_const : ∀ j : Fin N, p.1 j = p.1 ⟨0, hN0⟩ := by
        intro j
        have hj := h_all j
        have h0' := h_all ⟨0, hN0⟩
        have hinv : (p.1 j)⁻¹ = (p.1 ⟨0, hN0⟩)⁻¹ := by
          apply mul_left_cancel₀ hβ
          linarith
        exact inv_injective hinv
      have hNx : (N : ℝ) * p.1 ⟨0, hN0⟩ ≤ (N : ℝ) := by
        calc (N : ℝ) * p.1 ⟨0, hN0⟩ = ∑ j : Fin N, p.1 j := by
              simp [hx_const]
          _ = ∑ j : Fin N, p.2 j := hsum
          _ ≤ ∑ _j : Fin N, (1 : ℝ) := sum_le_sum fun j _ => (hy01 j).2
          _ = (N : ℝ) := by simp
      have hN_posR : (0 : ℝ) < N := by exact_mod_cast hN0
      have hx_le1 : p.1 ⟨0, hN0⟩ ≤ 1 := by nlinarith
      have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
  have h1ne0 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, hN0⟩ := by simp [Fin.ext_iff]
  have h_eq1 : α + β * (p.1 ⟨1, by omega⟩)⁻¹ = 0 := by
    simpa [h1ne0] using h_eval_x ⟨1, by omega⟩
  have h_eq0 : α + β * (p.1 ⟨0, hN0⟩)⁻¹ + Λ₀ = 0 := by
    simpa using h_eval_x ⟨0, hN0⟩
  have hα : α ≠ 0 := by
    intro h0
    have hβ0 : β = 0 := by
      rw [h0, zero_add, mul_eq_zero] at h_eq1
      exact h_eq1.resolve_right (inv_ne_zero (hxp _).ne')
    rw [h0, hβ0, zero_mul, add_zero, zero_add] at h_eq0
    exact hΛ₀ h_eq0
  have hβ : β ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at h_eq1
    exact hα h_eq1
  let u : ℝ := -β / α
  have hx_eq_u : ∀ j : Fin N, j ≠ ⟨0, hN0⟩ → p.1 j = u := by
    intro j hj
    have h := h_eval_x j
    simp only [hj, ↓reduceIte, add_zero] at h
    have hinv : (p.1 j)⁻¹ = -α / β := eq_div_of_mul_eq hβ (by linarith)
    have hpj : p.1 j = (-α / β)⁻¹ := by rw [← hinv, inv_inv]
    rw [hpj]
    dsimp [u]
    field_simp [hα, hβ]
  have hu_pos : 0 < u := by
    rw [← hx_eq_u ⟨1, by omega⟩ h1ne0]
    exact hxp _
  have hy_eq_u : ∀ j : Fin N, j ∉ J → p.2 j = u := by
    intro j hj
    have h := h_eval_y j hj
    have hinv : (p.2 j)⁻¹ = -α / β := eq_div_of_mul_eq hβ (by linarith)
    have hpj : p.2 j = (-α / β)⁻¹ := by rw [← hinv, inv_inv]
    rw [hpj]
    dsimp [u]
    field_simp [hα, hβ]
  by_cases hall1 : ∀ j : Fin N, p.2 j = 1
  · have hsumN : ∑ j : Fin N, p.1 j = (N : ℝ) := by
      rw [hsum]
      simp [hall1]
    have hprod1 : ∏ j : Fin N, p.1 j = 1 := by
      rw [hprod]
      simp [hall1]
    have hN_posR : (0 : ℝ) < N := by exact_mod_cast hN0
    let w : Fin N → ℝ := fun _ => (N : ℝ)⁻¹
    have hw_pos : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 < w j := fun _ _ => inv_pos.2 hN_posR
    have hw_sum : ∑ j : Fin N, w j = 1 := by
      simp [w, hN_posR.ne']
    have hamgm_eq : ∏ j : Fin N, p.1 j ^ w j = ∑ j : Fin N, w j * p.1 j := by
      have hL : ∏ j : Fin N, p.1 j ^ w j = 1 := by
        calc ∏ j : Fin N, p.1 j ^ (N : ℝ)⁻¹ = (∏ j : Fin N, p.1 j) ^ (N : ℝ)⁻¹ := by
              rw [Real.finsetProd_rpow Finset.univ p.1 (fun j _ => hx0 j) (N : ℝ)⁻¹]
          _ = 1 := by rw [hprod1, Real.one_rpow]
      have hR : ∑ j : Fin N, w j * p.1 j = 1 := by
        simp [w, ← mul_sum, hsumN, hN_posR.ne']
      rw [hL, hR]
    have hconst := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ w p.1
      hw_pos hw_sum (fun j _ => hx0 j)).1 hamgm_eq
    have hNx : (N : ℝ) * p.1 ⟨0, hN0⟩ = (N : ℝ) := by
      calc (N : ℝ) * p.1 ⟨0, hN0⟩ = ∑ j : Fin N, p.1 j := by
            simp [fun j => hconst j (mem_univ j) ⟨0, hN0⟩ (mem_univ _)]
        _ = (N : ℝ) := hsumN
    have hx0_1 : p.1 ⟨0, hN0⟩ = 1 := by
      apply mul_left_cancel₀ hN_posR.ne'
      linarith
    have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  · push Not at hall1
    obtain ⟨j₀, hj₀_ne⟩ := hall1
    have hj₀_notJ : j₀ ∉ J := fun hmem => hj₀_ne (Finset.mem_filter.1 hmem).2
    have hyj₀ : p.2 j₀ = u := hy_eq_u j₀ hj₀_notJ
    have hcard_erase0 : ((Finset.univ : Finset (Fin N)).erase ⟨0, hN0⟩).card = N - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hcard_erasej : ((Finset.univ : Finset (Fin N)).erase j₀).card = N - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have h_lhs : (N : ℝ) - 1 + ((N : ℝ) - 1) * u ≤ ∑ j : Fin N, p.1 j := by
      rw [← add_sum_erase Finset.univ p.1 (mem_univ ⟨0, hN0⟩)]
      have hsum_er : ∑ j ∈ Finset.univ.erase ⟨0, hN0⟩, p.1 j = ((N : ℝ) - 1) * u := by
        calc ∑ j ∈ Finset.univ.erase ⟨0, hN0⟩, p.1 j =
              ∑ _j ∈ Finset.univ.erase ⟨0, hN0⟩, u :=
                sum_congr rfl fun j hj => hx_eq_u j (ne_of_mem_erase hj)
          _ = ((N : ℝ) - 1) * u := by
              rw [sum_const, hcard_erase0, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N),
                Nat.cast_one]
      linarith
    have h_rhs : ∑ j : Fin N, p.2 j ≤ (N : ℝ) - 1 + u := by
      rw [← add_sum_erase Finset.univ p.2 (mem_univ j₀)]
      have hsum_er : ∑ j ∈ Finset.univ.erase j₀, p.2 j ≤ (N : ℝ) - 1 := by
        calc ∑ j ∈ Finset.univ.erase j₀, p.2 j ≤
              ∑ _j ∈ Finset.univ.erase j₀, (1 : ℝ) := sum_le_sum fun j _ => (hy01 j).2
          _ = (N : ℝ) - 1 := by
              rw [sum_const, hcard_erasej, nsmul_eq_mul, mul_one,
                Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      linarith
    have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith

private lemma threeMean_eq_char {N : ℕ} (hN : 3 ≤ N) {x y : Fin N → ℝ}
    (hx0 : ∀ j, 0 ≤ x j) (hy01 : ∀ j, 0 ≤ y j ∧ y j ≤ 1)
    (hsum : ∑ j, x j = ∑ j, y j) (hprod0 : ∏ j, y j = 0)
    (hx_eq : x ⟨0, by omega⟩ = (N : ℝ) - 1) :
    (∀ j : Fin N, j ≠ ⟨0, by omega⟩ → x j = 0) ∧
      ∃ k : Fin N, y k = 0 ∧ ∀ j : Fin N, j ≠ k → y j = 1 := by
  have hN0 : 0 < N := by omega
  obtain ⟨k, _, hyk⟩ := prod_eq_zero_iff.1 hprod0
  have hcard_erasek : ((Finset.univ : Finset (Fin N)).erase k).card = N - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hx_sum_erase : ∑ j ∈ Finset.univ.erase ⟨0, hN0⟩, x j =
      ∑ j : Fin N, x j - x ⟨0, hN0⟩ := by
    linarith [add_sum_erase Finset.univ x (mem_univ ⟨0, hN0⟩)]
  have hy_sum_erase : ∑ j ∈ Finset.univ.erase k, y j = ∑ j : Fin N, y j := by
    have := add_sum_erase Finset.univ y (mem_univ k)
    linarith
  have hy_erase_le : ∑ j ∈ Finset.univ.erase k, y j ≤ (N : ℝ) - 1 := by
    calc ∑ j ∈ Finset.univ.erase k, y j ≤ ∑ _j ∈ Finset.univ.erase k, (1 : ℝ) :=
          sum_le_sum fun j _ => (hy01 j).2
      _ = (N : ℝ) - 1 := by
          rw [sum_const, hcard_erasek, nsmul_eq_mul, mul_one,
            Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hx_erase_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase ⟨0, hN0⟩, x j :=
    sum_nonneg fun j _ => hx0 j
  have hx_erase_zero : ∑ j ∈ Finset.univ.erase ⟨0, hN0⟩, x j = 0 := by linarith
  have hy_erase_eq : ∑ j ∈ Finset.univ.erase k, y j = (N : ℝ) - 1 := by linarith
  refine ⟨fun j hj => ?_, ⟨k, hyk, fun j hj => ?_⟩⟩
  · exact (sum_eq_zero_iff_of_nonneg fun i _ => hx0 i).1 hx_erase_zero j
      (mem_erase.2 ⟨hj, mem_univ _⟩)
  · have h_sub_zero : ∑ i ∈ Finset.univ.erase k, (1 - y i) = 0 := by
      rw [sum_sub_distrib, sum_const, hcard_erasek, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, hy_erase_eq, sub_self]
    have h1y := (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (hy01 i).2).1 h_sub_zero j
      (mem_erase.2 ⟨hj, mem_univ _⟩)
    linarith

/-- **Solution to the normalized three-mean problem**: for `N ≥ 3`, the maximum value of `x 0`
subject to `threeMeanConstraints` is `N - 1`, attained uniquely when `x j = 0` for all `j ≠ 0`
and all but one `y j` equal `1`, the remaining one being `0`. -/
theorem threeMeanProblem_soln {N : ℕ} (hN : 3 ≤ N) :
    (∀ x y : Fin N → ℝ, threeMeanConstraints (by omega) x y → x ⟨0, by omega⟩ ≤ (N : ℝ) - 1) ∧
    (∀ x y : Fin N → ℝ, threeMeanConstraints (by omega) x y →
      (x ⟨0, by omega⟩ = (N : ℝ) - 1 ↔
        (∀ j : Fin N, j ≠ ⟨0, by omega⟩ → x j = 0) ∧
          ∃ k : Fin N, y k = 0 ∧ ∀ j : Fin N, j ≠ k → y j = 1)) ∧
    (∃ x y : Fin N → ℝ, threeMeanConstraints (by omega) x y ∧ x ⟨0, by omega⟩ = (N : ℝ) - 1) := by
  have hN0 : 0 < N := by omega
  let S : Set ((Fin N → ℝ) × (Fin N → ℝ)) := {p | threeMeanConstraints hN0 p.1 p.2}
  have hk_ne : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, hN0⟩ := by simp [Fin.ext_iff]
  have h_ex : (canonicalExtremizerX N hN0, canonicalExtremizerY N ⟨1, by omega⟩) ∈ S :=
    canonicalExtremizer_mem hN hk_ne
  obtain ⟨p, hpS, hpMax⟩ := (isCompact_threeMeanSet hN0).exists_isMaxOn
    ⟨_, h_ex⟩ (continuous_apply ⟨0, hN0⟩ |>.comp continuous_fst).continuousOn
  have hp_le : p.1 ⟨0, hN0⟩ ≤ (N : ℝ) - 1 := by
    obtain ⟨j, hj⟩ := isMaxOn_exists_zero hN hpS hpMax
    rcases (threeMeanConstraints_iff hN0 p.1 p.2).1 hpS with ⟨hx0, _, hy01, hsum, hprod⟩
    have hprod_y0 : ∏ i, p.2 i = 0 := by
      rcases hj with hxj | hyj
      · rw [← hprod]; exact prod_eq_zero (mem_univ j) hxj
      · exact prod_eq_zero (mem_univ j) hyj
    obtain ⟨k, _, hyk⟩ := prod_eq_zero_iff.1 hprod_y0
    have hcard_erasek : ((Finset.univ : Finset (Fin N)).erase k).card = N - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hx_le_sum : p.1 ⟨0, hN0⟩ ≤ ∑ i, p.1 i :=
      single_le_sum (fun i _ => hx0 i) (mem_univ _)
    have hy_sum_le : ∑ i, p.2 i ≤ (N : ℝ) - 1 := by
      rw [← add_sum_erase Finset.univ p.2 (mem_univ k), hyk, zero_add]
      calc ∑ i ∈ Finset.univ.erase k, p.2 i ≤ ∑ _i ∈ Finset.univ.erase k, (1 : ℝ) :=
            sum_le_sum fun i _ => (hy01 i).2
        _ = (N : ℝ) - 1 := by
            rw [sum_const, hcard_erasek, nsmul_eq_mul, mul_one,
              Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    linarith
  have hbound : ∀ x y : Fin N → ℝ, threeMeanConstraints hN0 x y → x ⟨0, hN0⟩ ≤ (N : ℝ) - 1 :=
    fun x y hxy => le_trans (hpMax (show (x, y) ∈ S from hxy)) hp_le
  refine ⟨hbound, fun x y hxy => ⟨fun hx_eq => ?_, fun ⟨hx_zero, k, hyk, hy_one⟩ => ?_⟩, ?_⟩
  · have hxy_max : IsMaxOn (fun q => q.1 ⟨0, hN0⟩) S (x, y) := fun q hq => by
      have := hbound q.1 q.2 hq
      dsimp at this ⊢
      linarith
    obtain ⟨j, hj⟩ := isMaxOn_exists_zero hN hxy hxy_max
    rcases (threeMeanConstraints_iff hN0 x y).1 hxy with ⟨hx0, _, hy01, hsum, hprod⟩
    have hprod_y0 : ∏ i, y i = 0 := by
      rcases hj with hxj | hyj
      · rw [← hprod]; exact prod_eq_zero (mem_univ j) hxj
      · exact prod_eq_zero (mem_univ j) hyj
    exact threeMean_eq_char hN hx0 hy01 hsum hprod_y0 hx_eq
  · rcases (threeMeanConstraints_iff hN0 x y).1 hxy with ⟨_, _, _, hsum, _⟩
    have hxsum : ∑ j, x j = x ⟨0, hN0⟩ := by
      rw [← add_sum_erase Finset.univ x (mem_univ ⟨0, hN0⟩),
        sum_eq_zero fun j hj => hx_zero j (ne_of_mem_erase hj), add_zero]
    have hysum : ∑ j, y j = (N : ℝ) - 1 := by
      have hcard_erasek : ((Finset.univ : Finset (Fin N)).erase k).card = N - 1 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      rw [← add_sum_erase Finset.univ y (mem_univ k), hyk, zero_add]
      calc ∑ j ∈ Finset.univ.erase k, y j = ∑ _j ∈ Finset.univ.erase k, (1 : ℝ) :=
            sum_congr rfl fun j hj => hy_one j (ne_of_mem_erase hj)
        _ = (N : ℝ) - 1 := by
            rw [sum_const, hcard_erasek, nsmul_eq_mul, mul_one,
              Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    linarith
  · exact ⟨canonicalExtremizerX N hN0, canonicalExtremizerY N ⟨1, by omega⟩, h_ex,
      by simp [canonicalExtremizerX]⟩

private lemma sup'_comp_perm {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (f ∘ σ) =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ f := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun j _ => Finset.le_sup' f (Finset.mem_univ (σ j))
  · refine Finset.sup'_le _ _ fun j _ => ?_
    have hj : (f ∘ σ) (σ.symm j) = f j := by simp
    rw [← hj]
    exact Finset.le_sup' (f ∘ σ) (Finset.mem_univ (σ.symm j))

/-- **Three-mean theorem**: for `N ≥ 3` and nonnegative `N`-tuples `x, y : Fin N → ℝ` with
`∑ x_j = ∑ y_j` and `∏ x_j = ∏ y_j`, we have `max_j x_j ≤ (N - 1) * max_j y_j`. Equality holds if
and only if there exists `c ≥ 0` such that, after permuting `x` and `y` into decreasing order,
`x = c (N - 1, 0, ..., 0)` and `y = c (1, ..., 1, 0)`. -/
theorem threeMeanTheorem {N : ℕ} (hN : 3 ≤ N) (x y : Fin N → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hsum : ∑ j, x j = ∑ j, y j) (hprod : ∏ j, x j = ∏ j, y j) :
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x ≤
      ((N : ℝ) - 1) * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ y ∧
    (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x =
        ((N : ℝ) - 1) * Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ y ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∃ σ τ : Equiv.Perm (Fin N),
        (∀ j, x (σ j) = if j = ⟨0, by omega⟩ then c * ((N : ℝ) - 1) else 0) ∧
        (∀ j, y (τ j) = if j = ⟨N - 1, by omega⟩ then 0 else c)) := by
  have hN0 : 0 < N := by omega
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN0⟩, Finset.mem_univ _⟩
  let mx : ℝ := Finset.univ.sup' hne x
  let my : ℝ := Finset.univ.sup' hne y
  change mx ≤ ((N : ℝ) - 1) * my ∧
    (mx = ((N : ℝ) - 1) * my ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∃ σ τ : Equiv.Perm (Fin N),
        (∀ j, x (σ j) = if j = ⟨0, hN0⟩ then c * ((N : ℝ) - 1) else 0) ∧
        (∀ j, y (τ j) = if j = ⟨N - 1, by omega⟩ then 0 else c))
  have hmy_nonneg : 0 ≤ my := le_trans (hy ⟨0, hN0⟩) (Finset.le_sup' y (Finset.mem_univ ⟨0, hN0⟩))
  rcases eq_or_lt_of_le hmy_nonneg with hmy0 | hmy_pos
  · have hy_zero : ∀ j, y j = 0 := fun j =>
      le_antisymm (le_trans (Finset.le_sup' y (Finset.mem_univ j)) hmy0.symm.le) (hy j)
    have hsumx0 : ∑ j, x j = 0 := by rw [hsum]; simp [hy_zero]
    have hx_zero : ∀ j, x j = 0 := fun j =>
      (sum_eq_zero_iff_of_nonneg fun i _ => hx i).1 hsumx0 j (mem_univ j)
    have hmx0 : mx = 0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ => (hx_zero j).le)
        (le_trans (hx ⟨0, hN0⟩) (Finset.le_sup' x (Finset.mem_univ ⟨0, hN0⟩)))
    refine ⟨by rw [hmx0, ← hmy0, mul_zero],
      ⟨fun _ => ?_, fun _ => by rw [hmx0, ← hmy0, mul_zero]⟩⟩
    exact ⟨0, le_rfl, Equiv.refl _, Equiv.refl _,
      fun j => by simp [hx_zero], fun j => by simp [hy_zero]⟩
  · obtain ⟨ix, _, hix⟩ := Finset.exists_mem_eq_sup' hne x
    obtain ⟨iy, _, hiy⟩ := Finset.exists_mem_eq_sup' hne y
    let σ₀ : Equiv.Perm (Fin N) := Equiv.swap ⟨0, hN0⟩ ix
    let τ₀ : Equiv.Perm (Fin N) := Equiv.swap ⟨0, hN0⟩ iy
    let x' : Fin N → ℝ := fun j => x (σ₀ j) / my
    let y' : Fin N → ℝ := fun j => y (τ₀ j) / my
    have hcon : threeMeanConstraints hN0 x' y' := by
      rw [threeMeanConstraints_iff]
      refine ⟨fun j => div_nonneg (hx _) hmy_pos.le, ?_,
        fun j => ⟨div_nonneg (hy _) hmy_pos.le, ?_⟩, ?_, ?_⟩
      · dsimp [y', τ₀]
        rw [Equiv.swap_apply_left, ← hiy, div_self hmy_pos.ne']
      · exact (div_le_one hmy_pos).2 (Finset.le_sup' y (Finset.mem_univ _))
      · simp only [x', y', ← sum_div]
        rw [Equiv.sum_comp σ₀ x, Equiv.sum_comp τ₀ y, hsum]
      · simp only [x', y', prod_div_distrib, Equiv.prod_comp σ₀ x, Equiv.prod_comp τ₀ y, hprod]
    have hsoln := threeMeanProblem_soln hN
    have hx'0_le : x' ⟨0, hN0⟩ ≤ (N : ℝ) - 1 := hsoln.1 x' y' hcon
    have hx'0_eq : x' ⟨0, hN0⟩ = mx / my := by
      dsimp [x', σ₀]
      rw [Equiv.swap_apply_left, ← hix]
    have hineq : mx ≤ ((N : ℝ) - 1) * my := by
      rw [hx'0_eq, div_le_iff₀ hmy_pos] at hx'0_le
      exact hx'0_le
    refine ⟨hineq, ⟨fun heq => ?_, fun ⟨c, hc, σ, τ, hσ, hτ⟩ => ?_⟩⟩
    · have hx'0_eq_N : x' ⟨0, hN0⟩ = (N : ℝ) - 1 := by
        rw [hx'0_eq, heq, mul_div_cancel_right₀ _ hmy_pos.ne']
      obtain ⟨hx'_zero, k, hy'k, hy'_one⟩ := (hsoln.2.1 x' y' hcon).1 hx'0_eq_N
      refine ⟨my, hmy_pos.le, σ₀, τ₀ * Equiv.swap ⟨N - 1, by omega⟩ k, fun j => ?_, fun j => ?_⟩
      · by_cases hj : j = ⟨0, hN0⟩
        · subst hj
          have h1 := hx'0_eq_N
          dsimp [x'] at h1
          rw [div_eq_iff hmy_pos.ne'] at h1
          simp only [↓reduceIte]
          linarith
        · have h1 := hx'_zero j hj
          dsimp [x'] at h1
          rw [div_eq_zero_iff] at h1
          simp only [hj, ↓reduceIte]
          exact h1.resolve_right hmy_pos.ne'
      · simp only [Equiv.Perm.mul_apply]
        by_cases hj : j = ⟨N - 1, by omega⟩
        · subst hj
          simp only [Equiv.swap_apply_left, ↓reduceIte]
          have h1 := hy'k
          dsimp [y'] at h1
          rw [div_eq_zero_iff] at h1
          exact h1.resolve_right hmy_pos.ne'
        · have hne_k : Equiv.swap ⟨N - 1, by omega⟩ k j ≠ k := by
            intro hsw
            apply hj
            exact (Equiv.swap ⟨N - 1, by omega⟩ k).injective
              (hsw.trans (Equiv.swap_apply_left _ _).symm)
          have h1 := hy'_one _ hne_k
          dsimp [y'] at h1
          rw [div_eq_iff hmy_pos.ne'] at h1
          simp only [hj, ↓reduceIte]
          linarith
    · have hN1_nonneg : (0 : ℝ) ≤ (N : ℝ) - 1 := by
        have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have hmx_eq : mx = c * ((N : ℝ) - 1) := by
        change Finset.univ.sup' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ x = _
        rw [← sup'_comp_perm hN0 x σ]
        refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) ?_
        · rw [Function.comp_apply, hσ j]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg hc hN1_nonneg
        · have hle := Finset.le_sup' (x ∘ σ) (Finset.mem_univ ⟨0, hN0⟩)
          simpa [Function.comp_apply, hσ ⟨0, hN0⟩] using hle
      have hmy_eq : my = c := by
        change Finset.univ.sup' ⟨⟨0, hN0⟩, Finset.mem_univ _⟩ y = _
        rw [← sup'_comp_perm hN0 y τ]
        refine le_antisymm (Finset.sup'_le _ _ fun j _ => ?_) ?_
        · rw [Function.comp_apply, hτ j]
          split_ifs
          · exact hc
          · exact le_rfl
        · have h0_ne : (⟨0, hN0⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
            simp [Fin.ext_iff]
            omega
          have hle := Finset.le_sup' (y ∘ τ) (Finset.mem_univ ⟨0, hN0⟩)
          simpa [Function.comp_apply, hτ ⟨0, hN0⟩, h0_ne] using hle
      rw [hmx_eq, hmy_eq, mul_comm]

end Papers.arxiv_2109_14472
