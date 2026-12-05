module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steve Alpern and Li Zeng, "Social Distancing, Gathering, Search Games: Mobile Agents on Simple
Networks", arXiv:2111.05958 (v1), https://arxiv.org/abs/2111.05958. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import TauCeti.Probability.MarkovChain.FiniteEntrance

/-!
# Fundamental Matrix, Symmetry Lumpability, and Terminal Absorption Payoffs

Formalizes the finite-state absorbing Markov chain machinery of Section 2.2 (Equations
`\eqref{simul}`, `\eqref{t}`, and `\eqref{F}`) of Steve Alpern and Li Zeng, *Social Distancing,
Gathering, Search Games: Mobile Agents on Simple Networks* (`arXiv:2111.05958v1`):

- **Fundamental matrix and absorption times**: `fundamentalMatrix_mulVec_ones`
  (`t = (1 - B)⁻¹ *ᵥ 1`) and `meanSetHittingTime_eq_of_submatrix` linking `(1 - B) *ᵥ t = 1`
  directly to `ProbabilityTheory.Kernel.meanSetHittingTime`.
- **Symmetry / strong-lumpability reduction**: `CanExit`, `reachability_of_lumped_canExit`, and
  `meanSetHittingTime_eq_of_lumped`, allowing quotient-state matrices `B_Q` to certify both
  multi-step reachability and exact mean hitting times on the unreduced multi-agent state space.
- **Disjoint closed traps**: `meanSetHittingTime_eq_top_of_closed` and
  `expectedAbsorptionPayoff_eq_zero_of_closed` for invariant non-absorbing subsets.
- **Expected terminal absorption payoffs**: `expectedAbsorptionPayoff`, its Dirichlet harmonic
  uniqueness `expectedAbsorptionPayoff_eq_of_harmonic`, and its lumped matrix characterization
  `expectedAbsorptionPayoff_eq_of_lumped` (used in Sections 4.4 and 6).

## Main declarations

- `Papers.arxiv_2111_05958.fundamentalMatrix_mulVec_ones`,
  `Papers.arxiv_2111_05958.meanSetHittingTime_eq_of_submatrix`: fundamental-matrix solution for
  expected absorption times.
- `Papers.arxiv_2111_05958.CanExit`,
  `Papers.arxiv_2111_05958.reachability_of_lumped_canExit`,
  `Papers.arxiv_2111_05958.meanSetHittingTime_eq_of_lumped`: strong-lumpability reduction for
  expected absorption times.
- `Papers.arxiv_2111_05958.meanSetHittingTime_eq_top_of_closed`,
  `Papers.arxiv_2111_05958.expectedAbsorptionPayoff_eq_zero_of_closed`: closed-trap identities.
- `Papers.arxiv_2111_05958.expectedAbsorptionPayoff`,
  `Papers.arxiv_2111_05958.expectedAbsorptionPayoff_eq_of_harmonic`,
  `Papers.arxiv_2111_05958.expectedAbsorptionPayoff_eq_of_lumped`: expected terminal absorption
  payoffs and lumped linear-system characterization.

## Source correspondence

- Section 2.2, Equations `\eqref{simul}`, `\eqref{t}`, `\eqref{F}` (lines 307–348):
  `fundamentalMatrix_mulVec_ones`, `meanSetHittingTime_eq_of_submatrix`,
  `meanSetHittingTime_eq_of_lumped`, `expectedAbsorptionPayoff_eq_of_lumped`.

## Formalization Notes

In Equation `\eqref{F}` (`name.tex` line 334), the text writes `F = (I_N - B)⁻¹ J_n` after writing
`t = F J_n` in Equation `\eqref{t}` (line 331), whereas the fundamental matrix itself is
`F = (I_N - B)⁻¹` (as used from Equation `\eqref{F1}` onward). We formulate the inverse relation as
`t = (1 - B)⁻¹.mulVec (fun _ ↦ 1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2111_05958

section AbsorbingChains

/-- Fundamental-matrix inverse solution: if `1 - B` has unit determinant and `(1 - B) *ᵥ t = 1`,
then `t = (1 - B)⁻¹ *ᵥ 1`. -/
theorem fundamentalMatrix_mulVec_ones {T : Type*} [Fintype T] [DecidableEq T]
    {B : Matrix T T ℝ} {t : T → ℝ} (hdet : IsUnit (1 - B).det)
    (heq : (1 - B).mulVec t = fun _ ↦ 1) :
    t = (1 - B)⁻¹.mulVec (fun _ ↦ 1) := by
  rw [← heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Inductive exit reachability certificate on a reduced substochastic matrix `B`: state `q` can
exit `T_Q` if either its row sum in `B` is strictly less than `1` (direct one-step absorption) or
it has a positive-probability transition to another state that can exit. -/
inductive CanExit {T_Q : Type*} [Fintype T_Q] (B : Matrix T_Q T_Q ℝ) : T_Q → Prop
  | direct {q : T_Q} : ∑ q', B q q' < 1 → CanExit B q
  | step {q q' : T_Q} : 0 < B q q' → CanExit B q' → CanExit B q

private lemma filter_not_mem_eq_biUnion {S Q : Type*} [Fintype S] [DecidableEq S] [Fintype Q]
    [DecidableEq Q] (π : S → Q) (A_Q : Set Q) [DecidablePred (· ∈ A_Q)] :
    Finset.univ.filter (fun y : S ↦ π y ∉ A_Q) =
      Finset.univ.biUnion (fun q' : {q : Q // q ∉ A_Q} ↦
        Finset.univ.filter (fun y : S ↦ π y = q'.1)) := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hy ↦ ⟨⟨π y, hy⟩, rfl⟩, fun ⟨q', hq'⟩ ↦ hq' ▸ q'.2⟩

private lemma sum_filter_not_mem_biUnion {S Q : Type*} [Fintype S] [Fintype Q] [DecidableEq Q]
    (π : S → Q) (A_Q : Set Q) [DecidablePred (· ∈ A_Q)] (f : S → ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y ∉ A_Q), f y =
      ∑ q' : {q : Q // q ∉ A_Q}, ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y = q'.1), f y := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset {q : Q // q ∉ A_Q}) :
      Set {q : Q // q ∉ A_Q})
      (fun q' : {q : Q // q ∉ A_Q} ↦ Finset.univ.filter (fun y : S ↦ π y = q'.1)) :=
    fun q₁ _ q₂ _ hne ↦ Finset.disjoint_filter.mpr
      fun y _ h1 h2 ↦ hne (Subtype.ext (h1.symm.trans h2))
  rw [filter_not_mem_eq_biUnion π A_Q, Finset.sum_biUnion hdisj]

section FiniteChainHitting

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma lintegral_fintype_singleton (κ : Kernel S S) (x : S) (g : S → ℝ≥0∞) :
    ∫⁻ y, g y ∂(κ x) = ∑ y : S, κ x {y} * g y := by
  rw [lintegral_fintype]
  exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

/-- Finite-state fundamental-matrix characterization of expected absorption times: if every state
reaches `A` with positive probability and `t : {x : S // x ∉ A} → ℝ` is a nonnegative solution to
`(1 - B) *ᵥ t = 1` where `B i j = (κ i {j}).toReal`, then `κ.meanSetHittingTime A i = ofReal (t i)`.
-/
theorem meanSetHittingTime_eq_of_submatrix [DecidableEq S] (κ : Kernel S S) [IsMarkovKernel κ]
    {A : Set S} [DecidablePred (· ∈ A)]
    (hreach : ∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x A)
    {t : {x : S // x ∉ A} → ℝ} (ht_nonneg : ∀ i, 0 ≤ t i)
    (heq : (1 - Matrix.of (fun i j : {x : S // x ∉ A} ↦ (κ i.1 {j.1}).toReal)).mulVec t =
      fun _ ↦ 1)
    (i : {x : S // x ∉ A}) :
    κ.meanSetHittingTime A i.1 = ENNReal.ofReal (t i) := by
  let g : S → ℝ≥0∞ := fun x ↦ if hx : x ∈ A then 0 else ENNReal.ofReal (t ⟨x, hx⟩)
  have hfin : ∀ x, g x ≠ ⊤ := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [g, hx]
  have hzero : ∀ x ∈ A, g x = 0 := fun x hx ↦ by simp [g, hx]
  have hstep : ∀ x ∉ A, g x = 1 + ∫⁻ y, g y ∂(κ x) := fun x hx ↦ by
    rw [lintegral_fintype_singleton]
    have hrow := congr_fun heq ⟨x, hx⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hrow
    have htx : t ⟨x, hx⟩ = 1 + ∑ j : {y : S // y ∉ A}, (κ x {j.1}).toReal * t j := by linarith
    have hsplit : ∑ y : S, κ x {y} * g y =
        ∑ j : {y : S // y ∉ A}, κ x {j.1} * ENNReal.ofReal (t j) := by
      have h1 : ∑ y : S, κ x {y} * g y = ∑ y ∈ Finset.univ.filter (· ∉ A), κ x {y} * g y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ A <;> simp [g, hy]
      have h2 := @Finset.sum_subtype S ℝ≥0∞ _ (· ∉ A) inferInstance (Finset.univ.filter (· ∉ A))
        (fun y ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y)))
        (fun y ↦ κ x {y} * g y)
      rw [h1, h2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : j.1 ∉ A := j.2
      simp [g, hj]
    rw [hsplit]
    have hterm : ∀ j : {y : S // y ∉ A},
        κ x {j.1} * ENNReal.ofReal (t j) = ENNReal.ofReal ((κ x {j.1}).toReal * t j) := fun j ↦ by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top (κ x) _)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (ht_nonneg j)),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (ht_nonneg j)),
      ← htx]
    simp [g, hx]
  have hmain := κ.eq_meanSetHittingTime_of_finite MeasurableSet.of_discrete Measurable.of_discrete
    hfin hzero hstep hreach i.1
  simpa [g, i.2] using hmain.symm

/-- Strong lumpability combined with `CanExit` implies positive multi-step reachability of the
absorbing set `π ⁻¹' A_Q` from every state `x : S`. -/
theorem reachability_of_lumped_canExit {Q : Type*} [Fintype Q] [DecidableEq Q]
    (κ : Kernel S S) [IsMarkovKernel κ] (π : S → Q) (A_Q : Set Q) [DecidablePred (· ∈ A_Q)]
    (B_Q : Matrix {q : Q // q ∉ A_Q} {q : Q // q ∉ A_Q} ℝ)
    (hlump : ∀ (x : S) (hx : π x ∉ A_Q) (q' : {q : Q // q ∉ A_Q}),
      ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y = q'.1), (κ x {y}).toReal = B_Q ⟨π x, hx⟩ q')
    (hexit : ∀ q : {q : Q // q ∉ A_Q}, CanExit B_Q q) (x : S) :
    ∃ n : ℕ, 0 < (κ ^ n) x (π ⁻¹' A_Q) := by
  classical
  by_cases hxA : π x ∈ A_Q
  · refine ⟨0, ?_⟩
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply_of_mem (Set.mem_preimage.mpr hxA)]
    exact zero_lt_one
  · suffices ∀ (q : {q : Q // q ∉ A_Q}), CanExit B_Q q →
        ∀ z : S, π z = q.1 → ∃ n : ℕ, 0 < (κ ^ n) z (π ⁻¹' A_Q) from
      this ⟨π x, hxA⟩ (hexit ⟨π x, hxA⟩) x rfl
    intro q hcan
    induction hcan with
    | @direct q hlt =>
      intro z hz
      refine ⟨1, ?_⟩
      rw [pow_one]
      have hznot : π z ∉ A_Q := hz ▸ q.2
      have htot : ∑ y : S, (κ z {y}).toReal = 1 := by
        have h1 : κ z Set.univ = 1 := measure_univ
        have huniv : (Set.univ : Set S) = ⋃ y ∈ Finset.univ, ({y} : Set S) := by ext w; simp
        rw [huniv, measure_biUnion_finset (fun u _ v _ huv ↦ Set.disjoint_singleton.mpr huv)
          (fun u _ ↦ measurableSet_singleton u)] at h1
        have hr := congr_arg ENNReal.toReal h1
        rwa [ENNReal.toReal_sum (fun y _ ↦ measure_ne_top _ _), ENNReal.toReal_one] at hr
      have hcompl : ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y ∉ A_Q), (κ z {y}).toReal =
          ∑ q' : {q : Q // q ∉ A_Q}, B_Q ⟨π z, hznot⟩ q' := by
        rw [sum_filter_not_mem_biUnion π A_Q]
        exact Finset.sum_congr rfl fun q' _ ↦ hlump z hznot q'
      have hqeq : (⟨π z, hznot⟩ : {q : Q // q ∉ A_Q}) = q := Subtype.ext hz
      rw [hqeq] at hcompl
      have hApos : 0 < ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y ∈ A_Q), (κ z {y}).toReal := by
        have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : S ↦ π y ∈ A_Q)
          (fun y ↦ (κ z {y}).toReal)
        linarith
      have hex : ∃ y ∈ Finset.univ.filter (fun y : S ↦ π y ∈ A_Q), 0 < (κ z {y}).toReal := by
        by_contra! hle
        exact hApos.not_ge (Finset.sum_nonpos hle)
      obtain ⟨y, hy, hypos⟩ := hex
      have hyA : y ∈ π ⁻¹' A_Q := (Finset.mem_filter.mp hy).2
      have hkz : 0 < κ z {y} := pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hypos
      exact hkz.trans_le (measure_mono (Set.singleton_subset_iff.mpr hyA))
    | @step q q' hB _ ih =>
      intro z hz
      have hznot : π z ∉ A_Q := hz ▸ q.2
      have hqeq : (⟨π z, hznot⟩ : {q : Q // q ∉ A_Q}) = q := Subtype.ext hz
      have hsum : 0 < ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y = q'.1), (κ z {y}).toReal := by
        rw [hlump z hznot q', hqeq]; exact hB
      have hex : ∃ y ∈ Finset.univ.filter (fun y : S ↦ π y = q'.1), 0 < (κ z {y}).toReal := by
        by_contra! hle
        exact hsum.not_ge (Finset.sum_nonpos hle)
      obtain ⟨y, hy, hypos⟩ := hex
      obtain ⟨n, hn⟩ := ih y (Finset.mem_filter.mp hy).2
      refine ⟨n + 1, ?_⟩
      rw [Nat.add_comm n 1, Kernel.pow_add_apply_eq_lintegral κ 1 n z MeasurableSet.of_discrete,
        pow_one, lintegral_fintype_singleton]
      have hkz : 0 < κ z {y} := pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hypos
      exact (ENNReal.mul_pos hkz.ne' hn.ne').trans_le
        (Finset.single_le_sum (f := fun w ↦ κ z {w} * (κ ^ n) w (π ⁻¹' A_Q))
          (fun _ _ ↦ bot_le) (Finset.mem_univ y))

/-- Symmetry / lumpability reduction theorem for expected absorption times: if `κ` lumps onto the
reduced substochastic matrix `B_Q` on `{q : Q // q ∉ A_Q}`, every reduced state satisfies
`CanExit B_Q`, and `t_Q ≥ 0` solves `(1 - B_Q) *ᵥ t_Q = 1`, then `κ.meanSetHittingTime (π ⁻¹' A_Q)`
equals `0` on `π ⁻¹' A_Q` and `ENNReal.ofReal (t_Q ⟨π x, hx⟩)` outside `π ⁻¹' A_Q`. -/
theorem meanSetHittingTime_eq_of_lumped {Q : Type*} [Fintype Q] [DecidableEq Q]
    (κ : Kernel S S) [IsMarkovKernel κ] (π : S → Q) (A_Q : Set Q) [DecidablePred (· ∈ A_Q)]
    (B_Q : Matrix {q : Q // q ∉ A_Q} {q : Q // q ∉ A_Q} ℝ)
    (hlump : ∀ (x : S) (hx : π x ∉ A_Q) (q' : {q : Q // q ∉ A_Q}),
      ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y = q'.1), (κ x {y}).toReal = B_Q ⟨π x, hx⟩ q')
    (hexit : ∀ q : {q : Q // q ∉ A_Q}, CanExit B_Q q)
    {t_Q : {q : Q // q ∉ A_Q} → ℝ} (ht_nonneg : ∀ q, 0 ≤ t_Q q)
    (heq : (1 - B_Q).mulVec t_Q = fun _ ↦ 1) (x : S) :
    κ.meanSetHittingTime (π ⁻¹' A_Q) x =
      if hx : π x ∈ A_Q then 0 else ENNReal.ofReal (t_Q ⟨π x, hx⟩) := by
  classical
  by_cases hx : π x ∈ A_Q
  · simp only [hx, ↓reduceDIte]
    exact κ.meanSetHittingTime_eq_zero_of_mem MeasurableSet.of_discrete hx
  · simp only [hx, ↓reduceDIte]
    have hreach := reachability_of_lumped_canExit κ π A_Q B_Q hlump hexit
    let t : {y : S // y ∉ π ⁻¹' A_Q} → ℝ := fun y ↦ t_Q ⟨π y.1, y.2⟩
    have hmat : (1 - Matrix.of (fun i j : {y : S // y ∉ π ⁻¹' A_Q} ↦ (κ i.1 {j.1}).toReal)).mulVec
        t = fun _ ↦ 1 := by
      ext ⟨z, hz⟩
      have hrow := congr_fun heq ⟨π z, hz⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
        sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte] at hrow ⊢
      have hsum_eq : ∑ j : {y : S // y ∉ π ⁻¹' A_Q}, (κ z {j.1}).toReal * t j =
          ∑ q' : {q : Q // q ∉ A_Q}, B_Q ⟨π z, hz⟩ q' * t_Q q' := by
        have hlhs : ∑ j : {y : S // y ∉ π ⁻¹' A_Q}, (κ z {j.1}).toReal * t j =
            ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y ∉ A_Q),
              (if hy : π y ∉ A_Q then (κ z {y}).toReal * t_Q ⟨π y, hy⟩ else 0) := by
          have hsub := (@Finset.sum_subtype S ℝ _ (fun y : S ↦ y ∉ π ⁻¹' A_Q) inferInstance
            (Finset.univ.filter (fun y : S ↦ π y ∉ A_Q))
            (fun y ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y)))
            (fun y ↦ if hy : π y ∉ A_Q then (κ z {y}).toReal * t_Q ⟨π y, hy⟩ else 0)).symm
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsub
          have hj : π j.1 ∉ A_Q := j.2
          simp [t, hj]
        rw [hlhs, sum_filter_not_mem_biUnion π A_Q]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        calc ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y = q'.1),
              (if hy : π y ∉ A_Q then (κ z {y}).toReal * t_Q ⟨π y, hy⟩ else 0)
            = ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y = q'.1), (κ z {y}).toReal * t_Q q' := by
              refine Finset.sum_congr rfl fun y hy ↦ ?_
              have hyq : π y = q'.1 := (Finset.mem_filter.mp hy).2
              have hynot : π y ∉ A_Q := hyq ▸ q'.2
              simp [hynot, show (⟨π y, hynot⟩ : {q : Q // q ∉ A_Q}) = q' from Subtype.ext hyq]
          _ = B_Q ⟨π z, hz⟩ q' * t_Q q' := by rw [← Finset.sum_mul, hlump z hz q']
      change t_Q ⟨π z, hz⟩ - ∑ j : {y : S // y ∉ π ⁻¹' A_Q}, (κ z {j.1}).toReal * t j = 1
      linarith
    exact meanSetHittingTime_eq_of_submatrix κ hreach (fun y ↦ ht_nonneg _) hmat ⟨x, hx⟩

end FiniteChainHitting

section ClosedTrapAndAbsorptionPayoff

private lemma ae_forall_mem_of_closed {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {C : Set S} (hclosed : ∀ y ∈ C, κ y C = 1) {x : S} (hx : x ∈ C) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ∀ n, ω n ∈ C := by
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω n ∈ C := by
    intro n
    induction n with
    | zero => exact κ.ae_eval_zero_mem_of_mem MeasurableSet.of_discrete hx
    | succ n ih =>
      have hpair : Measurable (fun ω : ℕ → S ↦ (ω n, ω (n + 1))) := by fun_prop
      have htrans : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω n ∈ C → ω (n + 1) ∈ C := by
        rw [← ae_map_iff hpair.aemeasurable
          (p := fun b : S × S ↦ b.1 ∈ C → b.2 ∈ C) MeasurableSet.of_discrete,
          markovChainLaw_map_pair_succ]
        apply (Measure.ae_compProd_iff MeasurableSet.of_discrete).mpr
        refine ae_of_all _ fun y ↦ ?_
        by_cases hy : y ∈ C
        · have hcompl : κ y Cᶜ = 0 := (prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr
            (hclosed y hy)
          rw [ae_iff]
          have hset : {b : S | ¬ (y ∈ C → b ∈ C)} = Cᶜ := by ext b; simp [hy]
          rw [hset]; exact hcompl
        · simp [hy]
      filter_upwards [ih, htrans] with ω h1 h2 using h2 h1
  exact ae_all_iff.mpr hstep

/-- Closed-trap lemma: if `C : Set S` is disjoint from `A` and closed under one-step transitions
(`∀ y ∈ C, κ y C = 1`), then starting at any `x ∈ C` yields infinite mean hitting time `⊤` to `A`.
-/
theorem meanSetHittingTime_eq_top_of_closed {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {A C : Set S} (hdisj : Disjoint C A) (hclosed : ∀ y ∈ C, κ y C = 1)
    {x : S} (hx : x ∈ C) : κ.meanSetHittingTime A x = ⊤ := by
  have hae_top : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) A 0 ω) = ⊤ := by
    filter_upwards [ae_forall_mem_of_closed κ hclosed hx] with ω hω
    have htop : hittingAfter (fun n ω ↦ ω n) A 0 ω = ⊤ := by
      rw [hittingAfter_eq_top_iff]
      intro j _ hjA
      exact hdisj.le_bot ⟨hω j, hjA⟩
    rw [htop]
    exact ENat.toENNReal_top
  rw [Kernel.meanSetHittingTime_def, lintegral_congr_ae hae_top,
    MeasureTheory.lintegral_const, measure_univ, ENNReal.top_mul one_ne_zero]

/-- Trajectory-level terminal absorption integrand for nonnegative reward `r : S → ℝ` upon first
hitting `A`. -/
noncomputable def absorptionPayoffIntegrand {S : Type*} (A : Set S) (r : S → ℝ)
    (ω : ℕ → S) : ℝ≥0∞ :=
  match hittingAfter (fun n ω ↦ ω n) A 0 ω with
  | ⊤ => 0
  | WithTop.some k => ENNReal.ofReal (r (ω k))

/-- Expected terminal payoff upon absorption into `A` starting from `x : S`, valued in `ℝ` (with
paths never hitting `A` receiving payoff `0`). -/
noncomputable def expectedAbsorptionPayoff {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (A : Set S) (r : S → ℝ) (x : S) : ℝ :=
  (∫⁻ ω, absorptionPayoffIntegrand A r ω ∂markovChainLaw (Measure.dirac x) κ).toReal

/-- Definitional expansion of `expectedAbsorptionPayoff`. -/
theorem expectedAbsorptionPayoff_def {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (A : Set S) (r : S → ℝ) (x : S) :
    expectedAbsorptionPayoff κ A r x =
      (∫⁻ ω, absorptionPayoffIntegrand A r ω ∂markovChainLaw (Measure.dirac x) κ).toReal := rfl

/-- Starting inside a disjoint closed trap `C`, `expectedAbsorptionPayoff κ A r x` vanishes. -/
theorem expectedAbsorptionPayoff_eq_zero_of_closed {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    {A C : Set S} (hdisj : Disjoint C A) (hclosed : ∀ y ∈ C, κ y C = 1)
    (r : S → ℝ) {x : S} (hx : x ∈ C) : expectedAbsorptionPayoff κ A r x = 0 := by
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, absorptionPayoffIntegrand A r ω = 0 := by
    filter_upwards [ae_forall_mem_of_closed κ hclosed hx] with ω hω
    have htop : hittingAfter (fun n ω ↦ ω n) A 0 ω = ⊤ := by
      rw [hittingAfter_eq_top_iff]
      intro j _ hjA; exact hdisj.le_bot ⟨hω j, hjA⟩
    dsimp only [absorptionPayoffIntegrand]
    rw [htop]
  rw [expectedAbsorptionPayoff_def, lintegral_congr_ae hae, lintegral_zero, ENNReal.toReal_zero]

private noncomputable def truncPayoff {S : Type*} (A : Set S) (r u : S → ℝ) (n : ℕ)
    (ω : ℕ → S) : ℝ≥0∞ :=
  match hittingAfter (fun k ω ↦ ω k) A 0 ω with
  | ⊤ => ENNReal.ofReal (u (ω n))
  | WithTop.some k => if k < n then ENNReal.ofReal (r (ω k)) else ENNReal.ofReal (u (ω n))

private lemma measurable_truncPayoff {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (A : Set S) (r u : S → ℝ) (n : ℕ) :
    Measurable (truncPayoff A r u n) := by
  have hτ : Measurable (hittingAfter (fun k (ω : ℕ → S) ↦ ω k) A 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      (MeasurableSet.of_discrete : MeasurableSet A)).measurable'
  let fTail : (ℕ → S) → ℝ≥0∞ := fun ω ↦
    {ω' : ℕ → S | (n : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω'}.indicator
      ((fun z ↦ ENNReal.ofReal (u z)) ∘ fun ω' : ℕ → S ↦ ω' n) ω
  let fHit : ℕ → (ℕ → S) → ℝ≥0∞ := fun k ω ↦
    {ω' : ℕ → S | hittingAfter (fun m ω ↦ ω m) A 0 ω' = (k : WithTop ℕ)}.indicator
      ((fun z ↦ ENNReal.ofReal (r z)) ∘ fun ω' : ℕ → S ↦ ω' k) ω
  have heq : truncPayoff A r u n = fun ω ↦ fTail ω + ∑ k ∈ Finset.range n, fHit k ω := by
    ext ω
    dsimp only [truncPayoff, fTail, fHit]
    cases h : hittingAfter (fun k ω ↦ ω k) A 0 ω with
    | top =>
      change ENNReal.ofReal (u (ω n)) = _
      rw [Set.indicator_of_mem (by simp [h]), Finset.sum_eq_zero (fun k _ ↦ by
        rw [Set.indicator_of_notMem]; simp [h]), add_zero]
      rfl
    | coe m =>
      change (if m < n then ENNReal.ofReal (r (ω m)) else ENNReal.ofReal (u (ω n))) = _
      by_cases hmn : m < n
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmn hn,
          Set.indicator_of_notMem (by simp [h, not_le.mpr hmn]), zero_add,
          Finset.sum_eq_single m]
        · rw [Set.indicator_of_mem (by simp [h])]; rfl
        · intro k _ hkm; rw [Set.indicator_of_notMem]; simp [h, hkm.symm]
        · intro hm; exact absurd (Finset.mem_range.mpr hmn) hm
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hmn,
          Set.indicator_of_mem (by simp [h, not_lt.mp hmn]),
          Finset.sum_eq_zero (fun k hk ↦ by
            have hkm : m ≠ k := by have := Finset.mem_range.mp hk; omega
            rw [Set.indicator_of_notMem]; simp [h, hkm]), add_zero]
        rfl
  rw [heq]
  have h1 : Measurable fTail :=
    ((measurable_of_countable (fun z : S ↦ ENNReal.ofReal (u z))).comp
      (measurable_pi_apply n)).indicator
        ((measurableSet_Ici : MeasurableSet (Set.Ici (n : WithTop ℕ))).preimage hτ)
  refine h1.add (Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_)
  exact ((measurable_of_countable (fun z : S ↦ ENNReal.ofReal (r z))).comp
    (measurable_pi_apply k)).indicator
      ((measurableSet_singleton (k : WithTop ℕ)).preimage hτ)

section FiniteAbsorptionPayoff

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Harmonic Dirichlet characterization of `expectedAbsorptionPayoff`: on a finite state space
where `A` is accessible from every state, if `u : S → ℝ` (`0 ≤ u`) agrees with `r` (`0 ≤ r`) on `A`
and satisfies `u x = ∑ y, (κ x {y}).toReal * u y` outside `A`, then
`expectedAbsorptionPayoff κ A r = u`. -/
theorem expectedAbsorptionPayoff_eq_of_harmonic (κ : Kernel S S) [IsMarkovKernel κ]
    {A : Set S} (hreach : ∀ x : S, ∃ n : ℕ, 0 < (κ ^ n) x A)
    {r u : S → ℝ} (_hr : ∀ x ∈ A, 0 ≤ r x) (hu : ∀ x, 0 ≤ u x)
    (hbdry : ∀ x ∈ A, u x = r x)
    (hharm : ∀ x ∉ A, u x = ∑ y : S, (κ x {y}).toReal * u y) (x : S) :
    expectedAbsorptionPayoff κ A r x = u x := by
  have hinv : ∀ (n : ℕ) (z : S),
      ∫⁻ ω, truncPayoff A r u n ω ∂markovChainLaw (Measure.dirac z) κ = ENNReal.ofReal (u z) := by
    intro n
    induction n with
    | zero =>
      intro z
      have h0 : ∀ ω : ℕ → S, truncPayoff A r u 0 ω = ENNReal.ofReal (u (ω 0)) := fun ω ↦ by
        dsimp only [truncPayoff]
        cases hittingAfter (fun k ω ↦ ω k) A 0 ω with
        | top => rfl
        | coe k => exact ite_eq_right_iff.mpr fun hk ↦ absurd hk (Nat.not_lt_zero k)
      simp_rw [h0]
      have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) κ,
          ENNReal.ofReal (u (ω 0)) = ENNReal.ofReal (u z) := by
        filter_upwards [κ.ae_eval_zero_eq_self z] with ω hω
        rw [hω]
      rw [lintegral_congr_ae hae, MeasureTheory.lintegral_const, measure_univ, mul_one]
    | succ n ih =>
      intro z
      by_cases hzA : z ∈ A
      · have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) κ,
            truncPayoff A r u (n + 1) ω = ENNReal.ofReal (r z) := by
          filter_upwards [κ.ae_eval_zero_eq_self z] with ω hω0
          have h0 : hittingAfter (fun k ω ↦ ω k) A 0 ω = WithTop.some 0 :=
            le_bot_iff.mp (hittingAfter_le_of_mem le_rfl (hω0.symm ▸ hzA))
          dsimp only [truncPayoff]
          rw [h0]
          change (if 0 < n + 1 then ENNReal.ofReal (r (ω 0)) else ENNReal.ofReal (u (ω (n + 1)))) =
            ENNReal.ofReal (r z)
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Nat.succ_pos n) hn, hω0]
        rw [lintegral_congr_ae hae, MeasureTheory.lintegral_const, measure_univ, mul_one,
          hbdry z hzA]
      · have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) κ,
            truncPayoff A r u (n + 1) ω = truncPayoff A r u n ((shift S)^[1] ω) := by
          filter_upwards [κ.ae_eval_zero_eq_self z] with ω hω0
          have hωnot : ω 0 ∉ A := hω0.symm ▸ hzA
          have hτ : hittingAfter (fun k ω ↦ ω k) A 0 ω =
              1 + hittingAfter (fun k ω ↦ ω k) A 0 (shift S ω) := by
            have h01 : hittingAfter (fun k ω ↦ ω k) A 0 ω =
                hittingAfter (fun k ω ↦ ω k) A 1 ω := by
              apply WithTop.eq_of_forall_le_coe_iff; intro m
              rw [hittingAfter_le_iff (i := m), hittingAfter_le_iff (i := m)]
              refine ⟨fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ?_, fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦
                ⟨j, ⟨Nat.zero_le j, hjm⟩, hjA⟩⟩
              rcases eq_or_ne j 0 with rfl | hj0
              · exact absurd hjA hωnot
              · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩
            exact h01.trans (Kernel.hittingAfter_one_eq_one_add_shift A ω)
          rw [Function.iterate_one]
          dsimp only [truncPayoff]
          rw [hτ]
          cases ht : hittingAfter (fun k ω ↦ ω k) A 0 (shift S ω) with
          | top => simp [shift_apply]
          | coe m =>
            have hcast : (1 : WithTop ℕ) + WithTop.some m = WithTop.some (m + 1) := by
              rw [Nat.add_comm m 1]
              rfl
            rw [hcast]
            change (if m + 1 < n + 1 then ENNReal.ofReal (r (ω (m + 1)))
              else ENNReal.ofReal (u (ω (n + 1)))) =
              if m < n then ENNReal.ofReal (r (shift S ω m))
              else ENNReal.ofReal (u (shift S ω n))
            by_cases hmn : m < n
            · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Nat.succ_lt_succ hmn) hn,
                ite_eq_left_iff.mpr fun hn ↦ absurd hmn hn, shift_apply]
            · rw [ite_eq_right_iff.mpr fun hy ↦ absurd (Nat.lt_of_succ_lt_succ hy) hmn,
                ite_eq_right_iff.mpr fun hy ↦ absurd hy hmn, shift_apply]
        rw [lintegral_congr_ae hae,
          ← MeasureTheory.lintegral_map (measurable_truncPayoff A r u n)
            (measurable_shift_iterate 1),
          Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
          Measure.markovChainLaw_eq_comp,
          Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable
            (measurable_truncPayoff A r u n).aemeasurable]
        have hstep_eq : ∀ y : S,
            ∫⁻ ω, truncPayoff A r u n ω ∂(κ.markovChainKernel y) = ENNReal.ofReal (u y) :=
          fun y ↦ by rw [Kernel.markovChainKernel_apply, ih y]
        simp_rw [hstep_eq]
        rw [lintegral_fintype_singleton, hharm z hzA,
          ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hu y))]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have _ : Nonempty S := ⟨x⟩
  obtain ⟨zmax, hzmax⟩ := Finite.exists_max u
  set M : ℝ≥0∞ := ENNReal.ofReal (u zmax)
  have hM : M ≠ ⊤ := ENNReal.ofReal_ne_top
  have hhit := ProbabilityTheory.Kernel.ae_hittingAfter_ne_top_of_finite κ
    (MeasurableSet.of_discrete : MeasurableSet A) hreach (Measure.dirac x)
  have htend : Filter.Tendsto (fun n : ℕ ↦
      ∫⁻ ω, truncPayoff A r u n ω ∂markovChainLaw (Measure.dirac x) κ)
      Filter.atTop
      (nhds (∫⁻ ω, absorptionPayoffIntegrand A r ω ∂markovChainLaw (Measure.dirac x) κ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ measurable_truncPayoff A r u n)
      (fun n ↦ ae_of_all _ fun ω ↦ ?_)
      (by rw [MeasureTheory.lintegral_const, measure_univ, mul_one]; exact hM) ?_
    · dsimp only [truncPayoff]
      cases h : hittingAfter (fun k ω ↦ ω k) A 0 ω with
      | top => exact ENNReal.ofReal_le_ofReal (hzmax _)
      | coe m =>
        change (if m < n then ENNReal.ofReal (r (ω m)) else ENNReal.ofReal (u (ω n))) ≤ M
        split_ifs with hmn
        · have hmA : ω m ∈ A := by
            have hne : hittingAfter (fun k ω ↦ ω k) A 0 ω ≠ ⊤ := by simp [h]
            have hmem := hittingAfter_mem_set_of_ne_top hne
            have huntop : (hittingAfter (fun k ω ↦ ω k) A 0 ω).untopA = m := by
              rw [h]; rfl
            rwa [huntop] at hmem
          rw [← hbdry (ω m) hmA]
          exact ENNReal.ofReal_le_ofReal (hzmax _)
        · exact ENNReal.ofReal_le_ofReal (hzmax _)
    · filter_upwards [hhit] with ω hω
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
      refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun n hn ↦ ?_
      dsimp only [truncPayoff, absorptionPayoffIntegrand]
      rw [← hm]
      change (if m < n then ENNReal.ofReal (r (ω m)) else ENNReal.ofReal (u (ω n))) =
        ENNReal.ofReal (r (ω m))
      exact ite_eq_left_iff.mpr fun hnlt ↦ absurd (Nat.lt_of_succ_le hn) hnlt
  simp_rw [hinv] at htend
  have hlim : ∫⁻ ω, absorptionPayoffIntegrand A r ω ∂markovChainLaw (Measure.dirac x) κ =
      ENNReal.ofReal (u x) := tendsto_nhds_unique htend tendsto_const_nhds
  rw [expectedAbsorptionPayoff_def, hlim, ENNReal.toReal_ofReal (hu x)]

/-- Symmetry / lumpability reduction theorem for expected terminal absorption payoffs: if `κ` lumps
both non-absorbing transitions (`B_Q`) and immediate absorption reward (`c_Q`) onto `Q`, every
reduced non-absorbing state satisfies `CanExit B_Q`, and `u_Q ≥ 0` solves `(1 - B_Q) *ᵥ u_Q = c_Q`,
then `expectedAbsorptionPayoff κ (π ⁻¹' A_Q) (r_Q ∘ π) x` equals `r_Q (π x)` on `π ⁻¹' A_Q` and
`u_Q ⟨π x, hx⟩` outside `π ⁻¹' A_Q`. -/
theorem expectedAbsorptionPayoff_eq_of_lumped {Q : Type*} [Fintype Q] [DecidableEq Q]
    (κ : Kernel S S) [IsMarkovKernel κ] (π : S → Q) (A_Q : Set Q)
    [DecidablePred (· ∈ A_Q)]
    (B_Q : Matrix {q : Q // q ∉ A_Q} {q : Q // q ∉ A_Q} ℝ)
    (c_Q : {q : Q // q ∉ A_Q} → ℝ) (r_Q : Q → ℝ)
    (hr_Q : ∀ q ∈ A_Q, 0 ≤ r_Q q)
    (hlump : ∀ (x : S) (hx : π x ∉ A_Q) (q' : {q : Q // q ∉ A_Q}),
      ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y = q'.1), (κ x {y}).toReal = B_Q ⟨π x, hx⟩ q')
    (hrew : ∀ (x : S) (hx : π x ∉ A_Q),
      ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y ∈ A_Q), (κ x {y}).toReal * r_Q (π y) =
        c_Q ⟨π x, hx⟩)
    (hexit : ∀ q : {q : Q // q ∉ A_Q}, CanExit B_Q q)
    {u_Q : {q : Q // q ∉ A_Q} → ℝ} (hu_Q : ∀ q, 0 ≤ u_Q q)
    (heq : (1 - B_Q).mulVec u_Q = c_Q) (x : S) :
    expectedAbsorptionPayoff κ (π ⁻¹' A_Q) (r_Q ∘ π) x =
      if hx : π x ∈ A_Q then r_Q (π x) else u_Q ⟨π x, hx⟩ := by
  classical
  let u : S → ℝ := fun z ↦ if hz : π z ∈ A_Q then r_Q (π z) else u_Q ⟨π z, hz⟩
  have hreach := reachability_of_lumped_canExit κ π A_Q B_Q hlump hexit
  have hu_nonneg : ∀ z, 0 ≤ u z := fun z ↦ by
    by_cases hz : π z ∈ A_Q
    · simp [u, hz, hr_Q _ hz]
    · simp [u, hz, hu_Q]
  have hbdry : ∀ z ∈ π ⁻¹' A_Q, u z = (r_Q ∘ π) z := fun z hz ↦ by
    have hz' : π z ∈ A_Q := hz
    simp [u, hz']
  have hharm : ∀ z ∉ π ⁻¹' A_Q, u z = ∑ y : S, (κ z {y}).toReal * u y := fun z hz ↦ by
    have hz' : π z ∉ A_Q := hz
    have hrow := congr_fun heq ⟨π z, hz'⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, sub_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at hrow
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : S ↦ π y ∈ A_Q)
      (fun y ↦ (κ z {y}).toReal * u y)).symm
    have hA_part : ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y ∈ A_Q), (κ z {y}).toReal * u y =
        c_Q ⟨π z, hz'⟩ := by
      rw [← hrew z hz']
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyA : π y ∈ A_Q := (Finset.mem_filter.mp hy).2
      simp [u, hyA]
    have hnotA_part : ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y ∉ A_Q), (κ z {y}).toReal * u y =
        ∑ q' : {q : Q // q ∉ A_Q}, B_Q ⟨π z, hz'⟩ q' * u_Q q' := by
      rw [sum_filter_not_mem_biUnion π A_Q]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      calc ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y = q'.1), (κ z {y}).toReal * u y
          = ∑ y ∈ Finset.univ.filter (fun y : S ↦ π y = q'.1), (κ z {y}).toReal * u_Q q' := by
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hyq : π y = q'.1 := (Finset.mem_filter.mp hy).2
            have hynot : π y ∉ A_Q := hyq ▸ q'.2
            simp [u, hynot, show (⟨π y, hynot⟩ : {q : Q // q ∉ A_Q}) = q' from Subtype.ext hyq]
        _ = B_Q ⟨π z, hz'⟩ q' * u_Q q' := by rw [← Finset.sum_mul, hlump z hz' q']
    have huz : u z = u_Q ⟨π z, hz'⟩ := by simp [u, hz']
    linarith
  exact expectedAbsorptionPayoff_eq_of_harmonic κ hreach (fun z hz ↦ hr_Q _ hz) hu_nonneg hbdry
    hharm x

end FiniteAbsorptionPayoff

end ClosedTrapAndAbsorptionPayoff

end AbsorbingChains

end Papers.arxiv_2111_05958
