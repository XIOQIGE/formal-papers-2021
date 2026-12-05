module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Vershik, N. Tsilevich, "Ergodicity and
   totality of partitions associated with the RSK correspondence", arXiv:2101.06080,
   https://arxiv.org/abs/2101.06080. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06080.DeFinetti
public import Papers.arxiv_2101_06080.TailPartitions
public import Papers.arxiv_2101_06080.Youngization

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Exchangeability.PathSpace.HewittSavage

/-!
# Main Theorems: Totality, Ergodicity, and Measure-Space Isomorphism

Main theorems of A. M. Vershik and N. V. Tsilevich,
*Ergodicity and totality of partitions associated with the RSK correspondence*
(`arXiv:2101.06080`):

1. **Theorem 2 (`theorem_main`)**: For any finite alphabet `Fin k` and monotone strictly
   positive Bernoulli probability vector `p`, the increasing sequence of Young cylinder partitions
   `{\bar{ξ}_n}` is total (`youngCyl_isTotal`, `ae_prod_youngCyl_separates`) and the decreasing
   Young tail filtration `{\bar{η}_n}` is ergodic (`youngTail_isErgodic`,
   `youngTail_invariant_measurable_ae_const`).
2. **Corollary 1 (`cor_iso`, `cor_iso_ae_inverse`)**: The youngization map
   `π : (ℕ → Fin k, m_p^∞) → (YoungDiagram.InfiniteYoungTableau, μ_p)` is a mod-0 isomorphism of
   measure spaces, restricting to a measure-preserving measurable equivalence `X₀ ≃ᵐ T₀` between
   conull measurable subsets and admitting a global measurable a.e. inverse `ψ`.
3. **Intended-domain non-vacuity (`joint_nonvacuity_three_letter`)**: Concrete verification on
   `k = 3`, `p = (1/2, 1/4, 1/4)`.

## Main declarations

* `Papers.«arxiv-2101.06080».youngization_injOn_flushingSet`
* `Papers.«arxiv-2101.06080».youngCyl_isTotal`
* `Papers.«arxiv-2101.06080».ae_prod_youngCyl_separates`
* `Papers.«arxiv-2101.06080».youngTail_isErgodic`
* `Papers.«arxiv-2101.06080».youngTail_invariant_measurable_ae_const`
* `Papers.«arxiv-2101.06080».theorem_main`
* `Papers.«arxiv-2101.06080».cor_iso`
* `Papers.«arxiv-2101.06080».cor_iso_ae_inverse`
* `Papers.«arxiv-2101.06080».joint_nonvacuity_three_letter`

## Source correspondence

* Section 3, Theorem 2 (`\label{th:main}`, lines 136–142) and Section 4.2 (lines 275–280, 313):
  `youngCyl_isTotal`, `youngTail_isErgodic`, `theorem_main`.
* Section 3 (line 132 characterizations): `ae_prod_youngCyl_separates`,
  `youngTail_invariant_measurable_ae_const`.
* Section 3, Corollary 1 (`\label{cor:iso}`, lines 146–148): `cor_iso`, `cor_iso_ae_inverse`.

## Formalization notes

None for the statements proved in this module.
-/

public section

namespace Papers.arxiv_2101_06080

open MeasureTheory

/-! ### Part 1 of Theorem 2: Totality of the Young cylinder partitions -/

/-- The youngization map is injective on `flushingSet k`. -/
theorem youngization_injOn_flushingSet (k : ℕ) :
    Set.InjOn (youngization (α := Fin k)) (flushingSet k) := by
  intro x hx y hy hxy
  have htail : youngTailRel 0 x y := by
    rw [youngTailRel_iff]
    intro N _
    have := congrArg (fun T : YoungDiagram.InfiniteYoungTableau ↦ T N) hxy
    simpa [youngization_apply] using this
  have hwt := ((lemma_tails_on_flushingSet hx hy 0).mp htail).2
  simpa [wordTail_zero] using hwt

/-- **Theorem 2 (first assertion)**: The increasing sequence of Young cylinder partitions
`{\bar{ξ}_n}` is total on `(ℕ → Fin k, bernoulliMeasure p)`. -/
theorem youngCyl_isTotal {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) :
    IsTotalPartitionSeq (bernoulliMeasure p) (youngCylRel (α := Fin k)) := by
  rw [isTotalPartitionSeq_iff]
  refine ⟨flushingSet k, measurableSet_flushingSet k, bernoulliMeasure_flushingSet_compl hp,
    fun x hx y hy hcyl ↦ ?_⟩
  apply youngization_injOn_flushingSet k hx hy
  apply DFunLike.ext
  intro n
  rw [youngization_apply, youngization_apply]
  exact (youngCylRel_iff n x y).mp (hcyl n) n le_rfl

/-- Product-measure characterization of totality (Section 3, line 132): for
`(m_p^∞ ⊗ m_p^∞)`-almost every pair `(x, y)` of distinct sequences, there exists `n` such that
`x` and `y` lie in different elements of `\bar{ξ}_n`. -/
theorem ae_prod_youngCyl_separates {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) :
    ∀ᵐ xy ∂((bernoulliMeasure p).prod (bernoulliMeasure p)),
      xy.1 ≠ xy.2 → ∃ n, ¬ youngCylRel n xy.1 xy.2 := by
  have := isProbabilityMeasure_bernoulliMeasure hp
  have h1 : ∀ᵐ xy ∂((bernoulliMeasure p).prod (bernoulliMeasure p)),
      xy.1 ∈ flushingSet k := by
    rw [ae_iff]
    have hset : {xy : (ℕ → Fin k) × (ℕ → Fin k) | ¬ xy.1 ∈ flushingSet k} =
        (flushingSet k)ᶜ ×ˢ Set.univ := by
      ext ⟨x, y⟩; simp
    rw [hset, Measure.prod_prod, bernoulliMeasure_flushingSet_compl hp, zero_mul]
  have h2 : ∀ᵐ xy ∂((bernoulliMeasure p).prod (bernoulliMeasure p)),
      xy.2 ∈ flushingSet k := by
    rw [ae_iff]
    have hset : {xy : (ℕ → Fin k) × (ℕ → Fin k) | ¬ xy.2 ∈ flushingSet k} =
        Set.univ ×ˢ (flushingSet k)ᶜ := by
      ext ⟨x, y⟩; simp
    rw [hset, Measure.prod_prod, bernoulliMeasure_flushingSet_compl hp, mul_zero]
  filter_upwards [h1, h2] with xy hx hy hne
  by_contra hall
  push Not at hall
  have hEq : xy.1 = xy.2 := by
    apply youngization_injOn_flushingSet k hx hy
    apply DFunLike.ext
    intro n
    rw [youngization_apply, youngization_apply]
    exact (youngCylRel_iff n xy.1 xy.2).mp (hall n) n le_rfl
  exact hne hEq

/-! ### Part 2 of Theorem 2: Ergodicity of the Young tail filtration -/

private lemma exists_finPermAction_eq_permReindex {k : ℕ} (π : Equiv.Perm ℕ)
    (hπ : (MulAction.fixedBy ℕ π)ᶜ.Finite) :
    ∃ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      ∀ x : ℕ → Fin k, TauCeti.Probability.permReindex (α := Fin k) π x = finPermAction σ x := by
  obtain ⟨n, hn⟩ := hπ.bddAbove
  have hfix : ∀ i ≥ n + 1, π i = i := by
    intro i hi
    by_contra hne
    have hmem : i ∈ (MulAction.fixedBy ℕ π)ᶜ := hne
    have hle := hn hmem
    omega
  have hlt : ∀ i < n + 1, π i < n + 1 := by
    intro i hi
    by_contra hge
    have h1 := hfix (π i) (not_lt.mp hge)
    have h2 := π.injective h1
    omega
  have hlt_symm : ∀ i < n + 1, π.symm i < n + 1 := by
    intro i hi
    by_contra hge
    have h1 := hfix (π.symm i) (not_lt.mp hge)
    rw [π.apply_symm_apply] at h1
    omega
  let σ : Equiv.Perm (Fin (n + 1)) :=
    { toFun := fun i ↦ ⟨π i.val, hlt i.val i.isLt⟩
      invFun := fun i ↦ ⟨π.symm i.val, hlt_symm i.val i.isLt⟩
      left_inv := fun i ↦ Fin.ext (π.symm_apply_apply i.val)
      right_inv := fun i ↦ Fin.ext (π.apply_symm_apply i.val) }
  refine ⟨n + 1, σ, fun x ↦ ?_⟩
  funext i
  change x (π i) = finPermAction σ x i
  rw [finPermAction_apply]
  split_ifs with hi
  · rfl
  · rw [hfix i (not_lt.mp hi)]

private lemma deFinettiRel_finPermAction {k : ℕ} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : ℕ → Fin k) : deFinettiRel n x (finPermAction σ x) := by
  rw [deFinettiRel_iff]
  refine ⟨?_, ?_⟩
  · rw [wordTail_eq_iff]
    intro i hi
    rw [finPermAction_apply, dite_eq_right (not_lt.mpr hi)]
  · rw [List.perm_iff_count]
    intro a
    rw [initSeg_def, initSeg_def, List.count_ofFn, List.count_ofFn]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ x i.val = a).card =
        (Finset.univ.filter fun i : Fin n ↦ finPermAction σ x i.val = a).card := by
      refine Finset.card_bij (fun i _ ↦ σ.symm i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [finPermAction_apply, dite_eq_left (σ.symm i).isLt]
        simpa using hi
      · intro i₁ _ i₂ _ h
        exact σ.symm.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [finPermAction_apply, dite_eq_left j.isLt] at hj
        exact hj
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hcard

private def liftFinPerm {n N : ℕ} (hn : n ≤ N) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin N) where
  toFun i :=
    if h : i.val < n then ⟨(σ ⟨i.val, h⟩).val, lt_of_lt_of_le (σ ⟨i.val, h⟩).isLt hn⟩
    else i
  invFun i :=
    if h : i.val < n then ⟨(σ.symm ⟨i.val, h⟩).val, lt_of_lt_of_le (σ.symm ⟨i.val, h⟩).isLt hn⟩
    else i
  left_inv i := by
    dsimp only
    split_ifs with h1 h2
    · exact Fin.ext (by simp)
    · exact absurd (σ ⟨i.val, h1⟩).isLt h2
    · rfl
  right_inv i := by
    dsimp only
    split_ifs with h1 h2
    · exact Fin.ext (by simp)
    · exact absurd (σ.symm ⟨i.val, h1⟩).isLt h2
    · rfl

private lemma finPermAction_liftFinPerm {k : ℕ} {n N : ℕ} (hn : n ≤ N) (σ : Equiv.Perm (Fin n))
    (x : ℕ → Fin k) : finPermAction (liftFinPerm hn σ) x = finPermAction σ x := by
  funext i
  rw [finPermAction_apply, finPermAction_apply]
  by_cases hi : i < n
  · have hiN : i < N := lt_of_lt_of_le hi hn
    rw [dite_eq_left hiN, dite_eq_left hi]
    simp [liftFinPerm, hi]
  · rw [dite_eq_right hi]
    split_ifs with hiN
    · simp [liftFinPerm, hi]
    · rfl

private lemma finPermAction_comp_exists {k : ℕ} {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin m)) :
    ∃ (N : ℕ) (ρ : Equiv.Perm (Fin N)),
      ∀ x : ℕ → Fin k, finPermAction σ (finPermAction τ x) = finPermAction ρ x := by
  let N := max n m
  let σ' := liftFinPerm (le_max_left n m) σ
  let τ' := liftFinPerm (le_max_right n m) τ
  refine ⟨N, σ'.trans τ', fun x ↦ ?_⟩
  rw [← finPermAction_liftFinPerm (le_max_left n m) σ,
    ← finPermAction_liftFinPerm (le_max_right n m) τ]
  funext i
  rw [finPermAction_apply, finPermAction_apply]
  split_ifs with hi
  · rw [finPermAction_apply, dite_eq_left (σ' ⟨i, hi⟩).isLt, finPermAction_apply, dite_eq_left hi]
    rfl
  · rw [finPermAction_apply, dite_eq_right hi]

/-- **Theorem 2 (second assertion)**: The decreasing Young tail filtration `{\bar{η}_n}`
is ergodic on `(ℕ → Fin k, bernoulliMeasure p)`. -/
theorem youngTail_isErgodic {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) :
    IsErgodicFiltration (bernoulliMeasure p) (youngTailRel (α := Fin k)) := by
  have hprob_single := isProbabilityMeasure_bernoulliSingleMeasure hp
  have hprob := isProbabilityMeasure_bernoulliMeasure hp
  rw [isErgodicFiltration_iff]
  intro A hA hA_inv
  let Ω₁ : Set (ℕ → Fin k) := permClosedFlushingSet k
  have hΩ₁_meas : MeasurableSet Ω₁ := measurableSet_permClosedFlushingSet k
  have hΩ₁_null : bernoulliMeasure p Ω₁ᶜ = 0 := bernoulliMeasure_permClosedFlushingSet_compl hp
  let A' : Set (ℕ → Fin k) :=
    ⋃ (n : ℕ) (σ : Equiv.Perm (Fin n)), finPermAction σ ⁻¹' (A ∩ Ω₁)
  have hA'_meas : MeasurableSet A' := by
    refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun σ ↦ ?_
    have hfin_meas : Measurable (finPermAction (α := Fin k) σ) := by
      refine Measurable.of_eval fun i ↦ ?_
      change Measurable fun x : ℕ → Fin k ↦ finPermAction σ x i
      have hfun : (fun x : ℕ → Fin k ↦ finPermAction σ x i) =
          if hi : i < n then fun x ↦ x (σ ⟨i, hi⟩).val else fun x ↦ x i := by
        funext x
        rw [finPermAction_apply]
        split_ifs <;> rfl
      rw [hfun]
      split_ifs
      · exact measurable_pi_apply _
      · exact measurable_pi_apply _
    exact hfin_meas (hA.inter hΩ₁_meas)
  have hA'_exch : MeasurableSet[TauCeti.Probability.exchangeableSigma (Fin k)] A' := by
    apply TauCeti.Probability.measurableSet_exchangeableSigma_of_forall_permReindex hA'_meas
    intro π hπ
    obtain ⟨m, τ, hτ⟩ := exists_finPermAction_eq_permReindex (k := k) π hπ
    obtain ⟨m', τ', hτ'⟩ := exists_finPermAction_eq_permReindex (k := k) π.symm (by
      have hfix_eq : MulAction.fixedBy ℕ π.symm = MulAction.fixedBy ℕ π := by
        ext i
        simp only [MulAction.mem_fixedBy]
        exact ⟨fun h ↦ by simpa using congrArg π h.symm,
          fun h ↦ by simpa using congrArg π.symm h.symm⟩
      rwa [hfix_eq])
    ext x
    simp only [Set.mem_preimage, hτ]
    constructor
    · intro hx
      simp only [A', Set.mem_iUnion, Set.mem_preimage] at hx ⊢
      rcases hx with ⟨n, σ, hmem⟩
      obtain ⟨N, ρ, hρ⟩ := finPermAction_comp_exists (k := k) σ τ
      exact ⟨N, ρ, by rwa [← hρ]⟩
    · intro hx
      simp only [A', Set.mem_iUnion, Set.mem_preimage] at hx ⊢
      rcases hx with ⟨n, σ, hmem⟩
      have hback : finPermAction τ' (finPermAction τ x) = x := by
        rw [← hτ, ← hτ']
        funext i
        change x (π (π.symm i)) = x i
        rw [π.apply_symm_apply]
      obtain ⟨N, ρ, hρ⟩ := finPermAction_comp_exists (k := k) σ τ'
      refine ⟨N, ρ, ?_⟩
      rw [← hρ, hback]
      exact hmem
  have hA'_eq_on : ∀ x ∈ Ω₁, x ∈ A' ↔ x ∈ A := by
    intro x hx
    constructor
    · intro hx'
      simp only [A', Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff] at hx'
      rcases hx' with ⟨n, σ, hAσ, _⟩
      have hdef : deFinettiRel n x (finPermAction σ x) := deFinettiRel_finPermAction σ x
      obtain ⟨N, _, htail⟩ := lemma_definetti_on_permClosedFlushingSet hx hdef
      exact (hA_inv N x (finPermAction σ x) htail).mpr hAσ
    · intro hxA
      simp only [A', Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff]
      refine ⟨0, 1, ?_, ?_⟩
      · have hid : finPermAction (1 : Equiv.Perm (Fin 0)) x = x := by
          funext i; rw [finPermAction_apply]; simp
        rwa [hid]
      · have hid : finPermAction (1 : Equiv.Perm (Fin 0)) x = x := by
          funext i; rw [finPermAction_apply]; simp
        rwa [hid]
  have hmeas_eq : bernoulliMeasure p A = bernoulliMeasure p A' := by
    have hae_Ω₁ : ∀ᵐ x ∂bernoulliMeasure p, x ∈ Ω₁ := by
      rw [ae_iff]
      simpa [Set.compl_def] using hΩ₁_null
    have hdiff : A =ᵐ[bernoulliMeasure p] A' := by
      filter_upwards [hae_Ω₁] with x hx
      exact (hA'_eq_on x hx).symm
    exact measure_congr hdiff
  let P : ProbabilityMeasure (Fin k) := ⟨bernoulliSingleMeasure p, hprob_single⟩
  have h01 : bernoulliMeasure p A' = 0 ∨ bernoulliMeasure p A' = 1 := by
    have := TauCeti.Probability.exchangeableSigma_trivial_of_infinitePi P hA'_exch
    simpa [bernoulliMeasure_def, P] using this
  rcases h01 with h0 | h1
  · left; rw [hmeas_eq, h0]
  · right
    rw [measure_compl hA (measure_ne_top _ _), measure_univ, hmeas_eq, h1, tsub_self]

/-- Measurable-function characterization of ergodicity (Section 3, line 132): every measurable
real-valued function constant on all elements of `\bar{η}_n` (for every `n`) is almost everywhere
constant under `bernoulliMeasure p`. -/
theorem youngTail_invariant_measurable_ae_const {k : ℕ} {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) {f : (ℕ → Fin k) → ℝ} (hf : Measurable f)
    (hinv : ∀ n x y, youngTailRel n x y → f x = f y) :
    ∃ c : ℝ, f =ᵐ[bernoulliMeasure p] fun _ ↦ c := by
  have := isProbabilityMeasure_bernoulliMeasure hp
  have h01 : ∀ r : ℝ, bernoulliMeasure p {x | f x ≤ r} = 0 ∨
      bernoulliMeasure p {x | f x ≤ r}ᶜ = 0 := by
    intro r
    refine (isErgodicFiltration_iff _ _).mp (youngTail_isErgodic hp) _ (hf measurableSet_Iic) ?_
    intro n x y hxy
    simp only [Set.mem_ofPred_eq, hinv n x y hxy]
  let S : Set ℝ := {r : ℝ | bernoulliMeasure p {x | f x ≤ r}ᶜ = 0}
  have hS_nonempty : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ m : ℕ, bernoulliMeasure p {x | f x ≤ (m : ℝ)} = 0 := by
      intro m
      rcases h01 (m : ℝ) with h0 | h1
      · exact h0
      · exact False.elim (by
          have : (m : ℝ) ∈ S := h1
          rw [hemp] at this
          exact this)
    have huniv : (Set.univ : Set (ℕ → Fin k)) = ⋃ m : ℕ, {x | f x ≤ (m : ℝ)} := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact exists_nat_ge (f x)
    have hzero : bernoulliMeasure p Set.univ = 0 := by
      rw [huniv]
      exact measure_iUnion_null hall
    rw [measure_univ] at hzero
    exact one_ne_zero hzero
  have hS_bdd : BddBelow S := by
    by_contra hnbdd
    rw [bddBelow_def] at hnbdd
    push Not at hnbdd
    have hall : ∀ m : ℕ, bernoulliMeasure p {x | f x ≤ -(m : ℝ)}ᶜ = 0 := by
      intro m
      obtain ⟨r, hrS, hrm⟩ := hnbdd (-(m : ℝ))
      refine measure_mono_null (fun x hx ↦ ?_) hrS
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
      linarith
    have huniv : (Set.univ : Set (ℕ → Fin k)) = ⋃ m : ℕ, {x | f x ≤ -(m : ℝ)}ᶜ := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
        true_iff]
      obtain ⟨m, hm⟩ := exists_nat_gt (-f x)
      exact ⟨m, by linarith⟩
    have hzero : bernoulliMeasure p Set.univ = 0 := by
      rw [huniv]
      exact measure_iUnion_null hall
    rw [measure_univ] at hzero
    exact one_ne_zero hzero
  refine ⟨sInf S, ?_⟩
  have hle : ∀ᵐ x ∂bernoulliMeasure p, f x ≤ sInf S := by
    have hseq : ∀ n : ℕ, bernoulliMeasure p {x | f x ≤ sInf S + 1 / ((n : ℝ) + 1)}ᶜ = 0 := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨r, hrS, hrlt⟩ := Real.lt_sInf_add_pos hS_nonempty hpos
      refine measure_mono_null (fun x hx ↦ ?_) hrS
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
      linarith
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hseq)
    simp only [Set.mem_ofPred_eq, not_le] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    exact ⟨n, by linarith⟩
  have hge : ∀ᵐ x ∂bernoulliMeasure p, sInf S ≤ f x := by
    have hseq : ∀ n : ℕ, bernoulliMeasure p {x | f x ≤ sInf S - 1 / ((n : ℝ) + 1)} = 0 := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rcases h01 (sInf S - 1 / ((n : ℝ) + 1)) with h0 | h1
      · exact h0
      · have hle_inf := csInf_le hS_bdd h1
        linarith
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hseq)
    simp only [Set.mem_ofPred_eq, not_le] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨n, by linarith⟩
  filter_upwards [hle, hge] with x h1 h2
  exact le_antisymm h1 h2

/-- **Theorem 2** (Section 3, lines 136–142): On the Bernoulli space `(ℕ → Fin k, m_p^∞)`,
the sequence of Young cylinder partitions `{\bar{ξ}_n}` is total and the Young tail filtration
`{\bar{η}_n}` is ergodic. -/
theorem theorem_main {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) :
    IsTotalPartitionSeq (bernoulliMeasure p) (youngCylRel (α := Fin k)) ∧
      IsErgodicFiltration (bernoulliMeasure p) (youngTailRel (α := Fin k)) :=
  ⟨youngCyl_isTotal hp, youngTail_isErgodic hp⟩

/-! ### Corollary 1: Measure-space isomorphism mod 0 -/

/-- **Corollary 1** (Section 3, lines 146–148): For any central measure `μ` on
`YoungDiagram.InfiniteYoungTableau` with Thoma parameters `(p, 0, 0)` (in particular
`μ = thomaCentralMeasure p`), the youngization map `π` is an isomorphism of measure spaces mod 0:
there exist conull measurable sets `X₀ ⊆ (ℕ → Fin k)` and `T₀ ⊆ InfiniteYoungTableau` and a
measure-preserving measurable equivalence `e : X₀ ≃ᵐ T₀` restricting `youngization`. -/
theorem cor_iso {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {μ : Measure YoungDiagram.InfiniteYoungTableau} (hμ : IsThomaCentralMeasure p μ) :
    ∃ (X₀ : Set (ℕ → Fin k)) (T₀ : Set YoungDiagram.InfiniteYoungTableau) (e : X₀ ≃ᵐ T₀),
      MeasurableSet X₀ ∧ bernoulliMeasure p X₀ᶜ = 0 ∧
      MeasurableSet T₀ ∧ μ T₀ᶜ = 0 ∧
      (∀ x : X₀, (e x : YoungDiagram.InfiniteYoungTableau) = youngization x.1) ∧
      MeasurePreserving e ((bernoulliMeasure p).comap Subtype.val) (μ.comap Subtype.val) ∧
      MeasurePreserving e.symm (μ.comap Subtype.val) ((bernoulliMeasure p).comap Subtype.val) := by
  have hμ_eq : μ = thomaCentralMeasure p := eq_thomaCentralMeasure_of_isThomaCentralMeasure hp hμ
  subst hμ_eq
  let X₀ : Set (ℕ → Fin k) := flushingSet k
  have hX₀_meas : MeasurableSet X₀ := measurableSet_flushingSet k
  have hX₀_null : bernoulliMeasure p X₀ᶜ = 0 := bernoulliMeasure_flushingSet_compl hp
  have hInj : Set.InjOn (youngization (α := Fin k)) X₀ := youngization_injOn_flushingSet k
  let T₀ : Set YoungDiagram.InfiniteYoungTableau := youngization '' X₀
  have hT₀_meas : MeasurableSet T₀ :=
    MeasurableSet.image_of_measurable_injOn hX₀_meas measurable_youngization hInj
  have hT₀_null : thomaCentralMeasure p T₀ᶜ = 0 := by
    rw [thomaCentralMeasure_def, Measure.map_apply measurable_youngization hT₀_meas.compl]
    refine measure_mono_null (fun x hx ↦ ?_) hX₀_null
    intro hxX₀
    exact hx ⟨x, hxX₀, rfl⟩
  have hX₀_sb : StandardBorelSpace X₀ := MeasurableSet.standardBorel hX₀_meas
  let f : X₀ → YoungDiagram.InfiniteYoungTableau := X₀.domRestrict youngization
  have hf_meas : Measurable f := measurable_youngization.comp measurable_subtype_coe
  have hf_inj : Function.Injective f := Set.injOn_iff_injective.mp hInj
  have hf_emb : MeasurableEmbedding f := Measurable.measurableEmbedding hf_meas hf_inj
  have hrange : Set.range f = T₀ := Set.range_domRestrict youngization X₀
  let eRng : Set.range f ≃ᵐ T₀ :=
    { toFun := fun t ↦ ⟨t.1, hrange ▸ t.2⟩
      invFun := fun t ↦ ⟨t.1, hrange.symm ▸ t.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_subtype_coe.subtype_mk
      measurable_invFun := measurable_subtype_coe.subtype_mk }
  let e : X₀ ≃ᵐ T₀ := hf_emb.equivRange.trans eRng
  have he_apply : ∀ x : X₀, (e x : YoungDiagram.InfiniteYoungTableau) = youngization x.1 := by
    intro x
    simp [e, eRng, f]
  have hmp_e : MeasurePreserving e
      ((bernoulliMeasure p).comap Subtype.val) ((thomaCentralMeasure p).comap Subtype.val) := by
    refine ⟨e.measurable, ?_⟩
    ext s hs
    have hX₀_sub : ∀ u : Set X₀, MeasurableSet u → MeasurableSet (Subtype.val '' u) :=
      fun u hu ↦ (MeasurableEmbedding.subtype_coe hX₀_meas).measurableSet_image.mpr hu
    have hT₀_sub : ∀ u : Set T₀, MeasurableSet u → MeasurableSet (Subtype.val '' u) :=
      fun u hu ↦ (MeasurableEmbedding.subtype_coe hT₀_meas).measurableSet_image.mpr hu
    rw [Measure.map_apply e.measurable hs,
      Measure.comap_apply Subtype.val Subtype.val_injective hX₀_sub _ (e.measurable hs),
      Measure.comap_apply Subtype.val Subtype.val_injective hT₀_sub _ hs,
      thomaCentralMeasure_def,
      Measure.map_apply measurable_youngization (hT₀_sub s hs)]
    have hpre : youngization ⁻¹' (Subtype.val '' s) ∩ X₀ = Subtype.val '' (e ⁻¹' s) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨⟨hT, hs_mem⟩, hxX₀⟩
        refine ⟨hxX₀, ?_⟩
        have hEq : e ⟨x, hxX₀⟩ = ⟨youngization x, hT⟩ := Subtype.ext (he_apply ⟨x, hxX₀⟩)
        simpa [hEq] using hs_mem
      · rintro ⟨hxX₀, hs_mem⟩
        have hTmem : youngization x ∈ T₀ := ⟨x, hxX₀, rfl⟩
        refine ⟨⟨hTmem, ?_⟩, hxX₀⟩
        have hEq : (⟨youngization x, hTmem⟩ : T₀) = e ⟨x, hxX₀⟩ :=
          Subtype.ext (he_apply ⟨x, hxX₀⟩).symm
        simpa [hEq] using hs_mem
    have hcompl_null : bernoulliMeasure p (youngization ⁻¹' (Subtype.val '' s) \ X₀) = 0 :=
      measure_mono_null (fun x hx ↦ hx.2) hX₀_null
    have hunion : youngization ⁻¹' (Subtype.val '' s) =
        (youngization ⁻¹' (Subtype.val '' s) ∩ X₀) ∪
          (youngization ⁻¹' (Subtype.val '' s) \ X₀) :=
      (Set.inter_union_sdiff _ _).symm
    rw [← hpre]
    have hle1 : bernoulliMeasure p (youngization ⁻¹' (Subtype.val '' s) ∩ X₀) ≤
        bernoulliMeasure p (youngization ⁻¹' (Subtype.val '' s)) :=
      measure_mono Set.inter_subset_left
    have hle2 : bernoulliMeasure p (youngization ⁻¹' (Subtype.val '' s)) ≤
        bernoulliMeasure p (youngization ⁻¹' (Subtype.val '' s) ∩ X₀) := by
      calc bernoulliMeasure p (youngization ⁻¹' (Subtype.val '' s))
          ≤ bernoulliMeasure p (youngization ⁻¹' (Subtype.val '' s) ∩ X₀) +
              bernoulliMeasure p (youngization ⁻¹' (Subtype.val '' s) \ X₀) := by
            conv_lhs => rw [hunion]
            exact measure_union_le _ _
        _ = bernoulliMeasure p (youngization ⁻¹' (Subtype.val '' s) ∩ X₀) := by
            rw [hcompl_null, add_zero]
    exact le_antisymm hle1 hle2
  exact ⟨X₀, T₀, e, hX₀_meas, hX₀_null, hT₀_meas, hT₀_null, he_apply, hmp_e, hmp_e.symm⟩

/-- Global measurable inverse formulation of Corollary 1: there exists a measurable,
measure-preserving map `ψ : InfiniteYoungTableau → (ℕ → Fin k)` that is an almost-everywhere
two-sided inverse to `youngization`. -/
theorem cor_iso_ae_inverse {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p)
    {μ : Measure YoungDiagram.InfiniteYoungTableau} (hμ : IsThomaCentralMeasure p μ) :
    ∃ ψ : YoungDiagram.InfiniteYoungTableau → (ℕ → Fin k),
      Measurable ψ ∧
      MeasurePreserving ψ μ (bernoulliMeasure p) ∧
      (∀ᵐ x ∂bernoulliMeasure p, ψ (youngization x) = x) ∧
      (∀ᵐ T ∂μ, youngization (ψ T) = T) := by
  classical
  have hk : 0 < k := hp.pos_k
  let x₀ : ℕ → Fin k := fun _ ↦ ⟨0, hk⟩
  obtain ⟨X₀, T₀, e, hX₀_m, hX₀_0, hT₀_m, hT₀_0, he_app, _, _⟩ := cor_iso hp hμ
  let ψ : YoungDiagram.InfiniteYoungTableau → (ℕ → Fin k) := fun T ↦
    if hT : T ∈ T₀ then (e.symm ⟨T, hT⟩).1 else x₀
  have hψ_meas : Measurable ψ := by
    intro s hs
    have hpre : ψ ⁻¹' s =
        (Subtype.val '' ((fun t : T₀ ↦ (e.symm t).1) ⁻¹' s)) ∪
          (if x₀ ∈ s then T₀ᶜ else ∅) := by
      ext T
      by_cases hT : T ∈ T₀
      · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists,
          exists_and_right, exists_eq_right, ψ, dite_eq_left hT]
        split_ifs
        · simp [hT]
        · simp [hT]
      · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists,
          exists_and_right, exists_eq_right, ψ, dite_eq_right hT]
        split_ifs with hx₀
        · simp [hT, hx₀]
        · simp [hT, hx₀]
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · exact (MeasurableEmbedding.subtype_coe hT₀_m).measurableSet_image.mpr
        ((measurable_subtype_coe.comp e.symm.measurable) hs)
    · split_ifs
      · exact hT₀_m.compl
      · exact MeasurableSet.empty
  have hleft : ∀ᵐ x ∂bernoulliMeasure p, ψ (youngization x) = x := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hX₀_0
    intro hxX₀
    apply hx
    have hmemT₀ : youngization x ∈ T₀ := by
      have := (e ⟨x, hxX₀⟩).2
      rwa [he_app] at this
    dsimp only [ψ]
    rw [dite_eq_left hmemT₀]
    have hEq : (⟨youngization x, hmemT₀⟩ : T₀) = e ⟨x, hxX₀⟩ :=
      Subtype.ext (he_app ⟨x, hxX₀⟩).symm
    rw [hEq, e.symm_apply_apply]
  have hright : ∀ᵐ T ∂μ, youngization (ψ T) = T := by
    rw [ae_iff]
    refine measure_mono_null (fun T hT ↦ ?_) hT₀_0
    intro hmemT₀
    apply hT
    dsimp only [ψ]
    rw [dite_eq_left hmemT₀, ← he_app (e.symm ⟨T, hmemT₀⟩), e.apply_symm_apply]
  have hmp_ψ : MeasurePreserving ψ μ (bernoulliMeasure p) := by
    refine ⟨hψ_meas, ?_⟩
    have hμ_eq : μ = thomaCentralMeasure p := eq_thomaCentralMeasure_of_isThomaCentralMeasure hp hμ
    rw [hμ_eq, thomaCentralMeasure_def, Measure.map_map hψ_meas measurable_youngization]
    exact Measure.map_congr hleft |>.trans Measure.map_id
  exact ⟨ψ, hψ_meas, hmp_ψ, hleft, hright⟩

/-! ### Intended-domain joint non-vacuity check -/

/-- Concrete 3-letter monotone strictly positive probability vector `p = (1/2, 1/4, 1/4)`
witnessing joint non-vacuity of `theorem_part`, `theorem_main`, and `cor_iso` on a genuine
non-degenerate alphabet of size `k = 3`. -/
theorem joint_nonvacuity_three_letter :
    ∃ p : Fin 3 → ℝ, IsMonotoneProbVec p ∧
      IsThomaCentralMeasure p (thomaCentralMeasure p) ∧
      IsTotalPartitionSeq (bernoulliMeasure p) (youngCylRel (α := Fin 3)) ∧
      IsErgodicFiltration (bernoulliMeasure p) (youngTailRel (α := Fin 3)) ∧
      ∃ ψ : YoungDiagram.InfiniteYoungTableau → (ℕ → Fin 3),
        Measurable ψ ∧ MeasurePreserving ψ (thomaCentralMeasure p) (bernoulliMeasure p) ∧
        (∀ᵐ x ∂bernoulliMeasure p, ψ (youngization x) = x) ∧
        (∀ᵐ T ∂thomaCentralMeasure p, youngization (ψ T) = T) := by
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  have hp : IsMonotoneProbVec p := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [p, Fin.le_def] at hij ⊢ <;> norm_num
    · intro i
      fin_cases i <;> simp [p]
    · simp only [Fin.sum_univ_three, p, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num
  have hthoma := isThomaCentralMeasure_thomaCentralMeasure hp
  have hmain := theorem_main hp
  exact ⟨p, hp, hthoma, hmain.1, hmain.2, cor_iso_ae_inverse hp hthoma⟩

end Papers.arxiv_2101_06080
