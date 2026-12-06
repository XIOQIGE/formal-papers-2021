module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shousuke Ohmori, Yoshihiro Yamazaki, "A
   simple model for ultradiscrete Hopf bifurcation", arXiv:2103.16777 (v1),
   https://arxiv.org/abs/2103.16777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16777.Model
public import Papers.arxiv_2103_16777.SubcriticalExcitability
public import Papers.arxiv_2103_16777.LimitCycles
public import Papers.arxiv_2103_16777.UltradiscreteLimit

import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Unified Ultradiscrete Hopf Bifurcation Synthesis and Normal-Form Embeddings

This module synthesizes under standard Lean axioms the complete bifurcation structure and
normal-form embeddings of Shousuke Ohmori and Yoshihiro Yamazaki, *"A simple model for
ultradiscrete Hopf bifurcation"* (`arXiv:2103.16777v1`).

## Main declarations

* **Unified fixed-point and stability bifurcation across all `B : ℝ`**: `uniqueFixedPt`,
  `uniqueFixedPt_def`, `uniqueFixedPt_of_nonpos`, `uniqueFixedPt_of_pos`,
  `isFixedPt_iff_uniqueFixedPt`, `isDiscreteLyapunovStable_uniqueFixedPt_iff`, and
  `ultradiscreteHopf_bifurcation_dichotomy`, uniting subcritical finite-time global asymptotic
  stability (`B ≤ 0`) and supercritical instability with dual prime-period-`7` limit cycles and
  exhaustive basin absorption (`0 < B`).
* **Orbit finiteness and uniform ultradiscrete reduction thresholds**:
  `ultradiscreteHopfOrbit_finite_range` proves that every forward trajectory of
  `ultradiscreteHopfStep B` has finite range across all `B : ℝ` and initial states `p : ℝ × ℝ`,
  yielding uniform time-step threshold parameters `T : ℝ` along arbitrary orbits for both the
  Sel'kov reduction (`exists_uniform_selkov_threshold`) and the repaired Lengyel reduction
  (`exists_uniform_lengyel_threshold`).
* **Conjugate counterclockwise Lengyel dynamics**: `lengyelCycleCPt`, `lengyelCycleCsPt`,
  `lengyelCycleCSet`, `lengyelCycleCsSet`, `lengyelUltradiscreteStep_cycleCPt`,
  `lengyelUltradiscreteStep_cycleCsPt`, `minimalPeriod_lengyelCycleCPt`,
  `minimalPeriod_lengyelCycleCsPt`, `disjoint_lengyelCycleCSet_lengyelCycleCsSet`,
  `yNegEquiv_cross_neg`, `lengyelCycleCPt_counterclockwise`,
  `lengyelCycleCsPt_counterclockwise`,
  `isDiscreteGloballyAsymptoticallyStable_lengyel_of_nonpos`, and
  `not_isDiscreteLyapunovStable_lengyel_of_pos`, transporting prime-period-`7` limit cycles,
  orientation reversal to counterclockwise circulation, and stability transitions to
  `lengyelUltradiscreteStep 0 B` via `yNegEquiv` and `yNegHomeomorph`.
* **Intended-domain joint non-vacuity witness**: `intendedDomain_nonvacuity_witness`, exhibiting
  simultaneous non-degenerate realizations of the continuous Sel'kov Hopf locus, the continuous
  Lengyel steady state and Hopf locus, the subcritical excitable regime (`B = -1`), and the
  supercritical dual-limit-cycle regime (`B = 1`) together with its counterclockwise Lengyel
  conjugacy.

## Source correspondence

- Source preprint: Shousuke Ohmori and Yoshihiro Yamazaki, *A simple model for ultradiscrete Hopf
  bifurcation*, `arXiv:2103.16777v1` (2021), Sections 2–3.
- Section 2, Cases (i) and (ii): `uniqueFixedPt`, `isFixedPt_iff_uniqueFixedPt`,
  `isDiscreteLyapunovStable_uniqueFixedPt_iff`, `ultradiscreteHopf_bifurcation_dichotomy`.
- Section 3, Sel'kov and Lengyel normal-form embeddings (Eqs. (3-4a)–(3-4b) and (4-4a)–(4-4b)):
  `ultradiscreteHopfOrbit_finite_range`, `exists_uniform_selkov_threshold`,
  `exists_uniform_lengyel_threshold`, `lengyelCycleCPt`, `lengyelCycleCsPt`, `lengyelCycleCSet`,
  `lengyelCycleCsSet`, `lengyelUltradiscreteStep_cycleCPt`, `lengyelUltradiscreteStep_cycleCsPt`,
  `minimalPeriod_lengyelCycleCPt`, `minimalPeriod_lengyelCycleCsPt`,
  `disjoint_lengyelCycleCSet_lengyelCycleCsSet`, `yNegEquiv_cross_neg`,
  `lengyelCycleCPt_counterclockwise`, `lengyelCycleCsPt_counterclockwise`,
  `isDiscreteGloballyAsymptoticallyStable_lengyel_of_nonpos`,
  `not_isDiscreteLyapunovStable_lengyel_of_pos`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and
`Papers/arxiv_2103_16777/UltradiscreteLimit.lean` for the two Section 3 Lengyel reduction
discrepancies (`lengyel_paper_bound_counterexample`, `lengyel_exp_param_inconsistent_of_nonneg`,
`lengyel_reduction_forces_nonneg_T`, and `lengyelIntermediateUltradiscrete_eq_repaired`);
`exists_uniform_lengyel_threshold` uses the sharp repaired bound
`lengyelIntermediateUltradiscrete_eq_repaired`.
-/

public section

namespace Papers.arxiv_2103_16777

/-! ### 1. Unified Ultradiscrete Hopf Bifurcation Theorem -/

section UnifiedBifurcation

/-- Unique equilibrium of `ultradiscreteHopfStep B` for arbitrary `B : ℝ`: `fixedPtII B = (B, B)`
when `B ≤ 0` and `fixedPtI B = (B, -B)` when `0 < B`. -/
@[nolint defsWithUnderscore]
noncomputable def uniqueFixedPt (B : ℝ) : ℝ × ℝ :=
  if B ≤ 0 then fixedPtII B else fixedPtI B

/-- Explicit defining equation for `uniqueFixedPt`. -/
theorem uniqueFixedPt_def (B : ℝ) :
    uniqueFixedPt B = if B ≤ 0 then fixedPtII B else fixedPtI B :=
  by rfl

/-- Evaluation of `uniqueFixedPt B` in the subcritical and critical regime `B ≤ 0`. -/
theorem uniqueFixedPt_of_nonpos {B : ℝ} (hB : B ≤ 0) :
    uniqueFixedPt B = fixedPtII B := by
  rw [uniqueFixedPt_def]
  split_ifs
  rfl

/-- Evaluation of `uniqueFixedPt B` in the supercritical regime `0 < B`. -/
theorem uniqueFixedPt_of_pos {B : ℝ} (hB : 0 < B) :
    uniqueFixedPt B = fixedPtI B := by
  rw [uniqueFixedPt_def]
  split_ifs with h
  · exact absurd hB (not_lt_of_ge h)
  · rfl

/-- Complete fixed-point characterization across all real parameters `B : ℝ`: `p` is a fixed
point of `ultradiscreteHopfStep B` if and only if `p = uniqueFixedPt B`. -/
theorem isFixedPt_iff_uniqueFixedPt (B : ℝ) (p : ℝ × ℝ) :
    Function.IsFixedPt (ultradiscreteHopfStep B) p ↔ p = uniqueFixedPt B := by
  rcases le_or_gt B 0 with hB | hB
  · rw [uniqueFixedPt_of_nonpos hB]
    exact isFixedPt_iff_of_nonpos hB
  · rw [uniqueFixedPt_of_pos hB]
    exact isFixedPt_iff_of_pos hB

/-- Exact Lyapunov stability transition across `B = 0`: `uniqueFixedPt B` is discrete-time
Lyapunov stable under `ultradiscreteHopfStep B` if and only if `B ≤ 0`. -/
theorem isDiscreteLyapunovStable_uniqueFixedPt_iff (B : ℝ) :
    Dynamics.IsDiscreteLyapunovStable (ultradiscreteHopfStep B) (uniqueFixedPt B) ↔ B ≤ 0 := by
  constructor
  · intro hstab
    by_contra hB
    push Not at hB
    rw [uniqueFixedPt_of_pos hB] at hstab
    exact not_isDiscreteLyapunovStable_fixedPtI_of_pos hB hstab
  · intro hB
    rw [uniqueFixedPt_of_nonpos hB, Dynamics.isDiscreteLyapunovStable_iff_in_univ]
    exact (isDiscreteGloballyAsymptoticallyStable_fixedPtII_of_nonpos hB).isDiscreteLyapunovStableIn

/-- Unified ultradiscrete Hopf bifurcation dichotomy for `ultradiscreteHopfStep B`:
- for `B ≤ 0`, `fixedPtII B = (B, B)` is the unique fixed point, is globally asymptotically stable
  on `Set.univ`, and absorbs every trajectory within `7` steps;
- for `0 < B`, `fixedPtI B = (B, -B)` is the unique fixed point and is not Lyapunov stable,
  `cycleCSet B` and `cycleCsSet B` are disjoint prime-period-`7` orbits, every trajectory
  starting away from `fixedPtI B` is exclusively absorbed into `cycleCSet B` or `cycleCsSet B`,
  and every periodic point lies in `{fixedPtI B} ∪ cycleCSet B ∪ cycleCsSet B`. -/
theorem ultradiscreteHopf_bifurcation_dichotomy (B : ℝ) :
    (B ≤ 0 ∧
      (∀ p : ℝ × ℝ, Function.IsFixedPt (ultradiscreteHopfStep B) p ↔ p = fixedPtII B) ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (ultradiscreteHopfStep B) Set.univ (fixedPtII B) ∧
      (∀ p : ℝ × ℝ, ∀ n : ℕ, 7 ≤ n → ultradiscreteHopfOrbit B p n = fixedPtII B)) ∨
    (0 < B ∧
      (∀ p : ℝ × ℝ, Function.IsFixedPt (ultradiscreteHopfStep B) p ↔ p = fixedPtI B) ∧
      ¬ Dynamics.IsDiscreteLyapunovStable (ultradiscreteHopfStep B) (fixedPtI B) ∧
      Disjoint (cycleCSet B) (cycleCsSet B) ∧
      (∀ p ∈ cycleCSet B, Function.minimalPeriod (ultradiscreteHopfStep B) p = 7) ∧
      (∀ p ∈ cycleCsSet B, Function.minimalPeriod (ultradiscreteHopfStep B) p = 7) ∧
      (∀ p : ℝ × ℝ, p ≠ fixedPtI B →
        (AbsorbsToC B p ∧ ¬ AbsorbsToCs B p) ∨
        (AbsorbsToCs B p ∧ ¬ AbsorbsToC B p)) ∧
      (∀ p : ℝ × ℝ, ∀ k : ℕ, 0 < k →
        Function.IsPeriodicPt (ultradiscreteHopfStep B) k p →
        p = fixedPtI B ∨ p ∈ cycleCSet B ∨ p ∈ cycleCsSet B)) := by
  rcases le_or_gt B 0 with hB | hB
  · exact Or.inl
      ⟨hB, fun _ ↦ isFixedPt_iff_of_nonpos hB,
        isDiscreteGloballyAsymptoticallyStable_fixedPtII_of_nonpos hB,
        orbit_eq_fixedPtII_of_ge_seven_of_nonpos hB⟩
  · exact Or.inr
      ⟨hB, fun _ ↦ isFixedPt_iff_of_pos hB,
        not_isDiscreteLyapunovStable_fixedPtI_of_pos hB,
        disjoint_cycleCSet_cycleCsSet hB,
        fun _ hp ↦ minimalPeriod_eq_seven_of_mem_cycleCSet hB hp,
        fun _ hp ↦ minimalPeriod_eq_seven_of_mem_cycleCsSet hB hp,
        fun _ hp ↦ global_absorption_dichotomy_of_pos hB hp,
        fun _ _ hk hper ↦ periodicPt_mem_fixedPtI_or_cycles hB hk hper⟩

end UnifiedBifurcation

/-! ### 2. Orbit Finiteness and Uniform Threshold Existence -/

section OrbitFinitenessAndThresholds

private lemma ultradiscreteHopfOrbit_add_eq (B : ℝ) (p : ℝ × ℝ) (m k : ℕ) :
    ultradiscreteHopfOrbit B p (m + k) =
      ultradiscreteHopfOrbit B (ultradiscreteHopfOrbit B p m) k := by
  rw [ultradiscreteHopfOrbit_def, ultradiscreteHopfOrbit_def, ultradiscreteHopfOrbit_def,
    add_comm m k, Function.iterate_add_apply]

/-- Every forward orbit `n ↦ ultradiscreteHopfOrbit B p n` has finite range for every parameter
`B : ℝ` and initial state `p : ℝ × ℝ`. -/
theorem ultradiscreteHopfOrbit_finite_range (B : ℝ) (p : ℝ × ℝ) :
    (Set.range (ultradiscreteHopfOrbit B p)).Finite := by
  rcases le_or_gt B 0 with hB | hB
  · have hsub :
        Set.range (ultradiscreteHopfOrbit B p) ⊆
          insert (fixedPtII B) (ultradiscreteHopfOrbit B p '' (Finset.range 7 : Set ℕ)) := by
      rintro _ ⟨n, rfl⟩
      rcases lt_or_ge n 7 with hn | hn
      · exact Or.inr ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), rfl⟩
      · exact Or.inl (orbit_eq_fixedPtII_of_ge_seven_of_nonpos hB p n hn)
    exact ((Finset.finite_toSet (Finset.range 7)).image _ |>.insert _).subset hsub
  · by_cases hp : p = fixedPtI B
    · subst hp
      have hsub : Set.range (ultradiscreteHopfOrbit B (fixedPtI B)) ⊆ {fixedPtI B} := by
        rintro _ ⟨n, rfl⟩
        rw [ultradiscreteHopfOrbit_def, (isFixedPt_fixedPtI_of_pos hB).iterate n]
        exact Set.mem_singleton _
      exact (Set.finite_singleton _).subset hsub
    · rcases global_absorption_dichotomy_of_pos hB hp with ⟨hC, _⟩ | ⟨hCs, _⟩
      · obtain ⟨N, hN⟩ := absorbsToC_iff.mp hC
        have hC_fin : (cycleCSet B).Finite := by
          rw [cycleCSet_def]
          exact Set.finite_range (cycleCPt B)
        have hsub :
            Set.range (ultradiscreteHopfOrbit B p) ⊆
              cycleCSet B ∪ (ultradiscreteHopfOrbit B p '' (Finset.range N : Set ℕ)) := by
          rintro _ ⟨n, rfl⟩
          rcases lt_or_ge n N with hn | hn
          · exact Or.inr ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), rfl⟩
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
            rw [ultradiscreteHopfOrbit_add_eq]
            exact Or.inl (ultradiscreteHopfOrbit_mem_cycleCSet hB hN k)
        exact (hC_fin.union ((Finset.finite_toSet (Finset.range N)).image _)).subset hsub
      · obtain ⟨N, hN⟩ := absorbsToCs_iff.mp hCs
        have hCs_fin : (cycleCsSet B).Finite := by
          rw [cycleCsSet_def]
          exact Set.finite_range (cycleCsPt B)
        have hsub :
            Set.range (ultradiscreteHopfOrbit B p) ⊆
              cycleCsSet B ∪ (ultradiscreteHopfOrbit B p '' (Finset.range N : Set ℕ)) := by
          rintro _ ⟨n, rfl⟩
          rcases lt_or_ge n N with hn | hn
          · exact Or.inr ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), rfl⟩
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
            rw [ultradiscreteHopfOrbit_add_eq]
            exact Or.inl (ultradiscreteHopfOrbit_mem_cycleCsSet hB hN k)
        exact (hCs_fin.union ((Finset.finite_toSet (Finset.range N)).image _)).subset hsub

/-- Uniform time-step threshold existence for the ultradiscrete Sel'kov embedding: for any
`B : ℝ` and initial state `p : ℝ × ℝ`, there exists `T : ℝ` such that
`selkovUltradiscreteStep T 0 B` agrees with `ultradiscreteHopfStep B` along the entire forward
orbit `ultradiscreteHopfOrbit B p`. -/
theorem exists_uniform_selkov_threshold (B : ℝ) (p : ℝ × ℝ) :
    ∃ T : ℝ, ∀ n : ℕ,
      selkovUltradiscreteStep T 0 B (ultradiscreteHopfOrbit B p n) =
        ultradiscreteHopfStep B (ultradiscreteHopfOrbit B p n) := by
  let φ : (ℝ × ℝ) → ℝ := fun q ↦ max 0 (max (-0) (max (q.2 - B) (-(q.1 + q.2))))
  obtain ⟨T, hT⟩ := ((ultradiscreteHopfOrbit_finite_range B p).image φ).bddAbove
  refine ⟨T, fun n ↦ ?_⟩
  have hle : φ (ultradiscreteHopfOrbit B p n) ≤ T :=
    hT ⟨ultradiscreteHopfOrbit B p n, ⟨n, rfl⟩, rfl⟩
  have hstep := selkovUltradiscreteStep_eq_normalForm (T := T) (A := 0) (B := B)
    (X := (ultradiscreteHopfOrbit B p n).1) (Y := (ultradiscreteHopfOrbit B p n).2) rfl hle
  rw [Prod.mk.eta] at hstep
  exact hstep.trans (ultradiscreteHopfStep_apply B _).symm

/-- Uniform time-step threshold existence for the repaired ultradiscrete Lengyel embedding: for
any `B M : ℝ` and initial state `p : ℝ × ℝ`, there exists `T : ℝ` such that along the reflected
orbit `q := yNegEquiv (ultradiscreteHopfOrbit B p n)`, the intermediate ultradiscrete Lengyel map
`lengyelIntermediateUltradiscrete T M 0 B q` agrees with `lengyelUltradiscreteStep 0 B q` for
every `n : ℕ`. -/
theorem exists_uniform_lengyel_threshold (B M : ℝ) (p : ℝ × ℝ) :
    ∃ T : ℝ, ∀ n : ℕ,
      let q := yNegEquiv (ultradiscreteHopfOrbit B p n)
      lengyelIntermediateUltradiscrete T M 0 B q = lengyelUltradiscreteStep 0 B q := by
  let φ : (ℝ × ℝ) → ℝ := fun u ↦
    let q := yNegEquiv u
    max 0 (max (q.1 + M - 0) (max (max 0 (2 * q.1) - q.2) (max (q.2 - q.1) (|q.1| - B))))
  obtain ⟨T, hT⟩ := ((ultradiscreteHopfOrbit_finite_range B p).image φ).bddAbove
  refine ⟨T, fun n ↦ ?_⟩
  intro q
  have hle : φ (ultradiscreteHopfOrbit B p n) ≤ T :=
    hT ⟨ultradiscreteHopfOrbit B p n, ⟨n, rfl⟩, rfl⟩
  have hstep := lengyelIntermediateUltradiscrete_eq_repaired (T := T) (M := M) (R := 0) (S := B)
    (X := q.1) (Y := q.2) hle
  simpa only [Prod.mk.eta] using hstep

end OrbitFinitenessAndThresholds

/-! ### 3. Conjugate Counterclockwise Dynamics of the Ultradiscrete Lengyel System -/

section LengyelConjugateDynamics

/-- Vertices `0..6` of the outer seven-point limit cycle of `lengyelUltradiscreteStep 0 B`
obtained by reflecting `cycleCPt B` via `yNegEquiv`. -/
@[nolint defsWithUnderscore]
def lengyelCycleCPt (B : ℝ) (i : Fin 7) : ℝ × ℝ :=
  yNegEquiv (cycleCPt B i)

/-- Explicit defining equation for `lengyelCycleCPt`. -/
theorem lengyelCycleCPt_def (B : ℝ) (i : Fin 7) :
    lengyelCycleCPt B i = yNegEquiv (cycleCPt B i) :=
  by rfl

/-- Evaluation of `lengyelCycleCPt B` at index `0`. -/
@[simp, grind =]
theorem lengyelCycleCPt_zero (B : ℝ) : lengyelCycleCPt B 0 = (B, -B) := by
  rw [lengyelCycleCPt_def, cycleCPt_zero, yNegEquiv_apply]

/-- Evaluation of `lengyelCycleCPt B` at index `1`. -/
@[simp, grind =]
theorem lengyelCycleCPt_one (B : ℝ) : lengyelCycleCPt B 1 = (3 * B, B) := by
  rw [lengyelCycleCPt_def, cycleCPt_one, yNegEquiv_apply, neg_neg]

/-- Evaluation of `lengyelCycleCPt B` at index `2`. -/
@[simp, grind =]
theorem lengyelCycleCPt_two (B : ℝ) : lengyelCycleCPt B 2 = (5 * B, 5 * B) := by
  rw [lengyelCycleCPt_def, cycleCPt_two, yNegEquiv_apply]
  simp only [Prod.mk.injEq, true_and]
  ring

/-- Evaluation of `lengyelCycleCPt B` at index `3`. -/
@[simp, grind =]
theorem lengyelCycleCPt_three (B : ℝ) : lengyelCycleCPt B 3 = (5 * B, 9 * B) := by
  rw [lengyelCycleCPt_def, cycleCPt_three, yNegEquiv_apply]
  simp only [Prod.mk.injEq, true_and]
  ring

/-- Evaluation of `lengyelCycleCPt B` at index `4`. -/
@[simp, grind =]
theorem lengyelCycleCPt_four (B : ℝ) : lengyelCycleCPt B 4 = (B, 9 * B) := by
  rw [lengyelCycleCPt_def, cycleCPt_four, yNegEquiv_apply]
  simp only [Prod.mk.injEq, true_and]
  ring

/-- Evaluation of `lengyelCycleCPt B` at index `5`. -/
@[simp, grind =]
theorem lengyelCycleCPt_five (B : ℝ) : lengyelCycleCPt B 5 = (-7 * B, B) := by
  rw [lengyelCycleCPt_def, cycleCPt_five, yNegEquiv_apply, neg_neg]

/-- Evaluation of `lengyelCycleCPt B` at index `6`. -/
@[simp, grind =]
theorem lengyelCycleCPt_six (B : ℝ) : lengyelCycleCPt B 6 = (-B, -B) := by
  rw [lengyelCycleCPt_def, cycleCPt_six, yNegEquiv_apply]

/-- Vertices `0..6` of the inner seven-point limit cycle of `lengyelUltradiscreteStep 0 B`
obtained by reflecting `cycleCsPt B` via `yNegEquiv`. -/
@[nolint defsWithUnderscore]
noncomputable def lengyelCycleCsPt (B : ℝ) (i : Fin 7) : ℝ × ℝ :=
  yNegEquiv (cycleCsPt B i)

/-- Explicit defining equation for `lengyelCycleCsPt`. -/
theorem lengyelCycleCsPt_def (B : ℝ) (i : Fin 7) :
    lengyelCycleCsPt B i = yNegEquiv (cycleCsPt B i) :=
  by rfl

/-- Evaluation of `lengyelCycleCsPt B` at index `0`. -/
@[simp, grind =]
theorem lengyelCycleCsPt_zero (B : ℝ) : lengyelCycleCsPt B 0 = (B / 15, -B) := by
  rw [lengyelCycleCsPt_def, cycleCsPt_zero, yNegEquiv_apply]

/-- Evaluation of `lengyelCycleCsPt B` at index `1`. -/
@[simp, grind =]
theorem lengyelCycleCsPt_one (B : ℝ) :
    lengyelCycleCsPt B 1 = (17 * B / 15, -(13 * B / 15)) := by
  rw [lengyelCycleCsPt_def, cycleCsPt_one, yNegEquiv_apply]

/-- Evaluation of `lengyelCycleCsPt B` at index `2`. -/
@[simp, grind =]
theorem lengyelCycleCsPt_two (B : ℝ) :
    lengyelCycleCsPt B 2 = (47 * B / 15, 19 * B / 15) := by
  rw [lengyelCycleCsPt_def, cycleCsPt_two, yNegEquiv_apply]
  simp only [Prod.mk.injEq, true_and]
  ring

/-- Evaluation of `lengyelCycleCsPt B` at index `3`. -/
@[simp, grind =]
theorem lengyelCycleCsPt_three (B : ℝ) :
    lengyelCycleCsPt B 3 = (5 * B, 79 * B / 15) := by
  rw [lengyelCycleCsPt_def, cycleCsPt_three, yNegEquiv_apply]
  simp only [Prod.mk.injEq, true_and]
  ring

/-- Evaluation of `lengyelCycleCsPt B` at index `4`. -/
@[simp, grind =]
theorem lengyelCycleCsPt_four (B : ℝ) :
    lengyelCycleCsPt B 4 = (71 * B / 15, 9 * B) := by
  rw [lengyelCycleCsPt_def, cycleCsPt_four, yNegEquiv_apply]
  simp only [Prod.mk.injEq, true_and]
  ring

/-- Evaluation of `lengyelCycleCsPt B` at index `5`. -/
@[simp, grind =]
theorem lengyelCycleCsPt_five (B : ℝ) :
    lengyelCycleCsPt B 5 = (7 * B / 15, 127 * B / 15) := by
  rw [lengyelCycleCsPt_def, cycleCsPt_five, yNegEquiv_apply]
  simp only [Prod.mk.injEq, true_and]
  ring

/-- Evaluation of `lengyelCycleCsPt B` at index `6`. -/
@[simp, grind =]
theorem lengyelCycleCsPt_six (B : ℝ) :
    lengyelCycleCsPt B 6 = (-113 * B / 15, -(B / 15)) := by
  rw [lengyelCycleCsPt_def, cycleCsPt_six, yNegEquiv_apply]

/-- Underlying planar point set of the outer seven-point limit cycle of
`lengyelUltradiscreteStep 0 B`. -/
@[nolint defsWithUnderscore]
def lengyelCycleCSet (B : ℝ) : Set (ℝ × ℝ) :=
  Set.range (lengyelCycleCPt B)

/-- Explicit defining equation for `lengyelCycleCSet`. -/
theorem lengyelCycleCSet_def (B : ℝ) :
    lengyelCycleCSet B = Set.range (lengyelCycleCPt B) :=
  by rfl

/-- Membership characterization for `lengyelCycleCSet`. -/
@[simp, grind =]
theorem mem_lengyelCycleCSet_iff {B : ℝ} {p : ℝ × ℝ} :
    p ∈ lengyelCycleCSet B ↔ ∃ i : Fin 7, lengyelCycleCPt B i = p :=
  by exact Iff.rfl

/-- Underlying planar point set of the inner seven-point limit cycle of
`lengyelUltradiscreteStep 0 B`. -/
@[nolint defsWithUnderscore]
noncomputable def lengyelCycleCsSet (B : ℝ) : Set (ℝ × ℝ) :=
  Set.range (lengyelCycleCsPt B)

/-- Explicit defining equation for `lengyelCycleCsSet`. -/
theorem lengyelCycleCsSet_def (B : ℝ) :
    lengyelCycleCsSet B = Set.range (lengyelCycleCsPt B) :=
  by rfl

/-- Membership characterization for `lengyelCycleCsSet`. -/
@[simp, grind =]
theorem mem_lengyelCycleCsSet_iff {B : ℝ} {p : ℝ × ℝ} :
    p ∈ lengyelCycleCsSet B ↔ ∃ i : Fin 7, lengyelCycleCsPt B i = p :=
  by exact Iff.rfl

/-- Semiconjugacy between `ultradiscreteHopfStep B` and `lengyelUltradiscreteStep 0 B` along
`yNegEquiv`. -/
theorem lengyelUltradiscreteStep_yNegEquiv (B : ℝ) (p : ℝ × ℝ) :
    lengyelUltradiscreteStep 0 B (yNegEquiv p) = yNegEquiv (ultradiscreteHopfStep B p) := by
  have h := lengyelUltradiscreteStep_conj B p
  rw [← ultradiscreteHopfStep_apply B p] at h
  have h2 := congrArg yNegEquiv h
  simpa using h2

/-- Iterated semiconjugacy between `ultradiscreteHopfOrbit B` and iterates of
`lengyelUltradiscreteStep 0 B` along `yNegEquiv`. -/
theorem lengyelUltradiscreteStep_iterate_yNegEquiv (B : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    (lengyelUltradiscreteStep 0 B)^[n] (yNegEquiv p) =
      yNegEquiv (ultradiscreteHopfOrbit B p n) := by
  have h := lengyelUltradiscreteStep_iterate_conj B p n
  have hfn :
      (fun q : ℝ × ℝ ↦ (q.2 + max 0 (2 * q.1), B - max 0 (2 * q.1))) =
        ultradiscreteHopfStep B := by
    ext q <;> simp
  rw [hfn, ← ultradiscreteHopfOrbit_def B p n] at h
  have h2 := congrArg yNegEquiv h
  simpa using h2

/-- For `0 < B`, one step of `lengyelUltradiscreteStep 0 B` advances `lengyelCycleCPt B i` to
`lengyelCycleCPt B (i + 1)`. -/
theorem lengyelUltradiscreteStep_cycleCPt {B : ℝ} (hB : 0 < B) :
    ∀ i : Fin 7,
      lengyelUltradiscreteStep 0 B (lengyelCycleCPt B i) = lengyelCycleCPt B (i + 1) := by
  intro i
  rw [lengyelCycleCPt_def, lengyelCycleCPt_def, lengyelUltradiscreteStep_yNegEquiv,
    ultradiscreteHopfStep_cycleCPt hB i]

/-- For `0 < B`, one step of `lengyelUltradiscreteStep 0 B` advances `lengyelCycleCsPt B i` to
`lengyelCycleCsPt B (i + 1)`. -/
theorem lengyelUltradiscreteStep_cycleCsPt {B : ℝ} (hB : 0 < B) :
    ∀ i : Fin 7,
      lengyelUltradiscreteStep 0 B (lengyelCycleCsPt B i) = lengyelCycleCsPt B (i + 1) := by
  intro i
  rw [lengyelCycleCsPt_def, lengyelCycleCsPt_def, lengyelUltradiscreteStep_yNegEquiv,
    ultradiscreteHopfStep_cycleCsPt hB i]

private lemma minimalPeriod_eq_of_semiconj_of_injective {α β : Type*} {fa : α → α} {fb : β → β}
    {g : α → β} (hg : Function.Semiconj g fa fb) (hinj : Function.Injective g) (x : α) :
    Function.minimalPeriod fb (g x) = Function.minimalPeriod fa x := by
  have hper_iff :
      ∀ n : ℕ, Function.IsPeriodicPt fb n (g x) ↔ Function.IsPeriodicPt fa n x := by
    intro n
    refine ⟨fun hn ↦ ?_, fun hn ↦ hn.map hg⟩
    change fa^[n] x = x
    apply hinj
    rw [(hg.iterate_right n) x]
    exact hn
  by_cases hx : x ∈ Function.periodicPts fa
  · obtain ⟨m, hm_pos, hm⟩ := hx
    have hy : g x ∈ Function.periodicPts fb := ⟨m, hm_pos, (hper_iff m).mpr hm⟩
    refine le_antisymm ?_ ?_
    · exact ((hper_iff _).mpr (Function.isPeriodicPt_minimalPeriod fa x)).minimalPeriod_le
        (Function.minimalPeriod_pos_of_mem_periodicPts ⟨m, hm_pos, hm⟩)
    · exact ((hper_iff _).mp (Function.isPeriodicPt_minimalPeriod fb (g x))).minimalPeriod_le
        (Function.minimalPeriod_pos_of_mem_periodicPts hy)
  · have hy : g x ∉ Function.periodicPts fb := by
      rintro ⟨m, hm_pos, hm⟩
      exact hx ⟨m, hm_pos, (hper_iff m).mp hm⟩
    rw [Function.minimalPeriod_eq_zero_of_notMem_periodicPts hy,
      Function.minimalPeriod_eq_zero_of_notMem_periodicPts hx]

/-- For `0 < B`, every vertex `lengyelCycleCPt B i` has minimal period `7` under
`lengyelUltradiscreteStep 0 B`. -/
theorem minimalPeriod_lengyelCycleCPt {B : ℝ} (hB : 0 < B) :
    ∀ i : Fin 7,
      Function.minimalPeriod (lengyelUltradiscreteStep 0 B) (lengyelCycleCPt B i) = 7 := by
  intro i
  rw [lengyelCycleCPt_def,
    minimalPeriod_eq_of_semiconj_of_injective
      (fun p ↦ (lengyelUltradiscreteStep_yNegEquiv B p).symm) yNegEquiv.injective,
    minimalPeriod_cycleCPt hB i]

/-- For `0 < B`, every vertex `lengyelCycleCsPt B i` has minimal period `7` under
`lengyelUltradiscreteStep 0 B`. -/
theorem minimalPeriod_lengyelCycleCsPt {B : ℝ} (hB : 0 < B) :
    ∀ i : Fin 7,
      Function.minimalPeriod (lengyelUltradiscreteStep 0 B) (lengyelCycleCsPt B i) = 7 := by
  intro i
  rw [lengyelCycleCsPt_def,
    minimalPeriod_eq_of_semiconj_of_injective
      (fun p ↦ (lengyelUltradiscreteStep_yNegEquiv B p).symm) yNegEquiv.injective,
    minimalPeriod_cycleCsPt hB i]

/-- For `0 < B`, the two seven-point cycles `lengyelCycleCSet B` and `lengyelCycleCsSet B` of
`lengyelUltradiscreteStep 0 B` are disjoint. -/
theorem disjoint_lengyelCycleCSet_lengyelCycleCsSet {B : ℝ} (hB : 0 < B) :
    Disjoint (lengyelCycleCSet B) (lengyelCycleCsSet B) := by
  rw [Set.disjoint_left]
  intro p hpC hpCs
  obtain ⟨i, rfl⟩ := mem_lengyelCycleCSet_iff.mp hpC
  obtain ⟨j, hij⟩ := mem_lengyelCycleCsSet_iff.mp hpCs
  rw [lengyelCycleCPt_def, lengyelCycleCsPt_def] at hij
  have hij' : cycleCsPt B j = cycleCPt B i := yNegEquiv.injective hij
  exact Set.disjoint_left.mp (disjoint_cycleCSet_cycleCsSet hB) ⟨i, rfl⟩ ⟨j, hij'⟩

/-- The reflection `yNegEquiv` reverses planar orientation, negating the signed cross product of
the displacement vectors from `c` to `p` and `q`. -/
theorem yNegEquiv_cross_neg (c p q : ℝ × ℝ) :
    ((yNegEquiv p).1 - (yNegEquiv c).1) * ((yNegEquiv q).2 - (yNegEquiv c).2) -
      ((yNegEquiv p).2 - (yNegEquiv c).2) * ((yNegEquiv q).1 - (yNegEquiv c).1) =
        -((p.1 - c.1) * (q.2 - c.2) - (p.2 - c.2) * (q.1 - c.1)) := by
  simp only [yNegEquiv_apply]
  ring

/-- For `0 < B`, each consecutive step along `lengyelCycleCPt B` turns counterclockwise around
the equilibrium `(B, B) = yNegEquiv (fixedPtI B)`, witnessed by a strictly positive signed
cross product. -/
theorem lengyelCycleCPt_counterclockwise {B : ℝ} (hB : 0 < B) (i : Fin 7) :
    0 < ((lengyelCycleCPt B i).1 - B) * ((lengyelCycleCPt B (i + 1)).2 - B) -
      ((lengyelCycleCPt B i).2 - B) * ((lengyelCycleCPt B (i + 1)).1 - B) := by
  have hcross := yNegEquiv_cross_neg (fixedPtI B) (cycleCPt B i) (cycleCPt B (i + 1))
  have hclk := cycleCPt_clockwise hB i
  rw [lengyelCycleCPt_def, lengyelCycleCPt_def]
  simp only [fixedPtI_apply, yNegEquiv_apply, neg_neg, sub_neg_eq_add] at hcross ⊢
  linarith

/-- For `0 < B`, each consecutive step along `lengyelCycleCsPt B` turns counterclockwise around
the equilibrium `(B, B) = yNegEquiv (fixedPtI B)`, witnessed by a strictly positive signed
cross product. -/
theorem lengyelCycleCsPt_counterclockwise {B : ℝ} (hB : 0 < B) (i : Fin 7) :
    0 < ((lengyelCycleCsPt B i).1 - B) * ((lengyelCycleCsPt B (i + 1)).2 - B) -
      ((lengyelCycleCsPt B i).2 - B) * ((lengyelCycleCsPt B (i + 1)).1 - B) := by
  have hcross := yNegEquiv_cross_neg (fixedPtI B) (cycleCsPt B i) (cycleCsPt B (i + 1))
  have hclk := cycleCsPt_clockwise hB i
  rw [lengyelCycleCsPt_def, lengyelCycleCsPt_def]
  simp only [fixedPtI_apply, yNegEquiv_apply, neg_neg, sub_neg_eq_add] at hcross ⊢
  linarith

/-- When `B ≤ 0`, the unique equilibrium `(B, -B)` of `lengyelUltradiscreteStep 0 B` is
discrete-time globally asymptotically stable on `Set.univ`. -/
theorem isDiscreteGloballyAsymptoticallyStable_lengyel_of_nonpos {B : ℝ} (hB : B ≤ 0) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (lengyelUltradiscreteStep 0 B) Set.univ (B, -B) := by
  have hconj :
      Function.Semiconj yNegHomeomorph (ultradiscreteHopfStep B)
        (lengyelUltradiscreteStep 0 B) :=
    fun p ↦ (lengyelUltradiscreteStep_yNegEquiv B p).symm
  have himg : yNegHomeomorph '' Set.univ = Set.univ :=
    Set.image_univ.trans yNegHomeomorph.surjective.range_eq
  have hpt : yNegHomeomorph (fixedPtII B) = (B, -B) := by
    rw [fixedPtII_apply, yNegHomeomorph_apply]
  have hiff := Dynamics.isDiscreteGloballyAsymptoticallyStableIn_homeomorph_iff
    (s := Set.univ) (xstar := fixedPtII B) yNegHomeomorph hconj
  rw [himg, hpt] at hiff
  exact hiff.mpr (isDiscreteGloballyAsymptoticallyStable_fixedPtII_of_nonpos hB)

/-- When `0 < B`, the unique equilibrium `(B, B)` of `lengyelUltradiscreteStep 0 B` is not
discrete-time Lyapunov stable. -/
theorem not_isDiscreteLyapunovStable_lengyel_of_pos {B : ℝ} (hB : 0 < B) :
    ¬ Dynamics.IsDiscreteLyapunovStable (lengyelUltradiscreteStep 0 B) (B, B) := by
  have hconj :
      Function.Semiconj yNegHomeomorph (ultradiscreteHopfStep B)
        (lengyelUltradiscreteStep 0 B) :=
    fun p ↦ (lengyelUltradiscreteStep_yNegEquiv B p).symm
  have hpt : yNegHomeomorph (fixedPtI B) = (B, B) := by
    rw [fixedPtI_apply, yNegHomeomorph_apply, neg_neg]
  have hiff := Dynamics.isDiscreteLyapunovStable_homeomorph_iff
    (xstar := fixedPtI B) yNegHomeomorph hconj
  rw [hpt] at hiff
  rw [hiff]
  exact not_isDiscreteLyapunovStable_fixedPtI_of_pos hB

end LengyelConjugateDynamics

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness on `ℝ × ℝ` and `Matrix (Fin 2) (Fin 2) ℝ`
certifying simultaneous satisfiability of:
1. the continuous Sel'kov Hopf locus (`a = 1 / 16`, `b = Real.sqrt ((7 - 4 * Real.sqrt 2) / 16)`),
2. the continuous Lengyel steady state (`r = 5`, `s = 1`, equilibrium `(1, 2)`) and Hopf locus
   (`r = 22 / 3`, `s = 3 / 2`, equilibrium `(2, 10 / 3)`),
3. the subcritical excitable regime (`B = -1`), and
4. the supercritical dual-limit-cycle regime (`B = 1`) and its counterclockwise conjugacy to
   `lengyelUltradiscreteStep 0 1`. -/
theorem intendedDomain_nonvacuity_witness :
    let a : ℝ := 1 / 16
    let b : ℝ := Real.sqrt ((7 - 4 * Real.sqrt 2) / 16)
    let J : Matrix (Fin 2) (Fin 2) ℝ := selkovJacobianMatrix a b
    ((0 < a ∧ a < 1 / 8) ∧
      0 < b ∧
      selkovVecField a b (selkovEquilibrium a b) = (0, 0) ∧
      J.trace = 0 ∧
      0 < J.det ∧
      deriv (fun b' ↦ (selkovJacobianMatrix a b').trace) b ≠ 0) ∧
    ((0 < (5 : ℝ) ∧ 0 < (1 : ℝ)) ∧
      lengyelEquilibrium 5 1 = (1, 2) ∧
      lengyelVecField 5 1 (1, 2) = (0, 0) ∧
      (0 < (22 / 3 : ℝ) ∧ 0 < (3 / 2 : ℝ)) ∧
      lengyelEquilibrium (22 / 3) (3 / 2) = (2, 10 / 3) ∧
      lengyelVecField (22 / 3) (3 / 2) (2, 10 / 3) = (0, 0) ∧
      (lengyelJacobianMatrix (22 / 3) (3 / 2)).trace = 0 ∧
      0 < (lengyelJacobianMatrix (22 / 3) (3 / 2)).det ∧
      deriv (fun r' ↦ (lengyelJacobianMatrix r' (3 / 2)).trace) (22 / 3) ≠ 0) ∧
    (Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (ultradiscreteHopfStep (-1)) Set.univ (-1, -1) ∧
      (-10, 5) ∈ regionII₂ ∧
      ultradiscreteHopfOrbit (-1) (-10, 5) 1 = (5, -1) ∧
      0 < (ultradiscreteHopfOrbit (-1) (-10, 5) 1).1 ∧
      ultradiscreteHopfOrbit (-1) (-10, 5) 6 = (-1, -1)) ∧
    (Function.IsFixedPt (ultradiscreteHopfStep 1) (1, -1) ∧
      ¬ Dynamics.IsDiscreteLyapunovStable (ultradiscreteHopfStep 1) (1, -1) ∧
      (∀ i : Fin 7, Function.minimalPeriod (ultradiscreteHopfStep 1) (cycleCPt 1 i) = 7) ∧
      (∀ i : Fin 7, Function.minimalPeriod (ultradiscreteHopfStep 1) (cycleCsPt 1 i) = 7) ∧
      Disjoint (cycleCSet 1) (cycleCsSet 1) ∧
      (∀ p : ℝ × ℝ,
        yNegEquiv (lengyelUltradiscreteStep 0 1 (yNegEquiv p)) =
          ultradiscreteHopfStep 1 p) ∧
      (∀ i : Fin 7,
        Function.minimalPeriod (lengyelUltradiscreteStep 0 1) (lengyelCycleCPt 1 i) = 7) ∧
      (∀ i : Fin 7,
        Function.minimalPeriod (lengyelUltradiscreteStep 0 1) (lengyelCycleCsPt 1 i) = 7) ∧
      (∀ i : Fin 7,
        0 < ((lengyelCycleCPt 1 i).1 - 1) * ((lengyelCycleCPt 1 (i + 1)).2 - 1) -
          ((lengyelCycleCPt 1 i).2 - 1) * ((lengyelCycleCPt 1 (i + 1)).1 - 1)) ∧
      (∀ i : Fin 7,
        0 < ((lengyelCycleCsPt 1 i).1 - 1) * ((lengyelCycleCsPt 1 (i + 1)).2 - 1) -
          ((lengyelCycleCsPt 1 i).2 - 1) * ((lengyelCycleCsPt 1 (i + 1)).1 - 1)) ∧
      ¬ Dynamics.IsDiscreteLyapunovStable (lengyelUltradiscreteStep 0 1) (1, 1)) := by
  intro a b J
  have ha : 0 < a := by norm_num [a]
  have ha8 : a < 1 / 8 := by norm_num [a]
  have hsqrt2 : 4 * Real.sqrt 2 < 7 := by
    have h1 : Real.sqrt 2 < 7 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hb_arg : 0 < (7 - 4 * Real.sqrt 2) / 16 := by linarith
  have hb : 0 < b := Real.sqrt_pos.mpr hb_arg
  have hb_sq : b ^ 2 = (7 - 4 * Real.sqrt 2) / 16 := Real.sq_sqrt hb_arg.le
  have hsqrt_half : Real.sqrt (1 - 8 * a) = Real.sqrt 2 / 2 := by
    have heq : 1 - 8 * a = (Real.sqrt 2 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num [a]
    rw [heq, Real.sqrt_sq (by positivity)]
  have hhopf : b ^ 2 = (1 - 2 * a - Real.sqrt (1 - 8 * a)) / 2 := by
    rw [hb_sq, hsqrt_half]
    norm_num [a]
    ring
  have htr : J.trace = 0 :=
    (selkovJacobianMatrix_trace_eq_zero_iff ha ha8.le).mpr (Or.inr hhopf)
  have hselkov :
      (0 < a ∧ a < 1 / 8) ∧
        0 < b ∧
        selkovVecField a b (selkovEquilibrium a b) = (0, 0) ∧
        J.trace = 0 ∧
        0 < J.det ∧
        deriv (fun b' ↦ (selkovJacobianMatrix a b').trace) b ≠ 0 :=
    ⟨⟨ha, ha8⟩, hb, selkovVecField_equilibrium ha b, htr, selkovJacobianMatrix_det_pos ha b,
      selkov_hopf_transversality ha ha8 hb htr⟩
  have hlengyel_eq : lengyelEquilibrium 5 1 = (1, 2) := by
    rw [lengyelEquilibrium_apply]
    ext <;> dsimp <;> norm_num
  have hlengyel_vf : lengyelVecField 5 1 (1, 2) = (0, 0) := by
    rw [← hlengyel_eq]
    exact lengyelVecField_equilibrium (by norm_num)
  rcases lengyel_hopf_witness with
    ⟨hlengyel_hopf_eq, hlengyel_hopf_tr, _, hlengyel_hopf_det_pos, hlengyel_hopf_trans⟩
  have hlengyel_hopf_vf : lengyelVecField (22 / 3) (3 / 2) (2, 10 / 3) = (0, 0) := by
    rw [← hlengyel_hopf_eq]
    exact lengyelVecField_equilibrium (by norm_num)
  have hlengyel :
      (0 < (5 : ℝ) ∧ 0 < (1 : ℝ)) ∧
        lengyelEquilibrium 5 1 = (1, 2) ∧
        lengyelVecField 5 1 (1, 2) = (0, 0) ∧
        (0 < (22 / 3 : ℝ) ∧ 0 < (3 / 2 : ℝ)) ∧
        lengyelEquilibrium (22 / 3) (3 / 2) = (2, 10 / 3) ∧
        lengyelVecField (22 / 3) (3 / 2) (2, 10 / 3) = (0, 0) ∧
        (lengyelJacobianMatrix (22 / 3) (3 / 2)).trace = 0 ∧
        0 < (lengyelJacobianMatrix (22 / 3) (3 / 2)).det ∧
        deriv (fun r' ↦ (lengyelJacobianMatrix r' (3 / 2)).trace) (22 / 3) ≠ 0 :=
    ⟨⟨by norm_num, by norm_num⟩, hlengyel_eq, hlengyel_vf,
      ⟨by norm_num, by norm_num⟩, hlengyel_hopf_eq, hlengyel_hopf_vf,
      hlengyel_hopf_tr, hlengyel_hopf_det_pos, hlengyel_hopf_trans⟩
  have hgas :
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (ultradiscreteHopfStep (-1)) Set.univ (-1, -1) := by
    simpa [fixedPtII_apply] using
      isDiscreteGloballyAsymptoticallyStable_fixedPtII_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)
  rcases excitability_suprathreshold_witness.1 with
    ⟨h0, h1, h1x, _, _, _, _, _, _, h6⟩
  have hsubcrit :
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
          (ultradiscreteHopfStep (-1)) Set.univ (-1, -1) ∧
        (-10, 5) ∈ regionII₂ ∧
        ultradiscreteHopfOrbit (-1) (-10, 5) 1 = (5, -1) ∧
        0 < (ultradiscreteHopfOrbit (-1) (-10, 5) 1).1 ∧
        ultradiscreteHopfOrbit (-1) (-10, 5) 6 = (-1, -1) :=
    ⟨hgas, h0, h1, h1x, h6⟩
  have hunit := limitCycles_unit_witnesses
  have hconj1 :
      ∀ p : ℝ × ℝ,
        yNegEquiv (lengyelUltradiscreteStep 0 1 (yNegEquiv p)) =
          ultradiscreteHopfStep 1 p := by
    intro p
    rw [lengyelUltradiscreteStep_conj 1 p, ← ultradiscreteHopfStep_apply 1 p]
  have hsupercrit :
      Function.IsFixedPt (ultradiscreteHopfStep 1) (1, -1) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable (ultradiscreteHopfStep 1) (1, -1) ∧
        (∀ i : Fin 7, Function.minimalPeriod (ultradiscreteHopfStep 1) (cycleCPt 1 i) = 7) ∧
        (∀ i : Fin 7, Function.minimalPeriod (ultradiscreteHopfStep 1) (cycleCsPt 1 i) = 7) ∧
        Disjoint (cycleCSet 1) (cycleCsSet 1) ∧
        (∀ p : ℝ × ℝ,
          yNegEquiv (lengyelUltradiscreteStep 0 1 (yNegEquiv p)) =
            ultradiscreteHopfStep 1 p) ∧
        (∀ i : Fin 7,
          Function.minimalPeriod (lengyelUltradiscreteStep 0 1) (lengyelCycleCPt 1 i) = 7) ∧
        (∀ i : Fin 7,
          Function.minimalPeriod (lengyelUltradiscreteStep 0 1) (lengyelCycleCsPt 1 i) = 7) ∧
        (∀ i : Fin 7,
          0 < ((lengyelCycleCPt 1 i).1 - 1) * ((lengyelCycleCPt 1 (i + 1)).2 - 1) -
            ((lengyelCycleCPt 1 i).2 - 1) * ((lengyelCycleCPt 1 (i + 1)).1 - 1)) ∧
        (∀ i : Fin 7,
          0 < ((lengyelCycleCsPt 1 i).1 - 1) * ((lengyelCycleCsPt 1 (i + 1)).2 - 1) -
            ((lengyelCycleCsPt 1 i).2 - 1) * ((lengyelCycleCsPt 1 (i + 1)).1 - 1)) ∧
        ¬ Dynamics.IsDiscreteLyapunovStable (lengyelUltradiscreteStep 0 1) (1, 1) :=
    ⟨hunit.1, hunit.2.1,
      minimalPeriod_cycleCPt zero_lt_one,
      minimalPeriod_cycleCsPt zero_lt_one,
      disjoint_cycleCSet_cycleCsSet zero_lt_one,
      hconj1,
      minimalPeriod_lengyelCycleCPt zero_lt_one,
      minimalPeriod_lengyelCycleCsPt zero_lt_one,
      lengyelCycleCPt_counterclockwise zero_lt_one,
      lengyelCycleCsPt_counterclockwise zero_lt_one,
      not_isDiscreteLyapunovStable_lengyel_of_pos zero_lt_one⟩
  exact ⟨hselkov, hlengyel, hsubcrit, hsupercrit⟩

end NonVacuityWitness

end Papers.arxiv_2103_16777

end
