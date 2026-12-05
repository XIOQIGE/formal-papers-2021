module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Yuan Huang, Richard Kueng, John
   Preskill, "Efficient estimation of Pauli observables by derandomization", arXiv:2103.07510,
   https://arxiv.org/abs/2103.07510, DOI: https://doi.org/10.1103/PhysRevLett.127.030503.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07510.Randomized

import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derandomization Algorithm, Conditional Expectation Formula, and Theorem 2

This module formalizes Section 4 (`\label{sec:derandom}`), Appendix B.2 (derivation of Eq. (6)),
and Appendix C (modified and weighted cost functions) of Huang, Kueng, and Preskill,
*Efficient estimation of Pauli observables by derandomization* (`arXiv:2103.07510`).

## Main definitions

* `Papers.«arxiv-2103.07510».updateCell`: assign a single Pauli basis `W ∈ {X, Y, Z}` at
  measurement `m`, qubit `k`.
* `Papers.«arxiv-2103.07510».matchesPrefix`: agreement of a measurement array `P` with a
  partially assigned array `P₀` on all cells before `(m, k)` in lexicographic order.
* `Papers.«arxiv-2103.07510».condProtocolDist` and
  `Papers.«arxiv-2103.07510».condExpConfBound`: uniform conditional distribution and exact
  conditional expectation `𝔼_P[Conf_ε(O; P) | P^#]`.
* `Papers.«arxiv-2103.07510».condExpFormula`: closed-form conditional expectation formula
  (Section 4, Eq. (6), `\label{eq:formula}`).
* `Papers.«arxiv-2103.07510».argminBasis`, `Papers.«arxiv-2103.07510».derandomize`:
  Algorithm 1 (`\label{alg:derandomization-main}`).
* `Papers.«arxiv-2103.07510».modifiedPotential`, `Papers.«arxiv-2103.07510».modifiedCost`,
  `Papers.«arxiv-2103.07510».weightedCost`: Appendix C cost functions `V(o_ℓ, P^#)`,
  `C(P^#)`, and `C_α(P^#)` (Eq. (752)–(780)).

## Main results

* `Papers.«arxiv-2103.07510».condExpConfBound_eq_formula`: exact derivation of Eq. (6)
  (Appendix B.2, Eq. (664)–(681)).
* `Papers.«arxiv-2103.07510».min_condExpFormula_le_prev`: single-step monotonicity of the
  conditional expectation update rule (Eq. (7)–(8), `\label{eq:update}`).
* `Papers.«arxiv-2103.07510».derandomization_promise`: Theorem 2 (`\label{thm:performance}`),
  `Conf_ε(O; derandomize O M ε) ≤ 𝔼_P[Conf_ε(O; P)]`.
* `Papers.«arxiv-2103.07510».modifiedCost_eq_confBound_complete`: at completion of all `M`
  measurements, `C(P^#) = Conf_{√η}(O; P^#)` (Appendix C, line 773).
-/

public section

namespace Papers.arxiv_2103_07510

open Finset Cslib.Probability.PMF
open scoped BigOperators

/-! ### Cell updates and prefix matching -/

/-- Update measurement `m`, qubit `k` of a measurement schedule `P` to Pauli basis `W`. -/
def updateCell {n M : ℕ} (P : Fin M → PauliMeasurement n) (m : Fin M) (k : Fin n)
    (W : PauliBasis) : Fin M → PauliMeasurement n :=
  Function.update P m (Function.update (P m) k W)

@[simp]
theorem updateCell_apply_same {n M : ℕ} (P : Fin M → PauliMeasurement n) (m : Fin M) (k : Fin n)
    (W : PauliBasis) :
    updateCell P m k W m k = W := by
  simp [updateCell]

theorem updateCell_apply_of_ne_row {n M : ℕ} (P : Fin M → PauliMeasurement n) {m m' : Fin M}
    (hm : m' ≠ m) (k : Fin n) (W : PauliBasis) :
    updateCell P m k W m' = P m' := by
  simp [updateCell, hm]

theorem updateCell_apply_of_ne_col {n M : ℕ} (P : Fin M → PauliMeasurement n) (m : Fin M)
    {k k' : Fin n} (hk : k' ≠ k) (W : PauliBasis) :
    updateCell P m k W m k' = P m k' := by
  simp [updateCell, hk]

theorem updateCell_idem {n M : ℕ} (P : Fin M → PauliMeasurement n) (m : Fin M) (k : Fin n)
    (W₁ W₂ : PauliBasis) :
    updateCell (updateCell P m k W₁) m k W₂ = updateCell P m k W₂ := by
  ext m' k'
  by_cases hm : m' = m
  · subst hm
    by_cases hk : k' = k
    · subst hk; simp
    · simp [updateCell_apply_of_ne_col _ _ hk]
  · simp [updateCell_apply_of_ne_row _ hm]

theorem updateCell_self {n M : ℕ} (P : Fin M → PauliMeasurement n) (m : Fin M) (k : Fin n) :
    updateCell P m k (P m k) = P := by
  ext m' k'
  by_cases hm : m' = m
  · subst hm
    by_cases hk : k' = k
    · subst hk; simp
    · simp [updateCell_apply_of_ne_col _ _ hk]
  · simp [updateCell_apply_of_ne_row _ hm]

/-- `matchesPrefix m k P₀ P` states that `P` agrees with `P₀` on all measurements `m' < m` and on
qubits `j < k` of measurement `m`. -/
@[expose]
def matchesPrefix {n M : ℕ} (m k : ℕ) (P₀ P : Fin M → PauliMeasurement n) : Prop :=
  (∀ m' : Fin M, m'.val < m → P m' = P₀ m') ∧
    (∀ m' : Fin M, m'.val = m → ∀ j : Fin n, j.val < k → P m' j = P₀ m' j)

instance instDecidableMatchesPrefix {n M : ℕ} (m k : ℕ) (P₀ P : Fin M → PauliMeasurement n) :
    Decidable (matchesPrefix m k P₀ P) :=
  inferInstanceAs (Decidable ((∀ m' : Fin M, m'.val < m → P m' = P₀ m') ∧
    (∀ m' : Fin M, m'.val = m → ∀ j : Fin n, j.val < k → P m' j = P₀ m' j)))

theorem matchesPrefix_refl {n M : ℕ} (m k : ℕ) (P₀ : Fin M → PauliMeasurement n) :
    matchesPrefix m k P₀ P₀ :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

theorem matchesPrefix_zero_zero {n M : ℕ} (P₀ P : Fin M → PauliMeasurement n) :
    matchesPrefix 0 0 P₀ P :=
  ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩

theorem matchesPrefix_M_zero_iff {n M : ℕ} (P₀ P : Fin M → PauliMeasurement n) :
    matchesPrefix M 0 P₀ P ↔ P = P₀ := by
  constructor
  · intro ⟨h1, _⟩
    exact funext fun m' ↦ h1 m' m'.isLt
  · rintro rfl
    exact matchesPrefix_refl M 0 P

theorem matchesPrefix_row_end_iff {n M : ℕ} (m : ℕ) (P₀ P : Fin M → PauliMeasurement n) :
    matchesPrefix m n P₀ P ↔ matchesPrefix (m + 1) 0 P₀ P := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun m' hm' ↦ ?_, fun _ _ _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | heq
    · exact h1 m' hlt
    · exact funext fun j ↦ h2 m' heq j j.isLt
  · intro ⟨h1, _⟩
    exact ⟨fun m' hm' ↦ h1 m' (Nat.lt_succ_of_lt hm'),
      fun m' hm' j _ ↦ congrFun (h1 m' (by omega)) j⟩

theorem matchesPrefix_step_iff {n M : ℕ} (m : Fin M) (k : Fin n) (W : PauliBasis)
    (P₀ P : Fin M → PauliMeasurement n) :
    matchesPrefix m.val (k.val + 1) (updateCell P₀ m k W) P ↔
      matchesPrefix m.val k.val P₀ P ∧ P m k = W := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨⟨fun m' hm' ↦ ?_, fun m' hm' j hj ↦ ?_⟩, ?_⟩
    · have hne : m' ≠ m := fun h ↦ by omega
      simpa [updateCell_apply_of_ne_row P₀ hne] using h1 m' hm'
    · have hm_eq : m' = m := Fin.ext hm'
      subst hm_eq
      have hne : j ≠ k := fun h ↦ by omega
      simpa [updateCell_apply_of_ne_col P₀ m' hne] using h2 m' rfl j (Nat.lt_succ_of_lt hj)
    · simpa [updateCell_apply_same] using h2 m rfl k (Nat.lt_succ_self k.val)
  · rintro ⟨⟨h1, h2⟩, hW⟩
    refine ⟨fun m' hm' ↦ ?_, fun m' hm' j hj ↦ ?_⟩
    · have hne : m' ≠ m := fun h ↦ by omega
      rw [updateCell_apply_of_ne_row P₀ hne]
      exact h1 m' hm'
    · have hm_eq : m' = m := Fin.ext hm'
      subst hm_eq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hne : j ≠ k := fun h ↦ by omega
        rw [updateCell_apply_of_ne_col P₀ m' hne]
        exact h2 m' rfl j hlt
      · have hj_eq : j = k := Fin.ext heq
        subst hj_eq
        rw [updateCell_apply_same]
        exact hW

/-! ### Conditional distribution and true conditional expectation -/

/-- Set of measurement schedules matching `P₀` on the prefix before `(m, k)`. -/
def prefixFiber {n M : ℕ} (m k : ℕ) (P₀ : Fin M → PauliMeasurement n) :
    Finset (Fin M → PauliMeasurement n) :=
  Finset.univ.filter fun P ↦ matchesPrefix m k P₀ P

theorem mem_prefixFiber {n M : ℕ} {m k : ℕ} {P₀ P : Fin M → PauliMeasurement n} :
    P ∈ prefixFiber m k P₀ ↔ matchesPrefix m k P₀ P := by
  simp [prefixFiber]

theorem prefixFiber_nonempty {n M : ℕ} (m k : ℕ) (P₀ : Fin M → PauliMeasurement n) :
    (prefixFiber m k P₀).Nonempty :=
  ⟨P₀, mem_prefixFiber.mpr (matchesPrefix_refl m k P₀)⟩

/-- Conditional distribution of `M` uniformly random $n$-qubit Pauli measurements given the
already assigned prefix `P₀` up to `(m, k)`. -/
noncomputable def condProtocolDist {n M : ℕ} (m k : ℕ) (P₀ : Fin M → PauliMeasurement n) :
    PMF (Fin M → PauliMeasurement n) :=
  (uniformProtocolDist n M).filter {P | matchesPrefix m k P₀ P}
    ⟨P₀, matchesPrefix_refl m k P₀, mem_support_uniformProtocolDist n M P₀⟩

/-- The conditional distribution `condProtocolDist m k P₀` is uniform on `prefixFiber m k P₀`. -/
theorem condProtocolDist_toReal {n M : ℕ} (m k : ℕ) (P₀ P : Fin M → PauliMeasurement n) :
    (condProtocolDist m k P₀ P).toReal =
      if matchesPrefix m k P₀ P then ((prefixFiber m k P₀).card : ℝ)⁻¹ else 0 := by
  rw [condProtocolDist, filter_apply_toReal]
  have hev : ((uniformProtocolDist n M).toOuterMeasure {Q | matchesPrefix m k P₀ Q}).toReal =
      ((prefixFiber m k P₀).card : ℝ) * (((3 : ℝ) ^ n)⁻¹) ^ M := by
    rw [toOuterMeasure_apply_toReal]
    calc
      _ = ∑ Q ∈ prefixFiber m k P₀, (((3 : ℝ) ^ n)⁻¹) ^ M := by
            rw [prefixFiber, Finset.sum_filter]
            refine Finset.sum_congr rfl fun Q _ ↦ ?_
            by_cases hQ : matchesPrefix m k P₀ Q <;> simp [hQ, uniformProtocolDist_toReal]
      _ = ((prefixFiber m k P₀).card : ℝ) * (((3 : ℝ) ^ n)⁻¹) ^ M := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hpos_pow : (0 : ℝ) < (((3 : ℝ) ^ n)⁻¹) ^ M := by positivity
  by_cases hP : matchesPrefix m k P₀ P
  · simp only [Set.mem_ofPred_eq, hP, ite_true, uniformProtocolDist_toReal, hev]
    field_simp
  · simp [hP]

/-- Exact conditional expectation `𝔼_P[Conf_ε(O; P) | P^#]` of the confidence bound given the
already assigned prefix `P₀` up to `(m, k)`. -/
noncomputable def condExpConfBound {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (m k : ℕ) (P₀ : Fin M → PauliMeasurement n) : ℝ :=
  ∑ P : Fin M → PauliMeasurement n, (condProtocolDist m k P₀ P).toReal * confBound ε O P

theorem condExpConfBound_eq_avg_fiber {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (m k : ℕ) (P₀ : Fin M → PauliMeasurement n) :
    condExpConfBound ε O m k P₀ =
      (∑ P ∈ prefixFiber m k P₀, confBound ε O P) / ((prefixFiber m k P₀).card : ℝ) := by
  have hsum : ∑ P ∈ prefixFiber m k P₀, confBound ε O P =
      ∑ P : Fin M → PauliMeasurement n, if matchesPrefix m k P₀ P then confBound ε O P else 0 := by
    rw [prefixFiber, Finset.sum_filter]
  rw [condExpConfBound, hsum, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [condProtocolDist_toReal]
  by_cases hP : matchesPrefix m k P₀ P <;> simp [hP]

theorem condExpConfBound_zero_zero {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (P₀ : Fin M → PauliMeasurement n) :
    condExpConfBound ε O 0 0 P₀ = expectedConfBound ε O M := by
  rw [condExpConfBound, expectedConfBound_eq_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  congr 1
  rw [condProtocolDist_toReal, uniformProtocolDist_toReal]
  have hfib : prefixFiber 0 0 P₀ = Finset.univ := by
    ext Q
    simp [mem_prefixFiber, matchesPrefix_zero_zero]
  simp [matchesPrefix_zero_zero, hfib, inv_pow]

theorem condExpConfBound_M_zero {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (P₀ : Fin M → PauliMeasurement n) :
    condExpConfBound ε O M 0 P₀ = confBound ε O P₀ := by
  rw [condExpConfBound_eq_avg_fiber]
  have hfib : prefixFiber M 0 P₀ = {P₀} := by
    ext Q
    simp [mem_prefixFiber, matchesPrefix_M_zero_iff]
  simp [hfib]

theorem condExpConfBound_row_end {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (m : ℕ) (P₀ : Fin M → PauliMeasurement n) :
    condExpConfBound ε O m n P₀ = condExpConfBound ε O (m + 1) 0 P₀ := by
  have hfib : prefixFiber m n P₀ = prefixFiber (m + 1) 0 P₀ := by
    ext Q
    simp [mem_prefixFiber, matchesPrefix_row_end_iff]
  rw [condExpConfBound_eq_avg_fiber, condExpConfBound_eq_avg_fiber, hfib]

/-- Tower property for a single qubit step `(m, k) → (m, k + 1)` (Eq. (7)):
the conditional expectation at `(m, k)` equals the uniform average over `W ∈ {X, Y, Z}` of
the conditional expectations after assigning `P[k, m] = W`. -/
theorem condExpConfBound_step_avg {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (m : Fin M) (k : Fin n) (P₀ : Fin M → PauliMeasurement n) :
    (∑ W : PauliBasis, condExpConfBound ε O m.val (k.val + 1) (updateCell P₀ m k W)) / 3 =
      condExpConfBound ε O m.val k.val P₀ := by
  let subFib (W : PauliBasis) : Finset (Fin M → PauliMeasurement n) :=
    prefixFiber m.val (k.val + 1) (updateCell P₀ m k W)
  have hcard_eq : ∀ W : PauliBasis, (subFib W).card = (subFib .X).card := by
    intro W
    refine Finset.card_bij (fun P _ ↦ updateCell P m k .X) ?_ ?_ ?_
    · intro P hP
      simp only [subFib, mem_prefixFiber, matchesPrefix_step_iff] at hP ⊢
      refine ⟨⟨fun m' hm' ↦ ?_, fun m' hm' j hj ↦ ?_⟩, updateCell_apply_same P m k .X⟩
      · have hne : m' ≠ m := fun h ↦ by omega
        rw [updateCell_apply_of_ne_row P hne]
        exact hP.1.1 m' hm'
      · have hm_eq : m' = m := Fin.ext hm'
        subst hm_eq
        have hne : j ≠ k := fun h ↦ by omega
        rw [updateCell_apply_of_ne_col P m' hne]
        exact hP.1.2 m' rfl j hj
    · intro P₁ hP₁ P₂ hP₂ heq
      simp only [subFib, mem_prefixFiber, matchesPrefix_step_iff] at hP₁ hP₂
      calc P₁ = updateCell (updateCell P₁ m k .X) m k W := by
            rw [updateCell_idem, ← hP₁.2, updateCell_self]
        _ = updateCell (updateCell P₂ m k .X) m k W := by rw [heq]
        _ = P₂ := by rw [updateCell_idem, ← hP₂.2, updateCell_self]
    · intro Q hQ
      refine ⟨updateCell Q m k W, ?_, ?_⟩
      · simp only [subFib, mem_prefixFiber, matchesPrefix_step_iff] at hQ ⊢
        refine ⟨⟨fun m' hm' ↦ ?_, fun m' hm' j hj ↦ ?_⟩, updateCell_apply_same Q m k W⟩
        · have hne : m' ≠ m := fun h ↦ by omega
          rw [updateCell_apply_of_ne_row Q hne]
          exact hQ.1.1 m' hm'
        · have hm_eq : m' = m := Fin.ext hm'
          subst hm_eq
          have hne : j ≠ k := fun h ↦ by omega
          rw [updateCell_apply_of_ne_col Q m' hne]
          exact hQ.1.2 m' rfl j hj
      · simp only [subFib, mem_prefixFiber, matchesPrefix_step_iff] at hQ
        rw [updateCell_idem, ← hQ.2, updateCell_self]
  have hpart : prefixFiber m.val k.val P₀ = Finset.univ.biUnion subFib := by
    ext P
    simp only [mem_prefixFiber, Finset.mem_biUnion, Finset.mem_univ, true_and, subFib,
      matchesPrefix_step_iff]
    exact ⟨fun h ↦ ⟨P m k, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset PauliBasis) subFib := by
    intro W₁ _ W₂ _ hne
    change Disjoint (subFib W₁) (subFib W₂)
    rw [Finset.disjoint_left]
    intro P hP₁ hP₂
    simp only [subFib, mem_prefixFiber, matchesPrefix_step_iff] at hP₁ hP₂
    exact hne (hP₁.2.symm.trans hP₂.2)
  have hsum_union :
      ∑ P ∈ prefixFiber m.val k.val P₀, confBound ε O P =
        ∑ W : PauliBasis, ∑ P ∈ subFib W, confBound ε O P := by
    rw [hpart, Finset.sum_biUnion hdisj]
  have hcard_union : (prefixFiber m.val k.val P₀).card = 3 * (subFib .X).card := by
    rw [hpart, Finset.card_biUnion hdisj]
    simp only [hcard_eq, Finset.sum_const, Finset.card_univ, PauliBasis.card, smul_eq_mul]
  have hc_pos : (0 : ℝ) < ((subFib .X).card : ℝ) :=
    Nat.cast_pos.mpr (prefixFiber_nonempty m.val (k.val + 1) (updateCell P₀ m k .X)).card_pos
  simp_rw [condExpConfBound_eq_avg_fiber]
  change (∑ W : PauliBasis, (∑ P ∈ subFib W, confBound ε O P) / ((subFib W).card : ℝ)) / 3 = _
  simp_rw [hcard_eq, ← Finset.sum_div, ← hsum_union, hcard_union, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

/-! ### Closed-form conditional expectation formula (Eq. (6), Appendix B.2) -/

/-- Number of hits among the first `m` completed measurements `0, …, m - 1`. -/
def prefixHittingCount {n M : ℕ} (o : PauliObservable n) (m : ℕ)
    (P : Fin M → PauliMeasurement n) : ℕ :=
  (Finset.univ.filter fun m' : Fin M ↦ m'.val < m ∧ o.hits (P m')).card

theorem prefixHittingCount_eq_card_filter {n M : ℕ} (o : PauliObservable n) (m : ℕ)
    (P : Fin M → PauliMeasurement n) :
    prefixHittingCount o m P =
      (Finset.univ.filter fun m' : Fin M ↦ m'.val < m ∧ o.hits (P m')).card := by
  rfl

theorem prefixHittingCount_zero {n M : ℕ} (o : PauliObservable n)
    (P : Fin M → PauliMeasurement n) :
    prefixHittingCount o 0 P = 0 := by
  simp [prefixHittingCount]

theorem prefixHittingCount_M {n M : ℕ} (o : PauliObservable n)
    (P : Fin M → PauliMeasurement n) :
    prefixHittingCount o M P = hittingCount o P := by
  rw [prefixHittingCount, hittingCount_eq_card_filter]
  congr 1
  ext m'
  simp

theorem prefixHittingCount_succ {n M : ℕ} (o : PauliObservable n) (m : Fin M)
    (P : Fin M → PauliMeasurement n) :
    (prefixHittingCount o (m.val + 1) P : ℝ) =
      (prefixHittingCount o m.val P : ℝ) + o.hitIndicator (P m) := by
  let S := Finset.univ.filter fun m' : Fin M ↦ m'.val < m.val ∧ o.hits (P m')
  have hm_not : m ∉ S := by
    simp [S]
  by_cases hm : o.hits (P m)
  · rw [PauliObservable.hitIndicator_of_hits hm, prefixHittingCount, prefixHittingCount]
    have heq : (Finset.univ.filter fun m' : Fin M ↦ m'.val < m.val + 1 ∧ o.hits (P m')) =
        insert m S := by
      ext m'
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hlt, hhit⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inr ⟨hlt', hhit⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt', hhit⟩)
        · exact ⟨Nat.lt_succ_self _, hm⟩
        · exact ⟨Nat.lt_succ_of_lt hlt', hhit⟩
    rw [heq, Finset.card_insert_of_notMem hm_not, Nat.cast_add, Nat.cast_one]
  · rw [PauliObservable.hitIndicator_of_not_hits hm, add_zero, prefixHittingCount,
      prefixHittingCount]
    congr 2
    ext m'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hlt, hhit⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact ⟨hlt', hhit⟩
      · exact absurd (Fin.ext heq ▸ hhit) hm
    · intro ⟨hlt', hhit⟩
      exact ⟨Nat.lt_succ_of_lt hlt', hhit⟩

theorem prefixHittingCount_updateCell {n M : ℕ} (o : PauliObservable n) (m : Fin M) (k : Fin n)
    (W : PauliBasis) (P : Fin M → PauliMeasurement n) :
    prefixHittingCount o m.val (updateCell P m k W) = prefixHittingCount o m.val P := by
  rw [prefixHittingCount, prefixHittingCount]
  congr 1
  ext m'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro ⟨hlt, hhit⟩
  · have hne : m' ≠ m := fun h ↦ by omega
    exact ⟨hlt, by rwa [updateCell_apply_of_ne_row P hne] at hhit⟩
  · have hne : m' ≠ m := fun h ↦ by omega
    rw [updateCell_apply_of_ne_row P hne]
    exact ⟨hlt, hhit⟩

/-- Compatibility on the first `k` qubits `0, …, k - 1` of a single Pauli measurement `p`. -/
@[expose]
def prefixHits {n : ℕ} (o : PauliObservable n) (k : ℕ) (p : PauliMeasurement n) : Prop :=
  ∀ j : Fin n, j.val < k → (o j).hits (p j)

instance instDecidablePrefixHits {n : ℕ} (o : PauliObservable n) (k : ℕ) (p : PauliMeasurement n) :
    Decidable (prefixHits o k p) :=
  Fintype.decidableForallFintype

/-- Real indicator `∏_{j=0}^{k-1} 1{o[j] ⊳ p[j]}` of prefix compatibility on qubits `< k`. -/
def prefixHitIndicator {n : ℕ} (o : PauliObservable n) (k : ℕ) (p : PauliMeasurement n) : ℝ :=
  if prefixHits o k p then 1 else 0

theorem prefixHitIndicator_of_hits {n : ℕ} {o : PauliObservable n} {k : ℕ}
    {p : PauliMeasurement n} (h : prefixHits o k p) :
    prefixHitIndicator o k p = 1 := by
  simp [prefixHitIndicator, h]

theorem prefixHitIndicator_of_not_hits {n : ℕ} {o : PauliObservable n} {k : ℕ}
    {p : PauliMeasurement n} (h : ¬ prefixHits o k p) :
    prefixHitIndicator o k p = 0 := by
  simp [prefixHitIndicator, h]

@[simp]
theorem prefixHitIndicator_zero {n : ℕ} (o : PauliObservable n) (p : PauliMeasurement n) :
    prefixHitIndicator o 0 p = 1 := by
  have h : prefixHits o 0 p := fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
  simp [prefixHitIndicator, h]

@[simp]
theorem prefixHitIndicator_n {n : ℕ} (o : PauliObservable n) (p : PauliMeasurement n) :
    prefixHitIndicator o n p = o.hitIndicator p := by
  have hiff : prefixHits o n p ↔ o.hits p :=
    ⟨fun h j ↦ h j j.isLt, fun h j _ ↦ h j⟩
  by_cases hp : o.hits p
  · simp [prefixHitIndicator, hiff.mpr hp, hp]
  · simp [prefixHitIndicator, mt hiff.mp hp, hp]

theorem prefixHitIndicator_succ_update {n : ℕ} (o : PauliObservable n) (k : Fin n)
    (W : PauliBasis) (p : PauliMeasurement n) :
    prefixHitIndicator o (k.val + 1) (Function.update p k W) =
      prefixHitIndicator o k.val p * (o k).hitIndicator W := by
  have hiff : prefixHits o (k.val + 1) (Function.update p k W) ↔
      prefixHits o k.val p ∧ (o k).hits W := by
    constructor
    · intro h
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have hne : j ≠ k := fun heq ↦ by omega
        simpa [Function.update_of_ne hne] using h j (Nat.lt_succ_of_lt hj)
      · simpa [Function.update_self] using h k (Nat.lt_succ_self k.val)
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hne : j ≠ k := fun h ↦ by omega
        rw [Function.update_of_ne hne]
        exact h1 j hlt
      · have hj_eq : j = k := Fin.ext heq
        subst hj_eq
        rw [Function.update_self]
        exact h2
  by_cases h1 : prefixHits o k.val p <;> by_cases h2 : (o k).hits W <;>
    simp [prefixHitIndicator, hiff, h1, h2]

theorem prefixHitIndicator_eq_prod {n : ℕ} (o : PauliObservable n) (k : ℕ)
    (p : PauliMeasurement n) :
    prefixHitIndicator o k p =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), (o j).hitIndicator (p j) := by
  by_cases h : prefixHits o k p
  · simp only [prefixHitIndicator, h, ite_true]
    symm
    exact Finset.prod_eq_one fun j hj ↦
      SinglePauli.hitIndicator_of_hits (h j (Finset.mem_filter.mp hj).2)
  · simp only [prefixHitIndicator, h, ite_false]
    simp only [prefixHits, not_forall] at h
    obtain ⟨j₀, hj₀, hnh⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩)
      (SinglePauli.hitIndicator_of_not_hits hnh)

/-- Closed-form conditional expectation formula (Section 4, Eq. (6), `\label{eq:formula}`):
given `m` completed measurements `0, …, m - 1` and `k` assigned qubits `0, …, k - 1` of
measurement `m`, computes `𝔼_P[Conf_ε(O; P) | P^#]` in `O(L)` arithmetic operations. -/
noncomputable def condExpFormula {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (m : Fin M) (k : ℕ) (P₀ : Fin M → PauliMeasurement n) : ℝ :=
  ∑ l : Fin L,
    Real.exp (-(ε ^ 2 / 2) * (prefixHittingCount (O l) m.val P₀ : ℝ)) *
      (1 - nuParam ε * prefixHitIndicator (O l) k (P₀ m) *
        ((3 : ℝ) ^ (O l).suffixWeight k)⁻¹) *
      (1 - nuParam ε / (3 : ℝ) ^ (O l).weight) ^ (M - 1 - m.val)

theorem condExpFormula_eq {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (m : Fin M) (k : ℕ) (P₀ : Fin M → PauliMeasurement n) :
    condExpFormula ε O m k P₀ =
      ∑ l : Fin L,
        Real.exp (-(ε ^ 2 / 2) * (prefixHittingCount (O l) m.val P₀ : ℝ)) *
          (1 - nuParam ε * prefixHitIndicator (O l) k (P₀ m) *
            ((3 : ℝ) ^ (O l).suffixWeight k)⁻¹) *
          (1 - nuParam ε / (3 : ℝ) ^ (O l).weight) ^ (M - 1 - m.val) := by
  rfl

/-- Unified closed-form expression extending `condExpFormula` to the terminal boundary `m = M`. -/
noncomputable def condExpAt {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (m k : ℕ) (P₀ : Fin M → PauliMeasurement n) : ℝ :=
  if hm : m < M then condExpFormula ε O ⟨m, hm⟩ k P₀ else confBound ε O P₀

theorem condExpAt_of_lt {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (m : Fin M) (k : ℕ) (P₀ : Fin M → PauliMeasurement n) :
    condExpAt ε O m.val k P₀ = condExpFormula ε O m k P₀ := by
  simp [condExpAt, m.isLt]

theorem condExpAt_M {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (k : ℕ) (P₀ : Fin M → PauliMeasurement n) :
    condExpAt ε O M k P₀ = confBound ε O P₀ := by
  simp [condExpAt]

/-- Single-step averaging identity for the closed-form formula (Eq. (7)):
`(1/3) ∑_{W ∈ {X,Y,Z}} condExpFormula ε O m (k + 1) (updateCell P₀ m k W) =
  condExpFormula ε O m k P₀`. -/
theorem avg_condExpFormula_step {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (m : Fin M) (k : Fin n) (P₀ : Fin M → PauliMeasurement n) :
    (∑ W : PauliBasis, condExpFormula ε O m (k.val + 1) (updateCell P₀ m k W)) / 3 =
      condExpFormula ε O m k.val P₀ := by
  simp only [condExpFormula]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpref : ∀ W : PauliBasis,
      prefixHittingCount (O l) m.val (updateCell P₀ m k W) =
        prefixHittingCount (O l) m.val P₀ :=
    fun W ↦ prefixHittingCount_updateCell (O l) m k W P₀
  have hcur : ∀ W : PauliBasis,
      prefixHitIndicator (O l) (k.val + 1) (updateCell P₀ m k W m) =
        prefixHitIndicator (O l) k.val (P₀ m) * (O l k).hitIndicator W := fun W ↦ by
    simpa [updateCell] using prefixHitIndicator_succ_update (O l) k W (P₀ m)
  simp_rw [hpref, hcur]
  set A : ℝ := Real.exp (-(ε ^ 2 / 2) * (prefixHittingCount (O l) m.val P₀ : ℝ))
  set B : ℝ := (1 - nuParam ε / (3 : ℝ) ^ (O l).weight) ^ (M - 1 - m.val)
  have hfactor :
      ∑ W : PauliBasis,
          A * (1 - nuParam ε * (prefixHitIndicator (O l) k.val (P₀ m) * (O l k).hitIndicator W) *
            ((3 : ℝ) ^ (O l).suffixWeight (k.val + 1))⁻¹) * B =
        A * (∑ W : PauliBasis,
          (1 - nuParam ε * prefixHitIndicator (O l) k.val (P₀ m) * (O l k).hitIndicator W *
            ((3 : ℝ) ^ (O l).suffixWeight (k.val + 1))⁻¹)) * B := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun W _ ↦ by ring
  rw [hfactor]
  have hmid :
      (∑ W : PauliBasis,
          (1 - nuParam ε * prefixHitIndicator (O l) k.val (P₀ m) * (O l k).hitIndicator W *
            ((3 : ℝ) ^ (O l).suffixWeight (k.val + 1))⁻¹)) / 3 =
        1 - nuParam ε * prefixHitIndicator (O l) k.val (P₀ m) *
          ((3 : ℝ) ^ (O l).suffixWeight k.val)⁻¹ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, PauliBasis.card, nsmul_eq_mul,
      mul_one]
    have hsum_w :
        ∑ W : PauliBasis,
            nuParam ε * prefixHitIndicator (O l) k.val (P₀ m) * (O l k).hitIndicator W *
              ((3 : ℝ) ^ (O l).suffixWeight (k.val + 1))⁻¹ =
          nuParam ε * prefixHitIndicator (O l) k.val (P₀ m) *
            (∑ W : PauliBasis, (O l k).hitIndicator W) *
              ((3 : ℝ) ^ (O l).suffixWeight (k.val + 1))⁻¹ := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hsum_w, sub_div, Nat.cast_ofNat, div_self (by norm_num : (3 : ℝ) ≠ 0)]
    have hstep := (O l).three_inv_pow_suffixWeight_step k
    have hrew :
        nuParam ε * prefixHitIndicator (O l) k.val (P₀ m) *
            (∑ W : PauliBasis, (O l k).hitIndicator W) *
              ((3 : ℝ) ^ (O l).suffixWeight (k.val + 1))⁻¹ / 3 =
          nuParam ε * prefixHitIndicator (O l) k.val (P₀ m) *
            ((∑ W : PauliBasis, (O l k).hitIndicator W) / 3 *
              ((3 : ℝ) ^ (O l).suffixWeight (k.val + 1))⁻¹) := by
      ring
    rw [hrew, hstep]
  calc
    A * (∑ W : PauliBasis,
          (1 - nuParam ε * prefixHitIndicator (O l) k.val (P₀ m) * (O l k).hitIndicator W *
            ((3 : ℝ) ^ (O l).suffixWeight (k.val + 1))⁻¹)) * B / 3
      = A * ((∑ W : PauliBasis,
          (1 - nuParam ε * prefixHitIndicator (O l) k.val (P₀ m) * (O l k).hitIndicator W *
            ((3 : ℝ) ^ (O l).suffixWeight (k.val + 1))⁻¹)) / 3) * B := by ring
    _ = A * (1 - nuParam ε * prefixHitIndicator (O l) k.val (P₀ m) *
          ((3 : ℝ) ^ (O l).suffixWeight k.val)⁻¹) * B := by rw [hmid]

/-- Row-completion rollover identity for `condExpAt`: completing qubit `n` of measurement `m`
yields the same formula value as starting qubit `0` of measurement `m + 1`. -/
theorem condExpAt_row_end {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (m : Fin M) (P₀ : Fin M → PauliMeasurement n) :
    condExpAt ε O m.val n P₀ = condExpAt ε O (m.val + 1) 0 P₀ := by
  rw [condExpAt_of_lt]
  have hmerge : ∀ l : Fin L,
      Real.exp (-(ε ^ 2 / 2) * (prefixHittingCount (O l) m.val P₀ : ℝ)) *
          (1 - nuParam ε * prefixHitIndicator (O l) n (P₀ m) *
            ((3 : ℝ) ^ (O l).suffixWeight n)⁻¹) =
        Real.exp (-(ε ^ 2 / 2) * (prefixHittingCount (O l) (m.val + 1) P₀ : ℝ)) := by
    intro l
    rw [prefixHitIndicator_n, PauliObservable.suffixWeight_self, pow_zero, inv_one, mul_one,
      ← exp_neg_half_sq_mul_hitIndicator, ← Real.exp_add, prefixHittingCount_succ, mul_add]
  by_cases hlt : m.val + 1 < M
  · simp only [condExpAt, hlt, dite_true, condExpFormula]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hmerge l, prefixHitIndicator_zero, mul_one, PauliObservable.suffixWeight_zero,
      ← div_eq_mul_inv, mul_assoc, ← pow_succ']
    congr 2
    omega
  · simp only [condExpAt, hlt, dite_false]
    rw [confBound_eq_sum_exp, condExpFormula]
    have hm_last : m.val + 1 = M := by omega
    have hzero : M - 1 - m.val = 0 := by omega
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hmerge l, hzero, pow_zero, mul_one, hm_last, prefixHittingCount_M]

/-- Exact equality between the true conditional expectation `condExpConfBound` and `condExpAt`
for all `m ≤ M` and `k ≤ n` (with `k = 0` when `m = M`). -/
theorem condExpConfBound_eq_condExpAt {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n) :
    ∀ (r : ℕ) (m : ℕ) (_hm : m + r = M),
      (∀ (P₀ : Fin M → PauliMeasurement n),
        condExpConfBound ε O m 0 P₀ = condExpAt ε O m 0 P₀) ∧
      (∀ (_hlt : m < M) (k : ℕ) (_hk : k ≤ n) (P₀ : Fin M → PauliMeasurement n),
        condExpConfBound ε O m k P₀ = condExpAt ε O m k P₀) := by
  intro r
  induction r with
  | zero =>
    intro m hm
    have hmM : m = M := by omega
    subst hmM
    exact ⟨fun P₀ ↦ by rw [condExpConfBound_M_zero, condExpAt_M],
      fun hlt ↦ absurd hlt (Nat.lt_irrefl _)⟩
  | succ r ih =>
    intro m hm
    have hlt : m < M := by omega
    have hih := (ih (m + 1) (by omega)).1
    have hrow : ∀ (s : ℕ) (k : ℕ) (_hk : k + s = n) (P₀ : Fin M → PauliMeasurement n),
        condExpConfBound ε O m k P₀ = condExpAt ε O m k P₀ := by
      intro s
      induction s with
      | zero =>
        intro k hk P₀
        have hkn : k = n := by omega
        subst hkn
        rw [condExpConfBound_row_end, hih P₀, ← condExpAt_row_end ε O ⟨m, hlt⟩ P₀]
      | succ s' ihs =>
        intro k hk P₀
        have hk_lt : k < n := by omega
        rw [← condExpConfBound_step_avg ε O ⟨m, hlt⟩ ⟨k, hk_lt⟩ P₀, condExpAt_of_lt ε O ⟨m, hlt⟩,
          ← avg_condExpFormula_step ε O ⟨m, hlt⟩ ⟨k, hk_lt⟩ P₀]
        congr 1
        refine Finset.sum_congr rfl fun W _ ↦ ?_
        rw [ihs (k + 1) (by omega), condExpAt_of_lt ε O ⟨m, hlt⟩]
    exact ⟨fun P₀ ↦ hrow n 0 (zero_add n) P₀,
      fun _ k hk P₀ ↦ hrow (n - k) k (by omega) P₀⟩

/-- **Derivation of Eq. (6)** (Section 4, `\label{eq:formula}`; Appendix B.2, Eq. (664)–(681)):
for every `m < M`, `k ≤ n`, and partial assignment `P₀`, the true conditional expectation
`𝔼_P[Conf_ε(O; P) | P^#]` equals the closed-form expression `condExpFormula ε O m k P₀`. -/
theorem condExpConfBound_eq_formula {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (m : Fin M) {k : ℕ} (hk : k ≤ n) (P₀ : Fin M → PauliMeasurement n) :
    condExpConfBound ε O m.val k P₀ = condExpFormula ε O m k P₀ := by
  have h := (condExpConfBound_eq_condExpAt ε O (M - m.val) m.val (by omega)).2 m.isLt k hk P₀
  rwa [condExpAt_of_lt] at h

/-! ### Algorithm 1 (Derandomization) and Theorem 2 (Derandomization promise) -/

/-- Deterministic minimizer over `{X, Y, Z}` (ties broken in the order `X`, then `Y`, then `Z`).
Note that when `f(Y) = f(Z) < f(X)`, this picks `Y`, matching Appendix A.2. -/
noncomputable def argminBasis (f : PauliBasis → ℝ) : PauliBasis :=
  if f .X ≤ f .Y ∧ f .X ≤ f .Z then .X
  else if f .Y ≤ f .Z then .Y
  else .Z

theorem argminBasis_le (f : PauliBasis → ℝ) (W : PauliBasis) :
    f (argminBasis f) ≤ f W := by
  unfold argminBasis
  split_ifs with hX hY
  · cases W <;> first | exact le_rfl | exact hX.1 | exact hX.2
  · have hYX : f .Y ≤ f .X := by
      by_contra hlt
      push Not at hlt
      exact hX ⟨hlt.le, hlt.le.trans hY⟩
    cases W <;> first | exact le_rfl | exact hYX | exact hY
  · push Not at hY
    have hZX : f .Z ≤ f .X := by
      by_contra hlt
      push Not at hlt
      exact hX ⟨(hlt.trans hY).le, hlt.le⟩
    cases W <;> first | exact le_rfl | exact hZX | exact hY.le

theorem argminBasis_eq_Y {f : PauliBasis → ℝ} (hYX : f .Y < f .X) (hYZ : f .Y ≤ f .Z) :
    argminBasis f = .Y := by
  unfold argminBasis
  have hnotX : ¬ (f .X ≤ f .Y ∧ f .X ≤ f .Z) := fun h ↦ not_le.mpr hYX h.1
  simp [hnotX, hYZ]

theorem argminBasis_eq_Z {f : PauliBasis → ℝ} (hZX : f .Z < f .X) (hZY : f .Z < f .Y) :
    argminBasis f = .Z := by
  unfold argminBasis
  have hnotX : ¬ (f .X ≤ f .Y ∧ f .X ≤ f .Z) := fun h ↦ not_le.mpr hZX h.2
  have hnotY : ¬ f .Y ≤ f .Z := not_le.mpr hZY
  simp [hnotX, hnotY]

/-- Any minimizer `W*` of `f : PauliBasis → ℝ` has value at most the uniform average
`(∑ W, f W) / 3`. -/
theorem min_le_avg_basis (f : PauliBasis → ℝ) {W₀ : PauliBasis} (hW₀ : ∀ W, f W₀ ≤ f W) :
    f W₀ ≤ (∑ W : PauliBasis, f W) / 3 := by
  rw [PauliBasis.sum_univ]
  linarith [hW₀ .X, hW₀ .Y, hW₀ .Z]

/-- **Single-step monotonicity (Eq. (7)–(8), `\label{eq:update}`)**:
choosing a minimizer `W*` of `f(W) = 𝔼_P[Conf_ε(O; P) | P^#, P[k, m] = W]` never increases the
conditional expectation. -/
theorem min_condExpFormula_le_prev {n L M : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (m : Fin M) (k : Fin n) (P₀ : Fin M → PauliMeasurement n) {W₀ : PauliBasis}
    (hW₀ : ∀ W : PauliBasis,
      condExpFormula ε O m (k.val + 1) (updateCell P₀ m k W₀) ≤
        condExpFormula ε O m (k.val + 1) (updateCell P₀ m k W)) :
    condExpFormula ε O m (k.val + 1) (updateCell P₀ m k W₀) ≤
      condExpFormula ε O m k.val P₀ := by
  rw [← avg_condExpFormula_step ε O m k P₀]
  exact min_le_avg_basis (fun W ↦ condExpFormula ε O m (k.val + 1) (updateCell P₀ m k W)) hW₀

/-- One inner-loop step of Algorithm 1: assign cell `(m, k)` to the Pauli basis minimizing the
conditional expectation Eq. (6). -/
noncomputable def derandomizeStep {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    (m : Fin M) (k : Fin n) (P : Fin M → PauliMeasurement n) :
    Fin M → PauliMeasurement n :=
  updateCell P m k (argminBasis fun W ↦ condExpFormula ε O m (k.val + 1) (updateCell P m k W))

/-- Inner loop of Algorithm 1 over qubits `0, …, k - 1` of measurement `m`. -/
noncomputable def derandomizeRowAux {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    (m : Fin M) : (k : ℕ) → k ≤ n → (Fin M → PauliMeasurement n) → (Fin M → PauliMeasurement n)
  | 0, _, P => P
  | k + 1, hk, P =>
    derandomizeStep O ε m ⟨k, hk⟩ (derandomizeRowAux O ε m k (Nat.le_of_succ_le hk) P)

/-- Outer loop of Algorithm 1 over measurements `0, …, m - 1`. -/
noncomputable def derandomizeAux {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ) :
    (m : ℕ) → m ≤ M → (Fin M → PauliMeasurement n) → (Fin M → PauliMeasurement n)
  | 0, _, P => P
  | m + 1, hm, P =>
    derandomizeRowAux O ε ⟨m, hm⟩ n le_rfl (derandomizeAux O ε m (Nat.le_of_succ_le hm) P)

/-- **Algorithm 1 (Derandomization)** (`\label{alg:derandomization-main}`, Section 4,
lines 314–347): given `L` $n$-qubit Pauli observables `O`, measurement budget `M`, and accuracy
parameter `ε`, iteratively traverses `m = 1, …, M` and `k = 1, …, n`, assigning each single-qubit
measurement basis to minimize the conditional expectation Eq. (6). -/
noncomputable def derandomize {n L : ℕ} (O : Fin L → PauliObservable n) (M : ℕ) (ε : ℝ) :
    Fin M → PauliMeasurement n :=
  derandomizeAux O ε M le_rfl (fun _ _ ↦ .X)

theorem derandomize_eq {n L : ℕ} (O : Fin L → PauliObservable n) (M : ℕ) (ε : ℝ) :
    derandomize O M ε = derandomizeAux O ε M le_rfl (fun _ _ ↦ .X) := by
  rfl

theorem derandomizeAux_zero {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    (P : Fin M → PauliMeasurement n) :
    derandomizeAux O ε 0 (Nat.zero_le M) P = P := by
  rfl

theorem derandomizeAux_succ {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    {m : ℕ} (hm : m + 1 ≤ M) (P : Fin M → PauliMeasurement n) :
    derandomizeAux O ε (m + 1) hm P =
      derandomizeRowAux O ε ⟨m, hm⟩ n le_rfl (derandomizeAux O ε m (Nat.le_of_succ_le hm) P) := by
  rfl

theorem derandomizeRowAux_zero {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    (m : Fin M) (P : Fin M → PauliMeasurement n) :
    derandomizeRowAux O ε m 0 (Nat.zero_le n) P = P := by
  rfl

theorem derandomizeRowAux_succ {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    (m : Fin M) {k : ℕ} (hk : k + 1 ≤ n) (P : Fin M → PauliMeasurement n) :
    derandomizeRowAux O ε m (k + 1) hk P =
      derandomizeStep O ε m ⟨k, hk⟩ (derandomizeRowAux O ε m k (Nat.le_of_succ_le hk) P) := by
  rfl

theorem derandomizeStep_eq {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    (m : Fin M) (k : Fin n) (P : Fin M → PauliMeasurement n) :
    derandomizeStep O ε m k P =
      updateCell P m k
        (argminBasis fun W ↦ condExpFormula ε O m (k.val + 1) (updateCell P m k W)) := by
  rfl

theorem derandomizeRowAux_le {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ) (m : Fin M)
    (P : Fin M → PauliMeasurement n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      condExpFormula ε O m k (derandomizeRowAux O ε m k hk P) ≤ condExpFormula ε O m 0 P
  | 0, _ => le_rfl
  | k + 1, hk => by
    have ih := derandomizeRowAux_le O ε m P k (Nat.le_of_succ_le hk)
    have hstep := min_condExpFormula_le_prev ε O m ⟨k, hk⟩
      (derandomizeRowAux O ε m k (Nat.le_of_succ_le hk) P)
      (argminBasis_le fun W ↦
        condExpFormula ε O m (k + 1)
          (updateCell (derandomizeRowAux O ε m k (Nat.le_of_succ_le hk) P) m ⟨k, hk⟩ W))
    exact hstep.trans ih

theorem derandomizeAux_le {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    (P : Fin M → PauliMeasurement n) :
    ∀ (m : ℕ) (hm : m ≤ M),
      condExpAt ε O m 0 (derandomizeAux O ε m hm P) ≤ condExpAt ε O 0 0 P
  | 0, _ => le_rfl
  | m + 1, hm => by
    have ih := derandomizeAux_le O ε P m (Nat.le_of_succ_le hm)
    have hrow := derandomizeRowAux_le O ε ⟨m, hm⟩ (derandomizeAux O ε m (Nat.le_of_succ_le hm) P)
      n le_rfl
    have hroll := condExpAt_row_end ε O ⟨m, hm⟩
      (derandomizeRowAux O ε ⟨m, hm⟩ n le_rfl (derandomizeAux O ε m (Nat.le_of_succ_le hm) P))
    have hstart := condExpAt_of_lt ε O ⟨m, hm⟩ 0 (derandomizeAux O ε m (Nat.le_of_succ_le hm) P)
    have hend := condExpAt_of_lt ε O ⟨m, hm⟩ n
      (derandomizeRowAux O ε ⟨m, hm⟩ n le_rfl (derandomizeAux O ε m (Nat.le_of_succ_le hm) P))
    rw [derandomizeAux_succ]
    linarith

/-- **Theorem 2 (Derandomization promise)** (`\label{thm:performance}`, Section 4,
lines 393–399): Algorithm 1 is guaranteed to output deterministic Pauli measurements
`P^# = derandomize O M ε` with confidence bound no larger than the expected confidence bound
of `M` uniformly random Pauli measurements:
`Conf_ε(O; P^#) ≤ 𝔼_P[Conf_ε(O; P)]`. -/
theorem derandomization_promise {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ) :
    confBound ε O (derandomize O M ε) ≤ expectedConfBound ε O M := by
  have hle := derandomizeAux_le O ε (fun _ _ ↦ .X) M le_rfl
  rw [condExpAt_M] at hle
  have h0 : condExpAt ε O 0 0 (fun _ _ ↦ .X : Fin M → PauliMeasurement n) =
      expectedConfBound ε O M := by
    rw [← (condExpConfBound_eq_condExpAt ε O M 0 (zero_add M)).1, condExpConfBound_zero_zero]
  simpa only [derandomize, h0] using hle

/-- **General tie-breaking Theorem 2**: ANY greedy protocol `P^#` that satisfies the
minimality condition `f(P^#[k, m]) ≤ f(W)` for all `W ∈ {X, Y, Z}` at every cell `(m, k)`
satisfies `Conf_ε(O; P^#) ≤ 𝔼_P[Conf_ε(O; P)]`. -/
theorem derandomization_promise_of_greedy {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    (P : Fin M → PauliMeasurement n)
    (hgreedy : ∀ (m : Fin M) (k : Fin n) (W : PauliBasis),
      condExpFormula ε O m (k.val + 1) P ≤
        condExpFormula ε O m (k.val + 1) (updateCell P m k W)) :
    confBound ε O P ≤ expectedConfBound ε O M := by
  have hrow : ∀ (m : Fin M) (k : ℕ) (_hk : k ≤ n),
      condExpFormula ε O m k P ≤ condExpFormula ε O m 0 P := by
    intro m k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k' ih =>
      intro hk
      have hstep := min_condExpFormula_le_prev ε O m ⟨k', hk⟩ P (W₀ := P m ⟨k', hk⟩) (fun W ↦ by
        simpa [updateCell_self] using hgreedy m ⟨k', hk⟩ W)
      rw [updateCell_self] at hstep
      exact hstep.trans (ih (Nat.le_of_succ_le hk))
  have houter : ∀ (m : ℕ) (_hm : m ≤ M), condExpAt ε O m 0 P ≤ condExpAt ε O 0 0 P := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m' ih =>
      intro hm
      have h1 := condExpAt_row_end ε O ⟨m', hm⟩ P
      have h2 := hrow ⟨m', hm⟩ n le_rfl
      rw [← h1, condExpAt_of_lt]
      exact h2.trans (by rw [← condExpAt_of_lt]; exact ih (Nat.le_of_succ_le hm))
  have hfinal := houter M le_rfl
  rw [condExpAt_M, ← (condExpConfBound_eq_condExpAt ε O M 0 (zero_add M)).1,
    condExpConfBound_zero_zero] at hfinal
  exact hfinal

/-! ### Prefix preservation helper lemmas for Algorithm 1 analysis (Appendix A) -/

theorem derandomizeStep_eq_of_ne_row {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    {m m' : Fin M} (hm : m' ≠ m) (k : Fin n) (P : Fin M → PauliMeasurement n) :
    derandomizeStep O ε m k P m' = P m' :=
  updateCell_apply_of_ne_row P hm k _

theorem derandomizeStep_eq_of_ne_col {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    (m : Fin M) {k k' : Fin n} (hk : k' ≠ k) (P : Fin M → PauliMeasurement n) :
    derandomizeStep O ε m k P m k' = P m k' :=
  updateCell_apply_of_ne_col P m hk _

theorem derandomizeRowAux_eq_of_ne_row {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    {m m' : Fin M} (hm : m' ≠ m) (P : Fin M → PauliMeasurement n) :
    ∀ (k : ℕ) (hk : k ≤ n), derandomizeRowAux O ε m k hk P m' = P m'
  | 0, _ => rfl
  | k + 1, hk => by
    rw [derandomizeRowAux, derandomizeStep_eq_of_ne_row O ε hm,
      derandomizeRowAux_eq_of_ne_row O ε hm P k (Nat.le_of_succ_le hk)]

theorem derandomizeRowAux_eq_of_lt {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    (m : Fin M) (P : Fin M → PauliMeasurement n) {j : Fin n} :
    ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n), j.val < k₁ → k₁ ≤ k₂ →
      derandomizeRowAux O ε m k₂ hk₂ P m j = derandomizeRowAux O ε m k₁ hk₁ P m j := by
  intro k₁ k₂ hk₁ hk₂ hj hle
  induction k₂ with
  | zero => omega
  | succ k₂' ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hne : j ≠ ⟨k₂', hk₂⟩ := fun h ↦ by
        have := congrArg Fin.val h
        dsimp at this
        omega
      rw [derandomizeRowAux, derandomizeStep_eq_of_ne_col O ε m hne]
      exact ih (Nat.le_of_succ_le hk₂) (by omega)

theorem derandomizeAux_eq_of_lt {n L M : ℕ} (O : Fin L → PauliObservable n) (ε : ℝ)
    (P : Fin M → PauliMeasurement n) {m₀ : Fin M} :
    ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ ≤ M) (hm₂ : m₂ ≤ M), m₀.val < m₁ → m₁ ≤ m₂ →
      derandomizeAux O ε m₂ hm₂ P m₀ = derandomizeAux O ε m₁ hm₁ P m₀ := by
  intro m₁ m₂ hm₁ hm₂ hm₀ hle
  induction m₂ with
  | zero => omega
  | succ m₂' ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hne : m₀ ≠ ⟨m₂', hm₂⟩ := fun h ↦ by
        have := congrArg Fin.val h
        dsimp at this
        omega
      rw [derandomizeAux, derandomizeRowAux_eq_of_ne_row O ε hne]
      exact ih (Nat.le_of_succ_le hm₂) (by omega)

/-! ### Appendix C: Modified and weighted cost functions (`\label{app:numerics}`) -/

/-- Single-observable modified potential `V(o, P^#)` from Appendix C (Eq. (754)–(757),
`\label{def:Vcost}`). -/
noncomputable def modifiedPotential {n M : ℕ} (η ν : ℝ) (o : PauliObservable n)
    (m : Fin M) (k : ℕ) (P₀ : Fin M → PauliMeasurement n) : ℝ :=
  (η / 2) * (prefixHittingCount o m.val P₀ : ℝ) -
    Real.log (1 - ν / (3 : ℝ) ^ o.suffixWeight k * prefixHitIndicator o k (P₀ m))

/-- Modified total cost function `C(P^#) = ∑_{ℓ=1}^L exp(-V(o_ℓ, P^#))` (Appendix C,
Eq. (752)), which removes the budget-dependent factor `(1 - ν 3^{-w(o_ℓ)})^{M-m}`. -/
noncomputable def modifiedCost {n L M : ℕ} (η ν : ℝ) (O : Fin L → PauliObservable n)
    (m : Fin M) (k : ℕ) (P₀ : Fin M → PauliMeasurement n) : ℝ :=
  ∑ l : Fin L, Real.exp (-modifiedPotential η ν (O l) m k P₀)

/-- Weighted cost function `C_α(P^#) = ∑_{ℓ=1}^L exp(-V(o_ℓ, P^#) / w_{o_ℓ})` (Appendix C,
Eq. (779)), where `w_{o_ℓ} = |α_ℓ| / max_p |α_p|`. -/
noncomputable def weightedCost {n L M : ℕ} [NeZero L] (η ν : ℝ) (O : Fin L → PauliObservable n)
    (α : Fin L → ℝ) (m : Fin M) (k : ℕ) (P₀ : Fin M → PauliMeasurement n) : ℝ :=
  let maxAlpha : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin L ↦ |α p|
  ∑ l : Fin L, Real.exp (-modifiedPotential η ν (O l) m k P₀ / (|α l| / maxAlpha))

/-- Exponential form of the modified potential (Appendix C, Eq. (752)–(757)): for `ν < 1`,
`exp(-V(o, P^#)) = exp(-η/2 * h_{<m}(o; P^#)) * (1 - ν / 3^{w_{¬k}(o)} * 1_{prefix})`. -/
theorem exp_neg_modifiedPotential_eq {n M : ℕ} {η ν : ℝ} (hν : ν < 1) (o : PauliObservable n)
    (m : Fin M) (k : ℕ) (P₀ : Fin M → PauliMeasurement n) :
    Real.exp (-modifiedPotential η ν o m k P₀) =
      Real.exp (-(η / 2) * (prefixHittingCount o m.val P₀ : ℝ)) *
        (1 - ν / (3 : ℝ) ^ o.suffixWeight k * prefixHitIndicator o k (P₀ m)) := by
  have hpos : 0 < 1 - ν / (3 : ℝ) ^ o.suffixWeight k * prefixHitIndicator o k (P₀ m) := by
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ o.suffixWeight k := one_le_pow₀ (by norm_num)
    by_cases hp : prefixHits o k (P₀ m)
    · simp only [prefixHitIndicator, hp, ite_true, mul_one]
      have hdiv : ν / (3 : ℝ) ^ o.suffixWeight k < 1 := by
        rw [div_lt_one (by positivity)]
        exact hν.trans_le h3
      linarith
    · simp [prefixHitIndicator, hp]
  rw [modifiedPotential, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hpos, mul_comm,
    neg_mul]

/-- At completion of all `M` measurements (`m = M - 1`, `k = n`) with `ν = 1 - exp(-η / 2)`,
the modified potential reduces to `(η / 2) * h(o; P^#)` (Appendix C, line 773). -/
theorem modifiedPotential_complete {n M : ℕ} (hM : 0 < M) (η : ℝ) (o : PauliObservable n)
    (P₀ : Fin M → PauliMeasurement n) :
    modifiedPotential η (1 - Real.exp (-(η / 2))) o ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ n P₀ =
      (η / 2) * (hittingCount o P₀ : ℝ) := by
  rw [modifiedPotential, PauliObservable.suffixWeight_self, pow_zero, div_one,
    prefixHitIndicator_n]
  have hm_succ : M - 1 + 1 = M := Nat.sub_add_cancel hM
  have hcnt := prefixHittingCount_succ o ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ P₀
  dsimp only at hcnt
  rw [hm_succ, prefixHittingCount_M] at hcnt
  by_cases hhit : o.hits (P₀ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)
  · rw [PauliObservable.hitIndicator_of_hits hhit] at hcnt ⊢
    rw [mul_one, sub_sub_cancel, Real.log_exp]
    dsimp only
    rw [hcnt]
    ring
  · rw [PauliObservable.hitIndicator_of_not_hits hhit] at hcnt ⊢
    rw [mul_zero, sub_zero, Real.log_one, sub_zero]
    dsimp only
    rw [hcnt]
    ring

/-- At completion of all `M` measurements (`m = M - 1`, `k = n`) with `η ≥ 0` and
`ν = 1 - exp(-η / 2)`, the modified cost function `C(P^#)` equals `Conf_{√η}(O; P^#)`
(Appendix C, lines 759 and 773). -/
theorem modifiedCost_eq_confBound_complete {n L M : ℕ} (hM : 0 < M) {η : ℝ} (hη : 0 ≤ η)
    (O : Fin L → PauliObservable n) (P₀ : Fin M → PauliMeasurement n) :
    modifiedCost η (1 - Real.exp (-(η / 2))) O ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ n P₀ =
      confBound (Real.sqrt η) O P₀ := by
  rw [modifiedCost, confBound_eq_sum_exp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [modifiedPotential_complete hM η (O l) P₀, Real.sq_sqrt hη, neg_mul]

end Papers.arxiv_2103_07510
