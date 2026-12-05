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

public import Papers.arxiv_2103_07510.Derandomization

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Illustrative Derandomization Examples (Appendix A) and Non-Vacuity Witnesses

This module formalizes all three analytical case studies in Appendix A of Huang, Kueng, and
Preskill, *Efficient estimation of Pauli observables by derandomization* (`arXiv:2103.07510`),
together with concrete entangled-state non-vacuity witnesses for all headline theorems:

## Main results

* **Appendix A.1 (Many local Pauli observables, lines 522–537)**:
  - `Papers.«arxiv-2103.07510».derandomized_confBound_le_half_delta`:
    `M ≥ 4 log(2L / δ) max_ℓ 3^{w(o_ℓ)} / ε²` ensures `Conf_ε(O; derandomize O M ε) ≤ δ / 2`.
  - `Papers.«arxiv-2103.07510».derandomized_many_local_observables`:
    the resulting deterministic measurements jointly estimate all `L` Pauli observables within
    additive error `ε` with probability at least `1 - δ`.
* **Appendix A.2 (Few global Pauli observables, lines 539–554)**:
  - `Papers.«arxiv-2103.07510».derandomize_two_global_strings`:
    for `o₁ = [Y, …, Y]` and `o₂ = [Z, …, Z]` on `n ≥ 1` qubits (`ε ≠ 0`), Algorithm 1
    outputs the alternating optimal schedule `[o₁, o₂, o₁, o₂, …]`.
  - `Papers.«arxiv-2103.07510».confBound_derandomize_two_global_strings`:
    exact confidence bound `exp(-ε²/2 * ⌈M/2⌉) + exp(-ε²/2 * ⌊M/2⌋)`, independent of `n`.
* **Appendix A.3 (Very many global Pauli observables non-example, lines 555–564)**:
  - `Papers.«arxiv-2103.07510».derandomize_imbalanced_ignores_first`:
    for `o₁ = [X, …, X]` and the `3^{n-1}` strings `[Z; õ]` (`n ≥ 2`, `0 < ε ≤ 1`,
    `M ≤ 3^{n-1} + 1`), Algorithm 1 assigns `Z` on qubit `0` in every measurement, giving
    `h(o₁; P^#) = 0`.
  - `Papers.«arxiv-2103.07510».derandomize_imbalanced_strictly_suboptimal`:
    at `M = 3^{n-1} + 1`, the greedy output has strictly larger confidence bound than the
    optimal protocol measuring every observable once.
* **Concrete non-vacuity witnesses**:
  - `Papers.«arxiv-2103.07510».isDensityMatrix_bellState` and
    `Papers.«arxiv-2103.07510».bellState_pauliExpectations`: the 2-qubit entangled Bell state
    `|Φ⁺⟩⟨Φ⁺|` with exact expectations `⟨XX⟩ = 1`, `⟨ZZ⟩ = 1`, `⟨XI⟩ = 0`.
  - `Papers.«arxiv-2103.07510».main_theorems_nonvacuous_bellState`: joint intended-domain
    inhabitation of Lemma 1, Theorem 1, Theorem 2, and Appendix A.1 on the Bell state.
-/

public section

namespace Papers.arxiv_2103_07510

open Finset Cslib.Quantum
open scoped BigOperators

/-! ### Appendix A.1: Many local Pauli observables (lines 522–537) -/

/-- **Appendix A.1 (Confidence bound for derandomized local Pauli observables)** (line 532):
combining Theorem 2 (`derandomization_promise`) with Eq. (5) (`expectedConfBound_le_half_delta`),
measurement budget `M ≥ 4 log(2L / δ) max_ℓ 3^{w(o_ℓ)} / ε²` guarantees that Algorithm 1 outputs
deterministic Pauli measurements `P^#` obeying `Conf_ε(O; P^#) ≤ δ / 2`. -/
theorem derandomized_confBound_le_half_delta {n L M : ℕ} (hL : 0 < L)
    (O : Fin L → PauliObservable n) {ε δ : ℝ} (hε0 : 0 < ε) (hε2 : ε ^ 2 ≤ 2) (hδ : 0 < δ)
    (hM : 4 * Real.log (2 * (L : ℝ) / δ) * (3 : ℝ) ^ maxWeight O / ε ^ 2 ≤ (M : ℝ)) :
    confBound ε O (derandomize O M ε) ≤ δ / 2 :=
  (derandomization_promise O ε).trans (expectedConfBound_le_half_delta hL O hε0 hε2 hδ hM)

/-- **Appendix A.1 (End-to-end estimation guarantee for derandomized measurements)** (line 532):
with `M ≥ 4 log(2L / δ) max_ℓ 3^{w(o_ℓ)} / ε²` (`0 < ε`, `ε² ≤ 2`, `0 < δ`, `0 < L`), the
deterministic Pauli measurements `P^# = derandomize O M ε` jointly estimate all `L` Pauli
expectation values `tr(O_{o_ℓ} ρ)` within additive error `ε` with probability at least `1 - δ`. -/
theorem derandomized_many_local_observables {n L M : ℕ} (hL : 0 < L) (ρ : QubitMatrix n)
    (hρ : IsDensityMatrix ρ) (O : Fin L → PauliObservable n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε2 : ε ^ 2 ≤ 2) (hδ : 0 < δ)
    (hM : 4 * Real.log (2 * (L : ℝ) / δ) * (3 : ℝ) ^ maxWeight O / ε ^ 2 ≤ (M : ℝ)) :
    1 - δ ≤ ((measurementDist ρ hρ (derandomize O M ε)).toOuterMeasure
      {Q | ∀ l : Fin L,
        |empiricalMean (O l) (derandomize O M ε) Q - pauliExpectation (O l) ρ| ≤ ε}).toReal :=
  confidence_bound_guarantee ρ hρ O (derandomize O M ε) hε0.le
    (derandomized_confBound_le_half_delta hL O hε0 hε2 hδ hM)

/-! ### Helper lemmas for full-weight Pauli strings -/

private theorem suffixWeight_of_fullWeight {n : ℕ} {o : PauliObservable n}
    (hfull : ∀ j : Fin n, o j ≠ .I) : ∀ (k : ℕ), k ≤ n → o.suffixWeight k = n - k := by
  have hrev : ∀ (r k : ℕ), k + r = n → o.suffixWeight k = r := by
    intro r
    induction r with
    | zero =>
      intro k hk
      have hkn : k = n := by omega
      subst hkn
      exact o.suffixWeight_self
    | succ r' ih =>
      intro k hk
      have hlt : k < n := by omega
      rw [o.suffixWeight_eq_succ ⟨k, hlt⟩, ih (k + 1) (by omega)]
      simp [hfull ⟨k, hlt⟩]
  intro k hk
  exact hrev (n - k) k (by omega)

private theorem weight_of_fullWeight {n : ℕ} {o : PauliObservable n}
    (hfull : ∀ j : Fin n, o j ≠ .I) : o.weight = n := by
  rw [← o.suffixWeight_zero]
  simpa using suffixWeight_of_fullWeight hfull 0 (Nat.zero_le n)

private theorem one_sub_nu_div_three_pow_pos (ε : ℝ) (w : ℕ) :
    0 < 1 - nuParam ε / (3 : ℝ) ^ w := by
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ w := by positivity
  have h3_ge : (1 : ℝ) ≤ (3 : ℝ) ^ w := one_le_pow₀ (by norm_num)
  have hdiv : nuParam ε / (3 : ℝ) ^ w < 1 := by
    rw [div_lt_one h3_pos]
    exact (nuParam_lt_one ε).trans_le h3_ge
  linarith

private theorem updateCell_row_eq {n M : ℕ} (P : Fin M → PauliMeasurement n) (m : Fin M)
    (k : Fin n) (W : PauliBasis) :
    updateCell P m k W m = Function.update (P m) k W := by
  ext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [updateCell_apply_of_ne_col P m hj, Function.update_of_ne hj]

/-! ### Appendix A.2: Few global Pauli observables (lines 539–554) -/

/-- The two global Pauli observables `o₁ = [Y, …, Y]` and `o₂ = [Z, …, Z]` of Appendix A.2. -/
def twoGlobalObservables (n : ℕ) : Fin 2 → PauliObservable n :=
  ![fun _ ↦ .Y, fun _ ↦ .Z]

private theorem twoGlobal_row_Y {n M : ℕ} (hn : 0 < n) {ε : ℝ} (hε : ε ≠ 0) (m : Fin M)
    (P : Fin M → PauliMeasurement n)
    (heq : prefixHittingCount (twoGlobalObservables n 0) m.val P =
      prefixHittingCount (twoGlobalObservables n 1) m.val P) :
    derandomizeRowAux (twoGlobalObservables n) ε m n le_rfl P m = fun _ ↦ .Y := by
  set O := twoGlobalObservables n
  have hfull0 : ∀ j : Fin n, O 0 j ≠ .I := fun _ ↦ by simp [O, twoGlobalObservables]
  have hfull1 : ∀ j : Fin n, O 1 j ≠ .I := fun _ ↦ by simp [O, twoGlobalObservables]
  have hw0 : (O 0).weight = n := weight_of_fullWeight hfull0
  have hw1 : (O 1).weight = n := weight_of_fullWeight hfull1
  have hnu : 0 < nuParam ε := nuParam_pos hε
  have hfut : 0 < (1 - nuParam ε / (3 : ℝ) ^ n) ^ (M - 1 - m.val) :=
    pow_pos (one_sub_nu_div_three_pow_pos ε n) _
  have hinv : ∀ (k : ℕ) (hk : k ≤ n) (j : Fin n), j.val < k →
      derandomizeRowAux O ε m k hk P m j = .Y := by
    intro k
    induction k with
    | zero => intro _ _ hj; exact absurd hj (Nat.not_lt_zero _)
    | succ k' ih =>
      intro hk
      set Q := derandomizeRowAux O ε m k' (Nat.le_of_succ_le hk) P
      have hQ_pref : ∀ j : Fin n, j.val < k' → Q m j = .Y :=
        fun j hj ↦ ih (Nat.le_of_succ_le hk) j hj
      have hQ_rows : ∀ m' : Fin M, m' ≠ m → Q m' = P m' := fun m' hm' ↦
        derandomizeRowAux_eq_of_ne_row O ε hm' P k' (Nat.le_of_succ_le hk)
      have hcnt_eq : prefixHittingCount (O 0) m.val Q = prefixHittingCount (O 1) m.val Q := by
        have hkeep : ∀ l : Fin 2,
            prefixHittingCount (O l) m.val Q = prefixHittingCount (O l) m.val P := by
          intro l
          rw [prefixHittingCount_eq_card_filter, prefixHittingCount_eq_card_filter]
          congr 1
          ext m'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro ⟨hlt, hhit⟩
          · have hne : m' ≠ m := fun h ↦ by omega
            exact ⟨hlt, by rwa [hQ_rows m' hne] at hhit⟩
          · have hne : m' ≠ m := fun h ↦ by omega
            exact ⟨hlt, by rwa [hQ_rows m' hne]⟩
        rw [hkeep 0, hkeep 1, heq]
      have hstep_Y :
          argminBasis (fun W ↦ condExpFormula ε O m (k' + 1) (updateCell Q m ⟨k', hk⟩ W)) = .Y := by
        let f : PauliBasis → ℝ :=
          fun W ↦ condExpFormula ε O m (k' + 1) (updateCell Q m ⟨k', hk⟩ W)
        have hC_pos : 0 < Real.exp (-(ε ^ 2 / 2) * (prefixHittingCount (O 0) m.val Q : ℝ)) *
            (1 - nuParam ε / (3 : ℝ) ^ n) ^ (M - 1 - m.val) :=
          mul_pos (Real.exp_pos _) hfut
        have hstep_pos : 0 < nuParam ε * ((3 : ℝ) ^ (n - (k' + 1)))⁻¹ := by positivity
        have hf_eval : ∀ W : PauliBasis,
            f W = Real.exp (-(ε ^ 2 / 2) * (prefixHittingCount (O 0) m.val Q : ℝ)) *
              (1 - nuParam ε / (3 : ℝ) ^ n) ^ (M - 1 - m.val) *
              ((1 - nuParam ε * prefixHitIndicator (O 0) (k' + 1) (updateCell Q m ⟨k', hk⟩ W m) *
                  ((3 : ℝ) ^ (n - (k' + 1)))⁻¹) +
                (1 - nuParam ε * prefixHitIndicator (O 1) (k' + 1) (updateCell Q m ⟨k', hk⟩ W m) *
                  ((3 : ℝ) ^ (n - (k' + 1)))⁻¹)) := by
          intro W
          simp only [f, condExpFormula_eq, Fin.sum_univ_two, prefixHittingCount_updateCell,
            hcnt_eq, hw0, hw1, suffixWeight_of_fullWeight hfull0 (k' + 1) hk,
            suffixWeight_of_fullWeight hfull1 (k' + 1) hk]
          ring
        have hp0 : ∀ W : PauliBasis,
            prefixHitIndicator (O 0) (k' + 1) (updateCell Q m ⟨k', hk⟩ W m) =
              if W = .Y then 1 else 0 := by
          intro W
          have hpre : prefixHits (O 0) k' (Q m) := by
            intro j hj
            rw [hQ_pref j hj]
            simp [O, twoGlobalObservables]
          rw [updateCell_row_eq, prefixHitIndicator_succ_update (O 0) ⟨k', hk⟩ W (Q m),
            prefixHitIndicator_of_hits hpre, one_mul]
          cases W <;> simp [O, twoGlobalObservables]
        rcases Nat.eq_zero_or_pos k' with rfl | hk'pos
        · have hp1 : ∀ W : PauliBasis,
              prefixHitIndicator (O 1) (0 + 1) (updateCell Q m ⟨0, hk⟩ W m) =
                if W = .Z then 1 else 0 := by
            intro W
            rw [updateCell_row_eq, prefixHitIndicator_succ_update (O 1) ⟨0, hk⟩ W (Q m),
              prefixHitIndicator_zero, one_mul]
            cases W <;> simp [O, twoGlobalObservables]
          apply argminBasis_eq_Y (f := f)
          · rw [hf_eval .Y, hf_eval .X, hp0 .Y, hp0 .X, hp1 .Y, hp1 .X]
            simp only [reduceCtorEq, ite_true, ite_false]
            nlinarith
          · rw [hf_eval .Y, hf_eval .Z, hp0 .Y, hp0 .Z, hp1 .Y, hp1 .Z]
            simp only [reduceCtorEq, ite_true, ite_false]
            linarith
        · have hp1 : ∀ W : PauliBasis,
              prefixHitIndicator (O 1) (k' + 1) (updateCell Q m ⟨k', hk⟩ W m) = 0 := by
            intro W
            apply prefixHitIndicator_of_not_hits
            intro hhit
            have h0 := hhit ⟨0, hn⟩ (Nat.zero_lt_succ k')
            have hne0 : (⟨0, hn⟩ : Fin n) ≠ ⟨k', hk⟩ :=
              Fin.ne_of_val_ne (show (0 : ℕ) ≠ k' from hk'pos.ne)
            rw [updateCell_apply_of_ne_col Q m hne0, hQ_pref ⟨0, hn⟩ hk'pos] at h0
            simp [O, twoGlobalObservables] at h0
          apply argminBasis_eq_Y (f := f)
          · rw [hf_eval .Y, hf_eval .X, hp0 .Y, hp0 .X, hp1 .Y, hp1 .X]
            simp only [reduceCtorEq, ite_true, ite_false]
            nlinarith
          · rw [hf_eval .Y, hf_eval .Z, hp0 .Y, hp0 .Z, hp1 .Y, hp1 .Z]
            simp only [reduceCtorEq, ite_true, ite_false]
            nlinarith
      intro j hj
      rw [derandomizeRowAux_succ, derandomizeStep_eq, hstep_Y]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq_j
      · have hne : j ≠ ⟨k', hk⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [updateCell_apply_of_ne_col Q m hne]
        exact hQ_pref j hlt
      · have hjeq : j = ⟨k', hk⟩ := Fin.ext heq_j
        rw [hjeq]
        exact updateCell_apply_same Q m ⟨k', hk⟩ .Y
  exact funext fun j ↦ hinv n le_rfl j j.isLt

private theorem twoGlobal_row_Z {n M : ℕ} (hn : 0 < n) {ε : ℝ} (hε : ε ≠ 0) (m : Fin M)
    (P : Fin M → PauliMeasurement n)
    (hdiff : prefixHittingCount (twoGlobalObservables n 0) m.val P =
      prefixHittingCount (twoGlobalObservables n 1) m.val P + 1) :
    derandomizeRowAux (twoGlobalObservables n) ε m n le_rfl P m = fun _ ↦ .Z := by
  set O := twoGlobalObservables n
  have hfull0 : ∀ j : Fin n, O 0 j ≠ .I := fun _ ↦ by simp [O, twoGlobalObservables]
  have hfull1 : ∀ j : Fin n, O 1 j ≠ .I := fun _ ↦ by simp [O, twoGlobalObservables]
  have hw0 : (O 0).weight = n := weight_of_fullWeight hfull0
  have hw1 : (O 1).weight = n := weight_of_fullWeight hfull1
  have hnu : 0 < nuParam ε := nuParam_pos hε
  have hfut : 0 < (1 - nuParam ε / (3 : ℝ) ^ n) ^ (M - 1 - m.val) :=
    pow_pos (one_sub_nu_div_three_pow_pos ε n) _
  have hinv : ∀ (k : ℕ) (hk : k ≤ n) (j : Fin n), j.val < k →
      derandomizeRowAux O ε m k hk P m j = .Z := by
    intro k
    induction k with
    | zero => intro _ _ hj; exact absurd hj (Nat.not_lt_zero _)
    | succ k' ih =>
      intro hk
      set Q := derandomizeRowAux O ε m k' (Nat.le_of_succ_le hk) P
      have hQ_pref : ∀ j : Fin n, j.val < k' → Q m j = .Z :=
        fun j hj ↦ ih (Nat.le_of_succ_le hk) j hj
      have hQ_rows : ∀ m' : Fin M, m' ≠ m → Q m' = P m' := fun m' hm' ↦
        derandomizeRowAux_eq_of_ne_row O ε hm' P k' (Nat.le_of_succ_le hk)
      have hcnt_diff :
          prefixHittingCount (O 0) m.val Q = prefixHittingCount (O 1) m.val Q + 1 := by
        have hkeep : ∀ l : Fin 2,
            prefixHittingCount (O l) m.val Q = prefixHittingCount (O l) m.val P := by
          intro l
          rw [prefixHittingCount_eq_card_filter, prefixHittingCount_eq_card_filter]
          congr 1
          ext m'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro ⟨hlt, hhit⟩
          · have hne : m' ≠ m := fun h ↦ by omega
            exact ⟨hlt, by rwa [hQ_rows m' hne] at hhit⟩
          · have hne : m' ≠ m := fun h ↦ by omega
            exact ⟨hlt, by rwa [hQ_rows m' hne]⟩
        rw [hkeep 0, hkeep 1, hdiff]
      have hstep_Z :
          argminBasis (fun W ↦ condExpFormula ε O m (k' + 1) (updateCell Q m ⟨k', hk⟩ W)) = .Z := by
        let f : PauliBasis → ℝ :=
          fun W ↦ condExpFormula ε O m (k' + 1) (updateCell Q m ⟨k', hk⟩ W)
        set C0 : ℝ := Real.exp (-(ε ^ 2 / 2) * (prefixHittingCount (O 0) m.val Q : ℝ)) *
          (1 - nuParam ε / (3 : ℝ) ^ n) ^ (M - 1 - m.val)
        set C1 : ℝ := Real.exp (-(ε ^ 2 / 2) * (prefixHittingCount (O 1) m.val Q : ℝ)) *
          (1 - nuParam ε / (3 : ℝ) ^ n) ^ (M - 1 - m.val)
        have hC0_pos : 0 < C0 := mul_pos (Real.exp_pos _) hfut
        have hC1_pos : 0 < C1 := mul_pos (Real.exp_pos _) hfut
        have hC0_lt_C1 : C0 < C1 := by
          have hexp_lt :
              Real.exp (-(ε ^ 2 / 2) * (prefixHittingCount (O 0) m.val Q : ℝ)) <
                Real.exp (-(ε ^ 2 / 2) * (prefixHittingCount (O 1) m.val Q : ℝ)) := by
            rw [Real.exp_lt_exp, hcnt_diff, Nat.cast_add, Nat.cast_one]
            have hsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
            linarith
          exact mul_lt_mul_of_pos_right hexp_lt hfut
        have hstep_pos : 0 < nuParam ε * ((3 : ℝ) ^ (n - (k' + 1)))⁻¹ := by positivity
        have hf_eval : ∀ W : PauliBasis,
            f W = C0 * (1 - nuParam ε *
                prefixHitIndicator (O 0) (k' + 1) (updateCell Q m ⟨k', hk⟩ W m) *
                ((3 : ℝ) ^ (n - (k' + 1)))⁻¹) +
              C1 * (1 - nuParam ε *
                prefixHitIndicator (O 1) (k' + 1) (updateCell Q m ⟨k', hk⟩ W m) *
                ((3 : ℝ) ^ (n - (k' + 1)))⁻¹) := by
          intro W
          simp only [f, condExpFormula_eq, Fin.sum_univ_two, prefixHittingCount_updateCell,
            hw0, hw1, suffixWeight_of_fullWeight hfull0 (k' + 1) hk,
            suffixWeight_of_fullWeight hfull1 (k' + 1) hk, C0, C1]
          ring
        have hp1 : ∀ W : PauliBasis,
            prefixHitIndicator (O 1) (k' + 1) (updateCell Q m ⟨k', hk⟩ W m) =
              if W = .Z then 1 else 0 := by
          intro W
          have hpre : prefixHits (O 1) k' (Q m) := by
            intro j hj
            rw [hQ_pref j hj]
            simp [O, twoGlobalObservables]
          rw [updateCell_row_eq, prefixHitIndicator_succ_update (O 1) ⟨k', hk⟩ W (Q m),
            prefixHitIndicator_of_hits hpre, one_mul]
          cases W <;> simp [O, twoGlobalObservables]
        rcases Nat.eq_zero_or_pos k' with rfl | hk'pos
        · have hp0 : ∀ W : PauliBasis,
              prefixHitIndicator (O 0) (0 + 1) (updateCell Q m ⟨0, hk⟩ W m) =
                if W = .Y then 1 else 0 := by
            intro W
            rw [updateCell_row_eq, prefixHitIndicator_succ_update (O 0) ⟨0, hk⟩ W (Q m),
              prefixHitIndicator_zero, one_mul]
            cases W <;> simp [O, twoGlobalObservables]
          apply argminBasis_eq_Z (f := f)
          · rw [hf_eval .Z, hf_eval .X, hp0 .Z, hp0 .X, hp1 .Z, hp1 .X]
            simp only [reduceCtorEq, ite_true, ite_false]
            nlinarith
          · rw [hf_eval .Z, hf_eval .Y, hp0 .Z, hp0 .Y, hp1 .Z, hp1 .Y]
            simp only [reduceCtorEq, ite_true, ite_false]
            nlinarith
        · have hp0 : ∀ W : PauliBasis,
              prefixHitIndicator (O 0) (k' + 1) (updateCell Q m ⟨k', hk⟩ W m) = 0 := by
            intro W
            apply prefixHitIndicator_of_not_hits
            intro hhit
            have h0 := hhit ⟨0, hn⟩ (Nat.zero_lt_succ k')
            have hne0 : (⟨0, hn⟩ : Fin n) ≠ ⟨k', hk⟩ :=
              Fin.ne_of_val_ne (show (0 : ℕ) ≠ k' from hk'pos.ne)
            rw [updateCell_apply_of_ne_col Q m hne0, hQ_pref ⟨0, hn⟩ hk'pos] at h0
            simp [O, twoGlobalObservables] at h0
          apply argminBasis_eq_Z (f := f)
          · rw [hf_eval .Z, hf_eval .X, hp0 .Z, hp0 .X, hp1 .Z, hp1 .X]
            simp only [reduceCtorEq, ite_true, ite_false]
            nlinarith
          · rw [hf_eval .Z, hf_eval .Y, hp0 .Z, hp0 .Y, hp1 .Z, hp1 .Y]
            simp only [reduceCtorEq, ite_true, ite_false]
            nlinarith
      intro j hj
      rw [derandomizeRowAux_succ, derandomizeStep_eq, hstep_Z]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq_j
      · have hne : j ≠ ⟨k', hk⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [updateCell_apply_of_ne_col Q m hne]
        exact hQ_pref j hlt
      · have hjeq : j = ⟨k', hk⟩ := Fin.ext heq_j
        rw [hjeq]
        exact updateCell_apply_same Q m ⟨k', hk⟩ .Z
  exact funext fun j ↦ hinv n le_rfl j j.isLt

/-- **Appendix A.2 (Few global Pauli observables)** (lines 539–554):
for `o₁ = [Y, …, Y]` and `o₂ = [Z, …, Z]` on `n ≥ 1` qubits (`ε ≠ 0`), Algorithm 1 discovers
the optimal alternating measurement schedule `[o₁, o₂, o₁, o₂, …]`, measuring `o₁` on even
indices `0, 2, 4, …` and `o₂` on odd indices `1, 3, 5, …`. -/
theorem derandomize_two_global_strings {n M : ℕ} (hn : 0 < n) {ε : ℝ} (hε : ε ≠ 0) (m : Fin M) :
    derandomize (twoGlobalObservables n) M ε m =
      if m.val % 2 = 0 then (fun _ ↦ .Y) else (fun _ ↦ .Z) := by
  set O := twoGlobalObservables n
  have hmain : ∀ (r : ℕ) (hr : r ≤ M),
      (∀ m' : Fin M, m'.val < r →
        derandomizeAux O ε r hr (fun _ _ ↦ .X) m' =
          if m'.val % 2 = 0 then (fun _ ↦ .Y) else (fun _ ↦ .Z)) ∧
      prefixHittingCount (O 0) r (derandomizeAux O ε r hr (fun _ _ ↦ .X)) = (r + 1) / 2 ∧
      prefixHittingCount (O 1) r (derandomizeAux O ε r hr (fun _ _ ↦ .X)) = r / 2 := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
        prefixHittingCount_zero _ _, prefixHittingCount_zero _ _⟩
    | succ r' ih =>
      intro hr
      obtain ⟨ih_rows, ih_h0, ih_h1⟩ := ih (Nat.le_of_succ_le hr)
      set Pprev := derandomizeAux O ε r' (Nat.le_of_succ_le hr) (fun _ _ ↦ .X)
      set Pcur := derandomizeAux O ε (r' + 1) hr (fun _ _ ↦ .X)
      have hPcur_def : Pcur = derandomizeRowAux O ε ⟨r', hr⟩ n le_rfl Pprev :=
        derandomizeAux_succ O ε hr (fun _ _ ↦ .X)
      have hprev_eq : ∀ m' : Fin M, m' ≠ ⟨r', hr⟩ → Pcur m' = Pprev m' := fun m' hm' ↦ by
        rw [hPcur_def]
        exact derandomizeRowAux_eq_of_ne_row O ε hm' Pprev n le_rfl
      have hkeep_cnt : ∀ l : Fin 2,
          prefixHittingCount (O l) r' Pcur = prefixHittingCount (O l) r' Pprev := by
        intro l
        rw [prefixHittingCount_eq_card_filter, prefixHittingCount_eq_card_filter]
        congr 1
        ext m'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> intro ⟨hlt, hhit⟩
        · have hne : m' ≠ ⟨r', hr⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          exact ⟨hlt, by rwa [hprev_eq m' hne] at hhit⟩
        · have hne : m' ≠ ⟨r', hr⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          exact ⟨hlt, by rwa [hprev_eq m' hne]⟩
      have hrow_cur : Pcur ⟨r', hr⟩ = if r' % 2 = 0 then (fun _ ↦ .Y) else (fun _ ↦ .Z) := by
        rw [hPcur_def]
        by_cases heven : r' % 2 = 0
        · simp only [heven, ite_true]
          exact twoGlobal_row_Y hn hε ⟨r', hr⟩ Pprev (by rw [ih_h0, ih_h1]; omega)
        · simp only [heven, ite_false]
          exact twoGlobal_row_Z hn hε ⟨r', hr⟩ Pprev (by rw [ih_h0, ih_h1]; omega)
      have hhit0_Y : (O 0).hits (fun _ ↦ .Y) := fun _ ↦ Or.inr rfl
      have hhit1_Z : (O 1).hits (fun _ ↦ .Z) := fun _ ↦ Or.inr rfl
      have hnhit0_Z : ¬ (O 0).hits (fun _ ↦ .Z) := fun h ↦ by
        have h0 := h ⟨0, hn⟩; simp [O, twoGlobalObservables] at h0
      have hnhit1_Y : ¬ (O 1).hits (fun _ ↦ .Y) := fun h ↦ by
        have h0 := h ⟨0, hn⟩; simp [O, twoGlobalObservables] at h0
      refine ⟨fun m' hm' ↦ ?_, ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | heq
        · have hne : m' ≠ ⟨r', hr⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          rw [hprev_eq m' hne]
          exact ih_rows m' hlt
        · have hm_eq : m' = ⟨r', hr⟩ := Fin.ext heq
          subst hm_eq
          exact hrow_cur
      · have hsucc := prefixHittingCount_succ (O 0) ⟨r', hr⟩ Pcur
        dsimp only at hsucc
        rw [hkeep_cnt 0, ih_h0, hrow_cur] at hsucc
        by_cases heven : r' % 2 = 0
        · simp only [heven, ite_true, PauliObservable.hitIndicator_of_hits hhit0_Y] at hsucc
          have hreal : (prefixHittingCount (O 0) (r' + 1) Pcur : ℝ) = ((r' + 1 + 1) / 2 : ℕ) := by
            rw [hsucc]
            exact_mod_cast (by omega : (r' + 1) / 2 + 1 = (r' + 1 + 1) / 2)
          exact_mod_cast hreal
        · simp only [heven, ite_false, PauliObservable.hitIndicator_of_not_hits hnhit0_Z,
            add_zero] at hsucc
          have hreal : (prefixHittingCount (O 0) (r' + 1) Pcur : ℝ) = ((r' + 1 + 1) / 2 : ℕ) := by
            rw [hsucc]
            exact_mod_cast (by omega : (r' + 1) / 2 = (r' + 1 + 1) / 2)
          exact_mod_cast hreal
      · have hsucc := prefixHittingCount_succ (O 1) ⟨r', hr⟩ Pcur
        dsimp only at hsucc
        rw [hkeep_cnt 1, ih_h1, hrow_cur] at hsucc
        by_cases heven : r' % 2 = 0
        · simp only [heven, ite_true, PauliObservable.hitIndicator_of_not_hits hnhit1_Y,
            add_zero] at hsucc
          have hreal : (prefixHittingCount (O 1) (r' + 1) Pcur : ℝ) = ((r' + 1) / 2 : ℕ) := by
            rw [hsucc]
            exact_mod_cast (by omega : r' / 2 = (r' + 1) / 2)
          exact_mod_cast hreal
        · simp only [heven, ite_false, PauliObservable.hitIndicator_of_hits hhit1_Z] at hsucc
          have hreal : (prefixHittingCount (O 1) (r' + 1) Pcur : ℝ) = ((r' + 1) / 2 : ℕ) := by
            rw [hsucc]
            exact_mod_cast (by omega : r' / 2 + 1 = (r' + 1) / 2)
          exact_mod_cast hreal
  rw [derandomize_eq]
  exact (hmain M le_rfl).1 m m.isLt

/-- Exact confidence bound of Algorithm 1 on the two global Pauli strings `o₁ = [Y, …, Y]` and
`o₂ = [Z, …, Z]` (Appendix A.2): `exp(-ε²/2 * ⌈M/2⌉) + exp(-ε²/2 * ⌊M/2⌋)`, completely
independent of the number of qubits `n ≥ 1`. -/
theorem confBound_derandomize_two_global_strings {n M : ℕ} (hn : 0 < n) {ε : ℝ} (hε : ε ≠ 0) :
    confBound ε (twoGlobalObservables n) (derandomize (twoGlobalObservables n) M ε) =
      Real.exp (-(ε ^ 2 / 2) * (((M + 1) / 2 : ℕ) : ℝ)) +
        Real.exp (-(ε ^ 2 / 2) * ((M / 2 : ℕ) : ℝ)) := by
  set O := twoGlobalObservables n
  set P := derandomize O M ε
  have hsched : ∀ m : Fin M, P m = if m.val % 2 = 0 then (fun _ ↦ .Y) else (fun _ ↦ .Z) :=
    derandomize_two_global_strings hn hε
  have hhit0 : ∀ m : Fin M, (O 0).hits (P m) ↔ m.val % 2 = 0 := fun m ↦ by
    rw [hsched m]
    by_cases heven : m.val % 2 = 0
    · simp only [heven, ite_true, iff_true]
      intro _; exact Or.inr rfl
    · simp only [heven, ite_false, iff_false]
      intro h; have h0 := h ⟨0, hn⟩; simp [O, twoGlobalObservables] at h0
  have hhit1 : ∀ m : Fin M, (O 1).hits (P m) ↔ ¬ m.val % 2 = 0 := fun m ↦ by
    rw [hsched m]
    by_cases heven : m.val % 2 = 0
    · simp only [heven, ite_true, not_true_eq_false, iff_false]
      intro h; have h0 := h ⟨0, hn⟩; simp [O, twoGlobalObservables] at h0
    · simp only [heven, ite_false, not_false_eq_true, iff_true]
      intro _; exact Or.inr rfl
  have hcard_even : (Finset.univ.filter fun m : Fin M ↦ m.val % 2 = 0).card = (M + 1) / 2 := by
    have hbij : (Finset.univ.filter fun m : Fin M ↦ m.val % 2 = 0).card =
        ((Finset.range M).filter (fun m ↦ m % 2 = 0)).card := by
      refine Finset.card_bij (fun m _ ↦ m.val) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hm ⊢
        exact ⟨m.isLt, hm⟩
      · intro m₁ _ m₂ _ h; exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨⟨k, hk.1⟩, by simp [hk.2], rfl⟩
    rw [hbij]
    clear hbij hhit0 hhit1 hsched P O
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with heven
      · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
      · rw [ih]; omega
  have hcard_odd : (Finset.univ.filter fun m : Fin M ↦ ¬ m.val % 2 = 0).card = M / 2 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (p := fun m : Fin M ↦ m.val % 2 = 0)
    simp only [Finset.card_univ, Fintype.card_fin, hcard_even] at hsum
    omega
  rw [confBound_eq_sum_exp, Fin.sum_univ_two, hittingCount_eq_card_filter,
    hittingCount_eq_card_filter]
  have h0 : (Finset.univ.filter fun m : Fin M ↦ (O 0).hits (P m)).card = (M + 1) / 2 := by
    simp_rw [hhit0]; exact hcard_even
  have h1 : (Finset.univ.filter fun m : Fin M ↦ (O 1).hits (P m)).card = M / 2 := by
    simp_rw [hhit1]; exact hcard_odd
  rw [h0, h1]

/-! ### Appendix A.3: Very many global Pauli observables (non-example, lines 555–564) -/

/-- Canonical enumeration of all `3 ^ (n - 1)` Pauli strings of length `n - 1`. -/
noncomputable def tailEquiv (n : ℕ) : Fin (3 ^ (n - 1)) ≃ PauliMeasurement (n - 1) :=
  (Fintype.equivFinOfCardEq (card_pauliMeasurement (n - 1))).symm

/-- The `3 ^ (n - 1) + 1` global Pauli observables of the Appendix A.3 non-example:
`o₀ = [X, …, X]` and `o_{i+1} = [Z; õ_i]` as `õ_i` ranges over `{X, Y, Z}^{n-1}`. -/
noncomputable def imbalancedGlobalObservables (n : ℕ) :
    Fin (3 ^ (n - 1) + 1) → PauliObservable n :=
  Fin.cases (fun _ ↦ .X) fun i j ↦
    if hj : j.val = 0 then .Z else (tailEquiv n i ⟨j.val - 1, by omega⟩).toSinglePauli

private theorem imbalanced_fullWeight {n : ℕ} (l : Fin (3 ^ (n - 1) + 1)) (j : Fin n) :
    imbalancedGlobalObservables n l j ≠ .I := by
  refine Fin.cases ?_ ?_ l
  · simp [imbalancedGlobalObservables]
  · intro i
    simp only [imbalancedGlobalObservables, Fin.cases_succ]
    split_ifs
    · decide
    · exact PauliBasis.toSinglePauli_ne_I _

private theorem imbalanced_hits_unique {n : ℕ} (hn : 1 ≤ n)
    {l₁ l₂ : Fin (3 ^ (n - 1) + 1)} {p : PauliMeasurement n}
    (h1 : (imbalancedGlobalObservables n l₁).hits p)
    (h2 : (imbalancedGlobalObservables n l₂).hits p) : l₁ = l₂ := by
  have hpoint : ∀ j : Fin n,
      imbalancedGlobalObservables n l₁ j = imbalancedGlobalObservables n l₂ j := by
    intro j
    have e1 := (h1 j).resolve_left (imbalanced_fullWeight l₁ j)
    have e2 := (h2 j).resolve_left (imbalanced_fullWeight l₂ j)
    exact e1.trans e2.symm
  revert hpoint
  clear h1 h2
  refine Fin.cases ?_ ?_ l₁ <;> refine Fin.cases ?_ ?_ l₂
  · intro _; rfl
  · intro i hpt
    have h0 := hpt ⟨0, hn⟩
    simp [imbalancedGlobalObservables] at h0
  · intro i hpt
    have h0 := hpt ⟨0, hn⟩
    simp [imbalancedGlobalObservables] at h0
  · intro i₁ i₂ hpt
    congr 1
    apply (tailEquiv n).injective
    ext k
    have hkj := hpt ⟨k.val + 1, by omega⟩
    simp only [imbalancedGlobalObservables, Fin.cases_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, dite_false, Nat.add_sub_cancel, PauliBasis.toSinglePauli_inj] at hkj
    exact hkj

private theorem sum_prefixHittingCount_imbalanced_le {n M : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (P : Fin M → PauliMeasurement n) :
    ∑ l : Fin (3 ^ (n - 1) + 1), prefixHittingCount (imbalancedGlobalObservables n l) m P ≤ m := by
  have hsum_ind :
      ∑ l : Fin (3 ^ (n - 1) + 1), prefixHittingCount (imbalancedGlobalObservables n l) m P =
        ∑ m' ∈ Finset.univ.filter (fun m' : Fin M ↦ m'.val < m),
          (Finset.univ.filter fun l : Fin (3 ^ (n - 1) + 1) ↦
            (imbalancedGlobalObservables n l).hits (P m')).card := by
    simp_rw [prefixHittingCount_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    by_cases hm' : m'.val < m <;> simp [hm']
  rw [hsum_ind]
  calc
    ∑ m' ∈ Finset.univ.filter (fun m' : Fin M ↦ m'.val < m),
        (Finset.univ.filter fun l : Fin (3 ^ (n - 1) + 1) ↦
          (imbalancedGlobalObservables n l).hits (P m')).card
      ≤ ∑ _m' ∈ Finset.univ.filter (fun m' : Fin M ↦ m'.val < m), 1 := by
        refine Finset.sum_le_sum fun m' _ ↦ ?_
        rw [Finset.card_le_one]
        intro l₁ hl₁ l₂ hl₂
        exact imbalanced_hits_unique hn (Finset.mem_filter.mp hl₁).2 (Finset.mem_filter.mp hl₂).2
    _ = (Finset.univ.filter fun m' : Fin M ↦ m'.val < m).card := by simp
    _ ≤ m := by
        have hinj : (Finset.univ.filter fun m' : Fin M ↦ m'.val < m).card ≤
            (Finset.range m).card := by
          refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
          · intro m' hm'
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hm' ⊢
            exact hm'
          · intro a _ b _ h; exact Fin.ext h
        simpa using hinj

/-- **Appendix A.3 (Imbalanced global observables — greedy ignores `o₀`)** (lines 555–560):
for `n ≥ 2`, `0 < ε ≤ 1`, and `M ≤ 3 ^ (n - 1) + 1`, Algorithm 1 assigns `Z` to qubit `0` in
every measurement `m < M`, so the first observable `o₀ = [X, …, X]` receives zero hits
(`h(o₀; P^#) = 0`). -/
theorem derandomize_imbalanced_ignores_first {n M : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hM : M ≤ 3 ^ (n - 1) + 1) :
    (∀ m : Fin M, derandomize (imbalancedGlobalObservables n) M ε m ⟨0, by omega⟩ = .Z) ∧
      hittingCount (imbalancedGlobalObservables n 0)
        (derandomize (imbalancedGlobalObservables n) M ε) = 0 := by
  set O := imbalancedGlobalObservables n with hO_def
  have hn1 : 1 ≤ n := by omega
  have hnu : 0 < nuParam ε := nuParam_pos hε0.ne'
  have hmain : ∀ (r : ℕ) (hr : r ≤ M) (m' : Fin M), m'.val < r →
      derandomizeAux O ε r hr (fun _ _ ↦ .X) m' ⟨0, by omega⟩ = .Z := by
    intro r
    induction r with
    | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ r' ih =>
      intro hr
      set Pprev := derandomizeAux O ε r' (Nat.le_of_succ_le hr) (fun _ _ ↦ .X) with hPprev_def
      set Pcur := derandomizeAux O ε (r' + 1) hr (fun _ _ ↦ .X)
      have hPcur_def : Pcur = derandomizeRowAux O ε ⟨r', hr⟩ n le_rfl Pprev :=
        derandomizeAux_succ O ε hr (fun _ _ ↦ .X)
      have hprev_eq : ∀ m' : Fin M, m' ≠ ⟨r', hr⟩ → Pcur m' = Pprev m' := fun m' hm' ↦ by
        rw [hPcur_def]
        exact derandomizeRowAux_eq_of_ne_row O ε hm' Pprev n le_rfl
      have hfirst_Z :
          argminBasis (fun W ↦ condExpFormula ε O ⟨r', hr⟩ 1
            (updateCell Pprev ⟨r', hr⟩ ⟨0, by omega⟩ W)) = .Z := by
        let f : PauliBasis → ℝ := fun W ↦
          condExpFormula ε O ⟨r', hr⟩ 1 (updateCell Pprev ⟨r', hr⟩ ⟨0, by omega⟩ W)
        have hcnt0 : prefixHittingCount (O 0) r' Pprev = 0 := by
          rw [prefixHittingCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro m' _ ⟨hlt, hhit⟩
          have hz : Pprev m' ⟨0, by omega⟩ = .Z := ih (Nat.le_of_succ_le hr) m' hlt
          have h0 := hhit ⟨0, by omega⟩
          rw [hz] at h0
          simp [O, imbalancedGlobalObservables] at h0
        set S : ℝ := ∑ i : Fin (3 ^ (n - 1)),
          Real.exp (-(ε ^ 2 / 2) * (prefixHittingCount (O i.succ) r' Pprev : ℝ))
        have hS_gt_one : 1 < S := by
          set x : ℝ := ε ^ 2 / 2 with hx_def
          have hx_pos : 0 < x := by positivity
          have hx_le : x ≤ 1 / 2 := by
            have : ε ^ 2 ≤ 1 := by nlinarith
            linarith
          have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-x) := by
            linarith [Real.add_one_le_exp (-x)]
          have hterm_ge : ∀ i : Fin (3 ^ (n - 1)),
              Real.exp (-x) * (1 + x * (1 - (prefixHittingCount (O i.succ) r' Pprev : ℝ))) ≤
                Real.exp (-x * (prefixHittingCount (O i.succ) r' Pprev : ℝ)) := by
            intro i
            have h1 : 1 + x * (1 - (prefixHittingCount (O i.succ) r' Pprev : ℝ)) ≤
                Real.exp (x * (1 - (prefixHittingCount (O i.succ) r' Pprev : ℝ))) := by
              have h := Real.add_one_le_exp
                (x * (1 - (prefixHittingCount (O i.succ) r' Pprev : ℝ)))
              linarith
            refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-x)).le).trans_eq ?_
            rw [← Real.exp_add]
            congr 1
            ring
          have hsum_le_r :
              (∑ i : Fin (3 ^ (n - 1)), (prefixHittingCount (O i.succ) r' Pprev : ℝ)) ≤
                (3 ^ (n - 1) : ℝ) := by
            have hnat := sum_prefixHittingCount_imbalanced_le hn1 r' Pprev
            rw [Fin.sum_univ_succ] at hnat
            have hle_nat : ∑ i : Fin (3 ^ (n - 1)), prefixHittingCount (O i.succ) r' Pprev ≤
                3 ^ (n - 1) := by
              rw [hO_def]
              omega
            exact_mod_cast hle_nat
          have hK_ge : (3 : ℝ) ≤ (3 ^ (n - 1) : ℝ) := by
            have h1 : 1 ≤ n - 1 := by omega
            exact_mod_cast (show 3 ^ 1 ≤ 3 ^ (n - 1) from Nat.pow_le_pow_right (by omega) h1)
          have hS_ge : Real.exp (-x) * (3 ^ (n - 1) : ℝ) ≤ S := by
            calc
              Real.exp (-x) * (3 ^ (n - 1) : ℝ)
                ≤ Real.exp (-x) * ((3 ^ (n - 1) : ℝ) +
                    x * ((3 ^ (n - 1) : ℝ) -
                      ∑ i : Fin (3 ^ (n - 1)), (prefixHittingCount (O i.succ) r' Pprev : ℝ))) := by
                  have : 0 ≤ x * ((3 ^ (n - 1) : ℝ) -
                      ∑ i : Fin (3 ^ (n - 1)), (prefixHittingCount (O i.succ) r' Pprev : ℝ)) :=
                    mul_nonneg hx_pos.le (by linarith)
                  nlinarith [Real.exp_pos (-x)]
              _ = ∑ i : Fin (3 ^ (n - 1)),
                    Real.exp (-x) *
                      (1 + x * (1 - (prefixHittingCount (O i.succ) r' Pprev : ℝ))) := by
                  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
                    Finset.sum_sub_distrib, Nat.cast_pow, Nat.cast_ofNat]
              _ ≤ S := Finset.sum_le_sum fun i _ ↦ hterm_ge i
          nlinarith
        have hfut : 0 < (1 - nuParam ε / (3 : ℝ) ^ n) ^ (M - 1 - r') :=
          pow_pos (one_sub_nu_div_three_pow_pos ε n) _
        have hstep_pos : 0 < nuParam ε * ((3 : ℝ) ^ (n - 1))⁻¹ := by positivity
        have hp_eval : ∀ (l : Fin (3 ^ (n - 1) + 1)) (W : PauliBasis),
            prefixHitIndicator (O l) 1 (updateCell Pprev ⟨r', hr⟩ ⟨0, by omega⟩ W ⟨r', hr⟩) =
              (O l ⟨0, by omega⟩).hitIndicator W := by
          intro l W
          have hupd := prefixHitIndicator_succ_update (O l) ⟨0, by omega⟩ W (Pprev ⟨r', hr⟩)
          rw [updateCell_row_eq]
          simpa only [Fin.val_zero, zero_add, prefixHitIndicator_zero, one_mul] using hupd
        have hf_eval : ∀ W : PauliBasis,
            f W = (1 - nuParam ε / (3 : ℝ) ^ n) ^ (M - 1 - r') *
              ((1 - nuParam ε * (if W = .X then 1 else 0) * ((3 : ℝ) ^ (n - 1))⁻¹) +
                S * (1 - nuParam ε * (if W = .Z then 1 else 0) * ((3 : ℝ) ^ (n - 1))⁻¹)) := by
          intro W
          have hw_all : ∀ l : Fin (3 ^ (n - 1) + 1), (O l).weight = n := fun l ↦
            weight_of_fullWeight (imbalanced_fullWeight l)
          have hsw_all : ∀ l : Fin (3 ^ (n - 1) + 1), (O l).suffixWeight 1 = n - 1 := fun l ↦
            suffixWeight_of_fullWeight (imbalanced_fullWeight l) 1 hn1
          have h0_ind : (O 0 ⟨0, by omega⟩).hitIndicator W = if W = .X then 1 else 0 := by
            cases W <;> simp [O, imbalancedGlobalObservables]
          have hi_ind : ∀ i : Fin (3 ^ (n - 1)),
              (O i.succ ⟨0, by omega⟩).hitIndicator W = if W = .Z then 1 else 0 := fun i ↦ by
            cases W <;> simp [O, imbalancedGlobalObservables]
          have hupd_cnt : ∀ l : Fin (3 ^ (n - 1) + 1),
              prefixHittingCount (O l) (⟨r', hr⟩ : Fin M).val
                (updateCell Pprev ⟨r', hr⟩ ⟨0, by omega⟩ W) =
              prefixHittingCount (O l) r' Pprev := fun l ↦
            prefixHittingCount_updateCell (O l) ⟨r', hr⟩ ⟨0, by omega⟩ W Pprev
          change condExpFormula ε O ⟨r', hr⟩ 1 (updateCell Pprev ⟨r', hr⟩ ⟨0, by omega⟩ W) = _
          rw [condExpFormula_eq, Fin.sum_univ_succ]
          simp only [hupd_cnt, hp_eval, hcnt0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul,
            hw_all, hsw_all, h0_ind, hi_ind]
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          ring
        apply argminBasis_eq_Z (f := f)
        · rw [hf_eval .Z, hf_eval .X]
          simp only [reduceCtorEq, ite_true, ite_false]
          exact mul_lt_mul_of_pos_left (by nlinarith) hfut
        · rw [hf_eval .Z, hf_eval .Y]
          simp only [reduceCtorEq, ite_true, ite_false]
          exact mul_lt_mul_of_pos_left (by nlinarith) hfut
      have hcur_row0 : Pcur ⟨r', hr⟩ ⟨0, by omega⟩ = .Z := by
        rw [hPcur_def, derandomizeRowAux_eq_of_lt O ε ⟨r', hr⟩ Pprev 1 n hn1 le_rfl (by simp) hn1,
          derandomizeRowAux_succ, derandomizeRowAux_zero, derandomizeStep_eq, hfirst_Z,
          updateCell_apply_same]
      intro m' hm'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | heq
      · have hne : m' ≠ ⟨r', hr⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [hprev_eq m' hne]
        exact ih (Nat.le_of_succ_le hr) m' hlt
      · have hm_eq : m' = ⟨r', hr⟩ := Fin.ext heq
        subst hm_eq
        exact hcur_row0
  have hallZ : ∀ m : Fin M, derandomize O M ε m ⟨0, by omega⟩ = .Z := fun m ↦ by
    rw [derandomize_eq]
    exact hmain M le_rfl m m.isLt
  refine ⟨hallZ, ?_⟩
  rw [hittingCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ hhit
  have h0 := hhit ⟨0, by omega⟩
  rw [hallZ m] at h0
  simp [O, imbalancedGlobalObservables] at h0

/-- **Appendix A.3 (Imbalanced global observables — strict suboptimality)** (line 561):
for `n ≥ 2`, `0 < ε ≤ 1`, and budget `M = 3 ^ (n - 1) + 1`, there exists a deterministic
measurement protocol `P*` with strictly smaller confidence bound than Algorithm 1's output:
`Conf_ε(O; P*) < Conf_ε(O; derandomize O M ε)`. -/
theorem derandomize_imbalanced_strictly_suboptimal {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Pstar : Fin (3 ^ (n - 1) + 1) → PauliMeasurement n,
      confBound ε (imbalancedGlobalObservables n) Pstar <
        confBound ε (imbalancedGlobalObservables n)
          (derandomize (imbalancedGlobalObservables n) (3 ^ (n - 1) + 1) ε) := by
  set L := 3 ^ (n - 1) + 1
  set O := imbalancedGlobalObservables n
  let Pstar : Fin L → PauliMeasurement n :=
    Fin.cases (fun _ ↦ .X) fun i j ↦
      if hj : j.val = 0 then .Z else tailEquiv n i ⟨j.val - 1, by omega⟩
  refine ⟨Pstar, ?_⟩
  have hstar_hit : ∀ l : Fin L, (O l).hits (Pstar l) := by
    intro l
    refine Fin.cases ?_ ?_ l
    · intro _; exact Or.inr rfl
    · intro i j
      simp only [O, imbalancedGlobalObservables, Pstar, Fin.cases_succ]
      split_ifs <;> exact Or.inr rfl
  have hstar_cnt : ∀ l : Fin L, hittingCount (O l) Pstar = 1 := by
    intro l
    rw [hittingCount_eq_card_filter]
    have hfilt : (Finset.univ.filter fun m : Fin L ↦ (O l).hits (Pstar m)) = {l} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hm
        exact (imbalanced_hits_unique (by omega) hm (hstar_hit m)).symm
      · rintro rfl
        exact hstar_hit m
    rw [hfilt, Finset.card_singleton]
  set P := derandomize O L ε
  have hzero : hittingCount (O 0) P = 0 :=
    (derandomize_imbalanced_ignores_first hn hε0 hε1 le_rfl).2
  set x : ℝ := ε ^ 2 / 2
  have hx_pos : 0 < x := by positivity
  have hterm_le : ∀ l : Fin L,
      Real.exp (-x) * (1 + x * (1 - (hittingCount (O l) P : ℝ))) ≤
        Real.exp (-x * (hittingCount (O l) P : ℝ)) := by
    intro l
    have h1 : 1 + x * (1 - (hittingCount (O l) P : ℝ)) ≤
        Real.exp (x * (1 - (hittingCount (O l) P : ℝ))) := by
      linarith [Real.add_one_le_exp (x * (1 - (hittingCount (O l) P : ℝ)))]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-x)).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hterm0_lt :
      Real.exp (-x) * (1 + x * (1 - (hittingCount (O 0) P : ℝ))) <
        Real.exp (-x * (hittingCount (O 0) P : ℝ)) := by
    rw [hzero, Nat.cast_zero, sub_zero, mul_one, mul_zero, Real.exp_zero]
    have h1 : 1 + x < Real.exp x := by linarith [Real.add_one_lt_exp hx_pos.ne']
    have hmul := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-x))
    refine hmul.trans_eq ?_
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsum_strict :
      ∑ l : Fin L, Real.exp (-x) * (1 + x * (1 - (hittingCount (O l) P : ℝ))) <
        ∑ l : Fin L, Real.exp (-x * (hittingCount (O l) P : ℝ)) :=
    Finset.sum_lt_sum (fun l _ ↦ hterm_le l) ⟨0, Finset.mem_univ 0, hterm0_lt⟩
  have hsum_h : (∑ l : Fin L, (hittingCount (O l) P : ℝ)) ≤ (L : ℝ) := by
    have hnat := sum_prefixHittingCount_imbalanced_le (by omega : 1 ≤ n) L P
    simp_rw [prefixHittingCount_M] at hnat
    exact_mod_cast hnat
  have hconf_star : confBound ε O Pstar = (L : ℝ) * Real.exp (-x) := by
    rw [confBound_eq_sum_exp]
    simp_rw [hstar_cnt, Nat.cast_one, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rfl
  rw [hconf_star, confBound_eq_sum_exp]
  calc
    (L : ℝ) * Real.exp (-x)
      ≤ Real.exp (-x) * ((L : ℝ) + x * ((L : ℝ) - ∑ l : Fin L, (hittingCount (O l) P : ℝ))) := by
        have : 0 ≤ x * ((L : ℝ) - ∑ l : Fin L, (hittingCount (O l) P : ℝ)) :=
          mul_nonneg hx_pos.le (by linarith)
        nlinarith [Real.exp_pos (-x)]
    _ = ∑ l : Fin L, Real.exp (-x) * (1 + x * (1 - (hittingCount (O l) P : ℝ))) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ < ∑ l : Fin L, Real.exp (-(ε ^ 2 / 2) * (hittingCount (O l) P : ℝ)) := by
        simpa only [x, neg_mul] using hsum_strict

/-! ### Concrete entangled-state non-vacuity witnesses -/

/-- The 2-qubit Bell state vector `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2` in `ℂ^{Fin 2 → ZMod 2}`. -/
noncomputable def bellKet : EuclideanSpace ℂ (Fin 2 → ZMod 2) :=
  WithLp.toLp 2 fun x : Fin 2 → ZMod 2 ↦
    if x 0 = x 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

/-- The 2-qubit Bell density matrix `|Φ⁺⟩⟨Φ⁺|`. -/
noncomputable def bellState : QubitMatrix 2 :=
  pureState bellKet

private theorem sum_fin2_zmod2 {α : Type*} [AddCommMonoid α]
    (f : (Fin 2 → ZMod 2) → α) :
    ∑ x : Fin 2 → ZMod 2, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : ZMod 2 × ZMod 2 ≃ (Fin 2 → ZMod 2) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun v ↦ (v 0, v 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hz : ∀ g : ZMod 2 → α, ∑ a : ZMod 2, g a = g 0 + g 1 := fun g ↦ Fin.sum_univ_two g
  rw [hz, hz, hz]
  simp only [e, Equiv.coe_fn_mk, add_assoc]

/-- The 2-qubit Bell state `|Φ⁺⟩⟨Φ⁺|` is a genuine density matrix (`IsDensityMatrix bellState`). -/
theorem isDensityMatrix_bellState : IsDensityMatrix bellState := by
  refine isDensityMatrix_pureState ?_
  have hsq : ‖bellKet‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin2_zmod2]
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [bellKet, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
      h01, h10, ite_false, norm_zero, zero_pow two_ne_zero, add_zero]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [norm_nonneg bellKet]

/-- Exact Bell-state expectation values: `⟨XX⟩ = 1`, `⟨ZZ⟩ = 1`, and `⟨XI⟩ = 0`. -/
theorem bellState_pauliExpectations :
    pauliExpectation ![.X, .X] bellState = 1 ∧
    pauliExpectation ![.Z, .Z] bellState = 1 ∧
    pauliExpectation ![.X, .I] bellState = 0 := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  have hexp_eval : ∀ o : PauliObservable 2,
      pauliExpectation o bellState =
        ((pauliObservableMatrix o ![0, 0] ![0, 0] + pauliObservableMatrix o ![0, 0] ![1, 1] +
          pauliObservableMatrix o ![1, 1] ![0, 0] + pauliObservableMatrix o ![1, 1] ![1, 1]) *
          (2⁻¹ : ℂ)).re := by
    intro o
    rw [pauliExpectation_eq_re_trace, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, bellState, pureState_apply, bellKet]
    simp_rw [sum_fin2_zmod2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, h01, h10, ite_false,
      star_zero, mul_zero, zero_mul, add_zero, Complex.star_def, Complex.conj_ofReal]
    congr 2
    linear_combination
      (pauliObservableMatrix o ![0, 0] ![0, 0] + pauliObservableMatrix o ![0, 0] ![1, 1] +
        pauliObservableMatrix o ![1, 1] ![0, 0] + pauliObservableMatrix o ![1, 1] ![1, 1]) * hsqrt
  refine ⟨?_, ?_, ?_⟩
  · rw [hexp_eval]
    simp only [pauliObservableMatrix_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, SinglePauli.toMatrix_apply, SinglePauli.toSymplectic_X, h10, h11]
    norm_num
  · rw [hexp_eval]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    simp only [pauliObservableMatrix_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, SinglePauli.toMatrix_apply, SinglePauli.toSymplectic_Z, mul_one, hv1]
    norm_num
  · rw [hexp_eval]
    simp only [pauliObservableMatrix_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, SinglePauli.toMatrix_apply, SinglePauli.toSymplectic_X,
      SinglePauli.toSymplectic_I, h10, h11]
    norm_num

/-- **Joint intended-domain non-vacuity witness** on the entangled 2-qubit Bell state `|Φ⁺⟩⟨Φ⁺|`
with the three nontrivial Pauli observables `O = [XX, ZZ, XI]`, accuracy `ε = 1/2`, confidence
`1 - δ = 9/10`, and budget `M = 1000`: simultaneously satisfies all hypotheses of Lemma 1,
Theorem 1, Theorem 2, and Appendix A.1. -/
theorem main_theorems_nonvacuous_bellState :
    let O : Fin 3 → PauliObservable 2 := ![ ![.X, .X], ![.Z, .Z], ![.X, .I] ]
    let Psharp := derandomize O 1000 (1 / 2)
    confBound (1 / 2) O Psharp ≤ expectedConfBound (1 / 2) O 1000 ∧
    confBound (1 / 2) O Psharp ≤ (1 / 10) / 2 ∧
    1 - (1 / 10 : ℝ) ≤
      ((measurementDist bellState isDensityMatrix_bellState Psharp).toOuterMeasure
        {Q | ∀ l : Fin 3,
          |empiricalMean (O l) Psharp Q - pauliExpectation (O l) bellState| ≤ 1 / 2}).toReal ∧
    1 - (1 / 10 : ℝ) ≤
      ((randomizedExperiment bellState isDensityMatrix_bellState 1000).toOuterMeasure
        {PQ | ∀ l : Fin 3,
          |empiricalMean (O l) PQ.1 PQ.2 - pauliExpectation (O l) bellState| ≤ 1 / 2}).toReal := by
  intro O Psharp
  have hmaxW : maxWeight O ≤ 2 := maxWeight_le fun l ↦ (O l).weight_le
  have hlog : Real.log (2 * (3 : ℝ) / (1 / 10)) ≤ 6 := by
    have h60 : 2 * (3 : ℝ) / (1 / 10) = 60 := by norm_num
    rw [h60, Real.log_le_iff_le_exp (by norm_num)]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h6 : (2 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) he1 6
    rw [← Real.exp_nat_mul] at h6
    norm_num at h6 ⊢
    linarith
  have hM : 4 * Real.log (2 * (3 : ℝ) / (1 / 10)) * (3 : ℝ) ^ maxWeight O / (1 / 2 : ℝ) ^ 2 ≤
      (1000 : ℕ) := by
    have h3 : (3 : ℝ) ^ maxWeight O ≤ 9 := by
      calc (3 : ℝ) ^ maxWeight O ≤ (3 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hmaxW
        _ = 9 := by norm_num
    have hlog_nn : 0 ≤ Real.log (2 * (3 : ℝ) / (1 / 10)) :=
      Real.log_nonneg (by norm_num)
    have hdiv : 4 * Real.log (2 * (3 : ℝ) / (1 / 10)) * (3 : ℝ) ^ maxWeight O / (1 / 2 : ℝ) ^ 2 =
        16 * Real.log (2 * (3 : ℝ) / (1 / 10)) * (3 : ℝ) ^ maxWeight O := by ring
    rw [hdiv]
    push_cast
    nlinarith
  refine ⟨derandomization_promise O (1 / 2),
    derandomized_confBound_le_half_delta (by norm_num) O (by norm_num) (by norm_num)
      (by norm_num) hM,
    derandomized_many_local_observables (by norm_num) bellState isDensityMatrix_bellState O
      (by norm_num) (by norm_num) (by norm_num) hM,
    randomized_pauli_estimation_guarantee (by norm_num) bellState isDensityMatrix_bellState O
      (by norm_num) (by norm_num) (by norm_num) hM⟩

end Papers.arxiv_2103_07510
