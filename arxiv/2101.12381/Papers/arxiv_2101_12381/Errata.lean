module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Abadi, Vitor G. de Amorim, Sandro
   Gallo, "Potential well in Poincaré recurrence", arXiv:2101.12381 (v1),
   https://arxiv.org/abs/2101.12381, DOI: https://doi.org/10.3390/e23030379. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12381.Setting
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Source Discrepancy Counterexamples for Potential Well Recurrence

Formalization in Lean with standard axioms of explicit counterexamples to three discrepancies in
`arXiv:2101.12381v1` (`potential_well.tex`).

## Main declarations

- **Fair Bernoulli shift witness**: `fairCoinMeasure` on `ℕ → Bool`, together with proofs of
  probability, strict stationarity, ergodicity, $\psi$-mixing with vanishing mixing coefficients,
  `psiMixingDelay = 0`, `psiMixingConst = 1`, complete grammar, and exact cylinder measures.
- **Erratum 1 (omitted escaping short returns when remainder is zero)**: `errataWord6`,
  `errataCylinder6`, and `erratum1_omitted_escaping_short_return`, showing that on the 6-bit word
  `(0, 1, 0, 0, 1, 0)`, `shortestReturn = 3` and `paperSecondOrderReturns = ∅`, yet
  `5 ∈ escapingReturnSet`, `secondOrderReturnTime = 5 < 6`, and the conditional return survival
  at `t = 5` differs strictly from `potentialWell * μ(T_A > 5)`.
- **Erratum 2 (omitted intermediate escaping returns when remainder is positive)**:
  `errataWord32`, `errataCylinder32`, `erratum2_paperSecondOrderReturnTime_counterexample`, and
  `erratum2_partition_step_counterexample`, showing that on a 32-bit word with
  `shortestReturn = 15`, `paperSecondOrderReturns` equals `{31}` and
  `paperSecondOrderReturnTime = 31`, whereas `19 ∈ escapingReturnSet` gives
  `secondOrderReturnTime = 19 < 32`. Using the literal `paperSecondOrderReturnTime = 31`
  violates both the return-vs-hitting comparison bound and the small-time exponential
  approximation bound with `C_4 = 12 * M + 15 = 27` at `t = 19`, while the repaired `psiError`
  using `secondOrderReturnTime = 19` satisfies both bounds.
- **Erratum 3 (tail rate of summable antitone sequences)**:
  `exists_summable_antitone_pos_not_eventually_le_inv_mul_log`, constructing a strictly positive,
  antitone, summable sequence `φ : ℕ → ℝ` satisfying `1 / (g * log g) < φ g` for arbitrarily large
  `g : ℕ`.

## Source correspondence

- Section 3.1 (lines 397–420): `erratum1_omitted_escaping_short_return`.
- Section 3.1 (lines 397–420), Section 4.1 (lines 821, 852), and Section 3.2 (Theorem 1(2) and
  Remark 4): `erratum2_paperSecondOrderReturnTime_counterexample` and
  `erratum2_partition_step_counterexample`.
- Section 4.1 (proof of Lemma 2, line 684):
  `exists_summable_antitone_pos_not_eventually_le_inv_mul_log`.

## Formalization notes

All three errata occur in `arXiv:2101.12381v1` and are established here on genuine canonical
probability spaces satisfying every standing hypothesis of the paper.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace Papers.arxiv_2101_12381

/-! ### Fair Bernoulli shift witness -/

section FairBernoulliWitness

private instance instIsProbabilityMeasureUniformBool :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
  ⟨by simp [Measure.uniformOfFinset, ENNReal.inv_two_add_inv_two]⟩

/-- Fair i.i.d. `Bool` Bernoulli product measure on `ℕ → Bool`. -/
def fairCoinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))

/-- Definitional unfolding of `fairCoinMeasure`. -/
lemma fairCoinMeasure_def :
    fairCoinMeasure =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) := by
  rfl

/-- `fairCoinMeasure` is a probability measure. -/
scoped instance isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  rw [fairCoinMeasure_def]
  infer_instance

/-- The coordinate process on `ℕ → Bool` under `fairCoinMeasure` is ergodic. -/
theorem isErgodicProcess_fairCoinMeasure :
    ProbabilityTheory.IsErgodicProcess (coordProcess Bool) fairCoinMeasure := by
  refine ⟨fun n ↦ (measurable_pi_apply n).aemeasurable, ?_⟩
  rw [coordProcess_def, TauCeti.Probability.pathLaw_coord, fairCoinMeasure_def]
  exact Measure.ergodic_shift_infinitePi_const _

/-- The coordinate process on `ℕ → Bool` under `fairCoinMeasure` is strictly stationary. -/
theorem isStationaryProcess_fairCoinMeasure :
    ProbabilityTheory.IsStationaryProcess (coordProcess Bool) fairCoinMeasure :=
  isErgodicProcess_fairCoinMeasure.isStationaryProcess

/-- The coordinate process on `ℕ → Bool` under `fairCoinMeasure` is $\psi$-mixing. -/
theorem isProcessPsiMixing_fairCoinMeasure :
    ProbabilityTheory.IsProcessPsiMixing (coordProcess Bool) fairCoinMeasure := by
  rw [coordProcess_def, fairCoinMeasure_def]
  exact ProbabilityTheory.isProcessPsiMixing_infinitePi _

/-- All positive-lag $\psi$-mixing coefficients vanish for `fairCoinMeasure`. -/
@[simp]
theorem psiMixingCoeff_fairCoinMeasure {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.psiMixingCoeff (coordProcess Bool) fairCoinMeasure n = 0 := by
  rw [coordProcess_def, fairCoinMeasure_def]
  exact ProbabilityTheory.psiMixingCoeff_infinitePi_eq_zero _ hn

/-- All positive-lag $\phi$-mixing coefficients vanish for `fairCoinMeasure`. -/
@[simp]
theorem phiMixingCoeff_fairCoinMeasure {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.phiMixingCoeff (coordProcess Bool) fairCoinMeasure n = 0 := by
  rw [coordProcess_def, fairCoinMeasure_def]
  exact ProbabilityTheory.phiMixingCoeff_infinitePi_eq_zero _ hn

/-- The $\psi$-mixing delay `psiMixingDelay` equals `0` for `fairCoinMeasure`. -/
@[simp]
theorem psiMixingDelay_fairCoinMeasure :
    ProbabilityTheory.psiMixingDelay (coordProcess Bool) fairCoinMeasure = 0 := by
  rw [ProbabilityTheory.psiMixingDelay_def]
  have hsInf :
      sInf {g : ℕ | 1 ≤ g ∧
        ProbabilityTheory.psiMixingCoeff (coordProcess Bool) fairCoinMeasure g < ⊤} = 1 := by
    refine le_antisymm ?_ (le_csInf ⟨1, le_rfl, ?_⟩ fun g hg ↦ hg.1)
    · exact Nat.sInf_le ⟨le_rfl, by simp⟩
    · simp
  rw [hsInf]

/-- The multiplicative mixing constant `psiMixingConst` equals `1` for `fairCoinMeasure`. -/
@[simp]
theorem psiMixingConst_fairCoinMeasure :
    psiMixingConst fairCoinMeasure = 1 := by
  rw [psiMixingConst_def, psiMixingDelay_fairCoinMeasure, zero_add,
    psiMixingCoeff_fairCoinMeasure le_rfl, ENNReal.toReal_zero, zero_add]

/-- The $\psi$-mixing threshold `psiThreshold` equals `1` for `fairCoinMeasure`. -/
@[simp]
theorem psiThreshold_fairCoinMeasure :
    psiThreshold fairCoinMeasure = 1 := by
  rw [psiThreshold_def, psiMixingDelay_fairCoinMeasure, mul_zero]
  refine le_antisymm (Nat.sInf_le ⟨Nat.zero_lt_one, ?_⟩)
    (le_csInf ⟨1, Nat.zero_lt_one, ?_⟩ fun n hn ↦ hn.1)
  · simp
  · simp

private lemma uniformBool_real_singleton (b : Bool) :
    (Measure.uniformOfFinset (Finset.univ : Finset Bool)).real {b} = 1 / 2 := by
  classical
  rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ b),
    Finset.card_univ, Fintype.card_bool]
  norm_num

/-- Under `fairCoinMeasure`, every length-`n` word cylinder has measure `(1 / 2) ^ n`. -/
@[simp]
theorem measureReal_wordCylinder_fairCoinMeasure {n : ℕ} (w : Fin n → Bool) :
    fairCoinMeasure.real (SymbolicDynamics.wordCylinder w) = (1 / 2 : ℝ) ^ n := by
  rw [fairCoinMeasure_def, measureReal_wordCylinder_infinitePi]
  rw [Finset.prod_congr rfl fun i _ ↦ uniformBool_real_singleton (w i)]
  simp

/-- Under `fairCoinMeasure`, every word cylinder has nonzero measure (complete grammar). -/
theorem measure_wordCylinder_fairCoinMeasure_ne_zero {n : ℕ} (w : Fin n → Bool) :
    fairCoinMeasure (SymbolicDynamics.wordCylinder w) ≠ 0 := by
  intro h0
  have hr : fairCoinMeasure.real (SymbolicDynamics.wordCylinder w) = 0 := by
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [measureReal_wordCylinder_fairCoinMeasure] at hr
  exact absurd hr (by positivity)

/-- Under `fairCoinMeasure`, every word cylinder has strictly positive measure. -/
theorem measure_wordCylinder_fairCoinMeasure_pos {n : ℕ} (w : Fin n → Bool) :
    0 < fairCoinMeasure (SymbolicDynamics.wordCylinder w) :=
  pos_iff_ne_zero.mpr (measure_wordCylinder_fairCoinMeasure_ne_zero w)

/-- Under `fairCoinMeasure`, `wordSuffix w k` for `k ≤ n` has measure `(1 / 2) ^ k`. -/
theorem measureReal_wordSuffix_fairCoinMeasure {n : ℕ} (w : Fin n → Bool) {k : ℕ} (hk : k ≤ n) :
    fairCoinMeasure.real (wordSuffix w k) = (1 / 2 : ℝ) ^ k := by
  rw [wordSuffix_of_le w hk, measureReal_wordCylinder_fairCoinMeasure]

/-- Under `fairCoinMeasure`, every nonempty word cylinder of length `n` has
`shortestReturn ≤ n`. -/
theorem shortestReturn_le_of_wordCylinder_fairCoinMeasure {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Bool) :
    ProbabilityTheory.shortestReturn fairCoinMeasure (SymbolicDynamics.wordCylinder w) ≤ n := by
  set A := SymbolicDynamics.wordCylinder w
  let w2 : Fin (n + n) → Bool := fun i ↦ w ⟨i.val % n, Nat.mod_lt i.val hn⟩
  have hsub : SymbolicDynamics.wordCylinder w2 ⊆
      A ∩ (TauCeti.Probability.shift Bool)^[n] ⁻¹' A := by
    intro y hy
    refine ⟨SymbolicDynamics.mem_wordCylinder_iff.mpr fun i ↦ ?_, ?_⟩
    · have hi : i.val < n + n := by omega
      have h1 := SymbolicDynamics.mem_wordCylinder_iff.mp hy ⟨i.val, hi⟩
      dsimp [w2] at h1
      exact h1.trans (congrArg w (Fin.ext (Nat.mod_eq_of_lt i.isLt)))
    · simp only [A, Set.mem_preimage, SymbolicDynamics.mem_wordCylinder_iff,
        TauCeti.Probability.shift_iterate_apply]
      intro i
      have hi : i.val + n < n + n := by omega
      have h1 := SymbolicDynamics.mem_wordCylinder_iff.mp hy ⟨i.val + n, hi⟩
      dsimp [w2] at h1
      have hmod : (i.val + n) % n = i.val := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      exact h1.trans (congrArg w (Fin.ext hmod))
  have hpos_inter :
      0 < fairCoinMeasure.real (A ∩ (TauCeti.Probability.shift Bool)^[n] ⁻¹' A) := by
    refine lt_of_lt_of_le ?_ (measureReal_mono hsub)
    rw [measureReal_wordCylinder_fairCoinMeasure]
    positivity
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hApos : 0 < fairCoinMeasure.real A := by
    rw [measureReal_wordCylinder_fairCoinMeasure]
    positivity
  have hcond_pos :
      0 < (fairCoinMeasure[|A]).real ((TauCeti.Probability.shift Bool)^[n] ⁻¹' A) := by
    rw [measureReal_def, ProbabilityTheory.cond_apply hAm fairCoinMeasure, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    exact mul_pos (inv_pos.mpr hApos) hpos_inter
  rw [ProbabilityTheory.shortestReturn_def]
  exact Nat.sInf_le ⟨hn, hcond_pos⟩

private lemma two_mul_lt_two_pow : ∀ n : ℕ, 3 ≤ n → 2 * n < 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    calc 2 * (m + 1) = 2 * m + 2 := by ring
      _ < 2 ^ m + 2 ^ m := by omega
      _ = 2 ^ (m + 1) := by ring

/-- Under `fairCoinMeasure`, every word cylinder of length `n ≥ 3` satisfies
`μ.real A * shortestReturn μ A < 1 / 2` (so the asymptotic threshold `n_0` is at most `3`). -/
theorem measureReal_mul_shortestReturn_lt_half {n : ℕ} (hn : 3 ≤ n) (w : Fin n → Bool) :
    fairCoinMeasure.real (SymbolicDynamics.wordCylinder w) *
      (ProbabilityTheory.shortestReturn fairCoinMeasure (SymbolicDynamics.wordCylinder w) : ℝ) <
      1 / 2 := by
  rw [measureReal_wordCylinder_fairCoinMeasure]
  have htau : (ProbabilityTheory.shortestReturn fairCoinMeasure
      (SymbolicDynamics.wordCylinder w) : ℝ) ≤ n :=
    Nat.cast_le.mpr (shortestReturn_le_of_wordCylinder_fairCoinMeasure (by omega) w)
  have hlt : (2 * n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast two_mul_lt_two_pow n hn
  calc (1 / 2 : ℝ) ^ n * (ProbabilityTheory.shortestReturn fairCoinMeasure
          (SymbolicDynamics.wordCylinder w) : ℝ)
      ≤ (1 / 2 : ℝ) ^ n * n := mul_le_mul_of_nonneg_left htau (by positivity)
    _ < 1 / 2 := by
        rw [div_pow, one_pow, one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith

end FairBernoulliWitness

/-! ### Word-cylinder overlap and conditional hitting-time helpers -/

section WordOverlapHelpers

private def overlapWord {α : Type*} {n : ℕ} (w : Fin n → α) (j : ℕ) (hjn : j ≤ n) :
    Fin (j + n) → α :=
  fun i ↦ if h : i.val < n then w ⟨i.val, h⟩ else w ⟨i.val - j, by have := hjn; omega⟩

private lemma wordCylinder_inter_shift_eq_empty_of_ne {α : Type*} {n j : ℕ} {w : Fin n → α}
    (i : ℕ) (hi1 : i < n) (hi2 : i + j < n) (hne : w ⟨i, hi1⟩ ≠ w ⟨i + j, hi2⟩) :
    SymbolicDynamics.wordCylinder w ∩
      (TauCeti.Probability.shift α)^[j] ⁻¹' SymbolicDynamics.wordCylinder w = ∅ := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, SymbolicDynamics.mem_wordCylinder_iff,
    TauCeti.Probability.shift_iterate_apply, Set.mem_empty_iff_false, iff_false, not_and]
  intro hy1 hy2
  exact hne ((hy2 ⟨i, hi1⟩).symm.trans (hy1 ⟨i + j, hi2⟩))

private lemma wordCylinder_inter_shift_eq_overlapWord {α : Type*} {n j : ℕ} (w : Fin n → α)
    (hjn : j ≤ n)
    (hov : ∀ (i : ℕ) (hi1 : i < n) (hi2 : i + j < n), w ⟨i, hi1⟩ = w ⟨i + j, hi2⟩) :
    SymbolicDynamics.wordCylinder w ∩
      (TauCeti.Probability.shift α)^[j] ⁻¹' SymbolicDynamics.wordCylinder w =
      SymbolicDynamics.wordCylinder (overlapWord w j hjn) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, SymbolicDynamics.mem_wordCylinder_iff,
    TauCeti.Probability.shift_iterate_apply, overlapWord]
  refine ⟨fun ⟨hy1, hy2⟩ i ↦ ?_, fun hy ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · split_ifs with hin
    · exact hy1 ⟨i.val, hin⟩
    · have hij : i.val - j < n := by omega
      have hadd : i.val - j + j = i.val := by omega
      have h2 := hy2 ⟨i.val - j, hij⟩
      rwa [hadd] at h2
  · have hi : i.val < j + n := by omega
    have h1 := hy ⟨i.val, hi⟩
    rwa [dite_eq_left i.isLt] at h1
  · have hi : i.val + j < j + n := by omega
    have h1 := hy ⟨i.val + j, hi⟩
    split_ifs at h1 with hijn
    · exact h1.trans (hov i.val i.isLt hijn).symm
    · have hfin : (⟨i.val + j - j, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
      rwa [hfin] at h1

private lemma cond_measureReal_shift_wordCylinder_eq_zero_of_empty {n j : ℕ}
    (w : Fin n → Bool)
    (hempty : SymbolicDynamics.wordCylinder w ∩
      (TauCeti.Probability.shift Bool)^[j] ⁻¹' SymbolicDynamics.wordCylinder w = ∅) :
    (fairCoinMeasure[|SymbolicDynamics.wordCylinder w]).real
      ((TauCeti.Probability.shift Bool)^[j] ⁻¹' SymbolicDynamics.wordCylinder w) = 0 := by
  rw [measureReal_def,
    ProbabilityTheory.cond_apply (SymbolicDynamics.measurableSet_wordCylinder w) fairCoinMeasure,
    hempty, measure_empty, mul_zero, ENNReal.toReal_zero]

private lemma cond_measureReal_shift_wordCylinder_eq_pow {n j : ℕ} (w : Fin n → Bool)
    (hjn : j ≤ n)
    (hov : ∀ (i : ℕ) (hi1 : i < n) (hi2 : i + j < n), w ⟨i, hi1⟩ = w ⟨i + j, hi2⟩) :
    (fairCoinMeasure[|SymbolicDynamics.wordCylinder w]).real
      ((TauCeti.Probability.shift Bool)^[j] ⁻¹' SymbolicDynamics.wordCylinder w) =
      (1 / 2 : ℝ) ^ j := by
  set A := SymbolicDynamics.wordCylinder w
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  rw [measureReal_def, ProbabilityTheory.cond_apply hAm fairCoinMeasure, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    wordCylinder_inter_shift_eq_overlapWord w hjn hov,
    measureReal_wordCylinder_fairCoinMeasure, measureReal_wordCylinder_fairCoinMeasure,
    pow_add]
  have hpow : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

private lemma disjoint_shift_preimage_wordCylinder_of_ne {α : Type*} {n k j : ℕ}
    (w : Fin n → α) (i1 i2 : Fin n) (hidx : i1.val + k = i2.val + j) (hne : w i1 ≠ w i2) :
    Disjoint ((TauCeti.Probability.shift α)^[k] ⁻¹' SymbolicDynamics.wordCylinder w)
      ((TauCeti.Probability.shift α)^[j] ⁻¹' SymbolicDynamics.wordCylinder w) := by
  rw [Set.disjoint_left]
  intro y hyk hyj
  simp only [Set.mem_preimage, SymbolicDynamics.mem_wordCylinder_iff,
    TauCeti.Probability.shift_iterate_apply] at hyk hyj
  have hk := hyk i1
  have hj := hyj i2
  rw [hidx] at hk
  exact hne (hk.symm.trans hj)

private lemma mem_escapingReturnSet_fairCoinMeasure_of_disjoint {n j : ℕ} (w : Fin n → Bool)
    (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hov : ∀ (i : ℕ) (hi1 : i < n) (hi2 : i + j < n), w ⟨i, hi1⟩ = w ⟨i + j, hi2⟩)
    (hdisj : Disjoint
      ((TauCeti.Probability.shift Bool)^[ProbabilityTheory.shortestReturn fairCoinMeasure
        (SymbolicDynamics.wordCylinder w)] ⁻¹' SymbolicDynamics.wordCylinder w)
      ((TauCeti.Probability.shift Bool)^[j] ⁻¹' SymbolicDynamics.wordCylinder w)) :
    j ∈ escapingReturnSet fairCoinMeasure (SymbolicDynamics.wordCylinder w) ∧
      (fairCoinMeasure[|SymbolicDynamics.wordCylinder w]).real
        (((TauCeti.Probability.shift Bool)^[ProbabilityTheory.shortestReturn fairCoinMeasure
            (SymbolicDynamics.wordCylinder w)] ⁻¹' SymbolicDynamics.wordCylinder w)ᶜ ∩
          ((TauCeti.Probability.shift Bool)^[j] ⁻¹' SymbolicDynamics.wordCylinder w)) =
        (1 / 2 : ℝ) ^ j := by
  set A := SymbolicDynamics.wordCylinder w
  set k := ProbabilityTheory.shortestReturn fairCoinMeasure A
  have hinter_eq : ((TauCeti.Probability.shift Bool)^[k] ⁻¹' A)ᶜ ∩
      ((TauCeti.Probability.shift Bool)^[j] ⁻¹' A) =
      (TauCeti.Probability.shift Bool)^[j] ⁻¹' A :=
    Set.inter_eq_right.mpr (Set.disjoint_left.mp hdisj.symm)
  have hval : (fairCoinMeasure[|A]).real
      (((TauCeti.Probability.shift Bool)^[k] ⁻¹' A)ᶜ ∩
        ((TauCeti.Probability.shift Bool)^[j] ⁻¹' A)) = (1 / 2 : ℝ) ^ j := by
    rw [hinter_eq]
    exact cond_measureReal_shift_wordCylinder_eq_pow w hjn hov
  refine ⟨mem_escapingReturnSet_iff.mpr ⟨hj1, ?_⟩, hval⟩
  rw [hval]
  positivity

private lemma hittingTimeGtReal_nat_eq {α : Type*} (A : Set (ℕ → α)) (k : ℕ) :
    hittingTimeGtReal A (k : ℝ) = {y | (k : ℕ∞) < ProbabilityTheory.hittingTime A y} :=
  hittingTimeGtReal_natCast A k

private lemma cond_measureReal_hittingTimeGtReal_two_overlaps {n t j1 j2 : ℕ}
    (w : Fin n → Bool) (hj1_pos : 1 ≤ j1) (hj12 : j1 < j2) (hj2_le : j2 ≤ t) (hj2_n : j2 ≤ n)
    (hov1 : ∀ (i : ℕ) (hi1 : i < n) (hi2 : i + j1 < n), w ⟨i, hi1⟩ = w ⟨i + j1, hi2⟩)
    (hov2 : ∀ (i : ℕ) (hi1 : i < n) (hi2 : i + j2 < n), w ⟨i, hi1⟩ = w ⟨i + j2, hi2⟩)
    (hdisj : Disjoint
      ((TauCeti.Probability.shift Bool)^[j1] ⁻¹' SymbolicDynamics.wordCylinder w)
      ((TauCeti.Probability.shift Bool)^[j2] ⁻¹' SymbolicDynamics.wordCylinder w))
    (hempty : ∀ j ∈ Finset.Icc 1 t, j ≠ j1 → j ≠ j2 →
      SymbolicDynamics.wordCylinder w ∩
        (TauCeti.Probability.shift Bool)^[j] ⁻¹' SymbolicDynamics.wordCylinder w = ∅) :
    (fairCoinMeasure[|SymbolicDynamics.wordCylinder w]).real
      (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) (t : ℝ)) =
      1 - (1 / 2 : ℝ) ^ j1 - (1 / 2 : ℝ) ^ j2 := by
  set A := SymbolicDynamics.wordCylinder w
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hA0 : fairCoinMeasure A ≠ 0 := measure_wordCylinder_fairCoinMeasure_ne_zero w
  have hcond_prob : IsProbabilityMeasure fairCoinMeasure[|A] :=
    ProbabilityTheory.cond_isProbabilityMeasure hA0
  have hGt_meas : MeasurableSet (hittingTimeGtReal A (t : ℝ)) :=
    measurableSet_hittingTimeGtReal hAm (t : ℝ)
  have hcompl_sum : (fairCoinMeasure[|A]).real (hittingTimeGtReal A (t : ℝ)) +
      (fairCoinMeasure[|A]).real (hittingTimeGtReal A (t : ℝ))ᶜ = 1 := by
    linarith [probReal_compl_eq_one_sub (μ := fairCoinMeasure[|A]) hGt_meas]
  have hcompl_eq : (hittingTimeGtReal A (t : ℝ))ᶜ =
      {y | ProbabilityTheory.hittingTime A y ≤ (t : ℕ∞)} := by
    ext y
    rw [hittingTimeGtReal_nat_eq]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  set E1 : Set (ℕ → Bool) := (TauCeti.Probability.shift Bool)^[j1] ⁻¹' A
  set E2 : Set (ℕ → Bool) := (TauCeti.Probability.shift Bool)^[j2] ⁻¹' A
  have hinter_set : A ∩ (hittingTimeGtReal A (t : ℝ))ᶜ = (A ∩ E1) ∪ (A ∩ E2) := by
    ext y
    rw [hcompl_eq]
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hyA, hle⟩ ↦ ?_, ?_⟩
    · have hle' : ∃ j ∈ Finset.Icc 1 t, y ∈ (TauCeti.Probability.shift Bool)^[j] ⁻¹' A := by
        by_contra hnone
        push Not at hnone
        have hgt : (t : ℕ∞) < ProbabilityTheory.hittingTime A y :=
          ProbabilityTheory.hittingTime_gt_iff.mpr fun j hj1 hjt ↦
            hnone j (Finset.mem_Icc.mpr ⟨hj1, hjt⟩)
        exact not_lt_of_ge hle hgt
      obtain ⟨j, hjIcc, hyj⟩ := hle'
      by_cases hj_1 : j = j1
      · subst hj_1
        exact Or.inl ⟨hyA, hyj⟩
      · by_cases hj_2 : j = j2
        · subst hj_2
          exact Or.inr ⟨hyA, hyj⟩
        · have hem := hempty j hjIcc hj_1 hj_2
          have hy_mem : y ∈ A ∩ (TauCeti.Probability.shift Bool)^[j] ⁻¹' A := ⟨hyA, hyj⟩
          rw [hem] at hy_mem
          exact False.elim (Set.notMem_empty y hy_mem)
    · rintro (⟨hyA, hy1⟩ | ⟨hyA, hy2⟩)
      · refine ⟨hyA, ?_⟩
        rw [ProbabilityTheory.hittingTime_def]
        exact (sInf_le (s := (Nat.cast : ℕ → ℕ∞) ''
          {k : ℕ | 1 ≤ k ∧ (TauCeti.Probability.shift Bool)^[k] y ∈ A})
          ⟨j1, ⟨hj1_pos, hy1⟩, rfl⟩).trans (Nat.cast_le.mpr (hj12.le.trans hj2_le))
      · refine ⟨hyA, ?_⟩
        rw [ProbabilityTheory.hittingTime_def]
        exact (sInf_le (s := (Nat.cast : ℕ → ℕ∞) ''
          {k : ℕ | 1 ≤ k ∧ (TauCeti.Probability.shift Bool)^[k] y ∈ A})
          ⟨j2, ⟨by omega, hy2⟩, rfl⟩).trans (Nat.cast_le.mpr hj2_le)
  have hE2_meas : MeasurableSet E2 :=
    hAm.preimage (TauCeti.Probability.measurable_shift_iterate j2)
  have hdisj12 : Disjoint (A ∩ E1) (A ∩ E2) :=
    hdisj.mono Set.inter_subset_right Set.inter_subset_right
  have hcond_compl : (fairCoinMeasure[|A]).real (hittingTimeGtReal A (t : ℝ))ᶜ =
      (1 / 2 : ℝ) ^ j1 + (1 / 2 : ℝ) ^ j2 := by
    rw [measureReal_def, ProbabilityTheory.cond_apply hAm fairCoinMeasure, hinter_set,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
      measureReal_union hdisj12 (hAm.inter hE2_meas)]
    have h1 : (fairCoinMeasure.real A)⁻¹ * fairCoinMeasure.real (A ∩ E1) = (1 / 2 : ℝ) ^ j1 := by
      have hc := cond_measureReal_shift_wordCylinder_eq_pow w (hj12.le.trans hj2_n) hov1
      rwa [measureReal_def, ProbabilityTheory.cond_apply hAm fairCoinMeasure, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def] at hc
    have h2 : (fairCoinMeasure.real A)⁻¹ * fairCoinMeasure.real (A ∩ E2) = (1 / 2 : ℝ) ^ j2 := by
      have hc := cond_measureReal_shift_wordCylinder_eq_pow w hj2_n hov2
      rwa [measureReal_def, ProbabilityTheory.cond_apply hAm fairCoinMeasure, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def] at hc
    rw [mul_add, h1, h2]
  linarith

end WordOverlapHelpers

/-! ### Erratum 1: Omitted escaping short returns when the remainder is zero -/

section Erratum1

/-- Six-bit binary word `(0, 1, 0, 0, 1, 0)` witnessing omitted escaping short returns. -/
def errataWord6 : Fin 6 → Bool :=
  ![false, true, false, false, true, false]

/-- Definitional unfolding of `errataWord6`. -/
lemma errataWord6_def :
    errataWord6 = ![false, true, false, false, true, false] := by rfl

/-- Cylinder set `[0, 1, 0, 0, 1, 0]` of length `6`. -/
def errataCylinder6 : Set (ℕ → Bool) :=
  SymbolicDynamics.wordCylinder errataWord6

/-- Definitional unfolding of `errataCylinder6`. -/
lemma errataCylinder6_def :
    errataCylinder6 = SymbolicDynamics.wordCylinder errataWord6 := by rfl

private lemma errataWord6_overlap_3 :
    ∀ (i : ℕ) (hi1 : i < 6) (hi2 : i + 3 < 6),
      errataWord6 ⟨i, hi1⟩ = errataWord6 ⟨i + 3, hi2⟩ := by
  decide

private lemma errataWord6_overlap_5 :
    ∀ (i : ℕ) (hi1 : i < 6) (hi2 : i + 5 < 6),
      errataWord6 ⟨i, hi1⟩ = errataWord6 ⟨i + 5, hi2⟩ := by
  decide

private lemma errataCylinder6_inter_shift_empty {j : ℕ}
    (hj : j = 1 ∨ j = 2 ∨ j = 4) :
    errataCylinder6 ∩ (TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder6 = ∅ := by
  rcases hj with rfl | rfl | rfl
  · exact wordCylinder_inter_shift_eq_empty_of_ne 0 (by decide) (by decide) (by decide)
  · exact wordCylinder_inter_shift_eq_empty_of_ne 1 (by decide) (by decide) (by decide)
  · exact wordCylinder_inter_shift_eq_empty_of_ne 0 (by decide) (by decide) (by decide)

/-- The shortest positive return time of `errataCylinder6` under `fairCoinMeasure` is `3`. -/
theorem shortestReturn_errataCylinder6 :
    ProbabilityTheory.shortestReturn fairCoinMeasure errataCylinder6 = 3 := by
  rw [ProbabilityTheory.shortestReturn_def]
  refine le_antisymm (Nat.sInf_le ⟨by decide, ?_⟩) (le_csInf ⟨3, by decide, ?_⟩ fun j hj ↦ ?_)
  · rw [errataCylinder6_def, cond_measureReal_shift_wordCylinder_eq_pow errataWord6 (by decide)
      errataWord6_overlap_3]
    positivity
  · rw [errataCylinder6_def, cond_measureReal_shift_wordCylinder_eq_pow errataWord6 (by decide)
      errataWord6_overlap_3]
    positivity
  · by_contra hlt
    have hj_cases : j = 1 ∨ j = 2 := by have := hj.1; omega
    have h0 : (fairCoinMeasure[|errataCylinder6]).real
        ((TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder6) = 0 :=
      cond_measureReal_shift_wordCylinder_eq_zero_of_empty errataWord6
        (errataCylinder6_inter_shift_empty (by tauto))
    exact lt_irrefl 0 (h0 ▸ hj.2)

/-- For `errataCylinder6` (`n = 6`, `k = 3`), `paperSecondOrderReturns` is empty. -/
theorem paperSecondOrderReturns_errataCylinder6 :
    paperSecondOrderReturns fairCoinMeasure errataCylinder6 6 = ∅ := by
  ext j
  simp only [mem_paperSecondOrderReturns_iff, shortestReturn_errataCylinder6,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hlo hhi _
  omega

/-- Index `5` lies in `escapingReturnSet fairCoinMeasure errataCylinder6`. -/
theorem mem_escapingReturnSet_errataCylinder6 :
    5 ∈ escapingReturnSet fairCoinMeasure errataCylinder6 := by
  have hdisj : Disjoint
      ((TauCeti.Probability.shift Bool)^[ProbabilityTheory.shortestReturn fairCoinMeasure
        errataCylinder6] ⁻¹' errataCylinder6)
      ((TauCeti.Probability.shift Bool)^[5] ⁻¹' errataCylinder6) := by
    rw [shortestReturn_errataCylinder6, errataCylinder6_def]
    exact disjoint_shift_preimage_wordCylinder_of_ne errataWord6 ⟨3, by decide⟩ ⟨1, by decide⟩
      (by decide) (by decide)
  exact (mem_escapingReturnSet_fairCoinMeasure_of_disjoint errataWord6 (by decide) (by decide)
    errataWord6_overlap_5 hdisj).1

/-- The true second-order return time `secondOrderReturnTime` of `errataCylinder6` is `5`. -/
theorem secondOrderReturnTime_errataCylinder6 :
    secondOrderReturnTime fairCoinMeasure errataCylinder6 = 5 := by
  rw [secondOrderReturnTime_def]
  refine le_antisymm (Nat.sInf_le mem_escapingReturnSet_errataCylinder6)
    (le_csInf ⟨5, mem_escapingReturnSet_errataCylinder6⟩ fun j hj ↦ ?_)
  by_contra hlt
  have hgt : 3 < j :=
    shortestReturn_errataCylinder6 ▸ mem_escapingReturnSet_gt_shortestReturn hj
  have hj4 : j = 4 := by omega
  subst hj4
  have hle : (fairCoinMeasure[|errataCylinder6]).real
      (((TauCeti.Probability.shift Bool)^[3] ⁻¹' errataCylinder6)ᶜ ∩
        ((TauCeti.Probability.shift Bool)^[4] ⁻¹' errataCylinder6)) ≤
      (fairCoinMeasure[|errataCylinder6]).real
        ((TauCeti.Probability.shift Bool)^[4] ⁻¹' errataCylinder6) :=
    measureReal_mono Set.inter_subset_right
  have h0 : (fairCoinMeasure[|errataCylinder6]).real
      ((TauCeti.Probability.shift Bool)^[4] ⁻¹' errataCylinder6) = 0 :=
    cond_measureReal_shift_wordCylinder_eq_zero_of_empty errataWord6
      (errataCylinder6_inter_shift_empty (Or.inr (Or.inr rfl)))
  have hpos := (mem_escapingReturnSet_iff.mp hj).2
  rw [shortestReturn_errataCylinder6] at hpos
  linarith

/-- Conditional survival probability of `errataCylinder6` at `t = 5` equals `27 / 32`. -/
theorem cond_measureReal_hittingTimeGtReal_errataCylinder6 :
    (fairCoinMeasure[|errataCylinder6]).real (hittingTimeGtReal errataCylinder6 5) = 27 / 32 := by
  have hdisj : Disjoint
      ((TauCeti.Probability.shift Bool)^[3] ⁻¹' errataCylinder6)
      ((TauCeti.Probability.shift Bool)^[5] ⁻¹' errataCylinder6) :=
    disjoint_shift_preimage_wordCylinder_of_ne errataWord6 ⟨3, by decide⟩ ⟨1, by decide⟩
      (by decide) (by decide)
  have hempty : ∀ j ∈ Finset.Icc 1 5, j ≠ 3 → j ≠ 5 →
      errataCylinder6 ∩ (TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder6 = ∅ := by
    intro j hj hj3 hj5
    rw [Finset.mem_Icc] at hj
    exact errataCylinder6_inter_shift_empty (by omega)
  have h := cond_measureReal_hittingTimeGtReal_two_overlaps errataWord6 (by decide) (by decide)
    (by decide) (by decide) errataWord6_overlap_3 errataWord6_overlap_5 hdisj hempty
  change (fairCoinMeasure[|errataCylinder6]).real
      (hittingTimeGtReal errataCylinder6 ((5 : ℕ) : ℝ)) =
    1 - (1 / 2 : ℝ) ^ 3 - (1 / 2 : ℝ) ^ 5 at h
  norm_num at h
  exact h

/-- The potential well of `errataCylinder6` under `fairCoinMeasure` equals `7 / 8`. -/
theorem potentialWell_errataCylinder6 :
    ProbabilityTheory.potentialWell fairCoinMeasure errataCylinder6 = 7 / 8 := by
  have hmp := measurePreserving_shift_of_isStationaryProcess isStationaryProcess_fairCoinMeasure
  have hAm := SymbolicDynamics.measurableSet_wordCylinder errataWord6
  have hA0 := measure_wordCylinder_fairCoinMeasure_ne_zero errataWord6
  have hone := ProbabilityTheory.one_sub_potentialWell_eq hmp hAm hA0
  change 1 - ProbabilityTheory.potentialWell fairCoinMeasure
      (SymbolicDynamics.wordCylinder errataWord6) =
    fairCoinMeasure.real (SymbolicDynamics.wordCylinder errataWord6 ∩
      (TauCeti.Probability.shift Bool)^[ProbabilityTheory.shortestReturn fairCoinMeasure
        (SymbolicDynamics.wordCylinder errataWord6)] ⁻¹'
        SymbolicDynamics.wordCylinder errataWord6) /
      fairCoinMeasure.real (SymbolicDynamics.wordCylinder errataWord6) at hone
  rw [errataCylinder6_def]
  have hk : ProbabilityTheory.shortestReturn fairCoinMeasure
      (SymbolicDynamics.wordCylinder errataWord6) = 3 := shortestReturn_errataCylinder6
  rw [hk, wordCylinder_inter_shift_eq_overlapWord errataWord6 (by decide) errataWord6_overlap_3,
    measureReal_wordCylinder_fairCoinMeasure, measureReal_wordCylinder_fairCoinMeasure] at hone
  linarith

/-- The repaired mixing error `psiError fairCoinMeasure errataWord6` equals `3 / 16`. -/
theorem psiError_errataWord6 :
    psiError fairCoinMeasure errataWord6 = 3 / 16 := by
  rw [psiError_def, ← errataCylinder6_def, secondOrderReturnTime_errataCylinder6,
    psiMixingDelay_fairCoinMeasure, tsub_zero,
    measureReal_wordSuffix_fairCoinMeasure errataWord6 (by decide),
    psiMixingCoeff_fairCoinMeasure (by decide), ENNReal.toReal_zero, add_zero]
  norm_num

/-- **Erratum 1 counterexample**: on `errataCylinder6`, `paperSecondOrderReturns` is empty even
though `5 ∈ escapingReturnSet` and `secondOrderReturnTime = 5 < 6`, refuting `n_A ≥ n` when
`paperSecondOrderReturns = ∅` as well as the vanishing short-return error claim at `t = 5`. -/
theorem erratum1_omitted_escaping_short_return :
    ProbabilityTheory.shortestReturn fairCoinMeasure errataCylinder6 = 3 ∧
      paperSecondOrderReturns fairCoinMeasure errataCylinder6 6 = ∅ ∧
      5 ∈ escapingReturnSet fairCoinMeasure errataCylinder6 ∧
      secondOrderReturnTime fairCoinMeasure errataCylinder6 = 5 ∧
      secondOrderReturnTime fairCoinMeasure errataCylinder6 < 6 ∧
      (fairCoinMeasure[|errataCylinder6]).real
        {y | (3 : ℕ∞) < ProbabilityTheory.hittingTime errataCylinder6 y ∧
          ProbabilityTheory.hittingTime errataCylinder6 y < (6 : ℕ∞)} = 1 / 32 ∧
      0 < |(fairCoinMeasure[|errataCylinder6]).real (hittingTimeGtReal errataCylinder6 5) -
        ProbabilityTheory.potentialWell fairCoinMeasure errataCylinder6 *
          fairCoinMeasure.real (hittingTimeGtReal errataCylinder6 5)| ∧
      (6 : ℝ) * fairCoinMeasure.real errataCylinder6 = 3 / 32 ∧
      psiError fairCoinMeasure errataWord6 = 3 / 16 := by
  have hAm : MeasurableSet errataCylinder6 :=
    SymbolicDynamics.measurableSet_wordCylinder errataWord6
  have hA0 := measure_wordCylinder_fairCoinMeasure_ne_zero errataWord6
  have hcond_prob : IsProbabilityMeasure fairCoinMeasure[|errataCylinder6] :=
    ProbabilityTheory.cond_isProbabilityMeasure hA0
  have hgt3_eq : hittingTimeGtReal errataCylinder6 3 =
      {y | (3 : ℕ∞) < ProbabilityTheory.hittingTime errataCylinder6 y} :=
    hittingTimeGtReal_nat_eq errataCylinder6 3
  have hgt5_eq : hittingTimeGtReal errataCylinder6 5 =
      {y | (5 : ℕ∞) < ProbabilityTheory.hittingTime errataCylinder6 y} :=
    hittingTimeGtReal_nat_eq errataCylinder6 5
  have hmid_eq : (fairCoinMeasure[|errataCylinder6]).real
      {y | (3 : ℕ∞) < ProbabilityTheory.hittingTime errataCylinder6 y ∧
        ProbabilityTheory.hittingTime errataCylinder6 y < (6 : ℕ∞)} = 1 / 32 := by
    have hset : {y | (3 : ℕ∞) < ProbabilityTheory.hittingTime errataCylinder6 y ∧
        ProbabilityTheory.hittingTime errataCylinder6 y < (6 : ℕ∞)} =
        hittingTimeGtReal errataCylinder6 3 \ hittingTimeGtReal errataCylinder6 5 := by
      ext y
      rw [hgt3_eq, hgt5_eq]
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
      refine ⟨fun ⟨h3, h6⟩ ↦ ⟨h3, ?_⟩, fun ⟨h3, h5⟩ ↦ ⟨h3, ?_⟩⟩
      · cases hT : ProbabilityTheory.hittingTime errataCylinder6 y with
        | top =>
          rw [hT] at h6
          exact absurd h6 (by decide)
        | coe m =>
          rw [hT] at h6
          exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp h6))
      · exact lt_of_le_of_lt h5 (by decide : (5 : ℕ∞) < 6)
    have hsub : hittingTimeGtReal errataCylinder6 5 ⊆ hittingTimeGtReal errataCylinder6 3 := by
      rw [hgt3_eq, hgt5_eq]
      intro y hy
      exact lt_trans (by decide : (3 : ℕ∞) < 5) hy
    have hgt3 : (fairCoinMeasure[|errataCylinder6]).real (hittingTimeGtReal errataCylinder6 3) =
        7 / 8 := by
      have h3 : (3 : ℕ∞) =
          (ProbabilityTheory.shortestReturn fairCoinMeasure errataCylinder6 : ℕ∞) := by
        rw [shortestReturn_errataCylinder6]
        rfl
      rw [hgt3_eq, h3, ← ProbabilityTheory.potentialWell_def, potentialWell_errataCylinder6]
    rw [hset, measureReal_sdiff hsub (measurableSet_hittingTimeGtReal hAm 5), hgt3,
      cond_measureReal_hittingTimeGtReal_errataCylinder6]
    norm_num
  have hhit_le : fairCoinMeasure.real
      {y | ProbabilityTheory.hittingTime errataCylinder6 y ≤ (5 : ℕ∞)} ≥ 3 / 64 := by
    let B1 : Set (ℕ → Bool) := (TauCeti.Probability.shift Bool)^[1] ⁻¹' errataCylinder6
    let B2 : Set (ℕ → Bool) := (TauCeti.Probability.shift Bool)^[2] ⁻¹' errataCylinder6
    let B3 : Set (ℕ → Bool) := (TauCeti.Probability.shift Bool)^[3] ⁻¹' errataCylinder6
    have hsub : (B1 ∪ B2) ∪ B3 ⊆
        {y | ProbabilityTheory.hittingTime errataCylinder6 y ≤ (5 : ℕ∞)} := by
      intro y hy
      change ProbabilityTheory.hittingTime errataCylinder6 y ≤ (5 : ℕ∞)
      rw [ProbabilityTheory.hittingTime_def]
      rcases hy with (hy1 | hy2) | hy3
      · exact (sInf_le (s := (Nat.cast : ℕ → ℕ∞) ''
          {k : ℕ | 1 ≤ k ∧ (TauCeti.Probability.shift Bool)^[k] y ∈ errataCylinder6})
          ⟨1, ⟨le_rfl, hy1⟩, rfl⟩).trans (by decide)
      · exact (sInf_le (s := (Nat.cast : ℕ → ℕ∞) ''
          {k : ℕ | 1 ≤ k ∧ (TauCeti.Probability.shift Bool)^[k] y ∈ errataCylinder6})
          ⟨2, ⟨by decide, hy2⟩, rfl⟩).trans (by decide)
      · exact (sInf_le (s := (Nat.cast : ℕ → ℕ∞) ''
          {k : ℕ | 1 ≤ k ∧ (TauCeti.Probability.shift Bool)^[k] y ∈ errataCylinder6})
          ⟨3, ⟨by decide, hy3⟩, rfl⟩).trans (by decide)
    have hd12 : Disjoint B1 B2 :=
      disjoint_shift_preimage_wordCylinder_of_ne errataWord6 ⟨1, by decide⟩ ⟨0, by decide⟩
        (by decide) (by decide)
    have hd13 : Disjoint B1 B3 :=
      disjoint_shift_preimage_wordCylinder_of_ne errataWord6 ⟨3, by decide⟩ ⟨1, by decide⟩
        (by decide) (by decide)
    have hd23 : Disjoint B2 B3 :=
      disjoint_shift_preimage_wordCylinder_of_ne errataWord6 ⟨1, by decide⟩ ⟨0, by decide⟩
        (by decide) (by decide)
    have hB2 : MeasurableSet B2 := hAm.preimage (TauCeti.Probability.measurable_shift_iterate 2)
    have hB3 : MeasurableSet B3 := hAm.preimage (TauCeti.Probability.measurable_shift_iterate 3)
    have hmp := measurePreserving_shift_of_isStationaryProcess isStationaryProcess_fairCoinMeasure
    have hm1 : fairCoinMeasure.real B1 = 1 / 64 := by
      change fairCoinMeasure.real ((TauCeti.Probability.shift Bool)^[1] ⁻¹' errataCylinder6) =
        1 / 64
      rw [(hmp.iterate 1).measureReal_preimage hAm.nullMeasurableSet, errataCylinder6_def,
        measureReal_wordCylinder_fairCoinMeasure]
      norm_num
    have hm2 : fairCoinMeasure.real B2 = 1 / 64 := by
      change fairCoinMeasure.real ((TauCeti.Probability.shift Bool)^[2] ⁻¹' errataCylinder6) =
        1 / 64
      rw [(hmp.iterate 2).measureReal_preimage hAm.nullMeasurableSet, errataCylinder6_def,
        measureReal_wordCylinder_fairCoinMeasure]
      norm_num
    have hm3 : fairCoinMeasure.real B3 = 1 / 64 := by
      change fairCoinMeasure.real ((TauCeti.Probability.shift Bool)^[3] ⁻¹' errataCylinder6) =
        1 / 64
      rw [(hmp.iterate 3).measureReal_preimage hAm.nullMeasurableSet, errataCylinder6_def,
        measureReal_wordCylinder_fairCoinMeasure]
      norm_num
    calc (3 / 64 : ℝ) = fairCoinMeasure.real B1 + fairCoinMeasure.real B2 +
          fairCoinMeasure.real B3 := by rw [hm1, hm2, hm3]; norm_num
      _ = fairCoinMeasure.real ((B1 ∪ B2) ∪ B3) := by
          rw [measureReal_union (Disjoint.union_left hd13 hd23) hB3,
            measureReal_union hd12 hB2]
      _ ≤ fairCoinMeasure.real {y | ProbabilityTheory.hittingTime errataCylinder6 y ≤ (5 : ℕ∞)} :=
          measureReal_mono hsub
  have hgt_le : fairCoinMeasure.real (hittingTimeGtReal errataCylinder6 5) ≤ 61 / 64 := by
    have hsum : fairCoinMeasure.real (hittingTimeGtReal errataCylinder6 5) +
        fairCoinMeasure.real (hittingTimeGtReal errataCylinder6 5)ᶜ = 1 := by
      linarith [probReal_compl_eq_one_sub (μ := fairCoinMeasure)
        (measurableSet_hittingTimeGtReal hAm 5)]
    have hcompl : (hittingTimeGtReal errataCylinder6 5)ᶜ =
        {y | ProbabilityTheory.hittingTime errataCylinder6 y ≤ (5 : ℕ∞)} := by
      ext y
      rw [hgt5_eq]
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [hcompl] at hsum
    linarith
  have hdiff_pos : 0 <
      |(fairCoinMeasure[|errataCylinder6]).real (hittingTimeGtReal errataCylinder6 5) -
        ProbabilityTheory.potentialWell fairCoinMeasure errataCylinder6 *
          fairCoinMeasure.real (hittingTimeGtReal errataCylinder6 5)| := by
    rw [cond_measureReal_hittingTimeGtReal_errataCylinder6, potentialWell_errataCylinder6]
    have hpos : (0 : ℝ) < 27 / 32 - (7 / 8 : ℝ) *
        fairCoinMeasure.real (hittingTimeGtReal errataCylinder6 5) := by linarith
    exact lt_of_lt_of_le hpos (le_abs_self _)
  refine ⟨shortestReturn_errataCylinder6, paperSecondOrderReturns_errataCylinder6,
    mem_escapingReturnSet_errataCylinder6, secondOrderReturnTime_errataCylinder6,
    lt_of_eq_of_lt secondOrderReturnTime_errataCylinder6 (by decide),
    hmid_eq, hdiff_pos, ?_, psiError_errataWord6⟩
  rw [errataCylinder6_def, measureReal_wordCylinder_fairCoinMeasure]
  norm_num

end Erratum1

/-! ### Erratum 2: Omitted intermediate escaping returns when the remainder is positive -/

section Erratum2

/-- 32-bit binary word `(0,0,1,0)^3 (0,0,1) (0,0,1,0)^3 (0,0,1) (0,0)` with `shortestReturn = 15`
and escaping second-order return at `19`, while `paperSecondOrderReturns` equals `{31}`. -/
def errataWord32 : Fin 32 → Bool :=
  fun i ↦ decide (i.val ∈ ({2, 6, 10, 14, 17, 21, 25, 29} : Finset ℕ))

/-- Definitional unfolding of `errataWord32`. -/
lemma errataWord32_def :
    errataWord32 =
      fun i : Fin 32 ↦ decide (i.val ∈ ({2, 6, 10, 14, 17, 21, 25, 29} : Finset ℕ)) := by rfl

/-- Pointwise evaluation of `errataWord32`. -/
@[simp, grind =]
lemma errataWord32_apply (i : Fin 32) :
    errataWord32 i = decide (i.val ∈ ({2, 6, 10, 14, 17, 21, 25, 29} : Finset ℕ)) := by rfl

/-- Cylinder set of length `32` generated by `errataWord32`. -/
def errataCylinder32 : Set (ℕ → Bool) :=
  SymbolicDynamics.wordCylinder errataWord32

/-- Definitional unfolding of `errataCylinder32`. -/
lemma errataCylinder32_def :
    errataCylinder32 = SymbolicDynamics.wordCylinder errataWord32 := by rfl

private lemma errataWord32_overlap_15 :
    ∀ (i : ℕ) (hi1 : i < 32) (hi2 : i + 15 < 32),
      errataWord32 ⟨i, hi1⟩ = errataWord32 ⟨i + 15, hi2⟩ := by
  decide

private lemma errataWord32_overlap_19 :
    ∀ (i : ℕ) (hi1 : i < 32) (hi2 : i + 19 < 32),
      errataWord32 ⟨i, hi1⟩ = errataWord32 ⟨i + 19, hi2⟩ := by
  decide

private lemma errataWord32_overlap_31 :
    ∀ (i : ℕ) (hi1 : i < 32) (hi2 : i + 31 < 32),
      errataWord32 ⟨i, hi1⟩ = errataWord32 ⟨i + 31, hi2⟩ := by
  decide

private def mismatchIdx32 (j : ℕ) : ℕ :=
  if j = 4 ∨ j = 8 then 14 else if j = 12 then 6 else 2

private lemma mismatchIdx32_lt (j : ℕ) (hj1 : 1 ≤ j) (hj18 : j ≤ 18) (hj15 : j ≠ 15) :
    ∃ (h1 : mismatchIdx32 j < 32) (h2 : mismatchIdx32 j + j < 32),
      errataWord32 ⟨mismatchIdx32 j, h1⟩ ≠ errataWord32 ⟨mismatchIdx32 j + j, h2⟩ := by
  have hall : ∀ j ∈ (Finset.Icc 1 18).erase 15,
      ∃ (h1 : mismatchIdx32 j < 32) (h2 : mismatchIdx32 j + j < 32),
        errataWord32 ⟨mismatchIdx32 j, h1⟩ ≠ errataWord32 ⟨mismatchIdx32 j + j, h2⟩ := by
    decide
  exact hall j (Finset.mem_erase.mpr ⟨hj15, Finset.mem_Icc.mpr ⟨hj1, hj18⟩⟩)

private lemma errataCylinder32_inter_shift_empty {j : ℕ}
    (hj1 : 1 ≤ j) (hj18 : j ≤ 18) (hj15 : j ≠ 15) :
    errataCylinder32 ∩ (TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32 = ∅ := by
  obtain ⟨h1, h2, hne⟩ := mismatchIdx32_lt j hj1 hj18 hj15
  exact wordCylinder_inter_shift_eq_empty_of_ne (mismatchIdx32 j) h1 h2 hne

/-- The shortest positive return time of `errataCylinder32` under `fairCoinMeasure` is `15`. -/
theorem shortestReturn_errataCylinder32 :
    ProbabilityTheory.shortestReturn fairCoinMeasure errataCylinder32 = 15 := by
  rw [ProbabilityTheory.shortestReturn_def]
  refine le_antisymm (Nat.sInf_le ⟨by decide, ?_⟩)
    (le_csInf ⟨15, by decide, ?_⟩ fun j hj ↦ ?_)
  · rw [errataCylinder32_def, cond_measureReal_shift_wordCylinder_eq_pow errataWord32 (by decide)
      errataWord32_overlap_15]
    positivity
  · rw [errataCylinder32_def, cond_measureReal_shift_wordCylinder_eq_pow errataWord32 (by decide)
      errataWord32_overlap_15]
    positivity
  · by_contra hlt
    have h0 : (fairCoinMeasure[|errataCylinder32]).real
        ((TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32) = 0 :=
      cond_measureReal_shift_wordCylinder_eq_zero_of_empty errataWord32
        (errataCylinder32_inter_shift_empty hj.1 (by omega) (by omega))
    exact lt_irrefl 0 (h0 ▸ hj.2)

/-- For `errataCylinder32` (`n = 32`, `k = 15`), `paperSecondOrderReturns` is the singleton
`{31}`. -/
theorem paperSecondOrderReturns_errataCylinder32 :
    paperSecondOrderReturns fairCoinMeasure errataCylinder32 32 = {31} := by
  ext j
  rw [mem_paperSecondOrderReturns_iff, shortestReturn_errataCylinder32, Set.mem_singleton_iff]
  refine ⟨fun ⟨hlo, hhi, _⟩ ↦ by omega, fun hj ↦ ?_⟩
  subst hj
  refine ⟨by decide, by decide, ?_⟩
  rw [errataCylinder32_def, cond_measureReal_shift_wordCylinder_eq_pow errataWord32 (by decide)
    errataWord32_overlap_31]
  positivity

/-- The literal `paperSecondOrderReturnTime` of `errataCylinder32` at horizon `32` is `31`. -/
theorem paperSecondOrderReturnTime_errataCylinder32 :
    paperSecondOrderReturnTime fairCoinMeasure errataCylinder32 32 = 31 := by
  rw [paperSecondOrderReturnTime_of_nonempty
    (paperSecondOrderReturns_errataCylinder32 ▸ Set.singleton_nonempty 31),
    paperSecondOrderReturns_errataCylinder32, csInf_singleton]

/-- Index `19` lies in `escapingReturnSet fairCoinMeasure errataCylinder32`. -/
theorem mem_escapingReturnSet_errataCylinder32 :
    19 ∈ escapingReturnSet fairCoinMeasure errataCylinder32 := by
  have hdisj : Disjoint
      ((TauCeti.Probability.shift Bool)^[ProbabilityTheory.shortestReturn fairCoinMeasure
        errataCylinder32] ⁻¹' errataCylinder32)
      ((TauCeti.Probability.shift Bool)^[19] ⁻¹' errataCylinder32) := by
    rw [shortestReturn_errataCylinder32, errataCylinder32_def]
    exact disjoint_shift_preimage_wordCylinder_of_ne errataWord32 ⟨18, by decide⟩ ⟨14, by decide⟩
      (by decide) (by decide)
  exact (mem_escapingReturnSet_fairCoinMeasure_of_disjoint errataWord32 (by decide) (by decide)
    errataWord32_overlap_19 hdisj).1

/-- The true second-order return time `secondOrderReturnTime` of `errataCylinder32` is `19`. -/
theorem secondOrderReturnTime_errataCylinder32 :
    secondOrderReturnTime fairCoinMeasure errataCylinder32 = 19 := by
  rw [secondOrderReturnTime_def]
  refine le_antisymm (Nat.sInf_le mem_escapingReturnSet_errataCylinder32)
    (le_csInf ⟨19, mem_escapingReturnSet_errataCylinder32⟩ fun j hj ↦ ?_)
  by_contra hlt
  have hgt : 15 < j :=
    shortestReturn_errataCylinder32 ▸ mem_escapingReturnSet_gt_shortestReturn hj
  have hle : (fairCoinMeasure[|errataCylinder32]).real
      (((TauCeti.Probability.shift Bool)^[15] ⁻¹' errataCylinder32)ᶜ ∩
        ((TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32)) ≤
      (fairCoinMeasure[|errataCylinder32]).real
        ((TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32) :=
    measureReal_mono Set.inter_subset_right
  have h0 : (fairCoinMeasure[|errataCylinder32]).real
      ((TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32) = 0 :=
    cond_measureReal_shift_wordCylinder_eq_zero_of_empty errataWord32
      (errataCylinder32_inter_shift_empty (by omega) (by omega) (by omega))
  have hpos := (mem_escapingReturnSet_iff.mp hj).2
  rw [shortestReturn_errataCylinder32] at hpos
  linarith

/-- Conditional survival probability of `errataCylinder32` at `t = 19` equals
`1 - (1 / 2) ^ 15 - (1 / 2) ^ 19`. -/
theorem cond_measureReal_hittingTimeGtReal_errataCylinder32 :
    (fairCoinMeasure[|errataCylinder32]).real (hittingTimeGtReal errataCylinder32 19) =
      1 - (1 / 2 : ℝ) ^ 15 - (1 / 2 : ℝ) ^ 19 := by
  have hdisj : Disjoint
      ((TauCeti.Probability.shift Bool)^[15] ⁻¹' errataCylinder32)
      ((TauCeti.Probability.shift Bool)^[19] ⁻¹' errataCylinder32) :=
    disjoint_shift_preimage_wordCylinder_of_ne errataWord32 ⟨18, by decide⟩ ⟨14, by decide⟩
      (by decide) (by decide)
  have hempty : ∀ j ∈ Finset.Icc 1 19, j ≠ 15 → j ≠ 19 →
      errataCylinder32 ∩ (TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32 = ∅ := by
    intro j hj hj15 _
    rw [Finset.mem_Icc] at hj
    exact errataCylinder32_inter_shift_empty hj.1 (by omega) hj15
  exact cond_measureReal_hittingTimeGtReal_two_overlaps errataWord32 (by decide) (by decide)
    (by decide) (by decide) errataWord32_overlap_15 errataWord32_overlap_19 hdisj hempty

/-- The potential well of `errataCylinder32` under `fairCoinMeasure` equals `1 - (1 / 2) ^ 15`. -/
theorem potentialWell_errataCylinder32 :
    ProbabilityTheory.potentialWell fairCoinMeasure errataCylinder32 = 1 - (1 / 2 : ℝ) ^ 15 := by
  have hmp := measurePreserving_shift_of_isStationaryProcess isStationaryProcess_fairCoinMeasure
  have hAm := SymbolicDynamics.measurableSet_wordCylinder errataWord32
  have hA0 := measure_wordCylinder_fairCoinMeasure_ne_zero errataWord32
  have hone := ProbabilityTheory.one_sub_potentialWell_eq hmp hAm hA0
  change 1 - ProbabilityTheory.potentialWell fairCoinMeasure
      (SymbolicDynamics.wordCylinder errataWord32) =
    fairCoinMeasure.real (SymbolicDynamics.wordCylinder errataWord32 ∩
      (TauCeti.Probability.shift Bool)^[ProbabilityTheory.shortestReturn fairCoinMeasure
        (SymbolicDynamics.wordCylinder errataWord32)] ⁻¹'
        SymbolicDynamics.wordCylinder errataWord32) /
      fairCoinMeasure.real (SymbolicDynamics.wordCylinder errataWord32) at hone
  rw [errataCylinder32_def]
  have hk : ProbabilityTheory.shortestReturn fairCoinMeasure
      (SymbolicDynamics.wordCylinder errataWord32) = 15 := shortestReturn_errataCylinder32
  rw [hk, wordCylinder_inter_shift_eq_overlapWord errataWord32 (by decide) errataWord32_overlap_15,
    measureReal_wordCylinder_fairCoinMeasure, measureReal_wordCylinder_fairCoinMeasure] at hone
  have hpow : (1 / 2 : ℝ) ^ (15 + 32) / (1 / 2 : ℝ) ^ 32 = (1 / 2 : ℝ) ^ 15 := by norm_num
  linarith

/-- The repaired mixing error `psiError fairCoinMeasure errataWord32` equals `(1 / 2) ^ 14`. -/
theorem psiError_errataWord32 :
    psiError fairCoinMeasure errataWord32 = (1 / 2 : ℝ) ^ 14 := by
  rw [psiError_def, ← errataCylinder32_def, secondOrderReturnTime_errataCylinder32,
    psiMixingDelay_fairCoinMeasure, tsub_zero,
    measureReal_wordSuffix_fairCoinMeasure errataWord32 (by decide),
    psiMixingCoeff_fairCoinMeasure (by decide), ENNReal.toReal_zero, add_zero]
  norm_num

/-- **Erratum 2 counterexample**: on `errataCylinder32`, `paperSecondOrderReturns` is `{31}` and
`paperSecondOrderReturnTime = 31`, whereas `19 ∈ escapingReturnSet` gives
`secondOrderReturnTime = 19 < 32`. Using the literal `paperSecondOrderReturnTime = 31` refutes
both the return-vs-hitting bound (`4 * (M + 1) * err`) and the small-time exponential bound
(`(12 * M + 15) * err`) at `t = 19 ≤ (2 * μ(A))⁻¹`, while the repaired `psiError` satisfies both
inequalities strictly. -/
theorem erratum2_paperSecondOrderReturnTime_counterexample :
    let err_paper : ℝ :=
      (32 : ℝ) * fairCoinMeasure.real (wordSuffix errataWord32
          (paperSecondOrderReturnTime fairCoinMeasure errataCylinder32 32 -
            ProbabilityTheory.psiMixingDelay (coordProcess Bool) fairCoinMeasure)) +
        (ProbabilityTheory.psiMixingCoeff (coordProcess Bool) fairCoinMeasure 32).toReal
    ProbabilityTheory.shortestReturn fairCoinMeasure errataCylinder32 = 15 ∧
      paperSecondOrderReturns fairCoinMeasure errataCylinder32 32 = {31} ∧
      paperSecondOrderReturnTime fairCoinMeasure errataCylinder32 32 = 31 ∧
      19 ∈ escapingReturnSet fairCoinMeasure errataCylinder32 ∧
      secondOrderReturnTime fairCoinMeasure errataCylinder32 = 19 ∧
      secondOrderReturnTime fairCoinMeasure errataCylinder32 < 32 ∧
      ProbabilityTheory.psiMixingDelay (coordProcess Bool) fairCoinMeasure = 0 ∧
      psiMixingConst fairCoinMeasure = 1 ∧
      err_paper = (1 / 2 : ℝ) ^ 26 ∧
      (15 : ℝ) ≤ (19 : ℝ) ∧
      (19 : ℝ) ≤ (2 * fairCoinMeasure.real errataCylinder32)⁻¹ ∧
      4 * (psiMixingConst fairCoinMeasure + 1) * err_paper <
        |(fairCoinMeasure[|errataCylinder32]).real (hittingTimeGtReal errataCylinder32 19) -
          ProbabilityTheory.potentialWell fairCoinMeasure errataCylinder32 *
            fairCoinMeasure.real (hittingTimeGtReal errataCylinder32 19)| ∧
      (12 * psiMixingConst fairCoinMeasure + 15) * err_paper <
        |(fairCoinMeasure[|errataCylinder32]).real (hittingTimeGtReal errataCylinder32 19) -
          ProbabilityTheory.potentialWell fairCoinMeasure errataCylinder32 *
            Real.exp (-ProbabilityTheory.potentialWell fairCoinMeasure errataCylinder32 *
              fairCoinMeasure.real errataCylinder32 *
              ((19 : ℝ) -
                (ProbabilityTheory.shortestReturn fairCoinMeasure errataCylinder32 : ℝ)))| ∧
      |(fairCoinMeasure[|errataCylinder32]).real (hittingTimeGtReal errataCylinder32 19) -
        ProbabilityTheory.potentialWell fairCoinMeasure errataCylinder32 *
          fairCoinMeasure.real (hittingTimeGtReal errataCylinder32 19)| <
        4 * (psiMixingConst fairCoinMeasure + 1) * psiError fairCoinMeasure errataWord32 ∧
      |(fairCoinMeasure[|errataCylinder32]).real (hittingTimeGtReal errataCylinder32 19) -
        ProbabilityTheory.potentialWell fairCoinMeasure errataCylinder32 *
          Real.exp (-ProbabilityTheory.potentialWell fairCoinMeasure errataCylinder32 *
            fairCoinMeasure.real errataCylinder32 *
            ((19 : ℝ) -
              (ProbabilityTheory.shortestReturn fairCoinMeasure errataCylinder32 : ℝ)))| <
        (12 * psiMixingConst fairCoinMeasure + 15) * psiError fairCoinMeasure errataWord32 := by
  intro err_paper
  have hAm : MeasurableSet errataCylinder32 :=
    SymbolicDynamics.measurableSet_wordCylinder errataWord32
  have hmp := measurePreserving_shift_of_isStationaryProcess isStationaryProcess_fairCoinMeasure
  have herr_paper : err_paper = (1 / 2 : ℝ) ^ 26 := by
    dsimp [err_paper]
    rw [paperSecondOrderReturnTime_errataCylinder32, psiMixingDelay_fairCoinMeasure, tsub_zero,
      measureReal_wordSuffix_fairCoinMeasure errataWord32 (by decide),
      psiMixingCoeff_fairCoinMeasure (by decide), ENNReal.toReal_zero, add_zero]
    norm_num
  have hmeasA : fairCoinMeasure.real errataCylinder32 = (1 / 2 : ℝ) ^ 32 := by
    rw [errataCylinder32_def, measureReal_wordCylinder_fairCoinMeasure]
  have ht_le : (19 : ℝ) ≤ (2 * fairCoinMeasure.real errataCylinder32)⁻¹ := by
    rw [hmeasA]
    norm_num
  have hhit_le : fairCoinMeasure.real
      {y | ProbabilityTheory.hittingTime errataCylinder32 y ≤ (19 : ℕ∞)} ≤
      19 * (1 / 2 : ℝ) ^ 32 := by
    have hk := ProbabilityTheory.measureReal_hittingTime_le_le hmp hAm 19
    change fairCoinMeasure.real
      {y | ProbabilityTheory.hittingTime errataCylinder32 y ≤ (19 : ℕ∞)} ≤
      (19 : ℝ) * fairCoinMeasure.real errataCylinder32 at hk
    rwa [hmeasA] at hk
  have hgt19_eq : hittingTimeGtReal errataCylinder32 19 =
      {y | (19 : ℕ∞) < ProbabilityTheory.hittingTime errataCylinder32 y} :=
    hittingTimeGtReal_nat_eq errataCylinder32 19
  have hhit_ge : 1 - 19 * (1 / 2 : ℝ) ^ 32 ≤
      fairCoinMeasure.real (hittingTimeGtReal errataCylinder32 19) := by
    have hsum : fairCoinMeasure.real (hittingTimeGtReal errataCylinder32 19) +
        fairCoinMeasure.real (hittingTimeGtReal errataCylinder32 19)ᶜ = 1 := by
      linarith [probReal_compl_eq_one_sub (μ := fairCoinMeasure)
        (measurableSet_hittingTimeGtReal hAm 19)]
    have hcompl : (hittingTimeGtReal errataCylinder32 19)ᶜ =
        {y | ProbabilityTheory.hittingTime errataCylinder32 y ≤ (19 : ℕ∞)} := by
      ext y
      rw [hgt19_eq]
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [hcompl] at hsum
    linarith
  have hhit_le1 : fairCoinMeasure.real (hittingTimeGtReal errataCylinder32 19) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  set diff1 : ℝ :=
    |(fairCoinMeasure[|errataCylinder32]).real (hittingTimeGtReal errataCylinder32 19) -
      ProbabilityTheory.potentialWell fairCoinMeasure errataCylinder32 *
        fairCoinMeasure.real (hittingTimeGtReal errataCylinder32 19)|
  have hdiff1_bounds : (1 / 2 : ℝ) ^ 19 - 19 * (1 / 2 : ℝ) ^ 32 ≤ diff1 ∧
      diff1 ≤ (1 / 2 : ℝ) ^ 19 := by
    dsimp [diff1]
    rw [cond_measureReal_hittingTimeGtReal_errataCylinder32, potentialWell_errataCylinder32]
    have hpw_nonneg : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ 15 := by norm_num
    have hprod_lo : (1 - (1 / 2 : ℝ) ^ 15) * (1 - 19 * (1 / 2 : ℝ) ^ 32) ≤
        (1 - (1 / 2 : ℝ) ^ 15) *
          fairCoinMeasure.real (hittingTimeGtReal errataCylinder32 19) :=
      mul_le_mul_of_nonneg_left hhit_ge hpw_nonneg
    have hprod_hi : (1 - (1 / 2 : ℝ) ^ 15) *
        fairCoinMeasure.real (hittingTimeGtReal errataCylinder32 19) ≤
        (1 - (1 / 2 : ℝ) ^ 15) * 1 :=
      mul_le_mul_of_nonneg_left hhit_le1 hpw_nonneg
    refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hlo : (1 / 2 : ℝ) ^ 19 - 19 * (1 / 2 : ℝ) ^ 32 ≤
        (1 - (1 / 2 : ℝ) ^ 15) *
          fairCoinMeasure.real (hittingTimeGtReal errataCylinder32 19) -
        (1 - (1 / 2 : ℝ) ^ 15 - (1 / 2 : ℝ) ^ 19) := by
      linarith
    rw [abs_sub_comm]
    exact hlo.trans (le_abs_self _)
  set x : ℝ := -ProbabilityTheory.potentialWell fairCoinMeasure errataCylinder32 *
    fairCoinMeasure.real errataCylinder32 *
    ((19 : ℝ) - (ProbabilityTheory.shortestReturn fairCoinMeasure errataCylinder32 : ℝ))
  have hx_eq : x = -(1 - (1 / 2 : ℝ) ^ 15) * (1 / 2 : ℝ) ^ 30 := by
    dsimp [x]
    rw [potentialWell_errataCylinder32, hmeasA, shortestReturn_errataCylinder32]
    norm_num
  have hexp_lo : 1 - (1 / 2 : ℝ) ^ 30 ≤ Real.exp x := by
    have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have h2 : (1 : ℝ) - (1 / 2 : ℝ) ^ 30 ≤ x + 1 := by
      rw [hx_eq]
      norm_num
    exact h2.trans h1
  have hexp_hi : Real.exp x ≤ 1 := by
    rw [Real.exp_le_one_iff, hx_eq]
    norm_num
  set diff2 : ℝ :=
    |(fairCoinMeasure[|errataCylinder32]).real (hittingTimeGtReal errataCylinder32 19) -
      ProbabilityTheory.potentialWell fairCoinMeasure errataCylinder32 * Real.exp x|
  have hdiff2_bounds : (1 / 2 : ℝ) ^ 19 - (1 / 2 : ℝ) ^ 30 ≤ diff2 ∧
      diff2 ≤ (1 / 2 : ℝ) ^ 19 := by
    dsimp [diff2]
    rw [cond_measureReal_hittingTimeGtReal_errataCylinder32, potentialWell_errataCylinder32]
    have hpw_nonneg : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ 15 := by norm_num
    have hprod_lo : (1 - (1 / 2 : ℝ) ^ 15) * (1 - (1 / 2 : ℝ) ^ 30) ≤
        (1 - (1 / 2 : ℝ) ^ 15) * Real.exp x :=
      mul_le_mul_of_nonneg_left hexp_lo hpw_nonneg
    have hprod_hi : (1 - (1 / 2 : ℝ) ^ 15) * Real.exp x ≤
        (1 - (1 / 2 : ℝ) ^ 15) * 1 :=
      mul_le_mul_of_nonneg_left hexp_hi hpw_nonneg
    refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hlo : (1 / 2 : ℝ) ^ 19 - (1 / 2 : ℝ) ^ 30 ≤
        (1 - (1 / 2 : ℝ) ^ 15) * Real.exp x -
        (1 - (1 / 2 : ℝ) ^ 15 - (1 / 2 : ℝ) ^ 19) := by
      linarith
    rw [abs_sub_comm]
    exact hlo.trans (le_abs_self _)
  have hnum1 : 4 * ((1 : ℝ) + 1) * (1 / 2 : ℝ) ^ 26 < (1 / 2 : ℝ) ^ 19 - 19 * (1 / 2 : ℝ) ^ 32 := by
    norm_num
  have hnum2 : (12 * (1 : ℝ) + 15) * (1 / 2 : ℝ) ^ 26 < (1 / 2 : ℝ) ^ 19 - (1 / 2 : ℝ) ^ 30 := by
    norm_num
  have hnum3 : (1 / 2 : ℝ) ^ 19 < 4 * ((1 : ℝ) + 1) * (1 / 2 : ℝ) ^ 14 := by
    norm_num
  have hnum4 : (1 / 2 : ℝ) ^ 19 < (12 * (1 : ℝ) + 15) * (1 / 2 : ℝ) ^ 14 := by
    norm_num
  refine ⟨shortestReturn_errataCylinder32, paperSecondOrderReturns_errataCylinder32,
    paperSecondOrderReturnTime_errataCylinder32, mem_escapingReturnSet_errataCylinder32,
    secondOrderReturnTime_errataCylinder32,
    lt_of_eq_of_lt secondOrderReturnTime_errataCylinder32 (by decide),
    psiMixingDelay_fairCoinMeasure, psiMixingConst_fairCoinMeasure, herr_paper, by norm_num,
    ht_le, ?_, ?_, ?_, ?_⟩
  · rw [psiMixingConst_fairCoinMeasure, herr_paper]
    exact hnum1.trans_le hdiff1_bounds.1
  · rw [psiMixingConst_fairCoinMeasure, herr_paper]
    exact hnum2.trans_le hdiff2_bounds.1
  · rw [psiMixingConst_fairCoinMeasure, psiError_errataWord32]
    exact hdiff1_bounds.2.trans_lt hnum3
  · rw [psiMixingConst_fairCoinMeasure, psiError_errataWord32]
    exact hdiff2_bounds.2.trans_lt hnum4

/-- Counterexample to the intermediate partition step `μ_A(T_A > τ(A); T_A^{[τ(A)]} ≤ 2n) ≤
μ_A(T_A ∈ R(A)) + μ_A(n ≤ T_A ≤ τ(A) + 2n)` on `errataCylinder32` (`τ(A) = 15`, `n = 32`,
`R(A) = {31}`): trajectories hitting at `19` yield LHS `≥ (1 / 2) ^ 19`, whereas the RHS
is at most `(1 / 2) ^ 31 + 48 * (1 / 2) ^ 32 = 50 * (1 / 2) ^ 32`. -/
theorem erratum2_partition_step_counterexample :
    (fairCoinMeasure[|errataCylinder32]).real
      ((⋃ j ∈ paperSecondOrderReturns fairCoinMeasure errataCylinder32 32,
          (TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32) ∪
        (⋃ j ∈ Finset.Icc 32 79,
          (TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32)) <
    (fairCoinMeasure[|errataCylinder32]).real
      ({y | (15 : ℕ∞) < ProbabilityTheory.hittingTime errataCylinder32 y} ∩
        ((TauCeti.Probability.shift Bool)^[15] ⁻¹'
          {y | ProbabilityTheory.hittingTime errataCylinder32 y ≤ (64 : ℕ∞)})) := by
  have hAm : MeasurableSet errataCylinder32 :=
    SymbolicDynamics.measurableSet_wordCylinder errataWord32
  have hA0 := measure_wordCylinder_fairCoinMeasure_ne_zero errataWord32
  have hcond_prob : IsProbabilityMeasure fairCoinMeasure[|errataCylinder32] :=
    ProbabilityTheory.cond_isProbabilityMeasure hA0
  have h19 : (19 : ℕ∞) = ((19 : ℕ) : ℕ∞) := rfl
  have h15 : (15 : ℕ∞) = ((15 : ℕ) : ℕ∞) := rfl
  have h64 : (64 : ℕ∞) = ((64 : ℕ) : ℕ∞) := rfl
  have hsub_lhs :
      ({y | ProbabilityTheory.hittingTime errataCylinder32 y = (19 : ℕ∞)} : Set (ℕ → Bool)) ⊆
      {y | (15 : ℕ∞) < ProbabilityTheory.hittingTime errataCylinder32 y} ∩
        ((TauCeti.Probability.shift Bool)^[15] ⁻¹'
          {y | ProbabilityTheory.hittingTime errataCylinder32 y ≤ (64 : ℕ∞)}) := by
    intro y hy
    change ProbabilityTheory.hittingTime errataCylinder32 y = (19 : ℕ∞) at hy
    rw [h19, ProbabilityTheory.hittingTime_eq_iff] at hy
    refine ⟨?_, ?_⟩
    · change (15 : ℕ∞) < ProbabilityTheory.hittingTime errataCylinder32 y
      rw [h15, ProbabilityTheory.hittingTime_gt_iff]
      intro j hj1 hj15
      exact hy.2.2 j hj1 (by omega)
    · change ProbabilityTheory.hittingTime errataCylinder32
        ((TauCeti.Probability.shift Bool)^[15] y) ≤ (64 : ℕ∞)
      rw [ProbabilityTheory.hittingTime_def, h64]
      refine (sInf_le (s := (Nat.cast : ℕ → ℕ∞) ''
        {k : ℕ | 1 ≤ k ∧ (TauCeti.Probability.shift Bool)^[k]
          ((TauCeti.Probability.shift Bool)^[15] y) ∈ errataCylinder32})
        ⟨4, ⟨by decide, ?_⟩, rfl⟩).trans (by decide)
      rw [← Function.iterate_add_apply]
      exact hy.2.1
  have hlhs_eq :
      errataCylinder32 ∩ {y | ProbabilityTheory.hittingTime errataCylinder32 y = (19 : ℕ∞)} =
      errataCylinder32 ∩ (TauCeti.Probability.shift Bool)^[19] ⁻¹' errataCylinder32 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [h19, ProbabilityTheory.hittingTime_eq_iff]
    refine ⟨fun ⟨hyA, _, hy19, _⟩ ↦ ⟨hyA, hy19⟩, fun ⟨hyA, hy19⟩ ↦ ⟨hyA, by decide, hy19, ?_⟩⟩
    intro j hj1 hj19
    by_cases hj15 : j = 15
    · subst hj15
      have hdisj : Disjoint ((TauCeti.Probability.shift Bool)^[15] ⁻¹' errataCylinder32)
          ((TauCeti.Probability.shift Bool)^[19] ⁻¹' errataCylinder32) :=
        disjoint_shift_preimage_wordCylinder_of_ne errataWord32 ⟨18, by decide⟩
          ⟨14, by decide⟩ (by decide) (by decide)
      exact Set.disjoint_left.mp hdisj.symm hy19
    · intro hyj
      have hem := errataCylinder32_inter_shift_empty hj1 (by omega) hj15
      have hy_mem : y ∈ errataCylinder32 ∩
          (TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32 := ⟨hyA, hyj⟩
      rw [hem] at hy_mem
      exact Set.notMem_empty y hy_mem
  have hlhs_ge : (1 / 2 : ℝ) ^ 19 ≤
      (fairCoinMeasure[|errataCylinder32]).real
        ({y | (15 : ℕ∞) < ProbabilityTheory.hittingTime errataCylinder32 y} ∩
          ((TauCeti.Probability.shift Bool)^[15] ⁻¹'
            {y | ProbabilityTheory.hittingTime errataCylinder32 y ≤ (64 : ℕ∞)})) := by
    refine le_trans ?_ (measureReal_mono hsub_lhs)
    have hcond1 : (fairCoinMeasure[|errataCylinder32]).real
        {y | ProbabilityTheory.hittingTime errataCylinder32 y = (19 : ℕ∞)} =
        (fairCoinMeasure.real errataCylinder32)⁻¹ *
          fairCoinMeasure.real (errataCylinder32 ∩
            {y | ProbabilityTheory.hittingTime errataCylinder32 y = (19 : ℕ∞)}) := by
      rw [measureReal_def, ProbabilityTheory.cond_apply hAm fairCoinMeasure, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    have hc := cond_measureReal_shift_wordCylinder_eq_pow errataWord32 (by decide)
      errataWord32_overlap_19
    rw [← errataCylinder32_def, measureReal_def, ProbabilityTheory.cond_apply hAm fairCoinMeasure,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def] at hc
    rw [hcond1, hlhs_eq, hc]
  have hrhs_le :
      (fairCoinMeasure[|errataCylinder32]).real
        ((⋃ j ∈ paperSecondOrderReturns fairCoinMeasure errataCylinder32 32,
            (TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32) ∪
          (⋃ j ∈ Finset.Icc 32 79,
            (TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32)) ≤
      50 * (1 / 2 : ℝ) ^ 32 := by
    rw [paperSecondOrderReturns_errataCylinder32]
    have hU31 : (⋃ j ∈ ({31} : Set ℕ),
        (TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32) =
        (TauCeti.Probability.shift Bool)^[31] ⁻¹' errataCylinder32 := by
      simp
    rw [hU31]
    refine (measureReal_union_le _ _).trans ?_
    have hm31 : (fairCoinMeasure[|errataCylinder32]).real
        ((TauCeti.Probability.shift Bool)^[31] ⁻¹' errataCylinder32) = (1 / 2 : ℝ) ^ 31 := by
      rw [errataCylinder32_def]
      exact cond_measureReal_shift_wordCylinder_eq_pow errataWord32 (by decide)
        errataWord32_overlap_31
    have hmp := measurePreserving_shift_of_isStationaryProcess isStationaryProcess_fairCoinMeasure
    have hphi_zero :
        ProbabilityTheory.phiMixingCoeff (fun k (y : ℕ → Bool) ↦ y k) fairCoinMeasure 1 = 0 :=
      phiMixingCoeff_fairCoinMeasure le_rfl
    have hm_ge32 : ∀ j ∈ Finset.Icc 32 79,
        (fairCoinMeasure[|errataCylinder32]).real
          ((TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32) = (1 / 2 : ℝ) ^ 32 := by
      intro j hj
      have hj32 : 32 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_meas : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess Bool)
          (31 + 1)] ((TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32) :=
        ProbabilityTheory.processFutureSigma_anti (coordProcess Bool) (by omega) _
          (ProbabilityTheory.measurableSet_processFutureSigma_preimage_shift j hAm)
      have hphi := ProbabilityTheory.abs_cond_sub_le_phiMixingCoeff
        (ProbabilityTheory.measurableSet_processPastSigma_wordCylinder errataWord32) hAm hA0 hj_meas
      rw [hphi_zero, abs_nonpos_iff, sub_eq_zero, ← errataCylinder32_def] at hphi
      rw [hphi, (hmp.iterate j).measureReal_preimage hAm.nullMeasurableSet, errataCylinder32_def,
        measureReal_wordCylinder_fairCoinMeasure]
    have hsum_le : (fairCoinMeasure[|errataCylinder32]).real
        (⋃ j ∈ Finset.Icc 32 79,
          (TauCeti.Probability.shift Bool)^[j] ⁻¹' errataCylinder32) ≤
        48 * (1 / 2 : ℝ) ^ 32 := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      rw [Finset.sum_congr rfl hm_ge32]
      simp [Nat.card_Icc]
    have hpow31 : (1 / 2 : ℝ) ^ 31 + 48 * (1 / 2 : ℝ) ^ 32 = 50 * (1 / 2 : ℝ) ^ 32 := by norm_num
    linarith
  have hnum : (50 : ℝ) * (1 / 2 : ℝ) ^ 32 < (1 / 2 : ℝ) ^ 19 := by norm_num
  linarith

end Erratum2

/-! ### Erratum 3: Tail rate of summable antitone sequences -/

section Erratum3

private def spikeTerm (k g : ℕ) : ℝ :=
  if g ≤ 2 ^ (2 ^ (k + 2)) then (1 / 2 : ℝ) ^ k / ((2 ^ (2 ^ (k + 2)) + 1 : ℕ) : ℝ) else 0

private lemma spikeTerm_nonneg (k g : ℕ) : 0 ≤ spikeTerm k g := by
  dsimp [spikeTerm]
  split_ifs
  · positivity
  · exact le_rfl

private lemma spikeTerm_antitone (k : ℕ) : Antitone (spikeTerm k) := by
  intro g₁ g₂ hg
  dsimp [spikeTerm]
  set M : ℕ := 2 ^ (2 ^ (k + 2))
  change (if g₂ ≤ M then (1 / 2 : ℝ) ^ k / ((M + 1 : ℕ) : ℝ) else 0) ≤
    (if g₁ ≤ M then (1 / 2 : ℝ) ^ k / ((M + 1 : ℕ) : ℝ) else 0)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · positivity
  · exact le_rfl

private lemma summable_spikeTerm_row (k : ℕ) : Summable (spikeTerm k) := by
  refine summable_of_ne_finset_zero (s := Finset.range (2 ^ (2 ^ (k + 2)) + 1)) fun g hg ↦ ?_
  rw [Finset.mem_range, not_lt] at hg
  dsimp [spikeTerm]
  rw [ite_eq_right]
  intro hle
  omega

private lemma tsum_spikeTerm_row (k : ℕ) : ∑' g : ℕ, spikeTerm k g = (1 / 2 : ℝ) ^ k := by
  have hsupp : ∀ g ∉ Finset.range (2 ^ (2 ^ (k + 2)) + 1), spikeTerm k g = 0 := fun g hg ↦ by
    rw [Finset.mem_range, not_lt] at hg
    dsimp [spikeTerm]
    rw [ite_eq_right]
    intro hle
    omega
  rw [tsum_eq_sum hsupp]
  have hcongr : ∀ g ∈ Finset.range (2 ^ (2 ^ (k + 2)) + 1),
      spikeTerm k g = (1 / 2 : ℝ) ^ k / ((2 ^ (2 ^ (k + 2)) + 1 : ℕ) : ℝ) := fun g hg ↦ by
    rw [Finset.mem_range] at hg
    dsimp [spikeTerm]
    rw [ite_eq_left]
    omega
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpos : ((2 ^ (2 ^ (k + 2)) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma summable_spikeTerm_prod : Summable (fun x : ℕ × ℕ ↦ spikeTerm x.1 x.2) := by
  refine (summable_prod_of_nonneg fun x ↦ spikeTerm_nonneg x.1 x.2).mpr
    ⟨summable_spikeTerm_row, ?_⟩
  simpa [tsum_spikeTerm_row] using summable_geometric_two

private lemma summable_spikeTerm_col (g : ℕ) : Summable (fun k ↦ spikeTerm k g) :=
  ((summable_prod_of_nonneg fun x : ℕ × ℕ ↦ spikeTerm_nonneg x.2 x.1).mp
    summable_spikeTerm_prod.prod_symm).1 g

private lemma summable_tsum_spikeTerm : Summable (fun g ↦ ∑' k : ℕ, spikeTerm k g) :=
  ((summable_prod_of_nonneg fun x : ℕ × ℕ ↦ spikeTerm_nonneg x.2 x.1).mp
    summable_spikeTerm_prod.prod_symm).2

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ 2 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hlog : (1 : ℝ) < Real.log ((2 : ℝ) ^ 2) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

/-- **Erratum 3 counterexample**: there exists a strictly positive, antitone, summable sequence
`φ : ℕ → ℝ` such that `1 / (g * Real.log g) < φ g` for arbitrarily large `g : ℕ`. -/
theorem exists_summable_antitone_pos_not_eventually_le_inv_mul_log :
    ∃ φ : ℕ → ℝ,
      Summable φ ∧
      Antitone φ ∧
      (∀ g : ℕ, 0 < φ g) ∧
      ∀ N : ℕ, ∃ g ≥ N, 2 ≤ g ∧ 1 / ((g : ℝ) * Real.log g) < φ g := by
  refine ⟨fun g ↦ (1 / 2 : ℝ) ^ g + ∑' k : ℕ, spikeTerm k g, ?_, ?_, ?_, ?_⟩
  · exact summable_geometric_two.add summable_tsum_spikeTerm
  · intro g₁ g₂ hg
    refine add_le_add ?_ ((summable_spikeTerm_col g₂).tsum_le_tsum
      (fun k ↦ spikeTerm_antitone k hg) (summable_spikeTerm_col g₁))
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) hg
  · intro g
    have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ g := by positivity
    have h2 : (0 : ℝ) ≤ ∑' k : ℕ, spikeTerm k g := tsum_nonneg fun k ↦ spikeTerm_nonneg k g
    linarith
  · intro N
    set m : ℕ := 2 ^ (N + 2)
    set g : ℕ := 2 ^ m
    have hm_ge : N + 2 ≤ m := (Nat.lt_two_pow_self (n := N + 2)).le
    have hg_ge : m ≤ g := (Nat.lt_two_pow_self (n := m)).le
    have hg16 : 16 ≤ g := by
      have hm4 : 4 ≤ m := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (N + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm4
    refine ⟨g, by omega, by omega, ?_⟩
    have hlog_eq : Real.log (g : ℝ) = (m : ℝ) * Real.log 2 := by
      have hg_eq : (g : ℝ) = (2 : ℝ) ^ m := by push_cast [g]; rfl
      rw [hg_eq, Real.log_pow]
    have hm_eq : (m : ℝ) = 4 * (2 : ℝ) ^ N := by
      push_cast [m]
      rw [pow_add]
      ring
    have hlog_gt : 2 * (2 : ℝ) ^ N < Real.log (g : ℝ) := by
      rw [hlog_eq, hm_eq]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      nlinarith [one_half_lt_log_two]
    have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
    have hden_gt : ((g + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N < (g : ℝ) * Real.log (g : ℝ) := by
      have hg1_le : ((g + 1 : ℕ) : ℝ) ≤ 2 * (g : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 1 ≤ g)
        linarith
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      calc ((g + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N ≤ (2 * (g : ℝ)) * (2 : ℝ) ^ N :=
            mul_le_mul_of_nonneg_right hg1_le hpow_pos.le
        _ = (g : ℝ) * (2 * (2 : ℝ) ^ N) := by ring
        _ < (g : ℝ) * Real.log (g : ℝ) := mul_lt_mul_of_pos_left hlog_gt hg_pos
    have hnum_pos : (0 : ℝ) < ((g + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N := by positivity
    have hinv_lt : 1 / ((g : ℝ) * Real.log (g : ℝ)) < spikeTerm N g := by
      have hrec := one_div_lt_one_div_of_lt hnum_pos hden_gt
      have hsp : spikeTerm N g = 1 / (((g + 1 : ℕ) : ℝ) * (2 : ℝ) ^ N) := by
        dsimp [spikeTerm, g, m]
        rw [ite_eq_left]
        · have hpow_ne : (2 : ℝ) ^ N ≠ 0 := by positivity
          have hg_ne : ((2 ^ (2 ^ (N + 2)) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
          rw [← mul_pow]
          norm_num
        · exact le_rfl
      rwa [hsp]
    have hle_tsum : spikeTerm N g ≤ ∑' k : ℕ, spikeTerm k g :=
      (summable_spikeTerm_col g).le_tsum N fun k _ ↦ spikeTerm_nonneg k g
    have hgeom_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ g := by positivity
    linarith

end Erratum3

end Papers.arxiv_2101_12381

end
