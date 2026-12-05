module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.ChernoffErrataSim

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Concentration Statement Discrepancies for RSDFO (`arXiv:2102.12016`)

Genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 2)` and product Bernoulli `Measure`
spaces to the literal concentration statement of `` (`dfbgn.tex` lines 719,
769, 777–778) in Cartis and Roberts, *Scalable Subspace Methods for Derivative-Free Nonlinear
Least-Squares Optimization*: passing from `#(A) + (1 - α)/(1 + α) ≤ ((1 - α)/(1 + α))(K + 1)` to
`#(A) + 1 ≤ (1 - α)(K + 1)` replaces `(1 - α)/(1 + α)` by the larger factor `1 - α`, allowing
valid repaired `IsRSDFOTrajectory` realizations satisfying `` to violate the
literal tail bound (`exists_literal_lem_chernoff_counterexample`).

## Main declarations

- `Papers.arxiv_2102_12016.exists_literal_lem_chernoff_counterexample`
  (companion algebraic identity counterexample `chernoff_alpha_typo_counterexample` lives in
  `Papers/arxiv_2102_12016/ChernoffErrataSim.lean`)

## Source correspondence

- `dfbgn.tex` (`arXiv:2102.12016`):
  - `` (lines 716–781): `exists_literal_lem_chernoff_counterexample`.

## Formalization Notes

Witnesses the literal `` threshold discrepancy; the repaired concentration
bound with threshold `((1 - α)/(1 + α))(K + 1)` is proved in
`Papers/arxiv_2102_12016/ChernoffConcentration.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_12016

section Erratum3Chernoff

private def agreeBelow (m : ℕ) (ω ω' : Fin chernoffN → Bool) : Prop :=
  ∀ i : Fin chernoffN, i.1 < m → ω i = ω' i

private lemma simRun_mono_j (ω : Fin chernoffN → Bool) {m k : ℕ} (hmk : m ≤ k) :
    (simRun ω m).j ≤ (simRun ω k).j := by
  induction hmk with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_; rw [simRun_succ]; exact simStep_j_ge ω (simRun ω k)

private lemma simRun_j_le (ω : Fin chernoffN → Bool) (k : ℕ) : (simRun ω k).j ≤ k := by
  induction k with
  | zero => simp [simRun_zero]
  | succ k ih =>
    rw [simRun_succ]; have := simStep_j_le_succ ω (simRun ω k); omega

private lemma simRun_eq_of_agreeBelow (k : ℕ) (ω ω' : Fin chernoffN → Bool)
    (hagree : agreeBelow (simRun ω k).j ω ω') :
    ∀ m ≤ k, simRun ω m = simRun ω' m ∧
      (m < k → chernoffTraj ω m = chernoffTraj ω' m) := by
  induction k with
  | zero =>
    intro m hm; obtain rfl : m = 0 := Nat.le_zero.mp hm
    exact ⟨(simRun_zero ω).trans (simRun_zero ω').symm, fun hlt ↦ absurd hlt (Nat.not_lt_zero 0)⟩
  | succ k ih =>
    have hprev := ih fun i hi ↦ hagree i (lt_of_lt_of_le hi (simRun_mono_j ω (Nat.le_succ k)))
    have hsim_k : simRun ω k = simRun ω' k := (hprev k le_rfl).1
    have hcoin : (simRun ω k).cm = false → ∀ hj : (simRun ω k).j < chernoffN,
        ω ⟨(simRun ω k).j, hj⟩ = ω' ⟨(simRun ω k).j, hj⟩ := by
      intro hcm_f hj
      have hj_succ : (simRun ω (k + 1)).j = (simRun ω k).j + 1 := by
        rw [simRun_succ]; exact simStep_j_of_not_cm_of_lt ω hcm_f hj
      exact hagree ⟨(simRun ω k).j, hj⟩ (by dsimp only; omega)
    have hpair := simStep_and_stateOfSim_eq_of_coin_eq ω ω' (simRun ω k) hcoin
    have hstep_eq : simRun ω (k + 1) = simRun ω' (k + 1) ∧
        chernoffTraj ω k = chernoffTraj ω' k := by
      rw [simRun_succ, simRun_succ, chernoffTraj_def, chernoffTraj_def, ← hsim_k]
      exact hpair
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hm_lt
    · exact ⟨hstep_eq.1, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
    · have hm_le : m ≤ k := Nat.lt_succ_iff.mp hm_lt
      refine ⟨(hprev m hm_le).1, fun _ ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hm_le with rfl | hm_lt'
      · exact hstep_eq.2
      · exact (hprev m hm_le).2 hm_lt'

private lemma not_wellAligned_e1 {t : ℝ} (ht : 0 < t) :
    ¬ IsWellAligned errataParams1.αQ (quadObj 2) (unitCol 2 1) (t • EuclideanSpace.single 0 1) := by
  rw [isWellAligned_quadObj_unitCol_iff]
  have hx1 : (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by simp
  have hxnorm : ‖t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = t := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg ht.le]
  rw [hx1, hxnorm, abs_zero, errataParams1_αQ]; linarith

private lemma chernoffTraj_sketch_assumptions (k : ℕ)
    (S : Set (Fin k → RSDFOState 2 1)) :
    let H : Set (Fin chernoffN → Bool) := (fun ω (i : Fin k) ↦ chernoffTraj ω i) ⁻¹' S
    H ⊆ {ω | (chernoffTraj ω k).checkModel = false} →
      (1 / 2 : ℝ) * chernoffP.real H ≤ chernoffP.real (H ∩ {ω | IsWellAligned
        errataParams1.αQ (quadObj 2) (chernoffTraj ω k).Q (chernoffTraj ω k).x}) ∧
      (k ≤ chernoffK →
        (1 / 2 : ℝ) * chernoffP.real H = chernoffP.real (H ∩ {ω | IsWellAligned
          errataParams1.αQ (quadObj 2) (chernoffTraj ω k).Q (chernoffTraj ω k).x})) := by
  intro H hH_sub
  let A : Set (Fin chernoffN → Bool) :=
    {ω | IsWellAligned errataParams1.αQ (quadObj 2) (chernoffTraj ω k).Q (chernoffTraj ω k).x}
  let H₀ : Set (Fin chernoffN → Bool) := H ∩ {ω | chernoffN ≤ (simRun ω k).j}
  let Hj (j₀ : Fin chernoffN) : Set (Fin chernoffN → Bool) := H ∩ {ω | (simRun ω k).j = j₀.1}
  have hpart : H = H₀ ∪ ⋃ j₀ : Fin chernoffN, Hj j₀ := by
    ext ω; simp only [H₀, Hj, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω; by_cases hj : (simRun ω k).j < chernoffN
      · exact Or.inr ⟨⟨(simRun ω k).j, hj⟩, hω, rfl⟩
      · exact Or.inl ⟨hω, not_lt.mp hj⟩
    · rintro (⟨hω, _⟩ | ⟨j₀, hω, _⟩) <;> exact hω
  have hpartA : H ∩ A = (H₀ ∩ A) ∪ ⋃ j₀ : Fin chernoffN, (Hj j₀ ∩ A) := by
    rw [hpart, Set.union_inter_distrib_right, Set.iUnion_inter]
  have hH₀_sub : H₀ ⊆ H₀ ∩ A := fun ω hω₀ ↦ by
    refine ⟨hω₀, ?_⟩
    have hcm : (simRun ω k).cm = false := by
      have h : (chernoffTraj ω k).checkModel = false := hH_sub hω₀.1
      rwa [chernoffTraj_def, stateOfSim_cm] at h
    have hnotj : ¬ (simRun ω k).j < chernoffN := not_lt.mpr hω₀.2
    dsimp [A]
    rw [chernoffTraj_def, stateOfSim_Q_of_not_cm_of_not_lt ω hcm hnotj, stateOfSim_x,
      isWellAligned_quadObj_unitCol_iff]
    simp [norm_smul, PiLp.norm_single]; linarith [abs_nonneg (simRun ω k).t]
  have hH₀_eq : chernoffP (H₀ ∩ A) = chernoffP H₀ :=
    le_antisymm (measure_mono Set.inter_subset_left) (measure_mono hH₀_sub)
  have hHj_eq : ∀ j₀ : Fin chernoffN,
      chernoffP (Hj j₀ ∩ A) = (1 / 2 : ℝ≥0∞) * chernoffP (Hj j₀) := by
    intro j₀
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin chernoffN ↦ Bool) j₀
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin chernoffN ↦ uniformOn (Set.univ : Set Bool)) j₀
    let B : Set (Fin 28999 → Bool) := {y | e.symm (false, y) ∈ Hj j₀}
    have hHj_pre : Hj j₀ = e ⁻¹' (Set.univ ×ˢ B) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, B, Set.mem_ofPred_eq]
      have hagree : agreeBelow j₀.1 ω (e.symm (false, (e ω).2)) := fun i hi ↦ by
        obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq (Fin.ne_of_lt hi); subst hk'
        change ω (j₀.succAbove k') = e.symm (false, fun m ↦ ω (j₀.succAbove m)) (j₀.succAbove k')
        simp [e]
      constructor
      · intro hω
        have hj_eq : (simRun ω k).j = j₀.1 := hω.2
        have heq := simRun_eq_of_agreeBelow k ω (e.symm (false, (e ω).2)) (hj_eq ▸ hagree)
        refine ⟨?_, ?_⟩
        · have hfun : (fun i : Fin k ↦ chernoffTraj (e.symm (false, (e ω).2)) i) =
              fun i : Fin k ↦ chernoffTraj ω i := by ext1 i; exact ((heq i.1 i.2.le).2 i.2).symm
          change (fun i : Fin k ↦ chernoffTraj (e.symm (false, (e ω).2)) i) ∈ S
          rw [hfun]; exact hω.1
        · change (simRun (e.symm (false, (e ω).2)) k).j = j₀.1
          rw [← (heq k le_rfl).1]; exact hj_eq
      · intro hω'
        have hj_eq : (simRun (e.symm (false, (e ω).2)) k).j = j₀.1 := hω'.2
        have heq := simRun_eq_of_agreeBelow k (e.symm (false, (e ω).2)) ω
          (hj_eq ▸ fun i hi ↦ (hagree i hi).symm)
        refine ⟨?_, ?_⟩
        · have hfun : (fun i : Fin k ↦ chernoffTraj ω i) =
              fun i : Fin k ↦ chernoffTraj (e.symm (false, (e ω).2)) i := by
            ext1 i; exact ((heq i.1 i.2.le).2 i.2).symm
          change (fun i : Fin k ↦ chernoffTraj ω i) ∈ S
          rw [hfun]; exact hω'.1
        · change (simRun ω k).j = j₀.1
          rw [← (heq k le_rfl).1]; exact hj_eq
    have hHjA_pre : Hj j₀ ∩ A = e ⁻¹' ({true} ×ˢ B) := by
      rw [hHj_pre]; ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
        Set.mem_singleton_iff, B, Set.mem_ofPred_eq]
      by_cases hB : e.symm (false, (e ω).2) ∈ Hj j₀
      · have hω_Hj : ω ∈ Hj j₀ := by rw [hHj_pre]; exact ⟨Set.mem_univ _, hB⟩
        have hcm : (simRun ω k).cm = false := by
          have h : (chernoffTraj ω k).checkModel = false := hH_sub hω_Hj.1
          rwa [chernoffTraj_def, stateOfSim_cm] at h
        have hj_lt : (simRun ω k).j < chernoffN := by rw [hω_Hj.2]; exact j₀.2
        have hidx : (⟨(simRun ω k).j, hj_lt⟩ : Fin chernoffN) = j₀ := Fin.ext hω_Hj.2
        have ht_pos : 0 < (simRun ω k).t := by
          have := (simRun_invariants ω k).2.2.1
          have : ((simRun ω k).j : ℝ) ≤ 29000 := by exact_mod_cast hj_lt.le
          linarith
        have hA_iff : ω ∈ A ↔ (e ω).1 = true := by
          dsimp [A]; rw [chernoffTraj_def, stateOfSim_x]
          have he1 : (e ω).1 = ω j₀ := rfl
          rw [he1]
          by_cases hbit : ω j₀ = true
          · have hωt : ω ⟨(simRun ω k).j, hj_lt⟩ = true := by simpa [hidx] using hbit
            rw [stateOfSim_Q_of_not_cm_of_lt_true ω hcm hj_lt hωt,
              isWellAligned_quadObj_unitCol_iff]
            simp only [hbit, iff_true]
            simp [norm_smul, PiLp.norm_single]; linarith [abs_nonneg (simRun ω k).t]
          · have hωf : ω ⟨(simRun ω k).j, hj_lt⟩ = false :=
              Bool.eq_false_iff.mpr (by simpa [hidx] using hbit)
            rw [stateOfSim_Q_of_not_cm_of_lt_false ω hcm hj_lt hωf]
            exact ⟨fun h ↦ absurd h (not_wellAligned_e1 ht_pos), fun h ↦ absurd h hbit⟩
        exact ⟨fun ⟨_, hA⟩ ↦ ⟨hA_iff.mp hA, hB⟩, fun ⟨he, _⟩ ↦ ⟨hB, hA_iff.mpr he⟩⟩
      · exact ⟨fun ⟨hB', _⟩ ↦ absurd hB' hB, fun ⟨_, hB'⟩ ↦ absurd hB' hB⟩
    have hμ_Hj : chernoffP (Hj j₀) =
        (Measure.pi fun i : Fin 28999 ↦ uniformOn (Set.univ : Set Bool)) B := by
      rw [hHj_pre, chernoffP_def, hmp.measure_preimage
          (MeasurableSet.univ.prod MeasurableSet.of_discrete).nullMeasurableSet,
        Measure.prod_prod, measure_univ, one_mul]
    have hμ_HjA : chernoffP (Hj j₀ ∩ A) = (1 / 2 : ℝ≥0∞) *
        (Measure.pi fun i : Fin 28999 ↦ uniformOn (Set.univ : Set Bool)) B := by
      rw [hHjA_pre, chernoffP_def, hmp.measure_preimage
          ((measurableSet_singleton true).prod MeasurableSet.of_discrete).nullMeasurableSet,
        Measure.prod_prod]
      have hhalf : uniformOn (Set.univ : Set Bool) {true} = (1 / 2 : ℝ≥0∞) := by
        rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
        simp [one_div]
      rw [hhalf]
    rw [hμ_Hj, hμ_HjA]
  have hdisj_j : Pairwise (fun j₁ j₂ : Fin chernoffN ↦ Disjoint (Hj j₁) (Hj j₂)) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Fin.ext (h1.2.symm.trans h2.2))
  have hdisj_0 : Disjoint H₀ (⋃ j₀ : Fin chernoffN, Hj j₀) := by
    rw [Set.disjoint_left]; intro ω h1 h2; rw [Set.mem_iUnion] at h2
    obtain ⟨j₀, h2⟩ := h2
    have hlt : j₀.1 < chernoffN := j₀.2
    have heq : (simRun ω k).j = j₀.1 := h2.2
    have hge : chernoffN ≤ (simRun ω k).j := h1.2
    omega
  have hdisjA_j : Pairwise (fun j₁ j₂ : Fin chernoffN ↦ Disjoint (Hj j₁ ∩ A) (Hj j₂ ∩ A)) :=
    fun j₁ j₂ hne ↦ (hdisj_j hne).mono Set.inter_subset_left Set.inter_subset_left
  have hdisjA_0 : Disjoint (H₀ ∩ A) (⋃ j₀ : Fin chernoffN, (Hj j₀ ∩ A)) :=
    hdisj_0.mono Set.inter_subset_left (Set.iUnion_mono fun _ ↦ Set.inter_subset_left)
  have hm_H : chernoffP H = chernoffP H₀ + ∑ j₀ : Fin chernoffN, chernoffP (Hj j₀) := by
    conv_lhs => rw [hpart]
    rw [measure_union hdisj_0 MeasurableSet.of_discrete,
      measure_iUnion hdisj_j (fun _ ↦ MeasurableSet.of_discrete), tsum_fintype]
  have hm_HA : chernoffP (H ∩ A) =
      chernoffP (H₀ ∩ A) + ∑ j₀ : Fin chernoffN, chernoffP (Hj j₀ ∩ A) := by
    conv_lhs => rw [hpartA]
    rw [measure_union hdisjA_0 MeasurableSet.of_discrete,
      measure_iUnion hdisjA_j (fun _ ↦ MeasurableSet.of_discrete), tsum_fintype]
  have hsum_eq : ∑ j₀ : Fin chernoffN, chernoffP (Hj j₀ ∩ A) =
      (1 / 2 : ℝ≥0∞) * ∑ j₀ : Fin chernoffN, chernoffP (Hj j₀) := by
    simp_rw [hHj_eq, ← Finset.mul_sum]
  have hhalf_le : (1 / 2 : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hENN_le : (1 / 2 : ℝ≥0∞) * chernoffP H ≤ chernoffP (H ∩ A) := by
    rw [hm_H, hm_HA, hH₀_eq, hsum_eq, mul_add]
    have hmul : (1 / 2 : ℝ≥0∞) * chernoffP H₀ ≤ chernoffP H₀ := by
      simpa [one_mul] using mul_le_mul_left hhalf_le (chernoffP H₀)
    exact add_le_add_left hmul _
  have hreal_le : (1 / 2 : ℝ) * chernoffP.real H ≤ chernoffP.real (H ∩ A) := by
    have hto := ENNReal.toReal_mono (measure_ne_top chernoffP _) hENN_le
    rwa [ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
      ← measureReal_def, ← measureReal_def] at hto
  refine ⟨hreal_le, fun hk_le ↦ ?_⟩
  have hH₀_empty : H₀ = ∅ := by
    ext ω; simp only [H₀, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hj⟩
    have hj_le : (simRun ω k).j ≤ k := simRun_j_le ω k
    rw [chernoffK_eq] at hk_le; rw [chernoffN_eq] at hj; omega
  have hENN_eq : (1 / 2 : ℝ≥0∞) * chernoffP H = chernoffP (H ∩ A) := by
    rw [hm_H, hm_HA, hH₀_empty, Set.empty_inter, measure_empty, zero_add, zero_add, hsum_eq]
  have hto := congrArg ENNReal.toReal hENN_eq
  rw [ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num] at hto
  exact hto

private noncomputable def coinCount (ω : Fin chernoffN → Bool) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, if h : i < chernoffN then (if ω ⟨i, h⟩ then 1 else 0) else 0

private lemma simRun_step_count (ω : Fin chernoffN → Bool) {k : ℕ} (hk : k ≤ chernoffN) :
    (k : ℤ) = 2 * ((simRun ω k).j : ℤ) - (coinCount ω (simRun ω k).j : ℤ) -
      (if (simRun ω k).cm then 1 else 0) := by
  induction k with
  | zero => simp [simRun_zero, coinCount]
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    have hj_le : (simRun ω k).j ≤ k := simRun_j_le ω k
    by_cases hcm : (simRun ω k).cm = true
    · have hnext : simRun ω (k + 1) =
          { t := (simRun ω k).t, Δ := (1 / 2 : ℝ) * (simRun ω k).Δ, cm := false,
            j := (simRun ω k).j } := by
        rw [simRun_succ]; exact simStep_of_cm ω hcm
      rw [hnext]
      simp only [hcm, ↓reduceIte, Bool.false_eq_true] at hprev ⊢; omega
    · have hcm_f : (simRun ω k).cm = false := Bool.eq_false_iff.mpr hcm
      have hj_lt : (simRun ω k).j < chernoffN := lt_of_le_of_lt hj_le hk
      have hcc : coinCount ω ((simRun ω k).j + 1) =
          coinCount ω (simRun ω k).j + if ω ⟨(simRun ω k).j, hj_lt⟩ then 1 else 0 := by
        simp only [coinCount, Finset.sum_range_succ, hj_lt, ↓reduceDIte]
      have hprev' : (k : ℤ) = 2 * ((simRun ω k).j : ℤ) - (coinCount ω (simRun ω k).j : ℤ) := by
        simpa [ite_eq_right hcm] using hprev
      by_cases hω : ω ⟨(simRun ω k).j, hj_lt⟩ = true
      · have hnext : simRun ω (k + 1) =
            SimState.mk ((simRun ω k).t - (simRun ω k).Δ) (min (64 * (simRun ω k).Δ) 10)
              false ((simRun ω k).j + 1) := by
          rw [simRun_succ]; exact simStep_of_cm_false_lt_true ω hcm_f hj_lt hω
        rw [hnext, hcc, ite_eq_left hω]; simp; omega
      · have hω_f : ω ⟨(simRun ω k).j, hj_lt⟩ = false := Bool.eq_false_iff.mpr hω
        have hnext : simRun ω (k + 1) =
            SimState.mk (simRun ω k).t ((1 / 2 : ℝ) * (simRun ω k).Δ)
              true ((simRun ω k).j + 1) := by
          rw [simRun_succ]; exact simStep_of_cm_false_lt_false ω hcm_f hj_lt hω_f
        rw [hnext, hcc, ite_eq_right hω]; simp; omega

private lemma alignedSet_card_le_of_coinCount_le (ω : Fin chernoffN → Bool)
    (hS : coinCount ω chernoffJ ≤ 11000) :
    (alignedSet errataParams1 (quadObj 2) (chernoffTraj ω) chernoffK).card ≤ 11000 := by
  let S_true : Finset (Fin chernoffJ) :=
    Finset.univ.filter fun j : Fin chernoffJ ↦
      ω ⟨j.1, lt_trans j.2 (by decide : chernoffJ < chernoffN)⟩ = true
  have hS_card : S_true.card = coinCount ω chernoffJ := by
    rw [coinCount]
    have hsum : ∑ j : Fin chernoffJ,
          (if ω ⟨j.1, lt_trans j.2 (by decide : chernoffJ < chernoffN)⟩ = true then 1 else 0) =
        ∑ i ∈ Finset.range chernoffJ,
          if h : i < chernoffN then (if ω ⟨i, h⟩ then 1 else 0) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range fun i ↦
        if h : i < chernoffN then (if ω ⟨i, h⟩ then 1 else 0) else 0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjN : j.1 < chernoffN := lt_trans j.2 (by decide : chernoffJ < chernoffN)
      simp [hjN]
    rw [Finset.card_filter, hsum]
  have hmap_into : ∀ k ∈ alignedSet errataParams1 (quadObj 2) (chernoffTraj ω) chernoffK,
      (simRun ω k).cm = false ∧ ∃ h : (simRun ω k).j < chernoffJ,
        (⟨(simRun ω k).j, h⟩ : Fin chernoffJ) ∈ S_true := by
    intro k hk; rw [mem_alignedSet_iff] at hk; rcases hk with ⟨hk_le, halign⟩
    have hcm_f : (simRun ω k).cm = false := by
      by_contra hcm_ne
      have hcm_t : (simRun ω k).cm = true := Bool.eq_true_of_not_eq_false hcm_ne
      have hj_le : (simRun ω k).j ≤ chernoffK := (simRun_j_le ω k).trans hk_le
      have ht_pos : 0 < (simRun ω k).t := by
        have := (simRun_invariants ω k).2.2.1
        have : ((simRun ω k).j : ℝ) ≤ 28999 := by exact_mod_cast hj_le
        linarith
      rw [chernoffTraj_def, stateOfSim_Q_of_cm ω hcm_t, stateOfSim_x] at halign
      exact not_wellAligned_e1 ht_pos halign
    have hkN : k ≤ chernoffN := le_trans hk_le (by decide : chernoffK ≤ chernoffN)
    have hsc := simRun_step_count ω hkN
    rw [hcm_f] at hsc; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hsc
    have hj_ltJ : (simRun ω k).j < chernoffJ := by
      by_contra hgeJ; have hj_ge : chernoffJ ≤ (simRun ω k).j := not_lt.mp hgeJ
      have hsplit : coinCount ω (simRun ω k).j = coinCount ω chernoffJ +
          ∑ i ∈ Finset.Ico chernoffJ (simRun ω k).j,
            if h : i < chernoffN then (if ω ⟨i, h⟩ then 1 else 0) else 0 := by
        rw [coinCount, coinCount, ← Finset.sum_range_add_sum_Ico _ hj_ge]
      have htail : ∑ i ∈ Finset.Ico chernoffJ (simRun ω k).j,
          (if h : i < chernoffN then (if ω ⟨i, h⟩ then 1 else 0) else 0) ≤
          (simRun ω k).j - chernoffJ := by
        calc
          _ ≤ ∑ _i ∈ Finset.Ico chernoffJ (simRun ω k).j, 1 :=
                Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
          _ = (simRun ω k).j - chernoffJ := by simp
      have hJ : chernoffJ = 20000 := chernoffJ_eq
      have hK : chernoffK = 28999 := chernoffK_eq
      omega
    have hj_ltN : (simRun ω k).j < chernoffN := lt_trans hj_ltJ (by decide : chernoffJ < chernoffN)
    have hω_t : ω ⟨(simRun ω k).j, hj_ltN⟩ = true := by
      by_contra hω_ne
      have ht_pos : 0 < (simRun ω k).t := by
        have := (simRun_invariants ω k).2.2.1
        have : ((simRun ω k).j : ℝ) ≤ 20000 := by exact_mod_cast hj_ltJ.le
        linarith
      have hω_f : ω ⟨(simRun ω k).j, hj_ltN⟩ = false := Bool.eq_false_iff.mpr hω_ne
      rw [chernoffTraj_def, stateOfSim_Q_of_not_cm_of_lt_false ω hcm_f hj_ltN hω_f,
        stateOfSim_x] at halign
      exact not_wellAligned_e1 ht_pos halign
    exact ⟨hcm_f, hj_ltJ, by simpa [S_true] using hω_t⟩
  let fMap (k : ℕ) : Fin chernoffJ :=
    if hk : (simRun ω k).j < chernoffJ then ⟨(simRun ω k).j, hk⟩ else ⟨0, by decide⟩
  have hcard_le : (alignedSet errataParams1 (quadObj 2) (chernoffTraj ω) chernoffK).card ≤
      S_true.card := by
    refine Finset.card_le_card_of_injOn fMap (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    · obtain ⟨_, hj, hmem⟩ := hmap_into k hk; simpa [fMap, dite_eq_left hj] using hmem
    · obtain ⟨hcm1, hj1, _⟩ := hmap_into k₁ hk₁; obtain ⟨hcm2, hj2, _⟩ := hmap_into k₂ hk₂
      have hj_eq : (simRun ω k₁).j = (simRun ω k₂).j := by
        simpa [fMap, dite_eq_left hj1, dite_eq_left hj2] using congrArg Fin.val heq
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hj1N : (simRun ω k₁).j < chernoffN :=
          lt_trans hj1 (by decide : chernoffJ < chernoffN)
        have hinc : (simRun ω k₁).j < (simRun ω (k₁ + 1)).j := by
          rw [simRun_succ, simStep_j_of_not_cm_of_lt ω hcm1 hj1N]; omega
        have hmono : (simRun ω (k₁ + 1)).j ≤ (simRun ω k₂).j :=
          simRun_mono_j ω (Nat.succ_le_of_lt hlt)
        omega
      · have hj2N : (simRun ω k₂).j < chernoffN :=
          lt_trans hj2 (by decide : chernoffJ < chernoffN)
        have hinc : (simRun ω k₂).j < (simRun ω (k₂ + 1)).j := by
          rw [simRun_succ, simStep_j_of_not_cm_of_lt ω hcm2 hj2N]; omega
        have hmono : (simRun ω (k₂ + 1)).j ≤ (simRun ω k₁).j :=
          simRun_mono_j ω (Nat.succ_le_of_lt hlt)
        omega
  exact hcard_le.trans (hS_card.symm ▸ hS)

private lemma chernoffJ_lt_chernoffN : chernoffJ < chernoffN := by
  rw [chernoffJ_eq, chernoffN_eq]; norm_num

private lemma chebyshev_coin_sum_le {N J : ℕ} (hJN : J ≤ N) {t : ℝ} (ht : 0 < t) :
    let Pμ : Measure (Fin N → Bool) := Measure.pi fun _ : Fin N ↦ uniformOn (Set.univ : Set Bool)
    1 - (J : ℝ) / (4 * t ^ 2) ≤ Pμ.real
      {ω | ((∑ i ∈ Finset.range J, if h : i < N then (if ω ⟨i, h⟩ then 1 else 0) else 0 : ℕ) : ℝ)
        ≤ (J : ℝ) / 2 + t} := by
  intro Pμ
  let μBool : Measure Bool := uniformOn (Set.univ : Set Bool)
  let X (i : Fin N) (ω : Fin N → Bool) : ℝ := if ω i then 1 else 0
  let embed : Fin J → Fin N := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hJN⟩
  have hembed_inj : Function.Injective embed := fun a b h ↦
    Fin.ext (by simpa [embed] using congrArg Fin.val h)
  let s : Finset (Fin N) := Finset.univ.image embed
  have hs_card : s.card = J := by
    dsimp [s]; rw [Finset.card_image_of_injective _ hembed_inj, Finset.card_univ, Fintype.card_fin]
  have hS_eq : ∀ ω : Fin N → Bool,
      ((∑ i ∈ Finset.range J, if h : i < N then (if ω ⟨i, h⟩ then 1 else 0) else 0 : ℕ) : ℝ) =
        ∑ i ∈ s, X i ω := by
    intro ω; dsimp [s]
    rw [Nat.cast_sum, Finset.sum_image (fun a _ b _ h ↦ hembed_inj h),
      ← Fin.sum_univ_eq_sum_range fun i ↦
        ((if h : i < N then (if ω ⟨i, h⟩ then 1 else 0) else 0 : ℕ) : ℝ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjN : j.1 < N := lt_of_lt_of_le j.2 hJN
    simp only [hjN, ↓reduceDIte, X, embed]; split_ifs <;> norm_num
  have hX_memLp : ∀ i : Fin N, MemLp (X i) 2 Pμ := fun i ↦
    MemLp.of_bound (Measurable.of_discrete (f := X i)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by dsimp [X]; split_ifs <;> norm_num)
  have hInd : iIndepFun X Pμ :=
    iIndepFun_pi (X := fun _ (b : Bool) ↦ if b = true then (1 : ℝ) else 0)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hm1 : ∫ b, (if b = true then (1 : ℝ) else 0) ∂μBool = 1 / 2 := by
    rw [TauCeti.Probability.integral_uniformOn_univ]; simp [Fintype.card_bool]
  have hm2 : ∫ b, (if b = true then (1 : ℝ) else 0) ^ 2 ∂μBool = 1 / 2 := by
    rw [TauCeti.Probability.integral_uniformOn_univ]; simp [Fintype.card_bool]
  have hX_mean : ∀ i : Fin N, Pμ[X i] = 1 / 2 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ μBool) i
    have hcomp : ∫ ω, (fun b : Bool ↦ if b = true then (1 : ℝ) else 0) (ω i) ∂Pμ =
        ∫ b, (if b = true then (1 : ℝ) else 0) ∂μBool := by
      rw [← hmp.map_eq, integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    exact hcomp.trans hm1
  have hX_var : ∀ i : Fin N, Var[X i; Pμ] = 1 / 4 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ μBool) i
    have hvar_eq : Var[X i; Pμ] =
        Var[(fun b : Bool ↦ if b = true then (1 : ℝ) else 0); μBool] := by
      change Var[(fun b : Bool ↦ if b = true then (1 : ℝ) else 0) ∘ (fun ω ↦ ω i); Pμ] = _
      rw [← variance_map, hmp.map_eq] <;> exact Measurable.of_discrete.aemeasurable
    rw [hvar_eq, variance_eq_sub (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (ae_of_all _ fun b ↦ by cases b <;> norm_num))]
    change (∫ b, (if b = true then (1 : ℝ) else 0) ^ 2 ∂μBool) -
        (∫ b, (if b = true then (1 : ℝ) else 0) ∂μBool) ^ 2 = 1 / 4
    rw [hm1, hm2]; norm_num
  let S_fn : (Fin N → Bool) → ℝ := ∑ i ∈ s, X i
  have hS_memLp : MemLp S_fn 2 Pμ := memLp_finsetSum' s fun i _ ↦ hX_memLp i
  have hS_mean : Pμ[S_fn] = (J : ℝ) / 2 := by
    change ∫ ω, (∑ i ∈ s, X i) ω ∂Pμ = (J : ℝ) / 2
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum s fun i _ ↦ (hX_memLp i).integrable one_le_two]
    simp_rw [hX_mean, Finset.sum_const, hs_card, nsmul_eq_mul]; ring
  have hS_var : Var[S_fn; Pμ] = (J : ℝ) / 4 := by
    rw [IndepFun.variance_sum (fun i _ ↦ hX_memLp i) (fun i _ j _ hij ↦ hInd.indepFun hij)]
    simp_rw [hX_var, Finset.sum_const, hs_card, nsmul_eq_mul]; ring
  have hcheb := meas_ge_le_variance_div_sq hS_memLp ht
  rw [hS_var, hS_mean] at hcheb
  let E : Set (Fin N → Bool) :=
    {ω | ((∑ i ∈ Finset.range J, if h : i < N then (if ω ⟨i, h⟩ then 1 else 0) else 0 : ℕ) : ℝ)
      ≤ (J : ℝ) / 2 + t}
  have hbad_sub : Eᶜ ⊆ {ω | t ≤ |S_fn ω - (J : ℝ) / 2|} := by
    intro ω hω; simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    have heval : S_fn ω =
        ((∑ i ∈ Finset.range J, if h : i < N then (if ω ⟨i, h⟩ then 1 else 0) else 0 : ℕ) : ℝ) := by
      dsimp [S_fn]; rw [Finset.sum_apply, ← hS_eq ω]
    rw [heval]; exact (by linarith : t ≤ _).trans (le_abs_self _)
  have hbad_real : Pμ.real Eᶜ ≤ (J : ℝ) / (4 * t ^ 2) := by
    have h1 := (measure_mono hbad_sub).trans hcheb
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [← measureReal_def, ENNReal.toReal_ofReal (by positivity)] at h2
    exact h2.trans_eq (by ring)
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hbad_real
  linarith

/-- **Counterexample to literal `` (`dfbgn.tex` line 719)**: on the product
probability space `Fin 29000 → Bool` with `δ = 1 / 10` and `δ_S = 1 / 2`, the trajectory satisfies
`IsRSDFOTrajectory` and `ass_sketching` (boundedness, conditional well-alignment probability
`≥ 1 - δ_S`, and conditional independence at all resamples), yet at `K = 28999` the literal
Chernoff tail bound fails: `exp(-δ² (1 - δ_S) K / 4) < P(#(A) + 1 ≤ (1 - δ_S)(1 - δ)(K + 1))`. -/
public theorem exists_literal_lem_chernoff_counterexample :
    let K : ℕ := 28999
    let N : ℕ := 29000
    let Pμ : Measure (Fin N → Bool) := Measure.pi fun _ : Fin N ↦ uniformOn (Set.univ : Set Bool)
    ∃ (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (traj : (Fin N → Bool) → ℕ → RSDFOState 2 1)
      (δ δ_S : ℝ),
      IsProbabilityMeasure Pμ ∧
        P.IsAdmissible ∧ P.βF ≤ c2Const P ∧ (P.γmin ^ 2)⁻¹ < P.γinc ∧
        0 < δ ∧ δ < 1 ∧ 0 < δ_S ∧ δ_S < 1 ∧
        (∀ y : EuclideanSpace ℝ (Fin 2), f y = (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
        IsSmoothObjective f x₀ P.Δmax 0 1 ∧
        (∀ ω : Fin N → Bool, IsRSDFOTrajectory P f x₀ (traj ω)) ∧
        (∀ ω : Fin N → Bool, ∀ k : ℕ, ‖(traj ω k).Q‖ ≤ 1) ∧
        (∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOState 2 1)),
          let H := (fun ω (i : Fin k) ↦ traj ω i) ⁻¹' S
          H ⊆ {ω | (traj ω k).checkModel = false} →
            (1 - δ_S) * Pμ.real H ≤
              Pμ.real (H ∩ {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x}) ∧
            (k ≤ K → (1 - δ_S) * Pμ.real H =
              Pμ.real (H ∩ {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x}))) ∧
        Real.exp (-δ ^ 2 * (1 - δ_S) * (K : ℝ) / 4) <
          Pμ.real {ω | ((alignedSet P f (traj ω) K).card : ℝ) + 1 ≤
            (1 - δ_S) * (1 - δ) * ((K + 1 : ℕ) : ℝ)} := by
  intro K N Pμ
  refine ⟨errataParams1, quadObj 2, (10 ^ 7 : ℝ) • EuclideanSpace.single 0 1, chernoffTraj,
    1 / 10, 1 / 2, inferInstance, errataParams1_admissible.1, errataParams1_admissible.2.1,
    errataParams1_admissible.2.2, by norm_num, by norm_num, by norm_num, by norm_num,
    fun y ↦ quadObj_def 2 y, quadObj_isSmoothObjective 2 _ errataParams1.Δmax,
    chernoffTraj_isRSDFOTrajectory, ?_, ?_, ?_⟩
  · intro ω k; rw [chernoffTraj_def]; exact stateOfSim_Q_norm_le_one ω (simRun ω k)
  · intro k S H hH
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact chernoffTraj_sketch_assumptions k S hH
  · have hcheb0 := chebyshev_coin_sum_le (N := chernoffN) (J := chernoffJ)
      chernoffJ_lt_chernoffN.le (t := 1000) (by norm_num)
    have hcheb : (199 : ℝ) / 200 ≤ Pμ.real {ω | coinCount ω chernoffJ ≤ 11000} := by
      have hset : {ω : Fin chernoffN → Bool | ((∑ i ∈ Finset.range chernoffJ,
          if h : i < chernoffN then (if ω ⟨i, h⟩ then 1 else 0) else 0 : ℕ) : ℝ) ≤
          (chernoffJ : ℝ) / 2 + 1000} = {ω | coinCount ω chernoffJ ≤ 11000} := by
        ext ω; simp only [Set.mem_ofPred_eq, coinCount]
        have h11 : (chernoffJ : ℝ) / 2 + 1000 = (11000 : ℕ) := by
          rw [chernoffJ_eq]; norm_num
        rw [h11, Nat.cast_le]
      rw [hset] at hcheb0
      refine le_trans (by rw [chernoffJ_eq]; norm_num) hcheb0
    have hsub : {ω : Fin N → Bool | coinCount ω chernoffJ ≤ 11000} ⊆
        {ω | ((alignedSet errataParams1 (quadObj 2) (chernoffTraj ω) K).card : ℝ) + 1 ≤
          (1 - 1 / 2 : ℝ) * (1 - 1 / 10) * ((K + 1 : ℕ) : ℝ)} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
      have hcast : ((alignedSet errataParams1 (quadObj 2) (chernoffTraj ω) chernoffK).card : ℝ) ≤
          11000 := by exact_mod_cast alignedSet_card_le_of_coinCount_le ω hω
      change ((alignedSet errataParams1 (quadObj 2) (chernoffTraj ω) chernoffK).card : ℝ) + 1 ≤ _
      linarith [show (11001 : ℝ) ≤ (1 - 1 / 2 : ℝ) * (1 - 1 / 10) * ((K + 1 : ℕ) : ℝ) by
        norm_num [K]]
    have hprob_ge : (199 : ℝ) / 200 ≤
        Pμ.real {ω | ((alignedSet errataParams1 (quadObj 2) (chernoffTraj ω) K).card : ℝ) + 1 ≤
          (1 - 1 / 2 : ℝ) * (1 - 1 / 10) * ((K + 1 : ℕ) : ℝ)} :=
      hcheb.trans (measureReal_mono hsub)
    have hexp_lt : Real.exp (-(1 / 10 : ℝ) ^ 2 * (1 - 1 / 2) * (K : ℝ) / 4) < 199 / 200 := by
      have h1 : Real.exp (-(1 / 10 : ℝ) ^ 2 * (1 - 1 / 2) * (K : ℝ) / 4) ≤ Real.exp (-36) :=
        Real.exp_le_exp.mpr (by norm_num [K])
      have h2 : Real.exp (-36 : ℝ) < 199 / 200 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 36) (by norm_num)]
        linarith [Real.add_one_le_exp (36 : ℝ)]
      exact lt_of_le_of_lt h1 h2
    exact lt_of_lt_of_le hexp_lt hprob_ge

end Erratum3Chernoff

end Papers.arxiv_2102_12016
