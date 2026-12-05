module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Justin Dallant, John Iacono,
   "An Instance-optimal Algorithm for Bichromatic Rectangular Visibility", arXiv:2106.05638,
   https://arxiv.org/abs/2106.05638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05638.CrossSafetyBuild
public import Papers.arxiv_2106_05638.DirectAlgs
public import Papers.arxiv_2106_05638.MainAlgo
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_05638.Conform
import Papers.arxiv_2106_05638.Entropy
import Papers.arxiv_2106_05638.LowerBound

/-!
# Instance-Optimal Comparison-Based Algorithms (`main.tex:351, 621-626`)

Instantiates Algorithm 1 (`MainAlgo.mainAlgoM`) with `buildCrossSafetyForestM` to obtain
order-oblivious instance-optimal comparison-based algorithms for both problems of the paper:
- **Problem 1 (`main.tex:621-623`)**: `instanceOptimalParticipatingAlg` and
  `theorem_instance_optimal_participating` (`O(n (H(S) + 1))` operations, matching
  `theorem_lower_bound_participating`).
- **Problem 2 (`main.tex:351`)**: `instanceOptimalPairsAlg` and
  `theorem_instance_optimal_pairs` (`O(n (H(S) + 1) + |visibleRedBluePairs S|)` operations,
  matching `theorem_lower_bound_pairs`).
-/

namespace Papers.arxiv_2106_05638

open Cslib

public section

/-! ### Instantiating `BoxSafetyOracle` with `CrossSafetyForest` -/

/-- `BoxSafetyOracle` backed by a prebuilt 8-orientation `CrossSafetyForest`. -/
@[expose] def forestSafetyOracle {n : ℕ} (f : CrossSafetyForest n) : BoxSafetyOracle n where
  numQueries := 32
  phase1 := boxSafePhase1M f
  phase2 := boxSafePhase2M f

private theorem nat_log_add_one_le_four_rpow_quarter {n : ℕ} (hn : 0 < n) :
    ((Nat.log 2 n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  set k := Nat.log 2 n
  have hk_nat : k + 1 ≤ 4 * 2 ^ (k / 4) := by
    have hm : k / 4 + 1 ≤ 2 ^ (k / 4) := by
      have := Nat.lt_two_pow_self (n := k / 4); omega
    omega
  have hpow : ((2 ^ (k / 4) : ℕ) : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h4k : k / 4 * 4 ≤ k := Nat.div_mul_le_self k 4
    have hnat : (2 ^ (k / 4)) ^ 4 ≤ n := by
      rw [← pow_mul]
      exact le_trans (Nat.pow_le_pow_right (by decide) h4k) (Nat.pow_log_le_self 2 hn.ne')
    exact_mod_cast hnat
  have h2_le : ((2 ^ (k / 4) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc ((2 ^ (k / 4) : ℕ) : ℝ)
        = (((2 ^ (k / 4) : ℕ) : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hkR : (k : ℝ) + 1 ≤ 4 * ((2 ^ (k / 4) : ℕ) : ℝ) := by exact_mod_cast hk_nat
  linarith

private theorem forestSafetyOracle_isValid {n : ℕ} (hn : 0 < n) {σ : Fin n → ColoredPoint}
    {S : Finset ColoredPoint} (hgp : IsGeneralPosition S) (hperm : IsPermutationOf σ S)
    {f : CrossSafetyForest n} (hf : f.WellFormed σ S) :
    (forestSafetyOracle f).IsValid σ S (1 / 4) 4528 := by
  refine ⟨fun b ↦ boxSafePhase1M_length σ f b, fun S' hconf b hbValid hBne ↦ ?_, fun b ans ↦ ?_⟩
  · dsimp only [forestSafetyOracle]
    have hbs := boxSafe_spec hgp hperm hconf hf hbValid hBne
    dsimp only at hbs
    rw [hbs, obs_conform_safe hgp hconf]
  · dsimp only [forestSafetyOracle]
    have h1 := boxSafePhase1M_countQueries_le hf b
    have h2 := boxSafePhase2M_countQueries_le hf b ans
    have hlog := nat_log_add_one_le_four_rpow_quarter hn
    have hclog : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
      · simp
      · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hq1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hq2 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hsqrt : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n : ℝ)
    have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 - 1 / 4 : ℝ) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr hn)]; norm_num
    have h1R : ((boxSafePhase1M f b).countQueries (compOracle σ) : ℝ) ≤
        8 * ((Nat.log 2 n : ℝ) + 5) := by
      have : (boxSafePhase1M f b).countQueries (compOracle σ) ≤ 8 * (Nat.log 2 n + 5) := by omega
      exact_mod_cast this
    have hq1_le_34 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / 4 : ℝ) := by
      rw [← hmul]; nlinarith
    have hp1 : ((boxSafePhase1M f b).countQueries (compOracle σ) : ℝ) ≤
        64 * (n : ℝ) ^ (1 - 1 / 4 : ℝ) := by nlinarith
    have hp2 : ((boxSafePhase2M f b ans).countQueries (compOracle σ) : ℝ) ≤
        4464 * (n : ℝ) ^ (1 - 1 / 4 : ℝ) := by
      rw [hsqrt] at h2
      have hfac : 2 * (Nat.log 2 n : ℝ) + 10 ≤ 18 * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
      calc ((boxSafePhase2M f b ans).countQueries (compOracle σ) : ℝ)
          ≤ 248 * (n : ℝ) ^ (1 / 2 : ℝ) * (2 * (Nat.log 2 n : ℝ) + 10) := h2
        _ ≤ 248 * (n : ℝ) ^ (1 / 2 : ℝ) * (18 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = 4464 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = 4464 * (n : ℝ) ^ (1 - 1 / 4 : ℝ) := by rw [hmul]
    linarith

/-! ### Headline instance-optimal algorithms (Problems 1 and 2) -/

/-- Order-oblivious instance-optimal comparison-based algorithm for Problem 1 (reporting all
participating points, `Theorem @ main.tex:621-623`): builds the 8-orientation `CrossSafetyForest`
in `O(n (H(S) + 1))` comparisons and runs Algorithm 1 (`mainAlgoM`) with `D = 6`. -/
@[expose] def instanceOptimalParticipatingAlg : CompAlg (fun n ↦ Finset (Fin n)) :=
  fun n colors ↦
    if hn : 0 < n then do
      let forest ← buildCrossSafetyForestM hn colors
      mainAlgoM hn colors (forestSafetyOracle forest) 6
    else
      pure ∅

/-- Explicit `O(n (H(S) + 1))` upper bound and correctness for `instanceOptimalParticipatingAlg`
(`Theorem @ main.tex:621-623`). -/
theorem instanceOptimalParticipatingAlg_spec :
    instanceOptimalParticipatingAlg.IsCorrectParticipating ∧
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ColoredPoint, IsGeneralPosition S →
      (instanceOptimalParticipatingAlg.maxRuntimeParticipating S : ℝ) ≤
        C * ((S.card : ℝ) * (structuralEntropy S + 1)) := by
  have hper : ∀ {n : ℕ} (σ : Fin n → ColoredPoint) (S : Finset ColoredPoint),
      IsGeneralPosition S → IsPermutationOf σ S →
      (∀ i : Fin n, i ∈ instanceOptimalParticipatingAlg.eval σ ↔ ParticipatesIn S (σ i)) ∧
      (instanceOptimalParticipatingAlg.runtimeParticipating σ : ℝ) ≤
        4100000 * ((n : ℝ) * (structuralEntropy S + 1)) := by
    intro n σ S hgp hperm
    by_cases hn : 0 < n
    · have hfb := buildCrossSafetyForestM_spec hn hgp hperm
      dsimp only at hfb
      set forest := (buildCrossSafetyForestM hn (fun i ↦ (σ i).color)).eval (compOracle σ)
      have hval := forestSafetyOracle_isValid hn hgp hperm hfb.1
      have hmain := theorem_main_algo hn hgp hperm (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (0 : ℝ) ≤ 4528) hval
      have hD6 : max 6 (Nat.ceil (1 / (1 / 4 : ℝ))) = 6 := by norm_num
      dsimp only at hmain
      rw [hD6] at hmain
      refine ⟨fun i ↦ ?_, ?_⟩
      · simp only [CompAlg.eval_eq, instanceOptimalParticipatingAlg, hn, ↓reduceDIte,
        FreeM.eval_bind]
        exact hmain.1 i
      · simp only [CompAlg.runtimeParticipating_eq, CompAlg.steps_eq,
        instanceOptimalParticipatingAlg, hn, ↓reduceDIte, FreeM.countQueries_bind, Nat.cast_add]
        have hclog34 : Nat.clog 2 (32 + 2) ≤ 6 :=
          Nat.clog_le_of_le_pow (by norm_num : 32 + 2 ≤ 2 ^ 6)
        have hclogR : (Nat.clog 2 ((forestSafetyOracle forest).numQueries + 2) : ℝ) ≤ 6 := by
          exact_mod_cast hclog34
        have hnumQ1 : (((forestSafetyOracle forest).numQueries + 1 : ℕ) : ℝ) = 33 := by
          norm_num [forestSafetyOracle]
        have hH_nn : 0 ≤ structuralEntropy S := structuralEntropy_nonneg S
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hEnt_ge_n : (n : ℝ) ≤ (n : ℝ) * (structuralEntropy S + 1) := by nlinarith
        have hEnt_nn : 0 ≤ (n : ℝ) * (structuralEntropy S + 1) := by nlinarith
        have hfb2 : ((buildCrossSafetyForestM hn (fun i ↦ (σ i).color)).countQueries
            (compOracle σ) : ℝ) ≤ 201168 * ((n : ℝ) * (structuralEntropy S + 1)) := by
          have : 3048 * ((n : ℝ) * (2 * structuralEntropy S + 66)) ≤
              201168 * ((n : ℝ) * (structuralEntropy S + 1)) := by nlinarith
          exact le_trans hfb.2 this
        have hmain2 : ((mainAlgoM hn (fun i ↦ (σ i).color)
            (forestSafetyOracle forest) 6).countQueries (compOracle σ) : ℝ) ≤
            3800000 * ((n : ℝ) * (structuralEntropy S + 1)) := by
          have hcoeff :
              267 * ((272 + 10 * (Nat.clog 2 ((forestSafetyOracle forest).numQueries + 2) : ℝ)) +
                17 * ((6 : ℕ) : ℝ)) +
              100 * (((forestSafetyOracle forest).numQueries + 1 : ℕ) : ℝ) ^ 3 + 2 * 4528 ≤
              3800000 := by
            rw [hnumQ1]; norm_num only; linarith
          exact le_trans hmain.2 (mul_le_mul_of_nonneg_right hcoeff hEnt_nn)
        linarith
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
      simp [CompAlg.runtimeParticipating_eq, CompAlg.steps_eq, instanceOptimalParticipatingAlg]
  refine ⟨fun σ S hgp hperm ↦ (hper σ S hgp hperm).1, 4100000, by norm_num, fun S hgp ↦ ?_⟩
  set B := 4100000 * ((S.card : ℝ) * (structuralEntropy S + 1))
  have hB0 : 0 ≤ B := by have := structuralEntropy_nonneg S; positivity
  have hnat : instanceOptimalParticipatingAlg.maxRuntimeParticipating S ≤ Nat.floor B :=
    CompAlg.maxRuntimeParticipating_le _ fun σ hperm ↦ Nat.le_floor ((hper σ S hgp hperm).2)
  exact le_trans (by exact_mod_cast hnat) (Nat.floor_le hB0)

/-- **Main Theorem (`main.tex:621-623`)**: There exists an order-oblivious instance-optimal
comparison-based algorithm (`instanceOptimalParticipatingAlg`) for reporting all participating
points in `O(n (H(S) + 1))` operations. -/
theorem theorem_instance_optimal_participating :
    IsInstanceOptimalParticipating instanceOptimalParticipatingAlg := by
  obtain ⟨hcorr, C, hC, hup⟩ := instanceOptimalParticipatingAlg_spec
  obtain ⟨c, hc, hlo⟩ := theorem_lower_bound_participating
  refine ⟨hcorr, C / c, div_pos hC hc, fun S hgp ↦ ?_⟩
  have h1 := hup S hgp
  have h2 := hlo S hgp
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

/-- Order-oblivious instance-optimal comparison-based algorithm for Problem 2 (reporting all
visible red-blue pairs, `main.tex:351`): first finds the `h` participating points via
`instanceOptimalParticipatingAlg`, then runs `directVisiblePairsM` on those `h` points in
`O(h log h + |visibleRedBluePairs S|)` operations. -/
@[expose] def instanceOptimalPairsAlg : CompAlg (fun n ↦ Finset (Fin n × Fin n)) :=
  fun n colors ↦ do
    let partSet ← instanceOptimalParticipatingAlg n colors
    let partList := (List.finRange n).filter (fun i ↦ decide (i ∈ partSet))
    directVisiblePairsM colors partList

/-- **Main Theorem for Problem 2 (`main.tex:351`)**: `instanceOptimalPairsAlg` is an
order-oblivious instance-optimal comparison-based algorithm for reporting all visible red-blue
pairs, running in `O(n (H(S) + 1) + |visibleRedBluePairs S|)` operations. -/
theorem theorem_instance_optimal_pairs :
    IsInstanceOptimalPairs instanceOptimalPairsAlg := by
  classical
  obtain ⟨hpartCorr, Cpart, hCpart, hpartUp⟩ := instanceOptimalParticipatingAlg_spec
  obtain ⟨clo, hclo, hlo⟩ := theorem_lower_bound_pairs
  have hper : ∀ {n : ℕ} (σ : Fin n → ColoredPoint) (S : Finset ColoredPoint),
      IsGeneralPosition S → IsPermutationOf σ S →
      (∀ i j : Fin n, (i, j) ∈ instanceOptimalPairsAlg.eval σ ↔
        (σ i).color = .red ∧ (σ j).color = .blue ∧ VisibleIn S (σ i) (σ j)) ∧
      (instanceOptimalPairsAlg.runtimePairs σ : ℝ) ≤
        (Cpart + 13) * ((n : ℝ) * (structuralEntropy S + 1)) +
        2 * ((visibleRedBluePairs S).card : ℝ) := by
    intro n σ S hgp hperm
    set partSet := (instanceOptimalParticipatingAlg n (fun i ↦ (σ i).color)).eval (compOracle σ)
    set partList := (List.finRange n).filter (fun i ↦ decide (i ∈ partSet))
    have hndP : partList.Nodup := (List.nodup_finRange n).filter _
    have hmemP : ∀ i : Fin n, i ∈ partList ↔ ParticipatesIn S (σ i) := fun i ↦ by
      simp only [partList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact hpartCorr σ S hgp hperm i
    have hptsP : listPts σ partList = participatingPoints S := by
      ext p
      rw [mem_listPts, mem_participatingPoints_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact (hmemP i).mp hi
      · intro hp
        obtain ⟨i, rfl⟩ := Set.mem_range.mp (hperm.2.symm ▸ Finset.mem_coe.mpr hp.1)
        exact ⟨i, (hmemP i).mpr hp, rfl⟩
    have hvis_eq : visibleRedBluePairs (participatingPoints S) = visibleRedBluePairs S := by
      ext ⟨p, q⟩
      simp only [mem_visibleRedBluePairs_iff]
      constructor
      · rintro ⟨hcr, hcb, hvis⟩
        exact ⟨hcr, hcb, (visibleIn_participatingPoints_iff hgp hvis.1 hvis.2.1
          (by rw [hcr, hcb]; decide)).mp hvis⟩
      · rintro ⟨hcr, hcb, hvis⟩
        have hpP : p ∈ participatingPoints S :=
          (mem_participatingPoints_iff S p).mpr ⟨hvis.1, q, hvis.2.1,
            by rw [hcr, hcb]; decide, hvis⟩
        have hqP : q ∈ participatingPoints S :=
          (mem_participatingPoints_iff S q).mpr ⟨hvis.2.1, p, hvis.1,
            by rw [hcr, hcb]; decide, hvis.symm⟩
        exact ⟨hcr, hcb, (visibleIn_participatingPoints_iff hgp hpP hqP
          (by rw [hcr, hcb]; decide)).mpr hvis⟩
    have hspec : ∀ i j : Fin n, (i, j) ∈ instanceOptimalPairsAlg.eval σ ↔
        (σ i).color = .red ∧ (σ j).color = .blue ∧ VisibleIn S (σ i) (σ j) := by
      intro i j
      simp only [CompAlg.eval_eq, instanceOptimalPairsAlg, FreeM.eval_bind]
      change (i, j) ∈ (directVisiblePairsM (fun k ↦ (σ k).color) partList).eval (compOracle σ) ↔ _
      rw [directVisiblePairsM_spec hgp hperm hndP i j, hptsP]
      constructor
      · rintro ⟨hi, hj, hcr, hcb, hvis⟩
        have hpP := (mem_participatingPoints_iff S _).mpr ((hmemP i).mp hi)
        have hqP := (mem_participatingPoints_iff S _).mpr ((hmemP j).mp hj)
        exact ⟨hcr, hcb, (visibleIn_participatingPoints_iff hgp hpP hqP
          (by rw [hcr, hcb]; decide)).mp hvis⟩
      · rintro ⟨hcr, hcb, hvis⟩
        have hne : (σ i).color ≠ (σ j).color := by rw [hcr, hcb]; decide
        have hiP : ParticipatesIn S (σ i) := ⟨hvis.1, σ j, hvis.2.1, hne.symm, hvis⟩
        have hjP : ParticipatesIn S (σ j) := ⟨hvis.2.1, σ i, hvis.1, hne, hvis.symm⟩
        exact ⟨(hmemP i).mpr hiP, (hmemP j).mpr hjP, hcr, hcb,
          (visibleIn_participatingPoints_iff hgp ((mem_participatingPoints_iff S _).mpr hiP)
            ((mem_participatingPoints_iff S _).mpr hjP) hne).mpr hvis⟩
    refine ⟨hspec, ?_⟩
    have hcard_out : (instanceOptimalPairsAlg.eval σ).card = (visibleRedBluePairs S).card := by
      have himg : (instanceOptimalPairsAlg.eval σ).image (fun p ↦ (σ p.1, σ p.2)) =
          visibleRedBluePairs S := by
        ext ⟨a, b⟩
        simp only [Finset.mem_image, Prod.exists, Prod.mk.injEq, mem_visibleRedBluePairs_iff]
        constructor
        · rintro ⟨i, j, hij, rfl, rfl⟩; exact (hspec i j).mp hij
        · rintro ⟨hcr, hcb, hvis⟩
          obtain ⟨i, rfl⟩ := Set.mem_range.mp (hperm.2.symm ▸ Finset.mem_coe.mpr hvis.1)
          obtain ⟨j, rfl⟩ := Set.mem_range.mp (hperm.2.symm ▸ Finset.mem_coe.mpr hvis.2.1)
          exact ⟨i, j, (hspec i j).mpr ⟨hcr, hcb, hvis⟩, rfl, rfl⟩
      rw [← himg, Finset.card_image_of_injective]
      intro ⟨i1, j1⟩ ⟨i2, j2⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hperm.1 h.1) (hperm.1 h.2)
    have hlenP : partList.length = (participatingPoints S).card := by
      rw [← hptsP, ← List.toFinset_card_of_nodup hndP]
      have himg : partList.toFinset.image σ = listPts σ partList := by
        ext p; simp [mem_listPts]
      rw [← himg, Finset.card_image_of_injective _ hperm.1]
    have hcardS : S.card = n := hperm.card_eq.symm
    have hpart_rt : (instanceOptimalParticipatingAlg.runtimeParticipating σ : ℝ) ≤
        Cpart * ((n : ℝ) * (structuralEntropy S + 1)) := by
      have hle : instanceOptimalParticipatingAlg.runtimeParticipating σ ≤
          instanceOptimalParticipatingAlg.maxRuntimeParticipating S := by
        have hperm' : IsPermutationOf (σ ∘ Fin.cast hcardS) S := by
          refine ⟨hperm.1.comp (Fin.cast_injective _), ?_⟩
          rw [Set.range_comp, Set.range_eq_univ.mpr (fun i ↦ ⟨Fin.cast hcardS.symm i, by simp⟩),
            Set.image_univ]
          exact hperm.2
        have := CompAlg.runtimeParticipating_le_maxRuntime instanceOptimalParticipatingAlg hperm'
        have hEq : instanceOptimalParticipatingAlg.runtimeParticipating (σ ∘ Fin.cast hcardS) =
            instanceOptimalParticipatingAlg.runtimeParticipating σ := by
          subst hcardS; rfl
        rwa [hEq] at this
      have h1 : (instanceOptimalParticipatingAlg.runtimeParticipating σ : ℝ) ≤
          (instanceOptimalParticipatingAlg.maxRuntimeParticipating S : ℝ) := by exact_mod_cast hle
      have h2 := hpartUp S hgp
      rw [hcardS] at h2
      exact le_trans h1 h2
    have hclog_h : ((partList.length * Nat.clog 2 partList.length : ℕ) : ℝ) ≤
        (n : ℝ) * (structuralEntropy S + 1) := by
      rw [hlenP]
      by_cases hn2 : n ≤ 1
      · have hh0 : (participatingPoints S).card = 0 := by
          by_contra hne
          have hpos : 0 < (participatingPoints S).card := Nat.pos_of_ne_zero hne
          have hne1 : (participatingPoints S).card ≠ 1 := card_participating_ne_one
          have hleS : (participatingPoints S).card ≤ n := hcardS ▸
            Finset.card_le_card (fun p hp ↦ ((mem_participatingPoints_iff S p).mp hp).1)
          omega
        rw [hh0]
        simp only [Nat.clog_zero_right, mul_zero, CharP.cast_eq_zero]
        have := structuralEntropy_nonneg S
        positivity
      · push Not at hn2
        have hleS : (participatingPoints S).card ≤ n := hcardS ▸
          Finset.card_le_card (fun p hp ↦ ((mem_participatingPoints_iff S p).mp hp).1)
        have hclog_le : (Nat.clog 2 (participatingPoints S).card : ℝ) ≤
            Real.logb 2 (n : ℝ) + 1 := by
          have h1 : Nat.clog 2 (participatingPoints S).card ≤ Nat.clog 2 n :=
            Nat.clog_mono_right 2 hleS
          have hpos_c : 1 ≤ Nat.clog 2 n := by
            by_contra h0; push Not at h0
            have hc0 : Nat.clog 2 n = 0 := by omega
            have := Nat.le_pow_clog (by decide : 1 < 2) n
            rw [hc0] at this; omega
          have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
            by_contra hge; push Not at hge
            have := Nat.clog_le_of_le_pow hge
            omega
          have hlog : ((Nat.clog 2 n - 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
            exact_mod_cast hlt.le
          have h1R : (Nat.clog 2 (participatingPoints S).card : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
            exact_mod_cast h1
          have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
            rw [Nat.cast_sub hpos_c, Nat.cast_one]
          linarith
        have hent := h_log_n_le_n_structuralEntropy hgp
        rw [hcardS] at hent
        have hleSR : ((participatingPoints S).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hleS
        push_cast
        have hh0 : (0 : ℝ) ≤ ((participatingPoints S).card : ℝ) := Nat.cast_nonneg _
        nlinarith
    have hdir := directVisiblePairsM_countQueries_le hgp hperm hndP
    rw [hptsP, hvis_eq] at hdir
    have hdirR : ((directVisiblePairsM (fun k ↦ (σ k).color) partList).countQueries
        (compOracle σ) : ℝ) ≤
        13 * ((n : ℝ) * (structuralEntropy S + 1)) + ((visibleRedBluePairs S).card : ℝ) := by
      have h0 : ((directVisiblePairsM (fun k ↦ (σ k).color) partList).countQueries
          (compOracle σ) : ℝ) ≤
          13 * ((partList.length * Nat.clog 2 partList.length : ℕ) : ℝ) +
            ((visibleRedBluePairs S).card : ℝ) := by
        have hnat : (directVisiblePairsM (fun k ↦ (σ k).color) partList).countQueries
            (compOracle σ) ≤
            13 * (partList.length * Nat.clog 2 partList.length) +
              (visibleRedBluePairs S).card := by
          have : 13 * partList.length * Nat.clog 2 partList.length =
              13 * (partList.length * Nat.clog 2 partList.length) := by ring
          omega
        exact_mod_cast hnat
      linarith
    simp only [CompAlg.runtimePairs_eq, CompAlg.steps_eq, instanceOptimalPairsAlg,
      FreeM.countQueries_bind, hcard_out, Nat.cast_add]
    simp only [CompAlg.runtimeParticipating_eq, CompAlg.steps_eq, Nat.cast_add] at hpart_rt
    linarith
  refine ⟨fun σ S hgp hperm ↦ (hper σ S hgp hperm).1,
    max (Cpart + 13) 2 / clo, div_pos (by positivity) hclo, fun S hgp ↦ ?_⟩
  set B := (Cpart + 13) * ((S.card : ℝ) * (structuralEntropy S + 1)) +
    2 * ((visibleRedBluePairs S).card : ℝ)
  have hB0 : 0 ≤ B := by have := structuralEntropy_nonneg S; positivity
  have hnat : instanceOptimalPairsAlg.maxRuntimePairs S ≤ Nat.floor B :=
    CompAlg.maxRuntimePairs_le _ fun σ hperm ↦ Nat.le_floor ((hper σ S hgp hperm).2)
  have hup : (instanceOptimalPairsAlg.maxRuntimePairs S : ℝ) ≤ B :=
    le_trans (by exact_mod_cast hnat) (Nat.floor_le hB0)
  have hlow := hlo S hgp
  have hEnt0 : 0 ≤ (S.card : ℝ) * (structuralEntropy S + 1) := by
    have := structuralEntropy_nonneg S; positivity
  have hPairs0 : (0 : ℝ) ≤ ((visibleRedBluePairs S).card : ℝ) := Nat.cast_nonneg _
  have hM1 : Cpart + 13 ≤ max (Cpart + 13) 2 := le_max_left _ _
  have hM2 : (2 : ℝ) ≤ max (Cpart + 13) 2 := le_max_right _ _
  have hup2 : (instanceOptimalPairsAlg.maxRuntimePairs S : ℝ) ≤
      max (Cpart + 13) 2 *
        ((S.card : ℝ) * (structuralEntropy S + 1) + ((visibleRedBluePairs S).card : ℝ)) := by
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hclo]
  have hMpos : (0 : ℝ) ≤ max (Cpart + 13) 2 := by positivity
  nlinarith

end

end Papers.arxiv_2106_05638
