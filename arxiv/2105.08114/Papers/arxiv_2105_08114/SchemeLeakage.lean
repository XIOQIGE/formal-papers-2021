module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Woo Tak, Sang-Hyo Kim, Yongjune Kim,
   Jong-Seon No, "Weakly Private Information Retrieval Under R\'enyi Divergence",
   arXiv:2105.08114 (v1), https://arxiv.org/abs/2105.08114. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08114.Scheme

import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Query Privacy, Uniform Capacity Rate, and Maximal-Leakage Optimality

Perfect query privacy, uniform-option download cost, capacity-achieving PIR rate, two-level
maximal-leakage closed forms, and general Pascal-identity lower bounds across all option
distributions for `subsetSumPIRProtocol` and `symmetricTSCProtocol`, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2105_08114.subsetSumPIRProtocol_hasQueryPrivacy_uniform`,
  `symmetricTSCProtocol_hasQueryPrivacy_uniform`: perfect query privacy under `uniformFinPMF`,
  together with zero mutual information and zero maximal leakage corollaries.
- `Papers.arxiv_2105_08114.subsetSumPIRProtocol_expectedDownloadCost_uniform`,
  `symmetricTSCProtocol_expectedDownloadCost_uniform`,
  `symmetricTSCProtocol_achievableRate_uniform`: uniform-option expected download costs
  `altUniformDownloadCost L K` and `(pirCapacity N K)⁻¹`, and achievable rate `pirCapacity N K`.
- `Papers.arxiv_2105_08114.subsetSumPIRProtocol_maximalLeakage_twoLevel`,
  `symmetricTSCProtocol_maximalLeakage_twoLevel`: exact maximal leakage of two-level option
  distributions ($\tau_2 \le \tau_1$) at every database $n$.
- `Papers.arxiv_2105_08114.subsetSumPIRProtocol_avg_exp_maximalLeakage_ge`,
  `subsetSumPIRProtocol_maximalLeakage_lower_bound`,
  `symmetricTSCProtocol_avg_exp_maximalLeakage_ge`,
  `symmetricTSCProtocol_maximalLeakage_lower_bound`: Pascal-telescoping lower bounds showing that no
  option distribution `p` with expected download cost `D` can achieve smaller database-averaged or
  worst-case maximal leakage than the two-level allocation.

## Source correspondence

In `PIR.tex` (`arXiv:2105.08114v1`):
- Section II.C and Section IV.A–IV.B (`\label{C_PIR}`, `PIR.tex:1093`, `1162`):
  `subsetSumPIRProtocol_hasQueryPrivacy_uniform`, `symmetricTSCProtocol_hasQueryPrivacy_uniform`,
  `subsetSumPIRProtocol_expectedDownloadCost_uniform`,
  `symmetricTSCProtocol_expectedDownloadCost_uniform`,
  `symmetricTSCProtocol_achievableRate_uniform`.
- Section III.B (`PIR.tex:825-828`) and Section IV.C (`PIR.tex:1380-1388`):
  `subsetSumPIRProtocol_maximalLeakage_twoLevel`,
  `subsetSumPIRProtocol_maximalLeakage_lower_bound`,
  `symmetricTSCProtocol_maximalLeakage_twoLevel`,
  `symmetricTSCProtocol_maximalLeakage_lower_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_08114

/-! ### Perfect query privacy and capacity-achieving uniform download cost -/

private lemma card_fin_lt_eq' {N B : ℕ} (hBN : B ≤ N) :
    (Finset.univ.filter (fun d : Fin N ↦ d.1 < B)).card = B := by
  conv_rhs => rw [← Finset.card_range B]
  refine Finset.card_bij (fun (d : Fin N) _ ↦ d.1) ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_range.2 (Finset.mem_filter.1 hd).2
  · intro d₁ _ d₂ _ hEq
    exact Fin.ext hEq
  · intro b hb
    have hbB : b < B := Finset.mem_range.1 hb
    exact ⟨⟨b, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbB⟩, rfl⟩

private lemma card_fin_ge_eq' {N B : ℕ} (hBN : B ≤ N) :
    (Finset.univ.filter (fun d : Fin N ↦ B ≤ d.1)).card = N - B := by
  have hcompl : (Finset.univ.filter (fun d : Fin N ↦ B ≤ d.1)) =
      (Finset.univ.filter (fun d : Fin N ↦ d.1 < B))ᶜ := by
    ext d
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hcompl, Finset.card_compl, Fintype.card_fin, card_fin_lt_eq' hBN]

private lemma map_cast_uniformFinPMF {M M' : ℕ} (hM : M' = M) (hM' : 0 < M') :
    (uniformFinPMF M' hM').map (Fin.cast hM) = uniformFinPMF M (hM ▸ hM') := by
  subst hM
  ext m
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single m]
  · simp
  · intro m' _ hne
    simp [hne.symm]
  · simp

private lemma map_finCast_toReal {M M' : ℕ} (hM : M' = M) (p : PMF (Fin M')) (m : Fin M) :
    ((p.map (Fin.cast hM)) m).toReal = (p (Fin.cast hM.symm m)).toReal := by
  subst hM
  have hid : (Fin.cast (rfl : M' = M')) = id := by funext x; rfl
  rw [hid, PMF.map_id]
  rfl

/-- Under the uniform option distribution, `subsetSumPIRProtocol` achieves perfect query privacy at
every database. -/
theorem subsetSumPIRProtocol_hasQueryPrivacy_uniform {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] :
    (subsetSumPIRProtocol K N L hN hK A).HasQueryPrivacy
      (uniformFinPMF (N * (L + 1) ^ (K - 1))
        (Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L) _))) := by
  rw [ProbabilisticPIR.hasQueryPrivacy_iff]
  intro n θ₁ θ₂
  ext q
  classical
  have hM : 0 < N * (L + 1) ^ (K - 1) := Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L) _)
  have happly : ∀ θ : Fin K,
      (subsetSumPIRProtocol K N L hN hK A).queryMarginal (uniformFinPMF _ hM) θ n q =
        ((Finset.univ.filter (fun m ↦
          (subsetSumPIRProtocol K N L hN hK A).query θ m n = q)).card : ℝ≥0∞) *
          ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ≥0∞)⁻¹ := fun θ ↦ by
    rw [ProbabilisticPIR.queryMarginal_def, PMF.map_apply, tsum_fintype]
    simp only [uniformFinPMF_apply]
    have hcongr : (∑ m : Fin (N * (L + 1) ^ (K - 1)),
          if q = (subsetSumPIRProtocol K N L hN hK A).query θ m n
          then ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        ∑ m ∈ Finset.univ.filter (fun m ↦
          (subsetSumPIRProtocol K N L hN hK A).query θ m n = q),
          ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Fintype.sum_congr _ _ fun m ↦ ?_
      by_cases hEq : (subsetSumPIRProtocol K N L hN hK A).query θ m n = q
      · simp [hEq]
      · have hne : q ≠ (subsetSumPIRProtocol K N L hN hK A).query θ m n := Ne.symm hEq
        simp [hEq, hne]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [happly θ₁, happly θ₂]
  congr 2
  by_cases hq : q = emptyQuery K L
  · subst hq
    rw [subsetSumPIRProtocol_card_filter_emptyQuery hN hK hLN A θ₁ n,
      subsetSumPIRProtocol_card_filter_emptyQuery hN hK hLN A θ₂ n]
  · rw [subsetSumPIRProtocol_card_filter_query_eq_one hN hK hLN A θ₁ n hq,
      subsetSumPIRProtocol_card_filter_query_eq_one hN hK hLN A θ₂ n hq]

/-- Under the uniform option distribution on `Fin (N ^ K)`, `symmetricTSCProtocol` achieves perfect
query privacy at every database. -/
theorem symmetricTSCProtocol_hasQueryPrivacy_uniform {K N : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (A : Type*) [AddCommGroup A] :
    (symmetricTSCProtocol K N hN hK A).HasQueryPrivacy
      (uniformFinPMF (N ^ K) (pow_pos (by omega) K)) := by
  rw [symmetricTSCProtocol_def, ProbabilisticPIR.hasQueryPrivacy_iff]
  intro n θ₁ θ₂
  rw [ProbabilisticPIR.reindexOptions_queryMarginal,
    ProbabilisticPIR.reindexOptions_queryMarginal, map_cast_uniformFinPMF]
  exact ((ProbabilisticPIR.hasQueryPrivacy_iff _ _).1
    (subsetSumPIRProtocol_hasQueryPrivacy_uniform hN hK (le_refl _) A)) n θ₁ θ₂

/-- Under the uniform option distribution, `subsetSumPIRProtocol` leaks zero mutual information
$I(\theta ; Q_n^{[\theta]}) = 0$ at every database `n` for every prior `π`. -/
theorem subsetSumPIRProtocol_mutualInfo_eq_zero_uniform {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [MeasurableSpace (SubsetSumQuery K L)]
    [MeasurableSingletonClass (SubsetSumQuery K L)] (π : PMF (Fin K)) (n : Fin N) :
    mutualInfoRV Prod.fst
      (fun ω : Fin K × Fin (N * (L + 1) ^ (K - 1)) ↦
        (subsetSumPIRProtocol K N L hN hK A).query ω.1 ω.2 n)
      (π.prod (uniformFinPMF (N * (L + 1) ^ (K - 1))
        (Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L) _)))).toMeasure = 0 :=
  (subsetSumPIRProtocol_hasQueryPrivacy_uniform hN hK hLN A).mutualInfo_eq_zero π n

/-- Under the uniform option distribution, `subsetSumPIRProtocol` has zero maximal leakage at every
database `n`. -/
theorem subsetSumPIRProtocol_maximalLeakage_eq_zero_uniform {K N L : ℕ} (hN : 2 ≤ N)
    (hK : 1 ≤ K) (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] (n : Fin N) :
    (subsetSumPIRProtocol K N L hN hK A).maximalLeakage
      (uniformFinPMF (N * (L + 1) ^ (K - 1))
        (Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L) _))) n = 0 :=
  (subsetSumPIRProtocol_hasQueryPrivacy_uniform hN hK hLN A).maximalLeakage_eq_zero hK n

/-- Under the uniform option distribution, `symmetricTSCProtocol` leaks zero mutual information
$I(\theta ; Q_n^{[\theta]}) = 0$ at every database `n` for every prior `π`. -/
theorem symmetricTSCProtocol_mutualInfo_eq_zero_uniform {K N : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (A : Type*) [AddCommGroup A] [MeasurableSpace (SubsetSumQuery K (N - 1))]
    [MeasurableSingletonClass (SubsetSumQuery K (N - 1))] (π : PMF (Fin K)) (n : Fin N) :
    mutualInfoRV Prod.fst
      (fun ω : Fin K × Fin (N ^ K) ↦ (symmetricTSCProtocol K N hN hK A).query ω.1 ω.2 n)
      (π.prod (uniformFinPMF (N ^ K) (pow_pos (by omega) K))).toMeasure = 0 :=
  (symmetricTSCProtocol_hasQueryPrivacy_uniform hN hK A).mutualInfo_eq_zero π n

/-- Under the uniform option distribution, `symmetricTSCProtocol` has zero maximal leakage at every
database `n`. -/
theorem symmetricTSCProtocol_maximalLeakage_eq_zero_uniform {K N : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (A : Type*) [AddCommGroup A] (n : Fin N) :
    (symmetricTSCProtocol K N hN hK A).maximalLeakage
      (uniformFinPMF (N ^ K) (pow_pos (by omega) K)) n = 0 :=
  (symmetricTSCProtocol_hasQueryPrivacy_uniform hN hK A).maximalLeakage_eq_zero hK n

/-- Expected normalized download cost of `subsetSumPIRProtocol` under the uniform option
distribution equals `altUniformDownloadCost L K`. -/
theorem subsetSumPIRProtocol_expectedDownloadCost_uniform {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A]
    (θ : Fin K) :
    (subsetSumPIRProtocol K N L hN hK A).expectedDownloadCost θ
        (uniformFinPMF (N * (L + 1) ^ (K - 1))
          (Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L) _))) =
      altUniformDownloadCost L K := by
  have hM : 0 < N * (L + 1) ^ (K - 1) := Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos L) _)
  rw [subsetSumPIRProtocol_expectedDownloadCost hN hK hL1 hLN A θ, altUniformDownloadCost_def]
  have hle : N ≤ N * (L + 1) ^ (K - 1) :=
    Nat.le_mul_of_pos_right N (pow_pos (Nat.succ_pos L) _)
  have hcard : (Finset.univ.filter (fun m : Fin (N * (L + 1) ^ (K - 1)) ↦ N ≤ m.1)).card =
      N * (L + 1) ^ (K - 1) - N := card_fin_ge_eq' hle
  have hpm : ∀ m : Fin (N * (L + 1) ^ (K - 1)),
      (uniformFinPMF (N * (L + 1) ^ (K - 1)) hM m).toReal =
        ((N * (L + 1) ^ (K - 1) : ℕ) : ℝ)⁻¹ := fun m ↦ by
    rw [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hpm]
  rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hle]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpowne : ((L + 1 : ℝ) ^ (K - 1)) ≠ 0 := pow_ne_zero _ (by positivity)
  push_cast
  field_simp [hNne, hLne, hpowne]

/-- Expected normalized download cost of `symmetricTSCProtocol` under the uniform option
distribution equals the reciprocal PIR capacity `(pirCapacity N K)⁻¹`. -/
theorem symmetricTSCProtocol_expectedDownloadCost_uniform {K N : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K) :
    (symmetricTSCProtocol K N hN hK A).expectedDownloadCost θ
        (uniformFinPMF (N ^ K) (pow_pos (by omega) K)) =
      (pirCapacity N K)⁻¹ := by
  rw [symmetricTSCProtocol_def, ProbabilisticPIR.reindexOptions_expectedDownloadCost,
    map_cast_uniformFinPMF,
    subsetSumPIRProtocol_expectedDownloadCost_uniform hN hK (by omega) (le_refl _) A θ,
    altUniformDownloadCost_pred_eq_inv_pirCapacity hN hK]

/-- Achievable PIR rate of `symmetricTSCProtocol` under the uniform option distribution achieves
the classical PIR capacity `pirCapacity N K`. -/
theorem symmetricTSCProtocol_achievableRate_uniform {K N : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K) :
    (symmetricTSCProtocol K N hN hK A).achievableRate θ
        (uniformFinPMF (N ^ K) (pow_pos (by omega) K)) =
      pirCapacity N K := by
  rw [ProbabilisticPIR.achievableRate_def,
    symmetricTSCProtocol_expectedDownloadCost_uniform hN hK A θ, inv_inv]

/-! ### Closed-form maximal leakage for two-level option distributions -/

private lemma queryMarginal_toReal_eq_sum_filter {K N M L : ℕ} {A Q Ans : Type*} [DecidableEq Q]
    (S : ProbabilisticPIR K N M L A Q Ans) (p : PMF (Fin M)) (θ : Fin K) (n : Fin N) (q : Q) :
    (S.queryMarginal p θ n q).toReal =
      ∑ m ∈ Finset.univ.filter (fun m ↦ S.query θ m n = q), (p m).toReal := by
  rw [ProbabilisticPIR.queryMarginal_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun m _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
  rw [Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun m ↦ ?_
  by_cases hEq : S.query θ m n = q
  · simp [hEq]
  · have hne : q ≠ S.query θ m n := Ne.symm hEq
    simp [hEq, hne]

private lemma step1_plus_singletons_le_options {N K L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) :
    N + (K - 1) * L ≤ N * (L + 1) ^ (K - 1) := by
  rw [← sum_stepOptionCount (N := N) (K := K) (L := L) (by omega)]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range K := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.2 (by omega)
  have hle := Finset.sum_le_sum_of_subset hsub (f := stepOptionCount N K L)
  rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)] at hle
  have h0 : stepOptionCount N K L 0 = N := by simp [stepOptionCount_def]
  have h1' : stepOptionCount N K L 1 = N * L * (K - 1) := by simp [stepOptionCount_def]
  rw [h0, h1'] at hle
  have h1 : (K - 1) * L ≤ N * L * (K - 1) := by
    calc (K - 1) * L = 1 * (L * (K - 1)) := by ring
      _ ≤ N * (L * (K - 1)) := Nat.mul_le_mul_right _ (by omega)
      _ = N * L * (K - 1) := by ring
  omega

private lemma card_singleton_queries_notMem {K L : ℕ} (k₀ : Fin K) :
    (Finset.univ.filter (fun q : SubsetSumQuery K L ↦
      (querySupport q).card = 1 ∧ q k₀ = none)).card = (K - 1) * L := by
  let Dom := {j : Fin K // j ≠ k₀} × Fin L
  have hcard : Fintype.card Dom = (K - 1) * L := by
    simp only [Dom, Fintype.card_prod, Fintype.card_fin]
    have hc := Fintype.card_subtype_compl (fun j : Fin K ↦ j = k₀)
    simp only [Fintype.card_unique, Fintype.card_fin] at hc
    exact congrArg (· * L) hc
  rw [← hcard, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (p : Dom) _ ↦
    Function.update (emptyQuery K L) p.1.1 (some p.2)) ?_ ?_ ?_
  · rintro ⟨⟨j, hj⟩, ℓ⟩ _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [card_querySupport_update_of_eq_none (emptyQuery_apply K L j), querySupport_emptyQuery,
        Finset.card_empty]
    · simp [hj.symm]
  · rintro ⟨⟨j₁, hj₁⟩, ℓ₁⟩ _ ⟨⟨j₂, hj₂⟩, ℓ₂⟩ _ hEq
    have hjEq : j₁ = j₂ := by
      by_contra hne
      have h := congrFun hEq j₁
      simp [hne] at h
    subst hjEq
    have hℓ := congrFun hEq j₁
    simp only [Function.update_self, Option.some.injEq] at hℓ
    subst hℓ
    rfl
  · intro q hq
    rcases (Finset.mem_filter.1 hq).2 with ⟨hc1, hk₀⟩
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hc1
    have hj_mem : j ∈ querySupport q := hj ▸ Finset.mem_singleton_self j
    have hj_ne_none : q j ≠ none := (mem_querySupport.1 hj_mem)
    obtain ⟨ℓ, hq_j⟩ := Option.ne_none_iff_exists'.1 hj_ne_none
    have hjk₀ : j ≠ k₀ := fun hEq ↦ hj_ne_none (hEq ▸ hk₀)
    refine ⟨(⟨j, hjk₀⟩, ℓ), Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i = j
    · subst hi
      simp [hq_j]
    · simp only [Function.update_of_ne hi, emptyQuery_apply]
      symm
      by_contra hne
      have hi_mem : i ∈ querySupport q := mem_querySupport.2 hne
      rw [hj, Finset.mem_singleton] at hi_mem
      exact hi hi_mem

/-- Closed-form maximal leakage at every database `n` when option distribution `p` assigns mass
`τ₁` to all Step-1 options (`m.1 < N`) and `τ₂` to all higher-step options (`N ≤ m.1`) with
`τ₂ ≤ τ₁`. -/
theorem subsetSumPIRProtocol_maximalLeakage_twoLevel {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A]
    {p : PMF (Fin (N * (L + 1) ^ (K - 1)))} {τ₁ τ₂ : ℝ}
    (hτ₁ : ∀ m : Fin (N * (L + 1) ^ (K - 1)), m.1 < N → (p m).toReal = τ₁)
    (hτ₂ : ∀ m : Fin (N * (L + 1) ^ (K - 1)), N ≤ m.1 → (p m).toReal = τ₂) (hle : τ₂ ≤ τ₁)
    (n : Fin N) :
    (subsetSumPIRProtocol K N L hN (by omega) A).maximalLeakage p n =
      Real.log (((N + (K - 1) * L : ℕ) : ℝ) * τ₁ +
        ((N * (L + 1) ^ (K - 1) - (N + (K - 1) * L) : ℕ) : ℝ) * τ₂) := by
  classical
  let M := N * (L + 1) ^ (K - 1)
  let S := subsetSumPIRProtocol K N L hN (by omega) A
  change S.maximalLeakage p n = _
  let k₀ : Fin K := ⟨0, by omega⟩
  have : Nonempty (Fin K) := ⟨k₀⟩
  have hNM : N ≤ M := Nat.le_mul_of_pos_right N (pow_pos (Nat.succ_pos L) _)
  have hsum_pmf : (N : ℝ) * τ₁ + ((M - N : ℕ) : ℝ) * τ₂ = 1 := by
    have h1 := p.sum_toReal_eq_one
    have hsplit : (∑ m : Fin M, (p m).toReal) =
        (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < N), (p m).toReal) +
          ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal := by
      rw [← Finset.sum_union]
      · congr 1
        ext m
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact Nat.lt_or_ge m.1 N
      · rw [Finset.disjoint_left]; intro m hm1 hm2
        have := (Finset.mem_filter.1 hm1).2; have := (Finset.mem_filter.1 hm2).2; omega
    have hs1 : (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < N), (p m).toReal) =
        (N : ℝ) * τ₁ := by
      rw [Finset.sum_congr rfl (fun m hm ↦ hτ₁ m (Finset.mem_filter.1 hm).2),
        Finset.sum_const, card_fin_lt_eq' hNM, nsmul_eq_mul]
    have hs2 : (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal) =
        ((M - N : ℕ) : ℝ) * τ₂ := by
      rw [Finset.sum_congr rfl (fun m hm ↦ hτ₂ m (Finset.mem_filter.1 hm).2),
        Finset.sum_const, card_fin_ge_eq' hNM, nsmul_eq_mul]
    linarith
  have hmarg_empty : ∀ k : Fin K,
      (S.queryMarginal p k n (emptyQuery K L)).toReal =
        ((N - L : ℕ) : ℝ) * τ₁ +
          ((((L + 1) ^ (K - 1) - 1) * (N - 1 - L) : ℕ) : ℝ) * τ₂ := fun k ↦ by
    rw [queryMarginal_toReal_eq_sum_filter]
    have hunion : Finset.univ.filter (fun m : Fin M ↦ S.query k m n = emptyQuery K L) =
        Finset.univ.filter (fun m : Fin M ↦ m.1 < N ∧ S.query k m n = emptyQuery K L) ∪
          Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1 ∧ S.query k m n = emptyQuery K L) := by
      ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hq ↦ if hlt : m.1 < N then Or.inl ⟨hlt, hq⟩ else Or.inr ⟨by omega, hq⟩,
        fun h ↦ h.elim And.right And.right⟩
    have hdisj : Disjoint
        (Finset.univ.filter (fun m : Fin M ↦ m.1 < N ∧ S.query k m n = emptyQuery K L))
        (Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1 ∧ S.query k m n = emptyQuery K L)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      have := (Finset.mem_filter.1 hm1).2.1; have := (Finset.mem_filter.1 hm2).2.1; omega
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl (fun m hm ↦ hτ₁ m (Finset.mem_filter.1 hm).2.1),
      Finset.sum_congr rfl (fun m hm ↦ hτ₂ m (Finset.mem_filter.1 hm).2.1),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      subsetSumPIRProtocol_card_filter_lt_emptyQuery hN (by omega) hLN A k n,
      subsetSumPIRProtocol_card_filter_le_emptyQuery hN (by omega) hLN A k n]
  have hmarg_ne : ∀ (k : Fin K) {q : SubsetSumQuery K L}, q ≠ emptyQuery K L →
      (S.queryMarginal p k n q).toReal =
        if (querySupport q).card = 1 ∧ q k ≠ none then τ₁ else τ₂ := fun k {q} hq ↦ by
    obtain ⟨⟨m₀, hm₀, huniq⟩, hstep⟩ :=
      subsetSumPIRProtocol_existsUnique_query_eq hN (by omega) hLN A k n hq
    have hset : Finset.univ.filter (fun m : Fin M ↦ S.query k m n = q) = {m₀} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨huniq m, fun h ↦ h ▸ hm₀⟩
    rw [queryMarginal_toReal_eq_sum_filter, hset, Finset.sum_singleton]
    split_ifs with hc
    · exact hτ₁ m₀ ((hstep m₀ hm₀).2 hc)
    · have hnlt : ¬ m₀.1 < N := fun hlt ↦ hc ((hstep m₀ hm₀).1 hlt)
      exact hτ₂ m₀ (by omega)
  have hsup_eq : ∀ q : SubsetSumQuery K L,
      (⨆ k : Fin K, (S.queryMarginal p k n q).toReal) =
        (S.queryMarginal p k₀ n q).toReal +
          if (querySupport q).card = 1 ∧ q k₀ = none then τ₁ - τ₂ else 0 := fun q ↦ by
    by_cases hq : q = emptyQuery K L
    · subst hq
      have hconst : (fun k : Fin K ↦ (S.queryMarginal p k n (emptyQuery K L)).toReal) =
          fun _ ↦ (S.queryMarginal p k₀ n (emptyQuery K L)).toReal :=
        funext fun k ↦ by rw [hmarg_empty k, hmarg_empty k₀]
      rw [hconst, ciSup_const]
      simp
    · have hfun : (fun k : Fin K ↦ (S.queryMarginal p k n q).toReal) =
          fun k ↦ if (querySupport q).card = 1 ∧ q k ≠ none then τ₁ else τ₂ :=
        funext fun k ↦ hmarg_ne k hq
      rw [hfun, hmarg_ne k₀ hq]
      by_cases hc1 : (querySupport q).card = 1
      · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hc1
        have hj_ne : q j ≠ none := mem_querySupport.1 (hj ▸ Finset.mem_singleton_self j)
        have hsup1 : (⨆ k : Fin K,
            if (querySupport q).card = 1 ∧ q k ≠ none then τ₁ else τ₂) = τ₁ := by
          refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
          · split_ifs <;> linarith
          · exact le_ciSup_of_le (Finite.bddAbove_range _) j (by simp [hc1, hj_ne])
        rw [hsup1]
        by_cases hk₀ : q k₀ = none <;> simp [hc1, hk₀]
      · have hconst : (fun k : Fin K ↦
            if (querySupport q).card = 1 ∧ q k ≠ none then τ₁ else τ₂) = fun _ ↦ τ₂ :=
          funext fun k ↦ by simp [hc1]
        rw [hconst, ciSup_const]
        simp [hc1]
  rw [ProbabilisticPIR.maximalLeakage_def]
  congr 1
  rw [Finset.sum_congr rfl fun q _ ↦ hsup_eq q]
  rw [Finset.sum_add_distrib, (S.queryMarginal p k₀ n).sum_toReal_eq_one, ← Finset.sum_filter,
    Finset.sum_const, card_singleton_queries_notMem k₀, nsmul_eq_mul]
  have hle_M : N + (K - 1) * L ≤ M := step1_plus_singletons_le_options hN hK
  have hcast1 : ((N + (K - 1) * L : ℕ) : ℝ) = (N : ℝ) + ((K - 1) * L : ℕ) := by push_cast; ring
  have hcast2 : ((M - (N + (K - 1) * L) : ℕ) : ℝ) =
      ((M - N : ℕ) : ℝ) - ((K - 1) * L : ℕ) := by
    rw [Nat.cast_sub hle_M, Nat.cast_sub hNM]
    push_cast
    ring
  rw [hcast1, hcast2]
  linarith

/-- Closed-form maximal leakage for `symmetricTSCProtocol` under any two-level option distribution
(`τ₁` on `m.1 < N`, `τ₂` on `N ≤ m.1`, with `τ₂ ≤ τ₁`). -/
theorem symmetricTSCProtocol_maximalLeakage_twoLevel {K N : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (A : Type*) [AddCommGroup A] {p : PMF (Fin (N ^ K))} {τ₁ τ₂ : ℝ}
    (hτ₁ : ∀ m : Fin (N ^ K), m.1 < N → (p m).toReal = τ₁)
    (hτ₂ : ∀ m : Fin (N ^ K), N ≤ m.1 → (p m).toReal = τ₂) (hle : τ₂ ≤ τ₁) (n : Fin N) :
    (symmetricTSCProtocol K N hN (by omega) A).maximalLeakage p n =
      Real.log (((N + (K - 1) * (N - 1) : ℕ) : ℝ) * τ₁ +
        ((N ^ K - (N + (K - 1) * (N - 1)) : ℕ) : ℝ) * τ₂) := by
  have hM : N ^ K = N * (N - 1 + 1) ^ (K - 1) := (tscOptionCount_eq (by omega) (by omega)).symm
  rw [symmetricTSCProtocol_def, ProbabilisticPIR.reindexOptions_maximalLeakage]
  have h1 : ∀ m : Fin (N * (N - 1 + 1) ^ (K - 1)), m.1 < N →
      ((p.map (Fin.cast hM)) m).toReal = τ₁ := fun m hm ↦ by
    rw [map_finCast_toReal]
    exact hτ₁ _ (by simpa using hm)
  have h2 : ∀ m : Fin (N * (N - 1 + 1) ^ (K - 1)), N ≤ m.1 →
      ((p.map (Fin.cast hM)) m).toReal = τ₂ := fun m hm ↦ by
    rw [map_finCast_toReal]
    exact hτ₂ _ (by simpa using hm)
  rw [subsetSumPIRProtocol_maximalLeakage_twoLevel hN hK (le_refl _) A h1 h2 hle n, ← hM]

/-! ### Pascal-identity optimality across all option distributions -/

private lemma choose_mul_sub_eq {K r : ℕ} (hK : 1 ≤ K) (hr : 1 ≤ r) :
    (K - r) * K.choose r = K * (K - 1).choose r := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_add_right, Nat.add_sub_cancel]
  by_cases hjk : j ≤ k
  · have h1 := Nat.choose_succ_succ' k j
    have h2 := Nat.add_one_mul_choose_eq k j
    zify [hjk] at h1 h2 ⊢
    nlinarith
  · have hgt1 : k < j + 1 := by omega
    have hgt2 : k + 1 < j + 1 ∨ k - j = 0 := Or.inr (by omega)
    rw [Nat.choose_eq_zero_of_lt hgt1, mul_zero]
    rcases hgt2 with h | h
    · rw [Nat.choose_eq_zero_of_lt h, mul_zero]
    · rw [h, zero_mul]

private lemma pascal_telescoping_bound {K L : ℕ} (hK : 2 ≤ K) (hL : 1 ≤ L) (σ : ℕ → ℝ) :
    let mCard : ℕ → ℝ := fun s ↦ ((K - 1).choose s * L ^ s : ℕ)
    let qCard : ℕ → ℝ := fun r ↦ (K.choose r * L ^ r : ℕ)
    let sM : ℝ := ∑ s ∈ Finset.Icc 1 (K - 1), mCard s
    let sQ : ℝ := ∑ r ∈ Finset.Icc 2 K, qCard r
    ∃ w : ℕ → ℝ, w 1 = 0 ∧ w K = 0 ∧
      (∀ r ∈ Finset.Icc 2 (K - 1), 0 ≤ w r ∧ w r ≤ qCard r) ∧
      (∑ r ∈ Finset.Icc 2 K, ((qCard r - w r) * σ (r - 1) + w r * σ r)) =
        (sQ / sM) * ∑ s ∈ Finset.Icc 1 (K - 1), mCard s * σ s := by
  intro mCard qCard sM sQ
  have hsM_pos : 0 < sM := by
    have h1mem : 1 ∈ Finset.Icc 1 (K - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    have hm1_pos : 0 < mCard 1 := by
      dsimp [mCard]
      rw [Nat.choose_one_right, pow_one]
      exact_mod_cast Nat.mul_pos (by omega : 0 < K - 1) hL
    exact lt_of_lt_of_le hm1_pos
      (Finset.single_le_sum (fun s _ ↦ by dsimp [mCard]; positivity) h1mem)
  let c : ℝ := sQ / sM
  let w : ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.Icc 1 (r - 1), (qCard (j + 1) - c * mCard j)
  have hw1 : w 1 = 0 := by simp [w]
  have hshift_Q : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, qCard (j + 1) =
      ∑ r ∈ Finset.Icc 2 (n + 1), qCard r := fun n ↦ by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rcases Finset.mem_Icc.1 hj with ⟨h1, h2⟩
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ hEq; omega
    · intro r hr; rcases Finset.mem_Icc.1 hr with ⟨h1, h2⟩
      exact ⟨r - 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intros; rfl
  have hwK : w K = 0 := by
    dsimp [w, c]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hshift_Q (K - 1),
      Nat.sub_add_cancel (by omega : 1 ≤ K)]
    change sQ - sQ / sM * sM = 0
    rw [div_mul_cancel₀ _ hsM_pos.ne', sub_self]
  have hpascal : ∀ j : ℕ, qCard (j + 1) = mCard (j + 1) + (L : ℝ) * mCard j := fun j ↦ by
    dsimp [qCard, mCard]
    have hK1 : (K - 1) + 1 = K := Nat.sub_add_cancel (by omega)
    rw [← hK1, Nat.choose_succ_succ' (K - 1) j, pow_succ']
    push_cast
    ring
  have hsum_pascal : ∀ n : ℕ, 1 ≤ n →
      ∑ j ∈ Finset.Icc 1 n, qCard (j + 1) =
        mCard (n + 1) - mCard 1 + (L + 1 : ℝ) * ∑ j ∈ Finset.Icc 1 n, mCard j := fun n hn ↦ by
    simp_rw [hpascal]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have htel : (∑ j ∈ Finset.Icc 1 n, mCard (j + 1)) + mCard 1 =
        (∑ j ∈ Finset.Icc 1 n, mCard j) + mCard (n + 1) := by
      have hsh : ∑ j ∈ Finset.Icc 1 n, mCard (j + 1) = ∑ j ∈ Finset.Icc 2 (n + 1), mCard j := by
        refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rcases Finset.mem_Icc.1 hj with ⟨h1, h2⟩
          exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        · intro j₁ _ j₂ _ hEq; omega
        · intro r hr; rcases Finset.mem_Icc.1 hr with ⟨h1, h2⟩
          exact ⟨r - 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intros; rfl
      have hL_split : insert 1 (Finset.Icc 2 (n + 1)) = Finset.Icc 1 (n + 1) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hR_split : insert (n + 1) (Finset.Icc 1 n) = Finset.Icc 1 (n + 1) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have h1_not : (1 : ℕ) ∉ Finset.Icc 2 (n + 1) := by simp
      have hn_not : n + 1 ∉ Finset.Icc 1 n := by simp
      have hL_sum := Finset.sum_insert h1_not (f := mCard)
      have hR_sum := Finset.sum_insert hn_not (f := mCard)
      rw [hL_split] at hL_sum
      rw [hR_split] at hR_sum
      linarith
    linarith
  have hc_eq : c = (L + 1 : ℝ) - mCard 1 / sM := by
    have hK_sum := hsum_pascal (K - 1) (by omega)
    rw [hshift_Q (K - 1), Nat.sub_add_cancel (by omega : 1 ≤ K)] at hK_sum
    have hmK : mCard K = 0 := by
      dsimp [mCard]
      have hlt : K - 1 < K := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, Nat.cast_zero]
    rw [hmK, zero_sub] at hK_sum
    dsimp [c]
    have hEq : sQ = - mCard 1 + (L + 1 : ℝ) * sM := hK_sum
    rw [hEq]
    field_simp [hsM_pos.ne']
    ring
  have hratio : ∀ {j k : ℕ}, j ≤ k →
      qCard (k + 1) * mCard j ≤ qCard (j + 1) * mCard k := fun {j k} hjk ↦ by
    have hid : ∀ t : ℕ, qCard (t + 1) * (t + 1 : ℝ) = (K * L : ℝ) * mCard t := fun t ↦ by
      dsimp [qCard, mCard]
      have hK1 : (K - 1) + 1 = K := Nat.sub_add_cancel (by omega)
      have hch := (Nat.add_one_mul_choose_eq (K - 1) t).symm
      rw [hK1] at hch
      have hpow : L ^ (t + 1) = L * L ^ t := pow_succ' L t
      have hnat : K.choose (t + 1) * L ^ (t + 1) * (t + 1) =
          K * L * ((K - 1).choose t * L ^ t) := by
        calc K.choose (t + 1) * L ^ (t + 1) * (t + 1)
            = (K.choose (t + 1) * (t + 1)) * (L * L ^ t) := by rw [hpow]; ring
          _ = (K * (K - 1).choose t) * (L * L ^ t) := by rw [hch]
          _ = K * L * ((K - 1).choose t * L ^ t) := by ring
      exact_mod_cast hnat
    have hpos : (0 : ℝ) < (j + 1 : ℝ) * (k + 1 : ℝ) := by positivity
    have hle_jk : (j + 1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hjk 1
    have hnonneg : 0 ≤ (K * L : ℝ) * mCard j * mCard k := by dsimp [mCard]; positivity
    have hmul : (qCard (k + 1) * mCard j) * ((j + 1 : ℝ) * (k + 1 : ℝ)) ≤
        (qCard (j + 1) * mCard k) * ((j + 1 : ℝ) * (k + 1 : ℝ)) := by
      calc (qCard (k + 1) * mCard j) * ((j + 1 : ℝ) * (k + 1 : ℝ))
          = (qCard (k + 1) * (k + 1 : ℝ)) * mCard j * (j + 1 : ℝ) := by ring
        _ = (K * L : ℝ) * mCard j * mCard k * (j + 1 : ℝ) := by rw [hid k]; ring
        _ ≤ (K * L : ℝ) * mCard j * mCard k * (k + 1 : ℝ) :=
            mul_le_mul_of_nonneg_left hle_jk hnonneg
        _ = (qCard (j + 1) * (j + 1 : ℝ)) * mCard k * (k + 1 : ℝ) := by rw [hid j]
        _ = (qCard (j + 1) * mCard k) * ((j + 1 : ℝ) * (k + 1 : ℝ)) := by ring
    exact le_of_mul_le_mul_right hmul hpos
  refine ⟨w, hw1, hwK, ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_Icc.1 hr with ⟨hr2, hrK⟩
    constructor
    · -- 0 ≤ w r via prefix mediant of decreasing ratio qCard (j + 1) / mCard j
      dsimp [w]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_nonneg]
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ hsM_pos]
      have hunion : Finset.Icc 1 (K - 1) =
          Finset.Icc 1 (r - 1) ∪ Finset.Icc r (K - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (r - 1)) (Finset.Icc r (K - 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have := (Finset.mem_Icc.1 hx1).2; have := (Finset.mem_Icc.1 hx2).1; omega
      have hsQ_eq : sQ = ∑ k ∈ Finset.Icc 1 (K - 1), qCard (k + 1) := by
        dsimp [sQ]
        rw [hshift_Q (K - 1), Nat.sub_add_cancel (by omega : 1 ≤ K)]
      have hsM_eq : sM = (∑ k ∈ Finset.Icc 1 (r - 1), mCard k) +
          ∑ k ∈ Finset.Icc r (K - 1), mCard k := by
        dsimp [sM]
        rw [hunion, Finset.sum_union hdisj]
      rw [hsQ_eq, hunion, Finset.sum_union hdisj, hsM_eq, add_mul, mul_add]
      have htail : (∑ k ∈ Finset.Icc r (K - 1), qCard (k + 1)) *
            (∑ j ∈ Finset.Icc 1 (r - 1), mCard j) ≤
          (∑ j ∈ Finset.Icc 1 (r - 1), qCard (j + 1)) *
            (∑ k ∈ Finset.Icc r (K - 1), mCard k) := by
        rw [Finset.sum_mul_sum, mul_comm, Finset.sum_mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun j hj ↦ ?_
        have hjr : j ≤ r - 1 := (Finset.mem_Icc.1 hj).2
        have hrk : r ≤ k := (Finset.mem_Icc.1 hk).1
        rw [mul_comm (mCard k)]
        exact hratio (by omega)
      linarith
    · -- w r ≤ qCard r via Pascal closed form
      have hw_r : w r = mCard r - mCard 1 *
          (1 - (∑ j ∈ Finset.Icc 1 (r - 1), mCard j) / sM) := by
        dsimp [w]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_pascal (r - 1) (by omega),
          Nat.sub_add_cancel (by omega : 1 ≤ r), hc_eq]
        ring
      have hq_r : qCard r = mCard r + (L : ℝ) * mCard (r - 1) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hpascal (r - 1)
      have hsub_le : ∑ j ∈ Finset.Icc 1 (r - 1), mCard j ≤ sM := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ by dsimp [mCard]; positivity)
        intro j hj; rcases Finset.mem_Icc.1 hj with ⟨h1, h2⟩
        exact Finset.mem_Icc.2 ⟨h1, by omega⟩
      have hdiv_le : (∑ j ∈ Finset.Icc 1 (r - 1), mCard j) / sM ≤ 1 :=
        (div_le_one hsM_pos).2 hsub_le
      have hm1_nonneg : 0 ≤ mCard 1 := by dsimp [mCard]; positivity
      have hmr1_nonneg : 0 ≤ (L : ℝ) * mCard (r - 1) := by dsimp [mCard]; positivity
      have hprod_nonneg : 0 ≤ mCard 1 * (1 - (∑ j ∈ Finset.Icc 1 (r - 1), mCard j) / sM) :=
        mul_nonneg hm1_nonneg (by linarith)
      linarith
  · -- Telescoping sum
    have hstep : ∀ s ∈ Finset.Icc 1 (K - 1),
        w (s + 1) = w s + (qCard (s + 1) - c * mCard s) := fun s hs ↦ by
      rcases Finset.mem_Icc.1 hs with ⟨hs1, _⟩
      dsimp [w]
      have hEq : Finset.Icc 1 s = insert s (Finset.Icc 1 (s - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : s ∉ Finset.Icc 1 (s - 1) := by simp; omega
      rw [hEq, Finset.sum_insert hnot]
      ring
    simp_rw [add_comm (_ * σ (_ - 1))]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ r ∈ Finset.Icc 2 K, (qCard r - w r) * σ (r - 1) =
        ∑ s ∈ Finset.Icc 1 (K - 1), (qCard (s + 1) - w (s + 1)) * σ s := by
      refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
      · intro r hr; rcases Finset.mem_Icc.1 hr with ⟨h2, hK'⟩
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      · intro r₁ hr₁ r₂ hr₂ hEq
        have := (Finset.mem_Icc.1 hr₁).1; have := (Finset.mem_Icc.1 hr₂).1; omega
      · intro s hs; rcases Finset.mem_Icc.1 hs with ⟨h1, h2⟩
        exact ⟨s + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        have := (Finset.mem_Icc.1 hr).1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have h2 : ∑ r ∈ Finset.Icc 2 K, w r * σ r =
        ∑ s ∈ Finset.Icc 1 (K - 1), w s * σ s := by
      have hL_eq : insert 1 (Finset.Icc 2 K) = Finset.Icc 1 K := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hR_eq : insert K (Finset.Icc 1 (K - 1)) = Finset.Icc 1 K := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have h1_not : (1 : ℕ) ∉ Finset.Icc 2 K := by simp
      have hK_not : K ∉ Finset.Icc 1 (K - 1) := by simp; omega
      have hL_sum := Finset.sum_insert h1_not (f := fun r ↦ w r * σ r)
      have hR_sum := Finset.sum_insert hK_not (f := fun r ↦ w r * σ r)
      rw [hL_eq, hw1, zero_mul, zero_add] at hL_sum
      rw [hR_eq, hwK, zero_mul, zero_add] at hR_sum
      linarith
    rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [hstep s hs]
    dsimp [c]
    ring

/-- Database-averaged exponentiated maximal leakage of ANY option distribution `p` achieving
expected download cost `D` on `subsetSumPIRProtocol` is bounded below by the two-level value. -/
theorem subsetSumPIRProtocol_avg_exp_maximalLeakage_ge {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A]
    {p : PMF (Fin (N * (L + 1) ^ (K - 1)))} {θ₀ : Fin K} {D : ℝ}
    (hD : (subsetSumPIRProtocol K N L hN (by omega) A).expectedDownloadCost θ₀ p = D) :
    ((N + (K - 1) * L : ℕ) : ℝ) * ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) +
        ((N * (L + 1) ^ (K - 1) - (N + (K - 1) * L) : ℕ) : ℝ) *
          ((L : ℝ) * (D - 1) / (((N * (L + 1) ^ (K - 1) - N : ℕ) : ℝ))) ≤
      (N : ℝ)⁻¹ * ∑ n : Fin N,
        Real.exp ((subsetSumPIRProtocol K N L hN (by omega) A).maximalLeakage p n) := by
  classical
  let M := N * (L + 1) ^ (K - 1)
  let S := subsetSumPIRProtocol K N L hN (by omega) A
  change _ ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, Real.exp (S.maximalLeakage p n)
  have : Nonempty (Fin K) := ⟨θ₀⟩
  have hNM : N < M := by
    have hpow : 2 ≤ (L + 1) ^ (K - 1) := by
      calc 2 ≤ L + 1 := by omega
        _ = (L + 1) ^ 1 := (pow_one _).symm
        _ ≤ (L + 1) ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [M]
    nlinarith
  let τ₁ : ℝ := (1 - (L : ℝ) * (D - 1)) / (N : ℝ)
  let τ₂ : ℝ := (L : ℝ) * (D - 1) / ((M - N : ℕ) : ℝ)
  let piMass : ℕ → ℝ := fun s ↦ ∑ m ∈ Finset.univ.filter
    (fun m : Fin M ↦ (querySupport (optionSideQuery K L (by omega) m)).card = s), (p m).toReal
  have hLD : (L : ℝ) * (D - 1) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal := by
    have hE := subsetSumPIRProtocol_expectedDownloadCost hN (by omega) hL1 hLN A θ₀ p
    rw [hD] at hE
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hsub : D - 1 =
        (L : ℝ)⁻¹ * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal := by
      linarith
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hLne, one_mul]
  have hpi0 : piMass 0 = (N : ℝ) * τ₁ := by
    have hfilt : Finset.univ.filter
        (fun m : Fin M ↦ (querySupport (optionSideQuery K L (by omega) m)).card = 0) =
        Finset.univ.filter (fun m : Fin M ↦ m.1 < N) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, card_querySupport_eq_zero_iff,
        optionSideQuery_eq_emptyQuery_iff]
    dsimp [piMass, τ₁]
    rw [hfilt]
    have htot := p.sum_toReal_eq_one
    have hsplit : (∑ m : Fin M, (p m).toReal) =
        (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < N), (p m).toReal) +
          ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal := by
      rw [← Finset.sum_union]
      · congr 1
        ext m
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact Nat.lt_or_ge m.1 N
      · rw [Finset.disjoint_left]; intro m hm1 hm2
        have := (Finset.mem_filter.1 hm1).2; have := (Finset.mem_filter.1 hm2).2; omega
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [hLD, mul_div_cancel₀ _ hNne]
    linarith
  have hpi_sum : ∑ s ∈ Finset.Icc 1 (K - 1), piMass s = ((M - N : ℕ) : ℝ) * τ₂ := by
    have hpart : (∑ s ∈ Finset.Icc 1 (K - 1), piMass s) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal := by
      dsimp [piMass]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext m
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, ⟨hs1, _⟩, rfl⟩
          have hne0 : (querySupport (optionSideQuery K L (by omega) m)).card ≠ 0 := by omega
          rw [ne_eq, card_querySupport_eq_zero_iff, optionSideQuery_eq_emptyQuery_iff] at hne0
          omega
        · intro hle
          have hnlt : ¬ m.1 < N := by omega
          rw [← optionSideQuery_eq_emptyQuery_iff (K := K) (L := L) (by omega),
            ← card_querySupport_eq_zero_iff] at hnlt
          have hle_K1 : (querySupport (optionSideQuery K L (by omega) m)).card ≤ K - 1 := by
            simpa using Finset.card_le_univ (querySupport (optionSideQuery K L (by omega) m))
          exact ⟨_, ⟨by omega, hle_K1⟩, rfl⟩
      · intro s₁ _ s₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        exact hne ((Finset.mem_filter.1 hm1).2.symm.trans (Finset.mem_filter.1 hm2).2)
    have hMNne : ((M - N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    dsimp [τ₂]
    rw [hpart, ← hLD, mul_div_cancel₀ _ hMNne]
  -- Express ∑_n exp(maximalLeakage p n) as ∑_r B(r)
  let B : ℕ → ℝ := fun r ↦ ∑ q ∈ Finset.univ.filter
    (fun q : SubsetSumQuery K L ↦ (querySupport q).card = r),
      ∑ n : Fin N, ⨆ θ : Fin K, (S.queryMarginal p θ n q).toReal
  have hexp_sum : (∑ n : Fin N, Real.exp (S.maximalLeakage p n)) =
      ∑ r ∈ Finset.range (K + 1), B r := by
    have hexp : ∀ n : Fin N, Real.exp (S.maximalLeakage p n) =
        ∑ q : SubsetSumQuery K L, ⨆ θ : Fin K, (S.queryMarginal p θ n q).toReal := fun n ↦ by
      rw [ProbabilisticPIR.maximalLeakage_def, Real.exp_log]
      have hge1 : 1 ≤ ∑ q : SubsetSumQuery K L,
          ⨆ θ : Fin K, (S.queryMarginal p θ n q).toReal := by
        rw [← (S.queryMarginal p θ₀ n).sum_toReal_eq_one]
        exact Finset.sum_le_sum fun q _ ↦
          le_ciSup (f := fun θ : Fin K ↦ (S.queryMarginal p θ n q).toReal)
            (Finite.bddAbove_range _) θ₀
      linarith
    simp_rw [hexp]
    rw [Finset.sum_comm]
    dsimp [B]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext q
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, true_iff]
      have hleK : (querySupport q).card ≤ K := by simpa using Finset.card_le_univ (querySupport q)
      exact ⟨(querySupport q).card, by omega, rfl⟩
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact hne ((Finset.mem_filter.1 hq1).2.symm.trans (Finset.mem_filter.1 hq2).2)
  -- Lower bound for r = 0
  have hB0 : ((N - L : ℕ) : ℝ) * piMass 0 +
      ((N - 1 - L : ℕ) : ℝ) * (∑ s ∈ Finset.Icc 1 (K - 1), piMass s) ≤ B 0 := by
    have hQ0 : Finset.univ.filter
        (fun q : SubsetSumQuery K L ↦ (querySupport q).card = 0) = {emptyQuery K L} := by
      ext q; simp
    dsimp [B]
    rw [hQ0, Finset.sum_singleton]
    have hle_θ₀ : ∑ n : Fin N, (S.queryMarginal p θ₀ n (emptyQuery K L)).toReal ≤
        ∑ n : Fin N, ⨆ θ : Fin K, (S.queryMarginal p θ n (emptyQuery K L)).toReal :=
      Finset.sum_le_sum fun n _ ↦
        le_ciSup (f := fun θ : Fin K ↦ (S.queryMarginal p θ n (emptyQuery K L)).toReal)
          (Finite.bddAbove_range _) θ₀
    have hsum_θ₀ : ∑ n : Fin N, (S.queryMarginal p θ₀ n (emptyQuery K L)).toReal =
        ((N - L : ℕ) : ℝ) * piMass 0 +
          ((N - 1 - L : ℕ) : ℝ) * (∑ s ∈ Finset.Icc 1 (K - 1), piMass s) := by
      simp_rw [queryMarginal_toReal_eq_sum_filter, Finset.sum_filter]
      rw [Finset.sum_comm]
      have hm_eq : ∀ m : Fin M,
          (∑ x : Fin N, if S.query θ₀ m x = emptyQuery K L then (p m).toReal else 0) =
            (p m).toReal * if m.1 < N then ((N - L : ℕ) : ℝ) else ((N - 1 - L : ℕ) : ℝ) :=
        fun m ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
            subsetSumPIRProtocol_card_db_emptyQuery hN (by omega) hLN A θ₀ m]
          split_ifs <;> rfl
      simp_rw [hm_eq]
      have hsplit : (∑ m : Fin M, (p m).toReal *
            if m.1 < N then ((N - L : ℕ) : ℝ) else ((N - 1 - L : ℕ) : ℝ)) =
          (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < N),
              (p m).toReal * ((N - L : ℕ) : ℝ)) +
            ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1),
              (p m).toReal * ((N - 1 - L : ℕ) : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin M ↦ m.1 < N)]
        congr 1
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          simp [(Finset.mem_filter.1 hm).2]
        · refine Finset.sum_congr ?_ fun m hm ↦ ?_
          · ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · have hnlt : ¬ m.1 < N := not_lt.2 (Finset.mem_filter.1 hm).2
            simp [hnlt]
      rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul, hpi0, hpi_sum, ← hLD]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hMNne : ((M - N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have htot := p.sum_toReal_eq_one
      have htot_split : (∑ m : Fin M, (p m).toReal) =
          (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < N), (p m).toReal) +
            ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin M ↦ m.1 < N)]
        congr 2; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have h1sub : (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < N), (p m).toReal) =
          1 - ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal := by
        linarith
      dsimp [τ₁, τ₂]
      rw [mul_div_cancel₀ _ hNne, mul_div_cancel₀ _ hMNne, hLD, h1sub]
      ring
    linarith
  -- Double-counting Identity 1: for all 1 ≤ r ≤ K, (K * L : ℝ) * piMass (r - 1) ≤ r * B r
  have hId1 : ∀ {r : ℕ}, 1 ≤ r → (K * L : ℝ) * piMass (r - 1) ≤ (r : ℝ) * B r := fun {r} hr ↦ by
    let Qr := Finset.univ.filter (fun q : SubsetSumQuery K L ↦ (querySupport q).card = r)
    have hbound : ∑ q ∈ Qr, ∑ n : Fin N, ∑ θ ∈ querySupport q,
          (S.queryMarginal p θ n q).toReal ≤ (r : ℝ) * B r := by
      dsimp [B]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hcard_q : (querySupport q).card = r := (Finset.mem_filter.1 hq).2
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hle_sup : ∑ θ ∈ querySupport q, (S.queryMarginal p θ n q).toReal ≤
          ∑ _θ ∈ querySupport q, ⨆ k : Fin K, (S.queryMarginal p k n q).toReal :=
        Finset.sum_le_sum fun θ _ ↦
          le_ciSup (f := fun k : Fin K ↦ (S.queryMarginal p k n q).toReal)
            (Finite.bddAbove_range _) θ
      rw [Finset.sum_const, hcard_q, nsmul_eq_mul] at hle_sup
      exact hle_sup
    have hexact : ∑ q ∈ Qr, ∑ n : Fin N, ∑ θ ∈ querySupport q,
          (S.queryMarginal p θ n q).toReal = (K * L : ℝ) * piMass (r - 1) := by
      have h1 : ∑ q ∈ Qr, ∑ n : Fin N, ∑ θ ∈ querySupport q,
            (S.queryMarginal p θ n q).toReal =
          ∑ θ : Fin K, ∑ m : Fin M, (p m).toReal *
            ((Finset.univ.filter (fun n : Fin N ↦
              (querySupport (S.query θ m n)).card = r ∧ S.query θ m n θ ≠ none)).card : ℝ) := by
        simp_rw [queryMarginal_toReal_eq_sum_filter]
        trans ∑ θ : Fin K, ∑ m : Fin M, ∑ n : Fin N, ∑ q : SubsetSumQuery K L,
            if (querySupport q).card = r ∧ q θ ≠ none ∧ S.query θ m n = q
            then (p m).toReal else 0
        · have hstep1 : (∑ q ∈ Qr, ∑ n : Fin N, ∑ θ ∈ querySupport q,
              ∑ m ∈ Finset.univ.filter (fun m ↦ S.query θ m n = q), (p m).toReal) =
              ∑ x : SubsetSumQuery K L, ∑ n : Fin N, ∑ θ : Fin K, ∑ m : Fin M,
                if (querySupport x).card = r ∧ x θ ≠ none ∧ S.query θ m n = x
                then (p m).toReal else 0 := by
            dsimp [Qr]
            rw [Finset.sum_filter]
            refine Fintype.sum_congr _ _ fun q ↦ ?_
            by_cases hqr : (querySupport q).card = r
            · simp only [hqr, ↓reduceIte, true_and]
              refine Fintype.sum_congr _ _ fun n ↦ ?_
              have hsupp : querySupport q = Finset.univ.filter (fun θ : Fin K ↦ q θ ≠ none) := by
                ext θ; simp
              rw [hsupp, Finset.sum_filter]
              refine Fintype.sum_congr _ _ fun θ ↦ ?_
              by_cases hθ' : q θ = none
              · simp [hθ']
              · simp only [ne_eq, hθ', not_false_eq_true, true_and, ↓reduceIte, Finset.sum_filter]
                exact Fintype.sum_congr _ _ fun m ↦ by split_ifs <;> rfl
            · simp [hqr]
          rw [hstep1]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Fintype.sum_congr _ _ fun θ ↦ ?_
          conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        · refine Fintype.sum_congr _ _ fun θ ↦ Fintype.sum_congr _ _ fun m ↦ ?_
          have hinner : ∀ n : Fin N,
              (∑ q : SubsetSumQuery K L,
                if (querySupport q).card = r ∧ q θ ≠ none ∧ S.query θ m n = q
                then (p m).toReal else 0) =
              if (querySupport (S.query θ m n)).card = r ∧ S.query θ m n θ ≠ none
              then (p m).toReal else 0 := fun n ↦ by
            rw [Finset.sum_eq_single (S.query θ m n)]
            · simp
            · intro q _ hne; simp [hne.symm]
            · simp
          simp_rw [hinner]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h1]
      have hm_card : ∀ (θ : Fin K) (m : Fin M),
          ((Finset.univ.filter (fun n : Fin N ↦
            (querySupport (S.query θ m n)).card = r ∧ S.query θ m n θ ≠ none)).card : ℝ) =
            if (querySupport (optionSideQuery K L (by omega) m)).card = r - 1
            then (L : ℝ) else 0 := fun θ m ↦ by
        rw [subsetSumPIRProtocol_card_db_mem_querySupport hN (by omega) hLN A θ m hr]
        split_ifs <;> simp
      simp_rw [hm_card]
      have hθ_const :
          (∑ m : Fin M, (p m).toReal *
            if (querySupport (optionSideQuery K L (by omega) m)).card = r - 1
            then (L : ℝ) else 0) = (L : ℝ) * piMass (r - 1) := by
        dsimp [piMass]
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Fintype.sum_congr _ _ fun m ↦ ?_
        split_ifs <;> ring
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hθ_const, nsmul_eq_mul]
      ring
    linarith
  -- Double-counting Identity 2: for 1 ≤ r ≤ K - 1, K * piMass r ≤ (K - r) * B r
  have hId2 : ∀ {r : ℕ}, 1 ≤ r → r ≤ K - 1 → (K : ℝ) * piMass r ≤ ((K - r : ℕ) : ℝ) * B r :=
    fun {r} hr hrK ↦ by
      let Qr := Finset.univ.filter (fun q : SubsetSumQuery K L ↦ (querySupport q).card = r)
      have hbound : ∑ q ∈ Qr, ∑ n : Fin N, ∑ θ ∈ (querySupport q)ᶜ,
            (S.queryMarginal p θ n q).toReal ≤ ((K - r : ℕ) : ℝ) * B r := by
        dsimp [B]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hcard_q : ((querySupport q)ᶜ).card = K - r := by
          rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.1 hq).2]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hle_sup : ∑ θ ∈ (querySupport q)ᶜ, (S.queryMarginal p θ n q).toReal ≤
            ∑ _θ ∈ (querySupport q)ᶜ, ⨆ k : Fin K, (S.queryMarginal p k n q).toReal :=
          Finset.sum_le_sum fun θ _ ↦
            le_ciSup (f := fun k : Fin K ↦ (S.queryMarginal p k n q).toReal)
              (Finite.bddAbove_range _) θ
        rw [Finset.sum_const, hcard_q, nsmul_eq_mul] at hle_sup
        exact hle_sup
      have hexact : ∑ q ∈ Qr, ∑ n : Fin N, ∑ θ ∈ (querySupport q)ᶜ,
            (S.queryMarginal p θ n q).toReal = (K : ℝ) * piMass r := by
        simp_rw [queryMarginal_toReal_eq_sum_filter]
        trans ∑ θ : Fin K, ∑ m : Fin M, ∑ n : Fin N, ∑ q : SubsetSumQuery K L,
            if (querySupport q).card = r ∧ q θ = none ∧ S.query θ m n = q
            then (p m).toReal else 0
        · have hstep1 : (∑ q ∈ Qr, ∑ n : Fin N, ∑ θ ∈ (querySupport q)ᶜ,
              ∑ m ∈ Finset.univ.filter (fun m ↦ S.query θ m n = q), (p m).toReal) =
              ∑ x : SubsetSumQuery K L, ∑ n : Fin N, ∑ θ : Fin K, ∑ m : Fin M,
                if (querySupport x).card = r ∧ x θ = none ∧ S.query θ m n = x
                then (p m).toReal else 0 := by
            dsimp [Qr]
            rw [Finset.sum_filter]
            refine Fintype.sum_congr _ _ fun q ↦ ?_
            by_cases hqr : (querySupport q).card = r
            · simp only [hqr, ↓reduceIte, true_and]
              refine Fintype.sum_congr _ _ fun n ↦ ?_
              have hcompl : (querySupport q)ᶜ =
                  Finset.univ.filter (fun θ : Fin K ↦ q θ = none) := by
                ext θ; simp
              rw [hcompl, Finset.sum_filter]
              refine Fintype.sum_congr _ _ fun θ ↦ ?_
              by_cases hθ' : q θ = none
              · simp only [hθ', true_and, ↓reduceIte, Finset.sum_filter]
                exact Fintype.sum_congr _ _ fun m ↦ by split_ifs <;> rfl
              · simp [hθ']
            · simp [hqr]
          rw [hstep1]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Fintype.sum_congr _ _ fun θ ↦ ?_
          conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        · trans ∑ θ : Fin K, ∑ m : Fin M, (p m).toReal *
              ((Finset.univ.filter (fun n : Fin N ↦
                (querySupport (S.query θ m n)).card = r ∧ S.query θ m n θ = none)).card : ℝ)
          · refine Fintype.sum_congr _ _ fun θ ↦ Fintype.sum_congr _ _ fun m ↦ ?_
            have hinner : ∀ n : Fin N,
                (∑ q : SubsetSumQuery K L,
                  if (querySupport q).card = r ∧ q θ = none ∧ S.query θ m n = q
                  then (p m).toReal else 0) =
                if (querySupport (S.query θ m n)).card = r ∧ S.query θ m n θ = none
                then (p m).toReal else 0 := fun n ↦ by
              rw [Finset.sum_eq_single (S.query θ m n)]
              · simp
              · intro q _ hne; simp [hne.symm]
              · simp
            simp_rw [hinner]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          · have hm_card : ∀ (θ : Fin K) (m : Fin M),
                ((Finset.univ.filter (fun n : Fin N ↦
                  (querySupport (S.query θ m n)).card = r ∧
                    S.query θ m n θ = none)).card : ℝ) =
                  if (querySupport (optionSideQuery K L (by omega) m)).card = r
                  then (1 : ℝ) else 0 := fun θ m ↦ by
              rw [subsetSumPIRProtocol_card_db_notMem_querySupport hN (by omega) A θ m hr]
              split_ifs <;> simp
            simp_rw [hm_card]
            have hθ_const :
                (∑ m : Fin M, (p m).toReal *
                  if (querySupport (optionSideQuery K L (by omega) m)).card = r
                  then (1 : ℝ) else 0) = piMass r := by
              dsimp [piMass]
              rw [Finset.sum_filter]
              refine Fintype.sum_congr _ _ fun m ↦ ?_
              split_ifs <;> ring
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hθ_const, nsmul_eq_mul]
      linarith
  -- Combine B(0), B(1), and Pascal telescoping over r ∈ [2, K]
  let mCard : ℕ → ℝ := fun s ↦ ((K - 1).choose s * L ^ s : ℕ)
  let qCard : ℕ → ℝ := fun r ↦ (K.choose r * L ^ r : ℕ)
  let σ : ℕ → ℝ := fun s ↦ piMass s / ((N : ℝ) * mCard s)
  obtain ⟨w, hw1, hwK, hw_bounds, htel⟩ := pascal_telescoping_bound hK hL1 σ
  have hNpos : (0 : ℝ) < N := by positivity
  have hmCard_pos : ∀ {s : ℕ}, s ≤ K - 1 → 0 < mCard s := fun {s} hs ↦ by
    dsimp [mCard]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hs) (pow_pos hL1 s)
  have hqCard_pos : ∀ {r : ℕ}, r ≤ K → 0 < qCard r := fun {r} hr ↦ by
    dsimp [qCard]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hr) (pow_pos hL1 r)
  have hBr_left : ∀ {r : ℕ}, 2 ≤ r → r ≤ K →
      qCard r * σ (r - 1) ≤ (N : ℝ)⁻¹ * B r := fun {r} hr2 hrK ↦ by
    have h1 := hId1 (r := r) (by omega)
    have hr_pos : (0 : ℝ) < r := by positivity
    have hm_pos : 0 < mCard (r - 1) := hmCard_pos (by omega)
    have hch : K.choose r * r = K * (K - 1).choose (r - 1) := by
      have hK1 : (K - 1) + 1 = K := Nat.sub_add_cancel (by omega)
      have hr1 : (r - 1) + 1 = r := Nat.sub_add_cancel (by omega)
      have h := (Nat.add_one_mul_choose_eq (K - 1) (r - 1)).symm
      rwa [hK1, hr1] at h
    have hq_eq : qCard r * (r : ℝ) = (K * L : ℝ) * mCard (r - 1) := by
      dsimp [qCard, mCard]
      have hpow : L ^ r = L * L ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']
      have hn : K.choose r * L ^ r * r = K * L * ((K - 1).choose (r - 1) * L ^ (r - 1)) := by
        calc K.choose r * L ^ r * r = (K.choose r * r) * (L * L ^ (r - 1)) := by rw [hpow]; ring
          _ = (K * (K - 1).choose (r - 1)) * (L * L ^ (r - 1)) := by rw [hch]
          _ = K * L * ((K - 1).choose (r - 1) * L ^ (r - 1)) := by ring
      exact_mod_cast hn
    have hEq : qCard r * σ (r - 1) = (N : ℝ)⁻¹ * ((K * L : ℝ) * piMass (r - 1) / (r : ℝ)) := by
      dsimp [σ]
      field_simp [hNpos.ne', hr_pos.ne', hm_pos.ne']
      calc qCard r * piMass (r - 1) * (r : ℝ)
          = (qCard r * (r : ℝ)) * piMass (r - 1) := by ring
        _ = ((K * L : ℝ) * mCard (r - 1)) * piMass (r - 1) := by rw [hq_eq]
        _ = piMass (r - 1) * mCard (r - 1) * (K : ℝ) * (L : ℝ) := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hr_pos).2 (by linarith)) (by positivity)
  have hBr_right : ∀ {r : ℕ}, 2 ≤ r → r ≤ K - 1 →
      qCard r * σ r ≤ (N : ℝ)⁻¹ * B r := fun {r} hr2 hrK ↦ by
    have h2 := hId2 (r := r) (by omega) hrK
    have hKr_pos : (0 : ℝ) < ((K - r : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hm_pos : 0 < mCard r := hmCard_pos hrK
    have hch := choose_mul_sub_eq (K := K) (r := r) (by omega) (by omega)
    have hq_eq : ((K - r : ℕ) : ℝ) * qCard r = (K : ℝ) * mCard r := by
      dsimp [qCard, mCard]
      have hnat : (K - r) * (K.choose r * L ^ r) = K * ((K - 1).choose r * L ^ r) := by
        calc (K - r) * (K.choose r * L ^ r) = ((K - r) * K.choose r) * L ^ r := by ring
          _ = (K * (K - 1).choose r) * L ^ r := by rw [hch]
          _ = K * ((K - 1).choose r * L ^ r) := by ring
      exact_mod_cast hnat
    have hEq : qCard r * σ r = (N : ℝ)⁻¹ * ((K : ℝ) * piMass r / ((K - r : ℕ) : ℝ)) := by
      dsimp [σ]
      field_simp [hNpos.ne', hKr_pos.ne', hm_pos.ne']
      calc qCard r * piMass r * ((K - r : ℕ) : ℝ)
          = (((K - r : ℕ) : ℝ) * qCard r) * piMass r := by ring
        _ = ((K : ℝ) * mCard r) * piMass r := by rw [hq_eq]
        _ = piMass r * mCard r * (K : ℝ) := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hKr_pos).2 (by linarith)) (by positivity)
  have hsum_2K : ((∑ r ∈ Finset.Icc 2 K, qCard r) / (∑ s ∈ Finset.Icc 1 (K - 1), mCard s)) *
        (∑ s ∈ Finset.Icc 1 (K - 1), mCard s * σ s) ≤
      ∑ r ∈ Finset.Icc 2 K, (N : ℝ)⁻¹ * B r := by
    rw [← htel]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rcases Finset.mem_Icc.1 hr with ⟨hr2, hrK⟩
    by_cases hrEq : r = K
    · subst hrEq
      rw [hwK, sub_zero, zero_mul, add_zero]
      exact hBr_left hr2 le_rfl
    · have hrK1 : r ≤ K - 1 := by omega
      rcases hw_bounds r (Finset.mem_Icc.2 ⟨hr2, hrK1⟩) with ⟨hw0, hwq⟩
      have hq_pos : 0 < qCard r := hqCard_pos hrK
      have hl := mul_le_mul_of_nonneg_left (hBr_left hr2 hrK)
        (div_nonneg (sub_nonneg.2 hwq) hq_pos.le)
      have hr' := mul_le_mul_of_nonneg_left (hBr_right hr2 hrK1)
        (div_nonneg hw0 hq_pos.le)
      have hcomb := add_le_add hl hr'
      have hlhs : (qCard r - w r) / qCard r * (qCard r * σ (r - 1)) +
          w r / qCard r * (qCard r * σ r) =
          (qCard r - w r) * σ (r - 1) + w r * σ r := by
        field_simp [hq_pos.ne']
      have hrhs : (qCard r - w r) / qCard r * ((N : ℝ)⁻¹ * B r) +
          w r / qCard r * ((N : ℝ)⁻¹ * B r) = (N : ℝ)⁻¹ * B r := by
        field_simp [hq_pos.ne']
        ring
      linarith
  -- Evaluate the binomial sums sM and sQ and finish
  have hsM_val : ∑ s ∈ Finset.Icc 1 (K - 1), mCard s = (L + 1 : ℝ) ^ (K - 1) - 1 := by
    have hpow := add_pow (L : ℝ) 1 (K - 1)
    have hsplit : Finset.range (K - 1 + 1) = insert 0 (Finset.Icc 1 (K - 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hpow
    have hcongr : ∑ s ∈ Finset.Icc 1 (K - 1), (L : ℝ) ^ s * 1 ^ (K - 1 - s) * (K - 1).choose s =
        ∑ s ∈ Finset.Icc 1 (K - 1), mCard s := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [mCard]; push_cast; ring
    rw [hcongr] at hpow
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hpow
    linarith
  have hsQ_val : ∑ r ∈ Finset.Icc 2 K, qCard r = (L + 1 : ℝ) ^ K - 1 - (K : ℝ) * (L : ℝ) := by
    have hpow := add_pow (L : ℝ) 1 K
    have hsplit : Finset.range (K + 1) = insert 0 (insert 1 (Finset.Icc 2 K)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hpow
    have hcongr : ∑ r ∈ Finset.Icc 2 K, (L : ℝ) ^ r * 1 ^ (K - r) * K.choose r =
        ∑ r ∈ Finset.Icc 2 K, qCard r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [qCard]; push_cast; ring
    rw [hcongr] at hpow
    simp only [pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one] at hpow
    linarith
  have hsum_mσ : ∑ s ∈ Finset.Icc 1 (K - 1), mCard s * σ s =
      ((L + 1 : ℝ) ^ (K - 1) - 1) * τ₂ := by
    have hcongr : ∑ s ∈ Finset.Icc 1 (K - 1), mCard s * σ s =
        (N : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 (K - 1), piMass s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hm_pos := hmCard_pos (Finset.mem_Icc.1 hs).2
      dsimp [σ]
      field_simp [hNpos.ne', hm_pos.ne']
    rw [hcongr, hpi_sum]
    have hMN_eq : ((M - N : ℕ) : ℝ) = (N : ℝ) * ((L + 1 : ℝ) ^ (K - 1) - 1) := by
      rw [Nat.cast_sub hNM.le]
      dsimp [M]; push_cast; ring
    rw [hMN_eq]
    field_simp [hNpos.ne']
  have hsM_pos : 0 < (L + 1 : ℝ) ^ (K - 1) - 1 := by
    have h2 : (2 : ℝ) ≤ (L + 1 : ℝ) ^ (K - 1) := by
      have : 2 ≤ (L + 1) ^ (K - 1) := by
        calc 2 ≤ L + 1 := by omega
          _ = (L + 1) ^ 1 := (pow_one _).symm
          _ ≤ (L + 1) ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    linarith
  rw [hsM_val, hsQ_val, hsum_mσ] at hsum_2K
  have hcancel : (((L + 1 : ℝ) ^ K - 1 - (K : ℝ) * (L : ℝ)) / ((L + 1 : ℝ) ^ (K - 1) - 1)) *
      (((L + 1 : ℝ) ^ (K - 1) - 1) * τ₂) =
      ((L + 1 : ℝ) ^ K - 1 - (K : ℝ) * (L : ℝ)) * τ₂ := by
    field_simp [hsM_pos.ne']
  rw [hcancel] at hsum_2K
  -- Assemble B 0 + B 1 + ∑_{r=2}^K B r
  have hrange_split : ∑ r ∈ Finset.range (K + 1), B r =
      B 0 + B 1 + ∑ r ∈ Finset.Icc 2 K, B r := by
    have hsplit : Finset.range (K + 1) = insert 0 (insert 1 (Finset.Icc 2 K)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  have hB1 : (K * L : ℝ) * τ₁ ≤ (N : ℝ)⁻¹ * B 1 := by
    have h1 := hId1 (r := 1) le_rfl
    simp only [Nat.sub_self, Nat.cast_one, one_mul, hpi0] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hNpos.le)
    have hlhs : (N : ℝ)⁻¹ * ((K * L : ℝ) * ((N : ℝ) * τ₁)) = (K * L : ℝ) * τ₁ := by
      field_simp [hNpos.ne']
    linarith
  have hB0' : ((N - L : ℕ) : ℝ) * τ₁ +
      (((L + 1 : ℝ) ^ (K - 1) - 1) * ((N - 1 - L : ℕ) : ℝ)) * τ₂ ≤ (N : ℝ)⁻¹ * B 0 := by
    have hmul := mul_le_mul_of_nonneg_left hB0 (inv_nonneg.2 hNpos.le)
    rw [hpi0, hpi_sum] at hmul
    have hMN_eq : ((M - N : ℕ) : ℝ) = (N : ℝ) * ((L + 1 : ℝ) ^ (K - 1) - 1) := by
      rw [Nat.cast_sub hNM.le]
      dsimp [M]; push_cast; ring
    rw [hMN_eq] at hmul
    have hlhs : (N : ℝ)⁻¹ * (((N - L : ℕ) : ℝ) * ((N : ℝ) * τ₁) +
        ((N - 1 - L : ℕ) : ℝ) * ((N : ℝ) * ((L + 1 : ℝ) ^ (K - 1) - 1) * τ₂)) =
        ((N - L : ℕ) : ℝ) * τ₁ +
          (((L + 1 : ℝ) ^ (K - 1) - 1) * ((N - 1 - L : ℕ) : ℝ)) * τ₂ := by
      field_simp [hNpos.ne']
    linarith
  rw [← Finset.mul_sum] at hsum_2K
  rw [hexp_sum, hrange_split, mul_add, mul_add]
  have hcoeff1 : ((N - L : ℕ) : ℝ) + (K * L : ℝ) = ((N + (K - 1) * L : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : L ≤ N), Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    ring
  have hcoeff2 : ((L + 1 : ℝ) ^ (K - 1) - 1) * ((N - 1 - L : ℕ) : ℝ) +
      ((L + 1 : ℝ) ^ K - 1 - (K : ℝ) * (L : ℝ)) =
      ((M - (N + (K - 1) * L) : ℕ) : ℝ) := by
    have hle_M : N + (K - 1) * L ≤ M := step1_plus_singletons_le_options hN hK
    have hN1L : ((N - 1 - L : ℕ) : ℝ) = (N : ℝ) - 1 - (L : ℝ) := by
      have : N - 1 - L = N - (L + 1) := by omega
      rw [this, Nat.cast_sub (by omega : L + 1 ≤ N), Nat.cast_add, Nat.cast_one]
      ring
    have hLK : (L + 1 : ℝ) ^ K = (L + 1 : ℝ) * (L + 1 : ℝ) ^ (K - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ K), pow_succ']
    rw [hN1L, hLK, Nat.cast_sub hle_M]
    dsimp [M]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    ring
  have h1_eq : ((N + (K - 1) * L : ℕ) : ℝ) * τ₁ =
      ((N - L : ℕ) : ℝ) * τ₁ + (K * L : ℝ) * τ₁ := by
    rw [← hcoeff1]; ring
  have h2_eq : ((M - (N + (K - 1) * L) : ℕ) : ℝ) * τ₂ =
      (((L + 1 : ℝ) ^ (K - 1) - 1) * ((N - 1 - L : ℕ) : ℝ)) * τ₂ +
        ((L + 1 : ℝ) ^ K - 1 - (K : ℝ) * (L : ℝ)) * τ₂ := by
    rw [← hcoeff2]; ring
  change ((N + (K - 1) * L : ℕ) : ℝ) * τ₁ + ((M - (N + (K - 1) * L) : ℕ) : ℝ) * τ₂ ≤ _
  linarith

/-- For ANY option distribution `p` with expected normalized download cost `D` on
`subsetSumPIRProtocol`, some database `n` (and hence the worst-case database supremum) incurs
maximal leakage at least the two-level value. -/
theorem subsetSumPIRProtocol_maximalLeakage_lower_bound {K N L : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A]
    {p : PMF (Fin (N * (L + 1) ^ (K - 1)))} {θ₀ : Fin K} {D : ℝ}
    (hD : (subsetSumPIRProtocol K N L hN (by omega) A).expectedDownloadCost θ₀ p = D) :
    let M := N * (L + 1) ^ (K - 1)
    let bound := Real.log (((N + (K - 1) * L : ℕ) : ℝ) * ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) +
      ((M - (N + (K - 1) * L) : ℕ) : ℝ) * ((L : ℝ) * (D - 1) / ((M - N : ℕ) : ℝ)))
    (∃ n : Fin N, bound ≤ (subsetSumPIRProtocol K N L hN (by omega) A).maximalLeakage p n) ∧
      bound ≤ ⨆ n : Fin N, (subsetSumPIRProtocol K N L hN (by omega) A).maximalLeakage p n := by
  intro M bound
  let S := subsetSumPIRProtocol K N L hN (by omega) A
  let X := ((N + (K - 1) * L : ℕ) : ℝ) * ((1 - (L : ℝ) * (D - 1)) / (N : ℝ)) +
    ((M - (N + (K - 1) * L) : ℕ) : ℝ) * ((L : ℝ) * (D - 1) / ((M - N : ℕ) : ℝ))
  have havg := subsetSumPIRProtocol_avg_exp_maximalLeakage_ge hN hK hL1 hLN A hD
  change X ≤ (N : ℝ)⁻¹ * ∑ n : Fin N, Real.exp (S.maximalLeakage p n) at havg
  -- Verify X > 0
  have hX_pos : 0 < X := by
    have hE := subsetSumPIRProtocol_expectedDownloadCost hN (by omega) hL1 hLN A θ₀ p
    rw [hD] at hE
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hLD_eq : (L : ℝ) * (D - 1) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal := by
      have : D - 1 =
          (L : ℝ)⁻¹ * ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (p m).toReal := by
        linarith
      rw [this, ← mul_assoc, mul_inv_cancel₀ hLne, one_mul]
    have hLD_nonneg : 0 ≤ (L : ℝ) * (D - 1) := by
      rw [hLD_eq]
      exact Finset.sum_nonneg fun m _ ↦ ENNReal.toReal_nonneg
    have hLD_le1 : (L : ℝ) * (D - 1) ≤ 1 := by
      rw [hLD_eq, ← p.sum_toReal_eq_one]
      exact Finset.sum_le_univ_sum_of_nonneg fun m ↦ ENNReal.toReal_nonneg
    have hNM : N < M := by
      have : N + (K - 1) * L ≤ M := step1_plus_singletons_le_options hN hK
      have : 1 ≤ (K - 1) * L := Nat.mul_pos (by omega) hL1
      omega
    have hM_gt : N + (K - 1) * L < M := by
      dsimp [M]
      rw [← sum_stepOptionCount (N := N) (K := K) (L := L) (by omega)]
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range K := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.2 (by omega)
      have hle := Finset.sum_le_sum_of_subset hsub (f := stepOptionCount N K L)
      rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)] at hle
      have h0 : stepOptionCount N K L 0 = N := by simp [stepOptionCount_def]
      have h1' : stepOptionCount N K L 1 = N * L * (K - 1) := by simp [stepOptionCount_def]
      rw [h0, h1'] at hle
      have h1 : (K - 1) * L < N * L * (K - 1) := by
        have hpos : 0 < L * (K - 1) := Nat.mul_pos hL1 (by omega)
        calc (K - 1) * L = 1 * (L * (K - 1)) := by ring
          _ < N * (L * (K - 1)) := Nat.mul_lt_mul_of_pos_right (by omega : 1 < N) hpos
          _ = N * L * (K - 1) := by ring
      omega
    have hc1_pos : (0 : ℝ) < ((N + (K - 1) * L : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hc2_pos : (0 : ℝ) < ((M - (N + (K - 1) * L) : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hN_pos : (0 : ℝ) < N := by positivity
    have hMN_pos : (0 : ℝ) < ((M - N : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    dsimp [X]
    by_cases hhalf : (L : ℝ) * (D - 1) ≤ 1 / 2
    · have ht1 : 0 < (1 - (L : ℝ) * (D - 1)) / (N : ℝ) := div_pos (by linarith) hN_pos
      have ht2 : 0 ≤ (L : ℝ) * (D - 1) / ((M - N : ℕ) : ℝ) := div_nonneg hLD_nonneg hMN_pos.le
      nlinarith
    · have ht1 : 0 ≤ (1 - (L : ℝ) * (D - 1)) / (N : ℝ) := div_nonneg (by linarith) hN_pos.le
      have ht2 : 0 < (L : ℝ) * (D - 1) / ((M - N : ℕ) : ℝ) := div_pos (by linarith) hMN_pos
      nlinarith
  -- Pigeonhole over n : Fin N
  have hNpos : (0 : ℝ) < N := by positivity
  have hsum_ge : ∑ _n : Fin N, X ≤ ∑ n : Fin N, Real.exp (S.maximalLeakage p n) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left havg hNpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at this
    exact this
  have hexists : ∃ n : Fin N, X ≤ Real.exp (S.maximalLeakage p n) := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
      (fun n _ ↦ hall n)
    linarith
  obtain ⟨n₀, hn₀⟩ := hexists
  have hlog : bound ≤ S.maximalLeakage p n₀ := by
    have h := Real.log_le_log hX_pos hn₀
    rwa [Real.log_exp] at h
  exact ⟨⟨n₀, hlog⟩, le_ciSup_of_le (Finite.bddAbove_range _) n₀ hlog⟩

/-- Database-averaged exponentiated maximal leakage of ANY option distribution `p` achieving
expected download cost `D` on `symmetricTSCProtocol` is bounded below by the two-level value. -/
theorem symmetricTSCProtocol_avg_exp_maximalLeakage_ge {K N : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] {p : PMF (Fin (N ^ K))} {θ₀ : Fin K}
    {D : ℝ} (hD : (symmetricTSCProtocol K N hN (by omega) A).expectedDownloadCost θ₀ p = D) :
    ((N + (K - 1) * (N - 1) : ℕ) : ℝ) * ((1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) +
        ((N ^ K - (N + (K - 1) * (N - 1)) : ℕ) : ℝ) *
          (((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ)) ≤
      (N : ℝ)⁻¹ * ∑ n : Fin N,
        Real.exp ((symmetricTSCProtocol K N hN (by omega) A).maximalLeakage p n) := by
  have hM : N ^ K = N * (N - 1 + 1) ^ (K - 1) := (tscOptionCount_eq (by omega) (by omega)).symm
  rw [symmetricTSCProtocol_def, ProbabilisticPIR.reindexOptions_expectedDownloadCost] at hD
  have havg := subsetSumPIRProtocol_avg_exp_maximalLeakage_ge hN hK (by omega) (le_refl _) A hD
  simp_rw [symmetricTSCProtocol_def, ProbabilisticPIR.reindexOptions_maximalLeakage]
  simpa [← hM] using havg

/-- For ANY option distribution `p` with expected normalized download cost `D` on
`symmetricTSCProtocol`, some database `n` (and hence the worst-case database supremum) incurs
maximal leakage at least the two-level value. -/
theorem symmetricTSCProtocol_maximalLeakage_lower_bound {K N : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] {p : PMF (Fin (N ^ K))} {θ₀ : Fin K}
    {D : ℝ} (hD : (symmetricTSCProtocol K N hN (by omega) A).expectedDownloadCost θ₀ p = D) :
    let bound := Real.log (((N + (K - 1) * (N - 1) : ℕ) : ℝ) *
        ((1 - ((N - 1 : ℕ) : ℝ) * (D - 1)) / (N : ℝ)) +
      ((N ^ K - (N + (K - 1) * (N - 1)) : ℕ) : ℝ) *
        (((N - 1 : ℕ) : ℝ) * (D - 1) / ((N ^ K - N : ℕ) : ℝ)))
    (∃ n : Fin N, bound ≤ (symmetricTSCProtocol K N hN (by omega) A).maximalLeakage p n) ∧
      bound ≤ ⨆ n : Fin N, (symmetricTSCProtocol K N hN (by omega) A).maximalLeakage p n := by
  have hM : N ^ K = N * (N - 1 + 1) ^ (K - 1) := (tscOptionCount_eq (by omega) (by omega)).symm
  rw [symmetricTSCProtocol_def, ProbabilisticPIR.reindexOptions_expectedDownloadCost] at hD
  have hlb := subsetSumPIRProtocol_maximalLeakage_lower_bound hN hK (by omega) (le_refl _) A hD
  dsimp only at hlb ⊢
  simp_rw [symmetricTSCProtocol_def, ProbabilisticPIR.reindexOptions_maximalLeakage]
  simpa [← hM] using hlb

end Papers.arxiv_2105_08114
