module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09989.AppendixA
public import Papers.arxiv_2111_09989.StoppingRules

/-!
# Theorem 3.1: Exponential Consistency Criterion

Formalizes Theorem 3.1 and its Appendix B proof from Aristomenis Tsopelakos and Georgios Fellouris,
*Sequential anomaly detection under sampling constraints* (`arXiv:2111.09989`), under standard
Lean axioms.

## Main declarations

* **Unconditional LLR exponential decay from sampling-frequency decay**:
  `isExpDecaying_localLLR_anom_le_zero_of_freq`, `isExpDecaying_localLLR_null_ge_zero_of_freq`,
  `isExpDecaying_pairLLR_le_zero_of_anom_freq`, `isExpDecaying_pairLLR_le_zero_of_null_freq`.
* **Tail-sum consistency criterion**: `isExpConsistentUnder_of_isExpDecaying_ne`.
* **Appendix B subcases (`l < u`)**: `isExpConsistentUnder_of_lt_card_lt`,
  `isExpConsistentUnder_of_lt_card_eq_u`, `isExpConsistentUnder_of_card_eq_l_lt`.
* **Theorem 3.1**: `theorem_3_1_eq`, `theorem_3_1_lt`, `theorem_3_1`.

## Source correspondence

* `arxiv.tex`:
  - Section 3.3, Theorem 3.1 (`\label{propo_1}`, lines 344–358).
  - Appendix B (`\label{app:consistency_criterion}`, lines 1382–1423).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_09989

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
section ConsistencyHelpers

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

private lemma measureReal_mono' {μ : Measure Ω} [IsFiniteMeasure μ] {s t : Set Ω} (h : s ⊆ t) :
    μ.real s ≤ μ.real t :=
  measureReal_mono h (measure_ne_top μ t)

private lemma measureReal_union_le' {μ : Measure Ω} [IsFiniteMeasure μ] (s t : Set Ω) :
    μ.real (s ∪ t) ≤ μ.real s + μ.real t := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ t)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s, measure_ne_top μ t⟩)
    (measure_union_le s t)

private lemma measureReal_biUnion_finset_le' {ι : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
    (measure_biUnion_finset_le s f)

/-- If the misclassification probabilities `P_A(Δ_m^R ≠ A)` decay exponentially in `m`, then `R`
is exponentially consistent under `P_A`. -/
theorem isExpConsistentUnder_of_isExpDecaying_ne (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets)
    (hdec : IsExpDecaying fun m ↦ (S.meas A).real {ω | paperDecisionRule prob S R m ω ≠ A}) :
    IsExpConsistentUnder prob S R A := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  rw [isExpConsistentUnder_def]
  let E : ℕ → Set Ω := fun m ↦ {ω | paperDecisionRule prob S R m ω ≠ A}
  have hsum_all : Summable fun m ↦ (S.meas A).real (E m) :=
    summable_of_isExpDecaying (fun _ ↦ measureReal_nonneg) hdec
  refine (isExpDecaying_tsum_tail (fun _ ↦ measureReal_nonneg) hdec).mono fun n hn ↦ ?_
  have hsub : {ω | (n : WithTop ℕ) < consistencyTime prob S R A ω} ⊆ ⋃ k : ℕ, E (n + k) := by
    intro ω hω
    obtain ⟨m, hnm, hne⟩ := (consistencyTime_gt_iff prob S R A hn ω).mp hω
    exact Set.mem_iUnion.mpr ⟨m - n, by simpa [E, Nat.add_sub_of_le hnm] using hne⟩
  have hsum_shift : Summable fun k ↦ (S.meas A).real (E (n + k)) := by
    simpa [add_comm] using (summable_nat_add_iff n).mpr hsum_all
  have hle_enn : (S.meas A) {ω | (n : WithTop ℕ) < consistencyTime prob S R A ω} ≤
      ENNReal.ofReal (∑' k : ℕ, (S.meas A).real (E (n + k))) :=
    calc (S.meas A) {ω | (n : WithTop ℕ) < consistencyTime prob S R A ω}
        ≤ (S.meas A) (⋃ k : ℕ, E (n + k)) := measure_mono hsub
      _ ≤ ∑' k : ℕ, (S.meas A) (E (n + k)) := measure_iUnion_le _
      _ = ∑' k : ℕ, ENNReal.ofReal ((S.meas A).real (E (n + k))) := by
          congr 1; funext k
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ = ENNReal.ofReal (∑' k : ℕ, (S.meas A).real (E (n + k))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_shift).symm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [← measureReal_def, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)] at hreal
  exact hreal

/-- If `i ∈ A` has exponentially decaying frequency-deficit probabilities below `ρ > 0`, then
`P_A(Λ_i^R(n) ≤ 0)` is exponentially decaying. -/
theorem isExpDecaying_localLLR_anom_le_zero_of_freq (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {i : Fin prob.M} (hi : i ∈ A)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hfreq : IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) :
    IsExpDecaying fun n ↦ (S.meas A).real {ω | localLLR prob S R i n ω ≤ 0} := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine (hfreq.add (isExpDecaying_localLLR_anom_le_zero prob S hR hA hi hρ)).mono fun n _ ↦ ?_
  have hsub : {ω | localLLR prob S R i n ω ≤ 0} ⊆
      {ω | sampleFreq R i n ω < ρ} ∪
      {ω | localLLR prob S R i n ω ≤ 0 ∧ ρ ≤ sampleFreq R i n ω} := fun ω hω ↦ by
    by_cases hlt : sampleFreq R i n ω < ρ
    · exact Or.inl hlt
    · exact Or.inr ⟨hω, not_lt.mp hlt⟩
  exact (measureReal_mono' hsub).trans (measureReal_union_le' _ _)

/-- If `j ∉ A` has exponentially decaying frequency-deficit probabilities below `ρ > 0`, then
`P_A(Λ_j^R(n) ≥ 0)` is exponentially decaying. -/
theorem isExpDecaying_localLLR_null_ge_zero_of_freq (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {j : Fin prob.M} (hj : j ∉ A)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hfreq : IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρ}) :
    IsExpDecaying fun n ↦ (S.meas A).real {ω | 0 ≤ localLLR prob S R j n ω} := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine (hfreq.add (isExpDecaying_localLLR_null_ge_zero prob S hR hA hj hρ)).mono fun n _ ↦ ?_
  have hsub : {ω | 0 ≤ localLLR prob S R j n ω} ⊆
      {ω | sampleFreq R j n ω < ρ} ∪
      {ω | 0 ≤ localLLR prob S R j n ω ∧ ρ ≤ sampleFreq R j n ω} := fun ω hω ↦ by
    by_cases hlt : sampleFreq R j n ω < ρ
    · exact Or.inl hlt
    · exact Or.inr ⟨hω, not_lt.mp hlt⟩
  exact (measureReal_mono' hsub).trans (measureReal_union_le' _ _)

/-- If `i ∈ A` has exponentially decaying frequency-deficit probabilities below `ρ > 0` and
`j ∉ A`, then `P_A(Λ_{ij}^R(n) ≤ 0)` is exponentially decaying. -/
theorem isExpDecaying_pairLLR_le_zero_of_anom_freq (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {i j : Fin prob.M}
    (hi : i ∈ A) (hj : j ∉ A) {ρ : ℝ} (hρ : 0 < ρ)
    (hfreq : IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) :
    IsExpDecaying fun n ↦ (S.meas A).real {ω | pairLLR prob S R i j n ω ≤ 0} := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine (hfreq.add (isExpDecaying_pairLLR_le_zero_of_freq_anom prob S hR hA hi hj hρ)).mono
    fun n _ ↦ ?_
  have hsub : {ω | pairLLR prob S R i j n ω ≤ 0} ⊆
      {ω | sampleFreq R i n ω < ρ} ∪
      {ω | pairLLR prob S R i j n ω ≤ 0 ∧ ρ ≤ sampleFreq R i n ω} := fun ω hω ↦ by
    by_cases hlt : sampleFreq R i n ω < ρ
    · exact Or.inl hlt
    · exact Or.inr ⟨hω, not_lt.mp hlt⟩
  exact (measureReal_mono' hsub).trans (measureReal_union_le' _ _)

/-- If `j ∉ A` has exponentially decaying frequency-deficit probabilities below `ρ > 0` and
`i ∈ A`, then `P_A(Λ_{ij}^R(n) ≤ 0)` is exponentially decaying. -/
theorem isExpDecaying_pairLLR_le_zero_of_null_freq (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {i j : Fin prob.M}
    (hi : i ∈ A) (hj : j ∉ A) {ρ : ℝ} (hρ : 0 < ρ)
    (hfreq : IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρ}) :
    IsExpDecaying fun n ↦ (S.meas A).real {ω | pairLLR prob S R i j n ω ≤ 0} := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine (hfreq.add (isExpDecaying_pairLLR_le_zero_of_freq_null prob S hR hA hi hj hρ)).mono
    fun n _ ↦ ?_
  have hsub : {ω | pairLLR prob S R i j n ω ≤ 0} ⊆
      {ω | sampleFreq R j n ω < ρ} ∪
      {ω | pairLLR prob S R i j n ω ≤ 0 ∧ ρ ≤ sampleFreq R j n ω} := fun ω hω ↦ by
    by_cases hlt : sampleFreq R j n ω < ρ
    · exact Or.inl hlt
    · exact Or.inr ⟨hω, not_lt.mp hlt⟩
  exact (measureReal_mono' hsub).trans (measureReal_union_le' _ _)

end ConsistencyHelpers

/-! ### Theorem 3.1: Sufficient conditions for exponential consistency -/

section Theorem31

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- Theorem 3.1 (`l = u` case): when `l = u`, a sampling rule `R` is
exponentially consistent under `P_A` if there exists `ρ > 0` such that `P_A(π_i^R(n) < ρ)` is
exponentially decaying either for every `i ∈ A` or for every `j ∉ A`. -/
theorem theorem_3_1_eq (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hlu : prob.l = prob.u)
    (hfreq : ∃ ρ > (0 : ℝ),
      (∀ i ∈ A, IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) ∨
      (∀ j ∉ A, IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρ})) :
    IsExpConsistentUnder prob S R A := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hAcard : A.card = prob.l := le_antisymm (hlu ▸ hA.2) hA.1
  obtain ⟨ρ, hρ, hcase⟩ := hfreq
  have hpair : ∀ i ∈ A, ∀ j ∈ Aᶜ,
      IsExpDecaying fun m ↦ (S.meas A).real {ω | pairLLR prob S R i j m ω ≤ 0} := by
    intro i hi j hj
    have hj' : j ∉ A := Finset.mem_compl.mp hj
    rcases hcase with hAnom | hNull
    · exact isExpDecaying_pairLLR_le_zero_of_anom_freq prob S hR hA hi hj' hρ (hAnom i hi)
    · exact isExpDecaying_pairLLR_le_zero_of_null_freq prob S hR hA hi hj' hρ (hNull j hj')
  have hsum : IsExpDecaying fun m ↦
      ∑ i ∈ A, ∑ j ∈ Aᶜ, (S.meas A).real {ω | pairLLR prob S R i j m ω ≤ 0} :=
    isExpDecaying_finset_sum A fun i hi ↦ isExpDecaying_finset_sum Aᶜ fun j hj ↦ hpair i hi j hj
  refine isExpConsistentUnder_of_isExpDecaying_ne prob S hA (hsum.mono fun m _ ↦ ?_)
  have hsub : {ω | paperDecisionRule prob S R m ω ≠ A} ⊆
      ⋃ i ∈ A, ⋃ j ∈ Aᶜ, {ω | pairLLR prob S R i j m ω ≤ 0} := by
    intro ω hne
    change paperDecisionRule prob S R m ω ≠ A at hne
    rw [paperDecisionRule_eq_topK_of_eq prob S R hlu] at hne
    obtain ⟨i, hi, j, hj, hle⟩ := topK_ne_of_exists_le hAcard hne
    exact Set.mem_biUnion hi (Set.mem_biUnion (Finset.mem_compl.mpr hj)
      (by rw [Set.mem_ofPred_eq, pairLLR_def]; exact sub_nonpos.mpr hle))
  calc (S.meas A).real {ω | paperDecisionRule prob S R m ω ≠ A}
      ≤ (S.meas A).real (⋃ i ∈ A, ⋃ j ∈ Aᶜ, {ω | pairLLR prob S R i j m ω ≤ 0}) :=
        measureReal_mono' hsub
    _ ≤ ∑ i ∈ A, (S.meas A).real (⋃ j ∈ Aᶜ, {ω | pairLLR prob S R i j m ω ≤ 0}) :=
        measureReal_biUnion_finset_le' A _
    _ ≤ ∑ i ∈ A, ∑ j ∈ Aᶜ, (S.meas A).real {ω | pairLLR prob S R i j m ω ≤ 0} :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le' Aᶜ _

/-- Appendix B interior subcase (`l < |A| < u`): if both anomalous and null sampling-frequency
deficits below `ρ > 0` decay exponentially, then `R` is exponentially consistent under `P_A`. -/
theorem isExpConsistentUnder_of_lt_card_lt (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hAl : prob.l < A.card) (hAu : A.card < prob.u)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hAnom : ∀ i ∈ A, IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})
    (hNull : ∀ j ∉ A, IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρ}) :
    IsExpConsistentUnder prob S R A := by
  have hA : A ∈ prob.admissibleSets := ⟨hAl.le, hAu.le⟩
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hsumA : IsExpDecaying fun m ↦
      ∑ i ∈ A, (S.meas A).real {ω | localLLR prob S R i m ω ≤ 0} :=
    isExpDecaying_finset_sum A fun i hi ↦
      isExpDecaying_localLLR_anom_le_zero_of_freq prob S hR hA hi hρ (hAnom i hi)
  have hsumAc : IsExpDecaying fun m ↦
      ∑ j ∈ Aᶜ, (S.meas A).real {ω | 0 ≤ localLLR prob S R j m ω} :=
    isExpDecaying_finset_sum Aᶜ fun j hj ↦
      isExpDecaying_localLLR_null_ge_zero_of_freq prob S hR hA (Finset.mem_compl.mp hj) hρ
        (hNull j (Finset.mem_compl.mp hj))
  refine isExpConsistentUnder_of_isExpDecaying_ne prob S hA ((hsumA.add hsumAc).mono fun m _ ↦ ?_)
  have hsub : {ω | paperDecisionRule prob S R m ω ≠ A} ⊆
      (⋃ i ∈ A, {ω | localLLR prob S R i m ω ≤ 0}) ∪
      (⋃ j ∈ Aᶜ, {ω | 0 ≤ localLLR prob S R j m ω}) := by
    intro ω hne
    change paperDecisionRule prob S R m ω ≠ A at hne
    rw [paperDecisionRule_def] at hne
    rcases exists_nonpos_or_exists_pos_of_clampedTopK_ne hAl.le hAu.le hne with
      ⟨i, hi, hle⟩ | ⟨j, hj, hpos⟩
    · exact Or.inl (Set.mem_biUnion hi hle)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_compl.mpr hj) (le_of_lt hpos))
  calc (S.meas A).real {ω | paperDecisionRule prob S R m ω ≠ A}
      ≤ (S.meas A).real ((⋃ i ∈ A, {ω | localLLR prob S R i m ω ≤ 0}) ∪
          (⋃ j ∈ Aᶜ, {ω | 0 ≤ localLLR prob S R j m ω})) :=
        measureReal_mono' hsub
    _ ≤ (S.meas A).real (⋃ i ∈ A, {ω | localLLR prob S R i m ω ≤ 0}) +
          (S.meas A).real (⋃ j ∈ Aᶜ, {ω | 0 ≤ localLLR prob S R j m ω}) :=
        measureReal_union_le' _ _
    _ ≤ (∑ i ∈ A, (S.meas A).real {ω | localLLR prob S R i m ω ≤ 0}) +
          (∑ j ∈ Aᶜ, (S.meas A).real {ω | 0 ≤ localLLR prob S R j m ω}) :=
        add_le_add (measureReal_biUnion_finset_le' A _) (measureReal_biUnion_finset_le' Aᶜ _)

/-- Appendix B upper-boundary subcase (`l < |A| = u`): if anomalous sampling-frequency deficits
below `ρ > 0` decay exponentially, then `R` is exponentially consistent under `P_A`. -/
theorem isExpConsistentUnder_of_lt_card_eq_u (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hAl : prob.l < A.card) (hAu : A.card = prob.u)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hAnom : ∀ i ∈ A, IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) :
    IsExpConsistentUnder prob S R A := by
  have hA : A ∈ prob.admissibleSets := ⟨hAl.le, hAu.le⟩
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hsum1 : IsExpDecaying fun m ↦
      ∑ i ∈ A, (S.meas A).real {ω | localLLR prob S R i m ω ≤ 0} :=
    isExpDecaying_finset_sum A fun i hi ↦
      isExpDecaying_localLLR_anom_le_zero_of_freq prob S hR hA hi hρ (hAnom i hi)
  have hsum2 : IsExpDecaying fun m ↦
      ∑ i ∈ A, ∑ j ∈ Aᶜ, (S.meas A).real {ω | pairLLR prob S R i j m ω ≤ 0} :=
    isExpDecaying_finset_sum A fun i hi ↦ isExpDecaying_finset_sum Aᶜ fun j hj ↦
      isExpDecaying_pairLLR_le_zero_of_anom_freq prob S hR hA hi (Finset.mem_compl.mp hj) hρ
        (hAnom i hi)
  refine isExpConsistentUnder_of_isExpDecaying_ne prob S hA ((hsum1.add hsum2).mono fun m _ ↦ ?_)
  have hsub : {ω | paperDecisionRule prob S R m ω ≠ A} ⊆
      (⋃ i ∈ A, {ω | localLLR prob S R i m ω ≤ 0}) ∪
      (⋃ i ∈ A, ⋃ j ∈ Aᶜ, {ω | pairLLR prob S R i j m ω ≤ 0}) := by
    intro ω hne
    change paperDecisionRule prob S R m ω ≠ A at hne
    rw [paperDecisionRule_def] at hne
    rcases exists_nonpos_or_exists_diff_nonpos_of_clampedTopK_ne prob.hl_le hAu hne with
      ⟨i, hi, hle⟩ | ⟨i, hi, j, hj, hdiff⟩
    · exact Or.inl (Set.mem_biUnion hi hle)
    · exact Or.inr (Set.mem_biUnion hi (Set.mem_biUnion (Finset.mem_compl.mpr hj)
        (by rw [Set.mem_ofPred_eq, pairLLR_def]; exact hdiff)))
  calc (S.meas A).real {ω | paperDecisionRule prob S R m ω ≠ A}
      ≤ (S.meas A).real ((⋃ i ∈ A, {ω | localLLR prob S R i m ω ≤ 0}) ∪
          (⋃ i ∈ A, ⋃ j ∈ Aᶜ, {ω | pairLLR prob S R i j m ω ≤ 0})) :=
        measureReal_mono' hsub
    _ ≤ (S.meas A).real (⋃ i ∈ A, {ω | localLLR prob S R i m ω ≤ 0}) +
          (S.meas A).real (⋃ i ∈ A, ⋃ j ∈ Aᶜ, {ω | pairLLR prob S R i j m ω ≤ 0}) :=
        measureReal_union_le' _ _
    _ ≤ (∑ i ∈ A, (S.meas A).real {ω | localLLR prob S R i m ω ≤ 0}) +
          (∑ i ∈ A, ∑ j ∈ Aᶜ, (S.meas A).real {ω | pairLLR prob S R i j m ω ≤ 0}) :=
        add_le_add (measureReal_biUnion_finset_le' A _)
          ((measureReal_biUnion_finset_le' A _).trans
            (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le' Aᶜ _))

/-- Appendix B lower-boundary subcase (`l = |A| < u`): if null sampling-frequency deficits below
`ρ > 0` decay exponentially, then `R` is exponentially consistent under `P_A`. -/
theorem isExpConsistentUnder_of_card_eq_l_lt (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hAl : A.card = prob.l) (hAu : A.card < prob.u)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hNull : ∀ j ∉ A, IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρ}) :
    IsExpConsistentUnder prob S R A := by
  have hA : A ∈ prob.admissibleSets := ⟨hAl.ge, hAu.le⟩
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hsum1 : IsExpDecaying fun m ↦
      ∑ j ∈ Aᶜ, (S.meas A).real {ω | 0 ≤ localLLR prob S R j m ω} :=
    isExpDecaying_finset_sum Aᶜ fun j hj ↦
      isExpDecaying_localLLR_null_ge_zero_of_freq prob S hR hA (Finset.mem_compl.mp hj) hρ
        (hNull j (Finset.mem_compl.mp hj))
  have hsum2 : IsExpDecaying fun m ↦
      ∑ i ∈ A, ∑ j ∈ Aᶜ, (S.meas A).real {ω | pairLLR prob S R i j m ω ≤ 0} :=
    isExpDecaying_finset_sum A fun i hi ↦ isExpDecaying_finset_sum Aᶜ fun j hj ↦
      isExpDecaying_pairLLR_le_zero_of_null_freq prob S hR hA hi (Finset.mem_compl.mp hj) hρ
        (hNull j (Finset.mem_compl.mp hj))
  refine isExpConsistentUnder_of_isExpDecaying_ne prob S hA ((hsum1.add hsum2).mono fun m _ ↦ ?_)
  have hsub : {ω | paperDecisionRule prob S R m ω ≠ A} ⊆
      (⋃ j ∈ Aᶜ, {ω | 0 ≤ localLLR prob S R j m ω}) ∪
      (⋃ i ∈ A, ⋃ j ∈ Aᶜ, {ω | pairLLR prob S R i j m ω ≤ 0}) := by
    intro ω hne
    change paperDecisionRule prob S R m ω ≠ A at hne
    rw [paperDecisionRule_def] at hne
    rcases exists_pos_or_exists_diff_nonpos_of_clampedTopK_ne prob.hl_le hAl hne with
      ⟨j, hj, hpos⟩ | ⟨i, hi, j, hj, hdiff⟩
    · exact Or.inl (Set.mem_biUnion (Finset.mem_compl.mpr hj) (le_of_lt hpos))
    · exact Or.inr (Set.mem_biUnion hi (Set.mem_biUnion (Finset.mem_compl.mpr hj)
        (by rw [Set.mem_ofPred_eq, pairLLR_def]; exact hdiff)))
  calc (S.meas A).real {ω | paperDecisionRule prob S R m ω ≠ A}
      ≤ (S.meas A).real ((⋃ j ∈ Aᶜ, {ω | 0 ≤ localLLR prob S R j m ω}) ∪
          (⋃ i ∈ A, ⋃ j ∈ Aᶜ, {ω | pairLLR prob S R i j m ω ≤ 0})) :=
        measureReal_mono' hsub
    _ ≤ (S.meas A).real (⋃ j ∈ Aᶜ, {ω | 0 ≤ localLLR prob S R j m ω}) +
          (S.meas A).real (⋃ i ∈ A, ⋃ j ∈ Aᶜ, {ω | pairLLR prob S R i j m ω ≤ 0}) :=
        measureReal_union_le' _ _
    _ ≤ (∑ j ∈ Aᶜ, (S.meas A).real {ω | 0 ≤ localLLR prob S R j m ω}) +
          (∑ i ∈ A, ∑ j ∈ Aᶜ, (S.meas A).real {ω | pairLLR prob S R i j m ω ≤ 0}) :=
        add_le_add (measureReal_biUnion_finset_le' Aᶜ _)
          ((measureReal_biUnion_finset_le' A _).trans
            (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le' Aᶜ _))

/-- Theorem 3.1 (`l < u` case): when `l < u`, a sampling rule `R` is
exponentially consistent under `P_A` if there exists `ρ > 0` such that `P_A(π_i^R(n) < ρ)` is
exponentially decaying for every `i ∈ A` when `l < |A|` and for every `j ∉ A` when `|A| < u`. -/
theorem theorem_3_1_lt (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hlu : prob.l < prob.u)
    (hfreq : ∃ ρ > (0 : ℝ),
      (prob.l < A.card →
        ∀ i ∈ A, IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) ∧
      (A.card < prob.u →
        ∀ j ∉ A, IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρ})) :
    IsExpConsistentUnder prob S R A := by
  obtain ⟨ρ, hρ, hAnom, hNull⟩ := hfreq
  rcases lt_or_eq_of_le hA.1 with hAl | hAl
  · rcases lt_or_eq_of_le hA.2 with hAu | hAu
    · exact isExpConsistentUnder_of_lt_card_lt prob S hR hAl hAu hρ (hAnom hAl) (hNull hAu)
    · exact isExpConsistentUnder_of_lt_card_eq_u prob S hR hAl hAu hρ (hAnom hAl)
  · exact isExpConsistentUnder_of_card_eq_l_lt prob S hR hAl.symm (hAl ▸ hlu) hρ
      (hNull (hAl ▸ hlu))

/-- Theorem 3.1: combined sufficient condition for exponential consistency
under `P_A`, dispatching between the `l = u` and `l < u` cases. -/
theorem theorem_3_1 (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (hfreq : if prob.l = prob.u then
        ∃ ρ > (0 : ℝ),
          (∀ i ∈ A, IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) ∨
          (∀ j ∉ A, IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρ})
      else
        ∃ ρ > (0 : ℝ),
          (prob.l < A.card →
            ∀ i ∈ A, IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) ∧
          (A.card < prob.u →
            ∀ j ∉ A, IsExpDecaying fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρ})) :
    IsExpConsistentUnder prob S R A := by
  by_cases hlu : prob.l = prob.u
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlu h] at hfreq
    exact theorem_3_1_eq prob S hR hA hlu hfreq
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlu] at hfreq
    exact theorem_3_1_lt prob S hR hA (lt_of_le_of_ne prob.hl_le hlu) hfreq

end Theorem31

end Papers.arxiv_2111_09989
