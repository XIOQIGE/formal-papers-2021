module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Abadi, Vitor G. de Amorim, Sandro
   Gallo, "Potential well in Poincar\'e recurrence", arXiv:2101.12381 (v1),
   https://arxiv.org/abs/2101.12381, DOI: https://doi.org/10.3390/e23030379. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12381.RecurrenceBounds

/-!
# Conditional vs. Unconditional Survival Approximation

Formalization in Lean with standard axioms of the Section 4.1 conditional-vs.-unconditional
survival distribution approximations (`Proposition \ref{PR}`) from Abadi–de Amorim–Gallo
(`arXiv:2101.12381v1`).

## Main declarations

- **Auxiliary survival and suffix lemmas**: `floor_sub_natCast`, `hittingTimeGtReal_zero`,
  `measureReal_inter_eq_mul_cond`, `abs_one_sub_measureReal_hittingTimeGtReal_le`,
  `measureReal_wordSuffix_anti`, `measurableSet_processPastSigma_inter_hittingTimeGtReal`.
- **Survival approximation under $\psi$-mixing and $\phi$-mixing**:
  `abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_psi`,
  `abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_repaired`,
  `abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_of_secondOrderReturnTime_le`,
  `secondOrderReturnTime_le_succ_of_completeGrammar`,
  `abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_of_completeGrammar`.

## Source correspondence

- Proposition `\ref{PR}`: `abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_psi`,
  `abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_repaired`,
  `abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_of_secondOrderReturnTime_le`,
  `abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_of_completeGrammar`.

## Formalization notes

In Section 4.1 (`Proposition \ref{PR}`, eq. (16)) of `arXiv:2101.12381v1`, the $\phi$-mixing bound
$|\mu_A(T_A > t) - \rho(A)\mu(T_A > t)| \le 4\epsilon_\phi(A)$ omits the contribution of
$(n_A - k)\mu(A)$ when shifting past the second-order return time $n_A$: under incomplete grammar,
$n_A$ can exceed $n + \tau(A)$ arbitrarily, whereas $\epsilon_\phi(A)$ weights $\mu(A^{(k)})$ only
by $n + \tau(A)$ (inherited from complete grammar where $n_A \le n + 1$). The formalization proves
the repaired general bound with the additional term $n_A \mu(A)$ and proves the exact
$4\epsilon_\phi(A)$ bound whenever $n_A \le n + 1$ (and under complete grammar).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace Papers.arxiv_2101_12381

/-! ### Conditional vs. unconditional survival approximation (`Proposition \ref{PR}`) -/

section SurvivalApproximation

/-- Floor shift identity `Nat.floor (t - s) = Nat.floor t - s` for `s ≤ t`. -/
lemma floor_sub_natCast {t : ℝ} {s : ℕ} (hst : (s : ℝ) ≤ t) :
    Nat.floor (t - (s : ℝ)) = Nat.floor t - s := by
  have hsN : s ≤ Nat.floor t := Nat.le_floor hst
  rw [Nat.floor_eq_iff (sub_nonneg.mpr hst), Nat.cast_sub hsN]
  exact ⟨sub_le_sub_right (Nat.floor_le (le_trans (Nat.cast_nonneg s) hst)) _,
    by linarith [Nat.lt_floor_add_one t]⟩

/-- At `t = 0`, `hittingTimeGtReal A 0 = Set.univ`. -/
lemma hittingTimeGtReal_zero {α : Type*} (A : Set (ℕ → α)) :
    hittingTimeGtReal A 0 = Set.univ := by
  ext y; rw [hittingTimeGtReal_eq, Nat.floor_zero, CharP.cast_eq_zero]
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  change ((0 : ℕ) : ℕ∞) < ProbabilityTheory.hittingTime A y
  rw [ProbabilityTheory.hittingTime_gt_iff]; intro j hj1 hj0; omega

/-- Product rule `μ.real (A ∩ B) = μ.real A * (μ[|A]).real B` for measurable `A` with `μ A ≠ 0`.
-/
lemma measureReal_inter_eq_mul_cond {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) [IsFiniteMeasure μ] {A B : Set (ℕ → α)}
    (hAm : MeasurableSet A) (hA0 : μ A ≠ 0) :
    μ.real (A ∩ B) = μ.real A * (μ[|A]).real B := by
  simp only [measureReal_def, ProbabilityTheory.cond_apply hAm μ, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  have hApos : 0 < (μ A).toReal := ENNReal.toReal_pos hA0 (measure_ne_top μ A); field_simp

/-- Linear survival complement bound:
`|1 - μ.real (hittingTimeGtReal A t)| ≤ Nat.floor t * μ.real A`. -/
lemma abs_one_sub_measureReal_hittingTimeGtReal_le {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) :
    |1 - μ.real (hittingTimeGtReal A t)| ≤ (Nat.floor t : ℝ) * μ.real A := by
  have h0 : μ.real (hittingTimeGtReal A 0) = 1 := by rw [hittingTimeGtReal_zero, probReal_univ]
  have hanti : μ.real (hittingTimeGtReal A t) ≤ 1 :=
    h0 ▸ measureReal_hittingTimeGtReal_antitone μ A ht
  have hsub := measureReal_hittingTimeGtReal_sub_le hstat hAm 0 t
  rw [h0, Nat.floor_zero, Nat.sub_zero] at hsub
  rwa [abs_of_nonneg (sub_nonneg.mpr hanti)]

/-- Antitonicity of suffix cylinder measures `k₁ ≤ k₂ → μ.real (wordSuffix w k₂) ≤
μ.real (wordSuffix w k₁)`. -/
lemma measureReal_wordSuffix_anti {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    μ.real (wordSuffix w k₂) ≤ μ.real (wordSuffix w k₁) := by
  rcases le_or_gt k₂ n with hk2n | hnk2
  · rw [wordSuffix_of_le w hk2n, wordSuffix_of_le w (hk.trans hk2n)]
    have hsub : SymbolicDynamics.wordCylinder (fun i : Fin k₂ ↦ w ⟨n - k₂ + i.val, by omega⟩) ⊆
        (TauCeti.Probability.shift α)^[k₂ - k₁] ⁻¹'
          SymbolicDynamics.wordCylinder (fun i : Fin k₁ ↦ w ⟨n - k₁ + i.val, by omega⟩) := by
      intro y hy
      simp only [Set.mem_preimage, SymbolicDynamics.mem_wordCylinder_iff,
        TauCeti.Probability.shift_iterate_apply]
      intro i
      have hi := SymbolicDynamics.mem_wordCylinder_iff.mp hy ⟨k₂ - k₁ + i.val, by omega⟩
      have hidx : (⟨n - k₂ + (k₂ - k₁ + i.val), by omega⟩ : Fin n) =
          ⟨n - k₁ + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      dsimp at hi; rw [hidx, Nat.add_comm (k₂ - k₁) i.val] at hi; exact hi
    exact (measureReal_mono hsub).trans_eq
      ((measurePreserving_shift_iterate_of_isStationaryProcess hstat
        (k₂ - k₁)).measureReal_preimage
        (SymbolicDynamics.measurableSet_wordCylinder _).nullMeasurableSet)
  · rw [wordSuffix_of_lt w hnk2]; exact measureReal_wordCylinder_le_wordSuffix hstat w k₁

/-- Past measurability of `wordCylinder w ∩ hittingTimeGtReal (wordCylinder w) t` in
`processPastSigma (n - 1 + Nat.floor t)`. -/
lemma measurableSet_processPastSigma_inter_hittingTimeGtReal {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (w : Fin n → α) (t : ℝ) :
    MeasurableSet[ProbabilityTheory.processPastSigma (coordProcess α) (n - 1 + Nat.floor t)]
      (SymbolicDynamics.wordCylinder w ∩ hittingTimeGtReal (SymbolicDynamics.wordCylinder w) t) :=
  (ProbabilityTheory.processPastSigma_mono (coordProcess α) (Nat.le_add_right _ _) _
    (ProbabilityTheory.measurableSet_processPastSigma_wordCylinder w)).inter
    (measurableSet_processPastSigma_hittingTimeGtReal_wordCylinder w t)

private lemma cond_measureReal_nonEscaping_filter_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) [IsFiniteMeasure μ] {A : Set (ℕ → α)} (hA0 : μ A ≠ 0)
    (hτ1 : 1 ≤ ProbabilityTheory.shortestReturn μ A) (S : Finset ℕ)
    (hgt : ∀ j ∈ S, ProbabilityTheory.shortestReturn μ A < j)
    (hnot : ∀ j ∈ S, j ∉ escapingReturnSet μ A) :
    (μ[|A]).real {y | ∃ j ∈ S, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} = 0 := by
  have hcond_prob := ProbabilityTheory.cond_isProbabilityMeasure hA0
  set τ := ProbabilityTheory.shortestReturn μ A
  have hsub : {y | ∃ j ∈ S, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} ⊆
      ⋃ j ∈ S, (((TauCeti.Probability.shift α)^[τ] ⁻¹' A)ᶜ ∩
        (TauCeti.Probability.shift α)^[j] ⁻¹' A) := by
    intro y ⟨j, hj, hy⟩
    have hy_mem := (ProbabilityTheory.hittingTime_eq_iff).mp hy
    exact Set.mem_iUnion₂.mpr ⟨j, hj, ⟨by
      rw [Set.mem_compl_iff, Set.mem_preimage]; exact hy_mem.2.2 τ hτ1 (hgt j hj), hy_mem.2.1⟩⟩
  refine le_antisymm ((measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_nonpos fun j hj ↦ ?_)))
    measureReal_nonneg
  have hnj := hnot j hj
  rw [mem_escapingReturnSet_iff, not_and, not_lt] at hnj
  exact hnj (hτ1.trans (hgt j hj).le)

private lemma abs_measureReal_hittingTimeGtReal_sub_inter_shift_le {α : Type*} [MeasurableSpace α]
    (ν : Measure (ℕ → α)) [IsFiniteMeasure ν] {A : Set (ℕ → α)} (hAm : MeasurableSet A)
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) {t : ℝ} (ht : (s₂ : ℝ) ≤ t) :
    |ν.real (hittingTimeGtReal A t) -
      ν.real ({y | (s₁ : ℕ∞) < ProbabilityTheory.hittingTime A y} ∩
        (TauCeti.Probability.shift α)^[s₂] ⁻¹' hittingTimeGtReal A (t - (s₂ : ℝ)))| ≤
      ν.real {y | (s₁ : ℕ∞) < ProbabilityTheory.hittingTime A y ∧
        ProbabilityTheory.hittingTime A y ≤ (s₂ : ℕ∞)} := by
  set E := {y | (s₁ : ℕ∞) < ProbabilityTheory.hittingTime A y} ∩
    (TauCeti.Probability.shift α)^[s₂] ⁻¹' hittingTimeGtReal A (t - (s₂ : ℝ))
  have hfl : Nat.floor (t - (s₂ : ℝ)) = Nat.floor t - s₂ := floor_sub_natCast ht
  have hsN : s₂ ≤ Nat.floor t := Nat.le_floor ht
  have hsub : hittingTimeGtReal A t ⊆ E := by
    intro y hy; rw [hittingTimeGtReal_eq, Set.mem_ofPred_eq] at hy
    refine ⟨lt_of_le_of_lt (Nat.cast_le.mpr (hs.trans hsN)) hy, ?_⟩
    rw [Set.mem_preimage, hittingTimeGtReal_eq, Set.mem_ofPred_eq,
      ProbabilityTheory.hittingTime_gt_iff, hfl]
    rw [ProbabilityTheory.hittingTime_gt_iff] at hy
    intro i hi1 his; rw [← Function.iterate_add_apply, Nat.add_comm i s₂]
    exact hy (s₂ + i) (by omega) (by omega)
  have hdiff_sub : E \ hittingTimeGtReal A t ⊆
      {y | (s₁ : ℕ∞) < ProbabilityTheory.hittingTime A y ∧
        ProbabilityTheory.hittingTime A y ≤ (s₂ : ℕ∞)} := by
    intro y ⟨⟨hy1, hy2⟩, hnot⟩; refine ⟨hy1, ?_⟩
    rw [hittingTimeGtReal_eq, Set.mem_ofPred_eq, not_lt] at hnot
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top (Nat.floor t)) hnot)
    have hjN : j ≤ Nat.floor t := Nat.cast_le.mp (hj ▸ hnot)
    have hjs₂ : j ≤ s₂ := by
      by_contra hlt; rw [not_le] at hlt
      rw [Set.mem_preimage, hittingTimeGtReal_eq, Set.mem_ofPred_eq,
        ProbabilityTheory.hittingTime_gt_iff, hfl] at hy2
      have hmem : (TauCeti.Probability.shift α)^[j - s₂] ((TauCeti.Probability.shift α)^[s₂] y) ∈
          A := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
        exact (ProbabilityTheory.hittingTime_eq_iff.mp hj.symm).2.1
      exact hy2 (j - s₂) (by omega) (by omega) hmem
    exact hj ▸ Nat.cast_le.mpr hjs₂
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hsub (measure_ne_top ν E))),
    ← measureReal_sdiff hsub (measurableSet_hittingTimeGtReal hAm t) (measure_ne_top ν E)]
  exact measureReal_mono hdiff_sub (measure_ne_top ν _)

private lemma cond_measureReal_hittingTime_gt_tau_le_of_nA {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A) (hA0 : μ A ≠ 0) (s₂ : ℕ) :
    (μ[|A]).real {y | (ProbabilityTheory.shortestReturn μ A : ℕ∞) <
        ProbabilityTheory.hittingTime A y ∧ ProbabilityTheory.hittingTime A y ≤ (s₂ : ℕ∞)} ≤
      (μ[|A]).real {y | ∃ j ∈ Finset.Icc (secondOrderReturnTime μ A) s₂,
        ProbabilityTheory.hittingTime A y = (j : ℕ∞)} := by
  set τ := ProbabilityTheory.shortestReturn μ A
  set nA := secondOrderReturnTime μ A
  have hτ1 : 1 ≤ τ :=
    ProbabilityTheory.shortestReturn_pos (measurePreserving_shift_of_isStationaryProcess hstat)
      hAm hA0
  set E_lt := {y | ∃ j ∈ Finset.Ico (τ + 1) (min nA (s₂ + 1)),
    ProbabilityTheory.hittingTime A y = (j : ℕ∞)}
  set E_ge := {y | ∃ j ∈ Finset.Icc nA s₂, ProbabilityTheory.hittingTime A y = (j : ℕ∞)}
  have hsub : {y | (τ : ℕ∞) < ProbabilityTheory.hittingTime A y ∧
      ProbabilityTheory.hittingTime A y ≤ (s₂ : ℕ∞)} ⊆ E_lt ∪ E_ge := by
    intro y ⟨hyτ, hys⟩
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top s₂) hys)
    have hjτ : τ < j := Nat.cast_lt.mp (hj ▸ hyτ)
    have hjs : j ≤ s₂ := Nat.cast_le.mp (hj ▸ hys)
    rcases lt_or_ge j nA with hjnA | hnAj
    · exact Or.inl ⟨j, Finset.mem_Ico.mpr ⟨by omega, lt_min hjnA (by omega)⟩, hj.symm⟩
    · exact Or.inr ⟨j, Finset.mem_Icc.mpr ⟨hnAj, hjs⟩, hj.symm⟩
  have hnull : (μ[|A]).real E_lt = 0 :=
    cond_measureReal_nonEscaping_filter_eq_zero μ hA0 hτ1 _
      (fun j hj ↦ by have := (Finset.mem_Ico.mp hj).1; omega)
      (fun j hj hmem ↦ not_le_of_gt
        (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (min_le_left _ _))
        (secondOrderReturnTime_le hmem))
  calc (μ[|A]).real {y | (τ : ℕ∞) < ProbabilityTheory.hittingTime A y ∧
        ProbabilityTheory.hittingTime A y ≤ (s₂ : ℕ∞)}
      ≤ (μ[|A]).real (E_lt ∪ E_ge) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (μ[|A]).real E_lt + (μ[|A]).real E_ge := measureReal_union_le E_lt E_ge
    _ = (μ[|A]).real E_ge := by rw [hnull, zero_add]

private lemma cond_measureReal_hittingTime_gt_tau_le_psi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (hAlt : μ.real (SymbolicDynamics.wordCylinder w) < 1) :
    let A := SymbolicDynamics.wordCylinder w
    let τ := ProbabilityTheory.shortestReturn μ A
    let g₀ := ProbabilityTheory.psiMixingDelay (coordProcess α) μ
    let nA := secondOrderReturnTime μ A
    (μ[|A]).real {y | (τ : ℕ∞) < ProbabilityTheory.hittingTime A y ∧
        ProbabilityTheory.hittingTime A y ≤ ((τ + 2 * n : ℕ) : ℕ∞)} ≤
      4 * psiMixingConst μ * (n : ℝ) * μ.real (wordSuffix w (nA - g₀)) := by
  intro A τ g₀ nA
  classical
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hτ1 : 1 ≤ τ :=
    ProbabilityTheory.shortestReturn_pos (measurePreserving_shift_of_isStationaryProcess hstat)
      hAm hA0
  have hne :=
    nonempty_escapingReturnSet_of_isProcessPhiMixing hstat hψ.isProcessPhiMixing w hApos hAlt
  have hτ_lt : τ < nA := shortestReturn_lt_secondOrderReturnTime hne
  have h2g : 2 * g₀ < psiThreshold μ := two_mul_psiMixingDelay_lt_psiThreshold hψ
  have h2gn : 2 * g₀ < n := lt_of_lt_of_le h2g hn
  have h2nA : n + 1 ≤ 2 * nA := succ_le_two_mul_secondOrderReturnTime hstat w hA0 hne
  have hτ2n : τ ≤ 2 * n := shortestReturn_le_two_mul_of_psiThreshold_le hstat hψ hn w hA0
  have hM_nn := (psiMixingConst_pos μ).le
  have hsuf_nn : 0 ≤ μ.real (wordSuffix w (nA - g₀)) := measureReal_nonneg
  refine (cond_measureReal_hittingTime_gt_tau_le_of_nA μ hstat hAm hA0 (τ + 2 * n)).trans ?_
  rcases le_or_gt nA n with hnA_le | hn_lt_nA
  · have hsuf_le := measureReal_wordSuffix_anti hstat w (show nA - g₀ ≤ n - g₀ by omega)
    set R := escapingShortReturnsFinset μ A n
    set R₀ := (Finset.Ico nA n).filter (fun j ↦ j ∉ escapingReturnSet μ A)
    set S₂ := Finset.Icc n (τ + 2 * n)
    have hsub : {y | ∃ j ∈ Finset.Icc nA (τ + 2 * n),
        ProbabilityTheory.hittingTime A y = (j : ℕ∞)} ⊆
        {y | ∃ j ∈ R, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} ∪
        ({y | ∃ j ∈ R₀, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} ∪
          {y | ∃ j ∈ S₂, ProbabilityTheory.hittingTime A y = (j : ℕ∞)}) := by
      intro y ⟨j, hj, hy⟩
      obtain ⟨hnAj, hj_le⟩ := Finset.mem_Icc.mp hj
      rcases lt_or_ge j n with hjn | hnj
      · by_cases hmem : j ∈ escapingReturnSet μ A
        · exact Or.inl ⟨j,
            mem_escapingShortReturnsFinset_iff.mpr (mem_escapingShortReturns_iff.mpr ⟨hmem, hjn⟩),
            hy⟩
        · exact Or.inr (Or.inl ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨hnAj, hjn⟩, hmem⟩, hy⟩)
      · exact Or.inr (Or.inr ⟨j, Finset.mem_Icc.mpr ⟨hnj, hj_le⟩, hy⟩)
    have hR₀_null : (μ[|A]).real {y | ∃ j ∈ R₀, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} =
        0 :=
      cond_measureReal_nonEscaping_filter_eq_zero μ hA0 hτ1 R₀
        (fun j hj ↦ lt_of_lt_of_le hτ_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1)
        (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    have hb1 : (μ[|A]).real {y | ∃ j ∈ R, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} ≤
        psiMixingConst μ * (R.card : ℝ) * μ.real (wordSuffix w (nA - g₀)) := by
      have h1 := cond_measureReal_hittingTime_mem_escapingShortReturns_le hstat hψ hn w hA0
      dsimp only at h1
      rwa [show {y | ∃ j ∈ R, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} =
          {y | ∃ j ∈ escapingShortReturns μ A n, ProbabilityTheory.hittingTime A y = (j : ℕ∞)}
        from by ext y; simp [R]]
    have hb2 : (μ[|A]).real {y | ∃ j ∈ S₂, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} ≤
        psiMixingConst μ * ((τ + n + 1 : ℕ) : ℝ) * μ.real (wordSuffix w (n - g₀)) := by
      have hcard : ((S₂.card : ℕ) : ℝ) = ((τ + n + 1 : ℕ) : ℝ) := by
        dsimp [S₂]; rw [Nat.card_Icc]; congr 1; omega
      rw [← hcard]
      exact cond_measureReal_hittingTime_finset_le_psi hstat hψ w S₂ (n - g₀)
        (Nat.sub_le n g₀) fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega
    have hcard_R : (R.card : ℝ) ≤ (n : ℝ) := by
      dsimp only [R]
      rw [escapingShortReturnsFinset_def]
      exact_mod_cast
        (Finset.card_filter_le _ _).trans_eq (Nat.card_Ico 1 n) |>.trans (Nat.sub_le n 1)
    have hcard_Icc : ((τ + n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
      exact_mod_cast (show τ + n + 1 ≤ 3 * n by omega)
    have hu1 := measureReal_mono hsub (measure_ne_top (μ[|A]) _)
    have hu2 := measureReal_union_le
      {y | ∃ j ∈ R, ProbabilityTheory.hittingTime A y = (j : ℕ∞)}
      ({y | ∃ j ∈ R₀, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} ∪
        {y | ∃ j ∈ S₂, ProbabilityTheory.hittingTime A y = (j : ℕ∞)}) (μ := μ[|A])
    have hu3 := measureReal_union_le
      {y | ∃ j ∈ R₀, ProbabilityTheory.hittingTime A y = (j : ℕ∞)}
      {y | ∃ j ∈ S₂, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} (μ := μ[|A])
    have ht1 : psiMixingConst μ * (R.card : ℝ) * μ.real (wordSuffix w (nA - g₀)) ≤
        psiMixingConst μ * (n : ℝ) * μ.real (wordSuffix w (nA - g₀)) := by gcongr
    have ht2 : psiMixingConst μ * ((τ + n + 1 : ℕ) : ℝ) * μ.real (wordSuffix w (n - g₀)) ≤
        psiMixingConst μ * (3 * (n : ℝ)) * μ.real (wordSuffix w (nA - g₀)) := by gcongr
    linarith
  · set m := min n (nA - g₀)
    have hfin := cond_measureReal_hittingTime_finset_le_psi hstat hψ w
      (Finset.Icc nA (τ + 2 * n)) m (min_le_left _ _) fun j hj ↦ by
        have := (Finset.mem_Icc.mp hj).1; have := min_le_right n (nA - g₀); omega
    have hsuf_eq : μ.real (wordSuffix w m) = μ.real (wordSuffix w (nA - g₀)) := by
      rcases le_or_gt (nA - g₀) n with hle | hlt
      · rw [show m = nA - g₀ from min_eq_right hle]
      · rw [show m = n from min_eq_left hlt.le, wordSuffix_self w, wordSuffix_of_lt w hlt]
    have hcard_le : ((Finset.Icc nA (τ + 2 * n)).card : ℝ) ≤ 4 * (n : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show τ + 2 * n + 1 - nA ≤ 4 * n by omega)
    rw [hsuf_eq] at hfin
    calc (μ[|A]).real {y | ∃ j ∈ Finset.Icc nA (τ + 2 * n),
          ProbabilityTheory.hittingTime A y = (j : ℕ∞)}
        ≤ psiMixingConst μ * ((Finset.Icc nA (τ + 2 * n)).card : ℝ) *
            μ.real (wordSuffix w (nA - g₀)) := hfin
      _ ≤ psiMixingConst μ * (4 * (n : ℝ)) * μ.real (wordSuffix w (nA - g₀)) := by gcongr
      _ = 4 * psiMixingConst μ * (n : ℝ) * μ.real (wordSuffix w (nA - g₀)) := by ring

private lemma abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_of_bound {α : Type*}
    [MeasurableSpace α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A)
    {s₂ : ℕ} (hs₂ : ProbabilityTheory.shortestReturn μ A ≤ s₂)
    {t : ℝ} (ht : (ProbabilityTheory.shortestReturn μ A : ℝ) ≤ t)
    {C_tail C_mix : ℝ} (hC_mix : 0 ≤ C_mix)
    (htail : (μ[|A]).real {y | (ProbabilityTheory.shortestReturn μ A : ℕ∞) <
      ProbabilityTheory.hittingTime A y ∧ ProbabilityTheory.hittingTime A y ≤ (s₂ : ℕ∞)} ≤ C_tail)
    (hmix : (s₂ : ℝ) ≤ t → |(μ[|A]).real
      ({y | (ProbabilityTheory.shortestReturn μ A : ℕ∞) < ProbabilityTheory.hittingTime A y} ∩
        (TauCeti.Probability.shift α)^[s₂] ⁻¹' hittingTimeGtReal A (t - (s₂ : ℝ))) -
      ProbabilityTheory.potentialWell μ A *
        μ.real ((TauCeti.Probability.shift α)^[s₂] ⁻¹' hittingTimeGtReal A (t - (s₂ : ℝ)))| ≤
      C_mix) :
    |(μ[|A]).real (hittingTimeGtReal A t) -
      ProbabilityTheory.potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤
      C_tail + C_mix + ProbabilityTheory.potentialWell μ A * (s₂ : ℝ) * μ.real A := by
  set τ := ProbabilityTheory.shortestReturn μ A
  have hρ_nn := ProbabilityTheory.potentialWell_nonneg μ A
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg τ) ht
  rcases lt_or_ge t (s₂ : ℝ) with ht_lt | ht_ge
  · have hfl_lt : Nat.floor t < s₂ := (Nat.floor_lt ht0).mpr ht_lt
    have hsub_tau : hittingTimeGtReal A t ⊆ {y | (τ : ℕ∞) < ProbabilityTheory.hittingTime A y} := by
      intro y hy; rw [hittingTimeGtReal_eq, Set.mem_ofPred_eq] at hy
      exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_floor ht)) hy
    have hdiff_tau : {y | (τ : ℕ∞) < ProbabilityTheory.hittingTime A y} \ hittingTimeGtReal A t ⊆
        {y | (τ : ℕ∞) < ProbabilityTheory.hittingTime A y ∧
          ProbabilityTheory.hittingTime A y ≤ (s₂ : ℕ∞)} := by
      intro y ⟨hyτ, hnot⟩; rw [hittingTimeGtReal_eq, Set.mem_ofPred_eq, not_lt] at hnot
      exact ⟨hyτ, hnot.trans (Nat.cast_le.mpr hfl_lt.le)⟩
    have hle_tau : (μ[|A]).real (hittingTimeGtReal A t) ≤ ProbabilityTheory.potentialWell μ A := by
      rw [ProbabilityTheory.potentialWell_def]
      exact measureReal_mono hsub_tau (measure_ne_top (μ[|A]) _)
    have hterm1 : |(μ[|A]).real (hittingTimeGtReal A t) - ProbabilityTheory.potentialWell μ A| ≤
        C_tail := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_tau), ProbabilityTheory.potentialWell_def,
        ← measureReal_sdiff hsub_tau (measurableSet_hittingTimeGtReal hAm t)
          (measure_ne_top (μ[|A]) _)]
      exact (measureReal_mono hdiff_tau (measure_ne_top (μ[|A]) _)).trans htail
    have h1 := abs_one_sub_measureReal_hittingTimeGtReal_le hstat hAm ht0
    have hfl_real : (Nat.floor t : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hfl_lt.le
    have hterm2 : ProbabilityTheory.potentialWell μ A * |1 - μ.real (hittingTimeGtReal A t)| ≤
        ProbabilityTheory.potentialWell μ A * (s₂ : ℝ) * μ.real A := by
      calc ProbabilityTheory.potentialWell μ A * |1 - μ.real (hittingTimeGtReal A t)|
          ≤ ProbabilityTheory.potentialWell μ A * ((Nat.floor t : ℝ) * μ.real A) :=
            mul_le_mul_of_nonneg_left h1 hρ_nn
        _ ≤ ProbabilityTheory.potentialWell μ A * ((s₂ : ℝ) * μ.real A) := by gcongr
        _ = ProbabilityTheory.potentialWell μ A * (s₂ : ℝ) * μ.real A := by ring
    have htri : |(μ[|A]).real (hittingTimeGtReal A t) -
          ProbabilityTheory.potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤
        |(μ[|A]).real (hittingTimeGtReal A t) - ProbabilityTheory.potentialWell μ A| +
          ProbabilityTheory.potentialWell μ A * |1 - μ.real (hittingTimeGtReal A t)| := by
      rw [show (μ[|A]).real (hittingTimeGtReal A t) -
          ProbabilityTheory.potentialWell μ A * μ.real (hittingTimeGtReal A t) =
        ((μ[|A]).real (hittingTimeGtReal A t) - ProbabilityTheory.potentialWell μ A) +
          ProbabilityTheory.potentialWell μ A * (1 - μ.real (hittingTimeGtReal A t)) by ring]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_); rw [abs_mul, abs_of_nonneg hρ_nn]
    linarith
  · set B_past := {y | (τ : ℕ∞) < ProbabilityTheory.hittingTime A y}
    set B_fut := (TauCeti.Probability.shift α)^[s₂] ⁻¹' hittingTimeGtReal A (t - (s₂ : ℝ))
    have hterm1 : |(μ[|A]).real (hittingTimeGtReal A t) - (μ[|A]).real (B_past ∩ B_fut)| ≤
        C_tail :=
      (abs_measureReal_hittingTimeGtReal_sub_inter_shift_le (μ[|A]) hAm hs₂ ht_ge).trans htail
    have hterm2 := hmix ht_ge
    have hstat_fut : μ.real B_fut = μ.real (hittingTimeGtReal A (t - (s₂ : ℝ))) :=
      (measurePreserving_shift_iterate_of_isStationaryProcess hstat s₂).measureReal_preimage
        (measurableSet_hittingTimeGtReal hAm (t - (s₂ : ℝ))).nullMeasurableSet
    have hdiff_le := measureReal_hittingTimeGtReal_sub_le hstat hAm (t - (s₂ : ℝ)) t
    have hfl_eq : ((Nat.floor t - Nat.floor (t - (s₂ : ℝ)) : ℕ) : ℝ) = (s₂ : ℝ) := by
      rw [floor_sub_natCast ht_ge]
      have hsN : s₂ ≤ Nat.floor t := Nat.le_floor ht_ge
      congr 1; omega
    rw [hfl_eq] at hdiff_le
    have hterm3 : ProbabilityTheory.potentialWell μ A *
        |μ.real B_fut - μ.real (hittingTimeGtReal A t)| ≤
        ProbabilityTheory.potentialWell μ A * (s₂ : ℝ) * μ.real A := by
      rw [hstat_fut, abs_of_nonneg (sub_nonneg.mpr
        (measureReal_hittingTimeGtReal_antitone μ A (sub_le_self t (Nat.cast_nonneg s₂))))]
      exact (mul_le_mul_of_nonneg_left hdiff_le hρ_nn).trans_eq (by ring)
    have htri : |(μ[|A]).real (hittingTimeGtReal A t) -
          ProbabilityTheory.potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤
        |(μ[|A]).real (hittingTimeGtReal A t) - (μ[|A]).real (B_past ∩ B_fut)| +
          |(μ[|A]).real (B_past ∩ B_fut) - ProbabilityTheory.potentialWell μ A * μ.real B_fut| +
          ProbabilityTheory.potentialWell μ A *
            |μ.real B_fut - μ.real (hittingTimeGtReal A t)| := by
      rw [show (μ[|A]).real (hittingTimeGtReal A t) -
          ProbabilityTheory.potentialWell μ A * μ.real (hittingTimeGtReal A t) =
        ((μ[|A]).real (hittingTimeGtReal A t) - (μ[|A]).real (B_past ∩ B_fut)) +
          ((μ[|A]).real (B_past ∩ B_fut) - ProbabilityTheory.potentialWell μ A * μ.real B_fut) +
          ProbabilityTheory.potentialWell μ A * (μ.real B_fut - μ.real (hittingTimeGtReal A t))
        by ring]
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
      rw [abs_mul, abs_of_nonneg hρ_nn]
    linarith

private lemma abs_cond_inter_sub_potentialWell_mul_le_of_inter_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) [IsProbabilityMeasure μ]
    {A B_past B_fut : Set (ℕ → α)} (hAm : MeasurableSet A) (hApos : 0 < μ.real A)
    (hB_past : B_past = {y | (ProbabilityTheory.shortestReturn μ A : ℕ∞) <
      ProbabilityTheory.hittingTime A y})
    {C_mix : ℝ} (hC_mix : 0 ≤ C_mix)
    (hinter : |μ.real ((A ∩ B_past) ∩ B_fut) - μ.real (A ∩ B_past) * μ.real B_fut| ≤
      C_mix * (μ.real A * ProbabilityTheory.potentialWell μ A)) :
    |(μ[|A]).real (B_past ∩ B_fut) - ProbabilityTheory.potentialWell μ A * μ.real B_fut| ≤
      C_mix := by
  have hA0 : μ A ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hApos
  have hcond_past : μ.real (A ∩ B_past) = μ.real A * ProbabilityTheory.potentialWell μ A := by
    rw [hB_past, ProbabilityTheory.potentialWell_def]
    exact measureReal_inter_eq_mul_cond μ hAm hA0
  have hfactor : μ.real A * |(μ[|A]).real (B_past ∩ B_fut) -
        ProbabilityTheory.potentialWell μ A * μ.real B_fut| ≤ μ.real A * C_mix := by
    calc μ.real A * |(μ[|A]).real (B_past ∩ B_fut) -
          ProbabilityTheory.potentialWell μ A * μ.real B_fut|
        = |μ.real ((A ∩ B_past) ∩ B_fut) - μ.real (A ∩ B_past) * μ.real B_fut| := by
            conv_lhs => rw [← abs_of_pos hApos, ← abs_mul,
              show μ.real A * ((μ[|A]).real (B_past ∩ B_fut) -
                ProbabilityTheory.potentialWell μ A * μ.real B_fut) =
                μ.real A * (μ[|A]).real (B_past ∩ B_fut) -
                  μ.real A * ProbabilityTheory.potentialWell μ A * μ.real B_fut by ring,
              ← measureReal_inter_eq_mul_cond μ hAm hA0, ← Set.inter_assoc, ← hcond_past]
      _ ≤ C_mix * (μ.real A * ProbabilityTheory.potentialWell μ A) := hinter
      _ ≤ C_mix * (μ.real A * 1) := by
          have := ProbabilityTheory.potentialWell_le_one μ A; gcongr
      _ = μ.real A * C_mix := by ring
  exact le_of_mul_le_mul_left hfactor hApos

/-- Conditional vs. unconditional survival approximation under $\psi$-mixing
(`Proposition \ref{PR}`): for a stationary $\psi$-mixing probability measure `μ`,
`n ≥ psiThreshold μ`, `w : Fin n → α` with `μ (wordCylinder w) ≠ 0`, and all real
`t ≥ shortestReturn μ (wordCylinder w)`,
`|(μ[|A]).real (hittingTimeGtReal A t) - potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤
4 * (psiMixingConst μ + 1) * psiError μ w`. -/
theorem abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_psi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    {t : ℝ} (ht : (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) ≤ t) :
    let A := SymbolicDynamics.wordCylinder w
    |(μ[|A]).real (hittingTimeGtReal A t) -
      ProbabilityTheory.potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤
      4 * (psiMixingConst μ + 1) * psiError μ w := by
  intro A
  by_cases hAlt : μ.real A < 1
  swap
  · have htriv := recurrence_trivial_of_not_measureReal_lt_one hstat
      (SymbolicDynamics.measurableSet_wordCylinder w) hAlt
    rw [htriv.2.2.2.2 t (by simpa [htriv.2.1] using ht), htriv.2.2.1, zero_mul, sub_zero, abs_zero]
    have hM := (psiMixingConst_pos μ).le
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (psiError_nonneg μ w)
  set τ := ProbabilityTheory.shortestReturn μ A
  set g₀ := ProbabilityTheory.psiMixingDelay (coordProcess α) μ
  set nA := secondOrderReturnTime μ A
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have h2g : 2 * g₀ < psiThreshold μ := two_mul_psiMixingDelay_lt_psiThreshold hψ
  have hn1 : 1 ≤ n := by omega
  have hτ2n : τ ≤ 2 * n := shortestReturn_le_two_mul_of_psiThreshold_le hstat hψ hn w hA0
  have htail_bd := cond_measureReal_hittingTime_gt_tau_le_psi hstat hψ hn w hA0 hAlt
  have hsuf_A := measureReal_wordCylinder_le_wordSuffix hstat w (nA - g₀)
  have hρ_le1 := ProbabilityTheory.potentialWell_le_one μ A
  have hM_nn := (psiMixingConst_pos μ).le
  have hsuf_nn : 0 ≤ μ.real (wordSuffix w (nA - g₀)) := measureReal_nonneg
  have hψ_nn : 0 ≤ (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal :=
    ENNReal.toReal_nonneg
  have hmix : ((τ + 2 * n : ℕ) : ℝ) ≤ t → |(μ[|A]).real
      ({y | (τ : ℕ∞) < ProbabilityTheory.hittingTime A y} ∩
        (TauCeti.Probability.shift α)^[τ + 2 * n] ⁻¹'
          hittingTimeGtReal A (t - ((τ + 2 * n : ℕ) : ℝ))) -
      ProbabilityTheory.potentialWell μ A *
        μ.real ((TauCeti.Probability.shift α)^[τ + 2 * n] ⁻¹'
          hittingTimeGtReal A (t - ((τ + 2 * n : ℕ) : ℝ)))| ≤
      (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal := by
    intro _
    set s₂ := τ + 2 * n
    set B_past := {y | (τ : ℕ∞) < ProbabilityTheory.hittingTime A y}
    set B_fut := (TauCeti.Probability.shift α)^[s₂] ⁻¹' hittingTimeGtReal A (t - (s₂ : ℝ))
    have hm_past : MeasurableSet[ProbabilityTheory.processPastSigma (coordProcess α)
        (n - 1 + τ)] (A ∩ B_past) := by
      have heq : A ∩ B_past = A ∩ hittingTimeGtReal A (τ : ℝ) := by
        rw [hittingTimeGtReal_eq, Nat.floor_natCast]
      have hm := measurableSet_processPastSigma_inter_hittingTimeGtReal w τ
      rw [Nat.floor_natCast] at hm; exact heq ▸ hm
    have hm_fut : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
        ((n - 1 + τ) + (n + 1))] B_fut := by
      rw [show (n - 1 + τ) + (n + 1) = s₂ by omega]
      exact ProbabilityTheory.measurableSet_processFutureSigma_preimage_shift s₂
        (measurableSet_hittingTimeGtReal hAm (t - (s₂ : ℝ)))
    have hψn_lt := psiMixingCoeff_lt_one_of_psiThreshold_le hψ hn
    have hψ_lt := (ProbabilityTheory.psiMixingCoeff_antitone_on_pos (coordProcess α) μ hn1
      (Nat.le_succ n)).trans_lt hψn_lt
    have hψ_bd := ProbabilityTheory.abs_measureReal_inter_sub_mul_le_psiMixingCoeff
      (hψ_lt.trans ENNReal.one_lt_top) hm_past hm_fut
    have hcond_past : μ.real (A ∩ B_past) = μ.real A * ProbabilityTheory.potentialWell μ A := by
      rw [ProbabilityTheory.potentialWell_def]; exact measureReal_inter_eq_mul_cond μ hAm hA0
    have hB1 : μ.real B_fut ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hρ_nn := ProbabilityTheory.potentialWell_nonneg μ A
    have hinter : |μ.real ((A ∩ B_past) ∩ B_fut) - μ.real (A ∩ B_past) * μ.real B_fut| ≤
        (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ (n + 1)).toReal *
          (μ.real A * ProbabilityTheory.potentialWell μ A) := by
      calc |μ.real ((A ∩ B_past) ∩ B_fut) - μ.real (A ∩ B_past) * μ.real B_fut|
          ≤ (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ (n + 1)).toReal *
              μ.real (A ∩ B_past) * μ.real B_fut := hψ_bd
        _ = (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ (n + 1)).toReal *
              (μ.real A * ProbabilityTheory.potentialWell μ A) * μ.real B_fut := by
            rw [hcond_past]
        _ ≤ (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ (n + 1)).toReal *
              (μ.real A * ProbabilityTheory.potentialWell μ A) * 1 := by gcongr
        _ = _ := mul_one _
    exact (abs_cond_inter_sub_potentialWell_mul_le_of_inter_bound μ hAm hApos rfl
      ENNReal.toReal_nonneg hinter).trans (ENNReal.toReal_mono
      (hψn_lt.trans ENNReal.one_lt_top).ne
      (ProbabilityTheory.psiMixingCoeff_antitone_on_pos (coordProcess α) μ hn1 (Nat.le_succ n)))
  have hmain := abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_of_bound hstat hAm
    (Nat.le_add_right τ (2 * n)) ht hψ_nn htail_bd hmix
  have hs₂_le : ((τ + 2 * n : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
    exact_mod_cast (show τ + 2 * n ≤ 4 * n by omega)
  have hterm3 : ProbabilityTheory.potentialWell μ A * ((τ + 2 * n : ℕ) : ℝ) * μ.real A ≤
      4 * (n : ℝ) * μ.real (wordSuffix w (nA - g₀)) :=
    (by gcongr : ProbabilityTheory.potentialWell μ A * ((τ + 2 * n : ℕ) : ℝ) * μ.real A ≤
      1 * (4 * (n : ℝ)) * μ.real (wordSuffix w (nA - g₀))).trans_eq (by ring)
  rw [psiError_def]
  nlinarith

private lemma abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_aux {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hphi : ProbabilityTheory.IsProcessPhiMixing (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (hAlt : μ.real (SymbolicDynamics.wordCylinder w) < 1)
    {t : ℝ} (ht : (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) ≤ t)
    {k : ℕ} (hk1 : 1 ≤ k) (hknA : k ≤ secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w)) :
    let A := SymbolicDynamics.wordCylinder w
    let τ := ProbabilityTheory.shortestReturn μ A
    let nA := secondOrderReturnTime μ A
    |(μ[|A]).real (hittingTimeGtReal A t) -
      ProbabilityTheory.potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤
      ((n : ℝ) + (τ : ℝ)) * μ.real (wordSuffix w k) +
        2 * ProbabilityTheory.phiMixingCoeff (coordProcess α) μ (nA - k) +
        ProbabilityTheory.potentialWell μ A *
          ((n : ℝ) + (τ : ℝ) + ((nA - k : ℕ) : ℝ)) * μ.real A := by
  intro A τ nA
  change k ≤ nA at hknA
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hne := nonempty_escapingReturnSet_of_isProcessPhiMixing hstat hphi w hApos hAlt
  have hτ_lt : τ < nA := shortestReturn_lt_secondOrderReturnTime hne
  set m := min n k
  have hm_n : m ≤ n := min_le_left n k
  have hm_k : m ≤ k := min_le_right n k
  have hsuf_eq : μ.real (wordSuffix w m) = μ.real (wordSuffix w k) := by
    rcases le_or_gt k n with hkn | hnk
    · rw [show m = k from min_eq_right hkn]
    · rw [show m = n from min_eq_left hnk.le, wordSuffix_self w, wordSuffix_of_lt w hnk]
  set s₂ := τ + n + (nA - k)
  have htail_bd : (μ[|A]).real {y | (τ : ℕ∞) < ProbabilityTheory.hittingTime A y ∧
      ProbabilityTheory.hittingTime A y ≤ (s₂ : ℕ∞)} ≤
      ((n : ℝ) + (τ : ℝ)) * μ.real (wordSuffix w k) +
        ProbabilityTheory.phiMixingCoeff (coordProcess α) μ (nA - k) := by
    refine (cond_measureReal_hittingTime_gt_tau_le_of_nA μ hstat hAm hA0 s₂).trans ?_
    have hfin := cond_measureReal_hittingTime_finset_le_phi hstat w hA0
      (Finset.Icc nA s₂) m (nA - k) hm_n fun j hj ↦ by
        have := (Finset.mem_Icc.mp hj).1; omega
    have hcard_le : ((Finset.Icc nA s₂).card : ℝ) ≤ (n : ℝ) + (τ : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show s₂ + 1 - nA ≤ n + τ by omega)
    rw [hsuf_eq] at hfin
    exact hfin.trans (add_le_add (mul_le_mul_of_nonneg_right hcard_le measureReal_nonneg) le_rfl)
  have hphi_nn := ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ (nA - k)
  have hmix : (s₂ : ℝ) ≤ t → |(μ[|A]).real
      ({y | (τ : ℕ∞) < ProbabilityTheory.hittingTime A y} ∩
        (TauCeti.Probability.shift α)^[s₂] ⁻¹' hittingTimeGtReal A (t - (s₂ : ℝ))) -
      ProbabilityTheory.potentialWell μ A *
        μ.real ((TauCeti.Probability.shift α)^[s₂] ⁻¹' hittingTimeGtReal A (t - (s₂ : ℝ)))| ≤
      ProbabilityTheory.phiMixingCoeff (coordProcess α) μ (nA - k) := by
    intro _
    set B_past := {y | (τ : ℕ∞) < ProbabilityTheory.hittingTime A y}
    set B_fut := (TauCeti.Probability.shift α)^[s₂] ⁻¹' hittingTimeGtReal A (t - (s₂ : ℝ))
    have hm_past : MeasurableSet[ProbabilityTheory.processPastSigma (coordProcess α)
        (n - 1 + τ)] (A ∩ B_past) := by
      have heq : A ∩ B_past = A ∩ hittingTimeGtReal A (τ : ℝ) := by
        rw [hittingTimeGtReal_eq, Nat.floor_natCast]
      have hm := measurableSet_processPastSigma_inter_hittingTimeGtReal w τ
      rw [Nat.floor_natCast] at hm; exact heq ▸ hm
    have hm_fut : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
        ((n - 1 + τ) + (nA - k))] B_fut :=
      ProbabilityTheory.processFutureSigma_anti (coordProcess α) (by omega) _
        (ProbabilityTheory.measurableSet_processFutureSigma_preimage_shift s₂
          (measurableSet_hittingTimeGtReal hAm (t - (s₂ : ℝ))))
    have hphi_bd := ProbabilityTheory.abs_measureReal_inter_sub_mul_le_phiMixingCoeff
      (μ := μ) hm_past hm_fut
    have hcond_past : μ.real (A ∩ B_past) = μ.real A * ProbabilityTheory.potentialWell μ A := by
      rw [ProbabilityTheory.potentialWell_def]; exact measureReal_inter_eq_mul_cond μ hAm hA0
    have hinter : |μ.real ((A ∩ B_past) ∩ B_fut) - μ.real (A ∩ B_past) * μ.real B_fut| ≤
        ProbabilityTheory.phiMixingCoeff (coordProcess α) μ (nA - k) *
          (μ.real A * ProbabilityTheory.potentialWell μ A) :=
      hphi_bd.trans_eq (by rw [hcond_past])
    exact abs_cond_inter_sub_potentialWell_mul_le_of_inter_bound μ hAm hApos rfl hphi_nn hinter
  have hmain := abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_of_bound hstat hAm
    (by omega : τ ≤ s₂) ht hphi_nn htail_bd hmix
  have hs₂_real : (s₂ : ℝ) = (n : ℝ) + (τ : ℝ) + ((nA - k : ℕ) : ℝ) := by
    exact_mod_cast (show s₂ = n + τ + (nA - k) by omega)
  rw [hs₂_real] at hmain
  linarith

private lemma abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_of_le {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hphi : ProbabilityTheory.IsProcessPhiMixing (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (hAlt : μ.real (SymbolicDynamics.wordCylinder w) < 1)
    {t : ℝ} (ht : (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) ≤ t)
    {C : ℝ} (hC : ∀ k ∈ Finset.Icc 1 (secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w)),
      ((n : ℝ) + (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) +
        ((secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) - k : ℕ) : ℝ)) *
        μ.real (SymbolicDynamics.wordCylinder w) ≤
      3 * ((n : ℝ) + (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ)) *
        μ.real (wordSuffix w k) + C) :
    let A := SymbolicDynamics.wordCylinder w
    |(μ[|A]).real (hittingTimeGtReal A t) -
      ProbabilityTheory.potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤
      4 * phiError μ w + C := by
  intro A
  set τ := ProbabilityTheory.shortestReturn μ A
  set nA := secondOrderReturnTime μ A
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hne := nonempty_escapingReturnSet_of_isProcessPhiMixing hstat hphi w hApos hAlt
  have hnA1 : 1 ≤ nA :=
    (ProbabilityTheory.shortestReturn_pos (measurePreserving_shift_of_isStationaryProcess hstat)
      hAm hA0).trans (shortestReturn_lt_secondOrderReturnTime hne).le
  rw [phiError_def]
  set S : Set ℝ := (fun k : ℕ ↦
      ((n : ℝ) + (τ : ℝ)) * μ.real (wordSuffix w k) +
        ProbabilityTheory.phiMixingCoeff (coordProcess α) μ (nA - k)) ''
    Finset.Icc 1 nA
  have hS_ne : S.Nonempty := ⟨_, ⟨nA, Finset.mem_Icc.mpr ⟨hnA1, le_rfl⟩, rfl⟩⟩
  have hS_le : ∀ x ∈ S,
      |(μ[|A]).real (hittingTimeGtReal A t) -
        ProbabilityTheory.potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤ 4 * x + C := by
    rintro x ⟨k, hk, rfl⟩
    obtain ⟨hk1, hknA⟩ := Finset.mem_Icc.mp hk
    have haux := abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_aux
      hstat hphi hn1 w hA0 hAlt ht hk1 hknA
    have hρ_le1 := ProbabilityTheory.potentialWell_le_one μ A
    have hphi_nn := ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ (nA - k)
    have hpos_term : 0 ≤ ((n : ℝ) + (τ : ℝ)) * μ.real (wordSuffix w k) := by positivity
    have hρ_mul : ProbabilityTheory.potentialWell μ A *
          ((n : ℝ) + (τ : ℝ) + ((nA - k : ℕ) : ℝ)) * μ.real A ≤
        ((n : ℝ) + (τ : ℝ) + ((nA - k : ℕ) : ℝ)) * μ.real A := by
      have : 0 ≤ ((n : ℝ) + (τ : ℝ) + ((nA - k : ℕ) : ℝ)) * μ.real A := by positivity
      calc ProbabilityTheory.potentialWell μ A *
            ((n : ℝ) + (τ : ℝ) + ((nA - k : ℕ) : ℝ)) * μ.real A
          = ProbabilityTheory.potentialWell μ A *
              (((n : ℝ) + (τ : ℝ) + ((nA - k : ℕ) : ℝ)) * μ.real A) := by ring
        _ ≤ 1 * (((n : ℝ) + (τ : ℝ) + ((nA - k : ℕ) : ℝ)) * μ.real A) :=
            mul_le_mul_of_nonneg_right hρ_le1 this
        _ = ((n : ℝ) + (τ : ℝ) + ((nA - k : ℕ) : ℝ)) * μ.real A := one_mul _
    have hCk := hC k hk; dsimp only; linarith
  have hle_csInf : (|(μ[|A]).real (hittingTimeGtReal A t) -
        ProbabilityTheory.potentialWell μ A * μ.real (hittingTimeGtReal A t)| - C) / 4 ≤
      sInf S := le_csInf hS_ne fun x hx ↦ by linarith [hS_le x hx]
  linarith

/-- Repaired conditional vs. unconditional survival approximation under $\phi$-mixing
(`Proposition \ref{PR}`): for a stationary $\phi$-mixing probability measure `μ`, `n ≥ 1`,
`w : Fin n → α` with `μ (wordCylinder w) ≠ 0`, and all real `t ≥ shortestReturn μ (wordCylinder w)`,
`|(μ[|A]).real (hittingTimeGtReal A t) - potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤
4 * phiError μ w + secondOrderReturnTime μ A * μ.real A`. -/
theorem abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_repaired {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hphi : ProbabilityTheory.IsProcessPhiMixing (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    {t : ℝ} (ht : (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) ≤ t) :
    let A := SymbolicDynamics.wordCylinder w
    |(μ[|A]).real (hittingTimeGtReal A t) -
      ProbabilityTheory.potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤
      4 * phiError μ w + (secondOrderReturnTime μ A : ℝ) * μ.real A := by
  intro A
  by_cases hAlt : μ.real A < 1
  swap
  · have htriv := recurrence_trivial_of_not_measureReal_lt_one hstat
      (SymbolicDynamics.measurableSet_wordCylinder w) hAlt
    rw [htriv.2.2.2.2 t (by simpa [htriv.2.1] using ht), htriv.2.2.1, zero_mul, sub_zero, abs_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (phiError_nonneg μ w))
      (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  refine abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_of_le
    hstat hphi hn1 w hA0 hAlt ht fun k _ ↦ ?_
  set A := SymbolicDynamics.wordCylinder w
  set τ := ProbabilityTheory.shortestReturn μ A
  set nA := secondOrderReturnTime μ A
  have hsuf := measureReal_wordCylinder_le_wordSuffix hstat w k
  have hsub : ((nA - k : ℕ) : ℝ) ≤ (nA : ℝ) := by exact_mod_cast Nat.sub_le nA k
  have hnt_nn : (0 : ℝ) ≤ (n : ℝ) + (τ : ℝ) := by positivity
  calc ((n : ℝ) + (τ : ℝ) + ((nA - k : ℕ) : ℝ)) * μ.real A
      = ((n : ℝ) + (τ : ℝ)) * μ.real A + ((nA - k : ℕ) : ℝ) * μ.real A := by ring
    _ ≤ ((n : ℝ) + (τ : ℝ)) * μ.real (wordSuffix w k) + (nA : ℝ) * μ.real A :=
        add_le_add (mul_le_mul_of_nonneg_left hsuf hnt_nn)
          (mul_le_mul_of_nonneg_right hsub measureReal_nonneg)
    _ ≤ 3 * ((n : ℝ) + (τ : ℝ)) * μ.real (wordSuffix w k) + (nA : ℝ) * μ.real A := by
        have : 0 ≤ ((n : ℝ) + (τ : ℝ)) * μ.real (wordSuffix w k) := by positivity
        linarith

/-- Conditional vs. unconditional survival approximation under $\phi$-mixing when
`secondOrderReturnTime μ A ≤ n + 1` (`Proposition \ref{PR}`): in this regime
`|(μ[|A]).real (hittingTimeGtReal A t) - potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤
4 * phiError μ w`. -/
theorem abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_of_secondOrderReturnTime_le
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hphi : ProbabilityTheory.IsProcessPhiMixing (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (hnA : secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) ≤ n + 1)
    {t : ℝ} (ht : (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) ≤ t) :
    let A := SymbolicDynamics.wordCylinder w
    |(μ[|A]).real (hittingTimeGtReal A t) -
      ProbabilityTheory.potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤
      4 * phiError μ w := by
  intro A
  by_cases hAlt : μ.real A < 1
  swap
  · have htriv := recurrence_trivial_of_not_measureReal_lt_one hstat
      (SymbolicDynamics.measurableSet_wordCylinder w) hAlt
    rw [htriv.2.2.2.2 t (by simpa [htriv.2.1] using ht), htriv.2.2.1, zero_mul, sub_zero, abs_zero]
    exact mul_nonneg (by norm_num) (phiError_nonneg μ w)
  simpa using abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_of_le
    hstat hphi hn1 w hA0 hAlt ht (C := 0) fun k hk ↦ by
      have hk1 := (Finset.mem_Icc.mp hk).1
      set A := SymbolicDynamics.wordCylinder w
      set τ := ProbabilityTheory.shortestReturn μ A
      set nA := secondOrderReturnTime μ A
      have hsuf := measureReal_wordCylinder_le_wordSuffix hstat w k
      have hsub : ((nA - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : nA - k ≤ n)
      have hnt_nn : (0 : ℝ) ≤ (n : ℝ) + (τ : ℝ) := by positivity
      calc ((n : ℝ) + (τ : ℝ) + ((nA - k : ℕ) : ℝ)) * μ.real A
          ≤ ((n : ℝ) + (τ : ℝ) + (n : ℝ)) * μ.real (wordSuffix w k) :=
              mul_le_mul (by linarith) hsuf measureReal_nonneg (by positivity)
        _ ≤ 2 * ((n : ℝ) + (τ : ℝ)) * μ.real (wordSuffix w k) :=
              mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
        _ ≤ 3 * ((n : ℝ) + (τ : ℝ)) * μ.real (wordSuffix w k) + 0 := by
              have : 0 ≤ ((n : ℝ) + (τ : ℝ)) * μ.real (wordSuffix w k) := by positivity
              linarith

/-- Under complete grammar (`∀ m u, μ (wordCylinder u) ≠ 0`), any cylinder `wordCylinder w` of
length `n ≥ 1` with `μ.real (wordCylinder w) < 1` satisfies
`secondOrderReturnTime μ (wordCylinder w) ≤ n + 1`. -/
lemma secondOrderReturnTime_le_succ_of_completeGrammar {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hcg : ∀ (m : ℕ) (u : Fin m → α), μ (SymbolicDynamics.wordCylinder u) ≠ 0)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hAlt : μ.real (SymbolicDynamics.wordCylinder w) < 1) :
    secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) ≤ n + 1 := by
  set A := SymbolicDynamics.wordCylinder w
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hApos : 0 < μ.real A := ENNReal.toReal_pos (hcg n w) (measure_ne_top μ A)
  set τ := ProbabilityTheory.shortestReturn μ A
  have hτ1 : 1 ≤ τ :=
    ProbabilityTheory.shortestReturn_pos (measurePreserving_shift_of_isStationaryProcess hstat)
      hAm (hcg n w)
  have hτn : τ ≤ n := shortestReturn_le_of_completeGrammar hcg hn1 w
  obtain ⟨b, hb⟩ : ∃ b : α, b ≠ w ⟨n - τ, by omega⟩ := by
    by_contra hall; push Not at hall
    have huniv : A = Set.univ := by
      ext y; simp only [A, SymbolicDynamics.mem_wordCylinder_iff, Set.mem_univ, iff_true]
      intro i; rw [hall (y i.val), hall (w i)]
    have h1 : μ.real A = 1 := by rw [huniv, probReal_univ]
    linarith
  let u : Fin (n + 1 + n) → α := fun i ↦
    if h1 : i.val < n then w ⟨i.val, h1⟩
    else if h2 : i.val = n then b
    else w ⟨i.val - (n + 1), by omega⟩
  have hu_sub : SymbolicDynamics.wordCylinder u ⊆
      A ∩ (((TauCeti.Probability.shift α)^[τ] ⁻¹' A)ᶜ ∩
        (TauCeti.Probability.shift α)^[n + 1] ⁻¹' A) := by
    intro y hy
    refine ⟨SymbolicDynamics.mem_wordCylinder_iff.mpr fun i ↦ ?_, ⟨?_, ?_⟩⟩
    · simpa [u, dite_eq_left i.isLt] using
        SymbolicDynamics.mem_wordCylinder_iff.mp hy ⟨i.val, by omega⟩
    · rw [Set.mem_compl_iff, Set.mem_preimage, SymbolicDynamics.mem_wordCylinder_iff]
      intro hmem; have hcoord := hmem ⟨n - τ, by omega⟩
      rw [TauCeti.Probability.shift_iterate_apply] at hcoord
      have hidx : (⟨n - τ, by omega⟩ : Fin n).val + τ = n := by dsimp; omega
      have hy_n := SymbolicDynamics.mem_wordCylinder_iff.mp hy ⟨n, by omega⟩
      dsimp [u] at hy_n; rw [dite_eq_right (lt_irrefl n), ite_eq_left rfl] at hy_n
      rw [hidx, hy_n] at hcoord; exact hb hcoord
    · rw [Set.mem_preimage, SymbolicDynamics.mem_wordCylinder_iff]
      intro i; rw [TauCeti.Probability.shift_iterate_apply]
      have hy_i := SymbolicDynamics.mem_wordCylinder_iff.mp hy ⟨n + 1 + i.val, by omega⟩
      have hsub_idx : (⟨n + 1 + i.val - (n + 1), by omega⟩ : Fin n) = i :=
        Fin.ext (Nat.add_sub_cancel_left (n + 1) i.val)
      dsimp [u] at hy_i
      rw [dite_eq_right (by omega), ite_eq_right (by omega), hsub_idx] at hy_i
      rwa [Nat.add_comm i.val (n + 1)]
  have hcond_pos : 0 < (μ[|A]).real (((TauCeti.Probability.shift α)^[τ] ⁻¹' A)ᶜ ∩
      (TauCeti.Probability.shift α)^[n + 1] ⁻¹' A) := by
    rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    exact mul_pos (inv_pos.mpr hApos)
      ((ENNReal.toReal_pos (hcg (n + 1 + n) u) (measure_ne_top μ _)).trans_le
        (measureReal_mono hu_sub))
  exact secondOrderReturnTime_le (mem_escapingReturnSet_iff.mpr ⟨by omega, hcond_pos⟩)

/-- Conditional vs. unconditional survival approximation under $\phi$-mixing and complete grammar
(`Proposition \ref{PR}`): complete grammar guarantees `secondOrderReturnTime μ A ≤ n + 1`, so
`|(μ[|A]).real (hittingTimeGtReal A t) - potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤
4 * phiError μ w`. -/
theorem abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_of_completeGrammar
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hphi : ProbabilityTheory.IsProcessPhiMixing (coordProcess α) μ)
    (hcg : ∀ (m : ℕ) (u : Fin m → α), μ (SymbolicDynamics.wordCylinder u) ≠ 0)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    {t : ℝ} (ht : (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) ≤ t) :
    let A := SymbolicDynamics.wordCylinder w
    |(μ[|A]).real (hittingTimeGtReal A t) -
      ProbabilityTheory.potentialWell μ A * μ.real (hittingTimeGtReal A t)| ≤
      4 * phiError μ w := by
  intro A
  by_cases hAlt : μ.real A < 1
  · exact abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_of_secondOrderReturnTime_le
      hstat hphi hn1 w (hcg n w)
      (secondOrderReturnTime_le_succ_of_completeGrammar hstat hcg hn1 w hAlt) ht
  · have htriv := recurrence_trivial_of_not_measureReal_lt_one hstat
      (SymbolicDynamics.measurableSet_wordCylinder w) hAlt
    rw [htriv.2.2.2.2 t (by simpa [htriv.2.1] using ht), htriv.2.2.1, zero_mul, sub_zero, abs_zero]
    exact mul_nonneg (by norm_num) (phiError_nonneg μ w)

end SurvivalApproximation

end Papers.arxiv_2101_12381

end
