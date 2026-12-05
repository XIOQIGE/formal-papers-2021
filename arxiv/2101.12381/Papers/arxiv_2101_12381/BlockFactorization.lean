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

public import Papers.arxiv_2101_12381.BlockIndependence

/-!
# Additive Block Factorization Estimates (`Proposition \ref{prfat}`(a))

Formalization in Lean with standard axioms of the Section 4.1 additive block factorization
bounds (`Proposition \ref{prfat}`(a)) from Abadi–de Amorim–Gallo (`arXiv:2101.12381v1`), for both
unconditional and conditional measures under $\psi$-mixing and $\phi$-mixing (including both the
general incomplete-grammar bound and the `secondOrderReturnTime μ A ≤ n + 1` constant-`4` bound).

## Main declarations and source correspondence

- `Proposition \ref{prfat}`(a)-1 ($\psi$): `abs_measureReal_hittingTimeGtReal_add_sub_mul_le_psi`.
- `Proposition \ref{prfat}`(a)-2 ($\phi$):
  `abs_measureReal_hittingTimeGtReal_add_sub_mul_le_phi_repaired` (general) and
  `abs_measureReal_hittingTimeGtReal_add_sub_mul_le_phi` (when `secondOrderReturnTime μ A ≤ n + 1`).
- `Proposition \ref{prfat}`(a)-3 (conditional): `abs_cond_hittingTimeGtReal_add_sub_mul_le_psi`,
  `abs_cond_hittingTimeGtReal_add_sub_mul_le_phi_repaired`, and
  `abs_cond_hittingTimeGtReal_add_sub_mul_le_phi`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace Papers.arxiv_2101_12381

/-! ### Additive block factorization estimates (`Proposition \ref{prfat}`(a)) -/

section PropositionPrfatA

private lemma psiError_block_err_le {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) :
    psiMixingConst μ * (((2 * n : ℕ) : ℝ) * μ.real (SymbolicDynamics.wordCylinder w) + 0) +
        (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal +
        ((2 * n : ℕ) : ℝ) * μ.real (SymbolicDynamics.wordCylinder w) ≤
      2 * (psiMixingConst μ + 1) * psiError μ w := by
  have hsum_err : (n : ℝ) * μ.real (SymbolicDynamics.wordCylinder w) +
      (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal ≤ psiError μ w := by
    rw [psiError_def]
    linarith [mul_le_mul_of_nonneg_left (measureReal_wordCylinder_le_wordSuffix hstat w
      (secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) -
        ProbabilityTheory.psiMixingDelay (coordProcess α) μ)) (Nat.cast_nonneg n)]
  have hψ_nn : 0 ≤ (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal :=
    ENNReal.toReal_nonneg
  have hM := one_le_psiMixingConst μ
  have h2n : ((2 * n : ℕ) : ℝ) * μ.real (SymbolicDynamics.wordCylinder w) =
      2 * ((n : ℝ) * μ.real (SymbolicDynamics.wordCylinder w)) := by push_cast; ring
  rw [add_zero, h2n]; nlinarith

private lemma nat_mul_measureReal_le_phiError {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty) :
    (n : ℝ) * μ.real (SymbolicDynamics.wordCylinder w) ≤ phiError μ w := by
  set A := SymbolicDynamics.wordCylinder w
  set τ := ProbabilityTheory.shortestReturn μ A
  have hnA1 : 1 ≤ secondOrderReturnTime μ A := secondOrderReturnTime_pos hne
  rw [phiError_def]
  refine le_csInf ⟨_, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnA1⟩, rfl⟩⟩ ?_
  rintro _ ⟨k, _, rfl⟩
  have hcyl := measureReal_wordCylinder_le_wordSuffix hstat w k
  have hφ_nn := ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ
    (secondOrderReturnTime μ A - k)
  have hmul : (n : ℝ) * μ.real A ≤ ((n : ℝ) + (τ : ℝ)) * μ.real (wordSuffix w k) :=
    mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg τ)) hcyl measureReal_nonneg (by positivity)
  linarith

private lemma nat_mul_measureReal_add_phi_le_phiError {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty)
    (hnA_le : secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) ≤ n + 1) :
    (n : ℝ) * μ.real (SymbolicDynamics.wordCylinder w) +
        ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n ≤
      phiError μ w := by
  set A := SymbolicDynamics.wordCylinder w
  set τ := ProbabilityTheory.shortestReturn μ A
  set nA := secondOrderReturnTime μ A
  have hnA1 : 1 ≤ nA := secondOrderReturnTime_pos hne
  rw [phiError_def]
  refine le_csInf ⟨_, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnA1⟩, rfl⟩⟩ ?_
  rintro _ ⟨k, hk, rfl⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hcyl := measureReal_wordCylinder_le_wordSuffix hstat w k
  have hmul : (n : ℝ) * μ.real A ≤ ((n : ℝ) + (τ : ℝ)) * μ.real (wordSuffix w k) :=
    mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg τ)) hcyl measureReal_nonneg (by positivity)
  rcases Nat.eq_or_lt_of_le (show nA - k ≤ n by omega) with heq | hlt
  · have hφ : ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n ≤
        ProbabilityTheory.phiMixingCoeff (coordProcess α) μ (nA - k) := by rw [heq]
    linarith
  · rcases (by omega : 1 ≤ nA - k ∨ nA - k = 0) with h1 | h0
    · have hφ := ProbabilityTheory.phiMixingCoeff_antitone_on_pos (coordProcess α) μ h1
        (show nA - k ≤ n by omega)
      linarith
    · have hφ_le : ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n ≤
          ProbabilityTheory.phiMixingCoeff (coordProcess α) μ (nA - k) := by
        rw [h0]
        exact ProbabilityTheory.phiMixingCoeff_antitone (coordProcess α) μ (Nat.zero_le n)
      linarith

private lemma two_mul_nat_measureReal_hittingTimeGtReal_compl {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A) (m : ℕ) :
    μ.real (hittingTimeGtReal A (m : ℝ))ᶜ ≤ (m : ℝ) * μ.real A := by
  have h1 := abs_one_sub_measureReal_hittingTimeGtReal_le hstat hAm (Nat.cast_nonneg m)
  rw [← probReal_compl_eq_one_sub (measurableSet_hittingTimeGtReal hAm (m : ℝ)),
    Nat.floor_natCast] at h1
  exact (abs_le.mp h1).2

private lemma compl_hittingTimeGtReal_lt_le {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A) {r : ℝ} (hr0 : 0 ≤ r) {m : ℕ}
    (hrm : r < (m : ℝ)) :
    μ.real (hittingTimeGtReal A r)ᶜ ≤ (m : ℝ) * μ.real A := by
  have h1 := abs_one_sub_measureReal_hittingTimeGtReal_le hstat hAm hr0
  rw [← probReal_compl_eq_one_sub (measurableSet_hittingTimeGtReal hAm r)] at h1
  have hfl : (Nat.floor r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.floor_lt hr0).mpr hrm |>.le
  have h2 := (abs_le.mp h1).2
  linarith [mul_le_mul_of_nonneg_right hfl (measureReal_nonneg (μ := μ) (s := A))]

private lemma block_past_future_setup {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {n m : ℕ} (w : Fin n → α) {B_fut : Set (ℕ → α)}
    (hB : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α) (m + 2 * n)] B_fut) :
    MeasurableSet[ProbabilityTheory.processPastSigma (coordProcess α) (m + n)]
        (SymbolicDynamics.wordCylinder w) ∧
      MeasurableSet[ProbabilityTheory.processPastSigma (coordProcess α) (m + n)]
        (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) (m : ℝ)) ∧
      MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
        ((m + n) + n)] B_fut := by
  refine ⟨ProbabilityTheory.processPastSigma_mono (coordProcess α) (by omega) _
      (ProbabilityTheory.measurableSet_processPastSigma_wordCylinder w),
    ProbabilityTheory.processPastSigma_mono (coordProcess α) (by omega) _
      (measurableSet_processPastSigma_hittingTimeGtReal_nat w m), ?_⟩
  rwa [show (m + n) + n = m + 2 * n by ring]

private lemma abs_cond_inter_sub_mul_le_of_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ] {A Bs B_fut : Set (ℕ → α)}
    (hAm : MeasurableSet A) (hA0 : μ A ≠ 0) {c : ℝ}
    (hbd : |μ.real ((A ∩ Bs) ∩ B_fut) - μ.real (A ∩ Bs) * μ.real B_fut| ≤
      c * μ.real (A ∩ Bs)) :
    |(μ[|A]).real (Bs ∩ B_fut) - (μ[|A]).real Bs * μ.real B_fut| ≤ c * (μ[|A]).real Bs := by
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  rw [Set.inter_assoc, measureReal_inter_eq_mul_cond μ hAm hA0,
    measureReal_inter_eq_mul_cond μ hAm hA0 (B := Bs)] at hbd
  have hfac : μ.real A * (μ[|A]).real (Bs ∩ B_fut) -
        μ.real A * (μ[|A]).real Bs * μ.real B_fut =
      μ.real A * ((μ[|A]).real (Bs ∩ B_fut) - (μ[|A]).real Bs * μ.real B_fut) := by ring
  rw [hfac, abs_mul, abs_of_pos hApos] at hbd
  exact le_of_mul_le_mul_left (hbd.trans_eq (by ring)) hApos

private lemma abs_measureReal_block_sub_mul_psi_aux {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {B_fut : Set (ℕ → α)}
    (hB : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
      (k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) + 2 * n)] B_fut) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let ψn := (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ) ∩ B_fut) -
      μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) * μ.real B_fut| ≤
      (ψn + 1) ^ (k - 1) * pSub ^ k * ψn := by
  intro A fNat ψn pSub
  obtain ⟨hn1, hψ_lt, _, hkf⟩ := psiThreshold_block_setup hψ hn w h2nf hk1
  obtain ⟨_, hpast_Bs, hB_fut'⟩ := block_past_future_setup w hB
  set Bs := hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)
  have hψ_bd := ProbabilityTheory.abs_measureReal_inter_sub_mul_le_psiMixingCoeff
    hψ_lt hpast_Bs hB_fut'
  have hB1 : μ.real B_fut ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hblock : μ.real Bs ≤ (ψn + 1) ^ (k - 1) * pSub ^ k :=
    (measureReal_mono (hittingTimeGtReal_sub_two_mul_past hn1 hkf w).1).trans
      (measureReal_hittingTimeGtReal_block_shift_le_psi hstat hψ hn w h2nf k)
  have hψ_nn : 0 ≤ ψn := ENNReal.toReal_nonneg; have hB_nn : 0 ≤ μ.real B_fut := measureReal_nonneg
  exact hψ_bd.trans ((by gcongr : ψn * μ.real Bs * μ.real B_fut ≤
    ψn * ((ψn + 1) ^ (k - 1) * pSub ^ k) * 1).trans_eq (by ring))

private lemma abs_measureReal_block_sub_mul_phi_aux {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {B_fut : Set (ℕ → α)}
    (hB : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
      (k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) + 2 * n)] B_fut) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ) ∩ B_fut) -
      μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) * μ.real B_fut| ≤
      (pSub + φn) ^ k * φn := by
  intro A fNat φn pSub
  have hkf := two_mul_le_mul_kacHalfScaleNat w h2nf hk1
  obtain ⟨_, hpast_Bs, hB_fut'⟩ := block_past_future_setup w hB
  set Bs := hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)
  have hφ_bd := ProbabilityTheory.abs_measureReal_inter_sub_mul_le_phiMixingCoeff
    (μ := μ) hpast_Bs hB_fut'
  have hblock : μ.real Bs ≤ (pSub + φn) ^ k :=
    (measureReal_mono (hittingTimeGtReal_sub_two_mul_past hn1 hkf w).1).trans
      (measureReal_hittingTimeGtReal_block_shift_le_phi hstat hn1 w h2nf k)
  exact hφ_bd.trans ((mul_le_mul_of_nonneg_left hblock
    (ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ n)).trans_eq (by ring))

private lemma abs_cond_block_sub_mul_psi_aux {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {B_fut : Set (ℕ → α)}
    (hB : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
      (k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) + 2 * n)] B_fut) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let ψn := (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |(μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ) ∩ B_fut) -
      (μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) * μ.real B_fut| ≤
      (ψn + 1) ^ (k - 1) * pSub ^ (k - 1) * ψn := by
  intro A fNat ψn pSub
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  obtain ⟨hn1, hψ_lt, _, hkf⟩ := psiThreshold_block_setup hψ hn w h2nf hk1
  obtain ⟨hpast_A, hpast_Bs, hB_fut'⟩ := block_past_future_setup w hB
  set Bs := hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)
  have hψ_bd := ProbabilityTheory.abs_measureReal_inter_sub_mul_le_psiMixingCoeff
    hψ_lt (hpast_A.inter hpast_Bs) hB_fut'
  have hB1 : μ.real B_fut ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hψ_nn : 0 ≤ ψn := ENNReal.toReal_nonneg
  have hcond_bd := abs_cond_inter_sub_mul_le_of_mul hAm hA0
    (hψ_bd.trans ((mul_le_mul_of_nonneg_left hB1
      (mul_nonneg hψ_nn measureReal_nonneg)).trans_eq (mul_one _)))
  have hblock : (μ[|A]).real Bs ≤ (ψn + 1) ^ (k - 1) * pSub ^ (k - 1) :=
    (measureReal_mono (hittingTimeGtReal_sub_two_mul_past hn1 hkf w).1
      (measure_ne_top (μ[|A]) _)).trans
      (cond_measureReal_hittingTimeGtReal_block_shift_le_psi hstat hψ hn w hA0 h2nf k hk1)
  exact hcond_bd.trans ((mul_le_mul_of_nonneg_left hblock hψ_nn).trans_eq (by ring))

private lemma abs_cond_block_sub_mul_phi_aux {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {B_fut : Set (ℕ → α)}
    (hB : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
      (k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) + 2 * n)] B_fut) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |(μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ) ∩ B_fut) -
      (μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) * μ.real B_fut| ≤
      (pSub + φn) ^ (k - 1) * φn := by
  intro A fNat φn pSub
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hkf := two_mul_le_mul_kacHalfScaleNat w h2nf hk1
  obtain ⟨hpast_A, hpast_Bs, hB_fut'⟩ := block_past_future_setup w hB
  set Bs := hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)
  have hcond_bd := abs_cond_inter_sub_mul_le_of_mul hAm hA0
    (ProbabilityTheory.abs_measureReal_inter_sub_mul_le_phiMixingCoeff
      (μ := μ) (hpast_A.inter hpast_Bs) hB_fut')
  have hblock : (μ[|A]).real Bs ≤ (pSub + φn) ^ (k - 1) :=
    (measureReal_mono (hittingTimeGtReal_sub_two_mul_past hn1 hkf w).1
      (measure_ne_top (μ[|A]) _)).trans
      (cond_measureReal_hittingTimeGtReal_block_shift_le_phi hstat hn1 w hA0 h2nf k hk1)
  exact hcond_bd.trans ((mul_le_mul_of_nonneg_left hblock
    (ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ n)).trans_eq (by ring))

private lemma prop_prfat_a_triangle {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) (s : ℕ) {r : ℝ} (hr : 0 ≤ r) {W_small W_large : ℝ}
    (hW_small : r < ((2 * n : ℕ) : ℝ) →
      ν.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) (s : ℝ) ∩
        (TauCeti.Probability.shift α)^[s] ⁻¹'
          (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) r)ᶜ) +
        ν.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) (s : ℝ)) *
          μ.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) r)ᶜ ≤ W_small)
    (hW_large : ((2 * n : ℕ) : ℝ) ≤ r →
      ν.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) (s : ℝ) ∩
        (TauCeti.Probability.shift α)^[s] ⁻¹'
          (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) ((2 * n : ℕ) : ℝ))ᶜ) +
        |ν.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) (s : ℝ) ∩
            (TauCeti.Probability.shift α)^[s + 2 * n] ⁻¹'
              hittingTimeGtReal (SymbolicDynamics.wordCylinder w) (r - ((2 * n : ℕ) : ℝ))) -
          ν.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) (s : ℝ)) *
            μ.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w)
              (r - ((2 * n : ℕ) : ℝ)))| +
        ν.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) (s : ℝ)) *
          ((2 * n : ℕ) : ℝ) * μ.real (SymbolicDynamics.wordCylinder w) ≤ W_large) :
    let A := SymbolicDynamics.wordCylinder w
    |ν.real (hittingTimeGtReal A ((s : ℝ) + r)) -
      ν.real (hittingTimeGtReal A (s : ℝ)) * μ.real (hittingTimeGtReal A r)| ≤
      max W_small W_large := by
  intro A
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have heq := hittingTimeGtReal_add_real_eq A s hr
  set Bs := hittingTimeGtReal A (s : ℝ)
  set Br := (TauCeti.Probability.shift α)^[s] ⁻¹' hittingTimeGtReal A r
  have hBr_meas : MeasurableSet Br := (measurableSet_hittingTimeGtReal hAm r).preimage
    (TauCeti.Probability.measurable_shift_iterate s)
  have hBs_meas : MeasurableSet Bs := measurableSet_hittingTimeGtReal hAm (s : ℝ)
  rcases lt_or_ge r ((2 * n : ℕ) : ℝ) with hr_lt | hr_ge
  · have hpart1 : |ν.real (Bs ∩ Br) - ν.real Bs| ≤ ν.real (Bs ∩ Brᶜ) := by
      have hsdiff : Bs \ (Bs ∩ Br) = Bs ∩ Brᶜ := by
        ext y; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (measureReal_mono Set.inter_subset_left
          (measure_ne_top ν Bs))), ← measureReal_sdiff Set.inter_subset_left
        (hBs_meas.inter hBr_meas) (measure_ne_top ν Bs), hsdiff]
    have hpart2 : ν.real Bs * |1 - μ.real (hittingTimeGtReal A r)| =
        ν.real Bs * μ.real (hittingTimeGtReal A r)ᶜ := by
      rw [abs_of_nonneg (sub_nonneg.mpr
          ((measureReal_mono (Set.subset_univ _)).trans_eq (probReal_univ (μ := μ)))),
        probReal_compl_eq_one_sub (measurableSet_hittingTimeGtReal hAm r)]
    have htri := (abs_add_le (ν.real (Bs ∩ Br) - ν.real Bs)
        (ν.real Bs * (1 - μ.real (hittingTimeGtReal A r)))).trans
      (add_le_add le_rfl (by rw [abs_mul, abs_of_nonneg measureReal_nonneg]))
    rw [show (ν.real (Bs ∩ Br) - ν.real Bs) + ν.real Bs * (1 - μ.real (hittingTimeGtReal A r)) =
      ν.real (Bs ∩ Br) - ν.real Bs * μ.real (hittingTimeGtReal A r) by ring] at htri
    rw [heq]; linarith [show ν.real (Bs ∩ Brᶜ) + ν.real Bs * μ.real (hittingTimeGtReal A r)ᶜ ≤
      W_small from hW_small hr_lt, le_max_left W_small W_large]
  · set B_fut := (TauCeti.Probability.shift α)^[s + 2 * n] ⁻¹'
      hittingTimeGtReal A (r - ((2 * n : ℕ) : ℝ))
    have h1_sub : Bs ∩ Br ⊆ Bs ∩ B_fut := by
      rintro y ⟨hy1, hy2⟩; refine ⟨hy1, ?_⟩
      simp only [Br, B_fut, Set.mem_preimage, hittingTimeGtReal_eq] at hy2 ⊢
      rw [floor_sub_natCast hr_ge]
      rw [Set.mem_ofPred_eq, ProbabilityTheory.hittingTime_gt_iff] at hy2 ⊢
      intro j hj1 hjfl
      rw [show s + 2 * n = 2 * n + s by omega, Function.iterate_add_apply,
        ← Function.iterate_add_apply, Nat.add_comm j (2 * n)]
      exact hy2 (2 * n + j) (by omega) (by omega)
    have h1_diff : (Bs ∩ B_fut) \ (Bs ∩ Br) ⊆ Bs ∩ ((TauCeti.Probability.shift α)^[s] ⁻¹'
        (hittingTimeGtReal A ((2 * n : ℕ) : ℝ))ᶜ) := by
      rintro y ⟨⟨hy_s, hy_fut⟩, hnot⟩; refine ⟨hy_s, fun hy_2n ↦ hnot ⟨hy_s, ?_⟩⟩
      simp only [Br, B_fut, Set.mem_preimage, hittingTimeGtReal_eq] at hy_2n hy_fut ⊢
      rw [Nat.floor_natCast] at hy_2n; rw [floor_sub_natCast hr_ge] at hy_fut
      rw [Set.mem_ofPred_eq, ProbabilityTheory.hittingTime_gt_iff] at hy_2n hy_fut ⊢
      intro j hj1 hjr
      rcases le_or_gt j (2 * n) with hj2n | h2nj
      · exact hy_2n j hj1 hj2n
      · have hmem := hy_fut (j - 2 * n) (by omega) (by omega)
        rwa [← Function.iterate_add_apply, show j - 2 * n + (s + 2 * n) = j + s by omega,
          Function.iterate_add_apply] at hmem
    have hterm1 : |ν.real (Bs ∩ Br) - ν.real (Bs ∩ B_fut)| ≤ ν.real (Bs ∩
        ((TauCeti.Probability.shift α)^[s] ⁻¹' (hittingTimeGtReal A ((2 * n : ℕ) : ℝ))ᶜ)) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
          (measureReal_mono h1_sub (measure_ne_top ν (Bs ∩ B_fut)))),
        ← measureReal_sdiff h1_sub (hBs_meas.inter hBr_meas) (measure_ne_top ν (Bs ∩ B_fut))]
      exact measureReal_mono h1_diff (measure_ne_top ν _)
    have hterm3 : ν.real Bs * |μ.real (hittingTimeGtReal A (r - ((2 * n : ℕ) : ℝ))) -
          μ.real (hittingTimeGtReal A r)| ≤ ν.real Bs * ((2 * n : ℕ) : ℝ) * μ.real A := by
      have hsub_le := measureReal_hittingTimeGtReal_sub_le hstat hAm (r - ((2 * n : ℕ) : ℝ)) r
      have hfl_eq : ((Nat.floor r - Nat.floor (r - ((2 * n : ℕ) : ℝ)) : ℕ) : ℝ) =
          ((2 * n : ℕ) : ℝ) := by
        rw [floor_sub_natCast hr_ge]; have := Nat.le_floor hr_ge; congr 1; omega
      rw [hfl_eq] at hsub_le
      rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_hittingTimeGtReal_antitone μ A
        (sub_le_self r (Nat.cast_nonneg (2 * n)))))]
      exact (mul_le_mul_of_nonneg_left hsub_le measureReal_nonneg).trans_eq (by ring)
    have htri := (abs_add_le ((ν.real (Bs ∩ Br) - ν.real (Bs ∩ B_fut)) + (ν.real (Bs ∩ B_fut) -
          ν.real Bs * μ.real (hittingTimeGtReal A (r - ((2 * n : ℕ) : ℝ)))))
        (ν.real Bs * (μ.real (hittingTimeGtReal A (r - ((2 * n : ℕ) : ℝ))) -
          μ.real (hittingTimeGtReal A r)))).trans
      (add_le_add (abs_add_le _ _) (by rw [abs_mul, abs_of_nonneg measureReal_nonneg]))
    rw [show (ν.real (Bs ∩ Br) - ν.real (Bs ∩ B_fut)) +
        (ν.real (Bs ∩ B_fut) - ν.real Bs * μ.real (hittingTimeGtReal A (r - ((2 * n : ℕ) : ℝ)))) +
        ν.real Bs * (μ.real (hittingTimeGtReal A (r - ((2 * n : ℕ) : ℝ))) -
          μ.real (hittingTimeGtReal A r)) =
      ν.real (Bs ∩ Br) - ν.real Bs * μ.real (hittingTimeGtReal A r) by ring] at htri
    rw [heq]; linarith [hW_large hr_ge, le_max_right W_small W_large]

private lemma prop_prfat_a_reduce {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ ν : Measure (ℕ → α)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n k : ℕ} (w : Fin n → α) {r : ℝ} (hr : 0 ≤ r) {c P δ ε_mix : ℝ} (B : ℝ)
    (hc0 : 0 ≤ c) (hP0 : 0 ≤ P) (hε0 : 0 ≤ ε_mix)
    (hP_bd : ν.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) ((k *
      kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) : ℕ) : ℝ)) ≤ P)
    (h_inter : ∀ E : Set (ℕ → α),
      MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
        (k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))] E →
      ν.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) ((k *
        kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) : ℕ) : ℝ) ∩ E) ≤
        c * P * (μ.real E + δ))
    (h_mix : ∀ B_fut : Set (ℕ → α),
      MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
        (k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) + 2 * n)] B_fut →
      |ν.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) ((k *
        kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) : ℕ) : ℝ) ∩ B_fut) -
        ν.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) ((k *
          kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) : ℕ) : ℝ)) * μ.real B_fut| ≤
        P * ε_mix)
    (h_err : c * (((2 * n : ℕ) : ℝ) * μ.real (SymbolicDynamics.wordCylinder w) + δ) +
        ε_mix + ((2 * n : ℕ) : ℝ) * μ.real (SymbolicDynamics.wordCylinder w) ≤ B) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    |ν.real (hittingTimeGtReal A ((k * fNat : ℕ) + r)) -
      ν.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) * μ.real (hittingTimeGtReal A r)| ≤
      P * B := by
  intro A fNat
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hcP : 0 ≤ c * P := mul_nonneg hc0 hP0
  have hB_le := mul_le_mul_of_nonneg_left h_err hP0
  have hpre (m : ℕ) {S : Set (ℕ → α)} (hSm : MeasurableSet S) :
      μ.real ((TauCeti.Probability.shift α)^[m] ⁻¹' S) = μ.real S :=
    (measurePreserving_shift_iterate_of_isStationaryProcess hstat m).measureReal_preimage
      hSm.nullMeasurableSet
  have hW_small : r < ((2 * n : ℕ) : ℝ) →
      ν.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ) ∩
        (TauCeti.Probability.shift α)^[k * fNat] ⁻¹' (hittingTimeGtReal A r)ᶜ) +
        ν.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) *
          μ.real (hittingTimeGtReal A r)ᶜ ≤ P * B := by
    intro hr_lt
    have hlem := h_inter ((TauCeti.Probability.shift α)^[k * fNat] ⁻¹' (hittingTimeGtReal A r)ᶜ)
      (ProbabilityTheory.measurableSet_processFutureSigma_preimage_shift (k * fNat)
        (measurableSet_hittingTimeGtReal hAm r).compl)
    rw [hpre _ (measurableSet_hittingTimeGtReal hAm r).compl] at hlem
    have hC_le := compl_hittingTimeGtReal_lt_le hstat hAm hr hr_lt
    linarith [mul_le_mul_of_nonneg_left (add_le_add hC_le (le_refl δ)) hcP,
      mul_le_mul hP_bd hC_le measureReal_nonneg hP0, mul_nonneg hP0 hε0, hB_le]
  have hW_large : ((2 * n : ℕ) : ℝ) ≤ r →
      ν.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ) ∩
        (TauCeti.Probability.shift α)^[k * fNat] ⁻¹'
          (hittingTimeGtReal A ((2 * n : ℕ) : ℝ))ᶜ) +
        |ν.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ) ∩
            (TauCeti.Probability.shift α)^[k * fNat + 2 * n] ⁻¹'
              hittingTimeGtReal A (r - ((2 * n : ℕ) : ℝ))) -
          ν.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) *
            μ.real (hittingTimeGtReal A (r - ((2 * n : ℕ) : ℝ)))| +
        ν.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) *
          ((2 * n : ℕ) : ℝ) * μ.real A ≤ P * B := by
    intro _
    have hlem := h_inter ((TauCeti.Probability.shift α)^[k * fNat] ⁻¹'
        (hittingTimeGtReal A ((2 * n : ℕ) : ℝ))ᶜ)
      (ProbabilityTheory.measurableSet_processFutureSigma_preimage_shift (k * fNat)
        (measurableSet_hittingTimeGtReal hAm _).compl)
    rw [hpre _ (measurableSet_hittingTimeGtReal hAm _).compl] at hlem
    have hC2n_le := two_mul_nat_measureReal_hittingTimeGtReal_compl hstat hAm (2 * n)
    have hmix := h_mix ((TauCeti.Probability.shift α)^[k * fNat + 2 * n] ⁻¹'
        hittingTimeGtReal A (r - ((2 * n : ℕ) : ℝ)))
      (ProbabilityTheory.measurableSet_processFutureSigma_preimage_shift (k * fNat + 2 * n)
        (measurableSet_hittingTimeGtReal hAm _))
    rw [hpre _ (measurableSet_hittingTimeGtReal hAm _)] at hmix
    have h3 : ν.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) *
          ((2 * n : ℕ) : ℝ) * μ.real A ≤ P * (((2 * n : ℕ) : ℝ) * μ.real A) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hP_bd (by positivity)
    linarith [mul_le_mul_of_nonneg_left (add_le_add hC2n_le (le_refl δ)) hcP, hB_le]
  simpa [max_self] using prop_prfat_a_triangle hstat w (k * fNat) hr hW_small hW_large

private lemma psi_inter_le {a c P e x : ℝ} (hP : 0 ≤ P) (he : 0 ≤ e) (hac : a + 1 ≤ c)
    (hx : x ≤ (a + 1) * P * e) : x ≤ c * P * (e + 0) := by
  rw [add_zero]; exact hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hac hP) he)

private lemma prop_prfat_a_phi_meas {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) (B : ℝ)
    (h_err : 4 * ((n : ℝ) * μ.real (SymbolicDynamics.wordCylinder w)) +
      2 * ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n ≤ B) :
    |μ.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w)
        ((k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) : ℕ) + r)) -
      μ.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w)
        ((k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) : ℕ) : ℝ)) *
        μ.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) r)| ≤
      (μ.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w)
        ((kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) - 2 * n : ℕ) : ℝ)) +
        ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n) ^ k * B := by
  set A := SymbolicDynamics.wordCylinder w
  set fNat := kacHalfScaleNat μ A
  set φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
  set pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
  have hkf := two_mul_le_mul_kacHalfScaleNat w h2nf hk1
  have hφ_nn := ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ n
  have hP_nn : 0 ≤ (pSub + φn) ^ k := pow_nonneg (add_nonneg measureReal_nonneg hφ_nn) _
  have h2nA : ((2 * n : ℕ) : ℝ) * μ.real A = 2 * ((n : ℝ) * μ.real A) := by push_cast; ring
  exact prop_prfat_a_reduce (ν := μ) hstat w hr B zero_le_one hP_nn hφ_nn
    ((measureReal_mono (hittingTimeGtReal_sub_two_mul_past hn1 hkf w).1).trans
      (measureReal_hittingTimeGtReal_block_shift_le_phi hstat hn1 w h2nf k))
    (fun E hE ↦ by
      simpa [one_mul] using
        measureReal_hittingTimeGtReal_block_inter_le_phi hstat hn1 w h2nf hk1 hE)
    (fun B_fut hB ↦ abs_measureReal_block_sub_mul_phi_aux hstat hn1 w h2nf hk1 hB)
    (by rw [h2nA]; linarith)

private lemma prop_prfat_a_phi_cond {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) (B : ℝ)
    (h_err : 4 * ((n : ℝ) * μ.real (SymbolicDynamics.wordCylinder w)) +
      2 * ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n ≤ B) :
    |(μ[|SymbolicDynamics.wordCylinder w]).real
        (hittingTimeGtReal (SymbolicDynamics.wordCylinder w)
          ((k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) : ℕ) + r)) -
      (μ[|SymbolicDynamics.wordCylinder w]).real
        (hittingTimeGtReal (SymbolicDynamics.wordCylinder w)
          ((k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) : ℕ) : ℝ)) *
        μ.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) r)| ≤
      (μ.real (hittingTimeGtReal (SymbolicDynamics.wordCylinder w)
        ((kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) - 2 * n : ℕ) : ℝ)) +
        ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n) ^ (k - 1) * B := by
  set A := SymbolicDynamics.wordCylinder w
  set fNat := kacHalfScaleNat μ A
  set φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
  set pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
  have hcond_prob := ProbabilityTheory.cond_isProbabilityMeasure hA0
  have hkf := two_mul_le_mul_kacHalfScaleNat w h2nf hk1
  have hφ_nn := ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ n
  have hP_nn : 0 ≤ (pSub + φn) ^ (k - 1) := pow_nonneg (add_nonneg measureReal_nonneg hφ_nn) _
  have h2nA : ((2 * n : ℕ) : ℝ) * μ.real A = 2 * ((n : ℝ) * μ.real A) := by push_cast; ring
  exact prop_prfat_a_reduce (ν := μ[|A]) hstat w hr B zero_le_one hP_nn hφ_nn
    ((measureReal_mono (hittingTimeGtReal_sub_two_mul_past hn1 hkf w).1
      (measure_ne_top (μ[|A]) _)).trans
      (cond_measureReal_hittingTimeGtReal_block_shift_le_phi hstat hn1 w hA0 h2nf k hk1))
    (fun E hE ↦ by simpa [one_mul] using
      cond_measureReal_hittingTimeGtReal_block_inter_le_phi hstat hn1 w hA0 h2nf hk1 hE)
    (fun B_fut hB ↦ abs_cond_block_sub_mul_phi_aux hstat hn1 w hA0 h2nf hk1 hB)
    (by rw [h2nA]; linarith)

/-- **Block factorization (`Proposition \ref{prfat}`(a)-1)**:
under stationary $\psi$-mixing with `n ≥ psiThreshold μ` and `2 * n ≤ fNat`, for `k ≥ 1` and
`0 ≤ r`,
`|μ.real (T_A > k * fNat + r) - μ.real (T_A > k * fNat) * μ.real (T_A > r)| ≤
  2 * (psiMixingConst μ + 1) * (ψ(n) + 1)^(k - 1) * μ.real (T_A > fNat - 2n)^k * psiError μ w`.
-/
theorem abs_measureReal_hittingTimeGtReal_add_sub_mul_le_psi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let ψn := (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |μ.real (hittingTimeGtReal A ((k * fNat : ℕ) + r)) -
      μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) * μ.real (hittingTimeGtReal A r)| ≤
      2 * (psiMixingConst μ + 1) * (ψn + 1) ^ (k - 1) * pSub ^ k * psiError μ w := by
  intro A fNat ψn pSub
  obtain ⟨hn1, _, hψ_M, hkf⟩ := psiThreshold_block_setup hψ hn w h2nf hk1
  have hP_nn : 0 ≤ (ψn + 1) ^ (k - 1) * pSub ^ k :=
    mul_nonneg (pow_nonneg (add_nonneg ENNReal.toReal_nonneg zero_le_one) _)
      (pow_nonneg measureReal_nonneg _)
  have hred := prop_prfat_a_reduce (ν := μ) hstat w hr (2 * (psiMixingConst μ + 1) * psiError μ w)
    (psiMixingConst_pos μ).le hP_nn ENNReal.toReal_nonneg
    ((measureReal_mono (hittingTimeGtReal_sub_two_mul_past hn1 hkf w).1).trans
      (measureReal_hittingTimeGtReal_block_shift_le_psi hstat hψ hn w h2nf k))
    (fun E hE ↦ by
      have hlem := measureReal_hittingTimeGtReal_block_inter_le_psi hstat hψ hn w h2nf hk1 hE
      dsimp only at hlem; rw [mul_pow, pow_eq_mul_pow_pred hk1 (r := ψn + 1)] at hlem
      exact psi_inter_le hP_nn measureReal_nonneg hψ_M (hlem.trans_eq (by ring)))
    (fun B_fut hB ↦ by
      simpa [mul_assoc] using abs_measureReal_block_sub_mul_psi_aux hstat hψ hn w h2nf hk1 hB)
    (psiError_block_err_le hstat w)
  exact hred.trans_eq (by ring)

/-- **Block factorization (`Proposition \ref{prfat}`(a)-2, general incomplete grammar)**:
under stationary mixing with `n ≥ 1` and `2 * n ≤ fNat`, for `k ≥ 1`, `0 ≤ r`, and nonempty
`escapingReturnSet μ A`,
`|μ.real (T_A > k * fNat + r) - μ.real (T_A > k * fNat) * μ.real (T_A > r)| ≤
  (μ.real (T_A > fNat - 2n) + φ(n))^k * (4 * phiError μ w + 2 * φ(n))`. -/
theorem abs_measureReal_hittingTimeGtReal_add_sub_mul_le_phi_repaired {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |μ.real (hittingTimeGtReal A ((k * fNat : ℕ) + r)) -
      μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) * μ.real (hittingTimeGtReal A r)| ≤
      (pSub + φn) ^ k * (4 * phiError μ w + 2 * φn) :=
  prop_prfat_a_phi_meas hstat hn1 w h2nf hk1 hr _
    (by linarith [nat_mul_measureReal_le_phiError hstat w hne])

/-- **Block factorization (`Proposition \ref{prfat}`(a)-2 with constant `4`)**:
when `secondOrderReturnTime μ A ≤ n + 1` (e.g. under complete grammar),
`|μ.real (T_A > k * fNat + r) - μ.real (T_A > k * fNat) * μ.real (T_A > r)| ≤
  4 * (μ.real (T_A > fNat - 2n) + φ(n))^k * phiError μ w`. -/
theorem abs_measureReal_hittingTimeGtReal_add_sub_mul_le_phi {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty)
    (hnA_le : secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) ≤ n + 1)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |μ.real (hittingTimeGtReal A ((k * fNat : ℕ) + r)) -
      μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) * μ.real (hittingTimeGtReal A r)| ≤
      4 * (pSub + φn) ^ k * phiError μ w :=
  (prop_prfat_a_phi_meas hstat hn1 w h2nf hk1 hr (4 * phiError μ w) (by
    linarith [nat_mul_measureReal_add_phi_le_phiError hstat w hne hnA_le,
      ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ n])).trans_eq (by ring)

/-- **Conditional block factorization (`Proposition \ref{prfat}`(a)-3)**:
under stationary $\psi$-mixing with `n ≥ psiThreshold μ`, `μ A ≠ 0`, and `2 * n ≤ fNat`,
for `k ≥ 1` and `0 ≤ r`,
`|(μ[|A]).real (T_A > k * fNat + r) - (μ[|A]).real (T_A > k * fNat) * μ.real (T_A > r)| ≤
  2 * (psiMixingConst μ + 1) * ((ψ(n) + 1) * μ.real (T_A > fNat - 2n))^(k - 1) * psiError μ w`. -/
theorem abs_cond_hittingTimeGtReal_add_sub_mul_le_psi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let ψn := (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |(μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) + r)) -
      (μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) * μ.real (hittingTimeGtReal A r)| ≤
      2 * (psiMixingConst μ + 1) * ((ψn + 1) * pSub) ^ (k - 1) * psiError μ w := by
  intro A fNat ψn pSub
  have hcond_prob := ProbabilityTheory.cond_isProbabilityMeasure hA0
  obtain ⟨hn1, _, hψ_M, hkf⟩ := psiThreshold_block_setup hψ hn w h2nf hk1
  have hP_nn : 0 ≤ (ψn + 1) ^ (k - 1) * pSub ^ (k - 1) :=
    mul_nonneg (pow_nonneg (add_nonneg ENNReal.toReal_nonneg zero_le_one) _)
      (pow_nonneg measureReal_nonneg _)
  have hred := prop_prfat_a_reduce (ν := μ[|A]) hstat w hr
    (2 * (psiMixingConst μ + 1) * psiError μ w) (psiMixingConst_pos μ).le hP_nn
    ENNReal.toReal_nonneg
    ((measureReal_mono (hittingTimeGtReal_sub_two_mul_past hn1 hkf w).1
      (measure_ne_top (μ[|A]) _)).trans
      (cond_measureReal_hittingTimeGtReal_block_shift_le_psi hstat hψ hn w hA0 h2nf k hk1))
    (fun E hE ↦ by
      have hlem := cond_measureReal_hittingTimeGtReal_block_inter_le_psi
        hstat hψ hn w hA0 h2nf hk1 hE
      dsimp only at hlem; rw [pow_eq_mul_pow_pred hk1 (r := ψn + 1)] at hlem
      exact psi_inter_le hP_nn measureReal_nonneg hψ_M (hlem.trans_eq (by ring)))
    (fun B_fut hB ↦ by
      simpa [mul_assoc] using abs_cond_block_sub_mul_psi_aux hstat hψ hn w hA0 h2nf hk1 hB)
    (psiError_block_err_le hstat w)
  exact hred.trans_eq (by rw [mul_pow]; ring)

/-- **Conditional block factorization (`Proposition \ref{prfat}`(a)-3, $\phi$-mixing general)**:
under stationary mixing with `n ≥ 1`, `μ A ≠ 0`, `escapingReturnSet μ A` nonempty, and
`2 * n ≤ fNat`, for `k ≥ 1` and `0 ≤ r`,
`|(μ[|A]).real (T_A > k * fNat + r) - (μ[|A]).real (T_A > k * fNat) * μ.real (T_A > r)| ≤
  (μ.real (T_A > fNat - 2n) + φ(n))^(k - 1) * (4 * phiError μ w + 2 * φ(n))`. -/
theorem abs_cond_hittingTimeGtReal_add_sub_mul_le_phi_repaired {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |(μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) + r)) -
      (μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) * μ.real (hittingTimeGtReal A r)| ≤
      (pSub + φn) ^ (k - 1) * (4 * phiError μ w + 2 * φn) :=
  prop_prfat_a_phi_cond hstat hn1 w hA0 h2nf hk1 hr _
    (by linarith [nat_mul_measureReal_le_phiError hstat w hne])

/-- **Conditional block factorization (`Proposition \ref{prfat}`(a)-3, $\phi$-mixing with `4`)**:
when `secondOrderReturnTime μ A ≤ n + 1` (e.g. under complete grammar),
`|(μ[|A]).real (T_A > k * fNat + r) - (μ[|A]).real (T_A > k * fNat) * μ.real (T_A > r)| ≤
  4 * (μ.real (T_A > fNat - 2n) + φ(n))^(k - 1) * phiError μ w`. -/
theorem abs_cond_hittingTimeGtReal_add_sub_mul_le_phi {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (hne : (escapingReturnSet μ (SymbolicDynamics.wordCylinder w)).Nonempty)
    (hnA_le : secondOrderReturnTime μ (SymbolicDynamics.wordCylinder w) ≤ n + 1)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
    let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
    |(μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) + r)) -
      (μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ)) * μ.real (hittingTimeGtReal A r)| ≤
      4 * (pSub + φn) ^ (k - 1) * phiError μ w :=
  (prop_prfat_a_phi_cond hstat hn1 w hA0 h2nf hk1 hr (4 * phiError μ w) (by
    linarith [nat_mul_measureReal_add_phi_le_phiError hstat w hne hnA_le,
      ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ n])).trans_eq (by ring)

end PropositionPrfatA

end Papers.arxiv_2101_12381

end
