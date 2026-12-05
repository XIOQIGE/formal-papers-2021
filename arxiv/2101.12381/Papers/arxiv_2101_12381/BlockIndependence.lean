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

public import Papers.arxiv_2101_12381.SurvivalApproximation
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Kac Half-Scale, Reversibility, and Block Independence Estimates

Formalization in Lean with standard axioms of the Section 4.1 Kac half-scale estimates,
reversibility identity (`Lemma \ref{Est}`), and block-independence inequalities
(`Lemma \ref{lemfat}`, including conditional $\phi$-mixing) from Abadi–de Amorim–Gallo
(`arXiv:2101.12381v1`), together with a Bernoulli($3/4$) small-scale counterexample when
`2 * n ≤ f_A` is omitted.

## Main declarations

- **Time-scale and shift helpers**: `kacHalfScale`, `kacHalfScaleNat`, `kacHalfScale_nonneg`,
  `kacHalfScale_mul_measureReal`, `kacHalfScaleNat_mul_le`, `two_mul_le_kacHalfScaleNat_of_le`,
  `half_le_measureReal_hittingTimeGtReal_kacHalfScaleNat`,
  `half_le_measureReal_hittingTimeGtReal_kacHalfScaleNat_sub`,
  `measurableSet_processPastSigma_hittingTimeGtReal_nat`, `hittingTime_eq_succ_eq`,
  `psiThreshold_block_setup`.
- **Block independence (`Lemma \ref{lemfat}`)**:
  `measureReal_hittingTimeGtReal_block_inter_le_psi`,
  `measureReal_hittingTimeGtReal_block_inter_le_phi`,
  `cond_measureReal_hittingTimeGtReal_block_inter_le_psi`, and
  `cond_measureReal_hittingTimeGtReal_block_inter_le_phi`.
- **Small-scale erratum witness**: `erratum4_lemfat_small_scale_counterexample`.

## Source correspondence

- `Lemma \ref{Est}`: `hittingTime_eq_succ_eq`.
- `Lemma \ref{lemfat}`: `measureReal_hittingTimeGtReal_block_inter_le_psi`,
  `measureReal_hittingTimeGtReal_block_inter_le_phi`,
  `cond_measureReal_hittingTimeGtReal_block_inter_le_psi`, and
  `cond_measureReal_hittingTimeGtReal_block_inter_le_phi`.

## Formalization notes

In `arXiv:2101.12381v1`, `Lemma \ref{lemfat}` omits the guard `2 * n ≤ f_A = (2 * μ.real A)⁻¹`
and treats `f_A` as an integer step. When `f_A < 1` (`⌊f_A⌋ = 0`), `lemfat(c)` fails for i.i.d.
Bernoulli($3/4$) at `n = 2`, `w = ![true, true]`, and `B = {y | y 1 = true}`
(`erratum4_lemfat_small_scale_counterexample`). Here `Lemma \ref{lemfat}` is proved at integer
scale `fNat := ⌊(2 * μ.real A)⁻¹⌋` under `2 * n ≤ fNat`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace Papers.arxiv_2101_12381

/-! ### Kac half-scale and discrete shift identities -/

section KacScaleHelpers

/-- Real-valued Kac half-scale `f_A = (2 * μ.real A)⁻¹` for a set `A`. -/
@[expose] def kacHalfScale {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α))
    (A : Set (ℕ → α)) : ℝ :=
  (2 * μ.real A)⁻¹

/-- Definitional unfolding of `kacHalfScale`. -/
lemma kacHalfScale_def {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α))
    (A : Set (ℕ → α)) : kacHalfScale μ A = (2 * μ.real A)⁻¹ := rfl

/-- Integer Kac half-scale `⌊(2 * μ.real A)⁻¹⌋` used for discrete block shifts. -/
@[expose] def kacHalfScaleNat {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α))
    (A : Set (ℕ → α)) : ℕ :=
  Nat.floor (kacHalfScale μ A)

/-- Definitional unfolding of `kacHalfScaleNat`. -/
lemma kacHalfScaleNat_def {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α))
    (A : Set (ℕ → α)) : kacHalfScaleNat μ A = Nat.floor (kacHalfScale μ A) := rfl

/-- Nonnegativity of `kacHalfScale`. -/
lemma kacHalfScale_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure (ℕ → α))
    (A : Set (ℕ → α)) : 0 ≤ kacHalfScale μ A := by
  rw [kacHalfScale_def]; positivity

/-- Identity `kacHalfScale μ A * μ.real A = 1 / 2` whenever `μ.real A ≠ 0`. -/
lemma kacHalfScale_mul_measureReal {α : Type*} [MeasurableSpace α] {μ : Measure (ℕ → α)}
    {A : Set (ℕ → α)} (hA : μ.real A ≠ 0) : kacHalfScale μ A * μ.real A = 1 / 2 := by
  rw [kacHalfScale_def]; field_simp

/-- Bound `(kacHalfScaleNat μ A : ℝ) * μ.real A ≤ 1 / 2`. -/
lemma kacHalfScaleNat_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure (ℕ → α)}
    {A : Set (ℕ → α)} (hApos : 0 < μ.real A) :
    (kacHalfScaleNat μ A : ℝ) * μ.real A ≤ 1 / 2 := by
  calc (kacHalfScaleNat μ A : ℝ) * μ.real A ≤ kacHalfScale μ A * μ.real A :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (kacHalfScale_nonneg μ A)) hApos.le
    _ = 1 / 2 := kacHalfScale_mul_measureReal hApos.ne'

/-- When `4 * n * μ.real A ≤ 1` and `0 < μ.real A`, `2 * n ≤ kacHalfScaleNat μ A`. -/
lemma two_mul_le_kacHalfScaleNat_of_le {α : Type*} [MeasurableSpace α] {μ : Measure (ℕ → α)}
    {A : Set (ℕ → α)} (hApos : 0 < μ.real A) {n : ℕ}
    (hle : 4 * (n : ℝ) * μ.real A ≤ 1) : 2 * n ≤ kacHalfScaleNat μ A := by
  rw [kacHalfScaleNat_def, kacHalfScale_def]
  refine Nat.le_floor ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp
  · rw [inv_eq_one_div, le_div_iff₀ (by positivity)]; nlinarith

/-- Lower bound `1 / 2 ≤ μ.real (hittingTimeGtReal A (kacHalfScaleNat μ A))`. -/
lemma half_le_measureReal_hittingTimeGtReal_kacHalfScaleNat {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A) (hApos : 0 < μ.real A) :
    1 / 2 ≤ μ.real (hittingTimeGtReal A (kacHalfScaleNat μ A : ℝ)) := by
  have h1 := abs_one_sub_measureReal_hittingTimeGtReal_le hstat hAm
    (Nat.cast_nonneg (kacHalfScaleNat μ A))
  rw [Nat.floor_natCast] at h1
  have h2 := kacHalfScaleNat_mul_le hApos
  have h3 := (abs_le.mp h1).2
  linarith

/-- Antitonicity gives `1 / 2 ≤ μ.real (hittingTimeGtReal A (kacHalfScaleNat μ A - 2 * n))`. -/
lemma half_le_measureReal_hittingTimeGtReal_kacHalfScaleNat_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A) (hApos : 0 < μ.real A) (n : ℕ) :
    1 / 2 ≤ μ.real (hittingTimeGtReal A ((kacHalfScaleNat μ A - 2 * n : ℕ) : ℝ)) :=
  (half_le_measureReal_hittingTimeGtReal_kacHalfScaleNat hstat hAm hApos).trans
    (measureReal_hittingTimeGtReal_antitone μ A (by exact_mod_cast Nat.sub_le _ _))

/-- Reversibility (`Lemma \ref{Est}`): `μ.real {T_A = m + 1} = μ.real (A ∩ {T_A > m})`. -/
theorem hittingTime_eq_succ_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A) (m : ℕ) :
    μ.real {y | ProbabilityTheory.hittingTime A y = ((m + 1 : ℕ) : ℕ∞)} =
      μ.real (A ∩ {y | (m : ℕ∞) < ProbabilityTheory.hittingTime A y}) :=
  ProbabilityTheory.measureReal_hittingTime_eq_succ_eq
    (measurePreserving_shift_of_isStationaryProcess hstat) hAm m

/-- Natural-number hitting event `hittingTimeGtReal A (k : ℝ)` is `processPastSigma (n - 1 + k)`-
measurable when `A = wordCylinder w` with `w : Fin n → α`. -/
lemma measurableSet_processPastSigma_hittingTimeGtReal_nat {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (w : Fin n → α) (k : ℕ) :
    MeasurableSet[ProbabilityTheory.processPastSigma (coordProcess α) (n - 1 + k)]
      (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) (k : ℝ)) := by
  have hm := measurableSet_processPastSigma_hittingTimeGtReal_wordCylinder w (k : ℝ)
  rwa [Nat.floor_natCast] at hm

/-- Splitting `hittingTimeGtReal A ((a + b : ℕ) : ℝ)` at discrete time `a`. -/
lemma hittingTimeGtReal_add_nat_eq {α : Type*} (A : Set (ℕ → α)) (a b : ℕ) :
    hittingTimeGtReal A ((a + b : ℕ) : ℝ) =
      hittingTimeGtReal A (a : ℝ) ∩
        (TauCeti.Probability.shift α)^[a] ⁻¹' hittingTimeGtReal A (b : ℝ) := by
  ext y
  simp only [hittingTimeGtReal_natCast, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    ProbabilityTheory.hittingTime_gt_iff]
  refine ⟨fun h ↦ ⟨fun j hj1 hja ↦ h j hj1 (by omega), fun j hj1 hjb ↦ ?_⟩,
    fun ⟨ha, hb⟩ j hj1 hjab ↦ ?_⟩
  · rw [← Function.iterate_add_apply, Nat.add_comm j a]; exact h (a + j) (by omega) (by omega)
  · rcases le_or_gt j a with hja | haj
    · exact ha j hj1 hja
    · have hmem := hb (j - a) (by omega) (by omega)
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel haj.le] at hmem

/-- Splitting `hittingTimeGtReal A ((a : ℝ) + r)` at integer time `a` for `0 ≤ r`. -/
lemma hittingTimeGtReal_add_real_eq {α : Type*} (A : Set (ℕ → α)) (a : ℕ) {r : ℝ}
    (hr : 0 ≤ r) :
    hittingTimeGtReal A ((a : ℝ) + r) =
      hittingTimeGtReal A (a : ℝ) ∩
        (TauCeti.Probability.shift α)^[a] ⁻¹' hittingTimeGtReal A r := by
  have hfl : Nat.floor ((a : ℝ) + r) = a + Nat.floor r := by
    rw [add_comm, Nat.floor_add_natCast hr, add_comm]
  ext y
  rw [hittingTimeGtReal_eq, hfl, ← hittingTimeGtReal_natCast A (a + Nat.floor r),
    hittingTimeGtReal_add_nat_eq A a (Nat.floor r), hittingTimeGtReal_natCast A a,
    hittingTimeGtReal_natCast A (Nat.floor r), hittingTimeGtReal_eq A r]

/-- Monotonicity and `processPastSigma (m - n)`-measurability of `T_A > m - 2n`. -/
lemma hittingTimeGtReal_sub_two_mul_past {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {n m : ℕ} (hn1 : 1 ≤ n) (h2nm : 2 * n ≤ m) (w : Fin n → α) :
    hittingTimeGtReal (SymbolicDynamics.wordCylinder w) (m : ℝ) ⊆
        hittingTimeGtReal (SymbolicDynamics.wordCylinder w) ((m - 2 * n : ℕ) : ℝ) ∧
      MeasurableSet[ProbabilityTheory.processPastSigma (coordProcess α) (m - n)]
        (hittingTimeGtReal (SymbolicDynamics.wordCylinder w) ((m - 2 * n : ℕ) : ℝ)) :=
  ⟨fun _ hy ↦ mem_hittingTimeGtReal_iff.mpr fun k hk ↦
      mem_hittingTimeGtReal_iff.mp hy k (hk.trans (by exact_mod_cast Nat.sub_le m (2 * n))),
   ProbabilityTheory.processPastSigma_mono (coordProcess α) (by omega) _
     (measurableSet_processPastSigma_hittingTimeGtReal_nat w (m - 2 * n))⟩

/-- Power decomposition `r ^ k = r * r ^ (k - 1)` for `1 ≤ k`. -/
lemma pow_eq_mul_pow_pred {r : ℝ} {k : ℕ} (hk1 : 1 ≤ k) : r ^ k = r * r ^ (k - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']

/-- Scaling `2 * n ≤ fNat` to `2 * n ≤ k * fNat` for `1 ≤ k`. -/
lemma two_mul_le_mul_kacHalfScaleNat {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {n k : ℕ} (w : Fin n → α)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w)) (hk1 : 1 ≤ k) :
    2 * n ≤ k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) :=
  h2nf.trans (by simpa only [one_mul] using Nat.mul_le_mul_right _ hk1)

/-- Common $\psi$-threshold block setup (`1 ≤ n`, finite `ψ(n)`, `ψ(n) + 1 ≤ M`, `2n ≤ kf`). -/
lemma psiThreshold_block_setup {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) :
    1 ≤ n ∧
      ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n < ⊤ ∧
      (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal + 1 ≤ psiMixingConst μ ∧
      2 * n ≤ k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w) := by
  have h2g := two_mul_psiMixingDelay_lt_psiThreshold hψ
  have hψ_lt := (psiMixingCoeff_lt_one_of_psiThreshold_le hψ hn).trans ENNReal.one_lt_top
  have hψ_M : (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal + 1 ≤
      psiMixingConst μ := by
    rw [psiMixingConst_def]
    have hdelay := ProbabilityTheory.psiMixingCoeff_antitone_on_pos (coordProcess α) μ
      (Nat.succ_pos _) (by omega : ProbabilityTheory.psiMixingDelay (coordProcess α) μ + 1 ≤ n)
    linarith [ENNReal.toReal_mono hψ.psiMixingCoeff_delay_succ_lt_top.ne hdelay]
  exact ⟨by omega, hψ_lt, hψ_M, two_mul_le_mul_kacHalfScaleNat w h2nf hk1⟩

private lemma cond_past_future_setup {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsFiniteMeasure μ] {n m : ℕ} (hn1 : 1 ≤ n) (h2nm : 2 * n ≤ m)
    (w : Fin n → α) (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0) {E B : Set (ℕ → α)}
    (hpast : MeasurableSet[ProbabilityTheory.processPastSigma (coordProcess α) (m - n)] E)
    (hfut : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α) m] B) :
    0 < μ.real (SymbolicDynamics.wordCylinder w) ∧
      MeasurableSet[ProbabilityTheory.processPastSigma (coordProcess α) (m - n)]
        (SymbolicDynamics.wordCylinder w ∩ E) ∧
      MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α) ((m - n) + n)] B := by
  refine ⟨ENNReal.toReal_pos hA0 (measure_ne_top μ _),
    (ProbabilityTheory.processPastSigma_mono (coordProcess α) (by omega) _
      (ProbabilityTheory.measurableSet_processPastSigma_wordCylinder w)).inter hpast, ?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

/-- Conditional $\psi$-mixing bound for `(μ[|A]).real (E ∩ B)`. -/
lemma cond_measureReal_inter_le_psi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    {n m : ℕ} (hn1 : 1 ≤ n) (h2nm : 2 * n ≤ m) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (hψ_lt : ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n < ⊤)
    {E B : Set (ℕ → α)}
    (hpast : MeasurableSet[ProbabilityTheory.processPastSigma (coordProcess α) (m - n)] E)
    (hfut : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α) m] B) :
    let A := SymbolicDynamics.wordCylinder w
    let ψn := (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal
    (μ[|A]).real (E ∩ B) ≤ (ψn + 1) * (μ[|A]).real E * μ.real B := by
  intro A ψn
  obtain ⟨hApos, hpast_AE, hfut'⟩ := cond_past_future_setup hn1 h2nm w hA0 hpast hfut
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hbd := ProbabilityTheory.measureReal_inter_le_psiMixingCoeff_mul hψ_lt hpast_AE hfut'
  rw [Set.inter_assoc, measureReal_inter_eq_mul_cond μ hAm hA0,
    measureReal_inter_eq_mul_cond μ hAm hA0 (B := E)] at hbd
  exact le_of_mul_le_mul_left (hbd.trans_eq (by ring)) hApos

/-- Conditional $\phi$-mixing bound for `(μ[|A]).real (E ∩ B)`. -/
lemma cond_measureReal_inter_le_phi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsFiniteMeasure μ]
    {n m : ℕ} (hn1 : 1 ≤ n) (h2nm : 2 * n ≤ m) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0) {E B : Set (ℕ → α)}
    (hpast : MeasurableSet[ProbabilityTheory.processPastSigma (coordProcess α) (m - n)] E)
    (hfut : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α) m] B) :
    let A := SymbolicDynamics.wordCylinder w
    let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
    (μ[|A]).real (E ∩ B) ≤ (μ[|A]).real E * (μ.real B + φn) := by
  intro A φn
  obtain ⟨hApos, hpast_AE, hfut'⟩ := cond_past_future_setup hn1 h2nm w hA0 hpast hfut
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hbd := ProbabilityTheory.abs_measureReal_inter_sub_mul_le_phiMixingCoeff
    (μ := μ) hpast_AE hfut'
  have h1 : μ.real ((A ∩ E) ∩ B) ≤ μ.real (A ∩ E) * (μ.real B + φn) := by
    linarith [(abs_le.mp hbd).2]
  rw [Set.inter_assoc, measureReal_inter_eq_mul_cond μ hAm hA0,
    measureReal_inter_eq_mul_cond μ hAm hA0 (B := E)] at h1
  exact le_of_mul_le_mul_left (h1.trans_eq (by ring)) hApos

private lemma hittingTimeGtReal_succ_block_step {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let E := hittingTimeGtReal A ((k * fNat - 2 * n : ℕ) : ℝ)
    let F := (TauCeti.Probability.shift α)^[k * fNat] ⁻¹'
      hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ)
    hittingTimeGtReal A (((k + 1) * fNat - 2 * n : ℕ) : ℝ) ⊆ E ∩ F ∧
      MeasurableSet[ProbabilityTheory.processPastSigma (coordProcess α) (k * fNat - n)] E ∧
      MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α) ((k * fNat - n) + n)] F ∧
      μ.real F = μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ)) := by
  intro A fNat E F
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hkf := two_mul_le_mul_kacHalfScaleNat w h2nf hk1
  have heq_split : hittingTimeGtReal A (((k + 1) * fNat - 2 * n : ℕ) : ℝ) =
      hittingTimeGtReal A ((k * fNat : ℕ) : ℝ) ∩ F := by
    rw [Nat.add_mul, one_mul, Nat.add_sub_assoc h2nf]
    exact hittingTimeGtReal_add_nat_eq A (k * fNat) (fNat - 2 * n)
  obtain ⟨hsub, hpast⟩ := hittingTimeGtReal_sub_two_mul_past hn1 hkf w
  have hF_meas : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
      ((k * fNat - n) + n)] F := by
    rw [Nat.sub_add_cancel (le_trans (by omega : n ≤ 2 * n) hkf)]
    exact ProbabilityTheory.measurableSet_processFutureSigma_preimage_shift (k * fNat)
      (measurableSet_hittingTimeGtReal hAm _)
  have hF_eq : μ.real F = μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ)) :=
    (measurePreserving_shift_iterate_of_isStationaryProcess hstat
      (k * fNat)).measureReal_preimage
      (measurableSet_hittingTimeGtReal hAm _).nullMeasurableSet
  exact ⟨heq_split ▸ Set.inter_subset_inter_left F hsub, hpast, hF_meas, hF_eq⟩

/-- Unconditional $\psi$-mixing block shift bound. -/
lemma measureReal_hittingTimeGtReal_block_shift_le_psi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w)) :
    ∀ k : ℕ,
      let A := SymbolicDynamics.wordCylinder w
      let fNat := kacHalfScaleNat μ A
      let ψn := (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal
      let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
      μ.real (hittingTimeGtReal A ((k * fNat - 2 * n : ℕ) : ℝ)) ≤
        (ψn + 1) ^ (k - 1) * pSub ^ k := by
  intro k; induction k with
  | zero => simp [hittingTimeGtReal_zero, probReal_univ]
  | succ k ih =>
    intro A fNat ψn pSub
    obtain ⟨hn1, hψ_lt, _, _⟩ := psiThreshold_block_setup hψ hn w h2nf le_rfl
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp; rfl
    · obtain ⟨hsub, hpast, hfut, hF_eq⟩ :=
        hittingTimeGtReal_succ_block_step hstat hn1 w h2nf hkpos
      have hψ_bd := ProbabilityTheory.measureReal_inter_le_psiMixingCoeff_mul hψ_lt hpast hfut
      rw [hF_eq] at hψ_bd
      have hψ_nn : 0 ≤ ψn := ENNReal.toReal_nonneg; have hpSub_nn : 0 ≤ pSub := measureReal_nonneg
      have hih : μ.real (hittingTimeGtReal A ((k * fNat - 2 * n : ℕ) : ℝ)) ≤
          (ψn + 1) ^ (k - 1) * pSub ^ k := ih
      refine (measureReal_mono hsub).trans (hψ_bd.trans ?_)
      calc (ψn + 1) * μ.real (hittingTimeGtReal A ((k * fNat - 2 * n : ℕ) : ℝ)) * pSub
          ≤ (ψn + 1) * ((ψn + 1) ^ (k - 1) * pSub ^ k) * pSub := by gcongr
        _ = (ψn + 1) ^ (k + 1 - 1) * pSub ^ (k + 1) := by
            rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ, pow_succ]; ring

/-- Unconditional $\phi$-mixing block shift bound. -/
lemma measureReal_hittingTimeGtReal_block_shift_le_phi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w)) :
    ∀ k : ℕ,
      let A := SymbolicDynamics.wordCylinder w
      let fNat := kacHalfScaleNat μ A
      let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
      let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
      μ.real (hittingTimeGtReal A ((k * fNat - 2 * n : ℕ) : ℝ)) ≤ (pSub + φn) ^ k := by
  intro k; induction k with
  | zero => simp [hittingTimeGtReal_zero, probReal_univ]
  | succ k ih =>
    intro A fNat φn pSub
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [zero_add, one_mul, pow_one]
      linarith [ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ n]
    · obtain ⟨hsub, hpast, hfut, hF_eq⟩ :=
        hittingTimeGtReal_succ_block_step hstat hn1 w h2nf hkpos
      have hinter_le := sub_le_iff_le_add'.mp (abs_le.mp
        (ProbabilityTheory.abs_measureReal_inter_sub_mul_le_phiMixingCoeff (μ := μ) hpast hfut)).2
      rw [hF_eq] at hinter_le
      have hφ_nn := ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ n
      have hpSub_nn : 0 ≤ pSub := measureReal_nonneg
      have hih : μ.real (hittingTimeGtReal A ((k * fNat - 2 * n : ℕ) : ℝ)) ≤ (pSub + φn) ^ k := ih
      refine (measureReal_mono hsub).trans (hinter_le.trans ?_)
      linarith [mul_le_mul_of_nonneg_right hih (show 0 ≤ pSub + φn by positivity),
        show (pSub + φn) ^ k * (pSub + φn) = (pSub + φn) ^ (k + 1) from (pow_succ _ _).symm]

/-- Conditional $\psi$-mixing block shift bound. -/
lemma cond_measureReal_hittingTimeGtReal_block_shift_le_psi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w)) :
    ∀ k : ℕ, 1 ≤ k →
      let A := SymbolicDynamics.wordCylinder w
      let fNat := kacHalfScaleNat μ A
      let ψn := (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal
      let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
      (μ[|A]).real (hittingTimeGtReal A ((k * fNat - 2 * n : ℕ) : ℝ)) ≤
        (ψn + 1) ^ (k - 1) * pSub ^ (k - 1) := by
  intro k hk1; have hcond_prob := ProbabilityTheory.cond_isProbabilityMeasure hA0
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro A _ _ _; simp only [one_mul, Nat.sub_self, pow_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  | succ k hk1 ih =>
    intro A fNat ψn pSub
    obtain ⟨hn1, hψ_lt, _, hkf⟩ := psiThreshold_block_setup hψ hn w h2nf hk1
    obtain ⟨hsub, hpast, hfut, hF_eq⟩ := hittingTimeGtReal_succ_block_step hstat hn1 w h2nf hk1
    rw [Nat.sub_add_cancel (le_trans (by omega : n ≤ 2 * n) hkf)] at hfut
    have hcond_eq := cond_measureReal_inter_le_psi hn1 hkf w hA0 hψ_lt hpast hfut
    dsimp only at hcond_eq; rw [hF_eq] at hcond_eq
    have hih := ih; dsimp only at hih
    have hψ_nn : 0 ≤ ψn := ENNReal.toReal_nonneg; have hpSub_nn : 0 ≤ pSub := measureReal_nonneg
    refine (measureReal_mono hsub (measure_ne_top (μ[|A]) _)).trans (hcond_eq.trans ?_)
    calc (ψn + 1) * (μ[|A]).real (hittingTimeGtReal A ((k * fNat - 2 * n : ℕ) : ℝ)) * pSub
        ≤ (ψn + 1) * ((ψn + 1) ^ (k - 1) * pSub ^ (k - 1)) * pSub := by gcongr
      _ = (ψn + 1) ^ (k + 1 - 1) * pSub ^ (k + 1 - 1) := by
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ, pow_succ]; ring

/-- Conditional $\phi$-mixing block shift bound. -/
lemma cond_measureReal_hittingTimeGtReal_block_shift_le_phi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w)) :
    ∀ k : ℕ, 1 ≤ k →
      let A := SymbolicDynamics.wordCylinder w
      let fNat := kacHalfScaleNat μ A
      let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
      let pSub := μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))
      (μ[|A]).real (hittingTimeGtReal A ((k * fNat - 2 * n : ℕ) : ℝ)) ≤
        (pSub + φn) ^ (k - 1) := by
  intro k hk1; have hcond_prob := ProbabilityTheory.cond_isProbabilityMeasure hA0
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro A _ _ _; simp only [one_mul, Nat.sub_self, pow_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  | succ k hk1 ih =>
    intro A fNat φn pSub
    have hkf := two_mul_le_mul_kacHalfScaleNat w h2nf hk1
    obtain ⟨hsub, hpast, hfut, hF_eq⟩ := hittingTimeGtReal_succ_block_step hstat hn1 w h2nf hk1
    rw [Nat.sub_add_cancel (le_trans (by omega : n ≤ 2 * n) hkf)] at hfut
    have hcond_eq := cond_measureReal_inter_le_phi hn1 hkf w hA0 hpast hfut
    dsimp only at hcond_eq; rw [hF_eq] at hcond_eq
    have hih := ih; dsimp only at hih
    have hφ_nn := ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ n
    have hpSub_nn : 0 ≤ pSub := measureReal_nonneg
    refine (measureReal_mono hsub (measure_ne_top (μ[|A]) _)).trans (hcond_eq.trans ?_)
    exact (mul_le_mul_of_nonneg_right hih (by positivity)).trans_eq
      (by rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ])

end KacScaleHelpers

/-! ### Block independence bounds (`Lemma \ref{lemfat}`) -/

section LemmaLemfat

/-- **Block independence under $\psi$-mixing (`Lemma \ref{lemfat}`(a))**:
`μ.real (T_A > k * fNat ∩ B) ≤ ((ψ(n) + 1) * μ.real (T_A > fNat - 2n))^k * μ.real B`. -/
theorem measureReal_hittingTimeGtReal_block_inter_le_psi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {B : Set (ℕ → α)}
    (hB : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
      (k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))] B) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let ψn := (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal
    μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ) ∩ B) ≤
      ((ψn + 1) * μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ))) ^ k * μ.real B := by
  intro A fNat ψn
  obtain ⟨hn1, hψ_lt, _, hkf⟩ := psiThreshold_block_setup hψ hn w h2nf hk1
  obtain ⟨hsub, hpast⟩ := hittingTimeGtReal_sub_two_mul_past hn1 hkf w
  have hB_fut : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
      ((k * fNat - n) + n)] B := by
    rwa [Nat.sub_add_cancel (le_trans (by omega : n ≤ 2 * n) hkf)]
  have hinter := (measureReal_mono (Set.inter_subset_inter_left B hsub)).trans
    (ProbabilityTheory.measureReal_inter_le_psiMixingCoeff_mul hψ_lt hpast hB_fut)
  have hblock := measureReal_hittingTimeGtReal_block_shift_le_psi hstat hψ hn w h2nf k
  dsimp only at hblock
  have hψ_nn : 0 ≤ ψn := ENNReal.toReal_nonneg; have hB_nn : 0 ≤ μ.real B := measureReal_nonneg
  have hmul : (ψn + 1) * μ.real (hittingTimeGtReal A ((k * fNat - 2 * n : ℕ) : ℝ)) * μ.real B ≤
      (ψn + 1) * ((ψn + 1) ^ (k - 1) *
        μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ)) ^ k) * μ.real B := by gcongr
  exact hinter.trans (hmul.trans_eq
    (by rw [mul_pow, pow_eq_mul_pow_pred hk1 (r := ψn + 1)]; ring))

/-- **Block independence under $\phi$-mixing (`Lemma \ref{lemfat}`(b))**:
`μ.real (T_A > k * fNat ∩ B) ≤ (μ.real (T_A > fNat - 2n) + φ(n))^k * (μ.real B + φ(n))`. -/
theorem measureReal_hittingTimeGtReal_block_inter_le_phi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {B : Set (ℕ → α)}
    (hB : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
      (k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))] B) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
    μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ) ∩ B) ≤
      (μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ)) + φn) ^ k * (μ.real B + φn) := by
  intro A fNat φn
  have hkf := two_mul_le_mul_kacHalfScaleNat w h2nf hk1
  obtain ⟨hsub, hpast⟩ := hittingTimeGtReal_sub_two_mul_past hn1 hkf w
  have hB_fut : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
      ((k * fNat - n) + n)] B := by
    rwa [Nat.sub_add_cancel (le_trans (by omega : n ≤ 2 * n) hkf)]
  have hinter : μ.real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ) ∩ B) ≤
      μ.real (hittingTimeGtReal A ((k * fNat - 2 * n : ℕ) : ℝ)) * (μ.real B + φn) := by
    have h1 := sub_le_iff_le_add'.mp (abs_le.mp
      (ProbabilityTheory.abs_measureReal_inter_sub_mul_le_phiMixingCoeff (μ := μ) hpast hB_fut)).2
    exact (measureReal_mono (Set.inter_subset_inter_left B hsub)).trans (by linarith)
  have hblock := measureReal_hittingTimeGtReal_block_shift_le_phi hstat hn1 w h2nf k
  dsimp only at hblock
  refine hinter.trans (mul_le_mul_of_nonneg_right hblock ?_)
  exact add_nonneg measureReal_nonneg (ProbabilityTheory.phiMixingCoeff_nonneg _ _ _)

/-- **Conditional block independence under $\psi$-mixing (`Lemma \ref{lemfat}`(c))**:
`(μ[|A]).real (T_A > k * fNat ∩ B) ≤ (ψ(n) + 1)^k * μ.real (T_A > fNat - 2n)^(k - 1) * μ.real B`.
-/
theorem cond_measureReal_hittingTimeGtReal_block_inter_le_psi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {B : Set (ℕ → α)}
    (hB : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
      (k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))] B) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let ψn := (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal
    (μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ) ∩ B) ≤
      (ψn + 1) ^ k * μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ)) ^ (k - 1) *
        μ.real B := by
  intro A fNat ψn
  obtain ⟨hn1, hψ_lt, _, hkf⟩ := psiThreshold_block_setup hψ hn w h2nf hk1
  obtain ⟨hsub, hpast_T⟩ := hittingTimeGtReal_sub_two_mul_past hn1 hkf w
  have hcond_step := cond_measureReal_inter_le_psi hn1 hkf w hA0 hψ_lt hpast_T hB
  dsimp only at hcond_step
  have hshift := cond_measureReal_hittingTimeGtReal_block_shift_le_psi hstat hψ hn w hA0 h2nf k hk1
  dsimp only at hshift
  have hψ_nn : 0 ≤ ψn := ENNReal.toReal_nonneg; have hB_nn : 0 ≤ μ.real B := measureReal_nonneg
  refine (measureReal_mono (Set.inter_subset_inter_left B hsub) (measure_ne_top _ _)).trans
    (hcond_step.trans ?_)
  calc (ψn + 1) * (μ[|A]).real (hittingTimeGtReal A ((k * fNat - 2 * n : ℕ) : ℝ)) * μ.real B
      ≤ (ψn + 1) * ((ψn + 1) ^ (k - 1) *
          μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ)) ^ (k - 1)) * μ.real B := by gcongr
    _ = (ψn + 1) ^ k * μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ)) ^ (k - 1) *
          μ.real B := by rw [pow_eq_mul_pow_pred hk1 (r := ψn + 1)]; ring

/-- **Conditional block independence under $\phi$-mixing (`Lemma \ref{lemfat}`(c)-$\phi$)**:
`(μ[|A]).real (T_A > k * fNat ∩ B) ≤ (μ.real (T_A > fNat - 2n) + φ(n))^(k - 1) * (μ.real B + φ(n))`.
-/
theorem cond_measureReal_hittingTimeGtReal_block_inter_le_phi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (h2nf : 2 * n ≤ kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))
    {k : ℕ} (hk1 : 1 ≤ k) {B : Set (ℕ → α)}
    (hB : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
      (k * kacHalfScaleNat μ (SymbolicDynamics.wordCylinder w))] B) :
    let A := SymbolicDynamics.wordCylinder w
    let fNat := kacHalfScaleNat μ A
    let φn := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n
    (μ[|A]).real (hittingTimeGtReal A ((k * fNat : ℕ) : ℝ) ∩ B) ≤
      (μ.real (hittingTimeGtReal A ((fNat - 2 * n : ℕ) : ℝ)) + φn) ^ (k - 1) *
        (μ.real B + φn) := by
  intro A fNat φn
  have hkf := two_mul_le_mul_kacHalfScaleNat w h2nf hk1
  obtain ⟨hsub, hpast_T⟩ := hittingTimeGtReal_sub_two_mul_past hn1 hkf w
  have hcond_step := cond_measureReal_inter_le_phi hn1 hkf w hA0 hpast_T hB
  dsimp only at hcond_step
  have hshift := cond_measureReal_hittingTimeGtReal_block_shift_le_phi hstat hn1 w hA0 h2nf k hk1
  dsimp only at hshift
  refine (measureReal_mono (Set.inter_subset_inter_left B hsub) (measure_ne_top _ _)).trans
    (hcond_step.trans (mul_le_mul_of_nonneg_right hshift ?_))
  exact add_nonneg measureReal_nonneg (ProbabilityTheory.phiMixingCoeff_nonneg _ _ _)

/-- **Small-scale counterexample for `Lemma \ref{lemfat}`(c) without `2 * n ≤ f_A`**:
under i.i.d. Bernoulli($3/4$) at `n = 2`, `w = ![true, true]`, `A = wordCylinder w`, and
`B = {y | y 1 = true}`, all hypotheses of `Lemma \ref{lemfat}`(c) hold except `2 * n ≤ f_A`,
yet `f_A = 8 / 9 < 1`, `fNat = 0 < 2 * 2`, and `(μ[|A]).real (T_A > f_A ∩ B) = 1 > 3 / 4 =
(ψ(2) + 1) ^ 1 * μ.real (T_A > f_A - 4) ^ (1 - 1) * μ.real B` (and likewise at `fNat = 0`). -/
theorem erratum4_lemfat_small_scale_counterexample :
    ∃ (μ : Measure (ℕ → Bool)),
      IsProbabilityMeasure μ ∧
      ProbabilityTheory.IsStationaryProcess (coordProcess Bool) μ ∧
      ProbabilityTheory.IsProcessPsiMixing (coordProcess Bool) μ ∧
      psiThreshold μ ≤ 2 ∧
      let w : Fin 2 → Bool := ![true, true]
      let A := SymbolicDynamics.wordCylinder w
      let fA := kacHalfScale μ A
      let fNat := kacHalfScaleNat μ A
      let B : Set (ℕ → Bool) := {y | y 1 = true}
      let ψ2 := (ProbabilityTheory.psiMixingCoeff (coordProcess Bool) μ 2).toReal
      μ A ≠ 0 ∧ μ.real A = 9 / 16 ∧ fA = 8 / 9 ∧ fA < 1 ∧ fNat = 0 ∧ fNat < 2 * 2 ∧
      MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess Bool) (1 * 1)] B ∧
      MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess Bool) (1 * fNat)] B ∧
      ψ2 = 0 ∧ μ.real B = 3 / 4 ∧
      (μ[|A]).real (hittingTimeGtReal A (1 * fA) ∩ B) = 1 ∧
      (ψ2 + 1) ^ 1 * μ.real (hittingTimeGtReal A (fA - 4)) ^ (1 - 1) * μ.real B <
        (μ[|A]).real (hittingTimeGtReal A (1 * fA) ∩ B) ∧
      (ψ2 + 1) ^ 1 * μ.real (hittingTimeGtReal A ((fNat - 2 * 2 : ℕ) : ℝ)) ^ (1 - 1) *
          μ.real B <
        (μ[|A]).real (hittingTimeGtReal A ((1 * fNat : ℕ) : ℝ) ∩ B) := by
  let ν₀ : Measure (Fin 4) := Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))
  let f₄ : Fin 4 → Bool := fun x ↦ decide (x.val ≠ 0)
  have hν₀_prob : IsProbabilityMeasure ν₀ :=
    ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩
  let ν : Measure Bool := ν₀.map f₄
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ ν
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have herg : ProbabilityTheory.IsErgodicProcess (coordProcess Bool) μ :=
    ⟨fun n ↦ (measurable_pi_apply n).aemeasurable, by
      rw [coordProcess_def, TauCeti.Probability.pathLaw_coord]
      exact Measure.ergodic_shift_infinitePi_const ν⟩
  have hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess Bool) μ := by
    rw [coordProcess_def]; exact ProbabilityTheory.isProcessPsiMixing_infinitePi ν
  have hψ_zero : ∀ m : ℕ, 1 ≤ m → ProbabilityTheory.psiMixingCoeff (coordProcess Bool) μ m = 0 :=
    fun m hm ↦ by
      rw [coordProcess_def]; exact ProbabilityTheory.psiMixingCoeff_infinitePi_eq_zero ν hm
  have hdelay : ProbabilityTheory.psiMixingDelay (coordProcess Bool) μ = 0 := by
    rw [ProbabilityTheory.psiMixingDelay_def]
    exact Nat.sub_eq_zero_of_le (Nat.sInf_le ⟨le_rfl, by simp [hψ_zero]⟩)
  have hthresh : psiThreshold μ ≤ 2 := by
    rw [psiThreshold_def, hdelay, mul_zero]
    exact Nat.sInf_le ⟨by decide, by rw [hψ_zero 2 (by decide)]; exact zero_lt_one⟩
  have hν_true : ν.real {true} = 3 / 4 := by
    have hpre : f₄ ⁻¹' {true} = ({0}ᶜ : Set (Fin 4)) := by ext x; fin_cases x <;> simp [f₄]
    have h0 : ν₀.real {0} = 1 / 4 := by
      rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ 0),
        Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
      hpre, ← measureReal_def, probReal_compl_eq_one_sub (measurableSet_singleton (0 : Fin 4)), h0]
    norm_num
  refine ⟨μ, hμ_prob, herg.isStationaryProcess, hψ, hthresh, ?_⟩
  intro w A fA fNat B ψ2
  have hA_real : μ.real A = 9 / 16 := by
    dsimp only [A]; rw [measureReal_wordCylinder_infinitePi ν w, Fin.prod_univ_two]
    change ν.real {true} * ν.real {true} = 9 / 16; rw [hν_true]; norm_num
  have hA0 : μ A ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hA_real; norm_num at hA_real
  have hfA : fA = 8 / 9 := by dsimp only [fA]; rw [kacHalfScale_def, hA_real]; norm_num
  have hfNat : fNat = 0 := by
    change Nat.floor fA = 0; rw [hfA]; exact Nat.floor_eq_zero.mpr (by norm_num)
  have hB1 : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess Bool) (1 * 1)] B :=
    (ProbabilityTheory.measurable_processFutureSigma_of_le (coordProcess Bool)
      (by decide : 1 * 1 ≤ 1)) (measurableSet_singleton true)
  have hB0 : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess Bool) (1 * fNat)] B :=
    ProbabilityTheory.processFutureSigma_anti (coordProcess Bool) (by omega) B hB1
  have hψ2 : ψ2 = 0 := by dsimp only [ψ2]; rw [hψ_zero 2 (by decide), ENNReal.toReal_zero]
  have hB_real : μ.real B = 3 / 4 := by
    have hBeq : B = (TauCeti.Probability.shift Bool)^[1] ⁻¹'
        SymbolicDynamics.wordCylinder ![true] := by
      ext y; simp only [B, Set.mem_ofPred_eq, Set.mem_preimage,
        SymbolicDynamics.mem_wordCylinder_iff, TauCeti.Probability.shift_iterate_apply]
      exact ⟨fun hy i ↦ by fin_cases i; exact hy, fun h ↦ by simpa using h 0⟩
    rw [hBeq, (measurePreserving_shift_iterate_of_isStationaryProcess
      herg.isStationaryProcess 1).measureReal_preimage
      (SymbolicDynamics.measurableSet_wordCylinder _).nullMeasurableSet,
      measureReal_wordCylinder_infinitePi ν ![true], Fin.prod_univ_one]
    exact hν_true
  have hhit_fA : hittingTimeGtReal A (1 * fA) = Set.univ := by
    have hfl : Nat.floor (1 * fA) = 0 := Nat.floor_eq_zero.mpr (by rw [hfA]; norm_num)
    rw [hittingTimeGtReal_eq, hfl, ← hittingTimeGtReal_natCast A 0, Nat.cast_zero,
      hittingTimeGtReal_zero]
  have hhit_fNat : hittingTimeGtReal A ((1 * fNat : ℕ) : ℝ) = Set.univ := by
    rw [hfNat, mul_zero, Nat.cast_zero, hittingTimeGtReal_zero]
  have hcond_B : (μ[|A]).real B = 1 := by
    have hAB : A ⊆ B := fun y hy ↦ by
      simpa [A, B, w] using SymbolicDynamics.mem_wordCylinder_iff.mp hy ⟨1, by decide⟩
    have heq := measureReal_inter_eq_mul_cond μ (SymbolicDynamics.measurableSet_wordCylinder w) hA0
      (B := B)
    rw [Set.inter_eq_left.mpr hAB] at heq
    exact mul_left_cancel₀ (by linarith : 0 < μ.real A).ne' (heq.symm.trans (mul_one _).symm)
  have hcond_fA : (μ[|A]).real (hittingTimeGtReal A (1 * fA) ∩ B) = 1 := by
    rw [hhit_fA, Set.univ_inter, hcond_B]
  have hcond_fNat : (μ[|A]).real (hittingTimeGtReal A ((1 * fNat : ℕ) : ℝ) ∩ B) = 1 := by
    rw [hhit_fNat, Set.univ_inter, hcond_B]
  refine ⟨hA0, hA_real, hfA, by linarith, hfNat, by omega, hB1, hB0, hψ2, hB_real, hcond_fA,
    by rw [hcond_fA, hψ2, hB_real]; norm_num, by rw [hcond_fNat, hψ2, hB_real]; norm_num⟩

end LemmaLemfat

end Papers.arxiv_2101_12381

end
