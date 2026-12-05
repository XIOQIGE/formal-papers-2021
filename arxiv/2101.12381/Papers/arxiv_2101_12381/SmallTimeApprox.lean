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
public import Papers.arxiv_2101_12381.Errata
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Small-Time Exponential Approximations, Constants, and Sharpness

Small-$t$ exponential approximations (`Theorem \ref{theo:correct}`), threshold `\eqref{defn0}`
(Remark 1), Remark 4 constants, and Remark 5/6 sharpness (`arXiv:2101.12381v1`).
Remark 5 (line 534) writes $n_{A_n} = n$ for $A_n = b^n$, whereas escaping at $\tau(A_n) = 1$
forces $X_n \ne b$, so $n_{A_n} = n + 1$ (`secondOrderReturnTime_allTrue_fairCoinMeasure`); with
$g_0 = 0$ and $A_n^{(n+1)} = A_n$, `psiError` remains $n p^n$ and the lower bound still holds.
-/

public section
open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology
noncomputable section
namespace Papers.arxiv_2101_12381
open ProbabilityTheory SymbolicDynamics

/-! ### Threshold `\eqref{defn0}` and Remark 1 finiteness -/
section ThresholdAndConstants
variable {α : Type*} [MeasurableSpace α]
/-- Threshold `n₀ = inf {m ≥ n' | ∀ n ≥ m, ∀ w : Fin n → α, μ(A) ≠ 0 → μ(A) τ(A) < 1 / 2}`
from `\eqref{defn0}` in `arXiv:2101.12381v1`. -/
@[expose] def hittingApproxThreshold (μ : Measure (ℕ → α)) (n' : ℕ) : ℕ :=
  sInf {m : ℕ | n' ≤ m ∧ ∀ n ≥ m, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
    μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2}
/-- Definitional unfolding of `hittingApproxThreshold`. -/
lemma hittingApproxThreshold_def (μ : Measure (ℕ → α)) (n' : ℕ) : hittingApproxThreshold μ n' =
    sInf {m : ℕ | n' ≤ m ∧ ∀ n ≥ m, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2} := rfl
/-- General finiteness specification for `hittingApproxThreshold μ n'`. -/
theorem hittingApproxThreshold_spec_of_exists (μ : Measure (ℕ → α)) (n' : ℕ)
    (hunif : ∃ N : ℕ, ∀ n ≥ N, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2) :
    n' ≤ hittingApproxThreshold μ n' ∧ ∀ n ≥ hittingApproxThreshold μ n', ∀ (w : Fin n → α),
      μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2 := by
  rw [hittingApproxThreshold_def]; exact Nat.sInf_mem (s := {m : ℕ | n' ≤ m ∧ ∀ n ≥ m,
    ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2})
    ⟨max n' hunif.choose, le_max_left _ _,
      fun n hn ↦ hunif.choose_spec n ((le_max_right n' _).trans hn)⟩
/-- Finiteness specification for `hittingApproxThreshold μ n'` under uniform decay to `0`. -/
theorem hittingApproxThreshold_spec_of_tendsto (μ : Measure (ℕ → α)) (n' : ℕ)
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < ε) :
    n' ≤ hittingApproxThreshold μ n' ∧ ∀ n ≥ hittingApproxThreshold μ n', ∀ (w : Fin n → α),
      μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2 :=
  hittingApproxThreshold_spec_of_exists μ n' (hunif (1 / 2) (by norm_num))
/-- Remark 1 ($\psi$-mixing): `hittingApproxThreshold μ (psiThreshold μ)` is finite. -/
theorem hittingApproxThreshold_psiMixing_spec [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess (coordProcess α) μ)
    (hψ : IsProcessPsiMixing (coordProcess α) μ) (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    psiThreshold μ ≤ hittingApproxThreshold μ (psiThreshold μ) ∧
      ∀ n ≥ hittingApproxThreshold μ (psiThreshold μ), ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0
        → μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2 :=
  hittingApproxThreshold_spec_of_tendsto μ (psiThreshold μ)
    (tendsto_uniform_mul_shortestReturn_of_isProcessPsiMixing hstat hψ hatom)
/-- Remark 1 (summable $\phi$-mixing): `hittingApproxThreshold μ 1` is finite. -/
theorem hittingApproxThreshold_summablePhiMixing_spec [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ] (hstat : IsStationaryProcess (coordProcess α)
      μ) (hphi : IsSummableProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    1 ≤ hittingApproxThreshold μ 1 ∧ ∀ n ≥ hittingApproxThreshold μ 1, ∀ (w : Fin n → α),
      μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2 :=
  hittingApproxThreshold_spec_of_tendsto μ 1
    (tendsto_uniform_mul_shortestReturn_of_isSummableProcessPhiMixing hstat hphi hatom)
/-- Remark 1 (complete grammar): uniform decay `μ.real (wordCylinder w) * shortestReturn μ _ → 0`
for stationary $\phi$-mixing processes with complete grammar and no single-letter atoms. -/
theorem tendsto_uniform_mul_shortestReturn_of_completeGrammar [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ] (hstat : IsStationaryProcess (coordProcess α)
      μ) (hphi : IsProcessPhiMixing (coordProcess α) μ) (hatom : ∀ a : α, μ {y | y 0 = a} < 1)
    (hcg : ∀ (m : ℕ) (u : Fin m → α), μ (wordCylinder u) ≠ 0) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < ε := fun ε hε ↦
  let ⟨N, hN⟩ := tendsto_uniform_phiError_of_completeGrammar hstat hphi hatom hcg ε hε
  ⟨max N 1, fun n hn w hA0 ↦ have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    (mul_shortestReturn_le_phiError hstat w (nonempty_escapingReturnSet_of_isProcessPhiMixing
      hstat hphi w (ENNReal.toReal_pos hA0 (measure_ne_top μ _)) ((measureReal_mono
        (s₂ := {y | y 0 = w ⟨0, hn1⟩}) (fun _ hy ↦ mem_wordCylinder_iff.mp hy ⟨0, hn1⟩)
        (measure_ne_top μ _)).trans_lt (by
          simpa [measureReal_def] using
            ENNReal.toReal_strict_mono ENNReal.one_ne_top (hatom _))))).trans_lt
      (hN n ((le_max_left N 1).trans hn) w hA0)⟩
/-- Remark 1 (complete grammar): `hittingApproxThreshold μ 1` is finite. -/
theorem hittingApproxThreshold_completeGrammar_spec [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ] (hstat : IsStationaryProcess (coordProcess α)
      μ) (hphi : IsProcessPhiMixing (coordProcess α) μ) (hatom : ∀ a : α, μ {y | y 0 = a} < 1)
    (hcg : ∀ (m : ℕ) (u : Fin m → α), μ (wordCylinder u) ≠ 0) :
    1 ≤ hittingApproxThreshold μ 1 ∧ ∀ n ≥ hittingApproxThreshold μ 1, ∀ (w : Fin n → α),
      μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2 :=
  hittingApproxThreshold_spec_of_tendsto μ 1
    (tendsto_uniform_mul_shortestReturn_of_completeGrammar hstat hphi hatom hcg)
/-- From `μ.real A * shortestReturn μ A < 1 / 2`, deduce `μ.real A < 1 / 2`. -/
lemma measureReal_lt_half_of_mul_shortestReturn_lt_half {μ : Measure (ℕ → α)}
    [IsProbabilityMeasure μ] (hstat : IsStationaryProcess (coordProcess α) μ) {A : Set (ℕ → α)}
    (hAm : MeasurableSet A) (hA0 : μ A ≠ 0)
    (hmul : μ.real A * (shortestReturn μ A : ℝ) < 1 / 2) : μ.real A < 1 / 2 :=
  have hτ1 : (1 : ℝ) ≤ shortestReturn μ A :=
    mod_cast shortestReturn_pos (measurePreserving_shift_of_isStationaryProcess hstat) hAm hA0
  by linarith [mul_le_mul_of_nonneg_left hτ1 (measureReal_nonneg (μ := μ) (s := A))]

/-! ### Repaired $\phi$-mixing error and Remark 4 constants -/
/-- Repaired $\phi$-mixing error `ε_φ^{rep}(A) = ε_φ(A) + n_A μ(A) + φ(n)`. -/
@[expose] def repairedPhiError (μ : Measure (ℕ → α)) {n : ℕ} (w : Fin n → α) : ℝ :=
  phiError μ w + (secondOrderReturnTime μ (wordCylinder w) : ℝ) * μ.real (wordCylinder w) +
    phiMixingCoeff (coordProcess α) μ n
/-- Definitional unfolding of `repairedPhiError`. -/
lemma repairedPhiError_def (μ : Measure (ℕ → α)) {n : ℕ} (w : Fin n → α) : repairedPhiError μ w =
    phiError μ w + (secondOrderReturnTime μ (wordCylinder w) : ℝ) * μ.real (wordCylinder w) +
      phiMixingCoeff (coordProcess α) μ n := rfl
/-- Nonnegativity of `repairedPhiError`. -/
lemma repairedPhiError_nonneg (μ : Measure (ℕ → α)) {n : ℕ} (w : Fin n → α) :
    0 ≤ repairedPhiError μ w :=
  add_nonneg (add_nonneg (phiError_nonneg μ w) (by positivity)) (phiMixingCoeff_nonneg _ μ n)
/-- Comparison `phiError μ w ≤ repairedPhiError μ w`. -/
lemma phiError_le_repairedPhiError (μ : Measure (ℕ → α)) {n : ℕ}
    (w : Fin n → α) : phiError μ w ≤ repairedPhiError μ w :=
  repairedPhiError_def μ w ▸ (le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (phiMixingCoeff_nonneg _ μ n))
/-- `μ.real (wordCylinder w) * shortestReturn μ (wordCylinder w) ≤ repairedPhiError μ w`. -/
lemma mul_shortestReturn_le_repairedPhiError [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsFiniteMeasure μ] (hstat : IsStationaryProcess (coordProcess α) μ) {n : ℕ} (w : Fin n → α)
    (hne : (escapingReturnSet μ (wordCylinder w)).Nonempty) :
    μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) ≤ repairedPhiError μ w :=
  (mul_shortestReturn_le_phiError hstat w hne).trans (phiError_le_repairedPhiError μ w)
/-- For `n ≥ 1`, `μ.real (wordCylinder w) ≤ (1 / 2) * phiError μ w`. -/
lemma measureReal_le_half_phiError [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsFiniteMeasure μ] (hstat : IsStationaryProcess (coordProcess α) μ) {n : ℕ} (hn1 : 1 ≤ n)
    (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0)
    (hne : (escapingReturnSet μ (wordCylinder w)).Nonempty) :
    μ.real (wordCylinder w) ≤ (1 / 2 : ℝ) * phiError μ w := by
  have h2 : (2 : ℝ) ≤ n + shortestReturn μ (wordCylinder w) := mod_cast Nat.add_le_add hn1
    (shortestReturn_pos (measurePreserving_shift_of_isStationaryProcess hstat)
      (measurableSet_wordCylinder w) hA0)
  rw [mul_comm (1 / 2 : ℝ), ← div_eq_mul_one_div, le_div_iff₀ (by norm_num), phiError_def]
  exact le_csInf ⟨_, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, secondOrderReturnTime_pos hne⟩, rfl⟩⟩
    fun _ ⟨k, _, hk⟩ ↦ hk ▸ by
      nlinarith [measureReal_wordCylinder_le_wordSuffix hstat w k,
        measureReal_nonneg (μ := μ) (s := wordCylinder w),
        phiMixingCoeff_nonneg (coordProcess α) μ (secondOrderReturnTime μ (wordCylinder w) - k)]
/-- For `n ≥ 1`, `μ.real (wordCylinder w) ≤ (1 / 2) * repairedPhiError μ w`. -/
lemma measureReal_le_half_repairedPhiError [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsFiniteMeasure μ] (hstat : IsStationaryProcess (coordProcess α) μ) {n : ℕ} (hn1 : 1 ≤ n)
    (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0)
    (hne : (escapingReturnSet μ (wordCylinder w)).Nonempty) :
    μ.real (wordCylinder w) ≤ (1 / 2 : ℝ) * repairedPhiError μ w :=
  (measureReal_le_half_phiError hstat hn1 w hA0 hne).trans
    (mul_le_mul_of_nonneg_left (phiError_le_repairedPhiError μ w) (by norm_num))
/-- For `n ≥ 1` and stationary finite `μ`, `μ.real (wordCylinder w) ≤ psiError μ w`. -/
lemma measureReal_le_psiError [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    [IsFiniteMeasure μ] (hstat : IsStationaryProcess (coordProcess α) μ) {n : ℕ} (hn1 : 1 ≤ n)
    (w : Fin n → α) : μ.real (wordCylinder w) ≤ psiError μ w := by
  rw [psiError_def]; nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hn1,
    measureReal_wordCylinder_le_wordSuffix hstat w (secondOrderReturnTime μ (wordCylinder w) -
      psiMixingDelay (coordProcess α) μ), measureReal_nonneg (μ := μ) (s := wordCylinder w),
    (ENNReal.toReal_nonneg : (0 : ℝ) ≤ (psiMixingCoeff (coordProcess α) μ n).toReal)]
/-- Remark 4 small-$t$ hitting constant `C₁ = 8 * M + 9` for $\psi$-mixing. -/
@[expose] def psiSmallHitConst (μ : Measure (ℕ → α)) : ℝ := 8 * psiMixingConst μ + 9
/-- Definitional unfolding of `psiSmallHitConst`. -/
lemma psiSmallHitConst_def (μ : Measure (ℕ → α)) :
    psiSmallHitConst μ = 8 * psiMixingConst μ + 9 := rfl
/-- Remark 4 small-$t$ return constant `C₄ = 12 * M + 15` for $\psi$-mixing. -/
@[expose] def psiSmallRetConst (μ : Measure (ℕ → α)) : ℝ := 12 * psiMixingConst μ + 15
/-- Definitional unfolding of `psiSmallRetConst`. -/
lemma psiSmallRetConst_def (μ : Measure (ℕ → α)) :
    psiSmallRetConst μ = 12 * psiMixingConst μ + 15 := rfl
/-- Remark 4 small-$t$ hitting constant `C₁ = 9` for $\phi$-mixing. -/
@[expose] def phiSmallHitConst : ℝ := 9
/-- Definitional unfolding of `phiSmallHitConst`. -/
lemma phiSmallHitConst_def : phiSmallHitConst = 9 := rfl
/-- Remark 4 small-$t$ return constant `C₄ = 14` for $\phi$-mixing. -/
@[expose] def phiSmallRetConst : ℝ := 14
/-- Definitional unfolding of `phiSmallRetConst`. -/
lemma phiSmallRetConst_def : phiSmallRetConst = 14 := rfl
end ThresholdAndConstants

/-! ### Shared small-$t$ comparison engines -/
section SmallTimeEngine
private lemma abs_one_sub_exp_neg_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |1 - x - Real.exp (-x)| ≤ x ^ 2 / 2 := by
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have hinv : (1 + x + x ^ 2 / 2)⁻¹ ≤ 1 - x + x ^ 2 / 2 := by
    rw [← one_div, div_le_iff₀ hpos]; nlinarith [sq_nonneg (x ^ 2)]
  rw [abs_of_nonpos (by linarith [Real.add_one_le_exp (-x)]), Real.exp_neg]
  linarith [inv_anti₀ hpos (by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hx 3)]
variable {α : Type*} [MeasurableSpace α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
private lemma mul_measureReal_le_half {A : Set (ℕ → α)} (hA0 : μ A ≠ 0) {t : ℝ}
    (ht_le : t ≤ (2 * μ.real A)⁻¹) : t * μ.real A ≤ 1 / 2 :=
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  (mul_le_mul_of_nonneg_right ht_le hApos.le).trans_eq (by field_simp)
private lemma measureReal_hittingTimeGtReal_ge_half
    (hstat : IsStationaryProcess (coordProcess α) μ) {A : Set (ℕ → α)} (hAm : MeasurableSet A)
    (hA0 : μ A ≠ 0) {s : ℝ} (hs0 : 0 ≤ s) (hs_le : s ≤ (2 * μ.real A)⁻¹) :
    (1 / 2 : ℝ) ≤ μ.real (hittingTimeGtReal A s) :=
  have := (mul_le_mul_of_nonneg_right (Nat.floor_le hs0) measureReal_nonneg).trans
    (mul_measureReal_le_half hA0 hs_le)
  by linarith [(abs_le.mp (abs_one_sub_measureReal_hittingTimeGtReal_le hstat hAm hs0)).2]
private lemma measureReal_hittingTimeGtReal_eq_prod
    (hstat : IsStationaryProcess (coordProcess α) μ) {A : Set (ℕ → α)} (hAm : MeasurableSet A)
    (hA0 : μ A ≠ 0) (k : ℕ) (hk_le : (k : ℝ) ≤ (2 * μ.real A)⁻¹) :
    let p : ℕ → ℝ := fun i ↦ (μ[|A]).real (hittingTimeGtReal A (i : ℝ)) /
      μ.real (hittingTimeGtReal A (i : ℝ))
    μ.real (hittingTimeGtReal A (k : ℝ)) = ∏ i ∈ Finset.range k, (1 - μ.real A * p i) ∧
      ∀ i ∈ Finset.range k, 0 ≤ 1 - μ.real A * p i ∧ 1 - μ.real A * p i ≤ 1 := by
  intro p; rw [hittingTimeGtReal_natCast, measureReal_hittingTime_gt_eq_prod hAm k]
  have hterm : ∀ i ∈ Finset.range k, (1 - (μ[|{y | (i : ℕ∞) < hittingTime A y}]).real
      {y | hittingTime A y = ((i + 1 : ℕ) : ℕ∞)}) = 1 - μ.real A * p i := fun i _ ↦ by
    set S := {y | hittingTime A y = ((i + 1 : ℕ) : ℕ∞)}
    have hinter : {y | (i : ℕ∞) < hittingTime A y} ∩ S = S := Set.inter_eq_right.mpr
      fun _ (hy : _ = _) ↦ show (i : ℕ∞) < _ by rw [hy]; exact_mod_cast i.lt_succ_self
    rw [measureReal_def, cond_apply (measurableSet_hittingTime_gt hAm i) μ, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hinter,
      measureReal_hittingTime_eq_succ_eq (measurePreserving_shift_of_isStationaryProcess hstat)
        hAm i, measureReal_inter_eq_mul_cond μ hAm hA0]
    dsimp [p]; rw [hittingTimeGtReal_natCast]; ring
  refine ⟨Finset.prod_congr rfl hterm, fun i hi ↦ ?_⟩; rw [← hterm i hi]
  have hBi := hittingTimeGtReal_natCast (A := A) (k := i) ▸ measureReal_hittingTimeGtReal_ge_half
    hstat hAm hA0 (Nat.cast_nonneg i) ((Nat.cast_le.mpr (Finset.mem_range.mp hi).le).trans hk_le)
  have := cond_isProbabilityMeasure (μ := μ) (s := {y | (i : ℕ∞) < hittingTime A y}) fun h0 ↦
    by rw [measureReal_def, h0, ENNReal.toReal_zero] at hBi; linarith
  exact ⟨sub_nonneg.mpr ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ),
    sub_le_self _ measureReal_nonneg⟩
private lemma smallTime_tail_prod_combine (hstat : IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A) (hA0 : μ A ≠ 0) {C err : ℝ} (hC : 0 ≤ C)
    (herr : 0 ≤ err) (hA_le : μ.real A ≤ err) (hPR : ∀ s : ℝ, (shortestReturn μ A : ℝ) ≤ s →
      |(μ[|A]).real (hittingTimeGtReal A s) - potentialWell μ A * μ.real (hittingTimeGtReal A s)|
        ≤ C * err) {t t₀ B₀ : ℝ} (ht_ge : (shortestReturn μ A : ℝ) ≤ t)
    (ht_le : t ≤ (2 * μ.real A)⁻¹) (ht₀ : 0 ≤ t₀) (hB₀ : |μ.real (hittingTimeGtReal A
      (shortestReturn μ A : ℝ)) - Real.exp (-potentialWell μ A * μ.real A * t₀)| ≤ B₀) :
    |μ.real (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A *
        (t₀ + ((Nat.floor t : ℝ) - (shortestReturn μ A : ℝ))))| ≤
      B₀ + (2 * C + 1 / 2) * t * μ.real A * err := by
  set τ := shortestReturn μ A; set N := Nat.floor t; set ρ := potentialWell μ A
  set μA := μ.real A; set f := hittingTimeGtReal A; set e := Real.exp (-(ρ * μA))
  let a : ℕ → ℝ := fun i ↦ 1 - μA * ((μ[|A]).real (f i) / μ.real (f i))
  have ht0 : 0 ≤ t := (Nat.cast_nonneg τ).trans ht_ge; have hτN : τ ≤ N := Nat.le_floor ht_ge
  have hN_le := (Nat.floor_le ht0).trans ht_le
  obtain ⟨hprodN, ha_bd⟩ := measureReal_hittingTimeGtReal_eq_prod hstat hAm hA0 N hN_le
  obtain ⟨hprodτ, _⟩ := measureReal_hittingTimeGtReal_eq_prod hstat hAm hA0 τ (ht_ge.trans ht_le)
  have hmeas_eq : μ.real (f t) = μ.real (f (τ : ℝ)) * ∏ i : Fin (N - τ), a (τ + i.val) := by
    rw [show f t = f (N : ℝ) by dsimp [f]; rw [hittingTimeGtReal_eq, hittingTimeGtReal_natCast],
      hprodN, Finset.range_eq_Ico, ← Finset.prod_Ico_consecutive a (Nat.zero_le τ) hτN,
      ← Finset.range_eq_Ico, ← hprodτ, Finset.prod_Ico_eq_prod_range,
      ← Fin.prod_univ_eq_prod_range]
  have hρ0 := potentialWell_nonneg μ A; have hρ1 := potentialWell_le_one μ A
  have hA_nn : 0 ≤ μA := measureReal_nonneg; have hρA : 0 ≤ ρ * μA := mul_nonneg hρ0 hA_nn
  have hha (i : Fin (N - τ)) := ha_bd (τ + i.val) (Finset.mem_range.mpr (by omega))
  have hfac (i : Fin (N - τ)) : |a (τ + i.val) - e| ≤ (2 * C + 1 / 2) * μA * err := by
    set j := τ + i.val; set cj := (μ[|A]).real (f (j : ℝ)); set pj := μ.real (f (j : ℝ))
    have hBi := measureReal_hittingTimeGtReal_ge_half hstat hAm hA0 (Nat.cast_nonneg j)
      ((by exact_mod_cast (by omega : j ≤ N) : (j : ℝ) ≤ N).trans hN_le)
    have hp : |cj / pj - ρ| ≤ 2 * C * err := by
      have hp_pos : 0 < pj := by linarith
      rw [show cj / pj - ρ = (cj - ρ * pj) / pj by field_simp, abs_div, abs_of_pos hp_pos]
      exact (div_le_div₀ (by positivity) (hPR j (mod_cast Nat.le_add_right τ i.val))
        (by norm_num) hBi).trans_eq (by ring)
    have htri := abs_add_le (-(cj / pj - ρ) * μA) (1 - ρ * μA - e)
    rw [show -(cj / pj - ρ) * μA + (1 - ρ * μA - e) = a j - e by dsimp [a, cj, pj]; ring,
      abs_mul, abs_neg, abs_of_nonneg hA_nn] at htri
    nlinarith [abs_one_sub_exp_neg_sub_le hρA, mul_le_mul_of_nonneg_right (show ρ ^ 2 ≤ 1 by
      nlinarith) (mul_nonneg hA_nn hA_nn), mul_le_mul_of_nonneg_right hp hA_nn,
      mul_le_mul_of_nonneg_right hA_le hA_nn]
  set U1 := μ.real (f (τ : ℝ)); set V1 := Real.exp (-ρ * μA * t₀)
  set U2 := ∏ i : Fin (N - τ), a (τ + i.val); set V2 := Real.exp (-ρ * μA * ((N : ℝ) - τ))
  have hU2 : |U2 - V2| ≤ (2 * C + 1 / 2) * t * μA * err := (show V2 = ∏ _ : Fin (N - τ), e by
    dsimp [V2, e]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
      Nat.cast_sub hτN]; congr 1; ring) ▸ (abs_prod_sub_prod_le _ _ (fun i ↦ (hha i).1)
    (fun i ↦ (hha i).2) (fun _ ↦ (Real.exp_pos _).le) fun _ ↦ Real.exp_le_one_iff.mpr (by
    nlinarith)).trans (((Finset.sum_le_sum fun i _ ↦ hfac i).trans_eq (by rw [Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hτN])).trans
    ((mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le ht0, (Nat.cast_nonneg (α := ℝ) τ)] :
      (N : ℝ) - τ ≤ t) (by positivity)).trans_eq (by ring)))
  have htri := abs_add_le ((U1 - V1) * U2) (V1 * (U2 - V2))
  rw [show (U1 - V1) * U2 + V1 * (U2 - V2) = U1 * U2 - V1 * V2 by ring, abs_mul, abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hha i).1), abs_of_nonneg (Real.exp_pos _).le,
    ← hmeas_eq, show V1 * V2 = Real.exp (-ρ * μA * (t₀ + ((N : ℝ) - τ))) by
      dsimp [V1, V2]; rw [← Real.exp_add]; congr 1; ring] at htri
  linarith [mul_le_of_le_one_right (abs_nonneg (U1 - V1)) (Finset.prod_le_one₀
    (fun i _ ↦ (hha i).1) (fun i _ ↦ (hha i).2) : U2 ≤ 1), mul_le_of_le_one_left
    (abs_nonneg (U2 - V2)) (Real.exp_le_one_iff.mpr (by nlinarith : -ρ * μA * t₀ ≤ 0))]
private lemma abs_hittingTime_sub_exp_le (hstat : IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A) {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    |μ.real (hittingTimeGtReal A u) - Real.exp (-potentialWell μ A * μ.real A * s)| ≤
      ((Nat.floor u : ℝ) + s) * μ.real A := by
  let ρ := potentialWell μ A; have hA_nn : 0 ≤ μ.real A := measureReal_nonneg
  have hρA : 0 ≤ ρ * μ.real A := mul_nonneg (potentialWell_nonneg μ A) hA_nn
  have h1 := abs_le.mp (abs_one_sub_measureReal_hittingTimeGtReal_le hstat hAm hu (A := A))
  have hexp : 1 - ρ * μ.real A * s ≤ Real.exp (-ρ * μ.real A * s) := by
    simpa [add_comm, mul_assoc] using Real.add_one_le_exp (-(ρ * μ.real A * s))
  rw [abs_le]; constructor <;> linarith [Real.exp_le_one_iff.mpr (show -ρ * μ.real A * s ≤ 0 by
    nlinarith), (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hA_nn
    (potentialWell_le_one μ A)) hs).trans_eq (mul_comm _ _)]
/-- Abstract small-$t$ hitting-time exponential comparison for `0 ≤ t ≤ (2 * μ.real A)⁻¹`. -/
theorem abs_hittingTimeGtReal_sub_exp_le_of_bound (hstat : IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A) (hA0 : μ A ≠ 0) {C err : ℝ} (hC : 4 ≤ C)
    (herr : 0 ≤ err) (hA_le : μ.real A ≤ err) (hPR : ∀ s : ℝ, (shortestReturn μ A : ℝ) ≤ s →
      |(μ[|A]).real (hittingTimeGtReal A s) - potentialWell μ A * μ.real (hittingTimeGtReal A s)|
        ≤ C * err) {t : ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ (2 * μ.real A)⁻¹) :
    |μ.real (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A * t)| ≤
      (2 * C + 1 / 2) * ((shortestReturn μ A : ℝ) * μ.real A + t * μ.real A * err) := by
  set τ := shortestReturn μ A; have hA_nn : 0 ≤ μ.real A := measureReal_nonneg
  rcases lt_or_ge t (τ : ℝ) with ht_lt | ht_ge
  · have h0 := (abs_hittingTime_sub_exp_le hstat hAm ht0 ht0).trans (mul_le_mul_of_nonneg_right
      (show (Nat.floor t : ℝ) + t ≤ 2 * τ by linarith [Nat.floor_le ht0]) hA_nn)
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 2 * C + 1 / 2)
      (mul_nonneg (Nat.cast_nonneg τ) hA_nn), mul_nonneg (mul_nonneg ht0 hA_nn) herr]
  · set frac := t - Nat.floor t; have hfrac0 := sub_nonneg.mpr (Nat.floor_le ht0)
    have hτ1 : (1 : ℝ) ≤ τ := mod_cast
      shortestReturn_pos (measurePreserving_shift_of_isStationaryProcess hstat) hAm hA0
    have hcomb := smallTime_tail_prod_combine hstat hAm hA0 (by linarith) herr hA_le hPR ht_ge
      ht_le (t₀ := (τ : ℝ) + frac) (by positivity) (abs_hittingTime_sub_exp_le hstat hAm
        (Nat.cast_nonneg τ) (s := (τ : ℝ) + frac) (by positivity))
    rw [show (τ : ℝ) + frac + ((Nat.floor t : ℝ) - τ) = t by dsimp [frac]; ring,
      Nat.floor_natCast] at hcomb
    nlinarith [sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t), mul_le_mul_of_nonneg_right
      (by linarith : (3 : ℝ) ≤ 2 * C + 1 / 2) (mul_nonneg (Nat.cast_nonneg τ) hA_nn)]
/-- Abstract small-$t$ hitting-time comparison with `τ * μ.real A ≤ D * err`. -/
theorem abs_hittingTimeGtReal_sub_exp_le_of_mul_bound
    (hstat : IsStationaryProcess (coordProcess α) μ) {A : Set (ℕ → α)} (hAm : MeasurableSet A)
    (hA0 : μ A ≠ 0) {C D err : ℝ} (hC : 4 ≤ C) (herr : 0 ≤ err) (hA_le : μ.real A ≤ err)
    (hτ_le : (shortestReturn μ A : ℝ) * μ.real A ≤ D * err)
    (hPR : ∀ s : ℝ, (shortestReturn μ A : ℝ) ≤ s →
      |(μ[|A]).real (hittingTimeGtReal A s) - potentialWell μ A * μ.real (hittingTimeGtReal A s)|
        ≤ C * err) {t : ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ (2 * μ.real A)⁻¹) :
    |μ.real (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A * t)| ≤
      (2 * C + 1 / 2) * (D + 1 / 2) * err :=
  have htA := mul_measureReal_le_half hA0 ht_le
  (abs_hittingTimeGtReal_sub_exp_le_of_bound hstat hAm hA0 hC herr hA_le hPR ht0 ht_le).trans
    ((mul_le_mul_of_nonneg_left (by nlinarith : (shortestReturn μ A : ℝ) * μ.real A +
      t * μ.real A * err ≤ (D + 1 / 2) * err) (by linarith)).trans_eq (by ring))
/-- Abstract small-$t$ return-time exponential comparison for `τ ≤ t ≤ (2 * μ.real A)⁻¹`. -/
theorem abs_cond_hittingTimeGtReal_sub_exp_le_of_bound
    (hstat : IsStationaryProcess (coordProcess α) μ) {A : Set (ℕ → α)} (hAm : MeasurableSet A)
    (hA0 : μ A ≠ 0) {C err : ℝ} (hC : 4 ≤ C) (herr : 0 ≤ err) (hA_le : μ.real A ≤ err)
    (hPR : ∀ s : ℝ, (shortestReturn μ A : ℝ) ≤ s →
      |(μ[|A]).real (hittingTimeGtReal A s) - potentialWell μ A * μ.real (hittingTimeGtReal A s)|
        ≤ C * err) {t : ℝ} (ht_ge : (shortestReturn μ A : ℝ) ≤ t) (ht_le : t ≤ (2 * μ.real A)⁻¹) :
    |(μ[|A]).real (hittingTimeGtReal A t) - potentialWell μ A *
      Real.exp (-potentialWell μ A * μ.real A * (t - (shortestReturn μ A : ℝ)))| ≤
      C * err + (shortestReturn μ A : ℝ) * μ.real A +
        (2 * C + 1 / 2) * t * μ.real A * err + μ.real A := by
  set τ := shortestReturn μ A; set ρ := potentialWell μ A
  have ht0 : 0 ≤ t := (Nat.cast_nonneg (α := ℝ) τ).trans ht_ge
  have hρ0 := potentialWell_nonneg μ A; have hρ1 := potentialWell_le_one μ A
  set frac := t - Nat.floor t; have hfrac0 : 0 ≤ frac := sub_nonneg.mpr (Nat.floor_le ht0)
  have hhit := smallTime_tail_prod_combine hstat hAm hA0 (by linarith) herr hA_le hPR ht_ge ht_le
    (t₀ := frac) hfrac0 (abs_hittingTime_sub_exp_le hstat hAm (Nat.cast_nonneg τ) (s := frac)
      hfrac0)
  rw [show frac + ((Nat.floor t : ℝ) - τ) = t - τ by dsimp [frac]; ring, Nat.floor_natCast]
    at hhit
  set q := (μ[|A]).real (hittingTimeGtReal A t); set r := μ.real (hittingTimeGtReal A t)
  have htri := abs_add_le (q - ρ * r) (ρ * (r - Real.exp (-ρ * μ.real A * (t - τ))))
  rw [show q - ρ * r + ρ * (r - Real.exp (-ρ * μ.real A * (t - τ))) = q - ρ * Real.exp (-ρ *
      μ.real A * (t - τ)) by ring, abs_mul, abs_of_nonneg hρ0] at htri
  have hA_nn : 0 ≤ μ.real A := measureReal_nonneg; have h2C : 0 ≤ 2 * C + 1 / 2 := by linarith
  nlinarith [sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t), mul_le_mul_of_nonneg_left hhit hρ0,
    mul_le_of_le_one_left (show (0 : ℝ) ≤ (τ : ℝ) * μ.real A + frac * μ.real A +
      (2 * C + 1 / 2) * t * μ.real A * err by positivity) hρ1, hPR t ht_ge]
private lemma inv_half_lt_of_mul_lt (hstat : IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A) (hA0 : μ A ≠ 0)
    (hmul : μ.real A * (shortestReturn μ A : ℝ) < 1 / 2) :
    μ.real A < 1 ∧ (shortestReturn μ A : ℝ) < (2 * μ.real A)⁻¹ :=
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  ⟨(measureReal_lt_half_of_mul_shortestReturn_lt_half hstat hAm hA0 hmul).trans (by norm_num),
    by rw [← one_div, lt_div_iff₀ (by positivity)]; linarith⟩
end SmallTimeEngine

/-! ### Theorem 1 (`\label{theo:correct}`) Small-$t$ Main Approximations -/
section Theorem1Variables
variable {α : Type*} [MeasurableSpace α] [ms : MeasurableSingletonClass α]
  {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
include ms
private abbrev smallApproxProp (C_hit C_const C_ret : ℝ) (μ : Measure (ℕ → α)) {n : ℕ}
    (w : Fin n → α) (err : ℝ) : Prop := let A := wordCylinder w
  (∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real (hittingTimeGtReal A t) - Real.exp
    (-potentialWell μ A * μ.real A * t)| ≤ C_hit * ((shortestReturn μ A : ℝ) * μ.real A +
      t * μ.real A * err)) ∧ (∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real
    (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A * t)| ≤ C_const * err) ∧
  (∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → t ≤ (2 * μ.real A)⁻¹ → |(μ[|A]).real
    (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
      (t - (shortestReturn μ A : ℝ)))| ≤ C_ret * err)
variable (hstat : IsStationaryProcess (coordProcess α) μ)
include hstat
private lemma smallApprox_bundle {n : ℕ} (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0)
    {C D E₀ err C_hit C_const C_ret : ℝ} (hC : 4 ≤ C) (herr : 0 ≤ err)
    (hA_E₀ : μ.real (wordCylinder w) ≤ E₀ * err) (hE₀ : E₀ ≤ 1)
    (hτ : (shortestReturn μ (wordCylinder w) : ℝ) * μ.real (wordCylinder w) ≤ D * err)
    (hPR : ∀ s : ℝ, (shortestReturn μ (wordCylinder w) : ℝ) ≤ s → let A := wordCylinder w
      |(μ[|A]).real (hittingTimeGtReal A s) - potentialWell μ A * μ.real (hittingTimeGtReal A s)|
        ≤ C * err) (hChit : 2 * C + 1 / 2 ≤ C_hit)
    (hCconst : (2 * C + 1 / 2) * (D + 1 / 2) ≤ C_const) (hCret : 2 * C + D + E₀ + 1 / 4 ≤ C_ret) :
    smallApproxProp C_hit C_const C_ret μ w err :=
  have hAm := measurableSet_wordCylinder w; have hA_le := hA_E₀.trans (mul_le_of_le_one_left herr
    hE₀); ⟨fun _ ht0 htl ↦ (abs_hittingTimeGtReal_sub_exp_le_of_bound hstat hAm hA0 hC herr hA_le
      hPR ht0 htl).trans (mul_le_mul_of_nonneg_right hChit (by positivity)),
   fun _ ht0 htl ↦ (abs_hittingTimeGtReal_sub_exp_le_of_mul_bound hstat hAm hA0 hC herr hA_le hτ
      hPR ht0 htl).trans (mul_le_mul_of_nonneg_right hCconst herr), fun t htg htl ↦ by
    have h2C : 0 ≤ (2 * C + 1 / 2) * err := mul_nonneg (by linarith) herr
    nlinarith [abs_cond_hittingTimeGtReal_sub_exp_le_of_bound hstat hAm hA0 hC herr hA_le hPR htg
      htl, mul_le_mul_of_nonneg_left (mul_measureReal_le_half hA0 htl) h2C,
      mul_le_mul_of_nonneg_right hCret herr]⟩
private lemma psi_bundle (hψ : IsProcessPsiMixing (coordProcess α) μ) {n : ℕ}
    (hn : psiThreshold μ ≤ n) (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0) :
    smallApproxProp (psiSmallHitConst μ)
      (20 * psiMixingConst μ + 85 / 4) (psiSmallRetConst μ) μ w (psiError μ w) :=
  have := two_mul_psiMixingDelay_lt_psiThreshold hψ; have := one_le_psiMixingConst μ
  smallApprox_bundle hstat w hA0 (C := 4 * (psiMixingConst μ + 1)) (D := 2) (E₀ := 1)
    (by linarith) (psiError_nonneg μ w) ((one_mul (psiError μ w)).symm ▸ measureReal_le_psiError
      hstat (by omega) w) le_rfl (mul_comm (μ.real _) _ ▸ mul_shortestReturn_le_two_mul_psiError
      hstat hψ hn w hA0) (fun _ ↦ abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_psi hstat hψ
      hn w hA0) (by rw [psiSmallHitConst_def]; linarith) (by linarith)
    (by rw [psiSmallRetConst_def]; linarith)
private lemma phi_bundle_of {n : ℕ} (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0) {err : ℝ}
    (herr : 0 ≤ err) (hA_half : μ.real (wordCylinder w) ≤ 1 / 2 * err)
    (hτ : (shortestReturn μ (wordCylinder w) : ℝ) * μ.real (wordCylinder w) ≤ err)
    (hPR : ∀ s : ℝ, (shortestReturn μ (wordCylinder w) : ℝ) ≤ s → let A := wordCylinder w
      |(μ[|A]).real (hittingTimeGtReal A s) - potentialWell μ A * μ.real (hittingTimeGtReal A s)|
        ≤ 4 * err) : smallApproxProp phiSmallHitConst (51 / 4) phiSmallRetConst μ w err :=
  smallApprox_bundle hstat w hA0 (C := 4) (D := 1) (E₀ := 1 / 2) le_rfl herr hA_half (by norm_num)
    ((one_mul err).symm ▸ hτ) hPR (by rw [phiSmallHitConst_def]; norm_num) (by norm_num)
    (by rw [phiSmallRetConst_def]; norm_num)
private lemma phi_le_bundle (hphi : IsProcessPhiMixing (coordProcess α) μ) {n : ℕ} (hn1 : 1 ≤ n)
    (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0) (hAlt : μ.real (wordCylinder w) < 1)
    (hnA : secondOrderReturnTime μ (wordCylinder w) ≤ n + 1) :
    smallApproxProp phiSmallHitConst (51 / 4) phiSmallRetConst μ w (phiError μ w) :=
  have hne := nonempty_escapingReturnSet_of_isProcessPhiMixing hstat hphi w
    (ENNReal.toReal_pos hA0 (measure_ne_top μ _)) hAlt
  phi_bundle_of hstat w hA0 (phiError_nonneg μ w) (measureReal_le_half_phiError hstat hn1 w hA0
    hne) (mul_comm (μ.real _) _ ▸ mul_shortestReturn_le_phiError hstat w hne) (fun _ ↦
    abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_of_secondOrderReturnTime_le hstat hphi
      hn1 w hA0 hnA)
private lemma phi_repaired_bundle (hphi : IsProcessPhiMixing (coordProcess α) μ) {n : ℕ}
    (hn1 : 1 ≤ n) (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0)
    (hAlt : μ.real (wordCylinder w) < 1) :
    smallApproxProp phiSmallHitConst (51 / 4) phiSmallRetConst μ w (repairedPhiError μ w) :=
  have hne := nonempty_escapingReturnSet_of_isProcessPhiMixing hstat hphi w
    (ENNReal.toReal_pos hA0 (measure_ne_top μ _)) hAlt
  phi_bundle_of hstat w hA0 (repairedPhiError_nonneg μ w) (measureReal_le_half_repairedPhiError
    hstat hn1 w hA0 hne) (mul_comm (μ.real _) _ ▸ mul_shortestReturn_le_repairedPhiError hstat w
    hne) fun _ hs ↦ (abs_cond_hittingTimeGtReal_sub_potentialWell_mul_le_phi_repaired hstat hphi
      hn1 w hA0 hs).trans (by
        rw [repairedPhiError_def]; nlinarith [phiMixingCoeff_nonneg (coordProcess α) μ n,
          measureReal_nonneg (μ := μ) (s := wordCylinder w)])
/-- Small-$t$ hitting-time approximation under $\psi$-mixing (`Theorem \ref{theo:correct}`(1)). -/
theorem abs_hittingTimeGtReal_sub_exp_le_psi_small (hψ : IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ (2 * μ.real (wordCylinder w))⁻¹) :
    let A := wordCylinder w
    |μ.real (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A * t)| ≤
      psiSmallHitConst μ * ((shortestReturn μ A : ℝ) * μ.real A + t * μ.real A * psiError μ w) :=
  (psi_bundle hstat hψ hn w hA0).1 t ht0 ht_le
/-- Wave-2 small-$t$ $\psi$-mixing bound `(20 * M + 85 / 4) * psiError μ w`. -/
theorem abs_hittingTimeGtReal_sub_exp_le_psi_small_const
    (hψ : IsProcessPsiMixing (coordProcess α) μ) {n : ℕ} (hn : psiThreshold μ ≤ n)
    (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_le : t ≤ (2 * μ.real (wordCylinder w))⁻¹) : let A := wordCylinder w
    |μ.real (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A * t)| ≤
      (20 * psiMixingConst μ + 85 / 4) * psiError μ w :=
  (psi_bundle hstat hψ hn w hA0).2.1 t ht0 ht_le
/-- Small-$t$ return-time approximation under $\psi$-mixing (`Theorem \ref{theo:correct}`(2)). -/
theorem abs_cond_hittingTimeGtReal_sub_exp_le_psi_small
    (hψ : IsProcessPsiMixing (coordProcess α) μ) {n : ℕ} (hn : psiThreshold μ ≤ n)
    (w : Fin n → α) (hA0 : μ (wordCylinder w) ≠ 0)
    {t : ℝ} (ht_ge : (shortestReturn μ (wordCylinder w) : ℝ) ≤ t)
    (ht_le : t ≤ (2 * μ.real (wordCylinder w))⁻¹) : let A := wordCylinder w
    |(μ[|A]).real (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A *
      μ.real A * (t - (shortestReturn μ A : ℝ)))| ≤ psiSmallRetConst μ * psiError μ w :=
  (psi_bundle hstat hψ hn w hA0).2.2 t ht_ge ht_le
/-- Full `Theorem \ref{theo:correct}` small-$t$ statement under $\psi$-mixing. -/
theorem theo_correct_small_psi (hψ : IsProcessPsiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    let n₀ := hittingApproxThreshold μ (psiThreshold μ)
    psiThreshold μ ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      let A := wordCylinder w; (shortestReturn μ A : ℝ) < (2 * μ.real A)⁻¹ ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real (hittingTimeGtReal A t) -
        Real.exp (-potentialWell μ A * μ.real A * t)| ≤ psiSmallHitConst μ *
          ((shortestReturn μ A : ℝ) * μ.real A + t * μ.real A * psiError μ w)) ∧
      (∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → t ≤ (2 * μ.real A)⁻¹ → |(μ[|A]).real
        (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
          (t - (shortestReturn μ A : ℝ)))| ≤ psiSmallRetConst μ * psiError μ w) :=
  let ⟨hn0, hmul⟩ := hittingApproxThreshold_psiMixing_spec hstat hψ hatom
  ⟨hn0, fun n hn w hA0 ↦
    let p := inv_half_lt_of_mul_lt hstat (measurableSet_wordCylinder w) hA0 (hmul n hn w hA0)
    let h := psi_bundle hstat hψ (hn0.trans hn) w hA0
    ⟨p.2, h.1, h.2.2⟩⟩
/-- Small-$t$ hitting-time approximation under $\phi$-mixing when `n_A ≤ n + 1`. -/
theorem abs_hittingTimeGtReal_sub_exp_le_phi_small_of_le
    (hphi : IsProcessPhiMixing (coordProcess α) μ) {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (wordCylinder w) ≠ 0) (hAlt : μ.real (wordCylinder w) < 1)
    (hnA : secondOrderReturnTime μ (wordCylinder w) ≤ n + 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_le : t ≤ (2 * μ.real (wordCylinder w))⁻¹) : let A := wordCylinder w
    |μ.real (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A * t)| ≤
      phiSmallHitConst * ((shortestReturn μ A : ℝ) * μ.real A + t * μ.real A * phiError μ w) :=
  (phi_le_bundle hstat hphi hn1 w hA0 hAlt hnA).1 t ht0 ht_le
/-- Wave-2 small-$t$ $\phi$-mixing bound `(51 / 4) * phiError μ w` when `n_A ≤ n + 1`. -/
theorem abs_hittingTimeGtReal_sub_exp_le_phi_small_const_of_le
    (hphi : IsProcessPhiMixing (coordProcess α) μ) {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (wordCylinder w) ≠ 0) (hAlt : μ.real (wordCylinder w) < 1)
    (hnA : secondOrderReturnTime μ (wordCylinder w) ≤ n + 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_le : t ≤ (2 * μ.real (wordCylinder w))⁻¹) : let A := wordCylinder w
    |μ.real (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A * t)| ≤
      (51 / 4 : ℝ) * phiError μ w :=
  (phi_le_bundle hstat hphi hn1 w hA0 hAlt hnA).2.1 t ht0 ht_le
/-- Small-$t$ return-time approximation under $\phi$-mixing when `n_A ≤ n + 1`. -/
theorem abs_cond_hittingTimeGtReal_sub_exp_le_phi_small_of_le
    (hphi : IsProcessPhiMixing (coordProcess α) μ) {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (wordCylinder w) ≠ 0) (hAlt : μ.real (wordCylinder w) < 1)
    (hnA : secondOrderReturnTime μ (wordCylinder w) ≤ n + 1) {t : ℝ}
    (ht_ge : (shortestReturn μ (wordCylinder w) : ℝ) ≤ t)
    (ht_le : t ≤ (2 * μ.real (wordCylinder w))⁻¹) : let A := wordCylinder w
    |(μ[|A]).real (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A *
      μ.real A * (t - (shortestReturn μ A : ℝ)))| ≤ phiSmallRetConst * phiError μ w :=
  (phi_le_bundle hstat hphi hn1 w hA0 hAlt hnA).2.2 t ht_ge ht_le
/-- Full `Theorem \ref{theo:correct}` small-$t$ statement under complete-grammar $\phi$-mixing. -/
theorem theo_correct_small_phi_completeGrammar (hphi : IsProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1)
    (hcg : ∀ (m : ℕ) (u : Fin m → α), μ (wordCylinder u) ≠ 0) :
    let n₀ := hittingApproxThreshold μ 1
    1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → α),
      let A := wordCylinder w; (shortestReturn μ A : ℝ) < (2 * μ.real A)⁻¹ ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real (hittingTimeGtReal A t) -
        Real.exp (-potentialWell μ A * μ.real A * t)| ≤ phiSmallHitConst *
          ((shortestReturn μ A : ℝ) * μ.real A + t * μ.real A * phiError μ w)) ∧
      (∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → t ≤ (2 * μ.real A)⁻¹ → |(μ[|A]).real
        (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
          (t - (shortestReturn μ A : ℝ)))| ≤ phiSmallRetConst * phiError μ w) :=
  let ⟨hn0, hmul⟩ := hittingApproxThreshold_completeGrammar_spec hstat hphi hatom hcg
  ⟨hn0, fun n hn w ↦
    let p := inv_half_lt_of_mul_lt hstat (measurableSet_wordCylinder w) (hcg n w)
      (hmul n hn w (hcg n w))
    let h := phi_le_bundle hstat hphi (hn0.trans hn) w (hcg n w) p.1
      (secondOrderReturnTime_le_succ_of_completeGrammar hstat hcg (hn0.trans hn) w p.1)
    ⟨p.2, h.1, h.2.2⟩⟩
/-- Repaired small-$t$ hitting-time approximation under $\phi$-mixing without complete grammar. -/
theorem abs_hittingTimeGtReal_sub_exp_le_phi_small_repaired
    (hphi : IsProcessPhiMixing (coordProcess α) μ) {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (wordCylinder w) ≠ 0) (hAlt : μ.real (wordCylinder w) < 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_le : t ≤ (2 * μ.real (wordCylinder w))⁻¹) : let A := wordCylinder w
    |μ.real (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A * t)| ≤
      phiSmallHitConst *
        ((shortestReturn μ A : ℝ) * μ.real A + t * μ.real A * repairedPhiError μ w) :=
  (phi_repaired_bundle hstat hphi hn1 w hA0 hAlt).1 t ht0 ht_le
/-- Wave-2 repaired small-$t$ $\phi$-mixing bound `(51 / 4) * repairedPhiError μ w`. -/
theorem abs_hittingTimeGtReal_sub_exp_le_phi_small_const_repaired
    (hphi : IsProcessPhiMixing (coordProcess α) μ) {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (wordCylinder w) ≠ 0) (hAlt : μ.real (wordCylinder w) < 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_le : t ≤ (2 * μ.real (wordCylinder w))⁻¹) : let A := wordCylinder w
    |μ.real (hittingTimeGtReal A t) - Real.exp (-potentialWell μ A * μ.real A * t)| ≤
      (51 / 4 : ℝ) * repairedPhiError μ w :=
  (phi_repaired_bundle hstat hphi hn1 w hA0 hAlt).2.1 t ht0 ht_le
/-- Repaired small-$t$ return-time approximation under $\phi$-mixing without complete grammar. -/
theorem abs_cond_hittingTimeGtReal_sub_exp_le_phi_small_repaired
    (hphi : IsProcessPhiMixing (coordProcess α) μ) {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (wordCylinder w) ≠ 0) (hAlt : μ.real (wordCylinder w) < 1) {t : ℝ}
    (ht_ge : (shortestReturn μ (wordCylinder w) : ℝ) ≤ t)
    (ht_le : t ≤ (2 * μ.real (wordCylinder w))⁻¹) : let A := wordCylinder w
    |(μ[|A]).real (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A *
      μ.real A * (t - (shortestReturn μ A : ℝ)))| ≤ phiSmallRetConst * repairedPhiError μ w :=
  (phi_repaired_bundle hstat hphi hn1 w hA0 hAlt).2.2 t ht_ge ht_le
/-- Full repaired `Theorem \ref{theo:correct}` small-$t$ statement under general $\phi$-mixing. -/
theorem theo_correct_small_phi_repaired (hphi : IsProcessPhiMixing (coordProcess α) μ)
    (hunif : ∃ N : ℕ, ∀ n ≥ N, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      μ.real (wordCylinder w) * (shortestReturn μ (wordCylinder w) : ℝ) < 1 / 2) :
    let n₀ := hittingApproxThreshold μ 1
    1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (w : Fin n → α), μ (wordCylinder w) ≠ 0 →
      let A := wordCylinder w; (shortestReturn μ A : ℝ) < (2 * μ.real A)⁻¹ ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ (2 * μ.real A)⁻¹ → |μ.real (hittingTimeGtReal A t) -
        Real.exp (-potentialWell μ A * μ.real A * t)| ≤ phiSmallHitConst *
          ((shortestReturn μ A : ℝ) * μ.real A + t * μ.real A * repairedPhiError μ w)) ∧
      (∀ t : ℝ, (shortestReturn μ A : ℝ) ≤ t → t ≤ (2 * μ.real A)⁻¹ → |(μ[|A]).real
        (hittingTimeGtReal A t) - potentialWell μ A * Real.exp (-potentialWell μ A * μ.real A *
          (t - (shortestReturn μ A : ℝ)))| ≤ phiSmallRetConst * repairedPhiError μ w) :=
  let ⟨hn0, hmul⟩ := hittingApproxThreshold_spec_of_exists μ 1 hunif
  ⟨hn0, fun n hn w hA0 ↦
    let p := inv_half_lt_of_mul_lt hstat (measurableSet_wordCylinder w) hA0 (hmul n hn w hA0)
    let h := phi_repaired_bundle hstat hphi (hn0.trans hn) w hA0 p.1
    ⟨p.2, h.1, h.2.2⟩⟩
end Theorem1Variables

/-! ### Remark 5 and Remark 6 sharpness on `fairCoinMeasure` -/
private lemma allTrue_mem_shift_iff {n k : ℕ} (y : ℕ → Bool) :
    y ∈ (TauCeti.Probability.shift Bool)^[k] ⁻¹' wordCylinder (fun _ : Fin n ↦ true) ↔
      ∀ i : Fin n, y (k + i.val) = true := by
  simp [mem_wordCylinder_iff, TauCeti.Probability.shift_iterate_apply, Nat.add_comm]
private lemma allTrue_inter_shift_one {n : ℕ} (hn : 1 ≤ n) :
    wordCylinder (fun _ : Fin n ↦ true) ∩ (TauCeti.Probability.shift Bool)^[1] ⁻¹'
      wordCylinder (fun _ : Fin n ↦ true) = wordCylinder (fun _ : Fin (n + 1) ↦ true) := by
  ext y; simp only [Set.mem_inter_iff, mem_wordCylinder_iff, allTrue_mem_shift_iff]
  exact ⟨fun ⟨h1, h2⟩ i ↦ (lt_or_ge i.val n).elim (fun hi ↦ h1 ⟨_, hi⟩) fun hi ↦ by
    simpa [show 1 + (i.val - 1) = i.val by omega] using h2 ⟨i.val - 1, by omega⟩, fun h ↦
    ⟨fun i ↦ h ⟨i.val, by omega⟩, fun i ↦ by simpa [Nat.add_comm] using h ⟨i.val + 1, by omega⟩⟩⟩
/-- Shortest return time of the all-`true` `n`-cylinder under `fairCoinMeasure` is `1`. -/
theorem shortestReturn_allTrue_fairCoinMeasure {n : ℕ} (hn : 1 ≤ n) :
    shortestReturn fairCoinMeasure (wordCylinder (fun _ : Fin n ↦ true)) = 1 := by
  set w : Fin n → Bool := fun _ ↦ true
  refine le_antisymm ?_ (shortestReturn_pos
    (measurePreserving_shift_of_isStationaryProcess isStationaryProcess_fairCoinMeasure)
    (measurableSet_wordCylinder w) (measure_wordCylinder_fairCoinMeasure_ne_zero w))
  rw [shortestReturn_def]
  refine Nat.sInf_le ⟨le_rfl, ?_⟩
  rw [measureReal_def, cond_apply (measurableSet_wordCylinder w) fairCoinMeasure,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    allTrue_inter_shift_one hn, measureReal_wordCylinder_fairCoinMeasure,
    measureReal_wordCylinder_fairCoinMeasure]; positivity
/-- Potential well of the all-`true` `n`-cylinder under `fairCoinMeasure` is `1 / 2`. -/
theorem potentialWell_allTrue_fairCoinMeasure {n : ℕ} (hn : 1 ≤ n) :
    potentialWell fairCoinMeasure (wordCylinder (fun _ : Fin n ↦ true)) = 1 / 2 := by
  set w : Fin n → Bool := fun _ ↦ true
  have h1 := one_sub_potentialWell_eq (measurePreserving_shift_of_isStationaryProcess
    isStationaryProcess_fairCoinMeasure) (measurableSet_wordCylinder w)
    (measure_wordCylinder_fairCoinMeasure_ne_zero w)
  rw [shortestReturn_allTrue_fairCoinMeasure hn, allTrue_inter_shift_one hn,
    measureReal_wordCylinder_fairCoinMeasure, measureReal_wordCylinder_fairCoinMeasure, pow_succ,
    mul_div_cancel_left₀ _ (by positivity)] at h1; linarith
private lemma allTrue_escape_not_shift {n j : ℕ} (hj1 : 1 < j) (hjn : j ≤ n) {y : ℕ → Bool}
    (hyA : y ∈ wordCylinder (fun _ : Fin n ↦ true)) (hy1 : y ∉
      (TauCeti.Probability.shift Bool)^[1] ⁻¹' wordCylinder (fun _ : Fin n ↦ true))
    (hyj : y ∈ (TauCeti.Probability.shift Bool)^[j] ⁻¹' wordCylinder (fun _ : Fin n ↦ true)) :
    False := hy1 ((allTrue_mem_shift_iff y).mpr fun i ↦ (lt_or_eq_of_le (show 1 + i.val ≤ n by
  omega)).elim (fun hin ↦ mem_wordCylinder_iff.mp hyA ⟨_, hin⟩) fun hin ↦ by
  simpa [show j + (n - j) = 1 + i.val by omega] using
    (allTrue_mem_shift_iff y).mp hyj ⟨n - j, by omega⟩)
/-- Second-order return time of `b^n` under `fairCoinMeasure` is `n + 1` (correcting Remark 5
L534 `n_{A_n} = n` in `arXiv:2101.12381v1`). -/
theorem secondOrderReturnTime_allTrue_fairCoinMeasure {n : ℕ} (hn : 1 ≤ n) :
    secondOrderReturnTime fairCoinMeasure (wordCylinder (fun _ : Fin n ↦ true)) = n + 1 := by
  set fc := fairCoinMeasure; let sh := TauCeti.Probability.shift Bool
  let w : Fin n → Bool := fun _ ↦ true; set A := wordCylinder w
  have hAm := measurableSet_wordCylinder w; have hτ1 := shortestReturn_allTrue_fairCoinMeasure hn
  let u : Fin (2 * n + 1) → Bool := fun i ↦ decide (i.val ≠ n)
  have hu_sub : wordCylinder u ⊆ A ∩ ((sh^[1] ⁻¹' A)ᶜ ∩ sh^[n + 1] ⁻¹' A) := fun y hy ↦
    have hyu := mem_wordCylinder_iff.mp hy
    ⟨mem_wordCylinder_iff.mpr fun i ↦ by simpa [u, i.isLt.ne] using hyu ⟨i.val, by omega⟩,
     fun hm ↦ absurd ((allTrue_mem_shift_iff y).mp hm ⟨n - 1, by omega⟩) (by
       simpa [u, show 1 + (n - 1) = n by omega] using hyu ⟨n, by omega⟩),
     (allTrue_mem_shift_iff y).mpr fun i ↦ by
       simpa [u, show n + 1 + i.val ≠ n by omega] using hyu ⟨n + 1 + i.val, by omega⟩⟩
  have hmem : n + 1 ∈ escapingReturnSet fc A := mem_escapingReturnSet_iff.mpr ⟨by omega, by
    have hpos_i := (ENNReal.toReal_pos (measure_wordCylinder_fairCoinMeasure_ne_zero u)
      (measure_ne_top _ _)).trans_le (measureReal_mono hu_sub)
    rw [measureReal_inter_eq_mul_cond fc hAm
      (measure_wordCylinder_fairCoinMeasure_ne_zero w)] at hpos_i
    rw [hτ1]; exact pos_of_mul_pos_right hpos_i measureReal_nonneg⟩
  rw [secondOrderReturnTime_def]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨n + 1, hmem⟩ fun j hj ↦ not_lt.mp fun hlt ↦ by
    have hempty : wordCylinder w ∩ ((sh^[1] ⁻¹' A)ᶜ ∩ sh^[j] ⁻¹' A) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨ha, h1, hj'⟩ ↦ allTrue_escape_not_shift
        (hτ1 ▸ mem_escapingReturnSet_gt_shortestReturn hj) (by omega) ha h1 hj'
    have hpos := (mem_escapingReturnSet_iff.mp hj).2
    rw [hτ1, measureReal_def, cond_apply hAm fc, hempty, measure_empty, mul_zero,
      ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos)
/-- Under `fairCoinMeasure`, `psiError` for the all-`true` `n`-word equals `n * (1 / 2) ^ n`. -/
theorem psiError_allTrue_fairCoinMeasure {n : ℕ} (hn : 1 ≤ n) :
    psiError fairCoinMeasure (fun _ : Fin n ↦ true) = (n : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [psiError_def, secondOrderReturnTime_allTrue_fairCoinMeasure hn,
    psiMixingDelay_fairCoinMeasure, tsub_zero, wordSuffix_of_lt _ (Nat.lt_succ_self n),
    measureReal_wordCylinder_fairCoinMeasure, psiMixingCoeff_fairCoinMeasure hn,
    ENNReal.toReal_zero, add_zero]
/-- For `n ≥ 2`, `(fairCoinMeasure[|A_n]).real (hittingTimeGtReal A_n (n - 1)) = 1 / 2`. -/
theorem cond_measureReal_hittingTimeGtReal_allTrue_fairCoinMeasure {n : ℕ} (hn : 2 ≤ n) :
    let w : Fin n → Bool := fun _ ↦ true; let A := wordCylinder w
    (fairCoinMeasure[|A]).real (hittingTimeGtReal A ((n : ℝ) - 1)) = 1 / 2 := by
  intro w A; have hAm := measurableSet_wordCylinder w; rw [show ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ)
    by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one], hittingTimeGtReal_natCast]
  have hinter : A ∩ {y | ((n - 1 : ℕ) : ℕ∞) < hittingTime A y} =
      A ∩ {y | ((1 : ℕ) : ℕ∞) < hittingTime A y} := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hittingTime_gt_iff]
    exact ⟨fun ⟨hyA, h⟩ ↦ ⟨hyA, fun j hj1 _ ↦ h j hj1 (by omega)⟩, fun ⟨hyA, h⟩ ↦ ⟨hyA, fun j
      hj1 _ ↦ (eq_or_lt_of_le hj1).elim (fun h1 ↦ h1 ▸ h 1 le_rfl le_rfl) fun hj2 hyj ↦
        allTrue_escape_not_shift hj2 (by omega) hyA (h 1 le_rfl le_rfl) hyj⟩⟩
  rw [measureReal_def, cond_apply hAm fairCoinMeasure, hinter, ← cond_apply hAm fairCoinMeasure,
    ← measureReal_def, Nat.cast_one, show (1 : ℕ∞) = (shortestReturn fairCoinMeasure A : ℕ∞) by
      rw [shortestReturn_allTrue_fairCoinMeasure (by omega)]; rfl, ← potentialWell_def,
    potentialWell_allTrue_fairCoinMeasure (by omega)]
/-- Remark 5 and Remark 6 sharpness on `fairCoinMeasure` for `n ≥ 2`. -/
theorem remark5_fairCoinMeasure_sharpness {n : ℕ} (hn : 2 ≤ n) :
    let w : Fin n → Bool := fun _ ↦ true; let A := wordCylinder w
    fairCoinMeasure.real A = (1 / 2 : ℝ) ^ n ∧ shortestReturn fairCoinMeasure A = 1 ∧
      potentialWell fairCoinMeasure A = 1 / 2 ∧ secondOrderReturnTime fairCoinMeasure A = n + 1 ∧
      psiError fairCoinMeasure w = (n : ℝ) * (1 / 2 : ℝ) ^ n ∧
      |(fairCoinMeasure[|A]).real (hittingTimeGtReal A ((n : ℝ) - 1)) -
          potentialWell fairCoinMeasure A * Real.exp (-potentialWell fairCoinMeasure A *
            fairCoinMeasure.real A * (((n : ℝ) - 1) - (shortestReturn fairCoinMeasure A : ℝ)))| =
        (1 / 2 : ℝ) * (1 - Real.exp (-(((n : ℝ) - 2) / (2 : ℝ) ^ (n + 1)))) ∧
      (1 / 16 : ℝ) * ((n : ℝ) - 2) * (1 / 2 : ℝ) ^ n ≤
        |(fairCoinMeasure[|A]).real (hittingTimeGtReal A ((n : ℝ) - 1)) -
          potentialWell fairCoinMeasure A * Real.exp (-potentialWell fairCoinMeasure A *
            fairCoinMeasure.real A * (((n : ℝ) - 1) - (shortestReturn fairCoinMeasure A : ℝ)))| ∧
      |(fairCoinMeasure[|A]).real (hittingTimeGtReal A ((n : ℝ) - 1)) -
          potentialWell fairCoinMeasure A * Real.exp (-potentialWell fairCoinMeasure A *
            fairCoinMeasure.real A * (((n : ℝ) - 1) - (shortestReturn fairCoinMeasure A : ℝ)))| ≤
        psiSmallRetConst fairCoinMeasure * psiError fairCoinMeasure w := by
  intro w A; have hn1 : 1 ≤ n := (by omega); have hn2 : (2 : ℝ) ≤ n := mod_cast hn
  have hmeas := measureReal_wordCylinder_fairCoinMeasure w
  have hτ := shortestReturn_allTrue_fairCoinMeasure hn1; have hρ :=
    potentialWell_allTrue_fairCoinMeasure hn1
  set x : ℝ := ((n : ℝ) - 2) / (2 : ℝ) ^ (n + 1); have harg_nn : 0 ≤ x := by positivity
  have hx_eq : x = ((n : ℝ) - 2) * (1 / 2 : ℝ) ^ n / 2 := by
    dsimp [x]; rw [pow_succ, div_pow, one_pow]; ring
  set d := |(fairCoinMeasure[|A]).real (hittingTimeGtReal A ((n : ℝ) - 1)) -
    potentialWell fairCoinMeasure A * Real.exp (-potentialWell fairCoinMeasure A *
      fairCoinMeasure.real A * (((n : ℝ) - 1) - (shortestReturn fairCoinMeasure A : ℝ)))|
  have hdiff_eq : d = (1 / 2 : ℝ) * (1 - Real.exp (-x)) := by
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg_nn); dsimp only [d, A, w]
    rw [cond_measureReal_hittingTimeGtReal_allTrue_fairCoinMeasure hn, hρ, hmeas, hτ,
      Nat.cast_one, show -(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * ((n : ℝ) - 1 - 1) = -x by linarith,
      show (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.exp (-x) = (1 / 2 : ℝ) * (1 - Real.exp (-x)) by ring,
      abs_of_nonneg (by linarith)]
  have hpow_nat : n - 1 ≤ 2 ^ (n - 1) := (Nat.lt_two_pow_self (n := n - 1)).le
  have hx_le1 : x ≤ 1 := (div_le_one (by positivity)).mpr (by simpa [Nat.cast_sub hn] using
    (mod_cast (by omega : n - 2 ≤ n - 1).trans (hpow_nat.trans (Nat.pow_le_pow_right
      (by decide : 0 < 2) (by omega))) : ((n - 2 : ℕ) : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ)))
  have hlo : (1 / 16 : ℝ) * ((n : ℝ) - 2) * (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) * (1 - Real.exp (-x))
    := (show (1 / 16 : ℝ) * ((n : ℝ) - 2) * (1 / 2 : ℝ) ^ n = 1 / 2 * (x / 4) by linarith) ▸ by
    nlinarith [(abs_le.mp (abs_one_sub_exp_neg_sub_le harg_nn)).1, show x ^ 2 ≤ x by nlinarith]
  have h2eq : (2 * (1 / 2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ (n - 1) := by
    rw [mul_inv, one_div, inv_pow, inv_inv, inv_mul_eq_iff_eq_mul₀ (by norm_num), ← pow_succ',
      Nat.sub_add_cancel hn1]
  exact ⟨hmeas, hτ, hρ, secondOrderReturnTime_allTrue_fairCoinMeasure hn1,
    psiError_allTrue_fairCoinMeasure hn1, hdiff_eq, hdiff_eq ▸ hlo,
    abs_cond_hittingTimeGtReal_sub_exp_le_psi_small isStationaryProcess_fairCoinMeasure
      isProcessPsiMixing_fairCoinMeasure (psiThreshold_fairCoinMeasure.symm ▸ hn1) w
      (measure_wordCylinder_fairCoinMeasure_ne_zero w) (t := (n : ℝ) - 1)
      (by rw [hτ, Nat.cast_one]; linarith)
      (by rw [hmeas, h2eq, ← Nat.cast_one, ← Nat.cast_sub hn1]; exact_mod_cast hpow_nat)⟩
end Papers.arxiv_2101_12381
end
