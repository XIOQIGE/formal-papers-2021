module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2106_12677.CensoringMAR

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# IPCW Doubly-Robust and Restricted-Window Estimating Equations

Formalization under standard Lean axioms of IPCW doubly-robust and restricted-window unbiasedness,
consistency, and asymptotic Gaussian normality (§7.1–§7.2, §9) of Judith J. Lok, *Optimal
estimation of coarse structural nested mean models with application to initiating ART in HIV
infected patients* (`arXiv:2106.12677`).

## Main declarations

* `estFnGIPCW`, `estFnGStarWindowIPCW`, `estFnGWindowIPCW`, `IsCorrectOutcomeModelWindow`,
  `memLp_estFnGStarIPCW`, `theorem_IPCW_GWindow_DR_unbiased`, `theorem_IPCW_DR_unbiased`,
  `theorem_IPCW_DR_consistent_and_asymptotic_normal`, `theorem_IPCW_G_unbiased`,
  `theorem_IPCW_GWindow_unbiased`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_12677

/-! ### 1. IPCW Doubly-Robust, Restricted-Window, Pooled Censoring, and Outcome Moments -/

section IPCWEstimatingEquations
variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Non-doubly-robust IPCW estimating function `G` (IPCW version of Theorem `\ref{see}`, §7.1). -/
def estFnGIPCW {p : ℕ} (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) →
      EuclideanSpace ℝ (Fin p)) (C : ℕ → Ω → Bool) (w : ℕ → ℕ → Ω → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  estFnGStarIPCW sys γ pMod (fun _ _ _ ↦ 0) q C w ψ ω
lemma estFnGIPCW_def {p : ℕ}
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) →
      EuclideanSpace ℝ (Fin p)) (C : ℕ → Ω → Bool) (w : ℕ → ℕ → Ω → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    estFnGIPCW sys γ pMod q C w ψ ω = estFnGStarIPCW sys γ pMod (fun _ _ _ ↦ 0) q C w ψ ω := rfl

/-- Restricted-window IPCW doubly-robust estimating function over
`k ∈ Icc (max (m + 1) rMin) (min (m + rMax) (K + 1))` (§9). -/
def estFnGStarWindowIPCW (rMin rMax : ℕ)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) (eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)) (C : ℕ → Ω → Bool)
    (w : ℕ → ℕ → Ω → ℝ) (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : EuclideanSpace ℝ (Fin p) := by
  classical
  exact ∑ m ∈ Finset.range (K + 1),
    ∑ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
      (if ω ∈ sys.overlineAZero m ∧ (∀ j ≤ k, C j ω = false) then w m k ω *
        ((mimickingHParam sys γ ψ k ω - eMod m k (sys.histL m ω)) *
          (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) else 0) • q m k (sys.histL m ω)
lemma estFnGStarWindowIPCW_def (rMin rMax : ℕ)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) (eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)) (C : ℕ → Ω → Bool)
    (w : ℕ → ℕ → Ω → ℝ) (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    estFnGStarWindowIPCW sys rMin rMax γ pMod eMod q C w ψ ω =
      ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
        (@ite _ (ω ∈ sys.overlineAZero m ∧ (∀ j ≤ k, C j ω = false)) (Classical.propDecidable _)
          (w m k ω * ((mimickingHParam sys γ ψ k ω - eMod m k (sys.histL m ω)) *
            (boolInd (sys.A m ω) - pMod m (sys.histL m ω)))) 0) • q m k (sys.histL m ω) := by
  classical rw [estFnGStarWindowIPCW]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

/-- Restricted-window non-doubly-robust IPCW estimating function (§9). -/
def estFnGWindowIPCW (rMin rMax : ℕ)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) →
      EuclideanSpace ℝ (Fin p)) (C : ℕ → Ω → Bool) (w : ℕ → ℕ → Ω → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  estFnGStarWindowIPCW sys rMin rMax γ pMod (fun _ _ _ ↦ 0) q C w ψ ω
lemma estFnGWindowIPCW_def (rMin rMax : ℕ)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) →
      EuclideanSpace ℝ (Fin p)) (C : ℕ → Ω → Bool) (w : ℕ → ℕ → Ω → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) : estFnGWindowIPCW sys rMin rMax γ pMod q C w ψ ω =
      estFnGStarWindowIPCW sys rMin rMax γ pMod (fun _ _ _ ↦ 0) q C w ψ ω := rfl

/-- Outcome regression correctness restricted to `[max (m+1) rMin, min (m+rMax) (K+1)]` (§9). -/
def IsCorrectOutcomeModelWindow (P : Measure Ω) (rMin rMax : ℕ)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ) (ψStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ m ≤ K, ∀ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
    (fun ω ↦ eMod m k (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      outcomeCondExp sys P γ ψStar m k
@[simp] lemma isCorrectOutcomeModelWindow_iff {P : Measure Ω} {rMin rMax : ℕ}
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ} {ψStar : EuclideanSpace ℝ (Fin p)} :
    IsCorrectOutcomeModelWindow sys P rMin rMax γ eMod ψStar ↔ ∀ m ≤ K,
      ∀ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
        (fun ω ↦ eMod m k (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
          outcomeCondExp sys P γ ψStar m k := Iff.rfl

section SharedIPCW
variable {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
  {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
  {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)} {C : ℕ → Ω → Bool}
  {cMod : ∀ p : ℕ, (Fin p → Cov × Bool) → ℝ} {c₀ : ℝ} {ψStar : EuclideanSpace ℝ (Fin p)}

private lemma ipcwWeight_ae_eq_clamp {P : Measure Ω} (hc_pos : ∀ p ≤ K + 1,
      ∀ᵐ ω ∂(P.restrict (uncensoredBefore C p)), c₀ ≤ cMod p (histLA sys p ω))
    {m k : ℕ} (hk : k ≤ K + 1) {E : Set Ω} (hE_sub : E ⊆ uncensoredBefore C (k + 1)) :
    ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω)) m k =ᵐ[P.restrict E]
      ipcwWeight (fun j ω ↦ max c₀ (cMod j (histLA sys j ω))) m k := by
  filter_upwards [ae_all_finset (Finset.Icc (m + 1) k) fun j hj ↦ have hjr := (Finset.mem_Icc.mp
    hj).2; (ae_restrict_of_ae_restrict_of_subset (hE_sub.trans (uncensoredBefore_antitone C
      (hjr.trans (Nat.le_succ k)))) (hc_pos j (hjr.trans hk))).mono fun _ h ↦ max_eq_right h]
    with ω hω; rw [ipcwWeight_def, ipcwWeight_def, Finset.prod_congr rfl fun j hj ↦ (hω j hj).symm]

private lemma measurable_ipcwWeight_clamp {m k : ℕ} (hk : k ≤ K + 1)
    (hc_meas : ∀ p ≤ K + 1, Measurable (cMod p)) :
    Measurable (ipcwWeight (fun j ω ↦ max c₀ (cMod j (histLA sys j ω))) m k) :=
  (show ipcwWeight (fun j ω ↦ max c₀ (cMod j (histLA sys j ω))) m k = fun ω ↦
    (∏ j ∈ Finset.Icc (m + 1) k, max c₀ (cMod j (histLA sys j ω)))⁻¹ from
      funext fun ω ↦ ipcwWeight_def _ m k ω) ▸ (Finset.measurable_prod _ fun j hj ↦
    measurable_const.max ((hc_meas j ((Finset.mem_Icc.mp hj).2.trans hk)).comp
      (measurable_histLA sys j))).inv

private lemma integrable_ipcw_smul_of {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {P : Measure Ω} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hc_meas : ∀ p ≤ K + 1, Measurable (cMod p)) (hc_pos : ∀ p ≤ K + 1,
      ∀ᵐ ω ∂(P.restrict (uncensoredBefore C p)), c₀ ≤ cMod p (histLA sys p ω))
    (m : ℕ) {k : ℕ} (hk : k ≤ K + 1) {E : Set Ω} (hE_sub : E ⊆ uncensoredBefore C (k + 1))
    {G : Ω → E'} (hG_int : Integrable G (P.restrict E)) :
    Integrable (fun ω ↦ ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω)) m k ω • G ω)
      (P.restrict E) :=
  ((hG_int.norm.const_mul (c₀⁻¹ ^ (K + 1))).mono' (((measurable_ipcwWeight_clamp sys (c₀ := c₀)
    (m := m) hk hc_meas).aestronglyMeasurable).smul hG_int.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      change ‖ipcwWeight (fun j ω ↦ max c₀ (cMod j (histLA sys j ω))) m k ω • G ω‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right
        (abs_ipcwWeight_le_of_positivity hc₀_pos hc₀_le hk ω fun j _ ↦ le_max_left _ _)
        (norm_nonneg _))).congr (by
    filter_upwards [ipcwWeight_ae_eq_clamp sys hc_pos hk hE_sub] with ω hω
    change ipcwWeight (fun j ω ↦ max c₀ (cMod j (histLA sys j ω))) m k ω • G ω = _; rw [← hω])

private lemma estFnGStar_summand_ind_eq (w : ℕ → ℕ → Ω → ℝ) (ψ : EuclideanSpace ℝ (Fin p))
    (m k : ℕ) (ω : Ω) :
    (@ite _ (ω ∈ sys.overlineAZero m ∧ (∀ j ≤ k, C j ω = false)) (Classical.propDecidable _)
      (w m k ω * ((mimickingHParam sys γ ψ k ω - eMod m k (sys.histL m ω)) *
        (boolInd (sys.A m ω) - pMod m (sys.histL m ω)))) 0) • q m k (sys.histL m ω) =
      ((sys.overlineAZero m ∩ uncensoredBefore C (k + 1)).indicator fun ω' ↦ w m k ω' •
        (((mimickingHParam sys γ ψ k ω' - eMod m k (sys.histL m ω')) *
          (boolInd (sys.A m ω') - pMod m (sys.histL m ω'))) • q m k (sys.histL m ω'))) ω := by
  by_cases h : ω ∈ sys.overlineAZero m ∧ ∀ j ≤ k, C j ω = false
  · have hm : ω ∈ sys.overlineAZero m ∩ uncensoredBefore C (k + 1) :=
      ⟨h.1, fun j hj ↦ h.2 j (Nat.lt_succ_iff.mp hj)⟩
    rw [Set.indicator_of_mem hm, (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
      fun hn ↦ absurd h hn, smul_smul]
  · have hnm : ω ∉ sys.overlineAZero m ∩ uncensoredBefore C (k + 1) :=
      fun hm ↦ h ⟨hm.1, fun j hj ↦ hm.2 j (Nat.lt_succ_iff.mpr hj)⟩
    rw [Set.indicator_of_notMem hnm, (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
      fun hp ↦ absurd hp h, zero_smul]

/-- Square-integrability (`MemLp 2`) of `estFnGStarIPCW` under censoring positivity and `L^2`
outcomes. -/
lemma memLp_estFnGStarIPCW {P : Measure Ω} {ψ : EuclideanSpace ℝ (Fin p)}
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hC : ∀ j, Measurable (C j))
    (hc_meas : ∀ p ≤ K + 1, Measurable (cMod p)) (hc_pos : ∀ p ≤ K + 1,
      ∀ᵐ ω ∂(P.restrict (uncensoredBefore C p)), c₀ ≤ cMod p (histLA sys p ω))
    (hpMod_meas : ∀ m ≤ K, Measurable (pMod m)) (hpMod_bdd : ∀ m ≤ K, ∃ Cp, ∀ x, |pMod m x| ≤ Cp)
    (he_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eMod m k))
    (he_lp : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      MemLp (fun ω ↦ eMod m k (sys.histL m ω)) 2 (P.restrict (sys.overlineAZero m)))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ Cq, ∀ x, ‖q m k x‖ ≤ Cq)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψ k) 2 P) :
    MemLp (estFnGStarIPCW sys γ pMod eMod q C
      (ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω))) ψ) 2 P := by
  let w := ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω))
  let S := fun m k ω ↦ ((mimickingHParam sys γ ψ k ω - eMod m k (sys.histL m ω)) *
    (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω)
  have hsum : estFnGStarIPCW sys γ pMod eMod q C w ψ = fun ω ↦ ∑ m ∈ Finset.range (K + 1),
      ∑ k ∈ Finset.Icc (m + 1) (K + 1),
    ((sys.overlineAZero m ∩ uncensoredBefore C (k + 1)).indicator
        fun ω' ↦ w m k ω' • S m k ω') ω := funext fun ω ↦ by
    rw [estFnGStarIPCW_def]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
      estFnGStar_summand_ind_eq sys w ψ m k ω
  rw [hsum]
  refine memLp_finsetSum _ fun m hm ↦ memLp_finsetSum _ fun k hk ↦ ?_
  have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); have hk_icc := Finset.mem_Icc.mp hk
  obtain ⟨Cp0, hCp0⟩ := hpMod_bdd m hmK; obtain ⟨Cq0, hCq0⟩ := hq_bdd m hmK k hk_icc.1 hk_icc.2
  let Cp := max Cp0 0; let E := sys.overlineAZero m ∩ uncensoredBefore C (k + 1)
  have hEm : MeasurableSet E :=
    (measurableSet_overlineAZero sys m).inter (measurableSet_uncensoredBefore hC (k + 1))
  let cClamp : ℕ → Ω → ℝ := fun j ω ↦ max c₀ (cMod j (histLA sys j ω))
  have hdiff_lp : MemLp (fun ω ↦ mimickingHParam sys γ ψ k ω - eMod m k (sys.histL m ω)) 2
      (P.restrict E) := ((hH_lp k hk_icc.2).restrict E).sub ((he_lp m hmK k hk_icc.1
        hk_icc.2).mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl))
  have he_aesm : AEStronglyMeasurable (fun ω ↦ eMod m k (sys.histL m ω)) (P.restrict E) :=
    ((he_meas m hmK k hk_icc.1 hk_icc.2).comp (sys.measurable_histL m)).aestronglyMeasurable
  have hclamp_aesm : AEStronglyMeasurable (fun ω ↦ ipcwWeight cClamp m k ω • S m k ω)
      (P.restrict E) := (measurable_ipcwWeight_clamp sys hk_icc.2
    hc_meas).aestronglyMeasurable.restrict.smul ((((hH_lp k
      hk_icc.2).aestronglyMeasurable.restrict.sub he_aesm).mul ((measurable_boolInd
      (sys.measurable_A m)).sub ((hpMod_meas m hmK).comp
        (sys.measurable_histL m))).aestronglyMeasurable.restrict).smul
      ((hq_meas m hmK k hk_icc.1 hk_icc.2).comp
        (sys.measurable_histL m)).aestronglyMeasurable.restrict)
  have hC_nn : 0 ≤ c₀⁻¹ ^ (K + 1) * (1 + Cp) * max Cq0 0 := mul_nonneg (mul_nonneg
    (pow_nonneg (inv_nonneg.mpr hc₀_pos.le) _) (add_nonneg zero_le_one (le_max_right _ _)))
    (le_max_right _ _)
  have hclamp_lp := (hdiff_lp.const_mul (c₀⁻¹ ^ (K + 1) * (1 + Cp) * max Cq0 0)).mono hclamp_aesm
    (Eventually.of_forall fun ω ↦ by
      rw [norm_smul, Real.norm_eq_abs]; dsimp only [S]; rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hw := abs_ipcwWeight_le_of_positivity (m := m) (cProb := cClamp) hc₀_pos hc₀_le
        hk_icc.2 ω fun j _ ↦ le_max_left _ _
      have hAp : |boolInd (sys.A m ω) - pMod m (sys.histL m ω)| ≤ 1 + Cp := (abs_sub _ _).trans
        (add_le_add ((abs_of_nonneg (boolInd_nonneg _)).trans_le (boolInd_le_one _))
          ((hCp0 _).trans (le_max_left Cp0 0)))
      refine (mul_le_mul hw (mul_le_mul (mul_le_mul_of_nonneg_left hAp
        (abs_nonneg (mimickingHParam sys γ ψ k ω - eMod m k (sys.histL m ω))))
        ((hCq0 _).trans (le_max_left Cq0 0)) (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)).trans_eq ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC_nn]; ring)
  refine ((memLp_indicator_iff_restrict hEm.nullMeasurableSet).mpr hclamp_lp).ae_eq
    ((ae_eq_restrict_iff_indicator_ae_eq hEm).mp ?_)
  filter_upwards [ipcwWeight_ae_eq_clamp sys (m := m) hc_pos hk_icc.2 Set.inter_subset_right]
    with ω hω; dsimp only [w]; rw [hω]

private lemma weighted_DR_summand_eq_zero_window [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m k : ℕ} {W : Ω → ℝ} (hcons : IsConsistent sys)
    (hm : m ≤ K) (hmk : m < k) (hk : k ≤ K + 1)
    (hCI : CondIndep (sys.sigmaG m) (MeasurableSpace.comap (sys.A m) inferInstance)
      (MeasurableSpace.comap (sys.Y0 k) inferInstance) (sys.sigmaG_le m) P)
    (hmod_k : ∀ j, m ≤ j → j < k → (fun ω ↦ γ ψStar j k (sys.histL0 j ω))
      =ᵐ[P.restrict (sys.initTimeEq j)] coarseSNMMCondExp sys P j k)
    (hp_or_he : (fun ω ↦ pMod m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
        propensityCondExp sys P m ∨ (fun ω ↦ eMod m k (sys.histL m ω))
        =ᵐ[P.restrict (sys.overlineAZero m)] outcomeCondExp sys P γ ψStar m k)
    (hpMod_meas : Measurable (pMod m)) (hpMod_bdd : ∃ Cp : ℝ, ∀ x, |pMod m x| ≤ Cp)
    (he_meas : Measurable (eMod m k))
    (he_int : Integrable (fun ω ↦ eMod m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hγ_meas_k : ∀ j, m ≤ j → j < k → Measurable (γ ψStar j k))
    (hq_meas : Measurable (q m k)) (hq_bdd : ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_int : Integrable (sys.Y0 k) P) (hYm_int : ∀ j, m ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P)
    (hWm : AEStronglyMeasurable[sys.sigmaG m] W P) (hW_bdd : ∃ CW : ℝ, ∀ ω, |W ω| ≤ CW) :
    ∫ ω in sys.overlineAZero m, (W ω * (mimickingHParam sys γ ψStar k ω -
      eMod m k (sys.histL m ω)) * (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) •
      q m k (sys.histL m ω) ∂P = 0 := by
  obtain ⟨CW0, hCW0⟩ := hW_bdd; obtain ⟨Cq0, hCq0⟩ := hq_bdd
  let CW := max CW0 0; let Cq := max Cq0 0; let A₀ := sys.overlineAZero m
  let H := mimickingHParam sys γ ψStar k; let e := fun ω ↦ eMod m k (sys.histL m ω)
  let pω := fun ω ↦ pMod m (sys.histL m ω); let qω := fun ω ↦ q m k (sys.histL m ω)
  have hCW : ∀ ω, |W ω| ≤ CW := fun ω ↦ (hCW0 ω).trans (le_max_left _ _)
  have hCq : ∀ x, ‖q m k x‖ ≤ Cq := fun x ↦ (hCq0 x).trans (le_max_left _ _)
  have hm_set := measurableSet_overlineAZero sys m
  let S : (Ω → ℝ) → Ω → EuclideanSpace ℝ (Fin p) :=
    fun f ω ↦ (W ω * f ω * (boolInd (sys.A m ω) - pω ω)) • qω ω
  rcases hp_or_he with hpMod_m | heMod_mk
  · have mkInt : ∀ {f : Ω → ℝ}, AEStronglyMeasurable f (P.restrict A₀) →
        Integrable f (P.restrict A₀) → Integrable (S f) (P.restrict A₀) := fun hfm hfi ↦
      integrable_overlineAZero_smul_A_sub_pMod sys qω hpMod_m
        ((hWm.mono (sys.sigmaG_le m)).restrict.mul hfm) (hfi.bdd_mul (c := CW)
          (hWm.mono (sys.sigmaG_le m)).restrict (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hCW ω))
        (hq_meas.comp (sys.measurable_histL m)).aestronglyMeasurable ⟨Cq, fun _ ↦ hCq _⟩
    have h1_int := mkInt hH_int.aestronglyMeasurable.restrict hH_int.integrableOn
    have h2_int : Integrable (S e) (P.restrict A₀) :=
      mkInt (he_meas.comp (sys.measurable_histL m)).aestronglyMeasurable.restrict he_int
    rw [show (fun ω ↦ (W ω * (H ω - e ω) * (boolInd (sys.A m ω) - pω ω)) • qω ω) = fun ω ↦
        S H ω - S e ω from funext fun ω ↦ by dsimp only [S]; rw [← sub_smul]; congr 1; ring]
    change ∫ ω in A₀, S H ω - S e ω ∂P = 0
    rw [integral_sub h1_int h2_int, sub_eq_zero]
    have hI1 : ∫ ω in A₀, S H ω ∂P = 0 := by
      apply PiLp.ext fun i ↦ ?_; let πi := EuclideanSpace.proj (𝕜 := ℝ) i; change πi _ = 0
      rw [← πi.integral_comp_comm h1_int]
      have hqi_G : Measurable[sys.sigmaG m] (fun ω ↦ qω ω i) :=
        (πi.continuous.measurable.comp (hq_meas.comp (Measurable.of_comap_le le_rfl))).mono
          (by rw [sys.sigmaG_def]; exact le_sup_left) le_rfl
      let Z : Ω → ℝ := fun ω ↦ W ω * qω ω i
      have hZm : AEStronglyMeasurable[sys.sigmaG m] Z P := hWm.mul hqi_G.aestronglyMeasurable
      have hCZ : ∀ ω, |Z ω| ≤ CW * Cq := fun ω ↦ by
        rw [show Z ω = W ω * qω ω i from rfl, abs_mul]
        exact mul_le_mul (hCW ω) ((PiLp.norm_apply_le (qω ω) i).trans (hCq _))
          (abs_nonneg _) (le_max_right _ _)
      have hclamp : pω =ᵐ[P.restrict A₀] fun ω ↦ clampUnit (propensityCondExp sys P m ω) := by
        filter_upwards [hpMod_m, propensityCondExp_mem_Icc_ae sys m] with ω h1 h2
        rw [show pω ω = pMod m (sys.histL m ω) from rfl, h1, clampUnit_eq_of_mem_Icc h2]
      let W_H : Ω → ℝ :=
        A₀.indicator fun ω ↦ Z ω * (boolInd (sys.A m ω) - clampUnit (propensityCondExp sys P m ω))
      have hWH_m : AEStronglyMeasurable[sys.sigmaH m] W_H P :=
        ((hZm.mono (sys.sigmaG_le_sigmaH m)).mul (((sys.measurable_boolInd_A_sigmaH m).sub
          ((measurable_clampUnit.comp (measurable_propensityCondExp sys P m)).mono
            (by rw [sys.sigmaH_def]; exact le_sup_left) le_rfl)).indicator
            (sys.measurableSet_overlineAZero_sigmaH m)).aestronglyMeasurable).congr
          (Eventually.of_forall fun ω ↦ by
            dsimp only [W_H, A₀]; by_cases h : ω ∈ sys.overlineAZero m <;> simp [h])
      have hcongr : (fun ω ↦ πi (S H ω)) =ᵐ[P.restrict A₀] fun ω ↦ W_H ω * H ω := by
        filter_upwards [ae_restrict_mem hm_set, hclamp] with ω hmem hpm
        simp only [S, W_H, Set.indicator_of_mem hmem, hpm, Z, πi, EuclideanSpace.coe_proj,
          PiLp.smul_apply, smul_eq_mul]; ring
      have hWH_int := hH_int.bdd_mul (c := CW * Cq) (hWH_m.mono (sys.sigmaH_le m))
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; by_cases hmem : ω ∈ A₀
          · simp only [W_H, Set.indicator_of_mem hmem, abs_mul]
            have hc := clampUnit_mem_Icc (propensityCondExp sys P m ω)
            have h1 : |boolInd (sys.A m ω) - clampUnit (propensityCondExp sys P m ω)| ≤ 1 :=
              abs_le.mpr ⟨by linarith [boolInd_nonneg (sys.A m ω), hc.2],
                by linarith [boolInd_le_one (sys.A m ω), hc.1]⟩
            exact (mul_le_mul (hCZ ω) h1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
          · simp only [W_H, Set.indicator_of_notMem hmem, abs_zero]; positivity)
      rw [setIntegral_congr_ae hm_set ((ae_restrict_iff' hm_set).mp hcongr), ← integral_indicator
        hm_set, show A₀.indicator (fun ω ↦ W_H ω * H ω) = W_H * H from funext fun ω ↦ by
          by_cases h : ω ∈ A₀ <;> simp [W_H, h], ← integral_condExp (sys.sigmaH_le m),
        integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hWH_m hWH_int hH_int)]
      have h12 : (fun ω ↦ W_H ω * P[H | sys.sigmaH m] ω) =ᵐ[P]
          A₀.indicator fun ω ↦ (Z ω * P[sys.Y0 k | sys.sigmaG m] ω) *
            (boolInd (sys.A m ω) - pω ω) := by
        filter_upwards [mimickingH_condExp_sigmaH_eq_Y0_sigmaG_ae_of sys hcons hm hmk hk hCI hmod_k
          hγ_meas_k hY0_int hYm_int hH_int, (ae_eq_restrict_iff_indicator_ae_eq hm_set).mp hclamp]
          with ω hω hc
        by_cases hmem : ω ∈ A₀
        · have hmem' : ω ∈ sys.overlineAZero m := hmem
          simp only [Set.indicator_of_mem hmem'] at hω hc; dsimp only [W_H, A₀]
          rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem', hω, hc]; ring
        · simp [W_H, hmem]
      change ∫ ω, W_H ω * P[H | sys.sigmaH m] ω ∂P = 0
      rw [integral_congr_ae h12, integral_indicator hm_set]
      exact integral_indicator_overlineAZero_mul_A_sub_propensity_eq_zero sys hpMod_m
        (hZm.mul stronglyMeasurable_condExp.aestronglyMeasurable) ((integrable_condExp :
          Integrable (P[sys.Y0 k | sys.sigmaG m]) P).bdd_mul (c := CW * Cq)
          (hZm.mono (sys.sigmaG_le m)) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hCZ ω))
    let B : Ω → ℝ := A₀.indicator fun ω ↦ W ω * e ω
    have hBm_G : AEStronglyMeasurable[sys.sigmaG m] B P := (hWm.mul (((((he_meas.comp
      (Measurable.of_comap_le le_rfl)).mono (by rw [sys.sigmaG_def]; exact le_sup_left)
      le_rfl).indicator (sys.measurableSet_overlineAZero_sigmaG m)).aestronglyMeasurable
      (μ := P)))).congr (Eventually.of_forall fun ω ↦ by
        dsimp only [B, A₀, e]; by_cases h : ω ∈ sys.overlineAZero m <;> simp [h])
    have hI2 : ∫ ω in A₀, S e ω ∂P = 0 := by
      rw [← integral_indicator hm_set, show A₀.indicator (S e) = A₀.indicator fun ω ↦
        (B ω * (boolInd (sys.A m ω) - pω ω)) • qω ω from funext fun ω ↦ by
          by_cases h : ω ∈ A₀ <;> simp [S, B, h], integral_indicator hm_set]
      exact integral_overlineAZero_mul_A_sub_propensity_smul_eq_zero_local sys hpMod_m hBm_G
        ((integrable_indicator_iff hm_set).mpr (he_int.bdd_mul (c := CW)
          (hWm.mono (sys.sigmaG_le m)).restrict (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hCW ω))) hq_meas ⟨Cq, hCq⟩
    rw [hI1, hI2]
  · obtain ⟨Cp0, hCp0⟩ := hpMod_bdd; let Cp := max Cp0 0
    have hLm_H : sys.sigmaL m ≤ sys.sigmaH m := by rw [sys.sigmaH_def]; exact le_sup_left
    have hce_H := outcomeCondExp_ae_eq_condExp_sigmaH_of sys hcons hm hmk hk hCI hmod_k
      hγ_meas_k hY0_int hYm_int hH_int
    have hdiff_int := integrable_weighted_DR_summand sys hm hmk hk hpMod_meas ⟨Cp0, hCp0⟩
      he_meas he_int hq_meas ⟨Cq0, hCq0⟩ hH_int hWm ⟨CW0, hCW0⟩
    apply PiLp.ext fun i ↦ ?_; let πi := EuclideanSpace.proj (𝕜 := ℝ) i; change πi _ = 0
    rw [← πi.integral_comp_comm hdiff_int]
    let F : Ω → ℝ := A₀.indicator fun ω ↦ W ω * (boolInd (sys.A m ω) - pω ω) * qω ω i
    have hFm_H : AEStronglyMeasurable[sys.sigmaH m] F P := ((hWm.mono (sys.sigmaG_le_sigmaH m)).mul
      (((((sys.measurable_boolInd_A_sigmaH m).sub ((hpMod_meas.comp
        (Measurable.of_comap_le le_rfl)).mono hLm_H le_rfl)).mul ((πi.continuous.measurable.comp
          (hq_meas.comp (Measurable.of_comap_le le_rfl))).mono hLm_H le_rfl)).indicator
        (sys.measurableSet_overlineAZero_sigmaH m)).aestronglyMeasurable (μ := P))).congr
      (Eventually.of_forall fun ω ↦ by
        dsimp only [F, A₀, pω, qω, πi, EuclideanSpace.coe_proj]
        by_cases h : ω ∈ sys.overlineAZero m <;> simp [h, mul_assoc])
    have hF_bd : ∀ ω, |F ω| ≤ CW * (1 + Cp) * Cq := fun ω ↦ by
      by_cases hmem : ω ∈ A₀
      · simp only [F, Set.indicator_of_mem hmem, abs_mul]
        have hAp : |boolInd (sys.A m ω) - pω ω| ≤ 1 + Cp := (abs_sub _ _).trans (add_le_add
          ((abs_of_nonneg (boolInd_nonneg _)).trans_le (boolInd_le_one _))
          ((hCp0 _).trans (le_max_left Cp0 0)))
        exact mul_le_mul (mul_le_mul (hCW ω) hAp (abs_nonneg _) (le_max_right _ _))
          ((PiLp.norm_apply_le (qω ω) i).trans (hCq _)) (abs_nonneg _) (by positivity)
      · simp [F, hmem, show 0 ≤ CW * (1 + Cp) * Cq by positivity]
    have hcongr : (fun ω ↦ πi ((W ω * (H ω - e ω) * (boolInd (sys.A m ω) - pω ω)) • qω ω))
        =ᵐ[P.restrict A₀] fun ω ↦ F ω * (H ω - P[H | sys.sigmaH m] ω) := by
      filter_upwards [ae_restrict_mem hm_set, heMod_mk, hce_H] with ω hmem he hce
      simp only [F, Set.indicator_of_mem hmem, πi, EuclideanSpace.coe_proj, PiLp.smul_apply,
        smul_eq_mul, e, he, hce]; ring
    rw [setIntegral_congr_ae hm_set ((ae_restrict_iff' hm_set).mp hcongr), ← integral_indicator
      hm_set, show A₀.indicator (fun ω ↦ F ω * (H ω - P[H | sys.sigmaH m] ω)) = fun ω ↦
        F ω * (H ω - P[H | sys.sigmaH m] ω) from funext fun ω ↦ by
          by_cases h : ω ∈ A₀ <;> simp [F, h]]
    exact integral_mul_sub_condExp_eq_zero (sys.sigmaH_le m) hFm_H hH_int ((hH_int.sub
      integrable_condExp).bdd_mul (c := CW * (1 + Cp) * Cq) (hFm_H.mono (sys.sigmaH_le m))
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bd ω))

/-- Section 9 restricted-window IPCW doubly-robust unbiasedness (`Assumption \ref{modelappl}`). -/
theorem theorem_IPCW_GWindow_DR_unbiased [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {rMin rMax : ℕ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hC : ∀ j, Measurable (C j)) (hMAR : IsCensoringMAR sys C P)
    (hcMod : IsCorrectCensoringModel sys C P cMod) (hc_meas : ∀ p ≤ K + 1, Measurable (cMod p))
    (hc_pos : ∀ p ≤ K + 1, ∀ᵐ ω ∂(P.restrict (uncensoredBefore C p)),
      c₀ ≤ cMod p (histLA sys p ω)) (hcons : IsConsistent sys)
    (hnuc_win : IsRestrictedWindowNoUnmeasuredConfounding sys P rMin rMax)
    (hmod_win : HasRestrictedWindow sys P rMin rMax γ ψStar)
    (hpMod_or_heMod : IsCorrectPropensityModel sys P pMod ∨
      IsCorrectOutcomeModelWindow sys P rMin rMax γ eMod ψStar)
    (hpMod_meas : ∀ m ≤ K, Measurable (pMod m)) (hpMod_bdd : ∀ m ≤ K, ∃ Cp, ∀ x, |pMod m x| ≤ Cp)
    (he_meas : ∀ m ≤ K, ∀ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
      Measurable (eMod m k))
    (he_int : ∀ m ≤ K, ∀ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
      Integrable (fun ω ↦ eMod m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
      Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
      ∃ Cq, ∀ x, ‖q m k x‖ ≤ Cq)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω, estFnGStarWindowIPCW sys rMin rMax γ pMod eMod q C
      (ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω))) ψStar ω ∂P = 0 := by
  let w := ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω))
  let kSet := fun m ↦ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1))
  let S := fun m k ω ↦ ((mimickingHParam sys γ ψStar k ω - eMod m k (sys.histL m ω)) *
    (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω)
  have hkSet : ∀ m ≤ K, ∀ k ∈ kSet m, m < k ∧ k ≤ K + 1 := fun m _ k hk ↦
    have h := Finset.mem_Icc.mp hk; ⟨(le_max_left _ _).trans h.1, h.2.trans (min_le_right _ _)⟩
  have hbase : ∀ m ≤ K, ∀ k ∈ kSet m, Integrable (S m k) (P.restrict (sys.overlineAZero m)) :=
    fun m hm k hk ↦ by
      have ⟨hmk, hkK⟩ := hkSet m hm k hk
      simpa only [one_mul] using integrable_weighted_DR_summand sys hm hmk hkK (hpMod_meas m hm)
        (hpMod_bdd m hm) (he_meas m hm k hk) (he_int m hm k hk) (hq_meas m hm k hk)
        (hq_bdd m hm k hk) (hH_int k hkK)
        (measurable_const : Measurable[sys.sigmaG m] (fun _ : Ω ↦ (1 : ℝ))).aestronglyMeasurable
        ⟨1, fun _ ↦ by norm_num⟩
  have hterm_int : ∀ m ∈ Finset.range (K + 1), ∀ k ∈ kSet m,
      Integrable ((sys.overlineAZero m ∩ uncensoredBefore C (k + 1)).indicator fun ω ↦
        w m k ω • S m k ω) P := fun m hm k hk ↦ by
    have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [integrable_indicator_iff ((measurableSet_overlineAZero sys m).inter
      (measurableSet_uncensoredBefore hC (k + 1)))]
    exact integrable_ipcw_smul_of sys hc₀_pos hc₀_le hc_meas hc_pos m (hkSet m hmK k hk).2
      Set.inter_subset_right ((hbase m hmK k hk).mono_measure
        (Measure.restrict_mono Set.inter_subset_left le_rfl))
  rw [show estFnGStarWindowIPCW sys rMin rMax γ pMod eMod q C w ψStar = fun ω ↦
      ∑ m ∈ Finset.range (K + 1), ∑ k ∈ kSet m, ((sys.overlineAZero m ∩ uncensoredBefore C
        (k + 1)).indicator fun ω' ↦ w m k ω' • S m k ω') ω from funext fun ω ↦ by
      rw [estFnGStarWindowIPCW_def]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
        estFnGStar_summand_ind_eq sys w ψStar m k ω,
    integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ (hterm_int m hm)]
  refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [integral_finsetSum _ (hterm_int m hm)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); have h := Finset.mem_Icc.mp hk
  have hmk : m < k := (le_max_left _ _).trans h.1
  have hkK : k ≤ K + 1 := h.2.trans (min_le_right _ _)
  have hmA := measurableSet_overlineAZero sys m
  have hLHS_int := (integrable_indicator_iff (hmA.inter (measurableSet_uncensoredBefore hC
    (k + 1)))).mp (hterm_int m hm k hk)
  have hRHS_int : Integrable (fun ω ↦ (censorPrefixWeight sys cMod m ω *
      (mimickingHParam sys γ ψStar k ω - eMod m k (sys.histL m ω)) *
      (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω))
      (P.restrict (sys.overlineAZero m)) := (((hbase m hmK k hk).norm.const_mul 1).mono'
    (((measurable_censorPrefixWeight_sigmaG sys fun j hj ↦ hc_meas j (hj.trans (hmK.trans
      (Nat.le_succ K)))).mono (sys.sigmaG_le m) le_rfl).aestronglyMeasurable.restrict.smul
      (hbase m hmK k hk).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
      change ‖censorPrefixWeight sys cMod m ω • S m k ω‖ ≤ 1 * ‖S m k ω‖
      rw [norm_smul, Real.norm_eq_abs, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (abs_censorPrefixWeight_le_one sys cMod m ω))).congr (Eventually.of_forall fun ω ↦ by
      change censorPrefixWeight sys cMod m ω • S m k ω = _; dsimp only [S]
      rw [smul_smul, ← mul_assoc])
  have hmod_k : ∀ j, m ≤ j → j < k → (fun ω ↦ γ ψStar j k (sys.histL0 j ω))
      =ᵐ[P.restrict (sys.initTimeEq j)] coarseSNMMCondExp sys P j k := fun j hmj hjk ↦
    hmod_win j (by omega) k (Finset.mem_Icc.mpr ⟨max_le (Nat.succ_le_of_lt hjk)
      ((le_max_right (m + 1) rMin).trans h.1),
      le_min ((h.2.trans (min_le_left _ _)).trans (Nat.add_le_add_right hmj rMax)) hkK⟩)
  rw [integral_indicator (hmA.inter (measurableSet_uncensoredBefore hC (k + 1))),
    ← weighted_DR_summand_eq_zero_window sys hcons hmK hmk hkK (hnuc_win m hmK k hk) hmod_k
      (hpMod_or_heMod.elim (fun hp ↦ Or.inl (hp m hmK)) (fun he ↦ Or.inr (he m hmK k hk)))
      (hpMod_meas m hmK) (hpMod_bdd m hmK) (he_meas m hmK k hk) (he_int m hmK k hk)
      (fun j _ _ ↦ hγ_meas j (by omega) k) (hq_meas m hmK k hk) (hq_bdd m hmK k hk)
      (hY0_int k hkK) (fun j _ hjk ↦ hYm_int j k hjk hkK) (hH_int k hkK)
      (measurable_censorPrefixWeight_sigmaG sys fun j hj ↦
        hc_meas j (hj.trans (hmK.trans (Nat.le_succ K)))).aestronglyMeasurable
      ⟨1, abs_censorPrefixWeight_le_one sys cMod m⟩]
  apply PiLp.ext fun i ↦ ?_; let πi := EuclideanSpace.proj (𝕜 := ℝ) i; change πi _ = πi _
  rw [← πi.integral_comp_comm hLHS_int, ← πi.integral_comp_comm hRHS_int]
  simp only [S, πi, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]
  let F : Ω → ℝ := (sys.overlineAZero m).indicator fun ω ↦ S m k ω i
  have hmL := measurable_histL_sigmaCompleteData sys (hmK.trans (Nat.le_succ K))
  have hmA_cd : Measurable[sigmaCompleteData sys] (fun ω ↦ boolInd (sys.A m ω)) :=
    (@measurable_boolInd Ω (sys.sigmaABefore (K + 1)) (sys.A m)
      (sys.measurable_A_sigmaABefore (Nat.lt_succ_of_le hmK))).mono le_sup_right le_rfl
  have hF_m : Measurable[sigmaCompleteData sys] F :=
    ((((measurable_mimickingHParam_sigmaCompleteData sys hγ_meas hkK).sub
      ((he_meas m hmK k hk).comp hmL)).mul (hmA_cd.sub ((hpMod_meas m hmK).comp hmL))).mul
      ((πi.continuous.measurable.comp (hq_meas m hmK k hk)).comp hmL)).indicator
      (measurableSet_overlineAZero_sigmaCompleteData sys (hmK.trans (Nat.le_succ K)))
  have hF_int : Integrable F P := (integrable_indicator_iff hmA).mpr
    (πi.integrable_comp (hbase m hmK k hk))
  rw [← Measure.restrict_restrict hmA, ← integral_indicator hmA,
    show (sys.overlineAZero m).indicator (fun ω ↦ w m k ω * ((mimickingHParam sys γ ψStar k ω -
      eMod m k (sys.histL m ω)) * (boolInd (sys.A m ω) - pMod m (sys.histL m ω)) *
      q m k (sys.histL m ω) i)) = fun ω ↦ w m k ω * F ω from funext fun ω ↦ by
        by_cases h : ω ∈ sys.overlineAZero m <;> simp [F, S, h, mul_assoc],
    integral_ipcw_eq_censorPrefixWeight sys hc₀_pos hc₀_le hC hMAR hcMod hc_meas hc_pos hmK hmk
      hkK hF_m hF_int,
    show (fun ω ↦ censorPrefixWeight sys cMod m ω * F ω) = (sys.overlineAZero m).indicator fun ω ↦
      censorPrefixWeight sys cMod m ω * (mimickingHParam sys γ ψStar k ω -
        eMod m k (sys.histL m ω)) * (boolInd (sys.A m ω) - pMod m (sys.histL m ω)) *
        q m k (sys.histL m ω) i from funext fun ω ↦ by
        by_cases h : ω ∈ sys.overlineAZero m <;> simp [F, S, h, mul_assoc], integral_indicator hmA]

/-- **Theorem `\ref{DR}` (IPCW Doubly-Robust Unbiasedness, §7.1–§7.2)**: under Consistency, NUC,
correct SNMM model, censoring MAR, correct censoring model with positivity, and **either**
correct propensity model `pMod` **or** correct outcome model `eMod`, `E[estFnGStarIPCW] = 0`. -/
theorem theorem_IPCW_DR_unbiased [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hC : ∀ j, Measurable (C j))
    (hMAR : IsCensoringMAR sys C P) (hcMod : IsCorrectCensoringModel sys C P cMod)
    (hc_meas : ∀ p ≤ K + 1, Measurable (cMod p)) (hc_pos : ∀ p ≤ K + 1,
      ∀ᵐ ω ∂(P.restrict (uncensoredBefore C p)), c₀ ≤ cMod p (histLA sys p ω))
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod_or_heMod :
      IsCorrectPropensityModel sys P pMod ∨ IsCorrectOutcomeModel sys P γ eMod ψStar)
    (hpMod_meas : ∀ m ≤ K, Measurable (pMod m)) (hpMod_bdd : ∀ m ≤ K, ∃ Cp, ∀ x, |pMod m x| ≤ Cp)
    (he_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eMod m k))
    (he_int : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      Integrable (fun ω ↦ eMod m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ Cq, ∀ x, ‖q m k x‖ ≤ Cq)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω, estFnGStarIPCW sys γ pMod eMod q C
      (ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω))) ψStar ω ∂P = 0 := by
  let w := ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω))
  rw [show estFnGStarIPCW sys γ pMod eMod q C w ψStar =
      estFnGStarWindowIPCW sys 0 (K + 1) γ pMod eMod q C w ψStar from funext fun ω ↦ by
    rw [estFnGStarIPCW_def, estFnGStarWindowIPCW_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.max_zero (m + 1), Nat.min_eq_right (Nat.le_add_left (K + 1) m)]]
  have bd : ∀ {m k}, k ∈ Finset.Icc (max (m + 1) 0) (min (m + (K + 1)) (K + 1)) →
      m < k ∧ k ≤ K + 1 := fun hk ↦ have h := Finset.mem_Icc.mp hk
    ⟨(le_max_left _ _).trans h.1, h.2.trans (min_le_right _ _)⟩
  exact theorem_IPCW_GWindow_DR_unbiased sys hc₀_pos hc₀_le hC hMAR hcMod hc_meas hc_pos hcons
    (fun m hm k hk ↦ hnuc m hm k (bd hk).1 (bd hk).2)
    (fun m hm k hk ↦ hmod m hm k (bd hk).1 (bd hk).2)
    (hpMod_or_heMod.elim Or.inl fun he ↦ Or.inr fun m hm k hk ↦ he m hm k (bd hk).1 (bd hk).2)
    hpMod_meas hpMod_bdd (fun m hm k hk ↦ he_meas m hm k (bd hk).1 (bd hk).2)
    (fun m hm k hk ↦ he_int m hm k (bd hk).1 (bd hk).2) hγ_meas
    (fun m hm k hk ↦ hq_meas m hm k (bd hk).1 (bd hk).2)
    (fun m hm k hk ↦ hq_bdd m hm k (bd hk).1 (bd hk).2) hY0_int hYm_int hH_int

/-- IPCW doubly-robust consistency and asymptotic Gaussian normality of Z-estimators solving
`estFnGStarIPCW`. -/
theorem theorem_IPCW_DR_consistent_and_asymptotic_normal [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (V : Matrix (Fin p) (Fin p) ℝ) (hV : IsUnit V.det)
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hC : ∀ j, Measurable (C j))
    (hMAR : IsCensoringMAR sys C P) (hcMod : IsCorrectCensoringModel sys C P cMod)
    (hc_meas : ∀ p ≤ K + 1, Measurable (cMod p)) (hc_pos : ∀ p ≤ K + 1,
      ∀ᵐ ω ∂(P.restrict (uncensoredBefore C p)), c₀ ≤ cMod p (histLA sys p ω))
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod_or_heMod :
      IsCorrectPropensityModel sys P pMod ∨ IsCorrectOutcomeModel sys P γ eMod ψStar)
    (hpMod_meas : ∀ m ≤ K, Measurable (pMod m)) (hpMod_bdd : ∀ m ≤ K, ∃ Cp, ∀ x, |pMod m x| ≤ Cp)
    (he_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eMod m k))
    (he_lp : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      MemLp (fun ω ↦ eMod m k (sys.histL m ω)) 2 (P.restrict (sys.overlineAZero m)))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ Cq, ∀ x, ‖q m k x‖ ≤ Cq)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    {ι Ω' ΩG : Type*} {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)]
    {Pn : (i : ι) → Measure (Ωn i)} [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG}
    [IsProbabilityMeasure PG] {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {Ψ_est : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {ψ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p)} {U : (i : ι) → Ωn i → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} {W : ΩG → EuclideanSpace ℝ (Fin p)}
    (hr : Tendsto r l atTop) (hΨ_at : Ψ ψStar = ∫ ω, estFnGStarIPCW sys γ pMod eMod q C
      (ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω))) ψStar ω ∂P)
    (hΨ_sep : ∀ ε > 0, ∃ δ > 0, ∀ ψ : EuclideanSpace ℝ (Fin p), ε ≤ dist ψ ψStar → δ ≤ ‖Ψ ψ‖)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) ψStar)
    (hψ_meas : ∀ i, AEMeasurable (ψ_hat i) (Pn i)) (happrox : IsApproxZEstimator l Pn Ψ_est ψ_hat)
    (hZ_approx : ∀ ε > 0,
      Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖r i • Ψ_est i ω (ψ_hat i ω)‖}) l (𝓝 0))
    (heq : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε * ((r i)⁻¹ + ‖ψ_hat i ω - ψStar‖) ≤
      ‖(Ψ_est i ω (ψ_hat i ω) - Ψ (ψ_hat i ω)) - (Ψ_est i ω ψStar - Ψ ψStar)‖}) l (𝓝 0))
    (hU_bound : ∀ i ω ψ, ‖Ψ_est i ω ψ - Ψ ψ‖ ≤ U i ω)
    (hU_tend : ∀ c > 0, Tendsto (fun i ↦ (Pn i).real {ω | c ≤ U i ω}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω ψStar) l Z Pn P')
    (hZ : HasLaw Z (multivariateGaussian 0 (estFnCovMatrix P (estFnGStarIPCW sys γ pMod eMod q C
      (ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω))) ψStar))) P')
    (hW : HasLaw W (multivariateGaussian 0 (sandwichVar V (estFnCovMatrix P (estFnGStarIPCW sys γ
      pMod eMod q C (ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω))) ψStar)))) PG) :
    (∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ dist (ψ_hat i ω) ψStar}) l (𝓝 0)) ∧
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l W Pn PG := by
  let G_ipcw := estFnGStarIPCW sys γ pMod eMod q C
    (ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω))) ψStar
  have hΨ0 : Ψ ψStar = 0 := hΨ_at.trans (theorem_IPCW_DR_unbiased sys hc₀_pos hc₀_le hC hMAR
    hcMod hc_meas hc_pos hcons hnuc hmod hpMod_or_heMod hpMod_meas hpMod_bdd he_meas
    (fun m hm k hmk hk ↦ (he_lp m hm k hmk hk).integrable one_le_two) hγ_meas hq_meas hq_bdd
    hY0_int hYm_int fun k hk ↦ (hH_lp k hk).integrable one_le_two)
  have hDR_lp : MemLp G_ipcw 2 P := memLp_estFnGStarIPCW sys hc₀_pos hc₀_le hC hc_meas hc_pos
    hpMod_meas hpMod_bdd he_meas he_lp hq_meas hq_bdd hH_lp
  have hcons_hat : ∀ ε > 0,
      Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ dist (ψ_hat i ω) ψStar}) l (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_dist_ge_of_isApproxZEstimator ⟨hΨ0, hΨ_sep⟩ happrox
      hU_bound hU_tend hε
  have hS_psd : (estFnCovMatrix P G_ipcw).PosSemidef := by
    rw [estFnCovMatrix_eq_secondMomentMatrix hDR_lp (hΨ_at ▸ hΨ0 : ∫ ω, G_ipcw ω ∂P = 0)]
    exact posSemidef_secondMomentMatrix hDR_lp
  exact ⟨hcons_hat, tendstoInDistribution_huber_sandwich_multivariateGaussian hV hS_psd hr hΨ0
    hΨ_deriv hψ_meas (fun ε hε ↦ by simpa only [dist_eq_norm] using hcons_hat ε hε) hZ_approx
    heq hCLT hZ hW⟩

/-- Unbiasedness of the non-doubly-robust IPCW estimating function `estFnGIPCW`. -/
theorem theorem_IPCW_G_unbiased [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hC : ∀ j, Measurable (C j))
    (hMAR : IsCensoringMAR sys C P) (hcMod : IsCorrectCensoringModel sys C P cMod)
    (hc_meas : ∀ p ≤ K + 1, Measurable (cMod p)) (hc_pos : ∀ p ≤ K + 1,
      ∀ᵐ ω ∂(P.restrict (uncensoredBefore C p)), c₀ ≤ cMod p (histLA sys p ω))
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hpMod_meas : ∀ m ≤ K, Measurable (pMod m)) (hpMod_bdd : ∀ m ≤ K, ∃ Cp, ∀ x, |pMod m x| ≤ Cp)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ Cq, ∀ x, ‖q m k x‖ ≤ Cq)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω, estFnGIPCW sys γ pMod q C
      (ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω))) ψStar ω ∂P = 0 :=
  theorem_IPCW_DR_unbiased sys hc₀_pos hc₀_le hC hMAR hcMod hc_meas hc_pos hcons hnuc hmod
    (Or.inl hpMod) hpMod_meas hpMod_bdd (fun _ _ _ _ _ ↦ measurable_const)
    (fun _ _ _ _ _ ↦ integrable_zero _ _ _) hγ_meas hq_meas hq_bdd hY0_int hYm_int hH_int

/-- Section 9 restricted-window non-doubly-robust IPCW unbiasedness. -/
theorem theorem_IPCW_GWindow_unbiased [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {rMin rMax : ℕ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hC : ∀ j, Measurable (C j))
    (hMAR : IsCensoringMAR sys C P) (hcMod : IsCorrectCensoringModel sys C P cMod)
    (hc_meas : ∀ p ≤ K + 1, Measurable (cMod p)) (hc_pos : ∀ p ≤ K + 1,
      ∀ᵐ ω ∂(P.restrict (uncensoredBefore C p)), c₀ ≤ cMod p (histLA sys p ω))
    (hcons : IsConsistent sys)
    (hnuc_win : IsRestrictedWindowNoUnmeasuredConfounding sys P rMin rMax)
    (hmod_win : HasRestrictedWindow sys P rMin rMax γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hpMod_meas : ∀ m ≤ K, Measurable (pMod m)) (hpMod_bdd : ∀ m ≤ K, ∃ Cp, ∀ x, |pMod m x| ≤ Cp)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
      Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
      ∃ Cq, ∀ x, ‖q m k x‖ ≤ Cq)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω, estFnGWindowIPCW sys rMin rMax γ pMod q C
      (ipcwWeight (fun j ω ↦ cMod j (histLA sys j ω))) ψStar ω ∂P = 0 :=
  theorem_IPCW_GWindow_DR_unbiased sys hc₀_pos hc₀_le hC hMAR hcMod hc_meas hc_pos hcons
    hnuc_win hmod_win (Or.inl hpMod) hpMod_meas hpMod_bdd (fun _ _ _ _ ↦ measurable_const)
    (fun _ _ _ _ ↦ integrable_zero _ _ _) hγ_meas hq_meas hq_bdd hY0_int hYm_int hH_int

end SharedIPCW

end IPCWEstimatingEquations

end Papers.arxiv_2106_12677

end
