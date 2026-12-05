module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Decision.Admissibility.Basic
public import Papers.arxiv_2102_13083.Defs

/-!
# Dominance Order, Minimax Transfer, Balanced-Loss Equivalence, and Covariance Inequality

This module formalizes:

1. **Dominance preorders and minimax transfer** (`\cite{jjmp2012}`): deterministic and
   Markov-kernel minimax transfer from unbalanced loss $\rho(\|\delta - \theta\|^2)$ to additive
   balanced loss $\omega \rho(\|\delta - \delta_0\|^2) + (1 - \omega) \rho(\|\delta - \theta\|^2)$.
2. **Lemma 1.1 (``, Corollary 1 of Marchand & Strawderman 2020)**: exact
   equivalence between dominance under squared-error additive balanced loss for
   $\delta_0(X) + (1 - \omega) g_i(X)$ and dominance under unbalanced squared-error loss for
   $\delta_0(X) + g_i(X)$.
3. **Lemma A.2 (``)**: Chebyshev's covariance inequality for integrable (not
   necessarily $L^2$) monotone/antitone functions of a real-valued random variable.

## Main declarations

- `Papers.arxiv_2102_13083.WeaklyDominatesUnder`, `Papers.arxiv_2102_13083.DominatesUnder`,
  `Papers.arxiv_2102_13083.IsMinimaxDetEstimator`,
  `Papers.arxiv_2102_13083.isMinimaxDetEstimator_of_weaklyDominates`
- `Papers.arxiv_2102_13083.AdditiveBalancedIntegrable`,
  `Papers.arxiv_2102_13083.UnbalancedIntegrable`,
  `Papers.arxiv_2102_13083.isMinimaxDetEstimator_additiveBalanced_of_unbalanced`,
  `Papers.arxiv_2102_13083.additiveBalancedKernelRisk`,
  `Papers.arxiv_2102_13083.iSup_additiveBalancedKernelRisk_le`,
  `Papers.arxiv_2102_13083.isMinimax_additiveBalanced_of_unbalanced`,
  `Papers.arxiv_2102_13083.isMinimax_additiveBalanced_of_weaklyDominates`
- `Papers.arxiv_2102_13083.additiveBalancedLoss_id_eq`,
  `Papers.arxiv_2102_13083.additiveBalancedRisk_id_sub_eq`,
  `Papers.arxiv_2102_13083.weaklyDominatesUnder_additiveBalancedRisk_id_iff`,
  `Papers.arxiv_2102_13083.dominatesUnder_additiveBalancedRisk_id_iff`
- `Papers.arxiv_2102_13083.integral_mul_le_integral_mul_integral_of_monotoneOn_antitoneOn`,
  `Papers.arxiv_2102_13083.integral_mul_le_integral_mul_integral_of_antitoneOn_monotoneOn`,
  `Papers.arxiv_2102_13083.integral_mul_ge_integral_mul_integral_of_monotoneOn`,
  `Papers.arxiv_2102_13083.integral_mul_ge_integral_mul_integral_of_antitoneOn`,
  `Papers.arxiv_2102_13083.integral_mul_le_integral_mul_integral_of_monotone_antitone`,
  `Papers.arxiv_2102_13083.integral_mul_le_integral_mul_integral_of_antitone_monotone`,
  `Papers.arxiv_2102_13083.integral_mul_ge_integral_mul_integral_of_monotone`,
  `Papers.arxiv_2102_13083.integral_mul_ge_integral_mul_integral_of_antitone`

## Source correspondence

- `manuscrit.tex`: ``, Section 2.1 line 134
  (`\cite{jjmp2012}`), ``.

## Formalization notes

- None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

/-! ### 1. Dominance Order and Minimax Transfer -/

section DominanceAndMinimaxOrder

variable {Θ E : Type*}

/-- Weak risk dominance between deterministic estimators under `R`: `∀ θ, R δ₁ θ ≤ R δ₂ θ`. -/
def WeaklyDominatesUnder (R : (E → E) → Θ → ℝ) (δ₁ δ₂ : E → E) : Prop :=
  ∀ θ, R δ₁ θ ≤ R δ₂ θ

lemma weaklyDominatesUnder_def (R : (E → E) → Θ → ℝ) (δ₁ δ₂ : E → E) :
    WeaklyDominatesUnder R δ₁ δ₂ = ∀ θ, R δ₁ θ ≤ R δ₂ θ := rfl

@[simp, grind =] lemma weaklyDominatesUnder_iff (R : (E → E) → Θ → ℝ) (δ₁ δ₂ : E → E) :
    WeaklyDominatesUnder R δ₁ δ₂ ↔ ∀ θ, R δ₁ θ ≤ R δ₂ θ := Iff.rfl

/-- Strict frequentist risk dominance between deterministic estimators under `R`. -/
def DominatesUnder (R : (E → E) → Θ → ℝ) (δ₁ δ₂ : E → E) : Prop :=
  WeaklyDominatesUnder R δ₁ δ₂ ∧ ∃ θ₀, R δ₁ θ₀ < R δ₂ θ₀

lemma dominatesUnder_def (R : (E → E) → Θ → ℝ) (δ₁ δ₂ : E → E) :
    DominatesUnder R δ₁ δ₂ = (WeaklyDominatesUnder R δ₁ δ₂ ∧ ∃ θ₀, R δ₁ θ₀ < R δ₂ θ₀) := rfl

@[simp, grind =] lemma dominatesUnder_iff (R : (E → E) → Θ → ℝ) (δ₁ δ₂ : E → E) :
    DominatesUnder R δ₁ δ₂ ↔ WeaklyDominatesUnder R δ₁ δ₂ ∧ ∃ θ₀, R δ₁ θ₀ < R δ₂ θ₀ := Iff.rfl

lemma weaklyDominatesUnder_refl (R : (E → E) → Θ → ℝ) (δ : E → E) :
    WeaklyDominatesUnder R δ δ := fun _ ↦ le_rfl

lemma WeaklyDominatesUnder.trans {R : (E → E) → Θ → ℝ} {δ₁ δ₂ δ₃ : E → E}
    (h₁₂ : WeaklyDominatesUnder R δ₁ δ₂) (h₂₃ : WeaklyDominatesUnder R δ₂ δ₃) :
    WeaklyDominatesUnder R δ₁ δ₃ := fun θ ↦ (h₁₂ θ).trans (h₂₃ θ)

lemma DominatesUnder.weaklyDominatesUnder {R : (E → E) → Θ → ℝ} {δ₁ δ₂ : E → E}
    (h : DominatesUnder R δ₁ δ₂) : WeaklyDominatesUnder R δ₁ δ₂ := h.1

lemma DominatesUnder.exists_lt {R : (E → E) → Θ → ℝ} {δ₁ δ₂ : E → E}
    (h : DominatesUnder R δ₁ δ₂) : ∃ θ₀, R δ₁ θ₀ < R δ₂ θ₀ := h.2

lemma not_dominatesUnder_self (R : (E → E) → Θ → ℝ) (δ : E → E) :
    ¬ DominatesUnder R δ δ := fun ⟨_, _, hlt⟩ ↦ lt_irrefl _ hlt

lemma DominatesUnder.trans_weaklyDominatesUnder {R : (E → E) → Θ → ℝ} {δ₁ δ₂ δ₃ : E → E}
    (h₁₂ : DominatesUnder R δ₁ δ₂) (h₂₃ : WeaklyDominatesUnder R δ₂ δ₃) :
    DominatesUnder R δ₁ δ₃ :=
  ⟨h₁₂.1.trans h₂₃, let ⟨θ₀, hlt⟩ := h₁₂.2; ⟨θ₀, hlt.trans_le (h₂₃ θ₀)⟩⟩

lemma WeaklyDominatesUnder.trans_dominatesUnder {R : (E → E) → Θ → ℝ} {δ₁ δ₂ δ₃ : E → E}
    (h₁₂ : WeaklyDominatesUnder R δ₁ δ₂) (h₂₃ : DominatesUnder R δ₂ δ₃) :
    DominatesUnder R δ₁ δ₃ :=
  ⟨h₁₂.trans h₂₃.1, let ⟨θ₀, hlt⟩ := h₂₃.2; ⟨θ₀, (h₁₂ θ₀).trans_lt hlt⟩⟩

lemma DominatesUnder.trans {R : (E → E) → Θ → ℝ} {δ₁ δ₂ δ₃ : E → E}
    (h₁₂ : DominatesUnder R δ₁ δ₂) (h₂₃ : DominatesUnder R δ₂ δ₃) :
    DominatesUnder R δ₁ δ₃ := h₁₂.trans_weaklyDominatesUnder h₂₃.weaklyDominatesUnder

lemma DominatesUnder.asymm {R : (E → E) → Θ → ℝ} {δ₁ δ₂ : E → E}
    (h : DominatesUnder R δ₁ δ₂) : ¬ DominatesUnder R δ₂ δ₁ :=
  fun h' ↦ not_dominatesUnder_self R δ₁ (h.trans h')

/-- Minimaxity of a deterministic estimator `δ` among a competitor class `𝒜 : Set (E → E)` under
a real-valued risk `R`, guarded with `BddAbove`. -/
def IsMinimaxDetEstimator (R : (E → E) → Θ → ℝ) (𝒜 : Set (E → E)) (δ : E → E) : Prop :=
  δ ∈ 𝒜 ∧ BddAbove (Set.range (R δ)) ∧
    ∀ δ' ∈ 𝒜, BddAbove (Set.range (R δ')) → ⨆ θ, R δ θ ≤ ⨆ θ, R δ' θ

lemma isMinimaxDetEstimator_def (R : (E → E) → Θ → ℝ) (𝒜 : Set (E → E)) (δ : E → E) :
    IsMinimaxDetEstimator R 𝒜 δ = (δ ∈ 𝒜 ∧ BddAbove (Set.range (R δ)) ∧
      ∀ δ' ∈ 𝒜, BddAbove (Set.range (R δ')) → ⨆ θ, R δ θ ≤ ⨆ θ, R δ' θ) := rfl

@[simp, grind =] lemma isMinimaxDetEstimator_iff (R : (E → E) → Θ → ℝ) (𝒜 : Set (E → E))
    (δ : E → E) :
    IsMinimaxDetEstimator R 𝒜 δ ↔ δ ∈ 𝒜 ∧ BddAbove (Set.range (R δ)) ∧
      ∀ δ' ∈ 𝒜, BddAbove (Set.range (R δ')) → ⨆ θ, R δ θ ≤ ⨆ θ, R δ' θ := Iff.rfl

/-- Any estimator `δ₁ ∈ 𝒜` weakly dominating a minimax deterministic estimator `δ₂` is also
minimax in `𝒜`. -/
theorem isMinimaxDetEstimator_of_weaklyDominates {R : (E → E) → Θ → ℝ} {𝒜 : Set (E → E)}
    {δ₁ δ₂ : E → E} (h₁ : δ₁ ∈ 𝒜) (hdom : WeaklyDominatesUnder R δ₁ δ₂)
    (h₂ : IsMinimaxDetEstimator R 𝒜 δ₂) : IsMinimaxDetEstimator R 𝒜 δ₁ := by
  have hbdd₁ : BddAbove (Set.range (R δ₁)) := by
    obtain ⟨M, hM⟩ := h₂.2.1
    exact ⟨M, Set.forall_mem_range.mpr fun θ ↦ (hdom θ).trans (hM ⟨θ, rfl⟩)⟩
  exact ⟨h₁, hbdd₁, fun δ' hδ' hbdd' ↦ (ciSup_mono h₂.2.1 hdom).trans (h₂.2.2 δ' hδ' hbdd')⟩

end DominanceAndMinimaxOrder

section MinimaxTransfer

lemma estimatorRisk_eq_lintegral_lintegral {Θ E : Type*} [MeasurableSpace Θ]
    [MeasurableSpace E] (ℓ : Θ → E → ℝ≥0∞) (hℓm : ∀ θ, Measurable (ℓ θ)) (P : Kernel Θ E)
    (κ : Kernel E E) (θ : Θ) :
    estimatorRisk ℓ P κ θ = ∫⁻ x, ∫⁻ d, ℓ θ d ∂(κ x) ∂(P θ) := by
  rw [estimatorRisk_def, Kernel.comp_apply,
    Measure.lintegral_bind κ.measurable.aemeasurable (hℓm θ).aemeasurable]

private lemma ciSup_const_mul_nonneg {ι : Type*} {c : ℝ} (hc : 0 ≤ c) {g : ι → ℝ}
    (hbdd : BddAbove (Set.range g)) : (⨆ i, c * g i) = c * ⨆ i, g i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · refine le_antisymm (ciSup_le fun i ↦ mul_le_mul_of_nonneg_left (le_ciSup hbdd i) hc) ?_
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp
    · have hb' : BddAbove (Set.range fun i ↦ c * g i) := by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨c * M, Set.forall_mem_range.mpr fun i ↦ mul_le_mul_of_nonneg_left (hM ⟨i, rfl⟩) hc⟩
      rw [← le_div_iff₀' hcpos]
      exact ciSup_le fun i ↦ (le_div_iff₀' hcpos).mpr (le_ciSup hb' i)

private lemma ofReal_ciSup_eq_iSup_ofReal {ι : Type*} {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i)
    (hbdd : BddAbove (Set.range g)) :
    ENNReal.ofReal (⨆ i, g i) = ⨆ i, ENNReal.ofReal (g i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · refine le_antisymm ?_ (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd i))
    have htop : (⨆ j, ENNReal.ofReal (g j)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd j))
    refine ENNReal.ofReal_le_iff_le_toReal htop |>.mpr (ciSup_le fun i ↦ ?_)
    have := ENNReal.toReal_mono htop (le_iSup (fun j ↦ ENNReal.ofReal (g j)) i)
    rwa [ENNReal.toReal_ofReal (hg i)] at this

variable {Θ E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Measurable estimators with integrable additive balanced loss under `P θ` for all `θ`. -/
def AdditiveBalancedIntegrable (ω : ℝ) (ρ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E)
    (P : Θ → Measure E) : Set (E → E) :=
  {δ : E → E | Measurable δ ∧
    ∀ θ, Integrable (fun x ↦ additiveBalancedLoss ω ρ δ₀ γ θ x (δ x)) (P θ)}

/-- Measurable estimators with integrable unbalanced loss `ρ (‖δ x - γ θ‖ ^ 2)` under `P θ`. -/
def UnbalancedIntegrable (ρ : ℝ → ℝ) (γ : Θ → E) (P : Θ → Measure E) : Set (E → E) :=
  {δ : E → E | Measurable δ ∧ ∀ θ, Integrable (fun x ↦ ρ (‖δ x - γ θ‖ ^ 2)) (P θ)}

lemma additiveBalancedIntegrable_subset_unbalancedIntegrable [BorelSpace E] {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {ρ : ℝ → ℝ}
    (hρm : Measurable (fun t : ℝ ↦ if 0 ≤ t then ρ t else ρ 0)) (hρ : ∀ t ≥ 0, 0 ≤ ρ t)
    (δ₀ : E → E) (γ : Θ → E) (P : Θ → Measure E) :
    AdditiveBalancedIntegrable ω ρ δ₀ γ P ⊆ UnbalancedIntegrable ρ γ P := by
  rintro δ ⟨hδm, hint⟩
  refine ⟨hδm, fun θ ↦ ?_⟩
  have hpos : 0 < 1 - ω := sub_pos.mpr hω.2
  have hae : AEStronglyMeasurable (fun x ↦ (1 - ω) * ρ (‖δ x - γ θ‖ ^ 2)) (P θ) := by
    have heq : (fun x ↦ (1 - ω) * ρ (‖δ x - γ θ‖ ^ 2)) =
        fun x ↦ (1 - ω) * (if 0 ≤ ‖δ x - γ θ‖ ^ 2 then ρ (‖δ x - γ θ‖ ^ 2) else ρ 0) := by
      ext x; simp
    rw [heq]
    exact (measurable_const.mul (hρm.comp (by fun_prop))).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂P θ,
      ‖(1 - ω) * ρ (‖δ x - γ θ‖ ^ 2)‖ ≤ additiveBalancedLoss ω ρ δ₀ γ θ x (δ x) := by
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg hpos.le (hρ _ (sq_nonneg _))), additiveBalancedLoss_def]
    exact le_add_of_nonneg_left (mul_nonneg hω.1 (hρ _ (sq_nonneg _)))
  simpa only [inv_mul_cancel_left₀ hpos.ne'] using ((hint θ).mono' hae hbound).const_mul (1 - ω)⁻¹

lemma target_mem_additiveBalancedIntegrable_iff {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1)
    {ρ : ℝ → ℝ} (hρ0 : ρ 0 = 0) (δ₀ : E → E) (γ : Θ → E) (P : Θ → Measure E) :
    δ₀ ∈ AdditiveBalancedIntegrable ω ρ δ₀ γ P ↔ δ₀ ∈ UnbalancedIntegrable ρ γ P := by
  have hpos : 0 < 1 - ω := sub_pos.mpr hω.2
  have heq : ∀ θ x, additiveBalancedLoss ω ρ δ₀ γ θ x (δ₀ x) =
      (1 - ω) * ρ (‖δ₀ x - γ θ‖ ^ 2) := fun θ x ↦ by
    rw [additiveBalancedLoss_target, hρ0, mul_zero, zero_add]
  refine ⟨fun ⟨hδm, hint⟩ ↦ ⟨hδm, fun θ ↦ ?_⟩, fun ⟨hδm, hint⟩ ↦ ⟨hδm, fun θ ↦ ?_⟩⟩
  · simpa only [inv_mul_cancel_left₀ hpos.ne'] using
      ((hint θ).congr (ae_of_all _ fun x ↦ heq θ x)).const_mul (1 - ω)⁻¹
  · exact ((hint θ).const_mul (1 - ω)).congr (ae_of_all _ fun x ↦ (heq θ x).symm)

/-- **Minimax transfer (deterministic version, `\cite{jjmp2012}`)**: if `ω ∈ [0, 1)`, `ρ 0 = 0`,
`ρ ≥ 0` on `[0, ∞)`, and `δ₀` is minimax under unbalanced risk among `UnbalancedIntegrable`
estimators, then `δ₀` is minimax under `additiveBalancedRisk ω ρ δ₀ γ P` among
`AdditiveBalancedIntegrable` estimators. -/
theorem isMinimaxDetEstimator_additiveBalanced_of_unbalanced [BorelSpace E] {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {ρ : ℝ → ℝ}
    (hρm : Measurable (fun t : ℝ ↦ if 0 ≤ t then ρ t else ρ 0)) (hρ0 : ρ 0 = 0)
    (hρ : ∀ t ≥ 0, 0 ≤ ρ t) {δ₀ : E → E} {γ : Θ → E} {P : Θ → Measure E}
    (hmin : IsMinimaxDetEstimator (unbalancedRisk ρ γ P) (UnbalancedIntegrable ρ γ P) δ₀) :
    IsMinimaxDetEstimator (additiveBalancedRisk ω ρ δ₀ γ P)
      (AdditiveBalancedIntegrable ω ρ δ₀ γ P) δ₀ := by
  have hpos : 0 < 1 - ω := sub_pos.mpr hω.2
  have hδ₀ : δ₀ ∈ AdditiveBalancedIntegrable ω ρ δ₀ γ P :=
    (target_mem_additiveBalancedIntegrable_iff hω hρ0 δ₀ γ P).mpr hmin.1
  have hbdd₀ : BddAbove (Set.range (additiveBalancedRisk ω ρ δ₀ γ P δ₀)) := by
    obtain ⟨M, hM⟩ := hmin.2.1
    refine ⟨(1 - ω) * M, Set.forall_mem_range.mpr fun θ ↦ ?_⟩
    rw [additiveBalancedRisk_target hρ0]
    exact mul_le_mul_of_nonneg_left (hM ⟨θ, rfl⟩) hpos.le
  refine ⟨hδ₀, hbdd₀, fun δ' hδ' hbdd' ↦ ?_⟩
  have hδ'_unbal : δ' ∈ UnbalancedIntegrable ρ γ P :=
    additiveBalancedIntegrable_subset_unbalancedIntegrable hω hρm hρ δ₀ γ P hδ'
  have hle : ∀ θ, (1 - ω) * unbalancedRisk ρ γ P δ' θ ≤
      additiveBalancedRisk ω ρ δ₀ γ P δ' θ := fun θ ↦ by
    rw [unbalancedRisk_def, additiveBalancedRisk_def, ← integral_const_mul]
    refine integral_mono ((hδ'_unbal.2 θ).const_mul (1 - ω)) (hδ'.2 θ) fun x ↦ ?_
    rw [additiveBalancedLoss_def]
    exact le_add_of_nonneg_left (mul_nonneg hω.1 (hρ _ (sq_nonneg _)))
  have hbdd'_unbal : BddAbove (Set.range (unbalancedRisk ρ γ P δ')) := by
    obtain ⟨M, hM⟩ := hbdd'
    exact ⟨M / (1 - ω), Set.forall_mem_range.mpr fun θ ↦
      (le_div_iff₀' hpos).mpr ((hle θ).trans (hM ⟨θ, rfl⟩))⟩
  calc ⨆ θ, additiveBalancedRisk ω ρ δ₀ γ P δ₀ θ
      = ⨆ θ, (1 - ω) * unbalancedRisk ρ γ P δ₀ θ := by simp_rw [additiveBalancedRisk_target hρ0]
    _ = (1 - ω) * ⨆ θ, unbalancedRisk ρ γ P δ₀ θ := ciSup_const_mul_nonneg hpos.le hmin.2.1
    _ ≤ (1 - ω) * ⨆ θ, unbalancedRisk ρ γ P δ' θ :=
          mul_le_mul_of_nonneg_left (hmin.2.2 δ' hδ'_unbal hbdd'_unbal) hpos.le
    _ = ⨆ θ, (1 - ω) * unbalancedRisk ρ γ P δ' θ :=
          (ciSup_const_mul_nonneg hpos.le hbdd'_unbal).symm
    _ ≤ ⨆ θ, additiveBalancedRisk ω ρ δ₀ γ P δ' θ := ciSup_mono hbdd' hle

variable [MeasurableSpace Θ]

/-- Extended-real balanced risk of a randomized Markov kernel `κ : Kernel E E` under the additive
balanced loss `additiveBalancedLoss ω ρ δ₀ γ`. -/
def additiveBalancedKernelRisk (ω : ℝ) (ρ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E)
    (P : Kernel Θ E) (κ : Kernel E E) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ d, ENNReal.ofReal (additiveBalancedLoss ω ρ δ₀ γ θ x d) ∂(κ x) ∂(P θ)

/-- Definitional unfolding of `Papers.arxiv_2102_13083.additiveBalancedKernelRisk`. -/
lemma additiveBalancedKernelRisk_def (ω : ℝ) (ρ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E)
    (P : Kernel Θ E) (κ : Kernel E E) (θ : Θ) :
    additiveBalancedKernelRisk ω ρ δ₀ γ P κ θ =
      ∫⁻ x, ∫⁻ d, ENNReal.ofReal (additiveBalancedLoss ω ρ δ₀ γ θ x d) ∂(κ x) ∂(P θ) := rfl

/-- **Kernel-level minimax transfer (`\cite{jjmp2012}`)**: if `Kernel.deterministic δ₀ hδ₀m` is
minimax (`ProbabilityTheory.IsMinimaxEstimator`) under unbalanced loss
`fun θ d ↦ ENNReal.ofReal (ρ (‖d - γ θ‖ ^ 2))`, then it minimizes the worst-case
`additiveBalancedKernelRisk` over all Markov kernels `κ : Kernel E E`. -/
theorem iSup_additiveBalancedKernelRisk_le [BorelSpace E] {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {ρ : ℝ → ℝ}
    (hρm : Measurable (fun t : ℝ ↦ if 0 ≤ t then ρ t else ρ 0)) (hρ0 : ρ 0 = 0)
    (hρ : ∀ t ≥ 0, 0 ≤ ρ t) {δ₀ : E → E} (hδ₀m : Measurable δ₀) (γ : Θ → E) (P : Kernel Θ E)
    (hmin : IsMinimaxEstimator (fun θ d ↦ ENNReal.ofReal (ρ (‖d - γ θ‖ ^ 2))) P
      (Kernel.deterministic δ₀ hδ₀m))
    (κ : Kernel E E) [IsMarkovKernel κ] :
    ⨆ θ, additiveBalancedKernelRisk ω ρ δ₀ γ P (Kernel.deterministic δ₀ hδ₀m) θ ≤
      ⨆ θ, additiveBalancedKernelRisk ω ρ δ₀ γ P κ θ := by
  let ρm : ℝ → ℝ := fun t ↦ if 0 ≤ t then ρ t else ρ 0
  let ℓu : Θ → E → ℝ≥0∞ := fun θ d ↦ ENNReal.ofReal (ρ (‖d - γ θ‖ ^ 2))
  have hℓum : ∀ θ, Measurable (ℓu θ) := fun θ ↦ by
    have heq : ℓu θ = fun d ↦ ENNReal.ofReal (ρm (‖d - γ θ‖ ^ 2)) := by
      ext d; simp [ℓu, ρm]
    rw [heq]; exact (hρm.comp (by fun_prop)).ennreal_ofReal
  have hpos : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2.le
  have htarget : ∀ θ, additiveBalancedKernelRisk ω ρ δ₀ γ P (Kernel.deterministic δ₀ hδ₀m) θ =
      ENNReal.ofReal (1 - ω) * estimatorRisk ℓu P (Kernel.deterministic δ₀ hδ₀m) θ := fun θ ↦ by
    rw [additiveBalancedKernelRisk_def, estimatorRisk_eq_lintegral_lintegral ℓu hℓum,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    have hm1 : Measurable fun d : E ↦ ENNReal.ofReal (additiveBalancedLoss ω ρ δ₀ γ θ x d) := by
      have heq : (fun d : E ↦ ENNReal.ofReal (additiveBalancedLoss ω ρ δ₀ γ θ x d)) =
          fun d : E ↦ ENNReal.ofReal (ω * ρm (‖d - δ₀ x‖ ^ 2) +
            (1 - ω) * ρm (‖d - γ θ‖ ^ 2)) := by
        ext d; simp [additiveBalancedLoss_def, ρm]
      rw [heq]
      exact (((hρm.comp (by fun_prop)).const_mul ω).add
        ((hρm.comp (by fun_prop)).const_mul (1 - ω))).ennreal_ofReal
    rw [Kernel.deterministic_apply, lintegral_dirac' _ hm1, lintegral_dirac' _ (hℓum θ),
      additiveBalancedLoss_target, hρ0, mul_zero, zero_add, ENNReal.ofReal_mul hpos]
  have hlower : ∀ θ, ENNReal.ofReal (1 - ω) * estimatorRisk ℓu P κ θ ≤
      additiveBalancedKernelRisk ω ρ δ₀ γ P κ θ := fun θ ↦ by
    rw [additiveBalancedKernelRisk_def, estimatorRisk_eq_lintegral_lintegral ℓu hℓum,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun x ↦ ?_
    rw [← lintegral_const_mul _ (hℓum θ)]
    refine lintegral_mono fun d ↦ ?_
    rw [← ENNReal.ofReal_mul hpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [additiveBalancedLoss_def]
    exact le_add_of_nonneg_left (mul_nonneg hω.1 (hρ _ (sq_nonneg _)))
  have hmin_le : ⨆ θ, estimatorRisk ℓu P (Kernel.deterministic δ₀ hδ₀m) θ ≤
      ⨆ θ, estimatorRisk ℓu P κ θ := by
    rw [hmin.iSup_estimatorRisk_eq]
    exact minimaxRisk_le_iSup_estimatorRisk ℓu P κ
  calc ⨆ θ, additiveBalancedKernelRisk ω ρ δ₀ γ P (Kernel.deterministic δ₀ hδ₀m) θ
      = ⨆ θ, ENNReal.ofReal (1 - ω) * estimatorRisk ℓu P (Kernel.deterministic δ₀ hδ₀m) θ := by
          simp_rw [htarget]
    _ = ENNReal.ofReal (1 - ω) * ⨆ θ, estimatorRisk ℓu P (Kernel.deterministic δ₀ hδ₀m) θ := by
          rw [← ENNReal.mul_iSup]
    _ ≤ ENNReal.ofReal (1 - ω) * ⨆ θ, estimatorRisk ℓu P κ θ := by gcongr
    _ = ⨆ θ, ENNReal.ofReal (1 - ω) * estimatorRisk ℓu P κ θ := by rw [ENNReal.mul_iSup]
    _ ≤ ⨆ θ, additiveBalancedKernelRisk ω ρ δ₀ γ P κ θ := iSup_mono hlower

/-- **Minimax transfer from `ProbabilityTheory.IsMinimaxEstimator` (`\cite{jjmp2012}`)**:
if `δ₀` is minimax under unbalanced loss `fun θ x ↦ ENNReal.ofReal (ρ (‖x - θ‖ ^ 2))` in the
sense of `ProbabilityTheory.IsMinimaxEstimator` and has bounded-above finite unbalanced risk, then
`δ₀` is minimax under `additiveBalancedRisk ω ρ δ₀ id (fun θ ↦ P θ)`. -/
theorem isMinimax_additiveBalanced_of_unbalanced [BorelSpace E] {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {ρ : ℝ → ℝ}
    (hρm : Measurable (fun t : ℝ ↦ if 0 ≤ t then ρ t else ρ 0)) (hρ0 : ρ 0 = 0)
    (hρ : ∀ t ≥ 0, 0 ≤ ρ t) {δ₀ : E → E} (hδ₀m : Measurable δ₀) (P : Kernel E E)
    (hmin : IsMinimaxEstimator (fun θ x ↦ ENNReal.ofReal (ρ (‖x - θ‖ ^ 2))) P
      (Kernel.deterministic δ₀ hδ₀m))
    (hint₀ : ∀ θ, Integrable (fun x ↦ ρ (‖δ₀ x - θ‖ ^ 2)) (P θ))
    (hbdd₀ : BddAbove (Set.range (unbalancedRisk ρ id (fun θ ↦ P θ) δ₀))) :
    IsMinimaxDetEstimator (additiveBalancedRisk ω ρ δ₀ id (fun θ ↦ P θ))
      (AdditiveBalancedIntegrable ω ρ δ₀ id (fun θ ↦ P θ)) δ₀ := by
  refine isMinimaxDetEstimator_additiveBalanced_of_unbalanced hω hρm hρ0 hρ
    ⟨⟨hδ₀m, hint₀⟩, hbdd₀, fun δ' ⟨hδ'm, hint'⟩ hbdd' ↦ ?_⟩
  let ρm : ℝ → ℝ := fun t ↦ if 0 ≤ t then ρ t else ρ 0
  let ℓu : E → E → ℝ≥0∞ := fun θ d ↦ ENNReal.ofReal (ρ (‖d - θ‖ ^ 2))
  have hℓum : ∀ θ, Measurable (ℓu θ) := fun θ ↦ by
    have heq : ℓu θ = fun d ↦ ENNReal.ofReal (ρm (‖d - θ‖ ^ 2)) := by
      ext d; simp [ℓu, ρm]
    rw [heq]; exact (hρm.comp (by fun_prop)).ennreal_ofReal
  have hmin_le : ⨆ θ, estimatorRisk ℓu P (Kernel.deterministic δ₀ hδ₀m) θ ≤
      ⨆ θ, estimatorRisk ℓu P (Kernel.deterministic δ' hδ'm) θ := by
    rw [hmin.iSup_estimatorRisk_eq]
    exact minimaxRisk_le_iSup_estimatorRisk ℓu P (Kernel.deterministic δ' hδ'm)
  have hrisk_eq : ∀ {δ : E → E} (hδm : Measurable δ),
      (∀ θ, Integrable (fun x ↦ ρ (‖δ x - θ‖ ^ 2)) (P θ)) →
      ∀ θ, estimatorRisk ℓu P (Kernel.deterministic δ hδm) θ =
        ENNReal.ofReal (unbalancedRisk ρ id (fun θ ↦ P θ) δ θ) := fun {δ} hδm hint θ ↦ by
    rw [estimatorRisk_eq_lintegral_lintegral ℓu hℓum]
    have hdirac : (fun x ↦ ∫⁻ d, ℓu θ d ∂(Kernel.deterministic δ hδm x)) =
        fun x ↦ ENNReal.ofReal (ρ (‖δ x - θ‖ ^ 2)) := by
      ext x; rw [Kernel.deterministic_apply, lintegral_dirac' _ (hℓum θ)]
    rw [hdirac, unbalancedRisk_def]
    simp only [id_eq]
    exact (ofReal_integral_eq_lintegral_ofReal (hint θ)
      (ae_of_all _ fun x ↦ hρ _ (sq_nonneg _))).symm
  simp_rw [hrisk_eq hδ₀m hint₀, hrisk_eq hδ'm hint'] at hmin_le
  have hnn₀ : ∀ θ, 0 ≤ unbalancedRisk ρ id (fun θ ↦ P θ) δ₀ θ :=
    fun θ ↦ integral_nonneg fun x ↦ hρ _ (sq_nonneg _)
  have hnn' : ∀ θ, 0 ≤ unbalancedRisk ρ id (fun θ ↦ P θ) δ' θ :=
    fun θ ↦ integral_nonneg fun x ↦ hρ _ (sq_nonneg _)
  rw [← ofReal_ciSup_eq_iSup_ofReal hnn₀ hbdd₀, ← ofReal_ciSup_eq_iSup_ofReal hnn' hbdd']
    at hmin_le
  have hsup_nn' : 0 ≤ ⨆ θ, unbalancedRisk ρ id (fun θ ↦ P θ) δ' θ := by
    rcases isEmpty_or_nonempty E with hE | hne
    · simp
    · obtain ⟨θ₀⟩ := hne; exact (hnn' θ₀).trans (le_ciSup hbdd' θ₀)
  exact (ENNReal.ofReal_le_ofReal_iff hsup_nn').mp hmin_le

/-- Any `AdditiveBalancedIntegrable` estimator weakly dominating `δ₀` under
`additiveBalancedRisk ω ρ δ₀ id (fun θ ↦ P θ)` is also minimax. -/
theorem isMinimax_additiveBalanced_of_weaklyDominates [BorelSpace E] {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {ρ : ℝ → ℝ}
    (hρm : Measurable (fun t : ℝ ↦ if 0 ≤ t then ρ t else ρ 0)) (hρ0 : ρ 0 = 0)
    (hρ : ∀ t ≥ 0, 0 ≤ ρ t) {δ₀ δ₁ : E → E} (hδ₀m : Measurable δ₀) (P : Kernel E E)
    (hmin : IsMinimaxEstimator (fun θ x ↦ ENNReal.ofReal (ρ (‖x - θ‖ ^ 2))) P
      (Kernel.deterministic δ₀ hδ₀m))
    (hint₀ : ∀ θ, Integrable (fun x ↦ ρ (‖δ₀ x - θ‖ ^ 2)) (P θ))
    (hbdd₀ : BddAbove (Set.range (unbalancedRisk ρ id (fun θ ↦ P θ) δ₀)))
    (hδ₁ : δ₁ ∈ AdditiveBalancedIntegrable ω ρ δ₀ id (fun θ ↦ P θ))
    (hdom : WeaklyDominatesUnder (additiveBalancedRisk ω ρ δ₀ id (fun θ ↦ P θ)) δ₁ δ₀) :
    IsMinimaxDetEstimator (additiveBalancedRisk ω ρ δ₀ id (fun θ ↦ P θ))
      (AdditiveBalancedIntegrable ω ρ δ₀ id (fun θ ↦ P θ)) δ₁ :=
  isMinimaxDetEstimator_of_weaklyDominates hδ₁ hdom
    (isMinimax_additiveBalanced_of_unbalanced hω hρm hρ0 hρ hδ₀m P hmin hint₀ hbdd₀)

end MinimaxTransfer

/-! ### 2. Lemma 1.1: Squared-Error Balanced-Loss Dominance Equivalence -/

section Lemma1_1

variable {Θ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise algebraic identity for squared-error additive balanced loss (``):
$L_\omega(\theta, \delta_0(x) + (1 - \omega) g(x)) = (1 - \omega)\|\delta_0(x) - \gamma(\theta)\|^2
+ (1 - \omega)^2 (\|\delta_0(x) + g(x) - \gamma(\theta)\|^2
- \|\delta_0(x) - \gamma(\theta)\|^2)$. -/
theorem additiveBalancedLoss_id_eq (ω : ℝ) (δ₀ : E → E) (γ : Θ → E) (θ : Θ) (x : E)
    (g : E → E) :
    additiveBalancedLoss ω id δ₀ γ θ x (δ₀ x + (1 - ω) • g x) =
      (1 - ω) * ‖δ₀ x - γ θ‖ ^ 2 +
        (1 - ω) ^ 2 * (‖δ₀ x + g x - γ θ‖ ^ 2 - ‖δ₀ x - γ θ‖ ^ 2) := by
  rw [additiveBalancedLoss_def, id_eq, id_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have h1 : δ₀ x + (1 - ω) • g x - γ θ = (δ₀ x - γ θ) + (1 - ω) • g x := by abel
  have h2 : δ₀ x + g x - γ θ = (δ₀ x - γ θ) + g x := by abel
  rw [h1, h2, norm_add_sq_real, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

variable [MeasurableSpace E]

private lemma integrable_additiveBalancedLoss_id {ω : ℝ} {δ₀ g : E → E} {γ : Θ → E}
    {μ : Measure E} {θ : Θ} (h0 : Integrable (fun x ↦ ‖δ₀ x - γ θ‖ ^ 2) μ)
    (hg : Integrable (fun x ↦ ‖δ₀ x + g x - γ θ‖ ^ 2) μ) :
    Integrable (fun x ↦ additiveBalancedLoss ω id δ₀ γ θ x (δ₀ x + (1 - ω) • g x)) μ := by
  simp_rw [additiveBalancedLoss_id_eq]
  exact (h0.const_mul (1 - ω)).add ((hg.sub h0).const_mul ((1 - ω) ^ 2))

/-- Risk difference identity for squared-error additive balanced loss (``). -/
theorem additiveBalancedRisk_id_sub_eq (ω : ℝ) (δ₀ : E → E) (γ : Θ → E) (P : Θ → Measure E)
    (g₁ g₂ : E → E) (θ : Θ) (h0 : Integrable (fun x ↦ ‖δ₀ x - γ θ‖ ^ 2) (P θ))
    (h1 : Integrable (fun x ↦ ‖δ₀ x + g₁ x - γ θ‖ ^ 2) (P θ))
    (h2 : Integrable (fun x ↦ ‖δ₀ x + g₂ x - γ θ‖ ^ 2) (P θ)) :
    additiveBalancedRisk ω id δ₀ γ P (fun x ↦ δ₀ x + (1 - ω) • g₁ x) θ -
        additiveBalancedRisk ω id δ₀ γ P (fun x ↦ δ₀ x + (1 - ω) • g₂ x) θ =
      (1 - ω) ^ 2 *
        (squaredErrorRisk γ P (fun x ↦ δ₀ x + g₁ x) θ -
          squaredErrorRisk γ P (fun x ↦ δ₀ x + g₂ x) θ) := by
  have hint1 := integrable_additiveBalancedLoss_id (ω := ω) h0 h1
  have hint2 := integrable_additiveBalancedLoss_id (ω := ω) h0 h2
  rw [additiveBalancedRisk_def, additiveBalancedRisk_def, ← integral_sub hint1 hint2,
    squaredErrorRisk_def, squaredErrorRisk_def, ← integral_sub h1 h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [additiveBalancedLoss_id_eq, additiveBalancedLoss_id_eq]; ring

/-- Weak dominance equivalence under squared-error additive balanced loss
(``). -/
theorem weaklyDominatesUnder_additiveBalancedRisk_id_iff {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) 1)
    (δ₀ : E → E) (γ : Θ → E) (P : Θ → Measure E) (g₁ g₂ : E → E)
    (h0 : ∀ θ, Integrable (fun x ↦ ‖δ₀ x - γ θ‖ ^ 2) (P θ))
    (h1 : ∀ θ, Integrable (fun x ↦ ‖δ₀ x + g₁ x - γ θ‖ ^ 2) (P θ))
    (h2 : ∀ θ, Integrable (fun x ↦ ‖δ₀ x + g₂ x - γ θ‖ ^ 2) (P θ)) :
    WeaklyDominatesUnder (additiveBalancedRisk ω id δ₀ γ P)
        (fun x ↦ δ₀ x + (1 - ω) • g₁ x) (fun x ↦ δ₀ x + (1 - ω) • g₂ x) ↔
      WeaklyDominatesUnder (squaredErrorRisk γ P)
        (fun x ↦ δ₀ x + g₁ x) (fun x ↦ δ₀ x + g₂ x) := by
  have hpos : 0 < (1 - ω) ^ 2 := sq_pos_of_pos (sub_pos.mpr hω.2)
  refine forall_congr' fun θ ↦ ?_
  rw [← sub_nonpos, additiveBalancedRisk_id_sub_eq ω δ₀ γ P g₁ g₂ θ (h0 θ) (h1 θ) (h2 θ)]
  exact ⟨fun h ↦ sub_nonpos.mp (nonpos_of_mul_nonpos_right h hpos),
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr h)⟩

/-- **Lemma 1.1 (``, Corollary 1 of Marchand & Strawderman 2020)**: for
$\omega \in (0, 1)$, $\delta_0(X) + (1 - \omega) g_1(X)$ dominates $\delta_0(X) + (1 - \omega)
g_2(X)$ under squared-error additive balanced loss if and only if $\delta_0(X) + g_1(X)$ dominates
$\delta_0(X) + g_2(X)$ under unbalanced squared-error loss. -/
theorem dominatesUnder_additiveBalancedRisk_id_iff {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) 1)
    (δ₀ : E → E) (γ : Θ → E) (P : Θ → Measure E) (g₁ g₂ : E → E)
    (h0 : ∀ θ, Integrable (fun x ↦ ‖δ₀ x - γ θ‖ ^ 2) (P θ))
    (h1 : ∀ θ, Integrable (fun x ↦ ‖δ₀ x + g₁ x - γ θ‖ ^ 2) (P θ))
    (h2 : ∀ θ, Integrable (fun x ↦ ‖δ₀ x + g₂ x - γ θ‖ ^ 2) (P θ)) :
    DominatesUnder (additiveBalancedRisk ω id δ₀ γ P)
        (fun x ↦ δ₀ x + (1 - ω) • g₁ x) (fun x ↦ δ₀ x + (1 - ω) • g₂ x) ↔
      DominatesUnder (squaredErrorRisk γ P)
        (fun x ↦ δ₀ x + g₁ x) (fun x ↦ δ₀ x + g₂ x) := by
  have hpos : 0 < (1 - ω) ^ 2 := sq_pos_of_pos (sub_pos.mpr hω.2)
  refine and_congr
    (weaklyDominatesUnder_additiveBalancedRisk_id_iff hω δ₀ γ P g₁ g₂ h0 h1 h2)
    (exists_congr fun θ₀ ↦ ?_)
  rw [← sub_neg, additiveBalancedRisk_id_sub_eq ω δ₀ γ P g₁ g₂ θ₀ (h0 θ₀) (h1 θ₀) (h2 θ₀)]
  exact ⟨fun h ↦ sub_neg.mp (neg_of_mul_neg_right h hpos.le),
    fun h ↦ mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)⟩

end Lemma1_1

/-! ### 3. Lemma A.2: Chebyshev Covariance Inequality Without $L^2$ Restriction -/

section ChebyshevCovariance

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [LinearOrder α]

/-- **Lemma A.2 (``, opposite-monotonicity on `s`)**: for a probability measure `μ`,
an observable `Y : Ω → α` taking values in `s` almost surely, `MonotoneOn g s`, `AntitoneOn h s`,
and integrable `g ∘ Y`, `h ∘ Y`, and `(g ∘ Y) * (h ∘ Y)` (with no $L^2$ assumption),
$\mathbb{E}[g(Y) h(Y)] \le \mathbb{E}[g(Y)] \mathbb{E}[h(Y)]$. -/
theorem integral_mul_le_integral_mul_integral_of_monotoneOn_antitoneOn {Y : Ω → α}
    {s : Set α} (hYs : ∀ᵐ ω ∂μ, Y ω ∈ s) {g h : α → ℝ} (hg_mono : MonotoneOn g s)
    (hh_anti : AntitoneOn h s) (hg_int : Integrable (g ∘ Y) μ) (hh_int : Integrable (h ∘ Y) μ)
    (hgh_int : Integrable (fun ω ↦ g (Y ω) * h (Y ω)) μ) :
    ∫ ω, g (Y ω) * h (Y ω) ∂μ ≤ (∫ ω, g (Y ω) ∂μ) * (∫ ω, h (Y ω) ∂μ) := by
  let F : Ω × Ω → ℝ := fun p ↦ (g (Y p.1) - g (Y p.2)) * (h (Y p.1) - h (Y p.2))
  have h11 : Integrable (fun p : Ω × Ω ↦ g (Y p.1) * h (Y p.1)) (μ.prod μ) := by
    simpa using hgh_int.mul_prod (integrable_const (1 : ℝ))
  have h22 : Integrable (fun p : Ω × Ω ↦ g (Y p.2) * h (Y p.2)) (μ.prod μ) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod hgh_int
  have h12 : Integrable (fun p : Ω × Ω ↦ g (Y p.1) * h (Y p.2)) (μ.prod μ) :=
    hg_int.mul_prod hh_int
  have h21 : Integrable (fun p : Ω × Ω ↦ g (Y p.2) * h (Y p.1)) (μ.prod μ) := by
    simpa only [Function.comp_apply, mul_comm] using hh_int.mul_prod hg_int
  have hF_nonpos : ∀ᵐ p ∂(μ.prod μ), F p ≤ 0 := by
    have hae1 : ∀ᵐ p : Ω × Ω ∂(μ.prod μ), Y p.1 ∈ s :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hYs
    have hae2 : ∀ᵐ p : Ω × Ω ∂(μ.prod μ), Y p.2 ∈ s :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hYs
    filter_upwards [hae1, hae2] with p hp1 hp2
    rcases le_total (Y p.1) (Y p.2) with hle | hle
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hg_mono hp1 hp2 hle))
        (sub_nonneg.mpr (hh_anti hp1 hp2 hle))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hg_mono hp2 hp1 hle))
        (sub_nonpos.mpr (hh_anti hp2 hp1 hle))
  have hint_nonpos : ∫ p, F p ∂(μ.prod μ) ≤ 0 := integral_nonpos_of_ae hF_nonpos
  have hI11 : ∫ p : Ω × Ω, g (Y p.1) * h (Y p.1) ∂(μ.prod μ) = ∫ ω, g (Y ω) * h (Y ω) ∂μ := by
    simpa using integral_prod_mul (μ := μ) (ν := μ) (fun ω ↦ g (Y ω) * h (Y ω)) (fun _ ↦ (1 : ℝ))
  have hI22 : ∫ p : Ω × Ω, g (Y p.2) * h (Y p.2) ∂(μ.prod μ) = ∫ ω, g (Y ω) * h (Y ω) ∂μ := by
    simpa using integral_prod_mul (μ := μ) (ν := μ) (fun _ ↦ (1 : ℝ)) (fun ω ↦ g (Y ω) * h (Y ω))
  have hI12 : ∫ p : Ω × Ω, g (Y p.1) * h (Y p.2) ∂(μ.prod μ) =
      (∫ ω, g (Y ω) ∂μ) * (∫ ω, h (Y ω) ∂μ) := integral_prod_mul (g ∘ Y) (h ∘ Y)
  have hI21 : ∫ p : Ω × Ω, g (Y p.2) * h (Y p.1) ∂(μ.prod μ) =
      (∫ ω, g (Y ω) ∂μ) * (∫ ω, h (Y ω) ∂μ) := by
    change ∫ p : Ω × Ω, (g ∘ Y) p.2 * (h ∘ Y) p.1 ∂(μ.prod μ) = _
    simp_rw [mul_comm ((g ∘ Y) _) ((h ∘ Y) _)]
    rw [integral_prod_mul (h ∘ Y) (g ∘ Y), mul_comm]; rfl
  have hsub : ∫ p, F p ∂(μ.prod μ) =
      (∫ p, g (Y p.1) * h (Y p.1) ∂(μ.prod μ) + ∫ p, g (Y p.2) * h (Y p.2) ∂(μ.prod μ)) -
      (∫ p, g (Y p.1) * h (Y p.2) ∂(μ.prod μ) + ∫ p, g (Y p.2) * h (Y p.1) ∂(μ.prod μ)) := by
    have hF_eq : ∀ p, F p = (g (Y p.1) * h (Y p.1) + g (Y p.2) * h (Y p.2)) -
        (g (Y p.1) * h (Y p.2) + g (Y p.2) * h (Y p.1)) := fun p ↦ by simp only [F]; ring
    simp_rw [hF_eq]
    have hadd1 : Integrable (fun p ↦ g (Y p.1) * h (Y p.1) + g (Y p.2) * h (Y p.2)) (μ.prod μ) :=
      h11.add h22
    have hadd2 : Integrable (fun p ↦ g (Y p.1) * h (Y p.2) + g (Y p.2) * h (Y p.1)) (μ.prod μ) :=
      h12.add h21
    rw [integral_sub hadd1 hadd2, integral_add h11 h22, integral_add h12 h21]
  rw [hsub, hI11, hI22, hI12, hI21] at hint_nonpos
  linarith

/-- **Lemma A.2 (``, `AntitoneOn` / `MonotoneOn` on `s`)**: symmetric
opposite-monotonicity Chebyshev covariance inequality for integrable functions. -/
theorem integral_mul_le_integral_mul_integral_of_antitoneOn_monotoneOn {Y : Ω → α}
    {s : Set α} (hYs : ∀ᵐ ω ∂μ, Y ω ∈ s) {g h : α → ℝ} (hg_anti : AntitoneOn g s)
    (hh_mono : MonotoneOn h s) (hg_int : Integrable (g ∘ Y) μ) (hh_int : Integrable (h ∘ Y) μ)
    (hgh_int : Integrable (fun ω ↦ g (Y ω) * h (Y ω)) μ) :
    ∫ ω, g (Y ω) * h (Y ω) ∂μ ≤ (∫ ω, g (Y ω) ∂μ) * (∫ ω, h (Y ω) ∂μ) := by
  have h := integral_mul_le_integral_mul_integral_of_monotoneOn_antitoneOn hYs hh_mono hg_anti
    hh_int hg_int (by simpa only [mul_comm] using hgh_int)
  simpa only [mul_comm] using h

/-- **Lemma A.2 (``, `MonotoneOn` / `MonotoneOn` on `s`)**: same-monotonicity
Chebyshev covariance inequality for integrable nondecreasing functions. -/
theorem integral_mul_ge_integral_mul_integral_of_monotoneOn {Y : Ω → α}
    {s : Set α} (hYs : ∀ᵐ ω ∂μ, Y ω ∈ s) {g h : α → ℝ} (hg_mono : MonotoneOn g s)
    (hh_mono : MonotoneOn h s) (hg_int : Integrable (g ∘ Y) μ) (hh_int : Integrable (h ∘ Y) μ)
    (hgh_int : Integrable (fun ω ↦ g (Y ω) * h (Y ω)) μ) :
    (∫ ω, g (Y ω) ∂μ) * (∫ ω, h (Y ω) ∂μ) ≤ ∫ ω, g (Y ω) * h (Y ω) ∂μ := by
  have hle := integral_mul_le_integral_mul_integral_of_monotoneOn_antitoneOn hYs hg_mono
    hh_mono.neg hg_int hh_int.neg (by simpa [mul_neg] using hgh_int.neg)
  simp only [mul_neg, integral_neg] at hle; linarith

/-- **Lemma A.2 (``, `AntitoneOn` / `AntitoneOn` on `s`)**: same-monotonicity
Chebyshev covariance inequality for integrable nonincreasing functions. -/
theorem integral_mul_ge_integral_mul_integral_of_antitoneOn {Y : Ω → α}
    {s : Set α} (hYs : ∀ᵐ ω ∂μ, Y ω ∈ s) {g h : α → ℝ} (hg_anti : AntitoneOn g s)
    (hh_anti : AntitoneOn h s) (hg_int : Integrable (g ∘ Y) μ) (hh_int : Integrable (h ∘ Y) μ)
    (hgh_int : Integrable (fun ω ↦ g (Y ω) * h (Y ω)) μ) :
    (∫ ω, g (Y ω) ∂μ) * (∫ ω, h (Y ω) ∂μ) ≤ ∫ ω, g (Y ω) * h (Y ω) ∂μ := by
  have hle := integral_mul_le_integral_mul_integral_of_monotoneOn_antitoneOn hYs hg_anti.neg
    hh_anti hg_int.neg hh_int (by simpa [neg_mul] using hgh_int.neg)
  simp only [neg_mul, integral_neg] at hle; linarith

/-- **Lemma A.2 (``, part (a), global `Monotone` / `Antitone`)**. -/
theorem integral_mul_le_integral_mul_integral_of_monotone_antitone {Y : Ω → α} {g h : α → ℝ}
    (hg_mono : Monotone g) (hh_anti : Antitone h) (hg_int : Integrable (g ∘ Y) μ)
    (hh_int : Integrable (h ∘ Y) μ) (hgh_int : Integrable (fun ω ↦ g (Y ω) * h (Y ω)) μ) :
    ∫ ω, g (Y ω) * h (Y ω) ∂μ ≤ (∫ ω, g (Y ω) ∂μ) * (∫ ω, h (Y ω) ∂μ) :=
  integral_mul_le_integral_mul_integral_of_monotoneOn_antitoneOn (ae_of_all _ fun _ ↦ mem_univ _)
    (hg_mono.monotoneOn _) (hh_anti.antitoneOn _) hg_int hh_int hgh_int

/-- **Lemma A.2 (``, part (a), global `Antitone` / `Monotone`)**. -/
theorem integral_mul_le_integral_mul_integral_of_antitone_monotone {Y : Ω → α} {g h : α → ℝ}
    (hg_anti : Antitone g) (hh_mono : Monotone h) (hg_int : Integrable (g ∘ Y) μ)
    (hh_int : Integrable (h ∘ Y) μ) (hgh_int : Integrable (fun ω ↦ g (Y ω) * h (Y ω)) μ) :
    ∫ ω, g (Y ω) * h (Y ω) ∂μ ≤ (∫ ω, g (Y ω) ∂μ) * (∫ ω, h (Y ω) ∂μ) :=
  integral_mul_le_integral_mul_integral_of_antitoneOn_monotoneOn (ae_of_all _ fun _ ↦ mem_univ _)
    (hg_anti.antitoneOn _) (hh_mono.monotoneOn _) hg_int hh_int hgh_int

/-- **Lemma A.2 (``, part (b), global `Monotone`)**. -/
theorem integral_mul_ge_integral_mul_integral_of_monotone {Y : Ω → α} {g h : α → ℝ}
    (hg_mono : Monotone g) (hh_mono : Monotone h) (hg_int : Integrable (g ∘ Y) μ)
    (hh_int : Integrable (h ∘ Y) μ) (hgh_int : Integrable (fun ω ↦ g (Y ω) * h (Y ω)) μ) :
    (∫ ω, g (Y ω) ∂μ) * (∫ ω, h (Y ω) ∂μ) ≤ ∫ ω, g (Y ω) * h (Y ω) ∂μ :=
  integral_mul_ge_integral_mul_integral_of_monotoneOn (ae_of_all _ fun _ ↦ mem_univ _)
    (hg_mono.monotoneOn _) (hh_mono.monotoneOn _) hg_int hh_int hgh_int

/-- **Lemma A.2 (``, part (b), global `Antitone`)**. -/
theorem integral_mul_ge_integral_mul_integral_of_antitone {Y : Ω → α} {g h : α → ℝ}
    (hg_anti : Antitone g) (hh_anti : Antitone h) (hg_int : Integrable (g ∘ Y) μ)
    (hh_int : Integrable (h ∘ Y) μ) (hgh_int : Integrable (fun ω ↦ g (Y ω) * h (Y ω)) μ) :
    (∫ ω, g (Y ω) ∂μ) * (∫ ω, h (Y ω) ∂μ) ≤ ∫ ω, g (Y ω) * h (Y ω) ∂μ :=
  integral_mul_ge_integral_mul_integral_of_antitoneOn (ae_of_all _ fun _ ↦ mem_univ _)
    (hg_anti.antitoneOn _) (hh_anti.antitoneOn _) hg_int hh_int hgh_int

end ChebyshevCovariance

end Papers.arxiv_2102_13083
