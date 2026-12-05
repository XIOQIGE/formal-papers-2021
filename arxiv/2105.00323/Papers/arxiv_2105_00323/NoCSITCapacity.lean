module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, Shih-Chun Lin, I-Hsiang
   Wang, Yi-Chun Lai, "Content Delivery over Broadcast Erasure Channels with Distributed Random
   Cache", arXiv:2105.00323 (v1), https://arxiv.org/abs/2105.00323, DOI:
   https://doi.org/10.1109/JSAIT.2021.3126622. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00323.NoCSITProtocols

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No-CSIT Operational Achievability and Inner-Bound Capacity Theorems

Operational no-CSIT achievability and inner-bound theorems of Alireza Vahid, Shih-Chun Lin,
I-Hsiang Wang, and Yi-Chun Lai, *"Content Delivery over Broadcast Erasure Channels with Distributed
Random Cache"* (`arXiv:2105.00323v1`), proved under standard Lean axioms:
`mem_operationalCapacityNoCSITBlind_of_linear_bounds`,
`noSideInfoNNRegion_subset_operationalCapacityNoCSITBlind`,
`nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITSemiBlindRx2`,
`nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITSemiBlindRx1`,
`nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITNonBlind`,
`nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITBlind_of_eps2_zero_or_one`,
`nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITBlind_symmetric`, and
`blindNNInnerRegion_subset_operationalCapacityNoCSITBlind`.

## Source correspondence

`main.tex`: `\label{THM:Capacity_Out_BIC_No}`, `\label{Section:Achievability_NonBlind}` (lines
640–752);
`\label{THM:Blind}`, `\label{Section:Achievability_Blind}` (lines 899–916);
`\label{THM:Blind-Ach}`, `\label{Section:Achievability_BlindInner}` (lines 917–972).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal

/-! ### 1. Reusable Chebyshev tail bounds and asymptotic code-selection wrappers -/

section TailAndSelectionHelpers

private lemma floor_mul_le_self {r : ℝ} (hr : r ≤ 1) (n : ℕ) : Nat.floor (r * (n : ℝ)) ≤ n :=
  Nat.floor_le_of_le (by have := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n); linarith)

private lemma one_le_mul_of_ceil_lt {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : Nat.ceil (1 / γ) + 1 ≤ n) :
    1 ≤ γ * (n : ℝ) := by
  have := (div_le_iff₀ hγ).mp ((Nat.le_ceil (1 / γ)).trans (Nat.cast_le.mpr (Nat.le_of_succ_le hn)))
  linarith

private lemma sum_ite_not_and_le {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (P₁ P₂ : Ω → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑ ω : Ω, (if P₁ ω ∧ P₂ ω then 0 else w ω) ≤
      (∑ ω : Ω, if P₁ ω then 0 else w ω) + (∑ ω : Ω, if P₂ ω then 0 else w ω) := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h1 : P₁ ω <;> by_cases h2 : P₂ ω <;> simp [h1, h2, hw ω]

private lemma sum_ite_not_and4_le {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (P₁ P₂ P₃ P₄ : Ω → Prop) [DecidablePred P₁] [DecidablePred P₂]
    [DecidablePred P₃] [DecidablePred P₄] {B₁ B₂ B₃ B₄ : ℝ}
    (h1 : ∑ ω, (if P₁ ω then 0 else w ω) ≤ B₁) (h2 : ∑ ω, (if P₂ ω then 0 else w ω) ≤ B₂)
    (h3 : ∑ ω, (if P₃ ω then 0 else w ω) ≤ B₃) (h4 : ∑ ω, (if P₄ ω then 0 else w ω) ≤ B₄) :
    ∑ ω : Ω, (if (P₁ ω ∧ P₂ ω) ∧ (P₃ ω ∧ P₄ ω) then 0 else w ω) ≤ B₁ + B₂ + B₃ + B₄ := by
  linarith [sum_ite_not_and_le w hw (fun ω ↦ P₁ ω ∧ P₂ ω) (fun ω ↦ P₃ ω ∧ P₄ ω),
    sum_ite_not_and_le w hw P₁ P₂, sum_ite_not_and_le w hw P₃ P₄]

private lemma sum_ite_not_and6_le {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (P₁ P₂ P₃ P₄ P₅ P₆ : Ω → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    [DecidablePred P₄] [DecidablePred P₅] [DecidablePred P₆] {B : ℝ}
    (h1 : ∑ ω, (if P₁ ω then 0 else w ω) ≤ B) (h2 : ∑ ω, (if P₂ ω then 0 else w ω) ≤ B)
    (h3 : ∑ ω, (if P₃ ω then 0 else w ω) ≤ B) (h4 : ∑ ω, (if P₄ ω then 0 else w ω) ≤ B)
    (h5 : ∑ ω, (if P₅ ω then 0 else w ω) ≤ B) (h6 : ∑ ω, (if P₆ ω then 0 else w ω) ≤ B) :
    ∑ ω : Ω, (if ((P₁ ω ∧ P₂ ω) ∧ P₃ ω) ∧ ((P₄ ω ∧ P₅ ω) ∧ P₆ ω) then 0 else w ω) ≤ 6 * B := by
  linarith [sum_ite_not_and_le w hw (fun ω ↦ (P₁ ω ∧ P₂ ω) ∧ P₃ ω) (fun ω ↦ (P₄ ω ∧ P₅ ω) ∧ P₆ ω),
    sum_ite_not_and_le w hw (fun ω ↦ P₁ ω ∧ P₂ ω) P₃, sum_ite_not_and_le w hw P₁ P₂,
    sum_ite_not_and_le w hw (fun ω ↦ P₄ ω ∧ P₅ ω) P₆, sum_ite_not_and_le w hw P₄ P₅]

private lemma sum_bad_le_of_abs_dev {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (good : Ω → Prop) [DecidablePred good] (X μ : Ω → ℝ) {Δ B : ℝ}
    (himp : ∀ ω, ¬good ω → Δ ≤ |X ω - μ ω|)
    (hcheb : ∑ ω : Ω, (if Δ ≤ |X ω - μ ω| then w ω else 0) ≤ B) :
    ∑ ω : Ω, (if good ω then 0 else w ω) ≤ B := by
  refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans hcheb
  by_cases hg : good ω
  · simp only [hg, ↓reduceIte]; split_ifs <;> [exact hw ω; exact le_rfl]
  · simp only [hg, ↓reduceIte, himp ω hg]; exact le_rfl

private lemma card_div_four_mul_sq_le {K n : ℕ} {γ : ℝ} (hK : K ≤ n) (hn : 1 ≤ n) (hγ : 0 < γ) :
    (K : ℝ) / (4 * (γ * (n : ℝ)) ^ 2) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) (by positivity)).trans_eq ?_
  field_simp [hn_pos.ne', hγ.ne']

private lemma tail_s_subset_lower {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₁ ε₂ γ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hn : 1 ≤ n) (hγ : 0 < γ) (I : Finset (Fin n)) (sel₁ : Bool) :
    let P := globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
    let q := if sel₁ then 1 - δ₁ else 1 - δ₂
    ∑ g : GlobalStateCache n m₁ m₂,
      (if (I.card : ℝ) * q - γ * (n : ℝ) ≤
          ((I.filter fun t ↦ (if sel₁ then g.s₁ t else g.s₂ t) = true).card : ℝ) then 0
        else (P g).toReal) ≤ (1 / (4 * γ ^ 2)) / (n : ℝ) := by
  classical
  intro P q
  have hcheb := globalStateCachePMF_s1_s2_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 I (fun b₁ b₂ ↦ if sel₁ then b₁ else b₂)
    (mul_pos hγ (Nat.cast_pos.mpr hn))
  have hq : (∑ b₁ : Bool, ∑ b₂ : Bool,
      (if b₁ then 1 - δ₁ else δ₁) * (if b₂ then 1 - δ₂ else δ₂) *
        (if (if sel₁ then b₁ else b₂) then (1 : ℝ) else 0)) = q := by
    cases sel₁ <;> simp [q] <;> ring
  rw [hq] at hcheb
  refine sum_bad_le_of_abs_dev (fun g ↦ (P g).toReal) (fun _ ↦ ENNReal.toReal_nonneg) _ _ _
    (fun _ _ ↦ ?_) (hcheb.trans (card_div_four_mul_sq_le (I.card_le_univ.trans (by simp)) hn hγ))
  rw [abs_sub_comm]; exact (by linarith : γ * (n : ℝ) ≤ (I.card : ℝ) * q - _).trans (le_abs_self _)

private lemma tail_e1_uncached_upper {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₁ ε₂ γ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hm₂ : m₂ ≤ n) (hn : 1 ≤ n) (hγ : 0 < γ) :
    let P := globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
    ∑ g : GlobalStateCache n m₁ m₂,
      (if (uncachedBitCount g.e₁ : ℝ) ≤ (m₂ : ℝ) * ε₁ + γ * (n : ℝ) then 0 else (P g).toReal) ≤
      (1 / (4 * γ ^ 2)) / (n : ℝ) := by
  classical
  intro P
  have hcheb := globalStateCachePMF_e1_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 false (mul_pos hγ (Nat.cast_pos.mpr hn))
  dsimp only [Bool.false_eq_true, ↓reduceIte] at hcheb; simp_rw [← uncachedBitCount_def] at hcheb
  exact sum_bad_le_of_abs_dev (fun g ↦ (P g).toReal) (fun _ ↦ ENNReal.toReal_nonneg) _ _ _
    (fun _ _ ↦ (by linarith : γ * (n : ℝ) ≤ _ - (m₂ : ℝ) * ε₁).trans (le_abs_self _))
    (hcheb.trans (card_div_four_mul_sq_le hm₂ hn hγ))

private lemma tail_e2_bool_upper {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₁ ε₂ γ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hm₁ : m₁ ≤ n) (hn : 1 ≤ n) (hγ : 0 < γ) (b₀ : Bool) :
    let P := globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
    let q := if b₀ then 1 - ε₂ else ε₂
    ∑ g : GlobalStateCache n m₁ m₂,
      (if ((Finset.univ.filter fun ℓ : Fin m₁ ↦ g.e₂ ℓ = b₀).card : ℝ) ≤
          (m₁ : ℝ) * q + γ * (n : ℝ) then 0 else (P g).toReal) ≤
      (1 / (4 * γ ^ 2)) / (n : ℝ) := by
  classical
  intro P q
  have hcheb := globalStateCachePMF_e2_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 b₀ (mul_pos hγ (Nat.cast_pos.mpr hn))
  exact sum_bad_le_of_abs_dev (fun g ↦ (P g).toReal) (fun _ ↦ ENNReal.toReal_nonneg) _ _ _
    (fun _ _ ↦ (by linarith : γ * (n : ℝ) ≤ _ - (m₁ : ℝ) * q).trans (le_abs_self _))
    (hcheb.trans (card_div_four_mul_sq_le hm₁ hn hγ))

private noncomputable def errBound (γ C₁ C₂ : ℝ) (n : ℕ) : ℝ :=
  C₁ * (1 / 2 : ℝ) ^ Nat.floor (γ * (n : ℝ)) + C₂ * ((1 / (4 * γ ^ 2)) / (n : ℝ))

private lemma tendsto_zero_of_eventually_le_err {f : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ) (C₁ C₂ : ℝ)
    (N₀ : ℕ) (hf0 : ∀ n, 0 ≤ f n) (hle : ∀ n, N₀ ≤ n → f n ≤ errBound γ C₁ C₂ n) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have h0 := ((tendsto_const_nhds (x := C₁)).mul (tendsto_pow_half_floor_atTop hγ)).add
    ((tendsto_const_nhds (x := C₂)).mul (tendsto_const_div_nat_atTop (1 / (4 * γ ^ 2))))
  rw [mul_zero, mul_zero, add_zero] at h0
  exact squeeze_zero' (Filter.Eventually.of_forall hf0) (Filter.eventually_atTop.mpr ⟨N₀, hle⟩) h0

private lemma isAchievableNoCSITBlind_of_eventually_bound {δ₁ δ₂ ε₁ ε₂ r₁ r₂ γ C₁ C₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hr₁0 : 0 ≤ r₁) (hr₂0 : 0 ≤ r₂) (hγ : 0 < γ) {N₀ : ℕ}
    (hex : ∀ n : ℕ, N₀ ≤ n →
      ∃ (enc : NoCSITBlindEncoder n (Nat.floor (r₁ * (n : ℝ))) (Nat.floor (r₂ * (n : ℝ))))
        (dec : NoCSITBlockDecoder n (Nat.floor (r₁ * (n : ℝ))) (Nat.floor (r₂ * (n : ℝ)))),
        rx1AvgErrorProb enc.toDelayedCSITNonBlindEncoder dec.toDelayedCSITBlockDecoder
          δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ≤ errBound γ C₁ C₂ n ∧
        rx2AvgErrorProb enc.toDelayedCSITNonBlindEncoder dec.toDelayedCSITBlockDecoder
          δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ≤ errBound γ C₁ C₂ n) :
    IsAchievableNoCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 (r₁, r₂) := by
  classical
  let encSel (n : ℕ) := if hn : N₀ ≤ n then Classical.choose (hex n hn) else default
  let decSel (n : ℕ) :=
    if hn : N₀ ≤ n then Classical.choose (Classical.choose_spec (hex n hn)) else default
  refine ⟨_, _, encSel, decSel, tendsto_floor_mul_div_atTop hr₁0, tendsto_floor_mul_div_atTop hr₂0,
    tendsto_zero_of_eventually_le_err hγ C₁ C₂ N₀
      (fun _ ↦ rx1AvgErrorProb_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun n hn ↦ by
        simp only [encSel, decSel, hn, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec (hex n hn))).1),
    tendsto_zero_of_eventually_le_err hγ C₁ C₂ N₀
      (fun _ ↦ rx2AvgErrorProb_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun n hn ↦ by
        simp only [encSel, decSel, hn, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec (hex n hn))).2)⟩

private lemma isAchievableNoCSITSemiBlindRx2_of_eventually_bound {δ₁ δ₂ ε₁ ε₂ r₁ r₂ γ C₁ C₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hr₁0 : 0 ≤ r₁) (hr₂0 : 0 ≤ r₂) (hγ : 0 < γ) {N₀ : ℕ}
    (hex : ∀ n : ℕ, N₀ ≤ n →
      ∃ (enc : NoCSITSemiBlindRx2Encoder n (Nat.floor (r₁ * (n : ℝ))) (Nat.floor (r₂ * (n : ℝ))))
        (dec : NoCSITBlockDecoder n (Nat.floor (r₁ * (n : ℝ))) (Nat.floor (r₂ * (n : ℝ)))),
        rx1AvgErrorProb enc.toNoCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder
          dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ≤
          errBound γ C₁ C₂ n ∧
        rx2AvgErrorProb enc.toNoCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder
          dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ≤
          errBound γ C₁ C₂ n) :
    IsAchievableNoCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 (r₁, r₂) := by
  classical
  let encSel (n : ℕ) := if hn : N₀ ≤ n then Classical.choose (hex n hn) else default
  let decSel (n : ℕ) :=
    if hn : N₀ ≤ n then Classical.choose (Classical.choose_spec (hex n hn)) else default
  refine ⟨_, _, encSel, decSel, tendsto_floor_mul_div_atTop hr₁0, tendsto_floor_mul_div_atTop hr₂0,
    tendsto_zero_of_eventually_le_err hγ C₁ C₂ N₀
      (fun _ ↦ rx1AvgErrorProb_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun n hn ↦ by
        simp only [encSel, decSel, hn, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec (hex n hn))).1),
    tendsto_zero_of_eventually_le_err hγ C₁ C₂ N₀
      (fun _ ↦ rx2AvgErrorProb_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun n hn ↦ by
        simp only [encSel, decSel, hn, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec (hex n hn))).2)⟩

end TailAndSelectionHelpers

/-! ### 2. Single-phase blind achievability and no-side-information region (Appendix B) -/

section SinglePhaseBlindAchievability

/-- **Single-phase blind random $\mathbb{F}_2$ linear achievability** (Appendix B): whenever
$R_1, R_2 \ge 0$ satisfy
$R_1 + \epsilon_1 R_2 \le 1 - \delta_1$ and $\epsilon_2 R_1 + R_2 \le 1 - \delta_2$ (with
$\delta_1, \delta_2 < 1$), $(R_1, R_2) \in \mathcal{C}_{\mathrm{NN}}^{\mathrm{blind}}$. -/
theorem mem_operationalCapacityNoCSITBlind_of_linear_bounds
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    {R : ℝ × ℝ} (hR₁0 : 0 ≤ R.1) (hR₂0 : 0 ≤ R.2)
    (hB1 : R.1 + ε₁ * R.2 ≤ 1 - δ₁) (hB2 : ε₂ * R.1 + R.2 ≤ 1 - δ₂) :
    R ∈ operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 := by
  classical
  rw [operationalCapacityNoCSITBlind_def]
  refine mem_closure_of_scale_one_sub_mem fun τ hτ0 hτ1 ↦ ?_
  let r₁ := (1 - τ) * R.1; let r₂ := (1 - τ) * R.2
  have hr₁0 : 0 ≤ r₁ := mul_nonneg (by linarith) hR₁0
  have hr₂0 : 0 ≤ r₂ := mul_nonneg (by linarith) hR₂0
  have hr₁1 : r₁ ≤ 1 := by dsimp [r₁]; nlinarith [mul_nonneg hε₁0 hR₂0]
  have hr₂1 : r₂ ≤ 1 := by dsimp [r₂]; nlinarith [mul_nonneg hε₂0 hR₁0]
  let γ := τ * min (1 - δ₁) (1 - δ₂) / 4
  have hγ : 0 < γ :=
    div_pos (mul_pos hτ0 (lt_min (sub_pos.mpr hδ₁1) (sub_pos.mpr hδ₂1))) (by norm_num)
  have hslack1 : r₁ + ε₁ * r₂ + 4 * γ ≤ 1 - δ₁ := by
    have := min_le_left (1 - δ₁) (1 - δ₂); dsimp [r₁, r₂, γ]; nlinarith
  have hslack2 : ε₂ * r₁ + r₂ + 4 * γ ≤ 1 - δ₂ := by
    have := min_le_right (1 - δ₁) (1 - δ₂); dsimp [r₁, r₂, γ]; nlinarith
  refine isAchievableNoCSITBlind_of_eventually_bound hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le
    hε₁0 hε₁1 hε₂0 hε₂1 hr₁0 hr₂0 hγ (N₀ := 1) (C₁ := 2) (C₂ := 8) fun n hn ↦ ?_
  let m₁ := Nat.floor (r₁ * (n : ℝ)); let m₂ := Nat.floor (r₂ * (n : ℝ))
  let d := Nat.floor (γ * (n : ℝ)); have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm₁_le : (m₁ : ℝ) ≤ r₁ * (n : ℝ) := Nat.floor_le (mul_nonneg hr₁0 hn_nn)
  have hm₂_le : (m₂ : ℝ) ≤ r₂ * (n : ℝ) := Nat.floor_le (mul_nonneg hr₂0 hn_nn)
  have hd_le : (d : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (mul_nonneg hγ.le hn_nn)
  obtain ⟨B, hB⟩ := exists_code_of_typical_ensemble_bound
    (fun B ↦ (blindSinglePhaseEnc n m₁ m₂ B).toDelayedCSITNonBlindEncoder)
    (fun B ↦ (blindSinglePhaseDec n m₁ m₂ B).toDelayedCSITBlockDecoder)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
    (fun g ↦
      ((n : ℝ) * (1 - δ₁) - γ * (n : ℝ) ≤ (cachedBitCount g.s₁ : ℝ) ∧
        (n : ℝ) * (1 - δ₂) - γ * (n : ℝ) ≤ (cachedBitCount g.s₂ : ℝ)) ∧
      ((uncachedBitCount g.e₁ : ℝ) ≤ (m₂ : ℝ) * ε₁ + γ * (n : ℝ) ∧
        (uncachedBitCount g.e₂ : ℝ) ≤ (m₁ : ℝ) * ε₂ + γ * (n : ℝ)))
    (ε_code := 2 * (1 / 2 : ℝ) ^ d) (ε_bad := 4 * ((1 / (4 * γ ^ 2)) / (n : ℝ))) (by positivity)
    (fun w₁ w₂ g ⟨⟨hg1, hg2⟩, ⟨hg3, hg4⟩⟩ ↦ blindSinglePhase_ensemble_error_le w₁ w₂ g
      (by exact_mod_cast (by nlinarith :
        (m₁ : ℝ) + (uncachedBitCount g.e₁ : ℝ) + (d : ℝ) ≤ (cachedBitCount g.s₁ : ℝ)))
      (by exact_mod_cast (by nlinarith :
        (uncachedBitCount g.e₂ : ℝ) + (m₂ : ℝ) + (d : ℝ) ≤ (cachedBitCount g.s₂ : ℝ))))
    (by
      have ht1 := tail_s_subset_lower (m₁ := m₁) (m₂ := m₂) hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le
        hε₁0 hε₁1 hε₂0 hε₂1 hn hγ Finset.univ true
      have ht2 := tail_s_subset_lower (m₁ := m₁) (m₂ := m₂) hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le
        hε₁0 hε₁1 hε₂0 hε₂1 hn hγ Finset.univ false
      simp only [↓reduceIte, Bool.false_eq_true, Finset.card_univ, Fintype.card_fin,
        ← cachedBitCount_def] at ht1 ht2
      have ht3 := tail_e1_uncached_upper (m₁ := m₁) hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le
        hε₁0 hε₁1 hε₂0 hε₂1 (floor_mul_le_self hr₂1 n) hn hγ
      have ht4 := tail_e2_bool_upper (m₂ := m₂) hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le
        hε₁0 hε₁1 hε₂0 hε₂1 (floor_mul_le_self hr₁1 n) hn hγ false
      simp only [Bool.false_eq_true, ↓reduceIte, ← uncachedBitCount_def] at ht4
      exact (sum_ite_not_and4_le _ (fun _ ↦ ENNReal.toReal_nonneg) _ _ _ _ ht1 ht2 ht3 ht4).trans
        (by linarith))
  exact ⟨blindSinglePhaseEnc n m₁ m₂ B, blindSinglePhaseDec n m₁ m₂ B,
    by dsimp [errBound]; linarith [hB.1], by dsimp [errBound]; linarith [hB.2]⟩

/-- Achievability of `noSideInfoNNRegion δ₁ δ₂` under `operationalCapacityNoCSITBlind` via
time-sharing between `(0, 0)`, `(1 - δ₁, 0)`, and `(0, 1 - δ₂)`. -/
theorem noSideInfoNNRegion_subset_operationalCapacityNoCSITBlind
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    noSideInfoNNRegion δ₁ δ₂ ⊆
      operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 := by
  have h1 : 0 < 1 - δ₁ := sub_pos.mpr (h12.trans_lt hδ₂1)
  have h2 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂1
  have hq : noSideInfoNNRegion δ₁ δ₂ = quadRegion (1 - δ₁) (1 - δ₂) ((1 - δ₂) / (1 - δ₁)) 0 := by
    ext ⟨R₁, R₂⟩; simp only [mem_noSideInfoNNRegion_iff, mem_quadRegion_iff, zero_mul, add_zero]
    refine ⟨fun ⟨hR₁, hR₂, hB⟩ ↦ ⟨hR₁, hR₂, hB, ?_⟩, fun ⟨hR₁, hR₂, hB, _⟩ ↦ ⟨hR₁, hR₂, hB⟩⟩
    exact le_of_mul_le_mul_left
      (by rw [div_mul_cancel₀ _ h1.ne']; linarith :
        ((1 - δ₂) / (1 - δ₁)) * R₁ ≤ ((1 - δ₂) / (1 - δ₁)) * (1 - δ₁)) (div_pos h2 h1)
  have hc1 := bec_rx1_corner_mem_operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂
    hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  rw [hq]
  refine quadRegion_subset_of_convex (convex_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _)
    h1.le h2.le (div_nonneg h2.le h1.le) le_rfl (by rw [div_mul_cancel₀ _ h1.ne']) (by linarith)
    (zero_mem_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _) hc1
    (bec_rx2_corner_mem_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _) fun _ ↦ ?_
  rwa [show quadCorner (1 - δ₁) (1 - δ₂) ((1 - δ₂) / (1 - δ₁)) 0 = (1 - δ₁, 0) by
    ext <;> simp [quadCorner_def, div_mul_cancel₀ _ h1.ne']]

end SinglePhaseBlindAchievability

/-! ### 3. Section V semi-blind and Theorem 1 non-blind achievability -/

section SemiBlindAndNonBlindAchievability

private lemma isAchievableNoCSITSemiBlindRx2_twoPhase_step
    {δ₁ δ₂ ε₁ ε₂ r₁ r₂ α : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hgap1A : r₁ * ε₂ < α * (1 - δ₁))
    (hgap1B : r₁ * (1 - ε₂) + r₂ * ε₁ < (1 - α) * (1 - δ₁))
    (hgap2B : r₂ < (1 - α) * (1 - δ₂)) :
    IsAchievableNoCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
      hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 (r₁, r₂) := by
  classical
  have hδ₁1 : δ₁ < 1 := h12.trans_lt hδ₂1
  have h1 : 0 < 1 - δ₁ := sub_pos.mpr hδ₁1; have h2 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂1
  set g1A := α * (1 - δ₁) - r₁ * ε₂
  set g1B := (1 - α) * (1 - δ₁) - (r₁ * (1 - ε₂) + r₂ * ε₁)
  set g2B := (1 - α) * (1 - δ₂) - r₂
  let γ := min g1A (min g1B g2B) / 5
  have hγ : 0 < γ := div_pos
    (lt_min (sub_pos.mpr hgap1A) (lt_min (sub_pos.mpr hgap1B) (sub_pos.mpr hgap2B))) (by norm_num)
  have hc1A : 5 * γ ≤ g1A := by have := min_le_left g1A (min g1B g2B); dsimp [γ]; linarith
  have hc1B : 5 * γ ≤ g1B := by
    have := (min_le_right g1A (min g1B g2B)).trans (min_le_left g1B g2B); dsimp [γ]; linarith
  have hc2B : 5 * γ ≤ g2B := by
    have := (min_le_right g1A (min g1B g2B)).trans (min_le_right g1B g2B); dsimp [γ]; linarith
  refine isAchievableNoCSITSemiBlindRx2_of_eventually_bound
    hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 hr₁0 hr₂0 hγ
    (N₀ := Nat.ceil (1 / γ) + 1) (C₁ := 3) (C₂ := 12) fun n hn ↦ ?_
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hγn : 1 ≤ γ * (n : ℝ) := one_le_mul_of_ceil_lt hγ hn
  let m₁ := Nat.floor (r₁ * (n : ℝ)); let m₂ := Nat.floor (r₂ * (n : ℝ))
  let n₁ := Nat.floor (α * (n : ℝ)); let d := Nat.floor (γ * (n : ℝ))
  have hm₁_le : (m₁ : ℝ) ≤ r₁ * (n : ℝ) := Nat.floor_le (mul_nonneg hr₁0 hn_pos.le)
  have hm₂_le : (m₂ : ℝ) ≤ r₂ * (n : ℝ) := Nat.floor_le (mul_nonneg hr₂0 hn_pos.le)
  have hn₁_le : (n₁ : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (mul_nonneg hα0 hn_pos.le)
  have hn₁_ge : α * (n : ℝ) - 1 ≤ (n₁ : ℝ) := (Nat.sub_one_lt_floor (α * (n : ℝ))).le
  have hd_le : (d : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (mul_nonneg hγ.le hn_pos.le)
  have hn₁_n : n₁ ≤ n := floor_mul_le_self hα1 n
  have hsub_ge : (1 - α) * (n : ℝ) ≤ ((n - n₁ : ℕ) : ℝ) := by
    linarith [Nat.cast_sub (R := ℝ) hn₁_n, hn₁_le]
  obtain ⟨p, hp⟩ := exists_code_of_typical_ensemble_bound
    (fun p : (Fin n → Fin m₁ → ZMod 2) × (Fin n → Fin (m₁ + m₂) → ZMod 2) ↦
      (semiBlindTwoPhaseEnc n m₁ m₂ n₁ p.1 p.2).toNoCSITNonBlindEncoder
        |>.toDelayedCSITNonBlindEncoder)
    (fun p ↦ (semiBlindTwoPhaseDec n m₁ m₂ n₁ p.1 p.2).toDelayedCSITBlockDecoder)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
    (fun g ↦
      (((n₁ : ℝ) * (1 - δ₁) - γ * (n : ℝ) ≤ (cachedBitCount (semiBlindActiveA n n₁ g.s₁) : ℝ) ∧
        ((n - n₁ : ℕ) : ℝ) * (1 - δ₁) - γ * (n : ℝ) ≤
          (cachedBitCount (semiBlindActiveB n n₁ g.s₁) : ℝ)) ∧
        ((n - n₁ : ℕ) : ℝ) * (1 - δ₂) - γ * (n : ℝ) ≤
          (cachedBitCount (semiBlindActiveB n n₁ g.s₂) : ℝ)) ∧
      (((uncachedBitCount g.e₂ : ℝ) ≤ (m₁ : ℝ) * ε₂ + γ * (n : ℝ) ∧
        (cachedBitCount g.e₂ : ℝ) ≤ (m₁ : ℝ) * (1 - ε₂) + γ * (n : ℝ)) ∧
        (uncachedBitCount g.e₁ : ℝ) ≤ (m₂ : ℝ) * ε₁ + γ * (n : ℝ)))
    (ε_code := 3 * (1 / 2 : ℝ) ^ d) (ε_bad := 6 * ((1 / (4 * γ ^ 2)) / (n : ℝ))) (by positivity)
    (fun w₁ w₂ g ⟨⟨⟨h1A, h1B⟩, h2B⟩, ⟨⟨he2u, he2c⟩, he1u⟩⟩ ↦ by
      refine semiBlindTwoPhase_ensemble_error_le w₁ w₂ g ?_ ?_ ?_
      · have hs := mul_le_mul_of_nonneg_right hn₁_ge h1.le
        have hd1 := mul_le_mul_of_nonneg_right hm₁_le hε₂0
        have hg := mul_le_mul_of_nonneg_right hc1A hn_pos.le
        exact_mod_cast (by
          have : (α * (n : ℝ) - 1) * (1 - δ₁) - r₁ * (n : ℝ) * ε₂ =
              g1A * (n : ℝ) - (1 - δ₁) := by dsimp [g1A]; ring
          linarith : (uncachedBitCount g.e₂ : ℝ) + (d : ℝ) ≤
            (cachedBitCount (semiBlindActiveA n n₁ g.s₁) : ℝ))
      · have hs := mul_le_mul_of_nonneg_right hsub_ge h1.le
        have hm₁_c := mul_le_mul_of_nonneg_right hm₁_le (sub_nonneg.mpr hε₂1)
        have hm₂_u := mul_le_mul_of_nonneg_right hm₂_le hε₁0
        have hg := mul_le_mul_of_nonneg_right hc1B hn_pos.le
        exact_mod_cast (by
          have : (1 - α) * (n : ℝ) * (1 - δ₁) -
              (r₁ * (n : ℝ) * (1 - ε₂) + r₂ * (n : ℝ) * ε₁) = g1B * (n : ℝ) := by dsimp [g1B]; ring
          linarith : (cachedBitCount g.e₂ : ℝ) + (uncachedBitCount g.e₁ : ℝ) + (d : ℝ) ≤
            (cachedBitCount (semiBlindActiveB n n₁ g.s₁) : ℝ))
      · have hs := mul_le_mul_of_nonneg_right hsub_ge h2.le
        have hg := mul_le_mul_of_nonneg_right hc2B hn_pos.le
        exact_mod_cast (by
          have : (1 - α) * (n : ℝ) * (1 - δ₂) - r₂ * (n : ℝ) = g2B * (n : ℝ) := by dsimp [g2B]; ring
          linarith : (m₂ : ℝ) + (d : ℝ) ≤ (cachedBitCount (semiBlindActiveB n n₁ g.s₂) : ℝ)))
    (by
      let IA : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ t.1 < n₁
      let IB : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ ¬(t.1 < n₁)
      have ht1A := tail_s_subset_lower (m₁ := m₁) (m₂ := m₂)
        hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 hn1 hγ IA true
      have ht1B := tail_s_subset_lower (m₁ := m₁) (m₂ := m₂)
        hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 hn1 hγ IB true
      have ht2B := tail_s_subset_lower (m₁ := m₁) (m₂ := m₂)
        hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 hn1 hγ IB false
      simp only [↓reduceIte, Bool.false_eq_true, IA, IB, card_filter_val_lt hn₁_n,
        card_filter_not_val_lt hn₁_n, ← cachedBitCount_semiBlindActiveA,
        ← cachedBitCount_semiBlindActiveB] at ht1A ht1B ht2B
      have hte2u := tail_e2_bool_upper (m₂ := m₂) hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le
        hε₁0 hε₁1 hε₂0 hε₂1 (floor_mul_le_self hr₁1 n) hn1 hγ false
      have hte2c := tail_e2_bool_upper (m₂ := m₂) hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le
        hε₁0 hε₁1 hε₂0 hε₂1 (floor_mul_le_self hr₁1 n) hn1 hγ true
      simp only [Bool.false_eq_true, ↓reduceIte, ← uncachedBitCount_def] at hte2u
      simp only [↓reduceIte, ← cachedBitCount_def] at hte2c
      have hte1u := tail_e1_uncached_upper (m₁ := m₁) hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le
        hε₁0 hε₁1 hε₂0 hε₂1 (floor_mul_le_self hr₂1 n) hn1 hγ
      exact sum_ite_not_and6_le _ (fun _ ↦ ENNReal.toReal_nonneg) _ _ _ _ _ _
        ht1A ht1B ht2B hte2u hte2c hte1u)
  exact ⟨semiBlindTwoPhaseEnc n m₁ m₂ n₁ p.1 p.2, semiBlindTwoPhaseDec n m₁ m₂ n₁ p.1 p.2,
    by dsimp [errBound]; linarith [hp.1], by dsimp [errBound]; linarith [hp.2]⟩

private lemma nonBlindNNCorner_mem_operationalCapacityNoCSITSemiBlindRx2
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hab : (ε₂ * ((1 - δ₂) / (1 - δ₁))) * ε₁ < 1) :
    nonBlindNNCorner δ₁ δ₂ ε₁ ε₂ ∈
      operationalCapacityNoCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
        hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 := by
  have hδ₁1 : δ₁ < 1 := h12.trans_lt hδ₂1
  have h1 : 0 < 1 - δ₁ := sub_pos.mpr hδ₁1; have h2 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂1
  have haC₁ : (ε₂ * ((1 - δ₂) / (1 - δ₁))) * (1 - δ₁) ≤ 1 - δ₂ := by
    rw [mul_assoc, div_mul_cancel₀ _ h1.ne']; nlinarith
  obtain ⟨hqmem, hEq2, hEq1⟩ := quadCorner_mem_quadRegion haC₁ (by nlinarith) hab
  obtain ⟨hR₁0, hR₂0, _, _⟩ := mem_quadRegion_iff.mp hqmem
  rw [← nonBlindNNCorner_def] at hR₁0 hR₂0 hEq2 hEq1
  set R := nonBlindNNCorner δ₁ δ₂ ε₁ ε₂
  rcases eq_or_lt_of_le hε₂0 with rfl | hε₂_pos
  · exact operationalCapacityNoCSITBlind_subset_semiBlindRx2 _ _ _ _ _ _ _ _ _ _ _ _
      (mem_operationalCapacityNoCSITBlind_of_linear_bounds hδ₁0 hδ₁1 (hδ₁0.trans h12) hδ₂1
        hε₁0 hε₁1 le_rfl zero_le_one hR₁0 hR₂0 hEq1.le (by linarith))
  rcases eq_or_lt_of_le hR₁0 with hR₁z | hR₁_pos
  · exact operationalCapacityNoCSITBlind_subset_semiBlindRx2 _ _ _ _ _ _ _ _ _ _ _ _
      (mem_operationalCapacityNoCSITBlind_of_linear_bounds hδ₁0 hδ₁1 (hδ₁0.trans h12) hδ₂1
        hε₁0 hε₁1 hε₂0 hε₂1 hR₁0 hR₂0 hEq1.le (by rw [← hR₁z] at hEq2 ⊢; linarith))
  rcases eq_or_lt_of_le hR₂0 with hR₂z | hR₂_pos
  · rw [← hR₂z, mul_zero, add_zero] at hEq1
    rw [show R = (1 - δ₁, 0) from Prod.ext hEq1 hR₂z.symm]
    exact operationalCapacityNoCSITBlind_subset_semiBlindRx2 _ _ _ _ _ _ _ _ _ _ _ _
      (bec_rx1_corner_mem_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _)
  have hR₁_le : R.1 ≤ 1 - δ₁ := by linarith [mul_nonneg hε₁0 hR₂0]
  have hR₂_le : R.2 ≤ 1 - δ₂ := by
    linarith [mul_nonneg (mul_nonneg hε₂0 (div_nonneg h2.le h1.le)) hR₁0]
  rw [operationalCapacityNoCSITSemiBlindRx2_def]
  refine mem_closure_of_scale_one_sub_mem fun τ hτ0 hτ1 ↦ ?_
  have h1τ : 0 < 1 - τ / 2 := by linarith
  let α := (1 - τ / 2) * ε₂ * R.1 / (1 - δ₁)
  have hα_mul1 : α * (1 - δ₁) = (1 - τ / 2) * ε₂ * R.1 := div_mul_cancel₀ _ h1.ne'
  have hα_mul2 : α * (1 - δ₂) = (1 - τ / 2) * (ε₂ * ((1 - δ₂) / (1 - δ₁)) * R.1) := by
    dsimp [α]; field_simp [h1.ne']
  refine isAchievableNoCSITSemiBlindRx2_twoPhase_step (α := α) hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
    (mul_nonneg (by linarith) hR₁0) (by nlinarith) (mul_nonneg (by linarith) hR₂0) (by nlinarith)
    (div_nonneg (by positivity) h1.le)
    ((div_le_one h1).mpr (by nlinarith [mul_le_of_le_one_left hR₁0 hε₂1])) ?_ ?_ ?_
  · rw [hα_mul1]
    have : (1 - τ / 2) * ε₂ * R.1 - ((1 - τ) * R.1) * ε₂ = (τ / 2) * ε₂ * R.1 := by ring
    linarith [mul_pos (mul_pos (half_pos hτ0) hε₂_pos) hR₁_pos]
  · have : (1 - α) * (1 - δ₁) = (1 - ε₂) * R.1 + ε₁ * R.2 + (τ / 2) * ε₂ * R.1 := by
      linarith [hα_mul1, hEq1]
    have : (1 - τ) * R.1 * (1 - ε₂) + (1 - τ) * R.2 * ε₁ ≤ (1 - ε₂) * R.1 + ε₁ * R.2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hε₂1) hR₁0, mul_nonneg hε₁0 hR₂0]
    linarith [mul_pos (mul_pos (half_pos hτ0) hε₂_pos) hR₁_pos]
  · have : (1 - α) * (1 - δ₂) = R.2 + (τ / 2) * (ε₂ * ((1 - δ₂) / (1 - δ₁)) * R.1) := by
      linarith [hα_mul2, hEq2]
    have : 0 ≤ (τ / 2) * (ε₂ * ((1 - δ₂) / (1 - δ₁)) * R.1) :=
      mul_nonneg (half_pos hτ0).le (mul_nonneg (mul_nonneg hε₂0 (div_nonneg h2.le h1.le)) hR₁0)
    nlinarith

/-- **Section V & Remark `semiblind` achievability ($\delta_1 \le \delta_2 < 1$)**: when the
transmitter knows only the weaker receiver's cache realizations $E_2$, the entire Theorem 1 region
`nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂` is operationally achievable. -/
theorem nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITSemiBlindRx2
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ ⊆
      operationalCapacityNoCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
        hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 := by
  rw [nonBlindNNCapacityRegion_eq_simplified_of_le h12 hδ₂1]
  have hsub := operationalCapacityNoCSITBlind_subset_semiBlindRx2 δ₁ δ₂ ε₁ ε₂
    hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  exact nonBlindNNSimplifiedRegion_subset_of_convex
    (convex_operationalCapacityNoCSITSemiBlindRx2 _ _ _ _ _ _ _ _ _ _ _ _) h12 hδ₂1 hε₁0 hε₁1 hε₂0
    hε₂1 (hsub (zero_mem_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _))
    (hsub (bec_rx1_corner_mem_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _))
    (hsub (bec_rx2_corner_mem_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _))
    (nonBlindNNCorner_mem_operationalCapacityNoCSITSemiBlindRx2 hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)

/-- **Remark `semiblind` symmetric achievability ($\delta_2 \le \delta_1 < 1$)**: when
$\mathsf{Rx}_1$ is weaker and the transmitter knows $E_1$, `nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂`
is achievable under `operationalCapacityNoCSITSemiBlindRx1`. -/
theorem nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITSemiBlindRx1
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₂0 : 0 ≤ δ₂) (h21 : δ₂ ≤ δ₁) (hδ₁1 : δ₁ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ ⊆
      operationalCapacityNoCSITSemiBlindRx1 δ₁ δ₂ ε₁ ε₂
        (hδ₂0.trans h21) hδ₁1.le hδ₂0 (h21.trans hδ₁1.le) hε₁0 hε₁1 hε₂0 hε₂1 := by
  intro R hR
  simpa using swap_mem_operationalCapacityNoCSITSemiBlindRx1
    (nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITSemiBlindRx2
      hδ₂0 h21 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1 (swap_mem_nonBlindNNCapacityRegion hR))

/-- **Theorem 1 achievability**: for all
$\delta_1, \delta_2 \in [0, 1)$ and $\epsilon_1, \epsilon_2 \in [0, 1]$,
`nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂` is contained in `operationalCapacityNoCSITNonBlind`. -/
theorem nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITNonBlind
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ ⊆
      operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 := by
  rcases le_total δ₁ δ₂ with h12 | h21
  · exact (nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITSemiBlindRx2
      hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).trans
      (operationalCapacityNoCSITSemiBlindRx2_subset_nonBlind _ _ _ _ _ _ _ _ _ _ _ _)
  · exact (nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITSemiBlindRx1
      hδ₂0 h21 hδ₁1 hε₁0 hε₁1 hε₂0 hε₂1).trans
      (operationalCapacityNoCSITSemiBlindRx1_subset_nonBlind _ _ _ _ _ _ _ _ _ _ _ _)

end SemiBlindAndNonBlindAchievability

/-! ### 4. Theorem 3 blind capacity achievability cases -/

section Theorem3BlindAchievability

/-- **Theorem 3, Case 1**: when $0 \le \delta_1 \le \delta_2 < 1$ and
$\epsilon_2 \in \{0, 1\}$, `nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂` is achieved blindly. -/
theorem nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITBlind_of_eps2_zero_or_one
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hε₂ : ε₂ = 0 ∨ ε₂ = 1) :
    nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ ⊆
      operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 := by
  rcases hε₂ with rfl | rfl
  · rw [nonBlindNNCapacityRegion_eq_simplified_of_le h12 hδ₂1]; intro R hR
    obtain ⟨hR₁0, hR₂0, hB2, hB1⟩ := mem_nonBlindNNSimplifiedRegion_iff.mp hR
    exact mem_operationalCapacityNoCSITBlind_of_linear_bounds hδ₁0 (h12.trans_lt hδ₂1)
      (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 hR₁0 hR₂0 hB1 (by linarith)
  · rw [nonBlindNNCapacityRegion_eq_noSideInfoNNRegion_of_eps2_eq_one h12 hδ₂1 hε₁1]
    exact noSideInfoNNRegion_subset_operationalCapacityNoCSITBlind
      hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1

/-- **Theorem 3, Case 2**: in the symmetric setting
$\delta_1 = \delta_2 = \delta < 1$ and $\epsilon_1 = \epsilon_2 = \epsilon \in [0, 1]$,
`nonBlindNNCapacityRegion δ δ ε ε` is achieved blindly. -/
theorem nonBlindNNCapacityRegion_subset_operationalCapacityNoCSITBlind_symmetric
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    nonBlindNNCapacityRegion δ δ ε ε ⊆
      operationalCapacityNoCSITBlind δ δ ε ε hδ0 hδ1.le hδ0 hδ1.le hε0 hε1 hε0 hε1 := by
  rw [nonBlindNNCapacityRegion_eq_simplified_of_le le_rfl hδ1]; intro R hR
  obtain ⟨hR₁0, hR₂0, hB2, hB1⟩ := mem_nonBlindNNSimplifiedRegion_iff.mp hR
  rw [div_self (sub_pos.mpr hδ1).ne', mul_one] at hB2
  exact mem_operationalCapacityNoCSITBlind_of_linear_bounds
    hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1 hR₁0 hR₂0 hB1 hB2

end Theorem3BlindAchievability

/-! ### 5. Theorem 4 blind inner-bound achievability ($\epsilon_1 = 0$) -/

section Theorem4BlindInnerBound

private lemma globalStateCachePMF_toReal_eq_zero_of_e1_ne_true {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) {g : GlobalStateCache n m₁ m₂} (hne : g.e₁ ≠ fun _ ↦ true) :
    (globalStateCachePMF n m₁ m₂ δ₁ δ₂ 0 ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 le_rfl zero_le_one hε₂0 hε₂1 g).toReal = 0 := by
  have ⟨j, hj⟩ : ∃ j, g.e₁ j = false := by
    by_contra hall; push Not at hall; apply hne; ext j; simpa using hall j
  have hprod : iidBernoulliPMF m₂ 0 le_rfl zero_le_one g.e₁ = 0 := by
    rw [iidBernoulliPMF_apply]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  simp [globalStateCachePMF_apply, hprod]

private lemma cheb_blindInner_emb {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₂ γ q : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (hm₁ : m₁ ≤ n) (hn : 1 ≤ n) (hγ : 0 < γ)
    (ind : Bool → Bool → Bool → Bool)
    (hq : (∑ be : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
      (if be then 1 - ε₂ else ε₂) * (if b₁ then 1 - δ₁ else δ₁) *
        (if b₂ then 1 - δ₂ else δ₂) * (if ind be b₁ b₂ then (1 : ℝ) else 0)) = q) :
    ∑ g : GlobalStateCache n m₁ m₂,
      (if γ * (n : ℝ) ≤
          |((Finset.univ.filter fun ℓ : Fin m₁ ↦
              ind (g.e₂ ℓ) (g.s₁ (Fin.castLE hm₁ ℓ)) (g.s₂ (Fin.castLE hm₁ ℓ)) = true).card : ℝ) -
            (m₁ : ℝ) * q|
        then (globalStateCachePMF n m₁ m₂ δ₁ δ₂ 0 ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 le_rfl zero_le_one hε₂0 hε₂1 g).toReal else 0) ≤
      (1 / (4 * γ ^ 2)) / (n : ℝ) := by
  classical
  let emb : Fin m₁ ↪ Fin n := ⟨Fin.castLE hm₁, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hcheb := globalStateCachePMF_e2_s_emb_chebyshev (n := n) (m₁ := m₁) (m₂ := m₂)
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 le_rfl zero_le_one hε₂0 hε₂1 emb ind (mul_pos hγ (Nat.cast_pos.mpr hn))
  rw [hq] at hcheb; exact hcheb.trans (card_div_four_mul_sq_le hm₁ hn hγ)

private lemma tail_blindInner_known1_upper {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₂ γ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (hm₁ : m₁ ≤ n) (hn : 1 ≤ n) (hγ : 0 < γ) :
    ∑ g : GlobalStateCache n m₁ m₂,
      (if (uncachedBitCount (blindInnerKnown1 hm₁ g.s₁) : ℝ) ≤ (m₁ : ℝ) * δ₁ + γ * (n : ℝ) then 0
        else (globalStateCachePMF n m₁ m₂ δ₁ δ₂ 0 ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 le_rfl zero_le_one hε₂0 hε₂1 g).toReal) ≤
      (1 / (4 * γ ^ 2)) / (n : ℝ) := by
  classical
  have hcheb := cheb_blindInner_emb (m₂ := m₂) (q := δ₁) hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₂0 hε₂1 hm₁ hn hγ
    (fun _ b₁ _ ↦ !b₁) (by simp; ring)
  simp_rw [← uncachedBitCount_blindInnerKnown1 hm₁] at hcheb
  exact sum_bad_le_of_abs_dev _ (fun _ ↦ ENNReal.toReal_nonneg) _ _ _
    (fun _ _ ↦ (by linarith : γ * (n : ℝ) ≤ _ - (m₁ : ℝ) * δ₁).trans (le_abs_self _)) hcheb

private lemma tail_blindInner_active2_lower {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₂ γ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (hm₁ : m₁ ≤ n) (hn : 1 ≤ n) (hγ : 0 < γ) :
    ∑ g : GlobalStateCache n m₁ m₂,
      (if (m₁ : ℝ) * ((1 - ε₂) * (1 - δ₂)) - γ * (n : ℝ) ≤
          (cachedBitCount (blindInnerActive2 hm₁ g.e₂ g.s₂) : ℝ) then 0
        else (globalStateCachePMF n m₁ m₂ δ₁ δ₂ 0 ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 le_rfl zero_le_one hε₂0 hε₂1 g).toReal) ≤
      (1 / (4 * γ ^ 2)) / (n : ℝ) := by
  classical
  have hcheb := cheb_blindInner_emb (m₂ := m₂) (q := (1 - ε₂) * (1 - δ₂)) hδ₁0 hδ₁1 hδ₂0 hδ₂1
    hε₂0 hε₂1 hm₁ hn hγ (fun be _ b₂ ↦ be && b₂) (by simp; ring)
  simp_rw [← cachedBitCount_blindInnerActive2 hm₁] at hcheb
  refine sum_bad_le_of_abs_dev _ (fun _ ↦ ENNReal.toReal_nonneg) _ _ _ (fun _ _ ↦ ?_) hcheb
  rw [abs_sub_comm]
  exact (by linarith : γ * (n : ℝ) ≤ (m₁ : ℝ) * ((1 - ε₂) * (1 - δ₂)) - _).trans (le_abs_self _)

private lemma isAchievableNoCSITBlind_blindInner_step
    {δ₁ δ₂ ε₂ r₁ r₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂_lt : ε₂ < 1) (hr₁0 : 0 ≤ r₁) (hr₁_le1 : r₁ ≤ 1) (hr₂0 : 0 ≤ r₂)
    (hgap1 : r₁ * δ₁ < (1 - r₁) * (1 - δ₁)) (hgap2 : r₂ < r₁ * ((1 - ε₂) * (1 - δ₂))) :
    IsAchievableNoCSITBlind δ₁ δ₂ 0 ε₂
      hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le le_rfl zero_le_one hε₂0 hε₂_lt.le
      (r₁, r₂) := by
  classical
  have hδ₁1 : δ₁ < 1 := h12.trans_lt hδ₂1; have h1 : 0 < 1 - δ₁ := sub_pos.mpr hδ₁1
  set q₂ := (1 - ε₂) * (1 - δ₂)
  have hq₂0 : 0 < q₂ := mul_pos (sub_pos.mpr hε₂_lt) (sub_pos.mpr hδ₂1)
  have hq₂1 : q₂ ≤ 1 := by dsimp [q₂]; nlinarith
  let γ := min ((1 - r₁) * (1 - δ₁) - r₁ * δ₁) (r₁ * q₂ - r₂) / 4
  have hγ : 0 < γ := div_pos (lt_min (sub_pos.mpr hgap1) (sub_pos.mpr hgap2)) (by norm_num)
  have hc1 : 4 * γ ≤ (1 - r₁) * (1 - δ₁) - r₁ * δ₁ := by
    have := min_le_left ((1 - r₁) * (1 - δ₁) - r₁ * δ₁) (r₁ * q₂ - r₂); dsimp [γ]; linarith
  have hc2 : 4 * γ ≤ r₁ * q₂ - r₂ := by
    have := min_le_right ((1 - r₁) * (1 - δ₁) - r₁ * δ₁) (r₁ * q₂ - r₂); dsimp [γ]; linarith
  refine isAchievableNoCSITBlind_of_eventually_bound
    hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le le_rfl zero_le_one hε₂0 hε₂_lt.le hr₁0 hr₂0 hγ
    (N₀ := Nat.ceil (1 / γ) + 1) (C₁ := 2) (C₂ := 6) fun n hn ↦ ?_
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hγn_ge1 : 1 ≤ γ * (n : ℝ) := one_le_mul_of_ceil_lt hγ hn
  let m₁ := Nat.floor (r₁ * (n : ℝ)); let m₂ := Nat.floor (r₂ * (n : ℝ))
  let d := Nat.floor (γ * (n : ℝ)); have hm₁_n : m₁ ≤ n := floor_mul_le_self hr₁_le1 n
  have hm₁_le : (m₁ : ℝ) ≤ r₁ * (n : ℝ) := Nat.floor_le (mul_nonneg hr₁0 hn_pos.le)
  have hm₁_ge : r₁ * (n : ℝ) - 1 ≤ (m₁ : ℝ) := (Nat.sub_one_lt_floor (r₁ * (n : ℝ))).le
  have hm₂_le : (m₂ : ℝ) ≤ r₂ * (n : ℝ) := Nat.floor_le (mul_nonneg hr₂0 hn_pos.le)
  have hd_le : (d : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (mul_nonneg hγ.le hn_pos.le)
  have hn_sub : ((n - m₁ : ℕ) : ℝ) = (n : ℝ) - (m₁ : ℝ) := Nat.cast_sub hm₁_n
  obtain ⟨p, hp⟩ := exists_code_of_typical_ensemble_bound
    (fun p : (Fin m₁ → Fin m₂ → ZMod 2) × (Fin n → Fin m₁ → ZMod 2) ↦
      (blindInnerEnc hm₁_n p.1 p.2).toDelayedCSITNonBlindEncoder)
    (fun p ↦ (blindInnerDec hm₁_n p.1 p.2).toDelayedCSITBlockDecoder)
    δ₁ δ₂ 0 ε₂ hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le le_rfl zero_le_one hε₂0 hε₂_lt.le
    (fun g ↦
      (g.e₁ = (fun _ ↦ true) ∧
        (uncachedBitCount (blindInnerKnown1 hm₁_n g.s₁) : ℝ) ≤ (m₁ : ℝ) * δ₁ + γ * (n : ℝ)) ∧
      (((n - m₁ : ℕ) : ℝ) * (1 - δ₁) - γ * (n : ℝ) ≤
        (cachedBitCount (semiBlindActiveB n m₁ g.s₁) : ℝ) ∧
        (m₁ : ℝ) * q₂ - γ * (n : ℝ) ≤ (cachedBitCount (blindInnerActive2 hm₁_n g.e₂ g.s₂) : ℝ)))
    (ε_code := 2 * (1 / 2 : ℝ) ^ d) (ε_bad := 3 * ((1 / (4 * γ ^ 2)) / (n : ℝ))) (by positivity)
    (fun w₁ w₂ g ⟨⟨he1, hk1⟩, ⟨hs1B, ha2⟩⟩ ↦ by
      refine blindInner_ensemble_error_le hm₁_n w₁ w₂ g he1 ?_ ?_
      · have hs := mul_le_mul_of_nonneg_right
          (by linarith [hn_sub, hm₁_le] : (1 - r₁) * (n : ℝ) ≤ ((n - m₁ : ℕ) : ℝ)) h1.le
        have hd1 := mul_le_mul_of_nonneg_right hm₁_le hδ₁0
        have hg1 := mul_le_mul_of_nonneg_right hc1 hn_pos.le
        exact_mod_cast (by
          have : (1 - r₁) * (n : ℝ) * (1 - δ₁) - r₁ * (n : ℝ) * δ₁ =
              ((1 - r₁) * (1 - δ₁) - r₁ * δ₁) * (n : ℝ) := by ring
          linarith : (uncachedBitCount (blindInnerKnown1 hm₁_n g.s₁) : ℝ) + (d : ℝ) ≤
            (cachedBitCount (semiBlindActiveB n m₁ g.s₁) : ℝ))
      · have hs := mul_le_mul_of_nonneg_right hm₁_ge hq₂0.le
        have hg2 := mul_le_mul_of_nonneg_right hc2 hn_pos.le
        exact_mod_cast (by
          have : (r₁ * (n : ℝ) - 1) * q₂ = r₁ * q₂ * (n : ℝ) - q₂ := by ring
          have : (r₁ * q₂ - r₂) * (n : ℝ) = r₁ * q₂ * (n : ℝ) - r₂ * (n : ℝ) := by ring
          linarith : (m₂ : ℝ) + (d : ℝ) ≤
            (cachedBitCount (blindInnerActive2 hm₁_n g.e₂ g.s₂) : ℝ)))
    (by
      let pG := globalStateCachePMF n m₁ m₂ δ₁ δ₂ 0 ε₂
        hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le le_rfl zero_le_one hε₂0 hε₂_lt.le
      have hte1 : ∑ g : GlobalStateCache n m₁ m₂,
          (if g.e₁ = (fun _ ↦ true) then 0 else (pG g).toReal) ≤ 0 := by
        refine le_of_eq (Finset.sum_eq_zero fun g _ ↦ ?_)
        by_cases h : g.e₁ = fun _ ↦ true
        · simp [h]
        · simp only [h, ↓reduceIte]
          exact globalStateCachePMF_toReal_eq_zero_of_e1_ne_true
            hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le hε₂0 hε₂_lt.le h
      have htk1 := tail_blindInner_known1_upper (m₂ := m₂)
        hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le hε₂0 hε₂_lt.le hm₁_n hn1 hγ
      let IB : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ ¬(t.1 < m₁)
      have hts1B := tail_s_subset_lower (m₁ := m₁) (m₂ := m₂)
        hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le le_rfl zero_le_one hε₂0 hε₂_lt.le hn1 hγ IB true
      simp only [↓reduceIte, IB, card_filter_not_val_lt hm₁_n,
        ← cachedBitCount_semiBlindActiveB] at hts1B
      have hta2 := tail_blindInner_active2_lower (m₂ := m₂)
        hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le hε₂0 hε₂_lt.le hm₁_n hn1 hγ
      exact (sum_ite_not_and4_le _ (fun _ ↦ ENNReal.toReal_nonneg) _ _ _ _
        hte1 htk1 hts1B hta2).trans (by linarith))
  exact ⟨blindInnerEnc hm₁_n p.1 p.2, blindInnerDec hm₁_n p.1 p.2,
    by dsimp [errBound]; linarith [hp.1], by dsimp [errBound]; linarith [hp.2]⟩

private lemma blindNNInnerCorner_mem_operationalCapacityNoCSITBlind
    {δ₁ δ₂ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    blindNNInnerCorner δ₁ δ₂ ε₂ ∈
      operationalCapacityNoCSITBlind δ₁ δ₂ 0 ε₂
        hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le le_rfl zero_le_one hε₂0 hε₂1 := by
  have hδ₁1 : δ₁ < 1 := h12.trans_lt hδ₂1
  have h1 : 0 < 1 - δ₁ := sub_pos.mpr hδ₁1
  have h2 : 0 < 1 - δ₂ := sub_pos.mpr hδ₂1
  rcases eq_or_lt_of_le hε₂1 with rfl | hε₂_lt
  · simpa [blindNNInnerCorner_def] using bec_rx1_corner_mem_operationalCapacityNoCSITBlind
      δ₁ δ₂ 0 1 hδ₁0 hδ₁1.le (hδ₁0.trans h12) hδ₂1.le le_rfl zero_le_one zero_le_one le_rfl
  have he : 0 < 1 - ε₂ := sub_pos.mpr hε₂_lt
  rw [operationalCapacityNoCSITBlind_def, blindNNInnerCorner_def]
  let σ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
  have hσ_lim : Filter.Tendsto σ Filter.atTop (nhds 0) := by
    convert (tendsto_const_div_nat_atTop 1).comp (Filter.tendsto_add_atTop_nat 2) using 1
    ext k; simp [σ, Nat.cast_add]
  let r₁ (k : ℕ) : ℝ := (1 - σ k / 2) * (1 - δ₁)
  let r₂ (k : ℕ) : ℝ := (1 - σ k) * ((1 - ε₂) * (1 - δ₁) * (1 - δ₂))
  have hlim1 : Filter.Tendsto r₁ Filter.atTop (nhds (1 - δ₁)) := by
    simpa [r₁] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hσ_lim.div_const 2)).mul (tendsto_const_nhds (x := 1 - δ₁))
  have hlim2 : Filter.Tendsto r₂ Filter.atTop (nhds ((1 - ε₂) * (1 - δ₁) * (1 - δ₂))) := by
    simpa [r₂] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hσ_lim).mul
      (tendsto_const_nhds (x := (1 - ε₂) * (1 - δ₁) * (1 - δ₂)))
  refine mem_closure_of_tendsto (hlim1.prodMk_nhds hlim2) (Filter.Eventually.of_forall fun k ↦ ?_)
  have hσ0 : 0 < σ k := by dsimp [σ]; positivity
  have hσ1 : σ k < 1 := by
    dsimp [σ]; rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine isAchievableNoCSITBlind_blindInner_step hδ₁0 h12 hδ₂1 hε₂0 hε₂_lt
    (mul_nonneg (by linarith) h1.le) (by dsimp [r₁]; nlinarith)
    (mul_nonneg (by linarith) (by positivity)) ?_ ?_
  · have : (1 - r₁ k) * (1 - δ₁) - r₁ k * δ₁ = (σ k / 2) * (1 - δ₁) := by dsimp [r₁]; ring
    linarith [mul_pos (half_pos hσ0) h1]
  · have : r₁ k * ((1 - ε₂) * (1 - δ₂)) - r₂ k =
        (σ k / 2) * (1 - ε₂) * (1 - δ₁) * (1 - δ₂) := by dsimp [r₁, r₂]; ring
    linarith [show 0 < (σ k / 2) * (1 - ε₂) * (1 - δ₁) * (1 - δ₂) by positivity]

/-- **Theorem 4 blind inner-bound achievability**: when
$0 \le \delta_1 \le \delta_2 < 1$, $\epsilon_1 = 0$, and $\epsilon_2 \in [0, 1]$,
`blindNNInnerRegion δ₁ δ₂ ε₂` is contained in `operationalCapacityNoCSITBlind δ₁ δ₂ 0 ε₂`. -/
theorem blindNNInnerRegion_subset_operationalCapacityNoCSITBlind
    {δ₁ δ₂ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    blindNNInnerRegion δ₁ δ₂ ε₂ ⊆
      operationalCapacityNoCSITBlind δ₁ δ₂ 0 ε₂
        hδ₁0 (h12.trans hδ₂1.le) (hδ₁0.trans h12) hδ₂1.le le_rfl zero_le_one hε₂0 hε₂1 :=
  blindNNInnerRegion_subset_of_convex
    (convex_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _) hδ₁0 h12 hδ₂1 hε₂0 hε₂1
    (zero_mem_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _)
    (bec_rx1_corner_mem_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _)
    (bec_rx2_corner_mem_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _)
    (blindNNInnerCorner_mem_operationalCapacityNoCSITBlind hδ₁0 h12 hδ₂1 hε₂0 hε₂1)

end Theorem4BlindInnerBound

end Papers.arxiv_2105_00323

end
