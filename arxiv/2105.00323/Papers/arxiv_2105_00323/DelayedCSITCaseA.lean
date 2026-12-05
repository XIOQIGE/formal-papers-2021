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

public import Papers.arxiv_2105_00323.DelayedCSITCaseABase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operational Achievability for Theorem 2, Case A (Symmetric Blind DD Capacity)

This module builds on `DelayedCSITCaseABase` to establish the operational achievability of the
symmetric blind delayed-CSIT (DD) capacity region of Alireza Vahid, Shih-Chun Lin, I-Hsiang Wang,
and Yi-Chun Lai, *"Content Delivery over Broadcast Erasure Channels with Distributed Random Cache"*
(`arXiv:2105.00323v1`), proved under standard Lean axioms:

1. `symmetricDelayedCorner_mem_operationalCapacityDelayedCSITBlind`: operational achievability of
   the symmetric corner point $\bigl(\frac{1-\delta^2}{1+\delta+\epsilon},
   \frac{1-\delta^2}{1+\delta+\epsilon}\bigr)$ via the causal 4-phase blind DD protocol in both
   Scenario 1 ($\epsilon \le \delta$) and Scenario 2 ($\epsilon > \delta$).
2. `delayedCSITOuterRegion_subset_operationalCapacityDelayedCSITBlind`: full achievability of
   `delayedCSITOuterRegion δ δ ε ε` under `operationalCapacityDelayedCSITBlind`.

## Source correspondence

`main.tex`: `\label{THM:Capacity_Out_BIC_Delayed}` (Case A),
`\label{Section:Achievability_BIC_DDSymmetric}` (lines 747–869), `\label{Eq:MaxSumRate}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal

private lemma nat_add_le_of_gap₁ {u d c : ℕ} {a b₁ b₂ b₃ B : ℝ}
    (hu : (u : ℝ) ≤ a + b₁) (hd : (d : ℝ) ≤ b₂)
    (hgap : a + b₃ ≤ B) (hb : b₁ + b₂ = b₃) (hc : B ≤ (c : ℝ)) : u + d ≤ c := by
  exact_mod_cast (by linarith only [hu, hd, hgap, hb, hc] : (u : ℝ) + (d : ℝ) ≤ (c : ℝ))

private lemma nat_add_le_of_gap₂ {u d c₁ c₂ : ℕ} {a b₁ b₂ b₃ B₁ B₂ : ℝ}
    (hu : (u : ℝ) ≤ a + b₁) (hd : (d : ℝ) ≤ b₂)
    (hgap : a + b₃ ≤ B₁ + B₂) (hb : b₁ + b₂ = b₃)
    (hc₁ : B₁ ≤ (c₁ : ℝ)) (hc₂ : B₂ ≤ (c₂ : ℝ)) : u + d ≤ c₁ + c₂ := by
  exact_mod_cast
    (by linarith only [hu, hd, hgap, hb, hc₁, hc₂] : (u : ℝ) + (d : ℝ) ≤ (c₁ : ℝ) + (c₂ : ℝ))

private lemma nat_add3_le_of_gap₂ {u₁ u₂ d c₁ c₂ : ℕ} {a₁ a₂ a₁₂ b₁ b₂ b₃ b₄ B₁ B₂ : ℝ}
    (hu₁ : (u₁ : ℝ) ≤ a₁ + b₁) (hu₂ : (u₂ : ℝ) ≤ a₂ + b₂) (hd : (d : ℝ) ≤ b₃)
    (hgap : a₁₂ + b₄ ≤ B₁ + B₂) (ha : a₁ + a₂ = a₁₂) (hb : b₁ + b₂ + b₃ = b₄)
    (hc₁ : B₁ ≤ (c₁ : ℝ)) (hc₂ : B₂ ≤ (c₂ : ℝ)) : u₁ + u₂ + d ≤ c₁ + c₂ := by
  exact_mod_cast (by linarith only [hu₁, hu₂, hd, hgap, ha, hb, hc₁, hc₂] :
    (u₁ : ℝ) + (u₂ : ℝ) + (d : ℝ) ≤ (c₁ : ℝ) + (c₂ : ℝ))

/-! ### 1. Scenario 1 ($\epsilon \le \delta$): 4-phase blind DD protocol and achievability -/

section Scenario1

private abbrev Scen1Codebook (m T₂ T₃ T₄ : ℕ) :=
  (Fin T₂ → Fin m → ZMod 2) × (Fin T₃ → Fin m → ZMod 2) ×
    (Fin T₄ → Fin m → ZMod 2) × (Fin T₄ → Fin m → ZMod 2)

private def scen1Enc (n m T₁ T₂ T₃ T₄ : ℕ) (_hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (p : Scen1Codebook m T₂ T₃ T₄) : DelayedCSITBlindEncoder n m m where
  encode t w₁ w₂ sp₁ sp₂ :=
    if h1 : t.1 < T₁ then
      let j := arqPrefixCount (fun ℓ ↦ sp₁ ℓ || sp₂ ℓ)
      if hj : j < m then w₁ ⟨j, hj⟩ + w₂ ⟨j, hj⟩ else 0
    else
      let s₁I := phaseIOfPrefix (by omega : T₁ ≤ t.1) sp₁
      let s₂I := phaseIOfPrefix (by omega : T₁ ≤ t.1) sp₂
      let r1 := ddMask (orState s₁I s₂I) s₁I m; let r2 := ddMask (orState s₁I s₂I) s₂I m
      if h2 : t.1 < T₁ + T₂ then f2LinearComb (p.1 ⟨t.1 - T₁, by omega⟩) (cachedMsg r1 w₂)
      else if h3 : t.1 < T₁ + T₂ + T₃ then
        f2LinearComb (p.2.1 ⟨t.1 - (T₁ + T₂), by omega⟩) (cachedMsg r2 w₁)
      else if h4 : t.1 < T₁ + T₂ + T₃ + T₄ then
        f2LinearComb (p.2.2.1 ⟨t.1 - (T₁ + T₂ + T₃), by omega⟩) (cachedMsg r2 w₁) +
          f2LinearComb (p.2.2.2 ⟨t.1 - (T₁ + T₂ + T₃), by omega⟩) (cachedMsg r1 w₂)
      else 0

private noncomputable def scen1Dec (n m T₁ T₂ T₃ T₄ : ℕ) (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (p : Scen1Codebook m T₂ T₃ T₄) : DelayedCSITBlockDecoder n m m where
  decode₁ y₁ s₁ s₂ w21 e₁ _ :=
    let hT₁ : 0 + T₁ ≤ n := by omega
    let r1 := rx1Mask T₁ m hT₁ s₁ s₂; let r2 := rx2Mask T₁ m hT₁ s₁ s₂
    let bHat := f2SolveLinearSystem (sliceState T₁ T₂ (by omega) s₁) p.1
      (fun u ↦ y₁ ⟨T₁ + u.1, by omega⟩) (fun j ↦ !r1 j || e₁ j) (cachedMsg r1 w21)
    let aHat := phaseIRecover hT₁ y₁ s₁ s₂ true + bHat
    let rhs34 := Fin.append (fun u : Fin T₃ ↦ y₁ ⟨T₁ + T₂ + u.1, by omega⟩)
      (fun u : Fin T₄ ↦ y₁ ⟨T₁ + T₂ + T₃ + u.1, by omega⟩ + f2LinearComb (p.2.2.2 u) bHat)
    let uHat := f2SolveLinearSystem (Fin.append (sliceState (T₁ + T₂) T₃ (by omega) s₁)
      (sliceState (T₁ + T₂ + T₃) T₄ (by omega) s₁)) (Fin.append p.2.1 p.2.2.1) rhs34 r1
      (cachedMsg r2 aHat)
    aHat + uncachedMsg r1 uHat
  decode₂ y₂ s₁ s₂ w12 _ e₂ :=
    let hT₁ : 0 + T₁ ≤ n := by omega
    let r1 := rx1Mask T₁ m hT₁ s₁ s₂; let r2 := rx2Mask T₁ m hT₁ s₁ s₂
    let aHat := f2SolveLinearSystem (sliceState (T₁ + T₂) T₃ (by omega) s₂) p.2.1
      (fun u ↦ y₂ ⟨T₁ + T₂ + u.1, by omega⟩) (fun j ↦ !r2 j || e₂ j) (cachedMsg r2 w12)
    let bHat := phaseIRecover hT₁ y₂ s₁ s₂ false + aHat
    let rhs24 := Fin.append (fun u : Fin T₂ ↦ y₂ ⟨T₁ + u.1, by omega⟩)
      (fun u : Fin T₄ ↦ y₂ ⟨T₁ + T₂ + T₃ + u.1, by omega⟩ + f2LinearComb (p.2.2.1 u) aHat)
    let uHat := f2SolveLinearSystem (Fin.append (sliceState T₁ T₂ (by omega) s₂)
      (sliceState (T₁ + T₂ + T₃) T₄ (by omega) s₂)) (Fin.append p.1 p.2.2.2) rhs24 r2
      (cachedMsg r1 bHat)
    bHat + uncachedMsg r2 uHat

private lemma scen1_tx_eq {n m T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (p : Scen1Codebook m T₂ T₃ T₄) (w₁ w₂ : Fin m → ZMod 2) (g : GlobalStateCache n m m) :
    let hT₁ : 0 + T₁ ≤ n := by omega
    let sOr := orState (sliceState 0 T₁ hT₁ g.s₁) (sliceState 0 T₁ hT₁ g.s₂)
    let r1 := rx1Mask T₁ m hT₁ g.s₁ g.s₂; let r2 := rx2Mask T₁ m hT₁ g.s₁ g.s₂
    let x :=
      (scen1Enc n m T₁ T₂ T₃ T₄ hT p).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g
    (∀ u : Fin T₁, x ⟨u.1, by omega⟩ =
      if hk : arqStepIndex sOr u < m then w₁ ⟨arqStepIndex sOr u, hk⟩ + w₂ ⟨arqStepIndex sOr u, hk⟩
      else 0) ∧
    (∀ u : Fin T₂, x ⟨T₁ + u.1, by omega⟩ = f2LinearComb (p.1 u) (cachedMsg r1 w₂)) ∧
    (∀ u : Fin T₃, x ⟨T₁ + T₂ + u.1, by omega⟩ = f2LinearComb (p.2.1 u) (cachedMsg r2 w₁)) ∧
    (∀ u : Fin T₄, x ⟨T₁ + T₂ + T₃ + u.1, by omega⟩ =
      f2LinearComb (p.2.2.1 u) (cachedMsg r2 w₁) + f2LinearComb (p.2.2.2 u) (cachedMsg r1 w₂)) := by
  have hT₁ : 0 + T₁ ≤ n := by omega
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩ <;>
    simp only [DelayedCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
      DelayedCSITBlindEncoder.transmittedWord_apply, scen1Enc]
  · simp only [u.2, ↓reduceDIte]; rw [arqPrefixCount_or_eq_phaseI hT₁ g.s₁ g.s₂ u]
  · simp only [show ¬(T₁ + u.1 < T₁) by omega, show T₁ + u.1 < T₁ + T₂ by omega, ↓reduceDIte,
      phaseIOfPrefix_statePrefix hT₁, rx1Mask_def,
      show (⟨T₁ + u.1 - T₁, by omega⟩ : Fin T₂) = u from Fin.ext (by dsimp; omega)]
  · simp only [show ¬(T₁ + T₂ + u.1 < T₁) by omega, show ¬(T₁ + T₂ + u.1 < T₁ + T₂) by omega,
      show T₁ + T₂ + u.1 < T₁ + T₂ + T₃ by omega, ↓reduceDIte, phaseIOfPrefix_statePrefix hT₁,
      rx2Mask_def,
      show (⟨T₁ + T₂ + u.1 - (T₁ + T₂), by omega⟩ : Fin T₃) = u from Fin.ext (by dsimp; omega)]
  · simp only [show ¬(T₁ + T₂ + T₃ + u.1 < T₁) by omega,
      show ¬(T₁ + T₂ + T₃ + u.1 < T₁ + T₂) by omega,
      show ¬(T₁ + T₂ + T₃ + u.1 < T₁ + T₂ + T₃) by omega,
      show T₁ + T₂ + T₃ + u.1 < T₁ + T₂ + T₃ + T₄ by omega, ↓reduceDIte,
      phaseIOfPrefix_statePrefix hT₁, rx1Mask_def, rx2Mask_def,
      show (⟨T₁ + T₂ + T₃ + u.1 - (T₁ + T₂ + T₃), by omega⟩ : Fin T₄) = u from
        Fin.ext (by dsimp; omega)]

private lemma scen1_estimateW1_eq {n m T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (p : Scen1Codebook m T₂ T₃ T₄) (w₁ w₂ : Fin m → ZMod 2) (g : GlobalStateCache n m m)
    (hm : m ≤ cachedBitCount (orState (sliceState 0 T₁ (by omega) g.s₁)
      (sliceState 0 T₁ (by omega) g.s₂)))
    (hker1 : f2HasTrivialRestrictedKernel (sliceState T₁ T₂ (by omega) g.s₁) p.1
      (fun j ↦ !rx1Mask T₁ m (by omega) g.s₁ g.s₂ j || g.e₁ j))
    (hker2 : f2HasTrivialRestrictedKernel
      (Fin.append (sliceState (T₁ + T₂) T₃ (by omega) g.s₁)
        (sliceState (T₁ + T₂ + T₃) T₄ (by omega) g.s₁))
      (Fin.append p.2.1 p.2.2.1) (rx1Mask T₁ m (by omega) g.s₁ g.s₂)) :
    (scen1Dec n m T₁ T₂ T₃ T₄ hT p).estimateW1
      ((scen1Enc n m T₁ T₂ T₃ T₄ hT p).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g)
      w₂ g = w₁ := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := scen1_tx_eq hT p w₁ w₂ g
  have hT₁ : 0 + T₁ ≤ n := by omega
  set r1 := rx1Mask T₁ m hT₁ g.s₁ g.s₂; set r2 := rx2Mask T₁ m hT₁ g.s₁ g.s₂
  set x := (scen1Enc n m T₁ T₂ T₃ T₄ hT p).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g
  rw [DelayedCSITBlockDecoder.estimateW1_def]; dsimp only [scen1Dec]
  have hbHat := f2SolveLinearSystem_eq_of_trivialKernel
    (rhs := fun u : Fin T₂ ↦ blockErasureOutput g.s₁ x ⟨T₁ + u.1, by omega⟩)
    hker1 (cachedMsg_known_mask_eq r1 g.e₁ w₂) fun u hu ↦ by
      rw [sliceState_apply] at hu
      rw [blockErasureOutput_apply, hu, erasureSymbol_true, hx2 u]
  have haHat : phaseIRecover hT₁ (blockErasureOutput g.s₁ x) g.s₁ g.s₂ true + cachedMsg r1 w₂ =
      cachedMsg r1 w₁ := by
    have hrec := phaseIRecover_eq_cachedMsg hT₁ hx1 true
    simp only [↓reduceIte] at hrec; rw [hrec, cachedMsg_add, f2VecAddCancelRight]
  rw [hbHat, haHat]
  have huHat := f2SolveLinearSystem_eq_of_trivialKernel
    (rhs := Fin.append (fun u : Fin T₃ ↦ blockErasureOutput g.s₁ x ⟨T₁ + T₂ + u.1, by omega⟩)
      (fun u : Fin T₄ ↦ blockErasureOutput g.s₁ x ⟨T₁ + T₂ + T₃ + u.1, by omega⟩ +
        f2LinearComb (p.2.2.2 u) (cachedMsg r1 w₂)))
    hker2 (cachedMsg_cachedMsg_id r1 r2 w₁) fun k hk ↦ Fin.addCases
      (fun u hu ↦ by
        simp only [Fin.append_left, sliceState_apply] at hu ⊢
        rw [blockErasureOutput_apply, hu, erasureSymbol_true, hx3 u])
      (fun u hu ↦ by
        simp only [Fin.append_right, sliceState_apply] at hu ⊢
        rw [blockErasureOutput_apply, hu, erasureSymbol_true, hx4 u, f2XorCancelRight]) k hk
  rw [huHat]; exact cachedMsg_add_uncachedMsg_of_cov (rxMask_cov hm) w₁

private lemma scen1_estimateW2_eq {n m T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (p : Scen1Codebook m T₂ T₃ T₄) (w₁ w₂ : Fin m → ZMod 2) (g : GlobalStateCache n m m)
    (hm : m ≤ cachedBitCount (orState (sliceState 0 T₁ (by omega) g.s₁)
      (sliceState 0 T₁ (by omega) g.s₂)))
    (hker1 : f2HasTrivialRestrictedKernel (sliceState (T₁ + T₂) T₃ (by omega) g.s₂) p.2.1
      (fun j ↦ !rx2Mask T₁ m (by omega) g.s₁ g.s₂ j || g.e₂ j))
    (hker2 : f2HasTrivialRestrictedKernel
      (Fin.append (sliceState T₁ T₂ (by omega) g.s₂)
        (sliceState (T₁ + T₂ + T₃) T₄ (by omega) g.s₂))
      (Fin.append p.1 p.2.2.2) (rx2Mask T₁ m (by omega) g.s₁ g.s₂)) :
    (scen1Dec n m T₁ T₂ T₃ T₄ hT p).estimateW2
      ((scen1Enc n m T₁ T₂ T₃ T₄ hT p).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g)
      w₁ g = w₂ := by
  obtain ⟨hx1, hx2, hx3, hx4⟩ := scen1_tx_eq hT p w₁ w₂ g
  have hT₁ : 0 + T₁ ≤ n := by omega
  set r1 := rx1Mask T₁ m hT₁ g.s₁ g.s₂; set r2 := rx2Mask T₁ m hT₁ g.s₁ g.s₂
  set x := (scen1Enc n m T₁ T₂ T₃ T₄ hT p).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g
  rw [DelayedCSITBlockDecoder.estimateW2_def]; dsimp only [scen1Dec]
  have haHat := f2SolveLinearSystem_eq_of_trivialKernel
    (rhs := fun u : Fin T₃ ↦ blockErasureOutput g.s₂ x ⟨T₁ + T₂ + u.1, by omega⟩)
    hker1 (cachedMsg_known_mask_eq r2 g.e₂ w₁) fun u hu ↦ by
      rw [sliceState_apply] at hu
      rw [blockErasureOutput_apply, hu, erasureSymbol_true, hx3 u]
  have hbHat : phaseIRecover hT₁ (blockErasureOutput g.s₂ x) g.s₁ g.s₂ false + cachedMsg r2 w₁ =
      cachedMsg r2 w₂ := by
    have hrec := phaseIRecover_eq_cachedMsg hT₁ hx1 false
    simp only [Bool.false_eq_true, ↓reduceIte] at hrec
    rw [hrec, cachedMsg_add, add_comm (cachedMsg r2 w₁), f2VecAddCancelRight]
  rw [haHat, hbHat]
  have huHat := f2SolveLinearSystem_eq_of_trivialKernel
    (rhs := Fin.append (fun u : Fin T₂ ↦ blockErasureOutput g.s₂ x ⟨T₁ + u.1, by omega⟩)
      (fun u : Fin T₄ ↦ blockErasureOutput g.s₂ x ⟨T₁ + T₂ + T₃ + u.1, by omega⟩ +
        f2LinearComb (p.2.2.1 u) (cachedMsg r2 w₁)))
    hker2 (cachedMsg_cachedMsg_id r2 r1 w₂) fun k hk ↦ Fin.addCases
      (fun u hu ↦ by
        simp only [Fin.append_left, sliceState_apply] at hu ⊢
        rw [blockErasureOutput_apply, hu, erasureSymbol_true, hx2 u])
      (fun u hu ↦ by
        simp only [Fin.append_right, sliceState_apply] at hu ⊢
        rw [blockErasureOutput_apply, hu, erasureSymbol_true, hx4 u, f2XorCancelLeft]) k hk
  rw [huHat]; exact cachedMsg_add_uncachedMsg_of_cov (fun j ↦ (rxMask_cov hm j).symm) w₂

private lemma scen1_ensemble_error_le {n m T₁ T₂ T₃ T₄ d : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (w₁ w₂ : Fin m → ZMod 2) (g : GlobalStateCache n m m)
    (hm : m ≤ cachedBitCount (orState (sliceState 0 T₁ (by omega) g.s₁)
      (sliceState 0 T₁ (by omega) g.s₂)))
    (hd1 : uncachedOnMask (rx1Mask T₁ m (by omega) g.s₁ g.s₂) g.e₁ + d ≤
      cachedBitCount (sliceState T₁ T₂ (by omega) g.s₁))
    (hd2 : uncachedBitCount (rx1Mask T₁ m (by omega) g.s₁ g.s₂) + d ≤
      cachedBitCount (sliceState (T₁ + T₂) T₃ (by omega) g.s₁) +
        cachedBitCount (sliceState (T₁ + T₂ + T₃) T₄ (by omega) g.s₁))
    (hd3 : uncachedOnMask (rx2Mask T₁ m (by omega) g.s₁ g.s₂) g.e₂ + d ≤
      cachedBitCount (sliceState (T₁ + T₂) T₃ (by omega) g.s₂))
    (hd4 : uncachedBitCount (rx2Mask T₁ m (by omega) g.s₁ g.s₂) + d ≤
      cachedBitCount (sliceState T₁ T₂ (by omega) g.s₂) +
        cachedBitCount (sliceState (T₁ + T₂ + T₃) T₄ (by omega) g.s₂)) :
    (Fintype.card (Scen1Codebook m T₂ T₃ T₄) : ℝ)⁻¹ *
      ∑ p : Scen1Codebook m T₂ T₃ T₄,
        (rx1ErrorIndicator (scen1Enc n m T₁ T₂ T₃ T₄ hT p).toDelayedCSITNonBlindEncoder
            (scen1Dec n m T₁ T₂ T₃ T₄ hT p) w₁ w₂ g +
          rx2ErrorIndicator (scen1Enc n m T₁ T₂ T₃ T₄ hT p).toDelayedCSITNonBlindEncoder
            (scen1Dec n m T₁ T₂ T₃ T₄ hT p) w₁ w₂ g) ≤ 4 * (1 / 2 : ℝ) ^ d := by
  classical
  let avg (F : Scen1Codebook m T₂ T₃ T₄ → ℝ) : ℝ :=
    (Fintype.card (Scen1Codebook m T₂ T₃ T₄) : ℝ)⁻¹ * ∑ p, F p
  let r1 := rx1Mask T₁ m (by omega) g.s₁ g.s₂; let r2 := rx2Mask T₁ m (by omega) g.s₁ g.s₂
  let f1 (M₂ : Fin T₂ → Fin m → ZMod 2) : ℝ :=
    if ¬f2HasTrivialRestrictedKernel (sliceState T₁ T₂ (by omega) g.s₁) M₂
      (fun j ↦ !r1 j || g.e₁ j) then 1 else 0
  let f2 (q : (Fin T₃ → Fin m → ZMod 2) × (Fin T₄ → Fin m → ZMod 2)) : ℝ :=
    if ¬f2HasTrivialRestrictedKernel (Fin.append (sliceState (T₁ + T₂) T₃ (by omega) g.s₁)
      (sliceState (T₁ + T₂ + T₃) T₄ (by omega) g.s₁)) (Fin.append q.1 q.2) r1 then 1 else 0
  let f3 (M₃ : Fin T₃ → Fin m → ZMod 2) : ℝ :=
    if ¬f2HasTrivialRestrictedKernel (sliceState (T₁ + T₂) T₃ (by omega) g.s₂) M₃
      (fun j ↦ !r2 j || g.e₂ j) then 1 else 0
  let f4 (q : (Fin T₂ → Fin m → ZMod 2) × (Fin T₄ → Fin m → ZMod 2)) : ℝ :=
    if ¬f2HasTrivialRestrictedKernel (Fin.append (sliceState T₁ T₂ (by omega) g.s₂)
      (sliceState (T₁ + T₂ + T₃) T₄ (by omega) g.s₂)) (Fin.append q.1 q.2) r2 then 1 else 0
  have hsum : avg (fun p ↦
        rx1ErrorIndicator (scen1Enc n m T₁ T₂ T₃ T₄ hT p).toDelayedCSITNonBlindEncoder
            (scen1Dec n m T₁ T₂ T₃ T₄ hT p) w₁ w₂ g +
          rx2ErrorIndicator (scen1Enc n m T₁ T₂ T₃ T₄ hT p).toDelayedCSITNonBlindEncoder
            (scen1Dec n m T₁ T₂ T₃ T₄ hT p) w₁ w₂ g) ≤
      avg (fun p ↦ f1 p.1) + avg (fun p ↦ f2 (p.2.1, p.2.2.1)) +
        avg (fun p ↦ f3 p.2.1) + avg (fun p ↦ f4 (p.1, p.2.2.2)) :=
    (show _ ≤ avg (fun p ↦ f1 p.1 + f2 (p.2.1, p.2.2.1) + f3 p.2.1 + f4 (p.1, p.2.2.2)) from
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ (add_le_add
        (le_boole₂_of_imp (rx1ErrorIndicator_le_one ..) fun h1 h2 ↦
          rx1ErrorIndicator_eq_zero_of_estimateW1 _ _ _ _ _
            (scen1_estimateW1_eq hT p w₁ w₂ g hm h1 h2))
        (le_boole₂_of_imp (rx2ErrorIndicator_le_one ..) fun h1 h2 ↦
          rx2ErrorIndicator_eq_zero_of_estimateW2 _ _ _ _ _
            (scen1_estimateW2_eq hT p w₁ w₂ g hm h1 h2))).trans_eq
        (by ring)) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
      (by dsimp only [avg]; simp only [Finset.sum_add_distrib, mul_add])
  have h1 : avg (fun p ↦ f1 p.1) ≤ (1 / 2 : ℝ) ^ d := by
    dsimp only [avg]; rw [univ_avg_prod_fst' f1]
    exact avg_not_trivialKernel_le_pow _ _ (by rwa [uncachedBitCount_not_or])
  have h2 : avg (fun p ↦ f2 (p.2.1, p.2.2.1)) ≤ (1 / 2 : ℝ) ^ d := by
    dsimp only [avg, Scen1Codebook]
    rw [univ_avg_prod_snd' (f := fun q : (Fin T₃ → Fin m → ZMod 2) ×
      (Fin T₄ → Fin m → ZMod 2) × (Fin T₄ → Fin m → ZMod 2) ↦ f2 (q.1, q.2.1))]
    let e := (Equiv.prodAssoc (Fin T₃ → Fin m → ZMod 2) (Fin T₄ → Fin m → ZMod 2)
      (Fin T₄ → Fin m → ZMod 2)).symm
    change _ * ∑ q, f2 (e q).1 ≤ _
    rw [Fintype.card_congr e, e.sum_comp (fun q ↦ f2 q.1), univ_avg_prod_fst' f2]
    exact avg_not_trivialKernel_append_le_pow _ r1 (by rwa [cachedBitCount_append])
  have h3 : avg (fun p ↦ f3 p.2.1) ≤ (1 / 2 : ℝ) ^ d := by
    dsimp only [avg, Scen1Codebook]
    rw [univ_avg_prod_snd' (f := fun q : (Fin T₃ → Fin m → ZMod 2) ×
      (Fin T₄ → Fin m → ZMod 2) × (Fin T₄ → Fin m → ZMod 2) ↦ f3 q.1), univ_avg_prod_fst' f3]
    exact avg_not_trivialKernel_le_pow _ _ (by rwa [uncachedBitCount_not_or])
  have h4 : avg (fun p ↦ f4 (p.1, p.2.2.2)) ≤ (1 / 2 : ℝ) ^ d := by
    dsimp only [avg]
    let e : Scen1Codebook m T₂ T₃ T₄ ≃
        (((Fin T₂ → Fin m → ZMod 2) × (Fin T₄ → Fin m → ZMod 2)) ×
          ((Fin T₃ → Fin m → ZMod 2) × (Fin T₄ → Fin m → ZMod 2))) :=
      ⟨fun p ↦ ((p.1, p.2.2.2), (p.2.1, p.2.2.1)), fun q ↦ (q.1.1, q.2.1, q.2.2, q.1.2),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    change _ * ∑ p, f4 (e p).1 ≤ _
    rw [Fintype.card_congr e, e.sum_comp (fun q ↦ f4 q.1), univ_avg_prod_fst' f4]
    exact avg_not_trivialKernel_append_le_pow _ r2 (by rwa [cachedBitCount_append])
  exact hsum.trans (by linarith only [h1, h2, h3, h4])

private lemma isAchievableDelayedCSITBlind_scen1 {δ ε τ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hεδ : ε ≤ δ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    IsAchievableDelayedCSITBlind δ δ ε ε hδ0.le hδ1.le hδ0.le hδ1.le hε0.le (hεδ.trans hδ1.le)
      hε0.le (hεδ.trans hδ1.le)
      ((1 - τ) * ((1 - δ ^ 2) / (1 + δ + ε)), (1 - τ) * ((1 - δ ^ 2) / (1 + δ + ε))) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1δ2 : 0 < 1 - δ ^ 2 := by nlinarith
  have hε1 : ε ≤ 1 := hεδ.trans hδ1.le
  set r := (1 - τ) * ((1 - δ ^ 2) / (1 + δ + ε))
  set α₁ := r / (1 - δ ^ 2) + τ / 10
  set α₂ := ε * r / (1 - δ ^ 2) + 3 * τ / 10
  set α₄ := (δ - ε) * r / (1 - δ ^ 2) + 3 * τ / 10
  set γ := (τ / 10) * (1 - δ ^ 2) / 10
  have hparams : 0 ≤ r ∧ r ≤ 1 ∧ 0 < γ ∧ 10 * γ ≤ (τ / 5) * (1 - δ) ∧
      α₁ * (1 - δ ^ 2) = r + 10 * γ ∧ (1 + δ + ε) * r / (1 - δ ^ 2) = 1 - τ :=
    ddSym_param_facts hδ0 hδ1 hε0 hτ0 hτ1
  obtain ⟨hr0, hr1, hγ, hγ_d, hgap1, hr_mul⟩ := hparams
  have hα_sum : α₁ + α₂ + α₂ + α₄ = 1 := by
    dsimp [α₁, α₂, α₄]; linarith [hr_mul, show r / (1 - δ ^ 2) + ε * r / (1 - δ ^ 2) +
      ε * r / (1 - δ ^ 2) + (δ - ε) * r / (1 - δ ^ 2) = (1 + δ + ε) * r / (1 - δ ^ 2) by ring]
  have hgap2 : (3 + 2) * γ ≤ (α₂ - ε * α₁) * (1 - δ) := by
    rw [show α₂ - ε * α₁ = (3 - ε) * (τ / 10) by dsimp [α₁, α₂]; ring]; nlinarith
  have hgap34 : (2 + 4) * γ ≤ (α₂ + α₄ - δ * α₁) * (1 - δ) := by
    rw [show α₂ + α₄ - δ * α₁ = (6 - δ) * (τ / 10) by dsimp [α₁, α₂, α₄]; ring]; nlinarith
  refine isAchievableDelayedCSITBlind_of_eventually_bound hδ0.le hδ1.le hε0.le hε1 hr0 hγ
    (N₀ := Nat.ceil (1 / γ) + 1) (C₁ := 4) (C₂ := 26) fun n hn ↦ ?_
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hγn : 1 ≤ γ * (n : ℝ) := one_le_mul_of_ceil_lt hγ hn
  set m := Nat.floor (r * (n : ℝ))
  set d := Nat.floor (γ * (n : ℝ))
  set T₁ := Nat.floor (α₁ * (n : ℝ))
  set T₂ := Nat.floor (α₂ * (n : ℝ))
  set T₄ := Nat.floor (α₄ * (n : ℝ))
  have hm_n : m ≤ n := Nat.floor_le_of_le (by nlinarith)
  have hm_le : (m : ℝ) ≤ r * (n : ℝ) := Nat.floor_le (mul_nonneg hr0 hn_pos.le)
  have hd_le : (d : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (mul_nonneg hγ.le hn_pos.le)
  have hT1_le : (T₁ : ℝ) ≤ α₁ * (n : ℝ) := Nat.floor_le (by positivity)
  have hT1_ge : α₁ * (n : ℝ) - 1 ≤ (T₁ : ℝ) := (Nat.sub_one_lt_floor _).le
  have hT2_ge : α₂ * (n : ℝ) - 1 ≤ (T₂ : ℝ) := (Nat.sub_one_lt_floor _).le
  have hT4_ge : α₄ * (n : ℝ) - 1 ≤ (T₄ : ℝ) := (Nat.sub_one_lt_floor _).le
  have hT : T₁ + T₂ + T₂ + T₄ ≤ n := by
    have hT2_le : (T₂ : ℝ) ≤ α₂ * (n : ℝ) := Nat.floor_le (by positivity)
    have hT4_le : (T₄ : ℝ) ≤ α₄ * (n : ℝ) := Nat.floor_le
      (mul_nonneg (add_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hεδ) hr0) h1δ2.le)
        (by positivity)) hn_pos.le)
    exact_mod_cast (by linarith only [hT1_le, hT2_le, hT4_le,
      show (α₁ + α₂ + α₂ + α₄) * (n : ℝ) = (n : ℝ) by rw [hα_sum, one_mul]] :
      (T₁ : ℝ) + (T₂ : ℝ) + (T₂ : ℝ) + (T₄ : ℝ) ≤ (n : ℝ))
  have hT₁n : 0 + T₁ ≤ n := by omega
  have hT₂n : T₁ + T₂ ≤ n := by omega
  have hT₃n : (T₁ + T₂) + T₂ ≤ n := by omega
  have hT₄n : (T₁ + T₂ + T₂) + T₄ ≤ n := by omega
  have h1gap : (m : ℝ) ≤ (T₁ : ℝ) * (1 - δ ^ 2) - γ * (n : ℝ) :=
    floor_phaseI_m_gap hδ0.le hδ1.le hγn hm_le hT1_ge hgap1
  have h2gap : ε * ((T₁ : ℝ) * (1 - δ)) + 3 * γ * (n : ℝ) ≤ (T₂ : ℝ) * (1 - δ) - γ * (n : ℝ) :=
    floor_slice_gap₁ hδ0.le hδ1.le hε0.le hγn hT1_le hT2_ge hgap2
  have h34gap : δ * ((T₁ : ℝ) * (1 - δ)) + 2 * γ * (n : ℝ) ≤
      ((T₂ : ℝ) * (1 - δ) - γ * (n : ℝ)) + ((T₄ : ℝ) * (1 - δ) - γ * (n : ℝ)) :=
    floor_slice_gap₂ hδ0.le hδ1.le hδ0.le hγn hT1_le hT2_ge hT4_ge hgap34
  obtain ⟨p, hp⟩ := exists_code_of_typical_ensemble_bound
    (fun p : Scen1Codebook m T₂ T₂ T₄ ↦
      (scen1Enc n m T₁ T₂ T₂ T₄ hT p).toDelayedCSITNonBlindEncoder)
    (fun p ↦ scen1Dec n m T₁ T₂ T₂ T₄ hT p)
    δ δ ε ε hδ0.le hδ1.le hδ0.le hδ1.le hε0.le hε1 hε0.le hε1
    (fun g ↦ phaseIGood hT₁n δ ε γ g ∧ sliceGood T₁ T₂ hT₂n δ γ g ∧
      sliceGood (T₁ + T₂) T₂ hT₃n δ γ g ∧ sliceGood (T₁ + T₂ + T₂) T₄ hT₄n δ γ g)
    (ε_code := 4 * (1 / 2 : ℝ) ^ d)
    (ε_bad := 13 * ((1 / (4 * γ ^ 2)) / (n : ℝ))) (by positivity)
    (fun w₁ w₂ g ⟨hgI, hII, hIII, hIV⟩ ↦ by
      obtain ⟨h1II, h2II⟩ := (sliceGood_iff _ _ _ _ _ _).mp hII
      obtain ⟨h1III, h2III⟩ := (sliceGood_iff _ _ _ _ _ _).mp hIII
      obtain ⟨h1IV, h2IV⟩ := (sliceGood_iff _ _ _ _ _ _).mp hIV
      obtain ⟨hm_or, he1, he2, hu1, hu2⟩ := phaseIGood_bounds hε0.le hε1 hγ.le h1gap hgI
      have hmul : (T₁ : ℝ) * (δ * (1 - δ)) = δ * ((T₁ : ℝ) * (1 - δ)) := by ring
      rw [hmul] at hu1 hu2
      refine scen1_ensemble_error_le hT w₁ w₂ g hm_or ?_ ?_ ?_ ?_
      · exact nat_add_le_of_gap₁ he1 hd_le h2gap (by ring) h1II
      · exact nat_add_le_of_gap₂ hu1 hd_le h34gap (by ring) h1III h1IV
      · exact nat_add_le_of_gap₁ he2 hd_le h2gap (by ring) h2III
      · exact nat_add_le_of_gap₂ hu2 hd_le h34gap (by ring) h2II h2IV)
    (by
      have hw : ∀ g : GlobalStateCache n m m,
          0 ≤ (globalStateCachePMF n m m δ δ ε ε hδ0.le hδ1.le hδ0.le hδ1.le
            hε0.le hε1 hε0.le hε1 g).toReal := fun _ ↦ ENNReal.toReal_nonneg
      exact (sum_ite_not_and_le _ hw (phaseIGood_tail_le hT₁n hδ0.le hδ1.le hε0.le hε1 hm_n hn1 hγ)
        (sum_ite_not_and_le _ hw
          (tail_slice_both_cached_lower (m := m) hδ0.le hδ1.le hε0.le hε1 hT₂n hn1 hγ)
          (sum_ite_not_and_le _ hw
            (tail_slice_both_cached_lower (m := m) hδ0.le hδ1.le hε0.le hε1 hT₃n hn1 hγ)
            (tail_slice_both_cached_lower (m := m) hδ0.le hδ1.le hε0.le hε1 hT₄n hn1 hγ)))).trans
        (by linarith only []))
  exact ⟨scen1Enc n m T₁ T₂ T₂ T₄ hT p, scen1Dec n m T₁ T₂ T₂ T₄ hT p,
    by rw [ddErrBound_def]; linarith only [hp.1],
    by rw [ddErrBound_def]; linarith only [hp.2]⟩

end Scenario1

/-! ### 2. Scenario 2 ($\epsilon > \delta$): 3-case union bound, protocol, and achievability -/

section Scenario2

private lemma f2LinearComb_cachedMsg_comm {m : ℕ} (mask : Fin m → Bool)
    (coeffs w : Fin m → ZMod 2) :
    f2LinearComb coeffs (cachedMsg mask w) = f2LinearComb (cachedMsg mask coeffs) w := by
  simp only [f2LinearComb_def]
  exact Finset.sum_congr rfl fun i _ ↦ by cases hm : mask i <;> simp [hm]

private lemma card_row_orth_twice' {m : ℕ} {v : Fin m → ZMod 2} (hv : v ≠ 0) :
    2 * (Finset.univ.filter fun r : Fin m → ZMod 2 ↦ f2LinearComb r v = 0).card =
      Fintype.card (Fin m → ZMod 2) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  have hvi₀ : v i₀ = 1 := by revert hi₀; generalize v i₀ = x; revert x; decide
  let S0 := Finset.univ.filter fun r : Fin m → ZMod 2 ↦ f2LinearComb r v = 0
  let S1 := Finset.univ.filter fun r : Fin m → ZMod 2 ↦ ¬(f2LinearComb r v = 0)
  let flip (r : Fin m → ZMod 2) : Fin m → ZMod 2 := Function.update r i₀ (r i₀ + 1)
  have hflip (r : Fin m → ZMod 2) : f2LinearComb (flip r) v = f2LinearComb r v + 1 := by
    rw [show flip r = r + Function.update (0 : Fin m → ZMod 2) i₀ 1 by
      ext j; by_cases hj : j = i₀ <;> simp [flip, hj], f2LinearComb_add_left]
    congr 1; rw [f2LinearComb_def, Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp [hvi₀]
  have hinv (r : Fin m → ZMod 2) : flip (flip r) = r := by
    ext j; by_cases hj : j = i₀ <;> simp [flip, hj]
  have hbij : S0.card = S1.card := Finset.card_bij (fun r _ ↦ flip r)
    (fun r hr ↦ by
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [hflip, hr, zero_add]; decide)
    (fun r₁ _ r₂ _ heq ↦ by rw [← hinv r₁, ← hinv r₂, heq])
    (fun r hr ↦ ⟨flip r, by
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [hflip]; revert hr; generalize f2LinearComb r v = x; revert x; decide, hinv r⟩)
  have hsum : S0.card + S1.card = Fintype.card (Fin m → ZMod 2) := by
    rw [← Finset.card_univ]; exact Finset.card_filter_add_card_filter_not _
  change 2 * S0.card = Fintype.card (Fin m → ZMod 2); omega

private lemma card_matrix_annihilator_inv_mul {T m : ℕ} (active : Fin T → Bool)
    {v : Fin m → ZMod 2} (hv : v ≠ 0) :
    (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ)⁻¹ *
      ((Finset.univ.filter fun M : Fin T → Fin m → ZMod 2 ↦
        ∀ t : Fin T, active t = true → f2LinearComb (M t) v = 0).card : ℝ) =
      (1 / 2 : ℝ) ^ (cachedBitCount active) := by
  let rowSet (t : Fin T) : Finset (Fin m → ZMod 2) :=
    Finset.univ.filter fun r ↦ active t = true → f2LinearComb r v = 0
  have hmul_nat : 2 ^ (cachedBitCount active) *
      (Finset.univ.filter fun M : Fin T → Fin m → ZMod 2 ↦
        ∀ t : Fin T, active t = true → f2LinearComb (M t) v = 0).card =
      Fintype.card (Fin T → Fin m → ZMod 2) := by
    rw [show (Finset.univ.filter fun M : Fin T → Fin m → ZMod 2 ↦
        ∀ t : Fin T, active t = true → f2LinearComb (M t) v = 0) = Fintype.piFinset rowSet by
      ext M; simp [rowSet, Fintype.mem_piFinset], Fintype.card_piFinset,
      show 2 ^ (cachedBitCount active) = ∏ t : Fin T, (if active t = true then 2 else 1) by
        simp [cachedBitCount_def, Finset.prod_ite], ← Finset.prod_mul_distrib]
    simp_rw [show ∀ t : Fin T, (if active t = true then 2 else 1) * (rowSet t).card =
        Fintype.card (Fin m → ZMod 2) from fun t ↦ by
      cases hb : active t with
      | false => simp [rowSet, hb]
      | true => simpa [rowSet, hb] using card_row_orth_twice' hv, Fintype.card_pi]
  have hmul : (2 : ℝ) ^ (cachedBitCount active) *
      ((Finset.univ.filter fun M : Fin T → Fin m → ZMod 2 ↦
        ∀ t : Fin T, active t = true → f2LinearComb (M t) v = 0).card : ℝ) =
      (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ) := by exact_mod_cast hmul_nat
  have hN : (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [inv_mul_eq_div, div_eq_iff hN, ← hmul, one_div, inv_pow,
    inv_mul_cancel_left₀ (by positivity)]

private lemma card_restricted_vectors' {m : ℕ} (known : Fin m → Bool) :
    (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ cachedMsg known v = 0).card =
      2 ^ (uncachedBitCount known) := by
  let coordSet (i : Fin m) : Finset (ZMod 2) := if known i = true then {0} else Finset.univ
  rw [show (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ cachedMsg known v = 0) =
      Fintype.piFinset coordSet by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, coordSet]
    refine ⟨fun hv i ↦ ?_, fun hv ↦ funext fun i ↦ ?_⟩
    · cases hk : known i <;> [simp; simpa [hk] using congrFun hv i]
    · cases hk : known i <;> [simp [hk]; simpa [hk] using hv i], Fintype.card_piFinset]
  simp_rw [show ∀ i : Fin m, (coordSet i).card = if known i = false then 2 else 1 from fun i ↦ by
    cases hk : known i <;> simp [coordSet, hk]]
  simp [uncachedBitCount_def, Finset.prod_ite]

private lemma two_pow_mul_half_pow_le {a b d : ℕ} (h : a + d ≤ b) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_assoc, pow_add (1 / 2 : ℝ) a (d + r), ← mul_assoc, one_div, inv_pow,
    mul_inv_cancel₀ (by positivity), one_mul, pow_add]
  nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) (n := r),
    pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) d]

private abbrev Scen2Codebook (m T₂ T₃₄ : ℕ) :=
  (Fin T₂ → Fin m → ZMod 2) × (Fin T₃₄ → Fin m → ZMod 2)

/-- 3-case union bound for $\mathsf{Rx}_1$ in Scenario 2: the probability that a uniformly random
pair `(M₂, M₃₄)` fails `f2HasTrivialRestrictedKernel` on the masked combined system is at most
`3 * (1 / 2) ^ d`. -/
private lemma scen2_rx1_kernel_failure_prob_le {T₂ T₃₄ m d : ℕ}
    (s₁II : Fin T₂ → Bool) (s₁III4 : Fin T₃₄ → Bool)
    (r1 r2 e₁ : Fin m → Bool) (hcov : ∀ j, r1 j = true ∨ r2 j = true)
    (hd1 : uncachedBitCount r2 + d ≤ cachedBitCount s₁II)
    (hd2 : uncachedBitCount r1 + d ≤ cachedBitCount s₁III4)
    (hd3 : uncachedBitCount (fun j ↦ r1 j && e₁ j) + d ≤
      cachedBitCount s₁II + cachedBitCount s₁III4) :
    (Fintype.card (Scen2Codebook m T₂ T₃₄) : ℝ)⁻¹ *
      ∑ p : Scen2Codebook m T₂ T₃₄,
        (if ¬f2HasTrivialRestrictedKernel (Fin.append s₁II s₁III4)
          (Fin.append (fun u ↦ cachedMsg r1 (p.1 u)) (fun u ↦ cachedMsg r2 (p.2 u)))
          (fun j ↦ r1 j && e₁ j) then (1 : ℝ) else 0) ≤
      3 * (1 / 2 : ℝ) ^ d := by
  classical
  let knownA1 : Fin m → Bool := fun j ↦ r1 j && e₁ j
  let V := Finset.univ.filter fun v : Fin m → ZMod 2 ↦ cachedMsg knownA1 v = 0 ∧ v ≠ 0
  let B₂ (u : Fin m → ZMod 2) :=
    Finset.univ.filter fun M₂ : Fin T₂ → Fin m → ZMod 2 ↦
      ∀ t, s₁II t = true → f2LinearComb (M₂ t) u = 0
  let B₃₄ (u : Fin m → ZMod 2) :=
    Finset.univ.filter fun M₃₄ : Fin T₃₄ → Fin m → ZMod 2 ↦
      ∀ t, s₁III4 t = true → f2LinearComb (M₃₄ t) u = 0
  let B (v : Fin m → ZMod 2) := B₂ (cachedMsg r1 v) ×ˢ B₃₄ (cachedMsg r2 v)
  let prob (v : Fin m → ZMod 2) : ℝ :=
    (Fintype.card (Scen2Codebook m T₂ T₃₄) : ℝ)⁻¹ * ((B v).card : ℝ)
  have hsub : (Finset.univ.filter fun p : Scen2Codebook m T₂ T₃₄ ↦
      ¬f2HasTrivialRestrictedKernel (Fin.append s₁II s₁III4)
        (Fin.append (fun u ↦ cachedMsg r1 (p.1 u)) (fun u ↦ cachedMsg r2 (p.2 u))) knownA1) ⊆
      V.biUnion B := fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      f2HasTrivialRestrictedKernel_def] at hp
    push Not at hp; obtain ⟨v, hvk, hvr, hvnz⟩ := hp
    refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvk, hvnz⟩, ?_⟩
    simp only [B, Finset.mem_product, B₂, B₃₄, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun t ht ↦ by
        rw [f2LinearComb_cachedMsg_comm]
        simpa using hvr (Fin.castAdd T₃₄ t) (by simpa using ht),
      fun t ht ↦ by
        rw [f2LinearComb_cachedMsg_comm]
        simpa using hvr (Fin.natAdd T₂ t) (by simpa using ht)⟩
  let V₁ := V.filter fun v ↦ cachedMsg r2 v = 0
  let V₂ := V.filter fun v ↦ cachedMsg r1 v = 0
  let V₃ := V.filter fun v ↦ cachedMsg r1 v ≠ 0 ∧ cachedMsg r2 v ≠ 0
  have hVcov : V ⊆ V₁ ∪ V₂ ∪ V₃ := fun v hv ↦ by
    simp only [V₁, V₂, V₃, Finset.mem_union, Finset.mem_filter]
    by_cases h2 : cachedMsg r2 v = 0
    · exact Or.inl (Or.inl ⟨hv, h2⟩)
    · by_cases h1 : cachedMsg r1 v = 0
      · exact Or.inl (Or.inr ⟨hv, h1⟩)
      · exact Or.inr ⟨hv, h1, h2⟩
  have hBprob (v : Fin m → ZMod 2) : prob v =
      ((Fintype.card (Fin T₂ → Fin m → ZMod 2) : ℝ)⁻¹ * ((B₂ (cachedMsg r1 v)).card : ℝ)) *
      ((Fintype.card (Fin T₃₄ → Fin m → ZMod 2) : ℝ)⁻¹ * ((B₃₄ (cachedMsg r2 v)).card : ℝ)) := by
    simp only [prob, B, Finset.card_product, Fintype.card_prod, Nat.cast_mul, mul_inv]; ring
  have hprob_le1 {T : ℕ} (s : Finset (Fin T → Fin m → ZMod 2)) :
      (Fintype.card (Fin T → Fin m → ZMod 2) : ℝ)⁻¹ * (s.card : ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_one]
    exact_mod_cast s.card_le_univ
  have hcase {S : Finset (Fin m → ZMod 2)} {R : ℕ} (known : Fin m → Bool)
      (hS : ∀ v ∈ S, cachedMsg known v = 0) (hterm : ∀ v ∈ S, prob v ≤ (1 / 2 : ℝ) ^ R)
      (hd : uncachedBitCount known + d ≤ R) : ∑ v ∈ S, prob v ≤ (1 / 2 : ℝ) ^ d := by
    have hcard : S.card ≤ 2 ^ (uncachedBitCount known) := by
      rw [← card_restricted_vectors' known]
      exact Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS v hv⟩
    exact (Finset.sum_le_sum hterm).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)).trans
        (two_pow_mul_half_pow_le hd))
  have hV1 : ∑ v ∈ V₁, prob v ≤ (1 / 2 : ℝ) ^ d := hcase r2
    (fun _ hv ↦ (Finset.mem_filter.mp hv).2) (fun v hv ↦ by
      simp only [V₁, V, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hr1nz : cachedMsg r1 v ≠ 0 := fun h1 ↦ hv.1.2 (funext fun j ↦ by
        rcases hcov j with hj1 | hj2
        · simpa [hj1] using congrFun h1 j
        · simpa [hj2] using congrFun hv.2 j)
      rw [hBprob v, card_matrix_annihilator_inv_mul s₁II hr1nz]
      nlinarith [hprob_le1 (B₃₄ (cachedMsg r2 v)),
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (cachedBitCount s₁II)]) hd1
  have hV2 : ∑ v ∈ V₂, prob v ≤ (1 / 2 : ℝ) ^ d := hcase r1
    (fun _ hv ↦ (Finset.mem_filter.mp hv).2) (fun v hv ↦ by
      simp only [V₂, V, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hr2nz : cachedMsg r2 v ≠ 0 := fun h2 ↦ hv.1.2 (funext fun j ↦ by
        rcases hcov j with hj1 | hj2
        · simpa [hj1] using congrFun hv.2 j
        · simpa [hj2] using congrFun h2 j)
      rw [hBprob v, card_matrix_annihilator_inv_mul s₁III4 hr2nz]
      nlinarith [hprob_le1 (B₂ (cachedMsg r1 v)),
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (cachedBitCount s₁III4)]) hd2
  have hV3 : ∑ v ∈ V₃, prob v ≤ (1 / 2 : ℝ) ^ d := hcase knownA1
    (fun _ hv ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1) (fun v hv ↦ by
      simp only [V₃, Finset.mem_filter] at hv
      rw [hBprob v, card_matrix_annihilator_inv_mul s₁II hv.2.1,
        card_matrix_annihilator_inv_mul s₁III4 hv.2.2, ← pow_add]) hd3
  have hnn : ∀ v, 0 ≤ prob v := fun _ ↦ by dsimp [prob]; positivity
  have hunion (A C : Finset (Fin m → ZMod 2)) :
      ∑ v ∈ A ∪ C, prob v ≤ (∑ v ∈ A, prob v) + ∑ v ∈ C, prob v := by
    have := Finset.sum_union_inter (s₁ := A) (s₂ := C) (f := prob)
    linarith [Finset.sum_nonneg fun v (_ : v ∈ A ∩ C) ↦ hnn v]
  rw [Finset.sum_boole]
  have hcard_le : ((Finset.univ.filter fun p : Scen2Codebook m T₂ T₃₄ ↦
      ¬f2HasTrivialRestrictedKernel (Fin.append s₁II s₁III4)
        (Fin.append (fun u ↦ cachedMsg r1 (p.1 u)) (fun u ↦ cachedMsg r2 (p.2 u)))
        knownA1).card : ℝ) ≤ ∑ v ∈ V, ((B v).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have htot : ∑ v ∈ V, prob v ≤ (∑ v ∈ V₁, prob v) + (∑ v ∈ V₂, prob v) + (∑ v ∈ V₃, prob v) := by
    linarith only [Finset.sum_le_sum_of_subset_of_nonneg hVcov fun v _ _ ↦ hnn v,
      hunion (V₁ ∪ V₂) V₃, hunion V₁ V₂]
  exact ((mul_le_mul_of_nonneg_left hcard_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
    (Finset.mul_sum _ _ _)).trans (by linarith only [htot, hV1, hV2, hV3])

private def scen2Enc (n m T₁ T₂ T₃₄ : ℕ) (_hT : T₁ + T₂ + T₃₄ ≤ n)
    (p : Scen2Codebook m T₂ T₃₄) : DelayedCSITBlindEncoder n m m where
  encode t w₁ w₂ sp₁ sp₂ :=
    if h1 : t.1 < T₁ then
      let j := arqPrefixCount (fun ℓ ↦ sp₁ ℓ || sp₂ ℓ)
      if hj : j < m then w₁ ⟨j, hj⟩ + w₂ ⟨j, hj⟩ else 0
    else
      let s₁I := phaseIOfPrefix (by omega : T₁ ≤ t.1) sp₁
      let s₂I := phaseIOfPrefix (by omega : T₁ ≤ t.1) sp₂
      let r1 := ddMask (orState s₁I s₂I) s₁I m; let r2 := ddMask (orState s₁I s₂I) s₂I m
      if h2 : t.1 < T₁ + T₂ then f2LinearComb (p.1 ⟨t.1 - T₁, by omega⟩) (cachedMsg r1 w₂)
      else if h3 : t.1 < T₁ + T₂ + T₃₄ then
        f2LinearComb (p.2 ⟨t.1 - (T₁ + T₂), by omega⟩) (cachedMsg r2 w₁)
      else 0

private noncomputable def scen2Dec (n m T₁ T₂ T₃₄ : ℕ) (hT : T₁ + T₂ + T₃₄ ≤ n)
    (p : Scen2Codebook m T₂ T₃₄) : DelayedCSITBlockDecoder n m m where
  decode₁ y₁ s₁ s₂ w21 e₁ _ :=
    let hT₁ : 0 + T₁ ≤ n := by omega
    let r1 := rx1Mask T₁ m hT₁ s₁ s₂; let r2 := rx2Mask T₁ m hT₁ s₁ s₂
    let cHat := phaseIRecover hT₁ y₁ s₁ s₂ true
    let rhs := Fin.append (fun u : Fin T₂ ↦ y₁ ⟨T₁ + u.1, by omega⟩ + f2LinearComb (p.1 u) cHat)
      (fun u : Fin T₃₄ ↦ y₁ ⟨T₁ + T₂ + u.1, by omega⟩)
    f2SolveLinearSystem
      (Fin.append (sliceState T₁ T₂ (by omega) s₁) (sliceState (T₁ + T₂) T₃₄ (by omega) s₁))
      (Fin.append (fun u ↦ cachedMsg r1 (p.1 u)) (fun u ↦ cachedMsg r2 (p.2 u)))
      rhs (fun j ↦ r1 j && e₁ j) (cHat + w21)
  decode₂ y₂ s₁ s₂ w12 _ e₂ :=
    let hT₁ : 0 + T₁ ≤ n := by omega
    let r1 := rx1Mask T₁ m hT₁ s₁ s₂; let r2 := rx2Mask T₁ m hT₁ s₁ s₂
    let aHat := f2SolveLinearSystem (sliceState (T₁ + T₂) T₃₄ (by omega) s₂) p.2
      (fun u ↦ y₂ ⟨T₁ + T₂ + u.1, by omega⟩) (fun j ↦ !r2 j || e₂ j) (cachedMsg r2 w12)
    let bHat := phaseIRecover hT₁ y₂ s₁ s₂ false + aHat
    let uHat := f2SolveLinearSystem (sliceState T₁ T₂ (by omega) s₂) p.1
      (fun u ↦ y₂ ⟨T₁ + u.1, by omega⟩) r2 (cachedMsg r1 bHat)
    bHat + uncachedMsg r2 uHat

private lemma scen2_tx_eq {n m T₁ T₂ T₃₄ : ℕ} (hT : T₁ + T₂ + T₃₄ ≤ n)
    (p : Scen2Codebook m T₂ T₃₄) (w₁ w₂ : Fin m → ZMod 2) (g : GlobalStateCache n m m) :
    let hT₁ : 0 + T₁ ≤ n := by omega
    let sOr := orState (sliceState 0 T₁ hT₁ g.s₁) (sliceState 0 T₁ hT₁ g.s₂)
    let r1 := rx1Mask T₁ m hT₁ g.s₁ g.s₂; let r2 := rx2Mask T₁ m hT₁ g.s₁ g.s₂
    let x :=
      (scen2Enc n m T₁ T₂ T₃₄ hT p).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g
    (∀ u : Fin T₁, x ⟨u.1, by omega⟩ =
      if hk : arqStepIndex sOr u < m then w₁ ⟨arqStepIndex sOr u, hk⟩ + w₂ ⟨arqStepIndex sOr u, hk⟩
      else 0) ∧
    (∀ u : Fin T₂, x ⟨T₁ + u.1, by omega⟩ = f2LinearComb (p.1 u) (cachedMsg r1 w₂)) ∧
    (∀ u : Fin T₃₄, x ⟨T₁ + T₂ + u.1, by omega⟩ = f2LinearComb (p.2 u) (cachedMsg r2 w₁)) := by
  have hT₁ : 0 + T₁ ≤ n := by omega
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · simp only [DelayedCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
      DelayedCSITBlindEncoder.transmittedWord_apply, scen2Enc, u.2, ↓reduceDIte]
    rw [arqPrefixCount_or_eq_phaseI hT₁ g.s₁ g.s₂ u]
  · simp only [DelayedCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
      DelayedCSITBlindEncoder.transmittedWord_apply, scen2Enc,
      show ¬(T₁ + u.1 < T₁) by omega, show T₁ + u.1 < T₁ + T₂ by omega, ↓reduceDIte,
      phaseIOfPrefix_statePrefix hT₁, rx1Mask_def,
      show (⟨T₁ + u.1 - T₁, by omega⟩ : Fin T₂) = u from Fin.ext (by dsimp; omega)]
  · simp only [DelayedCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
      DelayedCSITBlindEncoder.transmittedWord_apply, scen2Enc,
      show ¬(T₁ + T₂ + u.1 < T₁) by omega, show ¬(T₁ + T₂ + u.1 < T₁ + T₂) by omega,
      show T₁ + T₂ + u.1 < T₁ + T₂ + T₃₄ by omega, ↓reduceDIte, phaseIOfPrefix_statePrefix hT₁,
      rx2Mask_def,
      show (⟨T₁ + T₂ + u.1 - (T₁ + T₂), by omega⟩ : Fin T₃₄) = u from Fin.ext (by dsimp; omega)]

private lemma scen2_estimateW1_eq {n m T₁ T₂ T₃₄ : ℕ} (hT : T₁ + T₂ + T₃₄ ≤ n)
    (p : Scen2Codebook m T₂ T₃₄) (w₁ w₂ : Fin m → ZMod 2) (g : GlobalStateCache n m m)
    (hker : f2HasTrivialRestrictedKernel
      (Fin.append (sliceState T₁ T₂ (by omega) g.s₁)
        (sliceState (T₁ + T₂) T₃₄ (by omega) g.s₁))
      (Fin.append (fun u ↦ cachedMsg (rx1Mask T₁ m (by omega) g.s₁ g.s₂) (p.1 u))
        (fun u ↦ cachedMsg (rx2Mask T₁ m (by omega) g.s₁ g.s₂) (p.2 u)))
      (fun j ↦ rx1Mask T₁ m (by omega) g.s₁ g.s₂ j && g.e₁ j)) :
    (scen2Dec n m T₁ T₂ T₃₄ hT p).estimateW1
      ((scen2Enc n m T₁ T₂ T₃₄ hT p).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g)
      w₂ g = w₁ := by
  obtain ⟨hx1, hx2, hx3⟩ := scen2_tx_eq hT p w₁ w₂ g
  have hT₁ : 0 + T₁ ≤ n := by omega
  set r1 := rx1Mask T₁ m hT₁ g.s₁ g.s₂
  set x := (scen2Enc n m T₁ T₂ T₃₄ hT p).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g
  have hcHat : phaseIRecover hT₁ (blockErasureOutput g.s₁ x) g.s₁ g.s₂ true =
      cachedMsg r1 (w₁ + w₂) := by simpa using phaseIRecover_eq_cachedMsg hT₁ hx1 true
  rw [DelayedCSITBlockDecoder.estimateW1_def]; dsimp only [scen2Dec]; rw [hcHat]
  refine f2SolveLinearSystem_eq_of_trivialKernel hker ?_ fun k hk ↦
    Fin.addCases (fun u hu ↦ ?_) (fun u hu ↦ ?_) k hk
  · change cachedMsg (fun j ↦ r1 j && g.e₁ j) (cachedMsg r1 (w₁ + w₂) + cachedMsg g.e₁ w₂) =
      cachedMsg (fun j ↦ r1 j && g.e₁ j) w₁
    ext j; rw [cachedMsg_apply, cachedMsg_apply]
    cases h1 : r1 j <;> cases h2 : g.e₁ j <;> simp [h1, h2]
  · simp only [Fin.append_left, sliceState_apply] at hu ⊢
    rw [blockErasureOutput_apply, hu, erasureSymbol_true, hx2 u,
      ← f2LinearComb_add, cachedMsg_add, add_comm (cachedMsg r1 w₂), f2VecAddCancelRight,
      f2LinearComb_cachedMsg_comm]
  · simp only [Fin.append_right, sliceState_apply] at hu ⊢
    rw [blockErasureOutput_apply, hu, erasureSymbol_true, hx3 u, f2LinearComb_cachedMsg_comm]

private lemma scen2_estimateW2_eq {n m T₁ T₂ T₃₄ : ℕ} (hT : T₁ + T₂ + T₃₄ ≤ n)
    (p : Scen2Codebook m T₂ T₃₄) (w₁ w₂ : Fin m → ZMod 2) (g : GlobalStateCache n m m)
    (hm : m ≤ cachedBitCount (orState (sliceState 0 T₁ (by omega) g.s₁)
      (sliceState 0 T₁ (by omega) g.s₂)))
    (hker1 : f2HasTrivialRestrictedKernel (sliceState (T₁ + T₂) T₃₄ (by omega) g.s₂) p.2
      (fun j ↦ !rx2Mask T₁ m (by omega) g.s₁ g.s₂ j || g.e₂ j))
    (hker2 : f2HasTrivialRestrictedKernel (sliceState T₁ T₂ (by omega) g.s₂) p.1
      (rx2Mask T₁ m (by omega) g.s₁ g.s₂)) :
    (scen2Dec n m T₁ T₂ T₃₄ hT p).estimateW2
      ((scen2Enc n m T₁ T₂ T₃₄ hT p).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g)
      w₁ g = w₂ := by
  obtain ⟨hx1, hx2, hx3⟩ := scen2_tx_eq hT p w₁ w₂ g
  have hT₁ : 0 + T₁ ≤ n := by omega
  set r1 := rx1Mask T₁ m hT₁ g.s₁ g.s₂; set r2 := rx2Mask T₁ m hT₁ g.s₁ g.s₂
  set x := (scen2Enc n m T₁ T₂ T₃₄ hT p).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g
  rw [DelayedCSITBlockDecoder.estimateW2_def]; dsimp only [scen2Dec]
  have haHat := f2SolveLinearSystem_eq_of_trivialKernel
    (rhs := fun u : Fin T₃₄ ↦ blockErasureOutput g.s₂ x ⟨T₁ + T₂ + u.1, by omega⟩)
    hker1 (cachedMsg_known_mask_eq r2 g.e₂ w₁) fun u hu ↦ by
      rw [sliceState_apply] at hu
      rw [blockErasureOutput_apply, hu, erasureSymbol_true, hx3 u]
  have hbHat : phaseIRecover hT₁ (blockErasureOutput g.s₂ x) g.s₁ g.s₂ false + cachedMsg r2 w₁ =
      cachedMsg r2 w₂ := by
    have hrec := phaseIRecover_eq_cachedMsg hT₁ hx1 false
    simp only [Bool.false_eq_true, ↓reduceIte] at hrec
    rw [hrec, cachedMsg_add, add_comm (cachedMsg r2 w₁), f2VecAddCancelRight]
  rw [haHat, hbHat]
  have huHat := f2SolveLinearSystem_eq_of_trivialKernel
    (rhs := fun u : Fin T₂ ↦ blockErasureOutput g.s₂ x ⟨T₁ + u.1, by omega⟩)
    hker2 (cachedMsg_cachedMsg_id r2 r1 w₂) fun u hu ↦ by
      rw [sliceState_apply] at hu
      rw [blockErasureOutput_apply, hu, erasureSymbol_true, hx2 u]
  rw [huHat]; exact cachedMsg_add_uncachedMsg_of_cov (fun j ↦ (rxMask_cov hm j).symm) w₂

private lemma uncachedBitCount_and {m : ℕ} (r e : Fin m → Bool) :
    uncachedBitCount (fun j ↦ r j && e j) = uncachedOnMask r e + uncachedBitCount r := by
  simp only [uncachedBitCount_def, uncachedOnMask_def, Finset.card_filter,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by cases r j <;> cases e j <;> simp

private lemma scen2_ensemble_error_le {n m T₁ T₂ T₃₄ d : ℕ} (hT : T₁ + T₂ + T₃₄ ≤ n)
    (w₁ w₂ : Fin m → ZMod 2) (g : GlobalStateCache n m m)
    (hm : m ≤ cachedBitCount (orState (sliceState 0 T₁ (by omega) g.s₁)
      (sliceState 0 T₁ (by omega) g.s₂)))
    (hd1A : uncachedBitCount (rx2Mask T₁ m (by omega) g.s₁ g.s₂) + d ≤
      cachedBitCount (sliceState T₁ T₂ (by omega) g.s₁))
    (hd1B : uncachedBitCount (rx1Mask T₁ m (by omega) g.s₁ g.s₂) + d ≤
      cachedBitCount (sliceState (T₁ + T₂) T₃₄ (by omega) g.s₁))
    (hd1C : uncachedOnMask (rx1Mask T₁ m (by omega) g.s₁ g.s₂) g.e₁ +
      uncachedBitCount (rx1Mask T₁ m (by omega) g.s₁ g.s₂) + d ≤
      cachedBitCount (sliceState T₁ T₂ (by omega) g.s₁) +
        cachedBitCount (sliceState (T₁ + T₂) T₃₄ (by omega) g.s₁))
    (hd2A : uncachedOnMask (rx2Mask T₁ m (by omega) g.s₁ g.s₂) g.e₂ + d ≤
      cachedBitCount (sliceState (T₁ + T₂) T₃₄ (by omega) g.s₂))
    (hd2B : uncachedBitCount (rx2Mask T₁ m (by omega) g.s₁ g.s₂) + d ≤
      cachedBitCount (sliceState T₁ T₂ (by omega) g.s₂)) :
    (Fintype.card (Scen2Codebook m T₂ T₃₄) : ℝ)⁻¹ *
      ∑ p : Scen2Codebook m T₂ T₃₄,
        (rx1ErrorIndicator (scen2Enc n m T₁ T₂ T₃₄ hT p).toDelayedCSITNonBlindEncoder
            (scen2Dec n m T₁ T₂ T₃₄ hT p) w₁ w₂ g +
          rx2ErrorIndicator (scen2Enc n m T₁ T₂ T₃₄ hT p).toDelayedCSITNonBlindEncoder
            (scen2Dec n m T₁ T₂ T₃₄ hT p) w₁ w₂ g) ≤ 5 * (1 / 2 : ℝ) ^ d := by
  classical
  let avg (F : Scen2Codebook m T₂ T₃₄ → ℝ) : ℝ :=
    (Fintype.card (Scen2Codebook m T₂ T₃₄) : ℝ)⁻¹ * ∑ p, F p
  let r1 := rx1Mask T₁ m (by omega) g.s₁ g.s₂; let r2 := rx2Mask T₁ m (by omega) g.s₁ g.s₂
  let f1 (p : Scen2Codebook m T₂ T₃₄) : ℝ :=
    if ¬f2HasTrivialRestrictedKernel (Fin.append (sliceState T₁ T₂ (by omega) g.s₁)
      (sliceState (T₁ + T₂) T₃₄ (by omega) g.s₁))
      (Fin.append (fun u ↦ cachedMsg r1 (p.1 u)) (fun u ↦ cachedMsg r2 (p.2 u)))
      (fun j ↦ r1 j && g.e₁ j) then 1 else 0
  let f2A (M₃₄ : Fin T₃₄ → Fin m → ZMod 2) : ℝ :=
    if ¬f2HasTrivialRestrictedKernel (sliceState (T₁ + T₂) T₃₄ (by omega) g.s₂) M₃₄
      (fun j ↦ !r2 j || g.e₂ j) then 1 else 0
  let f2B (M₂ : Fin T₂ → Fin m → ZMod 2) : ℝ :=
    if ¬f2HasTrivialRestrictedKernel (sliceState T₁ T₂ (by omega) g.s₂) M₂ r2 then 1 else 0
  have hsum : avg (fun p ↦
        rx1ErrorIndicator (scen2Enc n m T₁ T₂ T₃₄ hT p).toDelayedCSITNonBlindEncoder
            (scen2Dec n m T₁ T₂ T₃₄ hT p) w₁ w₂ g +
          rx2ErrorIndicator (scen2Enc n m T₁ T₂ T₃₄ hT p).toDelayedCSITNonBlindEncoder
            (scen2Dec n m T₁ T₂ T₃₄ hT p) w₁ w₂ g) ≤
      avg f1 + avg (fun p ↦ f2A p.2) + avg (fun p ↦ f2B p.1) :=
    (show _ ≤ avg (fun p ↦ f1 p + f2A p.2 + f2B p.1) from
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
        (add_le_add
          (le_boole_of_imp (rx1ErrorIndicator_le_one ..) fun h1 ↦
            rx1ErrorIndicator_eq_zero_of_estimateW1 _ _ _ _ _ (scen2_estimateW1_eq hT p w₁ w₂ g h1))
          (le_boole₂_of_imp (rx2ErrorIndicator_le_one ..) fun h1 h2 ↦
            rx2ErrorIndicator_eq_zero_of_estimateW2 _ _ _ _ _
              (scen2_estimateW2_eq hT p w₁ w₂ g hm h1 h2))).trans_eq
          (by ring)) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
      (by dsimp only [avg]; simp only [Finset.sum_add_distrib, mul_add])
  have h1 : avg f1 ≤ 3 * (1 / 2 : ℝ) ^ d :=
    scen2_rx1_kernel_failure_prob_le _ _ r1 r2 g.e₁ (rxMask_cov hm) hd1A hd1B
      (by rwa [uncachedBitCount_and])
  have h2A : avg (fun p ↦ f2A p.2) ≤ (1 / 2 : ℝ) ^ d := by
    dsimp only [avg]; rw [univ_avg_prod_snd' f2A]
    exact avg_not_trivialKernel_le_pow _ _ (by rwa [uncachedBitCount_not_or])
  have h2B : avg (fun p ↦ f2B p.1) ≤ (1 / 2 : ℝ) ^ d := by
    dsimp only [avg]; rw [univ_avg_prod_fst' f2B]; exact avg_not_trivialKernel_le_pow _ r2 hd2B
  exact hsum.trans (by linarith only [h1, h2A, h2B])

private lemma isAchievableDelayedCSITBlind_scen2 {δ ε τ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδε : δ < ε) (hε1 : ε ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    IsAchievableDelayedCSITBlind δ δ ε ε hδ0.le hδ1.le hδ0.le hδ1.le (hδ0.trans hδε).le hε1
      (hδ0.trans hδε).le hε1
      ((1 - τ) * ((1 - δ ^ 2) / (1 + δ + ε)), (1 - τ) * ((1 - δ ^ 2) / (1 + δ + ε))) := by
  have hε0 : 0 < ε := hδ0.trans hδε
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h1δ2 : 0 < 1 - δ ^ 2 := by nlinarith
  set r := (1 - τ) * ((1 - δ ^ 2) / (1 + δ + ε))
  set α₁ := r / (1 - δ ^ 2) + τ / 10
  set α₂ := δ * r / (1 - δ ^ 2) + 4 * τ / 10
  set α₃₄ := ε * r / (1 - δ ^ 2) + 5 * τ / 10
  set γ := (τ / 10) * (1 - δ ^ 2) / 10
  have hparams : 0 ≤ r ∧ r ≤ 1 ∧ 0 < γ ∧ 10 * γ ≤ (τ / 5) * (1 - δ) ∧
      α₁ * (1 - δ ^ 2) = r + 10 * γ ∧ (1 + δ + ε) * r / (1 - δ ^ 2) = 1 - τ :=
    ddSym_param_facts hδ0 hδ1 hε0 hτ0 hτ1
  obtain ⟨hr0, hr1, hγ, hγ_d, hgap1, hr_mul⟩ := hparams
  have hγ_ub : γ ≤ (τ / 50) * (1 - δ) := by linarith only [hγ_d]
  have hα_sum : α₁ + α₂ + α₃₄ = 1 := by
    dsimp [α₁, α₂, α₃₄]; linarith [hr_mul, show r / (1 - δ ^ 2) + δ * r / (1 - δ ^ 2) +
      ε * r / (1 - δ ^ 2) = (1 + δ + ε) * r / (1 - δ ^ 2) by ring]
  have hgap2 : (2 + 2) * γ ≤ (α₂ - δ * α₁) * (1 - δ) := by
    rw [show α₂ - δ * α₁ = (4 - δ) * (τ / 10) by dsimp [α₁, α₂]; ring]; nlinarith
  have hgap34e : (3 + 2) * γ ≤ (α₃₄ - ε * α₁) * (1 - δ) := by
    rw [show α₃₄ - ε * α₁ = (5 - ε) * (τ / 10) by dsimp [α₁, α₃₄]; ring]; nlinarith
  have hgap34d : (2 + 2) * γ ≤ (α₃₄ - δ * α₁) * (1 - δ) := by
    rw [show α₃₄ - δ * α₁ = (5 - δ) * (τ / 10) + (ε - δ) * r / (1 - δ ^ 2) by
      dsimp [α₁, α₃₄]; ring]
    have hrem : 0 ≤ (ε - δ) * r / (1 - δ ^ 2) := div_nonneg (mul_nonneg (by linarith) hr0) h1δ2.le
    nlinarith
  have hgap234 : (4 + 4) * γ ≤ (α₂ + α₃₄ - (ε + δ) * α₁) * (1 - δ) := by
    rw [show α₂ + α₃₄ - (ε + δ) * α₁ = (9 - (ε + δ)) * (τ / 10) by dsimp [α₁, α₂, α₃₄]; ring]
    nlinarith
  refine isAchievableDelayedCSITBlind_of_eventually_bound hδ0.le hδ1.le hε0.le hε1 hr0 hγ
    (N₀ := Nat.ceil (1 / γ) + 1) (C₁ := 5) (C₂ := 22) fun n hn ↦ ?_
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hγn : 1 ≤ γ * (n : ℝ) := one_le_mul_of_ceil_lt hγ hn
  set m := Nat.floor (r * (n : ℝ))
  set d := Nat.floor (γ * (n : ℝ))
  set T₁ := Nat.floor (α₁ * (n : ℝ))
  set T₂ := Nat.floor (α₂ * (n : ℝ))
  set T₃₄ := Nat.floor (α₃₄ * (n : ℝ))
  have hm_n : m ≤ n := Nat.floor_le_of_le (by nlinarith)
  have hm_le : (m : ℝ) ≤ r * (n : ℝ) := Nat.floor_le (mul_nonneg hr0 hn_pos.le)
  have hd_le : (d : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (mul_nonneg hγ.le hn_pos.le)
  have hT1_le : (T₁ : ℝ) ≤ α₁ * (n : ℝ) := Nat.floor_le (by positivity)
  have hT1_ge : α₁ * (n : ℝ) - 1 ≤ (T₁ : ℝ) := (Nat.sub_one_lt_floor _).le
  have hT2_ge : α₂ * (n : ℝ) - 1 ≤ (T₂ : ℝ) := (Nat.sub_one_lt_floor _).le
  have hT34_ge : α₃₄ * (n : ℝ) - 1 ≤ (T₃₄ : ℝ) := (Nat.sub_one_lt_floor _).le
  have hT : T₁ + T₂ + T₃₄ ≤ n := by
    have hT2_le : (T₂ : ℝ) ≤ α₂ * (n : ℝ) := Nat.floor_le (by positivity)
    have hT34_le : (T₃₄ : ℝ) ≤ α₃₄ * (n : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast (by linarith only [hT1_le, hT2_le, hT34_le,
      show (α₁ + α₂ + α₃₄) * (n : ℝ) = (n : ℝ) by rw [hα_sum, one_mul]] :
      (T₁ : ℝ) + (T₂ : ℝ) + (T₃₄ : ℝ) ≤ (n : ℝ))
  have hT₁n : 0 + T₁ ≤ n := by omega
  have hT₂n : T₁ + T₂ ≤ n := by omega
  have hT₃₄n : (T₁ + T₂) + T₃₄ ≤ n := by omega
  have h1gap : (m : ℝ) ≤ (T₁ : ℝ) * (1 - δ ^ 2) - γ * (n : ℝ) :=
    floor_phaseI_m_gap hδ0.le hδ1.le hγn hm_le hT1_ge hgap1
  have h2dgap : δ * ((T₁ : ℝ) * (1 - δ)) + 2 * γ * (n : ℝ) ≤ (T₂ : ℝ) * (1 - δ) - γ * (n : ℝ) :=
    floor_slice_gap₁ hδ0.le hδ1.le hδ0.le hγn hT1_le hT2_ge hgap2
  have h34dgap : δ * ((T₁ : ℝ) * (1 - δ)) + 2 * γ * (n : ℝ) ≤
      (T₃₄ : ℝ) * (1 - δ) - γ * (n : ℝ) :=
    floor_slice_gap₁ hδ0.le hδ1.le hδ0.le hγn hT1_le hT34_ge hgap34d
  have h34egap : ε * ((T₁ : ℝ) * (1 - δ)) + 3 * γ * (n : ℝ) ≤
      (T₃₄ : ℝ) * (1 - δ) - γ * (n : ℝ) :=
    floor_slice_gap₁ hδ0.le hδ1.le hε0.le hγn hT1_le hT34_ge hgap34e
  have h234gap : (ε + δ) * ((T₁ : ℝ) * (1 - δ)) + 4 * γ * (n : ℝ) ≤
      ((T₂ : ℝ) * (1 - δ) - γ * (n : ℝ)) + ((T₃₄ : ℝ) * (1 - δ) - γ * (n : ℝ)) :=
    floor_slice_gap₂ hδ0.le hδ1.le (add_nonneg hε0.le hδ0.le) hγn hT1_le hT2_ge hT34_ge hgap234
  obtain ⟨p, hp⟩ := exists_code_of_typical_ensemble_bound
    (fun p : Scen2Codebook m T₂ T₃₄ ↦ (scen2Enc n m T₁ T₂ T₃₄ hT p).toDelayedCSITNonBlindEncoder)
    (fun p ↦ scen2Dec n m T₁ T₂ T₃₄ hT p)
    δ δ ε ε hδ0.le hδ1.le hδ0.le hδ1.le hε0.le hε1 hε0.le hε1
    (fun g ↦ phaseIGood hT₁n δ ε γ g ∧ sliceGood T₁ T₂ hT₂n δ γ g ∧
      sliceGood (T₁ + T₂) T₃₄ hT₃₄n δ γ g)
    (ε_code := 5 * (1 / 2 : ℝ) ^ d)
    (ε_bad := 11 * ((1 / (4 * γ ^ 2)) / (n : ℝ))) (by positivity)
    (fun w₁ w₂ g ⟨hgI, hII, hIII4⟩ ↦ by
      obtain ⟨h1II, h2II⟩ := (sliceGood_iff _ _ _ _ _ _).mp hII
      obtain ⟨h1III4, h2III4⟩ := (sliceGood_iff _ _ _ _ _ _).mp hIII4
      obtain ⟨hm_or, he1, he2, hu1, hu2⟩ := phaseIGood_bounds hε0.le hε1 hγ.le h1gap hgI
      have hmul : (T₁ : ℝ) * (δ * (1 - δ)) = δ * ((T₁ : ℝ) * (1 - δ)) := by ring
      rw [hmul] at hu1 hu2
      refine scen2_ensemble_error_le hT w₁ w₂ g hm_or ?_ ?_ ?_ ?_ ?_
      · exact nat_add_le_of_gap₁ hu2 hd_le h2dgap (by ring) h1II
      · exact nat_add_le_of_gap₁ hu1 hd_le h34dgap (by ring) h1III4
      · exact nat_add3_le_of_gap₂ he1 hu1 hd_le h234gap (by ring) (by ring) h1II h1III4
      · exact nat_add_le_of_gap₁ he2 hd_le h34egap (by ring) h2III4
      · exact nat_add_le_of_gap₁ hu2 hd_le h2dgap (by ring) h2II)
    (by
      have hw : ∀ g : GlobalStateCache n m m,
          0 ≤ (globalStateCachePMF n m m δ δ ε ε hδ0.le hδ1.le hδ0.le hδ1.le
            hε0.le hε1 hε0.le hε1 g).toReal := fun _ ↦ ENNReal.toReal_nonneg
      exact (sum_ite_not_and_le _ hw (phaseIGood_tail_le hT₁n hδ0.le hδ1.le hε0.le hε1 hm_n hn1 hγ)
        (sum_ite_not_and_le _ hw
          (tail_slice_both_cached_lower (m := m) hδ0.le hδ1.le hε0.le hε1 hT₂n hn1 hγ)
          (tail_slice_both_cached_lower (m := m) hδ0.le hδ1.le hε0.le hε1 hT₃₄n hn1 hγ))).trans
        (by linarith only []))
  exact ⟨scen2Enc n m T₁ T₂ T₃₄ hT p, scen2Dec n m T₁ T₂ T₃₄ hT p,
    by rw [ddErrBound_def]; linarith only [hp.1],
    by rw [ddErrBound_def]; linarith only [hp.2]⟩

end Scenario2

/-! ### 3. Theorem 2, Case A: Symmetric blind DD operational achievability -/

section Theorem2CaseA

/-- **Symmetric corner achievability (Section VI)**: for all
$\delta \in [0, 1)$ and $\epsilon \in [0, 1]$, the symmetric corner point
$\bigl(\frac{1-\delta^2}{1+\delta+\epsilon}, \frac{1-\delta^2}{1+\delta+\epsilon}\bigr)$ belongs
to `operationalCapacityDelayedCSITBlind δ δ ε ε`. -/
theorem symmetricDelayedCorner_mem_operationalCapacityDelayedCSITBlind
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    symmetricDelayedCorner δ ε ∈
      operationalCapacityDelayedCSITBlind δ δ ε ε hδ0 hδ1.le hδ0 hδ1.le hε0 hε1 hε0 hε1 := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · refine operationalCapacityNoCSITBlind_subset_delayedCSITBlind 0 0 ε ε
      le_rfl zero_le_one le_rfl zero_le_one hε0 hε1 hε0 hε1 ?_
    have hden : 0 < 1 + ε := by linarith
    refine mem_operationalCapacityNoCSITBlind_of_linear_bounds le_rfl zero_lt_one le_rfl
      zero_lt_one hε0 hε1 hε0 hε1 ?_ ?_ ?_ ?_ <;>
      simp only [symmetricDelayedCorner_def, sq, mul_zero, sub_zero, add_zero]
    · positivity
    · positivity
    · have : 1 / (1 + ε) + ε * (1 / (1 + ε)) = 1 := by field_simp [hden.ne']
      linarith
    · have : ε * (1 / (1 + ε)) + 1 / (1 + ε) = 1 := by field_simp [hden.ne']; ring
      linarith
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · refine operationalCapacityNoCSITBlind_subset_delayedCSITBlind δ δ 0 0
      hδ_pos.le hδ1.le hδ_pos.le hδ1.le le_rfl zero_le_one le_rfl zero_le_one ?_
    have hden : (1 + δ : ℝ) ≠ 0 := by linarith
    have hval : (1 - δ ^ 2) / (1 + δ) = 1 - δ := by field_simp [hden]; ring
    refine mem_operationalCapacityNoCSITBlind_of_linear_bounds hδ_pos.le hδ1 hδ_pos.le hδ1
      le_rfl zero_le_one le_rfl zero_le_one ?_ ?_ ?_ ?_ <;>
      simp only [symmetricDelayedCorner_def, zero_mul, add_zero, zero_add, hval] <;> linarith
  rw [operationalCapacityDelayedCSITBlind_def]
  refine mem_closure_of_scale_one_sub_mem fun τ hτ0 hτ1 ↦ ?_
  rw [symmetricDelayedCorner_def]
  rcases le_or_gt ε δ with hεδ | hδε
  · exact isAchievableDelayedCSITBlind_scen1 hδ_pos hδ1 hε_pos hεδ hτ0 hτ1
  · exact isAchievableDelayedCSITBlind_scen2 hδ_pos hδ1 hδε hε1 hτ0 hτ1

/-- **Theorem 2, Case A operational achievability**: in
the symmetric setting $\delta_1 = \delta_2 = \delta \in [0, 1)$ and
$\epsilon_1 = \epsilon_2 = \epsilon \in [0, 1]$, the entire delayed-CSIT outer region
`delayedCSITOuterRegion δ δ ε ε` is operationally achievable blindly. -/
theorem delayedCSITOuterRegion_subset_operationalCapacityDelayedCSITBlind
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    delayedCSITOuterRegion δ δ ε ε ⊆
      operationalCapacityDelayedCSITBlind δ δ ε ε hδ0 hδ1.le hδ0 hδ1.le hε0 hε1 hε0 hε1 := by
  have hsub := operationalCapacityNoCSITBlind_subset_delayedCSITBlind δ δ ε ε
    hδ0 hδ1.le hδ0 hδ1.le hε0 hε1 hε0 hε1
  refine delayedCSITOuterRegion_subset_of_convex
    (convex_operationalCapacityDelayedCSITBlind δ δ ε ε hδ0 hδ1.le hδ0 hδ1.le hε0 hε1 hε0 hε1)
    hδ0 hδ1 hδ0 hδ1 hε0 hε1 hε0 hε1
    (hsub (zero_mem_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _))
    (hsub (bec_rx1_corner_mem_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _))
    (hsub (bec_rx2_corner_mem_operationalCapacityNoCSITBlind _ _ _ _ _ _ _ _ _ _ _ _))
    fun hprod ↦ ?_
  have hden2 : 1 + δ - ε ≠ 0 := by
    intro h0
    have hεeq : ε = 1 + δ := by linarith
    have hb1 : betaDelayed1 δ δ ε = 1 := by
      rw [betaDelayed1_def, hεeq]
      have : 1 - δ * δ = (1 - δ) * (1 + δ) := by ring
      rw [this]; field_simp [sub_ne_zero.mpr hδ1.ne', (by linarith : 1 + δ ≠ 0)]
    have hb2 : betaDelayed2 δ δ ε = 1 := by rw [← betaDelayed1_swap, hb1]
    rw [hb1, hb2, mul_one] at hprod; exact lt_irrefl 1 hprod
  rw [delayedCSITCorner_self hδ1.ne (by linarith) (by linarith) hden2]
  exact symmetricDelayedCorner_mem_operationalCapacityDelayedCSITBlind hδ0 hδ1 hε0 hε1

end Theorem2CaseA

end Papers.arxiv_2105_00323

end
