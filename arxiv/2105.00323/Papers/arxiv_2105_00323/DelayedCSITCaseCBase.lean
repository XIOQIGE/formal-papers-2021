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

public import Papers.arxiv_2105_00323.DelayedCSITCaseB

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sided Delayed-CSIT (DN) Case C Four-Phase Protocol and Ensemble Error Bound

This module defines the four-phase one-sided delayed-CSIT (DN) non-blind protocol of Section VII
Case C ($\epsilon_1 > 0$) of Alireza Vahid, Shih-Chun Lin, I-Hsiang Wang, and Yi-Chun Lai,
*"Content Delivery over Broadcast Erasure Channels with Distributed Random Cache"*
(`arXiv:2105.00323v1`), together with exact decoding proofs and the five-matrix ensemble error
bound:

1. **Four-phase contiguous embeddings and causal prefix extractors**: `caseCPhaseIEmb`,
   `caseCPhaseIIEmb`, `caseCPhaseIIIEmb`, `caseCPhaseIVEmb`, `caseCFalseEmb`,
   `caseCCausalPhaseIS1`, `caseCCausalPhaseIIS1`, and `caseCCausalPhaseIVPrefixCount`.
2. **Protocol definitions**: `dnCaseCSuperVec`, `CaseCCodebook`, `dnCaseCEnc`, and `dnCaseCDec`.
3. **Exact recovery and ensemble bound**: `dnCaseC_estimateW1_eq`, `dnCaseC_estimateW2_eq`, and
   `dnCaseC_ensemble_error_le`.

## Source correspondence

In `Hetro_BIC.tex` (`\label{Section:Section:Achievability_BIC_DN}`,
lines 52–133).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators

/-! ### 1. Four-Phase Contiguous Embeddings and Causal Prefix Extractors -/

section CaseCEmbeddings

/-- Contiguous Phase I coordinate embedding `Fin T₁ ↪ Fin n`. -/
def caseCPhaseIEmb {T₁ T₂ T₃ T₄ n : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n) : Fin T₁ ↪ Fin n :=
  ⟨fun u ↦ ⟨u.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

@[simp, grind =]
theorem caseCPhaseIEmb_apply {T₁ T₂ T₃ T₄ n : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n) (u : Fin T₁) :
    (caseCPhaseIEmb hT u).1 = u.1 := by rfl

/-- Contiguous Phase II coordinate embedding `Fin T₂ ↪ Fin n`. -/
def caseCPhaseIIEmb {T₁ T₂ T₃ T₄ n : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n) : Fin T₂ ↪ Fin n :=
  ⟨fun u ↦ ⟨T₁ + u.1, by omega⟩, fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩

@[simp, grind =]
theorem caseCPhaseIIEmb_apply {T₁ T₂ T₃ T₄ n : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n) (u : Fin T₂) :
    (caseCPhaseIIEmb hT u).1 = T₁ + u.1 := by rfl

/-- Contiguous Phase III coordinate embedding `Fin T₃ ↪ Fin n`. -/
def caseCPhaseIIIEmb {T₁ T₂ T₃ T₄ n : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n) : Fin T₃ ↪ Fin n :=
  ⟨fun u ↦ ⟨T₁ + T₂ + u.1, by omega⟩, fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩

@[simp, grind =]
theorem caseCPhaseIIIEmb_apply {T₁ T₂ T₃ T₄ n : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n) (u : Fin T₃) :
    (caseCPhaseIIIEmb hT u).1 = T₁ + T₂ + u.1 := by rfl

/-- Contiguous Phase IV coordinate embedding `Fin T₄ ↪ Fin n`. -/
def caseCPhaseIVEmb {T₁ T₂ T₃ T₄ n : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n) : Fin T₄ ↪ Fin n :=
  ⟨fun u ↦ ⟨T₁ + T₂ + T₃ + u.1, by omega⟩, fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩

@[simp, grind =]
theorem caseCPhaseIVEmb_apply {T₁ T₂ T₃ T₄ n : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n) (u : Fin T₄) :
    (caseCPhaseIVEmb hT u).1 = T₁ + T₂ + T₃ + u.1 := by rfl

theorem caseCPhaseIEmb_ne_IV {T₁ T₂ T₃ T₄ n : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (u₁ : Fin T₁) (u₄ : Fin T₄) :
    caseCPhaseIEmb hT u₁ ≠ caseCPhaseIVEmb hT u₄ := by
  intro h
  have := congrArg Fin.val h
  simp only [caseCPhaseIEmb_apply, caseCPhaseIVEmb_apply] at this
  omega

/-- Monotone embedding of the Phase I slots where `s₁₁ u₁ = false` (`uncachedBitCount s₁₁`
indices). -/
noncomputable def caseCFalseEmb {T₁ : ℕ} (s₁₁ : Fin T₁ → Bool) :
    Fin (uncachedBitCount s₁₁) ↪ Fin T₁ :=
  ((Finset.univ.filter fun u₁ : Fin T₁ ↦ s₁₁ u₁ = false).orderEmbOfFin
    (uncachedBitCount_def s₁₁).symm).toEmbedding

lemma caseCFalseEmb_false {T₁ : ℕ} (s₁₁ : Fin T₁ → Bool) (j : Fin (uncachedBitCount s₁₁)) :
    s₁₁ (caseCFalseEmb s₁₁ j) = false := by
  have hm := Finset.orderEmbOfFin_mem
    (Finset.univ.filter fun u₁ : Fin T₁ ↦ s₁₁ u₁ = false) (uncachedBitCount_def s₁₁).symm j
  exact (Finset.mem_filter.mp hm).2

lemma exists_caseCFalseEmb_eq {T₁ : ℕ} (s₁₁ : Fin T₁ → Bool) {u₁ : Fin T₁}
    (hu : s₁₁ u₁ = false) :
    ∃ j : Fin (uncachedBitCount s₁₁), caseCFalseEmb s₁₁ j = u₁ := by
  have hr := Finset.range_orderEmbOfFin
    (Finset.univ.filter fun v : Fin T₁ ↦ s₁₁ v = false) (uncachedBitCount_def s₁₁).symm
  have hmem : u₁ ∈ Set.range ⇑(caseCFalseEmb s₁₁) := by
    change u₁ ∈ Set.range ⇑((Finset.univ.filter fun v : Fin T₁ ↦ s₁₁ v = false).orderEmbOfFin
      (uncachedBitCount_def s₁₁).symm)
    rw [hr]
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
  exact hmem

/-- Causal extraction of Phase I channel state `s₁₁` from `sp₁` at slots `t` with `T₁ ≤ t.1`. -/
def caseCCausalPhaseIS1 {n T₁ : ℕ} {t : Fin n} (ht : T₁ ≤ t.1)
    (sp₁ : {ℓ : Fin n // ℓ < t} → Bool) : Fin T₁ → Bool :=
  fun u₁ ↦ sp₁ ⟨⟨u₁.1, by omega⟩, by simp [Fin.lt_def]; omega⟩

private lemma caseCCausalPhaseIS1_statePrefix {n T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (s₁ : Fin n → Bool) {t : Fin n} (ht : T₁ ≤ t.1) :
    caseCCausalPhaseIS1 ht (statePrefix s₁ t) = fun u₁ : Fin T₁ ↦ s₁ (caseCPhaseIEmb hT u₁) := by
  ext u₁
  simp only [caseCCausalPhaseIS1, statePrefix_apply]
  congr 1

/-- Causal extraction of Phase II channel state `s₁₂` from `sp₁` at slots `t` with
`T₁ + T₂ ≤ t.1`. -/
def caseCCausalPhaseIIS1 {n T₁ T₂ : ℕ} {t : Fin n} (ht : T₁ + T₂ ≤ t.1)
    (sp₁ : {ℓ : Fin n // ℓ < t} → Bool) : Fin T₂ → Bool :=
  fun u₂ ↦ sp₁ ⟨⟨T₁ + u₂.1, by omega⟩, by simp [Fin.lt_def]; omega⟩

private lemma caseCCausalPhaseIIS1_statePrefix {n T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (s₁ : Fin n → Bool) {t : Fin n} (ht : T₁ + T₂ ≤ t.1) :
    caseCCausalPhaseIIS1 ht (statePrefix s₁ t) =
      fun u₂ : Fin T₂ ↦ s₁ (caseCPhaseIIEmb hT u₂) := by
  ext u₂
  simp only [caseCCausalPhaseIIS1, statePrefix_apply]
  congr 1

/-- Causal Phase IV ARQ pointer count extracted from `sp₁` at slots `t` with
`T₁ + T₂ + T₃ ≤ t.1`. -/
def caseCCausalPhaseIVPrefixCount {n : ℕ} (T₁ T₂ T₃ : ℕ) {t : Fin n}
    (ht : T₁ + T₂ + T₃ ≤ t.1) (sp₁ : {ℓ : Fin n // ℓ < t} → Bool) : ℕ :=
  (Finset.univ.filter fun τ : Fin (t.1 - (T₁ + T₂ + T₃)) ↦
    sp₁ ⟨⟨T₁ + T₂ + T₃ + τ.1, by omega⟩, by simp [Fin.lt_def]; omega⟩ = true).card

private lemma caseCCausalPhaseIVPrefixCount_statePrefix {n T₁ T₂ T₃ T₄ : ℕ}
    (hT : T₁ + T₂ + T₃ + T₄ ≤ n) (s₁ : Fin n → Bool) (u₄ : Fin T₄) :
    caseCCausalPhaseIVPrefixCount T₁ T₂ T₃
        (by simp [caseCPhaseIVEmb_apply] : T₁ + T₂ + T₃ ≤ (caseCPhaseIVEmb hT u₄).1)
        (statePrefix s₁ (caseCPhaseIVEmb hT u₄)) =
      arqStepIndex (fun v : Fin T₄ ↦ s₁ (caseCPhaseIVEmb hT v)) u₄ := by
  rw [caseCCausalPhaseIVPrefixCount, arqStepIndex_def]
  refine Finset.card_bij
    (fun τ _ ↦ ⟨τ.1, by
      have hτ := τ.2
      simp only [caseCPhaseIVEmb_apply] at hτ
      omega⟩)
    (fun τ hτ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, statePrefix_apply] at hτ ⊢
      have hτlt := τ.2
      simp only [caseCPhaseIVEmb_apply] at hτlt
      exact ⟨Fin.lt_def.mpr (by dsimp; omega), hτ⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hvlt : v.1 < (caseCPhaseIVEmb hT u₄).1 - (T₁ + T₂ + T₃) := by
        simp only [caseCPhaseIVEmb_apply]
        have := Fin.lt_def.mp hv.1
        omega
      refine ⟨⟨v.1, hvlt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, statePrefix_apply]
      exact hv.2)

end CaseCEmbeddings

/-! ### 2. Case C Protocol, Exact Recovery, and Ensemble Bound -/

section CaseCProtocol

/-- Super-message vector in Case C (`Hetro_BIC.tex` lines 78–83): concatenation of the Phase II
$\mathsf{Rx}_1$-received linear combinations `erasureSymbol (s₁₂ u₂) (f2LinearComb (H₂ u₂) w₂u)`
and the $\mathsf{Rx}_1$-cached bits `w₂c`. -/
def dnCaseCSuperVec {T₂ m₂ : ℕ} (H₂ : Fin T₂ → Fin m₂ → ZMod 2) (s₁₂ : Fin T₂ → Bool)
    (w₂c w₂u : Fin m₂ → ZMod 2) : Fin (T₂ + m₂) → ZMod 2 :=
  Fin.append (fun u₂ ↦ erasureSymbol (s₁₂ u₂) (f2LinearComb (H₂ u₂) w₂u)) w₂c

lemma dnCaseCSuperVec_def {T₂ m₂ : ℕ} (H₂ : Fin T₂ → Fin m₂ → ZMod 2) (s₁₂ : Fin T₂ → Bool)
    (w₂c w₂u : Fin m₂ → ZMod 2) :
    dnCaseCSuperVec H₂ s₁₂ w₂c w₂u =
      Fin.append (fun u₂ ↦ erasureSymbol (s₁₂ u₂) (f2LinearComb (H₂ u₂) w₂u)) w₂c := by rfl

@[simp, grind =]
theorem dnCaseCSuperVec_castAdd {T₂ m₂ : ℕ} (H₂ : Fin T₂ → Fin m₂ → ZMod 2)
    (s₁₂ : Fin T₂ → Bool) (w₂c w₂u : Fin m₂ → ZMod 2) (u₂ : Fin T₂) :
    dnCaseCSuperVec H₂ s₁₂ w₂c w₂u (Fin.castAdd m₂ u₂) =
      erasureSymbol (s₁₂ u₂) (f2LinearComb (H₂ u₂) w₂u) := by
  simp [dnCaseCSuperVec_def]

@[simp, grind =]
theorem dnCaseCSuperVec_natAdd {T₂ m₂ : ℕ} (H₂ : Fin T₂ → Fin m₂ → ZMod 2)
    (s₁₂ : Fin T₂ → Bool) (w₂c w₂u : Fin m₂ → ZMod 2) (ℓ : Fin m₂) :
    dnCaseCSuperVec H₂ s₁₂ w₂c w₂u (Fin.natAdd T₂ ℓ) = w₂c ℓ := by
  simp [dnCaseCSuperVec_def]

/-- Five-matrix linear codebook space for the 4-phase Case C protocol. -/
abbrev CaseCCodebook (T₁ T₂ T₃ T₄ m₁ m₂ : ℕ) :=
  (Fin T₁ → Fin m₁ → ZMod 2) ×
  (Fin T₂ → Fin m₂ → ZMod 2) ×
  (Fin T₃ → Fin m₁ → ZMod 2) ×
  (Fin T₃ → Fin (T₂ + m₂) → ZMod 2) ×
  (Fin T₄ → Fin (T₂ + m₂) → ZMod 2)

/-- **Case C one-sided delayed-CSIT (DN) non-blind encoder** (`Hetro_BIC.tex` lines 52–83):
transmits $\bar{W}_{1|2}$ in Phase I, $\bar{W}_{2|1}$ in Phase II, ARQ of $W_{1|2}$ XORed with
the super-message in Phase III, and ARQ of the Phase-I erased combinations XORed with the
super-message in Phase IV. -/
noncomputable def dnCaseCEnc {n m₁ m₂ T₁ T₂ T₃ T₄ : ℕ} (_hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (A₁ : Fin T₁ → Fin m₁ → ZMod 2) (H₂ : Fin T₂ → Fin m₂ → ZMod 2)
    (A₃ : Fin T₃ → Fin m₁ → ZMod 2) (G₃ : Fin T₃ → Fin (T₂ + m₂) → ZMod 2)
    (G₄ : Fin T₄ → Fin (T₂ + m₂) → ZMod 2) :
    OneSidedDelayedCSITNonBlindEncoder n m₁ m₂ where
  encode t w₁c w₁u w₂c w₂u _ _ sp₁ :=
    if h1 : t.1 < T₁ then
      f2LinearComb (A₁ ⟨t.1, h1⟩) w₁u
    else if h2 : t.1 < T₁ + T₂ then
      f2LinearComb (H₂ ⟨t.1 - T₁, by omega⟩) w₂u
    else if h3 : t.1 < T₁ + T₂ + T₃ then
      let s₁₂ := caseCCausalPhaseIIS1 (T₁ := T₁) (T₂ := T₂) (by omega) sp₁
      let sv := dnCaseCSuperVec H₂ s₁₂ w₂c w₂u
      f2LinearComb (A₃ ⟨t.1 - (T₁ + T₂), by omega⟩) w₁c +
        f2LinearComb (G₃ ⟨t.1 - (T₁ + T₂), by omega⟩) sv
    else if _ : t.1 < T₁ + T₂ + T₃ + T₄ then
      let s₁₁ := caseCCausalPhaseIS1 (T₁ := T₁) (by omega) sp₁
      let s₁₂ := caseCCausalPhaseIIS1 (T₁ := T₁) (T₂ := T₂) (by omega) sp₁
      let sv := dnCaseCSuperVec H₂ s₁₂ w₂c w₂u
      let j := caseCCausalPhaseIVPrefixCount T₁ T₂ T₃ (by omega) sp₁
      let recBit := if hj : j < uncachedBitCount s₁₁ then
        f2LinearComb (A₁ (caseCFalseEmb s₁₁ ⟨j, hj⟩)) w₁u else 0
      recBit + f2LinearComb (G₄ ⟨t.1 - (T₁ + T₂ + T₃), by omega⟩) sv
    else 0

private lemma dnCaseCEnc_phaseI {n m₁ m₂ T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (A₁ : Fin T₁ → Fin m₁ → ZMod 2) (H₂ : Fin T₂ → Fin m₂ → ZMod 2)
    (A₃ : Fin T₃ → Fin m₁ → ZMod 2) (G₃ : Fin T₃ → Fin (T₂ + m₂) → ZMod 2)
    (G₄ : Fin T₄ → Fin (T₂ + m₂) → ZMod 2)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool)
    (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool) (u₁ : Fin T₁) :
    (dnCaseCEnc hT A₁ H₂ A₃ G₃ G₄).transmittedWord w₁ w₂ e₁ e₂ s₁ (caseCPhaseIEmb hT u₁) =
      f2LinearComb (A₁ u₁) (uncachedMsg e₂ w₁) := by
  simp only [OneSidedDelayedCSITNonBlindEncoder.transmittedWord_apply, dnCaseCEnc,
    caseCPhaseIEmb_apply, u₁.2, ↓reduceDIte, Fin.eta]

private lemma dnCaseCEnc_phaseII {n m₁ m₂ T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (A₁ : Fin T₁ → Fin m₁ → ZMod 2) (H₂ : Fin T₂ → Fin m₂ → ZMod 2)
    (A₃ : Fin T₃ → Fin m₁ → ZMod 2) (G₃ : Fin T₃ → Fin (T₂ + m₂) → ZMod 2)
    (G₄ : Fin T₄ → Fin (T₂ + m₂) → ZMod 2)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool)
    (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool) (u₂ : Fin T₂) :
    (dnCaseCEnc hT A₁ H₂ A₃ G₃ G₄).transmittedWord w₁ w₂ e₁ e₂ s₁ (caseCPhaseIIEmb hT u₂) =
      f2LinearComb (H₂ u₂) (uncachedMsg e₁ w₂) := by
  have h1 : ¬((caseCPhaseIIEmb hT u₂).1 < T₁) := by simp
  have h2 : (caseCPhaseIIEmb hT u₂).1 < T₁ + T₂ := by simp
  simp only [OneSidedDelayedCSITNonBlindEncoder.transmittedWord_apply, dnCaseCEnc,
    h1, ↓reduceDIte, h2]
  congr 2; ext; simp

private lemma dnCaseCEnc_phaseIII {n m₁ m₂ T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (A₁ : Fin T₁ → Fin m₁ → ZMod 2) (H₂ : Fin T₂ → Fin m₂ → ZMod 2)
    (A₃ : Fin T₃ → Fin m₁ → ZMod 2) (G₃ : Fin T₃ → Fin (T₂ + m₂) → ZMod 2)
    (G₄ : Fin T₄ → Fin (T₂ + m₂) → ZMod 2)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool)
    (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool) (u₃ : Fin T₃) :
    (dnCaseCEnc hT A₁ H₂ A₃ G₃ G₄).transmittedWord w₁ w₂ e₁ e₂ s₁ (caseCPhaseIIIEmb hT u₃) =
      f2LinearComb (A₃ u₃) (cachedMsg e₂ w₁) +
        f2LinearComb (G₃ u₃)
          (dnCaseCSuperVec H₂ (fun v ↦ s₁ (caseCPhaseIIEmb hT v))
            (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂)) := by
  have h1 : ¬((caseCPhaseIIIEmb hT u₃).1 < T₁) := by simp; omega
  have h2 : ¬((caseCPhaseIIIEmb hT u₃).1 < T₁ + T₂) := by simp
  have h3 : (caseCPhaseIIIEmb hT u₃).1 < T₁ + T₂ + T₃ := by simp
  have hs12 : caseCCausalPhaseIIS1 (T₁ := T₁) (T₂ := T₂) (t := caseCPhaseIIIEmb hT u₃)
      (by simp) (statePrefix s₁ (caseCPhaseIIIEmb hT u₃)) =
      fun v ↦ s₁ (caseCPhaseIIEmb hT v) :=
    caseCCausalPhaseIIS1_statePrefix hT s₁ (by simp)
  have hu3 : (⟨(caseCPhaseIIIEmb hT u₃).1 - (T₁ + T₂), by omega⟩ : Fin T₃) = u₃ := by
    ext; simp
  simp only [OneSidedDelayedCSITNonBlindEncoder.transmittedWord_apply, dnCaseCEnc,
    h1, ↓reduceDIte, h2, h3]
  rw [hs12, hu3]

private lemma dnCaseCEnc_phaseIV {n m₁ m₂ T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (A₁ : Fin T₁ → Fin m₁ → ZMod 2) (H₂ : Fin T₂ → Fin m₂ → ZMod 2)
    (A₃ : Fin T₃ → Fin m₁ → ZMod 2) (G₃ : Fin T₃ → Fin (T₂ + m₂) → ZMod 2)
    (G₄ : Fin T₄ → Fin (T₂ + m₂) → ZMod 2)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool)
    (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool) (u₄ : Fin T₄) :
    (dnCaseCEnc hT A₁ H₂ A₃ G₃ G₄).transmittedWord w₁ w₂ e₁ e₂ s₁ (caseCPhaseIVEmb hT u₄) =
      (if hj : arqStepIndex (fun v ↦ s₁ (caseCPhaseIVEmb hT v)) u₄ <
          uncachedBitCount (fun v ↦ s₁ (caseCPhaseIEmb hT v)) then
        f2LinearComb (A₁ (caseCFalseEmb (fun v ↦ s₁ (caseCPhaseIEmb hT v))
          ⟨arqStepIndex (fun v ↦ s₁ (caseCPhaseIVEmb hT v)) u₄, hj⟩)) (uncachedMsg e₂ w₁)
      else 0) +
      f2LinearComb (G₄ u₄)
        (dnCaseCSuperVec H₂ (fun v ↦ s₁ (caseCPhaseIIEmb hT v))
          (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂)) := by
  have h1 : ¬((caseCPhaseIVEmb hT u₄).1 < T₁) := by simp; omega
  have h2 : ¬((caseCPhaseIVEmb hT u₄).1 < T₁ + T₂) := by simp; omega
  have h3 : ¬((caseCPhaseIVEmb hT u₄).1 < T₁ + T₂ + T₃) := by simp
  have h4 : (caseCPhaseIVEmb hT u₄).1 < T₁ + T₂ + T₃ + T₄ := by simp
  have hs11 : caseCCausalPhaseIS1 (T₁ := T₁) (t := caseCPhaseIVEmb hT u₄) (by simp; omega)
      (statePrefix s₁ (caseCPhaseIVEmb hT u₄)) = fun v ↦ s₁ (caseCPhaseIEmb hT v) :=
    caseCCausalPhaseIS1_statePrefix hT s₁ (by simp; omega)
  have hs12 : caseCCausalPhaseIIS1 (T₁ := T₁) (T₂ := T₂) (t := caseCPhaseIVEmb hT u₄)
      (by simp; omega) (statePrefix s₁ (caseCPhaseIVEmb hT u₄)) =
      fun v ↦ s₁ (caseCPhaseIIEmb hT v) :=
    caseCCausalPhaseIIS1_statePrefix hT s₁ (by simp; omega)
  have hj : caseCCausalPhaseIVPrefixCount T₁ T₂ T₃ (by simp)
      (statePrefix s₁ (caseCPhaseIVEmb hT u₄)) =
      arqStepIndex (fun v ↦ s₁ (caseCPhaseIVEmb hT v)) u₄ :=
    caseCCausalPhaseIVPrefixCount_statePrefix hT s₁ u₄
  have hu4 : (⟨(caseCPhaseIVEmb hT u₄).1 - (T₁ + T₂ + T₃), by omega⟩ : Fin T₄) = u₄ := by
    ext; simp
  simp only [OneSidedDelayedCSITNonBlindEncoder.transmittedWord_apply, dnCaseCEnc,
    h1, ↓reduceDIte, h2, h3, h4]
  rw [hs11, hs12, hj, hu4]

/-- **Case C one-sided delayed-CSIT (DN) block decoder** (`Hetro_BIC.tex` lines 84–133):
$\mathsf{Rx}_1$ forms `superHat` from Phase II and $W_{2|1}$, cancels it from Phases III–IV to
solve for $W_{1|2}$ and $\bar{W}_{1|2}$; $\mathsf{Rx}_2$ aligns Phase IV interference with
`arqAlignedObs`, solves the 2-block system for `superVec`, and then recovers $\bar{W}_{2|1}$ from
Phase II + `superVec`. -/
noncomputable def dnCaseCDec {n m₁ m₂ T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (A₁ : Fin T₁ → Fin m₁ → ZMod 2) (H₂ : Fin T₂ → Fin m₂ → ZMod 2)
    (A₃ : Fin T₃ → Fin m₁ → ZMod 2) (G₃ : Fin T₃ → Fin (T₂ + m₂) → ZMod 2)
    (G₄ : Fin T₄ → Fin (T₂ + m₂) → ZMod 2) :
    OneSidedDelayedCSITBlockDecoder n m₁ m₂ where
  decode₁ y₁ s₁ w₂c _ e₂ :=
    let s₁₁ : Fin T₁ → Bool := fun u₁ ↦ s₁ (caseCPhaseIEmb hT u₁)
    let s₁₃ : Fin T₃ → Bool := fun u₃ ↦ s₁ (caseCPhaseIIIEmb hT u₃)
    let s₁₄ : Fin T₄ → Bool := fun u₄ ↦ s₁ (caseCPhaseIVEmb hT u₄)
    let superHat : Fin (T₂ + m₂) → ZMod 2 :=
      Fin.append (fun u₂ ↦ y₁ (caseCPhaseIIEmb hT u₂)) w₂c
    let w₁cHat := f2SolveLinearSystem s₁₃ A₃
      (fun u₃ ↦ y₁ (caseCPhaseIIIEmb hT u₃) + f2LinearComb (G₃ u₃) superHat)
      (fun ℓ ↦ !e₂ ℓ) 0
    let recycledHat : Fin (uncachedBitCount s₁₁) → ZMod 2 :=
      arqDecodeSeq s₁₄ (fun u₄ ↦ y₁ (caseCPhaseIVEmb hT u₄) + f2LinearComb (G₄ u₄) superHat)
    let rhs₁ : Fin T₁ → ZMod 2 := fun u₁ ↦
      if s₁₁ u₁ then y₁ (caseCPhaseIEmb hT u₁)
      else if h : ∃ j : Fin (uncachedBitCount s₁₁), caseCFalseEmb s₁₁ j = u₁ then
        recycledHat (Classical.choose h)
      else 0
    let w₁uHat := f2SolveLinearSystem (fun _ ↦ true) A₁ rhs₁ e₂ 0
    w₁cHat + w₁uHat
  decode₂ y₂ s₁ s₂ w₁c e₁ _ :=
    let s₁₁ : Fin T₁ → Bool := fun u₁ ↦ s₁ (caseCPhaseIEmb hT u₁)
    let s₁₂ : Fin T₂ → Bool := fun u₂ ↦ s₁ (caseCPhaseIIEmb hT u₂)
    let s₁₄ : Fin T₄ → Bool := fun u₄ ↦ s₁ (caseCPhaseIVEmb hT u₄)
    let s₂₁ : Fin T₁ → Bool := fun u₁ ↦ s₂ (caseCPhaseIEmb hT u₁)
    let s₂₂ : Fin T₂ → Bool := fun u₂ ↦ s₂ (caseCPhaseIIEmb hT u₂)
    let s₂₃ : Fin T₃ → Bool := fun u₃ ↦ s₂ (caseCPhaseIIIEmb hT u₃)
    let s₂₄ : Fin T₄ → Bool := fun u₄ ↦ s₂ (caseCPhaseIVEmb hT u₄)
    let knownA : Fin (uncachedBitCount s₁₁) → Bool := fun j ↦ s₂₁ (caseCFalseEmb s₁₁ j)
    let cachedA : Fin (uncachedBitCount s₁₁) → ZMod 2 :=
      fun j ↦ y₂ (caseCPhaseIEmb hT (caseCFalseEmb s₁₁ j))
    let knownSuper : Fin (T₂ + m₂) → Bool :=
      Fin.append (fun u₂ ↦ !s₁₂ u₂ || s₂₂ u₂) (fun ℓ ↦ !e₁ ℓ)
    let knownSuperVal : Fin (T₂ + m₂) → ZMod 2 :=
      Fin.append (fun u₂ ↦ erasureSymbol (s₁₂ u₂) (y₂ (caseCPhaseIIEmb hT u₂))) 0
    let rhs34 : Fin (T₃ + T₄) → ZMod 2 :=
      Fin.append
        (fun u₃ ↦ y₂ (caseCPhaseIIIEmb hT u₃) + f2LinearComb (A₃ u₃) w₁c)
        (arqAlignedObs s₁₄ s₂₄ knownA cachedA (fun u₄ ↦ y₂ (caseCPhaseIVEmb hT u₄)))
    let superHat : Fin (T₂ + m₂) → ZMod 2 :=
      f2SolveLinearSystem
        (Fin.append s₂₃ (arqAlignedActive s₁₄ s₂₄ knownA))
        (Fin.append G₃ (arqAlignMatrix s₁₄ s₂₄ knownA G₄))
        rhs34 knownSuper knownSuperVal
    let w₂cHat : Fin m₂ → ZMod 2 := fun ℓ ↦ superHat (Fin.natAdd T₂ ℓ)
    let rhs₂ : Fin T₂ → ZMod 2 := fun u₂ ↦
      if s₁₂ u₂ then superHat (Fin.castAdd m₂ u₂) else y₂ (caseCPhaseIIEmb hT u₂)
    let w₂uHat := f2SolveLinearSystem (fun u₂ ↦ s₁₂ u₂ || s₂₂ u₂) H₂ rhs₂ e₁ 0
    w₂cHat + w₂uHat

/-- Exact recovery at $\mathsf{Rx}_1$ for `dnCaseCEnc` / `dnCaseCDec`. -/
theorem dnCaseC_estimateW1_eq {n m₁ m₂ T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (A₁ : Fin T₁ → Fin m₁ → ZMod 2) (H₂ : Fin T₂ → Fin m₂ → ZMod 2)
    (A₃ : Fin T₃ → Fin m₁ → ZMod 2) (G₃ : Fin T₃ → Fin (T₂ + m₂) → ZMod 2)
    (G₄ : Fin T₄ → Fin (T₂ + m₂) → ZMod 2)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (harq : uncachedBitCount (fun u₁ ↦ g.s₁ (caseCPhaseIEmb hT u₁)) ≤
      cachedBitCount (fun u₄ ↦ g.s₁ (caseCPhaseIVEmb hT u₄)))
    (hkerA₁ : f2HasTrivialRestrictedKernel (fun _ ↦ true) A₁ g.e₂)
    (hkerA₃ : f2HasTrivialRestrictedKernel (fun u₃ ↦ g.s₁ (caseCPhaseIIIEmb hT u₃))
      A₃ (fun ℓ ↦ !g.e₂ ℓ)) :
    (dnCaseCDec hT A₁ H₂ A₃ G₃ G₄).toDelayedCSITBlockDecoder.estimateW1
      ((dnCaseCEnc hT A₁ H₂ A₃ G₃ G₄).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g)
      w₂ g = w₁ := by
  rw [OneSidedDelayedCSITBlockDecoder.estimateW1_toDelayedCSITBlockDecoder,
    OneSidedDelayedCSITNonBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
    OneSidedDelayedCSITBlockDecoder.estimateW1_def]
  dsimp only [dnCaseCDec]
  set s₁₁ : Fin T₁ → Bool := fun u₁ ↦ g.s₁ (caseCPhaseIEmb hT u₁)
  set s₁₂ : Fin T₂ → Bool := fun u₂ ↦ g.s₁ (caseCPhaseIIEmb hT u₂)
  set s₁₃ : Fin T₃ → Bool := fun u₃ ↦ g.s₁ (caseCPhaseIIIEmb hT u₃)
  set s₁₄ : Fin T₄ → Bool := fun u₄ ↦ g.s₁ (caseCPhaseIVEmb hT u₄)
  set x := (dnCaseCEnc hT A₁ H₂ A₃ G₃ G₄).transmittedWord w₁ w₂ g.e₁ g.e₂ g.s₁
  set sv := dnCaseCSuperVec H₂ s₁₂ (cachedMsg g.e₁ w₂) (uncachedMsg g.e₁ w₂)
  have hsv : Fin.append (fun u₂ ↦ blockErasureOutput g.s₁ x (caseCPhaseIIEmb hT u₂))
      (cachedMsg g.e₁ w₂) = sv := by
    dsimp only [sv]
    rw [dnCaseCSuperVec_def]
    congr 1; ext u₂
    simp only [blockErasureOutput_apply, x, dnCaseCEnc_phaseII]
    rfl
  rw [hsv]
  have hw1c : f2SolveLinearSystem s₁₃ A₃
      (fun u₃ ↦ blockErasureOutput g.s₁ x (caseCPhaseIIIEmb hT u₃) + f2LinearComb (G₃ u₃) sv)
      (fun ℓ ↦ !g.e₂ ℓ) 0 = cachedMsg g.e₂ w₁ := by
    refine f2SolveLinearSystem_eq_of_trivialKernel hkerA₃ ?_ fun u₃ hu₃ ↦ ?_
    · ext ℓ; cases hℓ : g.e₂ ℓ <;> simp [hℓ]
    · dsimp only [s₁₃] at hu₃
      simp only [blockErasureOutput_apply, hu₃, erasureSymbol_true, x, dnCaseCEnc_phaseIII]
      exact f2XorCancelRight _ _
  have hrec : arqDecodeSeq s₁₄
      (fun u₄ ↦ blockErasureOutput g.s₁ x (caseCPhaseIVEmb hT u₄) + f2LinearComb (G₄ u₄) sv) =
      fun j ↦ f2LinearComb (A₁ (caseCFalseEmb s₁₁ j)) (uncachedMsg g.e₂ w₁) := by
    refine arqDecodeSeq_eq harq fun u₄ hu₄ ↦ ?_
    dsimp only [s₁₄] at hu₄
    simp only [blockErasureOutput_apply, hu₄, erasureSymbol_true, x, dnCaseCEnc_phaseIV]
    rw [f2XorCancelRight]
  have hw1u : f2SolveLinearSystem (fun _ ↦ true) A₁
      (fun u₁ ↦ if s₁₁ u₁ then blockErasureOutput g.s₁ x (caseCPhaseIEmb hT u₁)
        else if h : ∃ j : Fin (uncachedBitCount s₁₁), caseCFalseEmb s₁₁ j = u₁ then
          arqDecodeSeq s₁₄ (fun u₄ ↦
            blockErasureOutput g.s₁ x (caseCPhaseIVEmb hT u₄) + f2LinearComb (G₄ u₄) sv)
            (Classical.choose h)
        else 0)
      g.e₂ 0 = uncachedMsg g.e₂ w₁ := by
    refine f2SolveLinearSystem_eq_of_trivialKernel hkerA₁ (by simp) fun u₁ _ ↦ ?_
    rw [hrec]
    cases hs : s₁₁ u₁ with
    | true =>
      have hs' : g.s₁ (caseCPhaseIEmb hT u₁) = true := hs
      simp only [↓reduceIte, blockErasureOutput_apply, hs', erasureSymbol_true, x,
        dnCaseCEnc_phaseI]
    | false =>
      have hex := exists_caseCFalseEmb_eq s₁₁ hs
      simp only [Bool.false_eq_true, ↓reduceIte, hex, ↓reduceDIte, Classical.choose_spec hex]
  rw [hw1c, hw1u]
  exact cachedMsg_add_uncachedMsg g.e₂ w₁

/-- Exact recovery at $\mathsf{Rx}_2$ for `dnCaseCEnc` / `dnCaseCDec`. -/
theorem dnCaseC_estimateW2_eq {n m₁ m₂ T₁ T₂ T₃ T₄ : ℕ} (hT : T₁ + T₂ + T₃ + T₄ ≤ n)
    (A₁ : Fin T₁ → Fin m₁ → ZMod 2) (H₂ : Fin T₂ → Fin m₂ → ZMod 2)
    (A₃ : Fin T₃ → Fin m₁ → ZMod 2) (G₃ : Fin T₃ → Fin (T₂ + m₂) → ZMod 2)
    (G₄ : Fin T₄ → Fin (T₂ + m₂) → ZMod 2)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (hkerG : f2HasTrivialRestrictedKernel
      (Fin.append (fun u₃ ↦ g.s₂ (caseCPhaseIIIEmb hT u₃))
        (arqAlignedActive (fun u₄ ↦ g.s₁ (caseCPhaseIVEmb hT u₄))
          (fun u₄ ↦ g.s₂ (caseCPhaseIVEmb hT u₄))
          (fun j ↦ g.s₂ (caseCPhaseIEmb hT
            (caseCFalseEmb (fun u₁ ↦ g.s₁ (caseCPhaseIEmb hT u₁)) j)))))
      (Fin.append G₃ (arqAlignMatrix (fun u₄ ↦ g.s₁ (caseCPhaseIVEmb hT u₄))
        (fun u₄ ↦ g.s₂ (caseCPhaseIVEmb hT u₄))
        (fun j ↦ g.s₂ (caseCPhaseIEmb hT
          (caseCFalseEmb (fun u₁ ↦ g.s₁ (caseCPhaseIEmb hT u₁)) j))) G₄))
      (Fin.append (fun u₂ ↦ !g.s₁ (caseCPhaseIIEmb hT u₂) || g.s₂ (caseCPhaseIIEmb hT u₂))
        (fun ℓ ↦ !g.e₁ ℓ)))
    (hkerH : f2HasTrivialRestrictedKernel
      (fun u₂ ↦ g.s₁ (caseCPhaseIIEmb hT u₂) || g.s₂ (caseCPhaseIIEmb hT u₂)) H₂ g.e₁) :
    (dnCaseCDec hT A₁ H₂ A₃ G₃ G₄).toDelayedCSITBlockDecoder.estimateW2
      ((dnCaseCEnc hT A₁ H₂ A₃ G₃ G₄).toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g)
      w₁ g = w₂ := by
  rw [OneSidedDelayedCSITBlockDecoder.estimateW2_toDelayedCSITBlockDecoder,
    OneSidedDelayedCSITNonBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder,
    OneSidedDelayedCSITBlockDecoder.estimateW2_def]
  dsimp only [dnCaseCDec]
  set s₁₁ : Fin T₁ → Bool := fun u₁ ↦ g.s₁ (caseCPhaseIEmb hT u₁)
  set s₁₂ : Fin T₂ → Bool := fun u₂ ↦ g.s₁ (caseCPhaseIIEmb hT u₂)
  set s₁₄ : Fin T₄ → Bool := fun u₄ ↦ g.s₁ (caseCPhaseIVEmb hT u₄)
  set s₂₁ : Fin T₁ → Bool := fun u₁ ↦ g.s₂ (caseCPhaseIEmb hT u₁)
  set s₂₂ : Fin T₂ → Bool := fun u₂ ↦ g.s₂ (caseCPhaseIIEmb hT u₂)
  set s₂₃ : Fin T₃ → Bool := fun u₃ ↦ g.s₂ (caseCPhaseIIIEmb hT u₃)
  set s₂₄ : Fin T₄ → Bool := fun u₄ ↦ g.s₂ (caseCPhaseIVEmb hT u₄)
  set knownA : Fin (uncachedBitCount s₁₁) → Bool := fun j ↦ s₂₁ (caseCFalseEmb s₁₁ j)
  set x := (dnCaseCEnc hT A₁ H₂ A₃ G₃ G₄).transmittedWord w₁ w₂ g.e₁ g.e₂ g.s₁
  set sv := dnCaseCSuperVec H₂ s₁₂ (cachedMsg g.e₁ w₂) (uncachedMsg g.e₁ w₂)
  let recycled : Fin (uncachedBitCount s₁₁) → ZMod 2 :=
    fun j ↦ f2LinearComb (A₁ (caseCFalseEmb s₁₁ j)) (uncachedMsg g.e₂ w₁)
  have hcachedA : (fun j ↦ blockErasureOutput g.s₂ x (caseCPhaseIEmb hT (caseCFalseEmb s₁₁ j))) =
      cachedMsg knownA recycled := by
    ext j
    simp only [blockErasureOutput_apply, x, dnCaseCEnc_phaseI, cachedMsg_apply, knownA, s₂₁,
      recycled]
  have hsvHat : f2SolveLinearSystem (Fin.append s₂₃ (arqAlignedActive s₁₄ s₂₄ knownA))
      (Fin.append G₃ (arqAlignMatrix s₁₄ s₂₄ knownA G₄))
      (Fin.append
        (fun u₃ ↦ blockErasureOutput g.s₂ x (caseCPhaseIIIEmb hT u₃) +
          f2LinearComb (A₃ u₃) (cachedMsg g.e₂ w₁))
        (arqAlignedObs s₁₄ s₂₄ knownA
          (fun j ↦ blockErasureOutput g.s₂ x (caseCPhaseIEmb hT (caseCFalseEmb s₁₁ j)))
          (fun u₄ ↦ blockErasureOutput g.s₂ x (caseCPhaseIVEmb hT u₄))))
      (Fin.append (fun u₂ ↦ !s₁₂ u₂ || s₂₂ u₂) (fun ℓ ↦ !g.e₁ ℓ))
      (Fin.append (fun u₂ ↦
        erasureSymbol (s₁₂ u₂) (blockErasureOutput g.s₂ x (caseCPhaseIIEmb hT u₂))) 0) = sv := by
    refine f2SolveLinearSystem_eq_of_trivialKernel hkerG ?_ ?_
    · ext idx
      obtain ⟨u₂ | ℓ, rfl⟩ := finSumFinEquiv.surjective idx
      · simp only [finSumFinEquiv_apply_left, cachedMsg_apply, Fin.append_left, sv,
          dnCaseCSuperVec_castAdd, blockErasureOutput_apply, x, dnCaseCEnc_phaseII]
        cases h1 : s₁₂ u₂ <;> cases h2 : s₂₂ u₂
        · simp
        · simp
        · simp
        · have h2' : g.s₂ (caseCPhaseIIEmb hT u₂) = true := h2
          simp [h2']
      · simp only [finSumFinEquiv_apply_right, cachedMsg_apply, Fin.append_right,
          Pi.zero_apply, sv, dnCaseCSuperVec_natAdd]
        cases h1 : g.e₁ ℓ <;> simp
    · intro t ht
      obtain ⟨u₃ | u₄, rfl⟩ := finSumFinEquiv.surjective t
      · simp only [finSumFinEquiv_apply_left, Fin.append_left] at ht ⊢
        dsimp only [s₂₃] at ht
        simp only [blockErasureOutput_apply, ht, erasureSymbol_true, x, dnCaseCEnc_phaseIII]
        exact f2XorCancelLeft _ _
      · simp only [finSumFinEquiv_apply_right, Fin.append_right] at ht ⊢
        rw [hcachedA]
        refine arqAlignedObs_eq (a := recycled) (G := G₄) (b := sv) (fun v hv ↦ ?_) ht
        dsimp only [s₂₄] at hv
        simp only [blockErasureOutput_apply, hv, erasureSymbol_true, x, dnCaseCEnc_phaseIV]
        rfl
  rw [hsvHat]
  have hw2u : f2SolveLinearSystem (fun u₂ ↦ s₁₂ u₂ || s₂₂ u₂) H₂
      (fun u₂ ↦ if s₁₂ u₂ then sv (Fin.castAdd m₂ u₂)
        else blockErasureOutput g.s₂ x (caseCPhaseIIEmb hT u₂))
      g.e₁ 0 = uncachedMsg g.e₁ w₂ := by
    refine f2SolveLinearSystem_eq_of_trivialKernel hkerH (by simp) fun u₂ hu₂ ↦ ?_
    cases h1 : s₁₂ u₂ with
    | true => simp [sv, h1]
    | false =>
      have h2 : g.s₂ (caseCPhaseIIEmb hT u₂) = true := by simpa [h1] using hu₂
      simp only [Bool.false_eq_true, ↓reduceIte, blockErasureOutput_apply, h2, erasureSymbol_true,
        x, dnCaseCEnc_phaseII]
  have hw2c : (fun ℓ ↦ sv (Fin.natAdd T₂ ℓ)) = cachedMsg g.e₁ w₂ := by
    ext ℓ; simp [sv]
  rw [hw2c, hw2u]
  exact cachedMsg_add_uncachedMsg g.e₁ w₂

private lemma univ_avg_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (f : α → ℝ) :
    (Fintype.card (α × β) : ℝ)⁻¹ * ∑ p : α × β, f p.1 =
      (Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a := by
  have hβ : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_assoc, ← mul_assoc (Fintype.card β : ℝ)⁻¹, inv_mul_cancel₀ hβ, one_mul]

private lemma univ_avg_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (f : β → ℝ) :
    (Fintype.card (α × β) : ℝ)⁻¹ * ∑ p : α × β, f p.2 =
      (Fintype.card β : ℝ)⁻¹ * ∑ b : β, f b := by
  have hα : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_comm (Fintype.card α : ℝ)⁻¹ (Fintype.card β : ℝ)⁻¹, mul_assoc,
    ← mul_assoc (Fintype.card α : ℝ)⁻¹, inv_mul_cancel₀ hα, one_mul]

private lemma univ_avg_quad_2 {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Nonempty α] [Nonempty γ] [Nonempty δ] (f : β → ℝ) :
    (Fintype.card (α × β × γ × δ) : ℝ)⁻¹ * ∑ p : α × β × γ × δ, f p.2.1 =
      (Fintype.card β : ℝ)⁻¹ * ∑ b : β, f b :=
  (univ_avg_snd (α := α) (β := β × γ × δ) (fun q ↦ f q.1)).trans
    (univ_avg_fst (α := β) (β := γ × δ) f)

private lemma univ_avg_quad_3 {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Nonempty α] [Nonempty β] [Nonempty δ] (f : γ → ℝ) :
    (Fintype.card (α × β × γ × δ) : ℝ)⁻¹ * ∑ p : α × β × γ × δ, f p.2.2.1 =
      (Fintype.card γ : ℝ)⁻¹ * ∑ c : γ, f c :=
  (univ_avg_snd (α := α) (β := β × γ × δ) (fun q ↦ f q.2.1)).trans
    ((univ_avg_snd (α := β) (β := γ × δ) (fun q ↦ f q.1)).trans
      (univ_avg_fst (α := γ) (β := δ) f))

private lemma univ_avg_quad_4 {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Nonempty α] [Nonempty β] [Nonempty γ] (f : δ → ℝ) :
    (Fintype.card (α × β × γ × δ) : ℝ)⁻¹ * ∑ p : α × β × γ × δ, f p.2.2.2 =
      (Fintype.card δ : ℝ)⁻¹ * ∑ d : δ, f d :=
  (univ_avg_snd (α := α) (β := β × γ × δ) (fun q ↦ f q.2.2)).trans
    ((univ_avg_snd (α := β) (β := γ × δ) (fun q ↦ f q.2)).trans
      (univ_avg_snd (α := γ) (β := δ) f))

/-- Uniform ensemble error bound `4 * (1 / 2) ^ d` over the five-matrix `CaseCCodebook` ensemble
for any typical realization `g : GlobalStateCache n m₁ m₂`. -/
theorem dnCaseC_ensemble_error_le {n m₁ m₂ T₁ T₂ T₃ T₄ d : ℕ}
    (hT : T₁ + T₂ + T₃ + T₄ ≤ n) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂)
    (harq : uncachedBitCount (fun u₁ ↦ g.s₁ (caseCPhaseIEmb hT u₁)) ≤
      cachedBitCount (fun u₄ ↦ g.s₁ (caseCPhaseIVEmb hT u₄)))
    (hA1 : uncachedBitCount g.e₂ = 0 ∨ uncachedBitCount g.e₂ + d ≤ T₁)
    (hA3 : cachedBitCount g.e₂ = 0 ∨
      cachedBitCount g.e₂ + d ≤ cachedBitCount (fun u₃ ↦ g.s₁ (caseCPhaseIIIEmb hT u₃)))
    (hH2 : uncachedBitCount g.e₁ + d ≤
      cachedBitCount (fun u₂ ↦ g.s₁ (caseCPhaseIIEmb hT u₂) || g.s₂ (caseCPhaseIIEmb hT u₂)))
    (hG34 :
      uncachedBitCount
        (Fin.append (fun u₂ ↦ !g.s₁ (caseCPhaseIIEmb hT u₂) || g.s₂ (caseCPhaseIIEmb hT u₂))
          (fun ℓ ↦ !g.e₁ ℓ)) + d ≤
      cachedBitCount (fun u₃ ↦ g.s₂ (caseCPhaseIIIEmb hT u₃)) +
        cachedBitCount (arqAlignedActive
          (fun u₄ ↦ g.s₁ (caseCPhaseIVEmb hT u₄)) (fun u₄ ↦ g.s₂ (caseCPhaseIVEmb hT u₄))
          (fun j ↦ g.s₂ (caseCPhaseIEmb hT
            (caseCFalseEmb (fun u₁ ↦ g.s₁ (caseCPhaseIEmb hT u₁)) j))))) :
    (Fintype.card (CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂) : ℝ)⁻¹ *
      ∑ θ : CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂,
        (rx1ErrorIndicator
            (dnCaseCEnc hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITNonBlindEncoder
            (dnCaseCDec hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITBlockDecoder
            w₁ w₂ g +
          rx2ErrorIndicator
            (dnCaseCEnc hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITNonBlindEncoder
            (dnCaseCDec hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITBlockDecoder
            w₁ w₂ g) ≤
      4 * (1 / 2 : ℝ) ^ d := by
  classical
  set s₁₁ : Fin T₁ → Bool := fun u₁ ↦ g.s₁ (caseCPhaseIEmb hT u₁)
  set s₁₂ : Fin T₂ → Bool := fun u₂ ↦ g.s₁ (caseCPhaseIIEmb hT u₂)
  set s₁₃ : Fin T₃ → Bool := fun u₃ ↦ g.s₁ (caseCPhaseIIIEmb hT u₃)
  set s₁₄ : Fin T₄ → Bool := fun u₄ ↦ g.s₁ (caseCPhaseIVEmb hT u₄)
  set s₂₁ : Fin T₁ → Bool := fun u₁ ↦ g.s₂ (caseCPhaseIEmb hT u₁)
  set s₂₂ : Fin T₂ → Bool := fun u₂ ↦ g.s₂ (caseCPhaseIIEmb hT u₂)
  set s₂₃ : Fin T₃ → Bool := fun u₃ ↦ g.s₂ (caseCPhaseIIIEmb hT u₃)
  set s₂₄ : Fin T₄ → Bool := fun u₄ ↦ g.s₂ (caseCPhaseIVEmb hT u₄)
  set knownA : Fin (uncachedBitCount s₁₁) → Bool := fun j ↦ s₂₁ (caseCFalseEmb s₁₁ j)
  set knownSuper : Fin (T₂ + m₂) → Bool :=
    Fin.append (fun u₂ ↦ !s₁₂ u₂ || s₂₂ u₂) (fun ℓ ↦ !g.e₁ ℓ)
  let badA1 (A₁ : Fin T₁ → Fin m₁ → ZMod 2) : ℝ :=
    if ¬f2HasTrivialRestrictedKernel (fun _ ↦ true) A₁ g.e₂ then 1 else 0
  let badH2 (H₂ : Fin T₂ → Fin m₂ → ZMod 2) : ℝ :=
    if ¬f2HasTrivialRestrictedKernel (fun u₂ ↦ s₁₂ u₂ || s₂₂ u₂) H₂ g.e₁ then 1 else 0
  let badA3 (A₃ : Fin T₃ → Fin m₁ → ZMod 2) : ℝ :=
    if ¬f2HasTrivialRestrictedKernel s₁₃ A₃ (fun ℓ ↦ !g.e₂ ℓ) then 1 else 0
  let badG34 (p : (Fin T₃ → Fin (T₂ + m₂) → ZMod 2) × (Fin T₄ → Fin (T₂ + m₂) → ZMod 2)) : ℝ :=
    if ¬f2HasTrivialRestrictedKernel (Fin.append s₂₃ (arqAlignedActive s₁₄ s₂₄ knownA))
        (Fin.append p.1 (arqAlignMatrix s₁₄ s₂₄ knownA p.2)) knownSuper then 1 else 0
  have hpt (θ : CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂) :
      rx1ErrorIndicator
          (dnCaseCEnc hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITNonBlindEncoder
          (dnCaseCDec hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITBlockDecoder
          w₁ w₂ g +
        rx2ErrorIndicator
          (dnCaseCEnc hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITNonBlindEncoder
          (dnCaseCDec hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITBlockDecoder
          w₁ w₂ g ≤
        badA1 θ.1 + badA3 θ.2.2.1 + badG34 θ.2.2.2 + badH2 θ.2.1 := by
    have h1 : rx1ErrorIndicator
        (dnCaseCEnc hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITNonBlindEncoder
        (dnCaseCDec hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITBlockDecoder
        w₁ w₂ g ≤ badA1 θ.1 + badA3 θ.2.2.1 := by
      by_cases hk1 : f2HasTrivialRestrictedKernel (fun _ ↦ true) θ.1 g.e₂
      · by_cases hk3 : f2HasTrivialRestrictedKernel s₁₃ θ.2.2.1 (fun ℓ ↦ !g.e₂ ℓ)
        · rw [rx1ErrorIndicator_eq_zero_of_estimateW1 _ _ w₁ w₂ g
            (dnCaseC_estimateW1_eq hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2 w₁ w₂ g
              harq hk1 hk3)]
          simp [badA1, badA3, hk1, hk3]
        · have hle := rx1ErrorIndicator_le_one
            (dnCaseCEnc hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITNonBlindEncoder
            (dnCaseCDec hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITBlockDecoder
            w₁ w₂ g
          have hnn : 0 ≤ badA1 θ.1 := by simp [badA1, hk1]
          have hbad : badA3 θ.2.2.1 = 1 := by simp [badA3, hk3]
          linarith
      · have hle := rx1ErrorIndicator_le_one
          (dnCaseCEnc hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITNonBlindEncoder
          (dnCaseCDec hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITBlockDecoder
          w₁ w₂ g
        have hnn : 0 ≤ badA3 θ.2.2.1 := by dsimp [badA3]; split_ifs <;> norm_num
        have hbad : badA1 θ.1 = 1 := by simp [badA1, hk1]
        linarith
    have h2 : rx2ErrorIndicator
        (dnCaseCEnc hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITNonBlindEncoder
        (dnCaseCDec hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITBlockDecoder
        w₁ w₂ g ≤ badG34 θ.2.2.2 + badH2 θ.2.1 := by
      by_cases hkG : f2HasTrivialRestrictedKernel
          (Fin.append s₂₃ (arqAlignedActive s₁₄ s₂₄ knownA))
          (Fin.append θ.2.2.2.1 (arqAlignMatrix s₁₄ s₂₄ knownA θ.2.2.2.2)) knownSuper
      · by_cases hkH : f2HasTrivialRestrictedKernel (fun u₂ ↦ s₁₂ u₂ || s₂₂ u₂) θ.2.1 g.e₁
        · rw [rx2ErrorIndicator_eq_zero_of_estimateW2 _ _ w₁ w₂ g
            (dnCaseC_estimateW2_eq hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2 w₁ w₂ g hkG hkH)]
          simp [badG34, badH2, hkG, hkH]
        · have hle := rx2ErrorIndicator_le_one
            (dnCaseCEnc hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITNonBlindEncoder
            (dnCaseCDec hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITBlockDecoder
            w₁ w₂ g
          have hnn : 0 ≤ badG34 θ.2.2.2 := by simp [badG34, hkG]
          have hbad : badH2 θ.2.1 = 1 := by simp [badH2, hkH]
          linarith
      · have hle := rx2ErrorIndicator_le_one
          (dnCaseCEnc hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITNonBlindEncoder
          (dnCaseCDec hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITBlockDecoder
          w₁ w₂ g
        have hnn : 0 ≤ badH2 θ.2.1 := by dsimp [badH2]; split_ifs <;> norm_num
        have hbad : badG34 θ.2.2.2 = 1 := by simp [badG34, hkG]
        linarith
    linarith
  have hsum := Finset.sum_le_sum fun θ (_ : θ ∈ Finset.univ) ↦ hpt θ
  have hbA1 : (Fintype.card (CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂) : ℝ)⁻¹ *
      ∑ θ : CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂, badA1 θ.1 ≤ (1 / 2 : ℝ) ^ d := by
    rw [univ_avg_fst badA1]
    rcases hA1 with h0 | hd1
    · have hzero : ∑ A₁ : Fin T₁ → Fin m₁ → ZMod 2, badA1 A₁ = 0 :=
        Finset.sum_eq_zero fun A₁ _ ↦ by
          simp [badA1, f2HasTrivialRestrictedKernel_of_uncachedBitCount_zero _ A₁ g.e₂ h0]
      rw [hzero, mul_zero]; positivity
    · simp_rw [badA1, Finset.sum_boole]
      refine f2_random_matrix_kernel_failure_prob_le_pow (fun _ ↦ true) g.e₂ ?_
      simpa using hd1
  have hbA3 : (Fintype.card (CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂) : ℝ)⁻¹ *
      ∑ θ : CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂, badA3 θ.2.2.1 ≤ (1 / 2 : ℝ) ^ d := by
    rw [show (Fintype.card (CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂) : ℝ)⁻¹ *
        ∑ θ : CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂, badA3 θ.2.2.1 =
        (Fintype.card (Fin T₃ → Fin m₁ → ZMod 2) : ℝ)⁻¹ *
          ∑ A₃ : Fin T₃ → Fin m₁ → ZMod 2, badA3 A₃ from univ_avg_quad_3 badA3]
    rcases hA3 with h0 | hd3
    · have hunc : uncachedBitCount (fun ℓ ↦ !g.e₂ ℓ) = 0 := by
        simpa [uncachedBitCount_def, cachedBitCount_def] using h0
      have hzero : ∑ A₃ : Fin T₃ → Fin m₁ → ZMod 2, badA3 A₃ = 0 :=
        Finset.sum_eq_zero fun A₃ _ ↦ by
          simp [badA3,
            f2HasTrivialRestrictedKernel_of_uncachedBitCount_zero s₁₃ A₃ (fun ℓ ↦ !g.e₂ ℓ) hunc]
      rw [hzero, mul_zero]; positivity
    · simp_rw [badA3, Finset.sum_boole]
      refine f2_random_matrix_kernel_failure_prob_le_pow s₁₃ (fun ℓ ↦ !g.e₂ ℓ) ?_
      simpa [uncachedBitCount_def, cachedBitCount_def] using hd3
  have hbH2 : (Fintype.card (CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂) : ℝ)⁻¹ *
      ∑ θ : CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂, badH2 θ.2.1 ≤ (1 / 2 : ℝ) ^ d := by
    rw [show (Fintype.card (CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂) : ℝ)⁻¹ *
        ∑ θ : CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂, badH2 θ.2.1 =
        (Fintype.card (Fin T₂ → Fin m₂ → ZMod 2) : ℝ)⁻¹ *
          ∑ H₂ : Fin T₂ → Fin m₂ → ZMod 2, badH2 H₂ from univ_avg_quad_2 badH2]
    simp_rw [badH2, Finset.sum_boole]
    exact f2_random_matrix_kernel_failure_prob_le_pow (fun u₂ ↦ s₁₂ u₂ || s₂₂ u₂) g.e₁ hH2
  have hbG34 : (Fintype.card (CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂) : ℝ)⁻¹ *
      ∑ θ : CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂, badG34 θ.2.2.2 ≤ (1 / 2 : ℝ) ^ d := by
    rw [show (Fintype.card (CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂) : ℝ)⁻¹ *
        ∑ θ : CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂, badG34 θ.2.2.2 =
        (Fintype.card ((Fin T₃ → Fin (T₂ + m₂) → ZMod 2) ×
            (Fin T₄ → Fin (T₂ + m₂) → ZMod 2)) : ℝ)⁻¹ *
          ∑ G : (Fin T₃ → Fin (T₂ + m₂) → ZMod 2) ×
            (Fin T₄ → Fin (T₂ + m₂) → ZMod 2), badG34 G from univ_avg_quad_4 badG34]
    simp_rw [badG34, Finset.sum_boole]
    exact f2_two_block_aligned_kernel_failure_prob_le_pow s₂₃ s₁₄ s₂₄ knownA knownSuper hG34
  have havg : (Fintype.card (CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂) : ℝ)⁻¹ *
      ∑ θ : CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂,
        (rx1ErrorIndicator
            (dnCaseCEnc hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITNonBlindEncoder
            (dnCaseCDec hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITBlockDecoder
            w₁ w₂ g +
          rx2ErrorIndicator
            (dnCaseCEnc hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITNonBlindEncoder
            (dnCaseCDec hT θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).toDelayedCSITBlockDecoder
            w₁ w₂ g) ≤
      (Fintype.card (CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂) : ℝ)⁻¹ *
        ∑ θ : CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂,
          (badA1 θ.1 + badA3 θ.2.2.1 + badG34 θ.2.2.2 + badH2 θ.2.1) :=
    mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hrhs : (Fintype.card (CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂) : ℝ)⁻¹ *
      ∑ θ : CaseCCodebook T₁ T₂ T₃ T₄ m₁ m₂,
        (badA1 θ.1 + badA3 θ.2.2.1 + badG34 θ.2.2.2 + badH2 θ.2.1) ≤ 4 * (1 / 2 : ℝ) ^ d := by
    simp only [Finset.sum_add_distrib, mul_add]
    linarith
  exact havg.trans hrhs

end CaseCProtocol

end Papers.arxiv_2105_00323

end
