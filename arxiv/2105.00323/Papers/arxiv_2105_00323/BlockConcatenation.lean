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

public import Papers.arxiv_2105_00323.SingleUserBEC

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Block Concatenation and Sub-Block Error Marginalization

This module constructs concatenated blocklength-`n` (`k₁ + k₂ = n`) encoders and decoders across
the `arXiv:2105.00323v1` CSIT / cache-knowledge hierarchy and proves via coordinate-embedding
marginalization that the concatenated average block decoding error probabilities satisfy
`rx1AvgErrorProb_concat_le` and `rx2AvgErrorProb_concat_le`.

## Source correspondence

In `main.tex`:
- `\label{Section:Problem_BIC}` (lines 302–310) and `\label{Section:Achievability_NonBlind}`
  (lines 689–693): operational block concatenation for time-sharing of achievable rate pairs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-- Left time-index embedding `Fin k₁ ↪ Fin n` when `k₁ + k₂ = n`. -/
def blockEmbLeft {k₁ k₂ n : ℕ} (hk : k₁ + k₂ = n) : Fin k₁ ↪ Fin n :=
  ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j hij ↦ Fin.ext (Fin.mk.inj hij)⟩

/-- Right time-index embedding `Fin k₂ ↪ Fin n` when `k₁ + k₂ = n`. -/
def blockEmbRight {k₁ k₂ n : ℕ} (hk : k₁ + k₂ = n) : Fin k₂ ↪ Fin n :=
  ⟨fun j ↦ ⟨k₁ + j.1, by omega⟩, fun i j hij ↦ Fin.ext (by have := Fin.mk.inj hij; omega)⟩

/-- Left slice `Fin mA → α` of a vector on `Fin (mA + mB)`. -/
def blockSliceL {α : Type*} {mA mB : ℕ} (w : Fin (mA + mB) → α) : Fin mA → α :=
  fun i ↦ w (blockEmbLeft (k₂ := mB) rfl i)

/-- Right slice `Fin mB → α` of a vector on `Fin (mA + mB)`. -/
def blockSliceR {α : Type*} {mA mB : ℕ} (w : Fin (mA + mB) → α) : Fin mB → α :=
  fun j ↦ w (blockEmbRight (k₁ := mA) rfl j)

/-- Concatenation of `Fin mA → α` and `Fin mB → α` onto `Fin (mA + mB) → α`. -/
def blockJoinVec {α : Type*} {mA mB : ℕ} (u : Fin mA → α) (v : Fin mB → α) :
    Fin (mA + mB) → α :=
  fun i ↦ if h : i.1 < mA then u ⟨i.1, h⟩ else v ⟨i.1 - mA, by omega⟩

private lemma blockJoinVec_eq_of_slices {α : Type*} {mA mB : ℕ}
    {u : Fin mA → α} {v : Fin mB → α} {w : Fin (mA + mB) → α}
    (hL : u = blockSliceL w) (hR : v = blockSliceR w) :
    blockJoinVec u v = w := by
  subst hL hR
  ext i
  by_cases h : i.1 < mA
  · have heq : blockEmbLeft (k₂ := mB) rfl ⟨i.1, h⟩ = i := Fin.ext rfl
    simp [blockJoinVec, blockSliceL, h, heq]
  · have heq : blockEmbRight (k₁ := mA) rfl ⟨i.1 - mA, by omega⟩ = i :=
      Fin.ext (by change mA + (i.1 - mA) = i.1; omega)
    simp [blockJoinVec, blockSliceR, h, heq]

@[simp]
theorem blockSliceL_cachedMsg {mA mB : ℕ} (e : Fin (mA + mB) → Bool)
    (w : Fin (mA + mB) → ZMod 2) :
    blockSliceL (cachedMsg e w) = cachedMsg (blockSliceL e) (blockSliceL w) := by
  ext i; simp [blockSliceL]

@[simp]
theorem blockSliceR_cachedMsg {mA mB : ℕ} (e : Fin (mA + mB) → Bool)
    (w : Fin (mA + mB) → ZMod 2) :
    blockSliceR (cachedMsg e w) = cachedMsg (blockSliceR e) (blockSliceR w) := by
  ext j; simp [blockSliceR]

@[simp]
theorem blockSliceL_uncachedMsg {mA mB : ℕ} (e : Fin (mA + mB) → Bool)
    (w : Fin (mA + mB) → ZMod 2) :
    blockSliceL (uncachedMsg e w) = uncachedMsg (blockSliceL e) (blockSliceL w) := by
  ext i; simp [blockSliceL]

@[simp]
theorem blockSliceR_uncachedMsg {mA mB : ℕ} (e : Fin (mA + mB) → Bool)
    (w : Fin (mA + mB) → ZMod 2) :
    blockSliceR (uncachedMsg e w) = uncachedMsg (blockSliceR e) (blockSliceR w) := by
  ext j; simp [blockSliceR]

/-- Restriction of a strictly causal history on `Fin n` to the left sub-block `Fin k₁`. -/
def blockPrefixL {k₁ k₂ n : ℕ} (hk : k₁ + k₂ = n) {t : Fin n} (ht : t.1 < k₁)
    (sp : {ℓ : Fin n // ℓ < t} → Bool) : {ℓ : Fin k₁ // ℓ < (⟨t.1, ht⟩ : Fin k₁)} → Bool :=
  fun ℓ ↦ sp ⟨blockEmbLeft hk ℓ.1, ℓ.2⟩

/-- Restriction of a strictly causal history on `Fin n` to the right sub-block `Fin k₂`. -/
def blockPrefixR {k₁ k₂ n : ℕ} (hk : k₁ + k₂ = n) {t : Fin n} (ht : ¬(t.1 < k₁))
    (sp : {ℓ : Fin n // ℓ < t} → Bool) :
    {ℓ : Fin k₂ // ℓ < (⟨t.1 - k₁, by omega⟩ : Fin k₂)} → Bool :=
  fun ℓ ↦ sp ⟨blockEmbRight hk ℓ.1, by
    change k₁ + ℓ.1.1 < t.1
    have hlt : ℓ.1.1 < t.1 - k₁ := ℓ.2
    omega⟩

@[simp]
theorem blockPrefixL_statePrefix {k₁ k₂ n : ℕ} (hk : k₁ + k₂ = n) (s : Fin n → Bool)
    {t : Fin n} (ht : t.1 < k₁) :
    blockPrefixL hk ht (statePrefix s t) =
      statePrefix (fun i : Fin k₁ ↦ s (blockEmbLeft hk i)) ⟨t.1, ht⟩ := by
  ext ℓ; simp [blockPrefixL]

@[simp]
theorem blockPrefixR_statePrefix {k₁ k₂ n : ℕ} (hk : k₁ + k₂ = n) (s : Fin n → Bool)
    {t : Fin n} (ht : ¬(t.1 < k₁)) :
    blockPrefixR hk ht (statePrefix s t) =
      statePrefix (fun j : Fin k₂ ↦ s (blockEmbRight hk j)) ⟨t.1 - k₁, by omega⟩ := by
  ext ℓ; simp [blockPrefixR]

/-- Left sub-block projection of `GlobalStateCache`. -/
def blockSliceGL {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) : GlobalStateCache k₁ m₁A m₂A :=
  ⟨fun i ↦ g.s₁ (blockEmbLeft hk i),
   fun i ↦ g.s₂ (blockEmbLeft hk i),
   blockSliceL g.e₁, blockSliceL g.e₂⟩

@[simp]
theorem blockSliceGL_s1 {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (blockSliceGL hk g).s₁ = fun i ↦ g.s₁ (blockEmbLeft hk i) := by rfl

@[simp]
theorem blockSliceGL_s2 {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (blockSliceGL hk g).s₂ = fun i ↦ g.s₂ (blockEmbLeft hk i) := by rfl

@[simp]
theorem blockSliceGL_e1 {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (blockSliceGL hk g).e₁ = blockSliceL g.e₁ := by rfl

@[simp]
theorem blockSliceGL_e2 {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (blockSliceGL hk g).e₂ = blockSliceL g.e₂ := by rfl

/-- Right sub-block projection of `GlobalStateCache`. -/
def blockSliceGR {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) : GlobalStateCache k₂ m₁B m₂B :=
  ⟨fun j ↦ g.s₁ (blockEmbRight hk j),
   fun j ↦ g.s₂ (blockEmbRight hk j),
   blockSliceR g.e₁, blockSliceR g.e₂⟩

@[simp]
theorem blockSliceGR_s1 {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (blockSliceGR hk g).s₁ = fun j ↦ g.s₁ (blockEmbRight hk j) := by rfl

@[simp]
theorem blockSliceGR_s2 {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (blockSliceGR hk g).s₂ = fun j ↦ g.s₂ (blockEmbRight hk j) := by rfl

@[simp]
theorem blockSliceGR_e1 {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (blockSliceGR hk g).e₁ = blockSliceR g.e₁ := by rfl

@[simp]
theorem blockSliceGR_e2 {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (blockSliceGR hk g).e₂ = blockSliceR g.e₂ := by rfl

/-- Block concatenation of two `DelayedCSITNonBlindEncoder`s over `k₁ + k₂ = n`. -/
def concatDelayedEnc {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (encA : DelayedCSITNonBlindEncoder k₁ m₁A m₂A)
    (encB : DelayedCSITNonBlindEncoder k₂ m₁B m₂B) :
    DelayedCSITNonBlindEncoder n (m₁A + m₁B) (m₂A + m₂B) where
  encode t w₁c w₁u w₂c w₂u e₁ e₂ sp₁ sp₂ :=
    if ht : t.1 < k₁ then
      encA.encode ⟨t.1, ht⟩ (blockSliceL w₁c) (blockSliceL w₁u)
        (blockSliceL w₂c) (blockSliceL w₂u) (blockSliceL e₁) (blockSliceL e₂)
        (blockPrefixL hk ht sp₁) (blockPrefixL hk ht sp₂)
    else
      encB.encode ⟨t.1 - k₁, by omega⟩ (blockSliceR w₁c) (blockSliceR w₁u)
        (blockSliceR w₂c) (blockSliceR w₂u) (blockSliceR e₁) (blockSliceR e₂)
        (blockPrefixR hk ht sp₁) (blockPrefixR hk ht sp₂)

/-- Block concatenation of two `DelayedCSITBlockDecoder`s over `k₁ + k₂ = n`. -/
def concatDelayedDec {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (decA : DelayedCSITBlockDecoder k₁ m₁A m₂A)
    (decB : DelayedCSITBlockDecoder k₂ m₁B m₂B) :
    DelayedCSITBlockDecoder n (m₁A + m₁B) (m₂A + m₂B) where
  decode₁ y₁ s₁ s₂ w₂c e₁ e₂ :=
    blockJoinVec
      (decA.decode₁ (fun i ↦ y₁ (blockEmbLeft hk i)) (fun i ↦ s₁ (blockEmbLeft hk i))
        (fun i ↦ s₂ (blockEmbLeft hk i)) (blockSliceL w₂c) (blockSliceL e₁) (blockSliceL e₂))
      (decB.decode₁ (fun j ↦ y₁ (blockEmbRight hk j)) (fun j ↦ s₁ (blockEmbRight hk j))
        (fun j ↦ s₂ (blockEmbRight hk j)) (blockSliceR w₂c) (blockSliceR e₁) (blockSliceR e₂))
  decode₂ y₂ s₁ s₂ w₁c e₁ e₂ :=
    blockJoinVec
      (decA.decode₂ (fun i ↦ y₂ (blockEmbLeft hk i)) (fun i ↦ s₁ (blockEmbLeft hk i))
        (fun i ↦ s₂ (blockEmbLeft hk i)) (blockSliceL w₁c) (blockSliceL e₁) (blockSliceL e₂))
      (decB.decode₂ (fun j ↦ y₂ (blockEmbRight hk j)) (fun j ↦ s₁ (blockEmbRight hk j))
        (fun j ↦ s₂ (blockEmbRight hk j)) (blockSliceR w₁c) (blockSliceR e₁) (blockSliceR e₂))

/-- Pointwise evaluation of `(concatDelayedEnc hk encA encB).transmittedWord` in terms of the two
sub-block `transmittedWord`s. -/
theorem concatDelayedEnc_transmittedWord_apply {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (encA : DelayedCSITNonBlindEncoder k₁ m₁A m₂A)
    (encB : DelayedCSITNonBlindEncoder k₂ m₁B m₂B)
    (w₁ : Fin (m₁A + m₁B) → ZMod 2) (w₂ : Fin (m₂A + m₂B) → ZMod 2)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) (t : Fin n) :
    (concatDelayedEnc hk encA encB).transmittedWord w₁ w₂ g t =
      if ht : t.1 < k₁ then
        encA.transmittedWord (blockSliceL w₁) (blockSliceL w₂) (blockSliceGL hk g) ⟨t.1, ht⟩
      else
        encB.transmittedWord (blockSliceR w₁) (blockSliceR w₂) (blockSliceGR hk g)
          ⟨t.1 - k₁, by omega⟩ := by
  by_cases ht : t.1 < k₁ <;> simp [concatDelayedEnc, ht]

private lemma tx_concat_left {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (encA : DelayedCSITNonBlindEncoder k₁ m₁A m₂A)
    (encB : DelayedCSITNonBlindEncoder k₂ m₁B m₂B)
    (w₁ : Fin (m₁A + m₁B) → ZMod 2) (w₂ : Fin (m₂A + m₂B) → ZMod 2)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (fun i : Fin k₁ ↦
      (concatDelayedEnc hk encA encB).transmittedWord w₁ w₂ g (blockEmbLeft hk i)) =
      encA.transmittedWord (blockSliceL w₁) (blockSliceL w₂) (blockSliceGL hk g) := by
  ext i
  rw [concatDelayedEnc_transmittedWord_apply]
  have hi : (blockEmbLeft hk i).1 < k₁ := i.2
  simp only [hi, ↓reduceDIte]
  rfl

private lemma tx_concat_right {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (encA : DelayedCSITNonBlindEncoder k₁ m₁A m₂A)
    (encB : DelayedCSITNonBlindEncoder k₂ m₁B m₂B)
    (w₁ : Fin (m₁A + m₁B) → ZMod 2) (w₂ : Fin (m₂A + m₂B) → ZMod 2)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (fun j : Fin k₂ ↦
      (concatDelayedEnc hk encA encB).transmittedWord w₁ w₂ g (blockEmbRight hk j)) =
      encB.transmittedWord (blockSliceR w₁) (blockSliceR w₂) (blockSliceGR hk g) := by
  ext j
  rw [concatDelayedEnc_transmittedWord_apply]
  have hj : ¬((blockEmbRight hk j).1 < k₁) := by
    change ¬(k₁ + j.1 < k₁)
    omega
  simp only [hj, ↓reduceDIte]
  congr 1
  apply Fin.ext
  change k₁ + j.1 - k₁ = j.1
  omega

private lemma blockErasureOutput_comp {k n : ℕ} (emb : Fin k → Fin n) (s : Fin n → Bool)
    (x : Fin n → ZMod 2) :
    (fun i ↦ blockErasureOutput s x (emb i)) =
      blockErasureOutput (fun i ↦ s (emb i)) (fun i ↦ x (emb i)) := by
  ext i; simp

theorem concatDelayedDec_estimateW1_eq {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (decA : DelayedCSITBlockDecoder k₁ m₁A m₂A)
    (decB : DelayedCSITBlockDecoder k₂ m₁B m₂B)
    (x : Fin n → ZMod 2) (w₂ : Fin (m₂A + m₂B) → ZMod 2)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (concatDelayedDec hk decA decB).estimateW1 x w₂ g =
      blockJoinVec
        (decA.estimateW1 (fun i ↦ x (blockEmbLeft hk i)) (blockSliceL w₂) (blockSliceGL hk g))
        (decB.estimateW1 (fun j ↦ x (blockEmbRight hk j))
          (blockSliceR w₂) (blockSliceGR hk g)) := by
  repeat rw [DelayedCSITBlockDecoder.estimateW1_def]
  dsimp only [concatDelayedDec]
  rw [blockErasureOutput_comp, blockErasureOutput_comp, blockSliceL_cachedMsg,
    blockSliceR_cachedMsg]
  rfl

theorem concatDelayedDec_estimateW2_eq {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (decA : DelayedCSITBlockDecoder k₁ m₁A m₂A)
    (decB : DelayedCSITBlockDecoder k₂ m₁B m₂B)
    (x : Fin n → ZMod 2) (w₁ : Fin (m₁A + m₁B) → ZMod 2)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (concatDelayedDec hk decA decB).estimateW2 x w₁ g =
      blockJoinVec
        (decA.estimateW2 (fun i ↦ x (blockEmbLeft hk i)) (blockSliceL w₁) (blockSliceGL hk g))
        (decB.estimateW2 (fun j ↦ x (blockEmbRight hk j))
          (blockSliceR w₁) (blockSliceGR hk g)) := by
  repeat rw [DelayedCSITBlockDecoder.estimateW2_def]
  dsimp only [concatDelayedDec]
  rw [blockErasureOutput_comp, blockErasureOutput_comp, blockSliceL_cachedMsg,
    blockSliceR_cachedMsg]
  rfl

/-- Block concatenation of two `NoCSITBlockDecoder`s over `k₁ + k₂ = n`. -/
def concatNoCSITDec {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (decA : NoCSITBlockDecoder k₁ m₁A m₂A) (decB : NoCSITBlockDecoder k₂ m₁B m₂B) :
    NoCSITBlockDecoder n (m₁A + m₁B) (m₂A + m₂B) where
  decode₁ y₁ s₁ w₂c e₁ e₂ :=
    blockJoinVec
      (decA.decode₁ (fun i ↦ y₁ (blockEmbLeft hk i)) (fun i ↦ s₁ (blockEmbLeft hk i))
        (blockSliceL w₂c) (blockSliceL e₁) (blockSliceL e₂))
      (decB.decode₁ (fun j ↦ y₁ (blockEmbRight hk j)) (fun j ↦ s₁ (blockEmbRight hk j))
        (blockSliceR w₂c) (blockSliceR e₁) (blockSliceR e₂))
  decode₂ y₂ s₂ w₁c e₁ e₂ :=
    blockJoinVec
      (decA.decode₂ (fun i ↦ y₂ (blockEmbLeft hk i)) (fun i ↦ s₂ (blockEmbLeft hk i))
        (blockSliceL w₁c) (blockSliceL e₁) (blockSliceL e₂))
      (decB.decode₂ (fun j ↦ y₂ (blockEmbRight hk j)) (fun j ↦ s₂ (blockEmbRight hk j))
        (blockSliceR w₁c) (blockSliceR e₁) (blockSliceR e₂))

theorem concatNoCSITDec_estimateW1 {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (dA : NoCSITBlockDecoder k₁ m₁A m₂A) (dB : NoCSITBlockDecoder k₂ m₁B m₂B)
    (x : Fin n → ZMod 2) (w₂ : Fin (m₂A + m₂B) → ZMod 2)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (concatNoCSITDec hk dA dB).toDelayedCSITBlockDecoder.estimateW1 x w₂ g =
      (concatDelayedDec hk dA.toDelayedCSITBlockDecoder dB.toDelayedCSITBlockDecoder).estimateW1
        x w₂ g := by
  rw [NoCSITBlockDecoder.estimateW1_toDelayedCSITBlockDecoder, concatDelayedDec_estimateW1_eq]
  repeat rw [NoCSITBlockDecoder.estimateW1_toDelayedCSITBlockDecoder]
  repeat rw [NoCSITBlockDecoder.estimateW1_def]
  dsimp only [concatNoCSITDec]
  rw [blockErasureOutput_comp, blockErasureOutput_comp, blockSliceL_cachedMsg,
    blockSliceR_cachedMsg]
  rfl

theorem concatNoCSITDec_estimateW2 {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (dA : NoCSITBlockDecoder k₁ m₁A m₂A) (dB : NoCSITBlockDecoder k₂ m₁B m₂B)
    (x : Fin n → ZMod 2) (w₁ : Fin (m₁A + m₁B) → ZMod 2)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (concatNoCSITDec hk dA dB).toDelayedCSITBlockDecoder.estimateW2 x w₁ g =
      (concatDelayedDec hk dA.toDelayedCSITBlockDecoder dB.toDelayedCSITBlockDecoder).estimateW2
        x w₁ g := by
  rw [NoCSITBlockDecoder.estimateW2_toDelayedCSITBlockDecoder, concatDelayedDec_estimateW2_eq]
  repeat rw [NoCSITBlockDecoder.estimateW2_toDelayedCSITBlockDecoder]
  repeat rw [NoCSITBlockDecoder.estimateW2_def]
  dsimp only [concatNoCSITDec]
  rw [blockErasureOutput_comp, blockErasureOutput_comp, blockSliceL_cachedMsg,
    blockSliceR_cachedMsg]
  rfl

/-- Block concatenation of two `OneSidedDelayedCSITBlockDecoder`s over `k₁ + k₂ = n`. -/
def concatOneSidedDec {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (decA : OneSidedDelayedCSITBlockDecoder k₁ m₁A m₂A)
    (decB : OneSidedDelayedCSITBlockDecoder k₂ m₁B m₂B) :
    OneSidedDelayedCSITBlockDecoder n (m₁A + m₁B) (m₂A + m₂B) where
  decode₁ y₁ s₁ w₂c e₁ e₂ :=
    blockJoinVec
      (decA.decode₁ (fun i ↦ y₁ (blockEmbLeft hk i)) (fun i ↦ s₁ (blockEmbLeft hk i))
        (blockSliceL w₂c) (blockSliceL e₁) (blockSliceL e₂))
      (decB.decode₁ (fun j ↦ y₁ (blockEmbRight hk j)) (fun j ↦ s₁ (blockEmbRight hk j))
        (blockSliceR w₂c) (blockSliceR e₁) (blockSliceR e₂))
  decode₂ y₂ s₁ s₂ w₁c e₁ e₂ :=
    blockJoinVec
      (decA.decode₂ (fun i ↦ y₂ (blockEmbLeft hk i)) (fun i ↦ s₁ (blockEmbLeft hk i))
        (fun i ↦ s₂ (blockEmbLeft hk i)) (blockSliceL w₁c) (blockSliceL e₁) (blockSliceL e₂))
      (decB.decode₂ (fun j ↦ y₂ (blockEmbRight hk j)) (fun j ↦ s₁ (blockEmbRight hk j))
        (fun j ↦ s₂ (blockEmbRight hk j)) (blockSliceR w₁c) (blockSliceR e₁) (blockSliceR e₂))

theorem concatOneSidedDec_estimateW1 {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (dA : OneSidedDelayedCSITBlockDecoder k₁ m₁A m₂A)
    (dB : OneSidedDelayedCSITBlockDecoder k₂ m₁B m₂B)
    (x : Fin n → ZMod 2) (w₂ : Fin (m₂A + m₂B) → ZMod 2)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (concatOneSidedDec hk dA dB).toDelayedCSITBlockDecoder.estimateW1 x w₂ g =
      (concatDelayedDec hk dA.toDelayedCSITBlockDecoder dB.toDelayedCSITBlockDecoder).estimateW1
        x w₂ g := by
  rw [OneSidedDelayedCSITBlockDecoder.estimateW1_toDelayedCSITBlockDecoder,
    concatDelayedDec_estimateW1_eq]
  repeat rw [OneSidedDelayedCSITBlockDecoder.estimateW1_toDelayedCSITBlockDecoder]
  repeat rw [OneSidedDelayedCSITBlockDecoder.estimateW1_def]
  dsimp only [concatOneSidedDec]
  rw [blockErasureOutput_comp, blockErasureOutput_comp, blockSliceL_cachedMsg,
    blockSliceR_cachedMsg]
  rfl

theorem concatOneSidedDec_estimateW2 {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (dA : OneSidedDelayedCSITBlockDecoder k₁ m₁A m₂A)
    (dB : OneSidedDelayedCSITBlockDecoder k₂ m₁B m₂B)
    (x : Fin n → ZMod 2) (w₁ : Fin (m₁A + m₁B) → ZMod 2)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    (concatOneSidedDec hk dA dB).toDelayedCSITBlockDecoder.estimateW2 x w₁ g =
      (concatDelayedDec hk dA.toDelayedCSITBlockDecoder dB.toDelayedCSITBlockDecoder).estimateW2
        x w₁ g := by
  rw [OneSidedDelayedCSITBlockDecoder.estimateW2_toDelayedCSITBlockDecoder,
    concatDelayedDec_estimateW2_eq]
  repeat rw [OneSidedDelayedCSITBlockDecoder.estimateW2_toDelayedCSITBlockDecoder]
  repeat rw [OneSidedDelayedCSITBlockDecoder.estimateW2_def]
  dsimp only [concatOneSidedDec]
  rw [blockErasureOutput_comp, blockErasureOutput_comp, blockSliceL_cachedMsg,
    blockSliceR_cachedMsg]
  rfl

private lemma rx1ErrorIndicator_concat_le {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (encA : DelayedCSITNonBlindEncoder k₁ m₁A m₂A)
    (encB : DelayedCSITNonBlindEncoder k₂ m₁B m₂B)
    (decA : DelayedCSITBlockDecoder k₁ m₁A m₂A)
    (decB : DelayedCSITBlockDecoder k₂ m₁B m₂B)
    (w₁ : Fin (m₁A + m₁B) → ZMod 2) (w₂ : Fin (m₂A + m₂B) → ZMod 2)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    rx1ErrorIndicator (concatDelayedEnc hk encA encB) (concatDelayedDec hk decA decB) w₁ w₂ g ≤
      rx1ErrorIndicator encA decA (blockSliceL w₁) (blockSliceL w₂) (blockSliceGL hk g) +
        rx1ErrorIndicator encB decB (blockSliceR w₁) (blockSliceR w₂) (blockSliceGR hk g) := by
  by_cases hA : decA.estimateW1
      (encA.transmittedWord (blockSliceL w₁) (blockSliceL w₂) (blockSliceGL hk g))
      (blockSliceL w₂) (blockSliceGL hk g) = blockSliceL w₁
  · by_cases hB : decB.estimateW1
        (encB.transmittedWord (blockSliceR w₁) (blockSliceR w₂) (blockSliceGR hk g))
        (blockSliceR w₂) (blockSliceGR hk g) = blockSliceR w₁
    · have hAB : (concatDelayedDec hk decA decB).estimateW1
          ((concatDelayedEnc hk encA encB).transmittedWord w₁ w₂ g) w₂ g = w₁ := by
        rw [concatDelayedDec_estimateW1_eq, tx_concat_left, tx_concat_right]
        exact blockJoinVec_eq_of_slices hA hB
      rw [rx1ErrorIndicator_eq_zero_of_estimateW1 _ _ _ _ _ hAB,
        rx1ErrorIndicator_eq_zero_of_estimateW1 _ _ _ _ _ hA,
        rx1ErrorIndicator_eq_zero_of_estimateW1 _ _ _ _ _ hB, add_zero]
    · rw [rx1ErrorIndicator_def (dec := decB)]
      simp only [hB, ne_eq, not_false_eq_true, ↓reduceIte]
      linarith [rx1ErrorIndicator_le_one (concatDelayedEnc hk encA encB)
        (concatDelayedDec hk decA decB) w₁ w₂ g,
        rx1ErrorIndicator_nonneg encA decA (blockSliceL w₁) (blockSliceL w₂) (blockSliceGL hk g)]
  · rw [rx1ErrorIndicator_def (dec := decA)]
    simp only [hA, ne_eq, not_false_eq_true, ↓reduceIte]
    linarith [rx1ErrorIndicator_le_one (concatDelayedEnc hk encA encB)
      (concatDelayedDec hk decA decB) w₁ w₂ g,
      rx1ErrorIndicator_nonneg encB decB (blockSliceR w₁) (blockSliceR w₂) (blockSliceGR hk g)]

private lemma rx2ErrorIndicator_concat_le {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (encA : DelayedCSITNonBlindEncoder k₁ m₁A m₂A)
    (encB : DelayedCSITNonBlindEncoder k₂ m₁B m₂B)
    (decA : DelayedCSITBlockDecoder k₁ m₁A m₂A)
    (decB : DelayedCSITBlockDecoder k₂ m₁B m₂B)
    (w₁ : Fin (m₁A + m₁B) → ZMod 2) (w₂ : Fin (m₂A + m₂B) → ZMod 2)
    (g : GlobalStateCache n (m₁A + m₁B) (m₂A + m₂B)) :
    rx2ErrorIndicator (concatDelayedEnc hk encA encB) (concatDelayedDec hk decA decB) w₁ w₂ g ≤
      rx2ErrorIndicator encA decA (blockSliceL w₁) (blockSliceL w₂) (blockSliceGL hk g) +
        rx2ErrorIndicator encB decB (blockSliceR w₁) (blockSliceR w₂) (blockSliceGR hk g) := by
  by_cases hA : decA.estimateW2
      (encA.transmittedWord (blockSliceL w₁) (blockSliceL w₂) (blockSliceGL hk g))
      (blockSliceL w₁) (blockSliceGL hk g) = blockSliceL w₂
  · by_cases hB : decB.estimateW2
        (encB.transmittedWord (blockSliceR w₁) (blockSliceR w₂) (blockSliceGR hk g))
        (blockSliceR w₁) (blockSliceGR hk g) = blockSliceR w₂
    · have hAB : (concatDelayedDec hk decA decB).estimateW2
          ((concatDelayedEnc hk encA encB).transmittedWord w₁ w₂ g) w₁ g = w₂ := by
        rw [concatDelayedDec_estimateW2_eq, tx_concat_left, tx_concat_right]
        exact blockJoinVec_eq_of_slices hA hB
      rw [rx2ErrorIndicator_eq_zero_of_estimateW2 _ _ _ _ _ hAB,
        rx2ErrorIndicator_eq_zero_of_estimateW2 _ _ _ _ _ hA,
        rx2ErrorIndicator_eq_zero_of_estimateW2 _ _ _ _ _ hB, add_zero]
    · rw [rx2ErrorIndicator_def (dec := decB)]
      simp only [hB, ne_eq, not_false_eq_true, ↓reduceIte]
      linarith [rx2ErrorIndicator_le_one (concatDelayedEnc hk encA encB)
        (concatDelayedDec hk decA decB) w₁ w₂ g,
        rx2ErrorIndicator_nonneg encA decA (blockSliceL w₁) (blockSliceL w₂) (blockSliceGL hk g)]
  · rw [rx2ErrorIndicator_def (dec := decA)]
    simp only [hA, ne_eq, not_false_eq_true, ↓reduceIte]
    linarith [rx2ErrorIndicator_le_one (concatDelayedEnc hk encA encB)
      (concatDelayedDec hk decA decB) w₁ w₂ g,
      rx2ErrorIndicator_nonneg encB decB (blockSliceR w₁) (blockSliceR w₂) (blockSliceGR hk g)]

private lemma sum_uniform_prod_comp_emb {m₁ m₁' m₂ m₂' : ℕ}
    (embM1 : Fin m₁' ↪ Fin m₁) (embM2 : Fin m₂' ↪ Fin m₂)
    (ψ : (Fin m₁' → ZMod 2) → (Fin m₂' → ZMod 2) → ℝ) :
    (Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) : ℝ)⁻¹ *
      ∑ w : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2),
        ψ (fun i ↦ w.1 (embM1 i)) (fun j ↦ w.2 (embM2 j)) =
    (Fintype.card ((Fin m₁' → ZMod 2) × (Fin m₂' → ZMod 2)) : ℝ)⁻¹ *
      ∑ w' : (Fin m₁' → ZMod 2) × (Fin m₂' → ZMod 2), ψ w'.1 w'.2 := by
  rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_inv, mul_inv,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [mul_assoc, Finset.mul_sum]
  have h1 (w₁ : Fin m₁ → ZMod 2) :
      (Fintype.card (Fin m₂ → ZMod 2) : ℝ)⁻¹ *
        ∑ w₂ : Fin m₂ → ZMod 2, ψ (fun i ↦ w₁ (embM1 i)) (fun j ↦ w₂ (embM2 j)) =
      (Fintype.card (Fin m₂' → ZMod 2) : ℝ)⁻¹ *
        ∑ u₂ : Fin m₂' → ZMod 2, ψ (fun i ↦ w₁ (embM1 i)) u₂ :=
    sum_uniform_zmod2_comp_emb embM2 (fun u₂ ↦ ψ (fun i ↦ w₁ (embM1 i)) u₂)
  simp_rw [h1]
  have h2 := sum_uniform_zmod2_comp_emb embM1
    (fun u₁ : Fin m₁' → ZMod 2 ↦
      (Fintype.card (Fin m₂' → ZMod 2) : ℝ)⁻¹ * ∑ u₂ : Fin m₂' → ZMod 2, ψ u₁ u₂)
  rw [h2, ← Finset.mul_sum, ← mul_assoc]

private lemma avg_comp_emb {n k m₁ m₁' m₂ m₂' : ℕ}
    (embT : Fin k ↪ Fin n) (embM1 : Fin m₁' ↪ Fin m₁) (embM2 : Fin m₂' ↪ Fin m₂)
    (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (Φ : (Fin m₁' → ZMod 2) → (Fin m₂' → ZMod 2) → GlobalStateCache k m₁' m₂' → ℝ) :
    (Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) : ℝ)⁻¹ *
      ∑ w : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2),
        ∑ g : GlobalStateCache n m₁ m₂,
          (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal *
            Φ (fun i ↦ w.1 (embM1 i)) (fun j ↦ w.2 (embM2 j))
              ⟨fun t ↦ g.s₁ (embT t), fun t ↦ g.s₂ (embT t),
               fun j ↦ g.e₁ (embM2 j), fun i ↦ g.e₂ (embM1 i)⟩ =
    (Fintype.card ((Fin m₁' → ZMod 2) × (Fin m₂' → ZMod 2)) : ℝ)⁻¹ *
      ∑ w' : (Fin m₁' → ZMod 2) × (Fin m₂' → ZMod 2),
        ∑ g' : GlobalStateCache k m₁' m₂',
          (globalStateCachePMF k m₁' m₂' δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g').toReal * Φ w'.1 w'.2 g' := by
  have hg_marg (u₁ : Fin m₁' → ZMod 2) (u₂ : Fin m₂' → ZMod 2) :
      ∑ g : GlobalStateCache n m₁ m₂,
        (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal *
          Φ u₁ u₂ ⟨fun t ↦ g.s₁ (embT t), fun t ↦ g.s₂ (embT t),
            fun j ↦ g.e₁ (embM2 j), fun i ↦ g.e₂ (embM1 i)⟩ =
      ∑ g' : GlobalStateCache k m₁' m₂',
        (globalStateCachePMF k m₁' m₂' δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g').toReal * Φ u₁ u₂ g' := by
    rw [sum_globalStateCachePMF_eq
      (F := fun s₁ s₂ e₁ e₂ ↦ Φ u₁ u₂ ⟨fun t ↦ s₁ (embT t), fun t ↦ s₂ (embT t),
        fun j ↦ e₁ (embM2 j), fun i ↦ e₂ (embM1 i)⟩)]
    have he₂ (s₁ s₂ : Fin n → Bool) (e₁ : Fin m₂ → Bool) :
        ∑ e₂, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 e₂).toReal *
          Φ u₁ u₂ ⟨fun t ↦ s₁ (embT t), fun t ↦ s₂ (embT t),
            fun j ↦ e₁ (embM2 j), fun i ↦ e₂ (embM1 i)⟩ =
        ∑ e₂', (iidBernoulliPMF m₁' ε₂ hε₂0 hε₂1 e₂').toReal *
          Φ u₁ u₂ ⟨fun t ↦ s₁ (embT t), fun t ↦ s₂ (embT t),
            fun j ↦ e₁ (embM2 j), e₂'⟩ := by
      simp_rw [iidBernoulliPMF_def]
      exact sum_pmf_pi_const_comp_emb (bernoulliBoolPMF ε₂ hε₂0 hε₂1) embM1
        (fun e₂' ↦ Φ u₁ u₂ ⟨fun t ↦ s₁ (embT t), fun t ↦ s₂ (embT t),
          fun j ↦ e₁ (embM2 j), e₂'⟩)
    simp_rw [he₂]
    have he₁ (s₁ s₂ : Fin n → Bool) :
        ∑ e₁, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1 e₁).toReal *
          ∑ e₂', (iidBernoulliPMF m₁' ε₂ hε₂0 hε₂1 e₂').toReal *
            Φ u₁ u₂ ⟨fun t ↦ s₁ (embT t), fun t ↦ s₂ (embT t),
              fun j ↦ e₁ (embM2 j), e₂'⟩ =
        ∑ e₁', (iidBernoulliPMF m₂' ε₁ hε₁0 hε₁1 e₁').toReal *
          ∑ e₂', (iidBernoulliPMF m₁' ε₂ hε₂0 hε₂1 e₂').toReal *
            Φ u₁ u₂ ⟨fun t ↦ s₁ (embT t), fun t ↦ s₂ (embT t), e₁', e₂'⟩ := by
      simp_rw [iidBernoulliPMF_def]
      exact sum_pmf_pi_const_comp_emb (bernoulliBoolPMF ε₁ hε₁0 hε₁1) embM2
        (fun e₁' ↦ ∑ e₂', (PMF.pi (fun _ ↦ bernoulliBoolPMF ε₂ hε₂0 hε₂1) e₂').toReal *
          Φ u₁ u₂ ⟨fun t ↦ s₁ (embT t), fun t ↦ s₂ (embT t), e₁', e₂'⟩)
    simp_rw [he₁]
    have hs₂ (s₁ : Fin n → Bool) :
        ∑ s₂, (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1 s₂).toReal *
          ∑ e₁', (iidBernoulliPMF m₂' ε₁ hε₁0 hε₁1 e₁').toReal *
            ∑ e₂', (iidBernoulliPMF m₁' ε₂ hε₂0 hε₂1 e₂').toReal *
              Φ u₁ u₂ ⟨fun t ↦ s₁ (embT t), fun t ↦ s₂ (embT t), e₁', e₂'⟩ =
        ∑ s₂', (iidBernoulliPMF k δ₂ hδ₂0 hδ₂1 s₂').toReal *
          ∑ e₁', (iidBernoulliPMF m₂' ε₁ hε₁0 hε₁1 e₁').toReal *
            ∑ e₂', (iidBernoulliPMF m₁' ε₂ hε₂0 hε₂1 e₂').toReal *
              Φ u₁ u₂ ⟨fun t ↦ s₁ (embT t), s₂', e₁', e₂'⟩ := by
      simp_rw [iidBernoulliPMF_def]
      exact sum_pmf_pi_const_comp_emb (bernoulliBoolPMF δ₂ hδ₂0 hδ₂1) embT
        (fun s₂' ↦ ∑ e₁', (PMF.pi (fun _ ↦ bernoulliBoolPMF ε₁ hε₁0 hε₁1) e₁').toReal *
          ∑ e₂', (PMF.pi (fun _ ↦ bernoulliBoolPMF ε₂ hε₂0 hε₂1) e₂').toReal *
            Φ u₁ u₂ ⟨fun t ↦ s₁ (embT t), s₂', e₁', e₂'⟩)
    simp_rw [hs₂]
    have hs₁ :
        ∑ s₁, (iidBernoulliPMF n δ₁ hδ₁0 hδ₁1 s₁).toReal *
          ∑ s₂', (iidBernoulliPMF k δ₂ hδ₂0 hδ₂1 s₂').toReal *
            ∑ e₁', (iidBernoulliPMF m₂' ε₁ hε₁0 hε₁1 e₁').toReal *
              ∑ e₂', (iidBernoulliPMF m₁' ε₂ hε₂0 hε₂1 e₂').toReal *
                Φ u₁ u₂ ⟨fun t ↦ s₁ (embT t), s₂', e₁', e₂'⟩ =
        ∑ s₁', (iidBernoulliPMF k δ₁ hδ₁0 hδ₁1 s₁').toReal *
          ∑ s₂', (iidBernoulliPMF k δ₂ hδ₂0 hδ₂1 s₂').toReal *
            ∑ e₁', (iidBernoulliPMF m₂' ε₁ hε₁0 hε₁1 e₁').toReal *
              ∑ e₂', (iidBernoulliPMF m₁' ε₂ hε₂0 hε₂1 e₂').toReal *
                Φ u₁ u₂ ⟨s₁', s₂', e₁', e₂'⟩ := by
      simp_rw [iidBernoulliPMF_def]
      exact sum_pmf_pi_const_comp_emb (bernoulliBoolPMF δ₁ hδ₁0 hδ₁1) embT
        (fun s₁' ↦ ∑ s₂', (PMF.pi (fun _ ↦ bernoulliBoolPMF δ₂ hδ₂0 hδ₂1) s₂').toReal *
          ∑ e₁', (PMF.pi (fun _ ↦ bernoulliBoolPMF ε₁ hε₁0 hε₁1) e₁').toReal *
            ∑ e₂', (PMF.pi (fun _ ↦ bernoulliBoolPMF ε₂ hε₂0 hε₂1) e₂').toReal *
              Φ u₁ u₂ ⟨s₁', s₂', e₁', e₂'⟩)
    rw [hs₁,
      ← sum_globalStateCachePMF_eq (F := fun s₁' s₂' e₁' e₂' ↦ Φ u₁ u₂ ⟨s₁', s₂', e₁', e₂'⟩)]
  simp_rw [hg_marg]
  exact sum_uniform_prod_comp_emb embM1 embM2 fun u₁ u₂ ↦
    ∑ g' : GlobalStateCache k m₁' m₂',
      (globalStateCachePMF k m₁' m₂' δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g').toReal * Φ u₁ u₂ g'

/-- Receiver 1 average decoding error of a concatenated code is bounded by the sum of the two
sub-block average decoding errors. -/
theorem rx1AvgErrorProb_concat_le {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (encA : DelayedCSITNonBlindEncoder k₁ m₁A m₂A)
    (encB : DelayedCSITNonBlindEncoder k₂ m₁B m₂B)
    (decA : DelayedCSITBlockDecoder k₁ m₁A m₂A)
    (decB : DelayedCSITBlockDecoder k₂ m₁B m₂B)
    (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    rx1AvgErrorProb (concatDelayedEnc hk encA encB) (concatDelayedDec hk decA decB)
      δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ≤
    rx1AvgErrorProb encA decA δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 +
      rx1AvgErrorProb encB decB δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  rw [rx1AvgErrorProb_def, rx1AvgErrorProb_def, rx1AvgErrorProb_def]
  simp_rw [rx1CondErrorProb_def]
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun g _ ↦
      mul_le_mul_of_nonneg_left
        (rx1ErrorIndicator_concat_le hk encA encB decA decB w.1 w.2 g) ENNReal.toReal_nonneg)
    (inv_nonneg.mpr (Nat.cast_nonneg _))) ?_
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
  refine le_of_eq (congr_arg₂ (· + ·) ?_ ?_)
  · exact avg_comp_emb (blockEmbLeft hk) (blockEmbLeft (k₂ := m₁B) rfl)
      (blockEmbLeft (k₂ := m₂B) rfl) δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 (rx1ErrorIndicator encA decA)
  · exact avg_comp_emb (blockEmbRight hk) (blockEmbRight (k₁ := m₁A) rfl)
      (blockEmbRight (k₁ := m₂A) rfl) δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 (rx1ErrorIndicator encB decB)

/-- Receiver 2 average decoding error of a concatenated code is bounded by the sum of the two
sub-block average decoding errors. -/
theorem rx2AvgErrorProb_concat_le {k₁ k₂ n m₁A m₁B m₂A m₂B : ℕ} (hk : k₁ + k₂ = n)
    (encA : DelayedCSITNonBlindEncoder k₁ m₁A m₂A)
    (encB : DelayedCSITNonBlindEncoder k₂ m₁B m₂B)
    (decA : DelayedCSITBlockDecoder k₁ m₁A m₂A)
    (decB : DelayedCSITBlockDecoder k₂ m₁B m₂B)
    (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    rx2AvgErrorProb (concatDelayedEnc hk encA encB) (concatDelayedDec hk decA decB)
      δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ≤
    rx2AvgErrorProb encA decA δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 +
      rx2AvgErrorProb encB decB δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  rw [rx2AvgErrorProb_def, rx2AvgErrorProb_def, rx2AvgErrorProb_def]
  simp_rw [rx2CondErrorProb_def]
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun g _ ↦
      mul_le_mul_of_nonneg_left
        (rx2ErrorIndicator_concat_le hk encA encB decA decB w.1 w.2 g) ENNReal.toReal_nonneg)
    (inv_nonneg.mpr (Nat.cast_nonneg _))) ?_
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
  refine le_of_eq (congr_arg₂ (· + ·) ?_ ?_)
  · exact avg_comp_emb (blockEmbLeft hk) (blockEmbLeft (k₂ := m₁B) rfl)
      (blockEmbLeft (k₂ := m₂B) rfl) δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 (rx2ErrorIndicator encA decA)
  · exact avg_comp_emb (blockEmbRight hk) (blockEmbRight (k₁ := m₁A) rfl)
      (blockEmbRight (k₁ := m₂A) rfl) δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 (rx2ErrorIndicator encB decB)

end Papers.arxiv_2105_00323

end
