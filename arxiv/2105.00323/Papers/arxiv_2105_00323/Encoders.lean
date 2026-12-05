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

public import Papers.arxiv_2105_00323.Defs

/-!
# Broadcast Erasure Channel with Distributed Random Cache: Transmitter Encoding Hierarchy

This module formalizes the Section II causal CSIT prefix and the
complete 12-class transmitter encoding hierarchy (NN / DN / DD CSIT feedback $\times$ Blind /
Semi-Blind / Non-Blind transmitter cache index knowledge), together with receiver swaps and
information-inclusion upgrades, of Alireza Vahid, Shih-Chun Lin, I-Hsiang Wang, and Yi-Chun Lai,
*"Content Delivery over Broadcast Erasure Channels with Distributed Random Cache"*
(`arXiv:2105.00323v1`).

## Main declarations

- **Causal CSIT prefix**: `statePrefix`.
- **No-CSIT (NN) encoders** (`\label{eq_enc_function_blind}`–`\label{eq_enc_function_nonblind}`):
  `NoCSITBlindEncoder`, `NoCSITSemiBlindRx2Encoder`, `NoCSITSemiBlindRx1Encoder`,
  `NoCSITNonBlindEncoder`.
- **One-sided delayed-CSIT (DN) encoders**:
  `OneSidedDelayedCSITBlindEncoder`, `OneSidedDelayedCSITSemiBlindEncoder`,
  `OneSidedDelayedCSITSemiBlindRx1Encoder`, `OneSidedDelayedCSITNonBlindEncoder`.
- **Global delayed-CSIT (DD) encoders**:
  `DelayedCSITBlindEncoder`, `DelayedCSITSemiBlindRx2Encoder`, `DelayedCSITSemiBlindRx1Encoder`,
  `DelayedCSITNonBlindEncoder`.
- **Symmetry swaps and hierarchy upgrades**:
  `.swap`, `.swapToRx1`, and `.to*Encoder` upgrades preserving `transmittedWord`.

## Source correspondence

In `main.tex`:
- `\label{eq_enc_function_blind}`: `NoCSITBlindEncoder`.
- `\label{eq_enc_function_nonblind}`: `NoCSITNonBlindEncoder`.
- `\label{eq_enc_function_semiblind}`: `NoCSITSemiBlindRx2Encoder`, `NoCSITSemiBlindRx1Encoder`.
- `\label{eq_enc_function_example}`: `statePrefix`, `OneSidedDelayedCSITSemiBlindEncoder`, and
  delayed-CSIT encoder structures.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

/-! ### Transmitter encoding hierarchy -/

/-- Strict past channel state prefix $S_i^{t-1}$ available at time index `t : Fin n` under
unit-delay CSIT feedback. -/
def statePrefix {n : ℕ} (s : Fin n → Bool) (t : Fin n) : {ℓ : Fin n // ℓ < t} → Bool :=
  fun ℓ ↦ s ℓ.1

lemma statePrefix_def {n : ℕ} (s : Fin n → Bool) (t : Fin n) :
    statePrefix s t = fun ℓ ↦ s ℓ.1 := by rfl

@[simp, grind =]
theorem statePrefix_apply {n : ℕ} (s : Fin n → Bool) (t : Fin n) (ℓ : {ℓ : Fin n // ℓ < t}) :
    statePrefix s t ℓ = s ℓ.1 := by rfl

/-- **No-CSIT blind block encoder**: $X[t] = f_t(W_1, W_2)$. -/
@[ext]
structure NoCSITBlindEncoder (n m₁ m₂ : ℕ) where
  /-- Time-`t` encoding function $f_t(W_1, W_2)$. -/
  encode : Fin n → (Fin m₁ → ZMod 2) → (Fin m₂ → ZMod 2) → ZMod 2

instance NoCSITBlindEncoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (NoCSITBlindEncoder n m₁ m₂) := ⟨⟨fun _ _ _ ↦ 0⟩⟩

/-- Transmitted codeword $X^n \in \mathbb{F}_2^n$ produced by a `NoCSITBlindEncoder`. -/
def NoCSITBlindEncoder.transmittedWord {n m₁ m₂ : ℕ} (enc : NoCSITBlindEncoder n m₁ m₂)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) : Fin n → ZMod 2 :=
  fun t ↦ enc.encode t w₁ w₂

lemma NoCSITBlindEncoder.transmittedWord_def {n m₁ m₂ : ℕ} (enc : NoCSITBlindEncoder n m₁ m₂)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) :
    enc.transmittedWord w₁ w₂ = fun t ↦ enc.encode t w₁ w₂ := by rfl

@[simp, grind =]
theorem NoCSITBlindEncoder.transmittedWord_apply {n m₁ m₂ : ℕ} (enc : NoCSITBlindEncoder n m₁ m₂)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (t : Fin n) :
    enc.transmittedWord w₁ w₂ t = enc.encode t w₁ w₂ := by rfl

/-- **No-CSIT semi-blind encoder knowing receiver 2's cache index**
(`\label{eq_enc_function_semiblind}` with $i = 1, \bar{i} = 2$):
$X[t] = f_t(W_{1|2}, \bar{W}_{1|2}, W_2, E_2^{m_1})$. -/
@[ext]
structure NoCSITSemiBlindRx2Encoder (n m₁ m₂ : ℕ) where
  /-- Time-`t` encoding function $f_t(W_{1|2}, \bar{W}_{1|2}, W_2, E_2^{m_1})$. -/
  encode : Fin n → (Fin m₁ → ZMod 2) → (Fin m₁ → ZMod 2) → (Fin m₂ → ZMod 2) →
    (Fin m₁ → Bool) → ZMod 2

instance NoCSITSemiBlindRx2Encoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (NoCSITSemiBlindRx2Encoder n m₁ m₂) := ⟨⟨fun _ _ _ _ _ ↦ 0⟩⟩

/-- Transmitted codeword $X^n \in \mathbb{F}_2^n$ produced by a `NoCSITSemiBlindRx2Encoder`. -/
def NoCSITSemiBlindRx2Encoder.transmittedWord {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx2Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₂ : Fin m₁ → Bool) : Fin n → ZMod 2 :=
  fun t ↦ enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁) w₂ e₂

lemma NoCSITSemiBlindRx2Encoder.transmittedWord_def {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx2Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₂ : Fin m₁ → Bool) :
    enc.transmittedWord w₁ w₂ e₂ =
      fun t ↦ enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁) w₂ e₂ := by rfl

@[simp, grind =]
theorem NoCSITSemiBlindRx2Encoder.transmittedWord_apply {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx2Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₂ : Fin m₁ → Bool) (t : Fin n) :
    enc.transmittedWord w₁ w₂ e₂ t =
      enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁) w₂ e₂ := by rfl

/-- **No-CSIT semi-blind encoder knowing receiver 1's cache index**
(`\label{eq_enc_function_semiblind}` with $i = 2, \bar{i} = 1$):
$X[t] = f_t(W_1, W_{2|1}, \bar{W}_{2|1}, E_1^{m_2})$. -/
@[ext]
structure NoCSITSemiBlindRx1Encoder (n m₁ m₂ : ℕ) where
  /-- Time-`t` encoding function $f_t(W_1, W_{2|1}, \bar{W}_{2|1}, E_1^{m_2})$. -/
  encode : Fin n → (Fin m₁ → ZMod 2) → (Fin m₂ → ZMod 2) → (Fin m₂ → ZMod 2) →
    (Fin m₂ → Bool) → ZMod 2

instance NoCSITSemiBlindRx1Encoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (NoCSITSemiBlindRx1Encoder n m₁ m₂) := ⟨⟨fun _ _ _ _ _ ↦ 0⟩⟩

/-- Transmitted codeword $X^n \in \mathbb{F}_2^n$ produced by a `NoCSITSemiBlindRx1Encoder`. -/
def NoCSITSemiBlindRx1Encoder.transmittedWord {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx1Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₁ : Fin m₂ → Bool) : Fin n → ZMod 2 :=
  fun t ↦ enc.encode t w₁ (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁

lemma NoCSITSemiBlindRx1Encoder.transmittedWord_def {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx1Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₁ : Fin m₂ → Bool) :
    enc.transmittedWord w₁ w₂ e₁ =
      fun t ↦ enc.encode t w₁ (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁ := by rfl

@[simp, grind =]
theorem NoCSITSemiBlindRx1Encoder.transmittedWord_apply {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx1Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₁ : Fin m₂ → Bool) (t : Fin n) :
    enc.transmittedWord w₁ w₂ e₁ t =
      enc.encode t w₁ (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁ := by rfl

/-- **No-CSIT non-blind block encoder**:
$X[t] = f_t(W_{1|2}, \bar{W}_{1|2}, W_{2|1}, \bar{W}_{2|1}, E_1^{m_2}, E_2^{m_1})$. -/
@[ext]
structure NoCSITNonBlindEncoder (n m₁ m₂ : ℕ) where
  /-- Time-`t` encoding function
  $f_t(W_{1|2}, \bar{W}_{1|2}, W_{2|1}, \bar{W}_{2|1}, E_1^{m_2}, E_2^{m_1})$. -/
  encode : Fin n → (Fin m₁ → ZMod 2) → (Fin m₁ → ZMod 2) →
    (Fin m₂ → ZMod 2) → (Fin m₂ → ZMod 2) →
    (Fin m₂ → Bool) → (Fin m₁ → Bool) → ZMod 2

instance NoCSITNonBlindEncoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (NoCSITNonBlindEncoder n m₁ m₂) := ⟨⟨fun _ _ _ _ _ _ _ ↦ 0⟩⟩

/-- Transmitted codeword $X^n \in \mathbb{F}_2^n$ produced by a `NoCSITNonBlindEncoder`. -/
def NoCSITNonBlindEncoder.transmittedWord {n m₁ m₂ : ℕ} (enc : NoCSITNonBlindEncoder n m₁ m₂)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) :
    Fin n → ZMod 2 :=
  fun t ↦ enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁)
    (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁ e₂

lemma NoCSITNonBlindEncoder.transmittedWord_def {n m₁ m₂ : ℕ}
    (enc : NoCSITNonBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) :
    enc.transmittedWord w₁ w₂ e₁ e₂ =
      fun t ↦ enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁)
        (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁ e₂ := by rfl

@[simp, grind =]
theorem NoCSITNonBlindEncoder.transmittedWord_apply {n m₁ m₂ : ℕ}
    (enc : NoCSITNonBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) (t : Fin n) :
    enc.transmittedWord w₁ w₂ e₁ e₂ t =
      enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁)
        (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁ e₂ := by rfl

/-- **One-sided delayed-CSIT (DN) blind block encoder**:
$X[t] = f_t(W_1, W_2, S_1^{t-1})$. -/
@[ext]
structure OneSidedDelayedCSITBlindEncoder (n m₁ m₂ : ℕ) where
  /-- Time-`t` encoding function $f_t(W_1, W_2, S_1^{t-1})$. -/
  encode : ∀ t : Fin n, (Fin m₁ → ZMod 2) → (Fin m₂ → ZMod 2) →
    ({ℓ : Fin n // ℓ < t} → Bool) → ZMod 2

instance OneSidedDelayedCSITBlindEncoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (OneSidedDelayedCSITBlindEncoder n m₁ m₂) := ⟨⟨fun _ _ _ _ ↦ 0⟩⟩

/-- Transmitted codeword $X^n \in \mathbb{F}_2^n$ produced by a
`OneSidedDelayedCSITBlindEncoder`. -/
def OneSidedDelayedCSITBlindEncoder.transmittedWord {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (s₁ : Fin n → Bool) : Fin n → ZMod 2 :=
  fun t ↦ enc.encode t w₁ w₂ (statePrefix s₁ t)

lemma OneSidedDelayedCSITBlindEncoder.transmittedWord_def {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (s₁ : Fin n → Bool) :
    enc.transmittedWord w₁ w₂ s₁ =
      fun t ↦ enc.encode t w₁ w₂ (statePrefix s₁ t) := by rfl

@[simp, grind =]
theorem OneSidedDelayedCSITBlindEncoder.transmittedWord_apply {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (s₁ : Fin n → Bool) (t : Fin n) :
    enc.transmittedWord w₁ w₂ s₁ t = enc.encode t w₁ w₂ (statePrefix s₁ t) := by rfl

/-- **One-sided delayed-CSIT (DN) semi-blind block encoder**:
$X[t] = f_t(W_{1|2}, \bar{W}_{1|2}, W_2, E_2^{m_1}, S_1^{t-1})$. -/
@[ext]
structure OneSidedDelayedCSITSemiBlindEncoder (n m₁ m₂ : ℕ) where
  /-- Time-`t` encoding function
  $f_t(W_{1|2}, \bar{W}_{1|2}, W_2, E_2^{m_1}, S_1^{t-1})$. -/
  encode : ∀ t : Fin n, (Fin m₁ → ZMod 2) → (Fin m₁ → ZMod 2) → (Fin m₂ → ZMod 2) →
    (Fin m₁ → Bool) → ({ℓ : Fin n // ℓ < t} → Bool) → ZMod 2

instance OneSidedDelayedCSITSemiBlindEncoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (OneSidedDelayedCSITSemiBlindEncoder n m₁ m₂) := ⟨⟨fun _ _ _ _ _ _ ↦ 0⟩⟩

/-- Transmitted codeword $X^n \in \mathbb{F}_2^n$ produced by a
`OneSidedDelayedCSITSemiBlindEncoder`. -/
def OneSidedDelayedCSITSemiBlindEncoder.transmittedWord {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITSemiBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool) : Fin n → ZMod 2 :=
  fun t ↦ enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁) w₂ e₂ (statePrefix s₁ t)

lemma OneSidedDelayedCSITSemiBlindEncoder.transmittedWord_def {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITSemiBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool) :
    enc.transmittedWord w₁ w₂ e₂ s₁ =
      fun t ↦ enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁) w₂ e₂
        (statePrefix s₁ t) := by rfl

@[simp, grind =]
theorem OneSidedDelayedCSITSemiBlindEncoder.transmittedWord_apply {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITSemiBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool) (t : Fin n) :
    enc.transmittedWord w₁ w₂ e₂ s₁ t =
      enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁) w₂ e₂ (statePrefix s₁ t) := by rfl

/-- **One-sided delayed-CSIT (DN) semi-blind encoder knowing receiver 1's cache**:
$X[t] = f_t(W_1, W_{2|1}, \bar{W}_{2|1}, E_1^{m_2}, S_1^{t-1})$. -/
@[ext]
structure OneSidedDelayedCSITSemiBlindRx1Encoder (n m₁ m₂ : ℕ) where
  /-- Time-`t` encoding function
  $f_t(W_1, W_{2|1}, \bar{W}_{2|1}, E_1^{m_2}, S_1^{t-1})$. -/
  encode : ∀ t : Fin n, (Fin m₁ → ZMod 2) → (Fin m₂ → ZMod 2) → (Fin m₂ → ZMod 2) →
    (Fin m₂ → Bool) → ({ℓ : Fin n // ℓ < t} → Bool) → ZMod 2

instance OneSidedDelayedCSITSemiBlindRx1Encoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (OneSidedDelayedCSITSemiBlindRx1Encoder n m₁ m₂) := ⟨⟨fun _ _ _ _ _ _ ↦ 0⟩⟩

/-- Transmitted codeword $X^n \in \mathbb{F}_2^n$ produced by a
`OneSidedDelayedCSITSemiBlindRx1Encoder`. -/
def OneSidedDelayedCSITSemiBlindRx1Encoder.transmittedWord {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITSemiBlindRx1Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool) (s₁ : Fin n → Bool) : Fin n → ZMod 2 :=
  fun t ↦ enc.encode t w₁ (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁ (statePrefix s₁ t)

lemma OneSidedDelayedCSITSemiBlindRx1Encoder.transmittedWord_def {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITSemiBlindRx1Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool) (s₁ : Fin n → Bool) :
    enc.transmittedWord w₁ w₂ e₁ s₁ =
      fun t ↦ enc.encode t w₁ (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁
        (statePrefix s₁ t) := by rfl

@[simp, grind =]
theorem OneSidedDelayedCSITSemiBlindRx1Encoder.transmittedWord_apply {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITSemiBlindRx1Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool) (s₁ : Fin n → Bool) (t : Fin n) :
    enc.transmittedWord w₁ w₂ e₁ s₁ t =
      enc.encode t w₁ (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁ (statePrefix s₁ t) := by rfl

/-- **One-sided delayed-CSIT (DN) non-blind block encoder**:
$X[t] = f_t(W_{1|2}, \bar{W}_{1|2}, W_{2|1}, \bar{W}_{2|1}, E_1^{m_2}, E_2^{m_1}, S_1^{t-1})$. -/
@[ext]
structure OneSidedDelayedCSITNonBlindEncoder (n m₁ m₂ : ℕ) where
  /-- Time-`t` encoding function
  $f_t(W_{1|2}, \bar{W}_{1|2}, W_{2|1}, \bar{W}_{2|1}, E_1^{m_2}, E_2^{m_1}, S_1^{t-1})$. -/
  encode : ∀ t : Fin n, (Fin m₁ → ZMod 2) → (Fin m₁ → ZMod 2) →
    (Fin m₂ → ZMod 2) → (Fin m₂ → ZMod 2) →
    (Fin m₂ → Bool) → (Fin m₁ → Bool) → ({ℓ : Fin n // ℓ < t} → Bool) → ZMod 2

instance OneSidedDelayedCSITNonBlindEncoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (OneSidedDelayedCSITNonBlindEncoder n m₁ m₂) := ⟨⟨fun _ _ _ _ _ _ _ _ ↦ 0⟩⟩

/-- Transmitted codeword $X^n \in \mathbb{F}_2^n$ produced by a
`OneSidedDelayedCSITNonBlindEncoder`. -/
def OneSidedDelayedCSITNonBlindEncoder.transmittedWord {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITNonBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool) :
    Fin n → ZMod 2 :=
  fun t ↦ enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁)
    (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁ e₂ (statePrefix s₁ t)

lemma OneSidedDelayedCSITNonBlindEncoder.transmittedWord_def {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITNonBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool) :
    enc.transmittedWord w₁ w₂ e₁ e₂ s₁ =
      fun t ↦ enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁)
        (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁ e₂ (statePrefix s₁ t) := by rfl

@[simp, grind =]
theorem OneSidedDelayedCSITNonBlindEncoder.transmittedWord_apply {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITNonBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool)
    (t : Fin n) :
    enc.transmittedWord w₁ w₂ e₁ e₂ s₁ t =
      enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁)
        (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁ e₂ (statePrefix s₁ t) := by rfl

/-- **Global delayed-CSIT (DD) blind block encoder**:
$X[t] = f_t(W_1, W_2, S_1^{t-1}, S_2^{t-1})$. -/
@[ext]
structure DelayedCSITBlindEncoder (n m₁ m₂ : ℕ) where
  /-- Time-`t` encoding function $f_t(W_1, W_2, S_1^{t-1}, S_2^{t-1})$. -/
  encode : ∀ t : Fin n, (Fin m₁ → ZMod 2) → (Fin m₂ → ZMod 2) →
    ({ℓ : Fin n // ℓ < t} → Bool) → ({ℓ : Fin n // ℓ < t} → Bool) → ZMod 2

instance DelayedCSITBlindEncoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (DelayedCSITBlindEncoder n m₁ m₂) := ⟨⟨fun _ _ _ _ _ ↦ 0⟩⟩

/-- Transmitted codeword $X^n \in \mathbb{F}_2^n$ produced by a `DelayedCSITBlindEncoder`. -/
def DelayedCSITBlindEncoder.transmittedWord {n m₁ m₂ : ℕ}
    (enc : DelayedCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (s₁ s₂ : Fin n → Bool) : Fin n → ZMod 2 :=
  fun t ↦ enc.encode t w₁ w₂ (statePrefix s₁ t) (statePrefix s₂ t)

lemma DelayedCSITBlindEncoder.transmittedWord_def {n m₁ m₂ : ℕ}
    (enc : DelayedCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (s₁ s₂ : Fin n → Bool) :
    enc.transmittedWord w₁ w₂ s₁ s₂ =
      fun t ↦ enc.encode t w₁ w₂ (statePrefix s₁ t) (statePrefix s₂ t) := by rfl

@[simp, grind =]
theorem DelayedCSITBlindEncoder.transmittedWord_apply {n m₁ m₂ : ℕ}
    (enc : DelayedCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (s₁ s₂ : Fin n → Bool) (t : Fin n) :
    enc.transmittedWord w₁ w₂ s₁ s₂ t =
      enc.encode t w₁ w₂ (statePrefix s₁ t) (statePrefix s₂ t) := by rfl

/-- **Global delayed-CSIT (DD) semi-blind encoder knowing receiver 2's cache**:
$X[t] = f_t(W_{1|2}, \bar{W}_{1|2}, W_2, E_2^{m_1}, S_1^{t-1}, S_2^{t-1})$. -/
@[ext]
structure DelayedCSITSemiBlindRx2Encoder (n m₁ m₂ : ℕ) where
  /-- Time-`t` encoding function
  $f_t(W_{1|2}, \bar{W}_{1|2}, W_2, E_2^{m_1}, S_1^{t-1}, S_2^{t-1})$. -/
  encode : ∀ t : Fin n, (Fin m₁ → ZMod 2) → (Fin m₁ → ZMod 2) → (Fin m₂ → ZMod 2) →
    (Fin m₁ → Bool) → ({ℓ : Fin n // ℓ < t} → Bool) → ({ℓ : Fin n // ℓ < t} → Bool) → ZMod 2

instance DelayedCSITSemiBlindRx2Encoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (DelayedCSITSemiBlindRx2Encoder n m₁ m₂) := ⟨⟨fun _ _ _ _ _ _ _ ↦ 0⟩⟩

/-- Transmitted codeword $X^n \in \mathbb{F}_2^n$ produced by a `DelayedCSITSemiBlindRx2Encoder`. -/
def DelayedCSITSemiBlindRx2Encoder.transmittedWord {n m₁ m₂ : ℕ}
    (enc : DelayedCSITSemiBlindRx2Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₂ : Fin m₁ → Bool) (s₁ s₂ : Fin n → Bool) : Fin n → ZMod 2 :=
  fun t ↦ enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁) w₂ e₂
    (statePrefix s₁ t) (statePrefix s₂ t)

lemma DelayedCSITSemiBlindRx2Encoder.transmittedWord_def {n m₁ m₂ : ℕ}
    (enc : DelayedCSITSemiBlindRx2Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₂ : Fin m₁ → Bool) (s₁ s₂ : Fin n → Bool) :
    enc.transmittedWord w₁ w₂ e₂ s₁ s₂ =
      fun t ↦ enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁) w₂ e₂
        (statePrefix s₁ t) (statePrefix s₂ t) := by rfl

@[simp, grind =]
theorem DelayedCSITSemiBlindRx2Encoder.transmittedWord_apply {n m₁ m₂ : ℕ}
    (enc : DelayedCSITSemiBlindRx2Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₂ : Fin m₁ → Bool) (s₁ s₂ : Fin n → Bool) (t : Fin n) :
    enc.transmittedWord w₁ w₂ e₂ s₁ s₂ t =
      enc.encode t (cachedMsg e₂ w₁) (uncachedMsg e₂ w₁) w₂ e₂
        (statePrefix s₁ t) (statePrefix s₂ t) := by rfl

/-- **Global delayed-CSIT (DD) semi-blind encoder knowing receiver 1's cache**:
$X[t] = f_t(W_1, W_{2|1}, \bar{W}_{2|1}, E_1^{m_2}, S_1^{t-1}, S_2^{t-1})$. -/
@[ext]
structure DelayedCSITSemiBlindRx1Encoder (n m₁ m₂ : ℕ) where
  /-- Time-`t` encoding function
  $f_t(W_1, W_{2|1}, \bar{W}_{2|1}, E_1^{m_2}, S_1^{t-1}, S_2^{t-1})$. -/
  encode : ∀ t : Fin n, (Fin m₁ → ZMod 2) → (Fin m₂ → ZMod 2) → (Fin m₂ → ZMod 2) →
    (Fin m₂ → Bool) → ({ℓ : Fin n // ℓ < t} → Bool) → ({ℓ : Fin n // ℓ < t} → Bool) → ZMod 2

instance DelayedCSITSemiBlindRx1Encoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (DelayedCSITSemiBlindRx1Encoder n m₁ m₂) := ⟨⟨fun _ _ _ _ _ _ _ ↦ 0⟩⟩

/-- Transmitted codeword $X^n \in \mathbb{F}_2^n$ produced by a `DelayedCSITSemiBlindRx1Encoder`. -/
def DelayedCSITSemiBlindRx1Encoder.transmittedWord {n m₁ m₂ : ℕ}
    (enc : DelayedCSITSemiBlindRx1Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₁ : Fin m₂ → Bool) (s₁ s₂ : Fin n → Bool) : Fin n → ZMod 2 :=
  fun t ↦ enc.encode t w₁ (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁
    (statePrefix s₁ t) (statePrefix s₂ t)

lemma DelayedCSITSemiBlindRx1Encoder.transmittedWord_def {n m₁ m₂ : ℕ}
    (enc : DelayedCSITSemiBlindRx1Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₁ : Fin m₂ → Bool) (s₁ s₂ : Fin n → Bool) :
    enc.transmittedWord w₁ w₂ e₁ s₁ s₂ =
      fun t ↦ enc.encode t w₁ (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁
        (statePrefix s₁ t) (statePrefix s₂ t) := by rfl

@[simp, grind =]
theorem DelayedCSITSemiBlindRx1Encoder.transmittedWord_apply {n m₁ m₂ : ℕ}
    (enc : DelayedCSITSemiBlindRx1Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₁ : Fin m₂ → Bool) (s₁ s₂ : Fin n → Bool) (t : Fin n) :
    enc.transmittedWord w₁ w₂ e₁ s₁ s₂ t =
      enc.encode t w₁ (cachedMsg e₁ w₂) (uncachedMsg e₁ w₂) e₁
        (statePrefix s₁ t) (statePrefix s₂ t) := by rfl

/-- **Global delayed-CSIT (DD) non-blind block encoder**:
$X[t] = f_t(W_{1|2}, \bar{W}_{1|2}, W_{2|1}, \bar{W}_{2|1}, E_1^{m_2}, E_2^{m_1},
S_1^{t-1}, S_2^{t-1})$. -/
@[ext]
structure DelayedCSITNonBlindEncoder (n m₁ m₂ : ℕ) where
  /-- Time-`t` encoding function
  $f_t(W_{1|2}, \bar{W}_{1|2}, W_{2|1}, \bar{W}_{2|1}, E_1^{m_2}, E_2^{m_1},
  S_1^{t-1}, S_2^{t-1})$. -/
  encode : ∀ t : Fin n, (Fin m₁ → ZMod 2) → (Fin m₁ → ZMod 2) →
    (Fin m₂ → ZMod 2) → (Fin m₂ → ZMod 2) → (Fin m₂ → Bool) → (Fin m₁ → Bool) →
    ({ℓ : Fin n // ℓ < t} → Bool) → ({ℓ : Fin n // ℓ < t} → Bool) → ZMod 2

instance DelayedCSITNonBlindEncoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (DelayedCSITNonBlindEncoder n m₁ m₂) := ⟨⟨fun _ _ _ _ _ _ _ _ _ ↦ 0⟩⟩

/-- Transmitted codeword $X^n \in \mathbb{F}_2^n$ produced by a `DelayedCSITNonBlindEncoder` under
global state and cache realization `g : GlobalStateCache n m₁ m₂`. -/
def DelayedCSITNonBlindEncoder.transmittedWord {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) : Fin n → ZMod 2 :=
  fun t ↦ enc.encode t (cachedMsg g.e₂ w₁) (uncachedMsg g.e₂ w₁)
    (cachedMsg g.e₁ w₂) (uncachedMsg g.e₁ w₂) g.e₁ g.e₂
    (statePrefix g.s₁ t) (statePrefix g.s₂ t)

lemma DelayedCSITNonBlindEncoder.transmittedWord_def {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    enc.transmittedWord w₁ w₂ g =
      fun t ↦ enc.encode t (cachedMsg g.e₂ w₁) (uncachedMsg g.e₂ w₁)
        (cachedMsg g.e₁ w₂) (uncachedMsg g.e₁ w₂) g.e₁ g.e₂
        (statePrefix g.s₁ t) (statePrefix g.s₂ t) := by rfl

@[simp, grind =]
theorem DelayedCSITNonBlindEncoder.transmittedWord_apply {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) (t : Fin n) :
    enc.transmittedWord w₁ w₂ g t =
      enc.encode t (cachedMsg g.e₂ w₁) (uncachedMsg g.e₂ w₁)
        (cachedMsg g.e₁ w₂) (uncachedMsg g.e₁ w₂) g.e₁ g.e₂
        (statePrefix g.s₁ t) (statePrefix g.s₂ t) := by rfl

/-- Swapping the two receivers in a `NoCSITNonBlindEncoder`. -/
def NoCSITNonBlindEncoder.swap {n m₁ m₂ : ℕ} (enc : NoCSITNonBlindEncoder n m₁ m₂) :
    NoCSITNonBlindEncoder n m₂ m₁ where
  encode t w₂c w₂u w₁c w₁u e₂ e₁ := enc.encode t w₁c w₁u w₂c w₂u e₁ e₂

@[simp, grind =]
theorem NoCSITNonBlindEncoder.transmittedWord_swap {n m₁ m₂ : ℕ}
    (enc : NoCSITNonBlindEncoder n m₁ m₂) (w₂ : Fin m₂ → ZMod 2) (w₁ : Fin m₁ → ZMod 2)
    (e₂ : Fin m₁ → Bool) (e₁ : Fin m₂ → Bool) :
    enc.swap.transmittedWord w₂ w₁ e₂ e₁ = enc.transmittedWord w₁ w₂ e₁ e₂ := by rfl

/-- Swapping the two receivers in a `DelayedCSITNonBlindEncoder`. -/
def DelayedCSITNonBlindEncoder.swap {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂) :
    DelayedCSITNonBlindEncoder n m₂ m₁ where
  encode t w₂c w₂u w₁c w₁u e₂ e₁ s₂p s₁p := enc.encode t w₁c w₁u w₂c w₂u e₁ e₂ s₁p s₂p

@[simp, grind =]
theorem DelayedCSITNonBlindEncoder.transmittedWord_swap {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (w₂ : Fin m₂ → ZMod 2) (w₁ : Fin m₁ → ZMod 2)
    (g : GlobalStateCache n m₂ m₁) :
    enc.swap.transmittedWord w₂ w₁ g = enc.transmittedWord w₁ w₂ g.swap := by
  ext t; simp [DelayedCSITNonBlindEncoder.swap]

/-- Upgrading `NoCSITBlindEncoder` to `NoCSITSemiBlindRx2Encoder`. -/
def NoCSITBlindEncoder.toNoCSITSemiBlindRx2Encoder {n m₁ m₂ : ℕ}
    (enc : NoCSITBlindEncoder n m₁ m₂) : NoCSITSemiBlindRx2Encoder n m₁ m₂ where
  encode t w₁c w₁u w₂ _ := enc.encode t (w₁c + w₁u) w₂

@[simp, grind =]
theorem NoCSITBlindEncoder.transmittedWord_toNoCSITSemiBlindRx2Encoder {n m₁ m₂ : ℕ}
    (enc : NoCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₂ : Fin m₁ → Bool) :
    enc.toNoCSITSemiBlindRx2Encoder.transmittedWord w₁ w₂ e₂ = enc.transmittedWord w₁ w₂ := by
  ext t; simp [NoCSITBlindEncoder.toNoCSITSemiBlindRx2Encoder]

/-- Upgrading `NoCSITBlindEncoder` to `NoCSITSemiBlindRx1Encoder`. -/
def NoCSITBlindEncoder.toNoCSITSemiBlindRx1Encoder {n m₁ m₂ : ℕ}
    (enc : NoCSITBlindEncoder n m₁ m₂) : NoCSITSemiBlindRx1Encoder n m₁ m₂ where
  encode t w₁ w₂c w₂u _ := enc.encode t w₁ (w₂c + w₂u)

@[simp, grind =]
theorem NoCSITBlindEncoder.transmittedWord_toNoCSITSemiBlindRx1Encoder {n m₁ m₂ : ℕ}
    (enc : NoCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₁ : Fin m₂ → Bool) :
    enc.toNoCSITSemiBlindRx1Encoder.transmittedWord w₁ w₂ e₁ = enc.transmittedWord w₁ w₂ := by
  ext t; simp [NoCSITBlindEncoder.toNoCSITSemiBlindRx1Encoder]

/-- Upgrading `NoCSITSemiBlindRx2Encoder` to `NoCSITNonBlindEncoder`. -/
def NoCSITSemiBlindRx2Encoder.toNoCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx2Encoder n m₁ m₂) : NoCSITNonBlindEncoder n m₁ m₂ where
  encode t w₁c w₁u w₂c w₂u _ e₂ := enc.encode t w₁c w₁u (w₂c + w₂u) e₂

@[simp, grind =]
theorem NoCSITSemiBlindRx2Encoder.transmittedWord_toNoCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx2Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) :
    enc.toNoCSITNonBlindEncoder.transmittedWord w₁ w₂ e₁ e₂ = enc.transmittedWord w₁ w₂ e₂ := by
  ext t; simp [NoCSITSemiBlindRx2Encoder.toNoCSITNonBlindEncoder]

/-- Upgrading `NoCSITSemiBlindRx1Encoder` to `NoCSITNonBlindEncoder`. -/
def NoCSITSemiBlindRx1Encoder.toNoCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx1Encoder n m₁ m₂) : NoCSITNonBlindEncoder n m₁ m₂ where
  encode t w₁c w₁u w₂c w₂u e₁ _ := enc.encode t (w₁c + w₁u) w₂c w₂u e₁

@[simp, grind =]
theorem NoCSITSemiBlindRx1Encoder.transmittedWord_toNoCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx1Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) :
    enc.toNoCSITNonBlindEncoder.transmittedWord w₁ w₂ e₁ e₂ = enc.transmittedWord w₁ w₂ e₁ := by
  ext t; simp [NoCSITSemiBlindRx1Encoder.toNoCSITNonBlindEncoder]

/-- Swapping `NoCSITSemiBlindRx2Encoder` into a `NoCSITSemiBlindRx1Encoder` on swapped messages. -/
def NoCSITSemiBlindRx2Encoder.swapToRx1 {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx2Encoder n m₂ m₁) : NoCSITSemiBlindRx1Encoder n m₁ m₂ where
  encode t w₁ w₂c w₂u e₁ := enc.encode t w₂c w₂u w₁ e₁

@[simp, grind =]
theorem NoCSITSemiBlindRx2Encoder.transmittedWord_swapToRx1 {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx2Encoder n m₂ m₁) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₁ : Fin m₂ → Bool) :
    enc.swapToRx1.transmittedWord w₁ w₂ e₁ = enc.transmittedWord w₂ w₁ e₁ := by rfl

/-- Upgrading `NoCSITBlindEncoder` to `OneSidedDelayedCSITBlindEncoder`. -/
def NoCSITBlindEncoder.toOneSidedDelayedCSITBlindEncoder {n m₁ m₂ : ℕ}
    (enc : NoCSITBlindEncoder n m₁ m₂) : OneSidedDelayedCSITBlindEncoder n m₁ m₂ where
  encode t w₁ w₂ _ := enc.encode t w₁ w₂

@[simp, grind =]
theorem NoCSITBlindEncoder.transmittedWord_toOneSidedDelayedCSITBlindEncoder {n m₁ m₂ : ℕ}
    (enc : NoCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (s₁ : Fin n → Bool) :
    enc.toOneSidedDelayedCSITBlindEncoder.transmittedWord w₁ w₂ s₁ =
      enc.transmittedWord w₁ w₂ := by rfl

/-- Upgrading `OneSidedDelayedCSITBlindEncoder` to `OneSidedDelayedCSITSemiBlindEncoder`. -/
def OneSidedDelayedCSITBlindEncoder.toOneSidedDelayedCSITSemiBlindEncoder {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITBlindEncoder n m₁ m₂) :
    OneSidedDelayedCSITSemiBlindEncoder n m₁ m₂ where
  encode t w₁c w₁u w₂ _ s₁p := enc.encode t (w₁c + w₁u) w₂ s₁p

@[simp, grind =]
theorem OneSidedDelayedCSITBlindEncoder.transmittedWord_toOneSidedDelayedCSITSemiBlindEncoder
    {n m₁ m₂ : ℕ} (enc : OneSidedDelayedCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool) :
    enc.toOneSidedDelayedCSITSemiBlindEncoder.transmittedWord w₁ w₂ e₂ s₁ =
      enc.transmittedWord w₁ w₂ s₁ := by
  ext t; simp [OneSidedDelayedCSITBlindEncoder.toOneSidedDelayedCSITSemiBlindEncoder]

/-- Upgrading `OneSidedDelayedCSITBlindEncoder` to `OneSidedDelayedCSITSemiBlindRx1Encoder`. -/
def OneSidedDelayedCSITBlindEncoder.toOneSidedDelayedCSITSemiBlindRx1Encoder {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITBlindEncoder n m₁ m₂) :
    OneSidedDelayedCSITSemiBlindRx1Encoder n m₁ m₂ where
  encode t w₁ w₂c w₂u _ s₁p := enc.encode t w₁ (w₂c + w₂u) s₁p

@[simp, grind =]
theorem OneSidedDelayedCSITBlindEncoder.transmittedWord_toOneSidedDelayedCSITSemiBlindRx1Encoder
    {n m₁ m₂ : ℕ} (enc : OneSidedDelayedCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool) (s₁ : Fin n → Bool) :
    enc.toOneSidedDelayedCSITSemiBlindRx1Encoder.transmittedWord w₁ w₂ e₁ s₁ =
      enc.transmittedWord w₁ w₂ s₁ := by
  ext t; simp [OneSidedDelayedCSITBlindEncoder.toOneSidedDelayedCSITSemiBlindRx1Encoder]

/-- Upgrading `OneSidedDelayedCSITSemiBlindEncoder` to `OneSidedDelayedCSITNonBlindEncoder`. -/
def OneSidedDelayedCSITSemiBlindEncoder.toOneSidedDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITSemiBlindEncoder n m₁ m₂) :
    OneSidedDelayedCSITNonBlindEncoder n m₁ m₂ where
  encode t w₁c w₁u w₂c w₂u _ e₂ s₁p := enc.encode t w₁c w₁u (w₂c + w₂u) e₂ s₁p

@[simp, grind =]
theorem OneSidedDelayedCSITSemiBlindEncoder.transmittedWord_toOneSidedDelayedCSITNonBlindEncoder
    {n m₁ m₂ : ℕ} (enc : OneSidedDelayedCSITSemiBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool) :
    enc.toOneSidedDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ e₁ e₂ s₁ =
      enc.transmittedWord w₁ w₂ e₂ s₁ := by
  ext t; simp [OneSidedDelayedCSITSemiBlindEncoder.toOneSidedDelayedCSITNonBlindEncoder]

/-- Upgrading `OneSidedDelayedCSITSemiBlindRx1Encoder` to `OneSidedDelayedCSITNonBlindEncoder`. -/
def OneSidedDelayedCSITSemiBlindRx1Encoder.toOneSidedDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITSemiBlindRx1Encoder n m₁ m₂) :
    OneSidedDelayedCSITNonBlindEncoder n m₁ m₂ where
  encode t w₁c w₁u w₂c w₂u e₁ _ s₁p := enc.encode t (w₁c + w₁u) w₂c w₂u e₁ s₁p

@[simp, grind =]
theorem OneSidedDelayedCSITSemiBlindRx1Encoder.transmittedWord_toOneSidedDelayedCSITNonBlindEncoder
    {n m₁ m₂ : ℕ} (enc : OneSidedDelayedCSITSemiBlindRx1Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool) :
    enc.toOneSidedDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ e₁ e₂ s₁ =
      enc.transmittedWord w₁ w₂ e₁ s₁ := by
  ext t; simp [OneSidedDelayedCSITSemiBlindRx1Encoder.toOneSidedDelayedCSITNonBlindEncoder]

/-- Upgrading `NoCSITNonBlindEncoder` to `OneSidedDelayedCSITNonBlindEncoder`. -/
def NoCSITNonBlindEncoder.toOneSidedDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : NoCSITNonBlindEncoder n m₁ m₂) : OneSidedDelayedCSITNonBlindEncoder n m₁ m₂ where
  encode t w₁c w₁u w₂c w₂u e₁ e₂ _ := enc.encode t w₁c w₁u w₂c w₂u e₁ e₂

@[simp, grind =]
theorem NoCSITNonBlindEncoder.transmittedWord_toOneSidedDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : NoCSITNonBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₁ : Fin m₂ → Bool) (e₂ : Fin m₁ → Bool) (s₁ : Fin n → Bool) :
    enc.toOneSidedDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ e₁ e₂ s₁ =
      enc.transmittedWord w₁ w₂ e₁ e₂ := by rfl

/-- Upgrading `OneSidedDelayedCSITBlindEncoder` to `DelayedCSITBlindEncoder`. -/
def OneSidedDelayedCSITBlindEncoder.toDelayedCSITBlindEncoder {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITBlindEncoder n m₁ m₂) : DelayedCSITBlindEncoder n m₁ m₂ where
  encode t w₁ w₂ s₁p _ := enc.encode t w₁ w₂ s₁p

@[simp, grind =]
theorem OneSidedDelayedCSITBlindEncoder.transmittedWord_toDelayedCSITBlindEncoder {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (s₁ s₂ : Fin n → Bool) :
    enc.toDelayedCSITBlindEncoder.transmittedWord w₁ w₂ s₁ s₂ =
      enc.transmittedWord w₁ w₂ s₁ := by rfl

/-- Upgrading `OneSidedDelayedCSITSemiBlindEncoder` to `DelayedCSITSemiBlindRx2Encoder`. -/
def OneSidedDelayedCSITSemiBlindEncoder.toDelayedCSITSemiBlindRx2Encoder {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITSemiBlindEncoder n m₁ m₂) :
    DelayedCSITSemiBlindRx2Encoder n m₁ m₂ where
  encode t w₁c w₁u w₂ e₂ s₁p _ := enc.encode t w₁c w₁u w₂ e₂ s₁p

@[simp, grind =]
theorem OneSidedDelayedCSITSemiBlindEncoder.transmittedWord_toDelayedCSITSemiBlindRx2Encoder
    {n m₁ m₂ : ℕ} (enc : OneSidedDelayedCSITSemiBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₂ : Fin m₁ → Bool) (s₁ s₂ : Fin n → Bool) :
    enc.toDelayedCSITSemiBlindRx2Encoder.transmittedWord w₁ w₂ e₂ s₁ s₂ =
      enc.transmittedWord w₁ w₂ e₂ s₁ := by rfl

/-- Upgrading `OneSidedDelayedCSITSemiBlindRx1Encoder` to `DelayedCSITSemiBlindRx1Encoder`. -/
def OneSidedDelayedCSITSemiBlindRx1Encoder.toDelayedCSITSemiBlindRx1Encoder {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITSemiBlindRx1Encoder n m₁ m₂) :
    DelayedCSITSemiBlindRx1Encoder n m₁ m₂ where
  encode t w₁ w₂c w₂u e₁ s₁p _ := enc.encode t w₁ w₂c w₂u e₁ s₁p

@[simp, grind =]
theorem OneSidedDelayedCSITSemiBlindRx1Encoder.transmittedWord_toDelayedCSITSemiBlindRx1Encoder
    {n m₁ m₂ : ℕ} (enc : OneSidedDelayedCSITSemiBlindRx1Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (e₁ : Fin m₂ → Bool) (s₁ s₂ : Fin n → Bool) :
    enc.toDelayedCSITSemiBlindRx1Encoder.transmittedWord w₁ w₂ e₁ s₁ s₂ =
      enc.transmittedWord w₁ w₂ e₁ s₁ := by rfl

/-- Upgrading `OneSidedDelayedCSITNonBlindEncoder` to `DelayedCSITNonBlindEncoder`. -/
def OneSidedDelayedCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : OneSidedDelayedCSITNonBlindEncoder n m₁ m₂) : DelayedCSITNonBlindEncoder n m₁ m₂ where
  encode t w₁c w₁u w₂c w₂u e₁ e₂ s₁p _ := enc.encode t w₁c w₁u w₂c w₂u e₁ e₂ s₁p

@[simp, grind =]
theorem OneSidedDelayedCSITNonBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder
    {n m₁ m₂ : ℕ} (enc : OneSidedDelayedCSITNonBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2)
    (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂) :
    enc.toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g =
      enc.transmittedWord w₁ w₂ g.e₁ g.e₂ g.s₁ := by rfl

/-- Upgrading `DelayedCSITBlindEncoder` to `DelayedCSITNonBlindEncoder`. -/
def DelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : DelayedCSITBlindEncoder n m₁ m₂) : DelayedCSITNonBlindEncoder n m₁ m₂ where
  encode t w₁c w₁u w₂c w₂u _ _ s₁p s₂p := enc.encode t (w₁c + w₁u) (w₂c + w₂u) s₁p s₂p

@[simp, grind =]
theorem DelayedCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : DelayedCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    enc.toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g =
      enc.transmittedWord w₁ w₂ g.s₁ g.s₂ := by
  ext t; simp [DelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder]

/-- Upgrading `DelayedCSITSemiBlindRx2Encoder` to `DelayedCSITNonBlindEncoder`. -/
def DelayedCSITSemiBlindRx2Encoder.toDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : DelayedCSITSemiBlindRx2Encoder n m₁ m₂) : DelayedCSITNonBlindEncoder n m₁ m₂ where
  encode t w₁c w₁u w₂c w₂u _ e₂ s₁p s₂p := enc.encode t w₁c w₁u (w₂c + w₂u) e₂ s₁p s₂p

@[simp, grind =]
theorem DelayedCSITSemiBlindRx2Encoder.transmittedWord_toDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : DelayedCSITSemiBlindRx2Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    enc.toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g =
      enc.transmittedWord w₁ w₂ g.e₂ g.s₁ g.s₂ := by
  ext t; simp [DelayedCSITSemiBlindRx2Encoder.toDelayedCSITNonBlindEncoder]

/-- Upgrading `DelayedCSITSemiBlindRx1Encoder` to `DelayedCSITNonBlindEncoder`. -/
def DelayedCSITSemiBlindRx1Encoder.toDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : DelayedCSITSemiBlindRx1Encoder n m₁ m₂) : DelayedCSITNonBlindEncoder n m₁ m₂ where
  encode t w₁c w₁u w₂c w₂u e₁ _ s₁p s₂p := enc.encode t (w₁c + w₁u) w₂c w₂u e₁ s₁p s₂p

@[simp, grind =]
theorem DelayedCSITSemiBlindRx1Encoder.transmittedWord_toDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : DelayedCSITSemiBlindRx1Encoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    enc.toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g =
      enc.transmittedWord w₁ w₂ g.e₁ g.s₁ g.s₂ := by
  ext t; simp [DelayedCSITSemiBlindRx1Encoder.toDelayedCSITNonBlindEncoder]

/-- Composite upgrade of `NoCSITNonBlindEncoder` to `DelayedCSITNonBlindEncoder`. -/
def NoCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : NoCSITNonBlindEncoder n m₁ m₂) : DelayedCSITNonBlindEncoder n m₁ m₂ :=
  enc.toOneSidedDelayedCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder

@[simp, grind =]
theorem NoCSITNonBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : NoCSITNonBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    enc.toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g =
      enc.transmittedWord w₁ w₂ g.e₁ g.e₂ := by rfl

/-- Composite upgrade of `NoCSITBlindEncoder` to `DelayedCSITNonBlindEncoder`. -/
def NoCSITBlindEncoder.toDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : NoCSITBlindEncoder n m₁ m₂) : DelayedCSITNonBlindEncoder n m₁ m₂ :=
  enc.toNoCSITSemiBlindRx2Encoder.toNoCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder

@[simp, grind =]
theorem NoCSITBlindEncoder.transmittedWord_toDelayedCSITNonBlindEncoder {n m₁ m₂ : ℕ}
    (enc : NoCSITBlindEncoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    enc.toDelayedCSITNonBlindEncoder.transmittedWord w₁ w₂ g = enc.transmittedWord w₁ w₂ := by
  simp [NoCSITBlindEncoder.toDelayedCSITNonBlindEncoder]

end Papers.arxiv_2105_00323

end
