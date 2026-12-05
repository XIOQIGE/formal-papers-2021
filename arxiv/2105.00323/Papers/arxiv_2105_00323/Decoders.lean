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

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2105_00323.Encoders

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Block Decoders, Joint Channel Law, and Average Decoding Error Probabilities

This module formalizes the Section II block decoding hierarchy,
the joint finite-blocklength probability mass function `jointChannelPMF` over uniformly random
messages $(W_1, W_2)$ and independent Bernoulli channel/cache realizations $G^n$, and the average
block decoding error probabilities $\lambda_{1,n}, \lambda_{2,n}$ (`\label{Section:Problem_BIC}`,
Eq. (7)), together with the exact bridge identifying $\lambda_{i,n}$ with the probability of the
error event $\{\widehat{W}_i \neq W_i\}$ under `(jointChannelPMF ...).toMeasure`.

## Modeling note on receiver cache-index knowledge

In the packet-erasure formulation of Section II (`main.tex` lines 224, 234, 257, 302) and the
global state/cache tuple $G^n = \{S_1^n, S_2^n, E_1^{n R_2}, E_2^{n R_1}\} = \{S^n, E^n\}$ of
Section IV (`\label{eq_statecahce}`, line 568), packet headers carry cache-index metadata at
negligible overhead, which in the 1-bit binary abstraction corresponds to receivers knowing the
cache-index masks $(E_1^{m_2}, E_2^{m_1})$ (as used explicitly in Remark 1 line 357 *"After
decoding $W_1$, receiver $\mathsf{Rx}_1$ has access to the side-information of receiver
$\mathsf{Rx}_2$, i.e. $W_{1|2}$"*, Section IV Fano bounds lines 553 and 578, Section V line 745,
and Section VII Case C line 78), while transmitter blindness restricts whether the *transmitter*
has access to $E_1^{m_2}$ and $E_2^{m_1}$.

## Main declarations

- **Section II block decoder hierarchy** (`\label{Section:Problem_BIC}`, line 302):
  `NoCSITBlockDecoder`, `OneSidedDelayedCSITBlockDecoder`, `DelayedCSITBlockDecoder`, receiver
  swaps, hierarchy upgrades, `estimateW1`, `estimateW2`.
- **Global state/cache law and joint channel law**:
  `globalStateCachePMF`, `JointChannelSample`, `jointChannelPMF`.
- **Decoding error probabilities and measure-real bridges** (`\label{Section:Problem_BIC}`, Eq. 7):
  `rx1ErrorIndicator`, `rx2ErrorIndicator`, `rx1CondErrorProb`, `rx2CondErrorProb`,
  `rx1AvgErrorProb`, `rx2AvgErrorProb`, `measureReal_error_rx1_eq_rx1AvgErrorProb`,
  `measureReal_error_rx2_eq_rx2AvgErrorProb`.

## Source correspondence

In `main.tex`:
- `\label{Section:Problem_BIC}` (lines 302–307) and `\label{eq_statecahce}` (line 568):
  `NoCSITBlockDecoder`, `OneSidedDelayedCSITBlockDecoder`, `DelayedCSITBlockDecoder`,
  `globalStateCachePMF`, `jointChannelPMF`, `rx1AvgErrorProb`, `rx2AvgErrorProb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Section II block decoders -/

section BlockDecoders

/-- Discrete measurable space on `GlobalStateCache n m₁ m₂`. -/
instance GlobalStateCache.instMeasurableSpace (n m₁ m₂ : ℕ) :
    MeasurableSpace (GlobalStateCache n m₁ m₂) := ⊤

/-- Discrete measurable singletons on `GlobalStateCache n m₁ m₂`. -/
instance GlobalStateCache.instMeasurableSingletonClass (n m₁ m₂ : ℕ) :
    MeasurableSingletonClass (GlobalStateCache n m₁ m₂) := ⟨fun _ ↦ trivial⟩

/-- **No-CSIT (NN) block decoder pair** (`\label{Section:Problem_BIC}`, line 302): each receiver
$\mathsf{Rx}_i$ ($i = 1, 2$) applies a decoding map
$\varphi_{i,n}(Y_i^n, S_i^n, W_{\bar{i}|i}, E_1^{m_2}, E_2^{m_1})$ to its received signal $Y_i^n$,
its local channel state $S_i^n$, its cached interference $W_{\bar{i}|i}$, and the cache-index masks
$E^n = (E_1^{m_2}, E_2^{m_1})$ to produce an estimate $\widehat{W}_i \in \mathbb{F}_2^{m_i}$. -/
@[ext]
structure NoCSITBlockDecoder (n m₁ m₂ : ℕ) where
  /-- Receiver 1 decoding function $\varphi_{1,n}(Y_1^n, S_1^n, W_{2|1}, E_1^{m_2}, E_2^{m_1})$. -/
  decode₁ : (Fin n → ZMod 2) → (Fin n → Bool) → (Fin m₂ → ZMod 2) →
    (Fin m₂ → Bool) → (Fin m₁ → Bool) → (Fin m₁ → ZMod 2)
  /-- Receiver 2 decoding function $\varphi_{2,n}(Y_2^n, S_2^n, W_{1|2}, E_1^{m_2}, E_2^{m_1})$. -/
  decode₂ : (Fin n → ZMod 2) → (Fin n → Bool) → (Fin m₁ → ZMod 2) →
    (Fin m₂ → Bool) → (Fin m₁ → Bool) → (Fin m₂ → ZMod 2)

instance NoCSITBlockDecoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (NoCSITBlockDecoder n m₁ m₂) :=
  ⟨⟨fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ ↦ 0⟩⟩

/-- Receiver 1's message estimate $\widehat{W}_1$ under a `NoCSITBlockDecoder`. -/
def NoCSITBlockDecoder.estimateW1 {n m₁ m₂ : ℕ} (dec : NoCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂) :
    Fin m₁ → ZMod 2 :=
  dec.decode₁ (blockErasureOutput g.s₁ x) g.s₁ (cachedMsg g.e₁ w₂) g.e₁ g.e₂

lemma NoCSITBlockDecoder.estimateW1_def {n m₁ m₂ : ℕ} (dec : NoCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂) :
    dec.estimateW1 x w₂ g =
      dec.decode₁ (blockErasureOutput g.s₁ x) g.s₁ (cachedMsg g.e₁ w₂) g.e₁ g.e₂ := by rfl

@[simp, grind =]
theorem NoCSITBlockDecoder.estimateW1_apply {n m₁ m₂ : ℕ} (dec : NoCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂) (ℓ : Fin m₁) :
    dec.estimateW1 x w₂ g ℓ =
      dec.decode₁ (blockErasureOutput g.s₁ x) g.s₁ (cachedMsg g.e₁ w₂) g.e₁ g.e₂ ℓ := by rfl

/-- Receiver 2's message estimate $\widehat{W}_2$ under a `NoCSITBlockDecoder`. -/
def NoCSITBlockDecoder.estimateW2 {n m₁ m₂ : ℕ} (dec : NoCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2) (g : GlobalStateCache n m₁ m₂) :
    Fin m₂ → ZMod 2 :=
  dec.decode₂ (blockErasureOutput g.s₂ x) g.s₂ (cachedMsg g.e₂ w₁) g.e₁ g.e₂

lemma NoCSITBlockDecoder.estimateW2_def {n m₁ m₂ : ℕ} (dec : NoCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2) (g : GlobalStateCache n m₁ m₂) :
    dec.estimateW2 x w₁ g =
      dec.decode₂ (blockErasureOutput g.s₂ x) g.s₂ (cachedMsg g.e₂ w₁) g.e₁ g.e₂ := by rfl

@[simp, grind =]
theorem NoCSITBlockDecoder.estimateW2_apply {n m₁ m₂ : ℕ} (dec : NoCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2) (g : GlobalStateCache n m₁ m₂) (ℓ : Fin m₂) :
    dec.estimateW2 x w₁ g ℓ =
      dec.decode₂ (blockErasureOutput g.s₂ x) g.s₂ (cachedMsg g.e₂ w₁) g.e₁ g.e₂ ℓ := by rfl

/-- Swapping the two receivers in a `NoCSITBlockDecoder`. -/
def NoCSITBlockDecoder.swap {n m₁ m₂ : ℕ} (dec : NoCSITBlockDecoder n m₁ m₂) :
    NoCSITBlockDecoder n m₂ m₁ where
  decode₁ y s wCached e₂ e₁ := dec.decode₂ y s wCached e₁ e₂
  decode₂ y s wCached e₂ e₁ := dec.decode₁ y s wCached e₁ e₂

@[simp, grind =]
theorem NoCSITBlockDecoder.estimateW1_swap {n m₁ m₂ : ℕ} (dec : NoCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2) (g : GlobalStateCache n m₂ m₁) :
    dec.swap.estimateW1 x w₁ g = dec.estimateW2 x w₁ g.swap := by
  ext ℓ; simp [NoCSITBlockDecoder.swap]

@[simp, grind =]
theorem NoCSITBlockDecoder.estimateW2_swap {n m₁ m₂ : ℕ} (dec : NoCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₂ m₁) :
    dec.swap.estimateW2 x w₂ g = dec.estimateW1 x w₂ g.swap := by
  ext ℓ; simp [NoCSITBlockDecoder.swap]

/-- **One-sided delayed-CSIT (DN) block decoder pair** (`\label{Section:Problem_BIC}`, line 302):
when receiver 1 feeds back $S_1^n$, only the no-feedback receiver $\mathsf{Rx}_2$ knows the global
channel state $S^n = (S_1^n, S_2^n)$, whereas $\mathsf{Rx}_1$ knows only its local state $S_1^n$. -/
@[ext]
structure OneSidedDelayedCSITBlockDecoder (n m₁ m₂ : ℕ) where
  /-- Receiver 1 decoding function $\varphi_{1,n}(Y_1^n, S_1^n, W_{2|1}, E_1^{m_2}, E_2^{m_1})$. -/
  decode₁ : (Fin n → ZMod 2) → (Fin n → Bool) → (Fin m₂ → ZMod 2) →
    (Fin m₂ → Bool) → (Fin m₁ → Bool) → (Fin m₁ → ZMod 2)
  /-- Receiver 2 decoding function
  $\varphi_{2,n}(Y_2^n, S_1^n, S_2^n, W_{1|2}, E_1^{m_2}, E_2^{m_1})$. -/
  decode₂ : (Fin n → ZMod 2) → (Fin n → Bool) → (Fin n → Bool) →
    (Fin m₁ → ZMod 2) → (Fin m₂ → Bool) → (Fin m₁ → Bool) → (Fin m₂ → ZMod 2)

instance OneSidedDelayedCSITBlockDecoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (OneSidedDelayedCSITBlockDecoder n m₁ m₂) :=
  ⟨⟨fun _ _ _ _ _ ↦ 0, fun _ _ _ _ _ _ ↦ 0⟩⟩

/-- Receiver 1's message estimate $\widehat{W}_1$ under a `OneSidedDelayedCSITBlockDecoder`. -/
def OneSidedDelayedCSITBlockDecoder.estimateW1 {n m₁ m₂ : ℕ}
    (dec : OneSidedDelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂) :
    Fin m₁ → ZMod 2 :=
  dec.decode₁ (blockErasureOutput g.s₁ x) g.s₁ (cachedMsg g.e₁ w₂) g.e₁ g.e₂

lemma OneSidedDelayedCSITBlockDecoder.estimateW1_def {n m₁ m₂ : ℕ}
    (dec : OneSidedDelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂) :
    dec.estimateW1 x w₂ g =
      dec.decode₁ (blockErasureOutput g.s₁ x) g.s₁ (cachedMsg g.e₁ w₂) g.e₁ g.e₂ := by rfl

@[simp, grind =]
theorem OneSidedDelayedCSITBlockDecoder.estimateW1_apply {n m₁ m₂ : ℕ}
    (dec : OneSidedDelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂) (ℓ : Fin m₁) :
    dec.estimateW1 x w₂ g ℓ =
      dec.decode₁ (blockErasureOutput g.s₁ x) g.s₁ (cachedMsg g.e₁ w₂) g.e₁ g.e₂ ℓ := by rfl

/-- Receiver 2's message estimate $\widehat{W}_2$ under a `OneSidedDelayedCSITBlockDecoder`. -/
def OneSidedDelayedCSITBlockDecoder.estimateW2 {n m₁ m₂ : ℕ}
    (dec : OneSidedDelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2) (g : GlobalStateCache n m₁ m₂) :
    Fin m₂ → ZMod 2 :=
  dec.decode₂ (blockErasureOutput g.s₂ x) g.s₁ g.s₂ (cachedMsg g.e₂ w₁) g.e₁ g.e₂

lemma OneSidedDelayedCSITBlockDecoder.estimateW2_def {n m₁ m₂ : ℕ}
    (dec : OneSidedDelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2) (g : GlobalStateCache n m₁ m₂) :
    dec.estimateW2 x w₁ g =
      dec.decode₂ (blockErasureOutput g.s₂ x) g.s₁ g.s₂ (cachedMsg g.e₂ w₁) g.e₁ g.e₂ := by rfl

@[simp, grind =]
theorem OneSidedDelayedCSITBlockDecoder.estimateW2_apply {n m₁ m₂ : ℕ}
    (dec : OneSidedDelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2) (g : GlobalStateCache n m₁ m₂) (ℓ : Fin m₂) :
    dec.estimateW2 x w₁ g ℓ =
      dec.decode₂ (blockErasureOutput g.s₂ x) g.s₁ g.s₂ (cachedMsg g.e₂ w₁) g.e₁ g.e₂ ℓ := by rfl

/-- **Global delayed-CSIT (DD) block decoder pair** (`\label{Section:Problem_BIC}`, line 302):
both receivers know the global channel state sequence $S^n = (S_1^n, S_2^n)$ and cache-index masks
$E^n = (E_1^{m_2}, E_2^{m_1})$. -/
@[ext]
structure DelayedCSITBlockDecoder (n m₁ m₂ : ℕ) where
  /-- Receiver 1 decoding function
  $\varphi_{1,n}(Y_1^n, S_1^n, S_2^n, W_{2|1}, E_1^{m_2}, E_2^{m_1})$. -/
  decode₁ : (Fin n → ZMod 2) → (Fin n → Bool) → (Fin n → Bool) →
    (Fin m₂ → ZMod 2) → (Fin m₂ → Bool) → (Fin m₁ → Bool) → (Fin m₁ → ZMod 2)
  /-- Receiver 2 decoding function
  $\varphi_{2,n}(Y_2^n, S_1^n, S_2^n, W_{1|2}, E_1^{m_2}, E_2^{m_1})$. -/
  decode₂ : (Fin n → ZMod 2) → (Fin n → Bool) → (Fin n → Bool) →
    (Fin m₁ → ZMod 2) → (Fin m₂ → Bool) → (Fin m₁ → Bool) → (Fin m₂ → ZMod 2)

instance DelayedCSITBlockDecoder.instInhabited (n m₁ m₂ : ℕ) :
    Inhabited (DelayedCSITBlockDecoder n m₁ m₂) :=
  ⟨⟨fun _ _ _ _ _ _ ↦ 0, fun _ _ _ _ _ _ ↦ 0⟩⟩

/-- Receiver 1's message estimate $\widehat{W}_1$ under a `DelayedCSITBlockDecoder`. -/
def DelayedCSITBlockDecoder.estimateW1 {n m₁ m₂ : ℕ} (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂) :
    Fin m₁ → ZMod 2 :=
  dec.decode₁ (blockErasureOutput g.s₁ x) g.s₁ g.s₂ (cachedMsg g.e₁ w₂) g.e₁ g.e₂

lemma DelayedCSITBlockDecoder.estimateW1_def {n m₁ m₂ : ℕ} (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂) :
    dec.estimateW1 x w₂ g =
      dec.decode₁ (blockErasureOutput g.s₁ x) g.s₁ g.s₂ (cachedMsg g.e₁ w₂) g.e₁ g.e₂ := by rfl

@[simp, grind =]
theorem DelayedCSITBlockDecoder.estimateW1_apply {n m₁ m₂ : ℕ}
    (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂) (ℓ : Fin m₁) :
    dec.estimateW1 x w₂ g ℓ =
      dec.decode₁ (blockErasureOutput g.s₁ x) g.s₁ g.s₂ (cachedMsg g.e₁ w₂) g.e₁ g.e₂ ℓ := by rfl

/-- Receiver 2's message estimate $\widehat{W}_2$ under a `DelayedCSITBlockDecoder`. -/
def DelayedCSITBlockDecoder.estimateW2 {n m₁ m₂ : ℕ} (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2) (g : GlobalStateCache n m₁ m₂) :
    Fin m₂ → ZMod 2 :=
  dec.decode₂ (blockErasureOutput g.s₂ x) g.s₁ g.s₂ (cachedMsg g.e₂ w₁) g.e₁ g.e₂

lemma DelayedCSITBlockDecoder.estimateW2_def {n m₁ m₂ : ℕ} (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2) (g : GlobalStateCache n m₁ m₂) :
    dec.estimateW2 x w₁ g =
      dec.decode₂ (blockErasureOutput g.s₂ x) g.s₁ g.s₂ (cachedMsg g.e₂ w₁) g.e₁ g.e₂ := by rfl

@[simp, grind =]
theorem DelayedCSITBlockDecoder.estimateW2_apply {n m₁ m₂ : ℕ}
    (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2) (g : GlobalStateCache n m₁ m₂) (ℓ : Fin m₂) :
    dec.estimateW2 x w₁ g ℓ =
      dec.decode₂ (blockErasureOutput g.s₂ x) g.s₁ g.s₂ (cachedMsg g.e₂ w₁) g.e₁ g.e₂ ℓ := by rfl

/-- Swapping the two receivers in a `DelayedCSITBlockDecoder`. -/
def DelayedCSITBlockDecoder.swap {n m₁ m₂ : ℕ} (dec : DelayedCSITBlockDecoder n m₁ m₂) :
    DelayedCSITBlockDecoder n m₂ m₁ where
  decode₁ y s₂ s₁ wCached e₂ e₁ := dec.decode₂ y s₁ s₂ wCached e₁ e₂
  decode₂ y s₂ s₁ wCached e₂ e₁ := dec.decode₁ y s₁ s₂ wCached e₁ e₂

@[simp, grind =]
theorem DelayedCSITBlockDecoder.estimateW1_swap {n m₁ m₂ : ℕ}
    (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2) (g : GlobalStateCache n m₂ m₁) :
    dec.swap.estimateW1 x w₁ g = dec.estimateW2 x w₁ g.swap := by
  ext ℓ; simp [DelayedCSITBlockDecoder.swap]

@[simp, grind =]
theorem DelayedCSITBlockDecoder.estimateW2_swap {n m₁ m₂ : ℕ}
    (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₂ m₁) :
    dec.swap.estimateW2 x w₂ g = dec.estimateW1 x w₂ g.swap := by
  ext ℓ; simp [DelayedCSITBlockDecoder.swap]

/-- Upgrading a `NoCSITBlockDecoder` to a `OneSidedDelayedCSITBlockDecoder`. -/
def NoCSITBlockDecoder.toOneSidedDelayedCSITBlockDecoder {n m₁ m₂ : ℕ}
    (dec : NoCSITBlockDecoder n m₁ m₂) : OneSidedDelayedCSITBlockDecoder n m₁ m₂ where
  decode₁ := dec.decode₁
  decode₂ y₂ _ s₂ w₁Cached e₁ e₂ := dec.decode₂ y₂ s₂ w₁Cached e₁ e₂

@[simp, grind =]
theorem NoCSITBlockDecoder.estimateW1_toOneSidedDelayedCSITBlockDecoder {n m₁ m₂ : ℕ}
    (dec : NoCSITBlockDecoder n m₁ m₂) (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    dec.toOneSidedDelayedCSITBlockDecoder.estimateW1 x w₂ g = dec.estimateW1 x w₂ g := by rfl

@[simp, grind =]
theorem NoCSITBlockDecoder.estimateW2_toOneSidedDelayedCSITBlockDecoder {n m₁ m₂ : ℕ}
    (dec : NoCSITBlockDecoder n m₁ m₂) (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    dec.toOneSidedDelayedCSITBlockDecoder.estimateW2 x w₁ g = dec.estimateW2 x w₁ g := by rfl

/-- Upgrading a `OneSidedDelayedCSITBlockDecoder` to a `DelayedCSITBlockDecoder`. -/
def OneSidedDelayedCSITBlockDecoder.toDelayedCSITBlockDecoder {n m₁ m₂ : ℕ}
    (dec : OneSidedDelayedCSITBlockDecoder n m₁ m₂) : DelayedCSITBlockDecoder n m₁ m₂ where
  decode₁ y₁ s₁ _ w₂Cached e₁ e₂ := dec.decode₁ y₁ s₁ w₂Cached e₁ e₂
  decode₂ := dec.decode₂

@[simp, grind =]
theorem OneSidedDelayedCSITBlockDecoder.estimateW1_toDelayedCSITBlockDecoder {n m₁ m₂ : ℕ}
    (dec : OneSidedDelayedCSITBlockDecoder n m₁ m₂) (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    dec.toDelayedCSITBlockDecoder.estimateW1 x w₂ g = dec.estimateW1 x w₂ g := by rfl

@[simp, grind =]
theorem OneSidedDelayedCSITBlockDecoder.estimateW2_toDelayedCSITBlockDecoder {n m₁ m₂ : ℕ}
    (dec : OneSidedDelayedCSITBlockDecoder n m₁ m₂) (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    dec.toDelayedCSITBlockDecoder.estimateW2 x w₁ g = dec.estimateW2 x w₁ g := by rfl

/-- Upgrading a `NoCSITBlockDecoder` directly to a `DelayedCSITBlockDecoder`. -/
def NoCSITBlockDecoder.toDelayedCSITBlockDecoder {n m₁ m₂ : ℕ}
    (dec : NoCSITBlockDecoder n m₁ m₂) : DelayedCSITBlockDecoder n m₁ m₂ :=
  dec.toOneSidedDelayedCSITBlockDecoder.toDelayedCSITBlockDecoder

@[simp, grind =]
theorem NoCSITBlockDecoder.estimateW1_toDelayedCSITBlockDecoder {n m₁ m₂ : ℕ}
    (dec : NoCSITBlockDecoder n m₁ m₂) (x : Fin n → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    dec.toDelayedCSITBlockDecoder.estimateW1 x w₂ g = dec.estimateW1 x w₂ g := by rfl

@[simp, grind =]
theorem NoCSITBlockDecoder.estimateW2_toDelayedCSITBlockDecoder {n m₁ m₂ : ℕ}
    (dec : NoCSITBlockDecoder n m₁ m₂) (x : Fin n → ZMod 2) (w₁ : Fin m₁ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    dec.toDelayedCSITBlockDecoder.estimateW2 x w₁ g = dec.estimateW2 x w₁ g := by rfl

end BlockDecoders

/-! ### 2. Global state/cache law, joint channel law, and average error probabilities -/

section ErrorProbabilities

/-- Joint probability mass function of the global channel state and cache index realization
$G^n = (S_1^n, S_2^n, E_1^{m_2}, E_2^{m_1})$ under independent i.i.d.
Bernoulli $(1 - \delta_1)$, $(1 - \delta_2)$, $(1 - \epsilon_1)$, and $(1 - \epsilon_2)$ laws. -/
noncomputable def globalStateCachePMF (n m₁ m₂ : ℕ) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    PMF (GlobalStateCache n m₁ m₂) :=
  (iidBernoulliPMF n δ₁ hδ₁0 hδ₁1).bind fun s₁ ↦
    (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1).bind fun s₂ ↦
      (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1).bind fun e₁ ↦
        (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1).map fun e₂ ↦ ⟨s₁, s₂, e₁, e₂⟩

lemma globalStateCachePMF_def (n m₁ m₂ : ℕ) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      (iidBernoulliPMF n δ₁ hδ₁0 hδ₁1).bind fun s₁ ↦
        (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1).bind fun s₂ ↦
          (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1).bind fun e₁ ↦
            (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1).map fun e₂ ↦ ⟨s₁, s₂, e₁, e₂⟩ := by rfl

@[simp, grind =]
theorem globalStateCachePMF_apply (n m₁ m₂ : ℕ) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (g : GlobalStateCache n m₁ m₂) :
    globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g =
      iidBernoulliPMF n δ₁ hδ₁0 hδ₁1 g.s₁ *
        (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1 g.s₂ *
          (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1 g.e₁ * iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 g.e₂)) := by
  rw [globalStateCachePMF_def, PMF.bind_apply, tsum_fintype,
    Finset.sum_eq_single g.s₁ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
  · rw [PMF.bind_apply, tsum_fintype,
      Finset.sum_eq_single g.s₂ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [PMF.bind_apply, tsum_fintype,
        Finset.sum_eq_single g.e₁ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · rw [PMF.map_apply, tsum_fintype,
          Finset.sum_eq_single g.e₂ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · simp
        · intro e₂ _ he₂
          have hne : g ≠ ⟨g.s₁, g.s₂, g.e₁, e₂⟩ := fun h ↦ he₂ (congrArg GlobalStateCache.e₂ h).symm
          simp [hne]
      · intro e₁ _ he₁
        rw [PMF.map_apply, tsum_fintype]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e₂ _ ↦ ?_)
        have hne : g ≠ ⟨g.s₁, g.s₂, e₁, e₂⟩ := fun h ↦ he₁ (congrArg GlobalStateCache.e₁ h).symm
        simp [hne]
    · intro s₂ _ hs₂
      rw [PMF.bind_apply, tsum_fintype]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e₁ _ ↦ ?_)
      rw [PMF.map_apply, tsum_fintype]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e₂ _ ↦ ?_)
      have hne : g ≠ ⟨g.s₁, s₂, e₁, e₂⟩ := fun h ↦ hs₂ (congrArg GlobalStateCache.s₂ h).symm
      simp [hne]
  · intro s₁ _ hs₁
    rw [PMF.bind_apply, tsum_fintype]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s₂ _ ↦ ?_)
    rw [PMF.bind_apply, tsum_fintype]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e₁ _ ↦ ?_)
    rw [PMF.map_apply, tsum_fintype]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e₂ _ ↦ ?_)
    have hne : g ≠ ⟨s₁, s₂, e₁, e₂⟩ := fun h ↦ hs₁ (congrArg GlobalStateCache.s₁ h).symm
    simp [hne]

theorem globalStateCachePMF_swap (n m₁ m₂ : ℕ) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (g : GlobalStateCache n m₂ m₁) :
    globalStateCachePMF n m₂ m₁ δ₂ δ₁ ε₂ ε₁ hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1 g =
      globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g.swap := by
  simp only [globalStateCachePMF_apply, GlobalStateCache.swap_s₁, GlobalStateCache.swap_s₂,
    GlobalStateCache.swap_e₁, GlobalStateCache.swap_e₂]
  ac_rfl

/-- Canonical sample space $\Omega_{n, m_1, m_2} = \mathbb{F}_2^{m_1} \times \mathbb{F}_2^{m_2}
\times \mathcal{G}_{n, m_1, m_2}$. -/
abbrev JointChannelSample (n m₁ m₂ : ℕ) :=
  (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂

/-- Joint probability mass function on `JointChannelSample n m₁ m₂` combining independent uniform
messages $W_1, W_2$ and independent global channel/cache state $G^n$. -/
noncomputable def jointChannelPMF (n m₁ m₂ : ℕ) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    PMF (JointChannelSample n m₁ m₂) :=
  (PMF.uniformFintype (Fin m₁ → ZMod 2)).bind fun w₁ ↦
    (PMF.uniformFintype (Fin m₂ → ZMod 2)).bind fun w₂ ↦
      (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).map
        fun g ↦ (w₁, w₂, g)

lemma jointChannelPMF_def (n m₁ m₂ : ℕ) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      (PMF.uniformFintype (Fin m₁ → ZMod 2)).bind fun w₁ ↦
        (PMF.uniformFintype (Fin m₂ → ZMod 2)).bind fun w₂ ↦
          (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).map
            fun g ↦ (w₁, w₂, g) := by rfl

@[simp, grind =]
theorem jointChannelPMF_apply (n m₁ m₂ : ℕ) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (ω : JointChannelSample n m₁ m₂) :
    jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ω =
      (Fintype.card (Fin m₁ → ZMod 2) : ℝ≥0∞)⁻¹ *
        ((Fintype.card (Fin m₂ → ZMod 2) : ℝ≥0∞)⁻¹ *
          globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ω.2.2) := by
  rcases ω with ⟨w₁, w₂, g⟩
  rw [jointChannelPMF_def, PMF.bind_apply, tsum_fintype,
    Finset.sum_eq_single w₁ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
  · rw [PMF.bind_apply, tsum_fintype,
      Finset.sum_eq_single w₂ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [PMF.map_apply, tsum_fintype,
        Finset.sum_eq_single g _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp [PMF.uniformFintype_apply]
      · intro g' _ hg'
        have hne : (w₁, w₂, g) ≠ (w₁, w₂, g') :=
          fun h ↦ hg' (congrArg (fun p : JointChannelSample n m₁ m₂ ↦ p.2.2) h).symm
        simp [hne]
    · intro w₂' _ hw₂'
      rw [PMF.map_apply, tsum_fintype]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g' _ ↦ ?_)
      have hne : (w₁, w₂, g) ≠ (w₁, w₂', g') :=
        fun h ↦ hw₂' (congrArg (fun p : JointChannelSample n m₁ m₂ ↦ p.2.1) h).symm
      simp [hne]
  · intro w₁' _ hw₁'
    rw [PMF.bind_apply, tsum_fintype]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w₂' _ ↦ ?_)
    rw [PMF.map_apply, tsum_fintype]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g' _ ↦ ?_)
    have hne : (w₁, w₂, g) ≠ (w₁', w₂', g') :=
      fun h ↦ hw₁' (congrArg (fun p : JointChannelSample n m₁ m₂ ↦ p.1) h).symm
    simp [hne]

/-- Pointwise decoding error indicator $\mathbf{1}\{\widehat{W}_1 \neq W_1\} \in \{0, 1\}$ at
receiver 1. -/
def rx1ErrorIndicator {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) : ℝ :=
  if dec.estimateW1 (enc.transmittedWord w₁ w₂ g) w₂ g ≠ w₁ then 1 else 0

lemma rx1ErrorIndicator_def {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    rx1ErrorIndicator enc dec w₁ w₂ g =
      if dec.estimateW1 (enc.transmittedWord w₁ w₂ g) w₂ g ≠ w₁ then 1 else 0 := by rfl

/-- Pointwise decoding error indicator $\mathbf{1}\{\widehat{W}_2 \neq W_2\} \in \{0, 1\}$ at
receiver 2. -/
def rx2ErrorIndicator {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) : ℝ :=
  if dec.estimateW2 (enc.transmittedWord w₁ w₂ g) w₁ g ≠ w₂ then 1 else 0

lemma rx2ErrorIndicator_def {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) :
    rx2ErrorIndicator enc dec w₁ w₂ g =
      if dec.estimateW2 (enc.transmittedWord w₁ w₂ g) w₁ g ≠ w₂ then 1 else 0 := by rfl

theorem rx1ErrorIndicator_nonneg {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) : 0 ≤ rx1ErrorIndicator enc dec w₁ w₂ g := by
  rw [rx1ErrorIndicator_def]; split_ifs <;> norm_num

theorem rx1ErrorIndicator_le_one {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) : rx1ErrorIndicator enc dec w₁ w₂ g ≤ 1 := by
  rw [rx1ErrorIndicator_def]; split_ifs <;> norm_num

theorem rx2ErrorIndicator_nonneg {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) : 0 ≤ rx2ErrorIndicator enc dec w₁ w₂ g := by
  rw [rx2ErrorIndicator_def]; split_ifs <;> norm_num

theorem rx2ErrorIndicator_le_one {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (g : GlobalStateCache n m₁ m₂) : rx2ErrorIndicator enc dec w₁ w₂ g ≤ 1 := by
  rw [rx2ErrorIndicator_def]; split_ifs <;> norm_num

theorem rx1ErrorIndicator_eq_zero_of_estimateW1 {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (h : dec.estimateW1 (enc.transmittedWord w₁ w₂ g) w₂ g = w₁) :
    rx1ErrorIndicator enc dec w₁ w₂ g = 0 := by
  simp [rx1ErrorIndicator_def, h]

theorem rx2ErrorIndicator_eq_zero_of_estimateW2 {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂)
    (h : dec.estimateW2 (enc.transmittedWord w₁ w₂ g) w₁ g = w₂) :
    rx2ErrorIndicator enc dec w₁ w₂ g = 0 := by
  simp [rx2ErrorIndicator_def, h]

/-- Conditional probability of decoding error $P(\widehat{W}_1 \neq W_1 \mid W_1 = w_1, W_2 = w_2)$
at receiver 1 over the random global state and cache realization $G^n$. -/
noncomputable def rx1CondErrorProb {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) : ℝ :=
  ∑ g : GlobalStateCache n m₁ m₂,
    (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal *
      rx1ErrorIndicator enc dec w₁ w₂ g

lemma rx1CondErrorProb_def {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) :
    rx1CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w₁ w₂ =
      ∑ g : GlobalStateCache n m₁ m₂,
        (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal *
          rx1ErrorIndicator enc dec w₁ w₂ g := by rfl

/-- Conditional probability of decoding error $P(\widehat{W}_2 \neq W_2 \mid W_1 = w_1, W_2 = w_2)$
at receiver 2 over the random global state and cache realization $G^n$. -/
noncomputable def rx2CondErrorProb {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) : ℝ :=
  ∑ g : GlobalStateCache n m₁ m₂,
    (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal *
      rx2ErrorIndicator enc dec w₁ w₂ g

lemma rx2CondErrorProb_def {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) :
    rx2CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w₁ w₂ =
      ∑ g : GlobalStateCache n m₁ m₂,
        (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal *
          rx2ErrorIndicator enc dec w₁ w₂ g := by rfl

theorem rx1CondErrorProb_nonneg {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) :
    0 ≤ rx1CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w₁ w₂ :=
  Finset.sum_nonneg fun g _ ↦
    mul_nonneg ENNReal.toReal_nonneg (rx1ErrorIndicator_nonneg enc dec w₁ w₂ g)

theorem rx1CondErrorProb_le_one {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) :
    rx1CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w₁ w₂ ≤ 1 := by
  let p := globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  calc
    rx1CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w₁ w₂ ≤
        ∑ g : GlobalStateCache n m₁ m₂, (p g).toReal * 1 :=
      Finset.sum_le_sum fun g _ ↦
        mul_le_mul_of_nonneg_left (rx1ErrorIndicator_le_one enc dec w₁ w₂ g) ENNReal.toReal_nonneg
    _ = 1 := by simp [p.sum_toReal_eq_one]

theorem rx2CondErrorProb_nonneg {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) :
    0 ≤ rx2CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w₁ w₂ :=
  Finset.sum_nonneg fun g _ ↦
    mul_nonneg ENNReal.toReal_nonneg (rx2ErrorIndicator_nonneg enc dec w₁ w₂ g)

theorem rx2CondErrorProb_le_one {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) :
    rx2CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w₁ w₂ ≤ 1 := by
  let p := globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  calc
    rx2CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w₁ w₂ ≤
        ∑ g : GlobalStateCache n m₁ m₂, (p g).toReal * 1 :=
      Finset.sum_le_sum fun g _ ↦
        mul_le_mul_of_nonneg_left (rx2ErrorIndicator_le_one enc dec w₁ w₂ g) ENNReal.toReal_nonneg
    _ = 1 := by simp [p.sum_toReal_eq_one]

/-- **Receiver 1 average block probability of error** $\lambda_{1,n} = \mathbb{E}[P(\widehat{W}_1
\neq W_1)]$ (`\label{Section:Problem_BIC}`, Eq. (7), line 304). -/
noncomputable def rx1AvgErrorProb {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : ℝ :=
  (Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) : ℝ)⁻¹ *
    ∑ w : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2),
      rx1CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w.1 w.2

lemma rx1AvgErrorProb_def {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      (Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) : ℝ)⁻¹ *
        ∑ w : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2),
          rx1CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w.1 w.2 :=
  by rfl

/-- **Receiver 2 average block probability of error** $\lambda_{2,n} = \mathbb{E}[P(\widehat{W}_2
\neq W_2)]$ (`\label{Section:Problem_BIC}`, Eq. (7), line 304). -/
noncomputable def rx2AvgErrorProb {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : ℝ :=
  (Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) : ℝ)⁻¹ *
    ∑ w : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2),
      rx2CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w.1 w.2

lemma rx2AvgErrorProb_def {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      (Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) : ℝ)⁻¹ *
        ∑ w : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2),
          rx2CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w.1 w.2 :=
  by rfl

theorem rx1AvgErrorProb_nonneg {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    0 ≤ rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun w _ ↦
      rx1CondErrorProb_nonneg enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w.1 w.2)

theorem rx1AvgErrorProb_le_one {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ≤ 1 := by
  rw [rx1AvgErrorProb_def]
  have hcard_pos : (0 : ℝ) < Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  calc
    (Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) : ℝ)⁻¹ *
        ∑ w : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2),
          rx1CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w.1 w.2 ≤
      (Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) : ℝ)⁻¹ *
        ∑ _w : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2), (1 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun w _ ↦
          rx1CondErrorProb_le_one enc dec δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w.1 w.2)
        (inv_nonneg.mpr hcard_pos.le)
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_pos.ne']

theorem rx2AvgErrorProb_nonneg {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    0 ≤ rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun w _ ↦
      rx2CondErrorProb_nonneg enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w.1 w.2)

theorem rx2AvgErrorProb_le_one {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ≤ 1 := by
  rw [rx2AvgErrorProb_def]
  have hcard_pos : (0 : ℝ) < Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  calc
    (Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) : ℝ)⁻¹ *
        ∑ w : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2),
          rx2CondErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w.1 w.2 ≤
      (Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) : ℝ)⁻¹ *
        ∑ _w : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2), (1 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun w _ ↦
          rx2CondErrorProb_le_one enc dec δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 w.1 w.2)
        (inv_nonneg.mpr hcard_pos.le)
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_pos.ne']

theorem rx1AvgErrorProb_eq_zero_of_estimateW1 {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (h : ∀ (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂),
      dec.estimateW1 (enc.transmittedWord w₁ w₂ g) w₂ g = w₁) :
    rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 = 0 := by
  rw [rx1AvgErrorProb_def, Finset.sum_eq_zero fun w _ ↦ ?_, mul_zero]
  rw [rx1CondErrorProb_def]
  exact Finset.sum_eq_zero fun g _ ↦ by
    rw [rx1ErrorIndicator_eq_zero_of_estimateW1 enc dec w.1 w.2 g (h w.1 w.2 g), mul_zero]

theorem rx2AvgErrorProb_eq_zero_of_estimateW2 {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (h : ∀ (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2) (g : GlobalStateCache n m₁ m₂),
      dec.estimateW2 (enc.transmittedWord w₁ w₂ g) w₁ g = w₂) :
    rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 = 0 := by
  rw [rx2AvgErrorProb_def, Finset.sum_eq_zero fun w _ ↦ ?_, mul_zero]
  rw [rx2CondErrorProb_def]
  exact Finset.sum_eq_zero fun g _ ↦ by
    rw [rx2ErrorIndicator_eq_zero_of_estimateW2 enc dec w.1 w.2 g (h w.1 w.2 g), mul_zero]

/-- Swapping receivers swaps `rx1AvgErrorProb` and `rx2AvgErrorProb`. -/
theorem rx1AvgErrorProb_swap {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    rx1AvgErrorProb enc.swap dec.swap δ₂ δ₁ ε₂ ε₁ hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1 =
      rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  rw [rx1AvgErrorProb_def, rx2AvgErrorProb_def,
    Fintype.card_congr (Equiv.prodComm (Fin m₂ → ZMod 2) (Fin m₁ → ZMod 2))]
  congr 1
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun w ↦ ?_
  rw [rx1CondErrorProb_def, rx2CondErrorProb_def]
  let eSwap : GlobalStateCache n m₂ m₁ ≃ GlobalStateCache n m₁ m₂ :=
    ⟨GlobalStateCache.swap, GlobalStateCache.swap, GlobalStateCache.swap_swap,
      GlobalStateCache.swap_swap⟩
  refine Fintype.sum_equiv eSwap _ _ fun g ↦ ?_
  rw [globalStateCachePMF_swap]
  simp only [eSwap, Equiv.coe_fn_mk, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    rx1ErrorIndicator_def, rx2ErrorIndicator_def,
    DelayedCSITBlockDecoder.estimateW1_swap, DelayedCSITNonBlindEncoder.transmittedWord_swap]

/-- Swapping receivers swaps `rx2AvgErrorProb` and `rx1AvgErrorProb`. -/
theorem rx2AvgErrorProb_swap {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (dec : DelayedCSITBlockDecoder n m₁ m₂) (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    rx2AvgErrorProb enc.swap dec.swap δ₂ δ₁ ε₂ ε₁ hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1 =
      rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  rw [rx2AvgErrorProb_def, rx1AvgErrorProb_def,
    Fintype.card_congr (Equiv.prodComm (Fin m₂ → ZMod 2) (Fin m₁ → ZMod 2))]
  congr 1
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun w ↦ ?_
  rw [rx2CondErrorProb_def, rx1CondErrorProb_def]
  let eSwap : GlobalStateCache n m₂ m₁ ≃ GlobalStateCache n m₁ m₂ :=
    ⟨GlobalStateCache.swap, GlobalStateCache.swap, GlobalStateCache.swap_swap,
      GlobalStateCache.swap_swap⟩
  refine Fintype.sum_equiv eSwap _ _ fun g ↦ ?_
  rw [globalStateCachePMF_swap]
  simp only [eSwap, Equiv.coe_fn_mk, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    rx1ErrorIndicator_def, rx2ErrorIndicator_def,
    DelayedCSITBlockDecoder.estimateW2_swap, DelayedCSITNonBlindEncoder.transmittedWord_swap]

/-- Exact measure-real bridge for receiver 1: under `(jointChannelPMF ...).toMeasure`, the
probability of $\{\widehat{W}_1 \neq W_1\}$ equals `rx1AvgErrorProb`. -/
theorem measureReal_error_rx1_eq_rx1AvgErrorProb {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure.real
        {ω : JointChannelSample n m₁ m₂ |
          dec.estimateW1 (enc.transmittedWord ω.1 ω.2.1 ω.2.2) ω.2.1 ω.2.2 ≠ ω.1} =
      rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  let P := jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  let S : Set (JointChannelSample n m₁ m₂) :=
    {ω | dec.estimateW1 (enc.transmittedWord ω.1 ω.2.1 ω.2.2) ω.2.1 ω.2.2 ≠ ω.1}
  change P.toMeasure.real S = _
  rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun ω _ ↦
      ((Set.indicator_le_self S (⇑P) ω).trans_lt (P.apply_lt_top ω)).ne]
  have hind : ∀ ω : JointChannelSample n m₁ m₂,
      (S.indicator (⇑P) ω).toReal =
        (Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) : ℝ)⁻¹ *
          ((globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ω.2.2).toReal *
            rx1ErrorIndicator enc dec ω.1 ω.2.1 ω.2.2) := by
    rintro ⟨w₁, w₂, g⟩
    by_cases herr : dec.estimateW1 (enc.transmittedWord w₁ w₂ g) w₂ g ≠ w₁
    · rw [Set.indicator_of_mem herr]
      have hi : rx1ErrorIndicator enc dec w₁ w₂ g = 1 := by simp [rx1ErrorIndicator_def, herr]
      rw [hi, mul_one]
      simp only [P, jointChannelPMF_apply]
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_prod, Nat.cast_mul, mul_inv,
        mul_assoc]
    · rw [Set.indicator_of_notMem herr]
      have hi : rx1ErrorIndicator enc dec w₁ w₂ g = 0 := by simp [rx1ErrorIndicator_def, herr]
      rw [hi, mul_zero, mul_zero, ENNReal.toReal_zero]
  simp_rw [hind, ← Finset.mul_sum]
  rw [rx1AvgErrorProb_def]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, rx1CondErrorProb_def]

/-- Exact measure-real bridge for receiver 2: under `(jointChannelPMF ...).toMeasure`, the
probability of $\{\widehat{W}_2 \neq W_2\}$ equals `rx2AvgErrorProb`. -/
theorem measureReal_error_rx2_eq_rx2AvgErrorProb {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure.real
        {ω : JointChannelSample n m₁ m₂ |
          dec.estimateW2 (enc.transmittedWord ω.1 ω.2.1 ω.2.2) ω.1 ω.2.2 ≠ ω.2.1} =
      rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  let P := jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  let S : Set (JointChannelSample n m₁ m₂) :=
    {ω | dec.estimateW2 (enc.transmittedWord ω.1 ω.2.1 ω.2.2) ω.1 ω.2.2 ≠ ω.2.1}
  change P.toMeasure.real S = _
  rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun ω _ ↦
      ((Set.indicator_le_self S (⇑P) ω).trans_lt (P.apply_lt_top ω)).ne]
  have hind : ∀ ω : JointChannelSample n m₁ m₂,
      (S.indicator (⇑P) ω).toReal =
        (Fintype.card ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) : ℝ)⁻¹ *
          ((globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ω.2.2).toReal *
            rx2ErrorIndicator enc dec ω.1 ω.2.1 ω.2.2) := by
    rintro ⟨w₁, w₂, g⟩
    by_cases herr : dec.estimateW2 (enc.transmittedWord w₁ w₂ g) w₁ g ≠ w₂
    · rw [Set.indicator_of_mem herr]
      have hi : rx2ErrorIndicator enc dec w₁ w₂ g = 1 := by simp [rx2ErrorIndicator_def, herr]
      rw [hi, mul_one]
      simp only [P, jointChannelPMF_apply]
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_prod, Nat.cast_mul, mul_inv,
        mul_assoc]
    · rw [Set.indicator_of_notMem herr]
      have hi : rx2ErrorIndicator enc dec w₁ w₂ g = 0 := by simp [rx2ErrorIndicator_def, herr]
      rw [hi, mul_zero, mul_zero, ENNReal.toReal_zero]
  simp_rw [hind, ← Finset.mul_sum]
  rw [rx2AvgErrorProb_def]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, rx2CondErrorProb_def]

end ErrorProbabilities

end Papers.arxiv_2105_00323

end
