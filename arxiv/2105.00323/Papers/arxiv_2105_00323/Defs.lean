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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public import PaperLib.InformationTheory.Entropy.SourceCoding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Broadcast Erasure Channel with Distributed Random Cache: Core Channel and Cache Carriers

This module formalizes the Section II downlink erasure channel
carriers, decentralized random cache placement, global channel/cache state tuple, and Bernoulli
channel and cache laws of Alireza Vahid, Shih-Chun Lin, I-Hsiang Wang, and Yi-Chun Lai,
*"Content Delivery over Broadcast Erasure Channels with Distributed Random Cache"*
(`arXiv:2105.00323v1`).

## Main declarations

- **Opposite receiver index** (`\bar{i} = 3 - i` in 1-indexed notation, `1 - i` on `Fin 2`):
  `otherReceiver`, `otherReceiverEquiv`.
- **Downlink erasure channel model**:
  `erasureSymbol`, `blockErasureOutput`, `blockErasureOutput_emulate`,
  `blockErasureOutput_or_left`, `erasureSymbol_add_virtual_eq_or`,
  `erasureSymbol_virtual_of_or`, `blockErasureOutput_add_virtual_eq_or`.
- **Decentralized random cache placement**:
  `cachedMsg`, `uncachedMsg`, `cachedMsg_add_uncachedMsg`, `cachedBitCount`,
  `uncachedBitCount`, `cachedBitCount_add_uncachedBitCount`.
- **Global state and cache index tuple and Bernoulli laws**:
  `GlobalStateCache`, `bernoulliBoolPMF`, `bernoulliBoolPMF_or_coupling`,
  `bernoulliBoolPMF_or_independent`, `iidBernoulliPMF`.

## Source correspondence

In `main.tex`:
- `\label{Section:Problem_BIC}`: `otherReceiver`, `otherReceiverEquiv`.
- `\label{eq_DL_channel}`: `erasureSymbol`, `blockErasureOutput`, `blockErasureOutput_emulate`.
- `\label{eq_cacheModel}`: `cachedMsg`, `uncachedMsg`, `cachedBitCount`, `uncachedBitCount`.
- `\label{eq_statecahce}`: `GlobalStateCache`, `bernoulliBoolPMF`, `iidBernoulliPMF`.
- `\label{AppEqwithSideInfoN}`, `\label{LEM:Capacity_Out_BIC_Delayed}`:
  `bernoulliBoolPMF_or_coupling`, `bernoulliBoolPMF_or_independent`,
  `erasureSymbol_add_virtual_eq_or`, `erasureSymbol_virtual_of_or`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal

/-! ### 1. Opposite receiver index (`\bar{i} = 3 - i`) -/

section OtherReceiver

/-- Opposite receiver index $\bar{i} = 3 - i$ (represented on 0-indexed `Fin 2` as `1 - i`),
mapping receiver `0` ($\mathsf{Rx}_1$) to `1` ($\mathsf{Rx}_2$) and receiver `1` to `0`. -/
def otherReceiver (i : Fin 2) : Fin 2 := 1 - i

lemma otherReceiver_def (i : Fin 2) : otherReceiver i = 1 - i := by rfl

@[simp, grind =]
theorem otherReceiver_zero : otherReceiver 0 = 1 := by rfl

@[simp, grind =]
theorem otherReceiver_one : otherReceiver 1 = 0 := by rfl

@[simp, grind =]
theorem otherReceiver_otherReceiver (i : Fin 2) : otherReceiver (otherReceiver i) = i := by
  fin_cases i <;> rfl

/-- For every receiver `i : Fin 2`, `otherReceiver i ≠ i`. -/
theorem otherReceiver_ne (i : Fin 2) : otherReceiver i ≠ i := by
  fin_cases i <;> decide

/-- Self-inverse permutation equivalence on `Fin 2` swapping the two receivers. -/
def otherReceiverEquiv : Fin 2 ≃ Fin 2 where
  toFun := otherReceiver
  invFun := otherReceiver
  left_inv := otherReceiver_otherReceiver
  right_inv := otherReceiver_otherReceiver

@[simp, grind =]
theorem otherReceiverEquiv_apply (i : Fin 2) : otherReceiverEquiv i = otherReceiver i := by rfl

@[simp, grind =]
theorem otherReceiverEquiv_symm : otherReceiverEquiv.symm = otherReceiverEquiv := by rfl

end OtherReceiver

/-! ### 2. Downlink erasure channel model -/

section ErasureChannel

/-- Single-symbol binary erasure channel mapping $Y_i[t] = S_i[t] X[t] \in \mathbb{F}_2$:
when channel state `s = true` ($S_i[t] = 1$), the transmitted bit `x : ZMod 2` is received
noiselessly; when `s = false` ($S_i[t] = 0$), the receiver maps the erasure to `0` (known via
local CSIR $S_i[t]$). -/
def erasureSymbol (s : Bool) (x : ZMod 2) : ZMod 2 :=
  if s then x else 0

lemma erasureSymbol_def (s : Bool) (x : ZMod 2) :
    erasureSymbol s x = if s then x else 0 := by rfl

@[simp, grind =]
theorem erasureSymbol_true (x : ZMod 2) : erasureSymbol true x = x := by rfl

@[simp, grind =]
theorem erasureSymbol_false (x : ZMod 2) : erasureSymbol false x = 0 := by rfl

@[simp, grind =]
theorem erasureSymbol_zero (s : Bool) : erasureSymbol s 0 = 0 := by
  cases s <;> rfl

/-- Linearity of `erasureSymbol` in the channel input over `ZMod 2`. -/
theorem erasureSymbol_add (s : Bool) (x y : ZMod 2) :
    erasureSymbol s (x + y) = erasureSymbol s x + erasureSymbol s y := by
  cases s <;> simp [erasureSymbol]

/-- Multiplicative representation $Y_i[t] = S_i[t] X[t]$ of `erasureSymbol` in `ZMod 2`. -/
theorem erasureSymbol_eq_mul (s : Bool) (x : ZMod 2) :
    erasureSymbol s x = (if s then 1 else 0) * x := by
  cases s <;> simp [erasureSymbol]

@[simp, grind =]
theorem erasureSymbol_idem (s : Bool) (x : ZMod 2) :
    erasureSymbol s (erasureSymbol s x) = erasureSymbol s x := by
  cases s <;> rfl

/-- If state `s₂ = true` implies `s₁ = true`, then applying `erasureSymbol s₂` after
`erasureSymbol s₁` coincides with `erasureSymbol s₂`. -/
theorem erasureSymbol_of_imp {s₁ s₂ : Bool} (h : s₂ = true → s₁ = true) (x : ZMod 2) :
    erasureSymbol s₂ (erasureSymbol s₁ x) = erasureSymbol s₂ x := by
  cases s₂ with
  | false => rfl
  | true => rw [h rfl]; rfl

@[simp, grind =]
theorem erasureSymbol_or_left (s₂ sTilde : Bool) (x : ZMod 2) :
    erasureSymbol s₂ (erasureSymbol (s₂ || sTilde) x) = erasureSymbol s₂ x :=
  erasureSymbol_of_imp (fun h ↦ by simp [h]) x

@[simp, grind =]
theorem erasureSymbol_or_right (s₁ sTilde : Bool) (x : ZMod 2) :
    erasureSymbol s₁ (erasureSymbol (sTilde || s₁) x) = erasureSymbol s₁ x :=
  erasureSymbol_of_imp (fun h ↦ by simp [h]) x

@[simp, grind =]
theorem erasureSymbol_add_not (s : Bool) (x : ZMod 2) :
    erasureSymbol s x + erasureSymbol (!s) x = x := by
  cases s <;> simp [erasureSymbol]

@[simp, grind =]
theorem erasureSymbol_not_add (s : Bool) (x : ZMod 2) :
    erasureSymbol (!s) x + erasureSymbol s x = x := by
  cases s <;> simp [erasureSymbol]

@[simp, grind =]
theorem erasureSymbol_not_right (s : Bool) (x : ZMod 2) :
    erasureSymbol s (erasureSymbol (!s) x) = 0 := by
  cases s <;> rfl

@[simp, grind =]
theorem erasureSymbol_not_left (s : Bool) (x : ZMod 2) :
    erasureSymbol (!s) (erasureSymbol s x) = 0 := by
  cases s <;> rfl

/-- Virtual-channel additive reconstruction identity in `ZMod 2`:
receiving both $Y_2 = S_2 X$ and the virtual incremental output $(1 - S_2) \tilde{S} X$ sums in
`ZMod 2` to $(S_2 \lor \tilde{S}) X$. -/
@[simp, grind =]
theorem erasureSymbol_add_virtual_eq_or (s₂ sTilde : Bool) (x : ZMod 2) :
    erasureSymbol s₂ x + erasureSymbol (!s₂ && sTilde) x =
      erasureSymbol (s₂ || sTilde) x := by
  cases s₂ <;> cases sTilde <;> simp

/-- Applying the virtual incremental erasure mask `!s₂ && sTilde` to the OR-coupled stronger output
`erasureSymbol (s₂ || sTilde) x` recovers `erasureSymbol (!s₂ && sTilde) x`. -/
@[simp, grind =]
theorem erasureSymbol_virtual_of_or (s₂ sTilde : Bool) (x : ZMod 2) :
    erasureSymbol (!s₂ && sTilde) (erasureSymbol (s₂ || sTilde) x) =
      erasureSymbol (!s₂ && sTilde) x := by
  cases s₂ <;> cases sTilde <;> simp

/-- Blockwise downlink erasure channel output $Y_i^n = S_i^n X^n$ over $n$ channel uses. -/
def blockErasureOutput {n : ℕ} (s : Fin n → Bool) (x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun t ↦ erasureSymbol (s t) (x t)

lemma blockErasureOutput_def {n : ℕ} (s : Fin n → Bool) (x : Fin n → ZMod 2) :
    blockErasureOutput s x = fun t ↦ erasureSymbol (s t) (x t) := by rfl

@[simp, grind =]
theorem blockErasureOutput_apply {n : ℕ} (s : Fin n → Bool) (x : Fin n → ZMod 2) (t : Fin n) :
    blockErasureOutput s x t = erasureSymbol (s t) (x t) := by rfl

/-- Blockwise linearity of `blockErasureOutput` in the transmitted codeword over `ZMod 2`. -/
theorem blockErasureOutput_add {n : ℕ} (s : Fin n → Bool) (x y : Fin n → ZMod 2) :
    blockErasureOutput s (x + y) = blockErasureOutput s x + blockErasureOutput s y := by
  ext t; exact erasureSymbol_add (s t) (x t) (y t)

@[simp, grind =]
theorem blockErasureOutput_zero {n : ℕ} (s : Fin n → Bool) :
    blockErasureOutput s (0 : Fin n → ZMod 2) = 0 := by
  ext t; simp

@[simp, grind =]
theorem blockErasureOutput_const_true {n : ℕ} (x : Fin n → ZMod 2) :
    blockErasureOutput (fun _ ↦ true) x = x := by
  ext t; simp

@[simp, grind =]
theorem blockErasureOutput_const_false {n : ℕ} (x : Fin n → ZMod 2) :
    blockErasureOutput (fun _ ↦ false) x = 0 := by
  ext t; simp

/-- Channel emulation identity. -/
theorem blockErasureOutput_emulate {n : ℕ} {s₁ s₂ : Fin n → Bool}
    (h : ∀ t, s₂ t = true → s₁ t = true) (x : Fin n → ZMod 2) :
    blockErasureOutput s₂ (blockErasureOutput s₁ x) = blockErasureOutput s₂ x := by
  ext t; exact erasureSymbol_of_imp (h t) (x t)

@[simp]
theorem blockErasureOutput_or_left {n : ℕ} (s₂ sTilde : Fin n → Bool) (x : Fin n → ZMod 2) :
    blockErasureOutput s₂ (blockErasureOutput (fun t ↦ s₂ t || sTilde t) x) =
      blockErasureOutput s₂ x := by
  ext t; simp

/-- Blockwise virtual-channel additive reconstruction identity. -/
theorem blockErasureOutput_add_virtual_eq_or {n : ℕ} (s₂ sTilde : Fin n → Bool)
    (x : Fin n → ZMod 2) :
    blockErasureOutput s₂ x + blockErasureOutput (fun t ↦ !s₂ t && sTilde t) x =
      blockErasureOutput (fun t ↦ s₂ t || sTilde t) x := by
  ext t; exact erasureSymbol_add_virtual_eq_or (s₂ t) (sTilde t) (x t)

end ErasureChannel

/-! ### 3. Decentralized random cache placement -/

section CachePlacement

/-- Cached message projection $W_{\bar{i}|i}[\ell] = E_i[\ell] W_{\bar{i}}[\ell]$. -/
def cachedMsg {m : ℕ} (e : Fin m → Bool) (w : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  fun ℓ ↦ erasureSymbol (e ℓ) (w ℓ)

lemma cachedMsg_def {m : ℕ} (e : Fin m → Bool) (w : Fin m → ZMod 2) :
    cachedMsg e w = fun ℓ ↦ erasureSymbol (e ℓ) (w ℓ) := by rfl

@[simp, grind =]
theorem cachedMsg_apply {m : ℕ} (e : Fin m → Bool) (w : Fin m → ZMod 2) (ℓ : Fin m) :
    cachedMsg e w ℓ = erasureSymbol (e ℓ) (w ℓ) := by rfl

/-- Uncached message projection $\bar{W}_{\bar{i}|i}[\ell] = (1 - E_i[\ell]) W_{\bar{i}}[\ell]$. -/
def uncachedMsg {m : ℕ} (e : Fin m → Bool) (w : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  fun ℓ ↦ erasureSymbol (!e ℓ) (w ℓ)

lemma uncachedMsg_def {m : ℕ} (e : Fin m → Bool) (w : Fin m → ZMod 2) :
    uncachedMsg e w = fun ℓ ↦ erasureSymbol (!e ℓ) (w ℓ) := by rfl

@[simp, grind =]
theorem uncachedMsg_apply {m : ℕ} (e : Fin m → Bool) (w : Fin m → ZMod 2) (ℓ : Fin m) :
    uncachedMsg e w ℓ = erasureSymbol (!e ℓ) (w ℓ) := by rfl

@[simp, grind =]
theorem cachedMsg_const_true {m : ℕ} (w : Fin m → ZMod 2) :
    cachedMsg (fun _ ↦ true) w = w := by ext ℓ; simp

@[simp, grind =]
theorem cachedMsg_const_false {m : ℕ} (w : Fin m → ZMod 2) :
    cachedMsg (fun _ ↦ false) w = 0 := by ext ℓ; simp

@[simp, grind =]
theorem uncachedMsg_const_true {m : ℕ} (w : Fin m → ZMod 2) :
    uncachedMsg (fun _ ↦ true) w = 0 := by ext ℓ; simp

@[simp, grind =]
theorem uncachedMsg_const_false {m : ℕ} (w : Fin m → ZMod 2) :
    uncachedMsg (fun _ ↦ false) w = w := by ext ℓ; simp

@[simp, grind =]
theorem cachedMsg_zero {m : ℕ} (e : Fin m → Bool) :
    cachedMsg e (0 : Fin m → ZMod 2) = 0 := by ext ℓ; simp

@[simp, grind =]
theorem uncachedMsg_zero {m : ℕ} (e : Fin m → Bool) :
    uncachedMsg e (0 : Fin m → ZMod 2) = 0 := by ext ℓ; simp

theorem cachedMsg_add {m : ℕ} (e : Fin m → Bool) (w₁ w₂ : Fin m → ZMod 2) :
    cachedMsg e (w₁ + w₂) = cachedMsg e w₁ + cachedMsg e w₂ := by
  ext ℓ; exact erasureSymbol_add (e ℓ) (w₁ ℓ) (w₂ ℓ)

theorem uncachedMsg_add {m : ℕ} (e : Fin m → Bool) (w₁ w₂ : Fin m → ZMod 2) :
    uncachedMsg e (w₁ + w₂) = uncachedMsg e w₁ + uncachedMsg e w₂ := by
  ext ℓ; exact erasureSymbol_add (!e ℓ) (w₁ ℓ) (w₂ ℓ)

@[simp, grind =]
theorem cachedMsg_add_uncachedMsg {m : ℕ} (e : Fin m → Bool) (w : Fin m → ZMod 2) :
    cachedMsg e w + uncachedMsg e w = w := by
  ext ℓ; exact erasureSymbol_add_not (e ℓ) (w ℓ)

@[simp, grind =]
theorem uncachedMsg_add_cachedMsg {m : ℕ} (e : Fin m → Bool) (w : Fin m → ZMod 2) :
    uncachedMsg e w + cachedMsg e w = w := by
  ext ℓ; exact erasureSymbol_not_add (e ℓ) (w ℓ)

@[simp, grind =]
theorem cachedMsg_cachedMsg {m : ℕ} (e : Fin m → Bool) (w : Fin m → ZMod 2) :
    cachedMsg e (cachedMsg e w) = cachedMsg e w := by ext ℓ; simp

@[simp, grind =]
theorem uncachedMsg_uncachedMsg {m : ℕ} (e : Fin m → Bool) (w : Fin m → ZMod 2) :
    uncachedMsg e (uncachedMsg e w) = uncachedMsg e w := by ext ℓ; simp

@[simp, grind =]
theorem cachedMsg_uncachedMsg {m : ℕ} (e : Fin m → Bool) (w : Fin m → ZMod 2) :
    cachedMsg e (uncachedMsg e w) = 0 := by ext ℓ; simp

@[simp, grind =]
theorem uncachedMsg_cachedMsg {m : ℕ} (e : Fin m → Bool) (w : Fin m → ZMod 2) :
    uncachedMsg e (cachedMsg e w) = 0 := by ext ℓ; simp

/-- Number of message bits cached under cache index mask `e : Fin m → Bool` (`e ℓ = true`). -/
def cachedBitCount {m : ℕ} (e : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin m ↦ e ℓ = true).card

lemma cachedBitCount_def {m : ℕ} (e : Fin m → Bool) :
    cachedBitCount e = (Finset.univ.filter fun ℓ : Fin m ↦ e ℓ = true).card := by rfl

/-- Number of message bits uncached under cache index mask `e : Fin m → Bool` (`e ℓ = false`). -/
def uncachedBitCount {m : ℕ} (e : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin m ↦ e ℓ = false).card

lemma uncachedBitCount_def {m : ℕ} (e : Fin m → Bool) :
    uncachedBitCount e = (Finset.univ.filter fun ℓ : Fin m ↦ e ℓ = false).card := by rfl

@[simp, grind =]
theorem cachedBitCount_add_uncachedBitCount {m : ℕ} (e : Fin m → Bool) :
    cachedBitCount e + uncachedBitCount e = m := by
  rw [cachedBitCount_def, uncachedBitCount_def]
  have hnot : (Finset.univ.filter fun ℓ : Fin m ↦ e ℓ = false) =
      Finset.univ.filter fun ℓ : Fin m ↦ ¬(e ℓ = true) := by ext ℓ; simp
  rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

theorem cachedBitCount_le {m : ℕ} (e : Fin m → Bool) : cachedBitCount e ≤ m := by
  linarith [cachedBitCount_add_uncachedBitCount e]

theorem uncachedBitCount_le {m : ℕ} (e : Fin m → Bool) : uncachedBitCount e ≤ m := by
  linarith [cachedBitCount_add_uncachedBitCount e]

@[simp, grind =]
theorem cachedBitCount_const_true (m : ℕ) :
    cachedBitCount (fun _ : Fin m ↦ true) = m := by simp [cachedBitCount_def]

@[simp, grind =]
theorem cachedBitCount_const_false (m : ℕ) :
    cachedBitCount (fun _ : Fin m ↦ false) = 0 := by simp [cachedBitCount_def]

@[simp, grind =]
theorem uncachedBitCount_const_true (m : ℕ) :
    uncachedBitCount (fun _ : Fin m ↦ true) = 0 := by simp [uncachedBitCount_def]

@[simp, grind =]
theorem uncachedBitCount_const_false (m : ℕ) :
    uncachedBitCount (fun _ : Fin m ↦ false) = m := by simp [uncachedBitCount_def]

end CachePlacement

/-! ### 4. Global state and cache index tuple $G^n$ & Bernoulli laws -/

section GlobalStateAndBernoulli

/-- Global channel state and cache index realization $G^n = (S_1^n, S_2^n, E_1^{m_2},
E_2^{m_1})$. -/
@[ext]
structure GlobalStateCache (n m₁ m₂ : ℕ) where
  /-- Length-$n$ channel state sequence $S_1^n$ at receiver $\mathsf{Rx}_1$. -/
  s₁ : Fin n → Bool
  /-- Length-$n$ channel state sequence $S_2^n$ at receiver $\mathsf{Rx}_2$. -/
  s₂ : Fin n → Bool
  /-- Length-$m_2$ cache index mask $E_1^{m_2}$ at receiver $\mathsf{Rx}_1$ for $W_2$. -/
  e₁ : Fin m₂ → Bool
  /-- Length-$m_1$ cache index mask $E_2^{m_1}$ at receiver $\mathsf{Rx}_2$ for $W_1$. -/
  e₂ : Fin m₁ → Bool
  deriving DecidableEq

/-- Swapped-receiver view of `GlobalStateCache n m₁ m₂`, exchanging $(S_1^n, E_1^{m_2})$ and
$(S_2^n, E_2^{m_1})$. -/
def GlobalStateCache.swap {n m₁ m₂ : ℕ} (g : GlobalStateCache n m₁ m₂) :
    GlobalStateCache n m₂ m₁ :=
  ⟨g.s₂, g.s₁, g.e₂, g.e₁⟩

@[simp, grind =]
theorem GlobalStateCache.swap_s₁ {n m₁ m₂ : ℕ} (g : GlobalStateCache n m₁ m₂) :
    g.swap.s₁ = g.s₂ := by rfl

@[simp, grind =]
theorem GlobalStateCache.swap_s₂ {n m₁ m₂ : ℕ} (g : GlobalStateCache n m₁ m₂) :
    g.swap.s₂ = g.s₁ := by rfl

@[simp, grind =]
theorem GlobalStateCache.swap_e₁ {n m₁ m₂ : ℕ} (g : GlobalStateCache n m₁ m₂) :
    g.swap.e₁ = g.e₂ := by rfl

@[simp, grind =]
theorem GlobalStateCache.swap_e₂ {n m₁ m₂ : ℕ} (g : GlobalStateCache n m₁ m₂) :
    g.swap.e₂ = g.e₁ := by rfl

@[simp, grind =]
theorem GlobalStateCache.swap_swap {n m₁ m₂ : ℕ} (g : GlobalStateCache n m₁ m₂) :
    g.swap.swap = g := by cases g; rfl

/-- Canonical product equivalence for `GlobalStateCache n m₁ m₂`. -/
def GlobalStateCache.equivProd (n m₁ m₂ : ℕ) :
    GlobalStateCache n m₁ m₂ ≃
      (Fin n → Bool) × (Fin n → Bool) × (Fin m₂ → Bool) × (Fin m₁ → Bool) where
  toFun g := (g.s₁, g.s₂, g.e₁, g.e₂)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨_, _, _, _⟩; rfl

@[simp, grind =]
theorem GlobalStateCache.equivProd_apply (n m₁ m₂ : ℕ) (g : GlobalStateCache n m₁ m₂) :
    GlobalStateCache.equivProd n m₁ m₂ g = (g.s₁, g.s₂, g.e₁, g.e₂) := by rfl

@[simp, grind =]
theorem GlobalStateCache.equivProd_symm_apply (n m₁ m₂ : ℕ)
    (p : (Fin n → Bool) × (Fin n → Bool) × (Fin m₂ → Bool) × (Fin m₁ → Bool)) :
    (GlobalStateCache.equivProd n m₁ m₂).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := by rfl

/-- Finite-type instance on `GlobalStateCache n m₁ m₂`. -/
instance GlobalStateCache.instFintype (n m₁ m₂ : ℕ) : Fintype (GlobalStateCache n m₁ m₂) :=
  Fintype.ofEquiv _ (GlobalStateCache.equivProd n m₁ m₂).symm

/-- Nonemptiness of `GlobalStateCache n m₁ m₂`. -/
instance GlobalStateCache.instNonempty (n m₁ m₂ : ℕ) : Nonempty (GlobalStateCache n m₁ m₂) :=
  ⟨⟨fun _ ↦ false, fun _ ↦ false, fun _ ↦ false, fun _ ↦ false⟩⟩

/-- Bernoulli $(1 - \delta)$ probability mass function on `Bool` for erasure/uncached probability
$\delta \in [0, 1]$, assigning mass $1 - \delta$ to `true` and mass $\delta$ to `false`. -/
noncomputable def bernoulliBoolPMF (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - δ else δ))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ0, sub_add_cancel, ENNReal.ofReal_one])

lemma bernoulliBoolPMF_def (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    bernoulliBoolPMF δ hδ0 hδ1 =
      PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 - δ else δ))
        (by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ0, sub_add_cancel,
            ENNReal.ofReal_one]) := by rfl

@[simp, grind =]
theorem bernoulliBoolPMF_apply (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (b : Bool) :
    bernoulliBoolPMF δ hδ0 hδ1 b = ENNReal.ofReal (if b then 1 - δ else δ) := by rfl

theorem toReal_bernoulliBoolPMF_true (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (bernoulliBoolPMF δ hδ0 hδ1 true).toReal = 1 - δ := by
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1)]

theorem toReal_bernoulliBoolPMF_false (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (bernoulliBoolPMF δ hδ0 hδ1 false).toReal = δ := by
  simp [ENNReal.toReal_ofReal hδ0]

theorem toReal_bernoulliBoolPMF_apply (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (b : Bool) :
    (bernoulliBoolPMF δ hδ0 hδ1 b).toReal = if b then 1 - δ else δ := by
  cases b with
  | false => exact toReal_bernoulliBoolPMF_false δ hδ0 hδ1
  | true => exact toReal_bernoulliBoolPMF_true δ hδ0 hδ1

/-- Expectation of `f : Bool → ℝ` under `bernoulliBoolPMF δ hδ0 hδ1`. -/
theorem sum_toReal_bernoulliBoolPMF_mul (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (f : Bool → ℝ) :
    (∑ b : Bool, (bernoulliBoolPMF δ hδ0 hδ1 b).toReal * f b) =
      (1 - δ) * f true + δ * f false := by
  rw [Fintype.sum_bool, toReal_bernoulliBoolPMF_true, toReal_bernoulliBoolPMF_false]

/-- Virtual channel OR-coupling identity: coupling
$S_2 \sim \mathrm{Bernoulli}(1 - \delta_2)$ with independent
$\tilde{S} \sim \mathrm{Bernoulli}(1 - \delta_1 / \delta_2)$ via $S_2 \lor \tilde{S}$ yields
$\mathrm{Bernoulli}(1 - \delta_1)$. -/
theorem bernoulliBoolPMF_or_coupling {δ₁ δ₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂)
    (hδ₂1 : δ₂ ≤ 1) (hδ₂_pos : 0 < δ₂) :
    ((bernoulliBoolPMF δ₂ (hδ₁0.trans h12) hδ₂1).bind fun s₂ ↦
      (bernoulliBoolPMF (δ₁ / δ₂) (div_nonneg hδ₁0 hδ₂_pos.le)
        ((div_le_one hδ₂_pos).mpr h12)).map fun sTilde ↦ s₂ || sTilde) =
      bernoulliBoolPMF δ₁ hδ₁0 (h12.trans hδ₂1) := by
  have h1_sub_δ₂ : 0 ≤ 1 - δ₂ := sub_nonneg.mpr hδ₂1
  have h1_sub_div : 0 ≤ 1 - δ₁ / δ₂ := sub_nonneg.mpr ((div_le_one hδ₂_pos).mpr h12)
  have hdiv_nn : 0 ≤ δ₁ / δ₂ := div_nonneg hδ₁0 hδ₂_pos.le
  ext b
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp_rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool, bernoulliBoolPMF_apply]
  cases b with
  | false =>
    simp only [Bool.or_self, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte, add_zero,
      mul_zero, zero_add]
    rw [← ENNReal.ofReal_mul hδ₂_pos.le, mul_div_cancel₀ δ₁ hδ₂_pos.ne']
  | true =>
    simp only [Bool.or_self, Bool.or_false, Bool.or_true, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, add_zero]
    rw [← ENNReal.ofReal_add h1_sub_div hdiv_nn, sub_add_cancel, ENNReal.ofReal_one, mul_one,
      ← ENNReal.ofReal_mul hδ₂_pos.le,
      ← ENNReal.ofReal_add h1_sub_δ₂ (mul_nonneg hδ₂_pos.le h1_sub_div)]
    congr 1
    have hne : δ₂ ≠ 0 := hδ₂_pos.ne'
    field_simp [hne]; ring

/-- Single-step joint non-erasure law: when independent
$S_1 \sim \mathrm{Bernoulli}(1 - \delta_1)$ and $S_2 \sim \mathrm{Bernoulli}(1 - \delta_2)$ are
combined via $S_1 \lor S_2$, the disjunction has distribution
$\mathrm{Bernoulli}(1 - \delta_1 \delta_2)$. -/
theorem bernoulliBoolPMF_or_independent {δ₁ δ₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1) :
    ((bernoulliBoolPMF δ₁ hδ₁0 hδ₁1).bind fun s₁ ↦
      (bernoulliBoolPMF δ₂ hδ₂0 hδ₂1).map fun s₂ ↦ s₁ || s₂) =
      bernoulliBoolPMF (δ₁ * δ₂) (mul_nonneg hδ₁0 hδ₂0) (by nlinarith) := by
  have h1_sub_δ₁ : 0 ≤ 1 - δ₁ := sub_nonneg.mpr hδ₁1
  have h1_sub_δ₂ : 0 ≤ 1 - δ₂ := sub_nonneg.mpr hδ₂1
  ext b
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp_rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool, bernoulliBoolPMF_apply]
  cases b with
  | false =>
    simp only [Bool.or_self, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte, add_zero,
      mul_zero, zero_add]
    rw [← ENNReal.ofReal_mul hδ₁0]
  | true =>
    simp only [Bool.or_self, Bool.or_false, Bool.or_true, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, add_zero]
    rw [← ENNReal.ofReal_add h1_sub_δ₂ hδ₂0, sub_add_cancel, ENNReal.ofReal_one, mul_one,
      ← ENNReal.ofReal_mul hδ₁0, ← ENNReal.ofReal_add h1_sub_δ₁ (mul_nonneg hδ₁0 h1_sub_δ₂)]
    congr 1; ring

/-- Independent and identically distributed length-$n$ Bernoulli $(1 - \delta)$ law on
`Fin n → Bool`. -/
noncomputable def iidBernoulliPMF (n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    PMF (Fin n → Bool) :=
  PMF.pi fun _ ↦ bernoulliBoolPMF δ hδ0 hδ1

lemma iidBernoulliPMF_def (n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    iidBernoulliPMF n δ hδ0 hδ1 = PMF.pi fun _ ↦ bernoulliBoolPMF δ hδ0 hδ1 := by rfl

@[simp, grind =]
theorem iidBernoulliPMF_apply (n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (s : Fin n → Bool) :
    iidBernoulliPMF n δ hδ0 hδ1 s = ∏ t : Fin n, bernoulliBoolPMF δ hδ0 hδ1 (s t) := by
  rw [iidBernoulliPMF_def, PMF.pi_apply]

end GlobalStateAndBernoulli

end Papers.arxiv_2105_00323

end
