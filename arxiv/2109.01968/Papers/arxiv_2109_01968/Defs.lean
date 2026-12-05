module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Nicolas Garcia, Christoph Kawan, and Serdar Yüksel,
"Ergodicity of Controlled Stochastic Nonlinear Systems under Information Constraints:
Refined Bounds via Splitting", arXiv:2109.01968 (v1), https://arxiv.org/abs/2109.01968.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Controlled Nonlinear Stochastic Systems, Coding Policies, and Coordinate Splitting

Foundational definitions and structural lemmas for discrete-time nonlinear stochastic control
systems over finite-capacity noiseless channels, formalizing Section I and Section III of
Nicolas Garcia, Christoph Kawan, and Serdar Yüksel, *Ergodicity of Controlled Stochastic Nonlinear
Systems under Information Constraints: Refined Bounds via Splitting* (`arXiv:2109.01968v1`).

## Main declarations

- **Noiseless channel capacity and causal policies**:
  - `channelCapacity`, `channelCapacity_nonneg_of_nonempty`, `two_rpow_channelCapacity`: noiseless
    channel capacity $C = \log_2 |\mathcal{M}|$ in bits.
  - `CodingControlPolicy`, `CodingControlPolicy.nonempty_alphabet`,
    `CodingControlPolicy.channelCapacity_nonneg`: causal encoder--controller policies over a finite
    channel alphabet.
- **Open-loop and closed-loop trajectories**:
  - `openLoopState`, `openLoopState_congr`, `extendControl`: deterministic open-loop state recursion
    $x_{t+1} = f(x_t, w_t) + B u_t$ and finite-horizon zero-padded control extensions.
  - `closedLoopState`, `closedLoopSymbol`, `closedLoopControl`, `closedLoopState_eq_openLoopState`,
    `closedLoopState_eq_openLoopState_extendControl`: autonomous closed-loop state, channel-symbol,
    and control trajectories.
  - `exists_finset_closedLoopControl_prefix`: finite codebook bound $|\mathcal{M}|^T$ on distinct
    length-$T$ closed-loop control sequences.
  - `exists_measurable_closedLoopState_prefix`, `measurable_closedLoopState`,
    `indepFun_closedLoopState_noise`: causal measurability and independence of the joint
    state--noise history and current state from the current innovation $w_t$.
- **Coordinate splitting, partial maps, Jacobians, and bounded-density conditions**:
  - `coordProj`, `coordSplitEquiv`, `measurePreserving_coordSplitEquiv`, `coordPermEquiv`,
    `measurePreserving_coordPermEquiv`: monotone coordinate projections, volume-preserving subspace
    splitting $\mathbb{R}^N \simeq \mathbb{R}^{|p|} \times \mathbb{R}^{N - |p|}$, and coordinate
    permutation $\psi_p$.
  - `partialMap`, `contDiff_partialMap`, `partialMap_fin_four_example`: partial state evolution
    map $f^p(\cdot, y)$ and the worked $N = 4$, $p = \{1, 3\}$ benchmark.
  - `partialJacobianDet`, `partialJacobianDet_univ`, `continuous_partialJacobianDet`,
    `measurable_partialJacobianDet`: partial Jacobian determinant $\det D f^p_w$ and its joint
    Borel measurability via difference quotients.
  - `IsUniformJacobianPos`, `unsplitGamma`, `IsComplementUncoupled`, `isComplementUncoupled_univ`,
    `injective_partialMap_of_isComplementUncoupled`, `splittingGamma`,
    `splittingGamma_subset_unsplitGamma`: uniform partial-Jacobian positivity and
    complement-uncoupled splitting index sets.
  - `AdmitsBoundedDensity`, `AdmitsBoundedDensity.le_smul_volume`, `HasCondBoundedDensity`,
    `hasCondBoundedDensity_univ_of_admitsBoundedDensity`: Lebesgue bounded-density laws and
    positive-probability conditional bounded-density slices.

## Source correspondence

Corresponds to `GKYJournal2021.tex` (`arXiv:2109.01968v1`):
- Section I, Eq. `\label{system}` (lines 131--145): `channelCapacity`, `CodingControlPolicy`,
  `openLoopState`, `closedLoopState`, `closedLoopSymbol`, `closedLoopControl`.
- Section III, lines 231--246: `coordProj`, `coordSplitEquiv`, `coordPermEquiv`, `partialMap`,
  `partialMap_fin_four_example`, `partialJacobianDet`.
- Section III, Eq. `\label{mainsys}` and assumptions (i)--(vi) (lines 247--260):
  `IsUniformJacobianPos`, `unsplitGamma`, `IsComplementUncoupled`, `splittingGamma`,
  `AdmitsBoundedDensity`, `HasCondBoundedDensity`.

## Formalization Notes

In `arXiv:2109.01968v1`, assumption (v) defines the candidate index family (`unsplitGamma`) solely
by uniform positivity of $|\det D f_w^p|$, while the volume-growth step in the proof of the main
capacity bound (Section IV.B, lines 464--505) uses that for fixed open-loop controls $u$, noise
realizations $w$, and initial complement state $\hat{x}$, the projected flow
$x \mapsto \pi_p(\phi(t, (x, \hat{x}), u, w))$ evolves via injective partial maps
$f_{w_t}^p(\cdot, y_t)$ along a complement trajectory $y_t$ independent of $x$. That decoupling
property holds whenever the complement dynamics $\pi_{p^c}(f(z, w))$ do not depend on $\pi_p(z)$
(`IsComplementUncoupled`, recorded in `splittingGamma`), which is satisfied unconditionally for
$p = \mathrm{univ}$ and in Examples 1 and 2 of the paper. Both `unsplitGamma` and `splittingGamma`
are formalized here.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2109_01968

/-! ### Channel capacity and causal coding--control policies -/

section ChannelAndPolicy

/-- The capacity $C = \log_2 |\mathcal{M}|$ in bits of a noiseless channel with finite alphabet
`𝓜`. -/
noncomputable def channelCapacity (𝓜 : Type*) [Fintype 𝓜] : ℝ :=
  Real.logb 2 (Fintype.card 𝓜)

/-- Definitional unfolding of `channelCapacity`. -/
lemma channelCapacity_def (𝓜 : Type*) [Fintype 𝓜] :
    channelCapacity 𝓜 = Real.logb 2 (Fintype.card 𝓜) := rfl

/-- The noiseless channel capacity of a nonempty finite alphabet is nonnegative. -/
theorem channelCapacity_nonneg_of_nonempty {𝓜 : Type*} [Fintype 𝓜] [Nonempty 𝓜] :
    0 ≤ channelCapacity 𝓜 := by
  rw [channelCapacity_def]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := 𝓜))

/-- Raising `2` to `channelCapacity 𝓜` recovers the alphabet cardinality `Fintype.card 𝓜` when `𝓜`
is nonempty. -/
@[simp, grind =]
theorem two_rpow_channelCapacity {𝓜 : Type*} [Fintype 𝓜] [Nonempty 𝓜] :
    (2 : ℝ) ^ channelCapacity 𝓜 = Fintype.card 𝓜 := by
  rw [channelCapacity_def]
  exact Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)

/-- A causal coding and control policy over a noiseless channel with alphabet `𝓜`, state dimension
`N`, and control dimension `N'`. At each discrete time `t`, the encoder maps the state history
`(x₀, …, xₜ)` measurably (with respect to singleton preimages) to a channel symbol `qₜ : 𝓜`, and
the controller maps the received symbol history `(q₀, …, qₜ)` to a control vector `uₜ : Fin N' → ℝ`.
-/
@[ext]
structure CodingControlPolicy (N N' : ℕ) (𝓜 : Type*) where
  /-- Causal encoder mapping state histories `(x₀, …, xₜ)` to channel symbols in `𝓜`. -/
  encoder : (t : ℕ) → (Fin (t + 1) → Fin N → ℝ) → 𝓜
  /-- Singleton preimage measurability of the causal encoder at every time step. -/
  measurableSet_encoder_preimage : ∀ (t : ℕ) (m : 𝓜), MeasurableSet (encoder t ⁻¹' {m})
  /-- Causal controller mapping received symbol histories `(q₀, …, qₜ)` to controls in `ℝ^{N'}`. -/
  controller : (t : ℕ) → (Fin (t + 1) → 𝓜) → (Fin N' → ℝ)

/-- Evaluating the time-`0` encoder at the zero state history witnesses that the channel alphabet
`𝓜` is nonempty whenever a `CodingControlPolicy` exists. -/
theorem CodingControlPolicy.nonempty_alphabet {N N' : ℕ} {𝓜 : Type*}
    (γ : CodingControlPolicy N N' 𝓜) : Nonempty 𝓜 :=
  ⟨γ.encoder 0 0⟩

/-- Any `CodingControlPolicy` over a finite alphabet `𝓜` forces `0 ≤ channelCapacity 𝓜`. -/
theorem CodingControlPolicy.channelCapacity_nonneg {N N' : ℕ} {𝓜 : Type*} [Fintype 𝓜]
    (γ : CodingControlPolicy N N' 𝓜) : 0 ≤ channelCapacity 𝓜 := by
  have : Nonempty 𝓜 := γ.nonempty_alphabet
  exact channelCapacity_nonneg_of_nonempty

end ChannelAndPolicy

/-! ### Open-loop and closed-loop trajectories -/

section Trajectories

/-- Deterministic open-loop state trajectory $\phi(t, x_0, u, w)$ of the additive-control system
$x_{t+1} = f(x_t, w_t) + B u_t$ starting from $x_0$. -/
def openLoopState {N N' : ℕ} {W : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (x₀ : Fin N → ℝ) (u : ℕ → Fin N' → ℝ) (w : ℕ → W) :
    ℕ → (Fin N → ℝ)
  | 0 => x₀
  | t + 1 => f (openLoopState f B x₀ u w t, w t) + B.mulVec (u t)

@[simp, grind =]
lemma openLoopState_zero {N N' : ℕ} {W : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (x₀ : Fin N → ℝ) (u : ℕ → Fin N' → ℝ) (w : ℕ → W) :
    openLoopState f B x₀ u w 0 = x₀ := rfl

@[simp, grind =]
lemma openLoopState_succ {N N' : ℕ} {W : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (x₀ : Fin N → ℝ) (u : ℕ → Fin N' → ℝ) (w : ℕ → W) (t : ℕ) :
    openLoopState f B x₀ u w (t + 1) =
      f (openLoopState f B x₀ u w t, w t) + B.mulVec (u t) := rfl

/-- Causality of `openLoopState`: the state at time `t` depends on `u` and `w` only through times
`s < t`. -/
theorem openLoopState_congr {N N' : ℕ} {W : Type*} {f : (Fin N → ℝ) × W → (Fin N → ℝ)}
    {B : Matrix (Fin N) (Fin N') ℝ} {x₀ : Fin N → ℝ} {u₁ u₂ : ℕ → Fin N' → ℝ}
    {w₁ w₂ : ℕ → W} {t : ℕ} (hu : ∀ s < t, u₁ s = u₂ s) (hw : ∀ s < t, w₁ s = w₂ s) :
    openLoopState f B x₀ u₁ w₁ t = openLoopState f B x₀ u₂ w₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih (fun s hs ↦ hu s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hw s (Nat.lt_succ_of_lt hs))
    simp [hprev, hu t (Nat.lt_succ_self t), hw t (Nat.lt_succ_self t)]

/-- Zero-padded infinite-horizon extension of a finite-horizon control sequence
`u : Fin T → Fin N' → ℝ`. -/
def extendControl {T N' : ℕ} (u : Fin T → Fin N' → ℝ) (t : ℕ) : Fin N' → ℝ :=
  if h : t < T then u ⟨t, h⟩ else 0

/-- Definitional unfolding of `extendControl`. -/
lemma extendControl_def {T N' : ℕ} (u : Fin T → Fin N' → ℝ) (t : ℕ) :
    extendControl u t = if h : t < T then u ⟨t, h⟩ else 0 := rfl

@[simp, grind =]
lemma extendControl_coe {T N' : ℕ} (u : Fin T → Fin N' → ℝ) (s : Fin T) :
    extendControl u s = u s := by
  simp [extendControl]

/-- Auxiliary state-history recursion `(x₀, …, xₜ)` under a causal `CodingControlPolicy`. -/
private def closedLoopHistory {N N' : ℕ} {W 𝓜 : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (γ : CodingControlPolicy N N' 𝓜) (x₀ : Fin N → ℝ)
    (w : ℕ → W) : (t : ℕ) → Fin (t + 1) → Fin N → ℝ
  | 0 => fun _ ↦ x₀
  | t + 1 =>
    let xHist := closedLoopHistory f B γ x₀ w t
    let qHist : Fin (t + 1) → 𝓜 := fun r ↦
      γ.encoder r.1 (fun s : Fin (r.1 + 1) ↦ xHist ⟨s.1, Nat.lt_of_lt_of_le s.2 r.2⟩)
    let uCurr := γ.controller t qHist
    Fin.snoc xHist (f (xHist (Fin.last t), w t) + B.mulVec uCurr)

private lemma closedLoopHistory_castSucc {N N' : ℕ} {W 𝓜 : Type*}
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) (x₀ : Fin N → ℝ) (w : ℕ → W) (t : ℕ) (s : Fin (t + 1)) :
    closedLoopHistory f B γ x₀ w (t + 1) s.castSucc = closedLoopHistory f B γ x₀ w t s := by
  simp [closedLoopHistory]

private lemma closedLoopHistory_le {N N' : ℕ} {W 𝓜 : Type*}
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) (x₀ : Fin N → ℝ) (w : ℕ → W) {s t : ℕ} (hst : s ≤ t) :
    closedLoopHistory f B γ x₀ w t ⟨s, Nat.lt_succ_of_le hst⟩ =
      closedLoopHistory f B γ x₀ w s (Fin.last s) := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hst
    rfl
  | succ t ih =>
    rcases Nat.of_le_succ hst with hle | rfl
    · have hcast : (⟨s, Nat.lt_succ_of_le hst⟩ : Fin (t + 2)) =
          (⟨s, Nat.lt_succ_of_le hle⟩ : Fin (t + 1)).castSucc := rfl
      rw [hcast, closedLoopHistory_castSucc, ih hle]
    · rfl

/-- Autonomous closed-loop state $x_t$ at time `t` generated by the nonlinear plant `f`, input
matrix `B`, causal coding--control policy `γ`, initial state `x₀`, and noise sequence `w`. -/
@[no_expose]
def closedLoopState {N N' : ℕ} {W 𝓜 : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (γ : CodingControlPolicy N N' 𝓜) (x₀ : Fin N → ℝ)
    (w : ℕ → W) (t : ℕ) : Fin N → ℝ :=
  closedLoopHistory f B γ x₀ w t (Fin.last t)

/-- Channel symbol $q_t = \gamma_t^e(x_0, \dots, x_t)$ transmitted at time `t` in closed loop. -/
def closedLoopSymbol {N N' : ℕ} {W 𝓜 : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (γ : CodingControlPolicy N N' 𝓜) (x₀ : Fin N → ℝ)
    (w : ℕ → W) (t : ℕ) : 𝓜 :=
  γ.encoder t (fun s : Fin (t + 1) ↦ closedLoopState f B γ x₀ w s)

/-- Control input $u_t = \gamma_t^c(q_0, \dots, q_t)$ applied at time `t` in closed loop. -/
def closedLoopControl {N N' : ℕ} {W 𝓜 : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (γ : CodingControlPolicy N N' 𝓜) (x₀ : Fin N → ℝ)
    (w : ℕ → W) (t : ℕ) : Fin N' → ℝ :=
  γ.controller t (fun s : Fin (t + 1) ↦ closedLoopSymbol f B γ x₀ w s)

@[simp, grind =]
lemma closedLoopState_zero {N N' : ℕ} {W 𝓜 : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (γ : CodingControlPolicy N N' 𝓜) (x₀ : Fin N → ℝ)
    (w : ℕ → W) :
    closedLoopState f B γ x₀ w 0 = x₀ := by rfl

/-- Explicit causal formula for the transmitted channel symbol `closedLoopSymbol` at time `t`. -/
lemma closedLoopSymbol_eq {N N' : ℕ} {W 𝓜 : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (γ : CodingControlPolicy N N' 𝓜) (x₀ : Fin N → ℝ)
    (w : ℕ → W) (t : ℕ) :
    closedLoopSymbol f B γ x₀ w t =
      γ.encoder t (fun s : Fin (t + 1) ↦ closedLoopState f B γ x₀ w s) := rfl

/-- Explicit causal formula for the applied control `closedLoopControl` at time `t`. -/
lemma closedLoopControl_eq {N N' : ℕ} {W 𝓜 : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (γ : CodingControlPolicy N N' 𝓜) (x₀ : Fin N → ℝ)
    (w : ℕ → W) (t : ℕ) :
    closedLoopControl f B γ x₀ w t =
      γ.controller t (fun s : Fin (t + 1) ↦ closedLoopSymbol f B γ x₀ w s) := rfl

@[simp, grind =]
lemma closedLoopState_succ {N N' : ℕ} {W 𝓜 : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ))
    (B : Matrix (Fin N) (Fin N') ℝ) (γ : CodingControlPolicy N N' 𝓜) (x₀ : Fin N → ℝ)
    (w : ℕ → W) (t : ℕ) :
    closedLoopState f B γ x₀ w (t + 1) =
      f (closedLoopState f B γ x₀ w t, w t) + B.mulVec (closedLoopControl f B γ x₀ w t) := by
  change (closedLoopHistory f B γ x₀ w (t + 1)) (Fin.last (t + 1)) = _
  simp only [closedLoopHistory, Fin.snoc_last]
  have hctrl_eq :
      γ.controller t (fun r : Fin (t + 1) ↦
        γ.encoder r.1 (fun s : Fin (r.1 + 1) ↦
          closedLoopHistory f B γ x₀ w t ⟨s.1, Nat.lt_of_lt_of_le s.2 r.2⟩)) =
        closedLoopControl f B γ x₀ w t := by
    rw [closedLoopControl_eq]
    congr 1
    ext r
    rw [closedLoopSymbol_eq]
    congr 1
    ext s : 1
    exact closedLoopHistory_le f B γ x₀ w (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le s.2 r.2))
  rw [hctrl_eq]
  rfl

/-- The closed-loop trajectory agrees with the open-loop trajectory driven by
`closedLoopControl`. -/
theorem closedLoopState_eq_openLoopState {N N' : ℕ} {W 𝓜 : Type*}
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) (x₀ : Fin N → ℝ) (w : ℕ → W) (t : ℕ) :
    closedLoopState f B γ x₀ w t = openLoopState f B x₀ (closedLoopControl f B γ x₀ w) w t := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

/-- Up to horizon `T`, the closed-loop state agrees with the open-loop state driven by the
zero-padded length-`T` prefix of `closedLoopControl`. -/
theorem closedLoopState_eq_openLoopState_extendControl {N N' : ℕ} {W 𝓜 : Type*}
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) (x₀ : Fin N → ℝ) (w : ℕ → W) {t T : ℕ} (ht : t ≤ T) :
    closedLoopState f B γ x₀ w t =
      openLoopState f B x₀
        (extendControl (fun s : Fin T ↦ closedLoopControl f B γ x₀ w s)) w t := by
  rw [closedLoopState_eq_openLoopState]
  refine openLoopState_congr (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  have hsT : s < T := Nat.lt_of_lt_of_le hs ht
  exact (extendControl_coe (fun r : Fin T ↦ closedLoopControl f B γ x₀ w r) ⟨s, hsT⟩).symm

/-- **Finite codebook bound**: over a finite channel alphabet `𝓜`, a causal coding--control policy
generates at most `(Fintype.card 𝓜) ^ T` distinct control sequences of length `T` across all
initial states and noise paths. -/
theorem exists_finset_closedLoopControl_prefix {N N' : ℕ} {W 𝓜 : Type*} [Fintype 𝓜]
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) (T : ℕ) :
    ∃ codebook : Finset (Fin T → Fin N' → ℝ),
      codebook.card ≤ (Fintype.card 𝓜) ^ T ∧
        ∀ (x₀ : Fin N → ℝ) (w : ℕ → W),
          (fun s : Fin T ↦ closedLoopControl f B γ x₀ w s) ∈ codebook := by
  classical
  let decode : (Fin T → 𝓜) → (Fin T → Fin N' → ℝ) := fun q s ↦
    γ.controller s.1 (fun r : Fin (s.1 + 1) ↦ q ⟨r.1, Nat.lt_of_lt_of_le r.2 s.2⟩)
  refine ⟨Finset.univ.image decode, ?_, fun x₀ w ↦ ?_⟩
  · calc
      (Finset.univ.image decode).card ≤ (Finset.univ : Finset (Fin T → 𝓜)).card :=
        Finset.card_image_le
      _ = (Fintype.card 𝓜) ^ T := by simp
  · refine Finset.mem_image.mpr ⟨fun s : Fin T ↦ closedLoopSymbol f B γ x₀ w s,
      Finset.mem_univ _, ?_⟩
    ext s i
    rw [closedLoopControl_eq]

private lemma measurable_comp_of_fintype_preimage {α ι β : Type*}
    [MeasurableSpace α] [Finite ι] [MeasurableSpace β]
    {Q : α → ι} (hQ : ∀ i : ι, MeasurableSet (Q ⁻¹' {i})) (g : ι → β) :
    Measurable (fun a ↦ g (Q a)) := by
  classical
  let _ := Fintype.ofFinite ι
  intro S _hS
  have hpre : (fun a ↦ g (Q a)) ⁻¹' S =
      ⋃ i ∈ Finset.univ.filter (fun i ↦ g i ∈ S), Q ⁻¹' {i} := by
    ext a
    simp
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun i _ ↦ hQ i

private def stateHistoryFromNoisePrefix {N N' : ℕ} {W 𝓜 : Type*}
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) :
    (t : ℕ) → (Fin N → ℝ) × (Fin t → W) → Fin (t + 1) → Fin N → ℝ
  | 0, zw => fun _ ↦ zw.1
  | t + 1, zw =>
    let xHist := stateHistoryFromNoisePrefix f B γ t (zw.1, fun s : Fin t ↦ zw.2 s.castSucc)
    let qHist : Fin (t + 1) → 𝓜 := fun r ↦
      γ.encoder r.1 (fun s : Fin (r.1 + 1) ↦ xHist ⟨s.1, Nat.lt_of_lt_of_le s.2 r.2⟩)
    let uCurr := γ.controller t qHist
    Fin.snoc xHist (f (xHist (Fin.last t), zw.2 (Fin.last t)) + B.mulVec uCurr)

private lemma stateHistoryFromNoisePrefix_eq {N N' : ℕ} {W 𝓜 : Type*}
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) (t : ℕ) (x₀ : Fin N → ℝ) (w : ℕ → W) :
    stateHistoryFromNoisePrefix f B γ t (x₀, fun s : Fin t ↦ w s) =
      closedLoopHistory f B γ x₀ w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [stateHistoryFromNoisePrefix, closedLoopHistory, Fin.val_last]
    have hprev : (fun s : Fin t ↦ w s.castSucc) = fun s : Fin t ↦ w s := by
      ext s
      simp [Fin.val_castSucc]
    rw [hprev, ih]

private lemma measurable_stateHistoryFromNoisePrefix {N N' : ℕ} {W 𝓜 : Type*}
    [MeasurableSpace W] [Finite 𝓜] {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (hf : Measurable f)
    (B : Matrix (Fin N) (Fin N') ℝ) (γ : CodingControlPolicy N N' 𝓜) (t : ℕ) :
    Measurable (stateHistoryFromNoisePrefix f B γ t) := by
  induction t with
  | zero =>
    exact Measurable.of_eval fun _ ↦ measurable_fst
  | succ t ih =>
    have hproj : Measurable (fun zw : (Fin N → ℝ) × (Fin (t + 1) → W) ↦
        (zw.1, fun s : Fin t ↦ zw.2 s.castSucc)) :=
      measurable_fst.prodMk (Measurable.of_eval fun s : Fin t ↦
        (measurable_pi_apply s.castSucc).comp measurable_snd)
    have hxHist : Measurable (fun zw : (Fin N → ℝ) × (Fin (t + 1) → W) ↦
        stateHistoryFromNoisePrefix f B γ t (zw.1, fun s : Fin t ↦ zw.2 s.castSucc)) :=
      ih.comp hproj
    let qMap : (Fin N → ℝ) × (Fin (t + 1) → W) → Fin (t + 1) → 𝓜 := fun zw r ↦
      γ.encoder r.1 (fun s : Fin (r.1 + 1) ↦
        stateHistoryFromNoisePrefix f B γ t (zw.1, fun k : Fin t ↦ zw.2 k.castSucc)
          ⟨s.1, Nat.lt_of_lt_of_le s.2 r.2⟩)
    have hq_pre : ∀ q : Fin (t + 1) → 𝓜, MeasurableSet (qMap ⁻¹' {q}) := by
      intro q
      have hq_eq : qMap ⁻¹' {q} = ⋂ r : Fin (t + 1),
          (fun zw ↦ qMap zw r) ⁻¹' {q r} := by
        ext zw
        simp [funext_iff]
      rw [hq_eq]
      refine MeasurableSet.iInter fun r ↦ ?_
      have hsub : Measurable (fun zw : (Fin N → ℝ) × (Fin (t + 1) → W) ↦
          (fun s : Fin (r.1 + 1) ↦
            stateHistoryFromNoisePrefix f B γ t (zw.1, fun k : Fin t ↦ zw.2 k.castSucc)
              ⟨s.1, Nat.lt_of_lt_of_le s.2 r.2⟩)) :=
        Measurable.of_eval fun s : Fin (r.1 + 1) ↦ by
          let idx : Fin (t + 1) := ⟨s.1, Nat.lt_of_lt_of_le s.2 r.2⟩
          exact (measurable_pi_apply idx).comp hxHist
      exact hsub (γ.measurableSet_encoder_preimage r.1 (q r))
    have hctrl : Measurable (fun zw : (Fin N → ℝ) × (Fin (t + 1) → W) ↦
        B.mulVec (γ.controller t (qMap zw))) :=
      measurable_comp_of_fintype_preimage hq_pre (fun q ↦ B.mulVec (γ.controller t q))
    have hf_step : Measurable (fun zw : (Fin N → ℝ) × (Fin (t + 1) → W) ↦
        f (stateHistoryFromNoisePrefix f B γ t (zw.1, fun k : Fin t ↦ zw.2 k.castSucc)
          (Fin.last t), zw.2 (Fin.last t))) :=
      hf.comp (((measurable_pi_apply (Fin.last t)).comp hxHist).prodMk
        ((measurable_pi_apply (Fin.last t)).comp measurable_snd))
    have hnext : Measurable (fun zw : (Fin N → ℝ) × (Fin (t + 1) → W) ↦
        f (stateHistoryFromNoisePrefix f B γ t (zw.1, fun k : Fin t ↦ zw.2 k.castSucc)
          (Fin.last t), zw.2 (Fin.last t)) + B.mulVec (γ.controller t (qMap zw))) :=
      Measurable.of_eval fun i : Fin N ↦
        ((measurable_pi_apply i).comp hf_step).add ((measurable_pi_apply i).comp hctrl)
    refine Measurable.of_eval fun j : Fin (t + 2) ↦ ?_
    refine Fin.lastCases ?_ (fun s ↦ ?_) j
    · simpa only [stateHistoryFromNoisePrefix, Fin.snoc_last] using hnext
    · simpa only [stateHistoryFromNoisePrefix, Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply s).comp hxHist

/-- **Causal Borel measurability**: at each time `t`, `closedLoopState` is a measurable function
`Φ(x₀, w₀, …, w_{t-1})` of the initial state and noise prefix of length `t`. -/
theorem exists_measurable_closedLoopState_prefix {N N' : ℕ} {W 𝓜 : Type*}
    [MeasurableSpace W] [Finite 𝓜] {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (hf : Measurable f)
    (B : Matrix (Fin N) (Fin N') ℝ) (γ : CodingControlPolicy N N' 𝓜) (t : ℕ) :
    ∃ Φ : (Fin N → ℝ) × (Fin t → W) → (Fin N → ℝ),
      Measurable Φ ∧
        ∀ (x₀ : Fin N → ℝ) (w : ℕ → W),
          closedLoopState f B γ x₀ w t = Φ (x₀, fun s : Fin t ↦ w s) := by
  refine ⟨fun zw ↦ stateHistoryFromNoisePrefix f B γ t zw (Fin.last t),
    (measurable_pi_apply (Fin.last t)).comp (measurable_stateHistoryFromNoisePrefix hf B γ t),
    fun x₀ w ↦ ?_⟩
  exact (congrFun (stateHistoryFromNoisePrefix_eq f B γ t x₀ w) (Fin.last t)).symm

/-- Random closed-loop states are measurable whenever the initial state `x₀` and noise variables
`w t` are measurable. -/
theorem measurable_closedLoopState {N N' : ℕ} {Ω W 𝓜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace W] [Finite 𝓜]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W}
    (hf : Measurable f) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t)) (t : ℕ) :
    Measurable (fun ω ↦ closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t) := by
  rcases exists_measurable_closedLoopState_prefix hf B γ t with ⟨Φ, hΦ, hΦ_eq⟩
  have heq : (fun ω ↦ closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t) =
      fun ω ↦ Φ (x₀ ω, fun s : Fin t ↦ w s ω) := funext fun ω ↦ hΦ_eq (x₀ ω) (fun r ↦ w r ω)
  rw [heq]
  exact hΦ.comp (hx₀.prodMk (Measurable.of_eval fun s : Fin t ↦ hw s))

private lemma indepFun_prod_left_of_indepFun_prod_right {Ω α β γ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {X : Ω → α} {U : Ω → β} {V : Ω → γ}
    (hX : Measurable X) (hU : Measurable U) (hV : Measurable V)
    (hXUV : IndepFun X (fun ω ↦ (U ω, V ω)) P) (hUV : IndepFun U V P) :
    IndepFun (fun ω ↦ (X ω, U ω)) V P := by
  have hXU : IndepFun X U P := hXUV.comp measurable_id measurable_fst
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hU).aemeasurable hV.aemeasurable]
  have hmapXUV := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable
    (hU.prodMk hV).aemeasurable).mp hXUV
  have hmapUV := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mp hUV
  have hmapXU := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hU.aemeasurable).mp hXU
  have hassoc := (MeasureTheory.measurePreserving_prodAssoc
    (P.map X) (P.map U) (P.map V)).symm.map_eq
  calc
    P.map (fun ω ↦ ((X ω, U ω), V ω))
        = (P.map (fun ω ↦ (X ω, (U ω, V ω)))).map MeasurableEquiv.prodAssoc.symm := by
          rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
            (hX.prodMk (hU.prodMk hV))]
          rfl
    _ = ((P.map X).prod ((P.map U).prod (P.map V))).map MeasurableEquiv.prodAssoc.symm := by
          rw [hmapXUV, hmapUV]
    _ = ((P.map X).prod (P.map U)).prod (P.map V) := hassoc
    _ = (P.map (fun ω ↦ (X ω, U ω))).prod (P.map V) := by rw [hmapXU]

/-- **Causal state--noise independence**: when the noise sequence `w` is mutually independent and
the initial state `x₀` is independent of the full noise sequence, the strict state--noise history
`((x_s, w_s))_{s < t}` together with the current state `x_t` is independent of the current noise
`w_t`. -/
theorem indepFun_closedLoopState_noise {N N' : ℕ} {Ω W 𝓜 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace W] [Finite 𝓜]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W}
    (hf : Measurable f) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hind_w : iIndepFun w P) (hind_x₀ : IndepFun x₀ (fun ω t ↦ w t ω) P) (t : ℕ) :
    IndepFun
      (fun ω ↦ (fun s : Fin t ↦ (closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) s, w s ω),
        closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t))
      (w t) P := by
  let U : Ω → Fin t → W := fun ω s ↦ w s ω
  have hU : Measurable U := Measurable.of_eval fun s : Fin t ↦ hw s
  have hdisj : Disjoint (Finset.range t) ({t} : Finset ℕ) := by simp
  have hind_fin := hind_w.indepFun_finset (Finset.range t) {t} hdisj hw
  have hUV : IndepFun U (w t) P := by
    exact hind_fin.comp
      (f := fun ω (i : Finset.range t) ↦ w i ω)
      (g := fun ω (i : ({t} : Finset ℕ)) ↦ w i ω)
      (φ := fun g (s : Fin t) ↦ g ⟨s.1, Finset.mem_range.mpr s.2⟩)
      (ψ := fun g ↦ g ⟨t, Finset.mem_singleton_self t⟩)
      (Measurable.of_eval fun s : Fin t ↦ measurable_pi_apply _)
      (measurable_pi_apply _)
  have hXUV : IndepFun x₀ (fun ω ↦ (U ω, w t ω)) P :=
    hind_x₀.comp measurable_id
      ((Measurable.of_eval fun s : Fin t ↦ measurable_pi_apply s.1).prodMk
        (measurable_pi_apply t))
  have hXU_V : IndepFun (fun ω ↦ (x₀ ω, U ω)) (w t) P :=
    indepFun_prod_left_of_indepFun_prod_right hx₀ hU (hw t) hXUV hUV
  let Ψ : (Fin N → ℝ) × (Fin t → W) →
      (Fin t → (Fin N → ℝ) × W) × (Fin N → ℝ) := fun zw ↦
    (fun s : Fin t ↦
      (stateHistoryFromNoisePrefix f B γ s.1
        (zw.1, fun r : Fin s.1 ↦ zw.2 ⟨r.1, Nat.lt_trans r.2 s.2⟩) (Fin.last s.1), zw.2 s),
      stateHistoryFromNoisePrefix f B γ t zw (Fin.last t))
  have hΨ : Measurable Ψ := by
    refine (Measurable.of_eval fun s : Fin t ↦ ?_).prodMk
      ((measurable_pi_apply (Fin.last t)).comp (measurable_stateHistoryFromNoisePrefix hf B γ t))
    have hsub_in : Measurable (fun zw : (Fin N → ℝ) × (Fin t → W) ↦
        (zw.1, fun r : Fin s.1 ↦ zw.2 ⟨r.1, Nat.lt_trans r.2 s.2⟩)) :=
      measurable_fst.prodMk (Measurable.of_eval fun r : Fin s.1 ↦
        (measurable_pi_apply (⟨r.1, Nat.lt_trans r.2 s.2⟩ : Fin t)).comp measurable_snd)
    exact (((measurable_pi_apply (Fin.last s.1)).comp
      ((measurable_stateHistoryFromNoisePrefix hf B γ s.1).comp hsub_in))).prodMk
      ((measurable_pi_apply s).comp measurable_snd)
  have hcomp := hXU_V.comp hΨ measurable_id
  refine hcomp.congr (Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp [Function.comp_def, Ψ, U]
  congr 1
  · ext s : 1
    congr 1
    exact congrFun (stateHistoryFromNoisePrefix_eq f B γ s.1 (x₀ ω) (fun r ↦ w r ω)) (Fin.last s.1)
  · exact congrFun (stateHistoryFromNoisePrefix_eq f B γ t (x₀ ω) (fun r ↦ w r ω)) (Fin.last t)

end Trajectories

/-! ### Coordinate splitting, partial maps, and partial Jacobians -/

section CoordinateSplitting

/-- Natural projection $\pi_p : \mathbb{R}^N \to \mathbb{R}^{|p|}$ onto the coordinates in a subset
`p : Finset (Fin N)` listed in strictly increasing order. -/
def coordProj {N : ℕ} (p : Finset (Fin N)) (x : Fin N → ℝ) : Fin #p → ℝ :=
  fun i ↦ x (p.orderEmbOfFin rfl i)

/-- Definitional unfolding of `coordProj`. -/
lemma coordProj_def {N : ℕ} (p : Finset (Fin N)) (x : Fin N → ℝ) :
    coordProj p x = fun i ↦ x (p.orderEmbOfFin rfl i) := rfl

@[simp, grind =]
lemma coordProj_apply {N : ℕ} (p : Finset (Fin N)) (x : Fin N → ℝ) (i : Fin #p) :
    coordProj p x i = x (p.orderEmbOfFin rfl i) := rfl

@[simp, grind =]
lemma coordProj_add {N : ℕ} (p : Finset (Fin N)) (x y : Fin N → ℝ) :
    coordProj p (x + y) = coordProj p x + coordProj p y := rfl

/-- Continuous linear equivalence splitting $\mathbb{R}^N$ into the coordinates indexed by `p` and
the complementary coordinates indexed by `pᶜ`, each ordered increasingly. -/
noncomputable def coordSplitEquiv {N : ℕ} (p : Finset (Fin N)) :
    (Fin N → ℝ) ≃L[ℝ] (Fin #p → ℝ) × (Fin #(pᶜ) → ℝ) where
  toFun x := (coordProj p x, coordProj pᶜ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z k :=
    if hk : k ∈ p then
      z.1 ((p.orderIsoOfFin rfl).symm ⟨k, hk⟩)
    else
      z.2 ((pᶜ.orderIsoOfFin rfl).symm ⟨k, Finset.mem_compl.mpr hk⟩)
  left_inv x := by
    ext k
    by_cases hk : k ∈ p
    · simp only [hk, ↓reduceDIte, coordProj_apply]
      have heq : p.orderEmbOfFin rfl ((p.orderIsoOfFin rfl).symm ⟨k, hk⟩) = k :=
        congrArg Subtype.val ((p.orderIsoOfFin rfl).apply_symm_apply ⟨k, hk⟩)
      rw [heq]
    · simp only [hk, ↓reduceDIte, coordProj_apply]
      have heq : pᶜ.orderEmbOfFin rfl
          ((pᶜ.orderIsoOfFin rfl).symm ⟨k, Finset.mem_compl.mpr hk⟩) = k :=
        congrArg Subtype.val
          ((pᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨k, Finset.mem_compl.mpr hk⟩)
      rw [heq]
  right_inv z := by
    ext i
    · simp only [coordProj_apply]
      have hk : p.orderEmbOfFin rfl i ∈ p := Finset.orderEmbOfFin_mem p rfl i
      simp only [hk, ↓reduceDIte]
      have hsub : (⟨p.orderEmbOfFin rfl i, hk⟩ : ↥p) = p.orderIsoOfFin rfl i := rfl
      rw [hsub, OrderIso.symm_apply_apply]
    · simp only [coordProj_apply]
      have hkc : pᶜ.orderEmbOfFin rfl i ∈ pᶜ := Finset.orderEmbOfFin_mem pᶜ rfl i
      have hk : pᶜ.orderEmbOfFin rfl i ∉ p := Finset.mem_compl.mp hkc
      simp only [hk, ↓reduceDIte]
      have hsub : (⟨pᶜ.orderEmbOfFin rfl i, Finset.mem_compl.mpr hk⟩ : ↥(pᶜ)) =
          pᶜ.orderIsoOfFin rfl i := rfl
      rw [hsub, OrderIso.symm_apply_apply]
  continuous_toFun :=
    (continuous_pi fun _ ↦ continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)
  continuous_invFun := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k ∈ p
    · simp only [hk, ↓reduceDIte]
      exact (continuous_apply _).comp continuous_fst
    · simp only [hk, ↓reduceDIte]
      exact (continuous_apply _).comp continuous_snd

@[simp, grind =]
lemma coordSplitEquiv_apply {N : ℕ} (p : Finset (Fin N)) (x : Fin N → ℝ) :
    coordSplitEquiv p x = (coordProj p x, coordProj pᶜ x) := rfl

@[simp, grind =]
lemma coordProj_coordSplitEquiv_symm_fst {N : ℕ} (p : Finset (Fin N))
    (z : (Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) :
    coordProj p ((coordSplitEquiv p).symm z) = z.1 :=
  congrArg Prod.fst ((coordSplitEquiv p).apply_symm_apply z)

@[simp, grind =]
lemma coordProj_compl_coordSplitEquiv_symm_snd {N : ℕ} (p : Finset (Fin N))
    (z : (Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) :
    coordProj pᶜ ((coordSplitEquiv p).symm z) = z.2 :=
  congrArg Prod.snd ((coordSplitEquiv p).apply_symm_apply z)

lemma coordSplitEquiv_symm_apply_of_mem {N : ℕ} (p : Finset (Fin N))
    (z : (Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) {k : Fin N} (hk : k ∈ p) :
    (coordSplitEquiv p).symm z k = z.1 ((p.orderIsoOfFin rfl).symm ⟨k, hk⟩) := by
  change (if h : k ∈ p then z.1 ((p.orderIsoOfFin rfl).symm ⟨k, h⟩) else _) = _
  simp [hk]

lemma coordSplitEquiv_symm_apply_of_notMem {N : ℕ} (p : Finset (Fin N))
    (z : (Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)) {k : Fin N} (hk : k ∉ p) :
    (coordSplitEquiv p).symm z k =
      z.2 ((pᶜ.orderIsoOfFin rfl).symm ⟨k, Finset.mem_compl.mpr hk⟩) := by
  change (if h : k ∈ p then _ else z.2 ((pᶜ.orderIsoOfFin rfl).symm ⟨k, Finset.mem_compl.mpr h⟩)) =
    _
  simp [hk]

/-- `coordSplitEquiv p` preserves Lebesgue volume between `(Fin N → ℝ)` and
`(Fin #p → ℝ) × (Fin #(pᶜ) → ℝ)`. -/
theorem measurePreserving_coordSplitEquiv {N : ℕ} (p : Finset (Fin N)) :
    MeasurePreserving (coordSplitEquiv p) volume (volume.prod volume) := by
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ) (· ∈ p)
  let e₂ := (MeasurableEquiv.piCongrLeft (fun _ : ↥p ↦ ℝ) (p.orderIsoOfFin rfl).toEquiv).symm
  let ec : Fin #(pᶜ) ≃ {k : Fin N // k ∉ p} :=
    (pᶜ.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  let e₃ := (MeasurableEquiv.piCongrLeft (fun _ : {k : Fin N // k ∉ p} ↦ ℝ) ec).symm
  have hm₁ : MeasurePreserving e₁ volume (volume.prod volume) := by
    have hvol := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ ℝ) (· ∈ p)
    rw [Measure.volume_eq_prod] at hvol
    convert hvol
  have hm₂ : MeasurePreserving e₂ volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : ↥p ↦ ℝ) (p.orderIsoOfFin rfl).toEquiv).symm
  have hm₃ : MeasurePreserving e₃ volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : {k : Fin N // k ∉ p} ↦ ℝ) ec).symm
  have hcomp : MeasurePreserving (Prod.map e₂ e₃ ∘ e₁) volume (volume.prod volume) :=
    (hm₂.prod hm₃).comp hm₁
  have heq : (Prod.map e₂ e₃ ∘ e₁ : (Fin N → ℝ) → _) = coordSplitEquiv p := by
    ext x i <;> rfl
  rwa [heq] at hcomp

private lemma sub_card_lt_card_compl {N : ℕ} (p : Finset (Fin N)) {i : Fin N}
    (hi : ¬ (i : ℕ) < #p) : (i : ℕ) - #p < #(pᶜ) := by
  rw [Finset.card_compl, Fintype.card_fin]
  exact Nat.sub_lt_sub_right (Nat.le_of_not_lt hi) i.isLt

private def coordPermFun {N : ℕ} (p : Finset (Fin N)) (i : Fin N) : Fin N :=
  if h : (i : ℕ) < #p then
    p.orderEmbOfFin rfl ⟨i, h⟩
  else
    pᶜ.orderEmbOfFin rfl ⟨(i : ℕ) - #p, sub_card_lt_card_compl p h⟩

private noncomputable def coordPerm {N : ℕ} (p : Finset (Fin N)) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective (coordPermFun p) <| Finite.injective_iff_bijective.mp <| by
    intro i j hij
    dsimp [coordPermFun] at hij
    by_cases hi : (i : ℕ) < #p <;> by_cases hj : (j : ℕ) < #p <;>
      simp only [hi, hj, ↓reduceDIte] at hij
    · have h1 := (p.orderEmbOfFin rfl).injective hij
      exact Fin.ext (congrArg (fun x : Fin #p ↦ (x : ℕ)) h1)
    · exfalso
      have hm1 : p.orderEmbOfFin rfl ⟨i, hi⟩ ∈ p := Finset.orderEmbOfFin_mem p rfl _
      have hm2 : pᶜ.orderEmbOfFin rfl ⟨(j : ℕ) - #p, sub_card_lt_card_compl p hj⟩ ∈ pᶜ :=
        Finset.orderEmbOfFin_mem pᶜ rfl _
      rw [hij] at hm1
      exact Finset.mem_compl.mp hm2 hm1
    · exfalso
      have hm1 : pᶜ.orderEmbOfFin rfl ⟨(i : ℕ) - #p, sub_card_lt_card_compl p hi⟩ ∈ pᶜ :=
        Finset.orderEmbOfFin_mem pᶜ rfl _
      have hm2 : p.orderEmbOfFin rfl ⟨j, hj⟩ ∈ p := Finset.orderEmbOfFin_mem p rfl _
      rw [hij] at hm1
      exact Finset.mem_compl.mp hm1 hm2
    · have h1 := congrArg (fun x : Fin #(pᶜ) ↦ (x : ℕ)) ((pᶜ.orderEmbOfFin rfl).injective hij)
      dsimp at h1
      exact Fin.ext (by omega)

/-- Coordinate permutation $\psi_p : \mathbb{R}^N \simeq \mathbb{R}^N$ placing the coordinates in
`p` (in increasing order) in the first `#p` slots and the complementary coordinates `pᶜ` (in
increasing order) in the remaining `N - #p` slots. -/
@[no_expose]
noncomputable def coordPermEquiv {N : ℕ} (p : Finset (Fin N)) :
    (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) where
  toFun x i := x (coordPerm p i)
  map_add' _ _ := rfl
  map_smul' _ _ := by ext i; simp
  invFun x k := x ((coordPerm p).symm k)
  left_inv x := by
    ext k
    simp
  right_inv x := by
    ext i
    simp
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun _ ↦ continuous_apply _

/-- Definitional formula for `coordPermEquiv`. -/
lemma coordPermEquiv_def {N : ℕ} (p : Finset (Fin N)) (x : Fin N → ℝ) (i : Fin N) :
    coordPermEquiv p x i =
      if h : (i : ℕ) < #p then
        x (p.orderEmbOfFin rfl ⟨i, h⟩)
      else
        x (pᶜ.orderEmbOfFin rfl ⟨(i : ℕ) - #p, by
          rw [Finset.card_compl, Fintype.card_fin]
          exact Nat.sub_lt_sub_right (Nat.le_of_not_lt h) i.isLt⟩) := by
  change x (coordPermFun p i) = _
  dsimp [coordPermFun]
  split_ifs with h <;> rfl

@[simp, grind =]
lemma coordPermEquiv_apply {N : ℕ} (p : Finset (Fin N)) (x : Fin N → ℝ) (i : Fin N) :
    coordPermEquiv p x i =
      if h : (i : ℕ) < #p then
        x (p.orderEmbOfFin rfl ⟨i, h⟩)
      else
        x (pᶜ.orderEmbOfFin rfl ⟨(i : ℕ) - #p, by
          rw [Finset.card_compl, Fintype.card_fin]
          exact Nat.sub_lt_sub_right (Nat.le_of_not_lt h) i.isLt⟩) :=
  coordPermEquiv_def p x i

/-- `coordPermEquiv p` preserves Lebesgue volume on `Fin N → ℝ`. -/
theorem measurePreserving_coordPermEquiv {N : ℕ} (p : Finset (Fin N)) :
    MeasurePreserving (coordPermEquiv p) volume volume := by
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) (coordPerm p)).symm
  have hm : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) (coordPerm p)).symm
  have heq : (e : (Fin N → ℝ) → (Fin N → ℝ)) = coordPermEquiv p := rfl
  rwa [heq] at hm

/-- Partial state map $f^p(\cdot, y) : \mathbb{R}^{|p|} \to \mathbb{R}^{|p|}$ obtained by fixing
the complementary coordinates to `y : Fin #(pᶜ) → ℝ` and projecting the output onto `p`. -/
noncomputable def partialMap {N : ℕ} (p : Finset (Fin N)) (g : (Fin N → ℝ) → (Fin N → ℝ))
    (y : Fin #(pᶜ) → ℝ) (x : Fin #p → ℝ) : Fin #p → ℝ :=
  coordProj p (g ((coordSplitEquiv p).symm (x, y)))

/-- Definitional unfolding of `partialMap`. -/
lemma partialMap_def {N : ℕ} (p : Finset (Fin N)) (g : (Fin N → ℝ) → (Fin N → ℝ))
    (y : Fin #(pᶜ) → ℝ) :
    partialMap p g y = fun x ↦ coordProj p (g ((coordSplitEquiv p).symm (x, y))) := rfl

@[simp, grind =]
lemma partialMap_apply {N : ℕ} (p : Finset (Fin N)) (g : (Fin N → ℝ) → (Fin N → ℝ))
    (y : Fin #(pᶜ) → ℝ) (x : Fin #p → ℝ) :
    partialMap p g y x = coordProj p (g ((coordSplitEquiv p).symm (x, y))) := rfl

/-- If `g` is $C^1$ on $\mathbb{R}^N$, then every slice `partialMap p g y` is $C^1$ on
$\mathbb{R}^{|p|}$. -/
theorem contDiff_partialMap {N : ℕ} (p : Finset (Fin N)) {g : (Fin N → ℝ) → (Fin N → ℝ)}
    (y : Fin #(pᶜ) → ℝ) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (partialMap p g y) := by
  let πL : (Fin N → ℝ) →L[ℝ] (Fin #p → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin #p → ℝ) (Fin #(pᶜ) → ℝ)).comp
      (coordSplitEquiv p).toContinuousLinearMap
  have hproj : ContDiff ℝ 1 (coordProj p) := πL.contDiff
  have hinj : ContDiff ℝ 1 (fun x : Fin #p → ℝ ↦ (coordSplitEquiv p).symm (x, y)) :=
    ((coordSplitEquiv p).symm.contDiff (n := 1)).comp (contDiff_id.prodMk contDiff_const)
  exact hproj.comp (hg.comp hinj)

private lemma orderEmbOfFin_pair_eq {N : ℕ} {s : Finset (Fin N)} {a b : Fin N}
    (hs : s = {a, b}) (hab : a < b) (hcard : #s = 2) :
    s.orderEmbOfFin hcard ⟨0, by omega⟩ = a ∧
      s.orderEmbOfFin hcard ⟨1, by omega⟩ = b := by
  have hm0 : s.orderEmbOfFin hcard ⟨0, by omega⟩ ∈ ({a, b} : Finset (Fin N)) :=
    hs ▸ Finset.orderEmbOfFin_mem s hcard ⟨0, by omega⟩
  have hm1 : s.orderEmbOfFin hcard ⟨1, by omega⟩ ∈ ({a, b} : Finset (Fin N)) :=
    hs ▸ Finset.orderEmbOfFin_mem s hcard ⟨1, by omega⟩
  have hlt : s.orderEmbOfFin hcard ⟨0, by omega⟩ < s.orderEmbOfFin hcard ⟨1, by omega⟩ :=
    (s.orderEmbOfFin hcard).strictMono (Fin.mk_lt_mk.mpr (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
  · exfalso; rw [h0, h1] at hlt; exact lt_irrefl _ hlt
  · exact ⟨h0, h1⟩
  · exfalso; rw [h0, h1] at hlt; exact lt_asymm hab hlt
  · exfalso; rw [h0, h1] at hlt; exact lt_irrefl _ hlt

/-- Concrete evaluation of `partialMap` for $N = 4$ and $p = \{1, 3\}$ (0-indexed version of
$p = \{2, 4\} \subseteq \{1, 2, 3, 4\}$): fixing $y = (y_0, y_1)$ on the complement $\{0, 2\}$
maps $x = (x_0, x_1)$ to $(g(y_0, x_0, y_1, x_1)_1, g(y_0, x_0, y_1, x_1)_3)$. -/
theorem partialMap_fin_four_example (g : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x y : Fin 2 → ℝ) :
    partialMap ({1, 3} : Finset (Fin 4)) g y x =
      ![g ![y 0, x 0, y 1, x 1] 1, g ![y 0, x 0, y 1, x 1] 3] := by
  have hpc : ({1, 3} : Finset (Fin 4))ᶜ = ({0, 2} : Finset (Fin 4)) := by decide
  obtain ⟨hp0, hp1⟩ :=
    orderEmbOfFin_pair_eq (s := ({1, 3} : Finset (Fin 4))) rfl (by decide : (1 : Fin 4) < 3) rfl
  obtain ⟨hc0, hc1⟩ :=
    orderEmbOfFin_pair_eq (s := ({1, 3} : Finset (Fin 4))ᶜ) hpc (by decide : (0 : Fin 4) < 2) rfl
  let v : Fin 4 → ℝ := ![y 0, x 0, y 1, x 1]
  have hsymm : (coordSplitEquiv ({1, 3} : Finset (Fin 4))).symm (x, y) = v := by
    apply (coordSplitEquiv ({1, 3} : Finset (Fin 4))).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    ext i
    · fin_cases i
      · exact (congrArg v hp0).symm
      · exact (congrArg v hp1).symm
    · fin_cases i
      · exact (congrArg v hc0).symm
      · exact (congrArg v hc1).symm
  ext i
  fin_cases i
  · exact congrArg₂ g hsymm hp0
  · exact congrArg₂ g hsymm hp1

/-- Determinant of the partial Jacobian matrix $D f^p(x_p, x_{p^c})$ at `z : Fin N → ℝ`. -/
noncomputable def partialJacobianDet {N : ℕ} (p : Finset (Fin N))
    (g : (Fin N → ℝ) → (Fin N → ℝ)) (z : Fin N → ℝ) : ℝ :=
  (fderiv ℝ (partialMap p g (coordProj pᶜ z)) (coordProj p z)).det

/-- Definitional unfolding of `partialJacobianDet`. -/
lemma partialJacobianDet_def {N : ℕ} (p : Finset (Fin N)) (g : (Fin N → ℝ) → (Fin N → ℝ))
    (z : Fin N → ℝ) :
    partialJacobianDet p g z =
      (fderiv ℝ (partialMap p g (coordProj pᶜ z)) (coordProj p z)).det := rfl

private noncomputable def coordUnivEquiv (N : ℕ) :
    (Fin N → ℝ) ≃L[ℝ] (Fin #(Finset.univ : Finset (Fin N)) → ℝ) where
  toFun := coordProj (Finset.univ : Finset (Fin N))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x k := x (((Finset.univ : Finset (Fin N)).orderIsoOfFin rfl).symm ⟨k, Finset.mem_univ k⟩)
  left_inv z := by
    ext k
    simp only [coordProj_apply]
    have heq : (Finset.univ : Finset (Fin N)).orderEmbOfFin rfl
        (((Finset.univ : Finset (Fin N)).orderIsoOfFin rfl).symm ⟨k, Finset.mem_univ k⟩) = k :=
      congrArg Subtype.val
        (((Finset.univ : Finset (Fin N)).orderIsoOfFin rfl).apply_symm_apply ⟨k, Finset.mem_univ k⟩)
    rw [heq]
  right_inv x := by
    ext i
    simp only [coordProj_apply]
    have hk : (Finset.univ : Finset (Fin N)).orderEmbOfFin rfl i ∈
        (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    have hsub : (⟨(Finset.univ : Finset (Fin N)).orderEmbOfFin rfl i, hk⟩ :
        ↥(Finset.univ : Finset (Fin N))) =
        (Finset.univ : Finset (Fin N)).orderIsoOfFin rfl i := rfl
    rw [hsub, OrderIso.symm_apply_apply]
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun _ ↦ continuous_apply _

private lemma fderiv_conj_continuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (g : E → E) (z : E) :
    fderiv ℝ (e ∘ g ∘ e.symm) (e z) =
      e.toContinuousLinearMap.comp ((fderiv ℝ g z).comp e.symm.toContinuousLinearMap) := by
  by_cases hg : DifferentiableAt ℝ g z
  · have h1 : HasFDerivAt e.symm e.symm.toContinuousLinearMap (e z) := e.symm.hasFDerivAt
    have h2 : HasFDerivAt g (fderiv ℝ g z) (e.symm (e z)) := by
      simpa [e.symm_apply_apply] using hg.hasFDerivAt
    have h3 : HasFDerivAt e e.toContinuousLinearMap (g (e.symm (e z))) := e.hasFDerivAt
    exact (h3.comp (e z) (h2.comp (e z) h1)).fderiv
  · have hng : ¬ DifferentiableAt ℝ (e ∘ g ∘ e.symm) (e z) := by
      intro hd
      apply hg
      have h1 : DifferentiableAt ℝ (e.symm ∘ (e ∘ g ∘ e.symm) ∘ e) z :=
        e.symm.differentiableAt.comp z (hd.comp z e.differentiableAt)
      have heq : (e.symm ∘ (e ∘ g ∘ e.symm) ∘ e) = g := by
        ext x
        simp
      rwa [heq] at h1
    simp [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hng]

/-- On the full coordinate set `Finset.univ`, `partialJacobianDet` agrees with `(fderiv ℝ g z).det`.
-/
theorem partialJacobianDet_univ {N : ℕ} (g : (Fin N → ℝ) → (Fin N → ℝ)) (z : Fin N → ℝ) :
    partialJacobianDet Finset.univ g z = (fderiv ℝ g z).det := by
  let e := coordUnivEquiv N
  have hpart : partialMap (Finset.univ : Finset (Fin N)) g (coordProj Finset.univᶜ z) =
      e ∘ g ∘ e.symm := by
    ext x i
    have hsymm : (coordSplitEquiv (Finset.univ : Finset (Fin N))).symm
        (x, coordProj Finset.univᶜ z) = e.symm x := by
      apply (coordSplitEquiv (Finset.univ : Finset (Fin N))).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      ext j
      · change x j = (e (e.symm x)) j
        rw [e.apply_symm_apply]
      · exact Fin.elim0 (by simpa using j)
    change coordProj Finset.univ (g ((coordSplitEquiv Finset.univ).symm (x, _))) i =
      e (g (e.symm x)) i
    rw [hsymm]
    rfl
  have hpt : coordProj (Finset.univ : Finset (Fin N)) z = e z := rfl
  rw [partialJacobianDet_def, hpart, hpt, fderiv_conj_continuousLinearEquiv]
  exact LinearMap.det_conj (fderiv ℝ g z).toLinearMap e.toLinearEquiv

private lemma fderiv_partialMap_eq {N : ℕ} (p : Finset (Fin N))
    {g : (Fin N → ℝ) → (Fin N → ℝ)} {z : Fin N → ℝ} (hg : DifferentiableAt ℝ g z) :
    fderiv ℝ (partialMap p g (coordProj pᶜ z)) (coordProj p z) =
      ((ContinuousLinearMap.fst ℝ (Fin #p → ℝ) (Fin #(pᶜ) → ℝ)).comp
        (coordSplitEquiv p).toContinuousLinearMap).comp
        ((fderiv ℝ g z).comp
          ((coordSplitEquiv p).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inl ℝ (Fin #p → ℝ) (Fin #(pᶜ) → ℝ)))) := by
  let πL : (Fin N → ℝ) →L[ℝ] (Fin #p → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin #p → ℝ) (Fin #(pᶜ) → ℝ)).comp
      (coordSplitEquiv p).toContinuousLinearMap
  let ιL : (Fin #p → ℝ) →L[ℝ] (Fin N → ℝ) :=
    (coordSplitEquiv p).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (Fin #p → ℝ) (Fin #(pᶜ) → ℝ))
  have hin : HasFDerivAt (fun x : Fin #p → ℝ ↦
      (coordSplitEquiv p).symm (x, coordProj pᶜ z)) ιL (coordProj p z) := by
    have hpair : HasFDerivAt (fun x : Fin #p → ℝ ↦ (x, coordProj pᶜ z))
        (ContinuousLinearMap.inl ℝ (Fin #p → ℝ) (Fin #(pᶜ) → ℝ)) (coordProj p z) :=
      (hasFDerivAt_id (coordProj p z)).prodMk (hasFDerivAt_const (coordProj pᶜ z) (coordProj p z))
    exact (coordSplitEquiv p).symm.hasFDerivAt.comp (coordProj p z) hpair
  have hpt : (coordSplitEquiv p).symm (coordProj p z, coordProj pᶜ z) = z :=
    (coordSplitEquiv p).symm_apply_apply z
  have hg' : HasFDerivAt g (fderiv ℝ g z)
      ((coordSplitEquiv p).symm (coordProj p z, coordProj pᶜ z)) := by
    simpa [hpt] using hg.hasFDerivAt
  exact (πL.hasFDerivAt.comp (coordProj p z) (hg'.comp (coordProj p z) hin)).fderiv

/-- If `g` is $C^1$ on $\mathbb{R}^N$, then `partialJacobianDet p g` is continuous on
$\mathbb{R}^N$. -/
theorem continuous_partialJacobianDet {N : ℕ} (p : Finset (Fin N))
    {g : (Fin N → ℝ) → (Fin N → ℝ)} (hg : ContDiff ℝ 1 g) :
    Continuous (partialJacobianDet p g) := by
  let πL : (Fin N → ℝ) →L[ℝ] (Fin #p → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin #p → ℝ) (Fin #(pᶜ) → ℝ)).comp
      (coordSplitEquiv p).toContinuousLinearMap
  let ιL : (Fin #p → ℝ) →L[ℝ] (Fin N → ℝ) :=
    (coordSplitEquiv p).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (Fin #p → ℝ) (Fin #(pᶜ) → ℝ))
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have heq : partialJacobianDet p g =
      fun z ↦ (πL.comp ((fderiv ℝ g z).comp ιL)).det := by
    ext z
    rw [partialJacobianDet_def, fderiv_partialMap_eq p (hdiff z)]
  rw [heq]
  have hcont_fderiv : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  let sandwichLin : ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) →ₗ[ℝ]
      ((Fin #p → ℝ) →L[ℝ] (Fin #p → ℝ)) :=
    { toFun := fun L ↦ πL.comp (L.comp ιL)
      map_add' := fun L₁ L₂ ↦ by ext v i; simp
      map_smul' := fun c L ↦ by ext v i; simp }
  have hcont_sandwich : Continuous sandwichLin := sandwichLin.continuous_of_finiteDimensional
  exact ContinuousLinearMap.continuous_det.comp (hcont_sandwich.comp hcont_fderiv)

/-- **Joint Borel measurability of `partialJacobianDet`**: if `f : (Fin N → ℝ) × W → (Fin N → ℝ)` is
jointly Borel measurable and $z \mapsto f(z, w)$ is $C^1$ for every `w : W`, then
`(z, w) ↦ partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1` is Borel measurable. -/
theorem measurable_partialJacobianDet {N : ℕ} {W : Type*} [MeasurableSpace W]
    (p : Finset (Fin N)) {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (hf : Measurable f)
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w))) :
    Measurable (fun zw : (Fin N → ℝ) × W ↦ partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1) := by
  classical
  let L : (Fin N → ℝ) × W → (Fin #p → ℝ) →L[ℝ] (Fin #p → ℝ) := fun zw ↦
    fderiv ℝ (partialMap p (fun z' ↦ f (z', zw.2)) (coordProj pᶜ zw.1)) (coordProj p zw.1)
  have hentry_meas : ∀ i j : Fin #p,
      Measurable (fun zw : (Fin N → ℝ) × W ↦ L zw (Pi.single j 1) i) := by
    intro i j
    let dq : ℕ → (Fin N → ℝ) × W → ℝ := fun n zw ↦
      ((n : ℝ) + 1) *
        (partialMap p (fun z' ↦ f (z', zw.2)) (coordProj pᶜ zw.1)
            (coordProj p zw.1 + ((n : ℝ) + 1)⁻¹ • Pi.single j (1 : ℝ)) i -
          partialMap p (fun z' ↦ f (z', zw.2)) (coordProj pᶜ zw.1) (coordProj p zw.1) i)
    refine measurable_of_tendsto_metrizable (f := dq) (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun zw ↦ ?_)
    · have hshift : Continuous (fun z : Fin N → ℝ ↦
          (coordSplitEquiv p).symm
            (coordProj p z + ((n : ℝ) + 1)⁻¹ • Pi.single j (1 : ℝ), coordProj pᶜ z)) := by
        have hp1 : Continuous (coordProj p) :=
          continuous_pi fun _ ↦ continuous_apply _
        have hp2 : Continuous (coordProj pᶜ) :=
          continuous_pi fun _ ↦ continuous_apply _
        exact (coordSplitEquiv p).symm.continuous.comp ((hp1.add continuous_const).prodMk hp2)
      have hterm1 : Measurable (fun zw : (Fin N → ℝ) × W ↦
          partialMap p (fun z' ↦ f (z', zw.2)) (coordProj pᶜ zw.1)
            (coordProj p zw.1 + ((n : ℝ) + 1)⁻¹ • Pi.single j (1 : ℝ)) i) :=
        (measurable_pi_apply (p.orderEmbOfFin rfl i)).comp
          (hf.comp ((hshift.measurable.comp measurable_fst).prodMk measurable_snd))
      have hterm2 : Measurable (fun zw : (Fin N → ℝ) × W ↦
          partialMap p (fun z' ↦ f (z', zw.2)) (coordProj pᶜ zw.1) (coordProj p zw.1) i) := by
        have hbase : (fun zw : (Fin N → ℝ) × W ↦
            partialMap p (fun z' ↦ f (z', zw.2)) (coordProj pᶜ zw.1) (coordProj p zw.1) i) =
            (fun v : Fin N → ℝ ↦ v (p.orderEmbOfFin rfl i)) ∘ f := by
          ext zw
          simp [partialMap, ← coordSplitEquiv_apply]
        rw [hbase]
        exact (measurable_pi_apply (p.orderEmbOfFin rfl i)).comp hf
      exact measurable_const.mul (hterm1.sub hterm2)
    · have hcd := contDiff_partialMap p (coordProj pᶜ zw.1) (hC1 zw.2)
      have hfderiv : HasFDerivAt
          (partialMap p (fun z' ↦ f (z', zw.2)) (coordProj pᶜ zw.1))
          (L zw) (coordProj p zw.1) :=
        (hcd.differentiable one_ne_zero (coordProj p zw.1)).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ coordProj p zw.1 + t • Pi.single j (1 : ℝ))
          (Pi.single j (1 : ℝ)) 0 := by
        have hid : HasDerivAt (fun t : ℝ ↦ t) 1 (0 : ℝ) := hasDerivAt_id (0 : ℝ)
        simpa using (hid.smul_const (Pi.single j (1 : ℝ))).const_add (coordProj p zw.1)
      have hfderiv0 : HasFDerivAt
          (partialMap p (fun z' ↦ f (z', zw.2)) (coordProj pᶜ zw.1))
          (L zw) (coordProj p zw.1 + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
        simpa using hfderiv
      have hcomp_vec : HasDerivAt (fun t : ℝ ↦
          partialMap p (fun z' ↦ f (z', zw.2)) (coordProj pᶜ zw.1)
            (coordProj p zw.1 + t • Pi.single j (1 : ℝ)))
          (L zw (Pi.single j 1)) 0 := by
        simpa only [Function.comp_def] using hfderiv0.comp_hasDerivAt (0 : ℝ) hline
      have hcoord : HasDerivAt (fun t : ℝ ↦
          partialMap p (fun z' ↦ f (z', zw.2)) (coordProj pᶜ zw.1)
            (coordProj p zw.1 + t • Pi.single j (1 : ℝ)) i)
          (L zw (Pi.single j 1) i) 0 := by
        have hproj_i : HasFDerivAt (fun v : Fin #p → ℝ ↦ v i)
            (ContinuousLinearMap.proj i)
            (partialMap p (fun z' ↦ f (z', zw.2)) (coordProj pᶜ zw.1)
              (coordProj p zw.1 + (0 : ℝ) • Pi.single j (1 : ℝ))) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin #p ↦ ℝ) i).hasFDerivAt
        simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
          hproj_i.comp_hasDerivAt 0 hcomp_vec
      have hinv_nhds : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n ↦ inv_ne_zero (by positivity))
        exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div ((n : ℝ) + 1)
      have hslope := hcoord.tendsto_slope_zero.comp hinv_nhds
      refine hslope.congr fun n ↦ ?_
      simp [dq]
  let b := Pi.basisFun ℝ (Fin #p)
  have hdet_eq : (fun zw : (Fin N → ℝ) × W ↦
      partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1) =
      fun zw ↦ ∑ σ : Equiv.Perm (Fin #p),
        (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin #p, L zw (Pi.single i 1) (σ i) := by
    ext zw
    change (L zw).toLinearMap.det = _
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
  rw [hdet_eq]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ measurable_const.mul ?_
  exact Finset.measurable_prod Finset.univ fun i _ ↦ hentry_meas (σ i) i

end CoordinateSplitting

/-! ### Splitting index sets and bounded-density conditions -/

section SplittingAndDensities

/-- Uniform strict positivity of the partial Jacobian determinant $|\det D f_w^p(z)| > c > 0$ across
all states `z : Fin N → ℝ` and noise values `w : W` on a nonempty coordinate subset `p`. -/
def IsUniformJacobianPos {N : ℕ} {W : Type*} (p : Finset (Fin N))
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) : Prop :=
  p.Nonempty ∧ ∃ c : ℝ, 0 < c ∧ ∀ (z : Fin N → ℝ) (w : W),
    c < |partialJacobianDet p (fun z' ↦ f (z', w)) z|

/-- Definitional unfolding of `IsUniformJacobianPos`. -/
lemma isUniformJacobianPos_def {N : ℕ} {W : Type*} (p : Finset (Fin N))
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) :
    IsUniformJacobianPos p f =
      (p.Nonempty ∧ ∃ c : ℝ, 0 < c ∧ ∀ (z : Fin N → ℝ) (w : W),
        c < |partialJacobianDet p (fun z' ↦ f (z', w)) z|) := rfl

@[simp, grind =]
lemma isUniformJacobianPos_iff {N : ℕ} {W : Type*} {p : Finset (Fin N)}
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} :
    IsUniformJacobianPos p f ↔
      p.Nonempty ∧ ∃ c : ℝ, 0 < c ∧ ∀ (z : Fin N → ℝ) (w : W),
        c < |partialJacobianDet p (fun z' ↦ f (z', w)) z| := Iff.rfl

/-- Uncoupled-unrestricted index family $\Gamma_{\mathrm{unsplit}}$ consisting of all nonempty
coordinate subsets `p` satisfying `IsUniformJacobianPos p f`. -/
noncomputable def unsplitGamma {N : ℕ} {W : Type*}
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) : Finset (Finset (Fin N)) :=
  @Finset.filter (Finset (Fin N)) (fun p ↦ IsUniformJacobianPos p f)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `unsplitGamma`. -/
lemma unsplitGamma_def {N : ℕ} {W : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ)) :
    unsplitGamma f =
      @Finset.filter (Finset (Fin N)) (fun p ↦ IsUniformJacobianPos p f)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_unsplitGamma_iff {N : ℕ} {W : Type*} {f : (Fin N → ℝ) × W → (Fin N → ℝ)}
    {p : Finset (Fin N)} :
    p ∈ unsplitGamma f ↔ IsUniformJacobianPos p f := by
  simp [unsplitGamma]

/-- A map `g : (Fin N → ℝ) → (Fin N → ℝ)` has uncoupled complement on `p` if its complementary
coordinates `coordProj pᶜ (g z)` depend only on `coordProj pᶜ z` and not on `coordProj p z`. -/
def IsComplementUncoupled {N : ℕ} (p : Finset (Fin N))
    (g : (Fin N → ℝ) → (Fin N → ℝ)) : Prop :=
  ∀ (x₁ x₂ : Fin #p → ℝ) (y : Fin #(pᶜ) → ℝ),
    coordProj pᶜ (g ((coordSplitEquiv p).symm (x₁, y))) =
      coordProj pᶜ (g ((coordSplitEquiv p).symm (x₂, y)))

/-- Definitional unfolding of `IsComplementUncoupled`. -/
lemma isComplementUncoupled_def {N : ℕ} (p : Finset (Fin N))
    (g : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsComplementUncoupled p g =
      ∀ (x₁ x₂ : Fin #p → ℝ) (y : Fin #(pᶜ) → ℝ),
        coordProj pᶜ (g ((coordSplitEquiv p).symm (x₁, y))) =
          coordProj pᶜ (g ((coordSplitEquiv p).symm (x₂, y))) := rfl

@[simp, grind =]
lemma isComplementUncoupled_iff {N : ℕ} {p : Finset (Fin N)}
    {g : (Fin N → ℝ) → (Fin N → ℝ)} :
    IsComplementUncoupled p g ↔
      ∀ (x₁ x₂ : Fin #p → ℝ) (y : Fin #(pᶜ) → ℝ),
        coordProj pᶜ (g ((coordSplitEquiv p).symm (x₁, y))) =
          coordProj pᶜ (g ((coordSplitEquiv p).symm (x₂, y))) := Iff.rfl

/-- On the full coordinate set `Finset.univ`, `IsComplementUncoupled` holds unconditionally for
every map `g` because `Finset.univᶜ` is empty. -/
theorem isComplementUncoupled_univ {N : ℕ} (g : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsComplementUncoupled Finset.univ g := by
  intro _ _ _
  ext i
  exact Fin.elim0 (by simpa using i)

/-- If `g : (Fin N → ℝ) → (Fin N → ℝ)` is globally injective and complement-uncoupled on `p`, then
every slice `partialMap p g y` is injective on `Fin #p → ℝ`. -/
theorem injective_partialMap_of_isComplementUncoupled {N : ℕ} {p : Finset (Fin N)}
    {g : (Fin N → ℝ) → (Fin N → ℝ)} (hg : Function.Injective g)
    (hunc : IsComplementUncoupled p g) (y : Fin #(pᶜ) → ℝ) :
    Function.Injective (partialMap p g y) := by
  intro x₁ x₂ hxeq
  have hsplit : coordSplitEquiv p (g ((coordSplitEquiv p).symm (x₁, y))) =
      coordSplitEquiv p (g ((coordSplitEquiv p).symm (x₂, y))) :=
    Prod.ext hxeq (hunc x₁ x₂ y)
  have hgeq := hg ((coordSplitEquiv p).injective hsplit)
  simpa using congrArg (coordProj p) hgeq

/-- Splitting index family $\Gamma$ consisting of all coordinate subsets `p` that satisfy uniform
partial-Jacobian positivity (`IsUniformJacobianPos p f`) and have uncoupled complement dynamics
(`IsComplementUncoupled p (fun z ↦ f (z, w))`) for every noise realization `w : W`. -/
noncomputable def splittingGamma {N : ℕ} {W : Type*}
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) : Finset (Finset (Fin N)) :=
  @Finset.filter (Finset (Fin N))
    (fun p ↦ IsUniformJacobianPos p f ∧ ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `splittingGamma`. -/
lemma splittingGamma_def {N : ℕ} {W : Type*} (f : (Fin N → ℝ) × W → (Fin N → ℝ)) :
    splittingGamma f =
      @Finset.filter (Finset (Fin N))
        (fun p ↦ IsUniformJacobianPos p f ∧ ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_splittingGamma_iff {N : ℕ} {W : Type*} {f : (Fin N → ℝ) × W → (Fin N → ℝ)}
    {p : Finset (Fin N)} :
    p ∈ splittingGamma f ↔
      IsUniformJacobianPos p f ∧ ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)) := by
  simp [splittingGamma]

/-- Every element of `splittingGamma f` belongs to `unsplitGamma f`. -/
theorem splittingGamma_subset_unsplitGamma {N : ℕ} {W : Type*}
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) :
    splittingGamma f ⊆ unsplitGamma f := by
  intro p hp
  exact mem_unsplitGamma_iff.mpr (mem_splittingGamma_iff.mp hp).1

/-- Under `IsComplementUncoupled`, the complementary coordinates of `openLoopState` starting from
`(coordSplitEquiv p).symm (x, ŷ)` are independent of the initial `p`-component `x`. -/
theorem coordProj_compl_openLoopState_eq_of_isComplementUncoupled {N N' : ℕ} {W : Type*}
    {p : Finset (Fin N)} {f : (Fin N → ℝ) × W → (Fin N → ℝ)}
    (hunc : ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
    (B : Matrix (Fin N) (Fin N') ℝ) (u : ℕ → Fin N' → ℝ) (w : ℕ → W)
    (x₁ x₂ : Fin #p → ℝ) (ŷ : Fin #(pᶜ) → ℝ) (t : ℕ) :
    coordProj pᶜ (openLoopState f B ((coordSplitEquiv p).symm (x₁, ŷ)) u w t) =
      coordProj pᶜ (openLoopState f B ((coordSplitEquiv p).symm (x₂, ŷ)) u w t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [openLoopState_succ, coordProj_add]
    congr 1
    let z₁ := openLoopState f B ((coordSplitEquiv p).symm (x₁, ŷ)) u w t
    let z₂ := openLoopState f B ((coordSplitEquiv p).symm (x₂, ŷ)) u w t
    have hz₁ : z₁ = (coordSplitEquiv p).symm (coordProj p z₁, coordProj pᶜ z₁) :=
      ((coordSplitEquiv p).symm_apply_apply z₁).symm
    have hz₂ : z₂ = (coordSplitEquiv p).symm (coordProj p z₂, coordProj pᶜ z₁) := by
      rw [ih]
      exact ((coordSplitEquiv p).symm_apply_apply z₂).symm
    change coordProj pᶜ (f (z₁, w t)) = coordProj pᶜ (f (z₂, w t))
    rw [hz₁, hz₂]
    exact hunc (w t) (coordProj p z₁) (coordProj p z₂) (coordProj pᶜ z₁)

/-- A measure `μ` on a `MeasureSpace E` admits a bounded density with respect to `volume` if
`μ = volume.withDensity g` for some measurable function `g : E → ℝ≥0∞` uniformly bounded by
`ENNReal.ofReal M` (`0 ≤ M`). -/
def AdmitsBoundedDensity {E : Type*} [MeasureSpace E] (μ : Measure E) : Prop :=
  ∃ (M : ℝ) (g : E → ℝ≥0∞), 0 ≤ M ∧ Measurable g ∧
    (∀ x, g x ≤ ENNReal.ofReal M) ∧ μ = volume.withDensity g

/-- Definitional unfolding of `AdmitsBoundedDensity`. -/
lemma admitsBoundedDensity_def {E : Type*} [MeasureSpace E] (μ : Measure E) :
    AdmitsBoundedDensity μ =
      ∃ (M : ℝ) (g : E → ℝ≥0∞), 0 ≤ M ∧ Measurable g ∧
        (∀ x, g x ≤ ENNReal.ofReal M) ∧ μ = volume.withDensity g := rfl

@[simp, grind =]
lemma admitsBoundedDensity_iff {E : Type*} [MeasureSpace E] {μ : Measure E} :
    AdmitsBoundedDensity μ ↔
      ∃ (M : ℝ) (g : E → ℝ≥0∞), 0 ≤ M ∧ Measurable g ∧
        (∀ x, g x ≤ ENNReal.ofReal M) ∧ μ = volume.withDensity g := Iff.rfl

/-- Every measure admitting a bounded density is dominated by `ENNReal.ofReal M • volume` for some
strictly positive `M > 0`. -/
theorem AdmitsBoundedDensity.le_smul_volume {E : Type*} [MeasureSpace E] {μ : Measure E}
    (hμ : AdmitsBoundedDensity μ) :
    ∃ M : ℝ, 0 < M ∧ μ ≤ ENNReal.ofReal M • volume := by
  rcases hμ with ⟨M₀, g, hM₀, _, hg_le, rfl⟩
  refine ⟨M₀ + 1, by linarith, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  rw [withDensity_apply g hs, smul_apply, smul_eq_mul]
  calc
    ∫⁻ x in s, g x ∂volume
        ≤ ∫⁻ _ in s, ENNReal.ofReal (M₀ + 1) ∂volume :=
          setLIntegral_mono' hs fun x _ ↦
            (hg_le x).trans (ENNReal.ofReal_le_ofReal (by linarith))
    _ = ENNReal.ofReal (M₀ + 1) * volume s := by simp

/-- Conditional bounded-density condition on the initial state `x₀` for a coordinate subset `p`:
there exists a measurable set `S` of complement realizations of nonzero probability such that for
every `y ∈ S`, the regular conditional distribution of `coordProj p ∘ x₀` given
`coordProj pᶜ ∘ x₀ = y` admits a bounded Lebesgue density on `Fin #p → ℝ`. -/
def HasCondBoundedDensity {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : Finset (Fin N)) (x₀ : Ω → Fin N → ℝ) (P : Measure Ω) [IsFiniteMeasure P] : Prop :=
  ∃ S : Set (Fin #(pᶜ) → ℝ),
    MeasurableSet S ∧
      P ((fun ω ↦ coordProj pᶜ (x₀ ω)) ⁻¹' S) ≠ 0 ∧
        ∀ y ∈ S, AdmitsBoundedDensity
          (ProbabilityTheory.condDistrib (fun ω ↦ coordProj p (x₀ ω))
            (fun ω ↦ coordProj pᶜ (x₀ ω)) P y)

/-- Definitional unfolding of `HasCondBoundedDensity`. -/
lemma hasCondBoundedDensity_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (p : Finset (Fin N)) (x₀ : Ω → Fin N → ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    HasCondBoundedDensity p x₀ P =
      ∃ S : Set (Fin #(pᶜ) → ℝ),
        MeasurableSet S ∧
          P ((fun ω ↦ coordProj pᶜ (x₀ ω)) ⁻¹' S) ≠ 0 ∧
            ∀ y ∈ S, AdmitsBoundedDensity
              (ProbabilityTheory.condDistrib (fun ω ↦ coordProj p (x₀ ω))
                (fun ω ↦ coordProj pᶜ (x₀ ω)) P y) := rfl

@[simp, grind =]
lemma hasCondBoundedDensity_iff {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {p : Finset (Fin N)} {x₀ : Ω → Fin N → ℝ} {P : Measure Ω} [IsFiniteMeasure P] :
    HasCondBoundedDensity p x₀ P ↔
      ∃ S : Set (Fin #(pᶜ) → ℝ),
        MeasurableSet S ∧
          P ((fun ω ↦ coordProj pᶜ (x₀ ω)) ⁻¹' S) ≠ 0 ∧
            ∀ y ∈ S, AdmitsBoundedDensity
              (ProbabilityTheory.condDistrib (fun ω ↦ coordProj p (x₀ ω))
                (fun ω ↦ coordProj pᶜ (x₀ ω)) P y) := Iff.rfl

/-- On the full coordinate set `Finset.univ`, `AdmitsBoundedDensity (P.map x₀)` automatically
implies `HasCondBoundedDensity Finset.univ x₀ P` on any probability space. -/
theorem hasCondBoundedDensity_univ_of_admitsBoundedDensity {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {x₀ : Ω → Fin N → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hx₀ : Measurable x₀) (hbd : AdmitsBoundedDensity (P.map x₀)) :
    HasCondBoundedDensity Finset.univ x₀ P := by
  refine ⟨Set.univ, MeasurableSet.univ, by simp, fun y _ ↦ ?_⟩
  let Y : Ω → Fin #(Finset.univ : Finset (Fin N)) → ℝ :=
    fun ω ↦ coordProj (Finset.univ : Finset (Fin N)) (x₀ ω)
  have hconst : (fun ω ↦ coordProj (Finset.univ : Finset (Fin N))ᶜ (x₀ ω)) = fun _ ↦ y := by
    ext ω i
    exact Fin.elim0 (by simpa using i)
  have hY : Measurable Y :=
    (Measurable.of_eval fun i : Fin #(Finset.univ : Finset (Fin N)) ↦
      measurable_pi_apply ((Finset.univ : Finset (Fin N)).orderEmbOfFin rfl i)).comp hx₀
  have hcond_eq : ProbabilityTheory.condDistrib Y (fun _ : Ω ↦ y) P y = P.map Y := by
    ext s hs
    have hne : (P.map fun _ : Ω ↦ y) {y} ≠ 0 := by
      rw [Measure.map_apply measurable_const (measurableSet_singleton y)]
      simp
    rw [condDistrib_apply_of_ne_zero measurable_const hY y hne s,
      Measure.map_apply measurable_const (measurableSet_singleton y),
      Measure.map_apply (measurable_const.prodMk hY) ((measurableSet_singleton y).prod hs),
      Measure.map_apply hY hs]
    have hpre : (fun a : Ω ↦ (y, Y a)) ⁻¹' ({y} ×ˢ s) = Y ⁻¹' s := by
      ext ω
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
    rw [hpre]
    simp
  rw [hconst, hcond_eq]
  rcases hbd with ⟨M, g, hM, hg_meas, hg_le, hmap⟩
  let euivUniv : ↥(Finset.univ : Finset (Fin N)) ≃ Fin N :=
    { toFun := Subtype.val
      invFun := fun k ↦ ⟨k, Finset.mem_univ k⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let σ : Fin #(Finset.univ : Finset (Fin N)) ≃ Fin N :=
    ((Finset.univ : Finset (Fin N)).orderIsoOfFin rfl).toEquiv.trans euivUniv
  let eu : (Fin N → ℝ) ≃ᵐ (Fin #(Finset.univ : Finset (Fin N)) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ).symm
  have hpres : MeasurePreserving eu volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) σ).symm
  refine ⟨M, g ∘ eu.symm, hM, hg_meas.comp eu.symm.measurable, fun x ↦ hg_le _, ?_⟩
  have hcomp_eq : Y = eu ∘ x₀ := rfl
  rw [hcomp_eq, ← Measure.map_map eu.measurable hx₀, hmap]
  ext s hs
  have hpre_eu : eu ⁻¹' s = eu.symm '' s := by
    ext x
    exact ⟨fun hx ↦ ⟨eu x, hx, eu.symm_apply_apply x⟩, fun ⟨y, hy, hxy⟩ ↦ by
      rw [← hxy, mem_preimage, eu.apply_symm_apply]; exact hy⟩
  rw [Measure.map_apply eu.measurable hs, withDensity_apply _ (eu.measurable hs),
    withDensity_apply _ hs, hpre_eu,
    ← hpres.symm.setLIntegral_comp_emb eu.symm.measurableEmbedding]
  rfl

end SplittingAndDensities

end Papers.arxiv_2109_01968
