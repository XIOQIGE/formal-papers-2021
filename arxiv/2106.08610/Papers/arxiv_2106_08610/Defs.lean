module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalambos D. Charalambous, Christos
   Kourtellaris, Themistoklis Charalambous, "On the Fragile Rates of Linear Feedback Coding
   Schemes of Gaussian Channels with Memory", arXiv:2106.08610 (v1),
   https://arxiv.org/abs/2106.08610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.ConditionalExpectation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.Entropy.Differential

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Additive Gaussian Noise Channels with Autoregressive Memory and Linear Feedback Schemes

This module defines the stochastic channel models, causal linear feedback coding schemes,
Butman estimation-error feedback schemes, recursive mean-square estimation error sequences,
innovation processes, and finite-horizon and asymptotic rate functionals studied in
`arXiv:2106.08610v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_08610.IsARNoiseNoInit`, `Papers.arxiv_2106_08610.IsARNoiseWithInit`,
  `arNoiseNoInitSeq`, `arNoiseWithInitSeq`: time-varying autoregressive Gaussian noise models
  without initial state and with fixed deterministic initial state $v_0$.
* `Papers.arxiv_2106_08610.prefixTuple`, `Papers.arxiv_2106_08610.prefixSigma`:
  prefix output tuples and generated $\sigma$-algebras $\sigma(Y_0, \dots, Y_{k-1})$.
* `Papers.arxiv_2106_08610.butmanPrefixPair`, `butmanInput`, `butmanOutput`, `butmanEstMean`,
  `butmanInnov`: measure-theoretic Butman linear feedback scheme
  $X_0 = g_0 \Theta$, $X_{k+1} = g_{k+1}(\Theta - \mathbb{E}[\Theta \mid Y_0, \dots, Y_k])$,
  outputs $Y_k = X_k + V_k$, conditional mean estimates, and output innovations.
* `Papers.arxiv_2106_08610.mseRec`, `innovVarRec`, `kalmanGainRec`, `stepPowerRec`,
  `butmanMutualInfoFormula`: scalar Kalman error-variance recursion $\Sigma_k$, innovation
  variance $K_{I_k}$, Kalman gain, per-step power $\kappa_k$, and closed-form mutual information.
* `Papers.arxiv_2106_08610.IsCausalLinearFeedback`, `IsCausalLinearFeedbackWithInit`,
  `maxMutualInfoLinearTotal`, `maxMutualInfoLinearPointwise`,
  `maxMutualInfoLinearTotalWithInit`, `maxMutualInfoLinearPointwiseWithInit`,
  `rateLinearTotal`, `rateLinearTotalWithInit`: general causal linear feedback strategies,
  unnormalized extremal mutual information functionals $C_n^L$, and normalized rates
  $\frac{1}{n} C_n^L$.
* `Papers.arxiv_2106_08610.IsButmanSignStrategy`, `butmanMse`, `butmanStepPower`,
  `butmanB2Chi`, `butmanB2Rate`, `butmanP1Rate`, `butmanP2Rate`, `butmanB1Rate`,
  `IsButmanQuarticRoot`, `butmanRateOfChi`, `butmanTruncatedRateOfChi`: Butman's sign-alternating
  gain strategy, quartic root predicate, and rate problems `(B1)`, `(B2)`, `(P1)`, and `(P2)`.
* `Papers.arxiv_2106_08610.exists_arNoiseNoInit`, `exists_arNoiseWithInit`: canonical Gaussian
  probability space realizations demonstrating joint non-vacuity of all channel hypotheses.

## Source correspondence

* `arXiv:2106.08610v1`, Section I-A (`\label{b_ar_1}`--`\label{butman_cs_1_new}`,
  Remark 1.1), Section I-B, Section I-C (`\label{butman_cs_1}`--
  `\label{ihara_8_app}`, Assumptions `\label{ass:a1}`), and Section II
  (`\label{thm_batman_gen}`, `\label{inn_b_1}`--`\label{inn_b_11_a}`). Time indices $t \in \{1,
  \dots, n\}$ in the paper are represented
  by 0-indexed `k : ℕ` (or `Fin n`) corresponding to $t = k + 1$.

## Formalization Notes

See `README.md#formalization-notes` for documented compiled-source formula discrepancies in
Section I-C and Section II.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_08610

/-! ### Autoregressive Gaussian Noise Trajectories and Realization Predicates -/

/-- Trajectory of a unit-memory time-varying autoregressive process without initial state:
$V_0 = V_{\mathrm{init}}$ and $V_{k+1} = c_{k+1} V_k + W_{k+1}$. -/
def arNoiseNoInitSeq {Ω : Type*} (c : ℕ → ℝ) (V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => V_init
  | k + 1 => fun ω ↦ c (k + 1) * arNoiseNoInitSeq c V_init W k ω + W (k + 1) ω
theorem arNoiseNoInitSeq_def {Ω : Type*} (c : ℕ → ℝ) (V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) :
    arNoiseNoInitSeq c V_init W = Nat.rec V_init
      (fun k vk ω ↦ c (k + 1) * vk ω + W (k + 1) ω) := by
  ext k ω; induction k with
  | zero => rfl
  | succ k ih => simp [arNoiseNoInitSeq, ih]
@[simp, grind =] theorem arNoiseNoInitSeq_zero {Ω : Type*} (c : ℕ → ℝ) (V_init : Ω → ℝ)
    (W : ℕ → Ω → ℝ) : arNoiseNoInitSeq c V_init W 0 = V_init := by rfl
@[simp, grind =] theorem arNoiseNoInitSeq_succ {Ω : Type*} (c : ℕ → ℝ) (V_init : Ω → ℝ)
    (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    arNoiseNoInitSeq c V_init W (k + 1) ω =
      c (k + 1) * arNoiseNoInitSeq c V_init W k ω + W (k + 1) ω := by rfl

/-- Trajectory of a unit-memory time-varying autoregressive process with fixed deterministic
initial state $v_0 \in \mathbb{R}$: $V_0 = c_0 v_0 + W_0$ and $V_{k+1} = c_{k+1} V_k + W_{k+1}$. -/
def arNoiseWithInitSeq {Ω : Type*} (c : ℕ → ℝ) (v₀ : ℝ) (W : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun ω ↦ c 0 * v₀ + W 0 ω
  | k + 1 => fun ω ↦ c (k + 1) * arNoiseWithInitSeq c v₀ W k ω + W (k + 1) ω
theorem arNoiseWithInitSeq_def {Ω : Type*} (c : ℕ → ℝ) (v₀ : ℝ) (W : ℕ → Ω → ℝ) :
    arNoiseWithInitSeq c v₀ W = Nat.rec (fun ω ↦ c 0 * v₀ + W 0 ω)
      (fun k vk ω ↦ c (k + 1) * vk ω + W (k + 1) ω) := by
  ext k ω; induction k with
  | zero => rfl
  | succ k ih => simp [arNoiseWithInitSeq, ih]
@[simp, grind =] theorem arNoiseWithInitSeq_zero {Ω : Type*} (c : ℕ → ℝ) (v₀ : ℝ)
    (W : ℕ → Ω → ℝ) (ω : Ω) : arNoiseWithInitSeq c v₀ W 0 ω = c 0 * v₀ + W 0 ω := by rfl
@[simp, grind =] theorem arNoiseWithInitSeq_succ {Ω : Type*} (c : ℕ → ℝ) (v₀ : ℝ)
    (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    arNoiseWithInitSeq c v₀ W (k + 1) ω =
      c (k + 1) * arNoiseWithInitSeq c v₀ W k ω + W (k + 1) ω := by rfl

/-- Bundled shock sequence $(\Theta, V_{\mathrm{init}}, W_1, W_2, \dots)$ indexed by $\mathbb{N}$:
index $0$ is $\Theta$, index $1$ is $V_{\mathrm{init}}$, and index $k + 2$ is $W_{k+1}$. -/
def noInitShockFamily {Ω : Type*} (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => Θ
  | 1 => V_init
  | k + 2 => W (k + 1)
theorem noInitShockFamily_def {Ω : Type*} (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) :
    noInitShockFamily Θ V_init W = fun idx ↦ match idx with
      | 0 => Θ | 1 => V_init | k + 2 => W (k + 1) := by rfl
@[simp, grind =] theorem noInitShockFamily_zero {Ω : Type*} (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) :
    noInitShockFamily Θ V_init W 0 = Θ := by rfl
@[simp, grind =] theorem noInitShockFamily_one {Ω : Type*} (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) :
    noInitShockFamily Θ V_init W 1 = V_init := by rfl
@[simp, grind =] theorem noInitShockFamily_add_two {Ω : Type*} (Θ V_init : Ω → ℝ)
    (W : ℕ → Ω → ℝ) (k : ℕ) : noInitShockFamily Θ V_init W (k + 2) = W (k + 1) := by rfl

/-- Bundled shock sequence $(\Theta, W_0, W_1, \dots)$ for the channel with fixed initial state:
index $0$ is $\Theta$ and index $k + 1$ is $W_k$. -/
def withInitShockFamily {Ω : Type*} (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => Θ
  | k + 1 => W k
theorem withInitShockFamily_def {Ω : Type*} (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ) :
    withInitShockFamily Θ W = fun idx ↦ match idx with | 0 => Θ | k + 1 => W k := by rfl
@[simp, grind =] theorem withInitShockFamily_zero {Ω : Type*} (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ) :
    withInitShockFamily Θ W 0 = Θ := by rfl
@[simp, grind =] theorem withInitShockFamily_succ {Ω : Type*} (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ)
    (k : ℕ) : withInitShockFamily Θ W (k + 1) = W k := by rfl

/-- Stochastic model of the Gaussian message $\Theta$ and time-varying autoregressive noise
without initial state: $\Theta \sim \mathcal{N}(0, K_\Theta)$,
$V_0 \sim \mathcal{N}(0, K_{V_1})$, $W_{k+1} \sim \mathcal{N}(0, K_{W_{k+1}})$ with strictly
positive variances, and $(\Theta, V_0, W_1, W_2, \dots)$ mutually independent under $P$. -/
def IsARNoiseNoInit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (KΘ KV₁ : ℝ) (KW : ℕ → ℝ) (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) : Prop :=
  0 < KΘ ∧ 0 < KV₁ ∧ (∀ k, 0 < KW (k + 1)) ∧
  Measurable Θ ∧ Measurable V_init ∧ (∀ k, Measurable (W (k + 1))) ∧
  HasLaw Θ (gaussianReal 0 KΘ.toNNReal) P ∧ HasLaw V_init (gaussianReal 0 KV₁.toNNReal) P ∧
  (∀ k, HasLaw (W (k + 1)) (gaussianReal 0 (KW (k + 1)).toNNReal) P) ∧
  iIndepFun (noInitShockFamily Θ V_init W) P
@[simp, grind =] theorem isARNoiseNoInit_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (KΘ KV₁ : ℝ) (KW : ℕ → ℝ) (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) :
    IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W ↔
      0 < KΘ ∧ 0 < KV₁ ∧ (∀ k, 0 < KW (k + 1)) ∧
      Measurable Θ ∧ Measurable V_init ∧ (∀ k, Measurable (W (k + 1))) ∧
      HasLaw Θ (gaussianReal 0 KΘ.toNNReal) P ∧ HasLaw V_init (gaussianReal 0 KV₁.toNNReal) P ∧
      (∀ k, HasLaw (W (k + 1)) (gaussianReal 0 (KW (k + 1)).toNNReal) P) ∧
      iIndepFun (noInitShockFamily Θ V_init W) P := by rfl

/-- Stochastic model of the Gaussian message $\Theta$ and time-varying autoregressive noise
with fixed deterministic initial state: $\Theta \sim \mathcal{N}(0, K_\Theta)$,
$W_k \sim \mathcal{N}(0, K_{W_k})$ with strictly positive variances, and
$(\Theta, W_0, W_1, \dots)$ mutually independent under $P$. -/
def IsARNoiseWithInit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (KΘ : ℝ) (KW : ℕ → ℝ) (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ) : Prop :=
  0 < KΘ ∧ (∀ k, 0 < KW k) ∧ Measurable Θ ∧ (∀ k, Measurable (W k)) ∧
  HasLaw Θ (gaussianReal 0 KΘ.toNNReal) P ∧
  (∀ k, HasLaw (W k) (gaussianReal 0 (KW k).toNNReal) P) ∧
  iIndepFun (withInitShockFamily Θ W) P
@[simp, grind =] theorem isARNoiseWithInit_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (KΘ : ℝ) (KW : ℕ → ℝ) (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ) :
    IsARNoiseWithInit P KΘ KW Θ W ↔
      0 < KΘ ∧ (∀ k, 0 < KW k) ∧ Measurable Θ ∧ (∀ k, Measurable (W k)) ∧
      HasLaw Θ (gaussianReal 0 KΘ.toNNReal) P ∧
      (∀ k, HasLaw (W k) (gaussianReal 0 (KW k).toNNReal) P) ∧
      iIndepFun (withInitShockFamily Θ W) P := by rfl

/-- Under `IsARNoiseNoInit`, $P$ is a probability measure. -/
theorem IsARNoiseNoInit.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) : IsProbabilityMeasure P :=
  h.2.2.2.2.2.2.1.isProbabilityMeasure

/-- Under `IsARNoiseWithInit`, $P$ is a probability measure. -/
theorem IsARNoiseWithInit.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) : IsProbabilityMeasure P :=
  h.2.2.2.2.1.isProbabilityMeasure

/-! ### Prefix $\sigma$-Algebras, Measure-Theoretic Butman Scheme, and Innovations -/

/-- Prefix tuple $(Y_0(\omega), \dots, Y_{k-1}(\omega)) \in \mathrm{Fin}\,k \to \mathbb{R}$ of the
first $k$ samples of a discrete-time process $Y : \mathbb{N} \to \Omega \to \mathbb{R}$. -/
def prefixTuple {Ω : Type*} (Y : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : Fin k → ℝ := fun i ↦ Y i.val ω
theorem prefixTuple_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (k : ℕ) :
    prefixTuple Y k = fun ω (i : Fin k) ↦ Y i.val ω := by rfl
@[simp, grind =] theorem prefixTuple_apply {Ω : Type*} (Y : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω)
    (i : Fin k) : prefixTuple Y k ω i = Y i.val ω := by rfl

/-- The sub-$\sigma$-algebra $\sigma(Y_0, \dots, Y_{k-1})$ generated by the first $k$ outputs. -/
@[instance_reducible]
def prefixSigma {Ω : Type*} (Y : ℕ → Ω → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (prefixTuple Y k) inferInstance
theorem prefixSigma_def {Ω : Type*} (Y : ℕ → Ω → ℝ) (k : ℕ) :
    prefixSigma Y k = MeasurableSpace.comap (prefixTuple Y k) inferInstance := by rfl

/-- If each $Y_i$ ($i < k$) is measurable, then `prefixSigma Y k` is a sub-$\sigma$-algebra of the
ambient measurable space on $\Omega$. -/
theorem prefixSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {Y : ℕ → Ω → ℝ} {k : ℕ}
    (hY : ∀ i < k, Measurable (Y i)) : prefixSigma Y k ≤ mΩ := by
  have hm : Measurable (prefixTuple Y k) := measurable_pi_iff.mpr fun i ↦ hY i.val i.isLt
  exact hm.comap_le

/-- At $k = 0$, `prefixSigma Y 0` is the trivial $\sigma$-algebra $\bot$. -/
@[simp, grind =] theorem prefixSigma_zero {Ω : Type*} (Y : ℕ → Ω → ℝ) : prefixSigma Y 0 = ⊥ := by
  have h : prefixTuple Y 0 = fun _ ↦ Fin.elim0 := by ext ω i; exact Fin.elim0 i
  rw [prefixSigma_def, h, MeasurableSpace.comap_const]

/-- Coupled recursive construction of Butman's linear estimation-error feedback coding scheme
$(X_k, Y_k)$ on $(\Omega, P)$ driven by message $\Theta$, noise sequence $V$, and gains $g$:
$X_0 = g_0 \Theta$, $X_{k+1} = g_{k+1} (\Theta - \mathbb{E}[\Theta \mid Y_0, \dots, Y_k])$, and
$Y_k = X_k + V_k$. -/
noncomputable def butmanPrefixPair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) :
    (k : ℕ) → (Fin k → Ω → ℝ) × (Fin k → Ω → ℝ)
  | 0 => (Fin.elim0, Fin.elim0)
  | k + 1 =>
    let prev := butmanPrefixPair P Θ V g k
    let mPrev : MeasurableSpace Ω :=
      MeasurableSpace.comap (fun ω (i : Fin k) ↦ prev.2 i ω) inferInstance
    let Xk : Ω → ℝ :=
      if k = 0 then fun ω ↦ g 0 * Θ ω else fun ω ↦ g k * (Θ ω - P[Θ | mPrev] ω)
    (Fin.snoc prev.1 Xk, Fin.snoc prev.2 (fun ω ↦ Xk ω + V k ω))

/-- Channel input process $X_k$ of Butman's linear feedback coding scheme on $(\Omega, P)$. -/
noncomputable def butmanInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) (k : ℕ) : Ω → ℝ :=
  (butmanPrefixPair P Θ V g (k + 1)).1 (Fin.last k)

/-- Channel output process $Y_k = X_k + V_k$ of Butman's linear feedback coding scheme on
$(\Omega, P)$. -/
noncomputable def butmanOutput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) (k : ℕ) : Ω → ℝ :=
  (butmanPrefixPair P Θ V g (k + 1)).2 (Fin.last k)

/-- Conditional mean estimate $\widehat{\Theta}_k = \mathbb{E}[\Theta \mid Y_0, \dots, Y_k]$
after observing outputs up to step $k$. -/
noncomputable def butmanEstMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) (k : ℕ) : Ω → ℝ :=
  P[Θ | prefixSigma (butmanOutput P Θ V g) (k + 1)]
theorem butmanEstMean_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) (k : ℕ) :
    butmanEstMean P Θ V g k = P[Θ | prefixSigma (butmanOutput P Θ V g) (k + 1)] := by rfl

/-- Output innovations process $I_0 = Y_0$ and
$I_{k+1} = Y_{k+1} - \mathbb{E}[Y_{k+1} \mid Y_0, \dots, Y_k]$. -/
noncomputable def butmanInnov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) : ℕ → Ω → ℝ
  | 0 => butmanOutput P Θ V g 0
  | k + 1 => fun ω ↦
      butmanOutput P Θ V g (k + 1) ω -
        P[butmanOutput P Θ V g (k + 1) | prefixSigma (butmanOutput P Θ V g) (k + 1)] ω
theorem butmanInnov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) :
    butmanInnov P Θ V g = fun k ↦ match k with
      | 0 => butmanOutput P Θ V g 0
      | k + 1 => fun ω ↦
          butmanOutput P Θ V g (k + 1) ω -
            P[butmanOutput P Θ V g (k + 1) | prefixSigma (butmanOutput P Θ V g) (k + 1)] ω := by
  rfl
@[simp, grind =] theorem butmanInnov_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) :
    butmanInnov P Θ V g 0 = butmanOutput P Θ V g 0 := by rfl
@[simp, grind =] theorem butmanInnov_succ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) (k : ℕ) (ω : Ω) :
    butmanInnov P Θ V g (k + 1) ω =
      butmanOutput P Θ V g (k + 1) ω -
        P[butmanOutput P Θ V g (k + 1) | prefixSigma (butmanOutput P Θ V g) (k + 1)] ω := by rfl

private theorem butmanPrefixPair_snd_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) :
    ∀ (m : ℕ) (i : Fin m),
      (butmanPrefixPair P Θ V g m).2 i = butmanOutput P Θ V g i.val := by
  intro m; induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    intro i; refine Fin.lastCases ?_ ?_ i
    · rfl
    · intro j; simp only [butmanPrefixPair, Fin.snoc_castSucc, Fin.val_castSucc]; exact ih j

@[simp, grind =] theorem butmanInput_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) (ω : Ω) :
    butmanInput P Θ V g 0 ω = g 0 * Θ ω := by
  simp only [butmanInput, butmanPrefixPair, Fin.snoc_last, ↓reduceIte]

@[simp, grind =] theorem butmanInput_succ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) (k : ℕ) (ω : Ω) :
    butmanInput P Θ V g (k + 1) ω = g (k + 1) * (Θ ω - butmanEstMean P Θ V g k ω) := by
  have hcomap :
      MeasurableSpace.comap
          (fun ω' (i : Fin (k + 1)) ↦ (butmanPrefixPair P Θ V g (k + 1)).2 i ω') inferInstance =
        prefixSigma (butmanOutput P Θ V g) (k + 1) := by
    rw [prefixSigma_def]; congr 1; ext ω' i
    exact congr_fun (butmanPrefixPair_snd_eq P Θ V g (k + 1) i) ω'
  simp only [butmanInput, butmanPrefixPair, Fin.snoc_last, Nat.succ_ne_zero, ↓reduceIte,
    butmanEstMean]
  exact congr_arg (fun m ↦ g (k + 1) * (Θ ω - P[Θ | m] ω)) hcomap

@[simp, grind =] theorem butmanOutput_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) (k : ℕ) (ω : Ω) :
    butmanOutput P Θ V g k ω = butmanInput P Θ V g k ω + V k ω := by
  simp only [butmanOutput, butmanInput, butmanPrefixPair, Fin.snoc_last]

/-! ### Scalar Kalman Error-Variance, Innovation-Variance, Power, and Rate Recursions -/

/-- Recursive scalar mean-square estimation error $\Sigma_k$:
$\Sigma_0 = \frac{K_\Theta K_{V_1}}{g_0^2 K_\Theta + K_{V_1}}$ and
$\Sigma_{k+1} = \frac{K_{W_{k+1}} \Sigma_k}{(g_{k+1} - c_{k+1} g_k)^2 \Sigma_k + K_{W_{k+1}}}$. -/
noncomputable def mseRec (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) : ℕ → ℝ
  | 0 => (KΘ * KV₁) / (g 0 ^ 2 * KΘ + KV₁)
  | k + 1 =>
      let prev := mseRec KΘ KV₁ KW c g k
      (KW (k + 1) * prev) / ((g (k + 1) - c (k + 1) * g k) ^ 2 * prev + KW (k + 1))
theorem mseRec_def (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) :
    mseRec KΘ KV₁ KW c g = Nat.rec ((KΘ * KV₁) / (g 0 ^ 2 * KΘ + KV₁))
      (fun k prev ↦
        (KW (k + 1) * prev) / ((g (k + 1) - c (k + 1) * g k) ^ 2 * prev + KW (k + 1))) := by
  ext k; induction k with
  | zero => rfl
  | succ k ih => simp [mseRec, ih]
@[simp, grind =] theorem mseRec_zero (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) :
    mseRec KΘ KV₁ KW c g 0 = (KΘ * KV₁) / (g 0 ^ 2 * KΘ + KV₁) := by rfl
@[simp, grind =] theorem mseRec_succ (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (k : ℕ) :
    mseRec KΘ KV₁ KW c g (k + 1) =
      (KW (k + 1) * mseRec KΘ KV₁ KW c g k) /
        ((g (k + 1) - c (k + 1) * g k) ^ 2 * mseRec KΘ KV₁ KW c g k + KW (k + 1)) := by rfl

/-- Strict positivity of `mseRec` when $K_\Theta > 0$, $K_{V_1} > 0$, and $K_{W_{k+1}} > 0$. -/
theorem mseRec_pos {KΘ KV₁ : ℝ} {KW c g : ℕ → ℝ} (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁)
    (hKW : ∀ k, 0 < KW (k + 1)) (k : ℕ) : 0 < mseRec KΘ KV₁ KW c g k := by
  induction k with
  | zero =>
    rw [mseRec_zero]
    exact div_pos (mul_pos hKΘ hKV₁)
      (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hKΘ.le) hKV₁)
  | succ k ih =>
    rw [mseRec_succ]
    exact div_pos (mul_pos (hKW k) ih)
      (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) ih.le) (hKW k))

/-- Nonnegativity of `mseRec` under positive message and noise variances. -/
theorem mseRec_nonneg {KΘ KV₁ : ℝ} {KW c g : ℕ → ℝ} (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁)
    (hKW : ∀ k, 0 < KW (k + 1)) (k : ℕ) : 0 ≤ mseRec KΘ KV₁ KW c g k :=
  (mseRec_pos hKΘ hKV₁ hKW k).le

/-- Recursive innovation variance $K_{I_k}$: $K_{I_0} = g_0^2 K_\Theta + K_{V_1}$ and
$K_{I_{k+1}} = (g_{k+1} - c_{k+1} g_k)^2 \Sigma_k + K_{W_{k+1}}$. -/
noncomputable def innovVarRec (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 0 ^ 2 * KΘ + KV₁
  | k + 1 => (g (k + 1) - c (k + 1) * g k) ^ 2 * mseRec KΘ KV₁ KW c g k + KW (k + 1)
theorem innovVarRec_def (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) :
    innovVarRec KΘ KV₁ KW c g = fun k ↦ match k with
      | 0 => g 0 ^ 2 * KΘ + KV₁
      | k + 1 => (g (k + 1) - c (k + 1) * g k) ^ 2 * mseRec KΘ KV₁ KW c g k + KW (k + 1) := by
  rfl
@[simp, grind =] theorem innovVarRec_zero (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) :
    innovVarRec KΘ KV₁ KW c g 0 = g 0 ^ 2 * KΘ + KV₁ := by rfl
@[simp, grind =] theorem innovVarRec_succ (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (k : ℕ) :
    innovVarRec KΘ KV₁ KW c g (k + 1) =
      (g (k + 1) - c (k + 1) * g k) ^ 2 * mseRec KΘ KV₁ KW c g k + KW (k + 1) := by rfl

/-- Strict positivity of `innovVarRec` under positive message and noise variances. -/
theorem innovVarRec_pos {KΘ KV₁ : ℝ} {KW c g : ℕ → ℝ} (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁)
    (hKW : ∀ k, 0 < KW (k + 1)) (k : ℕ) : 0 < innovVarRec KΘ KV₁ KW c g k := by
  cases k with
  | zero =>
    rw [innovVarRec_zero]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hKΘ.le) hKV₁
  | succ k =>
    rw [innovVarRec_succ]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sq_nonneg _) (mseRec_nonneg hKΘ hKV₁ hKW k)) (hKW k)

/-- Recursive Kalman innovation gain multiplying $I_k$ in the conditional mean update:
$\frac{g_0 K_\Theta}{K_{I_0}}$ at step $0$ and
$\frac{(g_{k+1} - c_{k+1} g_k) \Sigma_k}{K_{I_{k+1}}}$ at step $k + 1$. -/
noncomputable def kalmanGainRec (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) : ℕ → ℝ
  | 0 => (g 0 * KΘ) / innovVarRec KΘ KV₁ KW c g 0
  | k + 1 =>
      ((g (k + 1) - c (k + 1) * g k) * mseRec KΘ KV₁ KW c g k) /
        innovVarRec KΘ KV₁ KW c g (k + 1)
theorem kalmanGainRec_def (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) :
    kalmanGainRec KΘ KV₁ KW c g = fun k ↦ match k with
      | 0 => (g 0 * KΘ) / innovVarRec KΘ KV₁ KW c g 0
      | k + 1 =>
          ((g (k + 1) - c (k + 1) * g k) * mseRec KΘ KV₁ KW c g k) /
            innovVarRec KΘ KV₁ KW c g (k + 1) := by rfl
@[simp, grind =] theorem kalmanGainRec_zero (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) :
    kalmanGainRec KΘ KV₁ KW c g 0 = (g 0 * KΘ) / (g 0 ^ 2 * KΘ + KV₁) := by rfl
@[simp, grind =] theorem kalmanGainRec_succ (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (k : ℕ) :
    kalmanGainRec KΘ KV₁ KW c g (k + 1) =
      ((g (k + 1) - c (k + 1) * g k) * mseRec KΘ KV₁ KW c g k) /
        ((g (k + 1) - c (k + 1) * g k) ^ 2 * mseRec KΘ KV₁ KW c g k + KW (k + 1)) := by rfl

/-- Per-step transmit power $\kappa_k = \mathbb{E}[X_k^2]$ under Butman's scheme:
$\kappa_0 = g_0^2 K_\Theta$ and $\kappa_{k+1} = g_{k+1}^2 \Sigma_k$. -/
noncomputable def stepPowerRec (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 0 ^ 2 * KΘ
  | k + 1 => g (k + 1) ^ 2 * mseRec KΘ KV₁ KW c g k
theorem stepPowerRec_def (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) :
    stepPowerRec KΘ KV₁ KW c g = fun k ↦ match k with
      | 0 => g 0 ^ 2 * KΘ | k + 1 => g (k + 1) ^ 2 * mseRec KΘ KV₁ KW c g k := by rfl
@[simp, grind =] theorem stepPowerRec_zero (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) :
    stepPowerRec KΘ KV₁ KW c g 0 = g 0 ^ 2 * KΘ := by rfl
@[simp, grind =] theorem stepPowerRec_succ (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (k : ℕ) :
    stepPowerRec KΘ KV₁ KW c g (k + 1) = g (k + 1) ^ 2 * mseRec KΘ KV₁ KW c g k := by rfl

/-- Closed-form mutual information expression for $n$ channel uses of Butman's scheme:
$0$ for $n = 0$, and
$\frac{1}{2}\log\frac{g_0^2 K_\Theta + K_{V_1}}{K_{V_1}} +
  \frac{1}{2}\sum_{k=0}^{n-2}
    \log\frac{(g_{k+1} - c_{k+1} g_k)^2 \Sigma_k + K_{W_{k+1}}}{K_{W_{k+1}}}$ for $n \ge 1$. -/
noncomputable def butmanMutualInfoFormula (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
        2⁻¹ * ∑ k ∈ Finset.range n,
          Real.log (((g (k + 1) - c (k + 1) * g k) ^ 2 *
            mseRec KΘ KV₁ KW c g k + KW (k + 1)) / KW (k + 1))
theorem butmanMutualInfoFormula_def (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) :
    butmanMutualInfoFormula KΘ KV₁ KW c g = fun m ↦ match m with
      | 0 => 0
      | n + 1 =>
          2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
            2⁻¹ * ∑ k ∈ Finset.range n,
              Real.log (((g (k + 1) - c (k + 1) * g k) ^ 2 *
                mseRec KΘ KV₁ KW c g k + KW (k + 1)) / KW (k + 1)) := by rfl
@[simp, grind =] theorem butmanMutualInfoFormula_zero (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) :
    butmanMutualInfoFormula KΘ KV₁ KW c g 0 = 0 := by rfl
@[simp, grind =] theorem butmanMutualInfoFormula_succ (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (n : ℕ) :
    butmanMutualInfoFormula KΘ KV₁ KW c g (n + 1) =
      2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
        2⁻¹ * ∑ k ∈ Finset.range n,
          Real.log (((g (k + 1) - c (k + 1) * g k) ^ 2 *
            mseRec KΘ KV₁ KW c g k + KW (k + 1)) / KW (k + 1)) := by rfl

/-! ### General Causal Linear Feedback Strategies and Extremal Rate Functionals -/

/-- A pair of $n$-step processes $(X, Y)$ is generated by a general causal linear feedback
coding strategy without initial state if $X_k = a_k \Theta + \sum_{j < k} \beta_{k, j} Y_j$ and
$Y_k = X_k + V_k$ for all $k < n$. -/
def IsCausalLinearFeedback {Ω : Type*} (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ)
    (X Y : Fin n → Ω → ℝ) : Prop :=
  ∃ (a : Fin n → ℝ) (β : (k : Fin n) → Fin k.val → ℝ),
    (∀ (k : Fin n) (ω : Ω),
      X k ω = a k * Θ ω + ∑ j : Fin k.val, β k j * Y ⟨j.val, j.isLt.trans k.isLt⟩ ω) ∧
    ∀ (k : Fin n) (ω : Ω), Y k ω = X k ω + V k.val ω
@[simp, grind =] theorem isCausalLinearFeedback_iff {Ω : Type*} (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ)
    (n : ℕ) (X Y : Fin n → Ω → ℝ) :
    IsCausalLinearFeedback Θ V n X Y ↔
      ∃ (a : Fin n → ℝ) (β : (k : Fin n) → Fin k.val → ℝ),
        (∀ (k : Fin n) (ω : Ω),
          X k ω = a k * Θ ω + ∑ j : Fin k.val, β k j * Y ⟨j.val, j.isLt.trans k.isLt⟩ ω) ∧
        ∀ (k : Fin n) (ω : Ω), Y k ω = X k ω + V k.val ω := by rfl

/-- A pair of $n$-step processes $(X, Y)$ is generated by a general causal linear feedback
coding strategy with known deterministic initial state $v_0 \in \mathbb{R}$ if
$X_k = \alpha_k v_0 + a_k \Theta + \sum_{j < k} \beta_{k, j} Y_j$ and $Y_k = X_k + V_k$. -/
def IsCausalLinearFeedbackWithInit {Ω : Type*} (v₀ : ℝ) (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ)
    (X Y : Fin n → Ω → ℝ) : Prop :=
  ∃ (α a : Fin n → ℝ) (β : (k : Fin n) → Fin k.val → ℝ),
    (∀ (k : Fin n) (ω : Ω),
      X k ω = α k * v₀ + a k * Θ ω +
        ∑ j : Fin k.val, β k j * Y ⟨j.val, j.isLt.trans k.isLt⟩ ω) ∧
    ∀ (k : Fin n) (ω : Ω), Y k ω = X k ω + V k.val ω
@[simp, grind =] theorem isCausalLinearFeedbackWithInit_iff {Ω : Type*} (v₀ : ℝ) (Θ : Ω → ℝ)
    (V : ℕ → Ω → ℝ) (n : ℕ) (X Y : Fin n → Ω → ℝ) :
    IsCausalLinearFeedbackWithInit v₀ Θ V n X Y ↔
      ∃ (α a : Fin n → ℝ) (β : (k : Fin n) → Fin k.val → ℝ),
        (∀ (k : Fin n) (ω : Ω),
          X k ω = α k * v₀ + a k * Θ ω +
            ∑ j : Fin k.val, β k j * Y ⟨j.val, j.isLt.trans k.isLt⟩ ω) ∧
        ∀ (k : Fin n) (ω : Ω), Y k ω = X k ω + V k.val ω := by rfl

/-- Supremum of mutual information $I(\Theta; Y^n)$ over all $n$-step causal linear feedback
coding schemes without initial state satisfying $\frac{1}{n}\sum_{k=0}^{n-1} \mathbb{E}[X_k^2]
\le \kappa$. -/
noncomputable def maxMutualInfoLinearTotal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ) (κ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (X Y : Fin n → Ω → ℝ), IsCausalLinearFeedback Θ V n X Y ∧
    (1 / (n : ℝ)) * (∑ k : Fin n, ∫ ω, (X k ω) ^ 2 ∂P) ≤ κ ∧
    r = (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal}
theorem maxMutualInfoLinearTotal_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ) (κ : ℝ) :
    maxMutualInfoLinearTotal P Θ V n κ =
      sSup {r : ℝ | ∃ (X Y : Fin n → Ω → ℝ), IsCausalLinearFeedback Θ V n X Y ∧
        (1 / (n : ℝ)) * (∑ k : Fin n, ∫ ω, (X k ω) ^ 2 ∂P) ≤ κ ∧
        r = (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal} := by rfl

/-- Supremum of mutual information $I(\Theta; Y^n)$ over all $n$-step causal linear feedback
coding schemes without initial state satisfying $\mathbb{E}[X_k^2] \le \kappa_k$ for $k < n$. -/
noncomputable def maxMutualInfoLinearPointwise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ) (κ : Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (X Y : Fin n → Ω → ℝ), IsCausalLinearFeedback Θ V n X Y ∧
    (∀ k : Fin n, (∫ ω, (X k ω) ^ 2 ∂P) ≤ κ k) ∧
    r = (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal}
theorem maxMutualInfoLinearPointwise_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ) (κ : Fin n → ℝ) :
    maxMutualInfoLinearPointwise P Θ V n κ =
      sSup {r : ℝ | ∃ (X Y : Fin n → Ω → ℝ), IsCausalLinearFeedback Θ V n X Y ∧
        (∀ k : Fin n, (∫ ω, (X k ω) ^ 2 ∂P) ≤ κ k) ∧
        r = (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal} := by rfl

/-- Supremum of mutual information $I(\Theta; Y^n \mid V_0 = v_0)$ over all $n$-step causal linear
feedback coding schemes with known initial state $v_0$ satisfying
$\frac{1}{n}\sum_{k=0}^{n-1} \mathbb{E}[X_k^2] \le \kappa$. -/
noncomputable def maxMutualInfoLinearTotalWithInit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v₀ : ℝ) (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ) (κ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (X Y : Fin n → Ω → ℝ), IsCausalLinearFeedbackWithInit v₀ Θ V n X Y ∧
    (1 / (n : ℝ)) * (∑ k : Fin n, ∫ ω, (X k ω) ^ 2 ∂P) ≤ κ ∧
    r = (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal}
theorem maxMutualInfoLinearTotalWithInit_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v₀ : ℝ) (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ) (κ : ℝ) :
    maxMutualInfoLinearTotalWithInit P v₀ Θ V n κ =
      sSup {r : ℝ | ∃ (X Y : Fin n → Ω → ℝ), IsCausalLinearFeedbackWithInit v₀ Θ V n X Y ∧
        (1 / (n : ℝ)) * (∑ k : Fin n, ∫ ω, (X k ω) ^ 2 ∂P) ≤ κ ∧
        r = (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal} := by rfl

/-- Supremum of mutual information $I(\Theta; Y^n \mid V_0 = v_0)$ over all $n$-step causal linear
feedback coding schemes with known initial state $v_0$ satisfying $\mathbb{E}[X_k^2] \le \kappa_k$
for all $k < n$. -/
noncomputable def maxMutualInfoLinearPointwiseWithInit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (v₀ : ℝ) (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ) (κ : Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (X Y : Fin n → Ω → ℝ), IsCausalLinearFeedbackWithInit v₀ Θ V n X Y ∧
    (∀ k : Fin n, (∫ ω, (X k ω) ^ 2 ∂P) ≤ κ k) ∧
    r = (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal}
theorem maxMutualInfoLinearPointwiseWithInit_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (v₀ : ℝ) (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ) (κ : Fin n → ℝ) :
    maxMutualInfoLinearPointwiseWithInit P v₀ Θ V n κ =
      sSup {r : ℝ | ∃ (X Y : Fin n → Ω → ℝ), IsCausalLinearFeedbackWithInit v₀ Θ V n X Y ∧
        (∀ k : Fin n, (∫ ω, (X k ω) ^ 2 ∂P) ≤ κ k) ∧
        r = (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal} := by rfl

/-- Normalized per-unit-time extremal rate $\frac{1}{n} I(\Theta; Y^n)$ over $n$-step causal
linear feedback coding schemes without initial state under total average power constraint
$\kappa$. -/
noncomputable def rateLinearTotal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ) (κ : ℝ) : ℝ :=
  (1 / (n : ℝ)) * maxMutualInfoLinearTotal P Θ V n κ
theorem rateLinearTotal_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) :
    rateLinearTotal P Θ V =
      fun (n : ℕ) (κ : ℝ) ↦ (1 / (n : ℝ)) * maxMutualInfoLinearTotal P Θ V n κ := by rfl
@[simp, grind =] theorem rateLinearTotal_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ) (κ : ℝ) :
    rateLinearTotal P Θ V n κ = (1 / (n : ℝ)) * maxMutualInfoLinearTotal P Θ V n κ := by rfl

/-- Normalized per-unit-time extremal rate $\frac{1}{n} I(\Theta; Y^n \mid V_0 = v_0)$ over
$n$-step causal linear feedback coding schemes with fixed initial state $v_0$ under total average
power constraint $\kappa$. -/
noncomputable def rateLinearTotalWithInit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v₀ : ℝ) (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ) (κ : ℝ) : ℝ :=
  (1 / (n : ℝ)) * maxMutualInfoLinearTotalWithInit P v₀ Θ V n κ
theorem rateLinearTotalWithInit_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v₀ : ℝ) (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) :
    rateLinearTotalWithInit P v₀ Θ V =
      fun (n : ℕ) (κ : ℝ) ↦ (1 / (n : ℝ)) * maxMutualInfoLinearTotalWithInit P v₀ Θ V n κ := by rfl
@[simp, grind =] theorem rateLinearTotalWithInit_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (v₀ : ℝ) (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (n : ℕ) (κ : ℝ) :
    rateLinearTotalWithInit P v₀ Θ V n κ =
      (1 / (n : ℝ)) * maxMutualInfoLinearTotalWithInit P v₀ Θ V n κ := by rfl

/-! ### Butman's Sign Strategy and Optimization Problems `(B1)`, `(B2)`, `(P1)`, `(P2)` -/

/-- Butman's sign-alternating gain condition $\mathrm{sgn}(g_{k+1}) = -\mathrm{sgn}(c\,g_k)$
for steps $1 \le k + 1 < n$, formalized using `Real.sign`. -/
def IsButmanSignStrategy (c : ℝ) (n : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ k, k + 1 < n → Real.sign (g (k + 1)) = -Real.sign (c * g k)
@[simp, grind =] theorem isButmanSignStrategy_iff (c : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    IsButmanSignStrategy c n g ↔
      ∀ k, k + 1 < n → Real.sign (g (k + 1)) = -Real.sign (c * g k) := by rfl

/-- Time-invariant specialization of `mseRec` for unit message variance $K_\Theta = 1$ and
stationary innovation variance $K_{W_t} = K_W$. -/
noncomputable def butmanMse (KW c : ℝ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k
theorem butmanMse_def (KW c : ℝ) (g : ℕ → ℝ) :
    butmanMse KW c g = mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g := by rfl
@[simp, grind =] theorem butmanMse_apply (KW c : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    butmanMse KW c g k = mseRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k := by rfl

/-- Time-invariant per-step power $\kappa_k$ for $K_\Theta = 1$ and $K_{W_t} = K_W$. -/
noncomputable def butmanStepPower (KW c : ℝ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  stepPowerRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k
theorem butmanStepPower_def (KW c : ℝ) (g : ℕ → ℝ) :
    butmanStepPower KW c g = stepPowerRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g := by rfl
@[simp, grind =] theorem butmanStepPower_apply (KW c : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    butmanStepPower KW c g k = stepPowerRec 1 KW (fun _ ↦ KW) (fun _ ↦ c) g k := by rfl

/-- Gain-ratio recursion $\chi_{k+2}$ under Butman's constant-step-power assumption `(B2)`:
$\chi_2 = \sqrt{1 + \kappa / K_W}$ at index $0$, and
$\chi_{k+3} = \sqrt{1 + (1 + |c| / \chi_{k+2})^2 (\kappa / K_W)}$ at index $k + 1$. -/
noncomputable def butmanB2Chi (KW c κ : ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (1 + κ / KW)
  | k + 1 =>
      let prev := butmanB2Chi KW c κ k
      Real.sqrt (1 + (1 + |c| / prev) ^ 2 * (κ / KW))
theorem butmanB2Chi_def (KW c κ : ℝ) :
    butmanB2Chi KW c κ = Nat.rec (Real.sqrt (1 + κ / KW))
      (fun _ prev ↦ Real.sqrt (1 + (1 + |c| / prev) ^ 2 * (κ / KW))) := by
  ext k; induction k with
  | zero => rfl
  | succ k ih => simp [butmanB2Chi, ih]
@[simp, grind =] theorem butmanB2Chi_zero (KW c κ : ℝ) :
    butmanB2Chi KW c κ 0 = Real.sqrt (1 + κ / KW) := by rfl
@[simp, grind =] theorem butmanB2Chi_succ (KW c κ : ℝ) (k : ℕ) :
    butmanB2Chi KW c κ (k + 1) =
      Real.sqrt (1 + (1 + |c| / butmanB2Chi KW c κ k) ^ 2 * (κ / KW)) := by rfl

/-- Per-unit-time rate $\frac{1}{n} C_n^{L, B2}(\kappa, v_0)$ of Butman's constant-step-power
sign-alternating coding scheme `(B2)`: $0$ at $n = 0$, and
$\frac{1}{2n}\log(1 + \frac{\kappa}{K_W}) +
  \frac{1}{2n}\sum_{k=0}^{n-2}\log(1 + (1 + \frac{|c|}{\chi_{k+2}})^2 \frac{\kappa}{K_W})$
for blocklength $n \ge 1$. -/
noncomputable def butmanB2Rate (KW c κ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      (1 / (2 * ((n + 1 : ℕ) : ℝ))) * Real.log (1 + κ / KW) +
        (1 / (2 * ((n + 1 : ℕ) : ℝ))) * ∑ k ∈ Finset.range n,
          Real.log (1 + (1 + |c| / butmanB2Chi KW c κ k) ^ 2 * (κ / KW))
theorem butmanB2Rate_def (KW c κ : ℝ) :
    butmanB2Rate KW c κ = fun m ↦ match m with
      | 0 => 0
      | n + 1 =>
          (1 / (2 * ((n + 1 : ℕ) : ℝ))) * Real.log (1 + κ / KW) +
            (1 / (2 * ((n + 1 : ℕ) : ℝ))) * ∑ k ∈ Finset.range n,
              Real.log (1 + (1 + |c| / butmanB2Chi KW c κ k) ^ 2 * (κ / KW)) := by rfl
@[simp, grind =] theorem butmanB2Rate_zero (KW c κ : ℝ) : butmanB2Rate KW c κ 0 = 0 := by rfl
@[simp, grind =] theorem butmanB2Rate_succ (KW c κ : ℝ) (n : ℕ) :
    butmanB2Rate KW c κ (n + 1) =
      (1 / (2 * ((n + 1 : ℕ) : ℝ))) * Real.log (1 + κ / KW) +
        (1 / (2 * ((n + 1 : ℕ) : ℝ))) * ∑ k ∈ Finset.range n,
          Real.log (1 + (1 + |c| / butmanB2Chi KW c κ k) ^ 2 * (κ / KW)) := by rfl

/-- Unrestricted per-unit-time rate problem `(P1)` maximizing $\frac{1}{n} I(\Theta; Y^n \mid v_0)$
over all gain sequences $g_0, \dots, g_{n-1}$ subject to
$\frac{1}{n}\sum_{k=0}^{n-1} \kappa_k \le \kappa$. -/
noncomputable def butmanP1Rate (KW c κ : ℝ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ g : ℕ → ℝ,
    (1 / (n : ℝ)) * (∑ k ∈ Finset.range n, butmanStepPower KW c g k) ≤ κ ∧
    r = (1 / (n : ℝ)) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n}
theorem butmanP1Rate_def (KW c κ : ℝ) (n : ℕ) :
    butmanP1Rate KW c κ n =
      sSup {r : ℝ | ∃ g : ℕ → ℝ,
        (1 / (n : ℝ)) * (∑ k ∈ Finset.range n, butmanStepPower KW c g k) ≤ κ ∧
        r = (1 / (n : ℝ)) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n} := by rfl

/-- Unrestricted constant-step-power per-unit-time rate problem `(P2)` maximizing
$\frac{1}{n} I(\Theta; Y^n \mid v_0)$ over all gain sequences $g_0, \dots, g_{n-1}$ subject to
$\kappa_k = \kappa$ for all $k < n$. -/
noncomputable def butmanP2Rate (KW c κ : ℝ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ g : ℕ → ℝ, (∀ k < n, butmanStepPower KW c g k = κ) ∧
    r = (1 / (n : ℝ)) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n}
theorem butmanP2Rate_def (KW c κ : ℝ) (n : ℕ) :
    butmanP2Rate KW c κ n =
      sSup {r : ℝ | ∃ g : ℕ → ℝ, (∀ k < n, butmanStepPower KW c g k = κ) ∧
        r = (1 / (n : ℝ)) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n} := by rfl

/-- Sign-restricted per-unit-time rate problem `(B1)` with average power constraint
$\frac{1}{n}\sum_{k=0}^{n-1} \kappa_k \le \kappa$. -/
noncomputable def butmanB1Rate (KW c κ : ℝ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ g : ℕ → ℝ, IsButmanSignStrategy c n g ∧
    (1 / (n : ℝ)) * (∑ k ∈ Finset.range n, butmanStepPower KW c g k) ≤ κ ∧
    r = (1 / (n : ℝ)) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n}
theorem butmanB1Rate_def (KW c κ : ℝ) (n : ℕ) :
    butmanB1Rate KW c κ n =
      sSup {r : ℝ | ∃ g : ℕ → ℝ, IsButmanSignStrategy c n g ∧
        (1 / (n : ℝ)) * (∑ k ∈ Finset.range n, butmanStepPower KW c g k) ≤ κ ∧
        r = (1 / (n : ℝ)) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g n} := by rfl

/-- Positive root predicate for Butman's quartic polynomial
$\chi^4 - \chi^2 - \frac{\kappa}{K_W}(\chi + |c|)^2 = 0$. -/
def IsButmanQuarticRoot (KW c κ χ : ℝ) : Prop :=
  0 < χ ∧ χ ^ 4 - χ ^ 2 - (κ / KW) * (χ + |c|) ^ 2 = 0
@[simp, grind =] theorem isButmanQuarticRoot_iff (KW c κ χ : ℝ) :
    IsButmanQuarticRoot KW c κ χ ↔
      0 < χ ∧ χ ^ 4 - χ ^ 2 - (κ / KW) * (χ + |c|) ^ 2 = 0 := by rfl

/-- Butman's asymptotic rate expression $\frac{1}{2}\log(\chi^2)$ as a function of $\chi$. -/
noncomputable def butmanRateOfChi (χ : ℝ) : ℝ := 2⁻¹ * Real.log (χ ^ 2)
theorem butmanRateOfChi_def : butmanRateOfChi = fun χ ↦ 2⁻¹ * Real.log (χ ^ 2) := by rfl
@[simp, grind =] theorem butmanRateOfChi_apply (χ : ℝ) :
    butmanRateOfChi χ = 2⁻¹ * Real.log (χ ^ 2) := by rfl

/-- Truncated nonnegative Butman rate expression $\frac{1}{2}\log\max\{1, \chi^2\}$. -/
noncomputable def butmanTruncatedRateOfChi (χ : ℝ) : ℝ := 2⁻¹ * Real.log (max 1 (χ ^ 2))
theorem butmanTruncatedRateOfChi_def :
    butmanTruncatedRateOfChi = fun χ ↦ 2⁻¹ * Real.log (max 1 (χ ^ 2)) := by rfl
@[simp, grind =] theorem butmanTruncatedRateOfChi_apply (χ : ℝ) :
    butmanTruncatedRateOfChi χ = 2⁻¹ * Real.log (max 1 (χ ^ 2)) := by rfl

/-! ### Canonical Gaussian Probability Space Realizations (Non-Vacuity Witnesses) -/

private theorem nontrivial_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Θ : Ω → ℝ} {KΘ : ℝ} (hKΘ : 0 < KΘ)
    (hL : HasLaw Θ (gaussianReal 0 KΘ.toNNReal) P) : Nontrivial Ω := by
  by_contra hSub
  rw [not_nontrivial_iff_subsingleton] at hSub
  obtain ⟨ω₀⟩ := P.nonempty_of_neZero
  have hConst : Θ = fun ω ↦ Θ ω₀ + (0 : Ω → ℝ) ω :=
    funext fun ω ↦ by simp [Subsingleton.elim ω ω₀]
  have hVar : Var[Θ; P] = KΘ := by
    rw [hL.variance_eq, variance_id_gaussianReal]
    exact Real.coe_toNNReal KΘ hKΘ.le
  rw [hConst, variance_const_add aestronglyMeasurable_zero, variance_zero] at hVar
  linarith

/-- For any strictly positive variances $K_\Theta > 0$, $K_{V_1} > 0$, and $K_{W_{k+1}} > 0$,
there exists a non-trivial probability space $(\Omega, P)$ carrying measurable Gaussian random
variables $(\Theta, V_{\mathrm{init}}, W)$ satisfying `IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W`. -/
theorem exists_arNoiseNoInit {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁)
    (hKW : ∀ k, 0 < KW (k + 1)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ),
      IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W := by
  let μFam : ℕ → Measure ℝ
    | 0 => gaussianReal 0 KΘ.toNNReal
    | 1 => gaussianReal 0 KV₁.toNNReal
    | k + 2 => gaussianReal 0 (KW (k + 1)).toNNReal
  have hProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (_ | _ | k) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, hMeas, hLaw, hIndep, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : ℕ ↦ ℝ) μFam
  let Θ : Ω → ℝ := X 0
  let V_init : Ω → ℝ := X 1
  let W : ℕ → Ω → ℝ | 0 => fun _ ↦ 0 | k + 1 => X (k + 2)
  have hShock : noInitShockFamily Θ V_init W = X := by
    ext idx ω; rcases idx with _ | _ | k <;> rfl
  exact ⟨Ω, mΩ, nontrivial_of_hasLaw_gaussianReal hKΘ (hLaw 0), P, hP, Θ, V_init, W,
    hKΘ, hKV₁, hKW, hMeas 0, hMeas 1, fun k ↦ hMeas (k + 2),
    hLaw 0, hLaw 1, fun k ↦ hLaw (k + 2), hShock.symm ▸ hIndep⟩

/-- For any strictly positive variances $K_\Theta > 0$ and $K_{W_k} > 0$, there exists a
non-trivial probability space $(\Omega, P)$ carrying measurable Gaussian random variables
$(\Theta, W)$ satisfying `IsARNoiseWithInit P KΘ KW Θ W`. -/
theorem exists_arNoiseWithInit {KΘ : ℝ} {KW : ℕ → ℝ} (hKΘ : 0 < KΘ) (hKW : ∀ k, 0 < KW k) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ),
      IsARNoiseWithInit P KΘ KW Θ W := by
  let μFam : ℕ → Measure ℝ
    | 0 => gaussianReal 0 KΘ.toNNReal
    | k + 1 => gaussianReal 0 (KW k).toNNReal
  have hProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (_ | k) <;> dsimp only [μFam] <;> infer_instance
  obtain ⟨Ω, mΩ, P, X, hMeas, hLaw, hIndep, hP⟩ :=
    exists_hasLaw_indepFun (fun _ : ℕ ↦ ℝ) μFam
  let Θ : Ω → ℝ := X 0
  let W : ℕ → Ω → ℝ := fun k ↦ X (k + 1)
  have hShock : withInitShockFamily Θ W = X := by
    ext idx ω; rcases idx with _ | k <;> rfl
  exact ⟨Ω, mΩ, nontrivial_of_hasLaw_gaussianReal hKΘ (hLaw 0), P, hP, Θ, W,
    hKΘ, hKW, hMeas 0, fun k ↦ hMeas (k + 1),
    hLaw 0, fun k ↦ hLaw (k + 1), hShock.symm ▸ hIndep⟩

end Papers.arxiv_2106_08610
