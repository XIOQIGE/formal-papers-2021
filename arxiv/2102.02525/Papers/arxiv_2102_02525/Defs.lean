module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Youlong Wu, "Improved
   Communication Efficiency for Distributed Mean Estimation with Side Information",
   arXiv:2102.02525 (v1), https://arxiv.org/abs/2102.02525. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Problem Setting and Chain Parameters for Distributed Mean Estimation

This module formalizes the problem setup, simultaneous message passing (SMP) protocols,
worst-case mean squared error (MSE) and squared bias functionals, client estimation chains,
and improvement regions from Liang and Wu (`arXiv:2102.02525v1`, Sections II and IV).

## Main declarations

- `empiricalMean`: Sample mean $\bar{x} = \frac{1}{n}\sum_{i=1}^n x_i$ in
  `EuclideanSpace ℝ (Fin d)`.
- `ValidDistances`: Euclidean distance constraints $\|x_i - y_i\|_2 \le \Delta_i$ and
  $\|x_i - x_j\|_2 \le \Delta_{ij}$ with nonnegativity and symmetry.
- `SMPProtocol`: Non-interactive $r$-bit simultaneous message passing protocol with shared
  randomness over a probability space `(Ω, P)`, along with `SMPProtocol.estimate` and `protocolMSE`.
- `ClientEstimator`, `worstCaseMSE`, `worstCaseSqBias`: Per-client estimators and worst-case MSE
  $\alpha_i(Q)$ and squared bias $\beta_i(Q)$ over valid inputs.
- `ClientChain`, `chainWeight`, `chainCoeffC`, `chainDistSq`: Estimation chains
  $y_{i_1} \to x_{i_1} \to \dots \to x_{i_l}$, chain weights $w_{i_t}$, growth constants
  $c_t(n)$, and recursive distance quantities $D^i_{i_l}$.
- `improvedRegion`, `pairRegionTwo`, `sharpPairRegionTwo`: Parameter regions where chain-based
  estimation is intended to improve over single-client Wyner-Ziv estimation.

## Source correspondence

- `final.tex` lines 83–143 (`\eqref{esti}`, `\eqref{eqDist}`, `\eqref{error}`): `empiricalMean`,
  `ValidDistances`, `SMPProtocol`, `protocolMSE`.
- `final.tex` lines 301–350 (`\eqref{chainS}`) and lines 447–559 (`\eqref{eqDefab}`, `\eqref{imp}`,
  `\eqref{Region2}`, Remark 4): `ClientChain`, `worstCaseMSE`, `worstCaseSqBias`, `chainDistSq`,
  `improvedRegion`, `pairRegionTwo`, `pairRegionTwo_implies_five_sq_lt`.

## Formalization Notes

- Equation (14) (`final.tex` line 499, `\eqref{imp}`) writes the length-1 base case as
  $D^i_{i_1} = \Delta_1^2$; we define `chainDistSq` with $D^i_{i_1} = \Delta_{i_1}^2$
  (matching Remark 3) and retain `rawChainDistSq` for counterexample verification.
- Equation (15) (`final.tex` line 547, `\eqref{Region2}`) omits the divisor $154$ on $c_2(n)$;
  `pairRegionTwo` preserves Equation (15) verbatim while `sharpPairRegionTwo` records the
  threshold $D^i_{i_2} < \Delta_i^2$.
-/

public section

namespace Papers.arxiv_2102_02525

open MeasureTheory Real Finset
open scoped BigOperators ENNReal

/-! ### Empirical Mean and Euclidean Distance Constraints -/

/-- The empirical mean $\bar{x} = \frac{1}{n}\sum_{i=1}^n x_i$ of $n$ vectors in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def empiricalMean {n d : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, x i

/-- Unfolding lemma for `empiricalMean`. -/
theorem empiricalMean_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    empiricalMean x = (n : ℝ)⁻¹ • ∑ i : Fin n, x i := by
  rfl

@[simp]
theorem empiricalMean_zero {n d : ℕ} :
    empiricalMean (0 : Fin n → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [empiricalMean]

/-- Euclidean distance bounds $\|x_i - y_i\|_2 \le \Delta_i$ and $\|x_i - x_j\|_2 \le \Delta_{ij}$
between client vectors $x_i$ and server side information $y_i$. -/
def ValidDistances {n d : ℕ}
    (x y : Fin n → EuclideanSpace ℝ (Fin d))
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 ≤ Δs i) ∧
  (∀ i j : Fin n, 0 ≤ Δc i j) ∧
  (∀ i j : Fin n, Δc i j = Δc j i) ∧
  (∀ i : Fin n, ‖x i - y i‖ ≤ Δs i) ∧
  (∀ i j : Fin n, ‖x i - x j‖ ≤ Δc i j)

/-- Unfolding lemma for `ValidDistances`. -/
theorem validDistances_def {n d : ℕ}
    (x y : Fin n → EuclideanSpace ℝ (Fin d))
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    ValidDistances x y Δs Δc ↔
      (∀ i : Fin n, 0 ≤ Δs i) ∧
      (∀ i j : Fin n, 0 ≤ Δc i j) ∧
      (∀ i j : Fin n, Δc i j = Δc j i) ∧
      (∀ i : Fin n, ‖x i - y i‖ ≤ Δs i) ∧
      (∀ i j : Fin n, ‖x i - x j‖ ≤ Δc i j) :=
  Iff.rfl

@[simp]
theorem validDistances_iff {n d : ℕ}
    (x y : Fin n → EuclideanSpace ℝ (Fin d))
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    ValidDistances x y Δs Δc ↔
      (∀ i : Fin n, 0 ≤ Δs i) ∧
      (∀ i j : Fin n, 0 ≤ Δc i j) ∧
      (∀ i j : Fin n, Δc i j = Δc j i) ∧
      (∀ i : Fin n, ‖x i - y i‖ ≤ Δs i) ∧
      (∀ i j : Fin n, ‖x i - x j‖ ≤ Δc i j) :=
  Iff.rfl

/-- Side-information distance parameter nonnegativity extracted from `ValidDistances`. -/
theorem ValidDistances.nonneg_side {n d : ℕ}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (h : ValidDistances x y Δs Δc) (i : Fin n) : 0 ≤ Δs i :=
  h.1 i

/-- Pairwise client distance parameter nonnegativity extracted from `ValidDistances`. -/
theorem ValidDistances.nonneg_pair {n d : ℕ}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (h : ValidDistances x y Δs Δc) (i j : Fin n) : 0 ≤ Δc i j :=
  h.2.1 i j

/-- Symmetry of pairwise distance parameters extracted from `ValidDistances`. -/
theorem ValidDistances.symm_pair {n d : ℕ}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (h : ValidDistances x y Δs Δc) (i j : Fin n) : Δc i j = Δc j i :=
  h.2.2.1 i j

/-- Side-information Euclidean distance bound $\|x_i - y_i\|_2 \le \Delta_i$. -/
theorem ValidDistances.side_le {n d : ℕ}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (h : ValidDistances x y Δs Δc) (i : Fin n) : ‖x i - y i‖ ≤ Δs i :=
  h.2.2.2.1 i

/-- Pairwise client Euclidean distance bound $\|x_i - x_j\|_2 \le \Delta_{ij}$. -/
theorem ValidDistances.pair_le {n d : ℕ}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (h : ValidDistances x y Δs Δc) (i j : Fin n) : ‖x i - x j‖ ≤ Δc i j :=
  h.2.2.2.2 i j

/-- Zero vectors always satisfy `ValidDistances` whenever the bounds are nonnegative and
symmetric, establishing non-vacuity of the feasible input set. -/
theorem validDistances_zero {n d : ℕ}
    {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (hΔs : ∀ i, 0 ≤ Δs i) (hΔc : ∀ i j, 0 ≤ Δc i j)
    (hsym : ∀ i j, Δc i j = Δc j i) :
    ValidDistances (0 : Fin n → EuclideanSpace ℝ (Fin d)) 0 Δs Δc := by
  refine ⟨hΔs, hΔc, hsym, ?_, ?_⟩ <;> simp [hΔs, hΔc]

/-- Nontrivial intended-domain witness: distinct orthonormal basis vectors in
`EuclideanSpace ℝ (Fin 2)` satisfy `ValidDistances` with tight bounds. -/
theorem validDistances_nontrivial_witness :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0, e1]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, 0]
    let Δs : Fin 2 → ℝ := fun _ ↦ 1
    let Δc : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else Real.sqrt 2
    ValidDistances x y Δs Δc := by
  intro e0 e1 x y Δs Δc
  refine ⟨fun _ ↦ zero_le_one, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · dsimp [Δc]
    split_ifs <;> positivity
  · dsimp [Δc]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  · fin_cases i
    · simp [x, y, e0, Δs]
    · simp [x, y, e1, Δs]
  · fin_cases i <;> fin_cases j
    · simp [x, Δc]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, EuclideanSpace.norm_eq, Δc, zero_ne_one,
        ↓reduceIte, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      simp [x, e0, e1]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, EuclideanSpace.norm_eq, Δc, one_ne_zero,
        ↓reduceIte, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      simp [x, e0, e1]
      norm_num
    · simp [x, Δc]

/-! ### Simultaneous Message Passing Protocols and MSE Functionals -/

/-- A non-interactive $r$-bit simultaneous message passing (SMP) protocol with shared randomness
on a measurable space `Ω`. -/
@[ext]
structure SMPProtocol (n d r : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Client $i$'s randomized $r$-bit encoder $\Psi_i(x_i, U) \in \{0, 1\}^r$. -/
  encode : Fin n → EuclideanSpace ℝ (Fin d) → Ω → (Fin r → Bool)
  /-- Server's mean decoder $\Phi(m_1, \dots, m_n, \boldsymbol{y}, U) \in \mathbb{R}^d$. -/
  decode : (Fin n → Fin r → Bool) → (Fin n → EuclideanSpace ℝ (Fin d)) → Ω →
    EuclideanSpace ℝ (Fin d)

/-- The estimated mean vector $\hat{\bar{x}}(\omega)$ produced by protocol `proto` on inputs
`(x, y)` and randomness realization `ω`. -/
def SMPProtocol.estimate {n d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (proto : SMPProtocol n d r Ω)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  proto.decode (fun i ↦ proto.encode i (x i) ω) y ω

/-- Unfolding lemma for `SMPProtocol.estimate`. -/
theorem SMPProtocol.estimate_def {n d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (proto : SMPProtocol n d r Ω)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    proto.estimate x y ω = proto.decode (fun i ↦ proto.encode i (x i) ω) y ω := by
  rfl

/-- Mean squared error $\mathcal{E}_\pi(\boldsymbol{x}, \boldsymbol{y}) =
\mathbb{E}[\|\hat{\bar{x}} - \bar{x}\|_2^2] \in [0, \infty]$ of protocol `proto` under measure `P`.
Evaluates to `⊤` whenever `proto.estimate x y` is not `AEStronglyMeasurable` or the squared error
is not integrable, preventing non-integrable or non-measurable decoders from receiving junk `0`. -/
noncomputable def protocolMSE {n d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (proto : SMPProtocol n d r Ω)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  @ite ℝ≥0∞
    (AEStronglyMeasurable (proto.estimate x y) P ∧
      Integrable (fun ω ↦ ‖proto.estimate x y ω - empiricalMean x‖ ^ 2) P)
    (Classical.propDecidable _)
    (ENNReal.ofReal (∫ ω, ‖proto.estimate x y ω - empiricalMean x‖ ^ 2 ∂P))
    ⊤

/-- Unfolding lemma for `protocolMSE`. -/
theorem protocolMSE_def {n d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (proto : SMPProtocol n d r Ω)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) :
    protocolMSE P proto x y =
      @ite ℝ≥0∞
        (AEStronglyMeasurable (proto.estimate x y) P ∧
          Integrable (fun ω ↦ ‖proto.estimate x y ω - empiricalMean x‖ ^ 2) P)
        (Classical.propDecidable _)
        (ENNReal.ofReal (∫ ω, ‖proto.estimate x y ω - empiricalMean x‖ ^ 2 ∂P))
        ⊤ := by
  rfl

/-- Evaluation of `protocolMSE` when the protocol estimate is measurable and square-integrable. -/
theorem protocolMSE_eq_ofReal {n d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {proto : SMPProtocol n d r Ω}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hm : AEStronglyMeasurable (proto.estimate x y) P)
    (hint : Integrable (fun ω ↦ ‖proto.estimate x y ω - empiricalMean x‖ ^ 2) P) :
    protocolMSE P proto x y =
      ENNReal.ofReal (∫ ω, ‖proto.estimate x y ω - empiricalMean x‖ ^ 2 ∂P) := by
  classical
  rw [protocolMSE_def, ite_eq_left ⟨hm, hint⟩]

/-- Upper bound on `protocolMSE` from measurability, integrability, and a real MSE bound. -/
theorem protocolMSE_le_ofReal {n d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {proto : SMPProtocol n d r Ω}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hm : AEStronglyMeasurable (proto.estimate x y) P)
    (hint : Integrable (fun ω ↦ ‖proto.estimate x y ω - empiricalMean x‖ ^ 2) P)
    (hle : ∫ ω, ‖proto.estimate x y ω - empiricalMean x‖ ^ 2 ∂P ≤ B) :
    protocolMSE P proto x y ≤ ENNReal.ofReal B := by
  rw [protocolMSE_eq_ofReal hm hint]
  exact ENNReal.ofReal_le_ofReal hle

/-- Characterization of a finite upper bound on `protocolMSE`: `protocolMSE P proto x y ≤ ofReal B`
forces `AEStronglyMeasurable`, square-integrability, and the real Bochner integral bound `≤ B`. -/
theorem protocolMSE_le_ofReal_iff {n d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {proto : SMPProtocol n d r Ω}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} {B : ℝ} (hB : 0 ≤ B) :
    protocolMSE P proto x y ≤ ENNReal.ofReal B ↔
      AEStronglyMeasurable (proto.estimate x y) P ∧
      Integrable (fun ω ↦ ‖proto.estimate x y ω - empiricalMean x‖ ^ 2) P ∧
      ∫ ω, ‖proto.estimate x y ω - empiricalMean x‖ ^ 2 ∂P ≤ B := by
  rw [protocolMSE_def]
  split_ifs with h
  · constructor
    · intro hle
      exact ⟨h.1, h.2, (ENNReal.ofReal_le_ofReal_iff hB).mp hle⟩
    · rintro ⟨_, _, hle⟩
      exact ENNReal.ofReal_le_ofReal hle
  · constructor
    · intro hle
      exact False.elim (ENNReal.ofReal_ne_top (top_unique hle))
    · rintro ⟨hm, hint, _⟩
      exact False.elim (h ⟨hm, hint⟩)

/-- Any non-integrable squared error yields `protocolMSE = ⊤`. -/
theorem protocolMSE_eq_top_of_not_integrable {n d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {proto : SMPProtocol n d r Ω}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : ¬ Integrable (fun ω ↦ ‖proto.estimate x y ω - empiricalMean x‖ ^ 2) P) :
    protocolMSE P proto x y = ⊤ := by
  classical
  rw [protocolMSE_def, ite_eq_right fun h' ↦ h h'.2]

/-- Nonnegativity of `protocolMSE`. -/
theorem protocolMSE_nonneg {n d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (proto : SMPProtocol n d r Ω)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ protocolMSE P proto x y :=
  zero_le

/-- A per-client vector estimator producing $\hat{x}_{Q, i}(\omega) \in \mathbb{R}^d$ for
each client $i \in [n]$ from inputs `(x, y)` and randomness `ω`. -/
@[ext]
structure ClientEstimator (n d : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Individual estimate $\hat{x}_{Q, i}(\omega)$ for client $i$. -/
  estimate : Fin n → (Fin n → EuclideanSpace ℝ (Fin d)) →
    (Fin n → EuclideanSpace ℝ (Fin d)) → Ω → EuclideanSpace ℝ (Fin d)

/-- Per-client mean squared error $\mathbb{E}[\|\hat{x}_{Q, i} - x_i\|_2^2] \in [0, \infty]$ at
input `(x, y)`, taking value `⊤` when `Q.estimate i x y` is not `AEStronglyMeasurable` or the
squared error is not integrable. -/
noncomputable def clientMSE {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Q : ClientEstimator n d Ω) (i : Fin n)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  @ite ℝ≥0∞
    (AEStronglyMeasurable (Q.estimate i x y) P ∧
      Integrable (fun ω ↦ ‖Q.estimate i x y ω - x i‖ ^ 2) P)
    (Classical.propDecidable _)
    (ENNReal.ofReal (∫ ω, ‖Q.estimate i x y ω - x i‖ ^ 2 ∂P))
    ⊤

/-- Unfolding lemma for `clientMSE`. -/
theorem clientMSE_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Q : ClientEstimator n d Ω) (i : Fin n)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) :
    clientMSE P Q i x y =
      @ite ℝ≥0∞
        (AEStronglyMeasurable (Q.estimate i x y) P ∧
          Integrable (fun ω ↦ ‖Q.estimate i x y ω - x i‖ ^ 2) P)
        (Classical.propDecidable _)
        (ENNReal.ofReal (∫ ω, ‖Q.estimate i x y ω - x i‖ ^ 2 ∂P))
        ⊤ := by
  rfl

/-- Evaluation of `clientMSE` for a measurable, square-integrable estimator. -/
theorem clientMSE_eq_ofReal {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : ClientEstimator n d Ω} {i : Fin n}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hm : AEStronglyMeasurable (Q.estimate i x y) P)
    (hint : Integrable (fun ω ↦ ‖Q.estimate i x y ω - x i‖ ^ 2) P) :
    clientMSE P Q i x y = ENNReal.ofReal (∫ ω, ‖Q.estimate i x y ω - x i‖ ^ 2 ∂P) := by
  classical
  rw [clientMSE_def, ite_eq_left ⟨hm, hint⟩]

/-- Worst-case per-client mean squared error $\alpha_i(Q) \in [0, \infty]$ over all inputs
satisfying `ValidDistances x y Δs Δc`. Non-integrable or unbounded estimators evaluate to `⊤`. -/
noncomputable def worstCaseMSE {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (Q : ClientEstimator n d Ω) (i : Fin n) : ℝ≥0∞ :=
  ⨆ (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d))
    (_ : ValidDistances x y Δs Δc), clientMSE P Q i x y

/-- Unfolding lemma for `worstCaseMSE`. -/
theorem worstCaseMSE_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (Q : ClientEstimator n d Ω) (i : Fin n) :
    worstCaseMSE P Δs Δc Q i =
      ⨆ (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d))
        (_ : ValidDistances x y Δs Δc), clientMSE P Q i x y := by
  rfl

/-- Per-client squared bias $\|\mathbb{E}[\hat{x}_{Q, i}] - x_i\|_2^2 \in [0, \infty]$ at input
`(x, y)`, taking value `⊤` when `Q.estimate i x y` is not integrable. -/
noncomputable def clientSqBias {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Q : ClientEstimator n d Ω) (i : Fin n)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  @ite ℝ≥0∞
    (Integrable (Q.estimate i x y) P)
    (Classical.propDecidable _)
    (ENNReal.ofReal (‖(∫ ω, Q.estimate i x y ω ∂P) - x i‖ ^ 2))
    ⊤

/-- Unfolding lemma for `clientSqBias`. -/
theorem clientSqBias_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Q : ClientEstimator n d Ω) (i : Fin n)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) :
    clientSqBias P Q i x y =
      @ite ℝ≥0∞
        (Integrable (Q.estimate i x y) P)
        (Classical.propDecidable _)
        (ENNReal.ofReal (‖(∫ ω, Q.estimate i x y ω ∂P) - x i‖ ^ 2))
        ⊤ := by
  rfl

/-- Evaluation of `clientSqBias` for an integrable estimator. -/
theorem clientSqBias_eq_ofReal {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : ClientEstimator n d Ω} {i : Fin n}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (Q.estimate i x y) P) :
    clientSqBias P Q i x y = ENNReal.ofReal (‖(∫ ω, Q.estimate i x y ω ∂P) - x i‖ ^ 2) := by
  classical
  rw [clientSqBias_def, ite_eq_left hint]

/-- Worst-case per-client squared bias $\beta_i(Q) \in [0, \infty]$ over all inputs satisfying
`ValidDistances x y Δs Δc`. Non-integrable or unbounded estimators evaluate to `⊤`. -/
noncomputable def worstCaseSqBias {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (Q : ClientEstimator n d Ω) (i : Fin n) : ℝ≥0∞ :=
  ⨆ (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d))
    (_ : ValidDistances x y Δs Δc), clientSqBias P Q i x y

/-- Unfolding lemma for `worstCaseSqBias`. -/
theorem worstCaseSqBias_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (Q : ClientEstimator n d Ω) (i : Fin n) :
    worstCaseSqBias P Δs Δc Q i =
      ⨆ (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin d))
        (_ : ValidDistances x y Δs Δc), clientSqBias P Q i x y := by
  rfl

/-- Upper bound on `worstCaseMSE` from uniform measurability, square-integrability, and pointwise
MSE bounds over all valid inputs. -/
theorem worstCaseMSE_le {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    {Q : ClientEstimator n d Ω} {i : Fin n} {B : ℝ}
    (hm : ∀ x y, ValidDistances x y Δs Δc → AEStronglyMeasurable (Q.estimate i x y) P)
    (hint : ∀ x y, ValidDistances x y Δs Δc →
      Integrable (fun ω ↦ ‖Q.estimate i x y ω - x i‖ ^ 2) P)
    (hb : ∀ x y, ValidDistances x y Δs Δc →
      ∫ ω, ‖Q.estimate i x y ω - x i‖ ^ 2 ∂P ≤ B) :
    worstCaseMSE P Δs Δc Q i ≤ ENNReal.ofReal B := by
  rw [worstCaseMSE_def]
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ ?_
  rw [clientMSE_eq_ofReal (hm x y hxy) (hint x y hxy)]
  exact ENNReal.ofReal_le_ofReal (hb x y hxy)

/-- Upper bound on `worstCaseSqBias` from uniform integrability and pointwise squared-bias bounds
over all valid inputs. -/
theorem worstCaseSqBias_le {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    {Q : ClientEstimator n d Ω} {i : Fin n} {B : ℝ}
    (hint : ∀ x y, ValidDistances x y Δs Δc → Integrable (Q.estimate i x y) P)
    (hb : ∀ x y, ValidDistances x y Δs Δc →
      ‖(∫ ω, Q.estimate i x y ω ∂P) - x i‖ ^ 2 ≤ B) :
    worstCaseSqBias P Δs Δc Q i ≤ ENNReal.ofReal B := by
  rw [worstCaseSqBias_def]
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ ?_
  rw [clientSqBias_eq_ofReal (hint x y hxy)]
  exact ENNReal.ofReal_le_ofReal (hb x y hxy)

/-- Evaluation of `worstCaseMSE` at any feasible pair `(x, y)`. -/
theorem clientMSE_le_worstCaseMSE {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    {Q : ClientEstimator n d Ω} {i : Fin n}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} (hxy : ValidDistances x y Δs Δc) :
    clientMSE P Q i x y ≤ worstCaseMSE P Δs Δc Q i := by
  rw [worstCaseMSE_def]
  exact le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le hxy le_rfl))

/-- Evaluation of `worstCaseMSE` at any feasible measurable square-integrable pair `(x, y)`. -/
theorem integral_norm_sq_le_worstCaseMSE {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    {Q : ClientEstimator n d Ω} {i : Fin n}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} (hxy : ValidDistances x y Δs Δc)
    (hm : AEStronglyMeasurable (Q.estimate i x y) P)
    (hint : Integrable (fun ω ↦ ‖Q.estimate i x y ω - x i‖ ^ 2) P) :
    ENNReal.ofReal (∫ ω, ‖Q.estimate i x y ω - x i‖ ^ 2 ∂P) ≤ worstCaseMSE P Δs Δc Q i := by
  rw [← clientMSE_eq_ofReal hm hint]
  exact clientMSE_le_worstCaseMSE hxy

/-- Evaluation of `worstCaseSqBias` at any feasible pair `(x, y)`. -/
theorem clientSqBias_le_worstCaseSqBias {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    {Q : ClientEstimator n d Ω} {i : Fin n}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} (hxy : ValidDistances x y Δs Δc) :
    clientSqBias P Q i x y ≤ worstCaseSqBias P Δs Δc Q i := by
  rw [worstCaseSqBias_def]
  exact le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le hxy le_rfl))

/-- Evaluation of `worstCaseSqBias` at any feasible integrable pair `(x, y)`. -/
theorem norm_sq_bias_le_worstCaseSqBias {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    {Q : ClientEstimator n d Ω} {i : Fin n}
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} (hxy : ValidDistances x y Δs Δc)
    (hint : Integrable (Q.estimate i x y) P) :
    ENNReal.ofReal (‖(∫ ω, Q.estimate i x y ω ∂P) - x i‖ ^ 2) ≤ worstCaseSqBias P Δs Δc Q i := by
  rw [← clientSqBias_eq_ofReal hint]
  exact clientSqBias_le_worstCaseSqBias hxy

/-! ### Estimation Chains, Weights, and Recursive Distance Quantities -/

/-- A directed estimation chain $\mathcal{L}_i : y_{i_1} \to x_{i_1} \to \dots \to x_{i_l}$
terminating at $x_i$ with distinct intermediate clients. -/
@[ext]
structure ClientChain (n : ℕ) (target : Fin n) where
  /-- Ordered list of client indices $[i_1, \dots, i_l]$ along the chain. -/
  nodes : List (Fin n)
  /-- Every chain has length $l \ge 1$. -/
  nonempty : nodes ≠ []
  /-- The terminal vertex of the chain is `target`. -/
  last_eq : nodes.getLast nonempty = target
  /-- Intermediate client vertices are distinct. -/
  nodup : nodes.Nodup

/-- The length $l \ge 1$ of a client estimation chain. -/
def ClientChain.length {n : ℕ} {target : Fin n} (L : ClientChain n target) : ℕ :=
  L.nodes.length

/-- Unfolding lemma for `ClientChain.length`. -/
theorem ClientChain.length_def {n : ℕ} {target : Fin n} (L : ClientChain n target) :
    L.length = L.nodes.length := by
  rfl

/-- Every client chain has strictly positive length. -/
theorem ClientChain.length_pos {n : ℕ} {target : Fin n} (L : ClientChain n target) :
    0 < L.length := by
  rw [ClientChain.length_def]
  exact List.length_pos_of_ne_nil L.nonempty

/-- The starting client index $i_1$ of a chain. -/
def ClientChain.head {n : ℕ} {target : Fin n} (L : ClientChain n target) : Fin n :=
  L.nodes.head L.nonempty

/-- Unfolding lemma for `ClientChain.head`. -/
theorem ClientChain.head_def {n : ℕ} {target : Fin n} (L : ClientChain n target) :
    L.head = L.nodes.head L.nonempty := by
  rfl

/-- The trivial length-1 chain $y_i \to x_i$ using only client $i$'s own side information. -/
def ClientChain.singleton {n : ℕ} (i : Fin n) : ClientChain n i where
  nodes := [i]
  nonempty := List.cons_ne_nil i []
  last_eq := rfl
  nodup := List.nodup_singleton i

@[simp]
theorem ClientChain.singleton_nodes {n : ℕ} (i : Fin n) :
    (ClientChain.singleton i).nodes = [i] := by
  rfl

@[simp]
theorem ClientChain.singleton_length {n : ℕ} (i : Fin n) :
    (ClientChain.singleton i).length = 1 := by
  rfl

@[simp]
theorem ClientChain.singleton_head {n : ℕ} (i : Fin n) :
    (ClientChain.singleton i).head = i := by
  rfl

/-- A length-2 chain $y_t \to x_t \to x_i$ relaying through client $t \ne i$. -/
def ClientChain.pair {n : ℕ} {t i : Fin n} (hti : t ≠ i) : ClientChain n i where
  nodes := [t, i]
  nonempty := List.cons_ne_nil t [i]
  last_eq := rfl
  nodup := by simp [hti]

@[simp]
theorem ClientChain.pair_nodes {n : ℕ} {t i : Fin n} (hti : t ≠ i) :
    (ClientChain.pair hti).nodes = [t, i] := by
  rfl

@[simp]
theorem ClientChain.pair_length {n : ℕ} {t i : Fin n} (hti : t ≠ i) :
    (ClientChain.pair hti).length = 2 := by
  rfl

@[simp]
theorem ClientChain.pair_head {n : ℕ} {t i : Fin n} (hti : t ≠ i) :
    (ClientChain.pair hti).head = t := by
  rfl

/-- Sum of edge weights $\sum_{s=1}^{m-1} \Delta'_{i_s i_{s+1}}$ along a list of client indices. -/
def edgeWeightSum {n : ℕ} (Δc' : Fin n → Fin n → ℝ) : List (Fin n) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => Δc' a b + edgeWeightSum Δc' (b :: rest)

@[simp]
theorem edgeWeightSum_nil {n : ℕ} (Δc' : Fin n → Fin n → ℝ) :
    edgeWeightSum Δc' [] = 0 := by
  rfl

@[simp]
theorem edgeWeightSum_singleton {n : ℕ} (Δc' : Fin n → Fin n → ℝ) (a : Fin n) :
    edgeWeightSum Δc' [a] = 0 := by
  rfl

@[simp]
theorem edgeWeightSum_cons_cons {n : ℕ} (Δc' : Fin n → Fin n → ℝ)
    (a b : Fin n) (rest : List (Fin n)) :
    edgeWeightSum Δc' (a :: b :: rest) = Δc' a b + edgeWeightSum Δc' (b :: rest) := by
  rfl

/-- Total chain weight $w(\mathcal{L}_i) = \Delta'_{i_1} + \sum_{s=1}^{l-1} \Delta'_{i_s i_{s+1}}$
for a chain $\mathcal{L}_i : y_{i_1} \to x_{i_1} \to \dots \to x_{i_l}$. -/
def chainWeight {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    {target : Fin n} (L : ClientChain n target) : ℝ :=
  Δs' L.head + edgeWeightSum Δc' L.nodes

/-- Unfolding lemma for `chainWeight`. -/
theorem chainWeight_def {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    {target : Fin n} (L : ClientChain n target) :
    chainWeight Δs' Δc' L = Δs' L.head + edgeWeightSum Δc' L.nodes := by
  rfl

@[simp]
theorem chainWeight_singleton {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ) (i : Fin n) :
    chainWeight Δs' Δc' (ClientChain.singleton i) = Δs' i := by
  simp [chainWeight]

@[simp]
theorem chainWeight_pair {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    {t i : Fin n} (hti : t ≠ i) :
    chainWeight Δs' Δc' (ClientChain.pair hti) = Δs' t + Δc' t i := by
  simp [chainWeight]

/-- The growth coefficient $c_t(n) = \max\left\{\frac{576 t^2}{e}, 3n + \frac{36}{e^{2/3}}\right\}$
appearing in the recursive chain MSE and bias upper bounds. -/
noncomputable def chainCoeffC (t n : ℕ) : ℝ :=
  max (576 * (t : ℝ) ^ 2 / Real.exp 1) (3 * (n : ℝ) + 36 / Real.exp ((2 : ℝ) / 3))

/-- Unfolding lemma for `chainCoeffC`. -/
theorem chainCoeffC_def (t n : ℕ) :
    chainCoeffC t n =
      max (576 * (t : ℝ) ^ 2 / Real.exp 1) (3 * (n : ℝ) + 36 / Real.exp ((2 : ℝ) / 3)) := by
  rfl

/-- Nonnegativity of `chainCoeffC`. -/
theorem chainCoeffC_nonneg (t n : ℕ) : 0 ≤ chainCoeffC t n := by
  rw [chainCoeffC_def]
  exact le_max_of_le_left (by positivity)

/-- Auxiliary recursion computing $D^i_{i_t}$ along the reversed prefix of a chain of length $t$,
with repaired base case $D^i_{i_1} = \Delta_{i_1}^2$. -/
noncomputable def chainDistSqRev (n : ℕ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    List (Fin n) → ℝ
  | [] => 0
  | [i₁] => (Δs i₁) ^ 2
  | i_t :: i_prev :: rest =>
      let fullNodes := (i_t :: i_prev :: rest).reverse
      let l := fullNodes.length
      let hne : fullNodes ≠ [] := by simp [fullNodes]
      let A := (Δs (fullNodes.head hne)) ^ 2 +
        edgeWeightSum (fun a b ↦ (Δc a b) ^ 2) fullNodes
      let D_prev := chainDistSqRev n Δs Δc (i_prev :: rest)
      max ((l : ℝ) * A)
        (chainCoeffC l n / 154 * (A + (Δc i_prev i_t) ^ 2) +
          3 * (n : ℝ) * D_prev / 154) + 3 * D_prev

@[simp]
theorem chainDistSqRev_nil (n : ℕ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    chainDistSqRev n Δs Δc [] = 0 := by
  rfl

@[simp]
theorem chainDistSqRev_singleton (n : ℕ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (i₁ : Fin n) :
    chainDistSqRev n Δs Δc [i₁] = (Δs i₁) ^ 2 := by
  rfl

/-- Recursive step equation for `chainDistSqRev`. -/
theorem chainDistSqRev_cons_cons (n : ℕ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (i_t i_prev : Fin n) (rest : List (Fin n)) :
    chainDistSqRev n Δs Δc (i_t :: i_prev :: rest) =
      let fullNodes := (i_t :: i_prev :: rest).reverse
      let l := fullNodes.length
      let hne : fullNodes ≠ [] := by simp [fullNodes]
      let A := (Δs (fullNodes.head hne)) ^ 2 +
        edgeWeightSum (fun a b ↦ (Δc a b) ^ 2) fullNodes
      let D_prev := chainDistSqRev n Δs Δc (i_prev :: rest)
      max ((l : ℝ) * A)
        (chainCoeffC l n / 154 * (A + (Δc i_prev i_t) ^ 2) +
          3 * (n : ℝ) * D_prev / 154) + 3 * D_prev := by
  rfl

/-- Recursive distance parameter $D^i_{i_l}$ for a chain $\mathcal{L}_i$. -/
noncomputable def chainDistSq (n : ℕ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    {target : Fin n} (L : ClientChain n target) : ℝ :=
  chainDistSqRev n Δs Δc L.nodes.reverse

/-- Unfolding lemma for `chainDistSq`. -/
theorem chainDistSq_def (n : ℕ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    {target : Fin n} (L : ClientChain n target) :
    chainDistSq n Δs Δc L = chainDistSqRev n Δs Δc L.nodes.reverse := by
  rfl

@[simp]
theorem chainDistSq_singleton (n : ℕ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (i : Fin n) :
    chainDistSq n Δs Δc (ClientChain.singleton i) = (Δs i) ^ 2 := by
  simp [chainDistSq]

@[simp]
theorem chainDistSq_pair (n : ℕ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    {t i : Fin n} (hti : t ≠ i) :
    chainDistSq n Δs Δc (ClientChain.pair hti) =
      max (2 * ((Δs t) ^ 2 + (Δc t i) ^ 2))
        (chainCoeffC 2 n / 154 * ((Δs t) ^ 2 + 2 * (Δc t i) ^ 2) +
          3 * (n : ℝ) * (Δs t) ^ 2 / 154) + 3 * (Δs t) ^ 2 := by
  simp only [chainDistSq, ClientChain.pair_nodes, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, chainDistSqRev_cons_cons, chainDistSqRev_singleton,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat, List.head_cons,
    edgeWeightSum_cons_cons, edgeWeightSum_singleton, add_zero]
  ring_nf

/-- Unrepaired recursion with the length-1 base case $D^i_{i_1} = \Delta_1^2$ (using index `0`)
rather than $\Delta_{i_1}^2$, retained for literal-formula discrepancy verification. -/
noncomputable def rawChainDistSq (n : ℕ) [NeZero n] (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    {target : Fin n} (L : ClientChain n target) : ℝ :=
  if L.length = 1 then (Δs 0) ^ 2 else chainDistSq n Δs Δc L

/-- Unfolding lemma for `rawChainDistSq`. -/
theorem rawChainDistSq_def (n : ℕ) [NeZero n] (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    {target : Fin n} (L : ClientChain n target) :
    rawChainDistSq n Δs Δc L =
      if L.length = 1 then (Δs 0) ^ 2 else chainDistSq n Δs Δc L := by
  rfl

/-! ### Improvement Regions -/

/-- The multi-client improvement region $\mathcal{R}_{\mathcal{L}} = \{(\Delta_s, \Delta_c) :
\sum_{i=1}^n D^i_{i_l} < \sum_{i=1}^n \Delta_i^2\}$. -/
def improvedRegion {n : ℕ} (L : ∀ i : Fin n, ClientChain n i)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) : Prop :=
  ∑ i : Fin n, chainDistSq n Δs Δc (L i) < ∑ i : Fin n, (Δs i) ^ 2

/-- Unfolding lemma for `improvedRegion`. -/
theorem improvedRegion_def {n : ℕ} (L : ∀ i : Fin n, ClientChain n i)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    improvedRegion L Δs Δc ↔
      ∑ i : Fin n, chainDistSq n Δs Δc (L i) < ∑ i : Fin n, (Δs i) ^ 2 :=
  Iff.rfl

/-- The conservative length-2 threshold region $\mathcal{R}_2$ omitting the divisor $154$ on
$c_2(n)$. -/
def pairRegionTwo (n : ℕ) (δt δti δi : ℝ) : Prop :=
  max (2 * (δt ^ 2 + δti ^ 2) + 3 * δt ^ 2)
    (chainCoeffC 2 n * (δt ^ 2 + 2 * δti ^ 2) +
      3 * (n : ℝ) * δt ^ 2 / 154 + 3 * δt ^ 2) < δi ^ 2

/-- Unfolding lemma for `pairRegionTwo`. -/
theorem pairRegionTwo_def (n : ℕ) (δt δti δi : ℝ) :
    pairRegionTwo n δt δti δi ↔
      max (2 * (δt ^ 2 + δti ^ 2) + 3 * δt ^ 2)
        (chainCoeffC 2 n * (δt ^ 2 + 2 * δti ^ 2) +
          3 * (n : ℝ) * δt ^ 2 / 154 + 3 * δt ^ 2) < δi ^ 2 :=
  Iff.rfl

/-- Membership $(\Delta_t, \Delta_{ti}, \Delta_i) \in \mathcal{R}_2$ requires
$5\Delta_t^2 < \Delta_i^2$. -/
theorem pairRegionTwo_implies_five_sq_lt {n : ℕ} {δt δti δi : ℝ}
    (h : pairRegionTwo n δt δti δi) : 5 * δt ^ 2 < δi ^ 2 := by
  rw [pairRegionTwo_def] at h
  have hle : 5 * δt ^ 2 ≤ 2 * (δt ^ 2 + δti ^ 2) + 3 * δt ^ 2 := by
    have hsq : 0 ≤ δti ^ 2 := sq_nonneg δti
    linarith
  exact lt_of_le_of_lt (le_trans hle (le_max_left _ _)) h

/-- The sharp length-2 threshold region $\{(\Delta_t, \Delta_{ti}, \Delta_i) :
D^i_{i_2} < \Delta_i^2\}$ with the factor $c_2(n)/154$. -/
def sharpPairRegionTwo (n : ℕ) (δt δti δi : ℝ) : Prop :=
  max (2 * (δt ^ 2 + δti ^ 2) + 3 * δt ^ 2)
    (chainCoeffC 2 n / 154 * (δt ^ 2 + 2 * δti ^ 2) +
      3 * (n : ℝ) * δt ^ 2 / 154 + 3 * δt ^ 2) < δi ^ 2

/-- Unfolding lemma for `sharpPairRegionTwo`. -/
theorem sharpPairRegionTwo_def (n : ℕ) (δt δti δi : ℝ) :
    sharpPairRegionTwo n δt δti δi ↔
      max (2 * (δt ^ 2 + δti ^ 2) + 3 * δt ^ 2)
        (chainCoeffC 2 n / 154 * (δt ^ 2 + 2 * δti ^ 2) +
          3 * (n : ℝ) * δt ^ 2 / 154 + 3 * δt ^ 2) < δi ^ 2 :=
  Iff.rfl

/-- Because $c_2(n) \ge 0$, the conservative region $\mathcal{R}_2$ is contained in
`sharpPairRegionTwo`. -/
theorem pairRegionTwo_implies_sharp {n : ℕ} {δt δti δi : ℝ}
    (h : pairRegionTwo n δt δti δi) : sharpPairRegionTwo n δt δti δi := by
  rw [pairRegionTwo_def] at h
  rw [sharpPairRegionTwo_def]
  have hc : 0 ≤ chainCoeffC 2 n := chainCoeffC_nonneg 2 n
  have hsum : 0 ≤ δt ^ 2 + 2 * δti ^ 2 := by positivity
  have hdiv : chainCoeffC 2 n / 154 * (δt ^ 2 + 2 * δti ^ 2) ≤
      chainCoeffC 2 n * (δt ^ 2 + 2 * δti ^ 2) := by
    have : chainCoeffC 2 n / 154 ≤ chainCoeffC 2 n := by linarith
    exact mul_le_mul_of_nonneg_right this hsum
  exact lt_of_le_of_lt (max_le_max_left _ (by linarith)) h

/-- Exact characterization of `sharpPairRegionTwo` in terms of `chainDistSq` for a length-2
chain $y_t \to x_t \to x_i$. -/
theorem sharpPairRegionTwo_iff_chainDistSq_lt {n : ℕ}
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) {t i : Fin n} (hti : t ≠ i) :
    sharpPairRegionTwo n (Δs t) (Δc t i) (Δs i) ↔
      chainDistSq n Δs Δc (ClientChain.pair hti) < (Δs i) ^ 2 := by
  rw [sharpPairRegionTwo_def, chainDistSq_pair, max_add_add_right]

end Papers.arxiv_2102_02525
