module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dai Pra Paolo, Sartori Elena, Tolotti
   Marco, "Polarization and coherence in mean field games driven by private and social utility",
   arXiv:2107.06667 (v1), https://arxiv.org/abs/2107.06667. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Probability.Control.BinaryJumpControl
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

/-!
# Definitions for Continuous-Time Binary Mean Field Games with Private and Social Utility

This module defines the canonical mathematical objects for `arXiv:2107.06667v1`:
- the continuous-time $N$-player binary strategic game, its Markov generator, forward Kolmogorov
  state law, quadratic-plus-terminal cost functional, pure feedback Nash equilibrium (via
  `GameTheory.IsNashEquilibriumOn`), and $N$-player Hamilton-Jacobi-Bellman (HJB) system;
- the representative-agent mean field game (MFG), its HJB value function, optimal jump control,
  conditional and unconditional forward Kolmogorov means, and the fixed-point consistency equation;
- the four equilibrium classes (polarized/unpolarized, coherent/incoherent), the critical horizon
  $T^*(\epsilon, m_0)$, and the auxiliary tangency function $V(s, \epsilon, m_0)$.

## Main declarations

- `Papers.arxiv_2107_06667.IsNPlayerNash`: pure Markov feedback Nash equilibrium of the
  $N$-player binary strategic game.
- `Papers.arxiv_2107_06667.IsNPlayerHJBSolution`: solution predicate for the $N$-player HJB
  backward ordinary differential equation system on $[0, T]$.
- `Papers.arxiv_2107_06667.mfgValue`, `Papers.arxiv_2107_06667.mfgCondMean`,
  `Papers.arxiv_2107_06667.consistencyGap`: closed-form MFG value function, conditional mean,
  and fixed-point consistency gap $F(m, \epsilon, T, m_0)$.
- `Papers.arxiv_2107_06667.IsMFGEquilibrium`, `Papers.arxiv_2107_06667.IsPolarizedCoherentEq`,
  `Papers.arxiv_2107_06667.IsPolarizedIncoherentEq`,
  `Papers.arxiv_2107_06667.IsUnpolarizedCoherentEq`,
  `Papers.arxiv_2107_06667.IsUnpolarizedIncoherentEq`: equilibrium predicates.
- `Papers.arxiv_2107_06667.tStar`, `Papers.arxiv_2107_06667.unpolarizedAuxV`: critical time
  $T^*(\epsilon, m_0)$ and corrected auxiliary function $V(s, \epsilon, m_0)$.

## Source correspondence

- `Polarization_coherence_arxive.tex` (`arXiv:2107.06667v1`), Section 2 (``,
  ``, equations ``–``) and Section 3
  (``, equations ``–``).

## Formalization Notes

- In equations `` and ``, factoring out $\rho = \mathrm{sign}(m + y)$ under
  the three-valued convention $\mathrm{sign}(0) = 0$ of `` yields $0$ rather than $m_0$
  at $m + y = 0$; both the continuous solution `mfgCondMean` / `consistencyLHS` (used throughout
  the Appendix) and the literal printed expressions `mfgCondMeanPrinted` / `consistencyLHSPrinted`
  are defined here for comparison.
- In Proposition 3.3(iii), the second fractional power in $V(s, \epsilon, m_0)$ is printed with
  exponent $1/3$ instead of $2/3$; `unpolarizedAuxV` uses the corrected exponent $2/3$ matching
  $\frac{dU}{du}$ and equation (1189), while `unpolarizedAuxVPrinted` records the printed formula.
-/

public section

namespace Papers.arxiv_2107_06667

open MeasureTheory ProbabilityTheory GameTheory Set

/-! ### Binary spins, local fields, and negative part -/

/-- Negative part $p^- = \max(-p, 0)$ of a real number, realizing the optimal jump rate
$a_*(p) = \arg\min_{a \ge 0} (a p + \frac{1}{2} a^2)$. -/
def negPart (p : ℝ) : ℝ := max (-p) 0

/-- Definitional equality for `negPart`. -/
theorem negPart_def (p : ℝ) : negPart p = max (-p) 0 := by rfl

@[simp]
theorem negPart_apply (p : ℝ) : negPart p = max (-p) 0 := by rfl

/-- Player local field value $y \in \{-\epsilon, \epsilon\}$ encoded by a sign bit `b : Bool`
via $\epsilon \cdot \mathrm{boolSpin}(b)$. -/
def localField (ε : ℝ) (b : Bool) : ℝ := ε * boolSpin b

/-- Definitional equality for `localField`. -/
theorem localField_def (ε : ℝ) (b : Bool) : localField ε b = ε * boolSpin b := by rfl

@[simp]
theorem localField_apply (ε : ℝ) (b : Bool) : localField ε b = ε * boolSpin b := by rfl

/-- Coordinate spin-flip ${\bf x}^i$ replacing component $i$ of `x : Fin N → Bool` by `!x i`. -/
def flipState {N : ℕ} (x : Fin N → Bool) (i : Fin N) : Fin N → Bool :=
  Function.update x i (!x i)

/-- Definitional equality for `flipState`. -/
theorem flipState_def {N : ℕ} (x : Fin N → Bool) (i : Fin N) :
    flipState x i = Function.update x i (!x i) := by rfl

@[simp]
theorem flipState_apply {N : ℕ} (x : Fin N → Bool) (i j : Fin N) :
    flipState x i j = if j = i then !x i else x j := by
  simp [flipState, Function.update_apply]

/-- Discrete flip difference $\nabla^i f({\bf x}) = f({\bf x}^i) - f({\bf x})$. -/
def flipDiff {N : ℕ} (f : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) : ℝ :=
  f (flipState x i) - f x

/-- Definitional equality for `flipDiff`. -/
theorem flipDiff_def {N : ℕ} (f : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    flipDiff f i x = f (flipState x i) - f x := by rfl

@[simp]
theorem flipDiff_apply {N : ℕ} (f : (Fin N → Bool) → ℝ) (i : Fin N) (x : Fin N → Bool) :
    flipDiff f i x = f (flipState x i) - f x := by rfl

/-- Empirical population mean $m_N({\bf x}) = \frac{1}{N} \sum_{i=1}^N x_i$. -/
noncomputable def empMean {N : ℕ} (x : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, boolSpin (x i)) / (N : ℝ)

/-- Definitional equality for `empMean`. -/
theorem empMean_def {N : ℕ} (x : Fin N → Bool) :
    empMean x = (∑ i : Fin N, boolSpin (x i)) / (N : ℝ) := by rfl

@[simp]
theorem empMean_apply {N : ℕ} (x : Fin N → Bool) :
    empMean x = (∑ i : Fin N, boolSpin (x i)) / (N : ℝ) := by rfl

/-! ### Section 2.1: The $N$-player continuous-time binary strategic game -/

/-- Type of single-player Markov feedback controls
$\beta : [0, T] \times \{-1, 1\}^N \times \{-\epsilon, \epsilon\}^N \to \mathbb{R}$. -/
abbrev NPlayerControl (N : ℕ) : Type :=
  ℝ → (Fin N → Bool) → (Fin N → Bool) → ℝ

/-- Admissibility of a single-player feedback control on $[0, T]$: nonnegativity, measurability,
and square-integrability (which on compact $[0, T]$ implies integrability). -/
def IsAdmissibleNControl {N : ℕ} (T : ℝ) (β : NPlayerControl N) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ x y, 0 ≤ β t x y) ∧
  (∀ x y, AEStronglyMeasurable (fun t ↦ β t x y) (volume.restrict (Icc 0 T))) ∧
  (∀ x y, IntegrableOn (fun t ↦ (β t x y) ^ 2) (Icc 0 T) volume)

/-- Definitional equality for `IsAdmissibleNControl`. -/
theorem isAdmissibleNControl_def {N : ℕ} (T : ℝ) (β : NPlayerControl N) :
    IsAdmissibleNControl T β =
      ((∀ t ∈ Icc 0 T, ∀ x y, 0 ≤ β t x y) ∧
       (∀ x y, AEStronglyMeasurable (fun t ↦ β t x y) (volume.restrict (Icc 0 T))) ∧
       (∀ x y, IntegrableOn (fun t ↦ (β t x y) ^ 2) (Icc 0 T) volume)) := by rfl

@[simp]
theorem isAdmissibleNControl_iff {N : ℕ} {T : ℝ} {β : NPlayerControl N} :
    IsAdmissibleNControl T β ↔
      (∀ t ∈ Icc 0 T, ∀ x y, 0 ≤ β t x y) ∧
      (∀ x y, AEStronglyMeasurable (fun t ↦ β t x y) (volume.restrict (Icc 0 T))) ∧
      (∀ x y, IntegrableOn (fun t ↦ (β t x y) ^ 2) (Icc 0 T) volume) := by rfl

/-- Time-dependent Markov generator
$\mathcal{L}_t f({\bf x}) = \sum_{i=1}^N u_i(t, {\bf x}, {\bf y}) \nabla^i f({\bf x})$. -/
def nPlayerGenerator {N : ℕ} (u : Fin N → NPlayerControl N) (t : ℝ)
    (y : Fin N → Bool) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, u i t x y * flipDiff f i x

/-- Definitional equality for `nPlayerGenerator`. -/
theorem nPlayerGenerator_def {N : ℕ} (u : Fin N → NPlayerControl N) (t : ℝ)
    (y : Fin N → Bool) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    nPlayerGenerator u t y f x = ∑ i : Fin N, u i t x y * flipDiff f i x := by rfl

@[simp]
theorem nPlayerGenerator_apply {N : ℕ} (u : Fin N → NPlayerControl N) (t : ℝ)
    (y : Fin N → Bool) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    nPlayerGenerator u t y f x = ∑ i : Fin N, u i t x y * flipDiff f i x := by rfl

/-- Formal adjoint (forward Kolmogorov drift) of `nPlayerGenerator` acting on state laws
$p : \{-1, 1\}^N \to \mathbb{R}$. -/
def nPlayerForwardDrift {N : ℕ} (u : Fin N → NPlayerControl N) (t : ℝ)
    (y : Fin N → Bool) (p : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ i : Fin N,
    (u i t (flipState x i) y * p (flipState x i) - u i t x y * p x)

/-- Definitional equality for `nPlayerForwardDrift`. -/
theorem nPlayerForwardDrift_def {N : ℕ} (u : Fin N → NPlayerControl N) (t : ℝ)
    (y : Fin N → Bool) (p : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    nPlayerForwardDrift u t y p x =
      ∑ i : Fin N,
        (u i t (flipState x i) y * p (flipState x i) - u i t x y * p x) := by rfl

@[simp]
theorem nPlayerForwardDrift_apply {N : ℕ} (u : Fin N → NPlayerControl N) (t : ℝ)
    (y : Fin N → Bool) (p : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    nPlayerForwardDrift u t y p x =
      ∑ i : Fin N,
        (u i t (flipState x i) y * p (flipState x i) - u i t x y * p x) := by rfl

/-- Product initial distribution on $\{-1, 1\}^N$ with independent coordinates of mean $m_0$. -/
noncomputable def initProductLaw {N : ℕ} (m₀ : ℝ) (x : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, if x i then (1 + m₀) / 2 else (1 - m₀) / 2

/-- Definitional equality for `initProductLaw`. -/
theorem initProductLaw_def {N : ℕ} (m₀ : ℝ) (x : Fin N → Bool) :
    initProductLaw m₀ x = ∏ i : Fin N, if x i then (1 + m₀) / 2 else (1 - m₀) / 2 := by rfl

@[simp]
theorem initProductLaw_apply {N : ℕ} (m₀ : ℝ) (x : Fin N → Bool) :
    initProductLaw m₀ x = ∏ i : Fin N, if x i then (1 + m₀) / 2 else (1 - m₀) / 2 := by rfl

/-- Integral-form forward Kolmogorov equation characterizing the conditional state law
$t \mapsto p(t, \cdot \mid {\bf y})$ on $[0, T]$ starting from `initProductLaw m₀`. -/
def IsNPlayerStateLaw {N : ℕ} (T m₀ : ℝ) (u : Fin N → NPlayerControl N)
    (y : Fin N → Bool) (p : ℝ → (Fin N → Bool) → ℝ) : Prop :=
  ContinuousOn p (Icc 0 T) ∧
  ∀ t ∈ Icc 0 T, ∀ x,
    p t x = initProductLaw m₀ x + ∫ s in (0 : ℝ)..t, nPlayerForwardDrift u s y (p s) x

/-- Definitional equality for `IsNPlayerStateLaw`. -/
theorem isNPlayerStateLaw_def {N : ℕ} (T m₀ : ℝ) (u : Fin N → NPlayerControl N)
    (y : Fin N → Bool) (p : ℝ → (Fin N → Bool) → ℝ) :
    IsNPlayerStateLaw T m₀ u y p =
      (ContinuousOn p (Icc 0 T) ∧
       ∀ t ∈ Icc 0 T, ∀ x,
        p t x = initProductLaw m₀ x + ∫ s in (0 : ℝ)..t, nPlayerForwardDrift u s y (p s) x) :=
  by rfl

@[simp]
theorem isNPlayerStateLaw_iff {N : ℕ} {T m₀ : ℝ} {u : Fin N → NPlayerControl N}
    {y : Fin N → Bool} {p : ℝ → (Fin N → Bool) → ℝ} :
    IsNPlayerStateLaw T m₀ u y p ↔
      ContinuousOn p (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ∀ x,
        p t x = initProductLaw m₀ x + ∫ s in (0 : ℝ)..t, nPlayerForwardDrift u s y (p s) x :=
  by rfl

/-- Conditional Markov state law $p(t, {\bf x} \mid {\bf y})$ under control profile `u`,
selecting the unique Carathéodory forward Kolmogorov solution when it exists. -/
noncomputable def nPlayerStateLaw {N : ℕ} (T m₀ : ℝ) (u : Fin N → NPlayerControl N)
    (y : Fin N → Bool) : ℝ → (Fin N → Bool) → ℝ :=
  @dite _ (∃ p, IsNPlayerStateLaw T m₀ u y p) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ initProductLaw m₀)

/-- When a forward Kolmogorov solution exists, `nPlayerStateLaw` satisfies `IsNPlayerStateLaw`. -/
theorem isNPlayerStateLaw_nPlayerStateLaw {N : ℕ} {T m₀ : ℝ} {u : Fin N → NPlayerControl N}
    {y : Fin N → Bool} (h : ∃ p, IsNPlayerStateLaw T m₀ u y p) :
    IsNPlayerStateLaw T m₀ u y (nPlayerStateLaw T m₀ u y) := by
  simp only [nPlayerStateLaw, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

/-- Individual cost functional $J_i({\bf u})$ of player $i$ in the $N$-player game
(equation ``), averaging over independent uniform local fields
${\bf y} \in \{-\epsilon, \epsilon\}^N$. -/
noncomputable def nPlayerCost {N : ℕ} (T ε m₀ : ℝ) (i : Fin N)
    (u : Fin N → NPlayerControl N) : ℝ :=
  ((1 / 2 : ℝ) ^ N) * ∑ y : Fin N → Bool,
    ((∫ t in (0 : ℝ)..T,
        ∑ x : Fin N → Bool, nPlayerStateLaw T m₀ u y t x * ((1 / 2 : ℝ) * (u i t x y) ^ 2)) -
      ∑ x : Fin N → Bool,
        nPlayerStateLaw T m₀ u y T x *
          (boolSpin (x i) * (empMean x + localField ε (y i))))

/-- Definitional equality for `nPlayerCost`. -/
theorem nPlayerCost_def {N : ℕ} (T ε m₀ : ℝ) (i : Fin N) (u : Fin N → NPlayerControl N) :
    nPlayerCost T ε m₀ i u =
      ((1 / 2 : ℝ) ^ N) * ∑ y : Fin N → Bool,
        ((∫ t in (0 : ℝ)..T,
            ∑ x : Fin N → Bool,
              nPlayerStateLaw T m₀ u y t x * ((1 / 2 : ℝ) * (u i t x y) ^ 2)) -
          ∑ x : Fin N → Bool,
            nPlayerStateLaw T m₀ u y T x *
              (boolSpin (x i) * (empMean x + localField ε (y i)))) := by rfl

/-- Pure Markov feedback Nash equilibrium of the $N$-player game (Definition 2.1,
``), expressed via `GameTheory.IsNashEquilibriumOn` on the admissible control
set by negating the cost functional $J_i$. -/
def IsNPlayerNash {N : ℕ} (T ε m₀ : ℝ) (u : Fin N → NPlayerControl N) : Prop :=
  IsNashEquilibriumOn (fun _ : Fin N ↦ {β | IsAdmissibleNControl T β})
    (fun i u' ↦ -nPlayerCost T ε m₀ i u') u

/-- Definitional equality for `IsNPlayerNash`. -/
theorem isNPlayerNash_def {N : ℕ} (T ε m₀ : ℝ) (u : Fin N → NPlayerControl N) :
    IsNPlayerNash T ε m₀ u =
      IsNashEquilibriumOn (fun _ : Fin N ↦ {β | IsAdmissibleNControl T β})
        (fun i u' ↦ -nPlayerCost T ε m₀ i u') u := by rfl

@[simp]
theorem isNPlayerNash_iff {N : ℕ} {T ε m₀ : ℝ} {u : Fin N → NPlayerControl N} :
    IsNPlayerNash T ε m₀ u ↔
      (∀ i, IsAdmissibleNControl T (u i)) ∧
      ∀ i β, IsAdmissibleNControl T β →
        nPlayerCost T ε m₀ i u ≤ nPlayerCost T ε m₀ i (Function.update u i β) := by
  simp [IsNPlayerNash, isNashEquilibriumOn_iff, neg_le_neg_iff]

/-- Right-hand side of the $N$-player HJB ordinary differential equation system
(equation ``):
$\frac{\partial v_i}{\partial t} = -\sum_{j=1}^N a_*(\nabla^j v_j) \nabla^j v_i
  - \frac{1}{2} a_*^2(\nabla^i v_i)$. -/
noncomputable def nPlayerHJBDrift {N : ℕ} (w : Fin N → (Fin N → Bool) → (Fin N → Bool) → ℝ)
    (i : Fin N) (x y : Fin N → Bool) : ℝ :=
  -(∑ j : Fin N, negPart (flipDiff (fun x' ↦ w j x' y) j x) *
      flipDiff (fun x' ↦ w i x' y) j x) -
    (1 / 2 : ℝ) * (negPart (flipDiff (fun x' ↦ w i x' y) i x)) ^ 2

/-- Definitional equality for `nPlayerHJBDrift`. -/
theorem nPlayerHJBDrift_def {N : ℕ} (w : Fin N → (Fin N → Bool) → (Fin N → Bool) → ℝ)
    (i : Fin N) (x y : Fin N → Bool) :
    nPlayerHJBDrift w i x y =
      -(∑ j : Fin N, negPart (flipDiff (fun x' ↦ w j x' y) j x) *
          flipDiff (fun x' ↦ w i x' y) j x) -
        (1 / 2 : ℝ) * (negPart (flipDiff (fun x' ↦ w i x' y) i x)) ^ 2 := by rfl

@[simp]
theorem nPlayerHJBDrift_apply {N : ℕ} (w : Fin N → (Fin N → Bool) → (Fin N → Bool) → ℝ)
    (i : Fin N) (x y : Fin N → Bool) :
    nPlayerHJBDrift w i x y =
      -(∑ j : Fin N, negPart (flipDiff (fun x' ↦ w j x' y) j x) *
          flipDiff (fun x' ↦ w i x' y) j x) -
        (1 / 2 : ℝ) * (negPart (flipDiff (fun x' ↦ w i x' y) i x)) ^ 2 := by rfl

/-- Classical solution predicate on $[0, T]$ for the $N$-player HJB ODE system
(equation ``). -/
def IsNPlayerHJBSolution {N : ℕ} (T ε : ℝ) (v : Fin N → NPlayerControl N) : Prop :=
  (∀ i x y, ContinuousOn (fun t ↦ v i t x y) (Icc 0 T)) ∧
  (∀ t ∈ Icc 0 T, ∀ i x y,
    HasDerivWithinAt (fun s ↦ v i s x y) (nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y)
      (Icc 0 T) t) ∧
  (∀ i x y, v i T x y = -boolSpin (x i) * (empMean x + localField ε (y i)))

/-- Definitional equality for `IsNPlayerHJBSolution`. -/
theorem isNPlayerHJBSolution_def {N : ℕ} (T ε : ℝ) (v : Fin N → NPlayerControl N) :
    IsNPlayerHJBSolution T ε v =
      ((∀ i x y, ContinuousOn (fun t ↦ v i t x y) (Icc 0 T)) ∧
       (∀ t ∈ Icc 0 T, ∀ i x y,
         HasDerivWithinAt (fun s ↦ v i s x y)
           (nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y) (Icc 0 T) t) ∧
       (∀ i x y, v i T x y = -boolSpin (x i) * (empMean x + localField ε (y i)))) := by rfl

@[simp]
theorem isNPlayerHJBSolution_iff {N : ℕ} {T ε : ℝ} {v : Fin N → NPlayerControl N} :
    IsNPlayerHJBSolution T ε v ↔
      (∀ i x y, ContinuousOn (fun t ↦ v i t x y) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, ∀ i x y,
        HasDerivWithinAt (fun s ↦ v i s x y)
          (nPlayerHJBDrift (fun j x' y' ↦ v j t x' y') i x y) (Icc 0 T) t) ∧
      (∀ i x y, v i T x y = -boolSpin (x i) * (empMean x + localField ε (y i))) := by rfl

/-- Feedback control profile induced by a value function vector `v` via
$u_i(t, {\bf x}, {\bf y}) = (\nabla^i v_i(t, {\bf x}, {\bf y}))^-$. -/
def nPlayerFeedbackOfValue {N : ℕ} (v : Fin N → NPlayerControl N) :
    Fin N → NPlayerControl N :=
  fun i t x y ↦ negPart (flipDiff (fun x' ↦ v i t x' y) i x)

/-- Definitional equality for `nPlayerFeedbackOfValue`. -/
theorem nPlayerFeedbackOfValue_def {N : ℕ} (v : Fin N → NPlayerControl N) :
    nPlayerFeedbackOfValue v =
      fun i t x y ↦ negPart (flipDiff (fun x' ↦ v i t x' y) i x) := by rfl

@[simp]
theorem nPlayerFeedbackOfValue_apply {N : ℕ} (v : Fin N → NPlayerControl N)
    (i : Fin N) (t : ℝ) (x y : Fin N → Bool) :
    nPlayerFeedbackOfValue v i t x y = negPart (flipDiff (fun x' ↦ v i t x' y) i x) := by rfl

/-! ### Sections 2.2–2.4: Mean field game, HJB equation, and Kolmogorov forward equation -/

/-- Type of representative-player feedback controls
$u : [0, T] \times \{-1, 1\} \times \{-\epsilon, \epsilon\} \to \mathbb{R}$. -/
abbrev MFGControl : Type := ℝ → Bool → Bool → ℝ

/-- Admissibility of a representative-player feedback control on $[0, T]$. -/
def IsAdmissibleMFGControl (T : ℝ) (u : MFGControl) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ b ySign, 0 ≤ u t b ySign) ∧
  (∀ b ySign, AEStronglyMeasurable (fun t ↦ u t b ySign) (volume.restrict (Icc 0 T))) ∧
  (∀ b ySign, IntegrableOn (fun t ↦ (u t b ySign) ^ 2) (Icc 0 T) volume)

/-- Definitional equality for `IsAdmissibleMFGControl`. -/
theorem isAdmissibleMFGControl_def (T : ℝ) (u : MFGControl) :
    IsAdmissibleMFGControl T u =
      ((∀ t ∈ Icc 0 T, ∀ b ySign, 0 ≤ u t b ySign) ∧
       (∀ b ySign, AEStronglyMeasurable (fun t ↦ u t b ySign) (volume.restrict (Icc 0 T))) ∧
       (∀ b ySign, IntegrableOn (fun t ↦ (u t b ySign) ^ 2) (Icc 0 T) volume)) := by rfl

@[simp]
theorem isAdmissibleMFGControl_iff {T : ℝ} {u : MFGControl} :
    IsAdmissibleMFGControl T u ↔
      (∀ t ∈ Icc 0 T, ∀ b ySign, 0 ≤ u t b ySign) ∧
      (∀ b ySign, AEStronglyMeasurable (fun t ↦ u t b ySign) (volume.restrict (Icc 0 T))) ∧
      (∀ b ySign, IntegrableOn (fun t ↦ (u t b ySign) ^ 2) (Icc 0 T) volume) := by rfl

/-- Infinitesimal generator $L_t^u f(x, y) = u(t, x, y)(f(-x, y) - f(x, y))$ of the
representative-player Markovian dynamics (equation ``). -/
def mfgGenerator (u : MFGControl) (t : ℝ) (f : Bool → Bool → ℝ) (b ySign : Bool) : ℝ :=
  u t b ySign * twoStateFlipGrad (fun b' ↦ f b' ySign) b

/-- Definitional equality for `mfgGenerator`. -/
theorem mfgGenerator_def (u : MFGControl) (t : ℝ) (f : Bool → Bool → ℝ) (b ySign : Bool) :
    mfgGenerator u t f b ySign =
      u t b ySign * twoStateFlipGrad (fun b' ↦ f b' ySign) b := by rfl

@[simp]
theorem mfgGenerator_apply (u : MFGControl) (t : ℝ) (f : Bool → Bool → ℝ) (b ySign : Bool) :
    mfgGenerator u t f b ySign =
      u t b ySign * twoStateFlipGrad (fun b' ↦ f b' ySign) b := by rfl

/-- Integral-form Kolmogorov forward equation for the conditional mean
$t \mapsto \mathbb{E}_y[x(t)]$ of a representative player starting from $m_0$ under control `u`,
driven by `ProbabilityTheory.twoStateMasterDrift` (equation ``). -/
def IsMFGMeanTrajectory (T m₀ : ℝ) (u : MFGControl) (ySign : Bool) (μ : ℝ → ℝ) : Prop :=
  ContinuousOn μ (Icc 0 T) ∧
  ∀ t ∈ Icc 0 T,
    μ t = m₀ + ∫ s in (0 : ℝ)..t, twoStateMasterDrift (μ s) (u s true ySign) (u s false ySign)

/-- Definitional equality for `IsMFGMeanTrajectory`. -/
theorem isMFGMeanTrajectory_def (T m₀ : ℝ) (u : MFGControl) (ySign : Bool) (μ : ℝ → ℝ) :
    IsMFGMeanTrajectory T m₀ u ySign μ =
      (ContinuousOn μ (Icc 0 T) ∧
       ∀ t ∈ Icc 0 T,
        μ t = m₀ + ∫ s in (0 : ℝ)..t,
          twoStateMasterDrift (μ s) (u s true ySign) (u s false ySign)) := by rfl

@[simp]
theorem isMFGMeanTrajectory_iff {T m₀ : ℝ} {u : MFGControl} {ySign : Bool} {μ : ℝ → ℝ} :
    IsMFGMeanTrajectory T m₀ u ySign μ ↔
      ContinuousOn μ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        μ t = m₀ + ∫ s in (0 : ℝ)..t,
          twoStateMasterDrift (μ s) (u s true ySign) (u s false ySign) := by rfl

/-- Conditional mean trajectory $t \mapsto \mathbb{E}_y[x(t)]$ under control `u`, selecting the
unique Carathéodory solution of `IsMFGMeanTrajectory` when it exists. -/
noncomputable def mfgMeanTrajectory (T m₀ : ℝ) (u : MFGControl) (ySign : Bool) : ℝ → ℝ :=
  @dite _ (∃ μ, IsMFGMeanTrajectory T m₀ u ySign μ) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ fun _ ↦ m₀)

/-- When a forward Kolmogorov mean trajectory exists, `mfgMeanTrajectory` satisfies
`IsMFGMeanTrajectory`. -/
theorem isMFGMeanTrajectory_mfgMeanTrajectory {T m₀ : ℝ} {u : MFGControl} {ySign : Bool}
    (h : ∃ μ, IsMFGMeanTrajectory T m₀ u ySign μ) :
    IsMFGMeanTrajectory T m₀ u ySign (mfgMeanTrajectory T m₀ u ySign) := by
  simp only [mfgMeanTrajectory, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

/-- Representative-player MFG cost functional $J(u)$ for fixed terminal target $m \in [-1, 1]$
(equation ``), averaging uniformly over $y \in \{-\epsilon, \epsilon\}$. -/
noncomputable def mfgCost (T ε m₀ m : ℝ) (u : MFGControl) : ℝ :=
  (1 / 2 : ℝ) * ∑ ySign : Bool,
    ((∫ t in (0 : ℝ)..T,
        twoStateMean (mfgMeanTrajectory T m₀ u ySign t)
          (fun b ↦ (1 / 2 : ℝ) * (u t b ySign) ^ 2)) -
      mfgMeanTrajectory T m₀ u ySign T * (m + localField ε ySign))

/-- Definitional equality for `mfgCost`. -/
theorem mfgCost_def (T ε m₀ m : ℝ) (u : MFGControl) :
    mfgCost T ε m₀ m u =
      (1 / 2 : ℝ) * ∑ ySign : Bool,
        ((∫ t in (0 : ℝ)..T,
            twoStateMean (mfgMeanTrajectory T m₀ u ySign t)
              (fun b ↦ (1 / 2 : ℝ) * (u t b ySign) ^ 2)) -
          mfgMeanTrajectory T m₀ u ySign T * (m + localField ε ySign)) := by rfl

/-- Closed-form value difference $z(t, y) = V(t, -1, y) - V(t, 1, y) =
\frac{2(m + y)}{|m + y|(T - t) + 1}$ solving `` (equation ``). -/
noncomputable def mfgZ (m T t y : ℝ) : ℝ :=
  2 * (m + y) / (|m + y| * (T - t) + 1)

/-- Definitional equality for `mfgZ`. -/
theorem mfgZ_def (m T t y : ℝ) :
    mfgZ m T t y = 2 * (m + y) / (|m + y| * (T - t) + 1) := by rfl

@[simp]
theorem mfgZ_apply (m T t y : ℝ) :
    mfgZ m T t y = 2 * (m + y) / (|m + y| * (T - t) + 1) := by rfl

/-- Closed-form MFG HJB value function $V(t, x, y)$ (equation ``). -/
noncomputable def mfgValue (m T t : ℝ) (b : Bool) (y : ℝ) : ℝ :=
  if Real.sign (m + y) = 0 ∨ Real.sign (m + y) = boolSpin b then
    -|m + y|
  else
    -|m + y| + 2 * |m + y| / (|m + y| * (T - t) + 1)

/-- Definitional equality for `mfgValue`. -/
theorem mfgValue_def (m T t : ℝ) (b : Bool) (y : ℝ) :
    mfgValue m T t b y =
      if Real.sign (m + y) = 0 ∨ Real.sign (m + y) = boolSpin b then
        -|m + y|
      else
        -|m + y| + 2 * |m + y| / (|m + y| * (T - t) + 1) := by rfl

/-- Optimal feedback control $u_*^m(t, x, y) = (\nabla V(t, x, y))^-$ for the MFG control
problem with target $m$. -/
noncomputable def mfgOptControl (m T ε : ℝ) : MFGControl :=
  fun t b ySign ↦
    negPart (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' (localField ε ySign)) b)

/-- Definitional equality for `mfgOptControl`. -/
theorem mfgOptControl_def (m T ε : ℝ) (t : ℝ) (b ySign : Bool) :
    mfgOptControl m T ε t b ySign =
      negPart (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' (localField ε ySign)) b) := by rfl

@[simp]
theorem mfgOptControl_apply (m T ε : ℝ) (t : ℝ) (b ySign : Bool) :
    mfgOptControl m T ε t b ySign =
      negPart (twoStateFlipGrad (fun b' ↦ mfgValue m T t b' (localField ε ySign)) b) := by rfl

/-- Closed-form conditional mean $m(t, y) = \mathbb{E}_y[x_*^m(t)]$ solving the Kolmogorov
forward ODE $\dot m(t, y) = -m(t, y) |z(t, y)| + z(t, y)$ with $m(0, y) = m_0$ for all $(m, y)$,
including the boundary $m + y = 0$. -/
noncomputable def mfgCondMean (m T m₀ t y : ℝ) : ℝ :=
  let q := ((|m + y| * (T - t) + 1) / (|m + y| * T + 1)) ^ 2
  Real.sign (m + y) * (1 - q) + m₀ * q

/-- Definitional equality for `mfgCondMean`. -/
theorem mfgCondMean_def (m T m₀ t y : ℝ) :
    mfgCondMean m T m₀ t y =
      Real.sign (m + y) * (1 - ((|m + y| * (T - t) + 1) / (|m + y| * T + 1)) ^ 2) +
        m₀ * ((|m + y| * (T - t) + 1) / (|m + y| * T + 1)) ^ 2 := by rfl

@[simp]
theorem mfgCondMean_apply (m T m₀ t y : ℝ) :
    mfgCondMean m T m₀ t y =
      Real.sign (m + y) * (1 - ((|m + y| * (T - t) + 1) / (|m + y| * T + 1)) ^ 2) +
        m₀ * ((|m + y| * (T - t) + 1) / (|m + y| * T + 1)) ^ 2 := by rfl

/-- Literal factored expression printed in equation `` using `Real.sign`, which agrees
with `mfgCondMean` whenever $m + y \ne 0$ or $m_0 = 0$ but evaluates to $0$ when $m + y = 0$. -/
noncomputable def mfgCondMeanPrinted (m T m₀ t y : ℝ) : ℝ :=
  let ρ := Real.sign (m + y)
  ρ * (1 - (1 - ρ * m₀) * ((|m + y| * (T - t) + 1) / (|m + y| * T + 1)) ^ 2)

/-- Definitional equality for `mfgCondMeanPrinted`. -/
theorem mfgCondMeanPrinted_def (m T m₀ t y : ℝ) :
    mfgCondMeanPrinted m T m₀ t y =
      Real.sign (m + y) *
        (1 - (1 - Real.sign (m + y) * m₀) *
          ((|m + y| * (T - t) + 1) / (|m + y| * T + 1)) ^ 2) := by rfl

/-- Unconditional expected state $\mathbb{E}[x_*^m(t)] = \frac{1}{2}(m(t, \epsilon) +
m(t, -\epsilon))$ under the optimal control `mfgOptControl` (equation ``). -/
noncomputable def mfgMean (m T ε m₀ t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (mfgCondMean m T m₀ t ε + mfgCondMean m T m₀ t (-ε))

/-- Definitional equality for `mfgMean`. -/
theorem mfgMean_def (m T ε m₀ t : ℝ) :
    mfgMean m T ε m₀ t =
      (1 / 2 : ℝ) * (mfgCondMean m T m₀ t ε + mfgCondMean m T m₀ t (-ε)) := by rfl

@[simp]
theorem mfgMean_apply (m T ε m₀ t : ℝ) :
    mfgMean m T ε m₀ t =
      (1 / 2 : ℝ) * (mfgCondMean m T m₀ t ε + mfgCondMean m T m₀ t (-ε)) := by rfl

/-! ### Section 3: Consistency equation, equilibria classes, $T^*$, and $V(s, \epsilon, m_0)$ -/

/-- Terminal expected state $\Phi(m, \epsilon, T, m_0) = \mathbb{E}[x_*^m(T)]$ forming the
left-hand side of the MFG consistency equation $m = \mathbb{E}[x_*^m(T)]$. -/
noncomputable def consistencyLHS (m ε T m₀ : ℝ) : ℝ :=
  mfgMean m T ε m₀ T

/-- Definitional equality for `consistencyLHS`. -/
theorem consistencyLHS_def (m ε T m₀ : ℝ) :
    consistencyLHS m ε T m₀ = mfgMean m T ε m₀ T := by rfl

@[simp]
theorem consistencyLHS_apply (m ε T m₀ : ℝ) :
    consistencyLHS m ε T m₀ =
      (1 / 2 : ℝ) *
        (Real.sign (m + ε) * (1 - 1 / (|m + ε| * T + 1) ^ 2) + m₀ / (|m + ε| * T + 1) ^ 2 +
         (Real.sign (m - ε) * (1 - 1 / (|m - ε| * T + 1) ^ 2) + m₀ / (|m - ε| * T + 1) ^ 2)) := by
  simp only [consistencyLHS, mfgMean, mfgCondMean, ← sub_eq_add_neg, sub_self, mul_zero,
    zero_add, div_pow, one_pow]
  ring

/-- Literal factored expression printed on the left-hand side of equation `` under
`Real.sign`. -/
noncomputable def consistencyLHSPrinted (m ε T m₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sign (m + ε) *
      (1 - (1 - Real.sign (m + ε) * m₀) / (|m + ε| * T + 1) ^ 2) +
    (1 / 2 : ℝ) * Real.sign (m - ε) *
      (1 - (1 - Real.sign (m - ε) * m₀) / (|m - ε| * T + 1) ^ 2)

/-- Definitional equality for `consistencyLHSPrinted`. -/
theorem consistencyLHSPrinted_def (m ε T m₀ : ℝ) :
    consistencyLHSPrinted m ε T m₀ =
      (1 / 2 : ℝ) * Real.sign (m + ε) *
          (1 - (1 - Real.sign (m + ε) * m₀) / (|m + ε| * T + 1) ^ 2) +
        (1 / 2 : ℝ) * Real.sign (m - ε) *
          (1 - (1 - Real.sign (m - ε) * m₀) / (|m - ε| * T + 1) ^ 2) := by rfl

/-- Fixed-point consistency gap $F(m, \epsilon, T, m_0) = \mathbb{E}[x_*^m(T)] - m$, whose zeros
are the MFG equilibria (matching equations `` and ``). -/
noncomputable def consistencyGap (m ε T m₀ : ℝ) : ℝ :=
  consistencyLHS m ε T m₀ - m

/-- Definitional equality for `consistencyGap`. -/
theorem consistencyGap_def (m ε T m₀ : ℝ) :
    consistencyGap m ε T m₀ = consistencyLHS m ε T m₀ - m := by rfl

@[simp]
theorem consistencyGap_apply (m ε T m₀ : ℝ) :
    consistencyGap m ε T m₀ = consistencyLHS m ε T m₀ - m := by rfl

/-- An equilibrium of the mean field game is a real number $m \in [-1, 1]$ solving the
consistency equation $\mathbb{E}[x_*^m(T)] = m$ (equivalently `consistencyGap m ε T m₀ = 0`). -/
def IsMFGEquilibrium (ε T m₀ m : ℝ) : Prop :=
  m ∈ Icc (-1 : ℝ) 1 ∧ consistencyGap m ε T m₀ = 0

/-- Definitional equality for `IsMFGEquilibrium`. -/
theorem isMFGEquilibrium_def (ε T m₀ m : ℝ) :
    IsMFGEquilibrium ε T m₀ m = (m ∈ Icc (-1 : ℝ) 1 ∧ consistencyGap m ε T m₀ = 0) := by rfl

@[simp]
theorem isMFGEquilibrium_iff {ε T m₀ m : ℝ} :
    IsMFGEquilibrium ε T m₀ m ↔ m ∈ Icc (-1 : ℝ) 1 ∧ consistencyGap m ε T m₀ = 0 := by rfl

/-- Polarized coherent equilibrium: an equilibrium $m \in (\epsilon, 1]$ (Section 3,
Proposition 3.1). -/
def IsPolarizedCoherentEq (ε T m₀ m : ℝ) : Prop :=
  m ∈ Ioc ε 1 ∧ consistencyGap m ε T m₀ = 0

/-- Definitional equality for `IsPolarizedCoherentEq`. -/
theorem isPolarizedCoherentEq_def (ε T m₀ m : ℝ) :
    IsPolarizedCoherentEq ε T m₀ m = (m ∈ Ioc ε 1 ∧ consistencyGap m ε T m₀ = 0) := by rfl

@[simp]
theorem isPolarizedCoherentEq_iff {ε T m₀ m : ℝ} :
    IsPolarizedCoherentEq ε T m₀ m ↔ m ∈ Ioc ε 1 ∧ consistencyGap m ε T m₀ = 0 := by rfl

/-- Polarized incoherent equilibrium in $[-1, -\epsilon)$ (Proposition 3.2). -/
def IsPolarizedIncoherentEq (ε T m₀ m : ℝ) : Prop :=
  m ∈ Ico (-1 : ℝ) (-ε) ∧ consistencyGap m ε T m₀ = 0

/-- Definitional equality for `IsPolarizedIncoherentEq`. -/
theorem isPolarizedIncoherentEq_def (ε T m₀ m : ℝ) :
    IsPolarizedIncoherentEq ε T m₀ m = (m ∈ Ico (-1 : ℝ) (-ε) ∧ consistencyGap m ε T m₀ = 0) :=
  by rfl

@[simp]
theorem isPolarizedIncoherentEq_iff {ε T m₀ m : ℝ} :
    IsPolarizedIncoherentEq ε T m₀ m ↔ m ∈ Ico (-1 : ℝ) (-ε) ∧ consistencyGap m ε T m₀ = 0 :=
  by rfl

/-- Unpolarized coherent equilibrium in $(0, \epsilon]$ (Section 3, Table 1). -/
def IsUnpolarizedCoherentEq (ε T m₀ m : ℝ) : Prop :=
  m ∈ Ioc 0 ε ∧ consistencyGap m ε T m₀ = 0

/-- Definitional equality for `IsUnpolarizedCoherentEq`. -/
theorem isUnpolarizedCoherentEq_def (ε T m₀ m : ℝ) :
    IsUnpolarizedCoherentEq ε T m₀ m = (m ∈ Ioc 0 ε ∧ consistencyGap m ε T m₀ = 0) := by rfl

@[simp]
theorem isUnpolarizedCoherentEq_iff {ε T m₀ m : ℝ} :
    IsUnpolarizedCoherentEq ε T m₀ m ↔ m ∈ Ioc 0 ε ∧ consistencyGap m ε T m₀ = 0 := by rfl

/-- Unpolarized incoherent equilibrium in $[-\epsilon, 0)$ (Proposition 3.4). -/
def IsUnpolarizedIncoherentEq (ε T m₀ m : ℝ) : Prop :=
  m ∈ Ico (-ε) 0 ∧ consistencyGap m ε T m₀ = 0

/-- Definitional equality for `IsUnpolarizedIncoherentEq`. -/
theorem isUnpolarizedIncoherentEq_def (ε T m₀ m : ℝ) :
    IsUnpolarizedIncoherentEq ε T m₀ m = (m ∈ Ico (-ε) 0 ∧ consistencyGap m ε T m₀ = 0) := by rfl

@[simp]
theorem isUnpolarizedIncoherentEq_iff {ε T m₀ m : ℝ} :
    IsUnpolarizedIncoherentEq ε T m₀ m ↔ m ∈ Ico (-ε) 0 ∧ consistencyGap m ε T m₀ = 0 := by rfl

/-- Tangency of a real function $z = f(x)$ to the horizontal axis $z = 0$ on a subset $I$:
existence of $x \in I$ with $f(x) = 0$ and $f'(x) = 0$. -/
def IsTangentToZeroOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ x ∈ I, f x = 0 ∧ deriv f x = 0

/-- Definitional equality for `IsTangentToZeroOn`. -/
theorem isTangentToZeroOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    IsTangentToZeroOn f I = (∃ x ∈ I, f x = 0 ∧ deriv f x = 0) := by rfl

@[simp]
theorem isTangentToZeroOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    IsTangentToZeroOn f I ↔ ∃ x ∈ I, f x = 0 ∧ deriv f x = 0 := by rfl

/-- Critical horizon $T^*(\epsilon, m_0) = -\frac{1}{2\epsilon} +
\frac{1}{2\epsilon}\sqrt{\frac{1 - m_0}{1 + m_0 - 2\epsilon}}$ at which $m = \epsilon$ solves
the consistency equation (equation ``). -/
noncomputable def tStar (ε m₀ : ℝ) : ℝ :=
  -1 / (2 * ε) + (1 / (2 * ε)) * Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε))

/-- Definitional equality for `tStar`. -/
theorem tStar_def (ε m₀ : ℝ) :
    tStar ε m₀ = -1 / (2 * ε) + (1 / (2 * ε)) * Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε)) := by rfl

@[simp]
theorem tStar_apply (ε m₀ : ℝ) :
    tStar ε m₀ = -1 / (2 * ε) + (1 / (2 * ε)) * Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε)) := by rfl

/-- Corrected auxiliary function $V(s, \epsilon, m_0) = W(\sqrt{s}, \epsilon, m_0)$ governing
interior tangencies of unpolarized coherent equilibria in Proposition 3.3(iii) and Lemma A.1,
with exponent $2/3$ in the second radical term matching $\frac{dU}{du}$ and equation (1189). -/
noncomputable def unpolarizedAuxV (s ε m₀ : ℝ) : ℝ :=
  (Real.sqrt s / 8) *
      (16 + Real.sqrt s * (16 + 3 * m₀ * (2 * m₀ / (ε * s)) ^ (1 / 3 : ℝ))) +
    (ε / 2) * (1 + Real.sqrt s) ^ 2 *
      (-2 - 4 * Real.sqrt s + s * (-2 + 3 * (2 * m₀ / (ε * s)) ^ (2 / 3 : ℝ)))

/-- Definitional equality for `unpolarizedAuxV`. -/
theorem unpolarizedAuxV_def (s ε m₀ : ℝ) :
    unpolarizedAuxV s ε m₀ =
      (Real.sqrt s / 8) *
          (16 + Real.sqrt s * (16 + 3 * m₀ * (2 * m₀ / (ε * s)) ^ (1 / 3 : ℝ))) +
        (ε / 2) * (1 + Real.sqrt s) ^ 2 *
          (-2 - 4 * Real.sqrt s + s * (-2 + 3 * (2 * m₀ / (ε * s)) ^ (2 / 3 : ℝ))) := by rfl

/-- Literal expression for $V(s, \epsilon, m_0)$ as printed in Proposition 3.3(iii) (line 499),
carrying exponent $1/3$ in place of $2/3$ in the second radical term. -/
noncomputable def unpolarizedAuxVPrinted (s ε m₀ : ℝ) : ℝ :=
  (Real.sqrt s / 8) *
      (16 + Real.sqrt s * (16 + 3 * m₀ * (2 * m₀ / (ε * s)) ^ (1 / 3 : ℝ))) +
    (ε / 2) * (1 + Real.sqrt s) ^ 2 *
      (-2 - 4 * Real.sqrt s + s * (-2 + 3 * (2 * m₀ / (ε * s)) ^ (1 / 3 : ℝ)))

/-- Definitional equality for `unpolarizedAuxVPrinted`. -/
theorem unpolarizedAuxVPrinted_def (s ε m₀ : ℝ) :
    unpolarizedAuxVPrinted s ε m₀ =
      (Real.sqrt s / 8) *
          (16 + Real.sqrt s * (16 + 3 * m₀ * (2 * m₀ / (ε * s)) ^ (1 / 3 : ℝ))) +
        (ε / 2) * (1 + Real.sqrt s) ^ 2 *
          (-2 - 4 * Real.sqrt s + s * (-2 + 3 * (2 * m₀ / (ε * s)) ^ (1 / 3 : ℝ))) := by rfl

end Papers.arxiv_2107_06667
