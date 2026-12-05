module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamil Łopuszański, Jacek Miękisz, "Random
   walks with asymmetric time delays", arXiv:2104.05342 (v1), https://arxiv.org/abs/2104.05342,
   DOI: https://doi.org/10.1103/PhysRevE.105.064131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.Process.MarkovChain

/-!
# Higher-Order Markov Chain and Smooth Fitness Model for Asymmetric Delayed Random Walks

This module formalizes Section "Stochastic dynamics with time delays" (lines 90–115, Eqs. (2),
(3a), and (3b)) of Kamil Łopuszański and Jacek Miękisz, *Random walks with asymmetric time delays*,
`arXiv:2104.05342` (`v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `History`: consistent nearest-neighbor histories `(x(t - τ), ..., x(t))` of length `τ + 1` in
  `ℤ`, equipped with `History.ext`, `Countable`, discrete `MeasurableSpace`, and
  `MeasurableSingletonClass`.
* `stepRight`, `stepLeft`: right and left history shift updates, with evaluation lemmas and
  `stepRight_ne_stepLeft`.
* `rightProb`, `leftProb`: single-step right and left transition probabilities (Eq. (2)), with
  sum-to-one and `[0, 1]` bounds whenever `fA, fB : ℤ → [0, 1]` and `ω ∈ [0, 1]`.
* `smoothFitnessA`, `smoothFitnessB`: smooth hyperbolic-tangent fitness functions (Eqs. (3a)–(3b)),
  with `(0, 1)` range bounds, spatial reflection symmetry, and strict monotonicity.
* `historyKernel`, `historyChainLaw`: the Markov transition kernel and canonical path law on
  `History τ`, with `IsMarkovKernel` and singleton transition evaluations.
* `stateMarginal`, `expectedPosition`: physical-state marginal law on `ℤ` and mean walker position,
  with total-probability singleton decomposition and zero-mean reflection symmetry for `τ = 0`.

## Source correspondence

* Consistent history space `{x(t - τ), ..., x(t)}` (line 95) ↦ `History τ`.
* Right and left step updates `x(t + 1) = x(t) ± 1` (lines 96–100) ↦ `stepRight`, `stepLeft`.
* Transition probability `p₊` and `p₋ = 1 - p₊` (Eq. (2)) ↦
  `rightProb`, `leftProb`.
* Hyperbolic-tangent fitness functions `f_A`, `f_B` (Eqs. (3a)–(3b)) ↦ `smoothFitnessA`,
  `smoothFitnessB`.
* Higher-order Markov chain on histories and physical-state marginal `π` (line 115) ↦
  `historyKernel`, `historyChainLaw`, `stateMarginal`, `expectedPosition`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_05342

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-! ### Consistent Histories and Step Transitions -/

/-- A consistent nearest-neighbor walk history `(x(t - τ), ..., x(t))` of length `τ + 1` in `ℤ`,
satisfying `|x(t - τ + i + 1) - x(t - τ + i)| ≤ 1` at each step. -/
@[expose] def History (τ : ℕ) : Type :=
  { h : Fin (τ + 1) → ℤ // ∀ i : Fin τ, |h i.succ - h i.castSucc| ≤ 1 }

/-- Two consistent histories of length `τ + 1` are equal iff they agree at every index. -/
@[ext]
theorem History.ext {τ : ℕ} {h₁ h₂ : History τ} (h : ∀ i, h₁.1 i = h₂.1 i) : h₁ = h₂ :=
  Subtype.ext (funext h)

instance (τ : ℕ) : Countable (History τ) :=
  inferInstanceAs (Countable { h : Fin (τ + 1) → ℤ // ∀ i : Fin τ, |h i.succ - h i.castSucc| ≤ 1 })

instance (τ : ℕ) : MeasurableSpace (History τ) := ⊤

instance (τ : ℕ) : MeasurableSingletonClass (History τ) :=
  ⟨fun _ => trivial⟩

instance (τ : ℕ) : Inhabited (History τ) :=
  ⟨⟨fun _ => 0, fun _ => by simp⟩⟩

/-- When the delay `τ = 0`, the delayed index `0` and current index `Fin.last 0` coincide. -/
theorem history_zero_eval_zero_eq_last (h : History 0) : h.1 0 = h.1 (Fin.last 0) :=
  rfl

private def shiftSeq {τ : ℕ} (h : History τ) (next : ℤ) : Fin (τ + 1) → ℤ :=
  Fin.lastCases next (fun i : Fin τ => h.1 i.succ)

private theorem shiftSeq_adj {τ : ℕ} (h : History τ) {next : ℤ}
    (hnext : |next - h.1 (Fin.last τ)| ≤ 1) (i : Fin τ) :
    |shiftSeq h next i.succ - shiftSeq h next i.castSucc| ≤ 1 := by
  unfold shiftSeq
  rw [Fin.lastCases_castSucc]
  by_cases hlast : i.succ = Fin.last τ
  · rw [hlast, Fin.lastCases_last]
    exact hnext
  · have hij : i.1 + 1 < τ := by
      have hle : i.1 + 1 ≤ τ := Nat.succ_le_of_lt i.2
      have hne : i.1 + 1 ≠ τ := fun hEq => hlast (Fin.ext hEq)
      omega
    let j : Fin τ := ⟨i.1 + 1, hij⟩
    have hj_cast : j.castSucc = i.succ := Fin.ext rfl
    rw [← hj_cast, Fin.lastCases_castSucc]
    exact h.2 j

/-- Update a history `h` by shifting the window forward by one step and moving right (`+ 1`). -/
def stepRight {τ : ℕ} (h : History τ) : History τ :=
  ⟨shiftSeq h (h.1 (Fin.last τ) + 1), shiftSeq_adj h (by simp)⟩

/-- Update a history `h` by shifting the window forward by one step and moving left (`- 1`). -/
def stepLeft {τ : ℕ} (h : History τ) : History τ :=
  ⟨shiftSeq h (h.1 (Fin.last τ) - 1), shiftSeq_adj h (by simp)⟩

@[simp]
theorem stepRight_apply_castSucc {τ : ℕ} (h : History τ) (i : Fin τ) :
    (stepRight h).1 i.castSucc = h.1 i.succ := by
  simp [stepRight, shiftSeq]

@[simp]
theorem stepRight_apply_last {τ : ℕ} (h : History τ) :
    (stepRight h).1 (Fin.last τ) = h.1 (Fin.last τ) + 1 := by
  simp [stepRight, shiftSeq]

@[simp]
theorem stepLeft_apply_castSucc {τ : ℕ} (h : History τ) (i : Fin τ) :
    (stepLeft h).1 i.castSucc = h.1 i.succ := by
  simp [stepLeft, shiftSeq]

@[simp]
theorem stepLeft_apply_last {τ : ℕ} (h : History τ) :
    (stepLeft h).1 (Fin.last τ) = h.1 (Fin.last τ) - 1 := by
  simp [stepLeft, shiftSeq]

/-- Moving right and moving left from any history always yield distinct successor histories. -/
theorem stepRight_ne_stepLeft {τ : ℕ} (h : History τ) : stepRight h ≠ stepLeft h := by
  intro heq
  have hlast := congr_arg (fun k : History τ => k.1 (Fin.last τ)) heq
  simp only [stepRight_apply_last, stepLeft_apply_last] at hlast
  omega

/-! ### Transition Probabilities (Eq. 2) -/

/-- Right-step transition probability `p₊` at history `h` (Eq. (2)):
`p₊(h) = 1 / 2 + ω * (f_A(x(t - τ)) - f_B(x(t))) / 2`. -/
def rightProb (fA fB : ℤ → ℝ) (ω : ℝ) {τ : ℕ} (h : History τ) : ℝ :=
  1 / 2 + ω * (fA (h.1 0) - fB (h.1 (Fin.last τ))) / 2

/-- Left-step transition probability `p₋ = 1 - p₊` at history `h`. -/
def leftProb (fA fB : ℤ → ℝ) (ω : ℝ) {τ : ℕ} (h : History τ) : ℝ :=
  1 - rightProb fA fB ω h

/-- Unapplied formula for `rightProb`. -/
theorem rightProb_def (fA fB : ℤ → ℝ) (ω : ℝ) {τ : ℕ} (h : History τ) :
    rightProb fA fB ω h = 1 / 2 + ω * (fA (h.1 0) - fB (h.1 (Fin.last τ))) / 2 := by
  unfold rightProb
  rfl

/-- Unapplied formula for `leftProb`. -/
theorem leftProb_def (fA fB : ℤ → ℝ) (ω : ℝ) {τ : ℕ} (h : History τ) :
    leftProb fA fB ω h = 1 - rightProb fA fB ω h := by
  unfold leftProb
  rfl

/-- The right and left step probabilities sum to `1`. -/
@[simp]
theorem rightProb_add_leftProb (fA fB : ℤ → ℝ) (ω : ℝ) {τ : ℕ} (h : History τ) :
    rightProb fA fB ω h + leftProb fA fB ω h = 1 := by
  unfold leftProb
  ring

/-- `rightProb` is non-negative when `fA`, `fB` take values in `[0, 1]` and `ω ∈ [0, 1]`. -/
theorem rightProb_nonneg {fA fB : ℤ → ℝ} {ω : ℝ}
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) {τ : ℕ} (h : History τ) :
    0 ≤ rightProb fA fB ω h := by
  have ha := hfA (h.1 0)
  have hb := hfB (h.1 (Fin.last τ))
  unfold rightProb
  nlinarith

/-- `rightProb` is at most `1` when `fA`, `fB` take values in `[0, 1]` and `ω ∈ [0, 1]`. -/
theorem rightProb_le_one {fA fB : ℤ → ℝ} {ω : ℝ}
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) {τ : ℕ} (h : History τ) :
    rightProb fA fB ω h ≤ 1 := by
  have ha := hfA (h.1 0)
  have hb := hfB (h.1 (Fin.last τ))
  unfold rightProb
  nlinarith

/-- `leftProb` is non-negative when `fA`, `fB` take values in `[0, 1]` and `ω ∈ [0, 1]`. -/
theorem leftProb_nonneg {fA fB : ℤ → ℝ} {ω : ℝ}
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) {τ : ℕ} (h : History τ) :
    0 ≤ leftProb fA fB ω h := by
  have hle := rightProb_le_one hfA hfB hω h
  unfold leftProb
  linarith

/-- `leftProb` is at most `1` when `fA`, `fB` take values in `[0, 1]` and `ω ∈ [0, 1]`. -/
theorem leftProb_le_one {fA fB : ℤ → ℝ} {ω : ℝ}
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) {τ : ℕ} (h : History τ) :
    leftProb fA fB ω h ≤ 1 := by
  have hnn := rightProb_nonneg hfA hfB hω h
  unfold leftProb
  linarith

/-! ### Smooth Hyperbolic-Tangent Fitness Functions (Eqs. 3a–3b) -/

/-- Smooth hyperbolic-tangent fitness function `f_A(x) = (tanh(-ρ (x - d)) + 1) / 2` (Eq. (3a)). -/
def smoothFitnessA (ρ d : ℝ) (x : ℤ) : ℝ :=
  (Real.tanh (-ρ * ((x : ℝ) - d)) + 1) / 2

/-- Smooth hyperbolic-tangent fitness function `f_B(x) = (tanh(ρ (x + d)) + 1) / 2` (Eq. (3b)). -/
def smoothFitnessB (ρ d : ℝ) (x : ℤ) : ℝ :=
  (Real.tanh (ρ * ((x : ℝ) + d)) + 1) / 2

/-- Unapplied formula for `smoothFitnessA`. -/
theorem smoothFitnessA_def (ρ d : ℝ) (x : ℤ) :
    smoothFitnessA ρ d x = (Real.tanh (-ρ * ((x : ℝ) - d)) + 1) / 2 := by
  unfold smoothFitnessA
  rfl

/-- Unapplied formula for `smoothFitnessB`. -/
theorem smoothFitnessB_def (ρ d : ℝ) (x : ℤ) :
    smoothFitnessB ρ d x = (Real.tanh (ρ * ((x : ℝ) + d)) + 1) / 2 := by
  unfold smoothFitnessB
  rfl

/-- Values of `smoothFitnessA` lie strictly inside `(0, 1)`. -/
theorem smoothFitnessA_mem_Ioo (ρ d : ℝ) (x : ℤ) :
    smoothFitnessA ρ d x ∈ Set.Ioo 0 1 := by
  have hlo := Real.neg_one_lt_tanh (-ρ * ((x : ℝ) - d))
  have hhi := Real.tanh_lt_one (-ρ * ((x : ℝ) - d))
  refine ⟨?_, ?_⟩ <;> unfold smoothFitnessA <;> linarith

/-- Values of `smoothFitnessB` lie strictly inside `(0, 1)`. -/
theorem smoothFitnessB_mem_Ioo (ρ d : ℝ) (x : ℤ) :
    smoothFitnessB ρ d x ∈ Set.Ioo 0 1 := by
  have hlo := Real.neg_one_lt_tanh (ρ * ((x : ℝ) + d))
  have hhi := Real.tanh_lt_one (ρ * ((x : ℝ) + d))
  refine ⟨?_, ?_⟩ <;> unfold smoothFitnessB <;> linarith

/-- `smoothFitnessA` takes values in `[0, 1]`. -/
theorem smoothFitnessA_nonneg_le_one (ρ d : ℝ) (x : ℤ) :
    0 ≤ smoothFitnessA ρ d x ∧ smoothFitnessA ρ d x ≤ 1 :=
  ⟨le_of_lt (smoothFitnessA_mem_Ioo ρ d x).1, le_of_lt (smoothFitnessA_mem_Ioo ρ d x).2⟩

/-- `smoothFitnessB` takes values in `[0, 1]`. -/
theorem smoothFitnessB_nonneg_le_one (ρ d : ℝ) (x : ℤ) :
    0 ≤ smoothFitnessB ρ d x ∧ smoothFitnessB ρ d x ≤ 1 :=
  ⟨le_of_lt (smoothFitnessB_mem_Ioo ρ d x).1, le_of_lt (smoothFitnessB_mem_Ioo ρ d x).2⟩

/-- Spatial reflection relates `smoothFitnessA` and `smoothFitnessB`: `f_A(-x) = f_B(x)`. -/
theorem smoothFitnessA_neg_eq_smoothFitnessB (ρ d : ℝ) (x : ℤ) :
    smoothFitnessA ρ d (-x) = smoothFitnessB ρ d x := by
  unfold smoothFitnessA smoothFitnessB
  push_cast
  congr 2
  ring

/-- For `ρ > 0`, `smoothFitnessA ρ d` is strictly antitone on `ℤ`. -/
theorem smoothFitnessA_strictAnti {ρ : ℝ} (hρ : 0 < ρ) (d : ℝ) :
    StrictAnti (smoothFitnessA ρ d) := by
  intro x y hxy
  have hxy' : (x : ℝ) < (y : ℝ) := Int.cast_lt.mpr hxy
  have harg : -ρ * ((y : ℝ) - d) < -ρ * ((x : ℝ) - d) := by nlinarith
  have htanh := Real.tanh_strictMono harg
  unfold smoothFitnessA
  linarith

/-- For `ρ > 0`, `smoothFitnessB ρ d` is strictly monotone on `ℤ`. -/
theorem smoothFitnessB_strictMono {ρ : ℝ} (hρ : 0 < ρ) (d : ℝ) :
    StrictMono (smoothFitnessB ρ d) := by
  intro x y hxy
  have hxy' : (x : ℝ) < (y : ℝ) := Int.cast_lt.mpr hxy
  have harg : ρ * ((x : ℝ) + d) < ρ * ((y : ℝ) + d) := by nlinarith
  have htanh := Real.tanh_strictMono harg
  unfold smoothFitnessB
  linarith

/-! ### Higher-Order Markov Chain Kernel and Path Law -/

/-- Package `rightProb` as an element of `unitInterval` under standard boundedness hypotheses. -/
def rightProbUnit (fA fB : ℤ → ℝ) (ω : ℝ)
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) {τ : ℕ} (h : History τ) : unitInterval :=
  ⟨rightProb fA fB ω h, ⟨rightProb_nonneg hfA hfB hω h, rightProb_le_one hfA hfB hω h⟩⟩

/-- Transition Markov kernel on `History τ` stepping to `stepRight h` with probability
`rightProb fA fB ω h` and to `stepLeft h` with probability `leftProb fA fB ω h`. -/
def historyKernel (fA fB : ℤ → ℝ) (ω : ℝ)
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) (τ : ℕ) : Kernel (History τ) (History τ) :=
  Kernel.ofFunOfCountable fun h =>
    bernoulliMeasure (stepRight h) (stepLeft h) (rightProbUnit fA fB ω hfA hfB hω h)

/-- Each row of `historyKernel` is the two-point Bernoulli measure on `stepRight h` and
`stepLeft h`. -/
theorem historyKernel_apply (fA fB : ℤ → ℝ) (ω : ℝ)
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) (τ : ℕ) (h : History τ) :
    historyKernel fA fB ω hfA hfB hω τ h =
      bernoulliMeasure (stepRight h) (stepLeft h) (rightProbUnit fA fB ω hfA hfB hω h) := by
  unfold historyKernel
  rfl

instance (fA fB : ℤ → ℝ) (ω : ℝ)
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) (τ : ℕ) :
    IsMarkovKernel (historyKernel fA fB ω hfA hfB hω τ) :=
  ⟨fun h => by rw [historyKernel_apply]; infer_instance⟩

/-- The transition probability from `h` to `stepRight h` equals `ENNReal.ofReal (rightProb ...)`. -/
@[simp]
theorem historyKernel_apply_stepRight (fA fB : ℤ → ℝ) (ω : ℝ)
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) (τ : ℕ) (h : History τ) :
    historyKernel fA fB ω hfA hfB hω τ h {stepRight h} =
      ENNReal.ofReal (rightProb fA fB ω h) := by
  rw [historyKernel_apply, bernoulliMeasure_apply_of_mem_of_notMem _
    (measurableSet_singleton _) (Set.mem_singleton _)
    (by simpa using (stepRight_ne_stepLeft h).symm)]
  exact ENNReal.ofReal_coe_nnreal.symm

/-- The transition probability from `h` to `stepLeft h` equals `ENNReal.ofReal (leftProb ...)`. -/
@[simp]
theorem historyKernel_apply_stepLeft (fA fB : ℤ → ℝ) (ω : ℝ)
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) (τ : ℕ) (h : History τ) :
    historyKernel fA fB ω hfA hfB hω τ h {stepLeft h} =
      ENNReal.ofReal (leftProb fA fB ω h) := by
  rw [historyKernel_apply, bernoulliMeasure_apply_of_notMem_of_mem _
    (measurableSet_singleton _) (by simpa using stepRight_ne_stepLeft h) (Set.mem_singleton _)]
  unfold leftProb
  change ↑(unitInterval.toNNReal (σ (rightProbUnit fA fB ω hfA hfB hω h))) =
    ENNReal.ofReal (1 - (rightProbUnit fA fB ω hfA hfB hω h : ℝ))
  rw [← unitInterval.coe_symm_eq _,
    ← unitInterval.coe_toNNReal (unitInterval.symm _), ENNReal.ofReal_coe_nnreal]

/-- Any successor history other than `stepRight h` and `stepLeft h` has zero transition mass. -/
theorem historyKernel_apply_eq_zero_of_ne (fA fB : ℤ → ℝ) (ω : ℝ)
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) (τ : ℕ) {h h' : History τ}
    (hneR : h' ≠ stepRight h) (hneL : h' ≠ stepLeft h) :
    historyKernel fA fB ω hfA hfB hω τ h {h'} = 0 := by
  rw [historyKernel_apply, bernoulliMeasure_apply_of_notMem_of_notMem _
    (measurableSet_singleton _) (by simpa using hneR.symm) (by simpa using hneL.symm)]

/-- Canonical trajectory law on `ℕ → History τ` starting from initial history distribution `ν`. -/
def historyChainLaw (fA fB : ℤ → ℝ) (ω : ℝ)
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) (τ : ℕ) (ν : Measure (History τ)) :
    Measure (ℕ → History τ) :=
  TauCeti.Probability.markovChainLaw ν (historyKernel fA fB ω hfA hfB hω τ)

instance (fA fB : ℤ → ℝ) (ω : ℝ)
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) (τ : ℕ) (ν : Measure (History τ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (historyChainLaw fA fB ω hfA hfB hω τ ν) := by
  unfold historyChainLaw
  infer_instance

/-- Time-`0` marginal of `historyChainLaw` recovers the initial distribution `ν`. -/
theorem historyChainLaw_map_eval_zero (fA fB : ℤ → ℝ) (ω : ℝ)
    (hfA : ∀ x, 0 ≤ fA x ∧ fA x ≤ 1) (hfB : ∀ x, 0 ≤ fB x ∧ fB x ≤ 1)
    (hω : 0 ≤ ω ∧ ω ≤ 1) (τ : ℕ) (ν : Measure (History τ)) :
    (historyChainLaw fA fB ω hfA hfB hω τ ν).map (fun traj => traj 0) = ν :=
  TauCeti.Probability.markovChainLaw_map_eval_zero ν (historyKernel fA fB ω hfA hfB hω τ)

/-! ### Physical-State Marginal and Expected Position -/

/-- Marginal distribution on the physical state space `ℤ` obtained by projecting a history
distribution `πh` onto the current position `h.1 (Fin.last τ)` (line 115). -/
def stateMarginal {τ : ℕ} (πh : Measure (History τ)) : Measure ℤ :=
  πh.map (fun h => h.1 (Fin.last τ))

/-- Unapplied formula for `stateMarginal`. -/
theorem stateMarginal_def {τ : ℕ} (πh : Measure (History τ)) :
    stateMarginal πh = πh.map (fun h => h.1 (Fin.last τ)) := by
  unfold stateMarginal
  rfl

/-- Expected physical position `∑' x : ℤ, x * π({x})` with respect to a measure `π` on `ℤ`. -/
def expectedPosition (π : Measure ℤ) : ℝ :=
  ∫ x : ℤ, (x : ℝ) ∂π

/-- Unapplied formula for `expectedPosition`. -/
theorem expectedPosition_def (π : Measure ℤ) :
    expectedPosition π = ∫ x : ℤ, (x : ℝ) ∂π := by
  unfold expectedPosition
  rfl

/-- Total probability formula relating physical-state singleton probabilities `π({x})` to
history singleton probabilities `πh({h})` (line 115). -/
theorem stateMarginal_singleton_eq_tsum {τ : ℕ} (πh : Measure (History τ)) (x : ℤ) :
    stateMarginal πh {x} = ∑' h : History τ, if h.1 (Fin.last τ) = x then πh {h} else 0 := by
  rw [stateMarginal, Measure.map_apply Measurable.of_discrete (measurableSet_singleton x)]
  conv_lhs => rw [← MeasureTheory.Measure.sum_smul_dirac πh]
  rw [Measure.sum_apply _ (Measurable.of_discrete (measurableSet_singleton x))]
  refine tsum_congr fun h => ?_
  by_cases hh : h.1 (Fin.last τ) = x
  · simp [hh]
  · simp [hh]

/-- In the zero-delay regime (`τ = 0`), any integrable reflection-symmetric distribution on `ℤ`
has zero expected walker position (lines 90 and 232). -/
theorem zero_delay_symmetric_expectedPosition_zero {π : Measure ℤ} [IsFiniteMeasure π]
    (hint : Integrable (fun x : ℤ => (x : ℝ)) π) (hsym : ∀ x : ℤ, π {-x} = π {x}) :
    expectedPosition π = 0 := by
  unfold expectedPosition
  rw [MeasureTheory.integral_countable hint]
  have hneg :
      (∑' x : ℤ, π.real {x} • (x : ℝ)) = ∑' x : ℤ, -(π.real {x} • (x : ℝ)) := by
    conv_lhs => rw [← (Equiv.neg ℤ).tsum_eq (fun x : ℤ => π.real {x} • (x : ℝ))]
    refine tsum_congr fun x => ?_
    have hfin : π {x} ≠ ⊤ := measure_ne_top π {x}
    have hreal : π.real {-x} = π.real {x} := by
      simp [Measure.real, hsym x]
    simp [hreal]
  rw [tsum_neg] at hneg
  linarith

end Papers.arxiv_2104_05342
