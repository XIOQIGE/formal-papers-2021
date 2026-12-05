module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahan Claes, Wim van Dam, "Instance
   Independence of Single Layer Quantum Approximate Optimization Algorithm on Mixed-Spin Models
   at Infinite Size", arXiv:2102.12043, https://arxiv.org/abs/2102.12043, DOI:
   https://doi.org/10.22331/q-2021-09-15-542. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Single-Layer QAOA on Mixed-Spin SK Models

This module defines the mathematical objects of Jahan Claes and Wim van Dam,
*Instance Independence of Single Layer Quantum Approximate Optimization Algorithm on Mixed-Spin
Models at Infinite Size* (`arXiv:2102.12043`, Sections 2–4):

- `SpinSubset n d`: subsets `S ⊆ Fin n` of cardinality `1 ≤ |S| ≤ d` indexing random couplings.
- `spinProd`, `mixedSpinEnergy`, `mixedSpinHamiltonian`: the mixed-spin Sherrington–Kirkpatrick
  Hamiltonian `H = ∑_{q=1}^d n^{(1-q)/2} ∑_{|S|=q} J_S Z_S` (Eq. `eq:MixedSKModelDefn`).
- `mixerHamiltonian`, `uniformState`, `qaoaState`, `qaoaStateDepthP`, `qaoaExpect`,
  `qaoaRealExpect`: the transverse-field mixer `B = ∑_j X_j`, uniform superposition `|Σ⟩`,
  QAOA states (Eq. 1), and quantum expectation values `⟨O⟩` (Eq. 2).
- `couplingMeasure`: the canonical product Gaussian law `∏_S N(0, σ_{|S|}^2)` on couplings.
- `limitingEnergy`, `mixturePoly`, `qWeight`, `fSketch`, `gSketch`, `gBar`, `sketchTermA`,
  `sketchTermB`, `sketchSumT`: the asymptotic energy formula (Eqs. `eq:firstMomentResult`,
  `eq:firstMomentResultMontanariForm`) and the sketch-sum machinery of Section 4.
-/

public section

namespace Papers.arxiv_2102_12043

open scoped BigOperators
open Complex Matrix MeasureTheory ProbabilityTheory Cslib.BitString Cslib.Quantum

/-- Subsets `S ⊆ Fin n` of size `1 ≤ |S| ≤ d` indexing the `q`-body couplings `J_S`
in Eq. `eq:MixedSKModelDefn` of `arXiv:2102.12043`. -/
abbrev SpinSubset (n d : ℕ) : Type :=
  { S : Finset (Fin n) // 1 ≤ S.card ∧ S.card ≤ d }

/-- A configuration of `n` Ising spins in `{±1}^n`, encoded as `Fin n → Bool` with
`Cslib.BitString.signVal` sending `false ↦ +1` and `true ↦ -1`. -/
abbrev SpinConfig (n : ℕ) : Type := Fin n → Bool

/-- Product `z_S = ∏_{i ∈ S} z_i ∈ {±1}` of the spin values on a subset `S ⊆ Fin n`. -/
def spinProd {n : ℕ} (S : Finset (Fin n)) (z : SpinConfig n) : ℝ :=
  ∏ i ∈ S, signVal (z i)

/-- `spinProd` evaluates as the product of `signVal (z i)` over `i ∈ S`. -/
theorem spinProd_eq_prod {n : ℕ} (S : Finset (Fin n)) (z : SpinConfig n) :
    spinProd S z = ∏ i ∈ S, signVal (z i) := by rfl

/-- Classical cost function `H(z) = ∑_{q=1}^d n^{(1-q)/2} ∑_{|S|=q} J_S z_S` of the
mixed-spin Sherrington–Kirkpatrick model (Eq. `eq:MixedSKModelDefn`). -/
noncomputable def mixedSpinEnergy (n d : ℕ) (J : SpinSubset n d → ℝ) (z : SpinConfig n) : ℝ :=
  ∑ S : SpinSubset n d, (n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * J S * spinProd S.1 z

/-- Expansion of `mixedSpinEnergy` as a sum over `SpinSubset n d`. -/
theorem mixedSpinEnergy_eq_sum (n d : ℕ) (J : SpinSubset n d → ℝ) (z : SpinConfig n) :
    mixedSpinEnergy n d J z =
      ∑ S : SpinSubset n d, (n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * J S * spinProd S.1 z := by rfl

/-- Indicator bitstring of a subset `S ⊆ Fin n`, sending `i ↦ true` iff `i ∈ S`. -/
def subsetIndicator {n : ℕ} (S : Finset (Fin n)) : SpinConfig n :=
  fun i ↦ decide (i ∈ S)

/-- Evaluation of `subsetIndicator` at a coordinate `i`. -/
@[simp] theorem subsetIndicator_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    subsetIndicator S i = decide (i ∈ S) := by rfl

/-- Diagonal quantum Hamiltonian `H = ∑_{q=1}^d n^{(1-q)/2} ∑_{|S|=q} J_S Z_S` on `n` qubits
(Eq. `eq:MixedSKModelDefn`), built from `Cslib.Quantum.pauliZPow`. -/
noncomputable def mixedSpinHamiltonian (n d : ℕ) (J : SpinSubset n d → ℝ) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  ∑ S : SpinSubset n d,
    (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * J S : ℝ) : ℂ) •
      pauliZPow (subsetIndicator S.1)

/-- Expansion of `mixedSpinHamiltonian` as a sum of weighted Pauli-`Z` strings. -/
theorem mixedSpinHamiltonian_eq_sum (n d : ℕ) (J : SpinSubset n d → ℝ) :
    mixedSpinHamiltonian n d J =
      ∑ S : SpinSubset n d,
        (((n : ℝ) ^ ((1 - (S.1.card : ℝ)) / 2) * J S : ℝ) : ℂ) •
          pauliZPow (subsetIndicator S.1) := by rfl

/-- Mixing Hamiltonian `B = ∑_{j=1}^n X_j` on `n` qubits (Section 2), built from
`Cslib.Quantum.pauliXPow`. -/
def mixerHamiltonian (n : ℕ) : Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  ∑ j : Fin n, pauliXPow (Pi.single j true)

/-- Expansion of `mixerHamiltonian` as the sum of single-qubit `X_j` operators. -/
theorem mixerHamiltonian_eq_sum (n : ℕ) :
    mixerHamiltonian n = ∑ j : Fin n, pauliXPow (Pi.single j true) := by rfl

/-- Uniform superposition initial state `|Σ⟩ = 2^{-n/2} ∑_{z ∈ {±1}^n} |z⟩` (Section 2 & 4). -/
noncomputable def uniformState (n : ℕ) : EuclideanSpace ℂ (SpinConfig n) :=
  ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) • ∑ z : SpinConfig n, ket z

/-- Coordinates of the uniform superposition state `|Σ⟩` in the `Z`-basis. -/
@[simp] theorem uniformState_ofLp (n : ℕ) (z : SpinConfig n) :
    (uniformState n).ofLp z = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) := by
  simp [uniformState, ket_apply]

/-- Depth-`p` QAOA unitary evolution operator
`e^{-i β_p B} e^{-i γ_p H} ⋯ e^{-i β_1 B} e^{-i γ_1 H}` (Section 2, Eq. 1). -/
noncomputable def qaoaUnitaryDepthP (n p : ℕ)
    (H : Matrix (SpinConfig n) (SpinConfig n) ℂ) (β γ : Fin p → ℝ) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  (List.ofFn (fun k : Fin p ↦
    NormedSpace.exp ((-Complex.I * (β k : ℂ)) • mixerHamiltonian n) *
      NormedSpace.exp ((-Complex.I * (γ k : ℂ)) • H))).reverse.prod

/-- Depth-`p` QAOA state `|β_1,…,β_p; γ_1,…,γ_p⟩` (Section 2, Eq. 1). -/
noncomputable def qaoaStateDepthP (n p : ℕ)
    (H : Matrix (SpinConfig n) (SpinConfig n) ℂ) (β γ : Fin p → ℝ) :
    EuclideanSpace ℂ (SpinConfig n) :=
  WithLp.toLp 2 (qaoaUnitaryDepthP n p H β γ *ᵥ (uniformState n).ofLp)

/-- Depth-1 QAOA unitary operator `e^{-i β B} e^{-i γ H}` (Section 2). -/
noncomputable def qaoaUnitary (n : ℕ)
    (H : Matrix (SpinConfig n) (SpinConfig n) ℂ) (β γ : ℝ) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) *
    NormedSpace.exp ((-Complex.I * (γ : ℂ)) • H)

/-- Factorization of `qaoaUnitary` into mixer and problem unitaries. -/
theorem qaoaUnitary_eq_mul (n : ℕ)
    (H : Matrix (SpinConfig n) (SpinConfig n) ℂ) (β γ : ℝ) :
    qaoaUnitary n H β γ =
      NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerHamiltonian n) *
        NormedSpace.exp ((-Complex.I * (γ : ℂ)) • H) := by rfl

/-- Depth-1 QAOA state `|β; γ⟩ = e^{-i β B} e^{-i γ H} |Σ⟩` (Section 2, Eq. 1 for `p = 1`). -/
noncomputable def qaoaState (n : ℕ)
    (H : Matrix (SpinConfig n) (SpinConfig n) ℂ) (β γ : ℝ) :
    EuclideanSpace ℂ (SpinConfig n) :=
  WithLp.toLp 2 (qaoaUnitary n H β γ *ᵥ (uniformState n).ofLp)

/-- Coordinates of `qaoaState` as matrix-vector action of `qaoaUnitary` on `uniformState`. -/
theorem qaoaState_ofLp (n : ℕ)
    (H : Matrix (SpinConfig n) (SpinConfig n) ℂ) (β γ : ℝ) :
    (qaoaState n H β γ).ofLp = qaoaUnitary n H β γ *ᵥ (uniformState n).ofLp := by rfl

/-- Depth-`p` QAOA at `p = 1` agrees with `qaoaState`. -/
theorem qaoaStateDepthP_one (n : ℕ)
    (H : Matrix (SpinConfig n) (SpinConfig n) ℂ) (β γ : ℝ) :
    qaoaStateDepthP n 1 H ![β] ![γ] = qaoaState n H β γ := by
  simp [qaoaStateDepthP, qaoaUnitaryDepthP, qaoaState, qaoaUnitary]

/-- Complex quantum expectation value `⟨ψ | O | ψ⟩` of an operator `O` in state `ψ`. -/
noncomputable def qaoaExpect {n : ℕ} (ψ : EuclideanSpace ℂ (SpinConfig n))
    (O : Matrix (SpinConfig n) (SpinConfig n) ℂ) : ℂ :=
  inner ℂ ψ (WithLp.toLp 2 (O *ᵥ ψ.ofLp))

/-- `qaoaExpect` expressed as the complex inner product `⟨ψ, O ψ⟩`. -/
theorem qaoaExpect_eq_inner {n : ℕ} (ψ : EuclideanSpace ℂ (SpinConfig n))
    (O : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    qaoaExpect ψ O = inner ℂ ψ (WithLp.toLp 2 (O *ᵥ ψ.ofLp)) := by rfl

/-- Real-valued quantum expectation value `Re ⟨ψ | O | ψ⟩` (for Hermitian observables `O`,
such as `(H / n)^m`). -/
noncomputable def qaoaRealExpect {n : ℕ} (ψ : EuclideanSpace ℂ (SpinConfig n))
    (O : Matrix (SpinConfig n) (SpinConfig n) ℂ) : ℝ :=
  (qaoaExpect ψ O).re

/-- `qaoaRealExpect` is the real part of `qaoaExpect`. -/
theorem qaoaRealExpect_eq_re {n : ℕ} (ψ : EuclideanSpace ℂ (SpinConfig n))
    (O : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    qaoaRealExpect ψ O = (qaoaExpect ψ O).re := by rfl

/-- Normalized Hamiltonian operator `H / n` for the mixed-spin SK model. -/
noncomputable def scaledHamiltonian (n d : ℕ) (J : SpinSubset n d → ℝ) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ :=
  (((n : ℝ)⁻¹ : ℝ) : ℂ) • mixedSpinHamiltonian n d J

/-- `scaledHamiltonian` as scalar multiple `n⁻¹ • H`. -/
theorem scaledHamiltonian_eq_smul (n d : ℕ) (J : SpinSubset n d → ℝ) :
    scaledHamiltonian n d J = (((n : ℝ)⁻¹ : ℝ) : ℂ) • mixedSpinHamiltonian n d J := by rfl

/-- Canonical product Gaussian probability measure on couplings `J_S ~ N(0, σ_{|S|}^2)`
for `1 ≤ |S| ≤ d` (Section 3.1). -/
noncomputable def couplingMeasure (n d : ℕ) (σ : ℕ → ℝ) : Measure (SpinSubset n d → ℝ) :=
  Measure.pi fun S : SpinSubset n d ↦
    gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2))

/-- `couplingMeasure` expressed as a finite product measure of centered Gaussians. -/
theorem couplingMeasure_eq_pi (n d : ℕ) (σ : ℕ → ℝ) :
    couplingMeasure n d σ =
      Measure.pi fun S : SpinSubset n d ↦
        gaussianReal 0 (Real.toNNReal ((σ S.1.card) ^ 2)) := by rfl

instance instIsProbabilityMeasureCouplingMeasure (n d : ℕ) (σ : ℕ → ℝ) :
    IsProbabilityMeasure (couplingMeasure n d σ) := by
  refine ⟨?_⟩
  have h : (Set.univ : Set (SpinSubset n d → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) := by
    ext; simp
  rw [couplingMeasure, h, Measure.pi_pi]
  simp

/-- Limiting depth-1 QAOA energy per spin as `n → ∞` given by Eq. `eq:firstMomentResult`:
`2 γ ∑_{q=1}^d σ_q^2 ∑_{a odd, a ≤ q} (-1)^{(a-1)/2} / (a! (q-a)!) exp(-2 γ^2 a ∑ σ_{q'}^2/(q'-1)!)
sin^a(2β) cos^{q-a}(2β)`. -/
noncomputable def limitingEnergy (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) : ℝ :=
  2 * γ * ∑ q ∈ Finset.Icc 1 d, (σ q) ^ 2 *
    ∑ a ∈ (Finset.Icc 0 q).filter Odd,
      ((-1 : ℝ) ^ ((a - 1) / 2) / ((Nat.factorial a : ℝ) * (Nat.factorial (q - a) : ℝ))) *
        Real.exp (-2 * γ ^ 2 * (a : ℝ) *
          ∑ q' ∈ Finset.Icc 1 d, (σ q') ^ 2 / (Nat.factorial (q' - 1) : ℝ)) *
        (Real.sin (2 * β)) ^ a * (Real.cos (2 * β)) ^ (q - a)

/-- Explicit sum formula for `limitingEnergy`. -/
theorem limitingEnergy_eq_sum (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) :
    limitingEnergy d σ β γ =
      2 * γ * ∑ q ∈ Finset.Icc 1 d, (σ q) ^ 2 *
        ∑ a ∈ (Finset.Icc 0 q).filter Odd,
          ((-1 : ℝ) ^ ((a - 1) / 2) / ((Nat.factorial a : ℝ) * (Nat.factorial (q - a) : ℝ))) *
            Real.exp (-2 * γ ^ 2 * (a : ℝ) *
              ∑ q' ∈ Finset.Icc 1 d, (σ q') ^ 2 / (Nat.factorial (q' - 1) : ℝ)) *
            (Real.sin (2 * β)) ^ a * (Real.cos (2 * β)) ^ (q - a) := by rfl

/-- Mixture polynomial `ξ(z) = ∑_{q=1}^d c_q^2 z^q` with `c_q = σ_q / √(q!)`,
evaluated on `ℂ` (Eq. `eq:firstMomentResultMontanariForm`, Section 3.1 & 4.10). -/
noncomputable def mixturePoly (d : ℕ) (σ : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 d, (((σ q) ^ 2 / (Nat.factorial q : ℝ) : ℝ) : ℂ) * z ^ q

/-- Explicit sum formula for `mixturePoly`. -/
theorem mixturePoly_eq_sum (d : ℕ) (σ : ℕ → ℝ) (z : ℂ) :
    mixturePoly d σ z =
      ∑ q ∈ Finset.Icc 1 d, (((σ q) ^ 2 / (Nat.factorial q : ℝ) : ℝ) : ℂ) * z ^ q := by rfl

/-- Derivative `ξ'(1) = ∑_{q=1}^d q c_q^2 = ∑_{q=1}^d σ_q^2 / (q - 1)!` of the mixture
polynomial at `1` (Section 3.1 & 4.10). -/
noncomputable def mixtureDerivOne (d : ℕ) (σ : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 d, (σ q) ^ 2 / (Nat.factorial (q - 1) : ℝ)

/-- Explicit sum formula for `mixtureDerivOne`. -/
theorem mixtureDerivOne_eq_sum (d : ℕ) (σ : ℕ → ℝ) :
    mixtureDerivOne d σ = ∑ q ∈ Finset.Icc 1 d, (σ q) ^ 2 / (Nat.factorial (q - 1) : ℝ) := by rfl

/-- Four-state sketch label `(s, s') ∈ {+, -}^2` encoded as `Bool × Bool`, where
`false` denotes `+1` and `true` denotes `-1`. -/
abbrev SketchLabel : Type := Bool × Bool

/-- A sketch `(n_{++}, n_{+-}, n_{-+}, n_{--})` of two spin configurations in `{±1}^n`,
encoded as a function `SketchLabel → ℕ`. -/
abbrev Sketch : Type := SketchLabel → ℕ

/-- The sketch `n_*` of a pair `(z, z') ∈ ({±1}^n)^2`, counting positions with `(z_k, z'_k) = p`
(Section 4.2, `sec:sketches`). -/
def pairSketch {n : ℕ} (z z' : SpinConfig n) : Sketch :=
  fun p ↦ (Finset.univ.filter fun k : Fin n ↦ (z k, z' k) = p).card

/-- Evaluation of `pairSketch` at a label `p`. -/
theorem pairSketch_apply {n : ℕ} (z z' : SpinConfig n) (p : SketchLabel) :
    pairSketch z z' p = (Finset.univ.filter fun k : Fin n ↦ (z k, z' k) = p).card := by rfl

/-- Single-site mixer weights `Q_{++} = cos²β`, `Q_{--} = sin²β`, `Q_{-+} = i sinβ cosβ`,
`Q_{+-} = -i sinβ cosβ` (Eq. `eq:QDefinition`). -/
noncomputable def qWeight (β : ℝ) : SketchLabel → ℂ
  | (false, false) => ((Real.cos β) ^ 2 : ℂ)
  | (true, true) => ((Real.sin β) ^ 2 : ℂ)
  | (true, false) => Complex.I * (Real.sin β : ℂ) * (Real.cos β : ℂ)
  | (false, true) => -Complex.I * (Real.sin β : ℂ) * (Real.cos β : ℂ)

/-- Value of `qWeight β` at `(+, +)`. -/
@[simp] theorem qWeight_false_false (β : ℝ) :
    qWeight β (false, false) = ((Real.cos β) ^ 2 : ℂ) := by rfl

/-- Value of `qWeight β` at `(-, -)`. -/
@[simp] theorem qWeight_true_true (β : ℝ) :
    qWeight β (true, true) = ((Real.sin β) ^ 2 : ℂ) := by rfl

/-- Value of `qWeight β` at `(-, +)`. -/
@[simp] theorem qWeight_true_false (β : ℝ) :
    qWeight β (true, false) = Complex.I * (Real.sin β : ℂ) * (Real.cos β : ℂ) := by rfl

/-- Value of `qWeight β` at `(+, -)`. -/
@[simp] theorem qWeight_false_true (β : ℝ) :
    qWeight β (false, true) = -Complex.I * (Real.sin β : ℂ) * (Real.cos β : ℂ) := by rfl

/-- Combinatorial function `f_q(n_{++}, n_{+-}, n_{-+}, n_{--})` representing
`∑_{|S|=q} (z_S - z'_S)` (Eq. `eq:fqDefinition`). -/
def fSketch (q : ℕ) (m : Sketch) : ℝ :=
  ∑ k ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - k) *
    (((Nat.choose (m (false, false) + m (false, true)) k *
        Nat.choose (m (true, false) + m (true, true)) (q - k) : ℕ) : ℝ) -
      ((Nat.choose (m (false, false) + m (true, false)) k *
        Nat.choose (m (false, true) + m (true, true)) (q - k) : ℕ) : ℝ))

/-- Explicit sum formula for `fSketch`. -/
theorem fSketch_eq_sum (q : ℕ) (m : Sketch) :
    fSketch q m =
      ∑ k ∈ Finset.range (q + 1), (-1 : ℝ) ^ (q - k) *
        (((Nat.choose (m (false, false) + m (false, true)) k *
            Nat.choose (m (true, false) + m (true, true)) (q - k) : ℕ) : ℝ) -
          ((Nat.choose (m (false, false) + m (true, false)) k *
            Nat.choose (m (false, true) + m (true, true)) (q - k) : ℕ) : ℝ)) := by rfl

/-- Single-variable function `ḡ_q(n, t) = 4 ∑_{k odd} C(t, k) C(n - t, q - k)`
(Eq. `eq:gqDefinition` and Section 4.4). -/
def gBar (n q t : ℕ) : ℝ :=
  4 * ∑ k ∈ (Finset.range (q + 1)).filter Odd,
    ((Nat.choose t k * Nat.choose (n - t) (q - k) : ℕ) : ℝ)

/-- Explicit sum formula for `gBar`. -/
theorem gBar_eq_sum (n q t : ℕ) :
    gBar n q t =
      4 * ∑ k ∈ (Finset.range (q + 1)).filter Odd,
        ((Nat.choose t k * Nat.choose (n - t) (q - k) : ℕ) : ℝ) := by rfl

/-- Combinatorial function `g_q(n_{++}, n_{+-}, n_{-+}, n_{--})` representing
`∑_{|S|=q} (z_S - z'_S)^2` (Eq. `eq:gqDefinition`). -/
def gSketch (q : ℕ) (m : Sketch) : ℝ :=
  4 * ∑ k ∈ (Finset.range (q + 1)).filter Odd,
    ((Nat.choose (m (false, true) + m (true, false)) k *
      Nat.choose (m (false, false) + m (true, true)) (q - k) : ℕ) : ℝ)

/-- Explicit sum formula for `gSketch`. -/
theorem gSketch_eq_sum (q : ℕ) (m : Sketch) :
    gSketch q m =
      4 * ∑ k ∈ (Finset.range (q + 1)).filter Odd,
        ((Nat.choose (m (false, true) + m (true, false)) k *
          Nat.choose (m (false, false) + m (true, true)) (q - k) : ℕ) : ℝ) := by rfl

/-- Finite set of all sketches `m : SketchLabel → ℕ` summing to `n`. -/
def validSketches (n : ℕ) : Finset Sketch :=
  (Fintype.piFinset fun _ : SketchLabel ↦ Finset.range (n + 1)).filter
    fun m ↦ ∑ p : SketchLabel, m p = n

/-- Membership characterization for `validSketches n`: a sketch lies in `validSketches n` iff
its four counts sum to `n`. -/
theorem mem_validSketches_iff {n : ℕ} {m : Sketch} :
    m ∈ validSketches n ↔ ∑ p : SketchLabel, m p = n := by
  simp only [validSketches, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum p
  have hle : m p ≤ ∑ q : SketchLabel, m q :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
  omega

/-- Inner sketch sum `A^a_t = ∑_{k=0}^t C(t, k) (2k - t)^a Q_{+-}^k Q_{-+}^{t-k}`
(Eq. `eq:ExpandedTerm`). -/
noncomputable def sketchTermA (β : ℝ) (a t : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (t + 1),
    ((Nat.choose t k : ℕ) : ℂ) * (((k : ℤ) - ((t - k : ℕ) : ℤ) : ℤ) : ℂ) ^ a *
      qWeight β (false, true) ^ k * qWeight β (true, false) ^ (t - k)

/-- Explicit sum formula for `sketchTermA`. -/
theorem sketchTermA_eq_sum (β : ℝ) (a t : ℕ) :
    sketchTermA β a t =
      ∑ k ∈ Finset.range (t + 1),
        ((Nat.choose t k : ℕ) : ℂ) * (((k : ℤ) - ((t - k : ℕ) : ℤ) : ℤ) : ℂ) ^ a *
          qWeight β (false, true) ^ k * qWeight β (true, false) ^ (t - k) := by rfl

/-- Inner sketch sum `B^b_{n,t} = ∑_{k=0}^{n-t} C(n-t, k) (2k - (n-t))^b Q_{++}^k Q_{--}^{n-t-k}`
(Eq. `eq:ExpandedTerm`). -/
noncomputable def sketchTermB (β : ℝ) (n b t : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n - t + 1),
    ((Nat.choose (n - t) k : ℕ) : ℂ) * (((k : ℤ) - ((n - t - k : ℕ) : ℤ) : ℤ) : ℂ) ^ b *
      qWeight β (false, false) ^ k * qWeight β (true, true) ^ (n - t - k)

/-- Explicit sum formula for `sketchTermB`. -/
theorem sketchTermB_eq_sum (β : ℝ) (n b t : ℕ) :
    sketchTermB β n b t =
      ∑ k ∈ Finset.range (n - t + 1),
        ((Nat.choose (n - t) k : ℕ) : ℂ) * (((k : ℤ) - ((n - t - k : ℕ) : ℤ) : ℤ) : ℂ) ^ b *
          qWeight β (false, false) ^ k * qWeight β (true, true) ^ (n - t - k) := by rfl

/-- Normalized sketch sum `T^{a,b}_ξ(n)` from Eq. `eq:TabDefn`:
`n^{-ξ} ∑_{{n_*}} C(n; n_*) exp(-∑_{q'=1}^d γ^2 g_{q'}(n_*) σ_{q'}^2 / (2 n^{q'-1}))
(n_{+-} - n_{-+})^a (n_{++} - n_{--})^b ∏ Q_{ss'}^{n_{ss'}}`. -/
noncomputable def sketchSumT (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) (a b ξ n : ℕ) : ℂ :=
  (((n : ℝ) ^ ξ)⁻¹ : ℂ) * ∑ m ∈ validSketches n,
    ((Nat.multinomial Finset.univ m : ℕ) : ℂ) *
      Complex.exp (-∑ q' ∈ Finset.Icc 1 d,
        (((γ ^ 2 * gSketch q' m * ((σ q') ^ 2 / (2 * (n : ℝ) ^ (q' - 1))) : ℝ) : ℂ))) *
      (((m (false, true) : ℤ) - (m (true, false) : ℤ) : ℤ) : ℂ) ^ a *
      (((m (false, false) : ℤ) - (m (true, true) : ℤ) : ℤ) : ℂ) ^ b *
      ∏ p : SketchLabel, qWeight β p ^ m p

/-- Explicit sum formula for `sketchSumT`. -/
theorem sketchSumT_eq_sum (d : ℕ) (σ : ℕ → ℝ) (β γ : ℝ) (a b ξ n : ℕ) :
    sketchSumT d σ β γ a b ξ n =
      (((n : ℝ) ^ ξ)⁻¹ : ℂ) * ∑ m ∈ validSketches n,
        ((Nat.multinomial Finset.univ m : ℕ) : ℂ) *
          Complex.exp (-∑ q' ∈ Finset.Icc 1 d,
            (((γ ^ 2 * gSketch q' m * ((σ q') ^ 2 / (2 * (n : ℝ) ^ (q' - 1))) : ℝ) : ℂ))) *
          (((m (false, true) : ℤ) - (m (true, false) : ℤ) : ℤ) : ℂ) ^ a *
          (((m (false, false) : ℤ) - (m (true, true) : ℤ) : ℤ) : ℂ) ^ b *
          ∏ p : SketchLabel, qWeight β p ^ m p := by rfl

end Papers.arxiv_2102_12043
