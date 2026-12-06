module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keerthana Gurushankar, Pulkit Grover,
"A Minimal Intervention Definition of Reverse Engineering a Neural Circuit",
arXiv:2110.00889 (v1), https://arxiv.org/abs/2110.00889. Original paper copyright (c) 2021
Keerthana Gurushankar, Pulkit Grover, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2110_00889.Summarization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Reverse Engineering Radix-2 Fast Fourier Transform Butterfly Networks

This file formalizes the $N$-point Fast Fourier Transform (FFT) butterfly network example from
Section 5 of Gurushankar and Grover (`arXiv:2110.00889v1`), proving under standard Lean axioms
both exact $2^d$-point Discrete Fourier Transform evaluation and unconditional
$(\mathcal{H}, 1, M, 1)$-reverse engineering on the $d$-stage ($2^d$-point) radix-2 FFT butterfly
`CompCircuit` via a universal `Nat.Partrec.Code`-backed `SummarizationMachine`.

## Main declarations

* `Papers.arxiv_2110_00889.fft4Stage1`, `Papers.arxiv_2110_00889.fft4Stage2`,
  `Papers.arxiv_2110_00889.fft4CompCircuit`,
  `Papers.arxiv_2110_00889.fft4CompCircuit_runPerNode_eq_dft`,
  `Papers.arxiv_2110_00889.fft4CompCircuit_zmod5_eq_dft`: Concrete 4-point radix-2 FFT butterfly
  circuit, exact Discrete Fourier Transform verification when $\omega^2 = -1$, and finite-field
  specialization over `ZMod 5` with $\omega = 2$.
* `Papers.arxiv_2110_00889.FFTNode`, `Papers.arxiv_2110_00889.fftLowPartner`,
  `Papers.arxiv_2110_00889.fftHighPartner`, `Papers.arxiv_2110_00889.fftGraph`,
  `Papers.arxiv_2110_00889.fftCompCircuit`, `Papers.arxiv_2110_00889.fftIO`,
  `Papers.arxiv_2110_00889.fftIO_empty_eq_dft`: Full $d$-stage ($2^d$-point) radix-2 Cooley-Tukey
  FFT butterfly `CompCircuit` over any commutative ring `R` with unit twiddle `ω : Rˣ`, together
  with exact general-$d$ $2^d$-point DFT correctness when $\omega^{2^{d-1}} = -1$ and 4-point /
  8-point finite-field specializations over `ZMod 5` and `ZMod 17`.
* `Papers.arxiv_2110_00889.fftInfluenceCone`,
  `Papers.arxiv_2110_00889.fftPropagate_ne_iff_mem_fftInfluenceCone`,
  `Papers.arxiv_2110_00889.fftIO_single_intervention_dichotomy`: Exact $2^k$-subcube forward
  influence cone characterization for single-wire perturbations and arbitrary single-site
  interventions on the $2^d$-point FFT butterfly network.
* `Papers.arxiv_2110_00889.fftTargetFamily`, `Papers.arxiv_2110_00889.fftCandidateNode`,
  `Papers.arxiv_2110_00889.fftCandidatePlan`, `Papers.arxiv_2110_00889.fftConstOneEncodedPlan`,
  `Papers.arxiv_2110_00889.fftStep`, `Papers.arxiv_2110_00889.computable_fftStep`,
  `Papers.arxiv_2110_00889.fftSummarization`, `Papers.arxiv_2110_00889.fftBitBound`,
  `Papers.arxiv_2110_00889.fftBitBound_le_linear_two_pow`,
  `Papers.arxiv_2110_00889.isReverseEngineered_fft`: Operational $O(2^d)$-bit, $1$-query
  `Nat.Partrec.Code` summarization machine and $(\mathcal{H}, 1, M, 1)$-reverse engineering of the
  $2^d$-point FFT butterfly network using `trueInterventionOracle`, together with `ZMod 5` (`d = 2`)
  evaluations on solvable subcube (`{2, 3}`) and unsolvable non-subcube (`{1, 2}`) targets.

## Source correspondence

* `ITCS_Submission.tex` (`arXiv:2110.00889v1`):
  * Section 5, Example 3 (lines 511–516) and Figure 1c
    (lines 481–489): `fft4Stage1`, `fft4Stage2`, `fft4CompCircuit`,
    `fft4CompCircuit_runPerNode_eq_dft`, `fft4CompCircuit_zmod5_eq_dft`, `FFTNode`, `fftGraph`,
    `fftCompCircuit`, `fftIO`, `fftIO_empty_eq_dft`, `fftIO_two_empty_eq_dft`,
    `fftIO_two_zmod5_empty_eq_dft`, `fftIO_three_zmod17_eq_dft`, `fftInfluenceCone`,
    `card_fftInfluenceCone`, `fftPropagate_ne_iff_mem_fftInfluenceCone`,
    `fftIO_single_intervention_dichotomy`, `fftTargetFamily`, `fftCandidateNode`,
    `fftCandidatePlan`, `fftConstOneEncodedPlan`, `fftStep`, `computable_fftStep`,
    `fftSummarization`, `fftBitBound`, `fftBitBound_le_linear_two_pow`, `isReverseEngineered_fft`,
    `fftSummarization_zmod5_solvable_subcube`, `fftSummarization_zmod5_unsolvable_nonSubcube`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_00889

/-!
## Concrete 4-Point Radix-2 FFT Butterfly Network and Finite-Field Specialization
-/

/-- First butterfly stage of a 4-point radix-2 FFT over a commutative ring `R`, mapping input
`Y : Fin 4 → R` to `(Y 0 + Y 2, Y 1 + Y 3, Y 0 + ω^2 * Y 2, Y 1 + ω^2 * Y 3)`. -/
def fft4Stage1 {R : Type*} [CommRing R] (ω : R) (Y : Fin 4 → R) : Fin 4 → R
  | 0 => Y 0 + Y 2
  | 1 => Y 1 + Y 3
  | 2 => Y 0 + ω ^ 2 * Y 2
  | 3 => Y 1 + ω ^ 2 * Y 3

@[simp, grind =] theorem fft4Stage1_zero {R : Type*} [CommRing R] (ω : R) (Y : Fin 4 → R) :
    fft4Stage1 ω Y 0 = Y 0 + Y 2 := by rfl

@[simp, grind =] theorem fft4Stage1_one {R : Type*} [CommRing R] (ω : R) (Y : Fin 4 → R) :
    fft4Stage1 ω Y 1 = Y 1 + Y 3 := by rfl

@[simp, grind =] theorem fft4Stage1_two {R : Type*} [CommRing R] (ω : R) (Y : Fin 4 → R) :
    fft4Stage1 ω Y 2 = Y 0 + ω ^ 2 * Y 2 := by rfl

@[simp, grind =] theorem fft4Stage1_three {R : Type*} [CommRing R] (ω : R) (Y : Fin 4 → R) :
    fft4Stage1 ω Y 3 = Y 1 + ω ^ 2 * Y 3 := by rfl

/-- Second butterfly stage of a 4-point radix-2 FFT over a commutative ring `R`, combining stage-1
outputs `Z : Fin 4 → R` with twiddle powers `1, ω, ω^2, ω^3`. -/
def fft4Stage2 {R : Type*} [CommRing R] (ω : R) (Z : Fin 4 → R) : Fin 4 → R
  | 0 => Z 0 + Z 1
  | 1 => Z 2 + ω * Z 3
  | 2 => Z 0 + ω ^ 2 * Z 1
  | 3 => Z 2 + ω ^ 3 * Z 3

@[simp, grind =] theorem fft4Stage2_zero {R : Type*} [CommRing R] (ω : R) (Z : Fin 4 → R) :
    fft4Stage2 ω Z 0 = Z 0 + Z 1 := by rfl

@[simp, grind =] theorem fft4Stage2_one {R : Type*} [CommRing R] (ω : R) (Z : Fin 4 → R) :
    fft4Stage2 ω Z 1 = Z 2 + ω * Z 3 := by rfl

@[simp, grind =] theorem fft4Stage2_two {R : Type*} [CommRing R] (ω : R) (Z : Fin 4 → R) :
    fft4Stage2 ω Z 2 = Z 0 + ω ^ 2 * Z 1 := by rfl

@[simp, grind =] theorem fft4Stage2_three {R : Type*} [CommRing R] (ω : R) (Z : Fin 4 → R) :
    fft4Stage2 ω Z 3 = Z 2 + ω ^ 3 * Z 3 := by rfl

/-- Complete directed graph on `Fin 4` underlying `fft4CompCircuit`. -/
def fft4Graph : Digraph (Fin 4) where
  Adj _ _ := True

/-- Four-wire computational circuit over a commutative ring `R` executing the composed two-stage
4-point butterfly transform `fft4Stage2 ω (fft4Stage1 ω st) + d` at each step. -/
def fft4CompCircuit {R : Type*} [CommRing R] (ω : R) : CompCircuit (Fin 4) R where
  graph := fft4Graph
  init := fun _ ↦ 0
  nodeFun := fun i st d ↦ fft4Stage2 ω (fft4Stage1 ω st) i + d
  locality := fun _ s₁ s₂ _ h ↦ by rw [show s₁ = s₂ from funext fun j ↦ h j (Or.inl trivial)]
  outputNodes := Set.univ

@[simp, grind =]
theorem fft4CompCircuit_runPerNode_two {R : Type*} [CommRing R] (ω : R) (Y : Fin 4 → R)
    (r : Fin 4) :
    (fft4CompCircuit ω).runPerNode [Y, 0] r = fft4Stage2 ω (fft4Stage1 ω Y) r := by
  have h1 : (fft4CompCircuit ω).stepPerNode (fft4CompCircuit ω).init Y = Y := by
    ext i; rw [CompCircuit.stepPerNode_apply]
    fin_cases i <;> simp [fft4CompCircuit, fft4Stage1, fft4Stage2]
  rw [CompCircuit.runPerNode_cons_eq_foldl, h1, List.foldl_cons, List.foldl_nil,
    CompCircuit.stepPerNode_apply]
  simp [fft4CompCircuit]

private lemma pow_four_six_nine_of_sq_eq_neg_one {R : Type*} [CommRing R] {x : R}
    (hx : x ^ 2 = -1) : x ^ 4 = 1 ∧ x ^ 6 = x ^ 2 ∧ x ^ 9 = x ^ 3 * x ^ 2 := by
  have h4 : x ^ 4 = 1 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx]; ring
  refine ⟨h4, by rw [show x ^ 6 = x ^ 4 * x ^ 2 by ring, h4, one_mul], ?_⟩
  calc x ^ 9 = (x ^ 4) ^ 2 * (-1) * (-1) * x := by ring
    _ = 1 ^ 2 * x ^ 2 * x ^ 2 * x := by rw [h4, hx]
    _ = x ^ 3 * x ^ 2 := by ring

/-- Whenever $\omega^2 = -1$ in a commutative ring `R`, the two-stage 4-point butterfly output
equals the exact 4-point Discrete Fourier Transform $\sum_{j=0}^3 \omega^{r j} Y_j$. -/
theorem fft4Stage2_fft4Stage1_eq_dft {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 = -1)
    (Y : Fin 4 → R) (r : Fin 4) :
    fft4Stage2 ω (fft4Stage1 ω Y) r = ∑ j : Fin 4, ω ^ (r.1 * j.1) * Y j := by
  obtain ⟨h4, h6, h9⟩ := pow_four_six_nine_of_sq_eq_neg_one hω
  rw [Fin.sum_univ_four]
  fin_cases r
  · dsimp [fft4Stage2, fft4Stage1]; ring
  · dsimp [fft4Stage2, fft4Stage1]; ring
  · simp only [Fin.reduceFinMk, Fin.val_two, Fin.val_zero, mul_zero, pow_zero, one_mul,
      Nat.reduceMul, fft4Stage2_two, fft4Stage1_zero, fft4Stage1_one]
    change Y 0 + Y 2 + ω ^ 2 * (Y 1 + Y 3) = Y 0 + ω ^ 2 * Y 1 + ω ^ 4 * Y 2 + ω ^ 6 * Y 3
    rw [h4, h6]; ring
  · simp only [Fin.reduceFinMk, Fin.val_zero, mul_zero, pow_zero, one_mul, Fin.val_two,
      Nat.reduceMul, fft4Stage2_three, fft4Stage1_two, fft4Stage1_three]
    change Y 0 + ω ^ 2 * Y 2 + ω ^ 3 * (Y 1 + ω ^ 2 * Y 3) =
      Y 0 + ω ^ 3 * Y 1 + ω ^ 6 * Y 2 + ω ^ 9 * Y 3
    rw [h6, h9]; ring

/-- Running `fft4CompCircuit ω` on `[Y, 0]` computes the exact 4-point Discrete Fourier Transform
$\sum_{j=0}^3 \omega^{r j} Y_j$ over `R` whenever $\omega^2 = -1$. -/
theorem fft4CompCircuit_runPerNode_eq_dft {R : Type*} [CommRing R] (ω : R) (hω : ω ^ 2 = -1)
    (Y : Fin 4 → R) (r : Fin 4) :
    (fft4CompCircuit ω).runPerNode [Y, 0] r = ∑ j : Fin 4, ω ^ (r.1 * j.1) * Y j := by
  rw [fft4CompCircuit_runPerNode_two, fft4Stage2_fft4Stage1_eq_dft ω hω Y r]

/-- Finite-field specialization over `ZMod 5` with primitive fourth root of unity $\omega = 2$
($2^2 = 4 \equiv -1 \pmod 5$): `fft4CompCircuit 2` computes the exact 4-point finite-field DFT. -/
theorem fft4CompCircuit_zmod5_eq_dft (Y : Fin 4 → ZMod 5) (r : Fin 4) :
    (fft4CompCircuit (2 : ZMod 5)).runPerNode [Y, 0] r =
      ∑ j : Fin 4, (2 : ZMod 5) ^ (r.1 * j.1) * Y j :=
  fft4CompCircuit_runPerNode_eq_dft (2 : ZMod 5) (by decide) Y r

/-!
## General $2^d$-Point Radix-2 FFT Butterfly `CompCircuit` and Unconditional Reverse Engineering
-/

/-- A node in a $d$-stage ($2^d$-point) radix-2 FFT butterfly network, indexed by stage distance
`k : Fin (d + 1)` left of the output layer (`k = d` at the input layer and `k = 0` at the output
layer) and wire index `w : Fin (2 ^ d)`. -/
abbrev FFTNode (d : ℕ) := Fin (d + 1) × Fin (2 ^ d)

/-- Any offset `i < 2 ^ k` added to the $2^k$-aligned block base `(w / 2 ^ k) * 2 ^ k` of a wire
`w : Fin (2 ^ d)` (`k ≤ d`) remains strictly below `2 ^ d`. -/
theorem fftSubcubeIndex_lt {d k : ℕ} (hk : k ≤ d) (w : Fin (2 ^ d)) (i : Fin (2 ^ k)) :
    (w.1 / 2 ^ k) * 2 ^ k + i.1 < 2 ^ d := by
  have hpow : 2 ^ d = 2 ^ (d - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hdiv : w.1 / 2 ^ k < 2 ^ (d - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← hpow]; exact w.2
  calc (w.1 / 2 ^ k) * 2 ^ k + i.1 < (w.1 / 2 ^ k) * 2 ^ k + 2 ^ k := Nat.add_lt_add_left i.2 _
    _ = (w.1 / 2 ^ k + 1) * 2 ^ k := by ring
    _ ≤ 2 ^ (d - k) * 2 ^ k := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hdiv)
    _ = 2 ^ d := hpow.symm

/-- Lower partner wire at stage transition `j + 1 → j` (`j < d`) in a $2^d$-point radix-2 FFT
butterfly network, obtained by clearing bit `j` of wire `w`. -/
def fftLowPartner (d j : ℕ) (hj : j < d) (w : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨(w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1) + w.1 % 2 ^ j, by
    have hlt : w.1 % 2 ^ j < 2 ^ (j + 1) := lt_trans (Nat.mod_lt w.1 (Nat.two_pow_pos j))
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j))
    exact fftSubcubeIndex_lt (Nat.succ_le_of_lt hj) w ⟨w.1 % 2 ^ j, hlt⟩⟩

/-- Upper partner wire at stage transition `j + 1 → j` (`j < d`) in a $2^d$-point radix-2 FFT
butterfly network, obtained by setting bit `j` of wire `w`. -/
def fftHighPartner (d j : ℕ) (hj : j < d) (w : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨(w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1) + 2 ^ j + w.1 % 2 ^ j, by
    have hlt : 2 ^ j + w.1 % 2 ^ j < 2 ^ (j + 1) := by
      have := Nat.mod_lt w.1 (Nat.two_pow_pos j)
      have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
      omega
    simpa only [Nat.add_assoc] using
      fftSubcubeIndex_lt (Nat.succ_le_of_lt hj) w ⟨2 ^ j + w.1 % 2 ^ j, hlt⟩⟩

/-- Reverses the lowest `k` binary bits of `n : ℕ`, used to index Cooley-Tukey twiddle exponents
and output frequencies in a $2^d$-point radix-2 FFT butterfly network. -/
def fftBitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (n % 2) * 2 ^ k + fftBitRev k (n / 2)

/-- Unit twiddle factor at stage `j` and wire `w` of a $2^d$-point Cooley-Tukey radix-2 FFT
butterfly network with base root `ω : Rˣ`. -/
def fftTwiddle {R : Type*} [CommRing R] (d j : ℕ) (ω : Rˣ) (w : Fin (2 ^ d)) : Rˣ :=
  ω ^ (fftBitRev (d - 1 - j) (w.1 / 2 ^ (j + 1)) * 2 ^ j)

/-- Single radix-2 butterfly stage transition from layer `j + 1` to layer `j` (`j < d`) over a
commutative ring `R` with unit twiddle `ω : Rˣ`. -/
def fftStageStep {R : Type*} [CommRing R] (d j : ℕ) (hj : j < d) (ω : Rˣ)
    (st : Fin (2 ^ d) → R) (w : Fin (2 ^ d)) : R :=
  let w₀ := fftLowPartner d j hj w
  let w₁ := fftHighPartner d j hj w
  let α : R := (fftTwiddle d j ω w : R)
  if w = w₀ then st w₀ + α * st w₁ else st w₀ - α * st w₁

/-- Directed graph of a $d$-stage ($2^d$-point) radix-2 FFT butterfly network, placing directed
edges from `(j + 1, fftLowPartner d j hj w)` and `(j + 1, fftHighPartner d j hj w)` to `(j, w)`
for each stage `0 ≤ j < d`. -/
def fftGraph (d : ℕ) : Digraph (FFTNode d) where
  Adj u v := ∃ hj : v.1.1 < d, u.1.1 = v.1.1 + 1 ∧
    (u.2 = fftLowPartner d v.1.1 hj v.2 ∨ u.2 = fftHighPartner d v.1.1 hj v.2)

/-- Node transition rule of the $2^d$-point radix-2 FFT butterfly circuit: input-layer nodes
(`v.1.1 = d`) store the external input symbol `inp`, and stage-`j` nodes (`j < d`) apply the
radix-2 butterfly combination to their two incoming partner nodes in layer `j + 1`. -/
def fftNodeFun {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ) (v : FFTNode d)
    (st : FFTNode d → R) (inp : R) : R :=
  if hj : v.1.1 < d then
    fftStageStep d v.1.1 hj ω (fun u ↦ st (⟨v.1.1 + 1, Nat.succ_lt_succ hj⟩, u)) v.2
  else inp

/-- The $d$-stage ($2^d$-point) radix-2 FFT butterfly computational circuit over a commutative
ring `R` with unit twiddle `ω : Rˣ` and designated output layer `{v | v.1.1 = 0}`. -/
abbrev fftCompCircuit {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ) : CompCircuit (FFTNode d) R where
  graph := fftGraph d
  init := fun _ ↦ 0
  nodeFun := fftNodeFun d ω
  locality := by
    intro v s₁ s₂ inp h; simp only [fftNodeFun]; split_ifs with hj
    · have h0 : s₁ (⟨v.1.1 + 1, Nat.succ_lt_succ hj⟩, fftLowPartner d v.1.1 hj v.2) =
          s₂ (⟨v.1.1 + 1, Nat.succ_lt_succ hj⟩, fftLowPartner d v.1.1 hj v.2) :=
        h _ (Or.inl ⟨hj, rfl, Or.inl rfl⟩)
      have h1 : s₁ (⟨v.1.1 + 1, Nat.succ_lt_succ hj⟩, fftHighPartner d v.1.1 hj v.2) =
          s₂ (⟨v.1.1 + 1, Nat.succ_lt_succ hj⟩, fftHighPartner d v.1.1 hj v.2) :=
        h _ (Or.inl ⟨hj, rfl, Or.inr rfl⟩)
      simp only [fftStageStep, h0, h1]
    · rfl
  outputNodes := {v | v.1.1 = 0}

/-- Underlying graph of `fftCompCircuit d ω`. -/
theorem fftCompCircuit_graph {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ) :
    (fftCompCircuit d ω).graph = fftGraph d := by rfl

/-- Per-node input stream feeding vector `Y : Fin (2 ^ d) → R` into the input layer (`v.1.1 = d`)
at step `t = 0` and `0` elsewhere. -/
def fftInput {R : Type*} [CommRing R] (d : ℕ) (Y : Fin (2 ^ d) → R) : ℕ → FFTNode d → R :=
  fun t v ↦ if t = 0 ∧ v.1.1 = d then Y v.2 else 0

/-- Output-layer input-output map of `fftCompCircuit d ω` under an intervention plan `Z`, reading
layer `0` at time `d + 1` after the input vector `Y : Fin (2 ^ d) → R` propagates through all `d`
butterfly stages. -/
def fftIO {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ) (Z : InterventionPlan (fftGraph d) R)
    (Y : Fin (2 ^ d) → R) (u : Fin (2 ^ d)) : R :=
  (fftCompCircuit d ω).stateAtIntervened Z (fftInput d Y) (d + 1) (⟨0, Nat.zero_lt_succ d⟩, u)

theorem fftIO_def {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    (Z : InterventionPlan (fftGraph d) R) (Y : Fin (2 ^ d) → R) (u : Fin (2 ^ d)) :
    fftIO d ω Z Y u = (fftCompCircuit d ω).stateAtIntervened Z (fftInput d Y) (d + 1)
      (⟨0, Nat.zero_lt_succ d⟩, u) := by rfl

/-- Any zero-cardinality intervention plan on `fftGraph d` produces the exact same input-output
map as the empty intervention plan `∅`. -/
theorem fftIO_of_card_eq_zero {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    {Z : InterventionPlan (fftGraph d) R} (hZ : Z.card = 0) :
    fftIO d ω Z = fftIO d ω ∅ := by
  ext Y u; dsimp only [fftIO]
  rw [(fftCompCircuit d ω).stateAtIntervened_of_card_eq_zero hZ,
    CompCircuit.stateAtIntervened_empty]

private lemma fftLowPartner_ne_fftHighPartner (d j : ℕ) (hj : j < d) (w : Fin (2 ^ d)) :
    fftLowPartner d j hj w ≠ fftHighPartner d j hj w := by
  intro h; have hv := congrArg Fin.val h; simp only [fftLowPartner, fftHighPartner] at hv
  have := Nat.two_pow_pos j; omega

private lemma eq_fftLowPartner_or_eq_fftHighPartner (d j : ℕ) (hj : j < d) (w : Fin (2 ^ d)) :
    w = fftLowPartner d j hj w ∨ w = fftHighPartner d j hj w := by
  set r := w.1 % 2 ^ (j + 1)
  have hdecomp : (w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1) + r = w.1 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hrmod : r % 2 ^ j = w.1 % 2 ^ j := Nat.mod_mod_of_dvd w.1 ⟨2, pow_succ 2 j⟩
  have hrlt : r < 2 ^ j + 2 ^ j := by
    have := Nat.mod_lt w.1 (Nat.two_pow_pos (j + 1))
    have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    omega
  by_cases hr : r < 2 ^ j
  · left; apply Fin.ext; change w.1 = (w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1) + w.1 % 2 ^ j
    rw [← hrmod, Nat.mod_eq_of_lt hr, hdecomp]
  · right; apply Fin.ext; change w.1 = (w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1) + 2 ^ j + w.1 % 2 ^ j
    have hmod_eq : w.1 % 2 ^ j = r - 2 ^ j := by
      rw [← hrmod]; conv_lhs => rw [show r = 2 ^ j + (r - 2 ^ j) by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma div_two_pow_succ_fftLowPartner (d j : ℕ) (hj : j < d) (w : Fin (2 ^ d)) :
    (fftLowPartner d j hj w).1 / 2 ^ (j + 1) = w.1 / 2 ^ (j + 1) := by
  have hlt : w.1 % 2 ^ j < 2 ^ (j + 1) := lt_trans (Nat.mod_lt w.1 (Nat.two_pow_pos j))
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j))
  change ((w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1) + w.1 % 2 ^ j) / 2 ^ (j + 1) = w.1 / 2 ^ (j + 1)
  rw [Nat.add_comm, Nat.mul_comm (w.1 / 2 ^ (j + 1)),
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos (j + 1)),
    Nat.div_eq_zero_iff.mpr (Or.inr hlt), zero_add]

private lemma div_two_pow_succ_fftHighPartner (d j : ℕ) (hj : j < d) (w : Fin (2 ^ d)) :
    (fftHighPartner d j hj w).1 / 2 ^ (j + 1) = w.1 / 2 ^ (j + 1) := by
  have hlt : 2 ^ j + w.1 % 2 ^ j < 2 ^ (j + 1) := by
    have := Nat.mod_lt w.1 (Nat.two_pow_pos j)
    have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    omega
  simp only [fftHighPartner, Nat.add_assoc]
  rw [Nat.add_comm ((w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1)), Nat.mul_comm (w.1 / 2 ^ (j + 1)),
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos (j + 1)),
    Nat.div_eq_zero_iff.mpr (Or.inr hlt), zero_add]

private lemma mod_two_pow_fftLowPartner (d j : ℕ) (hj : j < d) (w : Fin (2 ^ d)) :
    (fftLowPartner d j hj w).1 % 2 ^ j = w.1 % 2 ^ j := by
  change ((w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1) + w.1 % 2 ^ j) % 2 ^ j = w.1 % 2 ^ j
  rw [show (w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1) = 2 ^ j * ((w.1 / 2 ^ (j + 1)) * 2) by
    rw [pow_succ]; ring, Nat.mul_add_mod, Nat.mod_mod]

private lemma mod_two_pow_fftHighPartner (d j : ℕ) (hj : j < d) (w : Fin (2 ^ d)) :
    (fftHighPartner d j hj w).1 % 2 ^ j = w.1 % 2 ^ j := by
  change ((w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1) + 2 ^ j + w.1 % 2 ^ j) % 2 ^ j = w.1 % 2 ^ j
  rw [show (w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1) + 2 ^ j = 2 ^ j * ((w.1 / 2 ^ (j + 1)) * 2 + 1) by
    rw [pow_succ]; ring, Nat.mul_add_mod, Nat.mod_mod]

private lemma mod_two_pow_succ_fftLowPartner (d j : ℕ) (hj : j < d) (w : Fin (2 ^ d)) :
    (fftLowPartner d j hj w).1 % 2 ^ (j + 1) = w.1 % 2 ^ j := by
  have hlt : w.1 % 2 ^ j < 2 ^ (j + 1) := lt_trans (Nat.mod_lt w.1 (Nat.two_pow_pos j))
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j))
  change ((w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1) + w.1 % 2 ^ j) % 2 ^ (j + 1) = w.1 % 2 ^ j
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma mod_two_pow_succ_fftHighPartner (d j : ℕ) (hj : j < d) (w : Fin (2 ^ d)) :
    (fftHighPartner d j hj w).1 % 2 ^ (j + 1) = 2 ^ j + w.1 % 2 ^ j := by
  have hlt : 2 ^ j + w.1 % 2 ^ j < 2 ^ (j + 1) := by
    have := Nat.mod_lt w.1 (Nat.two_pow_pos j)
    have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
    omega
  simp only [fftHighPartner, Nat.add_assoc]
  rw [Nat.mul_comm (w.1 / 2 ^ (j + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma div_two_pow_mod_two_fftLowPartner (d j : ℕ) (hj : j < d) (w : Fin (2 ^ d)) :
    ((fftLowPartner d j hj w).1 / 2 ^ j) % 2 = 0 := by
  have hv : (fftLowPartner d j hj w).1 = w.1 % 2 ^ j + ((w.1 / 2 ^ (j + 1)) * 2) * 2 ^ j := by
    change (w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1) + w.1 % 2 ^ j = _; rw [pow_succ]; ring
  rw [hv, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
    Nat.div_eq_zero_iff.mpr (Or.inr (Nat.mod_lt _ (Nat.two_pow_pos j))), zero_add, Nat.mul_mod_left]

private lemma div_two_pow_mod_two_fftHighPartner (d j : ℕ) (hj : j < d) (w : Fin (2 ^ d)) :
    ((fftHighPartner d j hj w).1 / 2 ^ j) % 2 = 1 := by
  have hv : (fftHighPartner d j hj w).1 =
      w.1 % 2 ^ j + ((w.1 / 2 ^ (j + 1)) * 2 + 1) * 2 ^ j := by
    change (w.1 / 2 ^ (j + 1)) * 2 ^ (j + 1) + 2 ^ j + w.1 % 2 ^ j = _; rw [pow_succ]; ring
  rw [hv, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
    Nat.div_eq_zero_iff.mpr (Or.inr (Nat.mod_lt _ (Nat.two_pow_pos j))), zero_add]
  omega

private lemma partner_eq_iff (d j : ℕ) (hj : j < d) (u w : Fin (2 ^ d)) :
    (fftLowPartner d j hj u = w ∨ fftHighPartner d j hj u = w) ↔
      u.1 / 2 ^ (j + 1) = w.1 / 2 ^ (j + 1) ∧ u.1 % 2 ^ j = w.1 % 2 ^ j := by
  refine ⟨?_, fun ⟨hdiv, hmod⟩ ↦ ?_⟩
  · rintro (rfl | rfl)
    · exact ⟨(div_two_pow_succ_fftLowPartner d j hj u).symm,
        (mod_two_pow_fftLowPartner d j hj u).symm⟩
    · exact ⟨(div_two_pow_succ_fftHighPartner d j hj u).symm,
        (mod_two_pow_fftHighPartner d j hj u).symm⟩
  · have hlow : fftLowPartner d j hj u = fftLowPartner d j hj w := by
      ext; simp [fftLowPartner, hdiv, hmod]
    have hhigh : fftHighPartner d j hj u = fftHighPartner d j hj w := by
      ext; simp [fftHighPartner, hdiv, hmod]
    rw [hlow, hhigh]
    exact (eq_fftLowPartner_or_eq_fftHighPartner d j hj w).imp Eq.symm Eq.symm

private lemma div_two_pow_eq_of_le {a b j k : ℕ} (hjk : j ≤ k) (h : a / 2 ^ j = b / 2 ^ j) :
    a / 2 ^ k = b / 2 ^ k := by
  rw [show 2 ^ k = 2 ^ j * 2 ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hjk],
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

private def fftLayerAt {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    (Z : InterventionPlan (fftGraph d) R) (Y : Fin (2 ^ d) → R) (k : ℕ) (hk : k ≤ d)
    (w : Fin (2 ^ d)) : R :=
  (fftCompCircuit d ω).stateAtIntervened Z (fftInput d Y) (d - k + 1)
    (⟨k, Nat.lt_succ_of_le hk⟩, w)

private lemma fftLayerAt_empty_top {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    (Y : Fin (2 ^ d) → R) (w : Fin (2 ^ d)) :
    fftLayerAt d ω ∅ Y d (le_refl d) w = Y w := by
  unfold fftLayerAt
  rw [Nat.sub_self, zero_add, CompCircuit.stateAtIntervened_succ, CompCircuit.stepIntervened_apply,
    CompCircuit.effectiveNodeFun_empty]
  simp [fftNodeFun, fftInput]

private lemma fftLayerAt_step_of_not_mem {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    (Z : InterventionPlan (fftGraph d) R) (Y : Fin (2 ^ d) → R) {k : ℕ} (hk : k + 1 ≤ d)
    {w : Fin (2 ^ d)} (hnot : ((⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩, w), d - k) ∉
      Z.sites) :
    fftLayerAt d ω Z Y k (Nat.le_of_succ_le hk) w =
      fftStageStep d k hk ω (fftLayerAt d ω Z Y (k + 1) hk) w := by
  simp only [fftLayerAt]
  rw [CompCircuit.stateAtIntervened_succ, CompCircuit.stepIntervened_apply,
    (fftCompCircuit d ω).effectiveNodeFun_of_not_mem Z hnot]
  simp only [fftCompCircuit, fftNodeFun, show k < d from hk, dite_true,
    show d - k = d - (k + 1) + 1 by omega]
  rfl

private lemma fftLayerAt_empty_zero {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    (k : ℕ) (hk : k ≤ d) (w : Fin (2 ^ d)) :
    fftLayerAt d ω ∅ 0 k hk w = 0 := by
  suffices ∀ (m : ℕ) {j : ℕ} (hj : j ≤ d), d - j = m → ∀ v : Fin (2 ^ d),
      fftLayerAt d ω ∅ 0 j hj v = 0 from this (d - k) hk rfl w
  intro m; induction m with
  | zero =>
    intro j hj hmj v; have hjd : j = d := by omega
    subst hjd; exact fftLayerAt_empty_top j ω 0 v
  | succ m ih =>
    intro j hj hmj v; have hj_lt : j + 1 ≤ d := by omega
    rw [fftLayerAt_step_of_not_mem d ω ∅ 0 hj_lt (by simp)]
    simp [fftStageStep, show fftLayerAt d ω ∅ 0 (j + 1) hj_lt = 0 from
      funext fun u ↦ ih hj_lt (by omega) u]

private def finTwoPowSuccEquiv (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) where
  toFun
    | .inl r => ⟨2 * r.1, by have := r.2; rw [pow_succ]; omega⟩
    | .inr r => ⟨2 * r.1 + 1, by have := r.2; rw [pow_succ]; omega⟩
  invFun q :=
    have hq : q.1 / 2 < 2 ^ m :=
      Nat.div_lt_of_lt_mul (by simpa [pow_succ, Nat.mul_comm] using q.2)
    if q.1 % 2 = 0 then .inl ⟨q.1 / 2, hq⟩ else .inr ⟨q.1 / 2, hq⟩
  left_inv
    | .inl r => by dsimp; rw [ite_eq_left (by omega)]; congr 1; ext; dsimp; omega
    | .inr r => by dsimp; rw [ite_eq_right (by omega)]; congr 1; ext; dsimp; omega
  right_inv q := by dsimp; split_ifs with h <;> ext <;> dsimp <;> omega

private lemma sum_fin_two_pow_succ {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : Fin (2 ^ (m + 1)) → M) :
    (∑ q : Fin (2 ^ (m + 1)), f q) =
      (∑ r : Fin (2 ^ m), f ⟨2 * r.1, by have := r.2; rw [pow_succ]; omega⟩) +
        (∑ r : Fin (2 ^ m), f ⟨2 * r.1 + 1, by have := r.2; rw [pow_succ]; omega⟩) := by
  rw [← Equiv.sum_comp (finTwoPowSuccEquiv m), Fintype.sum_sum_type]; rfl

private lemma fftStageIdx_lt {d m k : ℕ} (hk : k ≤ d) (hmk : d - k = m)
    (w : Fin (2 ^ d)) (q : Fin (2 ^ m)) :
    q.1 * 2 ^ k + w.1 % 2 ^ k < 2 ^ d := by
  have hpow : 2 ^ m * 2 ^ k = 2 ^ d := by rw [← pow_add, ← hmk, Nat.sub_add_cancel hk]
  calc q.1 * 2 ^ k + w.1 % 2 ^ k < q.1 * 2 ^ k + 2 ^ k :=
        Nat.add_lt_add_left (Nat.mod_lt w.1 (Nat.two_pow_pos k)) _
    _ = (q.1 + 1) * 2 ^ k := by ring
    _ ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt q.2)
    _ = 2 ^ d := hpow

private lemma pow_two_pow_eq_one_of_half_eq_neg_one {R : Type*} [CommRing R] {d : ℕ}
    (hd : 1 ≤ d) {x : R} (hx : x ^ (2 ^ (d - 1)) = -1) : x ^ (2 ^ d) = 1 := by
  have hd_eq : 2 ^ d = 2 ^ (d - 1) * 2 := by conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  rw [hd_eq, pow_mul, hx]; ring

private lemma fftLayerAt_empty_eq_stageSum {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (ω : Rˣ) (hω : (ω : R) ^ (2 ^ (d - 1)) = -1) (Y : Fin (2 ^ d) → R) :
    ∀ (m : ℕ) {k : ℕ} (hk : k ≤ d) (hmk : d - k = m) (w : Fin (2 ^ d)),
      fftLayerAt d ω ∅ Y k hk w =
        ∑ q : Fin (2 ^ m), (ω : R) ^ (fftBitRev m (w.1 / 2 ^ k) * (q.1 * 2 ^ k)) *
          Y ⟨q.1 * 2 ^ k + w.1 % 2 ^ k, fftStageIdx_lt hk hmk w q⟩
  | 0, k, hk, hmk, w => by
    have hkd : k = d := by omega
    subst hkd; rw [fftLayerAt_empty_top]
    change Y w = ∑ q : Fin 1, (ω : R) ^ (fftBitRev 0 (w.1 / 2 ^ k) * (q.1 * 2 ^ k)) *
      Y ⟨q.1 * 2 ^ k + w.1 % 2 ^ k, fftStageIdx_lt hk hmk w q⟩
    rw [Fin.sum_univ_one]
    have hw : (⟨(0 : Fin 1).1 * 2 ^ k + w.1 % 2 ^ k, fftStageIdx_lt hk hmk w 0⟩ :
        Fin (2 ^ k)) = w := by ext; simpa using Nat.mod_eq_of_lt w.2
    rw [hw]; simp [fftBitRev]
  | m + 1, k, hk, hmk, w => by
    have hk_lt : k < d := by omega
    have hmk' : d - (k + 1) = m := by omega
    have hω_one : (ω : R) ^ (2 ^ d) = 1 := pow_two_pow_eq_one_of_half_eq_neg_one hd hω
    have hpow_d : 2 ^ m * 2 ^ (k + 1) = 2 ^ d := by rw [← pow_add, show m + (k + 1) = d by omega]
    have hpow_d1 : 2 ^ m * 2 ^ k = 2 ^ (d - 1) := by rw [← pow_add, show m + k = d - 1 by omega]
    let w₀ := fftLowPartner d k hk_lt w; let w₁ := fftHighPartner d k hk_lt w
    let b := (w.1 / 2 ^ k) % 2; let rev := fftBitRev m (w.1 / 2 ^ (k + 1))
    have hrev_eq : fftBitRev (m + 1) (w.1 / 2 ^ k) = b * 2 ^ m + rev := by
      simp only [fftBitRev, b, rev, Nat.div_div_eq_div_mul, ← pow_succ]
    have htw : (fftTwiddle d k ω w : R) = (ω : R) ^ (rev * 2 ^ k) := by
      simp only [fftTwiddle, Units.val_pow_eq_pow_val, show d - 1 - k = m by omega, rev]
    have ih₀ := fftLayerAt_empty_eq_stageSum hd ω hω Y m hk_lt hmk' w₀
    have ih₁ := fftLayerAt_empty_eq_stageSum hd ω hω Y m hk_lt hmk' w₁
    rw [div_two_pow_succ_fftLowPartner] at ih₀; rw [div_two_pow_succ_fftHighPartner] at ih₁
    rw [fftLayerAt_step_of_not_mem d ω ∅ Y hk_lt (by simp), sum_fin_two_pow_succ]
    have heven_term (r : Fin (2 ^ m)) :
        (ω : R) ^ (fftBitRev (m + 1) (w.1 / 2 ^ k) * (2 * r.1 * 2 ^ k)) *
          Y ⟨2 * r.1 * 2 ^ k + w.1 % 2 ^ k,
            fftStageIdx_lt hk hmk w ⟨2 * r.1, by have := r.2; rw [pow_succ]; omega⟩⟩ =
        (ω : R) ^ (rev * (r.1 * 2 ^ (k + 1))) *
          Y ⟨r.1 * 2 ^ (k + 1) + w₀.1 % 2 ^ (k + 1), fftStageIdx_lt hk_lt hmk' w₀ r⟩ := by
      have hexp : (b * 2 ^ m + rev) * (2 * r.1 * 2 ^ k) =
          2 ^ d * (b * r.1) + rev * (r.1 * 2 ^ (k + 1)) := by rw [← hpow_d, pow_succ]; ring
      have hidx : (⟨2 * r.1 * 2 ^ k + w.1 % 2 ^ k,
          fftStageIdx_lt hk hmk w ⟨2 * r.1, by have := r.2; rw [pow_succ]; omega⟩⟩ :
            Fin (2 ^ d)) = ⟨r.1 * 2 ^ (k + 1) + w₀.1 % 2 ^ (k + 1),
              fftStageIdx_lt hk_lt hmk' w₀ r⟩ := by
        ext; dsimp only [w₀]; rw [mod_two_pow_succ_fftLowPartner, pow_succ]; ring
      rw [hrev_eq, hexp, pow_add, pow_mul, hω_one, one_pow, one_mul, hidx]
    have hodd_term (r : Fin (2 ^ m)) :
        (ω : R) ^ (fftBitRev (m + 1) (w.1 / 2 ^ k) * ((2 * r.1 + 1) * 2 ^ k)) *
          Y ⟨(2 * r.1 + 1) * 2 ^ k + w.1 % 2 ^ k,
            fftStageIdx_lt hk hmk w ⟨2 * r.1 + 1, by have := r.2; rw [pow_succ]; omega⟩⟩ =
        ((ω : R) ^ (2 ^ (d - 1))) ^ b * ((fftTwiddle d k ω w : R) *
          ((ω : R) ^ (rev * (r.1 * 2 ^ (k + 1))) *
            Y ⟨r.1 * 2 ^ (k + 1) + w₁.1 % 2 ^ (k + 1), fftStageIdx_lt hk_lt hmk' w₁ r⟩)) := by
      have hexp : (b * 2 ^ m + rev) * ((2 * r.1 + 1) * 2 ^ k) =
          2 ^ d * (b * r.1) + (2 ^ (d - 1) * b + (rev * 2 ^ k + rev * (r.1 * 2 ^ (k + 1)))) := by
        rw [← hpow_d, ← hpow_d1, pow_succ]; ring
      have hidx : (⟨(2 * r.1 + 1) * 2 ^ k + w.1 % 2 ^ k,
          fftStageIdx_lt hk hmk w ⟨2 * r.1 + 1, by have := r.2; rw [pow_succ]; omega⟩⟩ :
            Fin (2 ^ d)) = ⟨r.1 * 2 ^ (k + 1) + w₁.1 % 2 ^ (k + 1),
              fftStageIdx_lt hk_lt hmk' w₁ r⟩ := by
        ext; dsimp only [w₁]; rw [mod_two_pow_succ_fftHighPartner, pow_succ]; ring
      rw [hrev_eq, hexp, pow_add, pow_mul, hω_one, one_pow, one_mul, pow_add, pow_add,
        pow_mul, ← htw, hidx]; ring
    simp only [heven_term, hodd_term, ← Finset.mul_sum, fftStageStep]
    change (if w = w₀ then
        fftLayerAt d ω ∅ Y (k + 1) hk_lt w₀ +
          (fftTwiddle d k ω w : R) * fftLayerAt d ω ∅ Y (k + 1) hk_lt w₁
      else
        fftLayerAt d ω ∅ Y (k + 1) hk_lt w₀ -
          (fftTwiddle d k ω w : R) * fftLayerAt d ω ∅ Y (k + 1) hk_lt w₁) = _
    rw [ih₀, ih₁]; dsimp only [rev]
    split_ifs with hw
    · have hb : b = 0 := by
        dsimp only [b]; conv_lhs => rw [hw]
        exact div_two_pow_mod_two_fftLowPartner d k hk_lt w
      rw [hb, pow_zero, one_mul]
    · have hw₁ : w = w₁ := (eq_fftLowPartner_or_eq_fftHighPartner d k hk_lt w).resolve_left hw
      have hb : b = 1 := by
        dsimp only [b]; conv_lhs => rw [hw₁]
        exact div_two_pow_mod_two_fftHighPartner d k hk_lt w
      rw [hb, pow_one, hω]; ring

/-- General-$d$ $2^d$-point Discrete Fourier Transform correctness for `fftCompCircuit d ω`: for
any $d \ge 1$ and unit `ω : Rˣ` satisfying `(ω : R) ^ (2 ^ (d - 1)) = -1`, the unmodified $d$-stage
radix-2 butterfly circuit evaluates the exact $2^d$-point DFT at bit-reversed output frequency
`fftBitRev d u.1`. -/
theorem fftIO_empty_eq_dft {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) (ω : Rˣ)
    (hω : (ω : R) ^ (2 ^ (d - 1)) = -1) (Y : Fin (2 ^ d) → R) (u : Fin (2 ^ d)) :
    fftIO d ω ∅ Y u = ∑ j : Fin (2 ^ d), (ω : R) ^ (fftBitRev d u.1 * j.1) * Y j := by
  have hlayer : fftIO d ω ∅ Y u = fftLayerAt d ω ∅ Y 0 (Nat.zero_le d) u := by
    simp [fftIO, fftLayerAt]
  rw [hlayer, fftLayerAt_empty_eq_stageSum hd ω hω Y d (Nat.zero_le d) (Nat.sub_zero d) u]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (⟨j.1 * 2 ^ 0 + u.1 % 2 ^ 0,
      fftStageIdx_lt (Nat.zero_le d) (Nat.sub_zero d) u j⟩ : Fin (2 ^ d)) = j := by
    ext; simp [Nat.mod_one]
  rw [hj]; simp

/-- For `d = 2` ($2^2 = 4$ points) and any unit `ω : Rˣ` with `(ω : R) ^ 2 = -1`, the unmodified
2-stage butterfly circuit `fftCompCircuit 2 ω` computes the exact 4-point Discrete Fourier
Transform at bit-reversed output frequency `fftBitRev 2 u.1`. -/
theorem fftIO_two_empty_eq_dft {R : Type*} [CommRing R] (ω : Rˣ) (hω : (ω : R) ^ 2 = -1)
    (Y : Fin 4 → R) (u : Fin 4) :
    fftIO 2 ω ∅ Y u = ∑ j : Fin 4, (ω : R) ^ (fftBitRev 2 u.1 * j.1) * Y j :=
  fftIO_empty_eq_dft (by decide : 1 ≤ 2) ω hω Y u

/-!
### Forward Influence Cones and Multi-Stage Perturbation Propagation
-/

/-- Forward influence cone of a node at stage distance `k` (`k ≤ d`) left of the output layer on
wire `w : Fin (2 ^ d)` in a $2^d$-point radix-2 FFT butterfly network: the $2^k$-element subcube
of output wires sharing the upper `d - k` bits `w / 2 ^ k`. -/
def fftInfluenceCone (d k : ℕ) (hk : k ≤ d) (w : Fin (2 ^ d)) : Finset (Fin (2 ^ d)) :=
  (Finset.univ : Finset (Fin (2 ^ k))).map
    ⟨fun i : Fin (2 ^ k) ↦ ⟨(w.1 / 2 ^ k) * 2 ^ k + i.1, fftSubcubeIndex_lt hk w i⟩,
      fun _ _ h ↦ by simp only [Fin.ext_iff] at h ⊢; omega⟩

theorem fftInfluenceCone_def (d k : ℕ) (hk : k ≤ d) (w : Fin (2 ^ d)) :
    fftInfluenceCone d k hk w =
      (Finset.univ : Finset (Fin (2 ^ k))).map
        ⟨fun i : Fin (2 ^ k) ↦ ⟨(w.1 / 2 ^ k) * 2 ^ k + i.1, fftSubcubeIndex_lt hk w i⟩,
          fun _ _ h ↦ by simp only [Fin.ext_iff] at h ⊢; omega⟩ := by rfl

/-- The forward influence cone of any node at stage distance `k` left of the output layer has
exact cardinality $2^k$. -/
@[simp, grind =] theorem card_fftInfluenceCone (d k : ℕ) (hk : k ≤ d) (w : Fin (2 ^ d)) :
    (fftInfluenceCone d k hk w).card = 2 ^ k := by simp [fftInfluenceCone]

/-- Membership in `fftInfluenceCone d k hk w` is equivalent to sharing the upper `d - k` bits
`u.1 / 2 ^ k = w.1 / 2 ^ k`. -/
@[simp, grind =] theorem mem_fftInfluenceCone_iff {d k : ℕ} (hk : k ≤ d) {w u : Fin (2 ^ d)} :
    u ∈ fftInfluenceCone d k hk w ↔ u.1 / 2 ^ k = w.1 / 2 ^ k := by
  simp only [fftInfluenceCone, Finset.mem_map, Finset.mem_univ, true_and]; constructor
  · rintro ⟨i, rfl⟩
    change ((w.1 / 2 ^ k) * 2 ^ k + i.1) / 2 ^ k = w.1 / 2 ^ k
    rw [Nat.add_comm, Nat.mul_comm (w.1 / 2 ^ k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
      Nat.div_eq_zero_iff.mpr (Or.inr i.2), zero_add]
  · intro hdiv; refine ⟨⟨u.1 % 2 ^ k, Nat.mod_lt u.1 (Nat.two_pow_pos k)⟩, Fin.ext ?_⟩
    change (w.1 / 2 ^ k) * 2 ^ k + u.1 % 2 ^ k = u.1; rw [← hdiv, Nat.mul_comm, Nat.div_add_mod]

/-- Every wire `w` belongs to its own $k$-stage forward influence cone. -/
theorem self_mem_fftInfluenceCone (d k : ℕ) (hk : k ≤ d) (w : Fin (2 ^ d)) :
    w ∈ fftInfluenceCone d k hk w := by simp

/-- Any wire `w'` in `fftInfluenceCone d k hk w` has the same quotient `w'.1 / 2 ^ k = w.1 / 2 ^ k`
and generates the exact same $2^k$-element forward influence cone. -/
theorem fftInfluenceCone_eq_of_mem {d k : ℕ} (hk : k ≤ d) {w w' : Fin (2 ^ d)}
    (hw' : w' ∈ fftInfluenceCone d k hk w) :
    fftInfluenceCone d k hk w' = fftInfluenceCone d k hk w := by
  have hdiv : w'.1 / 2 ^ k = w.1 / 2 ^ k := (mem_fftInfluenceCone_iff hk).mp hw'
  ext u; simp [hdiv]

/-- Unmodified propagation of a layer-`k` state vector `st : Fin (2 ^ d) → R` (`k ≤ d`) through
butterfly stages `k - 1, ..., 0` down to the output layer `0`. -/
def fftPropagate {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ) :
    (k : ℕ) → k ≤ d → (Fin (2 ^ d) → R) → Fin (2 ^ d) → R
  | 0, _, st => st
  | k + 1, hk, st => fftPropagate d ω k (Nat.le_of_succ_le hk) (fftStageStep d k hk ω st)

private lemma fftPropagate_congr_subcube {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ) :
    ∀ (k : ℕ) (hk : k ≤ d) {st₁ st₂ : Fin (2 ^ d) → R} (u : Fin (2 ^ d)),
      (∀ v : Fin (2 ^ d), v.1 / 2 ^ k = u.1 / 2 ^ k → st₁ v = st₂ v) →
      fftPropagate d ω k hk st₁ u = fftPropagate d ω k hk st₂ u
  | 0, _, _, _, u, h => h u rfl
  | k + 1, hk, st₁, st₂, u, h => by
    refine fftPropagate_congr_subcube d ω k (Nat.le_of_succ_le hk) u fun v hv ↦ ?_
    have hvu : v.1 / 2 ^ (k + 1) = u.1 / 2 ^ (k + 1) := div_two_pow_eq_of_le (Nat.le_succ k) hv
    have h0 := h _ ((div_two_pow_succ_fftLowPartner d k hk v).trans hvu)
    have h1 := h _ ((div_two_pow_succ_fftHighPartner d k hk v).trans hvu)
    simp only [fftStageStep, h0, h1]

private lemma unit_mul_sub_ne_zero {R : Type*} [CommRing R] (α : Rˣ) {x y : R} (hxy : x ≠ y) :
    (α : R) * (x - y) ≠ 0 := by
  intro hzero; apply hxy; apply sub_eq_zero.mp
  calc x - y = ((↑α⁻¹ : R) * (α : R)) * (x - y) := by rw [Units.inv_mul, one_mul]
    _ = (↑α⁻¹ : R) * ((α : R) * (x - y)) := by ring
    _ = 0 := by rw [hzero, mul_zero]

private lemma fftStageStep_ne_of_low_diff {R : Type*} [CommRing R] (d k : ℕ) (hk : k < d)
    (ω : Rˣ) {st₁ st₂ : Fin (2 ^ d) → R} {v : Fin (2 ^ d)}
    (hlow : st₁ (fftLowPartner d k hk v) ≠ st₂ (fftLowPartner d k hk v))
    (hhigh : st₁ (fftHighPartner d k hk v) = st₂ (fftHighPartner d k hk v)) :
    fftStageStep d k hk ω st₁ v ≠ fftStageStep d k hk ω st₂ v := by
  simp only [fftStageStep, hhigh]; split_ifs <;> intro heq <;> apply hlow
  · exact add_right_cancel heq
  · exact sub_left_inj.mp heq

private lemma fftStageStep_ne_of_high_diff {R : Type*} [CommRing R] (d k : ℕ) (hk : k < d)
    (ω : Rˣ) {st₁ st₂ : Fin (2 ^ d) → R} {v : Fin (2 ^ d)}
    (hlow : st₁ (fftLowPartner d k hk v) = st₂ (fftLowPartner d k hk v))
    (hhigh : st₁ (fftHighPartner d k hk v) ≠ st₂ (fftHighPartner d k hk v)) :
    fftStageStep d k hk ω st₁ v ≠ fftStageStep d k hk ω st₂ v := by
  simp only [fftStageStep, hlow]
  have hmul := unit_mul_sub_ne_zero (fftTwiddle d k ω v) hhigh
  split_ifs with hv <;> intro heq <;> apply hmul
  · calc (fftTwiddle d k ω v : R) *
          (st₁ (fftHighPartner d k hk v) - st₂ (fftHighPartner d k hk v)) =
        (st₂ (fftLowPartner d k hk v) +
          (fftTwiddle d k ω v : R) * st₁ (fftHighPartner d k hk v)) -
        (st₂ (fftLowPartner d k hk v) +
          (fftTwiddle d k ω v : R) * st₂ (fftHighPartner d k hk v)) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  · calc (fftTwiddle d k ω v : R) *
          (st₁ (fftHighPartner d k hk v) - st₂ (fftHighPartner d k hk v)) =
        (st₂ (fftLowPartner d k hk v) -
          (fftTwiddle d k ω v : R) * st₂ (fftHighPartner d k hk v)) -
        (st₂ (fftLowPartner d k hk v) -
          (fftTwiddle d k ω v : R) * st₁ (fftHighPartner d k hk v)) := by ring
      _ = 0 := sub_eq_zero.mpr heq.symm

private lemma fftPropagate_ne_of_subcube_single_diff {R : Type*} [CommRing R]
    (d : ℕ) (ω : Rˣ) :
    ∀ (k : ℕ) (hk : k ≤ d) {st₁ st₂ : Fin (2 ^ d) → R} (w u : Fin (2 ^ d)),
      (∀ v : Fin (2 ^ d), v.1 / 2 ^ k = w.1 / 2 ^ k → v ≠ w → st₁ v = st₂ v) →
      st₁ w ≠ st₂ w → u.1 / 2 ^ k = w.1 / 2 ^ k →
      fftPropagate d ω k hk st₁ u ≠ fftPropagate d ω k hk st₂ u
  | 0, _, _, _, w, u, _, hne, hdiv => by
    obtain rfl : u = w := Fin.ext (by simpa using hdiv); exact hne
  | k + 1, hk, st₁, st₂, w, u, hoff, hne, hdiv => by
    let hk_le : k ≤ d := Nat.le_of_succ_le hk
    let w' : Fin (2 ^ d) := ⟨(u.1 / 2 ^ k) * 2 ^ k + w.1 % 2 ^ k,
      fftSubcubeIndex_lt hk_le u ⟨w.1 % 2 ^ k, Nat.mod_lt w.1 (Nat.two_pow_pos k)⟩⟩
    have hw'mem : w' ∈ fftInfluenceCone d k hk_le u := by
      rw [fftInfluenceCone_def, Finset.mem_map]
      exact ⟨⟨w.1 % 2 ^ k, Nat.mod_lt w.1 (Nat.two_pow_pos k)⟩, Finset.mem_univ _, rfl⟩
    have hw'div : w'.1 / 2 ^ k = u.1 / 2 ^ k := (mem_fftInfluenceCone_iff hk_le).mp hw'mem
    have hw'mod : w'.1 % 2 ^ k = w.1 % 2 ^ k := by
      change ((u.1 / 2 ^ k) * 2 ^ k + w.1 % 2 ^ k) % 2 ^ k = w.1 % 2 ^ k
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_mod]
    have hw'div1 : w'.1 / 2 ^ (k + 1) = w.1 / 2 ^ (k + 1) :=
      (div_two_pow_eq_of_le (Nat.le_succ k) hw'div).trans hdiv
    refine fftPropagate_ne_of_subcube_single_diff d ω k hk_le w' u ?_ ?_ hw'div.symm
    · intro v hv hvw'
      have hvmod : v.1 % 2 ^ k ≠ w.1 % 2 ^ k := fun hmod_eq ↦ hvw' <| Fin.ext <| by
        have h1 : (v.1 / 2 ^ k) * 2 ^ k + v.1 % 2 ^ k = v.1 := by rw [Nat.mul_comm, Nat.div_add_mod]
        have h2 : (w'.1 / 2 ^ k) * 2 ^ k + w'.1 % 2 ^ k = w'.1 := by
          rw [Nat.mul_comm, Nat.div_add_mod]
        rw [← h1, ← h2, hv, hmod_eq, hw'mod]
      have hnotp : ¬ (fftLowPartner d k hk v = w ∨ fftHighPartner d k hk v = w) := by
        rw [partner_eq_iff]; exact fun h ↦ hvmod h.2
      have hvdiv1 : v.1 / 2 ^ (k + 1) = w.1 / 2 ^ (k + 1) :=
        (div_two_pow_eq_of_le (Nat.le_succ k) hv).trans hw'div1
      have h0 : st₁ (fftLowPartner d k hk v) = st₂ (fftLowPartner d k hk v) :=
        hoff _ ((div_two_pow_succ_fftLowPartner d k hk v).trans hvdiv1) (hnotp ∘ Or.inl)
      have h1 : st₁ (fftHighPartner d k hk v) = st₂ (fftHighPartner d k hk v) :=
        hoff _ ((div_two_pow_succ_fftHighPartner d k hk v).trans hvdiv1) (hnotp ∘ Or.inr)
      simp only [fftStageStep, h0, h1]
    · have hneq := fftLowPartner_ne_fftHighPartner d k hk w'
      rcases (partner_eq_iff d k hk w' w).mpr ⟨hw'div1, hw'mod⟩ with hlow | hhigh
      · refine fftStageStep_ne_of_low_diff d k hk ω (by rw [hlow]; exact hne) ?_
        exact hoff _ ((div_two_pow_succ_fftHighPartner d k hk w').trans hw'div1)
          (fun hh ↦ hneq (hlow.trans hh.symm))
      · refine fftStageStep_ne_of_high_diff d k hk ω ?_ (by rw [hhigh]; exact hne)
        exact hoff _ ((div_two_pow_succ_fftLowPartner d k hk w').trans hw'div1)
          (fun hl ↦ hneq (hl.trans hhigh.symm))

/-- If two layer-`k` state vectors `st₁` and `st₂` agree on every wire except `w`, where
`st₁ w ≠ st₂ w`, then after unmodified propagation through butterfly stages `k - 1, ..., 0`,
their output vectors at layer `0` differ at wire `u` if and only if `u` lies in
`fftInfluenceCone d k hk w`. -/
theorem fftPropagate_ne_iff_mem_fftInfluenceCone {R : Type*} [CommRing R]
    (d k : ℕ) (hk : k ≤ d) (ω : Rˣ) {st₁ st₂ : Fin (2 ^ d) → R} {w : Fin (2 ^ d)}
    (h_off : ∀ v : Fin (2 ^ d), v ≠ w → st₁ v = st₂ v) (h_ne : st₁ w ≠ st₂ w)
    (u : Fin (2 ^ d)) :
    fftPropagate d ω k hk st₁ u ≠ fftPropagate d ω k hk st₂ u ↔
      u ∈ fftInfluenceCone d k hk w := by
  rw [mem_fftInfluenceCone_iff hk]
  refine ⟨fun hdiff ↦ by_contra fun hndiv ↦ hdiff ?_, fun hdiv ↦ ?_⟩
  · exact fftPropagate_congr_subcube d ω k hk u fun v hv ↦
      h_off v fun hvw ↦ hndiv (by rw [← hv, hvw])
  · exact fftPropagate_ne_of_subcube_single_diff d ω k hk w u (fun v _ hv ↦ h_off v hv) h_ne hdiv

/-!
### Active Diagonal Execution and Single-Site Intervention Dichotomy
-/

private lemma stateAtIntervened_eq_stateAt_of_lt {V S : Type*} [DecidableEq V]
    (C : CompCircuit V S) (Z : InterventionPlan C.graph S) (inp : ℕ → V → S) :
    ∀ (t : ℕ), (∀ p ∈ Z.sites, t ≤ p.2) → C.stateAtIntervened Z inp t = C.stateAt inp t
  | 0, _ => by simp
  | t + 1, h => by
    have ih := stateAtIntervened_eq_stateAt_of_lt C Z inp t fun p hp ↦ Nat.le_of_succ_le (h p hp)
    ext i; rw [CompCircuit.stateAtIntervened_succ, CompCircuit.stateAt_succ, ih,
      CompCircuit.stepIntervened_apply, CompCircuit.stepPerNode_apply,
      C.effectiveNodeFun_of_not_mem Z (fun hm ↦ Nat.not_succ_le_self t (h (i, t) hm))]

private lemma fftIO_eq_fftPropagate_of_no_later_sites {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    (Z : InterventionPlan (fftGraph d) R) (Y : Fin (2 ^ d) → R) :
    ∀ (k : ℕ) (hk : k ≤ d),
      (∀ (j : ℕ) (hj : j < k) (w : Fin (2 ^ d)),
        ((⟨j, Nat.lt_succ_of_le (Nat.le_of_lt (lt_of_lt_of_le hj hk))⟩, w), d - j) ∉ Z.sites) →
      fftIO d ω Z Y = fftPropagate d ω k hk (fftLayerAt d ω Z Y k hk)
  | 0, _, _ => rfl
  | k + 1, hk, hno => by
    have ih := fftIO_eq_fftPropagate_of_no_later_sites d ω Z Y k (Nat.le_of_succ_le hk)
      fun j hj w ↦ hno j (Nat.lt_succ_of_lt hj) w
    have hstep : fftLayerAt d ω Z Y k (Nat.le_of_succ_le hk) =
        fftStageStep d k hk ω (fftLayerAt d ω Z Y (k + 1) hk) :=
      funext fun w ↦ fftLayerAt_step_of_not_mem d ω Z Y hk (hno k (Nat.lt_succ_self k) w)
    rw [ih, hstep]; rfl

private lemma fftLayerAt_eq_of_pre_eq_of_not_mem {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    (Z : InterventionPlan (fftGraph d) R) (Y : Fin (2 ^ d) → R) {k : ℕ} (hk : k ≤ d)
    {v : Fin (2 ^ d)}
    (hpre : (fftCompCircuit d ω).stateAtIntervened Z (fftInput d Y) (d - k) =
      (fftCompCircuit d ω).stateAtIntervened ∅ (fftInput d Y) (d - k))
    (hnot : ((⟨k, Nat.lt_succ_of_le hk⟩, v), d - k) ∉ Z.sites) :
    fftLayerAt d ω Z Y k hk v = fftLayerAt d ω ∅ Y k hk v := by
  simp only [fftLayerAt]
  rw [CompCircuit.stateAtIntervened_succ, CompCircuit.stateAtIntervened_succ, hpre,
    CompCircuit.stepIntervened_apply, CompCircuit.stepIntervened_apply,
    (fftCompCircuit d ω).effectiveNodeFun_of_not_mem Z hnot, CompCircuit.effectiveNodeFun_empty]

private lemma fftIO_active_site_props {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    {Z : InterventionPlan (fftGraph d) R} {k : ℕ} (hk_lt : k < d + 1) {w : Fin (2 ^ d)}
    (hsites : Z.sites = {((⟨k, hk_lt⟩, w), d - k)}) :
    let hk := Nat.le_of_lt_succ hk_lt
    (∀ Y, fftIO d ω Z Y = fftPropagate d ω k hk (fftLayerAt d ω Z Y k hk)) ∧
    (∀ Y, fftIO d ω ∅ Y = fftPropagate d ω k hk (fftLayerAt d ω ∅ Y k hk)) ∧
    (∀ Y, (fftCompCircuit d ω).stateAtIntervened Z (fftInput d Y) (d - k) =
      (fftCompCircuit d ω).stateAtIntervened ∅ (fftInput d Y) (d - k)) ∧
    (∀ Y (v : Fin (2 ^ d)), v ≠ w →
      fftLayerAt d ω Z Y k hk v = fftLayerAt d ω ∅ Y k hk v) := by
  have hk : k ≤ d := Nat.le_of_lt_succ hk_lt
  have hpre : ∀ Y, (fftCompCircuit d ω).stateAtIntervened Z (fftInput d Y) (d - k) =
      (fftCompCircuit d ω).stateAtIntervened ∅ (fftInput d Y) (d - k) := fun Y ↦ by
    rw [CompCircuit.stateAtIntervened_empty]
    refine stateAtIntervened_eq_stateAt_of_lt (fftCompCircuit d ω) Z (fftInput d Y) (d - k)
      fun p hp ↦ ?_
    rw [hsites, Finset.mem_singleton] at hp; rw [hp]
  refine ⟨fun Y ↦ ?_, fun Y ↦ ?_, hpre, fun Y v hvw ↦ ?_⟩
  · refine fftIO_eq_fftPropagate_of_no_later_sites d ω Z Y k hk fun j hj _ hmem ↦ ?_
    rw [hsites, Finset.mem_singleton] at hmem
    have hj_eq : j = k := congrArg (fun p ↦ p.1.1.1) hmem; omega
  · exact fftIO_eq_fftPropagate_of_no_later_sites d ω ∅ Y k hk fun _ _ _ h ↦ by simp at h
  · refine fftLayerAt_eq_of_pre_eq_of_not_mem d ω Z Y hk (hpre Y) ?_
    rw [hsites, Finset.mem_singleton]; exact fun heq ↦ hvw (congrArg (fun p ↦ p.1.2) heq)

private lemma fftIO_cone_of_single_active_site {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    {Z : InterventionPlan (fftGraph d) R} {k : ℕ} (hk_lt : k < d + 1) {w : Fin (2 ^ d)}
    (hsites : Z.sites = {((⟨k, hk_lt⟩, w), d - k)})
    (hex : ∃ Y₀ : Fin (2 ^ d) → R,
      fftLayerAt d ω Z Y₀ k (Nat.le_of_lt_succ hk_lt) w ≠
        fftLayerAt d ω ∅ Y₀ k (Nat.le_of_lt_succ hk_lt) w) :
    fftIO d ω Z ≠ fftIO d ω ∅ ∧
      ∀ u : Fin (2 ^ d),
        (∃ Y : Fin (2 ^ d) → R, fftIO d ω Z Y u ≠ fftIO d ω ∅ Y u) ↔
          u ∈ fftInfluenceCone d k (Nat.le_of_lt_succ hk_lt) w := by
  have hk : k ≤ d := Nat.le_of_lt_succ hk_lt
  obtain ⟨hpropZ, hpropE, -, hoff⟩ := fftIO_active_site_props d ω hk_lt hsites
  obtain ⟨Y₀, hY₀⟩ := hex
  refine ⟨fun heq ↦ ?_, fun u ↦ ⟨?_, fun hu ↦ ⟨Y₀, ?_⟩⟩⟩
  · have huw := congrFun (congrFun heq Y₀) w; rw [hpropZ Y₀, hpropE Y₀] at huw
    exact (fftPropagate_ne_iff_mem_fftInfluenceCone d k hk ω (hoff Y₀) hY₀ w).mpr
      (self_mem_fftInfluenceCone d k hk w) huw
  · rintro ⟨Y, hY⟩; rw [hpropZ Y, hpropE Y] at hY
    by_cases hYw : fftLayerAt d ω Z Y k hk w = fftLayerAt d ω ∅ Y k hk w
    · refine absurd ?_ hY
      rw [show fftLayerAt d ω Z Y k hk = fftLayerAt d ω ∅ Y k hk from
        funext fun v ↦ if hvw : v = w then hvw ▸ hYw else hoff Y v hvw]
    · exact (fftPropagate_ne_iff_mem_fftInfluenceCone d k hk ω (hoff Y) hYw u).mp hY
  · rw [hpropZ Y₀, hpropE Y₀]
    exact (fftPropagate_ne_iff_mem_fftInfluenceCone d k hk ω (hoff Y₀) hY₀ u).mpr hu

/-- Single-intervention dichotomy for `fftCompCircuit d ω`: for any intervention plan `Z` of
cardinality at most `1`, either `fftIO d ω Z = fftIO d ω ∅` or there exist stage distance `k ≤ d`
and wire `w : Fin (2 ^ d)` such that `fftIO d ω Z ≠ fftIO d ω ∅` and the set of output wires
affected on some input `Y` is precisely `fftInfluenceCone d k hk w`. -/
theorem fftIO_single_intervention_dichotomy {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    (Z : InterventionPlan (fftGraph d) R) (hZ : Z.card ≤ 1) :
    fftIO d ω Z = fftIO d ω ∅ ∨
      ∃ (k : ℕ) (hk : k ≤ d) (w : Fin (2 ^ d)),
        fftIO d ω Z ≠ fftIO d ω ∅ ∧
          ∀ u : Fin (2 ^ d),
            (∃ Y : Fin (2 ^ d) → R, fftIO d ω Z Y u ≠ fftIO d ω ∅ Y u) ↔
              u ∈ fftInfluenceCone d k hk w := by
  rcases (by omega : Z.card = 0 ∨ Z.card = 1) with h0 | h1
  · exact Or.inl (fftIO_of_card_eq_zero d ω h0)
  · obtain ⟨⟨⟨k, hk_lt⟩, w⟩, t₀, hsites⟩ : ∃ v : FFTNode d, ∃ t₀ : ℕ, Z.sites = {(v, t₀)} := by
      rw [← InterventionPlan.sites_card] at h1
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1; exact ⟨p.1, p.2, hp⟩
    have hk : k ≤ d := Nat.le_of_lt_succ hk_lt
    by_cases ht : t₀ = d - k
    · subst ht
      by_cases hex : ∃ Y₀ : Fin (2 ^ d) → R,
          fftLayerAt d ω Z Y₀ k hk w ≠ fftLayerAt d ω ∅ Y₀ k hk w
      · exact Or.inr ⟨k, hk, w, fftIO_cone_of_single_active_site d ω hk_lt hsites hex⟩
      · left; push Not at hex
        obtain ⟨hpropZ, hpropE, -, hoff⟩ := fftIO_active_site_props d ω hk_lt hsites
        ext Y u; rw [hpropZ Y, hpropE Y, show fftLayerAt d ω Z Y k hk = fftLayerAt d ω ∅ Y k hk from
          funext fun v ↦ if hvw : v = w then hvw ▸ hex Y else hoff Y v hvw]
    · left; ext Y u
      have hpropZ : fftIO d ω Z Y = fftPropagate d ω d (le_refl d)
          (fftLayerAt d ω Z Y d (le_refl d)) := by
        refine fftIO_eq_fftPropagate_of_no_later_sites d ω Z Y d (le_refl d) fun j _ _ hmem ↦ ?_
        rw [hsites, Finset.mem_singleton] at hmem
        have : j = k := congrArg (fun p ↦ p.1.1.1) hmem
        have : d - j = t₀ := congrArg Prod.snd hmem; exact ht (by omega)
      have hpropE : fftIO d ω ∅ Y = fftPropagate d ω d (le_refl d)
          (fftLayerAt d ω ∅ Y d (le_refl d)) :=
        fftIO_eq_fftPropagate_of_no_later_sites d ω ∅ Y d (le_refl d) fun _ _ _ h ↦ by simp at h
      have htop : fftLayerAt d ω Z Y d (le_refl d) = fftLayerAt d ω ∅ Y d (le_refl d) := by
        ext v; refine fftLayerAt_eq_of_pre_eq_of_not_mem d ω Z Y (le_refl d) (by simp) ?_
        rw [Nat.sub_self, hsites, Finset.mem_singleton]; intro heq
        have : d = k := congrArg (fun p ↦ p.1.1.1) heq
        have : 0 = t₀ := congrArg Prod.snd heq; exact ht (by omega)
      rw [hpropZ, hpropE, htop]

/-!
### Target Family, Candidate Shift Interventions, and Unconditional Reverse Engineering
-/

/-- Target family $\mathcal{H} = \{\mathcal{F}_p\}_{p \subseteq \mathrm{Fin}(2^d)}$ for the
$2^d$-point FFT butterfly network, where $\mathcal{F}_p$ consists of all changed input-output maps
whose set of output wires differing from `fftIO d ω ∅` on at least one input vector is `p`. -/
def fftTargetFamily {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ) :
    TargetFamily (Finset (Fin (2 ^ d))) ((Fin (2 ^ d) → R) → Fin (2 ^ d) → R) :=
  fun p ↦ {io | io ≠ fftIO d ω ∅ ∧ ∀ u : Fin (2 ^ d), (∃ Y, io Y u ≠ fftIO d ω ∅ Y u) ↔ u ∈ p}

theorem fftTargetFamily_def {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    (p : Finset (Fin (2 ^ d))) :
    fftTargetFamily d ω p = {io | io ≠ fftIO d ω ∅ ∧
      ∀ u : Fin (2 ^ d), (∃ Y, io Y u ≠ fftIO d ω ∅ Y u) ↔ u ∈ p} := by rfl

/-- No zero-cardinality intervention plan achieves any target class in `fftTargetFamily d ω`. -/
theorem not_mem_fftTargetFamily_of_card_eq_zero {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    {Z : InterventionPlan (fftGraph d) R} (hZ : Z.card = 0) (p : Finset (Fin (2 ^ d))) :
    fftIO d ω Z ∉ fftTargetFamily d ω p :=
  fun hmem ↦ hmem.1 (fftIO_of_card_eq_zero d ω hZ)

/-- Single graph-local intervention (`card = 1`) at node `v : FFTNode d` at its active stage step
`d - v.1.1`, adding `1 : R` to the unmodified node transition `(fftCompCircuit d ω).nodeFun v`. -/
def fftShiftPlan {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ) (v : FFTNode d) :
    InterventionPlan (fftGraph d) R :=
  InterventionPlan.single (fftGraph d) v (d - v.1.1)
    (fun st inp ↦ (fftCompCircuit d ω).nodeFun v st inp + 1)
    (fun s₁ s₂ inp h ↦ congrArg (· + 1) ((fftCompCircuit d ω).locality v s₁ s₂ inp h))

@[simp, grind =] theorem card_fftShiftPlan {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    (v : FFTNode d) : (fftShiftPlan d ω v).card = 1 :=
  InterventionPlan.card_single _ _ _ _ _

/-- Over any nontrivial commutative ring `R`, the single additive-shift intervention
`fftShiftPlan d ω v` at node `v = (k, w)` achieves `fftTargetFamily d ω` for the subcube
`fftInfluenceCone d v.1.1 hk v.2`. -/
theorem fftIO_fftShiftPlan_mem_fftTargetFamily {R : Type*} [CommRing R] [Nontrivial R]
    (d : ℕ) (ω : Rˣ) (v : FFTNode d) :
    fftIO d ω (fftShiftPlan d ω v) ∈
      fftTargetFamily d ω (fftInfluenceCone d v.1.1 (Nat.le_of_lt_succ v.1.2) v.2) := by
  rcases v with ⟨⟨k, hk_lt⟩, w⟩
  have hk : k ≤ d := Nat.le_of_lt_succ hk_lt
  set Z := fftShiftPlan d ω (⟨k, hk_lt⟩, w)
  have hsites : Z.sites = {((⟨k, hk_lt⟩, w), d - k)} := by simp [Z, fftShiftPlan]
  obtain ⟨-, -, hpre, -⟩ := fftIO_active_site_props d ω hk_lt hsites
  refine fftIO_cone_of_single_active_site d ω hk_lt hsites ⟨0, ?_⟩
  have hmem : ((⟨k, Nat.lt_succ_of_le hk⟩, w), d - k) ∈ Z.sites := by simp [hsites]
  have hval : fftLayerAt d ω Z 0 k hk w = fftLayerAt d ω ∅ 0 k hk w + 1 := by
    simp only [fftLayerAt]
    rw [CompCircuit.stateAtIntervened_succ, CompCircuit.stateAtIntervened_succ, hpre 0,
      CompCircuit.stepIntervened_apply, CompCircuit.stepIntervened_apply,
      (fftCompCircuit d ω).effectiveNodeFun_of_mem Z hmem, CompCircuit.effectiveNodeFun_empty]
    simp only [Z, fftShiftPlan, InterventionPlan.replaceFun_single]
  intro heq; apply one_ne_zero (α := R)
  calc (1 : R) = (fftLayerAt d ω ∅ 0 k hk w + 1) - fftLayerAt d ω ∅ 0 k hk w := by ring
    _ = 0 := by rw [← hval, sub_eq_zero.mpr heq]

/-- Candidate $k$-step leftward ancestor node in the $2^d$-point FFT butterfly network for a
nonempty output subset `p`, stepping `k = min d (Nat.log 2 p.card)` stages left from the minimum
wire `p.min' hp` and aligning its lower `k` bits to `0`. -/
def fftCandidateNode (d : ℕ) (p : Finset (Fin (2 ^ d))) (hp : p.Nonempty) : FFTNode d :=
  let k := min d (Nat.log 2 p.card)
  let w₀ := p.min' hp
  have hlt : (w₀.1 / 2 ^ k) * 2 ^ k < 2 ^ d :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self w₀.1 (2 ^ k)) w₀.2
  (⟨k, Nat.lt_succ_of_le (Nat.min_le_left d _)⟩, ⟨(w₀.1 / 2 ^ k) * 2 ^ k, hlt⟩)

/-- Candidate single-node additive-shift intervention plan (`card = 1`) at
`fftCandidateNode d p hp` at active stage step `d - k`. -/
def fftCandidatePlan {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    (p : Finset (Fin (2 ^ d))) (hp : p.Nonempty) : InterventionPlan (fftGraph d) R :=
  fftShiftPlan d ω (fftCandidateNode d p hp)

@[simp, grind =] theorem card_fftCandidatePlan {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    (p : Finset (Fin (2 ^ d))) (hp : p.Nonempty) :
    (fftCandidatePlan d ω p hp).card = 1 := card_fftShiftPlan d ω _

private lemma fftInfluenceCone_fftCandidateNode_eq {R : Type*} [CommRing R] (d : ℕ) (ω : Rˣ)
    {p : Finset (Fin (2 ^ d))} {Z : InterventionPlan (fftGraph d) R}
    (hZ : Z.card ≤ 1) (hmem : fftIO d ω Z ∈ fftTargetFamily d ω p) :
    ∃ hp : p.Nonempty, p.card = 2 ^ Nat.log 2 p.card ∧
      fftInfluenceCone d (fftCandidateNode d p hp).1.1
        (Nat.le_of_lt_succ (fftCandidateNode d p hp).1.2) (fftCandidateNode d p hp).2 = p := by
  rcases fftIO_single_intervention_dichotomy d ω Z hZ with heq | ⟨k, hk, w, _, hcone⟩
  · exact absurd heq hmem.1
  · have hp_eq : p = fftInfluenceCone d k hk w :=
      Finset.ext fun u ↦ (hmem.2 u).symm.trans (hcone u)
    have hp_card : p.card = 2 ^ k := by rw [hp_eq, card_fftInfluenceCone]
    have hp : p.Nonempty := Finset.card_pos.mp (hp_card ▸ Nat.two_pow_pos k)
    have hlog : Nat.log 2 p.card = k := by rw [hp_card, Nat.log_pow (by decide : 1 < 2)]
    have hmin_k : min d (Nat.log 2 p.card) = k := by rw [hlog, Nat.min_eq_right hk]
    have hw0_div : (p.min' hp).1 / 2 ^ k = w.1 / 2 ^ k :=
      (mem_fftInfluenceCone_iff hk).mp (hp_eq ▸ Finset.min'_mem p hp)
    refine ⟨hp, by rw [hlog, hp_card], Eq.trans ?_ hp_eq.symm⟩
    have hfst : (fftCandidateNode d p hp).1.1 = k := by simp [fftCandidateNode, hmin_k]
    have hsnd : (fftCandidateNode d p hp).2.1 / 2 ^ (fftCandidateNode d p hp).1.1 = w.1 / 2 ^ k :=
      by simp only [fftCandidateNode, hmin_k]
         rw [Nat.mul_div_cancel _ (Nat.two_pow_pos k), hw0_div]
    ext u; rw [mem_fftInfluenceCone_iff, mem_fftInfluenceCone_iff, hfst]
    rw [hfst] at hsnd; rw [hsnd]

/-- Whenever a single-site intervention plan (`Z.card ≤ 1`) achieves `fftTargetFamily d ω p` over a
nontrivial commutative ring `R`, `p` is nonempty of power-of-two cardinality
`2 ^ Nat.log 2 p.card`, and `fftCandidatePlan d ω p hp` also achieves `fftTargetFamily d ω p`. -/
theorem exists_fftCandidatePlan_mem_of_card_le_one {R : Type*} [CommRing R] [Nontrivial R]
    (d : ℕ) (ω : Rˣ) {p : Finset (Fin (2 ^ d))} {Z : InterventionPlan (fftGraph d) R}
    (hZ : Z.card ≤ 1) (hmem : fftIO d ω Z ∈ fftTargetFamily d ω p) :
    ∃ hp : p.Nonempty, p.card = 2 ^ Nat.log 2 p.card ∧
      fftIO d ω (fftCandidatePlan d ω p hp) ∈ fftTargetFamily d ω p := by
  obtain ⟨hp, hpow, hcone⟩ := fftInfluenceCone_fftCandidateNode_eq d ω hZ hmem
  have hcand := fftIO_fftShiftPlan_mem_fftTargetFamily d ω (fftCandidateNode d p hp)
  exact ⟨hp, hpow, by rwa [hcone] at hcand⟩

/-- Encoded single constant-clamping intervention (`card = 1`) at node `v : FFTNode d` at its
active stage step `d - v.1.1`, clamping node `v`'s state to `1 : R`. -/
def fftConstOneEncodedPlan {R : Type*} [One R] [Encodable R] (d : ℕ) (v : FFTNode d) :
    EncodedPlan := EncodedPlan.singleConst v (d - v.1.1) (1 : R)

@[simp, grind =] theorem card_toInterventionPlan_fftConstOneEncodedPlan {R : Type*} [One R]
    [Encodable R] (d : ℕ) (v : FFTNode d) :
    (EncodedPlan.toInterventionPlan (fftGraph d) R
      (fftConstOneEncodedPlan (R := R) d v)).card = 1 :=
  EncodedPlan.card_toInterventionPlan_singleConst (fftGraph d) v (d - v.1.1) (1 : R)

/-- Over any nontrivial encodable commutative ring `R`, realizing
`fftConstOneEncodedPlan (R := R) d v` on `fftGraph d` achieves `fftTargetFamily d ω` for the
subcube `fftInfluenceCone d v.1.1 hk v.2`. -/
theorem fftIO_fftConstOneEncodedPlan_mem_fftTargetFamily {R : Type*} [CommRing R]
    [Nontrivial R] [Encodable R] (d : ℕ) (ω : Rˣ) (v : FFTNode d) :
    fftIO d ω (EncodedPlan.toInterventionPlan (fftGraph d) R
        (fftConstOneEncodedPlan (R := R) d v)) ∈
      fftTargetFamily d ω (fftInfluenceCone d v.1.1 (Nat.le_of_lt_succ v.1.2) v.2) := by
  rcases v with ⟨⟨k, hk_lt⟩, w⟩
  have hk : k ≤ d := Nat.le_of_lt_succ hk_lt
  set Z := EncodedPlan.toInterventionPlan (fftGraph d) R
    (fftConstOneEncodedPlan (R := R) d (⟨k, hk_lt⟩, w))
  have hsites : Z.sites = {((⟨k, hk_lt⟩, w), d - k)} :=
    EncodedPlan.sites_toInterventionPlan_singleConst (fftGraph d) (⟨k, hk_lt⟩, w) (d - k) (1 : R)
  refine fftIO_cone_of_single_active_site d ω hk_lt hsites ⟨0, ?_⟩
  have hmem : ((⟨k, Nat.lt_succ_of_le hk⟩, w), d - k) ∈ Z.sites := by simp [hsites]
  have hZ1 : fftLayerAt d ω Z 0 k hk w = 1 := by
    simp only [fftLayerAt]
    rw [CompCircuit.stateAtIntervened_succ, CompCircuit.stepIntervened_apply,
      (fftCompCircuit d ω).effectiveNodeFun_of_mem Z hmem]
    exact EncodedPlan.replaceFun_toInterventionPlan_singleConst (fftGraph d)
      (⟨k, hk_lt⟩, w) (d - k) (1 : R) _ _
  rw [hZ1, fftLayerAt_empty_zero d ω k hk w]; exact one_ne_zero

/-- Whenever a single-site intervention plan (`Z.card ≤ 1`) achieves `fftTargetFamily d ω p` over a
nontrivial encodable commutative ring `R`, `p` is nonempty of power-of-two size and realizing
`fftConstOneEncodedPlan (R := R) d (fftCandidateNode d p hp)` achieves `fftTargetFamily d ω p`. -/
theorem exists_fftConstOneEncodedPlan_mem_of_card_le_one {R : Type*} [CommRing R]
    [Nontrivial R] [Encodable R] (d : ℕ) (ω : Rˣ) {p : Finset (Fin (2 ^ d))}
    {Z : InterventionPlan (fftGraph d) R} (hZ : Z.card ≤ 1)
    (hmem : fftIO d ω Z ∈ fftTargetFamily d ω p) :
    ∃ hp : p.Nonempty, p.card = 2 ^ Nat.log 2 p.card ∧
      fftIO d ω (EncodedPlan.toInterventionPlan (fftGraph d) R
        (fftConstOneEncodedPlan (R := R) d (fftCandidateNode d p hp))) ∈
        fftTargetFamily d ω p := by
  obtain ⟨hp, hpow, hcone⟩ := fftInfluenceCone_fftCandidateNode_eq d ω hZ hmem
  have hcand := fftIO_fftConstOneEncodedPlan_mem_fftTargetFamily d ω (fftCandidateNode d p hp)
  exact ⟨hp, hpow, by rwa [hcone] at hcand⟩

/-!
### Universal `Nat.Partrec.Code` Summarization Machine and $O(2^d)$ Bit Bounds
-/

private def listNatMin : List ℕ → ℕ
  | [] => 0
  | x :: xs => xs.foldr min x

private lemma foldr_min_spec (x : ℕ) :
    ∀ xs : List ℕ, xs.foldr min x ∈ x :: xs ∧ ∀ z ∈ x :: xs, xs.foldr min x ≤ z
  | [] => ⟨List.mem_singleton.mpr rfl, fun z hz ↦ by simp [List.mem_singleton.mp hz]⟩
  | y :: ys => by
    obtain ⟨hmem, hle⟩ := foldr_min_spec x ys; simp only [List.foldr_cons]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · by_cases h : y ≤ ys.foldr min x
      · rw [Nat.min_eq_left h]; exact List.mem_cons_of_mem x List.mem_cons_self
      · rw [Nat.min_eq_right (by omega)]
        rcases List.mem_cons.mp hmem with hx | hm
        · rw [hx]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (List.mem_cons_of_mem y hm)
    · rcases List.mem_cons.mp hz with hzx | hz'
      · rw [hzx]; exact le_trans (Nat.min_le_right _ _) (hle x List.mem_cons_self)
      · rcases List.mem_cons.mp hz' with hzy | hm
        · rw [hzy]; exact Nat.min_le_left _ _
        · exact le_trans (Nat.min_le_right _ _) (hle z (List.mem_cons_of_mem x hm))

private lemma decode_fin_eq_some_imp {m v : ℕ} {x : Fin m}
    (h : Encodable.decode (α := Fin m) v = some x) : v = x.1 := by
  change (Option.bind (some v) fun a ↦ if hv : a < m then some ⟨a, hv⟩ else none).bind
    (some ∘ Fin.equivSubtype.symm) = some x at h
  dsimp only [Option.bind_eq_bind, Option.bind_some] at h
  split_ifs at h with hv
  · dsimp only [Option.bind_some, Function.comp_apply] at h; injection h with hx; subst hx; rfl
  · cases h

private lemma decode_list_nat_of_decode_list_fin {m : ℕ} (n : ℕ) :
    ∀ {L : List (Fin m)}, Encodable.decode (α := List (Fin m)) n = some L →
      Encodable.decode (α := List ℕ) n = some (L.map Fin.val) := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      intro L h; rw [Encodable.decode_list_zero] at h; injection h with h; subst h
      exact Encodable.decode_list_zero
    | succ v =>
      intro L h; rw [Encodable.decode_list_succ] at h
      cases hd1 : Encodable.decode (α := Fin m) v.unpair.1 with
      | none => rw [hd1] at h; cases h
      | some x =>
        cases hd2 : Encodable.decode (α := List (Fin m)) v.unpair.2 with
        | none => rw [hd1, hd2] at h; cases h
        | some tl =>
          rw [hd1, hd2] at h; injection h with h; subst h
          rw [Encodable.decode_list_succ, decode_fin_eq_some_imp hd1,
            ih v.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le v)) hd2]; rfl

private lemma exists_decode_list_nat_of_finset {m : ℕ} (p : Finset (Fin m)) :
    ∃ elems : List ℕ, Encodable.decode (α := List ℕ) (Encodable.encode p) = some elems ∧
      elems.length = p.card ∧ (elems ≠ [] ↔ p.Nonempty) ∧
      (∀ hp : p.Nonempty, listNatMin elems = (p.min' hp).1) := by
  have hmult : decodeMultiset (Encodable.encode p.val) = some p.val := Encodable.encodek p.val
  have henc : Encodable.encode p = Encodable.encode p.val := rfl
  unfold decodeMultiset at hmult
  cases hdecL : Encodable.decode (α := List (Fin m)) (Encodable.encode p.val) with
  | none => rw [hdecL] at hmult; cases hmult
  | some L =>
    rw [hdecL] at hmult; injection hmult with hLval
    refine ⟨L.map Fin.val, henc ▸ decode_list_nat_of_decode_list_fin _ hdecL, ?_, ?_, ?_⟩
    · rw [List.length_map, ← Multiset.coe_card, hLval, Finset.card_def]
    · rw [← List.length_pos_iff_ne_nil, List.length_map, ← Multiset.coe_card, hLval,
        ← Finset.card_def, Finset.card_pos]
    · intro hp
      have hmem_iff (u : Fin m) : u ∈ L ↔ u ∈ p := by
        change u ∈ (L : Multiset (Fin m)) ↔ u ∈ p.val; rw [hLval]
      cases hL : L with
      | nil => obtain ⟨u, hu⟩ := hp; exact absurd ((hmem_iff u).mpr hu) (by simp [hL])
      | cons u₀ us =>
        obtain ⟨hmem_min, hle_min⟩ := foldr_min_spec u₀.1 (us.map Fin.val)
        simp only [List.map_cons, listNatMin]
        refine Nat.le_antisymm (hle_min _ (List.mem_map_of_mem
          (hL ▸ (hmem_iff _).mpr (Finset.min'_mem p hp)))) ?_
        rw [← List.map_cons] at hmem_min
        rcases List.mem_map.mp hmem_min with ⟨u, hu, hval⟩
        exact hval ▸ Finset.min'_le p u ((hmem_iff u).mp (hL ▸ hu))

private lemma primrec_two_pow : Primrec (fun n : ℕ ↦ 2 ^ n) := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_double.comp Primrec.snd).to₂).of_eq fun n ↦ ?_
  dsimp only [id_eq]; induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']

private lemma primrec_natLog2 : Primrec (Nat.log 2) := by
  have hrel : PrimrecRel fun n k : ℕ ↦ 2 ^ k ≤ n :=
    PrimrecRel.comp Primrec.nat_le (primrec_two_pow.comp Primrec.snd) Primrec.fst
  refine (Primrec.nat_findGreatest Primrec.id hrel).of_eq fun n ↦ ?_
  dsimp only [id_eq]; rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine le_antisymm ?_ (Nat.le_findGreatest (Nat.log_le_self 2 n) (Nat.pow_log_le_self 2 hn))
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (Nat.findGreatest_spec
      (P := fun k ↦ 2 ^ k ≤ n) (Nat.zero_le n) (Nat.one_le_iff_ne_zero.mpr hn))

private lemma primrec_listNatMin : Primrec listNatMin := by
  have hfold : Primrec₂ fun (_ : List ℕ) (p : ℕ × List ℕ) ↦ p.2.foldr min p.1 :=
    (Primrec.list_foldr (f := fun q : List ℕ × (ℕ × List ℕ) ↦ q.2.2)
      (g := fun q : List ℕ × (ℕ × List ℕ) ↦ q.2.1)
      (h := fun (_ : List ℕ × (ℕ × List ℕ)) (r : ℕ × ℕ) ↦ min r.1 r.2)
      (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_min.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂
  exact (Primrec.list_casesOn Primrec.id (Primrec.const 0) hfold).of_eq fun xs ↦ by cases xs <;> rfl

private def fftCandPlanOf (adv : List Bool) (elems : List ℕ) : EncodedPlan :=
  let pr := decodeNatPairAdvice adv
  let k := min pr.1 (Nat.log 2 elems.length)
  [⟨Nat.pair k ((listNatMin elems / 2 ^ k) * 2 ^ k), pr.1 - k, Nat.Partrec.Code.const pr.2⟩]

private lemma primrec_fftCandPlanOf : Primrec₂ fftCandPlanOf := by
  have hpr := primrec_decodeNatPairAdvice.comp (Primrec.fst (α := List Bool) (β := List ℕ))
  have hdAdv := Primrec.fst.comp hpr
  have hk := Primrec.nat_min.comp hdAdv
    (primrec_natLog2.comp (Primrec.list_length.comp Primrec.snd))
  have h2k := primrec_two_pow.comp hk
  have hwA := Primrec.nat_mul.comp
    (Primrec.nat_div.comp (primrec_listNatMin.comp Primrec.snd) h2k) h2k
  have hsingle := primrec_encodedSingleInterventionEquiv_symm.comp
    (Primrec.pair (Primrec₂.natPair.comp hk hwA) (Primrec.pair (Primrec.nat_sub.comp hdAdv hk)
      (Nat.Partrec.Code.primrec_const.comp (Primrec.snd.comp hpr))))
  exact (Primrec.list_cons.comp hsingle (Primrec.const [])).to₂.of_eq fun _ _ ↦ by
    simp [fftCandPlanOf]

private def fftStepWithElems (inp : List Bool × ℕ × List Bool) (elems : List ℕ) :
    SummarizationStep :=
  if elems ≠ [] ∧ elems.length = 2 ^ Nat.log 2 elems.length then
    let candPlan := fftCandPlanOf inp.1 elems
    match inp.2.2 with
    | [] => .inr (candPlan, inp.2.1)
    | ans :: _ => .inl (if ans then some candPlan else none)
  else .inl none

/-- Universal single-step transition function for reverse-engineering radix-2 FFT butterfly
networks (independent of `d`, `R`, and `ω`): decodes `elems : List ℕ` from `pCode`, checks that
`elems` is nonempty of power-of-two length `2 ^ Nat.log 2 elems.length`, issues `1` oracle query on
the candidate clamping plan at the $k$-step leftward ancestor on `[]`, and halts with `some` or
`none` on `ans :: _`. -/
def fftStep (inp : List Bool × ℕ × List Bool) : SummarizationStep :=
  match Encodable.decode (α := List ℕ) inp.2.1 with
  | none => .inl none
  | some elems => fftStepWithElems inp elems

/-- The universal FFT summarization transition `fftStep` is total computable. -/
theorem computable_fftStep : Computable fftStep := by
  let Dom := (List Bool × ℕ × List Bool) × List ℕ
  have hfst := Primrec.fst (α := List Bool × ℕ × List Bool) (β := List ℕ)
  have hsnd := Primrec.snd (α := List Bool × ℕ × List Bool) (β := List ℕ)
  have hne : PrimrecPred fun x : Dom ↦ x.2 ≠ [] :=
    PrimrecPred.not (Primrec.eq.comp hsnd (Primrec.const []))
  have hlen := Primrec.list_length.comp hsnd
  have hpow : PrimrecPred fun x : Dom ↦ x.2.length = 2 ^ Nat.log 2 x.2.length :=
    Primrec.eq.comp hlen (primrec_two_pow.comp (primrec_natLog2.comp hlen))
  have hcand := primrec_fftCandPlanOf.comp (Primrec.fst.comp hfst) hsnd
  have hpCode := Primrec.fst.comp (Primrec.snd.comp hfst)
  have htr := Primrec.snd.comp (Primrec.snd.comp hfst)
  have hcons : Primrec₂ fun (x : Dom) (p : Bool × List Bool) ↦
      (Sum.inl (bif p.1 then some (fftCandPlanOf x.1.1 x.2) else none) : SummarizationStep) :=
    (Primrec.sumInl.comp (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.option_some.comp (hcand.comp Primrec.fst)) (Primrec.const none))).to₂
  have hmatch := Primrec.list_casesOn htr (Primrec.sumInr.comp (Primrec.pair hcand hpCode)) hcons
  have hwith : Primrec₂ fftStepWithElems :=
    (Primrec.ite (PrimrecPred.and hne hpow) hmatch (Primrec.const (.inl none))).to₂.of_eq
      fun inp elems ↦ by
        dsimp only [fftStepWithElems]; split_ifs with hc
        · cases inp.2.2 with | nil => rfl | cons b _ => cases b <;> rfl
        · rfl
  exact ((Primrec.option_casesOn (Primrec.decode.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.const (.inl none)) hwith).of_eq fun inp ↦ by
      dsimp only [fftStep]; cases Encodable.decode (α := List ℕ) inp.2.1 <;> rfl).to_comp

/-- Encoded $1$-query `Nat.Partrec.Code` summarization machine for the $2^d$-point radix-2 FFT
butterfly network over `R`, combining the universal program `codeOfComputableStep` of
`computable_fftStep` with self-delimiting binary advice `(d, encode (1 : R))`. -/
noncomputable def fftSummarization (R : Type*) [One R] [Encodable R] (d : ℕ) :
    SummarizationMachine :=
  ⟨SummarizationMachine.codeOfComputableStep computable_fftStep,
    encodeNatPairAdvice d (Encodable.encode (1 : R))⟩

/-- Explicit upper bound on the binary description length `(fftSummarization R d).bitLength`. -/
noncomputable def fftBitBound (R : Type*) [One R] [Encodable R] (d : ℕ) : ℕ :=
  (fftSummarization R 0).bitLength + 2 * d

/-- The description length `(fftSummarization R d).bitLength` is bounded by `fftBitBound R d`. -/
theorem bitLength_fftSummarization_le_fftBitBound (R : Type*) [One R] [Encodable R] (d : ℕ) :
    (fftSummarization R d).bitLength ≤ fftBitBound R d := by
  have hclog : Nat.clog 2 (d + 1) ≤ d :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  simp only [fftBitBound, fftSummarization, SummarizationMachine.bitLength_eq,
    length_encodeNatPairAdvice, show Nat.clog 2 (0 + 1) = 0 by simp]; omega

/-- Asymptotic $M = O(2^d) = O(N)$ description-length bound for `fftSummarization R d`. -/
theorem fftBitBound_le_linear_two_pow (R : Type*) [One R] [Encodable R] :
    ∃ C : ℕ, ∀ d : ℕ, (fftSummarization R d).bitLength ≤ C * 2 ^ d := by
  refine ⟨(fftSummarization R 0).bitLength + 2, fun d ↦ ?_⟩
  have hle := bitLength_fftSummarization_le_fftBitBound R d
  have hmul1 := Nat.mul_le_mul_left (fftSummarization R 0).bitLength (Nat.two_pow_pos d)
  have hmul2 := Nat.mul_le_mul_left 2 (Nat.le_of_lt (Nat.lt_two_pow_self (n := d)))
  dsimp only [fftBitBound] at hle; rw [add_mul]; omega

/-- Over any nontrivial encodable commutative ring `R` with unit twiddle `ω : Rˣ` and any bit
budget `M` with `(fftSummarization R d).bitLength ≤ M`, `fftSummarization R d`
$(\mathcal{H}, 1, M, 1)$-reverse engineers the $2^d$-point radix-2 FFT butterfly circuit
`fftCompCircuit d ω` with respect to `trueInterventionOracle (fftIO d ω) (fftTargetFamily d ω)`. -/
theorem isReverseEngineered_fft {R : Type*} [CommRing R] [Nontrivial R] [Encodable R]
    (d : ℕ) {M : ℕ} (hM : (fftSummarization R d).bitLength ≤ M) (ω : Rˣ) :
    IsReverseEngineered (fftIO d ω) (fftTargetFamily d ω) 1 M 1
      (trueInterventionOracle (fftIO d ω) (fftTargetFamily d ω)) (fftSummarization R d) := by
  set oracle := trueInterventionOracle (fftIO d ω) (fftTargetFamily d ω)
  set adv := encodeNatPairAdvice d (Encodable.encode (1 : R))
  rw [isReverseEngineered_iff, isMinimalReverseEngineered_iff]; refine ⟨hM, fun p ↦ ?_⟩
  obtain ⟨elems, hdec, hlen, hne_iff, hmin_eq⟩ := exists_decode_list_nat_of_finset p
  by_cases hcond : elems ≠ [] ∧ elems.length = 2 ^ Nat.log 2 elems.length
  · have hp : p.Nonempty := hne_iff.mp hcond.1
    set qPlan := fftConstOneEncodedPlan (R := R) d (fftCandidateNode d p hp)
    set Zcand := EncodedPlan.toInterventionPlan (fftGraph d) R qPlan
    have hcand_eq : fftCandPlanOf adv elems = qPlan := by
      dsimp only [fftCandPlanOf, adv, qPlan, fftConstOneEncodedPlan, fftCandidateNode]
      rw [decodeNatPairAdvice_encodeNatPairAdvice, hlen, hmin_eq hp]; rfl
    have hq : fftStep (adv, Encodable.encode p, []) = .inr (qPlan, Encodable.encode p) := by
      unfold fftStep; dsimp only; rw [hdec]
      dsimp only [fftStepWithElems]; rw [ite_eq_left hcond, hcand_eq]
    have hans (b : Bool) :
        fftStep (adv, Encodable.encode p, [b]) = .inl (if b then some qPlan else none) := by
      unfold fftStep; dsimp only; rw [hdec]
      dsimp only [fftStepWithElems]; rw [ite_eq_left hcond, hcand_eq]
    have heval := SummarizationMachine.evalWithOracle_one_query_of_computableStep
      (fftGraph d) oracle computable_fftStep adv p p qPlan _ hq (hans (oracle Zcand p))
    refine ⟨?_, fun hno ↦ ?_⟩
    · rintro ⟨Z, -, hZcard, hZmem⟩
      obtain ⟨hp', _, hcand_mem⟩ :=
        exists_fftConstOneEncodedPlan_mem_of_card_le_one d ω hZcard hZmem
      have hZc : fftIO d ω Zcand ∈ fftTargetFamily d ω p := by
        simpa [Zcand, qPlan, Subsingleton.elim hp' hp] using hcand_mem
      have hor : oracle Zcand p = true := (trueInterventionOracle_eq_true_iff _ _ _ _).mpr hZc
      refine ⟨Zcand, by simpa [fftSummarization, adv, Zcand, hor] using heval,
        by simp [Zcand, qPlan], ?_⟩
      rw [isMinimalEncodedInterventionFor_iff]
      refine ⟨isEncodedInterventionPlan_toInterventionPlan _ _, hZc, fun Z' _ hZ' ↦ ?_⟩
      have hne0 : Z'.card ≠ 0 := fun h0 ↦ not_mem_fftTargetFamily_of_card_eq_zero d ω h0 p hZ'
      have hc1 : Zcand.card = 1 := by simp [Zcand, qPlan]
      omega
    · have hor : oracle Zcand p = false := Bool.eq_false_iff.mpr fun htrue ↦
        hno ⟨Zcand, isEncodedInterventionPlan_toInterventionPlan _ _, by simp [Zcand, qPlan],
          (trueInterventionOracle_eq_true_iff _ _ _ _).mp htrue⟩
      simpa [fftSummarization, adv, Zcand, hor] using heval
  · have hhalt : fftStep (adv, Encodable.encode p, []) = .inl none := by
      unfold fftStep; dsimp only; rw [hdec]; dsimp only [fftStepWithElems]; rw [ite_eq_right hcond]
    have heval := SummarizationMachine.evalWithOracle_one_halt_of_computableStep
      (fftGraph d) oracle computable_fftStep adv p none hhalt
    refine ⟨fun ⟨Z, _, hZcard, hZmem⟩ ↦ ?_, fun _ ↦ by simpa [fftSummarization, adv] using heval⟩
    obtain ⟨hp, hpow, -⟩ := fftInfluenceCone_fftCandidateNode_eq d ω hZcard hZmem
    exact absurd ⟨hne_iff.mpr hp, hlen.symm ▸ hpow⟩ hcond

/-!
### Finite-Field Instantiations over `ZMod 5` (`d = 2`) and `ZMod 17` (`d = 3`)
-/

/-- Scoped `Encodable (ZMod n)` instance inheriting from `ℤ` (`n = 0`) and `Fin (n + 1)`. -/
scoped instance instEncodableZMod (n : ℕ) : Encodable (ZMod n) :=
  match n with
  | 0 => inferInstanceAs (Encodable ℤ)
  | m + 1 => inferInstanceAs (Encodable (Fin (m + 1)))

/-- Primitive fourth root of unity $2 \in (\mathbb{Z}/5\mathbb{Z})^\times$ ($2^2 = 4 = -1$) for
4-point (`d = 2`) finite-field FFT butterfly networks. -/
def zmod5PrimitiveFourthRoot : (ZMod 5)ˣ := Units.mkOfMulEqOne (2 : ZMod 5) (3 : ZMod 5) (by decide)

@[simp, grind =] theorem val_zmod5PrimitiveFourthRoot :
    (zmod5PrimitiveFourthRoot : ZMod 5) = 2 := by rfl

/-- Over `ZMod 5` with `ω = zmod5PrimitiveFourthRoot` (`ω = 2`), the unmodified 2-stage butterfly
circuit `fftCompCircuit 2 zmod5PrimitiveFourthRoot` computes the exact 4-point finite-field DFT at
bit-reversed output frequency `fftBitRev 2 u.1`. -/
theorem fftIO_two_zmod5_empty_eq_dft (Y : Fin 4 → ZMod 5) (u : Fin 4) :
    fftIO 2 zmod5PrimitiveFourthRoot ∅ Y u =
      ∑ j : Fin 4, (2 : ZMod 5) ^ (fftBitRev 2 u.1 * j.1) * Y j :=
  fftIO_two_empty_eq_dft zmod5PrimitiveFourthRoot (by decide) Y u

/-- Primitive eighth root of unity $2 \in (\mathbb{Z}/17\mathbb{Z})^\times$
($2^4 = 16 \equiv -1 \pmod{17}$) for 8-point (`d = 3`) finite-field FFT butterfly networks. -/
def zmod17PrimitiveEighthRoot : (ZMod 17)ˣ :=
  Units.mkOfMulEqOne (2 : ZMod 17) (9 : ZMod 17) (by decide)

@[simp, grind =] theorem val_zmod17PrimitiveEighthRoot :
    (zmod17PrimitiveEighthRoot : ZMod 17) = 2 := by rfl

/-- Over `ZMod 17` with `ω = zmod17PrimitiveEighthRoot` (`ω = 2`, $2^4 = -1$), the unmodified
3-stage butterfly circuit `fftCompCircuit 3 zmod17PrimitiveEighthRoot` computes the exact 8-point
finite-field DFT at 3-bit-reversed output frequency `fftBitRev 3 u.1`. -/
theorem fftIO_three_zmod17_eq_dft (Y : Fin 8 → ZMod 17) (u : Fin 8) :
    fftIO 3 zmod17PrimitiveEighthRoot ∅ Y u =
      ∑ j : Fin 8, (2 : ZMod 17) ^ (fftBitRev 3 u.1 * j.1) * Y j :=
  fftIO_empty_eq_dft (by decide : 1 ≤ 3) zmod17PrimitiveEighthRoot (by decide) Y u

/-- Over `ZMod 5` (`d = 2`), the output subset `{2, 3}` is an authentic $2^1$-subcube forward
influence cone, so `(fftSummarization (ZMod 5) 2).evalWithOracle` with `Q = 1` halts and outputs a
minimal single-node intervention plan achieving `{2, 3}`. -/
theorem fftSummarization_zmod5_solvable_subcube :
    ∃ Z : InterventionPlan (fftGraph 2) (ZMod 5),
      (fftSummarization (ZMod 5) 2).evalWithOracle (fftGraph 2)
        (trueInterventionOracle (fftIO 2 zmod5PrimitiveFourthRoot)
          (fftTargetFamily 2 zmod5PrimitiveFourthRoot))
        1 ({2, 3} : Finset (Fin 4)) = Part.some (some Z) ∧ Z.card = 1 ∧
      IsMinimalInterventionFor (fftIO 2 zmod5PrimitiveFourthRoot)
        (fftTargetFamily 2 zmod5PrimitiveFourthRoot ({2, 3} : Finset (Fin 4))) Z := by
  have : Fact (1 < 5) := ⟨by decide⟩
  have hcone : ({2, 3} : Finset (Fin 4)) = fftInfluenceCone 2 1 (by decide) 2 := by decide
  let qPlan := fftConstOneEncodedPlan (R := ZMod 5) 2 (⟨1, by decide⟩, 2)
  let Z₀ := EncodedPlan.toInterventionPlan (fftGraph 2) (ZMod 5) qPlan
  have hmem : fftIO 2 zmod5PrimitiveFourthRoot Z₀ ∈
      fftTargetFamily 2 zmod5PrimitiveFourthRoot ({2, 3} : Finset (Fin 4)) := by
    rw [hcone]
    exact fftIO_fftConstOneEncodedPlan_mem_fftTargetFamily 2 zmod5PrimitiveFourthRoot
      (⟨1, by decide⟩, 2)
  have hRE := isReverseEngineered_fft (R := ZMod 5) 2
    (bitLength_fftSummarization_le_fftBitBound (ZMod 5) 2) zmod5PrimitiveFourthRoot
  rw [isReverseEngineered_iff, isMinimalReverseEngineered_iff] at hRE
  obtain ⟨Z, hrun, hle, hmin⟩ := (hRE.2 ({2, 3} : Finset (Fin 4))).1
    ⟨Z₀, isEncodedInterventionPlan_toInterventionPlan _ _, by simp [Z₀, qPlan], hmem⟩
  have hZmem : fftIO 2 zmod5PrimitiveFourthRoot Z ∈
      fftTargetFamily 2 zmod5PrimitiveFourthRoot ({2, 3} : Finset (Fin 4)) :=
    ((isMinimalEncodedInterventionFor_iff _ _ _).mp hmin).2.1
  have hne0 : Z.card ≠ 0 := fun h0 ↦ not_mem_fftTargetFamily_of_card_eq_zero
    2 zmod5PrimitiveFourthRoot h0 _ hZmem
  have hcard1 : Z.card = 1 := by omega
  refine ⟨Z, hrun, hcard1, (isMinimalInterventionFor_iff _ _ _).mpr ⟨hZmem, fun Z' hZ' ↦ ?_⟩⟩
  have hne0' : Z'.card ≠ 0 := fun h0 ↦ not_mem_fftTargetFamily_of_card_eq_zero
    2 zmod5PrimitiveFourthRoot h0 _ hZ'
  omega

/-- Over `ZMod 5` (`d = 2`), the output subset `{1, 2}` has power-of-two size `2 ^ 1 = 2`, yet no
single-site intervention can affect `{1, 2}` without affecting `0` or `3`; thus
`fftSummarization (ZMod 5) 2` queries the oracle once on `{1, 2}` and halts with `Part.some none`.
-/
theorem fftSummarization_zmod5_unsolvable_nonSubcube :
    (¬ ∃ Z : InterventionPlan (fftGraph 2) (ZMod 5), Z.card ≤ 1 ∧
        fftIO 2 zmod5PrimitiveFourthRoot Z ∈
          fftTargetFamily 2 zmod5PrimitiveFourthRoot ({1, 2} : Finset (Fin 4))) ∧
    (∃ qPlan : EncodedPlan, fftStep ((fftSummarization (ZMod 5) 2).advice,
        Encodable.encode ({1, 2} : Finset (Fin 4)), []) =
      .inr (qPlan, Encodable.encode ({1, 2} : Finset (Fin 4)))) ∧
    (fftSummarization (ZMod 5) 2).evalWithOracle (fftGraph 2)
      (trueInterventionOracle (fftIO 2 zmod5PrimitiveFourthRoot)
        (fftTargetFamily 2 zmod5PrimitiveFourthRoot))
      1 ({1, 2} : Finset (Fin 4)) = Part.some none := by
  have : Fact (1 < 5) := ⟨by decide⟩
  have hno : ¬ ∃ Z : InterventionPlan (fftGraph 2) (ZMod 5),
      Z.card ≤ 1 ∧ fftIO 2 zmod5PrimitiveFourthRoot Z ∈
        fftTargetFamily 2 zmod5PrimitiveFourthRoot ({1, 2} : Finset (Fin 4)) := by
    rintro ⟨Z, hZcard, hZmem⟩
    rcases fftIO_single_intervention_dichotomy 2 zmod5PrimitiveFourthRoot Z hZcard with
      heq | ⟨k, hk, w, _, hcone⟩
    · exact hZmem.1 heq
    · have hp_eq : ({1, 2} : Finset (Fin 4)) = fftInfluenceCone 2 k hk w :=
        Finset.ext fun u ↦ (hZmem.2 u).symm.trans (hcone u)
      have hcard : 2 = 2 ^ k := by
        calc 2 = ({1, 2} : Finset (Fin 4)).card := by decide
          _ = 2 ^ k := by rw [hp_eq, card_fftInfluenceCone]
      have hk1 : k = 1 := by
        rcases k with _ | _ | _ | k
        · exact absurd hcard (by decide)
        · rfl
        · exact absurd hcard (by decide)
        · omega
      subst hk1
      have h1 : (1 : ℕ) / 2 = w.1 / 2 :=
        (mem_fftInfluenceCone_iff hk).mp (by rw [← hp_eq]; decide : (1 : Fin 4) ∈ _)
      have h2 : (2 : ℕ) / 2 = w.1 / 2 :=
        (mem_fftInfluenceCone_iff hk).mp (by rw [← hp_eq]; decide : (2 : Fin 4) ∈ _)
      omega
  have hRE := isReverseEngineered_fft (R := ZMod 5) 2
    (bitLength_fftSummarization_le_fftBitBound (ZMod 5) 2) zmod5PrimitiveFourthRoot
  rw [isReverseEngineered_iff, isMinimalReverseEngineered_iff] at hRE
  refine ⟨hno, ?_, (hRE.2 ({1, 2} : Finset (Fin 4))).2 (fun ⟨Z, _, hZ⟩ ↦ hno ⟨Z, hZ⟩)⟩
  obtain ⟨elems, hdec, hlen, hne_iff, _⟩ :=
    exists_decode_list_nat_of_finset ({1, 2} : Finset (Fin 4))
  have hc : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
  have hcond : elems ≠ [] ∧ elems.length = 2 ^ Nat.log 2 elems.length :=
    ⟨hne_iff.mpr ⟨1, by decide⟩, by rw [hlen, hc, Nat.log_pow (by decide : 1 < 2) 1]; rfl⟩
  refine ⟨fftCandPlanOf (fftSummarization (ZMod 5) 2).advice elems, ?_⟩
  unfold fftStep; dsimp only; rw [hdec]; dsimp only [fftStepWithElems]; rw [ite_eq_left hcond]

end Papers.arxiv_2110_00889
