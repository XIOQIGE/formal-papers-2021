module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Chao Yang, "Low Rank
   Approximation in Simulations of Quantum Algorithms", arXiv:2104.11396 (v1),
   https://arxiv.org/abs/2104.11396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11396.QFT

import PaperLib.Computability.QuantumQuery.PhaseEstimation
import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Phase Estimation and Low-Rank Intermediate State Approximation

This module formalizes Section 5.2 (`qft.tex`) and Appendix A (`appendix.tex`) of
`arXiv:2104.11396v1` under standard Lean axioms:

1. Two-register phase estimation pre-QFT circuit (`twoRegProduct`, `controlledSecondRegOp`,
   `qpePreQftStep`, `qpeFirstRegPreQFT`, `qpeInputState`), showing that for an eigenvector
   $U|\psi\rangle = e^{2\pi i\theta}|\psi\rangle$, all $2n$ first-register pre-$\mathrm{QFT}^{-1}$
   intermediate states are normalized pure rank-$1$ product states culminating in `qpeInputState`.
2. Phase-estimation output state (`qpeOutputState`), both DFT/inverse-DFT sign correspondences,
   and exact rank-$1$ intermediate simulation across all QFT / $\mathrm{QFT}^{-1}$ layers when
   $2^n\theta$ is an integer grid point.
3. Shifted modular amplitudes (`qpeShiftedAmplitude`), their closed-form geometric-sum ratio, and
   the strict Cleve et al. tail bound `< 1/(2k - 1)` (`sum_qpeShiftedAmplitude_tail_lt`); the
   central-window low-rank approximation Theorem A.1 is proved in `PhaseEstimationApprox.lean`.

## Main declarations

- `Papers.arxiv_2104_11396.twoRegProduct`, `Papers.arxiv_2104_11396.controlledSecondRegOp`,
  `Papers.arxiv_2104_11396.qpePreQftStep`, `Papers.arxiv_2104_11396.qpeFirstRegPreQFT`,
  `Papers.arxiv_2104_11396.qpeInputState`.
- `Papers.arxiv_2104_11396.qpeOutputState`, `Papers.arxiv_2104_11396.qpeOutputState_eq_sum_ket`,
  `Papers.arxiv_2104_11396.qpeOutputState_eq_ket_of_mul_eq`,
  `Papers.arxiv_2104_11396.cpRank_invQftCircuit_qpe_exact_eq_one`.
- `Papers.arxiv_2104_11396.qpeShiftedAmplitude`,
  `Papers.arxiv_2104_11396.qpeShiftedAmplitude_eq_div`,
  `Papers.arxiv_2104_11396.sum_qpeShiftedAmplitude_tail_lt`.

## Source correspondence

- `qft.tex` (`\label{fig:phase_circuit}`, eqs.
  `\label{eq:qftinv_input}`): `twoRegProduct`,
  `controlledSecondRegOp`, `qpePreQftStep`, `qpeFirstRegPreQFT`, `qpeInputState`,
  `qpeOutputState`, `qpeOutputState_eq_sum_ket`, `invQft_qpeInputState_eq_sum_ket`,
  `qpeOutputState_eq_ket_of_mul_eq`, `cpRank_invQftCircuit_qpe_exact_neg_eq_one`,
  `cpRank_invQftCircuit_qpe_exact_eq_one`.
- `appendix.tex` (`\label{appendix:phase}`, eqs.
  `\label{eq:phaseout-rewrite}`): `controlledSecondRegOp_twoRegProduct`,
  `cpRank_qpeFirstRegPreQFT_eq_one`, `nearestPhaseInt`, `qpeShiftedAmplitude`,
  `qpeShiftedAmplitude_eq_div`, `sum_qpeShiftedAmplitude_tail_lt`.

## Formalization Notes

In `qft.tex`, eq. `\label{dftmat}` defines $F^{(N)}$ with kernel $\omega_N = e^{-2\pi i/N}$, under
which eq. `\label{eq:phaseout}` equals $F^{(2^n)}$ applied to eq. `\label{eq:qftinv_input}` (or
equivalently $(F^{(2^n)})^{\mathrm{H}}$ applied to eq. `\label{eq:qftinv_input}` at $-\theta$, and
complex-conjugate to $(F^{(2^n)})^{\mathrm{H}}$ at $+\theta$ modulo bit negation). Both sign
conventions are formalized explicitly (`qpeOutputState_eq_sum_ket`,
`invQft_qpeInputState_eq_sum_ket`, and `exists_lowRank_qpe_intermediate_approx`).
-/

public section

namespace Papers.arxiv_2104_11396

open QuantumInformation
open scoped InnerProductSpace Matrix TensorProduct

/-! ### 1. Two-register phase estimation circuit and pre-QFT rank-1 evolution -/

/-- Tensor product $\varphi \otimes \psi \in \mathrm{QubitSpace}(n + m)$ of an $n$-qubit first
register $\varphi$ and an $m$-qubit second register $\psi$. -/
noncomputable def twoRegProduct {n m : ℕ} (φ : QubitSpace n) (ψ : QubitSpace m) :
    QubitSpace (n + m) :=
  WithLp.toLp 2 fun z ↦
    φ.ofLp (fun i ↦ z (Fin.castAdd m i)) * ψ.ofLp (fun j ↦ z (Fin.natAdd n j))

theorem twoRegProduct_def {n m : ℕ} (φ : QubitSpace n) (ψ : QubitSpace m) :
    twoRegProduct φ ψ = WithLp.toLp 2 fun z ↦
      φ.ofLp (fun i ↦ z (Fin.castAdd m i)) * ψ.ofLp (fun j ↦ z (Fin.natAdd n j)) := by
  rw [twoRegProduct]

@[simp, grind =] theorem twoRegProduct_apply {n m : ℕ} (φ : QubitSpace n) (ψ : QubitSpace m)
    (z : Fin (n + m) → Bool) :
    (twoRegProduct φ ψ).ofLp z =
      φ.ofLp (fun i ↦ z (Fin.castAdd m i)) * ψ.ofLp (fun j ↦ z (Fin.natAdd n j)) := by
  rw [twoRegProduct, WithLp.ofLp_toLp]

private lemma twoRegProduct_add_left {n m : ℕ} (φ₁ φ₂ : QubitSpace n) (ψ : QubitSpace m) :
    twoRegProduct (φ₁ + φ₂) ψ = twoRegProduct φ₁ ψ + twoRegProduct φ₂ ψ := by
  ext z; simp [add_mul]

private lemma twoRegProduct_smul_right {n m : ℕ} (c : ℂ) (φ : QubitSpace n) (ψ : QubitSpace m) :
    twoRegProduct φ (c • ψ) = twoRegProduct (c • φ) ψ := by
  ext z; simp; ring

/-- Applying a single-qubit gate on wire `Fin.castAdd m i` of the first register acts solely on
the first tensor factor of `twoRegProduct φ ψ`. -/
theorem singleQubitGate_castAdd_twoRegProduct {n m : ℕ} (i : Fin n) (G : Matrix Bool Bool ℂ)
    (φ : QubitSpace n) (ψ : QubitSpace m) :
    singleQubitGate (Fin.castAdd m i) G (twoRegProduct φ ψ) =
      twoRegProduct (singleQubitGate i G φ) ψ := by
  ext z; simp only [singleQubitGate_apply, twoRegProduct_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : (fun i' ↦ Function.update z (Fin.castAdd m i) b (Fin.castAdd m i')) =
      Function.update (fun i' ↦ z (Fin.castAdd m i')) i b := by
    ext i'; by_cases h : i' = i
    · subst h; simp
    · simp [h]
  have h2 : (fun j ↦ Function.update z (Fin.castAdd m i) b (Fin.natAdd n j)) =
      fun j ↦ z (Fin.natAdd n j) := by
    ext j; refine Function.update_of_ne (fun (h : Fin.natAdd n j = Fin.castAdd m i) ↦ ?_) b z
    have hval : n + j.1 = i.1 := congr_arg Fin.val h
    have := i.2; omega
  rw [h1, h2, mul_assoc]

/-- Controlled operator on `QubitSpace (n + m)` applying a linear operator $V$ to the $m$-qubit
second register conditioned on wire $i$ of the $n$-qubit first register being `true`. -/
noncomputable def controlledSecondRegOp {n m : ℕ} (i : Fin n)
    (V : QubitSpace m →ₗ[ℂ] QubitSpace m) : QubitSpace (n + m) →ₗ[ℂ] QubitSpace (n + m) where
  toFun Φ := WithLp.toLp 2 fun z ↦
    if z (Fin.castAdd m i) then
      (V (WithLp.toLp 2 fun y ↦ Φ.ofLp (Fin.addCases (fun i' ↦ z (Fin.castAdd m i')) y))).ofLp
        (fun j ↦ z (Fin.natAdd n j))
    else Φ.ofLp z
  map_add' Φ₁ Φ₂ := by
    ext z; simp only [PiLp.add_apply]
    split_ifs
    · have hadd : (WithLp.toLp 2 fun y ↦
          Φ₁.ofLp (Fin.addCases (fun i' ↦ z (Fin.castAdd m i')) y) +
            Φ₂.ofLp (Fin.addCases (fun i' ↦ z (Fin.castAdd m i')) y)) =
          (WithLp.toLp 2 fun y ↦
            Φ₁.ofLp (Fin.addCases (fun i' ↦ z (Fin.castAdd m i')) y)) +
          (WithLp.toLp 2 fun y ↦
            Φ₂.ofLp (Fin.addCases (fun i' ↦ z (Fin.castAdd m i')) y)) := by
        ext y; rfl
      rw [hadd, map_add, PiLp.add_apply]
    · rfl
  map_smul' c Φ := by
    ext z; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · have hsmul : (WithLp.toLp 2 fun y ↦
          c * Φ.ofLp (Fin.addCases (fun i' ↦ z (Fin.castAdd m i')) y)) =
          c • WithLp.toLp 2 fun y ↦
            Φ.ofLp (Fin.addCases (fun i' ↦ z (Fin.castAdd m i')) y) := by
        ext y; rfl
      rw [hsmul, map_smul, PiLp.smul_apply, smul_eq_mul]
    · rfl

/-- Projector decomposition $(E_0^{(i)} \varphi) \otimes \psi + (E_1^{(i)} \varphi) \otimes V\psi$
of `controlledSecondRegOp` on a product state $\varphi \otimes \psi$. -/
theorem controlledSecondRegOp_twoRegProduct {n m : ℕ} (i : Fin n)
    (V : QubitSpace m →ₗ[ℂ] QubitSpace m) (φ : QubitSpace n) (ψ : QubitSpace m) :
    controlledSecondRegOp i V (twoRegProduct φ ψ) =
      twoRegProduct (singleQubitGate i projZeroMat φ) ψ +
        twoRegProduct (singleQubitGate i projOneMat φ) (V ψ) := by
  ext z
  have hslice : (WithLp.toLp 2 fun y ↦
      (twoRegProduct φ ψ).ofLp (Fin.addCases (fun i' ↦ z (Fin.castAdd m i')) y)) =
      φ.ofLp (fun i' ↦ z (Fin.castAdd m i')) • ψ := by
    ext y; simp [twoRegProduct_apply]
  change (if z (Fin.castAdd m i) then
      (V (WithLp.toLp 2 fun y ↦
        (twoRegProduct φ ψ).ofLp (Fin.addCases (fun i' ↦ z (Fin.castAdd m i')) y))).ofLp
        (fun j ↦ z (Fin.natAdd n j))
    else (twoRegProduct φ ψ).ofLp z) =
      (twoRegProduct (singleQubitGate i projZeroMat φ) ψ +
        twoRegProduct (singleQubitGate i projOneMat φ) (V ψ)).ofLp z
  rw [hslice, map_smul]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, twoRegProduct_apply,
    singleQubitGate_apply, projBitMat_apply, Fintype.sum_bool]
  cases hz : z (Fin.castAdd m i)
  · have hup : Function.update (fun i' ↦ z (Fin.castAdd m i')) i false =
        fun i' ↦ z (Fin.castAdd m i') := by
      ext i'; by_cases h : i' = i <;> simp [h, hz]
    simp [hup]
  · have hup : Function.update (fun i' ↦ z (Fin.castAdd m i')) i true =
        fun i' ↦ z (Fin.castAdd m i') := by
      ext i'; by_cases h : i' = i <;> simp [h, hz]
    simp [hup]

private lemma linearMap_pow_eigenvec {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (U : M →ₗ[ℂ] M) {ψ : M} {μ : ℂ} (hU : U ψ = μ • ψ) (p : ℕ) :
    (U ^ p) ψ = (μ ^ p) • ψ := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hU, smul_smul, pow_succ]

/-- Phase kickback of `controlledSecondRegOp` onto a pure first-register state when $\psi$ is an
eigenvector $V\psi = \mu\psi$. -/
theorem controlledSecondRegOp_twoRegProduct_pure_of_smul {n m : ℕ} (i : Fin n)
    {V : QubitSpace m →ₗ[ℂ] QubitSpace m} {ψ : QubitSpace m} {μ : ℂ} (hV : V ψ = μ • ψ)
    (a : Fin n → Bool → ℂ) :
    controlledSecondRegOp i V (twoRegProduct (pureQubitState a) ψ) =
      twoRegProduct (pureQubitState (Function.update a i
        (fun b ↦ (if b then μ else 1) * a i b))) ψ := by
  rw [controlledSecondRegOp_twoRegProduct, hV, twoRegProduct_smul_right, ← twoRegProduct_add_left]
  refine congr_arg (fun φ ↦ twoRegProduct φ ψ) ?_
  ext x
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, singleQubitGate_pureQubitState,
    pureQubitState_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have herase : ∀ f : Bool → ℂ,
      (∏ j ∈ Finset.univ.erase i, Function.update a i f j (x j)) =
        ∏ j ∈ Finset.univ.erase i, a j (x j) := fun f ↦
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [herase, herase, herase]
  cases hx : x i <;> simp [Matrix.mulVec, dotProduct, mul_assoc]

/-- Elementary step $s \in \mathrm{Fin}(2n)$ of the pre-$\mathrm{QFT}^{-1}$ phase-estimation
circuit: $n$ Hadamard gates on the first register followed by $n$ controlled-$U^{2^{n-1-j}}$
gates targeting the second register. -/
noncomputable def qpePreQftStep {n m : ℕ} (U : QubitSpace m →ₗ[ℂ] QubitSpace m)
    (s : Fin (2 * n)) : QubitSpace (n + m) →ₗ[ℂ] QubitSpace (n + m) :=
  if hs : s.1 < n then
    singleQubitGate (Fin.castAdd m ⟨s.1, hs⟩) hadamardMat
  else
    controlledSecondRegOp ⟨s.1 - n, by omega⟩ (U ^ (2 ^ (n - 1 - (s.1 - n))))

/-- Single-qubit factor of the first register after $s$ pre-$\mathrm{QFT}^{-1}$ steps. -/
noncomputable def qpePreQftFactor (n : ℕ) (θ : ℝ) (s : ℕ) (j : Fin n) (b : Bool) : ℂ :=
  if s ≤ j.1 then qubitBasisVec false b
  else if s ≤ n + j.1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    if b then Complex.exp (((2 * Real.pi * (2 ^ (n - 1 - j.1) : ℝ) * θ : ℝ) : ℂ) * Complex.I)
    else 1

/-- First-register state after $s$ pre-$\mathrm{QFT}^{-1}$ steps of phase estimation. -/
noncomputable def qpeFirstRegPreQFT (n : ℕ) (θ : ℝ) (s : ℕ) : QubitSpace n :=
  pureQubitState (qpePreQftFactor n θ s)

/-- Pre-$\mathrm{QFT}^{-1}$ first-register state $\frac{1}{2^{n/2}} \bigotimes_{j=0}^{n-1}
(|0\rangle + e^{i 2\pi 2^{n-1-j}\theta}|1\rangle)$ produced before the inverse QFT stage. -/
noncomputable def qpeInputState (n : ℕ) (θ : ℝ) : QubitSpace n :=
  pureQubitState fun j b ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    if b then Complex.exp (((2 * Real.pi * (2 ^ (n - 1 - j.1) : ℝ) * θ : ℝ) : ℂ) * Complex.I)
    else 1

theorem qpeInputState_def (n : ℕ) (θ : ℝ) :
    qpeInputState n θ = pureQubitState fun j b ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      if b then Complex.exp (((2 * Real.pi * (2 ^ (n - 1 - j.1) : ℝ) * θ : ℝ) : ℂ) * Complex.I)
      else 1 := by
  rw [qpeInputState]

@[simp] theorem qpeFirstRegPreQFT_zero (n : ℕ) (θ : ℝ) :
    qpeFirstRegPreQFT n θ 0 = ket (fun _ ↦ false) := by
  rw [qpeFirstRegPreQFT, ket_eq_pureQubitState]
  exact congr_arg pureQubitState (funext fun j ↦ funext fun b ↦ by simp [qpePreQftFactor])

@[simp] theorem qpeFirstRegPreQFT_two_mul (n : ℕ) (θ : ℝ) :
    qpeFirstRegPreQFT n θ (2 * n) = qpeInputState n θ := by
  rw [qpeFirstRegPreQFT, qpeInputState_def]
  refine congr_arg pureQubitState (funext fun j ↦ funext fun b ↦ ?_)
  have hj1 : ¬ 2 * n ≤ j.1 := by have := j.2; omega
  have hj2 : ¬ 2 * n ≤ n + j.1 := by have := j.2; omega
  simp [qpePreQftFactor, hj1, hj2]

/-- Exact two-register evolution of the $2n$ pre-$\mathrm{QFT}^{-1}$ steps when $U\psi =
e^{2\pi i\theta}\psi$: at every step $s \le 2n$, the joint state factors as
`twoRegProduct (qpeFirstRegPreQFT n θ s) ψ`. -/
theorem circuitEvolution_qpePreQft_twoRegProduct {n m : ℕ}
    (U : QubitSpace m →ₗ[ℂ] QubitSpace m) {ψ : QubitSpace m} {θ : ℝ}
    (hU : U ψ = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) • ψ)
    (s : ℕ) (hs : s ≤ 2 * n) :
    circuitEvolution (2 * n) (fun r ↦ ⇑(qpePreQftStep U r))
      (twoRegProduct (ket (fun _ ↦ false)) ψ) s hs =
        twoRegProduct (qpeFirstRegPreQFT n θ s) ψ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [circuitEvolution_succ, ih (Nat.le_of_succ_le hs)]
    dsimp only [qpePreQftStep, qpeFirstRegPreQFT]
    by_cases hsn : s < n
    · simp only [hsn, ↓reduceDIte, singleQubitGate_castAdd_twoRegProduct,
        singleQubitGate_pureQubitState]
      refine congr_arg (fun φ ↦ twoRegProduct (pureQubitState φ) ψ)
        (funext fun j ↦ funext fun b ↦ ?_)
      by_cases hj : j = ⟨s, hsn⟩
      · subst hj
        have h1 : ¬ s + 1 ≤ s := by omega
        have h2 : s + 1 ≤ n + s := by omega
        simp [qpePreQftFactor, h1, h2, Matrix.mulVec, dotProduct]
      · have hjv : j.1 ≠ s := fun h ↦ hj (Fin.ext h)
        rw [Function.update_of_ne hj]
        by_cases hle : s ≤ j.1
        · have hle' : s + 1 ≤ j.1 := by omega
          simp [qpePreQftFactor, hle, hle']
        · have hle' : ¬ s + 1 ≤ j.1 := by omega
          have hsn1 : s ≤ n + j.1 := by omega
          have hsn2 : s + 1 ≤ n + j.1 := by omega
          simp [qpePreQftFactor, hle, hle', hsn1, hsn2]
    · simp only [hsn, ↓reduceDIte]
      have hpow : (U ^ (2 ^ (n - 1 - (s - n)))) ψ =
          Complex.exp (((2 * Real.pi * (2 ^ (n - 1 - (s - n)) : ℝ) * θ : ℝ) : ℂ) * Complex.I) •
            ψ := by
        rw [linearMap_pow_eigenvec U hU, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      rw [controlledSecondRegOp_twoRegProduct_pure_of_smul _ hpow]
      refine congr_arg (fun φ ↦ twoRegProduct (pureQubitState φ) ψ)
        (funext fun j ↦ funext fun b ↦ ?_)
      let i : Fin n := ⟨s - n, by omega⟩
      have hns1 : ¬ s ≤ j.1 := by have := j.2; omega
      have hns2 : ¬ s + 1 ≤ j.1 := by have := j.2; omega
      by_cases hj : j = i
      · subst hj
        have hm1 : s ≤ n + (s - n) := by omega
        have hm2 : ¬ s + 1 ≤ n + (s - n) := by omega
        cases b <;> simp [i, qpePreQftFactor, hns1, hns2, hm1, hm2, mul_comm]
      · have hjv : j.1 ≠ s - n := fun h ↦ hj (Fin.ext h)
        rw [Function.update_of_ne hj]
        by_cases hm : s ≤ n + j.1
        · have hm' : s + 1 ≤ n + j.1 := by omega
          simp [qpePreQftFactor, hns1, hns2, hm, hm']
        · have hm' : ¬ s + 1 ≤ n + j.1 := by omega
          simp [qpePreQftFactor, hns1, hns2, hm, hm']

private lemma qpePreQftFactor_norm_sq (n : ℕ) (θ : ℝ) (s : ℕ) (j : Fin n) :
    ∑ b : Bool, ‖qpePreQftFactor n θ s j b‖ ^ 2 = 1 := by
  have hinv_sq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 2⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : ∀ r : ℝ, ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I
  dsimp only [qpePreQftFactor]
  split_ifs with h1 h2
  · simp
  · rw [Fintype.sum_bool, hinv_sq]; norm_num
  · rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, mul_one, norm_mul, hexp, hinv_sq]
    norm_num

/-- Every first-register state `qpeFirstRegPreQFT n θ s` is normalized. -/
theorem isNormalizedState_qpeFirstRegPreQFT (n : ℕ) (θ : ℝ) (s : ℕ) :
    IsNormalizedState (qpeFirstRegPreQFT n θ s) := by
  rw [isNormalizedState_iff, qpeFirstRegPreQFT, norm_pureQubitState]
  simp_rw [qpePreQftFactor_norm_sq]
  simp

/-- For $n \ge 1$, every pre-$\mathrm{QFT}^{-1}$ first-register state has exact CP rank $1$. -/
theorem cpRank_qpeFirstRegPreQFT_eq_one {n : ℕ} [NeZero n] (θ : ℝ) (s : ℕ) :
    cpRank (qpeFirstRegPreQFT n θ s) = 1 := by
  refine cpRank_pureQubitState_eq_one fun j h0 ↦ ?_
  have h := qpePreQftFactor_norm_sq n θ s j
  simp [h0] at h

/-- `qpeInputState n θ` is normalized. -/
theorem isNormalizedState_qpeInputState (n : ℕ) (θ : ℝ) :
    IsNormalizedState (qpeInputState n θ) := by
  rw [← qpeFirstRegPreQFT_two_mul]; exact isNormalizedState_qpeFirstRegPreQFT n θ (2 * n)

/-- For $n \ge 1$, `qpeInputState n θ` has exact CP rank $1$. -/
theorem cpRank_qpeInputState_eq_one {n : ℕ} [NeZero n] (θ : ℝ) :
    cpRank (qpeInputState n θ) = 1 := by
  rw [← qpeFirstRegPreQFT_two_mul]; exact cpRank_qpeFirstRegPreQFT_eq_one θ (2 * n)

/-! ### 2. Phase-estimation output state, sign conventions, and exact grid phases -/

private lemma sqrt_two_pow_inv_mul_self (n : ℕ) :
    (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = 1 / (2 ^ n : ℂ) := by
  have hpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hr : (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ * (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ =
      1 / ((2 ^ n : ℕ) : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, one_div]
  simpa using congr_arg (Complex.ofReal : ℝ → ℂ) hr

/-- Coordinate evaluation of `qpeInputState n θ` at computational basis bitstring $y$:
$(2^n)^{-1/2} e^{2\pi i \mathrm{bitVecToNat}(y) \theta}$. -/
theorem qpeInputState_apply (n : ℕ) (θ : ℝ) (y : Fin n → Bool) :
    (qpeInputState n θ).ofLp y = (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (bitVecToNat y : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
  rw [qpeInputState_def, pureQubitState_apply, Finset.prod_mul_distrib]
  have hprod_inv : (∏ _j : Fin n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
      (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsq : ∀ k : ℕ, Real.sqrt ((2 ^ k : ℕ) : ℝ) = (Real.sqrt 2) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ih, Nat.cast_ofNat, pow_succ]
    exact_mod_cast (by rw [hsq n, inv_pow] :
      ((Real.sqrt 2)⁻¹) ^ n = (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹)
  rw [hprod_inv]
  congr 1
  simp_rw [show ∀ (b : Bool) (z : ℂ), (if b then Complex.exp z else 1) =
    Complex.exp ((if b then (1 : ℂ) else 0) * z) from fun b _ ↦ by cases b <;> simp]
  rw [← Complex.exp_sum, bitVecToNat_def, Nat.cast_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases y j
  · simp
  · simp

/-- Phase-estimation output state on `QubitSpace n` corresponding to the discrete Fourier sum
$\frac{1}{2^n} \sum_{x=0}^{2^n-1} \sum_{k=0}^{2^n-1} e^{-\frac{2\pi i k}{2^n}(x - 2^n\theta)}
|x\rangle$. -/
noncomputable def qpeOutputState (n : ℕ) (θ : ℝ) : QubitSpace n :=
  qftLinearIsometry n (qpeInputState n θ)

theorem qpeOutputState_def (n : ℕ) (θ : ℝ) :
    qpeOutputState n θ = qftLinearIsometry n (qpeInputState n θ) := by
  rw [qpeOutputState]

/-- `qpeOutputState n θ` is normalized. -/
theorem isNormalizedState_qpeOutputState (n : ℕ) (θ : ℝ) :
    IsNormalizedState (qpeOutputState n θ) := by
  rw [qpeOutputState_def, LinearIsometryEquiv.isNormalizedState_iff]
  exact isNormalizedState_qpeInputState n θ

/-- Coordinate formula for `qpeOutputState n θ` at computational basis bitstring $x$. -/
theorem qpeOutputState_apply (n : ℕ) (θ : ℝ) (x : Fin n → Bool) :
    (qpeOutputState n θ).ofLp x = (1 / (2 ^ n : ℂ)) * ∑ k : Fin (2 ^ n),
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) / (2 ^ n : ℂ)) *
        (((bitVecEquivFin n x).1 : ℂ) - (2 ^ n : ℂ) * (θ : ℂ))) := by
  rw [qpeOutputState_def, qftLinearIsometry_apply, ← (bitVecEquivFin n).symm.sum_comp,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2n : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)
  rw [Equiv.apply_symm_apply, Matrix.dftMatrix_apply, qpeInputState_apply,
    bitVecToNat_bitVecEquivFin_symm]
  have hsqrt_mul : (((Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹) *
      (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) = 1 / (2 ^ n : ℂ) := by
    simpa [Complex.ofReal_inv] using sqrt_two_pow_inv_mul_self n
  calc ((Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹) *
        Complex.exp (-2 * Real.pi * Complex.I * ((bitVecEquivFin n x : ℕ) : ℂ) *
          (k.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
        ((((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (k.1 : ℝ) * θ : ℝ) : ℂ) * Complex.I))
      = (((Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹) *
          (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((bitVecEquivFin n x : ℕ) : ℂ) *
            (k.1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
          Complex.exp (((2 * Real.pi * (k.1 : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by ring
    _ = (1 / (2 ^ n : ℂ)) * Complex.exp
          (-(2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) / (2 ^ n : ℂ)) *
            (((bitVecEquivFin n x).1 : ℂ) - (2 ^ n : ℂ) * (θ : ℂ))) := by
        rw [hsqrt_mul, ← Complex.exp_add]
        congr 2; push_cast; field_simp [h2n]; ring

/-- Expansion of `qpeOutputState n θ` in the computational basis. -/
theorem qpeOutputState_eq_sum_ket (n : ℕ) (θ : ℝ) :
    qpeOutputState n θ = ∑ x : Fin n → Bool,
      ((1 / (2 ^ n : ℂ)) * ∑ k : Fin (2 ^ n),
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) / (2 ^ n : ℂ)) *
          (((bitVecEquivFin n x).1 : ℂ) - (2 ^ n : ℂ) * (θ : ℂ)))) • ket x := by
  ext y; simp [ket_apply, qpeOutputState_apply]

private noncomputable def conjQubitState {n : ℕ} (ψ : QubitSpace n) : QubitSpace n :=
  WithLp.toLp 2 fun x ↦ starRingEnd ℂ (ψ.ofLp x)

private lemma norm_conjQubitState {n : ℕ} (ψ : QubitSpace n) : ‖conjQubitState ψ‖ = ‖ψ‖ := by
  have hsq : ‖conjQubitState ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [conjQubitState]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma stateFidelity_conjQubitState {n : ℕ} (ψ₁ ψ₂ : QubitSpace n) :
    stateFidelity (conjQubitState ψ₁) (conjQubitState ψ₂) = stateFidelity ψ₁ ψ₂ := by
  rw [stateFidelity_def, stateFidelity_def]
  have hinn : ⟪conjQubitState ψ₁, conjQubitState ψ₂⟫_ℂ = starRingEnd ℂ ⟪ψ₁, ψ₂⟫_ℂ := by
    simp [conjQubitState, PiLp.inner_apply, RCLike.inner_apply]
  rw [hinn, RCLike.norm_conj]

private lemma invQft_qpeInputState_eq_conj (n : ℕ) (θ : ℝ) :
    (qftLinearIsometry n).symm (qpeInputState n θ) = conjQubitState (qpeOutputState n (-θ)) := by
  ext x
  rw [qftLinearIsometry_symm_apply]
  change (∑ y : Fin n → Bool,
      (Matrix.dftMatrix (2 ^ n))ᴴ (bitVecEquivFin n x) (bitVecEquivFin n y) *
        (qpeInputState n θ).ofLp y) =
    starRingEnd ℂ ((qpeOutputState n (-θ)).ofLp x)
  rw [qpeOutputState_def, qftLinearIsometry_apply, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hdft_symm : Matrix.dftMatrix (2 ^ n) (bitVecEquivFin n y) (bitVecEquivFin n x) =
      Matrix.dftMatrix (2 ^ n) (bitVecEquivFin n x) (bitVecEquivFin n y) := by
    simp only [Matrix.dftMatrix_apply]; congr 2; ring
  rw [Matrix.conjTranspose_apply, Complex.star_def, map_mul, hdft_symm, qpeInputState_apply,
    qpeInputState_apply]
  congr 1
  simp only [map_mul, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I]
  rw [show (((2 * Real.pi * (bitVecToNat y : ℝ) * (-θ) : ℝ) : ℂ) * (-Complex.I)) =
      (((2 * Real.pi * (bitVecToNat y : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring]

/-- Inverse-QFT action `(qftLinearIsometry n).symm (qpeInputState n θ)` expanded in the
computational basis, equal coordinatewise to the conjugate of `qpeOutputState n (-θ)`. -/
theorem invQft_qpeInputState_eq_sum_ket (n : ℕ) (θ : ℝ) :
    (qftLinearIsometry n).symm (qpeInputState n θ) = ∑ x : Fin n → Bool,
      ((1 / (2 ^ n : ℂ)) * ∑ k : Fin (2 ^ n),
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) / (2 ^ n : ℂ)) *
          (((bitVecEquivFin n x).1 : ℂ) + (2 ^ n : ℂ) * (θ : ℂ)))) • ket x := by
  rw [invQft_qpeInputState_eq_conj]
  ext x
  have hrhs : (∑ x_1 : Fin n → Bool, ((1 / (2 ^ n : ℂ)) * ∑ k : Fin (2 ^ n),
      Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) / (2 ^ n : ℂ)) *
        (((bitVecEquivFin n x_1).1 : ℂ) + (2 ^ n : ℂ) * (θ : ℂ)))) • ket x_1).ofLp x =
      (1 / (2 ^ n : ℂ)) * ∑ k : Fin (2 ^ n),
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) / (2 ^ n : ℂ)) *
          (((bitVecEquivFin n x).1 : ℂ) + (2 ^ n : ℂ) * (θ : ℂ))) := by
    simp [ket_apply]
  rw [hrhs]
  change starRingEnd ℂ ((qpeOutputState n (-θ)).ofLp x) = _
  rw [qpeOutputState_apply, map_mul, map_div₀, map_one, map_pow, map_ofNat, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, map_div₀, map_sub, map_pow, map_ofNat, map_natCast,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- When $2^n \theta = x_0$ for a grid index $x_0 \in \mathrm{Fin}(2^n)$, `qpeOutputState n θ`
collapses exactly to the single computational basis state $|x_0\rangle$. -/
theorem qpeOutputState_eq_ket_of_mul_eq (n : ℕ) {θ : ℝ} (x₀ : Fin (2 ^ n))
    (hθ : (2 ^ n : ℝ) * θ = (x₀.1 : ℝ)) :
    qpeOutputState n θ = ket ((bitVecEquivFin n).symm x₀) := by
  have hθC : (2 ^ n : ℂ) * (θ : ℂ) = (x₀.1 : ℂ) := by exact_mod_cast hθ
  have h2n_pos : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
  ext x
  rw [qpeOutputState_apply, hθC, ket_apply]
  have hsum : (∑ k : Fin (2 ^ n),
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) / (2 ^ n : ℂ)) *
        (((bitVecEquivFin n x).1 : ℂ) - (x₀.1 : ℂ)))) =
      ∑ k : Fin (2 ^ n),
        star (QuantumQuery.qftPhase (2 ^ n) (bitVecEquivFin n x).1 k.1) *
          QuantumQuery.qftPhase (2 ^ n) x₀.1 k.1 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [QuantumQuery.qftPhase_def, QuantumQuery.qftPhase_def, Complex.star_def,
      ← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp only [map_mul, Complex.conj_I, map_div₀, Complex.conj_ofReal]; push_cast; ring
  rw [hsum, QuantumQuery.sum_qftPhase_delta h2n_pos (bitVecEquivFin n x) x₀]
  by_cases hx : x = (bitVecEquivFin n).symm x₀
  · subst hx; simp [pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)]
  · have hx' : bitVecEquivFin n x ≠ x₀ :=
      fun h ↦ hx ((bitVecEquivFin n).symm_apply_eq.mpr h.symm).symm
    simp [hx, hx']

/-- When $2^n \theta = x_0$, every intermediate state of `invQftGateList n` on
`qpeInputState n (-θ)` has exact CP rank $1$. -/
theorem cpRank_invQftCircuit_qpe_exact_neg_eq_one {n : ℕ} [NeZero n] {θ : ℝ}
    (x₀ : Fin (2 ^ n)) (hθ : (2 ^ n : ℝ) * θ = (x₀.1 : ℝ))
    (k : ℕ) (hk : k ≤ (invQftGateList n).length) :
    cpRank (circuitEvolution (invQftGateList n).length (fun m ↦ ⇑(invQftGateList n)[m])
      (qpeInputState n (-θ)) k hk) = 1 := by
  refine cpRank_invQftCircuit_of_output_ket_eq_one ((bitVecEquivFin n).symm x₀) ?_ k hk
  rw [invQft_qpeInputState_eq_conj, neg_neg, qpeOutputState_eq_ket_of_mul_eq n x₀ hθ]
  ext y; simp [conjQubitState, ket_apply]

/-- Modular reduction of an integer $z \in \mathbb{Z}$ into `Fin (2 ^ n)`. -/
def modFinTwoPow (n : ℕ) (z : ℤ) : Fin (2 ^ n) :=
  ⟨(z % (2 ^ n : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (2 ^ n : ℤ) := by positivity
    have hlt := Int.emod_lt_of_pos z hpos
    have hnn := Int.emod_nonneg z hpos.ne'
    exact (Int.toNat_lt hnn).mpr (by exact_mod_cast hlt)⟩

/-- Bitstring representative `(z mod 2 ^ n)` in `Fin n → Bool` under MSB-first encoding. -/
noncomputable def modBitVec (n : ℕ) (z : ℤ) : Fin n → Bool :=
  (bitVecEquivFin n).symm (modFinTwoPow n z)

theorem modBitVec_def (n : ℕ) (z : ℤ) :
    modBitVec n z = (bitVecEquivFin n).symm (modFinTwoPow n z) := by
  rw [modBitVec]

/-- Integer residue value `(modFinTwoPow n z).1 : ℤ` equals `z % (2 ^ n : ℤ)`. -/
theorem modFinTwoPow_coe_int (n : ℕ) (z : ℤ) :
    ((modFinTwoPow n z).1 : ℤ) = z % (2 ^ n : ℤ) := by
  dsimp [modFinTwoPow]
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (by positivity))

private lemma exp_int_mul_two_pi_I (q : ℤ) :
    Complex.exp ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-- When $2^n \theta = z$ is any integer, every intermediate state of `invQftGateList n` on
`qpeInputState n θ` has exact CP rank $1$. -/
theorem cpRank_invQftCircuit_qpe_exact_eq_one {n : ℕ} [NeZero n] {θ : ℝ} (z : ℤ)
    (hθ : (2 ^ n : ℝ) * θ = (z : ℝ)) (k : ℕ) (hk : k ≤ (invQftGateList n).length) :
    cpRank (circuitEvolution (invQftGateList n).length (fun m ↦ ⇑(invQftGateList n)[m])
      (qpeInputState n θ) k hk) = 1 := by
  refine cpRank_invQftCircuit_of_output_ket_eq_one (modBitVec n (-z)) ?_ k hk
  have hperiod : qpeInputState n (-θ) =
      qpeInputState n ((modFinTwoPow n (-z)).1 / (2 ^ n : ℝ)) := by
    ext y; rw [qpeInputState_apply, qpeInputState_apply]
    congr 1
    let q : ℤ := (-z) / (2 ^ n : ℤ)
    have hmod : ((-z : ℤ) : ℝ) = ((modFinTwoPow n (-z)).1 : ℝ) + (2 ^ n : ℝ) * (q : ℝ) := by
      have hz : -z = -z % (2 ^ n : ℤ) + (2 ^ n : ℤ) * q :=
        (Int.emod_add_mul_ediv (-z) (2 ^ n : ℤ)).symm
      rw [← modFinTwoPow_coe_int n (-z)] at hz
      exact_mod_cast hz
    have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
    have hexp : (((2 * Real.pi * (bitVecToNat y : ℝ) * (-θ) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * (bitVecToNat y : ℝ) *
            ((modFinTwoPow n (-z)).1 / (2 ^ n : ℝ)) : ℝ) : ℂ) * Complex.I) +
          (((bitVecToNat y : ℤ) * q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hneg : (2 ^ n : ℝ) * (-θ) = ((-z : ℤ) : ℝ) := by push_cast; linarith
      have hr : -θ = ((modFinTwoPow n (-z)).1 : ℝ) / (2 ^ n : ℝ) + (q : ℝ) := by
        field_simp [h2n]; linarith
      rw [hr]; push_cast; ring
    rw [hexp, Complex.exp_add, exp_int_mul_two_pi_I, mul_one]
  rw [invQft_qpeInputState_eq_conj, show qpeOutputState n (-θ) =
      qpeOutputState n ((modFinTwoPow n (-z)).1 / (2 ^ n : ℝ)) by
        rw [qpeOutputState_def, qpeOutputState_def, hperiod],
    qpeOutputState_eq_ket_of_mul_eq n (modFinTwoPow n (-z))
      (by field_simp [show (2 ^ n : ℝ) ≠ 0 by positivity])]
  ext y; simp [modBitVec, conjQubitState, ket_apply]

/-! ### 3. Shifted modular amplitudes, strict tail bound, and Theorem A.1 -/

/-- Nearest integer $\lfloor 2^n \theta + 1/2 \rfloor$ to $2^n \theta$. -/
noncomputable def nearestPhaseInt (n : ℕ) (θ : ℝ) : ℤ :=
  ⌊(2 ^ n : ℝ) * θ + 1 / 2⌋

/-- Rounding residual bound $|2^n \theta - \mathrm{nearestPhaseInt}(n, \theta)| \le 1/2$. -/
theorem abs_two_pow_mul_sub_nearestPhaseInt_le (n : ℕ) (θ : ℝ) :
    |(2 ^ n : ℝ) * θ - (nearestPhaseInt n θ : ℝ)| ≤ 1 / 2 := by
  have h1 := Int.floor_le ((2 ^ n : ℝ) * θ + 1 / 2)
  have h2 := Int.lt_floor_add_one ((2 ^ n : ℝ) * θ + 1 / 2)
  rw [abs_le]; dsimp [nearestPhaseInt]; constructor <;> linarith

/-- Shifted output amplitude $\alpha^{(t)}$ at modular basis index $(a - t) \bmod 2^n$. -/
noncomputable def qpeShiftedAmplitude (n : ℕ) (θ : ℝ) (a t : ℤ) : ℂ :=
  (qpeOutputState n θ).ofLp (modBitVec n (a - t))

theorem qpeShiftedAmplitude_def (n : ℕ) (θ : ℝ) (a t : ℤ) :
    qpeShiftedAmplitude n θ a t = (qpeOutputState n θ).ofLp (modBitVec n (a - t)) := by
  rw [qpeShiftedAmplitude]

/-- Exponential sum representation of `qpeShiftedAmplitude n θ a t` in terms of the residual
$\delta = \theta - a / 2^n$. -/
theorem qpeShiftedAmplitude_eq_sum (n : ℕ) (θ : ℝ) (a t : ℤ) :
    let δ : ℝ := θ - (a : ℝ) / (2 ^ n : ℝ)
    qpeShiftedAmplitude n θ a t = (1 / (2 ^ n : ℂ)) * ∑ m ∈ Finset.range (2 ^ n),
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        ((δ : ℂ) + (t : ℂ) / (2 ^ n : ℂ))) := by
  intro δ
  rw [qpeShiftedAmplitude, qpeOutputState_apply, Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (2 ^ n : ℂ)) *
      (((bitVecEquivFin n (modBitVec n (a - t))).1 : ℂ) - (2 ^ n : ℂ) * (θ : ℂ))))]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hbv : ((bitVecEquivFin n (modBitVec n (a - t))).1 : ℤ) = (a - t) % (2 ^ n : ℤ) := by
    simp [modBitVec, modFinTwoPow_coe_int]
  let q : ℤ := (a - t) / (2 ^ n : ℤ)
  have hmod : (((bitVecEquivFin n (modBitVec n (a - t))).1 : ℤ) : ℂ) =
      (a : ℂ) - (t : ℂ) - (2 ^ n : ℂ) * (q : ℂ) := by
    have hz : (a - t) % (2 ^ n : ℤ) = (a - t) - (2 ^ n : ℤ) * q :=
      eq_sub_of_add_eq (Int.emod_add_mul_ediv (a - t) (2 ^ n : ℤ))
    rw [hbv]; exact_mod_cast hz
  have h2nR : (2 ^ n : ℝ) ≠ 0 := by positivity
  have h2nC : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)
  have hδC : (2 ^ n : ℂ) * (θ : ℂ) = (a : ℂ) + (2 ^ n : ℂ) * (δ : ℂ) := by
    dsimp [δ]; push_cast; field_simp [h2nC]; ring
  have hexp : -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (2 ^ n : ℂ)) *
        (((bitVecEquivFin n (modBitVec n (a - t))).1 : ℂ) - (2 ^ n : ℂ) * (θ : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((δ : ℂ) + (t : ℂ) / (2 ^ n : ℂ)) +
        (((m : ℤ) * q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [show (((bitVecEquivFin n (modBitVec n (a - t))).1 : ℂ)) =
      (((bitVecEquivFin n (modBitVec n (a - t))).1 : ℤ) : ℂ) by simp, hmod, hδC]
    push_cast; field_simp [h2nC]; ring
  rw [hexp, Complex.exp_add, exp_int_mul_two_pi_I, mul_one]

/-- Closed-form geometric-series ratio for `qpeShiftedAmplitude n θ a t` whenever
$e^{2\pi i(\delta + t/2^n)} \ne 1$. -/
theorem qpeShiftedAmplitude_eq_div (n : ℕ) (θ : ℝ) (a t : ℤ)
    (hne : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((θ - (a : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) + (t : ℂ) / (2 ^ n : ℂ))) ≠ 1) :
    let δ : ℝ := θ - (a : ℝ) / (2 ^ n : ℝ)
    qpeShiftedAmplitude n θ a t = (1 / (2 ^ n : ℂ)) *
      (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 ^ n : ℂ) *
        ((δ : ℂ) + (t : ℂ) / (2 ^ n : ℂ)))) /
      (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((δ : ℂ) + (t : ℂ) / (2 ^ n : ℂ)))) := by
  intro δ
  rw [qpeShiftedAmplitude_eq_sum]
  let r : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((δ : ℂ) + (t : ℂ) / (2 ^ n : ℂ)))
  have hsum : (∑ m ∈ Finset.range (2 ^ n),
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        ((δ : ℂ) + (t : ℂ) / (2 ^ n : ℂ)))) = ∑ m ∈ Finset.range (2 ^ n), r ^ m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [r]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hrpow : r ^ (2 ^ n) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 ^ n : ℂ) *
      ((δ : ℂ) + (t : ℂ) / (2 ^ n : ℂ))) := by
    dsimp [r]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [hsum, geom_sum_eq hne, hrpow, mul_div_assoc]
  congr 1
  rw [div_eq_div_iff (sub_ne_zero.mpr hne) h1r]; ring

private lemma sin_pi_five_sixteenth_ge {u : ℝ} (hu0 : 0 ≤ u) (hu5 : u ≤ 5 / 16) :
    (5 / 2 : ℝ) * u ≤ Real.sin (Real.pi * u) := by
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · simp
  · have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpu_pos : 0 < Real.pi * u := mul_pos Real.pi_pos hpos
    have hsin := (Real.sin_gt_sub_cube hpu_pos).le
    have hpu_le : Real.pi * u ≤ 3.15 * (5 / 16) := by nlinarith
    have hpu_sq : (Real.pi * u) ^ 2 ≤ (3.15 * (5 / 16)) ^ 2 := sq_le_sq' (by linarith) hpu_le
    nlinarith

private lemma sin_pi_half_ge {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2) :
    2 * u ≤ Real.sin (Real.pi * u) := by
  by_cases hu4 : u ≤ 1 / 4
  · linarith [sin_pi_five_sixteenth_ge hu0 (by linarith)]
  · let v : ℝ := 1 / 2 - u
    have hv0 : 0 ≤ v := by dsimp [v]; linarith
    have hv4 : v < 1 / 4 := by dsimp [v]; linarith
    have hcos : Real.sin (Real.pi * u) = Real.cos (Real.pi * v) := by
      dsimp [v]; rw [show Real.pi * u = Real.pi / 2 - Real.pi * v by ring, Real.sin_pi_div_two_sub]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * v)
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    rw [hcos, show u = 1 / 2 - v by dsimp [v]; ring]
    nlinarith [sq_nonneg v]

private lemma norm_qpeShiftedAmplitude_sq_le_aux {n : ℕ} (θ : ℝ) (a t : ℤ)
    (hw0 : 0 < |(2 ^ n : ℝ) * θ - (a : ℝ) + (t : ℝ)|)
    (hw2 : |(2 ^ n : ℝ) * θ - (a : ℝ) + (t : ℝ)| ≤ (2 ^ n : ℝ) / 2) :
    let w : ℝ := |(2 ^ n : ℝ) * θ - (a : ℝ) + (t : ℝ)|
    ‖qpeShiftedAmplitude n θ a t‖ ^ 2 ≤ 1 / (2 * w) ^ 2 ∧
      (w ≤ (5 / 16 : ℝ) * (2 ^ n : ℝ) →
        ‖qpeShiftedAmplitude n θ a t‖ ^ 2 ≤ (16 / 25 : ℝ) * (1 / (2 * w) ^ 2)) := by
  intro w
  let N : ℕ := 2 ^ n
  have hN_coe : (N : ℝ) = (2 ^ n : ℝ) := by dsimp [N]; push_cast; rfl
  have hNpos : (0 : ℝ) < (N : ℝ) := by rw [hN_coe]; positivity
  let s : ℝ := ((2 ^ n : ℝ) * θ - (a : ℝ) + (t : ℝ)) / (N : ℝ)
  let u : ℝ := w / (N : ℝ)
  have hu_abs : |s| = u := by dsimp [s, u, w]; rw [abs_div, abs_of_pos hNpos]
  have hu0 : 0 < u := div_pos hw0 hNpos
  have hu2 : u ≤ 1 / 2 := by
    dsimp [u]; rw [div_le_div_iff₀ hNpos (by norm_num), hN_coe]; linarith
  have hsin_pos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu0) (by nlinarith [Real.pi_pos])
  have habs_sin : |Real.sin (Real.pi * s)| = Real.sin (Real.pi * u) := by
    rcases le_total 0 s with hs0 | hs0
    · have hus : u = s := by rw [← hu_abs, abs_of_nonneg hs0]
      rw [← hus, abs_of_pos hsin_pos]
    · have hus : u = -s := by rw [← hu_abs, abs_of_nonpos hs0]
      rw [show Real.pi * s = -(Real.pi * u) by rw [hus]; ring, Real.sin_neg, abs_neg,
        abs_of_pos hsin_pos]
  have hs_eq : ((θ - (a : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) + (t : ℂ) / (2 ^ n : ℂ) = (s : ℂ) := by
    have h2nR : (2 ^ n : ℝ) ≠ 0 := by positivity
    have hreal : (θ - (a : ℝ) / (2 ^ n : ℝ)) + (t : ℝ) / (2 ^ n : ℝ) = s := by
      dsimp [s]; rw [hN_coe]; field_simp [h2nR]
    exact_mod_cast hreal
  have hdenom_norm :
      ‖1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ))‖ =
        2 * Real.sin (Real.pi * u) := by
    have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * s)
    rw [norm_sub_rev, show Complex.I * ((2 * Real.pi * s : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) by push_cast; ring] at h
    rw [h, show 2 * Real.pi * s / 2 = Real.pi * s by ring, norm_mul, Real.norm_of_nonneg
      (by norm_num), Real.norm_eq_abs, habs_sin]
  have hne_exp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((θ - (a : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) + (t : ℂ) / (2 ^ n : ℂ))) ≠ 1 := by
    rw [hs_eq]; intro heq
    have h0 : 2 * Real.sin (Real.pi * u) = 0 := by rw [← hdenom_norm, heq, sub_self, norm_zero]
    linarith
  have hamp : ‖qpeShiftedAmplitude n θ a t‖ ≤ 1 / ((N : ℝ) * Real.sin (Real.pi * u)) := by
    have hdiv := qpeShiftedAmplitude_eq_div n θ a t hne_exp
    dsimp only at hdiv
    rw [hdiv, hs_eq, norm_div, norm_mul, norm_div, norm_one]
    have hNnorm : ‖(2 ^ n : ℂ)‖ = (N : ℝ) := by
      rw [hN_coe, show (2 ^ n : ℂ) = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnum_le : ‖1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 ^ n : ℂ) * (s : ℂ))‖ ≤
        (2 : ℝ) := by
      have hexp1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 ^ n : ℂ) * (s : ℂ))‖ = 1 := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (2 ^ n : ℂ) * (s : ℂ) =
            ((2 * Real.pi * (2 ^ n : ℝ) * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      exact (norm_sub_le _ _).trans (by rw [norm_one, hexp1]; norm_num)
    rw [hNnorm, hdenom_norm]
    calc 1 / (N : ℝ) *
            ‖1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 ^ n : ℂ) * (s : ℂ))‖ /
            (2 * Real.sin (Real.pi * u))
        ≤ 1 / (N : ℝ) * 2 / (2 * Real.sin (Real.pi * u)) := by gcongr
      _ = 1 / ((N : ℝ) * Real.sin (Real.pi * u)) := by field_simp [hNpos.ne', hsin_pos.ne']
  have hsq_le : ∀ c : ℝ, 0 < c → c * w ≤ (N : ℝ) * Real.sin (Real.pi * u) →
      ‖qpeShiftedAmplitude n θ a t‖ ^ 2 ≤ (1 / (c * w)) ^ 2 := by
    intro c hc0 hcw
    have h1 : ‖qpeShiftedAmplitude n θ a t‖ ≤ 1 / (c * w) :=
      hamp.trans (one_div_le_one_div_of_le (mul_pos hc0 hw0) hcw)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  constructor
  · have h2w : (2 : ℝ) * w ≤ (N : ℝ) * Real.sin (Real.pi * u) := by
      have h' := mul_le_mul_of_nonneg_left (sin_pi_half_ge hu0.le hu2) hNpos.le
      rwa [show (N : ℝ) * (2 * u) = 2 * w by dsimp [u]; field_simp [hNpos.ne']] at h'
    exact (hsq_le 2 (by norm_num) h2w).trans_eq (by ring)
  · intro hw5
    have hu5 : u ≤ 5 / 16 := by
      dsimp [u]; rw [div_le_div_iff₀ hNpos (by norm_num), hN_coe]; linarith
    have h5w : (5 / 2 : ℝ) * w ≤ (N : ℝ) * Real.sin (Real.pi * u) := by
      have h' := mul_le_mul_of_nonneg_left (sin_pi_five_sixteenth_ge hu0.le hu5) hNpos.le
      rwa [show (N : ℝ) * ((5 / 2 : ℝ) * u) = (5 / 2 : ℝ) * w by
        dsimp [u]; field_simp [hNpos.ne']] at h'
    exact (hsq_le (5 / 2) (by norm_num) h5w).trans_eq (by ring)

private lemma modBitVec_add_mul_two_pow (n : ℕ) (z k : ℤ) :
    modBitVec n (z + k * (2 ^ n : ℤ)) = modBitVec n z := by
  dsimp [modBitVec]
  congr 1
  apply Fin.ext
  dsimp [modFinTwoPow]
  rw [Int.add_mul_emod_self_right]

private lemma norm_qpeShiftedAmplitude_sq_le_general {n : ℕ} (θ : ℝ) (a t : ℤ)
    (hw0 : 0 < |(2 ^ n : ℝ) * θ - (a : ℝ) + (t : ℝ)|)
    (hwN : |(2 ^ n : ℝ) * θ - (a : ℝ) + (t : ℝ)| < (2 ^ n : ℝ)) :
    let w : ℝ := |(2 ^ n : ℝ) * θ - (a : ℝ) + (t : ℝ)|
    ‖qpeShiftedAmplitude n θ a t‖ ^ 2 ≤
      1 / (2 * min w ((2 ^ n : ℝ) - w)) ^ 2 := by
  intro w
  by_cases hw2 : w ≤ (2 ^ n : ℝ) / 2
  · rw [min_eq_left (by linarith)]
    exact (norm_qpeShiftedAmplitude_sq_le_aux θ a t hw0 hw2).1
  · rw [min_eq_right (by linarith)]
    let d : ℝ := (2 ^ n : ℝ) * θ - (a : ℝ)
    let Nz : ℤ := 2 ^ n
    have hNz_coe : (Nz : ℝ) = (2 ^ n : ℝ) := by dsimp [Nz]; push_cast; rfl
    rcases le_total 0 (d + (t : ℝ)) with hs0 | hs0
    · let t' : ℤ := t - Nz
      have hamp_eq : qpeShiftedAmplitude n θ a t = qpeShiftedAmplitude n θ a t' := by
        dsimp [qpeShiftedAmplitude, t', Nz]
        rw [show a - (t - 2 ^ n) = (a - t) + 1 * (2 ^ n : ℤ) by ring, modBitVec_add_mul_two_pow]
      have hw_pos : w = d + (t : ℝ) := abs_of_nonneg hs0
      have hw' : |(2 ^ n : ℝ) * θ - (a : ℝ) + (t' : ℝ)| = (2 ^ n : ℝ) - w := by
        have hsub : (2 ^ n : ℝ) * θ - (a : ℝ) + (t' : ℝ) = -((2 ^ n : ℝ) - w) := by
          dsimp [t']; push_cast; rw [hNz_coe, hw_pos]; dsimp [d]; ring
        rw [hsub, abs_neg, abs_of_pos (by linarith)]
      rw [hamp_eq, ← hw']
      exact (norm_qpeShiftedAmplitude_sq_le_aux θ a t'
        (by rw [hw']; linarith) (by rw [hw']; linarith)).1
    · let t' : ℤ := t + Nz
      have hamp_eq : qpeShiftedAmplitude n θ a t = qpeShiftedAmplitude n θ a t' := by
        dsimp [qpeShiftedAmplitude, t', Nz]
        rw [show a - (t + 2 ^ n) = (a - t) + (-1) * (2 ^ n : ℤ) by ring, modBitVec_add_mul_two_pow]
      have hw_neg : w = -(d + (t : ℝ)) := abs_of_nonpos hs0
      have hw' : |(2 ^ n : ℝ) * θ - (a : ℝ) + (t' : ℝ)| = (2 ^ n : ℝ) - w := by
        have hsub : (2 ^ n : ℝ) * θ - (a : ℝ) + (t' : ℝ) = (2 ^ n : ℝ) - w := by
          dsimp [t']; push_cast; rw [hNz_coe, hw_neg]; dsimp [d]; ring
        rw [hsub, abs_of_pos (by linarith)]
      rw [hamp_eq, ← hw']
      exact (norm_qpeShiftedAmplitude_sq_le_aux θ a t'
        (by rw [hw']; linarith) (by rw [hw']; linarith)).1

/-- Total probability mass of `qpeShiftedAmplitude` over the modular period $[-2^{n-1}, 2^{n-1})$
equals $1$. -/
theorem sum_norm_qpeShiftedAmplitude_Ico_eq_one {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (a : ℤ) :
    ∑ t ∈ Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1)),
      ‖qpeShiftedAmplitude n θ a t‖ ^ 2 = 1 := by
  have hnorm := (isNormalizedState_qpeOutputState n θ).norm_sq_eq_one
  rw [PiLp.norm_sq_eq_of_L2] at hnorm
  rw [← hnorm]
  have htwo : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  refine Finset.sum_bij (fun t _ ↦ modBitVec n (a - t))
    (fun _ _ ↦ Finset.mem_univ _) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun x _ ↦ ?_)
    (fun t _ ↦ rfl)
  · simp only [Finset.mem_Ico] at ht₁ ht₂
    have hmod : (a - t₁) % (2 ^ n : ℤ) = (a - t₂) % (2 ^ n : ℤ) := by
      have hfin : modFinTwoPow n (a - t₁) = modFinTwoPow n (a - t₂) :=
        (bitVecEquivFin n).symm.injective heq
      rw [← modFinTwoPow_coe_int, ← modFinTwoPow_coe_int, hfin]
    have hdvd : (2 ^ n : ℤ) ∣ (t₂ - t₁) := by
      have hd : (2 ^ n : ℤ) ∣ ((a - t₁) - (a - t₂)) := Int.ModEq.dvd hmod.symm
      simpa [sub_sub_sub_cancel_left] using hd
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hq0
      have hge : (2 ^ n : ℤ) ≤ |(2 ^ n : ℤ) * q| := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0)
      rw [← hq] at hge
      rcases abs_cases (t₂ - t₁) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    rw [hq0, mul_zero] at hq
    omega
  · let r : ℤ := (bitVecEquivFin n x).1
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hrN : r < (2 ^ n : ℤ) := by
      dsimp [r]; exact_mod_cast (bitVecEquivFin n x).2
    let u : ℤ := (a - r) % (2 ^ n : ℤ)
    have hu0 : 0 ≤ u := Int.emod_nonneg _ (by positivity)
    have huN : u < (2 ^ n : ℤ) := Int.emod_lt_of_pos _ (by positivity)
    let t : ℤ := if u < 2 ^ (n - 1) then u else u - 2 ^ n
    refine ⟨t, Finset.mem_Ico.mpr ?_, ?_⟩
    · dsimp [t]; split_ifs with h <;> omega
    · have hmod_eq : (a - t) % (2 ^ n : ℤ) = r := by
        have hur : (a - u) % (2 ^ n : ℤ) = r := by
          dsimp [u]
          have hq := Int.emod_add_mul_ediv (a - r) (2 ^ n : ℤ)
          have hrew : a - ((a - r) % (2 ^ n : ℤ)) =
              r + (2 ^ n : ℤ) * ((a - r) / (2 ^ n : ℤ)) := by linarith
          rw [hrew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hrN]
        dsimp [t]; split_ifs with h
        · exact hur
        · rw [show a - (u - 2 ^ n) = (a - u) + 1 * (2 ^ n : ℤ) by ring,
            Int.add_mul_emod_self_right, hur]
      have hfin : modFinTwoPow n (a - t) = bitVecEquivFin n x := by
        apply Fin.ext
        have hc := modFinTwoPow_coe_int n (a - t)
        rw [hmod_eq] at hc
        exact Int.ofNat.inj hc
      simp [modBitVec, hfin]

private lemma norm_qpeShiftedAmplitude_zero_pos {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    0 < ‖qpeShiftedAmplitude n θ (nearestPhaseInt n θ) 0‖ ^ 2 := by
  let a := nearestPhaseInt n θ
  have hd : |(2 ^ n : ℝ) * θ - (a : ℝ)| ≤ 1 / 2 := abs_two_pow_mul_sub_nearestPhaseInt_le n θ
  by_cases h0 : (2 ^ n : ℝ) * θ - (a : ℝ) = 0
  · have hsum := qpeShiftedAmplitude_eq_sum n θ a 0
    dsimp only at hsum
    have hδ0 : θ - (a : ℝ) / (2 ^ n : ℝ) = 0 := by
      have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
      field_simp [h2n]; linarith
    rw [hδ0] at hsum
    simp only [Complex.ofReal_zero, Int.cast_zero, zero_div, add_zero, mul_zero, Complex.exp_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      at hsum
    have h2nC : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)
    rw [one_div_mul_cancel h2nC] at hsum
    rw [show qpeShiftedAmplitude n θ (nearestPhaseInt n θ) 0 = 1 from hsum, norm_one]; norm_num
  · have hne_exp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((θ - (a : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) + ((0 : ℤ) : ℂ) / (2 ^ n : ℂ))) ≠ 1 := by
      intro heq
      let s : ℝ := ((2 ^ n : ℝ) * θ - (a : ℝ)) / (2 ^ n : ℝ)
      have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hs_eq : ((θ - (a : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) + ((0 : ℤ) : ℂ) / (2 ^ n : ℂ) =
          (s : ℂ) := by
        have hr : (θ - (a : ℝ) / (2 ^ n : ℝ)) + 0 = s := by
          dsimp [s]; field_simp [h2n_pos.ne']; ring
        simpa using congr_arg (Complex.ofReal : ℝ → ℂ) hr
      rw [hs_eq] at heq
      have hnorm := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * s)
      rw [show Complex.I * ((2 * Real.pi * s : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) by push_cast; ring,
        heq, sub_self, norm_zero] at hnorm
      have hs_abs : |s| ≤ 1 / 4 := by
        dsimp [s]
        have h2n_ge : (2 : ℝ) ≤ (2 ^ n : ℝ) := by
          have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
          exact_mod_cast this
        rw [abs_div, abs_of_pos h2n_pos, div_le_div_iff₀ h2n_pos (by norm_num)]
        linarith
      have hs_pos : 0 < |s| := abs_pos.mpr (div_ne_zero h0 h2n_pos.ne')
      have hsin_pos : 0 < Real.sin (Real.pi * |s|) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs_pos) (by nlinarith [Real.pi_pos])
      have habs : ‖(2 : ℝ) * Real.sin (2 * Real.pi * s / 2)‖ = 2 * Real.sin (Real.pi * |s|) := by
        rw [show 2 * Real.pi * s / 2 = Real.pi * s by ring, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num)]
        congr 1
        rcases le_total 0 s with hs0 | hs0
        · rw [abs_of_nonneg hs0]
          exact abs_of_pos (by rwa [abs_of_nonneg hs0] at hsin_pos)
        · rw [show Real.pi * s = -(Real.pi * |s|) by rw [abs_of_nonpos hs0]; ring,
            Real.sin_neg, abs_neg, abs_of_pos hsin_pos]
      linarith
    have hdiv := qpeShiftedAmplitude_eq_div n θ a 0 hne_exp
    dsimp only at hdiv
    have hnum_ne : 1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 ^ n : ℂ) *
        (((θ - (a : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) + ((0 : ℤ) : ℂ) / (2 ^ n : ℂ))) ≠ 0 := by
      let d : ℝ := (2 ^ n : ℝ) * θ - (a : ℝ)
      have hexp_arg : 2 * (Real.pi : ℂ) * Complex.I * (2 ^ n : ℂ) *
          (((θ - (a : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) + ((0 : ℤ) : ℂ) / (2 ^ n : ℂ)) =
          Complex.I * ((2 * Real.pi * d : ℝ) : ℂ) := by
        have h2nC : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)
        dsimp [d]; push_cast; field_simp [h2nC]; ring
      rw [hexp_arg]
      intro hsub
      have heq1 : Complex.exp (Complex.I * ((2 * Real.pi * d : ℝ) : ℂ)) = 1 :=
        (sub_eq_zero.mp hsub).symm
      have hnorm := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * d)
      rw [heq1, sub_self, norm_zero] at hnorm
      have hd_pos : 0 < |d| := abs_pos.mpr h0
      have hsin_pos : 0 < Real.sin (Real.pi * |d|) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hd_pos) (by nlinarith [Real.pi_pos])
      have habs : ‖(2 : ℝ) * Real.sin (2 * Real.pi * d / 2)‖ = 2 * Real.sin (Real.pi * |d|) := by
        rw [show 2 * Real.pi * d / 2 = Real.pi * d by ring, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num)]
        congr 1
        rcases le_total 0 d with hd0 | hd0
        · rw [abs_of_nonneg hd0]
          exact abs_of_pos (by rwa [abs_of_nonneg hd0] at hsin_pos)
        · rw [show Real.pi * d = -(Real.pi * |d|) by rw [abs_of_nonpos hd0]; ring,
            Real.sin_neg, abs_neg, abs_of_pos hsin_pos]
      linarith
    have hamp_ne : qpeShiftedAmplitude n θ a 0 ≠ 0 := by
      rw [hdiv]
      refine div_ne_zero (mul_ne_zero ?_ hnum_ne) (sub_ne_zero.mpr hne_exp.symm)
      exact one_div_ne_zero (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
    exact sq_pos_of_pos (norm_pos_iff.mpr hamp_ne)

private lemma pair_shifted_bound_le {d : ℝ} (hd : |d| ≤ 1 / 2) {m : ℕ} (hm : 2 ≤ m) :
    (16 / 25 : ℝ) * (1 / (2 * ((m : ℝ) + d)) ^ 2 + 1 / (2 * ((m : ℝ) - d)) ^ 2) ≤
      1 / (2 * (m : ℝ) - 1) - 1 / (2 * (m : ℝ) + 1) := by
  have hd_abs := abs_le.mp hd
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd2 : d ^ 2 ≤ 1 / 4 := by nlinarith
  have hp : 0 < 2 * ((m : ℝ) + d) := by linarith
  have hq : 0 < 2 * ((m : ℝ) - d) := by linarith
  have hm1 : 0 < 2 * (m : ℝ) - 1 := by linarith
  have hm2 : 0 < 2 * (m : ℝ) + 1 := by linarith
  have hprod_pos : 0 < (2 * ((m : ℝ) + d)) ^ 2 * (2 * ((m : ℝ) - d)) ^ 2 *
      (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1) := by positivity
  rw [← sub_nonneg]
  have hident : (1 / (2 * (m : ℝ) - 1) - 1 / (2 * (m : ℝ) + 1)) -
      (16 / 25 : ℝ) * (1 / (2 * ((m : ℝ) + d)) ^ 2 + 1 / (2 * ((m : ℝ) - d)) ^ 2) =
      ((32 * (m : ℝ) ^ 2 * (9 * (m : ℝ) ^ 2 - 66 * d ^ 2) +
        128 * (m : ℝ) ^ 2 + 128 * d ^ 2 + 800 * d ^ 4) / 25) /
      ((2 * ((m : ℝ) + d)) ^ 2 * (2 * ((m : ℝ) - d)) ^ 2 *
        (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1)) := by
    have ha : 1 / (2 * (m : ℝ) - 1) - 1 / (2 * (m : ℝ) + 1) =
        2 / ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1)) := by
      rw [div_sub_div 1 1 hm1.ne' hm2.ne']; congr 1; ring
    have hb : 1 / (2 * ((m : ℝ) + d)) ^ 2 + 1 / (2 * ((m : ℝ) - d)) ^ 2 =
        ((2 * ((m : ℝ) - d)) ^ 2 + (2 * ((m : ℝ) + d)) ^ 2) /
          ((2 * ((m : ℝ) + d)) ^ 2 * (2 * ((m : ℝ) - d)) ^ 2) := by
      rw [div_add_div 1 1 (pow_ne_zero 2 hp.ne') (pow_ne_zero 2 hq.ne')]; congr 1; ring
    rw [ha, hb, mul_div_assoc',
      div_sub_div _ _ (mul_ne_zero hm1.ne' hm2.ne')
        (mul_ne_zero (pow_ne_zero 2 hp.ne') (pow_ne_zero 2 hq.ne'))]
    congr 1 <;> ring
  rw [hident]
  refine div_nonneg ?_ hprod_pos.le
  have hlin_pos : 0 ≤ 9 * (m : ℝ) ^ 2 - 66 * d ^ 2 := by nlinarith
  positivity

private lemma sum_Icc_telescope_recip (k M : ℕ) (hkM : k ≤ M) :
    ∑ m ∈ Finset.Icc k M, (1 / (2 * (m : ℝ) - 1) - 1 / (2 * (m : ℝ) + 1)) =
      1 / (2 * (k : ℝ) - 1) - 1 / (2 * (M : ℝ) + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkM
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show k + (d + 1) = (k + d) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : k ≤ (k + d) + 1), ih (Nat.le_add_right k d)]
    push_cast; ring

private lemma card_Ico_filter_natAbs_ge (H k : ℕ) (hk1 : 1 ≤ k) (hkH : k ≤ H) :
    ((Finset.Ico (-(H : ℤ)) (H : ℤ)).filter (fun t ↦ k ≤ t.natAbs)).card = 2 * H - 2 * k + 1 := by
  have hdisj : Disjoint
      ((Finset.Ico (-(H : ℤ)) (H : ℤ)).filter (fun t ↦ k ≤ t.natAbs))
      (Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at ht1 ht2
    omega
  have hunion : ((Finset.Ico (-(H : ℤ)) (H : ℤ)).filter (fun t ↦ k ≤ t.natAbs)) ∪
      Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1) = Finset.Ico (-(H : ℤ)) (H : ℤ) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hcard_u := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard_u
  have hc1 : (Finset.Ico (-(H : ℤ)) (H : ℤ)).card = 2 * H := by
    rw [Int.card_Ico]; omega
  have hc2 : (Finset.Icc (-(k : ℤ) + 1) ((k : ℤ) - 1)).card = 2 * k - 1 := by
    rw [Int.card_Icc]; omega
  omega

/-- Strict Cleve et al. phase-estimation tail bound (`appendix.tex` eq. A.5): for $n \ge 1$,
$k \ge 1$, $\theta \in \mathbb{R}$, and $a = \mathrm{nearestPhaseInt}(n, \theta)$, the total
squared amplitude on modular offsets $t \in [-2^{n-1}, 2^{n-1})$ with $|t| \ge k$ is strictly
less than $1 / (2k - 1)$. -/
theorem sum_qpeShiftedAmplitude_tail_lt {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    let a := nearestPhaseInt n θ
    ∑ t ∈ (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter (fun t ↦ k ≤ t.natAbs),
      ‖qpeShiftedAmplitude n θ a t‖ ^ 2 < 1 / (2 * (k : ℝ) - 1) := by
  have _ : NeZero n := ⟨by omega⟩
  intro a
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have htotal := sum_norm_qpeShiftedAmplitude_Ico_eq_one hn θ a
    have h0_mem : (0 : ℤ) ∈ Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1)) := by
      simp only [Finset.mem_Ico]
      have hpos : (0 : ℤ) < 2 ^ (n - 1) := by positivity
      omega
    have hfilt : (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
        (fun t : ℤ ↦ 1 ≤ t.natAbs) =
        (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).erase 0 := by
      ext t; simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
      exact ⟨fun h ↦ ⟨by omega, h.1⟩, fun h ↦ ⟨h.2, by omega⟩⟩
    rw [hfilt]
    have hadd := Finset.add_sum_erase (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1)))
      (fun t ↦ ‖qpeShiftedAmplitude n θ a t‖ ^ 2) h0_mem
    rw [htotal] at hadd
    have h0_pos : 0 < ‖qpeShiftedAmplitude n θ a 0‖ ^ 2 := norm_qpeShiftedAmplitude_zero_pos hn θ
    norm_num; linarith
  · have hk_ge2 : 2 ≤ k := hk2
    by_cases hH : 2 ^ (n - 1) < k
    · have hemp : (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
          (fun t ↦ k ≤ t.natAbs) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro t ht
        simp only [Finset.mem_Ico] at ht
        have hlt_k : ((2 ^ (n - 1) : ℕ) : ℤ) < (k : ℤ) := by exact_mod_cast hH
        rw [Nat.cast_pow, Nat.cast_ofNat] at hlt_k
        omega
      rw [hemp, Finset.sum_empty]
      exact one_div_pos.mpr hk_pos
    · push Not at hH
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn_eq : n = 1 := by omega
        subst hn_eq; norm_num at hH; omega
      have hd_le : |(2 ^ n : ℝ) * θ - (a : ℝ)| ≤ 1 / 2 :=
        abs_two_pow_mul_sub_nearestPhaseInt_le n θ
      have hterm_le : ∀ (t : ℤ) (m : ℕ), 2 ≤ m →
          t ∈ Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1)) → m ≤ t.natAbs →
          ‖qpeShiftedAmplitude n θ a t‖ ^ 2 ≤ 1 / (2 * (m : ℝ) - 1) ^ 2 := by
        intro t m hm ht hmt
        simp only [Finset.mem_Ico] at ht
        let d : ℝ := (2 ^ n : ℝ) * θ - (a : ℝ)
        have hd_bounds := abs_le.mp hd_le
        have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have ht_abs : (m : ℝ) ≤ |(t : ℝ)| := by
          have h1 : (m : ℤ) ≤ |t| := by
            have : (m : ℤ) ≤ (t.natAbs : ℤ) := by exact_mod_cast hmt
            rwa [Int.natCast_natAbs] at this
          simpa using (Int.cast_le (R := ℝ)).mpr h1
        have ht_upper : |(t : ℝ)| ≤ (2 ^ (n - 1) : ℝ) := by
          rw [abs_le]
          exact ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2.le⟩
        have h2n_split : (2 ^ n : ℝ) = 2 * (2 ^ (n - 1) : ℝ) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        have hw_lo : (m : ℝ) - 1 / 2 ≤ |d + (t : ℝ)| := by
          rcases le_total 0 (t : ℝ) with ht0 | ht0
          · rw [abs_of_nonneg ht0] at ht_abs; rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos ht0] at ht_abs; rw [abs_of_nonpos (by linarith)]; linarith
        have hw_hi : |d + (t : ℝ)| ≤ (2 ^ (n - 1) : ℝ) + 1 / 2 := by
          have := abs_add_le d (t : ℝ); linarith
        have h2n_ge4 : (4 : ℝ) ≤ (2 ^ n : ℝ) := by
          have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
          exact_mod_cast this
        have hw0 : 0 < |d + (t : ℝ)| := by linarith
        have hwN : |d + (t : ℝ)| < (2 ^ n : ℝ) := by linarith
        have hgen := norm_qpeShiftedAmplitude_sq_le_general θ a t hw0 hwN
        dsimp only at hgen
        have hmin_ge : (m : ℝ) - 1 / 2 ≤
            min |d + (t : ℝ)| ((2 ^ n : ℝ) - |d + (t : ℝ)|) := by
          refine le_min hw_lo ?_
          have hm_le_H : (m : ℝ) ≤ (2 ^ (n - 1) : ℝ) := ht_abs.trans ht_upper
          linarith
        have h2min : 2 * (m : ℝ) - 1 ≤
            2 * min |d + (t : ℝ)| ((2 ^ n : ℝ) - |d + (t : ℝ)|) := by linarith
        have hm1_pos : 0 < 2 * (m : ℝ) - 1 := by linarith
        exact hgen.trans (one_div_le_one_div_of_le (sq_pos_of_pos hm1_pos)
          (pow_le_pow_left₀ hm1_pos.le h2min 2))
      by_cases hn_eq2 : n = 2
      · subst hn_eq2
        have hk_eq2 : k = 2 := by norm_num at hH; omega
        subst hk_eq2
        have hfilt2 : (Finset.Ico (-(2 ^ (2 - 1) : ℤ)) (2 ^ (2 - 1))).filter
            (fun t : ℤ ↦ 2 ≤ t.natAbs) = {-2} := by decide
        rw [hfilt2, Finset.sum_singleton]
        have hb := hterm_le (-2) 2 le_rfl (by decide) (by decide)
        linarith [show (1 / (2 * (2 : ℝ) - 1) ^ 2 : ℝ) < 1 / (2 * (2 : ℝ) - 1) by norm_num]
      · have hn3 : 3 ≤ n := by omega
        let M : ℕ := 2 ^ (n - 2)
        have hH_eq : 2 ^ (n - 1) = 2 * M := by
          dsimp [M]; rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
        have hHZ_eq : (2 ^ (n - 1) : ℤ) = 2 * (M : ℤ) := by
          have := congr_arg (Int.ofNat : ℕ → ℤ) hH_eq
          simpa [Nat.cast_pow, Nat.cast_mul] using this
        have hM_ge2 : 2 ≤ M := by
          dsimp [M]; exact le_trans (by norm_num : 2 ≤ 2 ^ 1)
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        by_cases hkM : M < k
        · have hcard : ((Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
              (fun t ↦ k ≤ t.natAbs)).card = 2 * (2 ^ (n - 1)) - 2 * k + 1 := by
            have hc := card_Ico_filter_natAbs_ge (2 ^ (n - 1)) k (by omega) hH
            simpa [Nat.cast_pow] using hc
          have hcard_lt : (((Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
              (fun t ↦ k ≤ t.natAbs)).card : ℝ) < 2 * (k : ℝ) - 1 := by
            have hnat : 2 * (2 ^ (n - 1)) - 2 * k + 1 < 2 * k - 1 := by omega
            have hcast : ((2 * (2 ^ (n - 1)) - 2 * k + 1 : ℕ) : ℝ) <
                ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            rw [hcard]
            have hrhs : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            linarith
          have hsum_le : ∑ t ∈ (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
                (fun t ↦ k ≤ t.natAbs), ‖qpeShiftedAmplitude n θ a t‖ ^ 2 ≤
              (((Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
                (fun t ↦ k ≤ t.natAbs)).card : ℝ) * (1 / (2 * (k : ℝ) - 1) ^ 2) := by
            calc ∑ t ∈ (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
                    (fun t ↦ k ≤ t.natAbs), ‖qpeShiftedAmplitude n θ a t‖ ^ 2
                ≤ ∑ _t ∈ (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
                    (fun t ↦ k ≤ t.natAbs), (1 / (2 * (k : ℝ) - 1) ^ 2) := by
                  refine Finset.sum_le_sum fun t ht ↦ ?_
                  simp only [Finset.mem_filter] at ht
                  exact hterm_le t k hk_ge2 ht.1 ht.2
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          calc ∑ t ∈ (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
                  (fun t ↦ k ≤ t.natAbs), ‖qpeShiftedAmplitude n θ a t‖ ^ 2
              ≤ (((Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
                  (fun t ↦ k ≤ t.natAbs)).card : ℝ) * (1 / (2 * (k : ℝ) - 1) ^ 2) := hsum_le
            _ < (2 * (k : ℝ) - 1) * (1 / (2 * (k : ℝ) - 1) ^ 2) :=
                mul_lt_mul_of_pos_right hcard_lt (by positivity)
            _ = 1 / (2 * (k : ℝ) - 1) := by field_simp [hk_pos.ne']
        · push Not at hkM
          let S_all := (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
            (fun t ↦ k ≤ t.natAbs)
          let S_mid := (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
            (fun t ↦ k ≤ t.natAbs ∧ t.natAbs ≤ M)
          let S_far := (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
            (fun t ↦ M + 1 ≤ t.natAbs)
          have hdisj : Disjoint S_mid S_far := by
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            simp only [S_mid, S_far, Finset.mem_filter] at ht1 ht2
            have h1 := ht1.2.2; have h2 := ht2.2; omega
          have hunion : S_mid ∪ S_far = S_all := by
            ext t
            simp only [S_mid, S_far, S_all, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
              · exact ⟨h1, h2⟩
              · exact ⟨h1, by omega⟩
            · rintro ⟨h1, h2⟩
              by_cases htM : t.natAbs ≤ M
              · exact Or.inl ⟨h1, h2, htM⟩
              · exact Or.inr ⟨h1, by omega⟩
          have hfar_lt : ∑ t ∈ S_far, ‖qpeShiftedAmplitude n θ a t‖ ^ 2 <
              1 / (2 * (M : ℝ) + 1) := by
            have hM1_le : M + 1 ≤ 2 ^ (n - 1) := by omega
            have hcard_far : S_far.card = 2 * (2 ^ (n - 1)) - 2 * (M + 1) + 1 := by
              have hc := card_Ico_filter_natAbs_ge (2 ^ (n - 1)) (M + 1) (by omega) hM1_le
              simpa [S_far, Nat.cast_pow] using hc
            have hcard_far_lt : (S_far.card : ℝ) < 2 * (M : ℝ) + 1 := by
              have hnat : 2 * (2 ^ (n - 1)) - 2 * (M + 1) + 1 < 2 * M + 1 := by omega
              rw [hcard_far]
              have hcast : ((2 * (2 ^ (n - 1)) - 2 * (M + 1) + 1 : ℕ) : ℝ) <
                  ((2 * M + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
              simpa [Nat.cast_add, Nat.cast_mul] using hcast
            have hM1_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
            calc ∑ t ∈ S_far, ‖qpeShiftedAmplitude n θ a t‖ ^ 2
                ≤ ∑ _t ∈ S_far, (1 / (2 * ((M + 1 : ℕ) : ℝ) - 1) ^ 2) := by
                  refine Finset.sum_le_sum fun t ht ↦ ?_
                  simp only [S_far, Finset.mem_filter] at ht
                  exact hterm_le t (M + 1) (by omega) ht.1 ht.2
              _ = (S_far.card : ℝ) * (1 / (2 * (M : ℝ) + 1) ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  congr 2; push_cast; ring
              _ < (2 * (M : ℝ) + 1) * (1 / (2 * (M : ℝ) + 1) ^ 2) :=
                  mul_lt_mul_of_pos_right hcard_far_lt (by positivity)
              _ = 1 / (2 * (M : ℝ) + 1) := by field_simp [hM1_pos.ne']
          have hmid_le : ∑ t ∈ S_mid, ‖qpeShiftedAmplitude n θ a t‖ ^ 2 ≤
              1 / (2 * (k : ℝ) - 1) - 1 / (2 * (M : ℝ) + 1) := by
            have hfib : S_mid = (Finset.Icc k M).biUnion (fun m ↦ {(m : ℤ), -(m : ℤ)}) := by
              ext t
              simp only [S_mid, Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion,
                Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨_, hkt, htM⟩
                exact ⟨t.natAbs, ⟨hkt, htM⟩, by omega⟩
              · rintro ⟨m, ⟨hkm, hmM⟩, rfl | rfl⟩
                · refine ⟨?_, by omega, by omega⟩
                  rw [hHZ_eq]; omega
                · refine ⟨?_, by omega, by omega⟩
                  rw [hHZ_eq]; omega
            have hpdisj : Set.PairwiseDisjoint (↑(Finset.Icc k M) : Set ℕ)
                (fun m : ℕ ↦ ({(m : ℤ), -(m : ℤ)} : Finset ℤ)) := by
              intro m₁ hm₁ m₂ hm₂ hne
              change Disjoint ({(m₁ : ℤ), -(m₁ : ℤ)} : Finset ℤ) {(m₂ : ℤ), -(m₂ : ℤ)}
              rw [Finset.disjoint_left]
              intro t ht1 ht2
              simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
              omega
            rw [hfib, Finset.sum_biUnion hpdisj, ← sum_Icc_telescope_recip k M hkM]
            refine Finset.sum_le_sum fun m hm ↦ ?_
            simp only [Finset.mem_Icc] at hm
            have hm2 : 2 ≤ m := le_trans hk_ge2 hm.1
            have hne_neg : (m : ℤ) ≠ -(m : ℤ) := by omega
            rw [Finset.sum_pair hne_neg]
            let d : ℝ := (2 ^ n : ℝ) * θ - (a : ℝ)
            have hd_bounds := abs_le.mp hd_le
            have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
            have hmM_R : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm.2
            have hMR_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
            have h2n_eq_4M : (2 ^ n : ℝ) = 4 * (M : ℝ) := by
              have hnat : 2 ^ n = 4 * M := by
                change 2 ^ n = 4 * 2 ^ (n - 2)
                rw [show 2 ^ n = 2 ^ ((n - 2) + 2) by congr 1; omega, pow_add]; ring
              simpa [Nat.cast_pow, Nat.cast_mul] using congr_arg (Nat.cast : ℕ → ℝ) hnat
            have hw_pos_eq : |(2 ^ n : ℝ) * θ - (a : ℝ) + ((m : ℤ) : ℝ)| = (m : ℝ) + d := by
              change |d + ((m : ℤ) : ℝ)| = (m : ℝ) + d
              push_cast; rw [abs_of_pos (by linarith)]; ring
            have hw_neg_eq :
                |(2 ^ n : ℝ) * θ - (a : ℝ) + (((-(m : ℤ) : ℤ) : ℝ))| = (m : ℝ) - d := by
              rw [show (2 ^ n : ℝ) * θ - (a : ℝ) + (((-(m : ℤ) : ℤ) : ℝ)) = -((m : ℝ) - d) by
                dsimp [d]; push_cast; ring, abs_neg, abs_of_pos (by linarith)]
            have hb_pos : ‖qpeShiftedAmplitude n θ a (m : ℤ)‖ ^ 2 ≤
                (16 / 25 : ℝ) * (1 / (2 * ((m : ℝ) + d)) ^ 2) := by
              have haux := (norm_qpeShiftedAmplitude_sq_le_aux (n := n) θ a (m : ℤ)
                (by rw [hw_pos_eq]; linarith) (by rw [hw_pos_eq, h2n_eq_4M]; linarith)).2
                (by rw [hw_pos_eq, h2n_eq_4M]; linarith)
              rwa [hw_pos_eq] at haux
            have hb_neg : ‖qpeShiftedAmplitude n θ a (-(m : ℤ))‖ ^ 2 ≤
                (16 / 25 : ℝ) * (1 / (2 * ((m : ℝ) - d)) ^ 2) := by
              have haux := (norm_qpeShiftedAmplitude_sq_le_aux (n := n) θ a (-(m : ℤ))
                (by rw [hw_neg_eq]; linarith) (by rw [hw_neg_eq, h2n_eq_4M]; linarith)).2
                (by rw [hw_neg_eq, h2n_eq_4M]; linarith)
              rwa [hw_neg_eq] at haux
            calc ‖qpeShiftedAmplitude n θ a (m : ℤ)‖ ^ 2 +
                    ‖qpeShiftedAmplitude n θ a (-(m : ℤ))‖ ^ 2
                ≤ (16 / 25 : ℝ) * (1 / (2 * ((m : ℝ) + d)) ^ 2 +
                    1 / (2 * ((m : ℝ) - d)) ^ 2) := by linarith
              _ ≤ 1 / (2 * (m : ℝ) - 1) - 1 / (2 * (m : ℝ) + 1) := pair_shifted_bound_le hd_le hm2
          change ∑ t ∈ S_all, ‖qpeShiftedAmplitude n θ a t‖ ^ 2 < 1 / (2 * (k : ℝ) - 1)
          rw [← hunion, Finset.sum_union hdisj]
          linarith

end Papers.arxiv_2104_11396
