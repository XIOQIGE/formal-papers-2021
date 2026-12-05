module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anbang Wu, Gushu Li, Yufei Ding, Yuan Xie,
   "Mitigating Noise-Induced Gradient Vanishing in Variational Quantum Algorithm Training",
   arXiv:2111.13209, https://arxiv.org/abs/2111.13209. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13209.TruncatedCost
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Example 3.1, Counterexamples, and Non-Degenerate Witnesses

This module proves **Example 3.1** (`main.tex:345-348`), explicit standard-Lean-axioms
counterexamples to the literal constants stated in Proposition 3.2 (`prop:gradc1`,
`main.tex`, lines 358–362) and Theorem 3.1 (`theo:large_gradient`,
`main.tex:403-406`), and a non-degenerate joint-hypothesis witness for the repaired theorems in
`Papers.arxiv_2111_13209.TruncatedCost`:

* `example_measurement_truncation`: **Example 3.1** (`main.tex:345-348`).
* `prop_gradc1_literal_counterexample_neg_eigenval`: `n = 1, L = 1` counterexample with a negative
  eigenvalue showing that `max_{i ∈ S} λ_i` makes the literal Proposition 3.2 RHS negative.
* `prop_gradc1_literal_counterexample_nonneg_eigenval`: `n = 2, L = 1, q = 1/10` counterexample
  with nonnegative eigenvalues disproving the literal `√(2^{n+1} - 2) q^{L+1}` Proposition 3.2 RHS.
* `mitigating_gradient_vanishing_literal_counterexample`: `n = 2, L = 4, L_0 = 1, q = 10^{-4}`
  counterexample disproving the literal `s / q^{L+1}` Theorem 3.1 bound for `equ:uni_def`.
* `mitigating_gradient_vanishing_witness`: non-degenerate `n = 2, L = 4, q = 1/10` witness
  satisfying all hypotheses of the repaired Theorem 3.1 and Proposition 3.2 with strictly positive
  amplification constant `s'` and nonzero gradients.
-/

namespace Papers.arxiv_2111_13209

open Cslib.Quantum Cslib.BitString
open scoped ComplexOrder Matrix

public section

/-- **Example 3.1 (`main.tex:345-348`, Measurement result truncation)**:
For `O_1 = 0.8 |00⟩⟨00| + 0.2 |11⟩⟨11|`, `O_2 = |00⟩⟨00| + |11⟩⟨11|`, and
`ρ = 0.7 |00⟩⟨00| + 0.26 |11⟩⟨11| + 0.04 |01⟩⟨01|`, `ρ` is a valid density matrix,
`Tr(ρ O_1) = 0.612`, `Tr(ρ O_2) = 0.96`, `C_1 = 0.6375`, and changing the out-of-subspace
`01` probability leaves `C_1` unchanged. -/
theorem example_measurement_truncation :
    let b00 : QubitBasis 2 := ![false, false]
    let b11 : QubitBasis 2 := ![true, true]
    let b01 : QubitBasis 2 := ![false, true]
    let P00 := pureState (EuclideanSpace.single b00 (1 : ℂ))
    let P11 := pureState (EuclideanSpace.single b11 (1 : ℂ))
    let P01 := pureState (EuclideanSpace.single b01 (1 : ℂ))
    let O₁ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
      ((4 / 5 : ℝ) : ℂ) • P00 + ((1 / 5 : ℝ) : ℂ) • P11
    let O₂ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ := P00 + P11
    let ρ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ :=
      ((7 / 10 : ℝ) : ℂ) • P00 + ((13 / 50 : ℝ) : ℂ) • P11 + ((1 / 25 : ℝ) : ℂ) • P01
    IsDensityMatrix ρ ∧
    (ρ * O₁).trace.re = 153 / 250 ∧
    (ρ * O₂).trace.re = 24 / 25 ∧
    cost1State O₁ O₂ ρ = 51 / 80 ∧
    ∀ p01 : ℝ,
      cost1State O₁ O₂ (((7 / 10 : ℝ) : ℂ) • P00 + ((13 / 50 : ℝ) : ℂ) • P11 +
        (p01 : ℂ) • P01) = 51 / 80 := by
  intro b00 b11 b01 P00 P11 P01 O₁ O₂ ρ
  have h00_11 : b00 ≠ b11 := fun h ↦ Bool.false_ne_true (congrFun h 0)
  have h01_00 : b01 ≠ b00 := fun h ↦ Bool.false_ne_true (congrFun h 1).symm
  have h01_11 : b01 ≠ b11 := fun h ↦ Bool.false_ne_true (congrFun h 0)
  have htr_single : ∀ x y : QubitBasis 2,
      (pureState (EuclideanSpace.single x (1 : ℂ)) *
        pureState (EuclideanSpace.single y (1 : ℂ))).trace =
      if x = y then 1 else 0 := by
    intro x y
    rw [pureState_euclideanSingle x, pureState_euclideanSingle y, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases h1 : x = a ∧ x = b
      · have hy : ¬(y = b ∧ y = a) := fun ⟨h2, _⟩ ↦ hxy (h1.2.trans h2.symm)
        simp [h1, hy]
      · simp [h1]
  have htrP : ∀ x : QubitBasis 2, (pureState (EuclideanSpace.single x (1 : ℂ))).trace = 1 := by
    intro x
    rw [pureState_euclideanSingle x, Matrix.trace_single_eq_same]
  have hdens : IsDensityMatrix ρ := by
    constructor
    · refine ((posSemidef_pureState _).smul ?_).add ((posSemidef_pureState _).smul ?_) |>.add
        ((posSemidef_pureState _).smul ?_)
      · rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by norm_num, rfl⟩
      · rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by norm_num, rfl⟩
      · rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by norm_num, rfl⟩
    · simp only [ρ, P00, P11, P01, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htrP, mul_one]
      norm_num
  have hgen : ∀ p01 : ℝ,
      ((((7 / 10 : ℝ) : ℂ) • P00 + ((13 / 50 : ℝ) : ℂ) • P11 + (p01 : ℂ) • P01) * O₁).trace.re =
        153 / 250 ∧
      ((((7 / 10 : ℝ) : ℂ) • P00 + ((13 / 50 : ℝ) : ℂ) • P11 + (p01 : ℂ) • P01) * O₂).trace.re =
        24 / 25 := by
    intro p01
    constructor
    · simp only [O₁, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, P00, P11, P01, htr_single,
        ↓reduceIte, h00_11, h00_11.symm, h01_00, h01_11]
      norm_num
    · simp only [O₂, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, P00, P11, P01, htr_single,
        ↓reduceIte, h00_11, h00_11.symm, h01_00, h01_11]
      norm_num
  refine ⟨hdens, (hgen (1 / 25)).1, (hgen (1 / 25)).2, ?_, ?_⟩
  · rw [cost1State_eq_div, (hgen (1 / 25)).1, (hgen (1 / 25)).2]
    norm_num
  · intro p01
    rw [cost1State_eq_div, (hgen p01).1, (hgen p01).2]
    norm_num

section InvolutiveExp

open scoped Matrix.Norms.Operator

/-- Explicit exponential formula `exp(-i t P) = cos(t) I - i sin(t) P` for any involutive
matrix `P` (`P * P = 1`). -/
private theorem exp_neg_I_smul_involutive {n : ℕ}
    {P : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hP2 : P * P = 1) (t : ℝ) :
    NormedSpace.exp ((-Complex.I) • ((t : ℂ) • P)) =
      (Real.cos t : ℂ) • (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) -
        (Complex.I * Real.sin t) • P := by
  let _ : CompleteSpace (Matrix (QubitBasis n) (QubitBasis n) ℂ) := Matrix.linftyOpCompleteSpace
  let F : ℝ → Matrix (QubitBasis n) (QubitBasis n) ℂ := fun u ↦
    (Real.cos u : ℂ) • 1 - (Complex.I * Real.sin u) • P
  let H : ℝ → Matrix (QubitBasis n) (QubitBasis n) ℂ := fun u ↦
    NormedSpace.exp (u • (Complex.I • P)) * F u
  have hH0 : H 0 = 1 := by simp [H, F]
  have hderiv : ∀ u : ℝ, HasDerivAt H 0 u := by
    intro u
    have hE : HasDerivAt (fun v : ℝ ↦ NormedSpace.exp (v • (Complex.I • P)))
        (NormedSpace.exp (u • (Complex.I • P)) * (Complex.I • P)) u :=
      hasDerivAt_exp_smul_const (Complex.I • P) u
    have hF : HasDerivAt F
        ((-Real.sin u : ℂ) • 1 - (Complex.I * Real.cos u) • P) u := by
      have hc : HasDerivAt (fun v : ℝ ↦ (Real.cos v : ℂ)) (-(Real.sin u : ℂ)) u := by
        simpa using (Real.hasDerivAt_cos u).ofReal_comp
      have hs : HasDerivAt (fun v : ℝ ↦ Complex.I * (Real.sin v : ℂ))
          (Complex.I * (Real.cos u : ℂ)) u := by
        simpa using ((Real.hasDerivAt_sin u).ofReal_comp).const_mul Complex.I
      exact (hc.smul_const (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ)).sub (hs.smul_const P)
    have hmul := hE.mul hF
    have hzero :
        NormedSpace.exp (u • (Complex.I • P)) * (Complex.I • P) * F u +
          NormedSpace.exp (u • (Complex.I • P)) *
            ((-Real.sin u : ℂ) • 1 - (Complex.I * Real.cos u) • P) = 0 := by
      have hcalc :
          (Complex.I • P) * F u + ((-Real.sin u : ℂ) • 1 - (Complex.I * Real.cos u) • P) = 0 := by
        simp only [F, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hP2,
          smul_smul]
        ext y z
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply]
        have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination
          -(Real.sin u : ℂ) * (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) y z * hi
      rw [Matrix.mul_assoc, ← Matrix.mul_add, hcalc, Matrix.mul_zero]
    rwa [hzero] at hmul
  have hHt : H t = 1 := by
    have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) t 0
    rw [hconst, hH0]
  have hneg : (-Complex.I) • ((t : ℂ) • P) = -(t • (Complex.I • P)) := by
    rw [← Complex.coe_smul, neg_smul, smul_comm]
  have hinv : NormedSpace.exp ((-Complex.I) • ((t : ℂ) • P)) *
      NormedSpace.exp (t • (Complex.I • P)) = 1 := by
    rw [hneg]
    exact Matrix.exp_neg_mul_exp _
  calc
    NormedSpace.exp ((-Complex.I) • ((t : ℂ) • P))
      = NormedSpace.exp ((-Complex.I) • ((t : ℂ) • P)) * 1 := (Matrix.mul_one _).symm
    _ = NormedSpace.exp ((-Complex.I) • ((t : ℂ) • P)) * H t := by rw [hHt]
    _ = (NormedSpace.exp ((-Complex.I) • ((t : ℂ) • P)) *
          NormedSpace.exp (t • (Complex.I • P))) * F t := by
        simp only [H, Matrix.mul_assoc]
    _ = 1 * F t := by rw [hinv]
    _ = F t := Matrix.one_mul _

end InvolutiveExp

/-- Additivity of `pauliWeight`. -/
private theorem pauliWeight_add {n : ℕ}
    (A B : Matrix (QubitBasis n) (QubitBasis n) ℂ) (p : NonIdPauli n) :
    pauliWeight (A + B) p = pauliWeight A p + pauliWeight B p := by
  rw [pauliWeight_apply, pauliWeight_apply, pauliWeight_apply, pauliCoeff_apply,
    pauliCoeff_apply, pauliCoeff_apply, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
    add_div]

/-- Non-identity Pauli weight of the identity matrix vanishes. -/
private theorem pauliWeight_one {n : ℕ} (p : NonIdPauli n) :
    pauliWeight (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) p = 0 := by
  rw [pauliWeight_apply, pauliCoeff_apply, Matrix.one_mul, trace_hermPauliString n p.1]
  simp [p.2]

/-- **Counterexample (a) to the literal statement of Proposition 3.2 (`prop:gradc1`,
`main.tex:358-362`, negative eigenvalue)**:
On `n = 1, L = 1`, `O = diag(-10, 0)`, `S = {|0⟩}`, `H_{11} = σ_X`, `ρ_0 = |0⟩⟨0|`, and
physical depolarizing noise `q = 1/2`, we have `|Tr(O_2 ρ_1)| ≥ |Tr(O_2)/2|` and
`∂_{θ} C_1 = 0`, whereas the literal `max_{i ∈ S} λ_i` formula produces a strictly negative
upper bound `√(2^{1+1} - 2) * h * q^{1+1} < 0`. -/
theorem prop_gradc1_literal_counterexample_neg_eigenval :
    ∃ (c : NoisyVQC 1 1 1) (O : Matrix (QubitBasis 1) (QubitBasis 1) ℂ)
      (hO : O.IsHermitian) (S : Finset (QubitBasis 1)) (hS : S.Nonempty)
      (θ : Fin 1 → Fin 1 → ℝ),
      c.noise.IsPhysical ∧
      0 < c.noise.noiseParam ∧ c.noise.noiseParam < 1 ∧
      |(subspaceObs2 hO S).trace.re / (2 ^ 1 : ℝ)| ≤
        |(c.outputState θ * subspaceObs2 hO S).trace.re| ∧
      deriv (fun t ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (updateParam θ 0 0 t))
        (θ 0 0) = 0 ∧
      ¬(deriv (fun t ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (updateParam θ 0 0 t))
          (θ 0 0) ≤
        Real.sqrt ((2 ^ (1 + 1) : ℝ) - 2) *
          ((‖pauliWeightVec (subspaceObs1 hO S)‖ / ((subspaceObs2 hO S).trace.re / (2 ^ 1 : ℝ)) +
            S.sup' hS (fun i ↦ hO.eigenvalues i) *
              (‖pauliWeightVec (subspaceObs2 hO S)‖ /
                ((subspaceObs2 hO S).trace.re / (2 ^ 1 : ℝ)) ^ 2)) *
            (observableRank ((c.layers 0).H 0) : ℝ) * ‖pauliWeight ((c.layers 0).H 0)‖) *
          c.noise.noiseParam ^ (1 + 1)) := by
  let b0 : QubitBasis 1 := fun _ ↦ false
  let d : QubitBasis 1 → ℝ := fun x ↦ if x 0 then 0 else -10
  have hd : Function.Injective d := by
    intro x y hxy
    ext k; fin_cases k
    cases hx : x 0 <;> cases hy : y 0 <;> simp [d, hx, hy] at hxy ⊢
  let O : Matrix (QubitBasis 1) (QubitBasis 1) ℂ := Matrix.diagonal fun x ↦ (d x : ℂ)
  have hO : O.IsHermitian := by
    dsimp only [O]
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext x y; by_cases h : x = y <;> simp [h]
  rcases diagonal_injective_eigensystem d hd with ⟨σ, hσ_val, hσ_pure⟩
  let i₀ := σ.symm b0
  let S : Finset (QubitBasis 1) := {i₀}
  have hS : S.Nonempty := Finset.singleton_nonempty i₀
  have hσi0 : σ i₀ = b0 := σ.apply_symm_apply b0
  have hlam0 : hO.eigenvalues i₀ = -10 := by
    rw [hσ_val i₀, hσi0]; simp [d, b0]
  have hP0 : pureState (hO.eigenvectorBasis i₀) =
      pureState (EuclideanSpace.single b0 (1 : ℂ)) := by
    rw [hσ_pure i₀, hσi0]
  have hO₂ : subspaceObs2 hO S = pureState (EuclideanSpace.single b0 (1 : ℂ)) := by
    rw [subspaceObs2_eq_sum]; simp [S, hP0]
  have hO₁ : subspaceObs1 hO S = ((-10 : ℝ) : ℂ) • subspaceObs2 hO S := by
    rw [subspaceObs1_eq_sum, Finset.sum_singleton, hlam0, hP0, hO₂]
  let pX : PauliIndex 1 := (fun _ ↦ true, fun _ ↦ false)
  let pZ : PauliIndex 1 := (fun _ ↦ false, fun _ ↦ true)
  let X₁ := hermPauliString 1 pX
  let Z₁ := hermPauliString 1 pZ
  let p : LocalPauliParams :=
    { qX := 1 / 8, qY := 1 / 8, qZ := 1 / 8
      qX_nonneg := by norm_num, qY_nonneg := by norm_num, qZ_nonneg := by norm_num
      sum_le_one := by norm_num }
  let layer : VQCLayer 1 1 :=
    { H := fun _ ↦ X₁, R := fun _ ↦ 0
      isHermitian_H := fun _ ↦ hermPauliString_isHermitian 1 pX
      isHermitian_R := fun _ ↦ Matrix.isHermitian_zero }
  let ket0 : EuclideanSpace ℂ (QubitBasis 1) := EuclideanSpace.single b0 (1 : ℂ)
  have hket0 : ‖ket0‖ = 1 := by simp [ket0]
  let ρ₀ := pureState ket0
  let c : NoisyVQC 1 1 1 :=
    { layers := fun _ ↦ layer, noise := p, initState := ρ₀
      isDensityMatrix_initState := isDensityMatrix_pureState hket0 }
  have hρ₀_eq : ρ₀ = ((2 : ℂ)⁻¹) • ((1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) + Z₁) := by
    rw [show ρ₀ = Matrix.single b0 b0 (1 : ℂ) from pureState_euclideanSingle b0]
    ext y z
    simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Z₁,
      hermPauliString_apply, Fin.prod_univ_one]
    cases hy : y 0 <;> cases hz : z 0
    · have hy0 : y = b0 := by ext i; fin_cases i; exact hy
      have hz0 : z = b0 := by ext i; fin_cases i; exact hz
      subst hy0; subst hz0; simp [pZ, pauliZ_apply]; norm_num
    · have hyz : y ≠ z := fun h ↦ Bool.false_ne_true (hy.symm.trans ((congrFun h 0).trans hz))
      have hz0 : b0 ≠ z := fun h ↦ Bool.false_ne_true ((congrFun h 0).trans hz)
      simp [pZ, Matrix.one_apply_ne hyz, pauliZ_apply, hz0]
    · have hyz : y ≠ z := fun h ↦ Bool.false_ne_true (hz.symm.trans ((congrFun h 0).symm.trans hy))
      have hy0 : b0 ≠ y := fun h ↦ Bool.false_ne_true ((congrFun h 0).trans hy)
      simp [pZ, Matrix.one_apply_ne hyz, pauliZ_apply, hy0]
    · have hyz : y = z := by ext i; fin_cases i; change y 0 = z 0; rw [hy, hz]
      have hy0 : b0 ≠ y := fun h ↦ Bool.false_ne_true ((congrFun h 0).trans hy)
      subst hyz
      simp [pZ, pauliZ_apply, hy0]
  have hO₂_eq : subspaceObs2 hO S = ((2 : ℂ)⁻¹) • (1 + Z₁) := by
    rw [hO₂]; exact hρ₀_eq
  have hρ1_0 : c.outputState (fun _ _ ↦ 0) =
      ((2 : ℂ)⁻¹) • (1 + ((1 / 2 : ℝ) : ℂ) • Z₁) := by
    have hU0 : layer.unitary (fun _ ↦ 0) = 1 := by
      rw [VQCLayer.unitary_eq_exp, VQCLayer.generator_eq_sum]
      simp [layer]
    have happly0 : layer.apply (fun _ ↦ 0) ρ₀ = ρ₀ := by
      rw [VQCLayer.apply_eq_conj, hU0]
      simp
    have hst : c.outputState (fun _ _ ↦ 0) = localPauliChannel 1 p ρ₀ := by
      rw [c.outputState_eq_stateAt, c.stateAt_succ, c.stateAt_zero, c.noisyLayer_eq_channel]
      change localPauliChannel 1 p (layer.apply (fun _ ↦ 0) ρ₀) = localPauliChannel 1 p ρ₀
      rw [happly0]
    rw [hst, hρ₀_eq, localPauliChannel_smul, localPauliChannel_add,
      show (1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) = hermPauliString 1 (0, 0) from
        (hermPauliString_zero 1).symm,
      localPauliChannel_hermPauliString, localPauliChannel_hermPauliString]
    have he0 : ∏ k : Fin 1, p.eigenval (((0, 0) : PauliIndex 1).1 k) (((0, 0) : PauliIndex 1).2 k) =
        1 := by
      change ∏ _k : Fin 1, p.eigenval false false = 1
      simp [LocalPauliParams.eigenval_ff]
    have heZ : ∏ k : Fin 1, p.eigenval (pZ.1 k) (pZ.2 k) = 1 / 2 := by
      simp [pZ, LocalPauliParams.eigenval_ft, p]; norm_num
    rw [he0, heZ, Complex.ofReal_one, one_smul, hermPauliString_zero]
  have hpZ_ne : pZ ≠ (0, 0) :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.snd h) 0).symm
  have hpX_ne : pX ≠ (0, 0) :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0).symm
  have htr_O2_0 : (c.outputState (fun _ _ ↦ 0) * subspaceObs2 hO S).trace.re = 3 / 4 := by
    rw [hρ1_0, hO₂_eq]
    have h1 : ((1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ)).trace = 2 := by
      rw [trace_one_qubitBasis]; norm_num
    have hZ0 : Z₁.trace = 0 := by rw [trace_hermPauliString 1 pZ]; simp [hpZ_ne]
    have hZ2 : Z₁ * Z₁ = 1 := hermPauliString_mul_self 1 pZ
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hZ2, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, h1, hZ0]
    norm_num
  have htr_O2_tr : (subspaceObs2 hO S).trace.re / (2 ^ 1 : ℝ) = 1 / 2 := by
    rw [trace_subspaceObs2_re]; simp [S]
  have hden0 : |(subspaceObs2 hO S).trace.re / (2 ^ 1 : ℝ)| ≤
      |(c.outputState (fun _ _ ↦ 0) * subspaceObs2 hO S).trace.re| := by
    rw [htr_O2_tr, htr_O2_0]; norm_num
  have hderiv0 :
      deriv (fun t ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S)
        (updateParam (fun _ _ ↦ 0) 0 0 t)) 0 = 0 := by
    have hne : (c.outputState (fun _ _ ↦ 0) * subspaceObs2 hO S).trace.re ≠ 0 := by
      rw [htr_O2_0]; norm_num
    have hcont := (c.hasDerivAt_trace_mul_re (subspaceObs2 hO S) (fun _ _ ↦ 0) 0 0).continuousAt
    have hev : ∀ᶠ t in nhds (0 : ℝ),
        c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S)
          (updateParam (fun _ _ ↦ 0) 0 0 t) = -10 := by
      have hne' : (c.outputState (updateParam (fun _ _ ↦ 0) 0 0 0) *
          subspaceObs2 hO S).trace.re ≠ 0 := by
        simpa [updateParam_self] using hne
      filter_upwards [hcont.eventually_ne hne'] with t ht
      rw [c.cost1_eq_cost1State, cost1State_eq_div, hO₁, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul,
        ← ofReal_trace_mul_re (c.isDensityMatrix_outputState _).posSemidef.isHermitian
          (isHermitian_subspaceObs2 hO S),
        ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, mul_div_cancel_right₀ _ ht]
    have hconst : HasDerivAt (fun _ : ℝ ↦ (-10 : ℝ)) 0 0 := hasDerivAt_const 0 (-10 : ℝ)
    exact (hconst.congr_of_eventuallyEq hev).deriv
  have hw2_norm : ‖pauliWeightVec (subspaceObs2 hO S)‖ = 1 / 2 := by
    have hw_eq : ∀ q : NonIdPauli 1,
        pauliWeight (subspaceObs2 hO S) q = (1 / 2 : ℝ) * (if pZ = q.1 then 1 else 0) := by
      intro q
      rw [hO₂_eq, show ((2 : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) by norm_num, pauliWeight_real_smul,
        pauliWeight_add, pauliWeight_one, zero_add, pauliWeight_hermPauliString]
    have hsq : ‖pauliWeightVec (subspaceObs2 hO S)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [Finset.sum_eq_single (⟨pZ, hpZ_ne⟩ : NonIdPauli 1)]
      · rw [pauliWeightVec_apply, hw_eq]; simp
      · intro q _ hq
        have hq' : pZ ≠ q.1 := fun h ↦ hq (Subtype.ext h.symm)
        rw [pauliWeightVec_apply, hw_eq]; simp [hq']
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg (pauliWeightVec (subspaceObs2 hO S))]
  have hw1_norm : ‖pauliWeightVec (subspaceObs1 hO S)‖ = 5 := by
    have heq : pauliWeightVec (subspaceObs1 hO S) =
        (-10 : ℝ) • pauliWeightVec (subspaceObs2 hO S) := by
      ext q
      rw [pauliWeightVec_apply, PiLp.smul_apply, smul_eq_mul, pauliWeightVec_apply,
        hO₁, pauliWeight_real_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, hw2_norm]
    norm_num
  have hrank : observableRank X₁ = 1 := observableRank_hermPauliString hpX_ne
  have hinf : ‖pauliWeight X₁‖ = 1 := norm_pauliWeight_hermPauliString hpX_ne
  have hq : p.noiseParam = 1 / 2 := by
    rw [LocalPauliParams.noiseParam_eq]; dsimp [p]; norm_num
  have hphys : p.IsPhysical := by
    rw [LocalPauliParams.isPhysical_iff]; dsimp [p]; norm_num
  refine ⟨c, O, hO, S, hS, fun _ _ ↦ 0, hphys, by rw [show c.noise = p from rfl, hq]; norm_num,
    by rw [show c.noise = p from rfl, hq]; norm_num, hden0, hderiv0, ?_⟩
  rw [hderiv0, hw1_norm, hw2_norm, htr_O2_tr]
  have hsup : S.sup' hS (fun i ↦ hO.eigenvalues i) = -10 := by
    simp [S, hlam0]
  rw [hsup]
  change ¬(0 ≤ Real.sqrt ((2 ^ (1 + 1) : ℝ) - 2) *
    ((5 / (1 / 2) + -10 * (1 / 2 / (1 / 2) ^ 2)) *
      (observableRank X₁ : ℝ) * ‖pauliWeight X₁‖) * p.noiseParam ^ (1 + 1))
  rw [hrank, hinf, hq]
  have hsqrt_pos : 0 < Real.sqrt ((2 ^ (1 + 1) : ℝ) - 2) := by
    rw [Real.sqrt_pos]; norm_num
  intro hle
  push_cast at hle
  have hcoeff : ((5 / (1 / 2) + -10 * (1 / 2 / (1 / 2) ^ 2)) * (1 : ℝ) * 1) *
      (1 / 2 : ℝ) ^ (1 + 1) = -5 / 2 := by norm_num
  have hneg : Real.sqrt ((2 ^ (1 + 1) : ℝ) - 2) *
      ((5 / (1 / 2) + -10 * (1 / 2 / (1 / 2) ^ 2)) * (1 : ℝ) * 1) *
      (1 / 2 : ℝ) ^ (1 + 1) = Real.sqrt ((2 ^ (1 + 1) : ℝ) - 2) * (-5 / 2) := by
    rw [mul_assoc, hcoeff]
  rw [hneg] at hle
  linarith [mul_neg_of_pos_of_neg hsqrt_pos (by norm_num : (-5 / 2 : ℝ) < 0)]

/-! ### Two-qubit closed-form noisy VQC family -/

private abbrev pXI2 : PauliIndex 2 := (![true, false], ![false, false])
private abbrev pZI2 : PauliIndex 2 := (![false, false], ![true, false])
private abbrev pIZ2 : PauliIndex 2 := (![false, false], ![false, true])
private abbrev pZZ2 : PauliIndex 2 := (![false, false], ![true, true])
private abbrev pYI2 : PauliIndex 2 := (![true, false], ![true, false])
private abbrev pYZ2 : PauliIndex 2 := (![true, false], ![true, true])

/-- Multiplication helper for 2-qubit Hermitian Pauli strings. -/
private theorem hermPauliString2_mul (A B C : PauliIndex 2) (c0 : ℂ)
    (h0 : ∀ y0 z0, (∑ w0 : Bool, singlePauli (A.1 0) (A.2 0) y0 w0 *
        singlePauli (B.1 0) (B.2 0) w0 z0) = c0 * singlePauli (C.1 0) (C.2 0) y0 z0)
    (h1 : ∀ y1 z1, (∑ w1 : Bool, singlePauli (A.1 1) (A.2 1) y1 w1 *
        singlePauli (B.1 1) (B.2 1) w1 z1) = singlePauli (C.1 1) (C.2 1) y1 z1) :
    hermPauliString 2 A * hermPauliString 2 B = c0 • hermPauliString 2 C := by
  ext y z
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hermPauliString_apply, Fin.prod_univ_two]
  have hsum : ∑ w : QubitBasis 2, hermPauliString 2 A y w * hermPauliString 2 B w z =
      (∑ w0 : Bool, singlePauli (A.1 0) (A.2 0) (y 0) w0 *
        singlePauli (B.1 0) (B.2 0) w0 (z 0)) *
      (∑ w1 : Bool, singlePauli (A.1 1) (A.2 1) (y 1) w1 *
        singlePauli (B.1 1) (B.2 1) w1 (z 1)) := by
    let e : (Bool × Bool) ≃ QubitBasis 2 :=
      { toFun := fun ab ↦ ![ab.1, ab.2]
        invFun := fun f ↦ (f 0, f 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun f ↦ by ext k; fin_cases k <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w0 _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w1 _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, hermPauliString_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hsum, h0 (y 0) (z 0), h1 (y 1) (z 1)]
  ring

/-- `|00⟩⟨00| = (1/4)(I + Z⊗I + I⊗Z + Z⊗Z)`. -/
private theorem pureState_b00_eq :
    pureState (EuclideanSpace.single (![false, false] : QubitBasis 2) (1 : ℂ)) =
      ((4 : ℂ)⁻¹) • ((1 : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) +
        hermPauliString 2 pZI2 + hermPauliString 2 pIZ2 + hermPauliString 2 pZZ2) := by
  rw [pureState_euclideanSingle]
  ext y z
  simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    hermPauliString_apply, Fin.prod_univ_two, pZI2, pIZ2, pZZ2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    singlePauli_ff, singlePauli_ft]
  by_cases hyz : y = z
  · subst hyz
    cases hy0 : y 0 <;> cases hy1 : y 1
    · have hyb : y = ![false, false] := by ext k; fin_cases k <;> simp [hy0, hy1]
      subst hyb; simp [pauliZ_apply]; norm_num
    · have hnb : (![false, false] : QubitBasis 2) ≠ y := fun h ↦ by
        have h1 := congrFun h 1; simp [hy1] at h1
      simp [hnb, pauliZ_apply]
    · have hnb : (![false, false] : QubitBasis 2) ≠ y := fun h ↦ by
        have h0 := congrFun h 0; simp [hy0] at h0
      simp [hnb, pauliZ_apply]
    · have hnb : (![false, false] : QubitBasis 2) ≠ y := fun h ↦ by
        have h0 := congrFun h 0; simp [hy0] at h0
      simp [hnb, pauliZ_apply]
  · have hpair : ¬((![false, false] : QubitBasis 2) = y ∧
        (![false, false] : QubitBasis 2) = z) := fun ⟨h1, h2⟩ ↦ hyz (h1.symm.trans h2)
    have hne01 : y 0 ≠ z 0 ∨ y 1 ≠ z 1 := by
      by_contra h
      push Not at h
      exact hyz (by ext k; fin_cases k <;> simp [h.1, h.2])
    rcases hne01 with h0 | h1
    · cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hz0 : z 0 <;> cases hz1 : z 1 <;>
        simp [hpair, Matrix.one_apply_ne hyz, pauliZ_apply, hy0, hz0] at h0 ⊢
    · cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hz0 : z 0 <;> cases hz1 : z 1 <;>
        simp [hpair, Matrix.one_apply_ne hyz, pauliZ_apply, hy1, hz1] at h1 ⊢

/-- `|00⟩⟨00| + |10⟩⟨10| = (1/2)(I + I⊗Z)`. -/
private theorem pureState_b00_add_b10_eq :
    pureState (EuclideanSpace.single (![false, false] : QubitBasis 2) (1 : ℂ)) +
      pureState (EuclideanSpace.single (![true, false] : QubitBasis 2) (1 : ℂ)) =
      ((2 : ℂ)⁻¹) • ((1 : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) + hermPauliString 2 pIZ2) := by
  rw [pureState_euclideanSingle, pureState_euclideanSingle]
  ext y z
  simp only [Matrix.add_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
    hermPauliString_apply, Fin.prod_univ_two, pIZ2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    singlePauli_ff, singlePauli_ft]
  by_cases hyz : y = z
  · subst hyz
    cases hy0 : y 0 <;> cases hy1 : y 1
    · have hyb : y = ![false, false] := by ext k; fin_cases k <;> simp [hy0, hy1]
      have hne : (![true, false] : QubitBasis 2) ≠ ![false, false] :=
        fun h ↦ Bool.false_ne_true (congrFun h 0).symm
      subst hyb; simp [hne, pauliZ_apply]; norm_num
    · have hnb0 : (![false, false] : QubitBasis 2) ≠ y := fun h ↦ by
        have h1 := congrFun h 1; simp [hy1] at h1
      have hnb1 : (![true, false] : QubitBasis 2) ≠ y := fun h ↦ by
        have h1 := congrFun h 1; simp [hy1] at h1
      simp [hnb0, hnb1, pauliZ_apply]
    · have hyb : y = ![true, false] := by ext k; fin_cases k <;> simp [hy0, hy1]
      have hne : (![false, false] : QubitBasis 2) ≠ ![true, false] :=
        fun h ↦ Bool.false_ne_true (congrFun h 0)
      subst hyb; simp [hne, pauliZ_apply]; norm_num
    · have hnb0 : (![false, false] : QubitBasis 2) ≠ y := fun h ↦ by
        have h1 := congrFun h 1; simp [hy1] at h1
      have hnb1 : (![true, false] : QubitBasis 2) ≠ y := fun h ↦ by
        have h1 := congrFun h 1; simp [hy1] at h1
      simp [hnb0, hnb1, pauliZ_apply]
  · have hp0 : ¬((![false, false] : QubitBasis 2) = y ∧
        (![false, false] : QubitBasis 2) = z) := fun ⟨h1, h2⟩ ↦ hyz (h1.symm.trans h2)
    have hp1 : ¬((![true, false] : QubitBasis 2) = y ∧
        (![true, false] : QubitBasis 2) = z) := fun ⟨h1, h2⟩ ↦ hyz (h1.symm.trans h2)
    have hne01 : y 0 ≠ z 0 ∨ y 1 ≠ z 1 := by
      by_contra h
      push Not at h
      exact hyz (by ext k; fin_cases k <;> simp [h.1, h.2])
    rcases hne01 with h0 | h1
    · cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hz0 : z 0 <;> cases hz1 : z 1 <;>
        simp [hp0, hp1, Matrix.one_apply_ne hyz, pauliZ_apply, hy0, hz0] at h0 ⊢
    · cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hz0 : z 0 <;> cases hz1 : z 1 <;>
        simp [hp0, hp1, Matrix.one_apply_ne hyz, pauliZ_apply, hy1, hz1] at h1 ⊢

/-- Closed-form family of 2-qubit noisy VQCs (`L ≥ 1` layers): layer 0 has `H = X ⊗ I`, layers
`1..L-1` are identity layers, initial state `|00⟩⟨00|`, depolarizing noise with parameter
`q ∈ [0, 1]`, and subspace `S = {|00⟩, |10⟩}` with `O_1 = |00⟩⟨00|`, `O_2 = |00⟩⟨00| + |10⟩⟨10|`. -/
private theorem twoQubitXCircuit_family (L : ℕ) (hL : 1 ≤ L) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ (c : NoisyVQC 2 L 1) (O : Matrix (QubitBasis 2) (QubitBasis 2) ℂ)
      (hO : O.IsHermitian) (S : Finset (QubitBasis 2)) (hS : S.Nonempty),
      c.noise.IsPhysical ∧
      c.noise.noiseParam = q ∧
      (∀ i ∈ S, 0 ≤ hO.eigenvalues i) ∧
      S.sup' hS (fun i ↦ hO.eigenvalues i) = 1 ∧
      (subspaceObs1 hO S).trace.re = 1 ∧
      (subspaceObs2 hO S).trace.re = 2 ∧
      ‖pauliWeightVec (subspaceObs1 hO S)‖ = Real.sqrt 3 / 4 ∧
      ‖pauliWeightVec (subspaceObs2 hO S)‖ = 1 / 2 ∧
      ‖((subspaceObs2 hO S).trace.re / 4) • pauliWeightVec (subspaceObs1 hO S) -
        ((subspaceObs1 hO S).trace.re / 4) • pauliWeightVec (subspaceObs2 hO S)‖ =
        Real.sqrt 2 / 8 ∧
      observableRank ((c.layers ⟨0, hL⟩).H 0) = 1 ∧
      ‖pauliWeight ((c.layers ⟨0, hL⟩).H 0)‖ = 1 ∧
      (∀ t : ℝ,
        let θt := updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 t
        (c.outputState θt * subspaceObs1 hO S).trace.re =
          (1 + q ^ L) * (1 + q ^ L * Real.cos (2 * t)) / 4 ∧
        (c.outputState θt * subspaceObs2 hO S).trace.re = (1 + q ^ L) / 2 ∧
        inner ℝ (pauliCoeffVec (c.outputState θt)) (pauliWeightVec (subspaceObs2 hO S)) =
          q ^ L / 2 ∧
        c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) θt =
          (1 + q ^ L * Real.cos (2 * t)) / 2 ∧
        deriv (fun u ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S)
          (updateParam θt ⟨0, hL⟩ 0 u)) t = -(q ^ L * Real.sin (2 * t)) ∧
        (0 < q →
          c.cost2 (subspaceObs1 hO S) (subspaceObs2 hO S) θt =
            (1 + (1 + q ^ L) * Real.cos (2 * t)) / 2 ∧
          deriv (fun u ↦ c.cost2 (subspaceObs1 hO S) (subspaceObs2 hO S)
            (updateParam θt ⟨0, hL⟩ 0 u)) t = -((1 + q ^ L) * Real.sin (2 * t)))) := by
  let b00 : QubitBasis 2 := ![false, false]
  let b10 : QubitBasis 2 := ![true, false]
  let d : QubitBasis 2 → ℝ := fun x ↦
    if x 0 = false ∧ x 1 = false then 1
    else if x 0 = true ∧ x 1 = false then 0
    else if x 0 = false ∧ x 1 = true then 2
    else 3
  have hd : Function.Injective d := by
    intro x y hxy
    ext k; fin_cases k
    · cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
        simp [d, hx0, hx1, hy0, hy1] at hxy ⊢
    · cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
        simp [d, hx0, hx1, hy0, hy1] at hxy ⊢
  let O : Matrix (QubitBasis 2) (QubitBasis 2) ℂ := Matrix.diagonal fun x ↦ (d x : ℂ)
  have hO : O.IsHermitian := by
    dsimp only [O]
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext x y; by_cases h : x = y <;> simp [h]
  rcases diagonal_injective_eigensystem d hd with ⟨σ, hσ_val, hσ_pure⟩
  let i00 := σ.symm b00
  let i10 := σ.symm b10
  have hi_ne : i00 ≠ i10 := fun h ↦ by
    have := congrArg σ h
    rw [σ.apply_symm_apply, σ.apply_symm_apply] at this
    exact Bool.false_ne_true (congrFun this 0)
  let S : Finset (QubitBasis 2) := {i00, i10}
  have hS : S.Nonempty := ⟨i00, Finset.mem_insert_self _ _⟩
  have hlam00 : hO.eigenvalues i00 = 1 := by
    rw [hσ_val i00, σ.apply_symm_apply]; simp [d, b00]
  have hlam10 : hO.eigenvalues i10 = 0 := by
    rw [hσ_val i10, σ.apply_symm_apply]; simp [d, b10]
  let XI := hermPauliString 2 pXI2
  let ZI := hermPauliString 2 pZI2
  let IZ := hermPauliString 2 pIZ2
  let ZZ := hermPauliString 2 pZZ2
  let YI := hermPauliString 2 pYI2
  let YZ := hermPauliString 2 pYZ2
  have hO₁_eq : subspaceObs1 hO S =
      ((4 : ℂ)⁻¹) • ((1 : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) + ZI + IZ + ZZ) := by
    rw [subspaceObs1_eq_sum, Finset.sum_pair hi_ne, hlam00, hlam10, Complex.ofReal_one, one_smul,
      Complex.ofReal_zero, zero_smul, add_zero, hσ_pure i00, σ.apply_symm_apply]
    exact pureState_b00_eq
  have hO₂_eq : subspaceObs2 hO S =
      ((2 : ℂ)⁻¹) • ((1 : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) + IZ) := by
    rw [subspaceObs2_eq_sum, Finset.sum_pair hi_ne, hσ_pure i00, hσ_pure i10,
      σ.apply_symm_apply, σ.apply_symm_apply]
    exact pureState_b00_add_b10_eq
  let p : LocalPauliParams :=
    { qX := (1 - q) / 4, qY := (1 - q) / 4, qZ := (1 - q) / 4
      qX_nonneg := by linarith, qY_nonneg := by linarith, qZ_nonneg := by linarith
      sum_le_one := by linarith }
  have hphys : p.IsPhysical := by
    rw [LocalPauliParams.isPhysical_iff]; dsimp [p]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hq_eq : p.noiseParam = q := by
    rw [LocalPauliParams.noiseParam_eq]; dsimp [p]
    have h1 : 1 - 2 * ((1 - q) / 4) - 2 * ((1 - q) / 4) = q := by ring
    simp [h1]
  have hp_eig_tt : p.eigenval true true = q := by
    rw [LocalPauliParams.eigenval_tt]; dsimp [p]; ring
  have hp_eig_ft : p.eigenval false true = q := by
    rw [LocalPauliParams.eigenval_ft]; dsimp [p]; ring
  let layer0 : VQCLayer 2 1 :=
    { H := fun _ ↦ XI, R := fun _ ↦ 0
      isHermitian_H := fun _ ↦ hermPauliString_isHermitian 2 pXI2
      isHermitian_R := fun _ ↦ Matrix.isHermitian_zero }
  let layerId : VQCLayer 2 1 :=
    { H := fun _ ↦ 0, R := fun _ ↦ 0
      isHermitian_H := fun _ ↦ Matrix.isHermitian_zero
      isHermitian_R := fun _ ↦ Matrix.isHermitian_zero }
  let ρ₀ := pureState (EuclideanSpace.single b00 (1 : ℂ))
  let c : NoisyVQC 2 L 1 :=
    { layers := fun k ↦ if k.1 = 0 then layer0 else layerId
      noise := p
      initState := ρ₀
      isDensityMatrix_initState := isDensityMatrix_pureState (by simp) }
  have hρ₀_eq : ρ₀ = ((4 : ℂ)⁻¹) • (1 + ZI + IZ + ZZ) := pureState_b00_eq
  have hXI_ZI : XI * ZI = -Complex.I • YI := by
    refine hermPauliString2_mul pXI2 pZI2 pYI2 (-Complex.I) ?_ ?_
    · intro y0 z0; cases y0 <;> cases z0 <;> simp [singlePauli_tf, singlePauli_ft,
        singlePauli_tt, pauliX_apply, pauliZ_apply, pauliY_apply]
    · intro y1 z1; cases y1 <;> cases z1 <;> simp [singlePauli_ff]
  have hZI_XI : ZI * XI = Complex.I • YI := by
    have h := congrArg Matrix.conjTranspose hXI_ZI
    rw [Matrix.conjTranspose_mul, (hermPauliString_isHermitian 2 pXI2).eq,
      (hermPauliString_isHermitian 2 pZI2).eq, Matrix.conjTranspose_smul,
      (hermPauliString_isHermitian 2 pYI2).eq] at h
    simpa [Complex.star_def] using h
  have hXI_ZI_XI : XI * ZI * XI = -ZI := by
    have h := hermPauliString_conj_hermPauliString 2 pXI2 pZI2
    simpa [XI, ZI, Fin.prod_univ_two, signVal_true, signVal_false] using h
  have hXI_IZ : XI * IZ = IZ * XI := by
    have h := hermPauliString_conj_hermPauliString 2 pXI2 pIZ2
    have h1 : XI * IZ * XI = IZ := by
      simpa [XI, IZ, Fin.prod_univ_two, signVal_false] using h
    calc
      XI * IZ = (XI * IZ * XI) * XI := by
        rw [Matrix.mul_assoc, hermPauliString_mul_self 2 pXI2, Matrix.mul_one]
      _ = IZ * XI := by rw [h1]
  have hXI_ZZ : XI * ZZ = -Complex.I • YZ := by
    refine hermPauliString2_mul pXI2 pZZ2 pYZ2 (-Complex.I) ?_ ?_
    · intro y0 z0; cases y0 <;> cases z0 <;> simp [singlePauli_tf, singlePauli_ft,
        singlePauli_tt, pauliX_apply, pauliZ_apply, pauliY_apply]
    · intro y1 z1; cases y1 <;> cases z1 <;> simp [singlePauli_ft, pauliZ_apply]
  have hZZ_XI : ZZ * XI = Complex.I • YZ := by
    have h := congrArg Matrix.conjTranspose hXI_ZZ
    rw [Matrix.conjTranspose_mul, (hermPauliString_isHermitian 2 pXI2).eq,
      (hermPauliString_isHermitian 2 pZZ2).eq, Matrix.conjTranspose_smul,
      (hermPauliString_isHermitian 2 pYZ2).eq] at h
    simpa [Complex.star_def] using h
  have hXI_ZZ_XI : XI * ZZ * XI = -ZZ := by
    have h := hermPauliString_conj_hermPauliString 2 pXI2 pZZ2
    simpa [XI, ZZ, Fin.prod_univ_two, signVal_true, signVal_false] using h
  have hconj_rot : ∀ (t : ℝ) (M N : Matrix (QubitBasis 2) (QubitBasis 2) ℂ),
      XI * M = -Complex.I • N → M * XI = Complex.I • N → XI * M * XI = -M →
      layer0.apply (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) M =
        (Real.cos (2 * t) : ℂ) • M - (Real.sin (2 * t) : ℂ) • N := by
    intro t M N h1 h2 h3
    have hgen : layer0.generator (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) =
        (t : ℂ) • XI := by
      rw [VQCLayer.generator_eq_sum]; simp [layer0]
    have hU : layer0.unitary (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) =
        (Real.cos t : ℂ) • 1 - (Complex.I * Real.sin t) • XI := by
      rw [VQCLayer.unitary_eq_exp, hgen]
      exact exp_neg_I_smul_involutive (hermPauliString_mul_self 2 pXI2) t
    have hUconj : (layer0.unitary (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t))ᴴ =
        (Real.cos t : ℂ) • 1 + (Complex.I * Real.sin t) • XI := by
      rw [hU, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, (hermPauliString_isHermitian 2 pXI2).eq]
      simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
        neg_smul, sub_neg_eq_add]
      rfl
    rw [VQCLayer.apply_eq_conj, hUconj, hU]
    have hexp :
        ((Real.cos t : ℂ) • 1 - (Complex.I * Real.sin t) • XI) * M *
          ((Real.cos t : ℂ) • 1 + (Complex.I * Real.sin t) • XI) =
        ((Real.cos t : ℂ) ^ 2) • M +
          ((Real.cos t : ℂ) * (Complex.I * Real.sin t)) • (M * XI - XI * M) +
          (-((Complex.I * Real.sin t) ^ 2)) • (XI * M * XI) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, smul_sub]
      ext y z; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp, h3, h1, h2]
    have hcos2 : (Real.cos (2 * t) : ℂ) = (Real.cos t : ℂ) ^ 2 - (Real.sin t : ℂ) ^ 2 := by
      exact_mod_cast Real.cos_two_mul' t
    have hsin2 : (Real.sin (2 * t) : ℂ) = 2 * (Real.sin t : ℂ) * (Real.cos t : ℂ) := by
      exact_mod_cast Real.sin_two_mul t
    rw [hcos2, hsin2]
    ext y z
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (Real.sin t : ℂ) ^ 2 * M y z * hi2 +
      2 * (Real.cos t : ℂ) * (Real.sin t : ℂ) * N y z * hi2
  have hconj_IZ : ∀ t : ℝ,
      layer0.apply (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) IZ = IZ := by
    intro t
    have hgen : layer0.generator (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) =
        (t : ℂ) • XI := by
      rw [VQCLayer.generator_eq_sum]; simp [layer0]
    have hU : layer0.unitary (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) =
        (Real.cos t : ℂ) • 1 - (Complex.I * Real.sin t) • XI := by
      rw [VQCLayer.unitary_eq_exp, hgen]
      exact exp_neg_I_smul_involutive (hermPauliString_mul_self 2 pXI2) t
    have hcomm : layer0.unitary (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) * IZ =
        IZ * layer0.unitary (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) := by
      rw [hU]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hXI_IZ]
    rw [VQCLayer.apply_eq_conj, hcomm, Matrix.mul_assoc]
    have hUU : layer0.unitary (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) *
        (layer0.unitary (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t))ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp (layer0.unitary_mem_unitaryGroup _))
    rw [hUU, Matrix.mul_one]
  have hch1 : localPauliChannel 2 p 1 = 1 := by
    rw [show (1 : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) = hermPauliString 2 (0, 0) from
      (hermPauliString_zero 2).symm, localPauliChannel_hermPauliString]
    have he : ∏ k : Fin 2, p.eigenval (((0, 0) : PauliIndex 2).1 k) (((0, 0) : PauliIndex 2).2 k) =
        1 := by
      change ∏ _k : Fin 2, p.eigenval false false = 1
      simp [LocalPauliParams.eigenval_ff]
    rw [he, Complex.ofReal_one, one_smul, hermPauliString_zero]
  have hch_IZ : localPauliChannel 2 p IZ = (q : ℂ) • IZ := by
    rw [localPauliChannel_hermPauliString, Fin.prod_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      LocalPauliParams.eigenval_ff, hp_eig_ft]; rfl
  have hch_ZI : localPauliChannel 2 p ZI = (q : ℂ) • ZI := by
    rw [localPauliChannel_hermPauliString, Fin.prod_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      LocalPauliParams.eigenval_ff, hp_eig_ft]; rfl
  have hch_YI : localPauliChannel 2 p YI = (q : ℂ) • YI := by
    rw [localPauliChannel_hermPauliString, Fin.prod_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      LocalPauliParams.eigenval_ff, hp_eig_tt]; rfl
  have hch_ZZ : localPauliChannel 2 p ZZ = ((q ^ 2 : ℝ) : ℂ) • ZZ := by
    rw [localPauliChannel_hermPauliString, Fin.prod_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hp_eig_ft, sq]; rfl
  have hch_YZ : localPauliChannel 2 p YZ = ((q ^ 2 : ℝ) : ℂ) • YZ := by
    rw [localPauliChannel_hermPauliString, Fin.prod_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hp_eig_tt, hp_eig_ft, sq]; rfl
  have hch_sub : ∀ A B : Matrix (QubitBasis 2) (QubitBasis 2) ℂ,
      localPauliChannel 2 p (A - B) = localPauliChannel 2 p A - localPauliChannel 2 p B := by
    intro A B
    rw [sub_eq_add_neg, localPauliChannel_add, ← neg_one_smul ℂ B, localPauliChannel_smul,
      neg_one_smul, ← sub_eq_add_neg]
  have hstate : ∀ (t : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkL : k ≤ L),
      c.stateAt (updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 t) k hkL =
      ((4 : ℂ)⁻¹) • (1 + ((q ^ k : ℝ) : ℂ) • IZ +
        ((q ^ k * Real.cos (2 * t) : ℝ) : ℂ) • ZI -
        ((q ^ k * Real.sin (2 * t) : ℝ) : ℂ) • YI +
        ((q ^ (2 * k) * Real.cos (2 * t) : ℝ) : ℂ) • ZZ -
        ((q ^ (2 * k) * Real.sin (2 * t) : ℝ) : ℂ) • YZ) := by
    intro t k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkL
      by_cases hk0 : k = 0
      · subst hk0
        have hstep : c.stateAt (updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 t) 1 hkL =
            localPauliChannel 2 p (layer0.apply (Function.update (fun _ ↦ 0) 0 t) ρ₀) := by
          rw [c.stateAt_succ, c.stateAt_zero, c.noisyLayer_eq_channel, updateParam_apply_same]
          simp [c]
        have hconj1 : layer0.apply (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) 1 = 1 := by
          rw [VQCLayer.apply_eq_conj, Matrix.mul_one]
          simpa [Matrix.star_eq_conjTranspose] using
            (Matrix.mem_unitaryGroup_iff.mp (layer0.unitary_mem_unitaryGroup _))
        have hUρ : layer0.apply (Function.update (fun _ ↦ 0) 0 t) ρ₀ =
            ((4 : ℂ)⁻¹) • (1 + IZ + (Real.cos (2 * t) : ℂ) • ZI - (Real.sin (2 * t) : ℂ) • YI +
              (Real.cos (2 * t) : ℂ) • ZZ - (Real.sin (2 * t) : ℂ) • YZ) := by
          rw [hρ₀_eq, VQCLayer.apply_eq_conj, Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          simp only [Matrix.mul_add, Matrix.add_mul]
          have h1' : layer0.unitary (Function.update (fun _ ↦ 0) 0 t) * 1 *
              (layer0.unitary (Function.update (fun _ ↦ 0) 0 t))ᴴ = 1 := by
            rw [← VQCLayer.apply_eq_conj]; exact hconj1
          have hIZ' : layer0.unitary (Function.update (fun _ ↦ 0) 0 t) * IZ *
              (layer0.unitary (Function.update (fun _ ↦ 0) 0 t))ᴴ = IZ := by
            rw [← VQCLayer.apply_eq_conj]; exact hconj_IZ t
          have hZI' : layer0.unitary (Function.update (fun _ ↦ 0) 0 t) * ZI *
              (layer0.unitary (Function.update (fun _ ↦ 0) 0 t))ᴴ =
              (Real.cos (2 * t) : ℂ) • ZI - (Real.sin (2 * t) : ℂ) • YI := by
            rw [← VQCLayer.apply_eq_conj]; exact hconj_rot t ZI YI hXI_ZI hZI_XI hXI_ZI_XI
          have hZZ' : layer0.unitary (Function.update (fun _ ↦ 0) 0 t) * ZZ *
              (layer0.unitary (Function.update (fun _ ↦ 0) 0 t))ᴴ =
              (Real.cos (2 * t) : ℂ) • ZZ - (Real.sin (2 * t) : ℂ) • YZ := by
            rw [← VQCLayer.apply_eq_conj]; exact hconj_rot t ZZ YZ hXI_ZZ hZZ_XI hXI_ZZ_XI
          rw [h1', hIZ', hZI', hZZ']
          abel
        rw [hstep, hUρ, localPauliChannel_smul]
        congr 1
        simp only [hch_sub, localPauliChannel_add, localPauliChannel_smul, hch1, hch_IZ, hch_ZI,
          hch_YI, hch_ZZ, hch_YZ, smul_smul, zero_add, pow_one, mul_one, Complex.ofReal_mul,
          Complex.ofReal_pow]
        simp only [mul_comm (Real.cos (2 * t) : ℂ), mul_comm (Real.sin (2 * t) : ℂ)]
      · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hne : (⟨k, hkL⟩ : Fin L) ≠ ⟨0, hL⟩ := fun h ↦ hk0 (congrArg Fin.val h)
        have hlayer : c.layers ⟨k, hkL⟩ = layerId := by simp [c, hk0]
        have hId : ∀ M, layerId.apply (fun _ ↦ 0) M = M := by
          intro M
          have hU : layerId.unitary (fun _ ↦ 0) = 1 := by
            rw [VQCLayer.unitary_eq_exp, VQCLayer.generator_eq_sum]
            simp [layerId]
          rw [VQCLayer.apply_eq_conj, hU]
          simp
        have hstep : c.stateAt (updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 t) (k + 1) hkL =
            localPauliChannel 2 p
              (c.stateAt (updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 t) k (Nat.le_of_lt hkL)) := by
          rw [c.stateAt_succ, c.noisyLayer_eq_channel, updateParam_apply_ne _ _ _ hne,
            hlayer, hId]
        rw [hstep, ih hk1' (Nat.le_of_lt hkL), localPauliChannel_smul]
        congr 1
        simp only [hch_sub, localPauliChannel_add, localPauliChannel_smul, hch1, hch_IZ, hch_ZI,
          hch_YI, hch_ZZ, hch_YZ, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow]
        have hp1 : (q : ℂ) ^ (k + 1) = (q : ℂ) ^ k * (q : ℂ) := pow_succ (q : ℂ) k
        have hp2 : (q : ℂ) ^ (2 * (k + 1)) = (q : ℂ) ^ (2 * k) * (q : ℂ) ^ 2 := by
          rw [mul_add, mul_one, pow_add]
        rw [hp1, hp2]
        ext y z
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
  have htr_pauli_prod : ∀ A B : PauliIndex 2,
      (hermPauliString 2 A * hermPauliString 2 B).trace = if A = B then 4 else 0 := by
    intro A B
    rw [trace_hermPauliString_mul]
    norm_num
  have hpZI_ne : pZI2 ≠ (0, 0) :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.snd h) 0).symm
  have hpIZ_ne : pIZ2 ≠ (0, 0) :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.snd h) 1).symm
  have hpZZ_ne : pZZ2 ≠ (0, 0) :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.snd h) 0).symm
  have hpYI_ne : pYI2 ≠ (0, 0) :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0).symm
  have hpYZ_ne : pYZ2 ≠ (0, 0) :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0).symm
  have hpXI_ne : pXI2 ≠ (0, 0) :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0).symm
  have hne_ZI_IZ : pZI2 ≠ pIZ2 :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.snd h) 0).symm
  have hne_ZI_ZZ : pZI2 ≠ pZZ2 :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.snd h) 1)
  have hne_IZ_ZZ : pIZ2 ≠ pZZ2 :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.snd h) 0)
  have hne_YI_ZI : pYI2 ≠ pZI2 :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0).symm
  have hne_YI_IZ : pYI2 ≠ pIZ2 :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0).symm
  have hne_YI_ZZ : pYI2 ≠ pZZ2 :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0).symm
  have hne_YZ_ZI : pYZ2 ≠ pZI2 :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0).symm
  have hne_YZ_IZ : pYZ2 ≠ pIZ2 :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0).symm
  have hne_YZ_ZZ : pYZ2 ≠ pZZ2 :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0).symm
  have hw1_coord : ∀ r : NonIdPauli 2,
      pauliWeight (subspaceObs1 hO S) r =
        (1 / 4 : ℝ) * ((if pZI2 = r.1 then 1 else 0) + (if pIZ2 = r.1 then 1 else 0) +
          (if pZZ2 = r.1 then 1 else 0)) := by
    intro r
    rw [hO₁_eq, show ((4 : ℂ)⁻¹) = ((1 / 4 : ℝ) : ℂ) by norm_num, pauliWeight_real_smul,
      pauliWeight_add, pauliWeight_add, pauliWeight_add, pauliWeight_one, zero_add,
      pauliWeight_hermPauliString, pauliWeight_hermPauliString, pauliWeight_hermPauliString]
  have hw2_coord : ∀ r : NonIdPauli 2,
      pauliWeight (subspaceObs2 hO S) r = (1 / 2 : ℝ) * (if pIZ2 = r.1 then 1 else 0) := by
    intro r
    rw [hO₂_eq, show ((2 : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) by norm_num, pauliWeight_real_smul,
      pauliWeight_add, pauliWeight_one, zero_add, pauliWeight_hermPauliString]
  let rZI : NonIdPauli 2 := ⟨pZI2, hpZI_ne⟩
  let rIZ : NonIdPauli 2 := ⟨pIZ2, hpIZ_ne⟩
  let rZZ : NonIdPauli 2 := ⟨pZZ2, hpZZ_ne⟩
  have hr_ne1 : rZI ≠ rIZ := fun h ↦ hne_ZI_IZ (congrArg Subtype.val h)
  have hr_ne2 : rZI ≠ rZZ := fun h ↦ hne_ZI_ZZ (congrArg Subtype.val h)
  have hr_ne3 : rIZ ≠ rZZ := fun h ↦ hne_IZ_ZZ (congrArg Subtype.val h)
  have hw1_norm : ‖pauliWeightVec (subspaceObs1 hO S)‖ = Real.sqrt 3 / 4 := by
    have hsq : ‖pauliWeightVec (subspaceObs1 hO S)‖ ^ 2 = (Real.sqrt 3 / 4) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hsub : ∑ r : NonIdPauli 2, ‖(pauliWeightVec (subspaceObs1 hO S)).ofLp r‖ ^ 2 =
          ∑ r ∈ ({rZI, rIZ, rZZ} : Finset (NonIdPauli 2)),
            ‖(pauliWeightVec (subspaceObs1 hO S)).ofLp r‖ ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have h1 : pZI2 ≠ r.1 := fun h ↦ hr.1 (Subtype.ext h.symm)
        have h2 : pIZ2 ≠ r.1 := fun h ↦ hr.2.1 (Subtype.ext h.symm)
        have h3 : pZZ2 ≠ r.1 := fun h ↦ hr.2.2 (Subtype.ext h.symm)
        rw [pauliWeightVec_apply, hw1_coord r]; simp [h1, h2, h3]
      rw [hsub, Finset.sum_insert (by simp [hr_ne1, hr_ne2]), Finset.sum_pair hr_ne3,
        pauliWeightVec_apply, pauliWeightVec_apply, pauliWeightVec_apply,
        hw1_coord rZI, hw1_coord rIZ, hw1_coord rZZ]
      simp only [rZI, rIZ, rZZ, hne_ZI_IZ, hne_ZI_ZZ, hne_IZ_ZZ, Ne.symm hne_ZI_IZ,
        Ne.symm hne_ZI_ZZ, Ne.symm hne_IZ_ZZ, ↓reduceIte, add_zero, zero_add, mul_one,
        Real.norm_eq_abs]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg (pauliWeightVec (subspaceObs1 hO S)), Real.sqrt_nonneg 3]
  have hw2_norm : ‖pauliWeightVec (subspaceObs2 hO S)‖ = 1 / 2 := by
    have hsq : ‖pauliWeightVec (subspaceObs2 hO S)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Finset.sum_eq_single rIZ]
      · rw [pauliWeightVec_apply, hw2_coord rIZ]; simp [rIZ]
      · intro r _ hr
        have h : pIZ2 ≠ r.1 := fun heq ↦ hr (Subtype.ext heq.symm)
        rw [pauliWeightVec_apply, hw2_coord r]; simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg (pauliWeightVec (subspaceObs2 hO S))]
  have htr1_re : (subspaceObs1 hO S).trace.re = 1 := by
    rw [trace_subspaceObs1_re, Finset.sum_pair hi_ne, hlam00, hlam10, add_zero]
  have htr2_re : (subspaceObs2 hO S).trace.re = 2 := by
    rw [trace_subspaceObs2_re, Finset.card_pair hi_ne]; norm_num
  have hdiff_norm :
      ‖((subspaceObs2 hO S).trace.re / 4) • pauliWeightVec (subspaceObs1 hO S) -
        ((subspaceObs1 hO S).trace.re / 4) • pauliWeightVec (subspaceObs2 hO S)‖ =
      Real.sqrt 2 / 8 := by
    rw [htr1_re, htr2_re]
    set v := ((2 : ℝ) / 4) • pauliWeightVec (subspaceObs1 hO S) -
      ((1 : ℝ) / 4) • pauliWeightVec (subspaceObs2 hO S)
    have hv_coord : ∀ r : NonIdPauli 2, v.ofLp r =
        (1 / 8 : ℝ) * ((if pZI2 = r.1 then 1 else 0) + (if pZZ2 = r.1 then 1 else 0)) := by
      intro r
      simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pauliWeightVec_apply,
        hw1_coord r, hw2_coord r]
      ring
    have hsq : ‖v‖ ^ 2 = (Real.sqrt 2 / 8) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hsub : ∑ r : NonIdPauli 2, ‖v.ofLp r‖ ^ 2 =
          ∑ r ∈ ({rZI, rZZ} : Finset (NonIdPauli 2)), ‖v.ofLp r‖ ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have h1 : pZI2 ≠ r.1 := fun h ↦ hr.1 (Subtype.ext h.symm)
        have h3 : pZZ2 ≠ r.1 := fun h ↦ hr.2 (Subtype.ext h.symm)
        rw [hv_coord r]; simp [h1, h3]
      rw [hsub, Finset.sum_pair hr_ne2, hv_coord rZI, hv_coord rZZ]
      simp only [rZI, rZZ, hne_ZI_ZZ, Ne.symm hne_ZI_ZZ, ↓reduceIte, add_zero, zero_add, mul_one,
        Real.norm_eq_abs]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg v, Real.sqrt_nonneg 2]
  have hlayer0_eq : (c.layers ⟨0, hL⟩).H 0 = XI := by simp [c, layer0]
  refine ⟨c, O, hO, S, hS, hphys, hq_eq, ?_, ?_, htr1_re, htr2_re, hw1_norm, hw2_norm,
    hdiff_norm, ?_, ?_, ?_⟩
  · intro i hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> [linarith [hlam00]; linarith [hlam10]]
  · simp [S, hlam00, hlam10]
  · rw [hlayer0_eq]; exact observableRank_hermPauliString hpXI_ne
  · rw [hlayer0_eq]; exact norm_pauliWeight_hermPauliString hpXI_ne
  · intro t
    have hout : ∀ u : ℝ,
        c.outputState (updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 u) =
          ((4 : ℂ)⁻¹) • (1 + ((q ^ L : ℝ) : ℂ) • IZ +
            ((q ^ L * Real.cos (2 * u) : ℝ) : ℂ) • ZI -
            ((q ^ L * Real.sin (2 * u) : ℝ) : ℂ) • YI +
            ((q ^ (2 * L) * Real.cos (2 * u) : ℝ) : ℂ) • ZZ -
            ((q ^ (2 * L) * Real.sin (2 * u) : ℝ) : ℂ) • YZ) := by
      intro u
      rw [c.outputState_eq_stateAt]
      exact hstate u L hL le_rfl
    have htrZI0 : ZI.trace = 0 := by rw [trace_hermPauliString 2 pZI2]; simp [hpZI_ne]
    have htrIZ0 : IZ.trace = 0 := by rw [trace_hermPauliString 2 pIZ2]; simp [hpIZ_ne]
    have htrZZ0 : ZZ.trace = 0 := by rw [trace_hermPauliString 2 pZZ2]; simp [hpZZ_ne]
    have htrYI0 : YI.trace = 0 := by rw [trace_hermPauliString 2 pYI2]; simp [hpYI_ne]
    have htrYZ0 : YZ.trace = 0 := by rw [trace_hermPauliString 2 pYZ2]; simp [hpYZ_ne]
    have htr1_u : ∀ u : ℝ,
        (c.outputState (updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 u) * subspaceObs1 hO S).trace.re =
          (1 + q ^ L) * (1 + q ^ L * Real.cos (2 * u)) / 4 := by
      intro u
      rw [hout u, hO₁_eq, show ((4 : ℂ)⁻¹) = ((1 / 4 : ℝ) : ℂ) by norm_num]
      have htr1_id : ((1 : Matrix (QubitBasis 2) (QubitBasis 2) ℂ)).trace = 4 := by
        rw [trace_one_qubitBasis]; norm_num
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub,
        smul_eq_mul, htr1_id, htrZI0, htrIZ0, htrZZ0, htrYI0, htrYZ0,
        ZI, IZ, ZZ, YI, YZ, htr_pauli_prod,
        ↓reduceIte, hne_ZI_IZ, hne_ZI_ZZ, hne_IZ_ZZ, hne_YI_ZI, hne_YI_IZ, hne_YI_ZZ,
        hne_YZ_ZI, hne_YZ_IZ, hne_YZ_ZZ, Ne.symm hne_ZI_IZ, Ne.symm hne_ZI_ZZ,
        Ne.symm hne_IZ_ZZ]
      simp only [mul_zero, add_zero, zero_add, sub_zero, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      have hp2L : q ^ (2 * L) = q ^ L * q ^ L := by rw [two_mul, pow_add]
      rw [hp2L]; ring
    have htr2_u : ∀ u : ℝ,
        (c.outputState (updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 u) * subspaceObs2 hO S).trace.re =
          (1 + q ^ L) / 2 := by
      intro u
      rw [hout u, hO₂_eq, show ((4 : ℂ)⁻¹) = ((1 / 4 : ℝ) : ℂ) by norm_num,
        show ((2 : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) by norm_num]
      have htr1_id : ((1 : Matrix (QubitBasis 2) (QubitBasis 2) ℂ)).trace = 4 := by
        rw [trace_one_qubitBasis]; norm_num
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub,
        smul_eq_mul, htr1_id, htrZI0, htrIZ0, htrZZ0, htrYI0, htrYZ0,
        ZI, IZ, ZZ, YI, YZ, htr_pauli_prod,
        ↓reduceIte, hne_ZI_IZ, hne_YI_IZ, hne_YZ_IZ, Ne.symm hne_IZ_ZZ]
      simp only [mul_zero, add_zero, zero_add, sub_zero, Complex.mul_re, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have hqL_pos_1 : 0 < 1 + q ^ L := by linarith [pow_nonneg hq0 L]
    have hC1_u : ∀ u : ℝ,
        c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S)
          (updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 u) =
          (1 + q ^ L * Real.cos (2 * u)) / 2 := by
      intro u
      rw [c.cost1_eq_cost1State, cost1State_eq_div, htr1_u u, htr2_u u]
      field_simp [ne_of_gt hqL_pos_1]
      ring
    have hupd : ∀ u : ℝ,
        updateParam (updateParam (fun (_ : Fin L) (_ : Fin 1) ↦ (0 : ℝ)) ⟨0, hL⟩ 0 t)
            ⟨0, hL⟩ 0 u =
          updateParam (fun (_ : Fin L) (_ : Fin 1) ↦ (0 : ℝ)) ⟨0, hL⟩ 0 u := by
      intro u
      ext a b
      by_cases ha : a = ⟨0, hL⟩
      · subst ha
        by_cases hb : b = 0 <;> simp [updateParam_apply_same, Function.update, hb]
      · simp [updateParam_apply_ne _ _ _ ha]
    have hderiv_C1 :
        deriv (fun u ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S)
          (updateParam (updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 t) ⟨0, hL⟩ 0 u)) t =
          -(q ^ L * Real.sin (2 * t)) := by
      have hfn : (fun u ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S)
          (updateParam (updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 t) ⟨0, hL⟩ 0 u)) =
          fun u ↦ (1 + q ^ L * Real.cos (2 * u)) / 2 :=
        funext fun u ↦ by rw [hupd u, hC1_u u]
      rw [hfn]
      have hcos : HasDerivAt (fun u ↦ Real.cos (2 * u)) (-(Real.sin (2 * t)) * 2) t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
      have htot := ((hcos.const_mul (q ^ L)).const_add 1).div_const 2
      have hval : q ^ L * (-Real.sin (2 * t) * 2) / 2 = -(q ^ L * Real.sin (2 * t)) := by ring
      rw [hval] at htot
      exact htot.deriv
    have haw2_t :
        inner ℝ (pauliCoeffVec (c.outputState (updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 t)))
          (pauliWeightVec (subspaceObs2 hO S)) = q ^ L / 2 := by
      rw [← trace_mul_tracelessObs_re (isHermitian_subspaceObs2 hO S)
        (c.isDensityMatrix_outputState _),
        trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs2 hO S)
          (c.isDensityMatrix_outputState _),
        htr2_u t, htr2_re]
      norm_num
      ring
    refine ⟨htr1_u t, htr2_u t, haw2_t, hC1_u t, hderiv_C1, fun hq_pos ↦ ?_⟩
    have hqL_pos : 0 < q ^ L := pow_pos hq_pos L
    have hC2_u : ∀ u : ℝ,
        c.cost2 (subspaceObs1 hO S) (subspaceObs2 hO S)
          (updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 u) =
          (1 + (1 + q ^ L) * Real.cos (2 * u)) / 2 := by
      intro u
      rw [c.cost2_eq_cost2State, cost2State_eq_div,
        trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs1 hO S)
          (c.isDensityMatrix_outputState _),
        trace_mul_tracelessObs_re_eq_sub (isHermitian_subspaceObs2 hO S)
          (c.isDensityMatrix_outputState _),
        htr1_u u, htr2_u u, htr1_re, htr2_re]
      norm_num
      field_simp [ne_of_gt hqL_pos]
      ring
    refine ⟨hC2_u t, ?_⟩
    have hfn : (fun u ↦ c.cost2 (subspaceObs1 hO S) (subspaceObs2 hO S)
        (updateParam (updateParam (fun _ _ ↦ 0) ⟨0, hL⟩ 0 t) ⟨0, hL⟩ 0 u)) =
        fun u ↦ (1 + (1 + q ^ L) * Real.cos (2 * u)) / 2 :=
      funext fun u ↦ by rw [hupd u, hC2_u u]
    rw [hfn]
    have hcos : HasDerivAt (fun u ↦ Real.cos (2 * u)) (-(Real.sin (2 * t)) * 2) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
    have htot := ((hcos.const_mul (1 + q ^ L)).const_add 1).div_const 2
    have hval : (1 + q ^ L) * (-Real.sin (2 * t) * 2) / 2 =
        -((1 + q ^ L) * Real.sin (2 * t)) := by ring
    rw [hval] at htot
    exact htot.deriv

/-- **Counterexample (b) to the literal statement of Proposition 3.2 (`prop:gradc1`,
`main.tex:358-362`, nonnegative eigenvalues)**:
Even when all eigenvalues on `S` are nonnegative (`0` and `1`), on `n = 2, L = 1, q = 1/10`,
`θ = -π / 4`, we have `∂_θ C_1 = 1/10`, whereas the literal RHS is
`√6 (√3/2 + 2) (1/10)^2 < 0.075 < 0.1`. -/
theorem prop_gradc1_literal_counterexample_nonneg_eigenval :
    ∃ (c : NoisyVQC 2 1 1) (O : Matrix (QubitBasis 2) (QubitBasis 2) ℂ)
      (hO : O.IsHermitian) (S : Finset (QubitBasis 2)) (hS : S.Nonempty)
      (θ : Fin 1 → Fin 1 → ℝ),
      c.noise.IsPhysical ∧
      0 < c.noise.noiseParam ∧ c.noise.noiseParam < 1 ∧
      (∀ i ∈ S, 0 ≤ hO.eigenvalues i) ∧
      |(subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ)| ≤
        |(c.outputState θ * subspaceObs2 hO S).trace.re| ∧
      deriv (fun t ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (updateParam θ 0 0 t))
        (θ 0 0) = 1 / 10 ∧
      ¬(deriv (fun t ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (updateParam θ 0 0 t))
          (θ 0 0) ≤
        Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) *
          ((‖pauliWeightVec (subspaceObs1 hO S)‖ / ((subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ)) +
            S.sup' hS (fun i ↦ hO.eigenvalues i) *
              (‖pauliWeightVec (subspaceObs2 hO S)‖ /
                ((subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ)) ^ 2)) *
            (observableRank ((c.layers 0).H 0) : ℝ) * ‖pauliWeight ((c.layers 0).H 0)‖) *
          c.noise.noiseParam ^ (1 + 1)) := by
  rcases twoQubitXCircuit_family 1 le_rfl (1 / 10) (by norm_num) (by norm_num) with
    ⟨c, O, hO, S, hS, hphys, hq, hnonneg, hsup, _, htr2, hw1, hw2, _, hrank, hinf, hform⟩
  let t₀ : ℝ := -(Real.pi / 4)
  let θ : Fin 1 → Fin 1 → ℝ := updateParam (fun _ _ ↦ 0) 0 0 t₀
  have hθ0 : θ 0 0 = t₀ := by simp [θ, updateParam_apply_same]
  rcases hform t₀ with ⟨_, htr2_t, _, _, hderiv_t, _⟩
  have hsin : Real.sin (2 * t₀) = -1 := by
    have : 2 * t₀ = -(Real.pi / 2) := by dsimp [t₀]; ring
    rw [this, Real.sin_neg, Real.sin_pi_div_two]
  have hderiv :
      deriv (fun t ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) (updateParam θ 0 0 t))
        (θ 0 0) = 1 / 10 := by
    rw [hθ0]
    simpa [θ, hsin] using hderiv_t
  refine ⟨c, O, hO, S, hS, θ, hphys, by rw [hq]; norm_num, by rw [hq]; norm_num,
    hnonneg, ?_, hderiv, ?_⟩
  · change |(subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ)| ≤
      |(c.outputState (updateParam (fun _ _ ↦ 0) ⟨0, Nat.zero_lt_one⟩ 0 t₀) *
        subspaceObs2 hO S).trace.re|
    rw [htr2, htr2_t]; norm_num
  · change ¬(deriv (fun t ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S)
        (updateParam θ 0 0 t)) (θ 0 0) ≤
      Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) *
        ((‖pauliWeightVec (subspaceObs1 hO S)‖ / ((subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ)) +
          S.sup' hS (fun i ↦ hO.eigenvalues i) *
            (‖pauliWeightVec (subspaceObs2 hO S)‖ /
              ((subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ)) ^ 2)) *
          (observableRank ((c.layers ⟨0, Nat.zero_lt_one⟩).H 0) : ℝ) *
          ‖pauliWeight ((c.layers ⟨0, Nat.zero_lt_one⟩).H 0)‖) *
        c.noise.noiseParam ^ (1 + 1))
    rw [hderiv, hw1, hw2, htr2, hsup, hrank, hinf, hq]
    have hsqrt6 : Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) < 5 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrt3 : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrt6_nn : 0 ≤ Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) := Real.sqrt_nonneg _
    intro hle
    have hbound :
        Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) *
          ((Real.sqrt 3 / 4 / (2 / 2 ^ 2) + 1 * (1 / 2 / (2 / 2 ^ 2) ^ 2)) *
            (1 : ℝ) * 1) * (1 / 10 : ℝ) ^ (1 + 1) < 1 / 10 := by
      have h1 : (Real.sqrt 3 / 4 / (2 / 2 ^ 2) + 1 * (1 / 2 / (2 / 2 ^ 2) ^ 2)) *
          (1 : ℝ) * 1 < 3 := by
        have : Real.sqrt 3 / 4 / (2 / (2 : ℝ) ^ 2) +
            1 * (1 / 2 / (2 / (2 : ℝ) ^ 2) ^ 2) = Real.sqrt 3 / 2 + 2 := by ring
        linarith
      have h2 : (1 / 10 : ℝ) ^ (1 + 1) = 1 / 100 := by norm_num
      rw [h2]
      nlinarith [Real.sqrt_nonneg 3]
    linarith

/-- **Counterexample to the literal statement of Theorem 3.1 (`theo:large_gradient`,
`main.tex:403-406`, `729-778`)**:
On `n = 2, L = 4, L_0 = 1, ε = 1, q = 10^{-4}`, `θ = π / 4`, all hypotheses of Theorem 3.1 hold
(including minimality of `L_0 = 1`, `L = 4 > 2 L_0 + 1`, and `a^L · w_2 ≠ 0`), yet
`|∂_θ C_2| = 1 + 10^{-16} < 2`, whereas the literal RHS `(s / q^{L+1}) |∂_θ C_1| - 1` exceeds
`1000`. -/
theorem mitigating_gradient_vanishing_literal_counterexample :
    ∃ (c : NoisyVQC 2 4 1) (O : Matrix (QubitBasis 2) (QubitBasis 2) ℂ)
      (hO : O.IsHermitian) (S : Finset (QubitBasis 2)) (θ : Fin 4 → Fin 1 → ℝ),
      let O₁ := subspaceObs1 hO S
      let O₂ := subspaceObs2 hO S
      let q := c.noise.noiseParam
      let k₁ := O₁.trace.re / (2 ^ 2 : ℝ)
      let k₂ := O₂.trace.re / (2 ^ 2 : ℝ)
      let w₁ := pauliWeightVec O₁
      let w₂ := pauliWeightVec O₂
      let s := min
        ((1 : ℝ) ^ 2 * k₂ ^ 2 /
          ((1 + 1) ^ 2 * (Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) *
            (observableRank ((c.layers 0).H 0) : ℝ) * ‖pauliWeight ((c.layers 0).H 0)‖) *
            ‖k₂ • w₁ - k₁ • w₂‖))
        ((|k₂| / (q ^ 1 * Real.sqrt ((2 ^ 2 : ℝ) - 1) * ‖w₂‖) - q ^ (1 + 1)) ^ 2)
      c.noise.IsPhysical ∧
      0 < q ∧ q < 1 ∧
      inner ℝ (pauliCoeffVec (c.outputState θ)) w₂ ≠ 0 ∧
      (∀ L' : ℕ, L' < 1 →
        ¬(q ^ L' * Real.sqrt ((2 ^ 2 : ℝ) - 1) * ‖w₂‖ * (1 + 1) ≤ |k₂|)) ∧
      q ^ 1 * Real.sqrt ((2 ^ 2 : ℝ) - 1) * ‖w₂‖ * (1 + 1) ≤ |k₂| ∧
      ¬(|deriv (fun t ↦ c.cost2 O₁ O₂ (updateParam θ 0 0 t)) (θ 0 0)| ≥
        s / q ^ (4 + 1) * |deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ 0 0 t)) (θ 0 0)| - 1) := by
  rcases twoQubitXCircuit_family 4 (by omega) (1 / 10000) (by norm_num) (by norm_num) with
    ⟨c, O, hO, S, _, hphys, hq, _, _, htr1, htr2, _, hw2, hdiff, hrank, hinf, hform⟩
  let t₀ : ℝ := Real.pi / 4
  let θ : Fin 4 → Fin 1 → ℝ := updateParam (fun _ _ ↦ 0) 0 0 t₀
  have hθ0 : θ 0 0 = t₀ := by simp [θ, updateParam_apply_same]
  rcases hform t₀ with ⟨_, _, haw2, _, hderiv1_t, hC2_all⟩
  rcases hC2_all (by norm_num) with ⟨_, hderiv2_t⟩
  have hsin : Real.sin (2 * t₀) = 1 := by
    have : 2 * t₀ = Real.pi / 2 := by dsimp [t₀]; ring
    rw [this, Real.sin_pi_div_two]
  have hd1 : |deriv (fun t ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S)
      (updateParam θ 0 0 t)) (θ 0 0)| = (1 / 10000 : ℝ) ^ 4 := by
    rw [hθ0]
    have h : deriv (fun u ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S)
        (updateParam θ 0 0 u)) t₀ = -((1 / 10000 : ℝ) ^ 4) := by
      simpa [θ, hsin] using hderiv1_t
    rw [h, abs_neg, abs_of_pos (by positivity)]
  have hd2 : |deriv (fun t ↦ c.cost2 (subspaceObs1 hO S) (subspaceObs2 hO S)
      (updateParam θ 0 0 t)) (θ 0 0)| = 1 + (1 / 10000 : ℝ) ^ 4 := by
    rw [hθ0]
    have h : deriv (fun u ↦ c.cost2 (subspaceObs1 hO S) (subspaceObs2 hO S)
        (updateParam θ 0 0 u)) t₀ = -(1 + (1 / 10000 : ℝ) ^ 4) := by
      simpa [θ, hsin] using hderiv2_t
    rw [h, abs_neg, abs_of_pos (by positivity)]
  have hsqrt3_gt : (1 : ℝ) < Real.sqrt ((2 ^ 2 : ℝ) - 1) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt3_lt : Real.sqrt ((2 ^ 2 : ℝ) - 1) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨c, O, hO, S, θ, hphys, by rw [hq]; norm_num, by rw [hq]; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [show θ = updateParam (fun _ _ ↦ 0) ⟨0, by omega⟩ 0 t₀ from rfl, haw2]
    norm_num
  · intro L' hL'
    have h0 : L' = 0 := by omega
    subst h0
    change ¬(c.noise.noiseParam ^ 0 * Real.sqrt ((2 ^ 2 : ℝ) - 1) *
      ‖pauliWeightVec (subspaceObs2 hO S)‖ * (1 + 1) ≤
      |(subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ)|)
    rw [pow_zero, one_mul, hw2, htr2]
    norm_num at hsqrt3_gt ⊢
    linarith
  · rw [hq, hw2, htr2]
    norm_num at hsqrt3_lt ⊢
    linarith
  · intro hge
    rw [hd1, hd2, hq, htr1, htr2, hw2] at hge
    have hrank0 : observableRank ((c.layers 0).H 0) = 1 := hrank
    have hinf0 : ‖pauliWeight ((c.layers 0).H 0)‖ = 1 := hinf
    rw [hrank0, hinf0] at hge
    have hdiff' : ‖((2 : ℝ) / 2 ^ 2) • pauliWeightVec (subspaceObs1 hO S) -
        ((1 : ℝ) / 2 ^ 2) • pauliWeightVec (subspaceObs2 hO S)‖ = Real.sqrt 2 / 8 := by
      have h := hdiff
      rw [htr1, htr2] at h
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact h
    rw [hdiff'] at hge
    have hs1_gt : (1 / 10 : ℝ) <
        (1 : ℝ) ^ 2 * (2 / 2 ^ 2) ^ 2 /
          ((1 + 1) ^ 2 * (Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) * (1 : ℝ) * 1) *
            (Real.sqrt 2 / 8)) := by
      have hsqrt6 : Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) < 5 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hsqrt2 : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hden_pos : 0 < (1 + 1 : ℝ) ^ 2 * (Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) * 1 * 1) *
          (Real.sqrt 2 / 8) := by
        have h1 : 0 < Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) := Real.sqrt_pos.mpr (by norm_num)
        have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        positivity
      rw [lt_div_iff₀ hden_pos]
      have hprod : Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) * Real.sqrt 2 < 5 := by
        calc
          Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) * Real.sqrt 2
            < (5 / 2) * 2 :=
              mul_lt_mul hsqrt6 (le_of_lt hsqrt2) (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
          _ = 5 := by norm_num
      have hL_eq : (1 / 10 : ℝ) * ((1 + 1) ^ 2 *
          (Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) * (1 : ℝ) * 1) * (Real.sqrt 2 / 8)) =
          Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) * Real.sqrt 2 / 20 := by ring
      have hR_eq : (1 : ℝ) ^ 2 * (2 / 2 ^ 2) ^ 2 = 1 / 4 := by norm_num
      rw [hL_eq, hR_eq]
      have hdiv : Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) * Real.sqrt 2 / 20 < 5 / 20 :=
        div_lt_div_of_pos_right hprod (by norm_num)
      norm_num at hdiv ⊢
      exact hdiv
    have hs2_gt : (1 / 10 : ℝ) <
        (|(2 : ℝ) / 2 ^ 2| / ((1 / 10000 : ℝ) ^ 1 * Real.sqrt ((2 ^ 2 : ℝ) - 1) * (1 / 2)) -
          (1 / 10000 : ℝ) ^ (1 + 1)) ^ 2 := by
      have hterm : (1 : ℝ) <
          |(2 : ℝ) / 2 ^ 2| / ((1 / 10000 : ℝ) ^ 1 * Real.sqrt ((2 ^ 2 : ℝ) - 1) * (1 / 2)) -
            (1 / 10000 : ℝ) ^ (1 + 1) := by
        have hden_pos : 0 < (1 / 10000 : ℝ) ^ 1 * Real.sqrt ((2 ^ 2 : ℝ) - 1) * (1 / 2) := by
          have : 0 < Real.sqrt ((2 ^ 2 : ℝ) - 1) := Real.sqrt_pos.mpr (by norm_num)
          positivity
        have hdiv : (1000 : ℝ) <
            |(2 : ℝ) / 2 ^ 2| /
              ((1 / 10000 : ℝ) ^ 1 * Real.sqrt ((2 ^ 2 : ℝ) - 1) * (1 / 2)) := by
          rw [lt_div_iff₀ hden_pos]
          norm_num at hsqrt3_lt ⊢
          nlinarith
        norm_num at hdiv ⊢
        linarith
      nlinarith
    have hs_gt : (1 / 10 : ℝ) < min
        ((1 : ℝ) ^ 2 * (2 / 2 ^ 2) ^ 2 /
          ((1 + 1) ^ 2 * (Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) * (1 : ℝ) * 1) *
            (Real.sqrt 2 / 8)))
        ((|(2 : ℝ) / 2 ^ 2| / ((1 / 10000 : ℝ) ^ 1 * Real.sqrt ((2 ^ 2 : ℝ) - 1) * (1 / 2)) -
          (1 / 10000 : ℝ) ^ (1 + 1)) ^ 2) := lt_min hs1_gt hs2_gt
    have hmul : (1 / 10 : ℝ) / (1 / 10000 : ℝ) ^ (4 + 1) * (1 / 10000 : ℝ) ^ 4 = 1000 := by
      norm_num
    have hge' :
        (1 / 10 : ℝ) / (1 / 10000 : ℝ) ^ (4 + 1) * (1 / 10000 : ℝ) ^ 4 - 1 ≤
        1 + (1 / 10000 : ℝ) ^ 4 := by
      have hstep :
          (1 / 10 : ℝ) / (1 / 10000 : ℝ) ^ (4 + 1) * (1 / 10000 : ℝ) ^ 4 ≤
          min
            ((1 : ℝ) ^ 2 * (2 / 2 ^ 2) ^ 2 /
              ((1 + 1) ^ 2 * (Real.sqrt ((2 ^ (2 + 1) : ℝ) - 2) * (1 : ℝ) * 1) *
                (Real.sqrt 2 / 8)))
            ((|(2 : ℝ) / 2 ^ 2| / ((1 / 10000 : ℝ) ^ 1 * Real.sqrt ((2 ^ 2 : ℝ) - 1) * (1 / 2)) -
              (1 / 10000 : ℝ) ^ (1 + 1)) ^ 2) /
            (1 / 10000 : ℝ) ^ (4 + 1) * (1 / 10000 : ℝ) ^ 4 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact div_le_div_of_nonneg_right (le_of_lt hs_gt) (by positivity)
      linarith
    linarith

/-- **Non-degenerate joint-hypothesis witness for repaired Theorem 3.1 and Proposition 3.2**:
exhibits a concrete 2-qubit depth-4 physical noisy VQC with `q = 1/10`, `L_0 = 1`, `ε = 1`,
`L = 4 > 2 L_0 + 1`, nonzero `a^L · w_2`, strictly positive `s'`, and nonzero `|∂ C_1|`, `|∂ C_2|`
satisfying all hypotheses of `NoisyVQC.mitigating_gradient_vanishing` and
`NoisyVQC.deriv_cost1_bound_sharp`. -/
theorem mitigating_gradient_vanishing_witness :
    ∃ (c : NoisyVQC 2 4 1) (O : Matrix (QubitBasis 2) (QubitBasis 2) ℂ)
      (hO : O.IsHermitian) (S : Finset (QubitBasis 2))
      (θ : Fin 4 → Fin 1 → ℝ),
      let O₁ := subspaceObs1 hO S
      let O₂ := subspaceObs2 hO S
      let q := c.noise.noiseParam
      let k₁ := O₁.trace.re / (2 ^ 2 : ℝ)
      let k₂ := O₂.trace.re / (2 ^ 2 : ℝ)
      let w₁ := pauliWeightVec O₁
      let w₂ := pauliWeightVec O₂
      let s' := min
        ((1 : ℝ) ^ 2 * k₂ ^ 2 /
          ((1 + 1) ^ 2 * (2 * Real.sqrt ((2 ^ 2 : ℝ) - 1) *
            (observableRank ((c.layers 0).H 0) : ℝ) * ‖pauliWeight ((c.layers 0).H 0)‖) *
            ‖k₂ • w₁ - k₁ • w₂‖))
        ((|k₂| / (q ^ 1 * Real.sqrt ((2 ^ 2 : ℝ) - 1) * ‖w₂‖) - q ^ (1 + 1)) ^ 2)
      S.Nonempty ∧
      c.noise.IsPhysical ∧
      0 < q ∧ q < 1 ∧
      inner ℝ (pauliCoeffVec (c.outputState θ)) w₂ ≠ 0 ∧
      q ^ 1 * Real.sqrt ((2 ^ 2 : ℝ) - 1) * ‖w₂‖ * (1 + 1) ≤ |k₂| ∧
      |(subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ)| ≤
        |(c.outputState θ * subspaceObs2 hO S).trace.re| ∧
      0 < s' ∧
      0 < |deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ 0 0 t)) (θ 0 0)| ∧
      0 < |deriv (fun t ↦ c.cost2 O₁ O₂ (updateParam θ 0 0 t)) (θ 0 0)| ∧
      |deriv (fun t ↦ c.cost2 O₁ O₂ (updateParam θ 0 0 t)) (θ 0 0)| ≥
        s' / q ^ 4 * |deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ 0 0 t)) (θ 0 0)| - 1 := by
  rcases twoQubitXCircuit_family 4 (by omega) (1 / 10) (by norm_num) (by norm_num) with
    ⟨c, O, hO, S, hS, hphys, hq, _, _, htr1, htr2, _, hw2, hdiff, hrank, hinf, hform⟩
  let t₀ : ℝ := Real.pi / 4
  let θ : Fin 4 → Fin 1 → ℝ := updateParam (fun _ _ ↦ 0) 0 0 t₀
  have hθ0 : θ 0 0 = t₀ := by simp [θ, updateParam_apply_same]
  rcases hform t₀ with ⟨_, htr2_t, haw2, _, hderiv1_t, hC2_all⟩
  rcases hC2_all (by norm_num) with ⟨_, hderiv2_t⟩
  have hsin : Real.sin (2 * t₀) = 1 := by
    have : 2 * t₀ = Real.pi / 2 := by dsimp [t₀]; ring
    rw [this, Real.sin_pi_div_two]
  have hsqrt3_pos : 0 < Real.sqrt ((2 ^ 2 : ℝ) - 1) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt : Real.sqrt ((2 ^ 2 : ℝ) - 1) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hq_pos : 0 < c.noise.noiseParam := by rw [hq]; norm_num
  have haw2_ne :
      inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec (subspaceObs2 hO S)) ≠ 0 := by
    rw [show θ = updateParam (fun _ _ ↦ 0) ⟨0, by omega⟩ 0 t₀ from rfl, haw2]; norm_num
  have hL0 : c.noise.noiseParam ^ 1 * Real.sqrt ((2 ^ 2 : ℝ) - 1) *
      ‖pauliWeightVec (subspaceObs2 hO S)‖ * (1 + 1) ≤
      |(subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ)| := by
    rw [hq, hw2, htr2]; norm_num at hsqrt3_lt ⊢; linarith
  have hthm := c.mitigating_gradient_vanishing hphys hq_pos
    (isHermitian_subspaceObs1 hO S) (isHermitian_subspaceObs2 hO S) θ 0 0 haw2_ne
    (by norm_num : (0 : ℝ) < 1) hL0 (by omega)
  refine ⟨c, O, hO, S, θ, hS, hphys, hq_pos, by rw [hq]; norm_num, haw2_ne, hL0, ?_, ?_, ?_, ?_,
    hthm⟩
  · change |(subspaceObs2 hO S).trace.re / (2 ^ 2 : ℝ)| ≤
      |(c.outputState (updateParam (fun _ _ ↦ 0) ⟨0, by omega⟩ 0 t₀) * subspaceObs2 hO S).trace.re|
    rw [htr2, htr2_t]; norm_num
  · have hrank0 : observableRank ((c.layers 0).H 0) = 1 := hrank
    have hinf0 : ‖pauliWeight ((c.layers 0).H 0)‖ = 1 := hinf
    rw [hq, htr1, htr2, hw2, hrank0, hinf0]
    have hdiff' : ‖((2 : ℝ) / 2 ^ 2) • pauliWeightVec (subspaceObs1 hO S) -
        ((1 : ℝ) / 2 ^ 2) • pauliWeightVec (subspaceObs2 hO S)‖ = Real.sqrt 2 / 8 := by
      have h := hdiff
      rw [htr1, htr2] at h
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact h
    rw [hdiff']
    refine lt_min ?_ ?_
    · have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      positivity
    · refine sq_pos_of_pos ?_
      have hden_pos : 0 < (1 / 10 : ℝ) ^ 1 * Real.sqrt ((2 ^ 2 : ℝ) - 1) * (1 / 2) := by
        positivity
      have hdiv : (1 : ℝ) <
          |(2 : ℝ) / 2 ^ 2| / ((1 / 10 : ℝ) ^ 1 * Real.sqrt ((2 ^ 2 : ℝ) - 1) * (1 / 2)) := by
        rw [lt_div_iff₀ hden_pos]; norm_num at hsqrt3_lt ⊢; linarith
      norm_num at hdiv ⊢
      linarith
  · rw [hθ0]
    have h : deriv (fun u ↦ c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S)
        (updateParam θ 0 0 u)) t₀ = -((1 / 10 : ℝ) ^ 4) := by
      simpa [θ, hsin] using hderiv1_t
    rw [h, abs_neg, abs_of_pos (by positivity)]
    positivity
  · rw [hθ0]
    have h : deriv (fun u ↦ c.cost2 (subspaceObs1 hO S) (subspaceObs2 hO S)
        (updateParam θ 0 0 u)) t₀ = -(1 + (1 / 10 : ℝ) ^ 4) := by
      simpa [θ, hsin] using hderiv2_t
    rw [h, abs_neg, abs_of_pos (by positivity)]
    positivity

end

end Papers.arxiv_2111_13209
