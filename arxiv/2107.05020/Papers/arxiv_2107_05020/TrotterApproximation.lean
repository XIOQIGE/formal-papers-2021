module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjing Cui, Yifeng Xiong, Soon Xin Ng,
   Lajos Hanzo, "Quantum Approximate Optimization Algorithm Based Maximum Likelihood Detection",
   arXiv:2107.05020 (v1), https://arxiv.org/abs/2107.05020. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ParametricLinear
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Papers.arxiv_2107_05020.SystemModel

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Quantum Adiabatic Approximation and Lie–Trotter Product Formula

This module formalizes Section V-A of `arXiv:2107.05020v1` under standard
Lean axioms:
1. The constant-Hamiltonian Schrödinger evolution $|\psi(t)\rangle = e^{-iHt}|\psi(0)\rangle =
   e^{-i(H_f + H_B)t}|\psi(0)\rangle$ (Eq. (28)), TDSE satisfaction and uniqueness, and unitarity
   for symmetric (Hermitian) Hamiltonians.
2. Non-commutativity of Pauli-$Z$ and Pauli-$X$ and of $(H_f, H_B)$ (`Remark 1`), explicit
   commutator matrix elements for diagonal Hamiltonians against $H_B$, and non-commutativity of
   the corresponding exponentials $e^{-i(H_f + H_B)t} \ne e^{-i H_f t} e^{-i H_B t}$ for small
   $t > 0$.
3. First-order Baker–Campbell–Hausdorff / Lie–Trotter slice error bounds (Eq. (30)), global
   $O(t^2/r)$ Lie–Trotter convergence
   $\lim_{r \to \infty} (e^{-i H_f t / r} e^{-i H_B t / r})^r = e^{-i(H_f + H_B)t}$ (Eq. (29))
   via `OperatorSplitting`, and the discrete time-slice Trotter product with circuit depth $2pr$
   (Eq. (31)).

## Main declarations

- `Papers.arxiv_2107_05020.negImagOp`,
  `Papers.arxiv_2107_05020.tdseConstPropagator`,
  `Papers.arxiv_2107_05020.tdseConstPropagator_mem_unitary`,
  `Papers.arxiv_2107_05020.hasDerivAt_tdseConstPropagator`,
  `Papers.arxiv_2107_05020.eq_tdseConstPropagator_of_hasDerivWithinAt`:
  constant-Hamiltonian Schrödinger propagator $e^{-iHt}$ (Eq. (28)), unitarity, TDSE, and
  uniqueness.
- `Papers.arxiv_2107_05020.commutatorOp_pauliZOp_pauliXOp_eq`,
  `Papers.arxiv_2107_05020.commutatorOp_diagBasisOp_qaoaMixerHamiltonian_ket_apply`,
  `Papers.arxiv_2107_05020.commutatorOp_diagBasisOp_qaoaMixerHamiltonian_ne_zero`,
  `Papers.arxiv_2107_05020.mlBitObjective_sub_bitFlip`,
  `Papers.arxiv_2107_05020.commutatorOp_mlProblem_qaoaMixer_ne_zero`,
  `Papers.arxiv_2107_05020.exp_add_ne_exp_mul_exp_of_commutator_ne_zero`,
  `Papers.arxiv_2107_05020.tdseConstPropagator_add_ne_comp_of_matchedFilter`:
  non-commutativity of $(H_f, H_B)$ (`Remark 1`) and failure of exponential factorization.
- `Papers.arxiv_2107_05020.trotterFirstOrder_comp`,
  `Papers.arxiv_2107_05020.norm_tdseConstPropagator_sub_lieTrotter_slice_le`,
  `Papers.arxiv_2107_05020.norm_trotterProduct_sub_tdseConstPropagator_le`,
  `Papers.arxiv_2107_05020.tendsto_trotterProduct_tdseConstPropagator`,
  `Papers.arxiv_2107_05020.tendsto_trotterProduct_mlProblemHamiltonian`,
  `Papers.arxiv_2107_05020.trotterTimeSliceGrid`,
  `Papers.arxiv_2107_05020.trotterSlicePropagator`,
  `Papers.arxiv_2107_05020.trotterAdiabaticProduct`,
  `Papers.arxiv_2107_05020.trotterAdiabaticProduct_mem_unitary`,
  `Papers.arxiv_2107_05020.trotterAdiabaticProduct_eq31_counterexample`,
  `Papers.arxiv_2107_05020.trotterSlicePropagator_div_pow`,
  `Papers.arxiv_2107_05020.norm_trotterEqualStepProduct_sub_tdseConstPropagator_le`,
  `Papers.arxiv_2107_05020.tendsto_trotterEqualStepProduct_tdseConstPropagator`,
  `Papers.arxiv_2107_05020.trotterCircuitDepth`:
  Eqs. (29)–(31) Trotter bounds, asymptotic Trotter product convergence, discrete time-slice
  product, Eq. (31) counterexample, equal-step convergence repair, and circuit depth $2pr$.

## Source correspondence

- `qaoa_ml.tex`:
  - Section V-A (`\label{sec:qaoa}`, Remark 1, Eqs. (28)–(31), lines 449–483).

## Formalization Notes

- **Section V-A Eq. (31) (lines 476–482)**: The displayed factorization
  $U(H, T) = e^{-iHT} = \prod_{k=1}^p (e^{-i H_f t_k / r} e^{-i H_B t_k / r})^r$ sets
  $t_k = (k-1)\Delta$ with $\Delta = T/p$ (so $t_1 = 0$, $t_p = T - \Delta$, and line 482 writes
  $U(H, t_k) = e^{-i H_f t_k / r} e^{-i H_B t_k / r}$ omitting the exponent $r$). At $p = 1$,
  $t_1 = 0$ collapses the product to the identity operator $I \ne e^{-i(H_f + H_B)T}$
  (`trotterAdiabaticProduct_eq31_counterexample`); replacing $t_k$ by the constant step size
  $\Delta = T/p$ gives $(U_{\mathrm{slice}}(T/p, r))^p = U_{\mathrm{slice}}(T, pr) \to
  e^{-i(H_f + H_B)T}$ as $r \to \infty$ (`tendsto_trotterEqualStepProduct_tdseConstPropagator`).
-/

@[expose] public section

open Complex Filter Metric Set TauCeti TauCeti.Semigroups Topology
open scoped BigOperators InnerProductSpace Interval

namespace Papers.arxiv_2107_05020

/-! ### Constant-Hamiltonian Schrödinger Propagator $e^{-iHt}$ (Eq. (28)) -/

/-- Bounded skew-adjoint generator $-i H$ of a linear operator $H$ on `QubitSpace N`. -/
noncomputable def negImagOp {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) :
    QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
  (-Complex.I) • H.toContinuousLinearMap

/-- Definitional expansion of `negImagOp`. -/
lemma negImagOp_def {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) :
    negImagOp H = (-Complex.I) • H.toContinuousLinearMap := rfl

/-- Evaluation of `negImagOp H` on a state vector $\psi$. -/
@[simp, grind =]
lemma negImagOp_apply {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    (ψ : QuantumInformation.QubitSpace N) :
    negImagOp H ψ = (-Complex.I) • H ψ := rfl

private lemma star_negImagOp {N : ℕ}
    {H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hH : H.IsSymmetric) :
    star (negImagOp H) = -negImagOp H := by
  have hsa : IsSelfAdjoint H.toContinuousLinearMap :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hH
  rw [negImagOp_def, star_smul, star_def, map_neg, Complex.conj_I, hsa.star_eq, neg_smul]

private lemma norm_negImagOp {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) :
    ‖negImagOp H‖ = ‖H.toContinuousLinearMap‖ := by
  rw [negImagOp_def, norm_smul, norm_neg, Complex.norm_I, one_mul]

private lemma negImagOp_add {N : ℕ}
    (H₁ H₂ : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) :
    negImagOp (H₁ + H₂) = negImagOp H₁ + negImagOp H₂ := by
  ext ψ z
  simp [negImagOp_apply, smul_add]

private lemma negImagOp_neg {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) :
    negImagOp (-H) = -negImagOp H := by
  ext ψ z
  simp [negImagOp_apply]

/-- Constant-Hamiltonian unitary Schrödinger propagator $U(H, t) = e^{-iHt}$ on `QubitSpace N`
(Eq. (28)). -/
noncomputable def tdseConstPropagator {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (t : ℝ) :
    QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.toContinuousLinearMap)

/-- Definitional expansion of `tdseConstPropagator`. -/
lemma tdseConstPropagator_def {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (t : ℝ) :
    tdseConstPropagator H t =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H.toContinuousLinearMap) := rfl

private lemma tdseConstPropagator_eq_exp_smul {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (t : ℝ) :
    tdseConstPropagator H t = NormedSpace.exp (t • negImagOp H) := by
  rw [tdseConstPropagator_def, negImagOp_def]
  congr 1
  ext ψ z
  simp only [smul_apply, PiLp.smul_apply, Complex.real_smul, LinearMap.coe_toContinuousLinearMap']
  ring

private lemma tdseConstPropagator_eq_exp_complex_smul {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (t : ℝ) :
    tdseConstPropagator H t = NormedSpace.exp ((t : ℂ) • negImagOp H) := by
  rw [tdseConstPropagator_def, negImagOp_def, smul_smul, mul_comm]

private lemma exp_restrictScalars_apply {N : ℕ}
    (T : QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N)
    (ψ : QuantumInformation.QubitSpace N) :
    NormedSpace.exp (T.restrictScalars ℝ) ψ = NormedSpace.exp T ψ := by
  let +nondep : NormedAlgebra ℚ (QuantumInformation.QubitSpace N →L[ℝ]
      QuantumInformation.QubitSpace N) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (QuantumInformation.QubitSpace N →L[ℂ]
      QuantumInformation.QubitSpace N) := .restrictScalars ℚ ℂ _
  let f : (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) →+*
      (QuantumInformation.QubitSpace N →L[ℝ] QuantumInformation.QubitSpace N) :=
    { toFun := ContinuousLinearMap.restrictScalars ℝ
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hf : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun S ↦
    ContinuousLinearMap.opNorm_le_bound _ (by simp) fun v ↦ by
      change ‖S v‖ ≤ 1 * ‖S‖ * ‖v‖
      rw [one_mul]
      exact S.le_opNorm v
  exact congrArg (fun L : QuantumInformation.QubitSpace N →L[ℝ]
      QuantumInformation.QubitSpace N ↦ L ψ) (NormedSpace.map_exp f hf T).symm

private lemma pow_tdseConstPropagator {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    (t : ℝ) (r : ℕ) :
    (tdseConstPropagator H t) ^ r = tdseConstPropagator H ((r : ℝ) * t) := by
  induction r with
  | zero => simp [tdseConstPropagator_def]
  | succ r ih =>
    rw [pow_succ', ih, tdseConstPropagator_eq_exp_complex_smul,
      tdseConstPropagator_eq_exp_complex_smul, tdseConstPropagator_eq_exp_complex_smul,
      ContinuousLinearMap.mul_def, ← ContinuousLinearMap.exp_add_smul, ← Complex.ofReal_add]
    congr 2
    push_cast
    ring

/-- At $t = 0$, `tdseConstPropagator H 0 = 1`. -/
@[simp]
lemma tdseConstPropagator_zero {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) :
    tdseConstPropagator H 0 = 1 := by
  simp [tdseConstPropagator_def]

/-- Group law $e^{-iH(s + t)} = e^{-iHs} e^{-iHt}$ for `tdseConstPropagator`. -/
lemma tdseConstPropagator_add {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (s t : ℝ) :
    tdseConstPropagator H (s + t) = tdseConstPropagator H s * tdseConstPropagator H t := by
  rw [tdseConstPropagator_eq_exp_complex_smul, tdseConstPropagator_eq_exp_complex_smul,
    tdseConstPropagator_eq_exp_complex_smul, ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.exp_add_smul, ← Complex.ofReal_add]

/-- Negated-Hamiltonian symmetry `tdseConstPropagator (-H) (-t) = tdseConstPropagator H t`. -/
private lemma tdseConstPropagator_neg_neg {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (t : ℝ) :
    tdseConstPropagator (-H) (-t) = tdseConstPropagator H t := by
  rw [tdseConstPropagator_def, tdseConstPropagator_def]
  congr 1
  ext ψ z
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', LinearMap.neg_apply, PiLp.neg_apply, Complex.ofReal_neg]
  ring

/-- Unitarity of `tdseConstPropagator H t` whenever $H$ is symmetric (Hermitian). -/
theorem tdseConstPropagator_mem_unitary {N : ℕ}
    {H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hH : H.IsSymmetric) (t : ℝ) :
    tdseConstPropagator H t ∈
      unitary (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) := by
  have hlin : linearPropagator (fun _ : ℝ ↦ negImagOp H) t 0 = tdseConstPropagator H t := by
    rw [linearPropagator_const, sub_zero, ← tdseConstPropagator_eq_exp_smul]
  rw [← hlin]
  have hmem := fun u ↦ dysonSeries_mem_unitary (continuous_const (y := negImagOp H)).neg
    (fun _ ↦ by simp [star_negImagOp hH]) u
  have hstar : star (dysonSeries (-fun _ : ℝ ↦ negImagOp H) t) =
      dysonSeriesLeft (fun _ : ℝ ↦ negImagOp H) t := by
    rw [← mul_one (star (dysonSeries (-fun _ : ℝ ↦ negImagOp H) t)),
      ← dysonSeries_neg_mul_dysonSeriesLeft (continuous_const (y := negImagOp H)) t,
      ← mul_assoc, Unitary.star_mul_self_of_mem (hmem t), one_mul]
  rw [linearPropagator_def]
  exact Submonoid.mul_mem _ (hstar ▸ Unitary.star_mem (hmem t)) (hmem 0)

/-- Norm preservation $\|e^{-iHt}\psi\| = \|\psi\|$ for symmetric Hamiltonians $H$. -/
@[simp]
lemma norm_tdseConstPropagator {N : ℕ}
    {H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hH : H.IsSymmetric) (t : ℝ) (ψ : QuantumInformation.QubitSpace N) :
    ‖tdseConstPropagator H t ψ‖ = ‖ψ‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (tdseConstPropagator_mem_unitary hH t) ψ

/-- **Constant-Hamiltonian Schrödinger Equation (Eq. (28))**:
$|\psi(t)\rangle = e^{-iHt}|\psi_0\rangle$ satisfies
$\frac{\mathrm{d}}{\mathrm{d}t}|\psi(t)\rangle = -i H|\psi(t)\rangle$ for all
$t \in \mathbb{R}$. -/
theorem hasDerivAt_tdseConstPropagator {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    (ψ₀ : QuantumInformation.QubitSpace N) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ tdseConstPropagator H s ψ₀)
      ((-Complex.I) • H (tdseConstPropagator H t ψ₀)) t := by
  have hlin := hasDerivAt_linearPropagator_left (continuous_const (y := negImagOp H)) t 0
  have hrew : (fun s : ℝ ↦ tdseConstPropagator H s ψ₀) =
      fun s : ℝ ↦ linearPropagator (fun _ : ℝ ↦ negImagOp H) s 0 ψ₀ := by
    funext s
    rw [linearPropagator_const, sub_zero, ← tdseConstPropagator_eq_exp_smul]
  rw [hrew]
  let ev : (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) →L[ℝ]
      QuantumInformation.QubitSpace N :=
    (ContinuousLinearMap.apply ℂ (QuantumInformation.QubitSpace N) ψ₀).restrictScalars ℝ
  refine (ev.hasFDerivAt.comp_hasDerivAt t hlin).congr_deriv ?_
  change (negImagOp H * linearPropagator (fun _ : ℝ ↦ negImagOp H) t 0) ψ₀ = _
  rw [linearPropagator_const, sub_zero, ← tdseConstPropagator_eq_exp_smul,
    mul_apply_eq_comp, negImagOp_apply]

/-- **Uniqueness for Eq. (28)**: any continuous curve on $[0, \infty)$ solving
$i \frac{\mathrm{d}}{\mathrm{d}t}|\psi(t)\rangle = H|\psi(t)\rangle$ agrees with
$e^{-iHt}|\psi(0)\rangle$ (and for $H = H_f + H_B$, with $e^{-i(H_f + H_B)t}|\psi(0)\rangle$). -/
theorem eq_tdseConstPropagator_of_hasDerivWithinAt {N : ℕ}
    (H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    {ψ : ℝ → QuantumInformation.QubitSpace N}
    (hψ_cont : ContinuousOn ψ (Ici 0))
    (hψ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt ψ ((-Complex.I) • H (ψ t)) (Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ψ t = tdseConstPropagator H t (ψ 0) := by
  have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
    (A := (negImagOp H).restrictScalars ℝ) hψ_cont
    (fun s hs ↦ by simpa [negImagOp_apply] using hψ s hs) ht
  refine heq.trans ?_
  have hsmul : t • (negImagOp H).restrictScalars ℝ = (t • negImagOp H).restrictScalars ℝ := rfl
  rw [tdseConstPropagator_eq_exp_smul, hsmul, exp_restrictScalars_apply]

/-! ### Non-Commutativity (`Remark 1`) and Failure of Exponential Factorization -/

/-- Pauli commutator $[\sigma_z^{(k)}, \sigma_x^{(k)}] = 2i \sigma_y^{(k)}$ (Section V-A). -/
theorem commutatorOp_pauliZOp_pauliXOp_eq {N : ℕ} (k : Fin N) :
    QuantumInformation.commutatorOp (QuantumInformation.pauliZOp k)
      (QuantumInformation.pauliXOp k) =
      (2 * Complex.I) • QuantumInformation.pauliYOp k :=
  QuantumInformation.commutatorOp_pauliZOp_pauliXOp_same k

/-- Pauli commutator antisymmetry
$[\sigma_x^{(k)}, \sigma_z^{(k)}] = -[\sigma_z^{(k)}, \sigma_x^{(k)}]$. -/
theorem commutatorOp_pauliXOp_pauliZOp_eq {N : ℕ} (k : Fin N) :
    QuantumInformation.commutatorOp (QuantumInformation.pauliXOp k)
      (QuantumInformation.pauliZOp k) =
      -((2 * Complex.I) • QuantumInformation.pauliYOp k) := by
  rw [QuantumInformation.commutatorOp_skew, commutatorOp_pauliZOp_pauliXOp_eq]

/-- $\sigma_z^{(k)}$ and $\sigma_x^{(k)}$ do not commute:
$[\sigma_z^{(k)}, \sigma_x^{(k)}] \ne 0$. -/
theorem commutatorOp_pauliZOp_pauliXOp_ne_zero {N : ℕ} (k : Fin N) :
    QuantumInformation.commutatorOp (QuantumInformation.pauliZOp k)
      (QuantumInformation.pauliXOp k) ≠ 0 := by
  intro h0
  let z₀ : Fin N → Bool := fun _ ↦ false
  have hv := congrArg (fun T : QuantumInformation.QubitSpace N →ₗ[ℂ]
      QuantumInformation.QubitSpace N ↦
    (T (QuantumInformation.ket z₀)).ofLp (QuantumInformation.bitFlip k z₀)) h0
  rw [commutatorOp_pauliZOp_pauliXOp_eq] at hv
  simp [QuantumInformation.pauliYOp_apply, QuantumInformation.ket_apply, z₀] at hv

private lemma ofLp_sum_qubitSpace'' {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → QuantumInformation.QubitSpace N) (z : Fin N → Bool) :
    (∑ i ∈ s, f i).ofLp z = ∑ i ∈ s, (f i).ofLp z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma bitFlip_bitFlip_eq_self_iff {N : ℕ} (j k : Fin N) (z : Fin N → Bool) :
    QuantumInformation.bitFlip j (QuantumInformation.bitFlip k z) = z ↔ j = k := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact QuantumInformation.bitFlip_bitFlip j z⟩
  by_contra hjk
  have hk := congrFun h k
  rw [QuantumInformation.bitFlip_ne (QuantumInformation.bitFlip k z) (Ne.symm hjk),
    QuantumInformation.bitFlip_same] at hk
  cases z k <;> simp at hk

private lemma qaoaMixerHamiltonian_ket_apply_bitFlip {N : ℕ} (z : Fin N → Bool) (k : Fin N) :
    (QuantumInformation.qaoaMixerHamiltonian (QuantumInformation.ket z)).ofLp
      (QuantumInformation.bitFlip k z) = 1 := by
  rw [QuantumInformation.qaoaMixerHamiltonian_apply, ofLp_sum_qubitSpace'',
    Finset.sum_eq_single k]
  · simp [QuantumInformation.pauliXOp_apply, QuantumInformation.ket_apply]
  · intro j _ hjk
    simp [QuantumInformation.pauliXOp_apply, QuantumInformation.ket_apply,
      bitFlip_bitFlip_eq_self_iff, hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- **Commutator Matrix-Element Formula for Diagonal Hamiltonians and the QAOA Mixer**: for any
real potential $f : \{0, 1\}^N \to \mathbb{R}$, bitstring $z \in \{0, 1\}^N$, and qubit index $k$,
the $\tau_k(z)$-coordinate of $[\mathrm{diagBasisOp}(f), H_B]|z\rangle$ equals
$f(\tau_k(z)) - f(z)$. -/
theorem commutatorOp_diagBasisOp_qaoaMixerHamiltonian_ket_apply {N : ℕ}
    (f : (Fin N → Bool) → ℝ) (z : Fin N → Bool) (k : Fin N) :
    (QuantumInformation.commutatorOp (QuantumInformation.diagBasisOp f)
      QuantumInformation.qaoaMixerHamiltonian (QuantumInformation.ket z)).ofLp
      (QuantumInformation.bitFlip k z) =
      ((f (QuantumInformation.bitFlip k z) - f z : ℝ) : ℂ) := by
  rw [QuantumInformation.commutatorOp_apply, PiLp.sub_apply, QuantumInformation.diagBasisOp_apply,
    QuantumInformation.diagBasisOp_ket, map_smul, PiLp.smul_apply, smul_eq_mul,
    qaoaMixerHamiltonian_ket_apply_bitFlip, mul_one, mul_one, Complex.ofReal_sub]

/-- **Non-Commutativity Criterion for Diagonal Hamiltonians and the QAOA Mixer**: if a real
potential $f : \{0, 1\}^N \to \mathbb{R}$ changes value under flipping qubit $k$ at some bitstring
$z$ ($f(\tau_k(z)) \ne f(z)$), then $[\mathrm{diagBasisOp}(f), H_B] \ne 0$. -/
theorem commutatorOp_diagBasisOp_qaoaMixerHamiltonian_ne_zero {N : ℕ}
    {f : (Fin N → Bool) → ℝ} {z : Fin N → Bool} {k : Fin N}
    (h : f (QuantumInformation.bitFlip k z) ≠ f z) :
    QuantumInformation.commutatorOp (QuantumInformation.diagBasisOp f)
      QuantumInformation.qaoaMixerHamiltonian ≠ 0 := by
  intro hcomm
  have hval :=
    congrArg (fun T : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N ↦
      (T (QuantumInformation.ket z)).ofLp (QuantumInformation.bitFlip k z)) hcomm
  rw [commutatorOp_diagBasisOp_qaoaMixerHamiltonian_ket_apply] at hval
  simp only [LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply, Complex.ofReal_eq_zero,
    sub_eq_zero] at hval
  exact h hval

private lemma bitToBpsk_bitFlip_same {N : ℕ} (k : Fin N) (z : Fin N → Bool) :
    bitToBpsk (QuantumInformation.bitFlip k z) k = -bitToBpsk z k := by simp [bitToBpsk_apply]

private lemma bitToBpsk_bitFlip_ne {N : ℕ} {k j : Fin N} (z : Fin N → Bool) (hjk : j ≠ k) :
    bitToBpsk (QuantumInformation.bitFlip k z) j = bitToBpsk z j := by
  simp [bitToBpsk_apply, QuantumInformation.bitFlip_ne z hjk]

private lemma sum_quad_sub_bitFlip {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (k : Fin N) (z : Fin N → Bool) :
    (∑ i : Fin N, ∑ j : Fin N, A i j * (bitToBpsk z i * bitToBpsk z j)) -
      (∑ i : Fin N, ∑ j : Fin N,
        A i j * (bitToBpsk (QuantumInformation.bitFlip k z) i *
          bitToBpsk (QuantumInformation.bitFlip k z) j)) =
      4 * bitToBpsk z k * ∑ j ∈ Finset.univ.erase k, A k j * bitToBpsk z j := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have hrow_k :
      (∑ j : Fin N, A k j * (bitToBpsk z k * bitToBpsk z j)) -
        (∑ j : Fin N, A k j * (bitToBpsk (QuantumInformation.bitFlip k z) k *
          bitToBpsk (QuantumInformation.bitFlip k z) j)) =
        2 * bitToBpsk z k * ∑ j ∈ Finset.univ.erase k, A k j * bitToBpsk z j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    have hkk : A k k * (bitToBpsk z k * bitToBpsk z k) -
        A k k * (bitToBpsk (QuantumInformation.bitFlip k z) k *
          bitToBpsk (QuantumInformation.bitFlip k z) k) = 0 := by
      rw [bitToBpsk_bitFlip_same]; ring
    rw [hkk, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [bitToBpsk_bitFlip_same, bitToBpsk_bitFlip_ne z (Finset.ne_of_mem_erase hj)]; ring
  have hrows_ne :
      (∑ i ∈ Finset.univ.erase k, ((∑ j : Fin N, A i j * (bitToBpsk z i * bitToBpsk z j)) -
        ∑ j : Fin N, A i j * (bitToBpsk (QuantumInformation.bitFlip k z) i *
          bitToBpsk (QuantumInformation.bitFlip k z) j))) =
        2 * bitToBpsk z k * ∑ i ∈ Finset.univ.erase k, A k i * bitToBpsk z i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    have hrest : (∑ j ∈ Finset.univ.erase k, (A i j * (bitToBpsk z i * bitToBpsk z j) -
        A i j * (bitToBpsk (QuantumInformation.bitFlip k z) i *
          bitToBpsk (QuantumInformation.bitFlip k z) j))) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [bitToBpsk_bitFlip_ne z hik, bitToBpsk_bitFlip_ne z (Finset.ne_of_mem_erase hj),
          sub_self]
    have hAik : A i k = A k i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hA k) i
    rw [hrest, zero_add, bitToBpsk_bitFlip_ne z hik, bitToBpsk_bitFlip_same, hAik]; ring
  rw [hrow_k, hrows_ne]; ring

private lemma sum_lin_sub_bitFlip {N : ℕ} (b : Fin N → ℝ) (k : Fin N) (z : Fin N → Bool) :
    (∑ i : Fin N, 2 * b i * bitToBpsk z i) -
      (∑ i : Fin N, 2 * b i * bitToBpsk (QuantumInformation.bitFlip k z) i) =
      4 * b k * bitToBpsk z k := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have hrest : (∑ i ∈ Finset.univ.erase k, (2 * b i * bitToBpsk z i -
      2 * b i * bitToBpsk (QuantumInformation.bitFlip k z) i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [bitToBpsk_bitFlip_ne z (Finset.ne_of_mem_erase hi), sub_self]
  rw [hrest, zero_add, bitToBpsk_bitFlip_same]; ring

/-- Single-bit-flip difference formula for the full ML bitstring objective `mlBitObjective`:
for any symmetric matrix $\mathbf{A}$,
$f(z) - f(\tau_k(z)) = 4 s_k (\sum_{j \ne k} A_{k,j} s_j - b_k)$ where $s = g(z)$. -/
lemma mlBitObjective_sub_bitFlip {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (b : Fin N → ℝ) (c : ℝ) (k : Fin N) (z : Fin N → Bool) :
    mlBitObjective A b c z - mlBitObjective A b c (QuantumInformation.bitFlip k z) =
      4 * bitToBpsk z k * ((∑ j ∈ Finset.univ.erase k, A k j * bitToBpsk z j) - b k) := by
  rw [mlBitObjective_apply, mlBitObjective_apply,
    ← mlQuadExpansion_eq_mlBpskObjective hA b c (isBpskVec_bitToBpsk z),
    ← mlQuadExpansion_eq_mlBpskObjective hA b c
      (isBpskVec_bitToBpsk (QuantumInformation.bitFlip k z)),
    mlQuadExpansion_def, mlQuadExpansion_def]
  linarith [sum_quad_sub_bitFlip hA k z, sum_lin_sub_bitFlip b k z]

/-- **Non-Commutativity of the ML Problem Hamiltonian and the QAOA Mixer (Remark 1)**: for any
symmetric matrix $\mathbf{A} \in \mathbb{R}^{N \times N}$, vector $\mathbf{b} \in \mathbb{R}^N$,
scalar $c \in \mathbb{R}$, and antenna index $k$ with $b_k \ne 0$, the problem Hamiltonian $H_f$
and mixer Hamiltonian $H_B$ do not commute: $[H_f, H_B] \ne 0$. -/
theorem commutatorOp_mlProblem_qaoaMixer_ne_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) {b : Fin N → ℝ} (c : ℝ) {k : Fin N}
    (hbk : b k ≠ 0) :
    QuantumInformation.commutatorOp (mlProblemHamiltonian A b c)
      QuantumInformation.qaoaMixerHamiltonian ≠ 0 := by
  rw [mlProblemHamiltonian_eq_diagBasisOp]
  let z₀ : Fin N → Bool := fun _ ↦ false
  let z₁ : Fin N → Bool := fun _ ↦ true
  by_cases hz₀ : mlBitObjective A b c (QuantumInformation.bitFlip k z₀) ≠ mlBitObjective A b c z₀
  · exact commutatorOp_diagBasisOp_qaoaMixerHamiltonian_ne_zero hz₀
  · push Not at hz₀
    have hz₁ :
        mlBitObjective A b c (QuantumInformation.bitFlip k z₁) ≠ mlBitObjective A b c z₁ := by
      intro hEq
      have h0 := mlBitObjective_sub_bitFlip hA b c k z₀
      have h1 := mlBitObjective_sub_bitFlip hA b c k z₁
      rw [hz₀, sub_self] at h0; rw [hEq, sub_self] at h1
      simp only [z₀, z₁, bitToBpsk_apply, QuantumInformation.bitSpin_false,
        QuantumInformation.bitSpin_true, mul_one, mul_neg] at h0 h1
      have hsum : (∑ x ∈ Finset.univ.erase k, -A k x) = -∑ x ∈ Finset.univ.erase k, A k x :=
        Finset.sum_neg_distrib (f := fun x ↦ A k x)
      rw [hsum] at h1
      exact hbk (by linarith)
    exact commutatorOp_diagBasisOp_qaoaMixerHamiltonian_ne_zero hz₁

/-- **Failure of Exponential Factorization for Non-Commuting Operators**: if two bounded operators
$A, B$ do not commute ($A B \ne B A$), then there exists $t_0 > 0$ such that
$\exp(t(A + B)) \ne \exp(tA)\exp(tB)$ for all $t \in (0, t_0)$. -/
theorem exp_add_ne_exp_mul_exp_of_commutator_ne_zero {N : ℕ}
    {A B : QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N}
    (hcomm : A * B ≠ B * A) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      NormedSpace.exp (t • (A + B)) ≠ NormedSpace.exp (t • A) * NormedSpace.exp (t • B) := by
  let +nondep : NormedAlgebra ℚ (QuantumInformation.QubitSpace N →L[ℝ]
      QuantumInformation.QubitSpace N) := .restrictScalars ℚ ℝ _
  let A' := A.restrictScalars ℝ
  let B' := B.restrictScalars ℝ
  let C' := B' * A' - A' * B'
  have hC' : C' ≠ 0 := by
    intro h0
    apply hcomm
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := congrArg (fun T ↦ T v) h0
    change B (A v) - A (B v) = 0 at hv
    exact (sub_eq_zero.mp hv).symm
  have hC'_pos : 0 < ‖C'‖ := norm_pos_iff.mpr hC'
  let D : ℝ → QuantumInformation.QubitSpace N →L[ℝ] QuantumInformation.QubitSpace N :=
    fun t ↦ NormedSpace.exp (t • (A' + B')) -
      NormedSpace.exp (t • A') * NormedSpace.exp (t • B')
  let D' : ℝ → QuantumInformation.QubitSpace N →L[ℝ] QuantumInformation.QubitSpace N :=
    fun t ↦ (A' + B') * NormedSpace.exp (t • (A' + B')) -
      (A' * NormedSpace.exp (t • A') * NormedSpace.exp (t • B') +
        NormedSpace.exp (t • A') * (B' * NormedSpace.exp (t • B')))
  have hD0 : D 0 = 0 := by simp [D]
  have hD'0 : D' 0 = 0 := by simp [D']
  have hdD : ∀ t : ℝ, HasDerivAt D (D' t) t := fun t ↦ by
    have hAB := hasDerivAt_exp_smul_const' (A' + B') t
    have hA := hasDerivAt_exp_smul_const' A' t
    have hB := hasDerivAt_exp_smul_const' B' t
    refine (hAB.sub (hA.mul hB)).congr_deriv ?_
    simp only [D', mul_assoc]
  have hD'_cont : Continuous D' := by
    dsimp only [D']
    exact (continuous_const.mul (NormedSpace.exp_continuous.comp
      (continuous_id.smul continuous_const))).sub
      (((continuous_const.mul (NormedSpace.exp_continuous.comp
        (continuous_id.smul continuous_const))).mul (NormedSpace.exp_continuous.comp
          (continuous_id.smul continuous_const))).add
        ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
          (continuous_const.mul (NormedSpace.exp_continuous.comp
            (continuous_id.smul continuous_const)))))
  have hdD'0 : HasDerivAt D' C' (0 : ℝ) := by
    have hAB := hasDerivAt_exp_smul_const' (A' + B') (0 : ℝ)
    have hA := hasDerivAt_exp_smul_const' A' (0 : ℝ)
    have hB := hasDerivAt_exp_smul_const' B' (0 : ℝ)
    have hL := (hasDerivAt_const (0 : ℝ) (A' + B')).mul hAB
    have hR1 := ((hasDerivAt_const (0 : ℝ) A').mul hA).mul hB
    have hR2 := hA.mul ((hasDerivAt_const (0 : ℝ) B').mul hB)
    refine (hL.sub (hR1.add hR2)).congr_deriv ?_
    simp only [Pi.mul_apply, zero_smul, NormedSpace.exp_zero, zero_add, mul_one, one_mul, C']
    simp only [add_mul, mul_add]
    abel
  have h_little : (fun s : ℝ ↦ D' s - D' 0 - s • C') =o[𝓝 (0 : ℝ)] id :=
    hdD'0.isLittleO.congr' (by filter_upwards with x; simp) (by filter_upwards with x; simp)
  rw [Asymptotics.isLittleO_iff] at h_little
  obtain ⟨t₀, ht₀_pos, ht₀_ball⟩ :=
    Metric.mem_nhds_iff.mp (h_little (show 0 < ‖C'‖ / 4 by positivity))
  refine ⟨t₀, ht₀_pos, fun t ht hEq ↦ ?_⟩
  have hDt0 : D t = 0 := by
    dsimp only [D]
    rw [sub_eq_zero]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := congrArg (fun T : QuantumInformation.QubitSpace N →L[ℂ]
        QuantumInformation.QubitSpace N ↦ T v) hEq
    rw [mul_apply_eq_comp] at hv
    have hsmul1 : t • (A' + B') = (t • (A + B)).restrictScalars ℝ := rfl
    have hsmulA : t • A' = (t • A).restrictScalars ℝ := rfl
    have hsmulB : t • B' = (t • B).restrictScalars ℝ := rfl
    rw [mul_apply_eq_comp, hsmul1, hsmulA, hsmulB, exp_restrictScalars_apply,
      exp_restrictScalars_apply, exp_restrictScalars_apply]
    exact hv
  have hint_eq : D t - (t ^ 2 / 2) • C' = ∫ s in (0 : ℝ)..t, (D' s - s • C') := by
    have h1 : D t = ∫ s in (0 : ℝ)..t, D' s := by
      rw [← sub_zero (D t), ← hD0]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdD s)
        (hD'_cont.intervalIntegrable 0 t)).symm
    have h2 : (t ^ 2 / 2) • C' = ∫ s in (0 : ℝ)..t, s • C' := by
      have hid : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by rw [integral_id]; ring
      rw [intervalIntegral.integral_smul_const, hid]
    rw [h1, h2]
    exact (intervalIntegral.integral_sub (hD'_cont.intervalIntegrable 0 t)
      ((continuous_id.smul continuous_const).intervalIntegrable 0 t)).symm
  have hbd_int : ∀ s ∈ Ι (0 : ℝ) t, ‖D' s - s • C'‖ ≤ (‖C'‖ / 4) * s := fun s hs ↦ by
    rw [Set.uIoc_of_le ht.1.le] at hs
    have hs_ball : s ∈ Metric.ball (0 : ℝ) t₀ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs.1]
      exact hs.2.trans_lt ht.2
    have hlin := ht₀_ball hs_ball
    dsimp only [Set.mem_ofPred_eq, id_eq] at hlin
    rw [hD'0, sub_zero, Real.norm_eq_abs, abs_of_pos hs.1] at hlin
    exact hlin
  have hnorm_le : ‖D t - (t ^ 2 / 2) • C'‖ ≤ (‖C'‖ / 4) * (t ^ 2 / 2) := by
    rw [hint_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun s : ℝ ↦ (‖C'‖ / 4) * s) ht.1.le
      (Filter.Eventually.of_forall fun s hs ↦
        hbd_int s (by rw [Set.uIoc_of_le ht.1.le]; exact hs))
      ((continuous_const.mul continuous_id).intervalIntegrable 0 t)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have ht_pos : 0 < t := ht.1
  rw [hDt0, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at hnorm_le
  have ht2 : 0 < t ^ 2 / 2 := by positivity
  nlinarith

/-- **Non-Factorizability of $e^{-i(H_f + H_B)t}$ under Matched-Filter Non-Commutativity**:
when $\mathbf{A}$ is symmetric and $b_k \ne 0$, there exists $t_0 > 0$ such that
$e^{-i(H_f + H_B)t} \ne e^{-i H_f t} e^{-i H_B t}$ for all $t \in (0, t_0)$. -/
theorem tdseConstPropagator_add_ne_comp_of_matchedFilter {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) {b : Fin N → ℝ} (c : ℝ) {k : Fin N}
    (hbk : b k ≠ 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      tdseConstPropagator (mlProblemHamiltonian A b c + QuantumInformation.qaoaMixerHamiltonian) t ≠
        tdseConstPropagator (mlProblemHamiltonian A b c) t *
          tdseConstPropagator QuantumInformation.qaoaMixerHamiltonian t := by
  have hcomm : negImagOp (mlProblemHamiltonian A b c) *
      negImagOp QuantumInformation.qaoaMixerHamiltonian ≠
      negImagOp QuantumInformation.qaoaMixerHamiltonian *
        negImagOp (mlProblemHamiltonian A b c) := by
    intro hEq
    apply commutatorOp_mlProblem_qaoaMixer_ne_zero hA c hbk
    ext ψ z
    have hval := congrArg (fun T : QuantumInformation.QubitSpace N →L[ℂ]
        QuantumInformation.QubitSpace N ↦ (T ψ).ofLp z) hEq
    simp only [mul_apply_eq_comp, negImagOp_apply, map_smul, PiLp.smul_apply,
      smul_eq_mul, ← mul_assoc] at hval
    have hI : (-Complex.I) * (-Complex.I) ≠ 0 := by simp
    have hsub : ((mlProblemHamiltonian A b c)
        (QuantumInformation.qaoaMixerHamiltonian ψ)).ofLp z =
        (QuantumInformation.qaoaMixerHamiltonian
          ((mlProblemHamiltonian A b c) ψ)).ofLp z := mul_left_cancel₀ hI hval
    simp only [QuantumInformation.commutatorOp_apply, PiLp.sub_apply, LinearMap.zero_apply,
      WithLp.ofLp_zero, Pi.zero_apply, sub_eq_zero]
    exact hsub
  obtain ⟨t₀, ht₀, hexp⟩ := exp_add_ne_exp_mul_exp_of_commutator_ne_zero hcomm
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  rw [tdseConstPropagator_eq_exp_smul, tdseConstPropagator_eq_exp_smul,
    tdseConstPropagator_eq_exp_smul, negImagOp_add]
  exact hexp t ht

/-! ### Trotter Bounds (Eq. (30)), Limit Formula (Eq. (29)), and Depth (Eq. (31)) -/

/-- **First-Order Trotter Linear-Operator Product Decomposition**: for any linear operators
$A, B : \mathrm{QubitSpace}(N) \to_{\mathbb{C}} \mathrm{QubitSpace}(N)$ and step $\delta \in
\mathbb{C}$,
$(\mathrm{id} - \delta A) \circ (\mathrm{id} - \delta B) =
(\mathrm{id} - \delta(A + B)) + \delta^2 (A \circ B)$. -/
theorem trotterFirstOrder_comp {N : ℕ}
    (A B : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) (δ : ℂ) :
    (LinearMap.id - δ • A).comp (LinearMap.id - δ • B) =
      (LinearMap.id - δ • (A + B)) + (δ ^ 2) • (A.comp B) := by
  ext ψ z
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.smul_apply, map_sub, map_smul, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, sq]
  ring

private lemma hasGrowthBound_ofBounded_negImagOp {N : ℕ}
    {H : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hH : H.IsSymmetric) :
    (StronglyContinuousSemigroup.ofBounded ((negImagOp H).restrictScalars ℝ)).HasGrowthBound
      0 1 := by
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
  rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ ht, zero_mul, Real.exp_zero,
    one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [one_mul]
  have hsmul : t • (negImagOp H).restrictScalars ℝ = (t • negImagOp H).restrictScalars ℝ := rfl
  rw [hsmul, exp_restrictScalars_apply, ← tdseConstPropagator_eq_exp_smul,
    norm_tdseConstPropagator hH t ψ]

private lemma norm_clmCommutator_negImagOp_le {N : ℕ}
    (H₁ H₂ : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) :
    ‖clmCommutator ((negImagOp H₁).restrictScalars ℝ) ((negImagOp H₂).restrictScalars ℝ)‖ =
      ‖(QuantumInformation.commutatorOp H₁ H₂).toContinuousLinearMap‖ ∧
      ‖clmCommutator ((negImagOp H₁).restrictScalars ℝ) ((negImagOp H₂).restrictScalars ℝ)‖ ≤
        2 * ‖H₁.toContinuousLinearMap‖ * ‖H₂.toContinuousLinearMap‖ := by
  have heq : ‖clmCommutator ((negImagOp H₁).restrictScalars ℝ)
      ((negImagOp H₂).restrictScalars ℝ)‖ =
      ‖(QuantumInformation.commutatorOp H₁ H₂).toContinuousLinearMap‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ ↦ ?_
      have happly : clmCommutator ((negImagOp H₁).restrictScalars ℝ)
          ((negImagOp H₂).restrictScalars ℝ) ψ =
          -((QuantumInformation.commutatorOp H₁ H₂).toContinuousLinearMap ψ) := by
        change negImagOp H₁ (negImagOp H₂ ψ) - negImagOp H₂ (negImagOp H₁ ψ) =
          -(H₁ (H₂ ψ) - H₂ (H₁ ψ))
        simp only [negImagOp_apply, map_smul, smul_smul]
        have hII : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by simp
        rw [hII, neg_one_smul, neg_one_smul]
        abel
      rw [happly, norm_neg]
      exact ContinuousLinearMap.le_opNorm _ _
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ ↦ ?_
      have happly : (QuantumInformation.commutatorOp H₁ H₂).toContinuousLinearMap ψ =
          -(clmCommutator ((negImagOp H₁).restrictScalars ℝ)
            ((negImagOp H₂).restrictScalars ℝ) ψ) := by
        change H₁ (H₂ ψ) - H₂ (H₁ ψ) =
          -(negImagOp H₁ (negImagOp H₂ ψ) - negImagOp H₂ (negImagOp H₁ ψ))
        simp only [negImagOp_apply, map_smul, smul_smul]
        have hII : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by simp
        rw [hII, neg_one_smul, neg_one_smul]
        abel
      rw [happly, norm_neg]
      exact ContinuousLinearMap.le_opNorm _ _
  have hbd : ‖clmCommutator ((negImagOp H₁).restrictScalars ℝ)
      ((negImagOp H₂).restrictScalars ℝ)‖ ≤
      2 * ‖H₁.toContinuousLinearMap‖ * ‖H₂.toContinuousLinearMap‖ := by
    rw [heq]
    have hsplit : (QuantumInformation.commutatorOp H₁ H₂).toContinuousLinearMap =
        H₁.toContinuousLinearMap * H₂.toContinuousLinearMap -
          H₂.toContinuousLinearMap * H₁.toContinuousLinearMap := by
      ext ψ z; rfl
    rw [hsplit]
    have h1 := ContinuousLinearMap.opNorm_comp_le H₁.toContinuousLinearMap
      H₂.toContinuousLinearMap
    have h2 := ContinuousLinearMap.opNorm_comp_le H₂.toContinuousLinearMap
      H₁.toContinuousLinearMap
    change ‖H₁.toContinuousLinearMap ∘L H₂.toContinuousLinearMap -
      H₂.toContinuousLinearMap ∘L H₁.toContinuousLinearMap‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    linarith [mul_comm ‖H₁.toContinuousLinearMap‖ ‖H₂.toContinuousLinearMap‖]
  exact ⟨heq, hbd⟩

private lemma norm_trotterProduct_sub_tdseConstPropagator_le_nonneg {N : ℕ}
    {H₁ H₂ : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hH₁ : H₁.IsSymmetric) (hH₂ : H₂.IsSymmetric)
    {t : ℝ} (ht : 0 ≤ t) {r : ℕ} (_hr : 1 ≤ r) :
    ‖(tdseConstPropagator H₁ (t / r) * tdseConstPropagator H₂ (t / r)) ^ r -
        tdseConstPropagator (H₁ + H₂) t‖ ≤
      (‖(QuantumInformation.commutatorOp H₁ H₂).toContinuousLinearMap‖ / 2) * (t ^ 2 / r) := by
  let A := (negImagOp H₁).restrictScalars ℝ
  let B := (negImagOp H₂).restrictScalars ℝ
  have hSA := hasGrowthBound_ofBounded_negImagOp hH₁
  have hSB := hasGrowthBound_ofBounded_negImagOp hH₂
  have hSAB : (StronglyContinuousSemigroup.ofBounded (A + B)).HasGrowthBound 0 1 := by
    have hAB_eq : A + B = (negImagOp (H₁ + H₂)).restrictScalars ℝ := by
      ext v z; simp [A, B, negImagOp_add]
    rw [hAB_eq]
    exact hasGrowthBound_ofBounded_negImagOp (hH₁.add hH₂)
  have hcomm_eq := (norm_clmCommutator_negImagOp_le H₁ H₂).1
  have hr_pos : (0 : ℝ) < r := by positivity
  have hh : 0 ≤ t / r := div_nonneg ht hr_pos.le
  have hrt : (r : ℝ) * (t / r) = t := mul_div_cancel₀ t hr_pos.ne'
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u₀ ↦ ?_
  have hbound :=
    StronglyContinuousSemigroup.norm_lieTrotterStep_ofBounded_pow_sub_le hSA hSB hSAB hh
      (n := r) (T := t) hrt.le u₀
  have hmax : max (max (0 : ℝ) 0) (max (0 : ℝ) 0) = 0 := by norm_num
  rw [hmax, mul_zero, zero_mul, Real.exp_zero, mul_one, hrt, hcomm_eq] at hbound
  have hstep_eq :
      ∀ (m : ℕ) (v : QuantumInformation.QubitSpace N),
        (((StronglyContinuousSemigroup.ofBounded A).lieTrotterStep
          (StronglyContinuousSemigroup.ofBounded B) (t / r)) ^ m) v =
          ((tdseConstPropagator H₁ (t / r) * tdseConstPropagator H₂ (t / r)) ^ m) v := by
    intro m v
    induction m generalizing v with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, mul_apply_eq_comp,
        StronglyContinuousSemigroup.lieTrotterStep_apply,
        StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ hh,
        StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ hh]
      have hs1 : (t / r) • A = ((t / r) • negImagOp H₁).restrictScalars ℝ := rfl
      have hs2 : (t / r) • B = ((t / r) • negImagOp H₂).restrictScalars ℝ := rfl
      rw [hs1, hs2, exp_restrictScalars_apply, exp_restrictScalars_apply,
        ← tdseConstPropagator_eq_exp_smul, ← tdseConstPropagator_eq_exp_smul]
      rfl
  have hadd_eq :
      (StronglyContinuousSemigroup.ofBounded (A + B)).realOperator t u₀ =
        tdseConstPropagator (H₁ + H₂) t u₀ := by
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ ht]
    have hs12 : t • (A + B) = (t • negImagOp (H₁ + H₂)).restrictScalars ℝ := by
      ext w z; simp [A, B, negImagOp_add, smul_apply, Complex.real_smul]
    rw [hs12, exp_restrictScalars_apply, ← tdseConstPropagator_eq_exp_smul]
  rw [sub_apply, ← hstep_eq r u₀, ← hadd_eq]
  exact hbound.trans_eq (by ring)

/-- **Global $O(t^2/r)$ Lie–Trotter Error Bound (Eq. (29))**: for any symmetric Hamiltonians
$H_1, H_2$ on `QubitSpace N`, any real time $t \in \mathbb{R}$, and any step count $r \ge 1$,
$\|(e^{-iH_1 t / r} e^{-iH_2 t / r})^r - e^{-i(H_1 + H_2)t}\| \le
\frac{1}{2}\|[H_1, H_2]\|\frac{t^2}{r} \le \|H_1\|\|H_2\|\frac{t^2}{r}$. -/
theorem norm_trotterProduct_sub_tdseConstPropagator_le {N : ℕ}
    {H₁ H₂ : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hH₁ : H₁.IsSymmetric) (hH₂ : H₂.IsSymmetric) (t : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    ‖(tdseConstPropagator H₁ (t / r) * tdseConstPropagator H₂ (t / r)) ^ r -
        tdseConstPropagator (H₁ + H₂) t‖ ≤
      (‖(QuantumInformation.commutatorOp H₁ H₂).toContinuousLinearMap‖ / 2) * (t ^ 2 / r) ∧
    ‖(tdseConstPropagator H₁ (t / r) * tdseConstPropagator H₂ (t / r)) ^ r -
        tdseConstPropagator (H₁ + H₂) t‖ ≤
      ‖H₁.toContinuousLinearMap‖ * ‖H₂.toContinuousLinearMap‖ * (t ^ 2 / r) := by
  have hcomm_bd :
      ‖(QuantumInformation.commutatorOp H₁ H₂).toContinuousLinearMap‖ / 2 ≤
        ‖H₁.toContinuousLinearMap‖ * ‖H₂.toContinuousLinearMap‖ := by
    have h2 := (norm_clmCommutator_negImagOp_le H₁ H₂).2
    rw [(norm_clmCommutator_negImagOp_le H₁ H₂).1] at h2
    linarith
  have hmain :
      ‖(tdseConstPropagator H₁ (t / r) * tdseConstPropagator H₂ (t / r)) ^ r -
          tdseConstPropagator (H₁ + H₂) t‖ ≤
        (‖(QuantumInformation.commutatorOp H₁ H₂).toContinuousLinearMap‖ / 2) * (t ^ 2 / r) := by
    rcases le_or_gt 0 t with ht | ht
    · exact norm_trotterProduct_sub_tdseConstPropagator_le_nonneg hH₁ hH₂ ht hr
    · have h1 : tdseConstPropagator H₁ (t / r) = tdseConstPropagator (-H₁) (-t / r) := by
        rw [show -t / r = -(t / r) by ring, tdseConstPropagator_neg_neg]
      have h2 : tdseConstPropagator H₂ (t / r) = tdseConstPropagator (-H₂) (-t / r) := by
        rw [show -t / r = -(t / r) by ring, tdseConstPropagator_neg_neg]
      have h12 : tdseConstPropagator (H₁ + H₂) t = tdseConstPropagator (-H₁ + -H₂) (-t) := by
        rw [← neg_add H₁ H₂, tdseConstPropagator_neg_neg]
      have hneg_comm : QuantumInformation.commutatorOp (-H₁) (-H₂) =
          QuantumInformation.commutatorOp H₁ H₂ := by
        ext ψ z; simp [QuantumInformation.commutatorOp_apply]
      have hH₁n : (-H₁).IsSymmetric := fun x y ↦ by simp [hH₁ x y]
      have hH₂n : (-H₂).IsSymmetric := fun x y ↦ by simp [hH₂ x y]
      rw [h1, h2, h12]
      have hb := norm_trotterProduct_sub_tdseConstPropagator_le_nonneg hH₁n hH₂n
        (neg_pos.mpr ht).le hr
      rw [hneg_comm, neg_sq] at hb
      exact hb
  exact ⟨hmain, hmain.trans (mul_le_mul_of_nonneg_right hcomm_bd (by positivity))⟩

/-- **Baker–Campbell–Hausdorff First-Order Lie–Trotter Slice Error Bound (Eq. (30))**: for any
symmetric Hamiltonians $H_1, H_2$, any $t \in \mathbb{R}$, and $r \ge 1$, the single-slice error
$\varepsilon = e^{-i(H_1 + H_2)t/r} - e^{-iH_1 t / r} e^{-iH_2 t / r}$ satisfies
$\|\varepsilon\| \le \frac{1}{2}\|[H_1, H_2]\| (t/r)^2 \le \|H_1\|\|H_2\| (t/r)^2$. -/
theorem norm_tdseConstPropagator_sub_lieTrotter_slice_le {N : ℕ}
    {H₁ H₂ : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hH₁ : H₁.IsSymmetric) (hH₂ : H₂.IsSymmetric) (t : ℝ) {r : ℕ} (_hr : 1 ≤ r) :
    ‖tdseConstPropagator (H₁ + H₂) (t / r) -
        tdseConstPropagator H₁ (t / r) * tdseConstPropagator H₂ (t / r)‖ ≤
      (‖(QuantumInformation.commutatorOp H₁ H₂).toContinuousLinearMap‖ / 2) * (t / r) ^ 2 ∧
    ‖tdseConstPropagator (H₁ + H₂) (t / r) -
        tdseConstPropagator H₁ (t / r) * tdseConstPropagator H₂ (t / r)‖ ≤
      ‖H₁.toContinuousLinearMap‖ * ‖H₂.toContinuousLinearMap‖ * (t / r) ^ 2 := by
  have hb := norm_trotterProduct_sub_tdseConstPropagator_le hH₁ hH₂ (t / r) (r := 1) le_rfl
  simp only [Nat.cast_one, div_one, pow_one] at hb
  rw [norm_sub_rev] at hb
  exact hb

/-- **Lie–Trotter Product Convergence Formula (Eq. (29))**: for any symmetric Hamiltonians
$H_1, H_2$ on `QubitSpace N` and every $t \in \mathbb{R}$, the $r$-step product
$(e^{-i H_1 t / r} e^{-i H_2 t / r})^r$ converges to $e^{-i(H_1 + H_2)t}$ as $r \to \infty$. -/
theorem tendsto_trotterProduct_tdseConstPropagator {N : ℕ}
    {H₁ H₂ : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hH₁ : H₁.IsSymmetric) (hH₂ : H₂.IsSymmetric) (t : ℝ) :
    Filter.Tendsto
      (fun r : ℕ ↦ (tdseConstPropagator H₁ (t / r) * tdseConstPropagator H₂ (t / r)) ^ r)
      Filter.atTop (𝓝 (tdseConstPropagator (H₁ + H₂) t)) := by
  set C := ‖H₁.toContinuousLinearMap‖ * ‖H₂.toContinuousLinearMap‖ * t ^ 2
  have hC : 0 ≤ C := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (C / ε) + 1, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr_gt : C / ε < r := by
    have h1 : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (C / ε) : ℝ) < r := by exact_mod_cast (by omega : Nat.ceil (C / ε) < r)
    exact lt_of_le_of_lt h1 h2
  have hb := (norm_trotterProduct_sub_tdseConstPropagator_le hH₁ hH₂ t hr1).2
  rw [dist_eq_norm]
  calc ‖(tdseConstPropagator H₁ (t / r) * tdseConstPropagator H₂ (t / r)) ^ r -
          tdseConstPropagator (H₁ + H₂) t‖
      ≤ C / r := hb.trans_eq (by dsimp only [C]; ring)
    _ < ε := (div_lt_iff₀ hr_pos).mpr (by rw [mul_comm ε (r : ℝ)]; exact (div_lt_iff₀ hε).mp hr_gt)

/-- Specialization of the Lie–Trotter product formula (Eq. (29)) to $(H_f, H_B)$:
$\lim_{r \to \infty} (e^{-i H_f t / r} e^{-i H_B t / r})^r = e^{-i(H_f + H_B)t}$. -/
theorem tendsto_trotterProduct_mlProblemHamiltonian {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c t : ℝ) :
    Filter.Tendsto
      (fun r : ℕ ↦
        (tdseConstPropagator (mlProblemHamiltonian A b c) (t / r) *
          tdseConstPropagator QuantumInformation.qaoaMixerHamiltonian (t / r)) ^ r)
      Filter.atTop
      (𝓝 (tdseConstPropagator
        (mlProblemHamiltonian A b c + QuantumInformation.qaoaMixerHamiltonian) t)) :=
  tendsto_trotterProduct_tdseConstPropagator (isSymmetric_mlProblemHamiltonian A b c)
    QuantumInformation.isSymmetric_qaoaMixerHamiltonian t

/-- Discrete time-slice grid $t_k = k \cdot (T / p)$ ($0 \le k < p$) for $p$ time slices over
$[0, T]$ (Section V-A, line 478, corresponding to $t_1 = 0, \dots, t_p = T - \Delta$). -/
noncomputable def trotterTimeSliceGrid (T : ℝ) (p : ℕ) (k : Fin p) : ℝ :=
  (k : ℝ) * (T / p)

/-- Definitional expansion of `trotterTimeSliceGrid`. -/
lemma trotterTimeSliceGrid_def (T : ℝ) (p : ℕ) (k : Fin p) :
    trotterTimeSliceGrid T p k = (k : ℝ) * (T / p) := rfl

/-- The $r$-step Lie–Trotter slice propagator $(e^{-i H_f t / r} e^{-i H_B t / r})^r$ for a single
time slice $t$ (Eq. (31)). -/
noncomputable def trotterSlicePropagator {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    (t : ℝ) (r : ℕ) :
    QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
  (tdseConstPropagator H_f (t / r) *
    tdseConstPropagator QuantumInformation.qaoaMixerHamiltonian (t / r)) ^ r

/-- Definitional expansion of `trotterSlicePropagator`. -/
lemma trotterSlicePropagator_def {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    (t : ℝ) (r : ℕ) :
    trotterSlicePropagator H_f t r =
      (tdseConstPropagator H_f (t / r) *
        tdseConstPropagator QuantumInformation.qaoaMixerHamiltonian (t / r)) ^ r := rfl

/-- Discrete time-slice Trotter product
$\prod_{k=1}^p (e^{-i H_f t_k / r} e^{-i H_B t_k / r})^r$ (Eq. (31), ordered right-to-left with
$t_1$ applied first and $t_p$ applied last). -/
noncomputable def trotterAdiabaticProduct {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    (T : ℝ) (p r : ℕ) :
    QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
  ((List.finRange p).reverse.map
    (fun k ↦ trotterSlicePropagator H_f (trotterTimeSliceGrid T p k) r)).foldr
    (· * ·) 1

/-- Definitional expansion of `trotterAdiabaticProduct`. -/
lemma trotterAdiabaticProduct_def {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    (T : ℝ) (p r : ℕ) :
    trotterAdiabaticProduct H_f T p r =
      ((List.finRange p).reverse.map
        (fun k ↦ trotterSlicePropagator H_f (trotterTimeSliceGrid T p k) r)).foldr
        (· * ·) 1 := rfl

/-- Unitarity of every Trotter slice propagator when $H_f$ is symmetric. -/
theorem trotterSlicePropagator_mem_unitary {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (t : ℝ) (r : ℕ) :
    trotterSlicePropagator H_f t r ∈
      unitary (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) := by
  rw [trotterSlicePropagator_def]
  exact pow_mem (Submonoid.mul_mem _ (tdseConstPropagator_mem_unitary hHf (t / r))
    (tdseConstPropagator_mem_unitary QuantumInformation.isSymmetric_qaoaMixerHamiltonian (t / r))) r

/-- Unitarity of the full discrete time-slice Trotter product `trotterAdiabaticProduct` (Eq. (31))
when $H_f$ is symmetric. -/
theorem trotterAdiabaticProduct_mem_unitary {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (T : ℝ) (p r : ℕ) :
    trotterAdiabaticProduct H_f T p r ∈
      unitary (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) := by
  rw [trotterAdiabaticProduct_def]
  generalize (List.finRange p).reverse = l
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Submonoid.mul_mem _ (trotterSlicePropagator_mem_unitary hHf _ r) ih

/-- Trotterized adiabatic quantum circuit depth $2pr$ for $p$ discrete time slices and $r$ Trotter
steps per slice (Section V-A, line 482). -/
def trotterCircuitDepth (p r : ℕ) : ℕ := 2 * p * r

/-- Definitional expansion of `trotterCircuitDepth`. -/
lemma trotterCircuitDepth_def (p r : ℕ) : trotterCircuitDepth p r = 2 * p * r := rfl

/-- Evaluation of `trotterCircuitDepth`. -/
@[simp, grind =]
lemma trotterCircuitDepth_apply (p r : ℕ) : trotterCircuitDepth p r = 2 * p * r := rfl

/-- Counting the two elementary unitary operators ($e^{-i H_f t_k / r}$ and $e^{-i H_B t_k / r}$)
per Trotter step across $r$ steps and $p$ time slices yields $2 p r$ elementary factors. -/
theorem trotterAdiabaticProduct_elementaryCount (p r : ℕ) :
    (List.finRange p).length * (2 * r) = trotterCircuitDepth p r := by
  rw [List.length_finRange, trotterCircuitDepth_def]
  ring

/-- Equal-step fold product of $p$ identical time-increment slices
$U_{\mathrm{slice}}(T / p, r) = (e^{-i H_f (T / p) / r} e^{-i H_B (T / p) / r})^r$ equals the
$p$-th power $(U_{\mathrm{slice}}(T / p, r))^p$. -/
theorem trotterEqualStepProduct_eq_pow {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    (T : ℝ) (p r : ℕ) :
    ((List.finRange p).map (fun _ ↦ trotterSlicePropagator H_f (T / p) r)).foldr
      (· * ·) 1 = (trotterSlicePropagator H_f (T / p) r) ^ p := by
  have hlen :
      ∀ l : List (Fin p),
        (l.map (fun _ ↦ trotterSlicePropagator H_f (T / p) r)).foldr (· * ·) 1 =
          (trotterSlicePropagator H_f (T / p) r) ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ l ih => rw [List.map_cons, List.foldr_cons, ih, List.length_cons, pow_succ']
  simpa [List.length_finRange] using hlen (List.finRange p)

/-- Repaired time-slice product identity (Eq. (31) with uniform increment $\Delta = T / p$ across
all $p \ge 1$ slices): $(U_{\mathrm{slice}}(T / p, r))^p = U_{\mathrm{slice}}(T, pr)$. -/
theorem trotterSlicePropagator_div_pow {N : ℕ}
    (H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
    (T : ℝ) {p : ℕ} (hp : 1 ≤ p) (r : ℕ) :
    (trotterSlicePropagator H_f (T / p) r) ^ p = trotterSlicePropagator H_f T (p * r) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (T / (p : ℝ)) / (r : ℝ) = T / ((p * r : ℕ) : ℝ) := by
    push_cast
    rw [div_div]
  simp only [trotterSlicePropagator_def, hdiv, ← pow_mul, mul_comm r p]

/-- Unitarity of the equal-step Trotter product $(U_{\mathrm{slice}}(T / p, r))^p$ when $H_f$ is
symmetric. -/
theorem trotterEqualStepProduct_mem_unitary {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (T : ℝ) (p r : ℕ) :
    (trotterSlicePropagator H_f (T / p) r) ^ p ∈
      unitary (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) :=
  pow_mem (trotterSlicePropagator_mem_unitary hHf (T / p) r) p

/-- Quantitative error bound for the repaired equal-step Trotter product (Eq. (31) with
uniform increment $\Delta = T / p$): for $p \ge 1$ and $r \ge 1$, the approximation error against
$e^{-i(H_f + H_B)T}$ is bounded by $\frac{1}{2}\|[H_f, H_B]\| \frac{T^2}{pr} \le
\|H_f\|\|H_B\| \frac{T^2}{pr}$. -/
theorem norm_trotterEqualStepProduct_sub_tdseConstPropagator_le {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (T : ℝ) {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    ‖(trotterSlicePropagator H_f (T / p) r) ^ p -
        tdseConstPropagator (H_f + QuantumInformation.qaoaMixerHamiltonian) T‖ ≤
      (‖(QuantumInformation.commutatorOp H_f
          QuantumInformation.qaoaMixerHamiltonian).toContinuousLinearMap‖ / 2) *
        (T ^ 2 / ((p * r : ℕ) : ℝ)) ∧
    ‖(trotterSlicePropagator H_f (T / p) r) ^ p -
        tdseConstPropagator (H_f + QuantumInformation.qaoaMixerHamiltonian) T‖ ≤
      ‖H_f.toContinuousLinearMap‖ *
        ‖(QuantumInformation.qaoaMixerHamiltonian (n := N)).toContinuousLinearMap‖ *
          (T ^ 2 / ((p * r : ℕ) : ℝ)) := by
  rw [trotterSlicePropagator_div_pow H_f T hp r, trotterSlicePropagator_def]
  exact norm_trotterProduct_sub_tdseConstPropagator_le hHf
    QuantumInformation.isSymmetric_qaoaMixerHamiltonian T (Nat.mul_pos hp hr)

/-- **Repaired Eq. (31) Equal-Step Convergence**: for any symmetric $H_f$, $T \in \mathbb{R}$, and
$p \ge 1$, $(U_{\mathrm{slice}}(T / p, r))^p \to e^{-i(H_f + H_B)T}$ as $r \to \infty$. -/
theorem tendsto_trotterEqualStepProduct_tdseConstPropagator {N : ℕ}
    {H_f : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N}
    (hHf : H_f.IsSymmetric) (T : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun r : ℕ ↦ (trotterSlicePropagator H_f (T / p) r) ^ p)
      Filter.atTop
      (𝓝 (tdseConstPropagator (H_f + QuantumInformation.qaoaMixerHamiltonian) T)) := by
  have hmul : Filter.Tendsto (fun r : ℕ ↦ p * r) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun r hr ↦ ?_⟩
    calc b ≤ r := hr
      _ = 1 * r := (one_mul r).symm
      _ ≤ p * r := Nat.mul_le_mul_right r hp
  have hbase := (tendsto_trotterProduct_tdseConstPropagator hHf
    QuantumInformation.isSymmetric_qaoaMixerHamiltonian T).comp hmul
  refine hbase.congr (fun r ↦ ?_)
  rw [Function.comp_apply, ← trotterSlicePropagator_def,
    ← trotterSlicePropagator_div_pow H_f T hp r]

/-- **Counterexample to the Unmodified Eq. (31) Slice Grid**: on the 1-qubit MIMO system
$H = [[1]], y = [1]$ with $T = 1$ and $p = 1$, setting $t_k = (k-1)T/p$ gives $t_1 = 0$, so
`trotterAdiabaticProduct H_f 1 1 r = 1` for every $r \in \mathbb{N}$, whereas
$e^{-i(H_f + H_B)} \ne 1$. -/
theorem trotterAdiabaticProduct_eq31_counterexample (r : ℕ) :
    let H_ch : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of !![(1 : ℝ)]
    let y : Fin 1 → ℝ := ![1]
    let H_f := mlProblemHamiltonian (gramMatrix H_ch) (matchedFilterVec H_ch y)
      (receivedEnergy y)
    trotterAdiabaticProduct H_f 1 1 r = 1 ∧
      trotterAdiabaticProduct H_f 1 1 r ≠
        tdseConstPropagator (H_f + QuantumInformation.qaoaMixerHamiltonian) 1 := by
  dsimp only
  set H_ch : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of !![(1 : ℝ)]
  set y : Fin 1 → ℝ := ![1]
  set A := gramMatrix H_ch
  set b := matchedFilterVec H_ch y
  set c := receivedEnergy y
  set H_f := mlProblemHamiltonian A b c
  have hprod : trotterAdiabaticProduct H_f 1 1 r = 1 := by
    have hfin1 : (List.finRange 1).reverse = [0] := by decide
    rw [trotterAdiabaticProduct_def, hfin1]
    simp [trotterTimeSliceGrid_def, trotterSlicePropagator_def, tdseConstPropagator_zero]
  refine ⟨hprod, ?_⟩
  rw [hprod]
  let e₀ : QuantumInformation.QubitSpace 1 := QuantumInformation.ket ![false]
  let e₁ : QuantumInformation.QubitSpace 1 := QuantumInformation.ket ![true]
  let H_tot := H_f + QuantumInformation.qaoaMixerHamiltonian
  have hH00 : H_ch 0 0 = 1 := rfl
  have hA00 : A 0 0 = 1 := by
    dsimp [A]; rw [gramMatrix_apply]; simp [hH00]
  have hb0 : b 0 = 1 := by
    dsimp [b]; rw [matchedFilterVec_apply]; simp [y, hH00]
  have hc : c = 1 := by dsimp [c]; rw [receivedEnergy_def]; simp [y]
  have hHf0 : H_f e₀ = 0 := by
    rw [show e₀ = QuantumInformation.ket ![false] from rfl, mlProblemHamiltonian_ket]
    have hobj : mlBitObjective A b c ![false] = 0 := by
      have hfilt : (Finset.univ.filter (fun l : Fin 1 ↦ (0 : Fin 1) < l)) = ∅ := by decide
      rw [mlBitObjective_apply, mlBpskObjective_def, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.sum_univ_one, hfilt, Finset.sum_empty]
      simp [bitToBpsk_apply, QuantumInformation.bitSpin_false, hA00, hb0, hc]
      ring
    rw [hobj]
    simp
  have hHf1 : H_f e₁ = (4 : ℂ) • e₁ := by
    rw [show e₁ = QuantumInformation.ket ![true] from rfl, mlProblemHamiltonian_ket]
    have hobj : mlBitObjective A b c ![true] = 4 := by
      have hfilt : (Finset.univ.filter (fun l : Fin 1 ↦ (0 : Fin 1) < l)) = ∅ := by decide
      rw [mlBitObjective_apply, mlBpskObjective_def, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.sum_univ_one, hfilt, Finset.sum_empty]
      simp [bitToBpsk_apply, QuantumInformation.bitSpin_true, hA00, hb0, hc]
      ring
    rw [hobj]
    norm_num
  have hflip0 : QuantumInformation.bitFlip 0 ![false] = ![true] := by
    funext i; rw [QuantumInformation.bitFlip_eval]; fin_cases i; rfl
  have hflip1 : QuantumInformation.bitFlip 0 ![true] = ![false] := by
    funext i; rw [QuantumInformation.bitFlip_eval]; fin_cases i; rfl
  have hHB0 : QuantumInformation.qaoaMixerHamiltonian e₀ = e₁ := by
    simp [QuantumInformation.qaoaMixerHamiltonian_apply, QuantumInformation.pauliXOp_ket,
      e₀, e₁, hflip0]
  have hHB1 : QuantumInformation.qaoaMixerHamiltonian e₁ = e₀ := by
    simp [QuantumInformation.qaoaMixerHamiltonian_apply, QuantumInformation.pauliXOp_ket,
      e₀, e₁, hflip1]
  have htot0 : H_tot e₀ = e₁ := by simp [H_tot, hHf0, hHB0]
  have htot1 : H_tot e₁ = e₀ + (4 : ℂ) • e₁ := by
    simp only [H_tot, LinearMap.add_apply, hHf1, hHB1, add_comm]
  let r5 : ℝ := Real.sqrt 5
  have hr5_pos : 0 < r5 := by positivity
  have hr5_ne : (r5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr5_pos.ne'
  have hr5_sq : (r5 : ℂ) ^ 2 = 5 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  let α : ℝ → ℂ := fun t ↦ Complex.exp (-2 * Complex.I * (t : ℂ))
  let u : ℝ → ℂ := fun t ↦
    (Real.cos (r5 * t) : ℂ) + 2 * Complex.I * (Real.sin (r5 * t) : ℂ) / (r5 : ℂ)
  let v : ℝ → ℂ := fun t ↦ -(Complex.I * (Real.sin (r5 * t) : ℂ) / (r5 : ℂ))
  let φ : ℝ → QuantumInformation.QubitSpace 1 := fun t ↦
    (α t * u t) • e₀ + (α t * v t) • e₁
  have hφ0 : φ 0 = e₀ := by simp [φ, α, u, v]
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ((-Complex.I) • H_tot (φ t)) t := by
    intro t
    have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have hα : HasDerivAt α ((-2 * Complex.I) * α t) t := by
      have harg : HasDerivAt (fun s : ℝ ↦ -2 * Complex.I * (s : ℂ)) (-2 * Complex.I) t := by
        simpa using hid.const_mul (-2 * Complex.I)
      simpa [α, mul_comm] using harg.cexp
    have hcos_r : HasDerivAt (fun s : ℝ ↦ Real.cos (r5 * s)) (-Real.sin (r5 * t) * r5) t :=
      (Real.hasDerivAt_cos (r5 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul r5)
    have hsin_r : HasDerivAt (fun s : ℝ ↦ Real.sin (r5 * s)) (Real.cos (r5 * t) * r5) t :=
      (Real.hasDerivAt_sin (r5 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul r5)
    have hcos : HasDerivAt (fun s : ℝ ↦ (Real.cos (r5 * s) : ℂ))
        (((-Real.sin (r5 * t) * r5 : ℝ) : ℂ)) t :=
      hcos_r.ofReal_comp
    have hsin : HasDerivAt (fun s : ℝ ↦ (Real.sin (r5 * s) : ℂ))
        (((Real.cos (r5 * t) * r5 : ℝ) : ℂ)) t :=
      hsin_r.ofReal_comp
    have hu : HasDerivAt u
        (-((r5 : ℂ) * (Real.sin (r5 * t) : ℂ)) +
          2 * Complex.I * (Real.cos (r5 * t) : ℂ)) t := by
      have hscaled := ((hsin.const_mul (2 * Complex.I)).div_const (r5 : ℂ))
      convert hcos.add hscaled using 1
      push_cast
      field_simp [hr5_ne]
    have hv : HasDerivAt v (-(Complex.I * (Real.cos (r5 * t) : ℂ))) t := by
      have hscaled := ((hsin.const_mul Complex.I).div_const (r5 : ℂ)).neg
      convert hscaled using 1
      push_cast
      field_simp [hr5_ne]
    have hφ0_term : HasDerivAt (fun s : ℝ ↦ (α s * u s) • e₀)
        ((((-2 * Complex.I) * α t) * u t +
          α t * (-((r5 : ℂ) * (Real.sin (r5 * t) : ℂ)) +
            2 * Complex.I * (Real.cos (r5 * t) : ℂ))) • e₀) t :=
      ((ContinuousLinearMap.toSpanSingleton ℂ e₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        t (hα.mul hu)
    have hφ1_term : HasDerivAt (fun s : ℝ ↦ (α s * v s) • e₁)
        ((((-2 * Complex.I) * α t) * v t +
          α t * (-(Complex.I * (Real.cos (r5 * t) : ℂ)))) • e₁) t :=
      ((ContinuousLinearMap.toSpanSingleton ℂ e₁).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        t (hα.mul hv)
    refine (hφ0_term.add hφ1_term).congr_deriv ?_
    have hrhs : (-Complex.I) • H_tot (φ t) =
        (-Complex.I * (α t * v t)) • e₀ +
          (-Complex.I * (α t * u t + 4 * (α t * v t))) • e₁ := by
      simp only [φ, map_add, map_smul, htot0, htot1, smul_add, smul_smul]
      rw [add_left_comm ((-Complex.I * (α t * u t)) • e₁), ← add_smul]
      congr 2
      ring
    rw [hrhs]
    congr 1
    · congr 1
      dsimp only [u, v]
      field_simp [hr5_ne]
      ring_nf
      simp only [Complex.I_sq, hr5_sq]
      ring
    · congr 1
      dsimp only [u, v]
      field_simp [hr5_ne]
      ring_nf
  have hcont : ContinuousOn φ (Ici 0) :=
    fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt
  have heq := eq_tdseConstPropagator_of_hasDerivWithinAt H_tot hcont
    (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt) (zero_le_one : (0 : ℝ) ≤ 1)
  rw [hφ0] at heq
  intro h1
  have hv : e₀ = φ 1 := by
    calc e₀ = (1 : QuantumInformation.QubitSpace 1 →L[ℂ] QuantumInformation.QubitSpace 1) e₀ := rfl
      _ = tdseConstPropagator H_tot 1 e₀ := congrArg (fun T ↦ T e₀) h1
      _ = φ 1 := heq.symm
  have hc1 := congrArg (fun ψ : QuantumInformation.QubitSpace 1 ↦ ψ.ofLp ![true]) hv
  have he0_true : e₀.ofLp ![true] = 0 := by
    simp [e₀, QuantumInformation.ket_apply]
  have he1_true : e₁.ofLp ![true] = 1 := by
    simp [e₁, QuantumInformation.ket_apply]
  have hφ_true : (φ 1).ofLp ![true] =
      -(α 1 * (Complex.I * (Real.sin r5 : ℂ) / (r5 : ℂ))) := by
    simp [φ, u, v, he0_true, he1_true]
  rw [he0_true, hφ_true] at hc1
  have hr5_lt_pi : r5 < Real.pi := by
    have hlt3 : r5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact lt_trans hlt3 Real.pi_gt_three
  have hsin_ne : (Real.sin r5 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hr5_pos hr5_lt_pi).ne'
  have hne : -(α 1 * (Complex.I * (Real.sin r5 : ℂ) / (r5 : ℂ))) ≠ 0 := by
    simp only [ne_eq, neg_eq_zero, mul_eq_zero, div_eq_zero_iff, not_or]
    exact ⟨Complex.exp_ne_zero _, ⟨Complex.I_ne_zero, hsin_ne⟩, hr5_ne⟩
  exact hne hc1.symm

end Papers.arxiv_2107_05020
