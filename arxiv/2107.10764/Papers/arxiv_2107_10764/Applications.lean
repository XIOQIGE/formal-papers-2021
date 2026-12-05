module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naixu Guo, Kosuke Mitarai, Keisuke Fujii,
   "Nonlinear transformation of complex amplitudes via quantum singular value transformation",
   arXiv:2107.10764, https://arxiv.org/abs/2107.10764. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10764.NTCA
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Bernoulli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Quantum Machine Learning Applications, `tanh` Approximation, and Multi-Layer QNNs

This module formalizes **Section 5 (`\label{section:5}`, `main.tex:374-441`)**, **Appendix C
(`\label{app.appro.tanh}`, `main.tex:568-605`)**, and **Appendix D (`\label{app.nn.multi}`,
`main.tex:607-646`)**.

## Main definitions

* `Papers.«arxiv-2107.10764».tanhTaylorCoeff`: the `m`-th odd Bernoulli Taylor coefficient
  `2^(2(m+1)) (2^(2(m+1)) - 1) B_{2(m+1)} / (2(m+1))!` of `Real.tanh`.
* `Papers.«arxiv-2107.10764».tanhTaylorPoly`: the degree-`≤ 2 d` truncated Taylor polynomial of
  `Real.tanh`.

## Main results

* `Papers.«arxiv-2107.10764».section5_single_layer_real_qnn`: single-layer real QNN
  (`Eq. \label{uni.data}`, `main.tex:378-390`).
* `Papers.«arxiv-2107.10764».section5_single_layer_complex_qnn`: single-layer complex QNN and
  partial `N₁`-node classification (`Eq. \label{eq:quantumdata_nn}`, `main.tex:393-412`).
* `Papers.«arxiv-2107.10764».amplitude_re_im_reconstruction`,
  `Papers.«arxiv-2107.10764».amplitude_reconstruction_error`, and
  `Papers.«arxiv-2107.10764».section5_amplitude_estimation_readout`: complex amplitude estimation
  reconstruction identities, error propagation, shifted `(1 + F)/2` and `(1 + i F)/2` QSVT
  implementations, and `O(√N₁ / β)` / `O(N₁^(3/2) / β)` query complexity (`main.tex:421-426`).
* `Papers.«arxiv-2107.10764».hasSum_tanh_taylor`,
  `Papers.«arxiv-2107.10764».leeming_bernoulli_bound`,
  `Papers.«arxiv-2107.10764».appendix_c_tanh_approx_bound`, and
  `Papers.«arxiv-2107.10764».appendix_c_tanh_approx`: exact Bernoulli Taylor series of `Real.tanh`,
  Leeming's Bernoulli bound for `n ≥ 2`, geometric error bound on `[-1, 1]`, and
  `d = O(log(1 / ε))` polynomial approximation (`main.tex:568-605`).
* `Papers.«arxiv-2107.10764».appendix_c_leeming_n1_counterexample` and
  `Papers.«arxiv-2107.10764».appendix_c_tanh_sign_counterexample`: counterexamples to the `n = 1`
  edge case of Eq. (40) (`main.tex:586`) and the redundant `(-1)^(n-1)` factor in Eqs. (38)–(39)
  (`main.tex:573-578`).
* `Papers.«arxiv-2107.10764».appendix_d_two_layer_linear_step` and
  `Papers.«arxiv-2107.10764».appendix_d_multilayer_query_bound`: two-layer linear propagation
  `(I_5 ⊗ V^(2) ⊗ I_{n+1}) A₁`, Layer-2 BCA eigenvalues, and `ℓ`-layer QNN query bounds
  `Õ(d^ℓ √(∏_{j < ℓ - 1} N_j))` and `Õ(d^ℓ N_ℓ √(∏_{j < ℓ} N_j) / β)` (`main.tex:607-646`).
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset Polynomial Filter Topology

/-! ### Section 5: Single-Layer Quantum Neural Networks (`\label{section:5}`) -/

/-- Matrix-vector amplitude action of composing a trainable unitary `V : Gate n` after a
state-preparation oracle `U_ψ : Gate n` preparing `∑_{j < N} ψ_j |j⟩`. -/
theorem preparedState_mul_apply {n N : ℕ} (hN : N ≤ 2 ^ n) (V U_ψ : Gate n) (ψ : Fin N → ℂ)
    (hψ : preparedState U_ψ = ∑ j : Fin N, ψ j • ket (natToBitsEmb hN j)) (r : Fin n → Bool) :
    (preparedState (V * U_ψ)).ofLp r =
      ∑ j : Fin N, (V : Matrix _ _ ℂ) r (natToBitsEmb hN j) * ψ j := by
  rw [preparedState_eq, unitaryEquiv_mul, ← preparedState_eq, hψ, map_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, PiLp.smul_apply, smul_eq_mul,
    unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Section 5 Single-Layer Real QNN (Eq. `\label{uni.data}`, `main.tex:378-390`)**:
Given a classical data-encoding unitary `U_x |0⟩ = ∑_{j < N} x_j |j⟩` (`x : Fin N → ℝ`), an
orthogonal weight unitary `O : Gate n` with real entries `o_{k,j}` on the `N`-subspace, and a
real activation `P : ℝ → ℝ` approximated by a degree-`≤ d` polynomial `P' : ℝ[X]` within
`ε / (2 N₁)` on `[-1, 1]` (`0 < N₁ ≤ N`), applying `theorem_real_ntca` to `O * U_x` prepares the
`N₁`-node single-layer real neural network state `∑_{k < N₁} P(∑_j o_{k,j} x_j) |k⟩` (up to `ε`)
using `3` block-encoding ancillas and `O(d γ_eff √(N₁ / ∑ P'(∑_j o_{k,j} x_j)^2))` controlled
queries to `O * U_x`. -/
theorem section5_single_layer_real_qnn {n N N₁ d : ℕ} (hN₁0 : 0 < N₁) (hN₁N : N₁ ≤ N)
    (hN : N ≤ 2 ^ n) (U_x O : Gate n) (x : Fin N → ℝ) (o : Fin N₁ → Fin N → ℝ)
    (hUx : preparedState U_x = ∑ j : Fin N, (x j : ℂ) • ket (natToBitsEmb hN j))
    (hO : ∀ (k : Fin N₁) (j : Fin N),
      (O : Matrix _ _ ℂ) (natToBitsEmb (hN₁N.trans hN) k) (natToBitsEmb hN j) = (o k j : ℂ))
    (P : ℝ → ℝ) (P' : ℝ[X]) {γ ε : ℝ} (hdegP : P'.natDegree ≤ d) (hε : 0 ≤ ε)
    (hγP : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P t| ≤ γ)
    (hP_approx : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P'.eval t - P t| ≤ ε / (2 * (N₁ : ℝ)))
    (hγeff_pos : 0 < γ + ε / (2 * (N₁ : ℝ)))
    (hS_pos : 0 < ∑ k : Fin N₁, (P'.eval (∑ j : Fin N, o k j * x j)) ^ 2) :
    let hN₁ : N₁ ≤ 2 ^ n := hN₁N.trans hN
    let γ_eff : ℝ := γ + ε / (2 * (N₁ : ℝ))
    let S_norm : ℝ := ∑ k : Fin N₁, (P'.eval (∑ j : Fin N, o k j * x j)) ^ 2
    ∃ (U_amp : Gate (3 + (2 * n + 1)))
      (C_amp : OracleCircuit n ((3 + (2 * n + 1)) + max (n + 5) (3 + (2 * n + 1) + 1))),
      ImplementsWithAncillas (OracleCircuit.toCircuit (O * U_x) C_amp) U_amp ∧
      (∃ (ψ_out : Qubits n) (c_good : ℝ),
        IsNTCAOutputState hN₁ (fun t ↦ (P t : ℂ)) (fun _ ↦ 0) ε
          (fun k ↦ ((∑ j : Fin N, o k j * x j : ℝ) : ℂ)) ψ_out ∧
        0 < c_good ∧
        ancZeroPart 3 (2 * n + 1) (preparedState U_amp) =
          (c_good : ℂ) • zeroAncState 3 (2 * n + 1) (bcaAdRegisterState n ψ_out)) ∧
      (1 / 2 : ℝ) ≤ ‖ancZeroPart 3 (2 * n + 1) (preparedState U_amp)‖ ^ 2 ∧
      OracleCircuit.oracleCount C_amp = 0 ∧
      (OracleCircuit.ctrlOracleCount C_amp : ℝ) ≤
        24 * ((max d 1 : ℕ) : ℝ) * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by
  intro hN₁ γ_eff S_norm
  have hamp : ∀ k : Fin N₁,
      (preparedState (O * U_x)).ofLp (natToBitsEmb hN₁ k) =
        ((∑ j : Fin N, o k j * x j : ℝ) : ℂ) := fun k ↦ by
    rw [preparedState_mul_apply hN O U_x (fun j ↦ (x j : ℂ)) hUx (natToBitsEmb hN₁ k)]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hO k j]
  have hre : ∀ k : Fin N₁,
      ((preparedState (O * U_x)).ofLp (natToBitsEmb hN₁ k)).re = ∑ j : Fin N, o k j * x j :=
    fun k ↦ by rw [hamp k, Complex.ofReal_re]
  have hS' : 0 < ∑ k : Fin N₁,
      (P'.eval ((preparedState (O * U_x)).ofLp (natToBitsEmb hN₁ k)).re) ^ 2 := by
    simpa only [hre] using hS_pos
  obtain ⟨U_amp, C_amp, himpl, hpost, hsucc, hor, hctrl⟩ :=
    theorem_real_ntca hN₁0 hN₁ (O * U_x) P P' hdegP hε hγP hP_approx hγeff_pos hS'
  obtain ⟨ψ_out, c_good, hout, hc_pos, hanc⟩ := isNTCAPostSelectedState_iff.mp hpost
  refine ⟨U_amp, C_amp, himpl, ⟨ψ_out, c_good, ?_, hc_pos, hanc⟩, hsucc, hor, ?_⟩
  · have hfun : (fun k : Fin N₁ ↦ (preparedState (O * U_x)).ofLp (natToBitsEmb hN₁ k)) =
        fun k : Fin N₁ ↦ ((∑ j : Fin N, o k j * x j : ℝ) : ℂ) := funext hamp
    rwa [hfun] at hout
  · simpa only [hre] using hctrl

/-- **Section 5 Single-Layer Complex QNN & Partial `N₁`-Node Classification
(Eq. `\label{eq:quantumdata_nn}`, `main.tex:393-412`)**:
Given a complex input oracle `U_ψ |0⟩ = ∑_{j < N} ψ_j |j⟩`, a trainable unitary `V : Gate n`
with matrix entries `v_{k,j}`, and activation `F(z) = P(Re z) + Q(Im z)` approximated by
degree-`≤ d_p, d_q` polynomials `P', Q'` within `ε / (4 N₁)` on `[-1, 1]`, applying `theorem_ntca`
to `V * U_ψ` prepares the `N₁`-node complex neural network state
`∑_{k < N₁} F(∑_j v_{k,j} ψ_j) |k⟩` (up to `ε`) with `O(d γ_eff √(N₁ / S_norm))` controlled
queries to `V * U_ψ` and `O(n d γ_eff √(N₁ / S_norm))` elementary 1- and 2-qubit gates. -/
theorem section5_single_layer_complex_qnn {n N N₁ d_p d_q : ℕ} (hN₁0 : 0 < N₁) (hN₁N : N₁ ≤ N)
    (hN : N ≤ 2 ^ n) (U_ψ V : Gate n) (ψ : Fin N → ℂ)
    (hUψ : preparedState U_ψ = ∑ j : Fin N, ψ j • ket (natToBitsEmb hN j))
    (P Q : ℝ → ℂ) (P' Q' : ℂ[X]) {γ ε : ℝ}
    (hdegP : P'.natDegree ≤ d_p) (hdegQ : Q'.natDegree ≤ d_q) (hε : 0 ≤ ε)
    (hγP : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖P t‖ ≤ γ)
    (hγQ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖Q t‖ ≤ γ)
    (hP_approx : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖P'.eval (t : ℂ) - P t‖ ≤ ε / (4 * (N₁ : ℝ)))
    (hQ_approx : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖Q'.eval (t : ℂ) - Q t‖ ≤ ε / (4 * (N₁ : ℝ)))
    (hγeff_pos : 0 < γ + ε / (4 * (N₁ : ℝ)))
    (hS_pos : 0 < ∑ k : Fin N₁,
      ‖P'.eval ((∑ j : Fin N,
          (V : Matrix _ _ ℂ) (natToBitsEmb (hN₁N.trans hN) k) (natToBitsEmb hN j) * ψ j).re : ℂ) +
        Q'.eval ((∑ j : Fin N,
          (V : Matrix _ _ ℂ) (natToBitsEmb (hN₁N.trans hN) k) (natToBitsEmb hN j) * ψ j).im : ℂ)‖
        ^ 2) :
    let hN₁ : N₁ ≤ 2 ^ n := hN₁N.trans hN
    let d : ℕ := max d_p d_q
    let γ_eff : ℝ := γ + ε / (4 * (N₁ : ℝ))
    let z : Fin N₁ → ℂ := fun k ↦
      ∑ j : Fin N, (V : Matrix _ _ ℂ) (natToBitsEmb hN₁ k) (natToBitsEmb hN j) * ψ j
    let S_norm : ℝ := ∑ k : Fin N₁,
      ‖P'.eval ((z k).re : ℂ) + Q'.eval ((z k).im : ℂ)‖ ^ 2
    ∃ (U_amp : Gate (5 + (2 * n + 1)))
      (C_amp : OracleCircuit n ((5 + (2 * n + 1)) + max (n + 6) (5 + (2 * n + 1) + 1))),
      ImplementsWithAncillas (OracleCircuit.toCircuit (V * U_ψ) C_amp) U_amp ∧
      (∃ (ψ_out : Qubits n) (c_good : ℝ),
        IsNTCAOutputState hN₁ P Q ε z ψ_out ∧
        0 < c_good ∧
        ancZeroPart 5 (2 * n + 1) (preparedState U_amp) =
          (c_good : ℂ) • zeroAncState 5 (2 * n + 1) (bcaAdRegisterState n ψ_out)) ∧
      (1 / 2 : ℝ) ≤ ‖ancZeroPart 5 (2 * n + 1) (preparedState U_amp)‖ ^ 2 ∧
      OracleCircuit.oracleCount C_amp = 0 ∧
      (OracleCircuit.ctrlOracleCount C_amp : ℝ) ≤
        144 * ((max d 1 : ℕ) : ℝ) * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) ∧
      (OracleCircuit.elemCount C_amp : ℝ) ≤
        320000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) * γ_eff *
          Real.sqrt ((N₁ : ℝ) / S_norm) := by
  intro hN₁ d γ_eff z S_norm
  have hamp : ∀ k : Fin N₁, (preparedState (V * U_ψ)).ofLp (natToBitsEmb hN₁ k) = z k :=
    fun k ↦ preparedState_mul_apply hN V U_ψ ψ hUψ (natToBitsEmb hN₁ k)
  have hS' : 0 < ∑ k : Fin N₁,
      ‖P'.eval (((preparedState (V * U_ψ)).ofLp (natToBitsEmb hN₁ k)).re : ℂ) +
        Q'.eval (((preparedState (V * U_ψ)).ofLp (natToBitsEmb hN₁ k)).im : ℂ)‖ ^ 2 := by
    simpa only [hamp] using hS_pos
  obtain ⟨⟨U_amp, C_amp, himpl, hpost, hsucc, hor, hctrl, helem⟩, _⟩ :=
    theorem_ntca hN₁0 hN₁ (V * U_ψ) P Q P' Q' hdegP hdegQ hε hγP hγQ hP_approx hQ_approx
      hγeff_pos hS'
  obtain ⟨ψ_out, c_good, hout, hc_pos, hanc⟩ := isNTCAPostSelectedState_iff.mp hpost
  refine ⟨U_amp, C_amp, himpl, ⟨ψ_out, c_good, ?_, hc_pos, hanc⟩, hsucc, hor, ?_, ?_⟩
  · have hfun : (fun k : Fin N₁ ↦ (preparedState (V * U_ψ)).ofLp (natToBitsEmb hN₁ k)) = z :=
      funext hamp
    rwa [hfun] at hout
  · simpa only [hamp] using hctrl
  · simpa only [hamp] using helem

/-! ### Section 5: Amplitude Estimation Readout (`main.tex:421-426`) -/

/-- Exact complex amplitude reconstruction identities (`main.tex:423-424`): recovering `a.re` and
`a.im` from the magnitudes `‖a‖`, `‖1 + a‖`, and `‖1 + i a‖`. -/
theorem amplitude_re_im_reconstruction (a : ℂ) :
    a.re = (‖1 + a‖ ^ 2 - ‖a‖ ^ 2 - 1) / 2 ∧
    a.im = (1 + ‖a‖ ^ 2 - ‖1 + Complex.I * a‖ ^ 2) / 2 := by
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnorm_sq (1 + a), hnorm_sq a, hnorm_sq (1 + Complex.I * a)]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  constructor <;> ring

/-- Additive error propagation for complex amplitude reconstruction from estimated magnitudes
`r₀ ≈ ‖a‖`, `r₁ ≈ ‖(1 + a) / 2‖`, and `r₂ ≈ ‖(1 + i a) / 2‖` (`main.tex:422-425`). -/
theorem amplitude_reconstruction_error {a : ℂ} (ha : ‖a‖ ≤ 1) {r₀ r₁ r₂ δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hr₀ : |r₀ - ‖a‖| ≤ δ) (hr₁ : |r₁ - ‖(1 + a) / 2‖| ≤ δ / 2)
    (hr₂ : |r₂ - ‖(1 + Complex.I * a) / 2‖| ≤ δ / 2) :
    let a_hat : ℂ := ⟨((2 * r₁) ^ 2 - r₀ ^ 2 - 1) / 2, (1 + r₀ ^ 2 - (2 * r₂) ^ 2) / 2⟩
    ‖a_hat - a‖ ≤ 6 * δ := by
  intro a_hat
  have h1a_le : ‖1 + a‖ ≤ 2 := by
    calc ‖1 + a‖ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_add_le 1 a
      _ = 1 + ‖a‖ := by rw [norm_one]
      _ ≤ 2 := by linarith
  have h1ia_le : ‖1 + Complex.I * a‖ ≤ 2 := by
    calc ‖1 + Complex.I * a‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * a‖ := norm_add_le 1 (Complex.I * a)
      _ = 1 + ‖a‖ := by rw [norm_one, norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2 := by linarith
  have h2r₁ : |2 * r₁ - ‖1 + a‖| ≤ δ := by
    have hrew : ‖(1 + a) / 2‖ = ‖1 + a‖ / 2 := by
      rw [norm_div, Complex.norm_ofNat]
    rw [hrew] at hr₁
    have hmul : |2 * r₁ - ‖1 + a‖| = 2 * |r₁ - ‖1 + a‖ / 2| := by
      rw [show 2 * r₁ - ‖1 + a‖ = 2 * (r₁ - ‖1 + a‖ / 2) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h2r₂ : |2 * r₂ - ‖1 + Complex.I * a‖| ≤ δ := by
    have hrew : ‖(1 + Complex.I * a) / 2‖ = ‖1 + Complex.I * a‖ / 2 := by
      rw [norm_div, Complex.norm_ofNat]
    rw [hrew] at hr₂
    have hmul : |2 * r₂ - ‖1 + Complex.I * a‖| = 2 * |r₂ - ‖1 + Complex.I * a‖ / 2| := by
      rw [show 2 * r₂ - ‖1 + Complex.I * a‖ = 2 * (r₂ - ‖1 + Complex.I * a‖ / 2) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsq_diff : ∀ (u v M : ℝ), 0 ≤ v → v ≤ M → |u - v| ≤ δ → |u ^ 2 - v ^ 2| ≤ (2 * M + 1) * δ :=
    fun u v M hv hM huv ↦ by
      have hfac : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
      rw [hfac, abs_mul]
      have hsum_le : |u + v| ≤ 2 * M + 1 := by
        have h1 : u + v = (u - v) + 2 * v := by ring
        rw [h1]
        calc |(u - v) + 2 * v| ≤ |u - v| + |2 * v| := abs_add_le _ _
          _ = |u - v| + 2 * v := by rw [abs_of_nonneg (show 0 ≤ 2 * v by linarith)]
          _ ≤ 2 * M + 1 := by linarith
      calc |u - v| * |u + v| ≤ δ * (2 * M + 1) :=
            mul_le_mul huv hsum_le (abs_nonneg _) hδ0
        _ = (2 * M + 1) * δ := by ring
  have hd0 := hsq_diff r₀ ‖a‖ 1 (norm_nonneg _) ha hr₀
  have hd1 := hsq_diff (2 * r₁) ‖1 + a‖ 2 (norm_nonneg _) h1a_le h2r₁
  have hd2 := hsq_diff (2 * r₂) ‖1 + Complex.I * a‖ 2 (norm_nonneg _) h1ia_le h2r₂
  obtain ⟨hre, him⟩ := amplitude_re_im_reconstruction a
  have hre_err : |(a_hat - a).re| ≤ 4 * δ := by
    simp only [a_hat, Complex.sub_re]
    rw [hre]
    have hsplit : ((2 * r₁) ^ 2 - r₀ ^ 2 - 1) / 2 - (‖1 + a‖ ^ 2 - ‖a‖ ^ 2 - 1) / 2 =
        (((2 * r₁) ^ 2 - ‖1 + a‖ ^ 2) - (r₀ ^ 2 - ‖a‖ ^ 2)) / 2 := by ring
    rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub ((2 * r₁) ^ 2 - ‖1 + a‖ ^ 2) (r₀ ^ 2 - ‖a‖ ^ 2)
    linarith
  have him_err : |(a_hat - a).im| ≤ 4 * δ := by
    simp only [a_hat, Complex.sub_im]
    rw [him]
    have hsplit : (1 + r₀ ^ 2 - (2 * r₂) ^ 2) / 2 - (1 + ‖a‖ ^ 2 - ‖1 + Complex.I * a‖ ^ 2) / 2 =
        ((r₀ ^ 2 - ‖a‖ ^ 2) - ((2 * r₂) ^ 2 - ‖1 + Complex.I * a‖ ^ 2)) / 2 := by ring
    rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub (r₀ ^ 2 - ‖a‖ ^ 2) ((2 * r₂) ^ 2 - ‖1 + Complex.I * a‖ ^ 2)
    linarith
  have hsq_le : ‖a_hat - a‖ ^ 2 ≤ (6 * δ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : (a_hat - a).re ^ 2 ≤ (4 * δ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_err 2
    have h2 : (a_hat - a).im ^ 2 ≤ (4 * δ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_err 2
    nlinarith
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- **Section 5 Amplitude Estimation Readout (`main.tex:421-426`)**:
For any degree-`≤ d` polynomials `P', Q' : ℂ[X]` bounded by `γ_eff > 0` on `[-1, 1]`, the three
functions `F(z) = P'(Re z) + Q'(Im z)`, `(1 + F(z)) / 2`, and `(1 + i F(z)) / 2` all preserve the
separable NTCA form with the same degree bound `≤ d` and effective scale `γ_sh := max γ_eff 1`, so
`exists_ntca_prep_circuit` yields explicit `5`-ancilla Fig. 3 preparation circuits for all three
states (each with `≤ 4 * max d 1 + 2` `ctrl-U` calls). In particular, estimating each of the `3`
amplitudes at node `k < N₁` to additive error `β / (48 γ_sh √N₁)` uses `O(γ_sh √N₁ / β)` uses of
the Fig. 3 circuits per node and `O(γ_sh N₁^(3/2) / β)` uses across all `N₁` nodes to reconstruct
every complex node value `F_k` to additive error `β`. -/
theorem section5_amplitude_estimation_readout {n N₁ d : ℕ} (hN₁0 : 0 < N₁) (hN₁ : N₁ ≤ 2 ^ n)
    (U : Gate n) {γ_eff β : ℝ} (hβ : 0 < β)
    (P' Q' : ℂ[X]) (hdegP : P'.natDegree ≤ d) (hdegQ : Q'.natDegree ≤ d)
    (hbdP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P'.eval (x : ℂ)‖ ≤ γ_eff)
    (hbdQ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Q'.eval (x : ℂ)‖ ≤ γ_eff) :
    let γ_sh : ℝ := max γ_eff 1
    let c : Fin N₁ → ℂ := fun j ↦ (preparedState U).ofLp (natToBitsEmb hN₁ j)
    let F : Fin N₁ → ℂ := fun j ↦ P'.eval ((c j).re : ℂ) + Q'.eval ((c j).im : ℂ)
    (∃ (U₀ U₁ U₂ : Gate (5 + (2 * n + 1)))
      (C₀ C₁ C₂ : OracleCircuit n ((5 + (2 * n + 1)) + (n + 6))),
      ImplementsWithAncillas (OracleCircuit.toCircuit U C₀) U₀ ∧
      ImplementsWithAncillas (OracleCircuit.toCircuit U C₁) U₁ ∧
      ImplementsWithAncillas (OracleCircuit.toCircuit U C₂) U₂ ∧
      OracleCircuit.ctrlOracleCount C₀ ≤ 4 * max d 1 + 2 ∧
      OracleCircuit.ctrlOracleCount C₁ ≤ 4 * max d 1 + 2 ∧
      OracleCircuit.ctrlOracleCount C₂ ≤ 4 * max d 1 + 2 ∧
      (∀ j : Fin N₁,
        let w := zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)
        (preparedState U₀).ofLp w = (((8 * γ_sh * Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ) * F j ∧
        (preparedState U₁).ofLp w =
          (((8 * γ_sh * Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ) * ((1 + F j) / 2) ∧
        (preparedState U₂).ofLp w =
          (((8 * γ_sh * Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ) * ((1 + Complex.I * F j) / 2))) ∧
    (3 * (1 / (β / (48 * γ_sh * Real.sqrt (N₁ : ℝ)))) =
        144 * γ_sh * Real.sqrt (N₁ : ℝ) / β ∧
      (N₁ : ℝ) * (3 * (1 / (β / (48 * γ_sh * Real.sqrt (N₁ : ℝ))))) =
        144 * γ_sh * ((N₁ : ℝ) * Real.sqrt (N₁ : ℝ)) / β) := by
  intro γ_sh c F
  have hγsh_pos : 0 < γ_sh := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hγ_le : γ_eff ≤ γ_sh := le_max_left _ _
  have h1_le : (1 : ℝ) ≤ γ_sh := le_max_right _ _
  let P₁ : ℂ[X] := Polynomial.C ((1 / 2 : ℂ)) * (1 + P')
  let Q₁ : ℂ[X] := Polynomial.C ((1 / 2 : ℂ)) * Q'
  let P₂ : ℂ[X] := Polynomial.C ((1 / 2 : ℂ)) * (1 + Polynomial.C Complex.I * P')
  let Q₂ : ℂ[X] := Polynomial.C ((Complex.I / 2 : ℂ)) * Q'
  have hP₁_deg : P₁.natDegree ≤ d :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_add_le 1 P').trans (by simp [hdegP]))
  have hQ₁_deg : Q₁.natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ _).trans hdegQ
  have hP₂_deg : P₂.natDegree ≤ d :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_add_le 1 _).trans
        (by simp [(Polynomial.natDegree_C_mul_le _ _).trans hdegP]))
  have hQ₂_deg : Q₂.natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ _).trans hdegQ
  have hP₁_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P₁.eval (x : ℂ)‖ ≤ γ_sh := fun x hx ↦ by
    simp only [P₁, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
      norm_mul, one_div, norm_inv, Complex.norm_ofNat]
    have htri : ‖1 + P'.eval (x : ℂ)‖ ≤ 2 * γ_sh :=
      (norm_add_le 1 (P'.eval (x : ℂ))).trans (by rw [norm_one]; linarith [hbdP x hx, hγ_le, h1_le])
    linarith
  have hQ₁_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Q₁.eval (x : ℂ)‖ ≤ γ_sh := fun x hx ↦ by
    simp only [Q₁, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, one_div, norm_inv,
      Complex.norm_ofNat]
    linarith [hbdQ x hx, hγ_le, norm_nonneg (Q'.eval (x : ℂ))]
  have hP₂_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P₂.eval (x : ℂ)‖ ≤ γ_sh := fun x hx ↦ by
    simp only [P₂, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
      norm_mul, one_div, norm_inv, Complex.norm_ofNat]
    have hre : ‖1 + Complex.I * P'.eval (x : ℂ)‖ ≤ 2 * γ_sh :=
      (norm_add_le 1 (Complex.I * P'.eval (x : ℂ))).trans (by
        rw [norm_one, norm_mul, Complex.norm_I, one_mul]; linarith [hbdP x hx, hγ_le, h1_le])
    linarith
  have hQ₂_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Q₂.eval (x : ℂ)‖ ≤ γ_sh := fun x hx ↦ by
    simp only [Q₂, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_div, Complex.norm_I,
      Complex.norm_ofNat, one_div]
    linarith [hbdQ x hx, hγ_le, norm_nonneg (Q'.eval (x : ℂ))]
  obtain ⟨U₀, C₀, hi₀, ha₀, _, _, hc₀, _⟩ := exists_ntca_prep_circuit hN₁0 hN₁ U hγsh_pos P' Q'
    hdegP hdegQ (fun x hx ↦ (hbdP x hx).trans hγ_le) (fun x hx ↦ (hbdQ x hx).trans hγ_le)
  obtain ⟨U₁, C₁, hi₁, ha₁, _, _, hc₁, _⟩ :=
    exists_ntca_prep_circuit hN₁0 hN₁ U hγsh_pos P₁ Q₁ hP₁_deg hQ₁_deg hP₁_bd hQ₁_bd
  obtain ⟨U₂, C₂, hi₂, ha₂, _, _, hc₂, _⟩ :=
    exists_ntca_prep_circuit hN₁0 hN₁ U hγsh_pos P₂ Q₂ hP₂_deg hQ₂_deg hP₂_bd hQ₂_bd
  have hextract : ∀ (Ug : Gate (5 + (2 * n + 1))) (A B : ℂ[X]),
      ancZeroPart 5 (2 * n + 1) (preparedState Ug) =
        (((8 * γ_sh * Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ) •
          ∑ j : Fin N₁, (A.eval ((c j).re : ℂ) + B.eval ((c j).im : ℂ)) •
            ket (zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)) →
      ∀ j : Fin N₁,
        (preparedState Ug).ofLp
          (zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)) =
        (((8 * γ_sh * Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ) *
          (A.eval ((c j).re : ℂ) + B.eval ((c j).im : ℂ)) := fun Ug A B hA j ↦ by
    let w := zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)
    have h0 := congrFun (congrArg WithLp.ofLp hA) w
    simp only [ancZeroPart_apply, w, splitBitsEquiv_zeroAncEmbed, ↓reduceIte, PiLp.smul_apply,
      WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ket_apply] at h0
    rw [h0]; congr 1
    rw [Finset.sum_eq_single j (fun j' _ hne ↦ by
      have hne2 : zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false) ≠
          zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₁ j') (zeroBits n) false) := by
        intro h; apply hne
        have h1 := congrArg (fun u ↦ (bcaBitsEquiv n (splitBitsEquiv 5 (2 * n + 1) u).2).1) h
        simp only [splitBitsEquiv_zeroAncEmbed, bcaBitsEquiv_bcaBits] at h1
        exact (natToBitsEmb hN₁).injective h1.symm
      simp [hne2]) (by simp)]
    simp
  refine ⟨⟨U₀, U₁, U₂, C₀, C₁, C₂, hi₀, hi₁, hi₂, hc₀, hc₁, hc₂, fun j ↦ ?_⟩, ?_, ?_⟩
  · refine ⟨hextract U₀ P' Q' ha₀ j, ?_, ?_⟩
    · rw [hextract U₁ P₁ Q₁ ha₁ j]
      simp only [P₁, Q₁, F, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_one]
      ring
    · rw [hextract U₂ P₂ Q₂ ha₂ j]
      simp only [P₂, Q₂, F, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_one]
      ring
  · have hβne : β ≠ 0 := ne_of_gt hβ
    have hγne : γ_sh ≠ 0 := ne_of_gt hγsh_pos
    have hNpos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁0
    have hsqne : Real.sqrt (N₁ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hNpos
    field_simp [hβne, hγne, hsqne]; ring
  · have hβne : β ≠ 0 := ne_of_gt hβ
    have hγne : γ_sh ≠ 0 := ne_of_gt hγsh_pos
    have hNpos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁0
    have hsqne : Real.sqrt (N₁ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hNpos
    field_simp [hβne, hγne, hsqne]; ring

/-! ### Appendix C: Polynomial Approximation of `tanh` (`\label{app.appro.tanh}`) -/

/-- The `m`-th odd Bernoulli Taylor coefficient of `Real.tanh`:
`2^(2(m+1)) * (2^(2(m+1)) - 1) * B_{2(m+1)} / (2(m+1))!` (so `m = 0` gives `1` for `x`,
`m = 1` gives `-1 / 3` for `x^3`, etc.; note `B_{2(m+1)}` already carries sign `(-1)^m`). -/
noncomputable def tanhTaylorCoeff (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * (m + 1)) * ((2 : ℝ) ^ (2 * (m + 1)) - 1) *
    (bernoulli (2 * (m + 1)) : ℝ) / ((2 * (m + 1)).factorial : ℝ)

/-- Degree-`≤ 2 d` truncated Bernoulli Taylor polynomial of `Real.tanh`:
`P'_d(x) = ∑_{m=0}^{d-1} tanhTaylorCoeff m * x^(2 m + 1)`. -/
noncomputable def tanhTaylorPoly (d : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.range d, Polynomial.C (tanhTaylorCoeff m) * Polynomial.X ^ (2 * m + 1)

/-- Evaluation formula for `tanhTaylorPoly`. -/
theorem eval_tanhTaylorPoly (d : ℕ) (x : ℝ) :
    (tanhTaylorPoly d).eval x = ∑ m ∈ Finset.range d, tanhTaylorCoeff m * x ^ (2 * m + 1) := by
  change (Polynomial.evalRingHom x) (tanhTaylorPoly d) = _
  simp [tanhTaylorPoly]

/-- Degree bound for `tanhTaylorPoly`. -/
theorem natDegree_tanhTaylorPoly_le (d : ℕ) : (tanhTaylorPoly d).natDegree ≤ 2 * d := by
  unfold tanhTaylorPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun m hm ↦ ?_⟩
  rw [Finset.mem_range] at hm
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le (2 * m + 1)).trans (by omega))

private theorem sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ n ∈ Finset.range (2 * N), f n =
      (∑ n ∈ Finset.range N, f (2 * n)) + ∑ n ∈ Finset.range N, f (2 * n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ac_rfl

private theorem hasSum_odd_inv_pow {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k))
      ((1 - (2 : ℝ)⁻¹ ^ (2 * k)) *
        ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
          (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ))) := by
  let Z : ℝ := (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
    (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)
  have hZ : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 * k)) Z := hasSum_zeta_nat hk
  have heven : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((2 * n : ℕ) : ℝ) ^ (2 * k))
      ((2 : ℝ)⁻¹ ^ (2 * k) * Z) := by
    have hmul := hZ.mul_left ((2 : ℝ)⁻¹ ^ (2 * k))
    refine hmul.congr_fun fun n ↦ ?_
    push_cast
    rw [mul_pow, inv_pow, one_div, one_div, ← mul_inv]
  have htAll : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (2 * N), (1 : ℝ) / (n : ℝ) ^ (2 * k))
      atTop (𝓝 Z) :=
    hZ.tendsto_sum_nat.comp (StrictMono.tendsto_atTop fun a b hab ↦ by omega)
  have htEven : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (1 : ℝ) / ((2 * n : ℕ) : ℝ) ^ (2 * k))
      atTop (𝓝 ((2 : ℝ)⁻¹ ^ (2 * k) * Z)) := heven.tendsto_sum_nat
  have htOdd : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ (2 * k))
      atTop (𝓝 ((1 - (2 : ℝ)⁻¹ ^ (2 * k)) * Z)) := by
    have hsub := htAll.sub htEven
    have hval : Z - (2 : ℝ)⁻¹ ^ (2 * k) * Z = (1 - (2 : ℝ)⁻¹ ^ (2 * k)) * Z := by ring
    rw [hval] at hsub
    refine hsub.congr fun N ↦ ?_
    rw [sum_range_two_mul (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (2 * k)) N]
    ring
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity) _).mpr htOdd

private theorem cotTerm_div_two_aux (z : ℂ) (n : ℕ) :
    cotTerm (z / 2) n = 2 * cotTerm z (2 * n + 1) := by
  have h₁ : z / 2 - (n + 1) = (z - ((2 * n + 1 : ℕ) + 1)) / 2 := by push_cast; ring
  have h₂ : z / 2 + (n + 1) = (z + ((2 * n + 1 : ℕ) + 1)) / 2 := by push_cast; ring
  rw [cotTerm, cotTerm, h₁, h₂, one_div_div, one_div_div]
  ring

private theorem cot_mul_I_aux (z : ℂ) :
    Complex.cot (z * Complex.I) = -(Complex.cosh z / Complex.sinh z) * Complex.I := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I, ← div_div, Complex.div_I]
  ring

private theorem hasSum_cotTerm_two_mul_aux {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ ↦ cotTerm z (2 * n))
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) -
        (Real.pi : ℂ) / 2 * Complex.cot ((Real.pi : ℂ) * (z / 2))) := by
  have hz₂ : z / 2 ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    exact hz ⟨2 * k, by push_cast; rw [hk]; ring⟩
  have hall : HasSum (cotTerm z)
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z) := by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have hodd : HasSum (fun n : ℕ ↦ cotTerm z (2 * n + 1))
      (((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z / 2)) - 1 / (z / 2)) / 2) := by
    have h := (summable_cotTerm hz₂).hasSum
    rw [← cot_series_rep' hz₂] at h
    simpa [cotTerm_div_two_aux] using h.div_const 2
  have heven : HasSum (fun n : ℕ ↦ cotTerm z (2 * n)) (∑' n : ℕ, cotTerm z (2 * n)) :=
    ((summable_cotTerm hz).comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))).hasSum
  convert heven using 1
  have h := hall.unique (heven.even_add_odd hodd)
  linear_combination h

private theorem hasSum_pi_div_two_mul_tanh_aux (y : ℝ) :
    HasSum (fun n : ℕ ↦ 2 * y / (y ^ 2 + (2 * n + 1) ^ 2))
      (Real.pi / 2 * Real.tanh (Real.pi * y / 2)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hz : (y : ℂ) * Complex.I ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    exact hy (by simpa using congrArg Complex.im hk.symm)
  have h := (hasSum_cotTerm_two_mul_aux hz).mul_left Complex.I
  have hterm (n : ℕ) :
      Complex.I * cotTerm ((y : ℂ) * Complex.I) (2 * n) =
        ((2 * y / (y ^ 2 + (2 * n + 1) ^ 2) : ℝ) : ℂ) := by
    have hd : ((y : ℂ) ^ 2 + (2 * n + 1) ^ 2) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < y ^ 2 + (2 * n + 1) ^ 2).ne'
    have hmul : ((y : ℂ) * Complex.I + (2 * n + 1)) * ((y : ℂ) * Complex.I - (2 * n + 1)) =
        -((y : ℂ) ^ 2 + (2 * n + 1) ^ 2) := by
      linear_combination (y : ℂ) ^ 2 * Complex.I_sq
    rw [cotTerm_identity hz]
    push_cast
    rw [hmul]
    field_simp
    linear_combination -(y : ℂ) * Complex.I_sq
  simp only [hterm] at h
  rw [← Complex.hasSum_ofReal]
  convert h using 1
  have hu : Real.pi * y / 2 ≠ 0 := by positivity
  have hs : Complex.sinh (Real.pi * y / 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sinh_ne_zero.mpr hu
  have hc : Complex.cosh (Real.pi * y / 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.cosh_pos (Real.pi * y / 2)).ne'
  have e₁ : (Real.pi : ℂ) * ((y : ℂ) * Complex.I) = 2 * ((Real.pi : ℂ) * y / 2) * Complex.I := by
    ring
  have e₂ : (Real.pi : ℂ) * ((y : ℂ) * Complex.I / 2) = (Real.pi : ℂ) * y / 2 * Complex.I := by
    ring
  rw [e₁, e₂, cot_mul_I_aux, cot_mul_I_aux, Complex.cosh_two_mul, Complex.sinh_two_mul]
  push_cast [Real.tanh_eq_sinh_div_cosh]
  field_simp
  rw [Complex.I_sq]
  ring

/-- **Exact Bernoulli Taylor Series of `Real.tanh` (`|x| < π / 2`)**:
Derived unconditionally from Mathlib's cotangent Mittag-Leffler expansion (`cot_series_rep'`) and
`hasSum_zeta_nat` via absolute Fubini summation. -/
theorem hasSum_tanh_taylor {x : ℝ} (hx : |x| < Real.pi / 2) :
    HasSum (fun m : ℕ ↦ tanhTaylorCoeff m * x ^ (2 * m + 1)) (Real.tanh x) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let y : ℝ := 2 * x / Real.pi
  have hy_abs : |y| < 1 := by
    rw [show y = 2 * x / Real.pi from rfl, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hpi, div_lt_one hpi]
    linarith
  have htanh : HasSum (fun n : ℕ ↦ (2 / Real.pi) * (2 * y / (y ^ 2 + ((2 * n + 1 : ℕ) : ℝ) ^ 2)))
      (Real.tanh x) := by
    have h := (hasSum_pi_div_two_mul_tanh_aux y).mul_left (2 / Real.pi)
    have harg : Real.pi * y / 2 = x := by
      simp only [y]; field_simp [ne_of_gt hpi]
    have hsc : (2 / Real.pi) * (Real.pi / 2 * Real.tanh (Real.pi * y / 2)) = Real.tanh x := by
      rw [harg]; field_simp [ne_of_gt hpi]
    rw [hsc] at h
    refine h.congr_fun fun n ↦ by push_cast; rfl
  let g : ℕ → ℕ → ℝ := fun m n ↦
    (-1 : ℝ) ^ m * 2 * (2 / Real.pi) ^ (2 * (m + 1)) * x ^ (2 * m + 1) /
      ((2 * n + 1 : ℕ) : ℝ) ^ (2 * (m + 1))
  have hrow_n : ∀ n : ℕ, HasSum (fun m : ℕ ↦ g m n)
      ((2 / Real.pi) * (2 * y / (y ^ 2 + ((2 * n + 1 : ℕ) : ℝ) ^ 2))) := fun n ↦ by
    have hdn_ge1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hdn_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by linarith
    let r : ℝ := -(y / ((2 * n + 1 : ℕ) : ℝ)) ^ 2
    have hr_abs : |r| < 1 := by
      rw [show r = -(y / ((2 * n + 1 : ℕ) : ℝ)) ^ 2 from rfl, abs_neg, abs_pow, abs_div,
        abs_of_pos hdn_pos]
      have hdiv : |y| / ((2 * n + 1 : ℕ) : ℝ) < 1 :=
        (div_lt_one hdn_pos).mpr (lt_of_lt_of_le hy_abs hdn_ge1)
      have hnn : 0 ≤ |y| / ((2 * n + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have hgeom := (hasSum_geometric_of_abs_lt_one hr_abs).mul_left
      ((2 / Real.pi) * (2 * y / ((2 * n + 1 : ℕ) : ℝ) ^ 2))
    have hval : (2 / Real.pi) * (2 * y / ((2 * n + 1 : ℕ) : ℝ) ^ 2) * (1 - r)⁻¹ =
        (2 / Real.pi) * (2 * y / (y ^ 2 + ((2 * n + 1 : ℕ) : ℝ) ^ 2)) := by
      have hden_ne : y ^ 2 + ((2 * n + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      have hdn_ne : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hdn_pos
      have h1r : 1 - r = (y ^ 2 + ((2 * n + 1 : ℕ) : ℝ) ^ 2) / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
        simp only [r]; field_simp [hdn_ne]; ring
      rw [h1r, inv_div]
      field_simp [hdn_ne, hden_ne]
    rw [hval] at hgeom
    refine hgeom.congr_fun fun m ↦ ?_
    simp only [g, r, y]
    have hneg : (-( (2 * x / Real.pi / ((2 * n + 1 : ℕ) : ℝ)) ^ 2 )) ^ m =
        (-1 : ℝ) ^ m * ((2 * x / Real.pi) ^ 2 / ((2 * n + 1 : ℕ) : ℝ) ^ 2) ^ m := by
      rw [show -((2 * x / Real.pi / ((2 * n + 1 : ℕ) : ℝ)) ^ 2) =
        (-1 : ℝ) * ((2 * x / Real.pi) ^ 2 / ((2 * n + 1 : ℕ) : ℝ) ^ 2) by rw [div_pow]; ring,
        mul_pow]
    rw [hneg, div_pow, div_pow, ← pow_mul, ← pow_mul, div_pow, mul_pow]
    have hdn_ne : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hdn_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m, pow_add, pow_add, pow_add]
    field_simp [hdn_ne, hpi_ne]
    ring
  have hcol_m : ∀ m : ℕ, HasSum (fun n : ℕ ↦ g m n) (tanhTaylorCoeff m * x ^ (2 * m + 1)) :=
    fun m ↦ by
      have hodd := (hasSum_odd_inv_pow (k := m + 1) (Nat.succ_ne_zero m)).mul_left
        ((-1 : ℝ) ^ m * 2 * (2 / Real.pi) ^ (2 * (m + 1)) * x ^ (2 * m + 1))
      have hval : (-1 : ℝ) ^ m * 2 * (2 / Real.pi) ^ (2 * (m + 1)) * x ^ (2 * m + 1) *
          ((1 - (2 : ℝ)⁻¹ ^ (2 * (m + 1))) *
            ((-1 : ℝ) ^ (m + 1 + 1) * (2 : ℝ) ^ (2 * (m + 1) - 1) * Real.pi ^ (2 * (m + 1)) *
              (bernoulli (2 * (m + 1)) : ℝ) / ((2 * (m + 1)).factorial : ℝ))) =
          tanhTaylorCoeff m * x ^ (2 * m + 1) := by
        unfold tanhTaylorCoeff
        have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1 + 1) = 1 := by
          rw [← pow_add, show m + (m + 1 + 1) = 2 * (m + 1) by omega, pow_mul]
          norm_num
        have hpow2 : (2 : ℝ) * (2 : ℝ) ^ (2 * (m + 1) - 1) = (2 : ℝ) ^ (2 * (m + 1)) := by
          rw [← pow_succ', show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega]
        have hsub2 : (2 : ℝ) ^ (2 * (m + 1)) * (1 - (2 : ℝ)⁻¹ ^ (2 * (m + 1))) =
            (2 : ℝ) ^ (2 * (m + 1)) - 1 := by
          rw [mul_sub, mul_one, inv_pow, mul_inv_cancel₀ (by positivity)]
        rw [div_pow]
        have hpi_ne : Real.pi ^ (2 * (m + 1)) ≠ 0 := by positivity
        have hfac_ne : ((2 * (m + 1)).factorial : ℝ) ≠ 0 := by positivity
        calc (-1 : ℝ) ^ m * 2 * ((2 : ℝ) ^ (2 * (m + 1)) / Real.pi ^ (2 * (m + 1))) *
              x ^ (2 * m + 1) *
              ((1 - (2 : ℝ)⁻¹ ^ (2 * (m + 1))) *
                ((-1 : ℝ) ^ (m + 1 + 1) * (2 : ℝ) ^ (2 * (m + 1) - 1) * Real.pi ^ (2 * (m + 1)) *
                  (bernoulli (2 * (m + 1)) : ℝ) / ((2 * (m + 1)).factorial : ℝ)))
            = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1 + 1)) *
              ((2 : ℝ) * (2 : ℝ) ^ (2 * (m + 1) - 1)) *
              ((2 : ℝ) ^ (2 * (m + 1)) * (1 - (2 : ℝ)⁻¹ ^ (2 * (m + 1)))) *
              (Real.pi ^ (2 * (m + 1)) / Real.pi ^ (2 * (m + 1))) *
              (bernoulli (2 * (m + 1)) : ℝ) / ((2 * (m + 1)).factorial : ℝ) * x ^ (2 * m + 1) := by
                ring
          _ = (2 : ℝ) ^ (2 * (m + 1)) * ((2 : ℝ) ^ (2 * (m + 1)) - 1) *
              (bernoulli (2 * (m + 1)) : ℝ) / ((2 * (m + 1)).factorial : ℝ) * x ^ (2 * m + 1) := by
                rw [hsign, hpow2, hsub2, div_self hpi_ne]; ring
      rw [hval] at hodd
      refine hodd.congr_fun fun n ↦ by simp only [g]; ring
  have hsum_prod : Summable (Function.uncurry g) := by
    have hsm : Summable (fun m : ℕ ↦ (4 / Real.pi) * |y| ^ (2 * m + 1)) := by
      have hlt : |y| ^ 2 < 1 := by nlinarith [abs_nonneg y]
      have hg := (hasSum_geometric_of_lt_one (sq_nonneg _) hlt).summable.mul_left
        ((4 / Real.pi) * |y|)
      refine hg.congr fun m ↦ ?_
      rw [← pow_mul, pow_add, pow_one]; ring
    have hsn : Summable (fun n : ℕ ↦ (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2) :=
      (hasSum_odd_inv_pow (k := 1) one_ne_zero).summable
    have hbound := hsm.mul_of_nonneg hsn (fun m ↦ by positivity) (fun n ↦ by positivity)
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ ↦
      ((4 / Real.pi) * |y| ^ (2 * p.1 + 1)) * ((1 : ℝ) / ((2 * p.2 + 1 : ℕ) : ℝ) ^ 2)) hbound ?_
    rintro ⟨m, n⟩
    simp only [Function.uncurry, g, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hpi)]
    have hdn_ge1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hdn_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by linarith
    rw [abs_of_pos hdn_pos]
    have hnum : 2 * (2 / Real.pi) ^ (2 * (m + 1)) * |x| ^ (2 * m + 1) =
        (4 / Real.pi) * |y| ^ (2 * m + 1) := by
      have hy_eq : |y| = (2 / Real.pi) * |x| := by
        simp only [y, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpi]
        ring
      rw [hy_eq, mul_pow, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
      ring
    rw [hnum, mul_one_div]
    have hden_le : ((2 * n + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (2 * (m + 1)) :=
      pow_le_pow_right₀ hdn_ge1 (by omega)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have heq : ∑' m : ℕ, tanhTaylorCoeff m * x ^ (2 * m + 1) = Real.tanh x := by
    calc ∑' m : ℕ, tanhTaylorCoeff m * x ^ (2 * m + 1)
        = ∑' m : ℕ, ∑' n : ℕ, g m n := tsum_congr fun m ↦ (hcol_m m).tsum_eq.symm
      _ = ∑' n : ℕ, ∑' m : ℕ, g m n := hsum_prod.tsum_comm.symm
      _ = ∑' n : ℕ, (2 / Real.pi) * (2 * y / (y ^ 2 + ((2 * n + 1 : ℕ) : ℝ) ^ 2)) :=
            tsum_congr fun n ↦ (hrow_n n).tsum_eq
      _ = Real.tanh x := htanh.tsum_eq
  have hsumm : Summable (fun m : ℕ ↦ tanhTaylorCoeff m * x ^ (2 * m + 1)) :=
    hsum_prod.prod.congr fun m ↦ (hcol_m m).tsum_eq
  rw [← heq]
  exact hsumm.hasSum

/-- Sharp geometric bound on the Bernoulli Taylor coefficients of `Real.tanh`:
`|tanhTaylorCoeff m| ≤ (π^2 / 3) * (2 / π)^(2 * (m + 1))` for all `m : ℕ`. -/
theorem abs_tanhTaylorCoeff_le (m : ℕ) :
    |tanhTaylorCoeff m| ≤ (Real.pi ^ 2 / 3) * (2 / Real.pi) ^ (2 * (m + 1)) := by
  have hk : m + 1 ≠ 0 := Nat.succ_ne_zero m
  have hpi : 0 < Real.pi := Real.pi_pos
  have hz := hasSum_zeta_nat hk
  have hzeta_le : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * (m + 1)) ≤ Real.pi ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hz.summable hasSum_zeta_two.summable
    rcases n with _ | n
    · simp
    · have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hn1 (by omega))
  have hzeta_nn : 0 ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * (m + 1)) :=
    tsum_nonneg fun n ↦ by positivity
  have hB_abs : |(bernoulli (2 * (m + 1)) : ℝ)| / ((2 * (m + 1)).factorial : ℝ) =
      (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * (m + 1))) /
        ((2 : ℝ) ^ (2 * (m + 1) - 1) * Real.pi ^ (2 * (m + 1))) := by
    have hval := hz.tsum_eq
    have habs : |(-1 : ℝ) ^ (m + 1 + 1) * (2 : ℝ) ^ (2 * (m + 1) - 1) * Real.pi ^ (2 * (m + 1)) *
        (bernoulli (2 * (m + 1)) : ℝ) / ((2 * (m + 1)).factorial : ℝ)| =
        ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * (m + 1)) := by
      rw [← hval, abs_of_nonneg hzeta_nn]
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * (m + 1) - 1)),
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ (2 * (m + 1))),
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * (m + 1)).factorial : ℝ))] at habs
    have hden_ne : (2 : ℝ) ^ (2 * (m + 1) - 1) * Real.pi ^ (2 * (m + 1)) ≠ 0 := by positivity
    rw [← habs]; field_simp [hden_ne]
  have hpow2_sub : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (m + 1)) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hcoeff_eq : |tanhTaylorCoeff m| =
      (2 : ℝ) ^ (2 * (m + 1)) * ((2 : ℝ) ^ (2 * (m + 1)) - 1) *
        (|(bernoulli (2 * (m + 1)) : ℝ)| / ((2 * (m + 1)).factorial : ℝ)) := by
    unfold tanhTaylorCoeff
    rw [mul_div_assoc, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * (m + 1))),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (m + 1)) - 1), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * (m + 1)).factorial : ℝ))]
  rw [hcoeff_eq, hB_abs]
  have h2_le : (2 : ℝ) ^ (2 * (m + 1)) - 1 ≤ (2 : ℝ) ^ (2 * (m + 1)) := by linarith
  have h2pow : (2 : ℝ) ^ (2 * (m + 1)) * (2 : ℝ) ^ (2 * (m + 1)) /
      (2 : ℝ) ^ (2 * (m + 1) - 1) = 2 * (2 : ℝ) ^ (2 * (m + 1)) := by
    have hne : (2 : ℝ) ^ (2 * (m + 1) - 1) ≠ 0 := by positivity
    have hsplit : (2 : ℝ) ^ (2 * (m + 1)) = 2 * (2 : ℝ) ^ (2 * (m + 1) - 1) := by
      rw [← pow_succ', show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega]
    conv_lhs => arg 1; arg 1; rw [hsplit]
    field_simp [hne]
  calc (2 : ℝ) ^ (2 * (m + 1)) * ((2 : ℝ) ^ (2 * (m + 1)) - 1) *
        ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * (m + 1))) /
          ((2 : ℝ) ^ (2 * (m + 1) - 1) * Real.pi ^ (2 * (m + 1))))
      ≤ (2 : ℝ) ^ (2 * (m + 1)) * (2 : ℝ) ^ (2 * (m + 1)) *
          ((Real.pi ^ 2 / 6) / ((2 : ℝ) ^ (2 * (m + 1) - 1) * Real.pi ^ (2 * (m + 1)))) := by
        gcongr
    _ = ((2 : ℝ) ^ (2 * (m + 1)) * (2 : ℝ) ^ (2 * (m + 1)) / (2 : ℝ) ^ (2 * (m + 1) - 1)) *
          (Real.pi ^ 2 / 6) / Real.pi ^ (2 * (m + 1)) := by ring
    _ = (Real.pi ^ 2 / 3) * (2 / Real.pi) ^ (2 * (m + 1)) := by
        rw [h2pow, div_pow]; ring

/-- **Appendix C Eq. (40) Repaired (`main.tex:585-587`, Leeming's bound for `n ≥ 2`)**:
For every integer `n ≥ 2`, `|B_{2n}| < 5 * √(π * n) * (n / (π * e)) ^ (2 * n)`. -/
theorem leeming_bernoulli_bound {n : ℕ} (hn : 2 ≤ n) :
    |(bernoulli (2 * n) : ℝ)| <
      5 * Real.sqrt (Real.pi * (n : ℝ)) * ((n : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * n) := by
  have hn0 : n ≠ 0 := by omega
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hz := hasSum_zeta_nat hn0
  have hzeta_le : ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (2 * n) ≤ Real.pi ^ 4 / 90 := by
    rw [← hasSum_zeta_four.tsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hz.summable hasSum_zeta_four.summable
    rcases k with _ | k
    · simp [zero_pow (by omega : 2 * n ≠ 0)]
    · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hk1 (by omega))
  have hzeta_nn : 0 ≤ ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (2 * n) := tsum_nonneg fun k ↦ by positivity
  have hB_eq : |(bernoulli (2 * n) : ℝ)| =
      (2 * ((2 * n).factorial : ℝ) / (2 * Real.pi) ^ (2 * n)) *
        (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (2 * n)) := by
    have hval := hz.tsum_eq
    have habs : |(-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) *
        (bernoulli (2 * n) : ℝ) / ((2 * n).factorial : ℝ)| =
        ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (2 * n) := by
      rw [← hval, abs_of_nonneg hzeta_nn]
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n - 1)),
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ (2 * n)),
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * n).factorial : ℝ))] at habs
    have h2 : (2 : ℝ) ^ (2 * n) = 2 * (2 : ℝ) ^ (2 * n - 1) := by
      rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega]
    have hden_ne : (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) ≠ 0 := by positivity
    rw [← habs, mul_pow, h2]
    field_simp [hden_ne]
  have hst_id : 2 * ((2 * n).factorial : ℝ) / (2 * Real.pi) ^ (2 * n) =
      4 * Stirling.stirlingSeq (2 * n) * Real.sqrt (n : ℝ) *
        ((n : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * n) := by
    rw [Stirling.stirlingSeq]
    have hsqrt : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
      rw [show (2 : ℝ) * ((2 * n : ℕ) : ℝ) = (2 : ℝ) ^ 2 * (n : ℝ) by push_cast; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hsqrt]
    have hpow : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
        (2 : ℝ) ^ (2 * n) * ((n : ℝ) / Real.exp 1) ^ (2 * n) := by
      rw [show ((2 * n : ℕ) : ℝ) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) by push_cast; ring,
        mul_pow]
    rw [hpow, mul_pow, div_pow, div_pow, mul_pow]
    have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    have hn_ne : (n : ℝ) ^ (2 * n) ≠ 0 := by positivity
    have he_ne : (Real.exp 1) ^ (2 * n) ≠ 0 := by positivity
    have hpi_ne : Real.pi ^ (2 * n) ≠ 0 := by positivity
    have h2_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
    field_simp [hsq_ne, hn_ne, he_ne, hpi_ne, h2_ne]
    norm_num
  have hst_le : Stirling.stirlingSeq (2 * n) ≤ Stirling.stirlingSeq 4 := by
    have h := Stirling.stirlingSeq'_antitone (show 3 ≤ 2 * n - 1 by omega)
    simpa only [Function.comp_apply, Nat.succ_eq_add_one,
      show 2 * n - 1 + 1 = 2 * n by omega] using h
  have hst4 : Stirling.stirlingSeq 4 = 3 * (Real.exp 1) ^ 4 / (64 * Real.sqrt 2) := by
    rw [Stirling.stirlingSeq]
    have h4f : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    have h8 : Real.sqrt (2 * ((4 : ℕ) : ℝ)) = 2 * Real.sqrt 2 := by
      rw [show (2 : ℝ) * ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4f, h8, div_pow]
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    have he4 : (Real.exp 1) ^ 4 ≠ 0 := by positivity
    push_cast
    field_simp [hsq2, he4]
    ring
  have hconst_lt : 4 * Stirling.stirlingSeq 4 * (Real.pi ^ 4 / 90) < 5 * Real.sqrt Real.pi := by
    rw [hst4]
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow_lt : (Real.exp 1) ^ 8 * Real.pi ^ 7 < 11520000 := by
      have he8 : (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 :=
        pow_lt_pow_left₀ he_lt (le_of_lt he) (by omega)
      have hp7 : Real.pi ^ 7 < (3.15 : ℝ) ^ 7 := pow_lt_pow_left₀ hpi_lt (le_of_lt hpi) (by omega)
      have hmul : (Real.exp 1) ^ 8 * Real.pi ^ 7 < (2.72 : ℝ) ^ 8 * (3.15 : ℝ) ^ 7 :=
        mul_lt_mul'' he8 hp7 (by positivity) (by positivity)
      linarith [show (2.72 : ℝ) ^ 8 * (3.15 : ℝ) ^ 7 < 11520000 by norm_num]
    have hsq_lt : (4 * (3 * (Real.exp 1) ^ 4 / (64 * Real.sqrt 2)) * (Real.pi ^ 4 / 90)) ^ 2 <
        (5 * Real.sqrt Real.pi) ^ 2 := by
      have hLHS : (4 * (3 * (Real.exp 1) ^ 4 / (64 * Real.sqrt 2)) * (Real.pi ^ 4 / 90)) ^ 2 =
          (Real.exp 1) ^ 8 * Real.pi ^ 8 / 460800 := by
        rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        ring
      have hRHS : (5 * Real.sqrt Real.pi) ^ 2 = 25 * Real.pi := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hpi)]; ring
      rw [hLHS, hRHS]
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 460800)]
      have h8 : (Real.exp 1) ^ 8 * Real.pi ^ 8 = ((Real.exp 1) ^ 8 * Real.pi ^ 7) * Real.pi := by
        ring
      rw [h8]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  rw [hB_eq, hst_id]
  have hsqrt_mul : Real.sqrt (Real.pi * (n : ℝ)) = Real.sqrt Real.pi * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (le_of_lt hpi) (n : ℝ)
  rw [hsqrt_mul]
  have h1 : 4 * Stirling.stirlingSeq (2 * n) * Real.sqrt (n : ℝ) *
        ((n : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * n) *
        (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (2 * n)) ≤
      (4 * Stirling.stirlingSeq 4 * (Real.pi ^ 4 / 90)) *
        (Real.sqrt (n : ℝ) * ((n : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * n)) := by
    have hmul : 4 * Stirling.stirlingSeq (2 * n) * (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (2 * n)) ≤
        4 * Stirling.stirlingSeq 4 * (Real.pi ^ 4 / 90) := by
      have hst_nn : 0 ≤ Stirling.stirlingSeq (2 * n) := by
        have hpos := Stirling.stirlingSeq'_pos (2 * n - 1)
        simpa only [Nat.succ_eq_add_one, show 2 * n - 1 + 1 = 2 * n by omega] using le_of_lt hpos
      have h4_le : 4 * Stirling.stirlingSeq (2 * n) ≤ 4 * Stirling.stirlingSeq 4 := by linarith
      exact mul_le_mul h4_le hzeta_le hzeta_nn (by linarith)
    calc 4 * Stirling.stirlingSeq (2 * n) * Real.sqrt (n : ℝ) *
          ((n : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * n) *
          (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (2 * n))
        = (4 * Stirling.stirlingSeq (2 * n) * (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (2 * n))) *
            (Real.sqrt (n : ℝ) * ((n : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * n)) := by ring
      _ ≤ (4 * Stirling.stirlingSeq 4 * (Real.pi ^ 4 / 90)) *
            (Real.sqrt (n : ℝ) * ((n : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * n)) := by gcongr
  have h2 : (4 * Stirling.stirlingSeq 4 * (Real.pi ^ 4 / 90)) *
        (Real.sqrt (n : ℝ) * ((n : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * n)) <
      5 * (Real.sqrt Real.pi * Real.sqrt (n : ℝ)) *
        ((n : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * n) := by
    have hpos_fac : 0 < Real.sqrt (n : ℝ) * ((n : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * n) := by
      positivity
    calc (4 * Stirling.stirlingSeq 4 * (Real.pi ^ 4 / 90)) *
          (Real.sqrt (n : ℝ) * ((n : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * n))
        < (5 * Real.sqrt Real.pi) *
            (Real.sqrt (n : ℝ) * ((n : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * n)) :=
          mul_lt_mul_of_pos_right hconst_lt hpos_fac
      _ = 5 * (Real.sqrt Real.pi * Real.sqrt (n : ℝ)) *
            ((n : ℝ) / (Real.pi * Real.exp 1)) ^ (2 * n) := by ring
  exact lt_of_le_of_lt h1 h2

/-- **Counterexample to Appendix C Eq. (40) at `n = 1` (`main.tex:585-587`)**:
At `n = 1`, `|B_2| = 1 / 6 ≈ 0.1667`, whereas `5 * √(π * 1) * (1 / (π * e))^2 ≈ 0.1215 < 1 / 6`,
so Eq. (40) requires `n ≥ 2` (proved in `leeming_bernoulli_bound`). -/
theorem appendix_c_leeming_n1_counterexample :
    5 * Real.sqrt (Real.pi * (1 : ℝ)) * ((1 : ℝ) / (Real.pi * Real.exp 1)) ^ 2 <
      |(bernoulli 2 : ℝ)| := by
  rw [bernoulli_two, mul_one, one_div]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have he : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h900 : (900 : ℝ) < Real.pi ^ 3 * (Real.exp 1) ^ 4 := by
    have h1 : (3 : ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ hpi (by norm_num) (by omega)
    have h2 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he (by norm_num) (by omega)
    have h3 : (3 : ℝ) ^ 3 * (2.7 : ℝ) ^ 4 < Real.pi ^ 3 * (Real.exp 1) ^ 4 :=
      mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    linarith [show (900 : ℝ) < (3 : ℝ) ^ 3 * (2.7 : ℝ) ^ 4 by norm_num]
  have hsq : (5 * Real.sqrt Real.pi * ((Real.pi * Real.exp 1)⁻¹) ^ 2) ^ 2 <
      (|((6⁻¹ : ℚ) : ℝ)|) ^ 2 := by
    have hLHS : (5 * Real.sqrt Real.pi * ((Real.pi * Real.exp 1)⁻¹) ^ 2) ^ 2 =
        25 * Real.pi / (Real.pi ^ 4 * (Real.exp 1) ^ 4) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hpi_pos), ← pow_mul, inv_pow, mul_pow,
        div_eq_mul_inv]
      ring
    have hRHS : (|((6⁻¹ : ℚ) : ℝ)|) ^ 2 = 1 / 36 := by norm_num
    rw [hLHS, hRHS, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hrew : Real.pi ^ 4 * (Real.exp 1) ^ 4 = (Real.pi ^ 3 * (Real.exp 1) ^ 4) * Real.pi := by
      ring
    rw [hrew]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) hsq

/-- **Counterexample to Appendix C Eqs. (38)–(39) Redundant Sign Factor (`main.tex:573-578`)**:
In Eqs. (38)–(39) of `main.tex`, the explicit factor `(-1)^(n - 1)` is redundant alongside `B_{2n}`
(since `B_2 = 1/6 > 0` and `B_4 = -1/30 < 0` already carry sign `(-1)^(n - 1)`). With the extra
factor, the `d = 2` truncation evaluates at `x = 1` to `4 / 3 > 1 > Real.tanh 1`, violating the
claimed error bound on `[-1, 1]`. -/
theorem appendix_c_tanh_sign_counterexample :
    let literal_P'₂ : ℝ → ℝ := fun x ↦
      ∑ m ∈ Finset.range 2,
        (-1 : ℝ) ^ m * ((2 : ℝ) ^ (2 * (m + 1)) * ((2 : ℝ) ^ (2 * (m + 1)) - 1) *
          (bernoulli (2 * (m + 1)) : ℝ) / ((2 * (m + 1)).factorial : ℝ)) * x ^ (2 * m + 1)
    literal_P'₂ 1 = 4 / 3 ∧ Real.tanh 1 < 1 ∧ (1 / 3 : ℝ) < |literal_P'₂ 1 - Real.tanh 1| := by
  intro literal_P'₂
  have hB4 : (bernoulli 4 : ℝ) = -1 / 30 := by
    have h1 := (hasSum_zeta_nat (k := 2) (by decide)).unique hasSum_zeta_four
    have hpi4 : Real.pi ^ 4 ≠ 0 := by positivity
    have h4f : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    norm_num [h4f] at h1
    have h2 : (bernoulli 4 : ℝ) * Real.pi ^ 4 = (-1 / 30 : ℝ) * Real.pi ^ 4 := by linarith
    exact mul_right_cancel₀ hpi4 h2
  have hlit : literal_P'₂ 1 = 4 / 3 := by
    simp only [literal_P'₂, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hB4]
    norm_num [Nat.factorial, bernoulli_two]
  have ht1 : Real.tanh 1 < 1 := Real.tanh_lt_one 1
  refine ⟨hlit, ht1, ?_⟩
  rw [hlit, abs_of_pos (by linarith)]
  linarith

/-- **Appendix C Explicit Truncation Error Bound (`main.tex:597-603`)**:
For every `d : ℕ` and every `x ∈ [-1, 1]`, the corrected Taylor polynomial `tanhTaylorPoly d`
satisfies the exact Appendix C error bound
`|(tanhTaylorPoly d).eval x - Real.tanh x| ≤ (5 * √π / (1 - 2 / π)) * (2 / π)^(d + 1)`. -/
theorem appendix_c_tanh_approx_bound (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(tanhTaylorPoly d).eval x - Real.tanh x| ≤
      (5 * Real.sqrt Real.pi / (1 - 2 / Real.pi)) * (2 / Real.pi) ^ (d + 1) := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  have hx_lt : |x| < Real.pi / 2 := lt_of_le_of_lt hx_abs (by linarith)
  have hser := hasSum_tanh_taylor hx_lt
  have htail : HasSum (fun k : ℕ ↦ tanhTaylorCoeff (k + d) * x ^ (2 * (k + d) + 1))
      (Real.tanh x - (tanhTaylorPoly d).eval x) := by
    rw [eval_tanhTaylorPoly]
    exact (hasSum_nat_add_iff' d).mpr hser
  have hr_pos : 0 < 2 / Real.pi := by positivity
  have hr_lt : 2 / Real.pi < 1 := (div_lt_one hpi_pos).mpr (by linarith)
  have hr2_lt : (2 / Real.pi) ^ 2 < 1 := by nlinarith
  have hgeom : HasSum (fun k : ℕ ↦ (Real.pi ^ 2 / 3) * (2 / Real.pi) ^ (2 * (k + d + 1)))
      ((Real.pi ^ 2 / 3) * (2 / Real.pi) ^ (2 * (d + 1)) * (1 - (2 / Real.pi) ^ 2)⁻¹) := by
    have h := (hasSum_geometric_of_lt_one (sq_nonneg _) hr2_lt).mul_left
      ((Real.pi ^ 2 / 3) * (2 / Real.pi) ^ (2 * (d + 1)))
    refine h.congr_fun fun k ↦ ?_
    rw [← pow_mul, show 2 * (k + d + 1) = 2 * (d + 1) + 2 * k by omega, pow_add]
    ring
  have hbound_k : ∀ k : ℕ, ‖tanhTaylorCoeff (k + d) * x ^ (2 * (k + d) + 1)‖ ≤
      (Real.pi ^ 2 / 3) * (2 / Real.pi) ^ (2 * (k + d + 1)) := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hxp : |x| ^ (2 * (k + d) + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hx_abs
    calc |tanhTaylorCoeff (k + d)| * |x| ^ (2 * (k + d) + 1)
        ≤ |tanhTaylorCoeff (k + d)| * 1 := by gcongr
      _ = |tanhTaylorCoeff (k + d)| := mul_one _
      _ ≤ (Real.pi ^ 2 / 3) * (2 / Real.pi) ^ (2 * (k + d + 1)) := abs_tanhTaylorCoeff_le (k + d)
  have herr_le : |(tanhTaylorPoly d).eval x - Real.tanh x| ≤
      (Real.pi ^ 2 / 3) * (2 / Real.pi) ^ (2 * (d + 1)) * (1 - (2 / Real.pi) ^ 2)⁻¹ := by
    rw [abs_sub_comm, ← Real.norm_eq_abs, ← htail.tsum_eq]
    have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_k hgeom.summable
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((Summable.tsum_le_tsum hbound_k hnorm_sum hgeom.summable).trans (le_of_eq hgeom.tsum_eq))
  have hpow_le : (2 / Real.pi) ^ (2 * (d + 1)) ≤ (2 / Real.pi) * (2 / Real.pi) ^ (d + 1) := by
    rw [show 2 * (d + 1) = (d + 1) + (d + 1) by omega, pow_add, mul_comm]
    have hd1 : (2 / Real.pi) ^ (d + 1) ≤ (2 / Real.pi) ^ 1 :=
      pow_le_pow_of_le_one (le_of_lt hr_pos) (le_of_lt hr_lt) (by omega)
    rw [pow_one] at hd1
    exact mul_le_mul_of_nonneg_right hd1 (by positivity)
  have h1sub_pos : 0 < 1 - 2 / Real.pi := by linarith
  have h1add_pos : 0 < 1 + 2 / Real.pi := by positivity
  have hfac_den : 1 - (2 / Real.pi) ^ 2 = (1 - 2 / Real.pi) * (1 + 2 / Real.pi) := by ring
  have hconst_le : (Real.pi ^ 2 / 3) * (2 / Real.pi) * (1 - (2 / Real.pi) ^ 2)⁻¹ ≤
      5 * Real.sqrt Real.pi / (1 - 2 / Real.pi) := by
    rw [hfac_den, mul_inv, div_eq_mul_inv]
    have h1 : (Real.pi ^ 2 / 3) * (2 / Real.pi) * (1 + 2 / Real.pi)⁻¹ ≤ 5 * Real.sqrt Real.pi := by
      have hsimp : (Real.pi ^ 2 / 3) * (2 / Real.pi) = 2 * Real.pi / 3 := by
        field_simp [ne_of_gt hpi_pos]
      rw [hsimp, mul_inv_le_iff₀ h1add_pos]
      have hsqrt_ge1 : 1 ≤ Real.sqrt Real.pi := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
      nlinarith
    calc (Real.pi ^ 2 / 3) * (2 / Real.pi) * ((1 - 2 / Real.pi)⁻¹ * (1 + 2 / Real.pi)⁻¹)
        = ((Real.pi ^ 2 / 3) * (2 / Real.pi) * (1 + 2 / Real.pi)⁻¹) * (1 - 2 / Real.pi)⁻¹ := by
          ring
      _ ≤ (5 * Real.sqrt Real.pi) * (1 - 2 / Real.pi)⁻¹ := by gcongr
  calc |(tanhTaylorPoly d).eval x - Real.tanh x|
      ≤ (Real.pi ^ 2 / 3) * (2 / Real.pi) ^ (2 * (d + 1)) * (1 - (2 / Real.pi) ^ 2)⁻¹ := herr_le
    _ ≤ (Real.pi ^ 2 / 3) * ((2 / Real.pi) * (2 / Real.pi) ^ (d + 1)) *
          (1 - (2 / Real.pi) ^ 2)⁻¹ := by
        have hinv_nn : 0 ≤ (1 - (2 / Real.pi) ^ 2)⁻¹ := by
          rw [hfac_den]; positivity
        have h1 := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ Real.pi ^ 2 / 3)
        exact mul_le_mul_of_nonneg_right h1 hinv_nn
    _ = ((Real.pi ^ 2 / 3) * (2 / Real.pi) * (1 - (2 / Real.pi) ^ 2)⁻¹) *
          (2 / Real.pi) ^ (d + 1) := by ring
    _ ≤ (5 * Real.sqrt Real.pi / (1 - 2 / Real.pi)) * (2 / Real.pi) ^ (d + 1) := by gcongr

/-- **Appendix C Main Theorem (`\label{app.appro.tanh}`, `main.tex:568-605`)**:
For every target accuracy `ε > 0`, `Real.tanh` is uniformly approximated on `[-1, 1]` to error
`≤ ε` by a polynomial `P'_d` of degree `≤ 2 * d` with
`d = ⌈log(5 √π / ((1 - 2 / π) ε)) / log(π / 2)⌉ = O(log(1 / ε))`. -/
theorem appendix_c_tanh_approx {ε : ℝ} (hε : 0 < ε) :
    let C_tanh : ℝ := 5 * Real.sqrt Real.pi / (1 - 2 / Real.pi)
    let d : ℕ := Nat.ceil (Real.log (C_tanh / ε) / Real.log (Real.pi / 2))
    (tanhTaylorPoly d).natDegree ≤ 2 * d ∧
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(tanhTaylorPoly d).eval x - Real.tanh x| ≤ ε := by
  intro C_tanh d
  refine ⟨natDegree_tanhTaylorPoly_le d, fun x hx ↦ ?_⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1sub : 0 < 1 - 2 / Real.pi := by
    have : 2 / Real.pi < 1 := (div_lt_one hpi_pos).mpr (by linarith)
    linarith
  have hC_pos : 0 < C_tanh := by positivity
  have hlog_pos : 0 < Real.log (Real.pi / 2) := Real.log_pos (by linarith)
  have hd_ge : Real.log (C_tanh / ε) / Real.log (Real.pi / 2) ≤ (d : ℝ) := Nat.le_ceil _
  have hlog_le : Real.log (C_tanh / ε) ≤ (d + 1 : ℝ) * Real.log (Real.pi / 2) := by
    have h1 := (div_le_iff₀ hlog_pos).mp hd_ge
    nlinarith
  have hexp_le : C_tanh / ε ≤ (Real.pi / 2) ^ (d + 1) := by
    rw [← Real.exp_log (div_pos hC_pos hε),
      show (Real.pi / 2) ^ (d + 1) = Real.exp (((d + 1 : ℕ) : ℝ) * Real.log (Real.pi / 2)) by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hbound : C_tanh * (2 / Real.pi) ^ (d + 1) ≤ ε := by
    have hinv : (2 / Real.pi) ^ (d + 1) = ((Real.pi / 2) ^ (d + 1))⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv, mul_inv_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ hε).mp hexp_le
    linarith
  exact (appendix_c_tanh_approx_bound d hx).trans hbound

/-! ### Appendix D: Generalization to Multi-Layer QNNs (`\label{app.nn.multi}`) -/

/-- **Appendix D Two-Layer Linear Propagation & Layer-2 BCA Eigenvalues
(Eq. `\label{eq.nn.two}` & `main.tex:615-627`)**:
Given a `(5 + (2 * n + 1))`-qubit unitary `A₁` whose `|0^5⟩`-ancilla part prepares
`c • ∑_{k < N₁} a_k |0^5⟩ |k⟩_ad |0^{n+1}⟩_{da,B}` (in particular, `c = (8 √N₁)⁻¹` and
`a_k = F(∑_j v^(1)_{k,j} ψ_j)` from `exists_ntca_prep_circuit`), applying
`I_5 ⊗ V^(2) ⊗ I_{n+1}` (`place (ntcaAdEmb n) V2`) yields `A₁_tilde := place (ntcaAdEmb n) V2 * A₁`
whose amplitude on `|0^5⟩ |l⟩_ad |0^{n+1}⟩_{da,B}` equals exact
`c * ∑_{k < N₁} v^(2)_{l,k} a_k` for every `l < N₂`. Moreover, invoking `theorem_bca` on `A₁_tilde`
block-encodes the diagonal operator whose eigenvalues on `|0^5⟩ |l⟩_ad |0^{n+1}⟩_{da,B}` are the
exact real and imaginary parts of `c * ∑_{k < N₁} v^(2)_{l,k} a_k`. -/
theorem appendix_d_two_layer_linear_step {n N₁ N₂ : ℕ} (hN₁ : N₁ ≤ 2 ^ n) (hN₂ : N₂ ≤ 2 ^ n)
    (A₁ : Gate (5 + (2 * n + 1))) (V2 : Gate n) (c : ℂ) (a : Fin N₁ → ℂ)
    (hA₁ : ancZeroPart 5 (2 * n + 1) (preparedState A₁) =
      c • ∑ k : Fin N₁, a k •
        ket (zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₁ k) (zeroBits n) false))) :
    let A₁_tilde : Gate (5 + (2 * n + 1)) := place (ntcaAdEmb n) V2 * A₁
    let layer2Amp : Fin N₂ → ℂ := fun l ↦
      c * ∑ k : Fin N₁,
        (V2 : Matrix _ _ ℂ) (natToBitsEmb hN₂ l) (natToBitsEmb hN₁ k) * a k
    (∀ l : Fin N₂,
      (preparedState A₁_tilde).ofLp
        (zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₂ l) (zeroBits n) false)) =
      layer2Amp l) ∧
    (∃ (G_re G_im : Gate (1 + (2 * (5 + (2 * n + 1)) + 1)))
      (H_re H_im : Matrix (Fin (2 * (5 + (2 * n + 1)) + 1) → Bool)
        (Fin (2 * (5 + (2 * n + 1)) + 1) → Bool) ℂ),
      IsBlockEncoding 1 1 0 G_re H_re ∧
      IsBlockEncoding 1 1 0 G_im H_im ∧
      (∀ l : Fin N₂,
        let z := zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₂ l) (zeroBits n) false)
        H_re *ᵥ (bcaPsiState (5 + (2 * n + 1)) A₁_tilde false z).ofLp =
          ((layer2Amp l).re : ℂ) • (bcaPsiState (5 + (2 * n + 1)) A₁_tilde false z).ofLp ∧
        H_im *ᵥ (bcaPsiState (5 + (2 * n + 1)) A₁_tilde true z).ofLp =
          ((layer2Amp l).im : ℂ) • (bcaPsiState (5 + (2 * n + 1)) A₁_tilde true z).ofLp)) := by
  intro A₁_tilde layer2Amp
  have hamp : ∀ l : Fin N₂,
      (preparedState A₁_tilde).ofLp
        (zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₂ l) (zeroBits n) false)) =
      layer2Amp l := fun l ↦ by
    let wl := zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₂ l) (zeroBits n) false)
    have hV2_entry : ∀ w : Fin (5 + (2 * n + 1)) → Bool,
        (place (ntcaAdEmb n) V2 : Matrix _ _ ℂ) wl w =
          if ∃ r : Fin n → Bool, w = zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false)
          then (V2 : Matrix _ _ ℂ) (natToBitsEmb hN₂ l) (w ∘ ntcaAdEmb n)
          else 0 := fun w ↦ by
      rw [place_apply]
      have hwl_comp : wl ∘ ntcaAdEmb n = natToBitsEmb hN₂ l := by
        ext i; simp [wl]
      rw [hwl_comp]
      have hoff_iff : (∀ j : Fin (5 + (2 * n + 1)), (¬∃ i, ntcaAdEmb n i = j) → wl j = w j) ↔
          ∃ r : Fin n → Bool, w = zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false) := by
        constructor
        · intro hoff
          refine ⟨w ∘ ntcaAdEmb n, funext fun j ↦ ?_⟩
          by_cases hj : ∃ i, ntcaAdEmb n i = j
          · obtain ⟨i, rfl⟩ := hj; simp
          · rw [← hoff j hj]
            have h1 : j.1 < 5 ∨ 5 + n ≤ j.1 := by
              by_contra h; push Not at h
              exact hj ⟨⟨j.1 - 5, by omega⟩, Fin.ext (by simp; omega)⟩
            rcases h1 with hlt | hge
            · have hjeq : j = Fin.castAdd (2 * n + 1) ⟨j.1, hlt⟩ := Fin.ext rfl
              rw [hjeq]; dsimp only [wl]
              rw [zeroAncEmbed_castAdd, zeroAncEmbed_castAdd]
            · by_cases hda : j.1 < 5 + 2 * n
              · have hjeq : j = Fin.natAdd 5 (daWire n ⟨j.1 - (5 + n), by omega⟩) :=
                  Fin.ext (by simp; omega)
                rw [hjeq]; simp [wl]
              · have hjeq : j = Fin.natAdd 5 (bWire n) := Fin.ext (by simp; omega)
                rw [hjeq]; simp [wl]
        · rintro ⟨r, rfl⟩ j hj
          have h1 : j.1 < 5 ∨ 5 + n ≤ j.1 := by
            by_contra h; push Not at h
            exact hj ⟨⟨j.1 - 5, by omega⟩, Fin.ext (by simp; omega)⟩
          rcases h1 with hlt | hge
          · have hjeq : j = Fin.castAdd (2 * n + 1) ⟨j.1, hlt⟩ := Fin.ext rfl
            rw [hjeq]; dsimp only [wl]
            rw [zeroAncEmbed_castAdd, zeroAncEmbed_castAdd]
          · by_cases hda : j.1 < 5 + 2 * n
            · have hjeq : j = Fin.natAdd 5 (daWire n ⟨j.1 - (5 + n), by omega⟩) :=
                Fin.ext (by simp; omega)
              rw [hjeq]; simp [wl]
            · have hjeq : j = Fin.natAdd 5 (bWire n) := Fin.ext (by simp; omega)
              rw [hjeq]; simp [wl]
      by_cases hex : ∃ r : Fin n → Bool,
          w = zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false)
      · simp only [eq_true (hoff_iff.mpr hex), hex, ↓reduceIte]
      · simp only [eq_false (hoff_iff.not.mpr hex), hex, ↓reduceIte]
    have hA₁_val : ∀ r : Fin n → Bool,
        (preparedState A₁).ofLp (zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false)) =
          if hex : ∃ k : Fin N₁, natToBitsEmb hN₁ k = r then c * a hex.choose else 0 := fun r ↦ by
      let wr := zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false)
      have h0 := congrFun (congrArg WithLp.ofLp hA₁) wr
      simp only [ancZeroPart_apply, wr, splitBitsEquiv_zeroAncEmbed, ↓reduceIte, PiLp.smul_apply,
        WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, ket_apply] at h0
      rw [h0]
      by_cases hex : ∃ k : Fin N₁, natToBitsEmb hN₁ k = r
      · simp only [hex, ↓reduceDIte]
        have hk_eq : natToBitsEmb hN₁ hex.choose = r := hex.choose_spec
        rw [Finset.sum_eq_single hex.choose (fun k' _ hne ↦ by
          have hne2 : zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false) ≠
              zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₁ k') (zeroBits n) false) := by
            intro h; apply hne
            have h1 := congrArg
              (fun u ↦ (bcaBitsEquiv n (splitBitsEquiv 5 (2 * n + 1) u).2).1) h
            simp only [splitBitsEquiv_zeroAncEmbed, bcaBitsEquiv_bcaBits] at h1
            exact (natToBitsEmb hN₁).injective (h1.symm.trans hk_eq.symm)
          simp [hne2]) (by simp)]
        simp [hk_eq]
      · simp only [hex, ↓reduceDIte]
        rw [Finset.sum_eq_zero fun k _ ↦ by
          have hne2 : zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false) ≠
              zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₁ k) (zeroBits n) false) := by
            intro h; apply hex; refine ⟨k, ?_⟩
            have h1 := congrArg
              (fun u ↦ (bcaBitsEquiv n (splitBitsEquiv 5 (2 * n + 1) u).2).1) h
            simp only [splitBitsEquiv_zeroAncEmbed, bcaBitsEquiv_bcaBits] at h1
            exact h1.symm
          simp [hne2], mul_zero]
    rw [preparedState_eq, unitaryEquiv_mul, ← preparedState_eq]
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    change ∑ w : Fin (5 + (2 * n + 1)) → Bool,
        (place (ntcaAdEmb n) V2 : Matrix _ _ ℂ) wl w * (preparedState A₁).ofLp w = layer2Amp l
    simp_rw [hV2_entry]
    let emb : Fin N₁ ↪ (Fin (5 + (2 * n + 1)) → Bool) :=
      { toFun := fun k ↦ zeroAncEmbed 5 (2 * n + 1)
          (bcaBits n (natToBitsEmb hN₁ k) (zeroBits n) false)
        inj' := fun k₁ k₂ h ↦ by
          have h1 := congrArg (fun u ↦ (bcaBitsEquiv n (splitBitsEquiv 5 (2 * n + 1) u).2).1) h
          simp only [splitBitsEquiv_zeroAncEmbed, bcaBitsEquiv_bcaBits] at h1
          exact (natToBitsEmb hN₁).injective h1 }
    have hsum_restrict : ∑ w : Fin (5 + (2 * n + 1)) → Bool,
        (if ∃ r : Fin n → Bool, w = zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false)
          then (V2 : Matrix _ _ ℂ) (natToBitsEmb hN₂ l) (w ∘ ntcaAdEmb n) else 0) *
          (preparedState A₁).ofLp w =
        ∑ k : Fin N₁,
          (V2 : Matrix _ _ ℂ) (natToBitsEmb hN₂ l) (natToBitsEmb hN₁ k) * (c * a k) := by
      have hsupp : ∀ w ∈ (Finset.univ : Finset (Fin (5 + (2 * n + 1)) → Bool)),
          w ∉ Finset.univ.map emb →
          (if ∃ r : Fin n → Bool, w = zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false)
            then (V2 : Matrix _ _ ℂ) (natToBitsEmb hN₂ l) (w ∘ ntcaAdEmb n) else 0) *
            (preparedState A₁).ofLp w = 0 := fun w _ hnot ↦ by
        by_cases hex : ∃ r : Fin n → Bool,
            w = zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false)
        · obtain ⟨r, rfl⟩ := hex
          rw [hA₁_val r]
          have hnotk : ¬∃ k : Fin N₁, natToBitsEmb hN₁ k = r := by
            rintro ⟨k, rfl⟩
            exact hnot (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)
          simp only [hnotk, ↓reduceDIte, mul_zero]
        · simp only [hex, ↓reduceIte, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) hsupp, Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexr : ∃ r : Fin n → Bool,
          emb k = zeroAncEmbed 5 (2 * n + 1) (bcaBits n r (zeroBits n) false) :=
        ⟨natToBitsEmb hN₁ k, rfl⟩
      have hcomp : emb k ∘ ntcaAdEmb n = natToBitsEmb hN₁ k := by
        ext i
        change zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₁ k) (zeroBits n) false)
          (ntcaAdEmb n i) = natToBitsEmb hN₁ k i
        simp
      simp only [hexr, ↓reduceIte, hcomp]
      rw [show emb k = zeroAncEmbed 5 (2 * n + 1)
        (bcaBits n (natToBitsEmb hN₁ k) (zeroBits n) false) from rfl, hA₁_val]
      have hexk : ∃ k' : Fin N₁, natToBitsEmb hN₁ k' = natToBitsEmb hN₁ k := ⟨k, rfl⟩
      simp only [hexk, ↓reduceDIte]
      have hch : hexk.choose = k := (natToBitsEmb hN₁).injective hexk.choose_spec
      rw [hch]
    rw [hsum_restrict]; dsimp only [layer2Amp]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨hamp, ?_⟩
  obtain ⟨G_re, G_im, H_re, H_im, _, _, _, _, hbe_re, hbe_im, hev_re, hev_im, _⟩ :=
    theorem_bca (5 + (2 * n + 1)) A₁_tilde
  refine ⟨G_re, G_im, H_re, H_im, hbe_re, hbe_im, fun l ↦ ?_⟩
  constructor
  · simpa only [hamp l] using hev_re
      (zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₂ l) (zeroBits n) false))
  · simpa only [hamp l] using hev_im
      (zeroAncEmbed 5 (2 * n + 1) (bcaBits n (natToBitsEmb hN₂ l) (zeroBits n) false))

/-- **Appendix D Multi-Layer QNN Query Complexity (`main.tex:440, 640-646`)**:
For an `ℓ`-layer quantum neural network (`ℓ ≥ 1`) with layer widths `N : Fin ℓ → ℕ`, polynomial
activation degree `d ≥ 1`, initial single-layer query bound `Q 0 ≤ C₁ * d`, and layerwise uniform
singular value amplification + NTCA multiplicative recurrence
`Q (j + 1) ≤ (C_step * d * √(N j)) * Q j`:
1. Preparing the `ℓ`-layer QNN output state uses
   `Q (ℓ - 1) ≤ C₁ * C_step ^ (ℓ - 1) * d ^ ℓ * √(∏_{j < ℓ - 1} N_j)` queries to `U_ψ`
   (`Õ(d^ℓ √(N₁ N₂ ⋯ N_{ℓ-1}))`, `main.tex:440, 643`).
2. Reading out all `N_ℓ` output amplitudes to additive error `β > 0` via `C_ae * N_ℓ^(3/2) / β`
   repetitions of amplitude estimation uses
   `≤ (C_ae * C₁ * C_step ^ (ℓ - 1)) * d ^ ℓ * N_ℓ * √(∏_{j < ℓ} N_j) / β` queries to `U_ψ`
   (`Õ(d^ℓ N_ℓ √(N₁ N₂ ⋯ N_ℓ) / β)`, `main.tex:645`). -/
theorem appendix_d_multilayer_query_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (N : Fin ℓ → ℕ)
    {d C₁ C_step C_ae β : ℝ} (hd : 0 ≤ d) (hCs : 0 ≤ C_step) (hCae : 0 ≤ C_ae)
    (hβ : 0 < β) (Q : Fin ℓ → ℝ)
    (hQ0 : Q ⟨0, by omega⟩ ≤ C₁ * d)
    (hQstep : ∀ (j : ℕ) (hj : j + 1 < ℓ),
      Q ⟨j + 1, hj⟩ ≤ C_step * d * Real.sqrt (N ⟨j, by omega⟩ : ℝ) * Q ⟨j, by omega⟩) :
    Q ⟨ℓ - 1, by omega⟩ ≤
      C₁ * C_step ^ (ℓ - 1) * d ^ ℓ *
        Real.sqrt (∏ j : Fin (ℓ - 1), (N ⟨j.1, by omega⟩ : ℝ)) ∧
    (C_ae * ((N ⟨ℓ - 1, by omega⟩ : ℝ) * Real.sqrt (N ⟨ℓ - 1, by omega⟩ : ℝ)) / β) *
        Q ⟨ℓ - 1, by omega⟩ ≤
      (C_ae * C₁ * C_step ^ (ℓ - 1)) * d ^ ℓ * (N ⟨ℓ - 1, by omega⟩ : ℝ) *
        Real.sqrt (∏ j : Fin ℓ, (N j : ℝ)) / β := by
  have hind : ∀ (k : ℕ) (hk : k < ℓ),
      Q ⟨k, hk⟩ ≤ C₁ * C_step ^ k * d ^ (k + 1) *
        Real.sqrt (∏ j : Fin k, (N ⟨j.1, by omega⟩ : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simpa using hQ0
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hstep := hQstep k hk
      have hprod_succ : (∏ j : Fin (k + 1), (N ⟨j.1, by omega⟩ : ℝ)) =
          (∏ j : Fin k, (N ⟨j.1, by omega⟩ : ℝ)) * (N ⟨k, by omega⟩ : ℝ) := by
        rw [Fin.prod_univ_castSucc]; rfl
      have hprod_nn : 0 ≤ ∏ j : Fin k, (N ⟨j.1, by omega⟩ : ℝ) :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hsqrt_succ : Real.sqrt (∏ j : Fin (k + 1), (N ⟨j.1, by omega⟩ : ℝ)) =
          Real.sqrt (∏ j : Fin k, (N ⟨j.1, by omega⟩ : ℝ)) * Real.sqrt (N ⟨k, by omega⟩ : ℝ) := by
        rw [hprod_succ, Real.sqrt_mul hprod_nn]
      calc Q ⟨k + 1, hk⟩
          ≤ C_step * d * Real.sqrt (N ⟨k, by omega⟩ : ℝ) * Q ⟨k, by omega⟩ := hstep
        _ ≤ C_step * d * Real.sqrt (N ⟨k, by omega⟩ : ℝ) *
              (C₁ * C_step ^ k * d ^ (k + 1) *
                Real.sqrt (∏ j : Fin k, (N ⟨j.1, by omega⟩ : ℝ))) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = C₁ * C_step ^ (k + 1) * d ^ (k + 1 + 1) *
              Real.sqrt (∏ j : Fin (k + 1), (N ⟨j.1, by omega⟩ : ℝ)) := by
            rw [hsqrt_succ, pow_succ, pow_succ]; ring
  have hmain : Q ⟨ℓ - 1, by omega⟩ ≤
      C₁ * C_step ^ (ℓ - 1) * d ^ ℓ *
        Real.sqrt (∏ j : Fin (ℓ - 1), (N ⟨j.1, by omega⟩ : ℝ)) := by
    simpa only [show ℓ - 1 + 1 = ℓ by omega] using hind (ℓ - 1) (by omega)
  refine ⟨hmain, ?_⟩
  have hprod_all : (∏ j : Fin ℓ, (N j : ℝ)) =
      (∏ j : Fin (ℓ - 1), (N ⟨j.1, by omega⟩ : ℝ)) * (N ⟨ℓ - 1, by omega⟩ : ℝ) := by
    have hsplit : ℓ = (ℓ - 1) + 1 := by omega
    let e : Fin ((ℓ - 1) + 1) ≃ Fin ℓ := finCongr hsplit.symm
    rw [← e.prod_comp, Fin.prod_univ_castSucc]
    rfl
  have hprod_nn : 0 ≤ ∏ j : Fin (ℓ - 1), (N ⟨j.1, by omega⟩ : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hsqrt_all : Real.sqrt (∏ j : Fin ℓ, (N j : ℝ)) =
      Real.sqrt (∏ j : Fin (ℓ - 1), (N ⟨j.1, by omega⟩ : ℝ)) *
        Real.sqrt (N ⟨ℓ - 1, by omega⟩ : ℝ) := by
    rw [hprod_all, Real.sqrt_mul hprod_nn]
  calc (C_ae * ((N ⟨ℓ - 1, by omega⟩ : ℝ) * Real.sqrt (N ⟨ℓ - 1, by omega⟩ : ℝ)) / β) *
        Q ⟨ℓ - 1, by omega⟩
      ≤ (C_ae * ((N ⟨ℓ - 1, by omega⟩ : ℝ) * Real.sqrt (N ⟨ℓ - 1, by omega⟩ : ℝ)) / β) *
          (C₁ * C_step ^ (ℓ - 1) * d ^ ℓ *
            Real.sqrt (∏ j : Fin (ℓ - 1), (N ⟨j.1, by omega⟩ : ℝ))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (C_ae * C₁ * C_step ^ (ℓ - 1)) * d ^ ℓ * (N ⟨ℓ - 1, by omega⟩ : ℝ) *
          Real.sqrt (∏ j : Fin ℓ, (N j : ℝ)) / β := by
        rw [hsqrt_all]; ring

end Papers.arxiv_2107_10764
