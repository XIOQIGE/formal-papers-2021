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

public import Papers.arxiv_2107_10764.NTCACircuit
public import Papers.arxiv_2107_10764.NTCACircuitReal
public import Papers.arxiv_2107_10764.AmplitudeAmplification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Transformation of Complex Amplitudes (Theorem 5 & Appendix B)

This module formalizes **Appendix B (`\label{app.err.any}`, `main.tex:543-565`)**, **Theorem 5
(`\label{NTCAalg}`, `main.tex:246-251`)**, its partial (`Eq. \label{eq:partial_NTCA}`,
`main.tex:336-349`) and real `3`-ancilla (`Eq. \label{eq:real-ntca}`, `main.tex:351-357`)
variants wired directly to Definition 1 (`IsNTCAApprox`, `IsNTCAOutputState` in `Defs.lean`), the
counterexample to the literal scaling claim on `main.tex:259`
(`theorem_ntca_scale_counterexample`), and an unconditional non-degenerate joint-hypothesis witness
(`ntca_nonvacuity_witness`).

## Main definitions

* `Papers.«arxiv-2107.10764».IsNTCAPostSelectedState`: post-selected `(g + (2 * n + 1))`-qubit
  output state carrying a Definition 1 `IsNTCAOutputState` in its `|0^g⟩`-ancilla subspace on `ad`
  with uncomputed `|0^{n+1}⟩_{da,B}`.

## Main results

* `Papers.«arxiv-2107.10764».appendix_b_error_analysis`: Appendix B triangle-inequality error
  bound (`main.tex:543-565`).
* `Papers.«arxiv-2107.10764».theorem_ntca`: **Theorem 4 (`\label{NTCAalg}`, `main.tex:246-251`)**
  with both fixed-round amplified circuit (`successProb ≥ 1/2`) and unknown-`a` BHMT00 expected
  `ctrl-U`/`ctrl-U†` and 1- and 2-qubit gate bounds.
* `Papers.«arxiv-2107.10764».theorem_ntca_small_eps`: corollary for `ε ≤ 4 N γ` recovering the
  exact `O(d γ √(N / ∑|P' + Q'|^2))` scaling in `γ`.
* `Papers.«arxiv-2107.10764».theorem_real_ntca`: `3`-ancilla real-valued NTCA
  (`Eq. \label{eq:real-ntca}`).
* `Papers.«arxiv-2107.10764».theorem_ntca_scale_counterexample`: counterexample to
  `|P'(x)/(4 γ)| ≤ 1/4` (`main.tex:259`).
* `Papers.«arxiv-2107.10764».ntca_nonvacuity_witness`: concrete non-degenerate `N = 2` complex
  joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset Polynomial

/-! ### Post-Selected NTCA Output Specification and Appendix B (`\label{app.err.any}`) -/

/-- Lift an `n`-qubit state `φ` onto the address register `ad` with `da` and `B` uncomputed to
`|0^{n+1}⟩` inside the `(2 * n + 1)`-qubit BCA register. -/
noncomputable def bcaAdRegisterState (n : ℕ) (φ : Qubits n) : Qubits (2 * n + 1) :=
  ∑ x : Fin n → Bool, φ.ofLp x • ket (bcaBits n x (zeroBits n) false)

/-- Unfolding identity for `bcaAdRegisterState`. -/
theorem bcaAdRegisterState_eq (n : ℕ) (φ : Qubits n) :
    bcaAdRegisterState n φ =
      ∑ x : Fin n → Bool, φ.ofLp x • ket (bcaBits n x (zeroBits n) false) := by
  rfl

private theorem bcaAdRegisterState_sum_ket {n N : ℕ} (hN : N ≤ 2 ^ n) (s : ℂ) (b : Fin N → ℂ) :
    bcaAdRegisterState n (s • ∑ j : Fin N, b j • ket (natToBitsEmb hN j)) =
      s • ∑ j : Fin N, b j • ket (bcaBits n (natToBitsEmb hN j) (zeroBits n) false) := by
  ext z
  simp only [bcaAdRegisterState, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    ket_apply, Finset.mul_sum]
  by_cases hdb : (bcaBitsEquiv n z).2 = (zeroBits n, false)
  · have hz_eq : z = bcaBits n (bcaBitsEquiv n z).1 (zeroBits n) false := by
      apply (bcaBitsEquiv n).injective
      rw [bcaBitsEquiv_bcaBits]
      exact Prod.ext rfl hdb
    rw [Finset.sum_eq_single (bcaBitsEquiv n z).1
      (fun x _ hx ↦ by
        have hne : z ≠ bcaBits n x (zeroBits n) false := fun h ↦ hx (by
          have := congrArg (fun u ↦ (bcaBitsEquiv n u).1) h
          simpa [bcaBitsEquiv_bcaBits] using this.symm)
        simp [hne]) (by simp)]
    simp only [eq_true hz_eq, ↓reduceIte, mul_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq_iff : (bcaBitsEquiv n z).1 = natToBitsEmb hN j ↔
        z = bcaBits n (natToBitsEmb hN j) (zeroBits n) false :=
      ⟨fun h ↦ by rw [hz_eq, h], fun h ↦ by
        have := congrArg (fun u ↦ (bcaBitsEquiv n u).1) h
        simpa [bcaBitsEquiv_bcaBits] using this⟩
    simp only [heq_iff]
  · have hzeroL : ∀ x : Fin n → Bool, z ≠ bcaBits n x (zeroBits n) false := fun x h ↦ hdb (by
      rw [h, bcaBitsEquiv_bcaBits])
    simp [hzeroL]

/-- Post-selected `(g + (2 * n + 1))`-qubit output specification wired directly to Definition 1
(`IsNTCAOutputState` in `Defs.lean`): conditioning on `|0^g⟩` succeeds with positive amplitude
`c_good > 0` and prepares the exact normalized Definition 1 NTCA state `ψ_out : Qubits n` on the
`ad` register with `da, B` uncomputed to `|0^{n+1}⟩`. -/
def IsNTCAPostSelectedState {g n N : ℕ} (hN : N ≤ 2 ^ n) (P Q : ℝ → ℂ) (ε : ℝ)
    (U : Gate n) (ψ : Qubits (g + (2 * n + 1))) : Prop :=
  ∃ (ψ_out : Qubits n) (c_good : ℝ),
    IsNTCAOutputState hN P Q ε (fun j ↦ (preparedState U).ofLp (natToBitsEmb hN j)) ψ_out ∧
    0 < c_good ∧
    ancZeroPart g (2 * n + 1) ψ =
      (c_good : ℂ) • zeroAncState g (2 * n + 1) (bcaAdRegisterState n ψ_out)

/-- Characterization of `IsNTCAPostSelectedState`. -/
theorem isNTCAPostSelectedState_iff {g n N : ℕ} {hN : N ≤ 2 ^ n} {P Q : ℝ → ℂ} {ε : ℝ}
    {U : Gate n} {ψ : Qubits (g + (2 * n + 1))} :
    IsNTCAPostSelectedState hN P Q ε U ψ ↔
      ∃ (ψ_out : Qubits n) (c_good : ℝ),
        IsNTCAOutputState hN P Q ε (fun j ↦ (preparedState U).ofLp (natToBitsEmb hN j)) ψ_out ∧
        0 < c_good ∧
        ancZeroPart g (2 * n + 1) ψ =
          (c_good : ℂ) • zeroAncState g (2 * n + 1) (bcaAdRegisterState n ψ_out) := by
  exact Iff.rfl

/-- **Appendix B (`\label{app.err.any}`, `main.tex:543-565`)**:
Triangle-inequality error propagation from polynomial approximation error `ε / (4 N)` and QSVT
eigenvalue error `ε / (16 γ N)` to the Definition 1 bound `ε / N`. -/
theorem appendix_b_error_analysis {N : ℕ} {γ ε : ℝ} (hγ : 0 < γ)
    {P Q P' Q' P'' Q'' : ℝ → ℂ} {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1)
    (hP_poly : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖P' t - P t‖ ≤ ε / (4 * (N : ℝ)))
    (hQ_poly : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖Q' t - Q t‖ ≤ ε / (4 * (N : ℝ)))
    (hP_qsvt : ‖P' x / (4 * (γ : ℂ)) - P'' x‖ ≤ ε / (16 * γ * (N : ℝ)))
    (hQ_qsvt : ‖Q' y / (4 * (γ : ℂ)) - Q'' y‖ ≤ ε / (16 * γ * (N : ℝ))) :
    ‖(4 * (γ : ℂ)) * P'' x + (4 * (γ : ℂ)) * Q'' y - P x - Q y‖ ≤ ε / (N : ℝ) := by
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hγ)
  have hnorm4γ : ‖(4 * (γ : ℂ))‖ = 4 * γ := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hγ)]
  have hP_err : ‖(4 * (γ : ℂ)) * P'' x - P x‖ ≤ ε / (2 * (N : ℝ)) := by
    have hsplit : (4 * (γ : ℂ)) * P'' x - P x =
        (P' x - P x) - (4 * (γ : ℂ)) * (P' x / (4 * (γ : ℂ)) - P'' x) := by
      field_simp [hγC]; ring
    rw [hsplit]
    have htri := norm_sub_le (P' x - P x) ((4 * (γ : ℂ)) * (P' x / (4 * (γ : ℂ)) - P'' x))
    rw [norm_mul, hnorm4γ] at htri
    have hmul : 4 * γ * ‖P' x / (4 * (γ : ℂ)) - P'' x‖ ≤ ε / (4 * (N : ℝ)) := by
      calc 4 * γ * ‖P' x / (4 * (γ : ℂ)) - P'' x‖
          ≤ 4 * γ * (ε / (16 * γ * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hP_qsvt (by positivity)
        _ = ε / (4 * (N : ℝ)) := by field_simp [ne_of_gt hγ]; ring
    have h1 := hP_poly x hx
    calc ‖(P' x - P x) - (4 * (γ : ℂ)) * (P' x / (4 * (γ : ℂ)) - P'' x)‖
        ≤ ε / (4 * (N : ℝ)) + ε / (4 * (N : ℝ)) := by linarith
      _ = ε / (2 * (N : ℝ)) := by ring
  have hQ_err : ‖(4 * (γ : ℂ)) * Q'' y - Q y‖ ≤ ε / (2 * (N : ℝ)) := by
    have hsplit : (4 * (γ : ℂ)) * Q'' y - Q y =
        (Q' y - Q y) - (4 * (γ : ℂ)) * (Q' y / (4 * (γ : ℂ)) - Q'' y) := by
      field_simp [hγC]; ring
    rw [hsplit]
    have htri := norm_sub_le (Q' y - Q y) ((4 * (γ : ℂ)) * (Q' y / (4 * (γ : ℂ)) - Q'' y))
    rw [norm_mul, hnorm4γ] at htri
    have hmul : 4 * γ * ‖Q' y / (4 * (γ : ℂ)) - Q'' y‖ ≤ ε / (4 * (N : ℝ)) := by
      calc 4 * γ * ‖Q' y / (4 * (γ : ℂ)) - Q'' y‖
          ≤ 4 * γ * (ε / (16 * γ * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hQ_qsvt (by positivity)
        _ = ε / (4 * (N : ℝ)) := by field_simp [ne_of_gt hγ]; ring
    have h1 := hQ_poly y hy
    calc ‖(Q' y - Q y) - (4 * (γ : ℂ)) * (Q' y / (4 * (γ : ℂ)) - Q'' y)‖
        ≤ ε / (4 * (N : ℝ)) + ε / (4 * (N : ℝ)) := by linarith
      _ = ε / (2 * (N : ℝ)) := by ring
  have hsum : (4 * (γ : ℂ)) * P'' x + (4 * (γ : ℂ)) * Q'' y - P x - Q y =
      ((4 * (γ : ℂ)) * P'' x - P x) + ((4 * (γ : ℂ)) * Q'' y - Q y) := by ring
  rw [hsum]
  calc ‖((4 * (γ : ℂ)) * P'' x - P x) + ((4 * (γ : ℂ)) * Q'' y - Q y)‖
      ≤ ‖(4 * (γ : ℂ)) * P'' x - P x‖ + ‖(4 * (γ : ℂ)) * Q'' y - Q y‖ := norm_add_le _ _
    _ ≤ ε / (2 * (N : ℝ)) + ε / (2 * (N : ℝ)) := add_le_add hP_err hQ_err
    _ = ε / (N : ℝ) := by ring

/-! ### Theorem 4 (`\label{NTCAalg}`, `main.tex:246-251`) and Generalizations -/

private theorem zeroAncState_sum_ket {g m N : ℕ} (s : ℂ) (b : Fin N → ℂ)
    (f : Fin N → Fin m → Bool) :
    zeroAncState g m (s • ∑ j : Fin N, b j • ket (f j)) =
      s • ∑ j : Fin N, b j • ket (zeroAncEmbed g m (f j)) := by
  ext z
  simp only [zeroAncState_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    ket_apply, Finset.mul_sum]
  by_cases hz : (splitBitsEquiv g m z).1 = zeroBits g
  · simp only [hz, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq_iff : (splitBitsEquiv g m z).2 = f j ↔ z = zeroAncEmbed g m (f j) := by
      constructor
      · intro h; apply (splitBitsEquiv g m).injective
        rw [splitBitsEquiv_zeroAncEmbed]; exact Prod.ext hz h
      · intro h; rw [h, splitBitsEquiv_zeroAncEmbed]
    simp only [heq_iff]
  · simp only [hz, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : z ≠ zeroAncEmbed g m (f j) := fun h ↦ hz (by rw [h, splitBitsEquiv_zeroAncEmbed])
    simp [hne]

/-- **Theorem 4 (`\label{NTCAalg}`, `main.tex:246-251`) & Partial NTCA (`\label{eq:partial_NTCA}`,
`main.tex:336-349`)**:
Given an `n`-qubit state-preparation oracle `U`, target dimension `0 < N₁ ≤ 2^n`, functions
`P, Q : ℝ → ℂ` bounded by `γ` on `[-1, 1]`, and `d_p`- and `d_q`-degree polynomial approximations
`P', Q' ∈ ℂ[X]` within `ε / (4 N₁)` on `[-1, 1]` (so `‖P'(x)‖, ‖Q'(x)‖ ≤ γ_eff := γ + ε / (4 N₁)`
on `[-1, 1]`; see `theorem_ntca_scale_counterexample`), with `d := max d_p d_q` and non-vanishing
energy `S_norm := ∑_{k < N₁} |P'(x_k) + Q'(y_k)|^2 > 0`:
1. (**Fixed-round amplified NTCA**) There exist a unitary `U_amp` on `5 + (2 * n + 1)` qubits and
   an explicit oracle circuit `C_amp` cleanly implementing `U_amp` with `max (n + 6) (2 * n + 7)`
   clean work ancillas such that `U_amp |0⟩` satisfies `IsNTCAPostSelectedState hN₁ P Q ε U` with
   post-selection success probability `≥ 1 / 2`, `0` direct `U` calls,
   `≤ 144 * max d 1 * γ_eff * √(N₁ / S_norm)` calls to `ctrl-U`/`ctrl-U†`, and
   `≤ 320000 * (n + 1) * max d 1 * γ_eff * √(N₁ / S_norm)` elementary 1- and 2-qubit gates.
2. (**Unknown-`a` BHMT00 Theorem 3 expected query & gate bounds**, `main.tex:250, 323-332`)
   Running the BHMT00 exponential schedule on the Fig. 3 preparation circuit `C_prep` succeeds at
   every stage `s ≥ s₀` with probability `≥ 1 / 4`, with expected total `ctrl-U`/`ctrl-U†` calls
   `≤ 4800 * max d 1 * γ_eff * √(N₁ / S_norm)` and expected elementary 1- and 2-qubit gates
   `≤ 11000000 * (n + 1) * max d 1 * γ_eff * √(N₁ / S_norm)`. -/
theorem theorem_ntca {n N₁ d_p d_q : ℕ} (hN₁0 : 0 < N₁) (hN₁ : N₁ ≤ 2 ^ n)
    (U : Gate n) (P Q : ℝ → ℂ) (P' Q' : ℂ[X]) {γ ε : ℝ}
    (hdegP : P'.natDegree ≤ d_p) (hdegQ : Q'.natDegree ≤ d_q)
    (hε : 0 ≤ ε)
    (hγP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P x‖ ≤ γ)
    (hγQ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Q x‖ ≤ γ)
    (hP_approx : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P'.eval (x : ℂ) - P x‖ ≤ ε / (4 * (N₁ : ℝ)))
    (hQ_approx : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Q'.eval (x : ℂ) - Q x‖ ≤ ε / (4 * (N₁ : ℝ)))
    (hγeff_pos : 0 < γ + ε / (4 * (N₁ : ℝ)))
    (hS_pos : 0 < ∑ j : Fin N₁,
      ‖P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
        Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)‖ ^ 2) :
    let d : ℕ := max d_p d_q
    let γ_eff : ℝ := γ + ε / (4 * (N₁ : ℝ))
    let S_norm : ℝ := ∑ j : Fin N₁,
      ‖P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
        Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)‖ ^ 2
    (∃ (U_amp : Gate (5 + (2 * n + 1)))
      (C_amp : OracleCircuit n ((5 + (2 * n + 1)) + max (n + 6) (5 + (2 * n + 1) + 1))),
      ImplementsWithAncillas (OracleCircuit.toCircuit U C_amp) U_amp ∧
      IsNTCAPostSelectedState hN₁ P Q ε U (preparedState U_amp) ∧
      (1 / 2 : ℝ) ≤ ‖ancZeroPart 5 (2 * n + 1) (preparedState U_amp)‖ ^ 2 ∧
      OracleCircuit.oracleCount C_amp = 0 ∧
      (OracleCircuit.ctrlOracleCount C_amp : ℝ) ≤
        144 * ((max d 1 : ℕ) : ℝ) * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) ∧
      (OracleCircuit.elemCount C_amp : ℝ) ≤
        320000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) * γ_eff *
          Real.sqrt ((N₁ : ℝ) / S_norm)) ∧
    (∃ (U_prep : Gate (5 + (2 * n + 1)))
      (C_prep : OracleCircuit n ((5 + (2 * n + 1)) + (n + 6)))
      (s₀ : ℕ) (p : ℕ → ℝ),
      ImplementsWithAncillas (OracleCircuit.toCircuit U C_prep) U_prep ∧
      IsNTCAPostSelectedState hN₁ P Q ε U (preparedState U_prep) ∧
      (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧
      (∀ s ≥ s₀, (1 / 4 : ℝ) ≤ p s) ∧
      (∀ s, ‖ancZeroPart 5 (2 * n + 1) (preparedState U_prep)‖ ^ 2 ≤ 3 / 4 →
        p s = (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ)⁻¹ *
          ∑ r ∈ Finset.range (Nat.ceil ((6 / 5 : ℝ) ^ s)),
            Real.sin ((2 * (r : ℝ) + 1) *
              Real.arcsin (Real.sqrt
                (‖ancZeroPart 5 (2 * n + 1) (preparedState U_prep)‖ ^ 2))) ^ 2) ∧
      OracleCircuit.oracleCount C_prep = 0 ∧
      (∑' s : ℕ, (∏ j ∈ Finset.range s, (1 - p j)) *
          (2 * (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ) * (OracleCircuit.ctrlOracleCount C_prep : ℝ))) ≤
        4800 * ((max d 1 : ℕ) : ℝ) * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) ∧
      (∑' s : ℕ, (∏ j ∈ Finset.range s, (1 - p j)) *
          (2 * (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ) *
            ((OracleCircuit.elemCount C_prep : ℝ) + (68 * (5 + (2 * n + 1)) + 7 : ℝ)))) ≤
        11000000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) * γ_eff *
          Real.sqrt ((N₁ : ℝ) / S_norm)) := by
  intro d γ_eff S_norm
  have hbdP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P'.eval (x : ℂ)‖ ≤ γ_eff := fun x hx ↦ by
    have h1 := norm_add_le (P'.eval (x : ℂ) - P x) (P x)
    simp only [sub_add_cancel] at h1
    exact h1.trans (by linarith [hP_approx x hx, hγP x hx])
  have hbdQ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Q'.eval (x : ℂ)‖ ≤ γ_eff := fun x hx ↦ by
    have h1 := norm_add_le (Q'.eval (x : ℂ) - Q x) (Q x)
    simp only [sub_add_cancel] at h1
    exact h1.trans (by linarith [hQ_approx x hx, hγQ x hx])
  obtain ⟨U_prep, C_prep, hprep_impl, hprep_anc, hprep_nsq, hprep_or, hprep_ctrl, hprep_elem⟩ :=
    exists_ntca_prep_circuit hN₁0 hN₁ U hγeff_pos P' Q'
      (hdegP.trans (le_max_left d_p d_q)) (hdegQ.trans (le_max_right d_p d_q)) hbdP hbdQ
  set a : ℝ := ‖ancZeroPart 5 (2 * n + 1) (preparedState U_prep)‖ ^ 2
  have ha_eq : a = (64 * γ_eff ^ 2 * (N₁ : ℝ))⁻¹ * S_norm := hprep_nsq
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁0
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have ha_le : a ≤ 1 := by
    have hpyth := norm_sq_ancZeroPart_add_ancNonZeroPart 5 (2 * n + 1) (preparedState U_prep)
    rw [norm_preparedState, one_pow] at hpyth
    nlinarith [sq_nonneg ‖ancNonZeroPart 5 (2 * n + 1) (preparedState U_prep)‖]
  have hγeff_ne : γ_eff ≠ 0 := ne_of_gt hγeff_pos
  have hinv_sqrt_a : 1 / Real.sqrt a = 8 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by
    rw [ha_eq, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_sq (le_of_lt hγeff_pos),
      Real.sqrt_div (le_of_lt hN₁_pos), one_div, mul_inv, inv_inv]
    ring
  have hprep_ctrl' : OracleCircuit.ctrlOracleCount C_prep ≤ 4 * max d 1 + 2 := hprep_ctrl
  have hprep_elem' : OracleCircuit.elemCount C_prep ≤ max d 1 * (300 * n + 12500) := hprep_elem
  have hctrl_le : (OracleCircuit.ctrlOracleCount C_prep : ℝ) ≤ 6 * ((max d 1 : ℕ) : ℝ) := by
    have hd1 : 1 ≤ max d 1 := le_max_right d 1
    have hnat : OracleCircuit.ctrlOracleCount C_prep ≤ 6 * max d 1 := by omega
    exact_mod_cast hnat
  have helem_le : (OracleCircuit.elemCount C_prep : ℝ) + (68 * (5 + (2 * n + 1)) + 7 : ℝ) ≤
      13000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) := by
    have hnat : OracleCircuit.elemCount C_prep + (68 * (5 + (2 * n + 1)) + 7) ≤
        13000 * (n + 1) * max d 1 := by
      have hd1 : 1 ≤ max d 1 := le_max_right d 1
      have h1 : (max d 1) * (300 * n + 12500) + (136 * n + 415) ≤
          (max d 1) * (13000 * (n + 1)) := by nlinarith
      calc OracleCircuit.elemCount C_prep + (68 * (5 + (2 * n + 1)) + 7)
          ≤ (max d 1) * (300 * n + 12500) + (136 * n + 415) := by omega
        _ ≤ (max d 1) * (13000 * (n + 1)) := h1
        _ = 13000 * (n + 1) * max d 1 := by ring
    exact_mod_cast hnat
  let b : Fin N₁ → ℂ := fun j ↦
    P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
      Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)
  have hb_approx : IsNTCAApprox P Q ε
      (fun j ↦ (preparedState U).ofLp (natToBitsEmb hN₁ j)) b := by
    rw [isNTCAApprox_iff]
    intro j
    have hnorm_amp : ‖(preparedState U).ofLp (natToBitsEmb hN₁ j)‖ ≤ 1 :=
      norm_preparedState_le_one U (natToBitsEmb hN₁ j)
    have hxIcc : ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm_amp)
    have hyIcc : ((preparedState U).ofLp (natToBitsEmb hN₁ j)).im ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp ((Complex.abs_im_le_norm _).trans hnorm_amp)
    have hsplit : b j - P ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re -
        Q ((preparedState U).ofLp (natToBitsEmb hN₁ j)).im =
        (P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) -
          P ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re) +
        (Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ) -
          Q ((preparedState U).ofLp (natToBitsEmb hN₁ j)).im) := by dsimp only [b]; ring
    rw [hsplit]
    have htri := (norm_add_le _ _).trans (add_le_add (hP_approx _ hxIcc) (hQ_approx _ hyIcc))
    have hhalf : ε / (4 * (N₁ : ℝ)) + ε / (4 * (N₁ : ℝ)) ≤ ε / (N₁ : ℝ) := by
      have hrew : ε / (4 * (N₁ : ℝ)) + ε / (4 * (N₁ : ℝ)) = (ε / (N₁ : ℝ)) / 2 := by ring
      rw [hrew]; exact half_le_self (div_nonneg hε (le_of_lt hN₁_pos))
    exact htri.trans hhalf
  constructor
  · have hpos : 0 < 5 + (2 * n + 1) := by omega
    obtain ⟨hcalls, hsucc, c_good, hc_pos, hproj⟩ := aa_fixed_round_success hpos U_prep ha_pos
    let t : ℕ :=
      if (1 / 2 : ℝ) ≤ a then 0 else Nat.floor (Real.pi / (4 * Real.arcsin (Real.sqrt a)))
    let U_amp : Gate (5 + (2 * n + 1)) := aaStepGate hpos U_prep ^ t * U_prep
    let C_amp : OracleCircuit n ((5 + (2 * n + 1)) + max (n + 6) (5 + (2 * n + 1) + 1)) :=
      aaIterateCircuit hpos C_prep t
    let ψ_out : Qubits n :=
      ((Real.sqrt S_norm : ℝ)⁻¹ : ℂ) • ∑ j : Fin N₁, b j • ket (natToBitsEmb hN₁ j)
    have hUamp : preparedState U_amp =
        unitaryEquiv (aaStepGate hpos U_prep ^ t * U_prep) (ket (zeroBits (5 + (2 * n + 1)))) :=
      preparedState_eq U_amp
    refine ⟨U_amp, C_amp, implements_aaIterateCircuit hpos U C_prep U_prep hprep_impl t,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [isNTCAPostSelectedState_iff]
      refine ⟨ψ_out, c_good, isNTCAOutputState_iff.mpr ⟨b, hS_pos, hb_approx, rfl⟩, hc_pos, ?_⟩
      have hproj' : ancZeroPart 5 (2 * n + 1) (preparedState U_amp) =
          (c_good : ℂ) • (((Real.sqrt a)⁻¹ : ℝ) : ℂ) •
            ancZeroPart 5 (2 * n + 1) (preparedState U_prep) := by
        rw [hUamp]; exact hproj
      rw [hproj', hprep_anc, bcaAdRegisterState_sum_ket, zeroAncState_sum_ket]
      congr 1
      have hsc : (Real.sqrt a)⁻¹ * (8 * γ_eff * Real.sqrt (N₁ : ℝ))⁻¹ = (Real.sqrt S_norm)⁻¹ := by
        rw [← one_div, hinv_sqrt_a]
        have hsqN : Real.sqrt (N₁ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hN₁_pos
        have hsqS : Real.sqrt S_norm ≠ 0 := Real.sqrt_ne_zero'.mpr hS_pos
        rw [Real.sqrt_div (le_of_lt hN₁_pos)]
        field_simp [hsqN, hsqS, hγeff_ne]
      rw [smul_smul, ← Complex.ofReal_mul]
      change (((Real.sqrt a)⁻¹ * (8 * γ_eff * Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ) • _ = _
      rw [hsc, Complex.ofReal_inv]
    · rw [hUamp]; exact hsucc
    · simp [C_amp, oracleCount_aaIterateCircuit, hprep_or]
    · rw [ctrlOracleCount_aaIterateCircuit]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      have h2t : ((2 * t + 1 : ℕ) : ℝ) ≤ 24 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by
        calc ((2 * t + 1 : ℕ) : ℝ) ≤ 3 / Real.sqrt a := hcalls
          _ = 3 * (1 / Real.sqrt a) := by ring
          _ = 24 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by rw [hinv_sqrt_a]; ring
      calc (2 * (t : ℝ) + 1) * (OracleCircuit.ctrlOracleCount C_prep : ℝ)
          = ((2 * t + 1 : ℕ) : ℝ) * (OracleCircuit.ctrlOracleCount C_prep : ℝ) := by push_cast; ring
        _ ≤ (24 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm)) * (6 * ((max d 1 : ℕ) : ℝ)) :=
            mul_le_mul h2t hctrl_le (by positivity) (by positivity)
        _ = 144 * ((max d 1 : ℕ) : ℝ) * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by ring
    · have h2t : ((2 * t + 1 : ℕ) : ℝ) ≤ 24 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by
        calc ((2 * t + 1 : ℕ) : ℝ) ≤ 3 / Real.sqrt a := hcalls
          _ = 3 * (1 / Real.sqrt a) := by ring
          _ = 24 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by rw [hinv_sqrt_a]; ring
      have he := elemCount_aaIterateCircuit hpos C_prep t
      have heR : (OracleCircuit.elemCount C_amp : ℝ) ≤
          ((2 * t + 1 : ℕ) : ℝ) *
            ((OracleCircuit.elemCount C_prep : ℝ) + (68 * (5 + (2 * n + 1)) + 7 : ℝ)) := by
        have hnat : OracleCircuit.elemCount C_amp ≤
            (2 * t + 1) * (OracleCircuit.elemCount C_prep + (68 * (5 + (2 * n + 1)) + 7)) := by
          have ht_le : t ≤ 2 * t + 1 := by omega
          calc OracleCircuit.elemCount C_amp
              ≤ (2 * t + 1) * OracleCircuit.elemCount C_prep +
                  t * (68 * (5 + (2 * n + 1)) + 7) := he
            _ ≤ (2 * t + 1) * OracleCircuit.elemCount C_prep +
                  (2 * t + 1) * (68 * (5 + (2 * n + 1)) + 7) := by gcongr
            _ = (2 * t + 1) * (OracleCircuit.elemCount C_prep + (68 * (5 + (2 * n + 1)) + 7)) := by
                ring
        exact_mod_cast hnat
      calc (OracleCircuit.elemCount C_amp : ℝ)
          ≤ ((2 * t + 1 : ℕ) : ℝ) *
              ((OracleCircuit.elemCount C_prep : ℝ) + (68 * (5 + (2 * n + 1)) + 7 : ℝ)) := heR
        _ ≤ (24 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm)) *
              (13000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ)) :=
            mul_le_mul h2t helem_le (by positivity) (by positivity)
        _ = 312000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) * γ_eff *
              Real.sqrt ((N₁ : ℝ) / S_norm) := by ring
        _ ≤ 320000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) * γ_eff *
              Real.sqrt ((N₁ : ℝ) / S_norm) := by
            have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) * γ_eff *
                Real.sqrt ((N₁ : ℝ) / S_norm) := by positivity
            linarith
  · obtain ⟨s₀, p, hp_bd, hp_ge, hp_eq, hexp⟩ := aa_unknown_expected_cost ha_pos ha_le
    have hprep_post : IsNTCAPostSelectedState hN₁ P Q ε U (preparedState U_prep) := by
      rw [isNTCAPostSelectedState_iff]
      let ψ_out : Qubits n :=
        ((Real.sqrt S_norm : ℝ)⁻¹ : ℂ) • ∑ j : Fin N₁, b j • ket (natToBitsEmb hN₁ j)
      let c_prep : ℝ := Real.sqrt S_norm / (8 * γ_eff * Real.sqrt (N₁ : ℝ))
      have hc_prep_pos : 0 < c_prep := by positivity
      refine ⟨ψ_out, c_prep, isNTCAOutputState_iff.mpr ⟨b, hS_pos, hb_approx, rfl⟩,
        hc_prep_pos, ?_⟩
      rw [hprep_anc, bcaAdRegisterState_sum_ket, zeroAncState_sum_ket, smul_smul]
      congr 1
      have hsqS : Real.sqrt S_norm ≠ 0 := Real.sqrt_ne_zero'.mpr hS_pos
      have hsc : c_prep * (Real.sqrt S_norm)⁻¹ = (8 * γ_eff * Real.sqrt (N₁ : ℝ))⁻¹ := by
        dsimp only [c_prep]
        field_simp [hsqS]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hsc]
    refine ⟨U_prep, C_prep, s₀, p, hprep_impl, hprep_post, hp_bd, hp_ge, hp_eq, hprep_or, ?_, ?_⟩
    · have hfac : (∑' s : ℕ, (∏ j ∈ Finset.range s, (1 - p j)) *
          (2 * (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ) * (OracleCircuit.ctrlOracleCount C_prep : ℝ))) =
          (∑' s : ℕ, (∏ j ∈ Finset.range s, (1 - p j)) *
            (2 * (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ))) *
          (OracleCircuit.ctrlOracleCount C_prep : ℝ) := by
        rw [← tsum_mul_right]; congr 1; funext s; ring
      rw [hfac]
      have h100 : (∑' s : ℕ, (∏ j ∈ Finset.range s, (1 - p j)) *
            (2 * (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ))) ≤
          800 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by
        calc _ ≤ 100 / Real.sqrt a := hexp
          _ = 100 * (1 / Real.sqrt a) := by ring
          _ = 800 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by rw [hinv_sqrt_a]; ring
      calc _ ≤ (800 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm)) * (6 * ((max d 1 : ℕ) : ℝ)) :=
            mul_le_mul h100 hctrl_le (by positivity) (by positivity)
        _ = 4800 * ((max d 1 : ℕ) : ℝ) * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by ring
    · have hfac : (∑' s : ℕ, (∏ j ∈ Finset.range s, (1 - p j)) *
          (2 * (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ) *
            ((OracleCircuit.elemCount C_prep : ℝ) + (68 * (5 + (2 * n + 1)) + 7 : ℝ)))) =
          (∑' s : ℕ, (∏ j ∈ Finset.range s, (1 - p j)) *
            (2 * (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ))) *
            ((OracleCircuit.elemCount C_prep : ℝ) + (68 * (5 + (2 * n + 1)) + 7 : ℝ)) := by
        rw [← tsum_mul_right]; congr 1; funext s; ring
      rw [hfac]
      have h100 : (∑' s : ℕ, (∏ j ∈ Finset.range s, (1 - p j)) *
            (2 * (Nat.ceil ((6 / 5 : ℝ) ^ s) : ℝ))) ≤
          800 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by
        calc _ ≤ 100 / Real.sqrt a := hexp
          _ = 100 * (1 / Real.sqrt a) := by ring
          _ = 800 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by rw [hinv_sqrt_a]; ring
      calc _ ≤ (800 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm)) *
              (13000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ)) :=
            mul_le_mul h100 helem_le (by positivity) (by positivity)
        _ = 10400000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) * γ_eff *
              Real.sqrt ((N₁ : ℝ) / S_norm) := by ring
        _ ≤ 11000000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) * γ_eff *
              Real.sqrt ((N₁ : ℝ) / S_norm) := by
            have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) * γ_eff *
                Real.sqrt ((N₁ : ℝ) / S_norm) := by positivity
            linarith

/-- **Theorem 4 Corollary under `ε ≤ 4 N₁ γ` (`γ > 0`)**:
In the standard small-error regime `ε ≤ 4 N₁ γ`, we have `γ_eff = γ + ε / (4 N₁) ≤ 2 γ`,
recovering the exact `O(d γ √(N₁ / ∑|P' + Q'|^2))` query and `O(n d γ √(N₁ / ∑|P' + Q'|^2))`
gate complexity of Theorem 4 (`main.tex:250`). -/
theorem theorem_ntca_small_eps {n N₁ d_p d_q : ℕ} (hN₁0 : 0 < N₁) (hN₁ : N₁ ≤ 2 ^ n)
    (U : Gate n) (P Q : ℝ → ℂ) (P' Q' : ℂ[X]) {γ ε : ℝ}
    (hdegP : P'.natDegree ≤ d_p) (hdegQ : Q'.natDegree ≤ d_q)
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hε_le : ε ≤ 4 * (N₁ : ℝ) * γ)
    (hγP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P x‖ ≤ γ)
    (hγQ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Q x‖ ≤ γ)
    (hP_approx : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P'.eval (x : ℂ) - P x‖ ≤ ε / (4 * (N₁ : ℝ)))
    (hQ_approx : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Q'.eval (x : ℂ) - Q x‖ ≤ ε / (4 * (N₁ : ℝ)))
    (hS_pos : 0 < ∑ j : Fin N₁,
      ‖P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
        Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)‖ ^ 2) :
    let d : ℕ := max d_p d_q
    let S_norm : ℝ := ∑ j : Fin N₁,
      ‖P'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℂ) +
        Q'.eval (((preparedState U).ofLp (natToBitsEmb hN₁ j)).im : ℂ)‖ ^ 2
    ∃ (U_amp : Gate (5 + (2 * n + 1)))
      (C_amp : OracleCircuit n ((5 + (2 * n + 1)) + max (n + 6) (5 + (2 * n + 1) + 1))),
      ImplementsWithAncillas (OracleCircuit.toCircuit U C_amp) U_amp ∧
      IsNTCAPostSelectedState hN₁ P Q ε U (preparedState U_amp) ∧
      (1 / 2 : ℝ) ≤ ‖ancZeroPart 5 (2 * n + 1) (preparedState U_amp)‖ ^ 2 ∧
      OracleCircuit.oracleCount C_amp = 0 ∧
      (OracleCircuit.ctrlOracleCount C_amp : ℝ) ≤
        288 * ((max d 1 : ℕ) : ℝ) * γ * Real.sqrt ((N₁ : ℝ) / S_norm) ∧
      (OracleCircuit.elemCount C_amp : ℝ) ≤
        640000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) * γ *
          Real.sqrt ((N₁ : ℝ) / S_norm) := by
  intro d S_norm
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁0
  have hγeff_pos : 0 < γ + ε / (4 * (N₁ : ℝ)) := by positivity
  have hγeff_le : γ + ε / (4 * (N₁ : ℝ)) ≤ 2 * γ := by
    have h1 : ε / (4 * (N₁ : ℝ)) ≤ γ := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  obtain ⟨⟨U_amp, C_amp, himpl, hout, hsucc, hor, hctrl, helem⟩, _⟩ :=
    theorem_ntca hN₁0 hN₁ U P Q P' Q' hdegP hdegQ hε hγP hγQ hP_approx hQ_approx hγeff_pos hS_pos
  refine ⟨U_amp, C_amp, himpl, hout, hsucc, hor, ?_, ?_⟩
  · calc (OracleCircuit.ctrlOracleCount C_amp : ℝ)
        ≤ 144 * ((max d 1 : ℕ) : ℝ) * (γ + ε / (4 * (N₁ : ℝ))) * Real.sqrt ((N₁ : ℝ) / S_norm) :=
          hctrl
      _ ≤ 144 * ((max d 1 : ℕ) : ℝ) * (2 * γ) * Real.sqrt ((N₁ : ℝ) / S_norm) := by gcongr
      _ = 288 * ((max d 1 : ℕ) : ℝ) * γ * Real.sqrt ((N₁ : ℝ) / S_norm) := by ring
  · calc (OracleCircuit.elemCount C_amp : ℝ)
        ≤ 320000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) * (γ + ε / (4 * (N₁ : ℝ))) *
            Real.sqrt ((N₁ : ℝ) / S_norm) := helem
      _ ≤ 320000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) * (2 * γ) *
            Real.sqrt ((N₁ : ℝ) / S_norm) := by gcongr
      _ = 640000 * ((n + 1 : ℕ) : ℝ) * ((max d 1 : ℕ) : ℝ) * γ *
            Real.sqrt ((N₁ : ℝ) / S_norm) := by ring

/-- **Real `3`-Ancilla Amplified NTCA (Eq. `\label{eq:real-ntca}`, `main.tex:351-357`)**:
When transforming only the real parts `x_k` by a real function `P : ℝ → ℝ` approximated by a
degree-`≤ d` real polynomial `P' : ℝ[X]` within `ε / (2 N₁)` on `[-1, 1]`, only `3` ancilla qubits
are required (`O(d γ_eff √(N₁ / ∑ P'(x_k)^2))` calls to `ctrl-U`/`ctrl-U†`). -/
theorem theorem_real_ntca {n N₁ d : ℕ} (hN₁0 : 0 < N₁) (hN₁ : N₁ ≤ 2 ^ n)
    (U : Gate n) (P : ℝ → ℝ) (P' : ℝ[X]) {γ ε : ℝ}
    (hdegP : P'.natDegree ≤ d) (hε : 0 ≤ ε)
    (hγP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P x| ≤ γ)
    (hP_approx : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P'.eval x - P x| ≤ ε / (2 * (N₁ : ℝ)))
    (hγeff_pos : 0 < γ + ε / (2 * (N₁ : ℝ)))
    (hS_pos : 0 < ∑ j : Fin N₁,
      (P'.eval ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re) ^ 2) :
    let γ_eff : ℝ := γ + ε / (2 * (N₁ : ℝ))
    let S_norm : ℝ := ∑ j : Fin N₁,
      (P'.eval ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re) ^ 2
    ∃ (U_amp : Gate (3 + (2 * n + 1)))
      (C_amp : OracleCircuit n ((3 + (2 * n + 1)) + max (n + 5) (3 + (2 * n + 1) + 1))),
      ImplementsWithAncillas (OracleCircuit.toCircuit U C_amp) U_amp ∧
      IsNTCAPostSelectedState (g := 3) hN₁ (fun x ↦ (P x : ℂ)) (fun _ ↦ 0) ε U
        (preparedState U_amp) ∧
      (1 / 2 : ℝ) ≤ ‖ancZeroPart 3 (2 * n + 1) (preparedState U_amp)‖ ^ 2 ∧
      OracleCircuit.oracleCount C_amp = 0 ∧
      (OracleCircuit.ctrlOracleCount C_amp : ℝ) ≤
        24 * ((max d 1 : ℕ) : ℝ) * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by
  intro γ_eff S_norm
  have hbdP : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P'.eval x| ≤ γ_eff := fun x hx ↦ by
    have h1 := abs_add_le (P'.eval x - P x) (P x)
    simp only [sub_add_cancel] at h1
    exact h1.trans (by linarith [hP_approx x hx, hγP x hx])
  obtain ⟨U_prep, C_prep, hprep_impl, hprep_anc, hprep_or, hprep_ctrl, _⟩ :=
    exists_ntca_real_prep_circuit hN₁0 hN₁ U hγeff_pos P' hdegP hbdP
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁0
  set a : ℝ := ‖ancZeroPart 3 (2 * n + 1) (preparedState U_prep)‖ ^ 2
  have ha_eq : a = (4 * γ_eff ^ 2 * (N₁ : ℝ))⁻¹ * S_norm := by
    rw [show a = ‖ancZeroPart 3 (2 * n + 1) (preparedState U_prep)‖ ^ 2 from rfl, hprep_anc,
      norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * γ_eff * Real.sqrt (N₁ : ℝ))⁻¹)]
    have hc : ((2 * γ_eff * Real.sqrt (N₁ : ℝ))⁻¹) ^ 2 = (4 * γ_eff ^ 2 * (N₁ : ℝ))⁻¹ := by
      rw [inv_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N₁)]; ring
    rw [hc]; congr 1
    let emb : Fin N₁ ↪ (Fin (3 + (2 * n + 1)) → Bool) :=
      { toFun := fun j ↦ zeroAncEmbed 3 (2 * n + 1)
          (bcaBits n (natToBitsEmb hN₁ j) (zeroBits n) false)
        inj' := fun j₁ j₂ h ↦ by
          have h1 := congrArg (fun u ↦ (bcaBitsEquiv n (splitBitsEquiv 3 (2 * n + 1) u).2).1) h
          simp only [splitBitsEquiv_zeroAncEmbed, bcaBitsEquiv_bcaBits] at h1
          exact (natToBitsEmb hN₁).injective h1 }
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_val : ∀ z : Fin (3 + (2 * n + 1)) → Bool,
        ‖(∑ j : Fin N₁, ((P'.eval ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℝ) : ℂ) •
          ket (emb j)).ofLp z‖ ^ 2 =
        ∑ j : Fin N₁, if emb j = z then
          (P'.eval ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re) ^ 2 else 0 := fun z ↦ by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
      by_cases hex : ∃ j : Fin N₁, emb j = z
      · obtain ⟨j, rfl⟩ := hex
        rw [Finset.sum_eq_single j (fun j' _ hne ↦ by simp [emb.injective.ne hne.symm]) (by simp),
          Finset.sum_eq_single j (fun j' _ hne ↦ by simp [emb.injective.ne hne]) (by simp)]
        simp [sq_abs]
      · rw [Finset.sum_eq_zero fun j _ ↦ by
            have hne : z ≠ emb j := fun h ↦ hex ⟨j, h.symm⟩
            simp [hne],
          Finset.sum_eq_zero fun j _ ↦ by
            have hne : emb j ≠ z := fun h ↦ hex ⟨j, h⟩
            simp [hne]]
        simp
    calc ∑ z : Fin (3 + (2 * n + 1)) → Bool,
          ‖(∑ j : Fin N₁, ((P'.eval ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℝ) : ℂ) •
            ket (emb j)).ofLp z‖ ^ 2
        = ∑ z : Fin (3 + (2 * n + 1)) → Bool, ∑ j : Fin N₁,
            if emb j = z then
              (P'.eval ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re) ^ 2 else 0 :=
          Finset.sum_congr rfl fun z _ ↦ hsum_val z
      _ = ∑ j : Fin N₁, ∑ z : Fin (3 + (2 * n + 1)) → Bool,
            if emb j = z then
              (P'.eval ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re) ^ 2 else 0 :=
          Finset.sum_comm
      _ = S_norm := Finset.sum_congr rfl fun j _ ↦ by simp
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have hγeff_ne : γ_eff ≠ 0 := ne_of_gt hγeff_pos
  have hinv_sqrt_a : 1 / Real.sqrt a = 2 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by
    rw [ha_eq, Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (le_of_lt hγeff_pos),
      Real.sqrt_div (le_of_lt hN₁_pos), one_div, mul_inv, inv_inv]
    ring
  have hpos : 0 < 3 + (2 * n + 1) := by omega
  obtain ⟨hcalls, hsucc, c_good, hc_pos, hproj⟩ := aa_fixed_round_success hpos U_prep ha_pos
  let t : ℕ :=
    if (1 / 2 : ℝ) ≤ a then 0 else Nat.floor (Real.pi / (4 * Real.arcsin (Real.sqrt a)))
  let U_amp : Gate (3 + (2 * n + 1)) := aaStepGate hpos U_prep ^ t * U_prep
  let C_amp : OracleCircuit n ((3 + (2 * n + 1)) + max (n + 5) (3 + (2 * n + 1) + 1)) :=
    aaIterateCircuit hpos C_prep t
  let b : Fin N₁ → ℂ := fun j ↦ ((P'.eval ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re : ℝ) : ℂ)
  have hSn_eq : ∑ j : Fin N₁, ‖b j‖ ^ 2 = S_norm := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [b, sq_abs]
  let ψ_out : Qubits n :=
    ((Real.sqrt S_norm : ℝ)⁻¹ : ℂ) • ∑ j : Fin N₁, b j • ket (natToBitsEmb hN₁ j)
  have hUamp : preparedState U_amp =
      unitaryEquiv (aaStepGate hpos U_prep ^ t * U_prep) (ket (zeroBits (3 + (2 * n + 1)))) :=
    preparedState_eq U_amp
  refine ⟨U_amp, C_amp, implements_aaIterateCircuit hpos U C_prep U_prep hprep_impl t,
    ?_, by rw [hUamp]; exact hsucc,
    by simp [C_amp, oracleCount_aaIterateCircuit, hprep_or], ?_⟩
  · rw [isNTCAPostSelectedState_iff]
    refine ⟨ψ_out, c_good,
      isNTCAOutputState_iff.mpr ⟨b, by rwa [hSn_eq], ?_, by simp [ψ_out, hSn_eq]⟩, hc_pos, ?_⟩
    · rw [isNTCAApprox_iff]
      intro j
      have hnorm_amp := norm_preparedState_le_one U (natToBitsEmb hN₁ j)
      have hxIcc : ((preparedState U).ofLp (natToBitsEmb hN₁ j)).re ∈ Set.Icc (-1 : ℝ) 1 :=
        abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm_amp)
      simp only [b, sub_zero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (hP_approx _ hxIcc).trans (by
        have hrew : ε / (2 * (N₁ : ℝ)) = (ε / (N₁ : ℝ)) / 2 := by ring
        rw [hrew]; exact half_le_self (div_nonneg hε (le_of_lt hN₁_pos)))
    · have hproj' : ancZeroPart 3 (2 * n + 1) (preparedState U_amp) =
          (c_good : ℂ) • (((Real.sqrt a)⁻¹ : ℝ) : ℂ) •
            ancZeroPart 3 (2 * n + 1) (preparedState U_prep) := by
        rw [hUamp]; exact hproj
      rw [hproj', hprep_anc, bcaAdRegisterState_sum_ket, zeroAncState_sum_ket]
      congr 1
      have hsc : (Real.sqrt a)⁻¹ * (2 * γ_eff * Real.sqrt (N₁ : ℝ))⁻¹ = (Real.sqrt S_norm)⁻¹ := by
        rw [← one_div, hinv_sqrt_a, Real.sqrt_div (le_of_lt hN₁_pos)]
        have hsqN : Real.sqrt (N₁ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hN₁_pos
        have hsqS : Real.sqrt S_norm ≠ 0 := Real.sqrt_ne_zero'.mpr hS_pos
        field_simp [hsqN, hsqS, hγeff_ne]
      rw [smul_smul, ← Complex.ofReal_mul]
      change (((Real.sqrt a)⁻¹ * (2 * γ_eff * Real.sqrt (N₁ : ℝ))⁻¹ : ℝ) : ℂ) • _ = _
      rw [hsc, Complex.ofReal_inv]
  · rw [ctrlOracleCount_aaIterateCircuit]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have hctrl_le : (OracleCircuit.ctrlOracleCount C_prep : ℝ) ≤ 4 * ((max d 1 : ℕ) : ℝ) := by
      have hd1 : 1 ≤ max d 1 := le_max_right d 1
      have hnat : OracleCircuit.ctrlOracleCount C_prep ≤ 4 * max d 1 := by omega
      exact_mod_cast hnat
    have h2t : ((2 * t + 1 : ℕ) : ℝ) ≤ 6 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by
      calc ((2 * t + 1 : ℕ) : ℝ) ≤ 3 / Real.sqrt a := hcalls
        _ = 3 * (1 / Real.sqrt a) := by ring
        _ = 6 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by rw [hinv_sqrt_a]; ring
    calc (2 * (t : ℝ) + 1) * (OracleCircuit.ctrlOracleCount C_prep : ℝ)
        = ((2 * t + 1 : ℕ) : ℝ) * (OracleCircuit.ctrlOracleCount C_prep : ℝ) := by push_cast; ring
      _ ≤ (6 * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm)) * (4 * ((max d 1 : ℕ) : ℝ)) :=
          mul_le_mul h2t hctrl_le (by positivity) (by positivity)
      _ = 24 * ((max d 1 : ℕ) : ℝ) * γ_eff * Real.sqrt ((N₁ : ℝ) / S_norm) := by ring

/-! ### Counterexample to Scaling Claim (`main.tex:259`) and Non-Degenerate Joint-Hypothesis
Witness -/

/-- **Formalization Note (counterexample for Theorem 5 proof step, `main.tex:259`)**:
In the proof of Theorem 5 (`main.tex:259`), `γ := max_{x ∈ [-1, 1]} {|P(x)|, |Q(x)|}` does not
guarantee `|P'(x) / (4 γ)| ≤ 1 / 4` under `|P'(x) - P(x)| ≤ ε / (4 N)`. Concretely, for `N = 1`,
`ε = 1`, `P ≡ 1`, `Q ≡ 0`, `γ = 1`, and `P' ≡ 5 / 4`, every hypothesis of Theorem 5 holds, yet
`‖P'(0) / (4 γ)‖ = 5 / 16 > 1 / 4`. Using `γ_eff := γ + ε / (4 N)` repairs the scaling cleanly
(`theorem_ntca` and `theorem_ntca_small_eps`). -/
theorem theorem_ntca_scale_counterexample :
    let N : ℕ := 1
    let ε : ℝ := 1
    let γ : ℝ := 1
    let P : ℝ → ℂ := fun _ ↦ 1
    let Q : ℝ → ℂ := fun _ ↦ 0
    let P' : ℂ[X] := C (5 / 4 : ℂ)
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P x‖ ≤ γ) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Q x‖ ≤ γ) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P'.eval (x : ℂ) - P x‖ ≤ ε / (4 * (N : ℝ))) ∧
    (1 / 4 : ℝ) < ‖P'.eval (0 : ℂ) / (4 * (γ : ℂ))‖ := by
  refine ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ ?_, ?_⟩
  · simp only [Polynomial.eval_C, Nat.cast_one]
    have hsub : (5 / 4 : ℂ) - 1 = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  · simp only [Polynomial.eval_C, Complex.ofReal_one, mul_one]
    have hdiv : (5 / 4 : ℂ) / 4 = ((5 / 16 : ℝ) : ℂ) := by push_cast; ring
    rw [hdiv, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num

/-- **Unconditional non-degenerate joint-hypothesis witness for `theorem_ntca`**:
On `n = 1, N = 2` with the genuinely complex non-trivial state-preparation oracle
`U = S · H` preparing `(1/√2) |0⟩ + (i/√2) |1⟩` and nonlinear polynomials `P(x) = x^2`, `Q(y) = y`
(`γ = 1, ε = 0`), every hypothesis of `theorem_ntca` holds jointly with strictly positive target
energy `S_norm > 0`. -/
theorem ntca_nonvacuity_witness :
    let U : Gate 1 := place (wire1 0) gateS * place (wire1 0) Gate.hadamard
    let P : ℝ → ℂ := fun x ↦ (x : ℂ) ^ 2
    let Q : ℝ → ℂ := fun y ↦ (y : ℂ)
    let P' : ℂ[X] := X ^ 2
    let Q' : ℂ[X] := X
    P'.natDegree ≤ 2 ∧ Q'.natDegree ≤ 1 ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P x‖ ≤ (1 : ℝ)) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Q x‖ ≤ (1 : ℝ)) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P'.eval (x : ℂ) - P x‖ ≤ (0 : ℝ) / (4 * (2 : ℝ))) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖Q'.eval (x : ℂ) - Q x‖ ≤ (0 : ℝ) / (4 * (2 : ℝ))) ∧
    0 < (1 : ℝ) + (0 : ℝ) / (4 * (2 : ℝ)) ∧
    0 < ∑ j : Fin 2,
      ‖P'.eval (((preparedState U).ofLp (natToBitsEmb (n := 1) (N := 2) (by decide) j)).re : ℂ) +
        Q'.eval (((preparedState U).ofLp
          (natToBitsEmb (n := 1) (N := 2) (by decide) j)).im : ℂ)‖ ^ 2 := by
  intro U P Q P' Q'
  refine ⟨by simp [P'], by simp [Q'], ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · intro x hx
    simp only [P, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hx1 : |x| ≤ 1 := abs_le.mpr hx
    nlinarith [abs_nonneg x]
  · intro x hx
    simp only [Q, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hx
  · intro x _; simp [P', P]
  · intro x _; simp [Q', Q]
  · have hprep : preparedState U =
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • ket (fun _ : Fin 1 ↦ false) +
        (Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • ket (fun _ : Fin 1 ↦ true) := by
      rw [preparedState_eq, unitaryEquiv_mul, eval_place_hadamard_ket]
      have hz0 : zeroBits 1 0 = false := rfl
      have huf : Function.update (zeroBits 1) 0 false = fun _ : Fin 1 ↦ false := by
        ext i; rw [Subsingleton.elim i 0]; rfl
      have hut : Function.update (zeroBits 1) 0 true = fun _ : Fin 1 ↦ true := by
        ext i; rw [Subsingleton.elim i 0]; rfl
      rw [hz0, huf, hut]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, map_add, map_smul, eval_place_gateS_ket,
        one_smul, smul_smul]
      congr 1; congr 1; ring
    have h0 : (preparedState U).ofLp (natToBitsEmb (n := 1) (N := 2) (by decide) 0) =
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      have heq : natToBitsEmb (n := 1) (N := 2) (by decide) 0 = fun _ : Fin 1 ↦ false := by
        rw [natToBitsEmb_apply]; ext i; simp [natToBits_zero]
      have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
        have := congrFun h 0; simp at this
      rw [hprep, heq]
      simp [ket_apply, hne]
    have hpos_j0 : 0 < ‖P'.eval (((preparedState U).ofLp
          (natToBitsEmb (n := 1) (N := 2) (by decide) 0)).re : ℂ) +
        Q'.eval (((preparedState U).ofLp
          (natToBitsEmb (n := 1) (N := 2) (by decide) 0)).im : ℂ)‖ ^ 2 := by
      rw [h0]
      simp only [P', Q', Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_re,
        Complex.ofReal_im, Complex.ofReal_zero, add_zero, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹)]
      positivity
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, Finset.mem_univ _, hpos_j0⟩

end Papers.arxiv_2107_10764
