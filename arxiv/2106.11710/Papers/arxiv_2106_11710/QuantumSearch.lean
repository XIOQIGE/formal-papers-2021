module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Hattenbach, "Quantum-resistant
   digital signatures schemes for low-power IoT", arXiv:2106.11710,
   https://arxiv.org/abs/2106.11710. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quantum Search Complexity and Key-Length Doubling (§3.1–3.2)

Formalizes the quantum query complexity claims in Section 3.2 (`main.tex:134-139`) of
Hannes Hattenbach, *Quantum-resistant digital signatures schemes for low-power IoT*
(`arXiv:2106.11710`):

- **Grover's quadratic speedup** (`main.tex:135-136`): Grover's algorithm searches an unstructured
  domain of size `N ≥ 2` with probability at least `1 - 1 / N` using at most `π √N / 4` queries
  (recalled directly from `Cslib.Quantum.grover_success`).
- **BBBV optimality / no exponential speedup** (`main.tex:136`, citing Bennett–Bernstein–Brassard–
  Vazirani): `quantum_search_lower_bound` proves any quantum query algorithm succeeding with
  probability at least `2 / 3` on every marked element requires `N - 2 ≤ 144 T²` queries
  (`Cslib.Quantum.card_sub_two_le`).
- **Doubling the key length mitigates Grover's speedup** (`main.tex:138`): doubling a symmetric key
  or hash output from `k ≥ 1` bits to `2k` bits (`N = 2 ^ (2 * k)`) restores an exponential
  `Ω(2 ^ k)` quantum query lower bound (`(2 : ℝ) ^ k ≤ 12 * √2 * T`, hence `(2 : ℝ) ^ k ≤ 17 * T`).

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2106_11710

/-- Grover's quantum search unitary step on a search space of size `N` (`main.tex:135`),
recalled from `Cslib.Quantum.grover`. -/
public noncomputable abbrev groverAlgorithm (N : ℕ) :
    ℕ → Cslib.Quantum.State N Unit →ₗᵢ[ℂ] Cslib.Quantum.State N Unit :=
  Cslib.Quantum.grover N

/-- **Grover's quadratic speedup** (`main.tex:135-136`): for any unstructured search space of size
`N ≥ 2` and any target `z : Fin N`, Grover's algorithm finds `z` with probability at least
`1 - N⁻¹` using `⌊π / (4 * groverAngle N)⌋₊ ≤ π * √N / 4` oracle queries. -/
public theorem grover_quadratic_speedup {N : ℕ} (hN : 2 ≤ N) (z : Fin N) :
    1 - (N : ℝ)⁻¹ ≤
        Cslib.Quantum.regProb
          (Cslib.Quantum.run (groverAlgorithm N) (Cslib.Quantum.uniform N)
            (Cslib.Quantum.marked z) ⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊) z ∧
      (⌊Real.pi / (4 * Cslib.Quantum.groverAngle N)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt N / 4 :=
  Cslib.Quantum.grover_success hN z

/-- **Impossibility of exponential quantum speedup for unstructured search** (`main.tex:136`,
citing Bennett–Bernstein–Brassard–Vazirani): any quantum query algorithm with unit initial state
`ψ₀` that locates every single marked item `z : Fin N` with probability at least `2 / 3` after
`T` queries satisfies `(N : ℝ) - 2 ≤ 144 * (T : ℝ) ^ 2`. -/
public theorem quantum_search_lower_bound {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → Cslib.Quantum.State N W →ₗᵢ[ℂ] Cslib.Quantum.State N W)
    {ψ₀ : Cslib.Quantum.State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z, 2 / 3 ≤ Cslib.Quantum.regProb (Cslib.Quantum.run U ψ₀
      (Cslib.Quantum.marked z) T) z) :
    (N : ℝ) - 2 ≤ 144 * (T : ℝ) ^ 2 :=
  Cslib.Quantum.card_sub_two_le U hψ₀ T hsucc

/-- **Mitigation of Grover's quadratic speedup by doubling key length** (`main.tex:138`):
when the key length is doubled from `k ≥ 1` bits to `2k` bits (`N = 2 ^ (2 * k)`), any quantum
query algorithm succeeding with probability at least `2 / 3` on every key requires at least
`2 ^ k / (12 * √2)` queries, and in particular `(2 : ℝ) ^ k ≤ 17 * T`. -/
public theorem doubled_key_length_mitigates_grover {k : ℕ} (hk : 1 ≤ k) {W : Type*} [Fintype W]
    (U : ℕ → Cslib.Quantum.State (2 ^ (2 * k)) W →ₗᵢ[ℂ] Cslib.Quantum.State (2 ^ (2 * k)) W)
    {ψ₀ : Cslib.Quantum.State (2 ^ (2 * k)) W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z, 2 / 3 ≤ Cslib.Quantum.regProb (Cslib.Quantum.run U ψ₀
      (Cslib.Quantum.marked z) T) z) :
    (2 : ℝ) ^ k ≤ 12 * Real.sqrt 2 * (T : ℝ) ∧ (2 : ℝ) ^ k ≤ 17 * (T : ℝ) := by
  have hlb := quantum_search_lower_bound U hψ₀ T hsucc
  have hcast : ((2 ^ (2 * k) : ℕ) : ℝ) = ((2 : ℝ) ^ k) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm 2 k, pow_mul]
  rw [hcast] at hlb
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact_mod_cast h1
  have hsq : (4 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by nlinarith
  have hhalf : ((2 : ℝ) ^ k) ^ 2 ≤ 288 * (T : ℝ) ^ 2 := by linarith
  have hsqrt_bound : (2 : ℝ) ^ k ≤ 12 * Real.sqrt 2 * (T : ℝ) := by
    have h1 : ((2 : ℝ) ^ k) ^ 2 ≤ (12 * Real.sqrt 2 * (T : ℝ)) ^ 2 := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
      calc
        ((2 : ℝ) ^ k) ^ 2 ≤ 288 * (T : ℝ) ^ 2 := hhalf
        _ = 144 * (Real.sqrt 2) ^ 2 * (T : ℝ) ^ 2 := by rw [hsq2]; ring
        _ = (12 * Real.sqrt 2 * (T : ℝ)) ^ 2 := by ring
    have hnonneg : 0 ≤ 12 * Real.sqrt 2 * (T : ℝ) := by positivity
    nlinarith [sq_nonneg ((2 : ℝ) ^ k - 12 * Real.sqrt 2 * (T : ℝ))]
  have h17 : (2 : ℝ) ^ k ≤ 17 * (T : ℝ) := by
    have h1 : ((2 : ℝ) ^ k) ^ 2 ≤ (17 * (T : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (T : ℝ)]
    nlinarith [sq_nonneg ((2 : ℝ) ^ k - 17 * (T : ℝ))]
  exact ⟨hsqrt_bound, h17⟩

/-- Non-vacuity witness for `grover_quadratic_speedup` on a 4-element search space (`N = 4`). -/
public theorem grover_quadratic_speedup_witness :
    ∃ z : Fin 4,
      1 - (4 : ℝ)⁻¹ ≤
          Cslib.Quantum.regProb
            (Cslib.Quantum.run (groverAlgorithm 4) (Cslib.Quantum.uniform 4)
              (Cslib.Quantum.marked z) ⌊Real.pi / (4 * Cslib.Quantum.groverAngle 4)⌋₊) z ∧
        (⌊Real.pi / (4 * Cslib.Quantum.groverAngle 4)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt 4 / 4 :=
  ⟨⟨0, by decide⟩, grover_quadratic_speedup (by decide) ⟨0, by decide⟩⟩

end Papers.arxiv_2106_11710

end
