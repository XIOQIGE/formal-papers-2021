module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Draper, "Quantum Computers Can
   Find Quadratic Nonresidues in Deterministic Polynomial Time", arXiv:2106.03991,
   https://arxiv.org/abs/2106.03991. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03991.QuadraticResidues
public import Papers.arxiv_2106_03991.GroverInversion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Amplitude Amplification for Quadratic Nonresidues

Formalizes Section 4 (`main.tex`, lines 250–342) and the
amplitude-length verification of Section 5.2 (`main.tex:406-418`) of Thomas G. Draper,
*Quantum Computers Can Find Quadratic Nonresidues in Deterministic Polynomial Time*
(`arXiv:2106.03991`).

## Main definitions

* `Papers.arxiv_2106_03991.qnrBitWidth`, `qnrSpaceSize`: the least `n` with `2 ^ n > p` and
  `N = 2 ^ n` (`main.tex:252`).
* `Papers.arxiv_2106_03991.rotationCos`, `rotationAngle`: `1 - N / (p - 1)` and
  `θ = arccos(1 - N / (p - 1))` (Equation `\eqref{theta}`, `main.tex:312-315`).
* `Papers.arxiv_2106_03991.isQnrLt`: indicator `f(x) = [J(x | p) = -1 ∧ x < p]`
  (`main.tex:371-375`).
* `Papers.arxiv_2106_03991.qnrPhase`, `qnrRotatedState`, `qnrFinalState`: the complex phase
  `e^{i θ f(x) (1 - 2 x_0)}`, the rotated state before inversion, and the final state after
  inversion about the mean (`main.tex:326-341, 396-408`).

## Main results

* `qnrBitWidth_spec`, `half_spaceSize_lt_prime`, `spaceSize_le_two_mul_pred`: size bounds
  `N / 2 < p < N ≤ 2 (p - 1)` for every prime `p ≡ 1 [MOD 4]`.
* `rotationCos_unique_mean_eq`: uniqueness of `a = 1 - N / (p - 1)` (`main.tex:308-310`).
* `cos_rotationAngle`, `sin_rotationAngle`: exact formulas for `cos θ` and `sin θ`
  (`main.tex:320-325`).
* `exp_I_rotationAngle_isAlgebraic`: `e^{i θ}` is algebraic over `ℚ` (relating to `main.tex:354`).
* `amplitudeMean_qnrRotatedState`: the mean after complex rotation is `1 / (2 √N)`
  (`main.tex:329`).
* `qnrFinalState_apply`, `qnrFinalState_apply_even_qnr`, `qnrFinalState_apply_odd_qnr`,
  `qnrFinalState_apply_not_qnr`: exact final amplitudes (`main.tex:330-334, 400, 407`).
* `norm_sq_qnrFinalState_of_qnr`, `measureProb_qnrFinalState_qnrSet`,
  `measureProb_qnrFinalState_qr_eq_zero`: every quadratic nonresidue has observation probability
  `2 / (p - 1)`, their probabilities sum to `1`, and every non-nonresidue (including every
  quadratic residue) has probability `0` (`main.tex:336-341, 409-418`).
* `example_p41_*`: complete verification of the `p = 41, N = 64` example (`main.tex:263-305`).
-/

public section

namespace Papers.arxiv_2106_03991

open Cslib.Quantum Cslib.BitString Finset

/-! ### Bit-width, space size, and rotation angle -/

/-- The least integer `n` such that `2 ^ n > p` (`main.tex:252`). -/
def qnrBitWidth (p : ℕ) : ℕ :=
  Nat.size p

/-- `qnrBitWidth p` equals `Nat.size p`. -/
theorem qnrBitWidth_eq_size (p : ℕ) : qnrBitWidth p = Nat.size p := by
  rfl

/-- The search-space dimension `N = 2 ^ n` (`main.tex:252`). -/
def qnrSpaceSize (p : ℕ) : ℕ :=
  2 ^ qnrBitWidth p

/-- Exact power-of-two formula for `qnrSpaceSize p`. -/
theorem qnrSpaceSize_eq_two_pow (p : ℕ) : qnrSpaceSize p = 2 ^ qnrBitWidth p := by
  rfl

/-- `qnrBitWidth p` is strictly greater in power of `2` than `p`, and minimal with that property. -/
theorem qnrBitWidth_spec (p : ℕ) :
    p < 2 ^ qnrBitWidth p ∧ ∀ m : ℕ, p < 2 ^ m → qnrBitWidth p ≤ m :=
  ⟨Nat.lt_size_self p, fun _ hm ↦ Nat.size_le.mpr hm⟩

/-- `p < qnrSpaceSize p` for every `p`. -/
theorem prime_lt_spaceSize (p : ℕ) : p < qnrSpaceSize p :=
  (qnrBitWidth_spec p).1

/-- For any prime `p` with `p % 4 = 1`, we have `p ≥ 5` and `qnrBitWidth p ≥ 3`. -/
theorem three_le_qnrBitWidth {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    3 ≤ qnrBitWidth p := by
  have hp5 : 5 ≤ p := by
    have := hp.out.two_le
    omega
  by_contra hlt
  have hle : qnrBitWidth p ≤ 2 := by omega
  have h1 : p < 2 ^ qnrBitWidth p := prime_lt_spaceSize p
  have h2 : 2 ^ qnrBitWidth p ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
  omega

/-- For any prime `p ≡ 1 [MOD 4]`, `N / 2 < p` (`main.tex:368`). -/
theorem half_spaceSize_lt_prime {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    qnrSpaceSize p / 2 < p := by
  have h3 : 3 ≤ qnrBitWidth p := three_le_qnrBitWidth hp4
  have hprev : 2 ^ (qnrBitWidth p - 1) ≤ p := by
    by_contra hlt
    push Not at hlt
    have := (qnrBitWidth_spec p).2 (qnrBitWidth p - 1) hlt
    omega
  have hdiv : qnrSpaceSize p / 2 = 2 ^ (qnrBitWidth p - 1) := by
    rw [qnrSpaceSize]
    have hpow : 2 ^ qnrBitWidth p = 2 * 2 ^ (qnrBitWidth p - 1) := by
      conv_lhs => rw [show qnrBitWidth p = (qnrBitWidth p - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    rw [hpow, Nat.mul_div_cancel_left _ (by norm_num)]
  have heven : 2 ∣ 2 ^ (qnrBitWidth p - 1) := by
    have hpos : 1 ≤ qnrBitWidth p - 1 := by omega
    rw [show qnrBitWidth p - 1 = (qnrBitWidth p - 2) + 1 by omega, pow_succ]
    exact dvd_mul_left 2 _
  have hne : 2 ^ (qnrBitWidth p - 1) ≠ p := by
    intro heq
    rw [heq] at heven
    omega
  omega

/-- For any prime `p ≡ 1 [MOD 4]`, `N ≤ 2 * (p - 1)` (equality holds for Fermat primes such as
`p = 5` and `p = 17`). -/
theorem spaceSize_le_two_mul_pred {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    qnrSpaceSize p ≤ 2 * (p - 1) := by
  have h3 : 3 ≤ qnrBitWidth p := three_le_qnrBitWidth hp4
  have hhalf : qnrSpaceSize p / 2 < p := half_spaceSize_lt_prime hp4
  have heven : 2 ∣ qnrSpaceSize p := by
    rw [qnrSpaceSize, show qnrBitWidth p = (qnrBitWidth p - 1) + 1 by omega, pow_succ]
    exact dvd_mul_left 2 _
  omega

/-- The cosine parameter `a = 1 - N / (p - 1)` (`main.tex:310`). -/
noncomputable def rotationCos (p : ℕ) : ℝ :=
  1 - (qnrSpaceSize p : ℝ) / ((p : ℝ) - 1)

/-- Equation `\eqref{theta}` (`main.tex:312-315`): the rotation angle
`θ = arccos(1 - 2 ^ n / (p - 1))`. -/
noncomputable def rotationAngle (p : ℕ) : ℝ :=
  Real.arccos (rotationCos p)

/-- Characterization of `rotationAngle p` as `Real.arccos (rotationCos p)`. -/
theorem rotationAngle_eq_arccos (p : ℕ) : rotationAngle p = Real.arccos (rotationCos p) := by
  rfl

/-- Section 4.2 (`main.tex:308-310`): `a = 1 - N / (p - 1)` is the unique real solution of
`a * ((p - 1) / 2) + 1 * (N - (p - 1) / 2) = N / 2`. -/
theorem rotationCos_unique_mean_eq {p : ℕ} (hp : 1 < p) (a : ℝ) :
    a * (((p : ℝ) - 1) / 2) + 1 * ((qnrSpaceSize p : ℝ) - ((p : ℝ) - 1) / 2) =
      (1 / 2 : ℝ) * (qnrSpaceSize p : ℝ) ↔ a = rotationCos p := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    linarith
  constructor
  · intro h
    rw [rotationCos]
    field_simp [hp1] at h ⊢
    linarith
  · rintro rfl
    rw [rotationCos]
    field_simp [hp1]
    ring

/-- For every prime `p ≡ 1 [MOD 4]`, `rotationCos p ∈ [-1, 1]`. -/
theorem rotationCos_mem_Icc {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    -1 ≤ rotationCos p ∧ rotationCos p ≤ 1 := by
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hle : (qnrSpaceSize p : ℝ) ≤ 2 * ((p : ℝ) - 1) := by
    have h := spaceSize_le_two_mul_pred hp4
    have h' : (qnrSpaceSize p : ℝ) ≤ (2 * (p - 1) : ℕ) := by exact_mod_cast h
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    simpa [Nat.cast_mul, hsub] using h'
  rw [rotationCos]
  constructor
  · have hdiv : (qnrSpaceSize p : ℝ) / ((p : ℝ) - 1) ≤ 2 := (div_le_iff₀ hp1).mpr hle
    linarith
  · have hdiv : (0 : ℝ) ≤ (qnrSpaceSize p : ℝ) / ((p : ℝ) - 1) := by positivity
    linarith

/-- Section 4.3 (`main.tex:321`): `cos θ = 1 - N / (p - 1)`. -/
theorem cos_rotationAngle {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    Real.cos (rotationAngle p) = 1 - (qnrSpaceSize p : ℝ) / ((p : ℝ) - 1) := by
  have hIcc := rotationCos_mem_Icc hp4
  exact Real.cos_arccos hIcc.1 hIcc.2

/-- Section 4.3 (`main.tex:322-324`):
`sin θ = √(N * (2 * p - 2 - N)) / (p - 1)`. -/
theorem sin_rotationAngle {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    Real.sin (rotationAngle p) =
      Real.sqrt ((qnrSpaceSize p : ℝ) * (2 * (p : ℝ) - 2 - (qnrSpaceSize p : ℝ))) /
        ((p : ℝ) - 1) := by
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hnonneg : (0 : ℝ) ≤ (qnrSpaceSize p : ℝ) * (2 * (p : ℝ) - 2 - (qnrSpaceSize p : ℝ)) := by
    have h := spaceSize_le_two_mul_pred hp4
    have h' : (qnrSpaceSize p : ℝ) ≤ (2 * (p - 1) : ℕ) := by exact_mod_cast h
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have h2 : (qnrSpaceSize p : ℝ) ≤ 2 * (p : ℝ) - 2 := by
      have : ((2 * (p - 1) : ℕ) : ℝ) = 2 * (p : ℝ) - 2 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, hsub]; ring
      linarith
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  rw [rotationAngle, Real.sin_arccos, rotationCos]
  have halg : 1 - (1 - (qnrSpaceSize p : ℝ) / ((p : ℝ) - 1)) ^ 2 =
      (qnrSpaceSize p : ℝ) * (2 * (p : ℝ) - 2 - (qnrSpaceSize p : ℝ)) / ((p : ℝ) - 1) ^ 2 := by
    field_simp [hp1.ne']
    ring
  rw [halg, Real.sqrt_div hnonneg, Real.sqrt_sq hp1.le]

/-- Section 5.1 (`main.tex:354`): `e^{i θ}` is algebraic over `ℚ`, as a root of
`X^2 - 2 (1 - N / (p - 1)) X + 1 ∈ ℚ[X]`. -/
theorem exp_I_rotationAngle_isAlgebraic {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    IsAlgebraic ℚ (Complex.exp (Complex.I * (rotationAngle p : ℂ))) := by
  let q : ℚ := 2 * (1 - (qnrSpaceSize p : ℚ) / ((p : ℚ) - 1))
  let P : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C q * Polynomial.X + 1
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : Polynomial ℚ ↦ f.coeff 2) h0
    simp [P, Polynomial.coeff_one] at hcoeff
  refine ⟨P, hPne, ?_⟩
  have hcos := cos_rotationAngle hp4
  have hq_cast : (algebraMap ℚ ℂ q) = 2 * (Real.cos (rotationAngle p) : ℂ) := by
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have : 5 ≤ p := by have := hp.out.two_le; omega
      have : (5 : ℝ) ≤ p := by exact_mod_cast this
      linarith
    rw [hcos]
    simp only [q, map_mul, map_sub, map_div₀, map_one, map_natCast, map_ofNat]
    push_cast
    rfl
  have hexp : Complex.exp (Complex.I * (rotationAngle p : ℂ)) =
      (Real.cos (rotationAngle p) : ℂ) + Complex.I * (Real.sin (rotationAngle p) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have htrig : ((Real.cos (rotationAngle p) : ℂ)) ^ 2 +
      ((Real.sin (rotationAngle p) : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (rotationAngle p)
  simp only [P, Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.eval₂_one, hq_cast, hexp]
  linear_combination (Real.sin (rotationAngle p) : ℂ) ^ 2 * Complex.I_sq - htrig

/-! ### Indicator function, rotated state, and final state -/

/-- Section 5.2 (`main.tex:371-375`): the indicator `f(x) = [J(x | p) = -1 ∧ x < p]`. -/
def isQnrLt (p x : ℕ) : Bool :=
  decide (jacobiSym (x : ℤ) p = -1 ∧ x < p)

/-- Equivalent Boolean characterization of `isQnrLt p x` using `J(x | p) < 0` (since the Jacobi
symbol takes values in `{-1, 0, 1}`). -/
theorem isQnrLt_eq_decide_lt_zero (p x : ℕ) :
    isQnrLt p x = (decide (jacobiSym (x : ℤ) p < 0) && decide (x < p)) := by
  rw [isQnrLt, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq]
  rcases jacobiSym.trichotomy (x : ℤ) p with h | h | h <;> omega

/-- On a prime `p`, `isQnrLt p x = true` iff `x ∈ qnrFinset p`. -/
theorem isQnrLt_eq_true_iff {p : ℕ} [hp : Fact p.Prime] (x : ℕ) :
    isQnrLt p x = true ↔ x ∈ qnrFinset p := by
  simp only [isQnrLt, decide_eq_true_eq, mem_qnrFinset_iff,
    ← jacobiSym.legendreSym.to_jacobiSym]
  constructor
  · rintro ⟨hleg, hlt⟩
    refine ⟨?_, hlt, hleg⟩
    by_contra h0
    have hx0 : x = 0 := by omega
    rw [hx0, Nat.cast_zero, legendreSym.at_zero] at hleg
    omega
  · rintro ⟨_, hlt, hleg⟩
    exact ⟨hleg, hlt⟩

/-- The complex phase factor `e^{i θ f(x) (1 - 2 x_0)}` from Algorithm 1 (`main.tex:396`). -/
noncomputable def qnrPhase (p : ℕ) (x : Fin (qnrBitWidth p) → Bool) : ℂ :=
  let k := (equivFin (qnrBitWidth p) x : ℕ)
  let f : ℤ := if isQnrLt p k then 1 else 0
  let x0 : ℤ := if h : 0 < qnrBitWidth p then (if x ⟨0, h⟩ then 1 else 0) else 0
  Complex.exp (Complex.I * (rotationAngle p : ℂ) * ((f * (1 - 2 * x0) : ℤ) : ℂ))

/-- The quantum state after complex phase rotation (Algorithm 1 Step 6 / Section 4.3,
`main.tex:326-327, 398`):
`(1 / √N) ∑_{x=0}^{N-1} e^{i θ f(x) (1 - 2 x_0)} |x⟩`. -/
noncomputable def qnrRotatedState (p : ℕ) : Qubits (qnrBitWidth p) :=
  WithLp.toLp 2 fun x : Fin (qnrBitWidth p) → Bool ↦
    (((Real.sqrt (qnrSpaceSize p))⁻¹ : ℝ) : ℂ) * qnrPhase p x

/-- Coordinate formula for `qnrRotatedState p`. -/
theorem qnrRotatedState_apply (p : ℕ) (x : Fin (qnrBitWidth p) → Bool) :
    (qnrRotatedState p).ofLp x =
      (((Real.sqrt (qnrSpaceSize p))⁻¹ : ℝ) : ℂ) * qnrPhase p x := by
  rfl

/-- Factorization of `qnrPhase p x` into Steps 4 and 5 of Algorithm 1 (`main.tex:393-396`):
rotation by `-2 * θ` on odd QNRs `< p`, followed by rotation by `θ` on all QNRs `< p`. -/
theorem qnrPhase_eq_step5_mul_step4 (p : ℕ) (hpos : 0 < qnrBitWidth p)
    (x : Fin (qnrBitWidth p) → Bool) :
    (if isQnrLt p (equivFin (qnrBitWidth p) x : ℕ) then
        Complex.exp (Complex.I * (rotationAngle p : ℂ)) else 1) *
      (if isQnrLt p (equivFin (qnrBitWidth p) x : ℕ) && x ⟨0, hpos⟩ then
        Complex.exp (Complex.I * ((-2 * rotationAngle p : ℝ) : ℂ)) else 1) =
      qnrPhase p x := by
  simp only [qnrPhase, hpos, ↓reduceDIte]
  cases hf : isQnrLt p (equivFin (qnrBitWidth p) x : ℕ) <;> cases hx0 : x ⟨0, hpos⟩
  · simp
  · simp
  · simp
  · simp only [Bool.and_self, ↓reduceIte, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- The final quantum state after inversion about the mean (Algorithm 1 Step 7 / Section 4.3,
`main.tex:330-334, 400`). -/
noncomputable def qnrFinalState (p : ℕ) : Qubits (qnrBitWidth p) :=
  invertAboutMean (qnrBitWidth p) (qnrRotatedState p)

/-- Characterization of `qnrFinalState p` as `invertAboutMean` applied to `qnrRotatedState p`. -/
theorem qnrFinalState_eq_invertAboutMean (p : ℕ) :
    qnrFinalState p = invertAboutMean (qnrBitWidth p) (qnrRotatedState p) := by
  rfl

/-- Explicit phase value on an even quadratic nonresidue `< p`: `e^{i θ} = cos θ + i sin θ`. -/
theorem qnrPhase_of_even_qnr {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (x : Fin (qnrBitWidth p) → Bool)
    (hx : (equivFin (qnrBitWidth p) x : ℕ) ∈ evenQnrFinset p) :
    qnrPhase p x = Complex.exp (Complex.I * (rotationAngle p : ℂ)) := by
  have hpos : 0 < qnrBitWidth p := by have := three_le_qnrBitWidth hp4; omega
  have hmem := mem_evenQnrFinset_iff.mp hx
  have hf : isQnrLt p (equivFin (qnrBitWidth p) x : ℕ) = true :=
    (isQnrLt_eq_true_iff _).mpr hmem.1
  have hx0 : x ⟨0, hpos⟩ = false := by
    rw [← testBit_equivFin x ⟨0, hpos⟩, Nat.testBit_zero]
    rcases hmem.2 with ⟨k, hk⟩
    simp [hk]
    omega
  simp only [qnrPhase, hf, ↓reduceIte, hpos, ↓reduceDIte, hx0, Bool.false_eq_true]
  norm_num

/-- Explicit phase value on an odd quadratic nonresidue `< p`: `e^{-i θ} = cos θ - i sin θ`. -/
theorem qnrPhase_of_odd_qnr {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (x : Fin (qnrBitWidth p) → Bool)
    (hx : (equivFin (qnrBitWidth p) x : ℕ) ∈ oddQnrFinset p) :
    qnrPhase p x = Complex.exp (-(Complex.I * (rotationAngle p : ℂ))) := by
  have hpos : 0 < qnrBitWidth p := by have := three_le_qnrBitWidth hp4; omega
  have hmem := mem_oddQnrFinset_iff.mp hx
  have hf : isQnrLt p (equivFin (qnrBitWidth p) x : ℕ) = true :=
    (isQnrLt_eq_true_iff _).mpr hmem.1
  have hx0 : x ⟨0, hpos⟩ = true := by
    rw [← testBit_equivFin x ⟨0, hpos⟩, Nat.testBit_zero]
    rcases hmem.2 with ⟨k, hk⟩
    simp [hk]
  simp only [qnrPhase, hf, ↓reduceIte, hpos, ↓reduceDIte, hx0]
  congr 1
  norm_num

/-- Explicit phase value on any non-nonresidue (including `0`, quadratic residues, and `≥ p`):
phase is `1`. -/
theorem qnrPhase_of_not_qnr {p : ℕ} [hp : Fact p.Prime]
    (x : Fin (qnrBitWidth p) → Bool)
    (hx : (equivFin (qnrBitWidth p) x : ℕ) ∉ qnrFinset p) :
    qnrPhase p x = 1 := by
  have hf : isQnrLt p (equivFin (qnrBitWidth p) x : ℕ) = false := by
    cases h : isQnrLt p (equivFin (qnrBitWidth p) x : ℕ)
    · rfl
    · exact absurd ((isQnrLt_eq_true_iff _).mp h) hx
  simp [qnrPhase, hf]

/-- Section 4.3 (`main.tex:327`): rotated amplitude of an even QNR is
`(1 / √N) * (cos θ + i sin θ)`. -/
theorem qnrRotatedState_apply_even_qnr {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (x : Fin (qnrBitWidth p) → Bool)
    (hx : (equivFin (qnrBitWidth p) x : ℕ) ∈ evenQnrFinset p) :
    (qnrRotatedState p).ofLp x =
      (((Real.sqrt (qnrSpaceSize p))⁻¹ : ℝ) : ℂ) *
        ((Real.cos (rotationAngle p) : ℂ) + Complex.I * (Real.sin (rotationAngle p) : ℂ)) := by
  simp only [qnrRotatedState, PiLp.toLp_apply, qnrPhase_of_even_qnr hp4 x hx]
  congr 1
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- Section 4.3 (`main.tex:327`): rotated amplitude of an odd QNR is
`(1 / √N) * (cos θ - i sin θ)`. -/
theorem qnrRotatedState_apply_odd_qnr {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (x : Fin (qnrBitWidth p) → Bool)
    (hx : (equivFin (qnrBitWidth p) x : ℕ) ∈ oddQnrFinset p) :
    (qnrRotatedState p).ofLp x =
      (((Real.sqrt (qnrSpaceSize p))⁻¹ : ℝ) : ℂ) *
        ((Real.cos (rotationAngle p) : ℂ) - Complex.I * (Real.sin (rotationAngle p) : ℂ)) := by
  simp only [qnrRotatedState, PiLp.toLp_apply, qnrPhase_of_odd_qnr hp4 x hx]
  congr 1
  rw [show -(Complex.I * (rotationAngle p : ℂ)) = (-(rotationAngle p : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- Section 4.3 (`main.tex:329`): the amplitude mean after rotating even QNRs by `θ` and odd
QNRs by `-θ` is exactly `1 / (2 √N)`. -/
theorem amplitudeMean_qnrRotatedState {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    amplitudeMean (qnrRotatedState p) = (2 * (Real.sqrt (qnrSpaceSize p) : ℂ))⁻¹ := by
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  have hodd : p ≠ 2 := by omega
  have hNpos : 0 < qnrSpaceSize p := by rw [qnrSpaceSize]; positivity
  have hNne : ((qnrSpaceSize p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hqnr_sub : qnrFinset p ⊆ Finset.range (qnrSpaceSize p) := by
    intro k hk
    exact Finset.mem_range.mpr (lt_trans (mem_qnrFinset_iff.mp hk).2.1 (prime_lt_spaceSize p))
  -- Rewrite the sum over `Fin n → Bool` as a sum over `Finset.range N`.
  let φ : ℕ → ℂ := fun k ↦
    if h : k < qnrSpaceSize p then qnrPhase p ((equivFin (qnrBitWidth p)).symm ⟨k, h⟩) else 0
  have hsum_phase : (∑ x : Fin (qnrBitWidth p) → Bool, qnrPhase p x) =
      ∑ k ∈ Finset.range (qnrSpaceSize p), φ k := by
    rw [Fintype.sum_equiv (equivFin (qnrBitWidth p)) (fun x ↦ qnrPhase p x)
      (fun j ↦ qnrPhase p ((equivFin (qnrBitWidth p)).symm j)) (fun x ↦ by simp)]
    refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr j.2
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
    · intro j _
      have hj : j.val < qnrSpaceSize p := j.2
      simp [φ, hj]
  have hsum_val : (∑ k ∈ Finset.range (qnrSpaceSize p), φ k) = ((qnrSpaceSize p : ℂ) / 2) := by
    have hsplit1 : Finset.range (qnrSpaceSize p) =
        qnrFinset p ∪ (Finset.range (qnrSpaceSize p) \ qnrFinset p) :=
      (Finset.union_sdiff_of_subset hqnr_sub).symm
    rw [hsplit1, Finset.sum_union disjoint_sdiff_self_right]
    conv_lhs =>
      arg 1
      rw [← union_evenQnrFinset_oddQnrFinset, Finset.sum_union disjoint_evenQnrFinset_oddQnrFinset]
    have heven_sum : ∑ k ∈ evenQnrFinset p, φ k =
        ((evenQnrFinset p).card : ℂ) * Complex.exp (Complex.I * (rotationAngle p : ℂ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < qnrSpaceSize p := Finset.mem_range.mp
        (hqnr_sub (mem_evenQnrFinset_iff.mp hk).1)
      simp only [φ, hklt, ↓reduceDIte]
      refine qnrPhase_of_even_qnr hp4 _ ?_
      simpa using hk
    have hodd_sum : ∑ k ∈ oddQnrFinset p, φ k =
        ((oddQnrFinset p).card : ℂ) * Complex.exp (-(Complex.I * (rotationAngle p : ℂ))) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < qnrSpaceSize p := Finset.mem_range.mp
        (hqnr_sub (mem_oddQnrFinset_iff.mp hk).1)
      simp only [φ, hklt, ↓reduceDIte]
      refine qnrPhase_of_odd_qnr hp4 _ ?_
      simpa using hk
    have hrest_sum : ∑ k ∈ Finset.range (qnrSpaceSize p) \ qnrFinset p, φ k =
        ((qnrSpaceSize p - (p - 1) / 2 : ℕ) : ℂ) := by
      have hcard : (Finset.range (qnrSpaceSize p) \ qnrFinset p).card =
          qnrSpaceSize p - (p - 1) / 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hqnr_sub, Finset.card_range,
          card_qnrFinset hodd]
      rw [← hcard, ← mul_one ((Finset.range (qnrSpaceSize p) \ qnrFinset p).card : ℂ),
        ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hklt, hknot⟩ := Finset.mem_sdiff.mp hk
      have hklt' : k < qnrSpaceSize p := Finset.mem_range.mp hklt
      simp only [φ, hklt', ↓reduceDIte]
      refine qnrPhase_of_not_qnr _ ?_
      simpa using hknot
    rw [heven_sum, hodd_sum, hrest_sum, card_evenQnrFinset hp4, card_oddQnrFinset hp4]
    have hpair : Complex.exp (Complex.I * (rotationAngle p : ℂ)) +
        Complex.exp (-(Complex.I * (rotationAngle p : ℂ))) =
        2 * (Real.cos (rotationAngle p) : ℂ) := by
      rw [mul_comm Complex.I,
        show -((rotationAngle p : ℂ) * Complex.I) = (-(rotationAngle p : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos]
      ring
    have h4 : (((p - 1) / 4 : ℕ) : ℂ) = ((p : ℂ) - 1) / 4 := by
      have hdvd : 4 * ((p - 1) / 4) = p - 1 := by omega
      have hc : (4 : ℂ) * (((p - 1) / 4 : ℕ) : ℂ) = (p : ℂ) - 1 := by
        have h1 : ((4 * ((p - 1) / 4) : ℕ) : ℂ) = ((p - 1 : ℕ) : ℂ) := by exact_mod_cast hdvd
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h1
        exact h1
      linear_combination hc / 4
    have h2 : (((p - 1) / 2 : ℕ) : ℂ) = ((p : ℂ) - 1) / 2 := by
      have hdvd : 2 * ((p - 1) / 2) = p - 1 := by omega
      have hc : (2 : ℂ) * (((p - 1) / 2 : ℕ) : ℂ) = (p : ℂ) - 1 := by
        have h1 : ((2 * ((p - 1) / 2) : ℕ) : ℂ) = ((p - 1 : ℕ) : ℂ) := by exact_mod_cast hdvd
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h1
        exact h1
      linear_combination hc / 2
    have hsub : ((qnrSpaceSize p - (p - 1) / 2 : ℕ) : ℂ) =
        (qnrSpaceSize p : ℂ) - ((p : ℂ) - 1) / 2 := by
      have hle : (p - 1) / 2 ≤ qnrSpaceSize p := by
        have := prime_lt_spaceSize p; omega
      rw [Nat.cast_sub hle, h2]
    have hcos_c : (Real.cos (rotationAngle p) : ℂ) =
        1 - (qnrSpaceSize p : ℂ) / ((p : ℂ) - 1) := by
      rw [cos_rotationAngle hp4]
      push_cast
      rfl
    have hp1 : (p : ℂ) - 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      linarith
    calc (((p - 1) / 4 : ℕ) : ℂ) * Complex.exp (Complex.I * (rotationAngle p : ℂ)) +
          (((p - 1) / 4 : ℕ) : ℂ) * Complex.exp (-(Complex.I * (rotationAngle p : ℂ))) +
          ((qnrSpaceSize p - (p - 1) / 2 : ℕ) : ℂ)
        = (((p - 1) / 4 : ℕ) : ℂ) * (Complex.exp (Complex.I * (rotationAngle p : ℂ)) +
            Complex.exp (-(Complex.I * (rotationAngle p : ℂ)))) +
            ((qnrSpaceSize p - (p - 1) / 2 : ℕ) : ℂ) := by ring
      _ = ((p : ℂ) - 1) / 4 * (2 * (1 - (qnrSpaceSize p : ℂ) / ((p : ℂ) - 1))) +
            ((qnrSpaceSize p : ℂ) - ((p : ℂ) - 1) / 2) := by rw [hpair, h4, hcos_c, hsub]
      _ = (qnrSpaceSize p : ℂ) / 2 := by field_simp [hp1]; ring
  rw [amplitudeMean_eq_inv_mul_sum]
  simp only [qnrRotatedState, PiLp.toLp_apply, ← Finset.mul_sum, hsum_phase, hsum_val]
  rw [show ((2 ^ qnrBitWidth p : ℕ) : ℂ) = (qnrSpaceSize p : ℂ) from rfl]
  push_cast
  have hsne : (Real.sqrt (qnrSpaceSize p) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (qnrSpaceSize p) := Real.sqrt_pos.mpr (by exact_mod_cast hNpos)
    exact_mod_cast this.ne'
  field_simp [hNne, hsne]

/-- Algorithm 1 Step 7 (`main.tex:400`): every basis state `|x⟩` has final amplitude
`(1 / √N) * (1 - e^{i θ f(x) (1 - 2 x_0)})`. -/
theorem qnrFinalState_apply {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (x : Fin (qnrBitWidth p) → Bool) :
    (qnrFinalState p).ofLp x =
      (((Real.sqrt (qnrSpaceSize p))⁻¹ : ℝ) : ℂ) * (1 - qnrPhase p x) := by
  rw [qnrFinalState, invertAboutMean_apply, amplitudeMean_qnrRotatedState hp4]
  simp only [qnrRotatedState, PiLp.toLp_apply]
  have hsne : (Real.sqrt (qnrSpaceSize p) : ℂ) ≠ 0 := by
    have hNpos : 0 < qnrSpaceSize p := by rw [qnrSpaceSize]; positivity
    have : 0 < Real.sqrt (qnrSpaceSize p) := Real.sqrt_pos.mpr (by exact_mod_cast hNpos)
    exact_mod_cast this.ne'
  push_cast
  field_simp [hsne]

/-- Section 4.3 (`main.tex:333`): after inversion about the mean, every even quadratic nonresidue
has amplitude `√N / (p - 1) - i √(2p - 2 - N) / (p - 1)`. -/
theorem qnrFinalState_apply_even_qnr {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (x : Fin (qnrBitWidth p) → Bool)
    (hx : (equivFin (qnrBitWidth p) x : ℕ) ∈ evenQnrFinset p) :
    (qnrFinalState p).ofLp x =
      ((Real.sqrt (qnrSpaceSize p) / ((p : ℝ) - 1) : ℝ) : ℂ) -
        Complex.I *
          ((Real.sqrt (2 * (p : ℝ) - 2 - (qnrSpaceSize p : ℝ)) / ((p : ℝ) - 1) : ℝ) : ℂ) := by
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  have hNpos : (0 : ℝ) < (qnrSpaceSize p : ℝ) := by
    have : 0 < qnrSpaceSize p := by rw [qnrSpaceSize]; positivity
    exact_mod_cast this
  have hDnn : (0 : ℝ) ≤ 2 * (p : ℝ) - 2 - (qnrSpaceSize p : ℝ) := by
    have h := spaceSize_le_two_mul_pred hp4
    have h' : (qnrSpaceSize p : ℝ) ≤ (2 * (p - 1) : ℕ) := by exact_mod_cast h
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have : ((2 * (p - 1) : ℕ) : ℝ) = 2 * (p : ℝ) - 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hsub]; ring
    linarith
  have hspos : 0 < Real.sqrt (qnrSpaceSize p) := Real.sqrt_pos.mpr hNpos
  rw [qnrFinalState_apply hp4 x, qnrPhase_of_even_qnr hp4 x hx, mul_comm Complex.I,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_rotationAngle hp4, sin_rotationAngle hp4, Real.sqrt_mul hNpos.le]
  have hsq : Real.sqrt (qnrSpaceSize p) * Real.sqrt (qnrSpaceSize p) = (qnrSpaceSize p : ℝ) :=
    Real.mul_self_sqrt hNpos.le
  have hsne : (Real.sqrt (qnrSpaceSize p) : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
  have hp1 : ((p : ℂ) - 1) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hsq_c : (Real.sqrt (qnrSpaceSize p) : ℂ) ^ 2 = (qnrSpaceSize p : ℂ) := by
    exact_mod_cast Real.sq_sqrt hNpos.le
  push_cast
  field_simp [hsne, hp1]
  linear_combination -hsq_c

/-- Section 4.3 (`main.tex:333`): after inversion about the mean, every odd quadratic nonresidue
has amplitude `√N / (p - 1) + i √(2p - 2 - N) / (p - 1)`. -/
theorem qnrFinalState_apply_odd_qnr {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (x : Fin (qnrBitWidth p) → Bool)
    (hx : (equivFin (qnrBitWidth p) x : ℕ) ∈ oddQnrFinset p) :
    (qnrFinalState p).ofLp x =
      ((Real.sqrt (qnrSpaceSize p) / ((p : ℝ) - 1) : ℝ) : ℂ) +
        Complex.I *
          ((Real.sqrt (2 * (p : ℝ) - 2 - (qnrSpaceSize p : ℝ)) / ((p : ℝ) - 1) : ℝ) : ℂ) := by
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  have hNpos : (0 : ℝ) < (qnrSpaceSize p : ℝ) := by
    have : 0 < qnrSpaceSize p := by rw [qnrSpaceSize]; positivity
    exact_mod_cast this
  have hspos : 0 < Real.sqrt (qnrSpaceSize p) := Real.sqrt_pos.mpr hNpos
  rw [qnrFinalState_apply hp4 x, qnrPhase_of_odd_qnr hp4 x hx,
    show -(Complex.I * (rotationAngle p : ℂ)) = (-(rotationAngle p : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, cos_rotationAngle hp4, sin_rotationAngle hp4, Real.sqrt_mul hNpos.le]
  have hsne : (Real.sqrt (qnrSpaceSize p) : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
  have hp1 : ((p : ℂ) - 1) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hsq_c : (Real.sqrt (qnrSpaceSize p) : ℂ) ^ 2 = (qnrSpaceSize p : ℂ) := by
    exact_mod_cast Real.sq_sqrt hNpos.le
  push_cast
  field_simp [hsne, hp1]
  linear_combination -hsq_c

/-- Section 4 (`main.tex:255-256`): after inversion about the mean, every non-nonresidue
(`|0⟩`, quadratic residues, and values `p ≤ x < N`) has amplitude `0`. -/
theorem qnrFinalState_apply_not_qnr {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (x : Fin (qnrBitWidth p) → Bool)
    (hx : (equivFin (qnrBitWidth p) x : ℕ) ∉ qnrFinset p) :
    (qnrFinalState p).ofLp x = 0 := by
  rw [qnrFinalState_apply hp4 x, qnrPhase_of_not_qnr x hx, sub_self, mul_zero]

/-- Section 4.3 & Section 5.2 (`main.tex:336-341, 409-416`): every quadratic nonresidue `< p`
has squared amplitude length `2 / (p - 1)`. -/
theorem norm_sq_qnrFinalState_of_qnr {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (x : Fin (qnrBitWidth p) → Bool)
    (hx : (equivFin (qnrBitWidth p) x : ℕ) ∈ qnrFinset p) :
    ‖(qnrFinalState p).ofLp x‖ ^ 2 = 2 / ((p : ℝ) - 1) := by
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  have hNpos : (0 : ℝ) < (qnrSpaceSize p : ℝ) := by
    have : 0 < qnrSpaceSize p := by rw [qnrSpaceSize]; positivity
    exact_mod_cast this
  have hDnn : (0 : ℝ) ≤ 2 * (p : ℝ) - 2 - (qnrSpaceSize p : ℝ) := by
    have h := spaceSize_le_two_mul_pred hp4
    have h' : (qnrSpaceSize p : ℝ) ≤ (2 * (p - 1) : ℕ) := by exact_mod_cast h
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have : ((2 * (p - 1) : ℕ) : ℝ) = 2 * (p : ℝ) - 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hsub]; ring
    linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hnorm_formula (a b : ℝ) : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hnorm_sub (a b : ℝ) : ‖(a : ℂ) - Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [show (a : ℂ) - Complex.I * (b : ℂ) = (a : ℂ) + Complex.I * ((-b : ℝ) : ℂ) by
      push_cast; ring, hnorm_formula, neg_sq]
  rw [← union_evenQnrFinset_oddQnrFinset, Finset.mem_union] at hx
  rcases hx with he | ho
  · rw [qnrFinalState_apply_even_qnr hp4 x he, hnorm_sub, div_pow, div_pow,
      Real.sq_sqrt hNpos.le, Real.sq_sqrt hDnn]
    field_simp [hp1]
    ring
  · rw [qnrFinalState_apply_odd_qnr hp4 x ho, hnorm_formula, div_pow, div_pow,
      Real.sq_sqrt hNpos.le, Real.sq_sqrt hDnn]
    field_simp [hp1]
    ring

/-- The set of `n`-bit basis states representing quadratic nonresidues in `{1, …, p - 1}`. -/
def qnrBasisSet (p : ℕ) [Fact p.Prime] : Finset (Fin (qnrBitWidth p) → Bool) :=
  Finset.univ.filter fun x ↦ (equivFin (qnrBitWidth p) x : ℕ) ∈ qnrFinset p

/-- Membership characterization for `qnrBasisSet p`. -/
theorem mem_qnrBasisSet_iff {p : ℕ} [Fact p.Prime] {x : Fin (qnrBitWidth p) → Bool} :
    x ∈ qnrBasisSet p ↔ (equivFin (qnrBitWidth p) x : ℕ) ∈ qnrFinset p := by
  simp [qnrBasisSet]

/-- Section 5.2 (`main.tex:418`): the observation probabilities of the `(p - 1) / 2` quadratic
nonresidues sum to `1`. -/
theorem measureProb_qnrFinalState_qnrSet {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    measureProb (qnrFinalState p) (qnrBasisSet p) = 1 := by
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  have hodd : p ≠ 2 := by omega
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hcard : (qnrBasisSet p).card = (p - 1) / 2 := by
    rw [← card_qnrFinset hodd (p := p)]
    refine Finset.card_bij (fun x _ ↦ (equivFin (qnrBitWidth p) x : ℕ)) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h
      exact (equivFin (qnrBitWidth p)).injective (Fin.ext h)
    · intro k hk
      have hklt : k < qnrSpaceSize p :=
        lt_trans (mem_qnrFinset_iff.mp hk).2.1 (prime_lt_spaceSize p)
      refine ⟨(equivFin (qnrBitWidth p)).symm ⟨k, hklt⟩, ?_, by simp⟩
      simp [qnrBasisSet, hk]
  rw [measureProb, Finset.sum_congr rfl fun x hx ↦
    norm_sq_qnrFinalState_of_qnr hp4 x (mem_qnrBasisSet_iff.mp hx),
    Finset.sum_const, nsmul_eq_mul, hcard]
  have h2 : (((p - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
    have hdvd : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hc : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      have h1 : ((2 * ((p - 1) / 2) : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hdvd
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h1
      exact h1
    linarith
  rw [h2]
  field_simp [hp1]

/-- Every quadratic residue modulo `p` (indeed, every non-nonresidue) has observation probability
`0` (confirming that Algorithm 1 Step 8 samples uniformly among quadratic nonresidues, not
quadratic residues; see `README.md` `## Formalization Notes` regarding `main.tex:402`). -/
theorem measureProb_qnrFinalState_qr_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    (x : Fin (qnrBitWidth p) → Bool)
    (hqr : IsQuadraticResidue ((equivFin (qnrBitWidth p) x : ℕ) : ℤ) p) :
    measureProb (qnrFinalState p) {x} = 0 := by
  have hnot : (equivFin (qnrBitWidth p) x : ℕ) ∉ qnrFinset p := by
    intro hmem
    have h1 := (legendreSym_eq_one_iff_isQuadraticResidue _).mpr hqr
    have h2 := (mem_qnrFinset_iff.mp hmem).2.2
    omega
  rw [measureProb, Finset.sum_singleton, qnrFinalState_apply_not_qnr hp4 x hnot]
  simp

/-! ### Section 4.1: Worked Example `p = 41`, `N = 64` -/

/-- Section 4.1 (`main.tex:263-268`): for `p = 41`, `n = 6`, `N = 64`, there are `20` quadratic
nonresidues (`10` even and `10` odd), and `cos θ = -3 / 5`, `sin θ = 4 / 5`. -/
theorem example_p41_parameters :
    qnrBitWidth 41 = 6 ∧ qnrSpaceSize 41 = 64 ∧
      (@qnrFinset 41 ⟨by decide⟩).card = 20 ∧ (@evenQnrFinset 41 ⟨by decide⟩).card = 10 ∧
      (@oddQnrFinset 41 ⟨by decide⟩).card = 10 ∧
      rotationCos 41 = -3 / 5 ∧
      Real.cos (rotationAngle 41) = -3 / 5 ∧
      Real.sin (rotationAngle 41) = 4 / 5 := by
  have hp41 : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hw : qnrBitWidth 41 = 6 := by decide
  have hN : qnrSpaceSize 41 = 64 := by simp [qnrSpaceSize, hw]
  have hcos : rotationCos 41 = -3 / 5 := by
    rw [rotationCos, hN]; norm_num
  have hcosθ : Real.cos (rotationAngle 41) = -3 / 5 := by
    rw [@cos_rotationAngle 41 hp41 (by decide), hN]; norm_num
  have hsinθ : Real.sin (rotationAngle 41) = 4 / 5 := by
    rw [@sin_rotationAngle 41 hp41 (by decide), hN]
    push_cast
    have h1024 : Real.sqrt ((64 : ℝ) * (2 * (41 : ℝ) - 2 - (64 : ℝ))) = 32 := by
      rw [show (64 : ℝ) * (2 * (41 : ℝ) - 2 - (64 : ℝ)) = 32 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h1024]
    norm_num
  refine ⟨hw, hN, ?_, ?_, ?_, hcos, hcosθ, hsinθ⟩
  · exact @card_qnrFinset 41 hp41 (by norm_num)
  · exact @card_evenQnrFinset 41 hp41 (by decide)
  · exact @card_oddQnrFinset 41 hp41 (by decide)

/-- Section 4.1 (`main.tex:278-292`): for `p = 41`, `N = 64`, the rotated amplitudes of even/odd
QNRs are `-3/40 ± i/10`, the rotated mean is `1/16`, every QNR has final observation probability
`1/20`, and every non-QNR has final amplitude `0`. -/
theorem example_p41_amplitudes :
    amplitudeMean (qnrRotatedState 41) = (1 / 16 : ℂ) ∧
      (∀ x : Fin (qnrBitWidth 41) → Bool,
        (equivFin (qnrBitWidth 41) x : ℕ) ∈ @evenQnrFinset 41 ⟨by decide⟩ →
          (qnrRotatedState 41).ofLp x = (-3 / 40 : ℂ) + Complex.I * (1 / 10 : ℂ)) ∧
      (∀ x : Fin (qnrBitWidth 41) → Bool,
        (equivFin (qnrBitWidth 41) x : ℕ) ∈ @oddQnrFinset 41 ⟨by decide⟩ →
          (qnrRotatedState 41).ofLp x = (-3 / 40 : ℂ) - Complex.I * (1 / 10 : ℂ)) ∧
      (∀ x : Fin (qnrBitWidth 41) → Bool,
        (equivFin (qnrBitWidth 41) x : ℕ) ∈ @qnrFinset 41 ⟨by decide⟩ →
          ‖(qnrFinalState 41).ofLp x‖ ^ 2 = (1 / 20 : ℝ)) ∧
      (∀ x : Fin (qnrBitWidth 41) → Bool,
        (equivFin (qnrBitWidth 41) x : ℕ) ∉ @qnrFinset 41 ⟨by decide⟩ →
          (qnrFinalState 41).ofLp x = 0) := by
  have hp41 : Fact (Nat.Prime 41) := ⟨by decide⟩
  obtain ⟨_, hN, _, _, _, _, hcosθ, hsinθ⟩ := example_p41_parameters
  have hsqrt : Real.sqrt (qnrSpaceSize 41) = 8 := by
    rw [hN]
    push_cast
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [@amplitudeMean_qnrRotatedState 41 hp41 (by decide), hsqrt]; norm_num
  · intro x hx
    rw [@qnrRotatedState_apply_even_qnr 41 hp41 (by decide) x hx, hsqrt, hcosθ, hsinθ]
    push_cast; ring
  · intro x hx
    rw [@qnrRotatedState_apply_odd_qnr 41 hp41 (by decide) x hx, hsqrt, hcosθ, hsinθ]
    push_cast; ring
  · intro x hx
    rw [@norm_sq_qnrFinalState_of_qnr 41 hp41 (by decide) x hx]; norm_num
  · intro x hx
    exact @qnrFinalState_apply_not_qnr 41 hp41 (by decide) x hx

end Papers.arxiv_2106_03991
