/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph J. Kearney, Carlos A. Perez-Delgado,
   "Vulnerability of Blockchain Technologies to Quantum Attacks", arXiv:2105.01815,
   https://arxiv.org/abs/2105.01815v1, DOI: https://doi.org/10.1016/j.array.2021.100065. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof-of-Work Quantum Attacks and Grover Search on NP Verifiers

Formalizes the Proof-of-Work (PoW) quantum-mining analysis and NP-verifier Grover search argument
from Joseph J. Kearney and Carlos A. Perez-Delgado, *Vulnerability of Blockchain Technologies to
Quantum Attacks* (`arXiv:2105.01815`, Sections 2.1, 5.1–5.3, and 6):

* **PoW difficulty and 51% quantum clock-speed thresholds** (`main.tex:164, 188, 204`): models
  difficulty $D = (H_r \cdot B) / 2^{32}$ and the equivalent quantum hash rate
  $h_q = 0.04 \cdot s \sqrt{D}$, proving the exact majority-attack threshold
  $s \ge 25 \cdot 2^{16} \sqrt{H_r / B}$, square-root hash-rate scaling, and verified numerical
  bounds for Ethereum (`main.tex:188`) and Litecoin (`main.tex:204`).
* **Multi-solution Grover search and NP-verifiable PoW** (`main.tex:88, 151, 308–310`): extends
  `Cslib.Quantum.run_grover_of_weight` to arbitrary solution counts $1 \le t \le N$, showing that
  $T = \lfloor \pi / (4 \arcsin\sqrt{t/N}) \rfloor \le (\pi / 4)\sqrt{N / t}$ queries succeed with
  total probability $\sin^2((2T + 1)\theta) \ge 1 - t/N$, bridges every language in
  `Cslib.Complexity.NP` to Grover witness search over its $2^{p(|x|)}$ candidate certificates, and
  recalls the BBBV lower bound (`Cslib.Quantum.card_sub_two_le`) confirming that unstructured PoW
  quantum speedup is at most quadratic.

## Main definitions

* `Papers.«arxiv-2105.01815».powDifficulty`: PoW difficulty $D = (H_r \cdot B) / 2^{32}$.
* `Papers.«arxiv-2105.01815».quantumHashRate`: quantum hash rate $h_q = 0.04 \cdot s \sqrt{D}$.
* `Papers.«arxiv-2105.01815».majorityAttackClockThreshold`: clock speed threshold for $h_q \ge H_r$.
* `Papers.«arxiv-2105.01815».groverMarkedProb`: total measurement probability on marked items.
* `Papers.«arxiv-2105.01815».bitsOfFin`: canonical bijection from `Fin (2 ^ m)` to length-`m` bits.

## Main results

* `Papers.«arxiv-2105.01815».quantumHashRate_ge_iff`: exact 51% attack threshold equivalence.
* `Papers.«arxiv-2105.01815».ethereum_difficulty_and_clock_bounds`: Ethereum PoW bounds.
* `Papers.«arxiv-2105.01815».litecoin_difficulty_and_clock_bounds`: Litecoin PoW bounds.
* `Papers.«arxiv-2105.01815».litecoin_clockThreshold_lt_ethereum`: comparative threshold ordering.
* `Papers.«arxiv-2105.01815».grover_multiSolution_success`: multi-target Grover PoW bound.
* `Papers.«arxiv-2105.01815».np_pow_grover_witness_search`: Grover speedup for any `NP` verifier.
* `Papers.«arxiv-2105.01815».pow_quantum_quadratic_lower_bound`: BBBV quadratic optimality.
-/

namespace Papers.arxiv_2105_01815

open Cslib.BitString Cslib.Complexity Cslib.Quantum Finset

/-! ### PoW Difficulty and Quantum 51% Attack Clock-Speed Thresholds -/

/-- Proof-of-Work difficulty $D = \frac{H_r \cdot B}{2^{32}}$ as a function of network hash rate
$H_r$ (in hashes/second) and target block time $B$ (in seconds) (`main.tex:188, 204`). -/
noncomputable def powDifficulty (hashRate blockTime : ℝ) : ℝ :=
  hashRate * blockTime / (2 : ℝ) ^ (32 : ℕ)

/-- Equivalent quantum hash rate $h_q = 0.04 \cdot s \sqrt{D}$ for a quantum attacker operating at
clock speed $s$ (in Hz) against PoW difficulty $D$ (`main.tex:188`). -/
noncomputable def quantumHashRate (clockSpeed difficulty : ℝ) : ℝ :=
  (4 / 100 : ℝ) * clockSpeed * Real.sqrt difficulty

/-- Minimum quantum clock speed $s^* = 25 \cdot 2^{16} \sqrt{H_r / B}$ required for
`quantumHashRate s (powDifficulty H_r B) ≥ H_r` (`main.tex:188, 204`). -/
noncomputable def majorityAttackClockThreshold (hashRate blockTime : ℝ) : ℝ :=
  25 * (2 : ℝ) ^ (16 : ℕ) * Real.sqrt (hashRate / blockTime)

/-- Positivity of `powDifficulty` for positive network hash rate and block time. -/
theorem powDifficulty_pos {hashRate blockTime : ℝ} (hH : 0 < hashRate) (hB : 0 < blockTime) :
    0 < powDifficulty hashRate blockTime := by
  unfold powDifficulty
  positivity

/-- Positivity of `majorityAttackClockThreshold` for positive network hash rate and block time. -/
theorem majorityAttackClockThreshold_pos {hashRate blockTime : ℝ}
    (hH : 0 < hashRate) (hB : 0 < blockTime) :
    0 < majorityAttackClockThreshold hashRate blockTime := by
  unfold majorityAttackClockThreshold
  positivity

/-- Closed-form rewrite of `quantumHashRate` substituted with `powDifficulty`:
$h_q(s, D(H_r, B)) = \frac{s}{25 \cdot 2^{16}} \sqrt{H_r \cdot B}$. -/
theorem quantumHashRate_powDifficulty {hashRate blockTime clockSpeed : ℝ}
    (hH : 0 ≤ hashRate) (hB : 0 ≤ blockTime) :
    quantumHashRate clockSpeed (powDifficulty hashRate blockTime) =
      clockSpeed * Real.sqrt (hashRate * blockTime) / (25 * (2 : ℝ) ^ (16 : ℕ)) := by
  unfold quantumHashRate powDifficulty
  have h2 : (2 : ℝ) ^ (32 : ℕ) = ((2 : ℝ) ^ (16 : ℕ)) ^ 2 := by norm_num
  rw [Real.sqrt_div (mul_nonneg hH hB), h2, Real.sqrt_sq (by positivity)]
  ring

/-- **51% Quantum PoW Attack Threshold (`main.tex:164, 188, 204`)**: for positive network hash rate
$H_r > 0$ and block time $B > 0$, a quantum miner's equivalent hash rate matches or exceeds the
network hash rate ($h_q \ge H_r$) if and only if its clock speed satisfies
$s \ge 25 \cdot 2^{16} \sqrt{H_r / B}$. -/
theorem quantumHashRate_ge_iff {hashRate blockTime clockSpeed : ℝ}
    (hH : 0 < hashRate) (hB : 0 < blockTime) :
    hashRate ≤ quantumHashRate clockSpeed (powDifficulty hashRate blockTime) ↔
      majorityAttackClockThreshold hashRate blockTime ≤ clockSpeed := by
  rw [quantumHashRate_powDifficulty hH.le hB.le, majorityAttackClockThreshold]
  have hden : (0 : ℝ) < 25 * (2 : ℝ) ^ (16 : ℕ) := by positivity
  have hsqH : 0 < Real.sqrt hashRate := Real.sqrt_pos.mpr hH
  have hsqB : 0 < Real.sqrt blockTime := Real.sqrt_pos.mpr hB
  rw [le_div_iff₀ hden, Real.sqrt_mul hH.le, Real.sqrt_div hH.le]
  have hmul : hashRate * (25 * (2 : ℝ) ^ (16 : ℕ)) =
      (25 * (2 : ℝ) ^ (16 : ℕ) * (Real.sqrt hashRate / Real.sqrt blockTime)) *
        (Real.sqrt hashRate * Real.sqrt blockTime) := by
    have hsqH2 : Real.sqrt hashRate * Real.sqrt hashRate = hashRate :=
      Real.mul_self_sqrt hH.le
    field_simp
    nlinarith [hsqH2]
  rw [hmul]
  constructor
  · intro h
    exact le_of_mul_le_mul_right h (mul_pos hsqH hsqB)
  · intro h
    exact mul_le_mul_of_nonneg_right h (mul_pos hsqH hsqB).le

/-- **Quadratic ASIC-resistance scaling (`main.tex:166, 178, 214`)**: scaling the classical network
hash rate by a nonnegative factor $c \ge 0$ multiplies the required quantum 51%-attack clock speed
by $\sqrt{c}$. -/
theorem majorityAttackClockThreshold_scale_hashRate {hashRate blockTime c : ℝ} (hc : 0 ≤ c) :
    majorityAttackClockThreshold (c * hashRate) blockTime =
      Real.sqrt c * majorityAttackClockThreshold hashRate blockTime := by
  unfold majorityAttackClockThreshold
  rw [mul_div_assoc, Real.sqrt_mul hc]
  ring

/-- Monotonicity of the majority-attack clock threshold in the ratio $H_r / B$. -/
theorem majorityAttackClockThreshold_mono {h₁ b₁ h₂ b₂ : ℝ}
    (hr : h₁ / b₁ ≤ h₂ / b₂) :
    majorityAttackClockThreshold h₁ b₁ ≤ majorityAttackClockThreshold h₂ b₂ := by
  unfold majorityAttackClockThreshold
  gcongr

/-- **Ethereum PoW difficulty and quantum clock-speed bounds (`main.tex:188`)**: for
$H_r = 18 \times 10^{13}\text{ H/s}$ and $B = 16\text{ s}$, the difficulty satisfies
$670{,}552 \le D < 670{,}553$ (matching $\lfloor D \rfloor = 670{,}552$) and the exact majority
clock-speed threshold lies in $(5.49 \times 10^{12}, 5.50 \times 10^{12})\text{ Hz}$
($\approx 5.50\text{ THz}$, rounded to "about 5THz" in `main.tex:188`). -/
theorem ethereum_difficulty_and_clock_bounds :
    (670552 : ℝ) ≤ powDifficulty (18 * 10 ^ 13) 16 ∧
      powDifficulty (18 * 10 ^ 13) 16 < 670553 ∧
      (549 * 10 ^ 10 : ℝ) < majorityAttackClockThreshold (18 * 10 ^ 13) 16 ∧
      majorityAttackClockThreshold (18 * 10 ^ 13) 16 < 550 * 10 ^ 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold powDifficulty; norm_num
  · unfold powDifficulty; norm_num
  · unfold majorityAttackClockThreshold
    rw [show (549 * 10 ^ 10 : ℝ) = Real.sqrt ((549 * 10 ^ 10 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    rw [show (25 * (2 : ℝ) ^ (16 : ℕ)) * Real.sqrt (18 * 10 ^ 13 / 16) =
        Real.sqrt ((25 * (2 : ℝ) ^ (16 : ℕ)) ^ 2 * (18 * 10 ^ 13 / 16)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  · unfold majorityAttackClockThreshold
    rw [show (550 * 10 ^ 10 : ℝ) = Real.sqrt ((550 * 10 ^ 10 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    rw [show (25 * (2 : ℝ) ^ (16 : ℕ)) * Real.sqrt (18 * 10 ^ 13 / 16) =
        Real.sqrt ((25 * (2 : ℝ) ^ (16 : ℕ)) ^ 2 * (18 * 10 ^ 13 / 16)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- **Litecoin PoW difficulty and quantum clock-speed bounds (`main.tex:204`)**: for
$H_r = 32 \times 10^{13}\text{ H/s}$ and $B = 150\text{ s}$, the difficulty satisfies
$11{,}175{,}870 \le D < 11{,}175{,}871$ (matching $\lfloor D \rfloor = 11{,}175{,}870$) and the
exact majority clock-speed threshold lies in $(2.39 \times 10^{12}, 2.40 \times 10^{12})\text{ Hz}$
($\approx 2.39\text{ THz}$, matching "2.4 Thz" in `main.tex:204`). -/
theorem litecoin_difficulty_and_clock_bounds :
    (11175870 : ℝ) ≤ powDifficulty (32 * 10 ^ 13) 150 ∧
      powDifficulty (32 * 10 ^ 13) 150 < 11175871 ∧
      (239 * 10 ^ 10 : ℝ) < majorityAttackClockThreshold (32 * 10 ^ 13) 150 ∧
      majorityAttackClockThreshold (32 * 10 ^ 13) 150 < 240 * 10 ^ 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold powDifficulty; norm_num
  · unfold powDifficulty; norm_num
  · unfold majorityAttackClockThreshold
    rw [show (239 * 10 ^ 10 : ℝ) = Real.sqrt ((239 * 10 ^ 10 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    rw [show (25 * (2 : ℝ) ^ (16 : ℕ)) * Real.sqrt (32 * 10 ^ 13 / 150) =
        Real.sqrt ((25 * (2 : ℝ) ^ (16 : ℕ)) ^ 2 * (32 * 10 ^ 13 / 150)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  · unfold majorityAttackClockThreshold
    rw [show (240 * 10 ^ 10 : ℝ) = Real.sqrt ((240 * 10 ^ 10 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    rw [show (25 * (2 : ℝ) ^ (16 : ℕ)) * Real.sqrt (32 * 10 ^ 13 / 150) =
        Real.sqrt ((25 * (2 : ℝ) ^ (16 : ℕ)) ^ 2 * (32 * 10 ^ 13 / 150)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- Despite Litecoin's higher raw hash rate ($320\text{ TH/s} > 180\text{ TH/s}$), its longer
block time ($150\text{ s}$ vs. $16\text{ s}$) gives a strictly lower quantum 51%-attack clock
threshold than Ethereum (`main.tex:188, 204`). -/
theorem litecoin_clockThreshold_lt_ethereum :
    majorityAttackClockThreshold (32 * 10 ^ 13) 150 <
      majorityAttackClockThreshold (18 * 10 ^ 13) 16 := by
  obtain ⟨_, _, _, hLtc⟩ := litecoin_difficulty_and_clock_bounds
  obtain ⟨_, _, hEth, _⟩ := ethereum_difficulty_and_clock_bounds
  linarith

/-! ### Multi-Solution Grover Search and NP-Verifiable Proof-of-Work -/

/-- Total probability of measuring a marked index `i : Fin N` (satisfying `x i = true`) in a
quantum query state `ψ : State N W`. -/
noncomputable def groverMarkedProb {N : ℕ} {W : Type*} [Fintype W]
    (x : Fin N → Bool) (ψ : State N W) : ℝ :=
  ∑ i ∈ univ.filter (fun j : Fin N ↦ x j = true), regProb ψ i

/-- Exact probability of measuring a marked solution after `k` iterations of Grover's algorithm on
an arbitrary non-empty Boolean predicate `x : Fin N → Bool` (`main.tex:88`). -/
theorem groverMarkedProb_run_grover {N : ℕ} (hN : 0 < N) (x : Fin N → Bool)
    (ht : 0 < weight x) (k : ℕ) :
    groverMarkedProb x (run (grover N) (uniform N) x k) =
      Real.sin ((2 * k + 1) * searchAngle N (weight x)) ^ 2 := by
  unfold groverMarkedProb
  have hterm : ∀ i ∈ univ.filter (fun j : Fin N ↦ x j = true),
      regProb (run (grover N) (uniform N) x k) i =
        Real.sin ((2 * k + 1) * searchAngle N (weight x)) ^ 2 / (weight x : ℝ) := by
    intro i hi
    have hxi : x i = true := (mem_filter.mp hi).2
    simp only [regProb_eq_sum, run_grover_of_weight hN, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.univ_unit, sum_singleton, groverControl_mk, ite_true, Bool.false_eq_true, ite_false,
      hxi, norm_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, add_zero,
      div_pow, Real.sq_sqrt (Nat.cast_nonneg (weight x))]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  have hcard : (univ.filter (fun j : Fin N ↦ x j = true)).card = weight x := rfl
  rw [hcard]
  have htR : (weight x : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

/-- **Multi-solution Grover search bound for Proof-of-Work mining (`main.tex:88, 151, 310`)**:
on a search space of size $N > 0$ with $t = \mathrm{weight}(x) \ge 1$ valid PoW nonces, running
$T = \lfloor \pi / (4 \arcsin\sqrt{t/N}) \rfloor$ Grover iterations measures a valid nonce with
probability at least $1 - t/N$, using at most $(\pi / 4)\sqrt{N / t}$ oracle queries. -/
theorem grover_multiSolution_success {N : ℕ} (hN : 0 < N) (x : Fin N → Bool)
    (ht : 0 < weight x) :
    1 - (weight x : ℝ) / (N : ℝ) ≤
        groverMarkedProb x (run (grover N) (uniform N) x
          ⌊Real.pi / (4 * searchAngle N (weight x))⌋₊) ∧
      (⌊Real.pi / (4 * searchAngle N (weight x))⌋₊ : ℝ) ≤
        Real.pi * Real.sqrt ((N : ℝ) / (weight x : ℝ)) / 4 := by
  set t := weight x
  have htN : t ≤ N := weight_le_length x
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  set θ := searchAngle N t
  have hs : Real.sin θ = Real.sqrt ((t : ℝ) / (N : ℝ)) := sin_searchAngle htN
  have hs_pos : 0 < Real.sin θ := by rw [hs]; positivity
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr (by positivity)
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsinθ : Real.sin θ ≤ θ := Real.sin_le hθ0.le
  set T := ⌊Real.pi / (4 * θ)⌋₊
  have hT1 : (T : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
  have hT2 : Real.pi / (4 * θ) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_⟩
  · rw [groverMarkedProb_run_grover hN x ht]
    set y := (2 * (T : ℝ) + 1) * θ
    have hy1 : y ≤ Real.pi / 2 + θ := by
      nlinarith [(le_div_iff₀ (by positivity)).mp hT1, show y = (2 * (T : ℝ) + 1) * θ from rfl]
    have hy2 : Real.pi / 2 - θ < y := by
      nlinarith [(div_lt_iff₀ (by positivity)).mp hT2, show y = (2 * (T : ℝ) + 1) * θ from rfl]
    have hcos : Real.cos y ^ 2 ≤ Real.sin θ ^ 2 := by
      rw [← Real.sin_pi_div_two_sub]
      have h1 : Real.sin (Real.pi / 2 - y) ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθpi (by linarith)
      have h2 : -Real.sin θ ≤ Real.sin (Real.pi / 2 - y) := by
        rw [← Real.sin_neg]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      nlinarith
    rw [hs, Real.sq_sqrt (by positivity)] at hcos
    nlinarith [Real.sin_sq_add_cos_sq y]
  · calc
      (T : ℝ) ≤ Real.pi / (4 * θ) := hT1
      _ ≤ Real.pi / (4 * Real.sin θ) := by gcongr
      _ = Real.pi * Real.sqrt ((N : ℝ) / (t : ℝ)) / 4 := by
        rw [hs, Real.sqrt_div ht0.le, Real.sqrt_div hN0.le]
        have hsN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
        have hst : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
        field_simp

/-- Direct specialization of `Cslib.Quantum.grover_success` for a unique marked PoW solution
among $N \ge 2$ candidates (`main.tex:88`). -/
theorem grover_search_unique_pow {N : ℕ} (hN : 2 ≤ N) (z : Fin N) :
    1 - (N : ℝ)⁻¹ ≤ regProb (run (grover N) (uniform N) (marked z)
        ⌊Real.pi / (4 * groverAngle N)⌋₊) z ∧
      (⌊Real.pi / (4 * groverAngle N)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt N / 4 :=
  grover_success hN z

/-- **BBBV quadratic optimality lower bound (`main.tex:88, 151, 178`)**: any $T$-query quantum
algorithm finding a unique marked nonce among $N$ candidates with probability at least $2/3$
satisfies $N - 2 \le 144 T^2$, confirming that unstructured PoW admits at most a quadratic
quantum advantage. -/
theorem pow_quantum_quadratic_lower_bound {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z : Fin N, 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z) :
    (N : ℝ) - 2 ≤ 144 * (T : ℝ) ^ 2 :=
  card_sub_two_le U hψ₀ T hsucc

/-- Canonical little-endian decoding of an index `i : Fin (2 ^ m)` as a length-`m` bitstring. -/
def bitsOfFin (m : ℕ) (i : Fin (2 ^ m)) : List Bool :=
  List.ofFn fun j : Fin m ↦ i.val.testBit j.val

/-- Every decoded bitstring `bitsOfFin m i` has exact length `m`. -/
@[simp]
theorem length_bitsOfFin (m : ℕ) (i : Fin (2 ^ m)) : (bitsOfFin m i).length = m := by
  simp [bitsOfFin]

/-- Little-endian natural-number encoding of a bitstring. -/
private def natOfBitsLE : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * natOfBitsLE l

private theorem natOfBitsLE_lt (w : List Bool) : natOfBitsLE w < 2 ^ w.length := by
  induction w with
  | nil => simp [natOfBitsLE]
  | cons b l ih =>
    cases b
    · simp only [natOfBitsLE, Bool.false_eq_true, ↓reduceIte, List.length_cons, pow_succ]
      omega
    · simp only [natOfBitsLE, ↓reduceIte, List.length_cons, pow_succ]
      omega

private theorem testBit_natOfBitsLE (w : List Bool) (j : ℕ) (hj : j < w.length) :
    (natOfBitsLE w).testBit j = w[j] := by
  induction w generalizing j with
  | nil => simp at hj
  | cons b l ih =>
    cases j with
    | zero =>
      cases b <;> simp [natOfBitsLE, Nat.testBit_zero]
    | succ k =>
      have hk : k < l.length := by simpa using hj
      have hdiv : natOfBitsLE (b :: l) / 2 = natOfBitsLE l := by
        cases b
        · simp only [natOfBitsLE, Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [natOfBitsLE, ↓reduceIte]
          omega
      rw [Nat.testBit_succ, hdiv, ih k hk]
      rfl

/-- Every length-`m` bitstring is realized by a canonical index `i : Fin (2 ^ m)`. -/
theorem exists_bitsOfFin_eq {m : ℕ} {w : List Bool} (hw : w.length = m) :
    ∃ i : Fin (2 ^ m), bitsOfFin m i = w := by
  refine ⟨⟨natOfBitsLE w, hw ▸ natOfBitsLE_lt w⟩, ?_⟩
  apply List.ext_getElem
  · simp [bitsOfFin, hw]
  · intro j h₁ h₂
    simp only [bitsOfFin, List.getElem_ofFn]
    exact testBit_natOfBitsLE w j h₂

/-- **Every NP-verifiable PoW language admits Grover quadratic witness search (`main.tex:310`)**:
given any language `A ∈ Cslib.Complexity.NP enc`, there exist a polynomial certificate-length bound
`p : Polynomial ℕ` and a polynomial-time verifier `V` such that for every valid instance `a ∈ A`,
over the candidate witness space `Fin (2 ^ p.eval (enc a).length)`, letting `t ≥ 1` be the number
of accepting certificates, Grover's algorithm finds an accepting certificate with probability at
least `1 - t / 2 ^ m` in at most `(π / 4) * √(2 ^ m / t) ≤ (π / 4) * √(2 ^ m)` verifier queries. -/
theorem np_pow_grover_witness_search {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ NP enc) :
    ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      Turing.MultiTapeTM.ComputableInPolyTime V
        (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encBits)
        Turing.MultiTapeTM.encBool ∧
      IsVerifier enc p V A ∧
      ∀ a ∈ A,
        let m := p.eval (enc a).length
        let oracle : Fin (2 ^ m) → Bool := fun i ↦ V (a, bitsOfFin m i)
        0 < weight oracle ∧
        1 - (weight oracle : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤
          groverMarkedProb oracle
            (run (grover (2 ^ m)) (uniform (2 ^ m)) oracle
              ⌊Real.pi / (4 * searchAngle (2 ^ m) (weight oracle))⌋₊) ∧
        (⌊Real.pi / (4 * searchAngle (2 ^ m) (weight oracle))⌋₊ : ℝ) ≤
          Real.pi * Real.sqrt ((2 ^ m : ℕ) : ℝ) / 4 := by
  obtain ⟨p, V, hV_poly, hV_ver⟩ := mem_NP.mp hA
  refine ⟨p, V, hV_poly, hV_ver, ?_⟩
  intro a ha
  dsimp only
  set m := p.eval (enc a).length
  set oracle : Fin (2 ^ m) → Bool := fun i ↦ V (a, bitsOfFin m i)
  obtain ⟨w, hw_len, hw_acc⟩ := (hV_ver a).mp ha
  obtain ⟨i₀, hi₀⟩ := exists_bitsOfFin_eq hw_len
  have hwt_pos : 0 < weight oracle := by
    rw [weight]
    refine Finset.card_pos.mpr ⟨i₀, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    change V (a, bitsOfFin m i₀) = true
    rw [show bitsOfFin m i₀ = w from hi₀, hw_acc]
  have hgrover := grover_multiSolution_success (Nat.two_pow_pos m) oracle hwt_pos
  refine ⟨hwt_pos, hgrover.1, ?_⟩
  refine hgrover.2.trans ?_
  have hwt_ge_one : (1 : ℝ) ≤ (weight oracle : ℝ) := by exact_mod_cast hwt_pos
  have hdiv_le : ((2 ^ m : ℕ) : ℝ) / (weight oracle : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) :=
    div_le_self (by positivity) hwt_ge_one
  gcongr

end Papers.arxiv_2105_01815
