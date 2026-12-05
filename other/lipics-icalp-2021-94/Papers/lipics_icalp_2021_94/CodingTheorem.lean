module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjian Lu and Igor C. Oliveira, "An
   Efficient Coding Theorem via Probabilistic Representations and Its Applications",
   lipics-icalp-2021-94, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.94. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2021_94.CodingDecoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Efficient Coding Theorem for `rKt` (Theorems 1 and 16)

This module completes the proof of Theorems 1 and 16 of Lu and Oliveira (ICALP 2021): combining
the universal streaming decoder (`CodingDecoder.lean`), the i.i.d. frequency concentration bounds
(`CodingConcentration.lean`), and the String Isolation Lemma (`StringIsolation.lean`) yields the
unconditional Efficient Coding Theorem for `rKt` and its polynomial-time randomized encoder.

## Main definitions

* `Papers.lipics_icalp_2021_94.codingDecTime`: explicit step budget for the universal decoder.
* `Papers.lipics_icalp_2021_94.codingConst₀`, `codingConst₁`, `codingConst₂`: universal linear
  complexity constants independent of the sampler, `m`, `T(m)`, `x`, and `δ`.

## Main results

* `Papers.lipics_icalp_2021_94.codingEncoder_prob_ge`: for any sampler `M` running in time `T`
  and outputting `x` with probability `≥ 2^{-ℓ}`, `codingEncoder` outputs a valid `rKt` encoding
  of `x` of cost `O(ℓ + log(T) + log(m) + |M|)` with probability at least `99 / 100`.
* `Papers.lipics_icalp_2021_94.theorem_16_codingTheorem`: Theorem 16 (Efficient Coding Theorem
  for `rKt` and its "moreover" efficient randomized encoder).
* `Papers.lipics_icalp_2021_94.theorem_1_codingTheorem`: Theorem 1 (Introduction statement).
-/

public section

namespace Papers.lipics_icalp_2021_94

open Cslib Cslib.BitString Cslib.Probability Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped ENNReal

/-! ### Correctness on Good Samples + Isolating Seed and Cost Bounds -/

private lemma codingFinish_eq_of_good {α_code : List Bool} {m ℓ : ℕ} {x u : List Bool}
    {samples : List (List Bool)} {μ : PMF (List Bool)}
    (hheavy_x : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ x).toReal)
    (hgood_heavy : ∀ y, (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ y).toReal →
      codingFreqThresh ℓ ≤ samples.count y)
    (hgood_light : ∀ z ∈ samples, codingFreqThresh ℓ ≤ samples.count z →
      (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ≤ (μ z).toReal)
    (hiso : ∀ w : List Bool, w.length = x.length → (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ≤ (μ w).toReal →
      w ≠ x → evalCircuitOutputs (isolationCircuitCode x.length u) w ≠
        evalCircuitOutputs (isolationCircuitCode x.length u) x)
    (hℓ_pos : 1 ≤ ℓ) :
    codingFinish
      ((((α_code, m), (ℓ, x.length)),
          (u, evalCircuitOutputs (isolationCircuitCode x.length u) x)),
        (((((m, ℓ), (2 ^ ℓ, x.length)), (codingSampleCount ℓ, 1)),
          ([], samples.reverse)))) = x := by
  rw [codingFinish_eq]
  dsimp only
  set h := evalCircuitOutputs (isolationCircuitCode x.length u) x
  set test : List Bool → Bool := fun y =>
    if decide (y.length = x.length) then
      if decide (32 * ℓ ≤ samples.reverse.count y) then
        decide (evalCircuitOutputs (isolationCircuitCode x.length u) y = h)
      else false
    else false
  have htest_x : test x = true := by
    have hcnt : 32 * ℓ ≤ samples.reverse.count x := by
      rw [List.count_reverse]
      exact hgood_heavy x hheavy_x
    simp only [test, h, decide_true, ↓reduceIte, decide_eq_true hcnt]
  have hx_mem : x ∈ samples.reverse := by
    rw [List.mem_reverse, ← List.count_pos_iff]
    have hcnt := hgood_heavy x hheavy_x
    have hpos := codingFreqThresh_pos hℓ_pos
    omega
  have hsome : (samples.reverse.find? test).isSome :=
    List.find?_isSome.mpr ⟨x, hx_mem, htest_x⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  have hy_mem : y ∈ samples := List.mem_reverse.mp (List.mem_of_find?_eq_some hy)
  have hy_test : test y = true := List.find?_some hy
  have hy_len : y.length = x.length := by
    dsimp only [test] at hy_test
    split_ifs at hy_test with h1
    exact of_decide_eq_true h1
  have hy_cnt : codingFreqThresh ℓ ≤ samples.count y := by
    dsimp only [test] at hy_test
    split_ifs at hy_test with h1 h2
    rw [List.count_reverse] at h2
    exact of_decide_eq_true h2
  have hy_hash : evalCircuitOutputs (isolationCircuitCode x.length u) y = h := by
    dsimp only [test] at hy_test
    split_ifs at hy_test with h1 h2
    exact of_decide_eq_true hy_test
  have hy_eq : y = x := by
    by_contra hne
    exact hiso y hy_len (hgood_light y hy_mem hy_cnt) hne hy_hash
  rw [hy, hy_eq]
  rfl

private lemma length_encNat_le_clog (k : ℕ) : (encNat k).length ≤ Nat.clog 2 (k + 1) + 2 := by
  have hlt : k < 2 ^ Nat.clog 2 (k + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_pow_clog (by omega) (k + 1))
  have h1 := length_encNat_le_of_lt_two_pow hlt
  omega

private lemma clog_two_add_one_le (k : ℕ) : Nat.clog 2 (k + 1) ≤ k := by
  refine Nat.clog_le_of_le_pow ?_
  have := Nat.lt_two_pow_self (n := k)
  omega

/-- Concrete decoder time bound `T_dec` for `codingProgram` as a function of
`(|code_A|, m, ℓ, n, T, |u|, |h|)`. -/
noncomputable def codingDecTime (codeLen m ℓ n T uLen hLen : ℕ) : ℕ :=
  let K := Nat.clog 2 (3 * m + 4 + T)
  let S := 2 ^ K
  let t := codingSampleCount ℓ
  let P0 := 1 + m + ℓ + n
  let P_bound := 8 * codeLen + 4 * (Nat.clog 2 (m + 1) + 2) +
    4 * (Nat.clog 2 (ℓ + 1) + 2) + 2 * (Nat.clog 2 (n + 1) + 2) + 2 * uLen + hLen + 20
  let R_max := P0 + t * S
  let M_max := 2 * P_bound + 16 * (m + ℓ + 2 ^ ℓ + n + t + S) + 2 * S + t * (2 * S + 1) + 50
  codingDecC * (R_max + 1) * (M_max + 1) ^ codingDecD

private lemma length_encCodingParams_le (code_A u h : List Bool) (m ℓ n : ℕ) :
    (encCodingParams (((code_A, m), (ℓ, n)), (u, h))).length ≤
      8 * code_A.length + 4 * (Nat.clog 2 (m + 1) + 2) +
      4 * (Nat.clog 2 (ℓ + 1) + 2) + 2 * (Nat.clog 2 (n + 1) + 2) +
      2 * u.length + h.length + 20 := by
  have hm := length_encNat_le_clog m
  have hℓ := length_encNat_le_clog ℓ
  have hn := length_encNat_le_clog n
  have hlen := length_encCodingParams_eq code_A u h m ℓ n
  omega

/-- Universal `rKtCost` bound for `codingProgram` with any seed `u` of length `isoSeedLenPow2 n ℓ`
and hash `h = evalCircuitOutputs (isolationCircuitCode n u) x`. -/
private theorem codingProgram_cost_le :
    ∃ C₀ C₁ C₂ : ℕ, 1 ≤ C₀ ∧ 1 ≤ C₁ ∧ 1 ≤ C₂ ∧
      ∀ (code_A u x : List Bool) (m ℓ T : ℕ),
        x.length ≤ T →
        u.length = isoSeedLenPow2 x.length ℓ →
        let h := evalCircuitOutputs (isolationCircuitCode x.length u) x
        let p := codingProgram code_A m ℓ x.length u h
        let t_dec := codingDecTime code_A.length m ℓ x.length T u.length h.length
        rKtCost p t_dec ≤
          C₀ * (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) +
          C₁ * code_A.length + C₂ := by
  set D_c := codingDecD
  set C_c := codingDecC
  set D_len := (frame (eDesc codingDecoderDesc)).length
  set K_iso := 48 * isoWalkConst + Nat.clog 2 eccConst + 10
  set K_M : ℕ := 2 * (24 * K_iso + 36 * isoWalkConst + 200) + 6000
  set K_T : ℕ := C_c * 4096 * K_M ^ D_c
  let C₀ : ℕ := 16 * K_iso + 36 * isoWalkConst + 100 + (3 + 3 * D_c) + 1
  let C₁ : ℕ := 20 + (3 + 3 * D_c) + 1
  let C₂ : ℕ := D_len + 200 * K_iso + 200 * isoWalkConst + Nat.clog 2 (K_T + 1) + 200
  refine ⟨C₀, C₁, C₂, by dsimp only [C₀]; omega, by dsimp only [C₁]; omega,
    by dsimp only [C₂]; omega, ?_⟩
  intro code_A u x m ℓ T hxT hu_len
  dsimp only
  set n := x.length
  set h := evalCircuitOutputs (isolationCircuitCode n u) x
  set E := ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + Nat.clog 2 (code_A.length + 1) + 1
  have hu_le : u.length ≤ K_iso * (Nat.clog 2 (n + 1) + ℓ + 6) := by
    rw [hu_len]; exact isoSeedLenPow2_le n ℓ
  have hh_le : h.length ≤ 18 * isoWalkConst * (ℓ + 1) := by
    have heval := evalCircuitOutputs_isolationCircuitCode n u x rfl
    have hlen_h : h.length = (isoWalkVertices n u).length := by
      dsimp only [h]
      rw [heval, List.length_map]
    rw [hlen_h,
      length_isoWalkVertices_of_seedLen n (32 * 2 ^ ℓ) (hu_len.trans (isoSeedLenPow2_eq n ℓ)),
      isoWalkLen_two_pow_mul]
    have : 2 * (ℓ + 5) + 8 ≤ 18 * (ℓ + 1) := by omega
    calc isoWalkConst * (2 * (ℓ + 5) + 8)
        ≤ isoWalkConst * (18 * (ℓ + 1)) := Nat.mul_le_mul_left _ this
      _ = 18 * isoWalkConst * (ℓ + 1) := by ring
  have hcn_le : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (T + 1) := Nat.clog_mono_right 2 (by omega)
  have hcℓ_le : Nat.clog 2 (ℓ + 1) ≤ ℓ := clog_two_add_one_le ℓ
  have hcode_clog : Nat.clog 2 (code_A.length + 1) ≤ code_A.length := clog_two_add_one_le _
  have hP_le : 8 * code_A.length + 4 * (Nat.clog 2 (m + 1) + 2) +
      4 * (Nat.clog 2 (ℓ + 1) + 2) + 2 * (Nat.clog 2 (n + 1) + 2) +
      2 * u.length + h.length + 20 ≤
      (8 * K_iso + 18 * isoWalkConst + 30) * (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) +
      8 * code_A.length + (12 * K_iso + 18 * isoWalkConst + 60) := by
    have h1 : 2 * u.length ≤ 2 * K_iso * (Nat.clog 2 (T + 1) + ℓ + 6) := by
      have : Nat.clog 2 (n + 1) + ℓ + 6 ≤ Nat.clog 2 (T + 1) + ℓ + 6 := by omega
      calc 2 * u.length ≤ 2 * (K_iso * (Nat.clog 2 (n + 1) + ℓ + 6)) := Nat.mul_le_mul_left 2 hu_le
        _ ≤ 2 * (K_iso * (Nat.clog 2 (T + 1) + ℓ + 6)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K_iso this)
        _ = 2 * K_iso * (Nat.clog 2 (T + 1) + ℓ + 6) := by ring
    have h2 : 2 * K_iso * (Nat.clog 2 (T + 1) + ℓ + 6) =
        2 * K_iso * (Nat.clog 2 (T + 1) + ℓ) + 12 * K_iso := by ring
    have h3 : 2 * K_iso * (Nat.clog 2 (T + 1) + ℓ) ≤
        8 * K_iso * (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) := by
      have : Nat.clog 2 (T + 1) + ℓ ≤ ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1 := by omega
      calc 2 * K_iso * (Nat.clog 2 (T + 1) + ℓ)
          ≤ 8 * K_iso * (Nat.clog 2 (T + 1) + ℓ) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 8 * K_iso * (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) :=
            Nat.mul_le_mul_left _ this
    have h4 : 18 * isoWalkConst * (ℓ + 1) ≤
        18 * isoWalkConst * (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h5 : (8 * K_iso + 18 * isoWalkConst + 30) *
        (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) =
        8 * K_iso * (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) +
        18 * isoWalkConst * (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) +
        30 * (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) := by ring
    omega
  have hp_len : (codingProgram code_A m ℓ n u h).length ≤
      D_len + 1 +
      (8 * K_iso + 18 * isoWalkConst + 30) * (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) +
      8 * code_A.length + (12 * K_iso + 18 * isoWalkConst + 60) := by
    rw [codingProgram_eq]
    simp only [List.length_append, List.length_cons]
    have hpar := length_encCodingParams_le code_A u h m ℓ n
    omega
  have hm_pow : m + 1 ≤ 2 ^ E :=
    (Nat.le_pow_clog (by omega) (m + 1)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hT_pow : T + 1 ≤ 2 ^ E :=
    (Nat.le_pow_clog (by omega) (T + 1)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hcode_pow : code_A.length + 1 ≤ 2 ^ E :=
    (Nat.le_pow_clog (by omega) (code_A.length + 1)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hℓ_pow : ℓ ≤ 2 ^ E :=
    (Nat.lt_two_pow_self (n := ℓ)).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2ℓ_pow : 2 ^ ℓ ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  have hE_pow : E ≤ 2 ^ E := (Nat.lt_two_pow_self (n := E)).le
  have h2E_pos : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  set K := Nat.clog 2 (3 * m + 4 + T)
  set S := 2 ^ K
  have hS_le : S ≤ 2 * (3 * m + 4 + T) := by
    have hK_pos : 1 ≤ K :=
      (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by simp; omega)
    have hprev : 2 ^ (K - 1) < 3 * m + 4 + T :=
      (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega : K - 1 < K)
    have hpow : 2 ^ K = 2 * 2 ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hS_pow : S ≤ 16 * 2 ^ E := by omega
  have ht_pow : codingSampleCount ℓ ≤ 64 * 2 ^ (2 * E) := by
    rw [codingSampleCount_eq_mul]
    have hmul : 2 ^ ℓ * ℓ ≤ 2 ^ E * 2 ^ E := Nat.mul_le_mul h2ℓ_pow hℓ_pow
    rw [← pow_add, show E + E = 2 * E by ring] at hmul
    calc 64 * 2 ^ ℓ * ℓ = 64 * (2 ^ ℓ * ℓ) := by ring
      _ ≤ 64 * 2 ^ (2 * E) := Nat.mul_le_mul_left 64 hmul
  have htS_pow : codingSampleCount ℓ * S ≤ 1024 * 2 ^ (3 * E) := by
    have hmul := Nat.mul_le_mul ht_pow hS_pow
    have heq : 64 * 2 ^ (2 * E) * (16 * 2 ^ E) = 1024 * 2 ^ (3 * E) := by
      rw [show 3 * E = 2 * E + E by ring, pow_add]; ring
    omega
  have hpow13 : 2 ^ E ≤ 2 ^ (3 * E) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow23 : 2 ^ (2 * E) ≤ 2 ^ (3 * E) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2_3E_pos : 1 ≤ 2 ^ (3 * E) := Nat.one_le_two_pow
  set P_bound := 8 * code_A.length + 4 * (Nat.clog 2 (m + 1) + 2) +
    4 * (Nat.clog 2 (ℓ + 1) + 2) + 2 * (Nat.clog 2 (n + 1) + 2) + 2 * u.length + h.length + 20
  have hP_pow : P_bound ≤ (24 * K_iso + 36 * isoWalkConst + 200) * 2 ^ (3 * E) := by
    have hE1 : ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1 ≤ E := by omega
    have h1 : (8 * K_iso + 18 * isoWalkConst + 30) *
        (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) ≤
        (8 * K_iso + 18 * isoWalkConst + 30) * 2 ^ (3 * E) :=
      Nat.mul_le_mul_left _ (hE1.trans (hE_pow.trans hpow13))
    have h2 : 8 * code_A.length ≤ 8 * 2 ^ (3 * E) := by omega
    have h3 : 12 * K_iso + 18 * isoWalkConst + 60 ≤
        (12 * K_iso + 18 * isoWalkConst + 60) * 2 ^ (3 * E) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hsum : (8 * K_iso + 18 * isoWalkConst + 30) * 2 ^ (3 * E) + 8 * 2 ^ (3 * E) +
        (12 * K_iso + 18 * isoWalkConst + 60) * 2 ^ (3 * E) =
        (20 * K_iso + 36 * isoWalkConst + 98) * 2 ^ (3 * E) := by ring
    have hle4 : (20 * K_iso + 36 * isoWalkConst + 98) * 2 ^ (3 * E) ≤
        (24 * K_iso + 36 * isoWalkConst + 200) * 2 ^ (3 * E) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  set R_max := 1 + m + ℓ + n + codingSampleCount ℓ * S
  set M_max := 2 * P_bound + 16 * (m + ℓ + 2 ^ ℓ + n + codingSampleCount ℓ + S) +
    2 * S + codingSampleCount ℓ * (2 * S + 1) + 50
  have hR_pow : R_max + 1 ≤ 4096 * 2 ^ (3 * E) := by
    dsimp only [R_max]; omega
  have hM_pow : M_max + 1 ≤ K_M * 2 ^ (3 * E) := by
    have h2P : 2 * P_bound ≤ 2 * (24 * K_iso + 36 * isoWalkConst + 200) * 2 ^ (3 * E) := by
      have := Nat.mul_le_mul_left 2 hP_pow
      linarith
    have ht2S1 : codingSampleCount ℓ * (2 * S + 1) ≤ 2112 * 2 ^ (3 * E) := by
      have : codingSampleCount ℓ * (2 * S + 1) =
          2 * (codingSampleCount ℓ * S) + codingSampleCount ℓ := by ring
      omega
    have hKM : K_M * 2 ^ (3 * E) =
        2 * (24 * K_iso + 36 * isoWalkConst + 200) * 2 ^ (3 * E) + 6000 * 2 ^ (3 * E) := by
      dsimp only [K_M]; ring
    dsimp only [M_max]
    omega
  have hTdec_le : codingDecTime code_A.length m ℓ n T u.length h.length ≤
      2 ^ (Nat.clog 2 (K_T + 1) + (3 + 3 * D_c) * E) := by
    have h1 : (M_max + 1) ^ D_c ≤ K_M ^ D_c * 2 ^ (3 * D_c * E) := by
      calc (M_max + 1) ^ D_c ≤ (K_M * 2 ^ (3 * E)) ^ D_c := Nat.pow_le_pow_left hM_pow D_c
        _ = K_M ^ D_c * (2 ^ (3 * E)) ^ D_c := mul_pow _ _ _
        _ = K_M ^ D_c * 2 ^ (3 * D_c * E) := by
            rw [← pow_mul, show 3 * E * D_c = 3 * D_c * E by ring]
    have h2 : C_c * (R_max + 1) * (M_max + 1) ^ D_c ≤ K_T * 2 ^ ((3 + 3 * D_c) * E) := by
      calc C_c * (R_max + 1) * (M_max + 1) ^ D_c
          ≤ C_c * (4096 * 2 ^ (3 * E)) * (K_M ^ D_c * 2 ^ (3 * D_c * E)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left C_c hR_pow) h1
        _ = K_T * (2 ^ (3 * E) * 2 ^ (3 * D_c * E)) := by dsimp only [K_T]; ring
        _ = K_T * 2 ^ ((3 + 3 * D_c) * E) := by
            rw [← pow_add, show 3 * E + 3 * D_c * E = (3 + 3 * D_c) * E by ring]
    have hKT_pow : K_T ≤ 2 ^ Nat.clog 2 (K_T + 1) :=
      (Nat.le_succ K_T).trans (Nat.le_pow_clog (by omega) (K_T + 1))
    calc codingDecTime code_A.length m ℓ n T u.length h.length
        = C_c * (R_max + 1) * (M_max + 1) ^ D_c := rfl
      _ ≤ K_T * 2 ^ ((3 + 3 * D_c) * E) := h2
      _ ≤ 2 ^ Nat.clog 2 (K_T + 1) * 2 ^ ((3 + 3 * D_c) * E) :=
          Nat.mul_le_mul_right _ hKT_pow
      _ = 2 ^ (Nat.clog 2 (K_T + 1) + (3 + 3 * D_c) * E) := (pow_add _ _ _).symm
  have hclog_T : Nat.clog 2 (codingDecTime code_A.length m ℓ n T u.length h.length) ≤
      Nat.clog 2 (K_T + 1) + (3 + 3 * D_c) * E :=
    Nat.clog_le_of_le_pow hTdec_le
  have hE_split : (3 + 3 * D_c) * E ≤
      (3 + 3 * D_c) * (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) +
      (3 + 3 * D_c) * code_A.length := by
    have : E ≤ (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) + code_A.length := by omega
    calc (3 + 3 * D_c) * E
        ≤ (3 + 3 * D_c) * ((ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) + code_A.length) :=
          Nat.mul_le_mul_left _ this
      _ = _ := by ring
  rw [rKtCost_eq_add_clog]
  have hcoeff1 : (8 * K_iso + 18 * isoWalkConst + 30) *
      (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) +
      (3 + 3 * D_c) * (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) ≤
      C₀ * (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by dsimp only [C₀]; omega)
  have hcoeff2 : 8 * code_A.length + (3 + 3 * D_c) * code_A.length ≤ C₁ * code_A.length := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by dsimp only [C₁]; omega)
  dsimp only [C₂]
  omega

private lemma pmf_outerMeasure_ne_top {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≠ ⊤ := by
  have h1 : μ.toOuterMeasure s ≤ 1 := by
    rw [PMF.toOuterMeasure_apply]
    calc ∑' a, Set.indicator s (fun x => μ x) a
        ≤ ∑' a, μ a := tsum_le_tsum fun a => by by_cases h : a ∈ s <;> simp [h]
      _ = 1 := μ.tsum_coe
  exact ne_top_of_le_ne_top ENNReal.one_ne_top h1

private lemma map_toOuterMeasure_eq {α β : Type*} (μ : PMF α) (f : α → β) (S : Set β)
    [DecidablePred (· ∈ S)] :
    (μ.map f).toOuterMeasure S = ∑' a, if f a ∈ S then μ a else 0 := by
  classical
  rw [PMF.toOuterMeasure_apply]
  have hstep : ∀ b, Set.indicator S (fun x => (μ.map f) x) b =
      ∑' a, if b = f a ∧ b ∈ S then μ a else 0 := by
    intro b
    by_cases hb : b ∈ S
    · rw [Set.indicator_of_mem hb, PMF.map_apply]
      refine tsum_congr fun a => ?_
      by_cases heq : b = f a
      · rw [ite_eq_left heq, ite_eq_left ⟨heq, hb⟩]
      · rw [ite_eq_right heq, ite_eq_right (fun h => heq h.1)]
    · rw [Set.indicator_of_notMem hb]
      symm
      refine tsum_eq_zero_iff.mpr fun a => ?_
      rw [ite_eq_right (fun h => hb h.2)]
  change (∑' b, Set.indicator S (fun x => (μ.map f) x) b) = _
  simp_rw [hstep]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  by_cases ha : f a ∈ S
  · rw [ite_eq_left ha, tsum_eq_single (f a)]
    · rw [ite_eq_left ⟨rfl, ha⟩]
    · intro b hne; rw [ite_eq_right (fun h => hne h.1)]
  · rw [ite_eq_right ha]
    refine tsum_eq_zero_iff.mpr fun b => ?_
    by_cases heq : b = f a
    · subst heq; rw [ite_eq_right (fun h => ha h.2)]
    · rw [ite_eq_right (fun h => heq h.1)]

/-- For every isolating seed `u` of `W_n = { w ∈ {0, 1}^n | μ(w) ≥ 2^{-ℓ} / 32 }`, the program
`codingProgram (ptmToFramedCode M) m ℓ |x| u (H_u(x))` outputs `x` within `codingDecTime` steps
with probability at least `2 / 3`. -/
private theorem isRKtRepr_codingProgram_of_isolating {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (m ℓ T : ℕ) (x u : List Bool)
    (hℓ_pos : 1 ≤ ℓ)
    (hhalt : ∀ final ∈ (ProbComp.eval
      (M.runClosedConfigFrom T (M.initialConfig (encUnary m)))).support, final.tapes.state = none)
    (hheavy_x : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (ProbComp.eval (M.runClosed T (encUnary m)) x).toReal)
    (hiso : ∀ w : List Bool, w.length = x.length →
      (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ≤ (ProbComp.eval (M.runClosed T (encUnary m)) w).toReal →
      w ≠ x → evalCircuitOutputs (isolationCircuitCode x.length u) w ≠
        evalCircuitOutputs (isolationCircuitCode x.length u) x) :
    let h := evalCircuitOutputs (isolationCircuitCode x.length u) x
    IsRKtRepr x (codingProgram (ptmToFramedCode M) m ℓ x.length u h)
      (codingDecTime (ptmToFramedCode M).length m ℓ x.length T u.length h.length) := by
  intro h
  rw [isRKtRepr_iff]
  set μ := ProbComp.eval (M.runClosed T (encUnary m))
  set K := Nat.clog 2 (3 * m + 4 + T)
  set S := 2 ^ K
  set t := codingSampleCount ℓ
  set P0 := 1 + m + ℓ + x.length
  set params : CodingParams := (((ptmToFramedCode M, m), (ℓ, x.length)), (u, h))
  set T_inner := codingDecC * (P0 + t * S + 1) *
    (2 * (encCodingParams params).length + 16 * (m + ℓ + 2 ^ ℓ + x.length + t + S) +
      2 * S + t * (2 * S + 1) + 50 + 1) ^ codingDecD
  set T_outer := codingDecTime (ptmToFramedCode M).length m ℓ x.length T u.length h.length
  have hT_le : T_inner ≤ T_outer := by
    have hpar := length_encCodingParams_le (ptmToFramedCode M) u h m ℓ x.length
    have hbase : 2 * (encCodingParams params).length +
        16 * (m + ℓ + 2 ^ ℓ + x.length + t + S) + 2 * S + t * (2 * S + 1) + 50 + 1 ≤
        2 * (8 * (ptmToFramedCode M).length + 4 * (Nat.clog 2 (m + 1) + 2) +
          4 * (Nat.clog 2 (ℓ + 1) + 2) + 2 * (Nat.clog 2 (x.length + 1) + 2) +
          2 * u.length + h.length + 20) +
        16 * (m + ℓ + 2 ^ ℓ + x.length + t + S) + 2 * S + t * (2 * S + 1) + 50 + 1 := by
      dsimp only [params]; omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
  refine le_trans ?_ (universalRTMProb_mono _ _ hT_le)
  obtain ⟨hT_gt, hrun⟩ := codingDecoder_run_eq M m ℓ x.length T u h hhalt
  set stopOut := trialStopOut (ptmToFramedDesc M) m K
  set stopTime := trialStopTime (ptmToFramedDesc M) m K
  set Good : Set (List (List Bool)) :=
    { L | (∀ y, (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ y).toReal → codingFreqThresh ℓ ≤ L.count y) ∧
      (∀ z ∈ L, codingFreqThresh ℓ ≤ L.count z → (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ≤ (μ z).toReal) }
  have hμ_fin : μ.support.Finite := by
    rw [show μ = (BitString.uniformList T).map (fun c => M.runClosedCoins c (encUnary m)) from
      M.eval_runClosed_eq_map_coins T (encUnary m)]
    have hfinU : (BitString.uniformList T).support.Finite := by
      have hsub : (BitString.uniformList T).support ⊆
          Set.range (fun f : Fin T → Bool => List.ofFn f) := by
        intro c hc
        have hlen := BitString.length_of_mem_support_uniformList hc
        exact ⟨fun i => c[i.val]'(by omega),
          List.ext_getElem (by simp [hlen]) fun i hi _ => by simp⟩
      exact (Set.finite_range _).subset hsub
    exact (hfinU.image _).subset fun y hy => (PMF.mem_support_map_iff _ _ _).mp hy
  have hstop_dist : (BitString.uniformList S).map stopOut = μ := by
    have hS_ge : T ≤ S := by
      have := Nat.le_pow_clog (by omega : 1 < 2) (3 * m + 4 + T)
      dsimp only [S, K]; omega
    have hcongr : (BitString.uniformList S).map stopOut =
        (BitString.uniformList S).map (fun c => M.runClosedCoins (c.take T) (encUnary m)) := by
      ext y
      simp only [PMF.map_apply]
      refine tsum_congr fun c => ?_
      by_cases hc : c ∈ (BitString.uniformList S).support
      · have heq : stopOut c = M.runClosedCoins (c.take T) (encUnary m) :=
          (trialStop_ptm_eq M m T hhalt c
            (BitString.length_of_mem_support_uniformList hc)).2
        rw [heq]
      · have h0 : BitString.uniformList S c = 0 :=
          not_not.mp ((PMF.mem_support_iff _ _).not.mp hc)
        simp [h0]
    rw [hcongr]
    dsimp only [μ]
    rw [M.eval_runClosed_eq_map_coins T (encUnary m), ← BitString.uniformList_take hS_ge,
      PMF.map_comp]
    rfl
  have hiter_dist :
      (BitString.uniformList T_inner).map
        (fun r => iterateStopping S stopOut stopTime t (r.drop P0)) =
      iidListPMF μ t := by
    have hsplit_eq : T_inner = P0 + (t * S + (T_inner - P0 - t * S)) := by
      dsimp only [T_inner, P0, t, S, K, params] at hT_gt ⊢; omega
    rw [hsplit_eq]
    have h1 : (BitString.uniformList (P0 + (t * S + (T_inner - P0 - t * S)))).map
        (fun r => iterateStopping S stopOut stopTime t (r.drop P0)) =
        (BitString.uniformList (P0 + (t * S + (T_inner - P0 - t * S)))).bind
          (fun r => PMF.pure (iterateStopping S stopOut stopTime t (r.drop P0))) := rfl
    rw [h1, BitString.uniformList_bind_split P0 (t * S + (T_inner - P0 - t * S))
      (fun _ rest => PMF.pure (iterateStopping S stopOut stopTime t rest))]
    have hconst : (BitString.uniformList P0).bind (fun _ =>
        (BitString.uniformList (t * S + (T_inner - P0 - t * S))).bind
          (fun rest => PMF.pure (iterateStopping S stopOut stopTime t rest))) =
        (BitString.uniformList (t * S + (T_inner - P0 - t * S))).map
          (iterateStopping S stopOut stopTime t) := by
      ext L
      rw [PMF.bind_apply, ENNReal.tsum_mul_right, (BitString.uniformList P0).tsum_coe, one_mul]
      rfl
    rw [hconst, iterateStopping_dist S (T_inner - P0 - t * S) stopOut stopTime
      (fun c _ => trialStopTime_le _ _ _ c) (trialStop_prefix _ m K) t, hstop_dist]
  have hgood_prob : (2 / 3 : ℝ) ≤ ((iidListPMF μ t).toOuterMeasure Good).toReal := by
    dsimp only [t, Good]
    have h1 := good_sample_prob_ge μ hμ_fin hℓ_pos
    have hset :
        { L : List (List Bool) |
          (∀ y, (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ y).toReal →
            codingFreqThresh ℓ ≤ @List.count (List Bool) instBEqOfDecidableEq y L) ∧
          (∀ z ∈ L, codingFreqThresh ℓ ≤ @List.count (List Bool) instBEqOfDecidableEq z L →
            (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ≤ (μ z).toReal) } =
        { L : List (List Bool) |
          (∀ y, (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ y).toReal →
            codingFreqThresh ℓ ≤ @List.count (List Bool) List.instBEq y L) ∧
          (∀ z ∈ L, codingFreqThresh ℓ ≤ @List.count (List Bool) List.instBEq z L →
            (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ≤ (μ z).toReal) } := by
      have hcnt : ∀ (y : List Bool) (L : List (List Bool)),
          @List.count (List Bool) instBEqOfDecidableEq y L =
            @List.count (List Bool) List.instBEq y L := fun y L => by
        simp only [List.count_eq_countP]
        congr 1; funext a; simp
      ext L
      simp only [Set.mem_ofPred_eq, hcnt]
    rwa [hset] at h1
  have hle_enn : (iidListPMF μ t).toOuterMeasure Good ≤
      ((BitString.uniformList T_inner).map
        (fun r => universalRTMRunFor (codingProgram (ptmToFramedCode M) m ℓ x.length u h)
          T_inner r)) (some x) := by
    rw [← hiter_dist]
    classical
    rw [map_toOuterMeasure_eq, PMF.map_apply]
    refine tsum_le_tsum fun r => ?_
    by_cases hr_supp : r ∈ (BitString.uniformList T_inner).support
    · have hr_len := BitString.length_of_mem_support_uniformList hr_supp
      by_cases hgood : iterateStopping S stopOut stopTime t (r.drop P0) ∈ Good
      · rw [ite_eq_left hgood]
        have hfin_eq : codingFinish
            (params, (((((m, ℓ), (2 ^ ℓ, x.length)), (t, 1)),
              ([], (iterateStopping S stopOut stopTime t (r.drop P0)).reverse)))) = x :=
          codingFinish_eq_of_good hheavy_x hgood.1 hgood.2 hiso hℓ_pos
        have hrun_r : universalRTMRunFor (codingProgram (ptmToFramedCode M) m ℓ x.length u h)
            T_inner r = some x := by
          rw [hrun r hr_len, hfin_eq]
        rw [ite_eq_left hrun_r.symm]
      · rw [ite_eq_right hgood]; exact bot_le
    · have h0 : BitString.uniformList T_inner r = 0 :=
        not_not.mp ((PMF.mem_support_iff _ _).not.mp hr_supp)
      simp [h0]
  have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_enn
  rw [universalRTMProb_eq]
  linarith

/-! ### Main Theorems: Efficient Randomized Encoder and Theorems 1 & 16 -/

/-- First universal constant `C₀` for the Efficient Coding Theorem (Theorems 1 & 16). -/
noncomputable def codingConst₀ : ℕ := codingProgram_cost_le.choose
/-- Second universal constant `C₁` multiplying sampler description length in Theorems 1 & 16. -/
noncomputable def codingConst₁ : ℕ := codingProgram_cost_le.choose_spec.choose
/-- Third universal additive constant `C₂` for the Efficient Coding Theorem (Theorems 1 & 16). -/
noncomputable def codingConst₂ : ℕ := codingProgram_cost_le.choose_spec.choose_spec.choose

/-- **Moreover clause of Theorems 1 & 16**: for any sampler `M` running in time `T` on `1^m` and
outputting `x` (`|x| ≤ T`) with probability `≥ 2^{-ℓ}` (`ℓ ≥ 1`), running the polynomial-time
randomized encoder `codingEncoder (((ptmToFramedCode M, m), ℓ), x)` outputs with probability at
least `99 / 100` a valid `rKt` encoding `p` of `x` whose complexity is at most
`codingConst₀ * (ℓ + ⌈log₂ (T + 1)⌉ + ⌈log₂ (m + 1)⌉ + 1) + codingConst₁ * |code_M| +
codingConst₂`. -/
theorem codingEncoder_prob_ge {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM k Bool State) (m ℓ T : ℕ) (x : List Bool)
    (hℓ_pos : 1 ≤ ℓ) (hxT : x.length ≤ T)
    (hhalt : ∀ final ∈ (ProbComp.eval
      (M.runClosedConfigFrom T (M.initialConfig (encUnary m)))).support, final.tapes.state = none)
    (hheavy_x : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (ProbComp.eval (M.runClosed T (encUnary m)) x).toReal) :
    let B := codingConst₀ * (ℓ + Nat.clog 2 (T + 1) + Nat.clog 2 (m + 1) + 1) +
      codingConst₁ * (ptmToFramedCode M).length + codingConst₂
    (99 / 100 : ℝ) ≤
      ((ProbComp.eval (codingEncoder (((ptmToFramedCode M, m), ℓ), x))).toOuterMeasure
        { p | ∃ t_dec, IsRKtRepr x p t_dec ∧ rKtCost p t_dec ≤ B }).toReal := by
  intro B
  classical
  set μ := ProbComp.eval (M.runClosed T (encUnary m))
  have hμ_fin : μ.support.Finite := by
    rw [show μ = (BitString.uniformList T).map (fun c => M.runClosedCoins c (encUnary m)) from
      M.eval_runClosed_eq_map_coins T (encUnary m)]
    have hfinU : (BitString.uniformList T).support.Finite := by
      have hsub : (BitString.uniformList T).support ⊆
          Set.range (fun f : Fin T → Bool => List.ofFn f) := by
        intro c hc
        have hlen := BitString.length_of_mem_support_uniformList hc
        exact ⟨fun i => c[i.val]'(by omega),
          List.ext_getElem (by simp [hlen]) fun i hi _ => by simp⟩
      exact (Set.finite_range _).subset hsub
    exact (hfinU.image _).subset fun y hy => (PMF.mem_support_map_iff _ _ _).mp hy
  let W : Finset (List Bool) :=
    hμ_fin.toFinset.filter fun w => w.length = x.length ∧ (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ≤ (μ w).toReal
  have hW_len : ∀ w ∈ W, w.length = x.length := fun w hw => (Finset.mem_filter.mp hw).2.1
  have hW_card : W.card ≤ 32 * 2 ^ ℓ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 := by positivity
    have hcard := card_heavy_pmf_le μ hpos W fun w hw => (Finset.mem_filter.mp hw).2.2
    have hinv : (1 / ((2 : ℝ) ^ (-(ℓ : ℤ)) / 32) : ℝ) = ((32 * 2 ^ ℓ : ℕ) : ℝ) := by
      rw [zpow_neg, zpow_natCast]
      have h2 : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
      push_cast; field_simp [h2]
    rw [hinv] at hcard
    exact_mod_cast hcard
  have hiso_prob := isolationCircuit_prob_ge x.length (32 * 2 ^ ℓ) W hW_len hW_card
  rw [← isoSeedLenPow2_eq x.length ℓ] at hiso_prob
  set GoodU : Set (List Bool) :=
    { u | u.length = isoSeedLenPow2 x.length ℓ ∧
      ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
        evalCircuitOutputs (isolationCircuitCode x.length u) w ≠
          evalCircuitOutputs (isolationCircuitCode x.length u) w' }
  set Target : Set (List Bool) := { p | ∃ t_dec, IsRKtRepr x p t_dec ∧ rKtCost p t_dec ≤ B }
  have hcost_spec := codingProgram_cost_le.choose_spec.choose_spec.choose_spec.2.2.2
  have hgood_to_target : ∀ u ∈ GoodU,
      codingEncoderDet ((((ptmToFramedCode M, m), ℓ), x), u) ∈ Target := by
    intro u ⟨hu_len, hu_iso⟩
    have hiso_x : ∀ w : List Bool, w.length = x.length →
        (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 ≤ (μ w).toReal → w ≠ x →
        evalCircuitOutputs (isolationCircuitCode x.length u) w ≠
          evalCircuitOutputs (isolationCircuitCode x.length u) x := by
      intro w hw_len hw_mass hne
      have hw_mem : w ∈ W := by
        refine Finset.mem_filter.mpr ⟨hμ_fin.mem_toFinset.mpr ?_, hw_len, hw_mass⟩
        rw [PMF.mem_support_iff]
        intro h0
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) / 32 := by positivity
        rw [h0, ENNReal.toReal_zero] at hw_mass
        linarith
      have hx_mem : x ∈ W := by
        refine Finset.mem_filter.mpr ⟨hμ_fin.mem_toFinset.mpr ?_, rfl, ?_⟩
        · rw [PMF.mem_support_iff]
          intro h0
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) := by positivity
          have hx' : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ x).toReal := hheavy_x
          rw [h0, ENNReal.toReal_zero] at hx'
          linarith
        · have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) := by positivity
          have hx' : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ (μ x).toReal := hheavy_x
          linarith
      exact hu_iso w hw_mem x hx_mem hne
    rw [codingEncoderDet_eq]
    refine ⟨codingDecTime (ptmToFramedCode M).length m ℓ x.length T u.length
        (evalCircuitOutputs (isolationCircuitCode x.length u) x).length,
      isRKtRepr_codingProgram_of_isolating M m ℓ T x u hℓ_pos hhalt hheavy_x hiso_x,
      hcost_spec (ptmToFramedCode M) u x m ℓ T hxT hu_len⟩
  have heval_enc : ProbComp.eval (codingEncoder (((ptmToFramedCode M, m), ℓ), x)) =
      (BitString.uniformList (isoSeedLenPow2 x.length ℓ)).map
        (fun u => codingEncoderDet ((((ptmToFramedCode M, m), ℓ), x), u)) :=
    eval_codingEncoder _
  have hle_enn :
      ((BitString.uniformList (isoSeedLenPow2 x.length ℓ)).map fun u =>
        decide (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
          evalCircuitOutputs (isolationCircuitCode x.length u) w ≠
            evalCircuitOutputs (isolationCircuitCode x.length u) w')) true ≤
      (ProbComp.eval (codingEncoder (((ptmToFramedCode M, m), ℓ), x))).toOuterMeasure Target := by
    rw [heval_enc, map_toOuterMeasure_eq, PMF.map_apply]
    refine tsum_le_tsum fun u => ?_
    by_cases hu_supp : u ∈ (BitString.uniformList (isoSeedLenPow2 x.length ℓ)).support
    · by_cases hdec : true = decide (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
          evalCircuitOutputs (isolationCircuitCode x.length u) w ≠
            evalCircuitOutputs (isolationCircuitCode x.length u) w')
      · rw [ite_eq_left hdec]
        have hu_good : u ∈ GoodU :=
          ⟨BitString.length_of_mem_support_uniformList hu_supp,
            of_decide_eq_true hdec.symm⟩
        rw [ite_eq_left (hgood_to_target u hu_good)]
      · rw [ite_eq_right hdec]; exact bot_le
    · have h0 : BitString.uniformList (isoSeedLenPow2 x.length ℓ) u = 0 :=
        not_not.mp ((PMF.mem_support_iff _ _).not.mp hu_supp)
      simp [h0]
  have htoR := ENNReal.toReal_mono (pmf_outerMeasure_ne_top _ _) hle_enn
  linarith

/-- **Theorem 16 (Efficient Coding Theorem for `rKt`)**:
There exist universal constants `C₀, C₁, C₂` and a randomized polynomial-time encoding algorithm
`Enc` (running in time `poly(|code_A|, log m, |x|, ℓ)` with NO running-time bound `T(m)` given as
input) such that for any randomized sampler `A` running in time `T(m)` on `1^m` (realized by a
halting `MultiTapePTM` with code `code_A = ptmToFramedCode M`) that outputs `x` with probability at
least `δ > 0`:
1. `rKt(x) ≤ C₀ · (⌈log₂ ⌈1 / δ⌉⌉ + ⌈log₂ (T(m) + 1)⌉ + ⌈log₂ (m + 1)⌉ + 2) + C₁ · |code_A| + C₂`;
2. With probability at least `99 / 100`, `Enc(code_A, m, ℓ, x)` (with `ℓ = codingProbExp δ`)
   outputs a valid `rKt` encoding of `x` whose complexity satisfies the same bound. -/
theorem theorem_16_codingTheorem :
    ∃ (C₀ C₁ C₂ : ℕ) (Enc : ((List Bool × ℕ) × ℕ) × List Bool → ProbComp (List Bool)),
      IsPPTOn encCodingEncoderInput encBits Enc ∧
      ∀ (A : ℕ → ProbComp (List Bool)) (T : ℕ → ℕ),
        ComputesInTimeOn encUnary encBits T A →
        ∃ (code_A : List Bool),
          ∀ (m : ℕ) (x : List Bool) (δ : ℝ),
            0 < δ →
            δ ≤ (ProbComp.eval (A m) x).toReal →
            let ℓ := codingProbExp δ
            let B := C₀ * (ℓ + Nat.clog 2 (T m + 1) + Nat.clog 2 (m + 1) + 1) +
              C₁ * code_A.length + C₂
            rKt x ≤ B ∧
            (99 / 100 : ℝ) ≤
              ((ProbComp.eval (Enc (((code_A, m), ℓ), x))).toOuterMeasure
                { p | ∃ t_dec, IsRKtRepr x p t_dec ∧ rKtCost p t_dec ≤ B }).toReal := by
  refine ⟨codingConst₀, codingConst₁, codingConst₂, codingEncoder, isPPTOn_codingEncoder, ?_⟩
  intro A T hA
  obtain ⟨k, State, hfin, M, hM⟩ := hA
  let _ : Fintype State := Fintype.ofFinite State
  refine ⟨ptmToFramedCode M, ?_⟩
  intro m x δ hδ hprob ℓ B
  have hAm_eq : ProbComp.eval (A m) = ProbComp.eval (M.runClosed (T m) (encUnary m)) := by
    have h1 := (hM m).1
    simpa only [encBits, Function.Embedding.coe_refl, PMF.map_id] using h1
  have hx_supp : x ∈ (ProbComp.eval (A m)).support := by
    rw [PMF.mem_support_iff]
    intro h0
    simp [h0] at hprob
    linarith
  have hxT : x.length ≤ T m := by
    have hA' : ComputesInTimeOn encUnary encBits T A := ⟨k, State, hfin, M, hM⟩
    simpa only [encBits_apply] using hA'.length_le m hx_supp
  have hheavy_x : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤
      (ProbComp.eval (M.runClosed (T m) (encUnary m)) x).toReal := by
    rw [← hAm_eq]
    exact (two_pow_neg_codingProbExp_le hδ).trans hprob
  have hprob_enc := codingEncoder_prob_ge M m ℓ (T m) x (codingProbExp_pos δ) hxT (hM m).2 hheavy_x
  dsimp only at hprob_enc
  refine ⟨?_, hprob_enc⟩
  by_contra hlt
  have hempty :
      { p | ∃ t_dec, IsRKtRepr x p t_dec ∧ rKtCost p t_dec ≤ B } = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro t_dec hrepr hcost
    exact hlt ((rKt_le_of_isRKtRepr hrepr).trans hcost)
  rw [hempty] at hprob_enc
  simp at hprob_enc
  linarith

/-- **Theorem 1 (Introduction statement — Efficient Coding Theorem for `rKt`)**:
Direct statement matching Theorem 1 of Section 1.1.1, proved by Theorem 16. -/
theorem theorem_1_codingTheorem :
    ∃ (C₀ C₁ C₂ : ℕ) (Enc : ((List Bool × ℕ) × ℕ) × List Bool → ProbComp (List Bool)),
      IsPPTOn encCodingEncoderInput encBits Enc ∧
      ∀ (A : ℕ → ProbComp (List Bool)) (T : ℕ → ℕ),
        ComputesInTimeOn encUnary encBits T A →
        ∃ (code_A : List Bool),
          ∀ (m : ℕ) (x : List Bool) (δ : ℝ),
            0 < δ →
            δ ≤ (ProbComp.eval (A m) x).toReal →
            let ℓ := codingProbExp δ
            let B := C₀ * (ℓ + Nat.clog 2 (T m + 1) + Nat.clog 2 (m + 1) + 1) +
              C₁ * code_A.length + C₂
            rKt x ≤ B ∧
            (99 / 100 : ℝ) ≤
              ((ProbComp.eval (Enc (((code_A, m), ℓ), x))).toOuterMeasure
                { p | ∃ t_dec, IsRKtRepr x p t_dec ∧ rKtCost p t_dec ≤ B }).toReal :=
  theorem_16_codingTheorem

end Papers.lipics_icalp_2021_94
