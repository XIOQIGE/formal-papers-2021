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

public import Papers.lipics_icalp_2021_94.KtSearchToDecision
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

/-!
# Exponential-Time Promise Classes, `rKt` Prefix Compression, and `GapRKt ∈ PromiseBPE`

This module provides the structural complexity ingredients for Theorem 4 (Strong Time Hierarchy
Theorem for Sampling Distributions):

1. Canonical exponential-time promise classes `PromiseE` (`promiseClass (E enc)`),
   `PromiseBPTIME`, and `PromiseBPE` built directly on `Cslib.Complexity.PromiseProblem`,
   `Cslib.Complexity.E`, and `Turing.MultiTapePTM`.
2. `rKt_take_le`: prefix monotonicity `rKt (z.take m) ≤ C_pref * (rKt z + 1)` for every
   `m ≤ z.length`, proved via Theorem 16 applied to the universal prefix sampler.
3. `card_rKt_le` and `exists_high_rKt_string`: counting bound showing that at most `2 · 2^k`
   strings of length `m` have `rKt(y) ≤ k`, so every length `m ≥ 4` admits a string with
   `rKt(y) ≥ m / 2`.
4. `GapRKt` and `gapRKt_mem_promiseBPE`: the gap `rKt` promise problem (distinguishing
   `rKt(x) ≤ |x| / C_gap` from `rKt(x) ≥ |x| / 2`) lies unconditionally in `PromiseBPE encBits`.

## Main definitions

* `Papers.lipics_icalp_2021_94.PromiseE`, `PromiseBPE`: exponential-time deterministic and
  bounded-error probabilistic promise classes, built directly on `Cslib.Complexity.E` and
  `Cslib.Complexity.PromiseBPTIME`.
* `Papers.lipics_icalp_2021_94.gapRKtFactor`, `GapRKt`: the gap `rKt` promise problem.

## Main results

* `Papers.lipics_icalp_2021_94.rKt_take_le`: linear prefix bound for `rKt`.
* `Papers.lipics_icalp_2021_94.card_rKt_le`, `exists_high_rKt_string`: counting lower bound.
* `Papers.lipics_icalp_2021_94.gapRKt_mem_promiseBPE`: `GapRKt ∈ PromiseBPE encBits`.
-/

public section

namespace Papers.lipics_icalp_2021_94

open Cslib Cslib.BitString Cslib.Probability Cslib.Complexity
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Finset BigOperators
open scoped ENNReal

/-! ### Exponential-Time Promise Classes `PromiseE` and `PromiseBPE` -/

/-- Deterministic exponential-time promise problems `Promise-E = promiseClass (E enc)`. -/
@[expose] def PromiseE {α : Type*} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  promiseClass (E enc)

/-- Bounded-error probabilistic linear-exponential-time promise class `Promise-BPE`, built
directly on the canonical `Cslib.Complexity.PromiseBPTIME`. -/
@[expose] def PromiseBPE {α : Type*} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  { Q | ∃ d : ℕ, Q ∈ PromiseBPTIME enc fun n => 2 ^ (d * n) }

/-! ### Prefix Monotonicity `rKt (z.take m) ≤ C_pref * (rKt z + 1)` via Theorem 16 -/

/-- Randomized polynomial-time sampler outputting a random prefix of `z`. -/
private noncomputable def randomPrefix (z : List Bool) : ProbComp (List Bool) :=
  (fun s => z.take (min z.length (Decoder.nat.decode (decodePrefixWord s)))) <$>
    BitString.sampleList (Nat.clog 2 (z.length + 1) + 1)

private theorem isPPTOn_randomPrefix : IsPPTOn encBits encBits randomPrefix := by
  have hlen : ComputableInPolyTime (fun z : List Bool => z.length) encBits encUnary :=
    Decoder.unary.computableInPolyTime
  have hlen1 := ComputableInPolyTime.unary_add' hlen (ComputableInPolyTime.const 1)
  have hcount : ComputableInPolyTime (fun z : List Bool => Nat.clog 2 (z.length + 1) + 1)
      encBits encUnary :=
    ComputableInPolyTime.unary_add' ((ComputableInPolyTime.unary_clog_const 2).comp hlen1)
      (ComputableInPolyTime.const 1)
  have hdet : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        p.1.take (min p.1.length (Decoder.nat.decode (decodePrefixWord p.2))))
      (encPair encBits encBits) encBits := by
    have hz := ComputableInPolyTime.fst encBits encBits
    have hs := ComputableInPolyTime.snd encBits encBits
    have hzlen := Decoder.unary.computableInPolyTime.comp hz
    have hdec := Decoder.nat.computableInPolyTime.comp
      (computableInPolyTime_decodePrefixWord.comp hs)
    have hmin := ComputableInPolyTime.binary_min_unary' hzlen hdec
    exact ComputableInPolyTime.bitsTakeWithInput hz hmin
  exact IsPPTOn.of_seeded hcount hdet

/-- Universal prefix sampler: runs `U(1^k)` and outputs a random prefix of its output. -/
private noncomputable def prefixUniversalSampler (k : ℕ) : ProbComp (List Bool) := do
  let z ← universalSampler k
  randomPrefix z

private theorem prefixUniversalSampler_time :
    ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧
      ComputesInTimeOn encUnary encBits (fun k => C * 2 ^ (D * k)) prefixUniversalSampler := by
  obtain ⟨C_U, D_U, hCU, hDU, hU⟩ := claim_19_universalSampler_time
  obtain ⟨t_p, hpoly_p, hp⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp isPPTOn_randomPrefix
  obtain ⟨c_p, d_p, hcp⟩ := hpoly_p.exists_le
  have hbound : ∀ k z, z ∈ (ProbComp.eval (universalSampler k)).support →
      t_p z ≤ c_p * (C_U + 1) ^ d_p * 2 ^ (d_p * D_U * k) := by
    intro k z hz
    have hlen : z.length ≤ C_U * 2 ^ (D_U * k) := by
      simpa only [encBits_apply] using hU.length_le k hz
    have h1 : z.length + 1 ≤ (C_U + 1) * 2 ^ (D_U * k) := by
      have : 1 ≤ 2 ^ (D_U * k) := Nat.one_le_two_pow
      nlinarith
    calc t_p z ≤ c_p * (z.length + 1) ^ d_p := by simpa only [encBits_apply] using hcp z
      _ ≤ c_p * ((C_U + 1) * 2 ^ (D_U * k)) ^ d_p :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 d_p)
      _ = c_p * ((C_U + 1) ^ d_p * (2 ^ (D_U * k)) ^ d_p) := by rw [mul_pow]
      _ = c_p * (C_U + 1) ^ d_p * 2 ^ (d_p * D_U * k) := by
          rw [← pow_mul, show D_U * k * d_p = d_p * D_U * k by ring]; ring
  have hbind := hU.bind hp hbound
  let D := max D_U (d_p * D_U)
  let C := 2 * C_U + c_p * (C_U + 1) ^ d_p + 4
  refine ⟨C, D, by dsimp only [C]; omega, by dsimp only [D]; omega, hbind.mono fun k => ?_⟩
  have h1 : 2 ^ (D_U * k) ≤ 2 ^ (D * k) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right k (le_max_left _ _))
  have h2 : 2 ^ (d_p * D_U * k) ≤ 2 ^ (D * k) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right k (le_max_right _ _))
  have h1' := Nat.mul_le_mul_left (2 * C_U) h1
  have h2' := Nat.mul_le_mul_left (c_p * (C_U + 1) ^ d_p) h2
  have h3 : 1 ≤ 2 ^ (D * k) := Nat.one_le_two_pow
  have hmul : 2 * (C_U * 2 ^ (D_U * k)) = 2 * C_U * 2 ^ (D_U * k) := (mul_assoc _ _ _).symm
  have hCeq : C * 2 ^ (D * k) =
      2 * C_U * 2 ^ (D * k) + c_p * (C_U + 1) ^ d_p * 2 ^ (D * k) + 4 * 2 ^ (D * k) := by
    dsimp only [C]; ring
  omega

private lemma uniformList_point_mass (L : ℕ) (s : List Bool) (hs : s.length = L) :
    BitString.uniformList L s = ((2 : ENNReal) ^ L)⁻¹ := by
  have h := BitString.uniformList_map_apply (id : List Bool → List Bool) L s
  simp only [PMF.map_id, id_eq] at h
  rw [h]
  have hcard : (Finset.univ.filter fun r : Fin L → Bool => List.ofFn r = s).card = 1 := by
    have huniq : Finset.univ.filter (fun r : Fin L → Bool => List.ofFn r = s) =
        {fun i : Fin L => s[i.val]'(by omega)} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hr
        funext i
        have := congrArg (fun l => l[i.val]?) hr
        rw [List.getElem?_ofFn, dite_eq_left i.isLt,
          List.getElem?_eq_getElem (by omega : i.val < s.length)] at this
        exact Option.some.inj this
      · intro hr
        subst hr
        refine List.ext_getElem (by simp [hs]) fun i hi _ => by rw [List.getElem_ofFn]
    rw [huniq, Finset.card_singleton]
  rw [hcard, Nat.cast_one, one_div]

/-- **Prefix monotonicity of `rKt`**: for every string `z` and prefix length `m ≤ |z|`,
`rKt (z.take m) ≤ C_pref * (rKt z + 1)` for a universal constant `C_pref`. -/
theorem rKt_take_le :
    ∃ C_pref : ℕ, 1 ≤ C_pref ∧ ∀ (z : List Bool) (m : ℕ), m ≤ z.length →
      rKt (z.take m) ≤ C_pref * (rKt z + 1) := by
  obtain ⟨C_p, D_p, hCp, hDp, hTime⟩ := prefixUniversalSampler_time
  obtain ⟨C₀, C₁, C₂, Enc, _, hCod⟩ := theorem_16_codingTheorem
  obtain ⟨code_P, hcode⟩ := hCod prefixUniversalSampler (fun k => C_p * 2 ^ (D_p * k)) hTime
  let C_pref := C₀ * (D_p + Nat.clog 2 (C_p + 1) + 20) + C₁ * code_P.length + C₂ + 10
  refine ⟨C_pref, by dsimp only [C_pref]; omega, fun z m hm => ?_⟩
  set k := max 1 (rKt z)
  have hk_pos : 1 ≤ k := le_max_left _ _
  have hrKt_z : rKt z ≤ k := le_max_right _ _
  have hzlen_le : z.length ≤ 2 ^ k := by
    have hcl := (clog_length_le_rKt z).trans hrKt_z
    exact (Nat.le_pow_clog (by omega) z.length).trans (Nat.pow_le_pow_right (by omega) hcl)
  have hclog_z : Nat.clog 2 (z.length + 1) ≤ k + 1 := by
    have h1 : z.length + 1 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    exact Nat.clog_le_of_le_pow h1
  set L := Nat.clog 2 (z.length + 1)
  have hm_lt : m < 2 ^ L := by
    have h1 : m < z.length + 1 := by omega
    exact lt_of_lt_of_le h1 (Nat.le_pow_clog (by omega) (z.length + 1))
  have hm_enc : (encNat m).length ≤ L := length_encNat_le_of_lt_two_pow hm_lt
  let s_m : List Bool := List.replicate (L - (encNat m).length) false ++ true :: encNat m
  have hsm_len : s_m.length = L + 1 := by
    simp only [s_m, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hsm_dec : Decoder.nat.decode (decodePrefixWord s_m) = m := by
    rw [decodePrefixWord_replicate_false, Decoder.nat.decode_enc]
  have hrand_ge : ((2 : ENNReal) ^ (L + 1))⁻¹ ≤ ProbComp.eval (randomPrefix z) (z.take m) := by
    rw [randomPrefix, ProbComp.eval_map, BitString.eval_sampleList, PMF.map_apply]
    have hterm : ((2 : ENNReal) ^ (L + 1))⁻¹ =
        (fun s => if z.take m = z.take (min z.length (Decoder.nat.decode (decodePrefixWord s))) then
          BitString.uniformList (L + 1) s else 0) s_m := by
      dsimp only
      rw [hsm_dec, Nat.min_eq_right hm, ite_eq_left rfl, uniformList_point_mass (L + 1) s_m hsm_len]
    rw [hterm]
    convert le_tsum (fun s =>
      if z.take m = z.take (min z.length (Decoder.nat.decode (decodePrefixWord s))) then
        BitString.uniformList (L + 1) s else 0) s_m
  have hprob_enn : ProbComp.eval (universalSampler k) z * ((2 : ENNReal) ^ (L + 1))⁻¹ ≤
      ProbComp.eval (prefixUniversalSampler k) (z.take m) := by
    rw [prefixUniversalSampler, ProbComp.eval_bind, PMF.bind_apply]
    calc ProbComp.eval (universalSampler k) z * ((2 : ENNReal) ^ (L + 1))⁻¹
        ≤ ProbComp.eval (universalSampler k) z * ProbComp.eval (randomPrefix z) (z.take m) :=
          mul_le_mul_right hrand_ge _
      _ ≤ ∑' z', ProbComp.eval (universalSampler k) z' *
            ProbComp.eval (randomPrefix z') (z.take m) :=
          le_tsum (fun z' => ProbComp.eval (universalSampler k) z' *
            ProbComp.eval (randomPrefix z') (z.take m)) z
  have hprob_real := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hprob_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    at hprob_real
  have hU_prob := claim_20_universalSampler_prob hrKt_z
  have hdelta_le : (2 : ℝ) ^ (-((3 * k + 3 : ℕ) : ℤ)) ≤
      (ProbComp.eval (prefixUniversalSampler k) (z.take m)).toReal := by
    have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    have hinv_k : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / (k : ℝ) := by
      rw [one_div]; exact inv_anti₀ (by exact_mod_cast hk_pos) hk_pow
    have hL_pow : (2 : ℝ) ^ (L + 1) ≤ (2 : ℝ) ^ (k + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hinv_L : ((2 : ℝ) ^ (k + 2))⁻¹ ≤ ((2 : ℝ) ^ (L + 1))⁻¹ :=
      inv_anti₀ (by positivity) hL_pow
    have h2m_eq : (2 : ℝ) ^ (-((3 * k + 3 : ℕ) : ℤ)) =
        (((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (-(k : ℤ)) * (1 / 2)) * ((2 : ℝ) ^ (k + 2))⁻¹ := by
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
        show 3 * k + 3 = k + k + (k + 2) + 1 by ring]
      simp only [pow_add, pow_one]
      have h1 : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h1]
    have hstep1 : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (-(k : ℤ)) * (1 / 2) ≤
        (1 / (k : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) * (2 / 3) := by
      have h2neg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hinv_k h2neg
      have hnn : (0 : ℝ) ≤ (1 / (k : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) := by positivity
      linarith
    have hstep2 : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (-(k : ℤ)) * (1 / 2) ≤
        (ProbComp.eval (universalSampler k) z).toReal := hstep1.trans hU_prob
    calc (2 : ℝ) ^ (-((3 * k + 3 : ℕ) : ℤ))
        = (((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (-(k : ℤ)) * (1 / 2)) * ((2 : ℝ) ^ (k + 2))⁻¹ := h2m_eq
      _ ≤ (ProbComp.eval (universalSampler k) z).toReal * ((2 : ℝ) ^ (L + 1))⁻¹ :=
          mul_le_mul hstep2 hinv_L (by positivity) ENNReal.toReal_nonneg
      _ ≤ (ProbComp.eval (prefixUniversalSampler k) (z.take m)).toReal := hprob_real
  have hcod_z := (hcode k (z.take m) ((2 : ℝ) ^ (-((3 * k + 3 : ℕ) : ℤ)))
    (by positivity) hdelta_le).1
  rw [codingProbExp_two_pow_neg (3 * k + 3) (by omega)] at hcod_z
  have hclog_T : Nat.clog 2 (C_p * 2 ^ (D_p * k) + 1) ≤ Nat.clog 2 (C_p + 1) + D_p * k + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    have hC : C_p + 1 ≤ 2 ^ Nat.clog 2 (C_p + 1) := Nat.le_pow_clog (by omega) (C_p + 1)
    have h2p : 1 ≤ 2 ^ (D_p * k) := Nat.one_le_two_pow
    calc C_p * 2 ^ (D_p * k) + 1 ≤ (C_p + 1) * 2 ^ (D_p * k) := by nlinarith
      _ ≤ 2 ^ Nat.clog 2 (C_p + 1) * 2 ^ (D_p * k) := Nat.mul_le_mul_right _ hC
      _ = 2 ^ (Nat.clog 2 (C_p + 1) + D_p * k) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (Nat.clog 2 (C_p + 1) + D_p * k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hclog_k : Nat.clog 2 (k + 1) ≤ k :=
    Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := k); omega)
  have hk_le : k ≤ rKt z + 1 := by dsimp only [k]; omega
  have hsum : 3 * k + 3 + Nat.clog 2 (C_p * 2 ^ (D_p * k) + 1) + Nat.clog 2 (k + 1) + 1 ≤
      (D_p + Nat.clog 2 (C_p + 1) + 20) * (rKt z + 1) := by
    have hDk : D_p * k ≤ D_p * (rKt z + 1) := Nat.mul_le_mul_left _ hk_le
    have hCk : Nat.clog 2 (C_p + 1) ≤ Nat.clog 2 (C_p + 1) * (rKt z + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have heq : (D_p + Nat.clog 2 (C_p + 1) + 20) * (rKt z + 1) =
        D_p * (rKt z + 1) + Nat.clog 2 (C_p + 1) * (rKt z + 1) + 20 * (rKt z + 1) := by ring
    omega
  have hmul := Nat.mul_le_mul_left C₀ hsum
  have hCpref_eq : C_pref * (rKt z + 1) =
      C₀ * ((D_p + Nat.clog 2 (C_p + 1) + 20) * (rKt z + 1)) +
      (C₁ * code_P.length + C₂ + 10) * (rKt z + 1) := by dsimp only [C_pref]; ring
  have hconst : C₁ * code_P.length + C₂ ≤ (C₁ * code_P.length + C₂ + 10) * (rKt z + 1) := by
    have := Nat.le_mul_of_pos_right (C₁ * code_P.length + C₂ + 10) (by omega : 0 < rKt z + 1)
    omega
  omega

/-! ### Counting Bound for `rKt` -/

/-- At most `2 · 2^k` strings of length `m` have `rKt(y) ≤ k`. -/
theorem card_rKt_le (m k : ℕ) :
    (Finset.univ.filter fun v : Fin m → Bool => rKt (List.ofFn v) ≤ k).card ≤ 2 * 2 ^ k := by
  classical
  have hex : ∀ v : Fin m → Bool, rKt (List.ofFn v) ≤ k →
      ∃ idx < 2 * 2 ^ k, (2 / 3 : ℝ) ≤ universalRTMProb (progOfIdx idx) (2 ^ k) (List.ofFn v) := by
    intro v hv
    obtain ⟨p, t, hcost, hrepr⟩ := rKt_spec (List.ofFn v)
    have hplen : p.length ≤ k := length_le_of_rKtCost_le (hcost.le.trans hv)
    have htle : t ≤ 2 ^ k := by
      have hcl : Nat.clog 2 t ≤ k := clog_le_of_rKtCost_le (hcost.le.trans hv)
      exact (Nat.le_pow_clog (by omega) t).trans (Nat.pow_le_pow_right (by omega) hcl)
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := exists_progOfIdx_eq hplen
    refine ⟨idx, hidx_lt, ?_⟩
    rw [hidx_eq]
    exact hrepr.trans (universalRTMProb_mono p _ htle)
  let f : (Fin m → Bool) → ℕ := fun v =>
    if h : rKt (List.ofFn v) ≤ k then (hex v h).choose else 0
  have hmaps : Set.MapsTo f
      (Finset.univ.filter fun v : Fin m → Bool => rKt (List.ofFn v) ≤ k : Set (Fin m → Bool))
      (Finset.range (2 * 2 ^ k) : Set ℕ) := by
    intro v hv
    have hvk : rKt (List.ofFn v) ≤ k := (Finset.mem_filter.mp hv).2
    simp only [Finset.mem_coe, Finset.mem_range, f, dite_eq_left hvk]
    exact (hex v hvk).choose_spec.1
  have hinj : Set.InjOn f
      (Finset.univ.filter fun v : Fin m → Bool => rKt (List.ofFn v) ≤ k : Set (Fin m → Bool)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 : rKt (List.ofFn v₁) ≤ k := (Finset.mem_filter.mp hv₁).2
    have h2 : rKt (List.ofFn v₂) ≤ k := (Finset.mem_filter.mp hv₂).2
    simp only [f, dite_eq_left h1, dite_eq_left h2] at heq
    set idx := (hex v₁ h1).choose
    have hp1 : (2 / 3 : ℝ) ≤ universalRTMProb (progOfIdx idx) (2 ^ k) (List.ofFn v₁) :=
      (hex v₁ h1).choose_spec.2
    have hp2 : (2 / 3 : ℝ) ≤ universalRTMProb (progOfIdx idx) (2 ^ k) (List.ofFn v₂) := by
      rw [heq]; exact (hex v₂ h2).choose_spec.2
    by_contra hne
    have hne_list : List.ofFn v₁ ≠ List.ofFn v₂ := fun hl =>
      hne (List.ofFn_injective hl)
    have hsum := sum_universalRTMProb_le_one (progOfIdx idx) (2 ^ k) {List.ofFn v₁, List.ofFn v₂}
    rw [Finset.sum_pair hne_list] at hsum
    linarith
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  simpa only [Finset.card_range] using hle

/-- Every length `m ≥ 4` has a string `y ∈ {0, 1}^m` with `rKt(y) ≥ m / 2`. -/
theorem exists_high_rKt_string {m : ℕ} (hm : 4 ≤ m) :
    ∃ y : List Bool, y.length = m ∧ m / 2 ≤ rKt y := by
  classical
  have hcard : (Finset.univ.filter fun v : Fin m → Bool => rKt (List.ofFn v) ≤ m / 2 - 1).card <
      (Finset.univ : Finset (Fin m → Bool)).card := by
    have h1 := card_rKt_le m (m / 2 - 1)
    have h2 : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
      simp [Fintype.card_bool]
    rw [h2]
    have hpow : 2 * 2 ^ (m / 2 - 1) = 2 ^ (m / 2) := by
      rw [show 2 * 2 ^ (m / 2 - 1) = 2 ^ ((m / 2 - 1) + 1) by rw [pow_succ, mul_comm],
        Nat.sub_add_cancel (by omega)]
    have hlt : 2 ^ (m / 2) < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
  exact ⟨List.ofFn v, List.length_ofFn, by omega⟩

/-! ### The Gap-`rKt` Promise Problem and `GapRKt ∈ PromiseBPE` -/

/-- If any program of length `≤ k` outputs `x` within `2^k` steps w.p. `≥ 1 / 3`, then
`rKt(x) ≤ K_gap * (k + 1)` for a fixed universal constant `K_gap`. -/
private theorem exists_gap_constant :
    ∃ K_gap : ℕ, 4 ≤ K_gap ∧
      ∀ (x p : List Bool) (k : ℕ), 1 ≤ k → p.length ≤ k →
        (1 / 3 : ℝ) ≤ universalRTMProb p (2 ^ k) x → rKt x ≤ K_gap * (k + 1) := by
  obtain ⟨C_U, D_U, hCU, hDU, hU_time⟩ := claim_19_universalSampler_time
  obtain ⟨C₀, C₁, C₂, Enc, _, hCod⟩ := theorem_16_codingTheorem
  obtain ⟨code_U, hcode⟩ := hCod universalSampler (fun m => C_U * 2 ^ (D_U * m)) hU_time
  let K_gap := C₀ * (2 * D_U + Nat.clog 2 (C_U + 1) + 20) + C₁ * code_U.length + C₂ + 10
  refine ⟨K_gap, by dsimp only [K_gap]; omega, fun x p k hk hplen hprob => ?_⟩
  have herKt : erKtWith (1 / 3) x ≤ 2 * k := by
    refine (erKtWith_le_of_isRKtReprWith hprob).trans ?_
    rw [rKtCost_eq_add_clog, Nat.clog_pow 2 k (by omega)]
    omega
  have hU_prob := claim_20_universalSampler_prob_with (by norm_num) (by norm_num) herKt
  have hdelta_le : (2 : ℝ) ^ (-((4 * k + 4 : ℕ) : ℤ)) ≤
      (ProbComp.eval (universalSampler (2 * k)) x).toReal := by
    have h2k_pow : ((2 * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
      exact_mod_cast Nat.lt_two_pow_self.le
    have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
    have hinv : ((2 : ℝ) ^ (2 * k))⁻¹ ≤ 1 / ((2 * k : ℕ) : ℝ) := by
      rw [one_div]; exact inv_anti₀ h2k_pos h2k_pow
    have heq : (2 : ℝ) ^ (-((4 * k + 4 : ℕ) : ℤ)) =
        ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) * (1 / 16) := by
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
        show 4 * k + 4 = 2 * k + 2 * k + 4 by ring]
      simp only [pow_add]
      have h1 : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
      field_simp [h1]
      norm_num
    have hstep : ((2 : ℝ) ^ (2 * k))⁻¹ * (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) * (1 / 16) ≤
        (1 / ((2 * k : ℕ) : ℝ)) * (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) * (1 / 3) := by
      have hneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hinv hneg
      have hnn : (0 : ℝ) ≤ (1 / ((2 * k : ℕ) : ℝ)) * (2 : ℝ) ^ (-((2 * k : ℕ) : ℤ)) := by
        positivity
      linarith
    rw [heq]
    exact hstep.trans hU_prob
  have hcod_x := (hcode (2 * k) x ((2 : ℝ) ^ (-((4 * k + 4 : ℕ) : ℤ)))
    (by positivity) hdelta_le).1
  rw [codingProbExp_two_pow_neg (4 * k + 4) (by omega)] at hcod_x
  have hclog_T : Nat.clog 2 (C_U * 2 ^ (D_U * (2 * k)) + 1) ≤
      Nat.clog 2 (C_U + 1) + 2 * D_U * k + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    have hC : C_U + 1 ≤ 2 ^ Nat.clog 2 (C_U + 1) := Nat.le_pow_clog (by omega) _
    have h2p : 1 ≤ 2 ^ (D_U * (2 * k)) := Nat.one_le_two_pow
    have hDk : D_U * (2 * k) = 2 * D_U * k := by ring
    rw [hDk] at h2p ⊢
    calc C_U * 2 ^ (2 * D_U * k) + 1 ≤ (C_U + 1) * 2 ^ (2 * D_U * k) := by nlinarith
      _ ≤ 2 ^ Nat.clog 2 (C_U + 1) * 2 ^ (2 * D_U * k) := Nat.mul_le_mul_right _ hC
      _ = 2 ^ (Nat.clog 2 (C_U + 1) + 2 * D_U * k) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (Nat.clog 2 (C_U + 1) + 2 * D_U * k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hclog_2k : Nat.clog 2 (2 * k + 1) ≤ 2 * k :=
    Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := 2 * k); omega)
  have hsum : 4 * k + 4 + Nat.clog 2 (C_U * 2 ^ (D_U * (2 * k)) + 1) + Nat.clog 2 (2 * k + 1) + 1 ≤
      (2 * D_U + Nat.clog 2 (C_U + 1) + 20) * (k + 1) := by
    have h1 : 2 * D_U * k ≤ 2 * D_U * (k + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : Nat.clog 2 (C_U + 1) ≤ Nat.clog 2 (C_U + 1) * (k + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have heq : (2 * D_U + Nat.clog 2 (C_U + 1) + 20) * (k + 1) =
        2 * D_U * (k + 1) + Nat.clog 2 (C_U + 1) * (k + 1) + 20 * (k + 1) := by ring
    omega
  have hmul := Nat.mul_le_mul_left C₀ hsum
  have hKg : K_gap * (k + 1) =
      C₀ * ((2 * D_U + Nat.clog 2 (C_U + 1) + 20) * (k + 1)) +
      (C₁ * code_U.length + C₂ + 10) * (k + 1) := by dsimp only [K_gap]; ring
  have hconst : C₁ * code_U.length + C₂ ≤ (C₁ * code_U.length + C₂ + 10) * (k + 1) := by
    have := Nat.le_mul_of_pos_right (C₁ * code_U.length + C₂ + 10) (by omega : 0 < k + 1)
    omega
  omega

/-- Universal gap constant `C_gap = 4 * K_gap ≥ 16` for `GapRKt`. -/
noncomputable def gapRKtFactor : ℕ := 4 * exists_gap_constant.choose

theorem gapRKtFactor_ge : 16 ≤ gapRKtFactor := by
  have := exists_gap_constant.choose_spec.1
  unfold gapRKtFactor; omega

/-- The gap `rKt` promise problem: distinguish `rKt(x) ≤ |x| / C_gap` (`yes`) from
`rKt(x) ≥ |x| / 2` (`no`) on strings of length `≥ 4 * C_gap`. -/
noncomputable def GapRKt : PromiseProblem (List Bool) where
  yes := { x | 4 * gapRKtFactor ≤ x.length ∧ rKt x ≤ x.length / gapRKtFactor }
  no := { x | 4 * gapRKtFactor ≤ x.length ∧ x.length / 2 ≤ rKt x }
  disjoint := by
    rw [Set.disjoint_left]
    rintro x ⟨hx_len, hx1⟩ ⟨_, hx2⟩
    have hC := gapRKtFactor_ge
    have hdiv : x.length / gapRKtFactor < x.length / 2 := by
      have hmul1 : x.length / gapRKtFactor * gapRKtFactor ≤ x.length := Nat.div_mul_le_self _ _
      have hdm2 := Nat.div_add_mod x.length 2
      have hm2 : x.length % 2 < 2 := Nat.mod_lt _ (by omega)
      nlinarith
    omega

theorem mem_GapRKt_yes (x : List Bool) :
    x ∈ GapRKt.yes ↔ 4 * gapRKtFactor ≤ x.length ∧ rKt x ≤ x.length / gapRKtFactor :=
  Iff.rfl

theorem mem_GapRKt_no (x : List Bool) :
    x ∈ GapRKt.no ↔ 4 * gapRKtFactor ≤ x.length ∧ x.length / 2 ≤ rKt x :=
  Iff.rfl

/-! ### Bounded-Error Exponential-Time Algorithm Deciding `GapRKt` -/

private lemma lower_chernoff_base :
    (Real.exp (-(1 / 4 : ℝ)) / (1 - (1 / 4 : ℝ)) ^ (1 - (1 / 4 : ℝ))) ^ (4 : ℝ) ≤ 8 / 9 := by
  have he : (8 / 3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h34 : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
  rw [h34, Real.div_rpow (Real.exp_pos _).le (by positivity),
    ← Real.exp_mul, ← Real.rpow_mul (by positivity)]
  have h1 : (-(1 / 4 : ℝ)) * 4 = -1 := by norm_num
  have h2 : (3 / 4 : ℝ) * 4 = (3 : ℕ) := by norm_num
  rw [h1, h2, Real.rpow_natCast, Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [div_le_iff₀ (by positivity)]
  have hinv : (Real.exp 1)⁻¹ ≤ 3 / 8 := by
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  nlinarith

private lemma upper_chernoff_base :
    (Real.exp (1 / 2 : ℝ) / (1 + (1 / 2 : ℝ)) ^ (1 + (1 / 2 : ℝ))) ^ (2 : ℝ) ≤ 8 / 9 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h32 : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
  rw [h32, Real.div_rpow (Real.exp_pos _).le (by positivity),
    ← Real.exp_mul, ← Real.rpow_mul (by positivity)]
  have h1 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  have h2 : (3 / 2 : ℝ) * 2 = (3 : ℕ) := by norm_num
  rw [h1, h2, Real.rpow_natCast, div_le_iff₀ (by positivity)]
  linarith

private lemma flatten_ofFn_drop_take {R N : ℕ} (ω : Fin R → (Fin N → Bool))
    (j : ℕ) (hj : j < R) :
    (((List.ofFn fun i : Fin R => List.ofFn (ω i)).flatten).drop (j * N)).take N =
      List.ofFn (ω ⟨j, hj⟩) := by
  induction R generalizing j with
  | zero => omega
  | succ R ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    rcases j with _ | j
    · simp only [Nat.zero_mul, List.drop_zero]
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      rfl
    · have hj' : j < R := by omega
      have hmul : (j + 1) * N = N + j * N := by ring
      rw [hmul, List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
        List.length_ofFn, Nat.add_sub_cancel_left]
      exact ih (fun i => ω i.succ) j hj'

private lemma uniformList_eq_map_uniformOfFintype (N : ℕ) :
    (PMF.uniformOfFintype (Fin N → Bool)).map List.ofFn = BitString.uniformList N := by
  ext w
  by_cases hw : w.length = N
  · rw [uniformList_point_mass N w hw, PMF.map_apply, tsum_fintype]
    let f₀ : Fin N → Bool := fun i => w[i.val]'(by omega)
    have hf₀ : List.ofFn f₀ = w :=
      List.ext_getElem (by simp [hw]) fun i hi _ => by rw [List.getElem_ofFn]
    rw [Finset.sum_eq_single f₀]
    · rw [ite_eq_left hf₀.symm]
      simp [PMF.uniformOfFintype_apply, Fintype.card_bool]
    · intro r _ hne
      have hwne : w ≠ List.ofFn r := by
        intro heq
        apply hne
        funext i
        have := congrArg (fun l => l[i.val]?) heq
        rw [List.getElem?_ofFn, dite_eq_left i.isLt,
          List.getElem?_eq_getElem (by omega : i.val < w.length)] at this
        exact (Option.some.inj this).symm
      rw [ite_eq_right hwne]
    · intro hnot; exact absurd (Finset.mem_univ f₀) hnot
  · have h0 : BitString.uniformList N w = 0 := by
      by_contra hne
      have hmem : w ∈ (BitString.uniformList N).support := (PMF.mem_support_iff _ _).mpr hne
      exact hw (BitString.length_of_mem_support_uniformList hmem)
    rw [h0, PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : w ≠ List.ofFn r := fun h => hw (by rw [h, List.length_ofFn])
    simp [hne]

private lemma map_flatten_pi_uniform (R N : ℕ) :
    (Cslib.Probability.PMF.pi (fun _ : Fin R => PMF.uniformOfFintype (Fin N → Bool))).map
      (fun ω => (List.ofFn fun i : Fin R => List.ofFn (ω i)).flatten) =
      BitString.uniformList (R * N) := by
  induction R with
  | zero =>
    ext l
    simp only [Nat.zero_mul, PMF.map_apply, List.ofFn_zero, List.flatten_nil]
    have h0 : BitString.uniformList 0 = PMF.pure [] := by
      ext w
      by_cases hw : w = []
      · subst hw; rw [uniformList_point_mass 0 [] rfl]; simp
      · rw [PMF.pure_apply_of_ne _ _ hw]
        by_contra hne
        have hmem : w ∈ (BitString.uniformList 0).support := (PMF.mem_support_iff _ _).mpr hne
        have hlen := BitString.length_of_mem_support_uniformList hmem
        exact hw (List.eq_nil_of_length_eq_zero hlen)
    rw [h0, PMF.pure_apply, tsum_fintype]
    by_cases hl : l = []
    · subst hl
      simp only [ite_true]
      have hts := (Cslib.Probability.PMF.pi
        (fun _ : Fin 0 => PMF.uniformOfFintype (Fin N → Bool))).tsum_coe
      rw [tsum_fintype] at hts
      exact hts
    · simp [hl]
  | succ R ih =>
    rw [Cslib.Probability.PMF.pi_fin_succ, PMF.map_bind]
    have hsplit : BitString.uniformList ((R + 1) * N) =
        (BitString.uniformList N).bind fun a =>
          (BitString.uniformList (R * N)).map fun b => a ++ b := by
      rw [show (R + 1) * N = N + R * N by ring]
      have h := BitString.uniformList_bind_split N (R * N) (fun a b => PMF.pure (a ++ b))
      have hid : (BitString.uniformList (N + R * N)).bind
          (fun c => PMF.pure (c.take N ++ c.drop N)) = BitString.uniformList (N + R * N) := by
        simp only [List.take_append_drop, PMF.bind_pure]
      rw [← hid, h]
      rfl
    rw [hsplit, ← uniformList_eq_map_uniformOfFintype N, PMF.bind_map, ← ih]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
    dsimp only [Function.comp_def]
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext ω
    simp [List.ofFn_succ, List.flatten_cons]

/-- Single-trial simulation test for `GapRKt`. -/
private noncomputable def gapRKtTrialHit (x : List Bool) (N idx : ℕ) (r : List Bool) : Bool :=
  let prog := progOfIdx idx
  let res := Universal.universal (decodeDesc (unframe prog),
    (encPair encBits encBits (dropFrame prog, r)).map eBit, N)
  if res.2 then decide (res.1.map (· != 0) = x) else false

private theorem computableInPolyTime_gapRKtTrialHit :
    ComputableInPolyTime
      (fun q : (List Bool × (ℕ × ℕ)) × List Bool =>
        gapRKtTrialHit q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair encBits (encPair encUnary encUnary)) encBits) encBool := by
  let encS := encPair encBits (encPair encUnary encUnary)
  have h1 := ComputableInPolyTime.fst encS encBits
  have hr := ComputableInPolyTime.snd encS encBits
  have hx := (ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp h1
  have hNidx := (ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp h1
  have hN := (ComputableInPolyTime.fst encUnary encUnary).comp hNidx
  have hidx := (ComputableInPolyTime.snd encUnary encUnary).comp hNidx
  have hprog := computableInPolyTime_progOfIdx.comp hidx
  have hd := computableInPolyTime_decodeDesc.comp (computableInPolyTime_unframe.comp hprog)
  have hdrop := computableInPolyTime_dropFrame.comp hprog
  have hinp := computableInPolyTime_map_eBit.comp
    (ComputableInPolyTime.encoding_comp (hdrop.prod hr))
  have hsim := computableInPolyTime_universal.comp (hd.prod (hinp.prod hN))
  have hsim1 := (ComputableInPolyTime.fst (encList encUnary) encBool).comp hsim
  have hsim2 := (ComputableInPolyTime.snd (encList encUnary) encBool).comp hsim
  have hy := computableInPolyTime_map_ne_zero.comp hsim1
  exact ComputableInPolyTime.ite' hsim2 (ComputableInPolyTime.decide_eq' hy hx)
    (ComputableInPolyTime.const false)

/-- Deterministic core of the `PromiseBPE` decider for `GapRKt` given `(x, (k, N))` and
`coins` of length `120 * (k + 4) * N`. -/
private noncomputable def gapRKtCheckDet (p : (List Bool × (ℕ × ℕ)) × List Bool) : List Bool :=
  let x := p.1.1
  let k := p.1.2.1
  let N := p.1.2.2
  let coins := p.2
  let R := 120 * (k + 4)
  let chunks := (List.range R).map fun j => (coins.drop (j * N)).take N
  let flags := (List.range (2 * N)).map fun idx =>
    decide (R / 2 ≤ (chunks.map fun r => gapRKtTrialHit x N idx r).count true)
  if decide (1 ≤ flags.count true) then [true] else [false]

private noncomputable def gapRKtAlgCore (inp : List Bool × (ℕ × ℕ)) : ProbComp (List Bool) :=
  (fun coins => gapRKtCheckDet (inp, coins)) <$>
    BitString.sampleList (120 * (inp.2.1 + 4) * inp.2.2)

private abbrev GapRKtInp := List Bool × (ℕ × ℕ)
private abbrev GapRKtPair := GapRKtInp × List Bool

private def encGapInp : GapRKtInp ↪ List Bool :=
  encPair encBits (encPair encUnary encUnary)

private def encGapP : GapRKtPair ↪ List Bool :=
  encPair encGapInp encBits

private def encGapQ : (GapRKtPair × ℕ) ↪ List Bool :=
  encPair encGapP encUnary

private theorem computableInPolyTime_gapRKtTrialBody :
    ComputableInPolyTime
      (fun w : (GapRKtPair × ℕ) × ℕ =>
        gapRKtTrialHit w.1.1.1.1 w.1.1.1.2.2 w.1.2
          ((w.1.1.2.drop (w.2 * w.1.1.1.2.2)).take w.1.1.1.2.2))
      (encPair encGapQ encUnary) encBool := by
  let encW := encPair encGapQ encUnary
  have hw1 : ComputableInPolyTime (fun w : (GapRKtPair × ℕ) × ℕ => w.1)
      encW encGapQ :=
    ComputableInPolyTime.fst encGapQ encUnary
  have hj : ComputableInPolyTime (fun w : (GapRKtPair × ℕ) × ℕ => w.2) encW encUnary :=
    ComputableInPolyTime.snd encGapQ encUnary
  have hwp : ComputableInPolyTime (fun w : (GapRKtPair × ℕ) × ℕ => w.1.1) encW encGapP :=
    (ComputableInPolyTime.fst encGapP encUnary).comp hw1
  have hwIdx : ComputableInPolyTime (fun w : (GapRKtPair × ℕ) × ℕ => w.1.2) encW encUnary :=
    (ComputableInPolyTime.snd encGapP encUnary).comp hw1
  have hwa : ComputableInPolyTime (fun w : (GapRKtPair × ℕ) × ℕ => w.1.1.1) encW encGapInp :=
    (ComputableInPolyTime.fst encGapInp encBits).comp hwp
  have hwCoins : ComputableInPolyTime (fun w : (GapRKtPair × ℕ) × ℕ => w.1.1.2) encW encBits :=
    (ComputableInPolyTime.snd encGapInp encBits).comp hwp
  have hwx : ComputableInPolyTime (fun w : (GapRKtPair × ℕ) × ℕ => w.1.1.1.1) encW encBits :=
    (ComputableInPolyTime.fst encBits (encPair encUnary encUnary)).comp hwa
  have hwN : ComputableInPolyTime (fun w : (GapRKtPair × ℕ) × ℕ => w.1.1.1.2.2) encW encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp hwa)
  have hwOff : ComputableInPolyTime
      (fun w : (GapRKtPair × ℕ) × ℕ => w.2 * w.1.1.1.2.2) encW encUnary :=
    ComputableInPolyTime.unary_mul' hj hwN
  have hwChunk : ComputableInPolyTime
      (fun w : (GapRKtPair × ℕ) × ℕ => (w.1.1.2.drop (w.2 * w.1.1.1.2.2)).take w.1.1.1.2.2)
      encW encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hwCoins hwOff) hwN
  have harg : ComputableInPolyTime
      (fun w : (GapRKtPair × ℕ) × ℕ =>
        ((w.1.1.1.1, (w.1.1.1.2.2, w.1.2)),
          (w.1.1.2.drop (w.2 * w.1.1.1.2.2)).take w.1.1.1.2.2))
      encW (encPair encGapInp encBits) :=
    (hwx.prod (hwN.prod hwIdx)).prod hwChunk
  have hcomp := computableInPolyTime_gapRKtTrialHit.comp harg
  simpa only [Function.comp_def] using hcomp

private theorem computableInPolyTime_gapRKtFlagBody_of
    (f : List Bool → ℕ → ℕ → List Bool → Bool)
    (hf : ComputableInPolyTime
      (fun w : (GapRKtPair × ℕ) × ℕ =>
        f w.1.1.1.1 w.1.1.1.2.2 w.1.2
          ((w.1.1.2.drop (w.2 * w.1.1.1.2.2)).take w.1.1.1.2.2))
      (encPair encGapQ encUnary) encBool) :
    ComputableInPolyTime
      (fun q : GapRKtPair × ℕ =>
        decide ((120 * (q.1.1.2.1 + 4)) / 2 ≤
          (List.range (120 * (q.1.1.2.1 + 4))).countP fun j =>
            f q.1.1.1 q.1.1.2.2 q.2
              ((q.1.2.drop (j * q.1.1.2.2)).take q.1.1.2.2)))
      encGapQ encBool := by
  have hq1 : ComputableInPolyTime (fun q : GapRKtPair × ℕ => q.1) encGapQ encGapP :=
    ComputableInPolyTime.fst encGapP encUnary
  have hqa : ComputableInPolyTime (fun q : GapRKtPair × ℕ => q.1.1) encGapQ encGapInp :=
    (ComputableInPolyTime.fst encGapInp encBits).comp hq1
  have hqk : ComputableInPolyTime (fun q : GapRKtPair × ℕ => q.1.1.2.1) encGapQ encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp hqa)
  have hqR : ComputableInPolyTime (fun q : GapRKtPair × ℕ => 120 * (q.1.1.2.1 + 4))
      encGapQ encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 120)
      (ComputableInPolyTime.unary_add' hqk (ComputableInPolyTime.const 4))
  have hqRangeR : ComputableInPolyTime
      (fun q : GapRKtPair × ℕ => List.range (120 * (q.1.1.2.1 + 4)))
      encGapQ (encList encUnary) :=
    ComputableInPolyTime.unary_range' hqR
  have hqR2 : ComputableInPolyTime (fun q : GapRKtPair × ℕ => (120 * (q.1.1.2.1 + 4)) / 2)
      encGapQ encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp hqR
  have hhits := ComputableInPolyTime.countPWithInput
    (test := fun q j =>
      f q.1.1.1 q.1.1.2.2 q.2 ((q.1.2.drop (j * q.1.1.2.2)).take q.1.1.2.2))
    hqRangeR hf
  exact ComputableInPolyTime.unary_le' hqR2 hhits

private theorem computableInPolyTime_gapRKtDet_of
    (f : List Bool → ℕ → ℕ → List Bool → Bool)
    (hf : ComputableInPolyTime
      (fun w : (GapRKtPair × ℕ) × ℕ =>
        f w.1.1.1.1 w.1.1.1.2.2 w.1.2
          ((w.1.1.2.drop (w.2 * w.1.1.1.2.2)).take w.1.1.1.2.2))
      (encPair encGapQ encUnary) encBool) :
    ComputableInPolyTime
      (fun p : GapRKtPair =>
        if decide (1 ≤ (List.range (2 * p.1.2.2)).countP fun idx =>
          decide ((120 * (p.1.2.1 + 4)) / 2 ≤
            (List.range (120 * (p.1.2.1 + 4))).countP fun j =>
              f p.1.1 p.1.2.2 idx ((p.2.drop (j * p.1.2.2)).take p.1.2.2))) then
          [true] else [false])
      encGapP encBits := by
  have ha : ComputableInPolyTime (fun p : GapRKtPair => p.1) encGapP encGapInp :=
    ComputableInPolyTime.fst encGapInp encBits
  have hN : ComputableInPolyTime (fun p : GapRKtPair => p.1.2.2) encGapP encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd encBits (encPair encUnary encUnary)).comp ha)
  have h2N : ComputableInPolyTime (fun p : GapRKtPair => 2 * p.1.2.2) encGapP encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN
  have hrangeIdx : ComputableInPolyTime (fun p : GapRKtPair => List.range (2 * p.1.2.2))
      encGapP (encList encUnary) :=
    ComputableInPolyTime.unary_range' h2N
  have hcnt := ComputableInPolyTime.countPWithInput
    (test := fun p idx =>
      decide ((120 * (p.1.2.1 + 4)) / 2 ≤
        (List.range (120 * (p.1.2.1 + 4))).countP fun j =>
          f p.1.1 p.1.2.2 idx ((p.2.drop (j * p.1.2.2)).take p.1.2.2)))
    hrangeIdx (computableInPolyTime_gapRKtFlagBody_of f hf)
  have hacc := ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hcnt
  exact ComputableInPolyTime.ite' hacc
    (ComputableInPolyTime.const (encOut := encBits) [true])
    (ComputableInPolyTime.const (encOut := encBits) [false])

private theorem isPPTOn_gapRKtAlgCore :
    IsPPTOn (encPair encBits (encPair encUnary encUnary)) encBits gapRKtAlgCore := by
  have hk0 : ComputableInPolyTime (fun inp : GapRKtInp => inp.2.1) encGapInp encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.snd encBits (encPair encUnary encUnary))
  have hN0 : ComputableInPolyTime (fun inp : GapRKtInp => inp.2.2) encGapInp encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.snd encBits (encPair encUnary encUnary))
  have hcount : ComputableInPolyTime (fun inp : GapRKtInp => 120 * (inp.2.1 + 4) * inp.2.2)
      encGapInp encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 120)
        (ComputableInPolyTime.unary_add' hk0 (ComputableInPolyTime.const 4))) hN0
  have hdet : ComputableInPolyTime gapRKtCheckDet encGapP encBits := by
    have hite := computableInPolyTime_gapRKtDet_of gapRKtTrialHit
      computableInPolyTime_gapRKtTrialBody
    have heq :
        (fun p : GapRKtPair =>
          if decide (1 ≤ (List.range (2 * p.1.2.2)).countP fun idx =>
            decide ((120 * (p.1.2.1 + 4)) / 2 ≤
              (List.range (120 * (p.1.2.1 + 4))).countP fun j =>
                gapRKtTrialHit p.1.1 p.1.2.2 idx ((p.2.drop (j * p.1.2.2)).take p.1.2.2))) then
            [true] else [false]) = gapRKtCheckDet := by
      funext p
      unfold gapRKtCheckDet
      dsimp only
      simp only [List.count_eq_countP, List.countP_map, Function.comp_def, beq_true]
    exact heq ▸ hite
  exact IsPPTOn.of_seeded hcount hdet

private theorem poly_bounded_exists_le {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ c d : ℕ, ∀ n, f n ≤ c * (n + 1) ^ d := by
  obtain ⟨d, hfd⟩ := hf
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfd
  refine ⟨(Finset.range (N + 1)).sup f + 1, d, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hle : f n ≤ (Finset.range (N + 1)).sup f :=
      Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
    have hpow : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · have h1 : f n ≤ n ^ d := hN n (by omega)
    have h2 : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have h3 : 1 ≤ (Finset.range (N + 1)).sup f + 1 := by omega
    nlinarith

/-- **Theorem (`GapRKt ∈ PromiseBPE`)**: the gap `rKt` promise problem is solvable with two-sided
error `≤ 1 / 3` in linear exponential randomized time `2^{O(n)}`. -/
theorem gapRKt_mem_promiseBPE : GapRKt ∈ PromiseBPE encBits := by
  classical
  let prep : List Bool → List Bool × (ℕ × ℕ) :=
    fun x => (x, (x.length / gapRKtFactor, 2 ^ (x.length / gapRKtFactor)))
  -- Step 1: `prep` is computable in deterministic time `2^{O(|x|)}`.
  have hdiv_poly : ComputableInPolyTime (fun x : List Bool => x.length / gapRKtFactor)
      encBits encUnary :=
    (ComputableInPolyTime.unary_div_const gapRKtFactor).comp Decoder.unary.computableInPolyTime
  obtain ⟨C_pow, hpowO⟩ := hdiv_poly.exists_computableInO_unary_two_pow
  obtain ⟨t_div, s_div, ht_div, hs_div, hcomp_div⟩ := hdiv_poly
  obtain ⟨c_div, d_div, hc_div⟩ := poly_bounded_exists_le ht_div
  obtain ⟨cs_div, ds_div, hcs_div⟩ := poly_bounded_exists_le hs_div
  let d_div_max := max 1 (max d_div ds_div)
  have hdivO : ComputableInO (fun x : List Bool => x.length / gapRKtFactor) encBits encUnary
      (fun x => (x.length + 1) ^ d_div_max)
      (fun x => (x.length + 1) ^ d_div_max) := by
    refine ⟨max c_div (max cs_div 2), ?_, fun x => ?_⟩
    · refine hcomp_div.mono (fun x => ?_) (fun x => ?_)
      · calc t_div x.length ≤ c_div * (x.length + 1) ^ d_div := hc_div _
          _ ≤ max c_div (max cs_div 2) * (x.length + 1) ^ d_div_max :=
              Nat.mul_le_mul (le_max_left _ _)
                (Nat.pow_le_pow_right (by omega)
                  (le_trans (le_max_left _ _) (le_max_right _ _)))
          _ ≤ max c_div (max cs_div 2) * ((x.length + 1) ^ d_div_max + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
      · calc s_div x.length ≤ cs_div * (x.length + 1) ^ ds_div := hcs_div _
          _ ≤ max c_div (max cs_div 2) * (x.length + 1) ^ d_div_max :=
              Nat.mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
                (Nat.pow_le_pow_right (by omega)
                  (le_trans (le_max_right _ _) (le_max_right _ _)))
          _ ≤ max c_div (max cs_div 2) * ((x.length + 1) ^ d_div_max + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
    · simp only [encUnary_apply, List.length_replicate]
      have h1 : x.length / gapRKtFactor ≤ x.length + 1 :=
        (Nat.div_le_self _ _).trans (Nat.le_succ _)
      have h2 : x.length + 1 ≤ (x.length + 1) ^ d_div_max :=
        Nat.le_self_pow (by dsimp only [d_div_max]; omega) (x.length + 1)
      have h3 : 1 ≤ max c_div (max cs_div 2) := by omega
      nlinarith
  have hidO : ComputableInO (fun x : List Bool => x) encBits encBits
      (fun x => x.length) (fun x => x.length) := ComputableInO.of_eq fun _ => rfl
  have hprepO := hidO.prod (hdivO.prod hpowO)
  obtain ⟨c_prep, hcomp_prep, _⟩ := hprepO
  -- Step 2: Compose `gapRKtAlgCore` (`IsPPTOn`) with `prep` via `ComputesInTimeOn.preprocess`.
  obtain ⟨t_core, hpoly_core, hcore⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp isPPTOn_gapRKtAlgCore
  obtain ⟨c_core, d_core, hcc⟩ := hpoly_core.exists_le
  have halg_raw := hcore.preprocess hcomp_prep
  -- Bound the composed running time by `C_bpe * 2 ^ (D_bpe * x.length)`.
  have hpoly_two : ∀ d : ℕ, ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, (n + 1) ^ d ≤ K * 2 ^ n := by
    intro d
    refine ⟨2 * (2 * d) ^ d + 1, by omega, fun n => ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      simp only [pow_zero]; omega
    · have hdiv : n + 1 ≤ d * ((n + 1) / d) + d := by
        have := Nat.div_add_mod (n + 1) d
        have := Nat.mod_lt (n + 1) hd
        omega
      have hlt : (n + 1) / d < 2 ^ ((n + 1) / d) := Nat.lt_two_pow_self
      have h1le : 1 ≤ 2 ^ ((n + 1) / d) := Nat.one_le_two_pow
      have hle : n + 1 ≤ (2 * d) * 2 ^ ((n + 1) / d) := by
        have := Nat.mul_le_mul_left d hlt.le
        have := Nat.le_mul_of_pos_right d h1le
        have : d * 2 ^ ((n + 1) / d) + d * 2 ^ ((n + 1) / d) =
            (2 * d) * 2 ^ ((n + 1) / d) := by ring
        omega
      have hpow : ((n + 1) / d) * d ≤ n + 1 := Nat.div_mul_le_self (n + 1) d
      calc (n + 1) ^ d ≤ ((2 * d) * 2 ^ ((n + 1) / d)) ^ d := Nat.pow_le_pow_left hle d
        _ = (2 * d) ^ d * 2 ^ (((n + 1) / d) * d) := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 * d) ^ d * 2 ^ (n + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hpow)
        _ = (2 * (2 * d) ^ d) * 2 ^ n := by rw [pow_succ]; ring
        _ ≤ (2 * (2 * d) ^ d + 1) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨K_div, _, hK_div⟩ := hpoly_two d_div_max
  let D_bpe := max 2 (2 * d_core + 1)
  let K_prep := 2 * c_prep * (1 + K_div + C_pow + 10) + 10
  let C_bpe := K_prep + c_core * 16 ^ d_core + 10
  have halg_time : ComputesInTimeOn encBits encBits
      (fun x => C_bpe * 2 ^ (D_bpe * x.length)) (fun x => gapRKtAlgCore (prep x)) := by
    refine halg_raw.mono fun x => ?_
    have h4pow : 4 ^ (x.length / gapRKtFactor) ≤ 2 ^ (2 * x.length) := by
      have hle : 2 * (x.length / gapRKtFactor) ≤ 2 * x.length :=
        Nat.mul_le_mul_left 2 (Nat.div_le_self _ _)
      calc 4 ^ (x.length / gapRKtFactor) = (2 ^ 2) ^ (x.length / gapRKtFactor) := by norm_num
        _ = 2 ^ (2 * (x.length / gapRKtFactor)) := (pow_mul 2 2 _).symm
        _ ≤ 2 ^ (2 * x.length) := Nat.pow_le_pow_right (by omega) hle
    have h2n : 2 ^ x.length ≤ 2 ^ (2 * x.length) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2n_D : 2 ^ (2 * x.length) ≤ 2 ^ (D_bpe * x.length) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right x.length (le_max_left _ _))
    have h1_D : 1 ≤ 2 ^ (D_bpe * x.length) := Nat.one_le_two_pow
    have hn_le : x.length ≤ 2 ^ x.length := Nat.lt_two_pow_self.le
    have hprep_t : 2 * (c_prep * (x.length + ((x.length + 1) ^ d_div_max +
        (C_pow * 2 ^ x.length + 4 ^ (x.length / gapRKtFactor))) + 1)) ≤
        K_prep * 2 ^ (D_bpe * x.length) := by
      have hdiv_le : (x.length + 1) ^ d_div_max ≤ K_div * 2 ^ (D_bpe * x.length) :=
        (hK_div x.length).trans (Nat.mul_le_mul_left _ (h2n.trans h2n_D))
      have hCpow : C_pow * 2 ^ x.length ≤ C_pow * 2 ^ (D_bpe * x.length) :=
        Nat.mul_le_mul_left _ (h2n.trans h2n_D)
      have hinner : x.length + ((x.length + 1) ^ d_div_max +
          (C_pow * 2 ^ x.length + 4 ^ (x.length / gapRKtFactor))) + 1 ≤
          (1 + K_div + C_pow + 10) * 2 ^ (D_bpe * x.length) := by
        have : (1 + K_div + C_pow + 10) * 2 ^ (D_bpe * x.length) =
            2 ^ (D_bpe * x.length) + K_div * 2 ^ (D_bpe * x.length) +
            C_pow * 2 ^ (D_bpe * x.length) + 10 * 2 ^ (D_bpe * x.length) := by ring
        omega
      calc 2 * (c_prep * (x.length + ((x.length + 1) ^ d_div_max +
            (C_pow * 2 ^ x.length + 4 ^ (x.length / gapRKtFactor))) + 1))
          ≤ 2 * (c_prep * ((1 + K_div + C_pow + 10) * 2 ^ (D_bpe * x.length))) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left c_prep hinner)
        _ = (2 * c_prep * (1 + K_div + C_pow + 10)) * 2 ^ (D_bpe * x.length) := by ring
        _ ≤ K_prep * 2 ^ (D_bpe * x.length) :=
            Nat.mul_le_mul_right _ (by dsimp only [K_prep]; omega)
    have hlen_prep : (encPair encBits (encPair encUnary encUnary) (prep x)).length + 1 ≤
        16 * 2 ^ x.length := by
      simp only [prep, length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
      have hdiv_n : x.length / gapRKtFactor ≤ x.length := Nat.div_le_self _ _
      have h2div : 2 ^ (x.length / gapRKtFactor) ≤ 2 ^ x.length :=
        Nat.pow_le_pow_right (by omega) hdiv_n
      have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
      omega
    have hcore_t : t_core (prep x) ≤ c_core * 16 ^ d_core * 2 ^ (D_bpe * x.length) := by
      calc t_core (prep x)
          ≤ c_core *
              ((encPair encBits (encPair encUnary encUnary) (prep x)).length + 1) ^ d_core :=
            hcc (prep x)
        _ ≤ c_core * (16 * 2 ^ x.length) ^ d_core :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_prep d_core)
        _ = c_core * 16 ^ d_core * 2 ^ (d_core * x.length) := by
            rw [mul_pow, ← pow_mul, mul_comm x.length d_core]; ring
        _ ≤ c_core * 16 ^ d_core * 2 ^ (D_bpe * x.length) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
              (Nat.mul_le_mul_right x.length (by dsimp only [D_bpe]; omega)))
    have hCeq : C_bpe * 2 ^ (D_bpe * x.length) =
        K_prep * 2 ^ (D_bpe * x.length) + c_core * 16 ^ d_core * 2 ^ (D_bpe * x.length) +
        10 * 2 ^ (D_bpe * x.length) := by dsimp only [C_bpe]; ring
    dsimp only [prep] at hcore_t
    simp only [encBits_apply] at hprep_t ⊢
    omega
  -- Step 3: Extract the `MultiTapePTM` and verify completeness & soundness via Theorem 10.
  obtain ⟨k_M, State, hfin, M, hM⟩ := halg_time
  refine ⟨D_bpe, C_bpe, 0, k_M, State, hfin, M, fun x => ?_⟩
  have heval_eq : ProbComp.eval (M.runClosed (C_bpe * 2 ^ (D_bpe * x.length) + 0) x) =
      ProbComp.eval (gapRKtAlgCore (prep x)) := by
    have h1 := (hM x).1
    simpa only [encBits, Function.Embedding.coe_refl, PMF.map_id, add_zero, id_eq] using h1.symm
  refine ⟨by
      simpa only [encBits_apply, add_zero, MultiTapePTM.runClosedConfigFrom] using (hM x).2,
    ?_, ?_⟩
  · -- Completeness: `x ∈ GapRKt.yes` ⇒ `Pr[output = [true]] ≥ 2 / 3`.
    rintro ⟨hx_len, hx_rKt⟩
    dsimp only
    rw [encBits_apply, heval_eq]
    set k := x.length / gapRKtFactor
    set N := 2 ^ k
    set R := 120 * (k + 4)
    have hk_ge : 4 ≤ k := by
      have hC := gapRKtFactor_ge
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    obtain ⟨p₀, t₀, hcost₀, hrepr₀⟩ := rKt_spec x
    have hp₀_len : p₀.length ≤ k := length_le_of_rKtCost_le (hcost₀.le.trans hx_rKt)
    have ht₀_le : t₀ ≤ N := by
      have hcl : Nat.clog 2 t₀ ≤ k := clog_le_of_rKtCost_le (hcost₀.le.trans hx_rKt)
      exact (Nat.le_pow_clog (by omega) t₀).trans (Nat.pow_le_pow_right (by omega) hcl)
    obtain ⟨idx₀, hidx₀_lt, hidx₀_eq⟩ := exists_progOfIdx_eq hp₀_len
    have hprob₀ : (2 / 3 : ℝ) ≤ universalRTMProb (progOfIdx idx₀) N x := by
      rw [hidx₀_eq]; exact hrepr₀.trans (universalRTMProb_mono p₀ x ht₀_le)
    let P := Cslib.Probability.PMF.pi (fun _ : Fin R => PMF.uniformOfFintype (Fin N → Bool))
    let X : Fin R → (Fin N → Bool) → ℝ := fun _ r =>
      if universalRTMRunFor (progOfIdx idx₀) N (List.ofFn r) = some x then 1 else 0
    have hX : ∀ i r, r ∈ (PMF.uniformOfFintype (Fin N → Bool)).support →
        X i r ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ r _; dsimp only [X]; split_ifs <;> norm_num
    have hmean_i : ∀ i : Fin R,
        ∑ r : Fin N → Bool, (PMF.uniformOfFintype (Fin N → Bool) r).toReal * X i r =
          universalRTMProb (progOfIdx idx₀) N x := by
      intro _
      rw [universalRTMProb_eq, ← uniformList_eq_map_uniformOfFintype N]
      have hmap_sum : ((PMF.uniformOfFintype (Fin N → Bool)).map List.ofFn).map
            (fun r => universalRTMRunFor (progOfIdx idx₀) N r) (some x) =
          ∑ r : Fin N → Bool,
            if some x = universalRTMRunFor (progOfIdx idx₀) N (List.ofFn r) then
              PMF.uniformOfFintype (Fin N → Bool) r else 0 := by
        rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
        refine Finset.sum_congr rfl fun r _ => by simp
      rw [hmap_sum, ENNReal.toReal_sum (fun r _ => by split_ifs <;> simp)]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [X]
      by_cases h : universalRTMRunFor (progOfIdx idx₀) N (List.ofFn r) = some x
      · simp [h]
      · simp [h, Ne.symm h]
    have hμ : (2 / 3 : ℝ) * (R : ℝ) ≤
        ∑ i : Fin R, ∑ r : Fin N → Bool,
          (PMF.uniformOfFintype (Fin N → Bool) r).toReal * X i r := by
      simp_rw [hmean_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith
    have hlow := theorem_10_lower (fun _ : Fin R => PMF.uniformOfFintype (Fin N → Bool)) X hX
      (μ := (2 / 3 : ℝ) * (R : ℝ)) (γ := 1 / 4) (by norm_num) (by norm_num) hμ
    have hbound : (Real.exp (-(1 / 4 : ℝ)) / (1 - (1 / 4 : ℝ)) ^ (1 - (1 / 4 : ℝ))) ^
        ((2 / 3 : ℝ) * (R : ℝ)) ≤ 1 / 3 := by
      have hexp : (2 / 3 : ℝ) * (R : ℝ) = 4 * ((20 * (k + 4) : ℕ) : ℝ) := by
        dsimp only [R]; push_cast; ring
      rw [hexp, Real.rpow_mul (by positivity), Real.rpow_natCast]
      have h1 := pow_le_pow_left₀ (by positivity) lower_chernoff_base (20 * (k + 4))
      have h2 : (8 / 9 : ℝ) ^ (20 * (k + 4)) ≤ (8 / 9 : ℝ) ^ 20 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3 : (8 / 9 : ℝ) ^ 20 ≤ 1 / 3 := by norm_num
      linarith
    have hfail_le :
        (P.toOuterMeasure { ω | ∑ i : Fin R, X i (ω i) ≤ (R / 2 : ℕ) }).toReal ≤ 1 / 3 := by
      have hsub : { ω : Fin R → (Fin N → Bool) | ∑ i : Fin R, X i (ω i) ≤ (R / 2 : ℕ) } ⊆
          { ω : Fin R → (Fin N → Bool) |
            ∑ i : Fin R, X i (ω i) ≤ (1 - (1 / 4 : ℝ)) * ((2 / 3 : ℝ) * (R : ℝ)) } := by
        intro ω hω
        have hR2 : ((R / 2 : ℕ) : ℝ) = (1 - (1 / 4 : ℝ)) * ((2 / 3 : ℝ) * (R : ℝ)) := by
          have hev : R / 2 = 60 * (k + 4) := by dsimp only [R]; omega
          rw [hev]; dsimp only [R]; push_cast; ring
        simpa only [Set.mem_ofPred_eq, hR2] using hω
      exact (ENNReal.toReal_mono (by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        change P.toOuterMeasure _ ≤ 1
        rw [PMF.toOuterMeasure_apply]
        calc ∑' a, Set.indicator _ (fun y => P y) a ≤ ∑' a, P a :=
              tsum_le_tsum fun a => Set.indicator_le_self _ _ a
          _ = 1 := P.tsum_coe) (P.toOuterMeasure.mono hsub)).trans (hlow.trans hbound)
    have hgood_ok : ∀ ω : Fin R → (Fin N → Bool),
        ¬ (∑ i : Fin R, X i (ω i) ≤ (R / 2 : ℕ)) →
        gapRKtCheckDet (prep x, (List.ofFn fun i : Fin R => List.ofFn (ω i)).flatten) = [true] := by
      intro ω hω
      have hsum_gt : (R / 2 : ℕ) < (Finset.univ.filter fun i : Fin R =>
          universalRTMRunFor (progOfIdx idx₀) N (List.ofFn (ω i)) = some x).card := by
        have hcast : ∑ i : Fin R, X i (ω i) =
            ((Finset.univ.filter fun i : Fin R =>
              universalRTMRunFor (progOfIdx idx₀) N (List.ofFn (ω i)) = some x).card : ℝ) := by
          simp only [X, Finset.sum_boole]
        rw [hcast] at hω
        exact_mod_cast lt_of_not_ge hω
      unfold gapRKtCheckDet
      dsimp only [prep]
      set coins := (List.ofFn fun i : Fin R => List.ofFn (ω i)).flatten
      set chunks := (List.range R).map fun j => (coins.drop (j * N)).take N
      have hchunks_eq : chunks = List.ofFn (fun i : Fin R => List.ofFn (ω i)) := by
        refine List.ext_getElem
          (by simp only [chunks, List.length_map, List.length_range, List.length_ofFn])
          fun j hj _ => ?_
        simp only [chunks, List.length_map, List.length_range] at hj
        simp only [chunks, List.getElem_map, List.getElem_range, List.getElem_ofFn]
        exact flatten_ofFn_drop_take ω j hj
      have hhits_ge : R / 2 ≤ (chunks.map fun r => gapRKtTrialHit x N idx₀ r).count true := by
        rw [hchunks_eq, List.map_ofFn, List.count_eq_countP]
        have hcp : ∀ (m : ℕ) (f : Fin m → Bool),
            (List.ofFn f).countP (· == true) =
              (Finset.univ.filter fun i : Fin m => f i = true).card := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m' ih' =>
            intro f
            rw [List.ofFn_succ, List.countP_cons, ih']
            simp only [Finset.card_filter, Fin.sum_univ_succ]
            cases f 0 <;> simp [Nat.add_comm]
        rw [hcp]
        simp only [Function.comp_apply]
        have hfilt : (Finset.univ.filter fun i : Fin R =>
            gapRKtTrialHit x N idx₀ (List.ofFn (ω i)) = true) =
            (Finset.univ.filter fun i : Fin R =>
              universalRTMRunFor (progOfIdx idx₀) N (List.ofFn (ω i)) = some x) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, universalRTMRunFor_eq_some_iff]
          unfold gapRKtTrialHit
          dsimp only [Universal.universal]
          split_ifs with h2
          · simp only [decide_eq_true_eq, h2, true_and]
          · simp only [Bool.false_eq_true, h2, false_and]
        rw [hfilt]
        omega
      have hflag_true : true ∈ ((List.range (2 * N)).map fun idx =>
          decide (R / 2 ≤ (chunks.map fun r => gapRKtTrialHit x N idx r).count true)) :=
        List.mem_map.mpr ⟨idx₀, List.mem_range.mpr hidx₀_lt, decide_eq_true hhits_ge⟩
      have hcnt_pos : 1 ≤ ((List.range (2 * N)).map fun idx =>
          decide (R / 2 ≤ (chunks.map fun r => gapRKtTrialHit x N idx r).count true)).count true :=
        Nat.succ_le_of_lt (List.count_pos_iff.mpr hflag_true)
      rw [ite_eq_left (decide_eq_true hcnt_pos)]
    -- Convert `P.toOuterMeasure Bad ≤ 1 / 3` into `[true]` weight `≥ 2 / 3`.
    rw [gapRKtAlgCore, ProbComp.eval_map, BitString.eval_sampleList, ← map_flatten_pi_uniform R N,
      PMF.map_comp]
    let Bad : Set (Fin R → (Fin N → Bool)) := { ω | ∑ i : Fin R, X i (ω i) ≤ (R / 2 : ℕ) }
    have hsum1 : (∑ ω : Fin R → (Fin N → Bool), P ω) = 1 := by
      have h := P.tsum_coe; rwa [tsum_fintype] at h
    have hbad_eq : P.toOuterMeasure Bad =
        ∑ ω : Fin R → (Fin N → Bool), if ω ∈ Bad then P ω else 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun ω _ => by by_cases h : ω ∈ Bad <;> simp [h]
    have hgood_ge : 1 - P.toOuterMeasure Bad ≤
        (P.map (fun ω => gapRKtCheckDet
          (prep x, (List.ofFn fun i : Fin R => List.ofFn (ω i)).flatten))) [true] := by
      rw [PMF.map_apply, tsum_fintype, hbad_eq, ← hsum1]
      have hsplit : (∑ ω : Fin R → (Fin N → Bool), P ω) =
          (∑ ω : Fin R → (Fin N → Bool), if ω ∈ Bad then P ω else 0) +
          (∑ ω : Fin R → (Fin N → Bool), if ω ∉ Bad then P ω else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by by_cases h : ω ∈ Bad <;> simp [h]
      have hsub : (∑ ω : Fin R → (Fin N → Bool), P ω) -
          (∑ ω : Fin R → (Fin N → Bool), if ω ∈ Bad then P ω else 0) =
          ∑ ω : Fin R → (Fin N → Bool), if ω ∉ Bad then P ω else 0 := by
        rw [hsplit, add_comm]
        exact ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [← hbad_eq, PMF.toOuterMeasure_apply]
          calc ∑' a, Set.indicator Bad (fun y => P y) a ≤ ∑' a, P a :=
                tsum_le_tsum fun a => Set.indicator_le_self _ _ a
            _ = 1 := P.tsum_coe))
      rw [hsub]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : ω ∈ Bad
      · simp only [h, not_true_eq_false, ite_false, zero_le]
      · rw [ite_eq_left h, ite_eq_left (hgood_ok ω h).symm]
    have hne : P.toOuterMeasure Bad ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [PMF.toOuterMeasure_apply]
      calc ∑' a, Set.indicator Bad (fun y => P y) a ≤ ∑' a, P a :=
            tsum_le_tsum fun a => Set.indicator_le_self _ _ a
        _ = 1 := P.tsum_coe)
    have hbad_le_enn : P.toOuterMeasure Bad ≤ (1 / 3 : ℝ≥0∞) := by
      have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      rw [← ENNReal.ofReal_toReal hne, h13]
      exact ENNReal.ofReal_le_ofReal hfail_le
    have hsub23 : (2 / 3 : ℝ≥0∞) ≤ 1 - P.toOuterMeasure Bad := by
      have h1 : (2 / 3 : ℝ≥0∞) + P.toOuterMeasure Bad ≤ 1 := by
        calc (2 / 3 : ℝ≥0∞) + P.toOuterMeasure Bad ≤ (2 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞) :=
              add_le_add_right hbad_le_enn _
          _ = 1 := by
              have h23 : (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2 / 3 : ℝ) := by
                rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
              have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3 : ℝ) := by
                rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
              rw [h23, h13, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num
      exact ENNReal.le_sub_of_add_le_right hne h1
    exact hsub23.trans hgood_ge
  · -- Soundness: `x ∈ GapRKt.no` ⇒ `Pr[output = [false]] ≥ 2 / 3`.
    rintro ⟨hx_len, hx_rKt⟩
    dsimp only
    rw [encBits_apply, heval_eq]
    set k := x.length / gapRKtFactor
    set N := 2 ^ k
    set R := 120 * (k + 4)
    have hk_ge : 4 ≤ k := by
      have hC := gapRKtFactor_ge
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    -- Every `idx < 2 * N` has `universalRTMProb (progOfIdx idx) N x < 1 / 3`.
    have hsmall : ∀ idx < 2 * N, universalRTMProb (progOfIdx idx) N x ≤ 1 / 3 := by
      intro idx hidx
      by_contra hgt
      push Not at hgt
      have hplen : (progOfIdx idx).length ≤ k + 1 := length_progOfIdx_le hidx
      have hprob_mono : (1 / 3 : ℝ) ≤ universalRTMProb (progOfIdx idx) (2 ^ (k + 1)) x :=
        hgt.le.trans (universalRTMProb_mono _ _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)))
      have hrKt_le := exists_gap_constant.choose_spec.2 x (progOfIdx idx) (k + 1)
        (by omega) hplen hprob_mono
      have hK_eq : gapRKtFactor = 4 * exists_gap_constant.choose := rfl
      have hK_ge : 4 ≤ exists_gap_constant.choose := exists_gap_constant.choose_spec.1
      have hkmul : k * gapRKtFactor ≤ x.length := Nat.div_mul_le_self _ _
      have hdm2 := Nat.div_add_mod x.length 2
      have hm2 : x.length % 2 < 2 := Nat.mod_lt _ (by omega)
      nlinarith
    let P := Cslib.Probability.PMF.pi (fun _ : Fin R => PMF.uniformOfFintype (Fin N → Bool))
    let BadIdx : ℕ → Set (Fin R → (Fin N → Bool)) := fun idx =>
      { ω | (R / 2 : ℕ) ≤
          (Finset.univ.filter fun i : Fin R =>
            universalRTMRunFor (progOfIdx idx) N (List.ofFn (ω i)) = some x).card }
    have hbad_one : ∀ idx < 2 * N,
        (P.toOuterMeasure (BadIdx idx)).toReal ≤ (1 / 8 : ℝ) ^ (k + 4) := by
      intro idx hidx
      let X : Fin R → (Fin N → Bool) → ℝ := fun _ r =>
        if universalRTMRunFor (progOfIdx idx) N (List.ofFn r) = some x then 1 else 0
      have hX : ∀ i r, r ∈ (PMF.uniformOfFintype (Fin N → Bool)).support →
          X i r ∈ Set.Icc (0 : ℝ) 1 := by
        intro _ r _; dsimp only [X]; split_ifs <;> norm_num
      have hmean_i : ∀ i : Fin R,
          ∑ r : Fin N → Bool, (PMF.uniformOfFintype (Fin N → Bool) r).toReal * X i r =
            universalRTMProb (progOfIdx idx) N x := by
        intro _
        rw [universalRTMProb_eq, ← uniformList_eq_map_uniformOfFintype N]
        have hmap_sum : ((PMF.uniformOfFintype (Fin N → Bool)).map List.ofFn).map
              (fun r => universalRTMRunFor (progOfIdx idx) N r) (some x) =
            ∑ r : Fin N → Bool,
              if some x = universalRTMRunFor (progOfIdx idx) N (List.ofFn r) then
                PMF.uniformOfFintype (Fin N → Bool) r else 0 := by
          rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun r _ => by simp
        rw [hmap_sum, ENNReal.toReal_sum (fun r _ => by split_ifs <;> simp)]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [X]
        by_cases h : universalRTMRunFor (progOfIdx idx) N (List.ofFn r) = some x
        · simp [h]
        · simp [h, Ne.symm h]
      have hμ : ∑ i : Fin R, ∑ r : Fin N → Bool,
            (PMF.uniformOfFintype (Fin N → Bool) r).toReal * X i r ≤ (1 / 3 : ℝ) * (R : ℝ) := by
        simp_rw [hmean_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have := hsmall idx hidx
        nlinarith
      have hup := theorem_10_upper (fun _ : Fin R => PMF.uniformOfFintype (Fin N → Bool)) X hX
        (μ := (1 / 3 : ℝ) * (R : ℝ)) (γ := 1 / 2) (by norm_num) hμ
      have hsub : BadIdx idx ⊆ { ω : Fin R → (Fin N → Bool) |
          (1 + (1 / 2 : ℝ)) * ((1 / 3 : ℝ) * (R : ℝ)) ≤ ∑ i : Fin R, X i (ω i) } := by
        intro ω hω
        have hcast : ∑ i : Fin R, X i (ω i) =
            ((Finset.univ.filter fun i : Fin R =>
              universalRTMRunFor (progOfIdx idx) N (List.ofFn (ω i)) = some x).card : ℝ) := by
          simp only [X, Finset.sum_boole]
        have hR2 : ((R / 2 : ℕ) : ℝ) = (1 + (1 / 2 : ℝ)) * ((1 / 3 : ℝ) * (R : ℝ)) := by
          have hev : R / 2 = 60 * (k + 4) := by dsimp only [R]; omega
          rw [hev]; dsimp only [R]; push_cast; ring
        rw [Set.mem_ofPred_eq, hcast, ← hR2]
        exact_mod_cast hω
      have hmono := ENNReal.toReal_mono (by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        change P.toOuterMeasure _ ≤ 1
        rw [PMF.toOuterMeasure_apply]
        calc ∑' a, Set.indicator _ (fun y => P y) a ≤ ∑' a, P a :=
              tsum_le_tsum fun a => Set.indicator_le_self _ _ a
          _ = 1 := P.tsum_coe) (P.toOuterMeasure.mono hsub)
      refine (hmono.trans hup).trans ?_
      have hexp : (1 / 3 : ℝ) * (R : ℝ) = 2 * ((20 * (k + 4) : ℕ) : ℝ) := by
        dsimp only [R]; push_cast; ring
      rw [hexp, Real.rpow_mul (by positivity), Real.rpow_natCast]
      calc ((Real.exp (1 / 2 : ℝ) / (1 + (1 / 2 : ℝ)) ^ (1 + (1 / 2 : ℝ))) ^ (2 : ℝ)) ^
            (20 * (k + 4))
          ≤ (8 / 9 : ℝ) ^ (20 * (k + 4)) :=
            pow_le_pow_left₀ (by positivity) upper_chernoff_base _
        _ = ((8 / 9 : ℝ) ^ 20) ^ (k + 4) := pow_mul _ 20 (k + 4)
        _ ≤ (1 / 8 : ℝ) ^ (k + 4) := pow_le_pow_left₀ (by positivity) (by norm_num) _
    let BadAll : Set (Fin R → (Fin N → Bool)) := ⋃ idx ∈ Finset.range (2 * N), BadIdx idx
    have hbad_all_le : (P.toOuterMeasure BadAll).toReal ≤ 1 / 3 := by
      have hunion_gen : ∀ s : Finset ℕ,
          P.toOuterMeasure (⋃ idx ∈ s, BadIdx idx) ≤ ∑ idx ∈ s, P.toOuterMeasure (BadIdx idx) := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          exact (MeasureTheory.measure_union_le _ _).trans (add_le_add_right ih _)
      have hunion : P.toOuterMeasure BadAll ≤
          ∑ idx ∈ Finset.range (2 * N), P.toOuterMeasure (BadIdx idx) :=
        hunion_gen (Finset.range (2 * N))
      have hne_sum : (∑ idx ∈ Finset.range (2 * N), P.toOuterMeasure (BadIdx idx)) ≠ ⊤ := by
        refine ne_of_lt (ENNReal.sum_lt_top.mpr fun idx _ => ?_)
        refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
        rw [PMF.toOuterMeasure_apply]
        calc ∑' a, Set.indicator _ (fun y => P y) a ≤ ∑' a, P a :=
              tsum_le_tsum fun a => Set.indicator_le_self _ _ a
          _ = 1 := P.tsum_coe
      have htoR := ENNReal.toReal_mono hne_sum hunion
      rw [ENNReal.toReal_sum (fun idx _ => ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [PMF.toOuterMeasure_apply]
        calc ∑' a, Set.indicator _ (fun y => P y) a ≤ ∑' a, P a :=
              tsum_le_tsum fun a => Set.indicator_le_self _ _ a
          _ = 1 := P.tsum_coe))] at htoR
      calc (P.toOuterMeasure BadAll).toReal
          ≤ ∑ idx ∈ Finset.range (2 * N), (P.toOuterMeasure (BadIdx idx)).toReal := htoR
        _ ≤ ∑ _idx ∈ Finset.range (2 * N), (1 / 8 : ℝ) ^ (k + 4) :=
            Finset.sum_le_sum fun idx hidx => hbad_one idx (Finset.mem_range.mp hidx)
        _ = ((2 * N : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (k + 4) := by simp
        _ ≤ 1 / 3 := by
            have h18 : (1 / 8 : ℝ) ^ (k + 4) = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (2 * k + 12))⁻¹ := by
              rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num, inv_pow, ← pow_mul,
                show 3 * (k + 4) = k + (2 * k + 12) by ring, pow_add, mul_inv]
            rw [h18]
            have hNcast : ((2 * N : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k := by dsimp only [N]; push_cast; rfl
            rw [hNcast]
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            have h2c : (2 : ℝ) ^ (2 * k + 12) ≥ 2 ^ 12 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hinv : ((2 : ℝ) ^ (2 * k + 12))⁻¹ ≤ ((2 : ℝ) ^ 12)⁻¹ :=
              inv_anti₀ (by positivity) h2c
            have hsimp : 2 * (2 : ℝ) ^ k * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (2 * k + 12))⁻¹) =
                2 * ((2 : ℝ) ^ (2 * k + 12))⁻¹ := by field_simp [h2k]
            rw [hsimp]
            linarith [show (2 : ℝ) * ((2 : ℝ) ^ 12)⁻¹ ≤ 1 / 3 by norm_num]
    have hgood_ok : ∀ ω : Fin R → (Fin N → Bool), ω ∉ BadAll →
        gapRKtCheckDet
          (prep x, (List.ofFn fun i : Fin R => List.ofFn (ω i)).flatten) = [false] := by
      intro ω hω
      unfold gapRKtCheckDet
      dsimp only [prep]
      set coins := (List.ofFn fun i : Fin R => List.ofFn (ω i)).flatten
      set chunks := (List.range R).map fun j => (coins.drop (j * N)).take N
      have hchunks_eq : chunks = List.ofFn (fun i : Fin R => List.ofFn (ω i)) := by
        refine List.ext_getElem
          (by simp only [chunks, List.length_map, List.length_range, List.length_ofFn])
          fun j hj _ => ?_
        simp only [chunks, List.length_map, List.length_range] at hj
        simp only [chunks, List.getElem_map, List.getElem_range, List.getElem_ofFn]
        exact flatten_ofFn_drop_take ω j hj
      have hno_true : true ∉ ((List.range (2 * N)).map fun idx =>
          decide (R / 2 ≤ (chunks.map fun r => gapRKtTrialHit x N idx r).count true)) := by
        rw [List.mem_map]
        rintro ⟨idx, hidx_mem, hdec⟩
        have hidx_lt : idx < 2 * N := List.mem_range.mp hidx_mem
        have hle := of_decide_eq_true hdec
        rw [hchunks_eq, List.map_ofFn, List.count_eq_countP] at hle
        have hcp : ∀ (m : ℕ) (f : Fin m → Bool),
            (List.ofFn f).countP (· == true) =
              (Finset.univ.filter fun i : Fin m => f i = true).card := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m' ih' =>
            intro f
            rw [List.ofFn_succ, List.countP_cons, ih']
            simp only [Finset.card_filter, Fin.sum_univ_succ]
            cases f 0 <;> simp [Nat.add_comm]
        rw [hcp] at hle
        simp only [Function.comp_apply] at hle
        have hfilt : (Finset.univ.filter fun i : Fin R =>
            gapRKtTrialHit x N idx (List.ofFn (ω i)) = true) =
            (Finset.univ.filter fun i : Fin R =>
              universalRTMRunFor (progOfIdx idx) N (List.ofFn (ω i)) = some x) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, universalRTMRunFor_eq_some_iff]
          unfold gapRKtTrialHit
          dsimp only [Universal.universal]
          split_ifs with h2
          · simp only [decide_eq_true_eq, h2, true_and]
          · simp only [Bool.false_eq_true, h2, false_and]
        rw [hfilt] at hle
        exact hω (Set.mem_biUnion (Finset.mem_range.mpr hidx_lt) hle)
      have hcnt0 : ((List.range (2 * N)).map fun idx =>
          decide (R / 2 ≤ (chunks.map fun r => gapRKtTrialHit x N idx r).count true)).count true =
          0 := List.count_eq_zero.mpr hno_true
      rw [hcnt0]
      simp
    rw [gapRKtAlgCore, ProbComp.eval_map, BitString.eval_sampleList, ← map_flatten_pi_uniform R N,
      PMF.map_comp]
    have hsum1 : (∑ ω : Fin R → (Fin N → Bool), P ω) = 1 := by
      have h := P.tsum_coe; rwa [tsum_fintype] at h
    have hbad_eq : P.toOuterMeasure BadAll =
        ∑ ω : Fin R → (Fin N → Bool), if ω ∈ BadAll then P ω else 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun ω _ => by by_cases h : ω ∈ BadAll <;> simp [h]
    have hgood_ge : 1 - P.toOuterMeasure BadAll ≤
        (P.map (fun ω => gapRKtCheckDet
          (prep x, (List.ofFn fun i : Fin R => List.ofFn (ω i)).flatten))) [false] := by
      rw [PMF.map_apply, tsum_fintype, hbad_eq, ← hsum1]
      have hsplit : (∑ ω : Fin R → (Fin N → Bool), P ω) =
          (∑ ω : Fin R → (Fin N → Bool), if ω ∈ BadAll then P ω else 0) +
          (∑ ω : Fin R → (Fin N → Bool), if ω ∉ BadAll then P ω else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by by_cases h : ω ∈ BadAll <;> simp [h]
      have hsub : (∑ ω : Fin R → (Fin N → Bool), P ω) -
          (∑ ω : Fin R → (Fin N → Bool), if ω ∈ BadAll then P ω else 0) =
          ∑ ω : Fin R → (Fin N → Bool), if ω ∉ BadAll then P ω else 0 := by
        rw [hsplit, add_comm]
        exact ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top ENNReal.one_ne_top (by
          rw [← hbad_eq, PMF.toOuterMeasure_apply]
          calc ∑' a, Set.indicator BadAll (fun y => P y) a ≤ ∑' a, P a :=
                tsum_le_tsum fun a => Set.indicator_le_self _ _ a
            _ = 1 := P.tsum_coe))
      rw [hsub]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : ω ∈ BadAll
      · simp only [h, not_true_eq_false, ite_false, zero_le]
      · rw [ite_eq_left h, ite_eq_left (hgood_ok ω h).symm]
    have hne : P.toOuterMeasure BadAll ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [PMF.toOuterMeasure_apply]
      calc ∑' a, Set.indicator BadAll (fun y => P y) a ≤ ∑' a, P a :=
            tsum_le_tsum fun a => Set.indicator_le_self _ _ a
        _ = 1 := P.tsum_coe)
    have hbad_le_enn : P.toOuterMeasure BadAll ≤ (1 / 3 : ℝ≥0∞) := by
      have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      rw [← ENNReal.ofReal_toReal hne, h13]
      exact ENNReal.ofReal_le_ofReal hbad_all_le
    have hsub23 : (2 / 3 : ℝ≥0∞) ≤ 1 - P.toOuterMeasure BadAll := by
      have h1 : (2 / 3 : ℝ≥0∞) + P.toOuterMeasure BadAll ≤ 1 := by
        calc (2 / 3 : ℝ≥0∞) + P.toOuterMeasure BadAll ≤ (2 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞) :=
              add_le_add_right hbad_le_enn _
          _ = 1 := by
              have h23 : (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2 / 3 : ℝ) := by
                rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
              have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3 : ℝ) := by
                rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
              rw [h23, h13, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              norm_num
      exact ENNReal.le_sub_of_add_le_right hne h1
    exact hsub23.trans hgood_ge

end Papers.lipics_icalp_2021_94
