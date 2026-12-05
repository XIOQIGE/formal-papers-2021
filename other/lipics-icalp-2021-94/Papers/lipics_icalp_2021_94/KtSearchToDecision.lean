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

public import Papers.lipics_icalp_2021_94.Applications
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelComp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import Mathlib.Data.Nat.Size

/-!
# Instance-Based Search-to-Decision Reduction for Deterministic `Kt` (Theorems 2(ii) & 24)

This module formalizes the unconditional randomized polynomial-time instance-based
search-to-decision reduction for Levin's deterministic `Kt` complexity (Section 1.1.1 Theorem 2(ii),
Section 4.2 Theorem 24, and the `Kt` analogue of Corollary 3):

1. `exists_detIterateWhile_desc`: compiles any two polynomial-time functions `stepFn, finFn` into
   ONE fixed deterministic universal machine description `d` executing `stepFn` until blank and
   returning `finFn` of the final non-blank state in time `O((R + 1) * (M + 1)^D)`.
2. `ktDecoderDesc` and `ktSearchAlg`: given `(x, k)` with `Kt(x) ≤ k`, samples a seed `u` for the
   isolation circuit `H_u` (Lemma 15) isolating the `≤ 2 · 2^k` outputs of deterministic programs of
   length `≤ k` run for `2^k` steps, and outputs a deterministic program `ktProgram` of length
   `O(k)` that enumerates all programs of length `≤ k` for `2^k` steps in deterministic time
   `2^{O(k)}` and outputs the unique length-`|x|` string matching `H_u(x)`.
3. `theorem_2_ii_kt_search_to_decision`, `theorem_24_kt_search_to_decision`, and
   `corollary_kt_short_lists`: full formalizations of Theorem 2(ii), Theorem 24 (single-query
   `IsOraclePPTOn` with query log `[x]`), and the `Kt` short-list corollary.

## Main definitions

* `Papers.lipics_icalp_2021_94.ktLinearBound`: explicit universal linear bound on `Kt(x)`.
* `Papers.lipics_icalp_2021_94.ktSearchAlg`: PPT search-to-decision algorithm for `Kt`.
* `Papers.lipics_icalp_2021_94.ktOracleSearchAlg`: single-query oracle PPT reduction for `Kt`.
* `Papers.lipics_icalp_2021_94.ktShortListAlg`: PPT `log n + O(1)` short-list generator for `Kt`.

## Main results

* `Papers.lipics_icalp_2021_94.exists_detIterateWhile_desc`: universal deterministic while-loop
  compiler.
* `Papers.lipics_icalp_2021_94.theorem_2_ii_kt_search_to_decision`: Theorem 2(ii).
* `Papers.lipics_icalp_2021_94.theorem_24_kt_search_to_decision`: Theorem 24.
* `Papers.lipics_icalp_2021_94.corollary_kt_short_lists`: `Kt` counterpart of Corollary 3.
-/

public section

namespace Papers.lipics_icalp_2021_94

open Cslib Cslib.BitString Cslib.Probability Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped ENNReal

/-! ### Universal Deterministic While-Loop Compilation -/

private lemma pmf_outerMeasure_ne_top_kt {α : Type*} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S ≠ ⊤ := by
  have hle1 : μ.toOuterMeasure S ≤ 1 := by
    rw [PMF.toOuterMeasure_apply]
    calc ∑' a, Set.indicator S (fun y => μ y) a
        ≤ ∑' a, μ a := tsum_le_tsum fun a => by by_cases h : a ∈ S <;> simp [h]
      _ = 1 := μ.tsum_coe
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1

private theorem polyBound_exists_le {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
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

/-- **Universal deterministic while-loop compilation**: for any two polynomial-time functions
`stepFn, finFn : List Bool → List Bool`, there exist ONE fixed universal description `d` and
universal constants `C, D ≥ 1` such that for every input `w` and halting trace `st 0 = w`,
`st (j + 1) = stepFn (st j) ≠ []` (`j < R`), `stepFn (st R) = []`, with `|st j| ≤ M` (`j ≤ R`),
running `frame (eDesc d) ++ w` deterministically for `T ≥ C * (R + 1) * (M + 1) ^ D` steps halts
and outputs `finFn (st R)`. -/
theorem exists_detIterateWhile_desc {stepFn finFn : List Bool → List Bool}
    (hstep : ComputableInPolyTime stepFn encBits encBits)
    (hfin : ComputableInPolyTime finFn encBits encBits) :
    ∃ (d : Desc) (C D : ℕ), 1 ≤ C ∧ 1 ≤ D ∧
      ∀ (w : List Bool) (R M : ℕ) (st : ℕ → List Bool),
        st 0 = w →
        (∀ j < R, st (j + 1) = stepFn (st j) ∧ st (j + 1) ≠ []) →
        stepFn (st R) = [] →
        (∀ j ≤ R, (st j).length ≤ M) →
        ∀ T : ℕ, C * (R + 1) * (M + 1) ^ D ≤ T →
          universalTMRunFor (frame (eDesc d) ++ w) T = some (finFn (st R)) := by
  obtain ⟨ts₁, ss₁, hts₁, hss₁, hcomp₁⟩ := hstep
  obtain ⟨ts₂, ss₂, hts₂, hss₂, hcomp₂⟩ := hfin
  obtain ⟨c₁, k₁, S₁, hfinS₁, stepTM, hstepTM⟩ := hcomp₁.exists_computableTidilyInTimeAndSpace
  obtain ⟨c₂, k₂, S₂, hfinS₂, finTM, hfinTM⟩ := hcomp₂.exists_computableTidilyInTimeAndSpace
  obtain ⟨a₁, d₁, ha₁⟩ := polyBound_exists_le hts₁
  obtain ⟨b₁, e₁, hb₁⟩ := polyBound_exists_le hss₁
  obtain ⟨a₂, d₂, ha₂⟩ := polyBound_exists_le hts₂
  obtain ⟨b₂, e₂, hb₂⟩ := polyBound_exists_le hss₂
  have : Finite S₁ := hfinS₁
  have : Finite S₂ := hfinS₂
  let S_all := (IterateWhileState S₁ ⊕ RewindWorkState) ⊕ (MarkWorkState ⊕ S₂ ⊕ MarkWorkState) ⊕
    Unit ⊕ RewindWorkState
  let M_tm := finTM.comp (stepTM.iterateWhile true) true
  let _ : Fintype S_all := Fintype.ofFinite S_all
  let eS := (Fintype.equivFin S_all).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  let d : Desc := desc eS eBit M_tm
  let D : ℕ := max 1 (max d₁ (max e₁ (max d₂ e₂)))
  let A_step : ℕ := 2 * a₁ + 3 * b₁ + c₁ + 1
  let B_step : ℕ := c₁ * (b₁ + 1) + 1
  let A_fin : ℕ := 2 * a₂ + 3 * b₂ + c₂ + 1
  let B_fin : ℕ := c₂ * (b₂ + 1) + 1
  let C : ℕ := A_step + A_fin + 80
  refine ⟨d, C, D, by dsimp only [C]; omega, by dsimp only [D]; omega, ?_⟩
  intro w R M st hst0 hstep_ok hstep_stop hM_len T hT_ge
  let wseq : ℕ → List Bool := fun j => if j ≤ R then st j else []
  have hMD1 : 1 ≤ (M + 1) ^ D := Nat.one_le_pow _ _ (by omega)
  have hMD : M + 1 ≤ (M + 1) ^ D := Nat.le_self_pow (by dsimp only [D]; omega) (M + 1)
  have hstep_tidy : ∀ j ≤ R,
      stepTM.ComputesTidilyInTimeAndSpace (wseq j) (wseq (j + 1))
        (A_step * (M + 1) ^ D) (B_step * (M + 1) ^ D) := by
    intro j hj
    have hjlen : (wseq j).length ≤ M := by
      simpa only [wseq, ite_eq_left hj] using hM_len j hj
    have hnext : stepFn (wseq j) = wseq (j + 1) := by
      dsimp only [wseq]
      rw [ite_eq_left hj]
      by_cases hlt : j < R
      · rw [ite_eq_left (by omega : j + 1 ≤ R), (hstep_ok j hlt).1]
      · have heq : j = R := by omega
        rw [heq, ite_eq_right (by omega : ¬ R + 1 ≤ R), hstep_stop]
    have hbase := hstepTM (wseq j)
    rw [hnext] at hbase
    have hts : ts₁ (wseq j).length ≤ a₁ * (M + 1) ^ D := by
      calc ts₁ (wseq j).length ≤ a₁ * ((wseq j).length + 1) ^ d₁ := ha₁ _
        _ ≤ a₁ * (M + 1) ^ d₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d₁)
        _ ≤ a₁ * (M + 1) ^ D := Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega))
    have hss : ss₁ (wseq j).length ≤ b₁ * (M + 1) ^ D := by
      calc ss₁ (wseq j).length ≤ b₁ * ((wseq j).length + 1) ^ e₁ := hb₁ _
        _ ≤ b₁ * (M + 1) ^ e₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e₁)
        _ ≤ b₁ * (M + 1) ^ D := Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega))
    have ht_le : 2 * ts₁ (wseq j).length + 3 * ss₁ (wseq j).length + c₁ ≤
        A_step * (M + 1) ^ D := by
      have hc1 : c₁ ≤ c₁ * (M + 1) ^ D := Nat.le_mul_of_pos_right _ hMD1
      have hA : A_step * (M + 1) ^ D =
          2 * (a₁ * (M + 1) ^ D) + 3 * (b₁ * (M + 1) ^ D) + c₁ * (M + 1) ^ D + (M + 1) ^ D := by
        dsimp only [A_step]; ring
      omega
    have hs_le : c₁ * (ss₁ (wseq j).length + 1) ≤ B_step * (M + 1) ^ D := by
      have h1 : ss₁ (wseq j).length + 1 ≤ (b₁ + 1) * (M + 1) ^ D := by nlinarith
      have h2 : c₁ * (ss₁ (wseq j).length + 1) ≤ c₁ * ((b₁ + 1) * (M + 1) ^ D) :=
        Nat.mul_le_mul_left c₁ h1
      have hB : B_step * (M + 1) ^ D = c₁ * ((b₁ + 1) * (M + 1) ^ D) + (M + 1) ^ D := by
        dsimp only [B_step]; ring
      omega
    exact hbase.mono ht_le hs_le
  have hloop := computesTidily_iterateWhile (tm := stepTM) (w := wseq) (r := R)
    (t := A_step * (M + 1) ^ D) (s := B_step * (M + 1) ^ D) (l := M)
    hstep_tidy
    (fun j hj => by simpa only [wseq, ite_eq_left hj] using hM_len j hj)
    (fun j hj => by simpa only [wseq, ite_eq_left (by omega : j + 1 ≤ R)] using (hstep_ok j hj).2)
    (by simp only [wseq, show ¬ R + 1 ≤ R by omega, ↓reduceIte])
    true
  have hw0 : wseq 0 = w := by simp only [wseq, Nat.zero_le, ↓reduceIte, hst0]
  have hwR : wseq R = st R := by simp only [wseq, le_rfl, ↓reduceIte]
  rw [hw0, hwR] at hloop
  have hfin_tidy : finTM.ComputesTidilyInTimeAndSpace (st R) (finFn (st R))
      (A_fin * (M + 1) ^ D) (B_fin * (M + 1) ^ D) := by
    have hbase := hfinTM (st R)
    have hRlen := hM_len R le_rfl
    have hts : ts₂ (st R).length ≤ a₂ * (M + 1) ^ D := by
      calc ts₂ (st R).length ≤ a₂ * ((st R).length + 1) ^ d₂ := ha₂ _
        _ ≤ a₂ * (M + 1) ^ d₂ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d₂)
        _ ≤ a₂ * (M + 1) ^ D := Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega))
    have hss : ss₂ (st R).length ≤ b₂ * (M + 1) ^ D := by
      calc ss₂ (st R).length ≤ b₂ * ((st R).length + 1) ^ e₂ := hb₂ _
        _ ≤ b₂ * (M + 1) ^ e₂ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e₂)
        _ ≤ b₂ * (M + 1) ^ D := Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega))
    have ht_le : 2 * ts₂ (st R).length + 3 * ss₂ (st R).length + c₂ ≤ A_fin * (M + 1) ^ D := by
      have hc2 : c₂ ≤ c₂ * (M + 1) ^ D := Nat.le_mul_of_pos_right _ hMD1
      have hA : A_fin * (M + 1) ^ D =
          2 * (a₂ * (M + 1) ^ D) + 3 * (b₂ * (M + 1) ^ D) + c₂ * (M + 1) ^ D + (M + 1) ^ D := by
        dsimp only [A_fin]; ring
      omega
    have hs_le : c₂ * (ss₂ (st R).length + 1) ≤ B_fin * (M + 1) ^ D := by
      have h1 : ss₂ (st R).length + 1 ≤ (b₂ + 1) * (M + 1) ^ D := by nlinarith
      have h2 : c₂ * (ss₂ (st R).length + 1) ≤ c₂ * ((b₂ + 1) * (M + 1) ^ D) :=
        Nat.mul_le_mul_left c₂ h1
      have hB : B_fin * (M + 1) ^ D = c₂ * ((b₂ + 1) * (M + 1) ^ D) + (M + 1) ^ D := by
        dsimp only [B_fin]; ring
      omega
    exact hbase.mono ht_le hs_le
  have hcomp_tidy := hloop.comp hfin_tidy true
  have hT_le :
      ((R + 1) * (A_step * (M + 1) ^ D + 10 * M + 24) + 8 * M + 17) +
        A_fin * (M + 1) ^ D + 4 * (st R).length + 9 ≤ T := by
    have hRlen := hM_len R le_rfl
    have hR1 : 1 ≤ R + 1 := by omega
    have h1 : A_step * (M + 1) ^ D + 10 * M + 24 ≤ (A_step + 34) * (M + 1) ^ D := by nlinarith
    have h2 : (R + 1) * (A_step * (M + 1) ^ D + 10 * M + 24) ≤
        (A_step + 34) * (R + 1) * (M + 1) ^ D := by
      calc (R + 1) * (A_step * (M + 1) ^ D + 10 * M + 24)
          ≤ (R + 1) * ((A_step + 34) * (M + 1) ^ D) := Nat.mul_le_mul_left _ h1
        _ = (A_step + 34) * (R + 1) * (M + 1) ^ D := by ring
    have h3 : 8 * M + 17 + A_fin * (M + 1) ^ D + 4 * (st R).length + 9 ≤
        (A_fin + 38) * (M + 1) ^ D := by nlinarith
    have h4 : (A_fin + 38) * (M + 1) ^ D ≤ (A_fin + 38) * (R + 1) * (M + 1) ^ D := by
      calc (A_fin + 38) * (M + 1) ^ D
          ≤ (A_fin + 38) * ((R + 1) * (M + 1) ^ D) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hR1)
        _ = (A_fin + 38) * (R + 1) * (M + 1) ^ D := by ring
    have hsum : (A_step + 34) * (R + 1) * (M + 1) ^ D +
        (A_fin + 38) * (R + 1) * (M + 1) ^ D ≤ C * (R + 1) * (M + 1) ^ D := by
      have heq : (A_step + 34) * (R + 1) * (M + 1) ^ D +
          (A_fin + 38) * (R + 1) * (M + 1) ^ D =
          (A_step + A_fin + 72) * ((R + 1) * (M + 1) ^ D) := by ring
      have hC : C * (R + 1) * (M + 1) ^ D =
          (A_step + A_fin + 80) * ((R + 1) * (M + 1) ^ D) := by dsimp only [C]; ring
      rw [heq, hC]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨hhalt, hout⟩ := (hcomp_tidy.mono hT_le le_rfl).runFrom_initCfg
  rw [universalTMRunFor_desc]
  have hnone : (M_tm.runFrom (M_tm.initCfg w) T).state = none := hhalt
  rw [hnone, Option.isNone_none, hout]
  rfl

/-! ### Exact Enumeration of Programs of Length `≤ k` -/

/-- Canonical enumeration of bit strings: `progOfIdx idx` drops the trailing `true` sentinel bit
of `encNat (idx + 1)`. Every string `p` of length `≤ k` appears at some `idx < 2 * 2^k`. -/
def progOfIdx (idx : ℕ) : List Bool :=
  (encNat (idx + 1)).take ((encNat (idx + 1)).length - 1)

theorem exists_progOfIdx_eq {p : List Bool} {k : ℕ} (hp : p.length ≤ k) :
    ∃ idx < 2 * 2 ^ k, progOfIdx idx = p := by
  let m : ℕ := ofBits (p ++ [true])
  have hbits : m.bits = p ++ [true] := by
    rw [bits_ofBits]
    simp [List.rdropWhile]
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    simp [h0] at hbits
  have hm_lt : m < 2 * 2 ^ k := by
    have h1 : m < 2 ^ m.size := Nat.lt_size_self m
    have hsize : m.size = p.length + 1 := by
      rw [← Nat.size_eq_bits_len, hbits, List.length_append, List.length_singleton]
    have hpow : 2 ^ (p.length + 1) ≤ 2 * 2 ^ k := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hp)
    rw [hsize] at h1
    exact lt_of_lt_of_le h1 hpow
  refine ⟨m - 1, by omega, ?_⟩
  unfold progOfIdx
  rw [show m - 1 + 1 = m by omega]
  change m.bits.take (m.bits.length - 1) = p
  rw [hbits, List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left]

theorem length_progOfIdx_le {idx k : ℕ} (h : idx < 2 * 2 ^ k) :
    (progOfIdx idx).length ≤ k + 1 := by
  unfold progOfIdx
  have hlt : idx + 1 < 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hlen := length_encNat_le_of_lt_two_pow hlt
  simp only [List.length_take]
  omega

theorem computableInPolyTime_progOfIdx :
    ComputableInPolyTime progOfIdx encUnary encBits := by
  have h1 : ComputableInPolyTime (fun idx : ℕ => idx + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have h2 : ComputableInPolyTime (fun idx : ℕ => idx + 1) encUnary encNat :=
    computableInPolyTime_unaryToBinary.comp h1
  have h3 : ComputableInPolyTime (fun idx : ℕ => encNat (idx + 1)) encUnary encBits :=
    ComputableInPolyTime.encoding_comp h2
  have hlen : ComputableInPolyTime (fun idx : ℕ => (encNat (idx + 1)).length) encUnary encUnary :=
    Decoder.unary.computableInPolyTime.comp h3
  have hlen1 : ComputableInPolyTime (fun idx : ℕ => (encNat (idx + 1)).length - 1)
      encUnary encUnary :=
    ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.bitsTakeWithInput h3 hlen1

/-! ### Deterministic `Kt` Decoder Machine -/

/-- Parameters `((k, n), (u, h))` embedded in a `Kt` search-to-decision program. -/
private abbrev KtParams := (ℕ × ℕ) × (List Bool × List Bool)

private abbrev encKtParams : KtParams ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encBits encBits)

private def ktParamsDecoder : Decoder encKtParams :=
  Decoder.pair (Decoder.pair Decoder.nat Decoder.nat) (Decoder.pair Decoder.bits Decoder.bits)

/-- Internal loop state `((params, ((k_u, pow_k), (n_u, idx))), (found, out))`. -/
private abbrev KtCounters := (ℕ × ℕ) × (ℕ × ℕ)

private abbrev encKtCounters : KtCounters ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnary encUnary)

private abbrev KtState := (KtParams × KtCounters) × (Bool × List Bool)

private abbrev encKtState : KtState ↪ List Bool :=
  encPair (encPair encKtParams encKtCounters) (encPair encBool encBits)

private def ktStateDecoder : Decoder encKtState :=
  Decoder.pair
    (Decoder.pair ktParamsDecoder
      (Decoder.pair (Decoder.pair Decoder.unary Decoder.unary)
        (Decoder.pair Decoder.unary Decoder.unary)))
    (Decoder.pair Decoder.bool Decoder.bits)

private def initKtState (params : KtParams) : KtState :=
  ((params, ((0, 1), (min 1 params.1.2, 0))), (false, []))

private def ktStateHalts (st : KtState) : Bool :=
  if st.2.1 then true
  else if decide (st.1.2.1.1 < st.1.1.1.1) then false
  else if decide (st.1.2.2.2 < 2 * st.1.2.1.2) then false
  else true

private noncomputable def ktStateNext (st : KtState) : KtState :=
  let params := st.1.1
  let k := params.1.1
  let n := params.1.2
  let u := params.2.1
  let h := params.2.2
  let k_u := st.1.2.1.1
  let pow_k := st.1.2.1.2
  let n_u := st.1.2.2.1
  let idx := st.1.2.2.2
  if decide (k_u < k) then
    ((params, ((k_u + 1, pow_k + pow_k), (min (pow_k + pow_k) n, 0))), (false, []))
  else
    let p := progOfIdx idx
    let res := Universal.universal (decodeDesc (unframe p), (dropFrame p).map eBit, pow_k)
    let y := res.1.map (· != 0)
    let hit := if res.2 then
      if decide (y.length = n_u) then
        decide (evalCircuitOutputs (isolationCircuitCode n_u u) y = h)
      else false else false
    ((params, ((k_u, pow_k), (n_u, idx + 1))), (hit, if hit then y else []))

private noncomputable def ktStepFn (raw : List Bool) : List Bool :=
  if raw.getD 0 false then
    let st := ktStateDecoder.decode (raw.drop 1)
    if ktStateHalts st then []
    else true :: encKtState (ktStateNext st)
  else
    true :: encKtState (initKtState (ktParamsDecoder.decode (raw.drop 1)))

private def ktFinFn (raw : List Bool) : List Bool :=
  (ktStateDecoder.decode (raw.drop 1)).2.2

private theorem computableInPolyTime_ktStateHalts :
    ComputableInPolyTime ktStateHalts encKtState encBool := by
  have h1 := ComputableInPolyTime.fst (encPair encKtParams encKtCounters) (encPair encBool encBits)
  have h2 := ComputableInPolyTime.snd (encPair encKtParams encKtCounters) (encPair encBool encBits)
  have hfound := (ComputableInPolyTime.fst encBool encBits).comp h2
  have hp := (ComputableInPolyTime.fst encKtParams encKtCounters).comp h1
  have hc := (ComputableInPolyTime.snd encKtParams encKtCounters).comp h1
  have hkn := (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encBits encBits)).comp hp
  have hk := (ComputableInPolyTime.fst encNat encNat).comp hkn
  have hc1 := (ComputableInPolyTime.fst (encPair encUnary encUnary)
    (encPair encUnary encUnary)).comp hc
  have hc2 := (ComputableInPolyTime.snd (encPair encUnary encUnary)
    (encPair encUnary encUnary)).comp hc
  have hk_u := (ComputableInPolyTime.fst encUnary encUnary).comp hc1
  have hpow := (ComputableInPolyTime.snd encUnary encUnary).comp hc1
  have hidx := (ComputableInPolyTime.snd encUnary encUnary).comp hc2
  have hck := ComputableInPolyTime.binary_lt' (computableInPolyTime_unaryToBinary.comp hk_u) hk
  have h2pow := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hpow)
  have hcidx := ComputableInPolyTime.unary_lt.comp (hidx.prod h2pow)
  exact ComputableInPolyTime.ite' hfound (ComputableInPolyTime.const true)
    (ComputableInPolyTime.ite' hck (ComputableInPolyTime.const false)
      (ComputableInPolyTime.ite' hcidx (ComputableInPolyTime.const false)
        (ComputableInPolyTime.const true)))

private theorem computableInPolyTime_ktStateNext :
    ComputableInPolyTime ktStateNext encKtState encKtState := by
  have h1 := ComputableInPolyTime.fst (encPair encKtParams encKtCounters) (encPair encBool encBits)
  have hp := (ComputableInPolyTime.fst encKtParams encKtCounters).comp h1
  have hc := (ComputableInPolyTime.snd encKtParams encKtCounters).comp h1
  have hkn := (ComputableInPolyTime.fst (encPair encNat encNat) (encPair encBits encBits)).comp hp
  have huh := (ComputableInPolyTime.snd (encPair encNat encNat) (encPair encBits encBits)).comp hp
  have hk := (ComputableInPolyTime.fst encNat encNat).comp hkn
  have hn := (ComputableInPolyTime.snd encNat encNat).comp hkn
  have hu := (ComputableInPolyTime.fst encBits encBits).comp huh
  have hh := (ComputableInPolyTime.snd encBits encBits).comp huh
  have hc1 := (ComputableInPolyTime.fst (encPair encUnary encUnary)
    (encPair encUnary encUnary)).comp hc
  have hc2 := (ComputableInPolyTime.snd (encPair encUnary encUnary)
    (encPair encUnary encUnary)).comp hc
  have hk_u := (ComputableInPolyTime.fst encUnary encUnary).comp hc1
  have hpow := (ComputableInPolyTime.snd encUnary encUnary).comp hc1
  have hn_u := (ComputableInPolyTime.fst encUnary encUnary).comp hc2
  have hidx := (ComputableInPolyTime.snd encUnary encUnary).comp hc2
  have hck := ComputableInPolyTime.binary_lt' (computableInPolyTime_unaryToBinary.comp hk_u) hk
  have hpow2 := ComputableInPolyTime.unary_add' hpow hpow
  have hmin := ComputableInPolyTime.binary_min_unary' hpow2 hn
  have hbr1 : ComputableInPolyTime (fun st : KtState =>
      ((st.1.1, ((st.1.2.1.1 + 1, st.1.2.1.2 + st.1.2.1.2),
        (min (st.1.2.1.2 + st.1.2.1.2) st.1.1.1.2, 0))), (false, []))) encKtState encKtState :=
    (hp.prod (((ComputableInPolyTime.unary_add' hk_u
      (ComputableInPolyTime.const 1)).prod hpow2).prod
      (hmin.prod (ComputableInPolyTime.const 0)))).prod
      ((ComputableInPolyTime.const false).prod (ComputableInPolyTime.const []))
  have hprog := computableInPolyTime_progOfIdx.comp hidx
  have hd := computableInPolyTime_decodeDesc.comp (computableInPolyTime_unframe.comp hprog)
  have hinp := computableInPolyTime_map_eBit.comp (computableInPolyTime_dropFrame.comp hprog)
  have hsim := computableInPolyTime_universal.comp (hd.prod (hinp.prod hpow))
  have hsim1 := (ComputableInPolyTime.fst (encList encUnary) encBool).comp hsim
  have hsim2 := (ComputableInPolyTime.snd (encList encUnary) encBool).comp hsim
  have hy := computableInPolyTime_map_ne_zero.comp hsim1
  have hylen := Decoder.unary.computableInPolyTime.comp hy
  have hceq1 := ComputableInPolyTime.decide_eq' hylen hn_u
  have hcirc := computableInPolyTime_isolationCircuitCode.comp (hn_u.prod hu)
  have heval := computableInPolyTime_evalCircuitOutputs hcirc hy
  have hceq2 := ComputableInPolyTime.decide_eq' heval hh
  have hhit := ComputableInPolyTime.ite' hsim2
    (ComputableInPolyTime.ite' hceq1 hceq2 (ComputableInPolyTime.const false))
    (ComputableInPolyTime.const false)
  have hout := ComputableInPolyTime.ite' hhit hy (ComputableInPolyTime.const [])
  have hbr2 : ComputableInPolyTime (fun st : KtState =>
      let p := progOfIdx st.1.2.2.2
      let res := Universal.universal (decodeDesc (unframe p), (dropFrame p).map eBit, st.1.2.1.2)
      let y := res.1.map (· != 0)
      let hit := if res.2 then
        if decide (y.length = st.1.2.2.1) then
          decide (evalCircuitOutputs (isolationCircuitCode st.1.2.2.1 st.1.1.2.1) y = st.1.1.2.2)
        else false else false
      ((st.1.1, ((st.1.2.1.1, st.1.2.1.2), (st.1.2.2.1, st.1.2.2.2 + 1))),
        (hit, if hit then y else []))) encKtState encKtState :=
    (hp.prod ((hk_u.prod hpow).prod
      (hn_u.prod (ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1))))).prod
      (hhit.prod hout)
  exact ComputableInPolyTime.ite' hck hbr1 hbr2

private theorem computableInPolyTime_ktStepFn :
    ComputableInPolyTime ktStepFn encBits encBits := by
  have hid : ComputableInPolyTime (fun raw : List Bool => raw) encBits encBits :=
    ComputableInPolyTime.id'
  have htag := ComputableInPolyTime.bitsGetDWithInput hid (ComputableInPolyTime.const 0) false
  have hpay := ComputableInPolyTime.bitsDropWithInput hid (ComputableInPolyTime.const 1)
  have hst := ktStateDecoder.computableInPolyTime.comp hpay
  have hhalts := computableInPolyTime_ktStateHalts.comp hst
  have hnext : ComputableInPolyTime (fun raw : List Bool =>
      encKtState (ktStateNext (ktStateDecoder.decode (raw.drop 1)))) encBits encBits :=
    (computableInPolyTime_ktStateNext.comp hst).of_enc_eq fun _ => rfl
  have hnext_t := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) hnext
  have hpar := ktParamsDecoder.computableInPolyTime.comp hpay
  have hn := (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.fst (encPair encNat encNat) (encPair encBits encBits)).comp hpar)
  have hmin1 := ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.const 1) hn
  have hinit : ComputableInPolyTime (fun raw : List Bool =>
      encKtState (initKtState (ktParamsDecoder.decode (raw.drop 1)))) encBits encBits :=
    ((hpar.prod (((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.const 1)).prod
      (hmin1.prod (ComputableInPolyTime.const 0)))).prod
      ((ComputableInPolyTime.const false).prod (ComputableInPolyTime.const []))).of_enc_eq
      fun _ => rfl
  have hinit_t := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) hinit
  exact ComputableInPolyTime.ite' htag
    (ComputableInPolyTime.ite' hhalts (ComputableInPolyTime.const []) hnext_t)
    hinit_t

private theorem computableInPolyTime_ktFinFn :
    ComputableInPolyTime ktFinFn encBits encBits := by
  have hpay := ComputableInPolyTime.bitsDropWithInput
    (ComputableInPolyTime.id' (encIn := encBits)) (ComputableInPolyTime.const 1)
  have hst := ktStateDecoder.computableInPolyTime.comp hpay
  exact (ComputableInPolyTime.snd encBool encBits).comp
    ((ComputableInPolyTime.snd (encPair encKtParams encKtCounters)
      (encPair encBool encBits)).comp hst)

private noncomputable def ktDecoderDesc : Desc :=
  (exists_detIterateWhile_desc computableInPolyTime_ktStepFn computableInPolyTime_ktFinFn).choose

private noncomputable def ktDecC : ℕ :=
  (exists_detIterateWhile_desc computableInPolyTime_ktStepFn
    computableInPolyTime_ktFinFn).choose_spec.choose

private noncomputable def ktDecD : ℕ :=
  (exists_detIterateWhile_desc computableInPolyTime_ktStepFn
    computableInPolyTime_ktFinFn).choose_spec.choose_spec.choose

private theorem ktDecC_pos : 1 ≤ ktDecC :=
  (exists_detIterateWhile_desc computableInPolyTime_ktStepFn
    computableInPolyTime_ktFinFn).choose_spec.choose_spec.choose_spec.1

private theorem ktDecD_pos : 1 ≤ ktDecD :=
  (exists_detIterateWhile_desc computableInPolyTime_ktStepFn
    computableInPolyTime_ktFinFn).choose_spec.choose_spec.choose_spec.2.1

private theorem ktDecoder_spec :
    ∀ (w : List Bool) (R M : ℕ) (st : ℕ → List Bool),
      st 0 = w →
      (∀ j < R, st (j + 1) = ktStepFn (st j) ∧ st (j + 1) ≠ []) →
      ktStepFn (st R) = [] →
      (∀ j ≤ R, (st j).length ≤ M) →
      ∀ T : ℕ, ktDecC * (R + 1) * (M + 1) ^ ktDecD ≤ T →
        universalTMRunFor (frame (eDesc ktDecoderDesc) ++ w) T = some (ktFinFn (st R)) :=
  (exists_detIterateWhile_desc computableInPolyTime_ktStepFn
    computableInPolyTime_ktFinFn).choose_spec.choose_spec.choose_spec.2.2

/-! ### Correctness and Complexity Bounds of the Deterministic `Kt` Program -/

/-- Deterministic `Kt` program produced for parameters `(m, n, u, h)`. -/
noncomputable def ktProgram (m n : ℕ) (u h : List Bool) : List Bool :=
  frame (eDesc ktDecoderDesc) ++ (false :: encKtParams ((m, n), (u, h)))

private lemma ktStepFn_init (params : KtParams) :
    ktStepFn (false :: encKtParams params) = true :: encKtState (initKtState params) := by
  unfold ktStepFn
  simp only [List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, List.drop_succ_cons,
    List.drop_zero, ktParamsDecoder.decode_enc]

private lemma ktStepFn_state (st : KtState) :
    ktStepFn (true :: encKtState st) =
      if ktStateHalts st then [] else true :: encKtState (ktStateNext st) := by
  unfold ktStepFn
  simp only [List.getD_cons_zero, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
    ktStateDecoder.decode_enc]

private lemma ktFinFn_state (st : KtState) :
    ktFinFn (true :: encKtState st) = st.2.2 := by
  unfold ktFinFn
  simp only [List.drop_succ_cons, List.drop_zero, ktStateDecoder.decode_enc]

private lemma length_encKtState_le (st : KtState) (P B : ℕ)
    (hP : (encKtParams st.1.1).length ≤ P)
    (h1 : st.1.2.1.1 ≤ B) (h2 : st.1.2.1.2 ≤ B)
    (h3 : st.1.2.2.1 ≤ B) (h4 : st.1.2.2.2 ≤ 2 * B)
    (hout : st.2.2.length ≤ B) :
    (true :: encKtState st).length ≤ 4 * P + 24 * B + 40 := by
  rw [List.length_cons]
  have hlen1 : (encKtState st).length =
      2 * (encPair encKtParams encKtCounters st.1).length + 1 +
        (encPair encBool encBits st.2).length := length_encPair st
  have hlen2 : (encPair encKtParams encKtCounters st.1).length =
      2 * (encKtParams st.1.1).length + 1 + (encKtCounters st.1.2).length := length_encPair st.1
  have hlen3 : (encKtCounters st.1.2).length ≤ 10 * B + 10 := by
    simp only [encKtCounters, length_encPair, encUnary_apply, List.length_replicate]
    omega
  have hlen4 : (encPair encBool encBits st.2).length ≤ B + 4 := by
    rw [length_encPair]
    have hbool : (encBool st.2.1).length = 1 := by cases st.2.1 <;> rfl
    rw [hbool, encBits_apply]
    omega
  omega

/-- When `u` isolates all length-`|x|` outputs of deterministic programs of length `≤ m` run for
`2^m` steps, `ktProgram m |x| u (H_u(x))` deterministically outputs `x` in time `2^{O(m)}`. -/
private theorem isKtRepr_ktProgram_of_isolating {x u : List Bool} {m : ℕ}
    (hm : kt x ≤ m)
    (hiso : ∀ w : List Bool, w.length = x.length →
      (∃ idx < 2 * 2 ^ m, universalTMRunFor (progOfIdx idx) (2 ^ m) = some w) →
      w ≠ x → evalCircuitOutputs (isolationCircuitCode x.length u) w ≠
        evalCircuitOutputs (isolationCircuitCode x.length u) x) :
    let h := evalCircuitOutputs (isolationCircuitCode x.length u) x
    let params : KtParams := ((m, x.length), (u, h))
    let P := (encKtParams params).length
    let M_max := 4 * P + 24 * 2 ^ m + 40
    let R_max := m + 2 * 2 ^ m + 4
    IsKtRepr x (ktProgram m x.length u h) (ktDecC * (R_max + 1) * (M_max + 1) ^ ktDecD) := by
  intro h params P M_max R_max
  have hxlen_le : x.length ≤ 2 ^ m := by
    have hcl := (clog_length_le_kt x).trans hm
    exact (Nat.le_pow_clog (by omega) x.length).trans (Nat.pow_le_pow_right (by omega) hcl)
  -- Existence of an index `idx₀ < 2 * 2 ^ m` whose program outputs `x` within `2 ^ m` steps.
  obtain ⟨p₀, t₀, hcost₀, hrepr₀⟩ := kt_spec x
  have hp₀_len : p₀.length ≤ m := length_le_of_rKtCost_le (hcost₀.le.trans hm)
  have ht₀_le : t₀ ≤ 2 ^ m := by
    have hcl : Nat.clog 2 t₀ ≤ m := clog_le_of_rKtCost_le (hcost₀.le.trans hm)
    exact (Nat.le_pow_clog (by omega) t₀).trans (Nat.pow_le_pow_right (by omega) hcl)
  obtain ⟨idx₀, hidx₀_lt, hidx₀_eq⟩ := exists_progOfIdx_eq hp₀_len
  have hrun_idx₀ : universalTMRunFor (progOfIdx idx₀) (2 ^ m) = some x := by
    rw [hidx₀_eq]
    exact universalTMRunFor_mono ht₀_le hrepr₀
  -- Define predicate `hits idx`: simulation at `idx` halts with length-`|x|` string hashing to `h`.
  let hits : ℕ → Bool := fun idx =>
    let p := progOfIdx idx
    let res := Universal.universal (decodeDesc (unframe p), (dropFrame p).map eBit, 2 ^ m)
    let y := res.1.map (· != 0)
    if res.2 then
      if decide (y.length = x.length) then
        decide (evalCircuitOutputs (isolationCircuitCode x.length u) y = h)
      else false else false
  have hhits_eq_x : ∀ idx < 2 * 2 ^ m, hits idx = true →
      (Universal.universal (decodeDesc (unframe (progOfIdx idx)),
        (dropFrame (progOfIdx idx)).map eBit, 2 ^ m)).1.map (· != 0) = x := by
    intro idx hidx hhit
    dsimp only [hits] at hhit
    set res := Universal.universal (decodeDesc (unframe (progOfIdx idx)),
      (dropFrame (progOfIdx idx)).map eBit, 2 ^ m)
    set y := res.1.map (· != 0)
    split_ifs at hhit with h2 hlen
    have hy_len : y.length = x.length := of_decide_eq_true hlen
    have hy_hash : evalCircuitOutputs (isolationCircuitCode x.length u) y = h :=
      of_decide_eq_true hhit
    have hrun : universalTMRunFor (progOfIdx idx) (2 ^ m) = some y :=
      (universalTMRunFor_eq_some_iff _ _ _).mpr ⟨h2, rfl⟩
    by_contra hne
    exact hiso y hy_len ⟨idx, hidx, hrun⟩ hne hy_hash
  have hhits_idx₀ : hits idx₀ = true := by
    dsimp only [hits, Universal.universal]
    obtain ⟨h2, hy⟩ := (universalTMRunFor_eq_some_iff _ _ _).mp hrun_idx₀
    rw [ite_eq_left h2, hy]
    simp [h]
  -- Let `idx*` be the least index with `hits idx* = true`; then `idx* ≤ idx₀ < 2 * 2 ^ m`.
  have hex_hit : ∃ idx, hits idx = true := ⟨idx₀, hhits_idx₀⟩
  classical
  let idxS := Nat.find hex_hit
  have hidxS_hit : hits idxS = true := Nat.find_spec hex_hit
  have hidxS_le : idxS ≤ idx₀ := Nat.find_min' hex_hit hhits_idx₀
  have hidxS_lt : idxS < 2 * 2 ^ m := lt_of_le_of_lt hidxS_le hidx₀_lt
  have hidxS_min : ∀ j < idxS, hits j = false := fun j hj =>
    Bool.eq_false_iff.mpr (Nat.find_min hex_hit hj)
  have hidxS_out : (Universal.universal (decodeDesc (unframe (progOfIdx idxS)),
      (dropFrame (progOfIdx idxS)).map eBit, 2 ^ m)).1.map (· != 0) = x :=
    hhits_eq_x idxS hidxS_lt hidxS_hit
  -- Construct the exact state sequence `st : ℕ → List Bool` of length `R = 1 + m + idxS + 1`.
  let R := 1 + m + idxS + 1
  let st : ℕ → List Bool := fun j =>
    if j = 0 then false :: encKtParams params
    else if j ≤ 1 + m then
      let a := j - 1
      true :: encKtState ((params, ((a, 2 ^ a), (min (2 ^ a) x.length, 0))), (false, []))
    else if j ≤ 1 + m + idxS then
      let i := j - (1 + m)
      true :: encKtState ((params, ((m, 2 ^ m), (x.length, i))), (false, []))
    else
      true :: encKtState ((params, ((m, 2 ^ m), (x.length, idxS + 1))), (true, x))
  have hst0 : st 0 = false :: encKtParams params := by simp [st]
  have hst_R : st R =
      true :: encKtState ((params, ((m, 2 ^ m), (x.length, idxS + 1))), (true, x)) := by
    dsimp only [st, R]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hstep_ok : ∀ j < R, st (j + 1) = ktStepFn (st j) ∧ st (j + 1) ≠ [] := by
    intro j hj
    have hne : st (j + 1) ≠ [] := by
      dsimp only [st]
      split_ifs <;> simp
    refine ⟨?_, hne⟩
    by_cases hj0 : j = 0
    · subst hj0
      rw [hst0, ktStepFn_init]
      dsimp only [st]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp [initKtState, params]
    · by_cases hj1 : j < 1 + m
      · have hstj : st j = true :: encKtState
            ((params, ((j - 1, 2 ^ (j - 1)), (min (2 ^ (j - 1)) x.length, 0))), (false, [])) := by
          dsimp only [st]
          rw [ite_eq_right hj0, ite_eq_left (by omega)]
        have hstj1 : st (j + 1) = true :: encKtState
            ((params, ((j, 2 ^ j), (min (2 ^ j) x.length, 0))), (false, [])) := by
          dsimp only [st]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          simp only [Nat.add_sub_cancel]
        rw [hstj, hstj1, ktStepFn_state]
        have hlt_m : j - 1 < m := by omega
        have hnhalt : ktStateHalts
            ((params, ((j - 1, 2 ^ (j - 1)), (min (2 ^ (j - 1)) x.length, 0))), (false, [])) =
            false := by
          simp [ktStateHalts, params, hlt_m]
        rw [hnhalt]
        simp only [Bool.false_eq_true, ↓reduceIte, ktStateNext, params, hlt_m, decide_true]
        have hpow : 2 ^ (j - 1) + 2 ^ (j - 1) = 2 ^ j := by
          conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_two]
        have hadd : j - 1 + 1 = j := by omega
        rw [hadd, hpow]
      · by_cases hj2 : j < 1 + m + idxS
        · set i := j - (1 + m)
          have hi_lt : i < idxS := by omega
          have hi_lt2 : i < 2 * 2 ^ m := lt_trans hi_lt hidxS_lt
          have hstj : st j = true :: encKtState
              ((params, ((m, 2 ^ m), (x.length, i))), (false, [])) := by
            by_cases hjeq : j = 1 + m
            · subst hjeq
              dsimp only [st, i]
              rw [ite_eq_right (by omega), ite_eq_left le_rfl]
              simp [Nat.min_eq_right hxlen_le]
            · dsimp only [st, i]
              rw [ite_eq_right hj0, ite_eq_right (by omega), ite_eq_left (by omega)]
          have hstj1 : st (j + 1) = true :: encKtState
              ((params, ((m, 2 ^ m), (x.length, i + 1))), (false, [])) := by
            dsimp only [st]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
            have : j + 1 - (1 + m) = i + 1 := by omega
            rw [this]
          rw [hstj, hstj1, ktStepFn_state]
          have hnhalt : ktStateHalts
              ((params, ((m, 2 ^ m), (x.length, i))), (false, [])) = false := by
            simp [ktStateHalts, params, hi_lt2]
          rw [hnhalt]
          simp only [Bool.false_eq_true, ↓reduceIte, ktStateNext, params, lt_irrefl, decide_false]
          have hhit_i : hits i = false := hidxS_min i hi_lt
          change _ = true :: encKtState
            ((params, ((m, 2 ^ m), (x.length, i + 1))), (hits i, if hits i then _ else []))
          rw [hhit_i]
          rfl
        · -- Final transition `j = 1 + m + idxS`: hits `idxS` and sets `(true, x)`.
          have hjeq : j = 1 + m + idxS := by omega
          subst hjeq
          have hstj : st (1 + m + idxS) = true :: encKtState
              ((params, ((m, 2 ^ m), (x.length, idxS))), (false, [])) := by
            by_cases hidx0 : idxS = 0
            · rw [hidx0]
              dsimp only [st]
              rw [ite_eq_right (by omega), ite_eq_left (by omega)]
              simp [Nat.min_eq_right hxlen_le]
            · dsimp only [st]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left le_rfl]
              simp
          rw [hstj, hst_R, ktStepFn_state]
          have hnhalt : ktStateHalts
              ((params, ((m, 2 ^ m), (x.length, idxS))), (false, [])) = false := by
            simp [ktStateHalts, params, hidxS_lt]
          rw [hnhalt]
          simp only [Bool.false_eq_true, ↓reduceIte, ktStateNext, params, lt_irrefl, decide_false]
          change _ = true :: encKtState
            ((params, ((m, 2 ^ m), (x.length, idxS + 1))),
              (hits idxS, if hits idxS then _ else []))
          rw [hidxS_hit, ite_eq_left rfl, hidxS_out]
  have hstep_stop : ktStepFn (st R) = [] := by
    rw [hst_R, ktStepFn_state]
    simp [ktStateHalts]
  have hM_len : ∀ j ≤ R, (st j).length ≤ M_max := by
    intro j hj
    have hm_le_pow : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    by_cases hj0 : j = 0
    · subst hj0; rw [hst0]; dsimp only [M_max, P]; simp; omega
    · by_cases hj1 : j ≤ 1 + m
      · have hstj : st j = true :: encKtState
            ((params, ((j - 1, 2 ^ (j - 1)), (min (2 ^ (j - 1)) x.length, 0))), (false, [])) := by
          dsimp only [st]; rw [ite_eq_right hj0, ite_eq_left hj1]
        rw [hstj]
        have h2a : 2 ^ (j - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        exact length_encKtState_le _ P (2 ^ m) le_rfl (by dsimp only; omega) h2a
          ((min_le_left _ _).trans h2a) (by dsimp only; omega) (by simp)
      · by_cases hj2 : j ≤ 1 + m + idxS
        · have hstj : st j = true :: encKtState
              ((params, ((m, 2 ^ m), (x.length, j - (1 + m)))), (false, [])) := by
            dsimp only [st]; rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_left hj2]
          rw [hstj]
          exact length_encKtState_le _ P (2 ^ m) le_rfl hm_le_pow le_rfl hxlen_le
            (by dsimp only; omega) (by simp)
        · have hjeq : j = R := by omega
          subst hjeq; rw [hst_R]
          exact length_encKtState_le _ P (2 ^ m) le_rfl hm_le_pow le_rfl hxlen_le
            (by dsimp only; omega) hxlen_le
  have hR_le : R ≤ R_max := by dsimp only [R, R_max]; omega
  have hT_ge : ktDecC * (R + 1) * (M_max + 1) ^ ktDecD ≤
      ktDecC * (R_max + 1) * (M_max + 1) ^ ktDecD :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  rw [isKtRepr_iff]
  unfold ktProgram
  have hrun := ktDecoder_spec (false :: encKtParams params) R M_max st hst0 hstep_ok hstep_stop
    hM_len (ktDecC * (R_max + 1) * (M_max + 1) ^ ktDecD) hT_ge
  rw [hst_R, ktFinFn_state] at hrun
  exact hrun

private lemma length_encNat_le_clog_kt (k : ℕ) : (encNat k).length ≤ Nat.clog 2 (k + 1) + 2 := by
  have hlt : k < 2 ^ Nat.clog 2 (k + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_pow_clog (by omega) (k + 1))
  have h1 := length_encNat_le_of_lt_two_pow hlt
  omega

/-- Uniform linear upper bound on the `Kt` cost of `ktProgram m |x| u (H_u(x))` whenever
`Kt(x) ≤ m` and `1 ≤ m`. -/
private theorem ktProgram_cost_le :
    ∃ K_kt : ℕ, 1 ≤ K_kt ∧
      ∀ (x u : List Bool) (m : ℕ),
        1 ≤ m →
        kt x ≤ m →
        u.length = isoSeedLenPow2 x.length m →
        let h := evalCircuitOutputs (isolationCircuitCode x.length u) x
        let P := (encKtParams ((m, x.length), (u, h))).length
        let M_max := 4 * P + 24 * 2 ^ m + 40
        let R_max := m + 2 * 2 ^ m + 4
        rKtCost (ktProgram m x.length u h)
          (ktDecC * (R_max + 1) * (M_max + 1) ^ ktDecD) ≤ K_kt * (m + 1) := by
  let K_iso := 48 * isoWalkConst + Nat.clog 2 eccConst + 10
  have hK_iso := isoSeedLenPow2_le
  let D_len := (frame (eDesc ktDecoderDesc)).length
  let K_P := 12 * K_iso + 18 * isoWalkConst + 100
  let K_M := 4 * K_P + 200
  let K_T := ktDecC * 8 * K_M ^ ktDecD
  let K_kt := D_len + K_P + Nat.clog 2 (K_T + 1) + ktDecD + 20
  refine ⟨K_kt, by dsimp only [K_kt]; omega, fun x u m hm_pos hkt hu_len => ?_⟩
  intro h P M_max R_max
  have hcl_n : Nat.clog 2 (x.length + 1) ≤ m + 1 := by
    have h1 := (clog_length_le_kt x).trans hkt
    have h2 : x.length ≤ 2 ^ m :=
      (Nat.le_pow_clog (by omega) x.length).trans (Nat.pow_le_pow_right (by omega) h1)
    have h3 : x.length + 1 ≤ 2 ^ (m + 1) := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]; omega
    exact Nat.clog_le_of_le_pow h3
  have hcl_m : Nat.clog 2 (m + 1) ≤ m :=
    Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := m); omega)
  have hu_le : u.length ≤ K_iso * (Nat.clog 2 (x.length + 1) + m + 6) := by
    rw [hu_len]; exact hK_iso x.length m
  have hh_le : h.length ≤ 18 * isoWalkConst * (m + 1) := by
    have hlen_h : h.length = (isoWalkVertices x.length u).length := by
      dsimp only [h]
      rw [evalCircuitOutputs_isolationCircuitCode x.length u x rfl, List.length_map]
    rw [hlen_h,
      length_isoWalkVertices_of_seedLen x.length (32 * 2 ^ m)
        (hu_len.trans (isoSeedLenPow2_eq x.length m)),
      isoWalkLen_two_pow_mul]
    calc isoWalkConst * (2 * (m + 5) + 8)
        ≤ isoWalkConst * (18 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 18 * isoWalkConst * (m + 1) := by ring
  have hP_le : P ≤ K_P * (m + 1) := by
    have hlenP : P ≤ 4 * (encNat m).length + 2 * (encNat x.length).length +
        2 * u.length + h.length + 10 := by
      dsimp only [P, encKtParams]
      simp only [length_encPair, encBits_apply]
      omega
    have hm_enc := length_encNat_le_clog_kt m
    have hn_enc := length_encNat_le_clog_kt x.length
    have h2u : 2 * u.length ≤ 12 * K_iso * (m + 1) := by
      have h1 : Nat.clog 2 (x.length + 1) + m + 6 ≤ 6 * (m + 1) := by omega
      calc 2 * u.length ≤ 2 * (K_iso * (Nat.clog 2 (x.length + 1) + m + 6)) :=
            Nat.mul_le_mul_left 2 hu_le
        _ ≤ 2 * (K_iso * (6 * (m + 1))) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K_iso h1)
        _ = 12 * K_iso * (m + 1) := by ring
    have hKP_eq : K_P * (m + 1) =
        12 * K_iso * (m + 1) + 18 * isoWalkConst * (m + 1) + 100 * (m + 1) := by
      dsimp only [K_P]; ring
    omega
  have hm1_pow : m + 1 ≤ 2 ^ m := by
    have := Nat.lt_two_pow_self (n := m); omega
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hR_pow : R_max + 1 ≤ 8 * 2 ^ m := by dsimp only [R_max]; omega
  have hM_pow : M_max + 1 ≤ K_M * 2 ^ m := by
    have h4P : 4 * P ≤ 4 * K_P * 2 ^ m := by
      calc 4 * P ≤ 4 * (K_P * (m + 1)) := Nat.mul_le_mul_left 4 hP_le
        _ ≤ 4 * (K_P * 2 ^ m) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left K_P hm1_pow)
        _ = 4 * K_P * 2 ^ m := by ring
    have hKM_eq : K_M * 2 ^ m = 4 * K_P * 2 ^ m + 200 * 2 ^ m := by dsimp only [K_M]; ring
    dsimp only [M_max]; omega
  have hT_pow : ktDecC * (R_max + 1) * (M_max + 1) ^ ktDecD ≤
      2 ^ (Nat.clog 2 (K_T + 1) + (ktDecD + 1) * m) := by
    have h1 : (M_max + 1) ^ ktDecD ≤ K_M ^ ktDecD * 2 ^ (ktDecD * m) := by
      calc (M_max + 1) ^ ktDecD ≤ (K_M * 2 ^ m) ^ ktDecD := Nat.pow_le_pow_left hM_pow ktDecD
        _ = K_M ^ ktDecD * (2 ^ m) ^ ktDecD := mul_pow _ _ _
        _ = K_M ^ ktDecD * 2 ^ (ktDecD * m) := by rw [← pow_mul, mul_comm m ktDecD]
    have h2 : ktDecC * (R_max + 1) * (M_max + 1) ^ ktDecD ≤
        K_T * 2 ^ ((ktDecD + 1) * m) := by
      calc ktDecC * (R_max + 1) * (M_max + 1) ^ ktDecD
          ≤ ktDecC * (8 * 2 ^ m) * (K_M ^ ktDecD * 2 ^ (ktDecD * m)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left ktDecC hR_pow) h1
        _ = K_T * (2 ^ m * 2 ^ (ktDecD * m)) := by dsimp only [K_T]; ring
        _ = K_T * 2 ^ ((ktDecD + 1) * m) := by
            rw [← pow_add, show m + ktDecD * m = (ktDecD + 1) * m by ring]
    have hKT : K_T ≤ 2 ^ Nat.clog 2 (K_T + 1) :=
      (Nat.le_succ K_T).trans (Nat.le_pow_clog (by omega) (K_T + 1))
    calc ktDecC * (R_max + 1) * (M_max + 1) ^ ktDecD
        ≤ K_T * 2 ^ ((ktDecD + 1) * m) := h2
      _ ≤ 2 ^ Nat.clog 2 (K_T + 1) * 2 ^ ((ktDecD + 1) * m) := Nat.mul_le_mul_right _ hKT
      _ = 2 ^ (Nat.clog 2 (K_T + 1) + (ktDecD + 1) * m) := (pow_add 2 _ _).symm
  have hclog_T : Nat.clog 2 (ktDecC * (R_max + 1) * (M_max + 1) ^ ktDecD) ≤
      Nat.clog 2 (K_T + 1) + (ktDecD + 1) * m := Nat.clog_le_of_le_pow hT_pow
  have hp_len : (ktProgram m x.length u h).length ≤ D_len + 1 + K_P * (m + 1) := by
    unfold ktProgram
    simp only [List.length_append, List.length_cons]
    change D_len + (P + 1) ≤ _
    omega
  rw [rKtCost_eq_add_clog]
  have hD : D_len ≤ D_len * (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hcT : Nat.clog 2 (K_T + 1) ≤ Nat.clog 2 (K_T + 1) * (m + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hDm : (ktDecD + 1) * m ≤ (ktDecD + 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
  have hKkt_eq : K_kt * (m + 1) = D_len * (m + 1) + K_P * (m + 1) +
      Nat.clog 2 (K_T + 1) * (m + 1) + ktDecD * (m + 1) + 20 * (m + 1) := by
    dsimp only [K_kt]; ring
  have hDm_eq : (ktDecD + 1) * (m + 1) = ktDecD * (m + 1) + (m + 1) := by ring
  omega

/-! ### Search-to-Decision Algorithms for `Kt` (Theorems 2(ii), 24, and `Kt` Short Lists) -/

/-- Explicit universal linear upper bound on `Kt(x)` as a function of `|x|`. -/
noncomputable def ktLinearBound (n : ℕ) : ℕ :=
  (2 * echoCode.length + 10) * (n + 1)

theorem kt_le_linearBound (x : List Bool) : kt x ≤ ktLinearBound x.length := by
  have h1 := kt_le_of_isKtRepr (exists_isKtRepr x)
  rw [rKtCost_eq_add_clog, List.length_append, length_frame] at h1
  have hclog : Nat.clog 2 (x.length + 1) ≤ x.length + 1 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold ktLinearBound
  nlinarith

private lemma computableInPolyTime_ktLinearBound :
    ComputableInPolyTime ktLinearBound encUnary encUnary := by
  have haux : ∀ C : ℕ, ComputableInPolyTime (fun n : ℕ => C * (n + 1)) encUnary encUnary :=
    fun C => ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const C).prod
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
          (ComputableInPolyTime.const 1)))
  exact (haux (2 * echoCode.length + 10)).of_enc_eq fun _ => rfl

/-- Universal linear factor for the `Kt` search-to-decision complexity bound. -/
noncomputable def ktSearchFactor : ℕ := 2 * ktProgram_cost_le.choose

/-- Deterministic assembly of the `Kt` program from `(x, k)` and random seed `u`. -/
noncomputable def ktEncoderDet (inp : (List Bool × ℕ) × List Bool) : List Bool :=
  let x := inp.1.1
  let m := max 1 (min (ktLinearBound x.length) inp.1.2)
  let u := inp.2
  let h := evalCircuitOutputs (isolationCircuitCode x.length u) x
  ktProgram m x.length u h

/-- Concrete randomized polynomial-time search-to-decision algorithm for `Kt` (Theorem 2(ii)). -/
noncomputable def ktSearchAlg (inp : List Bool × ℕ) : ProbComp (List Bool) :=
  let x := inp.1
  let m := max 1 (min (ktLinearBound x.length) inp.2)
  (fun u => ktEncoderDet (inp, u)) <$> BitString.sampleList (isoSeedLenPow2 x.length m)

theorem isPPTOn_ktSearchAlg :
    IsPPTOn (encPair encBits encNat) encBits ktSearchAlg := by
  have hx := ComputableInPolyTime.fst encBits encNat
  have hk := ComputableInPolyTime.snd encBits encNat
  have hlen := Decoder.unary.computableInPolyTime.comp hx
  have hbd := computableInPolyTime_ktLinearBound.comp hlen
  have hmin := ComputableInPolyTime.binary_min_unary' hbd hk
  have hm_u := ComputableInPolyTime.unary_max' (ComputableInPolyTime.const 1) hmin
  have hcount : ComputableInPolyTime
      (fun inp : List Bool × ℕ =>
        isoSeedLenPow2 inp.1.length (max 1 (min (ktLinearBound inp.1.length) inp.2)))
      (encPair encBits encNat) encUnary :=
    computableInPolyTime_isoSeedLenPow2.comp (hlen.prod hm_u)
  have hdet : ComputableInPolyTime ktEncoderDet
      (encPair (encPair encBits encNat) encBits) encBits := by
    let encIn := encPair (encPair encBits encNat) encBits
    have ha := ComputableInPolyTime.fst (encPair encBits encNat) encBits
    have hu := ComputableInPolyTime.snd (encPair encBits encNat) encBits
    have hax := hx.comp ha
    have hak := hk.comp ha
    have halen := Decoder.unary.computableInPolyTime.comp hax
    have habd := computableInPolyTime_ktLinearBound.comp halen
    have hamin := ComputableInPolyTime.binary_min_unary' habd hak
    have ham_u := ComputableInPolyTime.unary_max' (ComputableInPolyTime.const 1) hamin
    have ham_bin := computableInPolyTime_unaryToBinary.comp ham_u
    have han_bin := computableInPolyTime_unaryToBinary.comp halen
    have hcirc := computableInPolyTime_isolationCircuitCode.comp (halen.prod hu)
    have hh := computableInPolyTime_evalCircuitOutputs hcirc hax
    have hpar : ComputableInPolyTime (fun q : (List Bool × ℕ) × List Bool =>
        encKtParams
          (((max 1 (min (ktLinearBound q.1.1.length) q.1.2), q.1.1.length),
            (q.2, evalCircuitOutputs (isolationCircuitCode q.1.1.length q.2) q.1.1))))
        encIn encBits :=
      ((ham_bin.prod han_bin).prod (hu.prod hh)).of_enc_eq fun _ => rfl
    have htagged := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) hpar
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.const (frame (eDesc ktDecoderDesc))) htagged
  exact IsPPTOn.of_seeded hcount hdet

/-- Core quantitative guarantee of `ktSearchAlg (x, k)` whenever `Kt(x) ≤ k`. -/
theorem ktSearchAlg_prob_ge {x : List Bool} {k : ℕ} (hk : kt x ≤ k) :
    (99 / 100 : ℝ) ≤
      ((ProbComp.eval (ktSearchAlg (x, k))).toOuterMeasure
        { p | ∃ t, IsKtRepr x p t ∧ rKtCost p t ≤ ktSearchFactor * (k + 1) }).toReal := by
  set m := max 1 (min (ktLinearBound x.length) k)
  have hm_pos : 1 ≤ m := le_max_left _ _
  have hkt_m : kt x ≤ m := (le_min (kt_le_linearBound x) hk).trans (le_max_right _ _)
  have hm_le_k1 : m ≤ k + 1 := by
    have h1 : min (ktLinearBound x.length) k ≤ k := min_le_right _ _
    dsimp only [m]; omega
  classical
  -- Set `W` of all length-`|x|` outputs of deterministic programs of length `≤ m` in `2^m` steps.
  let rawOuts : Finset (Option (List Bool)) :=
    (Finset.range (2 * 2 ^ m)).image fun idx => universalTMRunFor (progOfIdx idx) (2 ^ m)
  let optToFinset : Option (List Bool) → Finset (List Bool)
    | some y => {y}
    | none => ∅
  let W : Finset (List Bool) :=
    (rawOuts.biUnion optToFinset).filter (fun y => y.length = x.length)
  have hW_mem : ∀ w : List Bool, w ∈ W ↔
      w.length = x.length ∧
      ∃ idx < 2 * 2 ^ m, universalTMRunFor (progOfIdx idx) (2 ^ m) = some w := by
    intro w
    simp only [W, rawOuts, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨o, ⟨idx, hidx, rfl⟩, ho⟩, hlen⟩
      cases hr : universalTMRunFor (progOfIdx idx) (2 ^ m) with
      | none => simp [optToFinset, hr] at ho
      | some y =>
        simp only [optToFinset, hr, Finset.mem_singleton] at ho
        subst ho
        exact ⟨hlen, idx, hidx, hr⟩
    · rintro ⟨hlen, idx, hidx, hr⟩
      refine ⟨⟨some w, ⟨idx, hidx, hr⟩, by simp [optToFinset]⟩, hlen⟩
  have hW_len : ∀ w ∈ W, w.length = x.length := fun w hw => (hW_mem w).mp hw |>.1
  have hW_card : W.card ≤ 32 * 2 ^ m := by
    have h1 : W.card ≤ (rawOuts.biUnion optToFinset).card := Finset.card_filter_le _ _
    have h2 : (rawOuts.biUnion optToFinset).card ≤ ∑ o ∈ rawOuts, (optToFinset o).card :=
      Finset.card_biUnion_le
    have h3 : (∑ o ∈ rawOuts, (optToFinset o).card) ≤ rawOuts.card := by
      calc ∑ o ∈ rawOuts, (optToFinset o).card
          ≤ ∑ _o ∈ rawOuts, 1 := Finset.sum_le_sum fun o _ => by cases o <;> simp [optToFinset]
        _ = rawOuts.card := by simp
    have h4 : rawOuts.card ≤ (Finset.range (2 * 2 ^ m)).card := Finset.card_image_le
    rw [Finset.card_range] at h4
    omega
  -- By Lemma 15 (`isolationCircuit_prob_ge`), random `u` isolates `W` w.p. `≥ 99 / 100`.
  have hiso_prob := isolationCircuit_prob_ge x.length (32 * 2 ^ m) W hW_len hW_card
  rw [← isoSeedLenPow2_eq] at hiso_prob
  set Target : Set (List Bool) :=
    { p | ∃ t, IsKtRepr x p t ∧ rKtCost p t ≤ ktSearchFactor * (k + 1) }
  have hgood_to_target : ∀ u : List Bool, u.length = isoSeedLenPow2 x.length m →
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
        evalCircuitOutputs (isolationCircuitCode x.length u) w ≠
          evalCircuitOutputs (isolationCircuitCode x.length u) w') →
      ktEncoderDet ((x, k), u) ∈ Target := by
    intro u hu_len hu_iso
    have hx_W : x ∈ W := by
      rw [hW_mem]
      obtain ⟨p₀, t₀, hcost₀, hrepr₀⟩ := kt_spec x
      have hp₀_len : p₀.length ≤ m := length_le_of_rKtCost_le (hcost₀.le.trans hkt_m)
      have ht₀_le : t₀ ≤ 2 ^ m := by
        have hcl : Nat.clog 2 t₀ ≤ m := clog_le_of_rKtCost_le (hcost₀.le.trans hkt_m)
        exact (Nat.le_pow_clog (by omega) t₀).trans (Nat.pow_le_pow_right (by omega) hcl)
      obtain ⟨idx₀, hidx₀_lt, hidx₀_eq⟩ := exists_progOfIdx_eq hp₀_len
      refine ⟨rfl, idx₀, hidx₀_lt, ?_⟩
      rw [hidx₀_eq]
      exact universalTMRunFor_mono ht₀_le hrepr₀
    have hiso_x : ∀ w : List Bool, w.length = x.length →
        (∃ idx < 2 * 2 ^ m, universalTMRunFor (progOfIdx idx) (2 ^ m) = some w) →
        w ≠ x → evalCircuitOutputs (isolationCircuitCode x.length u) w ≠
          evalCircuitOutputs (isolationCircuitCode x.length u) x := by
      intro w hw_len hw_ex hne
      exact hu_iso w ((hW_mem w).mpr ⟨hw_len, hw_ex⟩) x hx_W hne
    let h := evalCircuitOutputs (isolationCircuitCode x.length u) x
    let P := (encKtParams ((m, x.length), (u, h))).length
    let M_max := 4 * P + 24 * 2 ^ m + 40
    let R_max := m + 2 * 2 ^ m + 4
    let t_dec := ktDecC * (R_max + 1) * (M_max + 1) ^ ktDecD
    have hrepr : IsKtRepr x (ktProgram m x.length u h) t_dec :=
      isKtRepr_ktProgram_of_isolating hkt_m hiso_x
    have hcost : rKtCost (ktProgram m x.length u h) t_dec ≤ ktProgram_cost_le.choose * (m + 1) :=
      ktProgram_cost_le.choose_spec.2 x u m hm_pos hkt_m hu_len
    have hcost' : rKtCost (ktProgram m x.length u h) t_dec ≤ ktSearchFactor * (k + 1) := by
      have hm1 : m + 1 ≤ 2 * (k + 1) := by omega
      calc rKtCost (ktProgram m x.length u h) t_dec
          ≤ ktProgram_cost_le.choose * (m + 1) := hcost
        _ ≤ ktProgram_cost_le.choose * (2 * (k + 1)) := Nat.mul_le_mul_left _ hm1
        _ = ktSearchFactor * (k + 1) := by unfold ktSearchFactor; ring
    exact ⟨t_dec, hrepr, hcost'⟩
  have hmap : ∀ {α β : Type} (μ : PMF α) (f : α → β) (S : Set β),
      (μ.map f).toOuterMeasure S = ∑' a, if f a ∈ S then μ a else 0 := by
    intro α β μ f S
    rw [PMF.toOuterMeasure_apply]
    have hstep : ∀ b, Set.indicator S (fun z => (μ.map f) z) b =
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
        exact tsum_eq_zero_iff.mpr fun a => ite_eq_right (fun h => hb h.2)
    change (∑' b, Set.indicator S (fun z => (μ.map f) z) b) = _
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
  have hle_enn :
      ((BitString.uniformList (isoSeedLenPow2 x.length m)).map fun u =>
        decide (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
          evalCircuitOutputs (isolationCircuitCode x.length u) w ≠
            evalCircuitOutputs (isolationCircuitCode x.length u) w')) true ≤
      (ProbComp.eval (ktSearchAlg (x, k))).toOuterMeasure Target := by
    rw [ktSearchAlg, ProbComp.eval_map, BitString.eval_sampleList, hmap, PMF.map_apply]
    refine tsum_le_tsum fun u => ?_
    by_cases hu_supp : u ∈ (BitString.uniformList (isoSeedLenPow2 x.length m)).support
    · by_cases hdec : true = decide (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
          evalCircuitOutputs (isolationCircuitCode x.length u) w ≠
            evalCircuitOutputs (isolationCircuitCode x.length u) w')
      · rw [ite_eq_left hdec, ite_eq_left
          (hgood_to_target u (BitString.length_of_mem_support_uniformList hu_supp)
            (of_decide_eq_true hdec.symm))]
      · rw [ite_eq_right hdec]; exact bot_le
    · have h0 : BitString.uniformList (isoSeedLenPow2 x.length m) u = 0 :=
        not_not.mp ((PMF.mem_support_iff _ _).not.mp hu_supp)
      simp [h0]
  exact hiso_prob.trans (ENNReal.toReal_mono (pmf_outerMeasure_ne_top_kt _ _) hle_enn)

/-- **Theorem 2(ii) (Instance-based search-to-decision reduction for `Kt`, `(x, k)` form)**:
there is a randomized polynomial-time algorithm that, given `x` and any `k ≥ Kt(x)`, outputs with
probability at least `99 / 100` a valid deterministic `Kt` representation of `x` of complexity
`O(k)`. -/
theorem theorem_2_ii_kt_search_to_decision :
    ∃ (C : ℕ) (Alg : List Bool × ℕ → ProbComp (List Bool)),
      IsPPTOn (encPair encBits encNat) encBits Alg ∧
      ∀ (x : List Bool) (k : ℕ), kt x ≤ k →
        (99 / 100 : ℝ) ≤
          ((ProbComp.eval (Alg (x, k))).toOuterMeasure
            { p | ∃ t, IsKtRepr x p t ∧ rKtCost p t ≤ C * (k + 1) }).toReal :=
  ⟨ktSearchFactor, ktSearchAlg, isPPTOn_ktSearchAlg, fun _ _ hk => ktSearchAlg_prob_ge hk⟩

/-- Single-query oracle PPT search-to-decision algorithm for `Kt` (Theorem 24). -/
noncomputable def ktOracleSearchAlg (C_approx : ℕ) (x : List Bool) :
    WordOracleComp Unit (List Bool) := do
  let reply ← List.take (Nat.clog 2 (C_approx + 1) + ktLinearBound x.length + 10) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x)
  ProbOracleComp.sample (ktSearchAlg (x, C_approx * Decoder.nat.decode reply))

theorem isOraclePPTOn_ktOracleSearchAlg (C_approx : ℕ) :
    IsOraclePPTOn (Operation := Unit) encBits encBits (ktOracleSearchAlg C_approx) := by
  have hlim : ComputableInPolyTime
      (fun x : List Bool => Nat.clog 2 (C_approx + 1) + ktLinearBound x.length + 10)
      encBits encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const (Nat.clog 2 (C_approx + 1)))
        (computableInPolyTime_ktLinearBound.comp Decoder.unary.computableInPolyTime))
      (ComputableInPolyTime.const 10)
  have hq : IsOraclePPTOn (Operation := Unit) encBits encBits
      (fun x : List Bool =>
        List.take (Nat.clog 2 (C_approx + 1) + ktLinearBound x.length + 10) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x)) :=
    IsOraclePPTOn.query_take () ComputableInPolyTime.id' hlim
  have hcont_prep : ComputableInPolyTime
      (fun p : List Bool × List Bool => (p.1, C_approx * Decoder.nat.decode p.2))
      (encPair encBits encBits) (encPair encBits encNat) :=
    (ComputableInPolyTime.fst encBits encBits).prod
      (ComputableInPolyTime.binary_mul.comp
        ((ComputableInPolyTime.const (encOut := encNat) C_approx).prod
          (Decoder.nat.computableInPolyTime.comp (ComputableInPolyTime.snd encBits encBits))))
  have hcont : IsOraclePPTOn (Operation := Unit) (encPair encBits encBits) encBits
      (fun p => ProbOracleComp.sample (ktSearchAlg (p.1, C_approx * Decoder.nat.decode p.2))) :=
    (isPPTOn_ktSearchAlg.preprocess hcont_prep).isOraclePPTOn
  exact hq.bind_with hcont

/-- **Theorem 24 (Instance-based search-to-decision reduction for `Kt`)**:
for every function `O : {0, 1}^* → ℕ` linearly approximating `Kt`, there is a randomized
polynomial-time oracle algorithm `Alg` (`IsOraclePPTOn`) that on any input `x`:
1. Makes a **single** query `q = x` to `O` (every supported trace logs query list `[x]`);
2. Outputs with probability at least `99 / 100` a valid deterministic `Kt` representation of `x`
   of complexity `O(Kt(x))`. -/
theorem theorem_24_kt_search_to_decision {O : List Bool → ℕ}
    (hO : LinearlyApproximatesKt O) :
    ∃ (K : ℕ) (Alg : List Bool → WordOracleComp Unit (List Bool)),
      IsOraclePPTOn (Operation := Unit) encBits encBits Alg ∧
      ∀ x : List Bool,
        (∀ p log, (p, log) ∈ (ProbOracleComp.runWith (natOracleLogHandler O) (Alg x) []).support →
          log = [x]) ∧
        (99 / 100 : ℝ) ≤
          (((ProbOracleComp.runWith (natOracleLogHandler O) (Alg x) []).map Prod.fst).toOuterMeasure
            { p | ∃ t, IsKtRepr x p t ∧ rKtCost p t ≤ K * (kt x + 1) }).toReal := by
  obtain ⟨C, hC_pos, happrox⟩ := hO
  refine ⟨ktSearchFactor * (C * C + 1), ktOracleSearchAlg C,
    isOraclePPTOn_ktOracleSearchAlg C, fun x => ?_⟩
  obtain ⟨hlow, hhigh⟩ := happrox x
  have hC_real : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
  have hOx_le : O x ≤ C * kt x := by
    have : (O x : ℝ) ≤ ((C * kt x : ℕ) : ℝ) := by push_cast; exact hhigh
    exact_mod_cast this
  have hkt_le_COx : kt x ≤ C * O x := by
    have h1 := (div_le_iff₀ hC_real).mp hlow
    have : (kt x : ℝ) ≤ ((C * O x : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hlen_Ox : (encNat (O x)).length ≤ Nat.clog 2 (C + 1) + ktLinearBound x.length + 10 := by
    have hbd_le : O x < 2 ^ (Nat.clog 2 (C + 1) + ktLinearBound x.length + 10) := by
      have h1 : O x ≤ C * ktLinearBound x.length :=
        hOx_le.trans (Nat.mul_le_mul_left C (kt_le_linearBound x))
      have hC_pow : C < 2 ^ Nat.clog 2 (C + 1) :=
        lt_of_lt_of_le (Nat.lt_succ_self C) (Nat.le_pow_clog (by omega) (C + 1))
      have hB_pow : ktLinearBound x.length < 2 ^ ktLinearBound x.length := Nat.lt_two_pow_self
      have hmul : C * ktLinearBound x.length <
          2 ^ Nat.clog 2 (C + 1) * 2 ^ ktLinearBound x.length :=
        Nat.mul_lt_mul_of_lt_of_le' hC_pow hB_pow.le (by unfold ktLinearBound; nlinarith)
      rw [← pow_add] at hmul
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) (by omega)))
    exact length_encNat_le_of_lt_two_pow hbd_le
  have htake_Ox : (encNat (O x)).take (Nat.clog 2 (C + 1) + ktLinearBound x.length + 10) =
      encNat (O x) := List.take_of_length_le hlen_Ox
  have hrun_eq : ProbOracleComp.runWith (natOracleLogHandler O) (ktOracleSearchAlg C x) [] =
      (ProbComp.eval (ktSearchAlg (x, C * O x))).map (fun p => (p, [x])) := by
    unfold ktOracleSearchAlg
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, natOracleLogHandler_apply, List.nil_append, PMF.map,
      PMF.pure_bind, Function.comp_apply, Prod.map_apply, id_eq, htake_Ox,
      Decoder.nat.decode_enc, ProbOracleComp.runWith_sample]
  refine ⟨fun p log hmem => ?_, ?_⟩
  · rw [hrun_eq] at hmem
    obtain ⟨p', _, hp'⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
    exact (Prod.mk.inj hp').2.symm
  · have hfst : (ProbOracleComp.runWith (natOracleLogHandler O) (ktOracleSearchAlg C x) []).map
        Prod.fst = ProbComp.eval (ktSearchAlg (x, C * O x)) := by
      rw [hrun_eq, PMF.map_comp]
      change (ProbComp.eval (ktSearchAlg (x, C * O x))).map id = _
      exact PMF.map_id _
    rw [hfst]
    have hbase := ktSearchAlg_prob_ge hkt_le_COx
    have hcost_le : ktSearchFactor * (C * O x + 1) ≤
        ktSearchFactor * (C * C + 1) * (kt x + 1) := by
      have h1 : C * O x + 1 ≤ (C * C + 1) * (kt x + 1) := by
        have h2 : C * O x ≤ C * (C * kt x) := Nat.mul_le_mul_left C hOx_le
        have h3 : (C * C + 1) * (kt x + 1) = C * (C * kt x) + C * C + kt x + 1 := by ring
        omega
      calc ktSearchFactor * (C * O x + 1)
          ≤ ktSearchFactor * ((C * C + 1) * (kt x + 1)) := Nat.mul_le_mul_left _ h1
        _ = ktSearchFactor * (C * C + 1) * (kt x + 1) := by ring
    have hsub :
        { p | ∃ t, IsKtRepr x p t ∧ rKtCost p t ≤ ktSearchFactor * (C * O x + 1) } ⊆
        { p | ∃ t, IsKtRepr x p t ∧
          rKtCost p t ≤ ktSearchFactor * (C * C + 1) * (kt x + 1) } :=
      fun _ ⟨t, hr, hc⟩ => ⟨t, hr, hc.trans hcost_le⟩
    have hmono := (ProbComp.eval (ktSearchAlg (x, C * O x))).toOuterMeasure.mono hsub
    exact hbase.trans (ENNReal.toReal_mono (pmf_outerMeasure_ne_top_kt _ _) hmono)

private lemma isoSeedLenPow2_mono_kt (n : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    isoSeedLenPow2 n ℓ₁ ≤ isoSeedLenPow2 n ℓ₂ := by
  rw [isoSeedLenPow2_eq, isoSeedLenPow2_eq]
  exact isoSeedLen_mono n (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by omega) h))

/-- Number of candidate `Kt` encodings `d(n) = ⌈log₂ (ktLinearBound n + 1)⌉ + 1 = log n + O(1)`. -/
noncomputable def ktShortListCount (n : ℕ) : ℕ :=
  Nat.clog 2 (ktLinearBound n + 1) + 1

/-- Deterministic assembly of the `log n + O(1)` `Kt` short list from `x` and a shared seed `u`. -/
noncomputable def ktShortListDet (p : List Bool × List Bool) : List (List Bool) :=
  let x := p.1
  let u := p.2
  (List.range (ktShortListCount x.length)).map fun β =>
    let m := max 1 (min (ktLinearBound x.length) (2 ^ β))
    ktEncoderDet ((x, 2 ^ β), u.take (isoSeedLenPow2 x.length m))

/-- Randomized polynomial-time `Kt` short-list generator (Corollary 3 `Kt` counterpart). -/
noncomputable def ktShortListAlg (x : List Bool) : ProbComp (List (List Bool)) :=
  (fun u => ktShortListDet (x, u)) <$>
    BitString.sampleList (isoSeedLenPow2 x.length (ktLinearBound x.length))

theorem isPPTOn_ktShortListAlg :
    IsPPTOn encBits (encList encBits) ktShortListAlg := by
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    Decoder.unary.computableInPolyTime
  have hbd := computableInPolyTime_ktLinearBound.comp hlen
  have hcount : ComputableInPolyTime
      (fun x : List Bool => isoSeedLenPow2 x.length (ktLinearBound x.length))
      encBits encUnary :=
    computableInPolyTime_isoSeedLenPow2.comp (hlen.prod hbd)
  have hdet : ComputableInPolyTime ktShortListDet (encPair encBits encBits) (encList encBits) := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hbd1 : ComputableInPolyTime
        (fun p : List Bool × List Bool => ktLinearBound p.1.length + 1)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.unary_add'
        (computableInPolyTime_ktLinearBound.comp (Decoder.unary.computableInPolyTime.comp hx))
        (ComputableInPolyTime.const 1)
    have hd : ComputableInPolyTime (fun p : List Bool × List Bool => ktShortListCount p.1.length)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.unary_add' ((ComputableInPolyTime.unary_clog_const 2).comp hbd1)
        (ComputableInPolyTime.const 1)
    have hrange := ComputableInPolyTime.unary_range' hd
    have hbody : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ =>
          let m := max 1 (min (ktLinearBound q.1.1.length) (2 ^ q.2))
          ktEncoderDet ((q.1.1, 2 ^ q.2), q.1.2.take (isoSeedLenPow2 q.1.1.length m)))
        (encPair (encPair encBits encBits) encUnary) encBits := by
      let encQ := encPair (encPair encBits encBits) encUnary
      have hq1 := ComputableInPolyTime.fst (encPair encBits encBits) encUnary
      have hβ := ComputableInPolyTime.snd (encPair encBits encBits) encUnary
      have hqx := (ComputableInPolyTime.fst encBits encBits).comp hq1
      have hqu := (ComputableInPolyTime.snd encBits encBits).comp hq1
      have hqlen := Decoder.unary.computableInPolyTime.comp hqx
      have hqbd := computableInPolyTime_ktLinearBound.comp hqlen
      have h2β := ComputableInPolyTime.binary_pow'
        (ComputableInPolyTime.const (encOut := encNat) 2) hβ
      have hmin := ComputableInPolyTime.binary_min_unary' hqbd h2β
      have hm_u := ComputableInPolyTime.unary_max' (ComputableInPolyTime.const 1) hmin
      have hm_bin := computableInPolyTime_unaryToBinary.comp hm_u
      have hn_bin := computableInPolyTime_unaryToBinary.comp hqlen
      have hs := computableInPolyTime_isoSeedLenPow2.comp (hqlen.prod hm_u)
      have hus := ComputableInPolyTime.bitsTakeWithInput hqu hs
      have hcirc := computableInPolyTime_isolationCircuitCode.comp (hqlen.prod hus)
      have hh := computableInPolyTime_evalCircuitOutputs hcirc hqx
      have hpar : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ =>
          let m := max 1 (min (ktLinearBound q.1.1.length) (2 ^ q.2))
          let us := q.1.2.take (isoSeedLenPow2 q.1.1.length m)
          encKtParams (((m, q.1.1.length),
            (us, evalCircuitOutputs (isolationCircuitCode q.1.1.length us) q.1.1))))
          encQ encBits :=
        ((hm_bin.prod hn_bin).prod (hus.prod hh)).of_enc_eq fun _ => rfl
      have htagged := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) hpar
      exact ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.const (frame (eDesc ktDecoderDesc))) htagged
    exact ComputableInPolyTime.mapWithInput hrange hbody
  exact IsPPTOn.of_seeded hcount hdet

/-- **Corollary 3 (`Kt` counterpart — Effective short lists of deterministic `Kt` programs)**:
given any string `x`, a randomized polynomial-time algorithm outputs a list of at most
`⌈log₂ (|x| + 1)⌉ + O(1)` strings that contains with probability at least `99 / 100` a valid
deterministic `Kt` representation of `x` of complexity `O(Kt(x))`. -/
theorem corollary_kt_short_lists :
    ∃ (C_list K : ℕ) (L : List Bool → ProbComp (List (List Bool))),
      IsPPTOn encBits (encList encBits) L ∧
      ∀ x : List Bool,
        (∀ ws ∈ (ProbComp.eval (L x)).support, ws.length ≤ Nat.clog 2 (x.length + 1) + C_list) ∧
        (99 / 100 : ℝ) ≤
          ((ProbComp.eval (L x)).toOuterMeasure
            { ws | ∃ p ∈ ws, ∃ t, IsKtRepr x p t ∧ rKtCost p t ≤ K * (kt x + 1) }).toReal := by
  let γ := 2 * echoCode.length + 10
  refine ⟨Nat.clog 2 (γ + 1) + 2, 2 * ktSearchFactor, ktShortListAlg, isPPTOn_ktShortListAlg,
    fun x => ?_⟩
  have hcount_le : ktShortListCount x.length ≤
      Nat.clog 2 (x.length + 1) + Nat.clog 2 (γ + 1) + 2 := by
    have h1 : ktLinearBound x.length + 1 ≤ (γ + 1) * (x.length + 1) := by
      unfold ktLinearBound; dsimp only [γ]; nlinarith
    have h2 : Nat.clog 2 (ktLinearBound x.length + 1) ≤
        Nat.clog 2 (γ + 1) + Nat.clog 2 (x.length + 1) := by
      refine Nat.clog_le_of_le_pow ?_
      calc ktLinearBound x.length + 1 ≤ (γ + 1) * (x.length + 1) := h1
        _ ≤ 2 ^ Nat.clog 2 (γ + 1) * 2 ^ Nat.clog 2 (x.length + 1) :=
            Nat.mul_le_mul (Nat.le_pow_clog (by omega) _) (Nat.le_pow_clog (by omega) _)
        _ = 2 ^ (Nat.clog 2 (γ + 1) + Nat.clog 2 (x.length + 1)) := (pow_add 2 _ _).symm
    unfold ktShortListCount; omega
  refine ⟨fun ws hws => ?_, ?_⟩
  · rw [ktShortListAlg, ProbComp.eval_map, BitString.eval_sampleList] at hws
    obtain ⟨u, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hws
    simp only [ktShortListDet, List.length_map, List.length_range]
    omega
  · set β₀ := Nat.clog 2 (kt x + 1)
    have hβ₀_lt : β₀ < ktShortListCount x.length := by
      unfold ktShortListCount
      have := Nat.clog_mono_right 2 (Nat.add_le_add_right (kt_le_linearBound x) 1)
      omega
    set m₀ := max 1 (min (ktLinearBound x.length) (2 ^ β₀))
    have hm₀_le : m₀ ≤ ktLinearBound x.length := by
      have h1 : 1 ≤ ktLinearBound x.length := by unfold ktLinearBound; nlinarith
      exact max_le h1 (min_le_left _ _)
    have hs_le : isoSeedLenPow2 x.length m₀ ≤ isoSeedLenPow2 x.length (ktLinearBound x.length) :=
      isoSeedLenPow2_mono_kt x.length hm₀_le
    have hkt_le : kt x ≤ 2 ^ β₀ :=
      (Nat.le_succ (kt x)).trans (Nat.le_pow_clog (by omega) (kt x + 1))
    have hbase := ktSearchAlg_prob_ge hkt_le
    have hcost_le : ktSearchFactor * (2 ^ β₀ + 1) ≤ 2 * ktSearchFactor * (kt x + 1) := by
      rcases Nat.eq_zero_or_pos (kt x) with h0 | hpos
      · have hβ0 : β₀ = 0 := by dsimp only [β₀]; rw [h0]; simp
        rw [hβ0, h0]; norm_num; omega
      · have hβpos : 1 ≤ β₀ := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by simp; omega)
        have hprev : 2 ^ (β₀ - 1) < kt x + 1 :=
          (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega : β₀ - 1 < β₀)
        have hpow : 2 ^ β₀ = 2 * 2 ^ (β₀ - 1) := by
          conv_lhs => rw [show β₀ = (β₀ - 1) + 1 by omega, pow_succ, mul_comm]
        have hle2 : 2 ^ β₀ + 1 ≤ 2 * (kt x + 1) := by omega
        calc ktSearchFactor * (2 ^ β₀ + 1)
            ≤ ktSearchFactor * (2 * (kt x + 1)) := Nat.mul_le_mul_left _ hle2
          _ = 2 * ktSearchFactor * (kt x + 1) := by ring
    set s₀ := isoSeedLenPow2 x.length m₀
    set GoodP : Set (List Bool) :=
      { p | ∃ t, IsKtRepr x p t ∧ rKtCost p t ≤ ktSearchFactor * (2 ^ β₀ + 1) }
    set GoodList : Set (List (List Bool)) :=
      { ws | ∃ p ∈ ws, ∃ t, IsKtRepr x p t ∧ rKtCost p t ≤ 2 * ktSearchFactor * (kt x + 1) }
    have hle_enn : (ProbComp.eval (ktSearchAlg (x, 2 ^ β₀))).toOuterMeasure GoodP ≤
        (ProbComp.eval (ktShortListAlg x)).toOuterMeasure GoodList := by
      rw [ktSearchAlg, ktShortListAlg, ProbComp.eval_map, ProbComp.eval_map,
        BitString.eval_sampleList, BitString.eval_sampleList,
        ← BitString.uniformList_take hs_le, PMF.map_comp]
      classical
      have hmap : ∀ {α β : Type} (μ : PMF α) (f : α → β) (S : Set β),
          (μ.map f).toOuterMeasure S = ∑' a, if f a ∈ S then μ a else 0 := by
        intro α β μ f S
        rw [PMF.toOuterMeasure_apply]
        have hstep : ∀ b, Set.indicator S (fun z => (μ.map f) z) b =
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
            exact tsum_eq_zero_iff.mpr fun a => ite_eq_right (fun h => hb h.2)
        change (∑' b, Set.indicator S (fun z => (μ.map f) z) b) = _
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
      rw [hmap, hmap]
      refine tsum_le_tsum fun u => ?_
      by_cases hu : ((fun u' => ktEncoderDet ((x, 2 ^ β₀), u')) ∘ List.take s₀) u ∈ GoodP
      · rw [ite_eq_left hu]
        obtain ⟨t, hrepr, hcost⟩ := hu
        have hmem : ktEncoderDet ((x, 2 ^ β₀), u.take s₀) ∈ ktShortListDet (x, u) := by
          unfold ktShortListDet
          exact List.mem_map.mpr ⟨β₀, List.mem_range.mpr hβ₀_lt, rfl⟩
        have hgood : ktShortListDet (x, u) ∈ GoodList :=
          ⟨_, hmem, t, hrepr, hcost.trans hcost_le⟩
        rw [ite_eq_left hgood]
      · rw [ite_eq_right hu]; exact bot_le
    exact hbase.trans (ENNReal.toReal_mono (pmf_outerMeasure_ne_top_kt _ _) hle_enn)

end Papers.lipics_icalp_2021_94
