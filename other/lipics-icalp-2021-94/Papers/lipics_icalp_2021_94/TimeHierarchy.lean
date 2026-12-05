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

public import Papers.lipics_icalp_2021_94.GapRKt
public import CslibFrontier.Computability.Complexity.Classes.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelComp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIte
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Size

/-!
# Strong Time Hierarchy Theorem for Sampling Distributions (Theorem 4)

This module formalizes Theorem 4 of Section 1.1.2 of Lu and Oliveira (ICALP 2021):

* Assuming `PromiseBPE encBits ⊆ PromiseE encBits`, there exists a universal constant `ζ > 0`
  such that for every time-constructible bound `T` satisfying `n^{1 / ζ} ≤ T(n) ≤ 2^n` for all
  sufficiently large `n`, there is a distribution ensemble `D_n = PMF.pure (z n)` supported on a
  single string `z n ∈ {0, 1}^n` such that:
  1. `z n` is deterministically computable from `1^n` in time `O(T(n))` (`ComputableInO`);
  2. Every randomized sampler `B(1^n)` running in time `O(T(n)^ζ)` has statistical distance at
     least `1 - 1 / T(n)^ζ` from `D_n` for all sufficiently large `n`.

It also provides unconditional, non-degenerate joint-hypothesis non-vacuity witnesses for the
headline theorems in this formalization.

## Main definitions

* `Papers.lipics_icalp_2021_94.statDist`: total variation (statistical) distance between
  distributions on bit strings.

## Main results

* `Papers.lipics_icalp_2021_94.statDist_pure_left`: exact identity
  `statDist (PMF.pure z) ν = 1 - (ν z).toReal`.
* `Papers.lipics_icalp_2021_94.theorem_4_strong_sampling_hierarchy`: Theorem 4.
* `Papers.lipics_icalp_2021_94.nonvacuity_linearlyApproximatesRKt`,
  `nonvacuity_linearlyApproximatesKt`, `nonvacuity_isNBitPrimeWord`,
  `nonvacuity_timeConstructible_bound`: non-vacuity witnesses.
-/

public section

namespace Papers.lipics_icalp_2021_94

open Cslib Cslib.BitString Cslib.Probability Cslib.Complexity
open Turing Turing.MultiTapeTM
open scoped ENNReal

/-! ### Statistical (Total Variation) Distance -/

/-- Total variation (statistical) distance between two distributions on `{0, 1}^*`:
`d_TV(μ, ν) = sup_{T ⊆ {0, 1}^*} |μ(T) - ν(T)|`. -/
noncomputable def statDist (μ ν : PMF (List Bool)) : ℝ :=
  ⨆ T : Set (List Bool), |(μ.toOuterMeasure T).toReal - (ν.toOuterMeasure T).toReal|

private lemma pmf_outer_le_one (μ : PMF (List Bool)) (T : Set (List Bool)) :
    μ.toOuterMeasure T ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc ∑' a, Set.indicator T (fun y => μ y) a
      ≤ ∑' a, μ a := tsum_le_tsum fun a => Set.indicator_le_self _ _ a
    _ = 1 := μ.tsum_coe

private lemma pmf_outer_toReal_le_one (μ : PMF (List Bool)) (T : Set (List Bool)) :
    (μ.toOuterMeasure T).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using pmf_outer_le_one μ T)

private lemma pmf_outer_singleton (μ : PMF (List Bool)) (z : List Bool) :
    μ.toOuterMeasure {z} = μ z := by
  rw [PMF.toOuterMeasure_apply, tsum_eq_single z]
  · simp
  · intro y hy; simp [Set.mem_singleton_iff, hy]

private lemma pmf_pure_outer_of_mem {z : List Bool} {T : Set (List Bool)} (hz : z ∈ T) :
    (PMF.pure z).toOuterMeasure T = 1 := by
  rw [PMF.toOuterMeasure_apply, tsum_eq_single z]
  · simp [hz]
  · intro y hy; simp [PMF.pure_apply_of_ne _ _ hy]

private lemma pmf_pure_outer_of_not_mem {z : List Bool} {T : Set (List Bool)} (hz : z ∉ T) :
    (PMF.pure z).toOuterMeasure T = 0 := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_eq_zero_iff.mpr fun y => ?_
  by_cases hy : y = z
  · subst hy; simp [hz]
  · simp [PMF.pure_apply_of_ne _ _ hy]

/-- Exact statistical distance from a point-mass distribution `PMF.pure z`:
`statDist (PMF.pure z) ν = 1 - (ν z).toReal`. -/
theorem statDist_pure_left (z : List Bool) (ν : PMF (List Bool)) :
    statDist (PMF.pure z) ν = 1 - (ν z).toReal := by
  unfold statDist
  have hbdd : BddAbove (Set.range fun T : Set (List Bool) =>
      |((PMF.pure z).toOuterMeasure T).toReal - (ν.toOuterMeasure T).toReal|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨T, rfl⟩
    have h1 := pmf_outer_toReal_le_one (PMF.pure z) T
    have h2 := pmf_outer_toReal_le_one ν T
    have h1' : 0 ≤ ((PMF.pure z).toOuterMeasure T).toReal := ENNReal.toReal_nonneg
    have h2' : 0 ≤ (ν.toOuterMeasure T).toReal := ENNReal.toReal_nonneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply le_antisymm
  · refine ciSup_le fun T => ?_
    by_cases hz : z ∈ T
    · rw [pmf_pure_outer_of_mem hz, ENNReal.toReal_one]
      have hle1 := pmf_outer_toReal_le_one ν T
      have hge : (ν z).toReal ≤ (ν.toOuterMeasure T).toReal := by
        rw [← pmf_outer_singleton]
        exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outer_le_one ν T))
          (ν.toOuterMeasure.mono (Set.singleton_subset_iff.mpr hz))
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [pmf_pure_outer_of_not_mem hz, ENNReal.toReal_zero, zero_sub, abs_neg,
        abs_of_nonneg ENNReal.toReal_nonneg]
      have hsum : ν.toOuterMeasure T + ν z ≤ 1 := by
        rw [← pmf_outer_singleton, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
          ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
        calc ∑' y, (Set.indicator T (fun w => ν w) y + Set.indicator {z} (fun w => ν w) y)
            ≤ ∑' y, ν y := by
              refine tsum_le_tsum fun y => ?_
              by_cases hy : y ∈ T
              · have hne : y ≠ z := fun h => hz (h ▸ hy)
                simp [hy, Set.mem_singleton_iff, hne]
              · by_cases hyz : y = z
                · subst hyz; simp [hz]
                · simp [hy, hyz]
          _ = 1 := ν.tsum_coe
      have hreal : (ν.toOuterMeasure T).toReal + (ν z).toReal ≤ 1 := by
        have hne1 : ν.toOuterMeasure T ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_outer_le_one ν T)
        have hne2 : ν z ≠ ⊤ := PMF.apply_ne_top ν z
        rw [← ENNReal.toReal_add hne1 hne2]
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hsum)
      linarith
  · have hle : |((PMF.pure z).toOuterMeasure {z}).toReal - (ν.toOuterMeasure {z}).toReal| ≤
        ⨆ T : Set (List Bool),
          |((PMF.pure z).toOuterMeasure T).toReal - (ν.toOuterMeasure T).toReal| :=
      le_ciSup hbdd {z}
    have hval : |((PMF.pure z).toOuterMeasure {z}).toReal - (ν.toOuterMeasure {z}).toReal| =
        1 - (ν z).toReal := by
      rw [pmf_pure_outer_of_mem (Set.mem_singleton z), ENNReal.toReal_one,
        pmf_outer_singleton]
      have h1 : (ν z).toReal ≤ 1 := by
        rw [← pmf_outer_singleton]; exact pmf_outer_toReal_le_one ν {z}
      rw [abs_of_nonneg (by linarith)]
    linarith

/-! ### Deterministic Exponential-Time Search for a Hard String -/

private lemma lsbValue_lt_two_pow (y : List Bool) : BitString.lsbValue y < 2 ^ y.length := by
  induction y with
  | nil => simp [BitString.lsbValue]
  | cons b ys ih =>
    simp only [BitString.lsbValue, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private lemma take_encNat_add_two_pow_eq_lowBits {m i : ℕ} (hi : i ≤ 2 ^ m) :
    (encNat (i + 2 ^ m)).take m = BitString.lowBits m i := by
  rcases lt_or_eq_of_le hi with hlt | rfl
  · change (i + 2 ^ m).bits.take m = BitString.lowBits m i
    rw [bits_add_two_pow hlt, List.take_append_of_le_length (by rw [BitString.length_lowBits]),
      List.take_of_length_le (by rw [BitString.length_lowBits])]
  · change (2 ^ m + 2 ^ m).bits.take m = BitString.lowBits m (2 ^ m)
    have hsum : 2 ^ m + 2 ^ m = 0 + 2 ^ (m + 1) := by rw [pow_succ]; ring
    rw [hsum, bits_add_two_pow (Nat.two_pow_pos _), BitString.lowBits_two_pow,
      List.take_append_of_le_length (by rw [BitString.length_lowBits]; omega)]
    refine List.ext_getElem (by simp [BitString.length_lowBits]) fun j hj _ => ?_
    simp only [List.length_take, BitString.length_lowBits,
      Nat.min_eq_left (by omega : m ≤ m + 1)] at hj
    simp only [List.getElem_take, BitString.lowBits_eq_ofFn, List.getElem_ofFn]

/-- Least index `i < 2^m` with `lowBits m i ∉ A`, or `2^m` if none exists. -/
private noncomputable def findHardIdx (A : Set (List Bool)) (m : ℕ) : ℕ := by
  classical
  exact if h : ∃ i < 2 ^ m, BitString.lowBits m i ∉ A then Nat.find h else 2 ^ m

/-- Lexicographically first length-`m` string outside `A` (or `0^m` if none exists). -/
private noncomputable def findHard (A : Set (List Bool)) (m : ℕ) : List Bool :=
  BitString.lowBits m (findHardIdx A m)

private lemma length_findHard (A : Set (List Bool)) (m : ℕ) : (findHard A m).length = m :=
  BitString.length_lowBits m _

private lemma findHardIdx_le (A : Set (List Bool)) (m : ℕ) : findHardIdx A m ≤ 2 ^ m := by
  classical
  unfold findHardIdx
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

private lemma findHard_not_mem {A : Set (List Bool)} {m : ℕ}
    (hex : ∃ y : List Bool, y.length = m ∧ y ∉ A) :
    findHard A m ∉ A := by
  classical
  obtain ⟨y, hylen, hyA⟩ := hex
  have hex_i : ∃ i < 2 ^ m, BitString.lowBits m i ∉ A := by
    refine ⟨BitString.lsbValue y, ?_, ?_⟩
    · rw [← hylen]; exact lsbValue_lt_two_pow y
    · rw [← hylen, BitString.lowBits_lsbValue]; exact hyA
  unfold findHard findHardIdx
  rw [dite_eq_left hex_i]
  exact (Nat.find_spec hex_i).2

private theorem poly_bounded_exists_le_th {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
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

private lemma poly_le_const_two_pow (d : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, (m + 1) ^ d ≤ K * 2 ^ m := by
  refine ⟨2 * (2 * d) ^ d + 1, by omega, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    simp only [pow_zero]; omega
  · have hdiv : m + 1 ≤ d * ((m + 1) / d) + d := by
      have := Nat.div_add_mod (m + 1) d
      have := Nat.mod_lt (m + 1) hd
      omega
    have hlt : (m + 1) / d < 2 ^ ((m + 1) / d) := Nat.lt_two_pow_self
    have h1le : 1 ≤ 2 ^ ((m + 1) / d) := Nat.one_le_two_pow
    have hle : m + 1 ≤ (2 * d) * 2 ^ ((m + 1) / d) := by
      have := Nat.mul_le_mul_left d hlt.le
      have := Nat.le_mul_of_pos_right d h1le
      have : d * 2 ^ ((m + 1) / d) + d * 2 ^ ((m + 1) / d) =
          (2 * d) * 2 ^ ((m + 1) / d) := by ring
      omega
    have hpow : ((m + 1) / d) * d ≤ m + 1 := Nat.div_mul_le_self (m + 1) d
    calc (m + 1) ^ d ≤ ((2 * d) * 2 ^ ((m + 1) / d)) ^ d := Nat.pow_le_pow_left hle d
      _ = (2 * d) ^ d * 2 ^ (((m + 1) / d) * d) := by rw [mul_pow, ← pow_mul]
      _ ≤ (2 * d) ^ d * 2 ^ (m + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hpow)
      _ = (2 * (2 * d) ^ d) * 2 ^ m := by rw [pow_succ]; ring
      _ ≤ (2 * (2 * d) ^ d + 1) * 2 ^ m := Nat.mul_le_mul_right _ (by omega)

/-- Exhaustive search `findHard A m` runs deterministically in time and space `O(2^{(c_E + 2) m})`
whenever `A ∈ DTIME encBits (fun m => 2 ^ (c_E * m))`. -/
private theorem computableInO_findHard {A : Set (List Bool)} {c_E : ℕ}
    (hA : A ∈ DTIME encBits fun m => 2 ^ (c_E * m)) :
    ComputableInO (findHard A) encUnary encBits
      (fun m => 2 ^ ((c_E + 2) * m)) (fun m => 2 ^ ((c_E + 2) * m)) := by
  have hIndO := computableInO_indicator_of_mem_DTIME hA
  obtain ⟨c_g, hcomp_g, _⟩ := hIndO
  obtain ⟨ct_g, k_g, S_g, hfin_g, tm_g, htm_g⟩ := hcomp_g.exists_computableTidilyInTimeAndSpace
  have : Finite S_g := hfin_g
  -- Build polynomial-time helper TMs for the search loop over `encPair encUnary encNat`.
  let encSt := encPair encUnary encNat
  have hinit_poly : ComputableInPolyTime (fun m : ℕ => (m, (0 : ℕ))) encUnary encSt :=
    ComputableInPolyTime.id'.prod (ComputableInPolyTime.const (encOut := encNat) 0)
  have hcond1_poly : ComputableInPolyTime
      (fun p : ℕ × ℕ => if decide (p.2 < 2 ^ p.1) then [true] else ([] : List Bool))
      encSt encBits :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd encUnary encNat)
        (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const (encOut := encNat) 2)
          (ComputableInPolyTime.fst encUnary encNat)))
      (ComputableInPolyTime.const [true]) (ComputableInPolyTime.const [])
  have hword_poly : ComputableInPolyTime
      (fun p : ℕ × ℕ => (encNat (p.2 + 2 ^ p.1)).take p.1) encSt encBits := by
    have hm := ComputableInPolyTime.fst encUnary encNat
    have hi := ComputableInPolyTime.snd encUnary encNat
    have h2m := ComputableInPolyTime.binary_pow'
      (ComputableInPolyTime.const (encOut := encNat) 2) hm
    have hsum := ComputableInPolyTime.binary_add' hi h2m
    exact ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.encoding_comp hsum) hm
  have hisTrue_poly : ComputableInPolyTime
      (fun b : Bool => if b then [true] else ([] : List Bool)) encBool encBits :=
    ComputableInPolyTime.ite' ComputableInPolyTime.id'
      (ComputableInPolyTime.const [true]) (ComputableInPolyTime.const [])
  have hempty_poly : ComputableInPolyTime (fun _ : ℕ × ℕ => ([] : List Bool)) encSt encBits :=
    ComputableInPolyTime.const []
  have hinc_poly : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1, p.2 + 1)) encSt encSt :=
    (ComputableInPolyTime.fst encUnary encNat).prod
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd encUnary encNat)
        (ComputableInPolyTime.const (encOut := encNat) 1))
  -- Extract tidy TMs and polynomial bounds for all 6 helper steps.
  obtain ⟨ti, si, hti_p, hsi_p, hcomp_i⟩ := hinit_poly
  obtain ⟨ci, ki, Si, hfini, tm_init, htm_init⟩ := hcomp_i.exists_computableTidilyInTimeAndSpace
  obtain ⟨tc1, sc1, htc1_p, hsc1_p, hcomp_c1⟩ := hcond1_poly
  obtain ⟨cc1, kc1, Sc1, hfinc1, tm_c1, htm_c1⟩ := hcomp_c1.exists_computableTidilyInTimeAndSpace
  obtain ⟨tw, sw, htw_p, hsw_p, hcomp_w⟩ := hword_poly
  obtain ⟨cw, kw, Sw, hfinw, tm_w, htm_w⟩ := hcomp_w.exists_computableTidilyInTimeAndSpace
  obtain ⟨tt, st, htt_p, hst_p, hcomp_t⟩ := hisTrue_poly
  obtain ⟨ct, kt, St, hfint, tm_t, htm_t⟩ := hcomp_t.exists_computableTidilyInTimeAndSpace
  obtain ⟨te, se, hte_p, hse_p, hcomp_e⟩ := hempty_poly
  obtain ⟨ce, ke, Se, hfine, tm_e, htm_e⟩ := hcomp_e.exists_computableTidilyInTimeAndSpace
  obtain ⟨tn, sn, htn_p, hsn_p, hcomp_n⟩ := hinc_poly
  obtain ⟨cn, kn, Sn, hfinn, tm_n, htm_n⟩ := hcomp_n.exists_computableTidilyInTimeAndSpace
  have : Finite Si := hfini
  have : Finite Sc1 := hfinc1
  have : Finite Sw := hfinw
  have : Finite St := hfint
  have : Finite Se := hfine
  have : Finite Sn := hfinn
  -- Uniform polynomial bound `A_p * (L + 1) ^ D_p` for all 6 helper TMs.
  obtain ⟨ai1, di1, hai1⟩ := poly_bounded_exists_le_th hti_p
  obtain ⟨bi1, ei1, hbi1⟩ := poly_bounded_exists_le_th hsi_p
  obtain ⟨ac1, dc1, hac1⟩ := poly_bounded_exists_le_th htc1_p
  obtain ⟨bc1, ec1, hbc1⟩ := poly_bounded_exists_le_th hsc1_p
  obtain ⟨aw1, dw1, haw1⟩ := poly_bounded_exists_le_th htw_p
  obtain ⟨bw1, ew1, hbw1⟩ := poly_bounded_exists_le_th hsw_p
  obtain ⟨at1, dt1, hat1⟩ := poly_bounded_exists_le_th htt_p
  obtain ⟨bt1, et1, hbt1⟩ := poly_bounded_exists_le_th hst_p
  obtain ⟨ae1, de1, hae1⟩ := poly_bounded_exists_le_th hte_p
  obtain ⟨be1, ee1, hbe1⟩ := poly_bounded_exists_le_th hse_p
  obtain ⟨an1, dn1, han1⟩ := poly_bounded_exists_le_th htn_p
  obtain ⟨bn1, en1, hbn1⟩ := poly_bounded_exists_le_th hsn_p
  let D_p := 1 + di1 + ei1 + dc1 + ec1 + dw1 + ew1 + dt1 + et1 + de1 + ee1 + dn1 + en1
  obtain ⟨K_exp, _, hK_exp⟩ := poly_le_const_two_pow D_p
  let B_h := (2 * ai1 + 3 * bi1 + ci * (bi1 + 1) + ci) +
    (2 * ac1 + 3 * bc1 + cc1 * (bc1 + 1) + cc1) +
    (2 * aw1 + 3 * bw1 + cw * (bw1 + 1) + cw) +
    (2 * at1 + 3 * bt1 + ct * (bt1 + 1) + ct) +
    (2 * ae1 + 3 * be1 + ce * (be1 + 1) + ce) +
    (2 * an1 + 3 * bn1 + cn * (bn1 + 1) + cn) + 10
  let K_h := B_h * 4 ^ D_p * K_exp + 10
  have hpoly_bound : ∀ {a b d e m L : ℕ} (c : ℕ) {f g : ℕ → ℕ},
      d ≤ D_p → e ≤ D_p → L ≤ 4 * m + 3 →
      (∀ n, f n ≤ a * (n + 1) ^ d) → (∀ n, g n ≤ b * (n + 1) ^ e) →
      2 * a + 3 * b + c * (b + 1) + c + 10 ≤ B_h →
      2 * f L + 3 * g L + c ≤ K_h * 2 ^ m ∧ c * (g L + 1) ≤ K_h * 2 ^ m := by
    intro a b d e m L c f g hd he hL hf hg hBh
    have hL1 : L + 1 ≤ 4 * (m + 1) := by omega
    have hpow4 : (L + 1) ^ D_p ≤ 4 ^ D_p * K_exp * 2 ^ m := by
      calc (L + 1) ^ D_p ≤ (4 * (m + 1)) ^ D_p := Nat.pow_le_pow_left hL1 D_p
        _ = 4 ^ D_p * (m + 1) ^ D_p := mul_pow _ _ _
        _ ≤ 4 ^ D_p * (K_exp * 2 ^ m) := Nat.mul_le_mul_left _ (hK_exp m)
        _ = 4 ^ D_p * K_exp * 2 ^ m := by ring
    have hfL : f L ≤ a * (4 ^ D_p * K_exp * 2 ^ m) := by
      calc f L ≤ a * (L + 1) ^ d := hf L
        _ ≤ a * (L + 1) ^ D_p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)
        _ ≤ a * (4 ^ D_p * K_exp * 2 ^ m) := Nat.mul_le_mul_left _ hpow4
    have hgL : g L ≤ b * (4 ^ D_p * K_exp * 2 ^ m) := by
      calc g L ≤ b * (L + 1) ^ e := hg L
        _ ≤ b * (L + 1) ^ D_p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)
        _ ≤ b * (4 ^ D_p * K_exp * 2 ^ m) := Nat.mul_le_mul_left _ hpow4
    have h1pow : 1 ≤ 4 ^ D_p * K_exp * 2 ^ m :=
      Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (by omega)) Nat.one_le_two_pow
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hKh : K_h * 2 ^ m = B_h * (4 ^ D_p * K_exp * 2 ^ m) + 10 * 2 ^ m := by
      dsimp only [K_h]; ring
    have hsum1 : (2 * a + 3 * b + c) * (4 ^ D_p * K_exp * 2 ^ m) ≤
        B_h * (4 ^ D_p * K_exp * 2 ^ m) := Nat.mul_le_mul_right _ (by omega)
    have hsum2 : c * (b + 1) * (4 ^ D_p * K_exp * 2 ^ m) ≤
        B_h * (4 ^ D_p * K_exp * 2 ^ m) := Nat.mul_le_mul_right _ (by omega)
    constructor
    · have : c ≤ c * (4 ^ D_p * K_exp * 2 ^ m) := Nat.le_mul_of_pos_right _ h1pow
      have hlin : (2 * a + 3 * b + c) * (4 ^ D_p * K_exp * 2 ^ m) =
          2 * (a * (4 ^ D_p * K_exp * 2 ^ m)) + 3 * (b * (4 ^ D_p * K_exp * 2 ^ m)) +
          c * (4 ^ D_p * K_exp * 2 ^ m) := by ring
      omega
    · have hlin : c * (g L + 1) ≤ c * ((b + 1) * (4 ^ D_p * K_exp * 2 ^ m)) :=
        Nat.mul_le_mul_left c (by rw [add_mul, one_mul]; omega)
      have hlin2 : c * ((b + 1) * (4 ^ D_p * K_exp * 2 ^ m)) =
          c * (b + 1) * (4 ^ D_p * K_exp * 2 ^ m) := by ring
      omega
  -- Compose the single-round loop TM `tm_step` and full search TM `tm_all`.
  let tm_eval := tm_t.comp (tm_g.comp tm_w true) true
  let tm_test := iteTM tm_c1 tm_eval tm_e
  let tm_step := iteTM tm_test tm_n tm_e
  let tm_all := tm_w.comp ((tm_step.iterateWhile true).comp tm_init true) true
  have : Finite (((((Sw ⊕ RewindWorkState) ⊕ (MarkWorkState ⊕ S_g ⊕ MarkWorkState) ⊕
      Unit ⊕ RewindWorkState) ⊕ RewindWorkState) ⊕
      (MarkWorkState ⊕ St ⊕ MarkWorkState) ⊕ Unit ⊕ RewindWorkState) ⊕ Se) := inferInstance
  have : Finite (Option (((((Sw ⊕ RewindWorkState) ⊕ (MarkWorkState ⊕ S_g ⊕ MarkWorkState) ⊕
      Unit ⊕ RewindWorkState) ⊕ RewindWorkState) ⊕
      (MarkWorkState ⊕ St ⊕ MarkWorkState) ⊕ Unit ⊕ RewindWorkState) ⊕ Se)) :=
    Option.finite_iff.mpr inferInstance
  have : Finite (Option (Sn ⊕ Se)) := Option.finite_iff.mpr inferInstance
  have hfin_all : Finite _ :=
    (inferInstance : Finite ((((Si ⊕ RewindWorkState) ⊕
      (MarkWorkState ⊕
        IterateWhileState
          ((((Sc1 ⊕ RewindWorkState) ⊕
            Option (((((Sw ⊕ RewindWorkState) ⊕ (MarkWorkState ⊕ S_g ⊕ MarkWorkState) ⊕
              Unit ⊕ RewindWorkState) ⊕ RewindWorkState) ⊕
              (MarkWorkState ⊕ St ⊕ MarkWorkState) ⊕ Unit ⊕ RewindWorkState) ⊕ Se) ⊕
            Unit ⊕ RewindWorkState) ⊕ RewindWorkState) ⊕
          Option (Sn ⊕ Se) ⊕ Unit ⊕ RewindWorkState) ⊕ MarkWorkState) ⊕
      Unit ⊕ RewindWorkState) ⊕ RewindWorkState) ⊕
      (MarkWorkState ⊕ Sw ⊕ MarkWorkState) ⊕ Unit ⊕ RewindWorkState))
  let K_g := 10 * c_g + 2 * ct_g * (c_g + 1) + ct_g + 20
  let K_k := 30 * (kc1 + k_g + kw + kt + ke + kn + ki + 50)
  let K_step := 20 * K_h + 10 * K_g + K_k + 200
  let K_loop := 4 * (K_step + 200) * (kc1 + kw + k_g + kt + ke + kn + 50) + 500
  let K_all := 10 * K_loop + 20 * K_h + 100 * (kw + ki + kc1 + k_g + kt + ke + kn + 50) + 1000
  refine ⟨K_all, ⟨_, _, hfin_all, tm_all, fun m => ?_⟩, fun m => ?_⟩
  · -- Verify `tm_all` computes `findHard A m` tidily in `O(2 ^ ((c_E + 2) * m))` time and space.
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hm_le_2m : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    have h2ce : 2 ^ m ≤ 2 ^ ((c_E + 1) * m) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left m (by omega))
    have h2cem : 2 ^ (c_E * m) ≤ 2 ^ ((c_E + 1) * m) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m (Nat.le_succ c_E))
    have hlen_st : ∀ j ≤ 2 ^ m, (encSt (m, j)).length ≤ 4 * m + 3 := by
      intro j hj
      rw [length_encPair, encUnary_apply, List.length_replicate]
      dsimp only
      have hlt : j < 2 ^ (m + 1) := by rw [pow_succ]; omega
      have hjlen := length_encNat_le_of_lt_two_pow hlt
      omega
    have hstep_one : ∀ j ≤ findHardIdx A m,
        tm_step.ComputesTidilyInTimeAndSpace (encSt (m, j))
          (if j < findHardIdx A m then encSt (m, j + 1) else [])
          (K_step * 2 ^ ((c_E + 1) * m)) (K_step * 2 ^ ((c_E + 1) * m)) := by
      intro j hj
      have hj_le2m : j ≤ 2 ^ m := hj.trans (findHardIdx_le A m)
      have hL : (encSt (m, j)).length ≤ 4 * m + 3 := hlen_st j hj_le2m
      have hc1_bd := hpoly_bound cc1 (by dsimp only [D_p]; omega) (by dsimp only [D_p]; omega)
        hL hac1 hbc1 (by dsimp only [B_h]; omega)
      have hw_bd := hpoly_bound cw (by dsimp only [D_p]; omega) (by dsimp only [D_p]; omega)
        hL haw1 hbw1 (by dsimp only [B_h]; omega)
      have he_bd := hpoly_bound ce (by dsimp only [D_p]; omega) (by dsimp only [D_p]; omega)
        hL hae1 hbe1 (by dsimp only [B_h]; omega)
      have hn_bd := hpoly_bound cn (by dsimp only [D_p]; omega) (by dsimp only [D_p]; omega)
        hL han1 hbn1 (by dsimp only [B_h]; omega)
      have ht_bd := hpoly_bound ct (by dsimp only [D_p]; omega) (by dsimp only [D_p]; omega)
        (show (encBool (indicator A (BitString.lowBits m j))).length ≤ 4 * m + 3 by
          cases indicator A (BitString.lowBits m j) <;> simp [encBool_apply])
        hat1 hbt1 (by dsimp only [B_h]; omega)
      have hc1_tidy := (htm_c1 (m, j)).mono hc1_bd.1 hc1_bd.2
      rw [encBits_apply] at hc1_tidy
      dsimp only at hc1_tidy
      have hw_tidy := (htm_w (m, j)).mono hw_bd.1 hw_bd.2
      rw [encBits_apply] at hw_tidy
      dsimp only at hw_tidy
      rw [take_encNat_add_two_pow_eq_lowBits hj_le2m] at hw_tidy
      have hg_tidy : tm_g.ComputesTidilyInTimeAndSpace (BitString.lowBits m j)
          (encBool (indicator A (BitString.lowBits m j)))
          (K_g * 2 ^ (c_E * m)) (K_g * 2 ^ (c_E * m)) := by
        have hbase := htm_g (BitString.lowBits m j)
        simp only [encBits_apply, BitString.length_lowBits] at hbase
        have h1 : 1 ≤ 2 ^ (c_E * m) := Nat.one_le_two_pow
        have ht1 : 2 * (c_g * (2 ^ (c_E * m) + 1)) + 3 * (c_g * (2 ^ (c_E * m) + 1)) + ct_g ≤
            K_g * 2 ^ (c_E * m) := by
          have hcg : c_g ≤ c_g * 2 ^ (c_E * m) := Nat.le_mul_of_pos_right _ h1
          have hct : ct_g ≤ ct_g * 2 ^ (c_E * m) := Nat.le_mul_of_pos_right _ h1
          have hL : 2 * (c_g * (2 ^ (c_E * m) + 1)) + 3 * (c_g * (2 ^ (c_E * m) + 1)) + ct_g =
              5 * (c_g * 2 ^ (c_E * m)) + 5 * c_g + ct_g := by ring
          have hR : K_g * 2 ^ (c_E * m) =
              10 * (c_g * 2 ^ (c_E * m)) + 2 * ct_g * (c_g + 1) * 2 ^ (c_E * m) +
              ct_g * 2 ^ (c_E * m) + 20 * 2 ^ (c_E * m) := by dsimp only [K_g]; ring
          omega
        have hs1 : ct_g * (c_g * (2 ^ (c_E * m) + 1) + 1) ≤ K_g * 2 ^ (c_E * m) := by
          have hcg : c_g ≤ c_g * 2 ^ (c_E * m) := Nat.le_mul_of_pos_right _ h1
          have hinner : c_g * (2 ^ (c_E * m) + 1) + 1 ≤ 2 * (c_g + 1) * 2 ^ (c_E * m) := by
            have hL : c_g * (2 ^ (c_E * m) + 1) + 1 = c_g * 2 ^ (c_E * m) + c_g + 1 := by ring
            have hR : 2 * (c_g + 1) * 2 ^ (c_E * m) =
                2 * (c_g * 2 ^ (c_E * m)) + 2 * 2 ^ (c_E * m) := by ring
            omega
          have hm1 := Nat.mul_le_mul_left ct_g hinner
          have hR1 : ct_g * (2 * (c_g + 1) * 2 ^ (c_E * m)) =
              2 * ct_g * (c_g + 1) * 2 ^ (c_E * m) := by ring
          have hR2 : K_g * 2 ^ (c_E * m) =
              10 * c_g * 2 ^ (c_E * m) + 2 * ct_g * (c_g + 1) * 2 ^ (c_E * m) +
              ct_g * 2 ^ (c_E * m) + 20 * 2 ^ (c_E * m) := by dsimp only [K_g]; ring
          omega
        exact hbase.mono ht1 hs1
      have ht_tidy := (htm_t (indicator A (BitString.lowBits m j))).mono ht_bd.1 ht_bd.2
      have heval_tidy := (hw_tidy.comp hg_tidy true).comp ht_tidy true
      have he_tidy := (htm_e (m, j)).mono he_bd.1 he_bd.2
      have hn_tidy := (htm_n (m, j)).mono hn_bd.1 hn_bd.2
      -- Evaluate `tm_test`: outputs `[true]` iff `j < findHardIdx A m`, else `[]`.
      have hcond_iff : j < findHardIdx A m ↔
          j < 2 ^ m ∧ indicator A (BitString.lowBits m j) = true := by
        classical
        unfold findHardIdx
        split_ifs with hex
        · constructor
          · intro hlt
            refine ⟨lt_of_lt_of_le hlt (Nat.find_spec hex).1.le, ?_⟩
            have hmem : BitString.lowBits m j ∈ A := by
              by_contra hnot
              exact Nat.find_min hex hlt ⟨lt_of_lt_of_le hlt (Nat.find_spec hex).1.le, hnot⟩
            exact indicator_eq_true_iff.mpr hmem
          · rintro ⟨hlt2m, hind⟩
            have hmem : BitString.lowBits m j ∈ A := indicator_eq_true_iff.mp hind
            have hne : j ≠ Nat.find hex := fun heq => (Nat.find_spec hex).2 (heq ▸ hmem)
            have hj_find : j ≤ Nat.find hex := by simpa [findHardIdx, hex] using hj
            omega
        · push Not at hex
          constructor
          · intro hlt
            exact ⟨hlt, indicator_eq_true_iff.mpr (hex j hlt)⟩
          · exact And.left
      have htest_out :
          tm_test.ComputesTidilyInTimeAndSpace (encSt (m, j))
            (if j < findHardIdx A m then [true] else [])
            (K_h * 2 ^ m + ((K_h * 2 ^ m + K_g * 2 ^ (c_E * m) + 4 * m + 9) +
              K_h * 2 ^ m + 4 * 1 + 9) + 4 * 1 + 6)
            (K_h * 2 ^ m + ((K_h * 2 ^ m + K_g * 2 ^ (c_E * m) + 5 * m +
              (6 * max kw k_g + 20)) + K_h * 2 ^ m + 5 * 1 +
              (6 * max (max kw k_g + 2) kt + 20)) + 3 * 1 +
              5 * max kc1 (max (max (max kw k_g + 2) kt + 2) ke) + 10) := by
        have hite := hc1_tidy.ite
          (y := if j < findHardIdx A m then [true] else [])
          (t₁ := (K_h * 2 ^ m + K_g * 2 ^ (c_E * m) + 4 * m + 9) + K_h * 2 ^ m + 4 * 1 + 9)
          (s₁ := (K_h * 2 ^ m + K_g * 2 ^ (c_E * m) + 5 * m + (6 * max kw k_g + 20)) +
            K_h * 2 ^ m + 5 * 1 + (6 * max (max kw k_g + 2) kt + 20))
          (t₂ := K_h * 2 ^ m) (s₂ := K_h * 2 ^ m)
          (fun hne => by
            have hjlt : j < 2 ^ m := by
              by_contra hge
              simp [hge] at hne
            have hout_eq : (if indicator A (BitString.lowBits m j) then [true] else []) =
                (if j < findHardIdx A m then [true] else []) := by
              by_cases hA_j : indicator A (BitString.lowBits m j) = true
              · rw [ite_eq_left hA_j, ite_eq_left (hcond_iff.mpr ⟨hjlt, hA_j⟩)]
              · have hnot : ¬ j < findHardIdx A m := fun h => hA_j (hcond_iff.mp h).2
                rw [ite_eq_right hA_j, ite_eq_right hnot]
            rw [← hout_eq]
            refine heval_tidy.mono ?_ ?_
            · simp only [BitString.length_lowBits]
              have hb : (encBool (indicator A (BitString.lowBits m j))).length = 1 := by
                cases indicator A (BitString.lowBits m j) <;> rfl
              rw [hb]
            · simp only [BitString.length_lowBits]
              have hb : (encBool (indicator A (BitString.lowBits m j))).length = 1 := by
                cases indicator A (BitString.lowBits m j) <;> rfl
              rw [hb])
          (fun hnil => by
            have hge : ¬ j < 2 ^ m := by
              intro hlt; simp [hlt] at hnil
            have hnot : ¬ j < findHardIdx A m := fun h => hge (hcond_iff.mp h).1
            rw [ite_eq_right hnot]
            exact he_tidy)
        refine hite.mono ?_ ?_
        · split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
        · split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
      have hstep_raw := htest_out.ite
        (y := if j < findHardIdx A m then encSt (m, j + 1) else [])
        (t₁ := K_h * 2 ^ m) (s₁ := K_h * 2 ^ m)
        (t₂ := K_h * 2 ^ m) (s₂ := K_h * 2 ^ m)
        (fun hne => by
          have hlt : j < findHardIdx A m := by by_contra h; simp [h] at hne
          rw [ite_eq_left hlt]; exact hn_tidy)
        (fun hnil => by
          have hnot : ¬ j < findHardIdx A m := by intro h; simp [h] at hnil
          rw [ite_eq_right hnot]; exact he_tidy)
      refine hstep_raw.mono ?_ ?_
      · have h1 : 1 ≤ 2 ^ ((c_E + 1) * m) := Nat.one_le_two_pow
        have hKh_le : K_h * 2 ^ m ≤ K_h * 2 ^ ((c_E + 1) * m) := Nat.mul_le_mul_left _ h2ce
        have hKg_le : K_g * 2 ^ (c_E * m) ≤ K_g * 2 ^ ((c_E + 1) * m) := Nat.mul_le_mul_left _ h2cem
        have hm_le : m ≤ 2 ^ ((c_E + 1) * m) := hm_le_2m.trans h2ce
        have hKs : K_step * 2 ^ ((c_E + 1) * m) =
            20 * (K_h * 2 ^ ((c_E + 1) * m)) + 10 * (K_g * 2 ^ ((c_E + 1) * m)) +
            K_k * 2 ^ ((c_E + 1) * m) + 200 * 2 ^ ((c_E + 1) * m) := by dsimp only [K_step]; ring
        split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
      · have h1 : 1 ≤ 2 ^ ((c_E + 1) * m) := Nat.one_le_two_pow
        have hKh_le : K_h * 2 ^ m ≤ K_h * 2 ^ ((c_E + 1) * m) := Nat.mul_le_mul_left _ h2ce
        have hKg_le : K_g * 2 ^ (c_E * m) ≤ K_g * 2 ^ ((c_E + 1) * m) := Nat.mul_le_mul_left _ h2cem
        have hm_le : m ≤ 2 ^ ((c_E + 1) * m) := hm_le_2m.trans h2ce
        have hKk_ge : (6 * max kw k_g + 20) + (6 * max (max kw k_g + 2) kt + 20) +
            5 * max kc1 (max (max (max kw k_g + 2) kt + 2) ke) +
            5 * max (max kc1 (max (max (max kw k_g + 2) kt + 2) ke) + 1) (max kn ke) ≤ K_k := by
          have hm1 : max kw k_g ≤ kw + k_g := max_le (by omega) (by omega)
          have hm2 : max (max kw k_g + 2) kt ≤ kw + k_g + kt + 2 :=
            max_le (by omega) (by omega)
          have hm3 : max (max (max kw k_g + 2) kt + 2) ke ≤ kw + k_g + kt + ke + 4 :=
            max_le (by omega) (by omega)
          have hm4 : max kc1 (max (max (max kw k_g + 2) kt + 2) ke) ≤
              kc1 + kw + k_g + kt + ke + 4 := max_le (by omega) (by omega)
          have hm5 : max kn ke ≤ kn + ke := max_le (by omega) (by omega)
          have hm6 : max (max kc1 (max (max (max kw k_g + 2) kt + 2) ke) + 1) (max kn ke) ≤
              kc1 + kw + k_g + kt + ke + kn + 5 := max_le (by omega) (by omega)
          dsimp only [K_k]; omega
        have hKk_le : K_k ≤ K_k * 2 ^ ((c_E + 1) * m) := Nat.le_mul_of_pos_right _ h1
        have hKs : K_step * 2 ^ ((c_E + 1) * m) =
            20 * (K_h * 2 ^ ((c_E + 1) * m)) + 10 * (K_g * 2 ^ ((c_E + 1) * m)) +
            K_k * 2 ^ ((c_E + 1) * m) + 200 * 2 ^ ((c_E + 1) * m) := by dsimp only [K_step]; ring
        split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
    -- Run `iterateWhile` for `r = findHardIdx A m ≤ 2^m` rounds.
    set r := findHardIdx A m
    let wseq : ℕ → List Bool := fun j => if j ≤ r then encSt (m, j) else []
    have hloop := computesTidily_iterateWhile (tm := tm_step) (w := wseq) (r := r)
      (t := K_step * 2 ^ ((c_E + 1) * m)) (s := K_step * 2 ^ ((c_E + 1) * m)) (l := 4 * m + 3)
      (fun j hj => by
        have h1 := hstep_one j hj
        have hwj : wseq j = encSt (m, j) := ite_eq_left hj
        have hwj1 : wseq (j + 1) = if j < r then encSt (m, j + 1) else [] := by
          dsimp only [wseq]
          by_cases hlt : j < r
          · rw [ite_eq_left (by omega : j + 1 ≤ r), ite_eq_left hlt]
          · rw [ite_eq_right (by omega : ¬ j + 1 ≤ r), ite_eq_right hlt]
        rwa [hwj, hwj1])
      (fun j hj => by
        rw [show wseq j = encSt (m, j) from ite_eq_left hj]
        exact hlen_st j (hj.trans (findHardIdx_le A m)))
      (fun j hj => by
        rw [show wseq (j + 1) = encSt (m, j + 1) from ite_eq_left (by omega)]
        intro hnil
        have hlen := congrArg List.length hnil
        rw [length_encPair] at hlen
        simp at hlen)
      (ite_eq_right (by omega : ¬ r + 1 ≤ r))
      true
    rw [show wseq 0 = encSt (m, 0) from ite_eq_left (Nat.zero_le r),
      show wseq r = encSt (m, r) from ite_eq_left le_rfl] at hloop
    -- Precompose with `tm_init` and postcompose with `tm_w`.
    have hi_bd := hpoly_bound ci (by dsimp only [D_p]; omega) (by dsimp only [D_p]; omega)
      (show (encUnary m).length ≤ 4 * m + 3 by simp; omega)
      hai1 hbi1 (by dsimp only [B_h]; omega)
    have hinit_tidy := (htm_init m).mono hi_bd.1 hi_bd.2
    dsimp only at hinit_tidy
    have hwf_bd := hpoly_bound cw (by dsimp only [D_p]; omega) (by dsimp only [D_p]; omega)
      (hlen_st r (findHardIdx_le A m))
      haw1 hbw1 (by dsimp only [B_h]; omega)
    have hwf_tidy := (htm_w (m, r)).mono hwf_bd.1 hwf_bd.2
    have hr_le2m : r ≤ 2 ^ m := findHardIdx_le A m
    rw [encBits_apply] at hwf_tidy
    dsimp only at hwf_tidy
    rw [take_encNat_add_two_pow_eq_lowBits hr_le2m] at hwf_tidy
    have hall_tidy := (hinit_tidy.comp hloop true).comp hwf_tidy true
    refine (hall_tidy.mono ?_ ?_).computesInTimeAndSpace
    · dsimp only
      have hr_le : r + 1 ≤ 2 * 2 ^ m := by have := findHardIdx_le A m; omega
      have hmul_pow : 2 * 2 ^ m * 2 ^ ((c_E + 1) * m) = 2 * 2 ^ ((c_E + 2) * m) := by
        rw [mul_assoc, ← pow_add, show m + (c_E + 1) * m = (c_E + 2) * m by ring]
      have h1 : 1 ≤ 2 ^ ((c_E + 2) * m) := Nat.one_le_two_pow
      have h2m_le : 2 ^ m ≤ 2 ^ ((c_E + 2) * m) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left m (by omega))
      have h2ce1 : 2 ^ ((c_E + 1) * m) ≤ 2 ^ ((c_E + 2) * m) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m (by omega))
      have hlen0 := hlen_st 0 (Nat.zero_le _)
      have hlenr := hlen_st r (findHardIdx_le A m)
      have hloop_t : (r + 1) * (K_step * 2 ^ ((c_E + 1) * m) + 10 * (4 * m + 3) + 24) ≤
          2 * (K_step + 200) * 2 ^ ((c_E + 2) * m) := by
        have hinner : K_step * 2 ^ ((c_E + 1) * m) + 10 * (4 * m + 3) + 24 ≤
            (K_step + 200) * 2 ^ ((c_E + 1) * m) := by
          have : 1 ≤ 2 ^ ((c_E + 1) * m) := Nat.one_le_two_pow
          have : m ≤ 2 ^ ((c_E + 1) * m) := hm_le_2m.trans h2ce
          have : (K_step + 200) * 2 ^ ((c_E + 1) * m) =
              K_step * 2 ^ ((c_E + 1) * m) + 200 * 2 ^ ((c_E + 1) * m) := by ring
          omega
        calc (r + 1) * (K_step * 2 ^ ((c_E + 1) * m) + 10 * (4 * m + 3) + 24)
            ≤ (2 * 2 ^ m) * ((K_step + 200) * 2 ^ ((c_E + 1) * m)) := Nat.mul_le_mul hr_le hinner
          _ = (K_step + 200) * (2 * 2 ^ m * 2 ^ ((c_E + 1) * m)) := by ring
          _ = 2 * (K_step + 200) * 2 ^ ((c_E + 2) * m) := by rw [hmul_pow]; ring
      have hKl : 2 * (K_step + 200) ≤ K_loop :=
        (Nat.mul_le_mul_right (K_step + 200) (by decide : 2 ≤ 4)).trans
          ((Nat.le_mul_of_pos_right _ (by omega : 0 < kc1 + kw + k_g + kt + ke + kn + 50)).trans
            (Nat.le_add_right _ _))
      have hKa : 10 * (K_loop * 2 ^ ((c_E + 2) * m)) + 20 * (K_h * 2 ^ ((c_E + 2) * m)) +
          1000 * 2 ^ ((c_E + 2) * m) ≤ K_all * (2 ^ ((c_E + 2) * m) + 1) := by
        have hR : K_all * (2 ^ ((c_E + 2) * m) + 1) =
            10 * (K_loop * 2 ^ ((c_E + 2) * m)) + 20 * (K_h * 2 ^ ((c_E + 2) * m)) +
            100 * (kw + ki + kc1 + k_g + kt + ke + kn + 50) * 2 ^ ((c_E + 2) * m) +
            1000 * 2 ^ ((c_E + 2) * m) + K_all := by dsimp only [K_all]; ring
        omega
      have : 2 * (K_step + 200) * 2 ^ ((c_E + 2) * m) ≤ K_loop * 2 ^ ((c_E + 2) * m) :=
        Nat.mul_le_mul_right _ hKl
      have : K_h * 2 ^ m ≤ K_h * 2 ^ ((c_E + 2) * m) := Nat.mul_le_mul_left _ h2m_le
      have : m ≤ 2 ^ ((c_E + 2) * m) := hm_le_2m.trans h2m_le
      omega
    · dsimp only
      have h1 : 1 ≤ 2 ^ ((c_E + 2) * m) := Nat.one_le_two_pow
      have h2m_le : 2 ^ m ≤ 2 ^ ((c_E + 2) * m) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left m (by omega))
      have h2ce1 : 2 ^ ((c_E + 1) * m) ≤ 2 ^ ((c_E + 2) * m) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m (by omega))
      have hlen0 := hlen_st 0 (Nat.zero_le _)
      have hlenr := hlen_st r (findHardIdx_le A m)
      have hm_le : m ≤ 2 ^ ((c_E + 2) * m) := hm_le_2m.trans h2m_le
      set kstep := max (max kc1 (max (max (max kw k_g + 2) kt + 2) ke) + 1) (max kn ke) + 1
      have hkstep_le : kstep ≤ kc1 + kw + k_g + kt + ke + kn + 20 := by
        have hm1 : max kw k_g ≤ kw + k_g := max_le (by omega) (by omega)
        have hm2 : max (max kw k_g + 2) kt ≤ kw + k_g + kt + 2 := max_le (by omega) (by omega)
        have hm3 : max (max (max kw k_g + 2) kt + 2) ke ≤ kw + k_g + kt + ke + 4 :=
          max_le (by omega) (by omega)
        have hm4 : max kc1 (max (max (max kw k_g + 2) kt + 2) ke) ≤
            kc1 + kw + k_g + kt + ke + 4 := max_le (by omega) (by omega)
        have hm5 : max kn ke ≤ kn + ke := max_le (by omega) (by omega)
        have hm6 : max (max kc1 (max (max (max kw k_g + 2) kt + 2) ke) + 1) (max kn ke) ≤
            kc1 + kw + k_g + kt + ke + kn + 5 := max_le (by omega) (by omega)
        dsimp only [kstep]; omega
      have hloop_s : 2 * (kstep + 3) * (K_step * 2 ^ ((c_E + 1) * m) + 10 * (4 * m + 3) +
          6 * kstep + 44) ≤ K_loop * 2 ^ ((c_E + 2) * m) := by
        have h1' : K_step * 2 ^ ((c_E + 1) * m) + 10 * (4 * m + 3) + 6 * kstep + 44 ≤
            (K_step + 200) * 2 ^ ((c_E + 2) * m) + 6 * kstep := by
          have : K_step * 2 ^ ((c_E + 1) * m) ≤ K_step * 2 ^ ((c_E + 2) * m) :=
            Nat.mul_le_mul_left _ h2ce1
          have : (K_step + 200) * 2 ^ ((c_E + 2) * m) =
              K_step * 2 ^ ((c_E + 2) * m) + 200 * 2 ^ ((c_E + 2) * m) := by ring
          omega
        have hk6 : 6 * kstep ≤ K_step * 2 ^ ((c_E + 2) * m) := by
          have h1a : 6 * kstep ≤ K_k := by dsimp only [K_k]; omega
          have h1b : K_k ≤ K_step := by dsimp only [K_step]; omega
          exact (h1a.trans h1b).trans (Nat.le_mul_of_pos_right _ h1)
        have h2' : K_step * 2 ^ ((c_E + 1) * m) + 10 * (4 * m + 3) + 6 * kstep + 44 ≤
            2 * (K_step + 200) * 2 ^ ((c_E + 2) * m) := by
          have : 2 * (K_step + 200) * 2 ^ ((c_E + 2) * m) =
              (K_step + 200) * 2 ^ ((c_E + 2) * m) + K_step * 2 ^ ((c_E + 2) * m) +
              200 * 2 ^ ((c_E + 2) * m) := by ring
          omega
        calc 2 * (kstep + 3) * (K_step * 2 ^ ((c_E + 1) * m) + 10 * (4 * m + 3) +
              6 * kstep + 44)
            ≤ 2 * (kstep + 3) * (2 * (K_step + 200) * 2 ^ ((c_E + 2) * m)) :=
              Nat.mul_le_mul_left _ h2'
          _ = (4 * (K_step + 200) * (kstep + 3)) * 2 ^ ((c_E + 2) * m) := by ring
          _ ≤ K_loop * 2 ^ ((c_E + 2) * m) := by
              refine Nat.mul_le_mul_right _ ?_
              have hle_k : kstep + 3 ≤ kc1 + kw + k_g + kt + ke + kn + 50 := by omega
              exact (Nat.mul_le_mul_left (4 * (K_step + 200)) hle_k).trans (Nat.le_add_right _ _)
      have hKh_le : K_h * 2 ^ m ≤ K_h * 2 ^ ((c_E + 2) * m) := Nat.mul_le_mul_left _ h2m_le
      have hconst_le : 4 * kstep + 26 + (6 * max ki (kstep + 1 + 2) + 20) +
          (6 * max (max ki (kstep + 1 + 2) + 2) kw + 20) ≤
          100 * (kw + ki + kc1 + k_g + kt + ke + kn + 50) := by omega
      have hconst_le' : 100 * (kw + ki + kc1 + k_g + kt + ke + kn + 50) ≤
          100 * (kw + ki + kc1 + k_g + kt + ke + kn + 50) * 2 ^ ((c_E + 2) * m) :=
        Nat.le_mul_of_pos_right _ h1
      have hKa : 10 * (K_loop * 2 ^ ((c_E + 2) * m)) + 20 * (K_h * 2 ^ ((c_E + 2) * m)) +
          100 * (kw + ki + kc1 + k_g + kt + ke + kn + 50) * 2 ^ ((c_E + 2) * m) +
          1000 * 2 ^ ((c_E + 2) * m) ≤ K_all * (2 ^ ((c_E + 2) * m) + 1) := by
        have hR : K_all * (2 ^ ((c_E + 2) * m) + 1) =
            10 * (K_loop * 2 ^ ((c_E + 2) * m)) + 20 * (K_h * 2 ^ ((c_E + 2) * m)) +
            100 * (kw + ki + kc1 + k_g + kt + ke + kn + 50) * 2 ^ ((c_E + 2) * m) +
            1000 * 2 ^ ((c_E + 2) * m) + K_all := by dsimp only [K_all]; ring
        omega
      omega
  · rw [encBits_apply, length_findHard]
    have h1 : m ≤ 2 ^ ((c_E + 2) * m) :=
      Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left m (by omega)))
    have hK1 : 1 ≤ K_all := by dsimp only [K_all]; omega
    exact le_trans (le_trans h1 (Nat.le_succ _)) (Nat.le_mul_of_pos_left _ hK1)

/-! ### Theorem 4: Strong Time Hierarchy Theorem for Sampling Distributions -/

/-- Statistical-distance hardness step for Theorem 4: if `A_gap` separates `GapRKt` and `z n`
prefixes `findHard A_gap (mFn n)` with `mFn n = min n ((encNat (T n)).length / (c_E + 2))`, then
every randomized sampler `B` running in time `C_B * ⌈T(n)^ζ⌉₊ + C_B` has statistical distance at
least `1 - 1 / T(n)^ζ` from `PMF.pure (z n)` for all sufficiently large `n`. -/
private theorem theorem4_sampling_hardness
    {A_gap : Set (List Bool)} {c_E C_pref C₀ C₁ C₂ M_inv N₀ : ℕ}
    {Enc : ((List Bool × ℕ) × ℕ) × List Bool → ProbComp (List Bool)}
    {T : ℕ → ℕ}
    (hc_E : 1 ≤ c_E) (hC_pref : 1 ≤ C_pref)
    (hYes_sub : GapRKt.yes ⊆ A_gap) (hNo_disj : Disjoint A_gap GapRKt.no)
    (htake : ∀ (z : List Bool) (m : ℕ), m ≤ z.length → rKt (z.take m) ≤ C_pref * (rKt z + 1))
    (hCod : ∀ (A : ℕ → ProbComp (List Bool)) (t : ℕ → ℕ),
      ComputesInTimeOn encUnary encBits t A →
      ∃ code_A : List Bool, ∀ (m : ℕ) (x : List Bool) (δ : ℝ),
        0 < δ → δ ≤ (ProbComp.eval (A m) x).toReal →
        let ℓ := codingProbExp δ
        let B := C₀ * (ℓ + Nat.clog 2 (t m + 1) + Nat.clog 2 (m + 1) + 1) +
          C₁ * code_A.length + C₂
        rKt x ≤ B ∧
          (99 / 100 : ℝ) ≤ ((ProbComp.eval (Enc (((code_A, m), ℓ), x))).toOuterMeasure
            { p : List Bool | ∃ t_dec : ℕ, IsRKtRepr x p t_dec ∧ rKtCost p t_dec ≤ B }).toReal)
    (hM_ge : 20 * (c_E + 2) * gapRKtFactor * C_pref * (C₀ + 1) + 4 ≤ M_inv)
    (hT_bounds : ∀ n ≥ N₀, (n : ℝ) ^ (1 / (1 / (M_inv : ℝ))) ≤ (T n : ℝ) ∧ T n ≤ 2 ^ n)
    (B : ℕ → ProbComp (List Bool)) (C_B : ℕ)
    (hB_time : ComputesInTimeOn encUnary encBits
      (fun n => C_B * ⌈(T n : ℝ) ^ (1 / (M_inv : ℝ))⌉₊ + C_B) B) :
    let mFn : ℕ → ℕ := fun n => min n ((encNat (T n)).length / (c_E + 2))
    let z : ℕ → List Bool := fun n => findHard A_gap (mFn n) ++ List.replicate (n - mFn n) false
    ∃ N₁ : ℕ, ∀ n ≥ N₁,
      1 - 1 / (T n : ℝ) ^ (1 / (M_inv : ℝ)) ≤ statDist (PMF.pure (z n)) (ProbComp.eval (B n)) := by
  intro mFn z
  let ζ : ℝ := 1 / (M_inv : ℝ)
  have hM_pos : 1 ≤ M_inv := by omega
  have hζ_pos : 0 < ζ := by dsimp only [ζ]; positivity
  have hinv_ζ : 1 / ζ = (M_inv : ℝ) := by dsimp only [ζ]; rw [one_div_one_div]
  have hz_len : ∀ n, (z n).length = n := by
    intro n
    simp only [z, List.length_append, length_findHard, List.length_replicate]
    have hm_le : mFn n ≤ n := min_le_left _ _
    omega
  obtain ⟨code_B, hcode_B⟩ := hCod B (fun n => C_B * ⌈(T n : ℝ) ^ ζ⌉₊ + C_B) hB_time
  let K_const : ℕ := C_pref * (C₀ * (Nat.clog 2 (2 * C_B + 2) + 10) +
    C₁ * code_B.length + C₂ + 2) + 20
  let N_min : ℕ := max N₀ (max 16 (2 ^ (4 * gapRKtFactor * (c_E + 2) + 4 * K_const + 10)))
  refine ⟨N_min, fun n hn => ?_⟩
  have hn_N0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_16 : 16 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_big : 2 ^ (4 * gapRKtFactor * (c_E + 2) + 4 * K_const + 10) ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  obtain ⟨hTn_lo, hTn_hi⟩ := hT_bounds n hn_N0
  change (n : ℝ) ^ (1 / ζ) ≤ (T n : ℝ) at hTn_lo
  rw [hinv_ζ] at hTn_lo
  have hTn_ge_pow : n ^ M_inv ≤ T n := by
    have : ((n ^ M_inv : ℕ) : ℝ) ≤ (T n : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]; exact hTn_lo
    exact_mod_cast this
  have hTn_pos : 2 ≤ T n := by
    have h1 : 16 ^ 1 ≤ n ^ M_inv := (Nat.pow_le_pow_left hn_16 1).trans
      (Nat.pow_le_pow_right (by omega) hM_pos)
    omega
  set L_T := (encNat (T n)).length
  have hLT_hi : L_T ≤ n + 1 :=
    length_encNat_le_of_lt_two_pow
      (lt_of_le_of_lt hTn_hi (by have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; rw [pow_succ]; omega))
  have hTn_lt_pow : T n < 2 ^ L_T := by
    have h := Nat.lt_size_self (T n)
    rwa [← Nat.size_eq_bits_len] at h
  have hLT_ge_n : M_inv * (4 * gapRKtFactor * (c_E + 2) + 4 * K_const + 10) ≤ L_T := by
    have h1 : 2 ^ (M_inv * (4 * gapRKtFactor * (c_E + 2) + 4 * K_const + 10)) ≤ n ^ M_inv := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hn_big M_inv
    have h2 : 2 ^ (M_inv * (4 * gapRKtFactor * (c_E + 2) + 4 * K_const + 10)) < 2 ^ L_T :=
      lt_of_le_of_lt (h1.trans hTn_ge_pow) hTn_lt_pow
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2 |>.le
  have hm_eq : mFn n = L_T / (c_E + 2) := by
    have hle : L_T / (c_E + 2) ≤ n := by
      have : L_T / (c_E + 2) ≤ L_T / 3 := Nat.div_le_div_left (by omega) (by omega)
      omega
    exact Nat.min_eq_right hle
  have hm_ge : 4 * gapRKtFactor ≤ mFn n := by
    rw [hm_eq]
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    have h1 : 4 * gapRKtFactor * (c_E + 2) ≤
        M_inv * (4 * gapRKtFactor * (c_E + 2) + 4 * K_const + 10) :=
      le_trans (by omega)
        (Nat.le_mul_of_pos_left (4 * gapRKtFactor * (c_E + 2) + 4 * K_const + 10) hM_pos)
    omega
  set y := findHard A_gap (mFn n)
  have hy_len : y.length = mFn n := length_findHard A_gap (mFn n)
  have hy_not_A : y ∉ A_gap := by
    obtain ⟨w, hwlen, hwrKt⟩ := exists_high_rKt_string
      (show 4 ≤ mFn n by have := gapRKtFactor_ge; omega)
    have hw_no : w ∈ GapRKt.no := (mem_GapRKt_no w).mpr ⟨by omega, by rw [hwlen]; exact hwrKt⟩
    have hw_not_A : w ∉ A_gap := Set.disjoint_right.mp hNo_disj hw_no
    exact findHard_not_mem ⟨w, hwlen, hw_not_A⟩
  have hy_not_yes : y ∉ GapRKt.yes := fun hy => hy_not_A (hYes_sub hy)
  have hrKt_y_gt : mFn n / gapRKtFactor < rKt y := by
    by_contra hle
    exact hy_not_yes ((mem_GapRKt_yes y).mpr ⟨by rw [hy_len]; exact hm_ge, by rw [hy_len]; omega⟩)
  rw [statDist_pure_left]
  by_contra hlt
  push Not at hlt
  have hprob_gt : 1 / (T n : ℝ) ^ ζ < (ProbComp.eval (B n) (z n)).toReal := by linarith
  have hTζ_pos : (0 : ℝ) < (T n : ℝ) ^ ζ :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < T n)) _
  have hcod := (hcode_B n (z n) (1 / (T n : ℝ) ^ ζ) (by positivity) hprob_gt.le).1
  have hTζ_le_pow : (T n : ℝ) ^ ζ ≤ (2 : ℝ) ^ (L_T / M_inv + 1) := by
    have hTn_r : (T n : ℝ) ≤ (2 : ℝ) ^ L_T := by exact_mod_cast hTn_lt_pow.le
    have h1 : (T n : ℝ) ^ ζ ≤ ((2 : ℝ) ^ L_T) ^ ζ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hTn_r hζ_pos.le
    rw [← Real.rpow_natCast 2 L_T, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have hexp : (L_T : ℝ) * ζ ≤ ((L_T / M_inv + 1 : ℕ) : ℝ) := by
      dsimp only [ζ]
      rw [mul_one_div, div_le_iff₀ (by exact_mod_cast hM_pos)]
      have hdm := Nat.div_add_mod L_T M_inv
      have hml := Nat.mod_lt L_T hM_pos
      have hnat : L_T ≤ (L_T / M_inv + 1) * M_inv := by
        rw [add_mul, one_mul, mul_comm (L_T / M_inv)]; omega
      exact_mod_cast hnat
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [Real.rpow_natCast] at h2
    exact h1.trans h2
  have hceil_le : ⌈(T n : ℝ) ^ ζ⌉₊ ≤ 2 ^ (L_T / M_inv + 1) :=
    Nat.ceil_le.mpr (by exact_mod_cast hTζ_le_pow)
  have hℓ_le : codingProbExp (1 / (T n : ℝ) ^ ζ) ≤ L_T / M_inv + 1 := by
    refine codingProbExp_le (k := L_T / M_inv + 1) (Nat.succ_pos _) ?_
    rwa [one_div_one_div]
  have hclog_B : Nat.clog 2 (C_B * ⌈(T n : ℝ) ^ ζ⌉₊ + C_B + 1) ≤
      Nat.clog 2 (2 * C_B + 2) + (L_T / M_inv + 1) := by
    refine Nat.clog_le_of_le_pow ?_
    have h1 : 1 ≤ 2 ^ (L_T / M_inv + 1) := Nat.one_le_two_pow
    have h2 : C_B * ⌈(T n : ℝ) ^ ζ⌉₊ + C_B + 1 ≤ (2 * C_B + 2) * 2 ^ (L_T / M_inv + 1) := by
      have hm1 := Nat.mul_le_mul_left C_B hceil_le
      have hm2 := Nat.mul_le_mul_left (C_B + 2) h1
      have hring : (2 * C_B + 2) * 2 ^ (L_T / M_inv + 1) =
          C_B * 2 ^ (L_T / M_inv + 1) + (C_B + 2) * 2 ^ (L_T / M_inv + 1) := by ring
      omega
    calc C_B * ⌈(T n : ℝ) ^ ζ⌉₊ + C_B + 1 ≤ (2 * C_B + 2) * 2 ^ (L_T / M_inv + 1) := h2
      _ ≤ 2 ^ Nat.clog 2 (2 * C_B + 2) * 2 ^ (L_T / M_inv + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_pow_clog (by omega) _)
      _ = 2 ^ (Nat.clog 2 (2 * C_B + 2) + (L_T / M_inv + 1)) := (pow_add 2 _ _).symm
  have hclog_n : Nat.clog 2 (n + 1) ≤ L_T / M_inv + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    have hn_lt : n < 2 ^ (L_T / M_inv + 1) := by
      by_contra hge
      push Not at hge
      have hpow : (2 ^ (L_T / M_inv + 1)) ^ M_inv ≤ n ^ M_inv := Nat.pow_le_pow_left hge M_inv
      rw [← pow_mul] at hpow
      have hlt_exp : L_T < (L_T / M_inv + 1) * M_inv := by
        have hdm := Nat.div_add_mod L_T M_inv
        have hml := Nat.mod_lt L_T hM_pos
        rw [add_mul, one_mul, mul_comm (L_T / M_inv)]; omega
      have hpow_gt : 2 ^ L_T < 2 ^ ((L_T / M_inv + 1) * M_inv) :=
        Nat.pow_lt_pow_right (by omega) hlt_exp
      omega
    omega
  have htake_eq : (z n).take (mFn n) = y := by
    dsimp only [z, y]
    rw [List.take_append_of_le_length (by rw [length_findHard]),
      List.take_of_length_le (by rw [length_findHard])]
  have hrKt_y_le : rKt y ≤ C_pref * (rKt (z n) + 1) := by
    rw [← htake_eq]
    exact htake (z n) (mFn n) (by rw [hz_len]; exact min_le_left _ _)
  have hrKt_z_bound : rKt (z n) ≤
      3 * C₀ * (L_T / M_inv) + C₀ * (Nat.clog 2 (2 * C_B + 2) + 10) +
      C₁ * code_B.length + C₂ := by
    have hadd : codingProbExp (1 / (T n : ℝ) ^ ζ) +
        Nat.clog 2 (C_B * ⌈(T n : ℝ) ^ ζ⌉₊ + C_B + 1) + Nat.clog 2 (n + 1) + 1 ≤
        3 * (L_T / M_inv) + (Nat.clog 2 (2 * C_B + 2) + 10) := by omega
    have hmul := Nat.mul_le_mul_left C₀ hadd
    have hdist : C₀ * (3 * (L_T / M_inv) + (Nat.clog 2 (2 * C_B + 2) + 10)) =
        3 * C₀ * (L_T / M_inv) + C₀ * (Nat.clog 2 (2 * C_B + 2) + 10) := by ring
    omega
  have hrKt_y_final : rKt y ≤ 3 * C_pref * C₀ * (L_T / M_inv) + K_const := by
    have hmul := Nat.mul_le_mul_left C_pref (Nat.add_le_add_right hrKt_z_bound 1)
    have hdist : C_pref * (3 * C₀ * (L_T / M_inv) + C₀ * (Nat.clog 2 (2 * C_B + 2) + 10) +
        C₁ * code_B.length + C₂ + 1) =
        3 * C_pref * C₀ * (L_T / M_inv) +
        C_pref * (C₀ * (Nat.clog 2 (2 * C_B + 2) + 10) + C₁ * code_B.length + C₂ + 1) := by ring
    have hK_ge : C_pref * (C₀ * (Nat.clog 2 (2 * C_B + 2) + 10) + C₁ * code_B.length + C₂ + 1) ≤
        K_const := by
      dsimp only [K_const]
      exact (Nat.mul_le_mul_left C_pref (by omega)).trans (Nat.le_add_right _ _)
    omega
  have hcontra : 3 * C_pref * C₀ * (L_T / M_inv) + K_const ≤ mFn n / gapRKtFactor := by
    have h1 : (3 * C_pref * C₀ * (L_T / M_inv) + K_const) * gapRKtFactor ≤ mFn n := by
      rw [hm_eq]
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have hterm1 : (3 * C_pref * C₀ * (L_T / M_inv)) * gapRKtFactor * (c_E + 2) ≤ L_T / 2 := by
        have hdiv_le : L_T / M_inv * M_inv ≤ L_T := Nat.div_mul_le_self L_T M_inv
        have hcoeff : 6 * (c_E + 2) * gapRKtFactor * C_pref * C₀ ≤
            20 * (c_E + 2) * gapRKtFactor * C_pref * (C₀ + 1) := by
          have h6 : 6 * ((c_E + 2) * gapRKtFactor * C_pref * C₀) ≤
              20 * ((c_E + 2) * gapRKtFactor * C_pref * (C₀ + 1)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.le_succ C₀))
          have hL : 6 * ((c_E + 2) * gapRKtFactor * C_pref * C₀) =
              6 * (c_E + 2) * gapRKtFactor * C_pref * C₀ := by ring
          have hR : 20 * ((c_E + 2) * gapRKtFactor * C_pref * (C₀ + 1)) =
              20 * (c_E + 2) * gapRKtFactor * C_pref * (C₀ + 1) := by ring
          omega
        have hmul_le : 2 * ((3 * C_pref * C₀ * (L_T / M_inv)) * gapRKtFactor * (c_E + 2)) ≤
            (L_T / M_inv) * M_inv := by
          calc 2 * ((3 * C_pref * C₀ * (L_T / M_inv)) * gapRKtFactor * (c_E + 2))
              = (L_T / M_inv) * (6 * (c_E + 2) * gapRKtFactor * C_pref * C₀) := by ring
            _ ≤ (L_T / M_inv) * (20 * (c_E + 2) * gapRKtFactor * C_pref * (C₀ + 1)) :=
                Nat.mul_le_mul_left _ hcoeff
            _ ≤ (L_T / M_inv) * M_inv := Nat.mul_le_mul_left _ (by omega)
        omega
      have hterm2 : K_const * gapRKtFactor * (c_E + 2) ≤ L_T / 2 := by
        have hM1 : 2 * gapRKtFactor * (c_E + 2) ≤ M_inv := by
          have h1 : 1 ≤ C_pref * (C₀ + 1) := Nat.mul_pos hC_pref (Nat.succ_pos C₀)
          have h2 : 2 * (gapRKtFactor * (c_E + 2)) ≤ 20 * (gapRKtFactor * (c_E + 2)) := by omega
          have h3 := Nat.le_mul_of_pos_right (20 * (gapRKtFactor * (c_E + 2))) h1
          have h4 : 2 * (gapRKtFactor * (c_E + 2)) = 2 * gapRKtFactor * (c_E + 2) := by ring
          have h5 : 20 * (gapRKtFactor * (c_E + 2)) * (C_pref * (C₀ + 1)) =
              20 * (c_E + 2) * gapRKtFactor * C_pref * (C₀ + 1) := by ring
          omega
        have hmul : 2 * (K_const * gapRKtFactor * (c_E + 2)) ≤
            M_inv * (4 * gapRKtFactor * (c_E + 2) + 4 * K_const + 10) := by
          calc 2 * (K_const * gapRKtFactor * (c_E + 2))
              = (2 * gapRKtFactor * (c_E + 2)) * K_const := by ring
            _ ≤ M_inv * (4 * gapRKtFactor * (c_E + 2) + 4 * K_const + 10) :=
                Nat.mul_le_mul hM1 (by omega)
        omega
      have hdist : (3 * C_pref * C₀ * (L_T / M_inv) + K_const) * gapRKtFactor * (c_E + 2) =
          (3 * C_pref * C₀ * (L_T / M_inv)) * gapRKtFactor * (c_E + 2) +
          K_const * gapRKtFactor * (c_E + 2) := by ring
      omega
    exact (Nat.le_div_iff_mul_le (by have := gapRKtFactor_ge; omega)).mpr h1
  omega

/-- **Theorem 4 (A strong time hierarchy theorem for sampling distributions)**:
Under the assumption that `PromiseBPE encBits ⊆ PromiseE encBits`, there exists a universal
constant `ζ > 0` such that for every time-constructible bound `T` satisfying
`n^{1 / ζ} ≤ T(n) ≤ 2^n` for all sufficiently large `n`, there is a distribution ensemble
`D_n = PMF.pure (z n)` supported on a single string `z n ∈ {0, 1}^n` such that:
1. `(z n).length = n` for all `n`;
2. `z` is deterministically computable from `1^n` in time `O(T(n))`
   (`ComputableInO z encUnary encBits T T`);
3. For every randomized algorithm `B(1^n)` running in time `O(T(n)^ζ)`, for all sufficiently large
   `n`, `statDist (PMF.pure (z n)) (ProbComp.eval (B n)) ≥ 1 - 1 / T(n)^ζ`. -/
theorem theorem_4_strong_sampling_hierarchy
    (hDerand : PromiseBPE encBits ⊆ PromiseE encBits) :
    ∃ ζ : ℝ, 0 < ζ ∧
      ∀ T : ℕ → ℕ,
        TimeConstructible T →
        (∃ N₀ : ℕ, ∀ n ≥ N₀, (n : ℝ) ^ (1 / ζ) ≤ (T n : ℝ) ∧ T n ≤ 2 ^ n) →
        ∃ z : ℕ → List Bool,
          (∀ n, (z n).length = n) ∧
          ComputableInO z encUnary encBits T T ∧
          ∀ (B : ℕ → ProbComp (List Bool)) (C_B : ℕ),
            ComputesInTimeOn encUnary encBits (fun n => C_B * ⌈(T n : ℝ) ^ ζ⌉₊ + C_B) B →
            ∃ N : ℕ, ∀ n ≥ N,
              1 - 1 / (T n : ℝ) ^ ζ ≤ statDist (PMF.pure (z n)) (ProbComp.eval (B n)) := by
  -- Step 1: Apply `PromiseBPE ⊆ PromiseE` to `GapRKt`.
  have hGapE : GapRKt ∈ PromiseE encBits := hDerand gapRKt_mem_promiseBPE
  obtain ⟨A_gap, hA_E, hYes_sub, hNo_disj⟩ := mem_promiseClass.mp hGapE
  obtain ⟨c_E0, hA_dtime0⟩ := mem_E_iff.mp hA_E
  let c_E := max 1 c_E0
  have hc_E_pos : 1 ≤ c_E := le_max_left 1 c_E0
  have hA_dtime : A_gap ∈ DTIME encBits fun m => 2 ^ (c_E * m) :=
    DTIME_mono (fun m => Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right m (le_max_right 1 c_E0))) hA_dtime0
  have hFindO := computableInO_findHard hA_dtime
  -- Step 2: Build polynomial-time helpers `mFnCore` and `padFnCore` depending only on `c_E`.
  let mFnCore : ℕ × ℕ → ℕ := fun p => min p.1 ((encNat p.2).length / (c_E + 2))
  let padFnCore : ℕ × ℕ → List Bool := fun p => List.replicate (p.1 - mFnCore p) false
  have hmCore_poly : ComputableInPolyTime mFnCore (encPair encUnary encNat) encUnary := by
    have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encNat) encUnary :=
      ComputableInPolyTime.fst encUnary encNat
    have ht : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encNat) encNat :=
      ComputableInPolyTime.snd encUnary encNat
    have htlen : ComputableInPolyTime (fun p : ℕ × ℕ => (encNat p.2).length)
        (encPair encUnary encNat) encUnary := by
      have h1 := Decoder.unary.computableInPolyTime.comp (ComputableInPolyTime.encoding_comp ht)
      exact h1.of_enc_eq fun p => by
        simp only [Function.comp_apply, Decoder.unary, encUnary_apply]
    have hdiv : ComputableInPolyTime (fun p : ℕ × ℕ => (encNat p.2).length / (c_E + 2))
        (encPair encUnary encNat) encUnary :=
      (ComputableInPolyTime.unary_div_const (c_E + 2)).comp htlen
    have hlt : ComputableInPolyTime
        (fun p : ℕ × ℕ => decide (p.1 < (encNat p.2).length / (c_E + 2)))
        (encPair encUnary encNat) encBool :=
      ComputableInPolyTime.unary_lt.comp (hn.prod hdiv)
    exact (ComputableInPolyTime.ite' hlt hn hdiv).of_enc_eq fun p => by
      dsimp only [mFnCore]
      split_ifs with h
      · rw [Nat.min_eq_left (of_decide_eq_true h).le]
      · rw [Nat.min_eq_right (Nat.le_of_not_lt (of_decide_eq_false (Bool.eq_false_iff.mpr h)))]
  have hpadCore_poly : ComputableInPolyTime padFnCore (encPair encUnary encNat) encBits := by
    have hn := ComputableInPolyTime.fst encUnary encNat
    have hsub := ComputableInPolyTime.unary_sub' hn hmCore_poly
    exact (ComputableInPolyTime.bitsReplicate false).comp hsub
  obtain ⟨tm_c, sm_c, htm_p, hsm_p, hcomp_m⟩ := hmCore_poly
  obtain ⟨tp_c, sp_c, htp_p, hsp_p, hcomp_p⟩ := hpadCore_poly
  obtain ⟨am, dm, ham⟩ := poly_bounded_exists_le_th htm_p
  obtain ⟨bm, em, hbm⟩ := poly_bounded_exists_le_th hsm_p
  obtain ⟨ap, dp, hap⟩ := poly_bounded_exists_le_th htp_p
  obtain ⟨bp, ep, hbp⟩ := poly_bounded_exists_le_th hsp_p
  let d_tot := max 1 (max dm (max em (max dp ep)))
  have hd_tot_pos : 1 ≤ d_tot := le_max_left _ _
  -- Step 3: Choose universal constant `ζ > 0` depending only on `c_E`, `d_tot`, `C_pref`, `C₀`.
  obtain ⟨C_pref, hC_pref_pos, htake⟩ := rKt_take_le
  obtain ⟨C₀, C₁, C₂, Enc, _, hCod⟩ := theorem_16_codingTheorem
  let M_inv : ℕ := max (d_tot + 2) (20 * (c_E + 2) * gapRKtFactor * C_pref * (C₀ + 1) + 4)
  have hM_inv_ge : 4 ≤ M_inv := by dsimp only [M_inv]; omega
  let ζ : ℝ := 1 / (M_inv : ℝ)
  have hζ_pos : 0 < ζ := by dsimp only [ζ]; positivity
  have hinv_ζ : 1 / ζ = (M_inv : ℝ) := by dsimp only [ζ]; rw [one_div_one_div]
  refine ⟨ζ, hζ_pos, fun T hT_const ⟨N₀, hT_bounds⟩ => ?_⟩
  let mFn : ℕ → ℕ := fun n => mFnCore (n, T n)
  let z : ℕ → List Bool := fun n => findHard A_gap (mFn n) ++ List.replicate (n - mFn n) false
  have hz_len : ∀ n, (z n).length = n := by
    intro n
    simp only [z, List.length_append, length_findHard, List.length_replicate]
    have hm_le : mFn n ≤ n := min_le_left _ _
    omega
  refine ⟨z, hz_len, ?_, fun B C_B hB_time =>
    theorem4_sampling_hardness hc_E_pos hC_pref_pos hYes_sub hNo_disj htake hCod
      (le_max_right _ _) hT_bounds B C_B hB_time⟩
  -- Part (ii): `z` is deterministically computable in time & space `O(T n)`.
  have hT_O : ComputableInO T encUnary encNat T T := by
    have h1 := (hT_const.computableInO).comp_enc encUnary
    simpa only [encUnary_apply, List.length_replicate] using h1
  have hid_O : ComputableInO (fun n : ℕ => n) encUnary encUnary (fun n => n) (fun n => n) := by
    have h1 := ComputableInO.of_eq (f := fun n : ℕ => n) (encIn := encUnary)
      (encMid := encUnary) (fun _ => rfl)
    simpa only [encUnary_apply, List.length_replicate] using h1
  have hpair_O := hid_O.prod hT_O
  have hpair_len : ∃ K_l : ℕ, 1 ≤ K_l ∧ ∀ n : ℕ,
      (encPair encUnary encNat (n, T n)).length + 1 ≤ K_l * (n + 1) := by
    let K_init := (Finset.range (N₀ + 1)).sup (fun n => (encNat (T n)).length) + 10
    refine ⟨K_init + 4, by omega, fun n => ?_⟩
    rw [length_encPair, encUnary_apply, List.length_replicate]
    by_cases hn : N₀ ≤ n
    · have hTn_le : T n ≤ 2 ^ n := (hT_bounds n hn).2
      have hlt : T n < 2 ^ (n + 1) := by
        have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        rw [pow_succ]; omega
      have hlen := length_encNat_le_of_lt_two_pow hlt
      nlinarith
    · have hmem : n ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
      have hsup : (encNat (T n)).length ≤ K_init :=
        (Finset.le_sup (f := fun k => (encNat (T k)).length) hmem).trans (by omega)
      nlinarith
  obtain ⟨K_l, hKl_pos, hpair_len_le⟩ := hpair_len
  have hpoly_T : ∃ K_p : ℕ, 1 ≤ K_p ∧ ∀ n : ℕ, (n + 1) ^ d_tot ≤ K_p * (T n + 1) := by
    let N₁ := max N₀ 2
    let K_init := (Finset.range (N₁ + 1)).sup (fun n => (n + 1) ^ d_tot) + 1
    refine ⟨max K_init (2 ^ d_tot), by omega, fun n => ?_⟩
    by_cases hn : N₁ ≤ n
    · have h1 : (n : ℝ) ^ (M_inv : ℝ) ≤ (T n : ℝ) := by
        rw [← hinv_ζ]; exact (hT_bounds n (le_trans (le_max_left _ _) hn)).1
      have h2 : (n : ℝ) ^ (d_tot : ℕ) ≤ (n : ℝ) ^ (M_inv : ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
          (by exact_mod_cast (by dsimp only [M_inv]; omega : d_tot ≤ M_inv))
      have h3 : n ^ d_tot ≤ T n := by exact_mod_cast h2.trans h1
      have h4 : (n + 1) ^ d_tot ≤ 2 ^ d_tot * n ^ d_tot := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d_tot
      have h5 : 2 ^ d_tot * n ^ d_tot ≤ 2 ^ d_tot * (T n + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      exact (h4.trans h5).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
    · have hmem : n ∈ Finset.range (N₁ + 1) := Finset.mem_range.mpr (by omega)
      have hsup : (n + 1) ^ d_tot ≤ K_init :=
        (Finset.le_sup (f := fun k => (k + 1) ^ d_tot) hmem).trans (Nat.le_succ _)
      exact hsup.trans ((le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨K_p, hKp_pos, hpoly_T_le⟩ := hpoly_T
  have hn_le_T : ∃ K_n : ℕ, 1 ≤ K_n ∧ ∀ n : ℕ, n ≤ K_n * (T n + 1) := by
    let N₁ := max N₀ 2
    refine ⟨N₁ + 2, by omega, fun n => ?_⟩
    by_cases hn : N₁ ≤ n
    · have h1 : (n : ℝ) ^ (M_inv : ℝ) ≤ (T n : ℝ) := by
        rw [← hinv_ζ]; exact (hT_bounds n (le_trans (le_max_left _ _) hn)).1
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ (M_inv : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
          (by exact_mod_cast (by omega : 1 ≤ M_inv))
      have h3 : n ≤ T n := by exact_mod_cast h2.trans h1
      nlinarith
    · nlinarith
  obtain ⟨K_n, hKn_pos, hn_le_T_le⟩ := hn_le_T
  have hmCore_O : ComputableInO mFnCore (encPair encUnary encNat) encUnary
      (fun p => ((encPair encUnary encNat p).length + 1) ^ d_tot)
      (fun p => ((encPair encUnary encNat p).length + 1) ^ d_tot) := by
    refine ⟨max am (max bm 2), ?_, fun p => ?_⟩
    · refine hcomp_m.mono (fun p => ?_) (fun p => ?_)
      · calc tm_c (encPair encUnary encNat p).length
            ≤ am * ((encPair encUnary encNat p).length + 1) ^ dm := ham _
          _ ≤ max am (max bm 2) * ((encPair encUnary encNat p).length + 1) ^ d_tot :=
              Nat.mul_le_mul (le_max_left _ _)
                (Nat.pow_le_pow_right (by omega)
                  (le_trans (le_max_left _ _) (le_max_right _ _)))
          _ ≤ max am (max bm 2) * (((encPair encUnary encNat p).length + 1) ^ d_tot + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
      · calc sm_c (encPair encUnary encNat p).length
            ≤ bm * ((encPair encUnary encNat p).length + 1) ^ em := hbm _
          _ ≤ max am (max bm 2) * ((encPair encUnary encNat p).length + 1) ^ d_tot :=
              Nat.mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
                (Nat.pow_le_pow_right (by omega)
                  (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
          _ ≤ max am (max bm 2) * (((encPair encUnary encNat p).length + 1) ^ d_tot + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
    · simp only [encUnary_apply, List.length_replicate, mFnCore]
      have hle : min p.1 ((encNat p.2).length / (c_E + 2)) ≤
          (encPair encUnary encNat p).length := by
        rw [length_encPair, encUnary_apply, List.length_replicate]
        have := min_le_left p.1 ((encNat p.2).length / (c_E + 2))
        omega
      have hpow : (encPair encUnary encNat p).length + 1 ≤
          ((encPair encUnary encNat p).length + 1) ^ d_tot :=
        Nat.le_self_pow (by omega) _
      have h2 : 1 ≤ max am (max bm 2) := by omega
      nlinarith
  have hpadCore_O : ComputableInO padFnCore (encPair encUnary encNat) encBits
      (fun p => ((encPair encUnary encNat p).length + 1) ^ d_tot)
      (fun p => ((encPair encUnary encNat p).length + 1) ^ d_tot) := by
    refine ⟨max ap (max bp 2), ?_, fun p => ?_⟩
    · refine hcomp_p.mono (fun p => ?_) (fun p => ?_)
      · calc tp_c (encPair encUnary encNat p).length
            ≤ ap * ((encPair encUnary encNat p).length + 1) ^ dp := hap _
          _ ≤ max ap (max bp 2) * ((encPair encUnary encNat p).length + 1) ^ d_tot :=
              Nat.mul_le_mul (le_max_left _ _)
                (Nat.pow_le_pow_right (by omega)
                  (le_trans (le_max_left _ _)
                    (le_trans (le_max_right _ _)
                      (le_trans (le_max_right _ _) (le_max_right _ _)))))
          _ ≤ max ap (max bp 2) * (((encPair encUnary encNat p).length + 1) ^ d_tot + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
      · calc sp_c (encPair encUnary encNat p).length
            ≤ bp * ((encPair encUnary encNat p).length + 1) ^ ep := hbp _
          _ ≤ max ap (max bp 2) * ((encPair encUnary encNat p).length + 1) ^ d_tot :=
              Nat.mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
                (Nat.pow_le_pow_right (by omega)
                  (le_trans (le_max_right _ _)
                    (le_trans (le_max_right _ _)
                      (le_trans (le_max_right _ _) (le_max_right _ _)))))
          _ ≤ max ap (max bp 2) * (((encPair encUnary encNat p).length + 1) ^ d_tot + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
    · simp only [encBits_apply, padFnCore, List.length_replicate]
      have hle : p.1 - mFnCore p ≤ (encPair encUnary encNat p).length := by
        rw [length_encPair, encUnary_apply, List.length_replicate]; omega
      have h1 := Nat.le_self_pow (by omega : d_tot ≠ 0) ((encPair encUnary encNat p).length + 1)
      have h2 : 1 ≤ max ap (max bp 2) := by omega
      nlinarith
  have hm_O := hmCore_O.comp hpair_O
  have hfind_m_O := hFindO.comp hm_O
  have hpad_O := hpadCore_O.comp hpair_O
  have hz_raw := ComputableInO.append (encOut := encBits) hfind_m_O hpad_O (g := z) (fun _ => rfl)
  have h2m_le : ∀ n, 2 ^ ((c_E + 2) * mFn n) ≤ 2 * (T n + 1) := by
    intro n
    have h1 : (c_E + 2) * mFn n ≤ (encNat (T n)).length := by
      have hmin : mFn n ≤ (encNat (T n)).length / (c_E + 2) := min_le_right _ _
      calc (c_E + 2) * mFn n ≤ (c_E + 2) * ((encNat (T n)).length / (c_E + 2)) :=
            Nat.mul_le_mul_left _ hmin
        _ ≤ (encNat (T n)).length := Nat.mul_div_le _ _
    exact (Nat.pow_le_pow_right (by omega) h1).trans (two_pow_length_encNat_le (T n))
  have hcomb_le : ∀ n,
      ((n + T n) + ((encPair encUnary encNat (n, T n)).length + 1) ^ d_tot +
        2 ^ ((c_E + 2) * mFn n)) +
      ((n + T n) + ((encPair encUnary encNat (n, T n)).length + 1) ^ d_tot) ≤
      (2 * K_n + 4 + 2 * K_l ^ d_tot * K_p) * (T n + 1) := by
    intro n
    have hplen : ((encPair encUnary encNat (n, T n)).length + 1) ^ d_tot ≤
        K_l ^ d_tot * K_p * (T n + 1) := by
      calc ((encPair encUnary encNat (n, T n)).length + 1) ^ d_tot
          ≤ (K_l * (n + 1)) ^ d_tot := Nat.pow_le_pow_left (hpair_len_le n) d_tot
        _ = K_l ^ d_tot * (n + 1) ^ d_tot := mul_pow _ _ _
        _ ≤ K_l ^ d_tot * (K_p * (T n + 1)) := Nat.mul_le_mul_left _ (hpoly_T_le n)
        _ = K_l ^ d_tot * K_p * (T n + 1) := by ring
    have hnT := hn_le_T_le n
    have h2m := h2m_le n
    have heq : (2 * K_n + 4 + 2 * K_l ^ d_tot * K_p) * (T n + 1) =
        2 * (K_n * (T n + 1)) + 4 * (T n + 1) + 2 * (K_l ^ d_tot * K_p * (T n + 1)) := by ring
    omega
  obtain ⟨c_z, hcomp_z, hlen_z⟩ := hz_raw
  let K_tot := 2 * K_n + 4 + 2 * K_l ^ d_tot * K_p
  refine ⟨c_z * (K_tot + 1), ?_, fun n => ?_⟩
  · refine hcomp_z.mono (fun n => ?_) (fun n => ?_)
    · have h1 := hcomb_le n
      have h2 : c_z * (K_tot * (T n + 1) + 1) ≤ c_z * (K_tot + 1) * (T n + 1) := by
        have : K_tot * (T n + 1) + 1 ≤ (K_tot + 1) * (T n + 1) := by nlinarith
        calc c_z * (K_tot * (T n + 1) + 1) ≤ c_z * ((K_tot + 1) * (T n + 1)) :=
              Nat.mul_le_mul_left c_z this
          _ = c_z * (K_tot + 1) * (T n + 1) := by ring
      exact (Nat.mul_le_mul_left c_z (Nat.add_le_add_right h1 1)).trans h2
    · have h1 := hcomb_le n
      have h2 : c_z * (K_tot * (T n + 1) + 1) ≤ c_z * (K_tot + 1) * (T n + 1) := by
        have : K_tot * (T n + 1) + 1 ≤ (K_tot + 1) * (T n + 1) := by nlinarith
        calc c_z * (K_tot * (T n + 1) + 1) ≤ c_z * ((K_tot + 1) * (T n + 1)) :=
              Nat.mul_le_mul_left c_z this
          _ = c_z * (K_tot + 1) * (T n + 1) := by ring
      exact (Nat.mul_le_mul_left c_z (Nat.add_le_add_right h1 1)).trans h2
  · have h1 := hcomb_le n
    have h2 := hlen_z n
    have h3 : c_z * (K_tot * (T n + 1) + 1) ≤ c_z * (K_tot + 1) * (T n + 1) := by
      have : K_tot * (T n + 1) + 1 ≤ (K_tot + 1) * (T n + 1) := by nlinarith
      calc c_z * (K_tot * (T n + 1) + 1) ≤ c_z * ((K_tot + 1) * (T n + 1)) :=
            Nat.mul_le_mul_left c_z this
        _ = c_z * (K_tot + 1) * (T n + 1) := by ring
    exact h2.trans ((Nat.mul_le_mul_left c_z (Nat.add_le_add_right h1 1)).trans h3)

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Definition 22 & Theorem 23: the exact `rKt` function linearly
approximates `rKt` with constant `C = 1`. -/
theorem nonvacuity_linearlyApproximatesRKt : LinearlyApproximatesRKt rKt :=
  ⟨1, le_rfl, fun x => by simp⟩

/-- Non-vacuity witness for Definition 22 & Theorem 24: the exact `Kt` function linearly
approximates `Kt` with constant `C = 1`. -/
theorem nonvacuity_linearlyApproximatesKt : LinearlyApproximatesKt kt :=
  ⟨1, le_rfl, fun x => by simp⟩

/-- Non-vacuity witness for `IsNBitPrimeWord`: `[true, true]` is a valid `2`-bit prime (`3`). -/
theorem nonvacuity_isNBitPrimeWord : IsNBitPrimeWord 2 [true, true] := by
  refine ⟨rfl, ?_, ?_⟩
  · have hval : BitString.binaryValue [true, true] = 3 := by
      simp [BitString.binaryValue]
    rw [hval]
    exact Nat.prime_three
  · have hval : BitString.binaryValue [true, true] = 3 := by
      simp [BitString.binaryValue]
    rw [hval]
    norm_num

/-- Non-vacuity witness for Theorem 4's time-bound hypotheses: for every `ζ : ℝ`, `T(n) = 2^n` is
`TimeConstructible` and satisfies `n^{1 / ζ} ≤ T(n) ≤ 2^n` for all sufficiently large `n`. -/
theorem nonvacuity_timeConstructible_bound (ζ : ℝ) :
    ∃ T : ℕ → ℕ, TimeConstructible T ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, (n : ℝ) ^ (1 / ζ) ≤ (T n : ℝ) ∧ T n ≤ 2 ^ n := by
  refine ⟨(2 ^ ·), timeConstructible_two_pow, ?_⟩
  let d : ℕ := ⌈1 / ζ⌉₊ + 1
  obtain ⟨K, _, hK⟩ := poly_le_const_two_pow (d + 1)
  refine ⟨max 2 (K + 1), fun n hn => ⟨?_, le_rfl⟩⟩
  have h1 : (n : ℝ) ^ (1 / ζ) ≤ (n : ℝ) ^ (d : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      ((Nat.le_ceil _).trans (by dsimp only [d]; push_cast; linarith))
  have h2 : n ^ d ≤ 2 ^ n := by
    have hpow := hK n
    have hmul : (n + 1) ^ (d + 1) = (n + 1) * (n + 1) ^ d := by rw [pow_succ, mul_comm]
    have hlt : K * (n ^ d) ≤ (n + 1) * (n + 1) ^ d := by
      have hK_le : K ≤ n + 1 := by omega
      have hn_le : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ n) d
      exact Nat.mul_le_mul hK_le hn_le
    rw [← hmul] at hlt
    have hfin : K * n ^ d ≤ K * 2 ^ n := hlt.trans hpow
    have hKpos : 0 < K := by omega
    exact Nat.le_of_mul_le_mul_left hfin hKpos
  exact h1.trans (by exact_mod_cast h2)

end Papers.lipics_icalp_2021_94
