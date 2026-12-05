module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01635.SymmetricNormParams
import CslibFrontier.Foundations.Data.Finset.Density
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Sliding-Window Symmetric Norm Estimation (`thm:sym:universal`, `thm:sym:norm`)

Correctness proofs for **Theorem `thm:sym:universal`** (`main.tex:282-285`) and **Theorem
`thm:sym:norm`** (`main.tex:255-258`) of Braverman–Wei–Zhou (`arXiv:2109.01635`).

## Main results

- `Papers.arxiv_2109_01635.solves_universalSymNorm`: **Theorem `thm:sym:universal`** (correctness)
  for any symmetric norm `ℓ` with `mmc ℓ ≤ √S`.
- `Papers.arxiv_2109_01635.symNorm`, `solves_symNorm`: **Theorem `thm:sym:norm`** (correctness)
  for any fixed symmetric norm `ℓ`.
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib Cslib.Crypto.PRG Cslib.Crypto.PRG.Nisan Cslib.Probability Cslib.Streaming Finset
open scoped BigOperators

/-! ### Elementary list-filter and masked heavy-hitter helpers -/

private theorem list_count_filter_eq_of_true {α : Type*} [DecidableEq α] (l : List α)
    (p : α → Bool) {j : α} (hp : p j = true) :
    (l.filter p).count j = l.count j := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.count_cons]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, List.count_cons, ih]
    · have hne : x ≠ j := fun h0 ↦ hpx (h0 ▸ hp)
      have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      simp [hpf, hne, ih]

private theorem list_count_filter_eq_zero_of_false {α : Type*} [DecidableEq α] (l : List α)
    (p : α → Bool) {j : α} (hp : p j = false) :
    (l.filter p).count j = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hpx : p x = true
    · have hne : x ≠ j := fun h0 ↦ by rw [h0, hp] at hpx; exact Bool.false_ne_true hpx
      simp [hpx, hne, ih]
    · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      simp [hpf, ih]

private noncomputable def symHHOut (n W m : ℕ) (ε S : ℝ) (ω : UniversalSymSeed n m ε S)
    (s : List (Fin n)) (h : Fin (symLMax n m ε S + 1)) (r : Fin (symR n m ε S)) :
    Finset (Fin n) × (Fin n → ℝ) :=
  (slidingWindowHHAlgMasked n W (1 / 2) (symNu ε) (symRhh n m ε S) (symKams m) (symKT m)
    (symKH m ε) (symMask n m ε S h (ω.nisan h r)) (ω.hh h r).val).run s

private theorem symParams_hh_caps {n m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    {s : List (Fin n)} (hs : s.length ≤ m) :
    (s.length : ℝ) ^ 2 < amsDecayGamma ^ symKa m ∧
    (s.length : ℝ) < hhDecayGamma ^ symKt m ∧
    (symKT m : ℝ) * (4096 / (symNu ε * (1 / 2 : ℝ)) ^ 2) ≤ (symKH m ε : ℝ) := by
  have hs_le : (s.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hKa : (s.length : ℝ) ^ 2 < amsDecayGamma ^ symKa m := by
    have hsq : (s.length : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) s.length]
    have h1 : (m : ℝ) ^ 2 < amsDecayGamma ^ symKa m := by
      rw [symKa_eq]
      exact nat_pow_gt_of_ceil_log (by rw [amsDecayGamma_eq]; norm_num) (by positivity)
    exact hsq.trans_lt h1
  have hKt : (s.length : ℝ) < hhDecayGamma ^ symKt m := by
    have h1 : (m : ℝ) < hhDecayGamma ^ symKt m := by
      rw [symKt_eq]
      exact nat_pow_gt_of_ceil_log (by rw [hhDecayGamma_eq]; norm_num) hm_pos
    exact hs_le.trans_lt h1
  have hKH : (symKT m : ℝ) * (4096 / (symNu ε * (1 / 2 : ℝ)) ^ 2) ≤ (symKH m ε : ℝ) := by
    rw [symKH_eq]; push_cast
    linarith [Nat.le_ceil ((symKT m : ℝ) * (4096 / (symNu ε * (1 / 2 : ℝ)) ^ 2))]
  exact ⟨hKa, hKt, hKH⟩

private theorem universalSymNorm_hh_acc {n W m : ℕ} (hm : 1 ≤ m) {ε S : ℝ} (hε : 0 < ε)
    {s : List (Fin n)} (hs : s.length ≤ m)
    (ω : UniversalSymSeed n m ε S)
    (hgood_hh : ∀ (h : Fin (symLMax n m ε S + 1)) (r : Fin (symR n m ε S)),
      IsGoodHHSeedMasked (symMask n m ε S h (ω.nisan h r)) s (ω.hh h r).val)
    (h : Fin (symLMax n m ε S + 1)) (r : Fin (symR n m ε S)) (j : Fin n)
    (hj : j ∈ (symHHOut n W m ε S ω s h r).1) :
    symMask n m ε S h (ω.nisan h r) j = true ∧
      (symHHOut n W m ε S ω s h r).2 j ≤ windowFreqVec W s j ∧
      windowFreqVec W s j ≤ (1 + symNu ε) * (symHHOut n W m ε S ω s h r).2 j := by
  dsimp only [symHHOut] at hj ⊢
  obtain ⟨hν_pos, hν_le, _, _⟩ := symNu_bounds hε
  obtain ⟨hKa, hKt, hKH⟩ := symParams_hh_caps (ε := ε) hm hs
  set mask := symMask n m ε S h (ω.nisan h r)
  by_cases hpos : 0 < ‖freqVec ((activeWindow W s).filter mask)‖
  · have hhi := slidingWindowHHMasked_high_reported_and_accurate (W := W)
      (K_ams := symKams m) (K_T := symKT m)
      (by norm_num : (0 : ℝ) < 1 / 2) hν_pos (by linarith) (hgood_hh h r) hKa le_rfl hKt le_rfl
      hKH hpos
    obtain ⟨hmi, h1, h2⟩ := hhi.2 j hj
    have hcnt : (((activeWindow W s).filter mask).count j : ℝ) = windowFreqVec W s j := by
      rw [windowFreqVec_eq_freqVec, freqVec_apply, list_count_filter_eq_of_true _ mask hmi]
    rw [hcnt] at h1 h2
    exact ⟨hmi, h1, h2⟩
  · have hnorm0 : ‖freqVec ((activeWindow W s).filter mask)‖ = 0 :=
      le_antisymm (not_lt.mp hpos) (norm_nonneg _)
    have hvec0 : freqVec ((activeWindow W s).filter mask) = 0 := norm_eq_zero.mp hnorm0
    have hcnt0 : ((activeWindow W s).filter mask).count j = 0 := by
      have hval := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hvec0
      simp only [freqVec_apply, PiLp.zero_apply, Nat.cast_eq_zero] at hval
      exact hval
    have hest_le := slidingWindowHHMasked_est_le_true (W := W)
      (K_ams := symKams m) (K_T := symKT m)
      (by norm_num : (0 : ℝ) < 1 / 2) hν_pos (hgood_hh h r) hKa le_rfl hKt le_rfl hKH j
    rw [hcnt0, Nat.cast_zero] at hest_le
    have hmem := (mem_slidingWindowHHAlgMasked_run_fst_iff
      (W := W) (η := 1 / 2) (ν := symNu ε) (r := symRhh n m ε S) (K_ams := symKams m)
      (K_T := symKT m) (K_H := symKH m ε) mask (ω.hh h r).val s j).mp hj
    linarith [hmem.1]

/-! ### Factored upper and lower hit-rate bounds for `universalSymNorm` -/

private theorem universalSymNorm_upper_hit_le {n W m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {ε S : ℝ} (hε : 0 < ε) (hS : 1 ≤ S)
    {s : List (Fin n)} (hs : s.length ≤ m)
    (ω : UniversalSymSeed n m ε S)
    (hgood_hh : ∀ (h : Fin (symLMax n m ε S + 1)) (r : Fin (symR n m ε S)),
      IsGoodHHSeedMasked (symMask n m ε S h (ω.nisan h r)) s (ω.hh h r).val)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (symK m ε)) (h : Fin (symLMax n m ε S + 1))
    (hgood_up :
      let A := levelSet (symAlpha ε) (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s)) i
      let E (z : BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) : Prop :=
        ∃ j ∈ A, j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n h.val
          (symNisanHnh n m ε S h) z
      let q : ℝ := (dens (Finset.univ.filter E) : ℝ)
      let avg : ℝ := (∑ r : Fin (symR n m ε S), if E (ω.nisan h r) then (1 : ℝ) else 0) /
        (symR n m ε S : ℝ)
      |avg - q| < (symEpsPrime ε / 48) * max q (symTheta n m ε S))
    (hact : symTheta n m ε S / 3 ≤
      iwHitAvg (symAlpha ε) ω.shift i (fun h' r ↦ (symHHOut n W m ε S ω s h' r).1)
        (fun h' r ↦ (symHHOut n W m ε S ω s h' r).2) h) :
    iwHitAvg (symAlpha ε) ω.shift i (fun h' r ↦ (symHHOut n W m ε S ω s h' r).1)
        (fun h' r ↦ (symHHOut n W m ε S ω s h' r).2) h ≤
      (1 + symEpsPrime ε / 4) *
        (levelCount (symAlpha ε) (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s)) i : ℝ) *
        (1 / 2 : ℝ) ^ h.val := by
  classical
  set f := windowFreqVec W s
  set α := symAlpha ε
  set Q := symQ ε
  set θ := symTheta n m ε S
  set ε' := symEpsPrime ε
  set ν := symNu ε
  set R := symR n m ε S
  set x_u := shiftedVec α ω.shift f
  obtain ⟨hε0_pos, hε0_half, _⟩ := symEps0_bounds hε
  obtain ⟨hα1, _, _⟩ := symAlpha_bounds hε
  obtain ⟨hQ1, _, _⟩ := symQ_bounds hε
  obtain ⟨hν_pos, _, hν_sγ, _⟩ := symNu_bounds hε
  obtain ⟨hθ_pos, _, _⟩ := symTheta_bounds hn hm hε hS
  have hd_le : ((2 ^ symNisanD n m ε S : ℕ) : ℝ)⁻¹ ≤ (ε' / 48) * θ := symNisanD_bound hn hm hε hS
  have hε'_pos : 0 < ε' := by dsimp only [ε']; rw [symEpsPrime_eq]; positivity
  have hε'_le : ε' ≤ 1 / 16 := by dsimp only [ε']; rw [symEpsPrime_eq]; linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by dsimp only [R]; rw [symR_eq]; positivity
  have hf_nn : ∀ j : Fin n, 0 ≤ f j := fun j ↦ by
    simp only [f, windowFreqVec_eq_freqVec, freqVec_apply]; exact Nat.cast_nonneg _
  set A := levelSet α x_u i
  let E (z : BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) : Prop :=
    ∃ j ∈ A, j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n h.val
      (symNisanHnh n m ε S h) z
  set q : ℝ := (dens (Finset.univ.filter E) : ℝ)
  set avg : ℝ := (∑ r : Fin R, if E (ω.nisan h r) then (1 : ℝ) else 0) / (R : ℝ)
  have havg_ge : iwHitAvg α ω.shift i (fun h' r ↦ (symHHOut n W m ε S ω s h' r).1)
      (fun h' r ↦ (symHHOut n W m ε S ω s h' r).2) h ≤ avg := by
    rw [iwHitAvg_eq]; dsimp only [avg]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ ?_) hR_pos.le
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      obtain ⟨j, hj⟩ := h1
      have hsand := (acceptLevelBucket_sandwich (K' := symK m ε) hQ1 hα1 hν_pos.le hν_sγ ω.shift hi
        hf_nn (fun j' hj' ↦ (universalSymNorm_hh_acc hm hε hs ω hgood_hh h r j' hj').2)).2 j hj
      have hjH : j ∈ (symHHOut n W m ε S ω s h r).1 := (Finset.mem_filter.mp hj).1
      have hmj : symMask n m ε S h (ω.nisan h r) j = true :=
        (universalSymNorm_hh_acc hm hε hs ω hgood_hh h r j hjH).1
      exact ⟨j, hsand, of_decide_eq_true hmj⟩
    · norm_num
    · exact le_rfl
  have hbern := (abs_lt.mp hgood_up).2
  have hq_le : q ≤ (levelCount α x_u i : ℝ) * (1 / 2 : ℝ) ^ h.val +
      ((2 ^ symNisanD n m ε S : ℕ) : ℝ)⁻¹ := by
    have h4 : 4 ≤ 2 ^ symNisanA m := (symNisanA_bound hm hε rfl ω.shift hi).1
    have hd_nis := dens_nisanSubsample_hit_le (k_prg := symNisanK n m ε S) (a := symNisanA m)
      (d := symNisanD n m ε S) h4 (symNisanHnh n m ε S h) A
    rw [levelCount_eq]
    convert hd_nis using 2
    congr 1
  have hhit_le : iwHitAvg α ω.shift i (fun h' r ↦ (symHHOut n W m ε S ω s h' r).1)
      (fun h' r ↦ (symHHOut n W m ε S ω s h' r).2) h ≤ q + (ε' / 48) * max q θ := by
    linarith
  by_cases hqθ : q ≤ θ
  · rw [max_eq_right hqθ] at hhit_le
    have hbf_ge : θ / 5 ≤ (levelCount α x_u i : ℝ) * (1 / 2 : ℝ) ^ h.val := by
      have hq_ge : θ / 4 ≤ q := by nlinarith
      nlinarith
    have h1 : iwHitAvg α ω.shift i (fun h' r ↦ (symHHOut n W m ε S ω s h' r).1)
        (fun h' r ↦ (symHHOut n W m ε S ω s h' r).2) h ≤
        (levelCount α x_u i : ℝ) * (1 / 2 : ℝ) ^ h.val + (ε' / 24) * θ := by linarith
    nlinarith
  · push Not at hqθ
    rw [max_eq_left hqθ.le] at hhit_le
    have hd_lt : ((2 ^ symNisanD n m ε S : ℕ) : ℝ)⁻¹ ≤ (ε' / 48) * q := by nlinarith
    have h1 : (1 - ε' / 48) * q ≤ (levelCount α x_u i : ℝ) * (1 / 2 : ℝ) ^ h.val := by linarith
    have h2 : 1 + ε' / 48 ≤ (1 + ε' / 4) * (1 - ε' / 48) := by nlinarith
    have hq_nn : 0 ≤ q := by positivity
    have h3 : (1 + ε' / 48) * q ≤ (1 + ε' / 4) * ((1 - ε' / 48) * q) := by
      have := mul_le_mul_of_nonneg_right h2 hq_nn; linarith
    nlinarith

private theorem universalSymNorm_goodEvent_hits {n W m : ℕ} (hm : 1 ≤ m)
    {ε S : ℝ} (hε : 0 < ε)
    {s : List (Fin n)} (hs : s.length ≤ m)
    (ω : UniversalSymSeed n m ε S)
    (hgood_hh : ∀ (h : Fin (symLMax n m ε S + 1)) (r : Fin (symR n m ε S)),
      IsGoodHHSeedMasked (symMask n m ε S h (ω.nisan h r)) s (ω.hh h r).val)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (symK m ε))
    (hstar : Fin (symLMax n m ε S + 1)) (r : Fin (symR n m ε S))
    (hE :
      let f := windowFreqVec W s
      let x_u := shiftedVec (symAlpha ε) ω.shift f
      let x_safe := zeroOutCoords (boundaryStrip (symAlpha ε) (symQ ε) (symK m ε) f ω.shift) x_u
      let B_safe := levelSet (symAlpha ε) x_safe i
      let B_hi := Finset.univ.filter fun j : Fin n ↦ (symAlpha ε) ^ i ≤ |x_u j|
      let w : Fin n → ℕ := fun j ↦ ((activeWindow W s).count j) ^ 2
      let γ := symAlpha ε ^ (1 / (symQ ε : ℝ))
      let W_max := max 1 (Nat.floor (((symAlpha ε) ^ (i - 1) / γ ^ ω.shift.val) ^ 2))
      let Sset := nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n hstar.val
        (symNisanHnh n m ε S hstar) (ω.nisan hstar r)
      (∀ j ∈ B_hi, j ∉ Sset) ∧
      (B_safe.filter fun j ↦ j ∈ Sset).card = 1 ∧
      (∑ j ∈ Sset.filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤ W_max) :
    (acceptLevelBucket (symAlpha ε) ω.shift i (symHHOut n W m ε S ω s hstar r).1
      (symHHOut n W m ε S ω s hstar r).2).Nonempty := by
  classical
  set f := windowFreqVec W s
  set α := symAlpha ε
  set Q := symQ ε
  set K' := symK m ε
  set ν := symNu ε
  set x_u := shiftedVec α ω.shift f
  set x_safe := zeroOutCoords (boundaryStrip α Q K' f ω.shift) x_u
  set γ := α ^ (1 / (Q : ℝ))
  set B_safe := levelSet α x_safe i
  set B_hi := Finset.univ.filter fun j : Fin n ↦ α ^ i ≤ |x_u j|
  set w : Fin n → ℕ := fun j ↦ ((activeWindow W s).count j) ^ 2
  set W_max : ℕ := max 1 (Nat.floor ((α ^ (i - 1) / γ ^ ω.shift.val) ^ 2))
  set Sset := nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n hstar.val
    (symNisanHnh n m ε S hstar) (ω.nisan hstar r)
  set mask := symMask n m ε S hstar (ω.nisan hstar r)
  obtain ⟨hα1, _, _⟩ := symAlpha_bounds hε
  obtain ⟨hQ1, _, _⟩ := symQ_bounds hε
  obtain ⟨hν_pos, hν_le, hν_sγ, _⟩ := symNu_bounds hε
  obtain ⟨hKa, hKt, hKH⟩ := symParams_hh_caps (ε := ε) hm hs
  have hf_nn : ∀ j : Fin n, 0 ≤ f j := fun j ↦ by
    simp only [f, windowFreqVec_eq_freqVec, freqVec_apply]; exact Nat.cast_nonneg _
  obtain ⟨hnoHi, hcard1, hsumLo⟩ := hE
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hcard1
  have hj₀_mem : j₀ ∈ B_safe.filter (fun j ↦ j ∈ Sset) := by rw [hj₀_eq]; simp
  obtain ⟨hj0_safe, hj0_S⟩ := Finset.mem_filter.mp hj₀_mem
  have hj0_mask : mask j₀ = true := decide_eq_true hj0_S
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hj0_bounds := (mem_levelSet_iff (by omega)).mp hj0_safe
  have hj0_notE : j₀ ∉ boundaryStrip α Q K' f ω.shift := by
    intro hmem
    simp only [x_safe, zeroOutCoords_apply, hmem, ↓reduceIte, abs_zero] at hj0_bounds
    linarith [pow_pos (show 0 < α by linarith) (i - 1)]
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos (by linarith) _
  have hj0_fge : α ^ (i - 1) / γ ^ ω.shift.val ≤ f j₀ := by
    simp only [x_safe, zeroOutCoords_apply, hj0_notE, ↓reduceIte, x_u, shiftedVec_apply,
      abs_mul, abs_of_nonneg (hf_nn j₀)] at hj0_bounds
    rw [show |(α ^ (1 / (Q : ℝ))) ^ ω.shift.val| = γ ^ ω.shift.val from
      abs_of_pos (pow_pos hγ_pos _)] at hj0_bounds
    exact (div_le_iff₀' (pow_pos hγ_pos _)).mpr hj0_bounds.1
  have hj0_cnt_ge1 : 1 ≤ (activeWindow W s).count j₀ := by
    by_contra h0
    have hc0 : (activeWindow W s).count j₀ = 0 := by omega
    have hf0' : f j₀ = 0 := by
      simp only [f, windowFreqVec_eq_freqVec, freqVec_apply, hc0, Nat.cast_zero]
    have hpos : 0 < α ^ (i - 1) / γ ^ ω.shift.val :=
      div_pos (pow_pos (by linarith) _) (pow_pos hγ_pos _)
    linarith
  have hj0_sq_geW : (W_max : ℝ) ≤ (f j₀) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (f j₀) ^ 2 := by
      have : (1 : ℝ) ≤ f j₀ := by
        simp only [f, windowFreqVec_eq_freqVec, freqVec_apply]; exact_mod_cast hj0_cnt_ge1
      nlinarith
    have h2 : (Nat.floor ((α ^ (i - 1) / γ ^ ω.shift.val) ^ 2) : ℝ) ≤ (f j₀) ^ 2 :=
      (Nat.floor_le (sq_nonneg _)).trans
        (pow_le_pow_left₀ (div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hγ_pos.le _))
          hj0_fge 2)
    simp only [W_max, Nat.cast_max, Nat.cast_one, max_le_iff]
    exact ⟨h1, h2⟩
  have hnorm_sq : ‖freqVec ((activeWindow W s).filter mask)‖ ^ 2 ≤ 2 * (f j₀) ^ 2 := by
    rw [freqVec_norm_sq]
    have hterm_eq : ∀ j : Fin n,
        ((((activeWindow W s).filter mask).count j : ℝ) ^ 2) =
          if j ∈ Sset then (w j : ℝ) else 0 := by
      intro j
      by_cases hjS : j ∈ Sset
      · have hc := list_count_filter_eq_of_true (activeWindow W s) mask (decide_eq_true hjS)
        simp only [hjS, ↓reduceIte, hc, w, Nat.cast_pow]
      · have hc := list_count_filter_eq_zero_of_false (activeWindow W s) mask (decide_eq_false hjS)
        simp [hjS, hc]
    simp_rw [hterm_eq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hsub_S : Sset ⊆ insert j₀ (Sset.filter fun j ↦ j ∉ B_hi ∧ j ∉ B_safe) := by
      intro j hj
      by_cases hjB : j ∈ B_safe
      · have hj_in : j ∈ B_safe.filter (fun k ↦ k ∈ Sset) := Finset.mem_filter.mpr ⟨hjB, hj⟩
        rw [hj₀_eq, Finset.mem_singleton] at hj_in
        exact Finset.mem_insert.mpr (Or.inl hj_in)
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hj, fun hhi ↦ hnoHi j hhi hj, hjB⟩)
    calc ∑ j ∈ Sset, (w j : ℝ)
        ≤ ∑ j ∈ insert j₀ (Sset.filter fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), (w j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_S fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ (w j₀ : ℝ) + ∑ j ∈ Sset.filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), (w j : ℝ) := by
          by_cases hm' : j₀ ∈ Sset.filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe)
          · rw [Finset.insert_eq_of_mem hm']; linarith [Nat.cast_nonneg (α := ℝ) (w j₀)]
          · rw [Finset.sum_insert hm']
      _ ≤ (f j₀) ^ 2 + (W_max : ℝ) := by
          have hw0 : (w j₀ : ℝ) = (f j₀) ^ 2 := by
            simp [w, f, windowFreqVec_eq_freqVec, freqVec_apply]
          have hsum_r : (∑ j ∈ Sset.filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), (w j : ℝ)) ≤
              (W_max : ℝ) := by exact_mod_cast hsumLo
          linarith
      _ ≤ 2 * (f j₀) ^ 2 := by linarith
  have hj0_cnt_eq : (((activeWindow W s).filter mask).count j₀ : ℝ) = f j₀ := by
    simp only [f, windowFreqVec_eq_freqVec, freqVec_apply,
      list_count_filter_eq_of_true _ mask hj0_mask]
  have hj0_fpos : 0 < f j₀ := by
    simp only [f, windowFreqVec_eq_freqVec, freqVec_apply]; exact_mod_cast hj0_cnt_ge1
  have hnorm_pos : 0 < ‖freqVec ((activeWindow W s).filter mask)‖ := by
    have hle := PiLp.norm_apply_le (freqVec ((activeWindow W s).filter mask)) j₀
    rw [freqVec_apply, Real.norm_eq_abs, hj0_cnt_eq, abs_of_pos hj0_fpos] at hle
    exact lt_of_lt_of_le hj0_fpos hle
  have hheavy : (1 / 2 : ℝ) * ‖freqVec ((activeWindow W s).filter mask)‖ ≤
      (((activeWindow W s).filter mask).count j₀ : ℝ) := by
    rw [hj0_cnt_eq]
    have hsq : ((1 / 2 : ℝ) * ‖freqVec ((activeWindow W s).filter mask)‖) ^ 2 ≤ (f j₀) ^ 2 := by
      rw [mul_pow]; nlinarith
    nlinarith [norm_nonneg (freqVec ((activeWindow W s).filter mask))]
  have hhi := slidingWindowHHMasked_high_reported_and_accurate (W := W)
    (K_ams := symKams m) (K_T := symKT m)
    (by norm_num : (0 : ℝ) < 1 / 2) hν_pos (by linarith) (hgood_hh hstar r) hKa le_rfl
    hKt le_rfl hKH hnorm_pos
  have hj0_in_H : j₀ ∈ (symHHOut n W m ε S ω s hstar r).1 := hhi.1 j₀ hj0_mask hheavy
  have hj0_acc := (acceptLevelBucket_sandwich (K' := K') hQ1 hα1 hν_pos.le hν_sγ ω.shift hi
    hf_nn (fun j' hj' ↦ (universalSymNorm_hh_acc hm hε hs ω hgood_hh hstar r j' hj').2)).1
    j₀ hj0_safe hj0_in_H
  exact ⟨j₀, hj0_acc⟩

private theorem universalSymNorm_lower_hit_ge {n W m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {ε S : ℝ} (hε : 0 < ε) (hS : 1 ≤ S)
    (ℓ : SymmetricNorm n) (hSeff_ge : (mmc ℓ) ^ 2 ≤ symSeff n S)
    {s : List (Fin n)} (hs : s.length ≤ m)
    (ω : UniversalSymSeed n m ε S)
    (hf_bound : ∀ j : Fin n, windowFreqVec W s j ≠ 0 →
      1 ≤ |shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s) j| ∧
      |shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s) j| < (symAlpha ε) ^ (symK m ε))
    (hgood_u : (1 - symEps0 ε / 4) * ℓ (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s)) ≤
      ℓ (zeroOutCoords
        (boundaryStrip (symAlpha ε) (symQ ε) (symK m ε) (windowFreqVec W s) ω.shift)
        (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s))))
    (hgood_hh : ∀ (h : Fin (symLMax n m ε S + 1)) (r : Fin (symR n m ε S)),
      IsGoodHHSeedMasked (symMask n m ε S h (ω.nisan h r)) s (ω.hh h r).val)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (symK m ε))
    (hx_safe_pos : 0 < ℓ (levelVector (symAlpha ε) (symK m ε)
      (zeroOutCoords
        (boundaryStrip (symAlpha ε) (symQ ε) (symK m ε) (windowFreqVec W s) ω.shift)
        (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s)))))
    (hcontrib : IsContributingLevel ℓ (symAlpha ε) (symBeta0 m ε) (symK m ε)
      (zeroOutCoords
        (boundaryStrip (symAlpha ε) (symQ ε) (symK m ε) (windowFreqVec W s) ω.shift)
        (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s))) i)
    (hstar : Fin (symLMax n m ε S + 1))
    (hstar_lo : symTheta n m ε S / 2 <
      (levelCount (symAlpha ε) (zeroOutCoords
        (boundaryStrip (symAlpha ε) (symQ ε) (symK m ε) (windowFreqVec W s) ω.shift)
        (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s))) i : ℝ) * (1 / 2 : ℝ) ^ hstar.val)
    (hstar_hi :
      (levelCount (symAlpha ε) (zeroOutCoords
        (boundaryStrip (symAlpha ε) (symQ ε) (symK m ε) (windowFreqVec W s) ω.shift)
        (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s))) i : ℝ) * (1 / 2 : ℝ) ^ hstar.val ≤
        symTheta n m ε S)
    (hstar_bern :
      let f := windowFreqVec W s
      let x_u := shiftedVec (symAlpha ε) ω.shift f
      let x_safe := zeroOutCoords (boundaryStrip (symAlpha ε) (symQ ε) (symK m ε) f ω.shift) x_u
      let B_safe := levelSet (symAlpha ε) x_safe i
      let B_hi := Finset.univ.filter fun j : Fin n ↦ (symAlpha ε) ^ i ≤ |x_u j|
      let w : Fin n → ℕ := fun j ↦ ((activeWindow W s).count j) ^ 2
      let γ := symAlpha ε ^ (1 / (symQ ε : ℝ))
      let W_max := max 1 (Nat.floor (((symAlpha ε) ^ (i - 1) / γ ^ ω.shift.val) ^ 2))
      let E (z : BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) : Prop :=
        (∀ j ∈ B_hi, j ∉ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n hstar.val
          (symNisanHnh n m ε S hstar) z) ∧
        (B_safe.filter fun j ↦ j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S)
          n hstar.val (symNisanHnh n m ε S hstar) z).card = 1 ∧
        (∑ j ∈ (nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n hstar.val
          (symNisanHnh n m ε S hstar) z).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤ W_max
      let q : ℝ := (dens (Finset.univ.filter E) : ℝ)
      let avg : ℝ := (∑ r : Fin (symR n m ε S), if E (ω.nisan hstar r) then (1 : ℝ) else 0) /
        (symR n m ε S : ℝ)
      |avg - q| < (symEpsPrime ε / 48) * max q (symTheta n m ε S)) :
    symTheta n m ε S / 3 ≤
      iwHitAvg (symAlpha ε) ω.shift i (fun h' r ↦ (symHHOut n W m ε S ω s h' r).1)
        (fun h' r ↦ (symHHOut n W m ε S ω s h' r).2) hstar ∧
    (1 - symEpsPrime ε) * (1 + symEpsPrime ε / 4) *
      (levelCount (symAlpha ε) (zeroOutCoords
        (boundaryStrip (symAlpha ε) (symQ ε) (symK m ε) (windowFreqVec W s) ω.shift)
        (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s))) i : ℝ) *
      (1 / 2 : ℝ) ^ hstar.val ≤
      iwHitAvg (symAlpha ε) ω.shift i (fun h' r ↦ (symHHOut n W m ε S ω s h' r).1)
        (fun h' r ↦ (symHHOut n W m ε S ω s h' r).2) hstar := by
  classical
  set f := windowFreqVec W s
  set α := symAlpha ε
  set x_u := shiftedVec α ω.shift f
  set Q := symQ ε
  set K' := symK m ε
  set x_safe := zeroOutCoords (boundaryStrip α Q K' f ω.shift) x_u
  set γ := α ^ (1 / (Q : ℝ))
  set θ := symTheta n m ε S
  set ε' := symEpsPrime ε
  set R := symR n m ε S
  obtain ⟨hε0_pos, hε0_half, _⟩ := symEps0_bounds hε
  obtain ⟨hα1, hα2, _⟩ := symAlpha_bounds hε
  obtain ⟨hK2, _, _⟩ := symK_bounds hm hε
  obtain ⟨hβeff_pos, hβeff_le1⟩ := symBetaEff_bounds hn hm hε hS
  obtain ⟨hθ_pos, _, hθ_prod⟩ := symTheta_bounds hn hm hε hS
  have hd_le : ((2 ^ symNisanD n m ε S : ℕ) : ℝ)⁻¹ ≤ (ε' / 48) * θ := symNisanD_bound hn hm hε hS
  have hε'_pos : 0 < ε' := by dsimp only [ε']; rw [symEpsPrime_eq]; positivity
  have hR_pos : (0 : ℝ) < (R : ℝ) := by dsimp only [R]; rw [symR_eq]; positivity
  have hβ0_pos : 0 < symBeta0 m ε := by rw [symBeta0_eq]; positivity
  have hf_nn : ∀ j : Fin n, 0 ≤ f j := fun j ↦ by
    simp only [f, windowFreqVec_eq_freqVec, freqVec_apply]; exact Nat.cast_nonneg _
  obtain ⟨_, hcnt_full⟩ := safe_contributing_count_full ℓ hα1 hα2 (by linarith) hβ0_pos
    hSeff_ge (by omega : 1 ≤ K') ω.shift hf_bound hgood_u hi hx_safe_pos hcontrib
  have hwt_full := safe_contributing_weight_full ℓ hα1 hα2 (by linarith) hβ0_pos hSeff_ge
    (by omega : 1 ≤ K') ω.shift hf_nn hf_bound hgood_u hi hx_safe_pos hcontrib
  set B_safe := levelSet α x_safe i
  set B_hi := Finset.univ.filter fun j : Fin n ↦ α ^ i ≤ |x_u j|
  set w : Fin n → ℕ := fun j ↦ ((activeWindow W s).count j) ^ 2
  set W_max : ℕ := max 1 (Nat.floor ((α ^ (i - 1) / γ ^ ω.shift.val) ^ 2))
  let E (z : BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) : Prop :=
    (∀ j ∈ B_hi, j ∉ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n hstar.val
      (symNisanHnh n m ε S hstar) z) ∧
    (B_safe.filter fun j ↦ j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S)
      n hstar.val (symNisanHnh n m ε S hstar) z).card = 1 ∧
    (∑ j ∈ (nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n hstar.val
      (symNisanHnh n m ε S hstar) z).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤ W_max
  set q : ℝ := (dens (Finset.univ.filter E) : ℝ)
  set avg : ℝ := (∑ r : Fin R, if E (ω.nisan hstar r) then (1 : ℝ) else 0) / (R : ℝ)
  have havg_le_hit : avg ≤ iwHitAvg α ω.shift i (fun h' r ↦ (symHHOut n W m ε S ω s h' r).1)
      (fun h' r ↦ (symHHOut n W m ε S ω s h' r).2) hstar := by
    rw [iwHitAvg_eq]; dsimp only [avg]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ ?_) hR_pos.le
    split_ifs with hE hA
    · exact le_rfl
    · exact False.elim (hA (universalSymNorm_goodEvent_hits hm hε hs ω hgood_hh hi hstar r hE))
    · norm_num
    · exact le_rfl
  have hdisj_safe_hi : Disjoint B_safe B_hi := by
    refine Finset.disjoint_left.mpr fun j hjS hjH ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hlt := ((mem_levelSet_iff (by omega)).mp hjS).2
    have hge := (Finset.mem_filter.mp hjH).2
    have hnotE : j ∉ boundaryStrip α Q K' f ω.shift := by
      intro hmem
      have h1 := ((mem_levelSet_iff (by omega)).mp hjS).1
      simp only [x_safe, zeroOutCoords_apply, hmem, ↓reduceIte, abs_zero] at h1
      linarith [pow_pos (show 0 < α by linarith) (i - 1)]
    simp only [x_safe, zeroOutCoords_apply, hnotE, ↓reduceIte] at hlt
    linarith
  have hε'_le : ε' ≤ 1 / 16 := by dsimp only [ε']; rw [symEpsPrime_eq]; linarith
  have h_hi_cond : (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ hstar.val ≤ symDeltaSub ε := by
    have hcnt' : symBetaEff n m ε S * (B_hi.card : ℝ) ≤ (levelCount α x_safe i : ℝ) := hcnt_full
    have h1 : symBetaEff n m ε S * ((B_hi.card : ℝ) * (1 / 2 : ℝ) ^ hstar.val) ≤
        (levelCount α x_safe i : ℝ) * (1 / 2 : ℝ) ^ hstar.val := by
      have := mul_le_mul_of_nonneg_right hcnt'
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hstar.val)
      linarith
    exact le_of_mul_le_mul_left (by linarith [h1.trans (hstar_hi.trans hθ_prod)]) hβeff_pos
  have h_dup_cond : (B_safe.card : ℝ) * (1 / 2 : ℝ) ^ hstar.val ≤ symDeltaSub ε := by
    have h1 : (B_safe.card : ℝ) * (1 / 2 : ℝ) ^ hstar.val ≤ symDeltaSub ε * symBetaEff n m ε S :=
      by simpa [B_safe, levelCount_eq] using hstar_hi.trans hθ_prod
    exact h1.trans (mul_le_of_le_one_right (by rw [symDeltaSub_eq]; positivity) hβeff_le1)
  have h_lo_cond :
      (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ B_hi), (w j : ℝ)) * (1 / 2 : ℝ) ^ hstar.val ≤
        symDeltaSub ε * (W_max : ℝ) := by
    have hw_eq : ∀ j : Fin n, (w j : ℝ) = (f j) ^ 2 := fun j ↦ by
      simp [w, f, windowFreqVec_eq_freqVec, freqVec_apply]
    simp_rw [hw_eq]
    have hwt' : symBetaEff n m ε S * (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ B_hi), (f j) ^ 2) ≤
        (levelCount α x_safe i : ℝ) * (W_max : ℝ) := hwt_full
    have h1 : symBetaEff n m ε S *
        ((∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ B_hi), (f j) ^ 2) * (1 / 2 : ℝ) ^ hstar.val) ≤
        ((levelCount α x_safe i : ℝ) * (1 / 2 : ℝ) ^ hstar.val) * (W_max : ℝ) := by
      have := mul_le_mul_of_nonneg_right hwt'
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hstar.val)
      linarith
    have h2 : ((levelCount α x_safe i : ℝ) * (1 / 2 : ℝ) ^ hstar.val) * (W_max : ℝ) ≤
        (symDeltaSub ε * symBetaEff n m ε S) * (W_max : ℝ) :=
      mul_le_mul_of_nonneg_right (hstar_hi.trans hθ_prod) (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_left (by linarith [h1.trans h2]) hβeff_pos
  have hq_ge : (1 - 3 * symDeltaSub ε) * (levelCount α x_safe i : ℝ) * (1 / 2 : ℝ) ^ hstar.val -
      ((2 ^ symNisanD n m ε S : ℕ) : ℝ)⁻¹ ≤ q := by
    have ha12 := (symNisanA_bound hm hε rfl ω.shift hi).2
    have hgood_nis := dens_nisanSubsample_good_ge (k_prg := symNisanK n m ε S) (a := symNisanA m)
      (d := symNisanD n m ε S) B_safe B_hi hdisj_safe_hi w (le_max_left 1 _) ha12
      (symNisanHnh n m ε S hstar) h_hi_cond h_dup_cond h_lo_cond
    rw [levelCount_eq]
    convert hgood_nis using 2
    congr 1
  have hq_le_2θ : q ≤ 2 * θ := by
    have hsub : Finset.univ.filter E ⊆ Finset.univ.filter (fun z ↦
        ∃ j ∈ B_safe, j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n hstar.val
          (symNisanHnh n m ε S hstar) z) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨_, hcard1, _⟩ := hz
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (hcard1 ▸ Nat.zero_lt_one)
      exact ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
    have h1 : q ≤ (dens (Finset.univ.filter fun z ↦
        ∃ j ∈ B_safe, j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n hstar.val
          (symNisanHnh n m ε S hstar) z) : ℝ) := NNRat.cast_le.mpr (Finset.dens_mono hsub)
    have h2 : (dens (Finset.univ.filter fun z ↦
        ∃ j ∈ B_safe, j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n hstar.val
          (symNisanHnh n m ε S hstar) z) : ℝ) ≤
        (levelCount α x_safe i : ℝ) * (1 / 2 : ℝ) ^ hstar.val +
          ((2 ^ symNisanD n m ε S : ℕ) : ℝ)⁻¹ := by
      have hd_nis := dens_nisanSubsample_hit_le (k_prg := symNisanK n m ε S) (a := symNisanA m)
        (d := symNisanD n m ε S) (symNisanA_bound hm hε rfl ω.shift hi).1
        (symNisanHnh n m ε S hstar) B_safe
      rw [levelCount_eq]
      convert hd_nis using 2
      congr 1
    have h3 := h1.trans h2
    have h4 : ((2 ^ symNisanD n m ε S : ℕ) : ℝ)⁻¹ ≤ θ :=
      hd_le.trans (by
        have h := mul_le_mul_of_nonneg_right (show ε' / 48 ≤ 1 by linarith only [hε'_le]) hθ_pos.le
        linarith only [h])
    linarith only [h3, hstar_hi, h4]
  have hmax_le : max q θ ≤ 2 * θ := max_le hq_le_2θ (by linarith only [hθ_pos])
  have hbern_lo := (abs_lt.mp hstar_bern).1
  have havg_ge_final : (1 - ε' / 2) * (levelCount α x_safe i : ℝ) * (1 / 2 : ℝ) ^ hstar.val ≤
      iwHitAvg α ω.shift i (fun h' r ↦ (symHHOut n W m ε S ω s h' r).1)
        (fun h' r ↦ (symHHOut n W m ε S ω s h' r).2) hstar := by
    have hδsub_eq : symDeltaSub ε = ε' / 8 := by
      dsimp only [ε']; rw [symDeltaSub_eq, symEpsPrime_eq]; ring
    set p_safe : ℝ := (levelCount α x_safe i : ℝ) * (1 / 2 : ℝ) ^ hstar.val
    have hθ_lt_2p : θ ≤ 2 * p_safe := by linarith only [hstar_lo]
    have hd_scaled : ((2 ^ symNisanD n m ε S : ℕ) : ℝ)⁻¹ ≤ (ε' / 24) * p_safe :=
      hd_le.trans (by
        have h := mul_le_mul_of_nonneg_left hθ_lt_2p (show 0 ≤ ε' / 48 by positivity)
        linarith only [h])
    have hm_scaled : (ε' / 48) * max q θ ≤ (ε' / 12) * p_safe := by
      have h1 := mul_le_mul_of_nonneg_left hmax_le (show 0 ≤ ε' / 48 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hθ_lt_2p (show 0 ≤ ε' / 24 by positivity)
      linarith only [h1, h2]
    have hq_ge' : (1 - 3 * (ε' / 8)) * p_safe - ((2 ^ symNisanD n m ε S : ℕ) : ℝ)⁻¹ ≤ q := by
      simpa only [hδsub_eq, p_safe, mul_assoc] using hq_ge
    have hbern_lo' : q - (ε' / 48) * max q θ < avg := by
      have h1 : -((ε' / 48) * max q θ) < avg - q := hbern_lo
      linarith only [h1]
    have hgoal : (1 - ε' / 2) * p_safe ≤ iwHitAvg α ω.shift i
        (fun h' r ↦ (symHHOut n W m ε S ω s h' r).1)
        (fun h' r ↦ (symHHOut n W m ε S ω s h' r).2) hstar := by
      linarith only [havg_le_hit, hbern_lo', hq_ge', hd_scaled, hm_scaled]
    simpa only [p_safe, mul_assoc] using hgoal
  refine ⟨?_, ?_⟩
  · have h1 : (1 - ε' / 2) * (θ / 2) ≤ (1 - ε' / 2) * ((levelCount α x_safe i : ℝ) *
        (1 / 2 : ℝ) ^ hstar.val) :=
      mul_le_mul_of_nonneg_left hstar_lo.le (by linarith only [hε'_le])
    have h2 : θ / 3 ≤ (1 - ε' / 2) * (θ / 2) := by
      have := mul_le_mul_of_nonneg_right (show (2 / 3 : ℝ) ≤ 1 - ε' / 2 by linarith only [hε'_le])
        (show 0 ≤ θ / 2 by linarith only [hθ_pos])
      linarith only [this]
    linarith only [havg_ge_final, h1, h2]
  · have hcoef : (1 - ε') * (1 + ε' / 4) ≤ 1 - ε' / 2 := by
      have hsq : 0 ≤ ε' ^ 2 := sq_nonneg ε'
      have hmul : (1 - ε') * (1 + ε' / 4) = 1 - 3 * ε' / 4 - ε' ^ 2 / 4 := by ring
      linarith only [hmul, hsq, hε'_pos]
    have hpos : 0 ≤ (levelCount α x_safe i : ℝ) * (1 / 2 : ℝ) ^ hstar.val := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcoef hpos
    linarith only [hmul, havg_ge_final]

/-! ### Deterministic correctness on good seeds -/

private theorem universalSymNorm_correct_of_good {n W m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {ε S : ℝ} (hε : 0 < ε) (hS : 1 ≤ S)
    (ℓ : SymmetricNorm n) (hℓ : mmc ℓ ≤ Real.sqrt S)
    {s : List (Fin n)} (hs : s.length ≤ m)
    (ω : UniversalSymSeed n m ε S)
    (hgood_u : (1 - symEps0 ε / 4) * ℓ (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s)) ≤
      ℓ (zeroOutCoords
        (boundaryStrip (symAlpha ε) (symQ ε) (symK m ε) (windowFreqVec W s) ω.shift)
        (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s))))
    (hgood_hh : ∀ (h : Fin (symLMax n m ε S + 1)) (r : Fin (symR n m ε S)),
      IsGoodHHSeedMasked (symMask n m ε S h (ω.nisan h r)) s (ω.hh h r).val)
    (hgood_up : ∀ i ∈ Finset.Icc 1 (symK m ε), ∀ h : Fin (symLMax n m ε S + 1),
      let A := levelSet (symAlpha ε) (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s)) i
      let E (z : BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) : Prop :=
        ∃ j ∈ A, j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n h.val
          (symNisanHnh n m ε S h) z
      let q : ℝ := (dens (Finset.univ.filter E) : ℝ)
      let avg : ℝ := (∑ r : Fin (symR n m ε S), if E (ω.nisan h r) then (1 : ℝ) else 0) /
        (symR n m ε S : ℝ)
      |avg - q| < (symEpsPrime ε / 48) * max q (symTheta n m ε S))
    (hgood_lo : ∀ i ∈ Finset.Icc 1 (symK m ε),
      IsContributingLevel ℓ (symAlpha ε) (symBeta0 m ε) (symK m ε)
        (zeroOutCoords
          (boundaryStrip (symAlpha ε) (symQ ε) (symK m ε) (windowFreqVec W s) ω.shift)
          (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s))) i →
      0 < ℓ (levelVector (symAlpha ε) (symK m ε)
        (zeroOutCoords
          (boundaryStrip (symAlpha ε) (symQ ε) (symK m ε) (windowFreqVec W s) ω.shift)
          (shiftedVec (symAlpha ε) ω.shift (windowFreqVec W s)))) →
      ∃ h : Fin (symLMax n m ε S + 1),
        let f := windowFreqVec W s
        let x_u := shiftedVec (symAlpha ε) ω.shift f
        let x_safe := zeroOutCoords (boundaryStrip (symAlpha ε) (symQ ε) (symK m ε) f ω.shift) x_u
        let B_safe := levelSet (symAlpha ε) x_safe i
        let B_hi := Finset.univ.filter fun j : Fin n ↦ (symAlpha ε) ^ i ≤ |x_u j|
        let w : Fin n → ℕ := fun j ↦ ((activeWindow W s).count j) ^ 2
        let γ := symAlpha ε ^ (1 / (symQ ε : ℝ))
        let W_max := max 1 (Nat.floor (((symAlpha ε) ^ (i - 1) / γ ^ ω.shift.val) ^ 2))
        let E (z : BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) : Prop :=
          (∀ j ∈ B_hi, j ∉ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n h.val
            (symNisanHnh n m ε S h) z) ∧
          (B_safe.filter fun j ↦ j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S)
            n h.val (symNisanHnh n m ε S h) z).card = 1 ∧
          (∑ j ∈ (nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n h.val
            (symNisanHnh n m ε S h) z).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤ W_max
        let q : ℝ := (dens (Finset.univ.filter E) : ℝ)
        let avg : ℝ := (∑ r : Fin (symR n m ε S), if E (ω.nisan h r) then (1 : ℝ) else 0) /
          (symR n m ε S : ℝ)
        symTheta n m ε S / 2 < (levelCount (symAlpha ε) x_safe i : ℝ) * (1 / 2 : ℝ) ^ h.val ∧
        (levelCount (symAlpha ε) x_safe i : ℝ) * (1 / 2 : ℝ) ^ h.val ≤ symTheta n m ε S ∧
        |avg - q| < (symEpsPrime ε / 48) * max q (symTheta n m ε S)) :
    let out := (universalSymNormAlg n W m ε S ω).run s ℓ
    ℓ (windowFreqVec W s) ≤ out ∧ out ≤ (1 + ε) * ℓ (windowFreqVec W s) := by
  classical
  set f := windowFreqVec W s
  set ε₀ := symEps0 ε
  set α := symAlpha ε
  set Q := symQ ε
  set K' := symK m ε
  set θ := symTheta n m ε S
  set ε' := symEpsPrime ε
  set ν := symNu ε
  set L_max := symLMax n m ε S
  set R := symR n m ε S
  set x_u := shiftedVec α ω.shift f
  set x_safe := zeroOutCoords (boundaryStrip α Q K' f ω.shift) x_u
  set γ := α ^ (1 / (Q : ℝ))
  obtain ⟨hε0_pos, hε0_half, hε0_le⟩ := symEps0_bounds hε
  obtain ⟨hα1, hα2, _⟩ := symAlpha_bounds hε
  obtain ⟨hQ1, _, _⟩ := symQ_bounds hε
  obtain ⟨hK2, hK_gt, _⟩ := symK_bounds hm hε
  obtain ⟨hθ_pos, _, _⟩ := symTheta_bounds hn hm hε hS
  have hε'_pos : 0 < ε' := by dsimp only [ε']; rw [symEpsPrime_eq]; positivity
  let H : Fin (L_max + 1) → Fin R → Finset (Fin n) := fun h r ↦ (symHHOut n W m ε S ω s h r).1
  let est : Fin (L_max + 1) → Fin R → Fin n → ℝ := fun h r ↦ (symHHOut n W m ε S ω s h r).2
  have hout_eq : (universalSymNormAlg n W m ε S ω).run s ℓ =
      (1 / (1 - ε₀)) * estimateFromHH (K' := K') ℓ α θ ε' ω.shift H est := by
    change (1 / (1 - ε₀)) * estimateFromHH (K' := K') ℓ α θ ε' ω.shift
      (fun h r ↦ ((slidingWindowHHAlgMasked n W (1 / 2) ν (symRhh n m ε S) (symKams m) (symKT m)
        (symKH m ε) (symMask n m ε S h (ω.nisan h r)) (ω.hh h r).val).output
        ((universalSymNormAlg n W m ε S ω).state s h r)).1)
      (fun h r ↦ ((slidingWindowHHAlgMasked n W (1 / 2) ν (symRhh n m ε S) (symKams m) (symKT m)
        (symKH m ε) (symMask n m ε S h (ω.nisan h r)) (ω.hh h r).val).output
        ((universalSymNormAlg n W m ε S ω).state s h r)).2) = _
    simp_rw [state_universalSymNormAlg]
    rfl
  have hf_nn : ∀ j : Fin n, 0 ≤ f j := fun j ↦ by
    simp only [f, windowFreqVec_eq_freqVec, freqVec_apply]; exact Nat.cast_nonneg _
  have hf_bound : ∀ j : Fin n, f j ≠ 0 → 1 ≤ |x_u j| ∧ |x_u j| < α ^ K' := by
    intro j hj
    have hcnt_pos : 1 ≤ (activeWindow W s).count j := by
      by_contra h0
      have hc0 : (activeWindow W s).count j = 0 := by omega
      apply hj; simp only [f, windowFreqVec_eq_freqVec, freqVec_apply, hc0, Nat.cast_zero]
    have hcnt_le : (activeWindow W s).count j ≤ m := by
      have h1 : (activeWindow W s).count j ≤ (activeWindow W s).length := List.count_le_length
      have h2 : (activeWindow W s).length ≤ s.length := by
        rw [activeWindow_eq_drop, List.length_drop]; omega
      omega
    have hfj_ge1 : (1 : ℝ) ≤ f j := by
      simp only [f, windowFreqVec_eq_freqVec, freqVec_apply]; exact_mod_cast hcnt_pos
    have hfj_lem : f j ≤ (m : ℝ) := by
      simp only [f, windowFreqVec_eq_freqVec, freqVec_apply]; exact_mod_cast hcnt_le
    have hγ_pos : 0 < γ := Real.rpow_pos_of_pos (by linarith) _
    have hγu_ge1 : 1 ≤ γ ^ ω.shift.val := one_le_pow₀ (Real.one_le_rpow hα1.le (by positivity))
    have hγu_lt : γ ^ ω.shift.val < α := by
      have hpow : γ ^ Q = α := by
        dsimp only [γ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ α),
          one_div_mul_cancel (Nat.cast_pos.mpr hQ1).ne', Real.rpow_one]
      exact (pow_lt_pow_right₀ (Real.one_lt_rpow hα1 (by positivity)) ω.shift.isLt).trans_eq hpow
    rw [shiftedVec_apply, abs_mul, abs_of_pos (pow_pos hγ_pos _), abs_of_nonneg (hf_nn j)]
    refine ⟨by nlinarith, ?_⟩
    have hpowK : α ^ K' = α * α ^ (K' - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ K')]
    have h1 : γ ^ ω.shift.val * f j < α * (2 * (m : ℝ)) := by nlinarith
    have h2 : α * (2 * (m : ℝ)) < α * α ^ (K' - 1) := mul_lt_mul_of_pos_left hK_gt (by linarith)
    linarith
  by_cases hf0 : f = 0
  · have hH_empty : ∀ h r, H h r = ∅ := by
      intro h r
      ext j; simp only [Finset.notMem_empty, iff_false]
      intro hj
      obtain ⟨_, hest_le, _⟩ := universalSymNorm_hh_acc hm hε hs ω hgood_hh h r j hj
      have hf_j0 : windowFreqVec W s j = 0 := by rw [show windowFreqVec W s = f from rfl, hf0]; simp
      rw [hf_j0] at hest_le
      dsimp only [symHHOut] at hest_le
      have hmem := (mem_slidingWindowHHAlgMasked_run_fst_iff
        (W := W) (η := 1 / 2) (ν := ν) (r := symRhh n m ε S) (K_ams := symKams m)
        (K_T := symKT m) (K_H := symKH m ε) (symMask n m ε S h (ω.nisan h r))
        (ω.hh h r).val s j).mp hj
      linarith [hmem.1]
    have hb0 : ∀ i, iwCountEst α θ ε' ω.shift H est i = 0 :=
      iwCountEst_eq_zero_of_empty hθ_pos ω.shift H est hH_empty
    have hV0 : levelVectorOfCounts n α K' (iwCountEst α θ ε' ω.shift H est) = 0 := by
      ext idx
      simp [levelVectorOfCounts_apply, hb0]
    rw [hout_eq, estimateFromHH_eq, hV0, hf0, ℓ.map_zero, mul_zero, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hupper_all : ∀ i ∈ Finset.Icc 1 K', ∀ h : Fin (L_max + 1),
      θ / 3 ≤ iwHitAvg α ω.shift i H est h →
      iwHitAvg α ω.shift i H est h ≤
        (1 + ε' / 4) * (levelCount α x_u i : ℝ) * (1 / 2 : ℝ) ^ h.val :=
    fun i hi h hact ↦ universalSymNorm_upper_hit_le hn hm hε hS hs ω hgood_hh hi h (hgood_up i hi h)
      hact
  have hb_le : ∀ i ∈ Finset.Icc 1 K', iwCountEst α θ ε' ω.shift H est i ≤ levelCount α x_u i :=
    fun i hi ↦ iwCountEst_le hε'_pos ω.shift i H est (hupper_all i hi)
  have hSeff_ge : (mmc ℓ) ^ 2 ≤ symSeff n S := by
    refine le_min ?_ (pow_le_pow_left₀ (zero_le_one.trans (one_le_mmc ℓ))
      (mmc_le_dim (by omega) ℓ) 2)
    have h1 := pow_le_pow_left₀ (zero_le_one.trans (one_le_mmc ℓ)) hℓ 2
    rwa [Real.sq_sqrt (by linarith)] at h1
  have hx_safe_pos : 0 < ℓ (levelVector α K' x_safe) := by
    have hxu_pos : 0 < ℓ x_u := by
      rw [norm_shiftedVec ℓ hα1]
      exact mul_pos (pow_pos (Real.rpow_pos_of_pos (by linarith) _) _) (ℓ.apply_pos_of_ne_zero hf0)
    have hxs_pos : 0 < ℓ x_safe := lt_of_lt_of_le (by nlinarith) hgood_u
    have hx_safe_bdd : ∀ j : Fin n, x_safe j ≠ 0 → 1 ≤ |x_safe j| ∧ |x_safe j| < α ^ K' := by
      intro j hj
      simp only [x_safe, zeroOutCoords_apply] at hj ⊢
      by_cases hmem : j ∈ boundaryStrip α Q K' f ω.shift
      · simp [hmem] at hj
      · simp only [hmem, ↓reduceIte] at hj ⊢
        exact hf_bound j fun h0 ↦ hj (by simp [x_u, shiftedVec_apply, h0])
    exact lt_of_lt_of_le hxs_pos (norm_levelVector_sandwich ℓ hα1 (x := x_safe) hx_safe_bdd).1
  have hb_ge : ∀ i ∈ Finset.Icc 1 K', IsContributingLevel ℓ α (ε₀ / (8 * (K' : ℝ))) K' x_safe i →
      (1 - ε') * (levelCount α x_safe i : ℝ) ≤ (iwCountEst α θ ε' ω.shift H est i : ℝ) := by
    intro i hi hcontrib
    obtain ⟨hstar, hstar_lo, hstar_hi, hstar_bern⟩ := hgood_lo i hi hcontrib hx_safe_pos
    have hlow := universalSymNorm_lower_hit_ge hn hm hε hS ℓ hSeff_ge hs ω hf_bound hgood_u hgood_hh
      hi hx_safe_pos hcontrib hstar hstar_lo hstar_hi hstar_bern
    exact (iw_sketch_level_counts hε'_pos ω.shift i H est (b_full := levelCount α x_u i)
      (b_safe := levelCount α x_safe i) (hupper_all i hi) ⟨hstar, hlow.1, hlow.2⟩).2
  have happrox := estimateFromHH_approx (by omega : 1 ≤ K') ℓ hε0_pos (by linarith) hα1
    (by linarith) hε'_pos.le (by dsimp only [ε']; rw [symEpsPrime_eq]) ω.shift hf_bound
    hgood_u H est hb_le hb_ge
  rw [hout_eq]
  have h1m_pos : 0 < 1 - ε₀ := by linarith
  constructor
  · rw [one_div, le_inv_mul_iff₀ h1m_pos]; linarith [happrox.1]
  · rw [one_div, inv_mul_le_iff₀ h1m_pos]
    have hpoly : 1 ≤ (1 - ε₀) * (1 + ε) := by nlinarith
    have := mul_le_mul_of_nonneg_right hpoly (ℓ.apply_nonneg f)
    linarith [happrox.2]

/-! ### Seed-space density bounds and 3-way finite Fubini -/

private theorem dens_eval_at_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] [Nonempty α] (i₀ : ι) (S : Finset α)
    [DecidablePred fun f : ι → α ↦ f i₀ ∈ S] :
    (dens (Finset.univ.filter fun f : ι → α ↦ f i₀ ∈ S) : ℝ) = (dens S : ℝ) := by
  classical
  have hfilt : (Finset.univ.filter fun f : ι → α ↦ f i₀ ∈ S) =
      Fintype.piFinset fun i : ι ↦ if i = i₀ then S else Finset.univ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf i; by_cases h : i = i₀
      · subst h; simpa using hf
      · simp [h]
    · intro hf; simpa using hf i₀
  rw [hfilt, Finset.nnratCast_dens, Finset.nnratCast_dens, Fintype.card_piFinset, Fintype.card_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte]
  have hprod : (∏ x ∈ Finset.univ.erase i₀, (if x = i₀ then S else Finset.univ).card) =
      ∏ _x ∈ Finset.univ.erase i₀, Fintype.card α := by
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    simp [(Finset.mem_erase.mp hx).1]
  rw [hprod, Nat.cast_mul, Nat.cast_mul]
  have hne : ((∏ _x ∈ Finset.univ.erase i₀, Fintype.card α : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun _ _ ↦ Fintype.card_pos).ne'
  exact mul_div_mul_right _ _ hne

private theorem dens_union_le_add {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α) :
    (dens (A ∪ B) : ℝ) ≤ (dens A : ℝ) + (dens B : ℝ) := by
  simp only [Finset.nnratCast_dens, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le A B) (Nat.cast_nonneg _)

private theorem dens_biUnion_le_sum {α ι : Type*} [Fintype α] [DecidableEq α] (I : Finset ι)
    (F : ι → Finset α) :
    (dens (I.biUnion F) : ℝ) ≤ ∑ x ∈ I, (dens (F x) : ℝ) := by
  simp only [Finset.nnratCast_dens, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) (Nat.cast_nonneg _)

private theorem dens_triple_union_le {α₁ α₂ α₃ β : Type*}
    [Fintype α₁] [Nonempty α₁] [Fintype α₂] [Nonempty α₂] [Fintype α₃] [Nonempty α₃]
    [Fintype β] (e : β ≃ α₁ × α₂ × α₃)
    (B₁ : Finset α₁) (B₂ : α₁ → Finset α₂) (B₃ : α₂ → Finset α₃)
    (h1 : (dens B₁ : ℝ) ≤ 1 / 12)
    (h2 : ∀ u, (dens (B₂ u) : ℝ) ≤ 1 / 12)
    (h3 : ∀ z, (dens (B₃ z) : ℝ) ≤ 1 / 12)
    [DecidablePred fun ω : β ↦
      (e ω).1 ∈ B₁ ∨ (e ω).2.1 ∈ B₂ (e ω).1 ∨ (e ω).2.2 ∈ B₃ (e ω).2.1] :
    (dens (Finset.univ.filter fun ω : β ↦
      (e ω).1 ∈ B₁ ∨ (e ω).2.1 ∈ B₂ (e ω).1 ∨ (e ω).2.2 ∈ B₃ (e ω).2.1) : ℝ) ≤ 1 / 4 := by
  classical
  let BadProd : Finset (α₁ × α₂ × α₃) := Finset.univ.filter fun p ↦
    p.1 ∈ B₁ ∨ p.2.1 ∈ B₂ p.1 ∨ p.2.2 ∈ B₃ p.2.1
  have hcard_eq : (Finset.univ.filter fun ω : β ↦
      (e ω).1 ∈ B₁ ∨ (e ω).2.1 ∈ B₂ (e ω).1 ∨ (e ω).2.2 ∈ B₃ (e ω).2.1).card = BadProd.card :=
    Finset.card_bij (fun ω _ ↦ e ω)
      (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun p hp ↦ ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hp).2⟩, e.apply_symm_apply p⟩)
  have htot_eq : Fintype.card β = Fintype.card α₁ * (Fintype.card α₂ * Fintype.card α₃) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
  have hnat : BadProd.card ≤
      B₁.card * Fintype.card α₂ * Fintype.card α₃ +
      (∑ u : α₁, (B₂ u).card) * Fintype.card α₃ +
      Fintype.card α₁ * (∑ z : α₂, (B₃ z).card) := by
    have hsub : BadProd ⊆ (B₁ ×ˢ (Finset.univ : Finset (α₂ × α₃))) ∪
        ((Finset.univ : Finset α₁).biUnion fun u ↦
          ({u} : Finset α₁) ×ˢ (B₂ u ×ˢ (Finset.univ : Finset α₃))) ∪
        ((Finset.univ : Finset α₂).biUnion fun z ↦
          (Finset.univ : Finset α₁) ×ˢ (({z} : Finset α₂) ×ˢ B₃ z)) := by
      intro p hp
      simp only [BadProd, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
            Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
              Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩⟩⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p.2.1, Finset.mem_univ _,
            Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, h⟩⟩⟩)
    calc BadProd.card
        ≤ ((B₁ ×ˢ (Finset.univ : Finset (α₂ × α₃))) ∪
            ((Finset.univ : Finset α₁).biUnion fun u ↦
              ({u} : Finset α₁) ×ˢ (B₂ u ×ˢ (Finset.univ : Finset α₃))) ∪
            ((Finset.univ : Finset α₂).biUnion fun z ↦
              (Finset.univ : Finset α₁) ×ˢ (({z} : Finset α₂) ×ˢ B₃ z))).card :=
          Finset.card_le_card hsub
      _ ≤ (B₁ ×ˢ (Finset.univ : Finset (α₂ × α₃))).card +
            ((Finset.univ : Finset α₁).biUnion fun u ↦
              ({u} : Finset α₁) ×ˢ (B₂ u ×ˢ (Finset.univ : Finset α₃))).card +
            ((Finset.univ : Finset α₂).biUnion fun z ↦
              (Finset.univ : Finset α₁) ×ˢ (({z} : Finset α₂) ×ˢ B₃ z)).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ B₁.card * Fintype.card α₂ * Fintype.card α₃ +
            (∑ u : α₁, (B₂ u).card) * Fintype.card α₃ +
            Fintype.card α₁ * (∑ z : α₂, (B₃ z).card) := by
          gcongr
          · simp [Finset.card_product, Fintype.card_prod, mul_assoc]
          · exact Finset.card_biUnion_le.trans (by simp [Finset.card_product, Finset.sum_mul])
          · exact Finset.card_biUnion_le.trans (by simp [Finset.card_product, Finset.mul_sum])
  have hc1 : (0 : ℝ) < (Fintype.card α₁ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc2 : (0 : ℝ) < (Fintype.card α₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc3 : (0 : ℝ) < (Fintype.card α₃ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.nnratCast_dens, hcard_eq, htot_eq, Nat.cast_mul, Nat.cast_mul,
    div_le_iff₀ (by positivity)]
  have hb1 : (B₁.card : ℝ) ≤ (1 / 12 : ℝ) * (Fintype.card α₁ : ℝ) := by
    rw [Finset.nnratCast_dens, div_le_iff₀ hc1] at h1; exact h1
  have hsum2 : (∑ u : α₁, ((B₂ u).card : ℝ)) ≤
      (1 / 12 : ℝ) * (Fintype.card α₁ : ℝ) * (Fintype.card α₂ : ℝ) := by
    calc ∑ u : α₁, ((B₂ u).card : ℝ)
        ≤ ∑ _u : α₁, ((1 / 12 : ℝ) * (Fintype.card α₂ : ℝ)) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have hu := h2 u; rw [Finset.nnratCast_dens, div_le_iff₀ hc2] at hu; exact hu
      _ = (1 / 12 : ℝ) * (Fintype.card α₁ : ℝ) * (Fintype.card α₂ : ℝ) := by
          simp [Finset.sum_const]; ring
  have hsum3 : (∑ z : α₂, ((B₃ z).card : ℝ)) ≤
      (1 / 12 : ℝ) * (Fintype.card α₂ : ℝ) * (Fintype.card α₃ : ℝ) := by
    calc ∑ z : α₂, ((B₃ z).card : ℝ)
        ≤ ∑ _z : α₂, ((1 / 12 : ℝ) * (Fintype.card α₃ : ℝ)) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have hz := h3 z; rw [Finset.nnratCast_dens, div_le_iff₀ hc3] at hz; exact hz
      _ = (1 / 12 : ℝ) * (Fintype.card α₂ : ℝ) * (Fintype.card α₃ : ℝ) := by
          simp [Finset.sum_const]; ring
  have hcast : (BadProd.card : ℝ) ≤
      (B₁.card : ℝ) * (Fintype.card α₂ : ℝ) * (Fintype.card α₃ : ℝ) +
      (∑ u : α₁, ((B₂ u).card : ℝ)) * (Fintype.card α₃ : ℝ) +
      (Fintype.card α₁ : ℝ) * (∑ z : α₂, ((B₃ z).card : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).mpr hnat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using this
  set Ntot : ℝ := (Fintype.card α₁ : ℝ) * ((Fintype.card α₂ : ℝ) * (Fintype.card α₃ : ℝ))
  have ht1 : (B₁.card : ℝ) * (Fintype.card α₂ : ℝ) * (Fintype.card α₃ : ℝ) ≤
      (1 / 12 : ℝ) * Ntot := by
    have := mul_le_mul_of_nonneg_right hb1 (show 0 ≤ (Fintype.card α₂ : ℝ) * (Fintype.card α₃ : ℝ)
      by positivity)
    dsimp only [Ntot]; linarith
  have ht2 : (∑ u : α₁, ((B₂ u).card : ℝ)) * (Fintype.card α₃ : ℝ) ≤ (1 / 12 : ℝ) * Ntot := by
    have := mul_le_mul_of_nonneg_right hsum2 hc3.le; dsimp only [Ntot]; linarith
  have ht3 : (Fintype.card α₁ : ℝ) * (∑ z : α₂, ((B₃ z).card : ℝ)) ≤ (1 / 12 : ℝ) * Ntot := by
    have := mul_le_mul_of_nonneg_left hsum3 hc1.le; dsimp only [Ntot]; linarith
  linarith

private theorem dens_badNisanRow_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {ε S : ℝ}
    (hε : 0 < ε) (hS : 1 ≤ S)
    (h : Fin (symLMax n m ε S + 1))
    (E : BitSeed (symNisanW n m ε S) (symNisanK n m ε S) → Prop)
    [DecidablePred E]
    [DecidablePred fun z : Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
        BitSeed (symNisanW n m ε S) (symNisanK n m ε S) ↦
      let q : ℝ := (dens (Finset.univ.filter E) : ℝ)
      let avg : ℝ := (∑ r : Fin (symR n m ε S), if E (z h r) then (1 : ℝ) else 0) /
        (symR n m ε S : ℝ)
      (symEpsPrime ε / 48) * max q (symTheta n m ε S) ≤ |avg - q|] :
    (dens (Finset.univ.filter fun z :
        Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
          BitSeed (symNisanW n m ε S) (symNisanK n m ε S) ↦
      let q : ℝ := (dens (Finset.univ.filter E) : ℝ)
      let avg : ℝ := (∑ r : Fin (symR n m ε S), if E (z h r) then (1 : ℝ) else 0) /
        (symR n m ε S : ℝ)
      (symEpsPrime ε / 48) * max q (symTheta n m ε S) ≤ |avg - q|) : ℝ) ≤
      1 / (24 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)) := by
  classical
  obtain ⟨hε0_pos, _, _⟩ := symEps0_bounds hε
  obtain ⟨hθ_pos, _, _⟩ := symTheta_bounds hn hm hε hS
  have hR1 : 1 ≤ symR n m ε S := by rw [symR_eq]; omega
  have hε'_pos : 0 < symEpsPrime ε := by rw [symEpsPrime_eq]; positivity
  set S_row : Finset (Fin (symR n m ε S) → BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) :=
    Finset.univ.filter fun v ↦
      let q : ℝ := (dens (Finset.univ.filter E) : ℝ)
      (symEpsPrime ε / 48) * max q (symTheta n m ε S) ≤
        |(∑ r : Fin (symR n m ε S), if E (v r) then (1 : ℝ) else 0) / (symR n m ε S : ℝ) - q|
  have heq : (Finset.univ.filter fun z :
        Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
          BitSeed (symNisanW n m ε S) (symNisanK n m ε S) ↦
      let q : ℝ := (dens (Finset.univ.filter E) : ℝ)
      let avg : ℝ := (∑ r : Fin (symR n m ε S), if E (z h r) then (1 : ℝ) else 0) /
        (symR n m ε S : ℝ)
      (symEpsPrime ε / 48) * max q (symTheta n m ε S) ≤ |avg - q|) =
      Finset.univ.filter fun z ↦ z h ∈ S_row := by
    ext z; simp [S_row]
  rw [heq, dens_eval_at_eq h S_row]
  have hbern := (dens_avg_bernoulli_far_le E hR1 hθ_pos (by positivity)).trans
    (symR_exp_bound hn hm hε hS)
  convert hbern using 2

private theorem dens_badHHSeeds_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {ε S : ℝ}
    (hε : 0 < ε) {s : List (Fin n)} (hs : s.length ≤ m)
    (z : Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
      BitSeed (symNisanW n m ε S) (symNisanK n m ε S))
    (B : Finset (Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
      SymHHSeed n (symNu ε) (1 / 2) (symRhh n m ε S)))
    (hB : ∀ ω₃ ∈ B, ∃ h r,
      ¬IsGoodHHSeedMasked (symMask n m ε S h (z h r)) s (ω₃ h r).val) :
    (dens B : ℝ) ≤ 1 / 12 := by
  classical
  obtain ⟨hν_pos, _, _, _⟩ := symNu_bounds hε
  have hB_sub : B ⊆ ((Finset.univ : Finset (Fin (symLMax n m ε S + 1))) ×ˢ
      (Finset.univ : Finset (Fin (symR n m ε S)))).biUnion fun p ↦
    Finset.univ.filter fun ω₃ :
        Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
          SymHHSeed n (symNu ε) (1 / 2) (symRhh n m ε S) ↦
      ¬IsGoodHHSeedMasked (symMask n m ε S p.1 (z p.1 p.2)) s (ω₃ p.1 p.2).val := by
    intro ω₃ hω₃
    obtain ⟨h, r, hbad⟩ := hB ω₃ hω₃
    exact Finset.mem_biUnion.mpr ⟨(h, r), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
  refine (NNRat.cast_le.mpr (Finset.dens_mono hB_sub)).trans ((dens_biUnion_le_sum _ _).trans ?_)
  have heach : ∀ p : Fin (symLMax n m ε S + 1) × Fin (symR n m ε S),
      (dens (Finset.univ.filter fun ω₃ :
          Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
            SymHHSeed n (symNu ε) (1 / 2) (symRhh n m ε S) ↦
          ¬IsGoodHHSeedMasked (symMask n m ε S p.1 (z p.1 p.2)) s (ω₃ p.1 p.2).val) : ℝ) ≤
        (m : ℝ) ^ 2 * (n + 2 : ℝ) * (8 / 9 : ℝ) ^ symRhh n m ε S := by
    intro p
    set S_hh : Finset (SymHHSeed n (symNu ε) (1 / 2) (symRhh n m ε S)) :=
      Finset.univ.filter fun ω_hh ↦
        ¬IsGoodHHSeedMasked (symMask n m ε S p.1 (z p.1 p.2)) s ω_hh.val
    set S_row : Finset (Fin (symR n m ε S) → SymHHSeed n (symNu ε) (1 / 2) (symRhh n m ε S)) :=
      Finset.univ.filter fun row ↦ row p.2 ∈ S_hh
    have heq : (Finset.univ.filter fun ω₃ :
          Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
            SymHHSeed n (symNu ε) (1 / 2) (symRhh n m ε S) ↦
          ¬IsGoodHHSeedMasked (symMask n m ε S p.1 (z p.1 p.2)) s (ω₃ p.1 p.2).val) =
        Finset.univ.filter fun ω₃ ↦ ω₃ p.1 ∈ S_row := by
      ext ω₃; simp [S_row, S_hh]
    rw [heq, dens_eval_at_eq p.1 S_row, dens_eval_at_eq p.2 S_hh]
    have hhh_eq : (dens S_hh : ℝ) =
        (dens (Finset.univ.filter fun ω : HHSeed n (symNu ε) (1 / 2) (symRhh n m ε S) ↦
          ¬IsGoodHHSeedMasked (symMask n m ε S p.1 (z p.1 p.2)) s ω) : ℝ) :=
      dens_symHHSeed_eq (P := fun ω ↦ ¬IsGoodHHSeedMasked (symMask n m ε S p.1 (z p.1 p.2)) s ω)
    rw [hhh_eq]
    have hd := dens_badHHSeedMasked_le hν_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (symRhh n m ε S) (symMask n m ε S p.1 (z p.1 p.2)) s
    have hlen2 : (s.length : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have h1 : (s.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs
      nlinarith [Nat.cast_nonneg (α := ℝ) s.length]
    exact hd.trans (by gcongr)
  calc ∑ p ∈ (Finset.univ : Finset (Fin (symLMax n m ε S + 1))) ×ˢ
          (Finset.univ : Finset (Fin (symR n m ε S))),
          (dens (Finset.univ.filter fun ω₃ :
            Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
              SymHHSeed n (symNu ε) (1 / 2) (symRhh n m ε S) ↦
            ¬IsGoodHHSeedMasked (symMask n m ε S p.1 (z p.1 p.2)) s (ω₃ p.1 p.2).val) : ℝ)
      ≤ ∑ _p ∈ (Finset.univ : Finset (Fin (symLMax n m ε S + 1))) ×ˢ
            (Finset.univ : Finset (Fin (symR n m ε S))),
          ((m : ℝ) ^ 2 * (n + 2 : ℝ) * (8 / 9 : ℝ) ^ symRhh n m ε S) :=
        Finset.sum_le_sum fun p _ ↦ heach p
    _ = ((symLMax n m ε S + 1 : ℕ) : ℝ) * (symR n m ε S : ℝ) *
          ((m : ℝ) ^ 2 * (n + 2 : ℝ) * (8 / 9 : ℝ) ^ symRhh n m ε S) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ 1 / 12 := symRhh_bound hn hm

/-! ### Theorem `thm:sym:universal` (`main.tex:282-285`) and `thm:sym:norm` (`main.tex:255-258`) -/

/-- **Theorem `thm:sym:universal` (Correctness, `main.tex:282-285`)**:
For any `n ≥ 2`, `m ≥ 1`, `ε > 0`, `S ≥ 1`, and ANY symmetric norm `ℓ : SymmetricNorm n` with
`mmc ℓ ≤ √S`, `universalSymNorm n W m ε S` outputs a `(1 + ε)`-approximation to
`ℓ (windowFreqVec W s)` on every stream `s` of length `≤ m` with failure probability at most `1 / 3`
(in fact `≤ 1 / 4`). -/
theorem solves_universalSymNorm {n W m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {ε S : ℝ} (hε : 0 < ε) (hS : 1 ≤ S)
    (ℓ : SymmetricNorm n) (hℓ : mmc ℓ ≤ Real.sqrt S) :
    (universalSymNorm n W m ε S).Solves (1 / 3)
      (fun s out ↦ ℓ (windowFreqVec W s) ≤ out ℓ ∧
        out ℓ ≤ (1 + ε) * ℓ (windowFreqVec W s)) m := by
  classical
  intro s hs
  rw [universalSymNorm_eq, Randomized.errorProb_map_uniformOfFintype]
  set f := windowFreqVec W s
  set ε₀ := symEps0 ε
  set α := symAlpha ε
  set Q := symQ ε
  set K' := symK m ε
  set θ := symTheta n m ε S
  set ε' := symEpsPrime ε
  set ν := symNu ε
  set L_max := symLMax n m ε S
  set R := symR n m ε S
  obtain ⟨hε0_pos, _, _⟩ := symEps0_bounds hε
  obtain ⟨hα1, _, _⟩ := symAlpha_bounds hε
  obtain ⟨hQ1, hQ_ge, _⟩ := symQ_bounds hε
  obtain ⟨hK2, _, _⟩ := symK_bounds hm hε
  have _ : Nonempty (Fin Q) := ⟨⟨0, by omega⟩⟩
  set Ω₁ := Fin Q
  set Ω₂ := Fin (L_max + 1) → Fin R → BitSeed (symNisanW n m ε S) (symNisanK n m ε S)
  set Ω₃ := Fin (L_max + 1) → Fin R → SymHHSeed n ν (1 / 2) (symRhh n m ε S)
  let Bad₁ : Finset Ω₁ := Finset.univ.filter fun u ↦
    ℓ (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)) <
      (1 - ε₀ / 4) * ℓ (shiftedVec α u f)
  have hBad₁ : (dens Bad₁ : ℝ) ≤ 1 / 12 :=
    dens_bad_boundaryStrip_le hQ1 ℓ hα1 hε0_pos hQ_ge f
  let hstarOf (u : Ω₁) (i : ℕ) : Fin (L_max + 1) :=
    let b := levelCount α (zeroOutCoords (boundaryStrip α Q K' f u) (shiftedVec α u f)) i
    if hb : 1 ≤ b ∧ b ≤ n then
      Classical.choose (symLMax_exists_level hn hm hε hS hb.1 hb.2)
    else ⟨0, Nat.succ_pos _⟩
  let upBad (u : Ω₁) : Finset Ω₂ :=
    let x_u := shiftedVec α u f
    (Finset.Icc 1 K' ×ˢ (Finset.univ : Finset (Fin (L_max + 1)))).biUnion fun p ↦
      Finset.univ.filter fun z : Ω₂ ↦
        let E (w : BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) : Prop :=
          ∃ j ∈ levelSet α x_u p.1, j ∈ nisanSubsampleSet (symNisanW n m ε S)
            (symNisanK n m ε S) n p.2.val (symNisanHnh n m ε S p.2) w
        let q : ℝ := (dens (Finset.univ.filter E) : ℝ)
        let avg : ℝ := (∑ r : Fin R, if E (z p.2 r) then (1 : ℝ) else 0) / (R : ℝ)
        (ε' / 48) * max q θ ≤ |avg - q|
  let loBad (u : Ω₁) : Finset Ω₂ :=
    let x_u := shiftedVec α u f
    let x_safe := zeroOutCoords (boundaryStrip α Q K' f u) x_u
    (Finset.Icc 1 K').biUnion fun i ↦
      let h := hstarOf u i
      let B_safe := levelSet α x_safe i
      let B_hi := Finset.univ.filter fun j : Fin n ↦ α ^ i ≤ |x_u j|
      let wt : Fin n → ℕ := fun j ↦ ((activeWindow W s).count j) ^ 2
      let γ := α ^ (1 / (Q : ℝ))
      let W_max := max 1 (Nat.floor ((α ^ (i - 1) / γ ^ u.val) ^ 2))
      Finset.univ.filter fun z : Ω₂ ↦
        let E (w : BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) : Prop :=
          (∀ j ∈ B_hi, j ∉ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n h.val
            (symNisanHnh n m ε S h) w) ∧
          (B_safe.filter fun j ↦ j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S)
            n h.val (symNisanHnh n m ε S h) w).card = 1 ∧
          (∑ j ∈ (nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n h.val
            (symNisanHnh n m ε S h) w).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), wt j) ≤ W_max
        let q : ℝ := (dens (Finset.univ.filter E) : ℝ)
        let avg : ℝ := (∑ r : Fin R, if E (z h r) then (1 : ℝ) else 0) / (R : ℝ)
        (ε' / 48) * max q θ ≤ |avg - q|
  let Bad₂ (u : Ω₁) : Finset Ω₂ := upBad u ∪ loBad u
  have hBad₂ : ∀ u : Ω₁, (dens (Bad₂ u) : ℝ) ≤ 1 / 12 := by
    intro u
    refine (dens_union_le_add (upBad u) (loBad u)).trans ?_
    have hK_eq : K' + 1 - 1 = K' := by omega
    have hK_pos : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast (by omega : 0 < K')
    have hL_pos : (0 : ℝ) < ((L_max + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h1 : (dens (upBad u) : ℝ) ≤ 1 / 24 := by
      refine (dens_biUnion_le_sum _ _).trans ?_
      have hsum : ∑ _p ∈ Finset.Icc 1 K' ×ˢ (Finset.univ : Finset (Fin (L_max + 1))),
          (1 / (24 * (K' : ℝ) * ((L_max + 1 : ℕ) : ℝ))) = 1 / 24 := by
        simp only [Finset.sum_const, Finset.card_product, Nat.card_Icc, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hK_eq, Nat.cast_mul]
        field_simp [hK_pos.ne', hL_pos.ne']
      rw [← hsum]
      exact Finset.sum_le_sum fun p _ ↦
        dens_badNisanRow_le hn hm hε hS p.2 (fun w ↦ ∃ j ∈ levelSet α (shiftedVec α u f) p.1,
          j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n p.2.val
            (symNisanHnh n m ε S p.2) w)
    have h2 : (dens (loBad u) : ℝ) ≤ 1 / 24 := by
      refine (dens_biUnion_le_sum _ _).trans ?_
      have hsum : ∑ _i ∈ Finset.Icc 1 K',
          (1 / (24 * (K' : ℝ) * ((L_max + 1 : ℕ) : ℝ))) ≤ 1 / 24 := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hK_eq]
        have hL_ge1 : (1 : ℝ) ≤ ((L_max + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos L_max
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hsum
      let x_u := shiftedVec α u f
      let x_safe := zeroOutCoords (boundaryStrip α Q K' f u) x_u
      let h := hstarOf u i
      let B_safe := levelSet α x_safe i
      let B_hi := Finset.univ.filter fun j : Fin n ↦ α ^ i ≤ |x_u j|
      let wt : Fin n → ℕ := fun j ↦ ((activeWindow W s).count j) ^ 2
      let γ := α ^ (1 / (Q : ℝ))
      let W_max := max 1 (Nat.floor ((α ^ (i - 1) / γ ^ u.val) ^ 2))
      exact dens_badNisanRow_le hn hm hε hS h fun w ↦
        (∀ j ∈ B_hi, j ∉ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n h.val
          (symNisanHnh n m ε S h) w) ∧
        (B_safe.filter fun j ↦ j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S)
          n h.val (symNisanHnh n m ε S h) w).card = 1 ∧
        (∑ j ∈ (nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n h.val
          (symNisanHnh n m ε S h) w).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), wt j) ≤ W_max
    linarith
  let Bad₃ (z : Ω₂) : Finset Ω₃ :=
    ((Finset.univ : Finset (Fin (L_max + 1))) ×ˢ (Finset.univ : Finset (Fin R))).biUnion fun p ↦
      Finset.univ.filter fun ω₃ : Ω₃ ↦
        ¬IsGoodHHSeedMasked (symMask n m ε S p.1 (z p.1 p.2)) s (ω₃ p.1 p.2).val
  have hBad₃ : ∀ z : Ω₂, (dens (Bad₃ z) : ℝ) ≤ 1 / 12 := fun z ↦
    dens_badHHSeeds_le hn hm hε hs z (Bad₃ z) fun ω₃ hω₃ ↦ by
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hω₃
      exact ⟨p.1, p.2, (Finset.mem_filter.mp hp).2⟩
  let BadAll : Finset (UniversalSymSeed n m ε S) := Finset.univ.filter fun ω ↦
    ω.shift ∈ Bad₁ ∨ ω.nisan ∈ Bad₂ ω.shift ∨ ω.hh ∈ Bad₃ ω.nisan
  have hsub_all :
      (Finset.univ.filter fun ω : UniversalSymSeed n m ε S ↦
          ¬(ℓ f ≤ (universalSymNormAlg n W m ε S ω).run s ℓ ∧
            (universalSymNormAlg n W m ε S ω).run s ℓ ≤ (1 + ε) * ℓ f)) ⊆ BadAll := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    by_contra hgood
    simp only [BadAll, Finset.mem_filter, Finset.mem_univ, true_and] at hgood
    push Not at hgood
    obtain ⟨hg1, hg2, hg3⟩ := hgood
    apply hω
    have hgood_u : (1 - ε₀ / 4) * ℓ (shiftedVec α ω.shift f) ≤
        ℓ (zeroOutCoords (boundaryStrip α Q K' f ω.shift) (shiftedVec α ω.shift f)) := by
      simp only [Bad₁, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hg1; exact hg1
    have hgood_hh : ∀ h r,
        IsGoodHHSeedMasked (symMask n m ε S h (ω.nisan h r)) s (ω.hh h r).val := by
      intro h r; by_contra hbad; apply hg3
      exact Finset.mem_biUnion.mpr ⟨(h, r), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
    have hgood_up : ∀ i ∈ Finset.Icc 1 K', ∀ h : Fin (L_max + 1),
        let A := levelSet α (shiftedVec α ω.shift f) i
        let E (w : BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) : Prop :=
          ∃ j ∈ A, j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n h.val
            (symNisanHnh n m ε S h) w
        let q : ℝ := (dens (Finset.univ.filter E) : ℝ)
        let avg : ℝ := (∑ r : Fin R, if E (ω.nisan h r) then (1 : ℝ) else 0) / (R : ℝ)
        |avg - q| < (ε' / 48) * max q θ := by
      intro i hi h; by_contra hge; dsimp only at hge; push Not at hge; apply hg2
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(i, h),
        Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩)
    have hgood_lo : ∀ i ∈ Finset.Icc 1 K',
        IsContributingLevel ℓ α (symBeta0 m ε) K'
          (zeroOutCoords (boundaryStrip α Q K' f ω.shift) (shiftedVec α ω.shift f)) i →
        0 < ℓ (levelVector α K' (zeroOutCoords (boundaryStrip α Q K' f ω.shift)
          (shiftedVec α ω.shift f))) →
        ∃ h : Fin (L_max + 1),
          let x_u := shiftedVec α ω.shift f
          let x_safe := zeroOutCoords (boundaryStrip α Q K' f ω.shift) x_u
          let B_safe := levelSet α x_safe i
          let B_hi := Finset.univ.filter fun j : Fin n ↦ α ^ i ≤ |x_u j|
          let wt : Fin n → ℕ := fun j ↦ ((activeWindow W s).count j) ^ 2
          let γ := α ^ (1 / (Q : ℝ))
          let W_max := max 1 (Nat.floor ((α ^ (i - 1) / γ ^ ω.shift.val) ^ 2))
          let E (w : BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) : Prop :=
            (∀ j ∈ B_hi, j ∉ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n h.val
              (symNisanHnh n m ε S h) w) ∧
            (B_safe.filter fun j ↦ j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S)
              n h.val (symNisanHnh n m ε S h) w).card = 1 ∧
            (∑ j ∈ (nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n h.val
              (symNisanHnh n m ε S h) w).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), wt j) ≤ W_max
          let q : ℝ := (dens (Finset.univ.filter E) : ℝ)
          let avg : ℝ := (∑ r : Fin R, if E (ω.nisan h r) then (1 : ℝ) else 0) / (R : ℝ)
          θ / 2 < (levelCount α x_safe i : ℝ) * (1 / 2 : ℝ) ^ h.val ∧
          (levelCount α x_safe i : ℝ) * (1 / 2 : ℝ) ^ h.val ≤ θ ∧
          |avg - q| < (ε' / 48) * max q θ := by
      intro i hi hcontrib hpos_safe
      have hfit := sum_levelCount_le hα1 K'
        (zeroOutCoords (boundaryStrip α Q K' f ω.shift) (shiftedVec α ω.shift f))
      have hb_len : levelCount α (zeroOutCoords (boundaryStrip α Q K' f ω.shift)
          (shiftedVec α ω.shift f)) i ≤ n :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans hfit
      have hb_pos : 1 ≤ levelCount α (zeroOutCoords (boundaryStrip α Q K' f ω.shift)
          (shiftedVec α ω.shift f)) i := by
        by_contra h0
        have hbi0 : levelCount α (zeroOutCoords (boundaryStrip α Q K' f ω.shift)
            (shiftedVec α ω.shift f)) i = 0 := by omega
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hfit_i : ∑ r ∈ Finset.Icc 1 i, levelCount α (zeroOutCoords (boundaryStrip α Q K' f
            ω.shift) (shiftedVec α ω.shift f)) r ≤ n :=
          (Finset.sum_le_sum_of_subset
            (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi).2)).trans hfit
        have hVi0 : ℓ (levelBucket α (zeroOutCoords (boundaryStrip α Q K' f ω.shift)
            (shiftedVec α ω.shift f)) i) = 0 := by
          rw [levelBucket_eq, norm_levelBucketOfCounts ℓ hi1 hfit_i, hbi0]
          have hz : prefixOnesVec n 0 = 0 := by ext idx; simp [prefixOnesVec_apply]
          simp [hz]
        rw [isContributingLevel_iff, hVi0] at hcontrib
        have hβ0_pos : 0 < symBeta0 m ε := by rw [symBeta0_eq]; positivity
        nlinarith
      have hspec := Classical.choose_spec (symLMax_exists_level hn hm hε hS hb_pos hb_len)
      have hh_eq : hstarOf ω.shift i =
          Classical.choose (symLMax_exists_level hn hm hε hS hb_pos hb_len) := by
        simp only [hstarOf, hb_pos, hb_len, and_self, ↓reduceDIte]
      refine ⟨hstarOf ω.shift i, hh_eq ▸ hspec.1, hh_eq ▸ hspec.2, ?_⟩
      by_contra hge; dsimp only at hge; push Not at hge; apply hg2
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩)
    exact universalSymNorm_correct_of_good hn hm hε hS ℓ hℓ hs ω hgood_u hgood_hh hgood_up hgood_lo
  have hdens_all : (dens BadAll : ℝ) ≤ 1 / 4 :=
    dens_triple_union_le (equivUniversalSymSeed n m ε S) Bad₁ Bad₂ Bad₃ hBad₁ hBad₂ hBad₃
  exact (NNRat.cast_le.mpr (Finset.dens_mono hsub_all)).trans (hdens_all.trans (by norm_num))

/-! ### Theorem `thm:sym:norm` (`main.tex:255-258`) -/

/-- Randomized sliding-window symmetric-norm estimator for a fixed symmetric norm `ℓ`
(**Theorem `thm:sym:norm`**, `main.tex:255-258`), obtained by instantiating `universalSymNorm` at
`S = (mmc ℓ) ^ 2` and evaluating its output on `ℓ`. -/
@[expose]
noncomputable def symNorm {n : ℕ} (W m : ℕ) (ε : ℝ) (ℓ : SymmetricNorm n) :
    Randomized (UniversalSymState n m ε ((mmc ℓ) ^ 2)) (Fin n) ℝ :=
  (universalSymNorm n W m ε ((mmc ℓ) ^ 2)).map fun A ↦
    { init := A.init, update := A.update, output := fun q ↦ A.output q ℓ }

theorem symNorm_eq {n : ℕ} (W m : ℕ) (ε : ℝ) (ℓ : SymmetricNorm n) :
    symNorm W m ε ℓ =
      (universalSymNorm n W m ε ((mmc ℓ) ^ 2)).map fun A ↦
        { init := A.init, update := A.update, output := fun q ↦ A.output q ℓ } := rfl

/-- **Theorem `thm:sym:norm` (Correctness, `main.tex:255-258`)**:
For any `n ≥ 2`, `m ≥ 1`, `ε > 0`, and symmetric norm `ℓ : SymmetricNorm n`, `symNorm W m ε ℓ`
outputs a `(1 + ε)`-approximation to `ℓ (windowFreqVec W s)` on every stream of length `≤ m` with
failure probability at most `1 / 3`. -/
theorem solves_symNorm {n W m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (ℓ : SymmetricNorm n) :
    (symNorm W m ε ℓ).Solves (1 / 3)
      (fun s y ↦ ℓ (windowFreqVec W s) ≤ y ∧ y ≤ (1 + ε) * ℓ (windowFreqVec W s)) m := by
  have hS : 1 ≤ (mmc ℓ) ^ 2 := by nlinarith [one_le_mmc ℓ]
  have hℓ : mmc ℓ ≤ Real.sqrt ((mmc ℓ) ^ 2) := by
    rw [Real.sqrt_sq (zero_le_one.trans (one_le_mmc ℓ))]
  have hu := solves_universalSymNorm (W := W) hn hm hε hS ℓ hℓ
  intro s hs
  have h1 := hu s hs
  rw [symNorm_eq, universalSymNorm_eq, PMF.map_comp, Randomized.errorProb_map_uniformOfFintype]
  rw [universalSymNorm_eq, Randomized.errorProb_map_uniformOfFintype] at h1
  exact h1

end Papers.arxiv_2109_01635
