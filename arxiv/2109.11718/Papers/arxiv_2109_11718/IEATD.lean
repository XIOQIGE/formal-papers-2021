module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Liu, Chengqing Li, Qiao Hu,
   "Cryptanalyzing two image encryption algorithms based on a first-order time-delay system",
   arXiv:2109.11718, https://arxiv.org/abs/2109.11718, DOI:
   https://doi.org/10.1109/MMUL.2021.3114589. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11718.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cryptanalysis of IEATD (`arXiv:2109.11718`, Section 3)

This module formalizes Section 3 (`sec:analysiIEATD`, `main.tex:295-472`) of Sheng Liu,
Chengqing Li, and Qiao Hu, *"Cryptanalyzing two image encryption algorithms based on a
first-order time-delay system"* (`arXiv:2109.11718`), strictly under standard Lean axioms:

1. **Section 3.1 (`sec:IEATD:weak-key`, `main.tex:302-310`)**: weak-key analysis for `N₀ ≥ L`.
   For even `n = HW` and `N₀ ≥ n / 2` (sharply, `n ≤ 2 * N₀` for any `n`), the intermediate
   keystream `Y` is completely independent of the plain-image `I`, so a single XOR mask decrypts
   every cipher-image. A compiling counterexample at odd `n = 5, N₀ = 2 = ⌊5 / 2⌋` establishes
   that the threshold is strictly `⌈n / 2⌉` when `n` is odd.
2. **Section 3.2 (`sec:IEATD:cpa`, `main.tex:334-381`)**: analysis of M. Li et al.'s
   chosen-plaintext attack: periodicity of `Y` on the all-zero plain-image, autocorrelation
   `R(t)` bounds and exact sum-of-squares formula at multiples of `N₀`, correctness of the
   sequential decryption procedure (Steps 1–4, `eq:condition`), quadratic autocorrelation cost
   `Θ((HW)^2)`, constant-image monotonicity, and a compiling counterexample showing that the
   all-255 image does not universally maximize `maxBlockLen` (hence `eq:condition` is necessary).
3. **Section 3.3 (`sec:IEATD:kpa`, `main.tex:382-472`)**: known-plaintext attack on IEATD:
   adjacent-block prefix agreement, soundness of the brute-force `N₀` verifier (Steps 2a–2c),
   and equivalent-key extraction `(N₀, Y^{L'})` with complete/partial decryption guarantees.

## Main definitions

* `constImage`: constant-pixel image (covering `I_0 = 0` and `I_255 = 255`).
* `autocorr`: lag-`t` sample autocorrelation `R(t)` (`main.tex:344`).
* `ieatdDecryptEquiv`: sequential equivalent-key decryption (Steps 1–4, `main.tex:352-375`).
* `cpaAutocorrOps`: exact inner-loop operation count of autocorrelation across lags `1 .. L - 1`.
* `kpaVerifyN0`, `extractLongestKeystream`: KPA brute-force `N₀` verification and `Y^{L'}`
  extraction (`main.tex:394-414`).

## Main results

* `ieatd_weak_key_mask_decrypt` and `ieatd_weak_key_odd_counterexample` (`sec:IEATD:weak-key`).
* `blockKeystream_zero_periodic`, `autocorr_abs_le_one`, `autocorr_zero_le_at_N0`,
  `ieatdDecryptEquiv_ieatdEncrypt`, `ieatdDecryptEquiv_prefix_eq`,
  `cpaAutocorrOps_even_closed_form`, `const255_not_always_longest_block` (`sec:IEATD:cpa`).
* `blockKeystream_adjacent_match`, `kpaVerifyN0_sound`, `kpa_full_decryption` (`sec:IEATD:kpa`).
-/

public section

namespace Papers.arxiv_2109_11718

/-! ### Constant images and Section 3.1 weak keys (`sec:IEATD:weak-key`, `main.tex:302-310`) -/

/-- A constant image whose every pixel equals `c`. -/
@[expose] public def constImage (n : ℕ) (c : Pixel) : Image n :=
  fun _ ↦ c

/-- When `N₀ ≥ n > 0`, the partition consists of a single block `[n]`. -/
public theorem blockLengths_of_ge {n : ℕ} (I : Image n) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hpos : 0 < n) (hge : n ≤ N₀) :
    blockLengths I N₀ hN₀ = [n] := by
  rw [blockLengths_eq_partitionAux]
  simpa using partitionAux_of_last I (pos := 0) (len := N₀) hN₀ hpos (by omega)

/-- When `N₀ < n` and `n ≤ 2 * N₀`, the partition is always `[N₀, n - N₀]`, independent of `I`
(`sec:IEATD:weak-key`, `main.tex:306-307`). -/
public theorem blockLengths_of_two_mul_ge {n : ℕ} (I : Image n) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hlt : N₀ < n) (hweak : n ≤ 2 * N₀) :
    blockLengths I N₀ hN₀ = [N₀, n - N₀] := by
  have hstep : 0 + N₀ < n := by omega
  have h1 := partitionAux_of_step I (pos := 0) (len := N₀) hN₀ hstep
  simp only [Nat.zero_add] at h1
  have h2 := partitionAux_of_last I (pos := N₀)
    (len := N₀ + blockMeanFloor I 0 N₀) (by omega) hlt (by omega)
  rw [blockLengths_eq_partitionAux, h1, h2]

/-- Sharp weak-key theorem (`sec:IEATD:weak-key`, `main.tex:306-308`): whenever `n ≤ 2 * N₀`
(equivalently `N₀ ≥ n / 2` when `Even n`), the intermediate keystream `Y` generated by IEATD is
identical for all plain-images `I₀, I₁ : Image n`. -/
public theorem blockKeystream_eq_of_two_mul_ge (y : ℕ → Pixel) {n : ℕ} {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hweak : n ≤ 2 * N₀) (I₀ I₁ : Image n) :
    blockKeystream y I₀ N₀ hN₀ = blockKeystream y I₁ N₀ hN₀ := by
  apply blockKeystream_eq_of_blockLengths_eq
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have h0 : blockLengths I₀ N₀ hN₀ = [] :=
      partitionAux_of_ge I₀ (pos := 0) (len := N₀) hN₀ le_rfl
    have h1 : blockLengths I₁ N₀ hN₀ = [] :=
      partitionAux_of_ge I₁ (pos := 0) (len := N₀) hN₀ le_rfl
    rw [h0, h1]
  · by_cases hlt : N₀ < n
    · rw [blockLengths_of_two_mul_ge I₀ hN₀ hlt hweak,
        blockLengths_of_two_mul_ge I₁ hN₀ hlt hweak]
    · rw [blockLengths_of_ge I₀ hN₀ hpos (by omega),
        blockLengths_of_ge I₁ hN₀ hpos (by omega)]

/-- Mask-image decryption under weak keys (`sec:IEATD:weak-key`, `main.tex:307-309`): for even
`n` and `N₀ ≥ n / 2`, the XOR mask `M = I₀ ⊕ I₀'` from one plain-image/cipher-image pair
decrypts every cipher-image `I' = IEATD(I)` encrypted under the same secret key. -/
public theorem ieatd_weak_key_mask_decrypt (y : ℕ → Pixel) {n : ℕ} (hn : Even n)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hweak : n / 2 ≤ N₀) (I₀ I : Image n) :
    let M := xorImage I₀ (ieatdEncrypt y N₀ hN₀ I₀)
    xorImage (ieatdEncrypt y N₀ hN₀ I) M = I := by
  dsimp only
  have h2 : n ≤ 2 * N₀ := by
    rcases hn with ⟨L, rfl⟩
    omega
  rw [xorImage_ieatdEncrypt, blockKeystream_eq_of_two_mul_ge y hN₀ h2 I₀ I]
  exact xorImage_cancel_right I (blockKeystream y I N₀ hN₀)

/-- Source note on `sec:IEATD:weak-key` (`main.tex:306-307`): when `n` is odd (`n = 5`,
`L = ⌊5/2⌋ = 2`) and `N₀ = L = 2`, the keystream still depends on the plain-image whenever
`y 0 ≠ y 2`, showing the sharp general threshold is `2 * N₀ ≥ n` (i.e. `N₀ ≥ ⌈n / 2⌉`). -/
public theorem ieatd_weak_key_odd_counterexample (y : ℕ → Pixel) (hy : y 0 ≠ y 2) :
    ∃ I₀ I₁ : Image 5,
      blockKeystream y I₀ 2 (by omega) ≠ blockKeystream y I₁ 2 (by omega) := by
  let I₀ : Image 5 := constImage 5 0
  let I₁ : Image 5 := fun i ↦ if i.val < 2 then 255 else 0
  refine ⟨I₀, I₁, ?_⟩
  have hlen0 : blockLengths I₀ 2 (by omega) = [2, 2, 1] := by
    have hmean0 : blockMeanFloor I₀ 0 2 = 0 := blockMeanFloor_const 0 (by omega) (by omega)
    have hmean1 : blockMeanFloor I₀ 2 2 = 0 := blockMeanFloor_const 0 (by omega) (by omega)
    have hs0 := partitionAux_of_step I₀ (pos := 0) (len := 2) (by omega) (by omega)
    have hs1 := partitionAux_of_step I₀ (pos := 2) (len := 2) (by omega) (by omega)
    have hs2 := partitionAux_of_last I₀ (pos := 4) (len := 2) (by omega) (by omega) (by omega)
    simpa [blockLengths_eq_partitionAux, hmean0, hmean1, hs1, hs2] using hs0
  have hlen1 : blockLengths I₁ 2 (by omega) = [2, 3] := by
    have hmean0 : blockMeanFloor I₁ 0 2 = 255 := by
      have hcongr : blockMeanFloor I₁ 0 2 = blockMeanFloor (constImage 5 255) 0 2 := by
        apply blockMeanFloor_congr
        intro i hi hlt
        simp only [I₁, constImage, Nat.zero_add, hi, ↓reduceIte]
      rw [hcongr]
      exact blockMeanFloor_const 255 (by omega) (by omega)
    have hs0 := partitionAux_of_step I₁ (pos := 0) (len := 2) (by omega) (by omega)
    have hs1 := partitionAux_of_last I₁ (pos := 2) (len := 257) (by omega) (by omega) (by omega)
    simpa [blockLengths_eq_partitionAux, hmean0, hs1] using hs0
  intro heq
  have h4 := congrFun heq ⟨4, by omega⟩
  have hv0 : blockKeystream y I₀ 2 (by omega) ⟨4, by omega⟩ = y 0 := by
    simp [blockKeystream_apply, hlen0]
  have hv1 : blockKeystream y I₁ 2 (by omega) ⟨4, by omega⟩ = y 2 := by
    simp [blockKeystream_apply, hlen1]
  rw [hv0, hv1] at h4
  exact hy h4

/-! ### Section 3.2: All-zero image periodicity and autocorrelation (`sec:IEATD:cpa`) -/

/-- On the all-zero plain-image, every element of `concatBlocks y (partitionAux ...)` is
`N₀`-periodic: the `j`-th entry equals `y (j % N₀)`. -/
private theorem concatBlocks_partitionAux_zero (y : ℕ → Pixel) {n : ℕ} (N₀ : ℕ) (hN₀ : 0 < N₀)
    (pos : ℕ) :
    ∀ (j : ℕ) (hj : j < (concatBlocks y (partitionAux (constImage n 0) pos N₀ hN₀)).length),
      (concatBlocks y (partitionAux (constImage n 0) pos N₀ hN₀))[j] = y (j % N₀) := by
  induction hn : n - pos using Nat.strong_induction_on generalizing pos with
  | ind d ih =>
    by_cases hpos : pos < n
    · by_cases hstep : pos + N₀ < n
      · intro j hj
        have hmean : blockMeanFloor (constImage n 0) pos N₀ = 0 :=
          blockMeanFloor_const 0 hN₀ (by omega)
        have hEq : partitionAux (constImage n 0) pos N₀ hN₀ =
            N₀ :: partitionAux (constImage n 0) (pos + N₀) N₀ hN₀ := by
          have h := partitionAux_of_step (constImage n 0) (pos := pos) (len := N₀) hN₀ hstep
          simp only [hmean, Nat.add_zero] at h
          exact h
        simp only [hEq, concatBlocks_cons] at hj ⊢
        by_cases hjlt : j < N₀
        · rw [List.getElem_append_left (by simp [hjlt])]
          simp [Nat.mod_eq_of_lt hjlt]
        · rw [List.getElem_append_right (by simp; omega)]
          have hlen_ofFn : (List.ofFn (fun i : Fin N₀ ↦ y i.val)).length = N₀ := by simp
          have hj' : j - (List.ofFn (fun i : Fin N₀ ↦ y i.val)).length <
              (concatBlocks y (partitionAux (constImage n 0) (pos + N₀) N₀ hN₀)).length := by
            simp only [List.length_append] at hj; omega
          rw [ih (n - (pos + N₀)) (by omega) (pos + N₀) rfl _ hj']
          rw [hlen_ofFn]
          have hmod : (j - N₀) % N₀ = j % N₀ := by
            rw [← Nat.add_mod_right (j - N₀) N₀, Nat.sub_add_cancel (by omega)]
          rw [hmod]
      · intro j hj
        have hEq := partitionAux_of_last (constImage n 0) (pos := pos) (len := N₀) hN₀ hpos
          (by omega)
        simp only [hEq, concatBlocks_cons, concatBlocks_nil, List.append_nil,
          List.length_ofFn] at hj ⊢
        simp [Nat.mod_eq_of_lt (show j < N₀ by omega)]
    · intro j hj
      have hEq := partitionAux_of_ge (constImage n 0) (pos := pos) (len := N₀) hN₀ (by omega)
      simp only [hEq, concatBlocks_nil, List.length_nil] at hj
      omega

/-- On the all-zero plain-image (`main.tex:340-341`), the keystream `Y` is strictly `N₀`-periodic:
`Y(i) = y(i mod N₀)` for all `i < n`. -/
public theorem blockKeystream_zero_periodic (y : ℕ → Pixel) {n : ℕ} (N₀ : ℕ) (hN₀ : 0 < N₀)
    (i : Fin n) :
    blockKeystream y (constImage n 0) N₀ hN₀ i = y (i.val % N₀) := by
  exact concatBlocks_partitionAux_zero y N₀ hN₀ 0 i.val _

/-- For the all-zero plain-image, all non-final block lengths equal `N₀` (`main.tex:340`). -/
public theorem blockLengths_zero_eq (n N₀ : ℕ) (hN₀ : 0 < N₀) {k : ℕ}
    (hk : k + 1 < (blockLengths (constImage n 0) N₀ hN₀).length) :
    (blockLengths (constImage n 0) N₀ hN₀)[k] = N₀ := by
  have haux : ∀ pos k (hk : k + 1 < (partitionAux (constImage n 0) pos N₀ hN₀).length),
      (partitionAux (constImage n 0) pos N₀ hN₀)[k] = N₀ := by
    intro pos
    induction hn : n - pos using Nat.strong_induction_on generalizing pos with
    | ind d ih =>
      by_cases hpos : pos < n
      · by_cases hstep : pos + N₀ < n
        · intro k hk
          have hmean : blockMeanFloor (constImage n 0) pos N₀ = 0 :=
            blockMeanFloor_const 0 hN₀ (by omega)
          have hEq : partitionAux (constImage n 0) pos N₀ hN₀ =
              N₀ :: partitionAux (constImage n 0) (pos + N₀) N₀ hN₀ := by
            have h := partitionAux_of_step (constImage n 0) (pos := pos) (len := N₀) hN₀ hstep
            simp only [hmean, Nat.add_zero] at h
            exact h
          simp only [hEq] at hk ⊢
          cases k with
          | zero => simp
          | succ k' =>
            have hk' : k' + 1 < (partitionAux (constImage n 0) (pos + N₀) N₀ hN₀).length := by
              simp only [List.length_cons] at hk; omega
            exact ih (n - (pos + N₀)) (by omega) (pos + N₀) rfl k' hk'
        · intro k hk
          have hEq := partitionAux_of_last (constImage n 0) (pos := pos) (len := N₀) hN₀ hpos
            (by omega)
          simp only [hEq, List.length_singleton] at hk
          omega
      · intro k hk
        have hEq := partitionAux_of_ge (constImage n 0) (pos := pos) (len := N₀) hN₀ (by omega)
        simp only [hEq, List.length_nil] at hk
        omega
  exact haux 0 k hk

/-- Encrypting the all-zero plain-image directly exposes `Y`: `I_0' = Y` (`main.tex:341`). -/
public theorem ieatdEncrypt_zero_eq_keystream (y : ℕ → Pixel) {n : ℕ} (N₀ : ℕ) (hN₀ : 0 < N₀) :
    ieatdEncrypt y N₀ hN₀ (constImage n 0) = blockKeystream y (constImage n 0) N₀ hN₀ := by
  funext i
  rw [ieatdEncrypt_apply]
  simp [constImage]

/-- Sample average `μ̄` of a byte sequence `Y` (`main.tex:346`). -/
public noncomputable def imageMean {n : ℕ} (Y : Image n) : ℝ :=
  (∑ i : Fin n, ((Y i).toNat : ℝ)) / (n : ℝ)

/-- Numerator of the lag-`t` autocorrelation coefficient `R(t)` (`main.tex:344`). -/
public noncomputable def autocorrNum {n : ℕ} (Y : Image n) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n - t),
    if h : i + t < n then
      (((Y ⟨i, by omega⟩).toNat : ℝ) - imageMean Y) *
        (((Y ⟨i + t, h⟩).toNat : ℝ) - imageMean Y)
    else 0

/-- Denominator `∑ (Y(i) - μ̄)^2` of the autocorrelation coefficient `R(t)` (`main.tex:344`). -/
public noncomputable def autocorrDen {n : ℕ} (Y : Image n) : ℝ :=
  ∑ i : Fin n, (((Y i).toNat : ℝ) - imageMean Y) ^ 2

/-- Autocorrelation coefficient `R(t)` at lag `t` (`main.tex:344`). -/
public noncomputable def autocorr {n : ℕ} (Y : Image n) (t : ℕ) : ℝ :=
  autocorrNum Y t / autocorrDen Y

/-- Helper: sum of squares over a sub-range of `Fin n` is at most the full sum of squares. -/
private theorem sum_range_sq_le_den {n : ℕ} (Y : Image n) (a b : ℕ) (hab : a + b ≤ n) :
    (∑ i ∈ Finset.range b,
      if h : i + a < n then (((Y ⟨i + a, h⟩).toNat : ℝ) - imageMean Y) ^ 2 else 0) ≤
    autocorrDen Y := by
  let f : Fin n → ℝ := fun idx ↦ (((Y idx).toNat : ℝ) - imageMean Y) ^ 2
  have hf_nonneg : ∀ idx : Fin n, 0 ≤ f idx := fun idx ↦ sq_nonneg _
  let S : Finset (Fin n) := (Finset.range b).attach.image
    (fun x ↦ ⟨x.1 + a, by have := Finset.mem_range.mp x.2; omega⟩)
  have hsum_eq :
      (∑ i ∈ Finset.range b,
        if h : i + a < n then (((Y ⟨i + a, h⟩).toNat : ℝ) - imageMean Y) ^ 2 else 0) =
      ∑ idx ∈ S, f idx := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach (Finset.range b)]
      apply Finset.sum_congr rfl
      intro x _
      have hx : x.1 < b := Finset.mem_range.mp x.2
      have hlt : x.1 + a < n := by omega
      simp [f, hlt]
    · intro x _ y _ hxy
      exact Subtype.ext (by have := congrArg Fin.val hxy; dsimp at this; omega)
  rw [hsum_eq]
  exact Finset.sum_le_univ_sum_of_nonneg hf_nonneg

/-- Cauchy–Schwarz bound: `|R(t)| ≤ 1` for every lag `t` whenever `Y` is non-constant
(`0 < autocorrDen Y`). -/
public theorem autocorr_abs_le_one {n : ℕ} (Y : Image n) (t : ℕ) (hden : 0 < autocorrDen Y) :
    |autocorr Y t| ≤ 1 := by
  unfold autocorr
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n - t))
    (fun i ↦ if h : i < n then ((Y ⟨i, h⟩).toNat : ℝ) - imageMean Y else 0)
    (fun i ↦ if h : i + t < n then ((Y ⟨i + t, h⟩).toNat : ℝ) - imageMean Y else 0)
  have hnum_eq :
      autocorrNum Y t =
        ∑ i ∈ Finset.range (n - t),
          (if h : i < n then ((Y ⟨i, h⟩).toNat : ℝ) - imageMean Y else 0) *
          (if h : i + t < n then ((Y ⟨i + t, h⟩).toNat : ℝ) - imageMean Y else 0) := by
    unfold autocorrNum
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n - t := Finset.mem_range.mp hi
    have h1 : i < n := by omega
    have h2 : i + t < n := by omega
    simp [h1, h2]
  have hsq1 : (∑ i ∈ Finset.range (n - t),
      (if h : i < n then ((Y ⟨i, h⟩).toNat : ℝ) - imageMean Y else 0) ^ 2) ≤ autocorrDen Y := by
    have h := sum_range_sq_le_den Y 0 (n - t) (by omega)
    refine le_trans ?_ h
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n - t := Finset.mem_range.mp hi
    have h1 : i < n := by omega
    simp [h1]
  have hsq2 : (∑ i ∈ Finset.range (n - t),
      (if h : i + t < n then ((Y ⟨i + t, h⟩).toNat : ℝ) - imageMean Y else 0) ^ 2) ≤
      autocorrDen Y := by
    by_cases ht : t ≤ n
    · have h := sum_range_sq_le_den Y t (n - t) (by omega)
      refine le_trans ?_ h
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < n - t := Finset.mem_range.mp hi
      have h2 : i + t < n := by omega
      simp [h2]
    · have hzero : n - t = 0 := by omega
      rw [hzero, Finset.range_zero, Finset.sum_empty]
      exact le_of_lt hden
  have hsq_nonneg1 : 0 ≤ ∑ i ∈ Finset.range (n - t),
      (if h : i < n then ((Y ⟨i, h⟩).toNat : ℝ) - imageMean Y else 0) ^ 2 :=
    Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hsq_le : (autocorrNum Y t) ^ 2 ≤ (autocorrDen Y) ^ 2 := by
    rw [hnum_eq]
    calc
      (∑ i ∈ Finset.range (n - t),
          (if h : i < n then ((Y ⟨i, h⟩).toNat : ℝ) - imageMean Y else 0) *
          (if h : i + t < n then ((Y ⟨i + t, h⟩).toNat : ℝ) - imageMean Y else 0)) ^ 2
        ≤ (∑ i ∈ Finset.range (n - t),
            (if h : i < n then ((Y ⟨i, h⟩).toNat : ℝ) - imageMean Y else 0) ^ 2) *
          (∑ i ∈ Finset.range (n - t),
            (if h : i + t < n then ((Y ⟨i + t, h⟩).toNat : ℝ) - imageMean Y else 0) ^ 2) := hcs
      _ ≤ autocorrDen Y * autocorrDen Y :=
          mul_le_mul hsq1 hsq2 (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (le_of_lt hden)
      _ = (autocorrDen Y) ^ 2 := (sq _).symm
  nlinarith [sq_abs (autocorrNum Y t), abs_nonneg (autocorrNum Y t)]

/-- Exact autocorrelation numerator of the all-zero keystream at any multiple `m * N₀`:
every term is a square `(Y(i) - μ̄)^2` because `Y(i + m * N₀) = Y(i)`. -/
public theorem autocorrNum_zero_mul (y : ℕ → Pixel) {n : ℕ} (N₀ : ℕ) (hN₀ : 0 < N₀) (m : ℕ) :
    let Y := blockKeystream y (constImage n 0) N₀ hN₀
    autocorrNum Y (m * N₀) =
      ∑ i ∈ Finset.range (n - m * N₀),
        if h : i < n then (((Y ⟨i, h⟩).toNat : ℝ) - imageMean Y) ^ 2 else 0 := by
  dsimp only
  unfold autocorrNum
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n - m * N₀ := Finset.mem_range.mp hi
  have h1 : i < n := by omega
  have h2 : i + m * N₀ < n := by omega
  have hper : blockKeystream y (constImage n 0) N₀ hN₀ ⟨i + m * N₀, h2⟩ =
      blockKeystream y (constImage n 0) N₀ hN₀ ⟨i, h1⟩ := by
    rw [blockKeystream_zero_periodic, blockKeystream_zero_periodic]
    simp [Nat.add_mul_mod_self_right]
  simp only [h1, h2, dite_true]
  rw [hper, sq]

/-- On the all-zero plain-image keystream, `R(N₀)` dominates `R(m * N₀)` for every integer
multiple `m ≥ 1`, and satisfies `0 ≤ R(N₀) ≤ 1` (`main.tex:342-346`). -/
public theorem autocorr_zero_mul_le_at_N0 (y : ℕ → Pixel) {n : ℕ} (N₀ : ℕ) (hN₀ : 0 < N₀)
    {m : ℕ} (hm : 1 ≤ m)
    (hden : 0 < autocorrDen (blockKeystream y (constImage n 0) N₀ hN₀)) :
    autocorr (blockKeystream y (constImage n 0) N₀ hN₀) (m * N₀) ≤
      autocorr (blockKeystream y (constImage n 0) N₀ hN₀) N₀ := by
  unfold autocorr
  apply div_le_div_of_nonneg_right _ (le_of_lt hden)
  have h1 := autocorrNum_zero_mul y (n := n) N₀ hN₀ 1
  simp only [one_mul] at h1
  rw [autocorrNum_zero_mul y N₀ hN₀ m, h1]
  have hsub : n - m * N₀ ≤ n - N₀ := by
    have : N₀ ≤ m * N₀ := Nat.le_mul_of_pos_left N₀ (by omega)
    omega
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub)
  intro i _ _
  split_ifs <;> positivity

/-! ### Section 3.2: Sequential equivalent-key decryption (Steps 1–4, `main.tex:352-375`) -/

/-- Recursive core of the sequential IEATD decryption procedure (Steps 1–4, `main.tex:352-375`),
given equivalent key `(N₀, yL)` and cipher-image `I'`. -/
@[expose] public def decryptAux {n : ℕ} (I' : Image n) (yL : List Pixel)
    (pos len : ℕ) (hlen : 0 < len) (acc : Image n) : Image n :=
  if hpos : pos < n then
    if hcond : len ≤ yL.length ∧ pos + len ≤ n then
      let acc' : Image n := fun idx ↦
        if hlt : pos ≤ idx.val ∧ idx.val < pos + len then
          I' idx ^^^ yL[idx.val - pos]'(by omega)
        else
          acc idx
      if pos + len < n then
        decryptAux I' yL (pos + len) (len + blockMeanFloor acc' pos len) (by omega) acc'
      else
        acc'
    else
      let rem := min (n - pos) yL.length
      fun idx ↦
        if hlt : pos ≤ idx.val ∧ idx.val < pos + rem then
          I' idx ^^^ yL[idx.val - pos]'(by omega)
        else
          acc idx
  else
    acc
termination_by n - pos
decreasing_by omega

/-- Sequential IEATD decryption using equivalent secret key `(N₀, yL)` (`main.tex:352-375`). -/
@[expose] public def ieatdDecryptEquiv {n : ℕ} (N₀ : ℕ) (hN₀ : 0 < N₀) (yL : List Pixel)
    (I' : Image n) : Image n :=
  decryptAux I' yL 0 N₀ hN₀ (constImage n 0)

/-- General prefix-preservation invariant for `decryptAux`: if `yL` agrees with the master
keystream `y` on `0 .. yL.length - 1`, `acc` already agrees with `I` on `[0, pos)`, and the
first `m` blocks of `partitionAux I pos len hlen` satisfy `eq:condition` (`≤ yL.length`), then
`decryptAux` recovers every pixel in `[0, pos + ((partitionAux ...).take m).sum)` exactly. -/
private theorem decryptAux_prefix_eq (y : ℕ → Pixel) {n : ℕ} (I : Image n)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (yL : List Pixel)
    (hyL : ∀ i (hi : i < yL.length), yL[i] = y i) (pos : ℕ) :
    ∀ len (hlen : 0 < len) (acc : Image n) (m : ℕ),
      (∀ idx : Fin n, idx.val < pos → acc idx = I idx) →
      (∀ idx : Fin n, ∀ k (hk : k < (partitionAux I pos len hlen).length)
          (i : ℕ), i < (partitionAux I pos len hlen)[k] →
          idx.val = pos + ((partitionAux I pos len hlen).take k).sum + i →
          blockKeystream y I N₀ hN₀ idx = y i) →
      (∀ r, r < m → ∀ (hmem : r < (partitionAux I pos len hlen).length),
          (partitionAux I pos len hlen)[r] ≤ yL.length) →
      ∀ idx : Fin n, idx.val < pos + ((partitionAux I pos len hlen).take m).sum →
        decryptAux (ieatdEncrypt y N₀ hN₀ I) yL pos len hlen acc idx = I idx := by
  induction hn : n - pos using Nat.strong_induction_on generalizing pos with
  | ind d ih =>
    intro len hlen acc m hacc hkey hcond idx hidx
    by_cases hpos : pos < n
    · cases m with
      | zero =>
        simp only [List.take_zero, List.sum_nil, Nat.add_zero] at hidx
        -- `decryptAux` never alters indices `< pos`!
        have hpres : ∀ p l hl a (j : Fin n), j.val < p →
            decryptAux (ieatdEncrypt y N₀ hN₀ I) yL p l hl a j = a j := by
          intro p
          induction hp : n - p using Nat.strong_induction_on generalizing p with
          | ind dp ihp =>
            intro l hl a j hj
            rw [decryptAux]
            by_cases hp1 : p < n
            · simp only [hp1, dite_true]
              by_cases hp2 : l ≤ yL.length ∧ p + l ≤ n
              · simp only [hp2, and_self, dite_true]
                by_cases hp3 : p + l < n
                · simp only [hp3, ↓reduceIte]
                  rw [ihp (n - (p + l)) (by omega) (p + l) rfl _ _ _ j (by omega)]
                  have hnot : ¬ (p ≤ j.val ∧ j.val < p + l) := by omega
                  simp [hnot]
                · simp only [hp3, ↓reduceIte]
                  have hnot : ¬ (p ≤ j.val ∧ j.val < p + l) := by omega
                  simp [hnot]
              · simp only [hp2, dite_false]
                have hnot : ¬ (p ≤ j.val ∧ j.val < p + min (n - p) yL.length) := by omega
                simp [hnot]
            · simp only [hp1, dite_false]
        rw [hpres pos len hlen acc idx hidx, hacc idx hidx]
      | succ m' =>
        by_cases hstep : pos + len < n
        · have hEq := partitionAux_of_step I (pos := pos) (len := len) hlen hstep
          have hlen_le : len ≤ yL.length := by
            have h0 := hcond 0 (Nat.zero_lt_succ m') (by rw [hEq]; simp)
            simpa [hEq] using h0
          let acc' : Image n := fun j ↦
            if hlt : pos ≤ j.val ∧ j.val < pos + len then
              ieatdEncrypt y N₀ hN₀ I j ^^^ yL[j.val - pos]'(by omega)
            else
              acc j
          have hacc'_eq : ∀ j : Fin n, j.val < pos + len → acc' j = I j := by
            intro j hj
            by_cases hge : pos ≤ j.val
            · have hlt : pos ≤ j.val ∧ j.val < pos + len := ⟨hge, hj⟩
              simp only [acc', hlt, and_self, dite_true]
              have hk0 : 0 < (partitionAux I pos len hlen).length := by rw [hEq]; simp
              have hi0 : j.val - pos < (partitionAux I pos len hlen)[0] := by
                simpa [hEq] using show j.val - pos < len by omega
              have hkey_j : blockKeystream y I N₀ hN₀ j = y (j.val - pos) :=
                hkey j 0 hk0 (j.val - pos) hi0 (by simp; omega)
              rw [hyL (j.val - pos) (by omega), ieatdEncrypt_apply, hkey_j]
              exact xor_cancel_right (I j) (y (j.val - pos))
            · have hnot : ¬ (pos ≤ j.val ∧ j.val < pos + len) := by omega
              simp only [acc', hnot, dite_false]
              exact hacc j (by omega)
          have hmean_eq : blockMeanFloor acc' pos len = blockMeanFloor I pos len := by
            apply blockMeanFloor_congr
            intro i hi hlt
            exact hacc'_eq ⟨pos + i, hlt⟩ (by dsimp only; omega)
          have hdec_step :
              decryptAux (ieatdEncrypt y N₀ hN₀ I) yL pos len hlen acc =
                decryptAux (ieatdEncrypt y N₀ hN₀ I) yL (pos + len)
                  (len + blockMeanFloor I pos len) (by omega) acc' := by
            rw [decryptAux]
            have hc : len ≤ yL.length ∧ pos + len ≤ n := ⟨hlen_le, by omega⟩
            simp only [hpos, hc, and_self, hstep, dite_true, ↓reduceIte]
            change decryptAux (ieatdEncrypt y N₀ hN₀ I) yL (pos + len)
              (len + blockMeanFloor acc' pos len) _ acc' = _
            have harg : ∀ l₁ l₂ (h₁ : 0 < l₁) (h₂ : 0 < l₂), l₁ = l₂ →
                decryptAux (ieatdEncrypt y N₀ hN₀ I) yL (pos + len) l₁ h₁ acc' =
                decryptAux (ieatdEncrypt y N₀ hN₀ I) yL (pos + len) l₂ h₂ acc' := by
              rintro l _ h₁ h₂ rfl; rfl
            exact harg _ _ _ _ (congrArg (len + ·) hmean_eq)
          rw [hdec_step]
          apply ih (n - (pos + len)) (by omega) (pos + len) rfl
            (len + blockMeanFloor I pos len) (by omega) acc' m' hacc'_eq
          · intro j k hk i hi hj
            have hk' : k + 1 < (partitionAux I pos len hlen).length := by
              rw [hEq]; simpa using hk
            have hi' : i < (partitionAux I pos len hlen)[k + 1] := by
              simpa [hEq] using hi
            apply hkey j (k + 1) hk' i hi'
            simpa [hEq, List.take_succ_cons, List.sum_cons, Nat.add_assoc] using hj
          · intro r hr hmem
            have hr' : r + 1 < m' + 1 := by omega
            have hmem' : r + 1 < (partitionAux I pos len hlen).length := by
              rw [hEq]; simpa using hmem
            simpa [hEq] using hcond (r + 1) hr' hmem'
          · simpa [hEq, List.take_succ_cons, List.sum_cons, Nat.add_assoc] using hidx
        · have hEq := partitionAux_of_last I (pos := pos) (len := len) hlen hpos (by omega)
          have hrem_le : n - pos ≤ yL.length := by
            have h0 := hcond 0 (Nat.zero_lt_succ m') (by rw [hEq]; simp)
            simpa [hEq] using h0
          rw [decryptAux]
          by_cases hcond_len : len ≤ yL.length ∧ pos + len ≤ n
          · have hposlen : pos + len = n := by omega
            have hnot_lt : ¬ pos + len < n := by omega
            simp only [hpos, hcond_len, and_self, hnot_lt, dite_true, ↓reduceIte]
            by_cases hge : pos ≤ idx.val
            · have hlt : pos ≤ idx.val ∧ idx.val < pos + len := ⟨hge, by omega⟩
              simp only [hlt, and_self, dite_true]
              have hk0 : 0 < (partitionAux I pos len hlen).length := by rw [hEq]; simp
              have hi0 : idx.val - pos < (partitionAux I pos len hlen)[0] := by
                simpa [hEq] using show idx.val - pos < n - pos by omega
              have hkey_idx : blockKeystream y I N₀ hN₀ idx = y (idx.val - pos) :=
                hkey idx 0 hk0 (idx.val - pos) hi0 (by simp; omega)
              rw [hyL (idx.val - pos) (by omega), ieatdEncrypt_apply, hkey_idx]
              exact xor_cancel_right (I idx) (y (idx.val - pos))
            · have hnot : ¬ (pos ≤ idx.val ∧ idx.val < pos + len) := by omega
              simp only [hnot, dite_false]
              exact hacc idx (by omega)
          · simp only [hpos, hcond_len, dite_true, dite_false]
            have hmin : min (n - pos) yL.length = n - pos := Nat.min_eq_left hrem_le
            by_cases hge : pos ≤ idx.val
            · have hlt : pos ≤ idx.val ∧ idx.val < pos + min (n - pos) yL.length := by
                rw [hmin]; exact ⟨hge, by omega⟩
              simp only [hlt, and_self, dite_true]
              have hk0 : 0 < (partitionAux I pos len hlen).length := by rw [hEq]; simp
              have hi0 : idx.val - pos < (partitionAux I pos len hlen)[0] := by
                simpa [hEq] using show idx.val - pos < n - pos by omega
              have hkey_idx : blockKeystream y I N₀ hN₀ idx = y (idx.val - pos) :=
                hkey idx 0 hk0 (idx.val - pos) hi0 (by simp; omega)
              rw [hyL (idx.val - pos) (by omega), ieatdEncrypt_apply, hkey_idx]
              exact xor_cancel_right (I idx) (y (idx.val - pos))
            · have hnot : ¬ (pos ≤ idx.val ∧ idx.val < pos + min (n - pos) yL.length) := by omega
              simp only [hnot, dite_false]
              exact hacc idx (by omega)
    · have hEq := partitionAux_of_ge I (pos := pos) (len := len) hlen (by omega)
      simp only [hEq, List.take_nil, List.sum_nil, Nat.add_zero] at hidx
      rw [decryptAux]
      simp only [hpos, dite_false]
      exact hacc idx hidx

/-- Partial decryption theorem (`main.tex:352-375, 415-424`): if `yL` agrees with the master
keystream `y` on `0 .. yL.length - 1`, and the first `m` block lengths of `I` satisfy
`eq:condition` (`N(r) ≤ N_{Y^L}`), then `ieatdDecryptEquiv` recovers every pixel in the first
`m` blocks of `I` identically. -/
public theorem ieatdDecryptEquiv_prefix_eq (y : ℕ → Pixel) {n : ℕ} (I : Image n)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (yL : List Pixel)
    (hyL : ∀ i (hi : i < yL.length), yL[i] = y i) (m : ℕ)
    (hcond : ∀ r, r < m → ∀ (hmem : r < (blockLengths I N₀ hN₀).length),
      (blockLengths I N₀ hN₀)[r] ≤ yL.length)
    (idx : Fin n) (hidx : idx.val < ((blockLengths I N₀ hN₀).take m).sum) :
    ieatdDecryptEquiv N₀ hN₀ yL (ieatdEncrypt y N₀ hN₀ I) idx = I idx := by
  apply decryptAux_prefix_eq y I N₀ hN₀ yL hyL 0 N₀ hN₀ (constImage n 0) m
  · intro _ h; omega
  · intro j k hk i hi hj
    have hj_eq : j.val = ((blockLengths I N₀ hN₀).take k).sum + i := by
      simpa [blockLengths_eq_partitionAux] using hj
    have hj_lt : ((blockLengths I N₀ hN₀).take k).sum + i < n := hj_eq ▸ j.isLt
    have hj' : j = ⟨((blockLengths I N₀ hN₀).take k).sum + i, hj_lt⟩ := Fin.ext hj_eq
    rw [hj']
    exact blockKeystream_prefixSum_add y I N₀ hN₀ hk hi hj_lt
  · exact hcond
  · simpa [blockLengths_eq_partitionAux] using hidx

/-- Full equivalent-key decryption theorem for IEATD (`main.tex:352-379`): if `yL` agrees with
the master keystream `y` on `0 .. yL.length - 1` and `maxBlockLen I N₀ hN₀ ≤ yL.length`
(so condition `eq:condition` holds for every block of `I`), then `ieatdDecryptEquiv` recovers
100% of the plain-image `I` from `I'`. -/
public theorem ieatdDecryptEquiv_ieatdEncrypt (y : ℕ → Pixel) {n : ℕ} (I : Image n)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (yL : List Pixel)
    (hyL : ∀ i (hi : i < yL.length), yL[i] = y i)
    (hmax : maxBlockLen I N₀ hN₀ ≤ yL.length) :
    ieatdDecryptEquiv N₀ hN₀ yL (ieatdEncrypt y N₀ hN₀ I) = I := by
  funext idx
  apply ieatdDecryptEquiv_prefix_eq y I N₀ hN₀ yL hyL (blockLengths I N₀ hN₀).length
  · intro r _ hmem
    exact le_trans (le_maxBlockLen I N₀ hN₀ (List.getElem_mem hmem)) hmax
  · rw [List.take_length, blockLengths_sum]
    exact idx.isLt

/-! ### Section 3.2: Brightness monotonicity, `Y^L_{255}`, and `O((HW)^2)` complexity -/

/-- When `n ≤ 2 * N₀ + 255` and `N₀ < n`, the all-255 image partitions into `[N₀, n - N₀]`,
so its longest block `max N₀ (n - N₀)` bounds every block length of every plain-image `I`. -/
public theorem maxBlockLen_const255_maximal_of_le {n N₀ : ℕ} (hN₀ : 0 < N₀)
    (hlt : N₀ < n) (hsmall : n ≤ 2 * N₀ + 255) (I : Image n) :
    maxBlockLen I N₀ hN₀ ≤ maxBlockLen (constImage n 255) N₀ hN₀ := by
  have h255 : blockLengths (constImage n 255) N₀ hN₀ = [N₀, n - N₀] := by
    have hmean : blockMeanFloor (constImage n 255) 0 N₀ = 255 :=
      blockMeanFloor_const 255 hN₀ (by omega)
    have h1 := partitionAux_of_step (constImage n 255) (pos := 0) (len := N₀) hN₀ (by omega)
    simp only [Nat.zero_add, hmean] at h1
    have h2 := partitionAux_of_last (constImage n 255) (pos := N₀) (len := N₀ + 255)
      (Nat.add_pos_left hN₀ 255) hlt (by linarith)
    rw [blockLengths_eq_partitionAux, h1]
    exact congrArg (N₀ :: ·) h2
  have hmax255 : maxBlockLen (constImage n 255) N₀ hN₀ = max N₀ (n - N₀) := by
    rw [maxBlockLen_eq_foldr, h255]
    simp
  rw [hmax255, maxBlockLen_le_iff]
  intro L hL
  rw [List.mem_iff_getElem] at hL
  obtain ⟨k, hk, rfl⟩ := hL
  have hI_step := partitionAux_of_step I (pos := 0) (len := N₀) hN₀ (by omega)
  simp only [Nat.zero_add] at hI_step
  cases k with
  | zero =>
    have h0 : (blockLengths I N₀ hN₀)[0] = N₀ := by
      simp [blockLengths_eq_partitionAux, hI_step]
    rw [h0]
    exact le_max_left _ _
  | succ k' =>
    have htail_sum : (partitionAux I N₀ (N₀ + blockMeanFloor I 0 N₀) (by omega)).sum = n - N₀ :=
      partitionAux_sum I N₀ (N₀ + blockMeanFloor I 0 N₀) (by omega)
    have hk' : k' < (partitionAux I N₀ (N₀ + blockMeanFloor I 0 N₀) (by omega)).length := by
      simp only [blockLengths_eq_partitionAux, hI_step, List.length_cons] at hk; omega
    have heq : (blockLengths I N₀ hN₀)[k' + 1] =
        (partitionAux I N₀ (N₀ + blockMeanFloor I 0 N₀) (by omega))[k'] := by
      simp [blockLengths_eq_partitionAux, hI_step]
    have hmem_tail : (blockLengths I N₀ hN₀)[k' + 1] ∈
        partitionAux I N₀ (N₀ + blockMeanFloor I 0 N₀) (by omega) := by
      rw [heq]
      exact List.getElem_mem hk'
    have hle_sum : (blockLengths I N₀ hN₀)[k' + 1] ≤ n - N₀ := by
      rw [← htail_sum]
      exact List.le_sum_of_mem hmem_tail
    exact le_trans hle_sum (le_max_right _ _)

/-- For constant images, brighter images produce no more blocks (`main.tex:417`): if
`c₁ ≤ c₂`, then `(blockLengths (constImage n c₂) N₀).length` is at most
`(blockLengths (constImage n c₁) N₀).length`. -/
public theorem blockLengths_const_length_antitone {n N₀ : ℕ} (hN₀ : 0 < N₀)
    {c₁ c₂ : Pixel} (hc : c₁.toNat ≤ c₂.toNat) :
    (blockLengths (constImage n c₂) N₀ hN₀).length ≤
      (blockLengths (constImage n c₁) N₀ hN₀).length := by
  have haux : ∀ d pos₁ pos₂ len₁ len₂ (hl₁ : 0 < len₁) (hl₂ : 0 < len₂),
      n - pos₁ = d → pos₁ ≤ pos₂ → len₁ ≤ len₂ →
      (partitionAux (constImage n c₂) pos₂ len₂ hl₂).length ≤
        (partitionAux (constImage n c₁) pos₁ len₁ hl₁).length := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro pos₁ pos₂ len₁ len₂ hl₁ hl₂ hd hpos hlen
      by_cases hp₂ : pos₂ < n
      · have hp₁ : pos₁ < n := by omega
        by_cases hs₂ : pos₂ + len₂ < n
        · have hs₁ : pos₁ + len₁ < n := by omega
          rw [partitionAux_of_step (constImage n c₂) hl₂ hs₂,
            partitionAux_of_step (constImage n c₁) hl₁ hs₁]
          simp only [List.length_cons]
          have hm₁ : blockMeanFloor (constImage n c₁) pos₁ len₁ = c₁.toNat :=
            blockMeanFloor_const c₁ hl₁ (by omega)
          have hm₂ : blockMeanFloor (constImage n c₂) pos₂ len₂ = c₂.toNat :=
            blockMeanFloor_const c₂ hl₂ (by omega)
          simp only [hm₁, hm₂]
          exact Nat.succ_le_succ (ih (n - (pos₁ + len₁)) (by omega) (pos₁ + len₁) (pos₂ + len₂)
            (len₁ + c₁.toNat) (len₂ + c₂.toNat) (by omega) (by omega) rfl (by omega) (by omega))
        · rw [partitionAux_of_last (constImage n c₂) hl₂ hp₂ (by omega)]
          simp only [List.length_singleton]
          have hne : partitionAux (constImage n c₁) pos₁ len₁ hl₁ ≠ [] :=
            (partitionAux_ne_nil_iff _ _ _ _).mpr hp₁
          exact List.length_pos_of_ne_nil hne
      · rw [partitionAux_of_ge (constImage n c₂) hl₂ (by omega)]
        simp
  exact haux n 0 0 N₀ N₀ hN₀ hN₀ (by omega) le_rfl le_rfl

/-- Source note on `main.tex:348-349, 377-379, 417, 719-721`: even for even `n` and `N₀ < n / 2`,
the all-255 image does NOT universally maximize `maxBlockLen` (nor is `maxBlockLen` monotone in
image brightness). At `n = 264, N₀ = 1`, `I_255` has partition `[1, 256, 7]` (`s = 3`,
`maxBlockLen = 256`), whereas lowering pixel `0` from `255` to `2` yields a strictly darker image
with partition `[1, 3, 258, 2]` (`s = 4 > 3`, `maxBlockLen = 258 > 256`). Thus `eq:condition`
(`N(k) ≤ N_{Y^L}`) is genuinely needed even when `Y^L = Y^L_{255}`. -/
public theorem const255_not_always_longest_block :
    let I255 : Image 264 := constImage 264 255
    let Idark : Image 264 := fun i ↦ if i.val = 0 then (2 : Pixel) else 255
    (∀ i : Fin 264, (Idark i).toNat ≤ (I255 i).toNat) ∧
    (blockLengths I255 1 (by omega)).length < (blockLengths Idark 1 (by omega)).length ∧
    maxBlockLen I255 1 (by omega) < maxBlockLen Idark 1 (by omega) := by
  intro I255 Idark
  have hlen255 : blockLengths I255 1 (by omega) = [1, 256, 7] := by
    have hm0 : blockMeanFloor I255 0 1 = 255 := blockMeanFloor_const 255 (by omega) (by omega)
    have hm1 : blockMeanFloor I255 1 256 = 255 := blockMeanFloor_const 255 (by omega) (by omega)
    have hs0 := partitionAux_of_step I255 (pos := 0) (len := 1) (by omega) (by omega)
    have hs1 := partitionAux_of_step I255 (pos := 1) (len := 256) (by omega) (by omega)
    have hs2 := partitionAux_of_last I255 (pos := 257) (len := 511) (by omega) (by omega) (by omega)
    simpa [blockLengths_eq_partitionAux, hm0, hm1, hs1, hs2] using hs0
  have hlenDark : blockLengths Idark 1 (by omega) = [1, 3, 258, 2] := by
    have hm0 : blockMeanFloor Idark 0 1 = 2 := by
      rw [blockMeanFloor_eq_list_div]
      decide
    have hm1 : blockMeanFloor Idark 1 3 = 255 := by
      have hc : blockMeanFloor Idark 1 3 = blockMeanFloor I255 1 3 := by
        apply blockMeanFloor_congr
        intro i _ hlt
        simp [Idark, I255, constImage]
      rw [hc]
      exact blockMeanFloor_const 255 (by omega) (by omega)
    have hm2 : blockMeanFloor Idark 4 258 = 255 := by
      have hc : blockMeanFloor Idark 4 258 = blockMeanFloor I255 4 258 := by
        apply blockMeanFloor_congr
        intro i _ hlt
        simp [Idark, I255, constImage]
      rw [hc]
      exact blockMeanFloor_const 255 (by omega) (by omega)
    have hs0 := partitionAux_of_step Idark (pos := 0) (len := 1) (by omega) (by omega)
    have hs1 := partitionAux_of_step Idark (pos := 1) (len := 3) (by omega) (by omega)
    have hs2 := partitionAux_of_step Idark (pos := 4) (len := 258) (by omega) (by omega)
    have hs3 := partitionAux_of_last Idark (pos := 262) (len := 513)
      (by omega) (by omega) (by omega)
    simpa [blockLengths_eq_partitionAux, hm0, hm1, hm2, hs1, hs2, hs3] using hs0
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp only [Idark, I255, constImage]
    split_ifs <;> decide
  · rw [hlen255, hlenDark]; decide
  · rw [maxBlockLen_eq_foldr, maxBlockLen_eq_foldr, hlen255, hlenDark]; decide

/-- Exact number of inner product terms evaluated when computing autocorrelation `R(t)` over all
lags `t ∈ {1, ..., ⌊n / 2⌋ - 1}` (`main.tex:344-346, 380`). -/
@[expose] public def cpaAutocorrOps (n : ℕ) : ℕ :=
  ∑ t ∈ Finset.Ico 1 (n / 2), (n - t)

/-- Exact closed-form inner-loop operation count for even image size `n = 2 * L`:
`2 * cpaAutocorrOps (2 * L) = 3 * L * (L - 1)`, establishing `Θ((HW)^2)` time complexity
instead of `O(HW)` (`main.tex:380`). -/
public theorem cpaAutocorrOps_even_closed_form (L : ℕ) :
    2 * cpaAutocorrOps (2 * L) = 3 * L * (L - 1) := by
  unfold cpaAutocorrOps
  have hdiv : 2 * L / 2 = L := Nat.mul_div_cancel_left L (by omega)
  rw [hdiv]
  induction L with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hshift :
          (∑ t ∈ Finset.Ico 1 (m + 1), (2 * (m + 2) - t)) =
            (∑ t ∈ Finset.Ico 1 (m + 1), (2 * (m + 1) - t)) + 2 * m := by
        have hcongr : ∀ t ∈ Finset.Ico 1 (m + 1),
            2 * (m + 2) - t = (2 * (m + 1) - t) + 2 := by
          intro t ht
          have := Finset.mem_Ico.mp ht
          omega
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const,
          Nat.card_Ico, smul_eq_mul]
        omega
      rw [hshift]
      have hsub : 2 * (m + 2) - (m + 1) = m + 3 := by omega
      rw [hsub]
      have hih : 2 * ∑ t ∈ Finset.Ico 1 (m + 1), (2 * (m + 1) - t) = 3 * (m + 1) * m := by
        simpa using ih
      have hsub2 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsub2]
      linarith

/-- Explicit quadratic `Θ(n^2)` bounds for the autocorrelation CPA (`main.tex:380`):
for even `n ≥ 4`, `n ^ 2 / 8 ≤ cpaAutocorrOps n ≤ n ^ 2`. -/
public theorem cpaAutocorrOps_quadratic_bounds {n : ℕ} (hn : Even n) (h4 : 4 ≤ n) :
    n ^ 2 / 8 ≤ cpaAutocorrOps n ∧ cpaAutocorrOps n ≤ n ^ 2 := by
  rcases hn with ⟨L, rfl⟩
  have h2L : L + L = 2 * L := by omega
  rw [h2L] at h4 ⊢
  have hcf := cpaAutocorrOps_even_closed_form L
  have hL : 2 ≤ L := by omega
  have hsub : L - 1 + 1 = L := by omega
  have hsq : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
  rw [hsq]
  constructor
  · apply Nat.div_le_of_le_mul
    have hmul : 4 * L ^ 2 ≤ 4 * (3 * L * (L - 1)) := by nlinarith
    omega
  · have hmul : 3 * L * (L - 1) ≤ 2 * (4 * L ^ 2) := by nlinarith
    omega

/-! ### Section 3.3: Known-plaintext attack on IEATD (`sec:IEATD:kpa`, `main.tex:382-472`) -/

/-- Adjacent-block prefix match (`main.tex:390`): for every `k + 1 < s` and every
`i < min N(k) N(k + 1)`, the adjacent keystream blocks satisfy `Y^(k)(i) = Y^(k + 1)(i)`. -/
public theorem blockKeystream_adjacent_match (y : ℕ → Pixel) {n : ℕ} (I : Image n)
    (N₀ : ℕ) (hN₀ : 0 < N₀) {k i : ℕ}
    (hk : k + 1 < (blockLengths I N₀ hN₀).length)
    (hi₁ : i < (blockLengths I N₀ hN₀)[k]'(by omega))
    (hi₂ : i < (blockLengths I N₀ hN₀)[k + 1])
    (hb₁ : ((blockLengths I N₀ hN₀).take k).sum + i < n)
    (hb₂ : ((blockLengths I N₀ hN₀).take (k + 1)).sum + i < n) :
    blockKeystream y I N₀ hN₀ ⟨((blockLengths I N₀ hN₀).take k).sum + i, hb₁⟩ =
      blockKeystream y I N₀ hN₀ ⟨((blockLengths I N₀ hN₀).take (k + 1)).sum + i, hb₂⟩ := by
  rw [blockKeystream_prefixSum_add y I N₀ hN₀ (by omega) hi₁ hb₁,
    blockKeystream_prefixSum_add y I N₀ hN₀ hk hi₂ hb₂]

/-- For all non-penultimate indices `k + 2 < s`, `N(k) ≤ N(k + 1)`, so adjacent-block prefix
agreement holds for every `i < N(k)` (`main.tex:390`). -/
public theorem blockKeystream_adjacent_match_of_init (y : ℕ → Pixel) {n : ℕ} (I : Image n)
    (N₀ : ℕ) (hN₀ : 0 < N₀) {k i : ℕ}
    (hk : k + 2 < (blockLengths I N₀ hN₀).length)
    (hi : i < (blockLengths I N₀ hN₀)[k]'(by omega))
    (hb₁ : ((blockLengths I N₀ hN₀).take k).sum + i < n)
    (hb₂ : ((blockLengths I N₀ hN₀).take (k + 1)).sum + i < n) :
    blockKeystream y I N₀ hN₀ ⟨((blockLengths I N₀ hN₀).take k).sum + i, hb₁⟩ =
      blockKeystream y I N₀ hN₀ ⟨((blockLengths I N₀ hN₀).take (k + 1)).sum + i, hb₂⟩ :=
  blockKeystream_adjacent_match y I N₀ hN₀ (by omega) hi
    (lt_of_lt_of_le hi (blockLengths_mono_step I N₀ hN₀ hk)) hb₁ hb₂

/-- Check whether two equal-length slices `[pos, pos + len)` and `[pos + len, pos + 2 * len)`
of `Y` coincide (`main.tex:399, 407`). -/
@[expose] public def sliceMatchesNext {n : ℕ} (Y : Image n) (pos len : ℕ) : Bool :=
  (List.range len).all fun i ↦
    if h₂ : pos + len + i < n then
      decide (Y ⟨pos + i, by omega⟩ = Y ⟨pos + len + i, h₂⟩)
    else
      false

/-- Recursive loop for Steps 2b–2c of the KPA brute-force `N₀` verifier (`main.tex:402-410`). -/
@[expose] public def kpaVerifyLoop {n : ℕ} (I Y : Image n) (pos len : ℕ) (hlen : 0 < len) : Bool :=
  if pos + 2 * len > n then
    true
  else if sliceMatchesNext Y pos len then
    kpaVerifyLoop I Y (pos + len) (len + blockMeanFloor I pos len) (by omega)
  else
    false
termination_by n - pos
decreasing_by omega

/-- Brute-force `N₀` verification predicate for candidate `j ≥ 1`
(`main.tex:397-411`, Steps 2a–2c). -/
@[expose] public def kpaVerifyN0 {n : ℕ} (I Y : Image n) (j : ℕ) : Bool :=
  if hj : 0 < j ∧ 2 * j ≤ n then
    if sliceMatchesNext Y 0 j then
      kpaVerifyLoop I Y j (j + blockMeanFloor I 0 j) (by omega)
    else
      false
  else
    false

/-- Helper: `sliceMatchesNext Y pos len = true` iff `pos + 2 * len ≤ n` and every `i < len`
matches `Y (pos + i) = Y (pos + len + i)`. -/
public theorem sliceMatchesNext_eq_true_iff {n : ℕ} (Y : Image n) (pos len : ℕ) :
    sliceMatchesNext Y pos len = true ↔
      ∀ i < len, ∃ h₂ : pos + len + i < n, Y ⟨pos + i, by omega⟩ = Y ⟨pos + len + i, h₂⟩ := by
  unfold sliceMatchesNext
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have hmem := h i (List.mem_range.mpr hi)
    split_ifs at hmem with h₂
    exact ⟨h₂, of_decide_eq_true hmem⟩
  · intro h i hi
    obtain ⟨h₂, heq⟩ := h i (List.mem_range.mp hi)
    simp [h₂, heq]

/-- `kpaVerifyLoop` depends on `Y` only at indices `≥ pos`. -/
public theorem kpaVerifyLoop_congr {n : ℕ} (I Y₁ Y₂ : Image n) (pos : ℕ) :
    ∀ len (hlen : 0 < len),
      (∀ idx : Fin n, pos ≤ idx.val → Y₁ idx = Y₂ idx) →
      kpaVerifyLoop I Y₁ pos len hlen = kpaVerifyLoop I Y₂ pos len hlen := by
  induction hn : n - pos using Nat.strong_induction_on generalizing pos with
  | ind d ih =>
    intro len hlen hcongr
    conv_lhs => rw [kpaVerifyLoop]
    conv_rhs => rw [kpaVerifyLoop]
    by_cases hgt : pos + 2 * len > n
    · simp [hgt]
    · simp only [hgt, ↓reduceIte]
      have hslice : sliceMatchesNext Y₁ pos len = sliceMatchesNext Y₂ pos len := by
        unfold sliceMatchesNext
        congr 1
        funext i
        split_ifs with h₂
        · rw [hcongr ⟨pos + i, by omega⟩ (by dsimp only; omega),
            hcongr ⟨pos + len + i, h₂⟩ (by dsimp only; omega)]
        · rfl
      rw [hslice]
      split_ifs
      · exact ih (n - (pos + len)) (by omega) (pos + len) rfl
          (len + blockMeanFloor I pos len) (by omega)
          (fun idx hidx ↦ hcongr idx (by omega))
      · rfl

/-- Characterization of acceptance by `kpaVerifyN0` when `0 < j` and `2 * j ≤ n`. -/
public theorem kpaVerifyN0_eq_true_iff {n : ℕ} (I Y : Image n) {j : ℕ}
    (hj : 0 < j) (h2j : 2 * j ≤ n) :
    kpaVerifyN0 I Y j = true ↔
      sliceMatchesNext Y 0 j = true ∧
        kpaVerifyLoop I Y j (j + blockMeanFloor I 0 j) (by omega) = true := by
  unfold kpaVerifyN0
  have hcond : 0 < j ∧ 2 * j ≤ n := ⟨hj, h2j⟩
  simp only [hcond, and_self, dite_true]
  by_cases hs : sliceMatchesNext Y 0 j = true
  · simp [hs]
  · simp [hs]

/-- Soundness of the KPA brute-force verifier (`sec:IEATD:kpa`, `main.tex:394-411`): for any
plain-image `I`, master keystream `y`, and true secret key `1 ≤ N₀` with `2 * N₀ ≤ n`
(in particular `0 < N₀ < L = ⌊n / 2⌋`), `kpaVerifyN0` accepts `j = N₀` on `Y = I ⊕ I'`. -/
public theorem kpaVerifyN0_sound (y : ℕ → Pixel) {n : ℕ} (I : Image n)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (h2 : 2 * N₀ ≤ n) :
    kpaVerifyN0 I (xorImage I (ieatdEncrypt y N₀ hN₀ I)) N₀ = true := by
  rw [xorImage_ieatdEncrypt]
  set Y := blockKeystream y I N₀ hN₀
  have hloop : ∀ pos len (hlen : 0 < len),
      (∀ idx : Fin n, ∀ k (hk : k < (partitionAux I pos len hlen).length)
          (i : ℕ) (hi : i < (partitionAux I pos len hlen)[k]),
          idx.val = pos + ((partitionAux I pos len hlen).take k).sum + i →
          Y idx = y i) →
      kpaVerifyLoop I Y pos len hlen = true := by
    intro pos
    induction hn : n - pos using Nat.strong_induction_on generalizing pos with
    | ind d ih =>
      intro len hlen hkey
      rw [kpaVerifyLoop]
      by_cases hgt : pos + 2 * len > n
      · simp [hgt]
      · simp only [hgt, ↓reduceIte]
        have hstep : pos + len < n := by omega
        have hEq := partitionAux_of_step I (pos := pos) (len := len) hlen hstep
        have hpos' : pos + len < n := hstep
        set len' := len + blockMeanFloor I pos len
        have hlen_le' : len ≤ len' := Nat.le_add_right _ _
        have hnext_ge : len ≤ (partitionAux I (pos + len) len' (by omega))[0]'(by
            have hne := (partitionAux_ne_nil_iff I (pos + len) len' (by omega)).mpr hpos'
            exact List.length_pos_of_ne_nil hne) := by
          by_cases hs' : (pos + len) + len' < n
          · have hEq' := partitionAux_of_step I (pos := pos + len) (len := len') (by omega) hs'
            simp only [hEq', List.getElem_cons_zero]
            exact hlen_le'
          · have hEq' := partitionAux_of_last I (pos := pos + len) (len := len') (by omega)
              hpos' (by omega)
            simp only [hEq', List.getElem_cons_zero]
            omega
        have hmatch : sliceMatchesNext Y pos len = true := by
          rw [sliceMatchesNext_eq_true_iff]
          intro i hi
          have h₂ : pos + len + i < n := by omega
          refine ⟨h₂, ?_⟩
          have hk0 : 0 < (partitionAux I pos len hlen).length := by rw [hEq]; simp
          have hi0 : i < (partitionAux I pos len hlen)[0] := by simpa [hEq] using hi
          have hne1 := (partitionAux_ne_nil_iff I (pos + len) len' (by omega)).mpr hpos'
          have hk1 : 1 < (partitionAux I pos len hlen).length := by
            rw [hEq, List.length_cons]
            exact Nat.succ_lt_succ (List.length_pos_of_ne_nil hne1)
          have hi1 : i < (partitionAux I pos len hlen)[1] := by
            have heq1 : (partitionAux I pos len hlen)[1] =
                (partitionAux I (pos + len) len' (by omega))[0]'(
                  List.length_pos_of_ne_nil hne1) := by
              simp only [hEq, List.getElem_cons_succ]
              rfl
            rw [heq1]
            exact lt_of_lt_of_le hi hnext_ge
          have hv1 : Y ⟨pos + i, by omega⟩ = y i :=
            hkey ⟨pos + i, by omega⟩ 0 hk0 i hi0 (by simp)
          have hv2 : Y ⟨pos + len + i, h₂⟩ = y i :=
            hkey ⟨pos + len + i, h₂⟩ 1 hk1 i hi1 (by simp [hEq])
          rw [hv1, hv2]
        simp only [hmatch, ↓reduceIte]
        apply ih (n - (pos + len)) (by omega) (pos + len) rfl len' (by omega)
        intro idx k hk i hi hidx
        have hk' : k + 1 < (partitionAux I pos len hlen).length := by
          rw [hEq]; simpa using hk
        have hi' : i < (partitionAux I pos len hlen)[k + 1] := by
          simpa [hEq] using hi
        apply hkey idx (k + 1) hk' i hi'
        simpa [hEq, List.take_succ_cons, List.sum_cons, Nat.add_assoc] using hidx
  have hkey0 : ∀ idx : Fin n, ∀ k (hk : k < (partitionAux I 0 N₀ hN₀).length)
      (i : ℕ) (hi : i < (partitionAux I 0 N₀ hN₀)[k]),
      idx.val = 0 + ((partitionAux I 0 N₀ hN₀).take k).sum + i →
      Y idx = y i := by
    intro idx k hk i hi hidx
    have hidx_eq : idx.val = ((blockLengths I N₀ hN₀).take k).sum + i := by
      simpa [blockLengths_eq_partitionAux] using hidx
    have hidx_lt : ((blockLengths I N₀ hN₀).take k).sum + i < n := hidx_eq ▸ idx.isLt
    have hidx' : idx = ⟨((blockLengths I N₀ hN₀).take k).sum + i, hidx_lt⟩ := Fin.ext hidx_eq
    rw [hidx']
    exact blockKeystream_prefixSum_add y I N₀ hN₀ hk hi hidx_lt
  unfold kpaVerifyN0
  have hcond : 0 < N₀ ∧ 2 * N₀ ≤ n := ⟨hN₀, h2⟩
  simp only [hcond, and_self, dite_true]
  have hstep0 : 0 + N₀ < n := by omega
  have hEq0 := partitionAux_of_step I (pos := 0) (len := N₀) hN₀ hstep0
  set len1 := N₀ + blockMeanFloor I 0 N₀
  have hne1 := (partitionAux_ne_nil_iff I (0 + N₀) len1 (by omega)).mpr hstep0
  have hnext0 :
      N₀ ≤ (partitionAux I (0 + N₀) len1 (by omega))[0]'(List.length_pos_of_ne_nil hne1) := by
    by_cases hs1 : (0 + N₀) + len1 < n
    · have hEq1 := partitionAux_of_step I (pos := 0 + N₀) (len := len1) (by omega) hs1
      simp only [hEq1, List.getElem_cons_zero]
      omega
    · have hEq1 := partitionAux_of_last I (pos := 0 + N₀) (len := len1) (by omega) hstep0 (by omega)
      simp only [hEq1, List.getElem_cons_zero]
      omega
  have hmatch0 : sliceMatchesNext Y 0 N₀ = true := by
    rw [sliceMatchesNext_eq_true_iff]
    intro i hi
    have h₂ : 0 + N₀ + i < n := by omega
    refine ⟨h₂, ?_⟩
    have hk0 : 0 < (partitionAux I 0 N₀ hN₀).length := by rw [hEq0]; simp
    have hi0 : i < (partitionAux I 0 N₀ hN₀)[0] := by simpa [hEq0] using hi
    have hk1 : 1 < (partitionAux I 0 N₀ hN₀).length := by
      rw [hEq0, List.length_cons]
      exact Nat.succ_lt_succ (List.length_pos_of_ne_nil hne1)
    have hi1 : i < (partitionAux I 0 N₀ hN₀)[1] := by
      have heq1 : (partitionAux I 0 N₀ hN₀)[1] =
          (partitionAux I (0 + N₀) len1 (by omega))[0]'(List.length_pos_of_ne_nil hne1) := by
        simp only [hEq0, List.getElem_cons_succ]
        rfl
      rw [heq1]
      exact lt_of_lt_of_le hi hnext0
    have hv1 : Y ⟨0 + i, by omega⟩ = y i := hkey0 ⟨0 + i, by omega⟩ 0 hk0 i hi0 (by simp)
    have hv2 : Y ⟨0 + N₀ + i, h₂⟩ = y i := hkey0 ⟨0 + N₀ + i, h₂⟩ 1 hk1 i hi1 (by simp [hEq0])
    rw [hv1, hv2]
  simp only [hmatch0, ↓reduceIte]
  apply hloop N₀ len1 (by omega)
  intro idx k hk i hi hidx
  have hk' : k + 1 < (partitionAux I 0 N₀ hN₀).length := by
    rw [hEq0]; simpa using hk
  have hi' : i < (partitionAux I 0 N₀ hN₀)[k + 1] := by
    simpa [hEq0] using hi
  apply hkey0 idx (k + 1) hk' i hi'
  simpa [hEq0, List.take_succ_cons, List.sum_cons, Nat.add_assoc] using hidx

/-- Helper finding the starting offset and length of a longest block in `lens`. -/
@[expose] public def longestBlockRangeAux (off : ℕ) : List ℕ → ℕ × ℕ
  | [] => (off, 0)
  | len :: rest =>
      let (bestOff, bestLen) := longestBlockRangeAux (off + len) rest
      if bestLen ≤ len then (off, len) else (bestOff, bestLen)

/-- Extract the longest keystream block `Y^{L'}` from a known plain-image `I`, cipher-image `I'`,
and recovered `N₀` (`main.tex:413-414`). -/
@[expose] public def extractLongestKeystream {n : ℕ} (I I' : Image n)
    (N₀ : ℕ) (hN₀ : 0 < N₀) : List Pixel :=
  let Y := xorImage I I'
  let (bestOff, bestLen) := longestBlockRangeAux 0 (blockLengths I N₀ hN₀)
  List.ofFn (fun i : Fin bestLen ↦
    if h : bestOff + i.val < n then Y ⟨bestOff + i.val, h⟩ else 0)

/-- The pair `(bestOff, bestLen)` returned by `longestBlockRangeAux` corresponds to an actual
block of maximal length. -/
private theorem longestBlockRangeAux_spec (off : ℕ) (lens : List ℕ) (hne : lens ≠ []) :
    ∃ k, ∃ hk : k < lens.length,
      longestBlockRangeAux off lens = (off + (lens.take k).sum, lens[k]) ∧
      lens[k] = lens.foldr max 0 := by
  induction lens generalizing off with
  | nil => exact absurd rfl hne
  | cons len rest ih =>
    cases rest with
    | nil =>
      refine ⟨0, by simp, ?_, by simp⟩
      simp [longestBlockRangeAux]
    | cons len2 rest2 =>
      obtain ⟨k', hk', hrec, hmax⟩ := ih (off + len) (by simp)
      by_cases hle : (len2 :: rest2)[k'] ≤ len
      · refine ⟨0, by simp, ?_, ?_⟩
        · rw [longestBlockRangeAux, hrec]
          simp [hle]
        · rw [List.foldr_cons, ← hmax]
          simp [Nat.max_eq_left hle]
      · refine ⟨k' + 1, by simpa using hk', ?_, ?_⟩
        · rw [longestBlockRangeAux, hrec]
          simp [hle, List.take_succ_cons, List.sum_cons, Nat.add_assoc]
        · rw [List.foldr_cons, ← hmax]
          simp [Nat.max_eq_right (by omega : len ≤ (len2 :: rest2)[k'])]

/-- Length and exact master-keystream agreement of `extractLongestKeystream` (`main.tex:413-414`):
from one known plain-image/cipher-image pair `(I, I')` and `N₀`, the extracted `Y^{L'}` has
length `maxBlockLen I N₀ hN₀` and agrees entrywise with the secret master keystream `y`. -/
public theorem extractLongestKeystream_spec (y : ℕ → Pixel) {n : ℕ} (hn : 0 < n) (I : Image n)
    (N₀ : ℕ) (hN₀ : 0 < N₀) :
    let yL := extractLongestKeystream I (ieatdEncrypt y N₀ hN₀ I) N₀ hN₀
    yL.length = maxBlockLen I N₀ hN₀ ∧ ∀ i (hi : i < yL.length), yL[i] = y i := by
  dsimp only
  have hne : blockLengths I N₀ hN₀ ≠ [] :=
    (partitionAux_ne_nil_iff I 0 N₀ hN₀).mpr hn
  obtain ⟨k, hk, hrange, hmax⟩ := longestBlockRangeAux_spec 0 (blockLengths I N₀ hN₀) hne
  have hlen : (extractLongestKeystream I (ieatdEncrypt y N₀ hN₀ I) N₀ hN₀).length =
      maxBlockLen I N₀ hN₀ := by
    simp [extractLongestKeystream, hrange, maxBlockLen_eq_foldr, hmax]
  refine ⟨hlen, ?_⟩
  intro i hi
  simp only [extractLongestKeystream, hrange, List.length_ofFn] at hi ⊢
  simp only [List.getElem_ofFn, Fin.val_cast, Nat.zero_add]
  have hbound : ((blockLengths I N₀ hN₀).take k).sum + i < n := by
    have hsplit := List.take_append_drop k (blockLengths I N₀ hN₀)
    have hsum : (blockLengths I N₀ hN₀).sum =
        ((blockLengths I N₀ hN₀).take k).sum + ((blockLengths I N₀ hN₀).drop k).sum := by
      conv_lhs => rw [← hsplit, List.sum_append]
    have hdrop := List.drop_eq_getElem_cons hk
    have htot := blockLengths_sum I N₀ hN₀
    rw [hdrop, List.sum_cons] at hsum
    omega
  simp only [hbound, dite_true, xorImage_ieatdEncrypt]
  exact blockKeystream_prefixSum_add y I N₀ hN₀ hk hi hbound

/-- End-to-end KPA decryption theorem (`sec:IEATD:kpa`, `main.tex:413-424`): given one known
plain-image `I_known` and its cipher-image under IEATD (with `N₀` confirmed by `kpaVerifyN0`),
the extracted equivalent key `(N₀, Y^{L'})` decrypts any target cipher-image `I_target'` whose
max block length is at most `maxBlockLen I_known N₀ hN₀`. -/
public theorem kpa_full_decryption (y : ℕ → Pixel) {n : ℕ} (hn : 0 < n)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (I_known I_target : Image n)
    (hdom : maxBlockLen I_target N₀ hN₀ ≤ maxBlockLen I_known N₀ hN₀) :
    let yL := extractLongestKeystream I_known (ieatdEncrypt y N₀ hN₀ I_known) N₀ hN₀
    ieatdDecryptEquiv N₀ hN₀ yL (ieatdEncrypt y N₀ hN₀ I_target) = I_target := by
  dsimp only
  obtain ⟨hlen, hspec⟩ := extractLongestKeystream_spec y hn I_known N₀ hN₀
  exact ieatdDecryptEquiv_ieatdEncrypt y I_target N₀ hN₀ _ hspec (hlen ▸ hdom)

end Papers.arxiv_2109_11718
