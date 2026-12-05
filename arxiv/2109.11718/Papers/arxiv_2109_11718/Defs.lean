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

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.BitVec
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for IEATD and IEACD (`arXiv:2109.11718`, Section 2)

This module formalizes the mathematical definitions of the two image encryption algorithms
analyzed in Section 2 (`sec:algorithm`, `main.tex:169-294`) of Sheng Liu, Chengqing Li, and
Qiao Hu, *"Cryptanalyzing two image encryption algorithms based on a first-order time-delay
system"* (`arXiv:2109.11718`):

1. **IEATD** (`ssec:IEATD`, `main.tex:176-225`): the discretized Ikeda time-delay chaotic map
   (`eq:Ikeda`), adaptive plain-image-dependent block partitioning (`eq:length`), keystream
   quantization and concatenation, and XOR confusion (`eq:confu`).
2. **IEACD** (`ssec:IEACD`, `main.tex:227-294`): the Logistic map (`eq:Logistic`) and rank
   permutation (`eq:permute1`), adaptive confusion (`eq:length2`, `eq:confusion`), crossover
   index permutation `u` (`eq:cal-ind`), two-round crossover diffusion (`eq:cdiff1`, `eq:cdiff2`),
   and inverse-index output permutation (`eq:permute2`).

All proofs are established strictly under standard Lean axioms.

## Main definitions

* `Pixel`, `Image`, `modAdd`, `modSub`, `xorImage`: 8-bit pixel arithmetic (`BitVec 8`) and
  raster-scanned images of length `n = H * W`.
* `IkedaParams`, `ikedaStep`, `ikedaMasterKeystream`: discretized Ikeda chaotic system
  (`eq:Ikeda`, `main.tex:181-192`).
* `logisticStep`, `logisticOrbit`, `logisticRankPerm`: Logistic map (`eq:Logistic`,
  `main.tex:234-237`) and descending rank permutation (`main.tex:241-242`).
* `blockMeanFloor`, `blockLengths`, `concatBlocks`, `blockKeystream`, `ieatdEncrypt`:
  IEATD adaptive block partitioning and encryption (`eq:length`, `eq:confu`).
* `crossoverIdx`, `crossoverPerm`: crossover index map `u` (`eq:cal-ind`, `main.tex:262-269`).
* `permuteStep1`, `diffRound1`, `diffRound2`, `permuteStep4`, `ieacdEncrypt`:
  the four phases of IEACD (`eq:permute1`–`eq:permute2`).

## Main results

* `blockLengths_sum`, `blockLengths_pos`, `blockLengths_mono_init`, `maxBlockLen_eq_last_or_penult`:
  structural properties of the adaptive partition, including that the longest block is either the
  last or penultimate block (`main.tex:203, 215`).
* `blockKeystream_prefixSum_add`: exact concatenation formula (`main.tex:213`).
* `crossoverPerm` and `crossoverIdx_not_injective_of_odd`: `u` is a bijection on `Fin n` when
  `Even n` (or `n = 1`), and fails injectivity for all odd `n ≥ 3`.
* `ieacd_eq_first` and `ieacd_eq_second`: algebraic identities `eq:first` (`main.tex:535-540`)
  and `eq:second` (`main.tex:542-548`).
-/

public section

namespace Papers.arxiv_2109_11718

/-! ### 8-bit pixels, modular arithmetic, and raster-scanned images -/

/-- An 8-bit gray-scale pixel value in `{0, ..., 255}`, represented canonically as `BitVec 8`
with bitwise XOR `^^^` and modulo-256 addition `+` / subtraction `-`. -/
public abbrev Pixel : Type := BitVec 8

/-- A raster-scanned 8-bit gray-scale image of `n = H * W` pixels (`main.tex:172`). -/
public abbrev Image (n : ℕ) : Type := Fin n → Pixel

/-- Modulo-256 addition `a ⊞ b = (a + b) mod 256` (`main.tex:276`). -/
@[expose] public def modAdd (a : Pixel) (b : ℕ) : Pixel :=
  a + BitVec.ofNat 8 b

/-- Modulo-256 subtraction `a ⊟ b = (a - b + 256) mod 256` (`main.tex:718`). -/
@[expose] public def modSub (a : Pixel) (b : ℕ) : Pixel :=
  a - BitVec.ofNat 8 b

/-- Pixel-wise XOR of two images `I₀ ⊕ I₁` (`main.tex:557`). -/
@[expose] public def xorImage {n : ℕ} (I₀ I₁ : Image n) : Image n :=
  fun i ↦ I₀ i ^^^ I₁ i

/-- Integer value of modulo-256 addition `modAdd a b`. -/
@[simp]
public theorem modAdd_toNat (a : Pixel) (b : ℕ) :
    (modAdd a b).toNat = (a.toNat + b) % 256 := by
  change (a + BitVec.ofNat 8 b).toNat = (a.toNat + b) % 256
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  simp [Nat.add_mod]

/-- Left cancellation of `modAdd` by `modSub`. -/
@[simp]
public theorem modSub_modAdd (a : Pixel) (b : ℕ) :
    modSub (modAdd a b) b = a := by
  change (a + BitVec.ofNat 8 b) - BitVec.ofNat 8 b = a
  exact add_sub_cancel_right a (BitVec.ofNat 8 b)

/-- Right cancellation of `modSub` by `modAdd`. -/
@[simp]
public theorem modAdd_modSub (a : Pixel) (b : ℕ) :
    modAdd (modSub a b) b = a := by
  change (a - BitVec.ofNat 8 b) + BitVec.ofNat 8 b = a
  exact sub_add_cancel a (BitVec.ofNat 8 b)

/-- Entrywise evaluation of `xorImage`. -/
public theorem xorImage_apply {n : ℕ} (I₀ I₁ : Image n) (i : Fin n) :
    xorImage I₀ I₁ i = I₀ i ^^^ I₁ i := rfl

/-- Commutativity of pixel-wise image XOR. -/
public theorem xorImage_comm {n : ℕ} (I₀ I₁ : Image n) :
    xorImage I₀ I₁ = xorImage I₁ I₀ := by
  funext i
  exact BitVec.xor_comm (I₀ i) (I₁ i)

/-- Self-cancellation of pixel-wise image XOR. -/
public theorem xorImage_self {n : ℕ} (I : Image n) :
    xorImage I I = fun _ ↦ 0 := by
  funext i
  exact BitVec.xor_self

/-- Left cancellation of pixel-wise image XOR. -/
public theorem xorImage_cancel_left {n : ℕ} (I₀ I₁ : Image n) :
    xorImage I₀ (xorImage I₀ I₁) = I₁ := by
  funext i
  exact xor_cancel_left (I₀ i) (I₁ i)

/-- Right cancellation of pixel-wise image XOR. -/
public theorem xorImage_cancel_right {n : ℕ} (I₀ I₁ : Image n) :
    xorImage (xorImage I₀ I₁) I₁ = I₀ := by
  funext i
  exact xor_cancel_right (I₀ i) (I₁ i)

/-! ### Discretized Ikeda chaotic system (`eq:Ikeda`, `main.tex:181-192`) -/

/-- Control parameters `(h, α, m)` of the discretized first-order time-delay Ikeda system
(`eq:Ikeda`, `main.tex:181-192`). -/
@[ext]
public structure IkedaParams where
  /-- Discretization step size `h ∈ [0.1, 1]`. -/
  h : ℝ
  /-- Decay coefficient `α ∈ [1, 6]`. -/
  α : ℝ
  /-- Nonlinear feedback gain `m ∈ [18, 20]`. -/
  m : ℝ

/-- Standard parameter-domain predicate `h ∈ [0.1, 1]`, `α ∈ [1, 6]`, `m ∈ [18, 20]`
(`main.tex:192`). -/
public def IkedaParams.InRange (p : IkedaParams) : Prop :=
  p.h ∈ Set.Icc (0.1 : ℝ) 1 ∧ p.α ∈ Set.Icc (1 : ℝ) 6 ∧ p.m ∈ Set.Icc (18 : ℝ) 20

/-- Characterization of `IkedaParams.InRange`. -/
public theorem IkedaParams.inRange_iff (p : IkedaParams) :
    p.InRange ↔
      p.h ∈ Set.Icc (0.1 : ℝ) 1 ∧ p.α ∈ Set.Icc (1 : ℝ) 6 ∧ p.m ∈ Set.Icc (18 : ℝ) 20 :=
  Iff.rfl

/-- One iteration step of the `M`-dimensional discretized Ikeda chaotic system (`eq:Ikeda`,
`main.tex:181-191`): shifts `X_j(k+1) = X_{j+1}(k)` for `j + 1 < M`, and updates the last
coordinate by `X_{M-1}(k+1) = X_{M-1}(k) + h * (-α * X_{M-1}(k) + m * sin(X_0(k)))`. -/
public noncomputable def ikedaStep {M : ℕ} (p : IkedaParams) (x : Fin M → ℝ) : Fin M → ℝ :=
  fun j ↦
    if hj : j.val + 1 < M then
      x ⟨j.val + 1, hj⟩
    else
      x j + p.h * (-p.α * x j + p.m * Real.sin (x ⟨0, Nat.pos_of_ne_zero (by omega)⟩))

/-- The origin `0 : Fin M → ℝ` is a fixed point of `ikedaStep` for all parameters `p`
and all dimensions `M` (since `sin 0 = 0`). -/
public theorem ikedaStep_zero {M : ℕ} (p : IkedaParams) :
    ikedaStep p (0 : Fin M → ℝ) = 0 := by
  funext j
  unfold ikedaStep
  split_ifs with hj
  · rfl
  · simp [Real.sin_zero]

/-- Quantization map `s ↦ ⌊s · 10^14⌋ mod 256` from real chaotic state to an 8-bit pixel
(`main.tex:208`). -/
public noncomputable def ikedaQuantize (s : ℝ) : Pixel :=
  BitVec.ofInt 8 ⌊s * (10 : ℝ) ^ (14 : ℕ)⌋

/-- Master chaotic byte sequence generated by iterating `ikedaStep` from initial state `x₀`
and quantizing the updated coordinate (`main.tex:205-209`). -/
public noncomputable def ikedaMasterKeystream {M : ℕ} (hM : 0 < M) (p : IkedaParams)
    (x₀ : Fin M → ℝ) (i : ℕ) : Pixel :=
  ikedaQuantize ((ikedaStep p)^[i] x₀ ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩)

/-! ### Logistic map and rank permutation (`eq:Logistic`, `main.tex:233-246`) -/

/-- One step of the Logistic map `q ↦ β * q * (1 - q)` (`eq:Logistic`, `main.tex:236`). -/
public def logisticStep (β q : ℝ) : ℝ :=
  β * q * (1 - q)

/-- The `i`-th iterate of the Logistic map from initial state `q₀` (`main.tex:241`). -/
public def logisticOrbit (β q₀ : ℝ) (i : ℕ) : ℝ :=
  (logisticStep β)^[i] q₀

/-- The closed unit interval `[0, 1]` is invariant under `logisticStep β` for `0 ≤ β ≤ 4`. -/
public theorem logisticStep_mem_Icc {β q : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β ≤ 4)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    logisticStep β q ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · unfold logisticStep
    exact mul_nonneg (mul_nonneg hβ0 hq0) (sub_nonneg.mpr hq1)
  · unfold logisticStep
    have hqprod : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
    nlinarith

/-- The open unit interval `(0, 1)` is invariant under `logisticStep β` for `0 < β < 4`. -/
public theorem logisticStep_mem_Ioo {β q : ℝ} (hβ0 : 0 < β) (hβ4 : β < 4)
    (hq0 : 0 < q) (hq1 : q < 1) :
    logisticStep β q ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · unfold logisticStep
    exact mul_pos (mul_pos hβ0 hq0) (sub_pos.mpr hq1)
  · unfold logisticStep
    have hqprod : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
    have hpos : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.mpr hq1)
    nlinarith

/-- Descending rank of `q i` among `{q j | j : Fin n}`, i.e., the number of indices `j`
with `q i < q j` (`main.tex:242`). -/
public noncomputable def rankDescending {n : ℕ} (q : Fin n → ℝ) (i : Fin n) : Fin n :=
  ⟨(Finset.univ.filter (fun j : Fin n ↦ q i < q j)).card, by
    have hss : Finset.univ.filter (fun j : Fin n ↦ q i < q j) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ q i < q j) := by
        rw [heq]; exact Finset.mem_univ i
      exact lt_irrefl (q i) (Finset.mem_filter.mp hi).2
    simpa [Fintype.card_fin] using Finset.card_lt_card hss⟩

/-- If `q : Fin n → ℝ` has pairwise distinct values, `rankDescending q` is injective, hence
defines the permutation vector `Z` (`main.tex:241-242`). -/
public theorem rankDescending_injective {n : ℕ} {q : Fin n → ℝ} (hq : Function.Injective q) :
    Function.Injective (rankDescending q) := by
  intro i₁ i₂ heq
  by_contra hne
  have hqne : q i₁ ≠ q i₂ := fun h ↦ hne (hq h)
  have hlt_imp : ∀ a b : Fin n, q a < q b →
      (rankDescending q b).val < (rankDescending q a).val := by
    intro a b hab
    dsimp only [rankDescending]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩,
        fun hb ↦ lt_irrefl (q b) (Finset.mem_filter.mp hb).2⟩
    · intro k hk
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, lt_trans hab (Finset.mem_filter.mp hk).2⟩
  rcases lt_or_gt_of_ne hqne with hlt | hgt
  · exact (hlt_imp i₁ i₂ hlt).ne' (congrArg Fin.val heq)
  · exact (hlt_imp i₂ i₁ hgt).ne (congrArg Fin.val heq)

/-- The permutation `Z : Equiv.Perm (Fin n)` produced by descending ranks of an injective
real sequence `q : Fin n → ℝ` (`main.tex:241-242`). -/
public noncomputable def logisticRankPerm {n : ℕ} (q : Fin n → ℝ)
    (hq : Function.Injective q) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (rankDescending q)
    ((Finite.injective_iff_bijective).mp (rankDescending_injective hq))

/-! ### Adaptive block-length partition (`eq:length`, `main.tex:197-203`) -/

/-- Sum of pixel values in the slice `[pos, pos + len)` (clamped to `n`). -/
@[expose] public def blockSum {n : ℕ} (I : Image n) (pos len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, if h : pos + i < n then (I ⟨pos + i, h⟩).toNat else 0

/-- Integer floor of the pixel mean `⌊mean(I^(k))⌋` over `[pos, pos + len)`
(`eq:length`, `main.tex:200`). -/
@[expose] public def blockMeanFloor {n : ℕ} (I : Image n) (pos len : ℕ) : ℕ :=
  blockSum I pos len / len

/-- Computable list-sum form of `blockSum`. -/
public theorem blockSum_eq_list_sum {n : ℕ} (I : Image n) (pos len : ℕ) :
    blockSum I pos len =
      ((List.range len).map (fun i ↦
        if h : pos + i < n then (I ⟨pos + i, h⟩).toNat else 0)).sum := by
  unfold blockSum
  induction len with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

/-- Semantic quotient identity relating `blockMeanFloor` and `blockSum`. -/
public theorem blockMeanFloor_eq_div {n : ℕ} (I : Image n) (pos len : ℕ) :
    blockMeanFloor I pos len = blockSum I pos len / len := rfl

/-- Computable list-sum formula for `blockMeanFloor`. -/
public theorem blockMeanFloor_eq_list_div {n : ℕ} (I : Image n) (pos len : ℕ) :
    blockMeanFloor I pos len =
      ((List.range len).map (fun i ↦
        if h : pos + i < n then (I ⟨pos + i, h⟩).toNat else 0)).sum / len := by
  rw [blockMeanFloor_eq_div, blockSum_eq_list_sum]

/-- Increasing pixel `p` in `[pos, pos + len)` by `+1` increases `blockSum` by `1`. -/
public theorem blockSum_add_one {n : ℕ} {I₀ I₁ : Image n} {p : Fin n} {pos len : ℕ}
    (hdiff : ∀ j : Fin n, j ≠ p → I₀ j = I₁ j)
    (hinc : (I₁ p).toNat = (I₀ p).toNat + 1)
    (hge : pos ≤ p.val) (hlt : p.val < pos + len) :
    blockSum I₁ pos len = blockSum I₀ pos len + 1 := by
  unfold blockSum
  have hmem : p.val - pos ∈ Finset.range len := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hp_eq : pos + (p.val - pos) = p.val := by omega
  have hp_lt : pos + (p.val - pos) < n := by omega
  have hp_fin : (⟨pos + (p.val - pos), hp_lt⟩ : Fin n) = p := Fin.ext hp_eq
  have hrest :
      (∑ x ∈ (Finset.range len).erase (p.val - pos),
        if h : pos + x < n then (I₁ ⟨pos + x, h⟩).toNat else 0) =
      (∑ x ∈ (Finset.range len).erase (p.val - pos),
        if h : pos + x < n then (I₀ ⟨pos + x, h⟩).toNat else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hne : x ≠ p.val - pos := (Finset.mem_erase.mp hx).1
    split_ifs with hlt_x
    · rw [← hdiff ⟨pos + x, hlt_x⟩ (fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega)]
    · rfl
  simp only [hp_lt, dite_true, hp_fin, hinc, hrest]
  omega

/-- Decreasing pixel `p` in `[pos, pos + len)` by `-1` decreases `blockSum` by `1`. -/
public theorem blockSum_sub_one {n : ℕ} {I₀ I₁ : Image n} {p : Fin n} {pos len : ℕ}
    (hdiff : ∀ j : Fin n, j ≠ p → I₀ j = I₁ j)
    (hdec : (I₀ p).toNat = (I₁ p).toNat + 1)
    (hge : pos ≤ p.val) (hlt : p.val < pos + len) :
    blockSum I₁ pos len = blockSum I₀ pos len - 1 := by
  have h := blockSum_add_one (I₀ := I₁) (I₁ := I₀) (fun j hj ↦ (hdiff j hj).symm) hdec hge hlt
  omega

/-- Pixel values are 8-bit, so `blockSum I pos len ≤ 255 * len`. -/
public theorem blockSum_le_mul {n : ℕ} (I : Image n) (pos len : ℕ) :
    blockSum I pos len ≤ 255 * len := by
  unfold blockSum
  calc
    ∑ i ∈ Finset.range len, (if h : pos + i < n then (I ⟨pos + i, h⟩).toNat else 0)
      ≤ ∑ _i ∈ Finset.range len, 255 := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with h
        · have hlt : (I ⟨pos + i, h⟩).toNat < 256 := BitVec.isLt _
          omega
        · omega
    _ = 255 * len := by simp [Nat.mul_comm]

/-- Consequently, `blockMeanFloor I pos len ≤ 255`. -/
public theorem blockMeanFloor_le {n : ℕ} (I : Image n) (pos len : ℕ) :
    blockMeanFloor I pos len ≤ 255 := by
  unfold blockMeanFloor
  rcases Nat.eq_zero_or_pos len with rfl | hpos
  · simp
  · exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using blockSum_le_mul I pos len)

/-- For a constant image `fun _ ↦ c`, if `pos + len ≤ n` and `0 < len`, then
`blockMeanFloor (fun _ ↦ c) pos len = c.toNat`. -/
public theorem blockMeanFloor_const {n : ℕ} (c : Pixel) {pos len : ℕ}
    (hlen : 0 < len) (hbound : pos + len ≤ n) :
    blockMeanFloor (fun _ : Fin n ↦ c) pos len = c.toNat := by
  unfold blockMeanFloor blockSum
  have hsum : (∑ i ∈ Finset.range len,
      if h : pos + i < n then c.toNat else 0) = len * c.toNat := by
    calc
      (∑ i ∈ Finset.range len, if h : pos + i < n then c.toNat else 0)
        = ∑ _i ∈ Finset.range len, c.toNat := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i < len := Finset.mem_range.mp hi
          have hlt : pos + i < n := by omega
          simp [hlt]
      _ = len * c.toNat := by simp
  rw [hsum, Nat.mul_div_cancel_left _ hlen]

/-- If two images agree on `[pos, pos + len)`, their `blockSum` and `blockMeanFloor` coincide. -/
public theorem blockSum_congr {n : ℕ} {I₀ I₁ : Image n} {pos len : ℕ}
    (h : ∀ i < len, ∀ hi : pos + i < n, I₀ ⟨pos + i, hi⟩ = I₁ ⟨pos + i, hi⟩) :
    blockSum I₀ pos len = blockSum I₁ pos len := by
  unfold blockSum
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < len := Finset.mem_range.mp hi
  split_ifs with hlt
  · rw [h i hi' hlt]
  · rfl

/-- Congruence of `blockMeanFloor` on images agreeing over `[pos, pos + len)`. -/
public theorem blockMeanFloor_congr {n : ℕ} {I₀ I₁ : Image n} {pos len : ℕ}
    (h : ∀ i < len, ∀ hi : pos + i < n, I₀ ⟨pos + i, hi⟩ = I₁ ⟨pos + i, hi⟩) :
    blockMeanFloor I₀ pos len = blockMeanFloor I₁ pos len := by
  unfold blockMeanFloor
  rw [blockSum_congr h]

/-- Recursive builder for the adaptive block-length sequence starting at offset `pos` with
current candidate length `len > 0` (`eq:length`, `main.tex:197-202`). -/
@[expose] public def partitionAux {n : ℕ} (I : Image n) (pos len : ℕ) (hlen : 0 < len) :
    List ℕ :=
  if h : pos < n then
    if pos + len < n then
      len :: partitionAux I (pos + len) (len + blockMeanFloor I pos len) (by omega)
    else
      [n - pos]
  else
    []
termination_by n - pos
decreasing_by omega

/-- The adaptive block-length list `N = [N(0), N(1), ..., N(s-1)]` for image `I` and initial
length `N₀ > 0` (`eq:length`, `main.tex:197-203`). -/
@[expose] public def blockLengths {n : ℕ} (I : Image n) (N₀ : ℕ) (hN₀ : 0 < N₀) : List ℕ :=
  partitionAux I 0 N₀ hN₀

/-- Relation between `blockLengths` and `partitionAux` starting at offset `0`. -/
public theorem blockLengths_eq_partitionAux {n : ℕ} (I : Image n) (N₀ : ℕ) (hN₀ : 0 < N₀) :
    blockLengths I N₀ hN₀ = partitionAux I 0 N₀ hN₀ := rfl

/-- Unfolding equation for `partitionAux` when `pos ≥ n`. -/
public theorem partitionAux_of_ge {n : ℕ} (I : Image n) {pos len : ℕ} (hlen : 0 < len)
    (hge : n ≤ pos) : partitionAux I pos len hlen = [] := by
  rw [partitionAux]
  have hnot : ¬ pos < n := by omega
  simp [hnot]

/-- Unfolding equation for `partitionAux` when `pos < n` and `n ≤ pos + len` (final block). -/
public theorem partitionAux_of_last {n : ℕ} (I : Image n) {pos len : ℕ} (hlen : 0 < len)
    (hpos : pos < n) (hlast : n ≤ pos + len) :
    partitionAux I pos len hlen = [n - pos] := by
  rw [partitionAux]
  have hnot : ¬ pos + len < n := by omega
  simp [hpos, hnot]

/-- Unfolding equation for `partitionAux` when `pos + len < n` (non-final block). -/
public theorem partitionAux_of_step {n : ℕ} (I : Image n) {pos len : ℕ} (hlen : 0 < len)
    (hstep : pos + len < n) :
    partitionAux I pos len hlen =
      len :: partitionAux I (pos + len) (len + blockMeanFloor I pos len) (by omega) := by
  rw [partitionAux]
  have hpos : pos < n := by omega
  simp [hpos, hstep]

/-- Every block length produced by `partitionAux` is strictly positive. -/
public theorem partitionAux_pos {n : ℕ} (I : Image n) (pos len : ℕ) (hlen : 0 < len) :
    ∀ L ∈ partitionAux I pos len hlen, 0 < L := by
  induction hn : n - pos using Nat.strong_induction_on generalizing pos len with
  | ind d ih =>
    by_cases hpos : pos < n
    · by_cases hstep : pos + len < n
      · rw [partitionAux_of_step I hlen hstep]
        intro L hL
        rcases List.mem_cons.mp hL with rfl | hL'
        · exact hlen
        · exact ih (n - (pos + len)) (by omega) (pos + len)
            (len + blockMeanFloor I pos len) (by omega) rfl L hL'
      · rw [partitionAux_of_last I hlen hpos (by omega)]
        intro L hL
        rcases List.mem_singleton.mp hL with rfl
        omega
    · rw [partitionAux_of_ge I hlen (by omega)]
      intro L hL
      cases hL

/-- Every block length in `blockLengths` is strictly positive. -/
public theorem blockLengths_pos {n : ℕ} (I : Image n) (N₀ : ℕ) (hN₀ : 0 < N₀) :
    ∀ L ∈ blockLengths I N₀ hN₀, 0 < L :=
  partitionAux_pos I 0 N₀ hN₀

/-- The sum of block lengths produced by `partitionAux I pos len` equals `n - pos`. -/
public theorem partitionAux_sum {n : ℕ} (I : Image n) (pos len : ℕ) (hlen : 0 < len) :
    (partitionAux I pos len hlen).sum = n - pos := by
  induction hn : n - pos using Nat.strong_induction_on generalizing pos len with
  | ind d ih =>
    by_cases hpos : pos < n
    · by_cases hstep : pos + len < n
      · rw [partitionAux_of_step I hlen hstep, List.sum_cons,
          ih (n - (pos + len)) (by omega) (pos + len)
            (len + blockMeanFloor I pos len) (by omega) rfl]
        omega
      · rw [partitionAux_of_last I hlen hpos (by omega)]
        simpa using hn
    · rw [partitionAux_of_ge I hlen (by omega)]
      simp; omega

/-- The sum of block lengths in `blockLengths I N₀ hN₀` equals `n` (`main.tex:197-202`). -/
@[simp]
public theorem blockLengths_sum {n : ℕ} (I : Image n) (N₀ : ℕ) (hN₀ : 0 < N₀) :
    (blockLengths I N₀ hN₀).sum = n := by
  simpa [blockLengths] using partitionAux_sum I 0 N₀ hN₀

/-- `partitionAux` produces a non-empty list iff `pos < n`. -/
public theorem partitionAux_ne_nil_iff {n : ℕ} (I : Image n) (pos len : ℕ) (hlen : 0 < len) :
    partitionAux I pos len hlen ≠ [] ↔ pos < n := by
  by_cases hpos : pos < n
  · by_cases hstep : pos + len < n
    · rw [partitionAux_of_step I hlen hstep]; simp [hpos]
    · rw [partitionAux_of_last I hlen hpos (by omega)]; simp [hpos]
  · rw [partitionAux_of_ge I hlen (by omega)]; simp [hpos]

/-- If `partitionAux` has length `≥ 2`, its first element is `len` and all non-final elements
are at least `len`. -/
public theorem partitionAux_nonfinal_ge {n : ℕ} (I : Image n) (pos len : ℕ) (hlen : 0 < len) :
    ∀ k, (hk : k + 1 < (partitionAux I pos len hlen).length) →
      len ≤ (partitionAux I pos len hlen)[k] := by
  induction hn : n - pos using Nat.strong_induction_on generalizing pos len with
  | ind d ih =>
    by_cases hpos : pos < n
    · by_cases hstep : pos + len < n
      · intro k hk
        have hEq := partitionAux_of_step I hlen hstep
        simp only [hEq] at hk ⊢
        cases k with
        | zero => simp
        | succ k' =>
          have hk' : k' + 1 <
              (partitionAux I (pos + len) (len + blockMeanFloor I pos len) (by omega)).length := by
            simp only [List.length_cons] at hk; omega
          have hih := ih (n - (pos + len)) (by omega) (pos + len)
            (len + blockMeanFloor I pos len) (by omega) rfl k' hk'
          have hge : len ≤ len + blockMeanFloor I pos len := Nat.le_add_right _ _
          exact le_trans hge hih
      · intro k hk
        have hEq := partitionAux_of_last I (pos := pos) (len := len) hlen hpos (by omega)
        simp only [hEq, List.length_singleton] at hk
        omega
    · intro k hk
      have hEq := partitionAux_of_ge I (pos := pos) (len := len) hlen (by omega)
      simp only [hEq, List.length_nil] at hk
      omega

/-- Recurrence `eq:length` (`main.tex:200`) and non-final monotonicity: for any non-final index
`k` with `k + 2 < (partitionAux I pos len hlen).length`, the `(k + 1)`-th block length satisfies
`N(k + 1) = N(k) + blockMeanFloor I (pos + (take k).sum) N(k)`. -/
public theorem partitionAux_getElem_succ {n : ℕ} (I : Image n) (pos len : ℕ) (hlen : 0 < len) :
    ∀ k (hk : k + 2 < (partitionAux I pos len hlen).length),
      (partitionAux I pos len hlen)[k + 1] =
        (partitionAux I pos len hlen)[k] +
          blockMeanFloor I (pos + ((partitionAux I pos len hlen).take k).sum)
            (partitionAux I pos len hlen)[k] := by
  induction hn : n - pos using Nat.strong_induction_on generalizing pos len with
  | ind d ih =>
    by_cases hpos : pos < n
    · by_cases hstep : pos + len < n
      · intro k hk
        have hEq := partitionAux_of_step I hlen hstep
        simp only [hEq] at hk ⊢
        cases k with
        | zero =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.take_zero, List.sum_nil,
            Nat.add_zero]
          have hlen' : 0 < len + blockMeanFloor I pos len := by omega
          have htail_len : 1 <
              (partitionAux I (pos + len) (len + blockMeanFloor I pos len) hlen').length := by
            simp only [List.length_cons] at hk; omega
          by_cases hstep' : (pos + len) + (len + blockMeanFloor I pos len) < n
          · have hEq' := partitionAux_of_step I hlen' hstep'
            simp only [hEq', List.getElem_cons_zero]
          · by_cases hpos' : pos + len < n
            · rw [partitionAux_of_last I hlen' hpos' (by omega)] at htail_len
              simp at htail_len
            · rw [partitionAux_of_ge I hlen' (by omega)] at htail_len
              simp at htail_len
        | succ k' =>
          have hk' : k' + 2 <
              (partitionAux I (pos + len) (len + blockMeanFloor I pos len) (by omega)).length := by
            simp only [List.length_cons] at hk; omega
          have hih := ih (n - (pos + len)) (by omega) (pos + len)
            (len + blockMeanFloor I pos len) (by omega) rfl k' hk'
          simpa [List.take_succ_cons, List.sum_cons, Nat.add_assoc] using hih
      · intro k hk
        rw [partitionAux_of_last I hlen hpos (by omega)] at hk
        simp at hk
    · intro k hk
      rw [partitionAux_of_ge I hlen (by omega)] at hk
      simp at hk

/-- Exact recurrence `eq:length` (`main.tex:200`) for `blockLengths`: for `k + 2 < s`,
`N(k + 1) = N(k) + ⌊mean(I^(k))⌋`. -/
public theorem blockLengths_succ_eq {n : ℕ} (I : Image n) (N₀ : ℕ) (hN₀ : 0 < N₀)
    {k : ℕ} (hk : k + 2 < (blockLengths I N₀ hN₀).length) :
    (blockLengths I N₀ hN₀)[k + 1] =
      (blockLengths I N₀ hN₀)[k] +
        blockMeanFloor I (((blockLengths I N₀ hN₀).take k).sum)
          (blockLengths I N₀ hN₀)[k] := by
  simpa [blockLengths] using partitionAux_getElem_succ I 0 N₀ hN₀ k hk

/-- Non-final block lengths are monotonically non-decreasing: `N(k) ≤ N(k + 1)` whenever
`k + 2 < s` (`main.tex:200-203`). -/
public theorem blockLengths_mono_step {n : ℕ} (I : Image n) (N₀ : ℕ) (hN₀ : 0 < N₀)
    {k : ℕ} (hk : k + 2 < (blockLengths I N₀ hN₀).length) :
    (blockLengths I N₀ hN₀)[k] ≤ (blockLengths I N₀ hN₀)[k + 1] := by
  rw [blockLengths_succ_eq I N₀ hN₀ hk]
  exact Nat.le_add_right _ _

/-- For all indices `i ≤ j < s - 1`, `N(i) ≤ N(j)`. -/
public theorem blockLengths_mono_init {n : ℕ} (I : Image n) (N₀ : ℕ) (hN₀ : 0 < N₀)
    {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < (blockLengths I N₀ hN₀).length) :
    (blockLengths I N₀ hN₀)[i]'(by omega) ≤ (blockLengths I N₀ hN₀)[j] := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    exact le_rfl
  | succ j' ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (blockLengths_mono_step I N₀ hN₀ hj)

/-- Maximum block length `N_{Y^L} = max_k N(k)` (`main.tex:203, 215, 352`). -/
@[expose] public def maxBlockLen {n : ℕ} (I : Image n) (N₀ : ℕ) (hN₀ : 0 < N₀) : ℕ :=
  (blockLengths I N₀ hN₀).foldr max 0

/-- Semantic evaluation of `maxBlockLen` as the list maximum of `blockLengths`. -/
public theorem maxBlockLen_eq_foldr {n : ℕ} (I : Image n) (N₀ : ℕ) (hN₀ : 0 < N₀) :
    maxBlockLen I N₀ hN₀ = (blockLengths I N₀ hN₀).foldr max 0 := rfl

/-- Every block length is bounded above by `maxBlockLen`. -/
public theorem le_maxBlockLen {n : ℕ} (I : Image n) (N₀ : ℕ) (hN₀ : 0 < N₀)
    {L : ℕ} (hL : L ∈ blockLengths I N₀ hN₀) : L ≤ maxBlockLen I N₀ hN₀ := by
  unfold maxBlockLen
  generalize blockLengths I N₀ hN₀ = ls at hL ⊢
  induction ls with
  | nil => cases hL
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hL with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

/-- `maxBlockLen` is bounded by `M` iff every block length is `≤ M`. -/
public theorem maxBlockLen_le_iff {n : ℕ} (I : Image n) (N₀ : ℕ) (hN₀ : 0 < N₀) {M : ℕ} :
    maxBlockLen I N₀ hN₀ ≤ M ↔ ∀ L ∈ blockLengths I N₀ hN₀, L ≤ M := by
  unfold maxBlockLen
  generalize blockLengths I N₀ hN₀ = ls
  induction ls with
  | nil => simp
  | cons a t ih =>
    simp [List.foldr_cons, ih]

/-- Longest-vector theorem (`main.tex:203, 215`): when there are `s ≥ 2` vectors, the longest
vector is either the penultimate one `I^(s-2)` or the last one `I^(s-1)`. -/
public theorem maxBlockLen_eq_max_penult_last {n : ℕ} (I : Image n) (N₀ : ℕ) (hN₀ : 0 < N₀)
    (hs : 2 ≤ (blockLengths I N₀ hN₀).length) :
    maxBlockLen I N₀ hN₀ =
      max ((blockLengths I N₀ hN₀)[(blockLengths I N₀ hN₀).length - 2]'(by omega))
          ((blockLengths I N₀ hN₀)[(blockLengths I N₀ hN₀).length - 1]'(by omega)) := by
  apply le_antisymm
  · rw [maxBlockLen_le_iff]
    intro L hL
    rw [List.mem_iff_getElem] at hL
    obtain ⟨k, hk, rfl⟩ := hL
    by_cases hlast : k = (blockLengths I N₀ hN₀).length - 1
    · subst hlast
      exact le_max_right _ _
    · have hk_le : k ≤ (blockLengths I N₀ hN₀).length - 2 := by omega
      have hpen : (blockLengths I N₀ hN₀).length - 2 + 1 < (blockLengths I N₀ hN₀).length := by
        omega
      exact le_trans (blockLengths_mono_init I N₀ hN₀ hk_le hpen) (le_max_left _ _)
  · exact max_le
      (le_maxBlockLen I N₀ hN₀ (List.getElem_mem _))
      (le_maxBlockLen I N₀ hN₀ (List.getElem_mem _))

/-! ### Keystream concatenation and IEATD encryption (`main.tex:205-224`) -/

/-- Concatenate prefixes of length `L ∈ lens` from a master keystream `y : ℕ → Pixel`
(`main.tex:205-214`). -/
@[expose] public def concatBlocks (y : ℕ → Pixel) : List ℕ → List Pixel
  | [] => []
  | len :: rest => List.ofFn (fun i : Fin len ↦ y i.val) ++ concatBlocks y rest

/-- Empty block-length list produces an empty concatenated keystream. -/
@[simp]
public theorem concatBlocks_nil (y : ℕ → Pixel) :
    concatBlocks y [] = [] := rfl

/-- Concatenating a leading block length `len` prepends `y 0, ..., y (len - 1)`. -/
@[simp]
public theorem concatBlocks_cons (y : ℕ → Pixel) (len : ℕ) (rest : List ℕ) :
    concatBlocks y (len :: rest) =
      List.ofFn (fun i : Fin len ↦ y i.val) ++ concatBlocks y rest := rfl

/-- The length of `concatBlocks y lens` equals `lens.sum`. -/
@[simp]
public theorem concatBlocks_length (y : ℕ → Pixel) (lens : List ℕ) :
    (concatBlocks y lens).length = lens.sum := by
  induction lens with
  | nil => rfl
  | cons len rest ih =>
    simp [concatBlocks, ih]

/-- Exact block-indexing formula (`main.tex:213`): within block `k` at intra-block offset `i`,
`concatBlocks y lens` equals `y i`. -/
public theorem concatBlocks_getElem (y : ℕ → Pixel) (lens : List ℕ)
    {k i : ℕ} (hk : k < lens.length) (hi : i < lens[k]) :
    (concatBlocks y lens)[(lens.take k).sum + i]'(by
      rw [concatBlocks_length]
      have hsplit := List.take_append_drop k lens
      have hsum : lens.sum = (lens.take k).sum + (lens.drop k).sum := by
        conv_lhs => rw [← hsplit, List.sum_append]
      have hdrop : lens.drop k = lens[k] :: lens.drop (k + 1) := List.drop_eq_getElem_cons hk
      rw [hsum, hdrop, List.sum_cons]
      omega) = y i := by
  induction lens generalizing k with
  | nil => cases hk
  | cons len rest ih =>
    cases k with
    | zero =>
      simp only [concatBlocks, List.take_zero, List.sum_nil, Nat.zero_add,
        List.getElem_cons_zero] at hi ⊢
      rw [List.getElem_append_left (by simp [hi])]
      simp
    | succ k' =>
      simp only [concatBlocks, List.take_succ_cons, List.sum_cons, Nat.add_assoc]
      have hlen_ofFn : (List.ofFn (fun j : Fin len ↦ y j.val)).length = len := by simp
      rw [List.getElem_append_right (by omega)]
      have hsub : len + ((rest.take k').sum + i) -
          (List.ofFn (fun j : Fin len ↦ y j.val)).length = (rest.take k').sum + i := by
        omega
      simp only [hsub]
      exact ih (by simpa using hk) (by simpa using hi)

/-- The concatenated intermediate keystream `Y` generated from master sequence `y`, plain-image
`I`, and initial block length `N₀ > 0` (`main.tex:211-214`). -/
@[expose] public def blockKeystream (y : ℕ → Pixel) {n : ℕ} (I : Image n) (N₀ : ℕ)
    (hN₀ : 0 < N₀) : Image n :=
  fun idx ↦ (concatBlocks y (blockLengths I N₀ hN₀))[idx.val]'(by
    rw [concatBlocks_length, blockLengths_sum]
    exact idx.isLt)

/-- Entrywise evaluation of `blockKeystream` via `concatBlocks`. -/
public theorem blockKeystream_apply (y : ℕ → Pixel) {n : ℕ} (I : Image n) (N₀ : ℕ)
    (hN₀ : 0 < N₀) (idx : Fin n) :
    blockKeystream y I N₀ hN₀ idx = (concatBlocks y (blockLengths I N₀ hN₀))[idx.val]'(by
      rw [concatBlocks_length, blockLengths_sum]
      exact idx.isLt) := rfl

/-- Two images with identical block lengths induce identical intermediate keystreams. -/
public theorem blockKeystream_eq_of_blockLengths_eq (y : ℕ → Pixel) {n : ℕ}
    {I₀ I₁ : Image n} {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hlen : blockLengths I₀ N₀ hN₀ = blockLengths I₁ N₀ hN₀) :
    blockKeystream y I₀ N₀ hN₀ = blockKeystream y I₁ N₀ hN₀ := by
  funext idx
  simp [blockKeystream, hlen]

/-- Exact concatenation identity (`main.tex:213`):
`Y(i + ∑_{j=0}^{k-1} N(j)) = Y^(k)(i) = y(i)`. -/
public theorem blockKeystream_prefixSum_add (y : ℕ → Pixel) {n : ℕ} (I : Image n)
    (N₀ : ℕ) (hN₀ : 0 < N₀) {k i : ℕ}
    (hk : k < (blockLengths I N₀ hN₀).length)
    (hi : i < (blockLengths I N₀ hN₀)[k])
    (hbound : ((blockLengths I N₀ hN₀).take k).sum + i < n) :
    blockKeystream y I N₀ hN₀ ⟨((blockLengths I N₀ hN₀).take k).sum + i, hbound⟩ = y i := by
  exact concatBlocks_getElem y (blockLengths I N₀ hN₀) hk hi

/-- Every block `Y^(k)` is a prefix of the longest block `Y^L` (`main.tex:216`): every pixel
`Y(idx)` equals `y(r)` for some `r < maxBlockLen I N₀ hN₀`. -/
public theorem blockKeystream_mem_longest_prefix (y : ℕ → Pixel) {n : ℕ} (I : Image n)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (idx : Fin n) :
    ∃ r < maxBlockLen I N₀ hN₀, blockKeystream y I N₀ hN₀ idx = y r := by
  have haux : ∀ (lens : List ℕ) (m : ℕ) (hm : m < lens.sum),
      ∃ k, ∃ hk : k < lens.length, ∃ i, ∃ hi : i < lens[k],
        (lens.take k).sum + i = m := by
    intro lens
    induction lens with
    | nil => intro m hm; simp at hm
    | cons len rest ih =>
      intro m hm
      by_cases hlt : m < len
      · exact ⟨0, by simp, m, by simpa using hlt, by simp⟩
      · have hm' : m - len < rest.sum := by simp at hm; omega
        obtain ⟨k', hk', i, hi, heq⟩ := ih (m - len) hm'
        refine ⟨k' + 1, by simpa using hk', i, by simpa using hi, ?_⟩
        simp only [List.take_succ_cons, List.sum_cons, Nat.add_assoc]
        omega
  have hm : idx.val < (blockLengths I N₀ hN₀).sum := by
    rw [blockLengths_sum]; exact idx.isLt
  obtain ⟨k, hk, i, hi, heq⟩ := haux (blockLengths I N₀ hN₀) idx.val hm
  refine ⟨i, lt_of_lt_of_le hi (le_maxBlockLen I N₀ hN₀ (List.getElem_mem hk)), ?_⟩
  have hidx : idx = ⟨((blockLengths I N₀ hN₀).take k).sum + i, by omega⟩ :=
    Fin.ext heq.symm
  rw [hidx]
  exact blockKeystream_prefixSum_add y I N₀ hN₀ hk hi _

/-- IEATD encryption (`eq:confu`, `main.tex:218-223`): `I'(i) = I(i) ⊕ Y(i)`. -/
@[expose] public def ieatdEncrypt (y : ℕ → Pixel) {n : ℕ} (N₀ : ℕ) (hN₀ : 0 < N₀)
    (I : Image n) : Image n :=
  xorImage I (blockKeystream y I N₀ hN₀)

/-- Entrywise evaluation of `ieatdEncrypt`. -/
public theorem ieatdEncrypt_apply (y : ℕ → Pixel) {n : ℕ} (N₀ : ℕ) (hN₀ : 0 < N₀)
    (I : Image n) (i : Fin n) :
    ieatdEncrypt y N₀ hN₀ I i = I i ^^^ blockKeystream y I N₀ hN₀ i := rfl

/-- Recovering the intermediate keystream from a known plain-image and cipher-image pair:
`I ⊕ I' = Y` (`main.tex:341, 395`). -/
public theorem xorImage_ieatdEncrypt (y : ℕ → Pixel) {n : ℕ} (N₀ : ℕ) (hN₀ : 0 < N₀)
    (I : Image n) :
    xorImage I (ieatdEncrypt y N₀ hN₀ I) = blockKeystream y I N₀ hN₀ :=
  xorImage_cancel_left I (blockKeystream y I N₀ hN₀)

/-! ### Crossover index permutation `u` (`eq:cal-ind`, `main.tex:261-269`) -/

/-- Crossover index function `u(i)` (`eq:cal-ind`, `main.tex:262-268`):
`u(2k) = k`, `u(2k + 1) = k + ⌊n / 2⌋`. -/
@[expose] public def crossoverIdx (n i : ℕ) : ℕ :=
  if i % 2 = 0 then i / 2 else i / 2 + n / 2

/-- Inverse of `crossoverIdx n` when `Even n`: `k ↦ 2k` for `k < n / 2`, and
`k ↦ 2(k - n / 2) + 1` for `k ≥ n / 2`. -/
@[expose] public def crossoverIdxInv (n j : ℕ) : ℕ :=
  if j < n / 2 then 2 * j else 2 * (j - n / 2) + 1

/-- `crossoverIdx n` maps indices `< n` into `< n`. -/
public theorem crossoverIdx_lt {n i : ℕ} (hi : i < n) : crossoverIdx n i < n := by
  unfold crossoverIdx
  split_ifs <;> omega

/-- `crossoverIdx n` maps `0` to `0`. -/
public theorem crossoverIdx_zero (n : ℕ) : crossoverIdx n 0 = 0 := by
  simp [crossoverIdx]

/-- When `Even n`, `crossoverIdx n` defines an exact permutation `Equiv.Perm (Fin n)`
(`eq:cal-ind`, `main.tex:262-269`). -/
@[expose] public def crossoverPerm {n : ℕ} (hn : Even n) : Equiv.Perm (Fin n) where
  toFun i := ⟨crossoverIdx n i.val, crossoverIdx_lt i.isLt⟩
  invFun j := ⟨crossoverIdxInv n j.val, by
    rcases hn with ⟨L, rfl⟩
    unfold crossoverIdxInv
    split_ifs <;> omega⟩
  left_inv i := by
    rcases hn with ⟨L, rfl⟩
    ext
    dsimp only [crossoverIdx, crossoverIdxInv]
    split_ifs <;> omega
  right_inv j := by
    rcases hn with ⟨L, rfl⟩
    ext
    dsimp only [crossoverIdx, crossoverIdxInv]
    split_ifs <;> omega

/-- `crossoverPerm` fixes `0` whenever `0 < n` (`main.tex:712`: `u(0) = 0`). -/
@[simp]
public theorem crossoverPerm_zero {n : ℕ} (hn : Even n) (hpos : 0 < n) :
    crossoverPerm hn ⟨0, hpos⟩ = ⟨0, hpos⟩ := by
  ext
  simp [crossoverPerm, crossoverIdx]

/-- Source note on `eq:cal-ind` (`main.tex:262-269`): when `n` is odd and `n ≥ 3`,
`crossoverIdx n` is not injective on `Fin n`, because `u(1) = ⌊n / 2⌋ = u(n - 1)`. -/
public theorem crossoverIdx_not_injective_of_odd {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) :
    ¬ Function.Injective (fun i : Fin n ↦ crossoverIdx n i.val) := by
  rcases hodd with ⟨L, rfl⟩
  intro hinj
  have h1 : (⟨1, by omega⟩ : Fin (2 * L + 1)) = ⟨2 * L, by omega⟩ := by
    apply hinj
    unfold crossoverIdx
    have hmod1 : 1 % 2 = 1 := rfl
    have hmod2 : (2 * L) % 2 = 0 := by omega
    simp [hmod1, hmod2]
    omega
  have hval := congrArg Fin.val h1
  dsimp at hval
  omega

/-! ### IEACD encryption steps (`ssec:IEACD`, `main.tex:227-293`) -/

/-- IEACD Step 1 (`eq:permute1`, `main.tex:245`): `I^⋆(i) = I(z(i))`. -/
@[expose] public def permuteStep1 {n : ℕ} (z : Equiv.Perm (Fin n)) (I : Image n) : Image n :=
  fun i ↦ I (z i)

/-- Entrywise evaluation of `permuteStep1`. -/
public theorem permuteStep1_apply {n : ℕ} (z : Equiv.Perm (Fin n)) (I : Image n) (i : Fin n) :
    permuteStep1 z I i = I (z i) := rfl

/-- IEACD Step 2 (`eq:confusion`, `main.tex:255`): `I^{⋆⋆}(i) = I^⋆(i) ⊕ Y(i)`. -/
@[expose] public def confusionStep2 (y : ℕ → Pixel) {n : ℕ} (N₀ : ℕ) (hN₀ : 0 < N₀)
    (Istar : Image n) : Image n :=
  ieatdEncrypt y N₀ hN₀ Istar

/-- Step 2 of IEACD coincides with IEATD encryption on `I^⋆`. -/
public theorem confusionStep2_eq_ieatdEncrypt (y : ℕ → Pixel) {n : ℕ} (N₀ : ℕ) (hN₀ : 0 < N₀)
    (Istar : Image n) :
    confusionStep2 y N₀ hN₀ Istar = ieatdEncrypt y N₀ hN₀ Istar := rfl

/-- Recursive computation of the first crossover diffusion round along `u(0), ..., u(n-1)`
(`eq:cdiff1`, `main.tex:272-277`). -/
@[expose] public def diffRound1Seq {n : ℕ} (I_ss : Image n) (C : ℕ) (u z : Equiv.Perm (Fin n)) :
    (k : ℕ) → k < n → Pixel
  | 0, h0 =>
      let idx := u ⟨0, h0⟩
      I_ss idx ^^^ modAdd (BitVec.ofNat 8 C) (z idx).val
  | k + 1, hk =>
      let idx := u ⟨k + 1, hk⟩
      let prev := diffRound1Seq I_ss C u z k (Nat.lt_of_succ_lt hk)
      I_ss idx ^^^ modAdd prev (z idx).val

/-- IEACD Step 3b (`eq:cdiff1`, `main.tex:272-277`): first round of crossover diffusion
producing `I^*`. -/
@[expose] public def diffRound1 {n : ℕ} (I_ss : Image n) (C : ℕ)
    (u z : Equiv.Perm (Fin n)) : Image n :=
  fun j ↦ diffRound1Seq I_ss C u z (u.symm j).val (u.symm j).isLt

/-- Defining equation of Step 3b at `i = 0` (`main.tex:277`). -/
public theorem diffRound1_apply_zero {n : ℕ} (I_ss : Image n) (C : ℕ)
    (u z : Equiv.Perm (Fin n)) (h0 : 0 < n) :
    diffRound1 I_ss C u z (u ⟨0, h0⟩) =
      I_ss (u ⟨0, h0⟩) ^^^ modAdd (BitVec.ofNat 8 C) (z (u ⟨0, h0⟩)).val := by
  simp [diffRound1, diffRound1Seq]

/-- Defining equation of Step 3b at `i = k + 1` (`eq:cdiff1`, `main.tex:274`). -/
public theorem diffRound1_apply_succ {n : ℕ} (I_ss : Image n) (C : ℕ)
    (u z : Equiv.Perm (Fin n)) {k : ℕ} (hk : k + 1 < n) :
    diffRound1 I_ss C u z (u ⟨k + 1, hk⟩) =
      I_ss (u ⟨k + 1, hk⟩) ^^^
        modAdd (diffRound1 I_ss C u z (u ⟨k, Nat.lt_of_succ_lt hk⟩))
          (z (u ⟨k + 1, hk⟩)).val := by
  simp [diffRound1, diffRound1Seq]

/-- Recursive computation of the second crossover diffusion round along `u(0), ..., u(n-1)`
(`eq:cdiff2`, `main.tex:280-284`). -/
@[expose] public def diffRound2Seq {n : ℕ} (hn : 0 < n) (I_ast : Image n)
    (u z : Equiv.Perm (Fin n)) : (k : ℕ) → k < n → Pixel
  | 0, h0 =>
      let idx := u ⟨0, h0⟩
      let last := u ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      I_ast idx ^^^ modAdd (I_ast last) (z idx).val
  | k + 1, hk =>
      let idx := u ⟨k + 1, hk⟩
      let prev := diffRound2Seq hn I_ast u z k (Nat.lt_of_succ_lt hk)
      I_ast idx ^^^ modAdd prev (z idx).val

/-- IEACD Step 3c (`eq:cdiff2`, `main.tex:280-284`): second round of crossover diffusion
producing `I^{**}`. -/
@[expose] public def diffRound2 {n : ℕ} (hn : 0 < n) (I_ast : Image n)
    (u z : Equiv.Perm (Fin n)) : Image n :=
  fun j ↦ diffRound2Seq hn I_ast u z (u.symm j).val (u.symm j).isLt

/-- Defining equation of Step 3c at `i = 0` (`main.tex:284`). -/
public theorem diffRound2_apply_zero {n : ℕ} (hn : 0 < n) (I_ast : Image n)
    (u z : Equiv.Perm (Fin n)) :
    diffRound2 hn I_ast u z (u ⟨0, hn⟩) =
      I_ast (u ⟨0, hn⟩) ^^^
        modAdd (I_ast (u ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) (z (u ⟨0, hn⟩)).val := by
  simp [diffRound2, diffRound2Seq]

/-- Defining equation of Step 3c at `i = k + 1` (`eq:cdiff2`, `main.tex:282`). -/
public theorem diffRound2_apply_succ {n : ℕ} (hn : 0 < n) (I_ast : Image n)
    (u z : Equiv.Perm (Fin n)) {k : ℕ} (hk : k + 1 < n) :
    diffRound2 hn I_ast u z (u ⟨k + 1, hk⟩) =
      I_ast (u ⟨k + 1, hk⟩) ^^^
        modAdd (diffRound2 hn I_ast u z (u ⟨k, Nat.lt_of_succ_lt hk⟩))
          (z (u ⟨k + 1, hk⟩)).val := by
  simp [diffRound2, diffRound2Seq]

/-- IEACD Step 4 (`eq:permute2`, `main.tex:290`): `I'(z(i)) = I^{**}(i)`, equivalently
`I'(k) = I^{**}(z^{-1}(k))`. -/
@[expose] public def permuteStep4 {n : ℕ} (z : Equiv.Perm (Fin n)) (I_ast2 : Image n) : Image n :=
  fun k ↦ I_ast2 (z.symm k)

/-- Evaluating Step 4 at `z i` recovers `I^{**}(i)` (`eq:permute2`, `main.tex:290`). -/
@[simp]
public theorem permuteStep4_apply_perm {n : ℕ} (z : Equiv.Perm (Fin n)) (I_ast2 : Image n)
    (i : Fin n) : permuteStep4 z I_ast2 (z i) = I_ast2 i := by
  simp [permuteStep4]

/-- Intermediate image `I^*` after IEACD Steps 1, 2, 3a, 3b. -/
@[expose] public def ieacdIStar {n : ℕ} (hn : Even n) (y : ℕ → Pixel) (N₀ : ℕ) (hN₀ : 0 < N₀)
    (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n) : Image n :=
  let Istar := permuteStep1 z I
  let I_ss := confusionStep2 y N₀ hN₀ Istar
  diffRound1 I_ss C (crossoverPerm hn) z

/-- Step-3b recurrence for `ieacdIStar` at `i = 0` in terms of `I^{⋆⋆}`. -/
public theorem ieacdIStar_apply_zero {n : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n) :
    ieacdIStar hn y N₀ hN₀ C z I (crossoverPerm hn ⟨0, hpos⟩) =
      confusionStep2 y N₀ hN₀ (permuteStep1 z I) (crossoverPerm hn ⟨0, hpos⟩) ^^^
        modAdd (BitVec.ofNat 8 C) (z (crossoverPerm hn ⟨0, hpos⟩)).val :=
  diffRound1_apply_zero _ C (crossoverPerm hn) z hpos

/-- Step-3b recurrence for `ieacdIStar` at `i = k + 1` in terms of `I^{⋆⋆}`. -/
public theorem ieacdIStar_apply_succ {n : ℕ} (hn : Even n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n)
    {k : ℕ} (hk : k + 1 < n) :
    ieacdIStar hn y N₀ hN₀ C z I (crossoverPerm hn ⟨k + 1, hk⟩) =
      confusionStep2 y N₀ hN₀ (permuteStep1 z I) (crossoverPerm hn ⟨k + 1, hk⟩) ^^^
        modAdd (ieacdIStar hn y N₀ hN₀ C z I (crossoverPerm hn ⟨k, Nat.lt_of_succ_lt hk⟩))
          (z (crossoverPerm hn ⟨k + 1, hk⟩)).val :=
  diffRound1_apply_succ _ C (crossoverPerm hn) z hk

/-- Intermediate image `I^{**}` after IEACD Steps 1–3c. -/
@[expose] public def ieacdIStar2 {n : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n) : Image n :=
  diffRound2 hpos (ieacdIStar hn y N₀ hN₀ C z I) (crossoverPerm hn) z

/-- Full IEACD encryption (`ssec:IEACD`, `main.tex:227-293`), composing Steps 1–4. -/
@[expose] public def ieacdEncrypt {n : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n) : Image n :=
  permuteStep4 z (ieacdIStar2 hn hpos y N₀ hN₀ C z I)

/-- Combined permutation `z'(i) = z(u(i))` (`main.tex:558`). -/
@[expose] public def composedPerm {n : ℕ} (hn : Even n) (z : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  (crossoverPerm hn).trans z

/-- Entrywise evaluation of `composedPerm`. -/
public theorem composedPerm_apply {n : ℕ} (hn : Even n) (z : Equiv.Perm (Fin n)) (i : Fin n) :
    composedPerm hn z i = z (crossoverPerm hn i) := rfl

/-! ### Keystream-reuse structural equations (`eq:first`, `eq:second`, `main.tex:535-548`) -/

/-- Equation `eq:first` (`main.tex:535-539`) for `i = k + 1 > 0`:
`I^*(u(i)) = I(z'(i)) ⊕ Y(u(i)) ⊕ (I^*(u(i-1)) ⊞ z'(i))`. -/
public theorem ieacd_eq_first_succ {n : ℕ} (hn : Even n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n)
    {k : ℕ} (hk : k + 1 < n) :
    ieacdIStar hn y N₀ hN₀ C z I (crossoverPerm hn ⟨k + 1, hk⟩) =
      I (composedPerm hn z ⟨k + 1, hk⟩) ^^^
        blockKeystream y (permuteStep1 z I) N₀ hN₀ (crossoverPerm hn ⟨k + 1, hk⟩) ^^^
        modAdd (ieacdIStar hn y N₀ hN₀ C z I (crossoverPerm hn ⟨k, Nat.lt_of_succ_lt hk⟩))
          (composedPerm hn z ⟨k + 1, hk⟩).val := by
  simpa [ieacdIStar, confusionStep2, ieatdEncrypt, xorImage, permuteStep1, composedPerm] using
    diffRound1_apply_succ (confusionStep2 y N₀ hN₀ (permuteStep1 z I)) C
      (crossoverPerm hn) z hk

/-- Equation `eq:first` at `i = 0` (`main.tex:540`):
`I^*(u(0)) = I(z'(0)) ⊕ Y(u(0)) ⊕ (C ⊞ z'(0))`. -/
public theorem ieacd_eq_first_zero {n : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n) :
    ieacdIStar hn y N₀ hN₀ C z I (crossoverPerm hn ⟨0, hpos⟩) =
      I (composedPerm hn z ⟨0, hpos⟩) ^^^
        blockKeystream y (permuteStep1 z I) N₀ hN₀ (crossoverPerm hn ⟨0, hpos⟩) ^^^
        modAdd (BitVec.ofNat 8 C) (composedPerm hn z ⟨0, hpos⟩).val := by
  simpa [ieacdIStar, confusionStep2, ieatdEncrypt, xorImage, permuteStep1, composedPerm] using
    diffRound1_apply_zero (confusionStep2 y N₀ hN₀ (permuteStep1 z I)) C
      (crossoverPerm hn) z hpos

/-- Equation `eq:second` (`main.tex:542-547`) for `i = k + 1 > 0`:
`I'(z'(i)) = I^*(u(i)) ⊕ (I'(z'(i-1)) ⊞ z'(i))`. -/
public theorem ieacd_eq_second_succ {n : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n)
    {k : ℕ} (hk : k + 1 < n) :
    ieacdEncrypt hn hpos y N₀ hN₀ C z I (composedPerm hn z ⟨k + 1, hk⟩) =
      ieacdIStar hn y N₀ hN₀ C z I (crossoverPerm hn ⟨k + 1, hk⟩) ^^^
        modAdd (ieacdEncrypt hn hpos y N₀ hN₀ C z I
          (composedPerm hn z ⟨k, Nat.lt_of_succ_lt hk⟩))
          (composedPerm hn z ⟨k + 1, hk⟩).val := by
  simp only [ieacdEncrypt, ieacdIStar2, composedPerm_apply, permuteStep4_apply_perm]
  exact diffRound2_apply_succ hpos (ieacdIStar hn y N₀ hN₀ C z I) (crossoverPerm hn) z hk

/-- Equation `eq:second` at `i = 0` (`main.tex:548`):
`I'(z'(0)) = I^*(u(0)) ⊕ (I^*(u(n-1)) ⊞ z'(0))`. -/
public theorem ieacd_eq_second_zero {n : ℕ} (hn : Even n) (hpos : 0 < n) (y : ℕ → Pixel)
    (N₀ : ℕ) (hN₀ : 0 < N₀) (C : ℕ) (z : Equiv.Perm (Fin n)) (I : Image n) :
    ieacdEncrypt hn hpos y N₀ hN₀ C z I (composedPerm hn z ⟨0, hpos⟩) =
      ieacdIStar hn y N₀ hN₀ C z I (crossoverPerm hn ⟨0, hpos⟩) ^^^
        modAdd (ieacdIStar hn y N₀ hN₀ C z I
          (crossoverPerm hn ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩))
          (composedPerm hn z ⟨0, hpos⟩).val := by
  simp only [ieacdEncrypt, ieacdIStar2, composedPerm_apply, permuteStep4_apply_perm]
  exact diffRound2_apply_zero hpos (ieacdIStar hn y N₀ hN₀ C z I) (crossoverPerm hn) z

end Papers.arxiv_2109_11718
