module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2111_01060.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Variable-Length 0-Query Unary Code and 1-Query Private-Key Hamming LDC

This module formalizes Appendix A and Appendix B of Blocki, Cheng, Grigorescu, Li, Zheng, and
Zhu, *Exponential
Lower Bounds for Locally Decodable and Correctable Codes for Insertions and Deletions*
(`arXiv:2111.01060`):

1. **Appendix A (`appendix.tex:11-14`)**: Binary-to-integer bijection `bitVecToNat`, unary
   length-encoding code $C(x) = 1^{2^{\mathtt{Int}(x) + 1}}$ (`unaryLengthCode`), length sandwich
   bounds for $\delta < 1/6$, and deterministic $0$-query recovery (`unaryLengthDec`,
   `unaryLengthDec_length_eq`).
2. **Appendix B (`appendix.tex:24-30`)**: Concatenated message $x^t$ (`repeatMsg`), $1$-query
   private-key Hamming LDC encoder $C(x; \pi, \mathrm{otp})$ (`privKeyOneQueryEnc`), one-time-pad
   bijection and key-space uniformity (`privKeyOneQueryEncEquiv`, `privKeyOneQueryKeyEquiv`),
   replica index set $S_{\pi, i}$ (`privKeyReplicaSet`), $1$-query decoder (`privKeyOneQueryDec`),
   $\varepsilon$-fooling characterization (`PrivKeyFoolsCoord`), expected corruptions
   $t \cdot |F| / (t n) \le \delta t$ (`avg_card_privKeyReplicaSet_inter_eq`,
   `avg_card_privKeyReplicaSet_inter_le`), and exponential concentration / union bounds
   $\le n \exp(-2(1/2 - \varepsilon - \delta)^2 t)$ over uniform $\pi$ and uniform
   $(\pi, \mathrm{otp})$ (`prob_privKeyReplicaSet_inter_ge_le_exp`,
   `prob_exists_privKeyReplicaSet_inter_ge_le`,
   `prob_exists_privKeyFoolsCoord_of_hammingDist_le`, `prob_exists_privKeyFoolsCoord_xor_le`,
   `prob_privKeyOneQuery_exists_foolsCoord_channel_le`).

## Main declarations

* `Papers.arxiv_2111_01060.bitVecToNat`, `Papers.arxiv_2111_01060.unaryLengthCode`,
  `Papers.arxiv_2111_01060.unaryLengthCode_length_bounds_of_insdelDist_le`,
  `Papers.arxiv_2111_01060.unaryLengthCode_inj_of_insdelDist_le`,
  `Papers.arxiv_2111_01060.unaryLengthDec`,
  `Papers.arxiv_2111_01060.unaryLengthDec_length_eq`.
* `Papers.arxiv_2111_01060.repeatMsg`, `Papers.arxiv_2111_01060.privKeyOneQueryEnc`,
  `Papers.arxiv_2111_01060.privKeyOneQueryEncEquiv`,
  `Papers.arxiv_2111_01060.privKeyOneQueryKeyEquiv`,
  `Papers.arxiv_2111_01060.privKeyReplicaSet`, `Papers.arxiv_2111_01060.privKeyOneQueryDec`,
  `Papers.arxiv_2111_01060.PrivKeyFoolsCoord`,
  `Papers.arxiv_2111_01060.privKeyFoolsCoord_iff_card_uncorrupted_lt`,
  `Papers.arxiv_2111_01060.avg_card_privKeyReplicaSet_inter_eq`,
  `Papers.arxiv_2111_01060.avg_card_privKeyReplicaSet_inter_le`,
  `Papers.arxiv_2111_01060.prob_privKeyReplicaSet_inter_ge_le_exp`,
  `Papers.arxiv_2111_01060.prob_exists_privKeyReplicaSet_inter_ge_le`,
  `Papers.arxiv_2111_01060.prob_exists_privKeyFoolsCoord_of_hammingDist_le`,
  `Papers.arxiv_2111_01060.prob_exists_privKeyFoolsCoord_xor_le`,
  `Papers.arxiv_2111_01060.prob_privKeyOneQuery_exists_foolsCoord_channel_le`.

## Source correspondence

* Appendix A (`\label{sec:note}`, `appendix.tex`, lines 11–14, `arXiv:2111.01060`) ↔
  `bitVecToNat`, `unaryLengthCode`, `unaryLengthCode_length_bounds_of_insdelDist_le`,
  `unaryLengthCode_length_le_bounds_of_insdelDist_le`, `unaryLengthCode_inj_of_insdelDist_le`,
  `unaryLengthDec`, `unaryLengthDec_length_eq`.
* Appendix B (`\label{subsec:privkeyinsdel}`, `appendix.tex`, lines 17–20 and 24–30,
  `arXiv:2111.01060`) ↔ `repeatMsg`, `privKeyOneQueryEnc`, `privKeyOneQueryEncEquiv`,
  `card_filter_privKeyOneQueryEnc_eq`, `privKeyOneQueryKeyEquiv`,
  `card_filter_privKeyOneQueryEnc_prod_eq`, `privKeyReplicaIdx`, `privKeyReplicaSet`,
  `privKeyOneQueryEnc_xor_otp_of_mem`, `privKeyOneQueryDec`, `PrivKeyFoolsCoord`,
  `privKeyFoolsCoord_iff_card_uncorrupted_lt`, `avg_card_privKeyReplicaSet_inter_eq`,
  `avg_card_privKeyReplicaSet_inter_le`, `prob_privKeyReplicaSet_inter_ge_le_exp`,
  `prob_exists_privKeyReplicaSet_inter_ge_le`, `prob_exists_privKeyFoolsCoord_of_hammingDist_le`,
  `prob_exists_privKeyFoolsCoord_xor_le`, `prob_privKeyOneQuery_exists_foolsCoord_channel_le`.

-/

public section

namespace Papers.arxiv_2111_01060

open Finset MeasureTheory ProbabilityTheory

/-! ### Variable-length 0-query unary length-encoding code -/

section UnaryLengthCode

/-- Natural binary-to-integer bijection
$\mathtt{Int} : \{0,1\}^n \xrightarrow{\sim} \{0, \dots, 2^n - 1\}$ sending
$x : \mathrm{Fin}\,n \to \mathrm{Bool}$ to $\sum_{r=0}^{n-1} x_r 2^r$. -/
def bitVecToNat (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Cslib.BitString.equivFin n

theorem bitVecToNat_def (n : ℕ) : bitVecToNat n = Cslib.BitString.equivFin n := by
  rfl

theorem coe_bitVecToNat_apply {n : ℕ} (x : Fin n → Bool) :
    ((bitVecToNat n x) : ℕ) = ∑ i : Fin n, (x i).toNat * 2 ^ (i : ℕ) :=
  Cslib.BitString.val_equivFin_eq_sum x

/-- Variable-length unary length-encoding code $C(x) = 1^{2^{\mathtt{Int}(x) + 1}}$ of maximum
length $m = 2^{2^n}$. -/
def unaryLengthCode {n : ℕ} (x : Fin n → Bool) : List Bool :=
  List.replicate (2 ^ ((bitVecToNat n x).1 + 1)) true

theorem unaryLengthCode_def {n : ℕ} (x : Fin n → Bool) :
    unaryLengthCode x = List.replicate (2 ^ ((bitVecToNat n x).1 + 1)) true := by rfl

/-- The codeword length $|C(x)|$ equals $2^{\mathtt{Int}(x) + 1}$. -/
@[simp, grind =]
theorem length_unaryLengthCode {n : ℕ} (x : Fin n → Bool) :
    (unaryLengthCode x).length = 2 ^ ((bitVecToNat n x).1 + 1) := by
  simp [unaryLengthCode_def]

/-- Every codeword $C(x)$ of `unaryLengthCode` has length at most $2^{2^n}$. -/
theorem length_unaryLengthCode_le {n : ℕ} (x : Fin n → Bool) :
    (unaryLengthCode x).length ≤ 2 ^ (2 ^ n) := by
  rw [length_unaryLengthCode]
  exact Nat.pow_le_pow_right (by decide) (bitVecToNat n x).2

/-- Strict length sandwich for `unaryLengthCode`: for $\delta < 1/6$ and any corrupted word $y$
with $\mathrm{ID}(C(x), y) \le 2 \delta |C(x)|$, the length $m' = |y|$ satisfies
$\frac{2}{3} 2^{\mathtt{Int}(x) + 1} < m' < \frac{4}{3} 2^{\mathtt{Int}(x) + 1}$ and
$\frac{4}{3} 2^{\mathtt{Int}(x) + 1} = \frac{2}{3} 2^{\mathtt{Int}(x) + 2}$. -/
theorem unaryLengthCode_length_bounds_of_insdelDist_le {n : ℕ} (x : Fin n → Bool)
    (y : List Bool) {δ : ℝ} (hδ : δ < 1 / 6)
    (hdist : (insdelDist (unaryLengthCode x) y : ℝ) ≤ 2 * δ * (unaryLengthCode x).length) :
    (2 : ℝ) / 3 * (2 : ℝ) ^ ((bitVecToNat n x).1 + 1) < (y.length : ℝ) ∧
      (y.length : ℝ) < (4 : ℝ) / 3 * (2 : ℝ) ^ ((bitVecToNat n x).1 + 1) ∧
      (4 : ℝ) / 3 * (2 : ℝ) ^ ((bitVecToNat n x).1 + 1) =
        (2 : ℝ) / 3 * (2 : ℝ) ^ ((bitVecToNat n x).1 + 2) := by
  have hlen_sub := (hasInsdelSeq_insdelDist (unaryLengthCode x) y).length_sub_le
  have h1 : ((unaryLengthCode x).length : ℝ) ≤
      (y.length : ℝ) + (insdelDist (unaryLengthCode x) y : ℝ) := by exact_mod_cast hlen_sub.1
  have h2 : (y.length : ℝ) ≤
      ((unaryLengthCode x).length : ℝ) + (insdelDist (unaryLengthCode x) y : ℝ) := by
    exact_mod_cast hlen_sub.2
  have hL : ((unaryLengthCode x).length : ℝ) = (2 : ℝ) ^ ((bitVecToNat n x).1 + 1) := by
    rw [length_unaryLengthCode, Nat.cast_pow, Nat.cast_ofNat]
  have hL_pos : (0 : ℝ) < (2 : ℝ) ^ ((bitVecToNat n x).1 + 1) := by positivity
  rw [hL] at h1 h2 hdist
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [pow_succ (2 : ℝ) ((bitVecToNat n x).1 + 1)]; ring

/-- Non-strict lower and strict upper length bounds for `unaryLengthCode`: when $\delta < 1/6$ and
$\mathrm{ID}(C(x), y) \le 2 \delta |C(x)|$, the length $m' = |y|$ satisfies
$\frac{2}{3} 2^{\mathtt{Int}(x) + 1} \le m' \le \frac{4}{3} 2^{\mathtt{Int}(x) + 1}$ and
$m' < \frac{2}{3} 2^{\mathtt{Int}(x) + 2}$. -/
theorem unaryLengthCode_length_le_bounds_of_insdelDist_le {n : ℕ} (x : Fin n → Bool)
    (y : List Bool) {δ : ℝ} (hδ : δ < 1 / 6)
    (hdist : (insdelDist (unaryLengthCode x) y : ℝ) ≤ 2 * δ * (unaryLengthCode x).length) :
    (2 : ℝ) / 3 * (2 : ℝ) ^ ((bitVecToNat n x).1 + 1) ≤ (y.length : ℝ) ∧
      (y.length : ℝ) ≤ (4 : ℝ) / 3 * (2 : ℝ) ^ ((bitVecToNat n x).1 + 1) ∧
      (y.length : ℝ) < (2 : ℝ) / 3 * (2 : ℝ) ^ ((bitVecToNat n x).1 + 2) := by
  obtain ⟨h1, h2, h3⟩ := unaryLengthCode_length_bounds_of_insdelDist_le x y hδ hdist
  exact ⟨h1.le, h2.le, h3 ▸ h2⟩

/-- Unique $0$-query message recovery from corrupted codeword length: when $\delta < 1/6$, any two
messages $x_1, x_2 \in \{0,1\}^n$ admitting corrupted words $y_1, y_2$ of the same length
$|y_1| = |y_2|$ within relative insdel distance $2 \delta$ must be equal ($x_1 = x_2$). -/
theorem unaryLengthCode_inj_of_insdelDist_le {n : ℕ} {x₁ x₂ : Fin n → Bool}
    {y₁ y₂ : List Bool} {δ : ℝ} (hδ : δ < 1 / 6)
    (hdist₁ : (insdelDist (unaryLengthCode x₁) y₁ : ℝ) ≤ 2 * δ * (unaryLengthCode x₁).length)
    (hdist₂ : (insdelDist (unaryLengthCode x₂) y₂ : ℝ) ≤ 2 * δ * (unaryLengthCode x₂).length)
    (hlen : y₁.length = y₂.length) : x₁ = x₂ := by
  obtain ⟨h1_lo, _, h1_hi⟩ := unaryLengthCode_length_le_bounds_of_insdelDist_le x₁ y₁ hδ hdist₁
  obtain ⟨h2_lo, _, h2_hi⟩ := unaryLengthCode_length_le_bounds_of_insdelDist_le x₂ y₂ hδ hdist₂
  rw [hlen] at h1_lo h1_hi
  apply (bitVecToNat n).injective
  ext; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num)
      (by omega : (bitVecToNat n x₁).1 + 2 ≤ (bitVecToNat n x₂).1 + 1)
    linarith
  · have := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num)
      (by omega : (bitVecToNat n x₂).1 + 2 ≤ (bitVecToNat n x₁).1 + 1)
    linarith

/-- Explicit $0$-query decoder for `unaryLengthCode`: recovers message $x \in \{0,1\}^n$ solely
from the corrupted codeword length $m' = |y|$ via $k = \lfloor \log_2(3 m') \rfloor - 2$. -/
def unaryLengthDec (n : ℕ) (m' : ℕ) : Fin n → Bool :=
  if h : Nat.log 2 (3 * m') - 2 < 2 ^ n then
    (bitVecToNat n).symm ⟨Nat.log 2 (3 * m') - 2, h⟩
  else fun _ ↦ false

theorem unaryLengthDec_def (n : ℕ) (m' : ℕ) :
    unaryLengthDec n m' =
      if h : Nat.log 2 (3 * m') - 2 < 2 ^ n then
        (bitVecToNat n).symm ⟨Nat.log 2 (3 * m') - 2, h⟩
      else fun _ ↦ false := by rfl

/-- The $0$-query decoder `unaryLengthDec n y.length` deterministically recovers $x$ from the
corrupted codeword length $m' = |y|$ alone whenever $\delta < 1/6$ and
$\mathrm{ID}(C(x), y) \le 2 \delta |C(x)|$. -/
theorem unaryLengthDec_length_eq {n : ℕ} (x : Fin n → Bool) (y : List Bool) {δ : ℝ}
    (hδ : δ < 1 / 6)
    (hdist : (insdelDist (unaryLengthCode x) y : ℝ) ≤ 2 * δ * (unaryLengthCode x).length) :
    unaryLengthDec n y.length = x := by
  obtain ⟨hlo, _, hhi⟩ := unaryLengthCode_length_le_bounds_of_insdelDist_le x y hδ hdist
  let k := (bitVecToNat n x).1
  have hlo_nat : 2 ^ (k + 2) ≤ 3 * y.length := by
    have h1 : ((2 ^ (k + 2) : ℕ) : ℝ) ≤ ((3 * y.length : ℕ) : ℝ) := by
      push_cast; rw [show k + 2 = (k + 1) + 1 by omega, pow_succ (2 : ℝ) (k + 1)]; linarith
    exact Nat.cast_le.mp h1
  have hhi_nat : 3 * y.length < 2 ^ (k + 3) := by
    have h1 : ((3 * y.length : ℕ) : ℝ) < ((2 ^ (k + 3) : ℕ) : ℝ) := by
      push_cast; rw [show k + 3 = (k + 2) + 1 by omega, pow_succ (2 : ℝ) (k + 2)]; linarith
    exact Nat.cast_lt.mp h1
  have hne : 3 * y.length ≠ 0 := by have : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow; omega
  have hlog : Nat.log 2 (3 * y.length) = k + 2 :=
    (Nat.log_eq_iff (Or.inr ⟨by decide, hne⟩)).mpr ⟨hlo_nat, hhi_nat⟩
  have hsub : Nat.log 2 (3 * y.length) - 2 = k := by omega
  have hk_lt : k < 2 ^ n := (bitVecToNat n x).2
  simp only [unaryLengthDec, hsub, hk_lt, ↓reduceDIte]
  exact (bitVecToNat n).symm_apply_apply x

end UnaryLengthCode

/-! ### 1-query private-key Hamming LDC and concentration analysis -/

section PrivateKeyOneQueryLDC

/-- The $t$-fold concatenation $x^t \in \{0,1\}^{t n}$ of a message $x \in \{0,1\}^n$, defined by
$(x^t)_k = x_{k \bmod n}$. -/
def repeatMsg {n t : ℕ} (x : Fin n → Bool) (k : Fin (t * n)) : Bool :=
  x ⟨k.1 % n,
    Nat.mod_lt k.1 (Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero k.1 (by simpa [h] using k.2))⟩

theorem repeatMsg_def {n t : ℕ} (x : Fin n → Bool) (k : Fin (t * n)) :
    repeatMsg x k =
      x ⟨k.1 % n,
        Nat.mod_lt k.1
          (Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero k.1 (by simpa [h] using k.2))⟩ := by rfl

/-- The private-key $1$-query Hamming LDC encoder
$C(x; \pi, \mathrm{otp})(j) = (x^t)(\pi^{-1}(j)) \oplus \mathrm{otp}(j)$. -/
def privKeyOneQueryEnc {n t : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin (t * n)))
    (otp : Fin (t * n) → Bool) : Fin (t * n) → Bool :=
  fun j ↦ repeatMsg x (π.symm j) ^^ otp j

theorem privKeyOneQueryEnc_def {n t : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin (t * n)))
    (otp : Fin (t * n) → Bool) :
    privKeyOneQueryEnc x π otp = fun j ↦ repeatMsg x (π.symm j) ^^ otp j := by rfl

@[simp, grind =]
theorem privKeyOneQueryEnc_apply {n t : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin (t * n)))
    (otp : Fin (t * n) → Bool) (j : Fin (t * n)) :
    privKeyOneQueryEnc x π otp j = (repeatMsg x (π.symm j) ^^ otp j) := by rfl

/-- One-time-pad self-inverse bijection $\mathrm{otp} \mapsto C(x; \pi, \mathrm{otp})$ on
$\{0,1\}^{t n}$ for fixed message $x$ and permutation $\pi$. -/
def privKeyOneQueryEncEquiv {n t : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin (t * n))) :
    (Fin (t * n) → Bool) ≃ (Fin (t * n) → Bool) where
  toFun otp := privKeyOneQueryEnc x π otp
  invFun c := privKeyOneQueryEnc x π c
  left_inv otp := by
    ext j; simp only [privKeyOneQueryEnc_apply]
    cases repeatMsg x (π.symm j) <;> cases otp j <;> rfl
  right_inv c := by
    ext j; simp only [privKeyOneQueryEnc_apply]
    cases repeatMsg x (π.symm j) <;> cases c j <;> rfl

@[simp, grind =]
theorem privKeyOneQueryEncEquiv_apply {n t : ℕ} (x : Fin n → Bool)
    (π : Equiv.Perm (Fin (t * n))) (otp : Fin (t * n) → Bool) :
    privKeyOneQueryEncEquiv x π otp = privKeyOneQueryEnc x π otp := by rfl

@[simp, grind =]
theorem privKeyOneQueryEncEquiv_symm_apply {n t : ℕ} (x : Fin n → Bool)
    (π : Equiv.Perm (Fin (t * n))) (c : Fin (t * n) → Bool) :
    (privKeyOneQueryEncEquiv x π).symm c = privKeyOneQueryEnc x π c := by rfl

/-- For every message $x$, permutation $\pi$, and target string $c \in \{0,1\}^{t n}$, there is a
unique one-time pad $\mathrm{otp}$ with $C(x; \pi, \mathrm{otp}) = c$, so for each fixed $\pi$ the
codeword is uniformly distributed over $\{0,1\}^{t n}$. -/
theorem card_filter_privKeyOneQueryEnc_eq {n t : ℕ} (x : Fin n → Bool)
    (π : Equiv.Perm (Fin (t * n))) (c : Fin (t * n) → Bool) :
    (Finset.univ.filter (fun otp ↦ privKeyOneQueryEnc x π otp = c)).card = 1 := by
  have heq : Finset.univ.filter (fun otp ↦ privKeyOneQueryEnc x π otp = c) =
      {(privKeyOneQueryEncEquiv x π).symm c} := by
    ext otp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact (privKeyOneQueryEncEquiv x π).apply_symm_apply c⟩
    rw [← h]; exact ((privKeyOneQueryEncEquiv x π).symm_apply_apply otp).symm
  rw [heq, Finset.card_singleton]

/-- Joint key-to-codeword equivalence $(\pi, \mathrm{otp}) \mapsto (\pi, C(x; \pi, \mathrm{otp}))$
showing that under uniform $(\pi, \mathrm{otp})$, the pair $(\pi, C(x; \pi, \mathrm{otp}))$ is
uniform, so the codeword $C(x; \pi, \mathrm{otp})$ is uniform and independent of $x$ and $\pi$. -/
def privKeyOneQueryKeyEquiv {n t : ℕ} (x : Fin n → Bool) :
    (Equiv.Perm (Fin (t * n)) × (Fin (t * n) → Bool)) ≃
      (Equiv.Perm (Fin (t * n)) × (Fin (t * n) → Bool)) where
  toFun key := (key.1, privKeyOneQueryEnc x key.1 key.2)
  invFun pair := (pair.1, (privKeyOneQueryEncEquiv x pair.1).symm pair.2)
  left_inv key := Prod.ext rfl ((privKeyOneQueryEncEquiv x key.1).symm_apply_apply key.2)
  right_inv pair := Prod.ext rfl ((privKeyOneQueryEncEquiv x pair.1).apply_symm_apply pair.2)

@[simp, grind =]
theorem privKeyOneQueryKeyEquiv_apply {n t : ℕ} (x : Fin n → Bool)
    (key : Equiv.Perm (Fin (t * n)) × (Fin (t * n) → Bool)) :
    privKeyOneQueryKeyEquiv x key = (key.1, privKeyOneQueryEnc x key.1 key.2) := by rfl

@[simp, grind =]
theorem privKeyOneQueryKeyEquiv_symm_apply {n t : ℕ} (x : Fin n → Bool)
    (pair : Equiv.Perm (Fin (t * n)) × (Fin (t * n) → Bool)) :
    (privKeyOneQueryKeyEquiv x).symm pair = (pair.1, privKeyOneQueryEnc x pair.1 pair.2) := by rfl

/-- Over uniform $(\pi, \mathrm{otp})$, every codeword $c \in \{0,1\}^{t n}$ has exactly
$|\mathrm{Perm}(\mathrm{Fin}(t n))| = (t n)!$ preimages, independent of $x$ and $c$. -/
theorem card_filter_privKeyOneQueryEnc_prod_eq {n t : ℕ} (x : Fin n → Bool)
    (c : Fin (t * n) → Bool) :
    (Finset.univ.filter
      (fun key : Equiv.Perm (Fin (t * n)) × (Fin (t * n) → Bool) ↦
        privKeyOneQueryEnc x key.1 key.2 = c)).card =
      Fintype.card (Equiv.Perm (Fin (t * n))) := by
  let f : Equiv.Perm (Fin (t * n)) ↪ Equiv.Perm (Fin (t * n)) × (Fin (t * n) → Bool) :=
    ⟨fun π ↦ (privKeyOneQueryKeyEquiv x).symm (π, c), fun π₁ π₂ h ↦
      congrArg Prod.fst ((privKeyOneQueryKeyEquiv x).symm.injective h)⟩
  have hset : Finset.univ.filter
      (fun key : Equiv.Perm (Fin (t * n)) × (Fin (t * n) → Bool) ↦
        privKeyOneQueryEnc x key.1 key.2 = c) = Finset.univ.map f := by
    ext ⟨π, otp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f,
      Function.Embedding.coeFn_mk, privKeyOneQueryKeyEquiv_symm_apply, Prod.mk.injEq]
    refine ⟨fun h ↦ ⟨π, rfl, h ▸ (privKeyOneQueryEncEquiv x π).symm_apply_apply otp⟩, ?_⟩
    rintro ⟨π', rfl, rfl⟩
    exact (privKeyOneQueryEncEquiv x π').apply_symm_apply c
  rw [hset, Finset.card_map, Finset.card_univ]

/-- The $r$-th replica coordinate $\pi(r n + i) \in \mathrm{Fin}\,(t n)$ of message bit $i$ under
permutation $\pi$. -/
def privKeyReplicaIdx {n t : ℕ} (π : Equiv.Perm (Fin (t * n))) (i : Fin n) (r : Fin t) :
    Fin (t * n) :=
  π ⟨r.1 * n + i.1, by
    calc r.1 * n + i.1 < r.1 * n + n := Nat.add_lt_add_left i.2 _
      _ = (r.1 + 1) * n := by ring
      _ ≤ t * n := Nat.mul_le_mul_right n r.2⟩

/-- The replica coordinate map `r ↦ privKeyReplicaIdx π i r` is injective for all `π` and `i`. -/
theorem privKeyReplicaIdx_injective {n t : ℕ} (π : Equiv.Perm (Fin (t * n))) (i : Fin n) :
    Function.Injective (privKeyReplicaIdx π i) := fun r₁ r₂ h ↦ by
  have hval := congrArg Fin.val (π.injective h)
  dsimp only at hval
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_le i.1 |>.trans_lt i.2)
    (Nat.add_right_cancel hval))

/-- The replica index set $S_{\pi, i} = \{\pi(r n + i) \mid r \in \mathrm{Fin}\,t\}$ of $t$
codeword positions corresponding to message coordinate $x_i$. -/
def privKeyReplicaSet {n t : ℕ} (π : Equiv.Perm (Fin (t * n))) (i : Fin n) :
    Finset (Fin (t * n)) :=
  Finset.univ.image (privKeyReplicaIdx π i)

theorem privKeyReplicaSet_def {n t : ℕ} (π : Equiv.Perm (Fin (t * n))) (i : Fin n) :
    privKeyReplicaSet π i = Finset.univ.image (privKeyReplicaIdx π i) := by rfl

/-- The replica index set $S_{\pi, i}$ has cardinality $t$ for every $i : \mathrm{Fin}\,n$. -/
@[simp]
theorem card_privKeyReplicaSet {n t : ℕ} (π : Equiv.Perm (Fin (t * n))) (i : Fin n) :
    (privKeyReplicaSet π i).card = t := by
  rw [privKeyReplicaSet_def, Finset.card_image_of_injective _ (privKeyReplicaIdx_injective π i),
    Finset.card_univ, Fintype.card_fin]

/-- For every replica position $j \in S_{\pi, i}$, XORing the codeword bit
$C(x; \pi, \mathrm{otp})(j)$ with $\mathrm{otp}(j)$ recovers $x_i$. -/
theorem privKeyOneQueryEnc_xor_otp_of_mem {n t : ℕ} (x : Fin n → Bool)
    (π : Equiv.Perm (Fin (t * n))) (otp : Fin (t * n) → Bool) (i : Fin n)
    {j : Fin (t * n)} (hj : j ∈ privKeyReplicaSet π i) :
    (privKeyOneQueryEnc x π otp j ^^ otp j) = x i := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
  simp only [privKeyOneQueryEnc_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false,
    privKeyReplicaIdx, Equiv.symm_apply_apply, repeatMsg_def]
  congr 1; ext; simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]

/-- The $1$-query private-key local decoder
$\mathsf{Dec}(y, \mathrm{otp}, j) = y(j) \oplus \mathrm{otp}(j)$ evaluating at a sampled replica
index $j \in S_{\pi, i}$. -/
def privKeyOneQueryDec {n t : ℕ} (y otp : Fin (t * n) → Bool) (j : Fin (t * n)) : Bool :=
  y j ^^ otp j

theorem privKeyOneQueryDec_def {n t : ℕ} (y otp : Fin (t * n) → Bool) (j : Fin (t * n)) :
    privKeyOneQueryDec y otp j = (y j ^^ otp j) := by rfl

/-- At any replica index $j \in S_{\pi, i}$, the $1$-query decoder outputs $x_i$ if and only if
$y$ agrees with the uncorrupted codeword $C(x; \pi, \mathrm{otp})$ at position $j$. -/
theorem privKeyOneQueryDec_eq_iff_of_mem {n t : ℕ} (x : Fin n → Bool)
    (π : Equiv.Perm (Fin (t * n))) (otp y : Fin (t * n) → Bool) (i : Fin n)
    {j : Fin (t * n)} (hj : j ∈ privKeyReplicaSet π i) :
    privKeyOneQueryDec y otp j = x i ↔ y j = privKeyOneQueryEnc x π otp j := by
  rw [← privKeyOneQueryEnc_xor_otp_of_mem x π otp i hj, privKeyOneQueryDec_def]
  cases y j <;> cases privKeyOneQueryEnc x π otp j <;> cases otp j <;> decide

/-- The number of query indices $j \in S_{\pi, i}$ on which the $1$-query decoder outputs $x_i$
equals the number of uncorrupted positions in $S_{\pi, i}$. -/
theorem card_privKeyOneQueryDec_eq_card_uncorrupted {n t : ℕ} (x : Fin n → Bool)
    (π : Equiv.Perm (Fin (t * n))) (otp y : Fin (t * n) → Bool) (i : Fin n) :
    ((privKeyReplicaSet π i).filter (fun j ↦ privKeyOneQueryDec y otp j == x i)).card =
      ((privKeyReplicaSet π i).filter (fun j ↦ y j == privKeyOneQueryEnc x π otp j)).card := by
  congr 1; refine Finset.filter_congr fun j hj ↦ ?_
  simp only [beq_iff_eq]; exact privKeyOneQueryDec_eq_iff_of_mem x π otp y i hj

/-- Predicate asserting that a corrupted word $y$ $\varepsilon$-fools the $1$-query private-key
decoder at message coordinate $i$: the decoding success probability over uniform
$j \in S_{\pi, i}$ is strictly less than $\frac{1}{2} + \varepsilon$. -/
def PrivKeyFoolsCoord {n t : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin (t * n)))
    (otp y : Fin (t * n) → Bool) (i : Fin n) (ε : ℝ) : Prop :=
  (((privKeyReplicaSet π i).filter (fun j ↦ privKeyOneQueryDec y otp j == x i)).card : ℝ) /
    (t : ℝ) < 1 / 2 + ε

theorem privKeyFoolsCoord_def {n t : ℕ} (x : Fin n → Bool) (π : Equiv.Perm (Fin (t * n)))
    (otp y : Fin (t * n) → Bool) (i : Fin n) (ε : ℝ) :
    PrivKeyFoolsCoord x π otp y i ε ↔
      (((privKeyReplicaSet π i).filter (fun j ↦ privKeyOneQueryDec y otp j == x i)).card : ℝ) /
        (t : ℝ) < 1 / 2 + ε := by rfl

/-- Characterization of $\varepsilon$-fooling at coordinate $i$: for $1 \le t$, a corrupted word
$y$ $\varepsilon$-fools the $1$-query private-key decoder at coordinate $i$ if and only if the
number of uncorrupted positions in $S_{\pi, i}$ is strictly less than $t(1 / 2 + \varepsilon)$. -/
theorem privKeyFoolsCoord_iff_card_uncorrupted_lt {n t : ℕ} (ht : 1 ≤ t) (x : Fin n → Bool)
    (π : Equiv.Perm (Fin (t * n))) (otp y : Fin (t * n) → Bool) (i : Fin n) (ε : ℝ) :
    PrivKeyFoolsCoord x π otp y i ε ↔
      (((privKeyReplicaSet π i).filter
        (fun j ↦ y j == privKeyOneQueryEnc x π otp j)).card : ℝ) < (t : ℝ) * (1 / 2 + ε) := by
  rw [PrivKeyFoolsCoord, card_privKeyOneQueryDec_eq_card_uncorrupted,
    div_lt_iff₀ (Nat.cast_pos.mpr ht), mul_comm (1 / 2 + ε) (t : ℝ)]

/-! #### Expected corruptions and Hoeffding concentration over uniform permutations -/

private def baseReplicaEmb {n t : ℕ} (i : Fin n) : Fin t ↪ Fin (t * n) :=
  ⟨privKeyReplicaIdx (Equiv.refl (Fin (t * n))) i,
    privKeyReplicaIdx_injective (Equiv.refl (Fin (t * n))) i⟩

private lemma apply_baseReplicaEmb {n t : ℕ} (π : Equiv.Perm (Fin (t * n))) (i : Fin n)
    (r : Fin t) : π (baseReplicaEmb i r) = privKeyReplicaIdx π i r := by rfl

private lemma card_privKeyReplicaSet_inter_eq_filter {n t : ℕ}
    (π : Equiv.Perm (Fin (t * n))) (i : Fin n) (F : Finset (Fin (t * n))) :
    (privKeyReplicaSet π i ∩ F).card =
      (Finset.univ.filter (fun r : Fin t ↦ privKeyReplicaIdx π i r ∈ F)).card := by
  have heq : privKeyReplicaSet π i ∩ F =
      (Finset.univ.filter (fun r : Fin t ↦ privKeyReplicaIdx π i r ∈ F)).image
        (privKeyReplicaIdx π i) := by
    ext j; simp only [privKeyReplicaSet_def, Finset.mem_inter, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨r, hr⟩, hjF⟩ ↦ ⟨r, hr ▸ hjF, hr⟩, fun ⟨r, hrF, hr⟩ ↦ ⟨⟨r, hr⟩, hr ▸ hrF⟩⟩
  rw [heq, Finset.card_image_of_injective _ (privKeyReplicaIdx_injective π i)]

private lemma cast_card_privKeyReplicaSet_inter {n t : ℕ}
    (π : Equiv.Perm (Fin (t * n))) (i : Fin n) (F : Finset (Fin (t * n))) :
    ((privKeyReplicaSet π i ∩ F).card : ℝ) =
      ∑ r : Fin t, (if π (baseReplicaEmb i r) ∈ F then (1 : ℝ) else 0) := by
  rw [card_privKeyReplicaSet_inter_eq_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [apply_baseReplicaEmb]; split_ifs <;> simp

private lemma sum_perm_eval_eq {N : ℕ} (f : Fin N → ℝ) (a : Fin N) :
    (N : ℝ) * ∑ π : Equiv.Perm (Fin N), f (π a) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ∑ j : Fin N, f j := by
  classical
  have hswap : ∀ b : Fin N,
      ∑ π : Equiv.Perm (Fin N), f (π a) = ∑ π : Equiv.Perm (Fin N), f (π b) := fun b ↦ by
    calc ∑ π : Equiv.Perm (Fin N), f (π a)
      _ = ∑ π : Equiv.Perm (Fin N), f ((π * Equiv.swap a b) b) :=
        Finset.sum_congr rfl fun π _ ↦ by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      _ = ∑ π : Equiv.Perm (Fin N), f (π b) :=
        Equiv.sum_comp (Equiv.mulRight (Equiv.swap a b)) (fun π ↦ f (π b))
  calc (N : ℝ) * ∑ π : Equiv.Perm (Fin N), f (π a)
    _ = ∑ _b : Fin N, ∑ π : Equiv.Perm (Fin N), f (π a) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ b : Fin N, ∑ π : Equiv.Perm (Fin N), f (π b) := Finset.sum_congr rfl fun b _ ↦ hswap b
    _ = ∑ π : Equiv.Perm (Fin N), ∑ b : Fin N, f (π b) := Finset.sum_comm
    _ = ∑ _π : Equiv.Perm (Fin N), ∑ j : Fin N, f j :=
      Finset.sum_congr rfl fun π _ ↦ Equiv.sum_comp π f
    _ = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ∑ j : Fin N, f j := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact average corruption count: for $1 \le t$, message coordinate $i : \mathrm{Fin}\,n$, and
any subset $F \subseteq \mathrm{Fin}(t n)$ of corrupted positions, the average of
$|S_{\pi, i} \cap F|$ over uniform $\pi \in \mathrm{Perm}(\mathrm{Fin}(t n))$ equals
$t \cdot |F| / (t n)$. -/
theorem avg_card_privKeyReplicaSet_inter_eq {n t : ℕ} (ht : 1 ≤ t) (i : Fin n)
    (F : Finset (Fin (t * n))) :
    (∑ π : Equiv.Perm (Fin (t * n)), ((privKeyReplicaSet π i ∩ F).card : ℝ)) /
      (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) =
      (t : ℝ) * ((F.card : ℝ) / ((t * n : ℕ) : ℝ)) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le i.1 |>.trans_lt i.2)
  have hN_pos : (0 : ℝ) < ((t * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ht hn)
  have hP_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  let g : Fin (t * n) → ℝ := fun j ↦ if j ∈ F then 1 else 0
  have hg_sum : ∑ j : Fin (t * n), g j = (F.card : ℝ) := by simp [g]
  have hmul : ((t * n : ℕ) : ℝ) *
      ∑ π : Equiv.Perm (Fin (t * n)), ((privKeyReplicaSet π i ∩ F).card : ℝ) =
      (t : ℝ) * ((Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) * (F.card : ℝ)) := by
    simp_rw [cast_card_privKeyReplicaSet_inter]
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ r : Fin t, ((t * n : ℕ) : ℝ) *
          ∑ π : Equiv.Perm (Fin (t * n)), g (π (baseReplicaEmb i r))
      _ = ∑ _r : Fin t, (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) * (F.card : ℝ) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [sum_perm_eval_eq g (baseReplicaEmb i r), hg_sum]
      _ = (t : ℝ) * ((Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) * (F.card : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_iff hP_pos.ne']
  apply mul_left_cancel₀ hN_pos.ne'
  rw [hmul]; field_simp

/-- Expected corruption upper bound: if $|F| \le \delta (t n)$ and $1 \le t$, the average number
of corruptions in $S_{\pi, i}$ over uniform $\pi$ is at most $\delta t$. -/
theorem avg_card_privKeyReplicaSet_inter_le {n t : ℕ} (ht : 1 ≤ t) (i : Fin n)
    (F : Finset (Fin (t * n))) {δ : ℝ} (hF : (F.card : ℝ) ≤ δ * ((t * n : ℕ) : ℝ)) :
    (∑ π : Equiv.Perm (Fin (t * n)), ((privKeyReplicaSet π i ∩ F).card : ℝ)) /
      (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) ≤ δ * (t : ℝ) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le i.1 |>.trans_lt i.2)
  have hN_pos : (0 : ℝ) < ((t * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos ht hn)
  rw [avg_card_privKeyReplicaSet_inter_eq ht i F]
  have hdiv : (F.card : ℝ) / ((t * n : ℕ) : ℝ) ≤ δ := (div_le_iff₀ hN_pos).mpr hF
  nlinarith

private lemma avg_exp_centered_indicator_le {N : ℕ} (hN : 0 < N) (F : Finset (Fin N)) (u : ℝ) :
    (N : ℝ)⁻¹ * ∑ j : Fin N,
      Real.exp (u * ((if j ∈ F then (1 : ℝ) else 0) - (F.card : ℝ) / (N : ℝ))) ≤
      Real.exp (u ^ 2 / 8) := by
  have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let μ : Measure (Fin N) := (uniformFintype (Fin N)).toMeasure
  have _ : IsProbabilityMeasure μ := inferInstance
  have hμ_int : ∀ g : Fin N → ℝ, ∫ j, g j ∂μ = (N : ℝ)⁻¹ * ∑ j : Fin N, g j := fun g ↦ by
    rw [integral_fintype]
    swap
    · exact Integrable.of_finite
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsing : μ.real {j} = (N : ℝ)⁻¹ := by
      dsimp only [Measure.real, μ]
      rw [PMF.toMeasure_apply_singleton _ j MeasurableSet.of_discrete, uniformFintype_apply,
        Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [smul_eq_mul, hsing]
  let X : Fin N → ℝ := fun j ↦ if j ∈ F then 1 else 0
  have hm : AEMeasurable X μ := Measurable.of_discrete.aemeasurable
  have hb : ∀ᵐ j ∂μ, X j ∈ Set.Icc (0 : ℝ) 1 := Filter.Eventually.of_forall fun j ↦ by
    dsimp only [X]; split_ifs <;> constructor <;> norm_num
  have hmean : μ[X] = (F.card : ℝ) / (N : ℝ) := by
    rw [hμ_int X, show ∑ j : Fin N, X j = (F.card : ℝ) by simp [X], inv_mul_eq_div]
  have hmgf := (hasSubgaussianMGF_of_mem_Icc hm hb).mgf_le u
  rw [hmean] at hmgf
  have hrhs : Real.exp (↑(((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal)) * u ^ 2 / 2) =
      Real.exp (u ^ 2 / 8) := by congr 1; norm_num; ring
  rw [mgf, hμ_int, hrhs] at hmgf
  exact hmgf

private lemma exists_perm_comp_eq_of_kernel_eq {N m : ℕ} (σ h : Fin m → Fin N)
    (hker : ∀ r₁ r₂ : Fin m, h r₁ = h r₂ ↔ σ r₁ = σ r₂) :
    ∃ α : Equiv.Perm (Fin N), ∀ r : Fin m, α (σ r) = h r := by
  classical
  let S : Finset (Fin N) := Finset.univ.image σ
  let T : Finset (Fin N) := Finset.univ.image h
  have hex_S : ∀ s : S, ∃ r : Fin m, σ r = s.1 := fun s ↦ by
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp s.2
    exact ⟨r, hr⟩
  let rOf : S → Fin m := fun s ↦ Classical.choose (hex_S s)
  have hrOf : ∀ s : S, σ (rOf s) = s.1 := fun s ↦ Classical.choose_spec (hex_S s)
  let toT : S → T := fun s ↦ ⟨h (rOf s), Finset.mem_image_of_mem h (Finset.mem_univ (rOf s))⟩
  have htoT_inj : Function.Injective toT := fun s₁ s₂ heq ↦ by
    have hh : h (rOf s₁) = h (rOf s₂) := congrArg Subtype.val heq
    have hσ : σ (rOf s₁) = σ (rOf s₂) := (hker _ _).mp hh
    exact Subtype.ext ((hrOf s₁).symm.trans (hσ.trans (hrOf s₂)))
  have htoT_surj : Function.Surjective toT := fun t ↦ by
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp t.2
    let s : S := ⟨σ r, Finset.mem_image_of_mem σ (Finset.mem_univ r)⟩
    refine ⟨s, Subtype.ext ?_⟩
    dsimp only [toT]
    have hσ : σ (rOf s) = σ r := hrOf s
    exact ((hker _ _).mpr hσ).trans hr
  let β₁ : S ≃ T := Equiv.ofBijective toT ⟨htoT_inj, htoT_surj⟩
  have hcard_ST : S.card = T.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr β₁
  let β₂ : (Sᶜ : Finset (Fin N)) ≃ (Tᶜ : Finset (Fin N)) :=
    Fintype.equivOfCardEq (by simp [hcard_ST])
  let α : Equiv.Perm (Fin N) :=
    { toFun := fun j ↦ if hj : j ∈ S then (β₁ ⟨j, hj⟩).1 else (β₂ ⟨j, Finset.mem_compl.mpr hj⟩).1
      invFun := fun k ↦
        if hk : k ∈ T then (β₁.symm ⟨k, hk⟩).1 else (β₂.symm ⟨k, Finset.mem_compl.mpr hk⟩).1
      left_inv := fun j ↦ by
        by_cases hj : j ∈ S
        · have hk : (β₁ ⟨j, hj⟩).1 ∈ T := (β₁ ⟨j, hj⟩).2
          simp [hj, hk]
        · have hjc : j ∈ Sᶜ := Finset.mem_compl.mpr hj
          have hkc : (β₂ ⟨j, hjc⟩).1 ∈ Tᶜ := (β₂ ⟨j, hjc⟩).2
          have hk : (β₂ ⟨j, hjc⟩).1 ∉ T := Finset.mem_compl.mp hkc
          simp [hj, hk]
      right_inv := fun k ↦ by
        by_cases hk : k ∈ T
        · have hj : (β₁.symm ⟨k, hk⟩).1 ∈ S := (β₁.symm ⟨k, hk⟩).2
          simp [hk, hj]
        · have hkc : k ∈ Tᶜ := Finset.mem_compl.mpr hk
          have hjc : (β₂.symm ⟨k, hkc⟩).1 ∈ Sᶜ := (β₂.symm ⟨k, hkc⟩).2
          have hj : (β₂.symm ⟨k, hkc⟩).1 ∉ S := Finset.mem_compl.mp hjc
          simp [hk, hj] }
  refine ⟨α, fun r ↦ ?_⟩
  have hmem : σ r ∈ S := Finset.mem_image_of_mem σ (Finset.mem_univ r)
  dsimp only [α, Equiv.coe_fn_mk]
  simp only [hmem, ↓reduceDIte]
  change h (rOf ⟨σ r, hmem⟩) = h r
  exact (hker _ _).mpr (hrOf ⟨σ r, hmem⟩)

/-- Hoeffding's convex comparison between sampling without replacement and sampling with
replacement (Hoeffding 1963, Theorem 4): for any convex function `φ : ℝ → ℝ` on `Set.univ`,
`0 < N`, embedding `e : Fin m ↪ Fin N`, and values `Y : Fin N → ℝ`, the average of
`φ (∑ r, Y (π (e r)))` over uniform `π ∈ Perm (Fin N)` is at most the average of
`φ (∑ r, Y (σ r))` over uniform `σ : Fin m → Fin N`. -/
private lemma hoeffding_withoutReplacement_le_withReplacement_sum_univ {N m : ℕ} (hN : 0 < N)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (e : Fin m ↪ Fin N) (Y : Fin N → ℝ) :
    (Nat.factorial N : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin N), φ (∑ r : Fin m, Y (π (e r))) ≤
      ((N : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Fin N, φ (∑ r : Fin m, Y (σ r)) := by
  classical
  have hfacN_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hNm_pos : (0 : ℝ) < (N : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hN) m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ∀ g : Fin 0 → ℝ, ∑ r : Fin 0, g r = 0 := fun _ ↦ rfl
    simp_rw [h0]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hfacN_pos.ne', one_mul, pow_zero, inv_one, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      pow_zero, one_smul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfacM_card : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) = (Nat.factorial m : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hfacM_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpt_σ : ∀ σ : Fin m → Fin N,
      ∑ π : Equiv.Perm (Fin N), φ (∑ i : Fin m, Y (π (e i))) ≤
        ∑ π : Equiv.Perm (Fin N), φ (∑ r : Fin m, Y (π (σ r))) := fun σ ↦ by
    let S : Finset (Fin N) := Finset.univ.image σ
    have hS_le : Fintype.card S ≤ m := by
      rw [Fintype.card_coe]
      exact Finset.card_image_le.trans_eq (by simp)
    let g : S ↪ Fin m := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb hS_le)
    let f : Fin m → Fin m := fun r ↦ g ⟨σ r, Finset.mem_image_of_mem σ (Finset.mem_univ r)⟩
    have hf_ker : ∀ r₁ r₂ : Fin m, f r₁ = f r₂ ↔ σ r₁ = σ r₂ := fun r₁ r₂ ↦
      ⟨fun h ↦ congrArg Subtype.val (g.injective h),
        fun h ↦ by dsimp only [f]; congr 1; exact Subtype.ext h⟩
    have hjensen : ∀ π : Equiv.Perm (Fin N),
        φ (∑ i : Fin m, Y (π (e i))) ≤
          (Nat.factorial m : ℝ)⁻¹ *
            ∑ τ : Equiv.Perm (Fin m), φ (∑ r : Fin m, Y (π (e (τ (f r))))) := fun π ↦ by
      let x : Fin m → ℝ := fun i ↦ Y (π (e i))
      have havg : (Nat.factorial m : ℝ)⁻¹ *
          ∑ τ : Equiv.Perm (Fin m), ∑ r : Fin m, x (τ (f r)) = ∑ i : Fin m, x i := by
        have hmul : (m : ℝ) * ∑ τ : Equiv.Perm (Fin m), ∑ r : Fin m, x (τ (f r)) =
            (m : ℝ) * ((Nat.factorial m : ℝ) * ∑ i : Fin m, x i) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          calc ∑ r : Fin m, (m : ℝ) * ∑ τ : Equiv.Perm (Fin m), x (τ (f r))
            _ = ∑ _r : Fin m, (Nat.factorial m : ℝ) * ∑ i : Fin m, x i :=
                Finset.sum_congr rfl fun r _ ↦ by
                  rw [sum_perm_eval_eq x (f r), hfacM_card]
            _ = (m : ℝ) * ((Nat.factorial m : ℝ) * ∑ i : Fin m, x i) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_left_cancel₀ hm_pos.ne' hmul, ← mul_assoc, inv_mul_cancel₀ hfacM_pos.ne', one_mul]
      have hw_sum : ∑ _τ : Equiv.Perm (Fin m), (Nat.factorial m : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hfacM_card,
          mul_inv_cancel₀ hfacM_pos.ne']
      have hconv := hφ.map_sum_le (t := Finset.univ)
        (w := fun _ : Equiv.Perm (Fin m) ↦ (Nat.factorial m : ℝ)⁻¹)
        (p := fun τ : Equiv.Perm (Fin m) ↦ ∑ r : Fin m, x (τ (f r)))
        (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ Set.mem_univ _)
      simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
      rwa [havg] at hconv
    have hτ_eq : ∀ τ : Equiv.Perm (Fin m),
        ∑ π : Equiv.Perm (Fin N), φ (∑ r : Fin m, Y (π (e (τ (f r))))) =
          ∑ π : Equiv.Perm (Fin N), φ (∑ r : Fin m, Y (π (σ r))) := fun τ ↦ by
      obtain ⟨α, hα⟩ := exists_perm_comp_eq_of_kernel_eq σ (fun r ↦ e (τ (f r))) (fun r₁ r₂ ↦ by
        rw [e.injective.eq_iff, τ.injective.eq_iff, hf_ker])
      calc ∑ π : Equiv.Perm (Fin N), φ (∑ r : Fin m, Y (π (e (τ (f r)))))
        _ = ∑ π : Equiv.Perm (Fin N), φ (∑ r : Fin m, Y ((π * α) (σ r))) :=
            Finset.sum_congr rfl fun π _ ↦ by simp_rw [Equiv.Perm.mul_apply, hα]
        _ = ∑ π : Equiv.Perm (Fin N), φ (∑ r : Fin m, Y (π (σ r))) :=
            Equiv.sum_comp (Equiv.mulRight α) (fun π ↦ φ (∑ r : Fin m, Y (π (σ r))))
    calc ∑ π : Equiv.Perm (Fin N), φ (∑ i : Fin m, Y (π (e i)))
      _ ≤ ∑ π : Equiv.Perm (Fin N),
            ((Nat.factorial m : ℝ)⁻¹ *
              ∑ τ : Equiv.Perm (Fin m), φ (∑ r : Fin m, Y (π (e (τ (f r)))))) :=
          Finset.sum_le_sum fun π _ ↦ hjensen π
      _ = (Nat.factorial m : ℝ)⁻¹ *
            ∑ τ : Equiv.Perm (Fin m),
              ∑ π : Equiv.Perm (Fin N), φ (∑ r : Fin m, Y (π (e (τ (f r))))) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (Nat.factorial m : ℝ)⁻¹ *
            ∑ _τ : Equiv.Perm (Fin m), ∑ π : Equiv.Perm (Fin N), φ (∑ r : Fin m, Y (π (σ r))) := by
          simp_rw [hτ_eq]
      _ = ∑ π : Equiv.Perm (Fin N), φ (∑ r : Fin m, Y (π (σ r))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hfacM_card, ← mul_assoc,
            inv_mul_cancel₀ hfacM_pos.ne', one_mul]
  have hsum_all : ((N : ℝ) ^ m) * ∑ π : Equiv.Perm (Fin N), φ (∑ i : Fin m, Y (π (e i))) ≤
      (Nat.factorial N : ℝ) * ∑ σ : Fin m → Fin N, φ (∑ r : Fin m, Y (σ r)) := by
    calc ((N : ℝ) ^ m) * ∑ π : Equiv.Perm (Fin N), φ (∑ i : Fin m, Y (π (e i)))
      _ = ∑ _σ : Fin m → Fin N, ∑ π : Equiv.Perm (Fin N), φ (∑ i : Fin m, Y (π (e i))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      _ ≤ ∑ σ : Fin m → Fin N, ∑ π : Equiv.Perm (Fin N), φ (∑ r : Fin m, Y (π (σ r))) :=
          Finset.sum_le_sum fun σ _ ↦ hpt_σ σ
      _ = ∑ π : Equiv.Perm (Fin N), ∑ σ : Fin m → Fin N, φ (∑ r : Fin m, Y (π (σ r))) :=
          Finset.sum_comm
      _ = ∑ _π : Equiv.Perm (Fin N), ∑ σ : Fin m → Fin N, φ (∑ r : Fin m, Y (σ r)) :=
          Finset.sum_congr rfl fun π _ ↦
            Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin m)) π)
              (fun σ ↦ φ (∑ r : Fin m, Y (σ r)))
      _ = (Nat.factorial N : ℝ) * ∑ σ : Fin m → Fin N, φ (∑ r : Fin m, Y (σ r)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hfacN_pos hNm_pos]
  linarith

private lemma mgf_withoutReplacement_centered_le {N m : ℕ} (hN : 0 < N) (e : Fin m ↪ Fin N)
    (F : Finset (Fin N)) (u : ℝ) :
    (Nat.factorial N : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin N),
      Real.exp (u * ∑ r : Fin m,
        ((if π (e r) ∈ F then (1 : ℝ) else 0) - (F.card : ℝ) / (N : ℝ))) ≤
      Real.exp ((m : ℝ) * u ^ 2 / 8) := by
  let Y : Fin N → ℝ := fun j ↦ (if j ∈ F then (1 : ℝ) else 0) - (F.card : ℝ) / (N : ℝ)
  let φ : ℝ → ℝ := fun s ↦ Real.exp (u * s)
  have hφ : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [φ, smul_eq_mul]
    rw [show u * (a * x + b * y) = a * (u * x) + b * (u * y) by ring]
    exact convexOn_exp.2 trivial trivial ha hb hab
  refine (hoeffding_withoutReplacement_le_withReplacement_sum_univ hN hφ e Y).trans ?_
  have hrepl : ((N : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Fin N, φ (∑ r : Fin m, Y (σ r)) =
      ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.exp (u * Y j)) ^ m := by
    have hprod : ∀ σ : Fin m → Fin N, φ (∑ r : Fin m, Y (σ r)) =
        ∏ r : Fin m, Real.exp (u * Y (σ r)) := fun σ ↦ by
      dsimp only [φ]; rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod, ← Fintype.sum_pow (fun j : Fin N ↦ Real.exp (u * Y j)) m, mul_pow, inv_pow]
  rw [hrepl]
  have hnonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, Real.exp (u * Y j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  calc ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.exp (u * Y j)) ^ m
    _ ≤ (Real.exp (u ^ 2 / 8)) ^ m :=
      pow_le_pow_left₀ hnonneg (avg_exp_centered_indicator_le hN F u) m
    _ = Real.exp ((m : ℝ) * u ^ 2 / 8) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Single-coordinate Hoeffding concentration bound without replacement: for $1 \le t$,
$i : \mathrm{Fin}\,n$, $|F| \le \delta (t n)$, and $\delta + \varepsilon \le 1/2$, the fraction of
permutations $\pi \in \mathrm{Perm}(\mathrm{Fin}(t n))$ for which
$|S_{\pi, i} \cap F| \ge t(1/2 - \varepsilon)$ is at most
$\exp(-2(1/2 - \varepsilon - \delta)^2 t)$. -/
theorem prob_privKeyReplicaSet_inter_ge_le_exp {n t : ℕ} (ht : 1 ≤ t) (i : Fin n)
    (F : Finset (Fin (t * n))) {δ ε : ℝ} (hF : (F.card : ℝ) ≤ δ * ((t * n : ℕ) : ℝ))
    (hδε : δ + ε ≤ 1 / 2) :
    ((Nat.card {π : Equiv.Perm (Fin (t * n)) //
        (t : ℝ) * (1 / 2 - ε) ≤ ((privKeyReplicaSet π i ∩ F).card : ℝ)} : ℕ) : ℝ) /
      (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) ≤
      Real.exp (-2 * (1 / 2 - ε - δ) ^ 2 * (t : ℝ)) := by
  classical
  let N : ℕ := t * n
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le i.1 |>.trans_lt i.2)
  have hN : 0 < N := Nat.mul_pos ht hn
  have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  let p : ℝ := (F.card : ℝ) / (N : ℝ)
  have hp_le : p ≤ δ := (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr hF
  let Δ : ℝ := 1 / 2 - ε - δ
  have hΔ : 0 ≤ Δ := by dsimp only [Δ]; linarith
  let u : ℝ := 4 * Δ
  have hu : 0 ≤ u := by positivity
  let Y : Fin N → ℝ := fun j ↦ (if j ∈ F then (1 : ℝ) else 0) - p
  let B : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter (fun π ↦ (t : ℝ) * (1 / 2 - ε) ≤ ((privKeyReplicaSet π i ∩ F).card : ℝ))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_perm, Fintype.card_fin]
  have hmarkov : (B.card : ℝ) * Real.exp (u * ((t : ℝ) * Δ)) ≤
      ∑ π : Equiv.Perm (Fin N), Real.exp (u * ∑ r : Fin t, Y (π (baseReplicaEmb i r))) := by
    calc (B.card : ℝ) * Real.exp (u * ((t : ℝ) * Δ))
      _ = ∑ _π ∈ B, Real.exp (u * ((t : ℝ) * Δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ π ∈ B, Real.exp (u * ∑ r : Fin t, Y (π (baseReplicaEmb i r))) := by
        refine Finset.sum_le_sum fun π hπ ↦ Real.exp_le_exp.mpr ?_
        have hπ_ge := (Finset.mem_filter.mp hπ).2
        have hsumY : ∑ r : Fin t, Y (π (baseReplicaEmb i r)) =
            ((privKeyReplicaSet π i ∩ F).card : ℝ) - (t : ℝ) * p := by
          dsimp only [Y]; rw [Finset.sum_sub_distrib, ← cast_card_privKeyReplicaSet_inter,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hdiff : (t : ℝ) * Δ ≤ ∑ r : Fin t, Y (π (baseReplicaEmb i r)) := by
          rw [hsumY]
          have := mul_le_mul_of_nonneg_left (by dsimp only [Δ]; linarith : p + Δ ≤ 1 / 2 - ε)
            (Nat.cast_nonneg t)
          linarith
        exact mul_le_mul_of_nonneg_left hdiff hu
      _ ≤ ∑ π : Equiv.Perm (Fin N), Real.exp (u * ∑ r : Fin t, Y (π (baseReplicaEmb i r))) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
  have hsum_le : ∑ π : Equiv.Perm (Fin N),
      Real.exp (u * ∑ r : Fin t, Y (π (baseReplicaEmb i r))) ≤
      (Nat.factorial N : ℝ) * Real.exp ((t : ℝ) * u ^ 2 / 8) := by
    have h1 := mul_le_mul_of_nonneg_left
      (mgf_withoutReplacement_centered_le hN (baseReplicaEmb i) F u) hfac_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hfac_pos.ne', one_mul] at h1
  rw [div_le_iff₀ hfac_pos]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (u * ((t : ℝ) * Δ)))
  calc (B.card : ℝ) * Real.exp (u * ((t : ℝ) * Δ))
    _ ≤ (Nat.factorial N : ℝ) * Real.exp ((t : ℝ) * u ^ 2 / 8) := hmarkov.trans hsum_le
    _ = Real.exp (-2 * Δ ^ 2 * (t : ℝ)) * (Nat.factorial N : ℝ) *
        Real.exp (u * ((t : ℝ) * Δ)) := by
      rw [mul_comm (Real.exp (-2 * Δ ^ 2 * (t : ℝ))) (Nat.factorial N : ℝ),
        mul_assoc, ← Real.exp_add]
      congr 2; dsimp only [u]; ring

/-- Union bound over coordinates $i : \mathrm{Fin}\,n$: when $1 \le t$, $|F| \le \delta (t n)$,
and $\delta + \varepsilon \le 1/2$, the fraction of permutations
$\pi \in \mathrm{Perm}(\mathrm{Fin}(t n))$ for which some coordinate $i$ suffers at least
$t(1/2 - \varepsilon)$ corruptions in $S_{\pi, i}$ is at most
$n \exp(-2(1/2 - \varepsilon - \delta)^2 t)$. -/
theorem prob_exists_privKeyReplicaSet_inter_ge_le {n t : ℕ} (ht : 1 ≤ t)
    (F : Finset (Fin (t * n))) {δ ε : ℝ} (hF : (F.card : ℝ) ≤ δ * ((t * n : ℕ) : ℝ))
    (hδε : δ + ε ≤ 1 / 2) :
    ((Nat.card {π : Equiv.Perm (Fin (t * n)) //
        ∃ i : Fin n, (t : ℝ) * (1 / 2 - ε) ≤ ((privKeyReplicaSet π i ∩ F).card : ℝ)} : ℕ) : ℝ) /
      (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) ≤
      (n : ℝ) * Real.exp (-2 * (1 / 2 - ε - δ) ^ 2 * (t : ℝ)) := by
  classical
  have hP_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  let Bi : Fin n → Finset (Equiv.Perm (Fin (t * n))) := fun i ↦
    Finset.univ.filter (fun π ↦ (t : ℝ) * (1 / 2 - ε) ≤ ((privKeyReplicaSet π i ∩ F).card : ℝ))
  have hunion : Finset.univ.filter
      (fun π : Equiv.Perm (Fin (t * n)) ↦
        ∃ i : Fin n, (t : ℝ) * (1 / 2 - ε) ≤ ((privKeyReplicaSet π i ∩ F).card : ℝ)) =
      Finset.univ.biUnion Bi := by ext π; simp [Bi]
  have hcard_le : (Nat.card {π : Equiv.Perm (Fin (t * n)) //
      ∃ i : Fin n, (t : ℝ) * (1 / 2 - ε) ≤ ((privKeyReplicaSet π i ∩ F).card : ℝ)} : ℝ) ≤
      ∑ i : Fin n, ((Bi i).card : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hunion]
    exact_mod_cast Finset.card_biUnion_le
  calc ((Nat.card {π : Equiv.Perm (Fin (t * n)) //
        ∃ i : Fin n, (t : ℝ) * (1 / 2 - ε) ≤ ((privKeyReplicaSet π i ∩ F).card : ℝ)} : ℕ) : ℝ) /
      (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ)
    _ ≤ (∑ i : Fin n, ((Bi i).card : ℝ)) / (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) :=
      div_le_div_of_nonneg_right hcard_le hP_pos.le
    _ = ∑ i : Fin n, ((Bi i).card : ℝ) / (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) :=
      Finset.sum_div ..
    _ ≤ ∑ _i : Fin n, Real.exp (-2 * (1 / 2 - ε - δ) ^ 2 * (t : ℝ)) :=
      Finset.sum_le_sum fun i _ ↦ by
        have hi := prob_privKeyReplicaSet_inter_ge_le_exp ht i F hF hδε
        rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hi
    _ = (n : ℝ) * Real.exp (-2 * (1 / 2 - ε - δ) ^ 2 * (t : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma card_uncorrupted_add_card_inter_diff {n t : ℕ}
    (π : Equiv.Perm (Fin (t * n))) (c y : Fin (t * n) → Bool) (i : Fin n) :
    ((privKeyReplicaSet π i).filter (fun j ↦ y j == c j)).card +
      (privKeyReplicaSet π i ∩ Finset.univ.filter (fun j ↦ y j ≠ c j)).card = t := by
  have hinter : privKeyReplicaSet π i ∩ Finset.univ.filter (fun j ↦ y j ≠ c j) =
      (privKeyReplicaSet π i).filter (fun j ↦ !(y j == c j)) := by ext j; simp
  rw [hinter]
  exact (Finset.card_filter_add_card_filter_not
    (s := privKeyReplicaSet π i) (p := fun j ↦ (y j == c j) = true)).trans
    (card_privKeyReplicaSet π i)

/-- Concentration bound for $\varepsilon$-fooling given codeword $c$ and corrupted word $y$ within
relative Hamming distance $\delta$: when $1 \le t$, $d_{\mathrm{Ham}}(y, c) \le \delta (t n)$, and
$\delta + \varepsilon < 1/2$, the fraction of permutations $\pi$ for which $y$ $\varepsilon$-fools
some coordinate $i$ (under the unique one-time pad realizing $c$) is at most
$n \exp(-2(1/2 - \varepsilon - \delta)^2 t)$. -/
theorem prob_exists_privKeyFoolsCoord_of_hammingDist_le {n t : ℕ} (ht : 1 ≤ t)
    (x : Fin n → Bool) (c y : Fin (t * n) → Bool) {δ ε : ℝ}
    (hdist : (hammingDist y c : ℝ) ≤ δ * ((t * n : ℕ) : ℝ)) (hδε : δ + ε < 1 / 2) :
    ((Nat.card {π : Equiv.Perm (Fin (t * n)) //
        ∃ i : Fin n, PrivKeyFoolsCoord x π (privKeyOneQueryEnc x π c) y i ε} : ℕ) : ℝ) /
      (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) ≤
      (n : ℝ) * Real.exp (-2 * (1 / 2 - ε - δ) ^ 2 * (t : ℝ)) := by
  let F : Finset (Fin (t * n)) := Finset.univ.filter (fun j ↦ y j ≠ c j)
  have hF_card : (F.card : ℝ) ≤ δ * ((t * n : ℕ) : ℝ) := by simpa [F, hammingDist] using hdist
  have hP_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmono : Nat.card {π : Equiv.Perm (Fin (t * n)) //
        ∃ i : Fin n, PrivKeyFoolsCoord x π (privKeyOneQueryEnc x π c) y i ε} ≤
      Nat.card {π : Equiv.Perm (Fin (t * n)) //
        ∃ i : Fin n, (t : ℝ) * (1 / 2 - ε) ≤ ((privKeyReplicaSet π i ∩ F).card : ℝ)} := by
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
    refine Finset.card_le_card fun π hπ ↦ ?_
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hπ).2
    have henc : privKeyOneQueryEnc x π (privKeyOneQueryEnc x π c) = c :=
      (privKeyOneQueryEncEquiv x π).apply_symm_apply c
    rw [privKeyFoolsCoord_iff_card_uncorrupted_lt ht, henc] at hi
    have hsum : (((privKeyReplicaSet π i).filter (fun j ↦ y j == c j)).card : ℝ) +
        ((privKeyReplicaSet π i ∩ F).card : ℝ) = (t : ℝ) := by
      exact_mod_cast card_uncorrupted_add_card_inter_diff π c y i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ π, ⟨i, by linarith⟩⟩
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmono) hP_pos.le).trans
    (prob_exists_privKeyReplicaSet_inter_ge_le ht F hF_card hδε.le)

/-- Concentration bound for $\varepsilon$-fooling under an additive error vector `err` of Hamming
weight at most $\delta (t n)$: for $1 \le t$ and $\delta + \varepsilon < 1/2$, the fraction of
permutations $\pi$ where $C(x; \pi, \mathrm{otp}) \oplus \mathrm{err}$ $\varepsilon$-fools some
coordinate $i$ is at most $n \exp(-2(1/2 - \varepsilon - \delta)^2 t)$. -/
theorem prob_exists_privKeyFoolsCoord_xor_le {n t : ℕ} (ht : 1 ≤ t)
    (x : Fin n → Bool) (otp err : Fin (t * n) → Bool) {δ ε : ℝ}
    (herr : ((Finset.univ.filter (fun j : Fin (t * n) ↦ err j = true)).card : ℝ) ≤
      δ * ((t * n : ℕ) : ℝ)) (hδε : δ + ε < 1 / 2) :
    ((Nat.card {π : Equiv.Perm (Fin (t * n)) // ∃ i : Fin n,
        PrivKeyFoolsCoord x π otp (fun j ↦ privKeyOneQueryEnc x π otp j ^^ err j) i ε} : ℕ) : ℝ) /
      (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) ≤
      (n : ℝ) * Real.exp (-2 * (1 / 2 - ε - δ) ^ 2 * (t : ℝ)) := by
  let F : Finset (Fin (t * n)) := Finset.univ.filter (fun j ↦ err j = true)
  have hP_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (t * n))) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmono : Nat.card {π : Equiv.Perm (Fin (t * n)) // ∃ i : Fin n,
        PrivKeyFoolsCoord x π otp (fun j ↦ privKeyOneQueryEnc x π otp j ^^ err j) i ε} ≤
      Nat.card {π : Equiv.Perm (Fin (t * n)) //
        ∃ i : Fin n, (t : ℝ) * (1 / 2 - ε) ≤ ((privKeyReplicaSet π i ∩ F).card : ℝ)} := by
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
    refine Finset.card_le_card fun π hπ ↦ ?_
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hπ).2
    rw [privKeyFoolsCoord_iff_card_uncorrupted_lt ht] at hi
    let c := privKeyOneQueryEnc x π otp
    let y : Fin (t * n) → Bool := fun j ↦ c j ^^ err j
    have hF_eq : Finset.univ.filter (fun j ↦ y j ≠ c j) = F := by
      ext j; dsimp only [y, F]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases c j <;> cases err j <;> decide
    have hsum : (((privKeyReplicaSet π i).filter (fun j ↦ y j == c j)).card : ℝ) +
        ((privKeyReplicaSet π i ∩ F).card : ℝ) = (t : ℝ) := by
      rw [← hF_eq]; exact_mod_cast card_uncorrupted_add_card_inter_diff π c y i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ π, ⟨i, by linarith⟩⟩
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmono) hP_pos.le).trans
    (prob_exists_privKeyReplicaSet_inter_ge_le ht F herr hδε.le)

/-- End-to-end private-key security against any oblivious Hamming channel: for any channel
$\mathcal{A}(x, c)$ without access to $(\pi, \mathrm{otp})$, any $x \in \{0,1\}^n$, $1 \le t$, and
$\delta + \varepsilon < 1/2$, the fraction of keys $(\pi, \mathrm{otp})$ for which
$y = \mathcal{A}(x, C(x; \pi, \mathrm{otp}))$ satisfies
$d_{\mathrm{Ham}}(y, C(x; \pi, \mathrm{otp})) \le \delta (t n)$ and $\varepsilon$-fools some
coordinate $i$ is at most $n \exp(-2(1/2 - \varepsilon - \delta)^2 t)$. -/
theorem prob_privKeyOneQuery_exists_foolsCoord_channel_le {n t : ℕ} (ht : 1 ≤ t)
    (channel : (Fin n → Bool) → (Fin (t * n) → Bool) → (Fin (t * n) → Bool))
    (x : Fin n → Bool) {δ ε : ℝ} (hδε : δ + ε < 1 / 2) :
    ((Nat.card {key : Equiv.Perm (Fin (t * n)) × (Fin (t * n) → Bool) //
        (hammingDist (channel x (privKeyOneQueryEnc x key.1 key.2))
          (privKeyOneQueryEnc x key.1 key.2) : ℝ) ≤ δ * ((t * n : ℕ) : ℝ) ∧
        ∃ i : Fin n, PrivKeyFoolsCoord x key.1 key.2
          (channel x (privKeyOneQueryEnc x key.1 key.2)) i ε} : ℕ) : ℝ) /
      (Fintype.card (Equiv.Perm (Fin (t * n)) × (Fin (t * n) → Bool)) : ℝ) ≤
      (n : ℝ) * Real.exp (-2 * (1 / 2 - ε - δ) ^ 2 * (t : ℝ)) := by
  classical
  let Pperm := Fintype.card (Equiv.Perm (Fin (t * n)))
  let Pcode := Fintype.card (Fin (t * n) → Bool)
  have hPperm_pos : (0 : ℝ) < (Pperm : ℝ) := by
    dsimp only [Pperm]; rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hPcode_pos : (0 : ℝ) < (Pcode : ℝ) := by
    dsimp only [Pcode]; rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity
  let E : (Equiv.Perm (Fin (t * n)) × (Fin (t * n) → Bool)) → Prop := fun pair ↦
    (hammingDist (channel x pair.2) pair.2 : ℝ) ≤ δ * ((t * n : ℕ) : ℝ) ∧
      ∃ i : Fin n, PrivKeyFoolsCoord x pair.1 (privKeyOneQueryEnc x pair.1 pair.2)
        (channel x pair.2) i ε
  have hbij : Nat.card {key : Equiv.Perm (Fin (t * n)) × (Fin (t * n) → Bool) //
        (hammingDist (channel x (privKeyOneQueryEnc x key.1 key.2))
          (privKeyOneQueryEnc x key.1 key.2) : ℝ) ≤ δ * ((t * n : ℕ) : ℝ) ∧
        ∃ i : Fin n, PrivKeyFoolsCoord x key.1 key.2
          (channel x (privKeyOneQueryEnc x key.1 key.2)) i ε} = (Finset.univ.filter E).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun key _ ↦ privKeyOneQueryKeyEquiv x key)
      (fun key hkey ↦ ?_) (fun _ _ _ _ h ↦ (privKeyOneQueryKeyEquiv x).injective h)
      (fun pair hpair ↦ ⟨(privKeyOneQueryKeyEquiv x).symm pair, ?_,
        (privKeyOneQueryKeyEquiv x).apply_symm_apply pair⟩)
    · obtain ⟨hd, hi⟩ := (Finset.mem_filter.mp hkey).2
      have hotp : privKeyOneQueryEnc x key.1 (privKeyOneQueryEnc x key.1 key.2) = key.2 :=
        (privKeyOneQueryEncEquiv x key.1).symm_apply_apply key.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hd, by simpa [hotp] using hi⟩⟩
    · obtain ⟨hd, hi⟩ := (Finset.mem_filter.mp hpair).2
      have hc : privKeyOneQueryEnc x pair.1 (privKeyOneQueryEnc x pair.1 pair.2) = pair.2 :=
        (privKeyOneQueryEncEquiv x pair.1).apply_symm_apply pair.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hc.symm ▸ hd, by simpa [hc] using hi⟩⟩
  have hslice : ((Finset.univ.filter E).card : ℝ) ≤ ∑ _c : Fin (t * n) → Bool,
      (Pperm : ℝ) * ((n : ℝ) * Real.exp (-2 * (1 / 2 - ε - δ) ^ 2 * (t : ℝ))) := by
    have hprod : (Finset.univ.filter E).card = ∑ c : Fin (t * n) → Bool,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin (t * n)) ↦ E (π, c))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun pair _ ↦ ⟨pair.2, pair.1⟩)
        (fun pair hp ↦ by simp [Finset.mem_sigma, (Finset.mem_filter.mp hp).2])
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
          rcases Sigma.mk.injEq .. |>.mp h with ⟨rfl, hπ⟩; exact Prod.ext (eq_of_heq hπ) rfl)
        (fun ⟨c, π⟩ hp ↦
          ⟨(π, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp⟩, rfl⟩)
    rw [hprod, Nat.cast_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
    by_cases hc : (hammingDist (channel x c) c : ℝ) ≤ δ * ((t * n : ℕ) : ℝ)
    · have hsub : Finset.univ.filter (fun π : Equiv.Perm (Fin (t * n)) ↦ E (π, c)) ⊆
          Finset.univ.filter (fun π : Equiv.Perm (Fin (t * n)) ↦
            ∃ i : Fin n, PrivKeyFoolsCoord x π (privKeyOneQueryEnc x π c) (channel x c) i ε) :=
        fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ π, (Finset.mem_filter.mp hπ).2.2⟩
      have hcard_c : ((Finset.univ.filter (fun π ↦ E (π, c))).card : ℝ) ≤
          ((Nat.card {π : Equiv.Perm (Fin (t * n)) // ∃ i : Fin n,
            PrivKeyFoolsCoord x π (privKeyOneQueryEnc x π c) (channel x c) i ε} : ℕ) : ℝ) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact_mod_cast Finset.card_le_card hsub
      have hmul_c := (div_le_iff₀ hPperm_pos).mp
        (prob_exists_privKeyFoolsCoord_of_hammingDist_le ht x c (channel x c) hc hδε)
      linarith
    · rw [Finset.filter_eq_empty_iff.mpr fun _ _ hE ↦ hc hE.1, Finset.card_empty, Nat.cast_zero]
      positivity
  have hcard_prod : (Fintype.card (Equiv.Perm (Fin (t * n)) × (Fin (t * n) → Bool)) : ℝ) =
      (Pperm : ℝ) * (Pcode : ℝ) := by rw [Fintype.card_prod, Nat.cast_mul]
  rw [hbij, hcard_prod, div_le_iff₀ (mul_pos hPperm_pos hPcode_pos)]
  refine hslice.trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end PrivateKeyOneQueryLDC

end Papers.arxiv_2111_01060
