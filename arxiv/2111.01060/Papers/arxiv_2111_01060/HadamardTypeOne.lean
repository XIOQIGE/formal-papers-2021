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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2111_01060.Defs

/-!
# Zero-Padded Hadamard LDCs for Type 1 Prefix-Deletion Errors

This module formalizes Appendix C of Blocki, Cheng, Grigorescu,
Li, Zheng, and Zhu, *Exponential Lower Bounds for Locally Decodable and Correctable Codes for
Insertions and Deletions* (`arXiv:2111.01060`):

- Type 1 prefix-deletion error operator $D_e(y)$ (`typeOneError`) deleting the first $e$ bits of
  $y \in \{0,1\}^m$ and appending $e$ suffix bits, with $\mathrm{LCS}(y, D_e(y)) \ge m - e$,
  $\mathrm{ID}(y, D_e(y)) \le 2 e$, and $\mathrm{ED}(y, D_e(y)) \le 2 e$.
- Binary Hadamard evaluation $f_{\mathbf{x}}(a) = \bigoplus_{j=0}^{N-1} a_j x_j$
  (`hadamardBitEval`), $t$-fold zero-padded message $\mathbf{x}^{(t)} \in \{0,1\}^{t n}$
  (`zeroPadMsg`), and zero-padded Hadamard encoder (`paddedHadamardEnc`).
- Bitwise dominance $a \le_2 b$ (`bitwiseLe`) and bad/good query indices (`IsBadHadamardQuery`,
  `IsGoodHadamardQuery`).
- Claim 12 (`hadamardBitEval_zeroPadMsg_xor_add_two_pow`), Claim 13
  (`card_isGoodHadamardQuery_ge_pow_sub`, `card_isGoodHadamardQuery_real_ge`,
  `card_isGoodHadamardQuery_real_ge_sub`), and Theorem 6 (`typeOneHadamardDec`,
  `card_typeOneHadamardDec_eq_ge`, `card_typeOneHadamardDec_real_ge_of_le_delta`,
  `card_typeOneHadamardDec_real_ge_of_le_half_delta`,
  `prob_typeOneHadamardDec_ge_of_le_delta`, `prob_typeOneHadamardDec_ge_of_le_half_delta`).

## Main declarations

* `Papers.arxiv_2111_01060.typeOneError`,
  `Papers.arxiv_2111_01060.sub_le_lcsLength_typeOneError`,
  `Papers.arxiv_2111_01060.insdelDist_typeOneError_le`,
  `Papers.arxiv_2111_01060.editDist_typeOneError_le`,
  `Papers.arxiv_2111_01060.insdelDist_typeOneError_real_le`.
* `Papers.arxiv_2111_01060.hadamardBitEval`, `Papers.arxiv_2111_01060.zeroPadMsg`,
  `Papers.arxiv_2111_01060.paddedHadamardEnc`,
  `Papers.arxiv_2111_01060.paddedHadamardEnc_pow_mul`.
* `Papers.arxiv_2111_01060.bitwiseLe`, `Papers.arxiv_2111_01060.IsBadHadamardQuery`,
  `Papers.arxiv_2111_01060.IsGoodHadamardQuery`,
  `Papers.arxiv_2111_01060.isBadHadamardQuery_iff_bitwiseLe`.
* `Papers.arxiv_2111_01060.hadamardBitEval_zeroPadMsg_xor_add_two_pow`,
  `Papers.arxiv_2111_01060.card_isGoodHadamardQuery_ge_pow_sub`,
  `Papers.arxiv_2111_01060.card_isGoodHadamardQuery_real_ge`,
  `Papers.arxiv_2111_01060.typeOneHadamardDec`,
  `Papers.arxiv_2111_01060.prob_typeOneHadamardDec_ge_of_le_delta`,
  `Papers.arxiv_2111_01060.prob_typeOneHadamardDec_ge_of_le_half_delta`.

## Source correspondence

* Appendix C (`\label{sec:hadamard_note}`, `hadamard_note.tex`, `arXiv:2111.01060`):
  * Lines 4–6 ($D_e(y)$ and insdel/edit distance $\le 2 e$) ↔ `typeOneError`,
    `insdelDist_typeOneError_le`, `editDist_typeOneError_le`, `insdelDist_typeOneError_real_le`.
  * Lines 80–90 ($f_{\mathbf{x}}$, $\mathbf{x}^{(t)}$, and $\mathsf{Enc}$) ↔ `hadamardBitEval`,
    `zeroPadMsg`, `paddedHadamardEnc`, `paddedHadamardEnc_pow_mul`.
  * Lines 93–95 ($\le_2$, bad/good queries) ↔ `bitwiseLe`, `IsBadHadamardQuery`,
    `IsGoodHadamardQuery`, `isBadHadamardQuery_iff_bitwiseLe`.
  * Lines 97–111 (Claim 12) ↔ `hadamardBitEval_zeroPadMsg_xor_add_two_pow`.
  * Lines 113–121 (Claim 13) ↔ `card_isGoodHadamardQuery_ge_pow_sub`,
    `card_isGoodHadamardQuery_real_ge`, `card_isGoodHadamardQuery_real_ge_sub`.
  * Lines 76–78, 91, 123–127 (Theorem 6) ↔ `typeOneHadamardDec`,
    `card_typeOneHadamardDec_eq_ge`, `card_typeOneHadamardDec_real_ge_of_le_delta`,
    `card_typeOneHadamardDec_real_ge_of_le_half_delta`,
    `prob_typeOneHadamardDec_ge_of_le_delta`, `prob_typeOneHadamardDec_ge_of_le_half_delta`.

-/

public section

namespace Papers.arxiv_2111_01060

open Finset
open scoped List

/-! ### Type 1 prefix-deletion error operator $D_e(y)$ -/

section TypeOneError

/-- Type 1 prefix-deletion error operator $D_e(y)$ on $y : \mathrm{Fin}\,m \to \mathrm{Bool}$:
deletes the first $e$ bits of $y$ and appends $e$ bits from `pad` at the end. -/
def typeOneError {m : ℕ} (y : Fin m → Bool) (e : ℕ) (pad : Fin m → Bool) : Fin m → Bool :=
  fun j ↦ if h : j.1 + e < m then y ⟨j.1 + e, h⟩ else pad j

theorem typeOneError_def {m : ℕ} (y : Fin m → Bool) (e : ℕ) (pad : Fin m → Bool) :
    typeOneError y e pad = fun j ↦ if h : j.1 + e < m then y ⟨j.1 + e, h⟩ else pad j := by rfl

@[simp, grind =]
theorem typeOneError_apply {m : ℕ} (y : Fin m → Bool) (e : ℕ) (pad : Fin m → Bool) (j : Fin m) :
    typeOneError y e pad j = if h : j.1 + e < m then y ⟨j.1 + e, h⟩ else pad j := by rfl

/-- In the uncorrupted prefix `j.1 + e < m`, `typeOneError y e pad j` equals `y ⟨j.1 + e, h⟩`. -/
theorem typeOneError_apply_of_lt {m : ℕ} (y : Fin m → Bool) (e : ℕ) (pad : Fin m → Bool)
    (j : Fin m) (h : j.1 + e < m) : typeOneError y e pad j = y ⟨j.1 + e, h⟩ := by
  simp [typeOneError_apply, h]

/-- In the appended suffix `m ≤ j.1 + e`, `typeOneError y e pad j` equals `pad j`. -/
theorem typeOneError_apply_of_le {m : ℕ} (y : Fin m → Bool) (e : ℕ) (pad : Fin m → Bool)
    (j : Fin m) (h : m ≤ j.1 + e) : typeOneError y e pad j = pad j := by
  simp [typeOneError_apply, Nat.not_lt.mpr h]

/-- With `e = 0` prefix deletions, `typeOneError y 0 pad` leaves `y` unchanged. -/
@[simp]
theorem typeOneError_zero {m : ℕ} (y : Fin m → Bool) (pad : Fin m → Bool) :
    typeOneError y 0 pad = y := by
  ext j; simp [typeOneError_apply, j.2]

private lemma ofFn_comp_orderEmbedding_sublist {α : Type*} {k m : ℕ}
    (x : Fin m → α) (f : Fin k ↪o Fin m) :
    List.ofFn (x ∘ f) <+ List.ofFn x := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨(Fin.castOrderIso (List.length_ofFn (f := x ∘ f))).toOrderEmbedding.trans
    (f.trans (Fin.castOrderIso (List.length_ofFn (f := x)).symm).toOrderEmbedding), fun i ↦ ?_⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn, List.getElem_ofFn]
  exact congrArg (fun r : Fin k ↦ x (f r)) (Fin.ext rfl)

/-- Deleting the first $e$ bits of $y$ and appending $e$ bits at the end preserves a common
subsequence of length at least $m - e$: $m - e \le \mathrm{LCS}(y, D_e(y))$. -/
theorem sub_le_lcsLength_typeOneError {m : ℕ} (y : Fin m → Bool) (e : ℕ) (pad : Fin m → Bool) :
    m - e ≤ lcsLength (List.ofFn y) (List.ofFn (typeOneError y e pad)) := by
  let f₁ : Fin (m - e) ↪o Fin m := OrderEmbedding.ofStrictMono
    (fun k : Fin (m - e) ↦ ⟨k.1 + e, by omega⟩)
    (fun _ _ h ↦ Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp h) e))
  let f₂ : Fin (m - e) ↪o Fin m := OrderEmbedding.ofStrictMono
    (fun k : Fin (m - e) ↦ ⟨k.1, by omega⟩) (fun _ _ h ↦ Fin.lt_def.mpr (Fin.lt_def.mp h))
  let w : List Bool := List.ofFn (y ∘ f₁)
  have hw_eq : w = List.ofFn (typeOneError y e pad ∘ f₂) := by
    refine List.ext_getElem (by simp [w]) fun r hr₁ _ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hr' : r < m - e := by simpa [w] using hr₁
    have hr : r + e < m := by omega
    change y (f₁ ⟨r, by simpa [w] using hr₁⟩) =
      typeOneError y e pad (f₂ ⟨r, by simpa [w] using hr₁⟩)
    rw [typeOneError_apply_of_lt _ e pad _ hr]; rfl
  have hsub₁ : w <+ List.ofFn y := ofFn_comp_orderEmbedding_sublist y f₁
  have hsub₂ : w <+ List.ofFn (typeOneError y e pad) :=
    hw_eq ▸ ofFn_comp_orderEmbedding_sublist (typeOneError y e pad) f₂
  simpa [w] using length_le_lcsLength_of_sublist hsub₁ hsub₂

/-- Every Type 1 error $D_e(y)$ has pure insertion-deletion distance at most $2 e$ from $y$. -/
theorem insdelDist_typeOneError_le {m : ℕ} (y : Fin m → Bool) (e : ℕ) (pad : Fin m → Bool) :
    insdelDist (List.ofFn y) (List.ofFn (typeOneError y e pad)) ≤ 2 * e := by
  have hid := insdelDist_add_two_mul_lcsLength
    (List.ofFn y) (List.ofFn (typeOneError y e pad))
  have hlcs := sub_le_lcsLength_typeOneError y e pad
  simp only [List.length_ofFn] at hid; omega

/-- Every Type 1 error $D_e(y)$ has Levenshtein edit distance at most $2 e$ from $y$. -/
theorem editDist_typeOneError_le {m : ℕ} (y : Fin m → Bool) (e : ℕ) (pad : Fin m → Bool) :
    editDist (List.ofFn y) (List.ofFn (typeOneError y e pad)) ≤ 2 * e :=
  (editDist_le_insdelDist _ _).trans (insdelDist_typeOneError_le y e pad)

/-- Real-valued relative insdel distance bound: if $e \le \delta m$, then
$\mathrm{ID}(y, D_e(y)) \le 2 \delta m$. -/
theorem insdelDist_typeOneError_real_le {m : ℕ} (y : Fin m → Bool) (e : ℕ) (pad : Fin m → Bool)
    {δ : ℝ} (he : (e : ℝ) ≤ δ * m) :
    (insdelDist (List.ofFn y) (List.ofFn (typeOneError y e pad)) : ℝ) ≤ 2 * δ * m := by
  have hnat : (insdelDist (List.ofFn y) (List.ofFn (typeOneError y e pad)) : ℝ) ≤
      (2 * e : ℕ) := Nat.cast_le.mpr (insdelDist_typeOneError_le y e pad)
  push_cast at hnat; linarith

end TypeOneError

/-! ### Binary Hadamard evaluation $f_{\mathbf{x}}$ and zero-padded Hadamard encoder -/

section PaddedHadamardEncoder

/-- Binary Hadamard evaluation $f_{\mathbf{x}}(a) = \bigoplus_{j=0}^{N-1} a_j x_j$, where $a_j$ is
the $j$-th bit of $a \in \mathbb{N}$. -/
def hadamardBitEval {N : ℕ} (x : Fin N → Bool) (a : ℕ) : Bool :=
  (Finset.univ.filter (fun j : Fin N ↦ a.testBit j.1 && x j)).card % 2 == 1

theorem hadamardBitEval_def {N : ℕ} (x : Fin N → Bool) (a : ℕ) :
    hadamardBitEval x a =
      ((Finset.univ.filter (fun j : Fin N ↦ a.testBit j.1 && x j)).card % 2 == 1) := by rfl

/-- At query index $a = 0$, the Hadamard evaluation $f_{\mathbf{x}}(0)$ is `false`. -/
@[simp]
theorem hadamardBitEval_zero {N : ℕ} (x : Fin N → Bool) : hadamardBitEval x 0 = false := by
  simp [hadamardBitEval_def]

private lemma bool_toNat_add_toNat (b₁ b₂ : Bool) :
    b₁.toNat + b₂.toNat = (b₁ ^^ b₂).toNat + 2 * (b₁ && b₂).toNat := by
  cases b₁ <;> cases b₂ <;> rfl

private lemma card_filter_eq_sum_toNat {ι : Type*} [Fintype ι] (P : ι → Bool) :
    (Finset.univ.filter (fun j : ι ↦ P j)).card = ∑ j : ι, (P j).toNat := by
  rw [Finset.card_filter]; exact Finset.sum_congr rfl fun j _ ↦ by cases P j <;> rfl

private lemma card_filter_add_card_filter_eq {ι : Type*} [Fintype ι] (P Q : ι → Bool) :
    (Finset.univ.filter (fun j : ι ↦ P j)).card +
      (Finset.univ.filter (fun j : ι ↦ Q j)).card =
    (Finset.univ.filter (fun j : ι ↦ P j ^^ Q j)).card +
      2 * (Finset.univ.filter (fun j : ι ↦ P j && Q j)).card := by
  rw [card_filter_eq_sum_toNat, card_filter_eq_sum_toNat, card_filter_eq_sum_toNat,
    card_filter_eq_sum_toNat, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ bool_toNat_add_toNat (P j) (Q j)

private lemma mod_two_beq_one_xor {c₁ c₂ d k : ℕ} (h : c₁ + c₂ = d + 2 * k) :
    ((c₁ % 2 == 1) ^^ (c₂ % 2 == 1)) = (d % 2 == 1) := by
  have hmod : (c₁ % 2 + c₂ % 2) % 2 = d % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one c₁ with hc₁ | hc₁ <;>
    rcases Nat.mod_two_eq_zero_or_one c₂ with hc₂ | hc₂ <;>
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;> simp_all

/-- Linearity of `hadamardBitEval` in the query index:
$f_{\mathbf{x}}(a) \oplus f_{\mathbf{x}}(b) = \bigoplus_{j=0}^{N-1} (a_j \oplus b_j) x_j$. -/
theorem hadamardBitEval_xor {N : ℕ} (x : Fin N → Bool) (a b : ℕ) :
    (hadamardBitEval x a ^^ hadamardBitEval x b) =
      ((Finset.univ.filter
        (fun j : Fin N ↦ (a.testBit j.1 ^^ b.testBit j.1) && x j)).card % 2 == 1) := by
  let P : Fin N → Bool := fun j ↦ a.testBit j.1 && x j
  let Q : Fin N → Bool := fun j ↦ b.testBit j.1 && x j
  have hPQ (j : Fin N) : (P j ^^ Q j) = ((a.testBit j.1 ^^ b.testBit j.1) && x j) := by
    dsimp only [P, Q]; cases a.testBit j.1 <;> cases b.testBit j.1 <;> cases x j <;> rfl
  have hcard := card_filter_add_card_filter_eq P Q
  simp_rw [hPQ] at hcard; exact mod_two_beq_one_xor hcard

/-- If two query indices $a, b$ differ in bit $j_0$ and every other coordinate $j \ne j_0$ either
has $a_j = b_j$ or $x_j = \mathrm{false}$, then
$f_{\mathbf{x}}(a) \oplus f_{\mathbf{x}}(b) = x_{j_0}$. -/
theorem hadamardBitEval_xor_eq_of_unique_active {N : ℕ} (x : Fin N → Bool) (a b : ℕ)
    (j₀ : Fin N) (hdiff : a.testBit j₀.1 ≠ b.testBit j₀.1)
    (hother : ∀ j : Fin N, j ≠ j₀ → a.testBit j.1 = b.testBit j.1 ∨ x j = false) :
    (hadamardBitEval x a ^^ hadamardBitEval x b) = x j₀ := by
  rw [hadamardBitEval_xor]
  have hbit₀ : (a.testBit j₀.1 ^^ b.testBit j₀.1) = true := bne_iff_ne.mpr hdiff
  cases hxj₀ : x j₀
  · have hemp : Finset.univ.filter
        (fun j : Fin N ↦ (a.testBit j.1 ^^ b.testBit j.1) && x j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _
      by_cases hj : j = j₀
      · subst hj; simp [hxj₀]
      · rcases hother j hj with heq | hfalse <;> simp [*]
    rw [hemp]; rfl
  · have hsing : Finset.univ.filter
        (fun j : Fin N ↦ (a.testBit j.1 ^^ b.testBit j.1) && x j) = {j₀} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hj ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ by simp [hbit₀, hxj₀]⟩
      rcases hother j hne with heq | hfalse <;> simp [*] at hj
    rw [hsing]; rfl

/-- Evaluating `hadamardBitEval x` at a power of two $2^k$ ($k < N$) recovers bit $x_k$. -/
theorem hadamardBitEval_two_pow {N : ℕ} (x : Fin N → Bool) (k : Fin N) :
    hadamardBitEval x (2 ^ k.1) = x k := by
  have hxor := hadamardBitEval_xor_eq_of_unique_active x (2 ^ k.1) 0 k (by simp)
    (fun j hj ↦ Or.inl (by have hne : k.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm); simp [hne]))
  simpa [hadamardBitEval_zero] using hxor

/-- The $t$-fold zero-padded message $\mathbf{x}^{(t)} \in \{0,1\}^{t n}$ associated to
$\mathbf{x} \in \{0,1\}^n$, placing $x_i$ at coordinate $t \cdot i$ and `false` elsewhere. -/
def zeroPadMsg {n : ℕ} (t : ℕ) (x : Fin n → Bool) (j : Fin (t * n)) : Bool :=
  if h : j.1 % t = 0 ∧ j.1 / t < n then x ⟨j.1 / t, h.2⟩ else false

theorem zeroPadMsg_def {n : ℕ} (t : ℕ) (x : Fin n → Bool) :
    zeroPadMsg t x =
      fun j ↦ if h : j.1 % t = 0 ∧ j.1 / t < n then x ⟨j.1 / t, h.2⟩ else false := by rfl

@[simp, grind =]
theorem zeroPadMsg_apply {n : ℕ} (t : ℕ) (x : Fin n → Bool) (j : Fin (t * n)) :
    zeroPadMsg t x j =
      if h : j.1 % t = 0 ∧ j.1 / t < n then x ⟨j.1 / t, h.2⟩ else false := by rfl

/-- At coordinate $t \cdot i$, the zero-padded message $\mathbf{x}^{(t)}$ equals $x_i$. -/
theorem zeroPadMsg_mul {n t : ℕ} (ht : 1 ≤ t) (x : Fin n → Bool) (i : Fin n) :
    zeroPadMsg t x ⟨t * i.1, Nat.mul_lt_mul_of_pos_left i.2 ht⟩ = x i := by
  simp [zeroPadMsg_apply, Nat.mul_mod_right, Nat.mul_div_right i.1 ht, i.2]

/-- At any coordinate $j$ not divisible by $t$, $\mathbf{x}^{(t)}_j = \mathrm{false}$. -/
theorem zeroPadMsg_eq_false_of_mod_ne_zero {n t : ℕ} (x : Fin n → Bool) (j : Fin (t * n))
    (h : j.1 % t ≠ 0) : zeroPadMsg t x j = false := by
  simp [zeroPadMsg_apply, h]

/-- At any strictly interior block coordinate $t \cdot i < j < t \cdot (i + 1)$,
$\mathbf{x}^{(t)}_j = \mathrm{false}$. -/
theorem zeroPadMsg_eq_false_of_gt_of_lt {n t : ℕ} (x : Fin n → Bool) (i : ℕ) (j : Fin (t * n))
    (h1 : t * i < j.1) (h2 : j.1 < t * (i + 1)) : zeroPadMsg t x j = false := by
  apply zeroPadMsg_eq_false_of_mod_ne_zero
  intro hmod
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hik : i < k := Nat.lt_of_mul_lt_mul_left (hk ▸ h1)
  have hki : k < i + 1 := Nat.lt_of_mul_lt_mul_left (hk ▸ h2)
  omega

/-- The zero-padded Hadamard encoder
$\mathsf{Enc}(\mathbf{x}) = \mathsf{Had}_{t n}(\mathbf{x}^{(t)})$ mapping a message
$\mathbf{x} \in \{0,1\}^n$ to a codeword of length $m = 2^{t n}$. -/
def paddedHadamardEnc {n : ℕ} (t : ℕ) (x : Fin n → Bool) : Fin (2 ^ (t * n)) → Bool :=
  fun a ↦ hadamardBitEval (zeroPadMsg t x) a.1

theorem paddedHadamardEnc_def {n : ℕ} (t : ℕ) (x : Fin n → Bool) :
    paddedHadamardEnc t x = fun a ↦ hadamardBitEval (zeroPadMsg t x) a.1 := by rfl

@[simp, grind =]
theorem paddedHadamardEnc_apply {n : ℕ} (t : ℕ) (x : Fin n → Bool) (a : Fin (2 ^ (t * n))) :
    paddedHadamardEnc t x a = hadamardBitEval (zeroPadMsg t x) a.1 := by rfl

/-- Evaluating $f_{\mathbf{x}^{(t)}}$ at $2^{t i}$ recovers the message bit $x_i$. -/
theorem paddedHadamardEnc_pow_mul {n t : ℕ} (ht : 1 ≤ t) (x : Fin n → Bool) (i : Fin n) :
    hadamardBitEval (zeroPadMsg t x) (2 ^ (t * i.1)) = x i :=
  (hadamardBitEval_two_pow (zeroPadMsg t x)
    ⟨t * i.1, Nat.mul_lt_mul_of_pos_left i.2 ht⟩).trans (zeroPadMsg_mul ht x i)

end PaddedHadamardEncoder

/-! ### Bitwise dominance $\le_2$ and bad/good query indices -/

section GoodAndBadQueries

/-- Bitwise dominance $a \le_2 b$ on natural numbers: every bit position set to `true` in the
binary representation of $a$ is also set to `true` in $b$. -/
def bitwiseLe (a b : ℕ) : Prop :=
  ∀ j : ℕ, a.testBit j = true → b.testBit j = true

theorem bitwiseLe_def (a b : ℕ) :
    bitwiseLe a b ↔ ∀ j : ℕ, a.testBit j = true → b.testBit j = true := by rfl

/-- Bitwise dominance implies the standard numerical order: if $a \le_2 b$, then $a \le b$. -/
theorem bitwiseLe.le {a b : ℕ} (h : bitwiseLe a b) : a ≤ b := by
  have hand : a &&& b = a := Nat.eq_of_testBit_eq fun j ↦ by
    rw [Nat.testBit_and]; cases ha : a.testBit j <;> simp [h j, ha]
  rw [← hand]; exact Nat.and_le_right

/-- A query index $a \in \mathbb{N}$ is *bad* for message coordinate $i$ (with padding factor $t$)
if all $t$ bits of $a$ in the interval $[t i, t(i + 1))$ are equal to $1$. -/
def IsBadHadamardQuery (t i a : ℕ) : Prop :=
  ∀ j ∈ Finset.Ico (t * i) (t * (i + 1)), a.testBit j = true

theorem isBadHadamardQuery_def (t i a : ℕ) :
    IsBadHadamardQuery t i a ↔
      ∀ j ∈ Finset.Ico (t * i) (t * (i + 1)), a.testBit j = true := by rfl

/-- Decidability of `IsBadHadamardQuery t i`. -/
instance instDecidablePredIsBadHadamardQuery (t i : ℕ) :
    DecidablePred (IsBadHadamardQuery t i) :=
  fun a ↦ decidable_of_iff
    ((Finset.Ico (t * i) (t * (i + 1))).filter (fun j ↦ !a.testBit j) = ∅)
    (by simp [Finset.filter_eq_empty_iff, isBadHadamardQuery_def])

/-- A query index $a \in \mathbb{N}$ is *good* for coordinate $i$ (with padding factor $t$) if it
is not bad for $i$, i.e., at least one bit of $a$ in $[t i, t(i + 1))$ is $0$. -/
def IsGoodHadamardQuery (t i a : ℕ) : Prop :=
  ¬ IsBadHadamardQuery t i a

theorem isGoodHadamardQuery_def (t i a : ℕ) :
    IsGoodHadamardQuery t i a ↔ ¬ IsBadHadamardQuery t i a := by rfl

/-- Decidability of `IsGoodHadamardQuery t i`. -/
instance instDecidablePredIsGoodHadamardQuery (t i : ℕ) :
    DecidablePred (IsGoodHadamardQuery t i) :=
  fun a ↦ decidable_of_iff (¬ IsBadHadamardQuery t i a) (by rfl)

private lemma testBit_two_pow_mul_two_pow_sub_one (t i j : ℕ) :
    (2 ^ (t * i) * (2 ^ t - 1)).testBit j = true ↔ j ∈ Finset.Ico (t * i) (t * (i + 1)) := by
  rw [mul_comm, Nat.testBit_mul_two_pow]
  simp only [Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_Ico]
  have hmul : t * (i + 1) = t * i + t := by ring
  omega

/-- Equivalence between `IsBadHadamardQuery t i a` and bitwise dominance
$2^{t i}(2^t - 1) \le_2 a$. -/
theorem isBadHadamardQuery_iff_bitwiseLe (t i a : ℕ) :
    IsBadHadamardQuery t i a ↔ bitwiseLe (2 ^ (t * i) * (2 ^ t - 1)) a := by
  simp only [isBadHadamardQuery_def, bitwiseLe_def, testBit_two_pow_mul_two_pow_sub_one]

/-- A query index $a$ is good for $i$ if and only if $2^{t i}(2^t - 1) \not\le_2 a$. -/
theorem isGoodHadamardQuery_iff_not_bitwiseLe (t i a : ℕ) :
    IsGoodHadamardQuery t i a ↔ ¬ bitwiseLe (2 ^ (t * i) * (2 ^ t - 1)) a :=
  not_congr (isBadHadamardQuery_iff_bitwiseLe t i a)

/-- Every natural number $a < 2^{t i}(2^t - 1)$ is good for $i$. -/
theorem isGoodHadamardQuery_of_lt {t i a : ℕ} (ha : a < 2 ^ (t * i) * (2 ^ t - 1)) :
    IsGoodHadamardQuery t i a := by
  rw [isGoodHadamardQuery_iff_not_bitwiseLe]
  exact fun hle ↦ Nat.not_le_of_gt ha hle.le

end GoodAndBadQueries

/-! ### Good-query XOR recovery and density lower bounds -/

section GoodQueryProperties

private lemma testBit_eq_false_iff_div_mod_two (n k : ℕ) :
    n.testBit k = false ↔ (n / 2 ^ k) % 2 = 0 := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, bne_eq_false_iff_eq]

private lemma mod_two_pow_succ_lt_of_testBit_eq_false {a k : ℕ} (h : a.testBit k = false) :
    a % 2 ^ (k + 1) < 2 ^ k := by
  have h0 : (a / 2 ^ k) % 2 = 0 := (testBit_eq_false_iff_div_mod_two a k).mp h
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
  have hdiv : a / 2 ^ k = 2 * (a / (2 ^ k * 2)) + (a % (2 ^ k * 2)) / 2 ^ k := by
    have hsplit : a = 2 ^ k * (2 * (a / (2 ^ k * 2))) + a % (2 ^ k * 2) := by
      have hdm := Nat.div_add_mod a (2 ^ k * 2); linarith
    conv_lhs => rw [hsplit, Nat.mul_add_div (Nat.two_pow_pos k)]
  have hmod_lt : a % (2 ^ k * 2) < 2 ^ k * 2 := Nat.mod_lt a (by positivity)
  have hq_lt : (a % (2 ^ k * 2)) / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by linarith)
  rw [hdiv, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hq_lt] at h0
  rw [hpow]
  by_contra hge
  have hpos := Nat.div_pos (Nat.le_of_not_lt hge) (Nat.two_pow_pos k)
  omega

private lemma add_two_pow_testBit_of_lt {a k j : ℕ} (hj : j < k) :
    (a + 2 ^ k).testBit j = a.testBit j := by
  have hmod : (a + 2 ^ k) % 2 ^ k = a % 2 ^ k := Nat.add_mod_right a (2 ^ k)
  have h1 := Nat.testBit_mod_two_pow (a + 2 ^ k) k j
  have h2 := Nat.testBit_mod_two_pow a k j
  simp only [hj, decide_true, Bool.true_and] at h1 h2
  rw [← h1, hmod, h2]

private lemma add_two_pow_testBit_self (a k : ℕ) :
    (a + 2 ^ k).testBit k = !a.testBit k := by
  have hdiv : (a + 2 ^ k) / 2 ^ k = a / 2 ^ k + 1 := Nat.add_div_right a (Nat.two_pow_pos k)
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with h | h
  · have h1 : (a / 2 ^ k + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (a / 2 ^ k + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma add_two_pow_testBit_of_testBit_eq_false {a k j₁ j : ℕ}
    (hk : k ≤ j₁) (hbit : a.testBit j₁ = false) (hj : j₁ < j) :
    (a + 2 ^ k).testBit j = a.testBit j := by
  have hmod_lt : a % 2 ^ (j₁ + 1) < 2 ^ j₁ := mod_two_pow_succ_lt_of_testBit_eq_false hbit
  have hpow_le : 2 ^ k ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by decide) hk
  have hpow_succ : 2 ^ (j₁ + 1) = 2 ^ j₁ * 2 := pow_succ 2 j₁
  have hsum_lt : a % 2 ^ (j₁ + 1) + 2 ^ k < 2 ^ (j₁ + 1) := by omega
  have hdiv_eq : (a + 2 ^ k) / 2 ^ (j₁ + 1) = a / 2 ^ (j₁ + 1) := by
    have hsplit : a + 2 ^ k =
        2 ^ (j₁ + 1) * (a / 2 ^ (j₁ + 1)) + (a % 2 ^ (j₁ + 1) + 2 ^ k) := by
      have hdm := Nat.div_add_mod a (2 ^ (j₁ + 1)); linarith
    rw [hsplit, Nat.mul_add_div (Nat.two_pow_pos (j₁ + 1)),
      Nat.div_eq_zero_iff.mpr (Or.inr hsum_lt), add_zero]
  have hj_eq : j = (j - (j₁ + 1)) + (j₁ + 1) := by omega
  rw [hj_eq, Nat.testBit_add, hdiv_eq, ← Nat.testBit_add]

/-- If query index $a \in \mathbb{N}$ is good for message coordinate $i$ (with padding factor
$t \ge 1$), then for every message $\mathbf{x} \in \{0,1\}^n$,
$f_{\mathbf{x}^{(t)}}(a) \oplus f_{\mathbf{x}^{(t)}}(a + 2^{t i}) = x_i$. -/
theorem hadamardBitEval_zeroPadMsg_xor_add_two_pow {n t : ℕ} (ht : 1 ≤ t)
    (x : Fin n → Bool) (i : Fin n) {a : ℕ} (ha : IsGoodHadamardQuery t i.1 a) :
    (hadamardBitEval (zeroPadMsg t x) a ^^
      hadamardBitEval (zeroPadMsg t x) (a + 2 ^ (t * i.1))) = x i := by
  rw [isGoodHadamardQuery_def, isBadHadamardQuery_def] at ha
  push Not at ha
  obtain ⟨j₁, hj₁_mem, hj₁_ne⟩ := ha
  rw [Finset.mem_Ico] at hj₁_mem
  have hj₁_false : a.testBit j₁ = false := Bool.eq_false_iff.mpr hj₁_ne
  let j₀ : Fin (t * n) := ⟨t * i.1, Nat.mul_lt_mul_of_pos_left i.2 ht⟩
  have hxor := hadamardBitEval_xor_eq_of_unique_active (zeroPadMsg t x) a (a + 2 ^ (t * i.1)) j₀
    (by
      change a.testBit (t * i.1) ≠ (a + 2 ^ (t * i.1)).testBit (t * i.1)
      rw [add_two_pow_testBit_self]; cases a.testBit (t * i.1) <;> decide)
    (fun j hj ↦ by
      by_cases hlt : j.1 < t * i.1
      · exact Or.inl (add_two_pow_testBit_of_lt hlt).symm
      · by_cases hgt : t * (i.1 + 1) ≤ j.1
        · exact Or.inl (add_two_pow_testBit_of_testBit_eq_false hj₁_mem.1 hj₁_false
            (lt_of_lt_of_le hj₁_mem.2 hgt)).symm
        · have hne : j.1 ≠ t * i.1 := fun h ↦ hj (Fin.ext h)
          exact Or.inr (zeroPadMsg_eq_false_of_gt_of_lt x i.1 j
            (lt_of_le_of_ne (Nat.not_lt.mp hlt) hne.symm) (Nat.not_le.mp hgt)))
  exact hxor.trans (zeroPadMsg_mul ht x i)

private lemma isGoodHadamardQuery_mul_add {t i k r : ℕ}
    (hr : r < 2 ^ (t * i) * (2 ^ t - 1)) :
    IsGoodHadamardQuery t i (k * 2 ^ (t * (i + 1)) + r) := by
  have hG_le : 2 ^ (t * i) * (2 ^ t - 1) ≤ 2 ^ (t * (i + 1)) := by
    have hpow : 2 ^ (t * (i + 1)) = 2 ^ (t * i) * 2 ^ t := by rw [← pow_add]; ring_nf
    rw [hpow]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hmod : (k * 2 ^ (t * (i + 1)) + r) % 2 ^ (t * (i + 1)) = r := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hr hG_le)]
  intro hbad
  refine isGoodHadamardQuery_of_lt hr fun j hj ↦ ?_
  have hj_lt : j < t * (i + 1) := (Finset.mem_Ico.mp hj).2
  have hbit := Nat.testBit_mod_two_pow (k * 2 ^ (t * (i + 1)) + r) (t * (i + 1)) j
  simp only [hj_lt, decide_true, Bool.true_and, hmod] at hbit
  exact hbit.trans (hbad j hj)

/-- Discrete lower bound on good query indices: for any $t \in \mathbb{N}$ and
$i : \mathrm{Fin}\,n$, the number of good queries $a \in \{0, \dots, 2^{t n} - 2^{t i} - 1\}$ is
at least $2^{t n} - 2^{t n - t}$. -/
theorem card_isGoodHadamardQuery_ge_pow_sub {n : ℕ} (t : ℕ) (i : Fin n) :
    2 ^ (t * n) - 2 ^ (t * n - t) ≤
      ((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter (IsGoodHadamardQuery t i.1)).card := by
  let B : ℕ := 2 ^ (t * (i.1 + 1))
  let G : ℕ := 2 ^ (t * i.1) * (2 ^ t - 1)
  let M : ℕ := 2 ^ (t * n - t * (i.1 + 1))
  have hti_le : t * (i.1 + 1) ≤ t * n := Nat.mul_le_mul_left t i.2
  have hB_eq : B = 2 ^ (t * i.1) * 2 ^ t := by dsimp only [B]; rw [← pow_add]; ring_nf
  have hG_add : G + 2 ^ (t * i.1) = B := by
    dsimp only [G]; rw [hB_eq]
    calc 2 ^ (t * i.1) * (2 ^ t - 1) + 2 ^ (t * i.1)
      _ = 2 ^ (t * i.1) * (2 ^ t - 1 + 1) := by ring
      _ = 2 ^ (t * i.1) * 2 ^ t := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]
  have hG_le_B : G ≤ B := hG_add ▸ Nat.le_add_right G (2 ^ (t * i.1))
  have hMB : M * B = 2 ^ (t * n) := by
    dsimp only [M, B]; rw [← pow_add, Nat.sub_add_cancel hti_le]
  have hMG : M * G = 2 ^ (t * n) - 2 ^ (t * n - t) := by
    have hM_mul : M * 2 ^ (t * i.1) = 2 ^ (t * n - t) := by
      dsimp only [M]; rw [← pow_add]; congr 1
      have : t * (i.1 + 1) = t * i.1 + t := by ring
      omega
    have ht_le : t ≤ t * n :=
      le_mul_of_one_le_right (Nat.zero_le t) (Nat.succ_le_of_lt (Nat.zero_le i.1 |>.trans_lt i.2))
    calc M * G = (M * 2 ^ (t * i.1)) * (2 ^ t - 1) := by dsimp only [G]; ring
      _ = 2 ^ (t * n - t) * 2 ^ t - 2 ^ (t * n - t) := by
        rw [hM_mul, Nat.mul_sub_left_distrib, mul_one]
      _ = 2 ^ (t * n) - 2 ^ (t * n - t) := by rw [← pow_add, Nat.sub_add_cancel ht_le]
  let f : Fin M × Fin G → ℕ := fun p ↦ p.1.1 * B + p.2.1
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ h
    have hr₁ : p₁.2.1 < B := lt_of_lt_of_le p₁.2.2 hG_le_B
    have hr₂ : p₂.2.1 < B := lt_of_lt_of_le p₂.2.2 hG_le_B
    have hd : p₁.1.1 = p₂.1.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (p₁.1.1 + 1) * B ≤ p₂.1.1 * B := Nat.mul_le_mul_right B hlt
        dsimp only [f] at h; nlinarith
      · have hle : (p₂.1.1 + 1) * B ≤ p₁.1.1 * B := Nat.mul_le_mul_right B hgt
        dsimp only [f] at h; nlinarith
    ext; · exact hd
    · dsimp only [f] at h; rw [hd] at h; omega
  have hsub : Finset.univ.image f ⊆
      (Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter (IsGoodHadamardQuery t i.1) := by
    intro a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, isGoodHadamardQuery_mul_add p.2.2⟩
    have hmul_B : (p.1.1 + 1) * B = p.1.1 * B + B := by ring
    calc p.1.1 * B + p.2.1 < p.1.1 * B + G := Nat.add_lt_add_left p.2.2 _
      _ = (p.1.1 + 1) * B - 2 ^ (t * i.1) := by omega
      _ ≤ M * B - 2 ^ (t * i.1) := Nat.sub_le_sub_right (Nat.mul_le_mul_right B p.1.2) _
      _ = 2 ^ (t * n) - 2 ^ (t * i.1) := by rw [hMB]
  have hcard_img : (Finset.univ.image f).card = 2 ^ (t * n) - 2 ^ (t * n - t) := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, hMG]
  exact hcard_img ▸ Finset.card_le_card hsub

private lemma two_pow_sub_two_pow_sub_eq_real {n t : ℕ} (hn : 1 ≤ n) :
    ((2 ^ (t * n) - 2 ^ (t * n - t) : ℕ) : ℝ) =
      (1 - (2 : ℝ) ^ (-(t : ℝ))) * (2 : ℝ) ^ (t * n) := by
  have ht_le : t ≤ t * n := le_mul_of_one_le_right (Nat.zero_le t) hn
  have hpow_le : 2 ^ (t * n - t) ≤ 2 ^ (t * n) :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hmul : (2 : ℝ) ^ (-(t : ℝ)) * (2 : ℝ) ^ (t * n) = (2 : ℝ) ^ (t * n - t) := by
    rw [← Real.rpow_natCast (2 : ℝ) (t * n), ← Real.rpow_natCast (2 : ℝ) (t * n - t),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; rw [Nat.cast_sub ht_le]; ring
  linarith

/-- Real-valued density lower bound on good query indices: for any $t \in \mathbb{N}$ and
$i : \mathrm{Fin}\,n$, among $a \in \{0, \dots, 2^{t n} - 2^{t i} - 1\}$, the number of good
queries is at least $(1 - 2^{-t})(2^{t n} - 2^{t i})$. -/
theorem card_isGoodHadamardQuery_real_ge {n : ℕ} (t : ℕ) (i : Fin n) :
    (((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter
      (IsGoodHadamardQuery t i.1)).card : ℝ) ≥
      (1 - (2 : ℝ) ^ (-(t : ℝ))) * (2 ^ (t * n) - 2 ^ (t * i.1) : ℝ) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le i.1 |>.trans_lt i.2)
  have hcard : ((2 ^ (t * n) - 2 ^ (t * n - t) : ℕ) : ℝ) ≤
      (((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter
        (IsGoodHadamardQuery t i.1)).card : ℝ) :=
    Nat.cast_le.mpr (card_isGoodHadamardQuery_ge_pow_sub t i)
  rw [two_pow_sub_two_pow_sub_eq_real hn] at hcard
  have hnonneg : 0 ≤ 1 - (2 : ℝ) ^ (-(t : ℝ)) := by
    have hle1 : (2 : ℝ) ^ (-(t : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg t))
    simpa using hle1
  have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (t * i.1) := by positivity
  nlinarith

/-- Additive real-valued lower bound on good query indices: the number of good queries in
$\{0, \dots, 2^{t n} - 2^{t i} - 1\}$ is at least $(1 - 2^{-t}) 2^{t n} - 2^{t i}$. -/
theorem card_isGoodHadamardQuery_real_ge_sub {n : ℕ} (t : ℕ) (i : Fin n) :
    (((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter
      (IsGoodHadamardQuery t i.1)).card : ℝ) ≥
      (1 - (2 : ℝ) ^ (-(t : ℝ))) * (2 : ℝ) ^ (t * n) - (2 : ℝ) ^ (t * i.1) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le i.1 |>.trans_lt i.2)
  have hcard : ((2 ^ (t * n) - 2 ^ (t * n - t) : ℕ) : ℝ) ≤
      (((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter
        (IsGoodHadamardQuery t i.1)).card : ℝ) :=
    Nat.cast_le.mpr (card_isGoodHadamardQuery_ge_pow_sub t i)
  rw [two_pow_sub_two_pow_sub_eq_real hn] at hcard
  have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (t * i.1) := by positivity
  linarith

end GoodQueryProperties

/-! ### 2-query local decoding of zero-padded Hadamard codes under Type 1 errors -/

section TypeOneHadamardDecoder

/-- The $2$-query local decoder $\mathsf{Dec}(y, i, a) = y(a) \oplus y(a + 2^{t i})$ for the
zero-padded Hadamard code against Type 1 prefix-deletion errors, given query seed $a$ with
$a + 2^{t i} < 2^{t n}$. -/
def typeOneHadamardDec {n : ℕ} (t : ℕ) (y : Fin (2 ^ (t * n)) → Bool) (i : Fin n)
    (a : ℕ) : Bool :=
  if h : a + 2 ^ (t * i.1) < 2 ^ (t * n) then
    y ⟨a, Nat.lt_of_le_of_lt (Nat.le_add_right a _) h⟩ ^^ y ⟨a + 2 ^ (t * i.1), h⟩
  else
    false

theorem typeOneHadamardDec_def {n : ℕ} (t : ℕ) (y : Fin (2 ^ (t * n)) → Bool) (i : Fin n)
    (a : ℕ) :
    typeOneHadamardDec t y i a =
      if h : a + 2 ^ (t * i.1) < 2 ^ (t * n) then
        y ⟨a, Nat.lt_of_le_of_lt (Nat.le_add_right a _) h⟩ ^^ y ⟨a + 2 ^ (t * i.1), h⟩
      else
        false := by rfl

/-- When $a + 2^{t i} < 2^{t n}$, `typeOneHadamardDec t y i a` evaluates
`y ⟨a, _⟩ ^^ y ⟨a + 2 ^ (t * i.1), h⟩`. -/
theorem typeOneHadamardDec_apply_of_lt {n : ℕ} (t : ℕ) (y : Fin (2 ^ (t * n)) → Bool)
    (i : Fin n) {a : ℕ} (h : a + 2 ^ (t * i.1) < 2 ^ (t * n)) :
    typeOneHadamardDec t y i a =
      (y ⟨a, Nat.lt_of_le_of_lt (Nat.le_add_right a _) h⟩ ^^ y ⟨a + 2 ^ (t * i.1), h⟩) := by
  simp [typeOneHadamardDec_def, h]

/-- After $e$ prefix deletions, if $a + e + 2^{t i} < 2^{t n}$ and $a + e$ is good for $i$, then
`typeOneHadamardDec` on $D_e(\mathsf{Enc}(\mathbf{x}))$ recovers $x_i$. -/
theorem typeOneHadamardDec_typeOneError_eq {n t : ℕ} (ht : 1 ≤ t) (x : Fin n → Bool)
    (e : ℕ) (pad : Fin (2 ^ (t * n)) → Bool) (i : Fin n) {a : ℕ}
    (hlt : a + e + 2 ^ (t * i.1) < 2 ^ (t * n))
    (hgood : IsGoodHadamardQuery t i.1 (a + e)) :
    typeOneHadamardDec t (typeOneError (paddedHadamardEnc t x) e pad) i a = x i := by
  have ha_lt : a + 2 ^ (t * i.1) < 2 ^ (t * n) := by omega
  have he₁ : a + e < 2 ^ (t * n) := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt
  have he₂ : a + 2 ^ (t * i.1) + e < 2 ^ (t * n) := by omega
  rw [typeOneHadamardDec_apply_of_lt t _ i ha_lt, typeOneError_apply_of_lt _ e pad _ he₁,
    typeOneError_apply_of_lt _ e pad _ he₂]
  simp only [paddedHadamardEnc_apply]
  rw [show a + 2 ^ (t * i.1) + e = a + e + 2 ^ (t * i.1) by ring]
  exact hadamardBitEval_zeroPadMsg_xor_add_two_pow ht x i hgood

/-- Each prefix deletion reduces the number of successful query indices by at most $1$: the number
of $a \in \{0, \dots, 2^{t n} - 2^{t i} - 1\}$ on which `typeOneHadamardDec` recovers $x_i$ after
$e$ prefix deletions is at least the number of good queries in
$\{0, \dots, 2^{t n} - 2^{t i} - 1\}$ minus $e$. -/
theorem card_typeOneHadamardDec_eq_ge_good_sub {n t : ℕ} (ht : 1 ≤ t) (x : Fin n → Bool)
    (e : ℕ) (pad : Fin (2 ^ (t * n)) → Bool) (i : Fin n) :
    ((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter (IsGoodHadamardQuery t i.1)).card - e ≤
      ((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter (fun a ↦
        typeOneHadamardDec t (typeOneError (paddedHadamardEnc t x) e pad) i a == x i)).card := by
  let N := 2 ^ (t * n) - 2 ^ (t * i.1)
  let G := (Finset.range N).filter (IsGoodHadamardQuery t i.1)
  let G_high := (Finset.Ico e N).filter (IsGoodHadamardQuery t i.1)
  let S := (Finset.range N).filter
    (fun a ↦ typeOneHadamardDec t (typeOneError (paddedHadamardEnc t x) e pad) i a == x i)
  have hG_sub : G ⊆ G_high ∪ Finset.range e := fun b hb ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at hb
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    exact if hbe : e ≤ b then Or.inl ⟨⟨hbe, hb.1⟩, hb.2⟩ else Or.inr (Nat.not_le.mp hbe)
  have hG_card : G.card - e ≤ G_high.card := by
    have h1 := (Finset.card_le_card hG_sub).trans (Finset.card_union_le G_high (Finset.range e))
    rw [Finset.card_range] at h1; omega
  have hshift_inj : Set.InjOn (fun b : ℕ ↦ b - e) (G_high : Set ℕ) := fun b₁ hb₁ b₂ hb₂ h ↦ by
    have h1 : e ≤ b₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb₁).1).1
    have h2 : e ≤ b₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb₂).1).1
    dsimp only at h; omega
  have hshift_sub : G_high.image (fun b ↦ b - e) ⊆ S := fun a ha ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hb_mem, hb_good⟩ := Finset.mem_filter.mp hb
    obtain ⟨hbe, hbN⟩ := Finset.mem_Ico.mp hb_mem
    have hba : b - e + e = b := Nat.sub_add_cancel hbe
    have hti_lt : 2 ^ (t * i.1) ≤ 2 ^ (t * n) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left t i.2.le)
    have hlt : b - e + e + 2 ^ (t * i.1) < 2 ^ (t * n) := by
      rw [hba]; dsimp only [N] at hbN; omega
    rw [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
    exact ⟨by omega, typeOneHadamardDec_typeOneError_eq ht x e pad i hlt (hba.symm ▸ hb_good)⟩
  exact hG_card.trans (Finset.card_image_of_injOn hshift_inj ▸ Finset.card_le_card hshift_sub)

/-- Discrete lower bound on successful query seeds: after $e$ prefix deletions, the number of
query seeds $a \in \{0, \dots, 2^{t n} - 2^{t i} - 1\}$ on which `typeOneHadamardDec` recovers
$x_i$ is at least $2^{t n} - 2^{t n - t} - e$. -/
theorem card_typeOneHadamardDec_eq_ge {n t : ℕ} (ht : 1 ≤ t) (x : Fin n → Bool)
    (e : ℕ) (pad : Fin (2 ^ (t * n)) → Bool) (i : Fin n) :
    2 ^ (t * n) - 2 ^ (t * n - t) - e ≤
      ((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter
        (fun a ↦
          typeOneHadamardDec t (typeOneError (paddedHadamardEnc t x) e pad) i a == x i)).card :=
  (Nat.sub_le_sub_right (card_isGoodHadamardQuery_ge_pow_sub t i) e).trans
    (card_typeOneHadamardDec_eq_ge_good_sub ht x e pad i)

private lemma cast_card_typeOneHadamardDec_ge {n t : ℕ} (ht : 1 ≤ t)
    (x : Fin n → Bool) (e : ℕ) (pad : Fin (2 ^ (t * n)) → Bool) (i : Fin n) :
    (1 - (2 : ℝ) ^ (-(t : ℝ))) * (2 : ℝ) ^ (t * n) - (e : ℝ) ≤
      (((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter
        (fun a ↦
          typeOneHadamardDec t (typeOneError (paddedHadamardEnc t x) e pad) i a == x i)).card :
        ℝ) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le i.1 |>.trans_lt i.2)
  have h1 := card_typeOneHadamardDec_eq_ge ht x e pad i
  have h2 : ((2 ^ (t * n) - 2 ^ (t * n - t) : ℕ) : ℝ) ≤
      (((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter
        (fun a ↦ typeOneHadamardDec t (typeOneError (paddedHadamardEnc t x) e pad) i a ==
          x i)).card + e : ℕ) := Nat.cast_le.mpr (by omega)
  push_cast at h2
  rw [two_pow_sub_two_pow_sub_eq_real hn] at h2
  linarith

/-- Successful-query count under $e \le \delta \cdot 2^{t n}$: after $e \le \delta \cdot 2^{t n}$
prefix deletions, the number of query seeds $a \in \{0, \dots, 2^{t n} - 2^{t i} - 1\}$ for which
$D_e(\mathsf{Enc}(\mathbf{x}))_a \oplus D_e(\mathsf{Enc}(\mathbf{x}))_{a + 2^{t i}} = x_i$ is at
least $(1 - \delta - 2^{-t+1}) 2^{t n}$. -/
theorem card_typeOneHadamardDec_real_ge_of_le_delta {n t : ℕ} (ht : 1 ≤ t)
    (x : Fin n → Bool) (e : ℕ) (pad : Fin (2 ^ (t * n)) → Bool) (i : Fin n)
    {δ : ℝ} (he : (e : ℝ) ≤ δ * (2 : ℝ) ^ (t * n)) :
    (((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter
      (fun a ↦
        typeOneHadamardDec t (typeOneError (paddedHadamardEnc t x) e pad) i a == x i)).card : ℝ) ≥
      (1 - δ - (2 : ℝ) ^ (-(t : ℝ) + 1)) * (2 : ℝ) ^ (t * n) := by
  have hcast := cast_card_typeOneHadamardDec_ge ht x e pad i
  have hrpow : (2 : ℝ) ^ (-(t : ℝ)) ≤ (2 : ℝ) ^ (-(t : ℝ) + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (t * n) := by positivity
  rw [ge_iff_le]; nlinarith

/-- Successful-query count under $e \le (\delta / 2) \cdot 2^{t n}$: after
$e \le (\delta / 2) \cdot 2^{t n}$ prefix deletions, the number of query seeds
$a \in \{0, \dots, 2^{t n} - 2^{t i} - 1\}$ on which `typeOneHadamardDec` recovers $x_i$ is at
least $(1 - \delta / 2 - 2^{-t})(2^{t n} - 2^{t i})$. -/
theorem card_typeOneHadamardDec_real_ge_of_le_half_delta {n t : ℕ} (ht : 1 ≤ t)
    (x : Fin n → Bool) (e : ℕ) (pad : Fin (2 ^ (t * n)) → Bool) (i : Fin n)
    {δ : ℝ} (he : (e : ℝ) ≤ (δ / 2) * (2 : ℝ) ^ (t * n)) :
    (((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter
      (fun a ↦
        typeOneHadamardDec t (typeOneError (paddedHadamardEnc t x) e pad) i a == x i)).card : ℝ) ≥
      (1 - δ / 2 - (2 : ℝ) ^ (-(t : ℝ))) * ((2 : ℝ) ^ (t * n) - (2 : ℝ) ^ (t * i.1)) := by
  have hcast := cast_card_typeOneHadamardDec_ge ht x e pad i
  have hpow_i_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (t * i.1) := by positivity
  rw [ge_iff_le]
  by_cases hcoef : 0 ≤ 1 - δ / 2 - (2 : ℝ) ^ (-(t : ℝ))
  · nlinarith
  · have hS_nonneg : (0 : ℝ) ≤ (((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter
        (fun a ↦ typeOneHadamardDec t (typeOneError (paddedHadamardEnc t x) e pad) i a ==
          x i)).card : ℝ) := Nat.cast_nonneg _
    have hle : (2 : ℝ) ^ (t * i.1) ≤ (2 : ℝ) ^ (t * n) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left t i.2.le)
    nlinarith

/-- Decoding success probability under $e \le \delta \cdot 2^{t n}$: for
$e \le \delta \cdot 2^{t n}$, the $2$-query decoder choosing
$a \in \{0, \dots, 2^{t n} - 2^{t i} - 1\}$ uniformly at random outputs $x_i$ with probability at
least $\frac{1}{2} + (\frac{1}{2} - \delta - 2^{-t+1})$. -/
theorem prob_typeOneHadamardDec_ge_of_le_delta {n t : ℕ} (ht : 1 ≤ t)
    (x : Fin n → Bool) (e : ℕ) (pad : Fin (2 ^ (t * n)) → Bool) (i : Fin n)
    {δ : ℝ} (he : (e : ℝ) ≤ δ * (2 : ℝ) ^ (t * n)) :
    (((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter
      (fun a ↦
        typeOneHadamardDec t (typeOneError (paddedHadamardEnc t x) e pad) i a == x i)).card : ℝ) /
      ((2 ^ (t * n) - 2 ^ (t * i.1) : ℕ) : ℝ) ≥
      1 / 2 + (1 / 2 - δ - (2 : ℝ) ^ (-(t : ℝ) + 1)) := by
  let S := (Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter
    (fun a ↦ typeOneHadamardDec t (typeOneError (paddedHadamardEnc t x) e pad) i a == x i)
  have hpow_lt : 2 ^ (t * i.1) < 2 ^ (t * n) :=
    Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left i.2 ht)
  have hdenom_pos : (0 : ℝ) < ((2 ^ (t * n) - 2 ^ (t * i.1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpow_lt)
  have hdenom_le : ((2 ^ (t * n) - 2 ^ (t * i.1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (t * n) := by
    rw [Nat.cast_sub hpow_lt.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (t * i.1) := by positivity
    linarith
  have hnum : (S.card : ℝ) ≥ (1 - δ - (2 : ℝ) ^ (-(t : ℝ) + 1)) * (2 : ℝ) ^ (t * n) :=
    card_typeOneHadamardDec_real_ge_of_le_delta ht x e pad i he
  change (S.card : ℝ) / _ ≥ _
  rw [ge_iff_le, le_div_iff₀ hdenom_pos]
  by_cases hcoef : 0 ≤ 1 / 2 + (1 / 2 - δ - (2 : ℝ) ^ (-(t : ℝ) + 1))
  · calc (1 / 2 + (1 / 2 - δ - (2 : ℝ) ^ (-(t : ℝ) + 1))) *
        ((2 ^ (t * n) - 2 ^ (t * i.1) : ℕ) : ℝ)
      _ ≤ (1 / 2 + (1 / 2 - δ - (2 : ℝ) ^ (-(t : ℝ) + 1))) * (2 : ℝ) ^ (t * n) :=
        mul_le_mul_of_nonneg_left hdenom_le hcoef
      _ = (1 - δ - (2 : ℝ) ^ (-(t : ℝ) + 1)) * (2 : ℝ) ^ (t * n) := by ring
      _ ≤ (S.card : ℝ) := hnum
  · have : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Decoding success probability under $e \le (\delta / 2) \cdot 2^{t n}$: for
$e \le (\delta / 2) \cdot 2^{t n}$ with $\delta \ge 0$, the $2$-query decoder choosing
$a \in \{0, \dots, 2^{t n} - 2^{t i} - 1\}$ uniformly at random outputs $x_i$ with probability at
least $\frac{1}{2} + (\frac{1}{2} - \delta - 2^{-t})$. -/
theorem prob_typeOneHadamardDec_ge_of_le_half_delta {n t : ℕ} (ht : 1 ≤ t)
    (x : Fin n → Bool) (e : ℕ) (pad : Fin (2 ^ (t * n)) → Bool) (i : Fin n)
    {δ : ℝ} (hδ : 0 ≤ δ) (he : (e : ℝ) ≤ (δ / 2) * (2 : ℝ) ^ (t * n)) :
    (((Finset.range (2 ^ (t * n) - 2 ^ (t * i.1))).filter
      (fun a ↦
        typeOneHadamardDec t (typeOneError (paddedHadamardEnc t x) e pad) i a == x i)).card : ℝ) /
      ((2 ^ (t * n) - 2 ^ (t * i.1) : ℕ) : ℝ) ≥
      1 / 2 + (1 / 2 - δ - (2 : ℝ) ^ (-(t : ℝ))) := by
  have hpow_lt : 2 ^ (t * i.1) < 2 ^ (t * n) :=
    Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left i.2 ht)
  have hdenom_pos : (0 : ℝ) < ((2 ^ (t * n) - 2 ^ (t * i.1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpow_lt)
  have hdenom_eq : ((2 ^ (t * n) - 2 ^ (t * i.1) : ℕ) : ℝ) =
      (2 : ℝ) ^ (t * n) - (2 : ℝ) ^ (t * i.1) := by
    rw [Nat.cast_sub hpow_lt.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hnum := card_typeOneHadamardDec_real_ge_of_le_half_delta ht x e pad i he
  rw [ge_iff_le, le_div_iff₀ hdenom_pos, hdenom_eq]
  rw [hdenom_eq] at hdenom_pos
  nlinarith

end TypeOneHadamardDecoder

end Papers.arxiv_2111_01060
