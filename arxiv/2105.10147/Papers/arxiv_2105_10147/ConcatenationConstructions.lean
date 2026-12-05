module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingsheng Shen, Yang Yang, Zhengchun Zhou,
   "New Construction of Z-Complementary Code Sets and Mutually Orthogonal Complementary Sequence
   Sets", arXiv:2105.10147 (v1), https://arxiv.org/abs/2105.10147. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10147.Preliminaries

/-!
# Concatenation Constructions for CCCs and MOCSSs

Formalizes Section 4 of Bingsheng Shen, Yang Yang, and Zhengchun Zhou,
*New Construction of Z-Complementary Code Sets and Mutually Orthogonal Complementary Sequence Sets*
(`arXiv:2105.10147v1`), under standard Lean axioms:

* Block-wise phase-shifted sequence operator $\phi(\mathbf{d}, \mathbf{a}, \mathbf{b})$
  (`phiSeq`) and concatenation family (`mocssConcatFamily`) producing an $(M, M N, L_1 L_2)$-MOCSS
  from two $(N, L_1)$-ESCSSs with vanishing even-shift cross-correlation and an $(M, L_2)$-CCC
  (`mocssConcatFamily_isMOCSS_of_evenOrtho`, `mocssConcatFamily_isMOCSS`), together with a general
  cross-family orthogonality lemma (`mocssConcatFamily_crossCorr_eq_zero`).
* Row-pair interleaving family (`escssInterleaveFamily`) sending an $(M, L)$-CCC with $M$ even to
  $M$ $(M / 2, 2 L)$-ESCSSs (`escssInterleaveFamily_isESCSS`) whose pairwise cross-correlations
  vanish at all even shifts (`escssInterleaveFamily_orth`).
* Recursive CCC construction (`cccFromESCSSFamily`, `cccFromESCSSFamily_isCCC`) producing an
  $(M_1 M_2 / 2, 2 L_1 L_2)$-CCC from an $(M_1, L_1)$-CCC and an $(M_2, L_2)$-CCC with $M_1, M_2$
  even, instantiated on a concrete binary $(2, 8)$-CCC (`hadamard2CCC`, `ccc2x8_isCCC`).
* Length-$(L_1 + L_2)$ MOCSS construction (`mosccHalfShiftFamily`, `mosccHalfShiftFamily_isMOCSS`,
  and complex version `mosccComplexFamily`, `mosccComplexFamily_isTypeIZCCS`), together with
  counterexamples (`mosccLiteral_q2_not_isMOCSS`, `mosccLiteral_q3_not_isMOCSS`) refuting the
  literal additive-inverse formulation `mosccLiteralFamily` over $\mathbb{Z}_q$, and a concrete
  binary $(2, 4, 11)$-MOCSS witness (`binaryMOCSS_2_4_11_isMOCSS`).

## Main declarations

* `Papers.arxiv_2105_10147.phiSeq`, `Papers.arxiv_2105_10147.mocssConcatFamily`,
  `Papers.arxiv_2105_10147.mocssConcatFamily_crossCorr_eq_zero`,
  `Papers.arxiv_2105_10147.mocssConcatFamily_isMOCSS_of_evenOrtho`,
  `Papers.arxiv_2105_10147.mocssConcatFamily_isMOCSS`
* `Papers.arxiv_2105_10147.escssInterleaveFamily`,
  `Papers.arxiv_2105_10147.seqCrossCorr_interleaveSeq_two_mul`,
  `Papers.arxiv_2105_10147.setCrossCorr_escssInterleaveFamily_two_mul`,
  `Papers.arxiv_2105_10147.escssInterleaveFamily_orth`,
  `Papers.arxiv_2105_10147.escssInterleaveFamily_isESCSS`
* `Papers.arxiv_2105_10147.cccFromESCSSFamily`,
  `Papers.arxiv_2105_10147.cccFromESCSSFamily_isCCC`,
  `Papers.arxiv_2105_10147.hadamard2CCC`, `Papers.arxiv_2105_10147.hadamard2CCC_isCCC`,
  `Papers.arxiv_2105_10147.ccc2x8_isCCC`
* `Papers.arxiv_2105_10147.mosccLiteralFamily`,
  `Papers.arxiv_2105_10147.mosccLiteral_q2_not_isMOCSS`,
  `Papers.arxiv_2105_10147.mosccLiteral_q3_not_isMOCSS`,
  `Papers.arxiv_2105_10147.mosccHalfShiftFamily`,
  `Papers.arxiv_2105_10147.mosccHalfShiftFamily_isMOCSS`,
  `Papers.arxiv_2105_10147.mosccComplexFamily`,
  `Papers.arxiv_2105_10147.mosccComplexFamily_isTypeIZCCS`,
  `Papers.arxiv_2105_10147.binaryCCC2x1`, `Papers.arxiv_2105_10147.binaryCCC2x1_isCCC`,
  `Papers.arxiv_2105_10147.binaryCCC2x10`, `Papers.arxiv_2105_10147.binaryCCC2x10_isCCC`,
  `Papers.arxiv_2105_10147.binaryMOCSS_2_4_11_isMOCSS`

## Source correspondence

* Section 4 (`Lemma 4`, `Remark 3`):
  `phiSeq`, `mocssConcatFamily`, `mocssConcatFamily_crossCorr_eq_zero`,
  `mocssConcatFamily_isMOCSS_of_evenOrtho`, `mocssConcatFamily_isMOCSS`.
* Section 4 (`Theorem 3`, `Remark 4`):
  `escssInterleaveFamily`, `seqCrossCorr_interleaveSeq_two_mul`,
  `setCrossCorr_escssInterleaveFamily_two_mul`, `escssInterleaveFamily_orth`,
  `escssInterleaveFamily_isESCSS`.
* Section 4 (`Theorem 4`):
  `cccFromESCSSFamily`, `cccFromESCSSFamily_isCCC`, `hadamard2CCC`, `hadamard2CCC_isCCC`,
  `ccc2x8_isCCC`.
* Section 4 (`Theorem 5`, `Remark 5`):
  `mosccLiteralFamily`, `mosccLiteral_q2_not_isMOCSS`, `mosccLiteral_q3_not_isMOCSS`,
  `mosccHalfShiftFamily`, `mosccHalfShiftFamily_isMOCSS`, `mosccComplexFamily`,
  `mosccComplexFamily_isTypeIZCCS`, `binaryCCC2x1`, `binaryCCC2x1_isCCC`, `binaryCCC2x10`,
  `binaryCCC2x10_isCCC`, `binaryMOCSS_2_4_11_isMOCSS`.
-/

@[expose] public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2105_10147

/-! ### Block-Wise Phase-Shifted Sequence Concatenation -/

section MOCSSConcatenation

private def divModEquiv (A B : ℕ) (hB : 0 < B) : Fin (A * B) ≃ Fin A × Fin B where
  toFun x :=
    (⟨x.val / B, (Nat.div_lt_iff_lt_mul hB).mpr x.isLt⟩,
     ⟨x.val % B, Nat.mod_lt x.val hB⟩)
  invFun ab :=
    ⟨ab.1.val * B + ab.2.val, by
      have ha : ab.1.val + 1 ≤ A := ab.1.isLt
      have hb : ab.2.val < B := ab.2.isLt
      nlinarith⟩
  left_inv x := Fin.ext (Nat.div_add_mod' x.val B)
  right_inv ab := by
    ext
    · simp only
      rw [mul_comm ab.1.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt ab.2.isLt, add_zero]
    · simp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ab.2.isLt]

/-- Block-wise phase-shifted sequence $\phi(\mathbf{d}, \mathbf{a}, \mathbf{b}) =
(\mathbf{a} \oplus d_0) \mid (\mathbf{b} \oplus d_1) \mid (\mathbf{a} \oplus d_2) \mid \cdots$
of length $L_1 L_2$ over $\mathbb{Z}_q$. -/
def phiSeq {q L₁ L₂ : ℕ} (d : Fin L₁ → ZMod q) (a b : Fin L₂ → ZMod q) :
    Fin (L₁ * L₂) → ZMod q :=
  fun idx ↦
    if hL₂ : 0 < L₂ then
      let u : Fin L₁ := ⟨idx.val / L₂, (Nat.div_lt_iff_lt_mul hL₂).mpr idx.isLt⟩
      let w : Fin L₂ := ⟨idx.val % L₂, Nat.mod_lt idx.val hL₂⟩
      (if u.val % 2 = 0 then a w else b w) + d u
    else
      Fin.elim0 (⟨0, (hL₂ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt))).elim⟩ : Fin 0)

/-- Definitional formula for `phiSeq`. -/
theorem phiSeq_def {q L₁ L₂ : ℕ} (d : Fin L₁ → ZMod q) (a b : Fin L₂ → ZMod q) :
    phiSeq d a b =
      fun idx ↦
        if hL₂ : 0 < L₂ then
          let u : Fin L₁ := ⟨idx.val / L₂, (Nat.div_lt_iff_lt_mul hL₂).mpr idx.isLt⟩
          let w : Fin L₂ := ⟨idx.val % L₂, Nat.mod_lt idx.val hL₂⟩
          (if u.val % 2 = 0 then a w else b w) + d u
        else
          Fin.elim0
            (⟨0, (hL₂ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt))).elim⟩ : Fin 0) :=
  rfl

/-- Evaluation of `phiSeq` at index `idx : Fin (L₁ * L₂)`. -/
@[simp, grind =]
theorem phiSeq_apply {q L₁ L₂ : ℕ} (d : Fin L₁ → ZMod q) (a b : Fin L₂ → ZMod q)
    (idx : Fin (L₁ * L₂)) :
    phiSeq d a b idx =
      (if (idx.val / L₂) % 2 = 0 then
         a ⟨idx.val % L₂,
           Nat.mod_lt idx.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt))⟩
       else
         b ⟨idx.val % L₂,
           Nat.mod_lt idx.val (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt))⟩) +
        d ⟨idx.val / L₂,
          (Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt))).mpr
            idx.isLt⟩ := by
  have hL₂ : 0 < L₂ := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt)
  rw [phiSeq_def]
  exact dite_eq_left hL₂

private lemma phiSeq_mul_add {q L₁ L₂ : ℕ} (d : Fin L₁ → ZMod q) (a b : Fin L₂ → ZMod q)
    (u : Fin L₁) (w : Fin L₂) (hlt : u.val * L₂ + w.val < L₁ * L₂) :
    phiSeq d a b ⟨u.val * L₂ + w.val, hlt⟩ =
      (if u.val % 2 = 0 then a w else b w) + d u := by
  have hL₂ : 0 < L₂ := Nat.zero_lt_of_lt w.isLt
  rw [phiSeq_apply]
  have hdiv : (u.val * L₂ + w.val) / L₂ = u.val := by
    rw [mul_comm u.val L₂, Nat.mul_add_div hL₂, Nat.div_eq_of_lt w.isLt, add_zero]
  have hmod : (u.val * L₂ + w.val) % L₂ = w.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt w.isLt]
  have huEq : (⟨(u.val * L₂ + w.val) / L₂,
      (Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hlt))).mpr hlt⟩ :
      Fin L₁) = u := Fin.ext hdiv
  have hwEq : (⟨(u.val * L₂ + w.val) % L₂,
      Nat.mod_lt (u.val * L₂ + w.val) (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hlt))⟩ :
      Fin L₂) = w := Fin.ext hmod
  rw [huEq, hwEq]
  exact congrArg (fun x ↦ (if x % 2 = 0 then a w else b w) + d u) hdiv

private def pairSelect {M : ℕ} (p : ℕ) (a b : Fin M) : Fin M :=
  if p % 2 = 0 then a else b

private def blockFirst {M : ℕ} (heven : 2 ∣ M) (k : Fin M) : Fin M :=
  if hk : k.val < M / 2 then ⟨2 * k.val, by omega⟩
  else ⟨2 * k.val - M, by have := Nat.mul_div_cancel' heven; omega⟩

private def blockSecond {M : ℕ} (heven : 2 ∣ M) (k : Fin M) : Fin M :=
  if hk : k.val < M / 2 then ⟨2 * k.val + 1, by omega⟩
  else ⟨2 * k.val - M + 1, by have := Nat.mul_div_cancel' heven; omega⟩

private lemma blockFirst_val {M : ℕ} (heven : 2 ∣ M) (k : Fin M) :
    (blockFirst heven k).val = 2 * (k.val % (M / 2)) := by
  have hM2 : 2 * (M / 2) = M := Nat.mul_div_cancel' heven
  have hkM : k.val < M := k.isLt
  dsimp only [blockFirst]
  split_ifs with hk
  · rw [Nat.mod_eq_of_lt hk]
  · have hmod : k.val % (M / 2) = k.val - M / 2 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; dsimp only; omega

private lemma blockSecond_val {M : ℕ} (heven : 2 ∣ M) (k : Fin M) :
    (blockSecond heven k).val = 2 * (k.val % (M / 2)) + 1 := by
  have hM2 : 2 * (M / 2) = M := Nat.mul_div_cancel' heven
  have hkM : k.val < M := k.isLt
  dsimp only [blockSecond]
  split_ifs with hk
  · rw [Nat.mod_eq_of_lt hk]
  · have hmod : k.val % (M / 2) = k.val - M / 2 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; dsimp only; omega

private lemma pairSelect_block_eq_iff {M : ℕ} (heven : 2 ∣ M) (p₁ p₂ : ℕ) (k₁ k₂ : Fin M) :
    pairSelect p₁ (blockFirst heven k₁) (blockSecond heven k₁) =
        pairSelect p₂ (blockFirst heven k₂) (blockSecond heven k₂) ↔
      p₁ % 2 = p₂ % 2 ∧ k₁.val % (M / 2) = k₂.val % (M / 2) := by
  rw [Fin.ext_iff]
  dsimp only [pairSelect]
  split_ifs with h1 h2 h2 <;>
    simp only [blockFirst_val heven, blockSecond_val heven] <;>
    omega

private lemma add_mod_two_eq_iff_even (u s : ℕ) : (u + s) % 2 = u % 2 ↔ Even s := by
  rcases Nat.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp only [Nat.even_add, iff_true]
    omega
  · have hnot : ¬ Even (2 * m + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨m, rfl⟩
    simp only [hnot, iff_false]
    omega

/-- Concatenation family of $M$ matrices of size $(M N) \times (L_1 L_2)$ over $\mathbb{Z}_q$
built from two $N \times L_1$ matrices $\mathbf{P}, \mathbf{Q}$ and an $M$-tuple $\mathcal{C}$ of
$M \times L_2$ matrices ($M$ even). -/
def mocssConcatFamily (q M N L₁ L₂ : ℕ) (heven : 2 ∣ M)
    (P Q : Matrix (Fin N) (Fin L₁) (ZMod q))
    (C : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)) :
    Fin M → Matrix (Fin (M * N)) (Fin (L₁ * L₂)) (ZMod q) :=
  fun k ↦
    if hM : 0 < M then
      Matrix.of fun r idx ↦
        let t : Fin N :=
          ⟨r.val / M, (Nat.div_lt_iff_lt_mul hM).mpr (Nat.mul_comm M N ▸ r.isLt)⟩
        let j : Fin M := ⟨r.val % M, Nat.mod_lt r.val hM⟩
        if hk : k.val < M / 2 then
          phiSeq (P t)
            (C ⟨2 * k.val, by omega⟩ j)
            (C ⟨2 * k.val + 1, by omega⟩ j) idx
        else
          phiSeq (Q t)
            (C ⟨2 * k.val - M, by have := Nat.mul_div_cancel' heven; omega⟩ j)
            (C ⟨2 * k.val - M + 1, by have := Nat.mul_div_cancel' heven; omega⟩ j) idx
    else
      Fin.elim0 (⟨0, (hM (Nat.zero_lt_of_lt k.isLt)).elim⟩ : Fin 0)

/-- Definitional formula for `mocssConcatFamily`. -/
theorem mocssConcatFamily_def (q M N L₁ L₂ : ℕ) (heven : 2 ∣ M)
    (P Q : Matrix (Fin N) (Fin L₁) (ZMod q))
    (C : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)) :
    mocssConcatFamily q M N L₁ L₂ heven P Q C =
      fun k ↦
        if hM : 0 < M then
          Matrix.of fun r idx ↦
            let t : Fin N :=
              ⟨r.val / M, (Nat.div_lt_iff_lt_mul hM).mpr (Nat.mul_comm M N ▸ r.isLt)⟩
            let j : Fin M := ⟨r.val % M, Nat.mod_lt r.val hM⟩
            if hk : k.val < M / 2 then
              phiSeq (P t)
                (C ⟨2 * k.val, by omega⟩ j)
                (C ⟨2 * k.val + 1, by omega⟩ j) idx
            else
              phiSeq (Q t)
                (C ⟨2 * k.val - M, by have := Nat.mul_div_cancel' heven; omega⟩ j)
                (C ⟨2 * k.val - M + 1, by have := Nat.mul_div_cancel' heven; omega⟩ j) idx
        else
          Fin.elim0 (⟨0, (hM (Nat.zero_lt_of_lt k.isLt)).elim⟩ : Fin 0) :=
  rfl

/-- Row evaluation of `mocssConcatFamily`. -/
@[simp, grind =]
theorem mocssConcatFamily_apply (q M N L₁ L₂ : ℕ) (heven : 2 ∣ M)
    (P Q : Matrix (Fin N) (Fin L₁) (ZMod q))
    (C : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q))
    (k : Fin M) (r : Fin (M * N)) :
    mocssConcatFamily q M N L₁ L₂ heven P Q C k r =
      let t : Fin N :=
        ⟨r.val / M,
          (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt k.isLt)).mpr (Nat.mul_comm M N ▸ r.isLt)⟩
      let j : Fin M := ⟨r.val % M, Nat.mod_lt r.val (Nat.zero_lt_of_lt k.isLt)⟩
      if hk : k.val < M / 2 then
        phiSeq (P t)
          (C ⟨2 * k.val, by omega⟩ j)
          (C ⟨2 * k.val + 1, by omega⟩ j)
      else
        phiSeq (Q t)
          (C ⟨2 * k.val - M, by have := Nat.mul_div_cancel' heven; omega⟩ j)
          (C ⟨2 * k.val - M + 1, by have := Nat.mul_div_cancel' heven; omega⟩ j) := by
  have hM : 0 < M := Nat.zero_lt_of_lt k.isLt
  rw [mocssConcatFamily_def]
  dsimp only
  rw [dite_eq_left hM]
  ext idx
  simp only [Matrix.of_apply]
  split_ifs <;> rfl

private lemma mocssConcatFamily_row (q M N L₁ L₂ : ℕ) (heven : 2 ∣ M)
    (P Q : Matrix (Fin N) (Fin L₁) (ZMod q)) (C : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q))
    (k : Fin M) (t : Fin N) (j : Fin M) (hr : t.val * M + j.val < M * N) :
    mocssConcatFamily q M N L₁ L₂ heven P Q C k ⟨t.val * M + j.val, hr⟩ =
      phiSeq (if k.val < M / 2 then P t else Q t)
        (C (blockFirst heven k) j) (C (blockSecond heven k) j) := by
  have hM : 0 < M := Nat.zero_lt_of_lt j.isLt
  rw [mocssConcatFamily_apply]; dsimp only
  have ht : (⟨(t.val * M + j.val) / M,
      (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt k.isLt)).mpr (Nat.mul_comm M N ▸ hr)⟩ :
      Fin N) = t := Fin.ext (by
    dsimp only; rw [mul_comm t.val M, Nat.mul_add_div hM, Nat.div_eq_of_lt j.isLt, add_zero])
  have hj : (⟨(t.val * M + j.val) % M,
      Nat.mod_lt (t.val * M + j.val) (Nat.zero_lt_of_lt k.isLt)⟩ : Fin M) = j := Fin.ext (by
    dsimp only; rw [mul_comm t.val M, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt])
  rw [ht, hj]
  by_cases hk : k.val < M / 2 <;> simp [hk, blockFirst, blockSecond]

private lemma sum_seqCrossCorr_wrap_tail (q : ℕ) (hq : 0 < q) {L₂ : ℕ}
    (a b : Fin L₂ → ZMod q) {δ : ℕ} (hδ : δ < L₂) :
    (∑ w₁ : Fin L₂,
      if _ : ¬ (w₁.val + δ < L₂) then
        InformationTheory.rootOfUnity q hq
          (a w₁ - b ⟨w₁.val + δ - L₂, by have := w₁.isLt; omega⟩)
      else 0) =
      seqCrossCorr q hq a b ((δ : ℤ) - (L₂ : ℤ)) := by
  rw [seqCrossCorr_eq_ite, ite_eq_right (by omega)]
  have habs : ((δ : ℤ) - (L₂ : ℤ)).natAbs = L₂ - δ := by omega
  simp_rw [habs]
  have hnot : ∀ w₁ : Fin L₂, (if h : ¬ (w₁.val + δ < L₂) then
      InformationTheory.rootOfUnity q hq (a w₁ - b ⟨w₁.val + δ - L₂, by have := w₁.isLt; omega⟩)
      else 0) ≠ 0 → ¬ (w₁.val + δ < L₂) := fun w₁ hne hc ↦ hne (dite_eq_right (not_not.mpr hc))
  refine Finset.sum_bij_ne_zero
    (fun w₁ _ hne ↦ ⟨w₁.val + δ - L₂, by have := w₁.isLt; have := hnot w₁ hne; omega⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun w₁ _ hne₁ w₂ _ hne₂ heq ↦ Fin.ext (by
      have := hnot w₁ hne₁; have := hnot w₂ hne₂
      have hv := congrArg Fin.val heq; dsimp only at hv; omega))
    (fun w₂ _ hne ↦ by
      have hw₂ := w₂.isLt
      have hlt : w₂.val + (L₂ - δ) < L₂ := by by_contra hc; exact hne (dite_eq_right hc)
      refine ⟨⟨w₂.val + (L₂ - δ), hlt⟩, Finset.mem_univ _, ?_, ?_⟩
      · rw [dite_eq_left (by dsimp only; omega)]
        exact norm_ne_zero_iff.mp (by rw [InformationTheory.norm_rootOfUnity]; exact one_ne_zero)
      · ext; dsimp only; omega)
    (fun w₁ _ hne ↦ by
      have hge := hnot w₁ hne
      rw [dite_eq_left hge, dite_eq_left (by dsimp only; have := w₁.isLt; omega),
        show (⟨(⟨w₁.val + δ - L₂, _⟩ : Fin L₂).val + (L₂ - δ), _⟩ : Fin L₂) = w₁ from
          Fin.ext (by dsimp only; omega)])

private lemma phiSeq_pair_term (q : ℕ) (hq : 0 < q) {L₁ L₂ : ℕ}
    (d₁ d₂ : Fin L₁ → ZMod q) (a₁ b₁ a₂ b₂ : Fin L₂ → ZMod q)
    (s δ : ℕ) (hδ : δ < L₂) (u₁ : Fin L₁) (w₁ : Fin L₂)
    (hidx₁ : u₁.val * L₂ + w₁.val < L₁ * L₂) :
    (if h : (u₁.val * L₂ + w₁.val) + (s * L₂ + δ) < L₁ * L₂ then
      InformationTheory.rootOfUnity q hq
        (phiSeq d₁ a₁ b₁ ⟨u₁.val * L₂ + w₁.val, hidx₁⟩ -
         phiSeq d₂ a₂ b₂ ⟨(u₁.val * L₂ + w₁.val) + (s * L₂ + δ), h⟩)
    else 0) =
    (if hu : u₁.val + s < L₁ then
      if hw : w₁.val + δ < L₂ then
        InformationTheory.rootOfUnity q hq (d₁ u₁ - d₂ ⟨u₁.val + s, hu⟩) *
          InformationTheory.rootOfUnity q hq
            ((if u₁.val % 2 = 0 then a₁ w₁ else b₁ w₁) -
             (if (u₁.val + s) % 2 = 0 then a₂ ⟨w₁.val + δ, hw⟩ else b₂ ⟨w₁.val + δ, hw⟩))
      else 0
    else 0) +
    (if hu : u₁.val + s + 1 < L₁ then
      if hw : ¬ (w₁.val + δ < L₂) then
        InformationTheory.rootOfUnity q hq (d₁ u₁ - d₂ ⟨u₁.val + s + 1, hu⟩) *
          InformationTheory.rootOfUnity q hq
            ((if u₁.val % 2 = 0 then a₁ w₁ else b₁ w₁) -
             (if (u₁.val + s + 1) % 2 = 0 then
               a₂ ⟨w₁.val + δ - L₂, by have := w₁.isLt; omega⟩
              else b₂ ⟨w₁.val + δ - L₂, by have := w₁.isLt; omega⟩))
      else 0
    else 0) := by
  have hu₁ := u₁.isLt; have hw₁ := w₁.isLt
  have hval : (u₁.val * L₂ + w₁.val) + (s * L₂ + δ) = (u₁.val + s) * L₂ + (w₁.val + δ) := by ring
  by_cases hw : w₁.val + δ < L₂
  · have hiff : (u₁.val * L₂ + w₁.val) + (s * L₂ + δ) < L₁ * L₂ ↔ u₁.val + s < L₁ := by
      rw [hval]
      refine ⟨fun h ↦ by
        by_contra hge
        have := Nat.mul_le_mul_right L₂ (show L₁ ≤ u₁.val + s by omega)
        omega, fun hu ↦ by have := Nat.mul_le_mul_right L₂ hu; nlinarith⟩
    have hB0 : (if hu : u₁.val + s + 1 < L₁ then
        if hw' : ¬ (w₁.val + δ < L₂) then
          InformationTheory.rootOfUnity q hq (d₁ u₁ - d₂ ⟨u₁.val + s + 1, hu⟩) *
            InformationTheory.rootOfUnity q hq
              ((if u₁.val % 2 = 0 then a₁ w₁ else b₁ w₁) -
               (if (u₁.val + s + 1) % 2 = 0 then
                 a₂ ⟨w₁.val + δ - L₂, by have := w₁.isLt; omega⟩
                else b₂ ⟨w₁.val + δ - L₂, by have := w₁.isLt; omega⟩))
        else 0 else 0) = 0 := by
      by_cases hu' : u₁.val + s + 1 < L₁
      · rw [dite_eq_left hu', dite_eq_right (not_not.mpr hw)]
      · rw [dite_eq_right hu']
    rw [hB0, add_zero]
    by_cases hu : u₁.val + s < L₁
    · have htot := hiff.mpr hu
      rw [dite_eq_left htot, dite_eq_left hu, dite_eq_left hw]
      have hidx2 : (⟨(u₁.val * L₂ + w₁.val) + (s * L₂ + δ), htot⟩ : Fin (L₁ * L₂)) =
          ⟨(⟨u₁.val + s, hu⟩ : Fin L₁).val * L₂ + (⟨w₁.val + δ, hw⟩ : Fin L₂).val, by nlinarith⟩ :=
        Fin.ext hval
      rw [hidx2, phiSeq_mul_add, phiSeq_mul_add, ← InformationTheory.rootOfUnity_add hq]
      congr 1; ring
    · rw [dite_eq_right (mt hiff.mp hu), dite_eq_right hu]
  · have hvalB : (u₁.val * L₂ + w₁.val) + (s * L₂ + δ) =
        (u₁.val + s + 1) * L₂ + (w₁.val + δ - L₂) := by
      rw [hval]; zify [show L₂ ≤ w₁.val + δ by omega]; ring
    have hiff : (u₁.val * L₂ + w₁.val) + (s * L₂ + δ) < L₁ * L₂ ↔ u₁.val + s + 1 < L₁ := by
      rw [hvalB]
      refine ⟨fun h ↦ by
        by_contra hge
        have := Nat.mul_le_mul_right L₂ (show L₁ ≤ u₁.val + s + 1 by omega)
        omega, fun hu ↦ by
        have hle : (u₁.val + s + 1) * L₂ + L₂ ≤ L₁ * L₂ := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right L₂ hu
        omega⟩
    have hA0 : (if hu : u₁.val + s < L₁ then
        if hw' : w₁.val + δ < L₂ then
          InformationTheory.rootOfUnity q hq (d₁ u₁ - d₂ ⟨u₁.val + s, hu⟩) *
            InformationTheory.rootOfUnity q hq
              ((if u₁.val % 2 = 0 then a₁ w₁ else b₁ w₁) -
               (if (u₁.val + s) % 2 = 0 then a₂ ⟨w₁.val + δ, hw'⟩ else b₂ ⟨w₁.val + δ, hw'⟩))
        else 0 else 0) = 0 := by
      by_cases hu' : u₁.val + s < L₁
      · rw [dite_eq_left hu', dite_eq_right hw]
      · rw [dite_eq_right hu']
    rw [hA0, zero_add]
    by_cases hu : u₁.val + s + 1 < L₁
    · have htot := hiff.mpr hu
      rw [dite_eq_left htot, dite_eq_left hu, dite_eq_left hw]
      have hidx2 : (⟨(u₁.val * L₂ + w₁.val) + (s * L₂ + δ), htot⟩ : Fin (L₁ * L₂)) =
          ⟨(⟨u₁.val + s + 1, hu⟩ : Fin L₁).val * L₂ + (⟨w₁.val + δ - L₂, by omega⟩ : Fin L₂).val,
            by dsimp only; omega⟩ := Fin.ext hvalB
      rw [hidx2, phiSeq_mul_add, phiSeq_mul_add, ← InformationTheory.rootOfUnity_add hq]
      congr 1; ring
    · rw [dite_eq_right (mt hiff.mp hu), dite_eq_right hu]

private lemma sum_j_pairSelect (q : ℕ) (hq : 0 < q) {M N L₁ L₂ : ℕ}
    (D₁ D₂ : Matrix (Fin N) (Fin L₁) (ZMod q))
    {C : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)} (hC : IsCCC q hq M L₂ C)
    (c₁₀ c₁₁ c₂₀ c₂₁ : Fin M) (s : ℕ) (σ : ℤ) (Pcond : Fin L₁ → Prop)
    [DecidablePred Pcond]
    (hiff : ∀ u₁ : Fin L₁,
      (pairSelect u₁.val c₁₀ c₁₁ = pairSelect (u₁.val + s) c₂₀ c₂₁ ∧ σ = 0) ↔ Pcond u₁) :
    (∑ t : Fin N, ∑ j : Fin M, ∑ u₁ : Fin L₁,
      if hu : u₁.val + s < L₁ then
        InformationTheory.rootOfUnity q hq (D₁ t u₁ - D₂ t ⟨u₁.val + s, hu⟩) *
          seqCrossCorr q hq
            (C (pairSelect u₁.val c₁₀ c₁₁) j)
            (C (pairSelect (u₁.val + s) c₂₀ c₂₁) j) σ
      else 0) =
    ∑ t : Fin N, ∑ u₁ : Fin L₁,
      if hu : u₁.val + s < L₁ then
        InformationTheory.rootOfUnity q hq (D₁ t u₁ - D₂ t ⟨u₁.val + s, hu⟩) *
          (if Pcond u₁ then (M : ℂ) * (L₂ : ℂ) else 0)
      else 0 := by
  have hCCC := (isCCC_iff_forall q hq M L₂ C).mp hC
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  by_cases hu : u₁.val + s < L₁
  · simp_rw [dite_eq_left hu, ← Finset.mul_sum, ← setCrossCorr_eq_sum_rows]
    rw [hCCC]
    congr 1
    by_cases h : Pcond u₁
    · rw [ite_eq_left ((hiff u₁).mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt (hiff u₁).mp h), ite_eq_right h]
  · simp_rw [dite_eq_right hu]
    exact Finset.sum_const_zero

private lemma sum_prod_rootOfUnity_phiSeq (q : ℕ) (hq : 0 < q) {L₁ L₂ : ℕ} (hL₂ : 0 < L₂)
    (x₁ x₂ : Fin L₁ → ZMod q) (a₁ b₁ a₂ b₂ : Fin L₂ → ZMod q) (τNat s δ : ℕ)
    (hδ : δ < L₂) (hτ : τNat = s * L₂ + δ) :
    (∑ x : Fin L₁, ∑ y : Fin L₂,
      if h : ((divModEquiv L₁ L₂ hL₂).symm (x, y)).val + τNat < L₁ * L₂ then
        InformationTheory.rootOfUnity q hq
          (phiSeq x₁ a₁ b₁ ((divModEquiv L₁ L₂ hL₂).symm (x, y)) -
           phiSeq x₂ a₂ b₂ ⟨((divModEquiv L₁ L₂ hL₂).symm (x, y)).val + τNat, h⟩)
      else 0) =
    ∑ u₁ : Fin L₁, ∑ w₁ : Fin L₂,
      ((if hu : u₁.val + s < L₁ then
        if hw : w₁.val + δ < L₂ then
          InformationTheory.rootOfUnity q hq (x₁ u₁ - x₂ ⟨u₁.val + s, hu⟩) *
            InformationTheory.rootOfUnity q hq
              ((if u₁.val % 2 = 0 then a₁ w₁ else b₁ w₁) -
               (if (u₁.val + s) % 2 = 0 then a₂ ⟨w₁.val + δ, hw⟩ else b₂ ⟨w₁.val + δ, hw⟩))
        else 0
      else 0) +
      (if hu : u₁.val + s + 1 < L₁ then
        if hw : ¬ (w₁.val + δ < L₂) then
          InformationTheory.rootOfUnity q hq (x₁ u₁ - x₂ ⟨u₁.val + s + 1, hu⟩) *
            InformationTheory.rootOfUnity q hq
              ((if u₁.val % 2 = 0 then a₁ w₁ else b₁ w₁) -
               (if (u₁.val + s + 1) % 2 = 0 then
                 a₂ ⟨w₁.val + δ - L₂, by have := w₁.isLt; omega⟩
                else b₂ ⟨w₁.val + δ - L₂, by have := w₁.isLt; omega⟩))
        else 0
      else 0)) := by
  subst hτ
  exact Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun w₁ _ ↦
    phiSeq_pair_term q hq x₁ x₂ a₁ b₁ a₂ b₂ s δ hδ u₁ w₁ _

private lemma setCrossCorr_mocssConcatFamily_of_nonneg (q : ℕ) (hq : 0 < q)
    {M N L₁ L₂ : ℕ} (heven : 2 ∣ M) (hM : 0 < M) (hL₂ : 0 < L₂)
    (P₁ Q₁ P₂ Q₂ : Matrix (Fin N) (Fin L₁) (ZMod q))
    {C : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)} (hC : IsCCC q hq M L₂ C)
    (k₁ k₂ : Fin M) {τ : ℤ} (hτ0 : 0 ≤ τ) :
    setCrossCorr q hq
        (mocssConcatFamily q M N L₁ L₂ heven P₁ Q₁ C k₁)
        (mocssConcatFamily q M N L₁ L₂ heven P₂ Q₂ C k₂) τ =
      if τ.toNat % L₂ = 0 ∧ Even (τ.toNat / L₂) ∧
          k₁.val % (M / 2) = k₂.val % (M / 2) then
        (M : ℂ) * (L₂ : ℂ) *
          setCrossCorr q hq (if k₁.val < M / 2 then P₁ else Q₁)
            (if k₂.val < M / 2 then P₂ else Q₂) ((τ.toNat / L₂ : ℕ) : ℤ)
      else 0 := by
  classical
  set s : ℕ := τ.toNat / L₂
  set δ : ℕ := τ.toNat % L₂
  have hδ : δ < L₂ := Nat.mod_lt _ hL₂
  have hτNat : τ.natAbs = s * L₂ + δ := by
    have h1 : τ.natAbs = τ.toNat := by omega
    rw [h1, ← Nat.div_add_mod' τ.toNat L₂]
  let D₁ : Matrix (Fin N) (Fin L₁) (ZMod q) := if k₁.val < M / 2 then P₁ else Q₁
  let D₂ : Matrix (Fin N) (Fin L₁) (ZMod q) := if k₂.val < M / 2 then P₂ else Q₂
  let c₁₀ := blockFirst heven k₁; let c₁₁ := blockSecond heven k₁
  let c₂₀ := blockFirst heven k₂; let c₂₁ := blockSecond heven k₂
  have hrowPhi := mocssConcatFamily_row q M N L₁ L₂ heven
  have hD₁ : ∀ t : Fin N, (if k₁.val < M / 2 then P₁ t else Q₁ t) = D₁ t :=
    fun _ ↦ by dsimp only [D₁]; split_ifs <;> rfl
  have hD₂ : ∀ t : Fin N, (if k₂.val < M / 2 then P₂ t else Q₂ t) = D₂ t :=
    fun _ ↦ by dsimp only [D₂]; split_ifs <;> rfl
  have hseqExpand : ∀ (t : Fin N) (j : Fin M),
      seqCrossCorr q hq
        (mocssConcatFamily q M N L₁ L₂ heven P₁ Q₁ C k₁
          ⟨t.val * M + j.val, by nlinarith [t.isLt, j.isLt]⟩)
        (mocssConcatFamily q M N L₁ L₂ heven P₂ Q₂ C k₂
          ⟨t.val * M + j.val, by nlinarith [t.isLt, j.isLt]⟩) τ =
      (∑ u₁ : Fin L₁,
        (if hu : u₁.val + s < L₁ then
          InformationTheory.rootOfUnity q hq (D₁ t u₁ - D₂ t ⟨u₁.val + s, hu⟩) *
            seqCrossCorr q hq
              (C (pairSelect u₁.val c₁₀ c₁₁) j)
              (C (pairSelect (u₁.val + s) c₂₀ c₂₁) j) (δ : ℤ)
        else 0)) +
      (∑ u₁ : Fin L₁,
        (if hu : u₁.val + s + 1 < L₁ then
          InformationTheory.rootOfUnity q hq (D₁ t u₁ - D₂ t ⟨u₁.val + s + 1, hu⟩) *
            seqCrossCorr q hq
              (C (pairSelect u₁.val c₁₀ c₁₁) j)
              (C (pairSelect (u₁.val + s + 1) c₂₀ c₂₁) j) ((δ : ℤ) - (L₂ : ℤ))
        else 0)) := by
    intro t j
    rw [hrowPhi P₁ Q₁ C k₁ t j _, hrowPhi P₂ Q₂ C k₂ t j _, hD₁ t, hD₂ t,
      seqCrossCorr_eq_ite, ite_eq_left hτ0,
      ← (divModEquiv L₁ L₂ hL₂).symm.sum_comp, Fintype.sum_prod_type]
    change (∑ x : Fin L₁, ∑ y : Fin L₂,
        if h : ((divModEquiv L₁ L₂ hL₂).symm (x, y)).val + τ.natAbs < L₁ * L₂ then
          InformationTheory.rootOfUnity q hq
            (phiSeq (D₁ t) (C c₁₀ j) (C c₁₁ j) ((divModEquiv L₁ L₂ hL₂).symm (x, y)) -
             phiSeq (D₂ t) (C c₂₀ j) (C c₂₁ j)
               ⟨((divModEquiv L₁ L₂ hL₂).symm (x, y)).val + τ.natAbs, h⟩)
        else 0) = _
    rw [sum_prod_rootOfUnity_phiSeq q hq hL₂ (D₁ t) (D₂ t) (C c₁₀ j) (C c₁₁ j)
      (C c₂₀ j) (C c₂₁ j) τ.natAbs s δ hδ hτNat]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      by_cases hu : u₁.val + s < L₁
      · rw [dite_eq_left hu, seqCrossCorr_eq_ite, ite_eq_left (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
        rw [dite_eq_left hu, Int.natAbs_natCast]; dsimp only [pairSelect]
        split_ifs <;> simp only [mul_zero]
      · rw [dite_eq_right hu]
        exact Finset.sum_eq_zero fun _ _ ↦ dite_eq_right hu
    · refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      by_cases hu : u₁.val + s + 1 < L₁
      · rw [dite_eq_left hu, ← sum_seqCrossCorr_wrap_tail q hq _ _ hδ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
        rw [dite_eq_left hu]; dsimp only [pairSelect]; split_ifs <;> simp only [mul_zero]
      · rw [dite_eq_right hu]
        exact Finset.sum_eq_zero fun _ _ ↦ dite_eq_right hu
  rw [setCrossCorr_eq_sum_rows,
    ← ((divModEquiv N M hM).symm.trans (Fin.castOrderIso (Nat.mul_comm N M)).toEquiv).sum_comp,
    Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦
    hseqExpand t j) ?_
  simp_rw [Finset.sum_add_distrib]
  have hBzero := sum_j_pairSelect q hq D₁ D₂ hC c₁₀ c₁₁ c₂₀ c₂₁ (s + 1) ((δ : ℤ) - (L₂ : ℤ))
    (fun _ ↦ False) (fun _ ↦ by simp only [iff_false, not_and]; omega)
  have hAsum := sum_j_pairSelect q hq D₁ D₂ hC c₁₀ c₁₁ c₂₀ c₂₁ s (δ : ℤ)
    (fun _ ↦ δ = 0 ∧ Even s ∧ k₁.val % (M / 2) = k₂.val % (M / 2))
    (fun u₁ ↦ by
      rw [pairSelect_block_eq_iff heven, eq_comm (a := u₁.val % 2), add_mod_two_eq_iff_even,
        Int.natCast_eq_zero]; tauto)
  simp only [add_assoc] at hBzero ⊢
  rw [hBzero, hAsum]
  simp only [↓reduceIte, mul_zero, dite_eq_ite, ite_self, Finset.sum_const_zero, add_zero]
  by_cases hcond : δ = 0 ∧ Even s ∧ k₁.val % (M / 2) = k₂.val % (M / 2)
  · rw [ite_eq_left hcond, ite_eq_left hcond, setCrossCorr_eq_sum_rows, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [seqCrossCorr_eq_ite, ite_eq_left (Int.natCast_nonneg s), Finset.mul_sum]
    simp_rw [Int.natAbs_natCast]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    by_cases hu : u₁.val + s < L₁
    · rw [dite_eq_left hu, dite_eq_left hu]; ring
    · rw [dite_eq_right hu, dite_eq_right hu, mul_zero]
  · rw [ite_eq_right hcond, ite_eq_right hcond]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun u₁ _ ↦ ?_
    by_cases hu : u₁.val + s < L₁
    · rw [dite_eq_left hu, mul_zero]
    · rw [dite_eq_right hu]

/-- General cross-correlation vanishing for `mocssConcatFamily`: if $\mathbf{P}_1, \mathbf{Q}_1$
and $\mathbf{P}_2, \mathbf{Q}_2$ have vanishing cross-correlations at all even shifts and
$\mathcal{C}$ is an $(M, L_2)$-CCC ($M$ even), then every pair of matrices from the two
concatenation families has zero cross-correlation at all integer shifts $\tau \in \mathbb{Z}$. -/
theorem mocssConcatFamily_crossCorr_eq_zero (q : ℕ) (hq : 0 < q)
    {M N L₁ L₂ : ℕ} (heven : 2 ∣ M)
    {P₁ Q₁ P₂ Q₂ : Matrix (Fin N) (Fin L₁) (ZMod q)}
    (horth : ∀ τ : ℤ, Even τ →
      setCrossCorr q hq P₁ P₂ τ = 0 ∧ setCrossCorr q hq P₁ Q₂ τ = 0 ∧
      setCrossCorr q hq Q₁ P₂ τ = 0 ∧ setCrossCorr q hq Q₁ Q₂ τ = 0)
    {C : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)} (hC : IsCCC q hq M L₂ C)
    (k₁ k₂ : Fin M) (τ : ℤ) :
    setCrossCorr q hq
      (mocssConcatFamily q M N L₁ L₂ heven P₁ Q₁ C k₁)
      (mocssConcatFamily q M N L₁ L₂ heven P₂ Q₂ C k₂) τ = 0 := by
  have hnonneg : ∀ (A₁ B₁ A₂ B₂ : Matrix (Fin N) (Fin L₁) (ZMod q))
      (hAB : ∀ σ : ℤ, Even σ →
        setCrossCorr q hq A₁ A₂ σ = 0 ∧ setCrossCorr q hq A₁ B₂ σ = 0 ∧
        setCrossCorr q hq B₁ A₂ σ = 0 ∧ setCrossCorr q hq B₁ B₂ σ = 0)
      (j₁ j₂ : Fin M) (σ : ℤ) (hσ : 0 ≤ σ),
      setCrossCorr q hq
        (mocssConcatFamily q M N L₁ L₂ heven A₁ B₁ C j₁)
        (mocssConcatFamily q M N L₁ L₂ heven A₂ B₂ C j₂) σ = 0 := by
    intro A₁ B₁ A₂ B₂ hAB j₁ j₂ σ hσ
    rcases Nat.eq_zero_or_pos L₂ with rfl | hL₂
    · exact setCrossCorr_eq_zero_of_le q hq _ _ (by simp)
    · rw [setCrossCorr_mocssConcatFamily_of_nonneg q hq heven (Nat.zero_lt_of_lt j₁.isLt) hL₂
        A₁ B₁ A₂ B₂ hC j₁ j₂ hσ]
      by_cases hcond : σ.toNat % L₂ = 0 ∧ Even (σ.toNat / L₂) ∧
          j₁.val % (M / 2) = j₂.val % (M / 2)
      · rw [ite_eq_left hcond]
        have h4 := hAB ((σ.toNat / L₂ : ℕ) : ℤ) ((Int.even_natCast _).mpr hcond.2.1)
        by_cases h1 : j₁.val < M / 2 <;> by_cases h2 : j₂.val < M / 2
        · rw [ite_eq_left h1, ite_eq_left h2, h4.1, mul_zero]
        · rw [ite_eq_left h1, ite_eq_right h2, h4.2.1, mul_zero]
        · rw [ite_eq_right h1, ite_eq_left h2, h4.2.2.1, mul_zero]
        · rw [ite_eq_right h1, ite_eq_right h2, h4.2.2.2, mul_zero]
      · rw [ite_eq_right hcond]
  by_cases hτ : 0 ≤ τ
  · exact hnonneg P₁ Q₁ P₂ Q₂ horth k₁ k₂ τ hτ
  · have hswap : ∀ σ : ℤ, Even σ →
        setCrossCorr q hq P₂ P₁ σ = 0 ∧ setCrossCorr q hq P₂ Q₁ σ = 0 ∧
        setCrossCorr q hq Q₂ P₁ σ = 0 ∧ setCrossCorr q hq Q₂ Q₁ σ = 0 := fun σ hσ ↦ by
      have h4 := horth (-σ) (Even.neg hσ)
      have hc : ∀ X Y : Matrix (Fin N) (Fin L₁) (ZMod q),
          setCrossCorr q hq X Y (-σ) = 0 → setCrossCorr q hq Y X σ = 0 := fun X Y h0 ↦ by
        have hs := congrArg star (setCrossCorr_neg q hq Y X σ)
        rw [star_star] at hs
        rw [← hs, h0, star_zero]
      exact ⟨hc _ _ h4.1, hc _ _ h4.2.2.1, hc _ _ h4.2.1, hc _ _ h4.2.2.2⟩
    have hsym := setCrossCorr_neg q hq
      (mocssConcatFamily q M N L₁ L₂ heven P₂ Q₂ C k₂)
      (mocssConcatFamily q M N L₁ L₂ heven P₁ Q₁ C k₁) (-τ)
    rw [neg_neg] at hsym
    rw [hsym, hnonneg P₂ Q₂ P₁ Q₁ hswap k₂ k₁ (-τ) (by omega), star_zero]

/-- Concatenation construction of an $(M, M N, L_1 L_2)$-MOCSS from two $(N, L_1)$-ESCSSs with
vanishing even-shift cross-correlation and an $(M, L_2)$-CCC ($M$ even). -/
theorem mocssConcatFamily_isMOCSS_of_evenOrtho (q : ℕ) (hq : 0 < q)
    {M N L₁ L₂ : ℕ} (heven : 2 ∣ M)
    {P Q : Matrix (Fin N) (Fin L₁) (ZMod q)}
    (hP : IsESCSS q hq N L₁ P) (hQ : IsESCSS q hq N L₁ Q)
    (hPQ : ∀ τ : ℤ, Even τ → setCrossCorr q hq P Q τ = 0)
    {C : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)} (hC : IsCCC q hq M L₂ C) :
    IsMOCSS q hq M (M * N) (L₁ * L₂) (mocssConcatFamily q M N L₁ L₂ heven P Q C) := by
  refine isMOCSS_of_nonneg q hq fun k₁ k₂ τ hτ ↦ ?_
  by_cases h0 : k₁ = k₂ ∧ τ = 0
  · rcases h0 with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact setAutoCorr_zero q hq _
  · rw [ite_eq_right h0]
    rcases Nat.eq_zero_or_pos L₂ with rfl | hL₂
    · exact setCrossCorr_eq_zero_of_le q hq _ _ (by simp)
    · rw [setCrossCorr_mocssConcatFamily_of_nonneg q hq heven (Nat.zero_lt_of_lt k₁.isLt) hL₂
        P Q P Q hC k₁ k₂ hτ]
      by_cases hcond : τ.toNat % L₂ = 0 ∧ Even (τ.toNat / L₂) ∧
          k₁.val % (M / 2) = k₂.val % (M / 2)
      · rw [ite_eq_left hcond]
        rcases hcond with ⟨hδ, hsEven, hkMod⟩
        have hevZ : Even ((τ.toNat / L₂ : ℕ) : ℤ) := (Int.even_natCast _).mpr hsEven
        have hP' := (isESCSS_iff_even_ne_zero q hq N L₁ P).mp hP
        have hQ' := (isESCSS_iff_even_ne_zero q hq N L₁ Q).mp hQ
        have hne_same : τ.toNat / L₂ = 0 → ¬ (k₁.val < M / 2 ↔ k₂.val < M / 2) := by
          intro hs0 hiff
          have hdivmod : τ.toNat = (τ.toNat / L₂) * L₂ + τ.toNat % L₂ :=
            (Nat.div_add_mod' τ.toNat L₂).symm
          rw [hs0, hδ, zero_mul, zero_add] at hdivmod
          have hkNe : k₁ ≠ k₂ := fun h ↦ h0 ⟨h, by omega⟩
          have hM2 : 2 * (M / 2) = M := Nat.mul_div_cancel' heven
          have hk1Lt := k₁.isLt; have hk2Lt := k₂.isLt
          apply hkNe; ext
          by_cases h1 : k₁.val < M / 2
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (hiff.mp h1)] at hkMod; exact hkMod
          · have h2 : ¬ k₂.val < M / 2 := mt hiff.mpr h1
            have hm1 : k₁.val % (M / 2) = k₁.val - M / 2 := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hm2 : k₂.val % (M / 2) = k₂.val - M / 2 := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        by_cases h1 : k₁.val < M / 2 <;> by_cases h2 : k₂.val < M / 2
        · rw [ite_eq_left h1, ite_eq_left h2]
          exact mul_eq_zero_of_right _
            (hP' _ hevZ fun h ↦ hne_same (by omega) ⟨fun _ ↦ h2, fun _ ↦ h1⟩)
        · rw [ite_eq_left h1, ite_eq_right h2, hPQ _ hevZ, mul_zero]
        · rw [ite_eq_right h1, ite_eq_left h2]
          have hsym := congrArg star (setCrossCorr_neg q hq Q P ((τ.toNat / L₂ : ℕ) : ℤ))
          rw [star_star] at hsym
          rw [← hsym, hPQ _ (Even.neg hevZ), star_zero, mul_zero]
        · rw [ite_eq_right h1, ite_eq_right h2]
          exact mul_eq_zero_of_right _ (hQ' _ hevZ fun h ↦
            hne_same (by omega) ⟨fun h' ↦ (h1 h').elim, fun h' ↦ (h2 h').elim⟩)
      · rw [ite_eq_right hcond]

/-- Concatenation construction of an $(M, M N, L_1 L_2)$-MOCSS from two mutually orthogonal
$(N, L_1)$-ESCSSs and an $(M, L_2)$-CCC ($M$ even). -/
theorem mocssConcatFamily_isMOCSS (q : ℕ) (hq : 0 < q)
    {M N L₁ L₂ : ℕ} (heven : 2 ∣ M)
    {P Q : Matrix (Fin N) (Fin L₁) (ZMod q)}
    (hP : IsESCSS q hq N L₁ P) (hQ : IsESCSS q hq N L₁ Q)
    (hPQ : ∀ τ : ℤ, setCrossCorr q hq P Q τ = 0)
    {C : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)} (hC : IsCCC q hq M L₂ C) :
    IsMOCSS q hq M (M * N) (L₁ * L₂) (mocssConcatFamily q M N L₁ L₂ heven P Q C) :=
  mocssConcatFamily_isMOCSS_of_evenOrtho q hq heven hP hQ (fun τ _ ↦ hPQ τ) hC

end MOCSSConcatenation

/-! ### Row-Pair Interleaved ESCSS Family -/

section ESCSSInterleaving

private lemma sum_fin_two_mul (L : ℕ) (f : Fin (2 * L) → ℂ) :
    (∑ i : Fin (2 * L), f i) =
      (∑ u : Fin L, f ⟨2 * u.val, by omega⟩) +
        (∑ u : Fin L, f ⟨2 * u.val + 1, by omega⟩) := by
  have hcast : (∑ i : Fin (2 * L), f i) =
      ∑ i : Fin (L * 2), f (i.cast (Nat.mul_comm L 2)) :=
    (Fintype.sum_equiv (Fin.castOrderIso (Nat.mul_comm L 2)).toEquiv _ _ (fun _ ↦ rfl)).symm
  have hsub : ∀ up : Fin L × Fin 2,
      ((divModEquiv L 2 (by decide)).symm up).val = 2 * up.1.val + up.2.val :=
    fun up ↦ by change up.1.val * 2 + up.2.val = 2 * up.1.val + up.2.val; ring
  have hprod : (∑ up : Fin L × Fin 2, f ⟨2 * up.1.val + up.2.val, by omega⟩) =
      ∑ i : Fin (L * 2), f (i.cast (Nat.mul_comm L 2)) :=
    Fintype.sum_equiv (divModEquiv L 2 (by decide)).symm _ _ (fun up ↦
      congrArg f (Fin.ext (by dsimp only; exact (hsub up).symm)))
  rw [hcast, ← hprod, Fintype.sum_prod_type_right, Fin.sum_univ_two]
  simp

/-- Row-pair interleaved family $\mathbf{A}^m$ of size $(M / 2) \times (2 L)$ over $\mathbb{Z}_q$
obtained by interleaving consecutive row pairs $(\mathbf{s}_{2 k}^m, \mathbf{s}_{2 k + 1}^m)$ of
each matrix $\mathbf{S}^m$ ($M$ even). -/
def escssInterleaveFamily (q M L : ℕ) (heven : 2 ∣ M)
    (S : Fin M → Matrix (Fin M) (Fin L) (ZMod q)) :
    Fin M → Matrix (Fin (M / 2)) (Fin (2 * L)) (ZMod q) :=
  fun m ↦ Matrix.of fun k i ↦ interleaveSeq
    (S m ⟨2 * k.val, by have := Nat.mul_div_cancel' heven; omega⟩)
    (S m ⟨2 * k.val + 1, by have := Nat.mul_div_cancel' heven; omega⟩) i

/-- Definitional formula for `escssInterleaveFamily`. -/
theorem escssInterleaveFamily_def (q M L : ℕ) (heven : 2 ∣ M)
    (S : Fin M → Matrix (Fin M) (Fin L) (ZMod q)) :
    escssInterleaveFamily q M L heven S = fun m ↦ Matrix.of fun k i ↦ interleaveSeq
      (S m ⟨2 * k.val, by have := Nat.mul_div_cancel' heven; omega⟩)
      (S m ⟨2 * k.val + 1, by have := Nat.mul_div_cancel' heven; omega⟩) i :=
  rfl

/-- Row evaluation of `escssInterleaveFamily`. -/
@[simp, grind =]
theorem escssInterleaveFamily_apply (q M L : ℕ) (heven : 2 ∣ M)
    (S : Fin M → Matrix (Fin M) (Fin L) (ZMod q)) (m : Fin M) (k : Fin (M / 2)) :
    escssInterleaveFamily q M L heven S m k = interleaveSeq
      (S m ⟨2 * k.val, by have := Nat.mul_div_cancel' heven; omega⟩)
      (S m ⟨2 * k.val + 1, by have := Nat.mul_div_cancel' heven; omega⟩) :=
  rfl

/-- Even-shift cross-correlation identity for interleaved sequences:
$R_{\mathcal{I}(\mathbf{a}, \mathbf{b}), \mathcal{I}(\mathbf{c}, \mathbf{d})}(2 t) =
R_{\mathbf{a}, \mathbf{c}}(t) + R_{\mathbf{b}, \mathbf{d}}(t)$. -/
theorem seqCrossCorr_interleaveSeq_two_mul (q : ℕ) (hq : 0 < q) {L : ℕ}
    (a b c d : Fin L → ZMod q) (t : ℤ) :
    seqCrossCorr q hq (interleaveSeq a b) (interleaveSeq c d) (2 * t) =
      seqCrossCorr q hq a c t + seqCrossCorr q hq b d t := by
  simp only [seqCrossCorr_eq_sum_pairs, Finset.sum_filter, Fintype.sum_prod_type]
  rw [sum_fin_two_mul L]
  simp_rw [sum_fin_two_mul L, Finset.sum_add_distrib]
  have h10 : (∑ u : Fin L, ∑ v : Fin L,
      if ((⟨2 * v.val + 1, by omega⟩ : Fin (2 * L)) : ℤ) -
          ((⟨2 * u.val, by omega⟩ : Fin (2 * L)) : ℤ) = 2 * t then
        InformationTheory.rootOfUnity q hq
          (interleaveSeq a b ⟨2 * u.val, by omega⟩ -
            interleaveSeq c d ⟨2 * v.val + 1, by omega⟩)
      else 0) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ite_eq_right (by dsimp only; omega)
  have h01 : (∑ u : Fin L, ∑ v : Fin L,
      if ((⟨2 * v.val, by omega⟩ : Fin (2 * L)) : ℤ) -
          ((⟨2 * u.val + 1, by omega⟩ : Fin (2 * L)) : ℤ) = 2 * t then
        InformationTheory.rootOfUnity q hq
          (interleaveSeq a b ⟨2 * u.val + 1, by omega⟩ -
            interleaveSeq c d ⟨2 * v.val, by omega⟩)
      else 0) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ite_eq_right (by dsimp only; omega)
  rw [h10, add_zero, h01, zero_add]
  congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  · simp only [interleaveSeq_two_mul]
    have hiff : ((⟨2 * v.val, by omega⟩ : Fin (2 * L)) : ℤ) -
        ((⟨2 * u.val, by omega⟩ : Fin (2 * L)) : ℤ) = 2 * t ↔ (v : ℤ) - (u : ℤ) = t := by
      dsimp only; omega
    by_cases h : (v : ℤ) - (u : ℤ) = t
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  · simp only [interleaveSeq_two_mul_add_one]
    have hiff : ((⟨2 * v.val + 1, by omega⟩ : Fin (2 * L)) : ℤ) -
        ((⟨2 * u.val + 1, by omega⟩ : Fin (2 * L)) : ℤ) = 2 * t ↔ (v : ℤ) - (u : ℤ) = t := by
      dsimp only; omega
    by_cases h : (v : ℤ) - (u : ℤ) = t
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Even-shift set cross-correlation identity for `escssInterleaveFamily`:
$R_{\mathbf{A}^{m_1}, \mathbf{A}^{m_2}}(2 t) = R_{\mathbf{S}^{m_1}, \mathbf{S}^{m_2}}(t)$. -/
theorem setCrossCorr_escssInterleaveFamily_two_mul (q : ℕ) (hq : 0 < q)
    {M L : ℕ} (heven : 2 ∣ M)
    (S : Fin M → Matrix (Fin M) (Fin L) (ZMod q)) (m₁ m₂ : Fin M) (t : ℤ) :
    setCrossCorr q hq
        (escssInterleaveFamily q M L heven S m₁)
        (escssInterleaveFamily q M L heven S m₂) (2 * t) =
      setCrossCorr q hq (S m₁) (S m₂) t := by
  simp only [setCrossCorr_eq_sum_rows, escssInterleaveFamily_apply,
    seqCrossCorr_interleaveSeq_two_mul]
  rcases heven with ⟨K, rfl⟩
  have hcast := Fintype.sum_equiv
    (Fin.castOrderIso (Nat.mul_div_right K two_pos)).toEquiv
    (fun k : Fin (2 * K / 2) ↦
      seqCrossCorr q hq (S m₁ ⟨2 * k.val, by omega⟩) (S m₂ ⟨2 * k.val, by omega⟩) t +
      seqCrossCorr q hq (S m₁ ⟨2 * k.val + 1, by omega⟩) (S m₂ ⟨2 * k.val + 1, by omega⟩) t)
    (fun k : Fin K ↦
      seqCrossCorr q hq (S m₁ ⟨2 * k.val, by omega⟩) (S m₂ ⟨2 * k.val, by omega⟩) t +
      seqCrossCorr q hq (S m₁ ⟨2 * k.val + 1, by omega⟩) (S m₂ ⟨2 * k.val + 1, by omega⟩) t)
    (fun _ ↦ rfl)
  rw [hcast, Finset.sum_add_distrib,
    ← sum_fin_two_mul K (fun j ↦ seqCrossCorr q hq (S m₁ j) (S m₂ j) t)]

/-- Pairwise even-shift orthogonality of `escssInterleaveFamily`: if $\mathcal{S}$ is an
$(M, L)$-CCC with $M$ even, then $R_{\mathbf{A}^{m_1}, \mathbf{A}^{m_2}}(\tau) = 0$ for all
$m_1 \neq m_2$ and all even integers $\tau$. -/
theorem escssInterleaveFamily_orth (q : ℕ) (hq : 0 < q)
    {M L : ℕ} (heven : 2 ∣ M)
    {S : Fin M → Matrix (Fin M) (Fin L) (ZMod q)} (hS : IsCCC q hq M L S)
    {m₁ m₂ : Fin M} (hm : m₁ ≠ m₂) {τ : ℤ} (hτ : Even τ) :
    setCrossCorr q hq
      (escssInterleaveFamily q M L heven S m₁)
      (escssInterleaveFamily q M L heven S m₂) τ = 0 := by
  rcases hτ with ⟨t, rfl⟩
  rw [show t + t = 2 * t from by ring, setCrossCorr_escssInterleaveFamily_two_mul,
    (isCCC_iff_forall q hq M L S).mp hS m₁ m₂ t]
  exact ite_eq_right (fun h ↦ hm h.1)

/-- Each member $\mathbf{A}^m$ of `escssInterleaveFamily` derived from an $(M, L)$-CCC with $M$
even is an $(M / 2, 2 L)$-ESCSS. -/
theorem escssInterleaveFamily_isESCSS (q : ℕ) (hq : 0 < q)
    {M L : ℕ} (heven : 2 ∣ M)
    {S : Fin M → Matrix (Fin M) (Fin L) (ZMod q)} (hS : IsCCC q hq M L S)
    (m : Fin M) :
    IsESCSS q hq (M / 2) (2 * L) (escssInterleaveFamily q M L heven S m) := by
  rw [isESCSS_iff_even_ne_zero]
  intro τ hτ hne
  rcases hτ with ⟨t, rfl⟩
  rw [setAutoCorr_apply, show t + t = 2 * t from by ring,
    setCrossCorr_escssInterleaveFamily_two_mul, (isCCC_iff_forall q hq M L S).mp hS m m t]
  exact ite_eq_right (fun h ↦ hne (by omega))

end ESCSSInterleaving

/-! ### Recursive Concatenation Construction of CCCs -/

section RecursiveCCC

private lemma setCrossCorr_cast (q : ℕ) (hq : 0 < q) {N₁ N₂ L₁ L₂ : ℕ}
    (hN : N₁ = N₂) (hL : L₁ = L₂)
    (X Y : Matrix (Fin N₂) (Fin L₂) (ZMod q)) (τ : ℤ) :
    setCrossCorr q hq
        (Matrix.of fun r c ↦ X (r.cast hN) (c.cast hL))
        (Matrix.of fun r c ↦ Y (r.cast hN) (c.cast hL)) τ =
      setCrossCorr q hq X Y τ := by
  subst hN hL
  rfl

/-- Recursive CCC family of $M_1 M_2 / 2$ matrices of size $(M_1 M_2 / 2) \times (2 L_1 L_2)$
over $\mathbb{Z}_q$ constructed from an $(M_1, L_1)$-CCC $\mathcal{S}$ and an $(M_2, L_2)$-CCC
$\mathcal{B}$ ($M_1, M_2$ even). -/
def cccFromESCSSFamily (q M₁ M₂ L₁ L₂ : ℕ) (hM₁ : 2 ∣ M₁) (hM₂ : 2 ∣ M₂)
    (S : Fin M₁ → Matrix (Fin M₁) (Fin L₁) (ZMod q))
    (B : Fin M₂ → Matrix (Fin M₂) (Fin L₂) (ZMod q)) :
    Fin ((M₁ * M₂) / 2) → Matrix (Fin ((M₁ * M₂) / 2)) (Fin (2 * L₁ * L₂)) (ZMod q) :=
  fun idx ↦
    if hM₂pos : 0 < M₂ then
      let A := escssInterleaveFamily q M₁ L₁ hM₁ S
      let i : Fin (M₁ / 2) := ⟨idx.val / M₂, (Nat.div_lt_iff_lt_mul hM₂pos).mpr
        (by rw [mul_comm (M₁ / 2), ← Nat.mul_div_assoc M₂ hM₁, mul_comm M₂]; exact idx.isLt)⟩
      let k : Fin M₂ := ⟨idx.val % M₂, Nat.mod_lt idx.val hM₂pos⟩
      Matrix.of fun r c ↦ mocssConcatFamily q M₂ (M₁ / 2) (2 * L₁) L₂ hM₂
        (A ⟨2 * i.val, by have := Nat.mul_div_cancel' hM₁; omega⟩)
        (A ⟨2 * i.val + 1, by have := Nat.mul_div_cancel' hM₁; omega⟩) B k
        (r.cast (by rw [mul_comm M₁ M₂, Nat.mul_div_assoc M₂ hM₁])) (c.cast rfl)
    else
      Fin.elim0 (⟨0, absurd (Nat.lt_of_lt_of_eq idx.isLt
        (by rw [show M₂ = 0 by omega, mul_zero, Nat.zero_div])) (Nat.not_lt_zero idx.val)⟩ : Fin 0)

/-- Definitional formula for `cccFromESCSSFamily`. -/
theorem cccFromESCSSFamily_def (q M₁ M₂ L₁ L₂ : ℕ) (hM₁ : 2 ∣ M₁) (hM₂ : 2 ∣ M₂)
    (S : Fin M₁ → Matrix (Fin M₁) (Fin L₁) (ZMod q))
    (B : Fin M₂ → Matrix (Fin M₂) (Fin L₂) (ZMod q)) :
    cccFromESCSSFamily q M₁ M₂ L₁ L₂ hM₁ hM₂ S B = fun idx ↦
      if hM₂pos : 0 < M₂ then
        let A := escssInterleaveFamily q M₁ L₁ hM₁ S
        let i : Fin (M₁ / 2) := ⟨idx.val / M₂, (Nat.div_lt_iff_lt_mul hM₂pos).mpr
          (by rw [mul_comm (M₁ / 2), ← Nat.mul_div_assoc M₂ hM₁, mul_comm M₂]; exact idx.isLt)⟩
        let k : Fin M₂ := ⟨idx.val % M₂, Nat.mod_lt idx.val hM₂pos⟩
        Matrix.of fun r c ↦ mocssConcatFamily q M₂ (M₁ / 2) (2 * L₁) L₂ hM₂
          (A ⟨2 * i.val, by have := Nat.mul_div_cancel' hM₁; omega⟩)
          (A ⟨2 * i.val + 1, by have := Nat.mul_div_cancel' hM₁; omega⟩) B k
          (r.cast (by rw [mul_comm M₁ M₂, Nat.mul_div_assoc M₂ hM₁])) (c.cast rfl)
      else
        Fin.elim0 (⟨0, absurd (Nat.lt_of_lt_of_eq idx.isLt
          (by rw [show M₂ = 0 by omega, mul_zero, Nat.zero_div]))
          (Nat.not_lt_zero idx.val)⟩ : Fin 0) :=
  rfl

private lemma mocssConcatFamily_congr {q M N L₁ L₂ : ℕ} {heven : 2 ∣ M}
    {P₁ P₂ Q₁ Q₂ : Matrix (Fin N) (Fin L₁) (ZMod q)}
    {C : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)} {k₁ k₂ : Fin M}
    {N' L' : ℕ} (hN : N' = M * N) (hL : L' = L₁ * L₂)
    (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (hk : k₁ = k₂) (r : Fin N') (c : Fin L') :
    mocssConcatFamily q M N L₁ L₂ heven P₁ Q₁ C k₁ (r.cast hN) (c.cast hL) =
      mocssConcatFamily q M N L₁ L₂ heven P₂ Q₂ C k₂ (r.cast hN) (c.cast hL) := by
  subst hN hL hP hQ hk; rfl

/-- Recursive construction of an $(M_1 M_2 / 2, 2 L_1 L_2)$-CCC from an $(M_1, L_1)$-CCC and
an $(M_2, L_2)$-CCC when $M_1$ and $M_2$ are both even. -/
theorem cccFromESCSSFamily_isCCC (q : ℕ) (hq : 0 < q) {M₁ M₂ L₁ L₂ : ℕ}
    (hM₁ : 2 ∣ M₁) (hM₂ : 2 ∣ M₂)
    {S : Fin M₁ → Matrix (Fin M₁) (Fin L₁) (ZMod q)} (hS : IsCCC q hq M₁ L₁ S)
    {B : Fin M₂ → Matrix (Fin M₂) (Fin L₂) (ZMod q)} (hB : IsCCC q hq M₂ L₂ B) :
    IsCCC q hq ((M₁ * M₂) / 2) (2 * L₁ * L₂)
      (cccFromESCSSFamily q M₁ M₂ L₁ L₂ hM₁ hM₂ S B) := by
  rw [isCCC_iff_forall]
  intro idx₁ idx₂ τ
  rcases Nat.eq_zero_or_pos M₂ with hM₂0 | hM₂pos
  · exact (Nat.not_lt_zero idx₁.val (Nat.lt_of_lt_of_eq idx₁.isLt
      (by rw [hM₂0, mul_zero, Nat.zero_div]))).elim
  · have hRow : (M₁ * M₂) / 2 = M₂ * (M₁ / 2) := by
      rw [mul_comm M₁ M₂, Nat.mul_div_assoc M₂ hM₁]
    have hMul : (M₁ * M₂) / 2 = (M₁ / 2) * M₂ := by rw [hRow, mul_comm]
    let A := escssInterleaveFamily q M₁ L₁ hM₁ S
    let i₁ : Fin (M₁ / 2) := ⟨idx₁.val / M₂, (Nat.div_lt_iff_lt_mul hM₂pos).mpr (hMul ▸ idx₁.isLt)⟩
    let k₁ : Fin M₂ := ⟨idx₁.val % M₂, Nat.mod_lt idx₁.val hM₂pos⟩
    let i₂ : Fin (M₁ / 2) := ⟨idx₂.val / M₂, (Nat.div_lt_iff_lt_mul hM₂pos).mpr (hMul ▸ idx₂.isLt)⟩
    let k₂ : Fin M₂ := ⟨idx₂.val % M₂, Nat.mod_lt idx₂.val hM₂pos⟩
    have hidxEq : ∀ (idx : Fin ((M₁ * M₂) / 2)) (i : Fin (M₁ / 2)) (k : Fin M₂),
        i.val = idx.val / M₂ → k.val = idx.val % M₂ →
        cccFromESCSSFamily q M₁ M₂ L₁ L₂ hM₁ hM₂ S B idx =
          Matrix.of fun r c ↦
            mocssConcatFamily q M₂ (M₁ / 2) (2 * L₁) L₂ hM₂
              (A ⟨2 * i.val, by have := Nat.mul_div_cancel' hM₁; omega⟩)
              (A ⟨2 * i.val + 1, by have := Nat.mul_div_cancel' hM₁; omega⟩)
              B k (r.cast hRow) (c.cast rfl) := by
      intro idx i k hiV hkV
      rw [cccFromESCSSFamily_def]; dsimp only; rw [dite_eq_left hM₂pos]
      ext r c; dsimp only [Matrix.of_apply]
      exact mocssConcatFamily_congr hRow rfl
        (congrArg A (Fin.ext (by dsimp only; omega)))
        (congrArg A (Fin.ext (by dsimp only; omega)))
        (Fin.ext hkV.symm) r c
    rw [hidxEq idx₁ i₁ k₁ rfl rfl, hidxEq idx₂ i₂ k₂ rfl rfl, setCrossCorr_cast q hq hRow rfl]
    by_cases hi : i₁ = i₂
    · have hk12 : idx₁ = idx₂ ↔ k₁ = k₂ := by
        rw [Fin.ext_iff, Fin.ext_iff]
        have h1 := (Nat.div_add_mod' idx₁.val M₂).symm
        have h2 := (Nat.div_add_mod' idx₂.val M₂).symm
        have hiVal : idx₁.val / M₂ = idx₂.val / M₂ := congrArg Fin.val hi
        rw [hiVal] at h1; dsimp only [k₁, k₂]; omega
      have hM1div := Nat.mul_div_cancel' hM₁
      have hP := escssInterleaveFamily_isESCSS q hq hM₁ hS ⟨2 * i₁.val, by omega⟩
      have hQ := escssInterleaveFamily_isESCSS q hq hM₁ hS ⟨2 * i₁.val + 1, by omega⟩
      have hPQ : ∀ σ : ℤ, Even σ →
          setCrossCorr q hq (A ⟨2 * i₁.val, by omega⟩) (A ⟨2 * i₁.val + 1, by omega⟩) σ = 0 :=
        fun σ hσ ↦ escssInterleaveFamily_orth q hq hM₁ hS
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega) hσ
      have hMOCSS := (isMOCSS_iff_forall q hq M₂ (M₂ * (M₁ / 2)) ((2 * L₁) * L₂) _).mp
        (mocssConcatFamily_isMOCSS_of_evenOrtho q hq hM₂ hP hQ hPQ hB) k₁ k₂ τ
      rw [show (⟨2 * i₂.val, by omega⟩ : Fin M₁) = ⟨2 * i₁.val, by omega⟩ from
          Fin.ext (congrArg (fun x ↦ 2 * x.val) hi.symm),
        show (⟨2 * i₂.val + 1, by omega⟩ : Fin M₁) = ⟨2 * i₁.val + 1, by omega⟩ from
          Fin.ext (congrArg (fun x ↦ 2 * x.val + 1) hi.symm), hMOCSS]
      by_cases hcond : idx₁ = idx₂ ∧ τ = 0
      · rw [ite_eq_left ⟨hk12.mp hcond.1, hcond.2⟩, ite_eq_left hcond, hRow]
      · rw [ite_eq_right (fun h ↦ hcond ⟨hk12.mpr h.1, h.2⟩), ite_eq_right hcond]
    · have hne : ¬ (idx₁ = idx₂ ∧ τ = 0) := by rintro ⟨rfl, _⟩; exact hi rfl
      rw [ite_eq_right hne]
      have hiVal : i₁.val ≠ i₂.val := fun h ↦ hi (Fin.ext h)
      have hneO : ∀ {a b : ℕ} (ha : a < M₁) (hb : b < M₁) (hab : a ≠ b) {σ : ℤ}, Even σ →
          setCrossCorr q hq (A ⟨a, ha⟩) (A ⟨b, hb⟩) σ = 0 := fun ha hb hab _ hσ ↦
        escssInterleaveFamily_orth q hq hM₁ hS (fun h ↦ hab (congrArg Fin.val h)) hσ
      exact mocssConcatFamily_crossCorr_eq_zero q hq hM₂ (fun _ hσ ↦
        ⟨hneO _ _ (by omega) hσ, hneO _ _ (by omega) hσ,
         hneO _ _ (by omega) hσ, hneO _ _ (by omega) hσ⟩) hB k₁ k₂ τ

private lemma rootOfUnity_two_eq_ite (x : ZMod 2) :
    InformationTheory.rootOfUnity 2 (by omega) x = if x = 0 then 1 else -1 := by
  fin_cases x
  · change InformationTheory.rootOfUnity 2 (by omega) 0 = if (0 : ZMod 2) = 0 then 1 else -1
    simp
  · change InformationTheory.rootOfUnity 2 (by omega) 1 = if (1 : ZMod 2) = 0 then 1 else -1
    have h1 : (1 : ZMod 2) = 0 + ((2 / 2 : ℕ) : ZMod 2) := by decide
    rw [ite_eq_right (by decide), h1, rootOfUnity_add_half (by omega) dvd_rfl 0,
      InformationTheory.rootOfUnity_zero]

private def foldlSum (n : ℕ) (f : Fin n → ℤ) : ℤ :=
  Fin.foldl n (fun acc i ↦ acc + f i) 0

private lemma sum_eq_foldlSum (n : ℕ) (f : Fin n → ℤ) :
    (∑ i : Fin n, f i) = foldlSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ih (fun i ↦ f i.castSucc)]
    dsimp only [foldlSum]; rw [Fin.foldl_succ_last]

private def boolSetCorr {N L : ℕ} (A B : Fin N → Fin L → Bool) (τ : ℤ) : ℤ :=
  foldlSum N fun n ↦
    if 0 ≤ τ then
      foldlSum L fun i ↦ if h : i.val + τ.natAbs < L then
        if A n i == B n ⟨i.val + τ.natAbs, h⟩ then 1 else -1 else 0
    else
      foldlSum L fun i ↦ if h : i.val + τ.natAbs < L then
        if A n ⟨i.val + τ.natAbs, h⟩ == B n i then 1 else -1 else 0

private lemma zmod2_beq_iff (u v : ZMod 2) :
    (if u - v = 0 then (1 : ℤ) else -1) =
      (if decide (u = 0) == decide (v = 0) then 1 else -1) := by
  fin_cases u <;> fin_cases v <;> decide

private lemma setCrossCorr_two_eq_bool {N L : ℕ}
    (A B : Matrix (Fin N) (Fin L) (ZMod 2)) (Ab Bb : Fin N → Fin L → Bool)
    (hA : ∀ n i, Ab n i = decide (A n i = 0)) (hB : ∀ n i, Bb n i = decide (B n i = 0))
    (τ : ℤ) :
    setCrossCorr 2 (by omega) A B τ = (boolSetCorr Ab Bb τ : ℂ) := by
  rw [setCrossCorr_eq_sum_rows]; dsimp only [boolSetCorr]
  rw [← sum_eq_foldlSum, Int.cast_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [seqCrossCorr_eq_ite]
  by_cases hτ : 0 ≤ τ <;>
    [rw [ite_eq_left hτ, ite_eq_left hτ]; rw [ite_eq_right hτ, ite_eq_right hτ]] <;>
    · rw [← sum_eq_foldlSum, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : i.val + τ.natAbs < L
      · rw [dite_eq_left h, dite_eq_left h, rootOfUnity_two_eq_ite, hA, hB, ← zmod2_beq_iff]
        split_ifs <;> simp
      · rw [dite_eq_right h, dite_eq_right h, Int.cast_zero]

private lemma isCCC_two_of_bool {M L : ℕ}
    (A : Fin M → Matrix (Fin M) (Fin L) (ZMod 2)) (Ab : Fin M → Fin M → Fin L → Bool)
    (hAb : ∀ m r c, Ab m r c = decide (A m r c = 0))
    (h : ∀ (i j : Fin M) (t : Fin (2 * L)),
      boolSetCorr (Ab i) (Ab j) ((t.val : ℤ) - L) =
        if i = j ∧ (t.val : ℤ) - L = 0 then (M * L : ℤ) else 0) :
    IsCCC 2 (by omega) M L A := by
  rw [isCCC_iff_forall]
  intro i j τ
  by_cases h0 : i = j ∧ τ = 0
  · rcases h0 with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact setAutoCorr_zero 2 (by omega) (A i)
  · rw [ite_eq_right h0]
    by_cases hlt : |τ| < (L : ℤ)
    · rcases abs_lt.mp hlt with ⟨h1, h2⟩
      let t : Fin (2 * L) := ⟨(τ + L).toNat, by omega⟩
      have ht : τ = (t.val : ℤ) - L := by dsimp only [t]; omega
      rw [ht, setCrossCorr_two_eq_bool (A i) (A j) (Ab i) (Ab j) (hAb i) (hAb j), h i j t,
        ite_eq_right (by rw [← ht]; exact h0), Int.cast_zero]
    · exact setCrossCorr_eq_zero_of_le 2 (by omega) (A i) (A j) (by omega)

/-- Canonical binary $(2, 2)$-CCC formed by the $2 \times 2$ Hadamard matrix and its companion
complement over $\mathbb{Z}_2$. -/
def hadamard2CCC : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | ⟨0, _⟩ => Matrix.of ![![0, 0], ![0, 1]]
  | ⟨1, _⟩ => Matrix.of ![![0, 1], ![0, 0]]

private def hadamard2Bool : Fin 2 → Fin 2 → Fin 2 → Bool
  | ⟨0, _⟩, r => if r.val == 0 then ![true, true] else ![true, false]
  | ⟨1, _⟩, r => if r.val == 0 then ![true, false] else ![true, true]

/-- Verification that `hadamard2CCC` is a valid binary $(2, 2)$-CCC. -/
theorem hadamard2CCC_isCCC : IsCCC 2 (by omega) 2 2 hadamard2CCC :=
  isCCC_two_of_bool hadamard2CCC hadamard2Bool
    (fun m r c ↦ by fin_cases m <;> fin_cases r <;> fin_cases c <;> decide) (by decide)

/-- Concrete binary $(2, 8)$-CCC obtained by applying `cccFromESCSSFamily` to two copies of
`hadamard2CCC`. -/
theorem ccc2x8_isCCC : IsCCC 2 (by omega) 2 8
    (cccFromESCSSFamily 2 2 2 2 2 (by decide) (by decide) hadamard2CCC hadamard2CCC) :=
  cccFromESCSSFamily_isCCC 2 (by omega) (by decide) (by decide) hadamard2CCC_isCCC
    hadamard2CCC_isCCC

end RecursiveCCC

/-! ### Length-$(L_1 + L_2)$ MOCSS Construction and Additive-Inverse Counterexamples -/

section MOSCCConcatenation

/-- Literal block concatenation family over $\mathbb{Z}_q$ forming
$\mathbf{C}^m = \begin{bmatrix} \mathbf{A}^m \mid \mathbf{B}^m \\
\mathbf{A}^m \mid -\mathbf{B}^m \end{bmatrix}$ using additive negation $-\mathbf{B}^m$. -/
def mosccLiteralFamily (q M L₁ L₂ : ℕ)
    (A : Fin M → Matrix (Fin M) (Fin L₁) (ZMod q))
    (B : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)) :
    Fin M → Matrix (Fin (2 * M)) (Fin (L₁ + L₂)) (ZMod q) :=
  fun m ↦ Matrix.of fun r c ↦
    if hr : r.val < M then concatSeq (A m ⟨r.val, hr⟩) (B m ⟨r.val, hr⟩) c
    else concatSeq (A m ⟨r.val - M, by omega⟩) (negSeq (B m ⟨r.val - M, by omega⟩)) c

/-- Definitional formula for `mosccLiteralFamily`. -/
theorem mosccLiteralFamily_def (q M L₁ L₂ : ℕ)
    (A : Fin M → Matrix (Fin M) (Fin L₁) (ZMod q))
    (B : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)) :
    mosccLiteralFamily q M L₁ L₂ A B = fun m ↦ Matrix.of fun r c ↦
      if hr : r.val < M then concatSeq (A m ⟨r.val, hr⟩) (B m ⟨r.val, hr⟩) c
      else concatSeq (A m ⟨r.val - M, by omega⟩) (negSeq (B m ⟨r.val - M, by omega⟩)) c :=
  rfl

/-- Row evaluation of `mosccLiteralFamily`. -/
@[simp, grind =]
theorem mosccLiteralFamily_apply (q M L₁ L₂ : ℕ)
    (A : Fin M → Matrix (Fin M) (Fin L₁) (ZMod q))
    (B : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q))
    (m : Fin M) (r : Fin (2 * M)) :
    mosccLiteralFamily q M L₁ L₂ A B m r =
      if hr : r.val < M then concatSeq (A m ⟨r.val, hr⟩) (B m ⟨r.val, hr⟩)
      else concatSeq (A m ⟨r.val - M, by omega⟩) (negSeq (B m ⟨r.val - M, by omega⟩)) := by
  rw [mosccLiteralFamily_def]; ext c; simp only [Matrix.of_apply]; split_ifs <;> rfl

private def dftCCC1 (q : ℕ) : Fin q → Matrix (Fin q) (Fin 1) (ZMod q) :=
  fun m ↦ Matrix.of fun r _ ↦ ((m.val * r.val : ℕ) : ZMod q)

private lemma dftCCC1_isCCC (q : ℕ) (hq : 0 < q) : IsCCC q hq q 1 (dftCCC1 q) := by
  rw [isCCC_iff_forall]
  intro m₁ m₂ τ
  by_cases hτ : τ = 0
  · subst hτ
    rw [setCrossCorr_eq_sum_rows]
    have hrow : ∀ r : Fin q,
        seqCrossCorr q hq (dftCCC1 q m₁ r) (dftCCC1 q m₂ r) 0 =
          InformationTheory.rootOfUnity q hq
            ((((m₁.val : ℤ) - (m₂.val : ℤ) : ℤ) : ZMod q) * ((r.val : ℕ) : ZMod q)) :=
      fun r ↦ by
        rw [seqCrossCorr_zero, Fin.sum_univ_one]
        dsimp only [dftCCC1, Matrix.of_apply]; congr 1
        have hsub : (((m₁.val : ℕ) : ZMod q) - ((m₂.val : ℕ) : ZMod q)) =
            (((m₁.val : ℤ) - (m₂.val : ℤ) : ℤ) : ZMod q) := by push_cast; rfl
        rw [← hsub]; push_cast; ring
    simp_rw [hrow]
    by_cases hm : m₁ = m₂
    · subst hm; rw [ite_eq_left (by simp)]; simp
    · rw [ite_eq_right (fun h ↦ hm h.1)]
      have hq2 : 2 ≤ q := by have := m₁.isLt; have := m₂.isLt; omega
      refine @InformationTheory.sum_rootOfUnity_eq_zero q hq2 ((m₁.val : ℤ) - (m₂.val : ℤ)) ?_
      rintro ⟨k, hk⟩
      have hm1 := m₁.isLt; have hm2 := m₂.isLt
      have hk0 : k = 0 := by nlinarith
      subst hk0; simp only [mul_zero] at hk
      exact hm (Fin.ext (by omega))
  · rw [ite_eq_right (fun h ↦ hτ h.2)]
    exact setCrossCorr_eq_zero_of_le q hq _ _ (by simpa using Int.one_le_abs hτ)

private lemma concatSeq_one_zero {q : ℕ} (a b : Fin 1 → ZMod q) : concatSeq a b 0 = a 0 := rfl

private lemma concatSeq_one_one {q : ℕ} (a b : Fin 1 → ZMod q) : concatSeq a b 1 = b 0 := rfl

private lemma mosccLiteral_not_isMOCSS (q : ℕ) (hq : 1 < q) :
    ¬ IsMOCSS q (by omega) q (2 * q) 2
      (mosccLiteralFamily q q 1 1 (dftCCC1 q) (dftCCC1 q)) := by
  intro hMOCSS
  have h01 := (isMOCSS_iff_forall q (by omega) q (2 * q) 2 _).mp hMOCSS
    ⟨0, by omega⟩ ⟨0, by omega⟩ 1
  rw [ite_eq_right (by omega)] at h01
  have hentry : ∀ (r : Fin (2 * q)) (c : Fin 2),
      mosccLiteralFamily q q 1 1 (dftCCC1 q) (dftCCC1 q) ⟨0, by omega⟩ r c = 0 := by
    intro r c; rw [mosccLiteralFamily_apply]
    fin_cases c <;> split_ifs <;>
      simp [concatSeq_one_zero, concatSeq_one_one, dftCCC1, negSeq_apply]
  have hrow : ∀ r : Fin (2 * q),
      seqCrossCorr q (by omega)
        (mosccLiteralFamily q q 1 1 (dftCCC1 q) (dftCCC1 q) ⟨0, by omega⟩ r)
        (mosccLiteralFamily q q 1 1 (dftCCC1 q) (dftCCC1 q) ⟨0, by omega⟩ r) 1 = 1 := fun r ↦ by
    rw [seqCrossCorr_eq_ite, ite_eq_left (by omega), Fin.sum_univ_two]; simp [hentry]
  rw [setCrossCorr_eq_sum_rows] at h01
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h01
  exact Nat.cast_ne_zero.mpr (by omega) h01

/-- Counterexample refuting the literal additive-inverse formulation `mosccLiteralFamily` over
$\mathbb{Z}_2$: there exist binary $(2, 1)$-CCCs $\mathcal{A}, \mathcal{B}$ whose literal
block concatenation fails to be a $(2, 4, 2)$-MOCSS. -/
theorem mosccLiteral_q2_not_isMOCSS :
    ∃ A B : Fin 2 → Matrix (Fin 2) (Fin 1) (ZMod 2),
      IsCCC 2 (by omega) 2 1 A ∧ IsCCC 2 (by omega) 2 1 B ∧
        ¬ IsMOCSS 2 (by omega) 2 4 2 (mosccLiteralFamily 2 2 1 1 A B) :=
  ⟨dftCCC1 2, dftCCC1 2, dftCCC1_isCCC 2 (by omega), dftCCC1_isCCC 2 (by omega),
    mosccLiteral_not_isMOCSS 2 (by omega)⟩

/-- Counterexample refuting the literal additive-inverse formulation `mosccLiteralFamily` over
$\mathbb{Z}_3$: there exist ternary $(3, 1)$-CCCs $\mathcal{A}, \mathcal{B}$ whose literal
block concatenation fails to be a $(3, 6, 2)$-MOCSS. -/
theorem mosccLiteral_q3_not_isMOCSS :
    ∃ A B : Fin 3 → Matrix (Fin 3) (Fin 1) (ZMod 3),
      IsCCC 3 (by omega) 3 1 A ∧ IsCCC 3 (by omega) 3 1 B ∧
        ¬ IsMOCSS 3 (by omega) 3 6 2 (mosccLiteralFamily 3 3 1 1 A B) :=
  ⟨dftCCC1 3, dftCCC1 3, dftCCC1_isCCC 3 (by omega), dftCCC1_isCCC 3 (by omega),
    mosccLiteral_not_isMOCSS 3 (by omega)⟩

/-- Complex-valued block concatenation family forming
$\mathbf{C}^m = \begin{bmatrix} \mathbf{A}^m \mid \mathbf{B}^m \\
\mathbf{A}^m \mid -\mathbf{B}^m \end{bmatrix}$ over $\mathbb{C}$. -/
def mosccComplexFamily (M L₁ L₂ : ℕ)
    (A : Fin M → Matrix (Fin M) (Fin L₁) ℂ) (B : Fin M → Matrix (Fin M) (Fin L₂) ℂ) :
    Fin M → Matrix (Fin (2 * M)) (Fin (L₁ + L₂)) ℂ :=
  fun m ↦ Matrix.of fun r c ↦
    if hr : r.val < M then Fin.append (A m ⟨r.val, hr⟩) (B m ⟨r.val, hr⟩) c
    else Fin.append (A m ⟨r.val - M, by omega⟩) (-B m ⟨r.val - M, by omega⟩) c

/-- Definitional formula for `mosccComplexFamily`. -/
theorem mosccComplexFamily_def (M L₁ L₂ : ℕ)
    (A : Fin M → Matrix (Fin M) (Fin L₁) ℂ) (B : Fin M → Matrix (Fin M) (Fin L₂) ℂ) :
    mosccComplexFamily M L₁ L₂ A B = fun m ↦ Matrix.of fun r c ↦
      if hr : r.val < M then Fin.append (A m ⟨r.val, hr⟩) (B m ⟨r.val, hr⟩) c
      else Fin.append (A m ⟨r.val - M, by omega⟩) (-B m ⟨r.val - M, by omega⟩) c :=
  rfl

/-- Row evaluation of `mosccComplexFamily`. -/
@[simp, grind =]
theorem mosccComplexFamily_apply (M L₁ L₂ : ℕ)
    (A : Fin M → Matrix (Fin M) (Fin L₁) ℂ) (B : Fin M → Matrix (Fin M) (Fin L₂) ℂ)
    (m : Fin M) (r : Fin (2 * M)) :
    mosccComplexFamily M L₁ L₂ A B m r =
      if hr : r.val < M then Fin.append (A m ⟨r.val, hr⟩) (B m ⟨r.val, hr⟩)
      else Fin.append (A m ⟨r.val - M, by omega⟩) (-B m ⟨r.val - M, by omega⟩) := by
  rw [mosccComplexFamily_def]; ext c; simp only [Matrix.of_apply]; split_ifs <;> rfl

private def crossBlockComplex {L₁ L₂ : ℕ} (x : Fin L₁ → ℂ) (y : Fin L₂ → ℂ) (τ : ℤ) : ℂ :=
  ∑ u : Fin L₁, ∑ v : Fin L₂,
    if (u : ℤ) - ((L₁ : ℤ) + (v : ℤ)) = τ then x u * star (y v) else 0

private lemma aperiodicCrossCorr_append {L₁ L₂ : ℕ}
    (x₁ x₂ : Fin L₁ → ℂ) (y₁ y₂ : Fin L₂ → ℂ) (τ : ℤ) :
    InformationTheory.aperiodicCrossCorr (Fin.append x₁ y₁) (Fin.append x₂ y₂) τ =
      InformationTheory.aperiodicCrossCorr x₁ x₂ τ +
        InformationTheory.aperiodicCrossCorr y₁ y₂ τ +
        crossBlockComplex x₁ y₂ τ + star (crossBlockComplex x₂ y₁ (-τ)) := by
  simp only [InformationTheory.aperiodicCrossCorr_eq_sum_diffPairs, Finset.sum_filter,
    Fintype.sum_prod_type]
  rw [Fin.sum_univ_add]; simp_rw [Fin.sum_univ_add, Finset.sum_add_distrib]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  have h12 : (∑ u₁ : Fin L₁, ∑ v₂ : Fin L₂,
      if (u₁ : ℤ) - ↑(L₁ + v₂.val) = τ then x₁ u₁ * star (y₂ v₂) else 0) =
      crossBlockComplex x₁ y₂ τ := by simp only [crossBlockComplex, Nat.cast_add]
  have h22 : (∑ v₁ : Fin L₂, ∑ v₂ : Fin L₂,
      if ↑(L₁ + v₁.val) - ↑(L₁ + v₂.val) = τ then y₁ v₁ * star (y₂ v₂) else 0) =
      ∑ v₁ : Fin L₂, ∑ v₂ : Fin L₂,
        if (v₁ : ℤ) - (v₂ : ℤ) = τ then y₁ v₁ * star (y₂ v₂) else 0 :=
    Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ by
      by_cases h : (v₁ : ℤ) - (v₂ : ℤ) = τ
      · rw [ite_eq_left (by push_cast; omega), ite_eq_left h]
      · rw [ite_eq_right (by push_cast; omega), ite_eq_right h]
  have h21 : (∑ v₁ : Fin L₂, ∑ u₂ : Fin L₁,
      if ↑(L₁ + v₁.val) - (u₂ : ℤ) = τ then y₁ v₁ * star (x₂ u₂) else 0) =
      star (crossBlockComplex x₂ y₁ (-τ)) := by
    dsimp only [crossBlockComplex]; rw [Finset.sum_comm, star_sum]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_; rw [star_sum]
    refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
    by_cases h : (u₂ : ℤ) - ((L₁ : ℤ) + (v₁ : ℤ)) = -τ
    · rw [ite_eq_left (by push_cast; omega), ite_eq_left h, star_mul, star_star, mul_comm]
    · rw [ite_eq_right (by push_cast; omega), ite_eq_right h, star_zero]
  rw [h12, h22, h21]; ring

private lemma aperiodicCrossCorr_append_neg {L₁ L₂ : ℕ}
    (x₁ x₂ : Fin L₁ → ℂ) (y₁ y₂ : Fin L₂ → ℂ) (τ : ℤ) :
    InformationTheory.aperiodicCrossCorr (Fin.append x₁ y₁) (Fin.append x₂ y₂) τ +
      InformationTheory.aperiodicCrossCorr (Fin.append x₁ (-y₁)) (Fin.append x₂ (-y₂)) τ =
      2 * (InformationTheory.aperiodicCrossCorr x₁ x₂ τ +
        InformationTheory.aperiodicCrossCorr y₁ y₂ τ) := by
  rw [aperiodicCrossCorr_append x₁ x₂ y₁ y₂ τ, aperiodicCrossCorr_append x₁ x₂ (-y₁) (-y₂) τ]
  have h1 : InformationTheory.aperiodicCrossCorr (-y₁) (-y₂) τ =
      InformationTheory.aperiodicCrossCorr y₁ y₂ τ := by
    simp [InformationTheory.aperiodicCrossCorr_eq_sum_diffPairs]
  have h2 : ∀ (u : Fin L₁ → ℂ) (v : Fin L₂ → ℂ) (σ : ℤ),
      crossBlockComplex u (-v) σ = -crossBlockComplex u v σ := fun u v σ ↦ by
    dsimp only [crossBlockComplex]; simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [h1, h2 x₁ y₂ τ, h2 x₂ y₁ (-τ), star_neg]; ring

private lemma codeCrossCorr_mosccComplexFamily {M L₁ L₂ : ℕ}
    (A : Fin M → Matrix (Fin M) (Fin L₁) ℂ) (B : Fin M → Matrix (Fin M) (Fin L₂) ℂ)
    (m₁ m₂ : Fin M) (τ : ℤ) :
    InformationTheory.codeCrossCorr
        (mosccComplexFamily M L₁ L₂ A B m₁) (mosccComplexFamily M L₁ L₂ A B m₂) τ =
      2 * (InformationTheory.codeCrossCorr (A m₁) (A m₂) τ +
        InformationTheory.codeCrossCorr (B m₁) (B m₂) τ) := by
  rw [InformationTheory.codeCrossCorr_apply,
    ← (Fin.castOrderIso (two_mul M).symm).toEquiv.sum_comp, Fin.sum_univ_add]
  have htop : ∀ (m : Fin M) (r : Fin M),
      mosccComplexFamily M L₁ L₂ A B m ((Fin.castAdd M r).cast (two_mul M).symm) =
        Fin.append (A m r) (B m r) := fun m r ↦ by
    rw [mosccComplexFamily_apply, dite_eq_left (by simp)]; rfl
  have hbot : ∀ (m : Fin M) (r : Fin M),
      mosccComplexFamily M L₁ L₂ A B m ((Fin.natAdd M r).cast (two_mul M).symm) =
        Fin.append (A m r) (-B m r) := fun m r ↦ by
    rw [mosccComplexFamily_apply, dite_eq_right (by simp)]
    rw [show (⟨((Fin.natAdd M r).cast (two_mul M).symm).val - M, by omega⟩ : Fin M) = r from
      Fin.ext (by simp)]
  simp_rw [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, htop, hbot,
    ← Finset.sum_add_distrib, aperiodicCrossCorr_append_neg,
    ← Finset.mul_sum, Finset.sum_add_distrib, InformationTheory.codeCrossCorr_apply]

/-- Complex block concatenation of an $(M, M, L_1)$-CCC and an $(M, M, L_2)$-CCC yields a
complex $(M, 2 M, L_1 + L_2, L_1 + L_2)$-type-I ZCCS. -/
theorem mosccComplexFamily_isTypeIZCCS {M L₁ L₂ : ℕ}
    {A : Fin M → Matrix (Fin M) (Fin L₁) ℂ}
    (hA : InformationTheory.IsCompleteComplementaryCode M M L₁ A)
    {B : Fin M → Matrix (Fin M) (Fin L₂) ℂ}
    (hB : InformationTheory.IsCompleteComplementaryCode M M L₂ B) :
    InformationTheory.IsTypeIZCCS M (2 * M) (L₁ + L₂) (L₁ + L₂)
      (mosccComplexFamily M L₁ L₂ A B) := by
  rw [InformationTheory.isTypeIZCCS_def]
  rw [InformationTheory.isCompleteComplementaryCode_def] at hA hB
  refine ⟨fun s t ↦ ?_, fun s t τ h1 _ ↦ ?_⟩
  · rw [codeCrossCorr_mosccComplexFamily, hA.2 s t 0, hB.2 s t 0]
    by_cases hst : s = t <;> simp [hst]
    ring
  · have hne : ¬ (s = t ∧ τ = 0) := fun h ↦ by rw [h.2, abs_zero] at h1; omega
    rw [codeCrossCorr_mosccComplexFamily, hA.2 s t τ, hB.2 s t τ]
    by_cases hcond : s = t ∧ τ = 0
    · exact absurd hcond hne
    · simp [hcond]

/-- Repaired block concatenation family over $\mathbb{Z}_q$ forming
$\mathbf{C}^m = \begin{bmatrix} \mathbf{A}^m \mid \mathbf{B}^m \\
\mathbf{A}^m \mid \mathbf{B}^m \oplus (q / 2) \end{bmatrix}$ using half-alphabet phase
negation `halfShiftSeq q`. -/
def mosccHalfShiftFamily (q M L₁ L₂ : ℕ)
    (A : Fin M → Matrix (Fin M) (Fin L₁) (ZMod q))
    (B : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)) :
    Fin M → Matrix (Fin (2 * M)) (Fin (L₁ + L₂)) (ZMod q) :=
  fun m ↦ Matrix.of fun r c ↦
    if hr : r.val < M then concatSeq (A m ⟨r.val, hr⟩) (B m ⟨r.val, hr⟩) c
    else concatSeq (A m ⟨r.val - M, by omega⟩) (halfShiftSeq q (B m ⟨r.val - M, by omega⟩)) c

/-- Definitional formula for `mosccHalfShiftFamily`. -/
theorem mosccHalfShiftFamily_def (q M L₁ L₂ : ℕ)
    (A : Fin M → Matrix (Fin M) (Fin L₁) (ZMod q))
    (B : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)) :
    mosccHalfShiftFamily q M L₁ L₂ A B = fun m ↦ Matrix.of fun r c ↦
      if hr : r.val < M then concatSeq (A m ⟨r.val, hr⟩) (B m ⟨r.val, hr⟩) c
      else concatSeq (A m ⟨r.val - M, by omega⟩) (halfShiftSeq q (B m ⟨r.val - M, by omega⟩)) c :=
  rfl

/-- Row evaluation of `mosccHalfShiftFamily`. -/
@[simp, grind =]
theorem mosccHalfShiftFamily_apply (q M L₁ L₂ : ℕ)
    (A : Fin M → Matrix (Fin M) (Fin L₁) (ZMod q))
    (B : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)) (m : Fin M) (r : Fin (2 * M)) :
    mosccHalfShiftFamily q M L₁ L₂ A B m r =
      if hr : r.val < M then concatSeq (A m ⟨r.val, hr⟩) (B m ⟨r.val, hr⟩)
      else concatSeq (A m ⟨r.val - M, by omega⟩) (halfShiftSeq q (B m ⟨r.val - M, by omega⟩)) := by
  rw [mosccHalfShiftFamily_def]; ext c; simp only [Matrix.of_apply]; split_ifs <;> rfl

/-- Repaired block concatenation construction over $\mathbb{Z}_q$ ($2 \mid q$): combining an
$(M, L_1)$-CCC and an $(M, L_2)$-CCC via half-alphabet phase negation produces an
$(M, 2 M, L_1 + L_2)$-MOCSS for all $M, L_1, L_2 \in \mathbb{N}$. -/
theorem mosccHalfShiftFamily_isMOCSS (q : ℕ) (hq : 0 < q) (heven : 2 ∣ q) {M L₁ L₂ : ℕ}
    {A : Fin M → Matrix (Fin M) (Fin L₁) (ZMod q)} (hA : IsCCC q hq M L₁ A)
    {B : Fin M → Matrix (Fin M) (Fin L₂) (ZMod q)} (hB : IsCCC q hq M L₂ B) :
    IsMOCSS q hq M (2 * M) (L₁ + L₂) (mosccHalfShiftFamily q M L₁ L₂ A B) := by
  rw [isMOCSS_iff_forall]
  intro m₁ m₂ τ
  let Ac : Fin M → Matrix (Fin M) (Fin L₁) ℂ := fun m ↦ codeChar q hq (A m)
  let Bc : Fin M → Matrix (Fin M) (Fin L₂) ℂ := fun m ↦ codeChar q hq (B m)
  have hchar : ∀ m : Fin M,
      codeChar q hq (mosccHalfShiftFamily q M L₁ L₂ A B m) =
        mosccComplexFamily M L₁ L₂ Ac Bc m := fun m ↦ by
    ext r c
    rw [codeChar_apply, mosccHalfShiftFamily_apply, mosccComplexFamily_def]
    dsimp only [Matrix.of_apply, Ac, Bc]
    rcases lt_or_ge r.val M with hr | hr
    · rw [dite_eq_left hr, dite_eq_left hr]
      obtain ⟨c₁ | c₂, rfl⟩ := finSumFinEquiv.surjective c <;>
        simp [concatSeq_castAdd, concatSeq_natAdd, codeChar_apply]
    · have hnot : ¬ r.val < M := not_lt.mpr hr
      rw [dite_eq_right hnot, dite_eq_right hnot]
      obtain ⟨c₁ | c₂, rfl⟩ := finSumFinEquiv.surjective c
      · simp [concatSeq_castAdd, codeChar_apply]
      · simp [concatSeq_natAdd, halfShiftSeq_apply, codeChar_apply, rootOfUnity_add_half hq heven]
  rw [setCrossCorr_def, hchar m₁, hchar m₂, codeCrossCorr_mosccComplexFamily]
  have hAc := (isCCC_iff_isCompleteComplementaryCode q hq M L₁ A).mp hA
  have hBc := (isCCC_iff_isCompleteComplementaryCode q hq M L₂ B).mp hB
  rw [InformationTheory.isCompleteComplementaryCode_def] at hAc hBc
  rw [hAc.2 m₁ m₂ (-τ), hBc.2 m₁ m₂ (-τ)]
  by_cases h1 : m₁ = m₂ <;> by_cases h2 : τ = 0 <;> simp [h1, h2]
  ring

/-- Canonical binary $(2, 1)$-CCC over $\mathbb{Z}_2$. -/
def binaryCCC2x1 : Fin 2 → Matrix (Fin 2) (Fin 1) (ZMod 2) :=
  fun m ↦ Matrix.of fun r _ ↦ ((m.val * r.val : ℕ) : ZMod 2)

private def binaryCCC2x1Bool : Fin 2 → Fin 2 → Fin 1 → Bool :=
  fun m r _ ↦ m.val == 0 || r.val == 0

/-- Verification that `binaryCCC2x1` is a valid binary $(2, 1)$-CCC. -/
theorem binaryCCC2x1_isCCC : IsCCC 2 (by omega) 2 1 binaryCCC2x1 :=
  isCCC_two_of_bool binaryCCC2x1 binaryCCC2x1Bool
    (fun m r c ↦ by fin_cases m <;> fin_cases r <;> fin_cases c <;> decide) (by decide)

/-- Canonical binary $(2, 10)$-CCC constructed from the length-$10$ binary Golay complementary
pair $([0, 1, 1, 0, 1, 0, 0, 0, 0, 0], [1, 0, 1, 0, 0, 0, 1, 1, 0, 0])$ and its reversed mate. -/
def binaryCCC2x10 : Fin 2 → Matrix (Fin 2) (Fin 10) (ZMod 2)
  | ⟨0, _⟩ => Matrix.of fun r i ↦
      if r.val = 0 then (![0, 1, 1, 0, 1, 0, 0, 0, 0, 0] : Fin 10 → ZMod 2) i
      else (![1, 0, 1, 0, 0, 0, 1, 1, 0, 0] : Fin 10 → ZMod 2) i
  | ⟨1, _⟩ => Matrix.of fun r i ↦
      if r.val = 0 then (![1, 0, 1, 0, 0, 0, 1, 1, 0, 0] : Fin 10 → ZMod 2) ⟨9 - i.val, by omega⟩
      else (![0, 1, 1, 0, 1, 0, 0, 0, 0, 0] : Fin 10 → ZMod 2) ⟨9 - i.val, by omega⟩ + 1

private def binaryCCC2x10Bool : Fin 2 → Fin 2 → Fin 10 → Bool
  | ⟨0, _⟩, r, i => if r.val == 0 then
      ![true, false, false, true, false, true, true, true, true, true] i
    else ![false, true, false, true, true, true, false, false, true, true] i
  | ⟨1, _⟩, r, i => if r.val == 0 then
      ![false, true, false, true, true, true, false, false, true, true] ⟨9 - i.val, by omega⟩
    else !(![true, false, false, true, false, true, true, true, true, true] ⟨9 - i.val, by omega⟩)

/-- Verification that `binaryCCC2x10` is a valid binary $(2, 10)$-CCC. -/
theorem binaryCCC2x10_isCCC : IsCCC 2 (by omega) 2 10 binaryCCC2x10 :=
  isCCC_two_of_bool binaryCCC2x10 binaryCCC2x10Bool
    (fun m r c ↦ by fin_cases m <;> fin_cases r <;> fin_cases c <;> decide) (by decide)
/-- Concrete binary $(2, 4, 11)$-MOCSS witness constructed by applying `mosccHalfShiftFamily` to
`binaryCCC2x1` and `binaryCCC2x10`. -/
theorem binaryMOCSS_2_4_11_isMOCSS : IsMOCSS 2 (by omega) 2 4 11
    (mosccHalfShiftFamily 2 2 1 10 binaryCCC2x1 binaryCCC2x10) :=
  mosccHalfShiftFamily_isMOCSS 2 (by omega) dvd_rfl binaryCCC2x1_isCCC binaryCCC2x10_isCCC
end MOSCCConcatenation
end Papers.arxiv_2105_10147
