module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Habibul Islam, Edgar Martínez-Moro, and Om Prakash, "Cyclic codes over a non-chain ring
R_{e,q} and their application to LCD codes", arXiv:2106.07962 (v1),
https://arxiv.org/abs/2106.07962. Original paper copyright (c) 2021 Habibul Islam, Edgar
Martínez-Moro, and Om Prakash, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2106_07962.LCDCodes
public import Papers.arxiv_2106_07962.ParityCheckDist

/-!
# Concrete Free and Non-Free LCD Cyclic Codes (Examples 5–7, Remark 1, Table 3)

Formal verification of a concrete free LCD cyclic witness (`main.tex:488`), Examples 5–7
(`main.tex:489-530`, with repaired $x^3 - 1$ factorization in Example 6), Remark 1
(`main.tex:532-537`), and all ten non-free LCD rows of Table 3 (`main.tex:708-743`, including
repaired Row 6 length $n = 6$ giving $[12, 8, 4]$ and MDS certifications for Rows 1 and 5) of
Islam, Martínez-Moro, and Prakash (`arXiv:2106.07962v1`).

## Main declarations

- `Papers.arxiv_2106_07962.free_lcd_concrete_witness`: concrete free LCD cyclic code over
  $R_{2,5}$ of length $4$ and rank $3$ with $[8, 6, 2]$ LCD Gray image (`main.tex:488`).
- `Papers.arxiv_2106_07962.example5`: non-free LCD cyclic code over $R_{2,5}$ of length $6$
  with $[12, 8, 4]$ LCD Gray image (`main.tex:489-502`).
- `Papers.arxiv_2106_07962.example6`: non-free LCD cyclic code over $R_{3,7}$ of length $3$
  with repaired $g_3 = (x+3)(x+5) = x^2 + x + 1$ and $[9, 6, 3]$ LCD Gray image certified via
  `ParityCheckDist` (`main.tex:505-519`).
- `Papers.arxiv_2106_07962.example7_matrix_setup`,
  `Papers.arxiv_2106_07962.example7_nonfree_lcd`: generic $e = 2$ non-free LCD setup with
  $M = \begin{psmallmatrix} 1 & -1 \\ 1 & 1 \end{psmallmatrix}$ (`main.tex:521-530`).
- `Papers.arxiv_2106_07962.table3_row1` – `Papers.arxiv_2106_07962.table3_row10`: all ten
  rows of Table 3 (`main.tex:720-738`), with `TauCeti.IsMDS` on Rows 1 and 5 and repaired length
  $n = 6$ on Row 6.
- `Papers.arxiv_2106_07962.remark1_part1`, `Papers.arxiv_2106_07962.remark1_part2`:
  decreasing-coefficient polynomial notation and true Singleton-gap equations (`main.tex:532-537`;
  see `Errata.erratum_remark1_part2_gaps` for the overstated remaining-codes claim).
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2106_07962

local instance instFactPrimeThreeLCD : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeFiveLCD : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSevenLCD : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Private computable mirror checkers, reflection lemmas, and Table 3 orchestrators -/

private def shiftStepMirror {R : Type*} [Ring R] {d : ℕ} (t r : Fin d → R) : Fin d → R :=
  fun l ↦ if hd : 0 < d then
    (if l.1 = 0 then 0 else r ⟨l.1 - 1, by omega⟩) - r ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ * t l
  else 0

private def remCoeffMirror {R : Type*} [Ring R] {d : ℕ} (t : Fin d → R) : ℕ → (Fin d → R)
  | 0 => fun l ↦ if l.1 = 0 then 1 else 0
  | k + 1 => shiftStepMirror t (remCoeffMirror t k)

private lemma polyRemCoeff_eq_mirror {R : Type*} [Ring R] {d : ℕ} (t : Fin d → R) (k : ℕ) :
    polyRemCoeff t k = remCoeffMirror t k := by
  induction k with
  | zero => ext l; simp [remCoeffMirror]
  | succ k ih =>
    ext l; rw [polyRemCoeff_succ, polyShiftStep_apply, ih]
    simp [remCoeffMirror, shiftStepMirror, Fin.pos l]

private def noBinCheckMirror {R : Type*} [Ring R] [DecidableEq R] (n : ℕ) {d : ℕ}
    (t : Fin d → R) : Bool :=
  (List.range n).all fun k ↦
    if k = 0 then true
    else (List.finRange d).any fun l : Fin d ↦ (l.1 != 0) && (remCoeffMirror t k l != 0)

private lemma noBinomialDvdCheck_of_mirror {R : Type*} [Ring R] [DecidableEq R] (n : ℕ)
    {d : ℕ} (t : Fin d → R) (h : noBinCheckMirror n t = true) :
    noBinomialDvdCheck n t = true := by
  rw [noBinomialDvdCheck_def]
  simpa only [noBinCheckMirror, polyRemCoeff_eq_mirror] using h

private def noTriPairMirror {R : Type*} [Ring R] [DecidableEq R] {d : ℕ} (t : Fin d → R)
    (i j : ℕ) : Bool :=
  let r₁ := remCoeffMirror t i; let r₂ := remCoeffMirror t j
  ((List.finRange d).filter fun m : Fin d ↦ (m.1 != 0) && (r₁ m != 0)).all fun m : Fin d ↦
    ((List.finRange d).any fun k : Fin d ↦ (k.1 != 0) && (r₁ m * r₂ k != r₂ m * r₁ k)) ||
    (r₁ m * r₂ ⟨0, Fin.pos m⟩ == r₂ m * r₁ ⟨0, Fin.pos m⟩)

private def noTriRangeMirror {R : Type*} [Ring R] [DecidableEq R] (n lo hi : ℕ) {d : ℕ}
    (t : Fin d → R) : Bool :=
  (List.range (hi - lo)).all fun δ ↦
    let i := lo + δ
    if i = 0 then true
    else (List.range (n - (i + 1))).all fun ε ↦ noTriPairMirror t i (i + 1 + ε)

private lemma noTrinomialRangeCheck_eq_mirror {R : Type*} [Ring R] [DecidableEq R]
    (n lo hi : ℕ) {d : ℕ} (t : Fin d → R) :
    noTrinomialRangeCheck n lo hi t = noTriRangeMirror n lo hi t := by
  rw [noTrinomialRangeCheck_def]
  simp only [noTriRangeMirror, noTriPairMirror, noTrinomialPairAt_def, polyRemCoeff_eq_mirror]

private lemma noTriRangeMirror_append {R : Type*} [Ring R] [DecidableEq R] {n a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) {d : ℕ} (t : Fin d → R)
    (h1 : noTriRangeMirror n a b t = true) (h2 : noTriRangeMirror n b c t = true) :
    noTriRangeMirror n a c t = true := by
  simp only [noTriRangeMirror, List.all_eq_true, List.mem_range] at h1 h2 ⊢
  intro δ hδ; by_cases hlt : a + δ < b
  · exact h1 δ (by omega)
  · have h := h2 (a + δ - b) (by omega)
    rwa [show b + (a + δ - b) = a + δ by omega] at h

private lemma dvd_X_pow_sub_one_iff_mirror {R : Type*} [CommRing R] [Nontrivial R]
    [DecidableEq R] {n : ℕ} {L : List R} [NeZero L.length] (t : Fin L.length → R)
    (ht : ∀ l : Fin L.length, t l = (polyFromDesc ((1 : R) :: L)).coeff l) :
    polyFromDesc ((1 : R) :: L) ∣ X ^ n - 1 ↔
      ((List.finRange L.length).all fun l : Fin L.length ↦
        remCoeffMirror t n l == if l.1 = 0 then (1 : R) else 0) = true := by
  set g := polyFromDesc ((1 : R) :: L)
  have hmon := monic_polyFromDesc_cons_one L
  have hdeg := natDegree_polyFromDesc_cons (one_ne_zero : (1 : R) ≠ 0) L
  have hsum_iff : (∑ l : Fin L.length, C (polyRemCoeff t n l) * X ^ (l : ℕ) = 1) ↔
      ((List.finRange L.length).all fun l : Fin L.length ↦
        remCoeffMirror t n l == if l.1 = 0 then (1 : R) else 0) = true := by
    rw [List.all_eq_true]; refine ⟨fun heq l _ ↦ ?_, fun hall ↦ ?_⟩
    · have hcl := congrArg (fun p : R[X] ↦ p.coeff (l : ℕ)) heq
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem l (Finset.mem_univ l)] at hcl
      · simp only [coeff_C_mul_X_pow, ↓reduceIte, Polynomial.coeff_one,
          polyRemCoeff_eq_mirror] at hcl; simp [hcl]
      · exact fun m _ hml ↦ by
          rw [coeff_C_mul_X_pow, ite_eq_right_iff]; exact fun h ↦ absurd (Fin.ext h.symm) hml
    · have hc : ∀ l : Fin L.length, polyRemCoeff t n l = if l.1 = 0 then 1 else 0 := fun l ↦ by
        simpa [polyRemCoeff_eq_mirror] using hall l (List.mem_finRange l)
      rw [Finset.sum_eq_single_of_mem ⟨0, NeZero.pos L.length⟩ (Finset.mem_univ _)]
      · simp [hc 0]
      · exact fun l _ hl0 ↦ by simp [hc l, show (l : ℕ) ≠ 0 from fun h ↦ hl0 (Fin.ext h)]
  refine ⟨?_, fun hchk ↦ (hsum_iff.mpr hchk) ▸ dvd_X_pow_sub_sum_polyRemCoeff hmon hdeg t ht n⟩
  rintro ⟨q, hq⟩; rw [← hsum_iff, ← modByMonic_X_pow_eq_sum_polyRemCoeff hmon hdeg t ht n]
  have hdeg1 : (1 : R[X]).degree < g.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
    exact WithBot.coe_lt_coe.mpr (NeZero.pos L.length)
  exact (Polynomial.div_modByMonic_unique q 1 hmon ⟨by linear_combination -hq, hdeg1⟩).2

private lemma isSelfReciprocalPoly_polyFromDesc_cons_one {F : Type*} [Field F] [DecidableEq F]
    (L : List F) (hc0 : (((1 : F) :: L).reverse[0]?).getD 0 ≠ 0)
    (hcheck : ((List.range (L.length + 1)).all fun m ↦
      (((1 : F) :: L).reverse[L.length - m]?).getD 0 ==
        (((1 : F) :: L).reverse[0]?).getD 0 *
          (((1 : F) :: L).reverse[m]?).getD 0) = true) :
    (polyFromDesc ((1 : F) :: L)).IsSelfReciprocalPoly := by
  set g : F[X] := polyFromDesc ((1 : F) :: L)
  have hmon := monic_polyFromDesc_cons_one L
  have hdeg : g.natDegree = L.length := natDegree_polyFromDesc_cons one_ne_zero L
  have hg0 : g.coeff 0 = (((1 : F) :: L).reverse[0]?).getD 0 := coeff_polyFromDesc _ 0
  rw [Polynomial.isSelfReciprocalPoly_iff_reverse_eq_of_monic hmon]
  refine ⟨hg0 ▸ hc0, ?_⟩; rw [List.all_eq_true] at hcheck; ext m
  by_cases hm : m ≤ L.length
  · have hm_mem := beq_iff_eq.mp (hcheck m (List.mem_range.mpr (Nat.lt_succ_of_le hm)))
    rw [Polynomial.coeff_reverse, hdeg, revAt_le hm, coeff_C_mul, hg0,
      coeff_polyFromDesc, coeff_polyFromDesc, hm_mem]
  · have hrev_deg : g.reverse.natDegree ≤ L.length :=
      (Polynomial.reverse_natDegree g).trans_le ((Nat.sub_le _ _).trans_eq hdeg)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.reverse.natDegree < m),
      coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < m),
      mul_zero]

private lemma reverse_polyFromDesc_reverse {R : Type*} [Semiring R] {L : List R}
    (hne : L ≠ []) (hlast : L.getLast hne ≠ 0) :
    (polyFromDesc L.reverse).reverse = polyFromDesc L := by
  have hrev_eq : L.reverse = L.getLast hne :: L.dropLast.reverse := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]; simp
  have hcons : ∀ {a : R} (_ : a ≠ 0) (M : List R),
      (polyFromDesc (a :: M)).reverse = polyFromDesc (a :: M).reverse := fun {a} ha M ↦ by
    ext k; rw [Polynomial.coeff_reverse, natDegree_polyFromDesc_cons ha M, coeff_polyFromDesc,
      coeff_polyFromDesc, List.reverse_reverse]
    by_cases hk : k ≤ M.length
    · rw [Polynomial.revAt_le hk, List.getElem?_eq_getElem (by simp),
        List.getElem?_eq_getElem (by simp; omega), Option.getD_some, Option.getD_some,
        List.getElem_reverse]; congr 1; simp; omega
    · rw [show revAt M.length k = k from ite_eq_right_iff.mpr fun h ↦ absurd h hk,
        List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rw [hrev_eq, hcons hlast, ← hrev_eq, List.reverse_reverse]

private lemma dvd_X_pow_sub_one_of_root {F : Type*} [Field F] (n : ℕ) (a : F)
    (hroot : (-a) ^ n = 1) : (X + C a : F[X]) ∣ X ^ n - 1 := by
  rw [show (X + C a : F[X]) = X - C (-a) by rw [map_neg, sub_neg_eq_add],
    dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, hroot, sub_self]

private lemma polyToCodeword_polyFromDesc_eq {R : Type*} [Semiring R] (n : ℕ) (L : List R)
    (v : Fin n → R) (hv : ∀ j : Fin n, (L.reverse[j.1]?).getD 0 = v j) :
    TauCeti.polyToCodeword n (polyFromDesc L) = v := by
  ext j; rw [TauCeti.polyToCodeword_apply, coeff_polyFromDesc, hv j]

private lemma degree_polyFromDesc_lt {R : Type*} [Semiring R] {n : ℕ} {a : R} (ha : a ≠ 0)
    (L : List R) (hlen : L.length < n) : (polyFromDesc (a :: L)).degree < (n : WithBot ℕ) :=
  Polynomial.degree_le_natDegree.trans_lt
    (Nat.cast_lt.mpr ((natDegree_polyFromDesc_cons ha L).symm ▸ hlen))

private lemma ringRCrtEquiv_crtPair {F : Type*} [Field F] {e : ℕ} [NeZero e]
    (α : Fin e → F) (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (c : Fin e → F) :
    ringRCrtEquiv α hα hroots
      (∑ i : Fin e, algebraMap F (RingR F e) (c i) * crtIdempotent α i) = c := by
  ext i; simp [Finset.sum_apply]

private lemma crtPair_mem_and_ne_zero {F : Type*} [Field F] {e n : ℕ} [NeZero e]
    (α : Fin e → F) (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    {M : Matrix (Fin e) (Fin e) F} (hM : IsUnit M)
    (comp : Fin e → TauCeti.LinearCode F (Fin n)) (s : Fin e → Fin n → F)
    (hs : ∀ i : Fin e, s i ∈ comp i) (hne : ∃ i : Fin e, s i ≠ 0) :
    let v : Fin n → RingR F e := fun j ↦
      ∑ i : Fin e, algebraMap F (RingR F e) (s i j) * crtIdempotent α i
    v ∈ directSumRingCode α hα hroots comp ∧ grayMap α hα hroots M n v ≠ 0 := by
  intro v; refine ⟨(mem_directSumRingCode_iff_exists _ _ _ _ _).mpr ⟨s, hs, rfl⟩, fun h0 ↦ ?_⟩
  have hv0 : v = 0 := (grayMap_bijective α hα hroots hM n).injective (h0.trans (map_zero _).symm)
  obtain ⟨i, hi⟩ := hne; apply hi; ext j
  simpa [v] using congrArg (fun r ↦ ringRCrtEquiv α hα hroots r i) (congrFun hv0 j)

private lemma hammingNorm_polyToCodeword_X_add_C {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) {a : F} (ha : a ≠ 0) :
    TauCeti.polyToCodeword n (X + C a) ∈ TauCeti.cyclicCodeOfGenPoly n (X + C a) ∧
      TauCeti.polyToCodeword n (X + C a) ≠ 0 ∧
      hammingNorm (TauCeti.polyToCodeword n (X + C a)) = 2 := by
  set s := TauCeti.polyToCodeword n (X + C a)
  have hdeg : (X + C a : F[X]).degree < (n : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by rw [natDegree_X_add_C]; omega))
  have hs1 : s ⟨1, by omega⟩ = 1 := by simp [s, TauCeti.polyToCodeword_apply]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ s j ≠ 0) =
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, s, TauCeti.polyToCodeword_apply, Fin.ext_iff]
    by_cases hj0 : (j : ℕ) = 0; · simp [hj0, ha]
    · by_cases hj1 : (j : ℕ) = 1 <;> simp [coeff_X, coeff_C, hj0, hj1, Ne.symm]
  exact ⟨TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg dvd_rfl,
    fun h ↦ one_ne_zero (hs1 ▸ congrFun h ⟨1, by omega⟩), by
      change (Finset.univ.filter fun j : Fin n ↦ s j ≠ 0).card = 2
      rw [hfilt, Finset.card_pair (fun h ↦ by simp [Fin.ext_iff] at h)]⟩

private lemma le_hammingMinDist_linearCode_iff {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {E : TauCeti.LinearCode F ι} (hE : E ≠ ⊥) {d : ℕ} :
    d ≤ (E : Set (ι → F)).hammingMinDist ↔ ∀ x ∈ E, x ≠ 0 → d ≤ hammingNorm x :=
  Set.le_hammingMinDist_iff_hammingNorm (E := E.toAddSubgroup) fun h ↦
    hE (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp h x)

private lemma vec2_map {α β : Type*} (f : α → β) (a b : α) :
    ![f a, f b] = fun i : Fin 2 ↦ f (![a, b] i) :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma isCyclicCode_directSum_cyclic_e2 {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    TauCeti.IsCyclicCode (directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂]) := by
  rw [vec2_map (TauCeti.cyclicCodeOfGenPoly n) g₁ g₂]
  exact isCyclicCode_directSum_cyclic α hα hroots ![g₁, g₂] fun i ↦ by fin_cases i <;> assumption

private lemma isLCD_directSum_cyclic_e2_of_coprime {F : Type*} [Field F] [Fintype F]
    {n : ℕ} [NeZero n] (hnq : Nat.Coprime n (Fintype.card F)) (α : Fin 2 → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F)) {g₁ g₂ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) (hsr₁ : g₁.IsSelfReciprocalPoly)
    (hg₂ : g₂ ∣ X ^ n - 1) (hsr₂ : g₂.IsSelfReciprocalPoly) :
    Submodule.IsLCD (grayImage α hα hroots M (directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂])) := by
  rw [vec2_map (TauCeti.cyclicCodeOfGenPoly n) g₁ g₂]
  exact isLCD_directSum_cyclic_of_coprime hnq α hα hroots hγ hM ![g₁, g₂] fun i ↦ by
    fin_cases i <;> exact ⟨‹_›, ‹_›⟩

private lemma noTri_split3 {R : Type*} [Ring R] [DecidableEq R] {n : ℕ} (a b : ℕ)
    {d : ℕ} (t : Fin d → R) (h1 : noTriRangeMirror n 1 a t = true)
    (h2 : noTriRangeMirror n a b t = true) (h3 : noTriRangeMirror n b n t = true)
    (ha : 1 ≤ a := by omega) (hab : a ≤ b := by omega) (hbn : b ≤ n := by omega) :
    noTriRangeMirror n 1 n t = true :=
  noTriRangeMirror_append ha (hab.trans hbn) t h1 (noTriRangeMirror_append hab hbn t h2 h3)

private lemma noTri_split6 {R : Type*} [Ring R] [DecidableEq R] {n : ℕ} (a b c d₁ e₁ : ℕ)
    {d : ℕ} (t : Fin d → R) (h1 : noTriRangeMirror n 1 a t = true)
    (h2 : noTriRangeMirror n a b t = true) (h3 : noTriRangeMirror n b c t = true)
    (h4 : noTriRangeMirror n c d₁ t = true) (h5 : noTriRangeMirror n d₁ e₁ t = true)
    (h6 : noTriRangeMirror n e₁ n t = true) (ha : 1 ≤ a := by omega) (hab : a ≤ b := by omega)
    (hbc : b ≤ c := by omega) (hcd : c ≤ d₁ := by omega) (hde : d₁ ≤ e₁ := by omega)
    (hen : e₁ ≤ n := by omega) : noTriRangeMirror n 1 n t = true :=
  noTriRangeMirror_append ha (by omega) t h1 (noTriRangeMirror_append hab (by omega) t h2
    (noTriRangeMirror_append hbc (by omega) t h3 (noTriRangeMirror_append hcd (by omega) t h4
      (noTriRangeMirror_append hde hen t h5 h6))))

/-! ### Example 7 matrix & general non-free LCD setup (`main.tex:521-530`) -/

/-- **Example 7 matrix setup (`main.tex:521-530`)**: over any field $F$ with $2 \neq 0$, the
matrix $M = \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$ satisfies $M M^T = 2 I_2$, is
invertible ($M \in GL_2(F)$), and has all four entries nonzero. -/
theorem example7_matrix_setup {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![1, -1], ![1, 1]]
    IsUnit M ∧ M * Mᵀ = (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) ∧
      M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0 := by
  intro M
  have hMMT : M * Mᵀ = (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  exact ⟨isUnit_of_mul_transpose_eq_smul h2 hMMT, hMMT,
    one_ne_zero, neg_ne_zero.mpr one_ne_zero, one_ne_zero, one_ne_zero⟩

/-- **Example 7 general setup (`main.tex:521-530`)**: for any finite field $\mathbb{F}_q$ with
$2 \neq 0$, length $n \ge 1$ coprime to $q$, and self-reciprocal factors $g_1, g_2 \mid x^n - 1$
of distinct degrees, the code $\mathcal{C} = \langle \mu_1 g_1 + \mu_2 g_2\rangle$ over
$R_{2,q}$ is cyclic, LCD, and non-free, and its Gray image under
$M = \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$ is LCD of dimension $(n - \deg g_1) +
(n - \deg g_2)$. -/
theorem example7_nonfree_lcd {F : Type*} [Field F] [Fintype F] {n : ℕ} [NeZero n]
    (h2 : (2 : F) ≠ 0) (hnq : Nat.Coprime n (Fintype.card F)) {g₁ g₂ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) (hsr₁ : g₁.IsSelfReciprocalPoly)
    (hg₂ : g₂ ∣ X ^ n - 1) (hsr₂ : g₂.IsSelfReciprocalPoly)
    (hdeg : g₁.natDegree ≠ g₂.natDegree) :
    let α : Fin 2 → F := twoRoots F
    have hα : Function.Injective α := twoRoots_injective h2
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two F
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![1, -1], ![1, 1]]
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂]
    IsUnit M ∧ M * Mᵀ = (2 : F) • (1 : Matrix (Fin 2) (Fin 2) F) ∧
      TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR F 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank F (grayImage α hα hroots M code) =
        (n - g₁.natDegree) + (n - g₂.natDegree) := by
  intro α hα hroots M code
  obtain ⟨hunit, hMMT, -, -, -, -⟩ := example7_matrix_setup h2
  have hlcd_img :=
    isLCD_directSum_cyclic_e2_of_coprime hnq α hα hroots h2 hMMT hg₁ hsr₁ hg₂ hsr₂
  have hcode_eq : code =
      TauCeti.cyclicCodeOfGenPoly n ((polyRingRCrtEquiv α hα hroots).symm ![g₁, g₂]) := by
    rw [cyclicCodeOfGenPoly_ringR_eq_directSumRingCode, ← vec2_map]
  have hnf : ¬ Module.Free (RingR F 2) code := hcode_eq ▸
    theorem_10_part2_nonfree α hα hroots ![g₁, g₂]
      (fun i ↦ by fin_cases i <;> assumption) ⟨0, 1, hdeg⟩
  exact ⟨hunit, hMMT, isCyclicCode_directSum_cyclic_e2 α hα hroots hg₁ hg₂,
    (theorem_9_isLCD_grayImage_iff α hα hroots h2 hMMT code).mpr hlcd_img,
    hnf, hlcd_img, finrank_grayImage_directSum_cyclic_e2 α hα hroots hunit hg₁ hg₂⟩

/-! ### Private Table 3 orchestrators -/

private lemma table3_mds_row (q n N k d : ℕ) [Fact (Nat.Prime q)] [NeZero n]
    (L₁ L₂ Lh₁ Lh₂ : List (ZMod q))
    (hgh₁ : polyFromDesc ((1 : ZMod q) :: L₁) * polyFromDesc Lh₁.reverse = X ^ n - 1)
    (hgh₂ : polyFromDesc ((1 : ZMod q) :: L₂) * polyFromDesc Lh₂.reverse = X ^ n - 1)
    (hsr₁ : (polyFromDesc ((1 : ZMod q) :: L₁)).IsSelfReciprocalPoly)
    (hsr₂ : (polyFromDesc ((1 : ZMod q) :: L₂)).IsSelfReciprocalPoly)
    (hq_odd : q ≠ 2 := by decide) (hdivq : 2 ∣ Fintype.card (ZMod q) - 1 := by decide)
    (hnq : Nat.Coprime n (Fintype.card (ZMod q)) := by decide) (hN : 2 * n = N := by decide)
    (hk_pos : 0 < k := by decide) (hd_eq : N - k + 1 = d := by decide)
    (h2q : (2 : ZMod q) ≠ 0 := by decide) (hne₁ : Lh₁ ≠ [] := by decide)
    (hl₁ : Lh₁.getLast hne₁ ≠ 0 := by decide) (hne₂ : Lh₂ ≠ [] := by decide)
    (hl₂ : Lh₂.getLast hne₂ ≠ 0 := by decide) (hdeg_ne : L₁.length ≠ L₂.length := by decide)
    (hk_eq : (n - L₁.length) + (n - L₂.length) = k := by decide)
    (hcheck : checkIncreasingFrom (flatGrayParityMatrix2
      (Matrix.of ![![1, -1], ![1, 1]] : Matrix (Fin 2) (Fin 2) (ZMod q))
      (shiftMatrixFromDesc n L₁.length Lh₁) (shiftMatrixFromDesc n L₂.length Lh₂))
      (N - k) 0 [] = true := by decide) :
    let α : Fin 2 → ZMod q := twoRoots (ZMod q)
    have hα : Function.Injective α := twoRoots_injective h2q
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod q)
    let M : Matrix (Fin 2) (Fin 2) (ZMod q) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod q)[X] := polyFromDesc ((1 : ZMod q) :: L₁)
    let g₂ : (ZMod q)[X] := polyFromDesc ((1 : ZMod q) :: L₂)
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂]
    Nat.Prime q ∧ q ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod q) - 1 ∧
      Nat.Coprime n (Fintype.card (ZMod q)) ∧ 1 ≤ n ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod q) • 1 ∧ ((2 : ZMod q) ≠ 0) ∧
      (∃ c : ZMod q, c ≠ 0 ∧ (2 : ZMod q) ^ 2 = c ^ 2) ∧ 2 * n = N ∧
      g₁ ∣ X ^ n - 1 ∧ g₂ ∣ X ^ n - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR (ZMod q) 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod q) (grayImage α hα hroots M code) = k ∧
      (grayImage α hα hroots M code : Set (Fin (2 * n) → ZMod q)).hammingMinDist = d ∧
      TauCeti.IsMDS (grayImage α hα hroots M code) := by
  intro α hα hroots M g₁ g₂ code; subst hN
  have hd₁ : g₁ ∣ X ^ n - 1 := ⟨polyFromDesc Lh₁.reverse, hgh₁.symm⟩
  have hd₂ : g₂ ∣ X ^ n - 1 := ⟨polyFromDesc Lh₂.reverse, hgh₂.symm⟩
  have hdeg : g₁.natDegree ≠ g₂.natDegree := by
    simpa only [g₁, g₂, natDegree_polyFromDesc_cons one_ne_zero] using hdeg_ne
  obtain ⟨hunit, hMMT, hcyc, hlcd_c, hnf, hlcd_i, hdim0⟩ :=
    example7_nonfree_lcd h2q hnq hd₁ hsr₁ hd₂ hsr₂ hdeg
  have hdim : Module.finrank (ZMod q) (grayImage α hα hroots M code) = k := by
    rw [hdim0]; simpa only [g₁, g₂, natDegree_polyFromDesc_cons one_ne_zero] using hk_eq
  have hne_bot : grayImage α hα hroots M code ≠ ⊥ := fun hb ↦ by
    rw [hb, finrank_bot] at hdim; omega
  have hH₁ : (TauCeti.cyclicCodeOfGenPoly n g₁).IsParityCheckMatrix
      (shiftMatrixFromDesc n L₁.length Lh₁) := (natDegree_polyFromDesc_cons one_ne_zero L₁) ▸
    isParityCheckMatrix_shiftMatrixFromDesc hgh₁ (reverse_polyFromDesc_reverse hne₁ hl₁)
  have hH₂ : (TauCeti.cyclicCodeOfGenPoly n g₂).IsParityCheckMatrix
      (shiftMatrixFromDesc n L₂.length Lh₂) := (natDegree_polyFromDesc_cons one_ne_zero L₂) ▸
    isParityCheckMatrix_shiftMatrixFromDesc hgh₂ (reverse_polyFromDesc_reverse hne₂ hl₂)
  have hmds : TauCeti.IsMDS (grayImage α hα hroots M code) := isMDS_of_checkIncreasing hne_bot
    (isParityCheckMatrix_flatGrayParityMatrix2 α hα hroots h2q hMMT hH₁ hH₂) hdim hcheck
  have hdist : _ = d := hmds.hammingMinDist_eq.trans (by rw [Fintype.card_fin, hdim]; omega)
  exact ⟨Fact.out, hq_odd, le_rfl, hdivq, hnq, NeZero.one_le, hunit, hMMT, h2q, ⟨2, h2q, rfl⟩,
    rfl, hd₁, hd₂, hsr₁, hsr₂, hcyc, hlcd_c, hnf, hlcd_i, hdim, hdist, hmds⟩

private lemma lin_d2_facts (q n : ℕ) [Fact (Nat.Prime q)] (hn2 : 2 ≤ n) (a : ZMod q)
    (ha : a ≠ 0) (hd : (-a) ^ n = 1) (ha_sq : a * a = 1) :
    let g : (ZMod q)[X] := polyFromDesc ([1, a] : List (ZMod q))
    g ∣ X ^ n - 1 ∧ g.IsSelfReciprocalPoly ∧
      (∀ v ∈ TauCeti.cyclicCodeOfGenPoly n g, v ≠ 0 → 2 ≤ hammingNorm v) ∧
      (TauCeti.polyToCodeword n (X + C a) ∈ TauCeti.cyclicCodeOfGenPoly n (X + C a) ∧
        TauCeti.polyToCodeword n (X + C a) ≠ 0 ∧
        hammingNorm (TauCeti.polyToCodeword n (X + C a)) = 2) := by
  intro g; have hg : g = X + C a := by simp [g]
  refine ⟨hg ▸ dvd_X_pow_sub_one_of_root n a hd,
    isSelfReciprocalPoly_polyFromDesc_cons_one [a] (by simpa using ha)
      (by simp [List.range_succ, ha_sq]),
    fun v hv hv0 ↦ two_le_hammingNorm_of_mem_cyclicCodeOfGenPoly
      (by rw [hg, natDegree_X_add_C]) (by simp [hg, ha]) hv hv0,
    hammingNorm_polyToCodeword_X_add_C (n := n) hn2 ha⟩

private lemma table3_d4_row (q n N k : ℕ) [Fact (Nat.Prime q)] [NeZero n]
    (leftDesc : Bool) (L : List (ZMod q)) [NeZero L.length] (a : ZMod q)
    (t : Fin L.length → ZMod q) (htri : noTriRangeMirror n 1 n t = true)
    (hq_odd : q ≠ 2 := by decide) (hdivq : 2 ∣ Fintype.card (ZMod q) - 1 := by decide)
    (hn2 : 2 ≤ n := by decide) (hnq : Nat.Coprime n (Fintype.card (ZMod q)) := by decide)
    (hN : 2 * n = N := by decide) (h2q : (2 : ZMod q) ≠ 0 := by decide)
    (ha : a ≠ 0 := by decide) (hd_a : (-a) ^ n = 1 := by decide) (ha_sq : a * a = 1 := by decide)
    (ht_chk : ((List.finRange L.length).all fun l : Fin L.length ↦
      t l == (((1 : ZMod q) :: L).reverse[l.1]?).getD 0) = true := by decide)
    (hd_chk : ((List.finRange L.length).all fun l : Fin L.length ↦
      remCoeffMirror t n l == if l.1 = 0 then (1 : ZMod q) else 0) = true := by decide)
    (hc0 : (((1 : ZMod q) :: L).reverse[0]?).getD 0 ≠ 0 := by decide)
    (hsr_chk : ((List.range (L.length + 1)).all fun m ↦
      (((1 : ZMod q) :: L).reverse[L.length - m]?).getD 0 ==
        (((1 : ZMod q) :: L).reverse[0]?).getD 0 *
          (((1 : ZMod q) :: L).reverse[m]?).getD 0) = true := by decide)
    (hbin : noBinCheckMirror n t = true := by decide)
    (hdeg_ne : L.length ≠ 1 := by decide) (hk_eq : (n - L.length) + (n - 1) = k := by decide) :
    let α : Fin 2 → ZMod q := twoRoots (ZMod q)
    have hα : Function.Injective α := twoRoots_injective h2q
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod q)
    let M : Matrix (Fin 2) (Fin 2) (ZMod q) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod q)[X] := polyFromDesc ((1 : ZMod q) :: cond leftDesc L [a])
    let g₂ : (ZMod q)[X] := polyFromDesc ((1 : ZMod q) :: cond leftDesc [a] L)
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂]
    Nat.Prime q ∧ q ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod q) - 1 ∧
      Nat.Coprime n (Fintype.card (ZMod q)) ∧ 1 ≤ n ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod q) • 1 ∧ ((2 : ZMod q) ≠ 0) ∧
      (∃ c : ZMod q, c ≠ 0 ∧ (2 : ZMod q) ^ 2 = c ^ 2) ∧ 2 * n = N ∧
      g₁ ∣ X ^ n - 1 ∧ g₂ ∣ X ^ n - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR (ZMod q) 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod q) (grayImage α hα hroots M code) = k ∧
      (grayImage α hα hroots M code : Set (Fin (2 * n) → ZMod q)).hammingMinDist = 4 := by
  intro α hα hroots M g₁ g₂ code
  have ht : ∀ l : Fin L.length, t l = (polyFromDesc ((1 : ZMod q) :: L)).coeff l := fun l ↦ by
    rw [coeff_polyFromDesc]
    exact beq_iff_eq.mp (List.all_eq_true.mp ht_chk l (List.mem_finRange l))
  have hdL : polyFromDesc ((1 : ZMod q) :: L) ∣ X ^ n - 1 :=
    (dvd_X_pow_sub_one_iff_mirror t ht).mpr hd_chk
  have hsrL : (polyFromDesc ((1 : ZMod q) :: L)).IsSelfReciprocalPoly :=
    isSelfReciprocalPoly_polyFromDesc_cons_one L hc0 hsr_chk
  have hminL : ∀ v ∈ TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L)),
      v ≠ 0 → 4 ≤ hammingNorm v := fun v hv hv0 ↦ four_le_hammingNorm_of_dvd
    (monic_polyFromDesc_cons_one L) (natDegree_polyFromDesc_cons one_ne_zero L)
    (by rw [coeff_polyFromDesc]; exact hc0) t ht (noBinomialDvdCheck_of_mirror n t hbin)
    (by rw [noTrinomialDvdCheck_def, noTrinomialRangeCheck_eq_mirror]; exact htri) hv hv0
  obtain ⟨hdA, hsrA, hminA, hmem, hne0, hnorm⟩ := lin_d2_facts q n hn2 a ha hd_a ha_sq
  have hgA : polyFromDesc ([1, a] : List (ZMod q)) = X + C a := by simp
  obtain ⟨hd₁, hd₂, hsr₁, hsr₂⟩ : g₁ ∣ X ^ n - 1 ∧ g₂ ∣ X ^ n - 1 ∧
      g₁.IsSelfReciprocalPoly ∧ g₂.IsSelfReciprocalPoly := by
    cases leftDesc <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
  have hdeg : g₁.natDegree ≠ g₂.natDegree := by
    cases leftDesc <;> simp only [g₁, g₂, Bool.cond_false, Bool.cond_true,
      natDegree_polyFromDesc_cons one_ne_zero, List.length_singleton] <;> omega
  obtain ⟨hunit, hMMT, hcyc, hlcd_c, hnf, hlcd_i, hdim0⟩ :=
    example7_nonfree_lcd h2q hnq hd₁ hsr₁ hd₂ hsr₂ hdeg
  have hdim : Module.finrank (ZMod q) (grayImage α hα hroots M code) = k := by
    rw [hdim0]; cases leftDesc <;> simp only [g₁, g₂, Bool.cond_false, Bool.cond_true,
      natDegree_polyFromDesc_cons one_ne_zero, List.length_singleton] <;> omega
  obtain ⟨_, _, h00, h01, h10, h11⟩ := example7_matrix_setup h2q
  let s := TauCeti.polyToCodeword n (X + C a)
  have hdist :
      (grayImage α hα hroots M code : Set (Fin (2 * n) → ZMod q)).hammingMinDist = 4 := by
    cases leftDesc
    · obtain ⟨hv_mem, hgv0⟩ := crtPair_mem_and_ne_zero α hα hroots hunit
        ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂] ![s, 0]
        (fun i ↦ by
          fin_cases i
          · dsimp [g₁]; rw [Bool.cond_false, hgA]; exact hmem
          · exact Submodule.zero_mem _) ⟨0, hne0⟩
      obtain ⟨hne_bot, hle4⟩ := hammingMinDist_le_of_mem_ne_zero
        ((mem_grayImage α hα hroots M _ _).mpr ⟨_, hv_mem, rfl⟩) hgv0
        (show _ ≤ 4 from le_of_eq <| by
          have hb := (hammingNorm_grayMap_e2_bounds
            α hα hroots hunit h00 h01 h10 h11 s 0).2.2.2 rfl
          rw [hnorm] at hb; simpa [Fin.sum_univ_two] using hb)
      exact Nat.le_antisymm hle4 (four_le_hammingMinDist_grayImage_e2_of_comp α hα hroots hunit
        h00 h01 h10 h11 hne_bot (Or.inr ⟨hminA, hminL⟩))
    · obtain ⟨hv_mem, hgv0⟩ := crtPair_mem_and_ne_zero α hα hroots hunit
        ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂] ![0, s]
        (fun i ↦ by
          fin_cases i
          · exact Submodule.zero_mem _
          · dsimp [g₂]; rw [Bool.cond_true, hgA]; exact hmem) ⟨1, hne0⟩
      obtain ⟨hne_bot, hle4⟩ := hammingMinDist_le_of_mem_ne_zero
        ((mem_grayImage α hα hroots M _ _).mpr ⟨_, hv_mem, rfl⟩) hgv0
        (show _ ≤ 4 from le_of_eq <| by
          have hb := (hammingNorm_grayMap_e2_bounds
            α hα hroots hunit h00 h01 h10 h11 0 s).2.2.1 rfl
          rw [hnorm] at hb; simpa [Fin.sum_univ_two] using hb)
      exact Nat.le_antisymm hle4 (four_le_hammingMinDist_grayImage_e2_of_comp α hα hroots hunit
        h00 h01 h10 h11 hne_bot (Or.inl ⟨hminL, hminA⟩))
  exact ⟨Fact.out, hq_odd, le_rfl, hdivq, hnq, by omega, hunit, hMMT, h2q, ⟨2, h2q, rfl⟩,
    hN, hd₁, hd₂, hsr₁, hsr₂, hcyc, hlcd_c, hnf, hlcd_i, hdim, hdist⟩

/-! ### Concrete Free LCD Cyclic Witness (`main.tex:488`) -/

/-- **Concrete free LCD cyclic code witness (`main.tex:488`)**: over $R_{2,5}$ at length $n = 4$
with distinct self-reciprocal factors $g_1(x) = x + 1$ and $g_2(x) = x + 4$ of $x^4 - 1$ and
Gray matrix $M = \begin{psmallmatrix} 1 & 4 \\ 1 & 1 \end{psmallmatrix}$ ($M M^T = 2 I_2$), the
code $\mathcal{C} = \langle \mu_1 g_1 + \mu_2 g_2\rangle$ is a nontrivial ($\bot < \mathcal{C}
< \top$) free LCD cyclic code of rank $3$, and its Gray image $\varphi(\mathcal{C})$ is a
$[8, 6, 2]$ LCD code over $\mathbb{F}_5$. -/
theorem free_lcd_concrete_witness :
    let α : Fin 2 → ZMod 5 := twoRoots (ZMod 5)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, 4], ![1, 1]]
    let g₁ : (ZMod 5)[X] := polyFromDesc ([1, 1] : List (ZMod 5))
    let g₂ : (ZMod 5)[X] := polyFromDesc ([1, 4] : List (ZMod 5))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 4 g₁, TauCeti.cyclicCodeOfGenPoly 4 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧
      Nat.Coprime 4 (Fintype.card (ZMod 5)) ∧ 1 ≤ 4 ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) ∧ ((2 : ZMod 5) ≠ 0) ∧
      (∃ c : ZMod 5, c ≠ 0 ∧ (2 : ZMod 5) ^ 2 = c ^ 2) ∧
      g₁ ∣ X ^ 4 - 1 ∧ g₂ ∣ X ^ 4 - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ g₁ ≠ g₂ ∧ ⊥ < code ∧ code < ⊤ ∧
      TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧ Module.Free (RingR (ZMod 5) 2) code ∧
      code.spanFinrank = 3 ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧ 2 * 4 = 8 ∧
      Module.finrank (ZMod 5) (grayImage α hα hroots M code) = 6 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 4) → ZMod 5)).hammingMinDist = 2 := by
  intro α hα hroots M g₁ g₂ code
  have hM_eq : M = Matrix.of ![![1, -1], ![1, 1]] := by decide
  obtain ⟨hunit, hMMT, h00, h01, h10, h11⟩ := example7_matrix_setup (by decide : (2 : ZMod 5) ≠ 0)
  rw [← hM_eq] at hunit hMMT h00 h01 h10 h11
  obtain ⟨hd1, hsr1, hmin1, hm0, hne0, _⟩ :=
    lin_d2_facts 5 4 (by omega) 1 (by decide) (by decide) (by decide)
  obtain ⟨hd2, hsr2, hmin2, hm1, _, _⟩ :=
    lin_d2_facts 5 4 (by omega) 4 (by decide) (by decide) (by decide)
  have hg1 : g₁ = X + C 1 := by simp [g₁]
  have hg2 : g₂ = X + C 4 := by simp [g₂]
  have hne_g : g₁ ≠ g₂ := fun h ↦ (by decide : (1 : ZMod 5) ≠ 4) <| by
    simpa [g₁, g₂] using congrArg (fun p : (ZMod 5)[X] ↦ p.coeff 0) h
  have hcyc : TauCeti.IsCyclicCode code := isCyclicCode_directSum_cyclic_e2 α hα hroots hd1 hd2
  have hlcd_i := isLCD_directSum_cyclic_e2_of_coprime
    (by decide) α hα hroots (by decide) hMMT hd1 hsr1 hd2 hsr2
  have hlcd_c : Submodule.IsLCD code :=
    (theorem_9_isLCD_grayImage_iff α hα hroots (by decide) hMMT code).mpr hlcd_i
  have hcode_eq : code =
      TauCeti.cyclicCodeOfGenPoly 4 ((polyRingRCrtEquiv α hα hroots).symm ![g₁, g₂]) := by
    rw [cyclicCodeOfGenPoly_ringR_eq_directSumRingCode, ← vec2_map]
  obtain ⟨hfree, _, hrank⟩ := theorem_10_part1_free (d := 1) α hα hroots ![g₁, g₂]
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> dsimp <;> rw [natDegree_polyFromDesc_cons one_ne_zero] <;> rfl)
  rw [← hcode_eq] at hfree hrank
  have hdim : Module.finrank (ZMod 5) (grayImage α hα hroots M code) = 6 := by
    rw [finrank_grayImage_directSum_cyclic_e2 α hα hroots hunit hd1 hd2]; simp
  have hlt_top : code < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have htop_i : grayImage α hα hroots M code = ⊤ := eq_top_iff.mpr fun w _ ↦
      let ⟨v, hv⟩ := (grayMap_bijective α hα hroots hunit 4).surjective w
      (mem_grayImage α hα hroots M code w).mpr ⟨v, htop ▸ trivial, hv⟩
    rw [htop_i, finrank_top, Module.finrank_fin_fun] at hdim; omega
  let s₀ := TauCeti.polyToCodeword 4 (X + C (1 : ZMod 5))
  let s₁ := TauCeti.polyToCodeword 4 (X + C (4 : ZMod 5))
  obtain ⟨hv_mem, hgv0⟩ := crtPair_mem_and_ne_zero α hα hroots hunit
    ![TauCeti.cyclicCodeOfGenPoly 4 g₁, TauCeti.cyclicCodeOfGenPoly 4 g₂] ![s₀, s₁]
    (fun i ↦ by fin_cases i <;> [exact hg1 ▸ hm0; exact hg2 ▸ hm1]) ⟨0, hne0⟩
  have hs0_eq : s₀ = ![1, 1, 0, 0] := by
    simpa [s₀] using polyToCodeword_polyFromDesc_eq 4 ([1, 1] : List (ZMod 5)) _ (by decide)
  have hs1_eq : s₁ = ![4, 1, 0, 0] := by
    simpa [s₁] using polyToCodeword_polyFromDesc_eq 4 ([1, 4] : List (ZMod 5)) _ (by decide)
  have hwt2 : hammingNorm (grayMap α hα hroots M 4 fun j ↦ ∑ i : Fin 2,
      algebraMap (ZMod 5) (RingR (ZMod 5) 2) (![s₀, s₁] i j) * crtIdempotent α i) ≤ 2 := by
    rw [hammingNorm_grayMap, grayWordWeight_def]
    simp only [grayWeight_def, grayMapSingle_def, ringRCrtEquiv_crtPair]
    have hvec : ∀ j, (fun i : Fin 2 ↦ ![s₀, s₁] i j) = ![s₀ j, s₁ j] := fun j ↦
      funext fun i ↦ by fin_cases i <;> rfl
    simp_rw [hvec, hs0_eq, hs1_eq]; decide
  obtain ⟨hne_bot, hle2⟩ := hammingMinDist_le_of_mem_ne_zero
    ((mem_grayImage α hα hroots M _ _).mpr ⟨_, hv_mem, rfl⟩) hgv0 hwt2
  have hge2 : 2 ≤ (grayImage α hα hroots M code : Set (Fin (2 * 4) → ZMod 5)).hammingMinDist := by
    rw [le_hammingMinDist_linearCode_iff hne_bot]
    rintro w ⟨v, hv, rfl⟩ hw0
    obtain ⟨a, ha, rfl⟩ := (mem_directSumRingCode_iff_exists _ _ _ _ _).mp hv
    simp_rw [Fin.sum_univ_two] at hw0 ⊢
    have hbds := hammingNorm_grayMap_e2_bounds α hα hroots hunit h00 h01 h10 h11 (a 0) (a 1)
    by_cases ha0 : a 0 = 0
    · refine (hmin2 (a 1) (ha 1) fun ha1 ↦ hw0 ?_).trans hbds.2.1
      rw [ha0, ha1]; simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]; exact map_zero _
    · exact (hmin1 (a 0) (ha 0) ha0).trans hbds.1
  have hbot_lt : ⊥ < code := bot_lt_iff_ne_bot.mpr fun h0 ↦ hne_bot <|
    (Submodule.eq_bot_iff _).mpr fun w hw ↦ by
      obtain ⟨v, hv, rfl⟩ := (mem_grayImage α hα hroots M code w).mp hw
      rw [h0, Submodule.mem_bot] at hv; simp [hv]
  exact ⟨Fact.out, by decide, le_rfl, by decide, by decide, by omega, hunit, hMMT, by decide,
    ⟨2, by decide, by decide⟩, hd1, hd2, hsr1, hsr2, hne_g, hbot_lt, hlt_top, hcyc, hlcd_c,
    hfree, hrank, hlcd_i, rfl, hdim, Nat.le_antisymm hle2 hge2⟩

/-! ### Examples 5 and 6 (`main.tex:489-519`) -/

/-- **Table 3, Row 2 (`main.tex:722`)**: $q = 5, n = 6$, $g_1(x) = x + 4$,
$g_2(x) = x^3 + 2x^2 + 2x + 1$, giving a non-free LCD cyclic code whose Gray image under
$M = \begin{psmallmatrix} 1 & -1 \\ 1 & 1 \end{psmallmatrix}$ is a $[12, 8, 4]$ LCD code. -/
theorem table3_row2 :
    let α : Fin 2 → ZMod 5 := twoRoots (ZMod 5)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod 5)[X] := polyFromDesc ([1, 4] : List (ZMod 5))
    let g₂ : (ZMod 5)[X] := polyFromDesc ([1, 2, 2, 1] : List (ZMod 5))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 6 g₁, TauCeti.cyclicCodeOfGenPoly 6 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧
      Nat.Coprime 6 (Fintype.card (ZMod 5)) ∧ 1 ≤ 6 ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod 5) • 1 ∧ ((2 : ZMod 5) ≠ 0) ∧
      (∃ c : ZMod 5, c ≠ 0 ∧ (2 : ZMod 5) ^ 2 = c ^ 2) ∧ 2 * 6 = 12 ∧
      g₁ ∣ X ^ 6 - 1 ∧ g₂ ∣ X ^ 6 - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR (ZMod 5) 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod 5) (grayImage α hα hroots M code) = 8 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 6) → ZMod 5)).hammingMinDist = 4 := by
  exact table3_d4_row 5 6 12 8 false [2, 2, 1] 4 ![1, 2, 2] (by decide)

private def ex6H : ∀ i : Fin 3, Matrix (Fin ((![1, 0, 2] : Fin 3 → ℕ) i)) (Fin 3) (ZMod 7)
  | ⟨0, _⟩ => shiftMatrixFromDesc 3 1 [1, 1, 1]
  | ⟨1, _⟩ => shiftMatrixFromDesc 3 0 [6, 0, 0, 1]
  | ⟨2, _⟩ => shiftMatrixFromDesc 3 2 [6, 1]
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private lemma example6_checkIncreasing :
    checkIncreasingFrom
      (flatGrayParityMatrix (Matrix.of ![![2, 1, 2], ![5, 2, 1], ![1, 2, 5]] :
        Matrix (Fin 3) (Fin 3) (ZMod 7)) ex6H) 2 0 [] = true := by
  decide

/-- **Example 5 (`main.tex:489-502`)**: $e = 2, q = 5, n = 6$,
$x^6 - 1 = (x+1)(x+4)(x^2+x+1)(x^2+4x+1)$ in $\mathbb{F}_5[x]$, $g_1(x) = x+4$,
$g_2(x) = (x+1)(x^2+x+1) = x^3 + 2x^2 + 2x + 1$, and
$M = \begin{psmallmatrix} 1 & 4 \\ 1 & 1 \end{psmallmatrix}$ ($M M^T = 2 I_2$), giving a
non-free LCD cyclic code whose Gray image is a $[12, 8, 4]$ LCD code over $\mathbb{F}_5$. -/
theorem example5 :
    let α : Fin 2 → ZMod 5 := twoRoots (ZMod 5)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, 4], ![1, 1]]
    let g₁ : (ZMod 5)[X] := polyFromDesc ([1, 4] : List (ZMod 5))
    let g₂ : (ZMod 5)[X] := polyFromDesc ([1, 2, 2, 1] : List (ZMod 5))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 6 g₁, TauCeti.cyclicCodeOfGenPoly 6 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧
      Nat.Coprime 6 (Fintype.card (ZMod 5)) ∧ 1 ≤ 6 ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod 5) • 1 ∧ ((2 : ZMod 5) ≠ 0) ∧
      (∃ c : ZMod 5, c ≠ 0 ∧ (2 : ZMod 5) ^ 2 = c ^ 2) ∧
      (X ^ 6 - 1 : (ZMod 5)[X]) = (X + 1) * (X + 4) * (X ^ 2 + X + 1) * (X ^ 2 + 4 * X + 1) ∧
      g₁ = X + 4 ∧ g₂ = (X + 1) * (X ^ 2 + X + 1) ∧ 2 * 6 = 12 ∧
      g₁ ∣ X ^ 6 - 1 ∧ g₂ ∣ X ^ 6 - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR (ZMod 5) 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod 5) (grayImage α hα hroots M code) = 8 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 6) → ZMod 5)).hammingMinDist = 4 := by
  intro α hα hroots M g₁ g₂ code
  have hM_eq : M = Matrix.of ![![1, -1], ![1, 1]] := by decide
  obtain ⟨hp, hq, he, hdv, hcp, hn, hu, hmt, h2, hc, hlen, hd1, hd2, hs1, hs2, hcy, hl1,
    hnf, hl2, hdm, hds⟩ := table3_row2
  have h5 : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5
  have hfac : (X ^ 6 - 1 : (ZMod 5)[X]) =
      (X + 1) * (X + 4) * (X ^ 2 + X + 1) * (X ^ 2 + 4 * X + 1) := by
    linear_combination -(2 * X ^ 5 + 7 * X ^ 4 + 11 * X ^ 3 + 10 * X ^ 2 + 5 * X + 1) * h5
  have hg1 : g₁ = X + 4 := by simp [g₁, map_ofNat]
  have hg2 : g₂ = (X + 1) * (X ^ 2 + X + 1) := by
    simp only [g₂, polyFromDesc_quad, map_one, map_ofNat, one_mul]; ring
  rw [← hM_eq] at hu hmt hl2 hdm hds
  exact ⟨hp, hq, he, hdv, hcp, hn, hu, hmt, h2, hc, hfac, hg1, hg2, hlen, hd1, hd2, hs1, hs2,
    hcy, hl1, hnf, hl2, hdm, hds⟩

/-- **Example 6 (`main.tex:505-519`, repaired factorization)**: $e = 3, q = 7, n = 3$,
$x^3 - 1 = (x + 3)(x + 5)(x + 6)$ in $\mathbb{F}_7[x]$, $g_1(x) = x + 6$, $g_2(x) = 1$,
repaired $g_3(x) = (x + 3)(x + 5) = x^2 + x + 1$, and
$M = \begin{psmallmatrix} 2 & 1 & 2 \\ 5 & 2 & 1 \\ 1 & 2 & 5 \end{psmallmatrix}$
($M M^T = 2 I_3$, $2^3 = 1^2$), yielding a non-free LCD cyclic code whose Gray image is a
$[9, 6, 3]$ LCD code over $\mathbb{F}_7$ certified via `ParityCheckDist`. -/
theorem example6 :
    let α : Fin 3 → ZMod 7 := ![4, 2, 1]
    have hα : Function.Injective α := by decide
    have hroots : ∀ i : Fin 3, α i ^ 3 = 1 := by decide
    let M : Matrix (Fin 3) (Fin 3) (ZMod 7) := Matrix.of ![![2, 1, 2], ![5, 2, 1], ![1, 2, 5]]
    let g₁ : (ZMod 7)[X] := polyFromDesc ([1, 6] : List (ZMod 7))
    let g₂ : (ZMod 7)[X] := 1
    let g₃ : (ZMod 7)[X] := polyFromDesc ([1, 1, 1] : List (ZMod 7))
    let code := directSumRingCode α hα hroots
      (fun i ↦ TauCeti.cyclicCodeOfGenPoly 3 (![g₁, g₂, g₃] i))
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 3 ≤ 3 ∧ 3 ∣ Fintype.card (ZMod 7) - 1 ∧
      Nat.Coprime 3 (Fintype.card (ZMod 7)) ∧ 1 ≤ 3 ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod 7) • (1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) ∧ ((2 : ZMod 7) ≠ 0) ∧
      (∃ c : ZMod 7, c ≠ 0 ∧ (2 : ZMod 7) ^ 3 = c ^ 2) ∧
      (X ^ 3 - 1 : (ZMod 7)[X]) = (X + 3) * (X + 5) * (X + 6) ∧
      g₁ = X + 6 ∧ g₃ = (X + 3) * (X + 5) ∧ g₃ = X ^ 2 + X + 1 ∧
      g₁ ∣ X ^ 3 - 1 ∧ g₂ ∣ X ^ 3 - 1 ∧ g₃ ∣ X ^ 3 - 1 ∧
      g₁.IsSelfReciprocalPoly ∧ g₂.IsSelfReciprocalPoly ∧ g₃.IsSelfReciprocalPoly ∧
      TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧ ¬ Module.Free (RingR (ZMod 7) 3) code ∧
      Submodule.IsLCD (grayImage α hα hroots M code) ∧ 3 * 3 = 9 ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 6 ∧
      (grayImage α hα hroots M code : Set (Fin (3 * 3) → ZMod 7)).hammingMinDist = 3 := by
  intro α hα hroots M g₁ g₂ g₃ code
  have hMMT : M * Mᵀ = (2 : ZMod 7) • 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hunit := isUnit_of_mul_transpose_eq_smul (by decide : (2 : ZMod 7) ≠ 0) hMMT
  have h7 : (7 : (ZMod 7)[X]) = 0 := CharP.cast_eq_zero _ 7
  have hfac : (X ^ 3 - 1 : (ZMod 7)[X]) = (X + 3) * (X + 5) * (X + 6) := by
    linear_combination -(2 * X ^ 2 + 9 * X + 13) * h7
  have hg1 : g₁ = X + 6 := by simp [g₁, map_ofNat]
  have hg3 : g₃ = X ^ 2 + X + 1 := by simp [g₃]
  have hg3_fac : g₃ = (X + 3) * (X + 5) := by rw [hg3]; linear_combination -(X + 2) * h7
  have hgh1 : g₁ * g₃ = X ^ 3 - 1 := by rw [hg1, hg3_fac, hfac]; ring
  have hgh3 : g₃ * g₁ = X ^ 3 - 1 := by rw [mul_comm, hgh1]
  have hd1 : g₁ ∣ X ^ 3 - 1 := ⟨g₃, hgh1.symm⟩
  have hd2 : g₂ ∣ X ^ 3 - 1 := one_dvd _
  have hd3 : g₃ ∣ X ^ 3 - 1 := ⟨g₁, hgh3.symm⟩
  have hsr1 : g₁.IsSelfReciprocalPoly :=
    isSelfReciprocalPoly_polyFromDesc_cons_one [6] (by decide) (by decide)
  have hsr2 : g₂.IsSelfReciprocalPoly := Polynomial.isSelfReciprocalPoly_one
  have hsr3 : g₃.IsSelfReciprocalPoly :=
    isSelfReciprocalPoly_polyFromDesc_cons_one [1, 1] (by decide) (by decide)
  have hdvd_all : ∀ i : Fin 3, (![g₁, g₂, g₃] : Fin 3 → (ZMod 7)[X]) i ∣ X ^ 3 - 1 := fun i ↦ by
    fin_cases i <;> assumption
  have hcyc : TauCeti.IsCyclicCode code := isCyclicCode_directSum_cyclic α hα hroots _ hdvd_all
  have hlcd_i : Submodule.IsLCD (grayImage α hα hroots M code) :=
    isLCD_directSum_cyclic_of_coprime (by decide) α hα hroots (by decide) hMMT ![g₁, g₂, g₃]
      fun i ↦ by fin_cases i <;> [exact ⟨hd1, hsr1⟩; exact ⟨hd2, hsr2⟩; exact ⟨hd3, hsr3⟩]
  have hlcd_c := (theorem_9_isLCD_grayImage_iff α hα hroots (by decide) hMMT code).mpr hlcd_i
  have hcode_eq : code =
      TauCeti.cyclicCodeOfGenPoly 3 ((polyRingRCrtEquiv α hα hroots).symm ![g₁, g₂, g₃]) :=
    (cyclicCodeOfGenPoly_ringR_eq_directSumRingCode α hα hroots 3 ![g₁, g₂, g₃]).symm
  have hd_g1 : g₁.natDegree = 1 := natDegree_polyFromDesc_cons one_ne_zero [6]
  have hd_g3 : g₃.natDegree = 2 := natDegree_polyFromDesc_cons one_ne_zero [1, 1]
  have hnf : ¬ Module.Free (RingR (ZMod 7) 3) code := hcode_eq ▸
    theorem_10_part2_nonfree α hα hroots ![g₁, g₂, g₃] hdvd_all
      ⟨0, 1, by dsimp; rw [hd_g1]; simp [g₂]⟩
  have hdim : Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 6 := by
    rw [finrank_grayImage_directSum_cyclic α hα hroots hunit ![g₁, g₂, g₃] hdvd_all,
      Fin.sum_univ_three]
    simp [g₂, hd_g1, hd_g3]
  have hH := isParityCheckMatrix_flatGrayParityMatrix α hα hroots (by decide : (2 : ZMod 7) ≠ 0)
    hMMT (fun i ↦ TauCeti.cyclicCodeOfGenPoly 3 (![g₁, g₂, g₃] i)) ex6H fun i ↦ by
      fin_cases i
      · dsimp [ex6H]; exact hd_g1 ▸ isParityCheckMatrix_shiftMatrixFromDesc hgh1
          (reverse_polyFromDesc_reverse (L := [1, 1, 1]) (by decide) (by decide))
      · have hX3 : (X ^ 3 - 1 : (ZMod 7)[X]) = polyFromDesc ([1, 0, 0, 6] : List (ZMod 7)) := by
          simp only [polyFromDesc_quad, map_one, map_ofNat, map_zero, one_mul, zero_mul, add_zero]
          linear_combination -h7
        dsimp [ex6H]; exact (Polynomial.natDegree_one (R := ZMod 7)) ▸
          isParityCheckMatrix_shiftMatrixFromDesc
            (one_mul _ : g₂ * (X ^ 3 - 1) = X ^ 3 - 1)
            (hX3 ▸ reverse_polyFromDesc_reverse (L := [6, 0, 0, 1]) (by decide) (by decide))
      · dsimp [ex6H]; exact hd_g3 ▸ isParityCheckMatrix_shiftMatrixFromDesc hgh3
          (reverse_polyFromDesc_reverse (L := [6, 1]) (by decide) (by decide))
  have hcheck : checkIncreasingFrom (flatGrayParityMatrix M ex6H) 2 0 [] = true := by
    dsimp only [M]; exact example6_checkIncreasing
  let s₀ : Fin 3 → ZMod 7 := ![6, 6, 2]
  let s₁ : Fin 3 → ZMod 7 := ![3, 3, 5]
  let s₂ : Fin 3 → ZMod 7 := ![1, 1, 1]
  have hs0_m : s₀ ∈ TauCeti.cyclicCodeOfGenPoly 3 g₁ := by
    have hp : polyFromDesc ([2, 6, 6] : List (ZMod 7)) = (1 + 2 * X) * g₁ := by
      simp only [polyFromDesc_triple, map_ofNat]; rw [hg1]; linear_combination -X * h7
    exact polyToCodeword_polyFromDesc_eq 3 [2, 6, 6] s₀ (by decide) ▸
      TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
        (degree_polyFromDesc_lt (by decide) [6, 6] (by decide)) ⟨1 + 2 * X, by rw [hp, mul_comm]⟩
  have hs1_m : s₁ ∈ TauCeti.cyclicCodeOfGenPoly 3 g₂ :=
    polyToCodeword_polyFromDesc_eq 3 [5, 3, 3] s₁ (by decide) ▸
      TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
        (degree_polyFromDesc_lt (by decide) [3, 3] (by decide)) (one_dvd _)
  have hs2_m : s₂ ∈ TauCeti.cyclicCodeOfGenPoly 3 g₃ :=
    polyToCodeword_polyFromDesc_eq 3 [1, 1, 1] s₂ (by decide) ▸
      TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
        (degree_polyFromDesc_lt (by decide) [1, 1] (by decide)) dvd_rfl
  obtain ⟨hv_mem, hgv0⟩ := crtPair_mem_and_ne_zero α hα hroots hunit
    (fun i ↦ TauCeti.cyclicCodeOfGenPoly 3 (![g₁, g₂, g₃] i)) ![s₀, s₁, s₂]
    (fun i ↦ by fin_cases i <;> [exact hs0_m; exact hs1_m; exact hs2_m])
    ⟨2, fun h0 ↦ (by decide : (1 : ZMod 7) ≠ 0) (congrFun h0 0)⟩
  have hwt3 : hammingNorm (grayMap α hα hroots M 3 fun j ↦ ∑ i : Fin 3,
      algebraMap (ZMod 7) (RingR (ZMod 7) 3) (![s₀, s₁, s₂] i j) * crtIdempotent α i) ≤ 3 := by
    rw [hammingNorm_grayMap, grayWordWeight_def]
    simp only [grayWeight_def, grayMapSingle_def, ringRCrtEquiv_crtPair]
    have hvec : ∀ j, (fun i : Fin 3 ↦ ![s₀, s₁, s₂] i j) = ![s₀ j, s₁ j, s₂ j] := fun j ↦
      funext fun i ↦ by fin_cases i <;> rfl
    simp_rw [hvec]; decide
  obtain ⟨hne_bot, hle3⟩ := hammingMinDist_le_of_mem_ne_zero
    ((mem_grayImage α hα hroots M _ _).mpr ⟨_, hv_mem, rfl⟩) hgv0 hwt3
  have hge3 := le_hammingMinDist_of_checkIncreasing_sub_one (d := 3) hne_bot hH (by omega)
    (by decide) hcheck
  exact ⟨Fact.out, by decide, le_rfl, by decide, by decide, by omega, hunit, hMMT, by decide,
    ⟨1, by decide, by decide⟩, hfac, hg1, hg3_fac, hg3, hd1, hd2, hd3, hsr1, hsr2, hsr3,
    hcyc, hlcd_c, hnf, hlcd_i, rfl, hdim, Nat.le_antisymm hle3 hge3⟩

/-! ### Table 3, Rows 1–10 (`main.tex:720-738`) -/

/-- **Table 3, Row 1 (`main.tex:720`)**: $q = 5, n = 3$, $g_1(x) = x^2 + x + 1$, $g_2(x) = x + 4$,
yielding a $[6, 3, 4]$ MDS LCD Gray image over $\mathbb{F}_5$ certified via `ParityCheckDist`. -/
theorem table3_row1 :
    let α : Fin 2 → ZMod 5 := twoRoots (ZMod 5)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod 5)[X] := polyFromDesc ([1, 1, 1] : List (ZMod 5))
    let g₂ : (ZMod 5)[X] := polyFromDesc ([1, 4] : List (ZMod 5))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 3 g₁, TauCeti.cyclicCodeOfGenPoly 3 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧
      Nat.Coprime 3 (Fintype.card (ZMod 5)) ∧ 1 ≤ 3 ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod 5) • 1 ∧ ((2 : ZMod 5) ≠ 0) ∧
      (∃ c : ZMod 5, c ≠ 0 ∧ (2 : ZMod 5) ^ 2 = c ^ 2) ∧ 2 * 3 = 6 ∧
      g₁ ∣ X ^ 3 - 1 ∧ g₂ ∣ X ^ 3 - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR (ZMod 5) 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod 5) (grayImage α hα hroots M code) = 3 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 3) → ZMod 5)).hammingMinDist = 4 ∧
      TauCeti.IsMDS (grayImage α hα hroots M code) := by
  have hgh : polyFromDesc ([1, 1, 1] : List (ZMod 5)) *
      polyFromDesc ([1, 4] : List (ZMod 5)) = X ^ 3 - 1 := by
    simp only [polyFromDesc_triple, polyFromDesc_pair, map_one, map_ofNat, one_mul]
    linear_combination (X ^ 2 + X + 1) * (CharP.cast_eq_zero (ZMod 5)[X] 5)
  exact table3_mds_row 5 3 6 3 4 [1, 1] [4] [4, 1] [1, 1, 1]
    (by rw [show ([4, 1] : List (ZMod 5)).reverse = [1, 4] from rfl]; exact hgh)
    (by rw [show ([1, 1, 1] : List (ZMod 5)).reverse = [1, 1, 1] from rfl, mul_comm]; exact hgh)
    (isSelfReciprocalPoly_polyFromDesc_cons_one [1, 1] (by decide) (by decide))
    (isSelfReciprocalPoly_polyFromDesc_cons_one [4] (by decide) (by decide))

/-- **Table 3, Row 3 (`main.tex:724`)**: $q = 5, n = 12$, $g_1(x) = x^4 + x^3 + 2x^2 + x + 1$,
$g_2(x) = x + 4$, giving a $[24, 19, 4]$ LCD Gray image over $\mathbb{F}_5$. -/
theorem table3_row3 :
    let α : Fin 2 → ZMod 5 := twoRoots (ZMod 5)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod 5)[X] := polyFromDesc ([1, 1, 2, 1, 1] : List (ZMod 5))
    let g₂ : (ZMod 5)[X] := polyFromDesc ([1, 4] : List (ZMod 5))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 12 g₁, TauCeti.cyclicCodeOfGenPoly 12 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧
      Nat.Coprime 12 (Fintype.card (ZMod 5)) ∧ 1 ≤ 12 ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod 5) • 1 ∧ ((2 : ZMod 5) ≠ 0) ∧
      (∃ c : ZMod 5, c ≠ 0 ∧ (2 : ZMod 5) ^ 2 = c ^ 2) ∧ 2 * 12 = 24 ∧
      g₁ ∣ X ^ 12 - 1 ∧ g₂ ∣ X ^ 12 - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR (ZMod 5) 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod 5) (grayImage α hα hroots M code) = 19 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 12) → ZMod 5)).hammingMinDist = 4 := by
  let t : Fin 4 → ZMod 5 := ![1, 1, 2, 1]
  exact table3_d4_row 5 12 24 19 true [1, 2, 1, 1] 4 t
    (noTri_split3 5 9 t (by decide) (by decide) (by decide))

/-- **Table 3, Row 4 (`main.tex:726`)**: $q = 5, n = 24$,
$g_1(x) = x^5 + 2x^4 + 4x^3 + 4x^2 + 2x + 1$, $g_2(x) = x + 4$, giving a $[48, 42, 4]$ LCD Gray
image over $\mathbb{F}_5$. -/
theorem table3_row4 :
    let α : Fin 2 → ZMod 5 := twoRoots (ZMod 5)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod 5)[X] := polyFromDesc ([1, 2, 4, 4, 2, 1] : List (ZMod 5))
    let g₂ : (ZMod 5)[X] := polyFromDesc ([1, 4] : List (ZMod 5))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 24 g₁, TauCeti.cyclicCodeOfGenPoly 24 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧
      Nat.Coprime 24 (Fintype.card (ZMod 5)) ∧ 1 ≤ 24 ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod 5) • 1 ∧ ((2 : ZMod 5) ≠ 0) ∧
      (∃ c : ZMod 5, c ≠ 0 ∧ (2 : ZMod 5) ^ 2 = c ^ 2) ∧ 2 * 24 = 48 ∧
      g₁ ∣ X ^ 24 - 1 ∧ g₂ ∣ X ^ 24 - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR (ZMod 5) 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod 5) (grayImage α hα hroots M code) = 42 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 24) → ZMod 5)).hammingMinDist = 4 := by
  let t : Fin 5 → ZMod 5 := ![1, 2, 4, 4, 2]
  exact table3_d4_row 5 24 48 42 true [2, 4, 4, 2, 1] 4 t
    (noTri_split6 5 9 13 17 21 t (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))

/-- **Table 3, Row 5 (`main.tex:728`)**: $q = 7, n = 3$, $g_1(x) = x + 6$, $g_2(x) = x^2 + x + 1$,
yielding a $[6, 3, 4]$ MDS LCD Gray image over $\mathbb{F}_7$ certified via `ParityCheckDist`. -/
theorem table3_row5 :
    let α : Fin 2 → ZMod 7 := twoRoots (ZMod 7)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod 7)[X] := polyFromDesc ([1, 6] : List (ZMod 7))
    let g₂ : (ZMod 7)[X] := polyFromDesc ([1, 1, 1] : List (ZMod 7))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 3 g₁, TauCeti.cyclicCodeOfGenPoly 3 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧
      Nat.Coprime 3 (Fintype.card (ZMod 7)) ∧ 1 ≤ 3 ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod 7) • 1 ∧ ((2 : ZMod 7) ≠ 0) ∧
      (∃ c : ZMod 7, c ≠ 0 ∧ (2 : ZMod 7) ^ 2 = c ^ 2) ∧ 2 * 3 = 6 ∧
      g₁ ∣ X ^ 3 - 1 ∧ g₂ ∣ X ^ 3 - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR (ZMod 7) 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 3 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 3) → ZMod 7)).hammingMinDist = 4 ∧
      TauCeti.IsMDS (grayImage α hα hroots M code) := by
  have hgh : polyFromDesc ([1, 6] : List (ZMod 7)) *
      polyFromDesc ([1, 1, 1] : List (ZMod 7)) = X ^ 3 - 1 := by
    simp only [polyFromDesc_triple, polyFromDesc_pair, map_one, map_ofNat, one_mul]
    linear_combination (X ^ 2 + X + 1) * (CharP.cast_eq_zero (ZMod 7)[X] 7)
  exact table3_mds_row 7 3 6 3 4 [6] [1, 1] [1, 1, 1] [6, 1]
    (by rw [show ([1, 1, 1] : List (ZMod 7)).reverse = [1, 1, 1] from rfl]; exact hgh)
    (by rw [show ([6, 1] : List (ZMod 7)).reverse = [1, 6] from rfl, mul_comm]; exact hgh)
    (isSelfReciprocalPoly_polyFromDesc_cons_one [6] (by decide) (by decide))
    (isSelfReciprocalPoly_polyFromDesc_cons_one [1, 1] (by decide) (by decide))

/-- **Table 3, Row 6 (repaired length $n = 6$, `main.tex:730`)**: $q = 7, n = 6$,
$g_1(x) = x^3 + 5x^2 + 2x + 6$, $g_2(x) = x + 1$, giving a $[12, 8, 4]$ LCD Gray image over
$\mathbb{F}_7$ (see `Errata.erratum_table3_row6_length_and_div` for the printed $n = 4$
discrepancy). -/
theorem table3_row6 :
    let α : Fin 2 → ZMod 7 := twoRoots (ZMod 7)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod 7)[X] := polyFromDesc ([1, 5, 2, 6] : List (ZMod 7))
    let g₂ : (ZMod 7)[X] := polyFromDesc ([1, 1] : List (ZMod 7))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 6 g₁, TauCeti.cyclicCodeOfGenPoly 6 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧
      Nat.Coprime 6 (Fintype.card (ZMod 7)) ∧ 1 ≤ 6 ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod 7) • 1 ∧ ((2 : ZMod 7) ≠ 0) ∧
      (∃ c : ZMod 7, c ≠ 0 ∧ (2 : ZMod 7) ^ 2 = c ^ 2) ∧ 2 * 6 = 12 ∧
      g₁ ∣ X ^ 6 - 1 ∧ g₂ ∣ X ^ 6 - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR (ZMod 7) 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 8 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 6) → ZMod 7)).hammingMinDist = 4 := by
  exact table3_d4_row 7 6 12 8 true [5, 2, 6] 1 ![6, 2, 5] (by decide)

/-- **Table 3, Row 7 (`main.tex:732`)**: $q = 7, n = 8$, $g_1(x) = x^3 + 4x^2 + 4x + 1$,
$g_2(x) = x + 1$, giving a $[16, 12, 4]$ LCD Gray image over $\mathbb{F}_7$. -/
theorem table3_row7 :
    let α : Fin 2 → ZMod 7 := twoRoots (ZMod 7)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod 7)[X] := polyFromDesc ([1, 4, 4, 1] : List (ZMod 7))
    let g₂ : (ZMod 7)[X] := polyFromDesc ([1, 1] : List (ZMod 7))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 8 g₁, TauCeti.cyclicCodeOfGenPoly 8 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧
      Nat.Coprime 8 (Fintype.card (ZMod 7)) ∧ 1 ≤ 8 ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod 7) • 1 ∧ ((2 : ZMod 7) ≠ 0) ∧
      (∃ c : ZMod 7, c ≠ 0 ∧ (2 : ZMod 7) ^ 2 = c ^ 2) ∧ 2 * 8 = 16 ∧
      g₁ ∣ X ^ 8 - 1 ∧ g₂ ∣ X ^ 8 - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR (ZMod 7) 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 12 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 8) → ZMod 7)).hammingMinDist = 4 := by
  exact table3_d4_row 7 8 16 12 true [4, 4, 1] 1 ![1, 4, 4] (by decide)

/-- **Table 3, Row 8 (`main.tex:734`)**: $q = 7, n = 25$, $g_1(x) = x + 6$,
$g_2(x) = x^4 + 2x^3 + 4x^2 + 2x + 1$, giving a $[50, 45, 4]$ LCD Gray image over
$\mathbb{F}_7$. -/
theorem table3_row8 :
    let α : Fin 2 → ZMod 7 := twoRoots (ZMod 7)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod 7)[X] := polyFromDesc ([1, 6] : List (ZMod 7))
    let g₂ : (ZMod 7)[X] := polyFromDesc ([1, 2, 4, 2, 1] : List (ZMod 7))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 25 g₁, TauCeti.cyclicCodeOfGenPoly 25 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧
      Nat.Coprime 25 (Fintype.card (ZMod 7)) ∧ 1 ≤ 25 ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod 7) • 1 ∧ ((2 : ZMod 7) ≠ 0) ∧
      (∃ c : ZMod 7, c ≠ 0 ∧ (2 : ZMod 7) ^ 2 = c ^ 2) ∧ 2 * 25 = 50 ∧
      g₁ ∣ X ^ 25 - 1 ∧ g₂ ∣ X ^ 25 - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR (ZMod 7) 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 45 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 25) → ZMod 7)).hammingMinDist = 4 := by
  let t : Fin 4 → ZMod 7 := ![1, 2, 4, 2]
  exact table3_d4_row 7 25 50 45 false [2, 4, 2, 1] 6 t
    (noTri_split6 5 9 13 17 21 t (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))

/-- **Table 3, Row 9 (`main.tex:736`)**: $q = 5, n = 13$, $g_1(x) = x^4 + x^3 + 4x^2 + x + 1$,
$g_2(x) = x + 4$, giving a $[26, 21, 4]$ LCD Gray image over $\mathbb{F}_5$. -/
theorem table3_row9 :
    let α : Fin 2 → ZMod 5 := twoRoots (ZMod 5)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod 5)[X] := polyFromDesc ([1, 1, 4, 1, 1] : List (ZMod 5))
    let g₂ : (ZMod 5)[X] := polyFromDesc ([1, 4] : List (ZMod 5))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 13 g₁, TauCeti.cyclicCodeOfGenPoly 13 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧
      Nat.Coprime 13 (Fintype.card (ZMod 5)) ∧ 1 ≤ 13 ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod 5) • 1 ∧ ((2 : ZMod 5) ≠ 0) ∧
      (∃ c : ZMod 5, c ≠ 0 ∧ (2 : ZMod 5) ^ 2 = c ^ 2) ∧ 2 * 13 = 26 ∧
      g₁ ∣ X ^ 13 - 1 ∧ g₂ ∣ X ^ 13 - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR (ZMod 5) 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod 5) (grayImage α hα hroots M code) = 21 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 13) → ZMod 5)).hammingMinDist = 4 := by
  let t : Fin 4 → ZMod 5 := ![1, 1, 4, 1]
  exact table3_d4_row 5 13 26 21 true [1, 4, 1, 1] 4 t
    (noTri_split3 5 9 t (by decide) (by decide) (by decide))

/-- **Table 3, Row 10 (`main.tex:738`)**: $q = 3, n = 4$, $g_1(x) = x^3 + 2x^2 + x + 2$,
$g_2(x) = x + 2$, giving a $[8, 4, 4]$ LCD Gray image over $\mathbb{F}_3$. -/
theorem table3_row10 :
    let α : Fin 2 → ZMod 3 := twoRoots (ZMod 3)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 3) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 3)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![1, -1], ![1, 1]]
    let g₁ : (ZMod 3)[X] := polyFromDesc ([1, 2, 1, 2] : List (ZMod 3))
    let g₂ : (ZMod 3)[X] := polyFromDesc ([1, 2] : List (ZMod 3))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 4 g₁, TauCeti.cyclicCodeOfGenPoly 4 g₂]
    Nat.Prime 3 ∧ 3 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 3) - 1 ∧
      Nat.Coprime 4 (Fintype.card (ZMod 3)) ∧ 1 ≤ 4 ∧ IsUnit M ∧
      M * Mᵀ = (2 : ZMod 3) • 1 ∧ ((2 : ZMod 3) ≠ 0) ∧
      (∃ c : ZMod 3, c ≠ 0 ∧ (2 : ZMod 3) ^ 2 = c ^ 2) ∧ 2 * 4 = 8 ∧
      g₁ ∣ X ^ 4 - 1 ∧ g₂ ∣ X ^ 4 - 1 ∧ g₁.IsSelfReciprocalPoly ∧
      g₂.IsSelfReciprocalPoly ∧ TauCeti.IsCyclicCode code ∧ Submodule.IsLCD code ∧
      ¬ Module.Free (RingR (ZMod 3) 2) code ∧ Submodule.IsLCD (grayImage α hα hroots M code) ∧
      Module.finrank (ZMod 3) (grayImage α hα hroots M code) = 4 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 4) → ZMod 3)).hammingMinDist = 4 := by
  exact table3_d4_row 3 4 8 4 true [2, 1, 2] 2 ![2, 1, 2] (by decide)

/-! ### Remark 1 (`main.tex:532-537`) -/

/-- **Remark 1(1) (`main.tex:534`)**: decreasing-coefficient vector convention exemplified by
$(1, 3, 0, 2, 4)$ representing $x^4 + 3x^3 + 2x + 4$ (over any commutative ring, and in
particular over $\mathbb{F}_5$). -/
theorem remark1_part1 {R : Type*} [CommRing R] :
    polyFromDesc ([1, 3, 0, 2, 4] : List R) = X ^ 4 + 3 * X ^ 3 + 2 * X + 4 := by
  simp only [polyFromDesc_quint, map_one, map_ofNat, map_zero, one_mul, zero_mul, add_zero]

/-- **Remark 1(2) (`main.tex:535`)**: Singleton-gap $n - k + 1 - d = 2$ equations for the nine
valid listed codes $[16,11,4], [20,15,4], [24,19,4], [32,27,4], [12,8,3], [12,7,4], [16,12,3],
[26,22,3], [50,45,4]$ and repaired Table 3 Row 9 $[26,21,4]$, together with the verified exact
Singleton gaps of all ten Table 3 codes (see `Errata.erratum_remark1_part2_gaps` for the printed
`46,21,4]` typo and the overstated remaining-codes claim). -/
theorem remark1_part2 :
    ((16 : ℤ) - 11 + 1 - 4 = 2 ∧ (20 : ℤ) - 15 + 1 - 4 = 2 ∧
      (24 : ℤ) - 19 + 1 - 4 = 2 ∧ (32 : ℤ) - 27 + 1 - 4 = 2 ∧
      (12 : ℤ) - 8 + 1 - 3 = 2 ∧ (12 : ℤ) - 7 + 1 - 4 = 2 ∧
      (16 : ℤ) - 12 + 1 - 3 = 2 ∧ (26 : ℤ) - 22 + 1 - 3 = 2 ∧
      (50 : ℤ) - 45 + 1 - 4 = 2 ∧ (26 : ℤ) - 21 + 1 - 4 = 2) ∧
    (let gap {q N : ℕ} (C : TauCeti.LinearCode (ZMod q) (Fin N)) : ℤ :=
        (N : ℤ) - Module.finrank (ZMod q) C + 1 - (C : Set (Fin N → ZMod q)).hammingMinDist;
      let img (q n : ℕ) [Fact (Nat.Prime q)] (h2 : (2 : ZMod q) ≠ 0)
          (L₁ L₂ : List (ZMod q)) : TauCeti.LinearCode (ZMod q) (Fin (2 * n)) :=
        let α := twoRoots (ZMod q)
        let hα := twoRoots_injective h2
        let hroots := twoRoots_pow_two (ZMod q)
        grayImage α hα hroots (Matrix.of ![![1, -1], ![1, 1]])
          (directSumRingCode α hα hroots
            ![TauCeti.cyclicCodeOfGenPoly n (polyFromDesc L₁),
              TauCeti.cyclicCodeOfGenPoly n (polyFromDesc L₂)]);
      gap (img 5 3 (by decide) [1, 1, 1] [1, 4]) = 0 ∧
      gap (img 5 6 (by decide) [1, 4] [1, 2, 2, 1]) = 1 ∧
      gap (img 5 12 (by decide) [1, 1, 2, 1, 1] [1, 4]) = 2 ∧
      gap (img 5 24 (by decide) [1, 2, 4, 4, 2, 1] [1, 4]) = 3 ∧
      gap (img 7 3 (by decide) [1, 6] [1, 1, 1]) = 0 ∧
      gap (img 7 6 (by decide) [1, 5, 2, 6] [1, 1]) = 1 ∧
      gap (img 7 8 (by decide) [1, 4, 4, 1] [1, 1]) = 1 ∧
      gap (img 7 25 (by decide) [1, 6] [1, 2, 4, 2, 1]) = 2 ∧
      gap (img 5 13 (by decide) [1, 1, 4, 1, 1] [1, 4]) = 2 ∧
      gap (img 3 4 (by decide) [1, 2, 1, 2] [1, 2]) = 1) := by
  refine ⟨by decide, ?_⟩
  intro gap img
  have r1 := table3_row1; have r2 := table3_row2; have r3 := table3_row3; have r4 := table3_row4
  have r5 := table3_row5; have r6 := table3_row6; have r7 := table3_row7; have r8 := table3_row8
  have r9 := table3_row9; have r10 := table3_row10
  dsimp only [gap, img]
  rw [r1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    r2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    r3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    r4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    r5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    r6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    r7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    r8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    r9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    r10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  decide

end Papers.arxiv_2106_07962
