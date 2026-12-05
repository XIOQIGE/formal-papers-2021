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

public import Papers.arxiv_2106_07962.ParityCheckDist

/-!
# Concrete Cyclic Code Examples over $R_{2,q}$ (Examples 2 & 4, Table 1 Rows 1–10)

Formal verification of Example 2 (`main.tex:352-372`), Example 4 Gray scaling matrix setup
(`main.tex:391-400`), and Table 1, Rows 1–10 (`main.tex:609-630`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `example2`, `example4_matrix_setup`, `table1_row1` – `table1_row10`.
-/

public section

namespace Papers.arxiv_2106_07962

open Finset Matrix Polynomial
open TauCeti (cyclicCodeOfGenPoly IsCyclicCode)

local instance instFactPrimeFiveCyclic : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSevenCyclic : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Private computable mirror checkers and Table 1 helpers -/

private def shiftStepMirror {R : Type*} [Ring R] {d : ℕ} (t r : Fin d → R) : Fin d → R :=
  fun l ↦ if hd : 0 < d then (if l.1 = 0 then 0 else r ⟨l.1 - 1, by omega⟩) -
    r ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ * t l else 0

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
  (List.range n).all fun k ↦ if k = 0 then true
    else (List.finRange d).any fun l : Fin d ↦ (l.1 != 0) && (remCoeffMirror t k l != 0)

private lemma noBinomialDvdCheck_of_mirror {R : Type*} [Ring R] [DecidableEq R] (n : ℕ) {d : ℕ}
    (t : Fin d → R) (h : noBinCheckMirror n t = true) : noBinomialDvdCheck n t = true := by
  rw [noBinomialDvdCheck_def]; simpa only [noBinCheckMirror, polyRemCoeff_eq_mirror] using h

private def noTriPairMirror {R : Type*} [Ring R] [DecidableEq R] {d : ℕ} (t : Fin d → R)
    (i j : ℕ) : Bool :=
  let r₁ := remCoeffMirror t i; let r₂ := remCoeffMirror t j
  ((List.finRange d).filter fun m : Fin d ↦ (m.1 != 0) && (r₁ m != 0)).all fun m : Fin d ↦
    ((List.finRange d).any fun k : Fin d ↦ (k.1 != 0) && (r₁ m * r₂ k != r₂ m * r₁ k)) ||
    (r₁ m * r₂ ⟨0, Fin.pos m⟩ == r₂ m * r₁ ⟨0, Fin.pos m⟩)

private def noTriRangeMirror {R : Type*} [Ring R] [DecidableEq R] (n lo hi : ℕ) {d : ℕ}
    (t : Fin d → R) : Bool :=
  (List.range (hi - lo)).all fun δ ↦ let i := lo + δ
    if i = 0 then true else (List.range (n - (i + 1))).all fun ε ↦ noTriPairMirror t i (i + 1 + ε)

private lemma noTrinomialDvdCheck_of_mirror2 {R : Type*} [Ring R] [DecidableEq R] {n : ℕ}
    (mid : ℕ) (h1 : 1 ≤ mid) (h2 : mid ≤ n) {d : ℕ} (t : Fin d → R)
    (hlo : noTriRangeMirror n 1 mid t = true) (hhi : noTriRangeMirror n mid n t = true) :
    noTrinomialDvdCheck n t = true := by
  have hrw : ∀ lo hi, noTrinomialRangeCheck n lo hi t = noTriRangeMirror n lo hi t := fun _ _ ↦ by
    rw [noTrinomialRangeCheck_def]
    simp only [noTriRangeMirror, noTriPairMirror, noTrinomialPairAt_def, polyRemCoeff_eq_mirror]
  exact noTrinomialDvdCheck_of_split mid h1 h2 t (hrw 1 mid ▸ hlo) (hrw mid n ▸ hhi)

private def tailVec {R : Type*} [Zero R] (L : List R) : Fin L.length → R :=
  fun l ↦ (L.reverse[l.1]?).getD 0

private lemma tailVec_eq_coeff {R : Type*} [Semiring R] (L : List R) (l : Fin L.length) :
    tailVec L l = (polyFromDesc ((1 : R) :: L)).coeff l := by
  rw [tailVec, coeff_polyFromDesc, List.reverse_cons, List.getElem?_append_left (by simp)]

private lemma dvd_X_pow_sub_one_of_mirror {R : Type*} [CommRing R] [Nontrivial R] [DecidableEq R]
    (n : ℕ) (L : List R) [NeZero L.length]
    (h : ((List.finRange L.length).all fun l : Fin L.length ↦
      remCoeffMirror (tailVec L) n l == if l.1 = 0 then (1 : R) else 0) = true) :
    polyFromDesc ((1 : R) :: L) ∣ X ^ n - 1 := by
  have hc : ∀ l : Fin L.length, polyRemCoeff (tailVec L) n l = if l.1 = 0 then 1 else 0 :=
    fun l ↦ by simpa [polyRemCoeff_eq_mirror] using List.all_eq_true.mp h l (List.mem_finRange l)
  have hsum : ∑ l : Fin L.length, C (polyRemCoeff (tailVec L) n l) * X ^ (l : ℕ) = 1 := by
    rw [Finset.sum_eq_single ⟨0, NeZero.pos L.length⟩]
    · simp [hc 0]
    · exact fun l _ hl0 ↦ by simp [hc l, show (l : ℕ) ≠ 0 from fun e ↦ hl0 (Fin.ext e)]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  exact hsum ▸ dvd_X_pow_sub_sum_polyRemCoeff (monic_polyFromDesc_cons_one L)
    (natDegree_polyFromDesc_cons one_ne_zero L) (tailVec L) (tailVec_eq_coeff L) n

private lemma reverse_polyFromDesc_cons_one {R : Type*} [CommRing R] [Nontrivial R] (K : List R) :
    (polyFromDesc ((1 : R) :: K)).reverse = polyFromDesc (((1 : R) :: K).reverse) := by
  ext k; rw [Polynomial.coeff_reverse, natDegree_polyFromDesc_cons (one_ne_zero : (1 : R) ≠ 0) K,
    coeff_polyFromDesc, coeff_polyFromDesc, List.reverse_reverse]
  by_cases hk : k ≤ K.length
  · rw [Polynomial.revAt_le hk, List.getElem?_reverse (by rw [List.length_cons]; omega),
      show ((1 : R) :: K).length - 1 - (K.length - k) = k by rw [List.length_cons]; omega]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega : K.length < k), List.getElem?_eq_none
      (by rw [List.length_reverse, List.length_cons]; omega),
      List.getElem?_eq_none (by rw [List.length_cons]; omega)]

private lemma eq_of_sub_eq_nat_mul {q : ℕ} (c : ℕ) [c.AtLeastTwo]
    (hc : (OfNat.ofNat c : ZMod q) = 0) {p₁ p₂ r : (ZMod q)[X]}
    (h : p₁ - p₂ = OfNat.ofNat c * r) : p₁ = p₂ := by
  rw [show (OfNat.ofNat c : (ZMod q)[X]) = 0 by rw [← map_ofNat C c, hc, map_zero], zero_mul] at h
  exact sub_eq_zero.mp h

private lemma polyToCodeword_polyFromDesc_eq {R : Type*} [Semiring R] (n : ℕ) (L : List R)
    (v : Fin n → R) (hv : ∀ j : Fin n, (L.reverse[j.1]?).getD 0 = v j) :
    TauCeti.polyToCodeword n (polyFromDesc L) = v := by
  ext j; rw [TauCeti.polyToCodeword_apply, coeff_polyFromDesc, hv j]

private lemma cw_mem_of_dvd {F : Type*} [Field F] {n : ℕ} {a : F} (ha : a ≠ 0) (L : List F)
    (hlen : L.length < n) {g : F[X]} (hd : g ∣ polyFromDesc (a :: L)) :
    TauCeti.polyToCodeword n (polyFromDesc (a :: L)) ∈ TauCeti.cyclicCodeOfGenPoly n g :=
  TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt
    (Polynomial.degree_le_natDegree.trans_lt
      (Nat.cast_lt.mpr ((natDegree_polyFromDesc_cons ha L).symm ▸ hlen))) hd

private lemma cw_ne_zero_at {F : Type*} [Zero F] {n : ℕ} {s v : Fin n → F} (hs : s = v)
    (j : Fin n) (hj : v j ≠ 0) : s ≠ 0 := fun h ↦ hj (congrFun (hs.symm.trans h) j)

private lemma isCyclicCode_directSum_cyclic_e2 {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    TauCeti.IsCyclicCode (directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂]) := by
  rw [show ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂] =
      (fun i : Fin 2 ↦ TauCeti.cyclicCodeOfGenPoly n (![g₁, g₂] i)) from
    funext fun i ↦ by fin_cases i <;> rfl]
  exact isCyclicCode_directSum_cyclic α hα hroots ![g₁, g₂] fun i ↦ by fin_cases i <;> assumption

private lemma crtPair_mem_and_ne_zero {F : Type*} [Field F] {n : ℕ}
    (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M) (C₀ C₁ : TauCeti.LinearCode F (Fin n))
    (s₀ s₁ : Fin n → F) (hs₀ : s₀ ∈ C₀) (hs₁ : s₁ ∈ C₁) (hne : s₀ ≠ 0 ∨ s₁ ≠ 0) :
    let v : Fin n → RingR F 2 := fun j ↦ algebraMap F (RingR F 2) (s₀ j) * crtIdempotent α 0 +
      algebraMap F (RingR F 2) (s₁ j) * crtIdempotent α 1
    v ∈ directSumRingCode α hα hroots ![C₀, C₁] ∧ grayMap α hα hroots M n v ≠ 0 := by
  intro v
  refine ⟨(mem_directSumRingCode_iff_exists _ _ _ _ _).mpr ⟨![s₀, s₁],
    fun i ↦ by fin_cases i <;> assumption, funext fun j ↦ by simp [v, Fin.sum_univ_two]⟩,
    fun h0 ↦ ?_⟩
  have hv0 : v = 0 := (grayMap_bijective α hα hroots hM n).injective (h0.trans (map_zero _).symm)
  rcases hne with h | h <;> apply h <;> ext j
  · simpa [v] using congrArg (fun r ↦ ringRCrtEquiv α hα hroots r 0) (congrFun hv0 j)
  · simpa [v] using congrArg (fun r ↦ ringRCrtEquiv α hα hroots r 1) (congrFun hv0 j)

private lemma crtPair_hammingNorm_le {F : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M) (C₀ C₁ : TauCeti.LinearCode F (Fin n))
    (s₀ s₁ : Fin n → F) (hs₀ : s₀ ∈ C₀) (hs₁ : s₁ ∈ C₁) (hne : s₀ ≠ 0 ∨ s₁ ≠ 0)
    (hwt : ∑ j : Fin n, hammingNorm (![s₀ j, s₁ j] ᵥ* M) ≤ d) :
    grayImage α hα hroots M (directSumRingCode α hα hroots ![C₀, C₁]) ≠ ⊥ ∧
      (grayImage α hα hroots M (directSumRingCode α hα hroots ![C₀, C₁]) :
        Set (Fin (2 * n) → F)).hammingMinDist ≤ d := by
  obtain ⟨hv_mem, hgv0⟩ := crtPair_mem_and_ne_zero α hα hroots hM C₀ C₁ s₀ s₁ hs₀ hs₁ hne
  let v : Fin n → RingR F 2 := fun j ↦ algebraMap F (RingR F 2) (s₀ j) * crtIdempotent α 0 +
    algebraMap F (RingR F 2) (s₁ j) * crtIdempotent α 1
  have hnorm_le : hammingNorm (grayMap α hα hroots M n v) ≤ d := by
    rw [hammingNorm_grayMap, grayWordWeight_def]
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hwt
    rw [grayWeight_def, grayMapSingle_def, show ringRCrtEquiv α hα hroots (v j) = ![s₀ j, s₁ j]
      from funext fun i ↦ by fin_cases i <;> simp [v]]
  exact hammingMinDist_le_of_mem_ne_zero
    ((mem_grayImage α hα hroots M _ _).mpr ⟨v, hv_mem, rfl⟩) hgv0 hnorm_le

private lemma hammingNorm_polyToCodeword_X_add_C {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (hn : 2 ≤ n) {a : F} (ha : a ≠ 0) :
    TauCeti.polyToCodeword n (X + C a) ∈ TauCeti.cyclicCodeOfGenPoly n (X + C a) ∧
      TauCeti.polyToCodeword n (X + C a) ≠ 0 ∧
      hammingNorm (TauCeti.polyToCodeword n (X + C a)) = 2 := by
  set s := TauCeti.polyToCodeword n (X + C a)
  have hdeg : (X + C a : F[X]).degree < (n : WithBot ℕ) := by
    rw [degree_eq_natDegree (X_add_C_ne_zero a), natDegree_X_add_C a]; exact Nat.cast_lt.mpr hn
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ s j ≠ 0) =
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, s,
      TauCeti.polyToCodeword_apply, Fin.ext_iff]
    by_cases hj0 : (j : ℕ) = 0; · simp [hj0, ha]
    · by_cases hj1 : (j : ℕ) = 1 <;> simp [coeff_X, coeff_C, hj0, hj1, Ne.symm]
  exact ⟨TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg dvd_rfl,
    cw_ne_zero_at rfl ⟨1, by omega⟩ (by simp [s, TauCeti.polyToCodeword_apply]), by
      change (Finset.univ.filter fun j : Fin n ↦ s j ≠ 0).card = 2
      rw [hfilt, Finset.card_pair (fun h ↦ by simp [Fin.ext_iff] at h)]⟩

private lemma gray_dist_eq_four {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (hn : 2 ≤ n)
    (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M) (h00 : M 0 0 ≠ 0) (h01 : M 0 1 ≠ 0)
    (h10 : M 1 0 ≠ 0) (h11 : M 1 1 ≠ 0) (C₀ C₁ : TauCeti.LinearCode F (Fin n)) (a : F)
    (ha : a ≠ 0) (hw : TauCeti.polyToCodeword n (X + C a) ∈ C₀ ∨
      TauCeti.polyToCodeword n (X + C a) ∈ C₁)
    (hlb : ((∀ v ∈ C₀, v ≠ 0 → 4 ≤ hammingNorm v) ∧ (∀ v ∈ C₁, v ≠ 0 → 2 ≤ hammingNorm v)) ∨
      ((∀ v ∈ C₀, v ≠ 0 → 2 ≤ hammingNorm v) ∧ (∀ v ∈ C₁, v ≠ 0 → 4 ≤ hammingNorm v))) :
    (grayImage α hα hroots M (directSumRingCode α hα hroots ![C₀, C₁]) :
      Set (Fin (2 * n) → F)).hammingMinDist = 4 := by
  set s := TauCeti.polyToCodeword n (X + C a)
  obtain ⟨-, hne0, hnorm⟩ := hammingNorm_polyToCodeword_X_add_C (n := n) hn ha
  have ⟨hne_bot, hle4⟩ : grayImage α hα hroots M (directSumRingCode α hα hroots ![C₀, C₁]) ≠ ⊥ ∧
      (grayImage α hα hroots M (directSumRingCode α hα hroots ![C₀, C₁]) :
        Set (Fin (2 * n) → F)).hammingMinDist ≤ 4 := by
    rcases hw with hw | hw
    · obtain ⟨hv, hgv⟩ := crtPair_mem_and_ne_zero α hα hroots hM C₀ C₁ s 0 hw
        (Submodule.zero_mem _) (Or.inl hne0)
      have hbd := (hammingNorm_grayMap_e2_bounds α hα hroots hM h00 h01 h10 h11 s 0).2.2.2 rfl
      exact hammingMinDist_le_of_mem_ne_zero
        ((mem_grayImage α hα hroots M _ _).mpr ⟨_, hv, rfl⟩) hgv (by rw [hbd, hnorm])
    · obtain ⟨hv, hgv⟩ := crtPair_mem_and_ne_zero α hα hroots hM C₀ C₁ 0 s
        (Submodule.zero_mem _) hw (Or.inr hne0)
      have hbd := (hammingNorm_grayMap_e2_bounds α hα hroots hM h00 h01 h10 h11 0 s).2.2.1 rfl
      exact hammingMinDist_le_of_mem_ne_zero
        ((mem_grayImage α hα hroots M _ _).mpr ⟨_, hv, rfl⟩) hgv (by rw [hbd, hnorm])
  exact Nat.le_antisymm hle4
    (four_le_hammingMinDist_grayImage_e2_of_comp α hα hroots hM h00 h01 h10 h11 hne_bot hlb)

private lemma dvd_X_pow_sub_one_pair {q : ℕ} (n : ℕ) (a : ZMod q) [Fact (Nat.Prime q)]
    (h : (-a) ^ n = 1) : polyFromDesc ([1, a] : List (ZMod q)) ∣ X ^ n - 1 := by
  rw [show polyFromDesc ([1, a] : List (ZMod q)) = X - C (-a) by simp [sub_neg_eq_add],
    dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, h, sub_self]

private lemma pair_cw_mem {q : ℕ} [Fact (Nat.Prime q)] {n : ℕ} (hn : 2 ≤ n) (a : ZMod q)
    (ha : a ≠ 0) : TauCeti.polyToCodeword n (X + C a) ∈
      TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ([1, a] : List (ZMod q))) := by
  simpa using (hammingNorm_polyToCodeword_X_add_C (n := n) hn ha).1

private lemma two_le_of_pair {q : ℕ} [Fact (Nat.Prime q)] (n : ℕ) (a : ZMod q) (ha : a ≠ 0) :
    ∀ v ∈ TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ([1, a] : List (ZMod q))),
      v ≠ 0 → 2 ≤ hammingNorm v := fun _ hv hv0 ↦
  two_le_hammingNorm_of_mem_cyclicCodeOfGenPoly
    (by rw [natDegree_polyFromDesc_cons one_ne_zero]; simp) (by rw [coeff_polyFromDesc]; exact ha)
    hv hv0

private lemma three_le_of_mirror {q : ℕ} [Fact (Nat.Prime q)] (n : ℕ) (L : List (ZMod q))
    [NeZero L.length] (hc0 : tailVec L ⟨0, NeZero.pos L.length⟩ ≠ 0)
    (hbin : noBinCheckMirror n (tailVec L) = true) :
    ∀ v ∈ TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L)),
      v ≠ 0 → 3 ≤ hammingNorm v := fun _ hv hv0 ↦
  three_le_hammingNorm_of_dvd (monic_polyFromDesc_cons_one L)
    (natDegree_polyFromDesc_cons one_ne_zero L)
    (tailVec_eq_coeff L ⟨0, NeZero.pos L.length⟩ ▸ hc0)
    (tailVec L) (tailVec_eq_coeff L) (noBinomialDvdCheck_of_mirror n _ hbin) hv hv0

private lemma four_le_of_mirror {q : ℕ} [Fact (Nat.Prime q)] (n : ℕ) (L : List (ZMod q))
    [NeZero L.length] (hc0 : tailVec L ⟨0, NeZero.pos L.length⟩ ≠ 0)
    (hbin : noBinCheckMirror n (tailVec L) = true) (mid : ℕ) (h1 : 1 ≤ mid) (h2 : mid ≤ n)
    (hlo : noTriRangeMirror n 1 mid (tailVec L) = true)
    (hhi : noTriRangeMirror n mid n (tailVec L) = true) :
    ∀ v ∈ TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L)),
      v ≠ 0 → 4 ≤ hammingNorm v := fun _ hv hv0 ↦
  four_le_hammingNorm_of_dvd (monic_polyFromDesc_cons_one L)
    (natDegree_polyFromDesc_cons one_ne_zero L)
    (tailVec_eq_coeff L ⟨0, NeZero.pos L.length⟩ ▸ hc0)
    (tailVec L) (tailVec_eq_coeff L) (noBinomialDvdCheck_of_mirror n _ hbin)
    (noTrinomialDvdCheck_of_mirror2 mid h1 h2 _ hlo hhi) hv hv0

/-! ### Example 2 and Example 4 matrix setup (`main.tex:352-372, 391-400`) -/

/-- **Example 2 (`main.tex:352-372`)**: for $e = 2, q = 5, n = 10$,
$R_{2,5}$ has CRT idempotents $\mu_1 = \frac{1+u}{2}$ and $\mu_2 = \frac{1-u}{2}$, Gray matrix
$M = \begin{pmatrix} 3 & 2 \\ 2 & 2 \end{pmatrix}$ ($M M^T = 3 I_2$),
$x^{10} - 1 = (x+1)^5(x+4)^5$, and cyclic code $\langle \mu_1(x+4) + \mu_2(x^4+3x^3+2x+4)\rangle$
with Gray image $[20, 15, 4]$. -/
theorem example2 :
    let α := twoRoots (ZMod 5); have hα := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hroots := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![3, 2], ![2, 2]]
    let g₁ : (ZMod 5)[X] := polyFromDesc [1, 4]
    let g₂ : (ZMod 5)[X] := polyFromDesc [1, 3, 0, 2, 4]
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 10 g₁, TauCeti.cyclicCodeOfGenPoly 10 g₂]
    (crtIdempotent α 0 = Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set (ZMod 5)[X]))
        (C (2⁻¹ : ZMod 5) * (1 + X))) ∧
      (crtIdempotent α 1 = Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set (ZMod 5)[X]))
        (C (2⁻¹ : ZMod 5) * (1 - X))) ∧
      (∀ a₀ a₁ : ZMod 5, grayMapSingle α hα hroots M
          (algebraMap (ZMod 5) (RingR (ZMod 5) 2) a₀ +
            ringRVar (ZMod 5) 2 * algebraMap (ZMod 5) (RingR (ZMod 5) 2) a₁) =
          ![a₀ + a₁, a₀ - a₁] ᵥ* M) ∧
      IsUnit M ∧ M * Mᵀ = (3 : ZMod 5) • 1 ∧ (3 : ZMod 5) ≠ 0 ∧
      (∃ c : ZMod 5, c ≠ 0 ∧ (3 : ZMod 5) ^ 2 = c ^ 2) ∧
      (X ^ 10 - 1 : (ZMod 5)[X]) = (X + 1) ^ 5 * (X + 4) ^ 5 ∧ g₂ = (X + 1) * (X + 4) ^ 3 ∧
      2 * 10 = 20 ∧ g₁ ∣ X ^ 10 - 1 ∧ g₂ ∣ X ^ 10 - 1 ∧ TauCeti.IsCyclicCode code ∧
      Module.finrank (ZMod 5) (grayImage α hα hroots M code) = 15 ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 10) → ZMod 5)).hammingMinDist = 4 := by
  intro α hα hroots M g₁ g₂ code
  obtain ⟨hμ₀, hμ₁, hdecomp⟩ := tableA_row1_crt (ZMod 5) (by decide : (2 : ZMod 5) ≠ 0)
  rw [← twoRoots_def (ZMod 5)] at hμ₀ hμ₁ hdecomp
  have hgray : ∀ a₀ a₁ : ZMod 5, grayMapSingle α hα hroots M
      (algebraMap (ZMod 5) (RingR (ZMod 5) 2) a₀ +
        ringRVar (ZMod 5) 2 * algebraMap (ZMod 5) (RingR (ZMod 5) 2) a₁) =
      ![a₀ + a₁, a₀ - a₁] ᵥ* M := fun a₀ a₁ ↦ by
    rw [grayMapSingle_def, hdecomp a₀ a₁]; congr 1; ext i; fin_cases i <;> simp [α]
  have hMMT : M * Mᵀ = (3 : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hunit := isUnit_of_mul_transpose_eq_smul (by decide : (3 : ZMod 5) ≠ 0) hMMT
  have hfac : (X ^ 10 - 1 : (ZMod 5)[X]) = (X + 1) ^ 5 * (X + 4) ^ 5 := by
    have h4 : (4 : (ZMod 5)[X]) = -1 := by
      rw [← map_ofNat C 4, (by decide : (4 : ZMod 5) = -1), map_neg, map_one]
    exact (eq_of_sub_eq_nat_mul 5 (by decide)
      (r := -X ^ 8 + 2 * X ^ 6 - 2 * X ^ 4 + X ^ 2) (by rw [h4]; ring)).symm
  have hg2_fac : g₂ = (X + 1) * (X + 4) ^ 3 := (eq_of_sub_eq_nat_mul 5 (by decide)
    (r := 2 * X ^ 3 + 12 * X ^ 2 + 22 * X + 12) (by
      simp only [g₂, polyFromDesc_def, List.foldl_cons, List.foldl_nil, map_ofNat, C_1, C_0]
      ring)).symm
  have hd1 : g₁ ∣ X ^ 10 - 1 := by
    rw [hfac, show g₁ = X + 4 by simp [g₁, map_ofNat]]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have hd2 : g₂ ∣ X ^ 10 - 1 :=
    hfac ▸ hg2_fac ▸ mul_dvd_mul (dvd_pow_self _ (by decide)) (pow_dvd_pow _ (by decide))
  let L : List (ZMod 5) := [3, 0, 2, 4]
  refine ⟨hμ₀, hμ₁, hgray, hunit, hMMT, by decide, ⟨2, by decide, by decide⟩, hfac, hg2_fac, rfl,
    hd1, hd2, isCyclicCode_directSum_cyclic_e2 α hα hroots hd1 hd2, ?_,
    gray_dist_eq_four (by omega) α hα hroots hunit (by decide) (by decide) (by decide) (by decide)
      _ _ 4 (by decide) (Or.inl (pair_cw_mem (by omega) 4 (by decide)))
      (Or.inr ⟨two_le_of_pair 10 4 (by decide), four_le_of_mirror 10 L (by decide) (by decide) 5
        (by omega) (by omega) (by decide) (by decide)⟩)⟩
  rw [finrank_grayImage_directSum_cyclic_e2 α hα hroots hunit hd1 hd2,
    natDegree_polyFromDesc_cons one_ne_zero [4], natDegree_polyFromDesc_cons one_ne_zero L]; rfl

/-- **Example 4 matrix setup (`main.tex:391-400`)**: over any field $F$ with $2 \neq 0$ and
$8 \neq 0$, $M = \begin{pmatrix} -2 & 2 \\ 2 & 2 \end{pmatrix}$ satisfies $M M^T = 8 I_2$,
`IsUnit M`, and has all four entries nonzero. -/
theorem example4_matrix_setup {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h8 : (8 : F) ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![-2, 2], ![2, 2]]
    IsUnit M ∧ M * Mᵀ = (8 : F) • (1 : Matrix (Fin 2) (Fin 2) F) ∧
      M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0 := by
  intro M
  have hMMT : M * Mᵀ = (8 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  exact ⟨isUnit_of_mul_transpose_eq_smul h8 hMMT, hMMT, neg_ne_zero.mpr h2, h2, h2, h2⟩

/-! ### Private Table 1 parameter, cyclicity, and distance orchestrators -/

private lemma zmod_facts {q : ℕ} [NeZero q] (hq : q = 5 ∨ q = 7) :
    q ≠ 2 ∧ 2 ∣ Fintype.card (ZMod q) - 1 ∧ (8 : ZMod q) ≠ 0 ∧
      (∃ u : ZMod q, u ≠ 0 ∧ (8 : ZMod q) ^ 2 = u ^ 2) := by
  rw [ZMod.card]; rcases hq with rfl | rfl
  · exact ⟨by decide, by decide, by decide, 2, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, 1, by decide, by decide⟩

private noncomputable abbrev Table1Row (q n N k d : ℕ) [Fact (Nat.Prime q)]
    (h2q : (2 : ZMod q) ≠ 0) (L₁ L₂ : List (ZMod q)) : Prop :=
  let α := twoRoots (ZMod q); have hα := twoRoots_injective h2q
  have hr := twoRoots_pow_two (ZMod q)
  let M : Matrix (Fin 2) (Fin 2) (ZMod q) := Matrix.of ![![-2, 2], ![2, 2]]
  let g₁ := polyFromDesc ((1 : ZMod q) :: L₁); let g₂ := polyFromDesc ((1 : ZMod q) :: L₂)
  let c := directSumRingCode α hα hr
    ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂]
  Nat.Prime q ∧ q ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod q) - 1 ∧ 1 ≤ n ∧ IsUnit M ∧
    M * Mᵀ = (8 : ZMod q) • 1 ∧ (8 : ZMod q) ≠ 0 ∧ (∃ u : ZMod q, u ≠ 0 ∧
    (8 : ZMod q) ^ 2 = u ^ 2) ∧ 2 * n = N ∧ g₁ ∣ X ^ n - 1 ∧ g₂ ∣ X ^ n - 1 ∧
    TauCeti.IsCyclicCode c ∧ Module.finrank (ZMod q) (grayImage α hα hr M c) = k ∧
    (grayImage α hα hr M c : Set (Fin (2 * n) → ZMod q)).hammingMinDist = d

private lemma table1_zmod_mk {q n N k d : ℕ} [Fact (Nat.Prime q)] [NeZero n]
    (hq : q = 5 ∨ q = 7) (h2q : (2 : ZMod q) ≠ 0) (hN : 2 * n = N) (L₁ L₂ : List (ZMod q))
    (hd1 : polyFromDesc ((1 : ZMod q) :: L₁) ∣ X ^ n - 1)
    (hd2 : polyFromDesc ((1 : ZMod q) :: L₂) ∣ X ^ n - 1)
    (hk : (n - L₁.length) + (n - L₂.length) = k)
    (hdist : (grayImage (twoRoots (ZMod q)) (twoRoots_injective h2q) (twoRoots_pow_two (ZMod q))
        (Matrix.of ![![-2, 2], ![2, 2]]) (directSumRingCode (twoRoots (ZMod q))
          (twoRoots_injective h2q) (twoRoots_pow_two (ZMod q))
          ![TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L₁)),
            TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L₂))]) :
        Set (Fin (2 * n) → ZMod q)).hammingMinDist = d) :
    Table1Row q n N k d h2q L₁ L₂ := by
  rcases zmod_facts hq with ⟨hq_odd, hdivq, h8q, hc8⟩
  obtain ⟨hunit, hMMT, -, -, -, -⟩ := example4_matrix_setup h2q h8q
  exact ⟨Fact.out, hq_odd, le_rfl, hdivq, NeZero.pos n, hunit, hMMT, h8q, hc8, hN, hd1, hd2,
    isCyclicCode_directSum_cyclic_e2 _ _ _ hd1 hd2,
    by rw [finrank_grayImage_directSum_cyclic_e2 _ _ _ hunit hd1 hd2,
      natDegree_polyFromDesc_cons one_ne_zero L₁, natDegree_polyFromDesc_cons one_ne_zero L₂]
       exact hk, hdist⟩

private lemma table1_zmod_d3 (q n N k : ℕ) [Fact (Nat.Prime q)] [NeZero n] (hq : q = 5 ∨ q = 7)
    (h2q : (2 : ZMod q) ≠ 0) (hN : 2 * n = N) (L₁ L₂ : List (ZMod q))
    (hd1 : polyFromDesc ((1 : ZMod q) :: L₁) ∣ X ^ n - 1)
    (hd2 : polyFromDesc ((1 : ZMod q) :: L₂) ∣ X ^ n - 1)
    (hk : (n - L₁.length) + (n - L₂.length) = k) (s₀ s₁ : Fin n → ZMod q)
    (hs₀ : s₀ ∈ TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L₁)))
    (hs₁ : s₁ ∈ TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L₂)))
    (hne : s₀ ≠ 0 ∨ s₁ ≠ 0) (hwt : ∑ j : Fin n, hammingNorm (![s₀ j, s₁ j] ᵥ*
      (Matrix.of ![![-2, 2], ![2, 2]] : Matrix (Fin 2) (Fin 2) (ZMod q))) ≤ 3)
    (hcomp : ((∀ v ∈ TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L₁)),
          v ≠ 0 → 3 ≤ hammingNorm v) ∧ (∀ v ∈ TauCeti.cyclicCodeOfGenPoly n
          (polyFromDesc ((1 : ZMod q) :: L₂)), v ≠ 0 → 2 ≤ hammingNorm v)) ∨
      ((∀ v ∈ TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L₁)),
          v ≠ 0 → 2 ≤ hammingNorm v) ∧ (∀ v ∈ TauCeti.cyclicCodeOfGenPoly n
          (polyFromDesc ((1 : ZMod q) :: L₂)), v ≠ 0 → 3 ≤ hammingNorm v))) :
    Table1Row q n N k 3 h2q L₁ L₂ := by
  let α := twoRoots (ZMod q); have hα := twoRoots_injective h2q
  have hr := twoRoots_pow_two (ZMod q)
  obtain ⟨hunit, -, h00, h01, h10, h11⟩ := example4_matrix_setup h2q (zmod_facts hq).2.2.1
  obtain ⟨hne_bot, hle3⟩ := crtPair_hammingNorm_le α hα hr hunit _ _ s₀ s₁ hs₀ hs₁ hne hwt
  exact table1_zmod_mk hq h2q hN L₁ L₂ hd1 hd2 hk (Nat.le_antisymm hle3
    (three_le_hammingMinDist_grayImage_e2_of_comp α hα hr hunit h00 h01 h10 h11 hne_bot hcomp))

private lemma table1_zmod_d3_deg2 (q n N k : ℕ) [Fact (Nat.Prime q)] [NeZero n]
    (hq : q = 5 ∨ q = 7) (h2q : (2 : ZMod q) ≠ 0) (hN : 2 * n = N) (L : List (ZMod q))
    [NeZero L.length] (a : ZMod q) (ha : a ≠ 0) (hc0 : tailVec L ⟨0, NeZero.pos L.length⟩ ≠ 0)
    (hd1 : polyFromDesc ((1 : ZMod q) :: L) ∣ X ^ n - 1) (ha_n : (-a) ^ n = 1)
    (hk : (n - L.length) + (n - 1) = k) (hbin : noBinCheckMirror n (tailVec L) = true)
    (hl : L.length < n) (r : (ZMod q)[X])
    (hdvd : polyFromDesc ((1 : ZMod q) :: L) = polyFromDesc ([1, a] : List (ZMod q)) * r)
    (v : Fin n → ZMod q) (hs : TauCeti.polyToCodeword n (polyFromDesc ((1 : ZMod q) :: L)) = v)
    (hv0 : v 0 ≠ 0) (hwt : ∑ j : Fin n, hammingNorm (![v j, v j] ᵥ*
      (Matrix.of ![![-2, 2], ![2, 2]] : Matrix (Fin 2) (Fin 2) (ZMod q))) ≤ 3) :
    Table1Row q n N k 3 h2q L [a] :=
  table1_zmod_d3 q n N k hq h2q hN L [a] hd1 (dvd_X_pow_sub_one_pair n a ha_n) hk _ _
    (cw_mem_of_dvd one_ne_zero L hl dvd_rfl) (cw_mem_of_dvd one_ne_zero L hl ⟨r, hdvd⟩)
    (Or.inl (cw_ne_zero_at hs 0 hv0)) (by rw [hs]; exact hwt)
    (Or.inl ⟨three_le_of_mirror n L hc0 hbin, two_le_of_pair n a ha⟩)

private lemma table1_zmod_d4_pair (q n N k : ℕ) [Fact (Nat.Prime q)] [NeZero n]
    (hq : q = 5 ∨ q = 7) (h2q : (2 : ZMod q) ≠ 0) (hN : 2 * n = N) (L₁ L₂ : List (ZMod q))
    (hd1 : polyFromDesc ((1 : ZMod q) :: L₁) ∣ X ^ n - 1)
    (hd2 : polyFromDesc ((1 : ZMod q) :: L₂) ∣ X ^ n - 1)
    (hk : (n - L₁.length) + (n - L₂.length) = k) (hn : 2 ≤ n) (a : ZMod q) (ha : a ≠ 0)
    (hw : TauCeti.polyToCodeword n (X + C a) ∈ TauCeti.cyclicCodeOfGenPoly n
        (polyFromDesc ((1 : ZMod q) :: L₁)) ∨ TauCeti.polyToCodeword n (X + C a) ∈
        TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L₂)))
    (hcomp : ((∀ v ∈ TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L₁)),
          v ≠ 0 → 4 ≤ hammingNorm v) ∧ (∀ v ∈ TauCeti.cyclicCodeOfGenPoly n
          (polyFromDesc ((1 : ZMod q) :: L₂)), v ≠ 0 → 2 ≤ hammingNorm v)) ∨
      ((∀ v ∈ TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L₁)),
          v ≠ 0 → 2 ≤ hammingNorm v) ∧ (∀ v ∈ TauCeti.cyclicCodeOfGenPoly n
          (polyFromDesc ((1 : ZMod q) :: L₂)), v ≠ 0 → 4 ≤ hammingNorm v))) :
    Table1Row q n N k 4 h2q L₁ L₂ := by
  obtain ⟨hunit, -, h00, h01, h10, h11⟩ := example4_matrix_setup h2q (zmod_facts hq).2.2.1
  exact table1_zmod_mk hq h2q hN L₁ L₂ hd1 hd2 hk
    (gray_dist_eq_four hn (twoRoots (ZMod q)) (twoRoots_injective h2q) (twoRoots_pow_two (ZMod q))
      hunit h00 h01 h10 h11 _ _ a ha hw hcomp)

private lemma table1_zmod_parityCheck (q n N k d : ℕ) [Fact (Nat.Prime q)] [NeZero n]
    (hq : q = 5 ∨ q = 7) (h2q : (2 : ZMod q) ≠ 0) (hN : 2 * n = N) (L₁ L₂ K₁ K₂ : List (ZMod q))
    (hgh1 : polyFromDesc ((1 : ZMod q) :: L₁) * polyFromDesc ((1 : ZMod q) :: K₁) = X ^ n - 1)
    (hgh2 : polyFromDesc ((1 : ZMod q) :: L₂) * polyFromDesc ((1 : ZMod q) :: K₂) = X ^ n - 1)
    (hk : (n - L₁.length) + (n - L₂.length) = k) (hd : 1 ≤ d) (hdN : d - 1 ≤ 2 * n)
    (hcheck : checkIncreasingFrom
      (flatGrayParityMatrix2 (Matrix.of ![![-2, 2], ![2, 2]] : Matrix (Fin 2) (Fin 2) (ZMod q))
        (shiftMatrixFromDesc n L₁.length ((1 :: K₁).reverse))
        (shiftMatrixFromDesc n L₂.length ((1 :: K₂).reverse)))
      (d - 1) 0 [] = true)
    (s₀ s₁ : Fin n → ZMod q)
    (hs₀ : s₀ ∈ TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L₁)))
    (hs₁ : s₁ ∈ TauCeti.cyclicCodeOfGenPoly n (polyFromDesc ((1 : ZMod q) :: L₂)))
    (hne : s₀ ≠ 0 ∨ s₁ ≠ 0) (hwt : ∑ j : Fin n, hammingNorm (![s₀ j, s₁ j] ᵥ*
      (Matrix.of ![![-2, 2], ![2, 2]] : Matrix (Fin 2) (Fin 2) (ZMod q))) ≤ d) :
    Table1Row q n N k d h2q L₁ L₂ := by
  let α := twoRoots (ZMod q); have hα := twoRoots_injective h2q
  have hr := twoRoots_pow_two (ZMod q)
  have h8q := (zmod_facts hq).2.2.1
  obtain ⟨hunit, hMMT, -, -, -, -⟩ := example4_matrix_setup h2q h8q
  obtain ⟨hne_bot, hled⟩ := crtPair_hammingNorm_le α hα hr hunit _ _ s₀ s₁ hs₀ hs₁ hne hwt
  have hpcm₀ := (natDegree_polyFromDesc_cons one_ne_zero L₁) ▸
    isParityCheckMatrix_shiftMatrixFromDesc hgh1 (reverse_polyFromDesc_cons_one K₁)
  have hpcm₁ := (natDegree_polyFromDesc_cons one_ne_zero L₂) ▸
    isParityCheckMatrix_shiftMatrixFromDesc hgh2 (reverse_polyFromDesc_cons_one K₂)
  exact table1_zmod_mk hq h2q hN L₁ L₂ ⟨_, hgh1.symm⟩ ⟨_, hgh2.symm⟩ hk (Nat.le_antisymm hled
    (le_hammingMinDist_of_checkIncreasing_sub_one hne_bot
      (isParityCheckMatrix_flatGrayParityMatrix2 α hα hr h8q hMMT hpcm₀ hpcm₁) hd hdN hcheck))

/-! ### Table 1, Rows 1–7 ($q = 5$, `main.tex:609-622`) -/

/-- **Table 1, Row 1 (`main.tex:609`)**: $q = 5$, $n = 4$, $g_1 = x + 4$, $g_2 = x^2 + 2x + 2$,
cyclic Gray image $[8, 5, 3]$ over $\mathbb{F}_5$. -/
theorem table1_row1 :
    let α := twoRoots (ZMod 5); have hα := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hr := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 5)[X] := polyFromDesc [1, 4]; let g₂ : (ZMod 5)[X] := polyFromDesc [1, 2, 2]
    let c := directSumRingCode α hα hr ![cyclicCodeOfGenPoly 4 g₁, cyclicCodeOfGenPoly 4 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧ 1 ≤ 4 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 5) • 1 ∧ (8 : ZMod 5) ≠ 0 ∧ (∃ u : ZMod 5, u ≠ 0 ∧ 8 ^ 2 = u ^ 2) ∧
      2 * 4 = 8 ∧ g₁ ∣ X ^ 4 - 1 ∧ g₂ ∣ X ^ 4 - 1 ∧ IsCyclicCode c ∧
      Module.finrank (ZMod 5) (grayImage α hα hr M c) = 5 ∧
      (grayImage α hα hr M c : Set (Fin (2 * 4) → ZMod 5)).hammingMinDist = 3 := by
  let L : List (ZMod 5) := [2, 2]; let p : (ZMod 5)[X] := polyFromDesc ([2, 4, 4] : List (ZMod 5))
  have hp1 : p = polyFromDesc ([1, 4] : List (ZMod 5)) * (2 * X + 1) :=
    (eq_of_sub_eq_nat_mul 5 (by decide) (r := X) (by
      simp only [p, polyFromDesc_def, List.foldl_cons, List.foldl_nil, map_ofNat, C_1]
      ring)).symm
  have hp2 : p = polyFromDesc ((1 : ZMod 5) :: L) * 2 := by
    simp only [p, L, polyFromDesc_def, List.foldl_cons, List.foldl_nil, map_ofNat, C_1]; ring
  have hs : TauCeti.polyToCodeword 4 p = ![4, 4, 2, 0] :=
    polyToCodeword_polyFromDesc_eq 4 _ _ (by decide)
  exact table1_zmod_d3 5 4 8 5 (Or.inl rfl) (by decide) rfl [4] L
    (dvd_X_pow_sub_one_pair 4 4 (by decide)) (dvd_X_pow_sub_one_of_mirror 4 L (by decide)) rfl _ _
    (cw_mem_of_dvd (by decide) [4, 4] (by decide) ⟨_, hp1⟩)
    (cw_mem_of_dvd (by decide) [4, 4] (by decide) ⟨_, hp2⟩)
    (Or.inl (cw_ne_zero_at hs 0 (by decide))) (by rw [hs]; decide)
    (Or.inr ⟨two_le_of_pair 4 4 (by decide), three_le_of_mirror 4 L (by decide) (by decide)⟩)

/-- **Table 1, Row 2 (`main.tex:611`)**: $q = 5$, $n = 4$, $g_1 = x^2 + 4x + 3$,
$g_2 = x^2 + 2x + 2$, cyclic Gray image $[8, 4, 4]$ via `ParityCheckDist`. -/
theorem table1_row2 :
    let α := twoRoots (ZMod 5); have hα := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hr := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 5)[X] := polyFromDesc [1, 4, 3]; let g₂ : (ZMod 5)[X] := polyFromDesc [1, 2, 2]
    let c := directSumRingCode α hα hr ![cyclicCodeOfGenPoly 4 g₁, cyclicCodeOfGenPoly 4 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧ 1 ≤ 4 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 5) • 1 ∧ (8 : ZMod 5) ≠ 0 ∧ (∃ u : ZMod 5, u ≠ 0 ∧ 8 ^ 2 = u ^ 2) ∧
      2 * 4 = 8 ∧ g₁ ∣ X ^ 4 - 1 ∧ g₂ ∣ X ^ 4 - 1 ∧ IsCyclicCode c ∧
      Module.finrank (ZMod 5) (grayImage α hα hr M c) = 4 ∧
      (grayImage α hα hr M c : Set (Fin (2 * 4) → ZMod 5)).hammingMinDist = 4 := by
  let L₁ : List (ZMod 5) := [4, 3]; let L₂ : List (ZMod 5) := [2, 2]
  let K₁ : List (ZMod 5) := [1, 3]; let K₂ : List (ZMod 5) := [3, 2]
  have hgh1 : polyFromDesc ((1 : ZMod 5) :: L₁) * polyFromDesc ((1 : ZMod 5) :: K₁) = X ^ 4 - 1 :=
    eq_of_sub_eq_nat_mul 5 (by decide) (r := X ^ 3 + 2 * X ^ 2 + 3 * X + 2) (by
      simp only [L₁, K₁, polyFromDesc_def, List.foldl_cons, List.foldl_nil, map_ofNat, C_1]; ring)
  have hgh2 : polyFromDesc ((1 : ZMod 5) :: L₂) * polyFromDesc ((1 : ZMod 5) :: K₂) = X ^ 4 - 1 :=
    eq_of_sub_eq_nat_mul 5 (by decide) (r := X ^ 3 + 2 * X ^ 2 + 2 * X + 1) (by
      simp only [L₂, K₂, polyFromDesc_def, List.foldl_cons, List.foldl_nil, map_ofNat, C_1]; ring)
  have hs0 : TauCeti.polyToCodeword 4 (polyFromDesc ((1 : ZMod 5) :: L₁)) = ![3, 4, 1, 0] :=
    polyToCodeword_polyFromDesc_eq 4 _ _ (by decide)
  have hs1 : TauCeti.polyToCodeword 4 (polyFromDesc ((1 : ZMod 5) :: L₂)) = ![2, 2, 1, 0] :=
    polyToCodeword_polyFromDesc_eq 4 _ _ (by decide)
  exact table1_zmod_parityCheck 5 4 8 4 4 (Or.inl rfl) (by decide) rfl L₁ L₂ K₁ K₂ hgh1 hgh2 rfl
    (by omega) (by omega) (by decide) _ _ (cw_mem_of_dvd one_ne_zero L₁ (by decide) dvd_rfl)
    (cw_mem_of_dvd one_ne_zero L₂ (by decide) dvd_rfl) (Or.inl (cw_ne_zero_at hs0 0 (by decide)))
    (by rw [hs0, hs1]; decide)

/-- **Table 1, Row 3 (`main.tex:613`)**: $q = 5$, $n = 4$, $g_1 = x^3 + 3x^2 + 4x + 2$,
$g_2 = x^3 + 4x^2 + x + 4$, cyclic Gray image $[8, 2, 6]$ via `ParityCheckDist`. -/
theorem table1_row3 :
    let α := twoRoots (ZMod 5); have hα := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hr := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 5)[X] := polyFromDesc [1, 3, 4, 2]
    let g₂ : (ZMod 5)[X] := polyFromDesc [1, 4, 1, 4]
    let c := directSumRingCode α hα hr ![cyclicCodeOfGenPoly 4 g₁, cyclicCodeOfGenPoly 4 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧ 1 ≤ 4 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 5) • 1 ∧ (8 : ZMod 5) ≠ 0 ∧ (∃ u : ZMod 5, u ≠ 0 ∧ 8 ^ 2 = u ^ 2) ∧
      2 * 4 = 8 ∧ g₁ ∣ X ^ 4 - 1 ∧ g₂ ∣ X ^ 4 - 1 ∧ IsCyclicCode c ∧
      Module.finrank (ZMod 5) (grayImage α hα hr M c) = 2 ∧
      (grayImage α hα hr M c : Set (Fin (2 * 4) → ZMod 5)).hammingMinDist = 6 := by
  let L₁ : List (ZMod 5) := [3, 4, 2]; let L₂ : List (ZMod 5) := [4, 1, 4]
  let K₁ : List (ZMod 5) := [2]; let K₂ : List (ZMod 5) := [1]
  have hgh1 : polyFromDesc ((1 : ZMod 5) :: L₁) * polyFromDesc ((1 : ZMod 5) :: K₁) = X ^ 4 - 1 :=
    eq_of_sub_eq_nat_mul 5 (by decide) (r := X ^ 3 + 2 * X ^ 2 + 2 * X + 1) (by
      simp only [L₁, K₁, polyFromDesc_def, List.foldl_cons, List.foldl_nil, map_ofNat, C_1]; ring)
  have hgh2 : polyFromDesc ((1 : ZMod 5) :: L₂) * polyFromDesc ((1 : ZMod 5) :: K₂) = X ^ 4 - 1 :=
    eq_of_sub_eq_nat_mul 5 (by decide) (r := X ^ 3 + X ^ 2 + X + 1) (by
      simp only [L₂, K₂, polyFromDesc_def, List.foldl_cons, List.foldl_nil, map_ofNat, C_1]; ring)
  have hs0 : TauCeti.polyToCodeword 4 (polyFromDesc ((1 : ZMod 5) :: L₁)) = ![2, 4, 3, 1] :=
    polyToCodeword_polyFromDesc_eq 4 _ _ (by decide)
  have hs1 : TauCeti.polyToCodeword 4 (polyFromDesc ((1 : ZMod 5) :: L₂)) = ![4, 1, 4, 1] :=
    polyToCodeword_polyFromDesc_eq 4 _ _ (by decide)
  exact table1_zmod_parityCheck 5 4 8 2 6 (Or.inl rfl) (by decide) rfl L₁ L₂ K₁ K₂ hgh1 hgh2 rfl
    (by omega) (by omega) (by decide) _ _ (cw_mem_of_dvd one_ne_zero L₁ (by decide) dvd_rfl)
    (cw_mem_of_dvd one_ne_zero L₂ (by decide) dvd_rfl) (Or.inl (cw_ne_zero_at hs0 0 (by decide)))
    (by rw [hs0, hs1]; decide)

/-- **Table 1, Row 4 (`main.tex:615`)**: $q = 5$, $n = 5$, $g_1 = x^2 + 3x + 1$, $g_2 = x + 4$,
cyclic Gray image $[10, 7, 3]$ over $\mathbb{F}_5$. -/
theorem table1_row4 :
    let α := twoRoots (ZMod 5); have hα := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hr := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 5)[X] := polyFromDesc [1, 3, 1]; let g₂ : (ZMod 5)[X] := polyFromDesc [1, 4]
    let c := directSumRingCode α hα hr ![cyclicCodeOfGenPoly 5 g₁, cyclicCodeOfGenPoly 5 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧ 1 ≤ 5 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 5) • 1 ∧ (8 : ZMod 5) ≠ 0 ∧ (∃ u : ZMod 5, u ≠ 0 ∧ 8 ^ 2 = u ^ 2) ∧
      2 * 5 = 10 ∧ g₁ ∣ X ^ 5 - 1 ∧ g₂ ∣ X ^ 5 - 1 ∧ IsCyclicCode c ∧
      Module.finrank (ZMod 5) (grayImage α hα hr M c) = 7 ∧
      (grayImage α hα hr M c : Set (Fin (2 * 5) → ZMod 5)).hammingMinDist = 3 := by
  let L : List (ZMod 5) := [3, 1]
  have hdvd : polyFromDesc ((1 : ZMod 5) :: L) =
      polyFromDesc ([1, 4] : List (ZMod 5)) * (X + 4) := (eq_of_sub_eq_nat_mul 5 (by decide)
    (r := X + 3) (by
      simp only [L, polyFromDesc_def, List.foldl_cons, List.foldl_nil, map_ofNat, C_1]
      ring)).symm
  exact table1_zmod_d3_deg2 5 5 10 7 (Or.inl rfl) (by decide) rfl L 4 (by decide) (by decide)
    (dvd_X_pow_sub_one_of_mirror 5 L (by decide)) (by decide) rfl (by decide) (by decide) _ hdvd
    ![1, 3, 1, 0, 0] (polyToCodeword_polyFromDesc_eq 5 _ _ (by decide)) (by decide) (by decide)

/-- **Table 1, Row 5 (`main.tex:617`)**: $q = 5$, $n = 5$, $g_1 = x + 4$,
$g_2 = x^3 + 2x^2 + 3x + 4$, cyclic Gray image $[10, 6, 4]$ over $\mathbb{F}_5$. -/
theorem table1_row5 :
    let α := twoRoots (ZMod 5); have hα := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hr := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 5)[X] := polyFromDesc [1, 4]; let g₂ : (ZMod 5)[X] := polyFromDesc [1, 2, 3, 4]
    let c := directSumRingCode α hα hr ![cyclicCodeOfGenPoly 5 g₁, cyclicCodeOfGenPoly 5 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧ 1 ≤ 5 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 5) • 1 ∧ (8 : ZMod 5) ≠ 0 ∧ (∃ u : ZMod 5, u ≠ 0 ∧ 8 ^ 2 = u ^ 2) ∧
      2 * 5 = 10 ∧ g₁ ∣ X ^ 5 - 1 ∧ g₂ ∣ X ^ 5 - 1 ∧ IsCyclicCode c ∧
      Module.finrank (ZMod 5) (grayImage α hα hr M c) = 6 ∧
      (grayImage α hα hr M c : Set (Fin (2 * 5) → ZMod 5)).hammingMinDist = 4 :=
  table1_zmod_d4_pair 5 5 10 6 (Or.inl rfl) (by decide) rfl [4] [2, 3, 4]
    (dvd_X_pow_sub_one_pair 5 4 (by decide)) (dvd_X_pow_sub_one_of_mirror 5 [2, 3, 4] (by decide))
    rfl (by omega) 4 (by decide) (Or.inl (pair_cw_mem (by omega) 4 (by decide)))
    (Or.inr ⟨two_le_of_pair 5 4 (by decide), four_le_of_mirror 5 [2, 3, 4] (by decide) (by decide)
      3 (by omega) (by omega) (by decide) (by decide)⟩)

/-- **Table 1, Row 6 (`main.tex:620`)**: $q = 5$, $n = 8$, $g_1 = x^3 + 3x^2 + 2x + 1$,
$g_2 = x^2 + 4x + 3$, cyclic Gray image $[16, 11, 4]$ via `ParityCheckDist`. -/
theorem table1_row6 :
    let α := twoRoots (ZMod 5); have hα := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hr := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 5)[X] := polyFromDesc [1, 3, 2, 1]
    let g₂ : (ZMod 5)[X] := polyFromDesc [1, 4, 3]
    let c := directSumRingCode α hα hr ![cyclicCodeOfGenPoly 8 g₁, cyclicCodeOfGenPoly 8 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧ 1 ≤ 8 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 5) • 1 ∧ (8 : ZMod 5) ≠ 0 ∧ (∃ u : ZMod 5, u ≠ 0 ∧ 8 ^ 2 = u ^ 2) ∧
      2 * 8 = 16 ∧ g₁ ∣ X ^ 8 - 1 ∧ g₂ ∣ X ^ 8 - 1 ∧ IsCyclicCode c ∧
      Module.finrank (ZMod 5) (grayImage α hα hr M c) = 11 ∧
      (grayImage α hα hr M c : Set (Fin (2 * 8) → ZMod 5)).hammingMinDist = 4 := by
  let L₁ : List (ZMod 5) := [3, 2, 1]; let L₂ : List (ZMod 5) := [4, 3]
  let K₁ : List (ZMod 5) := [2, 2, 4, 2, 4]; let K₂ : List (ZMod 5) := [1, 3, 0, 1, 1, 3]
  have hgh1 : polyFromDesc ((1 : ZMod 5) :: L₁) * polyFromDesc ((1 : ZMod 5) :: K₁) = X ^ 8 - 1 :=
    eq_of_sub_eq_nat_mul 5 (by decide)
      (r := X ^ 7 + 2 * X ^ 6 + 3 * X ^ 5 + 4 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1) (by
        simp only [L₁, K₁, polyFromDesc_def, List.foldl_cons, List.foldl_nil, map_ofNat, C_1]
        ring)
  have hgh2 : polyFromDesc ((1 : ZMod 5) :: L₂) * polyFromDesc ((1 : ZMod 5) :: K₂) = X ^ 8 - 1 :=
    eq_of_sub_eq_nat_mul 5 (by decide)
      (r := X ^ 7 + 2 * X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X ^ 2 + 3 * X + 2) (by
        simp only [L₂, K₂, polyFromDesc_def, List.foldl_cons, List.foldl_nil, map_ofNat, C_1, C_0]
        ring)
  let p₂ : (ZMod 5)[X] := polyFromDesc ([2, 0, 0, 0, 3] : List (ZMod 5))
  have hp₂ : p₂ = polyFromDesc ((1 : ZMod 5) :: L₂) * (2 * X ^ 2 + 2 * X + 1) :=
    (eq_of_sub_eq_nat_mul 5 (by decide) (r := 2 * X ^ 3 + 3 * X ^ 2 + 2 * X) (by
      simp only [L₂, p₂, polyFromDesc_def, List.foldl_cons, List.foldl_nil, map_ofNat, C_1, C_0]
      ring)).symm
  have hs1 : TauCeti.polyToCodeword 8 p₂ = ![3, 0, 0, 0, 2, 0, 0, 0] :=
    polyToCodeword_polyFromDesc_eq 8 _ _ (by decide)
  exact table1_zmod_parityCheck 5 8 16 11 4 (Or.inl rfl) (by decide) rfl L₁ L₂ K₁ K₂ hgh1 hgh2 rfl
    (by omega) (by omega) (by decide) 0 (TauCeti.polyToCodeword 8 p₂) (Submodule.zero_mem _)
    (cw_mem_of_dvd (by decide) [0, 0, 0, 3] (by decide) ⟨_, hp₂⟩)
    (Or.inr (cw_ne_zero_at hs1 0 (by decide))) (by rw [hs1]; decide)

/-- **Table 1, Row 7 (`main.tex:622`)**: $q = 5$, $n = 10$, $g_1 = x + 4$,
$g_2 = x^4 + 3x^3 + 2x + 4$, cyclic Gray image $[20, 15, 4]$ over $\mathbb{F}_5$. -/
theorem table1_row7 :
    let α := twoRoots (ZMod 5); have hα := twoRoots_injective (by decide : (2 : ZMod 5) ≠ 0)
    have hr := twoRoots_pow_two (ZMod 5)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 5)[X] := polyFromDesc [1, 4]
    let g₂ : (ZMod 5)[X] := polyFromDesc [1, 3, 0, 2, 4]
    let c := directSumRingCode α hα hr ![cyclicCodeOfGenPoly 10 g₁, cyclicCodeOfGenPoly 10 g₂]
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 5) - 1 ∧ 1 ≤ 10 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 5) • 1 ∧ (8 : ZMod 5) ≠ 0 ∧ (∃ u : ZMod 5, u ≠ 0 ∧ 8 ^ 2 = u ^ 2) ∧
      2 * 10 = 20 ∧ g₁ ∣ X ^ 10 - 1 ∧ g₂ ∣ X ^ 10 - 1 ∧ IsCyclicCode c ∧
      Module.finrank (ZMod 5) (grayImage α hα hr M c) = 15 ∧
      (grayImage α hα hr M c : Set (Fin (2 * 10) → ZMod 5)).hammingMinDist = 4 :=
  table1_zmod_d4_pair 5 10 20 15 (Or.inl rfl) (by decide) rfl [4] [3, 0, 2, 4]
    (dvd_X_pow_sub_one_pair 10 4 (by decide))
    (dvd_X_pow_sub_one_of_mirror 10 [3, 0, 2, 4] (by decide)) rfl (by omega) 4 (by decide)
    (Or.inl (pair_cw_mem (by omega) 4 (by decide)))
    (Or.inr ⟨two_le_of_pair 10 4 (by decide), four_le_of_mirror 10 [3, 0, 2, 4] (by decide)
      (by decide) 5 (by omega) (by omega) (by decide) (by decide)⟩)

/-! ### Table 1, Rows 8–10 ($q = 7$, `main.tex:625-630`) -/

/-- **Table 1, Row 8 (`main.tex:625`)**: $q = 7$, $n = 6$, $g_1 = x^2 + 5x + 6$, $g_2 = x + 2$,
cyclic Gray image $[12, 9, 3]$ over $\mathbb{F}_7$. -/
theorem table1_row8 :
    let α := twoRoots (ZMod 7); have hα := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hr := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 7)[X] := polyFromDesc [1, 5, 6]; let g₂ : (ZMod 7)[X] := polyFromDesc [1, 2]
    let c := directSumRingCode α hα hr ![cyclicCodeOfGenPoly 6 g₁, cyclicCodeOfGenPoly 6 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧ 1 ≤ 6 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 7) • 1 ∧ (8 : ZMod 7) ≠ 0 ∧ (∃ u : ZMod 7, u ≠ 0 ∧ 8 ^ 2 = u ^ 2) ∧
      2 * 6 = 12 ∧ g₁ ∣ X ^ 6 - 1 ∧ g₂ ∣ X ^ 6 - 1 ∧ IsCyclicCode c ∧
      Module.finrank (ZMod 7) (grayImage α hα hr M c) = 9 ∧
      (grayImage α hα hr M c : Set (Fin (2 * 6) → ZMod 7)).hammingMinDist = 3 := by
  let L : List (ZMod 7) := [5, 6]
  have hdvd : polyFromDesc ((1 : ZMod 7) :: L) =
      polyFromDesc ([1, 2] : List (ZMod 7)) * (X + 3) := by
    simp only [L, polyFromDesc_def, List.foldl_cons, List.foldl_nil, map_ofNat, C_1]; ring
  exact table1_zmod_d3_deg2 7 6 12 9 (Or.inr rfl) (by decide) rfl L 2 (by decide) (by decide)
    (dvd_X_pow_sub_one_of_mirror 6 L (by decide)) (by decide) rfl (by decide) (by decide) _ hdvd
    ![6, 5, 1, 0, 0, 0] (polyToCodeword_polyFromDesc_eq 6 _ _ (by decide)) (by decide) (by decide)

/-- **Table 1, Row 9 (`main.tex:627`)**: $q = 7$, $n = 7$, $g_1 = x^2 + 5x + 1$, $g_2 = x + 6$,
cyclic Gray image $[14, 11, 3]$ over $\mathbb{F}_7$. -/
theorem table1_row9 :
    let α := twoRoots (ZMod 7); have hα := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hr := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 7)[X] := polyFromDesc [1, 5, 1]; let g₂ : (ZMod 7)[X] := polyFromDesc [1, 6]
    let c := directSumRingCode α hα hr ![cyclicCodeOfGenPoly 7 g₁, cyclicCodeOfGenPoly 7 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧ 1 ≤ 7 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 7) • 1 ∧ (8 : ZMod 7) ≠ 0 ∧ (∃ u : ZMod 7, u ≠ 0 ∧ 8 ^ 2 = u ^ 2) ∧
      2 * 7 = 14 ∧ g₁ ∣ X ^ 7 - 1 ∧ g₂ ∣ X ^ 7 - 1 ∧ IsCyclicCode c ∧
      Module.finrank (ZMod 7) (grayImage α hα hr M c) = 11 ∧
      (grayImage α hα hr M c : Set (Fin (2 * 7) → ZMod 7)).hammingMinDist = 3 := by
  let L : List (ZMod 7) := [5, 1]
  have hdvd : polyFromDesc ((1 : ZMod 7) :: L) =
      polyFromDesc ([1, 6] : List (ZMod 7)) * (X + 6) := (eq_of_sub_eq_nat_mul 7 (by decide)
    (r := X + 5) (by
      simp only [L, polyFromDesc_def, List.foldl_cons, List.foldl_nil, map_ofNat, C_1]
      ring)).symm
  exact table1_zmod_d3_deg2 7 7 14 11 (Or.inr rfl) (by decide) rfl L 6 (by decide) (by decide)
    (dvd_X_pow_sub_one_of_mirror 7 L (by decide)) (by decide) rfl (by decide) (by decide) _ hdvd
    ![1, 5, 1, 0, 0, 0, 0] (polyToCodeword_polyFromDesc_eq 7 _ _ (by decide)) (by decide)
    (by decide)

/-- **Table 1, Row 10 (`main.tex:629`)**: $q = 7$, $n = 7$, $g_1 = x^3 + 4x^2 + 3x + 6$,
$g_2 = x + 6$, cyclic Gray image $[14, 10, 4]$ over $\mathbb{F}_7$. -/
theorem table1_row10 :
    let α := twoRoots (ZMod 7); have hα := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hr := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 7)[X] := polyFromDesc [1, 4, 3, 6]; let g₂ : (ZMod 7)[X] := polyFromDesc [1, 6]
    let c := directSumRingCode α hα hr ![cyclicCodeOfGenPoly 7 g₁, cyclicCodeOfGenPoly 7 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧ 1 ≤ 7 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 7) • 1 ∧ (8 : ZMod 7) ≠ 0 ∧ (∃ u : ZMod 7, u ≠ 0 ∧ 8 ^ 2 = u ^ 2) ∧
      2 * 7 = 14 ∧ g₁ ∣ X ^ 7 - 1 ∧ g₂ ∣ X ^ 7 - 1 ∧ IsCyclicCode c ∧
      Module.finrank (ZMod 7) (grayImage α hα hr M c) = 10 ∧
      (grayImage α hα hr M c : Set (Fin (2 * 7) → ZMod 7)).hammingMinDist = 4 :=
  table1_zmod_d4_pair 7 7 14 10 (Or.inr rfl) (by decide) rfl [4, 3, 6] [6]
    (dvd_X_pow_sub_one_of_mirror 7 [4, 3, 6] (by decide)) (dvd_X_pow_sub_one_pair 7 6 (by decide))
    rfl (by omega) 6 (by decide) (Or.inr (pair_cw_mem (by omega) 6 (by decide)))
    (Or.inl ⟨four_le_of_mirror 7 [4, 3, 6] (by decide) (by decide) 4 (by omega) (by omega)
      (by decide) (by decide), two_le_of_pair 7 6 (by decide)⟩)

end Papers.arxiv_2106_07962
