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
# Complementary Sequence Sets from Extended Boolean Functions

Formalizes the extended Boolean function (EBF) constructions of $q$-ary complementary sequence
sets (CSSs) in Section 3 of Bingsheng Shen, Yang Yang, and Zhengchun Zhou, *New Construction of
Z-Complementary Code Sets and Mutually Orthogonal Complementary Sequence Sets*
(`arXiv:2105.10147v1`), proved under standard Lean axioms:

* General $q$-ary EBF complementary sequence sets (`ebfCSSFunc`, `ebfCSSSet`) of flock size $q$ and
  length $q^m$ for $q \ge 1$, $m \ge 1$, unit quadratic coupling $\alpha \in \mathbb{Z}_q^\times$,
  coordinate permutation $\pi \in S_m$, and arbitrary univariate polynomial terms
  $\sum_{l=1}^{q-1} \sum_{k=1}^m c_{l,k} x_k^l + c_0$.
* Positive-shift cross-correlation vanishing (`ebfCSSPair_crossCorr_eq_zero`) between two EBF CSS
  matrices sharing $(\alpha, \pi)$ and all polynomial coefficients except possibly at the terminal
  path vertex $\pi(m - 1)$, together with the full $(q, q^m)$-CSS theorem (`ebfCSSSet_isCSS`).
* Specialization to ternary $(3, 3^m)$-CSSs (`ternaryCSSFunc`, `ternaryCSSSet`,
  `ternaryCSSSet_isCSS`).
* Explicit verification of the $5$-ary $(5, 25)$-CSS in Example 2 (`example2Seq`,
  `example2Seq_isCSS`), together with `example2Seq_mismatch_15` recording the $-1 \pmod 5$
  evaluation offset at $x_2 \in \{3, 4\}$ (indices $15 \dots 24$) between the printed table and
  the general EBF formula.

## Main declarations

* `Papers.arxiv_2105_10147.ebfCSSFunc`, `Papers.arxiv_2105_10147.ebfCSSFunc_def`,
  `Papers.arxiv_2105_10147.ebfCSSFunc_apply`
* `Papers.arxiv_2105_10147.ebfCSSSet`, `Papers.arxiv_2105_10147.ebfCSSSet_def`,
  `Papers.arxiv_2105_10147.ebfCSSSet_apply`
* `Papers.arxiv_2105_10147.ebfCSSPair_crossCorr_eq_zero`,
  `Papers.arxiv_2105_10147.ebfCSSSet_isCSS`
* `Papers.arxiv_2105_10147.ternaryCSSFunc`, `Papers.arxiv_2105_10147.ternaryCSSFunc_def`,
  `Papers.arxiv_2105_10147.ternaryCSSFunc_apply`
* `Papers.arxiv_2105_10147.ternaryCSSSet`, `Papers.arxiv_2105_10147.ternaryCSSSet_def`,
  `Papers.arxiv_2105_10147.ternaryCSSSet_apply`,
  `Papers.arxiv_2105_10147.ternaryCSSSet_isCSS`
* `Papers.arxiv_2105_10147.example2Coeff`, `Papers.arxiv_2105_10147.example2Coeff_def`,
  `Papers.arxiv_2105_10147.example2Seq`, `Papers.arxiv_2105_10147.example2Seq_def`,
  `Papers.arxiv_2105_10147.example2Seq_isCSS`,
  `Papers.arxiv_2105_10147.example2Seq_mismatch_15`

## Source correspondence

* Section 3 (`Lemma 3`):
  `ternaryCSSFunc`, `ternaryCSSSet`, `ternaryCSSSet_isCSS`.
* Section 3 (`Theorem 1`):
  `ebfCSSFunc`, `ebfCSSSet`, `ebfCSSPair_crossCorr_eq_zero`, `ebfCSSSet_isCSS`.
* Section 3 (`Example 2`):
  `example2Coeff`, `example2Seq`, `example2Seq_isCSS`, `example2Seq_mismatch_15`.
-/

@[expose] public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2105_10147

/-! ### General $q$-ary EBF Complementary Sequence Sets -/

section EBFComplementaryConstruction

/-- Extended Boolean function
$f(\mathbf{x}) = \alpha \sum_{k=0}^{m-2} x_{\pi(k)} x_{\pi(k+1)} +
\sum_{l=1}^{q-1} \sum_{k=0}^{m-1} c_{l,k} x_k^l + c_0$ over $\mathbb{Z}_q$. -/
def ebfCSSFunc (q m : ℕ) (α : ZMod q) (π : Equiv.Perm (Fin m))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q) (x : Fin m → ZMod q) : ZMod q :=
  α * (∑ k : Fin (m - 1),
    x (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
    x (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)) +
    (∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c l k * (x k) ^ l) + c₀

/-- Definitional formula for `ebfCSSFunc`. -/
theorem ebfCSSFunc_def (q m : ℕ) (α : ZMod q) (π : Equiv.Perm (Fin m))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q) :
    ebfCSSFunc q m α π c c₀ = fun x ↦
      α * (∑ k : Fin (m - 1),
        x (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
        x (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)) +
        (∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c l k * (x k) ^ l) + c₀ := rfl

/-- Evaluation of `ebfCSSFunc` at $\mathbf{x} \in \mathbb{Z}_q^m$. -/
@[simp, grind =]
theorem ebfCSSFunc_apply (q m : ℕ) (α : ZMod q) (π : Equiv.Perm (Fin m))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q) (x : Fin m → ZMod q) :
    ebfCSSFunc q m α π c c₀ x =
      α * (∑ k : Fin (m - 1),
        x (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
        x (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)) +
        (∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c l k * (x k) ^ l) + c₀ := rfl

/-- Sequence set $\mathbf{F} = \{\mathbf{f}_n\}_{n=0}^{q-1}$ of size $q$ and length $q^m$
associated to $f_n(\mathbf{x}) = f(\mathbf{x}) + n x_{\pi(0)}$. -/
def ebfCSSSet (q : ℕ) (hq : 0 < q) (m : ℕ) (hm : 1 ≤ m) (α : ZMod q)
    (π : Equiv.Perm (Fin m)) (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q) :
    Matrix (Fin q) (Fin (q ^ m)) (ZMod q) :=
  Matrix.of fun n ↦
    ebfSeq q m hq (fun x ↦ ebfCSSFunc q m α π c c₀ x + (n.val : ZMod q) * x (π ⟨0, hm⟩))

/-- Definitional formula for `ebfCSSSet`. -/
theorem ebfCSSSet_def (q : ℕ) (hq : 0 < q) (m : ℕ) (hm : 1 ≤ m) (α : ZMod q)
    (π : Equiv.Perm (Fin m)) (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q) :
    ebfCSSSet q hq m hm α π c c₀ =
      Matrix.of fun n ↦
        ebfSeq q m hq (fun x ↦ ebfCSSFunc q m α π c c₀ x + (n.val : ZMod q) * x (π ⟨0, hm⟩)) :=
  rfl

/-- Entrywise evaluation of `ebfCSSSet`. -/
@[simp, grind =]
theorem ebfCSSSet_apply (q : ℕ) (hq : 0 < q) (m : ℕ) (hm : 1 ≤ m) (α : ZMod q)
    (π : Equiv.Perm (Fin m)) (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q)
    (n : Fin q) (i : Fin (q ^ m)) :
    ebfCSSSet q hq m hm α π c c₀ n i =
      ebfSeq q m hq (fun x ↦ ebfCSSFunc q m α π c c₀ x + (n.val : ZMod q) * x (π ⟨0, hm⟩)) i :=
  rfl

private def shiftLittleEndian (q m : ℕ) (hq : 0 < q) (c : Fin m) (d : Fin q)
    (x : Fin (q ^ m)) : Fin (q ^ m) :=
  (littleEndianDigitEquiv q m hq).symm
    (shiftDigitTuple q m hq c (d.val : ZMod q) (littleEndianDigit q m hq x))

private lemma littleEndianDigit_shiftLittleEndian (q m : ℕ) (hq : 0 < q) (c : Fin m)
    (d : Fin q) (x : Fin (q ^ m)) (k : Fin m) :
    littleEndianDigit q m hq (shiftLittleEndian q m hq c d x) k =
      shiftDigitTuple q m hq c (d.val : ZMod q) (littleEndianDigit q m hq x) k :=
  congrFun ((littleEndianDigitEquiv q m hq).apply_symm_apply _) k

private lemma shiftDigitTuple_injective (q m : ℕ) (hq : 0 < q) (c : Fin m) (δ : ZMod q) :
    Function.Injective (shiftDigitTuple q m hq c δ) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  intro tup₁ tup₂ hEq
  ext j
  by_cases hjc : j = c
  · subst hjc
    have h1 := congrArg (fun f ↦ ((f j).val : ZMod q)) hEq
    simp only [shiftDigitTuple_self] at h1
    have h2 : ((tup₁ j).val : ZMod q) = ((tup₂ j).val : ZMod q) := add_right_cancel h1
    have hv := congrArg ZMod.val h2
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (tup₁ j).isLt,
      Nat.mod_eq_of_lt (tup₂ j).isLt] using hv
  · have h1 := congrArg (fun f ↦ (f j).val) hEq
    simpa [shiftDigitTuple_of_ne q m hq hjc] using h1

private lemma shiftLittleEndian_injective (q m : ℕ) (hq : 0 < q) (c : Fin m) (d : Fin q) :
    Function.Injective (shiftLittleEndian q m hq c d) := by
  intro x y hEq
  exact (littleEndianDigitEquiv q m hq).injective
    (shiftDigitTuple_injective q m hq c (d.val : ZMod q)
      ((littleEndianDigitEquiv q m hq).symm.injective hEq))

private lemma shiftDigitTuple_congr_self (q m : ℕ) (hq : 0 < q) (k : Fin m) (δ : ZMod q)
    {tup₁ tup₂ : Fin m → Fin q} (h : tup₁ k = tup₂ k) :
    shiftDigitTuple q m hq k δ tup₁ k = shiftDigitTuple q m hq k δ tup₂ k := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have h1 : ((shiftDigitTuple q m hq k δ tup₁ k).val : ZMod q) =
      ((shiftDigitTuple q m hq k δ tup₂ k).val : ZMod q) := by
    simp only [shiftDigitTuple_self, h]
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (shiftDigitTuple q m hq k δ tup₁ k).isLt,
    Nat.mod_eq_of_lt (shiftDigitTuple q m hq k δ tup₂ k).isLt] at hv
  exact Fin.ext hv

private lemma shiftLittleEndian_sub_eq (q m : ℕ) (hq : 0 < q) (c : Fin m) (d : Fin q)
    {x y : Fin (q ^ m)} (hc : littleEndianDigit q m hq x c = littleEndianDigit q m hq y c) :
    ((shiftLittleEndian q m hq c d y).val : ℤ) -
      ((shiftLittleEndian q m hq c d x).val : ℤ) = (y.val : ℤ) - (x.val : ℤ) := by
  have hx : ((∑ k : Fin m, (littleEndianDigit q m hq x k).val * q ^ k.val : ℕ) : ℤ) =
      (x.val : ℤ) :=
    congrArg Nat.cast (sum_littleEndianDigit_mul_pow q m hq x)
  have hy : ((∑ k : Fin m, (littleEndianDigit q m hq y k).val * q ^ k.val : ℕ) : ℤ) =
      (y.val : ℤ) :=
    congrArg Nat.cast (sum_littleEndianDigit_mul_pow q m hq y)
  have hx' : ((∑ k : Fin m, (littleEndianDigit q m hq
      (shiftLittleEndian q m hq c d x) k).val * q ^ k.val : ℕ) : ℤ) =
      ((shiftLittleEndian q m hq c d x).val : ℤ) :=
    congrArg Nat.cast (sum_littleEndianDigit_mul_pow q m hq (shiftLittleEndian q m hq c d x))
  have hy' : ((∑ k : Fin m, (littleEndianDigit q m hq
      (shiftLittleEndian q m hq c d y) k).val * q ^ k.val : ℕ) : ℤ) =
      ((shiftLittleEndian q m hq c d y).val : ℤ) :=
    congrArg Nat.cast (sum_littleEndianDigit_mul_pow q m hq (shiftLittleEndian q m hq c d y))
  push_cast at hx hy hx' hy'
  rw [← hx', ← hy', ← hx, ← hy, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [littleEndianDigit_shiftLittleEndian, littleEndianDigit_shiftLittleEndian]
  by_cases hkc : k = c
  · subst hkc
    have hc' := shiftDigitTuple_congr_self q m hq k (d.val : ZMod q) hc
    rw [hc, hc']
    ring
  · rw [shiftDigitTuple_of_ne q m hq hkc, shiftDigitTuple_of_ne q m hq hkc]

private lemma not_dvd_sub_of_fin_ne {q : ℕ} {a b : Fin q} (hab : a ≠ b) :
    ¬ ((q : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ))) := by
  rintro ⟨t, ht⟩
  have ha : a.val < q := a.isLt
  have hb : b.val < q := b.isLt
  have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  have ht0 : t = 0 := by nlinarith
  subst ht0
  omega

private lemma sum_rootOfUnity_add_unit_mul_eq_zero {q : ℕ} (hq : 2 ≤ q)
    (baseDiff α : ZMod q) (hα : IsUnit α) {kZ : ℤ} (hk : ¬ ((q : ℤ) ∣ kZ)) :
    ∑ d : Fin q,
      InformationTheory.rootOfUnity q (by omega)
        (baseDiff + α * ((kZ : ZMod q) * ((d.val : ℕ) : ZMod q))) = 0 := by
  have hqPos : 0 < q := by omega
  have : NeZero q := ⟨by omega⟩
  have hcopNat : Nat.Coprime α.val q :=
    (ZMod.isUnit_iff_coprime α.val q).mp (by simpa using hα)
  have hcopInt : IsCoprime (α.val : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcopNat
  have hkMul : ¬ ((q : ℤ) ∣ (α.val : ℤ) * kZ) :=
    fun hdvd ↦ hk (hcopInt.symm.dvd_of_dvd_mul_left hdvd)
  have hterm : ∀ d : Fin q,
      InformationTheory.rootOfUnity q hqPos
        (baseDiff + α * ((kZ : ZMod q) * ((d.val : ℕ) : ZMod q))) =
      InformationTheory.rootOfUnity q hqPos baseDiff *
        InformationTheory.rootOfUnity q hqPos
          ((((α.val : ℤ) * kZ : ℤ) : ZMod q) * ((d.val : ℕ) : ZMod q)) := by
    intro d
    rw [InformationTheory.rootOfUnity_add hqPos]
    congr 2
    push_cast
    rw [ZMod.natCast_zmod_val, mul_assoc]
  rw [Finset.sum_congr rfl (fun d _ ↦ hterm d), ← Finset.mul_sum,
    InformationTheory.sum_rootOfUnity_eq_zero hq hkMul, mul_zero]

private def diffPermFinset (q m : ℕ) (hq : 0 < q) (π : Equiv.Perm (Fin m))
    (ij : Fin (q ^ m) × Fin (q ^ m)) : Finset (Fin m) :=
  Finset.univ.filter (fun r : Fin m ↦
    littleEndianDigit q m hq ij.1 (π r) ≠ littleEndianDigit q m hq ij.2 (π r))

private lemma diffPermFinset_nonempty {q m : ℕ} (hq : 0 < q) (π : Equiv.Perm (Fin m))
    {ij : Fin (q ^ m) × Fin (q ^ m)} (hne : ij.1 ≠ ij.2) :
    (diffPermFinset q m hq π ij).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  apply hne
  apply eq_of_littleEndianDigit_eq hq
  intro k
  have hkNot : π.symm k ∉ diffPermFinset q m hq π ij := by
    rw [hEmpty]
    exact Finset.notMem_empty _
  simp only [diffPermFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    not_not, Equiv.apply_symm_apply] at hkNot
  exact hkNot

private lemma diffPermFinset_shiftLittleEndian {q m : ℕ} (hq : 0 < q)
    (π : Equiv.Perm (Fin m)) (c : Fin m) (d : Fin q) {ij : Fin (q ^ m) × Fin (q ^ m)}
    (hc : littleEndianDigit q m hq ij.1 c = littleEndianDigit q m hq ij.2 c) :
    diffPermFinset q m hq π
        (shiftLittleEndian q m hq c d ij.1, shiftLittleEndian q m hq c d ij.2) =
      diffPermFinset q m hq π ij := by
  ext r
  simp only [diffPermFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    littleEndianDigit_shiftLittleEndian]
  by_cases hrc : π r = c
  · rw [hrc]
    exact iff_of_false
      (not_not.mpr (shiftDigitTuple_congr_self q m hq c (d.val : ZMod q) hc))
      (not_not.mpr hc)
  · rw [shiftDigitTuple_of_ne q m hq hrc, shiftDigitTuple_of_ne q m hq hrc]

private def firstDiffIdx (q m : ℕ) (hq : 0 < q) (hm : 2 ≤ m)
    (π : Equiv.Perm (Fin m)) (ij : Fin (q ^ m) × Fin (q ^ m)) : Fin (m - 1) :=
  let S := diffPermFinset q m hq π ij
  if hS : S.Nonempty then
    let v := S.min' hS
    if hv : 1 ≤ v.val then ⟨v.val - 1, by omega⟩ else ⟨0, by omega⟩
  else ⟨0, by omega⟩

private lemma firstDiffIdx_shiftLittleEndian {q m : ℕ} (hq : 0 < q) (hm : 2 ≤ m)
    (π : Equiv.Perm (Fin m)) (c : Fin m) (d : Fin q) {ij : Fin (q ^ m) × Fin (q ^ m)}
    (hc : littleEndianDigit q m hq ij.1 c = littleEndianDigit q m hq ij.2 c) :
    firstDiffIdx q m hq hm π
        (shiftLittleEndian q m hq c d ij.1, shiftLittleEndian q m hq c d ij.2) =
      firstDiffIdx q m hq hm π ij := by
  simp only [firstDiffIdx, diffPermFinset_shiftLittleEndian hq π c d hc]

private lemma firstDiffIdx_spec {q m : ℕ} (hq : 0 < q) (hm : 2 ≤ m)
    (π : Equiv.Perm (Fin m)) {ij : Fin (q ^ m) × Fin (q ^ m)} (hne : ij.1 ≠ ij.2)
    (h0 : littleEndianDigit q m hq ij.1 (π ⟨0, by omega⟩) =
      littleEndianDigit q m hq ij.2 (π ⟨0, by omega⟩)) :
    let u := firstDiffIdx q m hq hm π ij
    (∀ r : Fin m, r.val ≤ u.val →
      littleEndianDigit q m hq ij.1 (π r) = littleEndianDigit q m hq ij.2 (π r)) ∧
    littleEndianDigit q m hq ij.1 (π ⟨u.val + 1, Nat.add_lt_of_lt_sub u.isLt⟩) ≠
      littleEndianDigit q m hq ij.2 (π ⟨u.val + 1, Nat.add_lt_of_lt_sub u.isLt⟩) := by
  have hS : (diffPermFinset q m hq π ij).Nonempty := diffPermFinset_nonempty hq π hne
  set v := (diffPermFinset q m hq π ij).min' hS
  have hvMem : v ∈ diffPermFinset q m hq π ij := Finset.min'_mem _ hS
  have hvDiff : littleEndianDigit q m hq ij.1 (π v) ≠ littleEndianDigit q m hq ij.2 (π v) := by
    simpa only [diffPermFinset, Finset.mem_filter, Finset.mem_univ, true_and] using hvMem
  have hv1 : 1 ≤ v.val := by
    by_contra hlt
    have hv0 : v = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_not_pos hlt)
    rw [hv0] at hvDiff
    exact hvDiff h0
  have huEq : firstDiffIdx q m hq hm π ij = ⟨v.val - 1, by omega⟩ := by
    dsimp only [firstDiffIdx]
    rw [dite_eq_left hS]
    have hv1' : 1 ≤ ((diffPermFinset q m hq π ij).min' hS).val := hv1
    exact dite_eq_left hv1'
  rw [huEq]
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · by_contra hdiff
    have hrMem : r ∈ diffPermFinset q m hq π ij := by
      simpa only [diffPermFinset, Finset.mem_filter, Finset.mem_univ, true_and] using hdiff
    have hle : v ≤ r := Finset.min'_le _ r hrMem
    have hleVal : v.val ≤ r.val := hle
    simp only at hr
    omega
  · have hvEq : (⟨(⟨v.val - 1, by omega⟩ : Fin (m - 1)).val + 1,
        Nat.add_lt_of_lt_sub (⟨v.val - 1, by omega⟩ : Fin (m - 1)).isLt⟩ : Fin m) = v := by
      ext
      simp only
      omega
    rw [hvEq]
    exact hvDiff

private lemma ebfCSSPair_rowDiff_shift {q m : ℕ} (hq : 0 < q) (hm : 2 ≤ m)
    (α : ZMod q) (π : Equiv.Perm (Fin m))
    (c₁ c₂ : ℕ → Fin m → ZMod q) (c₀₁ c₀₂ : ZMod q)
    (hc : ∀ l : ℕ, ∀ k : Fin m, k ≠ π ⟨m - 1, by omega⟩ → c₁ l k = c₂ l k)
    (u : Fin (m - 1)) {i j : Fin (q ^ m)}
    (hprefix : ∀ r : Fin m, r.val ≤ u.val →
      littleEndianDigit q m hq i (π r) = littleEndianDigit q m hq j (π r))
    (n d : Fin q) :
    let c := π ⟨u.val, Nat.lt_of_lt_pred u.isLt⟩
    let i' := shiftLittleEndian q m hq c d i
    let j' := shiftLittleEndian q m hq c d j
    (ebfCSSSet q hq m (by omega) α π c₁ c₀₁ n i' -
      ebfCSSSet q hq m (by omega) α π c₂ c₀₂ n j') =
    (ebfCSSSet q hq m (by omega) α π c₁ c₀₁ n i -
      ebfCSSSet q hq m (by omega) α π c₂ c₀₂ n j) +
      α * (((littleEndianDigit q m hq i
          (π ⟨u.val + 1, Nat.add_lt_of_lt_sub u.isLt⟩)).val : ZMod q) -
        ((littleEndianDigit q m hq j
          (π ⟨u.val + 1, Nat.add_lt_of_lt_sub u.isLt⟩)).val : ZMod q)) * (d.val : ZMod q) := by
  intro c i' j'
  let y₁ : Fin m → ZMod q := fun k ↦ ((littleEndianDigit q m hq i k).val : ZMod q)
  let y₂ : Fin m → ZMod q := fun k ↦ ((littleEndianDigit q m hq j k).val : ZMod q)
  let x₁ : Fin m → ZMod q := fun k ↦ ((littleEndianDigit q m hq i' k).val : ZMod q)
  let x₂ : Fin m → ZMod q := fun k ↦ ((littleEndianDigit q m hq j' k).val : ZMod q)
  have hx₁_self : x₁ c = y₁ c + (d.val : ZMod q) := by
    simp only [x₁, y₁, i', littleEndianDigit_shiftLittleEndian, shiftDigitTuple_self]
  have hx₂_self : x₂ c = y₂ c + (d.val : ZMod q) := by
    simp only [x₂, y₂, j', littleEndianDigit_shiftLittleEndian, shiftDigitTuple_self]
  have hx₁_ne : ∀ k : Fin m, k ≠ c → x₁ k = y₁ k := fun k hkc ↦ by
    simp only [x₁, y₁, i', littleEndianDigit_shiftLittleEndian, shiftDigitTuple_of_ne q m hq hkc]
  have hx₂_ne : ∀ k : Fin m, k ≠ c → x₂ k = y₂ k := fun k hkc ↦ by
    simp only [x₂, y₂, j', littleEndianDigit_shiftLittleEndian, shiftDigitTuple_of_ne q m hq hkc]
  have hy_prefix : ∀ r : Fin m, r.val ≤ u.val → y₁ (π r) = y₂ (π r) := fun r hr ↦ by
    simp only [y₁, y₂, hprefix r hr]
  have hy_c : y₁ c = y₂ c := hy_prefix ⟨u.val, Nat.lt_of_lt_pred u.isLt⟩ (le_refl u.val)
  have hy_0 : y₁ (π ⟨0, by omega⟩) = y₂ (π ⟨0, by omega⟩) :=
    hy_prefix ⟨0, by omega⟩ (Nat.zero_le u.val)
  have hx_0 : x₁ (π ⟨0, by omega⟩) = x₂ (π ⟨0, by omega⟩) := by
    by_cases h0c : π ⟨0, by omega⟩ = c
    · rw [h0c, hx₁_self, hx₂_self, hy_c]
    · rw [hx₁_ne _ h0c, hx₂_ne _ h0c, hy_0]
  have hcNeLast : c ≠ π ⟨m - 1, by omega⟩ := by
    intro hEq
    have hfin := π.injective hEq
    have hval := congrArg Fin.val hfin
    have huLt : u.val < m - 1 := u.isLt
    simp only at hval
    omega
  have hpoly :
      ((∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c₁ l k * (x₁ k) ^ l) -
        (∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c₂ l k * (x₂ k) ^ l)) =
      ((∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c₁ l k * (y₁ k) ^ l) -
        (∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c₂ l k * (y₂ k) ^ l)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkc : k = c
    · have hcc := hc l c hcNeLast
      have hxc : x₁ c = x₂ c := by rw [hx₁_self, hx₂_self, hy_c]
      rw [hkc, hcc, hxc, hy_c, sub_self, sub_self]
    · rw [hx₁_ne k hkc, hx₂_ne k hkc]
  let u1 : Fin m := ⟨u.val + 1, Nat.add_lt_of_lt_sub u.isLt⟩
  have hquad :
      (∑ k : Fin (m - 1),
        x₁ (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
          x₁ (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) -
       ∑ k : Fin (m - 1),
        x₂ (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
          x₂ (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)) =
      (∑ k : Fin (m - 1),
        y₁ (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
          y₁ (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) -
       ∑ k : Fin (m - 1),
        y₂ (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
          y₂ (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)) +
      (y₁ (π u1) - y₂ (π u1)) * (d.val : ZMod q) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin (m - 1),
        (x₁ (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
          x₁ (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) -
        x₂ (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
          x₂ (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)) =
        (y₁ (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
          y₁ (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) -
        y₂ (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
          y₂ (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)) +
        if k = u then (y₁ (π u1) - y₂ (π u1)) * (d.val : ZMod q) else 0 := by
      intro k
      let k₀ : Fin m := ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩
      let k₁ : Fin m := ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
      change x₁ (π k₀) * x₁ (π k₁) - x₂ (π k₀) * x₂ (π k₁) =
        (y₁ (π k₀) * y₁ (π k₁) - y₂ (π k₀) * y₂ (π k₁)) +
          if k = u then (y₁ (π u1) - y₂ (π u1)) * (d.val : ZMod q) else 0
      by_cases hku : k = u
      · subst hku
        have hk₀ : π k₀ = c := rfl
        have hk₁Eq : k₁ = u1 := rfl
        have hk₁Ne : π k₁ ≠ c := by
          intro hEq
          have hval := congrArg Fin.val (π.injective hEq)
          simp only [k₁] at hval
          omega
        rw [ite_eq_left rfl, hk₀, hx₁_self, hx₂_self, hx₁_ne _ hk₁Ne, hx₂_ne _ hk₁Ne,
          hk₁Eq, hy_c]
        ring
      · rw [ite_eq_right hku, add_zero]
        have hk₀Ne : π k₀ ≠ c := by
          intro hEq
          have hfin : k₀ = ⟨u.val, Nat.lt_of_lt_pred u.isLt⟩ := π.injective hEq
          exact hku (Fin.ext (congrArg (Fin.val : Fin m → ℕ) hfin))
        rw [hx₁_ne _ hk₀Ne, hx₂_ne _ hk₀Ne]
        by_cases hk₁c : π k₁ = c
        · have hle : k₀.val ≤ u.val := by
            have hval := congrArg Fin.val (π.injective hk₁c)
            simp only [k₁, k₀] at hval ⊢
            omega
          rw [hk₁c, hx₁_self, hx₂_self, hy_prefix k₀ hle, hy_c]
          ring
        · rw [hx₁_ne _ hk₁c, hx₂_ne _ hk₁c]
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_add_distrib,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ u)]
  simp only [ebfCSSSet_apply, ebfSeq_apply, ebfCSSFunc_apply]
  change (α * ∑ k : Fin (m - 1),
      x₁ (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
        x₁ (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) +
      (∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c₁ l k * (x₁ k) ^ l) + c₀₁ +
      (n.val : ZMod q) * x₁ (π ⟨0, by omega⟩)) -
    (α * ∑ k : Fin (m - 1),
      x₂ (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
        x₂ (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) +
      (∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c₂ l k * (x₂ k) ^ l) + c₀₂ +
      (n.val : ZMod q) * x₂ (π ⟨0, by omega⟩)) =
    (α * ∑ k : Fin (m - 1),
      y₁ (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
        y₁ (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) +
      (∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c₁ l k * (y₁ k) ^ l) + c₀₁ +
      (n.val : ZMod q) * y₁ (π ⟨0, by omega⟩)) -
    (α * ∑ k : Fin (m - 1),
      y₂ (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
        y₂ (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) +
      (∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c₂ l k * (y₂ k) ^ l) + c₀₂ +
      (n.val : ZMod q) * y₂ (π ⟨0, by omega⟩)) +
    α * (y₁ (π u1) - y₂ (π u1)) * (d.val : ZMod q)
  have hrearr : ∀ (q₁ q₂ p₁ p₂ r₁ r₂ : ZMod q),
      (α * q₁ + p₁ + c₀₁ + r₁) - (α * q₂ + p₂ + c₀₂ + r₂) =
        α * (q₁ - q₂) + (p₁ - p₂) + (c₀₁ - c₀₂) + (r₁ - r₂) := fun _ _ _ _ _ _ ↦ by ring
  rw [hrearr, hrearr, hquad, hpoly, hx_0, hy_0]
  ring

/-- Vanishing of positive-shift aperiodic cross-correlation between two $q$-ary EBF CSS
matrices sharing $(\alpha, \pi)$ and all polynomial coefficients except possibly at the terminal
path vertex $\pi(m - 1)$. -/
theorem ebfCSSPair_crossCorr_eq_zero (q : ℕ) (hq : 0 < q) (m : ℕ) (hm : 1 ≤ m)
    (α : ZMod q) (hα : IsUnit α) (π : Equiv.Perm (Fin m))
    (c₁ c₂ : ℕ → Fin m → ZMod q) (c₀₁ c₀₂ : ZMod q)
    (hc : ∀ l : ℕ, ∀ k : Fin m, k ≠ π ⟨m - 1, by omega⟩ → c₁ l k = c₂ l k)
    {τ : ℤ} (hτ : 0 < τ) :
    setCrossCorr q hq
      (ebfCSSSet q hq m hm α π c₁ c₀₁) (ebfCSSSet q hq m hm α π c₂ c₀₂) τ = 0 := by
  classical
  have habs : |τ| = τ := abs_of_pos hτ
  rcases eq_or_ne q 1 with rfl | hq1
  · refine setCrossCorr_eq_zero_of_le 1 hq _ _ ?_
    simp only [one_pow, Nat.cast_one]
    omega
  have hq2 : 2 ≤ q := by omega
  by_cases hτLe : ((q ^ m : ℕ) : ℤ) ≤ τ
  · refine setCrossCorr_eq_zero_of_le q hq _ _ ?_
    omega
  rw [setCrossCorr_eq_sum_rows]
  simp_rw [seqCrossCorr_eq_sum_pairs]
  let P : Finset (Fin (q ^ m) × Fin (q ^ m)) :=
    Finset.univ.filter (fun ij : Fin (q ^ m) × Fin (q ^ m) ↦ (ij.2 : ℤ) - (ij.1 : ℤ) = τ)
  let p₀ : Fin (q ^ m) × Fin (q ^ m) → Prop := fun ij ↦
    littleEndianDigit q m hq ij.1 (π ⟨0, hm⟩) ≠ littleEndianDigit q m hq ij.2 (π ⟨0, hm⟩)
  let P_diff := P.filter p₀
  let P_eq := P.filter (fun ij ↦ ¬ p₀ ij)
  have hsplit :
      (∑ n : Fin q, ∑ ij ∈ P,
        InformationTheory.rootOfUnity q hq
          (ebfCSSSet q hq m hm α π c₁ c₀₁ n ij.1 -
            ebfCSSSet q hq m hm α π c₂ c₀₂ n ij.2)) =
      (∑ n : Fin q, ∑ ij ∈ P_diff,
        InformationTheory.rootOfUnity q hq
          (ebfCSSSet q hq m hm α π c₁ c₀₁ n ij.1 -
            ebfCSSSet q hq m hm α π c₂ c₀₂ n ij.2)) +
      (∑ n : Fin q, ∑ ij ∈ P_eq,
        InformationTheory.rootOfUnity q hq
          (ebfCSSSet q hq m hm α π c₁ c₀₁ n ij.1 -
            ebfCSSSet q hq m hm α π c₂ c₀₂ n ij.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact (Finset.sum_filter_add_sum_filter_not P p₀ _).symm
  change (∑ n : Fin q, ∑ ij ∈ P,
    InformationTheory.rootOfUnity q hq
      (ebfCSSSet q hq m hm α π c₁ c₀₁ n ij.1 -
        ebfCSSSet q hq m hm α π c₂ c₀₂ n ij.2)) = 0
  rw [hsplit]
  have hDiffZero :
      (∑ n : Fin q, ∑ ij ∈ P_diff,
        InformationTheory.rootOfUnity q hq
          (ebfCSSSet q hq m hm α π c₁ c₀₁ n ij.1 -
            ebfCSSSet q hq m hm α π c₂ c₀₂ n ij.2)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hp0 : p₀ ij := (Finset.mem_filter.mp hij).2
    let f₁ : ZMod q :=
      ebfCSSFunc q m α π c₁ c₀₁ (fun k ↦ ((littleEndianDigit q m hq ij.1 k).val : ZMod q))
    let f₂ : ZMod q :=
      ebfCSSFunc q m α π c₂ c₀₂ (fun k ↦ ((littleEndianDigit q m hq ij.2 k).val : ZMod q))
    let kZ : ℤ :=
      ((littleEndianDigit q m hq ij.1 (π ⟨0, hm⟩)).val : ℤ) -
        ((littleEndianDigit q m hq ij.2 (π ⟨0, hm⟩)).val : ℤ)
    have hkNotDvd : ¬ ((q : ℤ) ∣ kZ) := not_dvd_sub_of_fin_ne hp0
    have hterm : ∀ n : Fin q,
        InformationTheory.rootOfUnity q hq
          (ebfCSSSet q hq m hm α π c₁ c₀₁ n ij.1 -
            ebfCSSSet q hq m hm α π c₂ c₀₂ n ij.2) =
        InformationTheory.rootOfUnity q hq
          ((f₁ - f₂) + 1 * ((kZ : ZMod q) * ((n.val : ℕ) : ZMod q))) := by
      intro n
      congr 1
      simp only [ebfCSSSet_apply, ebfSeq_apply, f₁, f₂, kZ]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun n _ ↦ hterm n)]
    exact sum_rootOfUnity_add_unit_mul_eq_zero hq2 (f₁ - f₂) 1 isUnit_one hkNotDvd
  have hEqZero :
      (∑ n : Fin q, ∑ ij ∈ P_eq,
        InformationTheory.rootOfUnity q hq
          (ebfCSSSet q hq m hm α π c₁ c₀₁ n ij.1 -
            ebfCSSSet q hq m hm α π c₂ c₀₂ n ij.2)) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rcases eq_or_ne m 1 with rfl | hm1
    · have hEmpty : P_eq = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ij hij
        have hP : ij ∈ P := (Finset.mem_filter.mp hij).1
        have hnot : ¬ p₀ ij := (Finset.mem_filter.mp hij).2
        have h0 : littleEndianDigit q 1 hq ij.1 (π ⟨0, hm⟩) =
            littleEndianDigit q 1 hq ij.2 (π ⟨0, hm⟩) := not_not.mp hnot
        have hijEq : ij.1 = ij.2 := by
          apply eq_of_littleEndianDigit_eq hq
          intro k
          have hk0 : k = π ⟨0, hm⟩ := Subsingleton.elim k (π ⟨0, hm⟩)
          rw [hk0, h0]
        have hτEq : (ij.2 : ℤ) - (ij.1 : ℤ) = τ := (Finset.mem_filter.mp hP).2
        rw [hijEq] at hτEq
        omega
      rw [hEmpty, Finset.sum_empty]
    · have hm2 : 2 ≤ m := by omega
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (m - 1))))
        (g := firstDiffIdx q m hq hm2 π) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      let c : Fin m := π ⟨u.val, Nat.lt_of_lt_pred u.isLt⟩
      let act : Fin q → Fin (q ^ m) × Fin (q ^ m) → Fin (q ^ m) × Fin (q ^ m) :=
        fun d ij ↦ (shiftLittleEndian q m hq c d ij.1, shiftLittleEndian q m hq c d ij.2)
      refine InformationTheory.sum_eq_zero_of_fin_orbit hq _ _ act ?_ ?_ ?_
      · intro d ij hij
        rcases Finset.mem_filter.mp hij with ⟨hijEq, huEq⟩
        rcases Finset.mem_filter.mp hijEq with ⟨hijP, hnot⟩
        have h0 : littleEndianDigit q m hq ij.1 (π ⟨0, hm⟩) =
            littleEndianDigit q m hq ij.2 (π ⟨0, hm⟩) := not_not.mp hnot
        have hτEq : (ij.2 : ℤ) - (ij.1 : ℤ) = τ := (Finset.mem_filter.mp hijP).2
        have hne : ij.1 ≠ ij.2 := by
          intro hEq
          rw [hEq] at hτEq
          omega
        have hspec := firstDiffIdx_spec hq hm2 π hne h0
        rw [huEq] at hspec
        have hcEq : littleEndianDigit q m hq ij.1 c = littleEndianDigit q m hq ij.2 c :=
          hspec.1 ⟨u.val, Nat.lt_of_lt_pred u.isLt⟩ (le_refl u.val)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · dsimp only [act]
          rw [shiftLittleEndian_sub_eq q m hq c d hcEq, hτEq]
        · dsimp only [act, p₀]
          rw [not_not, littleEndianDigit_shiftLittleEndian, littleEndianDigit_shiftLittleEndian]
          by_cases h0c : π ⟨0, hm⟩ = c
          · rw [h0c]
            exact shiftDigitTuple_congr_self q m hq c (d.val : ZMod q) hcEq
          · rw [shiftDigitTuple_of_ne q m hq h0c, shiftDigitTuple_of_ne q m hq h0c, h0]
        · exact (firstDiffIdx_shiftLittleEndian hq hm2 π c d hcEq).trans huEq
      · intro d ij₁ _ ij₂ _ hEq
        exact Prod.ext
          (shiftLittleEndian_injective q m hq c d (congrArg Prod.fst hEq))
          (shiftLittleEndian_injective q m hq c d (congrArg Prod.snd hEq))
      · intro ij hij
        rcases Finset.mem_filter.mp hij with ⟨hijEq, huEq⟩
        rcases Finset.mem_filter.mp hijEq with ⟨hijP, hnot⟩
        have h0 : littleEndianDigit q m hq ij.1 (π ⟨0, hm⟩) =
            littleEndianDigit q m hq ij.2 (π ⟨0, hm⟩) := not_not.mp hnot
        have hτEq : (ij.2 : ℤ) - (ij.1 : ℤ) = τ := (Finset.mem_filter.mp hijP).2
        have hne : ij.1 ≠ ij.2 := by
          intro hEq
          rw [hEq] at hτEq
          omega
        have hspec := firstDiffIdx_spec hq hm2 π hne h0
        rw [huEq] at hspec
        rcases hspec with ⟨hprefix, hnext⟩
        let baseDiff : ZMod q :=
          ebfCSSSet q hq m hm α π c₁ c₀₁ n ij.1 -
            ebfCSSSet q hq m hm α π c₂ c₀₂ n ij.2
        let u1 : Fin m := ⟨u.val + 1, Nat.add_lt_of_lt_sub u.isLt⟩
        let kZ : ℤ :=
          ((littleEndianDigit q m hq ij.1 (π u1)).val : ℤ) -
            ((littleEndianDigit q m hq ij.2 (π u1)).val : ℤ)
        have hkNotDvd : ¬ ((q : ℤ) ∣ kZ) := not_dvd_sub_of_fin_ne hnext
        have hterm : ∀ d : Fin q,
            InformationTheory.rootOfUnity q hq
              (ebfCSSSet q hq m hm α π c₁ c₀₁ n (act d ij).1 -
                ebfCSSSet q hq m hm α π c₂ c₀₂ n (act d ij).2) =
            InformationTheory.rootOfUnity q hq
              (baseDiff + α * ((kZ : ZMod q) * ((d.val : ℕ) : ZMod q))) := by
          intro d
          congr 1
          have hrow := ebfCSSPair_rowDiff_shift hq hm2 α π c₁ c₂ c₀₁ c₀₂ hc u hprefix n d
          dsimp only [act, baseDiff, kZ, u1]
          rw [hrow]
          push_cast
          ring
        rw [Finset.sum_congr rfl (fun d _ ↦ hterm d)]
        exact sum_rootOfUnity_add_unit_mul_eq_zero hq2 baseDiff α hα hkNotDvd
  rw [hDiffZero, hEqZero, add_zero]

/-- General EBF complementary sequence set construction: for $q \ge 1$, $m \ge 1$, unit
coupling $\alpha \in \mathbb{Z}_q^\times$, coordinate permutation $\pi \in S_m$, and arbitrary
univariate polynomial coefficients $c_{l,k}, c_0 \in \mathbb{Z}_q$, the sequence set `ebfCSSSet`
is a $(q, q^m)$-CSS. -/
theorem ebfCSSSet_isCSS (q : ℕ) (hq : 0 < q) (m : ℕ) (hm : 1 ≤ m)
    (α : ZMod q) (hα : IsUnit α) (π : Equiv.Perm (Fin m))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q) :
    IsCSS q hq q (q ^ m) (ebfCSSSet q hq m hm α π c c₀) := by
  refine isCSS_of_pos q hq fun τ hτ ↦ ?_
  rw [setAutoCorr_apply]
  exact ebfCSSPair_crossCorr_eq_zero q hq m hm α hα π c c c₀ c₀ (fun _ _ _ ↦ rfl) hτ

end EBFComplementaryConstruction

/-! ### Ternary EBF Complementary Sequence Sets -/

section TernaryCSSConstruction

/-- Ternary extended Boolean function
$f(\mathbf{x}) = \alpha \sum_{k=0}^{m-2} x_{\pi(k)} x_{\pi(k+1)} +
\sum_{k=0}^{m-1} c_k x_k^2 + \sum_{k=0}^{m-1} d_k x_k + d_0$ over $\mathbb{Z}_3$. -/
def ternaryCSSFunc (m : ℕ) (α : ZMod 3) (π : Equiv.Perm (Fin m))
    (c d : Fin m → ZMod 3) (d₀ : ZMod 3) (x : Fin m → ZMod 3) : ZMod 3 :=
  α * (∑ k : Fin (m - 1),
    x (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
    x (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)) +
    (∑ k : Fin m, c k * (x k) ^ 2) + (∑ k : Fin m, d k * x k) + d₀

/-- Definitional formula for `ternaryCSSFunc`. -/
theorem ternaryCSSFunc_def (m : ℕ) (α : ZMod 3) (π : Equiv.Perm (Fin m))
    (c d : Fin m → ZMod 3) (d₀ : ZMod 3) :
    ternaryCSSFunc m α π c d d₀ = fun x ↦
      α * (∑ k : Fin (m - 1),
        x (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
        x (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)) +
        (∑ k : Fin m, c k * (x k) ^ 2) + (∑ k : Fin m, d k * x k) + d₀ := rfl

/-- Evaluation of `ternaryCSSFunc` at $\mathbf{x} \in \mathbb{Z}_3^m$. -/
@[simp, grind =]
theorem ternaryCSSFunc_apply (m : ℕ) (α : ZMod 3) (π : Equiv.Perm (Fin m))
    (c d : Fin m → ZMod 3) (d₀ : ZMod 3) (x : Fin m → ZMod 3) :
    ternaryCSSFunc m α π c d d₀ x =
      α * (∑ k : Fin (m - 1),
        x (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
        x (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩)) +
        (∑ k : Fin m, c k * (x k) ^ 2) + (∑ k : Fin m, d k * x k) + d₀ := rfl

/-- Ternary sequence set $\{\mathbf{f}, \mathbf{g}, \mathbf{h}\}$ of size $3$ and length $3^m$
associated to $f(\mathbf{x})$, $g(\mathbf{x}) = f(\mathbf{x}) + x_{\pi(0)}$, and
$h(\mathbf{x}) = f(\mathbf{x}) + 2 x_{\pi(0)}$. -/
def ternaryCSSSet (m : ℕ) (hm : 1 ≤ m) (α : ZMod 3) (π : Equiv.Perm (Fin m))
    (c d : Fin m → ZMod 3) (d₀ : ZMod 3) : Matrix (Fin 3) (Fin (3 ^ m)) (ZMod 3) :=
  let f := ternaryCSSFunc m α π c d d₀
  Matrix.of fun n ↦ match n.val with
    | 0 => ebfSeq 3 m (by omega) f
    | 1 => ebfSeq 3 m (by omega) (fun x ↦ f x + x (π ⟨0, hm⟩))
    | _ => ebfSeq 3 m (by omega) (fun x ↦ f x + 2 * x (π ⟨0, hm⟩))

/-- Definitional formula for `ternaryCSSSet`. -/
theorem ternaryCSSSet_def (m : ℕ) (hm : 1 ≤ m) (α : ZMod 3) (π : Equiv.Perm (Fin m))
    (c d : Fin m → ZMod 3) (d₀ : ZMod 3) :
    ternaryCSSSet m hm α π c d d₀ =
      let f := ternaryCSSFunc m α π c d d₀
      Matrix.of fun n ↦ match n.val with
        | 0 => ebfSeq 3 m (by omega) f
        | 1 => ebfSeq 3 m (by omega) (fun x ↦ f x + x (π ⟨0, hm⟩))
        | _ => ebfSeq 3 m (by omega) (fun x ↦ f x + 2 * x (π ⟨0, hm⟩)) := rfl

/-- Entrywise evaluation of `ternaryCSSSet`. -/
@[simp, grind =]
theorem ternaryCSSSet_apply (m : ℕ) (hm : 1 ≤ m) (α : ZMod 3) (π : Equiv.Perm (Fin m))
    (c d : Fin m → ZMod 3) (d₀ : ZMod 3) (n : Fin 3) (i : Fin (3 ^ m)) :
    ternaryCSSSet m hm α π c d d₀ n i =
      ebfSeq 3 m (by omega)
        (fun x ↦ ternaryCSSFunc m α π c d d₀ x + (n.val : ZMod 3) * x (π ⟨0, hm⟩)) i := by
  fin_cases n <;> simp [ternaryCSSSet]

private lemma ternaryCSSSet_eq_ebfCSSSet (m : ℕ) (hm : 1 ≤ m) (α : ZMod 3)
    (π : Equiv.Perm (Fin m)) (c d : Fin m → ZMod 3) (d₀ : ZMod 3) :
    ternaryCSSSet m hm α π c d d₀ =
      ebfCSSSet 3 (by omega) m hm α π
        (fun l k ↦ if l = 1 then d k else if l = 2 then c k else 0) d₀ := by
  ext n i
  rw [ternaryCSSSet_apply, ebfCSSSet_apply]
  congr 1
  ext x
  congr 1
  simp only [ternaryCSSFunc_apply, ebfCSSFunc_apply]
  have hico : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hico, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [pow_one, ↓reduceIte, OfNat.ofNat_ne_one]
  ring

/-- Ternary EBF complementary sequence set construction: for $m \ge 1$, $\alpha \in
\mathbb{Z}_3^\times$, $\pi \in S_m$, and $c_k, d_k, d_0 \in \mathbb{Z}_3$, `ternaryCSSSet` is a
$(3, 3^m)$-CSS. -/
theorem ternaryCSSSet_isCSS (m : ℕ) (hm : 1 ≤ m) (α : ZMod 3) (hα : IsUnit α)
    (π : Equiv.Perm (Fin m)) (c d : Fin m → ZMod 3) (d₀ : ZMod 3) :
    IsCSS 3 (by omega) 3 (3 ^ m) (ternaryCSSSet m hm α π c d d₀) := by
  rw [ternaryCSSSet_eq_ebfCSSSet]
  exact ebfCSSSet_isCSS 3 (by omega) m hm α hα π
    (fun l k ↦ if l = 1 then d k else if l = 2 then c k else 0) d₀

end TernaryCSSConstruction

/-! ### Explicit $5$-ary $(5, 25)$-CSS Example -/

section ExampleTwo

/-- Polynomial coefficient table $c_{l, k} \in \mathbb{Z}_5$ for $q = 5, m = 2$ with
$(c_{1,0}, c_{1,1}) = (1, 3)$, $(c_{2,0}, c_{2,1}) = (2, 4)$, $(c_{3,0}, c_{3,1}) = (1, 1)$, and
$(c_{4,0}, c_{4,1}) = (0, 3)$. -/
def example2Coeff : ℕ → Fin 2 → ZMod 5
  | 1, ⟨0, _⟩ => 1
  | 1, ⟨1, _⟩ => 3
  | 2, ⟨0, _⟩ => 2
  | 2, ⟨1, _⟩ => 4
  | 3, ⟨0, _⟩ => 1
  | 3, ⟨1, _⟩ => 1
  | 4, ⟨0, _⟩ => 0
  | 4, ⟨1, _⟩ => 3
  | _, _ => 0

/-- Definitional equation for `example2Coeff`. -/
theorem example2Coeff_def :
    example2Coeff = fun l k ↦ match l, k with
      | 1, ⟨0, _⟩ => (1 : ZMod 5)
      | 1, ⟨1, _⟩ => 3
      | 2, ⟨0, _⟩ => 2
      | 2, ⟨1, _⟩ => 4
      | 3, ⟨0, _⟩ => 1
      | 3, ⟨1, _⟩ => 1
      | 4, ⟨0, _⟩ => 0
      | 4, ⟨1, _⟩ => 3
      | _, _ => 0 := rfl

/-- Explicit $5 \times 25$ sequence set over $\mathbb{Z}_5$ printed in the $5$-ary $(5, 25)$-CSS
example. -/
def example2Seq : Matrix (Fin 5) (Fin 25) (ZMod 5) :=
  Matrix.of ![
    ![0, 4, 3, 3, 0, 1, 1, 1, 2, 0, 3, 4, 0, 2, 1, 4, 1, 3, 1, 1, 2, 0, 3, 2, 3],
    ![0, 4, 3, 3, 0, 2, 2, 2, 3, 1, 0, 1, 2, 4, 3, 2, 4, 1, 4, 4, 1, 4, 2, 1, 2],
    ![0, 4, 3, 3, 0, 3, 3, 3, 4, 2, 2, 3, 4, 1, 0, 0, 2, 4, 2, 2, 0, 3, 1, 0, 1],
    ![0, 4, 3, 3, 0, 4, 4, 4, 0, 3, 4, 0, 1, 3, 2, 3, 0, 2, 0, 0, 4, 2, 0, 4, 0],
    ![0, 4, 3, 3, 0, 0, 0, 0, 1, 4, 1, 2, 3, 0, 4, 1, 3, 0, 3, 3, 3, 1, 4, 3, 4]
  ]

/-- Definitional formula for `example2Seq`. -/
theorem example2Seq_def :
    example2Seq =
      Matrix.of ![
        ![0, 4, 3, 3, 0, 1, 1, 1, 2, 0, 3, 4, 0, 2, 1, 4, 1, 3, 1, 1, 2, 0, 3, 2, 3],
        ![0, 4, 3, 3, 0, 2, 2, 2, 3, 1, 0, 1, 2, 4, 3, 2, 4, 1, 4, 4, 1, 4, 2, 1, 2],
        ![0, 4, 3, 3, 0, 3, 3, 3, 4, 2, 2, 3, 4, 1, 0, 0, 2, 4, 2, 2, 0, 3, 1, 0, 1],
        ![0, 4, 3, 3, 0, 4, 4, 4, 0, 3, 4, 0, 1, 3, 2, 3, 0, 2, 0, 0, 4, 2, 0, 4, 0],
        ![0, 4, 3, 3, 0, 0, 0, 0, 1, 4, 1, 2, 3, 0, 4, 1, 3, 0, 3, 3, 3, 1, 4, 3, 4]
      ] := rfl

private lemma rootOfUnity_five_eq_pow (x : ZMod 5) :
    InformationTheory.rootOfUnity 5 (by omega) x =
      InformationTheory.rootOfUnity 5 (by omega) (1 : ZMod 5) ^ x.val := by
  have hx : ((x.val : ℕ) : ZMod 5) * (1 : ZMod 5) = x := by
    rw [mul_one, ZMod.natCast_zmod_val]
  conv_lhs => rw [← hx]
  exact InformationTheory.rootOfUnity_natCast_mul (by omega) x.val 1

private def countFiveDiff (τ : ℕ) (r : Fin 5) : ℕ :=
  (Finset.univ.filter (fun ni : Fin 5 × Fin 25 ↦
    ni.2.val + τ < 25 ∧
      (example2Seq ni.1 ni.2 -
        example2Seq ni.1 ⟨(ni.2.val + τ) % 25, Nat.mod_lt _ (by omega)⟩).val = r.val)).card

private lemma setAutoCorr_five_eq_count (τ : ℕ) :
    setAutoCorr 5 (by omega) example2Seq (τ : ℤ) =
      ∑ r : Fin 5, ((countFiveDiff τ r : ℕ) : ℂ) *
        InformationTheory.rootOfUnity 5 (by omega) (1 : ZMod 5) ^ r.val := by
  classical
  rw [setAutoCorr_apply, setCrossCorr_eq_sum_rows]
  have hseq : ∀ n : Fin 5,
      seqCrossCorr 5 (by omega) (example2Seq n) (example2Seq n) (τ : ℤ) =
        ∑ i : Fin 25,
          if i.val + τ < 25 then
            InformationTheory.rootOfUnity 5 (by omega) (1 : ZMod 5) ^
              (example2Seq n i -
                example2Seq n ⟨(i.val + τ) % 25, Nat.mod_lt _ (by omega)⟩).val
          else 0 := by
    intro n
    rw [seqCrossCorr_eq_ite]
    have hnonneg : (0 : ℤ) ≤ (τ : ℤ) := Int.natCast_nonneg τ
    rw [ite_eq_left hnonneg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have habs : (τ : ℤ).natAbs = τ := Int.natAbs_natCast τ
    by_cases hi : i.val + τ < 25
    · have hi' : i.val + (τ : ℤ).natAbs < 25 := by omega
      rw [dite_eq_left hi', ite_eq_left hi]
      have hfin : (⟨i.val + (τ : ℤ).natAbs, hi'⟩ : Fin 25) =
          ⟨(i.val + τ) % 25, Nat.mod_lt _ (by omega)⟩ := by
        ext
        simp [habs, Nat.mod_eq_of_lt hi]
      rw [hfin]
      exact rootOfUnity_five_eq_pow _
    · have hi' : ¬ (i.val + (τ : ℤ).natAbs < 25) := by omega
      rw [dite_eq_right hi', ite_eq_right hi]
  simp_rw [hseq]
  rw [← Fintype.sum_prod_type (f := fun ni : Fin 5 × Fin 25 ↦
    if ni.2.val + τ < 25 then
      InformationTheory.rootOfUnity 5 (by omega) (1 : ZMod 5) ^
        (example2Seq ni.1 ni.2 -
          example2Seq ni.1 ⟨(ni.2.val + τ) % 25, Nat.mod_lt _ (by omega)⟩).val
    else 0)]
  let g : Fin 5 × Fin 25 → Fin 5 := fun ni ↦
    ⟨(example2Seq ni.1 ni.2 -
      example2Seq ni.1 ⟨(ni.2.val + τ) % 25, Nat.mod_lt _ (by omega)⟩).val, ZMod.val_lt _⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin 5)))
    (g := g) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_filter]
  have hterm : ∀ ni : Fin 5 × Fin 25,
      (if g ni = r then
        (if ni.2.val + τ < 25 then
          InformationTheory.rootOfUnity 5 (by omega) (1 : ZMod 5) ^
            (example2Seq ni.1 ni.2 -
              example2Seq ni.1 ⟨(ni.2.val + τ) % 25, Nat.mod_lt _ (by omega)⟩).val
        else 0)
      else 0) =
      if ni.2.val + τ < 25 ∧
          (example2Seq ni.1 ni.2 -
            example2Seq ni.1 ⟨(ni.2.val + τ) % 25, Nat.mod_lt _ (by omega)⟩).val = r.val then
        InformationTheory.rootOfUnity 5 (by omega) (1 : ZMod 5) ^ r.val
      else 0 := by
    intro ni
    by_cases h1 : ni.2.val + τ < 25 <;>
      by_cases h2 : (example2Seq ni.1 ni.2 -
        example2Seq ni.1 ⟨(ni.2.val + τ) % 25, Nat.mod_lt _ (by omega)⟩).val = r.val <;>
      simp [g, Fin.ext_iff, h1, h2]
  rw [Finset.sum_congr rfl (fun ni _ ↦ hterm ni), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, countFiveDiff]

private lemma example2Seq_count_check :
    ∀ (t : Fin 24) (r : Fin 5),
      countFiveDiff (t.val + 1) r = 25 - (t.val + 1) := by
  decide

private lemma sum_fifth_rootOfUnity_eq_zero :
    ∑ r : Fin 5, InformationTheory.rootOfUnity 5 (by omega) (1 : ZMod 5) ^ r.val = 0 := by
  have h := InformationTheory.sum_rootOfUnity_eq_zero (q := 5) (by omega) (k := 1) (by decide)
  refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) h
  rw [← InformationTheory.rootOfUnity_natCast_mul (by omega) r.val 1]
  congr 1
  simp [mul_comm]

/-- Verification that `example2Seq` is a $5$-ary $(5, 25)$-CSS. -/
theorem example2Seq_isCSS :
    IsCSS 5 (by omega) 5 25 example2Seq := by
  refine isCSS_of_pos 5 (by omega) fun τ hτ ↦ ?_
  have habs : |τ| = τ := abs_of_pos hτ
  by_cases hle : (25 : ℤ) ≤ τ
  · rw [setAutoCorr_apply]
    exact setCrossCorr_eq_zero_of_le 5 (by omega) example2Seq example2Seq (by omega)
  · have hτEq : (τ.toNat : ℤ) = τ := by omega
    rw [← hτEq, setAutoCorr_five_eq_count τ.toNat]
    let t : Fin 24 := ⟨τ.toNat - 1, by omega⟩
    have ht : τ.toNat = t.val + 1 := by
      simp only [t]
      omega
    have hcnt : ∀ r : Fin 5, countFiveDiff τ.toNat r = 25 - τ.toNat := by
      intro r
      rw [ht]
      exact example2Seq_count_check t r
    simp_rw [hcnt, ← Finset.mul_sum, sum_fifth_rootOfUnity_eq_zero, mul_zero]

/-- Discrepancy at index $15$ ($x_2 = 3, x_1 = 0$) between the printed sequence set `example2Seq`
(entry $4$) and the general EBF evaluation `ebfCSSSet` with `example2Coeff` (entry $0$). -/
theorem example2Seq_mismatch_15 :
    example2Seq 0 ⟨15, by omega⟩ = 4 ∧
      ebfCSSSet 5 (by omega) 2 (by omega) 1 (Equiv.swap 0 1) example2Coeff 0 0 ⟨15, by omega⟩ =
        0 := by
  decide

end ExampleTwo

end Papers.arxiv_2105_10147
