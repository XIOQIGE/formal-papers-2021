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

public import Papers.arxiv_2105_10147.EBFComplementarySets

/-!
# Z-Complementary Code Sets from Extended Boolean Functions

Formalizes the extended Boolean function (EBF) construction of $q$-ary Z-complementary code sets
(ZCCSs) in Section 3 of Bingsheng Shen, Yang Yang, and Zhengchun Zhou, *New Construction of
Z-Complementary Code Sets and Mutually Orthogonal Complementary Sequence Sets*
(`arXiv:2105.10147v1`), proved under standard Lean axioms:

* General $q$-ary EBF ZCCS family (`ebfZCCSFunc`, `ebfZCCSFamily`) of family size $q^{v+1}$,
  flock size $q$, sequence length $q^m$, and zero-correlation zone $q^{m-v}$ for $q \ge 2$,
  $m \ge 2$, $0 \le v < m$, unit couplings $\alpha, \beta \in \mathbb{Z}_q^\times$, coordinate
  permutation $\pi \in S_{m-v}$, and arbitrary univariate polynomial terms
  $\sum_{l=1}^{q-1} \sum_{k=0}^{m-1} c_{l,k} x_k^l + c_0$, together with the ZCCS proof
  (`ebfZCCSFamily_isZCCS`).
* Optimality of the family size $q^{v+1} = q \cdot (q^m / q^{m-v})$ (`ebfZCCSFamily_optimal`)
  and reduction to a $(q, q^m)$-CCC when $v = 0$ (`ebfZCCSFamily_ccc_of_v_zero`).
* Explicit verification of the ternary $(9, 3, 27, 9)$-ZCCS (`example3Coeff`, `example3ZCCS`,
  `example3ZCCS_isZCCS`, `table1Matrices`, `example3ZCCS_eq_table1`, `table1Matrices_isZCCS`).

## Main declarations

* `Papers.arxiv_2105_10147.ebfZCCSFunc`, `Papers.arxiv_2105_10147.ebfZCCSFunc_def`,
  `Papers.arxiv_2105_10147.ebfZCCSFunc_apply`
* `Papers.arxiv_2105_10147.ebfZCCSFamily`, `Papers.arxiv_2105_10147.ebfZCCSFamily_def`,
  `Papers.arxiv_2105_10147.ebfZCCSFamily_apply`
* `Papers.arxiv_2105_10147.ebfZCCSFamily_isZCCS`
* `Papers.arxiv_2105_10147.ebfZCCSFamily_optimal`,
  `Papers.arxiv_2105_10147.ebfZCCSFamily_ccc_of_v_zero`
* `Papers.arxiv_2105_10147.example3Coeff`, `Papers.arxiv_2105_10147.example3Coeff_def`,
  `Papers.arxiv_2105_10147.example3ZCCS`, `Papers.arxiv_2105_10147.example3ZCCS_def`,
  `Papers.arxiv_2105_10147.example3ZCCS_isZCCS`,
  `Papers.arxiv_2105_10147.table1Matrices`, `Papers.arxiv_2105_10147.table1Matrices_def`,
  `Papers.arxiv_2105_10147.example3ZCCS_eq_table1`,
  `Papers.arxiv_2105_10147.table1Matrices_isZCCS`

## Source correspondence

* Section 3 (`Theorem 2`):
  `ebfZCCSFunc`, `ebfZCCSFamily`, `ebfZCCSFamily_isZCCS`.
* Section 3 (`Remark 1` and `Remark 2`):
  `ebfZCCSFamily_optimal`, `ebfZCCSFamily_ccc_of_v_zero`.
* Section 3 (`Example 3` and `Table 1`):
  `example3Coeff`, `example3ZCCS`, `example3ZCCS_isZCCS`, `table1Matrices`,
  `example3ZCCS_eq_table1`, `table1Matrices_isZCCS`.
-/

@[expose] public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2105_10147

/-! ### General $q$-ary EBF Z-Complementary Code Sets -/

section EBFZCCSConstruction

/-- Extended Boolean function
$s_n^p(\mathbf{x}) = \alpha \sum_{k=0}^{m-v-2} x_{\pi(k)} x_{\pi(k+1)} +
\sum_{l=1}^{q-1} \sum_{k=0}^{m-1} c_{l,k} x_k^l + c_0 + n x_{\pi(0)} +
\beta \bigl(p_0 x_{\pi(m-v-1)} + \sum_{k=0}^{v-1} p_{k+1} x_{m-v+k}\bigr)$ over
$\mathbb{Z}_q$. -/
def ebfZCCSFunc (q m v : ℕ) (hq : 0 < q) (hv : v < m)
    (α β : ZMod q) (π : Equiv.Perm (Fin (m - v)))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q)
    (p : Fin (q ^ (v + 1))) (n : Fin q) (x : Fin m → ZMod q) : ZMod q :=
  have hmSub : 1 ≤ m - v := by omega
  let pDig : Fin (v + 1) → ZMod q :=
    fun r ↦ ((littleEndianDigit q (v + 1) hq p r).val : ZMod q)
  let quad := α * ∑ k : Fin (m - v - 1),
    x ⟨(π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩).val, by omega⟩ *
    x ⟨(π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩).val, by omega⟩
  let poly := (∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c l k * (x k) ^ l) + c₀
  let rowLin := (n.val : ZMod q) * x ⟨(π ⟨0, hmSub⟩).val, by omega⟩
  let famLin := β * (pDig ⟨0, Nat.succ_pos v⟩ *
    x ⟨(π ⟨m - v - 1, Nat.sub_lt hmSub zero_lt_one⟩).val, by omega⟩ +
    ∑ k : Fin v, pDig k.succ * x ⟨m - v + k.val, by omega⟩)
  quad + poly + rowLin + famLin

/-- Definitional formula for `ebfZCCSFunc`. -/
theorem ebfZCCSFunc_def (q m v : ℕ) (hq : 0 < q) (hv : v < m)
    (α β : ZMod q) (π : Equiv.Perm (Fin (m - v)))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q)
    (p : Fin (q ^ (v + 1))) (n : Fin q) :
    ebfZCCSFunc q m v hq hv α β π c c₀ p n = fun x ↦
      have hmSub : 1 ≤ m - v := by omega
      let pDig : Fin (v + 1) → ZMod q :=
        fun r ↦ ((littleEndianDigit q (v + 1) hq p r).val : ZMod q)
      let quad := α * ∑ k : Fin (m - v - 1),
        x ⟨(π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩).val, by omega⟩ *
        x ⟨(π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩).val, by omega⟩
      let poly := (∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c l k * (x k) ^ l) + c₀
      let rowLin := (n.val : ZMod q) * x ⟨(π ⟨0, hmSub⟩).val, by omega⟩
      let famLin := β * (pDig ⟨0, Nat.succ_pos v⟩ *
        x ⟨(π ⟨m - v - 1, Nat.sub_lt hmSub zero_lt_one⟩).val, by omega⟩ +
        ∑ k : Fin v, pDig k.succ * x ⟨m - v + k.val, by omega⟩)
      quad + poly + rowLin + famLin := rfl

/-- Evaluation of `ebfZCCSFunc` at $\mathbf{x} \in \mathbb{Z}_q^m$. -/
@[simp, grind =]
theorem ebfZCCSFunc_apply (q m v : ℕ) (hq : 0 < q) (hv : v < m)
    (α β : ZMod q) (π : Equiv.Perm (Fin (m - v)))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q)
    (p : Fin (q ^ (v + 1))) (n : Fin q) (x : Fin m → ZMod q) :
    ebfZCCSFunc q m v hq hv α β π c c₀ p n x =
      have hmSub : 1 ≤ m - v := by omega
      let pDig : Fin (v + 1) → ZMod q :=
        fun r ↦ ((littleEndianDigit q (v + 1) hq p r).val : ZMod q)
      let quad := α * ∑ k : Fin (m - v - 1),
        x ⟨(π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩).val, by omega⟩ *
        x ⟨(π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩).val, by omega⟩
      let poly := (∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c l k * (x k) ^ l) + c₀
      let rowLin := (n.val : ZMod q) * x ⟨(π ⟨0, hmSub⟩).val, by omega⟩
      let famLin := β * (pDig ⟨0, Nat.succ_pos v⟩ *
        x ⟨(π ⟨m - v - 1, Nat.sub_lt hmSub zero_lt_one⟩).val, by omega⟩ +
        ∑ k : Fin v, pDig k.succ * x ⟨m - v + k.val, by omega⟩)
      quad + poly + rowLin + famLin := rfl

/-- Family $\mathcal{S} = \{\mathbf{S}^p\}_{p=0}^{q^{v+1}-1}$ of $q^{v+1}$ sequence sets of
size $q \times q^m$ over $\mathbb{Z}_q$ generated by `ebfZCCSFunc`. -/
def ebfZCCSFamily (q m v : ℕ) (hq : 0 < q) (hv : v < m)
    (α β : ZMod q) (π : Equiv.Perm (Fin (m - v)))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q) :
    Fin (q ^ (v + 1)) → Matrix (Fin q) (Fin (q ^ m)) (ZMod q) :=
  fun p ↦ Matrix.of fun n ↦ ebfSeq q m hq (ebfZCCSFunc q m v hq hv α β π c c₀ p n)

/-- Definitional formula for `ebfZCCSFamily`. -/
theorem ebfZCCSFamily_def (q m v : ℕ) (hq : 0 < q) (hv : v < m)
    (α β : ZMod q) (π : Equiv.Perm (Fin (m - v)))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q) :
    ebfZCCSFamily q m v hq hv α β π c c₀ =
      fun p ↦ Matrix.of fun n ↦ ebfSeq q m hq (ebfZCCSFunc q m v hq hv α β π c c₀ p n) := rfl

/-- Entrywise evaluation of `ebfZCCSFamily`. -/
@[simp, grind =]
theorem ebfZCCSFamily_apply (q m v : ℕ) (hq : 0 < q) (hv : v < m)
    (α β : ZMod q) (π : Equiv.Perm (Fin (m - v)))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q)
    (p : Fin (q ^ (v + 1))) (n : Fin q) (i : Fin (q ^ m)) :
    ebfZCCSFamily q m v hq hv α β π c c₀ p n i =
      ebfSeq q m hq (ebfZCCSFunc q m v hq hv α β π c c₀ p n) i := rfl

private def zccsFamCoord (m v : ℕ) (hv : v < m) (π : Equiv.Perm (Fin (m - v))) :
    Fin (v + 1) → Fin m :=
  Fin.cases
    ⟨(π ⟨m - v - 1, by omega⟩).val, by omega⟩
    (fun k ↦ ⟨m - v + k.val, by omega⟩)

private lemma zccsFamCoord_zero (m v : ℕ) (hv : v < m) (π : Equiv.Perm (Fin (m - v))) :
    zccsFamCoord m v hv π 0 = ⟨(π ⟨m - v - 1, by omega⟩).val, by omega⟩ := rfl

private lemma zccsFamCoord_succ (m v : ℕ) (hv : v < m) (π : Equiv.Perm (Fin (m - v)))
    (k : Fin v) :
    zccsFamCoord m v hv π k.succ = ⟨m - v + k.val, by omega⟩ := rfl

private lemma zccsFamCoord_injective (m v : ℕ) (hv : v < m) (π : Equiv.Perm (Fin (m - v))) :
    Function.Injective (zccsFamCoord m v hv π) := by
  intro j₁ j₂ hEq
  cases j₁ using Fin.cases with
  | zero =>
    cases j₂ using Fin.cases with
    | zero => rfl
    | succ k₂ =>
      have hlt : (π ⟨m - v - 1, by omega⟩).val < m - v := (π ⟨m - v - 1, by omega⟩).isLt
      have hval := congrArg Fin.val hEq
      simp only [zccsFamCoord_zero, zccsFamCoord_succ] at hval
      omega
  | succ k₁ =>
    cases j₂ using Fin.cases with
    | zero =>
      have hlt : (π ⟨m - v - 1, by omega⟩).val < m - v := (π ⟨m - v - 1, by omega⟩).isLt
      have hval := congrArg Fin.val hEq
      simp only [zccsFamCoord_zero, zccsFamCoord_succ] at hval
      omega
    | succ k₂ =>
      have hval := congrArg Fin.val hEq
      simp only [zccsFamCoord_succ] at hval
      congr 1
      exact Fin.ext (by omega)

private def shiftCoord (q m : ℕ) (hq : 0 < q) (c : Fin m) (d : Fin q)
    (x : Fin (q ^ m)) : Fin (q ^ m) :=
  (littleEndianDigitEquiv q m hq).symm
    (shiftDigitTuple q m hq c (d.val : ZMod q) (littleEndianDigit q m hq x))

private lemma littleEndianDigit_shiftCoord (q m : ℕ) (hq : 0 < q) (c : Fin m)
    (d : Fin q) (x : Fin (q ^ m)) (k : Fin m) :
    littleEndianDigit q m hq (shiftCoord q m hq c d x) k =
      shiftDigitTuple q m hq c (d.val : ZMod q) (littleEndianDigit q m hq x) k :=
  congrFun ((littleEndianDigitEquiv q m hq).apply_symm_apply _) k

private lemma shiftCoord_injective (q m : ℕ) (hq : 0 < q) (c : Fin m) (d : Fin q) :
    Function.Injective (shiftCoord q m hq c d) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  intro x y hEq
  have hTup : shiftDigitTuple q m hq c (d.val : ZMod q) (littleEndianDigit q m hq x) =
      shiftDigitTuple q m hq c (d.val : ZMod q) (littleEndianDigit q m hq y) :=
    (littleEndianDigitEquiv q m hq).symm.injective hEq
  apply eq_of_littleEndianDigit_eq hq
  intro j
  by_cases hjc : j = c
  · subst hjc
    have h1 := congrArg (fun f ↦ ((f j).val : ZMod q)) hTup
    simp only [shiftDigitTuple_self] at h1
    have h2 : ((littleEndianDigit q m hq x j).val : ZMod q) =
        ((littleEndianDigit q m hq y j).val : ZMod q) := add_right_cancel h1
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (littleEndianDigit q m hq x j).isLt,
      Nat.mod_eq_of_lt (littleEndianDigit q m hq y j).isLt] at hv
    exact Fin.ext hv
  · have h1 := congrArg (fun f ↦ f j) hTup
    simpa only [shiftDigitTuple_of_ne q m hq hjc] using h1

private lemma not_dvd_sub_fin {q : ℕ} {a b : Fin q} (hab : a ≠ b) :
    ¬ ((q : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ))) := by
  rintro ⟨t, ht⟩
  have ha : a.val < q := a.isLt
  have hb : b.val < q := b.isLt
  have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  have ht0 : t = 0 := by nlinarith
  subst ht0
  omega

private lemma sum_rootOfUnity_unit_mul_eq_zero {q : ℕ} (hq : 2 ≤ q)
    (baseDiff β : ZMod q) (hβ : IsUnit β) {kZ : ℤ} (hk : ¬ ((q : ℤ) ∣ kZ)) :
    ∑ d : Fin q,
      InformationTheory.rootOfUnity q (by omega)
        (baseDiff + β * ((kZ : ZMod q) * ((d.val : ℕ) : ZMod q))) = 0 := by
  have hqPos : 0 < q := by omega
  have : NeZero q := ⟨by omega⟩
  have hcopNat : Nat.Coprime β.val q :=
    (ZMod.isUnit_iff_coprime β.val q).mp (by simpa using hβ)
  have hcopInt : IsCoprime (β.val : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcopNat
  have hkMul : ¬ ((q : ℤ) ∣ (β.val : ℤ) * kZ) :=
    fun hdvd ↦ hk (hcopInt.symm.dvd_of_dvd_mul_left hdvd)
  have hterm : ∀ d : Fin q,
      InformationTheory.rootOfUnity q hqPos
        (baseDiff + β * ((kZ : ZMod q) * ((d.val : ℕ) : ZMod q))) =
      InformationTheory.rootOfUnity q hqPos baseDiff *
        InformationTheory.rootOfUnity q hqPos
          ((((β.val : ℤ) * kZ : ℤ) : ZMod q) * ((d.val : ℕ) : ZMod q)) := by
    intro d
    rw [InformationTheory.rootOfUnity_add hqPos]
    congr 2
    push_cast
    rw [ZMod.natCast_zmod_val, mul_assoc]
  rw [Finset.sum_congr rfl (fun d _ ↦ hterm d), ← Finset.mul_sum,
    InformationTheory.sum_rootOfUnity_eq_zero hq hkMul, mul_zero]

private lemma ebfZCCSFunc_sub_eq (q m v : ℕ) (hq : 0 < q) (hv : v < m)
    (α β : ZMod q) (π : Equiv.Perm (Fin (m - v)))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q)
    (r t : Fin (q ^ (v + 1))) (n : Fin q) (x : Fin m → ZMod q) :
    ebfZCCSFunc q m v hq hv α β π c c₀ r n x -
      ebfZCCSFunc q m v hq hv α β π c c₀ t n x =
      β * ∑ j : Fin (v + 1),
        (((littleEndianDigit q (v + 1) hq r j).val : ZMod q) -
         ((littleEndianDigit q (v + 1) hq t j).val : ZMod q)) *
        x (zccsFamCoord m v hv π j) := by
  simp only [ebfZCCSFunc_apply]
  have hsum :
      (∑ j : Fin (v + 1),
        (((littleEndianDigit q (v + 1) hq r j).val : ZMod q) -
         ((littleEndianDigit q (v + 1) hq t j).val : ZMod q)) *
        x (zccsFamCoord m v hv π j)) =
      (((littleEndianDigit q (v + 1) hq r ⟨0, Nat.succ_pos v⟩).val : ZMod q) -
       ((littleEndianDigit q (v + 1) hq t ⟨0, Nat.succ_pos v⟩).val : ZMod q)) *
        x ⟨(π ⟨m - v - 1, Nat.sub_lt (by omega) zero_lt_one⟩).val, by omega⟩ +
      ∑ k : Fin v,
        (((littleEndianDigit q (v + 1) hq r k.succ).val : ZMod q) -
         ((littleEndianDigit q (v + 1) hq t k.succ).val : ZMod q)) *
        x ⟨m - v + k.val, by omega⟩ := by
    rw [Fin.sum_univ_succ]
    rfl
  have hdiff :
      (∑ k : Fin v,
        ((littleEndianDigit q (v + 1) hq r k.succ).val : ZMod q) * x ⟨m - v + k.val, by omega⟩) -
      (∑ k : Fin v,
        ((littleEndianDigit q (v + 1) hq t k.succ).val : ZMod q) * x ⟨m - v + k.val, by omega⟩) =
      ∑ k : Fin v,
        (((littleEndianDigit q (v + 1) hq r k.succ).val : ZMod q) -
         ((littleEndianDigit q (v + 1) hq t k.succ).val : ZMod q)) *
        x ⟨m - v + k.val, by omega⟩ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, ← hdiff]
  ring

private lemma ebfZCCSFamily_zero_lag_of_ne (q : ℕ) (hq : 2 ≤ q) (m : ℕ) (v : ℕ) (hv : v < m)
    (α β : ZMod q) (hβ : IsUnit β) (π : Equiv.Perm (Fin (m - v)))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q)
    {r t : Fin (q ^ (v + 1))} (hrt : r ≠ t) :
    setCrossCorr q (by omega)
      (ebfZCCSFamily q m v (by omega) hv α β π c c₀ r)
      (ebfZCCSFamily q m v (by omega) hv α β π c c₀ t) 0 = 0 := by
  have hqPos : 0 < q := by omega
  have hex : ∃ j₀ : Fin (v + 1),
      littleEndianDigit q (v + 1) hqPos r j₀ ≠ littleEndianDigit q (v + 1) hqPos t j₀ := by
    by_contra hAll
    push Not at hAll
    exact hrt (eq_of_littleEndianDigit_eq hqPos hAll)
  rcases hex with ⟨j₀, hj₀⟩
  let cStar : Fin m := zccsFamCoord m v hv π j₀
  rw [setCrossCorr_eq_sum_rows]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [seqCrossCorr_zero]
  refine InformationTheory.sum_eq_zero_of_fin_orbit hqPos Finset.univ _
    (shiftCoord q m hqPos cStar) (fun _ _ _ ↦ Finset.mem_univ _)
    (fun d ↦ (shiftCoord_injective q m hqPos cStar d).injOn) fun i _ ↦ ?_
  let baseDiff : ZMod q :=
    ebfZCCSFamily q m v hqPos hv α β π c c₀ r n i -
      ebfZCCSFamily q m v hqPos hv α β π c c₀ t n i
  let kZ : ℤ :=
    ((littleEndianDigit q (v + 1) hqPos r j₀).val : ℤ) -
      ((littleEndianDigit q (v + 1) hqPos t j₀).val : ℤ)
  have hkNotDvd : ¬ ((q : ℤ) ∣ kZ) := not_dvd_sub_fin hj₀
  have hterm : ∀ d : Fin q,
      InformationTheory.rootOfUnity q hqPos
        (ebfZCCSFamily q m v hqPos hv α β π c c₀ r n (shiftCoord q m hqPos cStar d i) -
          ebfZCCSFamily q m v hqPos hv α β π c c₀ t n (shiftCoord q m hqPos cStar d i)) =
      InformationTheory.rootOfUnity q hqPos
        (baseDiff + β * ((kZ : ZMod q) * ((d.val : ℕ) : ZMod q))) := by
    intro d
    congr 1
    simp only [ebfZCCSFamily_apply, ebfSeq_apply, ebfZCCSFunc_sub_eq, baseDiff, kZ]
    have hsum :
        (∑ j : Fin (v + 1),
          (((littleEndianDigit q (v + 1) hqPos r j).val : ZMod q) -
           ((littleEndianDigit q (v + 1) hqPos t j).val : ZMod q)) *
          ((littleEndianDigit q m hqPos (shiftCoord q m hqPos cStar d i)
            (zccsFamCoord m v hv π j)).val : ZMod q)) =
        (∑ j : Fin (v + 1),
          (((littleEndianDigit q (v + 1) hqPos r j).val : ZMod q) -
           ((littleEndianDigit q (v + 1) hqPos t j).val : ZMod q)) *
          ((littleEndianDigit q m hqPos i (zccsFamCoord m v hv π j)).val : ZMod q)) +
        (((littleEndianDigit q (v + 1) hqPos r j₀).val : ZMod q) -
         ((littleEndianDigit q (v + 1) hqPos t j₀).val : ZMod q)) * (d.val : ZMod q) := by
      have htermj : ∀ j : Fin (v + 1),
          (((littleEndianDigit q (v + 1) hqPos r j).val : ZMod q) -
           ((littleEndianDigit q (v + 1) hqPos t j).val : ZMod q)) *
          ((littleEndianDigit q m hqPos (shiftCoord q m hqPos cStar d i)
            (zccsFamCoord m v hv π j)).val : ZMod q) =
          (((littleEndianDigit q (v + 1) hqPos r j).val : ZMod q) -
           ((littleEndianDigit q (v + 1) hqPos t j).val : ZMod q)) *
          ((littleEndianDigit q m hqPos i (zccsFamCoord m v hv π j)).val : ZMod q) +
          if j = j₀ then
            (((littleEndianDigit q (v + 1) hqPos r j₀).val : ZMod q) -
             ((littleEndianDigit q (v + 1) hqPos t j₀).val : ZMod q)) * (d.val : ZMod q)
          else 0 := by
        intro j
        rw [littleEndianDigit_shiftCoord]
        by_cases hjj : j = j₀
        · subst hjj
          change (((littleEndianDigit q (v + 1) hqPos r j).val : ZMod q) -
              ((littleEndianDigit q (v + 1) hqPos t j).val : ZMod q)) *
            ((shiftDigitTuple q m hqPos cStar (d.val : ZMod q)
              (littleEndianDigit q m hqPos i) cStar).val : ZMod q) = _
          rw [shiftDigitTuple_self, ite_eq_left rfl]
          ring
        · have hne : zccsFamCoord m v hv π j ≠ cStar :=
            fun hEq ↦ hjj ((zccsFamCoord_injective m v hv π) hEq)
          rw [shiftDigitTuple_of_ne q m hqPos hne, ite_eq_right hjj, add_zero]
      rw [Finset.sum_congr rfl (fun j _ ↦ htermj j), Finset.sum_add_distrib,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j₀)]
    rw [hsum]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun d _ ↦ hterm d)]
  exact sum_rootOfUnity_unit_mul_eq_zero hq baseDiff β hβ hkNotDvd

private def blockCoeff (q m v : ℕ) (hq : 0 < q) (hv : v < m)
    (β : ZMod q) (π : Equiv.Perm (Fin (m - v)))
    (c : ℕ → Fin m → ZMod q) (p : Fin (q ^ (v + 1))) :
    ℕ → Fin (m - v) → ZMod q :=
  fun l kLow ↦
    c l ⟨kLow.val, by omega⟩ +
      if l = 1 ∧ kLow = π ⟨m - v - 1, by omega⟩ then
        β * ((littleEndianDigit q (v + 1) hq p ⟨0, Nat.succ_pos v⟩).val : ZMod q)
      else 0

private def blockConst (q m v : ℕ) (hq : 0 < q) (hv : v < m)
    (β : ZMod q) (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q)
    (p : Fin (q ^ (v + 1))) (y : Fin (q ^ v)) : ZMod q :=
  (∑ l ∈ Finset.Ico 1 q, ∑ kHigh : Fin v,
    c l ⟨m - v + kHigh.val, by omega⟩ *
      (((littleEndianDigit q v hq y kHigh).val : ZMod q) ^ l)) +
  c₀ +
  β * ∑ kHigh : Fin v,
    ((littleEndianDigit q (v + 1) hq p kHigh.succ).val : ZMod q) *
      ((littleEndianDigit q v hq y kHigh).val : ZMod q)

private lemma blockCoeff_eq_of_ne (q m v : ℕ) (hq : 0 < q) (hv : v < m)
    (β : ZMod q) (π : Equiv.Perm (Fin (m - v)))
    (c : ℕ → Fin m → ZMod q) (r t : Fin (q ^ (v + 1)))
    (l : ℕ) (kLow : Fin (m - v)) (hk : kLow ≠ π ⟨m - v - 1, by omega⟩) :
    blockCoeff q m v hq hv β π c r l kLow = blockCoeff q m v hq hv β π c t l kLow := by
  have hnot : ¬ (l = 1 ∧ kLow = π ⟨m - v - 1, by omega⟩) := fun h ↦ hk h.2
  simp only [blockCoeff, ite_eq_right hnot]

private def zccsSplitEquiv (q m v : ℕ) (hq : 0 < q) (hv : v < m) :
    Fin (q ^ m) ≃ Fin (q ^ (m - v)) × Fin (q ^ v) :=
  (finCongr (show q ^ m = q ^ ((m - v) + v) by rw [Nat.sub_add_cancel (by omega)])).trans
    (littleEndianSplitEquiv q (m - v) v hq)

private lemma zccsSplitEquiv_symm_val (q m v : ℕ) (hq : 0 < q) (hv : v < m)
    (xLow : Fin (q ^ (m - v))) (y : Fin (q ^ v)) :
    ((zccsSplitEquiv q m v hq hv).symm (xLow, y)).val = xLow.val + y.val * q ^ (m - v) :=
  rfl

private lemma littleEndianDigit_zccsSplit_low (q m v : ℕ) (hq : 0 < q) (hv : v < m)
    (xLow : Fin (q ^ (m - v))) (y : Fin (q ^ v)) (kLow : Fin (m - v)) :
    littleEndianDigit q m hq ((zccsSplitEquiv q m v hq hv).symm (xLow, y))
      ⟨kLow.val, by omega⟩ =
      littleEndianDigit q (m - v) hq xLow kLow := by
  have hsplit := congrArg Fin.val (littleEndianDigit_split_fst q (m - v) v hq
    ((littleEndianSplitEquiv q (m - v) v hq).symm (xLow, y)) kLow)
  rw [Equiv.apply_symm_apply, littleEndianDigit_val, littleEndianDigit_val,
    Fin.val_castAdd] at hsplit
  ext
  rw [littleEndianDigit_val, littleEndianDigit_val]
  exact hsplit.symm

private lemma littleEndianDigit_zccsSplit_high (q m v : ℕ) (hq : 0 < q) (hv : v < m)
    (xLow : Fin (q ^ (m - v))) (y : Fin (q ^ v)) (kHigh : Fin v) :
    littleEndianDigit q m hq ((zccsSplitEquiv q m v hq hv).symm (xLow, y))
      ⟨m - v + kHigh.val, by omega⟩ =
      littleEndianDigit q v hq y kHigh := by
  have hsplit := congrArg Fin.val (littleEndianDigit_split_snd q (m - v) v hq
    ((littleEndianSplitEquiv q (m - v) v hq).symm (xLow, y)) kHigh)
  rw [Equiv.apply_symm_apply, littleEndianDigit_val, littleEndianDigit_val,
    Fin.val_natAdd] at hsplit
  ext
  rw [littleEndianDigit_val, littleEndianDigit_val]
  exact hsplit.symm

private lemma ebfZCCSFamily_zccsSplit (q : ℕ) (hq : 2 ≤ q) (m : ℕ) (v : ℕ) (hv : v < m)
    (α β : ZMod q) (π : Equiv.Perm (Fin (m - v)))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q)
    (p : Fin (q ^ (v + 1))) (y : Fin (q ^ v)) (n : Fin q) (xLow : Fin (q ^ (m - v))) :
    ebfZCCSFamily q m v (by omega) hv α β π c c₀ p n
      ((zccsSplitEquiv q m v (by omega) hv).symm (xLow, y)) =
      ebfCSSSet q (by omega) (m - v) (by omega) α π
        (blockCoeff q m v (by omega) hv β π c p)
        (blockConst q m v (by omega) hv β c c₀ p y) n xLow := by
  have hqPos : 0 < q := by omega
  have hmSub : 1 ≤ m - v := by omega
  simp only [ebfZCCSFamily_apply, ebfCSSSet_apply, ebfSeq_apply, ebfZCCSFunc_apply,
    ebfCSSFunc_apply]
  let u : Fin (m - v) → ZMod q :=
    fun kLow ↦ ((littleEndianDigit q (m - v) hqPos xLow kLow).val : ZMod q)
  let w : Fin v → ZMod q :=
    fun kHigh ↦ ((littleEndianDigit q v hqPos y kHigh).val : ZMod q)
  let z : Fin m → ZMod q :=
    fun k ↦ ((littleEndianDigit q m hqPos
      ((zccsSplitEquiv q m v hqPos hv).symm (xLow, y)) k).val : ZMod q)
  change α * ∑ k : Fin (m - v - 1),
      z ⟨(π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩).val, by omega⟩ *
        z ⟨(π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩).val, by omega⟩ +
    ((∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c l k * (z k) ^ l) + c₀) +
    (n.val : ZMod q) * z ⟨(π ⟨0, hmSub⟩).val, by omega⟩ +
    β * (((littleEndianDigit q (v + 1) hqPos p ⟨0, Nat.succ_pos v⟩).val : ZMod q) *
      z ⟨(π ⟨m - v - 1, Nat.sub_lt hmSub zero_lt_one⟩).val, by omega⟩ +
      ∑ k : Fin v, ((littleEndianDigit q (v + 1) hqPos p k.succ).val : ZMod q) *
        z ⟨m - v + k.val, by omega⟩) =
    α * ∑ k : Fin (m - v - 1),
      u (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
        u (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) +
    (∑ l ∈ Finset.Ico 1 q, ∑ kLow : Fin (m - v),
      blockCoeff q m v hqPos hv β π c p l kLow * (u kLow) ^ l) +
    blockConst q m v hqPos hv β c c₀ p y +
    (n.val : ZMod q) * u (π ⟨0, hmSub⟩)
  have hzLow : ∀ kLow : Fin (m - v), z ⟨kLow.val, by omega⟩ = u kLow := by
    intro kLow
    simp only [z, u, littleEndianDigit_zccsSplit_low]
  have hzHigh : ∀ kHigh : Fin v, z ⟨m - v + kHigh.val, by omega⟩ = w kHigh := by
    intro kHigh
    simp only [z, w, littleEndianDigit_zccsSplit_high]
  have hquad :
      (∑ k : Fin (m - v - 1),
        z ⟨(π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩).val, by omega⟩ *
          z ⟨(π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩).val, by omega⟩) =
      ∑ k : Fin (m - v - 1),
        u (π ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) *
          u (π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hzLow, hzLow]
  have hrow0 : z ⟨(π ⟨0, hmSub⟩).val, by omega⟩ = u (π ⟨0, hmSub⟩) := hzLow _
  have hfamHigh :
      (∑ k : Fin v, ((littleEndianDigit q (v + 1) hqPos p k.succ).val : ZMod q) *
        z ⟨m - v + k.val, by omega⟩) =
      ∑ k : Fin v, ((littleEndianDigit q (v + 1) hqPos p k.succ).val : ZMod q) * w k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hzHigh]
  have hsplitSum : ∀ g : Fin m → ZMod q,
      (∑ k : Fin m, g k) =
        (∑ kLow : Fin (m - v), g ⟨kLow.val, by omega⟩) +
        (∑ kHigh : Fin v, g ⟨m - v + kHigh.val, by omega⟩) := fun g ↦
    (Fintype.sum_equiv (finCongr (show m = (m - v) + v by omega)) g
      (fun k ↦ g ⟨k.val, by omega⟩) (fun _ ↦ rfl)).trans (Fin.sum_univ_add _)
  have hpolyL :
      (∑ l ∈ Finset.Ico 1 q, ∑ k : Fin m, c l k * (z k) ^ l) =
      (∑ l ∈ Finset.Ico 1 q, ∑ kLow : Fin (m - v), c l ⟨kLow.val, by omega⟩ * (u kLow) ^ l) +
      (∑ l ∈ Finset.Ico 1 q, ∑ kHigh : Fin v,
        c l ⟨m - v + kHigh.val, by omega⟩ * (w kHigh) ^ l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hsplitSum (fun k ↦ c l k * (z k) ^ l)]
    congr 1
    · exact Finset.sum_congr rfl fun kLow _ ↦ by rw [hzLow]
    · exact Finset.sum_congr rfl fun kHigh _ ↦ by rw [hzHigh]
  let kEnd : Fin (m - v) := π ⟨m - v - 1, by omega⟩
  let pDig0 : ZMod q := ((littleEndianDigit q (v + 1) hqPos p ⟨0, Nat.succ_pos v⟩).val : ZMod q)
  have hpolyR :
      (∑ l ∈ Finset.Ico 1 q, ∑ kLow : Fin (m - v),
        blockCoeff q m v hqPos hv β π c p l kLow * (u kLow) ^ l) =
      (∑ l ∈ Finset.Ico 1 q, ∑ kLow : Fin (m - v), c l ⟨kLow.val, by omega⟩ * (u kLow) ^ l) +
        β * pDig0 * u kEnd := by
    have hexpand : ∀ (l : ℕ) (kLow : Fin (m - v)),
        blockCoeff q m v hqPos hv β π c p l kLow * (u kLow) ^ l =
        c l ⟨kLow.val, by omega⟩ * (u kLow) ^ l +
          if l = 1 then (if kLow = kEnd then β * pDig0 * u kEnd else 0) else 0 := by
      intro l kLow
      dsimp only [blockCoeff, kEnd, pDig0]
      by_cases hl : l = 1 <;> by_cases hk : kLow = π ⟨m - v - 1, by omega⟩
      · subst hl hk
        simp only [and_self, ↓reduceIte, pow_one]
        ring
      · simp only [hl, hk, and_false, ↓reduceIte, add_zero]
      · simp only [hl, false_and, ↓reduceIte, add_zero]
      · simp only [hl, false_and, ↓reduceIte, add_zero]
    simp_rw [hexpand, Finset.sum_add_distrib]
    congr 1
    have hinner : ∀ l : ℕ,
        (∑ kLow : Fin (m - v),
          if l = 1 then (if kLow = kEnd then β * pDig0 * u kEnd else 0) else 0) =
        if l = 1 then β * pDig0 * u kEnd else 0 := by
      intro l
      by_cases hl : l = 1
      · simp only [hl, ↓reduceIte, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ kEnd)]
      · simp only [ite_eq_right hl, Finset.sum_const_zero]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Ico.mpr ⟨le_rfl, hq⟩)]
  have hEndEq : (⟨(π ⟨m - v - 1, Nat.sub_lt hmSub zero_lt_one⟩).val, by omega⟩ : Fin m) =
      ⟨kEnd.val, by omega⟩ := rfl
  rw [hquad, hrow0, hEndEq, hzLow kEnd, hfamHigh, hpolyL, hpolyR]
  dsimp only [blockConst, pDig0, w]
  ring

private lemma split_sub_eq_iff {M iLow jLow y₁ y₂ τ : ℤ}
    (hi0 : 0 ≤ iLow) (hiM : iLow < M) (hj0 : 0 ≤ jLow) (hjM : jLow < M)
    (hτ0 : 0 < τ) (hτM : τ < M) :
    (jLow + y₂ * M) - (iLow + y₁ * M) = τ ↔
      (y₂ = y₁ ∧ jLow - iLow = τ) ∨ (y₂ = y₁ + 1 ∧ jLow - iLow = τ - M) := by
  constructor
  · intro h
    have hmul : (y₂ - y₁) * M = τ - (jLow - iLow) := by linear_combination h
    have hge1 : -M < (y₂ - y₁) * M := by omega
    have hlt2 : (y₂ - y₁) * M < 2 * M := by omega
    have hdy0 : 0 ≤ y₂ - y₁ := by nlinarith
    have hdy1 : y₂ - y₁ ≤ 1 := by nlinarith
    rcases (by omega : y₂ - y₁ = 0 ∨ y₂ - y₁ = 1) with hd | hd
    · left
      refine ⟨by omega, ?_⟩
      rw [hd, zero_mul] at hmul
      omega
    · right
      refine ⟨by omega, ?_⟩
      rw [hd, one_mul] at hmul
      omega
  · rintro (⟨rfl, hsub⟩ | ⟨rfl, hsub⟩) <;> linear_combination hsub

private lemma ite_split_sub_eq {M iLow jLow y₁ y₂ τ : ℤ}
    (hi0 : 0 ≤ iLow) (hiM : iLow < M) (hj0 : 0 ≤ jLow) (hjM : jLow < M)
    (hτ0 : 0 < τ) (hτM : τ < M) (z : ℂ) :
    (if (jLow + y₂ * M) - (iLow + y₁ * M) = τ then z else 0) =
      (if y₂ = y₁ ∧ jLow - iLow = τ then z else 0) +
      (if y₂ = y₁ + 1 ∧ jLow - iLow = τ - M then z else 0) := by
  have hiff := split_sub_eq_iff (y₁ := y₁) (y₂ := y₂) hi0 hiM hj0 hjM hτ0 hτM
  by_cases h1 : y₂ = y₁ ∧ jLow - iLow = τ
  · have h2 : ¬ (y₂ = y₁ + 1 ∧ jLow - iLow = τ - M) := fun h ↦ by omega
    have hL : (jLow + y₂ * M) - (iLow + y₁ * M) = τ := hiff.mpr (Or.inl h1)
    rw [ite_eq_left hL, ite_eq_left h1, ite_eq_right h2, add_zero]
  · by_cases h2 : y₂ = y₁ + 1 ∧ jLow - iLow = τ - M
    · have hL : (jLow + y₂ * M) - (iLow + y₁ * M) = τ := hiff.mpr (Or.inr h2)
      rw [ite_eq_left hL, ite_eq_right h1, ite_eq_left h2, zero_add]
    · have hL : (jLow + y₂ * M) - (iLow + y₁ * M) ≠ τ := fun h ↦ by
        rcases hiff.mp h with h' | h'
        · exact h1 h'
        · exact h2 h'
      rw [ite_eq_right hL, ite_eq_right h1, ite_eq_right h2, add_zero]

private lemma ebfZCCSFamily_pos_shift (q : ℕ) (hq : 2 ≤ q) (m : ℕ) (v : ℕ) (hv : v < m)
    (α β : ZMod q) (hα : IsUnit α) (π : Equiv.Perm (Fin (m - v)))
    (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q)
    (r t : Fin (q ^ (v + 1))) {τ : ℤ} (hτ0 : 0 < τ) (hτM : τ < ((q ^ (m - v) : ℕ) : ℤ)) :
    setCrossCorr q (by omega)
      (ebfZCCSFamily q m v (by omega) hv α β π c c₀ r)
      (ebfZCCSFamily q m v (by omega) hv α β π c c₀ t) τ = 0 := by
  have hqPos : 0 < q := by omega
  have hmSub : 1 ≤ m - v := by omega
  let A := ebfZCCSFamily q m v hqPos hv α β π c c₀ r
  let B := ebfZCCSFamily q m v hqPos hv α β π c c₀ t
  let e := zccsSplitEquiv q m v hqPos hv
  let slice := fun (p : Fin (q ^ (v + 1))) (y : Fin (q ^ v)) ↦
    ebfCSSSet q hqPos (m - v) hmSub α π
      (blockCoeff q m v hqPos hv β π c p) (blockConst q m v hqPos hv β c c₀ p y)
  have hslice_corr : ∀ (y₁ y₂ : Fin (q ^ v)) (σ : ℤ),
      setCrossCorr q hqPos (slice r y₁) (slice t y₂) σ =
        ∑ n : Fin q, ∑ iLow : Fin (q ^ (m - v)), ∑ jLow : Fin (q ^ (m - v)),
          if (jLow.val : ℤ) - (iLow.val : ℤ) = σ then
            InformationTheory.rootOfUnity q hqPos (slice r y₁ n iLow - slice t y₂ n jLow)
          else 0 := by
    intro y₁ y₂ σ
    rw [setCrossCorr_eq_sum_rows]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [seqCrossCorr_eq_sum_pairs, Finset.sum_filter, Fintype.sum_prod_type]
  have hsame_zero : ∀ y : Fin (q ^ v),
      setCrossCorr q hqPos (slice r y) (slice t y) τ = 0 := by
    intro y
    exact ebfCSSPair_crossCorr_eq_zero q hqPos (m - v) hmSub α hα π
      (blockCoeff q m v hqPos hv β π c r) (blockCoeff q m v hqPos hv β π c t)
      (blockConst q m v hqPos hv β c c₀ r y) (blockConst q m v hqPos hv β c c₀ t y)
      (blockCoeff_eq_of_ne q m v hqPos hv β π c r t) hτ0
  have hadj_zero : ∀ y₁ y₂ : Fin (q ^ v),
      setCrossCorr q hqPos (slice r y₁) (slice t y₂) (τ - ((q ^ (m - v) : ℕ) : ℤ)) = 0 := by
    intro y₁ y₂
    have hneg : τ - ((q ^ (m - v) : ℕ) : ℤ) = -(((q ^ (m - v) : ℕ) : ℤ) - τ) := by ring
    rw [hneg, setCrossCorr_neg]
    have hpos' : 0 < ((q ^ (m - v) : ℕ) : ℤ) - τ := by omega
    have hzero := ebfCSSPair_crossCorr_eq_zero q hqPos (m - v) hmSub α hα π
      (blockCoeff q m v hqPos hv β π c t) (blockCoeff q m v hqPos hv β π c r)
      (blockConst q m v hqPos hv β c c₀ t y₂) (blockConst q m v hqPos hv β c c₀ r y₁)
      (blockCoeff_eq_of_ne q m v hqPos hv β π c t r) hpos'
    rw [hzero, star_zero]
  have hrow : ∀ n : Fin q,
      seqCrossCorr q hqPos (A n) (B n) τ =
        (∑ y : Fin (q ^ v), ∑ iLow : Fin (q ^ (m - v)), ∑ jLow : Fin (q ^ (m - v)),
          if (jLow.val : ℤ) - (iLow.val : ℤ) = τ then
            InformationTheory.rootOfUnity q hqPos (slice r y n iLow - slice t y n jLow)
          else 0) +
        (∑ y₁ : Fin (q ^ v), ∑ y₂ : Fin (q ^ v),
          ∑ iLow : Fin (q ^ (m - v)), ∑ jLow : Fin (q ^ (m - v)),
          if (y₂.val : ℤ) = (y₁.val : ℤ) + 1 ∧
              (jLow.val : ℤ) - (iLow.val : ℤ) = τ - ((q ^ (m - v) : ℕ) : ℤ) then
            InformationTheory.rootOfUnity q hqPos (slice r y₁ n iLow - slice t y₂ n jLow)
          else 0) := by
    intro n
    rw [seqCrossCorr_eq_sum_pairs, Finset.sum_filter]
    refine (Fintype.sum_equiv (Equiv.prodCongr e e) _
      (fun p : (Fin (q ^ (m - v)) × Fin (q ^ v)) × (Fin (q ^ (m - v)) × Fin (q ^ v)) ↦
        if ((e.symm p.2).val : ℤ) - ((e.symm p.1).val : ℤ) = τ then
          InformationTheory.rootOfUnity q hqPos (A n (e.symm p.1) - B n (e.symm p.2))
        else 0)
      (fun ⟨i, j⟩ ↦ by
        change (if (j.val : ℤ) - (i.val : ℤ) = τ then
            InformationTheory.rootOfUnity q hqPos (A n i - B n j) else 0) =
          if ((e.symm (e j)).val : ℤ) - ((e.symm (e i)).val : ℤ) = τ then
            InformationTheory.rootOfUnity q hqPos (A n (e.symm (e i)) - B n (e.symm (e j)))
          else 0
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])).trans ?_
    have hsplit_term :
        ∀ p : (Fin (q ^ (m - v)) × Fin (q ^ v)) × (Fin (q ^ (m - v)) × Fin (q ^ v)),
        (if ((e.symm p.2).val : ℤ) - ((e.symm p.1).val : ℤ) = τ then
          InformationTheory.rootOfUnity q hqPos (A n (e.symm p.1) - B n (e.symm p.2))
        else 0) =
        (if p.2.2 = p.1.2 ∧ (p.2.1.val : ℤ) - (p.1.1.val : ℤ) = τ then
          InformationTheory.rootOfUnity q hqPos
            (slice r p.1.2 n p.1.1 - slice t p.2.2 n p.2.1)
        else 0) +
        (if (p.2.2.val : ℤ) = (p.1.2.val : ℤ) + 1 ∧
            (p.2.1.val : ℤ) - (p.1.1.val : ℤ) = τ - ((q ^ (m - v) : ℕ) : ℤ) then
          InformationTheory.rootOfUnity q hqPos
            (slice r p.1.2 n p.1.1 - slice t p.2.2 n p.2.1)
        else 0) := by
      rintro ⟨⟨iLow, y₁⟩, ⟨jLow, y₂⟩⟩
      dsimp only [A, B, e, slice]
      rw [zccsSplitEquiv_symm_val, zccsSplitEquiv_symm_val,
        ebfZCCSFamily_zccsSplit q hq m v hv α β π c c₀ r y₁ n iLow,
        ebfZCCSFamily_zccsSplit q hq m v hv α β π c c₀ t y₂ n jLow]
      push_cast
      have hite := ite_split_sub_eq (y₁ := (y₁.val : ℤ)) (y₂ := (y₂.val : ℤ))
        (Int.natCast_nonneg iLow.val) (Int.ofNat_lt.mpr iLow.isLt)
        (Int.natCast_nonneg jLow.val) (Int.ofNat_lt.mpr jLow.isLt) hτ0 hτM
        (InformationTheory.rootOfUnity q hqPos
          (ebfCSSSet q hqPos (m - v) hmSub α π (blockCoeff q m v hqPos hv β π c r)
            (blockConst q m v hqPos hv β c c₀ r y₁) n iLow -
           ebfCSSSet q hqPos (m - v) hmSub α π (blockCoeff q m v hqPos hv β π c t)
            (blockConst q m v hqPos hv β c c₀ t y₂) n jLow))
      have hyEq : ((y₂.val : ℤ) = (y₁.val : ℤ)) ↔ y₂ = y₁ := by
        rw [Fin.ext_iff]
        omega
      simp only [hyEq] at hite
      exact hite
    rw [Finset.sum_congr rfl (fun p _ ↦ hsplit_term p), Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y₁ _ ↦
        Finset.sum_congr rfl fun iLow _ ↦ Finset.sum_congr rfl fun jLow _ ↦ ?_)
      by_cases hτEq : (jLow.val : ℤ) - (iLow.val : ℤ) = τ
      · simp only [hτEq, and_true, ↓reduceIte, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ y₁)]
      · have hnot : ∀ y₂ : Fin (q ^ v), ¬ (y₂ = y₁ ∧ (jLow.val : ℤ) - (iLow.val : ℤ) = τ) :=
          fun _ h ↦ hτEq h.2
        simp only [ite_eq_right hτEq, ite_eq_right (hnot _), Finset.sum_const_zero]
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y₁ _ ↦ ?_)
      have hswap1 : ∀ iLow : Fin (q ^ (m - v)),
          (∑ jLow : Fin (q ^ (m - v)), ∑ y₂ : Fin (q ^ v),
            if (y₂.val : ℤ) = (y₁.val : ℤ) + 1 ∧
                (jLow.val : ℤ) - (iLow.val : ℤ) = τ - ((q ^ (m - v) : ℕ) : ℤ) then
              InformationTheory.rootOfUnity q hqPos (slice r y₁ n iLow - slice t y₂ n jLow)
            else 0) =
          ∑ y₂ : Fin (q ^ v), ∑ jLow : Fin (q ^ (m - v)),
            if (y₂.val : ℤ) = (y₁.val : ℤ) + 1 ∧
                (jLow.val : ℤ) - (iLow.val : ℤ) = τ - ((q ^ (m - v) : ℕ) : ℤ) then
              InformationTheory.rootOfUnity q hqPos (slice r y₁ n iLow - slice t y₂ n jLow)
            else 0 := fun _ ↦ Finset.sum_comm
      simp_rw [hswap1]
      exact Finset.sum_comm
  rw [setCrossCorr_eq_sum_rows, Finset.sum_congr rfl (fun n _ ↦ hrow n), Finset.sum_add_distrib]
  have hpart1 :
      (∑ n : Fin q, ∑ y : Fin (q ^ v), ∑ iLow : Fin (q ^ (m - v)), ∑ jLow : Fin (q ^ (m - v)),
        if (jLow.val : ℤ) - (iLow.val : ℤ) = τ then
          InformationTheory.rootOfUnity q hqPos (slice r y n iLow - slice t y n jLow)
        else 0) = 0 := by
    refine Finset.sum_comm.trans (Finset.sum_eq_zero fun y _ ↦ ?_)
    rw [← hslice_corr y y τ]
    exact hsame_zero y
  have hpart2 :
      (∑ n : Fin q, ∑ y₁ : Fin (q ^ v), ∑ y₂ : Fin (q ^ v),
        ∑ iLow : Fin (q ^ (m - v)), ∑ jLow : Fin (q ^ (m - v)),
        if (y₂.val : ℤ) = (y₁.val : ℤ) + 1 ∧
            (jLow.val : ℤ) - (iLow.val : ℤ) = τ - ((q ^ (m - v) : ℕ) : ℤ) then
          InformationTheory.rootOfUnity q hqPos (slice r y₁ n iLow - slice t y₂ n jLow)
        else 0) = 0 := by
    refine Finset.sum_comm.trans (Finset.sum_eq_zero fun y₁ _ ↦ ?_)
    refine Finset.sum_comm.trans (Finset.sum_eq_zero fun y₂ _ ↦ ?_)
    by_cases hy : (y₂.val : ℤ) = (y₁.val : ℤ) + 1
    · simp only [hy, true_and]
      rw [← hslice_corr y₁ y₂ (τ - ((q ^ (m - v) : ℕ) : ℤ))]
      exact hadj_zero y₁ y₂
    · have hzero : ∀ (n : Fin q) (iLow jLow : Fin (q ^ (m - v))),
          (if (y₂.val : ℤ) = (y₁.val : ℤ) + 1 ∧
              (jLow.val : ℤ) - (iLow.val : ℤ) = τ - ((q ^ (m - v) : ℕ) : ℤ) then
            InformationTheory.rootOfUnity q hqPos (slice r y₁ n iLow - slice t y₂ n jLow)
          else 0) = 0 := fun _ _ _ ↦ ite_eq_right (fun h ↦ hy h.1)
      simp only [hzero, Finset.sum_const_zero]
  rw [hpart1, hpart2, add_zero]

/-- Extended Boolean function Z-complementary code set construction: for $q \ge 2$, $m \ge 2$,
$0 \le v < m$, unit couplings $\alpha, \beta \in \mathbb{Z}_q^\times$, permutation
$\pi \in S_{m-v}$, and arbitrary univariate polynomial coefficients $c_{l,k}, c_0 \in
\mathbb{Z}_q$, `ebfZCCSFamily` is a $(q^{v+1}, q, q^m, q^{m-v})$-ZCCS. -/
theorem ebfZCCSFamily_isZCCS (q : ℕ) (hq : 2 ≤ q) (m : ℕ) (hm : 2 ≤ m)
    (v : ℕ) (hv : v < m) (α β : ZMod q) (hα : IsUnit α) (hβ : IsUnit β)
    (π : Equiv.Perm (Fin (m - v))) (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q) :
    IsZCCS q (by omega) (q ^ (v + 1)) q (q ^ m) (q ^ (m - v))
      (ebfZCCSFamily q m v (by omega) hv α β π c c₀) := by
  have hqPos : 0 < q := by omega
  have hmPos : 0 < m := by omega
  have hZ : 1 ≤ q ^ (m - v) := Nat.one_le_pow (m - v) q hqPos
  rw [isZCCS_iff_unified q hqPos (q ^ (v + 1)) q (q ^ m) (q ^ (m - v)) hZ]
  intro r t τ hτ
  by_cases hτ0 : τ = 0
  · subst hτ0
    by_cases hrt : r = t
    · subst hrt
      simp only [and_self, ↓reduceIte]
      rw [← setAutoCorr_apply, setAutoCorr_zero]
    · have hne : ¬ (r = t ∧ (0 : ℤ) = 0) := fun h ↦ hrt h.1
      rw [ite_eq_right hne]
      exact ebfZCCSFamily_zero_lag_of_ne q hq m v hv α β hβ π c c₀ hrt
  · have hne : ¬ (r = t ∧ τ = 0) := fun h ↦ hτ0 h.2
    rw [ite_eq_right hne]
    rcases lt_trichotomy τ 0 with hneg | rfl | hpos
    · have hpos' : 0 < -τ := by omega
      have hlt' : -τ < ((q ^ (m - v) : ℕ) : ℤ) := by
        have habs : |τ| = -τ := abs_of_neg hneg
        omega
      rw [← neg_neg τ, setCrossCorr_neg]
      rw [ebfZCCSFamily_pos_shift q hq m v hv α β hα π c c₀ t r hpos' hlt', star_zero]
    · exact (hτ0 rfl).elim
    · have hlt : τ < ((q ^ (m - v) : ℕ) : ℤ) := by
        have habs : |τ| = τ := abs_of_pos hpos
        omega
      exact ebfZCCSFamily_pos_shift q hq m v hv α β hα π c c₀ r t hpos hlt

end EBFZCCSConstruction

/-! ### Optimality and Complete Complementary Code Reduction -/

section Remarks

/-- Family-size optimality of `ebfZCCSFamily`: for $q > 0$ and $v < m$, the family size
$q^{v+1}$ achieves $q \cdot (q^m / q^{m-v})$. -/
theorem ebfZCCSFamily_optimal (q m v : ℕ) (hq : 0 < q) (hv : v < m) :
    q ^ (v + 1) = q * (q ^ m / q ^ (m - v)) := by
  have hpow : q ^ m = q ^ (m - v) * q ^ v := by
    conv_lhs => rw [show m = (m - v) + v by omega]
    rw [pow_add]
  rw [hpow, Nat.mul_div_cancel_left (q ^ v) (pow_pos hq (m - v)), ← pow_succ']

/-- Reduction of `ebfZCCSFamily` at $v = 0$ to a $(q, q^m)$-complete complementary code. -/
theorem ebfZCCSFamily_ccc_of_v_zero (q : ℕ) (hq : 2 ≤ q) (m : ℕ) (hm : 2 ≤ m)
    (α β : ZMod q) (hα : IsUnit α) (hβ : IsUnit β)
    (π : Equiv.Perm (Fin (m - 0))) (c : ℕ → Fin m → ZMod q) (c₀ : ZMod q) :
    IsCCC q (by omega) q (q ^ m)
      (fun p : Fin q ↦
        ebfZCCSFamily q m 0 (by omega) (by omega) α β π c c₀ (Fin.cast (pow_one q).symm p)) := by
  have hqPos : 0 < q := by omega
  have hZ : 1 ≤ q ^ (m - 0) := Nat.one_le_pow (m - 0) q hqPos
  have hZCCS := (isZCCS_iff_unified q hqPos (q ^ (0 + 1)) q (q ^ m) (q ^ (m - 0)) hZ _).mp
    (ebfZCCSFamily_isZCCS q hq m hm 0 (by omega) α β hα hβ π c c₀)
  rw [isCCC_def, isMOCSS_def, isZCCS_iff_unified q hqPos q q (q ^ m) (q ^ m)
    (Nat.one_le_pow m q hqPos)]
  intro r t τ hτ
  have hτ' : |τ| ≤ ((q ^ (m - 0) : ℕ) : ℤ) - 1 := by simpa using hτ
  have hres := hZCCS (Fin.cast (pow_one q).symm r) (Fin.cast (pow_one q).symm t) τ hτ'
  have hcast : (Fin.cast (pow_one q).symm r = Fin.cast (pow_one q).symm t) ↔ r = t :=
    Fin.cast_inj (pow_one q).symm
  simpa only [hcast] using hres

end Remarks

/-! ### Explicit Ternary $(9, 3, 27, 9)$-ZCCS Example -/

section ExampleThree

/-- Polynomial coefficient table $c_{l, k} \in \mathbb{Z}_3$ for $q = 3, m = 3$ with
$(c_{1,0}, c_{1,1}, c_{1,2}) = (1, 2, 1)$ and $(c_{2,0}, c_{2,1}, c_{2,2}) = (0, 1, 2)$. -/
def example3Coeff : ℕ → Fin 3 → ZMod 3
  | 1, ⟨0, _⟩ => 1
  | 1, ⟨1, _⟩ => 2
  | 1, ⟨2, _⟩ => 1
  | 2, ⟨0, _⟩ => 0
  | 2, ⟨1, _⟩ => 1
  | 2, ⟨2, _⟩ => 2
  | _, _ => 0

/-- Definitional formula for `example3Coeff`. -/
theorem example3Coeff_def :
    example3Coeff = fun l k ↦ match l, k with
      | 1, ⟨0, _⟩ => (1 : ZMod 3)
      | 1, ⟨1, _⟩ => 2
      | 1, ⟨2, _⟩ => 1
      | 2, ⟨0, _⟩ => 0
      | 2, ⟨1, _⟩ => 1
      | 2, ⟨2, _⟩ => 2
      | _, _ => 0 := rfl

/-- Ternary $(9, 3, 27, 9)$-ZCCS family constructed with parameters $q = 3, m = 3, v = 1,
\pi = \mathrm{id}, \alpha = 2, \beta = 1, c_0 = 0$, and `example3Coeff`. -/
def example3ZCCS : Fin 9 → Matrix (Fin 3) (Fin 27) (ZMod 3) :=
  ebfZCCSFamily 3 3 1 (by omega) (by omega) 2 1 (Equiv.refl (Fin 2)) example3Coeff 0

/-- Definitional formula for `example3ZCCS`. -/
theorem example3ZCCS_def :
    example3ZCCS =
      ebfZCCSFamily 3 3 1 (by omega) (by omega) 2 1 (Equiv.refl (Fin 2)) example3Coeff 0 :=
  rfl

/-- Verification that `example3ZCCS` is a ternary $(9, 3, 27, 9)$-ZCCS. -/
theorem example3ZCCS_isZCCS : IsZCCS 3 (by omega) 9 3 27 9 example3ZCCS := by
  rw [example3ZCCS_def]
  exact ebfZCCSFamily_isZCCS 3 (by omega) 3 (by omega) 1 (by omega)
    2 1 (by decide) (by decide) (Equiv.refl (Fin 2)) example3Coeff 0

/-- Explicit family of $9$ ternary $3 \times 27$ matrices printed in the ternary
$(9, 3, 27, 9)$-ZCCS example. -/
def table1Matrices : Fin 9 → Matrix (Fin 3) (Fin 27) (ZMod 3) :=
  ![
    Matrix.of ![
      ![0, 1, 2, 0, 0, 0, 2, 1, 0, 0, 1, 2, 0, 0, 0, 2, 1, 0, 1, 2, 0, 1, 1, 1, 0, 2, 1],
      ![0, 2, 1, 0, 1, 2, 2, 2, 2, 0, 2, 1, 0, 1, 2, 2, 2, 2, 1, 0, 2, 1, 2, 0, 0, 0, 0],
      ![0, 0, 0, 0, 2, 1, 2, 0, 1, 0, 0, 0, 0, 2, 1, 2, 0, 1, 1, 1, 1, 1, 0, 2, 0, 1, 2]
    ],
    Matrix.of ![
      ![0, 1, 2, 1, 1, 1, 1, 0, 2, 0, 1, 2, 1, 1, 1, 1, 0, 2, 1, 2, 0, 2, 2, 2, 2, 1, 0],
      ![0, 2, 1, 1, 2, 0, 1, 1, 1, 0, 2, 1, 1, 2, 0, 1, 1, 1, 1, 0, 2, 2, 0, 1, 2, 2, 2],
      ![0, 0, 0, 1, 0, 2, 1, 2, 0, 0, 0, 0, 1, 0, 2, 1, 2, 0, 1, 1, 1, 2, 1, 0, 2, 0, 1]
    ],
    Matrix.of ![
      ![0, 1, 2, 2, 2, 2, 0, 2, 1, 0, 1, 2, 2, 2, 2, 0, 2, 1, 1, 2, 0, 0, 0, 0, 1, 0, 2],
      ![0, 2, 1, 2, 0, 1, 0, 0, 0, 0, 2, 1, 2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 2, 1, 1, 1],
      ![0, 0, 0, 2, 1, 0, 0, 1, 2, 0, 0, 0, 2, 1, 0, 0, 1, 2, 1, 1, 1, 0, 2, 1, 1, 2, 0]
    ],
    Matrix.of ![
      ![0, 1, 2, 0, 0, 0, 2, 1, 0, 1, 2, 0, 1, 1, 1, 0, 2, 1, 0, 1, 2, 0, 0, 0, 2, 1, 0],
      ![0, 2, 1, 0, 1, 2, 2, 2, 2, 1, 0, 2, 1, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1, 2, 2, 2, 2],
      ![0, 0, 0, 0, 2, 1, 2, 0, 1, 1, 1, 1, 1, 0, 2, 0, 1, 2, 0, 0, 0, 0, 2, 1, 2, 0, 1]
    ],
    Matrix.of ![
      ![0, 1, 2, 1, 1, 1, 1, 0, 2, 1, 2, 0, 2, 2, 2, 2, 1, 0, 0, 1, 2, 1, 1, 1, 1, 0, 2],
      ![0, 2, 1, 1, 2, 0, 1, 1, 1, 1, 0, 2, 2, 0, 1, 2, 2, 2, 0, 2, 1, 1, 2, 0, 1, 1, 1],
      ![0, 0, 0, 1, 0, 2, 1, 2, 0, 1, 1, 1, 2, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 2, 1, 2, 0]
    ],
    Matrix.of ![
      ![0, 1, 2, 2, 2, 2, 0, 2, 1, 1, 2, 0, 0, 0, 0, 1, 0, 2, 0, 1, 2, 2, 2, 2, 0, 2, 1],
      ![0, 2, 1, 2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 2, 1, 1, 1, 0, 2, 1, 2, 0, 1, 0, 0, 0],
      ![0, 0, 0, 2, 1, 0, 0, 1, 2, 1, 1, 1, 0, 2, 1, 1, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 2]
    ],
    Matrix.of ![
      ![0, 1, 2, 0, 0, 0, 2, 1, 0, 2, 0, 1, 2, 2, 2, 1, 0, 2, 2, 0, 1, 2, 2, 2, 1, 0, 2],
      ![0, 2, 1, 0, 1, 2, 2, 2, 2, 2, 1, 0, 2, 0, 1, 1, 1, 1, 2, 1, 0, 2, 0, 1, 1, 1, 1],
      ![0, 0, 0, 0, 2, 1, 2, 0, 1, 2, 2, 2, 2, 1, 0, 1, 2, 0, 2, 2, 2, 2, 1, 0, 1, 2, 0]
    ],
    Matrix.of ![
      ![0, 1, 2, 1, 1, 1, 1, 0, 2, 2, 0, 1, 0, 0, 0, 0, 2, 1, 2, 0, 1, 0, 0, 0, 0, 2, 1],
      ![0, 2, 1, 1, 2, 0, 1, 1, 1, 2, 1, 0, 0, 1, 2, 0, 0, 0, 2, 1, 0, 0, 1, 2, 0, 0, 0],
      ![0, 0, 0, 1, 0, 2, 1, 2, 0, 2, 2, 2, 0, 2, 1, 0, 1, 2, 2, 2, 2, 0, 2, 1, 0, 1, 2]
    ],
    Matrix.of ![
      ![0, 1, 2, 2, 2, 2, 0, 2, 1, 2, 0, 1, 1, 1, 1, 2, 1, 0, 2, 0, 1, 1, 1, 1, 2, 1, 0],
      ![0, 2, 1, 2, 0, 1, 0, 0, 0, 2, 1, 0, 1, 2, 0, 2, 2, 2, 2, 1, 0, 1, 2, 0, 2, 2, 2],
      ![0, 0, 0, 2, 1, 0, 0, 1, 2, 2, 2, 2, 1, 0, 2, 2, 0, 1, 2, 2, 2, 1, 0, 2, 2, 0, 1]
    ]
  ]

/-- Definitional formula for `table1Matrices`. -/
theorem table1Matrices_def :
    table1Matrices =
      ![
        Matrix.of ![
          ![0, 1, 2, 0, 0, 0, 2, 1, 0, 0, 1, 2, 0, 0, 0, 2, 1, 0, 1, 2, 0, 1, 1, 1, 0, 2, 1],
          ![0, 2, 1, 0, 1, 2, 2, 2, 2, 0, 2, 1, 0, 1, 2, 2, 2, 2, 1, 0, 2, 1, 2, 0, 0, 0, 0],
          ![0, 0, 0, 0, 2, 1, 2, 0, 1, 0, 0, 0, 0, 2, 1, 2, 0, 1, 1, 1, 1, 1, 0, 2, 0, 1, 2]
        ],
        Matrix.of ![
          ![0, 1, 2, 1, 1, 1, 1, 0, 2, 0, 1, 2, 1, 1, 1, 1, 0, 2, 1, 2, 0, 2, 2, 2, 2, 1, 0],
          ![0, 2, 1, 1, 2, 0, 1, 1, 1, 0, 2, 1, 1, 2, 0, 1, 1, 1, 1, 0, 2, 2, 0, 1, 2, 2, 2],
          ![0, 0, 0, 1, 0, 2, 1, 2, 0, 0, 0, 0, 1, 0, 2, 1, 2, 0, 1, 1, 1, 2, 1, 0, 2, 0, 1]
        ],
        Matrix.of ![
          ![0, 1, 2, 2, 2, 2, 0, 2, 1, 0, 1, 2, 2, 2, 2, 0, 2, 1, 1, 2, 0, 0, 0, 0, 1, 0, 2],
          ![0, 2, 1, 2, 0, 1, 0, 0, 0, 0, 2, 1, 2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 2, 1, 1, 1],
          ![0, 0, 0, 2, 1, 0, 0, 1, 2, 0, 0, 0, 2, 1, 0, 0, 1, 2, 1, 1, 1, 0, 2, 1, 1, 2, 0]
        ],
        Matrix.of ![
          ![0, 1, 2, 0, 0, 0, 2, 1, 0, 1, 2, 0, 1, 1, 1, 0, 2, 1, 0, 1, 2, 0, 0, 0, 2, 1, 0],
          ![0, 2, 1, 0, 1, 2, 2, 2, 2, 1, 0, 2, 1, 2, 0, 0, 0, 0, 0, 2, 1, 0, 1, 2, 2, 2, 2],
          ![0, 0, 0, 0, 2, 1, 2, 0, 1, 1, 1, 1, 1, 0, 2, 0, 1, 2, 0, 0, 0, 0, 2, 1, 2, 0, 1]
        ],
        Matrix.of ![
          ![0, 1, 2, 1, 1, 1, 1, 0, 2, 1, 2, 0, 2, 2, 2, 2, 1, 0, 0, 1, 2, 1, 1, 1, 1, 0, 2],
          ![0, 2, 1, 1, 2, 0, 1, 1, 1, 1, 0, 2, 2, 0, 1, 2, 2, 2, 0, 2, 1, 1, 2, 0, 1, 1, 1],
          ![0, 0, 0, 1, 0, 2, 1, 2, 0, 1, 1, 1, 2, 1, 0, 2, 0, 1, 0, 0, 0, 1, 0, 2, 1, 2, 0]
        ],
        Matrix.of ![
          ![0, 1, 2, 2, 2, 2, 0, 2, 1, 1, 2, 0, 0, 0, 0, 1, 0, 2, 0, 1, 2, 2, 2, 2, 0, 2, 1],
          ![0, 2, 1, 2, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 2, 1, 1, 1, 0, 2, 1, 2, 0, 1, 0, 0, 0],
          ![0, 0, 0, 2, 1, 0, 0, 1, 2, 1, 1, 1, 0, 2, 1, 1, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 2]
        ],
        Matrix.of ![
          ![0, 1, 2, 0, 0, 0, 2, 1, 0, 2, 0, 1, 2, 2, 2, 1, 0, 2, 2, 0, 1, 2, 2, 2, 1, 0, 2],
          ![0, 2, 1, 0, 1, 2, 2, 2, 2, 2, 1, 0, 2, 0, 1, 1, 1, 1, 2, 1, 0, 2, 0, 1, 1, 1, 1],
          ![0, 0, 0, 0, 2, 1, 2, 0, 1, 2, 2, 2, 2, 1, 0, 1, 2, 0, 2, 2, 2, 2, 1, 0, 1, 2, 0]
        ],
        Matrix.of ![
          ![0, 1, 2, 1, 1, 1, 1, 0, 2, 2, 0, 1, 0, 0, 0, 0, 2, 1, 2, 0, 1, 0, 0, 0, 0, 2, 1],
          ![0, 2, 1, 1, 2, 0, 1, 1, 1, 2, 1, 0, 0, 1, 2, 0, 0, 0, 2, 1, 0, 0, 1, 2, 0, 0, 0],
          ![0, 0, 0, 1, 0, 2, 1, 2, 0, 2, 2, 2, 0, 2, 1, 0, 1, 2, 2, 2, 2, 0, 2, 1, 0, 1, 2]
        ],
        Matrix.of ![
          ![0, 1, 2, 2, 2, 2, 0, 2, 1, 2, 0, 1, 1, 1, 1, 2, 1, 0, 2, 0, 1, 1, 1, 1, 2, 1, 0],
          ![0, 2, 1, 2, 0, 1, 0, 0, 0, 2, 1, 0, 1, 2, 0, 2, 2, 2, 2, 1, 0, 1, 2, 0, 2, 2, 2],
          ![0, 0, 0, 2, 1, 0, 0, 1, 2, 2, 2, 2, 1, 0, 2, 2, 0, 1, 2, 2, 2, 1, 0, 2, 2, 0, 1]
        ]
      ] := rfl

private def example3Nat (p n i : ℕ) : ℕ :=
  let x₀ := i % 3
  let x₁ := (i / 3) % 3
  let x₂ := (i / 9) % 3
  let p₀ := p % 3
  let p₁ := (p / 3) % 3
  (2 * (x₀ * x₁) + (x₀ + 2 * x₁ + x₂ + x₁ * x₁ + 2 * (x₂ * x₂)) +
    n * x₀ + (p₀ * x₁ + p₁ * x₂)) % 3

private lemma example3ZCCS_eval (p : Fin 9) (n : Fin 3) (i : Fin 27) :
    example3ZCCS p n i = (example3Nat p.val n.val i.val : ZMod 3) := by
  rw [example3ZCCS_def, ebfZCCSFamily_apply, ebfSeq_apply, ebfZCCSFunc_apply]
  dsimp only [example3Nat]
  have hico : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hico, Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Fin.sum_univ_one, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_one]
  have hp0 : (3 : ℕ) ^ 0 = 1 := rfl
  have hp1 : (3 : ℕ) ^ 1 = 3 := rfl
  have hp2 : (3 : ℕ) ^ 2 = 9 := rfl
  have hc10 : example3Coeff 1 0 = 1 := rfl
  have hc11 : example3Coeff 1 1 = 2 := rfl
  have hc12 : example3Coeff 1 2 = 1 := rfl
  have hc20 : example3Coeff 2 0 = 0 := rfl
  have hc21 : example3Coeff 2 1 = 1 := rfl
  have hc22 : example3Coeff 2 2 = 2 := rfl
  simp only [Equiv.refl_apply, littleEndianDigit_val, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.val_succ, hp0, hp1, hp2, Nat.div_one, hc10, hc11, hc12, hc20, hc21, hc22,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_mod]
  ring_nf

private lemma example3ZCCS_check (p : Fin 9) (n : Fin 3) (i : Fin 27) :
    example3Nat p.val n.val i.val = (table1Matrices p n i).val := by
  fin_cases p <;> fin_cases n <;> revert i <;> decide

/-- Exact equality between the EBF ZCCS construction `example3ZCCS` and the explicit matrix
family `table1Matrices`. -/
theorem example3ZCCS_eq_table1 : example3ZCCS = table1Matrices := by
  ext p n i
  rw [example3ZCCS_eval, example3ZCCS_check p n i, ZMod.natCast_zmod_val]

/-- Verification that `table1Matrices` is a ternary $(9, 3, 27, 9)$-ZCCS. -/
theorem table1Matrices_isZCCS : IsZCCS 3 (by omega) 9 3 27 9 table1Matrices := by
  rw [← example3ZCCS_eq_table1]
  exact example3ZCCS_isZCCS

end ExampleThree

end Papers.arxiv_2105_10147
