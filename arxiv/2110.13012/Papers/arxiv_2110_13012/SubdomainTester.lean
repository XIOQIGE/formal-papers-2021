module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiruk Lahiri, Ilan Newman, Nithin Varma,
   "Parameterized Convexity Testing", arXiv:2110.13012, https://arxiv.org/abs/2110.13012.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2110_13012.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Convexity Tester over Subdomains (Appendix A and Theorem 4.1)

This module formalizes Appendix A (Definition A.1, Lemma A.2, Lemma A.3) and Section 4's
subdomain basic tester (Algorithm 4 and Theorem 4.1 / `thm:belovs-pseudo-er-POT`) of
Abhiruk Lahiri, Ilan Newman, and Nithin Varma, *Parameterized Convexity Testing*
(`arXiv:2110.13012`), adapting the Belovs–Blais–Bommireddi subdomain convexity test.

## Main definitions

* `nextIn`, `hubOpt`, `hubIn`, `testSetTuple`, `testSet`, `IsTestSet`: Definition A.1
  (`def:test-sets`, `main.tex:654-660`).
* `isTuple4Convex`: convexity test on a queried 4-tuple of `(index, value)` pairs.
* `subdomainBasicMaxScale`, `subdomainBasicQueries`, `subdomainBasicTester`: nonadaptive
  1-sided error basic `ε`-tester over any nonempty subdomain `B ⊆ Fin n`.
* `subdomainSingleIter`: a single randomized 4-query iteration of Algorithm 4
  (`alg:pseudo-er-POT-convexity`, `main.tex:507-523`).

## Main results

* `lemma_test_triplet_common_hub`: Lemma A.2 (`lem:test-triplet-common-hub`, `main.tex:662-673`).
* `lemma_conv_violation`: Lemma A.3 (`lem:conv-violation`, `main.tex:674-693`).
* `exists_violating_roots`: greedy construction of `|C| ≥ ε |B|` violating roots
  (`main.tex:700-708`).
* `isBasicTesterOn_subdomainBasicTester`: `subdomainBasicTester B ε` is a nonadaptive basic
  `ε`-tester on `B` for all `ε ∈ (0, 1)`.
* `thm_belovs_pseudo_er_POT`: Theorem 4.1 (`thm:belovs-pseudo-er-POT`, `main.tex:483-486`).
* `subdomainSingleIter_reject_far`: single-iteration rejection probability `≥ ε / (2 (K + 1))` for
  Algorithm 4 (`main.tex:709`).
-/

public section

namespace Papers.arxiv_2110_13012

open Finset Cslib

/-! ### Subdomain Order Helpers and Definition A.1 (`def:test-sets`) -/

/-- The successor of `a` in `B` (having `pointOrder B a' = pointOrder B a + 1`), or `a` itself
when `a` has maximum order in `B` (`main.tex:514, 516`). -/
def nextIn {n : ℕ} (B : Finset (Fin n)) (a : Fin n) : Fin n :=
  if h : pointOrder B a < B.card then
    B.orderEmbOfFin rfl ⟨pointOrder B a, h⟩
  else
    a

/-- Every point `a ∈ B` equals `B.orderEmbOfFin rfl ⟨pointOrder B a - 1, _⟩`. -/
theorem orderEmbOfFin_pointOrder_sub_one {n : ℕ} {B : Finset (Fin n)} {a : Fin n} (ha : a ∈ B) :
    B.orderEmbOfFin rfl ⟨pointOrder B a - 1, by
      have h1 := one_le_pointOrder ha
      have h2 := pointOrder_le_card (B := B) (x := a)
      omega⟩ = a := by
  have h1 := one_le_pointOrder ha
  have h2 := pointOrder_le_card (B := B) (x := a)
  have hmem : a ∈ Set.range (B.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact ha
  obtain ⟨idx, hidx⟩ := hmem
  have hord := pointOrder_orderEmbOfFin B idx
  rw [hidx] at hord
  have heq : (⟨pointOrder B a - 1, by omega⟩ : Fin B.card) = idx := Fin.ext (by dsimp; omega)
  rw [heq, hidx]

/-- `nextIn B a` stays inside `B` whenever `a ∈ B`. -/
theorem nextIn_mem {n : ℕ} {B : Finset (Fin n)} {a : Fin n} (ha : a ∈ B) :
    nextIn B a ∈ B := by
  unfold nextIn
  split_ifs with h
  · exact Finset.orderEmbOfFin_mem B rfl _
  · exact ha

/-- When `pointOrder B a < B.card`, `nextIn B a` has order `pointOrder B a + 1`. -/
theorem pointOrder_nextIn {n : ℕ} {B : Finset (Fin n)} {a : Fin n}
    (h : pointOrder B a < B.card) :
    pointOrder B (nextIn B a) = pointOrder B a + 1 := by
  unfold nextIn
  rw [dite_eq_left_of_eq_true (eq_true h), pointOrder_orderEmbOfFin]

/-- When `a ∈ B` and `pointOrder B a < B.card`, `a < nextIn B a`. -/
theorem lt_nextIn {n : ℕ} {B : Finset (Fin n)} {a : Fin n} (ha : a ∈ B)
    (h : pointOrder B a < B.card) : a < nextIn B a := by
  have hord := pointOrder_nextIn h
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hord; omega
  · have := pointOrder_lt_pointOrder ha hlt; omega

/-- If `a, b ∈ B` and `a < b`, then `pointOrder B a < B.card` and `nextIn B a ≤ b`. -/
theorem nextIn_le_of_lt {n : ℕ} {B : Finset (Fin n)} {a b : Fin n} (ha : a ∈ B) (hb : b ∈ B)
    (hab : a < b) : nextIn B a ≤ b := by
  have hord_lt := pointOrder_lt_pointOrder hb hab
  have hb_le := pointOrder_le_card (B := B) (x := b)
  have hlt : pointOrder B a < B.card := by omega
  have hord_next := pointOrder_nextIn hlt
  by_contra hgt
  push Not at hgt
  have := pointOrder_lt_pointOrder (nextIn_mem ha) hgt
  omega

/-- The unique hub candidate `h ∈ B` at scale `2^k` strictly above (`up = true`) or strictly below
(`up = false`) root `a` in `B`, returned as `Option (Fin n)` (`main.tex:517, 656`). -/
def hubOpt {n : ℕ} (B : Finset (Fin n)) (a : Fin n) (k : ℕ) (up : Bool) : Option (Fin n) :=
  let r := pointOrder B a
  let d := 2 ^ k
  if up then
    let m := (r / d + 1) * d
    if h : 1 ≤ m ∧ m ≤ B.card then
      some (B.orderEmbOfFin rfl ⟨m - 1, by omega⟩)
    else
      none
  else
    let m := ((r - 1) / d) * d
    if h : 1 ≤ m ∧ m ≤ B.card then
      some (B.orderEmbOfFin rfl ⟨m - 1, by omega⟩)
    else
      none

/-- Totalized hub `hubIn B a k up`: equals `h` when `hubOpt B a k up = some h`, else `a`. -/
def hubIn {n : ℕ} (B : Finset (Fin n)) (a : Fin n) (k : ℕ) (up : Bool) : Fin n :=
  (hubOpt B a k up).getD a

/-- `hubIn B a k up ∈ B` whenever `a ∈ B`. -/
theorem hubIn_mem {n : ℕ} {B : Finset (Fin n)} {a : Fin n} (ha : a ∈ B) (k : ℕ) (up : Bool) :
    hubIn B a k up ∈ B := by
  unfold hubIn hubOpt
  cases up
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp only [Option.getD_some, Option.getD_none]
    · exact Finset.orderEmbOfFin_mem B rfl _
    · exact ha
  · simp only [↓reduceIte]
    split_ifs <;> simp only [Option.getD_some, Option.getD_none]
    · exact Finset.orderEmbOfFin_mem B rfl _
    · exact ha

/-- The 4-tuple `(a, a', h, h')` of indices queried by the test-set with root `a`, scale `2^k`,
and direction `up`. -/
def testSetTuple {n : ℕ} (B : Finset (Fin n)) (a : Fin n) (k : ℕ) (up : Bool) : Fin 4 → Fin n
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => nextIn B a
  | ⟨2, _⟩ => hubIn B a k up
  | ⟨3, _⟩ => nextIn B (hubIn B a k up)

/-- **Definition A.1** (`def:test-sets`, `main.tex:654-660`): the test-set `{a, a', h, h'}` with
root `a`, hub `h = hubIn B a k up`, and scale `2^k`. -/
def testSet {n : ℕ} (B : Finset (Fin n)) (a : Fin n) (k : ℕ) (up : Bool) : Finset (Fin n) :=
  {a, nextIn B a, hubIn B a k up, nextIn B (hubIn B a k up)}

/-- Predicate stating that `T` is a valid test-set in `B` with root `a`, hub `h`, and scale `2^k`
(Definition A.1, `def:test-sets`). -/
def IsTestSet {n : ℕ} (B : Finset (Fin n)) (T : Finset (Fin n)) (a h : Fin n) (k : ℕ) : Prop :=
  a ∈ B ∧ h ∈ B ∧ ∃ up : Bool, hubOpt B a k up = some h ∧ T = testSet B a k up

/-- `testSet B a k up` equals the image of `testSetTuple B a k up`. -/
theorem testSet_eq_image {n : ℕ} (B : Finset (Fin n)) (a : Fin n) (k : ℕ) (up : Bool) :
    testSet B a k up = Finset.univ.image (testSetTuple B a k up) := by
  ext x
  simp only [testSet, mem_insert, mem_singleton, mem_image, mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    interval_cases i
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; rfl

/-- Every test-set rooted at `a ∈ B` is a subset of `B`. -/
theorem testSet_subset {n : ℕ} {B : Finset (Fin n)} {a : Fin n} (ha : a ∈ B) (k : ℕ) (up : Bool) :
    testSet B a k up ⊆ B := by
  intro x hx
  simp only [testSet, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ha
  · exact nextIn_mem ha
  · exact hubIn_mem ha k up
  · exact nextIn_mem (hubIn_mem ha k up)

/-! ### Lemma A.2 (`lem:test-triplet-common-hub`) -/

private theorem exists_unique_pow_two_multiple_in_Ioo {a b : ℕ} (hab : a + 1 < b) :
    ∃ k m : ℕ, 2 ^ k < 2 * (b - a) ∧ a < m ∧ m < b ∧ 2 ^ k ∣ m ∧
      ∀ m' : ℕ, a < m' → m' < b → 2 ^ k ∣ m' → m' = m := by
  classical
  let S : ℕ → Finset ℕ := fun k => (Finset.Ioo a b).filter (fun m => 2 ^ k ∣ m)
  -- First show `∃ k, (S k).card = 1` by taking the largest `k` with `(S k).Nonempty`.
  have hS0 : (S 0).Nonempty := ⟨a + 1, mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hab⟩, by simp⟩⟩
  have hbound : ∀ k, (S k).Nonempty → k < b := by
    intro k ⟨m, hm⟩
    have hm_ioo := Finset.mem_Ioo.mp (mem_filter.mp hm).1
    have hdiv := (mem_filter.mp hm).2
    have hpow_le : 2 ^ k ≤ m := Nat.le_of_dvd (by omega) hdiv
    have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  have hex_one : ∃ k, (S k).card = 1 := by
    let Kset := (Finset.range b).filter (fun k => (S k).Nonempty)
    have hKne : Kset.Nonempty := ⟨0, mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hS0⟩⟩
    let kmax := Kset.max' hKne
    have hkmax_ne : (S kmax).Nonempty := (mem_filter.mp (Finset.max'_mem Kset hKne)).2
    have hkmax_next : ¬ (S (kmax + 1)).Nonempty := by
      intro hne
      have hlt_b : kmax + 1 < b := hbound (kmax + 1) hne
      have hmem : kmax + 1 ∈ Kset := mem_filter.mpr ⟨Finset.mem_range.mpr hlt_b, hne⟩
      have hle := Finset.le_max' Kset (kmax + 1) hmem
      omega
    refine ⟨kmax, ?_⟩
    have hpos : 0 < (S kmax).card := Finset.card_pos.mpr hkmax_ne
    by_contra hne1
    have h2 : 1 < (S kmax).card := by omega
    obtain ⟨m1, hm1, m2, hm2, hne⟩ := Finset.one_lt_card.mp h2
    wlog hlt : m1 < m2 generalizing m1 m2
    · exact this m2 hm2 m1 hm1 hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    obtain ⟨c1, hc1⟩ := (mem_filter.mp hm1).2
    obtain ⟨c2, hc2⟩ := (mem_filter.mp hm2).2
    have hpow_pos : 0 < 2 ^ kmax := by positivity
    have hc_lt : c1 < c2 := by nlinarith
    have hm1_ioo := Finset.mem_Ioo.mp (mem_filter.mp hm1).1
    have hm2_ioo := Finset.mem_Ioo.mp (mem_filter.mp hm2).1
    have heven : ∃ c : ℕ, c1 ≤ 2 * c ∧ 2 * c ≤ c2 := by
      rcases Nat.even_or_odd c1 with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨c, by omega, by omega⟩
      · exact ⟨c + 1, by omega, by omega⟩
    obtain ⟨c, h1, h2⟩ := heven
    have hmem_next : 2 ^ (kmax + 1) * c ∈ S (kmax + 1) := by
      rw [mem_filter, Finset.mem_Ioo]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
      · have : 2 ^ (kmax + 1) * c = 2 ^ kmax * (2 * c) := by ring
        nlinarith
      · have : 2 ^ (kmax + 1) * c = 2 ^ kmax * (2 * c) := by ring
        nlinarith
    exact hkmax_next ⟨_, hmem_next⟩
  -- Take the smallest `k` with `(S k).card = 1`.
  let k := Nat.find hex_one
  have hk_card : (S k).card = 1 := Nat.find_spec hex_one
  obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hk_card
  have hm_mem : m ∈ S k := hm_eq.symm ▸ Finset.mem_singleton_self m
  have hm_ioo := Finset.mem_Ioo.mp (mem_filter.mp hm_mem).1
  have hm_dvd := (mem_filter.mp hm_mem).2
  have huniq : ∀ m' : ℕ, a < m' → m' < b → 2 ^ k ∣ m' → m' = m := by
    intro m' h1 h2 h3
    have hm' : m' ∈ S k := mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h1, h2⟩, h3⟩
    rw [hm_eq, mem_singleton] at hm'
    exact hm'
  have hscale : 2 ^ k < 2 * (b - a) := by
    cases hk_cases : k with
    | zero =>
      simp only [pow_zero]; omega
    | succ k' =>
      have hk'_lt : k' < k := by omega
      have hk'_ne1 : (S k').card ≠ 1 := Nat.find_min hex_one hk'_lt
      have hsub : S k ⊆ S k' := by
        intro u hu
        rw [mem_filter] at hu ⊢
        refine ⟨hu.1, dvd_trans ?_ hu.2⟩
        rw [hk_cases, pow_succ]
        exact dvd_mul_right _ _
      have hk'_ge1 : 1 ≤ (S k').card := by
        have := card_le_card hsub; omega
      have hk'_ge2 : 1 < (S k').card := by omega
      obtain ⟨m1, hm1, m2, hm2, hne⟩ := Finset.one_lt_card.mp hk'_ge2
      wlog hlt : m1 < m2 generalizing m1 m2
      · exact this m2 hm2 m1 hm1 hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
      have hm1_ioo := Finset.mem_Ioo.mp (mem_filter.mp hm1).1
      have hm2_ioo := Finset.mem_Ioo.mp (mem_filter.mp hm2).1
      have hdvd : 2 ^ k' ∣ m2 - m1 := Nat.dvd_sub (mem_filter.mp hm2).2 (mem_filter.mp hm1).2
      have hle : 2 ^ k' ≤ m2 - m1 := Nat.le_of_dvd (by omega) hdvd
      have hpow2 : 2 ^ (k' + 1) = 2 * 2 ^ k' := by ring
      omega
  exact ⟨k, m, hscale, hm_ioo.1, hm_ioo.2, hm_dvd, huniq⟩

/-- **Lemma A.2** (`lem:test-triplet-common-hub`, `main.tex:662-673`): For any `x, y ∈ B` with
`pointOrder B x + 1 < pointOrder B y`, there exist a scale `2^k < 2 * (ord(y) - ord(x))` and a
common hub `h ∈ B` strictly between `x` and `y` such that `testSet B x k true` and
`testSet B y k false` are both valid test-sets with common hub `h`. -/
theorem lemma_test_triplet_common_hub {n : ℕ} {B : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ B) (hy : y ∈ B) (hord : pointOrder B x + 1 < pointOrder B y) :
    ∃ (k : ℕ) (h : Fin n),
      h ∈ B ∧
      2 ^ k < 2 * (pointOrder B y - pointOrder B x) ∧
      pointOrder B x < pointOrder B h ∧
      pointOrder B h < pointOrder B y ∧
      2 ^ k ∣ pointOrder B h ∧
      hubOpt B x k true = some h ∧
      hubOpt B y k false = some h ∧
      IsTestSet B (testSet B x k true) x h k ∧
      IsTestSet B (testSet B y k false) y h k := by
  obtain ⟨k, m, hscale, hxm, hmy, hdvd, huniq⟩ := exists_unique_pow_two_multiple_in_Ioo hord
  have hx_pos := one_le_pointOrder hx
  have hy_le := pointOrder_le_card (B := B) (x := y)
  have hm_ge1 : 1 ≤ m := by omega
  have hm_le : m ≤ B.card := by omega
  let h : Fin n := B.orderEmbOfFin rfl ⟨m - 1, by omega⟩
  have hh_mem : h ∈ B := Finset.orderEmbOfFin_mem B rfl _
  have hh_ord : pointOrder B h = m := by
    dsimp only [h]; rw [pointOrder_orderEmbOfFin]; dsimp; omega
  set d := 2 ^ k
  have hd_pos : 0 < d := by positivity
  -- Show `(pointOrder B x / d + 1) * d = m`
  have hup_eq : (pointOrder B x / d + 1) * d = m := by
    let m' := (pointOrder B x / d + 1) * d
    have hgt : pointOrder B x < m' := by
      have := Nat.lt_div_mul_add (a := pointOrder B x) hd_pos
      dsimp only [m']; linarith
    have hle : m' ≤ m := by
      obtain ⟨c, hc⟩ := hdvd
      have hc_gt : pointOrder B x / d < c := by
        have := Nat.div_mul_le_self (pointOrder B x) d
        nlinarith
      have : pointOrder B x / d + 1 ≤ c := hc_gt
      dsimp only [m']; nlinarith
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · exact huniq m' hgt (lt_trans hlt hmy) (dvd_mul_left d _)
  -- Show `((pointOrder B y - 1) / d) * d = m`
  have hdn_eq : ((pointOrder B y - 1) / d) * d = m := by
    let m' := ((pointOrder B y - 1) / d) * d
    have hle_y : m' ≤ pointOrder B y - 1 := Nat.div_mul_le_self (pointOrder B y - 1) d
    have hlt_y : m' < pointOrder B y := by omega
    have hge_m : m ≤ m' := by
      obtain ⟨c, hc⟩ := hdvd
      have hcm : d * c ≤ pointOrder B y - 1 := by omega
      have hc_le : c ≤ (pointOrder B y - 1) / d := by
        rw [Nat.le_div_iff_mul_le hd_pos]
        linarith
      dsimp only [m']; nlinarith
    rcases eq_or_lt_of_le hge_m with heq | hlt
    · exact heq.symm
    · exact huniq m' (lt_trans hxm hlt) hlt_y (dvd_mul_left d _)
  dsimp only [d] at hup_eq hdn_eq
  have hopt_x : hubOpt B x k true = some h := by
    unfold hubOpt
    simp only [↓reduceIte]
    have hbounds : 1 ≤ (pointOrder B x / 2 ^ k + 1) * 2 ^ k ∧
        (pointOrder B x / 2 ^ k + 1) * 2 ^ k ≤ B.card := by
      rw [hup_eq]; exact ⟨hm_ge1, hm_le⟩
    rw [dite_eq_left_of_eq_true (eq_true hbounds)]
    exact congrArg (fun idx => some (B.orderEmbOfFin rfl idx)) (Fin.ext (by dsimp; omega))
  have hopt_y : hubOpt B y k false = some h := by
    unfold hubOpt
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hbounds : 1 ≤ (pointOrder B y - 1) / 2 ^ k * 2 ^ k ∧
        (pointOrder B y - 1) / 2 ^ k * 2 ^ k ≤ B.card := by
      rw [hdn_eq]; exact ⟨hm_ge1, hm_le⟩
    rw [dite_eq_left_of_eq_true (eq_true hbounds)]
    exact congrArg (fun idx => some (B.orderEmbOfFin rfl idx)) (Fin.ext (by dsimp; omega))
  exact ⟨k, h, hh_mem, hscale, by omega, by omega, by rwa [hh_ord], hopt_x, hopt_y,
    ⟨hx, hh_mem, true, hopt_x, rfl⟩, ⟨hy, hh_mem, false, hopt_y, rfl⟩⟩

/-! ### Lemma A.3 (`lem:conv-violation`) -/

private theorem slope_le_of_convexOn_triple {n : ℕ} {T : Finset (Fin n)} {f : Fin n → ℝ}
    (hcv : IsConvexOn T f) {a b c : Fin n} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : a < b) (hbc : b < c) {s : ℝ}
    (hright : f c - f b ≤ s * ((c.val : ℝ) - b.val)) :
    f b - f a ≤ s * ((b.val : ℝ) - a.val) := by
  have hmul := (isConvexOn_iff_mul.mp hcv) a ha b hb c hc hab hbc
  have hba : (0 : ℝ) < (b.val : ℝ) - a.val := by
    have : a.val < b.val := hab
    have : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast this
    linarith
  have hcb : (0 : ℝ) < (c.val : ℝ) - b.val := by
    have : b.val < c.val := hbc
    have : (b.val : ℝ) < (c.val : ℝ) := by exact_mod_cast this
    linarith
  have hstep : (f b - f a) * ((c.val : ℝ) - b.val) ≤
      (s * ((b.val : ℝ) - a.val)) * ((c.val : ℝ) - b.val) := by nlinarith
  exact le_of_mul_le_mul_right hstep hcb

private theorem slope_ge_of_convexOn_triple {n : ℕ} {T : Finset (Fin n)} {f : Fin n → ℝ}
    (hcv : IsConvexOn T f) {a b c : Fin n} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : a < b) (hbc : b < c) {s : ℝ}
    (hleft : s * ((b.val : ℝ) - a.val) ≤ f b - f a) :
    s * ((c.val : ℝ) - b.val) ≤ f c - f b := by
  have hmul := (isConvexOn_iff_mul.mp hcv) a ha b hb c hc hab hbc
  have hba : (0 : ℝ) < (b.val : ℝ) - a.val := by
    have : a.val < b.val := hab
    have : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast this
    linarith
  have hcb : (0 : ℝ) < (c.val : ℝ) - b.val := by
    have : b.val < c.val := hbc
    have : (b.val : ℝ) < (c.val : ℝ) := by exact_mod_cast this
    linarith
  have hstep : (s * ((c.val : ℝ) - b.val)) * ((b.val : ℝ) - a.val) ≤
      (f c - f b) * ((b.val : ℝ) - a.val) := by nlinarith
  exact le_of_mul_le_mul_right hstep hba

/-- **Lemma A.3** (`lem:conv-violation`, `main.tex:674-693`): If `{x, y, z} ⊆ B` with `x < y < z`
violates convexity for `f`, then at least one test-set rooted at `x`, `y`, or `z` of scale
`2 ^ k ≤ 2 * max (ord(y) - ord(x)) (ord(z) - ord(y))` violates convexity for `f`. -/
theorem lemma_conv_violation {n : ℕ} {B : Finset (Fin n)} {f : Fin n → ℝ}
    {x y z : Fin n} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (hxy : x < y) (hyz : y < z) (hviol : ¬ IsConvexOn {x, y, z} f) :
    ∃ a ∈ ({x, y, z} : Finset (Fin n)), ∃ (k : ℕ) (up : Bool),
      2 ^ k ≤ 2 * max (pointOrder B y - pointOrder B x) (pointOrder B z - pointOrder B y) ∧
      ¬ IsConvexOn (testSet B a k up) f := by
  by_contra hall
  push Not at hall
  have hord_xy := pointOrder_lt_pointOrder hy hxy
  have hord_yz := pointOrder_lt_pointOrder hz hyz
  have hz_le := pointOrder_le_card (B := B) (x := z)
  have hy_lt_card : pointOrder B y < B.card := by omega
  let y' := nextIn B y
  have hy'_mem : y' ∈ B := nextIn_mem hy
  have hy_lt_y' : y < y' := lt_nextIn hy hy_lt_card
  have hy'_le_z : y' ≤ z := nextIn_le_of_lt hy hz hyz
  have hy'_pos : (0 : ℝ) < (y'.val : ℝ) - y.val := by
    have : y.val < y'.val := hy_lt_y'
    have : (y.val : ℝ) < (y'.val : ℝ) := by exact_mod_cast this
    linarith
  let s : ℝ := (f y' - f y) / ((y'.val : ℝ) - y.val)
  have hs_eq : f y' - f y = s * ((y'.val : ℝ) - y.val) := by
    dsimp only [s]; rw [div_mul_cancel₀ _ hy'_pos.ne']
  -- Step 1: Show `f y - f x ≤ s * (y - x)`.
  have hleft_bound : f y - f x ≤ s * ((y.val : ℝ) - x.val) := by
    by_cases hstep1 : pointOrder B y = pointOrder B x + 1
    · -- `nextIn B x = y` and scale `k = 0`, `up = true` has hub `h = y` and `h' = y'`.
      have hscale0 : 2 ^ 0 ≤
          2 * max (pointOrder B y - pointOrder B x) (pointOrder B z - pointOrder B y) := by
        simp only [pow_zero]; omega
      have hcv0 := hall x (by simp) 0 true hscale0
      have hhub0 : hubIn B x 0 true = y := by
        unfold hubIn hubOpt
        simp only [↓reduceIte, pow_zero, Nat.div_one, mul_one]
        have hbounds : 1 ≤ pointOrder B x + 1 ∧ pointOrder B x + 1 ≤ B.card := by omega
        rw [dite_eq_left_of_eq_true (eq_true hbounds), Option.getD_some]
        have hsub : pointOrder B x + 1 - 1 = pointOrder B y - 1 := by omega
        have hfin : (⟨pointOrder B x + 1 - 1, by omega⟩ : Fin B.card) =
            ⟨pointOrder B y - 1, by omega⟩ := Fin.ext hsub
        rw [hfin, orderEmbOfFin_pointOrder_sub_one hy]
      have hx_in : x ∈ testSet B x 0 true := by simp [testSet]
      have hy_in : y ∈ testSet B x 0 true := by simp [testSet, hhub0]
      have hy'_in : y' ∈ testSet B x 0 true := by simp [testSet, hhub0, y']
      exact slope_le_of_convexOn_triple hcv0 hx_in hy_in hy'_in hxy hy_lt_y' (le_of_eq hs_eq)
    · -- `pointOrder B x + 1 < pointOrder B y`: apply Lemma A.2.
      have hgap : pointOrder B x + 1 < pointOrder B y := by omega
      obtain ⟨k, h1, hh1_mem, hscale, hxh1, hh1y, _, hopt_x, hopt_y, _, _⟩ :=
        lemma_test_triplet_common_hub hx hy hgap
      have hscale_le : 2 ^ k ≤
          2 * max (pointOrder B y - pointOrder B x) (pointOrder B z - pointOrder B y) := by
        have := le_max_left (pointOrder B y - pointOrder B x) (pointOrder B z - pointOrder B y)
        omega
      have hcv_x := hall x (by simp) k true hscale_le
      have hcv_y := hall y (by simp) k false hscale_le
      have hhub_x : hubIn B x k true = h1 := by unfold hubIn; rw [hopt_x]; rfl
      have hhub_y : hubIn B y k false = h1 := by unfold hubIn; rw [hopt_y]; rfl
      have hx_lt_h1 : x < h1 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · omega
        · have := pointOrder_lt_pointOrder hx hlt; omega
      have hh1_lt_y : h1 < y := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · omega
        · have := pointOrder_lt_pointOrder hh1_mem hlt; omega
      have hh1_lt_card : pointOrder B h1 < B.card := by omega
      let h1' := nextIn B h1
      have hh1_lt_h1' : h1 < h1' := lt_nextIn hh1_mem hh1_lt_card
      have hh1'_le_y : h1' ≤ y := nextIn_le_of_lt hh1_mem hy hh1_lt_y
      have hx_in_x : x ∈ testSet B x k true := by simp [testSet]
      have hh1_in_x : h1 ∈ testSet B x k true := by simp [testSet, hhub_x]
      have hh1'_in_x : h1' ∈ testSet B x k true := by simp [testSet, hhub_x, h1']
      have hh1_in_y : h1 ∈ testSet B y k false := by simp [testSet, hhub_y]
      have hh1'_in_y : h1' ∈ testSet B y k false := by simp [testSet, hhub_y, h1']
      have hy_in_y : y ∈ testSet B y k false := by simp [testSet]
      have hy'_in_y : y' ∈ testSet B y k false := by simp [testSet, y']
      rcases eq_or_lt_of_le hh1'_le_y with hh1'_eq | hh1'_lt
      · have hs_h1_y : f y - f h1 ≤ s * ((y.val : ℝ) - h1.val) :=
          slope_le_of_convexOn_triple hcv_y hh1_in_y hy_in_y hy'_in_y hh1_lt_y hy_lt_y'
            (le_of_eq hs_eq)
        have hs_x_h1 : f h1 - f x ≤ s * ((h1.val : ℝ) - x.val) :=
          slope_le_of_convexOn_triple hcv_x hx_in_x hh1_in_x hh1'_in_x hx_lt_h1 hh1_lt_h1'
            (by rw [hh1'_eq]; exact hs_h1_y)
        linarith
      · have hs_h1'_y : f y - f h1' ≤ s * ((y.val : ℝ) - h1'.val) :=
          slope_le_of_convexOn_triple hcv_y hh1'_in_y hy_in_y hy'_in_y hh1'_lt hy_lt_y'
            (le_of_eq hs_eq)
        have hs_h1_h1' : f h1' - f h1 ≤ s * ((h1'.val : ℝ) - h1.val) :=
          slope_le_of_convexOn_triple hcv_y hh1_in_y hh1'_in_y hy_in_y hh1_lt_h1' hh1'_lt hs_h1'_y
        have hs_x_h1 : f h1 - f x ≤ s * ((h1.val : ℝ) - x.val) :=
          slope_le_of_convexOn_triple hcv_x hx_in_x hh1_in_x hh1'_in_x hx_lt_h1 hh1_lt_h1' hs_h1_h1'
        linarith
  -- Step 2: Show `s * (z - y) ≤ f z - f y`.
  have hright_bound : s * ((z.val : ℝ) - y.val) ≤ f z - f y := by
    rcases eq_or_lt_of_le hy'_le_z with hy'_eq | hy'_lt_z
    · rw [← hy'_eq]; exact le_of_eq hs_eq.symm
    · have hgap : pointOrder B y + 1 < pointOrder B z := by
        have h1 := pointOrder_nextIn hy_lt_card
        have h2 := pointOrder_lt_pointOrder hz hy'_lt_z
        dsimp only [y'] at h2
        omega
      obtain ⟨k, h2, hh2_mem, hscale, hyh2, hh2z, _, hopt_y, hopt_z, _, _⟩ :=
        lemma_test_triplet_common_hub hy hz hgap
      have hscale_le : 2 ^ k ≤
          2 * max (pointOrder B y - pointOrder B x) (pointOrder B z - pointOrder B y) := by
        have := le_max_right (pointOrder B y - pointOrder B x) (pointOrder B z - pointOrder B y)
        omega
      have hcv_y := hall y (by simp) k true hscale_le
      have hcv_z := hall z (by simp) k false hscale_le
      have hhub_y : hubIn B y k true = h2 := by unfold hubIn; rw [hopt_y]; rfl
      have hhub_z : hubIn B z k false = h2 := by unfold hubIn; rw [hopt_z]; rfl
      have hy_lt_h2 : y < h2 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · omega
        · have := pointOrder_lt_pointOrder hy hlt; omega
      have hh2_lt_z : h2 < z := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · omega
        · have := pointOrder_lt_pointOrder hh2_mem hlt; omega
      have hy'_le_h2 : y' ≤ h2 := nextIn_le_of_lt hy hh2_mem hy_lt_h2
      have hh2_lt_card : pointOrder B h2 < B.card := by omega
      let h2' := nextIn B h2
      have hh2_lt_h2' : h2 < h2' := lt_nextIn hh2_mem hh2_lt_card
      have hh2'_le_z : h2' ≤ z := nextIn_le_of_lt hh2_mem hz hh2_lt_z
      have hy_in_y : y ∈ testSet B y k true := by simp [testSet]
      have hy'_in_y : y' ∈ testSet B y k true := by simp [testSet, y']
      have hh2_in_y : h2 ∈ testSet B y k true := by simp [testSet, hhub_y]
      have hh2'_in_y : h2' ∈ testSet B y k true := by simp [testSet, hhub_y, h2']
      have hh2_in_z : h2 ∈ testSet B z k false := by simp [testSet, hhub_z]
      have hh2'_in_z : h2' ∈ testSet B z k false := by simp [testSet, hhub_z, h2']
      have hz_in_z : z ∈ testSet B z k false := by simp [testSet]
      -- First get `s * (h2' - y) ≤ f h2' - f y` and `s * (h2' - h2) ≤ f h2' - f h2`.
      have h_y_h2' : s * ((h2'.val : ℝ) - y.val) ≤ f h2' - f y ∧
          s * ((h2'.val : ℝ) - h2.val) ≤ f h2' - f h2 := by
        rcases eq_or_lt_of_le hy'_le_h2 with hy'_eq_h2 | hy'_lt_h2
        · have hs2 : s * ((h2'.val : ℝ) - h2.val) ≤ f h2' - f h2 :=
            slope_ge_of_convexOn_triple hcv_y hy_in_y hh2_in_y hh2'_in_y hy_lt_h2 hh2_lt_h2'
              (by rw [← hy'_eq_h2]; exact le_of_eq hs_eq.symm)
          rw [← hy'_eq_h2] at hs2
          exact ⟨by linarith, by rw [← hy'_eq_h2]; exact hs2⟩
        · have hs1 : s * ((h2.val : ℝ) - y'.val) ≤ f h2 - f y' :=
            slope_ge_of_convexOn_triple hcv_y hy_in_y hy'_in_y hh2_in_y hy_lt_y' hy'_lt_h2
              (le_of_eq hs_eq.symm)
          have hs2 : s * ((h2'.val : ℝ) - h2.val) ≤ f h2' - f h2 :=
            slope_ge_of_convexOn_triple hcv_y hy'_in_y hh2_in_y hh2'_in_y hy'_lt_h2 hh2_lt_h2' hs1
          exact ⟨by linarith, hs2⟩
      rcases eq_or_lt_of_le hh2'_le_z with hh2'_eq | hh2'_lt
      · rw [← hh2'_eq]; exact h_y_h2'.1
      · have hs3 : s * ((z.val : ℝ) - h2'.val) ≤ f z - f h2' :=
          slope_ge_of_convexOn_triple hcv_z hh2_in_z hh2'_in_z hz_in_z hh2_lt_h2' hh2'_lt h_y_h2'.2
        linarith
  -- Step 3: Contradict `¬ IsConvexOn {x, y, z} f`.
  apply hviol
  rw [isConvexOn_iff_mul]
  intro a ha b hb c hc hab hbc
  simp only [mem_insert, mem_singleton] at ha hb hc
  have ha_eq : a = x := by
    rcases ha with rfl | rfl | rfl
    · rfl
    · rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
        exact absurd (lt_trans hab hbc) (by omega)
    · rcases hb with rfl | rfl | rfl <;> exact absurd hab (by omega)
  have hb_eq : b = y := by
    subst ha_eq
    rcases hb with rfl | rfl | rfl
    · exact absurd hab (lt_irrefl _)
    · rfl
    · rcases hc with rfl | rfl | rfl <;> exact absurd hbc (by omega)
  have hc_eq : c = z := by
    subst ha_eq; subst hb_eq
    rcases hc with rfl | rfl | rfl
    · exact absurd hbc (by omega)
    · exact absurd hbc (lt_irrefl _)
    · rfl
  rw [ha_eq, hb_eq, hc_eq]
  have hyx : (0 : ℝ) < (y.val : ℝ) - x.val := by
    have : x.val < y.val := hxy
    have : (x.val : ℝ) < (y.val : ℝ) := by exact_mod_cast this
    linarith
  have hzy : (0 : ℝ) < (z.val : ℝ) - y.val := by
    have : y.val < z.val := hyz
    have : (y.val : ℝ) < (z.val : ℝ) := by exact_mod_cast this
    linarith
  nlinarith

/-! ### Greedy Root Construction and Nonadaptive Subdomain Basic Tester (Theorem 4.1) -/

/-- Maximum scale exponent `K = ⌊log₂(2 ⌈ε |B|⌉)⌋` used by the subdomain basic tester. -/
noncomputable def subdomainBasicMaxScale {n : ℕ} (B : Finset (Fin n)) (ε : ℝ) : ℕ :=
  Nat.log 2 (2 * ⌈ε * (B.card : ℝ)⌉₊)

private theorem pointOrder_sub_le_succ_card_of_consecutive_sdiff {n : ℕ}
    {B C : Finset (Fin n)} {u v : Fin n} (hu : u ∈ B \ C) (hv : v ∈ B \ C)
    (hord : pointOrder (B \ C) u + 1 = pointOrder (B \ C) v) :
    u < v ∧ pointOrder B v - pointOrder B u ≤ C.card + 1 := by
  have huv : u < v := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have := pointOrder_lt_pointOrder hu hlt; omega
  have hsub : B.filter (· ≤ u) ⊆ B.filter (· ≤ v) :=
    fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, le_trans (mem_filter.mp hw).2 (le_of_lt huv)⟩
  have hdiff_eq : B.filter (· ≤ v) \ B.filter (· ≤ u) =
      B.filter (fun w => u < w ∧ w ≤ v) := by
    ext w
    simp only [mem_sdiff, mem_filter]
    constructor
    · rintro ⟨⟨hwB, hwv⟩, hnot⟩
      exact ⟨hwB, lt_of_not_ge fun hle => hnot ⟨hwB, hle⟩, hwv⟩
    · rintro ⟨hwB, hwu, hwv⟩
      exact ⟨⟨hwB, hwv⟩, fun h => not_lt_of_ge h.2 hwu⟩
  have hdiff_sub : B.filter (fun w => u < w ∧ w ≤ v) ⊆ insert v C := by
    intro w hw
    obtain ⟨hwB, hwu, hwv⟩ := mem_filter.mp hw
    rw [mem_insert]
    rcases eq_or_lt_of_le hwv with rfl | hlt
    · left; rfl
    · right
      by_contra hwC
      have hw_sdiff : w ∈ B \ C := mem_sdiff.mpr ⟨hwB, hwC⟩
      have h1 := pointOrder_lt_pointOrder hw_sdiff hwu
      have h2 := pointOrder_lt_pointOrder hv hlt
      omega
  refine ⟨huv, ?_⟩
  rw [pointOrder_eq, pointOrder_eq, ← card_sdiff_of_subset hsub, hdiff_eq]
  exact (card_le_card hdiff_sub).trans (card_insert_le v C)

/-- Greedy construction (`main.tex:700-708`): if `f` is `ε`-far from convex on a nonempty
subdomain `B`, then there exists `C ⊆ B` of size `|C| ≥ ε |B|` such that every `a ∈ C` is the
root of a violating test-set of scale exponent `k ≤ subdomainBasicMaxScale B ε`. -/
theorem exists_violating_roots {n : ℕ} {B : Finset (Fin n)} {f : Fin n → ℝ} {ε : ℝ}
    (_hB : B.Nonempty) (_hε0 : 0 < ε) (hfar : IsFarFromConvexOn B f ε) :
    ∃ C : Finset (Fin n), C ⊆ B ∧ ε * (B.card : ℝ) ≤ (C.card : ℝ) ∧
      ∀ a ∈ C, ∃ k ≤ subdomainBasicMaxScale B ε, ∃ up : Bool,
        ¬ IsConvexOn (testSet B a k up) f := by
  let P : Finset (Fin n) → Prop := fun C =>
    C ⊆ B ∧ ∀ a ∈ C, ∃ k ≤ subdomainBasicMaxScale B ε, ∃ up : Bool,
      ¬ IsConvexOn (testSet B a k up) f
  have hstep : ∀ d : ℕ, ∀ C : Finset (Fin n), B.card - C.card = d → P C →
      ∃ C', P C' ∧ ε * (B.card : ℝ) ≤ (C'.card : ℝ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro C hd hPC
      by_cases hdone : ε * (B.card : ℝ) ≤ (C.card : ℝ)
      · exact ⟨C, hPC, hdone⟩
      · push Not at hdone
        have hnot_cv := not_isConvexOn_sdiff_of_isFarFromConvexOn hfar hdone
        obtain ⟨x, hx, y, hy, z, hz, hxy_ord, hyz_ord, hslope_lt⟩ :=
          exists_consecutive_violation_of_not_isConvexOn hnot_cv
        have hxB : x ∈ B := (mem_sdiff.mp hx).1
        have hyB : y ∈ B := (mem_sdiff.mp hy).1
        have hzB : z ∈ B := (mem_sdiff.mp hz).1
        obtain ⟨hxy, hgap1⟩ := pointOrder_sub_le_succ_card_of_consecutive_sdiff hx hy hxy_ord
        obtain ⟨hyz, hgap2⟩ := pointOrder_sub_le_succ_card_of_consecutive_sdiff hy hz hyz_ord
        have hviol : ¬ IsConvexOn {x, y, z} f := by
          intro hcv
          have hmul := (isConvexOn_iff_mul.mp hcv) x (by simp) y (by simp) z (by simp) hxy hyz
          have hyx : (0 : ℝ) < (y.val : ℝ) - x.val := by
            have : x.val < y.val := hxy
            have : (x.val : ℝ) < (y.val : ℝ) := by exact_mod_cast this
            linarith
          have hzy : (0 : ℝ) < (z.val : ℝ) - y.val := by
            have : y.val < z.val := hyz
            have : (y.val : ℝ) < (z.val : ℝ) := by exact_mod_cast this
            linarith
          have hmul_lt : (f z - f y) * ((y.val : ℝ) - x.val) <
              (f y - f x) * ((z.val : ℝ) - y.val) := by
            have h1 := mul_lt_mul_of_pos_right hslope_lt (mul_pos hyx hzy)
            have hl : (f z - f y) / ((z.val : ℝ) - y.val) *
                (((y.val : ℝ) - x.val) * ((z.val : ℝ) - y.val)) =
                (f z - f y) * ((y.val : ℝ) - x.val) := by
              rw [mul_comm ((y.val : ℝ) - x.val), ← mul_assoc, div_mul_cancel₀ _ hzy.ne']
            have hr : (f y - f x) / ((y.val : ℝ) - x.val) *
                (((y.val : ℝ) - x.val) * ((z.val : ℝ) - y.val)) =
                (f y - f x) * ((z.val : ℝ) - y.val) := by
              rw [← mul_assoc, div_mul_cancel₀ _ hyx.ne']
            linarith
          linarith
        obtain ⟨a, ha_in, k, up, hscale, hviol_ts⟩ :=
          lemma_conv_violation hxB hyB hzB hxy hyz hviol
        have ha_sdiff : a ∈ B \ C := by
          simp only [mem_insert, mem_singleton] at ha_in
          rcases ha_in with rfl | rfl | rfl <;> assumption
        have haB : a ∈ B := (mem_sdiff.mp ha_sdiff).1
        have haC : a ∉ C := (mem_sdiff.mp ha_sdiff).2
        have hC_ceil : C.card + 1 ≤ ⌈ε * (B.card : ℝ)⌉₊ := by
          have hlt : C.card < ⌈ε * (B.card : ℝ)⌉₊ := by
            rw [Nat.lt_ceil]
            exact hdone
          omega
        have hk_pow : 2 ^ k ≤ 2 * ⌈ε * (B.card : ℝ)⌉₊ := by omega
        have hk_le : k ≤ subdomainBasicMaxScale B ε :=
          Nat.le_log_of_pow_le (by decide) hk_pow
        let C1 := insert a C
        have hC1_sub : C1 ⊆ B := insert_subset haB hPC.1
        have hC1_card : C1.card = C.card + 1 := card_insert_of_notMem haC
        have hC_lt_B : C.card < B.card := by
          have hle := card_le_card hC1_sub; omega
        have hPC1 : P C1 := by
          refine ⟨hC1_sub, fun u hu => ?_⟩
          rcases mem_insert.mp hu with rfl | huC
          · exact ⟨k, hk_le, up, hviol_ts⟩
          · exact hPC.2 u huC
        exact ih (B.card - C1.card) (by omega) C1 rfl hPC1
  obtain ⟨C, ⟨hCsub, hCviol⟩, hCcard⟩ :=
    hstep B.card ∅ (by simp) ⟨empty_subset B, fun _ h => absurd h (notMem_empty _)⟩
  exact ⟨C, hCsub, hCcard, hCviol⟩

/-- Convexity check on a queried 4-tuple of `(index, value)` pairs. -/
def isTuple4Convex {n : ℕ} (p : Fin 4 → Fin n) (v : Fin 4 → ℝ) : Prop :=
  ∀ i j k : Fin 4, p i < p j → p j < p k →
    (v j - v i) * ((p k).val - (p j).val : ℝ) ≤ (v k - v j) * ((p j).val - (p i).val : ℝ)

/-- `isTuple4Convex p (f ∘ p)` holds iff `f` is convex on the image of `p`. -/
theorem isTuple4Convex_comp_iff {n : ℕ} (p : Fin 4 → Fin n) (f : Fin n → ℝ) :
    isTuple4Convex p (f ∘ p) ↔ IsConvexOn (Finset.univ.image p) f := by
  rw [isConvexOn_iff_mul]
  constructor
  · intro h x hx y hy z hz hxy hyz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hz
    exact h i j k hxy hyz
  · intro h i j k hij hjk
    exact h (p i) (mem_image_of_mem p (mem_univ i)) (p j) (mem_image_of_mem p (mem_univ j))
      (p k) (mem_image_of_mem p (mem_univ k)) hij hjk

/-- Query count of `subdomainBasicTester B ε`: `8 * (K + 1)` where `K = subdomainBasicMaxScale B ε`.
-/
noncomputable def subdomainBasicQueries {n : ℕ} (B : Finset (Fin n)) (ε : ℝ) : ℕ :=
  8 * (subdomainBasicMaxScale B ε + 1)

/-- Formula for `subdomainBasicQueries B ε`. -/
theorem subdomainBasicQueries_eq {n : ℕ} (B : Finset (Fin n)) (ε : ℝ) :
    subdomainBasicQueries B ε = 8 * (subdomainBasicMaxScale B ε + 1) := by
  rw [subdomainBasicQueries]

/-- Query map for `subdomainBasicTester B ε` on seed `a ∈ B`. -/
noncomputable def subdomainBasicQueryMap {n : ℕ} (B : Finset (Fin n)) (ε : ℝ)
    (a : {x : Fin n // x ∈ B}) : Fin (subdomainBasicQueries B ε) → Fin n := fun idx =>
  let k := idx.val / 8
  let up := decide ((idx.val / 4) % 2 = 1)
  let r : Fin 4 := ⟨idx.val % 4, by omega⟩
  testSetTuple B a.val k up r

/-- Output predicate of `subdomainBasicTester B ε` on seed `a ∈ B` and query answers `ans`. -/
noncomputable def subdomainBasicOutput {n : ℕ} (B : Finset (Fin n)) (ε : ℝ)
    (a : {x : Fin n // x ∈ B}) (ans : Fin (subdomainBasicQueries B ε) → ℝ) : Bool := by
  classical
  let K := subdomainBasicMaxScale B ε
  exact decide (∀ (k : Fin (K + 1)) (up : Bool),
    isTuple4Convex (testSetTuple B a.val k.val up)
      (fun r => ans ⟨8 * k.val + (if up then 4 else 0) + r.val, by
        have hk := k.isLt
        have hr := r.isLt
        dsimp only [subdomainBasicQueries, K]
        split_ifs <;> omega⟩))

/-- Nonadaptive 1-sided error basic `ε`-tester over a nonempty subdomain `B ⊆ Fin n`:
samples `a ∈ B` uniformly at random, queries all test-sets rooted at `a` across scales
`0 ≤ k ≤ K` and both directions, and accepts iff every queried test-set is convex. -/
noncomputable def subdomainBasicTester {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty)
    (ε : ℝ) : RandAlgo n := by
  classical
  have : Nonempty {x : Fin n // x ∈ B} := ⟨⟨hB.choose, hB.choose_spec⟩⟩
  exact nonadaptiveAlgo (Cslib.ProbComp.uniform {x : Fin n // x ∈ B})
    (subdomainBasicQueryMap B ε) (subdomainBasicOutput B ε)

/-- Representation of `subdomainBasicTester` as a `nonadaptiveAlgo`. -/
theorem subdomainBasicTester_eq {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty) (ε : ℝ)
    [Nonempty {x : Fin n // x ∈ B}] :
    subdomainBasicTester B hB ε =
      nonadaptiveAlgo (Cslib.ProbComp.uniform {x : Fin n // x ∈ B})
        (subdomainBasicQueryMap B ε) (subdomainBasicOutput B ε) := by
  classical
  rw [subdomainBasicTester]

/-- `subdomainBasicTester B hB ε` is nonadaptive with `subdomainBasicQueries B ε` queries. -/
theorem isNonadaptive_subdomainBasicTester {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty)
    (ε : ℝ) : IsNonadaptive (subdomainBasicTester B hB ε) (subdomainBasicQueries B ε) := by
  classical
  unfold subdomainBasicTester
  exact isNonadaptive_nonadaptiveAlgo _ _ _

/-- Semantic characterization of `subdomainBasicOutput` when evaluated on
`f ∘ subdomainBasicQueryMap`. -/
theorem subdomainBasicOutput_comp_eq_true_iff {n : ℕ} (B : Finset (Fin n)) (ε : ℝ)
    (a : {x : Fin n // x ∈ B}) (f : Fin n → ℝ) :
    subdomainBasicOutput B ε a (f ∘ subdomainBasicQueryMap B ε a) = true ↔
      ∀ k ≤ subdomainBasicMaxScale B ε, ∀ up : Bool, IsConvexOn (testSet B a.val k up) f := by
  classical
  let K := subdomainBasicMaxScale B ε
  have hslot : ∀ (k : Fin (K + 1)) (up : Bool) (r : Fin 4),
      subdomainBasicQueryMap B ε a
        ⟨8 * k.val + (if up then 4 else 0) + r.val, by
          have hk := k.isLt; have hr := r.isLt
          dsimp only [subdomainBasicQueries, K]; split_ifs <;> omega⟩ =
        testSetTuple B a.val k.val up r := by
    intro k up r
    unfold subdomainBasicQueryMap
    have hr := r.isLt
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have h1 : (8 * k.val + r.val) / 8 = k.val := by omega
      have h2 : ((8 * k.val + r.val) / 4) % 2 = 0 := by omega
      have h3 : (8 * k.val + r.val) % 4 = r.val := by omega
      have hfin : (⟨(8 * k.val + r.val) % 4, by omega⟩ : Fin 4) = r := Fin.ext h3
      simp only [h1, h2, zero_ne_one, decide_false, hfin]
    · simp only [↓reduceIte]
      have h1 : (8 * k.val + 4 + r.val) / 8 = k.val := by omega
      have h2 : ((8 * k.val + 4 + r.val) / 4) % 2 = 1 := by omega
      have h3 : (8 * k.val + 4 + r.val) % 4 = r.val := by omega
      have hfin : (⟨(8 * k.val + 4 + r.val) % 4, by omega⟩ : Fin 4) = r := Fin.ext h3
      simp only [h1, h2, decide_true, hfin]
  unfold subdomainBasicOutput
  rw [decide_eq_true_eq]
  constructor
  · intro h k hk up
    rw [testSet_eq_image, ← isTuple4Convex_comp_iff]
    have h' := h ⟨k, by omega⟩ up
    convert h' using 1
    funext r
    simp only [Function.comp_apply, hslot ⟨k, by omega⟩ up r]
  · intro h k up
    have hcv := h k.val (by omega) up
    rw [testSet_eq_image, ← isTuple4Convex_comp_iff] at hcv
    convert hcv using 1
    funext r
    simp only [Function.comp_apply, hslot k up r]

/-- `subdomainBasicTester B hB ε` is a basic `ε`-tester for convexity on `B` for ALL `ε ∈ (0, 1)`.
-/
theorem isBasicTesterOn_subdomainBasicTester {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) :
    IsBasicTesterOn B (subdomainBasicTester B hB ε) ε (subdomainBasicQueries B ε) := by
  classical
  have : Nonempty {x : Fin n // x ∈ B} := ⟨⟨hB.choose, hB.choose_spec⟩⟩
  have hcard_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hcard_sub : Fintype.card {x : Fin n // x ∈ B} = B.card := Fintype.card_coe B
  refine ⟨(isNonadaptive_subdomainBasicTester B hB ε).isQueryBounded, ?_, ?_, ?_⟩
  · -- All queries lie in `B`
    unfold subdomainBasicTester
    refine queriesSatisfy_nonadaptiveAlgo _ _ _ fun a idx => ?_
    have hmem : subdomainBasicQueryMap B ε a idx ∈
        testSet B a.val (idx.val / 8) (decide ((idx.val / 4) % 2 = 1)) := by
      rw [testSet_eq_image]
      exact mem_image_of_mem _ (mem_univ _)
    exact testSet_subset a.property _ _ hmem
  · -- Completeness
    intro f hcv
    unfold subdomainBasicTester
    rw [acceptProb_nonadaptiveAlgo_uniform]
    have hall_acc : Finset.univ.filter (fun a : {x : Fin n // x ∈ B} =>
        subdomainBasicOutput B ε a (f ∘ subdomainBasicQueryMap B ε a) = true) =
        Finset.univ := by
      ext a
      simp only [mem_filter, mem_univ, true_and, subdomainBasicOutput_comp_eq_true_iff, iff_true]
      intro k _ up
      exact hcv.mono (testSet_subset a.property k up)
    rw [hall_acc, card_univ, hcard_sub, div_self hcard_pos.ne']
  · -- Soundness
    intro f hfar
    obtain ⟨C, hCsub, hCcard, hCviol⟩ := exists_violating_roots hB hε0 hfar
    unfold subdomainBasicTester
    rw [acceptProb_nonadaptiveAlgo_uniform]
    let Acc := Finset.univ.filter (fun a : {x : Fin n // x ∈ B} =>
      subdomainBasicOutput B ε a (f ∘ subdomainBasicQueryMap B ε a) = true)
    have hAcc_sub : Acc.image Subtype.val ⊆ B \ C := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      have ha_acc := (subdomainBasicOutput_comp_eq_true_iff B ε a f).mp (mem_filter.mp ha).2
      refine mem_sdiff.mpr ⟨a.property, fun haC => ?_⟩
      obtain ⟨k, hk, up, hviol⟩ := hCviol a.val haC
      exact hviol (ha_acc k hk up)
    have hAcc_le : Acc.card ≤ B.card - C.card := by
      calc Acc.card = (Acc.image Subtype.val).card :=
            (card_image_of_injective Acc Subtype.val_injective).symm
        _ ≤ (B \ C).card := card_le_card hAcc_sub
        _ = B.card - C.card := card_sdiff_of_subset hCsub
    have hC_le_B : C.card ≤ B.card := card_le_card hCsub
    have hAcc_real : (Acc.card : ℝ) ≤ (B.card : ℝ) - (C.card : ℝ) := by
      have : (Acc.card : ℝ) ≤ ((B.card - C.card : ℕ) : ℝ) := by exact_mod_cast hAcc_le
      rwa [Nat.cast_sub hC_le_B] at this
    rw [hcard_sub]
    rw [div_le_iff₀ hcard_pos]
    linarith

/-- Logarithmic upper bound on `subdomainBasicQueries B ε`. -/
theorem subdomainBasicQueries_le {n : ℕ} (B : Finset (Fin n)) {ε : ℝ} (hε0 : 0 < ε) :
    (subdomainBasicQueries B ε : ℝ) ≤ 16 * (1 + Real.log (2 + ε * (B.card : ℝ))) := by
  unfold subdomainBasicQueries subdomainBasicMaxScale
  set x : ℝ := ε * (B.card : ℝ)
  have hx0 : 0 ≤ x := by positivity
  set m : ℕ := ⌈x⌉₊
  have hm_lt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have h2m_le : (2 * m : ℝ) ≤ 2 * (2 + x) := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog_nonneg : 0 ≤ Real.log (2 + x) :=
    Real.log_nonneg (by linarith)
  have hK_le : (Nat.log 2 (2 * m) : ℝ) ≤ 1 + 2 * Real.log (2 + x) := by
    by_cases h2m0 : 2 * m = 0
    · rw [h2m0, Nat.log_zero_right, Nat.cast_zero]; linarith
    · have hpow : 2 ^ Nat.log 2 (2 * m) ≤ 2 * m := Nat.pow_log_le_self 2 h2m0
      have hpow_r : ((2 : ℝ) ^ Nat.log 2 (2 * m)) ≤ 2 * (2 + x) := by
        have h1 : ((2 : ℝ) ^ Nat.log 2 (2 * m)) ≤ (2 * m : ℝ) := by exact_mod_cast hpow
        linarith
      have hmul_log : (Nat.log 2 (2 * m) : ℝ) * Real.log 2 ≤ Real.log (2 * (2 + x)) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow_r
      rw [Real.log_mul (by norm_num) (by linarith)] at hmul_log
      have hdiv : (Nat.log 2 (2 * m) : ℝ) ≤ 1 + Real.log (2 + x) / Real.log 2 := by
        have := (le_div_iff₀ hlog2_pos).mpr hmul_log
        rw [add_div, div_self hlog2_pos.ne'] at this
        exact this
      have hdiv2 : Real.log (2 + x) / Real.log 2 ≤ 2 * Real.log (2 + x) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith
      linarith
  push_cast
  linarith

/-- **Theorem 4.1** (`thm:belovs-pseudo-er-POT`, `main.tex:483-486`): For every nonempty subdomain
`B ⊆ Fin n` and every `ε ∈ (0, 1)`, there exists a nonadaptive 1-sided error basic `ε`-tester for
convexity of `f : B → ℝ` with query complexity `O(log(2 + ε |B|))`. -/
theorem thm_belovs_pseudo_er_POT :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} (B : Finset (Fin n)), B.Nonempty → ∀ (ε : ℝ),
        0 < ε → ε < 1 →
        ∃ (T : RandAlgo n) (q : ℕ),
          IsNonadaptive T q ∧
          (q : ℝ) ≤ C * (1 + Real.log (2 + ε * (B.card : ℝ))) ∧
          IsBasicTesterOn B T ε q := by
  refine ⟨16, by norm_num, fun B hB ε hε0 _ => ?_⟩
  exact ⟨subdomainBasicTester B hB ε, subdomainBasicQueries B ε,
    isNonadaptive_subdomainBasicTester B hB ε,
    subdomainBasicQueries_le B hε0,
    isBasicTesterOn_subdomainBasicTester B hB hε0⟩

/-! ### Literal Single Iteration of Algorithm 4 (`alg:pseudo-er-POT-convexity`) -/

/-- One randomized 4-query iteration of Algorithm 4 (`alg:pseudo-er-POT-convexity`,
`main.tex:513-519`): draws `(a, k, up)` uniformly from `B × Fin (K + 1) × Bool`, queries the
4-tuple `(a, a', h, h')`, and accepts iff it is convex. -/
noncomputable def subdomainSingleIter {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty)
    (ε : ℝ) : RandAlgo n := by
  classical
  let K := subdomainBasicMaxScale B ε
  have : Nonempty ({x : Fin n // x ∈ B} × Fin (K + 1) × Bool) :=
    ⟨⟨⟨hB.choose, hB.choose_spec⟩, ⟨0, Nat.zero_lt_succ _⟩, true⟩⟩
  let Q : ({x : Fin n // x ∈ B} × Fin (K + 1) × Bool) → Fin 4 → Fin n :=
    fun r => testSetTuple B r.1.val r.2.1.val r.2.2
  let output : ({x : Fin n // x ∈ B} × Fin (K + 1) × Bool) → (Fin 4 → ℝ) → Bool :=
    fun r ans => decide (isTuple4Convex (Q r) ans)
  exact nonadaptiveAlgo (Cslib.ProbComp.uniform ({x : Fin n // x ∈ B} × Fin (K + 1) × Bool))
    Q output

/-- `subdomainSingleIter` is nonadaptive with 4 queries. -/
theorem isNonadaptive_subdomainSingleIter {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty) (ε : ℝ) :
    IsNonadaptive (subdomainSingleIter B hB ε) 4 := by
  classical
  unfold subdomainSingleIter
  exact isNonadaptive_nonadaptiveAlgo _ _ _

/-- Completeness of Algorithm 4 (`main.tex:695`): every function convex on `B` is accepted with
probability `1`. -/
theorem subdomainSingleIter_accept_convex {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty) (ε : ℝ)
    {f : Fin n → ℝ} (hcv : IsConvexOn B f) :
    acceptProb (subdomainSingleIter B hB ε) f = 1 := by
  classical
  let K := subdomainBasicMaxScale B ε
  have : Nonempty ({x : Fin n // x ∈ B} × Fin (K + 1) × Bool) :=
    ⟨⟨⟨hB.choose, hB.choose_spec⟩, ⟨0, Nat.zero_lt_succ _⟩, true⟩⟩
  unfold subdomainSingleIter
  rw [acceptProb_nonadaptiveAlgo_uniform]
  have hall : Finset.univ.filter (fun r : {x : Fin n // x ∈ B} × Fin (K + 1) × Bool =>
      decide (isTuple4Convex (testSetTuple B r.1.val r.2.1.val r.2.2)
        (f ∘ testSetTuple B r.1.val r.2.1.val r.2.2)) = true) = Finset.univ := by
    ext r
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, iff_true,
      isTuple4Convex_comp_iff, ← testSet_eq_image]
    exact hcv.mono (testSet_subset r.1.property r.2.1.val r.2.2)
  rw [hall, card_univ]
  have hpos : (0 : ℝ) < (Fintype.card ({x : Fin n // x ∈ B} × Fin (K + 1) × Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  exact div_self hpos.ne'

/-- Single-iteration soundness of Algorithm 4 (`main.tex:709`): every `ε`-far function on `B` is
rejected by a single 4-query iteration of Algorithm 4 with probability at least
`ε / (2 * (subdomainBasicMaxScale B ε + 1))`. -/
theorem subdomainSingleIter_reject_far {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty) {ε : ℝ}
    (hε0 : 0 < ε) {f : Fin n → ℝ} (hfar : IsFarFromConvexOn B f ε) :
    acceptProb (subdomainSingleIter B hB ε) f ≤
      1 - ε / (2 * ((subdomainBasicMaxScale B ε + 1 : ℕ) : ℝ)) := by
  classical
  let K := subdomainBasicMaxScale B ε
  have : Nonempty ({x : Fin n // x ∈ B} × Fin (K + 1) × Bool) :=
    ⟨⟨⟨hB.choose, hB.choose_spec⟩, ⟨0, Nat.zero_lt_succ _⟩, true⟩⟩
  obtain ⟨C, hCsub, hCcard, hCviol⟩ := exists_violating_roots hB hε0 hfar
  unfold subdomainSingleIter
  rw [acceptProb_nonadaptiveAlgo_uniform]
  let R := {x : Fin n // x ∈ B} × Fin (K + 1) × Bool
  let Acc := Finset.univ.filter (fun r : R =>
    decide (isTuple4Convex (testSetTuple B r.1.val r.2.1.val r.2.2)
      (f ∘ testSetTuple B r.1.val r.2.1.val r.2.2)) = true)
  let Rej := Finset.univ.filter (fun r : R =>
    decide (isTuple4Convex (testSetTuple B r.1.val r.2.1.val r.2.2)
      (f ∘ testSetTuple B r.1.val r.2.1.val r.2.2)) = false)
  -- For each `a ∈ C`, choose one violating `(k, up)` witness.
  let witness : {a : Fin n // a ∈ C} → R := fun a =>
    let hex := hCviol a.val a.property
    let k := hex.choose
    let hk := hex.choose_spec.1
    let up := hex.choose_spec.2.choose
    ⟨⟨a.val, hCsub a.property⟩, ⟨k, by omega⟩, up⟩
  have hwinj : Function.Injective witness := by
    intro a b hab
    exact Subtype.ext (congrArg (fun r : R => r.1.val) hab)
  have hw_rej : ∀ a : {a : Fin n // a ∈ C}, witness a ∈ Rej := by
    intro a
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [decide_eq_false_iff_not, isTuple4Convex_comp_iff, ← testSet_eq_image]
    exact (hCviol a.val a.property).choose_spec.2.choose_spec
  have hC_le_Rej : C.card ≤ Rej.card := by
    calc C.card = Fintype.card {a : Fin n // a ∈ C} := (Fintype.card_coe C).symm
      _ = (Finset.univ.image witness).card := by
          rw [card_image_of_injective _ hwinj, card_univ]
      _ ≤ Rej.card := card_le_card (fun r hr => by
          obtain ⟨a, _, rfl⟩ := mem_image.mp hr; exact hw_rej a)
  have hAcc_Rej : Acc.card + Rej.card = Fintype.card R := by
    have hdisj : Disjoint Acc Rej := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have h1 := (mem_filter.mp hr1).2
      have h2 := (mem_filter.mp hr2).2
      rw [h1] at h2; cases h2
    have hunion : Acc ∪ Rej = Finset.univ := by
      ext r
      simp only [Acc, Rej, mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases decide (isTuple4Convex (testSetTuple B r.1.val r.2.1.val r.2.2)
        (f ∘ testSetTuple B r.1.val r.2.1.val r.2.2)) <;> simp
    rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  have hcardR : Fintype.card R = B.card * (2 * (K + 1)) := by
    dsimp only [R]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_bool]
    ring
  have hcardR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hK_pos : (0 : ℝ) < (2 * ((K + 1 : ℕ) : ℝ)) := by positivity
  have hAcc_r : (Acc.card : ℝ) + (Rej.card : ℝ) = (Fintype.card R : ℝ) := by
    exact_mod_cast hAcc_Rej
  have hRej_r : (C.card : ℝ) ≤ (Rej.card : ℝ) := by exact_mod_cast hC_le_Rej
  have hcardR_r : (Fintype.card R : ℝ) = (B.card : ℝ) * (2 * ((K + 1 : ℕ) : ℝ)) := by
    have : (Fintype.card R : ℝ) = ((B.card * (2 * (K + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hcardR
    rw [this]; push_cast; ring
  rw [div_le_iff₀ hcardR_pos]
  have hdiv_eq : ε / (2 * ((K + 1 : ℕ) : ℝ)) * (Fintype.card R : ℝ) = ε * (B.card : ℝ) := by
    rw [hcardR_r]
    field_simp [hK_pos.ne']
  linarith

end Papers.arxiv_2110_13012
