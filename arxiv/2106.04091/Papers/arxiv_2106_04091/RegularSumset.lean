module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagannath Bhanja, "A Note on Sumsets and
   Restricted Sumsets", arXiv:2106.04091v1, https://arxiv.org/abs/2106.04091v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04091.Defs
public import Papers.arxiv_2106_04091.Progressions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular Sumsets for Positive, Nonnegative, Negative, and Nonpositive Sets (`arXiv:2106.04091`)

Formalizes the regular-sumset decomposition `regPart`, the optimal lower bound and inverse
characterization for positive integer sets `A` and positive coefficient sets `H`, the remark for
nonnegative `A` containing `0`, and the corresponding negative and nonpositive reductions.

## Main declarations

* `regPart`: the block decomposition $S_1 = h_1 A$ and
  $S_i = (h_i - h_{i-1}) A + h_{i-1} a_k$ ($2 \le i \le r$).
* `sumset_thm_lower_bound`, `sumset_thm_optimal`: optimal lower bound $|HA| \ge h_r(k - 1) + r$.
* `setSumset_eq_max'_nsmul_of_zero_mem`, `sumset_zero_mem_lower_bound`,
  `sumset_nonneg_zero_mem_optimal`: optimal lower bound $|HA| \ge h_r(k - 1) + 1$ when $0 \in A$.
* `sumset_inverse_thm`, `sumset_inverse_thm_isArithProgression`: inverse characterization of
  extremal pairs $(H, A)$.
* `sumset_neg_lower_bound`, `sumset_neg_inverse_thm`, `sumset_nonpos_zero_mem_optimal`,
  `exists_sumset_inverse_nontrivial_witness`: negative/nonpositive counterparts and nontrivial
  extremal witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.04091`):
* Section `\label{sec2}` (`main.tex:131-201`): `\label{sumset-thm}`, `\label{sumset-eqn1}`,
  `\label{set1}`, `\label{seti}`, `\label{sumset-eqn2}`, remark (`main.tex:163-165`),
  `\label{sumset-inverse-thm}`, and `\label{sumset-eqn3}`.
* Section `\label{sec1}` (`main.tex:119-124`): negative and nonpositive reductions via `-A`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2106_04091

/-! ### Helper arithmetic and pointwise-sumset lemmas -/

section Helpers

private lemma nsmul_mem_nsmul_finset {A : Finset ℤ} {a : ℤ} (ha : a ∈ A) :
    ∀ n : ℕ, (n : ℤ) * a ∈ n • A
  | 0 => by simp
  | n + 1 => by
    rw [succ_nsmul, show ((n + 1 : ℕ) : ℤ) * a = (n : ℤ) * a + a by push_cast; ring]
    exact Finset.add_mem_add (nsmul_mem_nsmul_finset ha n) ha

private lemma add_mem_add_nsmul {A : Finset ℤ} {x y : ℤ} {m : ℕ} (hx : x ∈ m • A) :
    ∀ {n : ℕ}, y ∈ n • A → x + y ∈ (m + n) • A
  | 0, hy => by rw [zero_nsmul, Finset.mem_zero] at hy; subst hy; simpa using hx
  | n + 1, hy => by
    rw [succ_nsmul] at hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hy
    rw [show m + (n + 1) = (m + n) + 1 by omega, succ_nsmul,
      show x + (u + v) = (x + u) + v by ring]
    exact Finset.add_mem_add (add_mem_add_nsmul hx hu) hv

private lemma min'_image_add {S : Finset ℤ} (hS : S.Nonempty) (c : ℤ) :
    (S.image (· + c)).min' (hS.image _) = S.min' hS + c := by
  refine le_antisymm (Finset.min'_le (S.image (· + c)) _
    (Finset.mem_image_of_mem (· + c) (Finset.min'_mem S hS)))
    (Finset.le_min' _ _ _ fun x hx ↦ ?_)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact add_le_add_left (Finset.min'_le _ _ hy) c

private lemma max'_image_add {S : Finset ℤ} (hS : S.Nonempty) (c : ℤ) :
    (S.image (· + c)).max' (hS.image _) = S.max' hS + c := by
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
    (Finset.le_max' (S.image (· + c)) _
      (Finset.mem_image_of_mem (· + c) (Finset.max'_mem S hS)))
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact add_le_add_left (Finset.le_max' _ _ hy) c

private lemma sum_seqNat_sub {H : Finset ℕ} (hH : H.Nonempty) :
    ∑ i ∈ Finset.Icc 1 H.card, (seqNat H i - seqNat H (i - 1)) = H.max' hH := by
  have hprefix : ∀ n : ℕ, n ≤ H.card →
      ∑ i ∈ Finset.Icc 1 n, (seqNat H i - seqNat H (i - 1)) = seqNat H n := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp
      · have hle := seqNat_mono hmpos (by omega : m ≤ m + 1) hn; omega
  simpa [seqNat_card_eq_max' hH] using hprefix H.card le_rfl

end Helpers

/-! ### Paper decomposition `regPart` -/

section RegPart

/-- The `i`-th block `S_i` in the decomposition of `H.setSumset A`, namely `S_1 = h_1 • A` and
`S_i = (h_i - h_{i-1}) • A + h_{i-1} * max(A)` for `i ≥ 2`. -/
def regPart (H : Finset ℕ) (A : Finset ℤ) (hA : A.Nonempty) (i : ℕ) : Finset ℤ :=
  if i = 1 then (seqNat H 1) • A
  else ((seqNat H i - seqNat H (i - 1)) • A).image
    (· + (seqNat H (i - 1) : ℤ) * A.max' hA)

lemma regPart_def (H : Finset ℕ) (A : Finset ℤ) (hA : A.Nonempty) (i : ℕ) :
    regPart H A hA i =
      if i = 1 then (seqNat H 1) • A
      else ((seqNat H i - seqNat H (i - 1)) • A).image
        (· + (seqNat H (i - 1) : ℤ) * A.max' hA) := by
  rw [regPart]

@[simp]
lemma regPart_one (H : Finset ℕ) (A : Finset ℤ) (hA : A.Nonempty) :
    regPart H A hA 1 = (seqNat H 1) • A := by
  simp [regPart_def]

lemma regPart_of_two_le (H : Finset ℕ) (A : Finset ℤ) (hA : A.Nonempty) {i : ℕ} (hi : 2 ≤ i) :
    regPart H A hA i =
      ((seqNat H i - seqNat H (i - 1)) • A).image
        (· + (seqNat H (i - 1) : ℤ) * A.max' hA) := by
  rw [regPart_def, ite_eq_right_iff.mpr fun h ↦ by omega]

lemma regPart_nonempty (H : Finset ℕ) {A : Finset ℤ} (hA : A.Nonempty) (i : ℕ) :
    (regPart H A hA i).Nonempty := by
  rcases eq_or_ne i 1 with rfl | hi
  · rw [regPart_one]
    exact hA.nsmul
  · rw [regPart_def, ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
    exact hA.nsmul.image _

lemma regPart_subset_nsmul {H : Finset ℕ} {A : Finset ℤ} (hA : A.Nonempty) {i : ℕ} (hi1 : 1 ≤ i)
    (hiH : i ≤ H.card) : regPart H A hA i ⊆ (seqNat H i) • A := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · rw [regPart_one]
  · rw [regPart_of_two_le H A hA hi2]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hle : seqNat H (i - 1) ≤ seqNat H i := seqNat_mono (by omega) (by omega) hiH
    have hmax : (seqNat H (i - 1) : ℤ) * A.max' hA ∈ seqNat H (i - 1) • A :=
      nsmul_mem_nsmul_finset (Finset.max'_mem A hA) (seqNat H (i - 1))
    have hsum := add_mem_add_nsmul hy hmax
    rwa [Nat.sub_add_cancel hle] at hsum

lemma regPart_subset {H : Finset ℕ} {A : Finset ℤ} (hA : A.Nonempty) {i : ℕ} (hi1 : 1 ≤ i)
    (hiH : i ≤ H.card) : regPart H A hA i ⊆ H.setSumset A := by
  intro x hx
  exact Finset.mem_setSumset.mpr
    ⟨seqNat H i, seqNat_mem hi1 hiH, regPart_subset_nsmul hA hi1 hiH hx⟩

lemma min'_regPart {H : Finset ℕ} {A : Finset ℤ} (hA : A.Nonempty) {i : ℕ} (hi1 : 1 ≤ i) :
    (regPart H A hA i).min' (regPart_nonempty H hA i) =
      ((seqNat H i - seqNat H (i - 1) : ℕ) : ℤ) * A.min' hA +
        (seqNat H (i - 1) : ℤ) * A.max' hA := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · simp only [regPart_one, Nat.sub_self, seqNat_zero, Nat.sub_zero, CharP.cast_eq_zero,
      zero_mul, add_zero]
    rw [Finset.min'_nsmul hA, nsmul_eq_mul]
  · simp only [regPart_of_two_le H A hA hi2]
    rw [min'_image_add hA.nsmul, Finset.min'_nsmul hA, nsmul_eq_mul]

lemma max'_regPart {H : Finset ℕ} {A : Finset ℤ} (hA : A.Nonempty) {i : ℕ} (hi1 : 1 ≤ i)
    (hiH : i ≤ H.card) :
    (regPart H A hA i).max' (regPart_nonempty H hA i) = (seqNat H i : ℤ) * A.max' hA := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · simp [regPart_one, Finset.max'_nsmul hA]
  · simp only [regPart_of_two_le H A hA hi2]
    rw [max'_image_add hA.nsmul, Finset.max'_nsmul hA, nsmul_eq_mul]
    have hle : seqNat H (i - 1) ≤ seqNat H i := seqNat_mono (by omega) (by omega) hiH
    have hsub : ((seqNat H i - seqNat H (i - 1) : ℕ) : ℤ) =
        (seqNat H i : ℤ) - (seqNat H (i - 1) : ℤ) := by
      zify [hle]
    rw [hsub]
    ring

lemma max'_regPart_lt_min'_regPart_succ {H : Finset ℕ} {A : Finset ℤ} (hA : A.Nonempty)
    (hApos : ∀ a ∈ A, 0 < a) {i : ℕ} (hi1 : 1 ≤ i) (hiH : i + 1 ≤ H.card) :
    (regPart H A hA i).max' (regPart_nonempty H hA i) <
      (regPart H A hA (i + 1)).min' (regPart_nonempty H hA (i + 1)) := by
  rw [max'_regPart hA hi1 (by omega), min'_regPart hA (by omega)]
  simp only [Nat.add_sub_cancel]
  have hlt : seqNat H i < seqNat H (i + 1) := seqNat_strictMono hi1 (by omega) hiH
  have hdiff : (0 : ℤ) < ((seqNat H (i + 1) - seqNat H i : ℕ) : ℤ) :=
    Int.natCast_pos.mpr (by omega)
  have hamin : 0 < A.min' hA := hApos _ (Finset.min'_mem _ hA)
  have hpos := mul_pos hdiff hamin
  linarith

lemma max'_regPart_lt_min'_regPart_of_lt {H : Finset ℕ} {A : Finset ℤ} (hA : A.Nonempty)
    (hApos : ∀ a ∈ A, 0 < a) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjH : j ≤ H.card) :
    (regPart H A hA i).max' (regPart_nonempty H hA i) <
      (regPart H A hA j).min' (regPart_nonempty H hA j) := by
  rw [max'_regPart hA hi1 (by omega), min'_regPart hA (by omega)]
  have hle : seqNat H i ≤ seqNat H (j - 1) := seqNat_mono hi1 (by omega) (by omega)
  have hlt : seqNat H (j - 1) < seqNat H j := seqNat_strictMono (by omega) (by omega) hjH
  have hamax : 0 < A.max' hA := hApos _ (Finset.max'_mem _ hA)
  have hamin : 0 < A.min' hA := hApos _ (Finset.min'_mem _ hA)
  have hmul_le : (seqNat H i : ℤ) * A.max' hA ≤ (seqNat H (j - 1) : ℤ) * A.max' hA :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hle) hamax.le
  have hdiff : (0 : ℤ) < ((seqNat H j - seqNat H (j - 1) : ℕ) : ℤ) :=
    Int.natCast_pos.mpr (by omega)
  have hpos := mul_pos hdiff hamin
  linarith

lemma pairwiseDisjoint_regPart {H : Finset ℕ} {A : Finset ℤ} (hA : A.Nonempty)
    (hApos : ∀ a ∈ A, 0 < a) :
    (Finset.Icc 1 H.card : Set ℕ).PairwiseDisjoint (regPart H A hA) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
  change Disjoint (regPart H A hA i) (regPart H A hA j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 := Finset.le_max' _ _ hxi
    have h2 := Finset.min'_le _ _ hxj
    have h3 := max'_regPart_lt_min'_regPart_of_lt hA hApos hi.1 hlt hj.2; omega
  · have h1 := Finset.le_max' _ _ hxj
    have h2 := Finset.min'_le _ _ hxi
    have h3 := max'_regPart_lt_min'_regPart_of_lt hA hApos hj.1 hgt hi.2; omega

lemma card_regPart_ge {H : Finset ℕ} {A : Finset ℤ} (hA : A.Nonempty)
    {i : ℕ} (hi1 : 1 ≤ i) :
    (seqNat H i - seqNat H (i - 1)) * (A.card - 1) + 1 ≤ (regPart H A hA i).card := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · rw [regPart_one]; simpa using theoremI_direct hA (seqNat H 1)
  · rw [regPart_of_two_le H A hA hi2,
      Finset.card_image_of_injective _ (fun x y h ↦ by linarith)]
    exact theoremI_direct hA (seqNat H i - seqNat H (i - 1))

lemma sum_card_regPart_ge {H : Finset ℕ} (hH : H.Nonempty) {A : Finset ℤ} (hA : A.Nonempty) :
    H.max' hH * (A.card - 1) + H.card ≤
      ∑ i ∈ Finset.Icc 1 H.card, (regPart H A hA i).card := by
  have hsum_le :
      ∑ i ∈ Finset.Icc 1 H.card, ((seqNat H i - seqNat H (i - 1)) * (A.card - 1) + 1) ≤
        ∑ i ∈ Finset.Icc 1 H.card, (regPart H A hA i).card :=
    Finset.sum_le_sum fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; exact card_regPart_ge hA hi.1
  have hsum_eq :
      ∑ i ∈ Finset.Icc 1 H.card, ((seqNat H i - seqNat H (i - 1)) * (A.card - 1) + 1) =
        H.max' hH * (A.card - 1) + H.card := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_seqNat_sub hH]; simp
  linarith

end RegPart

/-! ### Lower bound and optimality for positive sets -/

section PositiveBound

/-- Optimal lower bound `|HA| ≥ max(H) * (|A| - 1) + |H|` for a nonempty positive integer set
`A` and any nonempty finite set `H : Finset ℕ` (generalizing the `∀ h ∈ H, 0 < h` hypothesis). -/
theorem sumset_thm_lower_bound {A : Finset ℤ} (hA : A.Nonempty) (hApos : ∀ a ∈ A, 0 < a)
    {H : Finset ℕ} (hH : H.Nonempty) :
    H.max' hH * (A.card - 1) + H.card ≤ (H.setSumset A).card := by
  have hsub : (Finset.Icc 1 H.card).biUnion (regPart H A hA) ⊆ H.setSumset A := by
    refine Finset.biUnion_subset.mpr fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact regPart_subset hA hi.1 hi.2
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_biUnion (pairwiseDisjoint_regPart hA hApos)] at hcard_le
  exact (sum_card_regPart_ge hH hA).trans hcard_le

/-- The lower bound `max(H) * (|A| - 1) + |H|` is attained by `A = [1, k]` and `H = [1, r]`. -/
theorem sumset_thm_optimal {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    let A := Finset.Icc (1 : ℤ) k
    let H := Finset.Icc 1 r
    A.Nonempty ∧ (∀ a ∈ A, 0 < a) ∧ A.card = k ∧ H.Nonempty ∧ (∀ h ∈ H, 0 < h) ∧
      H.card = r ∧ H.max' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩) = r ∧
      H.setSumset A = Finset.Icc (1 : ℤ) (r * k) ∧
      (H.setSumset A).card =
        H.max' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩) * (A.card - 1) + H.card := by
  intro A H
  have hAne : A.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hApos : ∀ a ∈ A, 0 < a := fun a ha ↦ by have := (Finset.mem_Icc.mp ha).1; omega
  have hAcard : A.card = k := by simp only [A, Int.card_Icc]; omega
  have hHne : H.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
  have hHpos : ∀ h ∈ H, 0 < h := fun h hh ↦ (Finset.mem_Icc.mp hh).1
  have hHcard : H.card = r := by simp only [H, Nat.card_Icc]; omega
  have hHmax : H.max' hHne = r := le_antisymm
    (Finset.max'_le _ _ _ fun h hh ↦ (Finset.mem_Icc.mp hh).2)
    (Finset.le_max' _ _ (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩))
  have hsum_eq : H.setSumset A = Finset.Icc (1 : ℤ) (r * k) := by
    ext x
    rw [Finset.mem_setSumset]
    simp only [H, A, Finset.mem_Icc]
    constructor
    · rintro ⟨h, ⟨hh1, hhr⟩, hx⟩
      rw [nsmul_Icc_int hh1 (by omega : (1 : ℤ) ≤ k), Finset.mem_Icc] at hx
      have hmul : (h : ℤ) * (k : ℤ) ≤ (r : ℤ) * (k : ℤ) :=
        mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hhr) (Int.natCast_nonneg k)
      omega
    · rintro ⟨hx1, hxr⟩
      have hxto : 1 ≤ x.toNat := by omega
      refine ⟨min r x.toNat, ⟨Nat.le_min.mpr ⟨hr, hxto⟩, Nat.min_le_left _ _⟩, ?_⟩
      rw [nsmul_Icc_int (Nat.le_min.mpr ⟨hr, hxto⟩) (by omega : (1 : ℤ) ≤ k),
        Finset.mem_Icc, mul_one]
      refine ⟨by have : min r x.toNat ≤ x.toNat := Nat.min_le_right _ _; omega, ?_⟩
      rcases le_or_gt x.toNat r with hxr' | hrx
      · rw [min_eq_right hxr', show (x.toNat : ℤ) = x by omega]
        nlinarith [show (1 : ℤ) ≤ (k : ℤ) by omega]
      · rw [min_eq_left hrx.le]; exact hxr
  have hcard_eq : (H.setSumset A).card = H.max' hHne * (A.card - 1) + H.card := by
    rw [hsum_eq, Int.card_Icc, hHmax, hAcard, hHcard]
    have htoNat : ((r : ℤ) * (k : ℤ) + 1 - 1).toNat = r * k := by
      rw [show (r : ℤ) * (k : ℤ) + 1 - 1 = ((r * k : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]
    rw [htoNat]
    have : r * (k - 1) + r = r * k := by zify [hk]; ring
    omega
  exact ⟨hAne, hApos, hAcard, hHne, hHpos, hHcard, hHmax, hsum_eq, hcard_eq⟩

end PositiveBound

/-! ### Nonnegative sets containing `0` -/

section NonnegZeroMem

/-- When `0 ∈ A`, `H.setSumset A = (H.max' hH) • A`. -/
lemma setSumset_eq_max'_nsmul_of_zero_mem {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) {H : Finset ℕ}
    (hH : H.Nonempty) : H.setSumset A = H.max' hH • A := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨h, hh, hxh⟩ := Finset.mem_setSumset.mp hx
    have hzero : (0 : ℤ) ∈ (H.max' hH - h) • A := by
      simpa using nsmul_mem_nsmul_finset h0 (H.max' hH - h)
    have hadd := add_mem_add_nsmul hxh hzero
    rwa [add_zero, Nat.add_sub_of_le (Finset.le_max' _ _ hh)] at hadd
  · intro x hx
    exact Finset.mem_setSumset.mpr ⟨H.max' hH, Finset.max'_mem _ hH, hx⟩

/-- Optimal lower bound `|HA| ≥ max(H) * (|A| - 1) + 1` for any `A : Finset ℤ` with `0 ∈ A`
and nonempty `H : Finset ℕ` (generalizing the nonnegativity assumption). -/
theorem sumset_zero_mem_lower_bound {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) {H : Finset ℕ}
    (hH : H.Nonempty) :
    H.max' hH * (A.card - 1) + 1 ≤ (H.setSumset A).card := by
  rw [setSumset_eq_max'_nsmul_of_zero_mem h0 hH]
  exact Finset.card_nsmul_ge_of_nonempty ⟨0, h0⟩ (H.max' hH)

/-- The lower bound `max(H) * (|A| - 1) + 1` is attained by `A = [0, k - 1]` and `H = [1, r]`. -/
theorem sumset_nonneg_zero_mem_optimal {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    let A := Finset.Icc (0 : ℤ) ((k : ℤ) - 1)
    let H := Finset.Icc 1 r
    (0 : ℤ) ∈ A ∧ (∀ a ∈ A, 0 ≤ a) ∧ A.card = k ∧ H.Nonempty ∧ (∀ h ∈ H, 0 < h) ∧
      H.card = r ∧ H.setSumset A = Finset.Icc (0 : ℤ) ((r : ℤ) * ((k : ℤ) - 1)) ∧
      (H.setSumset A).card =
        H.max' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩) * (A.card - 1) + 1 := by
  intro A H
  have h0 : (0 : ℤ) ∈ A := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hAnonneg : ∀ a ∈ A, 0 ≤ a := fun a ha ↦ (Finset.mem_Icc.mp ha).1
  have hAcard : A.card = k := by simp only [A, Int.card_Icc]; omega
  have hHne : H.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
  have hHpos : ∀ h ∈ H, 0 < h := fun h hh ↦ (Finset.mem_Icc.mp hh).1
  have hHcard : H.card = r := by simp only [H, Nat.card_Icc]; omega
  have hHmax : H.max' hHne = r := le_antisymm
    (Finset.max'_le _ _ _ fun h hh ↦ (Finset.mem_Icc.mp hh).2)
    (Finset.le_max' _ _ (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩))
  have hsum_eq : H.setSumset A = Finset.Icc (0 : ℤ) ((r : ℤ) * ((k : ℤ) - 1)) := by
    rw [setSumset_eq_max'_nsmul_of_zero_mem h0 hHne, hHmax]
    simpa using nsmul_Icc_int hr (by omega : (0 : ℤ) ≤ (k : ℤ) - 1)
  have hcard_eq : (H.setSumset A).card = H.max' hHne * (A.card - 1) + 1 := by
    rw [hsum_eq, Int.card_Icc, hHmax, hAcard]
    rw [show (r : ℤ) * ((k : ℤ) - 1) + 1 - 0 = ((r * (k - 1) + 1 : ℕ) : ℤ) by zify [hk]; ring,
      Int.toNat_natCast]
  exact ⟨h0, hAnonneg, hAcard, hHne, hHpos, hHcard, hsum_eq, hcard_eq⟩

end NonnegZeroMem

/-! ### Inverse theorem for positive sets -/

section InverseTheorem

private lemma mem_nsmul_gt_imp_eq {A : Finset ℤ} (hA2 : 2 ≤ A.card) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {y : ℤ}, y ∈ m • A →
      seqInt A (A.card - 1) + ((m - 1 : ℕ) : ℤ) * A.max' (Finset.card_pos.mp (by omega)) < y →
        y = (m : ℤ) * A.max' (Finset.card_pos.mp (by omega)) := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    intro y hy hgt
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [zero_add, one_nsmul, Nat.sub_self, CharP.cast_eq_zero, zero_mul, add_zero,
        Nat.cast_one, one_mul] at hy hgt ⊢
      obtain ⟨j, hj, rfl⟩ := mem_iff_exists_seqInt.mp hy
      rw [Finset.mem_Icc] at hj
      rcases eq_or_lt_of_le hj.2 with rfl | hjlt
      · exact seqInt_card_eq_max' hA
      · have hle : seqInt A j ≤ seqInt A (A.card - 1) :=
          seqInt_mono hj.1 (by omega) (by omega)
        linarith
    · rw [succ_nsmul] at hy
      obtain ⟨u, hu, b, hb, rfl⟩ := Finset.mem_add.mp hy
      have hu_le : u ≤ (n : ℤ) * A.max' hA := by
        have h := Finset.le_max' (n • A) u hu
        rwa [Finset.max'_nsmul hA, nsmul_eq_mul] at h
      have hb_le : b ≤ A.max' hA := Finset.le_max' A b hb
      rcases eq_or_lt_of_le hb_le with rfl | hblt
      · have hgt' : seqInt A (A.card - 1) + ((n - 1 : ℕ) : ℤ) * A.max' hA < u := by
          have hcast : ((n : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) + 1 := by zify [hn]; ring
          simp only [Nat.add_sub_cancel] at hgt
          rw [hcast] at hgt
          linarith
        rw [ih hn hu hgt']; push_cast; ring
      · obtain ⟨j, hj, rfl⟩ := mem_iff_exists_seqInt.mp hb
        rw [Finset.mem_Icc] at hj
        have hjlt : j < A.card := by
          by_contra hge
          have hjeq : j = A.card := by omega
          subst hjeq
          exact hblt.ne (seqInt_card_eq_max' hA)
        have hle : seqInt A j ≤ seqInt A (A.card - 1) :=
          seqInt_mono hj.1 (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hgt
        linarith

private lemma mem_regPart_gt_imp_eq {H : Finset ℕ} (hHpos : ∀ h ∈ H, 0 < h) {A : Finset ℤ}
    (hA2 : 2 ≤ A.card) {i : ℕ} (hi1 : 1 ≤ i) (hiH : i ≤ H.card) {y : ℤ}
    (hy : y ∈ regPart H A (Finset.card_pos.mp (by omega)) i)
    (hgt : seqInt A (A.card - 1) +
      ((seqNat H i - 1 : ℕ) : ℤ) * A.max' (Finset.card_pos.mp (by omega)) < y) :
    y = (seqNat H i : ℤ) * A.max' (Finset.card_pos.mp (by omega)) := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hhi : 1 ≤ seqNat H i := seqNat_pos_of_forall_pos hHpos hi1 hiH
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · rw [regPart_one] at hy
    exact mem_nsmul_gt_imp_eq hA2 hhi hy hgt
  · rw [regPart_of_two_le H A hA hi2] at hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    have hlt : seqNat H (i - 1) < seqNat H i := seqNat_strictMono (by omega) (by omega) hiH
    have hm : 1 ≤ seqNat H i - seqNat H (i - 1) := by omega
    have hsub1 : ((seqNat H i - seqNat H (i - 1) - 1 : ℕ) : ℤ) + (seqNat H (i - 1) : ℤ) =
        ((seqNat H i - 1 : ℕ) : ℤ) := by
      zify [hm, hlt.le, hhi]; ring
    have hgt' : seqInt A (A.card - 1) +
        ((seqNat H i - seqNat H (i - 1) - 1 : ℕ) : ℤ) * A.max' hA < w := by
      rw [← hsub1] at hgt; linarith
    have hw_eq := mem_nsmul_gt_imp_eq hA2 hm hw hgt'
    have hsub2 : ((seqNat H i - seqNat H (i - 1) : ℕ) : ℤ) + (seqNat H (i - 1) : ℤ) =
        (seqNat H i : ℤ) := by
      zify [hlt.le]; ring
    rw [← hsub2, add_mul, hw_eq]

private lemma isArithProgression_of_sumset_eq {A : Finset ℤ} (hA2 : 2 ≤ A.card)
    (hApos : ∀ a ∈ A, 0 < a) {H : Finset ℕ} (hH2 : 2 ≤ H.card) (hHpos : ∀ h ∈ H, 0 < h)
    (hU : (Finset.Icc 1 H.card).biUnion (regPart H A (Finset.card_pos.mp (by omega))) =
      H.setSumset A)
    (hcard1 : (regPart H A (Finset.card_pos.mp (by omega)) 1).card =
      seqNat H 1 * (A.card - 1) + 1) :
    A.IsArithProgression := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hh1 : 1 ≤ seqNat H 1 := seqNat_pos_of_forall_pos hHpos (by decide) (by omega)
  rcases eq_or_lt_of_le hh1 with hh1_eq | hh1_gt
  · have hS1 : regPart H A hA 1 = A := by rw [regPart_one, ← hh1_eq, one_nsmul]
    set a₁ : ℤ := seqInt A 1
    set h₂ : ℕ := seqNat H 2
    have ha₁_pos : 0 < a₁ := seqInt_pos_of_forall_pos hApos (by decide) (by omega)
    have hh₂_gt : 1 < h₂ := by
      have := seqNat_strictMono (by decide : 0 < 1) (by decide : 1 < 2) hH2; omega
    set S_img : Finset ℤ :=
      (Finset.Icc 1 (A.card - 1)).image (fun j ↦ ((h₂ - 1 : ℕ) : ℤ) * a₁ + seqInt A j)
    set S : Finset ℤ := insert a₁ S_img
    have hS_sub_sumset : S ⊆ H.setSumset A := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · refine Finset.mem_setSumset.mpr ⟨seqNat H 1, seqNat_mem (by decide) (by omega), ?_⟩
        rw [← hh1_eq, one_nsmul]; exact seqInt_mem (by decide) (by omega)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_Icc] at hj
        have h1 := nsmul_mem_nsmul_finset
          (seqInt_mem (A := A) (i := 1) (by decide) (by omega)) (h₂ - 1)
        have h2 : seqInt A j ∈ 1 • A := by simpa using seqInt_mem hj.1 (by omega)
        have hsum := add_mem_add_nsmul h1 h2
        rw [show (h₂ - 1) + 1 = h₂ by omega] at hsum
        exact Finset.mem_setSumset.mpr
          ⟨h₂, seqNat_mem (H := H) (i := 2) (by decide) hH2, hsum⟩
    have hS_lt : ∀ x ∈ S, x < (regPart H A hA 2).min' (regPart_nonempty H hA 2) := by
      rw [min'_regPart hA (by decide)]
      simp only [Nat.reduceSub, ← hh1_eq, Nat.cast_one, one_mul]
      rw [← seqInt_one_eq_min' hA, ← seqInt_card_eq_max' hA]
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · have hlt := seqInt_strictMono (by decide : 0 < 1) (by omega : 1 < A.card) le_rfl
        have hm : (0 : ℤ) ≤ ((h₂ - 1 : ℕ) : ℤ) * a₁ := by positivity
        linarith
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_Icc] at hj
        have hlt := seqInt_strictMono hj.1 (by omega : j < A.card) le_rfl
        linarith
    have hS_sub_A : S ⊆ A := by
      intro x hx
      have hxU : x ∈ (Finset.Icc 1 H.card).biUnion (regPart H A hA) := by
        rw [hU]; exact hS_sub_sumset hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxU
      rw [Finset.mem_Icc] at hi
      rcases eq_or_lt_of_le hi.1 with rfl | hi2
      · rwa [← hS1]
      · have hle : (regPart H A hA 2).min' (regPart_nonempty H hA 2) ≤ x := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi2) with rfl | hi3
          · exact Finset.min'_le _ _ hxi
          · have h1 := max'_regPart_lt_min'_regPart_of_lt hA hApos (by decide : 1 ≤ 2) hi3 hi.2
            have h2 := Finset.min'_le _ _ (Finset.max'_mem _ (regPart_nonempty H hA 2))
            have h3 := Finset.min'_le _ _ hxi
            omega
        exact False.elim ((hS_lt x hx).not_ge hle)
    have ha₁_not_mem : a₁ ∉ S_img := by
      intro hx
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc] at hj
      have hj_pos : 0 < seqInt A j := seqInt_pos_of_forall_pos hApos hj.1 (by omega)
      have h1 : (1 : ℤ) ≤ ((h₂ - 1 : ℕ) : ℤ) := by omega
      nlinarith
    have hS_img_inj : Set.InjOn (fun j ↦ ((h₂ - 1 : ℕ) : ℤ) * a₁ + seqInt A j)
        (Finset.Icc 1 (A.card - 1) : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
      exact seqInt_injective_on_Icc A (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
        (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩) (by linarith)
    have hS_card : S.card = A.card := by
      rw [Finset.card_insert_of_notMem ha₁_not_mem,
        Finset.card_image_of_injOn hS_img_inj, Nat.card_Icc]
      omega
    have hS_eq : S = A := Finset.eq_of_subset_of_card_le hS_sub_A (by omega)
    let f : ℕ → ℤ := fun j ↦
      if j = 1 then a₁ else ((h₂ - 1 : ℕ) : ℤ) * a₁ + seqInt A (j - 1)
    have hf_mem : ∀ j ∈ Finset.Icc 1 A.card, f j ∈ A := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [← hS_eq]
      rcases eq_or_lt_of_le hj.1 with rfl | hj2
      · simp [f, S]
      · dsimp [f]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
    have hf_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → j ≤ A.card → f i < f j := by
      intro i j hi1 hij hj
      dsimp [f]
      rw [ite_eq_right_iff.mpr fun (h : j = 1) ↦ by omega]
      rcases eq_or_lt_of_le hi1 with rfl | hi2
      · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        have hj_pos := seqInt_pos_of_forall_pos hApos (by omega : 0 < j - 1) (by omega)
        have h1 : (1 : ℤ) ≤ ((h₂ - 1 : ℕ) : ℤ) := by omega
        nlinarith
      · rw [ite_eq_right_iff.mpr fun (h : i = 1) ↦ by omega]
        have hlt := seqInt_strictMono (by omega : 0 < i - 1) (by omega)
          (by omega : j - 1 ≤ A.card)
        linarith
    have hseq_eq := seqInt_unique_increasing rfl hf_mem hf_mono
    rw [isArithProgression_iff_forall_seqInt_gap_eq hA2]
    have hh₂_sub : (0 : ℤ) < ((h₂ - 1 : ℕ) : ℤ) := Int.natCast_pos.mpr (by omega)
    refine ⟨((h₂ - 1 : ℕ) : ℤ) * a₁, mul_pos hh₂_sub ha₁_pos, fun i hi ↦ ?_⟩
    rw [Finset.mem_Icc] at hi
    have hpt := hseq_eq (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    dsimp [f] at hpt
    rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hpt
    linarith
  · rw [regPart_one] at hcard1
    exact theoremI_inverse hA hh1_gt hcard1

/-- Inverse theorem for regular sumsets of positive integer sets `A` and `H`. -/
theorem sumset_inverse_thm {A : Finset ℤ} (hA2 : 2 ≤ A.card) (hApos : ∀ a ∈ A, 0 < a)
    {H : Finset ℕ} (hH2 : 2 ≤ H.card) (hHpos : ∀ h ∈ H, 0 < h)
    (heq : (H.setSumset A).card =
      H.max' (Finset.card_pos.mp (by omega)) * (A.card - 1) + H.card) :
    ∃ d : ℕ, 0 < d ∧
      H = (Finset.range H.card).image
        (fun i ↦ H.min' (Finset.card_pos.mp (by omega)) + i * d) ∧
      A = (Finset.range A.card).image
        (fun i : ℕ ↦ A.min' (Finset.card_pos.mp (by omega)) +
          (i : ℤ) * ((d : ℤ) * A.min' (Finset.card_pos.mp (by omega)))) := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hH : H.Nonempty := Finset.card_pos.mp (by omega)
  set U : Finset ℤ := (Finset.Icc 1 H.card).biUnion (regPart H A hA)
  have hU_sub : U ⊆ H.setSumset A := Finset.biUnion_subset.mpr fun i hi ↦ by
    rw [Finset.mem_Icc] at hi; exact regPart_subset hA hi.1 hi.2
  have hU_card : U.card = ∑ i ∈ Finset.Icc 1 H.card, (regPart H A hA i).card :=
    Finset.card_biUnion (pairwiseDisjoint_regPart hA hApos)
  have hU_ge := sum_card_regPart_ge hH hA
  have hU_eq : U = H.setSumset A := Finset.eq_of_subset_of_card_le hU_sub (by omega)
  have hsum_eq :
      ∑ i ∈ Finset.Icc 1 H.card, ((seqNat H i - seqNat H (i - 1)) * (A.card - 1) + 1) =
        ∑ i ∈ Finset.Icc 1 H.card, (regPart H A hA i).card := by
    have h1 :
        ∑ i ∈ Finset.Icc 1 H.card, ((seqNat H i - seqNat H (i - 1)) * (A.card - 1) + 1) =
          H.max' hH * (A.card - 1) + H.card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_seqNat_sub hH]; simp
    have hle := Finset.card_le_card hU_sub; omega
  have hcard_each : ∀ i ∈ Finset.Icc 1 H.card,
      (regPart H A hA i).card = (seqNat H i - seqNat H (i - 1)) * (A.card - 1) + 1 := by
    rw [Finset.sum_eq_sum_iff_of_le (fun i hi ↦
      card_regPart_ge hA (Finset.mem_Icc.mp hi).1)] at hsum_eq
    intro i hi; exact (hsum_eq i hi).symm
  have hcard1 : (regPart H A hA 1).card = seqNat H 1 * (A.card - 1) + 1 := by
    simpa using hcard_each 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hAP_A : A.IsArithProgression :=
    isArithProgression_of_sumset_eq hA2 hApos hH2 hHpos hU_eq hcard1
  set a₁ : ℤ := seqInt A 1
  set akm1 : ℤ := seqInt A (A.card - 1)
  set ak : ℤ := seqInt A A.card
  have ha₁_pos : 0 < a₁ := seqInt_pos_of_forall_pos hApos (by decide) (by omega)
  have hak_eq : ak = A.max' hA := seqInt_card_eq_max' hA
  have hakm1_lt : akm1 < ak := seqInt_strictMono (by omega) (by omega) le_rfl
  have hakm1_pos : 0 < akm1 := seqInt_pos_of_forall_pos hApos (by omega) (by omega)
  have hgap_rel : ∀ i ∈ Finset.Icc 1 (H.card - 1),
      ak - akm1 = ((seqNat H (i + 1) - seqNat H i : ℕ) : ℤ) * a₁ := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    set hi_val := seqNat H i
    set hip1_val := seqNat H (i + 1)
    have hhi_pos : 1 ≤ hi_val := seqNat_pos_of_forall_pos hHpos hi.1 (by omega)
    have hhi_lt : hi_val < hip1_val := seqNat_strictMono hi.1 (by omega) (by omega)
    set z : ℤ := ((hip1_val - hi_val : ℕ) : ℤ) * a₁ + akm1 + ((hi_val - 1 : ℕ) : ℤ) * ak
    have hz_mem_sumset : z ∈ H.setSumset A := by
      have h1 := nsmul_mem_nsmul_finset
        (seqInt_mem (A := A) (i := 1) (by decide) (by omega)) (hip1_val - hi_val)
      have h2 : akm1 ∈ 1 • A := by
        simpa using seqInt_mem (A := A) (i := A.card - 1) (by omega) (by omega)
      have h3 := nsmul_mem_nsmul_finset
        (seqInt_mem (A := A) (i := A.card) (by omega) le_rfl) (hi_val - 1)
      have h123 := add_mem_add_nsmul (add_mem_add_nsmul h1 h2) h3
      rw [show (hip1_val - hi_val) + 1 + (hi_val - 1) = hip1_val by omega] at h123
      exact Finset.mem_setSumset.mpr
        ⟨hip1_val, seqNat_mem (H := H) (i := i + 1) (by omega) (by omega), h123⟩
    have hz_gt : akm1 + ((hi_val - 1 : ℕ) : ℤ) * ak < z := by
      have hdiff : (0 : ℤ) < ((hip1_val - hi_val : ℕ) : ℤ) := Int.natCast_pos.mpr (by omega)
      have hpos := mul_pos hdiff ha₁_pos; linarith
    have hz_lt : z < (regPart H A hA (i + 1)).min' (regPart_nonempty H hA (i + 1)) := by
      rw [min'_regPart hA (by omega), Nat.add_sub_cancel, ← seqInt_one_eq_min' hA, ← hak_eq]
      have hcast : (hi_val : ℤ) = 1 + ((hi_val - 1 : ℕ) : ℤ) := by zify [hhi_pos]; ring
      rw [hcast]; linarith
    obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.mp (hU_eq.symm ▸ hz_mem_sumset)
    rw [Finset.mem_Icc] at hj
    have hj_eq : j = i := by
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have hmax_le : (regPart H A hA j).max' (regPart_nonempty H hA j) ≤
            ((hi_val - 1 : ℕ) : ℤ) * ak := by
          rw [max'_regPart hA hj.1 hj.2, ← hak_eq]
          have hjt : seqNat H j < hi_val := seqNat_strictMono hj.1 hlt (by omega)
          exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (by omega))
            (hakm1_pos.trans hakm1_lt).le
        have hz_le := Finset.le_max' _ _ hzj; linarith
      · rfl
      · have hle_min : (regPart H A hA (i + 1)).min' (regPart_nonempty H hA (i + 1)) ≤ z := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
          · exact Finset.min'_le _ _ hzj
          · have h1 := max'_regPart_lt_min'_regPart_of_lt hA hApos
              (by omega : 1 ≤ i + 1) hgt2 hj.2
            have h2 := Finset.min'_le _ _ (Finset.max'_mem _ (regPart_nonempty H hA (i + 1)))
            have h3 := Finset.min'_le _ _ hzj; omega
        exact False.elim (hz_lt.not_ge hle_min)
    subst hj_eq
    have hz_eq := mem_regPart_gt_imp_eq hHpos hA2 hi.1 (by omega) hzj
      (by simpa [hak_eq] using hz_gt)
    rw [← hak_eq] at hz_eq
    have hcast : (hi_val : ℤ) = 1 + ((hi_val - 1 : ℕ) : ℤ) := by zify [hhi_pos]; ring
    rw [hcast] at hz_eq; dsimp [z] at hz_eq; linarith
  obtain ⟨D, hDpos, hAgap⟩ := (isArithProgression_iff_forall_seqInt_gap_eq hA2).mp hAP_A
  have hDak : D = ak - akm1 :=
    (hAgap (A.card - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm.trans (by
      simp [ak, akm1, show A.card - 1 + 1 = A.card by omega])
  set d : ℕ := seqNat H 2 - seqNat H 1
  have hd_pos : 0 < d := by
    have := seqNat_strictMono (by decide : 0 < 1) (by decide : 1 < 2) hH2; omega
  have hD_eq : D = (d : ℤ) * a₁ :=
    hDak.trans (hgap_rel 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hHgap : ∀ i ∈ Finset.Icc 1 (H.card - 1), seqNat H (i + 1) - seqNat H i = d := fun i hi ↦ by
    have h1 := hgap_rel i hi
    rw [← hDak, hD_eq] at h1
    exact Int.ofNat.inj (mul_right_cancel₀ ha₁_pos.ne' h1.symm)
  refine ⟨d, hd_pos, (eq_image_range_iff_seqNat_gaps hH2 d hd_pos).mpr hHgap, ?_⟩
  refine (eq_image_range_iff_seqInt_gaps hA2 ((d : ℤ) * A.min' hA) ?_).mpr ?_
  · rw [← seqInt_one_eq_min' hA, ← hD_eq]; exact hDpos
  · intro i hi; rw [hAgap i hi, hD_eq]; dsimp [a₁]; rw [seqInt_one_eq_min' hA]

/-- Arithmetic-progression consequence of the inverse theorem for positive sets. -/
theorem sumset_inverse_thm_isArithProgression {A : Finset ℤ} (hA2 : 2 ≤ A.card)
    (hApos : ∀ a ∈ A, 0 < a) {H : Finset ℕ} (hH2 : 2 ≤ H.card) (hHpos : ∀ h ∈ H, 0 < h)
    (heq : (H.setSumset A).card =
      H.max' (Finset.card_pos.mp (by omega)) * (A.card - 1) + H.card) :
    H.IsArithProgression ∧ A.IsArithProgression := by
  obtain ⟨d, _, hH_eq, hA_eq⟩ := sumset_inverse_thm hA2 hApos hH2 hHpos heq
  refine ⟨?_, ?_⟩
  · simpa [smul_eq_mul, ← hH_eq] using
      Finset.isArithProgression_image_range (H.min' (Finset.card_pos.mp (by omega))) d H.card
  · simpa [nsmul_eq_mul, ← hA_eq] using
      Finset.isArithProgression_image_range (A.min' (Finset.card_pos.mp (by omega)))
        ((d : ℤ) * A.min' (Finset.card_pos.mp (by omega))) A.card

end InverseTheorem

/-! ### Negative and nonpositive reductions and nontrivial witness -/

section NegativeAndWitness

/-- Lower bound `|HA| ≥ max(H) * (|A| - 1) + |H|` for a nonempty negative integer set `A` and
any nonempty finite set `H : Finset ℕ` via `-A`. -/
theorem sumset_neg_lower_bound {A : Finset ℤ} (hA : A.Nonempty) (hAneg : ∀ a ∈ A, a < 0)
    {H : Finset ℕ} (hH : H.Nonempty) :
    H.max' hH * (A.card - 1) + H.card ≤ (H.setSumset A).card := by
  have hApos : ∀ x ∈ A.image (-·), 0 < x := fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; have := hAneg a ha; omega
  have hcardA : (A.image (-·)).card = A.card := Finset.card_image_of_injective _ neg_injective
  have hbound := sumset_thm_lower_bound (hA.image (-·)) hApos hH
  rwa [hcardA, card_setSumset_neg] at hbound

/-- Inverse theorem for negative integer sets `A` via `-A`. -/
theorem sumset_neg_inverse_thm {A : Finset ℤ} (hA2 : 2 ≤ A.card) (hAneg : ∀ a ∈ A, a < 0)
    {H : Finset ℕ} (hH2 : 2 ≤ H.card) (hHpos : ∀ h ∈ H, 0 < h)
    (heq : (H.setSumset A).card =
      H.max' (Finset.card_pos.mp (by omega)) * (A.card - 1) + H.card) :
    ∃ d : ℕ, 0 < d ∧
      H = (Finset.range H.card).image
        (fun i ↦ H.min' (Finset.card_pos.mp (by omega)) + i * d) ∧
      A = (Finset.range A.card).image
        (fun i : ℕ ↦ A.max' (Finset.card_pos.mp (by omega)) +
          (i : ℤ) * ((d : ℤ) * A.max' (Finset.card_pos.mp (by omega)))) := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hcardA : (A.image (-·)).card = A.card := Finset.card_image_of_injective _ neg_injective
  have hApos : ∀ x ∈ A.image (-·), 0 < x := fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; have := hAneg a ha; omega
  have heq' : (H.setSumset (A.image (-·))).card =
      H.max' (Finset.card_pos.mp (by omega)) * ((A.image (-·)).card - 1) + H.card := by
    rw [card_setSumset_neg, hcardA, heq]
  obtain ⟨d, hd, hH_eq, hA'_eq⟩ := sumset_inverse_thm (by omega) hApos hH2 hHpos heq'
  rw [min'_neg_finset hA, hcardA] at hA'_eq
  refine ⟨d, hd, hH_eq, ?_⟩
  simpa using neg_image_eq_of_eq_image_range hA'_eq

/-- Optimality of `sumset_zero_mem_lower_bound` for nonpositive integer sets via
`A = [-(k - 1), 0]` and `H = [1, r]`. -/
theorem sumset_nonpos_zero_mem_optimal {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    let A := Finset.Icc (-(k : ℤ) + 1) 0
    let H := Finset.Icc 1 r
    (0 : ℤ) ∈ A ∧ (∀ a ∈ A, a ≤ 0) ∧ A.card = k ∧ H.Nonempty ∧ (∀ h ∈ H, 0 < h) ∧
      H.card = r ∧ H.setSumset A = Finset.Icc (-((r : ℤ) * ((k : ℤ) - 1))) 0 ∧
      (H.setSumset A).card =
        H.max' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩) * (A.card - 1) + 1 := by
  intro A H
  let B : Finset ℤ := Finset.Icc (0 : ℤ) ((k : ℤ) - 1)
  have hopt := sumset_nonneg_zero_mem_optimal hk hr
  dsimp only at hopt
  have hAB : A = B.image (-·) := by
    ext x
    simp only [A, B, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hx; exact ⟨-x, ⟨by omega, by omega⟩, neg_neg x⟩
    · rintro ⟨b, ⟨hb1, hb2⟩, rfl⟩; omega
  have h0 : (0 : ℤ) ∈ A := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hAnonpos : ∀ a ∈ A, a ≤ 0 := fun a ha ↦ (Finset.mem_Icc.mp ha).2
  have hAcard : A.card = k := by
    rw [hAB, Finset.card_image_of_injective _ neg_injective]
    exact hopt.2.2.1
  have hsum_eq : H.setSumset A = Finset.Icc (-((r : ℤ) * ((k : ℤ) - 1))) 0 := by
    rw [hAB, setSumset_neg, hopt.2.2.2.2.2.2.1]
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; omega
    · intro hx; exact ⟨-x, ⟨by omega, by omega⟩, neg_neg x⟩
  have hcard_eq : (H.setSumset A).card =
      H.max' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩) * (A.card - 1) + 1 := by
    calc
      (H.setSumset A).card = (H.setSumset (B.image (-·))).card := by rw [hAB]
      _ = (H.setSumset B).card := card_setSumset_neg H B
      _ = H.max' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩) * (B.card - 1) + 1 :=
        hopt.2.2.2.2.2.2.2
      _ = H.max' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩) * (A.card - 1) + 1 := by
        rw [hopt.2.2.1, hAcard]
  exact ⟨h0, hAnonpos, hAcard, hopt.2.2.2.1, hopt.2.2.2.2.1, hopt.2.2.2.2.2.1, hsum_eq, hcard_eq⟩

/-- Nontrivial extremal witness `A = {2, 6, 10}` and `H = {2, 4}` satisfying `|HA| = 10` with
`1 < min(A)` and `1 < min(H)`. -/
theorem exists_sumset_inverse_nontrivial_witness :
    ∃ (A : Finset ℤ) (H : Finset ℕ) (hA : A.Nonempty) (hH : H.Nonempty),
      2 ≤ A.card ∧ (∀ a ∈ A, 0 < a) ∧ 2 ≤ H.card ∧ (∀ h ∈ H, 0 < h) ∧
        1 < A.min' hA ∧ 1 < H.min' hH ∧
        (H.setSumset A).card = H.max' hH * (A.card - 1) + H.card := by
  let A : Finset ℤ := {2, 6, 10}
  let H : Finset ℕ := {2, 4}
  have hA : A.Nonempty := ⟨2, by simp [A]⟩
  have hH : H.Nonempty := ⟨2, by simp [H]⟩
  have hsum : H.setSumset A = 2 • A ∪ 4 • A := by
    rw [show H = insert 2 {4} from rfl, Finset.setSumset_insert_left,
      Finset.setSumset_singleton_left]
  have h2A : 2 • A = A + A := two_nsmul A
  have h4A : 4 • A = A + A + A + A := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, succ_nsmul,
      show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, h2A]
  have hcard_sum : (H.setSumset A).card = 10 := by rw [hsum, h2A, h4A]; decide
  have hA_min : A.min' hA = 2 := le_antisymm (Finset.min'_le _ _ (by simp [A]))
    (Finset.le_min' _ _ _ fun a ha ↦ by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha; omega)
  have hH_min : H.min' hH = 2 := le_antisymm (Finset.min'_le _ _ (by simp [H]))
    (Finset.le_min' _ _ _ fun h hh ↦ by
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh; omega)
  have hH_max : H.max' hH = 4 := le_antisymm
    (Finset.max'_le _ _ _ fun h hh ↦ by
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh; omega)
    (Finset.le_max' _ _ (by simp [H]))
  have hA_card : A.card = 3 := by decide
  have hH_card : H.card = 2 := by decide
  refine ⟨A, H, hA, hH, by omega, by decide, by omega, by decide, by omega, by omega, ?_⟩
  rw [hcard_sum, hH_max, hA_card, hH_card]

end NegativeAndWitness

end Papers.arxiv_2106_04091
