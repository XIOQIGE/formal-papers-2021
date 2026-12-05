module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.Basic
public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Exclusion Statistics Compositions, Cluster Coefficients, and Transfer Matrices

This module defines the combinatorial and algebraic objects for `g`-exclusion statistics and
banded secular matrices in `arXiv:2110.09394v3` (`OuvryPolychronakos.tex`):

- `IsGComposition` and `gCompositions`: `g`-compositions (multicompositions) of a positive
  integer `n`, proved to coincide with `Combinatorics.posCompositions n` at `g = 2` and to have
  cardinality `g ^ (n - 1)` for all `g ≥ 2`, `n ≥ 1`.
- `clusterCoeffC`: the combinatorial cluster coefficient `c_g(l)`, together with its `g = 2`
  specialization, symmetric window-factorial form, and palindromic invariance under list reversal.
- `gSpacedTuples`, `kreftZ`, and `kreftZNested`: the `g`-exclusion `n`-body partition function in
  both `g`-spaced tuple form and nested-sum form, proved equal and satisfying the single-site
  deletion recurrence.
- `openBandedMatrixN`, `openExclusionMatrix`, `openBandedSecularMatrix`, `periodicBandedMatrix`,
  `periodicBandedSecularMatrix`, `clusterCoeffB` (``, together with `clusterCoeffB_zero`,
  `clusterCoeffB_eq_neg_one_pow_mul_logOf`, and `neg_logOf_altKreftZ_sq`), and
  `quantumExclusionHamiltonian`.

All proofs in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_09394

open Finset

/-! ### `g`-compositions (multicompositions) -/

/-- A list `l : List ℕ` is a `g`-composition of `n` if it is nonempty, starts and ends with a
positive entry, sums to `n`, and contains no `g - 1` consecutive zeroes. -/
def IsGComposition (g n : ℕ) (l : List ℕ) : Prop :=
  l ≠ [] ∧ l.head? ≠ some 0 ∧ l.getLast? ≠ some 0 ∧ l.sum = n ∧
    ∀ i, i + (g - 1) ≤ l.length → ∃ r < g - 1, l.getD (i + r) 0 ≠ 0

theorem IsGComposition_def (g n : ℕ) (l : List ℕ) :
    IsGComposition g n l ↔
      l ≠ [] ∧ l.head? ≠ some 0 ∧ l.getLast? ≠ some 0 ∧ l.sum = n ∧
        ∀ i, i + (g - 1) ≤ l.length → ∃ r < g - 1, l.getD (i + r) 0 ≠ 0 :=
  Iff.rfl

/-- Recursively inserts between `0` and `g - 2` zeroes in every internal gap of a list. -/
def insertGaps (g : ℕ) : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | [a] => {[a]}
  | a :: b :: rest =>
      (Finset.range (g - 1)).biUnion fun z ↦
        (insertGaps g (b :: rest)).image fun tail ↦ a :: List.replicate z 0 ++ tail

@[simp]
theorem insertGaps_nil (g : ℕ) : insertGaps g [] = {[]} := by rfl

@[simp]
theorem insertGaps_singleton (g a : ℕ) : insertGaps g [a] = {[a]} := by rfl

theorem insertGaps_cons_cons (g a b : ℕ) (rest : List ℕ) :
    insertGaps g (a :: b :: rest) =
      (Finset.range (g - 1)).biUnion fun z ↦
        (insertGaps g (b :: rest)).image fun tail ↦ a :: List.replicate z 0 ++ tail := by
  rfl

/-- The finset of all `g`-compositions of `n`, constructed by inserting at most `g - 2`
consecutive zeroes between adjacent parts of each positive composition of `n`. -/
def gCompositions (g n : ℕ) : Finset (List ℕ) :=
  if n = 0 then ∅ else (Combinatorics.posCompositions n).biUnion (insertGaps g)

theorem gCompositions_def (g n : ℕ) :
    gCompositions g n =
      if n = 0 then ∅ else (Combinatorics.posCompositions n).biUnion (insertGaps g) := by
  rfl

@[simp]
theorem gCompositions_zero (g : ℕ) : gCompositions g 0 = ∅ := by
  simp [gCompositions_def]

theorem gCompositions_of_pos (g : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    gCompositions g n = (Combinatorics.posCompositions n).biUnion (insertGaps g) := by
  have h0 : n ≠ 0 := by omega
  simp [gCompositions_def, h0]

private theorem insertGaps_two (K : List ℕ) : insertGaps 2 K = {K} := by
  induction K with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b rest => rw [insertGaps_cons_cons, ih]; simp

/-- At `g = 2`, the `g`-compositions of `n ≥ 1` coincide with
`Combinatorics.posCompositions n`. -/
theorem gCompositions_two_eq_posCompositions (n : ℕ) (hn : 1 ≤ n) :
    gCompositions 2 n = Combinatorics.posCompositions n := by
  rw [gCompositions_of_pos 2 hn]
  ext l
  simp [insertGaps_two]

private theorem head?_eq_of_mem_insertGaps {g : ℕ} {K l : List ℕ}
    (hl : l ∈ insertGaps g K) : l.head? = K.head? := by
  induction K generalizing l with
  | nil =>
    simp only [insertGaps_nil, Finset.mem_singleton] at hl
    subst hl; rfl
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [insertGaps_singleton, Finset.mem_singleton] at hl
      subst hl; rfl
    | cons b rest =>
      simp only [insertGaps_cons_cons, Finset.mem_biUnion, Finset.mem_image] at hl
      rcases hl with ⟨_, _, _, _, rfl⟩
      rfl

private theorem filter_ne_zero_of_mem_insertGaps {g : ℕ} {K l : List ℕ}
    (hK : ∀ x ∈ K, 1 ≤ x) (hl : l ∈ insertGaps g K) :
    l.filter (fun x ↦ decide (x ≠ 0)) = K := by
  induction K generalizing l with
  | nil =>
    simp only [insertGaps_nil, Finset.mem_singleton] at hl
    subst hl; rfl
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [insertGaps_singleton, Finset.mem_singleton] at hl
      subst hl
      have ha : a ≠ 0 := by have := hK a (by simp); omega
      simp [ha]
    | cons b rest =>
      simp only [insertGaps_cons_cons, Finset.mem_biUnion, Finset.mem_image] at hl
      rcases hl with ⟨z, _, tail, htail, rfl⟩
      have ha : a ≠ 0 := by have := hK a (by simp); omega
      have hK' : ∀ x ∈ b :: rest, 1 ≤ x := fun x hx ↦ hK x (by simp [hx])
      have iht := ih hK' htail
      have hrep : (List.replicate z 0).filter (fun x ↦ decide (x ≠ 0)) = [] := by
        simp
      rw [List.filter_append, List.filter_cons, hrep, iht]
      simp [ha]

private theorem isGComposition_of_mem_insertGaps {g : ℕ} (hg : 2 ≤ g) {K l : List ℕ}
    (hKne : K ≠ []) (hK : ∀ x ∈ K, 1 ≤ x) (hl : l ∈ insertGaps g K) :
    IsGComposition g K.sum l := by
  induction K generalizing l with
  | nil => exact (hKne rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [insertGaps_singleton, Finset.mem_singleton] at hl
      subst hl
      have ha : a ≠ 0 := by have := hK a (by simp); omega
      refine ⟨by simp, by simp [ha], by simp [ha], by simp, ?_⟩
      intro i hi
      simp only [List.length_singleton] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨0, by omega, by simp [ha]⟩
    | cons b rest =>
      simp only [insertGaps_cons_cons, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image] at hl
      rcases hl with ⟨z, hz, tail, htail, rfl⟩
      have ha : a ≠ 0 := by have := hK a (by simp); omega
      have hb : b ≠ 0 := by have := hK b (by simp); omega
      have hK' : ∀ x ∈ b :: rest, 1 ≤ x := fun x hx ↦ hK x (by simp [hx])
      obtain ⟨htne, hthead, htlast, htsum, htwin⟩ := ih (by simp) hK' htail
      have htail0 : tail.getD 0 0 = b := by
        have hhd := head?_eq_of_mem_insertGaps htail
        cases tail with
        | nil => exact (htne rfl).elim
        | cons x xs =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          simp [hhd]
      refine ⟨by simp, by simp [ha], ?_, ?_, ?_⟩
      · rw [show a :: List.replicate z 0 ++ tail = (a :: List.replicate z 0) ++ tail from rfl]
        rw [List.getLast?_append_of_ne_nil _ htne]
        exact htlast
      · simp [List.sum_append, List.sum_replicate, htsum]
      · intro i hi
        simp only [List.length_cons, List.length_append, List.length_replicate] at hi
        by_cases hi0 : i = 0
        · subst hi0
          exact ⟨0, by omega, by simp [ha]⟩
        · by_cases hiz : i ≤ z
          · refine ⟨z + 1 - i, by omega, ?_⟩
            have hidx : i + (z + 1 - i) = z + 1 := by omega
            rw [hidx, show a :: List.replicate z 0 ++ tail =
              (a :: List.replicate z 0) ++ tail from rfl]
            have hlen : (a :: List.replicate z 0).length = z + 1 := by simp
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
              Nat.sub_self, ← List.getD_eq_getElem?_getD, htail0]
            exact hb
          · have hi' : (i - (z + 1)) + (g - 1) ≤ tail.length := by omega
            obtain ⟨r, hr, hne⟩ := htwin (i - (z + 1)) hi'
            refine ⟨r, hr, ?_⟩
            rw [show a :: List.replicate z 0 ++ tail =
              (a :: List.replicate z 0) ++ tail from rfl]
            have hlen : (a :: List.replicate z 0).length = z + 1 := by simp
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
            have hsub : i + r - (z + 1) = i - (z + 1) + r := by omega
            rw [hsub, ← List.getD_eq_getElem?_getD]
            exact hne

private theorem exists_replicate_zero_append (t : List ℕ) :
    ∃ z tail, t = List.replicate z 0 ++ tail ∧ ∀ b rest, tail = b :: rest → b ≠ 0 := by
  induction t with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons x xs ih =>
    by_cases hx : x = 0
    · obtain ⟨z, tail, h1, h2⟩ := ih
      exact ⟨z + 1, tail, by subst hx; rw [h1, List.replicate_succ]; rfl, h2⟩
    · exact ⟨0, x :: xs, rfl, fun b rest h ↦ by cases h; exact hx⟩

private theorem mem_insertGaps_filter_of_isGComposition {g : ℕ} (hg : 2 ≤ g) :
    ∀ k (l : List ℕ), l.length ≤ k →
      l ≠ [] → l.head? ≠ some 0 → l.getLast? ≠ some 0 →
      (∀ i, i + (g - 1) ≤ l.length → ∃ r < g - 1, l.getD (i + r) 0 ≠ 0) →
      l ∈ insertGaps g (l.filter (fun x ↦ decide (x ≠ 0)))
  | 0, l, hlen, hne, _, _, _ => by
    cases l with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp at hlen
  | k + 1, l, hlen, hne, hhead, hlast, hwin => by
    cases l with
    | nil => exact (hne rfl).elim
    | cons a t =>
      have ha : a ≠ 0 := by
        simp only [List.head?_cons, ne_eq, Option.some.injEq] at hhead
        exact hhead
      obtain ⟨z, tail, ht_eq, htail_nz⟩ := exists_replicate_zero_append t
      have hrep_filt : (List.replicate z 0).filter (fun x ↦ decide (x ≠ 0)) = [] := by
        simp
      cases htail_eq : tail with
      | nil =>
        have hz0 : z = 0 := by
          by_contra hz
          have hlast_eq : (a :: t).getLast? = some 0 := by
            rw [ht_eq, htail_eq, List.append_nil]
            have hne_rep : List.replicate z 0 ≠ [] := by simp [hz]
            rw [show a :: List.replicate z 0 = [a] ++ List.replicate z 0 from rfl,
              List.getLast?_append_of_ne_nil _ hne_rep]
            have hrep_last : ∀ m, (List.replicate (m + 1) 0).getLast? = some 0 := by
              intro m
              induction m with
              | zero => rfl
              | succ m ihm =>
                rw [List.replicate_succ, List.getLast?_cons_of_ne_nil (by simp), ihm]
            cases z with
            | zero => exact (hz rfl).elim
            | succ m => exact hrep_last m
          exact hlast hlast_eq
        have ht_nil : t = [] := by rw [ht_eq, htail_eq, hz0]; rfl
        subst ht_nil
        simp [ha]
      | cons b rest =>
        have hb : b ≠ 0 := htail_nz b rest htail_eq
        have hz_lt : z < g - 1 := by
          by_contra hzg
          push Not at hzg
          have hi : 1 + (g - 1) ≤ (a :: t).length := by
            rw [ht_eq, htail_eq]
            simp only [List.length_cons, List.length_append, List.length_replicate]
            omega
          obtain ⟨r, hr, hrne⟩ := hwin 1 hi
          have hval : (a :: t).getD (1 + r) 0 = 0 := by
            rw [ht_eq, List.getD_eq_getElem?_getD]
            have h1 : (a :: (List.replicate z 0 ++ tail))[1 + r]? =
                (List.replicate z 0 ++ tail)[r]? := by
              rw [Nat.add_comm 1 r]; rfl
            rw [h1, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
            simp [show r < z by omega]
          exact hrne hval
        have htail_len : (b :: rest).length ≤ k := by
          rw [ht_eq, htail_eq] at hlen
          simp only [List.length_cons, List.length_append, List.length_replicate] at hlen ⊢
          omega
        have htail_last : (b :: rest).getLast? ≠ some 0 := by
          rw [ht_eq, htail_eq, show a :: (List.replicate z 0 ++ b :: rest) =
            (a :: List.replicate z 0) ++ (b :: rest) from rfl,
            List.getLast?_append_of_ne_nil _ (by simp)] at hlast
          exact hlast
        have htail_win : ∀ i, i + (g - 1) ≤ (b :: rest).length →
            ∃ r < g - 1, (b :: rest).getD (i + r) 0 ≠ 0 := by
          intro i hi
          have hi' : (z + 1 + i) + (g - 1) ≤ (a :: t).length := by
            rw [ht_eq, htail_eq]
            simp only [List.length_cons, List.length_append, List.length_replicate] at hi ⊢
            omega
          obtain ⟨r, hr, hrne⟩ := hwin (z + 1 + i) hi'
          refine ⟨r, hr, ?_⟩
          rw [ht_eq, htail_eq, show a :: (List.replicate z 0 ++ b :: rest) =
            (a :: List.replicate z 0) ++ (b :: rest) from rfl,
            List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp; omega)] at hrne
          have hlen' : (a :: List.replicate z 0).length = z + 1 := by simp
          rw [hlen', show z + 1 + i + r - (z + 1) = i + r by omega,
            ← List.getD_eq_getElem?_getD] at hrne
          exact hrne
        have ih_tail := mem_insertGaps_filter_of_isGComposition hg k (b :: rest) htail_len
          (by simp) (by simp [hb]) htail_last htail_win
        have hfilt : (a :: t).filter (fun x ↦ decide (x ≠ 0)) =
            a :: b :: rest.filter (fun x ↦ decide (x ≠ 0)) := by
          rw [ht_eq, htail_eq, List.filter_cons, List.filter_append, hrep_filt,
            List.nil_append, List.filter_cons]
          simp [ha, hb]
        rw [hfilt, insertGaps_cons_cons, Finset.mem_biUnion]
        refine ⟨z, Finset.mem_range.mpr hz_lt, Finset.mem_image.mpr ⟨b :: rest, ?_, ?_⟩⟩
        · have hfb : (b :: rest).filter (fun x ↦ decide (x ≠ 0)) =
              b :: rest.filter (fun x ↦ decide (x ≠ 0)) := by
            rw [List.filter_cons]; simp [hb]
          rwa [hfb] at ih_tail
        · rw [ht_eq, htail_eq]; rfl

/-- Membership in `gCompositions g n` is equivalent to `IsGComposition g n`. -/
theorem mem_gCompositions_iff {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) {l : List ℕ} :
    l ∈ gCompositions g n ↔ IsGComposition g n l := by
  rw [gCompositions_of_pos g hn, Finset.mem_biUnion]
  constructor
  · rintro ⟨K, hK, hl⟩
    rw [Combinatorics.mem_posCompositions_iff] at hK
    have hKne : K ≠ [] := by rintro rfl; simp at hK; omega
    have h := isGComposition_of_mem_insertGaps hg hKne hK.1 hl
    rwa [hK.2] at h
  · intro hl
    obtain ⟨hne, hhead, hlast, hsum, hwin⟩ := hl
    refine ⟨l.filter (fun x ↦ decide (x ≠ 0)), ?_,
      mem_insertGaps_filter_of_isGComposition hg l.length l le_rfl hne hhead hlast hwin⟩
    rw [Combinatorics.mem_posCompositions_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [List.mem_filter] at hx
      have := of_decide_eq_true hx.2
      omega
    · rw [← hsum]
      clear hne hhead hlast hsum hwin
      induction l with
      | nil => rfl
      | cons a t ih =>
        rw [List.filter_cons]
        split_ifs with h
        · rw [List.sum_cons, List.sum_cons, ih]
        · simp only [decide_eq_true_eq, ne_eq, not_not] at h
          rw [h, List.sum_cons, zero_add]
          exact ih

private theorem replicate_zero_append_inj {z₁ z₂ b : ℕ} {xs₁ xs₂ : List ℕ} (hb : b ≠ 0)
    (h : List.replicate z₁ 0 ++ b :: xs₁ = List.replicate z₂ 0 ++ b :: xs₂) :
    z₁ = z₂ := by
  induction z₁ generalizing z₂ with
  | zero =>
    cases z₂ with
    | zero => rfl
    | succ m =>
      rw [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      injection h with h0
      exact (hb h0).elim
  | succ m ih =>
    cases z₂ with
    | zero =>
      rw [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      injection h with h0
      exact (hb h0.symm).elim
    | succ n =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      exact congrArg Nat.succ (ih h.2)

private theorem card_insertGaps {g : ℕ} {K : List ℕ}
    (hKne : K ≠ []) (hK : ∀ x ∈ K, 1 ≤ x) :
    (insertGaps g K).card = (g - 1) ^ (K.length - 1) := by
  induction K with
  | nil => exact (hKne rfl).elim
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b rest =>
      have hb : b ≠ 0 := by have := hK b (by simp); omega
      have hK' : ∀ x ∈ b :: rest, 1 ≤ x := fun x hx ↦ hK x (by simp [hx])
      rw [insertGaps_cons_cons, Finset.card_biUnion]
      · have hcard : ∀ z ∈ Finset.range (g - 1),
            ((insertGaps g (b :: rest)).image fun tail ↦
              a :: List.replicate z 0 ++ tail).card = (insertGaps g (b :: rest)).card := by
          intro z _
          apply Finset.card_image_of_injective
          intro t₁ t₂ h
          simp only [List.append_cancel_left_eq] at h
          exact h
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_range, smul_eq_mul,
          ih (by simp) hK']
        simp [pow_succ']
      · intro z₁ _ z₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro l hl₁ hl₂
        simp only [Finset.mem_image] at hl₁ hl₂
        rcases hl₁ with ⟨t₁, ht₁, rfl⟩
        rcases hl₂ with ⟨t₂, ht₂, heq⟩
        have hhd₁ : t₁.head? = some b := head?_eq_of_mem_insertGaps ht₁
        have hhd₂ : t₂.head? = some b := head?_eq_of_mem_insertGaps ht₂
        cases t₁ with
        | nil => simp at hhd₁
        | cons x₁ xs₁ =>
          cases t₂ with
          | nil => simp at hhd₂
          | cons x₂ xs₂ =>
            simp only [List.head?_cons, Option.some.injEq] at hhd₁ hhd₂
            subst hhd₁; subst hhd₂
            simp only [List.cons_append, List.cons.injEq, true_and] at heq
            exact hne (replicate_zero_append_inj hb heq.symm)

private theorem sum_posCompositions_pow_length (g : ℕ) (hg : 2 ≤ g) :
    ∀ n, 1 ≤ n →
      ∑ K ∈ Combinatorics.posCompositions n, (g - 1) ^ (K.length - 1) = g ^ (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [Combinatorics.posCompositions_one]
    · rw [Combinatorics.sum_posCompositions_cons hn]
      have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Nat.sub_self,
        Combinatorics.posCompositions_zero, Finset.sum_singleton]
      simp only [List.length_singleton, Nat.sub_self, pow_zero]
      have hinner : ∀ k ∈ Finset.Icc 1 (n - 1),
          ∑ L ∈ Combinatorics.posCompositions (n - k), (g - 1) ^ ((k :: L).length - 1) =
            (g - 1) * g ^ (n - k - 1) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hnk : 1 ≤ n - k := by omega
        have hstep : ∀ L ∈ Combinatorics.posCompositions (n - k),
            (g - 1) ^ ((k :: L).length - 1) = (g - 1) * (g - 1) ^ (L.length - 1) := by
          intro L hL
          rw [Combinatorics.mem_posCompositions_iff] at hL
          have hLne : L ≠ [] := by rintro rfl; simp at hL; omega
          have hLpos : 1 ≤ L.length := List.length_pos_of_ne_nil hLne
          rw [List.length_cons, Nat.add_sub_cancel]
          conv_lhs => rw [← Nat.sub_add_cancel hLpos, pow_succ']
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih (n - k) (by omega) hnk]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      have hgeom : ∑ k ∈ Finset.Icc 1 (n - 1), g ^ (n - k - 1) =
          ∑ j ∈ Finset.range (n - 1), g ^ j := by
        refine Finset.sum_bij (fun k _ ↦ n - k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h
          rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨n - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rfl
      rw [hgeom]
      have htele : ∀ m, 1 + (g - 1) * ∑ j ∈ Finset.range m, g ^ j = g ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, mul_add, ← add_assoc, ihm]
          have : (g - 1) * g ^ m + g ^ m = g * g ^ m := by
            conv_lhs => rhs; rw [← one_mul (g ^ m)]
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          linarith [pow_succ' g m]
      exact htele (n - 1)

/-- For `g ≥ 2` and `n ≥ 1`, there are exactly `g ^ (n - 1)` `g`-compositions of `n`. -/
theorem card_gCompositions (g n : ℕ) (hg : 2 ≤ g) (hn : 1 ≤ n) :
    (gCompositions g n).card = g ^ (n - 1) := by
  rw [gCompositions_of_pos g hn, Finset.card_biUnion]
  · have hcongr : ∀ K ∈ Combinatorics.posCompositions n,
        (insertGaps g K).card = (g - 1) ^ (K.length - 1) := by
      intro K hK
      rw [Combinatorics.mem_posCompositions_iff] at hK
      have hKne : K ≠ [] := by rintro rfl; simp at hK; omega
      exact card_insertGaps hKne hK.1
    rw [Finset.sum_congr rfl hcongr]
    exact sum_posCompositions_pow_length g hg n hn
  · intro K₁ hK₁ K₂ hK₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl₁ hl₂
    rw [Finset.mem_coe, Combinatorics.mem_posCompositions_iff] at hK₁ hK₂
    have h1 := filter_ne_zero_of_mem_insertGaps hK₁.1 hl₁
    have h2 := filter_ne_zero_of_mem_insertGaps hK₂.1 hl₂
    exact hne (h1.symm.trans h2)

/-- The nine `3`-compositions of `3`. -/
theorem gCompositions_three_three :
    gCompositions 3 3 =
      {[3], [2, 1], [1, 2], [1, 1, 1], [2, 0, 1], [1, 0, 2],
       [1, 0, 1, 1], [1, 1, 0, 1], [1, 0, 1, 0, 1]} := by
  rw [gCompositions_of_pos 3 (by omega), Combinatorics.posCompositions_three]
  decide

/-! ### Cluster coefficients `c_g(l)` and palindromic symmetry -/

/-- The `g`-exclusion cluster coefficient `c_g(l)` for a composition `l`, using zero-padding
beyond `l.length`. -/
def clusterCoeffC (g : ℕ) (l : List ℕ) : ℚ :=
  (((∑ r ∈ Finset.range (g - 1), l.getD r 0) - 1).factorial : ℚ) /
      (∏ r ∈ Finset.range (g - 1), ((l.getD r 0).factorial : ℚ)) *
    ∏ i ∈ Finset.range (l.length + 1 - g),
      ((((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).choose
        (l.getD (i + g - 1) 0) : ℕ) : ℚ)

theorem clusterCoeffC_def (g : ℕ) (l : List ℕ) :
    clusterCoeffC g l =
      (((∑ r ∈ Finset.range (g - 1), l.getD r 0) - 1).factorial : ℚ) /
          (∏ r ∈ Finset.range (g - 1), ((l.getD r 0).factorial : ℚ)) *
        ∏ i ∈ Finset.range (l.length + 1 - g),
          ((((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).choose
            (l.getD (i + g - 1) 0) : ℕ) : ℚ) := by
  rfl

/-- For a single-part composition `[n]` with `n ≥ 1`, `c_g([n]) = 1 / n` for all `g ≥ 2`. -/
theorem clusterCoeffC_single {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n) :
    clusterCoeffC g [n] = (n : ℚ)⁻¹ := by
  rw [clusterCoeffC_def]
  have hsub : [n].length + 1 - g = 0 := by simp; omega
  rw [hsub, Finset.range_zero, Finset.prod_empty, mul_one]
  have hsum : ∑ r ∈ Finset.range (g - 1), [n].getD r 0 = n := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr; cases r with
      | zero => exact (hr rfl).elim
      | succ m => simp
    · intro h0; simp only [Finset.mem_range] at h0; omega
  have hprod : ∏ r ∈ Finset.range (g - 1), (([n].getD r 0).factorial : ℚ) =
      (n.factorial : ℚ) := by
    rw [Finset.prod_eq_single 0]
    · simp
    · intro r _ hr; cases r with
      | zero => exact (hr rfl).elim
      | succ m => simp
    · intro h0; simp only [Finset.mem_range] at h0; omega
  rw [hsum, hprod]
  have hn_eq : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  rw [hn_eq, Nat.cast_mul]
  have hpos : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- At `g = 2`, `c_2([n]) = n⁻¹` for `n ≥ 1`. -/
theorem clusterCoeffC_two_single {n : ℕ} (hn : 1 ≤ n) :
    clusterCoeffC 2 [n] = (n : ℚ)⁻¹ :=
  clusterCoeffC_single (by omega) hn

private theorem choose_pred_eq_mul_div (a b : ℕ) (ha : 1 ≤ a) :
    (((a + b - 1).choose b : ℕ) : ℚ) =
      (a : ℚ) * (((a + b).choose a : ℕ) : ℚ) / ((a + b : ℕ) : ℚ) := by
  cases a with
  | zero => omega
  | succ a' =>
    have hab0 : ((a' + 1 + b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul := Nat.choose_mul_succ_eq (a' + b) b
    have hsym : (a' + b + 1).choose b = (a' + 1 + b).choose (a' + 1) := by
      have h := Nat.choose_symm (show b ≤ a' + 1 + b by omega)
      rw [show a' + 1 + b - b = a' + 1 by omega] at h
      rw [h, show a' + b + 1 = a' + 1 + b by omega]
    have hnat : (a' + 1 + b) * (a' + 1 + b - 1).choose b =
        (a' + 1) * (a' + 1 + b).choose (a' + 1) := by
      rw [show a' + 1 + b - 1 = a' + b by omega, mul_comm (a' + 1 + b),
        show a' + 1 + b = a' + b + 1 by omega]
      rw [hmul, hsym, show a' + b + 1 - b = a' + 1 by omega, show a' + 1 + b = a' + b + 1 by omega,
        mul_comm]
    have hq : ((a' + 1 + b : ℕ) : ℚ) * (((a' + 1 + b - 1).choose b : ℕ) : ℚ) =
        ((a' + 1 : ℕ) : ℚ) * (((a' + 1 + b).choose (a' + 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    field_simp
    linarith

/-- Closed product formula for `c_2(l)` when `l` has length `≥ 2` and positive parts. -/
theorem clusterCoeffC_two_eq {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ x) (hlen : 2 ≤ l.length) :
    clusterCoeffC 2 l =
      ((((l.getD 0 0 + l.getD 1 0).choose (l.getD 0 0) : ℕ) : ℚ) /
          ((l.getD 0 0 + l.getD 1 0 : ℕ) : ℚ)) *
        ∏ i ∈ Finset.Ico 1 (l.length - 1),
          ((l.getD i 0 : ℚ) *
            (((l.getD i 0 + l.getD (i + 1) 0).choose (l.getD i 0) : ℕ) : ℚ) /
              ((l.getD i 0 + l.getD (i + 1) 0 : ℕ) : ℚ)) := by
  have hpos : ∀ i < l.length, 1 ≤ l.getD i 0 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact hl _ (List.getElem_mem hi)
  rw [clusterCoeffC_def]
  have hfac0 : (((∑ r ∈ Finset.range (2 - 1), l.getD r 0) - 1).factorial : ℚ) /
      (∏ r ∈ Finset.range (2 - 1), ((l.getD r 0).factorial : ℚ)) = (l.getD 0 0 : ℚ)⁻¹ := by
    simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, Finset.prod_singleton]
    have h0 := hpos 0 (by omega)
    have hfac : (l.getD 0 0).factorial = l.getD 0 0 * (l.getD 0 0 - 1).factorial := by
      cases h : l.getD 0 0 with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    rw [hfac, Nat.cast_mul]
    have hfne : ((l.getD 0 0 - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h0ne : (l.getD 0 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [hfac0]
  have hlen_sub : l.length + 1 - 2 = l.length - 1 := by omega
  rw [hlen_sub]
  have hterm : ∀ i ∈ Finset.range (l.length - 1),
      ((((∑ r ∈ Finset.range 2, l.getD (i + r) 0) - 1).choose (l.getD (i + 2 - 1) 0) : ℕ) : ℚ) =
        (l.getD i 0 : ℚ) *
          (((l.getD i 0 + l.getD (i + 1) 0).choose (l.getD i 0) : ℕ) : ℚ) /
            ((l.getD i 0 + l.getD (i + 1) 0 : ℕ) : ℚ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [add_zero, show i + 2 - 1 = i + 1 by omega]
    exact choose_pred_eq_mul_div (l.getD i 0) (l.getD (i + 1) 0) (hpos i (by omega))
  rw [Finset.prod_congr rfl hterm]
  have hrange : Finset.range (l.length - 1) = insert 0 (Finset.Ico 1 (l.length - 1)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.prod_insert (by simp)]
  have h0ne : (l.getD 0 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hpos 0 (by omega); omega)
  have h01ne : ((l.getD 0 0 + l.getD 1 0 : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := hpos 0 (by omega); omega)
  field_simp

private theorem window_sum_pos_of_isGComposition {g n : ℕ} {l : List ℕ}
    (hl : IsGComposition g n l) (i : ℕ) (hi : i < l.length) :
    1 ≤ ∑ r ∈ Finset.range (g - 1), l.getD (i + r) 0 := by
  obtain ⟨hne, _, hlast, _, hwin⟩ := hl
  by_cases hbound : i + (g - 1) ≤ l.length
  · obtain ⟨r, hr, hrne⟩ := hwin i hbound
    have hle := Finset.single_le_sum (f := fun r ↦ l.getD (i + r) 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hr)
    omega
  · have hr_lt : l.length - 1 - i < g - 1 := by omega
    have hidx : i + (l.length - 1 - i) = l.length - 1 := by omega
    have hlast_ne : l.getD (l.length - 1) 0 ≠ 0 := by
      rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?]
      cases h : l.getLast? with
      | none => exact (hne (List.getLast?_eq_none_iff.mp h)).elim
      | some x =>
        simp only [Option.getD_some]
        intro hx; exact hlast (h.trans (congrArg some hx))
    have hle := Finset.single_le_sum (f := fun r ↦ l.getD (i + r) 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hr_lt)
    rw [hidx] at hle
    omega

/-- Symmetric factorial form of `clusterCoeffC g l` for a `g`-composition `l` of length
`≥ g`. -/
theorem clusterCoeffC_eq_symm {g n : ℕ} (hg : 2 ≤ g) {l : List ℕ}
    (hl : IsGComposition g n l) (hlen : g ≤ l.length) :
    clusterCoeffC g l =
      (∏ i ∈ Finset.range (l.length + 1 - g),
          (((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).factorial : ℚ)) /
        ((∏ r ∈ Finset.range l.length, ((l.getD r 0).factorial : ℚ)) *
          (∏ i ∈ Finset.Ico 1 (l.length + 1 - g),
            (((∑ r ∈ Finset.range (g - 1), l.getD (i + r) 0) - 1).factorial : ℚ))) := by
  rw [clusterCoeffC_def]
  have hchoose : ∀ i ∈ Finset.range (l.length + 1 - g),
      ((((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).choose
        (l.getD (i + g - 1) 0) : ℕ) : ℚ) =
        (((∑ r ∈ Finset.range g, l.getD (i + r) 0) - 1).factorial : ℚ) /
          (((l.getD (i + g - 1) 0).factorial : ℚ) *
            (((∑ r ∈ Finset.range (g - 1), l.getD (i + r) 0) - 1).factorial : ℚ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    set S := ∑ r ∈ Finset.range (g - 1), l.getD (i + r) 0
    set b := l.getD (i + g - 1) 0
    have hS : 1 ≤ S := window_sum_pos_of_isGComposition hl i (by omega)
    have hT : ∑ r ∈ Finset.range g, l.getD (i + r) 0 = S + b := by
      have hg_eq : g = (g - 1) + 1 := by omega
      conv_lhs => rw [hg_eq, Finset.sum_range_succ]
      simp [S, b, show i + (g - 1) = i + g - 1 by omega]
    rw [hT]
    have hsub : S + b - 1 - b = S - 1 := by omega
    have hle : b ≤ S + b - 1 := by omega
    have hnat := Nat.choose_mul_factorial_mul_factorial hle
    rw [hsub] at hnat
    have hq : (((S + b - 1).choose b : ℕ) : ℚ) * (b.factorial : ℚ) * ((S - 1).factorial : ℚ) =
        ((S + b - 1).factorial : ℚ) := by
      exact_mod_cast hnat
    have hb0 : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hS0 : ((S - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    linarith
  rw [Finset.prod_congr rfl hchoose, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hfac_split :
      (∏ r ∈ Finset.range (g - 1), ((l.getD r 0).factorial : ℚ)) *
        (∏ i ∈ Finset.range (l.length + 1 - g), ((l.getD (i + g - 1) 0).factorial : ℚ)) =
      ∏ r ∈ Finset.range l.length, ((l.getD r 0).factorial : ℚ) := by
    have hlen_eq : l.length = (g - 1) + (l.length + 1 - g) := by omega
    conv_rhs => rw [hlen_eq, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 3; omega
  have hS_split :
      ∏ i ∈ Finset.range (l.length + 1 - g),
          (((∑ r ∈ Finset.range (g - 1), l.getD (i + r) 0) - 1).factorial : ℚ) =
        (((∑ r ∈ Finset.range (g - 1), l.getD r 0) - 1).factorial : ℚ) *
          ∏ i ∈ Finset.Ico 1 (l.length + 1 - g),
            (((∑ r ∈ Finset.range (g - 1), l.getD (i + r) 0) - 1).factorial : ℚ) := by
    have hr : Finset.range (l.length + 1 - g) = insert 0 (Finset.Ico 1 (l.length + 1 - g)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.prod_insert (by simp)]
    simp
  rw [hS_split]
  have hS0_ne : (((∑ r ∈ Finset.range (g - 1), l.getD r 0) - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1 : (∏ r ∈ Finset.range (g - 1), ((l.getD r 0).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP2 : (∏ i ∈ Finset.range (l.length + 1 - g),
      ((l.getD (i + g - 1) 0).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP3 : (∏ i ∈ Finset.Ico 1 (l.length + 1 - g),
      (((∑ r ∈ Finset.range (g - 1), l.getD (i + r) 0) - 1).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hfac_split]
  field_simp

private theorem getD_reverse_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]),
    List.getD_eq_getElem _ _ (by omega), List.getElem_reverse]

/-- Reversing a `g`-composition preserves `IsGComposition`. -/
theorem isGComposition_reverse {g n : ℕ} {l : List ℕ} (hl : IsGComposition g n l) :
    IsGComposition g n l.reverse := by
  obtain ⟨hne, hhead, hlast, hsum, hwin⟩ := hl
  refine ⟨by simpa, by rwa [List.head?_reverse], by rwa [List.getLast?_reverse],
    by rwa [List.sum_reverse], ?_⟩
  intro i hi
  rw [List.length_reverse] at hi
  have hi' : (l.length - (g - 1) - i) + (g - 1) ≤ l.length := by omega
  obtain ⟨r, hr, hrne⟩ := hwin (l.length - (g - 1) - i) hi'
  refine ⟨g - 2 - r, by omega, ?_⟩
  rw [getD_reverse_eq (by omega)]
  have hidx : l.length - 1 - (i + (g - 2 - r)) = l.length - (g - 1) - i + r := by omega
  rw [hidx]
  exact hrne

/-- Palindromic invariance: `clusterCoeffC g l.reverse = clusterCoeffC g l` for any
`g`-composition `l`. -/
theorem clusterCoeffC_reverse {g n : ℕ} (hg : 2 ≤ g) {l : List ℕ}
    (hl : IsGComposition g n l) :
    clusterCoeffC g l.reverse = clusterCoeffC g l := by
  by_cases hlen : g ≤ l.length
  · rw [clusterCoeffC_eq_symm hg (isGComposition_reverse hl) (by simpa),
      clusterCoeffC_eq_symm hg hl hlen, List.length_reverse]
    congr 1
    · refine Finset.prod_bij (fun i _ ↦ l.length - g - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨l.length - g - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        congr 3
        refine Finset.sum_bij (fun r _ ↦ g - 1 - r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂; omega
        · intro s hs; rw [Finset.mem_range] at hs
          exact ⟨g - 1 - s, Finset.mem_range.mpr (by omega), by omega⟩
        · intro r hr
          rw [Finset.mem_range] at hr
          rw [getD_reverse_eq (by omega)]
          congr 1; omega
    · congr 1
      · refine Finset.prod_bij (fun r _ ↦ l.length - 1 - r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
        · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂; omega
        · intro s hs; rw [Finset.mem_range] at hs
          exact ⟨l.length - 1 - s, Finset.mem_range.mpr (by omega), by omega⟩
        · intro r hr
          rw [Finset.mem_range] at hr
          rw [getD_reverse_eq hr]
      · refine Finset.prod_bij (fun i _ ↦ l.length + 1 - g - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Ico] at hi₁ hi₂; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨l.length + 1 - g - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          rw [Finset.mem_Ico] at hi
          congr 3
          refine Finset.sum_bij (fun r _ ↦ g - 2 - r) ?_ ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
          · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂; omega
          · intro s hs; rw [Finset.mem_range] at hs
            exact ⟨g - 2 - s, Finset.mem_range.mpr (by omega), by omega⟩
          · intro r hr
            rw [Finset.mem_range] at hr
            rw [getD_reverse_eq (by omega)]
            congr 1; omega
  · rw [clusterCoeffC_def, clusterCoeffC_def, List.length_reverse]
    have hsub : l.length + 1 - g = 0 := by omega
    simp only [hsub, Finset.range_zero, Finset.prod_empty, mul_one]
    have hsum_eq : ∀ u : List ℕ, u.length ≤ g - 1 →
        ∑ r ∈ Finset.range (g - 1), u.getD r 0 = u.sum := by
      intro u hu
      have hsplit : Finset.range (g - 1) =
          Finset.range u.length ∪ Finset.Ico u.length (g - 1) := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      have hzero : ∑ r ∈ Finset.Ico u.length (g - 1), u.getD r 0 = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.mem_Ico] at hr
        exact List.getD_eq_default _ _ hr.1
      rw [hzero, add_zero]
      have hsum_fn : (List.ofFn fun i : Fin u.length ↦ u.getD i.val 0).sum =
          ∑ r ∈ Finset.range u.length, u.getD r 0 := by
        rw [List.sum_ofFn]
        exact Fin.sum_univ_eq_sum_range (fun r ↦ u.getD r 0) u.length
      rw [← hsum_fn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi _
      simp
    have hprod_eq : ∀ u : List ℕ, u.length ≤ g - 1 →
        ∏ r ∈ Finset.range (g - 1), ((u.getD r 0).factorial : ℚ) =
          ∏ r ∈ Finset.range u.length, ((u.getD r 0).factorial : ℚ) := by
      intro u hu
      have hsplit : Finset.range (g - 1) =
          Finset.range u.length ∪ Finset.Ico u.length (g - 1) := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      have hone : ∏ r ∈ Finset.Ico u.length (g - 1), ((u.getD r 0).factorial : ℚ) = 1 := by
        apply Finset.prod_eq_one
        intro r hr
        rw [Finset.mem_Ico] at hr
        rw [List.getD_eq_default _ _ hr.1]
        simp
      rw [hone, mul_one]
    rw [hsum_eq l.reverse (by simp; omega), hsum_eq l (by omega), List.sum_reverse,
      hprod_eq l.reverse (by simp; omega), hprod_eq l (by omega), List.length_reverse]
    congr 1
    refine Finset.prod_bij (fun r _ ↦ l.length - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂; omega
    · intro s hs; rw [Finset.mem_range] at hs
      exact ⟨l.length - 1 - s, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [getD_reverse_eq hr]

/-! ### `g`-exclusion partition function `Z(n)` -/

/-- The finset of `g`-spaced increasing `n`-tuples in `{1, ..., q}`. -/
def gSpacedTuples (g q n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 q).filter fun a ↦
    ∀ (i : Fin n) (hi : i.val + 1 < n), a i + g ≤ a ⟨i.val + 1, hi⟩

theorem gSpacedTuples_def (g q n : ℕ) :
    gSpacedTuples g q n =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 q).filter fun a ↦
        ∀ (i : Fin n) (hi : i.val + 1 < n), a i + g ≤ a ⟨i.val + 1, hi⟩ := by
  rfl

@[simp]
theorem mem_gSpacedTuples_iff {g q n : ℕ} {a : Fin n → ℕ} :
    a ∈ gSpacedTuples g q n ↔
      (∀ i : Fin n, 1 ≤ a i ∧ a i ≤ q) ∧
        ∀ (i : Fin n) (hi : i.val + 1 < n), a i + g ≤ a ⟨i.val + 1, hi⟩ := by
  simp [gSpacedTuples_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The `g`-exclusion `n`-body partition function `Z(n)` as a sum over `g`-spaced tuples. -/
def kreftZ {R : Type*} [CommSemiring R] (g : ℕ) (s : ℕ → R) (q n : ℕ) : R :=
  ∑ a ∈ gSpacedTuples g q n, ∏ i : Fin n, s (a i)

theorem kreftZ_def {R : Type*} [CommSemiring R] (g : ℕ) (s : ℕ → R) (q n : ℕ) :
    kreftZ g s q n = ∑ a ∈ gSpacedTuples g q n, ∏ i : Fin n, s (a i) := by
  rfl

/-- Auxiliary nested sum for the Kreft representation of `Z(n)`. -/
def kreftZNestedAux {R : Type*} [CommSemiring R] (g : ℕ) (s : ℕ → R) : ℕ → ℕ → R
  | _, 0 => 1
  | u, n + 1 => ∑ k ∈ Finset.Icc 1 u, s (k + g * n) * kreftZNestedAux g s k n

/-- The `g`-exclusion `n`-body partition function in Kreft's nested-sum form. -/
def kreftZNested {R : Type*} [CommSemiring R] (g : ℕ) (s : ℕ → R) (q n : ℕ) : R :=
  if n = 0 then 1 else kreftZNestedAux g s (q + g - g * n) n

theorem kreftZNested_def {R : Type*} [CommSemiring R] (g : ℕ) (s : ℕ → R) (q n : ℕ) :
    kreftZNested g s q n =
      if n = 0 then 1 else kreftZNestedAux g s (q + g - g * n) n := by
  rfl

@[simp]
theorem kreftZ_zero {R : Type*} [CommSemiring R] (g : ℕ) (s : ℕ → R) (q : ℕ) :
    kreftZ g s q 0 = 1 := by
  rw [kreftZ_def]
  have h : gSpacedTuples g q 0 = {Fin.elim0} := by
    ext a
    simp only [mem_gSpacedTuples_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  rw [h, Finset.sum_singleton]
  simp

@[simp]
theorem kreftZ_zero_site {R : Type*} [CommSemiring R] (g : ℕ) (s : ℕ → R) (n : ℕ) :
    kreftZ g s 0 (n + 1) = 0 := by
  rw [kreftZ_def]
  have h : gSpacedTuples g 0 (n + 1) = ∅ := by
    ext a
    simp only [mem_gSpacedTuples_iff, Finset.notMem_empty, iff_false, not_and]
    intro h1 _
    have := h1 0
    omega
  rw [h, Finset.sum_empty]

private theorem gSpacedTuples_lower_bound {g q n : ℕ} {a : Fin n → ℕ}
    (ha : a ∈ gSpacedTuples g q n) : ∀ i : Fin n, 1 + g * i.val ≤ a i := by
  rw [mem_gSpacedTuples_iff] at ha
  intro ⟨k, hk⟩
  induction k with
  | zero => simp [(ha.1 ⟨0, hk⟩).1]
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := ha.2 ⟨k, by omega⟩ hk
    dsimp only at h1 h2 ⊢
    have : 1 + g * (k + 1) = 1 + g * k + g := by ring
    omega

/-- If `q + g ≤ g * n` (`n ≥ 1`), then there are no `g`-spaced `n`-tuples in `{1, ..., q}`. -/
theorem kreftZ_eq_zero_of_lt {R : Type*} [CommSemiring R] {g q n : ℕ} (s : ℕ → R) (hn : 1 ≤ n)
    (hq : q < 1 + g * (n - 1)) : kreftZ g s q n = 0 := by
  rw [kreftZ_def]
  have h : gSpacedTuples g q n = ∅ := by
    ext a
    simp only [Finset.notMem_empty, iff_false]
    intro ha
    have hlb := gSpacedTuples_lower_bound ha ⟨n - 1, by omega⟩
    have hub := ((mem_gSpacedTuples_iff.mp ha).1 ⟨n - 1, by omega⟩).2
    dsimp only at hlb
    omega
  rw [h, Finset.sum_empty]

private theorem gSpacedTuples_mono {g q n : ℕ} {a : Fin n → ℕ}
    (ha : a ∈ gSpacedTuples g q n) : Monotone a := by
  intro j k hjk
  have hsp := (mem_gSpacedTuples_iff.mp ha).2
  change j.val ≤ k.val at hjk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
  have haux : ∀ d (k : Fin n), k.val = j.val + d → a j ≤ a k := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have : j = k := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ d ih =>
      intro k hk
      have hklt : j.val + d < n := by omega
      have h1 := ih ⟨j.val + d, hklt⟩ rfl
      have h2 := hsp ⟨j.val + d, hklt⟩ (by dsimp; omega)
      have h3 : (⟨j.val + d + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      rw [h3] at h2
      omega
  exact haux d k hd

private theorem fin_snoc_lt {n : ℕ} (b : Fin n → ℕ) (x : ℕ) (i : Fin (n + 1)) (hi : i.val < n) :
    Fin.snoc (α := fun _ ↦ ℕ) b x i = b ⟨i.val, hi⟩ := by
  set j : Fin n := ⟨i.val, hi⟩
  have h : j.castSucc = i := Fin.ext rfl
  rw [← h, Fin.snoc_castSucc]

private theorem fin_snoc_eq_last {n : ℕ} (b : Fin n → ℕ) (x : ℕ) (i : Fin (n + 1))
    (hi : i.val = n) : Fin.snoc (α := fun _ ↦ ℕ) b x i = x := by
  have h : i = Fin.last n := Fin.ext hi
  rw [h, Fin.snoc_last]

/-- Single-site deletion recurrence for `kreftZ`. -/
theorem kreftZ_succ_site {R : Type*} [CommSemiring R] (g : ℕ) (s : ℕ → R) (q n : ℕ) :
    kreftZ g s (q + 1) (n + 1) =
      kreftZ g s q (n + 1) + s (q + 1) * kreftZ g s (q + 1 - g) n := by
  rw [kreftZ_def, kreftZ_def, kreftZ_def]
  set S := gSpacedTuples g (q + 1) (n + 1)
  have hpart : S = S.filter (fun a ↦ a (Fin.last n) ≤ q) ∪
      S.filter (fun a ↦ a (Fin.last n) = q + 1) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha
      have hle := ((mem_gSpacedTuples_iff.mp ha).1 (Fin.last n)).2
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact Or.inl ⟨ha, Nat.lt_succ_iff.mp h⟩
      · exact Or.inr ⟨ha, h⟩
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hdisj : Disjoint (S.filter fun a ↦ a (Fin.last n) ≤ q)
      (S.filter fun a ↦ a (Fin.last n) = q + 1) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · congr 1
    ext a
    simp only [S, Finset.mem_filter, mem_gSpacedTuples_iff]
    constructor
    · rintro ⟨⟨hb, hsp⟩, hlast⟩
      have hmono := gSpacedTuples_mono (mem_gSpacedTuples_iff.mpr ⟨hb, hsp⟩)
      refine ⟨fun i ↦ ⟨(hb i).1, ?_⟩, hsp⟩
      exact le_trans (hmono (Fin.le_last i)) hlast
    · rintro ⟨hb, hsp⟩
      exact ⟨⟨fun i ↦ ⟨(hb i).1, le_trans (hb i).2 (Nat.le_succ q)⟩, hsp⟩, (hb (Fin.last n)).2⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ i ↦ a i.castSucc) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S, Finset.mem_filter] at ha
      have hmono := gSpacedTuples_mono ha.1
      have hmem := mem_gSpacedTuples_iff.mp ha.1
      rw [mem_gSpacedTuples_iff]
      refine ⟨fun i ↦ ⟨(hmem.1 i.castSucc).1, ?_⟩, fun i hi ↦ ?_⟩
      · have hstep := hmem.2 i.castSucc (by dsimp; omega)
        have hle := le_trans hstep (hmono (Fin.le_last ⟨i.val + 1, by omega⟩))
        rw [ha.2] at hle
        omega
      · exact hmem.2 i.castSucc (by dsimp; omega)
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_filter] at ha₁ ha₂
      funext i
      refine Fin.lastCases ?_ (fun j ↦ congrFun heq j) i
      rw [ha₁.2, ha₂.2]
    · intro b hb
      rw [mem_gSpacedTuples_iff] at hb
      refine ⟨Fin.snoc (α := fun _ ↦ ℕ) b (q + 1), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, mem_gSpacedTuples_iff, Fin.snoc_last]
        refine ⟨⟨?_, ?_⟩, trivial⟩
        · intro i
          refine Fin.lastCases (by simp) (fun j ↦ ?_) i
          rw [Fin.snoc_castSucc]
          exact ⟨(hb.1 j).1, by have := (hb.1 j).2; omega⟩
        · intro i hi
          rw [fin_snoc_lt b (q + 1) i (by omega)]
          by_cases hlast : i.val + 1 = n
          · rw [fin_snoc_eq_last b (q + 1) ⟨i.val + 1, hi⟩ hlast]
            have hbj := hb.1 ⟨i.val, by omega⟩
            omega
          · rw [fin_snoc_lt b (q + 1) ⟨i.val + 1, hi⟩ (by dsimp; omega)]
            exact hb.2 ⟨i.val, by omega⟩ (by dsimp; omega)
      · funext j; simp
    · intro a ha
      simp only [Finset.mem_filter] at ha
      rw [Fin.prod_univ_castSucc, ha.2, mul_comm]

private theorem kreftZNestedAux_eq_kreftZ {R : Type*} [CommSemiring R] (g : ℕ) (s : ℕ → R) :
    ∀ n u, kreftZNestedAux g s u (n + 1) = kreftZ g s (u + g * n) (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro u
    simp only [kreftZNestedAux, mul_zero, add_zero, mul_one, kreftZ_def]
    refine Finset.sum_bij (fun k _ _ ↦ k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [mem_gSpacedTuples_iff]
      exact ⟨fun _ ↦ hk, fun i hi ↦ by omega⟩
    · intro k₁ _ k₂ _ h; exact congrFun h 0
    · intro a ha
      rw [mem_gSpacedTuples_iff] at ha
      refine ⟨a 0, Finset.mem_Icc.mpr (ha.1 0), funext fun i ↦ ?_⟩
      rw [Fin.eq_zero i]
    · intro k _; simp
  | succ n ih =>
    intro u
    induction u with
    | zero =>
      simp only [kreftZNestedAux, Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)),
        Finset.sum_empty, zero_add]
      symm
      exact kreftZ_eq_zero_of_lt s (by omega)
        (by rw [Nat.add_sub_cancel, Nat.mul_succ]; omega)
    | succ u ihu =>
      have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      conv_lhs => rw [kreftZNestedAux]
      rw [hIcc, Finset.sum_insert (by simp)]
      have h_u : ∑ x ∈ Finset.Icc 1 u, s (x + g * (n + 1)) * kreftZNestedAux g s x (n + 1) =
          kreftZNestedAux g s u (n + 1 + 1) := rfl
      rw [h_u, ihu, ih (u + 1)]
      have hq : u + 1 + g * (n + 1) = (u + g * (n + 1)) + 1 := by omega
      rw [hq, kreftZ_succ_site, add_comm]
      congr 2
      have : u + g * (n + 1) + 1 - g = u + 1 + g * n := by
        rw [Nat.mul_succ]; omega
      rw [this]

/-- The `g`-spaced tuple partition function `kreftZ` equals Kreft's nested sum `kreftZNested`. -/
theorem kreftZ_eq_kreftZNested {R : Type*} [CommSemiring R] (g : ℕ) (s : ℕ → R) (q n : ℕ) :
    kreftZ g s q n = kreftZNested g s q n := by
  cases n with
  | zero => simp [kreftZNested_def]
  | succ n =>
    rw [kreftZNested_def, ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero n h).elim),
      kreftZNestedAux_eq_kreftZ]
    by_cases hq : q + g < g * (n + 1)
    · have hsub : q + g - g * (n + 1) = 0 := by omega
      rw [hsub, zero_add]
      rw [kreftZ_eq_zero_of_lt s (by omega)
          (by rw [Nat.add_sub_cancel]; rw [Nat.mul_succ] at hq; omega),
        kreftZ_eq_zero_of_lt s (by omega) (by rw [Nat.add_sub_cancel]; omega)]
    · have heq : q + g - g * (n + 1) + g * n = q := by
        rw [Nat.mul_succ] at hq ⊢; omega
      rw [heq]

/-! ### Banded transfer matrices, secular matrices, and quantum torus Hamiltonian -/

/-- The `N × N` open banded transfer matrix with superdiagonal `f(i + 1)` and `(g - 1)`-th
subdiagonal `gfn(j + 1)`. -/
def openBandedMatrixN {R : Type*} [Semiring R] (g : ℕ) (f gfn : ℕ → R) (N : ℕ) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦
    if i.val + 1 = j.val then f (i.val + 1)
    else if 2 ≤ g ∧ i.val = j.val + (g - 1) then gfn (j.val + 1)
    else 0

theorem openBandedMatrixN_def {R : Type*} [Semiring R] (g : ℕ) (f gfn : ℕ → R) (N : ℕ) :
    openBandedMatrixN g f gfn N =
      Matrix.of fun i j ↦
        if i.val + 1 = j.val then f (i.val + 1)
        else if 2 ≤ g ∧ i.val = j.val + (g - 1) then gfn (j.val + 1)
        else 0 := by
  rfl

@[simp]
theorem openBandedMatrixN_apply {R : Type*} [Semiring R] (g : ℕ) (f gfn : ℕ → R) (N : ℕ)
    (i j : Fin N) :
    openBandedMatrixN g f gfn N i j =
      if i.val + 1 = j.val then f (i.val + 1)
      else if 2 ≤ g ∧ i.val = j.val + (g - 1) then gfn (j.val + 1)
      else 0 := by
  rfl

/-- The `(m + g - 1) × (m + g - 1)` open `g`-exclusion transfer matrix with unit superdiagonal
and `(g - 1)`-th subdiagonal `s 1, ..., s m`. -/
def openExclusionMatrix {R : Type*} [Semiring R] (g : ℕ) (s : ℕ → R) (m : ℕ) :
    Matrix (Fin (m + g - 1)) (Fin (m + g - 1)) R :=
  openBandedMatrixN g (fun _ ↦ 1) s (m + g - 1)

theorem openExclusionMatrix_def {R : Type*} [Semiring R] (g : ℕ) (s : ℕ → R) (m : ℕ) :
    openExclusionMatrix g s m = openBandedMatrixN g (fun _ ↦ 1) s (m + g - 1) := by
  rfl

@[simp]
theorem openExclusionMatrix_apply {R : Type*} [Semiring R] (g : ℕ) (s : ℕ → R) (m : ℕ)
    (i j : Fin (m + g - 1)) :
    openExclusionMatrix g s m i j =
      if i.val + 1 = j.val then 1
      else if 2 ≤ g ∧ i.val = j.val + (g - 1) then s (j.val + 1)
      else 0 := by
  rfl

/-- The `q × q` open banded secular matrix `I_q - z H_q^{open}`. -/
def openBandedSecularMatrix {R : Type*} [Ring R] (g : ℕ) (f gfn : ℕ → R) (q : ℕ) (z : R) :
    Matrix (Fin q) (Fin q) R :=
  1 - z • openBandedMatrixN g f gfn q

theorem openBandedSecularMatrix_def {R : Type*} [Ring R] (g : ℕ) (f gfn : ℕ → R) (q : ℕ)
    (z : R) :
    openBandedSecularMatrix g f gfn q z = 1 - z • openBandedMatrixN g f gfn q := by
  rfl

/-- The `q × q` periodic banded transfer matrix with wrap-around `+1 (mod q)` and
`-(g - 1) (mod q)` entries. -/
def periodicBandedMatrix {R : Type*} [Semiring R] (g : ℕ) (f gfn : ℕ → R) (q : ℕ) :
    Matrix (Fin q) (Fin q) R :=
  Matrix.of fun i j ↦
    (if (i.val + 1) % q = j.val then f (i.val + 1) else 0) +
      (if 2 ≤ g ∧ (j.val + (g - 1)) % q = i.val then gfn (j.val + 1) else 0)

theorem periodicBandedMatrix_def {R : Type*} [Semiring R] (g : ℕ) (f gfn : ℕ → R) (q : ℕ) :
    periodicBandedMatrix g f gfn q =
      Matrix.of fun i j ↦
        (if (i.val + 1) % q = j.val then f (i.val + 1) else 0) +
          (if 2 ≤ g ∧ (j.val + (g - 1)) % q = i.val then gfn (j.val + 1) else 0) := by
  rfl

@[simp]
theorem periodicBandedMatrix_apply {R : Type*} [Semiring R] (g : ℕ) (f gfn : ℕ → R) (q : ℕ)
    (i j : Fin q) :
    periodicBandedMatrix g f gfn q i j =
      (if (i.val + 1) % q = j.val then f (i.val + 1) else 0) +
        (if 2 ≤ g ∧ (j.val + (g - 1)) % q = i.val then gfn (j.val + 1) else 0) := by
  rfl

/-- The `q × q` periodic banded secular matrix `I_q - z H_q`. -/
def periodicBandedSecularMatrix {R : Type*} [Ring R] (g : ℕ) (f gfn : ℕ → R)
    (q : ℕ) (z : R) : Matrix (Fin q) (Fin q) R :=
  1 - z • periodicBandedMatrix g f gfn q

theorem periodicBandedSecularMatrix_def {R : Type*} [Ring R] (g : ℕ) (f gfn : ℕ → R) (q : ℕ)
    (z : R) :
    periodicBandedSecularMatrix g f gfn q z = 1 - z • periodicBandedMatrix g f gfn q := by
  rfl

private theorem rat_inv_smul_natCast_mul {A : Type*} [CommRing A] [Algebra ℚ A]
    {k : ℕ} (hk : k ≠ 0) (x : A) :
    (k : ℚ)⁻¹ • (((k : ℕ) : A) * x) = x := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ A), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk), map_one, one_mul]

/-- The `n`-th cluster coefficient `b(n)` defined as the `n`-th coefficient of
`-log (∑ k, (-1)^k Z(k) w^k)`. -/
noncomputable def clusterCoeffB {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : ℕ) (s : ℕ → A) (q n : ℕ) : A :=
  PowerSeries.coeff n
    (-PowerSeries.logOf (PowerSeries.mk fun k ↦ (-1 : A) ^ k * kreftZ g s q k))

theorem clusterCoeffB_def {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ) (s : ℕ → A)
    (q n : ℕ) :
    clusterCoeffB g s q n =
      PowerSeries.coeff n
        (-PowerSeries.logOf (PowerSeries.mk fun k ↦ (-1 : A) ^ k * kreftZ g s q k)) := by
  rfl

/-- The zeroth cluster coefficient `b(0)` vanishes. -/
@[simp]
theorem clusterCoeffB_zero {A : Type*} [CommRing A] [Algebra ℚ A] (g : ℕ) (s : ℕ → A)
    (q : ℕ) : clusterCoeffB g s q 0 = 0 := by
  have hconst :
      PowerSeries.constantCoeff
        (PowerSeries.mk fun k ↦ (-1 : A) ^ k * kreftZ g s q k) = 1 := by
    rw [PowerSeries.constantCoeff_mk, pow_zero, one_mul, kreftZ_zero]
  rw [clusterCoeffB_def, map_neg, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_logOf hconst, neg_zero]

/-- `clusterCoeffB` equals `(-1) ^ (n + 1)` times the `n`-th coefficient of
`log (∑ k, Z(k) w^k)`. -/
theorem clusterCoeffB_eq_neg_one_pow_mul_logOf {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : ℕ) (s : ℕ → A) (q n : ℕ) :
    clusterCoeffB g s q n =
      (-1 : A) ^ (n + 1) *
        PowerSeries.coeff n (PowerSeries.logOf (PowerSeries.mk fun k ↦ kreftZ g s q k)) := by
  let F : PowerSeries A := PowerSeries.mk fun k ↦ kreftZ g s q k
  let G : PowerSeries A := PowerSeries.mk fun k ↦ (-1 : A) ^ k * kreftZ g s q k
  have hF0 : PowerSeries.constantCoeff F = 1 := by
    dsimp only [F]; rw [PowerSeries.constantCoeff_mk, kreftZ_zero]
  have hG0 : PowerSeries.constantCoeff G = 1 := by
    dsimp only [G]; rw [PowerSeries.constantCoeff_mk, pow_zero, one_mul, kreftZ_zero]
  let σ : ℕ → A := fun r ↦
    (-1 : A) ^ r * ((r : ℕ) : A) * PowerSeries.coeff r (PowerSeries.logOf F)
  have hlogG : PowerSeries.logOf G = PowerSeries.mk fun r ↦ (r : ℚ)⁻¹ • σ r := by
    refine (PowerSeries.logOf_eq_mk_iff hG0 σ).mpr ?_
    ext m
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_derivative]
    have hterm :
        ∑ p ∈ Finset.antidiagonal m,
            PowerSeries.coeff p.1 (PowerSeries.mk fun n ↦ σ (n + 1)) *
              PowerSeries.coeff p.2 G =
          (-1 : A) ^ (m + 1) *
            ∑ p ∈ Finset.antidiagonal m,
              PowerSeries.coeff p.1 (PowerSeries.logDeriv F) * PowerSeries.coeff p.2 F := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_logDeriv]
      have hG2 : PowerSeries.coeff p.2 G = (-1 : A) ^ p.2 * kreftZ g s q p.2 := by
        dsimp only [G]; exact PowerSeries.coeff_mk p.2 _
      have hF2 : PowerSeries.coeff p.2 F = kreftZ g s q p.2 := by
        dsimp only [F]; exact PowerSeries.coeff_mk p.2 _
      have hpow : (-1 : A) ^ (p.1 + 1) * (-1 : A) ^ p.2 = (-1 : A) ^ (m + 1) := by
        rw [← pow_add, show p.1 + 1 + p.2 = m + 1 by omega]
      rw [hG2, hF2]
      dsimp only [σ]
      rw [Nat.cast_add, Nat.cast_one, ← hpow]
      ring
    rw [hterm, ← PowerSeries.coeff_mul, PowerSeries.logDeriv_mul F hF0,
      PowerSeries.coeff_derivative]
    have hGm : PowerSeries.coeff (m + 1) G = (-1 : A) ^ (m + 1) * kreftZ g s q (m + 1) := by
      dsimp only [G]; exact PowerSeries.coeff_mk (m + 1) _
    have hFm : PowerSeries.coeff (m + 1) F = kreftZ g s q (m + 1) := by
      dsimp only [F]; exact PowerSeries.coeff_mk (m + 1) _
    rw [hFm, hGm]
    ring
  rw [clusterCoeffB_def]
  change PowerSeries.coeff n (-PowerSeries.logOf G) =
    (-1 : A) ^ (n + 1) * PowerSeries.coeff n (PowerSeries.logOf F)
  rw [map_neg, hlogG, PowerSeries.coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0
    rw [Nat.cast_zero, inv_zero, zero_smul, neg_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf hF0,
      mul_zero]
  · have hrew :
        σ n = ((n : ℕ) : A) * ((-1 : A) ^ n * PowerSeries.coeff n (PowerSeries.logOf F)) := by
      dsimp only [σ]; ring
    rw [hrew, rat_inv_smul_natCast_mul hn0, pow_succ]
    ring

/-- Direct generating-function identity for `clusterCoeffB`:
`-log (∑ k, (-1)^k Z(k) z^(2k)) = ∑ k, b(k) z^(2k)`. -/
theorem neg_logOf_altKreftZ_sq {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : ℕ) (s : ℕ → A) (q : ℕ) :
    -PowerSeries.logOf
        (PowerSeries.mk fun k ↦
          if Even k then (-1 : A) ^ (k / 2) * kreftZ g s q (k / 2) else 0) =
      PowerSeries.mk fun k ↦ if Even k then clusterCoeffB g s q (k / 2) else 0 := by
  let G : PowerSeries A := PowerSeries.mk fun k ↦ (-1 : A) ^ k * kreftZ g s q k
  let H : PowerSeries A := PowerSeries.mk fun k ↦
    if Even k then (-1 : A) ^ (k / 2) * kreftZ g s q (k / 2) else 0
  have hG0 : PowerSeries.constantCoeff G = 1 := by
    dsimp only [G]; rw [PowerSeries.constantCoeff_mk, pow_zero, one_mul, kreftZ_zero]
  have hH0 : PowerSeries.constantCoeff H = 1 := by
    dsimp only [H]
    rw [PowerSeries.constantCoeff_mk, ite_eq_left_iff.mpr (fun h ↦ (h Even.zero).elim),
      Nat.zero_div, pow_zero, one_mul, kreftZ_zero]
  let τ : ℕ → A := fun k ↦
    if Even k then -((k : ℕ) : A) * clusterCoeffB g s q (k / 2) else 0
  have hlogH : PowerSeries.logOf H = PowerSeries.mk fun k ↦ (k : ℚ)⁻¹ • τ k := by
    refine (PowerSeries.logOf_eq_mk_iff hH0 τ).mpr ?_
    ext m
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_derivative]
    by_cases hm : Even m
    · have hm1 : ¬Even (m + 1) := fun h ↦ Nat.even_add_one.mp h hm
      have hH_rhs : PowerSeries.coeff (m + 1) H = 0 := by
        dsimp only [H]; rw [PowerSeries.coeff_mk, ite_eq_right_iff.mpr (fun h ↦ (hm1 h).elim)]
      rw [hH_rhs, zero_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [PowerSeries.coeff_mk]
      by_cases hp1 : Even (p.1 + 1)
      · have hp2 : ¬Even p.2 := fun h2 ↦ hm1 <| by
          rw [show m + 1 = (p.1 + 1) + p.2 by omega]; exact Nat.even_add.mpr (iff_of_true hp1 h2)
        have hHp2 : PowerSeries.coeff p.2 H = 0 := by
          dsimp only [H]; rw [PowerSeries.coeff_mk, ite_eq_right_iff.mpr (fun h ↦ (hp2 h).elim)]
        rw [hHp2, mul_zero]
      · have hτ : τ (p.1 + 1) = 0 := by
          dsimp only [τ]; exact ite_eq_right_iff.mpr (fun h ↦ (hp1 h).elim)
        rw [hτ, zero_mul]
    · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hm
      rw [hr]
      have hH_rhs :
          PowerSeries.coeff (2 * r + 1 + 1) H = (-1 : A) ^ (r + 1) * kreftZ g s q (r + 1) := by
        dsimp only [H]
        rw [PowerSeries.coeff_mk,
          ite_eq_left_iff.mpr (fun h ↦ (h ⟨r + 1, by omega⟩).elim),
          show (2 * r + 1 + 1) / 2 = r + 1 by omega]
      have hfilt :
          ∑ p ∈ Finset.antidiagonal (2 * r + 1),
              PowerSeries.coeff p.1 (PowerSeries.mk fun n ↦ τ (n + 1)) *
                PowerSeries.coeff p.2 H =
            ∑ p ∈ (Finset.antidiagonal (2 * r + 1)).filter
                (fun p ↦ Even (p.1 + 1) ∧ Even p.2),
              PowerSeries.coeff p.1 (PowerSeries.mk fun n ↦ τ (n + 1)) *
                PowerSeries.coeff p.2 H := by
        symm
        refine Finset.sum_filter_of_ne fun p _ hne ↦ ?_
        rw [PowerSeries.coeff_mk] at hne
        refine ⟨?_, ?_⟩
        · by_contra h1
          apply hne
          have hτ : τ (p.1 + 1) = 0 := by
            dsimp only [τ]; exact ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)
          rw [hτ, zero_mul]
        · by_contra h2
          apply hne
          have hHp : PowerSeries.coeff p.2 H = 0 := by
            dsimp only [H]; rw [PowerSeries.coeff_mk, ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
          rw [hHp, mul_zero]
      have hbij :
          ∑ p ∈ (Finset.antidiagonal (2 * r + 1)).filter
              (fun p ↦ Even (p.1 + 1) ∧ Even p.2),
            PowerSeries.coeff p.1 (PowerSeries.mk fun n ↦ τ (n + 1)) *
              PowerSeries.coeff p.2 H =
          ∑ w ∈ Finset.antidiagonal r,
            (2 : A) * (PowerSeries.coeff w.1 (PowerSeries.logDeriv G) *
              PowerSeries.coeff w.2 G) := by
        symm
        refine Finset.sum_bij (fun w _ ↦ (2 * w.1 + 1, 2 * w.2)) ?_ ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_antidiagonal] at hw
          rw [Finset.mem_filter, Finset.mem_antidiagonal]
          exact ⟨by omega, ⟨w.1 + 1, by omega⟩, ⟨w.2, by omega⟩⟩
        · intro w₁ _ w₂ _ heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          exact Prod.ext (by omega) (by omega)
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
          rcases hp with ⟨hsum, ⟨a, ha⟩, ⟨b, hb⟩⟩
          exact ⟨(a - 1, b), Finset.mem_antidiagonal.mpr (by omega),
            Prod.ext (by omega) (by omega)⟩
        · intro w _
          rw [PowerSeries.coeff_mk, PowerSeries.coeff_logDeriv]
          have hGw2 : PowerSeries.coeff w.2 G = (-1 : A) ^ w.2 * kreftZ g s q w.2 := by
            dsimp only [G]; exact PowerSeries.coeff_mk w.2 _
          have hHw2 : PowerSeries.coeff (2 * w.2) H = (-1 : A) ^ w.2 * kreftZ g s q w.2 := by
            dsimp only [H]
            rw [PowerSeries.coeff_mk, ite_eq_left_iff.mpr (fun h ↦ (h ⟨w.2, by omega⟩).elim),
              show 2 * w.2 / 2 = w.2 by omega]
          have hτw1 : τ (2 * w.1 + 1 + 1) =
              -((2 * (w.1 + 1) : ℕ) : A) * clusterCoeffB g s q (w.1 + 1) := by
            dsimp only [τ]
            rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨w.1 + 1, by omega⟩).elim),
              show (2 * w.1 + 1 + 1) / 2 = w.1 + 1 by omega,
              show 2 * w.1 + 1 + 1 = 2 * (w.1 + 1) by omega]
          have hB : clusterCoeffB g s q (w.1 + 1) =
              -PowerSeries.coeff (w.1 + 1) (PowerSeries.logOf G) := by
            rw [clusterCoeffB_def, map_neg]
          dsimp only
          rw [PowerSeries.coeff_mk, hHw2, hτw1, hB, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
            Nat.cast_two]
          ring
      rw [hfilt, hbij, ← Finset.mul_sum, ← PowerSeries.coeff_mul,
        PowerSeries.logDeriv_mul G hG0, PowerSeries.coeff_derivative, hH_rhs]
      have hGr1 : PowerSeries.coeff (r + 1) G = (-1 : A) ^ (r + 1) * kreftZ g s q (r + 1) := by
        dsimp only [G]; exact PowerSeries.coeff_mk (r + 1) _
      rw [hGr1, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
      ring
  ext k
  change PowerSeries.coeff k (-PowerSeries.logOf H) =
    PowerSeries.coeff k
      (PowerSeries.mk fun j ↦ if Even j then clusterCoeffB g s q (j / 2) else 0)
  rw [map_neg, hlogH, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hk0 : k = 0
  · subst hk0
    rw [Nat.cast_zero, inv_zero, zero_smul, neg_zero,
      ite_eq_left_iff.mpr (fun h ↦ (h Even.zero).elim), Nat.zero_div, clusterCoeffB_zero]
  · by_cases hk : Even k
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)]
      dsimp only [τ]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), neg_mul, smul_neg, neg_neg,
        rat_inv_smul_natCast_mul hk0]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]
      dsimp only [τ]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim), smul_zero, neg_zero]

/-- The `g`-exclusion Hamiltonian `F(u) v + v^(1 - g) G(u)` in `QuantumTorus Q`. -/
noncomputable def quantumExclusionHamiltonian {R : Type*} [CommRing R] (Q : Rˣ) (g : ℕ)
    (F G : QuantumTorus Q) : QuantumTorus Q :=
  F * QuantumTorus.y Q +
    ((QuantumTorus.yUnit Q ^ (1 - (g : ℤ)) : (QuantumTorus Q)ˣ) : QuantumTorus Q) * G

theorem quantumExclusionHamiltonian_def {R : Type*} [CommRing R] (Q : Rˣ) (g : ℕ)
    (F G : QuantumTorus Q) :
    quantumExclusionHamiltonian Q g F G =
      F * QuantumTorus.y Q +
        ((QuantumTorus.yUnit Q ^ (1 - (g : ℤ)) : (QuantumTorus Q)ˣ) : QuantumTorus Q) * G := by
  rfl

/-- At `g = 2`, `F(u) = 1 - u`, `G(u) = 1 - u⁻¹`, the `g`-exclusion Hamiltonian specializes to
the deformed Hofstadter Hamiltonian `-u v - v⁻¹ u⁻¹ + v + v⁻¹`. -/
theorem quantumExclusionHamiltonian_hofstadter {R : Type*} [CommRing R] (Q : Rˣ) :
    quantumExclusionHamiltonian Q 2 (1 - QuantumTorus.x Q) (1 - QuantumTorus.xInv Q) =
      -(QuantumTorus.x Q * QuantumTorus.y Q) - QuantumTorus.yInv Q * QuantumTorus.xInv Q +
        QuantumTorus.y Q + QuantumTorus.yInv Q := by
  rw [quantumExclusionHamiltonian_def]
  have hy : ((QuantumTorus.yUnit Q ^ (1 - ((2 : ℕ) : ℤ)) : (QuantumTorus Q)ˣ) : QuantumTorus Q) =
      QuantumTorus.yInv Q := by
    rw [QuantumTorus.val_yUnit_zpow, QuantumTorus.yInv_def]
    norm_num
  rw [hy, sub_mul, mul_sub, one_mul, mul_one]
  abel

end Papers.arxiv_2110_09394
