module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Pattern
   occurrences in k-ary words revisited: A few new and old observations", arXiv:2102.00443,
   https://arxiv.org/abs/2102.00443, DOI: https://doi.org/10.1016/j.jcta.2022.105596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.PatternOccurrence
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.NormNum

/-!
# Word Wilf-Equivalence of `123` and `132` via Weak Left-to-Right Minima Skeletons

Formalizes the bijection proving `f_0^{123}([k]^n) = f_0^{132}([k]^n)` (`main.tex:228`,
`arXiv:2102.00443`) for all `k n : ℕ`, together with a concrete witness refuting the literal
printed Burstein formula at `main.tex:228` (`k = 2, n = 1` gives `12 ≠ 2`) and confirming the
corrected `binom(2(k - 2 - m), k - 2 - m)` version at `(k, n) = (2, 1)` and `(3, 3)`.

## Main declarations

- `card_exactOccWords_perm123_eq_perm132`: `f_0^{123}([k]^n) = f_0^{132}([k]^n)` for all `k n : ℕ`.
- `bursteinLine228Literal`, `bursteinLine228Literal_def`: literal formula quoted at
  `main.tex:228`.
- `bursteinLine228Corrected`, `bursteinLine228Corrected_def`: corrected Burstein formula.
- `burstein_line228_typo_witness`: numerical witness at `(k, n) = (2, 1)` and `(3, 3)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00443`), Corollary 1.3
example on line 228 (`f_0^{123}([k]^n) = f_0^{132}([k]^n)`).

## Formalization notes

- **Line 228 typographical slip**: `main.tex:228` quotes Burstein's formula with inner binomial
  `\binom{2k - 2m}{k - m}` instead of `\binom{2(k - 2 - m)}{k - 2 - m}`, evaluated against the
  actual enumeration in `burstein_line228_typo_witness` (`k = 2, n = 1` gives `12 ≠ 2`, while the
  corrected expression matches `2` at `(2, 1)` and `26` at `(3, 3)`).
-/

public section

namespace Papers.arxiv_2102_00443

open List

section SkeletonInduction

private abbrev Good123 (k m : ℕ) (ms : Fin m → ℕ) : Type :=
  { x : Fin m → Fin k //
    (∀ r : Fin m, ms r < (x r).val) ∧
    (∀ i j : Fin m, i < j → (x j).val ≤ (x i).val) }

private abbrev Good132 (k m : ℕ) (ms : Fin m → ℕ) : Type :=
  { y : Fin m → Fin k //
    (∀ r : Fin m, ms r < (y r).val) ∧
    (∀ a b : Fin m, a < b → ¬ (ms a < (y b).val ∧ (y b).val < (y a).val)) }

private def collapseVal (m₁ v z : ℕ) : ℕ :=
  if z ≤ m₁ then z else z - (v - m₁ - 1)

private def expandVal (m₁ v w : ℕ) : ℕ :=
  if w ≤ m₁ then w else w + (v - m₁ - 1)

private lemma collapseVal_lt {k m₁ v z : ℕ} (hm₁v : m₁ < v) (hvk : v < k)
    (hzk : z < k) (_hz : z ≤ m₁ ∨ v ≤ z) :
    collapseVal m₁ v z < k - (v - m₁ - 1) := by
  unfold collapseVal; split_ifs <;> omega

private lemma expandVal_lt {k m₁ v w : ℕ} (hm₁v : m₁ < v) (hvk : v < k)
    (hw : w < k - (v - m₁ - 1)) : expandVal m₁ v w < k := by
  unfold expandVal; split_ifs <;> omega

private lemma expandVal_mem {m₁ v w : ℕ} (hm₁v : m₁ < v) :
    expandVal m₁ v w ≤ m₁ ∨ v ≤ expandVal m₁ v w := by
  unfold expandVal; split_ifs with h <;> [exact Or.inl h; exact Or.inr (by omega)]

private lemma collapseVal_expandVal {m₁ v w : ℕ} (_hm₁v : m₁ < v) :
    collapseVal m₁ v (expandVal m₁ v w) = w := by
  unfold collapseVal expandVal; split_ifs <;> omega

private lemma expandVal_collapseVal {m₁ v z : ℕ} (hm₁v : m₁ < v) (hz : z ≤ m₁ ∨ v ≤ z) :
    expandVal m₁ v (collapseVal m₁ v z) = z := by
  unfold collapseVal expandVal; split_ifs <;> omega

private lemma expandVal_lt_iff {m₁ v w₁ w₂ : ℕ} (_hm₁v : m₁ < v) :
    expandVal m₁ v w₁ < expandVal m₁ v w₂ ↔ w₁ < w₂ := by
  unfold expandVal; split_ifs <;> omega

private lemma lt_expandVal_iff {u m₁ v w : ℕ} (hum₁ : u ≤ m₁) (_hm₁v : m₁ < v) :
    u < expandVal m₁ v w ↔ u < w := by
  unfold expandVal; split_ifs <;> omega

private def equivGood123Succ (k m : ℕ) (ms : Fin (m + 1) → ℕ) :
    Good123 k (m + 1) ms ≃
      Σ v : Finset.Ico (ms 0 + 1) k, Good123 (v.1 + 1) m (fun r ↦ ms r.succ) where
  toFun x :=
    let v : ℕ := (x.1 0).val
    let x' : Fin m → Fin (v + 1) := fun r ↦
      ⟨(x.1 r.succ).val, Nat.lt_succ_of_le (x.2.2 0 r.succ (Fin.succ_pos r))⟩
    ⟨⟨v, Finset.mem_Ico.mpr ⟨x.2.1 0, (x.1 0).isLt⟩⟩, ⟨x', fun r ↦ x.2.1 r.succ,
      fun i j hij ↦ x.2.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
  invFun
    | ⟨⟨v, hv⟩, x'⟩ => by
      have hvk : v < k := (Finset.mem_Ico.mp hv).2
      have hm₁v : ms 0 < v := (Finset.mem_Ico.mp hv).1
      let x : Fin (m + 1) → Fin k :=
        Fin.cases ⟨v, hvk⟩ fun r ↦ ⟨(x'.1 r).val, Nat.lt_of_lt_of_le (x'.1 r).isLt hvk⟩
      refine ⟨x, Fin.cases hm₁v x'.2.1, fun i j hij ↦ ?_⟩
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ r => exact Nat.lt_succ_iff.mp (x'.1 r).isLt
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j => exact x'.2.2 i j (Fin.succ_lt_succ_iff.mp hij)
  left_inv x := Subtype.ext <| funext fun r ↦ Fin.ext <| by
    induction r using Fin.cases <;> rfl
  right_inv
    | ⟨⟨v, hv⟩, x'⟩ => Sigma.ext rfl <| heq_of_eq <| Subtype.ext <| funext fun r ↦ Fin.ext rfl

private def equivGood132Succ (k m : ℕ) (ms : Fin (m + 1) → ℕ)
    (hms_le : ∀ r : Fin m, ms r.succ ≤ ms 0) :
    Good132 k (m + 1) ms ≃
      Σ v : Finset.Ico (ms 0 + 1) k,
        Good132 (k - (v.1 - ms 0 - 1)) m (fun r ↦ ms r.succ) where
  toFun y := by
    let m₁ := ms 0
    let v : ℕ := (y.1 0).val
    have hm₁v : m₁ < v := y.2.1 0
    have hvk : v < k := (y.1 0).isLt
    have hz : ∀ r : Fin m, (y.1 r.succ).val ≤ m₁ ∨ v ≤ (y.1 r.succ).val := fun r ↦ by
      have hnot := y.2.2 0 r.succ (Fin.succ_pos r)
      change ¬ (m₁ < (y.1 r.succ).val ∧ (y.1 r.succ).val < v) at hnot
      omega
    let y' : Fin m → Fin (k - (v - m₁ - 1)) := fun r ↦
      ⟨collapseVal m₁ v (y.1 r.succ).val, collapseVal_lt hm₁v hvk (y.1 r.succ).isLt (hz r)⟩
    have hexp : ∀ r : Fin m, expandVal m₁ v (y' r).val = (y.1 r.succ).val := fun r ↦
      expandVal_collapseVal hm₁v (hz r)
    refine ⟨⟨v, Finset.mem_Ico.mpr ⟨hm₁v, hvk⟩⟩, ⟨y', fun r ↦ ?_, fun a b hab ↦ ?_⟩⟩
    · have hyr := y.2.1 r.succ
      rwa [← hexp r, lt_expandVal_iff (hms_le r) hm₁v] at hyr
    · have hyab := y.2.2 a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab)
      change ¬ (ms a.succ < (y.1 b.succ).val ∧ (y.1 b.succ).val < (y.1 a.succ).val) at hyab
      rwa [← hexp a, ← hexp b, lt_expandVal_iff (hms_le a) hm₁v, expandVal_lt_iff hm₁v] at hyab
  invFun
    | ⟨⟨v, hv⟩, y'⟩ => by
      let m₁ := ms 0
      have hm₁v : m₁ < v := (Finset.mem_Ico.mp hv).1
      have hvk : v < k := (Finset.mem_Ico.mp hv).2
      let y : Fin (m + 1) → Fin k :=
        Fin.cases ⟨v, hvk⟩ fun r ↦
          ⟨expandVal m₁ v (y'.1 r).val, expandVal_lt hm₁v hvk (y'.1 r).isLt⟩
      refine ⟨y, ?_, ?_⟩
      · intro i
        induction i using Fin.cases with
        | zero => exact hm₁v
        | succ r =>
          change ms r.succ < expandVal m₁ v (y'.1 r).val
          rw [lt_expandVal_iff (hms_le r) hm₁v]
          exact y'.2.1 r
      · intro a b hab
        induction a using Fin.cases with
        | zero =>
          induction b using Fin.cases with
          | zero => exact absurd hab (lt_irrefl _)
          | succ r =>
            change ¬ (m₁ < expandVal m₁ v (y'.1 r).val ∧ expandVal m₁ v (y'.1 r).val < v)
            rcases expandVal_mem hm₁v (w := (y'.1 r).val) with hle | hge <;> omega
        | succ a =>
          induction b using Fin.cases with
          | zero => exact absurd hab (Fin.not_lt_zero _)
          | succ b =>
            change ¬ (ms a.succ < expandVal m₁ v (y'.1 b).val ∧
              expandVal m₁ v (y'.1 b).val < expandVal m₁ v (y'.1 a).val)
            rw [lt_expandVal_iff (hms_le a) hm₁v, expandVal_lt_iff hm₁v]
            exact y'.2.2 a b (Fin.succ_lt_succ_iff.mp hab)
  left_inv y := Subtype.ext <| funext fun r ↦ Fin.ext <| by
    induction r using Fin.cases with
    | zero => rfl
    | succ r =>
      have hnot := y.2.2 0 r.succ (Fin.succ_pos r)
      have hz : (y.1 r.succ).val ≤ ms 0 ∨ (y.1 0).val ≤ (y.1 r.succ).val := by
        change ¬ (ms 0 < (y.1 r.succ).val ∧ (y.1 r.succ).val < (y.1 0).val) at hnot
        omega
      exact expandVal_collapseVal (y.2.1 0) hz
  right_inv
    | ⟨⟨v, hv⟩, y'⟩ => Sigma.ext rfl <| heq_of_eq <| Subtype.ext <| funext fun r ↦ Fin.ext <|
      collapseVal_expandVal (Finset.mem_Ico.mp hv).1

private theorem card_good123_eq_card_good132 :
    ∀ (m k : ℕ) (ms : Fin m → ℕ),
      (∀ i j : Fin m, i < j → ms j ≤ ms i) →
      (∀ r : Fin m, ms r < k) →
      Fintype.card (Good123 k m ms) = Fintype.card (Good132 k m ms)
  | 0, k, ms, _, _ =>
    Fintype.card_congr ⟨
      fun _ ↦ ⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun a ↦ Fin.elim0 a⟩,
      fun _ ↦ ⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun i ↦ Fin.elim0 i⟩,
      fun _ ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r),
      fun _ ↦ Subtype.ext (funext fun r ↦ Fin.elim0 r)⟩
  | m + 1, k, ms, hms_dec, hms_lt => by
    have hms_le : ∀ r : Fin m, ms r.succ ≤ ms 0 := fun r ↦ hms_dec 0 r.succ (Fin.succ_pos r)
    have hms'_dec : ∀ i j : Fin m, i < j → ms j.succ ≤ ms i.succ := fun i j hij ↦
      hms_dec i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    rw [Fintype.card_congr (equivGood123Succ k m ms),
      Fintype.card_congr (equivGood132Succ k m ms hms_le)]
    simp only [Fintype.card_sigma, Finset.univ_eq_attach]
    rw [Finset.sum_attach (Finset.Ico (ms 0 + 1) k)
        (fun v ↦ Fintype.card (Good123 (v + 1) m (fun r ↦ ms r.succ))),
      Finset.sum_attach (Finset.Ico (ms 0 + 1) k)
        (fun v ↦ Fintype.card (Good132 (k - (v - ms 0 - 1)) m (fun r ↦ ms r.succ)))]
    refine Finset.sum_bij (fun v _ ↦ k + ms 0 - v)
      (fun v hv ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hv; omega))
      (fun v₁ hv₁ v₂ hv₂ h ↦ by
        have h1 := Finset.mem_Ico.mp hv₁; have h2 := Finset.mem_Ico.mp hv₂; omega)
      (fun w hw ↦ ⟨k + ms 0 - w,
        Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hw; omega),
        by have := Finset.mem_Ico.mp hw; omega⟩)
      (fun v hv ↦ ?_)
    have hv' := Finset.mem_Ico.mp hv
    have heq : k - (k + ms 0 - v - ms 0 - 1) = v + 1 := by omega
    rw [heq]
    exact card_good123_eq_card_good132 m (v + 1) (fun r ↦ ms r.succ)
      hms'_dec (fun r ↦ lt_of_le_of_lt (hms_le r) (by omega))

end SkeletonInduction

section MinimaSkeleton

private def scanMinAux {k : ℕ} :
    Option (Fin k) → List (Fin k) → List (Option (Fin k)) × List (Fin k) × List (Fin k)
  | _, [] => ([], [], [])
  | none, a :: w =>
    let res := scanMinAux (some a) w
    (some a :: res.1, res.2.1, res.2.2)
  | some m, a :: w =>
    if a ≤ m then
      let res := scanMinAux (some a) w
      (some a :: res.1, res.2.1, res.2.2)
    else
      let res := scanMinAux (some m) w
      (none :: res.1, m :: res.2.1, a :: res.2.2)

private def activeMinsAux {k : ℕ} : Option (Fin k) → List (Option (Fin k)) → List (Fin k)
  | _, [] => []
  | _, some a :: sk => activeMinsAux (some a) sk
  | none, none :: sk => activeMinsAux none sk
  | some m, none :: sk => m :: activeMinsAux (some m) sk

private def reconstructAux {k : ℕ} : List (Option (Fin k)) → List (Fin k) → List (Fin k)
  | [], _ => []
  | some a :: sk, xs => a :: reconstructAux sk xs
  | none :: _, [] => []
  | none :: sk, x :: xs => x :: reconstructAux sk xs

private def isValidSkelAux {k : ℕ} : Option (Fin k) → List (Option (Fin k)) → Bool
  | _, [] => true
  | none, some a :: sk => isValidSkelAux (some a) sk
  | none, none :: _ => false
  | some m, some a :: sk => decide (a ≤ m) && isValidSkelAux (some a) sk
  | some m, none :: sk => isValidSkelAux (some m) sk

private lemma scanMinAux_length_fst {k : ℕ} (curMin : Option (Fin k)) (w : List (Fin k)) :
    (scanMinAux curMin w).1.length = w.length := by
  induction w generalizing curMin with
  | nil => rfl
  | cons a w ih =>
    cases curMin with
    | none => simp [scanMinAux, ih]
    | some m => by_cases h : a ≤ m <;> simp [scanMinAux, h, ih]

private lemma scanMinAux_activeMins {k : ℕ} (curMin : Option (Fin k)) (w : List (Fin k)) :
    (scanMinAux curMin w).2.1 = activeMinsAux curMin (scanMinAux curMin w).1 := by
  induction w generalizing curMin with
  | nil => rfl
  | cons a w ih =>
    cases curMin with
    | none => simp [scanMinAux, activeMinsAux, ih]
    | some m => by_cases h : a ≤ m <;> simp [scanMinAux, activeMinsAux, h, ih]

private lemma scanMinAux_length_snd {k : ℕ} (curMin : Option (Fin k)) (w : List (Fin k)) :
    (scanMinAux curMin w).2.2.length = (scanMinAux curMin w).2.1.length := by
  induction w generalizing curMin with
  | nil => rfl
  | cons a w ih =>
    cases curMin with
    | none => simp [scanMinAux, ih]
    | some m => by_cases h : a ≤ m <;> simp [scanMinAux, h, ih]

private lemma reconstructAux_scanMinAux {k : ℕ} (curMin : Option (Fin k)) (w : List (Fin k)) :
    reconstructAux (scanMinAux curMin w).1 (scanMinAux curMin w).2.2 = w := by
  induction w generalizing curMin with
  | nil => rfl
  | cons a w ih =>
    cases curMin with
    | none => simp [scanMinAux, reconstructAux, ih]
    | some m => by_cases h : a ≤ m <;> simp [scanMinAux, reconstructAux, h, ih]

private lemma isValidSkelAux_scanMinAux {k : ℕ} (curMin : Option (Fin k)) (w : List (Fin k)) :
    isValidSkelAux curMin (scanMinAux curMin w).1 = true := by
  induction w generalizing curMin with
  | nil => rfl
  | cons a w ih =>
    cases curMin with
    | none => simp [scanMinAux, isValidSkelAux, ih]
    | some m => by_cases h : a ≤ m <;> simp [scanMinAux, isValidSkelAux, h, ih]

private lemma scanMinAux_lt {k : ℕ} (curMin : Option (Fin k)) (w : List (Fin k)) :
    List.Forall₂ (· < ·) (scanMinAux curMin w).2.1 (scanMinAux curMin w).2.2 := by
  induction w generalizing curMin with
  | nil => exact List.Forall₂.nil
  | cons a w ih =>
    cases curMin with
    | none => simp [scanMinAux, ih]
    | some m =>
      by_cases h : a ≤ m
      · simp [scanMinAux, h, ih]
      · simp only [scanMinAux, h, ↓reduceIte]
        exact List.Forall₂.cons (lt_of_not_ge h) (ih (some m))

private lemma getElem_of_forall₂ {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, List.Forall₂ R l₁ l₂ →
      ∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), R l₁[i] l₂[i]
  | _ :: _, _ :: _, List.Forall₂.cons h _, 0, _, _ => h
  | _ :: _, _ :: _, List.Forall₂.cons _ hs, i + 1, h₁, h₂ =>
    getElem_of_forall₂ hs i (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

private lemma forall₂_of_fin {α : Type*} {R : α → α → Prop} :
    ∀ (ms : List α) (x : Fin ms.length → α),
      (∀ r : Fin ms.length, R ms[r.val] (x r)) → List.Forall₂ R ms (List.ofFn x)
  | [], _, _ => List.Forall₂.nil
  | _ :: ms, x, hx => by
    rw [List.ofFn_succ]
    exact List.Forall₂.cons (by simpa using hx 0)
      (forall₂_of_fin ms (fun r ↦ x r.succ) fun r ↦ by simpa using hx r.succ)

private lemma activeMinsAux_pairwise {k : ℕ} :
    ∀ (curMin : Option (Fin k)) (sk : List (Option (Fin k))),
      isValidSkelAux curMin sk = true →
      (activeMinsAux curMin sk).Pairwise (· ≥ ·) ∧
      (∀ m : Fin k, curMin = some m → ∀ x ∈ activeMinsAux curMin sk, x ≤ m) := by
  intro curMin sk
  induction sk generalizing curMin with
  | nil => simp [activeMinsAux]
  | cons o sk ih =>
    rcases o with _ | a
    · cases curMin with
      | none => simp [isValidSkelAux]
      | some m =>
        simp only [isValidSkelAux, activeMinsAux]
        intro hsk
        obtain ⟨ihp, ihm⟩ := ih (some m) hsk
        refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ ihm m rfl x hx, ihp⟩, fun m' hm' x hx ↦ ?_⟩
        cases hm'
        rcases List.mem_cons.mp hx with rfl | hx <;> [exact le_rfl; exact ihm m rfl x hx]
    · cases curMin with
      | none =>
        simp only [isValidSkelAux, activeMinsAux]
        intro hsk
        exact ⟨(ih (some a) hsk).1, fun _ h ↦ by cases h⟩
      | some m =>
        simp only [isValidSkelAux, Bool.and_eq_true, decide_eq_true_eq, activeMinsAux]
        rintro ⟨ham, hsk⟩
        obtain ⟨ihp, ihm⟩ := ih (some a) hsk
        exact ⟨ihp, fun m' hm' x hx ↦ by cases hm'; exact (ihm a rfl x hx).trans ham⟩

private lemma scanMinAux_reconstructAux {k : ℕ} :
    ∀ (curMin : Option (Fin k)) (sk : List (Option (Fin k))) (xs : List (Fin k)),
      isValidSkelAux curMin sk = true →
      List.Forall₂ (· < ·) (activeMinsAux curMin sk) xs →
      scanMinAux curMin (reconstructAux sk xs) = (sk, activeMinsAux curMin sk, xs) := by
  intro curMin sk
  induction sk generalizing curMin with
  | nil => intro xs _ hlt; cases hlt; rfl
  | cons o sk ih =>
    intro xs hsk hlt
    rcases o with _ | a
    · cases curMin with
      | none => simp [isValidSkelAux] at hsk
      | some m =>
        simp only [isValidSkelAux] at hsk
        simp only [activeMinsAux] at hlt
        cases hlt with
        | cons hmx hlt' =>
          have hnot : ¬ (_ ≤ m) := not_le_of_gt hmx
          simp only [reconstructAux, scanMinAux, activeMinsAux, hnot, ↓reduceIte]
          rw [ih (some m) _ hsk hlt']
    · cases curMin with
      | none =>
        simp only [isValidSkelAux] at hsk
        simp only [activeMinsAux] at hlt
        simp only [reconstructAux, scanMinAux, activeMinsAux]
        rw [ih (some a) xs hsk hlt]
      | some m =>
        simp only [isValidSkelAux, Bool.and_eq_true, decide_eq_true_eq] at hsk
        simp only [activeMinsAux] at hlt
        simp only [reconstructAux, scanMinAux, activeMinsAux, hsk.1, ↓reduceIte]
        rw [ih (some a) xs hsk.2 hlt]

private lemma mem_scanMinAux_xs_subset {k : ℕ} :
    ∀ (curMin : Option (Fin k)) (w : List (Fin k)) {x : Fin k},
      x ∈ (scanMinAux curMin w).2.2 → x ∈ w := by
  intro curMin w
  induction w generalizing curMin with
  | nil => simp [scanMinAux]
  | cons a w ih =>
    intro x hx
    cases curMin with
    | none => simp only [scanMinAux] at hx; exact List.mem_cons_of_mem a (ih (some a) hx)
    | some m =>
      by_cases h : a ≤ m
      · simp only [scanMinAux, h, ↓reduceIte] at hx
        exact List.mem_cons_of_mem a (ih (some a) hx)
      · simp only [scanMinAux, h, ↓reduceIte] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih (some m) hx')

private lemma mem_w_le_or_mem_xs {k : ℕ} :
    ∀ (m : Fin k) (w : List (Fin k)) {z : Fin k},
      z ∈ w → z ≤ m ∨ z ∈ (scanMinAux (some m) w).2.2 := by
  intro m w
  induction w generalizing m with
  | nil => simp
  | cons a w ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzw
    · by_cases h : z ≤ m
      · exact Or.inl h
      · simp only [scanMinAux, h, ↓reduceIte]; exact Or.inr List.mem_cons_self
    · by_cases h : a ≤ m
      · simp only [scanMinAux, h, ↓reduceIte]
        rcases ih a hzw with hza | hzx
        · exact Or.inl (hza.trans h)
        · exact Or.inr hzx
      · simp only [scanMinAux, h, ↓reduceIte]
        rcases ih m hzw with hzm | hzx
        · exact Or.inl hzm
        · exact Or.inr (List.mem_cons_of_mem a hzx)

private lemma forall_fin_succ_triple {α : Type*} (a : α) (w : List α) (P : α → α → α → Prop) :
    (∀ i₀ i₁ i₂ : Fin (a :: w).length, i₀ < i₁ → i₁ < i₂ →
      P (a :: w)[i₀] (a :: w)[i₁] (a :: w)[i₂]) ↔
    (∀ j₁ j₂ : Fin w.length, j₁ < j₂ → P a w[j₁] w[j₂]) ∧
    (∀ j₀ j₁ j₂ : Fin w.length, j₀ < j₁ → j₁ < j₂ → P w[j₀] w[j₁] w[j₂]) := by
  constructor
  · intro h
    exact ⟨fun j₁ j₂ hj ↦ h 0 j₁.succ j₂.succ (Fin.succ_pos j₁) (Fin.succ_lt_succ_iff.mpr hj),
      fun j₀ j₁ j₂ h01 h12 ↦ h j₀.succ j₁.succ j₂.succ
        (Fin.succ_lt_succ_iff.mpr h01) (Fin.succ_lt_succ_iff.mpr h12)⟩
  · rintro ⟨h0, h1⟩ i₀ i₁ i₂ h01 h12
    induction i₀ using Fin.cases with
    | zero =>
      induction i₁ using Fin.cases with
      | zero => exact absurd h01 (lt_irrefl _)
      | succ j₁ =>
        induction i₂ using Fin.cases with
        | zero => exact absurd h12 (Fin.not_lt_zero _)
        | succ j₂ => exact h0 j₁ j₂ (Fin.succ_lt_succ_iff.mp h12)
    | succ j₀ =>
      induction i₁ using Fin.cases with
      | zero => exact absurd h01 (Fin.not_lt_zero _)
      | succ j₁ =>
        induction i₂ using Fin.cases with
        | zero => exact absurd h12 (Fin.not_lt_zero _)
        | succ j₂ =>
          exact h1 j₀ j₁ j₂ (Fin.succ_lt_succ_iff.mp h01) (Fin.succ_lt_succ_iff.mp h12)

private lemma forall_fin_succ_pair {α : Type*} (a : α) (w : List α) (Q : α → α → Prop) :
    (∀ j₁ j₂ : Fin (a :: w).length, j₁ < j₂ → Q (a :: w)[j₁] (a :: w)[j₂]) ↔
    (∀ j : Fin w.length, Q a w[j]) ∧
    (∀ j₁ j₂ : Fin w.length, j₁ < j₂ → Q w[j₁] w[j₂]) := by
  constructor
  · intro h
    exact ⟨fun j ↦ h 0 j.succ (Fin.succ_pos j),
      fun j₁ j₂ hj ↦ h j₁.succ j₂.succ (Fin.succ_lt_succ_iff.mpr hj)⟩
  · rintro ⟨h0, h1⟩ j₁ j₂ hj
    induction j₁ using Fin.cases with
    | zero =>
      induction j₂ using Fin.cases with
      | zero => exact absurd hj (lt_irrefl _)
      | succ j => exact h0 j
    | succ k₁ =>
      induction j₂ using Fin.cases with
      | zero => exact absurd hj (Fin.not_lt_zero _)
      | succ k₂ => exact h1 k₁ k₂ (Fin.succ_lt_succ_iff.mp hj)

private def No012 {k : ℕ} (curMin : Option (Fin k)) (w : List (Fin k)) : Prop :=
  (∀ i₀ i₁ i₂ : Fin w.length, i₀ < i₁ → i₁ < i₂ → ¬ (w[i₀] < w[i₁] ∧ w[i₁] < w[i₂])) ∧
  (∀ m : Fin k, curMin = some m →
    ∀ j₁ j₂ : Fin w.length, j₁ < j₂ → ¬ (m < w[j₁] ∧ w[j₁] < w[j₂]))

private def No021 {k : ℕ} (curMin : Option (Fin k)) (w : List (Fin k)) : Prop :=
  (∀ i₀ i₁ i₂ : Fin w.length, i₀ < i₁ → i₁ < i₂ → ¬ (w[i₀] < w[i₂] ∧ w[i₂] < w[i₁])) ∧
  (∀ m : Fin k, curMin = some m →
    ∀ j₁ j₂ : Fin w.length, j₁ < j₂ → ¬ (m < w[j₂] ∧ w[j₂] < w[j₁]))

private def GoodTail132 {k : ℕ} (ms xs : List (Fin k)) : Prop :=
  ∀ a b : Fin xs.length, a < b → ∀ ha : a.val < ms.length,
    ¬ (ms[a.val] < xs[b.val] ∧ xs[b.val] < xs[a.val])

private lemma no012_iff_pairwise {k : ℕ} :
    ∀ (curMin : Option (Fin k)) (w : List (Fin k)),
      No012 curMin w ↔ (scanMinAux curMin w).2.2.Pairwise (· ≥ ·) := by
  intro curMin w
  induction w generalizing curMin with
  | nil => simp [No012, scanMinAux]
  | cons a w ih =>
    cases curMin with
    | none =>
      simp only [scanMinAux]
      rw [← ih (some a)]
      simp only [No012, Option.some.injEq, forall_eq', reduceCtorEq, false_implies,
        implies_true, and_true]
      rw [forall_fin_succ_triple a w (fun x y z ↦ ¬ (x < y ∧ y < z)), and_comm]
    | some m =>
      by_cases ham : a ≤ m
      · simp only [scanMinAux, ham, ↓reduceIte]
        rw [← ih (some a)]
        simp only [No012, Option.some.injEq, forall_eq']
        rw [forall_fin_succ_triple a w (fun x y z ↦ ¬ (x < y ∧ y < z)),
          forall_fin_succ_pair a w (fun x y ↦ ¬ (m < x ∧ x < y))]
        constructor
        · rintro ⟨⟨_, h1⟩, ⟨_, _⟩⟩; exact ⟨h1, ‹_›⟩
        · rintro ⟨h1, h0⟩
          refine ⟨⟨h0, h1⟩, ⟨fun j ⟨hma, _⟩ ↦ not_lt_of_ge ham hma, ?_⟩⟩
          exact fun j₁ j₂ hj ⟨hm1, h12⟩ ↦ h0 j₁ j₂ hj ⟨lt_of_le_of_lt ham hm1, h12⟩
      · have hma : m < a := lt_of_not_ge ham
        simp only [scanMinAux, ham, ↓reduceIte, List.pairwise_cons]
        rw [← ih (some m)]
        simp only [No012, Option.some.injEq, forall_eq']
        rw [forall_fin_succ_triple a w (fun x y z ↦ ¬ (x < y ∧ y < z)),
          forall_fin_succ_pair a w (fun x y ↦ ¬ (m < x ∧ x < y))]
        have hmem_iff : (∀ j : Fin w.length, ¬ (m < a ∧ a < w[j])) ↔
            (∀ x ∈ (scanMinAux (some m) w).2.2, x ≤ a) := by
          constructor
          · intro hj x hx
            obtain ⟨j, hjw, rfl⟩ :=
              List.mem_iff_getElem.mp (mem_scanMinAux_xs_subset (some m) w hx)
            exact not_lt.mp fun haj ↦ hj ⟨j, hjw⟩ ⟨hma, haj⟩
          · intro hx j ⟨_, haj⟩
            rcases mem_w_le_or_mem_xs m w (List.getElem_mem j.isLt) with hwm | hwx
            · exact not_lt_of_ge (hwm.trans hma.le) haj
            · exact not_lt_of_ge (hx _ hwx) haj
        rw [← hmem_iff]
        constructor
        · rintro ⟨⟨_, h1⟩, ⟨hm0, hm1⟩⟩; exact ⟨hm0, ⟨h1, hm1⟩⟩
        · rintro ⟨hm0, ⟨h1, hm1⟩⟩
          exact ⟨⟨fun j₁ j₂ hj ⟨ha1, h12⟩ ↦ hm1 j₁ j₂ hj ⟨lt_trans hma ha1, h12⟩, h1⟩,
            ⟨hm0, hm1⟩⟩

private lemma goodTail132_cons {k : ℕ} (m a : Fin k) (ms xs : List (Fin k)) :
    GoodTail132 (m :: ms) (a :: xs) ↔
      (∀ b : Fin xs.length, ¬ (m < xs[b.val] ∧ xs[b.val] < a)) ∧ GoodTail132 ms xs := by
  simp only [GoodTail132]
  constructor
  · intro h
    exact ⟨fun b ↦ h 0 b.succ (Fin.succ_pos b) (Nat.zero_lt_succ _),
      fun a' b' hab ha' ↦ h a'.succ b'.succ (Fin.succ_lt_succ_iff.mpr hab) (Nat.succ_lt_succ ha')⟩
  · rintro ⟨h0, h1⟩ a' b' hab ha'
    induction a' using Fin.cases with
    | zero =>
      induction b' using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b => exact h0 b
    | succ a' =>
      induction b' using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b' => exact h1 a' b' (Fin.succ_lt_succ_iff.mp hab) (Nat.lt_of_succ_lt_succ ha')

private lemma no021_iff_goodTail132 {k : ℕ} :
    ∀ (curMin : Option (Fin k)) (w : List (Fin k)),
      No021 curMin w ↔
        GoodTail132 (scanMinAux curMin w).2.1 (scanMinAux curMin w).2.2 := by
  intro curMin w
  induction w generalizing curMin with
  | nil => simp [No021, GoodTail132, scanMinAux]
  | cons a w ih =>
    cases curMin with
    | none =>
      simp only [scanMinAux]
      rw [← ih (some a)]
      simp only [No021, Option.some.injEq, forall_eq', reduceCtorEq, false_implies,
        implies_true, and_true]
      rw [forall_fin_succ_triple a w (fun x y z ↦ ¬ (x < z ∧ z < y)), and_comm]
    | some m =>
      by_cases ham : a ≤ m
      · simp only [scanMinAux, ham, ↓reduceIte]
        rw [← ih (some a)]
        simp only [No021, Option.some.injEq, forall_eq']
        rw [forall_fin_succ_triple a w (fun x y z ↦ ¬ (x < z ∧ z < y)),
          forall_fin_succ_pair a w (fun x y ↦ ¬ (m < y ∧ y < x))]
        constructor
        · rintro ⟨⟨_, h1⟩, ⟨_, _⟩⟩; exact ⟨h1, ‹_›⟩
        · rintro ⟨h1, h0⟩
          refine ⟨⟨h0, h1⟩, ⟨fun j ⟨hmj, hja⟩ ↦ not_lt_of_ge ham (hmj.trans hja), ?_⟩⟩
          exact fun j₁ j₂ hj ⟨hm2, h21⟩ ↦ h0 j₁ j₂ hj ⟨lt_of_le_of_lt ham hm2, h21⟩
      · have hma : m < a := lt_of_not_ge ham
        simp only [scanMinAux, ham, ↓reduceIte, goodTail132_cons]
        rw [← ih (some m)]
        simp only [No021, Option.some.injEq, forall_eq']
        rw [forall_fin_succ_triple a w (fun x y z ↦ ¬ (x < z ∧ z < y)),
          forall_fin_succ_pair a w (fun x y ↦ ¬ (m < y ∧ y < x))]
        have hmem_iff : (∀ j : Fin w.length, ¬ (m < w[j] ∧ w[j] < a)) ↔
            (∀ b : Fin (scanMinAux (some m) w).2.2.length,
              ¬ (m < (scanMinAux (some m) w).2.2[b.val] ∧
                (scanMinAux (some m) w).2.2[b.val] < a)) := by
          constructor
          · intro hj b
            obtain ⟨j, hjw, hjeq⟩ := List.mem_iff_getElem.mp
              (mem_scanMinAux_xs_subset (some m) w (List.getElem_mem b.isLt))
            rw [← hjeq]
            exact hj ⟨j, hjw⟩
          · intro hb j ⟨hmj, hja⟩
            rcases mem_w_le_or_mem_xs m w (List.getElem_mem j.isLt) with hwm | hwx
            · exact not_lt_of_ge hwm hmj
            · obtain ⟨b, hbx, hbeq⟩ := List.mem_iff_getElem.mp hwx
              exact hb ⟨b, hbx⟩ ⟨hbeq ▸ hmj, hbeq ▸ hja⟩
        rw [← hmem_iff]
        constructor
        · rintro ⟨⟨_, h1⟩, ⟨hm0, hm1⟩⟩; exact ⟨hm0, ⟨h1, hm1⟩⟩
        · rintro ⟨hm0, ⟨h1, hm1⟩⟩
          exact ⟨⟨fun j₁ j₂ hj ⟨ha2, h21⟩ ↦ hm1 j₁ j₂ hj ⟨lt_trans hma ha2, h21⟩, h1⟩,
            ⟨hm0, hm1⟩⟩

private lemma avoidsWordPattern_012_iff {k : ℕ} (w : List (Fin k)) :
    AvoidsWordPattern ([0, 1, 2] : List (Fin 3)) w ↔ No012 none w := by
  rw [avoidsWordPattern_iff_forall]
  simp only [No012, reduceCtorEq, false_implies, implies_true, and_true]
  constructor
  · intro h i₀ i₁ i₂ h01 h12 ⟨hw01, hw12⟩
    let f : Fin ([0, 1, 2] : List (Fin 3)).length ↪o Fin w.length :=
      OrderEmbedding.ofStrictMono
        (fun t : Fin 3 ↦ if t = 0 then i₀ else if t = 1 then i₁ else i₂)
        fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;>
            first | exact absurd hab (by decide) | exact h01 | exact h12 | exact h01.trans h12
    have hg : StrictMono (fun t : Fin 3 ↦ w.get (f t)) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact hw01 | exact hw12 | exact hw01.trans hw12
    have hv : StrictMono ([0, 1, 2] : List (Fin 3)).get := by decide
    exact h f ((isOrderIsomorphic_def _ _).mpr fun a b ↦ hg.lt_iff_lt.trans hv.lt_iff_lt.symm)
  · intro h f hiso
    have hiso' := (isOrderIsomorphic_def _ _).mp hiso
    exact h (f 0) (f 1) (f 2) (f.strictMono (by decide)) (f.strictMono (by decide))
      ⟨(hiso' 0 1).mpr (by decide), (hiso' 1 2).mpr (by decide)⟩

private lemma avoidsWordPattern_021_iff {k : ℕ} (w : List (Fin k)) :
    AvoidsWordPattern ([0, 2, 1] : List (Fin 3)) w ↔ No021 none w := by
  rw [avoidsWordPattern_iff_forall]
  simp only [No021, reduceCtorEq, false_implies, implies_true, and_true]
  constructor
  · intro h i₀ i₁ i₂ h01 h12 ⟨hw02, hw21⟩
    let f : Fin ([0, 2, 1] : List (Fin 3)).length ↪o Fin w.length :=
      OrderEmbedding.ofStrictMono
        (fun t : Fin 3 ↦ if t = 0 then i₀ else if t = 1 then i₁ else i₂)
        fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;>
            first | exact absurd hab (by decide) | exact h01 | exact h12 | exact h01.trans h12
    let τ : Fin 3 → Fin 3 := fun t ↦ if t = 0 then 0 else if t = 1 then 2 else 1
    have hτ : ∀ t : Fin 3, τ (τ t) = t := fun t ↦ by fin_cases t <;> rfl
    have hg : StrictMono (fun t : Fin 3 ↦ w.get (f (τ t))) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact hw02 | exact hw21 | exact hw02.trans hw21
    have hv : StrictMono (fun t : Fin 3 ↦ ([0, 2, 1] : List (Fin 3)).get (τ t)) := by decide
    refine h f ((isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_)
    have h1 := hg.lt_iff_lt (a := τ a) (b := τ b)
    have h2 := hv.lt_iff_lt (a := τ a) (b := τ b)
    simpa [hτ] using h1.trans h2.symm
  · intro h f hiso
    have hiso' := (isOrderIsomorphic_def _ _).mp hiso
    exact h (f 0) (f 1) (f 2) (f.strictMono (by decide)) (f.strictMono (by decide))
      ⟨(hiso' 0 2).mpr (by decide), (hiso' 2 1).mpr (by decide)⟩

private def validSkelFinset (k n : ℕ) : Finset (List (Option (Fin k))) :=
  (List.wordsOfLength (Option (Fin k)) n).filter fun sk ↦ isValidSkelAux none sk = true

private def skelLen {k n : ℕ} (sk : ↥(validSkelFinset k n)) : ℕ :=
  (activeMinsAux none sk.1).length

private def skelMins {k n : ℕ} (sk : ↥(validSkelFinset k n)) : Fin (skelLen sk) → ℕ :=
  fun r ↦ ((activeMinsAux none sk.1)[r.val]).val

private abbrev GoodWord (k m : ℕ) (ms : Fin m → ℕ) : Type :=
  { x : Fin m → Fin k // ∀ r : Fin m, ms r < (x r).val }

private lemma sigma_goodWord_eq {k n : ℕ} {sk₁ sk₂ : ↥(validSkelFinset k n)}
    (hsk : sk₁.1 = sk₂.1)
    {x₁ : GoodWord k (skelLen sk₁) (skelMins sk₁)}
    {x₂ : GoodWord k (skelLen sk₂) (skelMins sk₂)}
    (hx : List.ofFn x₁.1 = List.ofFn x₂.1) :
    (⟨sk₁, x₁⟩ : Σ sk : ↥(validSkelFinset k n), GoodWord k (skelLen sk) (skelMins sk)) =
      ⟨sk₂, x₂⟩ := by
  have hsk' : sk₁ = sk₂ := Subtype.ext hsk
  subst hsk'
  congr 1
  exact Subtype.ext (List.ofFn_injective hx)

private def wordSkelEquiv (k n : ℕ) :
    { w : List (Fin k) // w.length = n } ≃
      Σ sk : ↥(validSkelFinset k n), GoodWord k (skelLen sk) (skelMins sk) where
  toFun w :=
    let sk : ↥(validSkelFinset k n) :=
      ⟨(scanMinAux none w.1).1,
        Finset.mem_filter.mpr
          ⟨List.mem_wordsOfLength.mpr ((scanMinAux_length_fst none w.1).trans w.2),
            isValidSkelAux_scanMinAux none w.1⟩⟩
    have hlen : (scanMinAux none w.1).2.2.length = skelLen sk := by
      rw [scanMinAux_length_snd, scanMinAux_activeMins]; rfl
    let x : GoodWord k (skelLen sk) (skelMins sk) :=
      ⟨fun r ↦ (scanMinAux none w.1).2.2[r.val]'(by omega), fun r ↦ by
        have hr := getElem_of_forall₂ (scanMinAux_lt none w.1) r.val
          (by rw [scanMinAux_activeMins]; exact r.isLt) (by omega)
        simpa [skelMins, sk, ← scanMinAux_activeMins] using hr⟩
    ⟨sk, x⟩
  invFun
    | ⟨sk, x⟩ =>
      have hsk : isValidSkelAux none sk.1 = true := (Finset.mem_filter.mp sk.2).2
      have hscan := scanMinAux_reconstructAux none sk.1 (List.ofFn x.1) hsk
        (forall₂_of_fin (activeMinsAux none sk.1) x.1 x.2)
      ⟨reconstructAux sk.1 (List.ofFn x.1), by
        rw [← scanMinAux_length_fst none (reconstructAux sk.1 (List.ofFn x.1)), hscan]
        exact List.mem_wordsOfLength.mp (Finset.mem_filter.mp sk.2).1⟩
  left_inv w := Subtype.ext <| by
    dsimp only
    have hlen : (scanMinAux none w.1).2.2.length =
        (activeMinsAux none (scanMinAux none w.1).1).length := by
      rw [scanMinAux_length_snd, scanMinAux_activeMins]
    refine (congrArg (reconstructAux (scanMinAux none w.1).1) ?_).trans
      (reconstructAux_scanMinAux none w.1)
    exact List.ext_getElem (by simp [skelLen, hlen]) fun i _ _ ↦ by simp
  right_inv
    | ⟨sk, x⟩ => by
      have hsk : isValidSkelAux none sk.1 = true := (Finset.mem_filter.mp sk.2).2
      have hscan := scanMinAux_reconstructAux none sk.1 (List.ofFn x.1) hsk
        (forall₂_of_fin (activeMinsAux none sk.1) x.1 x.2)
      refine sigma_goodWord_eq (congrArg Prod.fst hscan) ?_
      refine List.ext_getElem ?_ fun i h₁ h₂ ↦ ?_
      · simp only [List.length_ofFn, skelLen]
        exact congrArg (fun t ↦ (activeMinsAux none t.1).length) hscan
      · simp only [List.getElem_ofFn]
        have hxs : (scanMinAux none (reconstructAux sk.1 (List.ofFn x.1))).2.2 = List.ofFn x.1 :=
          congrArg (fun t ↦ t.2.2) hscan
        simp [hxs]

private lemma wordSkelEquiv_ofFn_snd (k n : ℕ) (w : { w : List (Fin k) // w.length = n }) :
    List.ofFn (wordSkelEquiv k n w).2.1 = (scanMinAux none w.1).2.2 := by
  have hlen : (scanMinAux none w.1).2.2.length =
      (activeMinsAux none (scanMinAux none w.1).1).length := by
    rw [scanMinAux_length_snd, scanMinAux_activeMins]
  simp only [wordSkelEquiv, Equiv.coe_fn_mk]
  exact List.ext_getElem (by simp [skelLen, hlen]) fun i _ _ ↦ by simp

private lemma sigma_subtype_mk_eq {S : Type*} {B : S → Type*} {P : (s : S) → B s → Prop}
    {p₁ p₂ : Σ s : S, B s} (hp : p₁ = p₂) {h₁ : P p₁.1 p₁.2} {h₂ : P p₂.1 p₂.2} :
    (⟨p₁.1, ⟨p₁.2, h₁⟩⟩ : Σ s : S, { b : B s // P s b }) = ⟨p₂.1, ⟨p₂.2, h₂⟩⟩ := by
  subst hp; rfl

private def sigmaSubtypeEquiv {A S : Type*} {B : S → Type*}
    (e : A ≃ Σ s : S, B s) (Q : A → Prop) (P : (s : S) → B s → Prop)
    (hPQ : ∀ a : A, Q a ↔ P (e a).1 (e a).2) :
    { a : A // Q a } ≃ Σ s : S, { b : B s // P s b } where
  toFun a := ⟨(e a.1).1, ⟨(e a.1).2, (hPQ a.1).mp a.2⟩⟩
  invFun
    | ⟨s, ⟨b, hb⟩⟩ => ⟨e.symm ⟨s, b⟩, by
        rw [hPQ]
        have h : e (e.symm ⟨s, b⟩) = ⟨s, b⟩ := e.apply_symm_apply ⟨s, b⟩
        rcases h1 : e (e.symm ⟨s, b⟩) with ⟨s', b'⟩
        rw [h1] at h
        cases h
        exact hb⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv
    | ⟨s, ⟨b, hb⟩⟩ => by
      dsimp only
      exact sigma_subtype_mk_eq (e.apply_symm_apply ⟨s, b⟩)

private lemma mem_exactOccWords_univ_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    [Fintype β] (v : List α) (n : ℕ) (w : List β) :
    w ∈ List.exactOccWords v 0 (Finset.univ : Finset β) n ↔
      w.length = n ∧ List.AvoidsWordPattern v w := by
  rw [List.mem_exactOccWords, List.mem_wordsOn, and_iff_left (fun _ _ ↦ Finset.mem_univ _),
    List.avoidsWordPattern_def]

/-- Wilf-equivalence of `123` (`[0, 1, 2]`) and `132` (`[0, 2, 1]`) on `k`-ary words of length `n`
(`main.tex:228`, `arXiv:2102.00443`): for every `k n : ℕ`, the number of `123`-avoiding words in
`(Fin k)^n` equals the number of `132`-avoiding words in `(Fin k)^n`. -/
theorem card_exactOccWords_perm123_eq_perm132 (k n : ℕ) :
    (List.exactOccWords ([0, 1, 2] : List (Fin 3)) 0 (Finset.univ : Finset (Fin k)) n).card =
      (List.exactOccWords ([0, 2, 1] : List (Fin 3)) 0 (Finset.univ : Finset (Fin k)) n).card := by
  let W := { w : List (Fin k) // w.length = n }
  let e123 : { w : List (Fin k) //
      w ∈ List.exactOccWords ([0, 1, 2] : List (Fin 3)) 0 (Finset.univ : Finset (Fin k)) n } ≃
      { w : W // AvoidsWordPattern ([0, 1, 2] : List (Fin 3)) w.1 } :=
    { toFun := fun w ↦ ⟨⟨w.1, ((mem_exactOccWords_univ_iff _ n w.1).mp w.2).1⟩,
        ((mem_exactOccWords_univ_iff _ n w.1).mp w.2).2⟩
      invFun := fun w ↦ ⟨w.1.1, (mem_exactOccWords_univ_iff _ n w.1.1).mpr ⟨w.1.2, w.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e132 : { w : List (Fin k) //
      w ∈ List.exactOccWords ([0, 2, 1] : List (Fin 3)) 0 (Finset.univ : Finset (Fin k)) n } ≃
      { w : W // AvoidsWordPattern ([0, 2, 1] : List (Fin 3)) w.1 } :=
    { toFun := fun w ↦ ⟨⟨w.1, ((mem_exactOccWords_univ_iff _ n w.1).mp w.2).1⟩,
        ((mem_exactOccWords_univ_iff _ n w.1).mp w.2).2⟩
      invFun := fun w ↦ ⟨w.1.1, (mem_exactOccWords_univ_iff _ n w.1.1).mpr ⟨w.1.2, w.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let s123 := sigmaSubtypeEquiv (wordSkelEquiv k n)
    (fun w : W ↦ AvoidsWordPattern ([0, 1, 2] : List (Fin 3)) w.1)
    (fun sk x ↦ ∀ i j : Fin (skelLen sk), i < j → (x.1 j).val ≤ (x.1 i).val)
    fun w ↦ by
      rw [avoidsWordPattern_012_iff, no012_iff_pairwise, ← wordSkelEquiv_ofFn_snd,
        List.pairwise_iff_getElem]
      simp only [List.length_ofFn, List.getElem_ofFn]
      exact ⟨fun h i j hij ↦ h i.val j.val i.isLt j.isLt hij,
        fun h i j hi hj hij ↦ h ⟨i, hi⟩ ⟨j, hj⟩ hij⟩
  let s132 := sigmaSubtypeEquiv (wordSkelEquiv k n)
    (fun w : W ↦ AvoidsWordPattern ([0, 2, 1] : List (Fin 3)) w.1)
    (fun sk y ↦ ∀ a b : Fin (skelLen sk), a < b →
      ¬ (skelMins sk a < (y.1 b).val ∧ (y.1 b).val < (y.1 a).val))
    fun w ↦ by
      rw [avoidsWordPattern_021_iff, no021_iff_goodTail132, ← wordSkelEquiv_ofFn_snd]
      have hms : (scanMinAux none w.1).2.1 = activeMinsAux none (wordSkelEquiv k n w).1.1 :=
        scanMinAux_activeMins none w.1
      rw [hms]
      have hxs : (List.ofFn (wordSkelEquiv k n w).2.1).length =
          skelLen (wordSkelEquiv k n w).1 := List.length_ofFn
      simp only [GoodTail132, List.getElem_ofFn]
      constructor
      · intro h a b hab
        exact h (a.cast hxs.symm) (b.cast hxs.symm) hab a.isLt
      · intro h a b hab _
        exact h (a.cast hxs) (b.cast hxs) hab
  rw [← Fintype.card_coe, ← Fintype.card_coe,
    Fintype.card_congr (e123.trans s123), Fintype.card_congr (e132.trans s132)]
  simp only [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun sk _ ↦ ?_
  have g123 : { b : GoodWord k (skelLen sk) (skelMins sk) //
      ∀ i j : Fin (skelLen sk), i < j → (b.1 j).val ≤ (b.1 i).val } ≃
      Good123 k (skelLen sk) (skelMins sk) :=
    { toFun := fun b ↦ ⟨b.1.1, b.1.2, b.2⟩
      invFun := fun b ↦ ⟨⟨b.1, b.2.1⟩, b.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have g132 : { y : GoodWord k (skelLen sk) (skelMins sk) //
      ∀ a b : Fin (skelLen sk), a < b →
        ¬ (skelMins sk a < (y.1 b).val ∧ (y.1 b).val < (y.1 a).val) } ≃
      Good132 k (skelLen sk) (skelMins sk) :=
    { toFun := fun b ↦ ⟨b.1.1, b.1.2, b.2⟩
      invFun := fun b ↦ ⟨⟨b.1, b.2.1⟩, b.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr g123, Fintype.card_congr g132]
  have hsk : isValidSkelAux none sk.1 = true := (Finset.mem_filter.mp sk.2).2
  have hpair := (activeMinsAux_pairwise none sk.1 hsk).1
  refine card_good123_eq_card_good132 (skelLen sk) k (skelMins sk) (fun i j hij ↦ ?_)
    (fun r ↦ ((activeMinsAux none sk.1)[r.val]).isLt)
  exact (List.pairwise_iff_getElem).mp hpair i.val j.val i.isLt j.isLt hij

end MinimaSkeleton

section BursteinLine228Witness

/-- Literal formula quoted in `main.tex:228` (`arXiv:2102.00443`) for `f_0^{123}([k]^n)`. -/
@[expose] def bursteinLine228Literal (k n : ℕ) : ℚ :=
  (if k = 1 then 1 else 0) +
    (2 : ℚ) ^ ((n : ℤ) - 2 * ((k : ℤ) - 2)) *
      ∑ j ∈ Finset.range (k - 1), ((n + 2 * j).choose n : ℚ) *
        ∑ m ∈ Finset.Icc j (k - 2),
          (1 / ((m : ℚ) + 1)) * ((2 * m).choose m : ℚ) *
            ((2 * k - 2 * m).choose (k - m) : ℚ)

theorem bursteinLine228Literal_def (k n : ℕ) :
    bursteinLine228Literal k n =
      (if k = 1 then 1 else 0) +
        (2 : ℚ) ^ ((n : ℤ) - 2 * ((k : ℤ) - 2)) *
          ∑ j ∈ Finset.range (k - 1), ((n + 2 * j).choose n : ℚ) *
            ∑ m ∈ Finset.Icc j (k - 2),
              (1 / ((m : ℚ) + 1)) * ((2 * m).choose m : ℚ) *
                ((2 * k - 2 * m).choose (k - m) : ℚ) := rfl

/-- Corrected Burstein formula for `f_0^{123}([k]^n)`, replacing `binom(2k - 2m, k - m)`
with `binom(2(k - 2 - m), k - 2 - m)`. -/
@[expose] def bursteinLine228Corrected (k n : ℕ) : ℚ :=
  (if k = 1 then 1 else 0) +
    (2 : ℚ) ^ ((n : ℤ) - 2 * ((k : ℤ) - 2)) *
      ∑ j ∈ Finset.range (k - 1), ((n + 2 * j).choose n : ℚ) *
        ∑ m ∈ Finset.Icc j (k - 2),
          (1 / ((m : ℚ) + 1)) * ((2 * m).choose m : ℚ) *
            ((2 * (k - 2 - m)).choose (k - 2 - m) : ℚ)

theorem bursteinLine228Corrected_def (k n : ℕ) :
    bursteinLine228Corrected k n =
      (if k = 1 then 1 else 0) +
        (2 : ℚ) ^ ((n : ℤ) - 2 * ((k : ℤ) - 2)) *
          ∑ j ∈ Finset.range (k - 1), ((n + 2 * j).choose n : ℚ) *
            ∑ m ∈ Finset.Icc j (k - 2),
              (1 / ((m : ℚ) + 1)) * ((2 * m).choose m : ℚ) *
                ((2 * (k - 2 - m)).choose (k - 2 - m) : ℚ) := rfl

/-- Witness for the typographical slip in `main.tex:228` (`arXiv:2102.00443`):
at `k = 2, n = 1`, `(exactOccWords [0, 1, 2] 0 (Finset.univ : Finset (Fin 2)) 1).card = 2`,
whereas the literal printed Burstein formula evaluates to `12 ≠ 2`; replacing
`binom(2k - 2m, k - m)` with `binom(2(k - 2 - m), k - 2 - m)` yields `2` at `k = 2, n = 1`
and `26 = (exactOccWords [0, 1, 2] 0 (Finset.univ : Finset (Fin 3)) 3).card` at `k = 3, n = 3`. -/
theorem burstein_line228_typo_witness :
    (List.exactOccWords ([0, 1, 2] : List (Fin 3)) 0
      (Finset.univ : Finset (Fin 2)) 1).card = 2 ∧
    bursteinLine228Literal 2 1 = 12 ∧
    bursteinLine228Literal 2 1 ≠
      ((List.exactOccWords ([0, 1, 2] : List (Fin 3)) 0
        (Finset.univ : Finset (Fin 2)) 1).card : ℚ) ∧
    bursteinLine228Corrected 2 1 = 2 ∧
    bursteinLine228Corrected 3 3 = 26 ∧
    (List.exactOccWords ([0, 1, 2] : List (Fin 3)) 0
      (Finset.univ : Finset (Fin 3)) 3).card = 26 := by
  have h21 : (List.exactOccWords ([0, 1, 2] : List (Fin 3)) 0
      (Finset.univ : Finset (Fin 2)) 1).card = 2 := by
    have heq : List.exactOccWords ([0, 1, 2] : List (Fin 3)) 0
        (Finset.univ : Finset (Fin 2)) 1 =
        List.wordsOn (Finset.univ : Finset (Fin 2)) 1 := by
      rw [List.exactOccWords_def, Finset.filter_eq_self]
      intro w hw
      exact List.patternOccCount_eq_zero_of_length_lt
        (by rw [(List.mem_wordsOn.mp hw).1]; decide)
    rw [heq, List.card_wordsOn, Finset.card_univ, Fintype.card_fin]
    decide
  have h33 : (List.exactOccWords ([0, 1, 2] : List (Fin 3)) 0
      (Finset.univ : Finset (Fin 3)) 3).card = 26 := by
    let w₀ : List (Fin 3) := [0, 1, 2]
    have hw₀_mem : w₀ ∈ List.wordsOn (Finset.univ : Finset (Fin 3)) 3 :=
      List.mem_wordsOn.mpr ⟨rfl, fun x _ ↦ Finset.mem_univ x⟩
    have hw₀_pos : 0 < List.patternOccCount ([0, 1, 2] : List (Fin 3)) w₀ :=
      (List.patternOccCount_pos_iff _ _).mpr ⟨List.PatternOccEmbedding.refl w₀⟩
    have heq : List.exactOccWords ([0, 1, 2] : List (Fin 3)) 0
        (Finset.univ : Finset (Fin 3)) 3 =
        (List.wordsOn (Finset.univ : Finset (Fin 3)) 3).erase w₀ := by
      ext w
      rw [List.mem_exactOccWords, Finset.mem_erase, and_comm (a := w ≠ w₀)]
      refine and_congr_right fun hw ↦ ?_
      have hlen : w.length = 3 := (List.mem_wordsOn.mp hw).1
      constructor
      · intro hcnt hweq
        rw [hweq] at hcnt
        omega
      · intro hne
        by_contra hcnt
        obtain ⟨f⟩ := (List.patternOccCount_pos_iff _ _).mp (Nat.pos_of_ne_zero hcnt)
        have h01 := Fin.lt_def.mp (f.strictMono (by decide : (0 : Fin 3) < 1))
        have h12 := Fin.lt_def.mp (f.strictMono (by decide : (1 : Fin 3) < 2))
        have h2lt := (f 2).isLt
        have hf0 : f 0 = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have hf1 : f 1 = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hf2 : f 2 = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hv01 : w.get (f 0) < w.get (f 1) := (f.get_apply_lt_iff 0 1).mpr (by decide)
        have hv12 : w.get (f 1) < w.get (f 2) := (f.get_apply_lt_iff 1 2).mpr (by decide)
        rw [hf0, hf1] at hv01
        rw [hf1, hf2] at hv12
        have hv01' : (w[0]'(by omega)).val < (w[1]'(by omega)).val := by
          simpa [List.get_eq_getElem] using Fin.lt_def.mp hv01
        have hv12' : (w[1]'(by omega)).val < (w[2]'(by omega)).val := by
          simpa [List.get_eq_getElem] using Fin.lt_def.mp hv12
        have hw0 : w[0] = 0 := Fin.ext (by have := (w[2]'(by omega)).isLt; omega)
        have hw1 : w[1] = 1 := Fin.ext (by have := (w[2]'(by omega)).isLt; omega)
        have hw2 : w[2] = 2 := Fin.ext (by have := (w[2]'(by omega)).isLt; omega)
        exact hne (List.ext_getElem (by simp [w₀, hlen]) fun i hi _ ↦ by
          rcases i with _ | _ | _ | i
          · exact hw0
          · exact hw1
          · exact hw2
          · omega)
    rw [heq, Finset.card_erase_of_mem hw₀_mem, List.card_wordsOn,
      Finset.card_univ, Fintype.card_fin]
    decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc21 : Nat.choose 2 1 = 2 := by decide
  have hc53 : Nat.choose 5 3 = 10 := by decide
  have hlit : bursteinLine228Literal 2 1 = 12 := by
    simp only [bursteinLine228Literal, show (2 : ℕ) - 1 = 1 by decide,
      show (2 : ℕ) - 2 = 0 by decide, Finset.range_one, Finset.sum_singleton,
      Finset.Icc_self, hc42]
    have hz : ((1 : ℕ) : ℤ) - 2 * (((2 : ℕ) : ℤ) - 2) = 1 := rfl
    rw [hz, zpow_one]
    norm_num
  have hcor21 : bursteinLine228Corrected 2 1 = 2 := by
    simp only [bursteinLine228Corrected, show (2 : ℕ) - 1 = 1 by decide,
      show (2 : ℕ) - 2 = 0 by decide, Finset.range_one, Finset.sum_singleton,
      Finset.Icc_self]
    have hz : ((1 : ℕ) : ℤ) - 2 * (((2 : ℕ) : ℤ) - 2) = 1 := rfl
    rw [hz, zpow_one]
    norm_num
  have hcor33 : bursteinLine228Corrected 3 3 = 26 := by
    simp only [bursteinLine228Corrected, show (3 : ℕ) - 1 = 2 by decide,
      show (3 : ℕ) - 2 = 1 by decide, show Finset.range 2 = {0, 1} by decide,
      show Finset.Icc 0 1 = {0, 1} by decide, Finset.Icc_self,
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.sum_singleton, hc21, hc53]
    have hz : ((3 : ℕ) : ℤ) - 2 * (((3 : ℕ) : ℤ) - 2) = 1 := rfl
    rw [hz, zpow_one]
    norm_num
  refine ⟨h21, hlit, ?_, hcor21, hcor33, h33⟩
  rw [h21, hlit]
  norm_num

end BursteinLine228Witness

end Papers.arxiv_2102_00443
