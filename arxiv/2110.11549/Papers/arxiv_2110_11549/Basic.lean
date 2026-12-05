module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil J. Y. Fan, Yao Li, "On the Ehrhart
   Polynomial of Schubert Matroids", arXiv:2110.11549, https://arxiv.org/abs/2110.11549, DOI:
   https://doi.org/10.1007/s00454-023-00495-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2110_11549.RunBlocks

import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Counting Function $F(a,b,c,t)$ and Polynomial Lift $fPoly$

Shared counting functions `paperChoose`, `fFabct`, and `fCount`, their inclusion--exclusion
equivalence, the polynomial lift `fPoly`, and `Conjecture \ref{cf}` for Neil J. Y. Fan and Yao Li,
*On the Ehrhart Polynomial of Schubert Matroids* (`arXiv:2110.11549`).

## Main declarations

- **Counting functions and polynomials**: `paperChoose`, `fFabct`, `fCount`, `fPoly`,
  `fFabct_eq_fCount`, `fPoly_eval_eq_fFabct`, `fPoly_eval_eq_fCount`, `fPoly_one_one`.
- **Positivity predicate and Conjecture 1.4**: `IsPolyCoeffNonneg`, `ConjectureCF`,
  `not_isPolyCoeffNonneg_fPoly_one_one`, `isPolyCoeffNonneg_fPoly_one_one_iff`.

## Source correspondence

In `main.tex`:
- Section 1 (`main.tex:106-201`): `paperChoose`, `fFabct` (`\eqref{Fabct}`), `fPoly`,
  `fPoly_one_one`, `ConjectureCF` (`Conjecture \ref{cf}`).
- Section 4 (`main.tex:748-756`): `fCount` (`\eqref{fc}`), `fFabct_eq_fCount`.

## Formalization Notes

None (boundary convention `1 ≤ a + b` on `\eqref{Fabct}` matches positive run lengths `r_i > 0`).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2110_11549

/-! ### 1. The Counting Function $F(a, b, c, t)$ and Polynomial $fPoly$ -/

section FDefinitions

/-- Paper binomial convention (`main.tex:110`): `\binom{0}{0} = 1` and `\binom{n}{k} = 0` when
`k < 0` or `n < k`. -/
def paperChoose (n k : ℤ) : ℕ :=
  if 0 ≤ k ∧ k ≤ n then n.toNat.choose k.toNat else 0

theorem paperChoose_def (n k : ℤ) :
    paperChoose n k = if 0 ≤ k ∧ k ≤ n then n.toNat.choose k.toNat else 0 := by
  simp only [paperChoose]

@[simp]
theorem paperChoose_nat (n k : ℕ) : paperChoose (n : ℤ) (k : ℤ) = n.choose k := by
  simp only [paperChoose_def, Int.natCast_nonneg, true_and, Int.ofNat_le, Int.toNat_natCast]
  split_ifs with h
  · rfl
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

theorem paperChoose_eq_zero_of_lt {n k : ℤ} (h : n < k) : paperChoose n k = 0 := by
  simp [paperChoose_def, not_le.mpr h]

theorem paperChoose_eq_zero_of_neg {n k : ℤ} (hk : k < 0) : paperChoose n k = 0 := by
  simp [paperChoose_def, not_le.mpr hk]

/-- The paper's alternating binomial expression `F(a, b, c, t)` from `\eqref{Fabct}`. -/
def fFabct (a b : ℕ) (c : ℤ) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (a + b + 1),
    (-1 : ℝ) ^ j * ((a + b).choose j : ℝ) *
      (paperChoose ((t + 1 : ℤ) * ((b : ℤ) - j) + a + c - 1) ((a + b : ℤ) - 1) : ℝ)

theorem fFabct_def (a b : ℕ) (c : ℤ) (t : ℕ) :
    fFabct a b c t =
      ∑ j ∈ Finset.range (a + b + 1),
        (-1 : ℝ) ^ j * ((a + b).choose j : ℝ) *
          (paperChoose ((t + 1 : ℤ) * ((b : ℤ) - j) + a + c - 1) ((a + b : ℤ) - 1) : ℝ) := by
  simp only [fFabct]

/-- The exact solution count of `\eqref{fc}`: number of tuples `(x_1, ..., x_{a+b}) ∈ {0..t}^{a+b}`
summing to `b * t + c`. -/
def fCount (a b : ℕ) (c : ℤ) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin (a + b) → Fin (t + 1) ↦
    ∑ i : Fin (a + b), (x i : ℤ) = (b : ℤ) * t + c).card

theorem fCount_def (a b : ℕ) (c : ℤ) (t : ℕ) :
    fCount a b c t =
      (Finset.univ.filter fun x : Fin (a + b) → Fin (t + 1) ↦
        ∑ i : Fin (a + b), (x i : ℤ) = (b : ℤ) * t + c).card := by
  simp only [fCount]

@[simp]
theorem fCount_zero_zero (c : ℤ) (t : ℕ) :
    fCount 0 0 c t = if c = 0 then 1 else 0 := by
  rw [fCount_def]
  simp only [Nat.add_zero]
  by_cases hc : c = 0 <;> simp [hc, eq_comm]

lemma fCount_eq_card_natFilter (a b : ℕ) (c : ℤ) (t : ℕ) :
    fCount a b c t =
      if 0 ≤ (b : ℤ) * t + c then
        let s : ℕ := ((b : ℤ) * t + c).toNat
        (((Fintype.piFinset fun _ : Fin (a + b) ↦ Finset.range (s + 1)).filter fun x ↦
          ∑ i, x i = s ∧ ∀ i, x i ≤ t).card)
      else 0 := by
  rw [fCount_def]
  by_cases hs : 0 ≤ (b : ℤ) * t + c
  · simp only [hs, ↓reduceIte]
    set s : ℕ := ((b : ℤ) * t + c).toNat
    have hs_eq : (s : ℤ) = (b : ℤ) * t + c := Int.toNat_of_nonneg hs
    let S₁ := Finset.univ.filter fun x : Fin (a + b) → Fin (t + 1) ↦
      ∑ i : Fin (a + b), (x i : ℤ) = (b : ℤ) * t + c
    let S₂ := (Fintype.piFinset fun _ : Fin (a + b) ↦ Finset.range (s + 1)).filter fun x ↦
      ∑ i, x i = s ∧ ∀ i, x i ≤ t
    have heq : S₁ ≃ S₂ :=
      { toFun := fun x ↦
          ⟨fun i ↦ (x.1 i : ℕ), Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ by
            have hx_mem := (Finset.mem_filter.mp x.2).2
            have hsum_nat : ∑ j, (x.1 j : ℕ) = s :=
              Nat.cast_injective (R := ℤ) (by rw [Nat.cast_sum]; exact hx_mem.trans hs_eq.symm)
            have hle : (x.1 i : ℕ) ≤ ∑ j : Fin (a + b), (x.1 j : ℕ) :=
              Finset.single_le_sum (f := fun j : Fin (a + b) ↦ (x.1 j : ℕ))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            exact Finset.mem_range.mpr (by omega),
            ⟨Nat.cast_injective (R := ℤ) (by
              have hx_mem := (Finset.mem_filter.mp x.2).2
              rw [Nat.cast_sum]; exact hx_mem.trans hs_eq.symm),
              fun i ↦ Nat.lt_succ_iff.mp (x.1 i).isLt⟩⟩⟩
        invFun := fun y ↦
          ⟨fun i ↦ ⟨y.1 i, Nat.lt_succ_of_le ((Finset.mem_filter.mp y.2).2.2 i)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← hs_eq, ← Nat.cast_sum]
              exact congrArg Nat.cast (Finset.mem_filter.mp y.2).2.1⟩⟩
        left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ Fin.ext rfl
        right_inv := fun y ↦ Subtype.ext rfl }
    rw [← Fintype.card_coe S₁, Fintype.card_congr heq, Fintype.card_coe]
  · simp only [hs, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have hnonneg : (0 : ℤ) ≤ ∑ i : Fin (a + b), (x i : ℤ) :=
      Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _
    exact hs (hx ▸ hnonneg)

lemma card_sumFinset_filter_ge (m s t : ℕ) (hm : 1 ≤ m) (I : Finset (Fin m)) :
    let U := (Fintype.piFinset fun _ : Fin m ↦ Finset.range (s + 1)).filter fun x ↦ ∑ i, x i = s
    (U.filter fun x ↦ ∀ r ∈ I, t + 1 ≤ x r).card =
      if I.card * (t + 1) ≤ s then (s - I.card * (t + 1) + m - 1).choose (m - 1) else 0 := by
  intro U
  by_cases hcond : I.card * (t + 1) ≤ s
  · simp only [hcond, ↓reduceIte]
    let d : ℕ := s - I.card * (t + 1)
    have heq : (U.filter fun x ↦ ∀ r ∈ I, t + 1 ≤ x r) ≃ Sym (Fin m) d :=
      { toFun := fun x ↦
          ⟨Finset.univ.sum fun r ↦
              Multiset.replicate (if r ∈ I then x.1 r - (t + 1) else x.1 r) r, by
            rw [Multiset.card_sum]
            simp only [Multiset.card_replicate]
            have hxU := (Finset.mem_filter.mp x.2).1
            have hx_sum : ∑ r : Fin m, x.1 r = s := (Finset.mem_filter.mp hxU).2
            have hge := (Finset.mem_filter.mp x.2).2
            have hs1 := Finset.sum_sdiff (Finset.subset_univ I)
              (f := fun r ↦ if r ∈ I then x.1 r - (t + 1) else x.1 r)
            have hs2 := Finset.sum_sdiff (Finset.subset_univ I) (f := x.1)
            have hI1 : ∑ r ∈ I, (if r ∈ I then x.1 r - (t + 1) else x.1 r) =
                ∑ r ∈ I, (x.1 r - (t + 1)) :=
              Finset.sum_congr rfl fun r hr ↦ by simp [hr]
            have hI2 : ∑ r ∈ Finset.univ \ I,
                (if r ∈ I then x.1 r - (t + 1) else x.1 r) =
                ∑ r ∈ Finset.univ \ I, x.1 r :=
              Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_sdiff.mp hr).2]
            have haddI : (∑ r ∈ I, (x.1 r - (t + 1))) + I.card * (t + 1) = ∑ r ∈ I, x.1 r := by
              rw [show I.card * (t + 1) = ∑ _r ∈ I, (t + 1) by simp [smul_eq_mul],
                ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r hr ↦ Nat.sub_add_cancel (hge r hr)
            omega⟩
        invFun := fun v ↦
          ⟨fun r ↦ if r ∈ I then Multiset.count r v.1 + (t + 1) else Multiset.count r v.1,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦ by
              have hc : Multiset.count r v.1 ≤ d :=
                (Multiset.count_le_card r v.1).trans_eq v.2
              have hle : (if r ∈ I then Multiset.count r v.1 + (t + 1) else Multiset.count r v.1)
                  ≤ s := by
                by_cases hr : r ∈ I
                · simp only [hr, ↓reduceIte]
                  have h1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨r, hr⟩
                  have h2 : t + 1 ≤ I.card * (t + 1) := Nat.le_mul_of_pos_left (t + 1) h1
                  omega
                · simp only [hr, ↓reduceIte]; omega
              exact Finset.mem_range.mpr (by omega), by
              have hcard : ∑ r : Fin m, Multiset.count r v.1 = d := by
                calc
                  ∑ r : Fin m, Multiset.count r v.1
                      = ∑ r ∈ v.1.toFinset, Multiset.count r v.1 :=
                        (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦
                          Multiset.count_eq_zero.mpr (by simpa using hr)).symm
                  _ = Multiset.card v.1 := Multiset.toFinset_sum_count_eq v.1
                  _ = d := v.2
              have hs1 := Finset.sum_sdiff (Finset.subset_univ I)
                (f := fun r ↦
                  if r ∈ I then Multiset.count r v.1 + (t + 1) else Multiset.count r v.1)
              have hs2 := Finset.sum_sdiff (Finset.subset_univ I)
                (f := fun r ↦ Multiset.count r v.1)
              have h1 : ∑ r ∈ I, (if r ∈ I then Multiset.count r v.1 + (t + 1)
                  else Multiset.count r v.1) =
                  (∑ r ∈ I, Multiset.count r v.1) + I.card * (t + 1) := by
                have h1a : ∑ r ∈ I, (if r ∈ I then Multiset.count r v.1 + (t + 1)
                    else Multiset.count r v.1) =
                    ∑ r ∈ I, (Multiset.count r v.1 + (t + 1)) :=
                  Finset.sum_congr rfl fun r hr ↦ by simp [hr]
                rw [h1a, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
              have h2 : ∑ r ∈ Finset.univ \ I, (if r ∈ I then Multiset.count r v.1 + (t + 1)
                  else Multiset.count r v.1) = ∑ r ∈ Finset.univ \ I, Multiset.count r v.1 :=
                Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_sdiff.mp hr).2]
              dsimp only [d] at hcard
              change (∑ x, if x ∈ I then Multiset.count x v.1 + (t + 1) else Multiset.count x v.1)
                = s
              omega⟩, fun r hr ↦ by simp only [hr, ↓reduceIte]; omega⟩⟩
        left_inv := fun x ↦ Subtype.ext <| funext fun r ↦ by
          have hge := (Finset.mem_filter.mp x.2).2
          simp only [Multiset.count_sum', Multiset.count_replicate]
          rw [Finset.sum_eq_single r (fun b _ hbr ↦ by simp [hbr])
            (fun hr ↦ absurd (Finset.mem_univ r) hr)]
          by_cases hr : r ∈ I
          · simp [hr, Nat.sub_add_cancel (hge r hr)]
          · simp [hr]
        right_inv := fun v ↦ Subtype.ext <| Multiset.ext.mpr fun r ↦ by
          simp only [Multiset.count_sum', Multiset.count_replicate]
          rw [Finset.sum_eq_single r (fun b _ hbr ↦ by simp [hbr])
            (fun hr ↦ absurd (Finset.mem_univ r) hr)]
          by_cases hr : r ∈ I <;> simp [hr] }
    rw [← Fintype.card_coe (U.filter fun x ↦ ∀ r ∈ I, t + 1 ≤ x r), Fintype.card_congr heq,
      Sym.card_sym_eq_choose, Fintype.card_fin]
    have hle_d : d ≤ m + d - 1 := by omega
    rw [← Nat.choose_symm hle_d, show m + d - 1 - d = m - 1 by omega,
      show m + d - 1 = d + m - 1 by omega]
  · simp only [hcond, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hge
    have hsum : ∑ r : Fin m, x r = s := (Finset.mem_filter.mp hx).2
    have hI_le : I.card * (t + 1) ≤ s := by
      calc
        I.card * (t + 1) = ∑ _r ∈ I, (t + 1) := by simp [smul_eq_mul]
        _ ≤ ∑ r ∈ I, x r := Finset.sum_le_sum fun r hr ↦ hge r hr
        _ ≤ ∑ r : Fin m, x r := Finset.sum_le_sum_of_subset (Finset.subset_univ I)
        _ = s := hsum
    exact hcond hI_le

/-- Exact equivalence `\eqref{Fabct} = \eqref{fc}` whenever `1 ≤ a + b` (for all `c : ℤ`,
`t : ℕ`). -/
theorem fFabct_eq_fCount {a b : ℕ} (hab : 1 ≤ a + b) (c : ℤ) (t : ℕ) :
    fFabct a b c t = (fCount a b c t : ℝ) := by
  rw [fCount_eq_card_natFilter]
  by_cases hs : 0 ≤ (b : ℤ) * t + c
  · simp only [hs, ↓reduceIte]
    set s : ℕ := ((b : ℤ) * t + c).toNat
    have hs_eq : (s : ℤ) = (b : ℤ) * t + c := Int.toNat_of_nonneg hs
    set U := (Fintype.piFinset fun _ : Fin (a + b) ↦ Finset.range (s + 1)).filter
      fun x ↦ ∑ i, x i = s
    have hprod_ind : ∀ x : Fin (a + b) → ℕ,
        (if ∀ r : Fin (a + b), x r ≤ t then (1 : ℤ) else 0) =
          ∏ r ∈ (Finset.univ : Finset (Fin (a + b))),
            (1 + -(if t + 1 ≤ x r then (1 : ℤ) else 0)) := fun x ↦ by
      by_cases hx : ∀ r, x r ≤ t
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hx hn]
        symm
        exact Finset.prod_eq_one fun r _ ↦ by
          have : ¬ (t + 1 ≤ x r) := by have := hx r; omega
          simp [this]
      · simp only [hx, ↓reduceIte]
        push Not at hx
        obtain ⟨r₀, hr₀⟩ := hx
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [show t + 1 ≤ x r₀ by omega])
    have hZ :
        ((U.filter fun x ↦ ∀ r, x r ≤ t).card : ℤ) =
          ∑ j ∈ Finset.range (a + b + 1),
            (-1 : ℤ) ^ j * ((a + b).choose j : ℤ) *
              (paperChoose ((t + 1 : ℤ) * ((b : ℤ) - j) + a + c - 1) ((a + b : ℤ) - 1) : ℤ) := by
      calc
        ((U.filter fun x ↦ ∀ r, x r ≤ t).card : ℤ)
            = ∑ x ∈ U, (if ∀ r, x r ≤ t then (1 : ℤ) else 0) := by
              rw [Finset.card_filter, Nat.cast_sum]
              exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
        _ = ∑ x ∈ U, ∑ I ∈ (Finset.univ : Finset (Fin (a + b))).powerset,
              (-1 : ℤ) ^ I.card * (if ∀ r ∈ I, t + 1 ≤ x r then (1 : ℤ) else 0) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [hprod_ind x, Finset.prod_one_add]
              refine Finset.sum_congr rfl fun I _ ↦ ?_
              simp [Finset.prod_neg, Finset.prod_boole]
        _ = ∑ I ∈ (Finset.univ : Finset (Fin (a + b))).powerset,
              (-1 : ℤ) ^ I.card * ((U.filter fun x ↦ ∀ r ∈ I, t + 1 ≤ x r).card : ℤ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun I _ ↦ ?_
              rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
              congr 1; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
        _ = ∑ I ∈ (Finset.univ : Finset (Fin (a + b))).powerset,
              (-1 : ℤ) ^ I.card *
                (paperChoose ((t + 1 : ℤ) * ((b : ℤ) - I.card) + a + c - 1)
                  ((a + b : ℤ) - 1) : ℤ) := by
              refine Finset.sum_congr rfl fun I _ ↦ ?_
              congr 1
              rw [card_sumFinset_filter_ge (a + b) s t hab I]
              have harg : (t + 1 : ℤ) * ((b : ℤ) - I.card) + a + c - 1 =
                  (s : ℤ) - (I.card * (t + 1) : ℕ) + (a + b : ℤ) - 1 := by
                push_cast [hs_eq]; ring
              rw [harg, paperChoose_def]
              by_cases hle : I.card * (t + 1) ≤ s
              · have hk : 0 ≤ (a + b : ℤ) - 1 := by omega
                have hn : (a + b : ℤ) - 1 ≤
                    (s : ℤ) - (I.card * (t + 1) : ℕ) + (a + b : ℤ) - 1 := by omega
                simp only [hle, ↓reduceIte, hk, hn, and_self]
                have h1 : (((s : ℤ) - (I.card * (t + 1) : ℕ) + (a + b : ℤ) - 1).toNat) =
                    s - I.card * (t + 1) + (a + b) - 1 := by omega
                have h2 : ((a + b : ℤ) - 1).toNat = a + b - 1 := by omega
                rw [h1, h2]
              · have hnot : ¬ ((a + b : ℤ) - 1 ≤
                    (s : ℤ) - (I.card * (t + 1) : ℕ) + (a + b : ℤ) - 1) := by omega
                simp only [hle, hnot, and_false, ↓reduceIte]
        _ = ∑ j ∈ Finset.range (a + b + 1),
              (-1 : ℤ) ^ j * ((a + b).choose j : ℤ) *
                (paperChoose ((t + 1 : ℤ) * ((b : ℤ) - j) + a + c - 1)
                  ((a + b : ℤ) - 1) : ℤ) := by
              let g : Finset (Fin (a + b)) → ℤ := fun I ↦
                (-1 : ℤ) ^ I.card *
                  (paperChoose ((t + 1 : ℤ) * ((b : ℤ) - I.card) + a + c - 1)
                    ((a + b : ℤ) - 1) : ℤ)
              have hfib := Finset.sum_fiberwise_of_maps_to
                (s := (Finset.univ : Finset (Fin (a + b))).powerset)
                (t := Finset.range (a + b + 1)) (g := Finset.card) (f := g)
                (fun I _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
                  simpa using Finset.card_le_univ I)))
              dsimp only [g] at hfib
              rw [← hfib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hconst :
                  ∑ i ∈ (Finset.univ : Finset (Fin (a + b))).powerset.filter (fun x ↦ x.card = j),
                    (-1 : ℤ) ^ i.card *
                      (paperChoose ((t + 1 : ℤ) * ((b : ℤ) - i.card) + a + c - 1)
                        ((a + b : ℤ) - 1) : ℤ) =
                  ∑ _i ∈ (Finset.univ : Finset (Fin (a + b))).powerset.filter (fun x ↦ x.card = j),
                    (-1 : ℤ) ^ j *
                      (paperChoose ((t + 1 : ℤ) * ((b : ℤ) - j) + a + c - 1)
                        ((a + b : ℤ) - 1) : ℤ) :=
                Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
              rw [hconst, Finset.sum_const, nsmul_eq_mul,
                show ((Finset.univ : Finset (Fin (a + b))).powerset.filter
                  fun x ↦ x.card = j).card = (a + b).choose j by
                  rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard,
                    Finset.card_univ, Fintype.card_fin]]
              ring
    have hR := congrArg (Int.cast (R := ℝ)) hZ
    push_cast at hR
    rw [fFabct_def, ← hR]
    congr 1
    simp only [U, s, Finset.filter_filter]
  · simp only [hs, ↓reduceIte, Nat.cast_zero]
    rw [fFabct_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have harg : (t + 1 : ℤ) * ((b : ℤ) - j) + a + c - 1 < (a + b : ℤ) - 1 := by
      have h1 : ((t + 1 : ℤ) * j) ≥ 0 := by positivity
      have h2 : (t + 1 : ℤ) * ((b : ℤ) - j) + a + c - 1 =
          ((b : ℤ) * t + c) - (t + 1 : ℤ) * j + ((a + b : ℤ) - 1) := by ring
      omega
    rw [paperChoose_eq_zero_of_lt harg]
    simp

/-- The polynomial `F_poly(a, b, c)(t) ∈ ℝ[t]` agreeing with `fFabct a b c t` for all `t`
satisfying `-(a : ℤ) - c ≤ t ∧ c - b ≤ t`. -/
noncomputable def fPoly (a b : ℕ) (c : ℤ) : ℝ[X] :=
  if a + b = 0 then
    if c = 0 then 1 else 0
  else
    let m : ℕ := a + b - 1
    let bound : ℕ := if (b : ℤ) ≤ c then b + 1 else b
    C ((m.factorial : ℝ)⁻¹) *
      ∑ j ∈ Finset.range bound,
        C ((-1 : ℝ) ^ j * ((a + b).choose j : ℝ)) *
          ∏ r ∈ Finset.Icc 1 m,
            (C ((b : ℝ) - (j : ℝ)) * (X + 1) + C ((a : ℝ) + (c : ℝ) - (r : ℝ)))

theorem fPoly_def (a b : ℕ) (c : ℤ) :
    fPoly a b c =
      if a + b = 0 then
        if c = 0 then 1 else 0
      else
        let m : ℕ := a + b - 1
        let bound : ℕ := if (b : ℤ) ≤ c then b + 1 else b
        C ((m.factorial : ℝ)⁻¹) *
          ∑ j ∈ Finset.range bound,
            C ((-1 : ℝ) ^ j * ((a + b).choose j : ℝ)) *
              ∏ r ∈ Finset.Icc 1 m,
                (C ((b : ℝ) - (j : ℝ)) * (X + 1) + C ((a : ℝ) + (c : ℝ) - (r : ℝ))) := by
  simp only [fPoly]

private lemma prod_Icc_int_eq_paperChoose (n : ℤ) (m : ℕ) (hn : 0 ≤ n) :
    ∏ r ∈ Finset.Icc 1 m, ((n : ℝ) - (r : ℝ) + 1) =
      (m.factorial : ℝ) * (paperChoose n (m : ℤ) : ℝ) := by
  have h1 :
      ∏ r ∈ Finset.Icc 1 m, ((n : ℝ) - (r : ℝ) + 1) =
        ∏ k ∈ Finset.range m, ((n.toNat : ℝ) - (k : ℝ)) := by
    refine Finset.prod_bij (s := Finset.Icc 1 m) (t := Finset.range m)
      (fun r _ ↦ r - 1)
      (fun r hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
      (fun a ha b hb h ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
        by omega⟩)
      (fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        have hnt : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
        rw [hnt, show ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 by
          rw [Nat.cast_sub hr.1, Nat.cast_one]]
        ring)
  rw [h1]
  clear h1
  have hdesc : (∏ k ∈ Finset.range m, ((n.toNat : ℝ) - (k : ℝ))) =
      ((Nat.descFactorial n.toNat m : ℕ) : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
        by_cases hm : n.toNat < m
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm]
          simp
        · rw [Nat.cast_sub (Nat.le_of_not_lt hm)]
          ring
  rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose]
  rw [Nat.cast_mul, paperChoose_def]
  by_cases hnm : m ≤ n.toNat
  · have hm_le : (m : ℤ) ≤ n := by omega
    simp [hm_le]
  · have hlt : n.toNat < m := Nat.lt_of_not_ge hnm
    have hnot : ¬ ((m : ℤ) ≤ n) := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp [hnot]

/-- Exact evaluation bridge: `(fPoly a b c).eval (t : ℝ) = fFabct a b c t` whenever `1 ≤ a + b`
and `-(a : ℤ) - c ≤ t ∧ c - b ≤ t`. -/
theorem fPoly_eval_eq_fFabct {a b : ℕ} (hab : 1 ≤ a + b) {c : ℤ} {t : ℕ}
    (ht₁ : -(a : ℤ) - c ≤ t) (ht₂ : c - (b : ℤ) ≤ t) :
    (fPoly a b c).eval (t : ℝ) = fFabct a b c t := by
  have hab0 : a + b ≠ 0 := by omega
  rw [fPoly_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hab0), fFabct_def]
  set m : ℕ := a + b - 1
  set bound : ℕ := if (b : ℤ) ≤ c then b + 1 else b
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Finset.mul_sum]
  have hbound_le : bound ≤ a + b + 1 := by
    dsimp only [bound]
    split_ifs <;> omega
  symm
  rw [← Finset.sum_subset (Finset.range_mono hbound_le) (fun j hj1 hj2 ↦ ?_)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < bound := Finset.mem_range.mp hj
    set arg : ℤ := (t + 1 : ℤ) * ((b : ℤ) - j) + a + c - 1
    have harg_nonneg : 0 ≤ arg := by
      dsimp only [arg, bound] at *
      split_ifs at hj_lt with hbc
      · by_cases hjb : j = b
        · subst hjb; ring_nf; omega
        · have : j + 1 ≤ b := by omega
          have hmul : (t + 1 : ℤ) * 1 ≤ (t + 1 : ℤ) * ((b : ℤ) - j) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by positivity)
          omega
      · have : j + 1 ≤ b := by omega
        have hmul : (t + 1 : ℤ) * 1 ≤ (t + 1 : ℤ) * ((b : ℤ) - j) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by positivity)
        omega
    have hprod_eq :
        ∏ r ∈ Finset.Icc 1 m,
            (((b : ℝ) - (j : ℝ)) * ((t : ℝ) + 1) + ((a : ℝ) + (c : ℝ) - (r : ℝ))) =
          ∏ r ∈ Finset.Icc 1 m, ((arg : ℝ) - (r : ℝ) + 1) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      dsimp only [arg]
      push_cast; ring
    rw [hprod_eq, prod_Icc_int_eq_paperChoose arg m harg_nonneg]
    have hm_cast : (m : ℤ) = (a + b : ℤ) - 1 := by omega
    rw [hm_cast]
    symm
    calc
      (m.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ j * ((a + b).choose j : ℝ) *
          ((m.factorial : ℝ) * (paperChoose arg ((a + b : ℤ) - 1) : ℝ)))
          = (-1 : ℝ) ^ j * ((a + b).choose j : ℝ) *
              (paperChoose arg ((a + b : ℤ) - 1) : ℝ) * ((m.factorial : ℝ)⁻¹ * m.factorial) := by
            ring
      _ = (-1 : ℝ) ^ j * ((a + b).choose j : ℝ) *
            (paperChoose arg ((a + b : ℤ) - 1) : ℝ) := by
          rw [inv_mul_cancel₀ hfac_ne, mul_one]
  · simp only [Finset.mem_range] at hj1 hj2
    have hj_ge : bound ≤ j := Nat.le_of_not_lt hj2
    have hlt : (t + 1 : ℤ) * ((b : ℤ) - j) + a + c - 1 < (a + b : ℤ) - 1 := by
      dsimp only [bound] at hj_ge
      split_ifs at hj_ge with hbc
      · have : (b : ℤ) + 1 ≤ j := by exact_mod_cast hj_ge
        have hmul : (t + 1 : ℤ) * ((b : ℤ) - j) ≤ (t + 1 : ℤ) * (-1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by positivity)
        omega
      · by_cases hjb : j = b
        · subst hjb; omega
        · have : (b : ℤ) + 1 ≤ j := by omega
          have hmul : (t + 1 : ℤ) * ((b : ℤ) - j) ≤ (t + 1 : ℤ) * (-1) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by positivity)
          omega
    rw [paperChoose_eq_zero_of_lt hlt]
    simp

/-- Evaluation bridge to `fCount` for all `a, b` when `-(a : ℤ) - c ≤ t ∧ c - b ≤ t`. -/
theorem fPoly_eval_eq_fCount (a b : ℕ) {c : ℤ} {t : ℕ}
    (ht₁ : -(a : ℤ) - c ≤ t) (ht₂ : c - (b : ℤ) ≤ t) :
    (fPoly a b c).eval (t : ℝ) = (fCount a b c t : ℝ) := by
  by_cases hab : a + b = 0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
    rw [fPoly_def, fCount_zero_zero]
    split_ifs <;> simp
  · rw [fPoly_eval_eq_fFabct (by omega) ht₁ ht₂, fFabct_eq_fCount (by omega)]

/-- Explicit linear formula `fPoly 1 1 c = X + C (1 - |(c : ℝ)|)` (`main.tex:201`). -/
theorem fPoly_one_one (c : ℤ) :
    fPoly 1 1 c = X + C (1 - |(c : ℝ)|) := by
  rw [fPoly_def]
  simp only [show ¬ (1 + 1 = 0) by decide, ↓reduceIte, show 1 + 1 - 1 = 1 by rfl,
    Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul, Finset.Icc_self,
    Finset.prod_singleton]
  by_cases hc : (1 : ℤ) ≤ c
  · simp only [hc, ↓reduceIte, show 1 + 1 = 2 by rfl, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    have habs : |(c : ℝ)| = (c : ℝ) :=
      abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ c by omega))
    rw [habs]
    simp only [pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_self, sub_zero, add_sub_cancel_left,
      one_mul, neg_one_mul, map_zero, map_one, map_neg, map_ofNat, zero_mul, zero_add,
      Polynomial.C_sub]
    ring
  · simp only [hc, ↓reduceIte, Finset.sum_range_one]
    have habs : |(c : ℝ)| = -(c : ℝ) :=
      abs_of_nonpos (by exact_mod_cast (show c ≤ 0 by omega))
    rw [habs, sub_neg_eq_add, map_add, map_one]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one,
      sub_zero, add_sub_cancel_left, one_mul, map_one]
    ring

/-- Predicate stating that all coefficients of `p : ℝ[X]` are nonnegative (`main.tex:194-201`). -/
def IsPolyCoeffNonneg (p : ℝ[X]) : Prop :=
  ∀ m : ℕ, 0 ≤ p.coeff m

theorem isPolyCoeffNonneg_def (p : ℝ[X]) :
    IsPolyCoeffNonneg p ↔ ∀ m : ℕ, 0 ≤ p.coeff m := Iff.rfl

@[simp, grind =]
theorem isPolyCoeffNonneg_iff {p : ℝ[X]} :
    IsPolyCoeffNonneg p ↔ ∀ m : ℕ, 0 ≤ p.coeff m := Iff.rfl

/-- **Conjecture 1.4** (`Conjecture \ref{cf}`, `main.tex:197-199`): for `c : ℤ`, `fPoly a b c` has
nonnegative coefficients for all `a, b ≥ 1` if and only if `c ∈ {0, 1, -1}`. -/
def ConjectureCF : Prop :=
  ∀ c : ℤ,
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → IsPolyCoeffNonneg (fPoly a b c)) ↔ c = 0 ∨ c = 1 ∨ c = -1

theorem conjectureCF_def :
    ConjectureCF ↔
      ∀ c : ℤ,
        (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → IsPolyCoeffNonneg (fPoly a b c)) ↔
          c = 0 ∨ c = 1 ∨ c = -1 := Iff.rfl

/-- Necessity direction of `Conjecture \ref{cf}` (`main.tex:201`): for `|c| > 1`, `fPoly 1 1 c` has
a negative constant term. -/
theorem not_isPolyCoeffNonneg_fPoly_one_one {c : ℤ} (hc : 1 < |c|) :
    ¬ IsPolyCoeffNonneg (fPoly 1 1 c) := by
  intro h
  have h0 := h 0
  rw [fPoly_one_one] at h0
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
    zero_add, sub_nonneg] at h0
  have hcr : (1 : ℝ) < |(c : ℝ)| := by exact_mod_cast hc
  linarith

/-- Complete `a = b = 1` case of `Conjecture \ref{cf}` (`main.tex:201`):
`IsPolyCoeffNonneg (fPoly 1 1 c) ↔ c = 0 ∨ c = 1 ∨ c = -1`. -/
theorem isPolyCoeffNonneg_fPoly_one_one_iff (c : ℤ) :
    IsPolyCoeffNonneg (fPoly 1 1 c) ↔ c = 0 ∨ c = 1 ∨ c = -1 := by
  constructor
  · intro h
    by_contra hc
    have hgt : 1 < |c| := by
      rcases le_or_gt 0 c with h0 | h0
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_neg h0]; omega
    exact not_isPolyCoeffNonneg_fPoly_one_one hgt h
  · intro hc m
    rw [fPoly_one_one]
    have habs : |(c : ℝ)| ≤ 1 := by
      rcases hc with rfl | rfl | rfl <;> norm_num
    rcases m with _ | _ | m
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
      linarith
    · simp [Polynomial.coeff_one]
    · simp [Polynomial.coeff_X, Polynomial.coeff_one]

end FDefinitions

end Papers.arxiv_2110_11549
