module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Aceval Garcia,
   "On the Number of Maximum Inner Distance Latin Squares", arXiv:2112.13912 (v1),
   https://arxiv.org/abs/2112.13912. Original paper copyright (c) 2021 Omar Aceval Garcia,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13912.Patterns

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Cycles of Maximum Inner Distance

Lean 4 formalization of the cycle constructions and Theorem 3.3 of Section 3.2 of Omar Aceval
Garcia, *On the Number of Maximum Inner Distance Latin Squares* (`arXiv:2112.13912v1`):

- Construction and validity of `rowC` and constant extended difference rows `constExtDiff (±1)`
  when `4 ∣ n`.
- Complete classification and enumeration of normal cyclic maximum-inner-distance rows
  (`isCyclic_extDiff_iff`, `natCard_normalCyclicMiDRow`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `constExtDiff`, `isExtDiffRowMiD_constExtDiff`, `isCyclic_constExtDiff`,
  `isExtDiffRowMiD_rowC`, `isCyclic_rowC`, `extDiffNeg_rowC`, `extDiffRotate_rowC_injective`.
- `isCyclic_extDiff_iff`, `natCard_normalCyclicMiDRow`.

## Source correspondence

- Section 3.2 (`main.tex`, lines 589–686, Theorem 3.3
  `\label{classification of cycles}`): `isExtDiffRowMiD_constExtDiff`, `isExtDiffRowMiD_rowC`,
  `extDiffNeg_rowC`, `extDiffRotate_rowC_injective`, `isCyclic_extDiff_iff`,
  `natCard_normalCyclicMiDRow`.

## Formalization Notes

None in this cycle-classification module.
-/

@[expose] public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Interval Filter Helpers -/

section Helpers

private lemma card_filter_Icc_fin {n a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b)).card = b - a + 1 := by
  have hbij : Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val ≤ b) =
      (Finset.Icc a b).attach.map
        ⟨fun x ↦ ⟨x.1, by have := Finset.mem_Icc.mp x.2; omega⟩,
          fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_Icc]
    exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨x, hx, heq⟩ ↦ heq ▸ hx⟩
  rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Icc]
  omega

private lemma card_filter_Ioo_fin {n a b : ℕ} (_hab : a < b) (hb : b ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ a < j.val ∧ j.val < b)).card = b - a - 1 := by
  have hbij : Finset.univ.filter (fun j : Fin n ↦ a < j.val ∧ j.val < b) =
      (Finset.Ioo a b).attach.map
        ⟨fun x ↦ ⟨x.1, by have := Finset.mem_Ioo.mp x.2; omega⟩,
          fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_Ioo]
    exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨x, hx, heq⟩ ↦ heq ▸ hx⟩
  rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ioo]

private lemma card_filter_lt_fin {n b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ j.val < b)).card = b := by
  have hbij : Finset.univ.filter (fun j : Fin n ↦ j.val < b) =
      (Finset.range b).attach.map
        ⟨fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
          fun x y h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨x, hx, heq⟩ ↦ heq ▸ hx⟩
  rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma int_mul_zero_of_abs_lt {N x : ℤ} (hN : 0 < N) (hx_lo : -N < x) (hx_hi : x < N)
    (hdvd : N ∣ x) : x = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  have hq0 : q = 0 := by
    by_contra hq
    rcases lt_or_gt_of_ne hq with hneg | hpos
    · have : N * q ≤ -N := (Int.mul_le_mul_of_nonneg_left (by omega : q ≤ -1) hN.le).trans_eq
        (Int.mul_neg_one N)
      omega
    · have : N ≤ N * q := (Int.mul_one N).symm.trans_le
        (Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ q) hN.le)
      omega
  subst hq0
  exact Int.mul_zero N

private lemma nat_mod_sub_of_le_lt {n x : ℕ} (h1 : n ≤ x) (h2 : x < 2 * n) :
    x % n = x - n := by
  conv_lhs => rw [show x = (x - n) + n by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private lemma nat_mod_eq_cases {n x r : ℕ} (hx : x < 2 * n) (_hr : r < n)
    (h : x % n = r) : x = r ∨ x = r + n := by
  by_cases hlt : x < n
  · left; rwa [Nat.mod_eq_of_lt hlt] at h
  · right; rw [nat_mod_sub_of_le_lt (by omega) hx] at h; omega

end Helpers

/-! ### Constructions of Cyclic Extended Difference Rows -/

section CycleConstructors

/-- Constant extended difference row `fun _ ↦ v`. -/
def constExtDiff (n : ℕ) (v : ℤ) : Fin n → ℤ := fun _ ↦ v

/-- Evaluating `constExtDiff n v` at `j`. -/
@[simp, grind =] lemma constExtDiff_apply (n : ℕ) (v : ℤ) (j : Fin n) :
    constExtDiff n v j = v := rfl

private lemma constExtDiff_interval_mod_ne_zero {k₀ L : ℕ} (hk₀ : 1 ≤ k₀) (hL_pos : 0 < L)
    (hL_lt : L < 4 * k₀) {v : ℤ} (hv : v = 1 ∨ v = -1) :
    ((L : ℤ) * ((2 * k₀ : ℕ) : ℤ) + (L : ℤ) * v) % ((4 * k₀ : ℕ) : ℤ) ≠ 0 := by
  intro hmod
  rcases Int.dvd_of_emod_eq_zero hmod with ⟨k, hk⟩
  have hk_eq : (L : ℤ) * (2 * (k₀ : ℤ) + v) = (4 * (k₀ : ℤ)) * k := by
    push_cast at hk ⊢
    calc (L : ℤ) * (2 * (k₀ : ℤ) + v) = (L : ℤ) * (2 * (k₀ : ℤ)) + (L : ℤ) * v := by ring
      _ = 4 * (k₀ : ℤ) * k := hk
  have hm_dvd : (2 * (k₀ : ℤ)) ∣ (L : ℤ) := by
    rcases hv with rfl | rfl
    · refine ⟨2 * k - (L : ℤ), ?_⟩
      calc (L : ℤ) = (L : ℤ) * (2 * (k₀ : ℤ) + 1) - 2 * (k₀ : ℤ) * (L : ℤ) := by ring
        _ = 4 * (k₀ : ℤ) * k - 2 * (k₀ : ℤ) * (L : ℤ) := by rw [hk_eq]
        _ = 2 * (k₀ : ℤ) * (2 * k - (L : ℤ)) := by ring
    · refine ⟨(L : ℤ) - 2 * k, ?_⟩
      calc (L : ℤ) = 2 * (k₀ : ℤ) * (L : ℤ) - (L : ℤ) * (2 * (k₀ : ℤ) + (-1)) := by ring
        _ = 2 * (k₀ : ℤ) * (L : ℤ) - 4 * (k₀ : ℤ) * k := by rw [hk_eq]
        _ = 2 * (k₀ : ℤ) * ((L : ℤ) - 2 * k) := by ring
  rcases hm_dvd with ⟨t, ht⟩
  have hk0_pos : (0 : ℤ) < 2 * (k₀ : ℤ) := by omega
  have ht_pos : 0 < t := by
    by_contra hle
    have : 2 * (k₀ : ℤ) * t ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hk0_pos.le (by omega)
    omega
  have ht_lt : t < 2 := by
    by_contra hge
    have : 4 * (k₀ : ℤ) ≤ 2 * (k₀ : ℤ) * t := by
      calc 4 * (k₀ : ℤ) = (2 * (k₀ : ℤ)) * 2 := by ring
        _ ≤ (2 * (k₀ : ℤ)) * t := Int.mul_le_mul_of_nonneg_left (by omega) hk0_pos.le
    omega
  have ht1 : t = 1 := by omega
  subst ht1
  have hL2 : (L : ℤ) = 2 * (k₀ : ℤ) := by rw [ht, mul_one]
  rw [hL2] at hk_eq
  have hzero : (2 * (k₀ : ℤ) * (2 * (k₀ : ℤ) + v)) % (4 * (k₀ : ℤ)) = 0 := by
    rw [hk_eq]
    exact Int.mul_emod_right _ _
  have hrem : (2 * (k₀ : ℤ) * (2 * (k₀ : ℤ) + v)) % (4 * (k₀ : ℤ)) = 2 * (k₀ : ℤ) := by
    rcases hv with rfl | rfl
    · have hde : 2 * (k₀ : ℤ) * (2 * (k₀ : ℤ) + 1) =
          (k₀ : ℤ) * (4 * (k₀ : ℤ)) + 2 * (k₀ : ℤ) := by ring
      rw [hde, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    · have hde : 2 * (k₀ : ℤ) * (2 * (k₀ : ℤ) + (-1)) =
          ((k₀ : ℤ) - 1) * (4 * (k₀ : ℤ)) + 2 * (k₀ : ℤ) := by ring
      rw [hde, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- For `2 ∣ m` (`4 ∣ 2 * m`) and `v = ±1`, `constExtDiff (2 * m) v` is a valid MiD extended
difference row. -/
theorem isExtDiffRowMiD_constExtDiff {m : ℕ} (hm : 2 ≤ m) (h2m : 2 ∣ m)
    {v : ℤ} (hv : v = 1 ∨ v = -1) : IsExtDiffRowMiD (constExtDiff (2 * m) v) := by
  rw [isExtDiffRowMiD_iff_spec hm]
  refine ⟨fun _ ↦ by rcases hv with rfl | rfl <;> simp,
    by rcases hv with rfl | rfl <;> simp <;> omega, ?_, ?_⟩
  · simp only [constExtDiff, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rcases hv with rfl | rfl
    · rw [mul_one, Int.emod_self]
    · rw [mul_neg_one, Int.neg_emod_self]
  · rw [isValidDiffRow_diffRowOfExt_iff hm (fun _ ↦ by rcases hv with rfl | rfl <;> simp)]
    intro a b hab hb
    have hconst : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b),
        constExtDiff (2 * m) v ⟨j.val, by omega⟩ = ((b - a + 1 : ℕ) : ℤ) * v := by
      have hc := card_filter_Icc_fin (n := 2 * m - 1) hab hb
      simp only [constExtDiff_apply, Finset.sum_const, hc, nsmul_eq_mul]
    rw [hconst]
    rcases h2m with ⟨k₀, rfl⟩
    rw [show (2 * (2 * k₀) : ℕ) = 4 * k₀ by omega]
    exact constExtDiff_interval_mod_ne_zero (by omega : 1 ≤ k₀) (by omega : 0 < b - a + 1)
      (by omega : b - a + 1 < 4 * k₀) hv

/-- For `2 ∣ m` and `v = ±1`, `fromExtDiffRow _ (constExtDiff (2 * m) v)` is a cyclic row of
distance `m - 1`. -/
theorem isCyclic_constExtDiff {m : ℕ} (hm : 2 ≤ m) (h2m : 2 ∣ m)
    {v : ℤ} (hv : v = 1 ∨ v = -1) :
    IsCyclicRow (fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) v)) (m - 1) := by
  have hd := isExtDiffRowMiD_constExtDiff hm h2m hv
  set r := fromExtDiffRow (by omega : 0 < 2 * m) (constExtDiff (2 * m) v)
  have hmid := ((normalMiDRowEquivExtDiffRow hm).symm ⟨constExtDiff (2 * m) v, hd⟩).2
  change IsNormalMiDRow (by omega) r at hmid
  rw [isCyclicRow_iff_extDiffTail_le (by omega) hmid.1, extDiffTail_def]
  have hed : extDiffRow r = constExtDiff (2 * m) v := by
    have hr := (normalMiDRowEquivExtDiffRow hm).right_inv ⟨constExtDiff (2 * m) v, hd⟩
    exact congrArg Subtype.val hr
  rw [hed, hmid.2, show (2 * m - 1) / 2 = m - 1 by omega]
  refine ⟨le_rfl, ?_⟩
  rcases hv with rfl | rfl <;> simp <;> omega

private lemma rowC_sum_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ∑ j : Fin (2 * m), rowC (2 * m) j = 0 := by
  have hhalf : (2 * m : ℕ) / 2 = m := by omega
  have hsplit : ∑ j : Fin (2 * m), rowC (2 * m) j =
      (∑ k : Fin (m - 1), rowC (2 * m) ⟨k.val, by omega⟩) +
      rowC (2 * m) ⟨m - 1, by omega⟩ +
      (∑ k : Fin (m - 1), rowC (2 * m) ⟨k.val + m, by omega⟩) +
      rowC (2 * m) ⟨2 * m - 1, by omega⟩ := by
    have hs1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j.val < m - 1), rowC (2 * m) j =
        ∑ k : Fin (m - 1), rowC (2 * m) ⟨k.val, by omega⟩ := by
      symm
      refine Finset.sum_bij (fun k _ ↦ (⟨k.val, by omega⟩ : Fin (2 * m)))
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (@Fin.val (2 * m)) h))
        (fun b hb ↦ ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hs2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ m ≤ j.val ∧ j.val < 2 * m - 1),
        rowC (2 * m) j = ∑ k : Fin (m - 1), rowC (2 * m) ⟨k.val + m, by omega⟩ := by
      symm
      refine Finset.sum_bij (fun k _ ↦ (⟨k.val + m, by omega⟩ : Fin (2 * m)))
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have hk := k.isLt; dsimp; omega⟩)
        (fun a b _ _ h ↦ Fin.ext (by have hv := congrArg (@Fin.val (2 * m)) h; dsimp at hv; omega))
        (fun b hb ↦ by
          have hb' := (Finset.mem_filter.mp hb).2
          exact ⟨⟨b.val - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun _ _ ↦ rfl)
    have hpart : (Finset.univ : Finset (Fin (2 * m))) =
        Finset.univ.filter (fun j : Fin (2 * m) ↦ j.val < m - 1) ∪
          ({⟨m - 1, by omega⟩, ⟨2 * m - 1, by omega⟩} ∪
            Finset.univ.filter (fun j : Fin (2 * m) ↦ m ≤ j.val ∧ j.val < 2 * m - 1)) := by
      ext x; have hx := x.isLt
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, true_iff]
      omega
    have hdj1 : Disjoint (Finset.univ.filter (fun j : Fin (2 * m) ↦ j.val < m - 1))
        ({⟨m - 1, by omega⟩, ⟨2 * m - 1, by omega⟩} ∪
          Finset.univ.filter (fun j : Fin (2 * m) ↦ m ≤ j.val ∧ j.val < 2 * m - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff] at hx1 hx2
      omega
    have hdj2 : Disjoint ({⟨m - 1, by omega⟩, ⟨2 * m - 1, by omega⟩} : Finset (Fin (2 * m)))
        (Finset.univ.filter (fun j : Fin (2 * m) ↦ m ≤ j.val ∧ j.val < 2 * m - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Finset.mem_filter]
        at hx1 hx2
      omega
    have hne : (⟨m - 1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * m - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdj1, Finset.sum_union hdj2, Finset.sum_pair hne, hs1, hs2]
    ring
  have h1 : ∀ k : Fin (m - 1), rowC (2 * m) ⟨k.val, by omega⟩ = 1 := fun k ↦ by
    simp [rowC_apply, hhalf, k.isLt]
  have h2 : ∀ k : Fin (m - 1), rowC (2 * m) ⟨k.val + m, by omega⟩ = -1 := fun k ↦ by
    have hk := k.isLt
    simp [rowC_apply, hhalf, show ¬ (k.val + m < m - 1) by omega,
      show ¬ (k.val + m = m - 1) by omega, show k.val + m < 2 * m - 1 by omega]
  have hz1 : rowC (2 * m) ⟨m - 1, by omega⟩ = 0 := by simp [rowC_apply, hhalf]
  have hz2 : rowC (2 * m) ⟨2 * m - 1, by omega⟩ = 0 := by
    simp [rowC_apply, hhalf, show ¬ (2 * m - 1 < m - 1) by omega,
      show ¬ (2 * m - 1 = m - 1) by omega]
  rw [hsplit, Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_congr rfl fun k _ ↦ h2 k,
    hz1, hz2, Finset.sum_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  ring

private lemma rowC_interval_mod_ne_zero {m a b : ℕ} (hm : 2 ≤ m) (hab : a ≤ b)
    (hb : b < 2 * m - 1) :
    (((b - a + 1 : ℕ) : ℤ) * (m : ℤ) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b),
        rowC (2 * m) ⟨j.val, by omega⟩) % ((2 * m : ℕ) : ℤ) ≠ 0 := by
  have hhalf : (2 * m : ℕ) / 2 = m := by omega
  let SA := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
    a ≤ j.val ∧ j.val ≤ b ∧ j.val < m - 1)
  let SZ := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
    a ≤ j.val ∧ j.val ≤ b ∧ j.val = m - 1)
  let SB := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
    a ≤ j.val ∧ j.val ≤ b ∧ m - 1 < j.val)
  have hA_le : SA.card ≤ m - 1 := by
    refine (Finset.card_le_card fun x hx ↦ ?_).trans_eq (card_filter_lt_fin (by omega))
    simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2.2
  have hB_le : SB.card ≤ m - 1 := by
    refine (Finset.card_le_card fun x hx ↦ ?_).trans_eq
      ((card_filter_Ioo_fin (n := 2 * m - 1) (a := m - 1) (b := 2 * m - 1) (by omega) le_rfl).trans
        (by omega))
    simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.2.2, x.isLt⟩
  have hZ_le : SZ.card ≤ 1 := by
    refine (Finset.card_le_card (s := SZ) (t := {⟨m - 1, by omega⟩}) fun x hx ↦ ?_).trans_eq
      (Finset.card_singleton _)
    simp only [SZ, Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff] at hx ⊢
    exact hx.2.2.2
  have hpart : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b) =
      SA ∪ (SZ ∪ SB) := by
    ext x; simp only [SA, SZ, SB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdj1 : Disjoint SA (SZ ∪ SB) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [SA, SZ, SB, Finset.mem_filter, Finset.mem_union] at hx1 hx2; omega
  have hdj2 : Disjoint SZ SB := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [SZ, SB, Finset.mem_filter] at hx1 hx2; omega
  have hlen : SA.card + SZ.card + SB.card = b - a + 1 := by
    have hcard := congrArg Finset.card hpart
    rw [card_filter_Icc_fin hab hb, Finset.card_union_of_disjoint hdj1,
      Finset.card_union_of_disjoint hdj2] at hcard
    omega
  have hsum_val : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ a ≤ j.val ∧ j.val ≤ b),
      rowC (2 * m) ⟨j.val, by omega⟩ = (SA.card : ℤ) - (SB.card : ℤ) := by
    rw [hpart, Finset.sum_union hdj1, Finset.sum_union hdj2]
    have hsA : ∑ j ∈ SA, rowC (2 * m) ⟨j.val, by omega⟩ = (SA.card : ℤ) := by
      calc ∑ j ∈ SA, rowC (2 * m) ⟨j.val, by omega⟩
        _ = ∑ _j ∈ SA, (1 : ℤ) := Finset.sum_congr rfl fun j hj ↦ by
          have hlt := (Finset.mem_filter.mp hj).2.2.2
          simp [rowC_apply, hhalf, hlt]
        _ = (SA.card : ℤ) := by simp
    have hsZ : ∑ j ∈ SZ, rowC (2 * m) ⟨j.val, by omega⟩ = 0 := by
      calc ∑ j ∈ SZ, rowC (2 * m) ⟨j.val, by omega⟩
        _ = ∑ _j ∈ SZ, (0 : ℤ) := Finset.sum_congr rfl fun j hj ↦ by
          have heq := (Finset.mem_filter.mp hj).2.2.2
          simp [rowC_apply, hhalf, heq]
        _ = 0 := by simp
    have hsB : ∑ j ∈ SB, rowC (2 * m) ⟨j.val, by omega⟩ = -(SB.card : ℤ) := by
      calc ∑ j ∈ SB, rowC (2 * m) ⟨j.val, by omega⟩
        _ = ∑ _j ∈ SB, (-1 : ℤ) := Finset.sum_congr rfl fun j hj ↦ by
          have hgt := (Finset.mem_filter.mp hj).2.2.2
          have hj_lt := j.isLt
          simp [rowC_apply, hhalf, show ¬ (j.val < m - 1) by omega,
            show ¬ (j.val = m - 1) by omega, hj_lt]
        _ = -(SB.card : ℤ) := by simp
    rw [hsA, hsZ, hsB]
    ring
  rw [hsum_val]
  intro hmod
  rcases Int.dvd_of_emod_eq_zero hmod with ⟨k, hk⟩
  have hk_dvd : (m : ℤ) ∣ ((SA.card : ℤ) - (SB.card : ℤ)) := by
    refine ⟨2 * k - ((b - a + 1 : ℕ) : ℤ), ?_⟩
    rw [Nat.cast_mul, Nat.cast_ofNat] at hk
    calc (SA.card : ℤ) - (SB.card : ℤ)
      _ = (((b - a + 1 : ℕ) : ℤ) * (m : ℤ) + ((SA.card : ℤ) - (SB.card : ℤ))) -
          ((b - a + 1 : ℕ) : ℤ) * (m : ℤ) := by ring
      _ = 2 * (m : ℤ) * k - ((b - a + 1 : ℕ) : ℤ) * (m : ℤ) := by rw [hk]
      _ = (m : ℤ) * (2 * k - ((b - a + 1 : ℕ) : ℤ)) := by ring
  have hAB : (SA.card : ℤ) - (SB.card : ℤ) = 0 :=
    int_mul_zero_of_abs_lt (by omega : (0 : ℤ) < m) (by omega) (by omega) hk_dvd
  by_cases hZ0 : SZ.card = 0
  · have h_or : b < m - 1 ∨ m - 1 < a := by
      by_contra hcon
      have hmem : (⟨m - 1, by omega⟩ : Fin (2 * m - 1)) ∈ SZ := by
        simp only [SZ, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by omega, trivial⟩
      have hpos : 0 < SZ.card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    rcases h_or with hlt | hgt
    · have hB0 : SB.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x hx ↦
        by simp only [SB, Finset.mem_filter] at hx; omega)
      omega
    · have hA0 : SA.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x hx ↦
        by simp only [SA, Finset.mem_filter] at hx; omega)
      omega
  · have hlen_odd : b - a + 1 = 2 * SA.card + 1 := by omega
    rw [hlen_odd] at hk
    have hmul : ((2 * SA.card + 1 : ℕ) : ℤ) * (m : ℤ) = (2 * k) * (m : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat] at hk
      calc ((2 * SA.card + 1 : ℕ) : ℤ) * (m : ℤ)
        _ = ((2 * SA.card + 1 : ℕ) : ℤ) * (m : ℤ) + ((SA.card : ℤ) - (SB.card : ℤ)) := by
            rw [hAB, add_zero]
        _ = (2 * k) * (m : ℤ) := by rw [hk]; ring
    have h2eq := Int.eq_of_mul_eq_mul_right (by omega : (m : ℤ) ≠ 0) hmul
    omega

/-- For `m ≥ 2`, `rowC (2 * m)` is a valid MiD extended difference row. -/
theorem isExtDiffRowMiD_rowC {m : ℕ} (hm : 2 ≤ m) : IsExtDiffRowMiD (rowC (2 * m)) := by
  rw [isExtDiffRowMiD_iff_spec hm]
  have hhalf : (2 * m : ℕ) / 2 = m := by omega
  have hbd : ∀ j : Fin (2 * m - 1), |rowC (2 * m) ⟨j.val, by omega⟩| ≤ 1 := fun j ↦ by
    simp only [rowC_apply]
    split_ifs <;> norm_num
  have htail : 1 - (m : ℤ) ≤ rowC (2 * m) ⟨2 * m - 1, by omega⟩ ∧
      rowC (2 * m) ⟨2 * m - 1, by omega⟩ ≤ (m : ℤ) - 1 := by
    simp only [rowC_apply, hhalf, show ¬ (2 * m - 1 < m - 1) by omega,
      show ¬ (2 * m - 1 = m - 1) by omega, lt_self_iff_false, ↓reduceIte]
    omega
  refine ⟨hbd, htail, ?_, ?_⟩
  · rw [rowC_sum_eq_zero hm, Int.zero_emod]
  · rw [isValidDiffRow_diffRowOfExt_iff hm hbd]
    intro a b hab hb
    exact rowC_interval_mod_ne_zero hm hab hb

/-- `rowC (2 * m)` yields a cyclic row of distance `m - 1`. -/
theorem isCyclic_rowC {m : ℕ} (hm : 2 ≤ m) :
    IsCyclicRow (fromExtDiffRow (by omega : 0 < 2 * m) (rowC (2 * m))) (m - 1) := by
  have hd := isExtDiffRowMiD_rowC hm
  set r := fromExtDiffRow (by omega : 0 < 2 * m) (rowC (2 * m))
  have hmid := ((normalMiDRowEquivExtDiffRow hm).symm ⟨rowC (2 * m), hd⟩).2
  change IsNormalMiDRow (by omega) r at hmid
  rw [isCyclicRow_iff_extDiffTail_le (by omega) hmid.1, extDiffTail_def]
  have hed : extDiffRow r = rowC (2 * m) := by
    have hr := (normalMiDRowEquivExtDiffRow hm).right_inv ⟨rowC (2 * m), hd⟩
    exact congrArg Subtype.val hr
  rw [hed, hmid.2, show (2 * m - 1) / 2 = m - 1 by omega]
  refine ⟨le_rfl, ?_⟩
  simp [rowC_apply, show (2 * m : ℕ) / 2 = m by omega,
    show ¬ (2 * m - 1 < m - 1) by omega, show ¬ (2 * m - 1 = m - 1) by omega]

/-- Negating `rowC (2 * m)` equals rotating it by `m`. -/
theorem extDiffNeg_rowC {m : ℕ} (hm : 2 ≤ m) :
    extDiffNeg (rowC (2 * m)) = extDiffRotate (rowC (2 * m)) m := by
  ext j
  rw [extDiffNeg_apply, extDiffRotate_apply]
  have hhalf : (2 * m : ℕ) / 2 = m := by omega
  have hmodm : m % (2 * m) = m := Nat.mod_eq_of_lt (by omega)
  have hj := j.isLt
  by_cases hjm : j.val < m
  · have hmod : (j.val + 2 * m - m % (2 * m)) % (2 * m) = j.val + m := by
      rw [hmodm, show j.val + 2 * m - m = j.val + m by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [show (⟨(j.val + 2 * m - m % (2 * m)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
      ⟨j.val + m, by omega⟩ from Fin.ext hmod]
    simp only [rowC_apply, hhalf]
    by_cases hj1 : j.val < m - 1
    · simp [hj1, show ¬ (j.val + m < m - 1) by omega, show ¬ (j.val + m = m - 1) by omega,
        show j.val + m < 2 * m - 1 by omega]
    · have hjeq : j.val = m - 1 := by omega
      simp [hjeq, show ¬ (m - 1 + m < m - 1) by omega, show ¬ (m - 1 + m < 2 * m - 1) by omega]
  · have hmod : (j.val + 2 * m - m % (2 * m)) % (2 * m) = j.val - m := by
      rw [hmodm, show j.val + 2 * m - m = (j.val - m) + 2 * m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [show (⟨(j.val + 2 * m - m % (2 * m)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
      ⟨j.val - m, by omega⟩ from Fin.ext hmod]
    simp only [rowC_apply, hhalf]
    by_cases hj2 : j.val < 2 * m - 1
    · simp [show ¬ (j.val < m - 1) by omega, show ¬ (j.val = m - 1) by omega, hj2,
        show j.val - m < m - 1 by omega]
    · have hjeq : j.val = 2 * m - 1 := by omega
      simp [hjeq, show ¬ (2 * m - 1 < m - 1) by omega, show ¬ (2 * m - 1 = m - 1) by omega,
        show 2 * m - 1 - m = m - 1 by omega]

private lemma rowC_eq_zero_iff {m : ℕ} (hm : 2 ≤ m) (t : Fin (2 * m)) :
    rowC (2 * m) t = 0 ↔ t.val = m - 1 ∨ t.val = 2 * m - 1 := by
  simp only [rowC_apply, show (2 * m : ℕ) / 2 = m by omega]
  have ht := t.isLt
  split_ifs with h1 h2 h3
  · exact ⟨fun h ↦ False.elim (by norm_num at h), fun h ↦ by rcases h with h | h <;> omega⟩
  · exact ⟨fun _ ↦ Or.inl h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ False.elim (by norm_num at h), fun h ↦ by rcases h with h | h <;> omega⟩
  · exact ⟨fun _ ↦ Or.inr (by omega), fun _ ↦ rfl⟩

private lemma rowC_shift_val_m {m : ℕ} (hm : 2 ≤ m) (k₁ k₂ : Fin (2 * m))
    (hkm : k₁.val + m = k₂.val ∨ k₂.val + m = k₁.val) :
    rowC (2 * m) ⟨(k₁.val + 2 * m - k₂.val % (2 * m)) % (2 * m), Nat.mod_lt _ (by omega)⟩ =
      -1 := by
  have hidx : (k₁.val + 2 * m - k₂.val % (2 * m)) % (2 * m) = m := by
    rw [Nat.mod_eq_of_lt k₂.isLt]
    rcases hkm with hkm | hkm
    · rw [← hkm, show k₁.val + 2 * m - (k₁.val + m) = m by omega]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [← hkm, show k₂.val + m + 2 * m - k₂.val = m + 2 * m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  rw [show (⟨(k₁.val + 2 * m - k₂.val % (2 * m)) % (2 * m), _⟩ : Fin (2 * m)) =
    ⟨m, by omega⟩ from Fin.ext hidx]
  simp [rowC_apply, show (2 * m : ℕ) / 2 = m by omega, show ¬ (m < m - 1) by omega,
    show ¬ (m = m - 1) by omega, show m < 2 * m - 1 by omega]

/-- All `2 * m` rotations `extDiffRotate (rowC (2 * m)) k` (`k : Fin (2 * m)`) are distinct. -/
theorem extDiffRotate_rowC_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (fun k : Fin (2 * m) ↦ extDiffRotate (rowC (2 * m)) k.val) := by
  intro k₁ k₂ h
  have hk1 := k₁.isLt; have hk2 := k₂.isLt
  have h1 := congrFun h ⟨(k₁.val + m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  simp only [extDiffRotate_apply] at h1
  have hidx1 : (((k₁.val + m - 1) % (2 * m) + 2 * m - k₁.val % (2 * m)) % (2 * m)) = m - 1 := by
    rw [Nat.mod_eq_of_lt hk1]
    by_cases hwrap : k₁.val + m - 1 < 2 * m
    · rw [Nat.mod_eq_of_lt hwrap, show k₁.val + m - 1 + 2 * m - k₁.val = (m - 1) + 2 * m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hmod : (k₁.val + m - 1) % (2 * m) = k₁.val + m - 1 - 2 * m := by
        conv_lhs => rw [show k₁.val + m - 1 = (k₁.val + m - 1 - 2 * m) + 2 * m by omega,
          Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, show k₁.val + m - 1 - 2 * m + 2 * m - k₁.val = m - 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
  have hlhs : rowC (2 * m) ⟨((k₁.val + m - 1) % (2 * m) + 2 * m - k₁.val % (2 * m)) % (2 * m),
      Nat.mod_lt _ (by omega)⟩ = 0 := by
    rw [show (⟨((k₁.val + m - 1) % (2 * m) + 2 * m - k₁.val % (2 * m)) % (2 * m), _⟩ :
        Fin (2 * m)) = ⟨m - 1, by omega⟩ from Fin.ext hidx1]
    simp [rowC_apply, show (2 * m : ℕ) / 2 = m by omega]
  rw [hlhs] at h1
  have hmem := (rowC_eq_zero_iff hm _).mp h1.symm
  dsimp only at hmem
  have h2_0 := congrFun h ⟨k₁.val, hk1⟩
  simp only [extDiffRotate_apply] at h2_0
  have hidx_k1 : ((k₁.val + 2 * m - k₁.val % (2 * m)) % (2 * m)) = 0 := by
    rw [Nat.mod_eq_of_lt hk1, show k₁.val + 2 * m - k₁.val = 2 * m by omega, Nat.mod_self]
  have hk1_val : rowC (2 * m) ⟨(k₁.val + 2 * m - k₁.val % (2 * m)) % (2 * m),
      Nat.mod_lt _ (by omega)⟩ = 1 := by
    rw [show (⟨(k₁.val + 2 * m - k₁.val % (2 * m)) % (2 * m), _⟩ : Fin (2 * m)) =
      ⟨0, by omega⟩ from Fin.ext hidx_k1]
    simp [rowC_apply, show (2 * m : ℕ) / 2 = m by omega, show 0 < m - 1 by omega]
  rw [hk1_val] at h2_0
  rcases hmem with hpos | hpos
  · have hd_k : ((k₁.val + m - 1) % (2 * m) + 2 * m - k₂.val) % (2 * m) = m - 1 := by
      simpa [Nat.mod_eq_of_lt hk2] using hpos
    have hmod_lt : (k₁.val + m - 1) % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
    have hcases := nat_mod_eq_cases (n := 2 * m) (by omega) (by omega) hd_k
    have hk_eq : k₁.val = k₂.val ∨ k₁.val + m = k₂.val ∨ k₂.val + m = k₁.val := by
      by_cases hwrap : k₁.val + m - 1 < 2 * m
      · rw [Nat.mod_eq_of_lt hwrap] at hcases
        omega
      · rw [nat_mod_sub_of_le_lt (by omega) (by omega)] at hcases
        omega
    rcases hk_eq with hk | hkm | hkm
    · exact Fin.ext hk
    · have := rowC_shift_val_m hm k₁ k₂ (Or.inl hkm); rw [this] at h2_0; omega
    · have := rowC_shift_val_m hm k₁ k₂ (Or.inr hkm); rw [this] at h2_0; omega
  · have hd_k : ((k₁.val + m - 1) % (2 * m) + 2 * m - k₂.val) % (2 * m) = 2 * m - 1 := by
      simpa [Nat.mod_eq_of_lt hk2] using hpos
    have hmod_lt : (k₁.val + m - 1) % (2 * m) < 2 * m := Nat.mod_lt _ (by omega)
    have hcases := nat_mod_eq_cases (n := 2 * m) (by omega) (by omega) hd_k
    have hk_eq : k₁.val + m = k₂.val ∨ k₂.val + m = k₁.val := by
      by_cases hwrap : k₁.val + m - 1 < 2 * m
      · rw [Nat.mod_eq_of_lt hwrap] at hcases
        omega
      · rw [nat_mod_sub_of_le_lt (by omega) (by omega)] at hcases
        omega
    have := rowC_shift_val_m hm k₁ k₂ hk_eq
    rw [this] at h2_0
    omega

end CycleConstructors

/-! ### Theorem 3.3: Classification and Count of Normal Cyclic MiD Rows -/

section CycleClassification

private lemma extDiffRotate_add {n : ℕ} (hn : 0 < n) (d : Fin n → ℤ) (a b : ℕ) :
    extDiffRotate (extDiffRotate d a) b = extDiffRotate d (a + b) := by
  ext j
  simp only [extDiffRotate_apply]
  congr 1; ext; dsimp only
  have ha := Nat.mod_lt a hn
  have hb := Nat.mod_lt b hn
  have hj := j.isLt
  have h1 : (j.val + n - b % n) % n + n - a % n =
      (j.val + n - b % n) % n + (n - a % n) := by omega
  rw [h1, Nat.mod_add_mod]
  have hmod1 : (a % n + b % n) % n = (a + b) % n := (Nat.add_mod a b n).symm
  have h3 : (j.val + n - (a + b) % n) % n = (j.val + 2 * n - (a % n + b % n)) % n := by
    rcases lt_or_ge (a % n + b % n) n with hlt | hge
    · have hEq : a % n + b % n = (a + b) % n := by rw [← hmod1, Nat.mod_eq_of_lt hlt]
      rw [hEq, show j.val + 2 * n - (a + b) % n = (j.val + n - (a + b) % n) + n by
        have := Nat.mod_lt (a + b) hn; omega, Nat.add_mod_right]
    · have hq1 : a % n + b % n = (a + b) % n + n := by
        have hmod2 := nat_mod_sub_of_le_lt hge (by omega)
        rw [← hmod1, hmod2]; omega
      rw [hq1, show j.val + 2 * n - ((a + b) % n + n) = j.val + n - (a + b) % n by omega]
  rw [h3]
  congr 1; omega

private lemma extDiffRotate_cyc_cancel {n : ℕ} (hn : 0 < n) (d : Fin n → ℤ) (k : ℕ) :
    extDiffRotate (extDiffRotate d k) (n - k % n) = d := by
  rw [extDiffRotate_add hn]
  have hmod : (k + (n - k % n)) % n = 0 := by
    have hk := Nat.mod_lt k hn
    rw [show k + (n - k % n) = (k - k % n) + n by have := Nat.mod_le k n; omega,
      Nat.add_mod_right, Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm]
  ext j
  simp only [extDiffRotate_apply, hmod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private lemma extDiffNeg_extDiffRotate {n : ℕ} (d : Fin n → ℤ) (k : ℕ) :
    extDiffNeg (extDiffRotate d k) = extDiffRotate (extDiffNeg d) k := by
  ext j; rfl

private lemma extDiff_rule1_all {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hcyc : |d ⟨2 * m - 1, by omega⟩| ≤ 1) (j : Fin (2 * m)) :
    d j + d ⟨(j.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ ≠ 0 := by
  have hd_rot := (isExtDiffRowMiD_extDiffRotate hm hd hcyc (2 * m - j.val)).1
  have hr := extDiff_rule1 hm hd_rot ⟨0, by omega⟩
  have hmodk : (2 * m - j.val) % (2 * m) = if j.val = 0 then 0 else 2 * m - j.val := by
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · simp [hj0, Nat.mod_eq_of_lt (by omega : 2 * m - j.val < 2 * m)]
  have hidx0 : (0 + 2 * m - (2 * m - j.val) % (2 * m)) % (2 * m) = j.val := by
    rw [hmodk]
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceIte]
      rw [show 0 + 2 * m - (2 * m - j.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
  have hidx1 : (0 + 1 + 2 * m - (2 * m - j.val) % (2 * m)) % (2 * m) =
      (j.val + 1) % (2 * m) := by
    rw [hmodk]
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceIte]
      rw [show 0 + 1 + 2 * m - (2 * m - j.val) = j.val + 1 by omega]
  simp only [extDiffRotate_apply] at hr
  rwa [show (⟨(0 + 2 * m - (2 * m - j.val) % (2 * m)) % (2 * m), _⟩ : Fin (2 * m)) = j from
      Fin.ext hidx0,
    show (⟨(0 + 1 + 2 * m - (2 * m - j.val) % (2 * m)) % (2 * m), _⟩ : Fin (2 * m)) =
      ⟨(j.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ from Fin.ext hidx1] at hr

private lemma cyclic_abs_le_one {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hcyc : |d ⟨2 * m - 1, by omega⟩| ≤ 1) (j : Fin (2 * m)) :
    |d j| ≤ 1 := by
  by_cases hj : j.val < 2 * m - 1
  · exact extDiff_abs_le_one hm hd ⟨j.val, hj⟩
  · have heq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
    exact heq ▸ hcyc

private lemma cyclic_nonzero_const {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hcyc : |d ⟨2 * m - 1, by omega⟩| ≤ 1)
    (hnz : ∀ j : Fin (2 * m), d j ≠ 0) :
    2 ∣ m ∧ (d = constExtDiff (2 * m) 1 ∨ d = constExtDiff (2 * m) (-1)) := by
  have hpm : ∀ j : Fin (2 * m), d j = 1 ∨ d j = -1 := fun j ↦ by
    by_cases hj : j.val < 2 * m - 1
    · have hbd := extDiff_abs_le_one hm hd ⟨j.val, hj⟩
      have heq : (⟨(⟨j.val, hj⟩ : Fin (2 * m - 1)).val, by omega⟩ : Fin (2 * m)) = j := Fin.ext rfl
      rw [heq, abs_le] at hbd
      have h0 := hnz j
      omega
    · have heq : j = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
      rw [heq]
      rw [abs_le] at hcyc
      have h0 := hnz ⟨2 * m - 1, by omega⟩
      omega
  have hsame : ∀ k : ℕ, ∀ hk : k < 2 * m, d ⟨k, hk⟩ = d ⟨0, by omega⟩ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ t ih =>
      have iht := ih (by omega)
      have hr := extDiff_rule1_all hm hd hcyc ⟨t, by omega⟩
      have hidx : (⟨((⟨t, by omega⟩ : Fin (2 * m)).val + 1) % (2 * m),
          Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨t + 1, hk⟩ :=
        Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hk)
      rw [hidx] at hr
      rcases hpm ⟨t, by omega⟩ with ht1 | ht1 <;> rcases hpm ⟨t + 1, hk⟩ with ht2 | ht2
      · rw [ht2, ← iht, ht1]
      · exfalso; apply hr; rw [ht1, ht2]; ring
      · exfalso; apply hr; rw [ht1, ht2]; ring
      · rw [ht2, ← iht, ht1]
  have hconst : d = constExtDiff (2 * m) (d ⟨0, by omega⟩) := by
    ext j; exact hsame j.val j.isLt
  have h2m : 2 ∣ m := by
    rcases hpm ⟨0, by omega⟩ with h0 | h0
    · have h01 : ∀ (j : ℕ), 0 ≤ j → ∀ _ : j ≤ m - 1, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = 1 :=
        fun j _ hj ↦ Or.inr (by rw [hsame j (by omega), h0])
      have hones : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          0 ≤ j.val ∧ j.val ≤ m - 1 ∧ d ⟨j.val, by omega⟩ = 1)).card := by
        have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
            0 ≤ j.val ∧ j.val ≤ m - 1 ∧ d ⟨j.val, by omega⟩ = 1) =
            Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h1, _⟩ ↦ by omega, fun hj ↦ ⟨Nat.zero_le _, by omega, by
            rw [hsame j.val (by omega), h0]⟩⟩
        rw [hflt, card_filter_lt_fin (by omega)]
      have ho := extDiff_rule3_parity hm hd (a := 0) (b := m - 1) (by omega) (by omega) h01 hones
      have hz0 : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          0 ≤ j.val ∧ j.val ≤ m - 1 ∧ d ⟨j.val, by omega⟩ = 0)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x hx ↦
          hnz ⟨x.val, by omega⟩ (Finset.mem_filter.mp hx).2.2.2)
      rw [hz0, add_zero] at ho
      rcases ho with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    · have h01 : ∀ (j : ℕ), 0 ≤ j → ∀ _ : j ≤ m - 1, d ⟨j, by omega⟩ = 0 ∨ d ⟨j, by omega⟩ = -1 :=
        fun j _ hj ↦ Or.inr (by rw [hsame j (by omega), h0])
      have hones : m ≤ (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          0 ≤ j.val ∧ j.val ≤ m - 1 ∧ d ⟨j.val, by omega⟩ = -1)).card := by
        have hflt : Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
            0 ≤ j.val ∧ j.val ≤ m - 1 ∧ d ⟨j.val, by omega⟩ = -1) =
            Finset.univ.filter (fun j : Fin (2 * m - 1) ↦ j.val < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h1, _⟩ ↦ by omega, fun hj ↦ ⟨Nat.zero_le _, by omega, by
            rw [hsame j.val (by omega), h0]⟩⟩
        rw [hflt, card_filter_lt_fin (by omega)]
      have ho := extDiff_rule3_parity_neg hm hd (a := 0) (b := m - 1) (by omega) (by omega)
        h01 hones
      have hz0 : (Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
          0 ≤ j.val ∧ j.val ≤ m - 1 ∧ d ⟨j.val, by omega⟩ = 0)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x hx ↦
          hnz ⟨x.val, by omega⟩ (Finset.mem_filter.mp hx).2.2.2)
      rw [hz0, add_zero] at ho
      rcases ho with ⟨t, ht⟩
      exact ⟨t, by omega⟩
  rcases hpm ⟨0, by omega⟩ with h0 | h0
  · exact ⟨h2m, Or.inl (by rw [hconst, h0])⟩
  · exact ⟨h2m, Or.inr (by rw [hconst, h0])⟩

private lemma cyclic_has_neg_of_zero {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hcyc : |d ⟨2 * m - 1, by omega⟩| ≤ 1)
    (hd0 : d ⟨0, by omega⟩ = 0) (hd1 : d ⟨1, by omega⟩ = 1) :
    ∃ j : Fin (2 * m), d j = -1 := by
  by_contra hnone
  push Not at hnone
  have h01 : ∀ j : Fin (2 * m), d j = 0 ∨ d j = 1 := fun j ↦ by
    have hbd := cyclic_abs_le_one hm hd hcyc j
    have hnj := hnone j
    rw [abs_le] at hbd
    omega
  have hsum_mod : (∑ j : Fin (2 * m), d j) % ((2 * m : ℕ) : ℤ) = 0 :=
    ((isExtDiffRowMiD_iff_spec hm d).mp hd).2.2.1
  have hge1 : 1 ≤ ∑ j : Fin (2 * m), d j := by
    have h1 : d ⟨1, by omega⟩ ≤ ∑ j : Fin (2 * m), d j :=
      Finset.single_le_sum (fun j _ ↦ by rcases h01 j with h | h <;> omega) (Finset.mem_univ _)
    omega
  have hlt : ∑ j : Fin (2 * m), d j < ((2 * m : ℕ) : ℤ) := by
    rw [← Finset.add_sum_erase (s := Finset.univ) d (Finset.mem_univ ⟨0, by omega⟩), hd0,
      zero_add]
    have hle : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * m)), d j ≤
        ∑ _ ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * m)), (1 : ℤ) :=
      Finset.sum_le_sum fun j _ ↦ by rcases h01 j with h | h <;> omega
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      nsmul_eq_mul, mul_one] at hle
    omega
  have hmod_eq : (∑ j : Fin (2 * m), d j) % ((2 * m : ℕ) : ℤ) = ∑ j : Fin (2 * m), d j :=
    Int.emod_eq_of_lt (by omega) hlt
  omega

private lemma exists_cyclic_zero_pos_neg {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hcyc : |d ⟨2 * m - 1, by omega⟩| ≤ 1)
    (hpos : ∃ a : Fin (2 * m), d a = 1) (hneg : ∃ b : Fin (2 * m), d b = -1) :
    ∃ k : Fin (2 * m),
      let e := extDiffRotate d k.val
      e ⟨0, by omega⟩ = 0 ∧ e ⟨1, by omega⟩ = 1 ∧ e ⟨2 * m - 1, by omega⟩ = -1 := by
  obtain ⟨a, ha⟩ := hpos
  obtain ⟨b, hb⟩ := hneg
  have hex : ∃ t : ℕ, 1 ≤ t ∧ t < 2 * m ∧
      d ⟨(b.val + t) % (2 * m), Nat.mod_lt _ (by omega)⟩ = 1 := by
    by_cases hba : b.val < a.val
    · refine ⟨a.val - b.val, by omega, by omega, ?_⟩
      have hidx : (⟨(b.val + (a.val - b.val)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
          a := Fin.ext (by dsimp; rw [show b.val + (a.val - b.val) = a.val by omega,
            Nat.mod_eq_of_lt a.isLt])
      rw [hidx]; exact ha
    · have hne : b.val ≠ a.val := fun heq ↦ by rw [Fin.ext heq, ha] at hb; omega
      refine ⟨2 * m + a.val - b.val, by omega, by omega, ?_⟩
      have hidx : (⟨(b.val + (2 * m + a.val - b.val)) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
          Fin (2 * m)) = a := Fin.ext (by
        dsimp; rw [show b.val + (2 * m + a.val - b.val) = a.val + 2 * m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt])
      rw [hidx]; exact ha
  classical
  let t := Nat.find hex
  have ht := Nat.find_spec hex
  have ht1 : 1 ≤ t := ht.1
  have ht_lt : t < 2 * m := ht.2.1
  have hdt : d ⟨(b.val + t) % (2 * m), Nat.mod_lt _ (by omega)⟩ = 1 := ht.2.2
  have ht2 : 2 ≤ t := by
    by_contra hlt2
    have hteq : t = 1 := by omega
    rw [hteq] at hdt
    have hr := extDiff_rule1_all hm hd hcyc b
    rw [hb, hdt] at hr
    exact hr (by ring)
  let p : Fin (2 * m) := ⟨(b.val + (t - 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hp1 : (p.val + 1) % (2 * m) = (b.val + t) % (2 * m) := by
    dsimp only [p]; rw [Nat.mod_add_mod]; congr 1; omega
  have hdp_ne1 : d p ≠ 1 := fun hp_pos ↦
    Nat.find_min hex (by omega : t - 1 < t) ⟨by omega, by omega, hp_pos⟩
  have hdp_nem1 : d p ≠ -1 := fun hp_neg ↦ by
    have hr := extDiff_rule1_all hm hd hcyc p
    have hidx : (⟨(p.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
        ⟨(b.val + t) % (2 * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext hp1
    rw [hp_neg, hidx, hdt] at hr; exact hr (by ring)
  have hdp0 : d p = 0 := by
    have hbd := cyclic_abs_le_one hm hd hcyc p
    rw [abs_le] at hbd; omega
  let prev : Fin (2 * m) := ⟨(b.val + (t - 2)) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hprev1 : (prev.val + 1) % (2 * m) = p.val := by
    dsimp only [prev, p]; rw [Nat.mod_add_mod]; congr 1; omega
  have hdprev : d prev = -1 := by
    by_cases hteq2 : t = 2
    · have hpeq : prev = b := Fin.ext (by
        dsimp only [prev]; rw [hteq2, Nat.sub_self, add_zero, Nat.mod_eq_of_lt b.isLt])
      exact hpeq ▸ hb
    · have hne1 : d prev ≠ 1 := fun h1 ↦
        Nat.find_min hex (by omega : t - 2 < t) ⟨by omega, by omega, h1⟩
      have hne0 : d prev ≠ 0 := fun h0 ↦ by
        have hr := extDiff_rule1_all hm hd hcyc prev
        have hidx : (⟨(prev.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = p :=
          Fin.ext hprev1
        rw [h0, hidx, hdp0] at hr; exact hr (by ring)
      have hbd := cyclic_abs_le_one hm hd hcyc prev
      rw [abs_le] at hbd; omega
  refine ⟨⟨(2 * m - p.val) % (2 * m), Nat.mod_lt _ (by omega)⟩, ?_, ?_, ?_⟩
  · dsimp only
    have h0 : (0 + 2 * m - (2 * m - p.val) % (2 * m) % (2 * m)) % (2 * m) = p.val := by
      rw [Nat.mod_mod]
      by_cases hp0 : p.val = 0
      · simp [hp0]
      · rw [Nat.mod_eq_of_lt (by omega : 2 * m - p.val < 2 * m),
          show 0 + 2 * m - (2 * m - p.val) = p.val by omega, Nat.mod_eq_of_lt p.isLt]
    rw [extDiffRotate_apply, show (⟨_, _⟩ : Fin (2 * m)) = p from Fin.ext h0]
    exact hdp0
  · dsimp only
    have h1 : (1 + 2 * m - (2 * m - p.val) % (2 * m) % (2 * m)) % (2 * m) =
        (b.val + t) % (2 * m) := by
      rw [Nat.mod_mod, ← hp1]
      by_cases hp0 : p.val = 0
      · simp [hp0]
      · rw [Nat.mod_eq_of_lt (by omega : 2 * m - p.val < 2 * m),
          show 1 + 2 * m - (2 * m - p.val) = p.val + 1 by omega]
    rw [extDiffRotate_apply, show (⟨_, _⟩ : Fin (2 * m)) =
        ⟨(b.val + t) % (2 * m), Nat.mod_lt _ (by omega)⟩ from Fin.ext h1]
    exact hdt
  · dsimp only
    have hlast : (2 * m - 1 + 2 * m - (2 * m - p.val) % (2 * m) % (2 * m)) % (2 * m) =
        prev.val := by
      rw [Nat.mod_mod]
      have hp_lt := prev.isLt
      by_cases hp0 : p.val = 0
      · rw [hp0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero,
          show 2 * m - 1 + 2 * m = (2 * m - 1) + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        have hmod : (prev.val + 1) % (2 * m) = 0 := hprev1.trans hp0
        by_cases hp_m : prev.val + 1 < 2 * m
        · rw [Nat.mod_eq_of_lt hp_m] at hmod; omega
        · omega
      · rw [Nat.mod_eq_of_lt (by omega : 2 * m - p.val < 2 * m),
          show 2 * m - 1 + 2 * m - (2 * m - p.val) = (p.val - 1) + 2 * m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        by_cases hlt' : prev.val + 1 < 2 * m
        · have hmod := hprev1; rw [Nat.mod_eq_of_lt hlt'] at hmod; omega
        · have hmod := hprev1; rw [show prev.val + 1 = 2 * m by omega, Nat.mod_self] at hmod
          omega
    rw [extDiffRotate_apply, show (⟨_, _⟩ : Fin (2 * m)) = prev from Fin.ext hlast]
    exact hdprev

private lemma cyclic_PN_eq {m : ℕ} (hm : 2 ≤ m) {e : Fin (2 * m) → ℤ}
    (he : IsExtDiffRowMiD e) (hcyc : |e ⟨2 * m - 1, by omega⟩| ≤ 1)
    (he0 : e ⟨0, by omega⟩ = 0) :
    (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 1)).card =
      (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = -1)).card := by
  have hbd : ∀ j : Fin (2 * m), e j = 0 ∨ e j = 1 ∨ e j = -1 := fun j ↦ by
    have h := cyclic_abs_le_one hm he hcyc j
    rw [abs_le] at h; omega
  set P := (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 1)).card
  set N := (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = -1)).card
  set Z := (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 0)).card
  have hsum_mod : (∑ j : Fin (2 * m), e j) % ((2 * m : ℕ) : ℤ) = 0 :=
    ((isExtDiffRowMiD_iff_spec hm e).mp he).2.2.1
  have hsplit : (Finset.univ : Finset (Fin (2 * m))) =
      Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 1) ∪
      (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = -1) ∪
        Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 0)) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases hbd j with h | h | h <;> tauto
  have hdj1 : Disjoint (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 1))
      (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = -1) ∪
        Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 0)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_union] at hj1 hj2; omega
  have hdj2 : Disjoint (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = -1))
      (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 0)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_filter] at hj1 hj2; omega
  have hcard_tot : P + N + Z = 2 * m := by
    have hc := congrArg Finset.card hsplit
    rw [Finset.card_fin, Finset.card_union_of_disjoint hdj1,
      Finset.card_union_of_disjoint hdj2] at hc
    omega
  have hsum_eq : ∑ j : Fin (2 * m), e j = (P : ℤ) - (N : ℤ) := by
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdj1, Finset.sum_union hdj2]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 1), e j = (P : ℤ) := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hm1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = -1), e j = -(N : ℤ) := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul, mul_neg_one]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 0), e j = 0 := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul, mul_zero]
    rw [h1, hm1, h0]; ring
  have hZ_pos : 1 ≤ Z := Finset.card_pos.mpr ⟨⟨0, by omega⟩, by simp [he0]⟩
  rw [hsum_eq] at hsum_mod
  have hzero := int_mul_zero_of_abs_lt (by omega : (0 : ℤ) < 2 * m) (by omega) (by omega)
    (Int.dvd_of_emod_eq_zero hsum_mod)
  omega

private lemma cyclic_exists_other_zero {m : ℕ} (hm : 2 ≤ m) {e : Fin (2 * m) → ℤ}
    (he : IsExtDiffRowMiD e) (hcyc : |e ⟨2 * m - 1, by omega⟩| ≤ 1)
    (he1 : e ⟨1, by omega⟩ = 1) (helast : e ⟨2 * m - 1, by omega⟩ = -1) :
    ∃ u : Fin (2 * m), 0 < u.val ∧ u.val < 2 * m - 1 ∧ e u = 0 := by
  have hbd : ∀ j : Fin (2 * m), e j = 0 ∨ e j = 1 ∨ e j = -1 := fun j ↦ by
    have h := cyclic_abs_le_one hm he hcyc j
    rw [abs_le] at h; omega
  by_contra hnone
  push Not at hnone
  have hsame : ∀ k : ℕ, ∀ hk : 1 + k < 2 * m, e ⟨1 + k, hk⟩ = 1 := by
    intro k hk
    induction k with
    | zero => exact he1
    | succ k' ih =>
      have ih' := ih (by omega)
      have hnz : e ⟨1 + (k' + 1), hk⟩ ≠ 0 := by
        by_cases hlt : 1 + (k' + 1) < 2 * m - 1
        · exact hnone ⟨1 + (k' + 1), hk⟩ (by dsimp; omega) hlt
        · have heq : (⟨1 + (k' + 1), hk⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq, helast]; omega
      have hr := extDiff_rule1_all hm he hcyc ⟨1 + k', by omega⟩
      have hidx : (⟨((⟨1 + k', by omega⟩ : Fin (2 * m)).val + 1) % (2 * m),
          Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨1 + (k' + 1), hk⟩ :=
        Fin.ext (by dsimp; rw [show (1 + k') + 1 = 1 + (k' + 1) by omega, Nat.mod_eq_of_lt hk])
      rw [ih', hidx] at hr
      rcases hbd ⟨1 + (k' + 1), hk⟩ with h0 | h1 | hm1
      · exact False.elim (hnz h0)
      · exact h1
      · exact False.elim (hr (by rw [hm1]; ring))
  have hbad := hsame (2 * m - 2) (by omega)
  have heq : (⟨1 + (2 * m - 2), by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq, helast] at hbad; omega

private lemma cyclic_neg_after_u {m u : ℕ} (hm : 2 ≤ m) {e : Fin (2 * m) → ℤ}
    (he : IsExtDiffRowMiD e) (hcyc : |e ⟨2 * m - 1, by omega⟩| ≤ 1)
    (helast : e ⟨2 * m - 1, by omega⟩ = -1)
    (hu_max : ∀ j : ℕ, u < j → ∀ hj : j < 2 * m - 1, e ⟨j, by omega⟩ ≠ 0) :
    ∀ j : ℕ, u < j → ∀ hj : j < 2 * m, e ⟨j, hj⟩ = -1 := by
  have hbd : ∀ j : Fin (2 * m), e j = 0 ∨ e j = 1 ∨ e j = -1 := fun j ↦ by
    have h := cyclic_abs_le_one hm he hcyc j
    rw [abs_le] at h; omega
  have hstep : ∀ t : ℕ, ∀ ht : u < 2 * m - 1 - t, e ⟨2 * m - 1 - t, by omega⟩ = -1 := by
    intro t ht
    induction t with
    | zero => simpa using helast
    | succ t' ih =>
      have iht := ih (by omega)
      have hnz : e ⟨2 * m - 1 - (t' + 1), by omega⟩ ≠ 0 := hu_max _ (by omega) (by omega)
      have hr := extDiff_rule1_all hm he hcyc ⟨2 * m - 1 - (t' + 1), by omega⟩
      have hidx : (⟨((⟨2 * m - 1 - (t' + 1), by omega⟩ : Fin (2 * m)).val + 1) % (2 * m),
          Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = ⟨2 * m - 1 - t', by omega⟩ :=
        Fin.ext (by dsimp; rw [show 2 * m - 1 - (t' + 1) + 1 = 2 * m - 1 - t' by omega,
          Nat.mod_eq_of_lt (by omega)])
      rw [hidx, iht] at hr
      rcases hbd ⟨2 * m - 1 - (t' + 1), by omega⟩ with h0 | h1 | hm1
      · exact False.elim (hnz h0)
      · exact False.elim (hr (by rw [h1]; ring))
      · exact hm1
  intro j hj1 hj2
  have h := hstep (2 * m - 1 - j) (by omega)
  have heq : (⟨2 * m - 1 - (2 * m - 1 - j), by omega⟩ : Fin (2 * m)) = ⟨j, hj2⟩ :=
    Fin.ext (by dsimp; omega)
  rwa [heq] at h

private lemma cyclic_no_mid_zero {m u : ℕ} (hm : 2 ≤ m) {e : Fin (2 * m) → ℤ}
    (he : IsExtDiffRowMiD e) (hcyc : |e ⟨2 * m - 1, by omega⟩| ≤ 1)
    (he1 : e ⟨1, by omega⟩ = 1) (hu_lt : u < 2 * m - 1) (heu : e ⟨u, by omega⟩ = 0)
    (hPN : (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 1)).card =
      (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = -1)).card)
    (hN_eq : (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = -1)).card = 2 * m - 1 - u)
    (hno_neg_le_u : ∀ j : ℕ, j ≤ u → ∀ hj : j < 2 * m - 1, e ⟨j, by omega⟩ ≠ -1)
    (hneg_after_u : ∀ j : ℕ, u < j → ∀ hj : j < 2 * m, e ⟨j, hj⟩ = -1) :
    ∀ j : ℕ, 0 < j → ∀ hj : j < u, e ⟨j, by omega⟩ ≠ 0 := by
  have hbd : ∀ j : Fin (2 * m), e j = 0 ∨ e j = 1 ∨ e j = -1 := fun j ↦ by
    have h := cyclic_abs_le_one hm he hcyc j
    rw [abs_le] at h; omega
  by_contra hcon
  push Not at hcon
  classical
  let zerosMid := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
    0 < j.val ∧ j.val < u ∧ e ⟨j.val, by omega⟩ = 0)
  have hzm_ne : zerosMid.Nonempty := by
    obtain ⟨w, hw1, hw2, hwe⟩ := hcon
    exact ⟨⟨w, by omega⟩, by simp [zerosMid, hw1, hw2, hwe]⟩
  obtain ⟨wFin, hw_mem, _⟩ := Finset.exists_mem_eq_sup' hzm_ne Fin.val
  set w' := wFin.val
  have hw'_pos : 0 < w' := (Finset.mem_filter.mp hw_mem).2.1
  have hw'_lt : w' < u := (Finset.mem_filter.mp hw_mem).2.2.1
  have hew' : e ⟨w', by omega⟩ = 0 := (Finset.mem_filter.mp hw_mem).2.2.2
  have hw'_ne1 : w' ≠ 1 := fun h1 ↦ by
    have : e ⟨1, by omega⟩ = 0 :=
      (Fin.ext h1 : (⟨w', by omega⟩ : Fin (2 * m)) = ⟨1, by omega⟩) ▸ hew'
    rw [he1] at this; omega
  have hmid_ones : ∀ j : ℕ, w' < j → ∀ hj : j < u, e ⟨j, by omega⟩ = 1 := fun j hj1 hj2 ↦ by
    have hnz : e ⟨j, by omega⟩ ≠ 0 := fun hz ↦ by
      have hle := Finset.le_sup' Fin.val
        (by simp [zerosMid, show 0 < j by omega, hj2, hz] :
          (⟨j, by omega⟩ : Fin (2 * m - 1)) ∈ zerosMid)
      dsimp only at hle; omega
    have hnm1 := hno_neg_le_u j (by omega) (by omega)
    rcases hbd ⟨j, by omega⟩ with h0 | h1 | hm1
    · exact False.elim (hnz h0)
    · exact h1
    · exact False.elim (hnm1 hm1)
  have hP_ge : (u - w' - 1) + 1 ≤
      (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 1)).card := by
    let onesBlock := Finset.univ.filter (fun j : Fin (2 * m) ↦ w' < j.val ∧ j.val < u)
    have hsub : insert (⟨1, by omega⟩ : Fin (2 * m)) onesBlock ⊆
        Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 1) := by
      intro x hx
      simp only [Finset.mem_insert, onesBlock, Finset.mem_filter, Finset.mem_univ, true_and]
        at hx ⊢
      rcases hx with rfl | ⟨hx1, hx2⟩
      · exact he1
      · exact hmid_ones x.val hx1 hx2
    have hnotmem : (⟨1, by omega⟩ : Fin (2 * m)) ∉ onesBlock := by
      simp only [onesBlock, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hcard_block := card_filter_Ioo_fin (n := 2 * m) (a := w') (b := u) hw'_lt (by omega)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem] at hle
    change onesBlock.card = u - w' - 1 at hcard_block
    omega
  have hr2 := extDiff_rule2 hm he (a := w') (p := w') (q := u) (b := 2 * m - 2)
    le_rfl hw'_lt (by omega) (by omega) (fun j _ hj ↦ absurd hj (by omega)) hew'
    hmid_ones heu (fun j hj1 _ ↦ hneg_after_u (j + 1) (by omega) (by omega))
  omega

private lemma cyclic_of_zero_pos_neg_eq {m : ℕ} (hm : 2 ≤ m) {e : Fin (2 * m) → ℤ}
    (he : IsExtDiffRowMiD e) (hcyc : |e ⟨2 * m - 1, by omega⟩| ≤ 1)
    (he0 : e ⟨0, by omega⟩ = 0) (he1 : e ⟨1, by omega⟩ = 1)
    (helast : e ⟨2 * m - 1, by omega⟩ = -1) :
    e = extDiffRotate (rowC (2 * m)) 1 := by
  have hbd : ∀ j : Fin (2 * m), e j = 0 ∨ e j = 1 ∨ e j = -1 := fun j ↦ by
    have h := cyclic_abs_le_one hm he hcyc j
    rw [abs_le] at h; omega
  have hPN := cyclic_PN_eq hm he hcyc he0
  classical
  let zerosIn := Finset.univ.filter (fun j : Fin (2 * m - 1) ↦
    0 < j.val ∧ e ⟨j.val, by omega⟩ = 0)
  have hzeros_ne : zerosIn.Nonempty := by
    obtain ⟨u, hu1, hu2, hue⟩ := cyclic_exists_other_zero hm he hcyc he1 helast
    exact ⟨⟨u.val, hu2⟩, by simp [zerosIn, hu1, hue]⟩
  obtain ⟨uFin, hu_mem, _⟩ := Finset.exists_mem_eq_sup' hzeros_ne Fin.val
  set u := uFin.val
  have hu_pos : 0 < u := (Finset.mem_filter.mp hu_mem).2.1
  have hu_lt : u < 2 * m - 1 := uFin.isLt
  have heu : e ⟨u, by omega⟩ = 0 := (Finset.mem_filter.mp hu_mem).2.2
  have hu_max : ∀ j : ℕ, u < j → ∀ hj : j < 2 * m - 1, e ⟨j, by omega⟩ ≠ 0 := fun j hj1 hj2 hz ↦ by
    have hle := Finset.le_sup' Fin.val
      (by simp [zerosIn, show 0 < j by omega, hz] : (⟨j, hj2⟩ : Fin (2 * m - 1)) ∈ zerosIn)
    dsimp only at hle; omega
  have hu_ge2 : 2 ≤ u := by
    by_contra hlt2
    have h1 := heu
    have heq : (⟨u, by omega⟩ : Fin (2 * m)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq, he1] at h1
    omega
  have hno_neg_le_u : ∀ j : ℕ, j ≤ u → ∀ hj : j < 2 * m - 1, e ⟨j, by omega⟩ ≠ -1 := by
    intro j hju hj hjneg
    by_cases hj0 : j = 0
    · have heq : (⟨j, by omega⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, he0] at hjneg; omega
    · by_cases hju' : j = u
      · have heq : (⟨j, by omega⟩ : Fin (2 * m)) = ⟨u, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, heu] at hjneg; omega
      · exact extDiff_no_mixed_zero_block hm he (a := 0) (b := u) (by omega) hu_lt he0 heu
          ⟨⟨1, by omega⟩, by dsimp; omega, by dsimp; omega, he1⟩
          ⟨⟨j, hj⟩, by dsimp; omega, by dsimp; omega, hjneg⟩
  have hneg_after_u := cyclic_neg_after_u hm he hcyc helast hu_max
  have hN_eq : (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = -1)).card = 2 * m - 1 - u := by
    have heq_flt : Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = -1) =
        Finset.univ.filter (fun j : Fin (2 * m) ↦ u < j.val ∧ j.val < 2 * m) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        refine ⟨?_, x.isLt⟩
        by_contra hle
        by_cases hx_lt : x.val < 2 * m - 1
        · exact hno_neg_le_u x.val (by omega) hx_lt hx
        · omega
      · rintro ⟨hx, _⟩; exact hneg_after_u x.val hx x.isLt
    rw [heq_flt, card_filter_Ioo_fin (by omega) le_rfl]
    omega
  have hno_mid_zero := cyclic_no_mid_zero hm he hcyc he1 hu_lt heu hPN hN_eq
    hno_neg_le_u hneg_after_u
  have hmid_ones : ∀ j : ℕ, 0 < j → ∀ hj : j < u, e ⟨j, by omega⟩ = 1 := fun j hj1 hj2 ↦ by
    have hnz := hno_mid_zero j hj1 hj2
    have hnm1 := hno_neg_le_u j (by omega) (by omega)
    rcases hbd ⟨j, by omega⟩ with h0 | h1 | hm1
    · exact False.elim (hnz h0)
    · exact h1
    · exact False.elim (hnm1 hm1)
  have hP_eq : (Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 1)).card = u - 1 := by
    have heq_flt : Finset.univ.filter (fun j : Fin (2 * m) ↦ e j = 1) =
        Finset.univ.filter (fun j : Fin (2 * m) ↦ 0 < j.val ∧ j.val < u) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_contra hnot
        rcases show x.val = 0 ∨ u ≤ x.val by omega with hx0 | hux
        · rw [(Fin.ext hx0 : x = ⟨0, by omega⟩), he0] at hx; omega
        · by_cases hxu : x.val = u
          · rw [(Fin.ext hxu : x = ⟨u, by omega⟩), heu] at hx; omega
          · have := hneg_after_u x.val (by omega) x.isLt; rw [hx] at this; omega
      · rintro ⟨hx1, hx2⟩; exact hmid_ones x.val hx1 hx2
    rw [heq_flt, card_filter_Ioo_fin hu_pos (by omega)]
    omega
  have hu_eq_m : u = m := by omega
  ext j
  rw [extDiffRotate_apply, rowC_apply, show (2 * m : ℕ) / 2 = m by omega,
    Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
  have hj := j.isLt
  by_cases hj0 : j.val = 0
  · have hmod : (j.val + 2 * m - 1) % (2 * m) = 2 * m - 1 := by
      rw [hj0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hidx : (⟨(j.val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
        ⟨2 * m - 1, by omega⟩ := Fin.ext hmod
    rw [hidx]
    simp only [show ¬ (2 * m - 1 < m - 1) by omega, show ¬ (2 * m - 1 = m - 1) by omega,
      lt_self_iff_false, ↓reduceIte]
    exact (Fin.ext hj0 : j = ⟨0, by omega⟩) ▸ he0
  · have hmod : (j.val + 2 * m - 1) % (2 * m) = j.val - 1 := by
      rw [show j.val + 2 * m - 1 = (j.val - 1) + 2 * m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hidx : (⟨(j.val + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
        ⟨j.val - 1, by omega⟩ := Fin.ext hmod
    rw [hidx]
    rcases lt_trichotomy j.val m with hjm | hjm | hjm
    · simp only [show j.val - 1 < m - 1 by omega, ↓reduceIte]
      exact hmid_ones j.val (by omega) (by omega)
    · simp only [show j.val - 1 = m - 1 by omega, lt_self_iff_false, ↓reduceIte]
      exact (Fin.ext (by dsimp; omega) : j = ⟨u, by omega⟩) ▸ heu
    · simp only [show ¬ (j.val - 1 < m - 1) by omega, show ¬ (j.val - 1 = m - 1) by omega,
        show j.val - 1 < 2 * m - 1 by omega, ↓reduceIte]
      exact hneg_after_u j.val (by omega) hj

private lemma cyclic_tail_abs_le_one_of_rot {m : ℕ} (hm : 2 ≤ m) {d : Fin (2 * m) → ℤ}
    (hd : IsExtDiffRowMiD d) (hcyc : |d ⟨2 * m - 1, by omega⟩| ≤ 1) (k : ℕ) :
    |extDiffRotate d k ⟨2 * m - 1, by omega⟩| ≤ 1 := by
  have hrot := isExtDiffRowMiD_extDiffRotate hm hd hcyc k
  have hr_mid := ((normalMiDRowEquivExtDiffRow hm).symm ⟨extDiffRotate d k, hrot.1⟩).2
  change IsNormalMiDRow (by omega) (fromExtDiffRow (by omega) (extDiffRotate d k)) at hr_mid
  have hc := (isCyclicRow_iff_extDiffTail_le (by omega) hr_mid.1).mp hrot.2
  have hed : extDiffRow (fromExtDiffRow (by omega : 0 < 2 * m) (extDiffRotate d k)) =
      extDiffRotate d k :=
    congrArg Subtype.val ((normalMiDRowEquivExtDiffRow hm).right_inv ⟨extDiffRotate d k, hrot.1⟩)
  have hm1 : (m : ℤ) - ((m - 1 : ℕ) : ℤ) = 1 := by omega
  have hle := hc.2
  rw [extDiffTail_def, hed, hm1] at hle
  exact hle

/-- An even-order extended difference row `d` corresponds to a cyclic maximum-inner-distance row
iff `d` is a rotation of `rowC (2 * m)` or (when `2 ∣ m`) one of the constant rows
`constExtDiff (2 * m) (±1)`. -/
theorem isCyclic_extDiff_iff {m : ℕ} (hm : 2 ≤ m) (d : Fin (2 * m) → ℤ) :
    (IsExtDiffRowMiD d ∧ |d ⟨2 * m - 1, by omega⟩| ≤ 1) ↔
      (∃ k : Fin (2 * m), d = extDiffRotate (rowC (2 * m)) k.val) ∨
        (2 ∣ m ∧ (d = constExtDiff (2 * m) 1 ∨ d = constExtDiff (2 * m) (-1))) := by
  constructor
  · rintro ⟨hd, hcyc⟩
    by_cases hnz : ∀ j : Fin (2 * m), d j ≠ 0
    · exact Or.inr (cyclic_nonzero_const hm hd hcyc hnz)
    · push Not at hnz
      obtain ⟨j₀, hj₀⟩ := hnz
      left
      set k₀ : ℕ := 2 * m - j₀.val
      set d₁ : Fin (2 * m) → ℤ := extDiffRotate d k₀
      have hrot₁ := isExtDiffRowMiD_extDiffRotate hm hd hcyc k₀
      have hd₁_0 : d₁ ⟨0, by omega⟩ = 0 := by
        have hmod : (0 + 2 * m - k₀ % (2 * m)) % (2 * m) = j₀.val := by
          by_cases hj0z : j₀.val = 0
          · simp [k₀, hj0z]
          · have hk0_lt : k₀ < 2 * m := by dsimp only [k₀]; omega
            rw [Nat.mod_eq_of_lt hk0_lt]
            dsimp only [k₀]
            rw [show 0 + 2 * m - (2 * m - j₀.val) = j₀.val by omega, Nat.mod_eq_of_lt j₀.isLt]
        dsimp only [d₁]
        rw [extDiffRotate_apply, show (⟨_, _⟩ : Fin (2 * m)) = j₀ from Fin.ext hmod]
        exact hj₀
      have hcyc₁ : |d₁ ⟨2 * m - 1, by omega⟩| ≤ 1 :=
        cyclic_tail_abs_le_one_of_rot hm hd hcyc k₀
      have hd₁_1 : d₁ ⟨1, by omega⟩ = 1 ∨ d₁ ⟨1, by omega⟩ = -1 := by
        have hbd := extDiff_abs_le_one hm hrot₁.1 ⟨1, by omega⟩
        have hr := extDiff_rule1 hm hrot₁.1 ⟨0, by omega⟩
        change d₁ ⟨0, by omega⟩ + d₁ ⟨1, by omega⟩ ≠ 0 at hr
        change |d₁ ⟨1, by omega⟩| ≤ 1 at hbd
        rw [hd₁_0, zero_add] at hr
        rw [abs_le] at hbd
        omega
      have hex_rot : ∀ {d' : Fin (2 * m) → ℤ}, IsExtDiffRowMiD d' →
          |d' ⟨2 * m - 1, by omega⟩| ≤ 1 → d' ⟨0, by omega⟩ = 0 → d' ⟨1, by omega⟩ = 1 →
          ∃ k : Fin (2 * m), d' = extDiffRotate (rowC (2 * m)) k.val := by
        intro d' hd' hcyc' hd'0 hd'1
        obtain ⟨b, hb⟩ := cyclic_has_neg_of_zero hm hd' hcyc' hd'0 hd'1
        obtain ⟨k₁, he0, he1, helast⟩ :=
          exists_cyclic_zero_pos_neg hm hd' hcyc' ⟨⟨1, by omega⟩, hd'1⟩ ⟨b, hb⟩
        have hrot_k := isExtDiffRowMiD_extDiffRotate hm hd' hcyc' k₁.val
        have hcyc_k : |(extDiffRotate d' k₁.val) ⟨2 * m - 1, by omega⟩| ≤ 1 :=
          cyclic_tail_abs_le_one_of_rot hm hd' hcyc' k₁.val
        have heq := cyclic_of_zero_pos_neg_eq hm hrot_k.1 hcyc_k he0 he1 helast
        have hback := congrArg (fun x ↦ extDiffRotate x (2 * m - k₁.val % (2 * m))) heq
        rw [extDiffRotate_cyc_cancel (by omega), extDiffRotate_add (by omega)] at hback
        exact ⟨⟨(1 + (2 * m - k₁.val % (2 * m))) % (2 * m), Nat.mod_lt _ (by omega)⟩,
          hback.trans (by ext j; simp only [extDiffRotate_apply, Nat.mod_mod])⟩
      rcases hd₁_1 with hd1p | hd1m
      · obtain ⟨k, hk⟩ := hex_rot hrot₁.1 hcyc₁ hd₁_0 hd1p
        have hback := congrArg (fun x ↦ extDiffRotate x (2 * m - k₀ % (2 * m))) hk
        rw [extDiffRotate_cyc_cancel (by omega), extDiffRotate_add (by omega)] at hback
        exact ⟨⟨(k.val + (2 * m - k₀ % (2 * m))) % (2 * m), Nat.mod_lt _ (by omega)⟩,
          hback.trans (by ext j; simp only [extDiffRotate_apply, Nat.mod_mod])⟩
      · have hd₁_neg : IsExtDiffRowMiD (extDiffNeg d₁) :=
          isExtDiffRowMiD_extDiffNeg (by omega) hrot₁.1
        have hcyc_neg : |extDiffNeg d₁ ⟨2 * m - 1, by omega⟩| ≤ 1 := by
          simpa [extDiffNeg_apply] using hcyc₁
        obtain ⟨k, hk⟩ := hex_rot hd₁_neg hcyc_neg (by simp [hd₁_0]) (by simp [hd1m])
        have hk' := congrArg extDiffNeg hk
        rw [extDiffNeg_extDiffNeg, extDiffNeg_extDiffRotate, extDiffNeg_rowC hm,
          extDiffRotate_add (by omega)] at hk'
        have hback := congrArg (fun x ↦ extDiffRotate x (2 * m - k₀ % (2 * m))) hk'
        rw [extDiffRotate_cyc_cancel (by omega), extDiffRotate_add (by omega)] at hback
        exact ⟨⟨(m + k.val + (2 * m - k₀ % (2 * m))) % (2 * m), Nat.mod_lt _ (by omega)⟩,
          hback.trans (by ext j; simp only [extDiffRotate_apply, Nat.mod_mod])⟩
  · rintro (⟨k, rfl⟩ | ⟨h2m, rfl | rfl⟩)
    · have hrc_tail : |rowC (2 * m) ⟨2 * m - 1, by omega⟩| ≤ 1 := by
        simp [rowC_apply, show (2 * m : ℕ) / 2 = m by omega,
          show ¬ (2 * m - 1 < m - 1) by omega, show ¬ (2 * m - 1 = m - 1) by omega]
      exact ⟨(isExtDiffRowMiD_extDiffRotate hm (isExtDiffRowMiD_rowC hm) hrc_tail k.val).1,
        cyclic_tail_abs_le_one_of_rot hm (isExtDiffRowMiD_rowC hm) hrc_tail k.val⟩
    · exact ⟨isExtDiffRowMiD_constExtDiff hm h2m (Or.inl rfl), by simp⟩
    · exact ⟨isExtDiffRowMiD_constExtDiff hm h2m (Or.inr rfl), by simp⟩

private def normalCyclicMiDRowEquivExtDiff {m : ℕ} (hm : 2 ≤ m) :
    {r : Fin (2 * m) → Fin (2 * m) // IsNormalRow (by omega) r ∧ IsCyclicRow r (m - 1)} ≃
      {d : Fin (2 * m) → ℤ // IsExtDiffRowMiD d ∧ |d ⟨2 * m - 1, by omega⟩| ≤ 1} where
  toFun r :=
    ⟨extDiffRow r.1,
    ⟨⟨by omega, r.1, ⟨r.2.1, le_antisymm
        (by simpa [show (2 * m - 1) / 2 = m - 1 by omega] using
          rowInnerDist_le_max (by omega) r.2.1.1)
        (by rw [show (2 * m - 1) / 2 = m - 1 by omega, le_rowInnerDist_iff (by omega)]
            exact r.2.2.2.1)⟩, rfl⟩,
    by
      have hc := (isCyclicRow_iff_extDiffTail_le (by omega) r.2.1).mp r.2.2
      have hm1 : (m : ℤ) - ((m - 1 : ℕ) : ℤ) = 1 := by omega
      have hle := hc.2
      rw [extDiffTail_def] at hle
      omega⟩⟩
  invFun d :=
    ⟨((normalMiDRowEquivExtDiffRow hm).symm ⟨d.1, d.2.1⟩).1, by
      have hmid := ((normalMiDRowEquivExtDiffRow hm).symm ⟨d.1, d.2.1⟩).2
      refine ⟨hmid.1, (isCyclicRow_iff_extDiffTail_le (by omega) hmid.1).mpr ⟨?_, ?_⟩⟩
      · rw [hmid.2, show (2 * m - 1) / 2 = m - 1 by omega]
      · have hed : extDiffRow ((normalMiDRowEquivExtDiffRow hm).symm ⟨d.1, d.2.1⟩).1 = d.1 :=
          congrArg Subtype.val ((normalMiDRowEquivExtDiffRow hm).right_inv ⟨d.1, d.2.1⟩)
        rw [extDiffTail_def, hed]; omega⟩
  left_inv r := by
    apply Subtype.ext
    have hrmid : IsNormalMiDRow (by omega) r.1 :=
      ⟨r.2.1, le_antisymm
        (by simpa [show (2 * m - 1) / 2 = m - 1 by omega] using
          rowInnerDist_le_max (by omega) r.2.1.1)
        (by rw [show (2 * m - 1) / 2 = m - 1 by omega, le_rowInnerDist_iff (by omega)]
            exact r.2.2.2.1)⟩
    change ((normalMiDRowEquivExtDiffRow hm).symm
      ((normalMiDRowEquivExtDiffRow hm) ⟨r.1, hrmid⟩)).1 =
      (⟨r.1, hrmid⟩ : {r : Fin (2 * m) → Fin (2 * m) // IsNormalMiDRow (by omega) r}).1
    exact congrArg Subtype.val ((normalMiDRowEquivExtDiffRow hm).left_inv ⟨r.1, hrmid⟩)
  right_inv d := by
    apply Subtype.ext
    change ((normalMiDRowEquivExtDiffRow hm)
      ((normalMiDRowEquivExtDiffRow hm).symm ⟨d.1, d.2.1⟩)).1 =
      (⟨d.1, d.2.1⟩ : {d : Fin (2 * m) → ℤ // IsExtDiffRowMiD d}).1
    exact congrArg Subtype.val ((normalMiDRowEquivExtDiffRow hm).right_inv ⟨d.1, d.2.1⟩)

private lemma extDiffRotate_rowC_ne_const {m : ℕ} (hm : 2 ≤ m) (k : Fin (2 * m)) (v : ℤ)
    (hv : v = 1 ∨ v = -1) :
    extDiffRotate (rowC (2 * m)) k.val ≠ constExtDiff (2 * m) v := by
  intro heq
  let j : Fin (2 * m) := ⟨(m - 1 + k.val) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have h0 : extDiffRotate (rowC (2 * m)) k.val j = 0 := by
    have hidx : (j.val + 2 * m - k.val % (2 * m)) % (2 * m) = m - 1 := by
      dsimp only [j]
      rw [Nat.mod_eq_of_lt k.isLt]
      by_cases hk : m - 1 + k.val < 2 * m
      · rw [Nat.mod_eq_of_lt hk, show m - 1 + k.val + 2 * m - k.val = (m - 1) + 2 * m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [show m - 1 + k.val = (m - 1 + k.val - 2 * m) + 2 * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : m - 1 + k.val - 2 * m < 2 * m),
          show m - 1 + k.val - 2 * m + 2 * m - k.val = m - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
    rw [extDiffRotate_apply, show (⟨_, _⟩ : Fin (2 * m)) = ⟨m - 1, by omega⟩ from Fin.ext hidx]
    simp [rowC_apply, show (2 * m : ℕ) / 2 = m by omega]
  have h1 := congrFun heq j
  rw [h0, constExtDiff_apply] at h1
  rcases hv with rfl | rfl <;> omega

/-- The number of normal cyclic maximum-inner-distance rows of even order `n = 2 * m` (`m ≥ 2`) is
`n + 2` when `2 ∣ m` and `n` when `¬ 2 ∣ m`. -/
theorem natCard_normalCyclicMiDRow {m : ℕ} (hm : 2 ≤ m) :
    Nat.card {r : Fin (2 * m) → Fin (2 * m) //
      IsNormalRow (by omega) r ∧ IsCyclicRow r (m - 1)} =
      if 2 ∣ m then 2 * m + 2 else 2 * m := by
  rw [Nat.card_congr (normalCyclicMiDRowEquivExtDiff hm)]
  by_cases h2m : 2 ∣ m
  · simp only [h2m, ↓reduceIte]
    let f : Fin (2 * m) ⊕ Bool →
        {d : Fin (2 * m) → ℤ // IsExtDiffRowMiD d ∧ |d ⟨2 * m - 1, by omega⟩| ≤ 1}
      | Sum.inl k => ⟨extDiffRotate (rowC (2 * m)) k.val,
          (isCyclic_extDiff_iff hm _).mpr (Or.inl ⟨k, rfl⟩)⟩
      | Sum.inr true => ⟨constExtDiff (2 * m) 1,
          (isCyclic_extDiff_iff hm _).mpr (Or.inr ⟨h2m, Or.inl rfl⟩)⟩
      | Sum.inr false => ⟨constExtDiff (2 * m) (-1),
          (isCyclic_extDiff_iff hm _).mpr (Or.inr ⟨h2m, Or.inr rfl⟩)⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro (k₁ | b₁) (k₂ | b₂) h
        · exact congrArg Sum.inl (extDiffRotate_rowC_injective hm (congrArg Subtype.val h))
        · exfalso
          have h' := congrArg Subtype.val h
          cases b₂
          · exact extDiffRotate_rowC_ne_const hm k₁ (-1) (Or.inr rfl) h'
          · exact extDiffRotate_rowC_ne_const hm k₁ 1 (Or.inl rfl) h'
        · exfalso
          have h' := congrArg Subtype.val h
          cases b₁
          · exact extDiffRotate_rowC_ne_const hm k₂ (-1) (Or.inr rfl) h'.symm
          · exact extDiffRotate_rowC_ne_const hm k₂ 1 (Or.inl rfl) h'.symm
        · cases b₁ <;> cases b₂
          · rfl
          · exfalso; have h' := congrFun (congrArg Subtype.val h) ⟨0, by omega⟩; simp [f] at h'
          · exfalso; have h' := congrFun (congrArg Subtype.val h) ⟨0, by omega⟩; simp [f] at h'
          · rfl
      · rintro ⟨d, hd⟩
        rcases (isCyclic_extDiff_iff hm d).mp hd with ⟨k, rfl⟩ | ⟨_, rfl | rfl⟩
        · exact ⟨Sum.inl k, rfl⟩
        · exact ⟨Sum.inr true, rfl⟩
        · exact ⟨Sum.inr false, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_sum, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool]
  · simp only [h2m, ↓reduceIte]
    let f : Fin (2 * m) →
        {d : Fin (2 * m) → ℤ // IsExtDiffRowMiD d ∧ |d ⟨2 * m - 1, by omega⟩| ≤ 1} :=
      fun k ↦ ⟨extDiffRotate (rowC (2 * m)) k.val,
        (isCyclic_extDiff_iff hm _).mpr (Or.inl ⟨k, rfl⟩)⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun k₁ k₂ h ↦ extDiffRotate_rowC_injective hm (congrArg Subtype.val h), ?_⟩
      rintro ⟨d, hd⟩
      rcases (isCyclic_extDiff_iff hm d).mp hd with ⟨k, rfl⟩ | ⟨h2, _⟩
      · exact ⟨k, rfl⟩
      · exact False.elim (h2m h2)
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_fin]

end CycleClassification

end Papers.arxiv_2112_13912
