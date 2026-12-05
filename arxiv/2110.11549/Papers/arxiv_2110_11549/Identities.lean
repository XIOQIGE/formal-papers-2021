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

public import PaperLib.Combinatorics.Matroid.UniformEhrhart
public import Papers.arxiv_2110_11549.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Initial Values, Symmetries, and the Uniform Matroid Ehrhart Bridge

Initial values of $F(a,b,c,t)$, the symmetry and shift identities of Lemma 4.1
(`Lemma \ref{abba}`), the uniform matroid specialization (`Corollary \ref{coro1}`), and the
`c = ±1` reduction of `Conjecture \ref{cf}` for Neil J. Y. Fan and Yao Li,
*On the Ehrhart Polynomial of Schubert Matroids* (`arXiv:2110.11549`).

## Main declarations

- **Initial values**: `fCount_zero_right`, `fCount_t_one`, `fCount_one_middle_neg`,
  `fCount_one_middle_nonneg`, `fCount_one_middle_nonneg_counterexample`, `fCount_one_middle`.
- **Symmetry and shift identities (`Lemma \ref{abba}`)**: `fCount_swap`, `fFabct_swap`,
  `fPoly_swap`, `fCount_shift`, `fFabct_shift`, `fCount_sum_zero_left`, `fFabct_sum_zero_left`.
- **Uniform matroid Ehrhart bridge (`Corollary \ref{coro1}` & `Conjecture \ref{cf}`)**:
  `unifSet`, `schubertMatroid_unifSet`, `ehrhartCount_unif_eq_fCount`,
  `fPoly_zero_eq_unifEhrhartPoly`, `katzman_uniform_ehrhart`, `isPolyCoeffNonneg_fPoly_zero`,
  `conjectureCF_iff_pm_one`.

## Source correspondence

In `main.tex`:
- Section 1 (`main.tex:180-201`): `unifSet`, `schubertMatroid_unifSet`,
  `katzman_uniform_ehrhart` (`Corollary \ref{coro1}`), `conjectureCF_iff_pm_one`.
- Section 4 (`main.tex:759-804`): `fCount_zero_right`, `fCount_t_one`,
  `fCount_one_middle_neg`, `fCount_one_middle_nonneg`, `fCount_one_middle`,
  `Lemma \ref{abba}` (`\eqref{dh}`, `\eqref{shiftab}`, `\eqref{sfba}`).

## Formalization Notes

- In `\eqref{fa1ct}` (`main.tex:761-764`), the non-negative-`c` formula omits `j ≥ 2` terms in
  `\eqref{Fabct}` and fails when `c ≥ t + 2`: at `(a, c, t) = (3, 3, 1)`, `F(3, 1, 3, 1) = 1`
  whereas the displayed right-hand side evaluates to `-5`
  (`fCount_one_middle_nonneg_counterexample`). The repaired theorem `fCount_one_middle_nonneg`
  adds `1 ≤ t` and `c ≤ t + 1` (with `1 ≤ a + c` for natural-subtraction indexing).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2110_11549

/-! ### 1. Initial Values and Symmetries (`Lemma \ref{abba}`) -/

section IdentitiesAndUniform

/-- `F(a, 0, c, t) = \binom{a + c - 1}{c}` (`main.tex:760`, guarded by `1 ≤ a ∨ 0 < c` and
`0 ≤ c ≤ t`). -/
theorem fCount_zero_right {a : ℕ} {c : ℤ} {t : ℕ} (ha : 1 ≤ a ∨ 0 < c)
    (hc0 : 0 ≤ c) (hct : c ≤ t) :
    fCount a 0 c t = (a + c.toNat - 1).choose c.toNat := by
  rw [fCount_eq_card_natFilter]
  have hc_nn : 0 ≤ (0 : ℕ) * (t : ℤ) + c := by simpa using hc0
  simp only [hc_nn, ↓reduceIte]
  have htoNat : ((0 : ℕ) * (t : ℤ) + c).toNat = c.toNat := by congr 1; ring
  rw [htoNat]
  let s : ℕ := c.toNat
  have hst : s ≤ t := by omega
  have ha1 : 1 ≤ a ∨ 1 ≤ s := by
    rcases ha with h | h
    · exact Or.inl h
    · exact Or.inr (by dsimp only [s]; omega)
  have hfin : (Fintype.piFinset fun _ : Fin (a + 0) ↦ Finset.range (s + 1)).filter
      (fun x ↦ ∑ i, x i = s ∧ ∀ i, x i ≤ t) =
      (Fintype.piFinset fun _ : Fin (a + 0) ↦ Finset.range (s + 1)).filter
        fun x ↦ ∑ i, x i = s := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun i ↦ ?_⟩⟩
    exact (Nat.lt_succ_iff.mp (h1 i)).trans hst
  change ((Fintype.piFinset fun _ : Fin (a + 0) ↦ Finset.range (s + 1)).filter
    (fun x ↦ ∑ i, x i = s ∧ ∀ i, x i ≤ t)).card = (a + s - 1).choose s
  rw [hfin]
  by_cases ha0 : a = 0
  · subst ha0
    have hs1 : 1 ≤ s := ha1.resolve_left (by omega)
    have hemp : ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.range (s + 1)).filter
        fun x ↦ ∑ i, x i = s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _; simp; omega
    rw [Nat.zero_add, hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega)]
  · have hsub := card_sumFinset_filter_ge (a + 0) s t (by omega) ∅
    simp only [Finset.card_empty, Nat.zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      Finset.notMem_empty, false_implies, implies_true, Finset.filter_true] at hsub
    rw [hsub, Nat.add_zero]
    have hle : a - 1 ≤ s + a - 1 := by omega
    rw [← Nat.choose_symm hle]
    have hsub_eq : s + a - 1 - (a - 1) = s := by omega
    rw [hsub_eq, show s + a - 1 = a + s - 1 by omega]

/-- `F(a, b, c, 1) = paperChoose (a + b) (b + c)` (`main.tex:759`). -/
theorem fCount_t_one (a b : ℕ) (c : ℤ) :
    fCount a b c 1 = paperChoose (a + b : ℤ) (b + c) := by
  rw [fCount_def, paperChoose_def]
  by_cases hcond : 0 ≤ (b : ℤ) + c ∧ (b : ℤ) + c ≤ a + b
  · simp only [hcond, and_self, ↓reduceIte]
    let k : ℕ := ((b : ℤ) + c).toNat
    have hk_eq : (k : ℤ) = (b : ℤ) + c := Int.toNat_of_nonneg hcond.1
    have hkn : k ≤ a + b := by omega
    let S₁ := Finset.univ.filter fun x : Fin (a + b) → Fin 2 ↦
      ∑ i : Fin (a + b), (x i : ℤ) = (b : ℤ) * (1 : ℕ) + c
    let S₂ := (Finset.univ : Finset (Fin (a + b))).powersetCard k
    have heq : S₁ ≃ S₂ :=
      { toFun := fun x ↦
          ⟨Finset.univ.filter fun i ↦ x.1 i = 1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            by
              have hx := (Finset.mem_filter.mp x.2).2
              have hsum : ∑ i : Fin (a + b), (x.1 i : ℕ) = k := by
                refine Nat.cast_injective (R := ℤ) ?_
                rw [Nat.cast_sum]
                change ∑ i : Fin (a + b), (x.1 i : ℤ) = (k : ℤ)
                rw [hx, hk_eq]; push_cast; ring
              have hcnt : (Finset.univ.filter fun i : Fin (a + b) ↦ x.1 i = 1).card =
                  ∑ i : Fin (a + b), (x.1 i : ℕ) := by
                rw [Finset.card_filter]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rcases hxi : x.1 i with ⟨_ | _ | m, hi⟩
                · simp
                · simp
                · omega
              exact hcnt.trans hsum⟩⟩
        invFun := fun A ↦
          ⟨fun i ↦ if i ∈ A.1 then 1 else 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hA := (Finset.mem_powersetCard.mp A.2).2
            have hsum : ∑ i : Fin (a + b), ((if i ∈ A.1 then (1 : Fin 2) else 0 : Fin 2) : ℤ) =
                (A.1.card : ℤ) := by
              have h1 : ∑ i : Fin (a + b), ((if i ∈ A.1 then (1 : Fin 2) else 0 : Fin 2) : ℤ) =
                  ∑ i : Fin (a + b), if i ∈ A.1 then (1 : ℤ) else 0 :=
                Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
              rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [hsum, hA, hk_eq]; push_cast; ring⟩⟩
        left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hxi : x.1 i with ⟨_ | _ | m, hi⟩
          · ext; simp
          · ext; simp
          · omega
        right_inv := fun A ↦ Subtype.ext <| by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp_all }
    change S₁.card = ((a + b : ℤ).toNat).choose k
    rw [← Fintype.card_coe S₁, Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_fin, show ((a + b : ℤ).toNat) = a + b by omega]
  · simp only [hcond, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have h0 : (0 : ℤ) ≤ ∑ i : Fin (a + b), (x i : ℤ) :=
      Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _
    have h1 : ∑ i : Fin (a + b), (x i : ℤ) ≤ a + b := by
      have : ∑ i : Fin (a + b), (x i : ℤ) ≤ ∑ _i : Fin (a + b), (1 : ℤ) :=
        Finset.sum_le_sum fun i _ ↦ by have := (x i).isLt; omega
      simpa using this
    have hx' : ∑ i : Fin (a + b), (x i : ℤ) = (b : ℤ) + c := by
      simpa using hx
    exact hcond ⟨by omega, by omega⟩

/-- `F(a, 1, c, t) = paperChoose (t + a + c) a` for `c < 0` (`main.tex:765`). -/
theorem fCount_one_middle_neg (a : ℕ) {c : ℤ} (hc : c < 0) (t : ℕ) :
    fCount a 1 c t = paperChoose ((t : ℤ) + a + c) (a : ℤ) := by
  rw [fCount_eq_card_natFilter, paperChoose_def]
  by_cases hs : 0 ≤ (1 : ℕ) * (t : ℤ) + c
  · simp only [hs, ↓reduceIte]
    have htoNat : ((1 : ℕ) * (t : ℤ) + c).toNat = ((t : ℤ) + c).toNat := by congr 1; ring
    rw [htoNat]
    let s : ℕ := ((t : ℤ) + c).toNat
    have hst : s ≤ t := by omega
    have hfin : (Fintype.piFinset fun _ : Fin (a + 1) ↦ Finset.range (s + 1)).filter
        (fun x ↦ ∑ i, x i = s ∧ ∀ i, x i ≤ t) =
        (Fintype.piFinset fun _ : Fin (a + 1) ↦ Finset.range (s + 1)).filter
          fun x ↦ ∑ i, x i = s := by
      ext x
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun i ↦ ?_⟩⟩
      exact (Nat.lt_succ_iff.mp (h1 i)).trans hst
    change ((Fintype.piFinset fun _ : Fin (a + 1) ↦ Finset.range (s + 1)).filter
      (fun x ↦ ∑ i, x i = s ∧ ∀ i, x i ≤ t)).card = _
    rw [hfin]
    have hsub := card_sumFinset_filter_ge (a + 1) s t (by omega) ∅
    simp only [Finset.card_empty, Nat.zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      Finset.notMem_empty, false_implies, implies_true, Finset.filter_true] at hsub
    rw [hsub]
    have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg _
    have ha_le : (a : ℤ) ≤ (t : ℤ) + a + c := by omega
    simp only [ha0, ha_le, and_self, ↓reduceIte]
    have hnat : ((t : ℤ) + a + c).toNat = s + (a + 1) - 1 := by omega
    rw [hnat, show a + 1 - 1 = a by omega, Int.toNat_natCast]
  · have hnot : ¬ ((a : ℤ) ≤ (t : ℤ) + a + c) := by omega
    simp only [hs, ↓reduceIte, hnot, and_false]

private lemma sum_choose_hockey (c d a : ℕ) :
    ∑ k ∈ Finset.range (a + 1), (c + k).choose c * (d + a - k).choose d =
      (c + d + a + 1).choose a := by
  induction c generalizing a with
  | zero =>
      simp only [Nat.zero_add, Nat.choose_zero_right, one_mul]
      induction a with
      | zero => simp
      | succ a ih =>
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero]
          have hshift : ∑ x ∈ Finset.range (a + 1), (d + (a + 1) - (x + 1)).choose d =
              ∑ x ∈ Finset.range (a + 1), (d + a - x).choose d :=
            Finset.sum_congr rfl fun x _ ↦ by rw [show d + (a + 1) - (x + 1) = d + a - x by omega]
          rw [hshift, ih, show d + (a + 1) = d + a + 1 by omega]
          have hsym : (d + a + 1).choose d = (d + a + 1).choose (a + 1) := by
            rw [← Nat.choose_symm (by omega), show d + a + 1 - d = a + 1 by omega]
          rw [hsym, show d + a + 1 + 1 = (d + a + 1) + 1 by rfl,
            Nat.choose_succ_succ (d + a + 1) a, Nat.add_comm]
  | succ c ihc =>
      induction a with
      | zero => simp
      | succ a iha =>
          have hstep :
              ∑ k ∈ Finset.range (a + 2), (c + 1 + k).choose (c + 1) * (d + (a + 1) - k).choose d =
                ∑ k ∈ Finset.range (a + 2), (c + k).choose c * (d + (a + 1) - k).choose d +
                ∑ k ∈ Finset.range (a + 2), (c + k).choose (c + 1) *
                  (d + (a + 1) - k).choose d := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show c + 1 + k = (c + k) + 1 by omega, Nat.choose_succ_succ']
            ring
          have hshift :
              ∑ k ∈ Finset.range (a + 2), (c + k).choose (c + 1) * (d + (a + 1) - k).choose d =
                ∑ k ∈ Finset.range (a + 1), (c + 1 + k).choose (c + 1) * (d + a - k).choose d := by
            rw [Finset.sum_range_succ']
            simp only [Nat.choose_succ_self, zero_mul, add_zero]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show c + (k + 1) = c + 1 + k by omega,
              show d + (a + 1) - (k + 1) = d + a - k by omega]
          rw [hstep, ihc (a + 1), hshift, iha]
          set M : ℕ := c + d + a + 2
          rw [show c + d + (a + 1) + 1 = M by omega,
            show c + 1 + d + a + 1 = M by omega,
            show c + 1 + d + (a + 1) + 1 = M + 1 by omega,
            Nat.choose_succ_succ M a]
          ring

/-- Explicit formula `\eqref{fa1ct}` for `c ≥ 0` under the repaired range
`1 ≤ a + c ∧ 1 ≤ t ∧ c ≤ t + 1` (at `a = c = 0`, `(a + c - 1 : ℕ)` truncates to `0`). -/
theorem fCount_one_middle_nonneg {a c t : ℕ} (hac : 1 ≤ a + c) (ht : 1 ≤ t) (hct : c ≤ t + 1) :
    (fCount a 1 (c : ℤ) t : ℤ) =
      (∑ i ∈ Finset.Icc 1 (a + 1), (c + i - 1).choose c * (t + a - i).choose (t - 1) : ℕ) -
        ((a + 1 : ℤ) * ((a + c - 1).choose a : ℤ)) := by
  have hR : (fCount a 1 (c : ℤ) t : ℝ) = fFabct a 1 (c : ℤ) t :=
    (fFabct_eq_fCount (by omega) (c : ℤ) t).symm
  rw [fFabct_def] at hR
  have hsum :
      (∑ j ∈ Finset.range (a + 1 + 1), (-1 : ℝ) ^ j * ((a + 1).choose j : ℝ) *
        (paperChoose ((t + 1 : ℤ) * (((1 : ℕ) : ℤ) - j) + a + (c : ℤ) - 1)
          ((a + (1 : ℕ) : ℤ) - 1) : ℝ)) =
        (((t + a + c).choose a : ℕ) : ℝ) -
          ((a + 1 : ℝ) * (((a + c - 1).choose a : ℕ) : ℝ)) := by
    have hsplit : Finset.range (a + 1 + 1) = insert 0 (insert 1 (Finset.Ico 2 (a + 2))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit]
    have h0_mem : (0 : ℕ) ∉ insert 1 (Finset.Ico 2 (a + 2)) := by simp
    have h1_mem : (1 : ℕ) ∉ Finset.Ico 2 (a + 2) := by simp
    rw [Finset.sum_insert h0_mem, Finset.sum_insert h1_mem]
    have hrest : ∑ j ∈ Finset.Ico 2 (a + 2), (-1 : ℝ) ^ j * ((a + 1).choose j : ℝ) *
        (paperChoose ((t + 1 : ℤ) * (((1 : ℕ) : ℤ) - j) + a + (c : ℤ) - 1)
          ((a + (1 : ℕ) : ℤ) - 1) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hlt : (t + 1 : ℤ) * (((1 : ℕ) : ℤ) - j) + a + (c : ℤ) - 1 <
          ((a + (1 : ℕ) : ℤ) - 1) := by
        have hmul : (t + 1 : ℤ) * (((1 : ℕ) : ℤ) - j) ≤ (t + 1 : ℤ) * (-1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by positivity)
        omega
      rw [paperChoose_eq_zero_of_lt hlt]
      simp
    rw [hrest, add_zero]
    have hterm0 : paperChoose ((t + 1 : ℤ) * (1 - 0) + a + (c : ℤ) - 1) ((a : ℤ) + 1 - 1) =
        (t + a + c).choose a := by
      have harg : (t + 1 : ℤ) * (1 - 0) + a + (c : ℤ) - 1 = ((t + a + c : ℕ) : ℤ) := by
        push_cast; ring
      rw [harg, show (a : ℤ) + 1 - 1 = (a : ℤ) by omega, paperChoose_nat]
    have hterm1 : paperChoose ((t + 1 : ℤ) * (1 - 1) + a + (c : ℤ) - 1) ((a : ℤ) + 1 - 1) =
        (a + c - 1).choose a := by
      have harg : (t + 1 : ℤ) * (1 - 1) + a + (c : ℤ) - 1 = ((a + c - 1 : ℕ) : ℤ) := by
        omega
      rw [harg, show (a : ℤ) + 1 - 1 = (a : ℤ) by omega, paperChoose_nat]
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, pow_one,
      Nat.choose_one_right, Nat.cast_zero, Nat.cast_add]
    rw [hterm0, hterm1]
    ring
  rw [hsum] at hR
  have hZ : (fCount a 1 (c : ℤ) t : ℤ) =
      ((t + a + c).choose a : ℤ) - (a + 1 : ℤ) * ((a + c - 1).choose a : ℤ) := by
    exact_mod_cast hR
  have hvd : ∑ i ∈ Finset.Icc 1 (a + 1), (c + i - 1).choose c * (t + a - i).choose (t - 1) =
      (t + a + c).choose a := by
    have hreidx :
        ∑ i ∈ Finset.Icc 1 (a + 1), (c + i - 1).choose c * (t + a - i).choose (t - 1) =
          ∑ k ∈ Finset.range (a + 1), (c + k).choose c * (t - 1 + a - k).choose (t - 1) := by
      refine Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
        (fun x hx y hy h ↦ by rw [Finset.mem_Icc] at hx hy; omega)
        (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
          by omega⟩)
        (fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          rw [show c + i - 1 = c + (i - 1) by omega,
            show t + a - i = t - 1 + a - (i - 1) by omega])
    rw [hreidx, sum_choose_hockey c (t - 1) a, show c + (t - 1) + a + 1 = t + a + c by omega]
  rw [hZ, hvd]

/-- Counterexample to unguarded `\eqref{fa1ct}` (`main.tex:761-764`) when `c ≥ t + 2`: at
`(a, c, t) = (3, 3, 1)`, `F(3, 1, 3, 1) = 1` whereas the displayed right-hand side evaluates to
`35 - 40 = -5`. -/
theorem fCount_one_middle_nonneg_counterexample :
    (fCount 3 1 3 1 : ℤ) = 1 ∧
      ((∑ i ∈ Finset.Icc 1 (3 + 1), (3 + i - 1).choose 3 * (1 + 3 - i).choose (1 - 1) : ℕ) -
        ((3 + 1 : ℤ) * ((3 + 3 - 1).choose 3 : ℤ))) = -5 ∧
      (fCount 3 1 3 1 : ℤ) ≠
        (∑ i ∈ Finset.Icc 1 (3 + 1), (3 + i - 1).choose 3 * (1 + 3 - i).choose (1 - 1) : ℕ) -
          ((3 + 1 : ℤ) * ((3 + 3 - 1).choose 3 : ℤ)) := by
  have hf : fCount 3 1 3 1 = 1 := by
    rw [fCount_t_one, paperChoose_def]
    decide
  refine ⟨by rw [hf]; rfl, by decide, ?_⟩
  rw [hf]
  decide

/-- `F(a, 1, 0, t) = \binom{a + t}{a}` (`main.tex:759`). -/
theorem fCount_one_middle (a t : ℕ) :
    fCount a 1 0 t = (a + t).choose a := by
  cases a with
  | zero =>
      rw [fCount_def]
      have h1 : Finset.univ.filter (fun x : Fin (0 + 1) → Fin (t + 1) ↦
          ∑ i, (x i : ℤ) = (1 : ℕ) * (t : ℤ) + 0) =
          {fun _ : Fin (0 + 1) ↦ ⟨t, Nat.lt_succ_self t⟩} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hx
          rw [Fin.sum_univ_one] at hx
          funext i
          fin_cases i
          exact Fin.ext (by simpa using hx)
        · rintro rfl
          rw [Fin.sum_univ_one]
          simp
      rw [h1, Finset.card_singleton, Nat.choose_zero_right]
  | succ a =>
      by_cases ht : t = 0
      · subst ht
        rw [fCount_def]
        have h1 : Finset.univ.filter (fun x : Fin (a + 1 + 1) → Fin 1 ↦
            ∑ i, (x i : ℤ) = (1 : ℕ) * (0 : ℕ) + 0) = Finset.univ := by
          ext x; simp
        rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        simp
      · have h1 := fCount_one_middle_nonneg (a := a + 1) (c := 0) (t := t)
          (by omega) (by omega) (by omega)
        have ha0 : (a + 1 + 0 - 1).choose (a + 1) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        rw [ha0] at h1
        simp only [Nat.cast_zero] at h1
        have hv : ∑ i ∈ Finset.Icc 1 (a + 1 + 1),
            (0 + i - 1).choose 0 * (t + (a + 1) - i).choose (t - 1) =
            (t + (a + 1)).choose (a + 1) := by
          have hreidx :
              ∑ i ∈ Finset.Icc 1 (a + 1 + 1),
                  (0 + i - 1).choose 0 * (t + (a + 1) - i).choose (t - 1) =
                ∑ k ∈ Finset.range (a + 1 + 1),
                  (0 + k).choose 0 * (t - 1 + (a + 1) - k).choose (t - 1) := by
            refine Finset.sum_bij (fun i _ ↦ i - 1)
              (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
              (fun x hx y hy h ↦ by rw [Finset.mem_Icc] at hx hy; omega)
              (fun k hk ↦ ⟨k + 1,
                Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
                by omega⟩)
              (fun i hi ↦ by
                rw [Finset.mem_Icc] at hi
                rw [show 0 + i - 1 = 0 + (i - 1) by omega,
                  show t + (a + 1) - i = t - 1 + (a + 1) - (i - 1) by omega])
          rw [hreidx, sum_choose_hockey 0 (t - 1) (a + 1),
            show 0 + (t - 1) + (a + 1) + 1 = t + (a + 1) by omega]
        rw [hv] at h1
        have hZ : (fCount (a + 1) 1 0 t : ℤ) = ((t + (a + 1)).choose (a + 1) : ℤ) := by
          simpa using h1
        exact (Nat.cast_injective hZ).trans (by rw [Nat.add_comm])

/-- Symmetry identity `\eqref{dh}` (`Lemma \ref{abba}`, `main.tex:792`):
`F(a, b, c, t) = F(b, a, -c, t)` via `y_i = t - x_i`. -/
theorem fCount_swap (a b : ℕ) (c : ℤ) (t : ℕ) :
    fCount a b c t = fCount b a (-c) t := by
  rw [fCount_def, fCount_def]
  let S₁ := Finset.univ.filter fun x : Fin (a + b) → Fin (t + 1) ↦
    ∑ i, (x i : ℤ) = (b : ℤ) * t + c
  let S₂ := Finset.univ.filter fun y : Fin (b + a) → Fin (t + 1) ↦
    ∑ i, (y i : ℤ) = (a : ℤ) * t + (-c)
  let eFin : Fin (a + b) ≃ Fin (b + a) := (Fin.castOrderIso (Nat.add_comm a b)).toEquiv
  have heq : S₁ ≃ S₂ :=
    { toFun := fun x ↦
        ⟨fun i ↦ ⟨t - (x.1 (eFin.symm i) : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by
            have hx := (Finset.mem_filter.mp x.2).2
            have hsum : ∑ i : Fin (b + a), ((t - (x.1 (eFin.symm i) : ℕ) : ℕ) : ℤ) =
                ∑ j : Fin (a + b), ((t : ℤ) - (x.1 j : ℤ)) := by
              rw [← eFin.symm.sum_comp]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hj : (x.1 (eFin.symm j) : ℕ) ≤ t := Nat.lt_succ_iff.mp (x.1 _).isLt
              rw [Nat.cast_sub hj]
            rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hx]
            push_cast; ring⟩⟩
      invFun := fun y ↦
        ⟨fun j ↦ ⟨t - (y.1 (eFin j) : ℕ), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hy := (Finset.mem_filter.mp y.2).2
          have hsum : ∑ j : Fin (a + b), ((t - (y.1 (eFin j) : ℕ) : ℕ) : ℤ) =
              ∑ i : Fin (b + a), ((t : ℤ) - (y.1 i : ℤ)) := by
            rw [← eFin.sum_comp]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi : (y.1 (eFin i) : ℕ) ≤ t := Nat.lt_succ_iff.mp (y.1 _).isLt
            rw [Nat.cast_sub hi]
          rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hy]
          push_cast; ring⟩⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun j ↦ Fin.ext (by
        simp only [Equiv.symm_apply_apply]
        have hj : (x.1 j : ℕ) ≤ t := Nat.lt_succ_iff.mp (x.1 j).isLt
        omega)
      right_inv := fun y ↦ Subtype.ext <| funext fun i ↦ Fin.ext (by
        simp only [Equiv.apply_symm_apply]
        have hi : (y.1 i : ℕ) ≤ t := Nat.lt_succ_iff.mp (y.1 i).isLt
        omega) }
  rw [← Fintype.card_coe S₁, Fintype.card_congr heq, Fintype.card_coe]

theorem fFabct_swap {a b : ℕ} (hab : 1 ≤ a + b) (c : ℤ) (t : ℕ) :
    fFabct a b c t = fFabct b a (-c) t := by
  rw [fFabct_eq_fCount hab, fFabct_eq_fCount (by omega), fCount_swap]

theorem fPoly_swap (a b : ℕ) (c : ℤ) :
    fPoly a b c = fPoly b a (-c) := by
  let N : ℕ := c.natAbs + a + b
  refine Polynomial.eq_of_infinite_eval_eq (fPoly a b c) (fPoly b a (-c)) <|
    (Set.infinite_range_of_injective
      (fun k₁ k₂ (h : ((k₁ + N : ℕ) : ℝ) = ((k₂ + N : ℕ) : ℝ)) ↦ by
        have := Nat.cast_injective h; omega)).mono ?_
  rintro _ ⟨k, rfl⟩
  simp only [Set.mem_ofPred_eq]
  have h1 : -(a : ℤ) - c ≤ (k + N : ℕ) := by omega
  have h2 : c - (b : ℤ) ≤ (k + N : ℕ) := by omega
  have h3 : -(b : ℤ) - (-c) ≤ (k + N : ℕ) := by omega
  have h4 : -c - (a : ℤ) ≤ (k + N : ℕ) := by omega
  rw [fPoly_eval_eq_fCount a b h1 h2, fPoly_eval_eq_fCount b a h3 h4, fCount_swap]

/-- Shift identity `\eqref{shiftab}` (`Lemma \ref{abba}`, `main.tex:793`):
`F(a, b + 1, c, t) = F(a + 1, b, c + t, t)`. -/
theorem fCount_shift (a b : ℕ) (c : ℤ) (t : ℕ) :
    fCount a (b + 1) c t = fCount (a + 1) b (c + t) t := by
  rw [fCount_def, fCount_def]
  let eFin : Fin (a + (b + 1)) ≃ Fin ((a + 1) + b) :=
    (Fin.castOrderIso (by omega)).toEquiv
  let S₁ := Finset.univ.filter fun x : Fin (a + (b + 1)) → Fin (t + 1) ↦
    ∑ i, (x i : ℤ) = (b + 1 : ℕ) * (t : ℤ) + c
  let S₂ := Finset.univ.filter fun x : Fin ((a + 1) + b) → Fin (t + 1) ↦
    ∑ i, (x i : ℤ) = (b : ℤ) * t + (c + t)
  have heq : S₁ ≃ S₂ :=
    { toFun := fun x ↦
        ⟨x.1 ∘ eFin.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hx := (Finset.mem_filter.mp x.2).2
          have hsum := eFin.symm.sum_comp (fun j : Fin (a + (b + 1)) ↦ (x.1 j : ℤ))
          change ∑ i : Fin ((a + 1) + b), (x.1 (eFin.symm i) : ℤ) = (b : ℤ) * t + (c + t)
          rw [hsum, hx]
          push_cast; ring⟩⟩
      invFun := fun y ↦
        ⟨y.1 ∘ eFin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hy := (Finset.mem_filter.mp y.2).2
          have hsum := eFin.sum_comp (fun i : Fin ((a + 1) + b) ↦ (y.1 i : ℤ))
          change ∑ j : Fin (a + (b + 1)), (y.1 (eFin j) : ℤ) = (b + 1 : ℕ) * (t : ℤ) + c
          rw [hsum, hy]
          push_cast; ring⟩⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun j ↦ by simp
      right_inv := fun y ↦ Subtype.ext <| funext fun i ↦ by simp }
  rw [← Fintype.card_coe S₁, Fintype.card_congr heq, Fintype.card_coe]

theorem fFabct_shift (a b : ℕ) (c : ℤ) (t : ℕ) :
    fFabct a (b + 1) c t = fFabct (a + 1) b (c + t) t := by
  rw [fFabct_eq_fCount (by omega), fFabct_eq_fCount (by omega), fCount_shift]

/-- Summation identity `\eqref{sfba}` (`Lemma \ref{abba}`, `main.tex:794`):
`F(a + 1, b, 0, t) = ∑_{i=0}^t F(a, b, -i, t)`. -/
theorem fCount_sum_zero_left (a b t : ℕ) :
    fCount (a + 1) b 0 t = ∑ i ∈ Finset.range (t + 1), fCount a b (-(i : ℤ)) t := by
  rw [fCount_def]
  set S := Finset.univ.filter fun x : Fin (a + 1 + b) → Fin (t + 1) ↦
    ∑ k, (x k : ℤ) = (b : ℤ) * t + 0
  let eFin : Fin (a + b) ↪ Fin (a + 1 + b) := Fin.castLEEmb (by omega)
  let eLast : Fin (a + 1 + b) := ⟨a + b, by omega⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.range (t + 1))
    (f := fun x ↦ (x eLast : ℕ)) (fun x _ ↦ Finset.mem_range.mpr (x eLast).isLt)
  rw [hfib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  let Si := S.filter fun x ↦ (x eLast : ℕ) = i
  let Ti := Finset.univ.filter fun y : Fin (a + b) → Fin (t + 1) ↦
    ∑ k, (y k : ℤ) = (b : ℤ) * t + (-(i : ℤ))
  have hsum_split : ∀ x : Fin (a + 1 + b) → Fin (t + 1),
      ∑ k : Fin (a + 1 + b), (x k : ℤ) =
        (∑ j : Fin (a + b), (x (eFin j) : ℤ)) + (x eLast : ℤ) := fun x ↦ by
    let eCast : Fin ((a + b) + 1) ≃ Fin (a + 1 + b) := (Fin.castOrderIso (by omega)).toEquiv
    rw [← eCast.sum_comp, Fin.sum_univ_castSucc]
    congr 1
  have heq : Si ≃ Ti :=
    { toFun := fun x ↦
        ⟨fun j ↦ x.1 (eFin j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hxS := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2
          have hxi := (Finset.mem_filter.mp x.2).2
          have hsp := hsum_split x.1
          rw [hxS, hxi] at hsp
          linarith⟩⟩
      invFun := fun y ↦
        ⟨fun k ↦ if hk : k.1 < a + b then y.1 ⟨k.1, hk⟩ else ⟨i, Nat.lt_succ_of_le hit⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hy := (Finset.mem_filter.mp y.2).2
            rw [hsum_split]
            have h1 : ∑ j : Fin (a + b),
                ((if hk : (eFin j).1 < a + b then y.1 ⟨(eFin j).1, hk⟩
                  else ⟨i, Nat.lt_succ_of_le hit⟩ : Fin (t + 1)) : ℤ) =
                ∑ j, (y.1 j : ℤ) :=
              Finset.sum_congr rfl fun j _ ↦ by
                simp [eFin]
            have h2 :
                ((if hk : eLast.1 < a + b then y.1 ⟨eLast.1, hk⟩
                  else ⟨i, Nat.lt_succ_of_le hit⟩ : Fin (t + 1)) : ℤ) = (i : ℤ) := by
              have hnl : ¬ (eLast.1 < a + b) := by simp [eLast]
              simp [hnl]
            rw [h1, h2, hy]; ring⟩, by
            dsimp only
            have hnl : ¬ (eLast.1 < a + b) := by simp [eLast]
            simp [hnl]⟩⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun k ↦ Fin.ext (by
        have hxi := (Finset.mem_filter.mp x.2).2
        dsimp only
        by_cases hk : k.1 < a + b
        · simp [hk, eFin]
        · have hlast_eq : eLast.1 = a + b := rfl
          have hk_eq : k = eLast := Fin.ext (by omega)
          subst hk_eq
          simp [hk, hxi])
      right_inv := fun y ↦ Subtype.ext <| funext fun j ↦ Fin.ext (by
        simp [eFin]) }
  rw [fCount_def]
  change Si.card = Ti.card
  rw [← Fintype.card_coe Si, Fintype.card_congr heq, Fintype.card_coe]

theorem fFabct_sum_zero_left {a b : ℕ} (hab : 1 ≤ a + b) (t : ℕ) :
    fFabct (a + 1) b 0 t = ∑ i ∈ Finset.range (t + 1), fFabct a b (-(i : ℤ)) t := by
  rw [fFabct_eq_fCount (by omega), fCount_sum_zero_left, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (fFabct_eq_fCount hab (-(i : ℤ)) t).symm

/-! ### 2. Uniform Matroid Bridge (`Corollary \ref{coro1}`) and `Conjecture \ref{cf}` Reduction -/

/-- The upper threshold set `{n - k, ..., n - 1} : Finset (Fin n)` giving the uniform matroid
$U_{k,n}$ as a lower Schubert matroid. -/
def unifSet (k n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ n - k ≤ i.1

theorem unifSet_def (k n : ℕ) :
    unifSet k n = Finset.univ.filter fun i : Fin n ↦ n - k ≤ i.1 := by
  simp only [unifSet]

theorem unifSet_card {k n : ℕ} (hk : k ≤ n) : (unifSet k n).card = k := by
  let e : {i : Fin n // i ∈ unifSet k n} ≃ Fin k :=
    { toFun := fun i ↦ ⟨i.1.1 - (n - k), by
        have := (Finset.mem_filter.mp i.2).2; have := i.1.isLt; omega⟩
      invFun := fun j ↦ ⟨⟨n - k + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp⟩⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by
        have := (Finset.mem_filter.mp i.2).2; simp; omega))
      right_inv := fun j ↦ Fin.ext (by simp) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]

/-- `schubertMatroid (unifSet k n) = Matroid.unif k n` for `k ≤ n`. -/
theorem schubertMatroid_unifSet {k n : ℕ} (hk : k ≤ n) :
    schubertMatroid (unifSet k n) = Matroid.unif k n := by
  refine Matroid.ext_isBase (by simp) fun B _ ↦ ?_
  rw [Matroid.unif_isBase_iff hk]
  by_cases hfin : B.Finite
  · obtain ⟨Bf, rfl⟩ := hfin.exists_finset_coe
    rw [schubertMatroid_isBase_iff, Set.encard_coe_eq_coe_finsetCard]
    constructor
    · intro hG
      exact_mod_cast hG.card_eq.trans (unifSet_card hk)
    · intro hcard
      have hcard' : Bf.card = k := by exact_mod_cast hcard
      rw [Finset.galeLe_iff_card_filter_le]
      refine ⟨hcard'.trans (unifSet_card hk).symm, fun x ↦ ?_⟩
      by_cases hnx : n - k ≤ x.1
      · have hsub1 : (unifSet k n).filter (· ≤ x) =
            (Finset.Icc ⟨n - k, by omega⟩ x) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, unifSet_def,
            Finset.mem_Icc, Fin.le_iff_val_le_val]
        have hcard_Icc : ((unifSet k n).filter (· ≤ x)).card = x.1 + 1 - (n - k) := by
          rw [hsub1, Fin.card_Icc]
        have hcompl : (Bf.filter (fun y ↦ x < y)).card ≤ n - 1 - x.1 := by
          calc
            (Bf.filter (fun y ↦ x < y)).card ≤ (Finset.Ioi x).card :=
              Finset.card_le_card fun y hy ↦ Finset.mem_Ioi.mpr (Finset.mem_filter.mp hy).2
            _ = n - 1 - x.1 := by rw [Fin.card_Ioi]
        have hpart : (Bf.filter (· ≤ x)).card + (Bf.filter (fun y ↦ x < y)).card = Bf.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
            not_lt_of_ge h1 h2)]
          congr 1
          ext y; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun h ↦ h.elim And.left And.left, fun hy ↦ by
            rcases le_or_gt y x with h | h <;> [exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, h⟩]⟩
        omega
      · have hempty : (unifSet k n).filter (· ≤ x) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          rw [Finset.mem_filter, unifSet_def, Finset.mem_filter] at hi
          have := Fin.le_iff_val_le_val.mp hi.2
          omega
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
  · refine ⟨fun h ↦ absurd h.finite hfin, fun h ↦ absurd (Set.finite_of_encard_eq_coe h) hfin⟩

/-- Lattice-point identity `fCount (n - k) k 0 t = (Matroid.unif k n).ehrhartCount t`
(`1 ≤ k < n`). -/
theorem ehrhartCount_unif_eq_fCount {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (t : ℕ) :
    ((Matroid.unif k n).ehrhartCount t : ℝ) = (fCount (n - k) k 0 t : ℝ) := by
  rw [Matroid.ehrhartCount_unif_eq_katzman hk hkn t, Matroid.unifKatzmanPoly_eval hk hkn t,
    ← fFabct_eq_fCount (by omega), fFabct_def, show (n - k) + k = n by omega]
  have hk_le : k ≤ n + 1 := by omega
  rw [Finset.sum_subset (Finset.range_mono hk_le) (fun i hi1 hi2 ↦ ?_)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hik : i < k
    · congr 1
      by_cases hle : i ≤ (k - i) * t
      · have harg : (t + 1 : ℤ) * ((k : ℤ) - i) + (n - k : ℕ) + 0 - 1 =
            (((k - i) * t - i + n - 1 : ℕ) : ℤ) := by
          have hk_sub : (k : ℤ) - i = ((k - i : ℕ) : ℤ) := by omega
          have hnk_sub : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
          have hmul : (t + 1 : ℤ) * ((k - i : ℕ) : ℤ) =
              (((t + 1) * (k - i) : ℕ) : ℤ) := by push_cast; ring
          have hmul2 : (t + 1) * (k - i) = (k - i) * t + (k - i) := by ring
          rw [hk_sub, hmul, hnk_sub]
          omega
        have hn1 : ((n - k : ℕ) : ℤ) + (k : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hle hn), harg, hn1, paperChoose_nat]
      · have hlt : (t + 1 : ℤ) * ((k : ℤ) - i) + (n - k : ℕ) + 0 - 1 <
            ((n - k : ℕ) : ℤ) + (k : ℤ) - 1 := by
          have hk_sub : (k : ℤ) - i = ((k - i : ℕ) : ℤ) := by omega
          have hlt_nat : (k - i) * t < i := Nat.lt_of_not_ge hle
          have hmul : (t + 1 : ℤ) * ((k - i : ℕ) : ℤ) =
              (((t + 1) * (k - i) : ℕ) : ℤ) := by push_cast; ring
          have hmul2 : (t + 1) * (k - i) = (k - i) * t + (k - i) := by ring
          rw [hk_sub, hmul]
          omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle), paperChoose_eq_zero_of_lt hlt,
          Nat.cast_zero]
    · simp only [Finset.mem_range] at hi
      have hki : k ≤ i := Nat.le_of_not_lt hik
      have hle_not : ¬ (i ≤ (k - i) * t) := by
        have : k - i = 0 := by omega
        simp [this]; omega
      have hlt : (t + 1 : ℤ) * ((k : ℤ) - i) + (n - k : ℕ) + 0 - 1 <
          ((n - k : ℕ) : ℤ) + (k : ℤ) - 1 := by
        have : (t + 1 : ℤ) * ((k : ℤ) - i) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle_not), paperChoose_eq_zero_of_lt hlt,
        Nat.cast_zero]
  · simp only [Finset.mem_range] at hi1 hi2
    have hki : k ≤ i := Nat.le_of_not_lt hi2
    have hle_not : ¬ (i ≤ (k - i) * t) := by
      have : k - i = 0 := by omega
      simp [this]; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle_not), mul_zero]

/-- Exact polynomial identity `fPoly a b 0 = Matroid.unifEhrhartPoly b (a + b)` for `a, b ≥ 1`. -/
theorem fPoly_zero_eq_unifEhrhartPoly {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    fPoly a b 0 = Matroid.unifEhrhartPoly b (a + b) := by
  have hlt : b < a + b := by omega
  have h1 : (Matroid.unif b (a + b)).IsEhrhartPoly (fPoly a b 0) := fun t ↦ by
    rw [fPoly_eval_eq_fCount a b (by omega) (by omega),
      show a = (a + b) - b by omega, ← ehrhartCount_unif_eq_fCount hb hlt t,
      show (a + b - b) + b = a + b by omega]
  exact h1.unique (Matroid.isEhrhartPoly_unif b (a + b))

/-- **Corollary 1.3** (`Corollary \ref{coro1}`, `main.tex:186-191`, Katzman's uniform Ehrhart
formula): for `1 ≤ k < n`, `i(U_{k,n}, t) = F(n - k, k, 0, t)`. -/
theorem katzman_uniform_ehrhart {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (t : ℕ) :
    ((Matroid.unif k n).ehrhartCount t : ℝ) = fFabct (n - k) k 0 t ∧
      ((Matroid.unif k n).ehrhartCount t : ℝ) =
        ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i * (n.choose i : ℝ) *
          if i ≤ (k - i) * t then ((((k - i) * t - i + n - 1).choose (n - 1) : ℕ) : ℝ)
          else 0 := by
  refine ⟨?_, ?_⟩
  · rw [ehrhartCount_unif_eq_fCount hk hkn t, ← fFabct_eq_fCount (by omega)]
  · rw [Matroid.ehrhartCount_unif_eq_katzman hk hkn t, Matroid.unifKatzmanPoly_eval hk hkn t]

/-- `fPoly a b 0` has nonnegative coefficients for all `a, b ≥ 1` (`main.tex:194`). -/
theorem isPolyCoeffNonneg_fPoly_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsPolyCoeffNonneg (fPoly a b 0) := by
  rw [fPoly_zero_eq_unifEhrhartPoly ha hb, isPolyCoeffNonneg_iff]
  intro m
  by_cases hm : m < a + b
  · exact (Matroid.coeff_unifEhrhartPoly_pos hb (by omega) hm).le
  · obtain ⟨p, hp, hdeg, _⟩ := Matroid.isEhrhartPositive_unif b (a + b)
    have hpeq : Matroid.unifEhrhartPoly b (a + b) = p :=
      (Matroid.isEhrhartPoly_unif b (a + b)).unique hp
    have hdim : (Matroid.unif b (a + b)).basePolytopeDim ≤ a + b - 1 := by
      rw [← schubertMatroid_unifSet (k := b) (n := a + b) (by omega), schubertMatroid_def,
        basePolytopeDim_lowerSchubertMatroid_of_zero_notMem_of_last_mem (by omega)
          (by simp [unifSet_def]; omega) (by simp [unifSet_def]; omega)]
    rw [hpeq, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Reduction of `Conjecture \ref{cf}` (`main.tex:201`): since `fPoly a b 0` already has
nonnegative coefficients and `|c| > 1` fails at `a = b = 1`, `ConjectureCF` is equivalent to
coefficient nonnegativity at `c = 1` and `c = -1` (and by `fPoly_swap`, to `c = 1` alone). -/
theorem conjectureCF_iff_pm_one :
    ConjectureCF ↔
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
        IsPolyCoeffNonneg (fPoly a b 1) ∧ IsPolyCoeffNonneg (fPoly a b (-1)) := by
  rw [conjectureCF_def]
  constructor
  · intro h a b ha hb
    exact ⟨(h 1).mpr (Or.inr (Or.inl rfl)) a b ha hb,
      (h (-1)).mpr (Or.inr (Or.inr rfl)) a b ha hb⟩
  · intro h c
    constructor
    · intro hall
      exact (isPolyCoeffNonneg_fPoly_one_one_iff c).mp (hall 1 1 le_rfl le_rfl)
    · rintro (rfl | rfl | rfl) a b ha hb
      · exact isPolyCoeffNonneg_fPoly_zero ha hb
      · exact (h a b ha hb).1
      · exact (h a b ha hb).2

end IdentitiesAndUniform

end Papers.arxiv_2110_11549
