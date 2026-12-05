module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan,
   Bin-Shun Sun, Yuan-Ting Huang, "On the Refinement of Certain Statistics on Alternating
   Words", arXiv:2106.06864v1, https://arxiv.org/abs/2106.06864. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2106_06864.AlternatingPaths
import Mathlib.Tactic

/-!
# Matrix Entries and Diagonal Sequences for Three Glass Plates

This module formalizes the three-plate path-multiplicity matrices `M_n` (`n ≥ 0`), the tick
recursion between `M_n` and `M_{n-1}`, and the `2n + 3` nonzero diagonal sequences
`S^n_1, ..., S^n_{2n+3}` parallel to the main diagonal from Section 4 of Chia-An Hsu,
Hsu-Lin Chien, Han-Chun Chan, Bin-Shun Sun, and Yuan-Ting Huang, *"On the Refinement of Certain
Statistics on Alternating Words"* (`arXiv:2106.06864v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_06864.mEntry`: the matrix entry `m^n_{i,j} = N(n, i, j)` for `n, i, j ∈ ℤ`.
* `Papers.arxiv_2106_06864.mEntry_zero`,
  `Papers.arxiv_2106_06864.mEntry_tick_recursion`,
  `Papers.arxiv_2106_06864.mEntry_tick_recursion_finset`: explicit entries of `M_0` and the tick
  recursion expressing `m^n_{i,j}` in terms of `M_{n-1}`.
* `Papers.arxiv_2106_06864.rawDiag`, `Papers.arxiv_2106_06864.nonzeroDiags`,
  `Papers.arxiv_2106_06864.sortedDiags`, `Papers.arxiv_2106_06864.diagSeq`: geometric
  construction of the `i`-th (`1`-indexed) nonzero diagonal sequence `S^n_i` of `M_n` starting
  from its first nonzero entry.
* `Papers.arxiv_2106_06864.nonzeroDiags_eq_Icc`,
  `Papers.arxiv_2106_06864.length_sortedDiags`,
  `Papers.arxiv_2106_06864.diagSeq_one_pos`,
  `Papers.arxiv_2106_06864.diagSeq_even_apply`,
  `Papers.arxiv_2106_06864.diagSeq_odd_apply`: characterization of the `2n + 3` nonzero diagonal
  offsets and coordinate formulas for `S^n_i`.

## Source correspondence

* Section 4, Definition 4.1: `mEntry`.
* Section 4, Remark 4.2 & Definition 4.3: `rawDiag`, `nonzeroDiags`, `finite_nonzeroDiags`,
  `sortedDiags`, `diagSeq`.
* Section 4, Lemma 4.5 (Tick Lemma): `finite_mEntry_tick_support`, `mEntry_tick_recursion`,
  `mEntry_tick_recursion_finset`.
* Section 4, Theorem 4.6 (diagonal characterization): `nonzeroDiags_eq_Icc`, `length_sortedDiags`,
  `diagSeq_one_pos`, `diagSeq_even_apply`, `diagSeq_odd_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_06864

/-! ### Matrix Entries `m^n_{i,j}` and the Tick Lemma -/

/-- The `(i, j)` entry `m^n_{i,j} = N(n, i, j)` of the matrix `M_n`, counting reflection paths
within `3` glass plates starting at the first plate with reflection multiplicities `(n, i, j)`. -/
noncomputable def mEntry (n i j : ℤ) : ℕ :=
  pathCount (![n, i, j] : Fin 3 → ℤ)

lemma mEntry_def (n i j : ℤ) : mEntry n i j = pathCount (![n, i, j] : Fin 3 → ℤ) := by rfl

lemma mEntry_eq_zero_of_neg_left {n : ℤ} (hn : n < 0) (i j : ℤ) : mEntry n i j = 0 :=
  pathCount_eq_zero_of_neg ⟨0, by simpa using hn⟩

lemma mEntry_eq_zero_of_neg_mid (n : ℤ) {i : ℤ} (hi : i < 0) (j : ℤ) : mEntry n i j = 0 :=
  pathCount_eq_zero_of_neg ⟨1, by simpa using hi⟩

lemma mEntry_eq_zero_of_neg_right (n i : ℤ) {j : ℤ} (hj : j < 0) : mEntry n i j = 0 :=
  pathCount_eq_zero_of_neg ⟨2, by simpa using hj⟩

@[simp, grind =]
lemma mEntry_zero_zero_zero : mEntry 0 0 0 = 1 := by
  rw [mEntry_def]
  have hv : (![(0 : ℤ), 0, 0] : Fin 3 → ℤ) = 0 := by
    ext k; fin_cases k <;> rfl
  rw [hv, pathCount_zero]

private lemma vec3_eq_zero_iff (a b c : ℤ) :
    (![a, b, c] : Fin 3 → ℤ) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    have h2 := congr_fun h 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
      at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext k; fin_cases k <;> rfl

private lemma mEntry_step (n i j : ℤ) :
    mEntry n i j =
      (if n = 0 ∧ i = 0 ∧ j = 0 then 1 else 0) +
      (if n = 0 ∧ i = 1 ∧ j = 0 then 1 else 0) +
      mEntry (n - 1) (i - 1) j +
      mEntry (j - 1) i n := by
  rw [mEntry_def, pathCount_eq_pathCountFrom_zero (by decide), pathCountFrom_eq_split]
  have hfilt0 : Finset.univ.filter (fun a : Fin 3 ↦ ⟨0, by decide⟩ < a) = {1, 2} := by decide
  rw [hfilt0, Finset.sum_pair (by decide)]
  have hrev1 : Fin.rev (1 : Fin 3) = 1 := by decide
  have hrev2 : Fin.rev (2 : Fin 3) = ⟨0, by decide⟩ := by decide
  have hs1 : (Pi.single (1 : Fin 3) (1 : ℤ)) = ![0, 1, 0] := by
    ext k; fin_cases k <;> decide
  have hs2 : (Pi.single (2 : Fin 3) (1 : ℤ)) = ![0, 0, 1] := by
    ext k; fin_cases k <;> decide
  have hv1 : revVec ((![n, i, j] : Fin 3 → ℤ) - Pi.single (1 : Fin 3) 1) = ![j, i - 1, n] := by
    rw [hs1]; ext k; fin_cases k <;> simp [revVec_apply]
  have hv2 : revVec ((![n, i, j] : Fin 3 → ℤ) - Pi.single (2 : Fin 3) 1) = ![j - 1, i, n] := by
    rw [hs2]; ext k; fin_cases k <;> simp [revVec_apply]
  rw [hrev1, hrev2, hv1, hv2, pathCountFrom_eq_split (1 : Fin 3)]
  have hfilt1 : Finset.univ.filter (fun b : Fin 3 ↦ (1 : Fin 3) < b) = {2} := by decide
  rw [hfilt1, Finset.sum_singleton, hrev2]
  have hv12 :
      revVec ((![j, i - 1, n] : Fin 3 → ℤ) - Pi.single (2 : Fin 3) 1) =
        ![n - 1, i - 1, j] := by
    rw [hs2]; ext k; fin_cases k <;> simp [revVec_apply]
  rw [hv12, ← pathCount_eq_pathCountFrom_zero (by decide),
    ← pathCount_eq_pathCountFrom_zero (by decide), ← mEntry_def, ← mEntry_def]
  rw [if_congr (vec3_eq_zero_iff n i j) rfl rfl]
  have hcond2 : (![j, i - 1, n] : Fin 3 → ℤ) = 0 ↔ n = 0 ∧ i = 1 ∧ j = 0 := by
    rw [vec3_eq_zero_iff]; omega
  rw [if_congr hcond2 rfl rfl]
  omega

private lemma mEntry_col_zero (n : ℕ) (i : ℤ) :
    mEntry n i 0 = if i = n ∨ i = n + 1 then 1 else 0 := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    have hstep := mEntry_step 0 i 0
    have hz1 : mEntry (0 - 1) (i - 1) 0 = 0 := mEntry_eq_zero_of_neg_left (by omega) _ _
    have hz2 : mEntry (0 - 1) i 0 = 0 := mEntry_eq_zero_of_neg_left (by omega) _ _
    rw [hz1, hz2] at hstep
    rw [hstep]
    split_ifs <;> omega
  | succ n ih =>
    have hstep := mEntry_step ((n : ℤ) + 1) i 0
    have hz : mEntry (0 - 1) i ((n : ℤ) + 1) = 0 := mEntry_eq_zero_of_neg_left (by omega) _ _
    rw [add_sub_cancel_right, hz] at hstep
    have hred : mEntry ((n : ℤ) + 1) i 0 = mEntry n (i - 1) 0 := by
      split_ifs at hstep <;> omega
    push_cast
    rw [hred, ih (i - 1)]
    split_ifs <;> omega

/-- Explicit base-matrix entries of `M_0`: `m^0_{i,j} = 1` precisely on the main diagonal
`(i, i)` (`i ≥ 0`), the superdiagonal `(i, i + 1)` (`i ≥ 0`), and `(1, 0)`, and `0` elsewhere. -/
theorem mEntry_zero (i j : ℤ) :
    mEntry 0 i j = if (0 ≤ i ∧ j = i) ∨ (0 ≤ i ∧ j = i + 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [mEntry_eq_zero_of_neg_right 0 i hj]
    split_ifs <;> omega
  · have hcol := mEntry_col_zero 0 i
    simp only [Nat.cast_zero, zero_add] at hcol
    rw [hcol]
    split_ifs <;> omega
  · have hstep := mEntry_step 0 i j
    have hz : mEntry (0 - 1) (i - 1) j = 0 := mEntry_eq_zero_of_neg_left (by omega) _ _
    rw [hz] at hstep
    have hred : mEntry 0 i j = mEntry (j - 1) i 0 := by
      split_ifs at hstep <;> omega
    have hj_nat : ((j - 1).toNat : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega)
    rw [hred, ← hj_nat, mEntry_col_zero, hj_nat]
    split_ifs <;> omega

/-- For fixed `n, i, j ∈ ℤ`, only finitely many `k : ℕ` have `m^{n-1}_{i - k, j - 1 - k} ≠ 0`. -/
theorem finite_mEntry_tick_support (n i j : ℤ) :
    {k : ℕ | mEntry (n - 1) (i - k) (j - 1 - k) ≠ 0}.Finite := by
  refine (Finset.finite_toSet (Finset.range j.toNat)).subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact hk (mEntry_eq_zero_of_neg_right _ _ (by omega))

private lemma mEntry_swap_eq_sum_add_rem {n : ℤ} (hn : 1 ≤ n) (m : ℕ) (i j : ℤ) :
    mEntry (j - 1) i n =
      (∑ k ∈ Finset.range m, mEntry (n - 1) (i - k) (j - 1 - k)) +
        mEntry (j - 1 - m) (i - m) n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, Finset.sum_range_succ]
    have hstep := mEntry_step (j - 1 - m) (i - m) n
    have hne : ¬ (j - 1 - (m : ℤ) = 0 ∧ i - (m : ℤ) = 0 ∧ n = 0) := by omega
    have hne' : ¬ (j - 1 - (m : ℤ) = 0 ∧ i - (m : ℤ) = 1 ∧ n = 0) := by omega
    simp only [hne, hne', ite_false, zero_add] at hstep
    push_cast
    have h1 : j - 1 - ((m : ℤ) + 1) = j - 1 - m - 1 := by ring
    have h2 : i - ((m : ℤ) + 1) = i - m - 1 := by ring
    rw [h1, h2]
    omega

private lemma mEntry_swap_eq_sum_range_toNat {n : ℤ} (hn : 1 ≤ n) (i j : ℤ) :
    mEntry (j - 1) i n = ∑ k ∈ Finset.range j.toNat, mEntry (n - 1) (i - k) (j - 1 - k) := by
  have hz : mEntry (j - 1 - ↑j.toNat) (i - ↑j.toNat) n = 0 :=
    mEntry_eq_zero_of_neg_left (by omega) _ _
  rw [mEntry_swap_eq_sum_add_rem hn j.toNat i j, hz, add_zero]

/-- Tick recursion for three-plate path counts: for `n ≥ 1` and all `i, j ∈ ℤ`,
`m^n_{i,j} = m^{n-1}_{i-1,j} + ∑_{k ≥ 0} m^{n-1}_{i - k, j - 1 - k}`. -/
theorem mEntry_tick_recursion {n : ℤ} (hn : 1 ≤ n) (i j : ℤ) :
    mEntry n i j =
      mEntry (n - 1) (i - 1) j + ∑ᶠ k : ℕ, mEntry (n - 1) (i - k) (j - 1 - k) := by
  have hstep := mEntry_step n i j
  have h1 : ¬ (n = 0 ∧ i = 0 ∧ j = 0) := by omega
  have h2 : ¬ (n = 0 ∧ i = 1 ∧ j = 0) := by omega
  simp only [h1, h2, ite_false, zero_add] at hstep
  rw [hstep, mEntry_swap_eq_sum_range_toNat hn i j]
  congr 1
  symm
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Function.mem_support] at hk
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact hk (mEntry_eq_zero_of_neg_right _ _ (by omega))

/-- Finite-range form of the tick recursion when `0 ≤ i`. -/
theorem mEntry_tick_recursion_finset {n : ℤ} (hn : 1 ≤ n) {i : ℤ} (hi : 0 ≤ i) (j : ℤ) :
    mEntry n i j =
      mEntry (n - 1) (i - 1) j +
        ∑ k ∈ Finset.range (i.toNat + 1), mEntry (n - 1) (i - k) (j - 1 - k) := by
  rw [mEntry_tick_recursion hn i j]
  congr 1
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Function.mem_support] at hk
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact hk (mEntry_eq_zero_of_neg_mid _ (by omega) _)

/-- Diagonal difference identity relating adjacent entries along a diagonal of `M_n` to
`M_{n-1}`. -/
lemma mEntry_diag_diff {n : ℤ} (hn : 1 ≤ n) (r c : ℤ) :
    (mEntry n (r + 1) (c + 1) : ℤ) - (mEntry n r c : ℤ) =
      ((mEntry (n - 1) r (c + 1) : ℤ) - (mEntry (n - 1) (r - 1) c : ℤ)) +
        (mEntry (n - 1) (r + 1) c : ℤ) := by
  have h1 := mEntry_step n r c
  have h2 := mEntry_step n (r + 1) (c + 1)
  have h3 := mEntry_step c (r + 1) n
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, false_and, and_false, ite_false, zero_add, add_sub_cancel_right] at h1 h2 h3
  omega

/-- Entries of `M_n` outside the diagonal band `-(n + 1) ≤ j - i ≤ n + 1` vanish. -/
lemma mEntry_eq_zero_of_diag_out (n : ℕ) {i j : ℤ}
    (h : j - i < -(n + 1 : ℤ) ∨ (n + 1 : ℤ) < j - i) : mEntry n i j = 0 := by
  induction n generalizing i j with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at h ⊢
    rw [mEntry_zero]
    split_ifs <;> omega
  | succ n ih =>
    by_cases hi : i < 0
    · exact mEntry_eq_zero_of_neg_mid _ hi _
    · push_cast at h ⊢
      rw [mEntry_tick_recursion_finset (by omega) (by omega) j]
      have h1 : mEntry ((n : ℤ) + 1 - 1) (i - 1) j = 0 := by
        rw [add_sub_cancel_right]
        exact ih (by omega)
      rw [h1, zero_add]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [add_sub_cancel_right]
      exact ih (by omega)

/-- Entries of `M_n` strictly above the anti-diagonal `i + j = n` vanish. -/
lemma mEntry_eq_zero_of_sum_lt (n : ℕ) {i j : ℤ} (h : i + j < n) :
    mEntry n i j = 0 := by
  induction n generalizing i j with
  | zero =>
    by_cases hi : i < 0
    · exact mEntry_eq_zero_of_neg_mid _ hi _
    · exact mEntry_eq_zero_of_neg_right _ _ (by omega)
  | succ n ih =>
    by_cases hi : i < 0
    · exact mEntry_eq_zero_of_neg_mid _ hi _
    · push_cast at h ⊢
      rw [mEntry_tick_recursion_finset (by omega) (by omega) j]
      have h1 : mEntry ((n : ℤ) + 1 - 1) (i - 1) j = 0 := by
        rw [add_sub_cancel_right]
        exact ih (by omega)
      rw [h1, zero_add]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [add_sub_cancel_right]
      exact ih (by omega)

/-- On the anti-diagonal `i + j = n`, the entry `m^n_{n - k, k}` equals `C(n, k)`. -/
lemma mEntry_antidiag_even (n k : ℕ) :
    mEntry n ((n : ℤ) - k) k = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.cast_zero, zero_sub, Nat.choose_zero_succ]
      exact mEntry_eq_zero_of_neg_mid _ (by omega) _
  | succ n ih =>
    by_cases hk : n + 1 < k
    · rw [Nat.choose_eq_zero_of_lt hk]
      exact mEntry_eq_zero_of_neg_mid _ (by push_cast; omega) _
    · push_cast
      rw [mEntry_tick_recursion_finset (by omega) (by omega) k, add_sub_cancel_right]
      have hfirst : mEntry n ((n : ℤ) + 1 - (k : ℤ) - 1) k = n.choose k := by
        have heq : (n : ℤ) + 1 - (k : ℤ) - 1 = (n : ℤ) - k := by ring
        rw [heq, ih k]
      rw [hfirst]
      cases k with
      | zero =>
        have hsum0 :
            (∑ x ∈ Finset.range (((n : ℤ) + 1 - (0 : ℕ)).toNat + 1),
              mEntry n ((n : ℤ) + 1 - (0 : ℕ) - x) ((0 : ℕ) - 1 - x)) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ mEntry_eq_zero_of_neg_right _ _ (by omega)
        rw [hsum0, add_zero, Nat.choose_zero_right, Nat.choose_zero_right]
      | succ k =>
        have hpos : 0 < ((n : ℤ) + 1 - ↑(k + 1)).toNat + 1 := Nat.succ_pos _
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hpos)]
        · simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          have heq : (n : ℤ) + 1 - ((k : ℤ) + 1) = (n : ℤ) - k := by ring
          rw [heq, ih k, Nat.choose_succ_succ', add_comm]
        · intro u _ hu0
          exact mEntry_eq_zero_of_sum_lt n (by omega)

/-- On the anti-diagonal `i + j = n + 1`, the entry `m^n_{n + 1 - k, k}` equals `C(n + 1, k)`. -/
lemma mEntry_antidiag_odd (n k : ℕ) :
    mEntry n ((n : ℤ) + 1 - k) k = (n + 1).choose k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | _ | k
    · simp only [Nat.cast_zero, zero_add, sub_zero, Nat.choose_zero_right]
      rw [mEntry_zero]; decide
    · simp only [Nat.cast_zero, zero_add, Nat.cast_one, sub_self, Nat.choose_self]
      rw [mEntry_zero]; decide
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact mEntry_eq_zero_of_neg_mid _ (by omega) _
  | succ n ih =>
    by_cases hk : n + 2 < k
    · rw [Nat.choose_eq_zero_of_lt hk]
      exact mEntry_eq_zero_of_neg_mid _ (by push_cast; omega) _
    · push_cast
      rw [mEntry_tick_recursion_finset (by omega) (by omega) k, add_sub_cancel_right]
      have hfirst : mEntry n ((n : ℤ) + 1 + 1 - (k : ℤ) - 1) k = (n + 1).choose k := by
        have heq : (n : ℤ) + 1 + 1 - (k : ℤ) - 1 = (n : ℤ) + 1 - k := by ring
        rw [heq, ih k]
      rw [hfirst]
      cases k with
      | zero =>
        have hsum0 :
            (∑ x ∈ Finset.range (((n : ℤ) + 1 + 1 - (0 : ℕ)).toNat + 1),
              mEntry n ((n : ℤ) + 1 + 1 - (0 : ℕ) - x) ((0 : ℕ) - 1 - x)) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ mEntry_eq_zero_of_neg_right _ _ (by omega)
        rw [hsum0, add_zero, Nat.choose_zero_right, Nat.choose_zero_right]
      | succ k =>
        have hpos : 0 < ((n : ℤ) + 1 + 1 - ↑(k + 1)).toNat + 1 := Nat.succ_pos _
        rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hpos)]
        · simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          have heq : (n : ℤ) + 1 + 1 - ((k : ℤ) + 1) = (n : ℤ) + 1 - k := by ring
          rw [heq, ih k, Nat.choose_succ_succ' (n + 1) k, add_comm]
        · intro u _ hu0
          exact mEntry_eq_zero_of_sum_lt n (by omega)

/-! ### Diagonal Sequences `S^n_i` of `M_n` -/

/-- The raw diagonal sequence of `M_n` along `col - row = d`, indexed from the matrix border by
`t = 0, 1, ...` (`(t, t + d)` when `0 ≤ d`, and `(t - d, t)` when `d < 0`). -/
noncomputable def rawDiag (n : ℕ) (d : ℤ) (t : ℕ) : ℤ :=
  if 0 ≤ d then (mEntry n t (t + d) : ℤ) else (mEntry n (t - d) t : ℤ)

lemma rawDiag_def (n : ℕ) (d : ℤ) (t : ℕ) :
    rawDiag n d t =
      if 0 ≤ d then (mEntry n t (t + d) : ℤ) else (mEntry n (t - d) t : ℤ) := by rfl

/-- The set of diagonal offsets `d = col - row` on which `M_n` has at least one nonzero entry. -/
def nonzeroDiags (n : ℕ) : Set ℤ :=
  {d : ℤ | ∃ t : ℕ, rawDiag n d t ≠ 0}

lemma nonzeroDiags_def (n : ℕ) : nonzeroDiags n = {d : ℤ | ∃ t : ℕ, rawDiag n d t ≠ 0} := by rfl

@[simp, grind =]
lemma mem_nonzeroDiags_iff (n : ℕ) (d : ℤ) :
    d ∈ nonzeroDiags n ↔ ∃ t : ℕ, rawDiag n d t ≠ 0 := by rfl

private lemma nonzeroDiags_subset_Icc (n : ℕ) :
    nonzeroDiags n ⊆ Set.Icc (-(n + 1 : ℤ)) (n + 1) := by
  rintro d ⟨t, ht⟩
  rw [Set.mem_Icc]
  by_contra hout
  apply ht
  rw [rawDiag_def]
  split_ifs with hd
  · rw [Nat.cast_eq_zero]
    exact mEntry_eq_zero_of_diag_out n (by omega)
  · rw [Nat.cast_eq_zero]
    exact mEntry_eq_zero_of_diag_out n (by omega)

/-- The matrix `M_n` has only finitely many nonzero diagonals parallel to the main diagonal. -/
theorem finite_nonzeroDiags (n : ℕ) : (nonzeroDiags n).Finite :=
  (Set.finite_Icc (-(n + 1 : ℤ)) (n + 1)).subset (nonzeroDiags_subset_Icc n)

/-- The nonzero diagonal offsets of `M_n` sorted in increasing order from bottom-left
(`col - row` minimal) to top-right (`col - row` maximal). -/
noncomputable def sortedDiags (n : ℕ) : List ℤ :=
  (finite_nonzeroDiags n).toFinset.sort (· ≤ ·)

lemma sortedDiags_def (n : ℕ) :
    sortedDiags n = (finite_nonzeroDiags n).toFinset.sort (· ≤ ·) := by rfl

/-- Every diagonal offset in `sortedDiags n` admits at least one nonzero entry along its
diagonal in `M_n`. -/
lemma exists_rawDiag_ne_zero_of_mem_sortedDiags {n : ℕ} {d : ℤ}
    (hd : d ∈ sortedDiags n) : ∃ t : ℕ, rawDiag n d t ≠ 0 := by
  rw [sortedDiags, Finset.mem_sort, Set.Finite.mem_toFinset, mem_nonzeroDiags_iff] at hd
  exact hd

/-- The `i`-th (`1`-indexed) nonzero diagonal sequence `S^n_i` of `M_n` from the bottom of `M_n`,
starting at its first nonzero term (and `0` when `i = 0` or `i > (sortedDiags n).length`). -/
noncomputable def diagSeq (n : ℕ) (i : ℕ) : ℕ → ℤ :=
  if h : 1 ≤ i ∧ i ≤ (sortedDiags n).length then
    let d := (sortedDiags n)[i - 1]'(by omega)
    let hex := exists_rawDiag_ne_zero_of_mem_sortedDiags (List.getElem_mem _)
    let t₀ := @Nat.find (fun t ↦ rawDiag n d t ≠ 0) (Classical.decPred _) hex
    fun m ↦ rawDiag n d (t₀ + m)
  else
    0

lemma diagSeq_def (n i : ℕ) :
    diagSeq n i =
      if h : 1 ≤ i ∧ i ≤ (sortedDiags n).length then
        let d := (sortedDiags n)[i - 1]'(by omega)
        let hex := exists_rawDiag_ne_zero_of_mem_sortedDiags (List.getElem_mem _)
        let t₀ := @Nat.find (fun t ↦ rawDiag n d t ≠ 0) (Classical.decPred _) hex
        fun m ↦ rawDiag n d (t₀ + m)
      else
        0 := by rfl

@[simp, grind =]
lemma diagSeq_zero (n : ℕ) : diagSeq n 0 = 0 := by
  simp [diagSeq]

lemma diagSeq_eq_zero_of_gt {n i : ℕ} (hi : (sortedDiags n).length < i) : diagSeq n i = 0 := by
  rw [diagSeq_def, dite_eq_right_iff]
  intro h; omega

/-! ### Characterization of the `2n + 3` Nonzero Diagonal Sequences of `M_n` -/

/-- The nonzero diagonal offsets of `M_n` are precisely the `2n + 3` integers in
`[-(n + 1), n + 1]`. -/
theorem nonzeroDiags_eq_Icc (n : ℕ) :
    nonzeroDiags n = Set.Icc (-(n + 1 : ℤ)) (n + 1) := by
  refine Set.Subset.antisymm (nonzeroDiags_subset_Icc n) fun d hd ↦ ?_
  rw [Set.mem_Icc] at hd
  rw [mem_nonzeroDiags_iff]
  by_cases hd0 : d = -(n + 1 : ℤ)
  · subst hd0
    refine ⟨0, ?_⟩
    have hneg : ¬ (0 : ℤ) ≤ -(n + 1 : ℤ) := by omega
    simp only [rawDiag_def, hneg, ↓reduceIte]
    have h1 : ((0 : ℕ) : ℤ) - -(n + 1 : ℤ) = (n : ℤ) + 1 - (0 : ℕ) := by push_cast; ring
    rw [h1, Nat.cast_ne_zero, mEntry_antidiag_odd n 0]
    simp
  · rcases Int.even_or_odd (d + n) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hr0 : 0 ≤ r := by omega
      let k := r.toNat
      have hk : (k : ℤ) = r := Int.toNat_of_nonneg hr0
      have hkn : k ≤ n := by omega
      have hpos : 0 < n.choose k := Nat.choose_pos hkn
      by_cases hdn : 0 ≤ d
      · refine ⟨n - k, ?_⟩
        simp only [rawDiag_def, hdn, ↓reduceIte]
        have h1 : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
        have h2 : ((n - k : ℕ) : ℤ) + d = k := by omega
        rw [h2, h1, Nat.cast_ne_zero, mEntry_antidiag_even n k]
        exact hpos.ne'
      · refine ⟨k, ?_⟩
        simp only [rawDiag_def, hdn, ↓reduceIte]
        have h1 : (k : ℤ) - d = (n : ℤ) - k := by omega
        rw [h1, Nat.cast_ne_zero, mEntry_antidiag_even n k]
        exact hpos.ne'
    · have hr0 : 0 ≤ r := by omega
      let k := r.toNat
      have hk : (k : ℤ) = r := Int.toNat_of_nonneg hr0
      have hkn : k ≤ n := by omega
      have hpos : 0 < (n + 1).choose (k + 1) := Nat.choose_pos (by omega)
      by_cases hdn : 0 ≤ d
      · refine ⟨n - k, ?_⟩
        simp only [rawDiag_def, hdn, ↓reduceIte]
        have h1 : ((n - k : ℕ) : ℤ) = (n : ℤ) + 1 - ↑(k + 1) := by push_cast; omega
        have h2 : ((n - k : ℕ) : ℤ) + d = ↑(k + 1) := by push_cast; omega
        rw [h2, h1, Nat.cast_ne_zero, mEntry_antidiag_odd n (k + 1)]
        exact hpos.ne'
      · refine ⟨k + 1, ?_⟩
        simp only [rawDiag_def, hdn, ↓reduceIte]
        have h1 : (↑(k + 1) : ℤ) - d = (n : ℤ) + 1 - ↑(k + 1) := by push_cast; omega
        rw [h1, Nat.cast_ne_zero, mEntry_antidiag_odd n (k + 1)]
        exact hpos.ne'

private lemma sortedDiags_eq_map_range (n : ℕ) :
    sortedDiags n = (List.range (2 * n + 3)).map (fun m : ℕ ↦ -(n + 1 : ℤ) + m) := by
  let f : ℕ ↪ ℤ := ⟨fun m ↦ -(n + 1 : ℤ) + m, fun a b h ↦ by dsimp at h; omega⟩
  have hf_apply : ∀ m : ℕ, f m = -(n + 1 : ℤ) + m := fun _ ↦ rfl
  have hset : (finite_nonzeroDiags n).toFinset = (Finset.range (2 * n + 3)).map f := by
    ext d
    simp only [Set.Finite.mem_toFinset, nonzeroDiags_eq_Icc, Set.mem_Icc, Finset.mem_map,
      Finset.mem_range, hf_apply]
    refine ⟨fun hd ↦ ⟨(d + (n + 1)).toNat, by omega, by omega⟩, ?_⟩
    rintro ⟨m, hm, rfl⟩; omega
  have hmono : StrictMonoOn f (Finset.range (2 * n + 3)) :=
    fun a _ b _ hab ↦ by simp only [hf_apply]; omega
  rw [sortedDiags, hset, ← hmono.map_finsetSort, Finset.sort_range]
  rfl

/-- The matrix `M_n` has `2n + 3` nonzero diagonal sequences parallel to the main diagonal. -/
@[simp, grind =]
theorem length_sortedDiags (n : ℕ) : (sortedDiags n).length = 2 * n + 3 := by
  simp [sortedDiags_eq_map_range]

private lemma getElem_sortedDiags (n idx : ℕ) (h : idx < (sortedDiags n).length) :
    (sortedDiags n)[idx] = -(n + 1 : ℤ) + idx := by
  simp [sortedDiags_eq_map_range]

private lemma diagSeq_eq_of_first_nonzero {n i t₀ : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * n + 3)
    (hne : rawDiag n (-(n + 1 : ℤ) + (i - 1 : ℕ)) t₀ ≠ 0)
    (hmin : ∀ t < t₀, rawDiag n (-(n + 1 : ℤ) + (i - 1 : ℕ)) t = 0) :
    diagSeq n i = fun m ↦ rawDiag n (-(n + 1 : ℤ) + (i - 1 : ℕ)) (t₀ + m) := by
  have hlen : (sortedDiags n).length = 2 * n + 3 := length_sortedDiags n
  rw [diagSeq_def]
  split_ifs with h
  · dsimp only
    have hd : (sortedDiags n)[i - 1]'(by omega) = -(n + 1 : ℤ) + (i - 1 : ℕ) :=
      getElem_sortedDiags n (i - 1) (by omega)
    have hfind :
        @Nat.find (fun t ↦ rawDiag n ((sortedDiags n)[i - 1]'(by omega)) t ≠ 0)
          (Classical.decPred _)
          (exists_rawDiag_ne_zero_of_mem_sortedDiags (List.getElem_mem _)) = t₀ := by
      let _ := Classical.decPred (fun t ↦ rawDiag n ((sortedDiags n)[i - 1]'(by omega)) t ≠ 0)
      rw [Nat.find_eq_iff]
      refine ⟨by rwa [hd], fun t ht ↦ ?_⟩
      rw [hd, not_not]
      exact hmin t ht
    ext m
    rw [hfind, hd]
  · omega

/-- Explicit coordinate formula for the bottom-most nonzero diagonal sequence `S^n_1` of `M_n`. -/
lemma diagSeq_one_apply (n t : ℕ) :
    diagSeq n 1 t = (mEntry n ((n : ℤ) + 1 + t) t : ℤ) := by
  have hneg : ¬ (0 : ℤ) ≤ -(n + 1 : ℤ) + (1 - 1 : ℕ) := by omega
  have hseq : diagSeq n 1 = fun m ↦ rawDiag n (-(n + 1 : ℤ) + (1 - 1 : ℕ)) (0 + m) := by
    refine diagSeq_eq_of_first_nonzero le_rfl (by omega) ?_ (fun r hr ↦ by omega)
    simp only [rawDiag_def, hneg, ↓reduceIte]
    have h1 : ((0 : ℕ) : ℤ) - (-(n + 1 : ℤ) + (1 - 1 : ℕ)) = (n : ℤ) + 1 - (0 : ℕ) := by
      push_cast; ring
    rw [h1, Nat.cast_ne_zero, mEntry_antidiag_odd n 0]
    simp
  rw [congr_fun hseq t]
  simp only [zero_add, rawDiag_def, hneg, ↓reduceIte]
  congr 2
  omega

/-- Every entry after the initial entry on the bottom-most nonzero diagonal of `M_n` vanishes. -/
lemma mEntry_bottom_diag_pos (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    mEntry n ((n : ℤ) + 1 + t) t = 0 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    rw [mEntry_zero]
    split_ifs <;> omega
  | succ n ih =>
    push_cast
    rw [mEntry_tick_recursion_finset (by omega) (by omega) t, add_sub_cancel_right]
    have h1 : mEntry n ((n : ℤ) + 1 + 1 + (t : ℤ) - 1) t = 0 := by
      have heq : (n : ℤ) + 1 + 1 + (t : ℤ) - 1 = (n : ℤ) + 1 + t := by ring
      rw [heq]
      exact ih
    rw [h1, zero_add]
    exact Finset.sum_eq_zero fun k _ ↦ mEntry_eq_zero_of_diag_out n (by omega)

/-- Every entry after the leading term of the first nonzero diagonal sequence `S^n_1` vanishes. -/
theorem diagSeq_one_pos (n : ℕ) {t : ℕ} (ht : 1 ≤ t) : diagSeq n 1 t = 0 := by
  rw [diagSeq_one_apply]
  exact_mod_cast mEntry_bottom_diag_pos n ht

/-- Explicit coordinates of the even-indexed diagonal sequence `S^n_{2k+2}` for `0 ≤ k ≤ n`. -/
theorem diagSeq_even_apply {n k : ℕ} (hkn : k ≤ n) (t : ℕ) :
    diagSeq n (2 * k + 2) t = (mEntry n ((n : ℤ) - k + t) (k + t) : ℤ) := by
  have hd_eq : -(n + 1 : ℤ) + (2 * k + 2 - 1 : ℕ) = 2 * (k : ℤ) - n := by push_cast; omega
  have hpos : 0 < n.choose k := Nat.choose_pos hkn
  by_cases hd0 : 0 ≤ 2 * (k : ℤ) - n
  · have hseq :
        diagSeq n (2 * k + 2) =
          fun m ↦ rawDiag n (-(n + 1 : ℤ) + (2 * k + 2 - 1 : ℕ)) ((n - k) + m) := by
      refine diagSeq_eq_of_first_nonzero (by omega) (by omega) ?_ (fun r hr ↦ ?_)
      · simp only [hd_eq, rawDiag_def, hd0, ↓reduceIte]
        have h1 : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by omega
        have h2 : ((n - k : ℕ) : ℤ) + (2 * (k : ℤ) - n) = k := by omega
        rw [h2, h1, Nat.cast_ne_zero, mEntry_antidiag_even n k]
        exact hpos.ne'
      · simp only [hd_eq, rawDiag_def, hd0, ↓reduceIte, Nat.cast_eq_zero]
        exact mEntry_eq_zero_of_sum_lt n (by omega)
    rw [congr_fun hseq t]
    simp only [hd_eq, rawDiag_def, hd0, ↓reduceIte]
    congr 1
    have h1 : (↑(n - k + t) : ℤ) = (n : ℤ) - k + t := by omega
    have h2 : (↑(n - k + t) : ℤ) + (2 * (k : ℤ) - n) = k + t := by omega
    rw [h2, h1]
  · have hseq :
        diagSeq n (2 * k + 2) =
          fun m ↦ rawDiag n (-(n + 1 : ℤ) + (2 * k + 2 - 1 : ℕ)) (k + m) := by
      refine diagSeq_eq_of_first_nonzero (by omega) (by omega) ?_ (fun r hr ↦ ?_)
      · simp only [hd_eq, rawDiag_def, hd0, ↓reduceIte]
        have h1 : (k : ℤ) - (2 * (k : ℤ) - n) = (n : ℤ) - k := by ring
        rw [h1, Nat.cast_ne_zero, mEntry_antidiag_even n k]
        exact hpos.ne'
      · simp only [hd_eq, rawDiag_def, hd0, ↓reduceIte, Nat.cast_eq_zero]
        exact mEntry_eq_zero_of_sum_lt n (by omega)
    rw [congr_fun hseq t]
    simp only [hd_eq, rawDiag_def, hd0, ↓reduceIte]
    congr 1
    have h1 : (↑(k + t) : ℤ) - (2 * (k : ℤ) - n) = (n : ℤ) - k + t := by push_cast; ring
    have h2 : (↑(k + t) : ℤ) = (k : ℤ) + t := by push_cast; rfl
    rw [h1, h2]

/-- Explicit coordinates of the odd-indexed diagonal sequence `S^n_{2k+3}` for `0 ≤ k ≤ n`. -/
theorem diagSeq_odd_apply {n k : ℕ} (hkn : k ≤ n) (t : ℕ) :
    diagSeq n (2 * k + 3) t = (mEntry n ((n : ℤ) - k + t) (k + 1 + t) : ℤ) := by
  have hd_eq : -(n + 1 : ℤ) + (2 * k + 3 - 1 : ℕ) = 2 * (k : ℤ) + 1 - n := by push_cast; omega
  have hpos : 0 < (n + 1).choose (k + 1) := Nat.choose_pos (by omega)
  by_cases hd0 : 0 ≤ 2 * (k : ℤ) + 1 - n
  · have hseq :
        diagSeq n (2 * k + 3) =
          fun m ↦ rawDiag n (-(n + 1 : ℤ) + (2 * k + 3 - 1 : ℕ)) ((n - k) + m) := by
      refine diagSeq_eq_of_first_nonzero (by omega) (by omega) ?_ (fun r hr ↦ ?_)
      · simp only [hd_eq, rawDiag_def, hd0, ↓reduceIte]
        have h1 : ((n - k : ℕ) : ℤ) = (n : ℤ) + 1 - ↑(k + 1) := by push_cast; omega
        have h2 : ((n - k : ℕ) : ℤ) + (2 * (k : ℤ) + 1 - n) = ↑(k + 1) := by push_cast; omega
        rw [h2, h1, Nat.cast_ne_zero, mEntry_antidiag_odd n (k + 1)]
        exact hpos.ne'
      · simp only [hd_eq, rawDiag_def, hd0, ↓reduceIte, Nat.cast_eq_zero]
        exact mEntry_eq_zero_of_sum_lt n (by omega)
    rw [congr_fun hseq t]
    simp only [hd_eq, rawDiag_def, hd0, ↓reduceIte]
    congr 1
    have h1 : (↑(n - k + t) : ℤ) = (n : ℤ) - k + t := by omega
    have h2 : (↑(n - k + t) : ℤ) + (2 * (k : ℤ) + 1 - n) = (k : ℤ) + 1 + t := by omega
    rw [h2, h1]
  · have hseq :
        diagSeq n (2 * k + 3) =
          fun m ↦ rawDiag n (-(n + 1 : ℤ) + (2 * k + 3 - 1 : ℕ)) ((k + 1) + m) := by
      refine diagSeq_eq_of_first_nonzero (by omega) (by omega) ?_ (fun r hr ↦ ?_)
      · simp only [hd_eq, rawDiag_def, hd0, ↓reduceIte]
        have h1 : (↑(k + 1) : ℤ) - (2 * (k : ℤ) + 1 - n) = (n : ℤ) + 1 - ↑(k + 1) := by
          push_cast; ring
        rw [h1, Nat.cast_ne_zero, mEntry_antidiag_odd n (k + 1)]
        exact hpos.ne'
      · simp only [hd_eq, rawDiag_def, hd0, ↓reduceIte, Nat.cast_eq_zero]
        exact mEntry_eq_zero_of_sum_lt n (by omega)
    rw [congr_fun hseq t]
    simp only [hd_eq, rawDiag_def, hd0, ↓reduceIte]
    congr 1
    have h1 : (↑(k + 1 + t) : ℤ) - (2 * (k : ℤ) + 1 - n) = (n : ℤ) - k + t := by
      push_cast; ring
    have h2 : (↑(k + 1 + t) : ℤ) = (k : ℤ) + 1 + t := by push_cast; rfl
    rw [h1, h2]

end Papers.arxiv_2106_06864
