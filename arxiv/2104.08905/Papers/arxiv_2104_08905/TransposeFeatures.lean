module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, "The Biker-hiker
   problem", arXiv:2104.08905, https://arxiv.org/abs/2104.08905. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08905.TransposeScheme
public import Papers.arxiv_2104_08905.SymmetriesHandovers

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ride Counts, Excess Handovers, and Reduction of Transpose Cyclic Schemes

This module formalizes `Proposition 6.2(i)–(iv)` and `Example 6.3` of Section 6 of
*The Biker-Hiker Problem* (`arXiv:2104.08905`), building on
`Papers.«arxiv-2104.08905».TransposeScheme` and `Papers.«arxiv-2104.08905».SymmetriesHandovers`:

1. **Per-traveller ride counts in `(cyclicMatrix n k)ᵀ` (`Proposition 6.2(i)`)**: `k` rides per
   traveller when `2 * k ≤ n` (`rowRides_transpose_cyclicMatrix_of_two_mul_le`), `n - k + 1` rides
   for `n - k ≤ i ≤ k - 1` and `n - k` rides otherwise when `k ≤ n ≤ 2 * k`
   (`rowRides_transpose_cyclicMatrix_of_le_two_mul`), and the `(3, 2)` counterexample refuting the
   printed `n ≤ 2k` typo (`prop6_2_i_erratum_counterexample`).
2. **Total ride counts (`Proposition 6.2(ii)`)**: `n * k` when `2 * k ≤ n` and
   `n * (n - k - 1) + 2 * k` when `k < n ≤ 2 * k` (with the `ℤ` identity holding for all
   `k ≤ n ≤ 2 * k`, including `k = n` and `n = 0`).
3. **Excess handovers and post-reduction ride count (`Proposition 6.2(iii)–(iv)`)**: exact excess
   handover formula `min (k * (k - 1)) ((n - k) * (n - k - 1))`, post-reduction ride count
   `k * (n - k + 1)`, and existence of a `k`-optimal reduced matrix `M'` preserving continuous-time
   position multisets (`exists_reduced_transpose_cyclicMatrix`).
4. **Worked example (`Example 6.3`)**: explicit `11 × 11` `7`-optimal reduced matrix
   `example6_3_MPrime`, verification of `(cyclicMatrix 11 7)ᵀ` (`47` rides, `12` excess handovers)
   and `example6_3_MPrime` (`35` rides; `4` rides for travellers `5` and `9`, `3` otherwise), and
   exact continuous-time trajectory-multiset equivalence with `(cyclicMatrix 11 7)ᵀ`
   (`example6_3_MPrime_positions_eq`).

## Main declarations

- `rowRides_transpose_cyclicMatrix_of_two_mul_le`,
  `rowRides_transpose_cyclicMatrix_of_le_two_mul`, `prop6_2_i_erratum_counterexample`
- `totalRides_transpose_cyclicMatrix_of_two_mul_le`,
  `totalRides_transpose_cyclicMatrix_of_le_two_mul_int`,
  `totalRides_transpose_cyclicMatrix_of_le_two_mul`
- `excessHandovers_transpose_cyclicMatrix_of_two_mul_le`,
  `excessHandovers_transpose_cyclicMatrix_of_le_two_mul`,
  `excessHandovers_transpose_cyclicMatrix`
- `totalRides_sub_excessHandovers_transpose_cyclicMatrix`,
  `exists_reduced_transpose_cyclicMatrix`, `totalRides_reduced_transpose_cyclicMatrix`
- `example6_3_MPrime`, `example6_3_MPrime_def`, `example6_3_transpose_rowRides`,
  `example6_3_transpose_totalRides`, `example6_3_transpose_excessHandovers`,
  `example6_3_transpose_postReduction`, `example6_3_MPrime_isKUniform`,
  `example6_3_MPrime_isOptimalKMatrix`, `example6_3_MPrime_isReduced`,
  `example6_3_MPrime_rowRides_five`, `example6_3_MPrime_rowRides_nine`,
  `example6_3_MPrime_rowRides_other`, `example6_3_MPrime_totalRides`,
  `example6_3_MPrime_positions_eq`

## Source correspondence

- `main.tex`:
  - Proposition 6.2(i) -> `rowRides_transpose_cyclicMatrix_of_two_mul_le`,
    `rowRides_transpose_cyclicMatrix_of_le_two_mul`, `prop6_2_i_erratum_counterexample`
  - Proposition 6.2(ii) -> `totalRides_transpose_cyclicMatrix_of_two_mul_le`,
    `totalRides_transpose_cyclicMatrix_of_le_two_mul_int`,
    `totalRides_transpose_cyclicMatrix_of_le_two_mul`
  - Proposition 6.2(iii) -> `excessHandovers_transpose_cyclicMatrix_of_two_mul_le`,
    `excessHandovers_transpose_cyclicMatrix_of_le_two_mul`,
    `excessHandovers_transpose_cyclicMatrix`
  - Proposition 6.2(iv) -> `totalRides_sub_excessHandovers_transpose_cyclicMatrix`,
    `exists_reduced_transpose_cyclicMatrix`, `totalRides_reduced_transpose_cyclicMatrix`
  - Example 6.3 -> `example6_3_MPrime`, `example6_3_transpose_rowRides`,
    `example6_3_transpose_totalRides`, `example6_3_transpose_excessHandovers`,
    `example6_3_transpose_postReduction`, `example6_3_MPrime_isKUniform`,
    `example6_3_MPrime_isOptimalKMatrix`, `example6_3_MPrime_isReduced`,
    `example6_3_MPrime_rowRides_five`, `example6_3_MPrime_rowRides_nine`,
    `example6_3_MPrime_rowRides_other`, `example6_3_MPrime_totalRides`,
    `example6_3_MPrime_positions_eq`

## Formalization notes

- Proposition 6.2(i) (`main.tex` lines 1447–1449): the printed text writes `"If n ≤ 2k"` instead
  of `"If 2k ≤ n"`, matching the proof at line 1461. For `(n, k) = (3, 2)`, `3 ≤ 4` holds yet
  `rowRides (cyclicMatrix 3 2)ᵀ 0 = 1 ≠ 2` (`prop6_2_i_erratum_counterexample`).
-/

public section

namespace Papers.arxiv_2104_08905

open scoped Matrix

/-! ### Private modular and counting helpers -/

private lemma mod_eq_ite_of_lt_two_mul {x n : ℕ} (hx : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma cyclicMatrix_eq_one_iff_interval {n k : ℕ} (hk : k < n) (i l : Fin n) :
    cyclicMatrix n k i l = 1 ↔
      if (i.val * k) % n + k ≤ n then
        (i.val * k) % n ≤ l.val ∧ l.val < (i.val * k) % n + k
      else l.val < (i.val * k) % n + k - n ∨ (i.val * k) % n ≤ l.val := by
  rw [cyclicMatrix_eq_one_iff_mod_sub hk.le]
  have hs : (i.val * k) % n < n := Nat.mod_lt _ i.pos
  rw [mod_eq_ite_of_lt_two_mul (by omega)]
  split_ifs <;> omega

private lemma mul_coprime_fin_inj {v u : ℕ} (hcop : Nat.Coprime v u) :
    Function.Injective (fun r : Fin v ↦ (⟨(r.val * u) % v, Nat.mod_lt _ r.pos⟩ : Fin v)) := by
  intro r₁ r₂ heq
  wlog hle : r₂.val ≤ r₁.val
  · exact (this hcop heq.symm (le_of_not_ge hle)).symm
  have hdvd : v ∣ (r₁.val - r₂.val) * u := by
    rw [Nat.sub_mul]
    exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right u hle)).mp (congrArg Fin.val heq).symm
  have hsub0 : r₁.val - r₂.val = 0 := Nat.eq_zero_of_dvd_of_lt
    (hcop.dvd_of_dvd_mul_right hdvd) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r₁.isLt)
  exact Fin.ext (by omega)

private noncomputable def gcdCosetEquiv {n k : ℕ} (hn : 0 < n) (hk0 : 0 < k) :
    Fin n ≃ Fin (Nat.gcd n k) × Fin (n / Nat.gcd n k) := by
  set d := Nat.gcd n k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n hk0
  set v := n / d
  set u := k / d
  have hn_eq : d * v = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hv_pos : 0 < v := by
    by_contra hv0; rw [Nat.eq_zero_of_not_pos hv0, mul_zero] at hn_eq; omega
  have hcop : Nat.Coprime v u := Nat.coprime_div_gcd_div_gcd hd_pos
  let eSplit : Fin n ≃ Fin d × Fin v :=
    { toFun := fun i ↦ (⟨i.val / v, Nat.div_lt_of_lt_mul (by nlinarith [i.isLt])⟩,
        ⟨i.val % v, Nat.mod_lt _ hv_pos⟩)
      invFun := fun p ↦ ⟨p.1.val * v + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
      left_inv := fun i ↦ Fin.ext (Nat.div_add_mod' i.val v)
      right_inv := fun ⟨q, r⟩ ↦ Prod.ext
        (Fin.ext (by
          change (q.val * v + r.val) / v = q.val
          rw [mul_comm q.val v, Nat.mul_add_div hv_pos, Nat.div_eq_of_lt r.isLt, add_zero]))
        (Fin.ext (by
          change (q.val * v + r.val) % v = r.val
          rw [mul_comm q.val v, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt])) }
  let eMul : Fin v ≃ Fin v := Equiv.ofBijective
    (fun r : Fin v ↦ (⟨(r.val * u) % v, Nat.mod_lt _ hv_pos⟩ : Fin v))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mul_coprime_fin_inj hcop, rfl⟩)
  exact eSplit.trans (Equiv.prodCongr (Equiv.refl _) eMul)

private lemma gcdCosetEquiv_snd {n k : ℕ} (hn : 0 < n) (hk0 : 0 < k) (i : Fin n) :
    Nat.gcd n k * (gcdCosetEquiv hn hk0 i).2.val = (i.val * k) % n := by
  set d := Nat.gcd n k; set v := n / d; set u := k / d
  have hn_eq : d * v = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hk_eq : d * u = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  change d * (((i.val % v) * u) % v) = (i.val * k) % n
  calc d * (((i.val % v) * u) % v)
      = d * ((i.val * u) % v) := by rw [Nat.mod_mul_mod]
    _ = (d * (i.val * u)) % (d * v) := (Nat.mul_mod_mul_left d (i.val * u) v).symm
    _ = (i.val * (d * u)) % (d * v) := by ring_nf
    _ = (i.val * k) % n := by rw [hk_eq, hn_eq]

private lemma card_filter_Ico (n a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun l : Fin n ↦ a ≤ l.val ∧ l.val < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun l _ ↦ l.val)
    (fun l hl ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hl).2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
  have hm' := Finset.mem_Ico.mp hm
  exact ⟨⟨m, lt_of_lt_of_le hm'.2 hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩

/-! ### Proposition 6.2(i)–(iv): Transpose cyclic scheme features and counterexample -/

/-- Every traveller has `k` cycle rides in `(cyclicMatrix n k)ᵀ` when `2 * k ≤ n`. -/
theorem rowRides_transpose_cyclicMatrix_of_two_mul_le {n k : ℕ} (hk : 2 * k ≤ n) (i : Fin n) :
    rowRides (cyclicMatrix n k)ᵀ i = k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [rowRides_def]
  · have hK := (isKUniform_transpose_cyclicMatrix (by omega : k ≤ n)).isRowKUniform
    calc rowRides (cyclicMatrix n k)ᵀ i
        = (Finset.univ.filter fun j : Fin n ↦ (cyclicMatrix n k)ᵀ i j = 1).card := by
          rw [rowRides_eq_card_starts]; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h ↦ h.1, fun hj1 ↦ ⟨hj1, ?_⟩⟩
          split_ifs with h0
          let jp : Fin n := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
          have hjp : jp.val + 1 < n := by dsimp [jp]; omega
          have hjeq : (⟨jp.val + 1, hjp⟩ : Fin n) = j := by ext; simp [jp]; omega
          rcases hK.1 i jp with h0' | h1'
          · exact h0'
          · exact absurd ⟨h1', hjeq.symm ▸ hj1⟩
              (transpose_cyclicMatrix_adjacent_col_disjoint hk i hjp)
      _ = k := hK.card_filter_eq i

private lemma rowRides_dualMatrix_eq {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsBinaryMatrix A) (i : Fin n) :
    (rowRides (dualMatrix A) i : ℤ) =
      (rowRides A i : ℤ) + 1 - A i ⟨0, hn⟩ - A i ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  classical
  let c01 : ℕ → ℕ := fun m ↦
    ((Finset.range m).filter fun j ↦
      ∃ hj : j + 1 < n, A i ⟨j, Nat.lt_of_succ_lt hj⟩ = 0 ∧ A i ⟨j + 1, hj⟩ = 1).card
  let c10 : ℕ → ℕ := fun m ↦
    ((Finset.range m).filter fun j ↦
      ∃ hj : j + 1 < n, A i ⟨j, Nat.lt_of_succ_lt hj⟩ = 1 ∧ A i ⟨j + 1, hj⟩ = 0).card
  have hdiff : ∀ (m : ℕ) (hm : m < n),
      (c01 m : ℤ) - (c10 m : ℤ) = A i ⟨m, hm⟩ - A i ⟨0, hn⟩ := by
    intro m; induction m with
    | zero =>
      intro hm
      have h1 : c01 0 = 0 := by simp [c01]
      have h2 : c10 0 = 0 := by simp [c10]
      rw [h1, h2]; ring
    | succ l ih =>
      intro hm; have hl := Nat.lt_of_succ_lt hm
      have hs01 : c01 (l + 1) = c01 l +
          if A i ⟨l, hl⟩ = 0 ∧ A i ⟨l + 1, hm⟩ = 1 then 1 else 0 := by
        change ((Finset.range (l + 1)).filter _).card = _
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hp : A i ⟨l, hl⟩ = 0 ∧ A i ⟨l + 1, hm⟩ = 1
        · rw [ite_eq_left ⟨hm, hp⟩, ite_eq_left hp,
            Finset.card_insert_of_notMem (fun h ↦ by simp at h)]
        · have hnp : ¬ ∃ hj : l + 1 < n,
              A i ⟨l, Nat.lt_of_succ_lt hj⟩ = 0 ∧ A i ⟨l + 1, hj⟩ = 1 :=
            fun ⟨_, h⟩ ↦ hp h
          rw [ite_eq_right hnp, ite_eq_right hp, add_zero]
      have hs10 : c10 (l + 1) = c10 l +
          if A i ⟨l, hl⟩ = 1 ∧ A i ⟨l + 1, hm⟩ = 0 then 1 else 0 := by
        change ((Finset.range (l + 1)).filter _).card = _
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hp : A i ⟨l, hl⟩ = 1 ∧ A i ⟨l + 1, hm⟩ = 0
        · rw [ite_eq_left ⟨hm, hp⟩, ite_eq_left hp,
            Finset.card_insert_of_notMem (fun h ↦ by simp at h)]
        · have hnp : ¬ ∃ hj : l + 1 < n,
              A i ⟨l, Nat.lt_of_succ_lt hj⟩ = 1 ∧ A i ⟨l + 1, hj⟩ = 0 :=
            fun ⟨_, h⟩ ↦ hp h
          rw [ite_eq_right hnp, ite_eq_right hp, add_zero]
      rw [hs01, hs10, Nat.cast_add, Nat.cast_add]
      have hih := ih hl
      rcases hA i ⟨l, hl⟩ with h0 | h1 <;> rcases hA i ⟨l + 1, hm⟩ with h0' | h1' <;>
        split_ifs <;> omega
  have hc01 : ((Finset.univ : Finset (Fin n)).filter fun j ↦
      ∃ hj : j.val + 1 < n, A i j = 0 ∧ A i ⟨j.val + 1, hj⟩ = 1).card = c01 (n - 1) := by
    refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ?_)
    · obtain ⟨hlt, h⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt, h⟩
    · obtain ⟨hkr, hlt, h⟩ := Finset.mem_filter.mp hk
      exact ⟨⟨k, Nat.lt_of_succ_lt hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h⟩, rfl⟩
  have hc10 : ((Finset.univ : Finset (Fin n)).filter fun j ↦
      ∃ hj : j.val + 1 < n, dualMatrix A i j = 0 ∧ dualMatrix A i ⟨j.val + 1, hj⟩ = 1).card =
      c10 (n - 1) := by
    refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ?_)
    · obtain ⟨hlt, hd1, hd2⟩ := (Finset.mem_filter.mp hj).2
      rw [dualMatrix_apply] at hd1 hd2
      have hjeq : (⟨j.val, Nat.lt_of_succ_lt hlt⟩ : Fin n) = j := Fin.eta j _
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hlt, by rw [hjeq]; omega, by omega⟩
    · obtain ⟨hkr, hlt, ha1, ha2⟩ := Finset.mem_filter.mp hk
      refine ⟨⟨k, Nat.lt_of_succ_lt hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, rfl⟩
      dsimp only
      rw [dualMatrix_apply, dualMatrix_apply]
      omega
  have hd := hdiff (n - 1) (Nat.sub_lt hn Nat.one_pos)
  rw [rowRides_eq_filter_exists, rowRides_eq_filter_exists, dite_eq_left hn, dite_eq_left hn,
    hc01, hc10, dualMatrix_apply, Nat.cast_add, Nat.cast_add]
  rcases hA i ⟨0, hn⟩ with h0 | h1 <;> split_ifs <;> omega

/-- When `k ≤ n ≤ 2 * k`, traveller `i` has `n - k + 1` cycle rides in `(cyclicMatrix n k)ᵀ` if
`n - k ≤ i ≤ k - 1`, and `n - k` rides otherwise. -/
theorem rowRides_transpose_cyclicMatrix_of_le_two_mul {n k : ℕ} (hk : k ≤ n)
    (h2k : n ≤ 2 * k) (i : Fin n) :
    rowRides (cyclicMatrix n k)ᵀ i =
      if n - k ≤ i.val ∧ i.val ≤ k - 1 then n - k + 1 else n - k := by
  have hn : 0 < n := i.pos
  have hk1 : 1 ≤ k := by omega
  set B : Matrix (Fin n) (Fin n) ℤ := (cyclicMatrix n (n - k))ᵀ
  set A : Matrix (Fin n) (Fin n) ℤ := rowPermMatrix Fin.revPerm B
  have hdual : (cyclicMatrix n k)ᵀ = dualMatrix A := by
    rw [show A = dualMatrix (cyclicMatrix n k)ᵀ from
      (dualMatrix_transpose_cyclicMatrix_eq_rowPermMatrix hk).symm, dualMatrix_dualMatrix]
  have hbinA : IsBinaryMatrix A := fun x y ↦ by
    dsimp only [A]
    rw [rowPermMatrix_apply]
    exact isBinaryMatrix_transpose_cyclicMatrix n (n - k) _ _
  have hrr := rowRides_dualMatrix_eq hn hbinA i
  rw [← hdual] at hrr
  have hrrA : rowRides A i = n - k := by
    dsimp only [A]
    rw [rowRides_rowPermMatrix]
    exact rowRides_transpose_cyclicMatrix_of_two_mul_le (by omega) (Fin.revPerm i)
  have hB0 : ∀ x : Fin n, B x ⟨0, hn⟩ = if x.val < n - k then 1 else 0 := fun x ↦ by
    have hiff : B x ⟨0, hn⟩ = 1 ↔ (x.val + n - (0 * (n - k)) % n) % n < n - k :=
      transpose_cyclicMatrix_eq_one_iff_mod_sub (Nat.sub_le n k) x ⟨0, hn⟩
    rw [zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt] at hiff
    have hbinB : B x ⟨0, hn⟩ = 0 ∨ B x ⟨0, hn⟩ = 1 :=
      isBinaryMatrix_transpose_cyclicMatrix n (n - k) x ⟨0, hn⟩
    rcases hbinB with h0 | h1
    · rw [h0, ite_eq_right (mt hiff.mpr (by omega))]
    · rw [h1, ite_eq_left (hiff.mp h1)]
  have hA0 : A i ⟨0, hn⟩ = if k ≤ i.val then 1 else 0 := by
    have hap : A i ⟨0, hn⟩ = B i.rev ⟨0, hn⟩ := rfl
    rw [hap, hB0 i.rev, Fin.val_rev]
    have hi_lt : i.val < n := i.isLt
    split_ifs <;> omega
  have hAn1 : A i ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = if i.val < n - k then 1 else 0 := by
    have heqA : A = rowRevMatrix B :=
      (dualMatrix_transpose_cyclicMatrix_eq_rowPermMatrix hk).symm.trans
        (dualMatrix_transpose_cyclicMatrix_eq_rowRevMatrix hk)
    have hap : A i ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
        B i (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev := by
      rw [heqA, rowRevMatrix_apply]
    have hrev : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).rev = ⟨0, hn⟩ := by
      ext; simp only [Fin.val_rev]; omega
    rw [hap, hrev, hB0 i]
  rw [hrrA, hA0, hAn1] at hrr
  have hi_lt : i.val < n := i.isLt
  split_ifs at hrr <;> split_ifs <;> omega

/-- Counterexample for `(n, k) = (3, 2)` refuting the printed `n ≤ 2k` branch condition:
`3 ≤ 2 * 2` holds yet traveller `0` has `rowRides (cyclicMatrix 3 2)ᵀ 0 = 1 ≠ 2`. -/
theorem prop6_2_i_erratum_counterexample :
    3 ≤ 2 * 2 ∧ rowRides (cyclicMatrix 3 2)ᵀ 0 = 1 ∧ rowRides (cyclicMatrix 3 2)ᵀ 0 ≠ 2 :=
  ⟨by omega, by decide, by decide⟩

/-- Total rides in `(cyclicMatrix n k)ᵀ` equal `n * k` when `2 * k ≤ n`. -/
theorem totalRides_transpose_cyclicMatrix_of_two_mul_le {n k : ℕ} (hk : 2 * k ≤ n) :
    totalRides (cyclicMatrix n k)ᵀ = n * k := by
  rw [totalRides_def]; simp_rw [rowRides_transpose_cyclicMatrix_of_two_mul_le hk]; simp

/-- Total rides over `ℤ` in `(cyclicMatrix n k)ᵀ` equal `n * (n - k - 1) + 2 * k` whenever
`k ≤ n ≤ 2 * k` (including `k = n` and `n = 0`). -/
theorem totalRides_transpose_cyclicMatrix_of_le_two_mul_int {n k : ℕ} (hk : k ≤ n)
    (h2k : n ≤ 2 * k) :
    (totalRides (cyclicMatrix n k)ᵀ : ℤ) = (n : ℤ) * ((n : ℤ) - k - 1) + 2 * k := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : k = 0 := by omega
    simp [totalRides_def]
  · have hk1 : 1 ≤ k := by omega
    rw [totalRides_def]; simp_rw [rowRides_transpose_cyclicMatrix_of_le_two_mul hk h2k]
    have hterm : ∀ i : Fin n,
        (if n - k ≤ i.val ∧ i.val ≤ k - 1 then n - k + 1 else n - k) =
          (n - k) + (if n - k ≤ i.val ∧ i.val < k then 1 else 0) :=
      fun i ↦ by split_ifs <;> omega
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_boole, card_filter_Ico n (n - k) k hk]
    zify [hk, h2k, show n - k ≤ k by omega]; ring

/-- Total rides over `ℕ` in `(cyclicMatrix n k)ᵀ` equal `n * (n - k - 1) + 2 * k` when
`k < n ≤ 2 * k`. -/
theorem totalRides_transpose_cyclicMatrix_of_le_two_mul {n k : ℕ} (hk : k < n)
    (h2k : n ≤ 2 * k) :
    totalRides (cyclicMatrix n k)ᵀ = n * (n - k - 1) + 2 * k := by
  have hint := totalRides_transpose_cyclicMatrix_of_le_two_mul_int hk.le h2k
  zify [hk.le, show 1 ≤ n - k by omega]; exact hint

private def excessWeight (n k s : ℕ) : ℕ :=
  (if s < k then k - s else 0) + (if n - k < s then s + k - n else 0)

private lemma excessHandoversAt_transpose_cyclicMatrix {n k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ n)
    (j : Fin n) (hj : j.val + 1 < n) :
    excessHandoversAt (cyclicMatrix n k)ᵀ j hj = excessWeight n k (((j.val + 1) * k) % n) := by
  have hn : 0 < n := j.pos; have hk_lt : k < n := by omega
  let M := (cyclicMatrix n k)ᵀ
  set s₀ := (j.val * k) % n; set s₁ := ((j.val + 1) * k) % n; set q := ((j.val + 1) * k) / n
  have hs₀_lt : s₀ < n := Nat.mod_lt _ hn; have hs₁_lt : s₁ < n := Nat.mod_lt _ hn
  have hs₁_step : (s₀ + k) % n = s₁ := by
    dsimp [s₀, s₁]; rw [Nat.mod_add_mod, add_mul, one_mul]
  have hpsum : ∀ i : Fin n, partialRowSum M i j = (q : ℤ) + if i.val < s₁ then 1 else 0 :=
    fun i ↦ partialRowSum_transpose_cyclicMatrix (by omega) i j
  have hq_lt : q < j.val + 1 := Nat.div_lt_of_lt_mul (by
    rw [mul_comm n (j.val + 1)]; exact Nat.mul_lt_mul_of_pos_left hk_lt (by omega))
  have hp10 : ∀ i : Fin n, i ∈ partSet10 M j hj ↔ cyclicMatrix n k j i = 1 := fun i ↦ by
    rw [mem_partSet10]; refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rcases (isBinaryMatrix_cyclicMatrix n k).transpose i ⟨j.val + 1, hj⟩ with h0 | h1
    · exact h0
    · exact absurd ⟨h, h1⟩ (transpose_cyclicMatrix_adjacent_col_disjoint hk i hj)
  have hp01 : ∀ i : Fin n, i ∈ partSet01 M j hj ↔ cyclicMatrix n k ⟨j.val + 1, hj⟩ i = 1 :=
    fun i ↦ by
      rw [mem_partSet01]; refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rcases (isBinaryMatrix_cyclicMatrix n k).transpose i j with h0 | h1
      · exact h0
      · exact absurd ⟨h1, h⟩ (transpose_cyclicMatrix_adjacent_col_disjoint hk i hj)
  have hK := isKUniform_cyclicMatrix (by omega : k ≤ n)
  have hp10_card : (partSet10 M j hj).card = k := by
    rw [show partSet10 M j hj = Finset.univ.filter fun i : Fin n ↦ cyclicMatrix n k j i = 1 from
      by ext i; simp [hp10], hK.isRowKUniform.card_filter_eq j]
  have hp01_card : (partSet01 M j hj).card = k := by
    rw [show partSet01 M j hj = Finset.univ.filter fun i : Fin n ↦
        cyclicMatrix n k ⟨j.val + 1, hj⟩ i = 1 from by ext i; simp [hp01],
      hK.isRowKUniform.card_filter_eq ⟨j.val + 1, hj⟩]
  let A₀ := ((partSet10 M j hj).filter fun i ↦ s₁ ≤ i.val).card
  let A₁ := ((partSet10 M j hj).filter fun i ↦ i.val < s₁).card
  let B₀ := ((partSet01 M j hj).filter fun i ↦ s₁ ≤ i.val).card
  let B₁ := ((partSet01 M j hj).filter fun i ↦ i.val < s₁).card
  have hpart : ∀ (S : Finset (Fin n)),
      (S.filter fun i ↦ s₁ ≤ i.val).card + (S.filter fun i ↦ i.val < s₁).card = S.card := by
    intro S
    have hd : Disjoint (S.filter fun i ↦ s₁ ≤ i.val) (S.filter fun i ↦ i.val < s₁) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    rw [← Finset.card_union_of_disjoint hd]; congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hi ↦ if h : s₁ ≤ i.val then Or.inl ⟨hi, h⟩ else Or.inr ⟨hi, not_le.mp h⟩⟩
  have hsumA : A₀ + A₁ = k := (hpart _).trans hp10_card
  have hsumB : B₀ + B₁ = k := (hpart _).trans hp01_card
  have hIcc_eq : excessHandoversAt M j hj =
      excessHandoversAtSum M j hj (q : ℤ) + excessHandoversAtSum M j hj ((q : ℤ) + 1) := by
    rw [excessHandoversAt_def]
    let S2 : Finset ℤ := {(q : ℤ), (q : ℤ) + 1}
    have hq0 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
    have hq1 : (q : ℤ) + 1 ≤ (j.val : ℤ) + 1 := by exact_mod_cast hq_lt
    have hsub : S2 ⊆ Finset.Icc (0 : ℤ) ((j.val : ℤ) + 1) := by
      intro x hx; simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
    rw [← Finset.sum_subset hsub (fun s _ hs ↦ by
      rw [excessHandoversAtSum_def]
      have hemp : ((partSet10 M j hj).filter fun i ↦ partialRowSum M i j = s) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
        have heq := (Finset.mem_filter.mp hi).2; rw [hpsum i] at heq
        apply hs; simp only [S2, Finset.mem_insert, Finset.mem_singleton]
        split_ifs at heq <;> [exact Or.inr heq.symm; exact Or.inl heq.symm]
      rw [hemp, Finset.card_empty, Nat.zero_min])]
    exact Finset.sum_pair (by omega : (q : ℤ) ≠ (q : ℤ) + 1)
  have hfilt_ge : ∀ S : Finset (Fin n),
      (S.filter fun i ↦ partialRowSum M i j = (q : ℤ)) = S.filter fun i ↦ s₁ ≤ i.val := by
    intro S; ext i; simp only [Finset.mem_filter, hpsum i]
    split_ifs with hi <;> [exact ⟨fun h ↦ absurd h.2 (by omega), fun h ↦ absurd h.2 (by omega)⟩;
      exact ⟨fun h ↦ ⟨h.1, not_lt.mp hi⟩, fun h ↦ ⟨h.1, by ring⟩⟩]
  have hfilt_lt : ∀ S : Finset (Fin n),
      (S.filter fun i ↦ partialRowSum M i j = (q : ℤ) + 1) = S.filter fun i ↦ i.val < s₁ := by
    intro S; ext i; simp only [Finset.mem_filter, hpsum i]
    split_ifs with hi <;> [exact ⟨fun h ↦ ⟨h.1, hi⟩, fun h ↦ ⟨h.1, rfl⟩⟩;
      exact ⟨fun h ↦ absurd h.2 (by omega), fun h ↦ absurd h.2 hi⟩]
  have hB1 : B₁ = if n - k < s₁ then s₁ + k - n else 0 := by
    dsimp [B₁]
    by_cases hwrap : n - k < s₁
    · rw [ite_eq_left hwrap, show ((partSet01 M j hj).filter fun i ↦ i.val < s₁) =
          Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < s₁ + k - n from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp01,
          cyclicMatrix_eq_one_iff_interval hk_lt]
        change (if s₁ + k ≤ n then s₁ ≤ i.val ∧ i.val < s₁ + k
          else i.val < s₁ + k - n ∨ s₁ ≤ i.val) ∧ i.val < s₁ ↔ _
        rw [ite_eq_right (by omega : ¬ s₁ + k ≤ n)]; omega,
        card_filter_Ico n 0 (s₁ + k - n) (by omega)]; omega
    · rw [ite_eq_right hwrap, show ((partSet01 M j hj).filter fun i ↦ i.val < s₁) = ∅ from by
        rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
        simp only [Finset.mem_filter, hp01, cyclicMatrix_eq_one_iff_interval hk_lt] at hi
        change (if s₁ + k ≤ n then s₁ ≤ i.val ∧ i.val < s₁ + k
          else i.val < s₁ + k - n ∨ s₁ ≤ i.val) ∧ i.val < s₁ at hi
        rw [ite_eq_left (by omega : s₁ + k ≤ n)] at hi; omega, Finset.card_empty]
  have hA1 : A₁ = if s₁ = 0 then 0 else if s₁ < k then s₁ else k := by
    dsimp [A₁]
    by_cases hs10 : s₁ = 0
    · simp [hs10]
    · rw [ite_eq_right hs10]
      rw [mod_eq_ite_of_lt_two_mul (by omega : s₀ + k < 2 * n)] at hs₁_step
      by_cases hs1k : s₁ < k
      · rw [ite_eq_left hs1k]
        have hs0_gt : ¬ s₀ + k < n := fun hlt ↦ by rw [ite_eq_left hlt] at hs₁_step; omega
        have hs1_eq : s₀ + k - n = s₁ := by rw [ite_eq_right hs0_gt] at hs₁_step; exact hs₁_step
        rw [show ((partSet10 M j hj).filter fun i ↦ i.val < s₁) =
            Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < s₁ from by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp10,
            cyclicMatrix_eq_one_iff_interval hk_lt]
          change (if s₀ + k ≤ n then s₀ ≤ i.val ∧ i.val < s₀ + k
            else i.val < s₀ + k - n ∨ s₀ ≤ i.val) ∧ i.val < s₁ ↔ _
          rw [ite_eq_right (by omega : ¬ s₀ + k ≤ n), hs1_eq]; omega,
          card_filter_Ico n 0 s₁ hs₁_lt.le]; omega
      · rw [ite_eq_right hs1k]
        have hs0_lt : s₀ + k < n := by split_ifs at hs₁_step <;> omega
        have hs1_eq : s₀ + k = s₁ := by rw [ite_eq_left hs0_lt] at hs₁_step; exact hs₁_step
        rw [show ((partSet10 M j hj).filter fun i ↦ i.val < s₁) = partSet10 M j hj from by
          ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp, hp10,
            cyclicMatrix_eq_one_iff_interval hk_lt]
          change (if s₀ + k ≤ n then s₀ ≤ i.val ∧ i.val < s₀ + k
            else i.val < s₀ + k - n ∨ s₀ ≤ i.val) → i.val < s₁
          rw [ite_eq_left hs0_lt.le, hs1_eq]; omega, hp10_card]
  rw [hIcc_eq, excessHandoversAtSum_def, excessHandoversAtSum_def, hfilt_ge, hfilt_ge,
    hfilt_lt, hfilt_lt]
  change min A₀ B₀ + min A₁ B₁ = excessWeight n k s₁
  dsimp [excessWeight]
  split_ifs at hA1 <;> split_ifs at hB1 <;> split_ifs <;> omega

private lemma sum_excessWeight {n k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) :
    ∑ m : Fin n, excessWeight n k ((m.val * k) % n) = k * k := by
  have hn : 0 < n := by omega
  set d := Nat.gcd n k; have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n hk1
  set v := n / d; set u := k / d
  have hn_eq : d * v = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hk_eq : d * u = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hu_pos : 0 < u := by
    by_contra hu0; rw [Nat.eq_zero_of_not_pos hu0, mul_zero] at hk_eq; omega
  have huv : 2 * u ≤ v := Nat.le_of_mul_le_mul_left (by
    rw [← mul_assoc, mul_comm d 2, mul_assoc, hk_eq, hn_eq]; exact hk) hd_pos
  let e := gcdCosetEquiv hn hk1
  have hrew : ∑ m : Fin n, excessWeight n k ((m.val * k) % n) =
      ∑ p : Fin d × Fin v, d * excessWeight v u p.2.val := by
    refine Fintype.sum_equiv e _ _ fun m ↦ ?_
    rw [← gcdCosetEquiv_snd hn hk1 m]
    set r := (e m).2.val
    dsimp [excessWeight]
    have h1 : (d * r < k) ↔ (r < u) := by rw [← hk_eq]; exact Nat.mul_lt_mul_left hd_pos
    have h2 : (n - k < d * r) ↔ (v - u < r) := by
      rw [← hn_eq, ← hk_eq, ← Nat.mul_sub_left_distrib]; exact Nat.mul_lt_mul_left hd_pos
    have ht1 : (if d * r < k then k - d * r else 0) = d * (if r < u then u - r else 0) := by
      by_cases hlt : r < u
      · rw [ite_eq_left (h1.mpr hlt), ite_eq_left hlt, Nat.mul_sub_left_distrib, hk_eq]
      · rw [ite_eq_right (mt h1.mp hlt), ite_eq_right hlt, mul_zero]
    have ht2 : (if n - k < d * r then d * r + k - n else 0) =
        d * (if v - u < r then r + u - v else 0) := by
      by_cases hgt : v - u < r
      · rw [ite_eq_left (h2.mpr hgt), ite_eq_left hgt, Nat.mul_sub_left_distrib, mul_add,
          hk_eq, hn_eq]
      · rw [ite_eq_right (mt h2.mp hgt), ite_eq_right hgt, mul_zero]
    rw [ht1, ht2, ← mul_add]
  rw [hrew, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
  have hv_sum : ∑ r : Fin v, excessWeight v u r.val = u * u := by
    have hsum1 : (∑ r : Fin v, if r.val < u then u - r.val else 0) =
        ∑ b ∈ Finset.range u, (u - b) := by
      rw [← Finset.sum_filter (p := fun r : Fin v ↦ r.val < u)]
      exact Finset.sum_bij (fun r _ ↦ r.val)
        (fun _ hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun b hb ↦ ⟨⟨b, lt_of_lt_of_le (Finset.mem_range.mp hb) (by omega)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hb⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hsum2 : (∑ r : Fin v, if v - u < r.val then r.val + u - v else 0) =
        ∑ b ∈ Finset.range u, b := by
      rw [← Finset.sum_filter (p := fun r : Fin v ↦ v - u < r.val)]
      have h0 : ∑ b ∈ Finset.range u, b = ∑ b ∈ Finset.Ico 1 u, b := by
        have hsub : Finset.Ico 1 u ⊆ Finset.range u := fun b hb ↦
          Finset.mem_range.mpr (Finset.mem_Ico.mp hb).2
        exact (Finset.sum_subset hsub fun b hb hb' ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at hb hb'; omega).symm
      rw [h0]
      refine Finset.sum_bij (fun r _ ↦ r.val + u - v)
        (fun r hr ↦ Finset.mem_Ico.mpr
          (by have := (Finset.mem_filter.mp hr).2; have := r.isLt; omega))
        (fun r₁ hr₁ r₂ hr₂ h ↦ Fin.ext (by
          have := (Finset.mem_filter.mp hr₁).2; have := (Finset.mem_filter.mp hr₂).2
          have := r₁.isLt; have := r₂.isLt; omega))
        (fun b hb ↦ ⟨⟨b + v - u, by have := Finset.mem_Ico.mp hb; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only; have := Finset.mem_Ico.mp hb; omega⟩,
          by dsimp only; have := Finset.mem_Ico.mp hb; omega⟩)
        (fun _ _ ↦ rfl)
    have hsplit : ∑ r : Fin v, excessWeight v u r.val =
        (∑ r : Fin v, if r.val < u then u - r.val else 0) +
          (∑ r : Fin v, if v - u < r.val then r.val + u - v else 0) := by
      rw [← Finset.sum_add_distrib]; rfl
    rw [hsplit, hsum1, hsum2, ← Finset.sum_add_distrib]
    calc ∑ b ∈ Finset.range u, (u - b + b)
        = ∑ _b ∈ Finset.range u, u :=
          Finset.sum_congr rfl fun b hb ↦ by have := Finset.mem_range.mp hb; omega
      _ = u * u := by simp
  rw [hv_sum, show d * (d * (u * u)) = (d * u) * (d * u) by ring, hk_eq]

/-- Excess handovers in `(cyclicMatrix n k)ᵀ` equal `k * (k - 1)` when `2 * k ≤ n`. -/
theorem excessHandovers_transpose_cyclicMatrix_of_two_mul_le {n k : ℕ} (hk : 2 * k ≤ n) :
    excessHandovers (cyclicMatrix n k)ᵀ = k * (k - 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [excessHandovers_def, excessHandoversAt_def, excessHandoversAtSum_def]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hn : 0 < n := by omega
    rw [excessHandovers_def]
    have hcongr : ∀ j : Fin n,
        (if hj : j.val + 1 < n then excessHandoversAt (cyclicMatrix n k)ᵀ j hj else 0) =
          if j.val + 1 < n then excessWeight n k (((j.val + 1) * k) % n) else 0 := by
      intro j; split_ifs with hj
      · exact excessHandoversAt_transpose_cyclicMatrix hk1 hk j hj
      · rfl
    rw [Finset.sum_congr rfl fun j _ ↦ hcongr j]
    have hbij : (∑ j : Fin n,
        if j.val + 1 < n then excessWeight n k (((j.val + 1) * k) % n) else 0) +
        excessWeight n k ((0 * k) % n) = ∑ m : Fin n, excessWeight n k ((m.val * k) % n) := by
      rw [← Finset.add_sum_erase Finset.univ (fun m : Fin n ↦ excessWeight n k ((m.val * k) % n))
        (Finset.mem_univ (⟨0, hn⟩ : Fin n)), add_comm]
      congr 1; rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val + 1, (Finset.mem_filter.mp hj).2⟩)
        (fun j _ ↦ Finset.mem_erase.mpr
          ⟨Fin.ext_iff.ne.mpr (Nat.succ_ne_zero j.val), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Nat.succ_inj.mp (congrArg Fin.val h)))
        (fun m hm ↦ by
          have hm' := Finset.mem_erase.mp hm
          have hm0 : 0 < m.val := Nat.pos_of_ne_zero (Fin.ext_iff.ne.mp hm'.1)
          have hmlt := m.isLt
          exact ⟨⟨m.val - 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show m.val - 1 + 1 < n by omega⟩,
            Fin.ext (by simp; omega)⟩)
        (fun _ _ ↦ rfl)
    have hw0 : excessWeight n k ((0 * k) % n) = k := by simp [excessWeight]; omega
    rw [hw0, sum_excessWeight hk1 hk] at hbij
    rw [Nat.mul_sub_left_distrib, mul_one]; omega

/-- Excess handovers in `(cyclicMatrix n k)ᵀ` equal `(n - k) * (n - k - 1)` when
`k ≤ n ≤ 2 * k`. -/
theorem excessHandovers_transpose_cyclicMatrix_of_le_two_mul {n k : ℕ} (hk : k ≤ n)
    (h2k : n ≤ 2 * k) :
    excessHandovers (cyclicMatrix n k)ᵀ = (n - k) * (n - k - 1) := by
  rw [← excessHandovers_dualMatrix (cyclicMatrix n k)ᵀ,
    dualMatrix_transpose_cyclicMatrix_eq_rowPermMatrix hk, excessHandovers_rowPermMatrix]
  exact excessHandovers_transpose_cyclicMatrix_of_two_mul_le (by omega)

/-- For every `k ≤ n`,
`excessHandovers (cyclicMatrix n k)ᵀ = min (k * (k - 1)) ((n - k) * (n - k - 1))`. -/
theorem excessHandovers_transpose_cyclicMatrix {n k : ℕ} (hk : k ≤ n) :
    excessHandovers (cyclicMatrix n k)ᵀ = min (k * (k - 1)) ((n - k) * (n - k - 1)) := by
  by_cases h2k : 2 * k ≤ n
  · rw [excessHandovers_transpose_cyclicMatrix_of_two_mul_le h2k, min_eq_left]
    exact Nat.mul_le_mul (by omega) (by omega)
  · have hge : n ≤ 2 * k := by omega
    rw [excessHandovers_transpose_cyclicMatrix_of_le_two_mul hk hge, min_eq_right]
    exact Nat.mul_le_mul (by omega) (by omega)

/-- Eliminating all excess handovers from `(cyclicMatrix n k)ᵀ` (`k ≤ n`) leaves `k * (n - k + 1)`
bicycle rides. -/
theorem totalRides_sub_excessHandovers_transpose_cyclicMatrix {n k : ℕ} (hk : k ≤ n) :
    totalRides (cyclicMatrix n k)ᵀ - excessHandovers (cyclicMatrix n k)ᵀ = k * (n - k + 1) := by
  by_cases h2k : 2 * k ≤ n
  · rw [totalRides_transpose_cyclicMatrix_of_two_mul_le h2k,
      excessHandovers_transpose_cyclicMatrix_of_two_mul_le h2k]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have h1 : k * (k - 1) ≤ n * k :=
        (Nat.mul_le_mul_left k (Nat.sub_le k 1 |>.trans (by omega))).trans (by rw [mul_comm])
      zify [hk, Nat.pos_of_ne_zero hk0, h1]; ring
  · have hge : n ≤ 2 * k := by omega
    rcases eq_or_lt_of_le hk with rfl | hkn
    · rw [excessHandovers_transpose_cyclicMatrix_of_le_two_mul le_rfl hge, Nat.sub_self,
        zero_mul, Nat.sub_zero]
      have hint := totalRides_transpose_cyclicMatrix_of_le_two_mul_int le_rfl hge
      zify; linarith
    · rw [totalRides_transpose_cyclicMatrix_of_le_two_mul hkn hge,
        excessHandovers_transpose_cyclicMatrix_of_le_two_mul hk hge]
      have hsub : (n - k) * (n - k - 1) ≤ n * (n - k - 1) + 2 * k :=
        Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (Nat.sub_le n k))
      zify [hk, hsub, show 1 ≤ n - k by omega]; ring

/-- Eliminating all excess handovers from `(cyclicMatrix n k)ᵀ` (`k ≤ n`) produces a `k`-optimal
reduced matrix `M'` with `k * (n - k + 1)` total rides and identical position multisets. -/
theorem exists_reduced_transpose_cyclicMatrix {n k : ℕ} (hk : k ≤ n) :
    ∃ M' : Matrix (Fin n) (Fin n) ℤ,
      IsKUniform k M' ∧ IsOptimalKMatrix k M' ∧ IsReduced M' ∧
      totalRides M' = k * (n - k + 1) ∧
      ∀ {vw vc : ℝ}, 0 < vw → vw < vc → ∀ t : ℝ,
        allPositions vw vc M' t = allPositions vw vc (cyclicMatrix n k)ᵀ t ∧
        cyclingPositions vw vc M' t = cyclingPositions vw vc (cyclicMatrix n k)ᵀ t ∧
        walkingPositions vw vc M' t = walkingPositions vw vc (cyclicMatrix n k)ᵀ t := by
  obtain ⟨M', hK', hopt', hred, hsum, hpos⟩ :=
    exists_reduced_of_isOptimalKMatrix (isOptimalKMatrix_transpose_cyclicMatrix hk)
  refine ⟨M', hK', hopt', hred, ?_, hpos⟩
  rw [show totalRides M' = totalRides (cyclicMatrix n k)ᵀ -
      excessHandovers (cyclicMatrix n k)ᵀ by omega]
  exact totalRides_sub_excessHandovers_transpose_cyclicMatrix hk

/-- Any matrix `M'` obtained from `(cyclicMatrix n k)ᵀ` by eliminating `excessHandovers` has
`k * (n - k + 1)` total rides. -/
theorem totalRides_reduced_transpose_cyclicMatrix {n k : ℕ} (hk : k ≤ n)
    {M' : Matrix (Fin n) (Fin n) ℤ}
    (hred : totalRides M' + excessHandovers (cyclicMatrix n k)ᵀ =
      totalRides (cyclicMatrix n k)ᵀ) :
    totalRides M' = k * (n - k + 1) := by
  rw [show totalRides M' = totalRides (cyclicMatrix n k)ᵀ -
      excessHandovers (cyclicMatrix n k)ᵀ by omega]
  exact totalRides_sub_excessHandovers_transpose_cyclicMatrix hk

/-! ### Example 6.3: The `(n, k) = (11, 7)` transpose cyclic matrix and reduced matrix `M'` -/

private def ex63Val (i j : ℕ) : ℤ :=
  match i with
  | 0 => match j with | 0 | 1 | 4 | 5 | 6 | 7 | 10 => 1 | _ => 0
  | 1 => match j with | 0 | 1 | 4 | 5 | 6 | 8 | 9 => 1 | _ => 0
  | 2 => match j with | 0 | 1 | 4 | 5 | 6 | 9 | 10 => 1 | _ => 0
  | 3 => match j with | 0 | 2 | 3 | 4 | 7 | 8 | 9 => 1 | _ => 0
  | 4 => match j with | 0 | 2 | 3 | 4 | 7 | 8 | 9 => 1 | _ => 0
  | 5 => match j with | 0 | 2 | 3 | 6 | 7 | 8 | 10 => 1 | _ => 0
  | 6 => match j with | 0 | 3 | 4 | 5 | 6 | 9 | 10 => 1 | _ => 0
  | 7 => match j with | 1 | 2 | 3 | 6 | 7 | 8 | 10 => 1 | _ => 0
  | 8 => match j with | 1 | 2 | 3 | 5 | 6 | 9 | 10 => 1 | _ => 0
  | 9 => match j with | 1 | 2 | 3 | 5 | 7 | 8 | 10 => 1 | _ => 0
  | 10 => match j with | 1 | 2 | 4 | 5 | 7 | 8 | 9 => 1 | _ => 0
  | _ => 0

/-- Explicit `11 × 11` `7`-optimal reduced matrix `M'` from Example 6.3, matching the
post-reduction ride count `35` of `(cyclicMatrix 11 7)ᵀ`. -/
def example6_3_MPrime : Matrix (Fin 11) (Fin 11) ℤ :=
  Matrix.of fun i j ↦
    match i.val with
    | 0 => match j.val with | 0 | 1 | 4 | 5 | 6 | 7 | 10 => 1 | _ => 0
    | 1 => match j.val with | 0 | 1 | 4 | 5 | 6 | 8 | 9 => 1 | _ => 0
    | 2 => match j.val with | 0 | 1 | 4 | 5 | 6 | 9 | 10 => 1 | _ => 0
    | 3 => match j.val with | 0 | 2 | 3 | 4 | 7 | 8 | 9 => 1 | _ => 0
    | 4 => match j.val with | 0 | 2 | 3 | 4 | 7 | 8 | 9 => 1 | _ => 0
    | 5 => match j.val with | 0 | 2 | 3 | 6 | 7 | 8 | 10 => 1 | _ => 0
    | 6 => match j.val with | 0 | 3 | 4 | 5 | 6 | 9 | 10 => 1 | _ => 0
    | 7 => match j.val with | 1 | 2 | 3 | 6 | 7 | 8 | 10 => 1 | _ => 0
    | 8 => match j.val with | 1 | 2 | 3 | 5 | 6 | 9 | 10 => 1 | _ => 0
    | 9 => match j.val with | 1 | 2 | 3 | 5 | 7 | 8 | 10 => 1 | _ => 0
    | 10 => match j.val with | 1 | 2 | 4 | 5 | 7 | 8 | 9 => 1 | _ => 0
    | _ => 0

/-- Definitional unfolding of `example6_3_MPrime`. -/
theorem example6_3_MPrime_def :
    example6_3_MPrime = Matrix.of fun i j ↦
      match i.val with
      | 0 => match j.val with | 0 | 1 | 4 | 5 | 6 | 7 | 10 => 1 | _ => 0
      | 1 => match j.val with | 0 | 1 | 4 | 5 | 6 | 8 | 9 => 1 | _ => 0
      | 2 => match j.val with | 0 | 1 | 4 | 5 | 6 | 9 | 10 => 1 | _ => 0
      | 3 => match j.val with | 0 | 2 | 3 | 4 | 7 | 8 | 9 => 1 | _ => 0
      | 4 => match j.val with | 0 | 2 | 3 | 4 | 7 | 8 | 9 => 1 | _ => 0
      | 5 => match j.val with | 0 | 2 | 3 | 6 | 7 | 8 | 10 => 1 | _ => 0
      | 6 => match j.val with | 0 | 3 | 4 | 5 | 6 | 9 | 10 => 1 | _ => 0
      | 7 => match j.val with | 1 | 2 | 3 | 6 | 7 | 8 | 10 => 1 | _ => 0
      | 8 => match j.val with | 1 | 2 | 3 | 5 | 6 | 9 | 10 => 1 | _ => 0
      | 9 => match j.val with | 1 | 2 | 3 | 5 | 7 | 8 | 10 => 1 | _ => 0
      | 10 => match j.val with | 1 | 2 | 4 | 5 | 7 | 8 | 9 => 1 | _ => 0
      | _ => 0 := by rfl

private lemma example6_3_MPrime_eq_ex63Val (i j : Fin 11) :
    example6_3_MPrime i j = ex63Val i.val j.val := rfl

private def ex63Psum (i : ℕ) : ℕ → ℤ
  | 0 => ex63Val i 0
  | j + 1 => ex63Psum i j + ex63Val i (j + 1)

private lemma partialRowSum_example6_3_MPrime (i j : Fin 11) :
    partialRowSum example6_3_MPrime i j = ex63Psum i.val j.val := by
  obtain ⟨jv, hjv⟩ := j
  induction jv with
  | zero => exact partialRowSum_zero_eq example6_3_MPrime i
  | succ l ih =>
    have hl : l < 11 := Nat.lt_of_succ_lt hjv
    rw [partialRowSum_step example6_3_MPrime i (j := ⟨l, hl⟩) hjv, ih hl, ex63Psum,
      example6_3_MPrime_eq_ex63Val]

private def allUpTo (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m + 1 => allUpTo p m && p m

private lemma allUpTo_eq_true_iff (p : ℕ → Bool) :
    ∀ m : ℕ, allUpTo p m = true ↔ ∀ k < m, p k = true
  | 0 => by simp [allUpTo]
  | m + 1 => by
    simp only [allUpTo, Bool.and_eq_true, allUpTo_eq_true_iff p m]
    exact ⟨fun ⟨h1, h2⟩ k hk ↦
        (lt_or_eq_of_le (Nat.lt_succ_iff.mp hk)).elim (h1 k) (fun heq ↦ heq ▸ h2),
      fun h ↦ ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h m (Nat.lt_succ_self m)⟩⟩

private def countUpTo (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => countUpTo p m + if p m then 1 else 0

private lemma card_filter_range_eq_countUpTo (p : ℕ → Bool) :
    ∀ m : ℕ, ((Finset.range m).filter fun k ↦ p k = true).card = countUpTo p m
  | 0 => rfl
  | m + 1 => by
    rw [Finset.range_add_one, Finset.filter_insert, countUpTo]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hm ↦ by simp at hm),
        card_filter_range_eq_countUpTo p m]
    · exact card_filter_range_eq_countUpTo p m

private lemma card_filter_fin_eq_countUpTo {m : ℕ} (p : ℕ → Bool) :
    (Finset.univ.filter fun i : Fin m ↦ p i.val = true).card = countUpTo p m := by
  rw [← card_filter_range_eq_countUpTo p m]
  refine Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, rfl⟩)

private def sumUpTo {α : Type*} [AddCommMonoid α] (f : ℕ → α) : ℕ → α
  | 0 => 0
  | m + 1 => sumUpTo f m + f m

private lemma sum_range_eq_sumUpTo {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ m : ℕ, (∑ k ∈ Finset.range m, f k) = sumUpTo f m
  | 0 => by simp [sumUpTo]
  | m + 1 => by
    rw [Finset.range_add_one, Finset.sum_insert (fun h ↦ by simp at h), add_comm,
      sum_range_eq_sumUpTo f m]
    rfl

private lemma sum_fin_eq_sumUpTo {α : Type*} [AddCommMonoid α] {m : ℕ} (f : ℕ → α) :
    (∑ i : Fin m, f i.val) = sumUpTo f m := by
  rw [← sum_range_eq_sumUpTo f m]
  exact Finset.sum_bij (fun i _ ↦ i.val)
    (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma ex63Psum_bounds (i j : Fin 11) :
    0 ≤ ex63Psum i.val j.val ∧ ex63Psum i.val j.val ≤ 11 := by
  have hall : allUpTo (fun r ↦ allUpTo (fun c ↦
      decide (0 ≤ ex63Psum r c ∧ ex63Psum r c ≤ 11)) 11) 11 = true := by decide
  have h1 := (allUpTo_eq_true_iff _ 11).mp hall i.val i.isLt
  exact of_decide_eq_true ((allUpTo_eq_true_iff _ 11).mp h1 j.val j.isLt)

private def ex63RowRides (r : ℕ) : ℕ :=
  (if ex63Val r 0 = 1 then 1 else 0) +
    countUpTo (fun j ↦ decide (ex63Val r j = 0 ∧ ex63Val r (j + 1) = 1)) 10

private lemma ex63RowRides_eq (i : Fin 11) :
    rowRides example6_3_MPrime i = ex63RowRides i.val := by
  have hn : (0 : ℕ) < 11 := by decide
  rw [rowRides_def, dite_eq_left hn, example6_3_MPrime_eq_ex63Val i ⟨0, hn⟩, ex63RowRides,
    ← card_filter_range_eq_countUpTo]
  congr 1
  refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    split_ifs at hj with hlt
    rw [example6_3_MPrime_eq_ex63Val, example6_3_MPrime_eq_ex63Val] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), decide_eq_true hj⟩
  · simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hk
    have hk11 : k + 1 < 11 := by omega
    refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    dsimp only
    rw [dite_eq_left hk11, example6_3_MPrime_eq_ex63Val, example6_3_MPrime_eq_ex63Val]
    exact hk.2

/-- Per-traveller ride counts in `(cyclicMatrix 11 7)ᵀ`: travellers `4, 5, 6` have `5` rides and
all other travellers have `4` rides. -/
theorem example6_3_transpose_rowRides (i : Fin 11) :
    rowRides (cyclicMatrix 11 7)ᵀ i = if 4 ≤ i.val ∧ i.val ≤ 6 then 5 else 4 := by
  simpa using rowRides_transpose_cyclicMatrix_of_le_two_mul (n := 11) (k := 7) (by omega)
    (by omega) i

/-- Total bicycle rides in `(cyclicMatrix 11 7)ᵀ` equal `47`. -/
theorem example6_3_transpose_totalRides : totalRides (cyclicMatrix 11 7)ᵀ = 47 := by
  simpa using totalRides_transpose_cyclicMatrix_of_le_two_mul (n := 11) (k := 7) (by omega)
    (by omega)

/-- Excess handovers in `(cyclicMatrix 11 7)ᵀ` equal `12`. -/
theorem example6_3_transpose_excessHandovers : excessHandovers (cyclicMatrix 11 7)ᵀ = 12 := by
  simpa using excessHandovers_transpose_cyclicMatrix_of_le_two_mul (n := 11) (k := 7) (by omega)
    (by omega)

/-- Eliminating all `12` excess handovers from `(cyclicMatrix 11 7)ᵀ` leaves `35` bicycle rides. -/
theorem example6_3_transpose_postReduction :
    totalRides (cyclicMatrix 11 7)ᵀ - excessHandovers (cyclicMatrix 11 7)ᵀ = 35 := by
  simpa using totalRides_sub_excessHandovers_transpose_cyclicMatrix (n := 11) (k := 7) (by omega)

/-- `example6_3_MPrime` is `7`-uniform. -/
theorem example6_3_MPrime_isKUniform : IsKUniform 7 example6_3_MPrime := by
  have hbin_all : allUpTo (fun r ↦ allUpTo (fun c ↦
      decide (ex63Val r c = 0 ∨ ex63Val r c = 1)) 11) 11 = true := by decide
  have hr_all : allUpTo (fun r ↦ decide (sumUpTo (ex63Val r) 11 = 7)) 11 = true := by decide
  have hc_all : allUpTo (fun c ↦ decide (sumUpTo (fun r ↦ ex63Val r c) 11 = 7)) 11 = true := by
    decide
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [example6_3_MPrime_eq_ex63Val]
    have h1 := (allUpTo_eq_true_iff _ 11).mp hbin_all i.val i.isLt
    exact of_decide_eq_true ((allUpTo_eq_true_iff _ 11).mp h1 j.val j.isLt)
  · simp_rw [example6_3_MPrime_eq_ex63Val]
    rw [sum_fin_eq_sumUpTo (ex63Val i.val)]
    exact of_decide_eq_true ((allUpTo_eq_true_iff _ 11).mp hr_all i.val i.isLt)
  · simp_rw [example6_3_MPrime_eq_ex63Val]
    rw [sum_fin_eq_sumUpTo (fun r ↦ ex63Val r j.val)]
    exact of_decide_eq_true ((allUpTo_eq_true_iff _ 11).mp hc_all j.val j.isLt)

/-- `example6_3_MPrime` is `7`-optimal. -/
theorem example6_3_MPrime_isOptimalKMatrix : IsOptimalKMatrix 7 example6_3_MPrime := by
  have hK := example6_3_MPrime_isKUniform
  refine (isOptimalKMatrix_iff_exists_optimalAssignment_of_le (by omega)).mpr ⟨hK, fun j hj ↦ ?_⟩
  rw [exists_optimalAssignment_iff_forall_card_le hK.isColKUniform hj]
  have hcheck : allUpTo (fun c ↦ allUpTo (fun s ↦ decide (
      countUpTo (fun r ↦ decide (ex63Val r c = 0 ∧ ex63Val r (c + 1) = 1 ∧
        (s : ℤ) ≤ ex63Psum r c)) 11 ≤
      countUpTo (fun r ↦ decide (ex63Val r c = 1 ∧ ex63Val r (c + 1) = 0 ∧
        (s : ℤ) ≤ ex63Psum r c)) 11)) 12) 10 = true := by decide
  intro s
  by_cases hs0 : s ≤ 0
  · have hall01 : ((partSet01 example6_3_MPrime j hj).filter
        fun i ↦ s ≤ partialRowSum example6_3_MPrime i j) = partSet01 example6_3_MPrime j hj :=
      Finset.filter_eq_self.mpr fun i _ ↦ by
        rw [partialRowSum_example6_3_MPrime]; exact le_trans hs0 (ex63Psum_bounds i j).1
    have hall10 : ((partSet10 example6_3_MPrime j hj).filter
        fun i ↦ s ≤ partialRowSum example6_3_MPrime i j) = partSet10 example6_3_MPrime j hj :=
      Finset.filter_eq_self.mpr fun i _ ↦ by
        rw [partialRowSum_example6_3_MPrime]; exact le_trans hs0 (ex63Psum_bounds i j).1
    rw [hall01, hall10, card_partSet10_eq_card_partSet01 hK.isColKUniform j hj]
  · by_cases hs11 : 11 < s
    · have hemp : ((partSet01 example6_3_MPrime j hj).filter
          fun i ↦ s ≤ partialRowSum example6_3_MPrime i j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
        rw [Finset.mem_filter, partialRowSum_example6_3_MPrime] at hi
        linarith [(ex63Psum_bounds i j).2]
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have h0 : (0 : ℤ) < s := not_le.mp hs0; have h11 : s ≤ 11 := not_lt.mp hs11
      set sn : ℕ := s.toNat
      have hsn_lt : sn < 12 := by omega
      have hsn : (sn : ℤ) = s := by omega
      let p01 : ℕ → Bool := fun r ↦
        decide (ex63Val r j.val = 0 ∧ ex63Val r (j.val + 1) = 1 ∧ (sn : ℤ) ≤ ex63Psum r j.val)
      let p10 : ℕ → Bool := fun r ↦
        decide (ex63Val r j.val = 1 ∧ ex63Val r (j.val + 1) = 0 ∧ (sn : ℤ) ≤ ex63Psum r j.val)
      have h01 : ((partSet01 example6_3_MPrime j hj).filter
          fun i ↦ s ≤ partialRowSum example6_3_MPrime i j) =
          Finset.univ.filter fun i : Fin 11 ↦ p01 i.val = true := by
        ext i; simp only [p01, Finset.mem_filter, Finset.mem_univ, true_and, mem_partSet01,
          partialRowSum_example6_3_MPrime, hsn, example6_3_MPrime_eq_ex63Val, decide_eq_true_eq,
          and_assoc]
      have h10 : ((partSet10 example6_3_MPrime j hj).filter
          fun i ↦ s ≤ partialRowSum example6_3_MPrime i j) =
          Finset.univ.filter fun i : Fin 11 ↦ p10 i.val = true := by
        ext i; simp only [p10, Finset.mem_filter, Finset.mem_univ, true_and, mem_partSet10,
          partialRowSum_example6_3_MPrime, hsn, example6_3_MPrime_eq_ex63Val, decide_eq_true_eq,
          and_assoc]
      rw [h01, h10, card_filter_fin_eq_countUpTo p01, card_filter_fin_eq_countUpTo p10]
      have hj10 : j.val < 10 := by omega
      have h1 := (allUpTo_eq_true_iff _ 10).mp hcheck j.val hj10
      exact of_decide_eq_true ((allUpTo_eq_true_iff _ 12).mp h1 sn hsn_lt)

/-- `example6_3_MPrime` is reduced (zero excess handovers). -/
theorem example6_3_MPrime_isReduced : IsReduced example6_3_MPrime := by
  rw [isReduced_iff_forall_ne example6_3_MPrime_isKUniform.1]
  have hcheck : allUpTo (fun c ↦ allUpTo (fun r₁ ↦ allUpTo (fun r₂ ↦ decide (
      ex63Val r₁ c = 1 → ex63Val r₁ (c + 1) = 0 →
      ex63Val r₂ c = 0 → ex63Val r₂ (c + 1) = 1 →
      ex63Psum r₁ c ≠ ex63Psum r₂ c)) 11) 11) 10 = true := by decide
  intro j hj i₁ hi₁ i₂ hi₂
  rw [mem_partSet10, example6_3_MPrime_eq_ex63Val, example6_3_MPrime_eq_ex63Val] at hi₁
  rw [mem_partSet01, example6_3_MPrime_eq_ex63Val, example6_3_MPrime_eq_ex63Val] at hi₂
  rw [partialRowSum_example6_3_MPrime, partialRowSum_example6_3_MPrime]
  have hj10 : j.val < 10 := by omega
  have h1 := (allUpTo_eq_true_iff _ 10).mp hcheck j.val hj10
  have h2 := (allUpTo_eq_true_iff _ 11).mp h1 i₁.val i₁.isLt
  have h3 := of_decide_eq_true ((allUpTo_eq_true_iff _ 11).mp h2 i₂.val i₂.isLt)
  exact h3 hi₁.1 hi₁.2 hi₂.1 hi₂.2

/-- Traveller `5` has `4` cycle rides in `example6_3_MPrime`. -/
theorem example6_3_MPrime_rowRides_five : rowRides example6_3_MPrime 5 = 4 := by
  rw [ex63RowRides_eq]; decide

/-- Traveller `9` has `4` cycle rides in `example6_3_MPrime`. -/
theorem example6_3_MPrime_rowRides_nine : rowRides example6_3_MPrime 9 = 4 := by
  rw [ex63RowRides_eq]; decide

/-- Every traveller other than `5` and `9` has `3` cycle rides in `example6_3_MPrime`. -/
theorem example6_3_MPrime_rowRides_other (i : Fin 11) (h5 : i ≠ 5) (h9 : i ≠ 9) :
    rowRides example6_3_MPrime i = 3 := by
  rw [ex63RowRides_eq]
  have hall : allUpTo (fun r ↦ decide (r = 5 ∨ r = 9 ∨ ex63RowRides r = 3)) 11 = true := by
    decide
  rcases of_decide_eq_true ((allUpTo_eq_true_iff _ 11).mp hall i.val i.isLt) with h | h | h
  · exact absurd (Fin.ext h) h5
  · exact absurd (Fin.ext h) h9
  · exact h

/-- Total number of bicycle rides in `example6_3_MPrime` is `35`. -/
theorem example6_3_MPrime_totalRides : totalRides example6_3_MPrime = 35 := by
  rw [totalRides_def]; simp_rw [ex63RowRides_eq]
  rw [sum_fin_eq_sumUpTo ex63RowRides]; decide

private def ex63InitVal (r c : ℕ) : ℤ :=
  if (r + 11 - (c * 7) % 11) % 11 < 7 then 1 else 0

private lemma transpose_cyclicMatrix_eq_ex63InitVal (r c : Fin 11) :
    (cyclicMatrix 11 7)ᵀ r c = ex63InitVal r.val c.val := by
  rw [Matrix.transpose_apply, ex63InitVal]
  rcases isBinaryMatrix_cyclicMatrix 11 7 c r with h0 | h1
  · have hnot : ¬ (r.val + 11 - (c.val * 7) % 11) % 11 < 7 := by
      rw [← cyclicMatrix_eq_one_iff_mod_sub (by omega) c r, h0]; decide
    simp only [h0, hnot, ↓reduceIte]
  · have hlt : (r.val + 11 - (c.val * 7) % 11) % 11 < 7 :=
      (cyclicMatrix_eq_one_iff_mod_sub (by omega) c r).mp h1
    simp only [h1, hlt, ↓reduceIte]

private def ex63SwapVal (f : ℕ → ℕ → ℤ) (j i₁ i₂ r c : ℕ) : ℤ :=
  if c ≤ j then f r c
  else if r = i₁ then f i₂ c
  else if r = i₂ then f i₁ c
  else f r c

private def ex63PsumOf (f : ℕ → ℕ → ℤ) (r : ℕ) : ℕ → ℤ
  | 0 => f r 0
  | c + 1 => ex63PsumOf f r c + f r (c + 1)

private lemma partialRowSum_eq_ex63PsumOf {M : Matrix (Fin 11) (Fin 11) ℤ} {f : ℕ → ℕ → ℤ}
    (hf : ∀ r c : Fin 11, M r c = f r.val c.val) (r c : Fin 11) :
    partialRowSum M r c = ex63PsumOf f r.val c.val := by
  obtain ⟨cv, hcv⟩ := c
  induction cv with
  | zero => exact (partialRowSum_zero_eq M r).trans (hf r ⟨0, hcv⟩)
  | succ l ih =>
    have hl : l < 11 := Nat.lt_of_succ_lt hcv
    rw [partialRowSum_step M r (j := ⟨l, hl⟩) hcv, ih hl, ex63PsumOf, hf r ⟨l + 1, hcv⟩]

private lemma handoverSwap_eq_ex63SwapVal {M : Matrix (Fin 11) (Fin 11) ℤ} {f : ℕ → ℕ → ℤ}
    (hf : ∀ r c : Fin 11, M r c = f r.val c.val) (j i₁ i₂ r c : Fin 11) :
    handoverSwap M j i₁ i₂ r c = ex63SwapVal f j.val i₁.val i₂.val r.val c.val := by
  rw [handoverSwap_apply, ex63SwapVal]
  by_cases hle : c ≤ j
  · have hle_val : c.val ≤ j.val := hle
    simp only [hle, hle_val, ↓reduceIte, hf]
  · have hle_val : ¬ c.val ≤ j.val := hle
    simp only [hle, hle_val, ↓reduceIte]
    by_cases hr1 : r = i₁
    · subst hr1; simp [Equiv.swap_apply_left, hf]
    · have hr1_val : r.val ≠ i₁.val := Fin.val_ne_of_ne hr1
      simp only [hr1_val, ↓reduceIte]
      by_cases hr2 : r = i₂
      · subst hr2; simp [Equiv.swap_apply_right, hf]
      · have hr2_val : r.val ≠ i₂.val := Fin.val_ne_of_ne hr2
        simp only [hr2_val, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hr1 hr2, hf]

private def ex63Swaps : List (ℕ × ℕ × ℕ) :=
  [(1, 10, 6), (2, 7, 0), (2, 8, 1), (2, 9, 2), (3, 3, 7), (3, 4, 8),
   (4, 2, 5), (4, 6, 7), (5, 0, 3), (5, 1, 4), (5, 2, 9), (7, 4, 2),
   (7, 5, 6), (7, 7, 8), (8, 3, 0), (8, 5, 10)]

private def ex63SwapsValid : List (ℕ × ℕ × ℕ) → (ℕ → ℕ → ℤ) → Bool
  | [], _ => true
  | (j, i₁, i₂) :: rest, f =>
    decide (j < 11 ∧ i₁ < 11 ∧ i₂ < 11 ∧ ex63PsumOf f i₁ j = ex63PsumOf f i₂ j) &&
      ex63SwapsValid rest (ex63SwapVal f j i₁ i₂)

private def ex63FoldSwaps : List (ℕ × ℕ × ℕ) → (ℕ → ℕ → ℤ) → ℕ → ℕ → ℤ
  | [], f => f
  | (j, i₁, i₂) :: rest, f => ex63FoldSwaps rest (ex63SwapVal f j i₁ i₂)

private lemma exists_matrix_of_ex63SwapsValid :
    ∀ (steps : List (ℕ × ℕ × ℕ)) (f : ℕ → ℕ → ℤ) (M : Matrix (Fin 11) (Fin 11) ℤ),
      IsBinaryMatrix M →
      (∀ r c : Fin 11, M r c = f r.val c.val) →
      ex63SwapsValid steps f = true →
      ∃ M' : Matrix (Fin 11) (Fin 11) ℤ,
        (∀ r c : Fin 11, M' r c = ex63FoldSwaps steps f r.val c.val) ∧
        ∀ {vw vc : ℝ}, 0 < vw → 0 < vc → ∀ t : ℝ,
          allPositions vw vc M' t = allPositions vw vc M t ∧
          cyclingPositions vw vc M' t = cyclingPositions vw vc M t ∧
          walkingPositions vw vc M' t = walkingPositions vw vc M t
  | [], _, M, _, hf, _ => ⟨M, hf, fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
  | (jv, i₁v, i₂v) :: rest, f, M, hbin, hf, hval => by
    simp only [ex63SwapsValid, Bool.and_eq_true, decide_eq_true_eq] at hval
    obtain ⟨⟨hj, hi₁, hi₂, hpsum⟩, hrest⟩ := hval
    let j : Fin 11 := ⟨jv, hj⟩
    let i₁ : Fin 11 := ⟨i₁v, hi₁⟩
    let i₂ : Fin 11 := ⟨i₂v, hi₂⟩
    have hsum : partialRowSum M i₁ j = partialRowSum M i₂ j := by
      rw [partialRowSum_eq_ex63PsumOf hf i₁ j, partialRowSum_eq_ex63PsumOf hf i₂ j]
      exact hpsum
    obtain ⟨M', hf', hpos'⟩ := exists_matrix_of_ex63SwapsValid rest
      (ex63SwapVal f jv i₁v i₂v) (handoverSwap M j i₁ i₂) (hbin.handoverSwap j i₁ i₂)
      (fun r c ↦ handoverSwap_eq_ex63SwapVal hf j i₁ i₂ r c) hrest
    refine ⟨M', hf', fun hvw hvc t ↦ ?_⟩
    obtain ⟨ha, hc, hw⟩ := hpos' hvw hvc t
    exact ⟨ha.trans (handoverSwap_travellerPos_multiset hvw hvc hbin hsum t),
      hc.trans (handoverSwap_cyclingPositions hvw hvc hbin hsum t),
      hw.trans (handoverSwap_walkingPositions hvw hvc hbin hsum t)⟩

/-- `example6_3_MPrime` has the exact same continuous-time overall, cycling, and walking traveller
position multisets as `(cyclicMatrix 11 7)ᵀ` at every instant `t : ℝ`. -/
theorem example6_3_MPrime_positions_eq {vw vc : ℝ} (hvw : 0 < vw) (hvc : vw < vc) (t : ℝ) :
    allPositions vw vc example6_3_MPrime t = allPositions vw vc (cyclicMatrix 11 7)ᵀ t ∧
    cyclingPositions vw vc example6_3_MPrime t = cyclingPositions vw vc (cyclicMatrix 11 7)ᵀ t ∧
    walkingPositions vw vc example6_3_MPrime t = walkingPositions vw vc (cyclicMatrix 11 7)ᵀ t := by
  have hvalid : ex63SwapsValid ex63Swaps ex63InitVal = true := by decide
  have hfinal : allUpTo (fun r ↦ allUpTo (fun c ↦
      decide (ex63FoldSwaps ex63Swaps ex63InitVal r c = ex63Val r c)) 11) 11 = true := by decide
  obtain ⟨M', hf', hpos'⟩ := exists_matrix_of_ex63SwapsValid ex63Swaps ex63InitVal
    (cyclicMatrix 11 7)ᵀ (isBinaryMatrix_cyclicMatrix 11 7).transpose
    transpose_cyclicMatrix_eq_ex63InitVal hvalid
  have hM' : M' = example6_3_MPrime := by
    ext r c
    rw [hf' r c, example6_3_MPrime_eq_ex63Val r c]
    have h1 := (allUpTo_eq_true_iff _ 11).mp hfinal r.val r.isLt
    exact of_decide_eq_true ((allUpTo_eq_true_iff _ 11).mp h1 c.val c.isLt)
  rw [← hM']
  exact hpos' hvw (lt_trans hvw hvc) t

end Papers.arxiv_2104_08905
