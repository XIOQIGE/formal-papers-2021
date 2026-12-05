module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiyun Guo and Yuqin Zhang, "Optimal conditions for (L_1;L_2) to be forcibly bigraphic",
arXiv:2104.13068 (2021), https://arxiv.org/abs/2104.13068. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_13068.Basic

import PaperLib.Data.Fin.DescendingSort

/-!
# Optimal Conditions and Characterization for Forcibly Bigraphic Interval Pairs

This module formalizes the main theorems and separating examples for forcibly bigraphic
degree-interval pairs `([a_i, b_i]_{i < m}; [c_j, d_j]_{j < n})` on `SimpleGraph`:

1. **Optimal sufficient conditions (`isForciblyBigraphic_of_antitone_right_sum_le_sum_min`,
   `isForciblyBigraphic_of_antitone_left_sum_le_sum_min`, `theorem_1_3`)**:
   sharp one-sided generalizations showing that antitonicity and the Gale--Ryser prefix-sum
   condition on either the right upper bounds `d` against `a` or the left upper bounds `b` against
   `c` already force every proper pair `(p, q)` in the intervals to be bigraphic, together with
   the paper's two-sided Theorem 1.3 statement.
2. **Counterexample 1 (`counterexample_one`)**:
   a non-degenerate degree-interval pair `([2, 3], [1, 2]; [1, 2], [0, 1])` that is forcibly
   bigraphic even though the left-side prefix-sum sufficient condition fails for both `k = 1` and
   `k = 2`.
3. **Optimal necessary conditions (`sum_le_sum_min_add_abs_of_isForciblyBigraphic`)**:
   under interval nonemptiness (`a i ≤ b i`, `c j ≤ d j`) and sum-overlap
   (`∑ i, a i ≤ ∑ j, d j`, `∑ j, c j ≤ ∑ i, b i`), forcible bigraphicity implies both
   conjugate-sum prefix bounds up to the total-sum discrepancies `|∑ b - ∑ c|` and `|∑ d - ∑ a|`.
4. **Counterexample 2 (`counterexample_two`)**:
   a degree-interval pair `([1, 3], [2, 3]; [1, 2], [0, 2])` satisfying both discrepancy-shifted
   necessary inequalities while failing to be forcibly bigraphic at `(p, q) = ((1, 3), (2, 2))`.
5. **Characterization under extremal sum equality (`isForciblyBigraphic_iff_of_sum_eq`)**:
   when `a i ≤ b i`, `c j ≤ d j`, `b` and `d` are antitone, `∑ j, d j = ∑ i, a i`, and
   `∑ j, c j = ∑ i, b i`, forcible bigraphicity is equivalent to the pair of prefix-sum
   inequalities.
6. **Non-vacuity and intended-domain witnesses**:
   concrete joint satisfiability witnesses for the sufficient conditions
   (`exists_theorem_1_3_joint_witness`), the repaired necessary conditions on strict intervals
   (`exists_theorem_1_4_repaired_witness`), and both positive and negative instances of the
   characterization (`exists_theorem_1_6_joint_witness`, `exists_theorem_1_6_negative_witness`).

## Main declarations

* `Papers.arxiv_2104_13068.isForciblyBigraphic_of_antitone_right_sum_le_sum_min`
* `Papers.arxiv_2104_13068.isForciblyBigraphic_of_antitone_left_sum_le_sum_min`
* `Papers.arxiv_2104_13068.theorem_1_3`
* `Papers.arxiv_2104_13068.counterexample_one`
* `Papers.arxiv_2104_13068.sum_le_sum_min_add_abs_of_isForciblyBigraphic`
* `Papers.arxiv_2104_13068.counterexample_two`
* `Papers.arxiv_2104_13068.isForciblyBigraphic_iff_of_sum_eq`
* `Papers.arxiv_2104_13068.exists_theorem_1_3_joint_witness`
* `Papers.arxiv_2104_13068.exists_theorem_1_4_repaired_witness`
* `Papers.arxiv_2104_13068.exists_theorem_1_6_joint_witness`
* `Papers.arxiv_2104_13068.exists_theorem_1_6_negative_witness`

## Source correspondence

Corresponds to the main results and examples in `main.tex`
(`arXiv:2104.13068`):
* Theorem 1.3 and Section 2 (lines 102–115, 199–229):
  `Papers.arxiv_2104_13068.theorem_1_3` and its sharp one-sided generalizations
  `Papers.arxiv_2104_13068.isForciblyBigraphic_of_antitone_right_sum_le_sum_min`,
  `Papers.arxiv_2104_13068.isForciblyBigraphic_of_antitone_left_sum_le_sum_min`.
* Counterexample 1 (lines 122–128): `Papers.arxiv_2104_13068.counterexample_one`.
* Theorem 1.4 (repaired with explicit interval nonemptiness and sum-overlap hypotheses,
  lines 130–145, 233–417):
  `Papers.arxiv_2104_13068.sum_le_sum_min_add_abs_of_isForciblyBigraphic`.
* Counterexample 2 (lines 155–157): `Papers.arxiv_2104_13068.counterexample_two`.
* Theorem 1.6 (lines 181–191): `Papers.arxiv_2104_13068.isForciblyBigraphic_iff_of_sum_eq`.

## Formalization Notes

Theorem 1.4 in `main.tex` omits the interval nonemptiness
(`a_i ≤ b_i`, `c_j ≤ d_j`) and sum-overlap (`∑ a_i ≤ ∑ d_j`, `∑ c_j ≤ ∑ b_i`) hypotheses
needed to rule out vacuously forcibly bigraphic disjoint interval ranges;
`Papers.arxiv_2104_13068.sum_le_sum_min_add_abs_of_isForciblyBigraphic` supplies the repaired
statement.
-/

public section

namespace Papers.arxiv_2104_13068

open Finset PaperLib.SimpleGraph

/-! ### 1. Optimal sufficient conditions and Counterexample 1 -/

section SufficientConditions

/-- One-sided right sufficient condition for forcible bigraphicity: if `d` is antitone and every
nonempty prefix sum `TauCeti.prefixSum l d` (`1 ≤ l ≤ n`) is at most `∑ i, min (a i) l`, then
the degree-interval pair `([a_i, b_i]; [c_j, d_j])` is forcibly bigraphic. -/
theorem isForciblyBigraphic_of_antitone_right_sum_le_sum_min {m n : ℕ}
    {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (hd : Antitone d)
    (h3 : ∀ l, 1 ≤ l → l ≤ n → TauCeti.prefixSum l d ≤ ∑ i, min (a i) l) :
    IsForciblyBigraphic a b c d := by
  rw [isForciblyBigraphic_iff]
  intro p q hp hq hsum
  let σ : Equiv.Perm (Fin m) := Tuple.sortDesc p
  let τ : Equiv.Perm (Fin n) := Tuple.sortDesc q
  rw [← isBigraphic_comp_perm_left_iff p q σ, ← isBigraphic_comp_perm_right_iff (p ∘ σ) q τ]
  rw [isBigraphic_iff_forall_Icc_sum_le_sum_min (Tuple.antitone_sortDesc q)]
  refine ⟨?_, fun r hr1 hrn ↦ ?_⟩
  · calc ∑ i, (p ∘ σ) i
        = ∑ i, p i := Equiv.sum_comp σ p
      _ = ∑ j, q j := hsum
      _ = ∑ j, (q ∘ τ) j := (Equiv.sum_comp τ q).symm
  · have hq_le_d : TauCeti.prefixSum r (q ∘ τ) ≤ TauCeti.prefixSum r (d ∘ τ) :=
      TauCeti.prefixSum_mono r fun j ↦ (hq (τ j)).2
    have hd_perm : TauCeti.prefixSum r (d ∘ τ) ≤ TauCeti.prefixSum r d := by
      have hle := Tuple.prefixSum_comp_perm_le_prefixSum_descendingSort d τ r
      rwa [Tuple.descendingSort_eq_self_iff_antitone.mpr hd] at hle
    have ha_sum : ∑ i, min (a i) r = ∑ i, min (a (σ i)) r :=
      (Equiv.sum_comp σ (fun i ↦ min (a i) r)).symm
    have ha_le_p : ∑ i, min (a (σ i)) r ≤ ∑ i, min ((p ∘ σ) i) r :=
      sum_le_sum fun i _ ↦ min_le_min_right r (hp (σ i)).1
    exact hq_le_d.trans (hd_perm.trans ((h3 r hr1 hrn).trans (ha_sum ▸ ha_le_p)))

/-- One-sided left sufficient condition for forcible bigraphicity: if `b` is antitone and every
nonempty prefix sum `TauCeti.prefixSum k b` (`1 ≤ k ≤ m`) is at most `∑ j, min (c j) k`, then
the degree-interval pair `([a_i, b_i]; [c_j, d_j])` is forcibly bigraphic. -/
theorem isForciblyBigraphic_of_antitone_left_sum_le_sum_min {m n : ℕ}
    {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (hb : Antitone b)
    (h2 : ∀ k, 1 ≤ k → k ≤ m → TauCeti.prefixSum k b ≤ ∑ j, min (c j) k) :
    IsForciblyBigraphic a b c d :=
  (isForciblyBigraphic_swap_iff a b c d).mpr
    (isForciblyBigraphic_of_antitone_right_sum_le_sum_min hb h2)

/-- Theorem 1.3 (Guo--Zhang): if `b` and `d` are nonincreasing and inequalities (2) and (3) hold,
then `([a_i, b_i]; [c_j, d_j])` is forcibly bigraphic. As Section 2 of the paper proves, the
right-hand condition (3) with `Antitone d` already suffices (and symmetrically (2) with
`Antitone b`). -/
theorem theorem_1_3 {m n : ℕ} {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (_hab : ∀ i, a i ≤ b i) (_hcd : ∀ j, c j ≤ d j)
    (_hb : Antitone b) (hd : Antitone d)
    (_h2 : ∀ k, 1 ≤ k → k ≤ m → TauCeti.prefixSum k b ≤ ∑ j, min (c j) k)
    (h3 : ∀ l, 1 ≤ l → l ≤ n → TauCeti.prefixSum l d ≤ ∑ i, min (a i) l) :
    IsForciblyBigraphic a b c d :=
  isForciblyBigraphic_of_antitone_right_sum_le_sum_min hd h3

/-- Separating counterexample to the converse of the joint sufficient condition: the pair
`([2, 3], [1, 2]; [1, 2], [0, 1])` has antitone upper bounds and is forcibly bigraphic, while the
left prefix-sum inequality fails at both `k = 1` and `k = 2`. -/
theorem counterexample_one :
    let a : Fin 2 → ℕ := ![2, 1]
    let b : Fin 2 → ℕ := ![3, 2]
    let c : Fin 2 → ℕ := ![1, 0]
    let d : Fin 2 → ℕ := ![2, 1]
    (∀ i, a i ≤ b i) ∧ (∀ j, c j ≤ d j) ∧ Antitone b ∧ Antitone d ∧
      IsForciblyBigraphic a b c d ∧
      ¬ (TauCeti.prefixSum 1 b ≤ ∑ j, min (c j) 1) ∧
      ¬ (TauCeti.prefixSum 2 b ≤ ∑ j, min (c j) 2) := by
  dsimp only
  have hab : ∀ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i ≤ (![3, 2] : Fin 2 → ℕ) i := by decide
  have hcd : ∀ j : Fin 2, (![1, 0] : Fin 2 → ℕ) j ≤ (![2, 1] : Fin 2 → ℕ) j := by decide
  have hb : Antitone (![3, 2] : Fin 2 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hd : Antitone (![2, 1] : Fin 2 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hfb : IsForciblyBigraphic (![2, 1] : Fin 2 → ℕ) ![3, 2] ![1, 0] ![2, 1] := by
    refine isForciblyBigraphic_of_antitone_right_sum_le_sum_min hd fun l hl1 hl2 ↦ ?_
    interval_cases l <;> simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two]
  refine ⟨hab, hcd, hb, hd, hfb, ?_, ?_⟩ <;>
    simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two]

end SufficientConditions

/-! ### 2. Optimal necessary conditions and Counterexample 2 -/

section NecessaryConditions

/-- Optimal necessary conditions for forcible bigraphicity: given `a i ≤ b i`, `c j ≤ d j`,
`∑ i, a i ≤ ∑ j, d j`, and `∑ j, c j ≤ ∑ i, b i`, if `([a_i, b_i]; [c_j, d_j])` is forcibly
bigraphic, then every nonempty prefix sum of `b` (resp. `d`) is bounded by the conjugate min-sum
of `c` (resp. `a`) plus the total-sum discrepancy `|∑ b - ∑ c|` (resp. `|∑ d - ∑ a|`). -/
theorem sum_le_sum_min_add_abs_of_isForciblyBigraphic {m n : ℕ}
    {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j)
    (had_sum : ∑ i, a i ≤ ∑ j, d j) (hcb_sum : ∑ j, c j ≤ ∑ i, b i)
    (hfb : IsForciblyBigraphic a b c d) :
    (∀ k, 1 ≤ k → k ≤ m →
      ((TauCeti.prefixSum k b : ℕ) : ℤ) ≤
        (∑ j, (min (c j) k : ℤ)) + |(∑ i, (b i : ℤ)) - ∑ j, (c j : ℤ)|) ∧
    (∀ l, 1 ≤ l → l ≤ n →
      ((TauCeti.prefixSum l d : ℕ) : ℤ) ≤
        (∑ i, (min (a i) l : ℤ)) + |(∑ j, (d j : ℤ)) - ∑ i, (a i : ℤ)|) := by
  obtain ⟨p, q, hp, hq, hsum⟩ := exists_proper_pair_of_sum_le hab hcd had_sum hcb_sum
  have hbig : IsBigraphic p q := (isForciblyBigraphic_iff a b c d).mp hfb p q hp hq hsum
  exact ⟨fun k _ _ ↦ prefixSum_le_sum_min_add_abs_left_of_isBigraphic hp hq hbig k,
    fun l _ _ ↦ prefixSum_le_sum_min_add_abs_right_of_isBigraphic hp hq hbig l⟩

/-- Separating counterexample showing that the discrepancy-shifted necessary conditions are not
sufficient: `([1, 3], [2, 3]; [1, 2], [0, 2])` satisfies interval nonemptiness, antitone upper
bounds, and both discrepancy-shifted prefix inequalities, yet `(p, q) = ((1, 3), (2, 2))` is a
non-bigraphic proper pair. -/
theorem counterexample_two :
    let a : Fin 2 → ℕ := ![1, 2]
    let b : Fin 2 → ℕ := ![3, 3]
    let c : Fin 2 → ℕ := ![1, 0]
    let d : Fin 2 → ℕ := ![2, 2]
    (∀ i, a i ≤ b i) ∧ (∀ j, c j ≤ d j) ∧ Antitone b ∧ Antitone d ∧
      (∀ k, 1 ≤ k → k ≤ 2 →
        ((TauCeti.prefixSum k b : ℕ) : ℤ) ≤
          (∑ j, (min (c j) k : ℤ)) + |(∑ i, (b i : ℤ)) - ∑ j, (c j : ℤ)|) ∧
      (∀ l, 1 ≤ l → l ≤ 2 →
        ((TauCeti.prefixSum l d : ℕ) : ℤ) ≤
          (∑ i, (min (a i) l : ℤ)) + |(∑ j, (d j : ℤ)) - ∑ i, (a i : ℤ)|) ∧
      ¬ IsForciblyBigraphic a b c d := by
  dsimp only
  have hab : ∀ i : Fin 2, (![1, 2] : Fin 2 → ℕ) i ≤ (![3, 3] : Fin 2 → ℕ) i := by decide
  have hcd : ∀ j : Fin 2, (![1, 0] : Fin 2 → ℕ) j ≤ (![2, 2] : Fin 2 → ℕ) j := by decide
  have hb : Antitone (![3, 3] : Fin 2 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hd : Antitone (![2, 2] : Fin 2 → ℕ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have h4 : ∀ k, 1 ≤ k → k ≤ 2 →
      ((TauCeti.prefixSum k (![3, 3] : Fin 2 → ℕ) : ℕ) : ℤ) ≤
        (∑ j, (min ((![1, 0] : Fin 2 → ℕ) j) k : ℤ)) +
          |(∑ i, ((![3, 3] : Fin 2 → ℕ) i : ℤ)) - ∑ j, ((![1, 0] : Fin 2 → ℕ) j : ℤ)| := by
    intro k hk1 hk2
    interval_cases k <;>
      simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two]
  have h5 : ∀ l, 1 ≤ l → l ≤ 2 →
      ((TauCeti.prefixSum l (![2, 2] : Fin 2 → ℕ) : ℕ) : ℤ) ≤
        (∑ i, (min ((![1, 2] : Fin 2 → ℕ) i) l : ℤ)) +
          |(∑ j, ((![2, 2] : Fin 2 → ℕ) j : ℤ)) - ∑ i, ((![1, 2] : Fin 2 → ℕ) i : ℤ)| := by
    intro l hl1 hl2
    interval_cases l <;>
      simp [TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_two]
  refine ⟨hab, hcd, hb, hd, h4, h5, ?_⟩
  intro hfb
  let p : Fin 2 → ℕ := ![1, 3]
  let q : Fin 2 → ℕ := ![2, 2]
  have hp : ∀ i, (![1, 2] : Fin 2 → ℕ) i ≤ p i ∧ p i ≤ (![3, 3] : Fin 2 → ℕ) i := by decide
  have hq : ∀ j, (![1, 0] : Fin 2 → ℕ) j ≤ q j ∧ q j ≤ (![2, 2] : Fin 2 → ℕ) j := by decide
  have hsum : ∑ i, p i = ∑ j, q j := by decide
  have hbig : IsBigraphic p q :=
    (isForciblyBigraphic_iff ![1, 2] ![3, 3] ![1, 0] ![2, 2]).mp hfb p q hp hq hsum
  have hle : p 1 ≤ 2 := hbig.le_right_card 1
  simp [p] at hle

end NecessaryConditions

/-! ### 3. Characterization under extremal sum equality -/

section Characterization

/-- Characterization of forcibly bigraphic degree-interval pairs under matching extremal sums:
if `a i ≤ b i`, `c j ≤ d j`, `b` and `d` are antitone, `∑ j, d j = ∑ i, a i`, and
`∑ j, c j = ∑ i, b i`, then `([a_i, b_i]; [c_j, d_j])` is forcibly bigraphic if and only if
every nonempty prefix sum of `b` is at most `∑ j, min (c j) k` and every nonempty prefix sum of
`d` is at most `∑ i, min (a i) k`. -/
theorem isForciblyBigraphic_iff_of_sum_eq {m n : ℕ}
    {a b : Fin m → ℕ} {c d : Fin n → ℕ}
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j)
    (hb : Antitone b) (hd : Antitone d)
    (hda : ∑ j, d j = ∑ i, a i) (hcb : ∑ j, c j = ∑ i, b i) :
    IsForciblyBigraphic a b c d ↔
      (∀ k, 1 ≤ k → k ≤ m → TauCeti.prefixSum k b ≤ ∑ j, min (c j) k) ∧
        (∀ k, 1 ≤ k → k ≤ n → TauCeti.prefixSum k d ≤ ∑ i, min (a i) k) := by
  constructor
  · intro hfb
    have hbc : IsBigraphic c b :=
      (isBigraphic_swap_iff b c).mp
        ((isForciblyBigraphic_iff a b c d).mp hfb b c
          (fun i ↦ ⟨hab i, le_rfl⟩) (fun j ↦ ⟨le_rfl, hcd j⟩) hcb.symm)
    have had : IsBigraphic a d :=
      (isForciblyBigraphic_iff a b c d).mp hfb a d
        (fun i ↦ ⟨le_rfl, hab i⟩) (fun j ↦ ⟨hcd j, le_rfl⟩) hda.symm
    exact ⟨((isBigraphic_iff_forall_Icc_sum_le_sum_min hb).mp hbc).2,
      ((isBigraphic_iff_forall_Icc_sum_le_sum_min hd).mp had).2⟩
  · rintro ⟨_, h3⟩
    exact isForciblyBigraphic_of_antitone_right_sum_le_sum_min hd h3

end Characterization

/-! ### 4. Non-vacuity and intended-domain witnesses -/

section Witnesses

/-- Joint intended-domain witness on `Fin 3 × Fin 3` simultaneously satisfying interval
nonemptiness, antitone upper bounds, and both left and right prefix-sum sufficient conditions,
hence forcible bigraphicity. -/
theorem exists_theorem_1_3_joint_witness :
    ∃ a b c d : Fin 3 → ℕ,
      (∀ i, a i ≤ b i) ∧ (∀ j, c j ≤ d j) ∧ Antitone b ∧ Antitone d ∧
        (∀ k, 1 ≤ k → k ≤ 3 → TauCeti.prefixSum k b ≤ ∑ j, min (c j) k) ∧
        (∀ l, 1 ≤ l → l ≤ 3 → TauCeti.prefixSum l d ≤ ∑ i, min (a i) l) ∧
        IsForciblyBigraphic a b c d := by
  let u : Fin 3 → ℕ := ![3, 2, 1]
  let v : Fin 3 → ℕ := ![2, 2, 2]
  have hu : Antitone u := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [u]
  have hv : Antitone v := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [v]
  have h2 : ∀ k, 1 ≤ k → k ≤ 3 → TauCeti.prefixSum k u ≤ ∑ j, min (v j) k := by
    intro k hk1 hk3
    interval_cases k <;> simp [u, v, TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_three]
  have h3 : ∀ l, 1 ≤ l → l ≤ 3 → TauCeti.prefixSum l v ≤ ∑ i, min (u i) l := by
    intro l hl1 hl3
    interval_cases l <;> simp [u, v, TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_three]
  exact ⟨u, u, v, v, fun _ ↦ le_rfl, fun _ ↦ le_rfl, hu, hv, h2, h3,
    isForciblyBigraphic_of_antitone_right_sum_le_sum_min hv h3⟩

/-- Non-degenerate strict-interval witness on `Fin 2 × Fin 2` satisfying all hypotheses of the
repaired necessary conditions (`a i < b i`, `c j < d j`, sum overlap, and forcible
bigraphicity). -/
theorem exists_theorem_1_4_repaired_witness :
    ∃ a b c d : Fin 2 → ℕ,
      (∀ i, a i < b i) ∧ (∀ j, c j < d j) ∧ Antitone b ∧ Antitone d ∧
        ∑ i, a i ≤ ∑ j, d j ∧ ∑ j, c j ≤ ∑ i, b i ∧
        IsForciblyBigraphic a b c d := by
  obtain ⟨_, _, hb, hd, hfb, _, _⟩ := counterexample_one
  exact ⟨![2, 1], ![3, 2], ![1, 0], ![2, 1], by decide, by decide, hb, hd,
    by decide, by decide, hfb⟩

/-- Positive intended-domain witness on `Fin 3 × Fin 3` jointly satisfying all six hypotheses of the
extremal-sum characterization and forcible bigraphicity. -/
theorem exists_theorem_1_6_joint_witness :
    ∃ a b c d : Fin 3 → ℕ,
      (∀ i, a i ≤ b i) ∧ (∀ j, c j ≤ d j) ∧ Antitone b ∧ Antitone d ∧
        ∑ j, d j = ∑ i, a i ∧ ∑ j, c j = ∑ i, b i ∧
        IsForciblyBigraphic a b c d := by
  obtain ⟨a, b, c, d, hab, hcd, hb, hd, h2, h3, hfb⟩ := exists_theorem_1_3_joint_witness
  have hbc : ∑ i, b i ≤ ∑ j, c j := by
    have h23 := h2 3 (by omega) le_rfl
    rw [TauCeti.prefixSum_of_le le_rfl] at h23
    exact h23.trans (sum_le_sum fun j _ ↦ min_le_left (c j) 3)
  have hda : ∑ j, d j ≤ ∑ i, a i := by
    have h33 := h3 3 (by omega) le_rfl
    rw [TauCeti.prefixSum_of_le le_rfl] at h33
    exact h33.trans (sum_le_sum fun i _ ↦ min_le_left (a i) 3)
  have hab_sum : ∑ i, a i ≤ ∑ i, b i := sum_le_sum fun i _ ↦ hab i
  have hcd_sum : ∑ j, c j ≤ ∑ j, d j := sum_le_sum fun j _ ↦ hcd j
  exact ⟨a, b, c, d, hab, hcd, hb, hd, by omega, by omega, hfb⟩

/-- Negative intended-domain witness on `Fin 3 × Fin 3` jointly satisfying all six hypotheses of the
extremal-sum characterization while failing forcible bigraphicity. -/
theorem exists_theorem_1_6_negative_witness :
    ∃ a b c d : Fin 3 → ℕ,
      (∀ i, a i ≤ b i) ∧ (∀ j, c j ≤ d j) ∧ Antitone b ∧ Antitone d ∧
        ∑ j, d j = ∑ i, a i ∧ ∑ j, c j = ∑ i, b i ∧
        ¬ IsForciblyBigraphic a b c d := by
  let p : Fin 3 → ℕ := ![3, 1, 1]
  let q : Fin 3 → ℕ := ![3, 2, 0]
  have hp : Antitone p := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [p]
  have hq : Antitone q := fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [q]
  refine ⟨p, p, q, q, fun _ ↦ le_rfl, fun _ ↦ le_rfl, hp, hq, by decide, by decide, ?_⟩
  intro hfb
  have hbig : IsBigraphic p q :=
    (isForciblyBigraphic_iff p p q q).mp hfb p q (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by decide)
  have h2 : ¬ (TauCeti.prefixSum 2 q ≤ ∑ i, min (p i) 2) := by
    simp [p, q, TauCeti.prefixSum_def, sum_filter, Fin.sum_univ_three]
  exact h2 (((theorem_1_1_gale_ryser hq).mp hbig).2 2 (by omega) (by omega))

end Witnesses

end Papers.arxiv_2104_13068
