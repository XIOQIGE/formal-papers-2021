module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino,
   "Expansions in Cantor real bases", arXiv:2102.07722, https://arxiv.org/abs/2102.07722, DOI:
   https://doi.org/10.1007/s00605-021-01598-6. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07722.Greedy

/-!
# Quasi-Greedy `β`-Expansions of `1` in Cantor Real Bases

Recursive definition of the quasi-greedy `β`-expansion `d_β^*(1)`, basic digit and shift
properties, infiniteness (not ending in `0^ω`), proof that `d_β^*(1)` is a `β`-representation of
`1`, and lexicographic maximality among all infinite `β`-representations of numbers in `[0, 1]`,
following Section 4 of Émilie Charlier and Célia Cisternino, *Expansions in Cantor real bases*
(`arXiv:2102.07722`).

## Main declarations

* `Papers.arxiv_2102_07722.CantorRealBase.quasiGreedyOne`: the quasi-greedy `β`-expansion
  `d_β^*(1)`.
* `CantorRealBase.isInfiniteWord_quasiGreedyOne`, `quasiGreedyOne_zero_pos`,
  `quasiGreedyOne_mem_alphabet`, `toLex_quasiGreedyOne_le_greedy_one`: infiniteness, positivity at
  `0`, alphabet membership, and lexicographic comparison with `d_β(1)`.
* `CantorRealBase.isRep_quasiGreedyOne`, `val_quasiGreedyOne`, `ennrealVal_quasiGreedyOne`:
  Proposition `prop:QuasiGreedyRep1` (`d_β^*(1)` is a `β`-representation of `1`).
* `CantorRealBase.toLex_lt_quasiGreedyOne_of_lt`,
  `toLex_lt_quasiGreedyOne_of_ennrealVal_lt_one`,
  `toLex_le_quasiGreedyOne_of_isInfiniteWord`,
  `toLex_le_quasiGreedyOne_of_isInfiniteWord_ennrealVal`: Proposition `prop:qDB1LexGreatest`.

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`),
Section ``:
* Eq. ``: `quasiGreedyOne`, `quasiGreedyOne_eq_greedy_of_isInfiniteWord`,
  `quasiGreedyOne_eq_prependWord_of_isFiniteWord`, `shift_finiteLen_quasiGreedyOne`.
* Proposition ``: `isRep_quasiGreedyOne`, `val_quasiGreedyOne`,
  `ennrealVal_quasiGreedyOne`.
* Proposition ``: `toLex_lt_quasiGreedyOne_of_lt`,
  `toLex_lt_quasiGreedyOne_of_ennrealVal_lt_one`,
  `toLex_le_quasiGreedyOne_of_isInfiniteWord`,
  `toLex_le_quasiGreedyOne_of_isInfiniteWord_ennrealVal`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2102_07722

namespace CantorRealBase

/-! ### Recursive definition of `d_β^*(1)` and basic API -/

/-- If `d_β(1)` is finite, then its length `finiteLen (β.greedy 1)` is at least `1`. -/
theorem finiteLen_greedy_one_pos (β : CantorRealBase) (h : IsFiniteWord (β.greedy 1)) :
    0 < finiteLen (β.greedy 1) := by
  by_contra h0
  have hlen : finiteLen (β.greedy 1) = 0 := by omega
  have hall0 : ∀ n, β.greedy 1 n = 0 := fun n ↦
    apply_eq_zero_of_finiteLen_le h (hlen ▸ Nat.zero_le n)
  have hval0 : β.val (β.greedy 1) = 0 := by
    rw [val_def, realVal_def]
    simp [hall0]
  have hval1 : β.val (β.greedy 1) = 1 := β.val_greedy zero_le_one
  linarith

/-- If `d_β(1)` is finite of length `ℓ`, then its last nonzero digit `(β.greedy 1) (ℓ - 1)` is
strictly positive. -/
theorem greedy_one_finiteLen_sub_one_pos (β : CantorRealBase) (h : IsFiniteWord (β.greedy 1)) :
    0 < β.greedy 1 (finiteLen (β.greedy 1) - 1) :=
  pos_finiteLen_sub_one h (finiteLen_greedy_one_pos β h)

/-- The quasi-greedy `β`-expansion `d_β^*(1)` of `1`, recursively modifying finite greedy
expansions of `1` so as to produce an infinite `β`-representation of `1`. -/
noncomputable def quasiGreedyOne (β : CantorRealBase) (k : ℕ) : ℕ :=
  let _ : Decidable (IsFiniteWord (β.greedy 1)) := Classical.propDecidable _
  if IsFiniteWord (β.greedy 1) then
    let ℓ := finiteLen (β.greedy 1)
    if k < ℓ - 1 then β.greedy 1 k
    else if k = ℓ - 1 then β.greedy 1 (ℓ - 1) - 1
    else (β.shift ℓ).quasiGreedyOne (k - ℓ)
  else β.greedy 1 k
termination_by k
decreasing_by
  have hℓ : 0 < finiteLen (β.greedy 1) := finiteLen_greedy_one_pos β ‹_›
  omega

/-- When `d_β(1)` is infinite, `d_β^*(1)` coincides with `d_β(1)`. -/
theorem quasiGreedyOne_eq_greedy_of_isInfiniteWord (β : CantorRealBase)
    (h : IsInfiniteWord (β.greedy 1)) : β.quasiGreedyOne = β.greedy 1 := by
  ext k
  conv_lhs => rw [quasiGreedyOne]
  split_ifs with hfin
  · exact absurd hfin (isInfiniteWord_iff.1 h)
  · rfl

/-- On indices `< ℓ - 1` when `d_β(1)` is finite of length `ℓ`, `d_β^*(1)` agrees with
`d_β(1)`. -/
theorem quasiGreedyOne_apply_lt_sub_one {β : CantorRealBase} (h : IsFiniteWord (β.greedy 1))
    {k : ℕ} (hk : k < finiteLen (β.greedy 1) - 1) :
    β.quasiGreedyOne k = β.greedy 1 k := by
  conv_lhs => rw [quasiGreedyOne]
  dsimp only
  split_ifs
  rfl

/-- At index `ℓ - 1` when `d_β(1)` is finite of length `ℓ`, `d_β^*(1)` decrements the last
nonzero digit of `d_β(1)` by `1`. -/
theorem quasiGreedyOne_apply_sub_one {β : CantorRealBase} (h : IsFiniteWord (β.greedy 1)) :
    β.quasiGreedyOne (finiteLen (β.greedy 1) - 1) =
      β.greedy 1 (finiteLen (β.greedy 1) - 1) - 1 := by
  conv_lhs => rw [quasiGreedyOne]
  dsimp only
  split_ifs
  · omega
  · rfl
  · contradiction

/-- From index `ℓ = finiteLen (β.greedy 1)` onward when `d_β(1)` is finite, `d_β^*(1)` equals
`(β.shift ℓ).quasiGreedyOne (k - ℓ)`. -/
theorem quasiGreedyOne_apply_of_le {β : CantorRealBase} (h : IsFiniteWord (β.greedy 1))
    {k : ℕ} (hk : finiteLen (β.greedy 1) ≤ k) :
    β.quasiGreedyOne k = (β.shift (finiteLen (β.greedy 1))).quasiGreedyOne
      (k - finiteLen (β.greedy 1)) := by
  have hℓ : 0 < finiteLen (β.greedy 1) := finiteLen_greedy_one_pos β h
  conv_lhs => rw [quasiGreedyOne]
  dsimp only
  split_ifs
  · omega
  · omega
  · rfl

/-- Shifting `d_β^*(1)` by `ℓ = finiteLen (β.greedy 1)` when `d_β(1)` is finite gives
`d_{β^(ℓ)}^*(1)`. -/
theorem shift_finiteLen_quasiGreedyOne {β : CantorRealBase} (h : IsFiniteWord (β.greedy 1)) :
    SymbolicDynamics.FullShift.shift (finiteLen (β.greedy 1)) β.quasiGreedyOne =
      (β.shift (finiteLen (β.greedy 1))).quasiGreedyOne := by
  ext k
  rw [SymbolicDynamics.FullShift.shift_apply,
    quasiGreedyOne_apply_of_le h (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Prefix-prepend decomposition of `d_β^*(1)` when `d_β(1)` is finite of length `ℓ`. -/
theorem quasiGreedyOne_eq_prependWord_of_isFiniteWord {β : CantorRealBase}
    (h : IsFiniteWord (β.greedy 1)) :
    let ℓ := finiteLen (β.greedy 1)
    β.quasiGreedyOne =
      PiNat.prependWord
        ((List.ofFn fun i : Fin (ℓ - 1) ↦ β.greedy 1 i) ++ [β.greedy 1 (ℓ - 1) - 1])
        ((β.shift ℓ).quasiGreedyOne) := by
  intro ℓ
  have hℓ : 0 < ℓ := finiteLen_greedy_one_pos β h
  let u : List ℕ :=
    (List.ofFn fun i : Fin (ℓ - 1) ↦ β.greedy 1 i) ++ [β.greedy 1 (ℓ - 1) - 1]
  have hulen : u.length = ℓ := by
    simp only [u, List.length_append, List.length_ofFn, List.length_singleton]
    omega
  ext k
  rcases lt_or_ge k ℓ with hk | hk
  · rw [PiNat.prependWord_apply_of_lt (hulen.symm ▸ hk)]
    rcases lt_trichotomy k (ℓ - 1) with hk1 | rfl | hk2
    · rw [quasiGreedyOne_apply_lt_sub_one h hk1]
      rw [List.getElem_append_left (by simp [hk1])]
      simp
    · rw [quasiGreedyOne_apply_sub_one h]
      rw [List.getElem_append_right (by simp)]
      simp
      rfl
    · omega
  · rw [PiNat.prependWord_apply_of_le (hulen.symm ▸ hk), hulen]
    exact quasiGreedyOne_apply_of_le h hk

private lemma greedy_one_zero_pos (β : CantorRealBase) : 0 < β.greedy 1 0 := by
  rw [greedy_zero, mul_one]
  exact Nat.floor_pos.2 (β.one_lt 0).le

/-- The initial digit `(β.quasiGreedyOne 0)` is always strictly positive. -/
theorem quasiGreedyOne_zero_pos (β : CantorRealBase) : 0 < β.quasiGreedyOne 0 := by
  by_cases h : IsFiniteWord (β.greedy 1)
  · have hℓ : 0 < finiteLen (β.greedy 1) := finiteLen_greedy_one_pos β h
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hℓ) with h1 | h2
    · rw [show (0 : ℕ) = finiteLen (β.greedy 1) - 1 by omega, quasiGreedyOne_apply_sub_one h]
      have hpad : β.greedy 1 = padZero [β.greedy 1 0] := by
        have hp := padZero_prefix_finiteLen_eq h
        rw [← h1] at hp
        simpa using hp.symm
      have hval1 : ((β.greedy 1 0 : ℕ) : ℝ) / β 0 = 1 := by
        have hval := β.val_greedy zero_le_one
        rw [hpad, val_padZero_eq_finVal, finVal_singleton] at hval
        exact hval
      have hgt : (1 : ℝ) < (β.greedy 1 0 : ℝ) := by
        rw [(div_eq_one_iff_eq (β.ne_zero 0)).1 hval1]
        exact β.one_lt 0
      have hnat : 1 < β.greedy 1 0 := by exact_mod_cast hgt
      rw [← h1, Nat.sub_self]
      omega
    · rw [quasiGreedyOne_apply_lt_sub_one h (by omega)]
      exact greedy_one_zero_pos β
  · rw [quasiGreedyOne_eq_greedy_of_isInfiniteWord β (isInfiniteWord_iff.2 h)]
    exact greedy_one_zero_pos β

/-- Every digit `β.quasiGreedyOne n` satisfies `β.quasiGreedyOne n ≤ Nat.floor (β n)`. -/
theorem quasiGreedyOne_le_floor (β : CantorRealBase) (n : ℕ) :
    β.quasiGreedyOne n ≤ Nat.floor (β n) := by
  induction n using Nat.strong_induction_on generalizing β with
  | ind n ih =>
    by_cases h : IsFiniteWord (β.greedy 1)
    · have hℓ : 0 < finiteLen (β.greedy 1) := finiteLen_greedy_one_pos β h
      rcases lt_or_ge n (finiteLen (β.greedy 1) - 1) with hn | hn
      · rw [quasiGreedyOne_apply_lt_sub_one h hn]
        exact β.greedy_le_floor le_rfl n
      · rcases eq_or_lt_of_le hn with rfl | hgt
        · rw [quasiGreedyOne_apply_sub_one h]
          exact le_trans (Nat.sub_le _ 1) (β.greedy_le_floor le_rfl _)
        · have hle : finiteLen (β.greedy 1) ≤ n := by omega
          rw [quasiGreedyOne_apply_of_le h hle]
          have hsub : n - finiteLen (β.greedy 1) < n := by omega
          simpa [shift_apply, Nat.add_sub_cancel' hle] using
            ih (n - finiteLen (β.greedy 1)) hsub (β.shift (finiteLen (β.greedy 1)))
    · rw [quasiGreedyOne_eq_greedy_of_isInfiniteWord β (isInfiniteWord_iff.2 h)]
      exact β.greedy_le_floor le_rfl n

/-- Every digit of `d_β^*(1)` belongs to the greedy alphabet `β.alphabet`. -/
theorem quasiGreedyOne_mem_alphabet (β : CantorRealBase) (n : ℕ) :
    β.quasiGreedyOne n ∈ β.alphabet :=
  β.le_floor_mem_alphabet n (β.quasiGreedyOne_le_floor n)

/-- Every quasi-greedy expansion `d_β^*(1)` is an infinite word (does not end in `0^ω`). -/
theorem isInfiniteWord_quasiGreedyOne (β : CantorRealBase) : IsInfiniteWord β.quasiGreedyOne := by
  rw [isInfiniteWord_iff_forall_exists_pos]
  intro N
  induction N using Nat.strong_induction_on generalizing β with
  | ind N ih =>
    cases N with
    | zero => exact ⟨0, le_rfl, β.quasiGreedyOne_zero_pos⟩
    | succ N₀ =>
      by_cases h : IsFiniteWord (β.greedy 1)
      · have hℓ : 0 < finiteLen (β.greedy 1) := finiteLen_greedy_one_pos β h
        rcases le_or_gt (N₀ + 1) (finiteLen (β.greedy 1)) with hNℓ | hℓN
        · refine ⟨finiteLen (β.greedy 1), hNℓ, ?_⟩
          rw [quasiGreedyOne_apply_of_le h le_rfl, Nat.sub_self]
          exact (β.shift (finiteLen (β.greedy 1))).quasiGreedyOne_zero_pos
        · have hsub : N₀ + 1 - finiteLen (β.greedy 1) < N₀ + 1 := by omega
          obtain ⟨m, hm, hmpos⟩ :=
            ih (N₀ + 1 - finiteLen (β.greedy 1)) hsub (β.shift (finiteLen (β.greedy 1)))
          refine ⟨finiteLen (β.greedy 1) + m, by omega, ?_⟩
          rw [quasiGreedyOne_apply_of_le h (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          exact hmpos
      · rw [quasiGreedyOne_eq_greedy_of_isInfiniteWord β (isInfiniteWord_iff.2 h)]
        exact (isInfiniteWord_iff_forall_exists_pos.1 (isInfiniteWord_iff.2 h)) (N₀ + 1)

/-- If `d_β(1)` is finite, then `d_β^*(1) <_{lex} d_β(1)`. -/
theorem toLex_quasiGreedyOne_lt_greedy_one_of_isFiniteWord {β : CantorRealBase}
    (h : IsFiniteWord (β.greedy 1)) :
    toLex β.quasiGreedyOne < toLex (β.greedy 1) := by
  have hℓ : 0 < finiteLen (β.greedy 1) := finiteLen_greedy_one_pos β h
  have hpos : 0 < β.greedy 1 (finiteLen (β.greedy 1) - 1) :=
    greedy_one_finiteLen_sub_one_pos β h
  refine toLex_lt_iff.2 ⟨finiteLen (β.greedy 1) - 1, fun j hj ↦ ?_, ?_⟩
  · exact quasiGreedyOne_apply_lt_sub_one h hj
  · rw [quasiGreedyOne_apply_sub_one h]
    omega

/-- In all cases, `d_β^*(1) ≤_{lex} d_β(1)`. -/
theorem toLex_quasiGreedyOne_le_greedy_one (β : CantorRealBase) :
    toLex β.quasiGreedyOne ≤ toLex (β.greedy 1) := by
  by_cases h : IsFiniteWord (β.greedy 1)
  · exact (toLex_quasiGreedyOne_lt_greedy_one_of_isFiniteWord h).le
  · rw [quasiGreedyOne_eq_greedy_of_isInfiniteWord β (isInfiniteWord_iff.2 h)]

/-! ### Proposition `prop:QuasiGreedyRep1`: `d_β^*(1)` represents `1` -/

private lemma partialSum_greedy_one_bounds (β : CantorRealBase) (N : ℕ) :
    1 - (β.partialProd N)⁻¹ ≤
      (∑ n ∈ range N, (β.greedy 1 n : ℝ) / β.partialProd (n + 1)) ∧
      (∑ n ∈ range N, (β.greedy 1 n : ℝ) / β.partialProd (n + 1)) ≤ 1 := by
  cases N with
  | zero => simp
  | succ M =>
    have hrem := β.finVal_prefix_greedy_add_remainder zero_le_one M
    rw [finVal_ofFn_eq_sum_range] at hrem
    have hnn : 0 ≤ β.greedyRemainder 1 M / β.partialProd (M + 1) :=
      div_nonneg (β.greedyRemainder_nonneg zero_le_one M) (β.partialProd_pos (M + 1)).le
    have hlt : β.greedyRemainder 1 M / β.partialProd (M + 1) < (β.partialProd (M + 1))⁻¹ := by
      rw [inv_eq_one_div]
      exact div_lt_div_of_pos_right (β.greedyRemainder_lt_one 1 M) (β.partialProd_pos (M + 1))
    exact ⟨by linarith, by linarith⟩

private lemma partialSum_quasiGreedyOne_bounds (N : ℕ) (β : CantorRealBase) :
    1 - (β.partialProd N)⁻¹ ≤
      (∑ n ∈ range N, (β.quasiGreedyOne n : ℝ) / β.partialProd (n + 1)) ∧
      (∑ n ∈ range N, (β.quasiGreedyOne n : ℝ) / β.partialProd (n + 1)) ≤ 1 := by
  induction N using Nat.strong_induction_on generalizing β with
  | ind N ih =>
    by_cases h : IsFiniteWord (β.greedy 1)
    · have hℓ : 0 < finiteLen (β.greedy 1) := finiteLen_greedy_one_pos β h
      let ℓ := finiteLen (β.greedy 1)
      rcases lt_or_ge N ℓ with hNℓ | hℓN
      · have hsum : ∑ n ∈ range N, (β.quasiGreedyOne n : ℝ) / β.partialProd (n + 1) =
            ∑ n ∈ range N, (β.greedy 1 n : ℝ) / β.partialProd (n + 1) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn' : n < ℓ - 1 := by have := Finset.mem_range.1 hn; omega
          rw [quasiGreedyOne_apply_lt_sub_one h hn']
        rw [hsum]
        exact partialSum_greedy_one_bounds β N
      · have hpref1 : ∑ n ∈ range ℓ, (β.greedy 1 n : ℝ) / β.partialProd (n + 1) = 1 := by
          have hpad := padZero_prefix_finiteLen_eq h
          have hval := β.val_greedy zero_le_one
          rw [← hpad, val_padZero_eq_finVal, finVal_ofFn_eq_sum_range] at hval
          exact hval
        have hpref_sub : ∑ n ∈ range ℓ, (β.quasiGreedyOne n : ℝ) / β.partialProd (n + 1) =
            1 - (β.partialProd ℓ)⁻¹ := by
          have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
          have hsplit_q : ∑ n ∈ range ℓ, (β.quasiGreedyOne n : ℝ) / β.partialProd (n + 1) =
              (∑ n ∈ range (ℓ - 1), (β.quasiGreedyOne n : ℝ) / β.partialProd (n + 1)) +
                (β.quasiGreedyOne (ℓ - 1) : ℝ) / β.partialProd ℓ := by
            conv_lhs => rw [← hℓ1, Finset.sum_range_succ]
            rw [hℓ1]
          have hsplit_g : ∑ n ∈ range ℓ, (β.greedy 1 n : ℝ) / β.partialProd (n + 1) =
              (∑ n ∈ range (ℓ - 1), (β.greedy 1 n : ℝ) / β.partialProd (n + 1)) +
                (β.greedy 1 (ℓ - 1) : ℝ) / β.partialProd ℓ := by
            conv_lhs => rw [← hℓ1, Finset.sum_range_succ]
            rw [hℓ1]
          have hpre_eq : ∑ n ∈ range (ℓ - 1), (β.quasiGreedyOne n : ℝ) / β.partialProd (n + 1) =
              ∑ n ∈ range (ℓ - 1), (β.greedy 1 n : ℝ) / β.partialProd (n + 1) :=
            Finset.sum_congr rfl fun n hn ↦ by
              rw [quasiGreedyOne_apply_lt_sub_one h (Finset.mem_range.1 hn)]
          have hlast_pos : 1 ≤ β.greedy 1 (ℓ - 1) := greedy_one_finiteLen_sub_one_pos β h
          have hlast : (β.quasiGreedyOne (ℓ - 1) : ℝ) = (β.greedy 1 (ℓ - 1) : ℝ) - 1 := by
            rw [quasiGreedyOne_apply_sub_one h, Nat.cast_sub hlast_pos, Nat.cast_one]
          rw [hsplit_q, hpre_eq, hlast, sub_div, inv_eq_one_div]
          linarith [hpref1, hsplit_g]
        let M := N - ℓ
        have hM_lt : M < N := by omega
        have htail_eq : ∑ n ∈ Finset.Ico ℓ N, (β.quasiGreedyOne n : ℝ) / β.partialProd (n + 1) =
            (β.partialProd ℓ)⁻¹ *
              ∑ k ∈ range M, ((β.shift ℓ).quasiGreedyOne k : ℝ) /
                (β.shift ℓ).partialProd (k + 1) := by
          have hIco : ∑ n ∈ Finset.Ico ℓ N,
              (β.quasiGreedyOne n : ℝ) / β.partialProd (n + 1) =
              ∑ k ∈ range M, (β.quasiGreedyOne (ℓ + k) : ℝ) / β.partialProd (ℓ + k + 1) := by
            rw [Finset.sum_Ico_eq_sum_range]
          rw [hIco, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [quasiGreedyOne_apply_of_le h (Nat.le_add_right ℓ k), Nat.add_sub_cancel_left]
          have hprod : β.partialProd (ℓ + k + 1) =
              β.partialProd ℓ * (β.shift ℓ).partialProd (k + 1) := by
            have := β.partialProd_add ℓ (k + 1)
            rwa [← Nat.add_assoc] at this
          rw [hprod]
          have hp1 : β.partialProd ℓ ≠ 0 := β.partialProd_ne_zero ℓ
          have hp2 : (β.shift ℓ).partialProd (k + 1) ≠ 0 := (β.shift ℓ).partialProd_ne_zero (k + 1)
          dsimp only [ℓ] at hp1 hp2 ⊢
          field_simp [hp1, hp2]
        have hsplitN : ∑ n ∈ range N, (β.quasiGreedyOne n : ℝ) / β.partialProd (n + 1) =
            (∑ n ∈ range ℓ, (β.quasiGreedyOne n : ℝ) / β.partialProd (n + 1)) +
              ∑ n ∈ Finset.Ico ℓ N, (β.quasiGreedyOne n : ℝ) / β.partialProd (n + 1) :=
          (Finset.sum_range_add_sum_Ico _ hℓN).symm
        obtain ⟨hM_lo, hM_hi⟩ := ih M hM_lt (β.shift ℓ)
        have hp_inv_nn : 0 ≤ (β.partialProd ℓ)⁻¹ := inv_nonneg.2 (β.partialProd_pos ℓ).le
        have hprod_N : (β.partialProd ℓ)⁻¹ * ((β.shift ℓ).partialProd M)⁻¹ =
            (β.partialProd N)⁻¹ := by
          rw [← mul_inv, ← β.partialProd_add ℓ M, show ℓ + M = N by omega]
        have hmul_lo := mul_le_mul_of_nonneg_left hM_lo hp_inv_nn
        have hmul_hi := mul_le_mul_of_nonneg_left hM_hi hp_inv_nn
        rw [mul_sub, mul_one, hprod_N] at hmul_lo
        rw [mul_one] at hmul_hi
        rw [hsplitN, hpref_sub, htail_eq]
        exact ⟨by linarith, by linarith⟩
    · rw [quasiGreedyOne_eq_greedy_of_isInfiniteWord β (isInfiniteWord_iff.2 h)]
      exact partialSum_greedy_one_bounds β N

/-- Proposition `prop:QuasiGreedyRep1`: for every Cantor real base `β`, the quasi-greedy
expansion `d_β^*(1)` is a `β`-representation of `1`. -/
theorem isRep_quasiGreedyOne (β : CantorRealBase) : β.IsRep β.quasiGreedyOne 1 := by
  rw [isRep_iff, hasSum_iff_tendsto_nat_of_nonneg fun n ↦
    div_nonneg (Nat.cast_nonneg _) (β.partialProd_pos (n + 1)).le]
  have hlow : Tendsto (fun N : ℕ ↦ 1 - (β.partialProd N)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub β.tendsto_inv_partialProd_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (Eventually.of_forall fun N ↦ (partialSum_quasiGreedyOne_bounds N β).1)
    (Eventually.of_forall fun N ↦ (partialSum_quasiGreedyOne_bounds N β).2)

/-- For every Cantor real base `β`, `β.val β.quasiGreedyOne = 1`. -/
@[simp]
theorem val_quasiGreedyOne (β : CantorRealBase) : β.val β.quasiGreedyOne = 1 :=
  β.isRep_quasiGreedyOne.val_eq

/-- For every Cantor real base `β`, `β.ennrealVal β.quasiGreedyOne = 1`. -/
@[simp]
theorem ennrealVal_quasiGreedyOne (β : CantorRealBase) : β.ennrealVal β.quasiGreedyOne = 1 := by
  simpa using β.isRep_quasiGreedyOne.ennrealVal_eq

/-! ### Proposition `prop:qDB1LexGreatest`: lexicographic maximality of `d_β^*(1)` -/

private lemma prefix_eq_and_between_of_le_of_le {u v a : ℕ → ℕ} {m : ℕ}
    (hpre : ∀ j < m, u j = v j) (hua : toLex u ≤ toLex a) (hav : toLex a ≤ toLex v) :
    (∀ j < m, a j = u j) ∧ u m ≤ a m ∧ a m ≤ v m := by
  have hprefix : ∀ j < m, a j = u j := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hagree : ∀ i < j, u i = a i := fun i hi ↦ (ih i hi (hi.trans hj)).symm
      have hagree' : ∀ i < j, a i = v i := fun i hi ↦
        (ih i hi (hi.trans hj)).trans (hpre i (hi.trans hj))
      have h1 : u j ≤ a j := by
        by_contra hlt
        have : toLex a < toLex u := toLex_lt_iff.2 ⟨j, fun i hi ↦ (hagree i hi).symm, by omega⟩
        exact this.not_ge hua
      have h2 : a j ≤ v j := by
        by_contra hlt
        have : toLex v < toLex a := toLex_lt_iff.2 ⟨j, fun i hi ↦ (hagree' i hi).symm, by omega⟩
        exact this.not_ge hav
      rw [hpre j hj] at h1
      exact (le_antisymm h2 h1).trans (hpre j hj).symm
  have h1 : u m ≤ a m := by
    by_contra hlt
    have : toLex a < toLex u := toLex_lt_iff.2 ⟨m, hprefix, by omega⟩
    exact this.not_ge hua
  have h2 : a m ≤ v m := by
    by_contra hlt
    have : toLex v < toLex a :=
      toLex_lt_iff.2 ⟨m, fun j hj ↦ (hpre j hj).symm.trans (hprefix j hj).symm, by omega⟩
    exact this.not_ge hav
  exact ⟨hprefix, h1, h2⟩

private lemma toLex_le_of_not_lt {a b : ℕ → ℕ} (h : ¬ toLex a < toLex b) :
    toLex b ≤ toLex a := by
  by_contra hlt
  rcases eq_or_ne a b with rfl | hne
  · exact hlt le_rfl
  · obtain ⟨i, hpre, hne_i⟩ : ∃ i, (∀ j < i, a j = b j) ∧ a i ≠ b i := by
      classical
      have hex : ∃ i, a i ≠ b i := Function.ne_iff.1 hne
      exact ⟨Nat.find hex, fun j hj ↦ not_not.1 (Nat.find_min hex hj), Nat.find_spec hex⟩
    rcases lt_or_gt_of_ne hne_i with hlt1 | hlt2
    · exact h (toLex_lt_iff.2 ⟨i, hpre, hlt1⟩)
    · exact hlt (toLex_lt_iff.2 ⟨i, fun j hj ↦ (hpre j hj).symm, hlt2⟩).le

private lemma eq_quasiGreedyOne_of_le {β : CantorRealBase} {a : ℕ → ℕ} {x : ℝ}
    (hx : x ≤ 1) (ha : β.IsRep a x) (hcond : x < 1 ∨ IsInfiniteWord a)
    (hle : toLex β.quasiGreedyOne ≤ toLex a) : a = β.quasiGreedyOne := by
  ext k
  induction k using Nat.strong_induction_on generalizing β a x with
  | ind k ih =>
    by_cases hfin : IsFiniteWord (β.greedy 1)
    · let ℓ := finiteLen (β.greedy 1)
      have hℓ : 0 < ℓ := finiteLen_greedy_one_pos β hfin
      have hav : toLex a ≤ toLex (β.greedy 1) := β.toLex_le_greedy_one_of_isRep hx ha
      have hpre : ∀ j < ℓ - 1, β.quasiGreedyOne j = β.greedy 1 j := fun j hj ↦
        quasiGreedyOne_apply_lt_sub_one hfin hj
      obtain ⟨hagree, hlo, hhi⟩ := prefix_eq_and_between_of_le_of_le hpre hle hav
      have hlo' : β.greedy 1 (ℓ - 1) - 1 ≤ a (ℓ - 1) := by
        dsimp only [ℓ] at hlo ⊢
        rwa [quasiGreedyOne_apply_sub_one hfin] at hlo
      have hlast_ne : a (ℓ - 1) ≠ β.greedy 1 (ℓ - 1) := by
        intro heq
        have hpref_finVal : β.finVal (List.ofFn fun i : Fin ℓ ↦ a i) = 1 := by
          have hlist : (List.ofFn fun i : Fin ℓ ↦ a i) =
              List.ofFn fun i : Fin ℓ ↦ β.greedy 1 i := by
            refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
            simp only [List.getElem_ofFn]
            have hi' : i < ℓ := by simpa using hi₁
            rcases lt_trichotomy i (ℓ - 1) with hi1 | rfl | hi2
            · exact (hagree i hi1).trans (hpre i hi1)
            · exact heq
            · omega
          have hpad := padZero_prefix_finiteLen_eq hfin
          have hval := β.val_greedy zero_le_one
          rw [← hpad, val_padZero_eq_finVal] at hval
          simpa only [hlist] using hval
        rcases hcond with hlt1 | hinf
        · have hle_x := β.finVal_le_val_of_isRep ha ℓ
          rw [hpref_finVal] at hle_x
          linarith
        · obtain ⟨m, hm, hmpos⟩ := isInfiniteWord_iff_forall_exists_pos.1 hinf ℓ
          have hlt_x := β.finVal_lt_val_of_isRep_of_pos ha hm hmpos
          rw [hpref_finVal] at hlt_x
          linarith
      have hlast_eq : a (ℓ - 1) = β.greedy 1 (ℓ - 1) - 1 := by omega
      have hagree_all : ∀ j < ℓ, a j = β.quasiGreedyOne j := fun j hj ↦ by
        rcases lt_trichotomy j (ℓ - 1) with hj1 | rfl | hj2
        · exact hagree j hj1
        · rw [quasiGreedyOne_apply_sub_one hfin, hlast_eq]
        · omega
      rcases lt_or_ge k ℓ with hk | hk
      · exact hagree_all k hk
      · let x' : ℝ := β.partialProd ℓ * (x - β.finVal (List.ofFn fun i : Fin ℓ ↦ a i))
        have hpref_sum : β.finVal (List.ofFn fun i : Fin ℓ ↦ a i) = 1 - (β.partialProd ℓ)⁻¹ := by
          have hpad := padZero_prefix_finiteLen_eq hfin
          have hval1 : β.finVal (List.ofFn fun i : Fin ℓ ↦ β.greedy 1 i) = 1 := by
            have hv := β.val_greedy zero_le_one
            rw [← hpad, val_padZero_eq_finVal] at hv
            exact hv
          have hℓ1 : ℓ - 1 + 1 = ℓ := by omega
          rw [finVal_ofFn_eq_sum_range] at hval1 ⊢
          conv_lhs at hval1 => rw [← hℓ1, Finset.sum_range_succ, hℓ1]
          conv_lhs => rw [← hℓ1, Finset.sum_range_succ, hℓ1]
          have hpre_sum : ∑ i ∈ range (ℓ - 1), (a i : ℝ) / β.partialProd (i + 1) =
              ∑ i ∈ range (ℓ - 1), (β.greedy 1 i : ℝ) / β.partialProd (i + 1) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [hagree i (Finset.mem_range.1 hi), hpre i (Finset.mem_range.1 hi)]
          have hpos_last : 1 ≤ β.greedy 1 (ℓ - 1) := greedy_one_finiteLen_sub_one_pos β hfin
          have hlast_real : (a (ℓ - 1) : ℝ) = (β.greedy 1 (ℓ - 1) : ℝ) - 1 := by
            rw [hlast_eq, Nat.cast_sub hpos_last, Nat.cast_one]
          rw [hpre_sum, hlast_real, sub_div, inv_eq_one_div]
          linarith
        have hx'_eq : x' = 1 - β.partialProd ℓ * (1 - x) := by
          dsimp only [x']
          rw [hpref_sum]
          have hmul := mul_inv_cancel₀ (β.partialProd_ne_zero ℓ)
          linarith [show β.partialProd ℓ * (x - (1 - (β.partialProd ℓ)⁻¹)) =
            β.partialProd ℓ * x - β.partialProd ℓ + β.partialProd ℓ * (β.partialProd ℓ)⁻¹ by ring]
        have hx'1 : x' ≤ 1 := by
          rw [hx'_eq]
          have hnn : 0 ≤ β.partialProd ℓ * (1 - x) :=
            mul_nonneg (β.partialProd_pos ℓ).le (sub_nonneg.2 hx)
          linarith
        have hcond' : x' < 1 ∨ IsInfiniteWord (SymbolicDynamics.FullShift.shift ℓ a) := by
          rcases hcond with hlt1 | hinf
          · left
            rw [hx'_eq]
            have hpos : 0 < β.partialProd ℓ * (1 - x) :=
              mul_pos (β.partialProd_pos ℓ) (sub_pos.2 hlt1)
            linarith
          · right
            exact (isInfiniteWord_shift_iff ℓ).2 hinf
        have ha' : (β.shift ℓ).IsRep (SymbolicDynamics.FullShift.shift ℓ a) x' :=
          β.isRep_shift_of_isRep ha ℓ
        have hle' : toLex ((β.shift ℓ).quasiGreedyOne) ≤
            toLex (SymbolicDynamics.FullShift.shift ℓ a) := by
          rw [← shift_finiteLen_quasiGreedyOne hfin,
            toLex_shift_le_of_prefix_eq fun j hj ↦ (hagree_all j hj).symm]
          exact hle
        have hk' : k - ℓ < k := by omega
        have hrec := ih (k - ℓ) hk' hx'1 ha' hcond' hle'
        rw [quasiGreedyOne_apply_of_le hfin hk]
        simpa [SymbolicDynamics.FullShift.shift_apply, Nat.add_sub_cancel' hk] using hrec
    · have hq : β.quasiGreedyOne = β.greedy 1 :=
        quasiGreedyOne_eq_greedy_of_isInfiniteWord β (isInfiniteWord_iff.2 hfin)
      rcases hcond with hlt1 | _
      · exfalso
        have hlt_lex : toLex a < toLex (β.greedy 1) := by
          have hle_x : toLex a ≤ toLex (β.greedy x) := β.toLex_le_greedy_of_isRep ha
          have hlt_g : toLex (β.greedy x) < toLex (β.greedy 1) :=
            (β.lt_iff_toLex_greedy_lt ⟨ha.nonneg, hx⟩ ⟨zero_le_one, le_rfl⟩).1 hlt1
          exact hle_x.trans_lt hlt_g
        rw [← hq] at hlt_lex
        exact hlt_lex.not_ge hle
      · have hav : toLex a ≤ toLex (β.greedy 1) := β.toLex_le_greedy_one_of_isRep hx ha
        rw [← hq] at hav
        exact congrFun (toLex_inj.1 (le_antisymm hav hle)) k

/-- Proposition `prop:qDB1LexGreatest` (first part): if `a` is a `β`-representation of `x < 1`,
then `a <_{lex} d_β^*(1)`. -/
theorem toLex_lt_quasiGreedyOne_of_lt (β : CantorRealBase) {a : ℕ → ℕ} {x : ℝ}
    (hx : x < 1) (ha : β.IsRep a x) : toLex a < toLex β.quasiGreedyOne := by
  by_contra hlt
  have hle : toLex β.quasiGreedyOne ≤ toLex a := toLex_le_of_not_lt hlt
  have heq : a = β.quasiGreedyOne := eq_quasiGreedyOne_of_le hx.le ha (Or.inl hx) hle
  have hval : x = 1 := by rw [← ha.val_eq, heq, β.val_quasiGreedyOne]
  linarith

/-- Extended-real form of the first part of Proposition `prop:qDB1LexGreatest`: if
`β.ennrealVal a < 1`, then `a <_{lex} d_β^*(1)`. -/
theorem toLex_lt_quasiGreedyOne_of_ennrealVal_lt_one (β : CantorRealBase) {a : ℕ → ℕ}
    (ha : β.ennrealVal a < 1) : toLex a < toLex β.quasiGreedyOne := by
  obtain ⟨x, hx, hxrep⟩ := ennrealVal_lt_one_iff.1 ha
  exact β.toLex_lt_quasiGreedyOne_of_lt hx hxrep

/-- Proposition `prop:qDB1LexGreatest` (second part): `d_β^*(1)` is lexicographically maximal
among all infinite `β`-representations of real numbers in `[0, 1]`. -/
theorem toLex_le_quasiGreedyOne_of_isInfiniteWord (β : CantorRealBase) {a : ℕ → ℕ}
    (hinf : IsInfiniteWord a) {x : ℝ} (hx : x ≤ 1) (ha : β.IsRep a x) :
    toLex a ≤ toLex β.quasiGreedyOne := by
  by_contra hlt
  rw [not_le] at hlt
  have heq : a = β.quasiGreedyOne := eq_quasiGreedyOne_of_le hx ha (Or.inr hinf) hlt.le
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- Extended-real form of the second part of Proposition `prop:qDB1LexGreatest`: if `a` is an
infinite word with `β.ennrealVal a ≤ 1`, then `a ≤_{lex} d_β^*(1)`. -/
theorem toLex_le_quasiGreedyOne_of_isInfiniteWord_ennrealVal (β : CantorRealBase) {a : ℕ → ℕ}
    (hinf : IsInfiniteWord a) (ha : β.ennrealVal a ≤ 1) :
    toLex a ≤ toLex β.quasiGreedyOne := by
  obtain ⟨x, hx, hxrep⟩ := ennrealVal_le_one_iff.1 ha
  exact β.toLex_le_quasiGreedyOne_of_isInfiniteWord hinf hx hxrep

end CantorRealBase

end Papers.arxiv_2102_07722
