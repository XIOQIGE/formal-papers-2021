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

public import Papers.arxiv_2106_06864.PathCountRecursionBijection
import Mathlib.Tactic

/-!
# Four-Class Path-Count Recursion and `n = 2` Boundary Counterexamples

This module formalizes Theorem 3.8 of Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan, Bin-Shun Sun, and
Yuan-Ting Huang, *"On the Refinement of Certain Statistics on Alternating Words"*
(`arXiv:2106.06864v1`), under standard Lean axioms.

Partitioning `n`-plate paths (`n ≥ 3`) with `v_1 v_n ≠ 0` into four classes according to whether
the first reflection occurs at the second plate, at the `n`-th plate, or after an odd/even
interior sub-path within plates `2, ..., n - 1` yields the parity-dependent recursion for
`m^n_v = N(v)`. At `n = 2`, the second plate and `n`-th plate coincide, causing the first two
classes to overlap; we prove explicit counterexamples at `n = 2` for both odd and even sums and
prove the sharp recursions for all `n ≥ 3`.

## Main declarations

* `Papers.arxiv_2106_06864.padInnerVec`, `Papers.arxiv_2106_06864.padInnerVecTo`:
  interior-vector padding `(0, u, 0)` (re-exported from `PathCountRecursionBijection`).
* `Papers.arxiv_2106_06864.pathCount_two_recursion_counterexample_even`,
  `Papers.arxiv_2106_06864.pathCount_two_recursion_counterexample_odd`: boundary counterexamples
  at `n = 2` (`v = (1, 1)` and `v = (1, 2)`).
* `Papers.arxiv_2106_06864.pathCount_recursion_odd`,
  `Papers.arxiv_2106_06864.pathCount_recursion_even`: four-class recursions for `m^n_v = N(v)`
  for all `n ≥ 3` with `v_1 v_n ≠ 0`.

## Source correspondence

* Section 3, Theorem 3.8: `padInnerVec`, `padInnerVecTo`, `pathCount_recursion_odd`,
  `pathCount_recursion_even`.

## Formalization Notes

* Section 3, Theorem 3.8 (`arXiv:2106.06864v1`, p. 5, lines 237–252): the theorem states the
  four-class recursion for `m^n_v = N(v)` under `v_1 v_n ≠ 0` and `n ≥ 2`. When `n = 2`, the
  `2`-nd plate and the `n`-th plate coincide (`⟨1, _⟩ : Fin 2`), so paths starting at the first
  plate whose first reflection is at the `2`-nd plate (`m^2_{v - e_1 - e_2}`) and those whose
  first reflection is at the `n`-th plate (`m^2_{v - e_2}`) are identical rather than disjoint,
  causing the stated recursion to double-count `N(1, 1) = 1` as `2` (even case) and
  `N(1, 2) = 1` as `2` (odd case). These boundary counterexamples are proved in
  `pathCount_two_recursion_counterexample_even` and `pathCount_two_recursion_counterexample_odd`,
  and the sharp repaired recursions for all `n ≥ 3` are proved in `pathCount_recursion_odd` and
  `pathCount_recursion_even`.
-/

public section

namespace Papers.arxiv_2106_06864

/-! ### Theorem 3.8: `n = 2` Boundary Counterexamples and Sharp `n ≥ 3` Recursions -/

private lemma finsum_finZero_eq_zero {P : (Fin 0 → ℤ) → Prop} (hP : ∀ u, ¬ P u)
    (f : (Fin 0 → ℤ) → ℤ) :
    (∑ᶠ (u : Fin 0 → ℤ) (_ : P u), f u) = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun u ↦ by simp [hP u]

/-- Boundary counterexample to Theorem 3.8 at `n = 2` (even-sum case): for `v = (1, 1)`,
`v_1 v_2 ≠ 0` and `v · 1 = 2` is even, yet `m^2_{(1, 1)} = 1` whereas the unamended `n ≥ 2`
recursion evaluates to `2` because plates `2` and `n` coincide when `n = 2`. -/
theorem pathCount_two_recursion_counterexample_even :
    let v : Fin 2 → ℤ := ![1, 1]
    v ⟨0, by omega⟩ ≠ 0 ∧ v ⟨2 - 1, by omega⟩ ≠ 0 ∧ Even (∑ i, v i) ∧
      (pathCount v : ℤ) = 1 ∧
      (pathCount (v - Pi.single ⟨2 - 1, by omega⟩ 1 - Pi.single ⟨2 - 2, by omega⟩ 1) : ℤ) +
        (pathCount (v - Pi.single ⟨0, by omega⟩ 1) : ℤ) +
        (∑ᶠ (u : Fin (2 - 2) → ℤ) (_ : Odd (∑ j, u j)),
          (pathCount u : ℤ) *
            (pathCount (v - revVec (padInnerVecTo 2 (by omega) u) -
              Pi.single ⟨2 - 1, by omega⟩ 1) : ℤ)) +
        (∑ᶠ (u : Fin (2 - 2) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)),
          (pathCount u : ℤ) *
            (pathCount (v - revVec (padInnerVecTo 2 (by omega) u) -
              Pi.single ⟨0, by omega⟩ 1) : ℤ)) = 2 := by
  dsimp only
  refine ⟨by decide, by decide, ⟨1, by decide⟩, ?_, ?_⟩
  · simp only [pathCount_two_eq]; split_ifs with h
    · norm_num
    · exfalso; exact h ⟨1, Or.inl (by decide)⟩
  · have h1 : (![1, 1] : Fin 2 → ℤ) - Pi.single ⟨2 - 1, by omega⟩ 1 -
        Pi.single ⟨2 - 2, by omega⟩ 1 = ![0, 0] := by ext i; fin_cases i <;> decide
    have h2 : (![1, 1] : Fin 2 → ℤ) - Pi.single ⟨0, by omega⟩ 1 = ![0, 1] := by
      ext i; fin_cases i <;> decide
    have h3 : (∑ᶠ (u : Fin (2 - 2) → ℤ) (_ : Odd (∑ j, u j)),
        (pathCount u : ℤ) *
          (pathCount ((![1, 1] : Fin 2 → ℤ) - revVec (padInnerVecTo 2 (by omega) u) -
            Pi.single ⟨2 - 1, by omega⟩ 1) : ℤ)) = 0 :=
      finsum_finZero_eq_zero (fun u ↦ by simp) _
    have h4 : (∑ᶠ (u : Fin (2 - 2) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)),
        (pathCount u : ℤ) *
          (pathCount ((![1, 1] : Fin 2 → ℤ) - revVec (padInnerVecTo 2 (by omega) u) -
            Pi.single ⟨0, by omega⟩ 1) : ℤ)) = 0 :=
      finsum_finZero_eq_zero (fun u h ↦ h.1 (Subsingleton.elim u 0)) _
    rw [h1, h2, h3, h4, pathCount_two_eq, pathCount_two_eq]
    split_ifs with ha hb hb
    · norm_num
    · exfalso; exact hb ⟨0, Or.inr (by decide)⟩
    · exfalso; exact ha ⟨0, Or.inl (by decide)⟩
    · exfalso; exact ha ⟨0, Or.inl (by decide)⟩

/-- Boundary counterexample to Theorem 3.8 at `n = 2` (odd-sum case): for `v = (1, 2)`,
`v_1 v_2 ≠ 0` and `v · 1 = 3` is odd, yet `m^2_{(1, 2)} = 1` whereas the unamended `n ≥ 2`
recursion evaluates to `2` because plates `2` and `n` coincide when `n = 2`. -/
theorem pathCount_two_recursion_counterexample_odd :
    let v : Fin 2 → ℤ := ![1, 2]
    v ⟨0, by omega⟩ ≠ 0 ∧ v ⟨2 - 1, by omega⟩ ≠ 0 ∧ Odd (∑ i, v i) ∧
      (pathCount v : ℤ) = 1 ∧
      (pathCount (v - Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, by omega⟩ 1) : ℤ) +
        (pathCount (v - Pi.single ⟨2 - 1, by omega⟩ 1) : ℤ) +
        (∑ᶠ (u : Fin (2 - 2) → ℤ) (_ : Odd (∑ j, u j)),
          (pathCount u : ℤ) *
            (pathCount (v - padInnerVecTo 2 (by omega) u - Pi.single ⟨0, by omega⟩ 1) : ℤ)) +
        (∑ᶠ (u : Fin (2 - 2) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)),
          (pathCount u : ℤ) *
            (pathCount (v - padInnerVecTo 2 (by omega) u -
              Pi.single ⟨2 - 1, by omega⟩ 1) : ℤ)) = 2 := by
  dsimp only
  refine ⟨by decide, by decide, ⟨1, by decide⟩, ?_, ?_⟩
  · simp only [pathCount_two_eq]; split_ifs with h
    · norm_num
    · exfalso; exact h ⟨1, Or.inr (by decide)⟩
  · have h1 : (![1, 2] : Fin 2 → ℤ) - Pi.single ⟨0, by omega⟩ 1 -
        Pi.single ⟨1, by omega⟩ 1 = ![0, 1] := by ext i; fin_cases i <;> decide
    have h2 : (![1, 2] : Fin 2 → ℤ) - Pi.single ⟨2 - 1, by omega⟩ 1 = ![1, 1] := by
      ext i; fin_cases i <;> decide
    have h3 : (∑ᶠ (u : Fin (2 - 2) → ℤ) (_ : Odd (∑ j, u j)),
        (pathCount u : ℤ) *
          (pathCount ((![1, 2] : Fin 2 → ℤ) - padInnerVecTo 2 (by omega) u -
            Pi.single ⟨0, by omega⟩ 1) : ℤ)) = 0 :=
      finsum_finZero_eq_zero (fun u ↦ by simp) _
    have h4 : (∑ᶠ (u : Fin (2 - 2) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)),
        (pathCount u : ℤ) *
          (pathCount ((![1, 2] : Fin 2 → ℤ) - padInnerVecTo 2 (by omega) u -
            Pi.single ⟨2 - 1, by omega⟩ 1) : ℤ)) = 0 :=
      finsum_finZero_eq_zero (fun u h ↦ h.1 (Subsingleton.elim u 0)) _
    rw [h1, h2, h3, h4, pathCount_two_eq, pathCount_two_eq]
    split_ifs with ha hb hb
    · norm_num
    · exfalso; exact hb ⟨1, Or.inl (by decide)⟩
    · exfalso; exact ha ⟨0, Or.inr (by decide)⟩
    · exfalso; exact ha ⟨0, Or.inr (by decide)⟩

private lemma pathCount_single_zero (m : ℕ) : pathCount (Pi.single (0 : Fin (m + 1)) 1) = 0 := by
  rw [pathCount_def, Nat.card_eq_zero]; left
  refine ⟨fun ⟨P, hP⟩ ↦ ?_⟩
  have hP' := (GlassPath.correspondsToVec_iff P _).mp hP
  have hlen : P.plates.length = 1 := by
    have hs := P.sum_reflectionVec
    simp only [hP'.2, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte,
      GlassPath.length_def] at hs
    exact (Nat.cast_injective hs).symm
  cases hp : P.plates with
  | nil => simp [hp] at hlen
  | cons p rest =>
    simp only [hp, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen; subst hlen
    have h0 := congr_fun hP'.2 0
    simp only [GlassPath.reflectionVec_apply, hp, List.count_singleton, Pi.single_eq_same] at h0
    have hp0 : p = 0 := by
      by_contra hne; rw [beq_eq_false_iff_ne.mpr hne] at h0; simp at h0
    subst hp0
    exact Nat.not_lt_zero 0 ((GlassPath.startsAtFirstPlate_def P).mp hP'.1 0 (by simp [hp]))

private lemma finsum_odd_ne_single_zero {m : ℕ} (f : (Fin (m + 1) → ℤ) → ℤ) :
    (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : Odd (∑ j, u j) ∧ u ≠ Pi.single 0 1), (pathCount u : ℤ) * f u) =
      (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : Odd (∑ j, u j)), (pathCount u : ℤ) * f u) :=
  finsum_congr fun u ↦ by
    by_cases h : u = Pi.single 0 1
    · subst h; simp [pathCount_single_zero]
    · simp [h]

/-- Four-class recursion for `m^n_v = N(v)` when `n ≥ 3`, `v_1 v_n ≠ 0`, and `v · 1` is odd
(Section 3, Theorem 3.8). -/
theorem pathCount_recursion_odd {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℤ)
    (hv0 : v ⟨0, by omega⟩ ≠ 0) (hvn : v ⟨n - 1, by omega⟩ ≠ 0)
    (hodd : Odd (∑ i : Fin n, v i)) :
    (pathCount v : ℤ) =
      (pathCount (v - Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, by omega⟩ 1) : ℤ) +
        (pathCount (v - Pi.single ⟨n - 1, by omega⟩ 1) : ℤ) +
        (∑ᶠ (u : Fin (n - 2) → ℤ) (_ : Odd (∑ j, u j)),
          (pathCount u : ℤ) *
            (pathCount (v - padInnerVecTo n (by omega) u - Pi.single ⟨0, by omega⟩ 1) : ℤ)) +
        (∑ᶠ (u : Fin (n - 2) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)),
          (pathCount u : ℤ) *
            (pathCount (v - padInnerVecTo n (by omega) u -
              Pi.single ⟨n - 1, by omega⟩ 1) : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hraw := pathCount_recursion_raw v hv0 hvn
  have h1 : pathCount (revVec (v - Pi.single (Fin.last (m + 2)) 1)) =
      pathCount (v - Pi.single (Fin.last (m + 2)) 1) := by
    refine (pathCount_eq_pathCount_revVec ?_).symm
    have hsum' : ∑ i : Fin (m + 3), (v - (Pi.single (Fin.last (m + 2)) 1 : Fin (m + 3) → ℤ)) i =
        (∑ i : Fin (m + 3), v i) - 1 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte]
    rw [hsum']; rcases hodd with ⟨r, hr⟩; exact ⟨r, by omega⟩
  have h2 : ∀ u : Fin (m + 1) → ℤ, Even (∑ j, u j) →
      pathCount (revVec (v - padInnerVec u - Pi.single (Fin.last (m + 2)) 1)) =
        pathCount (v - padInnerVec u - Pi.single (Fin.last (m + 2)) 1) := by
    intro u heu; refine (pathCount_eq_pathCount_revVec ?_).symm
    have hsum' : ∑ i : Fin (m + 3),
        (v - padInnerVec u - (Pi.single (Fin.last (m + 2)) 1 : Fin (m + 3) → ℤ)) i =
        (∑ i : Fin (m + 3), v i) - (∑ j : Fin (m + 1), u j) - 1 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte, sum_padInnerVec]
    rw [hsum']; rcases hodd with ⟨r, hr⟩; rcases heu with ⟨s, hs⟩; exact ⟨r - s, by omega⟩
  have hsum4 :
      (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)),
        (pathCount u : ℤ) *
          (pathCount (revVec (v - padInnerVec u - Pi.single (Fin.last (m + 2)) 1)) : ℤ)) =
      (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)),
        (pathCount u : ℤ) *
          (pathCount (v - padInnerVec u - Pi.single (Fin.last (m + 2)) 1) : ℤ)) :=
    finsum_congr fun u ↦ by by_cases he : u ≠ 0 ∧ Even (∑ j, u j) <;> simp [he, h2]
  have hlast : (⟨m + 3 - 1, by omega⟩ : Fin (m + 3)) = Fin.last (m + 2) := rfl
  have hzero : (⟨0, by omega⟩ : Fin (m + 3)) = 0 := rfl
  simp only [padInnerVecTo_eq_padInnerVec]; rw [hlast, hzero]
  rw [h1, hsum4, finsum_odd_ne_single_zero] at hraw; exact hraw

/-- Four-class recursion for `m^n_v = N(v)` when `n ≥ 3`, `v_1 v_n ≠ 0`, and `v · 1` is even
(Section 3, Theorem 3.8). -/
theorem pathCount_recursion_even {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℤ)
    (hv0 : v ⟨0, by omega⟩ ≠ 0) (hvn : v ⟨n - 1, by omega⟩ ≠ 0)
    (heven : Even (∑ i : Fin n, v i)) :
    (pathCount v : ℤ) =
      (pathCount (v - Pi.single ⟨n - 1, by omega⟩ 1 - Pi.single ⟨n - 2, by omega⟩ 1) : ℤ) +
        (pathCount (v - Pi.single ⟨0, by omega⟩ 1) : ℤ) +
        (∑ᶠ (u : Fin (n - 2) → ℤ) (_ : Odd (∑ j, u j)),
          (pathCount u : ℤ) *
            (pathCount (v - revVec (padInnerVecTo n (by omega) u) -
              Pi.single ⟨n - 1, by omega⟩ 1) : ℤ)) +
        (∑ᶠ (u : Fin (n - 2) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)),
          (pathCount u : ℤ) *
            (pathCount (v - revVec (padInnerVecTo n (by omega) u) -
              Pi.single ⟨0, by omega⟩ 1) : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hvn' : v (Fin.last (m + 2)) ≠ 0 := hvn
  have hrev0 : revVec v 0 ≠ 0 := by simpa [revVec_apply, Fin.rev_zero] using hvn'
  have hrevn : revVec v (Fin.last (m + 2)) ≠ 0 := by
    have hfl : Fin.rev (Fin.last (m + 2)) = (0 : Fin (m + 3)) := by ext; simp [Fin.rev]
    simpa [revVec_apply, hfl] using hv0
  have hraw := pathCount_recursion_raw (revVec v) hrev0 hrevn
  have h0 : pathCount (revVec v) = pathCount v := (pathCount_eq_pathCount_revVec heven).symm
  have hsingle0 : Pi.single (0 : Fin (m + 3)) (1 : ℤ) =
      revVec (Pi.single (Fin.last (m + 2)) 1) := by
    ext k; simp only [revVec_apply, Pi.single_apply, Fin.ext_iff, Fin.val_rev, Fin.val_last,
      Fin.val_zero]; split_ifs <;> omega
  have hsingle1 : Pi.single (⟨1, by omega⟩ : Fin (m + 3)) (1 : ℤ) =
      revVec (Pi.single (⟨m + 1, by omega⟩ : Fin (m + 3)) 1) := by
    ext k; simp only [revVec_apply, Pi.single_apply, Fin.ext_iff, Fin.val_rev]; split_ifs <;> omega
  have hsingleL : Pi.single (Fin.last (m + 2)) (1 : ℤ) =
      revVec (Pi.single (0 : Fin (m + 3)) 1) := by
    ext k; simp only [revVec_apply, Pi.single_apply, Fin.ext_iff, Fin.val_rev, Fin.val_last,
      Fin.val_zero]; split_ifs <;> omega
  have hrev_sub : ∀ a b : Fin (m + 3) → ℤ, revVec a - revVec b = revVec (a - b) :=
    fun a b ↦ funext fun k ↦ by simp [revVec_apply]
  have hc1 : pathCount (revVec v - Pi.single 0 1 - Pi.single ⟨1, by omega⟩ 1) =
      pathCount (v - Pi.single (Fin.last (m + 2)) 1 - Pi.single ⟨m + 1, by omega⟩ 1) := by
    rw [hsingle0, hsingle1, hrev_sub, hrev_sub]; refine (pathCount_eq_pathCount_revVec ?_).symm
    have hsum' : ∑ i : Fin (m + 3), (v - (Pi.single (Fin.last (m + 2)) 1 : Fin (m + 3) → ℤ) -
        (Pi.single ⟨m + 1, by omega⟩ 1 : Fin (m + 3) → ℤ)) i = (∑ i : Fin (m + 3), v i) - 2 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte]; omega
    rw [hsum']; rcases heven with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  have hc2 : pathCount (revVec (revVec v - Pi.single (Fin.last (m + 2)) 1)) =
      pathCount (v - Pi.single 0 1) := by rw [hsingleL, hrev_sub, revVec_revVec]
  have hc3 : ∀ u : Fin (m + 1) → ℤ, Odd (∑ j, u j) →
      pathCount (revVec v - padInnerVec u - Pi.single 0 1) =
        pathCount (v - revVec (padInnerVec u) - Pi.single (Fin.last (m + 2)) 1) := by
    intro u hou; conv_lhs => rw [← revVec_revVec (padInnerVec u)]
    rw [hsingle0, hrev_sub, hrev_sub]; refine (pathCount_eq_pathCount_revVec ?_).symm
    have hsum' : ∑ i : Fin (m + 3), (v - revVec (padInnerVec u) -
        (Pi.single (Fin.last (m + 2)) 1 : Fin (m + 3) → ℤ)) i =
        (∑ i : Fin (m + 3), v i) - (∑ j : Fin (m + 1), u j) - 1 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte, sum_revVec, sum_padInnerVec]
    rw [hsum']; rcases heven with ⟨r, hr⟩; rcases hou with ⟨s, hs⟩; exact ⟨r - s - 1, by omega⟩
  have hc4 : ∀ u : Fin (m + 1) → ℤ,
      pathCount (revVec (revVec v - padInnerVec u - Pi.single (Fin.last (m + 2)) 1)) =
        pathCount (v - revVec (padInnerVec u) - Pi.single 0 1) := by
    intro u; conv_lhs => rw [← revVec_revVec (padInnerVec u)]
    rw [hsingleL, hrev_sub, hrev_sub, revVec_revVec]
  have hsum3 :
      (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : Odd (∑ j, u j)),
        (pathCount u : ℤ) * (pathCount (revVec v - padInnerVec u - Pi.single 0 1) : ℤ)) =
      (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : Odd (∑ j, u j)),
        (pathCount u : ℤ) *
          (pathCount (v - revVec (padInnerVec u) - Pi.single (Fin.last (m + 2)) 1) : ℤ)) :=
    finsum_congr fun u ↦ by by_cases ho : Odd (∑ j, u j) <;> simp [ho, hc3]
  have hsum4 :
      (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)),
        (pathCount u : ℤ) *
          (pathCount (revVec (revVec v - padInnerVec u - Pi.single (Fin.last (m + 2)) 1)) : ℤ)) =
      (∑ᶠ (u : Fin (m + 1) → ℤ) (_ : u ≠ 0 ∧ Even (∑ j, u j)),
        (pathCount u : ℤ) * (pathCount (v - revVec (padInnerVec u) - Pi.single 0 1) : ℤ)) :=
    finsum_congr fun u ↦ by by_cases he : u ≠ 0 ∧ Even (∑ j, u j) <;> simp [he, hc4]
  have hlast : (⟨m + 3 - 1, by omega⟩ : Fin (m + 3)) = Fin.last (m + 2) := rfl
  have hpen : (⟨m + 3 - 2, by omega⟩ : Fin (m + 3)) = ⟨m + 1, by omega⟩ := rfl
  have hzero : (⟨0, by omega⟩ : Fin (m + 3)) = 0 := rfl
  simp only [padInnerVecTo_eq_padInnerVec]; rw [hlast, hpen, hzero]
  rw [h0, hc1, hc2, finsum_odd_ne_single_zero, hsum3, hsum4] at hraw; exact hraw

end Papers.arxiv_2106_06864
