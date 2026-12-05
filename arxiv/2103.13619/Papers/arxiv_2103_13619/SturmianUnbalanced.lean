module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Papers.arxiv_2103_13619.MechanicalWords

/-!
# Minimal Unbalanced Pairs, Central Words, and Balanced Crossovers

This module develops the combinatorial word-theoretic machinery for minimal unbalanced pairs,
central palindrome prefix counts, and balanced crossover obstructions used in the Morse–Hedlund
characterization of Sturmian words:

1. **Factor slicing**: `Papers.arxiv_2103_13619.factor_slice_of_natWord` shows that every
   contiguous slice of a factor of a right-infinite binary word is again a factor.
2. **Minimal unbalanced pairs**: `Papers.arxiv_2103_13619.minimal_unbalanced_pair` extracts, from
   any unbalanced right-infinite binary word, a palindrome `s` such that `0 s 0` and `1 s 1`
   are both factors and all factors of length at most `s.length + 1` are balanced.
3. **Central word prefix counts**: `Papers.arxiv_2103_13619.central_prefix_count_eq_div` proves
   that when `0 s` and `1 s` are jointly balanced for a palindrome `s`, the length
   `N = s.length + 2` and `1`-count `b` of `x = 0 s 1` are coprime, and every prefix of `x` has
   `1`-count `(k * b) / N`.
4. **Crossover obstruction**: `Papers.arxiv_2103_13619.no_crossover_false_aux` rules out any
   minimal crossover factor beginning with `s 0` and ending with `1 s` under balancedness up to
   length `s.length + 1`.

## Main declarations

- `Papers.arxiv_2103_13619.factor_slice_of_natWord`
- `Papers.arxiv_2103_13619.minimal_unbalanced_pair`
- `Papers.arxiv_2103_13619.central_prefix_count_eq_div`
- `Papers.arxiv_2103_13619.no_crossover_false_aux`

## Source correspondence

- `BalancedWords4.tex`, Section 1 (lines 46–58):
  - Minimal unbalanced pair extraction, central palindrome prefix `1`-count formula, and
    balanced crossover obstruction supporting the Morse–Hedlund theorem for Sturmian words:
    `Papers.arxiv_2103_13619.factor_slice_of_natWord`,
    `Papers.arxiv_2103_13619.minimal_unbalanced_pair`,
    `Papers.arxiv_2103_13619.central_prefix_count_eq_div`,
    `Papers.arxiv_2103_13619.no_crossover_false_aux`.

## Formalization Notes

None.
-/

public section

open List

namespace Papers.arxiv_2103_13619

section SturmianUnbalanced

private lemma drop_take_add (x : List Bool) (i a b : ℕ) :
    (x.drop i).take (a + b) = (x.drop i).take a ++ (x.drop (i + a)).take b := by
  rw [List.take_add, List.drop_drop]

/-- Every contiguous slice of a factor of a right-infinite binary word `w` is again a factor
of `w`. -/
theorem factor_slice_of_natWord {w : ℕ → Bool} {x : List Bool}
    (hx : IsFactorOfNatWord x w) {a b : ℕ} (hab : a + b ≤ x.length) :
    IsFactorOfNatWord ((x.drop a).take b) w := by
  rw [isFactorOfNatWord_def] at hx ⊢
  rcases hx with ⟨i, hi⟩
  refine ⟨i + a, ?_⟩
  rw [← hi, InfiniteWord.infSlice_drop, InfiniteWord.infSlice_take,
    InfiniteWord.length_infSlice, Nat.min_eq_left (by omega)]

private lemma first_list_mismatch {u v : List Bool} (hlu : u.length = v.length) (hne : u ≠ v) :
    ∃ k : ℕ, ∃ hk : k < u.length, u[k] ≠ v[k]'(hlu ▸ hk) ∧
      ∀ r (hr : r < k), u[r]'(hr.trans hk) = v[r]'(hlu ▸ (hr.trans hk)) := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ hk : k < u.length, u[k] ≠ v[k]'(hlu ▸ hk)
  have hP : ∃ k, P k := by
    by_contra hnone; push Not at hnone
    exact hne (List.ext_getElem hlu fun r hr _ ↦ by
      by_contra hrne; exact hnone r ⟨hr, hrne⟩)
  exact ⟨Nat.find hP, (Nat.find_spec hP).1, (Nat.find_spec hP).2, fun r hr ↦ by
    by_contra hrne
    exact Nat.find_min hP hr ⟨hr.trans (Nat.find_spec hP).1, hrne⟩⟩

private lemma min_unbalanced_mid_eq {w : ℕ → Bool} {m : ℕ} {u' v' : List Bool}
    (hlu' : u'.length = m) (hlv' : v'.length = m) (hcnt : u'.countTrue = v'.countTrue)
    (hu : IsFactorOfNatWord (true :: (u' ++ [true])) w)
    (hv : IsFactorOfNatWord (false :: (v' ++ [false])) w)
    (hmin : ∀ x y : List Bool, IsFactorOfNatWord x w → IsFactorOfNatWord y w →
      x.length = y.length → x.length ≤ m + 1 → |(x.countTrue : ℤ) - (y.countTrue : ℤ)| ≤ 1) :
    u' = v' := by
  by_contra hne
  obtain ⟨k, hk, hne_k, heq_lt⟩ := first_list_mismatch (hlu'.trans hlv'.symm) hne
  rw [hlu'] at hk
  have htk : u'.take k = v'.take k := by
    refine List.ext_getElem (by simp [hlu', hlv']) fun r hr _ ↦ ?_
    simp only [List.length_take, hlu'] at hr
    rw [List.getElem_take, List.getElem_take]
    exact heq_lt r (by omega)
  have huc : u' = u'.take k ++ u'[k] :: u'.drop (k + 1) := by
    have := List.take_append_drop k u'
    rw [List.drop_eq_getElem_cons (by omega)] at this
    exact this.symm
  have hvc : v' = v'.take k ++ v'[k] :: v'.drop (k + 1) := by
    have := List.take_append_drop k v'
    rw [List.drop_eq_getElem_cons (by omega)] at this
    exact this.symm
  cases huk : u'[k] <;> cases hvk : v'[k]
  · exact hne_k (by rw [huk, hvk])
  · have h1 := congrArg List.countTrue huc
    have h2 := congrArg List.countTrue hvc
    simp only [List.countTrue_append, List.countTrue_cons, huk, hvk, htk] at h1 h2
    have hdrop_cnt : (u'.drop (k + 1)).countTrue = (v'.drop (k + 1)).countTrue + 1 := by
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h1
      simp only [↓reduceIte] at h2
      omega
    have hu_suf : IsFactorOfNatWord (u'.drop (k + 1) ++ [true]) w := by
      have hs := factor_slice_of_natWord hu (a := k + 2) (b := m - k) (by simp [hlu']; omega)
      have heq : (((true :: (u' ++ [true])).drop (k + 2)).take (m - k)) =
          u'.drop (k + 1) ++ [true] := by
        have hlen : (u'.drop (k + 1) ++ [true]).length = m - k := by simp [hlu']; omega
        change ((u' ++ [true]).drop (k + 1)).take (m - k) = u'.drop (k + 1) ++ [true]
        rw [List.drop_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rwa [heq] at hs
    have hv_suf : IsFactorOfNatWord (v'.drop (k + 1) ++ [false]) w := by
      have hs := factor_slice_of_natWord hv (a := k + 2) (b := m - k) (by simp [hlv']; omega)
      have heq : (((false :: (v' ++ [false])).drop (k + 2)).take (m - k)) =
          v'.drop (k + 1) ++ [false] := by
        have hlen : (v'.drop (k + 1) ++ [false]).length = m - k := by simp [hlv']; omega
        change ((v' ++ [false]).drop (k + 1)).take (m - k) = v'.drop (k + 1) ++ [false]
        rw [List.drop_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rwa [heq] at hs
    have hbal := hmin (u'.drop (k + 1) ++ [true]) (v'.drop (k + 1) ++ [false]) hu_suf hv_suf
      (by simp [hlu', hlv']) (by simp [hlu'])
    simp only [List.countTrue_append, List.countTrue_cons, List.countTrue_nil] at hbal
    rw [abs_le] at hbal; omega
  · have hu_pre : IsFactorOfNatWord (true :: u'.take k ++ [true]) w := by
      have hs := factor_slice_of_natWord hu (a := 0) (b := k + 2) (by simp [hlu']; omega)
      have htk1 : u'.take (k + 1) = u'.take k ++ [true] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), huk]; rfl
      have heq' : ((true :: (u' ++ [true])).drop 0).take (k + 2) =
          true :: u'.take k ++ [true] := by
        rw [List.drop_zero, List.take_succ_cons, List.take_append_of_le_length (by omega), htk1]
        rfl
      rwa [heq'] at hs
    have hv_pre : IsFactorOfNatWord (false :: v'.take k ++ [false]) w := by
      have hs := factor_slice_of_natWord hv (a := 0) (b := k + 2) (by simp [hlv']; omega)
      have htk1 : v'.take (k + 1) = v'.take k ++ [false] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hvk]; rfl
      have heq' : ((false :: (v' ++ [false])).drop 0).take (k + 2) =
          false :: v'.take k ++ [false] := by
        rw [List.drop_zero, List.take_succ_cons, List.take_append_of_le_length (by omega), htk1]
        rfl
      rwa [heq'] at hs
    have hbal := hmin (true :: u'.take k ++ [true]) (false :: v'.take k ++ [false]) hu_pre hv_pre
      (by simp [hlu', hlv']) (by simp [hlu']; omega)
    rw [htk] at hbal
    have hc1 : (true :: v'.take k ++ [true]).countTrue = (v'.take k).countTrue + 2 := by
      simp [List.countTrue_cons, List.countTrue_append]
    have hc2 : (false :: v'.take k ++ [false]).countTrue = (v'.take k).countTrue := by
      simp [List.countTrue_cons, List.countTrue_append]
    rw [hc1, hc2, abs_le] at hbal
    omega
  · exact hne_k (by rw [huk, hvk])

private lemma min_unbalanced_pal {w : ℕ → Bool} {m : ℕ} {s : List Bool} (hls : s.length = m)
    (hu : IsFactorOfNatWord (true :: (s ++ [true])) w)
    (hv : IsFactorOfNatWord (false :: (s ++ [false])) w)
    (hmin : ∀ x y : List Bool, IsFactorOfNatWord x w → IsFactorOfNatWord y w →
      x.length = y.length → x.length ≤ m + 1 → |(x.countTrue : ℤ) - (y.countTrue : ℤ)| ≤ 1) :
    s.reverse = s := by
  by_contra hne
  have hne' : s ≠ s.reverse := fun h ↦ hne h.symm
  obtain ⟨k, hk, hne_k, heq_lt⟩ := first_list_mismatch (by simp [hls]) hne'
  rw [hls] at hk
  have hrev_get :
      ∀ r (hr : r < m), s.reverse[r]'(by simp [hls]; omega) = s[m - 1 - r]'(by omega) := by
    intro r hr; rw [List.getElem_reverse]; congr 1; omega
  rw [hrev_get k hk] at hne_k
  have hk_lt_mid : k < m - 1 - k := by
    by_contra hge
    rcases (by omega : k = m - 1 - k ∨ m - 1 - k < k) with h1 | h2
    · exact hne_k (by congr 1)
    · have h0 := heq_lt (m - 1 - k) h2
      rw [hrev_get (m - 1 - k) (by omega)] at h0
      have hidx : m - 1 - (m - 1 - k) = k := by omega
      have hs0 : s[m - 1 - (m - 1 - k)]'(by omega) = s[k]'(by omega) := by congr 1
      exact hne_k (h0.trans hs0).symm
  have htake_drop : (s.take k).countTrue = (s.drop (m - k)).countTrue := by
    have hrev : (s.take k).reverse = s.drop (m - k) := by
      refine List.ext_getElem (by simp [hls]; omega) fun r hr _ ↦ ?_
      simp only [List.length_reverse, List.length_take, hls] at hr
      rw [List.getElem_reverse, List.getElem_take, List.getElem_drop]
      have hlen_k : (s.take k).length = k := by simp [hls]; omega
      have h0 := heq_lt (k - 1 - r) (by omega)
      rw [hrev_get (k - 1 - r) (by omega)] at h0
      have hidx1 : (s.take k).length - 1 - r = k - 1 - r := by omega
      have hidx2 : m - 1 - (k - 1 - r) = m - k + r := by omega
      have hs1 : s[(s.take k).length - 1 - r]'(by omega) = s[k - 1 - r]'(by omega) := by congr 1
      have hs2 : s[m - 1 - (k - 1 - r)]'(by omega) = s[m - k + r]'(by omega) := by congr 1
      exact hs1.trans (h0.trans hs2)
    rw [← hrev, List.countTrue_reverse]
  have hpre_u : IsFactorOfNatWord (true :: s.take (m - 1 - k)) w := by
    have hs := factor_slice_of_natWord hu (a := 0) (b := m - k) (by simp [hls]; omega)
    have heq : ((true :: (s ++ [true])).drop 0).take (m - k) = true :: s.take (m - 1 - k) := by
      rw [List.drop_zero, show m - k = (m - 1 - k) + 1 by omega, List.take_succ_cons,
        List.take_append_of_le_length (by omega)]
    rwa [heq] at hs
  have hsuf_u : IsFactorOfNatWord (s.drop (k + 1) ++ [true]) w := by
    have hs := factor_slice_of_natWord hu (a := k + 2) (b := m - k) (by simp [hls]; omega)
    have heq : ((true :: (s ++ [true])).drop (k + 2)).take (m - k) = s.drop (k + 1) ++ [true] := by
      have hlen : (s.drop (k + 1) ++ [true]).length = m - k := by simp [hls]; omega
      change ((s ++ [true]).drop (k + 1)).take (m - k) = s.drop (k + 1) ++ [true]
      rw [List.drop_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rwa [heq] at hs
  have hpre_v : IsFactorOfNatWord (false :: s.take (m - 1 - k)) w := by
    have hs := factor_slice_of_natWord hv (a := 0) (b := m - k) (by simp [hls]; omega)
    have heq : ((false :: (s ++ [false])).drop 0).take (m - k) = false :: s.take (m - 1 - k) := by
      rw [List.drop_zero, show m - k = (m - 1 - k) + 1 by omega, List.take_succ_cons,
        List.take_append_of_le_length (by omega)]
    rwa [heq] at hs
  have hsuf_v : IsFactorOfNatWord (s.drop (k + 1) ++ [false]) w := by
    have hs := factor_slice_of_natWord hv (a := k + 2) (b := m - k) (by simp [hls]; omega)
    have heq :
        ((false :: (s ++ [false])).drop (k + 2)).take (m - k) = s.drop (k + 1) ++ [false] := by
      have hlen : (s.drop (k + 1) ++ [false]).length = m - k := by simp [hls]; omega
      change ((s ++ [false]).drop (k + 1)).take (m - k) = s.drop (k + 1) ++ [false]
      rw [List.drop_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rwa [heq] at hs
  have h1 := hmin _ _ hpre_u hsuf_v (by simp [hls]; omega) (by simp [hls])
  have h2 := hmin _ _ hsuf_u hpre_v (by simp [hls]; omega) (by simp [hls])
  have hc_pre_drop : ((s.take (m - 1 - k)).countTrue : ℤ) - ((s.drop (k + 1)).countTrue : ℤ) =
      (if s[k] then 1 else 0) - (if s[m - 1 - k] then 1 else 0) := by
    have hA : s.take (m - 1 - k) = s.take k ++ (s.drop k).take (m - 2 * k - 1) := by
      have := List.take_add (l := s) (i := k) (j := m - 2 * k - 1)
      rw [show k + (m - 2 * k - 1) = m - 1 - k by omega] at this; exact this
    have hB : s.drop (k + 1) = (s.drop (k + 1)).take (m - 2 * k - 1) ++ s.drop (m - k) := by
      have := List.take_append_drop (m - 2 * k - 1) (s.drop (k + 1))
      rw [List.drop_drop, show k + 1 + (m - 2 * k - 1) = m - k by omega] at this; exact this.symm
    have hC : (s.drop k).take (m - 2 * k - 1) = s[k] :: (s.drop (k + 1)).take (m - 2 * k - 2) := by
      rw [List.drop_eq_getElem_cons (by omega), show m - 2 * k - 1 = (m - 2 * k - 2) + 1 by omega,
        List.take_succ_cons]
    have hD : (s.drop (k + 1)).take (m - 2 * k - 1) =
        (s.drop (k + 1)).take (m - 2 * k - 2) ++ [s[m - 1 - k]] := by
      rw [show m - 2 * k - 1 = (m - 2 * k - 2) + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem (by simp [hls]; omega), List.getElem_drop]
      have hidx : k + 1 + (m - 2 * k - 2) = m - 1 - k := by omega
      have hget : s[k + 1 + (m - 2 * k - 2)]'(by omega) = s[m - 1 - k]'(by omega) := by congr 1
      rw [Option.toList_some, hget]
    have hAc := congrArg List.countTrue hA
    have hBc := congrArg List.countTrue hB
    rw [hC] at hAc
    rw [hD] at hBc
    simp only [List.countTrue_append, List.countTrue_cons, List.countTrue_nil] at hAc hBc
    have hAc' : ((s.take (m - 1 - k)).countTrue : ℤ) = (s.take k).countTrue +
        ((s.drop (k + 1)).take (m - 2 * k - 2)).countTrue + if s[k] then 1 else 0 := by
      cases hs_k : s[k] <;>
        simp only [hs_k, Bool.false_eq_true, ↓reduceIte, add_zero] at hAc ⊢ <;> omega
    have hBc' : ((s.drop (k + 1)).countTrue : ℤ) =
        ((s.drop (k + 1)).take (m - 2 * k - 2)).countTrue + (if s[m - 1 - k] then 1 else 0) +
          (s.drop (m - k)).countTrue := by
      cases hs_m : s[m - 1 - k] <;>
        simp only [hs_m, Bool.false_eq_true, ↓reduceIte, add_zero] at hBc ⊢ <;> omega
    omega
  have hc1a :
      ((true :: s.take (m - 1 - k)).countTrue : ℤ) = ((s.take (m - 1 - k)).countTrue : ℤ) + 1 := by
    simp [List.countTrue_cons]
  have hc1b : ((s.drop (k + 1) ++ [false]).countTrue : ℤ) = ((s.drop (k + 1)).countTrue : ℤ) := by
    simp [List.countTrue_append]
  have hc2a :
      ((s.drop (k + 1) ++ [true]).countTrue : ℤ) = ((s.drop (k + 1)).countTrue : ℤ) + 1 := by
    simp [List.countTrue_append]
  have hc2b :
      ((false :: s.take (m - 1 - k)).countTrue : ℤ) = ((s.take (m - 1 - k)).countTrue : ℤ) := by
    simp [List.countTrue_cons]
  rw [hc1a, hc1b, abs_le] at h1
  rw [hc2a, hc2b, abs_le] at h2
  cases hsk : s[k] <;> cases hsm : s[m - 1 - k] <;> simp only [hsk, hsm, ↓reduceIte,
    Bool.false_eq_true] at hc_pre_drop hne_k
  · exact hne_k rfl
  · omega
  · omega
  · exact hne_k rfl

/-- Any unbalanced right-infinite binary word `w` contains a minimal unbalanced pair of factors
`false :: s ++ [false]` and `true :: s ++ [true]` where `s` is a palindrome and all factors of
`w` of length at most `s.length + 1` are balanced. -/
theorem minimal_unbalanced_pair {w : ℕ → Bool} (hnot : ¬ IsBalancedNatWord w) :
    ∃ s : List Bool, s.reverse = s ∧
      IsFactorOfNatWord (false :: s ++ [false]) w ∧
      IsFactorOfNatWord (true :: s ++ [true]) w ∧
      (∀ u v : List Bool, IsFactorOfNatWord u w → IsFactorOfNatWord v w →
        u.length = v.length → u.length ≤ s.length + 1 →
        |(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1) := by
  have hex : ∃ n : ℕ, ∃ u v : List Bool, IsFactorOfNatWord u w ∧ IsFactorOfNatWord v w ∧
      u.length = n ∧ v.length = n ∧ ¬ (|(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1) := by
    rw [isBalancedNatWord_def] at hnot
    push Not at hnot
    rcases hnot with ⟨u, v, hu, hv, huv, hbad⟩
    exact ⟨u.length, u, v, hu, hv, rfl, huv.symm, not_le.2 hbad⟩
  classical
  let N := Nat.find hex
  have hN_spec := Nat.find_spec hex
  have hN_min : ∀ k < N, ∀ u v : List Bool, IsFactorOfNatWord u w → IsFactorOfNatWord v w →
      u.length = k → v.length = k → |(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1 := fun k hk ↦ by
    have := Nat.find_min hex hk
    push Not at this
    exact this
  rcases hN_spec with ⟨u0, v0, hu0, hv0, hlu0, hlv0, hbad0⟩
  change u0.length = N at hlu0
  change v0.length = N at hlv0
  have hN_ge2 : 2 ≤ N := by
    by_contra hlt
    rcases (by omega : N = 0 ∨ N = 1) with h0 | h1
    · rw [h0] at hlu0 hlv0
      have hu0_nil : u0 = [] := List.length_eq_zero_iff.1 hlu0
      have hv0_nil : v0 = [] := List.length_eq_zero_iff.1 hlv0
      rw [hu0_nil, hv0_nil] at hbad0
      simp at hbad0
    · rw [h1] at hlu0 hlv0
      have hcu : u0.countTrue ≤ 1 := (List.countTrue_le_length u0).trans_eq hlu0
      have hcv : v0.countTrue ≤ 1 := (List.countTrue_le_length v0).trans_eq hlv0
      apply hbad0; rw [abs_le]; omega
  obtain ⟨u, v, hu, hv, hlu, hlv, huv_diff⟩ :
      ∃ u v : List Bool, IsFactorOfNatWord u w ∧ IsFactorOfNatWord v w ∧
        u.length = N ∧ v.length = N ∧ v.countTrue + 2 ≤ u.countTrue := by
    rcases lt_or_ge 1 ((u0.countTrue : ℤ) - (v0.countTrue : ℤ)) with h1 | h1
    · exact ⟨u0, v0, hu0, hv0, hlu0, hlv0, by omega⟩
    · have h2 : (u0.countTrue : ℤ) - (v0.countTrue : ℤ) < -1 := by
        by_contra hge
        exact hbad0 (abs_le.2 ⟨by omega, by omega⟩)
      exact ⟨v0, u0, hv0, hu0, hlv0, hlu0, by omega⟩
  set m := N - 2
  have hN_eq : N = m + 2 := by omega
  have hdecomp : ∀ x : List Bool, x.length = m + 2 →
      ∃ hd tl : Bool, ∃ mid : List Bool, mid.length = m ∧ x = hd :: (mid ++ [tl]) := by
    intro x hx
    have hne : x ≠ [] := fun h ↦ by simp [h] at hx
    refine ⟨x.head hne, x.getLast hne, (x.drop 1).take m, by simp [hx], ?_⟩
    refine List.ext_getElem (by simp [hx]) fun r hr _ ↦ ?_
    rcases r with _ | r
    · simp [List.head_eq_getElem_zero]
    · simp only [List.getElem_cons_succ]
      rw [List.getElem_append]
      split_ifs with hrm
      · rw [List.getElem_take, List.getElem_drop]
        congr 1; omega
      · simp only [List.length_take, List.length_drop, hx] at hrm
        have hr_eq : r = m := by
          simp only [hx] at hr
          omega
        subst hr_eq; simp [List.getLast_eq_getElem, hx]
  obtain ⟨a, b, u', hlu', hu_split⟩ := hdecomp u (hlu.trans hN_eq)
  obtain ⟨c, d, v', hlv', hv_split⟩ := hdecomp v (hlv.trans hN_eq)
  have hpref : |(((a :: u').countTrue : ℤ) - ((c :: v').countTrue : ℤ))| ≤ 1 := by
    have hu_pre : IsFactorOfNatWord (a :: u') w := by
      have hs := factor_slice_of_natWord hu (a := 0) (b := m + 1) (by omega)
      have heq : (u.drop 0).take (m + 1) = a :: u' := by
        rw [List.drop_zero, hu_split, List.take_succ_cons, List.take_append_of_le_length (by omega),
          List.take_of_length_le hlu'.le]
      rwa [heq] at hs
    have hv_pre : IsFactorOfNatWord (c :: v') w := by
      have hs := factor_slice_of_natWord hv (a := 0) (b := m + 1) (by omega)
      have heq : (v.drop 0).take (m + 1) = c :: v' := by
        rw [List.drop_zero, hv_split, List.take_succ_cons, List.take_append_of_le_length (by omega),
          List.take_of_length_le hlv'.le]
      rwa [heq] at hs
    exact hN_min (m + 1) (by omega) _ _ hu_pre hv_pre (by simp [hlu']) (by simp [hlv'])
  have hsuf : |(((u' ++ [b]).countTrue : ℤ) - ((v' ++ [d]).countTrue : ℤ))| ≤ 1 := by
    have hu_suf : IsFactorOfNatWord (u' ++ [b]) w := by
      have hs := factor_slice_of_natWord hu (a := 1) (b := m + 1) (by omega)
      have heq : (u.drop 1).take (m + 1) = u' ++ [b] := by
        rw [hu_split, List.drop_succ_cons, List.drop_zero, List.take_of_length_le (by simp [hlu'])]
      rwa [heq] at hs
    have hv_suf : IsFactorOfNatWord (v' ++ [d]) w := by
      have hs := factor_slice_of_natWord hv (a := 1) (b := m + 1) (by omega)
      have heq : (v.drop 1).take (m + 1) = v' ++ [d] := by
        rw [hv_split, List.drop_succ_cons, List.drop_zero, List.take_of_length_le (by simp [hlv'])]
      rwa [heq] at hs
    exact hN_min (m + 1) (by omega) _ _ hu_suf hv_suf (by simp [hlu']) (by simp [hlv'])
  have hu_cnt : (u.countTrue : ℤ) = (if a then 1 else 0) + u'.countTrue + (if b then 1 else 0) := by
    rw [hu_split]; simp [List.countTrue_cons, List.countTrue_append]; omega
  have hv_cnt : (v.countTrue : ℤ) = (if c then 1 else 0) + v'.countTrue + (if d then 1 else 0) := by
    rw [hv_split]; simp [List.countTrue_cons, List.countTrue_append]; omega
  have hpref' := (abs_le.1 hpref).2
  have hsuf' := (abs_le.1 hsuf).2
  have hpa : ((a :: u').countTrue : ℤ) = u'.countTrue + if a then 1 else 0 := by
    simp [List.countTrue_cons]
  have hpc : ((c :: v').countTrue : ℤ) = v'.countTrue + if c then 1 else 0 := by
    simp [List.countTrue_cons]
  have hsb : ((u' ++ [b]).countTrue : ℤ) = u'.countTrue + if b then 1 else 0 := by
    simp [List.countTrue_append, List.countTrue_cons]
  have hsd : ((v' ++ [d]).countTrue : ℤ) = v'.countTrue + if d then 1 else 0 := by
    simp [List.countTrue_append, List.countTrue_cons]
  rw [hpa, hpc] at hpref'
  rw [hsb, hsd] at hsuf'
  have hdiff_z : (v.countTrue : ℤ) + 2 ≤ (u.countTrue : ℤ) := by exact_mod_cast huv_diff
  have ha_eq : a = true := by
    by_contra ha
    have haf : a = false := Bool.eq_false_iff.2 ha
    simp only [haf, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at hu_cnt hpref'
    have hb1 : (if b then (1 : ℤ) else 0) ≤ 1 := by cases b <;> simp
    have hc0 : (0 : ℤ) ≤ if c then 1 else 0 := by cases c <;> simp
    have hd0 : (0 : ℤ) ≤ if d then 1 else 0 := by cases d <;> simp
    omega
  have hb_eq : b = true := by
    by_contra hb
    have hbf : b = false := Bool.eq_false_iff.2 hb
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, add_zero] at hu_cnt hsuf'
    have ha1 : (if a then (1 : ℤ) else 0) ≤ 1 := by cases a <;> simp
    have hc0 : (0 : ℤ) ≤ if c then 1 else 0 := by cases c <;> simp
    have hd0 : (0 : ℤ) ≤ if d then 1 else 0 := by cases d <;> simp
    omega
  have hc_eq : c = false := by
    by_contra hc
    have hct : c = true := Bool.eq_true_of_not_eq_false hc
    simp only [hct, ↓reduceIte] at hv_cnt hpref'
    have ha1 : (if a then (1 : ℤ) else 0) ≤ 1 := by cases a <;> simp
    have hb1 : (if b then (1 : ℤ) else 0) ≤ 1 := by cases b <;> simp
    have hd0 : (0 : ℤ) ≤ if d then 1 else 0 := by cases d <;> simp
    omega
  have hd_eq : d = false := by
    by_contra hd
    have hdt : d = true := Bool.eq_true_of_not_eq_false hd
    simp only [hdt, ↓reduceIte] at hv_cnt hsuf'
    have ha1 : (if a then (1 : ℤ) else 0) ≤ 1 := by cases a <;> simp
    have hb1 : (if b then (1 : ℤ) else 0) ≤ 1 := by cases b <;> simp
    have hc0 : (0 : ℤ) ≤ if c then 1 else 0 := by cases c <;> simp
    omega
  have hcnt_eq : u'.countTrue = v'.countTrue := by
    subst ha_eq hb_eq hc_eq hd_eq
    simp only [↓reduceIte] at hu_cnt hv_cnt hpref' hsuf'
    omega
  have hu_eq' : u = true :: (u' ++ [true]) := by rw [hu_split, ha_eq, hb_eq]
  have hv_eq' : v = false :: (v' ++ [false]) := by rw [hv_split, hc_eq, hd_eq]
  have hmin_sub : ∀ x y : List Bool, IsFactorOfNatWord x w → IsFactorOfNatWord y w →
      x.length = y.length → x.length ≤ m + 1 → |(x.countTrue : ℤ) - (y.countTrue : ℤ)| ≤ 1 :=
    fun x y hx hy hxy hlen ↦ hN_min x.length (by omega) x y hx hy rfl hxy.symm
  have hu'_eq : u' = v' :=
    min_unbalanced_mid_eq hlu' hlv' hcnt_eq (hu_eq' ▸ hu) (hv_eq' ▸ hv) hmin_sub
  subst hu'_eq
  have hpal := min_unbalanced_pal hlu' (hu_eq' ▸ hu) (hv_eq' ▸ hv) hmin_sub
  have hv_f : IsFactorOfNatWord (false :: u' ++ [false]) w := by
    rw [List.cons_append, ← hv_eq']; exact hv
  have hu_t : IsFactorOfNatWord (true :: u' ++ [true]) w := by
    rw [List.cons_append, ← hu_eq']; exact hu
  exact ⟨u', hpal, hv_f, hu_t,
    fun x y hx hy hxy hlen ↦ hmin_sub x y hx hy hxy (by rwa [hlu'] at hlen)⟩

/-- If `s` is a palindrome such that factors of `false :: s` and `true :: s` are jointly
balanced, then for `x = false :: (s ++ [true])`, `N = s.length + 2`, and `b = x.countTrue`,
`N` and `b` are coprime and every length-`k` prefix of `x` has `1`-count `(k * b) / N`. -/
theorem central_prefix_count_eq_div {s : List Bool} (hpal : s.reverse = s)
    (hbal : ∀ u v : List Bool, (u <:+: (false :: s) ∨ u <:+: (true :: s)) →
      (v <:+: (false :: s) ∨ v <:+: (true :: s)) → u.length = v.length →
      |(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1) :
    let x := false :: (s ++ [true])
    let N := s.length + 2
    let b := x.countTrue
    Nat.Coprime N b ∧
      ∀ k ≤ N, (x.take k).countTrue = (k * b) / N := by
  intro x N b
  set m := s.length
  have hx_len : x.length = N := by simp [x, N]
  have hb_ge1 : 1 ≤ b := by
    have : b = s.countTrue + 1 := by simp [b, x, List.countTrue_cons, List.countTrue_append]
    omega
  have hb_ltN : b < N := by
    have hle : s.countTrue ≤ m := s.countTrue_le_length
    have : b = s.countTrue + 1 := by simp [b, x, List.countTrue_cons, List.countTrue_append]
    omega
  let p : ℕ → ℕ := fun k ↦ (x.take k).countTrue
  have hp0 : p 0 = 0 := by simp [p]
  have hpN : p N = b := by dsimp only [p, b]; rw [← hx_len, List.take_length]
  have hsuf_eq : ∀ k, 1 ≤ k → k < N → (x.drop (N - k)).countTrue = p k + 1 := by
    intro k hk1 hkN
    have hrev_drop : x.drop (N - k) = (s.take (k - 1)).reverse ++ [true] := by
      have h1 : x.drop (N - k) = s.drop (m - (k - 1)) ++ [true] := by
        have hpos : 1 ≤ N - k := by omega
        rw [show N - k = (m - (k - 1)) + 1 by omega, show x = false :: (s ++ [true]) from rfl,
          List.drop_succ_cons, List.drop_append_of_le_length (by omega)]
      rw [h1]
      congr 1
      refine List.ext_getElem (by simp; omega) fun r hr _ ↦ ?_
      rw [List.length_drop] at hr
      rw [List.getElem_drop, List.getElem_reverse, List.getElem_take]
      have hrev_eq : s[m - (k - 1) + r]'(by omega) = s.reverse[m - (k - 1) + r]'(by simp; omega) :=
        by simp only [hpal]
      rw [hrev_eq, List.getElem_reverse]
      simp only [List.length_take]
      congr 1; omega
    have hpre_eq : x.take k = false :: s.take (k - 1) := by
      rw [show k = (k - 1) + 1 by omega, show x = false :: (s ++ [true]) from rfl,
        List.take_succ_cons, List.take_append_of_le_length (by omega), Nat.add_sub_cancel]
    rw [hrev_drop, List.countTrue_append, List.countTrue_reverse]
    change (s.take (k - 1)).countTrue + 1 = (x.take k).countTrue + 1
    rw [hpre_eq]; simp [List.countTrue_cons]
  have hsym : ∀ k, 1 ≤ k → k < N → p k + p (N - k) = b - 1 := by
    intro k hk1 hkN
    have hsp := congrArg List.countTrue (List.take_append_drop k x)
    rw [List.countTrue_append] at hsp
    have hdrop := hsuf_eq (N - k) (by omega) (by omega)
    rw [show N - (N - k) = k by omega] at hdrop
    change p k + (x.drop k).countTrue = b at hsp
    omega
  have hfac_range : ∀ a l : ℕ, 1 ≤ l → l ≤ m + 1 → a + l ≤ N →
      p l ≤ ((x.drop a).take l).countTrue ∧ ((x.drop a).take l).countTrue ≤ p l + 1 := by
    intro a l hl1 hlN haN
    have hpre_in : x.take l <:+: (false :: s) := by
      have h1 : x.take l = (false :: s).take l := by
        rw [show x = false :: (s ++ [true]) from rfl, ← List.cons_append,
          List.take_append_of_le_length (by simp; omega)]
      rw [h1]; exact (List.take_prefix l _).isInfix
    have h1s_in : (true :: s.take (l - 1)) <:+: (true :: s) := by
      have h1 : true :: s.take (l - 1) = (true :: s).take l := by
        rw [show l = (l - 1) + 1 by omega, List.take_succ_cons, Nat.add_sub_cancel]
      rw [h1]; exact (List.take_prefix l _).isInfix
    have h1s_cnt : (true :: s.take (l - 1)).countTrue = p l + 1 := by
      have hpre_eq : x.take l = false :: s.take (l - 1) := by
        rw [show l = (l - 1) + 1 by omega, show x = false :: (s ++ [true]) from rfl,
          List.take_succ_cons, List.take_append_of_le_length (by omega), Nat.add_sub_cancel]
      change (true :: s.take (l - 1)).countTrue = (x.take l).countTrue + 1
      rw [hpre_eq]; simp [List.countTrue_cons]
    have hlen_u : ((x.drop a).take l).length = l := by simp [hx_len]; omega
    have hlen_pre : (x.take l).length = l := by simp [hx_len]; omega
    have hlen_1s : (true :: s.take (l - 1)).length = l := by simp; omega
    rcases (by omega : a + l ≤ m + 1 ∨ 1 ≤ a) with hleft | hright
    · have hu_in : (x.drop a).take l <:+: (false :: s) := by
        have h1 : (x.drop a).take l = ((false :: s).drop a).take l := by
          rw [show x = false :: (s ++ [true]) from rfl, ← List.cons_append,
            List.drop_append_of_le_length (by simp; omega),
            List.take_append_of_le_length (by simp; omega)]
        rw [h1]; exact (List.take_prefix l _).isInfix.trans (List.drop_suffix a _).isInfix
      have hbal1 := abs_le.1 (hbal _ _ (Or.inl hu_in) (Or.inl hpre_in) (hlen_u.trans hlen_pre.symm))
      have hbal2 := abs_le.1 (hbal _ _ (Or.inl hu_in) (Or.inr h1s_in) (hlen_u.trans hlen_1s.symm))
      rw [h1s_cnt] at hbal2
      dsimp only [p] at hbal2 ⊢
      change -(1 : ℤ) ≤ _ ∧ _ ≤ 1 at hbal1
      omega
    · have hu_rev_in : ((x.drop a).take l).reverse <:+: (true :: s) := by
        have hsub : (x.drop a).take l <:+: (s ++ [true]) := by
          have h1 : (x.drop a).take l = ((s ++ [true]).drop (a - 1)).take l := by
            rw [show a = (a - 1) + 1 by omega, show x = false :: (s ++ [true]) from rfl,
              List.drop_succ_cons, Nat.add_sub_cancel]
          rw [h1]; exact (List.take_prefix l _).isInfix.trans (List.drop_suffix (a - 1) _).isInfix
        have hrev_sub := List.reverse_infix.2 hsub
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append, hpal] at hrev_sub
        exact hrev_sub
      have hlen_rev : ((x.drop a).take l).reverse.length = l := by simp [hlen_u]
      have hbal1 :=
        abs_le.1 (hbal _ _ (Or.inr hu_rev_in) (Or.inl hpre_in) (hlen_rev.trans hlen_pre.symm))
      have hbal2 :=
        abs_le.1 (hbal _ _ (Or.inr hu_rev_in) (Or.inr h1s_in) (hlen_rev.trans hlen_1s.symm))
      rw [List.countTrue_reverse] at hbal1 hbal2
      rw [h1s_cnt] at hbal2
      dsimp only [p] at hbal2 ⊢
      omega
  have hp_subadd : ∀ i j : ℕ, i + j < N → p i + p j ≤ p (i + j) ∧ p (i + j) ≤ p i + p j + 1 := by
    intro i j hij
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hp0]
    · have hadd := take_countTrue_add x i j
      have hfac := hfac_range i j hj (by omega) (by omega)
      change p (i + j) = p i + ((x.drop i).take j).countTrue at hadd
      omega
  let P : ℕ → ℕ := fun k ↦ (k / N) * b + p (k % N)
  have hP_add : ∀ i j : ℕ, P i + P j ≤ P (i + j) ∧ P (i + j) ≤ P i + P j + 1 := by
    intro i j
    set q₁ := i / N; set r₁ := i % N
    set q₂ := j / N; set r₂ := j % N
    have hr₁ : r₁ < N := Nat.mod_lt i (by omega)
    have hr₂ : r₂ < N := Nat.mod_lt j (by omega)
    have hi_eq : i = q₁ * N + r₁ := by
      dsimp only [q₁, r₁]; linarith [Nat.div_add_mod i N]
    have hj_eq : j = q₂ * N + r₂ := by
      dsimp only [q₂, r₂]; linarith [Nat.div_add_mod j N]
    have hP_step : ∀ q r : ℕ, r < N → P (q * N + r) = q * b + p r := fun q r hr ↦ by
      dsimp only [P]
      rw [Nat.mul_comm q N, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt hr, Nat.add_zero,
        Nat.mul_comm N q, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
    rw [hi_eq, hj_eq, hP_step q₁ r₁ hr₁, hP_step q₂ r₂ hr₂]
    by_cases hlt : r₁ + r₂ < N
    · rw [show q₁ * N + r₁ + (q₂ * N + r₂) = (q₁ + q₂) * N + (r₁ + r₂) by ring,
        hP_step (q₁ + q₂) (r₁ + r₂) hlt]
      have hs := hp_subadd r₁ r₂ hlt
      rw [Nat.add_mul]; omega
    · by_cases heq : r₁ + r₂ = N
      · rw [show q₁ * N + r₁ + (q₂ * N + r₂) = (q₁ + q₂ + 1) * N + 0 by linarith,
          hP_step (q₁ + q₂ + 1) 0 (by omega), hp0, Nat.add_zero]
        have hsym1 := hsym r₁ (by omega) hr₁
        rw [show N - r₁ = r₂ by omega] at hsym1
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      · set r := r₁ + r₂ - N
        have hr_pos : 1 ≤ r := by omega
        have hr_lt : r < N := by omega
        rw [show q₁ * N + r₁ + (q₂ * N + r₂) = (q₁ + q₂ + 1) * N + r by
          have : r₁ + r₂ = N + r := by omega
          linarith, hP_step (q₁ + q₂ + 1) r hr_lt]
        have hs := hp_subadd (N - r₁) (N - r₂) (by omega)
        rw [show (N - r₁) + (N - r₂) = N - r by omega] at hs
        have hs1 := hsym r₁ (by omega) hr₁
        have hs2 := hsym r₂ (by omega) hr₂
        have hsr := hsym r hr_pos hr_lt
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  have hP_mul : ∀ n k : ℕ, 1 ≤ n → n * P k ≤ P (n * k) ∧ P (n * k) ≤ n * P k + (n - 1) := by
    intro n k hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · simp
      · have ih' := ih hn'
        have ha := hP_add (n * k) k
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
        omega
  have hp_div : ∀ k ≤ N, p k = (k * b) / N := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hkN
    · rw [hpN, Nat.mul_div_cancel_left b (by omega)]
    · have hPk : P k = p k := by
        dsimp only [P]; rw [Nat.div_eq_of_lt hkN, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hkN]
      have hPNk : P (N * k) = k * b := by
        dsimp only [P]
        rw [Nat.mul_div_right k (by omega), Nat.mul_mod_right, hp0, Nat.add_zero]
      have hm := hP_mul N k (by omega)
      rw [hPk, hPNk] at hm
      have hdiv_ge : p k ≤ (k * b) / N :=
        (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact hm.1)
      have hdiv_lt : (k * b) / N < p k + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).2
          (by rw [Nat.mul_comm (p k + 1) N, Nat.mul_add, Nat.mul_one]; omega)
      omega
  have hcop : Nat.Coprime N b := by
    rw [Nat.Coprime]
    by_contra hne
    set g := Nat.gcd N b
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
    have hg_ge2 : 2 ≤ g := by omega
    have hg_dvdN : g ∣ N := Nat.gcd_dvd_left N b
    have hg_dvdb : g ∣ b := Nat.gcd_dvd_right N b
    set k := N / g
    have hk_ge1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvdN) hg_pos
    have hk_ltN : k < N := Nat.div_lt_self (by omega) (by omega)
    have hkb : k * b = (b / g) * N := by
      rcases hg_dvdN with ⟨qN, hqN⟩
      rcases hg_dvdb with ⟨qb, hqb⟩
      have h1 : k = qN := by dsimp [k]; rw [hqN, Nat.mul_div_right _ hg_pos]
      have h2 : b / g = qb := by rw [hqb, Nat.mul_div_right _ hg_pos]
      rw [h1, h2, hqN, hqb]; ring
    have hpk : p k = b / g := by
      rw [hp_div k hk_ltN.le, hkb, Nat.mul_div_cancel _ (by omega)]
    have hpk' : p (N - k) = b - b / g := by
      have hmul : (N - k) * b = (b - b / g) * N := by
        have hle : b / g ≤ b := Nat.div_le_self b g
        zify [hk_ltN.le, hle]
        have hkb_z : (k : ℤ) * (b : ℤ) = ((b / g : ℕ) : ℤ) * (N : ℤ) := by exact_mod_cast hkb
        linarith
      rw [hp_div (N - k) (by omega), hmul, Nat.mul_div_cancel _ (by omega)]
    have hsym_k := hsym k hk_ge1 hk_ltN
    have hbg_le : b / g ≤ b := Nat.div_le_self b g
    omega
  exact ⟨hcop, hp_div⟩

/-- No crossover word `W` starting with `s ++ [false]`, ending with `true :: s`, and avoiding
interior occurrences of `s` can preserve balancedness up to length `s.length + 1` together with
`false :: s` and `true :: s` when `s` is a palindrome. -/
theorem no_crossover_false_aux {s W : List Bool} (hpal : s.reverse = s)
    (hpre : W.take (s.length + 1) = s ++ [false])
    (hsuf : W.drop (W.length - (s.length + 1)) = true :: s)
    (hW_len : s.length + 2 ≤ W.length)
    (hno_int : ∀ r, 1 ≤ r → r < W.length - s.length → (W.drop r).take s.length ≠ s)
    (hbal : ∀ u v : List Bool, (u <:+: W ∨ u <:+: (false :: s) ∨ u <:+: (true :: s)) →
      (v <:+: W ∨ v <:+: (false :: s) ∨ v <:+: (true :: s)) →
      u.length = v.length → u.length ≤ s.length + 1 →
      |(u.countTrue : ℤ) - (v.countTrue : ℤ)| ≤ 1) : False := by
  set m := s.length
  set x := false :: (s ++ [true])
  set N := m + 2
  set b := x.countTrue
  have hW_ge : 2 * m + 2 ≤ W.length := by
    by_contra hlt
    have hlt' : W.length ≤ 2 * m + 1 := by omega
    set d := W.length - m
    have hd_ge2 : 2 ≤ d := by omega
    have hd_le : d ≤ m + 1 := by omega
    have hW_pre_get :
        ∀ i (hi : i < m + 1), W[i]'(by omega) = (s ++ [false])[i]'(by simp; omega) := by
      intro i hi
      have h1 := List.getElem_take (xs := W) (i := i) (j := m + 1) (h := by simp; omega)
      have h2 : (W.take (m + 1))[i]'(by simp; omega) = (s ++ [false])[i]'(by simp; omega) := by
        simp [hpre]
      exact h1.symm.trans h2
    have hW_suf_get : ∀ i (hi : i < m + 1),
        W[W.length - (m + 1) + i]'(by omega) = (true :: s)[i]'(by simp; omega) := by
      intro i hi
      have h1 :=
        List.getElem_drop (xs := W) (i := W.length - (m + 1)) (j := i) (h := by simp; omega)
      have h2 :
          (W.drop (W.length - (m + 1)))[i]'(by simp; omega) = (true :: s)[i]'(by simp; omega) := by
        simp [hsuf]
      exact h1.symm.trans h2
    have hW_dm : W[d - 1]'(by omega) = true := by
      have h1 := hW_suf_get 0 (by omega)
      have hget : W[d - 1]'(by omega) = W[W.length - (m + 1) + 0]'(by omega) := by congr 1
      exact hget.trans (by simpa using h1)
    have hW_m : W[m]'(by omega) = false := by
      have h1 := hW_pre_get m (by omega)
      simpa [m] using h1
    rcases eq_or_lt_of_le hd_le with hd_eq | hd_lt
    · have hget : W[d - 1]'(by omega) = W[m]'(by omega) := by congr 1; omega
      rw [hW_dm, hW_m] at hget; exact Bool.noConfusion hget
    · have hs_dm : s[d - 1]'(by omega) = true := by
        have h1 := hW_pre_get (d - 1) (by omega)
        rw [List.getElem_append_left (by omega)] at h1
        exact h1.symm.trans hW_dm
      have hs_md : s[m - d]'(by omega) = false := by
        have h1 := hW_suf_get (m - d + 1) (by omega)
        have hget : W[W.length - (m + 1) + (m - d + 1)]'(by omega) = W[m]'(by omega) := by
          congr 1; omega
        rw [hget, hW_m] at h1
        simpa using h1.symm
      have hrev_eq : s[d - 1]'(by omega) = s.reverse[d - 1]'(by simp; omega) := by
        simp only [hpal]
      rw [List.getElem_reverse] at hrev_eq
      have hget : s[s.length - 1 - (d - 1)]'(by omega) = s[m - d]'(by omega) := by
        congr 1; omega
      rw [hget, hs_dm, hs_md] at hrev_eq
      exact Bool.noConfusion hrev_eq
  have hcentral := central_prefix_count_eq_div hpal fun u v hu hv huv ↦
    hbal u v (Or.inr hu) (Or.inr hv) huv (by
      rcases hu with h1 | h1
      · exact h1.length_le.trans (by simp [m])
      · exact h1.length_le.trans (by simp [m]))
  rcases hcentral with ⟨hcop, hdiv⟩
  have hb_ge1 : 1 ≤ b := by
    have : b = s.countTrue + 1 := by simp [b, x, List.countTrue_cons, List.countTrue_append]
    omega
  have hb_ltN : b < N := by
    have hle : s.countTrue ≤ m := s.countTrue_le_length
    have : b = s.countTrue + 1 := by simp [b, x, List.countTrue_cons, List.countTrue_append]
    omega
  have hW_wt : ∀ a l : ℕ, 1 ≤ l → l ≤ m + 1 → a + l ≤ W.length →
      (l * b) / N ≤ ((W.drop a).take l).countTrue ∧
        ((W.drop a).take l).countTrue ≤ (l * b) / N + 1 := by
    intro a l hl1 hlN haW
    have hu_in : (W.drop a).take l <:+: W :=
      (List.take_prefix l _).isInfix.trans (List.drop_suffix a _).isInfix
    have h0_in : false :: s.take (l - 1) <:+: (false :: s) := by
      have h1 : false :: s.take (l - 1) = (false :: s).take l := by
        rw [show l = (l - 1) + 1 by omega, List.take_succ_cons, Nat.add_sub_cancel]
      rw [h1]; exact (List.take_prefix l _).isInfix
    have h1_in : true :: s.take (l - 1) <:+: (true :: s) := by
      have h1 : true :: s.take (l - 1) = (true :: s).take l := by
        rw [show l = (l - 1) + 1 by omega, List.take_succ_cons, Nat.add_sub_cancel]
      rw [h1]; exact (List.take_prefix l _).isInfix
    have h0_cnt : (false :: s.take (l - 1)).countTrue = (l * b) / N := by
      have hxl : x.take l = false :: s.take (l - 1) := by
        rw [show l = (l - 1) + 1 by omega, show x = false :: (s ++ [true]) from rfl,
          List.take_succ_cons, List.take_append_of_le_length (by omega), Nat.add_sub_cancel]
      rw [← hxl]; exact hdiv l (by omega)
    have h1_cnt : (true :: s.take (l - 1)).countTrue = (l * b) / N + 1 := by
      have : (true :: s.take (l - 1)).countTrue = (false :: s.take (l - 1)).countTrue + 1 := by
        simp [List.countTrue_cons]
      rw [this, h0_cnt]
    have hlu : ((W.drop a).take l).length = l := by simp; omega
    have hl0 : (false :: s.take (l - 1)).length = l := by simp; omega
    have hl1' : (true :: s.take (l - 1)).length = l := by simp; omega
    have hb1 :=
      abs_le.1 (hbal _ _ (Or.inl hu_in) (Or.inr (Or.inl h0_in)) (hlu.trans hl0.symm) (by omega))
    have hb2 :=
      abs_le.1 (hbal _ _ (Or.inl hu_in) (Or.inr (Or.inr h1_in)) (hlu.trans hl1'.symm) (by omega))
    rw [h0_cnt] at hb1; rw [h1_cnt] at hb2
    omega
  have hs_get : ∀ i (hi : i < m),
      s[i]'(by omega) = decide (((i + 2) * b) / N > ((i + 1) * b) / N) := by
    intro i hi
    have htk := take_countTrue_add x (i + 1) 1
    have hslice : (x.drop (i + 1)).take 1 = [s[i]'(by omega)] := by
      refine List.ext_getElem (by simp [x]; omega) fun r hr _ ↦ ?_
      simp only [List.length_take, List.length_drop, List.length_cons, List.length_append, x] at hr
      have hr0 : r = 0 := by omega
      subst hr0
      rw [List.getElem_take, List.getElem_drop, List.getElem_singleton]
      simp only [x, Nat.add_zero, List.getElem_cons_succ, List.getElem_append_left hi]
    rw [hslice, List.countTrue_cons, List.countTrue_nil, hdiv (i + 2) (by omega),
      hdiv (i + 1) (by omega)] at htk
    cases hsi : s[i]'(by omega)
    · simp only [hsi, Bool.false_eq_true, ↓reduceIte, add_zero] at htk
      change ((i + 2) * b) / N = ((i + 1) * b) / N at htk
      rw [eq_comm, decide_eq_false_iff_not]; omega
    · simp only [hsi, ↓reduceIte] at htk
      change ((i + 2) * b) / N = ((i + 1) * b) / N + 1 at htk
      rw [eq_comm, decide_eq_true_iff]; omega
  have hs_slice_cnt : ∀ j l : ℕ, j + l ≤ m →
      ((s.drop j).take l).countTrue = ((j + l + 1) * b) / N - ((j + 1) * b) / N := by
    intro j l hjl
    have h1 := take_countTrue_add x (j + 1) l
    have h2 : (x.drop (j + 1)).take l = (s.drop j).take l := by
      rw [show x = false :: (s ++ [true]) from rfl, List.drop_succ_cons,
        List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega)]
    rw [h2, show j + 1 + l = j + l + 1 by omega, hdiv (j + l + 1) (by omega),
      hdiv (j + 1) (by omega)] at h1
    change ((j + l + 1) * b) / N = ((j + 1) * b) / N + ((s.drop j).take l).countTrue at h1
    omega
  by_cases ha1 : b = N - 1
  · have hs_all_true : ∀ i (hi : i < m), s[i]'(by omega) = true := fun i hi ↦ by
      rw [hs_get i hi, ha1]
      have h1 : ((i + 1) * (N - 1)) / N = i := by
        have hm1 : (i + 1) * (N - 1) = N * i + (N - (i + 1)) := by
          zify [show 1 ≤ N by omega, show i + 1 ≤ N by omega]; ring
        rw [hm1, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have h2 : ((i + 2) * (N - 1)) / N = i + 1 := by
        have hm2 : (i + 2) * (N - 1) = N * (i + 1) + (N - (i + 2)) := by
          zify [show 1 ≤ N by omega, show i + 2 ≤ N by omega]; ring
        rw [hm2, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [h1, h2, decide_eq_true_iff]; omega
    have hW_m_false : W[m]'(by omega) = false := by
      have h1 := List.getElem_take (xs := W) (i := m) (j := m + 1) (h := by simp; omega)
      have h2 : (W.take (m + 1))[m]'(by simp; omega) = (s ++ [false])[m]'(by simp [m]) := by
        simp [hpre]
      have h3 : (s ++ [false])[m]'(by simp [m]) = false := by
        rw [List.getElem_append_right (by omega)]; simp [m]
      exact h1.symm.trans (h2.trans h3)
    have hW_blk_cnt := (hW_wt m (m + 1) (by omega) le_rfl (by omega)).1
    have hdiv_m : ((m + 1) * b) / N = m := by
      rw [ha1]
      have hm1 : (m + 1) * (N - 1) = N * m + 1 := by
        have : N - 1 = m + 1 := by omega
        rw [this, show N = m + 2 from rfl]; ring
      rw [hm1, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hdiv_m] at hW_blk_cnt
    have hW_drop_true : (W.drop (m + 1)).take m = s := by
      have hsp : (W.drop m).take (m + 1) = false :: (W.drop (m + 1)).take m := by
        rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, hW_m_false]
      rw [hsp, List.countTrue_cons] at hW_blk_cnt
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hW_blk_cnt
      have hcnt_m : ((W.drop (m + 1)).take m).countTrue = m := by
        have hle := ((W.drop (m + 1)).take m).countTrue_le_length
        simp only [List.length_take, List.length_drop] at hle; omega
      refine List.ext_getElem (by simp [m]; omega) fun r hr _ ↦ ?_
      simp only [List.length_take, List.length_drop] at hr
      rw [hs_all_true r (by omega)]
      by_contra hrf
      have hrf' : ((W.drop (m + 1)).take m)[r]'(by simp; omega) = false :=
        Bool.eq_false_iff.2 hrf
      have hsplit := List.take_append_drop r ((W.drop (m + 1)).take m)
      have hlen_r : r < ((W.drop (m + 1)).take m).length := by
        simp only [List.length_take, List.length_drop]; omega
      have hdrop_r := List.drop_eq_getElem_cons (l := (W.drop (m + 1)).take m) hlen_r
      rw [hdrop_r, hrf'] at hsplit
      have hc := congrArg List.countTrue hsplit
      rw [List.countTrue_append, List.countTrue_cons] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hc
      have hle1 := (((W.drop (m + 1)).take m).take r).countTrue_le_length
      have hle2 := (((W.drop (m + 1)).take m).drop (r + 1)).countTrue_le_length
      simp only [List.length_take, List.length_drop] at hle1 hle2
      omega
    exact hno_int (m + 1) (by omega) (by omega) hW_drop_true
  · have hb_le_m : b ≤ m := by omega
    have hbez : (N : ℤ) * Nat.gcdA N b + (b : ℤ) * Nat.gcdB N b = 1 := by
      have := Nat.gcd_eq_gcd_ab N b; rw [hcop.gcd_eq_one] at this; push_cast at this; linarith
    set q : ℕ := (Nat.gcdB N b % (N : ℤ)).toNat
    have hq_mod : ((Nat.gcdB N b % (N : ℤ)) : ℤ) = (q : ℤ) :=
      (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))).symm
    have hq_lt : q < N := by
      have := Int.emod_lt_of_pos (Nat.gcdB N b) (by omega : (0 : ℤ) < N); omega
    have hqb_mod : (q * b) % N = 1 := by
      have hz : ((q : ℤ) * (b : ℤ)) % (N : ℤ) = 1 := by
        rw [← hq_mod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        have h1 : Nat.gcdB N b * (b : ℤ) = 1 + (N : ℤ) * (-Nat.gcdA N b) := by linarith
        rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have hcast : (((q * b) % N : ℕ) : ℤ) = ((q : ℤ) * (b : ℤ)) % (N : ℤ) := by
        rw [Int.natCast_emod, Int.natCast_mul]
      omega
    have hq_pos : 1 ≤ q := by
      by_contra h0; have : q = 0 := by omega
      rw [this, Nat.zero_mul, Nat.zero_mod] at hqb_mod; omega
    have hq_le_m : q ≤ m := by
      by_contra hgt
      have hq_eq : q = N - 1 := by omega
      have hmul : q * b = (b - 1) * N + (N - b) := by
        zify [show 1 ≤ N by omega, show 1 ≤ b by omega, hb_ltN.le, hq_eq]; ring
      rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hqb_mod
      omega
    set p := N - q
    have hp_ge2 : 2 ≤ p := by omega
    have hp_le : p ≤ m + 1 := by omega
    set rq := (q * b) / N
    have hqb_eq : q * b = rq * N + 1 := by
      have := Nat.div_add_mod (q * b) N; rw [hqb_mod, Nat.mul_comm] at this; exact this.symm
    set rp := (p * b + 1) / N
    have hpb_eq : p * b + 1 = rp * N := by
      have hsum : p * b + 1 + q * b = b * N + 1 := by
        have : p + q = N := by omega
        calc p * b + 1 + q * b = (p + q) * b + 1 := by ring
          _ = b * N + 1 := by rw [this, Nat.mul_comm]
      have hdvd : N ∣ p * b + 1 := ⟨b - rq, by
        zify [show rq ≤ b by
          have : rq * N ≤ b * N := by nlinarith
          exact Nat.le_of_mul_le_mul_right this (by omega)]
        have h1 : (p : ℤ) * b + 1 + ((q * b : ℕ) : ℤ) = (b : ℤ) * N + 1 := by
          exact_mod_cast hsum
        rw [hqb_eq] at h1; push_cast at h1; linarith⟩
      exact (Nat.div_mul_cancel hdvd).symm
    have hrp_ge1 : 1 ≤ rp := by nlinarith
    have hpb_div : (p * b) / N = rp - 1 := by
      have hm1 : p * b = N * (rp - 1) + (N - 1) := by
        zify [hrp_ge1, show 1 ≤ N by omega]; linarith [hpb_eq]
      rw [hm1, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hndvd : ∀ t : ℕ, 1 ≤ t → t < N → ¬ N ∣ t * b := fun t ht1 htN hdvd ↦
      Nat.not_lt_of_ge (Nat.le_of_dvd ht1 (hcop.dvd_of_dvd_mul_right hdvd)) htN
    have hs_q_wt : ∀ j : ℕ, j + q ≤ m → ((s.drop j).take q).countTrue = rq := by
      intro j hj
      rw [hs_slice_cnt j q hj]
      have hmod_ne : ((j + 1) * b) % N ≠ N - 1 := fun hEq ↦ by
        have hdvd : N ∣ (j + 1 + q) * b := Nat.dvd_of_mod_eq_zero <| by
          rw [Nat.add_mul, Nat.add_mod, hEq, hqb_mod, show N - 1 + 1 = N by omega, Nat.mod_self]
        exact hndvd (j + 1 + q) (by omega) (by omega) hdvd
      have hlt_mod : ((j + 1) * b) % N + 1 < N := by
        have := Nat.mod_lt ((j + 1) * b) (by omega : 0 < N); omega
      have hdiv_add : ((j + q + 1) * b) / N = rq + ((j + 1) * b) / N := by
        have h1 : (j + q + 1) * b = N * (rq + ((j + 1) * b) / N) + (((j + 1) * b) % N + 1) := by
          have hdm := Nat.div_add_mod ((j + 1) * b) N
          calc (j + q + 1) * b = (j + 1) * b + q * b := by ring
            _ = (N * (((j + 1) * b) / N) + ((j + 1) * b) % N) + (rq * N + 1) := by rw [hdm, hqb_eq]
            _ = N * (rq + ((j + 1) * b) / N) + (((j + 1) * b) % N + 1) := by ring
        rw [h1, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt hlt_mod, Nat.add_zero]
      rw [hdiv_add, Nat.add_sub_cancel]
    have hs_p_wt : ∀ j : ℕ, j + p ≤ m → ((s.drop j).take p).countTrue = rp := by
      intro j hj
      rw [hs_slice_cnt j p hj]
      have hmod_pos : 1 ≤ ((j + 1) * b) % N :=
        Nat.pos_of_ne_zero fun h0 ↦ hndvd (j + 1) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h0)
      have hlt_mod : ((j + 1) * b) % N - 1 < N := by
        have := Nat.mod_lt ((j + 1) * b) (by omega : 0 < N); omega
      have hdiv_add : ((j + p + 1) * b) / N = rp + ((j + 1) * b) / N := by
        have h1 : (j + p + 1) * b = N * (rp + ((j + 1) * b) / N) + (((j + 1) * b) % N - 1) := by
          have hdm := Nat.div_add_mod ((j + 1) * b) N
          zify [hmod_pos]
          have h2 : ((j + p + 1 : ℕ) : ℤ) * b = ((j + 1 : ℕ) : ℤ) * b + (p : ℤ) * b := by
            push_cast; ring
          have hpb_z : (p : ℤ) * b + 1 = (rp : ℤ) * N := by exact_mod_cast hpb_eq
          have hdm_z :
              (N : ℤ) * (((j + 1) * b) / N : ℕ) + (((j + 1) * b) % N : ℕ) =
                ((j + 1 : ℕ) : ℤ) * b := by
            exact_mod_cast hdm
          linarith
        rw [h1, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt hlt_mod, Nat.add_zero]
      rw [hdiv_add, Nat.add_sub_cancel]
    have hs_per_q : ∀ j (hj : j + q < m), s[j]'(by omega) = s[j + q]'(by omega) := by
      intro j hj
      have h1 := congrArg List.countTrue (drop_take_add s j 1 q)
      have h2 := congrArg List.countTrue (drop_take_add s j q 1)
      rw [Nat.add_comm 1 q] at h1
      rw [List.countTrue_append] at h1 h2
      rw [hs_q_wt (j + 1) (by omega)] at h1
      rw [hs_q_wt j (by omega)] at h2
      have h1_eq : (s.drop j).take 1 = [s[j]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega)]; rfl
      have h2_eq : (s.drop (j + q)).take 1 = [s[j + q]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega)]; rfl
      rw [h1_eq, List.countTrue_cons, List.countTrue_nil] at h1
      rw [h2_eq, List.countTrue_cons, List.countTrue_nil] at h2
      cases hsj : s[j]'(by omega) <;> cases hsq : s[j + q]'(by omega) <;>
        simp only [hsj, hsq, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at h1 h2
      · rfl
      · exact absurd (h1.symm.trans h2) (by omega)
      · exact absurd (h1.symm.trans h2) (by omega)
      · rfl
    have hs_mq_false : s[m - q]'(by omega) = false := by
      rw [hs_get (m - q) (by omega), show m - q + 2 = p by omega, show m - q + 1 = p - 1 by omega,
        hpb_div]
      have h1 : ((p - 1) * b) / N = rp - 1 := by
        have hm1 : (p - 1) * b = N * (rp - 1) + (N - 1 - b) := by
          zify [show 1 ≤ p by omega, hrp_ge1, show 1 ≤ N by omega, show b ≤ N - 1 by omega]
          have hpb_z : (p : ℤ) * b + 1 = (rp : ℤ) * N := by exact_mod_cast hpb_eq
          linarith
        rw [hm1, Nat.mul_add_div (by omega : 0 < N), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rw [h1, decide_eq_false_iff_not]; omega
    let per : ℕ → Bool := fun t ↦ s[t % q]'(lt_of_lt_of_le (Nat.mod_lt t (by omega)) hq_le_m)
    have hper_s : ∀ t (ht : t < m), per t = s[t]'(by omega) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        by_cases htq : t < q
        · dsimp only [per]; congr 1; exact Nat.mod_eq_of_lt htq
        · have hmod : t % q = (t - q) % q := by
            have := Nat.mod_eq_sub_mod (by omega : q ≤ t); exact this
          have h1 : per t = per (t - q) := by dsimp only [per]; congr 1
          rw [h1, ih (t - q) (by omega) (by omega), hs_per_q (t - q) (by omega)]
          congr 1; omega
    have hper_m : per m = false := by
      have hmod : m % q = (m - q) % q := Nat.mod_eq_sub_mod hq_le_m
      have h1 : per m = per (m - q) := by dsimp only [per]; congr 1
      rw [h1, hper_s (m - q) (by omega), hs_mq_false]
    have hper_add : ∀ t : ℕ, per (t + q) = per t := fun t ↦ by
      dsimp only [per]; congr 1; exact Nat.add_mod_right t q
    have hper_q_cnt : ∀ a : ℕ, (InfiniteWord.infSlice per a q).countTrue = rq := by
      intro a
      induction a with
      | zero =>
        have h1 : InfiniteWord.infSlice per 0 q = (s.drop 0).take q := by
          refine List.ext_getElem (by simp; omega) fun r hr _ ↦ ?_
          simp only [InfiniteWord.length_infSlice] at hr
          rw [InfiniteWord.getElem_infSlice, List.getElem_take, List.getElem_drop]
          simp only [Nat.zero_add]
          exact hper_s r (by omega)
        rw [h1]; exact hs_q_wt 0 (by omega)
      | succ a ih =>
        have h1 := congrArg List.countTrue (InfiniteWord.infSlice_add per a 1 q)
        have h2 := congrArg List.countTrue (InfiniteWord.infSlice_add per a q 1)
        rw [Nat.add_comm 1 q] at h1
        rw [List.countTrue_append, InfiniteWord.infSlice_one, List.countTrue_cons,
          List.countTrue_nil] at h1 h2
        rw [hper_add a] at h2
        omega
    have hW_eq_per : ∀ i (hi : i < m + q), W[i]'(by omega) = per i := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        by_cases him : i < m + 1
        · have h1 : W[i]'(by omega) = (s ++ [false])[i]'(by simp; omega) := by
            have htk := List.getElem_take (xs := W) (i := i) (j := m + 1) (h := by simp; omega)
            have htk2 :
                (W.take (m + 1))[i]'(by simp; omega) = (s ++ [false])[i]'(by simp; omega) := by
              simp [hpre]
            exact htk.symm.trans htk2
          by_cases him' : i < m
          · rw [List.getElem_append_left (by omega)] at h1
            rw [h1, hper_s i him']
          · have hieq : i = m := by omega
            subst hieq
            have hget : (s ++ [false])[m]'(by simp [m]) = false := by
              rw [List.getElem_append_right (by omega)]; simp [m]
            exact h1.trans (hget.trans hper_m.symm)
        · have hi_ge : m + 1 ≤ i := by omega
          by_contra hne
          cases hpi : per i
          · have hWi : W[i]'(by omega) = true := by
              cases h : W[i]'(by omega)
              · exact absurd (h.trans hpi.symm) hne
              · rfl
            have hslice_eq : (W.drop (i - p + 1)).take p =
                ((s.drop (i - p + 1 - q)).take (p - 1)) ++ [true] := by
              refine List.ext_getElem (by simp; omega) fun r hr _ ↦ ?_
              simp only [List.length_take, List.length_drop] at hr
              rw [List.getElem_take, List.getElem_drop, List.getElem_append]
              split_ifs with hrm
              · rw [List.getElem_take, List.getElem_drop]
                simp only [List.length_take, List.length_drop] at hrm
                rw [ih (i - p + 1 + r) (by omega) (by omega),
                  show i - p + 1 + r = (i - p + 1 - q + r) + q by omega,
                  hper_add, hper_s _ (by omega)]
              · simp only [List.length_take, List.length_drop] at hrm
                have hr_eq : r = p - 1 := by omega
                subst hr_eq
                have hget : W[i - p + 1 + (p - 1)]'(by omega) = W[i]'(by omega) := by
                  congr 1; omega
                rw [hget, hWi]; simp
            have hper_s_end : ((s.drop (i - p + 1 - q)).take p) =
                ((s.drop (i - p + 1 - q)).take (p - 1)) ++ [false] := by
              have h0 := congrArg (fun k ↦ (s.drop (i - p + 1 - q)).take k)
                (show p = (p - 1) + 1 by omega)
              rw [h0, List.take_add_one, List.getElem?_eq_getElem (by simp; omega),
                List.getElem_drop, Option.toList_some]
              have hget : s[i - p + 1 - q + (p - 1)]'(by omega) = s[i - q]'(by omega) := by
                congr 1; omega
              rw [hget, ← hper_s (i - q) (by omega), ← hper_add (i - q),
                show i - q + q = i by omega, hpi]
            have hcnt_s := hs_p_wt (i - p + 1 - q) (by omega)
            rw [hper_s_end, List.countTrue_append, List.countTrue_cons,
              List.countTrue_nil] at hcnt_s
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt_s
            have hcnt_W := (hW_wt (i - p + 1) p (by omega) hp_le (by omega)).2
            rw [hpb_div, hslice_eq, List.countTrue_append, List.countTrue_cons,
              List.countTrue_nil] at hcnt_W
            simp only [↓reduceIte, zero_add] at hcnt_W
            omega
          · have hWi : W[i]'(by omega) = false := by
              cases h : W[i]'(by omega)
              · rfl
              · exact absurd (h.trans hpi.symm) hne
            have hslice_eq : (W.drop (i - q + 1)).take q =
                InfiniteWord.infSlice per (i - q + 1) (q - 1) ++ [false] := by
              refine List.ext_getElem (by simp; omega) fun r hr _ ↦ ?_
              simp only [List.length_take, List.length_drop] at hr
              rw [List.getElem_take, List.getElem_drop, List.getElem_append]
              split_ifs with hrm
              · rw [InfiniteWord.getElem_infSlice]
                simp only [InfiniteWord.length_infSlice] at hrm
                exact ih (i - q + 1 + r) (by omega) (by omega)
              · simp only [InfiniteWord.length_infSlice] at hrm
                have hr_eq : r = q - 1 := by omega
                subst hr_eq
                have hget : W[i - q + 1 + (q - 1)]'(by omega) = W[i]'(by omega) := by
                  congr 1; omega
                rw [hget, hWi]; simp
            have hper_end : InfiniteWord.infSlice per (i - q + 1) q =
                InfiniteWord.infSlice per (i - q + 1) (q - 1) ++ [true] := by
              have h0 := congrArg (InfiniteWord.infSlice per (i - q + 1))
                (show q = (q - 1) + 1 by omega)
              rw [h0, InfiniteWord.infSlice_add, InfiniteWord.infSlice_one,
                show i - q + 1 + (q - 1) = i by omega, hpi]
            have hcnt_per := hper_q_cnt (i - q + 1)
            rw [hper_end, List.countTrue_append, List.countTrue_cons,
              List.countTrue_nil] at hcnt_per
            simp only [↓reduceIte, zero_add] at hcnt_per
            have hcnt_W := (hW_wt (i - q + 1) q hq_pos (by omega) (by omega)).1
            rw [hslice_eq, List.countTrue_append, List.countTrue_cons,
              List.countTrue_nil] at hcnt_W
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt_W
            omega
    have hW_int : (W.drop q).take m = s := by
      refine List.ext_getElem (by simp [m]; omega) fun r hr _ ↦ ?_
      simp only [List.length_take, List.length_drop] at hr
      rw [List.getElem_take, List.getElem_drop, hW_eq_per (q + r) (by omega),
        Nat.add_comm q r, hper_add r, hper_s r (by omega)]
    exact hno_int q hq_pos (by omega) hW_int

end SturmianUnbalanced

end Papers.arxiv_2103_13619
