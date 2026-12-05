module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Tao Lü, Jin Chen, Zhi-Xiong Wen,
   and Wen Wu, "On the 2-binomial complexity of the generalized Thue-Morse words",
   arXiv:2112.05347, https://arxiv.org/abs/2112.05347
   (DOI: https://doi.org/10.1016/j.tcs.2023.114342).
   Original paper copyright (c) 2021-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2112_05347.AbelianComplexity
public import Papers.arxiv_2112_05347.SmallLengthEquiv

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Border-Fiber Decomposition and Counting Helpers

This module establishes the canonical block-boundary decomposition and border-fiber cardinality
identities used in Section 4 of Lü, Chen, Wen, and Wu (`arXiv:2112.05347`) to evaluate
$b_{\mathbf{t}_m, 2}(n)$ for $n \ge m^2$:
- Canonical decomposition of any factor $\mathrm{infSlice}\,\mathbf{t}_m\,j\,n$ ($n \ge m$) into
  $\alpha \sigma_m(v) \beta$ with $(\alpha, \beta) \in \mathcal{S} \times \mathcal{P}$.
- Recognizability equivalences relating bordered fibers
  $\{a|_i \sigma_m(v) b|_l \in \mathcal{F}_{\mathbf{t}_m}(n)\}$,
  $\{a|_r \sigma_m(v) \in \mathcal{F}_{\mathbf{t}_m}(n)\}$, and
  $\{\sigma_m(v) b|_r \in \mathcal{F}_{\mathbf{t}_m}(n)\}$ to boundary-constrained factor sets of
  $\mathbf{t}_m$.
- Exact `extendedParikhVector 2` cardinalities on each border fiber and pairwise disjointness of
  extended Parikh-vector images across distinct border pairs $(\alpha_1, \beta_1) \ne
  (\alpha_2, \beta_2)$ at lengths $n \ge m^2$.

## Main declarations

- `Papers.arxiv_2112_05347.infSlice_decomp_canonical`: canonical $\alpha \sigma_m(v) \beta$
  factorization of length-$n$ factors of $\mathbf{t}_m$.
- `Papers.arxiv_2112_05347.mem_language_bordered_iff_both`,
  `Papers.arxiv_2112_05347.mem_language_bordered_iff_left`,
  `Papers.arxiv_2112_05347.mem_language_bordered_iff_right`: recognizability equivalences for
  double-, left-, and right-bordered fibers.
- `Papers.arxiv_2112_05347.ncard_fiber_both`,
  `Papers.arxiv_2112_05347.ncard_fiber_left`,
  `Papers.arxiv_2112_05347.ncard_fiber_right`: exact $2$-binomial class counts per border fiber.
- `Papers.arxiv_2112_05347.sum_fiber_both_pairs`,
  `Papers.arxiv_2112_05347.disjoint_extendedParikhVector_of_border_ne`: double-border pair sum
  and pairwise disjointness across distinct border pairs.

## Source correspondence

Corresponds to the border-fiber decomposition and counting steps in §4 (proofs of Theorems
`\label{2:n:0}` and `\label{2:n:r}`, lines 666–754) of
`main.tex` (`arXiv:2112.05347`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_05347

section DecompositionHelpers

variable {m : ℕ} [NeZero m]

/-- Every factor `w = infSlice (word m) j n` of length `n ≥ m` decomposes canonically at block
boundaries into `α ++ sigmaExpand m v ++ β` with `(α, β) ∈ properSuffixSet m × properPrefixSet m`.
Specifically, writing `j = m * q + s` (`0 ≤ s < m`):
- if `s = 0`, `α = []`, `v = infSlice (word m) q (n / m)`, and
  `β = cyclicArc m (word m (q + n / m)) (n % m)`;
- if `1 ≤ s`, `α = cyclicArc m (word m q + s) (m - s)` (length `m - s ∈ [1, m - 1]`),
  `v = infSlice (word m) (q + 1) ((n - (m - s)) / m)`, and
  `β = cyclicArc m (word m (q + 1 + (n - (m - s)) / m)) ((n - (m - s)) % m)`. -/
theorem infSlice_decomp_canonical (hm : 2 ≤ m) (j : ℕ) {n : ℕ} (hn : m ≤ n) :
    let q := j / m
    let s := j % m
    if s = 0 then
      InfiniteWord.infSlice (word m) j n =
        [] ++ sigmaExpand m (InfiniteWord.infSlice (word m) q (n / m)) ++
          cyclicArc m (word m (q + n / m)) (n % m)
    else
      InfiniteWord.infSlice (word m) j n =
        cyclicArc m (word m q + (s : ZMod m)) (m - s) ++
          sigmaExpand m (InfiniteWord.infSlice (word m) (q + 1) ((n - (m - s)) / m)) ++
          cyclicArc m (word m (q + 1 + (n - (m - s)) / m)) ((n - (m - s)) % m) := by
  dsimp only
  set q := j / m
  set s := j % m
  have hs_lt : s < m := Nat.mod_lt j (by omega)
  have hj_eq : j = m * q + s := (Nat.div_add_mod j m).symm
  split_ifs with hs0
  · rw [List.nil_append]
    have hjq : j = m * q := by omega
    have hsplit : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
    conv_lhs => rw [hjq, hsplit]
    rw [InfiniteWord.infSlice_add, infSlice_word_mul hm q (n / m)]
    congr 1
    refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
    rw [InfiniteWord.getElem_infSlice, getElem_cyclicArc]
    rw [InfiniteWord.length_infSlice] at ht₁
    have hidx : m * q + m * (n / m) + t = m * (q + n / m) + t := by ring
    have ht_lt : t < m := lt_of_lt_of_le ht₁ (Nat.le_of_lt (Nat.mod_lt n (by omega)))
    rw [hidx, word_mul_add hm (q + n / m) ht_lt]
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    set n' := n - (m - s)
    have hn_eq : n = (m - s) + (m * (n' / m)) + n' % m := by
      have := Nat.div_add_mod n' m
      omega
    conv_lhs => rw [hn_eq]
    rw [InfiniteWord.infSlice_add, InfiniteWord.infSlice_add]
    congr 1
    · congr 1
      · refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
        rw [InfiniteWord.getElem_infSlice, getElem_cyclicArc]
        rw [InfiniteWord.length_infSlice] at ht₁
        have hidx : j + t = m * q + (s + t) := by omega
        rw [hidx, word_mul_add hm q (by omega), Nat.cast_add, add_assoc]
      · rw [show j + (m - s) = m * (q + 1) by rw [Nat.mul_add_one]; omega, infSlice_word_mul hm]
    · refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
      rw [InfiniteWord.getElem_infSlice, getElem_cyclicArc]
      rw [InfiniteWord.length_infSlice] at ht₁
      have hidx : j + ((m - s) + m * (n' / m)) + t = m * (q + 1 + n' / m) + t := by
        rw [Nat.mul_add, Nat.mul_add_one]; omega
      have ht_lt : t < m := lt_of_lt_of_le ht₁ (Nat.le_of_lt (Nat.mod_lt n' (by omega)))
      rw [hidx, word_mul_add hm _ ht_lt]

/-- Recognizability equivalence for a bordered fiber with `|α| = i ∈ [1, m - 1]` (`α = a|_i`),
`|β| = l ∈ [1, m - 1]` (`β = b|_l`), and middle length `L ≥ 2`:
`a|_i ++ sigmaExpand m v ++ b|_l ∈ F_{t_m}(i + m*L + l)` if and only if
`[(a + i)] ++ v ++ [b] ∈ F_{t_m}(L + 2)`. -/
theorem mem_language_bordered_iff_both (hm : 2 ≤ m)
    {i l L : ℕ} (hi1 : 1 ≤ i) (him : i < m) (hl1 : 1 ≤ l) (hlm : l < m) (hL : 2 ≤ L)
    (a b : ZMod m) (v : List (ZMod m)) (hvlen : v.length = L) :
    (cyclicArc m a i ++ sigmaExpand m v ++ cyclicArc m b l ∈
        InfiniteWord.oneSidedLanguageOfLength (word m) (i + m * L + l)) ↔
      ((a + (i : ZMod m)) :: v ++ [b] ∈
        InfiniteWord.oneSidedLanguageOfLength (word m) (L + 2)) := by
  constructor
  · rintro ⟨j, hj⟩
    have hmid : InfiniteWord.infSlice (word m) (j + i) (m * v.length) = sigmaExpand m v := by
      have hdrop := congrArg (List.drop i) hj
      rw [InfiniteWord.infSlice_drop, List.append_assoc, List.drop_left' (by simp)] at hdrop
      have htake := congrArg (List.take (m * v.length)) hdrop
      rw [InfiniteWord.infSlice_take, List.take_left' (by simp),
        Nat.min_eq_left (by rw [hvlen]; omega)] at htake
      exact htake
    obtain ⟨hdvd, hv_eq⟩ := dvd_and_eq_infSlice_of_infSlice_eq_sigmaExpand hm (hvlen ▸ hL) hmid
    set q1 := (j + i) / m
    have hji : j + i = m * q1 := (Nat.mul_div_cancel' hdvd).symm
    have hq1_pos : 1 ≤ q1 := by
      by_contra h0
      have hq0 : q1 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, mul_zero] at hji; omega
    set q := q1 - 1
    have hj_eq : j = m * q + (m - i) := by
      have : m * q1 = m * q + m := by rw [← Nat.mul_add_one, show q + 1 = q1 by omega]
      omega
    have htq : word m q = a + (i : ZMod m) := by
      have hget := congrArg (·[0]?) hj
      have h0 : 0 < (cyclicArc m a i ++ sigmaExpand m v ++ cyclicArc m b l).length := by
        simp; omega
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem h0,
        Option.some.injEq, InfiniteWord.getElem_infSlice, Nat.add_zero] at hget
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        getElem_cyclicArc, Nat.cast_zero, add_zero] at hget
      rw [hj_eq, word_mul_add hm q (by omega : m - i < m),
        Nat.cast_sub him.le, ZMod.natCast_self] at hget
      linear_combination hget
    have htend : word m (q + 1 + L) = b := by
      have hidx_lt :
          i + m * L < (cyclicArc m a i ++ sigmaExpand m v ++ cyclicArc m b l).length := by
        simp [hvlen]; omega
      have hget := congrArg (·[i + m * L]?) hj
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hidx_lt,
        Option.some.injEq, InfiniteWord.getElem_infSlice] at hget
      have hlen1 : (cyclicArc m a i ++ sigmaExpand m v).length = i + m * L := by simp [hvlen]
      rw [List.getElem_append_right (by omega), getElem_cyclicArc, hlen1, Nat.sub_self,
        Nat.cast_zero, add_zero] at hget
      have hpos : j + (i + m * L) = m * (q + 1 + L) := by
        calc j + (i + m * L) = (j + i) + m * L := by omega
          _ = m * q1 + m * L := by rw [hji]
          _ = m * (q + 1 + L) := by rw [show q + 1 = q1 by omega]; ring
      rw [hpos, word_mul hm] at hget
      exact hget
    refine ⟨q, ?_⟩
    have hslice : InfiniteWord.infSlice (word m) q (L + 2) =
        [word m q] ++ InfiniteWord.infSlice (word m) (q + 1) L ++ [word m (q + 1 + L)] := by
      rw [show L + 2 = (1 + L) + 1 by omega, InfiniteWord.infSlice_add, InfiniteWord.infSlice_add,
        InfiniteWord.infSlice_one, InfiniteWord.infSlice_one, show q + (1 + L) = q + 1 + L by omega]
    rw [hslice, htq, htend, ← hvlen, show q + 1 = q1 by omega, ← hv_eq]
    rfl
  · rintro ⟨q, hq⟩
    have hq_exp : InfiniteWord.infSlice (word m) (m * q) (m * (L + 2)) =
        sigmaWord m (a + (i : ZMod m)) ++ sigmaExpand m v ++ sigmaWord m b := by
      rw [infSlice_word_mul hm q (L + 2), hq]
      simp [sigmaExpand_cons, sigmaExpand_append, List.append_assoc]
    refine ⟨m * q + (m - i), ?_⟩
    have hdrop := congrArg (List.drop (m - i)) hq_exp
    have htake := congrArg (List.take (i + m * L + l)) hdrop
    rw [InfiniteWord.infSlice_drop, InfiniteWord.infSlice_take] at htake
    have hmin : min (i + m * L + l) (m * (L + 2) - (m - i)) = i + m * L + l := by
      have : m * (L + 2) = m * L + 2 * m := by ring
      omega
    rw [hmin] at htake
    rw [htake]
    have hsig1 : sigmaWord m (a + (i : ZMod m)) =
        cyclicArc m (a + (i : ZMod m)) (m - i) ++ cyclicArc m a i := by
      rw [sigmaWord_eq_cyclicArc]
      refine (congrArg (cyclicArc m (a + (i : ZMod m))) (by omega : m = (m - i) + i)).trans ?_
      rw [cyclicArc_add]
      congr 2
      rw [Nat.cast_sub him.le, ZMod.natCast_self]; ring
    have hsig2 : sigmaWord m b = cyclicArc m b l ++ cyclicArc m (b + (l : ZMod m)) (m - l) := by
      rw [sigmaWord_eq_cyclicArc]
      exact (congrArg (cyclicArc m b) (by omega : m = l + (m - l))).trans (cyclicArc_add m b l _)
    have hassoc : sigmaWord m (a + (i : ZMod m)) ++ sigmaExpand m v ++ sigmaWord m b =
        cyclicArc m (a + (i : ZMod m)) (m - i) ++
          ((cyclicArc m a i ++ sigmaExpand m v ++ cyclicArc m b l) ++
            cyclicArc m (b + (l : ZMod m)) (m - l)) := by
      rw [hsig1, hsig2]
      simp only [List.append_assoc]
    rw [hassoc, List.drop_left' (by simp), List.take_left' (by simp [hvlen]; omega)]

/-- Recognizability equivalence for a left-bordered fiber (`α = a|_r`, `β = []`, `1 ≤ r < m`,
`L ≥ 2`): `a|_r ++ sigmaExpand m v ∈ F_{t_m}(r + m*L)` iff
`(a + r) :: v ∈ F_{t_m}(L + 1)`. -/
theorem mem_language_bordered_iff_left (hm : 2 ≤ m)
    {r L : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) (hL : 2 ≤ L)
    (a : ZMod m) (v : List (ZMod m)) (hvlen : v.length = L) :
    (cyclicArc m a r ++ sigmaExpand m v ∈
        InfiniteWord.oneSidedLanguageOfLength (word m) (r + m * L)) ↔
      ((a + (r : ZMod m)) :: v ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (L + 1)) := by
  constructor
  · rintro ⟨j, hj⟩
    have hmid : InfiniteWord.infSlice (word m) (j + r) (m * v.length) = sigmaExpand m v := by
      have hdrop := congrArg (List.drop r) hj
      rw [InfiniteWord.infSlice_drop, List.drop_left' (by simp),
        show r + m * L - r = m * v.length by rw [hvlen]; omega] at hdrop
      exact hdrop
    obtain ⟨hdvd, hv_eq⟩ := dvd_and_eq_infSlice_of_infSlice_eq_sigmaExpand hm (hvlen ▸ hL) hmid
    set q1 := (j + r) / m
    have hjr : j + r = m * q1 := (Nat.mul_div_cancel' hdvd).symm
    have hq1_pos : 1 ≤ q1 := by
      by_contra h0
      have hq0 : q1 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, mul_zero] at hjr; omega
    set q := q1 - 1
    have hj_eq : j = m * q + (m - r) := by
      have : m * q1 = m * q + m := by rw [← Nat.mul_add_one, show q + 1 = q1 by omega]
      omega
    have htq : word m q = a + (r : ZMod m) := by
      have hget := congrArg (·[0]?) hj
      have h0 : 0 < (cyclicArc m a r ++ sigmaExpand m v).length := by simp; omega
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem h0,
        Option.some.injEq, InfiniteWord.getElem_infSlice, Nat.add_zero,
        List.getElem_append_left (by simp; omega), getElem_cyclicArc,
        Nat.cast_zero, add_zero] at hget
      rw [hj_eq, word_mul_add hm q (by omega : m - r < m),
        Nat.cast_sub hrm.le, ZMod.natCast_self] at hget
      linear_combination hget
    refine ⟨q, ?_⟩
    have hslice : InfiniteWord.infSlice (word m) q (L + 1) =
        [word m q] ++ InfiniteWord.infSlice (word m) (q + 1) L := by
      rw [show L + 1 = 1 + L by omega, InfiniteWord.infSlice_add, InfiniteWord.infSlice_one]
    rw [hslice, htq, ← hvlen, show q + 1 = q1 by omega, ← hv_eq]
    rfl
  · rintro ⟨q, hq⟩
    have hq_exp : InfiniteWord.infSlice (word m) (m * q) (m * (L + 1)) =
        sigmaWord m (a + (r : ZMod m)) ++ sigmaExpand m v := by
      rw [infSlice_word_mul hm q (L + 1), hq, sigmaExpand_cons]
    refine ⟨m * q + (m - r), ?_⟩
    have hdrop := congrArg (List.drop (m - r)) hq_exp
    rw [InfiniteWord.infSlice_drop] at hdrop
    have hlen_rem : m * (L + 1) - (m - r) = r + m * L := by
      have : m * (L + 1) = m * L + m := by ring
      omega
    rw [hlen_rem] at hdrop
    rw [hdrop]
    have hsig1 : sigmaWord m (a + (r : ZMod m)) =
        cyclicArc m (a + (r : ZMod m)) (m - r) ++ cyclicArc m a r := by
      rw [sigmaWord_eq_cyclicArc]
      refine (congrArg (cyclicArc m (a + (r : ZMod m))) (by omega : m = (m - r) + r)).trans ?_
      rw [cyclicArc_add]
      congr 2
      rw [Nat.cast_sub hrm.le, ZMod.natCast_self]; ring
    rw [hsig1, List.append_assoc, List.drop_left' (by simp)]

/-- Recognizability equivalence for a right-bordered fiber (`α = []`, `β = b|_r`, `1 ≤ r < m`,
`L ≥ 2`): `sigmaExpand m v ++ b|_r ∈ F_{t_m}(m*L + r)` iff `v ++ [b] ∈ F_{t_m}(L + 1)`. -/
theorem mem_language_bordered_iff_right (hm : 2 ≤ m)
    {r L : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) (hL : 2 ≤ L)
    (b : ZMod m) (v : List (ZMod m)) (hvlen : v.length = L) :
    (sigmaExpand m v ++ cyclicArc m b r ∈
        InfiniteWord.oneSidedLanguageOfLength (word m) (m * L + r)) ↔
      (v ++ [b] ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (L + 1)) := by
  constructor
  · rintro ⟨j, hj⟩
    have hmid : InfiniteWord.infSlice (word m) j (m * v.length) = sigmaExpand m v := by
      have htake := congrArg (List.take (m * v.length)) hj
      rw [InfiniteWord.infSlice_take, List.take_left' (by simp),
        Nat.min_eq_left (by rw [hvlen]; omega)] at htake
      exact htake
    obtain ⟨hdvd, hv_eq⟩ := dvd_and_eq_infSlice_of_infSlice_eq_sigmaExpand hm (hvlen ▸ hL) hmid
    set q := j / m
    have hj_eq : j = m * q := (Nat.mul_div_cancel' hdvd).symm
    have htend : word m (q + L) = b := by
      have hidx_lt : m * L < (sigmaExpand m v ++ cyclicArc m b r).length := by simp [hvlen]; omega
      have hget := congrArg (·[m * L]?) hj
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hidx_lt,
        Option.some.injEq, InfiniteWord.getElem_infSlice] at hget
      rw [List.getElem_append_right (by simp [hvlen]), getElem_cyclicArc, length_sigmaExpand,
        hvlen, Nat.sub_self, Nat.cast_zero, add_zero] at hget
      rw [hj_eq, show m * q + m * L = m * (q + L) by ring, word_mul hm] at hget
      exact hget
    refine ⟨q, ?_⟩
    rw [InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, htend, ← hvlen, ← hv_eq]
  · rintro ⟨q, hq⟩
    have hq_exp : InfiniteWord.infSlice (word m) (m * q) (m * (L + 1)) =
        sigmaExpand m v ++ sigmaWord m b := by
      rw [infSlice_word_mul hm q (L + 1), hq, sigmaExpand_append, sigmaExpand_singleton]
    refine ⟨m * q, ?_⟩
    have htake := congrArg (List.take (m * L + r)) hq_exp
    rw [InfiniteWord.infSlice_take, Nat.min_eq_left
      (by linarith [show m * (L + 1) = m * L + m by ring])] at htake
    rw [htake]
    have hsig2 : sigmaWord m b = cyclicArc m b r ++ cyclicArc m (b + (r : ZMod m)) (m - r) := by
      rw [sigmaWord_eq_cyclicArc]
      exact (congrArg (cyclicArc m b) (by omega : m = r + (m - r))).trans (cyclicArc_add m b r _)
    rw [hsig2, ← List.append_assoc, List.take_left' (by simp [hvlen])]

private theorem ncard_image_eq_of_lift_iff {α β γ₁ γ₂ : Type*}
    {T : Set α} {S : Set β} (p : α → γ₁) (q : β → γ₂) (lift : α → β)
    (himg : lift '' T = S)
    (hiff : ∀ z₁ ∈ T, ∀ z₂ ∈ T, p z₁ = p z₂ ↔ q (lift z₁) = q (lift z₂)) :
    (q '' S).ncard = (p '' T).ncard := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨z₀, _⟩
  · simp [← himg]
  · let Φ : γ₁ → γ₂ := fun x ↦
      if h : ∃ z ∈ T, p z = x then q (lift (Classical.choose h)) else q (lift z₀)
    have hΦ_eq : ∀ z ∈ T, Φ (p z) = q (lift z) := by
      intro z hz
      have hex : ∃ z' ∈ T, p z' = p z := ⟨z, hz, rfl⟩
      simp only [Φ, hex, ↓reduceDIte]
      exact (hiff _ (Classical.choose_spec hex).1 z hz).mp (Classical.choose_spec hex).2
    have hΦ_img : Φ '' (p '' T) = q '' S := by
      rw [← himg]
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨lift z, ⟨z, hz, rfl⟩, (hΦ_eq z hz).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨p z, ⟨z, hz, rfl⟩, hΦ_eq z hz⟩
    have hΦ_inj : Set.InjOn Φ (p '' T) := by
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
      rw [hΦ_eq z₁ hz₁, hΦ_eq z₂ hz₂] at heq
      exact (hiff z₁ hz₁ z₂ hz₂).mpr heq
    rw [← hΦ_img, Set.InjOn.ncard_image hΦ_inj]

private theorem ncard_bordered_fiber_eq (hm2 : 2 ≤ m)
    (S_fib T_fib : Set (List (ZMod m)))
    (α β pref suf : List (ZMod m))
    (core : List (ZMod m) → List (ZMod m))
    (hdecomp : ∀ z ∈ T_fib, z = pref ++ core z ++ suf)
    (hmem_S : ∀ z ∈ T_fib, α ++ sigmaExpand m (core z) ++ β ∈ S_fib)
    (hsurj_S : ∀ w ∈ S_fib, ∃ z ∈ T_fib, α ++ sigmaExpand m (core z) ++ β = w)
    (hrec : ∀ z₁ ∈ T_fib, ∀ z₂ ∈ T_fib,
      List.BinomialEquiv 2 (α ++ sigmaExpand m (core z₁) ++ β)
        (α ++ sigmaExpand m (core z₂) ++ β) →
      List.BinomialEquiv 1 (core z₁) (core z₂)) :
    (List.extendedParikhVector 2 '' S_fib).ncard = (List.parikhVector '' T_fib).ncard := by
  let lift : List (ZMod m) → List (ZMod m) := fun z ↦ α ++ sigmaExpand m (core z) ++ β
  have himg : lift '' T_fib = S_fib := by
    ext w
    simp only [Set.mem_image]
    exact ⟨fun ⟨z, hz, hw⟩ ↦ hw ▸ hmem_S z hz, fun hw ↦ hsurj_S w hw⟩
  refine ncard_image_eq_of_lift_iff List.parikhVector (List.extendedParikhVector 2) lift himg ?_
  intro z₁ hz₁ z₂ hz₂
  have hz₁_eq := hdecomp z₁ hz₁
  have hz₂_eq := hdecomp z₂ hz₂
  constructor
  · intro hp
    have hv1 : List.BinomialEquiv 1 (core z₁) (core z₂) := by
      rw [List.binomialEquiv_one_iff_count_eq]
      intro x
      have hx := congrFun hp x
      simp only [List.parikhVector_apply] at hx
      rw [hz₁_eq, hz₂_eq, List.count_append, List.count_append, List.count_append,
        List.count_append] at hx
      omega
    exact List.binomialEquiv_iff_extendedParikhVector_eq.mp
      (bordered_binomialEquiv_two_of_eq hm2 hv1)
  · intro heq
    have hv1 := hrec z₁ hz₁ z₂ hz₂ (List.binomialEquiv_iff_extendedParikhVector_eq.mpr heq)
    ext x
    simp only [List.parikhVector_apply]
    rw [hz₁_eq, hz₂_eq, List.count_append, List.count_append, List.count_append,
      List.count_append, hv1.count_eq le_rfl x]

/-- Exact fiber-count helper for a fixed non-empty double-bordered fiber `(α, β) = (a|_i, b|_l)`:
for $m \ge 3$, $1 \le i, l < m$, $L \ge 2$ with $i + m L + l \ge m^2$ and $L + 2 \ge m + 1$,
the number of $2$-binomial equivalence classes in the fiber
$F = \{ a|_i \sigma_m(v) b|_l \in \mathcal{F}_{\mathbf{t}_m}(i + m L + l) \mid |v| = L \}$
equals $1$ if $(L + 2 : \mathbb{Z}/m\mathbb{Z}) = b - (a + i) + 1$, and $m$ otherwise. -/
theorem ncard_fiber_both (hm : 3 ≤ m)
    {i l L : ℕ} (hi1 : 1 ≤ i) (him : i < m) (hl1 : 1 ≤ l) (hlm : l < m)
    (hL2 : 2 ≤ L) (hsq : m * m ≤ i + m * L + l) (hL_ab : m + 1 ≤ L + 2)
    (a b : ZMod m) :
    (List.extendedParikhVector 2 ''
      {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (i + m * L + l) |
        ∃ v : List (ZMod m), v.length = L ∧
          w = cyclicArc m a i ++ sigmaExpand m v ++ cyclicArc m b l}).ncard =
      if ((L + 2 : ℕ) : ZMod m) = b - (a + (i : ZMod m)) + 1 then 1 else m := by
  have hm2 : 2 ≤ m := by omega
  set S_fib := {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (i + m * L + l) |
    ∃ v : List (ZMod m), v.length = L ∧
      w = cyclicArc m a i ++ sigmaExpand m v ++ cyclicArc m b l}
  set T_fib := {z ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (L + 2) |
    ∃ h : z ≠ [], z.head h = a + (i : ZMod m) ∧ z.getLast h = b}
  have hα_mem : cyclicArc m a i ∈ properSuffixSet m :=
    ⟨⟨a + (i : ZMod m), cyclicArc_isSuffix_sigmaWord a him.le⟩, by simpa using him⟩
  have hβ_mem : cyclicArc m b l ∈ properPrefixSet m :=
    ⟨⟨b, cyclicArc_isPrefix_sigmaWord b hlm.le⟩, by simpa using hlm⟩
  have hdecomp_T : ∀ z ∈ T_fib,
      z.tail.dropLast.length = L ∧ z = [a + (i : ZMod m)] ++ z.tail.dropLast ++ [b] := by
    intro z hz
    have hzlen : z.length = L + 2 := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hz.1
    obtain ⟨hz_ne, hhead, hlast⟩ := hz.2
    have hztail_ne : z.tail ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_tail, hzlen, List.length_nil] at this; omega
    have hcons : z = z.head hz_ne :: z.tail := (List.cons_head_tail hz_ne).symm
    have htail_last : z.tail.getLast hztail_ne = z.getLast hz_ne := by
      cases z with
      | nil => exact absurd rfl hz_ne
      | cons _ xs => exact (List.getLast_cons hztail_ne).symm
    have htail_eq : z.tail = z.tail.dropLast ++ [b] := by
      rw [← hlast, ← htail_last]
      exact (List.dropLast_append_getLast hztail_ne).symm
    have hvlen : z.tail.dropLast.length = L := by
      have := congrArg List.length htail_eq
      simp only [List.length_tail, hzlen, List.length_append, List.length_singleton] at this
      omega
    refine ⟨hvlen, ?_⟩
    conv_lhs => rw [hcons, hhead, htail_eq]
    simp
  have hmem_lang : ∀ z ∈ T_fib,
      cyclicArc m a i ++ sigmaExpand m z.tail.dropLast ++ cyclicArc m b l ∈
        InfiniteWord.oneSidedLanguageOfLength (word m) (i + m * L + l) := by
    intro z hz
    obtain ⟨hvlen, hzv⟩ := hdecomp_T z hz
    rw [List.singleton_append] at hzv
    exact (mem_language_bordered_iff_both hm2 hi1 him hl1 hlm hL2 a b z.tail.dropLast hvlen).mpr
      (hzv ▸ hz.1)
  rw [ncard_bordered_fiber_eq hm2 S_fib T_fib (cyclicArc m a i) (cyclicArc m b l)
    [a + (i : ZMod m)] [b] (fun z ↦ z.tail.dropLast) (fun z hz ↦ (hdecomp_T z hz).2)
    (fun z hz ↦ ⟨hmem_lang z hz, z.tail.dropLast, (hdecomp_T z hz).1, rfl⟩)
    (fun w ⟨hw_mem, v, hvlen, hw_eq⟩ ↦
      ⟨(a + (i : ZMod m)) :: v ++ [b],
        ⟨(mem_language_bordered_iff_both hm2 hi1 him hl1 hlm hL2 a b v hvlen).mp (hw_eq ▸ hw_mem),
          List.cons_ne_nil _ _, rfl, by simp⟩,
        by simpa using hw_eq.symm⟩)]
  · exact ncard_parikhVector_first_last hm2 hL_ab (a + (i : ZMod m)) b
  · intro z₁ hz₁ z₂ hz₂ h2
    obtain ⟨hv₁len, _⟩ := hdecomp_T z₁ hz₁
    obtain ⟨hv₂len, _⟩ := hdecomp_T z₂ hz₂
    obtain ⟨j₁, hj₁⟩ := hmem_lang z₁ hz₁
    obtain ⟨j₂, hj₂⟩ := hmem_lang z₂ hz₂
    have hl₁ : (cyclicArc m a i ++ sigmaExpand m z₁.tail.dropLast ++ cyclicArc m b l).length =
        i + m * L + l := by simp [hv₁len]; omega
    have hl₂ : (cyclicArc m a i ++ sigmaExpand m z₂.tail.dropLast ++ cyclicArc m b l).length =
        i + m * L + l := by simp [hv₂len]; omega
    exact ((bordered_binomialEquiv_two_iff_of_sq_le hm hα_mem hβ_mem hα_mem hβ_mem
      ⟨j₁, hl₁.symm ▸ hj₁⟩ ⟨j₂, hl₂.symm ▸ hj₂⟩ (hl₁.symm ▸ hsq) (hl₂.symm ▸ hsq)).mp h2).2.2

/-- Exact fiber-count helper for a left-bordered fiber `(α, β) = (a|_r, [])`:
for $m \ge 3$, $1 \le r < m$, $k \ge m$, the number of $2$-binomial equivalence classes in
$\{ a|_r \sigma_m(v) \in \mathcal{F}_{\mathbf{t}_m}(k m + r) \mid |v| = k \}$ equals
$1 + m(m - 1) / 2$. -/
theorem ncard_fiber_left (hm : 3 ≤ m) {k r : ℕ} (hk : m ≤ k) (hr1 : 1 ≤ r) (hrm : r < m)
    (a : ZMod m) :
    (List.extendedParikhVector 2 ''
      {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (r + m * k) |
        ∃ v : List (ZMod m), v.length = k ∧
          w = cyclicArc m a r ++ sigmaExpand m v}).ncard = 1 + m * (m - 1) / 2 := by
  have hm2 : 2 ≤ m := by omega
  set S_fib := {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (r + m * k) |
    ∃ v : List (ZMod m), v.length = k ∧ w = cyclicArc m a r ++ sigmaExpand m v}
  set T_fib := {z ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (k + 1) |
    ∃ h : z ≠ [], z.head h = a + (r : ZMod m)}
  have hα_mem : cyclicArc m a r ∈ properSuffixSet m :=
    ⟨⟨a + (r : ZMod m), cyclicArc_isSuffix_sigmaWord a hrm.le⟩, by simpa using hrm⟩
  have hβ_mem : ([] : List (ZMod m)) ∈ properPrefixSet m := ⟨⟨0, List.nil_prefix⟩, by simp; omega⟩
  have hdecomp_T : ∀ z ∈ T_fib, z.tail.length = k ∧ z = [a + (r : ZMod m)] ++ z.tail ++ [] := by
    intro z hz
    have hzlen := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hz.1
    obtain ⟨hz_ne, hhead⟩ := hz.2
    refine ⟨by simp [hzlen], ?_⟩
    rw [List.append_nil, List.singleton_append, ← hhead]
    exact (List.cons_head_tail hz_ne).symm
  have hmem_lang : ∀ z ∈ T_fib, cyclicArc m a r ++ sigmaExpand m z.tail ∈
      InfiniteWord.oneSidedLanguageOfLength (word m) (r + m * k) := by
    intro z hz
    obtain ⟨hvlen, hzv⟩ := hdecomp_T z hz
    rw [List.append_nil, List.singleton_append] at hzv
    exact (mem_language_bordered_iff_left hm2 hr1 hrm (by omega) a z.tail hvlen).mpr (hzv ▸ hz.1)
  rw [ncard_bordered_fiber_eq hm2 S_fib T_fib (cyclicArc m a r) [] [a + (r : ZMod m)] [] List.tail
    (fun z hz ↦ (hdecomp_T z hz).2)
    (fun z hz ↦ by
      rw [List.append_nil]
      exact ⟨hmem_lang z hz, z.tail, (hdecomp_T z hz).1, rfl⟩)
    (fun w ⟨hw, v, hvlen, hw_eq⟩ ↦
      ⟨(a + (r : ZMod m)) :: v,
        ⟨(mem_language_bordered_iff_left hm2 hr1 hrm (by omega) a v hvlen).mp (hw_eq ▸ hw),
          List.cons_ne_nil _ _, rfl⟩,
        by simpa using hw_eq.symm⟩)]
  · exact ncard_parikhVector_first_eq_of_ge hm2 (by omega) (a + (r : ZMod m))
  · intro z₁ hz₁ z₂ hz₂ h2
    have hv₁ := (hdecomp_T z₁ hz₁).1
    have hv₂ := (hdecomp_T z₂ hz₂).1
    obtain ⟨j₁, hj₁⟩ := hmem_lang z₁ hz₁
    obtain ⟨j₂, hj₂⟩ := hmem_lang z₂ hz₂
    exact ((bordered_binomialEquiv_two_iff hm hα_mem hβ_mem hα_mem hβ_mem
      ⟨j₁, by simpa [hv₁] using hj₁⟩ ⟨j₂, by simpa [hv₂] using hj₂⟩
      (by omega) (by omega)).mp h2).2.2

/-- Exact fiber-count helper for a right-bordered fiber `(α, β) = ([], b|_r)`:
for $m \ge 3$, $1 \le r < m$, $k \ge m$, the number of $2$-binomial equivalence classes in
$\{ \sigma_m(v) b|_r \in \mathcal{F}_{\mathbf{t}_m}(k m + r) \mid |v| = k \}$ equals
$1 + m(m - 1) / 2$. -/
theorem ncard_fiber_right (hm : 3 ≤ m) {k r : ℕ} (hk : m ≤ k) (hr1 : 1 ≤ r) (hrm : r < m)
    (b : ZMod m) :
    (List.extendedParikhVector 2 ''
      {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (m * k + r) |
        ∃ v : List (ZMod m), v.length = k ∧
          w = sigmaExpand m v ++ cyclicArc m b r}).ncard = 1 + m * (m - 1) / 2 := by
  have hm2 : 2 ≤ m := by omega
  set S_fib := {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (m * k + r) |
    ∃ v : List (ZMod m), v.length = k ∧ w = sigmaExpand m v ++ cyclicArc m b r}
  set T_fib := {z ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (k + 1) |
    ∃ h : z ≠ [], z.getLast h = b}
  have hα_mem : ([] : List (ZMod m)) ∈ properSuffixSet m :=
    ⟨⟨0, List.nil_suffix⟩, by simp; omega⟩
  have hβ_mem : cyclicArc m b r ∈ properPrefixSet m :=
    ⟨⟨b, cyclicArc_isPrefix_sigmaWord b hrm.le⟩, by simpa using hrm⟩
  have hdecomp_T : ∀ z ∈ T_fib, z.dropLast.length = k ∧ z = [] ++ z.dropLast ++ [b] := by
    intro z hz
    have hzlen := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hz.1
    obtain ⟨hz_ne, hlast⟩ := hz.2
    exact ⟨by simp [hzlen],
      by rw [List.nil_append, ← hlast]; exact (List.dropLast_append_getLast hz_ne).symm⟩
  have hmem_lang : ∀ z ∈ T_fib, sigmaExpand m z.dropLast ++ cyclicArc m b r ∈
      InfiniteWord.oneSidedLanguageOfLength (word m) (m * k + r) := by
    intro z hz
    obtain ⟨hvlen, hzv⟩ := hdecomp_T z hz
    rw [List.nil_append] at hzv
    exact (mem_language_bordered_iff_right hm2 hr1 hrm (by omega) b z.dropLast hvlen).mpr
      (hzv ▸ hz.1)
  rw [ncard_bordered_fiber_eq hm2 S_fib T_fib [] (cyclicArc m b r) [] [b] List.dropLast
    (fun z hz ↦ (hdecomp_T z hz).2)
    (fun z hz ↦ ⟨hmem_lang z hz, z.dropLast, (hdecomp_T z hz).1, rfl⟩)
    (fun w ⟨hw, v, hvlen, hw_eq⟩ ↦
      ⟨v ++ [b],
        ⟨(mem_language_bordered_iff_right hm2 hr1 hrm (by omega) b v hvlen).mp (hw_eq ▸ hw),
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), by simp⟩,
        by simpa using hw_eq.symm⟩)]
  · exact ncard_parikhVector_last_eq_of_ge hm2 (by omega) b
  · intro z₁ hz₁ z₂ hz₂ h2
    have hv₁ := (hdecomp_T z₁ hz₁).1
    have hv₂ := (hdecomp_T z₂ hz₂).1
    obtain ⟨j₁, hj₁⟩ := hmem_lang z₁ hz₁
    obtain ⟨j₂, hj₂⟩ := hmem_lang z₂ hz₂
    exact ((bordered_binomialEquiv_two_iff hm hα_mem hβ_mem hα_mem hβ_mem
      ⟨j₁, by simpa [hv₁] using hj₁⟩ ⟨j₂, by simpa [hv₂] using hj₂⟩
      (by omega) (by omega)).mp h2).2.2

omit [NeZero m] in
/-- Equal non-empty cyclic arcs `cyclicArc m a i = cyclicArc m a' i'` (`1 ≤ i`) have equal lengths
`i = i'` and starting letters `a = a'`. -/
theorem cyclicArc_inj {a a' : ZMod m} {i i' : ℕ} (hi : 1 ≤ i)
    (heq : cyclicArc m a i = cyclicArc m a' i') : i = i' ∧ a = a' := by
  have hlen : i = i' := by
    have := congrArg List.length heq
    simpa using this
  have h0 := congrArg (·[0]?) heq
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
    Option.some.injEq, getElem_cyclicArc, getElem_cyclicArc, Nat.cast_zero, add_zero,
    add_zero] at h0
  exact ⟨hlen, h0⟩

/-- Sum of `(if c = b - (a + i) + 1 then 1 else m)` over `(a, b) : ZMod m × ZMod m` equals
$m (1 + m (m - 1))$. -/
theorem sum_fiber_both_pairs (c i : ZMod m) :
    ∑ ab : ZMod m × ZMod m, (if c = ab.2 - (ab.1 + i) + 1 then 1 else m) =
      m * (m * (m - 1) + 1) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : ZMod m,
      ∑ b : ZMod m, (if c = b - (a + i) + 1 then 1 else m) = m * (m - 1) + 1 := by
    intro a
    set b₀ : ZMod m := c + a + i - 1
    have hiff : ∀ b : ZMod m, c = b - (a + i) + 1 ↔ b = b₀ := fun b ↦ by
      simp only [b₀]; constructor <;> intro h <;> linear_combination -h
    have hcongr : ∑ b : ZMod m, (if c = b - (a + i) + 1 then 1 else m) =
        ∑ b : ZMod m, (if b = b₀ then 1 else m) :=
      Finset.sum_congr rfl fun b _ ↦ by
        by_cases h : b = b₀
        · rw [ite_eq_left ((hiff b).mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt (hiff b).mp h), ite_eq_right h]
    rw [hcongr, ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀), ite_eq_left rfl]
    have hrest : ∑ b ∈ Finset.univ.erase b₀, (if b = b₀ then 1 else m) = (m - 1) * m := by
      have h1 : ∑ b ∈ Finset.univ.erase b₀, (if b = b₀ then 1 else m) =
          ∑ _ ∈ Finset.univ.erase b₀, m :=
        Finset.sum_congr rfl fun b hb ↦ ite_eq_right (Finset.ne_of_mem_erase hb)
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ,
        ZMod.card, smul_eq_mul]
    rw [hrest]; ring
  simp only [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

/-- Disjointness of `extendedParikhVector 2` images on factors of length `n ≥ m^2` with different
border pairs `(α₁, β₁) ≠ (α₂, β₂)`. -/
theorem disjoint_extendedParikhVector_of_border_ne (hm : 3 ≤ m) {n : ℕ} (hn : m * m ≤ n)
    {α₁ β₁ α₂ β₂ : List (ZMod m)}
    (hα₁ : α₁ ∈ properSuffixSet m) (hβ₁ : β₁ ∈ properPrefixSet m)
    (hα₂ : α₂ ∈ properSuffixSet m) (hβ₂ : β₂ ∈ properPrefixSet m)
    (hne : α₁ ≠ α₂ ∨ β₁ ≠ β₂) :
    Disjoint
      (List.extendedParikhVector 2 '' {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n |
        ∃ v : List (ZMod m), w = α₁ ++ sigmaExpand m v ++ β₁})
      (List.extendedParikhVector 2 '' {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n |
        ∃ v : List (ZMod m), w = α₂ ++ sigmaExpand m v ++ β₂}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w₁, ⟨hw₁, v₁, rfl⟩, rfl⟩ ⟨w₂, ⟨hw₂, v₂, rfl⟩, heq⟩
  have h2 := List.binomialEquiv_iff_extendedParikhVector_eq.mpr heq.symm
  have hl1 := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hw₁
  have hl2 := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hw₂
  have hf1 : α₁ ++ sigmaExpand m v₁ ++ β₁ ∈ InfiniteWord.oneSidedWordFactors (word m) := by
    obtain ⟨j, hj⟩ := hw₁; exact ⟨j, hl1.symm ▸ hj⟩
  have hf2 : α₂ ++ sigmaExpand m v₂ ++ β₂ ∈ InfiniteWord.oneSidedWordFactors (word m) := by
    obtain ⟨j, hj⟩ := hw₂; exact ⟨j, hl2.symm ▸ hj⟩
  have ⟨hα_eq, hβ_eq, _⟩ := (bordered_binomialEquiv_two_iff_of_sq_le hm hα₁ hβ₁ hα₂ hβ₂
    hf1 hf2 (hl1 ▸ hn) (hl2 ▸ hn)).mp h2
  rcases hne with h | h
  · exact h hα_eq
  · exact h hβ_eq

end DecompositionHelpers

section DisjointUnionCard

/-- Cardinality of a finite-indexed pairwise-disjoint union of finite sets:
`Set.ncard (⋃ i ∈ I, f i) = ∑ i ∈ I, (f i).ncard`. -/
theorem ncard_biUnion_finset {ι β : Type*} (I : Finset ι) (f : ι → Set β)
    (hfin : ∀ i ∈ I, (f i).Finite)
    (hdisj : Set.PairwiseDisjoint (I : Set ι) f) :
    (⋃ i ∈ I, f i).ncard = ∑ i ∈ I, (f i).ncard := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi))
        (fun h ↦ ha (h ▸ hi))
    have hfin_s : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    rw [Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a s)) hfin_s,
      ih (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

end DisjointUnionCard

end Papers.arxiv_2112_05347
