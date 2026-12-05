module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriele Fici and Jeffrey Shallit,
"Properties of a Class of Toeplitz Words", arXiv:2112.12125 (v1),
https://arxiv.org/abs/2112.12125.
Original paper copyright (c) 2021 Gabriele Fici and Jeffrey Shallit, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Papers.arxiv_2112_12125.InfiniteWords

import Mathlib.Order.Interval.Finset.Nat

/-!
# Prefix Covering and Boolean-Factor Persistence (Section 5)

This module formalizes Section 5 (Lemma 2, Theorem 3 `\label{thm3}`, and Remark 4) of Gabriele Fici
and Jeffrey Shallit, *Properties of a Class of Toeplitz Words* (`arXiv:2112.12125v1`,
`fici-arxiv.tex`, lines 325–452):

1. **Prefix-covering lemma (Lemma 2)**:
   for every `t : ℕ → StewartPattern` and `r : ℕ`, there exists `h : StewartPattern`
   (`h ∈ {a, b}` in
   the boolean-filled case) such that `stewartWord (prefixPatterns t r ++ [h])` agrees with
   `infiniteToeplitzLimit t` (and `infiniteStewartSymbolWord fill t`) on the first $3^r$ positions
   (`exists_pattern_prefix_stewartWord_eq_infiniteToeplitzLimit`,
   `exists_pattern_prefix_stewartWord_eq_infiniteStewartWord`).
2. **Prefix boolean-factor persistence (Theorem 3 `\label{thm3}`) and infinite-word bridge**:
   if `t <+: u` with `2 ≤ t.length` and `w` is a boolean factor of `stewartWord u` of length
   `w.length ≤ 3 ^ (t.length - 2)` (including trivially `w = []`), then `w` already occurs in
   `stewartWord t` (`exists_boolean_factor_of_prefix`, `infix_stewartWord_of_prefix`). Consequently,
   for `2 ≤ ℓ`, factors of `infiniteStewartWord fill t` of length `≤ 3 ^ (ℓ - 2)` are precisely the
   boolean factors of `stewartWord (prefixPatterns t ℓ)`
   (`factor_infiniteStewartWord_iff_infix_stewartWord`,
   `mem_oneSidedWordFactors_infiniteStewartWord_iff`,
   `mem_oneSidedLanguageOfLength_infiniteStewartWord_iff`).
3. **Sharpness of the bound $3^{\ell - 2}$ (Remark 4)**:
   for every $\ell \ge 2$, there exist `t <+: u` with `t.length = ℓ` and a boolean factor of
   `stewartWord u` of length $3^{\ell - 2} + 1$ absent from `stewartWord t`
   (`optimality_of_bound_thm3`).
-/

@[expose] public section

namespace Papers.arxiv_2112_12125

private theorem nat_lt_three_pow_succ (n : ℕ) : n < 3 ^ (n + 1) := by
  induction n with | zero => decide | succ _ ih => rw [pow_succ']; omega

/-! ### 1. Prefix-Covering Lemma (Lemma 2) -/

/-- **Lemma 2 (`fici-arxiv.tex`, Section 5)**: for every `t : ℕ → StewartPattern` and `r : ℕ`
(corresponding to prefix length $r + 1 \ge 1$), there exists `h : StewartPattern` such that the
length-$3^r$ prefix of $T(t_0 \cdots t_{r-1} h)$ coincides with that of
`infiniteToeplitzLimit t`. -/
theorem exists_pattern_prefix_stewartWord_eq_infiniteToeplitzLimit
    (t : ℕ → StewartPattern) (r : ℕ) :
    ∃ h : StewartPattern, ∀ n < 3 ^ r,
      stewartGet (prefixPatterns t r ++ [h]) n = infiniteToeplitzLimit t n := by
  let s := infiniteToeplitzLimit t (holeIndex (prefixPatterns t r))
  have hs : ∃ h : StewartPattern, h.patternGet 0 = s := by
    cases s with | zero => exact ⟨.a, rfl⟩ | one => exact ⟨.b, rfl⟩ | hole => exact ⟨.e, rfl⟩
  rcases hs with ⟨h, hh⟩; refine ⟨h, fun n hn ↦ ?_⟩
  rw [stewartGet_append, length_prefixPatterns, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]
  split_ifs with hEq
  · subst hEq; simpa [stewartGet_singleton] using hh
  · exact (infiniteToeplitzLimit_eq_stewartGet_of_ne_holeIndex t hn hEq).symm

/-- Boolean-filled **Lemma 2**: for every `fill : Bool`, `t : ℕ → StewartPattern`, and `r : ℕ`,
there exists `h ∈ {a, b}` such that the prefix of length $3^r$ of $T(t_0 \cdots t_{r-1} h)$
coincides with that of `infiniteStewartSymbolWord fill t`. -/
theorem exists_pattern_prefix_stewartWord_eq_infiniteStewartWord
    (fill : Bool) (t : ℕ → StewartPattern) (r : ℕ) :
    ∃ h : StewartPattern, (h = .a ∨ h = .b) ∧ ∀ n < 3 ^ r,
      stewartGet (prefixPatterns t r ++ [h]) n = infiniteStewartSymbolWord fill t n := by
  let b := infiniteStewartWord fill t (holeIndex (prefixPatterns t r))
  have hb : ∃ h : StewartPattern, (h = .a ∨ h = .b) ∧ h.patternGet 0 = StewartSymbol.ofBool b := by
    cases b with | false => exact ⟨.a, Or.inl rfl, rfl⟩ | true => exact ⟨.b, Or.inr rfl, rfl⟩
  rcases hb with ⟨h, hmem, hh⟩; refine ⟨h, hmem, fun n hn ↦ ?_⟩
  rw [stewartGet_append, length_prefixPatterns, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]
  split_ifs with hEq
  · subst hEq; simpa [stewartGet_singleton, infiniteStewartSymbolWord_def] using hh
  · exact (infiniteStewartSymbolWord_eq_stewartGet_of_ne_holeIndex fill t hn hEq).symm

/-! ### 2. Prefix Boolean-Factor Persistence (Theorem 3) and Infinite Factor Bridge -/

private theorem exists_mem_Icc_one_three_stewartGet_pair_eq_ofBool
    (g₁ g₂ : StewartPattern) (b : Bool) :
    ∃ q' ∈ Finset.Icc (1 : ℕ) 3, stewartGet [g₁, g₂] q' = StewartSymbol.ofBool b := by
  cases b with
  | false =>
    refine ⟨if (g₁.zeroPos : ℕ) = 0 then 3 else (g₁.zeroPos : ℕ), ?_⟩
    simp only [stewartGet_cons, stewartGet_nil]; cases g₁ <;> cases g₂ <;> decide
  | true =>
    refine ⟨if (g₁.onePos : ℕ) = 0 then 3 else (g₁.onePos : ℕ), ?_⟩
    simp only [stewartGet_cons, stewartGet_nil]; cases g₁ <;> cases g₂ <;> decide

private theorem list_drop_two_of_two_le_length {α : Type*} {t : List α} (ht : 2 ≤ t.length) :
    ∃ (t₀ : List α) (g₁ g₂ : α), t = t₀ ++ [g₁, g₂] ∧ t₀.length = t.length - 2 := by
  let t₀ := t.take (t.length - 2); let d := t.drop (t.length - 2)
  have hd : d.length = 2 := by simp [d]; omega
  rcases List.length_eq_two.mp hd with ⟨g₁, g₂, hEq⟩
  refine ⟨t₀, g₁, g₂, ?_, by simp [t₀]⟩
  rw [← hEq]; exact (List.take_append_drop (t.length - 2) t).symm

/-- **Prefix boolean-factor persistence (index form)**: let `2 ≤ t.length` and
`n ≤ 3 ^ (t.length - 2)`. If `t` is a prefix of `u` (`t <+: u`), then every length-`n` boolean
window of `stewartGet u` starting at `j` occurs as a length-`n` window of `stewartGet t` starting at
some index `i` with `i + n ≤ 3 ^ t.length`. -/
theorem exists_boolean_factor_of_prefix {t u : List StewartPattern} {n j : ℕ}
    (ht : 2 ≤ t.length) (hn : n ≤ 3 ^ (t.length - 2)) (hpref : t <+: u)
    (hbool : ∀ k < n, (stewartGet u (j + k)).isBoolean = true) :
    ∃ i : ℕ, i + n ≤ 3 ^ t.length ∧ ∀ k < n, stewartGet t (i + k) = stewartGet u (j + k) := by
  rcases hpref with ⟨v, rfl⟩
  rcases list_drop_two_of_two_le_length ht with ⟨t₀, g₁, g₂, htEq, hlen₀⟩
  let L := 3 ^ t₀.length
  have hL_eq : L = 3 ^ (t.length - 2) := by simp [L, hlen₀]
  have hnL : n ≤ L := hL_eq ▸ hn
  have hL_pos : 0 < L := Nat.pow_pos (by decide)
  have hlen_t : 3 ^ t.length = 9 * L := by
    have h1 : t.length = t₀.length + 2 := by simpa using congrArg List.length htEq
    rw [h1, pow_add]; dsimp [L]; omega
  let h₀ := holeIndex t₀; have hh₀ : h₀ < L := holeIndex_lt t₀
  let r := j % L; have hr : r < L := Nat.mod_lt j hL_pos
  by_cases hhit : ∃ k < n, (j + k) % L = h₀
  · rcases hhit with ⟨k₀, hk₀, hmod₀⟩
    have hk₀L : k₀ < L := lt_of_lt_of_le hk₀ hnL
    let b := (stewartGet (t ++ v) (j + k₀)).toBool false
    have hb_eq : StewartSymbol.ofBool b = stewartGet (t ++ v) (j + k₀) :=
      StewartSymbol.ofBool_toBool_of_isBoolean (hbool k₀ hk₀) false
    rcases exists_mem_Icc_one_three_stewartGet_pair_eq_ofBool g₁ g₂ b with ⟨q', hq'mem, hq'Eq⟩
    rw [Finset.mem_Icc] at hq'mem
    have hq_exists : ∃ q ≤ 3, (q * L + r + k₀) / L = q' := by
      by_cases hlt_rk : r + k₀ < L
      · refine ⟨q', hq'mem.2, ?_⟩
        have h1 : q' * L + r + k₀ = L * q' + (r + k₀) := by rw [Nat.mul_comm q' L, Nat.add_assoc]
        rw [h1, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hlt_rk, Nat.add_zero]
      · refine ⟨q' - 1, by omega, ?_⟩
        have hsub : r + k₀ - L < L := by omega
        have h1 : (q' - 1) * L + r + k₀ = L * q' + (r + k₀ - L) := by
          have : q' = (q' - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.mul_add, Nat.mul_one, Nat.mul_comm L (q' - 1)]
          omega
        rw [h1, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt hsub, Nat.add_zero]
    rcases hq_exists with ⟨q, hq_le, hq_div⟩
    have hqL : q * L ≤ 3 * L := Nat.mul_le_mul_right L hq_le
    let i := q * L + r
    refine ⟨i, by rw [hlen_t]; omega, fun k hk ↦ ?_⟩
    have hik_mod : (i + k) % L = (j + k) % L := by
      have h1 : (i + k) % L = (r + k) % L := by
        dsimp [i]; rw [Nat.add_assoc, Nat.mul_comm q L, Nat.mul_add_mod]
      have h2 : (j + k) % L = (r + k) % L := by
        conv_lhs => rw [← Nat.div_add_mod j L]
        rw [Nat.add_assoc, Nat.mul_add_mod]
      exact h1.trans h2.symm
    rw [htEq, List.append_assoc, stewartGet_append t₀ ([g₁, g₂] ++ v) (j + k),
      stewartGet_append t₀ [g₁, g₂] (i + k)]
    change (if (i + k) % L = h₀ then stewartGet [g₁, g₂] ((i + k) / L)
        else stewartGet t₀ ((i + k) % L)) =
      if (j + k) % L = h₀ then stewartGet ([g₁, g₂] ++ v) ((j + k) / L)
      else stewartGet t₀ ((j + k) % L)
    rw [hik_mod]
    by_cases hmod : (j + k) % L = h₀
    · have hk_eq : k = k₀ := by
        have hmeq : j + k ≡ j + k₀ [MOD L] := hmod.trans hmod₀.symm
        have hmeq' : k ≡ k₀ [MOD L] := Nat.ModEq.add_left_cancel' j hmeq
        have hkL : k < L := lt_of_lt_of_le hk hnL
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hkL, Nat.mod_eq_of_lt hk₀L] using hmeq'
      subst hk_eq
      have hjk : stewartGet (t ++ v) (j + k) = stewartGet ([g₁, g₂] ++ v) ((j + k) / L) := by
        rw [htEq, List.append_assoc, stewartGet_append]
        change (if (j + k) % L = h₀ then stewartGet ([g₁, g₂] ++ v) ((j + k) / L)
          else stewartGet t₀ ((j + k) % L)) = _
        simp [hmod]
      simp [i, hmod, hq_div, hq'Eq, hb_eq, hjk]
    · simp [hmod]
  · push Not at hhit
    let i := r
    refine ⟨i, by rw [hlen_t]; omega, fun k hk ↦ ?_⟩
    have hik_mod : (i + k) % L = (j + k) % L := by
      dsimp [i]; conv_rhs => rw [← Nat.div_add_mod j L]
      rw [Nat.add_assoc, Nat.mul_add_mod]
    have hne : (j + k) % L ≠ h₀ := hhit k hk
    rw [htEq, List.append_assoc, stewartGet_append t₀ ([g₁, g₂] ++ v) (j + k),
      stewartGet_append t₀ [g₁, g₂] (i + k)]
    change (if (i + k) % L = h₀ then stewartGet [g₁, g₂] ((i + k) / L)
        else stewartGet t₀ ((i + k) % L)) =
      if (j + k) % L = h₀ then stewartGet ([g₁, g₂] ++ v) ((j + k) / L)
      else stewartGet t₀ ((j + k) % L)
    rw [hik_mod]; simp [hne]

/-- Characterization of factors (`List.IsInfix`) of `stewartWord u` in terms of starting index `i`
and pointwise evaluations of `stewartGet u`. -/
theorem infix_stewartWord_iff {w : List StewartSymbol} {u : List StewartPattern} :
    w <:+: stewartWord u ↔
      ∃ i : ℕ, i + w.length ≤ 3 ^ u.length ∧
        ∀ k (hk : k < w.length), stewartGet u (i + k) = w[k] := by
  constructor
  · rintro ⟨s, p, hEq⟩
    have hlen := congrArg List.length hEq
    simp only [List.length_append, length_stewartWord] at hlen
    refine ⟨s.length, by omega, fun k hk ↦ ?_⟩
    have hlt1 : s.length + k < (stewartWord u).length := by rw [length_stewartWord]; omega
    have hlt2 : s.length + k < (s ++ (w ++ p)).length := by simp only [List.length_append]; omega
    have hget : (stewartWord u)[s.length + k]'hlt1 = (s ++ (w ++ p))[s.length + k]'hlt2 := by
      congr 1; rw [← List.append_assoc, hEq]
    rw [getElem_stewartWord] at hget
    rw [hget, List.getElem_append_right (by omega)]
    simp [List.getElem_append_left hk]
  · rintro ⟨i, hi, hget⟩
    refine ⟨(stewartWord u).take i, ((stewartWord u).drop i).drop w.length, ?_⟩
    have hw : w = ((stewartWord u).drop i).take w.length := by
      apply List.ext_getElem
      · simp [length_stewartWord]; omega
      · intro k hk1 _
        rw [List.getElem_take, List.getElem_drop, getElem_stewartWord]
        exact (hget k hk1).symm
    nth_rw 1 [hw]; rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- **Theorem 3 (`\label{thm3}`, `List.IsInfix` form)**: let `2 ≤ t.length` and `t <+: u`. Every
boolean factor `w` of `stewartWord u` of length `w.length ≤ 3 ^ (t.length - 2)` (including `w = []`
trivially) is also a factor of `stewartWord t`. -/
theorem infix_stewartWord_of_prefix {t u : List StewartPattern}
    (ht : 2 ≤ t.length) (hpref : t <+: u) (w : List StewartSymbol)
    (hw : w.length ≤ 3 ^ (t.length - 2)) (hwbool : IsBooleanWord w)
    (hwinfix : w <:+: stewartWord u) : w <:+: stewartWord t := by
  rw [infix_stewartWord_iff] at hwinfix ⊢
  rcases hwinfix with ⟨j, _, hget⟩
  have hbool : ∀ k < w.length, (stewartGet u (j + k)).isBoolean = true := by
    intro k hk; rw [hget k hk]; exact hwbool w[k] (List.getElem_mem hk)
  rcases exists_boolean_factor_of_prefix ht hw hpref hbool with ⟨i, hi, hiEq⟩
  refine ⟨i, hi, fun k hk ↦ ?_⟩
  rw [hiEq k hk, hget k hk]

/-- Bridges `InfiniteWord.infSlice` to `(List.range n).map (fun k ↦ w (i + k))`. -/
theorem infSlice_eq_map_range {α : Type*} (w : ℕ → α) (i n : ℕ) :
    InfiniteWord.infSlice w i n = (List.range n).map fun k ↦ w (i + k) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- **Infinite-word factor bridge**: for `fill : Bool`, `t : ℕ → StewartPattern`, `ℓ ≥ 2`, and
boolean word `w : List Bool` with `w.length ≤ 3 ^ (ℓ - 2)`, `w` occurs as a contiguous factor of
`infiniteStewartWord fill t` if and only if `w.map StewartSymbol.ofBool` occurs as a factor of
`stewartWord (prefixPatterns t ℓ)`. -/
theorem factor_infiniteStewartWord_iff_infix_stewartWord
    (fill : Bool) (t : ℕ → StewartPattern) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (w : List Bool) (hw : w.length ≤ 3 ^ (ℓ - 2)) :
    (∃ i : ℕ, (List.range w.length).map (fun k ↦ infiniteStewartWord fill t (i + k)) = w) ↔
      w.map StewartSymbol.ofBool <:+: stewartWord (prefixPatterns t ℓ) := by
  constructor
  · rintro ⟨i, hi⟩
    let r := max ℓ (i + w.length + 1)
    have hℓ_le : ℓ ≤ r := le_max_left _ _
    have hi_lt : i + w.length < 3 ^ r :=
      lt_of_lt_of_le (nat_lt_three_pow_succ (i + w.length))
        (Nat.pow_le_pow_right (by decide) (by omega))
    rcases exists_pattern_prefix_stewartWord_eq_infiniteStewartWord fill t r with ⟨h, _, hpre⟩
    let u := prefixPatterns t r ++ [h]
    have hpref : prefixPatterns t ℓ <+: u :=
      (prefixPatterns_prefix_of_le t hℓ_le).trans (List.prefix_append _ _)
    have hinfix_u : w.map StewartSymbol.ofBool <:+: stewartWord u := by
      rw [infix_stewartWord_iff]
      refine ⟨i, ?_, fun k hk ↦ ?_⟩
      · simp only [List.length_map, u, List.length_append, length_prefixPatterns,
          List.length_singleton]
        exact le_trans (le_of_lt hi_lt) (Nat.pow_le_pow_right (by decide) (by omega))
      · simp only [List.length_map] at hk
        have hik : i + k < 3 ^ r := lt_of_lt_of_le (Nat.add_lt_add_left hk i) (le_of_lt hi_lt)
        rw [hpre (i + k) hik, List.getElem_map, infiniteStewartSymbolWord_def]
        congr 1
        have hget := congrArg (fun l : List Bool ↦ l[k]?) hi
        simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some,
          List.getElem?_eq_getElem hk, Option.some.injEq] at hget
        exact hget
    exact infix_stewartWord_of_prefix (by simpa using hℓ) hpref
      (w.map StewartSymbol.ofBool) (by simpa using hw) (isBooleanWord_map_ofBool w) hinfix_u
  · intro hinfix
    rw [infix_stewartWord_iff] at hinfix
    rcases hinfix with ⟨i, hi, hget⟩
    simp only [List.length_map, length_prefixPatterns] at hi hget
    refine ⟨i, List.ext_getElem (by simp) fun k _ hk2 ↦ ?_⟩
    simp only [List.getElem_map, List.getElem_range]
    have hsym := hget k hk2; rw [List.getElem_map] at hsym
    have hik_lt : i + k < 3 ^ ℓ := by omega
    have hik_ne : i + k ≠ holeIndex (prefixPatterns t ℓ) := by
      intro hEq
      have hhole : stewartGet (prefixPatterns t ℓ) (i + k) = .hole :=
        hEq ▸ stewartGet_holeIndex (prefixPatterns t ℓ)
      rw [hsym] at hhole; exact StewartSymbol.ofBool_ne_hole w[k] hhole
    rw [infiniteStewartWord_def,
      infiniteToeplitzLimit_eq_stewartGet_of_ne_holeIndex t hik_lt hik_ne, hsym,
      StewartSymbol.toBool_ofBool]

/-- Membership of `w` (`w.length ≤ 3 ^ (ℓ - 2)`, `ℓ ≥ 2`) in `InfiniteWord.oneSidedWordFactors`
of `infiniteStewartWord fill t` is equivalent to
`w.map StewartSymbol.ofBool <:+: stewartWord (prefixPatterns t ℓ)`. -/
theorem mem_oneSidedWordFactors_infiniteStewartWord_iff
    (fill : Bool) (t : ℕ → StewartPattern) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (w : List Bool) (hw : w.length ≤ 3 ^ (ℓ - 2)) :
    w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t) ↔
      w.map StewartSymbol.ofBool <:+: stewartWord (prefixPatterns t ℓ) := by
  rw [InfiniteWord.mem_oneSidedWordFactors_iff]
  simp only [infSlice_eq_map_range]
  exact factor_infiniteStewartWord_iff_infix_stewartWord fill t hℓ w hw

/-- Membership of `w` in `InfiniteWord.oneSidedLanguageOfLength (infiniteStewartWord fill t) n` for
`n ≤ 3 ^ (ℓ - 2)` (`ℓ ≥ 2`). -/
theorem mem_oneSidedLanguageOfLength_infiniteStewartWord_iff
    (fill : Bool) (t : ℕ → StewartPattern) {ℓ n : ℕ} (hℓ : 2 ≤ ℓ)
    (hn : n ≤ 3 ^ (ℓ - 2)) (w : List Bool) :
    w ∈ InfiniteWord.oneSidedLanguageOfLength (infiniteStewartWord fill t) n ↔
      w.length = n ∧ w.map StewartSymbol.ofBool <:+: stewartWord (prefixPatterns t ℓ) := by
  constructor
  · intro hw
    have hwlen : w.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hw
    refine ⟨hwlen, ?_⟩
    rw [← factor_infiniteStewartWord_iff_infix_stewartWord fill t hℓ w (hwlen ▸ hn)]
    rcases hw with ⟨i, rfl⟩
    exact ⟨i, by rw [InfiniteWord.length_infSlice, ← infSlice_eq_map_range]⟩
  · rintro ⟨rfl, hinfix⟩
    rw [← factor_infiniteStewartWord_iff_infix_stewartWord fill t hℓ w hn] at hinfix
    rcases hinfix with ⟨i, hi⟩
    exact ⟨i, by rw [infSlice_eq_map_range, hi]⟩

/-! ### 3. Sharpness of the Bound $3^{\ell - 2}$ (Remark 4) -/

private theorem not_exists_two_zeros_stewartGet_a_d :
    ¬ ∃ i : ℕ, i + 2 ≤ 9 ∧
      stewartGet [.a, .d] i = .zero ∧ stewartGet [.a, .d] (i + 1) = .zero := by
  rintro ⟨i, hi, h0, h1⟩
  have h : ∀ j ∈ Finset.range 8,
      ¬ (stewartGet [.a, .d] j = .zero ∧ stewartGet [.a, .d] (j + 1) = .zero) := by
    simp only [stewartGet_cons, stewartGet_nil]; decide
  exact h i (Finset.mem_range.mpr (by omega)) ⟨h0, h1⟩

private theorem optimality_witness_ind (m : ℕ) :
    ∃ (t u : List StewartPattern) (j : ℕ),
      t.length = m + 2 ∧ t <+: u ∧ j + (3 ^ m + 1) ≤ 3 ^ u.length ∧
      (∀ k < 3 ^ m + 1, (stewartGet u (j + k)).isBoolean = true) ∧
      ¬ ∃ i : ℕ, i + (3 ^ m + 1) ≤ 3 ^ t.length ∧
        ∀ k < 3 ^ m + 1, stewartGet t (i + k) = stewartGet u (j + k) := by
  induction m with
  | zero =>
    have hu0 : stewartGet [.a, .d, .a] 5 = .zero := by
      simp only [stewartGet_cons, stewartGet_nil]; decide
    have hu1 : stewartGet [.a, .d, .a] 6 = .zero := by
      simp only [stewartGet_cons, stewartGet_nil]; decide
    refine ⟨[.a, .d], [.a, .d, .a], 5, rfl, ⟨[.a], rfl⟩, by decide, ?_, ?_⟩
    · intro k hk; have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl <;> simp [hu0, hu1]
    · rintro ⟨i, hi, hEq⟩
      exact not_exists_two_zeros_stewartGet_a_d
        ⟨i, hi, (hEq 0 (by decide)).trans hu0, (hEq 1 (by decide)).trans hu1⟩
  | succ m ih =>
    rcases ih with ⟨t, u, j, hlen, hpref, hj, hbool, hnot⟩
    refine ⟨.e :: t, .e :: u, 3 * j, by simp [hlen], List.cons_prefix_cons.mpr ⟨rfl, hpref⟩,
      by simp only [List.length_cons, pow_succ']; omega, ?_, ?_⟩
    · intro k hk
      rw [stewartGet_cons, StewartPattern.holePos_e, Fin.val_zero]
      split_ifs with hmod
      · have hdiv : (3 * j + k) / 3 = j + k / 3 := by omega
        have hkdiv : k / 3 < 3 ^ m + 1 := by rw [pow_succ'] at hk; omega
        rw [hdiv]; exact hbool (k / 3) hkdiv
      · rw [StewartPattern.isBoolean_patternGet_iff]
        intro hEq; exact hmod (congrArg Fin.val hEq)
    · rintro ⟨i, hi, hEq⟩
      have hlen_gt : 3 < 3 ^ (m + 1) + 1 := by
        have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
        rw [pow_succ']; omega
      have hi_mod : i % 3 = 0 := by
        have h1 := hEq 1 (by omega); have h2 := hEq 2 (by omega)
        rw [stewartGet_cons, stewartGet_cons, StewartPattern.holePos_e, Fin.val_zero] at h1 h2
        have hj1 : (3 * j + 1) % 3 ≠ 0 := by omega
        have hj2 : (3 * j + 2) % 3 ≠ 0 := by omega
        have hf1 : Fin.ofNat 3 (3 * j + 1) = 1 := Fin.ext (by simp)
        have hf2 : Fin.ofNat 3 (3 * j + 2) = 2 := Fin.ext (by simp)
        simp only [hj1, ↓reduceIte, hf1] at h1; simp only [hj2, ↓reduceIte, hf2] at h2
        change _ = StewartSymbol.zero at h1; change _ = StewartSymbol.one at h2
        by_contra hne
        have hcases : i % 3 = 1 ∨ i % 3 = 2 := by omega
        rcases hcases with h_one | h_two
        · have hi1 : (i + 1) % 3 ≠ 0 := by omega
          have hif1 : Fin.ofNat 3 (i + 1) = 2 := Fin.ext (by simp; omega)
          simp only [hi1, ↓reduceIte, hif1] at h1; cases h1
        · have hi2 : (i + 2) % 3 ≠ 0 := by omega
          have hif2 : Fin.ofNat 3 (i + 2) = 1 := Fin.ext (by simp; omega)
          simp only [hi2, ↓reduceIte, hif2] at h2; cases h2
      apply hnot
      refine ⟨i / 3, by simp only [List.length_cons, pow_succ'] at hi; omega, fun k' hk' ↦ ?_⟩
      have hk3 : 3 * k' < 3 ^ (m + 1) + 1 := by rw [pow_succ']; omega
      have h3 := hEq (3 * k') hk3
      rw [stewartGet_cons, stewartGet_cons, StewartPattern.holePos_e, Fin.val_zero] at h3
      have himod : (i + 3 * k') % 3 = 0 := by omega
      have hjmod : (3 * j + 3 * k') % 3 = 0 := by omega
      have hidiv : (i + 3 * k') / 3 = i / 3 + k' := by omega
      have hjdiv : (3 * j + 3 * k') / 3 = j + k' := by omega
      simp only [himod, hjmod, ↓reduceIte, hidiv, hjdiv] at h3; exact h3

/-- **Remark 4 (optimality of the bound $3^{\ell - 2}$)**: for every pattern length $\ell \ge 2$,
there exist a finite pattern sequence `t : List StewartPattern` of length `ℓ`, an extension `u`
with `t <+: u`, and a boolean factor `w` of `stewartWord u` of length $3^{\ell - 2} + 1$ that does
not occur as a factor of `stewartWord t`. -/
theorem optimality_of_bound_thm3 {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ (t u : List StewartPattern) (w : List StewartSymbol),
      t.length = ℓ ∧ t <+: u ∧ w.length = 3 ^ (ℓ - 2) + 1 ∧
      IsBooleanWord w ∧ w <:+: stewartWord u ∧ ¬ w <:+: stewartWord t := by
  rcases optimality_witness_ind (ℓ - 2) with ⟨t, u, j, hlen, hpref, hj, hbool, hnot⟩
  let n := 3 ^ (ℓ - 2) + 1; let w := (List.range n).map (fun k ↦ stewartGet u (j + k))
  refine ⟨t, u, w, by omega, hpref, by simp [w, n], ?_, ?_, ?_⟩
  · intro s hs; rcases List.mem_map.mp hs with ⟨k, hk, rfl⟩; exact hbool k (List.mem_range.mp hk)
  · rw [infix_stewartWord_iff]; refine ⟨j, by simpa [w, n] using hj, fun k _ ↦ by simp [w]⟩
  · intro hinfix; rw [infix_stewartWord_iff] at hinfix; rcases hinfix with ⟨i, hi, hget⟩
    refine hnot ⟨i, by simpa [w, n] using hi, fun k hk ↦ ?_⟩
    have hk' : k < w.length := by simp [w, n, hk]
    simpa [w] using hget k hk'

end Papers.arxiv_2112_12125
