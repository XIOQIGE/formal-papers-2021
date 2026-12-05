module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "A Rauzy fractal unbounded
   in all directions of the plane", arXiv:2102.02497v2 (arXiv:2102.02497),
   https://arxiv.org/abs/2102.02497, DOI: https://doi.org/10.5802/crmath.162. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_02497.Substitutions

/-!
# Synchronization and Forward Episturmian Theory of Arnoux–Rauzy Substitutions

This module establishes the palindromic-prefix structure (`palWord`), exact block synchronization
of the elementary Arnoux–Rauzy substitutions `arSub i`, and the forward direction showing that every
standard episturmian word, Arnoux–Rauzy episturmian word (`2 ≤ d`), and ternary Arnoux–Rauzy word
(`d = 3`) is a strict episturmian word, from Mélodie Andrieu, *"A Rauzy fractal unbounded in
all directions of the plane"* (`arXiv:2102.02497v2`,
`Arxiv_Rauzy_fractalv2.tex`, under standard Lean axioms,
Sections 1–3).

## Main declarations

- **Iterated palindromic closures and reversal invariance**:
  - `palWord`: iterated palindromic closure `palWord [] = []`,
    `palWord (i :: tl) = evalSub (arSub i) (palWord tl) ++ [i]`, with `palWord_def`, `palWord_nil`,
    `palWord_cons`, `palindrome_palWord`, `length_le_length_palWord`,
    `evalSubList_map_arSub_singleton_isPrefix_palWord`, `palWord_append_singleton_isPrefix`, and
    `infPrefix_standardWordOfDirective_palWord`.
  - `reverse_mem_oneSidedWordFactors_standardWordOfDirective`: reversal closure of the
    factor language of `standardWordOfDirective s` for `2 ≤ d`.
- **Exact block synchronization of `arSub i`**:
  - `eq_or_eq_of_pair_mem_oneSidedWordFactors_evalSubInf_arSub`,
    `evalSub_arSub_append_singleton_isPrefix_iff`,
    `evalSub_arSub_append_singleton_isSuffix_iff`,
    `evalSub_arSub_append_singleton_isInfix_iff`,
    `evalSub_arSub_append_singleton_injective`,
    `exists_eq_evalSub_arSub_append_singleton`.
  - `evalSubInf_arSub_zero`,
    `cons_mem_oneSidedWordFactors_evalSubInf_arSub_iff`,
    `append_i_mem_of_mem_oneSidedWordFactors_evalSubInf_arSub`,
    `evalSub_arSub_append_singleton_mem_oneSidedWordFactors_evalSubInf_iff`,
    `evalSub_arSub_append_right_mem_oneSidedWordFactors_evalSubInf_iff`,
    `cons_evalSub_arSub_append_mem_oneSidedWordFactors_evalSubInf_iff`,
    `isRightSpecialFactor_evalSubInf_arSub_iff`,
    `isLeftSpecialFactor_evalSubInf_arSub_iff`.
- **Forward direction (`2 ≤ d` and `d = 3`)**:
  - `IsStandardEpisturmianWord.isStrictEpisturmianWord`,
    `IsEpisturmianArWord.isStrictEpisturmianWord`,
    `IsArnouxRauzyWord.isStrictEpisturmianWord`.

## Source correspondence

Anchored to `Arxiv_Rauzy_fractalv2.tex`, Section 1 & Section 2
(``, lines 180, 225) and Section 3 (``,
lines 285–286).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_02497

/-! ### 1. Iterated Palindromic Closures and Reversal Invariance -/

section PalindromicPrefixes

/-- Iterated palindromic word associated with a finite directive index list `p : List (Fin d)`,
defined recursively by `palWord [] = []` and
`palWord (i :: tl) = evalSub (arSub i) (palWord tl) ++ [i]`. -/
def palWord {d : ℕ} (p : List (Fin d)) : List (Fin d) :=
  p.foldr (fun i acc ↦ evalSub (arSub i) acc ++ [i]) []

theorem palWord_def {d : ℕ} (p : List (Fin d)) :
    palWord p = p.foldr (fun i acc ↦ evalSub (arSub i) acc ++ [i]) [] := rfl

@[simp, grind =]
theorem palWord_nil {d : ℕ} : palWord ([] : List (Fin d)) = [] := rfl

@[simp, grind =]
theorem palWord_cons {d : ℕ} (i : Fin d) (tl : List (Fin d)) :
    palWord (i :: tl) = evalSub (arSub i) (palWord tl) ++ [i] := rfl

/-- Every word `palWord p` is a palindrome. -/
theorem palindrome_palWord {d : ℕ} (p : List (Fin d)) : (palWord p).Palindrome := by
  induction p with
  | nil => exact List.Palindrome.nil
  | cons i tl ih =>
    rw [palWord_cons]
    exact palindrome_evalSub_arSub_append_singleton i ih

/-- The length of `palWord p` is at least `p.length`. -/
theorem length_le_length_palWord {d : ℕ} (p : List (Fin d)) :
    p.length ≤ (palWord p).length := by
  induction p with
  | nil => simp
  | cons i tl ih =>
    rw [List.length_cons, palWord_cons, List.length_append, List.length_singleton]
    have hle := length_le_length_evalSub_of_ne_nil (arSub_ne_nil i) (palWord tl)
    omega

/-- For every `p : List (Fin d)` and `a : Fin d`, the substituted singleton
`evalSubList (p.map arSub) [a]` is a prefix of `palWord (p ++ [a])`. -/
theorem evalSubList_map_arSub_singleton_isPrefix_palWord {d : ℕ}
    (p : List (Fin d)) (a : Fin d) :
    evalSubList (p.map arSub) [a] <+: palWord (p ++ [a]) := by
  induction p with
  | nil => simp
  | cons i tl ih =>
    rw [List.map_cons, evalSubList_cons, List.cons_append, palWord_cons]
    exact (IsPrefix.evalSub ih (arSub i)).trans (List.prefix_append _ _)

lemma head_evalSub_arSub_append_singleton {d : ℕ} (i : Fin d) (u : List (Fin d)) :
    ∃ t : List (Fin d), evalSub (arSub i) u ++ [i] = i :: t := by
  rcases u with _ | ⟨a, tl⟩
  · exact ⟨[], rfl⟩
  · obtain ⟨t, ht⟩ := head_evalSub_arSub i (List.cons_ne_nil a tl)
    exact ⟨t ++ [i], by rw [ht, List.cons_append]⟩

/-- Extending the directive index list by `[a]` extends `palWord p` by `a` on the right:
`palWord p ++ [a]` is a prefix of `palWord (p ++ [a])`. -/
theorem palWord_append_singleton_isPrefix {d : ℕ} (p : List (Fin d)) (a : Fin d) :
    palWord p ++ [a] <+: palWord (p ++ [a]) := by
  induction p with
  | nil => simp
  | cons i tl ih =>
    obtain ⟨r, hr⟩ := ih
    rw [List.cons_append, palWord_cons, palWord_cons, ← hr, evalSub_append, evalSub_append,
      evalSub_singleton]
    by_cases hai : a = i
    · subst hai
      obtain ⟨t, ht⟩ := head_evalSub_arSub_append_singleton a r
      refine ⟨t, ?_⟩
      rw [arSub_same]
      calc
        evalSub (arSub a) (palWord tl) ++ [a] ++ [a] ++ t =
            evalSub (arSub a) (palWord tl) ++ ([a] ++ ([a] ++ t)) := by
          simp [List.append_assoc]
        _ = evalSub (arSub a) (palWord tl) ++ (a :: (a :: t)) := rfl
        _ = evalSub (arSub a) (palWord tl) ++ (a :: (evalSub (arSub a) r ++ [a])) := by rw [← ht]
        _ = evalSub (arSub a) (palWord tl) ++ [a] ++ evalSub (arSub a) r ++ [a] := by
          simp [List.append_assoc]
    · refine ⟨evalSub (arSub i) r ++ [i], ?_⟩
      simp only [arSub_of_ne hai, List.append_assoc, List.cons_append, List.nil_append]

private lemma infPrefix_evalSubInf_arSub_append_singleton {d : ℕ} (i : Fin d)
    {w' : ℕ → Fin d} {u' : List (Fin d)} (hu' : List.infPrefix w' u'.length = u') :
    List.infPrefix (evalSubInf (arSub i) w') (evalSub (arSub i) u' ++ [i]).length =
      evalSub (arSub i) u' ++ [i] := by
  set k := u'.length
  obtain ⟨t, ht⟩ := head_evalSub_arSub i (List.cons_ne_nil (w' k) [])
  rw [evalSub_singleton] at ht
  have hpref : evalSub (arSub i) u' ++ [i] <+:
      evalSub (arSub i) (List.infPrefix w' (k + 1)) := by
    rw [List.infPrefix_succ, hu', evalSub_append, evalSub_singleton, ht]
    exact ⟨t, by simp [List.append_assoc]⟩
  have hle : (evalSub (arSub i) u' ++ [i]).length ≤
      (evalSub (arSub i) (List.infPrefix w' (k + 1))).length :=
    hpref.length_le
  have hbig := infPrefix_evalSubInf_length_evalSub (arSub_ne_nil i) w' (k + 1)
  obtain ⟨q, hq⟩ := hpref
  have htake := congrArg (List.take (evalSub (arSub i) u' ++ [i]).length) hbig
  rwa [List.infPrefix_take, Nat.min_eq_left hle, ← hq, List.take_left] at htake

/-- Whenever `List.infPrefix s p.length = p.map arSub` for an Arnoux–Rauzy directive sequence `s`
(`2 ≤ d`), the palindrome `palWord p` is a prefix of `standardWordOfDirective s`. -/
theorem infPrefix_standardWordOfDirective_palWord {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) {p : List (Fin d)}
    (hp : List.infPrefix s p.length = p.map arSub) :
    List.infPrefix (standardWordOfDirective s) (palWord p).length = palWord p := by
  induction p generalizing s with
  | nil => simp
  | cons i tl ih =>
    have hstep : List.infPrefix s (tl.length + 1) =
        s 0 :: List.infPrefix (fun n ↦ s (n + 1)) tl.length := by
      rw [List.infPrefix_def, List.range_succ_eq_map, List.map_cons, List.map_map,
        Function.comp_def, ← List.infPrefix_def]
    rw [List.length_cons, hstep, List.map_cons, List.cons.injEq] at hp
    have htl := ih hs.shift hp.2
    rw [standardWordOfDirective_eq_evalSubInf_shift hd hs, hp.1, palWord_cons]
    exact infPrefix_evalSubInf_arSub_append_singleton i htl

private lemma exists_index_list_of_isArDirectiveSeq {d : ℕ}
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) (m : ℕ) :
    ∃ p : List (Fin d), p.length = m ∧ List.infPrefix s m = p.map arSub := by
  classical
  let idx : ℕ → Fin d := fun k ↦ Classical.choose (hs.1 k)
  have hidx : ∀ k : ℕ, arSub (idx k) = s k := fun k ↦ Classical.choose_spec (hs.1 k)
  refine ⟨List.infPrefix idx m, List.length_infPrefix idx m, ?_⟩
  rw [List.infPrefix_def, List.infPrefix_def, List.map_map, Function.comp_def]
  simp_rw [hidx]

/-- For `2 ≤ d` and any Arnoux–Rauzy directive sequence `s`, the factor set of
`standardWordOfDirective s` is closed under word reversal. -/
theorem reverse_mem_oneSidedWordFactors_standardWordOfDirective {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) {u : List (Fin d)}
    (hu : u ∈ InfiniteWord.oneSidedWordFactors (standardWordOfDirective s)) :
    u.reverse ∈ InfiniteWord.oneSidedWordFactors (standardWordOfDirective s) := by
  set w₀ := standardWordOfDirective s
  obtain ⟨k, hk⟩ := mem_oneSidedWordFactors_iff_exists_infix_infPrefix.mp hu
  obtain ⟨p, hp_len, hp_eq⟩ := exists_index_list_of_isArDirectiveSeq hs k
  have hpal_pref := infPrefix_standardWordOfDirective_palWord hd hs (hp_len.symm ▸ hp_eq)
  have hle : k ≤ (palWord p).length := hp_len ▸ length_le_length_palWord p
  have hpref : List.infPrefix w₀ k <+: palWord p := by
    rw [← hpal_pref]; exact List.infPrefix_prefix_of_le hle
  obtain ⟨x, y, hxy⟩ := hk.trans hpref.isInfix
  have hrev_infix : u.reverse <:+: palWord p := by
    refine ⟨y.reverse, x.reverse, ?_⟩
    have hrev := congrArg List.reverse hxy
    rw [List.reverse_append, List.reverse_append,
      List.Palindrome.iff_reverse_eq.mp (palindrome_palWord p)] at hrev
    simpa [List.append_assoc] using hrev
  have hpal_mem : palWord p ∈ InfiniteWord.oneSidedWordFactors w₀ := by
    rw [← hpal_pref]; exact infPrefix_mem_oneSidedWordFactors w₀ _
  exact mem_oneSidedWordFactors_of_infix hrev_infix hpal_mem

private lemma reverse_infPrefix_append_mem_standardWordOfDirective {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) (n : ℕ) (a : Fin d) :
    (List.infPrefix (standardWordOfDirective s) n).reverse ++ [a] ∈
      InfiniteWord.oneSidedWordFactors (standardWordOfDirective s) := by
  classical
  set w₀ := standardWordOfDirective s
  obtain ⟨m, hm_eq, hm_gt⟩ := (hs.2 a).exists_gt n
  let idx : ℕ → Fin d := fun k ↦ Classical.choose (hs.1 k)
  have hidx : ∀ k : ℕ, arSub (idx k) = s k := fun k ↦ Classical.choose_spec (hs.1 k)
  have hidx_m : idx m = a := arSub_injective ((hidx m).trans hm_eq)
  set p := List.infPrefix idx m
  have hp_map : List.infPrefix s p.length = p.map arSub := by
    dsimp only [p]
    rw [List.length_infPrefix, List.infPrefix_def, List.infPrefix_def, List.map_map,
      Function.comp_def]
    simp_rw [hidx]
  have hpa_map : List.infPrefix s (p ++ [a]).length = (p ++ [a]).map arSub := by
    rw [List.length_append, List.length_singleton, List.length_infPrefix, List.infPrefix_succ,
      List.map_append, List.map_singleton, ← hidx_m, hidx m]
    dsimp only [p] at hp_map ⊢
    rw [List.length_infPrefix] at hp_map
    rw [hp_map]
  have hpal_p := infPrefix_standardWordOfDirective_palWord hd hs hp_map
  have hpal_pa := infPrefix_standardWordOfDirective_palWord hd hs hpa_map
  have hn_le : n ≤ (palWord p).length := by
    have hplen : p.length = m := List.length_infPrefix idx m
    have := length_le_length_palWord p
    omega
  obtain ⟨q, hq⟩ : List.infPrefix w₀ n <+: palWord p := by
    rw [← hpal_p]; exact List.infPrefix_prefix_of_le hn_le
  have hsuf : q.reverse ++ ((List.infPrefix w₀ n).reverse ++ [a]) = palWord p ++ [a] := by
    rw [← List.append_assoc]; congr 1
    have hrev := congrArg List.reverse hq
    rwa [List.reverse_append, List.Palindrome.iff_reverse_eq.mp (palindrome_palWord p)] at hrev
  have hinfix₁ : (List.infPrefix w₀ n).reverse ++ [a] <:+: palWord p ++ [a] :=
    ⟨q.reverse, [], by simp [hsuf]⟩
  have hinfix := hinfix₁.trans (palWord_append_singleton_isPrefix p a).isInfix
  have hmem_pa : palWord (p ++ [a]) ∈ InfiniteWord.oneSidedWordFactors w₀ := by
    rw [← hpal_pa]; exact infPrefix_mem_oneSidedWordFactors w₀ _
  exact mem_oneSidedWordFactors_of_infix hinfix hmem_pa

end PalindromicPrefixes

/-! ### 2. Exact Block Synchronization of `arSub i` -/

section Synchronization

private lemma no_double_ne_of_infix_evalSub_arSub_append {d : ℕ} (i : Fin d)
    (u : List (Fin d)) {a b : Fin d} (h : [a, b] <:+: evalSub (arSub i) u ++ [i]) :
    a = i ∨ b = i := by
  induction u with
  | nil => have hlen := h.length_le; simp at hlen
  | cons c tl ih =>
    obtain ⟨t, ht⟩ := head_evalSub_arSub_append_singleton i tl
    rw [evalSub_cons, List.append_assoc] at h
    by_cases hci : c = i
    · subst hci
      rw [arSub_same, List.singleton_append] at h
      obtain ⟨l, r, hlr⟩ := h
      rcases l with _ | ⟨x, l'⟩
      · rw [ht] at hlr; simp only [List.nil_append, List.cons_append, List.cons.injEq] at hlr
        exact Or.inl hlr.1
      · simp only [List.cons_append, List.cons.injEq] at hlr
        exact ih ⟨l', r, hlr.2⟩
    · rw [arSub_of_ne hci] at h
      obtain ⟨l, r, hlr⟩ := h
      rcases l with _ | ⟨x, _ | ⟨y, l'⟩⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hlr; exact Or.inl hlr.1
      · rw [ht] at hlr; simp only [List.cons_append, List.nil_append, List.cons.injEq] at hlr
        exact Or.inr hlr.2.2.1
      · simp only [List.cons_append, List.cons.injEq] at hlr; exact ih ⟨l', r, hlr.2.2⟩

/-- In `evalSubInf (arSub i) w'`, no factor `[a, b]` of length `2` can have both `a ≠ i` and
`b ≠ i`. -/
theorem eq_or_eq_of_pair_mem_oneSidedWordFactors_evalSubInf_arSub {d : ℕ} (i : Fin d)
    (w' : ℕ → Fin d) {a b : Fin d}
    (hab : [a, b] ∈ InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w')) :
    a = i ∨ b = i := by
  obtain ⟨y, _, hy⟩ := (mem_oneSidedWordFactors_evalSubInf_iff (arSub_ne_nil i) w' [a, b]).mp hab
  exact no_double_ne_of_infix_evalSub_arSub_append i y (hy.trans (List.prefix_append _ [i]).isInfix)

private lemma cons_evalSub_arTwinSub_isPrefix_iff {d : ℕ} (i : Fin d) {u₁ u₂ : List (Fin d)} :
    i :: evalSub (arTwinSub i) u₁ <+: i :: evalSub (arTwinSub i) u₂ ↔ u₁ <+: u₂ := by
  rw [List.cons_prefix_cons]; simp only [true_and]
  refine ⟨fun h ↦ ?_, fun h ↦ IsPrefix.evalSub h (arTwinSub i)⟩
  induction u₁ generalizing u₂ with
  | nil => exact List.nil_prefix
  | cons a tl₁ ih =>
    rcases u₂ with _ | ⟨b, tl₂⟩
    · have hlen := h.length_le
      rw [evalSub_cons, evalSub_nil, List.length_append, List.length_nil] at hlen
      have hpos : 0 < (arTwinSub i a).length := by rw [arTwinSub_def]; split_ifs <;> simp
      omega
    · rw [evalSub_cons, evalSub_cons] at h
      by_cases hai : a = i
      · subst hai; rw [arTwinSub_same, List.singleton_append] at h
        by_cases hbi : b = a
        · subst hbi; rw [arTwinSub_same, List.singleton_append, List.cons_prefix_cons] at h
          exact List.cons_prefix_cons.mpr ⟨rfl, ih h.2⟩
        · rw [arTwinSub_of_ne hbi] at h; obtain ⟨r, hr⟩ := h
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
          exact absurd hr.1.symm hbi
      · rw [arTwinSub_of_ne hai] at h
        by_cases hbi : b = i
        · subst hbi; rw [arTwinSub_same, List.singleton_append] at h; obtain ⟨r, hr⟩ := h
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
          exact absurd hr.1 hai
        · rw [arTwinSub_of_ne hbi] at h; obtain ⟨r, hr⟩ := h
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr
          exact List.cons_prefix_cons.mpr ⟨hr.1, ih ⟨r, hr.2.2⟩⟩

/-- Prefix synchronization of `u ↦ evalSub (arSub i) u ++ [i]`. -/
theorem evalSub_arSub_append_singleton_isPrefix_iff {d : ℕ} (i : Fin d) {u₁ u₂ : List (Fin d)} :
    evalSub (arSub i) u₁ ++ [i] <+: evalSub (arSub i) u₂ ++ [i] ↔ u₁ <+: u₂ := by
  simp only [evalSub_arSub_append_singleton]
  exact cons_evalSub_arTwinSub_isPrefix_iff i

/-- Suffix synchronization of `u ↦ evalSub (arSub i) u ++ [i]`. -/
theorem evalSub_arSub_append_singleton_isSuffix_iff {d : ℕ} (i : Fin d) {u₁ u₂ : List (Fin d)} :
    evalSub (arSub i) u₁ ++ [i] <:+ evalSub (arSub i) u₂ ++ [i] ↔ u₁ <:+ u₂ := by
  rw [← List.reverse_prefix, ← List.reverse_prefix (l₁ := u₁)]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    reverse_evalSub_arSub]
  exact cons_evalSub_arTwinSub_isPrefix_iff i

/-- Infix synchronization of `u ↦ evalSub (arSub i) u ++ [i]`. -/
theorem evalSub_arSub_append_singleton_isInfix_iff {d : ℕ} (i : Fin d) {u₁ u₂ : List (Fin d)} :
    evalSub (arSub i) u₁ ++ [i] <:+: evalSub (arSub i) u₂ ++ [i] ↔ u₁ <:+: u₂ := by
  constructor
  · intro h
    induction u₂ with
    | nil =>
      obtain ⟨l, r, hlr⟩ := h
      rcases l with _ | ⟨x, l'⟩
      · rw [List.nil_append] at hlr
        exact ((evalSub_arSub_append_singleton_isPrefix_iff i).mp ⟨r, hlr⟩).isInfix
      · have hlen := congrArg List.length hlr
        obtain ⟨t, ht⟩ := head_evalSub_arSub_append_singleton i u₁
        rw [ht] at hlen; simp at hlen
    | cons b tl ih =>
      obtain ⟨l, r, hlr⟩ := h
      rcases l with _ | ⟨x, l'⟩
      · rw [List.nil_append] at hlr
        exact ((evalSub_arSub_append_singleton_isPrefix_iff i).mp ⟨r, hlr⟩).isInfix
      · rw [evalSub_cons, List.append_assoc] at hlr
        by_cases hbi : b = i
        · subst hbi
          rw [arSub_same, List.singleton_append, List.cons_append] at hlr
          simp only [List.cons_append, List.cons.injEq] at hlr
          exact (ih ⟨l', r, by simpa [List.append_assoc] using hlr.2⟩).trans
            (List.suffix_cons b tl).isInfix
        · rw [arSub_of_ne hbi] at hlr
          rcases l' with _ | ⟨y, l''⟩
          · obtain ⟨t, ht⟩ := head_evalSub_arSub_append_singleton i u₁
            rw [ht] at hlr
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hlr
            exact absurd hlr.2.1.symm hbi
          · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hlr
            exact (ih ⟨l'', r, by simpa [List.append_assoc] using hlr.2.2⟩).trans
              (List.suffix_cons b tl).isInfix
  · rintro ⟨p, q, rfl⟩
    obtain ⟨t, ht⟩ := head_evalSub_arSub_append_singleton i q
    refine ⟨evalSub (arSub i) p, t, ?_⟩
    rw [evalSub_append, evalSub_append]
    calc
      evalSub (arSub i) p ++ (evalSub (arSub i) u₁ ++ [i]) ++ t =
          evalSub (arSub i) p ++ evalSub (arSub i) u₁ ++ ([i] ++ t) := by
        simp [List.append_assoc]
      _ = evalSub (arSub i) p ++ evalSub (arSub i) u₁ ++ (i :: t) := by simp
      _ = evalSub (arSub i) p ++ evalSub (arSub i) u₁ ++ (evalSub (arSub i) q ++ [i]) := by
        rw [← ht]
      _ = evalSub (arSub i) p ++ evalSub (arSub i) u₁ ++ evalSub (arSub i) q ++ [i] := by
        simp [List.append_assoc]

/-- Injectivity of `u ↦ evalSub (arSub i) u ++ [i]`. -/
theorem evalSub_arSub_append_singleton_injective {d : ℕ} (i : Fin d) :
    Function.Injective (fun u : List (Fin d) ↦ evalSub (arSub i) u ++ [i]) := by
  intro u₁ u₂ heq
  dsimp only at heq
  have hp₁ : evalSub (arSub i) u₁ ++ [i] <+: evalSub (arSub i) u₂ ++ [i] := by rw [heq]
  have hp₂ : evalSub (arSub i) u₂ ++ [i] <+: evalSub (arSub i) u₁ ++ [i] := by rw [heq]
  have h₁ := (evalSub_arSub_append_singleton_isPrefix_iff i).mp hp₁
  have h₂ := (evalSub_arSub_append_singleton_isPrefix_iff i).mp hp₂
  exact h₁.eq_of_length (le_antisymm h₁.length_le h₂.length_le)

/-- Exact characterization of finite words of the form `evalSub (arSub i) u ++ [i]`: any word `v`
starting with `i`, ending with `i`, and having no length-`2` infix `[a, b]` with `a ≠ i` and
`b ≠ i` equals `evalSub (arSub i) u ++ [i]` for some `u : List (Fin d)`. -/
theorem exists_eq_evalSub_arSub_append_singleton {d : ℕ} (i : Fin d) {v : List (Fin d)}
    (hpref : [i] <+: v) (hsuf : [i] <:+ v)
    (hno : ∀ a b : Fin d, [a, b] <:+: v → a = i ∨ b = i) :
    ∃ u : List (Fin d), v = evalSub (arSub i) u ++ [i] := by
  suffices haux : ∀ n : ℕ, ∀ w : List (Fin d), w.length = n → ([i] <+: w) → ([i] <:+ w) →
      (∀ a b : Fin d, [a, b] <:+: w → a = i ∨ b = i) →
      ∃ u : List (Fin d), w = evalSub (arSub i) u ++ [i] from
    haux v.length v rfl hpref hsuf hno
  intro n
  refine Nat.strongRecOn n fun n ih w hlen hp hs hn ↦ ?_
  obtain ⟨rest, rfl⟩ := hp
  rw [List.singleton_append] at hlen hs hn ⊢
  rcases rest with _ | ⟨y, rest'⟩
  · exact ⟨[], rfl⟩
  · by_cases hyi : y = i
    · subst hyi
      have hs' : [y] <:+ y :: rest' := by
        obtain ⟨p, hp'⟩ := hs
        rcases p with _ | ⟨z, p'⟩
        · simp at hp'
        · simp only [List.cons_append, List.cons.injEq] at hp'; exact ⟨p', hp'.2⟩
      have hn' : ∀ a b : Fin d, [a, b] <:+: y :: rest' → a = y ∨ b = y :=
        fun a b hab ↦ hn a b (hab.trans (List.suffix_cons y (y :: rest')).isInfix)
      obtain ⟨u', hu'⟩ := ih (y :: rest').length (by simp [← hlen]) (y :: rest') rfl
        ⟨rest', rfl⟩ hs' hn'
      exact ⟨y :: u', by
        rw [evalSub_cons, arSub_same, List.singleton_append, List.cons_append, ← hu']⟩
    · rcases rest' with _ | ⟨z, rest''⟩
      · obtain ⟨p, hp'⟩ := hs
        rcases p with _ | ⟨w₁, _ | ⟨w₂, p'⟩⟩
        · simp at hp'
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp'
          exact absurd hp'.2.1.symm hyi
        · have hplen := congrArg List.length hp'; simp at hplen
      · have hzi : z = i := (hn y z ⟨[i], rest'', rfl⟩).resolve_left hyi
        subst hzi
        have hs' : [z] <:+ z :: rest'' := by
          obtain ⟨p, hp'⟩ := hs
          rcases p with _ | ⟨w₁, _ | ⟨w₂, p'⟩⟩
          · simp at hp'
          · simp at hp'
          · simp only [List.cons_append, List.cons.injEq] at hp'; exact ⟨p', hp'.2.2⟩
        have hn' : ∀ a b : Fin d, [a, b] <:+: z :: rest'' → a = z ∨ b = z :=
          fun a b hab ↦ hn a b
            (hab.trans ((List.suffix_cons y _).trans (List.suffix_cons z _)).isInfix)
        obtain ⟨u', hu'⟩ := ih (z :: rest'').length (by simp [← hlen]) (z :: rest'') rfl
          ⟨rest'', rfl⟩ hs' hn'
        exact ⟨y :: u', by rw [evalSub_cons, arSub_of_ne hyi, List.append_assoc, ← hu']; rfl⟩

/-- The `0`-th letter of `evalSubInf (arSub i) w'` is always `i`. -/
@[simp, grind =]
theorem evalSubInf_arSub_zero {d : ℕ} (i : Fin d) (w' : ℕ → Fin d) :
    evalSubInf (arSub i) w' 0 = i := by
  obtain ⟨t, ht⟩ := head_evalSub_arSub i (List.cons_ne_nil (w' 0) [])
  have hlt : 0 < (evalSub (arSub i) (List.infPrefix w' 1)).length := by
    rw [List.infPrefix_one, ht]; simp
  rw [evalSubInf_eq_getElem_of_lt (arSub_ne_nil i) w' hlt]
  simp only [List.infPrefix_one, ht, List.getElem_cons_zero]

/-- Any factor of `evalSubInf (arSub i) w'` starting with `a ≠ i` is preceded by `i`. -/
theorem cons_mem_oneSidedWordFactors_evalSubInf_arSub_iff {d : ℕ} (i : Fin d)
    (w' : ℕ → Fin d) {a : Fin d} (hai : a ≠ i) (x : List (Fin d)) :
    (a :: x) ∈ InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') ↔
      (i :: a :: x) ∈ InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') := by
  set v := evalSubInf (arSub i) w'
  refine ⟨fun hax ↦ ?_, fun hiax ↦ mem_oneSidedWordFactors_of_infix
    (List.suffix_cons i (a :: x)).isInfix hiax⟩
  obtain ⟨m, hm⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp hax
  rcases m with _ | m
  · have h0 := congrArg (·[0]?) hm
    rw [List.getElem?_eq_getElem (by simp), InfiniteWord.getElem_infSlice] at h0
    simp only [Nat.zero_add, List.getElem?_cons_zero, Option.some.injEq] at h0
    dsimp only [v] at h0; rw [evalSubInf_arSub_zero] at h0
    exact absurd h0.symm hai
  · have hbig : v m :: a :: x ∈ InfiniteWord.oneSidedWordFactors v := by
      refine InfiniteWord.mem_oneSidedWordFactors_iff.mpr ⟨m, ?_⟩
      have hlen : (v m :: a :: x).length = 1 + (a :: x).length := by
        rw [List.length_cons, Nat.add_comm]
      rw [hlen, InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, List.singleton_append, hm]
    have hpair : [v m, a] ∈ InfiniteWord.oneSidedWordFactors v :=
      mem_oneSidedWordFactors_of_infix ⟨[], x, rfl⟩ hbig
    have hvmi : v m = i :=
      (eq_or_eq_of_pair_mem_oneSidedWordFactors_evalSubInf_arSub i w' hpair).resolve_right hai
    rwa [hvmi] at hbig

/-- Any factor of `evalSubInf (arSub i) w'` ending with `a ≠ i` is followed by `i`. -/
theorem append_i_mem_of_mem_oneSidedWordFactors_evalSubInf_arSub {d : ℕ} (i : Fin d)
    (w' : ℕ → Fin d) {a : Fin d} (hai : a ≠ i) {x : List (Fin d)}
    (hxa : x ++ [a] ∈ InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w')) :
    (x ++ [a]) ++ [i] ∈ InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') := by
  set v := evalSubInf (arSub i) w'
  obtain ⟨m, hm⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp hxa
  set nxt := v (m + (x ++ [a]).length)
  have hbig : (x ++ [a]) ++ [nxt] ∈ InfiniteWord.oneSidedWordFactors v := by
    refine InfiniteWord.mem_oneSidedWordFactors_iff.mpr ⟨m, ?_⟩
    have hlen : ((x ++ [a]) ++ [nxt]).length = (x ++ [a]).length + 1 := by simp
    rw [hlen, InfiniteWord.infSlice_add, hm, InfiniteWord.infSlice_one]
  have hpair : [a, nxt] ∈ InfiniteWord.oneSidedWordFactors v :=
    mem_oneSidedWordFactors_of_infix ⟨x, [], by simp [List.append_assoc]⟩ hbig
  have hnxti : nxt = i :=
    (eq_or_eq_of_pair_mem_oneSidedWordFactors_evalSubInf_arSub i w' hpair).resolve_left hai
  rwa [hnxti] at hbig

/-- Exact factor synchronization of `arSub i`: `evalSub (arSub i) u' ++ [i]` is a factor of
`evalSubInf (arSub i) w'` if and only if `u'` is a factor of `w'`. -/
theorem evalSub_arSub_append_singleton_mem_oneSidedWordFactors_evalSubInf_iff {d : ℕ}
    (i : Fin d) (w' : ℕ → Fin d) (u' : List (Fin d)) :
    evalSub (arSub i) u' ++ [i] ∈ InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') ↔
      u' ∈ InfiniteWord.oneSidedWordFactors w' := by
  rw [mem_oneSidedWordFactors_evalSubInf_iff (arSub_ne_nil i)]
  constructor
  · rintro ⟨y, hy, hinfix⟩
    exact mem_oneSidedWordFactors_of_infix ((evalSub_arSub_append_singleton_isInfix_iff i).mp
      (hinfix.trans (List.prefix_append _ [i]).isInfix)) hy
  · intro hu'
    obtain ⟨m, hm⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp hu'
    set y := InfiniteWord.infSlice w' m (u'.length + 1)
    have hy_eq : y = u' ++ [w' (m + u'.length)] := by
      dsimp only [y]; rw [InfiniteWord.infSlice_add, hm, InfiniteWord.infSlice_one]
    have hy_mem : y ∈ InfiniteWord.oneSidedWordFactors w' :=
      InfiniteWord.mem_oneSidedWordFactors_iff.mpr ⟨m, by simp [y]⟩
    obtain ⟨t, ht⟩ := head_evalSub_arSub i (List.cons_ne_nil (w' (m + u'.length)) [])
    rw [evalSub_singleton] at ht
    refine ⟨y, hy_mem, ?_⟩
    rw [hy_eq, evalSub_append, evalSub_singleton, ht]
    have hpref : evalSub (arSub i) u' ++ [i] <+: evalSub (arSub i) u' ++ (i :: t) :=
      ⟨t, by simp [List.append_assoc]⟩
    exact hpref.isInfix

/-- Right-extension synchronization of `arSub i`: `(evalSub (arSub i) u' ++ [i]) ++ [c]` is a
factor of `evalSubInf (arSub i) w'` if and only if `u' ++ [c]` is a factor of `w'`. -/
theorem evalSub_arSub_append_right_mem_oneSidedWordFactors_evalSubInf_iff {d : ℕ}
    (i : Fin d) (w' : ℕ → Fin d) (u' : List (Fin d)) (c : Fin d) :
    (evalSub (arSub i) u' ++ [i]) ++ [c] ∈
        InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') ↔
      u' ++ [c] ∈ InfiniteWord.oneSidedWordFactors w' := by
  by_cases hci : c = i
  · subst hci
    have heq : (evalSub (arSub c) u' ++ [c]) ++ [c] =
        evalSub (arSub c) (u' ++ [c]) ++ [c] := by
      rw [evalSub_append, evalSub_singleton, arSub_same]
    rw [heq]
    exact evalSub_arSub_append_singleton_mem_oneSidedWordFactors_evalSubInf_iff c w' (u' ++ [c])
  · have heq : (evalSub (arSub i) u' ++ [i]) ++ [c] = evalSub (arSub i) (u' ++ [c]) := by
      rw [evalSub_append, evalSub_singleton, arSub_of_ne hci, List.append_assoc]; rfl
    constructor
    · intro hmem
      have hmem_i := append_i_mem_of_mem_oneSidedWordFactors_evalSubInf_arSub i w' hci hmem
      rw [heq] at hmem_i
      exact (evalSub_arSub_append_singleton_mem_oneSidedWordFactors_evalSubInf_iff i w'
        (u' ++ [c])).mp hmem_i
    · intro hu'c
      rw [heq, mem_oneSidedWordFactors_evalSubInf_iff (arSub_ne_nil i)]
      exact ⟨u' ++ [c], hu'c, List.infix_rfl⟩

/-- Left-extension synchronization of `arSub i`: `c :: (evalSub (arSub i) u' ++ [i])` is a factor
of `evalSubInf (arSub i) w'` if and only if `c :: u'` is a factor of `w'`. -/
theorem cons_evalSub_arSub_append_mem_oneSidedWordFactors_evalSubInf_iff {d : ℕ}
    (i : Fin d) (w' : ℕ → Fin d) (u' : List (Fin d)) (c : Fin d) :
    c :: (evalSub (arSub i) u' ++ [i]) ∈
        InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') ↔
      (c :: u') ∈ InfiniteWord.oneSidedWordFactors w' := by
  by_cases hci : c = i
  · subst hci
    have heq : c :: (evalSub (arSub c) u' ++ [c]) = evalSub (arSub c) (c :: u') ++ [c] := by
      rw [evalSub_cons, arSub_same, List.singleton_append, List.cons_append]
    rw [heq]
    exact evalSub_arSub_append_singleton_mem_oneSidedWordFactors_evalSubInf_iff c w' (c :: u')
  · rw [cons_mem_oneSidedWordFactors_evalSubInf_arSub_iff i w' hci]
    have heq : i :: c :: (evalSub (arSub i) u' ++ [i]) =
        evalSub (arSub i) (c :: u') ++ [i] := by
      rw [evalSub_cons, arSub_of_ne hci]; rfl
    rw [heq]
    exact evalSub_arSub_append_singleton_mem_oneSidedWordFactors_evalSubInf_iff i w' (c :: u')

/-- Synchronization of right-special factors under `evalSubInf (arSub i)`. -/
theorem isRightSpecialFactor_evalSubInf_arSub_iff {d : ℕ} (i : Fin d) (w' : ℕ → Fin d)
    (u' : List (Fin d)) :
    IsRightSpecialFactor (evalSubInf (arSub i) w') (evalSub (arSub i) u' ++ [i]) ↔
      IsRightSpecialFactor w' u' := by
  simp only [isRightSpecialFactor_iff,
    evalSub_arSub_append_singleton_mem_oneSidedWordFactors_evalSubInf_iff,
    evalSub_arSub_append_right_mem_oneSidedWordFactors_evalSubInf_iff]

/-- Synchronization of left-special factors under `evalSubInf (arSub i)`. -/
theorem isLeftSpecialFactor_evalSubInf_arSub_iff {d : ℕ} (i : Fin d) (w' : ℕ → Fin d)
    (u' : List (Fin d)) :
    IsLeftSpecialFactor (evalSubInf (arSub i) w') (evalSub (arSub i) u' ++ [i]) ↔
      IsLeftSpecialFactor w' u' := by
  simp only [isLeftSpecialFactor_iff,
    evalSub_arSub_append_singleton_mem_oneSidedWordFactors_evalSubInf_iff,
    cons_evalSub_arSub_append_mem_oneSidedWordFactors_evalSubInf_iff]

lemma length_evalSub_arSub_le {d : ℕ} (i : Fin d) (u : List (Fin d)) :
    (evalSub (arSub i) u).length ≤ 2 * u.length := by
  induction u with
  | nil => simp
  | cons a tl ih =>
    rw [evalSub_cons, List.length_append, List.length_cons, arSub_def]
    split_ifs <;> simp <;> omega

lemma suffix_i_of_rs_pair {d : ℕ} (i : Fin d) {v : ℕ → Fin d}
    (hv2 : ∀ a b : Fin d, [a, b] ∈ InfiniteWord.oneSidedWordFactors v → a = i ∨ b = i)
    {y : List (Fin d)} (hy_ne : y ≠ []) (hy_rs : IsRightSpecialFactor v y) :
    [i] <:+ y := by
  have hy_split : y.dropLast ++ [y.getLast hy_ne] = y := List.dropLast_append_getLast hy_ne
  by_contra hnot
  have hlast_ne : y.getLast hy_ne ≠ i := fun heq ↦ hnot ⟨y.dropLast, heq ▸ hy_split⟩
  obtain ⟨_, a, b, hab, ha, hb⟩ := isRightSpecialFactor_iff.mp (hy_split ▸ hy_rs)
  have hai : a = i := (hv2 _ a (mem_oneSidedWordFactors_of_infix
    ⟨y.dropLast, [], by simp [List.append_assoc]⟩ ha)).resolve_left hlast_ne
  have hbi : b = i := (hv2 _ b (mem_oneSidedWordFactors_of_infix
    ⟨y.dropLast, [], by simp [List.append_assoc]⟩ hb)).resolve_left hlast_ne
  exact hab (hai.trans hbi.symm)

lemma rs_lift_evalSubInf_arSub {d : ℕ} (i : Fin d) (w' : ℕ → Fin d)
    {y : List (Fin d)} (hy_ne : y ≠ [])
    (hy_rs : IsRightSpecialFactor (evalSubInf (arSub i) w') y) :
    ∃ z' : List (Fin d), IsRightSpecialFactor w' z' ∧ z'.length < y.length ∧
      ((y = evalSub (arSub i) z' ++ [i]) ∨ (i :: y = evalSub (arSub i) z' ++ [i])) := by
  have hv2 : ∀ x z : Fin d,
      [x, z] ∈ InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') → x = i ∨ z = i :=
    fun x z hxz ↦ eq_or_eq_of_pair_mem_oneSidedWordFactors_evalSubInf_arSub i w' hxz
  have hsuf := suffix_i_of_rs_pair i hv2 hy_ne hy_rs
  have hno_y : ∀ x z : Fin d, [x, z] <:+: y → x = i ∨ z = i := fun x z hxz ↦
    hv2 x z (mem_oneSidedWordFactors_of_infix hxz (isRightSpecialFactor_iff.mp hy_rs).1)
  rcases List.exists_cons_of_ne_nil hy_ne with ⟨a, tl, rfl⟩
  by_cases hai : a = i
  · subst hai
    obtain ⟨z', hz'⟩ := exists_eq_evalSub_arSub_append_singleton a ⟨tl, rfl⟩ hsuf hno_y
    have hlen := congrArg List.length hz'
    have hle := length_le_length_evalSub_of_ne_nil (arSub_ne_nil a) z'
    have h1 : (a :: tl).length = tl.length + 1 := rfl
    have h2 : (evalSub (arSub a) z' ++ [a]).length = (evalSub (arSub a) z').length + 1 := by simp
    rw [List.singleton_append, h1, h2] at hlen
    exact ⟨z', (isRightSpecialFactor_evalSubInf_arSub_iff a w' z').mp (hz' ▸ hy_rs),
      by simp only [List.length_cons]; omega, Or.inl hz'⟩
  · have hsuf_iy : [i] <:+ (i :: a :: tl) := hsuf.trans (List.suffix_cons i _)
    have hno_iy : ∀ x z : Fin d, [x, z] <:+: (i :: a :: tl) → x = i ∨ z = i := by
      intro x z ⟨l, r, hlr⟩
      rcases l with _ | ⟨c, l'⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hlr; exact Or.inl hlr.1
      · simp only [List.cons_append, List.cons.injEq] at hlr; exact hno_y x z ⟨l', r, hlr.2⟩
    obtain ⟨z', hz'⟩ := exists_eq_evalSub_arSub_append_singleton i ⟨a :: tl, rfl⟩ hsuf_iy hno_iy
    have hiy_rs : IsRightSpecialFactor (evalSubInf (arSub i) w') (i :: a :: tl) := by
      obtain ⟨hmem, c₁, c₂, hc_ne, hc₁, hc₂⟩ := isRightSpecialFactor_iff.mp hy_rs
      refine isRightSpecialFactor_iff.mpr
        ⟨(cons_mem_oneSidedWordFactors_evalSubInf_arSub_iff i w' hai tl).mp hmem,
          c₁, c₂, hc_ne, ?_, ?_⟩
      · have h1 : (a :: (tl ++ [c₁])) ∈
            InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') := by
          simpa only [List.cons_append] using hc₁
        exact (cons_mem_oneSidedWordFactors_evalSubInf_arSub_iff i w' hai (tl ++ [c₁])).mp h1
      · have h2 : (a :: (tl ++ [c₂])) ∈
            InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') := by
          simpa only [List.cons_append] using hc₂
        exact (cons_mem_oneSidedWordFactors_evalSubInf_arSub_iff i w' hai (tl ++ [c₂])).mp h2
    have hz'_lt : z'.length < (a :: tl).length := by
      rcases z' with _ | ⟨b, tl'⟩
      · simp at hz'
      · by_cases hbi : b = i
        · subst hbi
          obtain ⟨t, ht⟩ := head_evalSub_arSub_append_singleton b tl'
          rw [List.singleton_append, evalSub_cons, arSub_same, List.singleton_append,
            List.cons_append, ht] at hz'
          simp only [List.cons.injEq] at hz'
          exact absurd hz'.2.1 hai
        · rw [List.singleton_append, evalSub_cons, arSub_of_ne hbi] at hz'
          have hlen := congrArg List.length hz'
          have hle := length_le_length_evalSub_of_ne_nil (arSub_ne_nil i) tl'
          have h1 : (i :: a :: tl).length = tl.length + 2 := by simp
          have h2 : (([i, b] ++ evalSub (arSub i) tl') ++ [i]).length =
              (evalSub (arSub i) tl').length + 3 := by simp
          rw [h1, h2] at hlen; simp only [List.length_cons]; omega
    exact ⟨z', (isRightSpecialFactor_evalSubInf_arSub_iff i w' z').mp (hz' ▸ hiy_rs),
      hz'_lt, Or.inr hz'⟩

lemma ls_lift_evalSubInf_arSub {d : ℕ} (i : Fin d) (w' : ℕ → Fin d)
    {l : List (Fin d)} (hl_ne : l ≠ [])
    (hl_ls : IsLeftSpecialFactor (evalSubInf (arSub i) w') l) :
    ∃ z' : List (Fin d), IsLeftSpecialFactor w' z' ∧
      ((l = evalSub (arSub i) z' ++ [i]) ∨ (l ++ [i] = evalSub (arSub i) z' ++ [i])) := by
  have hv2 : ∀ x z : Fin d,
      [x, z] ∈ InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') → x = i ∨ z = i :=
    fun x z hxz ↦ eq_or_eq_of_pair_mem_oneSidedWordFactors_evalSubInf_arSub i w' hxz
  have hpref : [i] <+: l := by
    rcases List.exists_cons_of_ne_nil hl_ne with ⟨a, tl, rfl⟩
    obtain ⟨_, c₁, c₂, hc_ne, hc₁, hc₂⟩ := isLeftSpecialFactor_iff.mp hl_ls
    have hai : a = i := by
      by_cases hc₁i : c₁ = i
      · have hc₂i : c₂ ≠ i := fun h ↦ hc_ne (hc₁i.trans h.symm)
        exact (hv2 c₂ a (mem_oneSidedWordFactors_of_infix ⟨[], tl, rfl⟩ hc₂)).resolve_left hc₂i
      · exact (hv2 c₁ a (mem_oneSidedWordFactors_of_infix ⟨[], tl, rfl⟩ hc₁)).resolve_left hc₁i
    exact ⟨tl, hai ▸ rfl⟩
  have hl_split : l.dropLast ++ [l.getLast hl_ne] = l := List.dropLast_append_getLast hl_ne
  set last := l.getLast hl_ne
  have hno_l : ∀ x z : Fin d, [x, z] <:+: l → x = i ∨ z = i := fun x z hxz ↦
    hv2 x z (mem_oneSidedWordFactors_of_infix hxz (isLeftSpecialFactor_iff.mp hl_ls).1)
  by_cases hlast : last = i
  · have hsuf : [i] <:+ l := ⟨l.dropLast, hlast ▸ hl_split⟩
    obtain ⟨z', hz'⟩ := exists_eq_evalSub_arSub_append_singleton i hpref hsuf hno_l
    exact ⟨z', (isLeftSpecialFactor_evalSubInf_arSub_iff i w' z').mp (hz' ▸ hl_ls), Or.inl hz'⟩
  · have hpref_li : [i] <+: (l ++ [i]) := hpref.trans (List.prefix_append _ _)
    have hsuf_li : [i] <:+ (l ++ [i]) := ⟨l, rfl⟩
    have hno_li : ∀ x z : Fin d, [x, z] <:+: (l ++ [i]) → x = i ∨ z = i := by
      intro x z ⟨p, q, hpq⟩
      rcases q with _ | ⟨q0, q_tl⟩
      · rw [List.append_nil] at hpq
        have hrev := congrArg List.reverse hpq
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.singleton_append] at hrev
        exact Or.inr ((List.cons.injEq _ _ _ _).mp hrev).1
      · have hq_ne : q0 :: q_tl ≠ [] := List.cons_ne_nil q0 q_tl
        have hq_split := List.dropLast_append_getLast hq_ne
        have hpq' :
            (p ++ [x, z] ++ (q0 :: q_tl).dropLast) ++ [(q0 :: q_tl).getLast hq_ne] = l ++ [i] := by
          simpa [List.append_assoc, hq_split] using hpq
        have hrev := congrArg List.reverse hpq'
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.cons.injEq] at hrev
        have h2 := congrArg List.reverse hrev.2
        simp only [List.reverse_reverse] at h2
        exact hno_l x z ⟨p, (q0 :: q_tl).dropLast, by simpa [List.append_assoc] using h2⟩
    obtain ⟨z', hz'⟩ := exists_eq_evalSub_arSub_append_singleton i hpref_li hsuf_li hno_li
    have hli_ls : IsLeftSpecialFactor (evalSubInf (arSub i) w') (l ++ [i]) := by
      obtain ⟨hmem, c₁, c₂, hc_ne, hc₁, hc₂⟩ := isLeftSpecialFactor_iff.mp hl_ls
      rw [← hl_split] at hmem hc₁ hc₂ ⊢
      refine isLeftSpecialFactor_iff.mpr
        ⟨append_i_mem_of_mem_oneSidedWordFactors_evalSubInf_arSub i w' hlast hmem,
          c₁, c₂, hc_ne, ?_, ?_⟩
      · have h1 : (c₁ :: l.dropLast) ++ [last] ∈
            InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') := by
          simpa only [List.cons_append] using hc₁
        simpa only [List.cons_append] using
          append_i_mem_of_mem_oneSidedWordFactors_evalSubInf_arSub i w' hlast h1
      · have h2 : (c₂ :: l.dropLast) ++ [last] ∈
            InfiniteWord.oneSidedWordFactors (evalSubInf (arSub i) w') := by
          simpa only [List.cons_append] using hc₂
        simpa only [List.cons_append] using
          append_i_mem_of_mem_oneSidedWordFactors_evalSubInf_arSub i w' hlast h2
    exact ⟨z', (isLeftSpecialFactor_evalSubInf_arSub_iff i w' z').mp (hz' ▸ hli_ls), Or.inr hz'⟩

end Synchronization

/-! ### 3. Forward Direction: Standard and Arnoux–Rauzy Words Are Strict Episturmian -/

section ForwardDirection

private lemma eq_reverse_infPrefix_of_isRightSpecialFactor_standardWordOfDirective {d : ℕ}
    [NeZero d] (hd : 2 ≤ d) :
    ∀ (n : ℕ), ∀ (s : ℕ → (Fin d → List (Fin d))), IsArDirectiveSeq s →
      ∀ y ∈ InfiniteWord.oneSidedLanguageOfLength (standardWordOfDirective s) n,
        IsRightSpecialFactor (standardWordOfDirective s) y →
        y = (List.infPrefix (standardWordOfDirective s) n).reverse := by
  intro n
  refine Nat.strongRecOn n fun n ih s hs y hy_lang hy_rs ↦ ?_
  have hy_len : y.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hy_lang
  rcases n with _ | n
  · rw [List.length_eq_zero_iff.mp hy_len]; simp
  · have hy_ne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨i₀, hi₀⟩ := hs.1 0
    set s' : ℕ → (Fin d → List (Fin d)) := fun m ↦ s (m + 1)
    have hs' : IsArDirectiveSeq s' := hs.shift
    set w' := standardWordOfDirective s'
    have hw₀_eq : standardWordOfDirective s = evalSubInf (arSub i₀) w' := by
      rw [standardWordOfDirective_eq_evalSubInf_shift hd hs, ← hi₀]
    have hy_rs_v : IsRightSpecialFactor (evalSubInf (arSub i₀) w') y := hw₀_eq ▸ hy_rs
    obtain ⟨z', hz'_rs, hz'_lt, hz'_eq⟩ := rs_lift_evalSubInf_arSub i₀ w' hy_ne hy_rs_v
    have hz'_lang : z' ∈ InfiniteWord.oneSidedLanguageOfLength w' z'.length := by
      obtain ⟨j, hj⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp
        (isRightSpecialFactor_iff.mp hz'_rs).1
      exact InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨j, hj⟩
    have hz'_rev := ih z'.length (hy_len ▸ hz'_lt) s' hs' z' hz'_lang hz'_rs
    set k := z'.length
    have hpref_big : List.infPrefix (standardWordOfDirective s)
        (evalSub (arSub i₀) (List.infPrefix w' k) ++ [i₀]).length =
        evalSub (arSub i₀) (List.infPrefix w' k) ++ [i₀] := by
      rw [hw₀_eq]
      exact infPrefix_evalSubInf_arSub_append_singleton i₀ (by rw [List.length_infPrefix])
    rcases hz'_eq with hy_eq | hiy_eq
    · have hrev_y : y.reverse = evalSub (arSub i₀) (List.infPrefix w' k) ++ [i₀] := by
        rw [hy_eq, hz'_rev, List.reverse_append, List.reverse_singleton, List.singleton_append,
          reverse_evalSub_arSub, List.reverse_reverse, ← evalSub_arSub_append_singleton]
      have hlen_rev : (evalSub (arSub i₀) (List.infPrefix w' k) ++ [i₀]).length = n + 1 := by
        rw [← hrev_y, List.length_reverse, hy_len]
      rw [hlen_rev] at hpref_big
      have hrev := congrArg List.reverse hrev_y
      rwa [List.reverse_reverse, ← hpref_big] at hrev
    · have hrev_iy : y.reverse ++ [i₀] = evalSub (arSub i₀) (List.infPrefix w' k) ++ [i₀] := by
        have hrev := congrArg List.reverse hiy_eq
        rwa [List.reverse_cons, hz'_rev, List.reverse_append, List.reverse_singleton,
          List.singleton_append, reverse_evalSub_arSub, List.reverse_reverse,
          ← evalSub_arSub_append_singleton] at hrev
      have htake := congrArg (List.take (n + 1)) hpref_big
      have hn_le : n + 1 ≤ (evalSub (arSub i₀) (List.infPrefix w' k) ++ [i₀]).length := by
        rw [← hrev_iy, List.length_append, List.length_reverse, hy_len]; omega
      rw [List.infPrefix_take, Nat.min_eq_left hn_le, ← hrev_iy] at htake
      have hlen_yrev : y.reverse.length = n + 1 := by rw [List.length_reverse, hy_len]
      rw [← hlen_yrev, List.take_left' rfl] at htake
      have hrev := congrArg List.reverse htake
      rw [List.reverse_reverse, hlen_yrev] at hrev
      exact hrev.symm

lemma isStrictEpisturmianWord_standardWordOfDirective {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {s : ℕ → (Fin d → List (Fin d))} (hs : IsArDirectiveSeq s) :
    IsStrictEpisturmianWord (standardWordOfDirective s) := by
  set w₀ := standardWordOfDirective s
  refine isStrictEpisturmianWord_iff.mpr
    ⟨fun u hu ↦ reverse_mem_oneSidedWordFactors_standardWordOfDirective hd hs hu, fun n ↦ ?_⟩
  set r_n := (List.infPrefix w₀ n).reverse
  have hr_mem : r_n ∈ InfiniteWord.oneSidedWordFactors w₀ :=
    reverse_mem_oneSidedWordFactors_standardWordOfDirective hd hs
      (infPrefix_mem_oneSidedWordFactors w₀ n)
  have hr_lang : r_n ∈ InfiniteWord.oneSidedLanguageOfLength w₀ n := by
    obtain ⟨i, hi⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp hr_mem
    have hlen : r_n.length = n := by simp [r_n]
    exact InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨i, hlen ▸ hi⟩
  have hr_ext : ∀ a : Fin d, r_n ++ [a] ∈ InfiniteWord.oneSidedWordFactors w₀ :=
    fun a ↦ reverse_infPrefix_append_mem_standardWordOfDirective hd hs n a
  have hr_rs : IsRightSpecialFactor w₀ r_n := by
    let a₀ : Fin d := ⟨0, by omega⟩; let a₁ : Fin d := ⟨1, by omega⟩
    exact isRightSpecialFactor_iff.mpr ⟨hr_mem, a₀, a₁, by simp [a₀, a₁], hr_ext a₀, hr_ext a₁⟩
  refine ⟨⟨r_n, ⟨hr_lang, hr_rs⟩, fun y ⟨hy_lang, hy_rs⟩ ↦
    eq_reverse_infPrefix_of_isRightSpecialFactor_standardWordOfDirective hd n s hs y hy_lang hy_rs⟩,
    fun y hy_lang hy_rs a ↦ ?_⟩
  exact (eq_reverse_infPrefix_of_isRightSpecialFactor_standardWordOfDirective hd n s hs y
    hy_lang hy_rs) ▸ hr_ext a

lemma oneSidedLanguageOfLength_eq_of_factors_eq {α : Type*} {w₁ w₂ : ℕ → α}
    (hfac : InfiniteWord.oneSidedWordFactors w₁ = InfiniteWord.oneSidedWordFactors w₂) (n : ℕ) :
    InfiniteWord.oneSidedLanguageOfLength w₁ n = InfiniteWord.oneSidedLanguageOfLength w₂ n := by
  ext u
  have hiff : ∀ w : ℕ → α, u ∈ InfiniteWord.oneSidedLanguageOfLength w n ↔
      u ∈ InfiniteWord.oneSidedWordFactors w ∧ u.length = n := fun w ↦ by
    rw [InfiniteWord.mem_oneSidedLanguageOfLength_iff, InfiniteWord.mem_oneSidedWordFactors_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i, by rw [← hi, InfiniteWord.length_infSlice, hi]⟩,
        by rw [← hi, InfiniteWord.length_infSlice]⟩,
      fun ⟨⟨i, hi⟩, hlen⟩ ↦ ⟨i, hlen ▸ hi⟩⟩
  rw [hiff, hiff, hfac]

private lemma isStrictEpisturmianWord_of_factors_eq {d : ℕ} {w₁ w₂ : ℕ → Fin d}
    (hfac : InfiniteWord.oneSidedWordFactors w₁ = InfiniteWord.oneSidedWordFactors w₂)
    (hw₂ : IsStrictEpisturmianWord w₂) : IsStrictEpisturmianWord w₁ := by
  have hlang := oneSidedLanguageOfLength_eq_of_factors_eq hfac
  have hrs : ∀ u : List (Fin d), IsRightSpecialFactor w₁ u ↔ IsRightSpecialFactor w₂ u := by
    intro u; simp only [isRightSpecialFactor_iff, hfac]
  rw [isStrictEpisturmianWord_iff] at hw₂ ⊢
  simp_rw [hfac, hlang, hrs]
  exact hw₂

/-- Every standard episturmian word over `Fin d` (`2 ≤ d`) is a strict episturmian word. -/
theorem IsStandardEpisturmianWord.isStrictEpisturmianWord {d : ℕ} (hd : 2 ≤ d)
    {w₀ : ℕ → Fin d} (hw₀ : IsStandardEpisturmianWord w₀) :
    IsStrictEpisturmianWord w₀ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s, hs, ht⟩ := isStandardEpisturmianWord_iff.mp hw₀
  rw [eq_standardWordOfDirective_of_tendstoFiniteWords hd hs (ht ⟨0, by omega⟩)]
  exact isStrictEpisturmianWord_standardWordOfDirective hd hs

/-- Every Arnoux–Rauzy episturmian word over `Fin d` (`2 ≤ d`) is a strict episturmian word. -/
theorem IsEpisturmianArWord.isStrictEpisturmianWord {d : ℕ} (hd : 2 ≤ d)
    {w : ℕ → Fin d} (hw : IsEpisturmianArWord w) :
    IsStrictEpisturmianWord w := by
  obtain ⟨w₀, hw₀, hfac⟩ := isEpisturmianArWord_iff.mp hw
  exact isStrictEpisturmianWord_of_factors_eq hfac (hw₀.isStrictEpisturmianWord hd)

/-- Every Arnoux–Rauzy word over `Fin 3` is a strict episturmian word. -/
theorem IsArnouxRauzyWord.isStrictEpisturmianWord {w : ℕ → Fin 3}
    (hw : IsArnouxRauzyWord w) : IsStrictEpisturmianWord w := by
  obtain ⟨w₀, hw₀, hfac⟩ := isArnouxRauzyWord_iff.mp hw
  exact (isEpisturmianArWord_iff.mpr ⟨w₀, isStandardArnouxRauzyWord_iff.mp hw₀, hfac⟩)
    |>.isStrictEpisturmianWord (by decide)

end ForwardDirection

end Papers.arxiv_2102_02497
end
