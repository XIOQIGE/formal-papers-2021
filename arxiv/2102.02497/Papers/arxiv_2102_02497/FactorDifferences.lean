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

public import Papers.arxiv_2102_02497.Accessibility
public import Papers.arxiv_2102_02497.Substitutions

/-!
# Abelianized Factor Differences and Unbalanced Arnoux–Rauzy Words

This module formalizes the construction of an Arnoux–Rauzy word (and, more generally, a standard
episturmian word on `d ≥ 3` letters) whose abelianized factor differences exhaust all of `ℤ^3`
(respectively `ℤ^d`), together with the extended-natural word imbalance `imb(w) ∈ ℕ∞` and its
divergence on this word, from Mélodie Andrieu, *"A Rauzy fractal unbounded in all directions of the
plane"* (`arXiv:2102.02497v2`, `Arxiv_Rauzy_fractalv2.tex`,
under standard Lean axioms, Sections 3–5).

## Main declarations

- **Imbalance-graph path lifting (`lemma_motiv`)**:
  - `lemma_motiv_general`, `lemma_motiv`: every integer vector `x`
    reachable from `0` via a finite sequence of transitions `tauMap (seq l).1 (seq l).2` with
    offsets in `allowedOffsets` (`{-2, -1, 0, 1, 2}`) is realized as `abelianize u - abelianize v`
    for finite factors `u, v` of `evalSubList ((List.ofFn ...).reverse ++ s₁) [0]`.
- **Finite substitution families and arbitrary prefixes (`lemma_families`, `lemma_prefix`)**:
  - `lemma_families_of_three_le`, `lemma_families`: for `3 ≤ d` (and
    `d = 3`), every `x : Fin d → ℤ` is realized as `abelianize u - abelianize v` inside
    `evalSubList s [0]` for some finite Arnoux–Rauzy substitution sequence `s`.
  - `lemma_prefix_of_three_le`, `lemma_prefix`: given any finite prefix
    sequence `p` in `arSet d` (`3 ≤ d`) and `x : Fin d → ℤ`, there exists `s` in `arSet d` such
    that `x` is realized as `abelianize u - abelianize v` inside `evalSubList (p ++ s) [0]`.
- **Unbalanced standard episturmian and Arnoux–Rauzy words (`prop:w_star`)**:
  - `exists_arDirectiveSeq_all_diff`: existence of an Arnoux–Rauzy directive sequence
    on `Fin d` (`3 ≤ d`) whose finite prefixes realize every vector in `Fin d → ℤ`.
  - `unbalancedEpisturmianWord`, `unbalancedArWord`
    (`unbalancedArWord_def`): explicit standard episturmian (`3 ≤ d`) and Arnoux–Rauzy (`d = 3`)
    infinite words whose finite factors realize every vector in `Fin d → ℤ` as a difference of
    abelianizations.
  - `isStandardEpisturmianWord_unbalancedEpisturmianWord`,
    `isEpisturmianArWord_unbalancedEpisturmianWord`,
    `exists_factors_abelianize_sub_eq_unbalancedEpisturmianWord`,
    `exists_episturmianAr_all_diff`: `d ≥ 3` episturmian witnesses.
  - `isStandardArnouxRauzyWord_unbalancedArWord`,
    `isArnouxRauzyWord_unbalancedArWord`,
    `exists_factors_abelianize_sub_eq_unbalancedArWord`,
    `prop_exists_arnouxRauzy_all_diff`: ternary Arnoux–Rauzy witnesses.
- **Word imbalance in `ℕ∞` and infinite-imbalance corollaries (`cor:imbalance`)**:
  - `imbalance`: extended-natural supremum of `|abelianize u a - abelianize v a|` over
    equal-length factors `u, v ∈ oneSidedLanguageOfLength w n` and letters `a : α`, with
    `imbalance_def`, `le_imbalance_of_mem_oneSidedLanguageOfLength`,
    `le_imbalance_of_mem_oneSidedWordFactors`, `imbalance_le_iff`, `imbalance_eq_top_iff`,
    `imbalance_lt_top_iff`, `imbalance_const`, and `imbalance_mod_two`.
  - `imbalance_eq_top_of_forall_diff_diag`,
    `imbalance_unbalancedEpisturmianWord_eq_top`,
    `cor_imbalance_eq_top`,
    `exists_arnouxRauzyWord_imbalance_eq_top`,
    `exists_episturmianAr_imbalance_eq_top`: infinite imbalance of
    `unbalancedArWord` and `unbalancedEpisturmianWord`.

## Source correspondence

Anchored to `Arxiv_Rauzy_fractalv2.tex`:
- Section 3 (``, lines 322–326): `imbalance`.
- Section 4 (``, lines 344–385):
  - `lemma:families` (Lemma 1): `lemma_families`,
    `lemma_families_of_three_le`.
  - `lemma:prefix` (Lemma 2): `lemma_prefix`, `lemma_prefix_of_three_le`.
  - `prop:w_star` (Proposition 1): `unbalancedArWord`,
    `exists_factors_abelianize_sub_eq_unbalancedArWord`,
    `prop_exists_arnouxRauzy_all_diff`,
    `unbalancedEpisturmianWord`, `exists_episturmianAr_all_diff`.
  - `cor:imbalance` (Corollary 1): `imbalance_eq_top_of_forall_diff_diag`,
    `cor_imbalance_eq_top`, `exists_arnouxRauzyWord_imbalance_eq_top`,
    `imbalance_unbalancedEpisturmianWord_eq_top`.
- Section 5 (``, lines 430–467):
  - `lemma:motiv` (Lemma 3): `lemma_motiv`, `lemma_motiv_general`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_02497

/-! ### 1. Lifting Imbalance-Graph Paths to Factor Differences -/

section Motiv

private lemma tauMap_zero_add {d : ℕ} (i : Fin d) (x y : Fin d → ℤ) :
    tauMap i 0 (x + y) = tauMap i 0 x + tauMap i 0 y := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.add_apply, tauMap_same, Finset.sum_add_distrib, add_zero]
  · simp only [Pi.add_apply, tauMap_of_ne hj]

private lemma tauMap_zero_sub {d : ℕ} (i : Fin d) (x y : Fin d → ℤ) :
    tauMap i 0 (x - y) = tauMap i 0 x - tauMap i 0 y := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.sub_apply, tauMap_same, Finset.sum_sub_distrib, add_zero]
  · simp only [Pi.sub_apply, tauMap_of_ne hj]

private lemma tauMap_eq_tauMap_zero_add_zsmul {d : ℕ} (i : Fin d) (δ : ℤ) (x : Fin d → ℤ) :
    tauMap i δ x = tauMap i 0 x + δ • Pi.single i 1 := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.add_apply, Pi.smul_apply, tauMap_same, Pi.single_eq_same, smul_eq_mul,
      mul_one, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, tauMap_of_ne hj, Pi.single_eq_of_ne hj,
      smul_zero, add_zero]

private lemma abelianize_arSub_singleton {d : ℕ} (i a : Fin d) :
    abelianize (arSub i a) = tauMap i 0 (Pi.single a 1) := by
  ext j
  have hsum : (∑ k : Fin d, (Pi.single a (1 : ℤ) : Fin d → ℤ) k) = 1 := by
    rw [← abelianize_singleton, sum_abelianize_eq_length, List.length_singleton, Nat.cast_one]
  by_cases hai : a = i
  · subst hai
    rw [arSub_same, abelianize_singleton]
    by_cases hja : j = a
    · subst hja
      simp only [Pi.single_eq_same, tauMap_same, hsum, add_zero]
    · simp only [Pi.single_eq_of_ne hja, tauMap_of_ne hja]
  · rw [arSub_of_ne hai, abelianize_cons, abelianize_singleton]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hai),
        tauMap_same, hsum, add_zero]
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hji, zero_add, tauMap_of_ne hji]

private lemma abelianize_evalSub_arSub {d : ℕ} (i : Fin d) (u : List (Fin d)) :
    abelianize (evalSub (arSub i) u) = tauMap i 0 (abelianize u) := by
  induction u with
  | nil =>
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [evalSub_nil, abelianize_nil, Pi.zero_apply, tauMap_same,
        Finset.sum_const_zero, add_zero]
    · simp only [evalSub_nil, abelianize_nil, Pi.zero_apply, tauMap_of_ne hj]
  | cons a tl ih =>
    rw [evalSub_cons, abelianize_append, abelianize_cons, tauMap_zero_add,
      abelianize_arSub_singleton, ih]

private def HasPaddedInfix {α : Type*} (u W : List α) (m : ℕ) : Prop :=
  m ≤ u.length ∧ ∃ p q : List α, m ≤ q.length ∧ p ++ u ++ q = W

private lemma HasPaddedInfix.isInfix {α : Type*} {u W : List α} {m : ℕ}
    (h : HasPaddedInfix u W m) : u <:+: W := by
  rcases h with ⟨_, p, q, _, hpq⟩
  exact ⟨p, q, hpq⟩

private lemma HasPaddedInfix.keep {d : ℕ} (i : Fin d) {u W : List (Fin d)} {m : ℕ}
    (h : HasPaddedInfix u W (m + 1)) :
    HasPaddedInfix (evalSub (arSub i) u) (evalSub (arSub i) W) m := by
  rcases h with ⟨hu_len, p, q, hq_len, rfl⟩
  have hu' : u.length ≤ (evalSub (arSub i) u).length :=
    length_le_length_evalSub_of_ne_nil (arSub_ne_nil i) u
  have hq' : q.length ≤ (evalSub (arSub i) q).length :=
    length_le_length_evalSub_of_ne_nil (arSub_ne_nil i) q
  refine ⟨by omega, evalSub (arSub i) p, evalSub (arSub i) q, by omega, ?_⟩
  simp only [evalSub_append]

private lemma HasPaddedInfix.append_letter {d : ℕ} (i : Fin d) {u W : List (Fin d)} {m : ℕ}
    (h : HasPaddedInfix u W (m + 1)) :
    HasPaddedInfix (evalSub (arSub i) u ++ [i]) (evalSub (arSub i) W) m ∧
      abelianize (evalSub (arSub i) u ++ [i]) =
        abelianize (evalSub (arSub i) u) + Pi.single i 1 := by
  rcases h with ⟨hu_len, p, q, hq_len, rfl⟩
  have hq_ne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨q_tl, hq_eq⟩ := head_evalSub_arSub i hq_ne
  have hu' : u.length ≤ (evalSub (arSub i) u).length :=
    length_le_length_evalSub_of_ne_nil (arSub_ne_nil i) u
  have hq' : q.length ≤ (i :: q_tl).length := by
    rw [← hq_eq]
    exact length_le_length_evalSub_of_ne_nil (arSub_ne_nil i) q
  refine ⟨⟨by simp only [List.length_append, List.length_singleton]; omega,
    evalSub (arSub i) p, q_tl, by simp only [List.length_cons] at hq'; omega, ?_⟩,
    by rw [abelianize_append, abelianize_singleton]⟩
  simp only [evalSub_append, hq_eq, List.append_assoc, List.singleton_append]

private lemma HasPaddedInfix.drop_head {d : ℕ} (i : Fin d) {u W : List (Fin d)} {m : ℕ}
    (h : HasPaddedInfix u W (m + 1)) :
    ∃ u' : List (Fin d),
      HasPaddedInfix u' (evalSub (arSub i) W) m ∧
      abelianize u' = abelianize (evalSub (arSub i) u) - Pi.single i 1 := by
  rcases h with ⟨hu_len, p, q, hq_len, rfl⟩
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨u_tl, hu_eq⟩ := head_evalSub_arSub i hu_ne
  have hu' : u.length ≤ (i :: u_tl).length := by
    rw [← hu_eq]
    exact length_le_length_evalSub_of_ne_nil (arSub_ne_nil i) u
  have hq' : q.length ≤ (evalSub (arSub i) q).length :=
    length_le_length_evalSub_of_ne_nil (arSub_ne_nil i) q
  refine ⟨u_tl, ⟨by simp only [List.length_cons] at hu'; omega,
    evalSub (arSub i) p ++ [i], evalSub (arSub i) q, by omega, ?_⟩, ?_⟩
  · simp only [evalSub_append, hu_eq, List.append_assoc, List.singleton_append]
  · rw [hu_eq, abelianize_cons, add_sub_cancel_left]

private lemma paddedInfix_step {d : ℕ} (i : Fin d) {δ : ℤ} (hδ : δ ∈ allowedOffsets)
    {u v W : List (Fin d)} {m : ℕ}
    (hu : HasPaddedInfix u W (m + 1)) (hv : HasPaddedInfix v W (m + 1)) :
    ∃ u' v' : List (Fin d),
      HasPaddedInfix u' (evalSub (arSub i) W) m ∧
      HasPaddedInfix v' (evalSub (arSub i) W) m ∧
      abelianize u' - abelianize v' = tauMap i δ (abelianize u - abelianize v) := by
  have hbase : abelianize (evalSub (arSub i) u) - abelianize (evalSub (arSub i) v) =
      tauMap i 0 (abelianize u - abelianize v) := by
    rw [abelianize_evalSub_arSub, abelianize_evalSub_arSub, tauMap_zero_sub]
  rcases mem_allowedOffsets.mp hδ with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨u', hu', hab_u'⟩ := hu.drop_head i
    obtain ⟨hv', hab_v'⟩ := hv.append_letter i
    refine ⟨u', _, hu', hv', ?_⟩
    rw [hab_u', hab_v', tauMap_eq_tauMap_zero_add_zsmul, ← hbase]
    ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · obtain ⟨hv', hab_v'⟩ := hv.append_letter i
    refine ⟨_, _, hu.keep i, hv', ?_⟩
    rw [hab_v', tauMap_eq_tauMap_zero_add_zsmul, ← hbase]
    ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · exact ⟨_, _, hu.keep i, hv.keep i, hbase⟩
  · obtain ⟨hu', hab_u'⟩ := hu.append_letter i
    refine ⟨_, _, hu', hv.keep i, ?_⟩
    rw [hab_u', tauMap_eq_tauMap_zero_add_zsmul, ← hbase]
    ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · obtain ⟨hu', hab_u'⟩ := hu.append_letter i
    obtain ⟨v', hv', hab_v'⟩ := hv.drop_head i
    refine ⟨_, v', hu', hv', ?_⟩
    rw [hab_u', hab_v', tauMap_eq_tauMap_zero_add_zsmul, ← hbase]
    ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma paddedInfix_foldl {d : ℕ} :
    ∀ (steps : List (Fin d × ℤ)), (∀ p ∈ steps, p.2 ∈ allowedOffsets) →
      ∀ (W u v : List (Fin d)),
        HasPaddedInfix u W steps.length →
        HasPaddedInfix v W steps.length →
        ∃ u' v' : List (Fin d),
          HasPaddedInfix u' (evalSubList (steps.map (fun p ↦ arSub p.1)).reverse W) 0 ∧
          HasPaddedInfix v' (evalSubList (steps.map (fun p ↦ arSub p.1)).reverse W) 0 ∧
          abelianize u' - abelianize v' =
            steps.foldl (fun z p ↦ tauMap p.1 p.2 z) (abelianize u - abelianize v)
  | [], _, _, u, v, hu, hv => ⟨u, v, hu, hv, rfl⟩
  | p :: tl, hsteps, W, u, v, hu, hv => by
    have hp : p.2 ∈ allowedOffsets := hsteps p List.mem_cons_self
    have htl : ∀ q ∈ tl, q.2 ∈ allowedOffsets :=
      fun q hq ↦ hsteps q (List.mem_cons_of_mem p hq)
    simp only [List.length_cons] at hu hv
    obtain ⟨u₁, v₁, hu₁, hv₁, hab₁⟩ := paddedInfix_step p.1 hp hu hv
    obtain ⟨u', v', hu', hv', hab'⟩ :=
      paddedInfix_foldl tl htl (evalSub (arSub p.1) W) u₁ v₁ hu₁ hv₁
    have heval : evalSubList ((p :: tl).map (fun q ↦ arSub q.1)).reverse W =
        evalSubList (tl.map (fun q ↦ arSub q.1)).reverse (evalSub (arSub p.1) W) := by
      rw [List.map_cons, List.reverse_cons, evalSubList_append, evalSubList_cons, evalSubList_nil]
    rw [heval]
    refine ⟨u', v', hu', hv', ?_⟩
    rw [List.foldl_cons, ← hab₁, hab']

private lemma foldl_ofFn {α β : Type*} (f : α → β → α) :
    ∀ {n : ℕ} (seq : Fin n → β) (x : α),
      (List.ofFn seq).foldl f x = Fin.foldl n (fun z l ↦ f z (seq l)) x
  | 0, seq, x => by simp
  | n + 1, seq, x => by
    rw [List.ofFn_succ, List.foldl_cons, Fin.foldl_succ]
    exact foldl_ofFn f (fun i ↦ seq i.succ) (f x (seq 0))

private lemma replicate_append_singleton {α : Type*} (k : ℕ) (a : α) :
    List.replicate k a ++ [a] = List.replicate (k + 1) a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, ih, ← List.replicate_succ]

private lemma evalSubList_replicate_arSub_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d) (k : ℕ) :
    evalSubList (List.replicate k (arSub ⟨1, by omega⟩)) [0] =
      List.replicate k (⟨1, by omega⟩ : Fin d) ++ [0] := by
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : (0 : Fin d) ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, i₁] at hv
    omega
  have hfix : ∀ m : ℕ, evalSub (arSub i₁) (List.replicate m i₁) = List.replicate m i₁ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, evalSub_cons, arSub_same, ih, List.singleton_append]
  induction k with
  | zero => rfl
  | succ k ih =>
    change evalSubList (arSub i₁ :: List.replicate k (arSub i₁)) [0] =
      List.replicate (k + 1) i₁ ++ [0]
    rw [evalSubList_cons, ih, evalSub_append, hfix k, evalSub_singleton, arSub_of_ne hne,
      show ([i₁, 0] : List (Fin d)) = [i₁] ++ [0] from rfl, ← List.append_assoc,
      replicate_append_singleton]

/-- For `2 ≤ d`, any vector `x : Fin d → ℤ` obtained from `0` by applying a finite sequence of
elementary transitions `tauMap (seq l).1 (seq l).2` with offsets in `allowedOffsets` is realized as
`abelianize u - abelianize v` for two finite factors `u, v` of
`evalSubList ((List.ofFn fun l ↦ arSub (seq l).1).reverse ++ s₁) [0]`, for some finite sequence
`s₁` in `arSet d`. -/
theorem lemma_motiv_general {d : ℕ} [NeZero d] (hd : 2 ≤ d) (x : Fin d → ℤ) (n : ℕ)
    (seq : Fin n → Fin d × ℤ) (hseq : ∀ l : Fin n, (seq l).2 ∈ allowedOffsets)
    (hx : x = Fin.foldl n (fun z l ↦ tauMap (seq l).1 (seq l).2 z) 0) :
    ∃ s₁ : List (Fin d → List (Fin d)), (∀ σ ∈ s₁, σ ∈ arSet d) ∧
      ∃ u v : List (Fin d),
        u <:+: evalSubList ((List.ofFn fun l : Fin n ↦ arSub (seq l).1).reverse ++ s₁) [0] ∧
        v <:+: evalSubList ((List.ofFn fun l : Fin n ↦ arSub (seq l).1).reverse ++ s₁) [0] ∧
        abelianize u - abelianize v = x := by
  let i₁ : Fin d := ⟨1, by omega⟩
  let s₁ : List (Fin d → List (Fin d)) := List.replicate (2 * n) (arSub i₁)
  have hs₁ : ∀ σ ∈ s₁, σ ∈ arSet d := by
    intro σ hσ
    rw [List.mem_replicate] at hσ
    exact ⟨i₁, hσ.2.symm⟩
  let W₀ : List (Fin d) := evalSubList s₁ [0]
  have hW₀_len : W₀.length = 2 * n + 1 := by
    change (evalSubList (List.replicate (2 * n) (arSub ⟨1, by omega⟩)) [0]).length = 2 * n + 1
    rw [evalSubList_replicate_arSub_zero hd (2 * n), List.length_append, List.length_replicate,
      List.length_singleton]
  let u₀ : List (Fin d) := W₀.take n
  let steps : List (Fin d × ℤ) := List.ofFn seq
  have hsteps_len : steps.length = n := List.length_ofFn
  have hsteps_off : ∀ p ∈ steps, p.2 ∈ allowedOffsets := by
    intro p hp
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hp
    exact hseq l
  have hpad₀ : HasPaddedInfix u₀ W₀ steps.length := by
    rw [hsteps_len]
    refine ⟨by rw [List.length_take_of_le (by omega)], [], W₀.drop n,
      by rw [List.length_drop]; omega, ?_⟩
    simp only [List.nil_append, u₀, List.take_append_drop]
  obtain ⟨u, v, hu, hv, hab⟩ := paddedInfix_foldl steps hsteps_off W₀ u₀ u₀ hpad₀ hpad₀
  have hmap : steps.map (fun p ↦ arSub p.1) = List.ofFn (fun l : Fin n ↦ arSub (seq l).1) := by
    simp only [steps, List.map_ofFn, Function.comp_def]
  rw [hmap, ← evalSubList_append] at hu hv
  rw [sub_self, foldl_ofFn, ← hx] at hab
  exact ⟨s₁, hs₁, u, v, hu.isInfix, hv.isInfix, hab⟩

/-- Any integer triplet `x : Fin 3 → ℤ` obtained from `0` by applying a finite sequence of
elementary transitions `tauMap (seq l).1 (seq l).2` with offsets in `allowedOffsets` is realized as
`abelianize u - abelianize v` for two finite factors `u, v` of
`evalSubList ((List.ofFn fun l ↦ arSub (seq l).1).reverse ++ s₁) [0]`, for some finite sequence
`s₁` of Arnoux–Rauzy substitutions in `arSet 3`. -/
theorem lemma_motiv (x : Fin 3 → ℤ) (n : ℕ) (seq : Fin n → Fin 3 × ℤ)
    (hseq : ∀ l : Fin n, (seq l).2 ∈ allowedOffsets)
    (hx : x = Fin.foldl n (fun z l ↦ tauMap (seq l).1 (seq l).2 z) 0) :
    ∃ s₁ : List (Fin 3 → List (Fin 3)), (∀ σ ∈ s₁, σ ∈ arSet 3) ∧
      ∃ u v : List (Fin 3),
        u <:+: evalSubList ((List.ofFn fun l : Fin n ↦ arSub (seq l).1).reverse ++ s₁) [0] ∧
        v <:+: evalSubList ((List.ofFn fun l : Fin n ↦ arSub (seq l).1).reverse ++ s₁) [0] ∧
        abelianize u - abelianize v = x :=
  lemma_motiv_general (by decide) x n seq hseq hx

end Motiv

/-! ### 2. Finite Substitution Families and Arbitrary Prefixes -/

section FamiliesAndPrefix

/-- For `3 ≤ d` and every vector `x : Fin d → ℤ`, there exist a finite sequence `s` in `arSet d`
and finite factors `u, v` of `evalSubList s [⟨0, by omega⟩]` satisfying
`abelianize u - abelianize v = x`. -/
theorem lemma_families_of_three_le {d : ℕ} (hd : 3 ≤ d) (x : Fin d → ℤ) :
    ∃ s : List (Fin d → List (Fin d)), (∀ σ ∈ s, σ ∈ arSet d) ∧
      ∃ u v : List (Fin d),
        u <:+: evalSubList s [⟨0, by omega⟩] ∧
        v <:+: evalSubList s [⟨0, by omega⟩] ∧
        abelianize u - abelianize v = x := by
  have hne : NeZero d := ⟨by omega⟩
  obtain ⟨n, seq, hseq, hfold⟩ :=
    isAccessibleFrom_iff_fin.mp (isAccessibleFrom_zero_of_three_le hd x)
  obtain ⟨s₁, hs₁, u, v, hu, hv, hab⟩ :=
    lemma_motiv_general (by omega) x n seq hseq hfold.symm
  have h0 : (0 : Fin d) = ⟨0, by omega⟩ := by ext; simp only [Fin.val_zero]
  rw [h0] at hu hv
  refine ⟨(List.ofFn fun l : Fin n ↦ arSub (seq l).1).reverse ++ s₁, ?_, u, v, hu, hv, hab⟩
  intro σ hσ
  rcases List.mem_append.mp hσ with hrev | hs₁_mem
  · rw [List.mem_reverse, List.mem_ofFn] at hrev
    obtain ⟨l, rfl⟩ := hrev
    exact ⟨(seq l).1, rfl⟩
  · exact hs₁ σ hs₁_mem

/-- For every integer triplet `x : Fin 3 → ℤ`, there exist a finite sequence `s` of Arnoux–Rauzy
substitutions in `arSet 3` and finite factors `u, v` of `evalSubList s [0]` satisfying
`abelianize u - abelianize v = x`. -/
theorem lemma_families (x : Fin 3 → ℤ) :
    ∃ s : List (Fin 3 → List (Fin 3)), (∀ σ ∈ s, σ ∈ arSet 3) ∧
      ∃ u v : List (Fin 3),
        u <:+: evalSubList s [0] ∧
        v <:+: evalSubList s [0] ∧
        abelianize u - abelianize v = x :=
  lemma_families_of_three_le (by decide) x

/-- For `3 ≤ d`, any finite prefix sequence `p` in `arSet d`, and any vector `x : Fin d → ℤ`,
there exist a finite sequence `s` in `arSet d` and finite factors `u, v` of
`evalSubList (p ++ s) [⟨0, by omega⟩]` satisfying `abelianize u - abelianize v = x`. -/
theorem lemma_prefix_of_three_le {d : ℕ} (hd : 3 ≤ d)
    (p : List (Fin d → List (Fin d))) (hp : ∀ σ ∈ p, σ ∈ arSet d) (x : Fin d → ℤ) :
    ∃ s : List (Fin d → List (Fin d)), (∀ σ ∈ s, σ ∈ arSet d) ∧
      ∃ u v : List (Fin d),
        u <:+: evalSubList (p ++ s) [⟨0, by omega⟩] ∧
        v <:+: evalSubList (p ++ s) [⟨0, by omega⟩] ∧
        abelianize u - abelianize v = x := by
  obtain ⟨M_inv, _, hL⟩ := exists_mul_eq_one_of_forall_mem_arSet hp
  obtain ⟨s, hs, u₀, v₀, hu₀, hv₀, hab₀⟩ := lemma_families_of_three_le hd (Matrix.vecMul x M_inv)
  refine ⟨s, hs, evalSubList p u₀, evalSubList p v₀, ?_, ?_, ?_⟩
  · rw [evalSubList_append]
    exact IsInfix.evalSubList hu₀ p
  · rw [evalSubList_append]
    exact IsInfix.evalSubList hv₀ p
  · rw [abelianize_evalSubList, abelianize_evalSubList, ← Matrix.sub_vecMul, hab₀,
      Matrix.vecMul_vecMul, hL, Matrix.vecMul_one]

/-- For any finite sequence `p` of Arnoux–Rauzy substitutions in `arSet 3` and any integer triplet
`x : Fin 3 → ℤ`, there exist a finite sequence `s` in `arSet 3` and finite factors `u, v` of
`evalSubList (p ++ s) [0]` satisfying `abelianize u - abelianize v = x`. -/
theorem lemma_prefix (p : List (Fin 3 → List (Fin 3))) (hp : ∀ σ ∈ p, σ ∈ arSet 3)
    (x : Fin 3 → ℤ) :
    ∃ s : List (Fin 3 → List (Fin 3)), (∀ σ ∈ s, σ ∈ arSet 3) ∧
      ∃ u v : List (Fin 3),
        u <:+: evalSubList (p ++ s) [0] ∧
        v <:+: evalSubList (p ++ s) [0] ∧
        abelianize u - abelianize v = x :=
  lemma_prefix_of_three_le (by decide) p hp x

end FamiliesAndPrefix

/-! ### 3. Unbalanced Standard Episturmian and Arnoux–Rauzy Words -/

section UnbalancedWord

private def cycleArBlock (d : ℕ) : List (Fin d → List (Fin d)) :=
  (List.finRange d).map arSub

private lemma length_cycleArBlock (d : ℕ) : (cycleArBlock d).length = d := by
  simp only [cycleArBlock, List.length_map, List.length_finRange]

private lemma mem_arSet_of_mem_cycleArBlock {d : ℕ} {σ : Fin d → List (Fin d)}
    (hσ : σ ∈ cycleArBlock d) : σ ∈ arSet d := by
  rw [cycleArBlock, List.mem_map] at hσ
  obtain ⟨i, _, rfl⟩ := hσ
  exact ⟨i, rfl⟩

private lemma getElem_cycleArBlock {d : ℕ} (i : Fin d) :
    (cycleArBlock d)[i.val]'(by rw [length_cycleArBlock]; exact i.isLt) = arSub i := by
  simp only [cycleArBlock, List.getElem_map, List.getElem_finRange]
  congr 1

private noncomputable def enumIntVec (d : ℕ) : ℕ → (Fin d → ℤ) :=
  Classical.choose (exists_surjective_nat (Fin d → ℤ))

private lemma surjective_enumIntVec (d : ℕ) : Function.Surjective (enumIntVec d) :=
  Classical.choose_spec (exists_surjective_nat (Fin d → ℤ))

private structure PrefixStep (d : ℕ) (hd : 3 ≤ d) (k : ℕ) where
  val : List (Fin d → List (Fin d))
  mem_arSet : ∀ σ ∈ val, σ ∈ arSet d
  realizes : ∃ u v : List (Fin d),
    u <:+: evalSubList val [⟨0, by omega⟩] ∧
    v <:+: evalSubList val [⟨0, by omega⟩] ∧
    abelianize u - abelianize v = enumIntVec d k

private noncomputable def unbalancedPrefixAux (d : ℕ) (hd : 3 ≤ d) :
    ∀ k : ℕ, PrefixStep d hd k
  | 0 =>
    let hex := lemma_families_of_three_le hd (enumIntVec d 0)
    ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2⟩
  | k + 1 =>
    let pk := unbalancedPrefixAux d hd k
    let qk := pk.val ++ cycleArBlock d
    have hqk : ∀ σ ∈ qk, σ ∈ arSet d := by
      intro σ hσ
      rcases List.mem_append.mp hσ with h₁ | h₂
      · exact pk.mem_arSet σ h₁
      · exact mem_arSet_of_mem_cycleArBlock h₂
    let hex := lemma_prefix_of_three_le hd qk hqk (enumIntVec d (k + 1))
    ⟨qk ++ Classical.choose hex, by
      intro σ hσ
      rcases List.mem_append.mp hσ with h₁ | h₂
      · exact hqk σ h₁
      · exact (Classical.choose_spec hex).1 σ h₂,
      (Classical.choose_spec hex).2⟩

private noncomputable def unbalancedPrefix (d : ℕ) (hd : 3 ≤ d) (k : ℕ) :
    List (Fin d → List (Fin d)) :=
  (unbalancedPrefixAux d hd k).val

private lemma unbalancedPrefix_mem_arSet {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    ∀ σ ∈ unbalancedPrefix d hd k, σ ∈ arSet d :=
  (unbalancedPrefixAux d hd k).mem_arSet

private lemma unbalancedPrefix_succ_exists {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    ∃ s : List (Fin d → List (Fin d)),
      unbalancedPrefix d hd (k + 1) = unbalancedPrefix d hd k ++ cycleArBlock d ++ s :=
  ⟨_, rfl⟩

private lemma unbalancedPrefix_isPrefix_succ {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    unbalancedPrefix d hd k <+: unbalancedPrefix d hd (k + 1) := by
  obtain ⟨s, hs⟩ := unbalancedPrefix_succ_exists hd k
  rw [hs, List.append_assoc]
  exact List.prefix_append _ _

private lemma unbalancedPrefix_isPrefix_of_le {d : ℕ} (hd : 3 ≤ d) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) :
    unbalancedPrefix d hd k₁ <+: unbalancedPrefix d hd k₂ := by
  induction k₂, hle using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k₂ _ ih => exact ih.trans (unbalancedPrefix_isPrefix_succ hd k₂)

private lemma length_unbalancedPrefix_add_le_succ {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    (unbalancedPrefix d hd k).length + d ≤ (unbalancedPrefix d hd (k + 1)).length := by
  obtain ⟨s, hs⟩ := unbalancedPrefix_succ_exists hd k
  rw [hs, List.length_append, List.length_append, length_cycleArBlock]
  omega

private lemma mul_le_length_unbalancedPrefix {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    k * d ≤ (unbalancedPrefix d hd k).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := length_unbalancedPrefix_add_le_succ hd k
    rw [Nat.succ_mul]
    omega

private lemma lt_length_unbalancedPrefix_succ {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    n < (unbalancedPrefix d hd (n + 1)).length := by
  have hle := mul_le_length_unbalancedPrefix hd (n + 1)
  have hmul : n < (n + 1) * d := by
    have h3 : (n + 1) * 3 ≤ (n + 1) * d := Nat.mul_le_mul_left (n + 1) hd
    omega
  omega

private lemma unbalancedPrefix_realizes_enumIntVec {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    ∃ u v : List (Fin d),
      u <:+: evalSubList (unbalancedPrefix d hd k) [⟨0, by omega⟩] ∧
      v <:+: evalSubList (unbalancedPrefix d hd k) [⟨0, by omega⟩] ∧
      abelianize u - abelianize v = enumIntVec d k :=
  (unbalancedPrefixAux d hd k).realizes

private noncomputable def unbalancedDirective (d : ℕ) (hd : 3 ≤ d) (n : ℕ) :
    Fin d → List (Fin d) :=
  (unbalancedPrefix d hd (n + 1))[n]'(lt_length_unbalancedPrefix_succ hd n)

private lemma isPrefix_getElem_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂)
    {j : ℕ} (hj : j < l₁.length) :
    l₁[j] = l₂[j]'(Nat.lt_of_lt_of_le hj h.length_le) := by
  rcases h with ⟨t, rfl⟩
  exact (List.getElem_append_left hj).symm

private lemma infPrefix_unbalancedDirective {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    List.infPrefix (unbalancedDirective d hd) (unbalancedPrefix d hd k).length =
      unbalancedPrefix d hd k := by
  refine List.ext_getElem (by simp) fun j _ hj₂ ↦ ?_
  rw [List.getElem_infPrefix]
  change (unbalancedPrefix d hd (j + 1))[j]'(lt_length_unbalancedPrefix_succ hd j) =
    (unbalancedPrefix d hd k)[j]
  rcases le_total (j + 1) k with hle | hle
  · exact isPrefix_getElem_eq (unbalancedPrefix_isPrefix_of_le hd hle)
      (lt_length_unbalancedPrefix_succ hd j)
  · exact (isPrefix_getElem_eq (unbalancedPrefix_isPrefix_of_le hd hle) hj₂).symm

private lemma isArDirectiveSeq_unbalancedDirective {d : ℕ} (hd : 3 ≤ d) :
    IsArDirectiveSeq (unbalancedDirective d hd) := by
  refine ⟨fun n ↦ unbalancedPrefix_mem_arSet hd (n + 1) _ (List.getElem_mem _), fun i ↦ ?_⟩
  let idx : ℕ → ℕ := fun k ↦ (unbalancedPrefix d hd k).length + i.val
  have hstrict : StrictMono idx := by
    intro k₁ k₂ hlt
    have hk : k₁ + 1 ≤ k₂ := hlt
    have h1 := length_unbalancedPrefix_add_le_succ hd k₁
    have h2 := (unbalancedPrefix_isPrefix_of_le hd hk).length_le
    have hi : i.val < d := i.isLt
    dsimp only [idx]
    omega
  refine Set.infinite_of_injective_forall_mem hstrict.injective fun k ↦ ?_
  have hlt : idx k < (unbalancedPrefix d hd (k + 1)).length := by
    have h1 := length_unbalancedPrefix_add_le_succ hd k
    have hi : i.val < d := i.isLt
    dsimp only [idx]
    omega
  have hget : unbalancedDirective d hd (idx k) = (unbalancedPrefix d hd (k + 1))[idx k]'hlt := by
    have hpref := infPrefix_unbalancedDirective hd (k + 1)
    have hlen : idx k < (List.infPrefix (unbalancedDirective d hd)
        (unbalancedPrefix d hd (k + 1)).length).length := by simpa using hlt
    have helem := congrArg (fun l ↦ l[idx k]?) hpref
    rw [List.getElem?_eq_getElem hlen, List.getElem_infPrefix,
      List.getElem?_eq_getElem hlt] at helem
    exact Option.some.inj helem
  obtain ⟨s, hs⟩ := unbalancedPrefix_succ_exists hd k
  rw [Set.mem_ofPred_eq, hget]
  have hlt_blk : i.val < (cycleArBlock d).length := by
    rw [length_cycleArBlock]; exact i.isLt
  simp only [hs, List.append_assoc, idx]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem_append_left hlt_blk]
  exact getElem_cycleArBlock i

/-- For `3 ≤ d`, there exists an Arnoux–Rauzy directive sequence `s : ℕ → (Fin d → List (Fin d))`
such that every vector `x : Fin d → ℤ` is realized as `abelianize u - abelianize v` for infixes
`u, v` of `evalSubList (List.infPrefix s m) [⟨0, by omega⟩]` at some prefix length `m : ℕ`. -/
theorem exists_arDirectiveSeq_all_diff {d : ℕ} (hd : 3 ≤ d) :
    ∃ s : ℕ → (Fin d → List (Fin d)), IsArDirectiveSeq s ∧
      ∀ x : Fin d → ℤ, ∃ m : ℕ, ∃ u v : List (Fin d),
        u <:+: evalSubList (List.infPrefix s m) [⟨0, by omega⟩] ∧
        v <:+: evalSubList (List.infPrefix s m) [⟨0, by omega⟩] ∧
        abelianize u - abelianize v = x := by
  refine ⟨unbalancedDirective d hd, isArDirectiveSeq_unbalancedDirective hd, fun x ↦ ?_⟩
  obtain ⟨k, rfl⟩ := surjective_enumIntVec d x
  obtain ⟨u, v, hu, hv, hab⟩ := unbalancedPrefix_realizes_enumIntVec hd k
  rw [← infPrefix_unbalancedDirective hd k] at hu hv
  exact ⟨(unbalancedPrefix d hd k).length, u, v, hu, hv, hab⟩

/-- Standard episturmian word on `Fin d` (`3 ≤ d`) constructed so that the differences of
abelianizations of its finite factors realize every integer vector in `Fin d → ℤ`. -/
noncomputable def unbalancedEpisturmianWord (d : ℕ) (hd : 3 ≤ d) : ℕ → Fin d :=
  @standardWordOfDirective d ⟨by omega⟩ (Classical.choose (exists_arDirectiveSeq_all_diff hd))

/-- Standard Arnoux–Rauzy word `w_∞ : ℕ → Fin 3` constructed so that the differences of
abelianizations of its finite factors realize every integer triplet in `Fin 3 → ℤ`. -/
noncomputable def unbalancedArWord : ℕ → Fin 3 :=
  unbalancedEpisturmianWord 3 (by decide)

/-- Definitional unfolding of `unbalancedArWord` as the `d = 3` specialization of
`unbalancedEpisturmianWord`. -/
theorem unbalancedArWord_def :
    unbalancedArWord = unbalancedEpisturmianWord 3 (by decide) :=
  rfl

/-- For `3 ≤ d`, `unbalancedEpisturmianWord d hd` is a standard episturmian word. -/
theorem isStandardEpisturmianWord_unbalancedEpisturmianWord (d : ℕ) (hd : 3 ≤ d) :
    IsStandardEpisturmianWord (unbalancedEpisturmianWord d hd) :=
  @isStandardEpisturmianWord_standardWordOfDirective d ⟨by omega⟩ (by omega)
    (Classical.choose (exists_arDirectiveSeq_all_diff hd))
    (Classical.choose_spec (exists_arDirectiveSeq_all_diff hd)).1

/-- For `3 ≤ d`, `unbalancedEpisturmianWord d hd` is an episturmian Arnoux–Rauzy word. -/
theorem isEpisturmianArWord_unbalancedEpisturmianWord (d : ℕ) (hd : 3 ≤ d) :
    IsEpisturmianArWord (unbalancedEpisturmianWord d hd) :=
  (isStandardEpisturmianWord_unbalancedEpisturmianWord d hd).isEpisturmianArWord

/-- Every integer vector `x : Fin d → ℤ` (`3 ≤ d`) is realized as `abelianize u - abelianize v`
for finite factors `u, v` of `unbalancedEpisturmianWord d hd`. -/
theorem exists_factors_abelianize_sub_eq_unbalancedEpisturmianWord (d : ℕ) (hd : 3 ≤ d)
    (x : Fin d → ℤ) :
    ∃ u ∈ InfiniteWord.oneSidedWordFactors (unbalancedEpisturmianWord d hd),
      ∃ v ∈ InfiniteWord.oneSidedWordFactors (unbalancedEpisturmianWord d hd),
        abelianize u - abelianize v = x := by
  have hspec := Classical.choose_spec (exists_arDirectiveSeq_all_diff hd)
  obtain ⟨m, u, v, hu, hv, hab⟩ := hspec.2 x
  have hfac : evalSubList (List.infPrefix (Classical.choose (exists_arDirectiveSeq_all_diff hd)) m)
        [⟨0, by omega⟩] ∈
      InfiniteWord.oneSidedWordFactors (unbalancedEpisturmianWord d hd) :=
    @evalSubList_singleton_mem_oneSidedWordFactors_standardWordOfDirective d ⟨by omega⟩ (by omega)
      (Classical.choose (exists_arDirectiveSeq_all_diff hd)) hspec.1 m ⟨0, by omega⟩
  exact ⟨u, mem_oneSidedWordFactors_of_infix hu hfac,
    v, mem_oneSidedWordFactors_of_infix hv hfac, hab⟩

/-- For `3 ≤ d`, there exists an episturmian Arnoux–Rauzy word `w : ℕ → Fin d` whose finite factors
realize every vector in `Fin d → ℤ` as a difference of abelianizations. -/
theorem exists_episturmianAr_all_diff {d : ℕ} (hd : 3 ≤ d) :
    ∃ w : ℕ → Fin d, IsEpisturmianArWord w ∧
      ∀ x : Fin d → ℤ,
        ∃ u ∈ InfiniteWord.oneSidedWordFactors w,
          ∃ v ∈ InfiniteWord.oneSidedWordFactors w,
            abelianize u - abelianize v = x :=
  ⟨unbalancedEpisturmianWord d hd, isEpisturmianArWord_unbalancedEpisturmianWord d hd,
    exists_factors_abelianize_sub_eq_unbalancedEpisturmianWord d hd⟩

/-- `unbalancedArWord` is a standard Arnoux–Rauzy word. -/
theorem isStandardArnouxRauzyWord_unbalancedArWord :
    IsStandardArnouxRauzyWord unbalancedArWord :=
  isStandardEpisturmianWord_unbalancedEpisturmianWord 3 (by decide)

/-- `unbalancedArWord` is an Arnoux–Rauzy word. -/
theorem isArnouxRauzyWord_unbalancedArWord :
    IsArnouxRauzyWord unbalancedArWord :=
  isStandardArnouxRauzyWord_unbalancedArWord.isArnouxRauzyWord

/-- Every integer triplet `x : Fin 3 → ℤ` is realized as `abelianize u - abelianize v` for finite
factors `u, v` of `unbalancedArWord`. -/
theorem exists_factors_abelianize_sub_eq_unbalancedArWord (x : Fin 3 → ℤ) :
    ∃ u ∈ InfiniteWord.oneSidedWordFactors unbalancedArWord,
      ∃ v ∈ InfiniteWord.oneSidedWordFactors unbalancedArWord,
        abelianize u - abelianize v = x :=
  exists_factors_abelianize_sub_eq_unbalancedEpisturmianWord 3 (by decide) x

/-- There exists an Arnoux–Rauzy word `w : ℕ → Fin 3` such that every integer triplet
`x : Fin 3 → ℤ` is realized as `abelianize u - abelianize v` for finite factors `u, v` of `w`. -/
theorem prop_exists_arnouxRauzy_all_diff :
    ∃ w : ℕ → Fin 3, IsArnouxRauzyWord w ∧
      ∀ x : Fin 3 → ℤ,
        ∃ u ∈ InfiniteWord.oneSidedWordFactors w,
          ∃ v ∈ InfiniteWord.oneSidedWordFactors w,
            abelianize u - abelianize v = x :=
  ⟨unbalancedArWord, isArnouxRauzyWord_unbalancedArWord,
    exists_factors_abelianize_sub_eq_unbalancedArWord⟩

end UnbalancedWord

/-! ### 4. Word Imbalance and Infinite-Imbalance Corollaries -/

section Imbalance

/-- The imbalance `imb(w) ∈ ℕ∞` of a right-infinite word `w : ℕ → α`, defined as the supremum over
all lengths `n : ℕ`, equal-length factors `u, v ∈ oneSidedLanguageOfLength w n`, and letters
`a : α` of `|abelianize u a - abelianize v a|`. -/
noncomputable def imbalance {α : Type*} [DecidableEq α] (w : ℕ → α) : ℕ∞ :=
  ⨆ (n : ℕ) (u ∈ InfiniteWord.oneSidedLanguageOfLength w n)
    (v ∈ InfiniteWord.oneSidedLanguageOfLength w n) (a : α),
    (Int.natAbs (abelianize u a - abelianize v a) : ℕ∞)

/-- Definitional unfolding of `imbalance`. -/
theorem imbalance_def {α : Type*} [DecidableEq α] (w : ℕ → α) :
    imbalance w =
      ⨆ (n : ℕ) (u ∈ InfiniteWord.oneSidedLanguageOfLength w n)
        (v ∈ InfiniteWord.oneSidedLanguageOfLength w n) (a : α),
        (Int.natAbs (abelianize u a - abelianize v a) : ℕ∞) :=
  rfl

/-- Any two factors `u, v` of `w` of the same length `n` have coordinatewise abelianization
difference bounded by `imbalance w` at every letter `a : α`. -/
theorem le_imbalance_of_mem_oneSidedLanguageOfLength {α : Type*} [DecidableEq α]
    {w : ℕ → α} {n : ℕ} {u v : List α}
    (hu : u ∈ InfiniteWord.oneSidedLanguageOfLength w n)
    (hv : v ∈ InfiniteWord.oneSidedLanguageOfLength w n) (a : α) :
    (Int.natAbs (abelianize u a - abelianize v a) : ℕ∞) ≤ imbalance w := by
  rw [imbalance_def]
  exact le_iSup_of_le n (le_iSup₂_of_le u hu (le_iSup₂_of_le v hv (le_iSup_of_le a le_rfl)))

/-- Any two factors `u, v ∈ oneSidedWordFactors w` with `u.length = v.length` satisfy
`((abelianize u a - abelianize v a).natAbs : ℕ∞) ≤ imbalance w`. -/
theorem le_imbalance_of_mem_oneSidedWordFactors {α : Type*} [DecidableEq α]
    {w : ℕ → α} {u v : List α}
    (hu : u ∈ InfiniteWord.oneSidedWordFactors w)
    (hv : v ∈ InfiniteWord.oneSidedWordFactors w) (hlen : u.length = v.length) (a : α) :
    (Int.natAbs (abelianize u a - abelianize v a) : ℕ∞) ≤ imbalance w := by
  obtain ⟨i, hi⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp hu
  obtain ⟨j, hj⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp hv
  exact le_imbalance_of_mem_oneSidedLanguageOfLength
    (InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨i, hi⟩)
    (InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨j, hlen ▸ hj⟩) a

/-- Upper-bound characterization of `imbalance w ≤ B` in `ℕ∞`. -/
theorem imbalance_le_iff {α : Type*} [DecidableEq α] {w : ℕ → α} {B : ℕ∞} :
    imbalance w ≤ B ↔
      ∀ (n : ℕ), ∀ u ∈ InfiniteWord.oneSidedLanguageOfLength w n,
        ∀ v ∈ InfiniteWord.oneSidedLanguageOfLength w n, ∀ a : α,
          (Int.natAbs (abelianize u a - abelianize v a) : ℕ∞) ≤ B := by
  simp only [imbalance_def, iSup_le_iff]

/-- `imbalance w = ⊤` if and only if for every `B : ℕ`, there exist a length `n`, factors
`u, v ∈ oneSidedLanguageOfLength w n`, and a letter `a : α` with
`B ≤ (abelianize u a - abelianize v a).natAbs`. -/
theorem imbalance_eq_top_iff {α : Type*} [DecidableEq α] {w : ℕ → α} :
    imbalance w = ⊤ ↔
      ∀ B : ℕ, ∃ (n : ℕ), ∃ u ∈ InfiniteWord.oneSidedLanguageOfLength w n,
        ∃ v ∈ InfiniteWord.oneSidedLanguageOfLength w n, ∃ a : α,
          B ≤ (abelianize u a - abelianize v a).natAbs := by
  constructor
  · intro htop B
    by_contra! hlt
    have hle : imbalance w ≤ (B : ℕ∞) := by
      rw [imbalance_le_iff]
      intro n u hu v hv a
      have h := hlt n u hu v hv a
      exact Nat.cast_le.mpr (by omega)
    rw [htop, top_le_iff] at hle
    exact ENat.natCast_ne_top B hle
  · intro h
    by_contra hne
    obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hne
    obtain ⟨n, u, hu, v, hv, a, hle⟩ := h (M + 1)
    have hbound := le_imbalance_of_mem_oneSidedLanguageOfLength hu hv a
    rw [← hM] at hbound
    have hnat : (abelianize u a - abelianize v a).natAbs ≤ M := Nat.cast_le.mp hbound
    omega

/-- `imbalance w < ⊤` if and only if there exists a uniform natural bound `B : ℕ` on
`(abelianize u a - abelianize v a).natAbs` over all equal-length factors `u, v` of `w` and all
letters `a : α`. -/
theorem imbalance_lt_top_iff {α : Type*} [DecidableEq α] {w : ℕ → α} :
    imbalance w < ⊤ ↔
      ∃ B : ℕ, ∀ (n : ℕ), ∀ u ∈ InfiniteWord.oneSidedLanguageOfLength w n,
        ∀ v ∈ InfiniteWord.oneSidedLanguageOfLength w n, ∀ a : α,
          (abelianize u a - abelianize v a).natAbs ≤ B := by
  constructor
  · intro hlt
    obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    refine ⟨B, fun n u hu v hv a ↦ ?_⟩
    have hle := le_imbalance_of_mem_oneSidedLanguageOfLength hu hv a
    rw [← hB] at hle
    exact Nat.cast_le.mp hle
  · rintro ⟨B, hB⟩
    have hle : imbalance w ≤ (B : ℕ∞) :=
      imbalance_le_iff.mpr fun n u hu v hv a ↦ Nat.cast_le.mpr (hB n u hu v hv a)
    exact lt_of_le_of_lt hle (ENat.natCast_lt_top B)

/-- Every constant right-infinite word `fun _ ↦ a` has imbalance `0`. -/
@[simp]
theorem imbalance_const {α : Type*} [DecidableEq α] (a : α) :
    imbalance (fun _ : ℕ ↦ a) = 0 := by
  rw [← nonpos_iff_eq_zero, imbalance_le_iff]
  intro n u hu v hv b
  obtain ⟨i, rfl⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp hu
  obtain ⟨j, rfl⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp hv
  have heq : InfiniteWord.infSlice (fun _ : ℕ ↦ a) i n =
      InfiniteWord.infSlice (fun _ : ℕ ↦ a) j n := by
    rw [InfiniteWord.infSlice_def, InfiniteWord.infSlice_def]
  rw [heq, sub_self, Int.natAbs_zero, Nat.cast_zero]

private def altWordFin2 (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt k (by decide)⟩

private lemma count_infSlice_mod_two_bounds (i n : ℕ) (a : Fin 2) :
    n / 2 ≤ (InfiniteWord.infSlice altWordFin2 i n).count a ∧
      (InfiniteWord.infSlice altWordFin2 i n).count a ≤ (n + 1) / 2 := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp only [InfiniteWord.infSlice_zero, List.count_nil, Nat.zero_div, le_refl, and_self]
    · rw [InfiniteWord.infSlice_one]
      have hle := @List.count_le_length _ _ a [altWordFin2 i]
      simp only [List.length_singleton] at hle
      omega
    · have hsplit : m + 2 = 2 + m := by omega
      rw [hsplit, InfiniteWord.infSlice_add, List.count_append]
      have hpair : (InfiniteWord.infSlice altWordFin2 i 2).count a = 1 := by
        have hslice : InfiniteWord.infSlice altWordFin2 i 2 =
            [altWordFin2 i, altWordFin2 (i + 1)] := by
          simpa only [InfiniteWord.infSlice_one, List.singleton_append] using
            InfiniteWord.infSlice_add altWordFin2 i 1 1
        rw [hslice]
        rcases Nat.mod_two_eq_zero_or_one i with hi | hi
        · have h0 : altWordFin2 i = 0 := by ext; simp only [altWordFin2, Fin.val_zero, hi]
          have h1 : altWordFin2 (i + 1) = 1 := by
            ext; simp only [altWordFin2, Fin.val_one]; omega
          rw [h0, h1]
          fin_cases a <;> decide
        · have h0 : altWordFin2 i = 1 := by ext; simp only [altWordFin2, Fin.val_one, hi]
          have h1 : altWordFin2 (i + 1) = 0 := by
            ext; simp only [altWordFin2, Fin.val_zero]; omega
          rw [h0, h1]
          fin_cases a <;> decide
      obtain ⟨hlo, hhi⟩ := ih m (by omega) (i + 2)
      rw [hpair]
      omega

/-- Benchmark on a non-constant balanced word: the alternating binary word
`n ↦ ⟨n % 2, ...⟩` over `Fin 2` has imbalance `1`. -/
theorem imbalance_mod_two :
    imbalance (fun n : ℕ ↦ (⟨n % 2, Nat.mod_lt n (by decide)⟩ : Fin 2)) = 1 := by
  change imbalance altWordFin2 = 1
  refine le_antisymm ?_ ?_
  · rw [imbalance_le_iff]
    intro n u hu v hv a
    obtain ⟨i, rfl⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp hu
    obtain ⟨j, rfl⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp hv
    obtain ⟨hlo_i, hhi_i⟩ := count_infSlice_mod_two_bounds i n a
    obtain ⟨hlo_j, hhi_j⟩ := count_infSlice_mod_two_bounds j n a
    have habs : (abelianize (InfiniteWord.infSlice altWordFin2 i n) a -
        abelianize (InfiniteWord.infSlice altWordFin2 j n) a).natAbs ≤ 1 := by
      simp only [abelianize_apply]
      omega
    exact_mod_cast habs
  · have hu : [0] ∈ InfiniteWord.oneSidedLanguageOfLength altWordFin2 1 :=
      InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr
        ⟨0, by rw [InfiniteWord.infSlice_one]; rfl⟩
    have hv : [1] ∈ InfiniteWord.oneSidedLanguageOfLength altWordFin2 1 :=
      InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr
        ⟨1, by rw [InfiniteWord.infSlice_one]; rfl⟩
    have hle := le_imbalance_of_mem_oneSidedLanguageOfLength hu hv (0 : Fin 2)
    have h1 : (1 : ℕ∞) ≤
        (Int.natAbs (abelianize [0] (0 : Fin 2) - abelianize [1] (0 : Fin 2)) : ℕ∞) := by
      rw [abelianize_apply, abelianize_apply]
      exact le_rfl
    exact h1.trans hle

/-- If `2 ≤ d` and `w : ℕ → Fin d` realizes `(n : ℤ) • (Pi.single 0 1 - Pi.single 1 1)` as a
difference `abelianize u - abelianize v` of finite factors for every `n : ℕ`, then
`imbalance w = ⊤`. -/
theorem imbalance_eq_top_of_forall_diff_diag {d : ℕ} (hd : 2 ≤ d) (w : ℕ → Fin d)
    (hw : ∀ n : ℕ, ∃ u ∈ InfiniteWord.oneSidedWordFactors w,
      ∃ v ∈ InfiniteWord.oneSidedWordFactors w,
        abelianize u - abelianize v =
          (n : ℤ) • (Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, by omega⟩ 1)) :
    imbalance w = ⊤ := by
  rw [imbalance_eq_top_iff]
  intro B
  obtain ⟨u, hu, v, hv, hab⟩ := hw B
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    simp only [i₀, i₁] at hval
    omega
  have hab' : abelianize u - abelianize v = (B : ℤ) • (Pi.single i₀ 1 - Pi.single i₁ 1) := hab
  have hsum_i₀ : ∑ j : Fin d, (Pi.single i₀ (1 : ℤ) : Fin d → ℤ) j = 1 := by
    rw [← abelianize_singleton, sum_abelianize_eq_length, List.length_singleton, Nat.cast_one]
  have hsum_i₁ : ∑ j : Fin d, (Pi.single i₁ (1 : ℤ) : Fin d → ℤ) j = 1 := by
    rw [← abelianize_singleton, sum_abelianize_eq_length, List.length_singleton, Nat.cast_one]
  have hsum_zero : ∑ j : Fin d, (abelianize u - abelianize v) j = 0 := by
    rw [hab']
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hsum_i₀, hsum_i₁, sub_self, mul_zero]
  have hlen_int : (u.length : ℤ) - (v.length : ℤ) = 0 := by
    rw [← sum_abelianize_eq_length u, ← sum_abelianize_eq_length v, ← Finset.sum_sub_distrib]
    exact hsum_zero
  have hlen : u.length = v.length := by omega
  obtain ⟨iu, hiu⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp hu
  obtain ⟨iv, hiv⟩ := InfiniteWord.mem_oneSidedWordFactors_iff.mp hv
  have hu_lang : u ∈ InfiniteWord.oneSidedLanguageOfLength w u.length :=
    InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨iu, hiu⟩
  have hv_lang : v ∈ InfiniteWord.oneSidedLanguageOfLength w u.length :=
    InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨iv, hlen ▸ hiv⟩
  have hcoord : abelianize u i₀ - abelianize v i₀ = (B : ℤ) := by
    have happ := congrFun hab' i₀
    simpa only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      sub_zero, smul_eq_mul, mul_one] using happ
  refine ⟨u.length, u, hu_lang, v, hv_lang, i₀, ?_⟩
  rw [hcoord, Int.natAbs_natCast]

/-- For `3 ≤ d`, the unbalanced standard episturmian word `unbalancedEpisturmianWord d hd` has
infinite imbalance. -/
theorem imbalance_unbalancedEpisturmianWord_eq_top (d : ℕ) (hd : 3 ≤ d) :
    imbalance (unbalancedEpisturmianWord d hd) = ⊤ :=
  imbalance_eq_top_of_forall_diff_diag (by omega) (unbalancedEpisturmianWord d hd)
    fun n ↦ exists_factors_abelianize_sub_eq_unbalancedEpisturmianWord d hd
      ((n : ℤ) • (Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, by omega⟩ 1))

/-- The standard Arnoux–Rauzy word `unbalancedArWord` has infinite imbalance. -/
theorem cor_imbalance_eq_top :
    imbalance unbalancedArWord = ⊤ :=
  imbalance_unbalancedEpisturmianWord_eq_top 3 (by decide)

/-- There exists an Arnoux–Rauzy word `w : ℕ → Fin 3` with infinite imbalance (`imbalance w = ⊤`).
-/
theorem exists_arnouxRauzyWord_imbalance_eq_top :
    ∃ w : ℕ → Fin 3, IsArnouxRauzyWord w ∧ imbalance w = ⊤ :=
  ⟨unbalancedArWord, isArnouxRauzyWord_unbalancedArWord, cor_imbalance_eq_top⟩

/-- For `3 ≤ d`, there exists an episturmian Arnoux–Rauzy word `w : ℕ → Fin d` with infinite
imbalance (`imbalance w = ⊤`). -/
theorem exists_episturmianAr_imbalance_eq_top {d : ℕ} (hd : 3 ≤ d) :
    ∃ w : ℕ → Fin d, IsEpisturmianArWord w ∧ imbalance w = ⊤ :=
  ⟨unbalancedEpisturmianWord d hd, isEpisturmianArWord_unbalancedEpisturmianWord d hd,
    imbalance_unbalancedEpisturmianWord_eq_top d hd⟩

end Imbalance

end Papers.arxiv_2102_02497
end
