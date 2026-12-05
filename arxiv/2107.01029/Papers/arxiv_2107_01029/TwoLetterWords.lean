module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ennis, William Holland, Omer
   Mujawar, Aadit Narayanan, Frank Neubrander, Marie Neubrander, Christina Simino, "Words in
   Random Binary Sequences I", arXiv:2107.01029 (v1), https://arxiv.org/abs/2107.01029. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2107_01029.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Two-Letter Words in Random Binary Sequences

This module formalizes Section 2 of Ennis, Holland, Mujawar, Narayanan, Neubrander, Neubrander, and
Simino, *Words in Random Binary Sequences I* (`arXiv:2107.01029v1`), under standard Lean axioms.

## Main declarations

- `firstAppearanceCount_HT_one`, `firstAppearanceCount_HT_two`, `firstAppearanceCount_HT_succ`,
  `firstAppearanceCount_HT_add_two`, `firstAppearanceCount_HH_one`, `firstAppearanceCount_HH_two`,
  `firstAppearanceCount_HH_add_two`, `firstAppearanceCount_HH_eq_fib`, and bit-complement duals
  for `wordTH` and `wordTT` (Theorem 2.1): combinatorial recurrences for $a_{HT}(n)$ and
  $a_{HH}(n)$.
- `firstAppearanceCount_HT_eq`, `partialGenFun_HT`, `hasSum_genFun_HT`, `genFun_HT`,
  `expectedFlips_HT`, `varianceFlips_HT`, `stdDevFlips_HT`, `probAtLeast_HT`,
  `probAtLeast_HT_eq`, `probAtLeast_HT_seven` (Corollary 2.2): closed-form counts $a_{HT}(n) = n-1$,
  generating function $f_{HT}(x) = x^2 / (1 - x)^2$, mean $\mu_{HT} = 4$, variance
  $\mathrm{Var}_{HT} = 4$, standard deviation $\sigma_{HT} = 2$, and tail probability
  $p_{HT}(\ge N) = N / 2^{N-1}$.
- `firstAppearanceCount_HH_round`, `partialGenFun_HH`, `hasSum_genFun_HH`, `genFun_HH`,
  `expectedFlips_HH`, `varianceFlips_HH`, `stdDevFlips_HH`, `probAtLeast_HH`,
  `probAtLeast_HH_twelve`, `abs_probAtLeast_HH_twelve_sub` (Corollary 2.3): Fibonacci rounding
  formula for $a_{HH}(n)$, generating function $f_{HH}(x) = -x^2 / (x^2 + x - 1)$, mean
  $\mu_{HH} = 6$, variance $\mathrm{Var}_{HH} = 22$, standard deviation $\sigma_{HH} = \sqrt{22}$,
  and tail probability $p_{HH}(\ge N) = a_{HH}(N + 2) / 2^{N - 1}$.

## Source correspondence

- Theorem 2.1 (``, ``): `PaperFinalEdits.tex`, lines 178–208.
- Corollary 2.2: `PaperFinalEdits.tex`, lines 211–227.
- Corollary 2.3 (``): `PaperFinalEdits.tex`, lines 232–275.

## Formalization Notes

None.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2107_01029

private theorem finset_card_filter_add_neg {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hpa : p a <;> simp [Finset.filter_insert, ha, hpa] <;> omega

/-! ### Initial counts and combinatorial recurrence for `HT` (Theorem 2.1) -/

/-- For `n = 1`, `HT` cannot appear in 1 coin flip, so $a_{HT}(1) = 0$. -/
theorem firstAppearanceCount_HT_one : firstAppearanceCount wordHT 1 = 0 :=
  firstAppearanceCount_eq_zero_of_lt (by simp)

/-- For `n = 2`, `HT` first appears at flip 2 in the unique sequence `HT`, so $a_{HT}(2) = 1$. -/
theorem firstAppearanceCount_HT_two : firstAppearanceCount wordHT 2 = 1 := by
  simpa using firstAppearanceCount_length wordHT_ne_nil

private theorem firstAppearsAt_HT_replicate_true_append_false :
    ∀ k : ℕ, FirstAppearsAt wordHT (List.replicate (k + 1) true ++ [false])
  | 0 => by
    have hself := firstAppearsAt_self wordHT
    rw [wordHT_def] at hself ⊢
    exact hself
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append]
    refine (firstAppearsAt_cons_of_not_isPrefix wordHT_ne_nil ?_).mpr
      (firstAppearsAt_HT_replicate_true_append_false k)
    rw [wordHT_def]
    intro hpre
    rcases hpre with ⟨t, ht⟩
    rw [List.replicate_succ] at ht
    simp only [List.cons_append] at ht
    injection ht with _ ht'
    injection ht' with h2 _
    simp at h2

private theorem eq_replicate_true_append_false_of_firstAppearsAt_HT_cons_true
    {t : List Bool} (h : FirstAppearsAt wordHT (true :: t)) (hne : t ≠ []) :
    t = List.replicate (t.length - 1) true ++ [false] := by
  induction t with
  | nil => exact False.elim (hne rfl)
  | cons b rest ih =>
    cases rest with
    | nil =>
      cases b with
      | false => rfl
      | true =>
        exfalso
        have hsuf : [true, false] <:+ [true, true] := by
          rw [← wordHT_def]
          exact h.isSuffix
        rcases hsuf with ⟨u, hu⟩
        cases u with
        | nil => simp at hu
        | cons _ _ =>
          have hlen := congrArg List.length hu
          simp at hlen
    | cons c rest' =>
      cases b with
      | false =>
        exfalso
        have hpre : [true, false] <+: true :: false :: c :: rest' := ⟨c :: rest', rfl⟩
        have hpne : ([true, false] : List Bool) ≠ true :: false :: c :: rest' := by simp
        exact h.not_isInfix_properPrefix hpre hpne (by rw [wordHT_def])
      | true =>
        have h' : FirstAppearsAt wordHT (true :: c :: rest') := by
          refine (firstAppearsAt_cons_of_not_isPrefix wordHT_ne_nil ?_).mp h
          rw [wordHT_def]
          intro hpre
          rcases hpre with ⟨u, hu⟩
          simp only [List.cons_append] at hu
          injection hu with _ hu'
          injection hu' with h2 _
          simp at h2
        have hrec := ih h' (by simp)
        simp only [List.length_cons, Nat.add_sub_cancel] at hrec ⊢
        rw [List.replicate_succ, List.cons_append, ← hrec]

/-- Theorem 2.1 (``): for every $n \ge 1$, $a_{HT}(n + 1) = a_{HT}(n) + 1$.
Partitioning $\mathcal{M}_{HT}(n+1)$ into sequences starting with `H` (the unique sequence
$H \cdots HT$) and sequences starting with `T` (in bijection $Ty \leftrightarrow y$ with
$\mathcal{M}_{HT}(n)$) gives $a_{HT}(n+1) = 1 + a_{HT}(n)$. -/
theorem firstAppearanceCount_HT_succ {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHT (n + 1) = firstAppearanceCount wordHT n + 1 := by
  rw [firstAppearanceCount_def, firstAppearanceCount_def]
  have hpart := finset_card_filter_add_neg
    (firstAppearanceSet wordHT (n + 1)) (fun s ↦ s.headD false = true)
  have hH : (firstAppearanceSet wordHT (n + 1)).filter (fun s ↦ s.headD false = true) =
      {List.replicate n true ++ [false]} := by
    ext s
    simp only [Finset.mem_filter, mem_firstAppearanceSet, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hlen, hfa⟩, hhead⟩
      cases s with
      | nil => simp at hlen
      | cons b t =>
        simp only [List.headD_cons] at hhead
        subst hhead
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have htne : t ≠ [] := List.ne_nil_of_length_pos (by omega)
        have ht := eq_replicate_true_append_false_of_firstAppearsAt_HT_cons_true hfa htne
        rw [hlen] at ht
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simpa [List.replicate_succ] using ht
    · rintro rfl
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      refine ⟨⟨by simp, firstAppearsAt_HT_replicate_true_append_false k⟩, ?_⟩
      rw [List.replicate_succ]
      rfl
  have hT : ((firstAppearanceSet wordHT (n + 1)).filter
      (fun s ↦ ¬ (s.headD false = true))).card = (firstAppearanceSet wordHT n).card := by
    refine Finset.card_bij (fun s _ ↦ s.tail) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
      (fun y hy ↦ ?_)
    · simp only [Finset.mem_filter, mem_firstAppearanceSet] at hs ⊢
      rcases hs with ⟨⟨hlen, hfa⟩, hhead⟩
      cases s with
      | nil => simp at hlen
      | cons b t =>
        simp only [List.headD_cons] at hhead
        have hb : b = false := Bool.eq_false_iff.mpr hhead
        subst hb
        refine ⟨by simpa using hlen, ?_⟩
        refine (firstAppearsAt_cons_of_not_isPrefix wordHT_ne_nil ?_).mp hfa
        rw [wordHT_def]
        intro hpre
        rcases hpre with ⟨u, hu⟩
        simp only [List.cons_append] at hu
        injection hu with h1 _
        simp at h1
    · simp only [Finset.mem_filter, mem_firstAppearanceSet] at hs₁ hs₂
      rcases hs₁ with ⟨⟨hlen₁, _⟩, hh₁⟩
      rcases hs₂ with ⟨⟨hlen₂, _⟩, hh₂⟩
      cases s₁ with
      | nil => simp at hlen₁
      | cons b₁ t₁ =>
        cases s₂ with
        | nil => simp at hlen₂
        | cons b₂ t₂ =>
          simp only [List.headD_cons] at hh₁ hh₂
          have hb₁ : b₁ = false := Bool.eq_false_iff.mpr hh₁
          have hb₂ : b₂ = false := Bool.eq_false_iff.mpr hh₂
          simp only [List.tail_cons] at h
          rw [hb₁, hb₂, h]
    · simp only [mem_firstAppearanceSet] at hy
      refine ⟨false :: y, ?_, List.tail_cons⟩
      simp only [Finset.mem_filter, mem_firstAppearanceSet, List.headD_cons, Bool.false_eq_true,
        not_false_eq_true, and_true]
      refine ⟨by simpa using hy.1, ?_⟩
      refine (firstAppearsAt_cons_of_not_isPrefix wordHT_ne_nil ?_).mpr hy.2
      rw [wordHT_def]
      intro hpre
      rcases hpre with ⟨u, hu⟩
      simp only [List.cons_append] at hu
      injection hu with h1 _
      simp at h1
  rw [hH, Finset.card_singleton, hT] at hpart
  omega

/-- Footnote recurrence for `HT`: $a_{HT}(n + 2) = 2 a_{HT}(n + 1) - a_{HT}(n)$ for all $n \ge 1$.
-/
theorem firstAppearanceCount_HT_add_two {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHT (n + 2) =
      2 * firstAppearanceCount wordHT (n + 1) - firstAppearanceCount wordHT n := by
  have h1 := firstAppearanceCount_HT_succ hn
  have h2 := firstAppearanceCount_HT_succ (by omega : 1 ≤ n + 1)
  rw [h2, h1]
  omega

/-! ### Initial counts and Fibonacci recurrence for `HH` (Theorem 2.1) -/

/-- For `n = 1`, `HH` cannot appear in 1 coin flip, so $a_{HH}(1) = 0$. -/
theorem firstAppearanceCount_HH_one : firstAppearanceCount wordHH 1 = 0 :=
  firstAppearanceCount_eq_zero_of_lt (by simp)

/-- For `n = 2`, `HH` first appears at flip 2 in the unique sequence `HH`, so $a_{HH}(2) = 1$. -/
theorem firstAppearanceCount_HH_two : firstAppearanceCount wordHH 2 = 1 := by
  simpa using firstAppearanceCount_length wordHH_ne_nil

/-- The finite set $\mathcal{N}_n$ of binary sequences of length `n` that end with `T` (`coinT`) and
do not contain the word `HH` as a contiguous infix. -/
def avoidHHSet (n : ℕ) : Finset (List Bool) :=
  (Finset.univ.filter fun f : Fin n → Bool ↦
    [coinT] <:+ List.ofFn f ∧ ¬ (wordHH <:+: List.ofFn f)).image List.ofFn

theorem avoidHHSet_def (n : ℕ) :
    avoidHHSet n =
      (Finset.univ.filter fun f : Fin n → Bool ↦
        [coinT] <:+ List.ofFn f ∧ ¬ (wordHH <:+: List.ofFn f)).image List.ofFn := by
  rfl

@[simp]
theorem mem_avoidHHSet {n : ℕ} {s : List Bool} :
    s ∈ avoidHHSet n ↔ s.length = n ∧ [coinT] <:+ s ∧ ¬ (wordHH <:+: s) := by
  rw [avoidHHSet_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨List.length_ofFn, hf⟩
  · rintro ⟨rfl, hs⟩
    refine ⟨fun i ↦ s[i.1], ?_, List.ofFn_getElem⟩
    simpa [List.ofFn_getElem] using hs

private theorem not_isInfix_HH_append_false {y : List Bool} (hy : ¬ (wordHH <:+: y)) :
    ¬ (wordHH <:+: y ++ [false]) := by
  rw [wordHH_def] at hy ⊢
  intro hinf
  rcases hinf with ⟨u, v, huv⟩
  cases v with
  | nil =>
    rw [List.append_nil] at huv
    have hlast : (u ++ [true, true]).getLast (by simp) = (y ++ [false]).getLast (by simp) := by
      simp [huv]
    simp at hlast
  | cons b v' =>
    have hdrop : (u ++ [true, true] ++ (b :: v')).dropLast = (y ++ [false]).dropLast :=
      congrArg List.dropLast huv
    rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_concat] at hdrop
    exact hy ⟨u, (b :: v').dropLast, hdrop⟩

private theorem not_isInfix_HH_append_false_true {y : List Bool} (hy : ¬ (wordHH <:+: y)) :
    ¬ (wordHH <:+: y ++ [false, true]) := by
  rw [wordHH_def]
  intro hinf
  rcases hinf with ⟨u, v, huv⟩
  cases v with
  | nil =>
    rw [List.append_nil] at huv
    have hlen : (u ++ [true, true]).length = (y ++ [false, true]).length :=
      congrArg List.length huv
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hu_len : u.length = y.length := by omega
    have hdrop := congrArg (List.drop y.length) huv
    rw [← hu_len, List.drop_left] at hdrop
    rw [hu_len, List.drop_left] at hdrop
    simp at hdrop
  | cons b v' =>
    have hdrop : (u ++ [true, true] ++ (b :: v')).dropLast = (y ++ [false, true]).dropLast :=
      congrArg List.dropLast huv
    have hrhs : (y ++ [false, true]).dropLast = y ++ [false] := by
      rw [show y ++ [false, true] = (y ++ [false]) ++ [true] by simp, List.dropLast_concat]
    rw [List.dropLast_append_of_ne_nil (by simp), hrhs] at hdrop
    have hinf_false : wordHH <:+: y ++ [false] := by
      rw [wordHH_def]
      exact ⟨u, (b :: v').dropLast, hdrop⟩
    exact not_isInfix_HH_append_false hy hinf_false

/-- Bijection $\mathcal{M}_{HH}(n+2) \leftrightarrow \mathcal{N}_n$ via $y \mapsto yHH$ for
$n \ge 1$, giving $a_{HH}(n + 2) = |\mathcal{N}_n|$. -/
theorem firstAppearanceCount_HH_add_two_eq_card_avoidHHSet {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHH (n + 2) = (avoidHHSet n).card := by
  rw [firstAppearanceCount_def]
  symm
  refine Finset.card_bij (fun y _ ↦ y ++ wordHH) (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ ?_)
    (fun s hs ↦ ?_)
  · simp only [mem_avoidHHSet] at hy
    rcases hy with ⟨hlen, hsuf, hnoHH⟩
    rw [mem_firstAppearanceSet]
    refine ⟨by simp [hlen], ?_⟩
    rw [firstAppearsAt_iff]
    refine ⟨List.suffix_append y wordHH, fun p hp hne hinf ↦ ?_⟩
    rcases hp with ⟨t, ht⟩
    have htne : t ≠ [] := fun ht0 ↦ hne (by simpa [ht0] using ht)
    have htlen : 1 ≤ t.length := List.length_pos_of_ne_nil htne
    have hplen : p.length ≤ y.length + 1 := by
      have hlen_eq := congrArg List.length ht
      simp only [List.length_append, length_wordHH] at hlen_eq
      omega
    by_cases hp_le : p.length ≤ y.length
    · have htake := congrArg (List.take y.length) ht
      rw [List.take_append, List.take_of_length_le hp_le, List.take_left] at htake
      have hpy : p <+: y := ⟨List.take (y.length - p.length) t, htake⟩
      exact hnoHH (hinf.trans hpy.isInfix)
    · have hp_eq : p.length = y.length + 1 := by omega
      have hp_form : p = y ++ [true] := by
        have htake := congrArg (List.take (y.length + 1)) ht
        rw [List.take_append, List.take_of_length_le (by omega : p.length ≤ y.length + 1),
          show y.length + 1 - p.length = 0 by omega, List.take_zero, List.append_nil,
          wordHH_def, show y ++ [true, true] = (y ++ [true]) ++ [true] by simp,
          show y.length + 1 = (y ++ [true]).length by simp, List.take_left] at htake
        exact htake
      rw [hp_form] at hinf
      rcases hsuf with ⟨z, rfl⟩
      rw [coinT_def] at hnoHH hinf
      simp only [List.append_assoc, List.singleton_append] at hinf
      have hnoHH_z : ¬ (wordHH <:+: z) := fun h ↦
        hnoHH (h.trans (List.prefix_append z [false]).isInfix)
      exact not_isInfix_HH_append_false_true hnoHH_z hinf
  · exact List.append_cancel_right h
  · rw [mem_firstAppearanceSet] at hs
    rcases hs with ⟨hlen, hfa⟩
    rcases hfa.isSuffix with ⟨y, rfl⟩
    have hylen : y.length = n := by
      simp only [List.length_append, length_wordHH] at hlen
      omega
    have hnoHH : ¬ (wordHH <:+: y) := by
      refine hfa.not_isInfix_properPrefix (List.prefix_append y wordHH) ?_
      intro heq
      have hlen_eq := congrArg List.length heq
      simp only [List.length_append, length_wordHH] at hlen_eq
      omega
    have hy_ne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hy_split := (List.dropLast_append_getLast hy_ne).symm
    have hsuf : [coinT] <:+ y := by
      cases hl : y.getLast hy_ne with
      | false =>
        rw [hy_split, hl, coinT_def]
        exact List.suffix_append _ _
      | true =>
        exfalso
        have hpre : (y.dropLast ++ wordHH) <+: y ++ wordHH := by
          rw [hy_split, hl, wordHH_def]
          exact ⟨[true], by simp [List.append_assoc]⟩
        have hpne : y.dropLast ++ wordHH ≠ y ++ wordHH := by
          intro heq
          have hlen_eq := congrArg List.length heq
          simp only [List.length_append, List.length_dropLast, length_wordHH, hylen] at hlen_eq
          omega
        exact hfa.not_isInfix_properPrefix hpre hpne
          (by simpa using List.infix_append y.dropLast wordHH [])
    refine ⟨y, mem_avoidHHSet.mpr ⟨hylen, hsuf, hnoHH⟩, rfl⟩

/-- Combinatorial recurrence $|\mathcal{N}_{n+2}| = |\mathcal{N}_{n+1}| + |\mathcal{N}_n|$ for
$n \ge 1$ (Theorem 2.1, ``): sequences in $\mathcal{N}_{n+2}$ end either in `TT`
(bijection $yT \leftrightarrow y$ with $\mathcal{N}_{n+1}$) or in `THT` (bijection
$yHT \leftrightarrow y$ with $\mathcal{N}_n$). -/
theorem card_avoidHHSet_add_two {n : ℕ} (hn : 1 ≤ n) :
    (avoidHHSet (n + 2)).card = (avoidHHSet (n + 1)).card + (avoidHHSet n).card := by
  have hpart := finset_card_filter_add_neg
    (avoidHHSet (n + 2)) (fun s ↦ [false, false] <:+ s)
  have hTT : ((avoidHHSet (n + 2)).filter (fun s ↦ [false, false] <:+ s)).card =
      (avoidHHSet (n + 1)).card := by
    refine Finset.card_bij (fun s _ ↦ s.dropLast) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
      (fun y hy ↦ ?_)
    · simp only [Finset.mem_filter, mem_avoidHHSet] at hs ⊢
      rcases hs with ⟨⟨hlen, _, hnoHH⟩, hTTsuf⟩
      rcases hTTsuf with ⟨z, rfl⟩
      have hzlen : z.length = n := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      have hdrop : (z ++ [false, false]).dropLast = z ++ [false] := by
        rw [show z ++ [false, false] = (z ++ [false]) ++ [false] by simp, List.dropLast_concat]
      rw [hdrop]
      refine ⟨by simp [hzlen], ?_, fun hinf ↦ hnoHH ?_⟩
      · rw [coinT_def]
        exact List.suffix_append z [false]
      · rw [show z ++ [false, false] = (z ++ [false]) ++ [false] by simp]
        exact hinf.trans (List.prefix_append (z ++ [false]) [false]).isInfix
    · simp only [Finset.mem_filter, mem_avoidHHSet] at hs₁ hs₂
      rcases hs₁ with ⟨⟨_, hsuf₁, _⟩, _⟩
      rcases hs₂ with ⟨⟨_, hsuf₂, _⟩, _⟩
      rcases hsuf₁ with ⟨z₁, rfl⟩
      rcases hsuf₂ with ⟨z₂, rfl⟩
      simp only [coinT_def, List.dropLast_concat] at h
      rw [h]
    · simp only [mem_avoidHHSet] at hy
      rcases hy with ⟨hlen, hsuf, hnoHH⟩
      refine ⟨y ++ [false], ?_, List.dropLast_concat⟩
      simp only [Finset.mem_filter, mem_avoidHHSet]
      rcases hsuf with ⟨z, rfl⟩
      rw [coinT_def] at hlen hnoHH ⊢
      have hzlen : z.length = n := by simp at hlen; omega
      simp only [List.append_assoc, List.singleton_append]
      refine ⟨⟨by simp [hzlen], ?_, ?_⟩, ?_⟩
      · rw [show z ++ [false, false] = (z ++ [false]) ++ [false] by simp]
        exact List.suffix_append _ _
      · rw [show z ++ [false, false] = (z ++ [false]) ++ [false] by simp]
        exact not_isInfix_HH_append_false hnoHH
      · exact List.suffix_append z [false, false]
  have hHT : ((avoidHHSet (n + 2)).filter (fun s ↦ ¬ ([false, false] <:+ s))).card =
      (avoidHHSet n).card := by
    refine Finset.card_bij (fun s _ ↦ s.dropLast.dropLast) (fun s hs ↦ ?_)
      (fun s₁ hs₁ s₂ hs₂ h ↦ ?_) (fun y hy ↦ ?_)
    · simp only [Finset.mem_filter, mem_avoidHHSet] at hs ⊢
      rcases hs with ⟨⟨hlen, hsuf, hnoHH⟩, hnotTT⟩
      rcases hsuf with ⟨w, rfl⟩
      simp only [coinT_def] at hlen hnoHH hnotTT
      have hwlen : w.length = n + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hw_split := (List.dropLast_append_getLast hw_ne).symm
      cases hl : w.getLast hw_ne with
      | false =>
        exfalso
        apply hnotTT
        rw [hw_split, hl, List.append_assoc]
        exact List.suffix_append _ [false, false]
      | true =>
        have hs_eq : w ++ [false] = (w.dropLast ++ [true]) ++ [false] := by
          conv_lhs => rw [hw_split, hl]
        have hdrop2 : (w ++ [false]).dropLast.dropLast = w.dropLast := by
          rw [hs_eq, List.dropLast_concat, List.dropLast_concat]
        rw [coinT_def, hdrop2]
        have htk_len : w.dropLast.length = n := by simp [hwlen]
        have htk_noHH : ¬ (wordHH <:+: w.dropLast) := fun hinf ↦ hnoHH <| by
          rw [hs_eq]
          exact hinf.trans
            ((List.prefix_append w.dropLast [true]).trans
              (List.prefix_append (w.dropLast ++ [true]) [false])).isInfix
        have hy_ne : w.dropLast ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hy_split := (List.dropLast_append_getLast hy_ne).symm
        have htk_suf : [false] <:+ w.dropLast := by
          cases hl2 : w.dropLast.getLast hy_ne with
          | false =>
            rw [hy_split, hl2]
            exact List.suffix_append _ _
          | true =>
            exfalso
            apply hnoHH
            rw [hs_eq, hy_split, hl2, wordHH_def]
            refine ⟨w.dropLast.dropLast, [false], ?_⟩
            simp [List.append_assoc]
        exact ⟨htk_len, htk_suf, htk_noHH⟩
    · simp only [Finset.mem_filter, mem_avoidHHSet] at hs₁ hs₂
      rcases hs₁ with ⟨⟨hlen₁, hsuf₁, _⟩, hnotTT₁⟩
      rcases hs₂ with ⟨⟨hlen₂, hsuf₂, _⟩, hnotTT₂⟩
      rcases hsuf₁ with ⟨w₁, rfl⟩
      rcases hsuf₂ with ⟨w₂, rfl⟩
      simp only [coinT_def, List.dropLast_concat] at h hlen₁ hlen₂ hnotTT₁ hnotTT₂
      have hw₁_ne : w₁ ≠ [] := List.ne_nil_of_length_pos (by simp at hlen₁; omega)
      have hw₂_ne : w₂ ≠ [] := List.ne_nil_of_length_pos (by simp at hlen₂; omega)
      have hw₁_split := (List.dropLast_append_getLast hw₁_ne).symm
      have hw₂_split := (List.dropLast_append_getLast hw₂_ne).symm
      have hlast₁ : w₁.getLast hw₁_ne = true := by
        cases hl : w₁.getLast hw₁_ne with
        | true => rfl
        | false =>
          exfalso
          apply hnotTT₁
          rw [hw₁_split, hl, List.append_assoc]
          exact List.suffix_append _ [false, false]
      have hlast₂ : w₂.getLast hw₂_ne = true := by
        cases hl : w₂.getLast hw₂_ne with
        | true => rfl
        | false =>
          exfalso
          apply hnotTT₂
          rw [hw₂_split, hl, List.append_assoc]
          exact List.suffix_append _ [false, false]
      rw [hw₁_split, hw₂_split, h, hlast₁, hlast₂]
    · simp only [mem_avoidHHSet] at hy
      rcases hy with ⟨hlen, hsuf, hnoHH⟩
      refine ⟨y ++ [true, false], ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_avoidHHSet]
        rcases hsuf with ⟨z, rfl⟩
        rw [coinT_def] at hlen hnoHH ⊢
        have hzlen : z.length + 1 = n := by simp at hlen; omega
        simp only [List.append_assoc, List.singleton_append]
        have hnoHH_z : ¬ (wordHH <:+: z) := fun hinf ↦
          hnoHH (hinf.trans (List.prefix_append z [false]).isInfix)
        refine ⟨⟨by simp [hzlen], ?_, ?_⟩, ?_⟩
        · rw [show z ++ [false, true, false] = (z ++ [false, true]) ++ [false] by simp]
          exact List.suffix_append _ [false]
        · rw [show z ++ [false, true, false] = (z ++ [false, true]) ++ [false] by simp]
          exact not_isInfix_HH_append_false (not_isInfix_HH_append_false_true hnoHH_z)
        · intro hTT
          rcases hTT with ⟨u, hu⟩
          have hlen_eq := congrArg List.length hu
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq
          have hu_len : u.length = z.length + 1 := by omega
          have hdrop := congrArg (List.drop u.length) hu
          rw [List.drop_left] at hdrop
          rw [hu_len, show z ++ [false, true, false] = (z ++ [false]) ++ [true, false] by simp,
            List.drop_append_of_le_length (by simp)] at hdrop
          simp at hdrop
      · rw [show y ++ [true, false] = (y ++ [true]) ++ [false] by simp,
          List.dropLast_concat, List.dropLast_concat]
  rw [hTT, hHT] at hpart
  exact hpart.symm

/-- Theorem 2.1 (``): for every $n \ge 1$, $a_{HH}(n + 2) = a_{HH}(n + 1) + a_{HH}(n)$. -/
theorem firstAppearanceCount_HH_add_two {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHH (n + 2) =
      firstAppearanceCount wordHH (n + 1) + firstAppearanceCount wordHH n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  cases k with
  | zero =>
    rw [firstAppearanceCount_HH_two, firstAppearanceCount_HH_one,
      firstAppearanceCount_HH_add_two_eq_card_avoidHHSet (le_refl 1)]
    have h1 : avoidHHSet 1 = {[false]} := by
      ext s
      simp only [mem_avoidHHSet, Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, hsuf, _⟩
        rcases hsuf with ⟨z, rfl⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hz : z = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hz
        rw [coinT_def]
        rfl
      · rintro rfl
        refine ⟨rfl, ⟨[], by rw [coinT_def]; rfl⟩, ?_⟩
        rw [wordHH_def]
        intro hinf
        have hlen := hinf.length_le
        simp at hlen
    rw [h1, Finset.card_singleton]
  | succ k' =>
    cases k' with
    | zero =>
      rw [firstAppearanceCount_HH_two]
      have ha3 : firstAppearanceCount wordHH 3 = 1 := by
        rw [firstAppearanceCount_HH_add_two (le_refl 1), firstAppearanceCount_HH_two,
          firstAppearanceCount_HH_one]
      have ha4 : firstAppearanceCount wordHH 4 = 2 := by
        rw [firstAppearanceCount_HH_add_two_eq_card_avoidHHSet (by omega : 1 ≤ 2)]
        have h2 : avoidHHSet 2 = {[false, false], [true, false]} := by
          ext s
          simp only [mem_avoidHHSet, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hlen, ⟨z, rfl⟩, _⟩
            rw [coinT_def] at hlen ⊢
            cases z with
            | nil => simp at hlen
            | cons b z' =>
              cases z' with
              | nil => cases b <;> simp
              | cons _ _ => simp at hlen
          · rintro (rfl | rfl)
            · refine ⟨rfl, ⟨[false], by rw [coinT_def]; rfl⟩, ?_⟩
              rw [wordHH_def]
              decide
            · refine ⟨rfl, ⟨[true], by rw [coinT_def]; rfl⟩, ?_⟩
              rw [wordHH_def]
              decide
        rw [h2]
        decide
      rw [ha3, ha4]
    | succ k'' =>
      have hge1 : 1 ≤ k'' + 1 := Nat.le_add_left 1 k''
      have hge2 : 1 ≤ k'' + 1 + 1 := Nat.le_add_left 1 (k'' + 1)
      have hge3 : 1 ≤ k'' + 1 + 2 := Nat.le_add_left 1 (k'' + 1 + 1)
      have heq1 : (k'' + 1 + 1).succ + 2 = (k'' + 1 + 2) + 2 := by omega
      have heq2 : (k'' + 1 + 1).succ + 1 = (k'' + 1 + 1) + 2 := by omega
      have heq3 : (k'' + 1 + 1).succ = (k'' + 1) + 2 := by omega
      rw [heq1, heq2, heq3,
        firstAppearanceCount_HH_add_two_eq_card_avoidHHSet hge3,
        firstAppearanceCount_HH_add_two_eq_card_avoidHHSet hge2,
        firstAppearanceCount_HH_add_two_eq_card_avoidHHSet hge1]
      exact card_avoidHHSet_add_two hge1

/-- Theorem 2.1: $a_{HH}(n) = F_{n-1}$ (`Nat.fib (n - 1)`) for all $n \ge 1$. -/
theorem firstAppearanceCount_HH_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHH n = Nat.fib (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one =>
    rw [firstAppearanceCount_HH_one]
    rfl
  | more k ih1 ih2 =>
    cases k with
    | zero =>
      rw [firstAppearanceCount_HH_two]
      rfl
    | succ k' =>
      have hrec := firstAppearanceCount_HH_add_two (Nat.le_add_left 1 k')
      rw [hrec, ih2 (Nat.le_add_left 1 (k' + 1)), ih1 (Nat.le_add_left 1 k')]
      have hs1 : (k' + 1 + 1) - 1 = k' + 1 := Nat.add_sub_cancel (k' + 1) 1
      have hs2 : (k' + 1) - 1 = k' := Nat.add_sub_cancel k' 1
      have hs3 : (k' + 1 + 2) - 1 = k' + 2 := rfl
      rw [hs1, hs2, hs3, Nat.add_comm]
      exact (Nat.fib_add_two).symm

/-! ### Bit-complement duals for `TH` and `TT` (Theorem 2.1) -/

/-- By bit-complement symmetry, $a_{TH}(n) = a_{HT}(n)$ for all $n$. -/
theorem firstAppearanceCount_TH_eq_HT (n : ℕ) :
    firstAppearanceCount wordTH n = firstAppearanceCount wordHT n := by
  rw [wordTH_eq_map_not, firstAppearanceCount_compl]

/-- By bit-complement symmetry, $a_{TT}(n) = a_{HH}(n)$ for all $n$. -/
theorem firstAppearanceCount_TT_eq_HH (n : ℕ) :
    firstAppearanceCount wordTT n = firstAppearanceCount wordHH n := by
  rw [wordTT_eq_map_not, firstAppearanceCount_compl]

/-- Dual recurrence for `TH`: $a_{TH}(n + 1) = a_{TH}(n) + 1$ for all $n \ge 1$. -/
theorem firstAppearanceCount_TH_succ {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordTH (n + 1) = firstAppearanceCount wordTH n + 1 := by
  rw [firstAppearanceCount_TH_eq_HT, firstAppearanceCount_TH_eq_HT]
  exact firstAppearanceCount_HT_succ hn

/-- Dual Fibonacci recurrence for `TT`: $a_{TT}(n + 2) = a_{TT}(n + 1) + a_{TT}(n)$ for all
$n \ge 1$. -/
theorem firstAppearanceCount_TT_add_two {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordTT (n + 2) =
      firstAppearanceCount wordTT (n + 1) + firstAppearanceCount wordTT n := by
  rw [firstAppearanceCount_TT_eq_HH, firstAppearanceCount_TT_eq_HH,
    firstAppearanceCount_TT_eq_HH]
  exact firstAppearanceCount_HH_add_two hn

/-- Dual Fibonacci identity for `TT`: $a_{TT}(n) = F_{n-1}$ for all $n \ge 1$. -/
theorem firstAppearanceCount_TT_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordTT n = Nat.fib (n - 1) := by
  rw [firstAppearanceCount_TT_eq_HH]
  exact firstAppearanceCount_HH_eq_fib hn

/-! ### Closed-form counts, generating function, moments, and tail bounds for `HT`
(Corollary 2.2) -/

/-- Corollary 2.2: $a_{HT}(n) = n - 1$ for all $n \ge 1$. -/
theorem firstAppearanceCount_HT_eq {n : ℕ} (hn : 1 ≤ n) :
    firstAppearanceCount wordHT n = n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact firstAppearanceCount_HT_one
  | succ k hk ih =>
    rw [firstAppearanceCount_HT_succ hk, ih]
    omega

/-- Corollary 2.2: for $m \ge 1$ and $x \ne 1$,
$f_{HT,m}(x) = \frac{x^2}{(1-x)^2}\bigl(1 - x^{m-1}(m(1-x) + x)\bigr)$. -/
theorem partialGenFun_HT {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ≠ 1) :
    partialGenFun wordHT m x =
      (x ^ 2 / (1 - x) ^ 2) * (1 - x ^ (m - 1) * ((m : ℝ) * (1 - x) + x)) := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [partialGenFun_def, Finset.Icc_self, Finset.sum_singleton, firstAppearanceCount_HT_one]
    simp
  | succ k hk ih =>
    rw [partialGenFun_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      ← partialGenFun_def, ih, firstAppearanceCount_HT_eq (by omega : 1 ≤ k + 1)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    have hpow : x ^ k = x ^ (k - 1) * x := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hpow]
    generalize x ^ (k - 1) = u
    field_simp
    ring

/-- Corollary 2.2: for $|x| < 1$, $\sum_{n=0}^\infty a_{HT}(n+1) x^{n+1} = \frac{x^2}{(1-x)^2}$. -/
theorem hasSum_genFun_HT {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (firstAppearanceCount wordHT (n + 1) : ℝ) * x ^ (n + 1))
      (x ^ 2 / (1 - x) ^ 2) := by
  have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have h1x : 1 - x ≠ 0 := by
    have := (abs_lt.mp hx).2
    linarith
  have hbase1 : HasSum (fun n : ℕ ↦ (n : ℝ) * x ^ n) (x / (1 - x) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h1 : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ (n + 1)) (x / (1 - x) ^ 2) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hbase1
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at h0
    exact h0
  have hbase2 : HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ :=
    hasSum_geometric_of_abs_lt_one hx
  have h2 : HasSum (fun n : ℕ ↦ x ^ (n + 1)) ((1 - x)⁻¹ - 1) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hbase2
    simp only [Finset.sum_range_one, pow_zero] at h0
    exact h0
  have hsub := h1.sub h2
  have hval : x / (1 - x) ^ 2 - ((1 - x)⁻¹ - 1) = x ^ 2 / (1 - x) ^ 2 := by
    field_simp
    ring
  rw [hval] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  rw [firstAppearanceCount_HT_eq (by omega : 1 ≤ n + 1)]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

/-- Corollary 2.2: for $|x| < 1$, $f_{HT}(x) = \frac{x^2}{(1-x)^2}$. -/
theorem genFun_HT {x : ℝ} (hx : |x| < 1) : genFun wordHT x = x ^ 2 / (1 - x) ^ 2 := by
  rw [genFun_def, FormalMultilinearSeries.sum, genSeries_def]
  have h0 : HasSum (fun n : ℕ ↦
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦
        if k = 0 then 0 else (firstAppearanceCount wordHT k : ℝ)) n (fun _ ↦ x))
      (x ^ 2 / (1 - x) ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, FormalMultilinearSeries.ofScalars_apply_eq, ↓reduceIte,
      pow_zero, smul_eq_mul, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, sub_zero]
    exact hasSum_genFun_HT hx
  exact h0.tsum_eq

private theorem hasSum_expectedFlips_HT :
    HasSum (fun n : ℕ ↦ (n : ℝ) * firstAppearanceProb wordHT n) 4 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hsq : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) 6 := by
    have h := hasSum_sq_mul_geometric_of_norm_lt_one hnorm
    norm_num at h
    exact h
  have hlin : HasSum (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
    norm_num at h
    exact h
  have hcomb := (hsq.add hlin).mul_left (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (6 + 2) = 4 := by norm_num
  rw [hval] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [firstAppearanceProb_def, firstAppearanceCount_HT_eq (by omega : 1 ≤ n + 1)]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- Corollary 2.2: the expected number of fair coin flips until `HT` first appears is
$\mu_{HT} = 4$. -/
theorem expectedFlips_HT : expectedFlips wordHT = 4 := by
  rw [expectedFlips_def]
  exact hasSum_expectedFlips_HT.tsum_eq

/-- Corollary 2.2: the variance of the number of fair coin flips until `HT` first appears is
$\mathrm{Var}_{HT} = 4$. -/
theorem varianceFlips_HT : varianceFlips wordHT = 4 := by
  rw [varianceFlips_def, expectedFlips_HT]
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hcube : ∑' n : ℕ, (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n = 26 := by
    rw [tsum_pow_mul_geometric_of_norm_lt_one 3 hnorm]
    norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial]
  have hsq : ∑' n : ℕ, (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n = 6 := by
    rw [tsum_sq_mul_geometric_of_norm_lt_one hnorm]
    norm_num
  have hlin : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
    rw [tsum_coe_mul_geometric_of_norm_lt_one hnorm]
    norm_num
  have hs3 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 3 hnorm
  have hs2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hsum_shift :
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * firstAppearanceProb wordHT (n + 1)) := by
    refine (((hs3.add (hs2.mul_left 2)).add hs1).mul_left (1 / 2 : ℝ)).congr fun n ↦ ?_
    rw [firstAppearanceProb_def, firstAppearanceCount_HT_eq (by omega : 1 ≤ n + 1)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hshift :
      (∑' n : ℕ, (n : ℝ) ^ 2 * firstAppearanceProb wordHT n) =
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * firstAppearanceProb wordHT (n + 1) := by
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hsum_shift)]
    simp
  rw [hshift]
  have hterm :
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * firstAppearanceProb wordHT (n + 1)) =
        fun n : ℕ ↦
          (1 / 2 : ℝ) * ((n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n +
            2 * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) + (n : ℝ) * (1 / 2 : ℝ) ^ n) := by
    ext n
    rw [firstAppearanceProb_def, firstAppearanceCount_HT_eq (by omega : 1 ≤ n + 1)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  rw [hterm, tsum_mul_left, Summable.tsum_add (hs3.add (hs2.mul_left 2)) hs1,
    Summable.tsum_add hs3 (hs2.mul_left 2), tsum_mul_left, hcube, hsq, hlin]
  norm_num

/-- Corollary 2.2: the standard deviation of the number of fair coin flips until `HT` first appears
is $\sigma_{HT} = 2$. -/
theorem stdDevFlips_HT : stdDevFlips wordHT = 2 := by
  rw [stdDevFlips_def, varianceFlips_HT, show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Corollary 2.2: for every $N \ge 1$, $p_{HT}(\ge N) = \frac{N}{2^{N - 1}}$. -/
theorem probAtLeast_HT_eq {N : ℕ} (hN : 1 ≤ N) :
    probAtLeast wordHT N = (N : ℝ) / (2 : ℝ) ^ (N - 1) := by
  rw [probAtLeast_def]
  cases N with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      rw [probAtMost_def]
      simp
    | succ k' =>
      have hp : probAtMost wordHT (k' + 1) = partialGenFun wordHT (k' + 1) (1 / 2) := by
        rw [probAtMost_def, partialGenFun_def]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [firstAppearanceProb_def]
      rw [Nat.add_sub_cancel, hp, partialGenFun_HT (by omega : 1 ≤ k' + 1) (by norm_num)]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, one_div, inv_pow]
      have h2ne : (2 : ℝ) ^ (k' + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hpow : (2 : ℝ) ^ (k' + 1) = (2 : ℝ) ^ k' * 2 := pow_succ _ _
      rw [hpow] at h2ne ⊢
      field_simp
      ring

/-- Corollary 2.2: for every $N \ge 1$, $p_{HT}(\ge N) = \frac{a_{HT}(N + 1)}{2^{N - 1}}$. -/
theorem probAtLeast_HT {N : ℕ} (hN : 1 ≤ N) :
    probAtLeast wordHT N = (firstAppearanceCount wordHT (N + 1) : ℝ) / (2 : ℝ) ^ (N - 1) := by
  rw [probAtLeast_HT_eq hN, firstAppearanceCount_HT_eq (by omega : 1 ≤ N + 1)]
  simp

/-- Corollary 2.2: $p_{HT}(\ge 7) = \frac{7}{64}$. -/
theorem probAtLeast_HT_seven : probAtLeast wordHT 7 = 7 / 64 := by
  rw [probAtLeast_HT_eq (by omega : 1 ≤ 7)]
  norm_num

/-! ### Fibonacci rounding, generating function, moments, and tail bounds for `HH`
(Corollary 2.3) -/

/-- Corollary 2.3 (``): for every $n \ge 1$,
$a_{HH}(n) = \mathrm{Round}\!\left[\frac{1}{\sqrt{5}}
\left(\frac{1+\sqrt{5}}{2}\right)^{n-1}\right]$. -/
theorem firstAppearanceCount_HH_round {n : ℕ} (hn : 1 ≤ n) :
    (firstAppearanceCount wordHH n : ℤ) =
      round ((1 / Real.sqrt 5) * ((1 + Real.sqrt 5) / 2) ^ (n - 1)) := by
  symm
  rw [round_eq_iff, firstAppearanceCount_HH_eq_fib hn]
  have hfib : ((Nat.fib (n - 1) : ℤ) : ℝ) =
      (Real.goldenRatio ^ (n - 1) - Real.goldenConj ^ (n - 1)) / Real.sqrt 5 := by
    exact_mod_cast Real.coe_fib_eq (n - 1)
  rw [hfib]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hsqrt5 : 2 < Real.sqrt 5 := by
    rw [← hsqrt4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := by linarith
  have hconj_abs : |Real.goldenConj| ≤ 1 := by
    rw [abs_le]
    exact ⟨le_of_lt Real.neg_one_lt_goldenConj,
      le_of_lt (lt_trans Real.goldenConj_neg zero_lt_one)⟩
  have hpow_abs : |Real.goldenConj ^ (n - 1)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hconj_abs
  have herr_abs : |Real.goldenConj ^ (n - 1) / Real.sqrt 5| < 1 / 2 := by
    rw [abs_div, abs_of_pos hsqrt5_pos]
    calc
      |Real.goldenConj ^ (n - 1)| / Real.sqrt 5 ≤ 1 / Real.sqrt 5 :=
        div_le_div_of_nonneg_right hpow_abs (le_of_lt hsqrt5_pos)
      _ < 1 / 2 := by
        rw [div_lt_div_iff₀ hsqrt5_pos (by norm_num)]
        linarith
  have herr := abs_lt.mp herr_abs
  have hgr : (1 + Real.sqrt 5) / 2 = Real.goldenRatio := rfl
  rw [hgr]
  have hdiff : (1 / Real.sqrt 5) * Real.goldenRatio ^ (n - 1) -
      (Real.goldenRatio ^ (n - 1) - Real.goldenConj ^ (n - 1)) / Real.sqrt 5 =
      Real.goldenConj ^ (n - 1) / Real.sqrt 5 := by
    ring
  constructor <;> linarith

/-- Corollary 2.3: for $m \ge 1$ and $x^2 + x - 1 \ne 0$,
$f_{HH,m}(x) = \frac{-x^2}{x^2+x-1}\bigl(1 - a_{HH}(m+1) x^{m-1} - a_{HH}(m) x^m\bigr)$. -/
theorem partialGenFun_HH {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x ^ 2 + x - 1 ≠ 0) :
    partialGenFun wordHH m x =
      (-x ^ 2 / (x ^ 2 + x - 1)) *
        (1 - (firstAppearanceCount wordHH (m + 1) : ℝ) * x ^ (m - 1) -
          (firstAppearanceCount wordHH m : ℝ) * x ^ m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [partialGenFun_def, Finset.Icc_self, Finset.sum_singleton, firstAppearanceCount_HH_one,
      firstAppearanceCount_HH_two]
    simp
  | succ k hk ih =>
    rw [partialGenFun_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      ← partialGenFun_def, ih]
    have hrec : (firstAppearanceCount wordHH (k + 2) : ℝ) =
        (firstAppearanceCount wordHH (k + 1) : ℝ) + (firstAppearanceCount wordHH k : ℝ) := by
      exact_mod_cast firstAppearanceCount_HH_add_two hk
    rw [hrec]
    simp only [Nat.add_sub_cancel]
    have hpow : x ^ k = x ^ (k - 1) * x := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [pow_succ x k, hpow]
    generalize x ^ (k - 1) = u
    apply mul_left_cancel₀ hx
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ (-x ^ 2) hx]
    conv_rhs => rw [← mul_assoc, mul_div_cancel₀ (-x ^ 2) hx]
    ring

/-- Corollary 2.3: for $|x| < \frac{\sqrt{5} - 1}{2}$,
$\sum_{n=0}^\infty a_{HH}(n+1) x^{n+1} = \frac{-x^2}{x^2 + x - 1}$. -/
theorem hasSum_genFun_HH {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    HasSum (fun n : ℕ ↦ (firstAppearanceCount wordHH (n + 1) : ℝ) * x ^ (n + 1))
      (-x ^ 2 / (x ^ 2 + x - 1)) := by
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hgr_mul : Real.goldenRatio * ((Real.sqrt 5 - 1) / 2) = 1 := by
    have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    rw [hgr]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have hphi_x : |Real.goldenRatio * x| < 1 := by
    rw [abs_mul, abs_of_pos Real.goldenRatio_pos, ← hgr_mul]
    exact mul_lt_mul_of_pos_left hx Real.goldenRatio_pos
  have hpsi_abs : |Real.goldenConj| < Real.goldenRatio := by
    rw [abs_of_neg Real.goldenConj_neg]
    have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    have hgc : Real.goldenConj = (1 - Real.sqrt 5) / 2 := rfl
    linarith
  have hpsi_x : |Real.goldenConj * x| < 1 := by
    rw [abs_mul]
    calc
      |Real.goldenConj| * |x| ≤ Real.goldenRatio * |x| :=
        mul_le_mul_of_nonneg_right (le_of_lt hpsi_abs) (abs_nonneg x)
      _ < 1 := by simpa [abs_mul, abs_of_pos Real.goldenRatio_pos] using hphi_x
  have hsum1 := hasSum_geometric_of_abs_lt_one hphi_x
  have hsum2 := hasSum_geometric_of_abs_lt_one hpsi_x
  have hcomb := (hsum1.sub hsum2).mul_left (x / Real.sqrt 5)
  have h1 : 1 - Real.goldenRatio * x ≠ 0 := by
    have := (abs_lt.mp hphi_x).2
    linarith
  have h2 : 1 - Real.goldenConj * x ≠ 0 := by
    have := (abs_lt.mp hpsi_x).2
    linarith
  have hsum_roots := Real.goldenRatio_add_goldenConj
  have hprod_roots := Real.goldenRatio_mul_goldenConj
  have hsub_roots := Real.goldenRatio_sub_goldenConj
  have hquad : (1 - Real.goldenRatio * x) * (1 - Real.goldenConj * x) = -(x ^ 2 + x - 1) := by
    linear_combination -x * hsum_roots + x ^ 2 * hprod_roots
  have hden : x ^ 2 + x - 1 ≠ 0 := by
    intro h0
    rw [h0, neg_zero] at hquad
    exact mul_ne_zero h1 h2 hquad
  have hsqrt5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt hsqrt5_pos
  have hval : (x / Real.sqrt 5) * ((1 - Real.goldenRatio * x)⁻¹ - (1 - Real.goldenConj * x)⁻¹) =
      -x ^ 2 / (x ^ 2 + x - 1) := by
    rw [inv_sub_inv h1 h2, hquad]
    have hnum : (1 - Real.goldenConj * x) - (1 - Real.goldenRatio * x) = Real.sqrt 5 * x := by
      linear_combination x * hsub_roots
    rw [hnum]
    field_simp
  rw [hval] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [firstAppearanceCount_HH_eq_fib (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, Real.coe_fib_eq,
    mul_pow, mul_pow, pow_succ]
  ring

/-- Corollary 2.3: for $|x| < \frac{\sqrt{5} - 1}{2}$, $f_{HH}(x) = \frac{-x^2}{x^2 + x - 1}$. -/
theorem genFun_HH {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    genFun wordHH x = -x ^ 2 / (x ^ 2 + x - 1) := by
  rw [genFun_def, FormalMultilinearSeries.sum, genSeries_def]
  have h0 : HasSum (fun n : ℕ ↦
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦
        if k = 0 then 0 else (firstAppearanceCount wordHH k : ℝ)) n (fun _ ↦ x))
      (-x ^ 2 / (x ^ 2 + x - 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, FormalMultilinearSeries.ofScalars_apply_eq, ↓reduceIte,
      pow_zero, smul_eq_mul, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, sub_zero]
    exact hasSum_genFun_HH hx
  exact h0.tsum_eq

private theorem goldenRatio_div_two_norm_lt_one : ‖Real.goldenRatio / 2‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (div_pos Real.goldenRatio_pos (by norm_num))]
  linarith [Real.goldenRatio_lt_two]

private theorem goldenConj_div_two_norm_lt_one : ‖Real.goldenConj / 2‖ < 1 := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have habs : |Real.goldenConj| ≤ 1 := abs_le.mpr
    ⟨le_of_lt Real.neg_one_lt_goldenConj, le_of_lt (lt_trans Real.goldenConj_neg zero_lt_one)⟩
  linarith

/-- Corollary 2.3: the expected number of fair coin flips until `HH` first appears is
$\mu_{HH} = 6$. -/
theorem expectedFlips_HH : expectedFlips wordHH = 6 := by
  rw [expectedFlips_def]
  have hphi := goldenRatio_div_two_norm_lt_one
  have hpsi := goldenConj_div_two_norm_lt_one
  have hsum : HasSum (fun n : ℕ ↦ (n : ℝ) * firstAppearanceProb wordHH n) 6 := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    have h_eq :
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * firstAppearanceProb wordHH (n + 1)) =
          fun n : ℕ ↦ (1 / (2 * Real.sqrt 5)) *
            (((n : ℝ) * (Real.goldenRatio / 2) ^ n + (Real.goldenRatio / 2) ^ n) -
              ((n : ℝ) * (Real.goldenConj / 2) ^ n + (Real.goldenConj / 2) ^ n)) := by
      ext n
      rw [firstAppearanceProb_def, firstAppearanceCount_HH_eq_fib (by omega : 1 ≤ n + 1),
        Nat.add_sub_cancel, Real.coe_fib_eq]
      simp only [Nat.cast_add, Nat.cast_one, pow_succ, div_pow, one_pow]
      ring
    rw [h_eq]
    have hphi1 := hasSum_coe_mul_geometric_of_norm_lt_one hphi
    have hphi0 := hasSum_geometric_of_norm_lt_one hphi
    have hpsi1 := hasSum_coe_mul_geometric_of_norm_lt_one hpsi
    have hpsi0 := hasSum_geometric_of_norm_lt_one hpsi
    have hcomb := ((hphi1.add hphi0).sub (hpsi1.add hpsi0)).mul_left (1 / (2 * Real.sqrt 5))
    have hsqrt5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsum_roots := Real.goldenRatio_add_goldenConj
    have hprod_roots := Real.goldenRatio_mul_goldenConj
    have hsub_roots := Real.goldenRatio_sub_goldenConj
    have hphi_sq := Real.goldenRatio_sq
    have hpsi_sq := Real.goldenConj_sq
    have hval : (1 / (2 * Real.sqrt 5)) *
        ((Real.goldenRatio / 2 / (1 - Real.goldenRatio / 2) ^ 2 + (1 - Real.goldenRatio / 2)⁻¹) -
          (Real.goldenConj / 2 / (1 - Real.goldenConj / 2) ^ 2 + (1 - Real.goldenConj / 2)⁻¹)) =
        6 := by
      generalize hφ : Real.goldenRatio = φ at hsum_roots hprod_roots hsub_roots hphi_sq ⊢
      generalize hψ : Real.goldenConj = ψ at hsum_roots hprod_roots hsub_roots hpsi_sq ⊢
      have hden_prod : (1 - φ / 2) * (1 - ψ / 2) = 1 / 4 := by
        linear_combination -(1 / 2 : ℝ) * hsum_roots + (1 / 4 : ℝ) * hprod_roots
      have hinv_phi : (1 - φ / 2)⁻¹ = 4 * (1 - ψ / 2) := by
        apply inv_eq_of_mul_eq_one_right
        calc
          (1 - φ / 2) * (4 * (1 - ψ / 2)) = 4 * ((1 - φ / 2) * (1 - ψ / 2)) := by ring
          _ = 1 := by rw [hden_prod]; norm_num
      have hinv_psi : (1 - ψ / 2)⁻¹ = 4 * (1 - φ / 2) := by
        apply inv_eq_of_mul_eq_one_right
        calc
          (1 - ψ / 2) * (4 * (1 - φ / 2)) = 4 * ((1 - φ / 2) * (1 - ψ / 2)) := by ring
          _ = 1 := by rw [hden_prod]; norm_num
      rw [div_eq_mul_inv (φ / 2), div_eq_mul_inv (ψ / 2), ← inv_pow, ← inv_pow, hinv_phi,
        hinv_psi]
      field_simp
      ring_nf
      rw [hphi_sq, hpsi_sq]
      linarith
    rw [hval] at hcomb
    exact hcomb
  exact hsum.tsum_eq

/-- Corollary 2.3: the variance of the number of fair coin flips until `HH` first appears is
$\mathrm{Var}_{HH} = 22$. -/
theorem varianceFlips_HH : varianceFlips wordHH = 22 := by
  rw [varianceFlips_def, expectedFlips_HH]
  have hphi := goldenRatio_div_two_norm_lt_one
  have hpsi := goldenConj_div_two_norm_lt_one
  have hsum : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * firstAppearanceProb wordHH n) 58 := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, sub_zero]
    have h_eq :
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * firstAppearanceProb wordHH (n + 1)) =
          fun n : ℕ ↦ (1 / (2 * Real.sqrt 5)) *
            (((n : ℝ) ^ 2 * (Real.goldenRatio / 2) ^ n +
              2 * ((n : ℝ) * (Real.goldenRatio / 2) ^ n) + (Real.goldenRatio / 2) ^ n) -
              ((n : ℝ) ^ 2 * (Real.goldenConj / 2) ^ n +
                2 * ((n : ℝ) * (Real.goldenConj / 2) ^ n) + (Real.goldenConj / 2) ^ n)) := by
      ext n
      rw [firstAppearanceProb_def, firstAppearanceCount_HH_eq_fib (by omega : 1 ≤ n + 1),
        Nat.add_sub_cancel, Real.coe_fib_eq]
      simp only [Nat.cast_add, Nat.cast_one, pow_succ, div_pow, one_pow]
      ring
    rw [h_eq]
    have hphi2 := hasSum_sq_mul_geometric_of_norm_lt_one hphi
    have hphi1 := (hasSum_coe_mul_geometric_of_norm_lt_one hphi).mul_left 2
    have hphi0 := hasSum_geometric_of_norm_lt_one hphi
    have hpsi2 := hasSum_sq_mul_geometric_of_norm_lt_one hpsi
    have hpsi1 := (hasSum_coe_mul_geometric_of_norm_lt_one hpsi).mul_left 2
    have hpsi0 := hasSum_geometric_of_norm_lt_one hpsi
    have hcomb := (((hphi2.add hphi1).add hphi0).sub ((hpsi2.add hpsi1).add hpsi0)).mul_left
      (1 / (2 * Real.sqrt 5))
    have hsqrt5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsum_roots := Real.goldenRatio_add_goldenConj
    have hprod_roots := Real.goldenRatio_mul_goldenConj
    have hsub_roots := Real.goldenRatio_sub_goldenConj
    have hphi_sq := Real.goldenRatio_sq
    have hpsi_sq := Real.goldenConj_sq
    have hval : (1 / (2 * Real.sqrt 5)) *
        (((Real.goldenRatio / 2 * (1 + Real.goldenRatio / 2) / (1 - Real.goldenRatio / 2) ^ 3 +
            2 * (Real.goldenRatio / 2 / (1 - Real.goldenRatio / 2) ^ 2)) +
            (1 - Real.goldenRatio / 2)⁻¹) -
          ((Real.goldenConj / 2 * (1 + Real.goldenConj / 2) / (1 - Real.goldenConj / 2) ^ 3 +
            2 * (Real.goldenConj / 2 / (1 - Real.goldenConj / 2) ^ 2)) +
            (1 - Real.goldenConj / 2)⁻¹)) = 58 := by
      generalize hφ : Real.goldenRatio = φ at hsum_roots hprod_roots hsub_roots hphi_sq ⊢
      generalize hψ : Real.goldenConj = ψ at hsum_roots hprod_roots hsub_roots hpsi_sq ⊢
      have hden_prod : (1 - φ / 2) * (1 - ψ / 2) = 1 / 4 := by
        linear_combination -(1 / 2 : ℝ) * hsum_roots + (1 / 4 : ℝ) * hprod_roots
      have hinv_phi : (1 - φ / 2)⁻¹ = 4 * (1 - ψ / 2) := by
        apply inv_eq_of_mul_eq_one_right
        calc
          (1 - φ / 2) * (4 * (1 - ψ / 2)) = 4 * ((1 - φ / 2) * (1 - ψ / 2)) := by ring
          _ = 1 := by rw [hden_prod]; norm_num
      have hinv_psi : (1 - ψ / 2)⁻¹ = 4 * (1 - φ / 2) := by
        apply inv_eq_of_mul_eq_one_right
        calc
          (1 - ψ / 2) * (4 * (1 - φ / 2)) = 4 * ((1 - φ / 2) * (1 - ψ / 2)) := by ring
          _ = 1 := by rw [hden_prod]; norm_num
      rw [div_eq_mul_inv (φ / 2 * (1 + φ / 2)), div_eq_mul_inv (φ / 2),
        div_eq_mul_inv (ψ / 2 * (1 + ψ / 2)), div_eq_mul_inv (ψ / 2), ← inv_pow, ← inv_pow,
        ← inv_pow, ← inv_pow, hinv_phi, hinv_psi]
      field_simp
      ring_nf
      have hphi_cu : φ ^ 3 = 2 * φ + 1 := by linear_combination (φ + 1) * hphi_sq
      have hpsi_cu : ψ ^ 3 = 2 * ψ + 1 := by linear_combination (ψ + 1) * hpsi_sq
      rw [hphi_cu, hpsi_cu, hphi_sq, hpsi_sq]
      linarith
    rw [hval] at hcomb
    exact hcomb
  rw [hsum.tsum_eq]
  norm_num

/-- Corollary 2.3: the standard deviation of the number of fair coin flips until `HH` first appears
is $\sigma_{HH} = \sqrt{22}$. -/
theorem stdDevFlips_HH : stdDevFlips wordHH = Real.sqrt 22 := by
  rw [stdDevFlips_def, varianceFlips_HH]

/-- Corollary 2.3: for every $N \ge 1$, $p_{HH}(\ge N) = \frac{a_{HH}(N + 2)}{2^{N - 1}}$. -/
theorem probAtLeast_HH {N : ℕ} (hN : 1 ≤ N) :
    probAtLeast wordHH N = (firstAppearanceCount wordHH (N + 2) : ℝ) / (2 : ℝ) ^ (N - 1) := by
  rw [probAtLeast_def]
  cases N with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      rw [probAtMost_def]
      have ha3 : firstAppearanceCount wordHH 3 = 1 := by
        rw [firstAppearanceCount_HH_add_two (by omega : 1 ≤ 1), firstAppearanceCount_HH_two,
          firstAppearanceCount_HH_one]
      simp [ha3]
    | succ k' =>
      have hp : probAtMost wordHH (k' + 1) = partialGenFun wordHH (k' + 1) (1 / 2) := by
        rw [probAtMost_def, partialGenFun_def]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [firstAppearanceProb_def]
      rw [Nat.add_sub_cancel, hp, partialGenFun_HH (by omega : 1 ≤ k' + 1) (by norm_num)]
      have hrec1 : (firstAppearanceCount wordHH (k' + 3) : ℝ) =
          (firstAppearanceCount wordHH (k' + 2) : ℝ) +
            (firstAppearanceCount wordHH (k' + 1) : ℝ) := by
        exact_mod_cast firstAppearanceCount_HH_add_two (by omega : 1 ≤ k' + 1)
      have hrec2 : (firstAppearanceCount wordHH (k' + 4) : ℝ) =
          (firstAppearanceCount wordHH (k' + 3) : ℝ) +
            (firstAppearanceCount wordHH (k' + 2) : ℝ) := by
        exact_mod_cast firstAppearanceCount_HH_add_two (by omega : 1 ≤ k' + 2)
      simp only [Nat.add_sub_cancel, one_div, inv_pow]
      have h2ne : (2 : ℝ) ^ (k' + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hpow : (2 : ℝ) ^ (k' + 1) = (2 : ℝ) ^ k' * 2 := pow_succ _ _
      rw [hpow] at h2ne ⊢
      field_simp
      linarith

/-- Corollary 2.3: $p_{HH}(\ge 12) = \frac{233}{2048}$. -/
theorem probAtLeast_HH_twelve : probAtLeast wordHH 12 = 233 / 2048 := by
  rw [probAtLeast_HH (by omega : 1 ≤ 12), firstAppearanceCount_HH_eq_fib (by omega : 1 ≤ 14)]
  norm_num

/-- Corollary 2.3: $|p_{HH}(\ge 12) - \frac{1}{10}| < \frac{1}{50}$ ($p_{HH}(\ge 12) \approx 0.1$).
-/
theorem abs_probAtLeast_HH_twelve_sub : |probAtLeast wordHH 12 - 1 / 10| < 1 / 50 := by
  rw [probAtLeast_HH_twelve]
  norm_num

end Papers.arxiv_2107_01029
