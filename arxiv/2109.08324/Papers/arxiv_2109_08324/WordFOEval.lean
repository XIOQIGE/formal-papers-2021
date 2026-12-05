module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miikka Vilander, "Games for Succinctness of Regular Expressions", arXiv:2109.08324 (v1),
https://arxiv.org/abs/2109.08324 (also published in EPTCS 346, 2021, pp. 258-272,
doi:10.4204/EPTCS.346.17). Original paper copyright (c) 2021 Miikka Vilander, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2109_08324.CumulativeHierarchy
public import Papers.arxiv_2109_08324.WordFO

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Subword Slicing, Cumulative Embeddings, and Semantic Evaluation of $\mathrm{FO}(<, P)$

This module provides closed-interval subword slicing (`subword`), the prime-balanced subword
dichotomy (`primeBalanced_subword_dichotomy`), cumulative-set embedding (`embedCumulative`), and
semantic evaluation lemmas for the helper formulas in `WordFO` (`realize_pairZero`,
`realize_pairStep`, `realize_eqStep`, `realize_inOfPair`, `realize_phi_iff`).

All declarations live in `Papers.arxiv_2109_08324`.

## Source correspondence

Supports Section 4 of `regame.tex` (lines 363–390).
-/

@[expose] public section

namespace Papers.arxiv_2109_08324

open scoped Computability
open FirstOrder FirstOrder.Language

/-! ### Subword slicing and cumulative-set embedding -/

/-- Closed index slice `w[i .. j]` (`(w.drop i).take (j + 1 - i)`). -/
def subword (w : List Paren) (i j : ℕ) : List Paren :=
  (w.drop i).take (j + 1 - i)

lemma subword_of_gt {w : List Paren} {i j : ℕ} (h : j + 1 ≤ i) :
    subword w i j = [] := by
  simp only [subword, Nat.sub_eq_zero_of_le h, List.take_zero]

lemma length_subword {w : List Paren} {i j : ℕ} (hij : i ≤ j) (hj : j < w.length) :
    (subword w i j).length = j + 1 - i := by
  simp only [subword, List.length_take, List.length_drop]
  omega

lemma subword_zero_last {w : List Paren} (hw : 0 < w.length) :
    subword w 0 (w.length - 1) = w := by
  have hlen : w.length - 1 + 1 = w.length := Nat.sub_add_cancel hw
  simp [subword, hlen]

lemma subword_getElem {w : List Paren} {i j k : ℕ} (hij : i ≤ j) (hj : j < w.length)
    (hk : k < j + 1 - i) :
    (subword w i j)[k]'(by rw [length_subword hij hj]; exact hk) = w[i + k]'(by omega) := by
  simp only [subword, List.getElem_take, List.getElem_drop]

lemma subword_split_mid {w : List Paren} {i m j : ℕ} (him : i ≤ m) (hmj : m < j) :
    subword w i j = subword w i m ++ subword w (m + 1) j := by
  simp only [subword]
  rw [← List.take_append_drop (m + 1 - i) ((w.drop i).take (j + 1 - i)),
    List.take_take, List.drop_take, List.drop_drop,
    Nat.min_eq_left (by omega : m + 1 - i ≤ j + 1 - i),
    show j + 1 - i - (m + 1 - i) = j + 1 - (m + 1) by omega,
    show i + (m + 1 - i) = m + 1 by omega]

lemma subword_outer {w : List Paren} {i j : ℕ} (hij : i < j) (hj : j < w.length) :
    subword w i j = [w[i] ] ++ subword w (i + 1) (j - 1) ++ [w[j] ] := by
  have hleft : subword w i j = subword w i i ++ subword w (i + 1) j :=
    subword_split_mid le_rfl hij
  have hi_eq : subword w i i = [w[i] ] := by
    have hlen : (subword w i i).length = 1 := by
      rw [length_subword le_rfl (by omega)]; omega
    rcases List.length_eq_one_iff.mp hlen with ⟨c, hc⟩
    have hc0 : (subword w i i)[0]'(by rw [hc]; simp) = c := by simp [hc]
    have hw0 := subword_getElem (w := w) (i := i) (j := i) le_rfl (by omega) (k := 0) (by omega)
    rw [hc0] at hw0
    simpa [hw0] using hc
  rw [hleft, hi_eq]
  by_cases hstep : i + 1 = j
  · subst hstep
    have hemp : subword w (i + 1) i = [] := by simp [subword]
    have hj_eq : subword w (i + 1) (i + 1) = [w[i + 1] ] := by
      have hlen : (subword w (i + 1) (i + 1)).length = 1 := by
        rw [length_subword le_rfl hj]; omega
      rcases List.length_eq_one_iff.mp hlen with ⟨c, hc⟩
      have hc0 : (subword w (i + 1) (i + 1))[0]'(by rw [hc]; simp) = c := by simp [hc]
      have hw0 := subword_getElem (w := w) le_rfl hj (k := 0) (by omega)
      rw [hc0] at hw0
      simpa [hw0] using hc
    simp [hemp, hj_eq]
  · have hright : subword w (i + 1) j = subword w (i + 1) (j - 1) ++ subword w j j := by
      have h := subword_split_mid (w := w) (i := i + 1) (m := j - 1) (j := j)
        (by omega) (by omega)
      have hsub : j - 1 + 1 = j := by omega
      rwa [hsub] at h
    have hj_eq : subword w j j = [w[j] ] := by
      have hlen : (subword w j j).length = 1 := by
        rw [length_subword le_rfl hj]; omega
      rcases List.length_eq_one_iff.mp hlen with ⟨c, hc⟩
      have hc0 : (subword w j j)[0]'(by rw [hc]; simp) = c := by simp [hc]
      have hw0 := subword_getElem (w := w) le_rfl hj (k := 0) (by omega)
      rw [hc0] at hw0
      simpa [hw0] using hc
    rw [hright, hj_eq, List.append_assoc]

/-- Canonical cumulative inclusion `V_{i+1} → V_{i+2}` preserving encodings. -/
def embedCumulative : ∀ {i : ℕ}, CumulativeSet (i + 1) → CumulativeSet (i + 2)
  | 0, _ => (∅ : Finset (CumulativeSet 1))
  | i + 1, X =>
    let _ := instDecidableEqCumulativeSet (i + 2)
    (X : Finset (CumulativeSet (i + 1))).image embedCumulative

lemma enc_embedCumulative :
    ∀ {i : ℕ} (X : CumulativeSet (i + 1)),
      CumulativeSet.enc (embedCumulative X) = CumulativeSet.enc X
  | 0, _ => by
    ext w
    rw [CumulativeSet.enc_zero, CumulativeSet.enc_succ]
    constructor
    · rintro ⟨xs, es, _, hmem, hrel, rfl⟩
      have hnil : xs = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
        have hm : CumulativeSet.mem x (embedCumulative (i := 0) (∅ : Finset Empty)) :=
          (hmem x).mp hx
        exact Finset.notMem_empty x hm
      subst hnil
      cases hrel
      rfl
    · intro hw
      refine ⟨[], [], List.nodup_nil, ?_, List.Forall₂.nil, ?_⟩
      · intro x
        simp only [List.not_mem_nil, false_iff]
        exact Finset.notMem_empty x
      · exact hw
  | i + 1, X => by
    let _ := instDecidableEqCumulativeSet (i + 1)
    let _ := instDecidableEqCumulativeSet (i + 2)
    have hinj : Function.Injective (embedCumulative (i := i)) := by
      intro x y hxy
      rcases CumulativeSet.enc_nonempty x with ⟨e, he⟩
      have he' : e ∈ CumulativeSet.enc (embedCumulative y) := by
        rw [← hxy, enc_embedCumulative]
        exact he
      rw [enc_embedCumulative] at he'
      exact CumulativeSet.enc_disjoint he he'
    ext w
    rw [CumulativeSet.enc_succ, CumulativeSet.enc_succ]
    constructor
    · rintro ⟨xs', es, hnd', hmem', hrel', rfl⟩
      have hex : ∀ x' ∈ xs', ∃ x, embedCumulative x = x' := by
        intro x' hx'
        have hm : x' ∈ (X : Finset (CumulativeSet (i + 1))).image embedCumulative :=
          (hmem' x').mp hx'
        rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
        exact ⟨x, rfl⟩
      classical
      let f : CumulativeSet (i + 2) → CumulativeSet (i + 1) :=
        fun x' => if h : ∃ x, embedCumulative x = x' then h.choose else
          (Nonempty.some ⟨(∅ : Finset (CumulativeSet i))⟩)
      have hf_spec : ∀ x' ∈ xs', embedCumulative (f x') = x' := by
        intro x' hx'
        have h := hex x' hx'
        simp [f, h, h.choose_spec]
      refine ⟨xs'.map f, es, ?_, ?_, ?_, rfl⟩
      · refine hnd'.map_on fun x₁ hx₁ x₂ hx₂ hfeq => ?_
        rw [← hf_spec x₁ hx₁, ← hf_spec x₂ hx₂, hfeq]
      · intro x
        simp only [List.mem_map]
        constructor
        · rintro ⟨x', hx', rfl⟩
          have hm := Finset.mem_image.mp ((hmem' x').mp hx')
          rcases hm with ⟨y, hy, hy_eq⟩
          have hy_f : y = f x' := hinj (hy_eq.trans (hf_spec x' hx').symm)
          rwa [← hy_f]
        · intro hx
          have hx'_mem : embedCumulative x ∈ xs' :=
            (hmem' (embedCumulative x)).mpr (Finset.mem_image_of_mem _ hx)
          exact ⟨embedCumulative x, hx'_mem, hinj (hf_spec _ hx'_mem)⟩
      · rw [List.forall₂_map_left_iff]
        have hrel_map : ∀ {us : List (CumulativeSet (i + 2))} {vs : List (List Paren)},
            (∀ u ∈ us, embedCumulative (f u) = u) →
            List.Forall₂ (fun u e => e ∈ CumulativeSet.enc u) us vs →
            List.Forall₂ (fun u e => e ∈ CumulativeSet.enc (f u)) us vs := by
          intro us
          induction us with
          | nil => intro vs _ h0; cases h0; exact List.Forall₂.nil
          | cons u us ihu =>
            intro vs hspec h1
            cases h1 with
            | cons hu hrest =>
              refine List.Forall₂.cons ?_
                (ihu (fun z hz => hspec z (List.mem_cons_of_mem _ hz)) hrest)
              rwa [← enc_embedCumulative (f u), hspec u List.mem_cons_self]
        exact hrel_map hf_spec hrel'
    · rintro ⟨xs, es, hnd, hmem, hrel, rfl⟩
      refine ⟨xs.map embedCumulative, es, hnd.map hinj, ?_, ?_, rfl⟩
      · intro x'
        simp only [List.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          change embedCumulative x ∈ (X : Finset (CumulativeSet (i + 1))).image embedCumulative
          exact Finset.mem_image_of_mem _ ((hmem x).mp hx)
        · intro hx'
          change x' ∈ (X : Finset (CumulativeSet (i + 1))).image embedCumulative at hx'
          rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
          exact ⟨x, (hmem x).mpr hx, rfl⟩
      · rw [List.forall₂_map_left_iff]
        refine hrel.imp fun x e hxe => ?_
        rw [enc_embedCumulative]
        exact hxe

/-! ### Prime-balanced subword dichotomy -/

private lemma count_rparen_lt_lparen_of_proper_prefix_primeBalanced {u : List Paren}
    (hu : IsPrimeBalanced u) {p : List Paren} (hp : p <+: u) (hne : p ≠ []) (hproper : p ≠ u) :
    p.count Paren.rparen < p.count Paren.lparen := by
  rcases hu with ⟨m, rfl, hm⟩
  cases p with
  | nil => exact absurd rfl hne
  | cons a q =>
    rcases hp with ⟨t, ht⟩
    simp only [List.cons_append, List.cons.injEq] at ht
    rcases ht with ⟨rfl, hqt⟩
    have hq_pref : q <+: m ++ [Paren.rparen] := ⟨t, hqt⟩
    have hq_len : q.length < (m ++ [Paren.rparen]).length := by
      have hlen_le := hq_pref.length_le
      by_contra hge
      have hlen_eq : q.length = (m ++ [Paren.rparen]).length := by omega
      have hq_eq : q = m ++ [Paren.rparen] := hq_pref.eq_of_length hlen_eq
      exact hproper (by simp [hq_eq])
    have hqu : q <+: m := by
      rcases hq_pref with ⟨s, hs⟩
      cases s with
      | nil =>
        rw [List.append_nil] at hs
        rw [hs] at hq_len
        omega
      | cons s0 ss =>
        rcases List.append_eq_append_iff.mp hs with ⟨r, hr1, _⟩ | ⟨r, hr1, _⟩
        · exact ⟨r, hr1.symm⟩
        · have := congrArg List.length hr1
          simp only [List.length_append] at this
          have hlen_hs := congrArg List.length hs
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen_hs
          have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hr0
          exact ⟨[], by simpa using hr1⟩
    have hcnt := hm.2 q hqu
    simp only [List.count_cons, beq_iff_eq, ↓reduceIte, reduceCtorEq]
    omega

/-- Two prime-balanced subwords of `w` are either identical, disjoint, or strictly nested. -/
lemma primeBalanced_subword_dichotomy {w : List Paren} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ < a₂) (ha_len : a₂ < w.length) (hb : b₁ < b₂) (hb_len : b₂ < w.length)
    (hA : IsPrimeBalanced (subword w a₁ a₂)) (hB : IsPrimeBalanced (subword w b₁ b₂)) :
    (a₁ = b₁ ∧ a₂ = b₂) ∨ a₂ < b₁ ∨ b₂ < a₁ ∨ (a₁ < b₁ ∧ b₂ < a₂) ∨ (b₁ < a₁ ∧ a₂ < b₂) := by
  have hle_case : ∀ {p₁ p₂ q₁ q₂ : ℕ}, p₁ ≤ q₁ → p₁ < p₂ → p₂ < w.length →
      q₁ < q₂ → q₂ < w.length →
      IsPrimeBalanced (subword w p₁ p₂) → IsPrimeBalanced (subword w q₁ q₂) →
      (p₁ = q₁ ∧ p₂ = q₂) ∨ p₂ < q₁ ∨ (p₁ < q₁ ∧ q₂ < p₂) := by
    intro p₁ p₂ q₁ q₂ hpq hp hp_len hq hq_len hP hQ
    by_cases heq : p₁ = q₁
    · subst heq
      left
      refine ⟨rfl, ?_⟩
      by_cases hle2 : p₂ ≤ q₂
      · have hpref : subword w p₁ p₂ <+: subword w p₁ q₂ := by
          by_cases h2 : p₂ = q₂
          · subst h2; exact List.prefix_refl _
          · rw [subword_split_mid (w := w) (i := p₁) (m := p₂) (j := q₂) (by omega) (by omega)]
            exact List.prefix_append _ _
        have hsub_eq := hP.eq_of_isPrefix hQ hpref
        have hlen_eq := congrArg List.length hsub_eq
        rw [length_subword (by omega) hp_len, length_subword (by omega) hq_len] at hlen_eq
        omega
      · have hpref : subword w p₁ q₂ <+: subword w p₁ p₂ := by
          rw [subword_split_mid (w := w) (i := p₁) (m := q₂) (j := p₂) (by omega) (by omega)]
          exact List.prefix_append _ _
        have hsub_eq := hQ.eq_of_isPrefix hP hpref
        have hlen_eq := congrArg List.length hsub_eq
        rw [length_subword (by omega) hq_len, length_subword (by omega) hp_len] at hlen_eq
        omega
    · right
      by_cases hdisj : p₂ < q₁
      · exact Or.inl hdisj
      · right
        refine ⟨by omega, ?_⟩
        by_contra hge
        have hsplit : subword w p₁ p₂ = subword w p₁ (q₁ - 1) ++ subword w q₁ p₂ := by
          have h := subword_split_mid (w := w) (i := p₁) (m := q₁ - 1) (j := p₂)
            (by omega) (by omega)
          have hsub : q₁ - 1 + 1 = q₁ := by omega
          rwa [hsub] at h
        have hpref1 : subword w p₁ (q₁ - 1) <+: subword w p₁ p₂ := by
          rw [hsplit]; exact List.prefix_append _ _
        have hne1 : subword w p₁ (q₁ - 1) ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          rw [length_subword (by omega) (by omega : q₁ - 1 < w.length), List.length_nil] at hlen
          omega
        have hprop1 : subword w p₁ (q₁ - 1) ≠ subword w p₁ p₂ := by
          intro heq1
          have hlen := congrArg List.length heq1
          rw [length_subword (by omega) (by omega : q₁ - 1 < w.length),
            length_subword (by omega) hp_len] at hlen
          omega
        have hlt1 := count_rparen_lt_lparen_of_proper_prefix_primeBalanced hP hpref1 hne1 hprop1
        have hpref2 : subword w q₁ p₂ <+: subword w q₁ q₂ := by
          by_cases h2 : p₂ = q₂
          · subst h2; exact List.prefix_refl _
          · rw [subword_split_mid (w := w) (i := q₁) (m := p₂) (j := q₂) (by omega) (by omega)]
            exact List.prefix_append _ _
        have hle2 := (hQ.isBalanced).2 (subword w q₁ p₂) hpref2
        have hbal := (hP.isBalanced).1
        rw [hsplit, List.count_append, List.count_append] at hbal
        omega
  by_cases hab : a₁ ≤ b₁
  · rcases hle_case hab ha ha_len hb hb_len hA hB with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases hle_case (by omega) hb hb_len ha ha_len hB hA with h | h | h
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ### Semantic evaluation lemmas in `WordModel w` -/

namespace WordFO

@[simp]
lemma realize_isL {w : List Paren} {k m : ℕ} (t : lang.Term (Fin k ⊕ Fin m))
    (v : Fin k → WordModel w) (xs : Fin m → WordModel w) :
    (isL t).Realize v xs ↔ w[(t.realize (Sum.elim v xs)).val] = Paren.lparen := by
  rw [isL_def, Relations.boundedFormula₁, Relations.boundedFormula, BoundedFormula.Realize,
    relMap_P]
  rfl

@[simp]
lemma realize_isR {w : List Paren} {k m : ℕ} (t : lang.Term (Fin k ⊕ Fin m))
    (v : Fin k → WordModel w) (xs : Fin m → WordModel w) :
    (isR t).Realize v xs ↔ w[(t.realize (Sum.elim v xs)).val] ≠ Paren.lparen := by
  rw [isR_def, BoundedFormula.realize_not, Relations.boundedFormula₁, Relations.boundedFormula,
    BoundedFormula.Realize, relMap_P]
  rfl

@[simp]
lemma realize_ltF {w : List Paren} {k m : ℕ} (t₁ t₂ : lang.Term (Fin k ⊕ Fin m))
    (v : Fin k → WordModel w) (xs : Fin m → WordModel w) :
    (ltF t₁ t₂).Realize v xs ↔
      (t₁.realize (Sum.elim v xs)).val < (t₂.realize (Sum.elim v xs)).val := by
  rw [ltF_def, Relations.boundedFormula₂, Relations.boundedFormula, BoundedFormula.Realize,
    relMap_lt]
  rfl

lemma realize_succF {w : List Paren} {k m : ℕ} (t₁ t₂ : lang.Term (Fin k ⊕ Fin m))
    (v : Fin k → WordModel w) (xs : Fin m → WordModel w) :
    (succF t₁ t₂).Realize v xs ↔
      (t₁.realize (Sum.elim v xs)).val + 1 = (t₂.realize (Sum.elim v xs)).val := by
  simp only [succF_def, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, realize_ltF, bvar_def, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last]
  have hrel1 : ∀ z : WordModel w,
      (t₁.relabel (Sum.map id Fin.castSucc)).realize
        (Sum.elim v (Fin.snoc xs z)) = t₁.realize (Sum.elim v xs) := by
    intro z
    rw [Term.realize_relabel]
    congr 1
    ext x
    cases x <;> simp
  have hrel2 : ∀ z : WordModel w,
      (t₂.relabel (Sum.map id Fin.castSucc)).realize
        (Sum.elim v (Fin.snoc xs z)) = t₂.realize (Sum.elim v xs) := by
    intro z
    rw [Term.realize_relabel]
    congr 1
    ext x
    cases x <;> simp
  simp only [hrel1, hrel2]
  set p := t₁.realize (Sum.elim v xs)
  set q := t₂.realize (Sum.elim v xs)
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    have hgt : p.val + 1 < q.val := by omega
    refine hno ⟨⟨p.val + 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
  · intro heq
    refine ⟨by omega, ?_⟩
    rintro ⟨z, hz1, hz2⟩
    omega

@[simp]
lemma realize_app2 {w : List Paren} {k m : ℕ} (ψ : lang.Formula (Fin 2))
    (a b : Fin k ⊕ Fin m) (v : Fin k → WordModel w) (xs : Fin m → WordModel w) :
    (app2 ψ a b).Realize v xs ↔
      ψ.Realize ![Sum.elim v xs a, Sum.elim v xs b] := by
  rw [app2_def, BoundedFormula.realize_relabel]
  simp only [Nat.add_zero, Fin.castAdd_zero]
  rw [Formula.Realize]
  apply iff_of_eq
  congr 1
  · ext i
    fin_cases i <;> rfl
  · ext i
    fin_cases i

@[simp]
lemma realize_app4 {w : List Paren} {k m : ℕ} (ψ : lang.Formula (Fin 4))
    (a₁ a₂ b₁ b₂ : Fin k ⊕ Fin m) (v : Fin k → WordModel w) (xs : Fin m → WordModel w) :
    (app4 ψ a₁ a₂ b₁ b₂).Realize v xs ↔
      ψ.Realize ![Sum.elim v xs a₁, Sum.elim v xs a₂, Sum.elim v xs b₁, Sum.elim v xs b₂] := by
  rw [app4_def, BoundedFormula.realize_relabel]
  simp only [Nat.add_zero, Fin.castAdd_zero]
  rw [Formula.Realize]
  apply iff_of_eq
  congr 1
  · ext i
    fin_cases i <;> rfl
  · ext i
    fin_cases i

private lemma snoc_zero {n : ℕ} {α : Type*} (xs : Fin (n + 1) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 0 = xs 0 :=
  rfl

private lemma snoc_one {n : ℕ} {α : Type*} (xs : Fin (n + 2) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 1 = xs 1 :=
  rfl

private lemma snoc_two {n : ℕ} {α : Type*} (xs : Fin (n + 3) → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 2 = xs 2 :=
  rfl

private lemma snoc_last_zero {α : Type*} (xs : Fin 0 → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 0 = a :=
  rfl

private lemma snoc_last_one {α : Type*} (xs : Fin 1 → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 1 = a :=
  rfl

private lemma snoc_last_two {α : Type*} (xs : Fin 2 → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 2 = a :=
  rfl

private lemma snoc_last_three {α : Type*} (xs : Fin 3 → α) (a : α) :
    Fin.snoc (α := fun _ => α) xs a 3 = a :=
  rfl

lemma realize_inOfPair {w : List Paren} (p : lang.Formula (Fin 2))
    (x₁ x₂ y₁ y₂ : WordModel w) :
    (inOfPair p).Realize ![x₁, x₂, y₁, y₂] ↔
      y₁.val < x₁.val ∧ x₁.val < x₂.val ∧ x₂.val < y₂.val ∧
      p.Realize ![x₁, x₂] ∧
      ¬∃ u₁ u₂ : WordModel w,
        y₁.val < u₁.val ∧ u₁.val < x₁.val ∧ x₂.val < u₂.val ∧ u₂.val < y₂.val ∧
        p.Realize ![u₁, u₂] := by
  rw [Formula.Realize]
  simp only [inOfPair_def, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, realize_ltF, realize_app2, fvar_def, bvar_def, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, snoc_zero, snoc_last_zero, snoc_last_one]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ,
    Matrix.cons_val_zero, and_assoc]

lemma realize_pairZero {w : List Paren} (x₁ x₂ : WordModel w) :
    pairZero.Realize ![x₁, x₂] ↔
      x₁.val < x₂.val ∧ subword w x₁.val x₂.val ∈ CumulativeSet.lang 0 := by
  rw [Formula.Realize]
  simp only [pairZero_def, BoundedFormula.realize_inf, realize_isL, realize_isR, realize_succF,
    fvar_def, Term.realize_var, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨hL, hR⟩, hsucc⟩
    let emptySet : CumulativeSet 1 := (∅ : Finset Empty)
    refine ⟨by omega, ⟨emptySet, ?_⟩⟩
    rw [CumulativeSet.enc_zero]
    have hwR : w[x₂.val] = Paren.rparen := by
      cases hc : w[x₂.val]
      · exact absurd hc hR
      · rfl
    have hsub := subword_outer (w := w) (by omega : x₁.val < x₂.val) x₂.isLt
    have hemp : subword w (x₁.val + 1) (x₂.val - 1) = [] := subword_of_gt (by omega)
    rw [hsub, hemp, hL, hwR]
    rfl
  · rintro ⟨hlt, ⟨X, hX⟩⟩
    rw [CumulativeSet.enc_zero] at hX
    change subword w x₁.val x₂.val = [Paren.lparen, Paren.rparen] at hX
    have hlen : (subword w x₁.val x₂.val).length = 2 := by simp [hX]
    rw [length_subword (by omega) x₂.isLt] at hlen
    have hsucc : x₁.val + 1 = x₂.val := by omega
    have h0 : (subword w x₁.val x₂.val)[0]'(by rw [hX]; simp) = Paren.lparen := by simp [hX]
    have h1 : (subword w x₁.val x₂.val)[1]'(by rw [hX]; simp) = Paren.rparen := by simp [hX]
    have hw0 := subword_getElem (w := w) (by omega : x₁.val ≤ x₂.val) x₂.isLt (k := 0) (by omega)
    have hw1 := subword_getElem (w := w) (by omega : x₁.val ≤ x₂.val) x₂.isLt (k := 1) (by omega)
    rw [h0] at hw0
    rw [h1] at hw1
    have hw1' : w[x₂.val] = Paren.rparen := by
      convert hw1.symm using 2; omega
    exact ⟨⟨hw0.symm, by simp [hw1']⟩, hsucc⟩

private lemma realize_equal_var_inr {w : List Paren} {k m : ℕ} (i j : Fin m)
    (v : Fin k → WordModel w) (xs : Fin m → WordModel w) :
    (BoundedFormula.equal (L := lang) (Term.var (Sum.inr i)) (Term.var (Sum.inr j))).Realize
      v xs ↔ xs i = xs j :=
  Iff.rfl

lemma realize_pairStep {w : List Paren} (p : lang.Formula (Fin 2)) (eqF : lang.Formula (Fin 4))
    (x₁ x₂ : WordModel w) :
    (pairStep p eqF).Realize ![x₁, x₂] ↔
      (x₁.val < x₂.val ∧ w[x₁.val] = Paren.lparen ∧ w[x₂.val] ≠ Paren.lparen) ∧
      (∀ u : WordModel w, x₁.val < u.val → u.val < x₂.val →
        ∃ v : WordModel w, x₁.val < v.val ∧ v.val < x₂.val ∧
          (p.Realize ![u, v] ∨ p.Realize ![v, u])) ∧
      (∀ a₁ a₂ b₁ b₂ : WordModel w,
        (inOfPair p).Realize ![a₁, a₂, x₁, x₂] →
        (inOfPair p).Realize ![b₁, b₂, x₁, x₂] →
        a₁ ≠ b₁ → ¬eqF.Realize ![a₁, a₂, b₁, b₂]) := by
  rw [Formula.Realize]
  simp only [pairStep_def, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, realize_equal_var_inr, ne_eq, realize_ltF, realize_isL,
    realize_isR, realize_app2, realize_app4, fvar_def, bvar_def, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, snoc_zero, snoc_one, snoc_two,
    snoc_last_zero, snoc_last_one, snoc_last_two, snoc_last_three]
  grind

lemma realize_eqStep {w : List Paren} (p : lang.Formula (Fin 2)) (eqF : lang.Formula (Fin 4))
    (x₁ x₂ y₁ y₂ : WordModel w) :
    (eqStep p eqF).Realize ![x₁, x₂, y₁, y₂] ↔
      (∀ a₁ a₂ : WordModel w, (inOfPair p).Realize ![a₁, a₂, x₁, x₂] →
        ∃ b₁ b₂ : WordModel w,
          (inOfPair p).Realize ![b₁, b₂, y₁, y₂] ∧
          eqF.Realize ![a₁, a₂, b₁, b₂]) ∧
      (∀ a₁ a₂ : WordModel w, (inOfPair p).Realize ![a₁, a₂, y₁, y₂] →
        ∃ b₁ b₂ : WordModel w,
          (inOfPair p).Realize ![b₁, b₂, x₁, x₂] ∧
          eqF.Realize ![b₁, b₂, a₁, a₂]) := by
  rw [Formula.Realize]
  simp only [eqStep_def, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_app4,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, snoc_zero, snoc_one, snoc_two,
    snoc_last_zero, snoc_last_one, snoc_last_two, snoc_last_three]
  exact Iff.rfl

private lemma realize_ltF_empty {w : List Paren} {m : ℕ}
    (t₁ t₂ : lang.Term (Empty ⊕ Fin m)) (v : Empty → WordModel w) (xs : Fin m → WordModel w) :
    (lt.boundedFormula₂ t₁ t₂).Realize v xs ↔
      (t₁.realize (Sum.elim v xs)).val < (t₂.realize (Sum.elim v xs)).val := by
  rw [Relations.boundedFormula₂, Relations.boundedFormula, BoundedFormula.Realize, relMap_lt]
  rfl

lemma realize_phi_iff (n : ℕ) (w : List Paren) :
    WordModel w ⊨ phi n ↔
      ∃ x₁ x₂ : WordModel w,
        (∀ z : WordModel w, x₁.val ≤ z.val ∧ z.val ≤ x₂.val) ∧
        (pairFormula n).Realize ![x₁, x₂] := by
  rw [Sentence.Realize, Formula.Realize]
  simp only [phi_def, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_relabel,
    realize_ltF_empty, Term.realize_var, Sum.elim_inr, Nat.add_zero, Fin.castAdd_zero,
    snoc_zero, snoc_one, snoc_last_zero, snoc_last_one, snoc_last_two]
  refine ⟨fun ⟨x₁, x₂, hbounds, hp⟩ => ⟨x₁, x₂, fun z => ?_, ?_⟩,
    fun ⟨x₁, x₂, hbounds, hp⟩ => ⟨x₁, x₂, fun z => ?_, ?_⟩⟩
  · have hz := hbounds z
    omega
  · rw [Formula.Realize]
    convert hp using 1
    ext i
    fin_cases i <;> rfl
  · have hz := hbounds z
    omega
  · rw [Formula.Realize] at hp
    convert hp using 1
    ext i
    fin_cases i <;> rfl

end WordFO

end Papers.arxiv_2109_08324
