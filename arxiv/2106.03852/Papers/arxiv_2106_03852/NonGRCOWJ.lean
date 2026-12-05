module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ujjwal Kumar Mishra, Kalpana Mahalingam,
   Rama Raghavan, "Generalized Circular One-Way Jumping Finite Automata", arXiv:2106.03852,
   https://arxiv.org/abs/2106.03852. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03852.LinearComparisons
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Non-GRCOWJ Separations: Sections 4, 5, and Lemma 8

This module proves the two master pumping/rotation impossibility theorems for `GRCOWJFA` and
derives the separation theorems of Sections 4, 5, and 7 of `arXiv:2106.03852`:

## Main results

- `not_isGRCOWJ_of_binary_ab`: master binary impossibility lemma.
- `dyckLang_not_isGRCOWJ` (Lemma 2, ``): `D ∉ GRCOWJ`.
- `anbnLang_not_isGRCOWJ` (Lemma 8, ``): `{a^n b^n | n ≥ 0} ∉ GRCOWJ`.
- `GRLOWJ_not_subset_GRCOWJ` and `GLLOWJ_not_subset_GLCOWJ` (Proposition 1).
- `not_isGRCOWJ_of_ternary_end_c`: master ternary end-marker impossibility lemma.
- `lcGLCOWJFA`, `lcLang`, `lcLang_ends_with_c`, `anbnanbnc_mem_lcLang`, `lcLang_count_a_eq_b`
  (Example 6, ``).
- `lcLang_not_isGRCOWJ` (Lemma 5, ``): `L_c ∉ GRCOWJ`.
- `GRCOWJ_GLCOWJ_incomparable` (Proposition 3): `GRCOWJ` and `GLCOWJ` are incomparable.
-/

public section

namespace Papers.arxiv_2106_03852

universe u

private lemma singleton_infix_iff_ng {α : Type*} {a : α} {u : List α} : [a] <:+: u ↔ a ∈ u := by
  constructor
  · rintro ⟨s, t, rfl⟩; simp
  · intro h; obtain ⟨s, t, rfl⟩ := List.append_of_mem h; exact ⟨s, t, by simp⟩

/-- A `GRCOWJFA` `A` has a front `a`-deletion chain of length `s` from `p₀` to `p` if it can
delete `a^s` from the front of any word `y`, moving from `p₀` to `p`. -/
def FrontAChain {α : Type u} {Q : Type*} (A : GRCOWJFA α Q) (p₀ : Q) (a : α) (s : ℕ) (p : Q) :
    Prop :=
  ∀ y : List α, A.StepStar (p₀, List.replicate s a ++ y) (p, y)

/-- Apply a front `a`-deletion chain to an arbitrary suffix `y`. -/
theorem frontAChain_apply {α : Type u} {Q : Type*} {A : GRCOWJFA α Q} {p₀ p : Q} {a : α} {s : ℕ}
    (h : FrontAChain A p₀ a s p) (y : List α) :
    A.StepStar (p₀, List.replicate s a ++ y) (p, y) :=
  h y

/-- Zero-length front deletion chain. -/
theorem frontAChain_zero {α : Type u} {Q : Type*} (A : GRCOWJFA α Q) (p₀ : Q) (a : α) :
    FrontAChain A p₀ a 0 p₀ :=
  fun _ => Relation.ReflTransGen.refl

/-- Extending a front `a`-deletion chain by one rule `(p, a^k, q)`. -/
theorem frontAChain_step {α : Type u} {Q : Type*} {A : GRCOWJFA α Q} {p₀ : Q} {a : α}
    {s k : ℕ} {p q : Q} (hc : FrontAChain A p₀ a s p)
    (hr : JumpingRule.mk p (List.replicate k a) q ∈ A.rules) :
    FrontAChain A p₀ a (s + k) q := by
  intro y
  have h1 : A.StepStar (p₀, List.replicate s a ++ (List.replicate k a ++ y))
      (p, List.replicate k a ++ y) := hc (List.replicate k a ++ y)
  have h2 : A.Step (p, List.replicate k a ++ y) (q, y) := A.step_prepend hr
  rw [List.replicate_add, List.append_assoc]
  exact h1.tail h2

/-- A prefix of `a^n ++ v'` of length `≤ n` is `a^{x.length}`. -/
theorem replicate_split_of_prefix {α : Type*} {a : α} {n : ℕ} {x v v' : List α}
    (h : x ++ v = List.replicate n a ++ v') (hlen : x.length ≤ n) :
    x = List.replicate x.length a := by
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl, fun z hz => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have h1 : (x ++ v)[i]? = (List.replicate n a ++ v')[i]? := by rw [h]
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
    List.getElem?_append_left (by simp; omega),
    List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate] at h1
  exact Option.some.inj h1

/-- Pigeonhole pump-down lemma for repeated front `a`-deletion steps from a state `p₀`. -/
theorem exists_pumped_down_of_front_a_steps
    {α : Type u} {Q : Type*} [Fintype Q] (A : GRCOWJFA α Q)
    (p₀ : Q) (a : α) (suffix : List α) (qf : Q)
    (n : ℕ) (h0 : A.StepStar (p₀, List.replicate n a ++ suffix) (qf, []))
    (hstep : ∀ (t s : ℕ) (p : Q), t < Fintype.card Q →
      s ≤ t * A.rules.sup (fun r => r.word.length) →
      FrontAChain A p₀ a s p →
      A.StepStar (p, List.replicate (n - s) a ++ suffix) (qf, []) →
      ∃ (k : ℕ) (q : Q), 1 ≤ k ∧ k ≤ A.rules.sup (fun r => r.word.length) ∧
        FrontAChain A p₀ a (s + k) q ∧
        A.StepStar (q, List.replicate (n - (s + k)) a ++ suffix) (qf, []))
    (hn : Fintype.card Q * A.rules.sup (fun r => r.word.length) ≤ n) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧ A.StepStar (p₀, List.replicate (n - d) a ++ suffix) (qf, []) := by
  let l := Fintype.card Q
  let m := A.rules.sup (fun r => r.word.length)
  have hchain_rec : ∀ N : ℕ, N ≤ l →
      ∃ (s : Fin (N + 1) → ℕ) (p : Fin (N + 1) → Q),
        (∀ i : Fin (N + 1), s i ≤ i.val * m) ∧
        (∀ i j : Fin (N + 1), i < j → s i < s j) ∧
        (∀ i : Fin (N + 1), FrontAChain A p₀ a (s i) (p i)) ∧
        (∀ i : Fin (N + 1), A.StepStar (p i, List.replicate (n - s i) a ++ suffix) (qf, [])) := by
    intro N
    induction N with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun _ => p₀, fun _ => by simp, fun i j hij => ?_,
        fun _ => frontAChain_zero A p₀ a, fun _ => by simpa using h0⟩
      omega
    | succ N ih =>
      intro hNl
      obtain ⟨s, p, hs_le, hs_inc, hfc, htail⟩ := ih (by omega)
      let last : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      obtain ⟨k, q, hk_pos, hk_le, hfc_q, htail_q⟩ :=
        hstep N (s last) (p last) (by omega) (hs_le last) (hfc last) (htail last)
      let s' : Fin (N + 2) → ℕ := fun i =>
        if h : i.val < N + 1 then s ⟨i.val, h⟩ else s last + k
      let p' : Fin (N + 2) → Q := fun i =>
        if h : i.val < N + 1 then p ⟨i.val, h⟩ else q
      refine ⟨s', p', ?_, ?_, ?_, ?_⟩
      · intro i
        dsimp only [s']
        split_ifs with hi
        · exact hs_le ⟨i.val, hi⟩
        · have hi_eq : i.val = N + 1 := by omega
          have hlast_le : s last ≤ N * m := hs_le last
          rw [hi_eq]; nlinarith
      · intro i j hij
        dsimp only [s']
        split_ifs with hi hj hj
        · exact hs_inc ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
        · have hile : (⟨i.val, hi⟩ : Fin (N + 1)) ≤ last := Nat.le_of_lt_succ hi
          rcases lt_or_eq_of_le hile with hlt | heq
          · have := hs_inc ⟨i.val, hi⟩ last hlt; omega
          · rw [heq]; omega
        · exfalso; omega
        · exfalso; omega
      · intro i
        dsimp only [s', p']
        split_ifs with hi
        · exact hfc ⟨i.val, hi⟩
        · exact hfc_q
      · intro i
        dsimp only [s', p']
        split_ifs with hi
        · exact htail ⟨i.val, hi⟩
        · exact htail_q
  obtain ⟨s, p, hs_le, hs_inc, hfc, htail⟩ := hchain_rec l (le_refl l)
  have hcard : Fintype.card Q < Fintype.card (Fin (l + 1)) := by simp [l]
  obtain ⟨i, j, hne, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt p hcard
  obtain ⟨i', j', hij, hpeq'⟩ : ∃ i' j' : Fin (l + 1), i' < j' ∧ p i' = p j' := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, hpeq⟩
    · exact ⟨j, i, hgt, hpeq.symm⟩
  have hsi_lt : s i' < s j' := hs_inc i' j' hij
  have hsj_le : s j' ≤ n := by
    have h1 : s j' ≤ j'.val * m := hs_le j'
    have h2 : j'.val ≤ l := Nat.lt_succ_iff.mp j'.isLt
    have h3 : j'.val * m ≤ l * m := Nat.mul_le_mul_right m h2
    dsimp only [l, m] at h1 h3
    omega
  let d := s j' - s i'
  refine ⟨d, by omega, by omega, ?_⟩
  have hrep : List.replicate (n - d) a ++ suffix =
      List.replicate (s i') a ++ (List.replicate (n - s j') a ++ suffix) := by
    rw [← List.append_assoc, ← List.replicate_add]
    congr 2
    omega
  rw [hrep]
  have h1 := hfc i' (List.replicate (n - s j') a ++ suffix)
  rw [hpeq'] at h1
  exact h1.trans (htail j')

/-! ### Master Binary Non-GRCOWJ Lemma, Lemma 2 (``), Lemma 8 (``) -/

/-- Master binary impossibility theorem for `GRCOWJFA`: any binary language containing all
`a^n b^n`, containing no word ending in `a`, and containing no `a^{n-d} b^n` (`1 ≤ d ≤ n`)
cannot belong to `GRCOWJ`. -/
theorem not_isGRCOWJ_of_binary_ab {L : Language BinSym}
    (hmem : ∀ n : ℕ, List.replicate n .a ++ List.replicate n .b ∈ L)
    (hno_end_a : ∀ w : List BinSym, w ++ [.a] ∉ L)
    (hno_mismatch : ∀ n d : ℕ, 1 ≤ d → d ≤ n →
      List.replicate (n - d) .a ++ List.replicate n .b ∉ L) :
    ¬ IsGRCOWJ L := by
  rw [isGRCOWJ_iff]
  rintro ⟨Q, hfin, A, hA⟩
  let l := Fintype.card Q
  let m := A.rules.sup (fun r => r.word.length)
  let n := (l + 1) * m + 1
  have hmem_n : List.replicate n .a ++ List.replicate n .b ∈ A.accepts := by
    rw [hA]; exact hmem n
  rw [GRCOWJFA.mem_accepts_iff] at hmem_n
  obtain ⟨qf, hqf, hstar0⟩ := hmem_n
  have hrule_le : ∀ r ∈ A.rules, r.word.length ≤ m := fun r hr =>
    Finset.le_sup (f := fun r : JumpingRule BinSym Q => r.word.length) hr
  have hstep_one : ∀ (t s : ℕ) (p : Q), t < l → s ≤ t * m → FrontAChain A A.start .a s p →
      A.StepStar (p, List.replicate (n - s) .a ++ List.replicate n .b) (qf, []) →
      ∃ (k : ℕ) (q : Q), 1 ≤ k ∧ k ≤ m ∧ FrontAChain A A.start .a (s + k) q ∧
        A.StepStar (q, List.replicate (n - (s + k)) .a ++ List.replicate n .b) (qf, []) := by
    intro t s p htl hsm hchain htail
    have hrem_gt_m : m < n - s := by
      have h1 : t * m + m ≤ l * m := by nlinarith
      have h2 : (l + 1) * m = l * m + m := by ring
      dsimp only [n]; omega
    generalize hc0 : (p, List.replicate (n - s) BinSym.a ++ List.replicate n .b) = c₀ at htail
    cases htail using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rcases Prod.mk.inj hc0 with ⟨_, hnil⟩
      have hlen := congrArg List.length hnil
      simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
      omega
    | @head _ c' hstep hrest =>
      rw [← hc0] at hstep
      generalize hc1 : (p, List.replicate (n - s) BinSym.a ++ List.replicate n .b) = c₁ at hstep
      cases hstep with
      | @jump p' q u x v hr hnear =>
        rcases Prod.mk.inj hc1 with ⟨rfl, heq⟩
        have hx_ne : x ≠ [] := A.nonempty_word _ hr
        have hx_pos : 1 ≤ x.length := List.length_pos_of_ne_nil hx_ne
        have hx_le : x.length ≤ m := hrule_le _ hr
        by_cases hu_nil : u = []
        · subst hu_nil
          simp only [List.nil_append, List.append_nil] at heq hrest
          have hx_len_le : x.length ≤ n - s := by omega
          have hx_rep : x = List.replicate x.length .a :=
            replicate_split_of_prefix heq.symm hx_len_le
          have hv_eq : v = List.replicate (n - (s + x.length)) .a ++ List.replicate n .b := by
            have hdrop := congrArg (List.drop x.length) heq.symm
            rw [List.drop_left, List.drop_append_of_le_length (by simp; omega),
              List.drop_replicate] at hdrop
            simpa only [Nat.sub_sub] using hdrop
          refine ⟨x.length, q, hx_pos, hx_le,
            frontAChain_step hchain (hx_rep ▸ hr), by rwa [← hv_eq]⟩
        · exfalso
          cases hlast : u.getLast hu_nil with
          | a =>
            have hu_eq : u = u.dropLast ++ [.a] := by
              rw [← hlast]; exact (List.dropLast_append_getLast hu_nil).symm
            have hstep_prep : A.Step (p, x ++ (v ++ u)) (q, v ++ u) := A.step_prepend hr
            have hacc_bad : List.replicate s .a ++ x ++ v ++ u.dropLast ++ [.a] ∈ A.accepts := by
              rw [GRCOWJFA.mem_accepts_iff]
              refine ⟨qf, hqf, ?_⟩
              have hpath :=
                (hchain (x ++ (v ++ u))).trans (Relation.ReflTransGen.head hstep_prep hrest)
              have hword : List.replicate s .a ++ x ++ v ++ u.dropLast ++ [.a] =
                  List.replicate s .a ++ (x ++ (v ++ u)) := by
                conv_rhs => rw [hu_eq]
                simp only [List.append_assoc]
              rwa [hword]
            rw [hA] at hacc_bad
            exact hno_end_a (List.replicate s .a ++ x ++ v ++ u.dropLast) hacc_bad
          | b =>
            have hu_gt : n - s < u.length := by
              by_contra hle
              push Not at hle
              have hidx : u.length - 1 < u.length :=
                Nat.sub_lt (List.length_pos_of_ne_nil hu_nil) Nat.one_pos
              have hget : (u ++ x ++ v)[u.length - 1]? =
                  (List.replicate (n - s) .a ++ List.replicate n .b)[u.length - 1]? := by
                rw [← heq]
              rw [List.append_assoc, List.getElem?_append_left hidx,
                List.getElem?_eq_getElem hidx,
                List.getElem?_append_left (by simp; omega),
                List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate] at hget
              have hget_last : u[u.length - 1]'hidx = u.getLast hu_nil :=
                (List.getLast_eq_getElem hu_nil).symm
              rw [hget_last, hlast] at hget
              cases hget
            have hx_all_b : ∀ z ∈ x, z = .b := by
              intro z hz
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
              have hget : (u ++ x ++ v)[u.length + i]? =
                  (List.replicate (n - s) .a ++ List.replicate n .b)[u.length + i]? := by
                rw [← heq]
              have hl : (u ++ x ++ v)[u.length + i]? = some x[i] := by
                rw [List.append_assoc, List.getElem?_append_right (by omega)]
                simp only [Nat.add_sub_cancel_left]
                rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
              have hlen_tot : u.length + i <
                  (List.replicate (n - s) BinSym.a ++ List.replicate n BinSym.b).length := by
                have := congrArg List.length heq
                simp only [List.length_append] at this ⊢
                omega
              have hrb : u.length + i - (n - s) < n := by
                simp only [List.length_append, List.length_replicate] at hlen_tot
                omega
              rw [hl, List.getElem?_append_right (by simp; omega),
                List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate] at hget
              exact Option.some.inj hget
            have hx_rep_b : x = List.replicate x.length .b :=
              List.eq_replicate_iff.mpr ⟨rfl, hx_all_b⟩
            have hu_eq_b : u = u.dropLast ++ [.b] := by
              rw [← hlast]; exact (List.dropLast_append_getLast hu_nil).symm
            rcases Nat.eq_or_lt_of_le hx_pos with hx1 | hx2
            · have hx_b : x = [.b] := by rw [hx_rep_b, ← hx1]; rfl
              apply (rightNearest_iff.mp hnear).1 [.b]
              · rw [GRCOWJFA.mem_activeWords_iff]
                exact ⟨q, hx_b ▸ hr⟩
              · exact singleton_infix_iff_ng.mpr (by rw [hu_eq_b]; simp)
            · obtain ⟨d, hd⟩ : ∃ d, x.length = d + 2 := ⟨x.length - 2, by omega⟩
              have hx_split : x = List.replicate (d + 1) .b ++ [.b] := by
                rw [hx_rep_b, hd, List.replicate_succ']
              apply (rightNearest_iff.mp hnear).2 u.dropLast [.b] (List.replicate (d + 1) .b) [.b]
                (by simp) (by simp) hu_eq_b hx_split
              rw [hx_rep_b, hd]; simp [List.replicate_succ]
  have hn_ge : l * m ≤ n := by dsimp only [n]; nlinarith
  obtain ⟨d, hd1, hdn, hstar_d⟩ :=
    exists_pumped_down_of_front_a_steps A A.start .a (List.replicate n .b) qf n hstar0 hstep_one
      hn_ge
  have hmem_d : List.replicate (n - d) .a ++ List.replicate n .b ∈ L := by
    rw [← hA, GRCOWJFA.mem_accepts_iff]
    exact ⟨qf, hqf, hstar_d⟩
  exact hno_mismatch n d hd1 hdn hmem_d

/-- **Lemma 2 (``)**: The Dyck language `D` is not in `GRCOWJ`. -/
theorem dyckLang_not_isGRCOWJ : ¬ IsGRCOWJ dyckLang := by
  have hab : (BinSym.a == BinSym.b) = false := rfl
  have hba : (BinSym.b == BinSym.a) = false := rfl
  apply not_isGRCOWJ_of_binary_ab
  · intro n
    rw [mem_dyckLang_iff]
    refine ⟨by simp [List.count_replicate, hab, hba], fun i => ?_⟩
    by_cases hi : i ≤ n
    · rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
        List.count_replicate, List.count_replicate]
      simp [hab]
    · rw [List.take_append, List.take_of_length_le (by simp; omega), List.take_replicate,
        List.count_append, List.count_append, List.count_replicate, List.count_replicate,
        List.count_replicate, List.count_replicate]
      simp only [beq_self_eq_true, ↓reduceIte, hab, hba, Bool.false_eq_true]
      omega
  · intro w hw
    rw [mem_dyckLang_iff] at hw
    have hpre := hw.2 w.length
    rw [List.take_left] at hpre
    have htot := hw.1
    simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte,
      hab, Bool.false_eq_true] at htot
    omega
  · intro n d hd1 hdn hw
    rw [mem_dyckLang_iff] at hw
    have htot := hw.1
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
      hab, hba, Bool.false_eq_true] at htot
    omega

/-- The classical context-free language `{a^n b^n | n ≥ 0}` of Lemma 8 (``). -/
def anbnLang : Language BinSym :=
  {w : List BinSym | ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b}

/-- Membership characterization for `anbnLang`. -/
theorem mem_anbnLang_iff {w : List BinSym} :
    w ∈ anbnLang ↔ ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b :=
  Iff.rfl

/-- **Lemma 8 (``)**: The language `{a^n b^n | n ≥ 0}` is not in `GRCOWJ`. -/
theorem anbnLang_not_isGRCOWJ : ¬ IsGRCOWJ anbnLang := by
  have hab : (BinSym.a == BinSym.b) = false := rfl
  have hba : (BinSym.b == BinSym.a) = false := rfl
  apply not_isGRCOWJ_of_binary_ab
  · intro n; exact ⟨n, rfl⟩
  · rintro w ⟨n, hEq⟩
    cases n with
    | zero =>
      have := congrArg List.length hEq; simp at this
    | succ k =>
      have hlast := congrArg (fun z => z.reverse.head?) hEq
      rw [List.reverse_append, List.reverse_append, List.reverse_replicate,
        List.replicate_succ] at hlast
      simp at hlast
  · rintro n d hd1 hdn ⟨k, hEq⟩
    have hca := congrArg (List.count BinSym.a) hEq
    have hcb := congrArg (List.count BinSym.b) hEq
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
      hab, hba, Bool.false_eq_true] at hca hcb
    omega

/-- **Proposition 1 (right)**: `GRLOWJ ⊈ GRCOWJ` for every finite alphabet of size at least `2`. -/
theorem GRLOWJ_not_subset_GRCOWJ {α : Type u} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    ¬ GRLOWJ α ⊆ GRCOWJ α := by
  intro hsub
  obtain ⟨f⟩ := exists_embedding_binSym hcard
  have hgrl : Language.map f dyckLang ∈ GRLOWJ α :=
    mem_GRLOWJ.mpr (isGRLOWJ_map f dyckLang_isGRLOWJ)
  exact dyckLang_not_isGRCOWJ ((isGRCOWJ_map_iff f).mp (mem_GRCOWJ.mp (hsub hgrl)))

/-- **Proposition 1 (left)**: `GLLOWJ ⊈ GLCOWJ` for every finite alphabet of size at least `2`. -/
theorem GLLOWJ_not_subset_GLCOWJ {α : Type u} [Fintype α] (hcard : 2 ≤ Fintype.card α) :
    ¬ GLLOWJ α ⊆ GLCOWJ α := by
  intro hsub
  apply GRLOWJ_not_subset_GRCOWJ hcard
  intro L hL
  have hLrev : L.reverse ∈ GLLOWJ α :=
    mem_GLLOWJ.mpr (isGLLOWJ_reverse_iff.mpr (mem_GRLOWJ.mp hL))
  exact mem_GRCOWJ.mpr (isGLCOWJ_reverse_iff.mp (mem_GLCOWJ.mp (hsub hLrev)))

/-! ### Master Ternary End-Marker Non-GRCOWJ Lemma -/

/-- Master ternary end-marker impossibility theorem for `GRCOWJFA`: any language `L` over
`{a, b, c}` such that every word in `L` ends with `c`, every word in `L` has equal counts of
`a` and `b`, and for every `n` there is a `c`-free word `y` with `a^n y c ∈ L`, is not in
`GRCOWJ`. -/
theorem not_isGRCOWJ_of_ternary_end_c {L : Language TriSym}
    (hend_c : ∀ w ∈ L, ∃ w', w = w' ++ [.c])
    (hcount : ∀ w ∈ L, w.count .a = w.count .b)
    (hex : ∀ n : ℕ, ∃ y : List TriSym, (∀ z ∈ y, z ≠ .c) ∧
      List.replicate n .a ++ y ++ [.c] ∈ L) :
    ¬ IsGRCOWJ L := by
  rw [isGRCOWJ_iff]
  rintro ⟨Q, hfin, A, hA⟩
  let l := Fintype.card Q
  let m := A.rules.sup (fun r => r.word.length)
  let n := (l + 1) * m + 1
  obtain ⟨y, hy_noc, hmem_n⟩ := hex n
  have hmem_acc : List.replicate n .a ++ (y ++ [.c]) ∈ A.accepts := by
    rw [hA, ← List.append_assoc]; exact hmem_n
  rw [GRCOWJFA.mem_accepts_iff] at hmem_acc
  obtain ⟨qf, hqf, hstar0⟩ := hmem_acc
  have hrule_le : ∀ r ∈ A.rules, r.word.length ≤ m := fun r hr =>
    Finset.le_sup (f := fun r : JumpingRule TriSym Q => r.word.length) hr
  have hstep_one : ∀ (t s : ℕ) (p : Q), t < l → s ≤ t * m → FrontAChain A A.start .a s p →
      A.StepStar (p, List.replicate (n - s) .a ++ (y ++ [.c])) (qf, []) →
      ∃ (k : ℕ) (q : Q), 1 ≤ k ∧ k ≤ m ∧ FrontAChain A A.start .a (s + k) q ∧
        A.StepStar (q, List.replicate (n - (s + k)) .a ++ (y ++ [.c])) (qf, []) := by
    intro t s p htl hsm hchain htail
    have hrem_gt_m : m < n - s := by
      have h1 : t * m + m ≤ l * m := by nlinarith
      have h2 : (l + 1) * m = l * m + m := by ring
      dsimp only [n]; omega
    generalize hc0 : (p, List.replicate (n - s) TriSym.a ++ (y ++ [.c])) = c₀ at htail
    cases htail using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rcases Prod.mk.inj hc0 with ⟨_, hnil⟩
      have hlen := congrArg List.length hnil
      simp only [List.length_append, List.length_replicate, List.length_singleton,
        List.length_nil] at hlen
      omega
    | @head _ c' hstep hrest =>
      rw [← hc0] at hstep
      generalize hc1 : (p, List.replicate (n - s) TriSym.a ++ (y ++ [.c])) = c₁ at hstep
      cases hstep with
      | @jump p' q u x v hr _ =>
        rcases Prod.mk.inj hc1 with ⟨rfl, heq⟩
        have hx_ne : x ≠ [] := A.nonempty_word _ hr
        have hx_pos : 1 ≤ x.length := List.length_pos_of_ne_nil hx_ne
        have hx_le : x.length ≤ m := hrule_le _ hr
        by_cases hu_nil : u = []
        · subst hu_nil
          simp only [List.nil_append, List.append_nil] at heq hrest
          have hx_len_le : x.length ≤ n - s := by omega
          have hx_rep : x = List.replicate x.length .a :=
            replicate_split_of_prefix heq.symm hx_len_le
          have hv_eq : v = List.replicate (n - (s + x.length)) .a ++ (y ++ [.c]) := by
            have hdrop := congrArg (List.drop x.length) heq.symm
            rw [List.drop_left, List.drop_append_of_le_length (by simp; omega),
              List.drop_replicate] at hdrop
            simpa only [Nat.sub_sub] using hdrop
          refine ⟨x.length, q, hx_pos, hx_le,
            frontAChain_step hchain (hx_rep ▸ hr), by rwa [← hv_eq]⟩
        · exfalso
          -- `u` is a nonempty prefix strictly shorter than `a^{n-s} ++ y ++ [c]`,
          -- so `u` lies inside `a^{n-s} ++ y` and hence contains no `c`.
          have hu_lt : u.length < (List.replicate (n - s) TriSym.a ++ y).length + 1 := by
            have hlen := congrArg List.length heq
            simp only [List.length_append, List.length_singleton] at hlen ⊢
            omega
          have hu_le : u.length ≤ (List.replicate (n - s) TriSym.a ++ y).length := by omega
          have hu_noc : ∀ z ∈ u, z ≠ .c := by
            intro z hz
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
            have hget : (u ++ x ++ v)[i]? =
                ((List.replicate (n - s) TriSym.a ++ y) ++ [.c])[i]? := by
              rw [← heq, List.append_assoc]
            rw [List.append_assoc, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
              List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)] at hget
            have hmem_ay : u[i] ∈ List.replicate (n - s) TriSym.a ++ y := by
              rw [Option.some.inj hget]
              exact List.getElem_mem (by omega)
            rcases List.mem_append.mp hmem_ay with ha | hy
            · rw [(List.mem_replicate.mp ha).2]; decide
            · exact hy_noc _ hy
          have hstep_prep : A.Step (p, x ++ (v ++ u)) (q, v ++ u) := A.step_prepend hr
          have hacc_bad : List.replicate s .a ++ (x ++ (v ++ u)) ∈ L := by
            rw [← hA, GRCOWJFA.mem_accepts_iff]
            exact ⟨qf, hqf,
              (hchain (x ++ (v ++ u))).trans (Relation.ReflTransGen.head hstep_prep hrest)⟩
          obtain ⟨w', hw'⟩ := hend_c _ hacc_bad
          have hlast_ne : u.getLast hu_nil ≠ .c := hu_noc _ (List.getLast_mem hu_nil)
          have hlast_eq : u.getLast hu_nil = .c := by
            have h1 := congrArg (fun z => z.reverse.head?) hw'
            have hu_split : u = u.dropLast ++ [u.getLast hu_nil] :=
              (List.dropLast_append_getLast hu_nil).symm
            rw [hu_split] at h1
            simp only [List.reverse_append, List.reverse_singleton,
              List.cons_append, List.head?_cons, Option.some.injEq] at h1
            exact h1
          exact hlast_ne hlast_eq
  have hn_ge : l * m ≤ n := by dsimp only [n]; nlinarith
  obtain ⟨d, hd1, hdn, hstar_d⟩ :=
    exists_pumped_down_of_front_a_steps A A.start .a (y ++ [.c]) qf n hstar0 hstep_one hn_ge
  have hmem_d : List.replicate (n - d) .a ++ (y ++ [.c]) ∈ L := by
    rw [← hA, GRCOWJFA.mem_accepts_iff]
    exact ⟨qf, hqf, hstar_d⟩
  have hc1 := hcount _ hmem_n
  have hc2 := hcount _ hmem_d
  have hab : (TriSym.a == TriSym.b) = false := rfl
  have hca : (TriSym.c == TriSym.a) = false := rfl
  have hcb : (TriSym.c == TriSym.b) = false := rfl
  simp only [List.count_append, List.count_replicate, List.count_singleton, beq_self_eq_true,
    ↓reduceIte, hab, hca, hcb, Bool.false_eq_true] at hc1 hc2
  omega

/-! ### Example 6 (``), Lemma 5 (``), and Proposition 3 -/

/-- States for Example 6 (``). -/
inductive LcState
  /-- Initial state `q₀`. -/
  | q0
  /-- Accepting state `q₁`. -/
  | q1
  /-- Dead state `q₂`. -/
  | q2
  deriving DecidableEq, Repr

/-- `Fintype` instance for `LcState`. -/
instance : Fintype LcState where
  elems := {.q0, .q1, .q2}
  complete x := by cases x <;> simp

private def lcRules : Finset (JumpingRule TriSym LcState) :=
  {⟨.q2, [.a], .q0⟩, ⟨.q2, [.b], .q0⟩, ⟨.q1, [.c], .q0⟩, ⟨.q1, [.b, .a], .q1⟩}

/-- The `GLCOWJFA` of Example 6 (``). -/
def lcGLCOWJFA : GLCOWJFA TriSym LcState where
  start := .q0
  accept := {.q1}
  rules := lcRules
  nonempty_word r hr := by
    simp only [lcRules, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  deterministic p x q₁ q₂ h₁ h₂ := by
    simp only [lcRules, Finset.mem_insert, Finset.mem_singleton, JumpingRule.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h₂ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp_all

/-- The language `L_c = L_{GLC}(lcGLCOWJFA)` of Example 6 (``). -/
def lcLang : Language TriSym := lcGLCOWJFA.accepts

/-- `L_c ∈ GLCOWJ` (Example 6, ``). -/
theorem lcLang_isGLCOWJ : IsGLCOWJ lcLang := by
  rw [isGLCOWJ_iff]
  exact ⟨LcState, inferInstance, lcGLCOWJFA, rfl⟩

/-- **Example 6 (``, bullet 1)**: Every word in `L_c` ends with `c`. -/
theorem lcLang_ends_with_c {w : List TriSym} (hw : w ∈ lcLang) : ∃ w', w = w' ++ [.c] := by
  rw [lcLang, GLCOWJFA.mem_accepts_iff] at hw
  obtain ⟨qf, hqf, hs⟩ := hw
  have hqf_eq : qf = .q1 := hqf
  subst hqf_eq
  have hinv : ∀ c : List TriSym × LcState, lcGLCOWJFA.StepStar ([], .q1) c →
      c.2 = .q1 ∨ (c.2 = .q0 ∧ ∃ w', c.1 = w' ++ [.c]) := by
    intro c hstar
    induction hstar with
    | refl => exact Or.inl rfl
    | @tail b c _ hst ih =>
      cases hst with
      | @jump q p v x u hr hnear =>
        dsimp only at ih ⊢
        simp only [lcGLCOWJFA, lcRules, Finset.mem_insert, Finset.mem_singleton,
          JumpingRule.mk.injEq] at hr
        rcases ih with hq1 | ⟨hq0, _⟩
        · subst hq1
          rcases hr with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> try cases h1
          · have hu_nil : u = [] := by
              cases u with
              | nil => rfl
              | cons d ds =>
                exfalso
                apply (leftNearest_iff.mp hnear).1 [d]
                · rw [GLCOWJFA.mem_activeWords_iff]
                  cases d with
                  | a => exact ⟨.q2, by simp [lcGLCOWJFA, lcRules]⟩
                  | b => exact ⟨.q2, by simp [lcGLCOWJFA, lcRules]⟩
                  | c => exact ⟨.q1, by simp [lcGLCOWJFA, lcRules]⟩
                · exact singleton_infix_iff_ng.mpr List.mem_cons_self
            subst hu_nil
            exact Or.inr ⟨rfl, v, by simp⟩
          · exact Or.inl rfl
        · subst hq0
          rcases hr with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> cases h1
  rcases hinv _ hs with hbad | ⟨_, hw'⟩
  · cases hbad
  · exact hw'

private lemma not_ba_infix_replicate_ab (k l : ℕ) :
    ¬ [TriSym.b, TriSym.a] <:+: (List.replicate k TriSym.a ++ List.replicate l TriSym.b) := by
  rintro ⟨s, t, hst⟩
  have hi : s.length < (List.replicate k TriSym.a ++ List.replicate l TriSym.b).length := by
    have := congrArg List.length hst
    simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at this ⊢
    omega
  have hi1 : s.length + 1 < k + l := by
    have := congrArg List.length hst
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at this
    omega
  have hget0 : (List.replicate k TriSym.a ++ List.replicate l TriSym.b)[s.length]? = some .b := by
    rw [← hst, List.append_assoc, List.getElem?_append_right (le_refl _)]
    simp
  have hget1 :
      (List.replicate k TriSym.a ++ List.replicate l TriSym.b)[s.length + 1]? = some .a := by
    rw [← hst, List.append_assoc, List.getElem?_append_right (by omega)]
    have : s.length + 1 - s.length = 1 := by omega
    rw [this]
    simp
  by_cases hsk : s.length < k
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      List.getElem_replicate] at hget0
    cases hget0
  · rw [List.getElem?_append_right (by simp; omega),
      List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate] at hget1
    cases hget1

private lemma leftNearest_lc_ba (k l : ℕ) :
    LeftNearest (lcGLCOWJFA.activeWords .q1)
      (List.replicate k TriSym.a ++ List.replicate l TriSym.b) [.b, .a] := by
  rw [leftNearest_iff]
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [GLCOWJFA.mem_activeWords_iff] at hw
    obtain ⟨_, hr⟩ := hw
    simp only [lcGLCOWJFA, lcRules, Finset.mem_insert, Finset.mem_singleton,
      JumpingRule.mk.injEq] at hr
    rcases hr with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, rfl, _⟩ <;> try cases h1
    exact not_ba_infix_replicate_ab k l
  · intro u₁ u₂ x₁ x₂ hu₁ hx₂ _ hx heq
    cases x₂ with
    | nil => exact hx₂ rfl
    | cons ch cs =>
      cases cs with
      | nil =>
        have hlen := congrArg List.length heq
        have hu₁_pos : 0 < u₁.length := List.length_pos_of_ne_nil hu₁
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        have hu₁_len : u₁.length = 1 := by omega
        obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hu₁_len
        simp only [List.singleton_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl, _⟩
        have hlast := congrArg (fun z => z.reverse.head?) hx
        simp [List.reverse_append] at hlast
      | cons c₂ cs₂ =>
        have hlen := congrArg List.length heq
        have hu₁_pos : 0 < u₁.length := List.length_pos_of_ne_nil hu₁
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega

/-- **Example 6 (``, bullet 2)**: `a^n b^n a^n b^n c ∈ L_c` for all `n ≥ 0`. -/
theorem anbnanbnc_mem_lcLang (n : ℕ) :
    List.replicate n .a ++ List.replicate n .b ++
      List.replicate n .a ++ List.replicate n .b ++ [.c] ∈ lcLang := by
  rw [lcLang, GLCOWJFA.mem_accepts_iff]
  refine ⟨.q1, by simp [lcGLCOWJFA], ?_⟩
  have h0 : lcGLCOWJFA.Step
      (List.replicate n .a ++ List.replicate n .b ++ List.replicate n .a ++ List.replicate n .b,
        .q1)
      (List.replicate n .a ++ List.replicate n .b ++ List.replicate n .a ++ List.replicate n .b ++
        [.c], .q0) := by
    simpa only [List.nil_append, List.append_nil] using
      lcGLCOWJFA.step_append (p := .q0) (q := .q1) (x := [.c])
        (y := List.replicate n .a ++ List.replicate n .b ++ List.replicate n .a ++
          List.replicate n .b) (by simp [lcGLCOWJFA, lcRules])
  have hloop : ∀ k : ℕ, lcGLCOWJFA.StepStar
      ([], .q1)
      (List.replicate k .a ++ List.replicate k .b ++ List.replicate k .a ++ List.replicate k .b,
        .q1) := by
    intro k
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      have hsrc1 : List.replicate (k + 1) TriSym.a ++ List.replicate (k + 1) TriSym.b ++
          List.replicate (k + 1) TriSym.a ++ List.replicate (k + 1) TriSym.b =
          (List.replicate (k + 1) TriSym.a ++ List.replicate k TriSym.b) ++ [TriSym.b, TriSym.a] ++
            (List.replicate k TriSym.a ++ List.replicate (k + 1) TriSym.b) := by
        rw [List.replicate_succ' (n := k) (a := TriSym.b),
          List.replicate_succ (n := k) (a := TriSym.a)]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hst1 : lcGLCOWJFA.Step
          ((List.replicate k .a ++ List.replicate (k + 1) .b) ++
            (List.replicate (k + 1) .a ++ List.replicate k .b), .q1)
          ((List.replicate (k + 1) .a ++ List.replicate k .b) ++ [.b, .a] ++
            (List.replicate k .a ++ List.replicate (k + 1) .b), .q1) :=
        GLCOWJFA.Step.jump (by simp [lcGLCOWJFA, lcRules]) (leftNearest_lc_ba k (k + 1))
      have hmid : (List.replicate k TriSym.a ++ List.replicate (k + 1) TriSym.b) ++
          (List.replicate (k + 1) TriSym.a ++ List.replicate k TriSym.b) =
          (List.replicate k TriSym.a ++ List.replicate k TriSym.b) ++ [TriSym.b, TriSym.a] ++
            (List.replicate k TriSym.a ++ List.replicate k TriSym.b) := by
        rw [List.replicate_succ' (n := k) (a := TriSym.b),
          List.replicate_succ (n := k) (a := TriSym.a)]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hst2 : lcGLCOWJFA.Step
          ((List.replicate k .a ++ List.replicate k .b) ++
            (List.replicate k .a ++ List.replicate k .b), .q1)
          ((List.replicate k .a ++ List.replicate k .b) ++ [.b, .a] ++
            (List.replicate k .a ++ List.replicate k .b), .q1) :=
        GLCOWJFA.Step.jump (by simp [lcGLCOWJFA, lcRules]) (leftNearest_lc_ba k k)
      rw [hsrc1]
      rw [hmid] at hst1
      have hdst : (List.replicate k TriSym.a ++ List.replicate k TriSym.b) ++
          (List.replicate k TriSym.a ++ List.replicate k TriSym.b) =
          List.replicate k TriSym.a ++ List.replicate k TriSym.b ++
            List.replicate k TriSym.a ++ List.replicate k TriSym.b := by
        simp only [List.append_assoc]
      rw [hdst] at hst2
      exact (ih.tail hst2).tail hst1
  exact (hloop n).tail h0

/-- **Example 6 (``, bullet 3)**: Every word in `L_c` has `|w|_a = |w|_b`. -/
theorem lcLang_count_a_eq_b {w : List TriSym} (hw : w ∈ lcLang) :
    w.count .a = w.count .b := by
  have hab : (TriSym.a == TriSym.b) = false := rfl
  have hba : (TriSym.b == TriSym.a) = false := rfl
  have hca : (TriSym.c == TriSym.a) = false := rfl
  have hcb : (TriSym.c == TriSym.b) = false := rfl
  rw [lcLang, GLCOWJFA.mem_accepts_iff] at hw
  obtain ⟨qf, hqf, hs⟩ := hw
  have hqf_eq : qf = .q1 := hqf
  subst hqf_eq
  have hinv : ∀ c : List TriSym × LcState, lcGLCOWJFA.StepStar ([], .q1) c →
      c.2 ≠ .q2 ∧ c.1.count .a = c.1.count .b := by
    intro c hstar
    induction hstar with
    | refl => exact ⟨by decide, rfl⟩
    | @tail b c _ hst ih =>
      cases hst with
      | @jump q p v x u hr _ =>
        dsimp only at ih ⊢
        simp only [lcGLCOWJFA, lcRules, Finset.mem_insert, Finset.mem_singleton,
          JumpingRule.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl ih.1
        · exact absurd rfl ih.1
        · refine ⟨by decide, ?_⟩
          simp only [List.count_append, List.count_singleton, hca, hcb, Bool.false_eq_true,
            ↓reduceIte] at ih ⊢
          omega
        · refine ⟨by decide, ?_⟩
          simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
            ↓reduceIte, hab, hba, Bool.false_eq_true] at ih ⊢
          omega
  exact (hinv _ hs).2

/-- **Lemma 5 (``)**: The language `L_c` of Example 6 is not in `GRCOWJ`. -/
theorem lcLang_not_isGRCOWJ : ¬ IsGRCOWJ lcLang := by
  apply not_isGRCOWJ_of_ternary_end_c
  · intro w hw; exact lcLang_ends_with_c hw
  · intro w hw; exact lcLang_count_a_eq_b hw
  · intro n
    refine ⟨List.replicate n .b ++ List.replicate n .a ++ List.replicate n .b, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_append, List.mem_replicate] at hz
      rcases hz with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide
    · simpa only [List.append_assoc] using anbnanbnc_mem_lcLang n

/-- **Proposition 3**: The language classes `GRCOWJ` and `GLCOWJ` are incomparable over every
finite alphabet of size at least `3`. -/
theorem GRCOWJ_GLCOWJ_incomparable {α : Type u} [Fintype α] (hcard : 3 ≤ Fintype.card α) :
    ¬ GRCOWJ α ⊆ GLCOWJ α ∧ ¬ GLCOWJ α ⊆ GRCOWJ α := by
  obtain ⟨f⟩ := exists_embedding_triSym hcard
  have hglc_not_grc : ¬ GLCOWJ α ⊆ GRCOWJ α := by
    intro hsub
    have hmem : Language.map f lcLang ∈ GLCOWJ α :=
      mem_GLCOWJ.mpr ((isGLCOWJ_map_iff f).mpr lcLang_isGLCOWJ)
    exact lcLang_not_isGRCOWJ ((isGRCOWJ_map_iff f).mp (mem_GRCOWJ.mp (hsub hmem)))
  have hgrc_not_glc : ¬ GRCOWJ α ⊆ GLCOWJ α := by
    intro hsub
    apply hglc_not_grc
    intro L hL
    have hLrev : L.reverse ∈ GRCOWJ α :=
      mem_GRCOWJ.mpr (isGRCOWJ_reverse_iff.mpr (mem_GLCOWJ.mp hL))
    exact mem_GRCOWJ.mpr (isGLCOWJ_reverse_iff.mp (mem_GLCOWJ.mp (hsub hLrev)))
  exact ⟨hgrc_not_glc, hglc_not_grc⟩

end Papers.arxiv_2106_03852
