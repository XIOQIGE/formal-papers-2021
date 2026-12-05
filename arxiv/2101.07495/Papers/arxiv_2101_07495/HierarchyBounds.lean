module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.CharacterizationDA

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Fine Length Hierarchy in `P(DA)` (`arXiv:2101.07495`, Section 5.2)

Under standard Lean axioms, this module formalizes Section 5.2 ("Strict hierarchy") of
Grosshans–Mckenzie–Segoufin (`arXiv:2101.07495`):

* Ordered `k`-tuples `OrderedKTuple n k`, first-`k`-ones predicate `HasFirstKOnes`, slice languages
  `kSetLang` (`K_{n, S_n}`), and diagonal languages `kSetSeqLang` (`L_Δ`).
* **Proposition 5.3 (`\label{prop-upper-bound}`, `prop_upper_bound`)**: for every `k > 0`, there is
  a finite monoid `M_k ∈ DA_k` (`daParamVariety k`) such that for every `n : ℕ` and every `k`-set
  `S_n` over `n`, `K_{n, S_n}` is decided on `{0, 1}^n` by a program over `M_k` of length at most
  `4 * n ^ k`.
* **Claim 5.4 (`\label{claim-monoid-fixed}`)**:
  * Boundary counterexample at `n = 0, l ≥ 1`: `not_claim_monoid_fixed_at_zero` shows that at
    `i = 1, n = 0, l = 1` (`0 < i`), programs of length `≤ 1` over a `1`-element monoid recognize
    `2` languages in `{0, 1}^0`, whereas `i^{i^2} 2^i (n · i^2)^l = 0` (padding `< l` instructions
    to exact length `l` in lines 2515–2518 requires at least one input variable `n ≥ 1`).
  * Sharp repairs `claim_monoid_fixed` (for `0 < n ∨ l = 0`) and `claim_monoid_fixed_all_n`
    (replacing `n` by `max n 1` for all `n, l : ℕ`).
* **Proposition 5.5 (`strict_hierarchy_da` & `strict_hierarchy_daParamVariety`)**:
  `∀ k : ℕ, P(DA, n^k) ⊂ P(DA, n^{k + 1})`, and more precisely, for all `k, d : ℕ` with
  `d ≤ max (k - 1) 0` (`d ≤ k - 1`), `P(DA_k, n^d) ⊂ P(DA_k, n^{d + 1})`.
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib Cslib Cslib.BranchingPrograms

/-! ### 1. Ordered `k`-Tuples over `[n]`, `K_{n, S_n}`, and `L_Δ` -/

/-- An ordered `k`-tuple of `k` distinct elements of `Fin n` (`0 ≤ t 0 < t 1 < ⋯ < t (k - 1) < n`,
Section 5.2, p. 22). -/
@[expose]
def OrderedKTuple (n k : ℕ) : Type :=
  {t : Fin k → Fin n // StrictMono t}

noncomputable instance instFiniteOrderedKTuple (n k : ℕ) : Finite (OrderedKTuple n k) :=
  have _ : Finite (Fin k → Fin n) := Finite.of_fintype (Fin k → Fin n)
  Subtype.finite

noncomputable instance instFintypeOrderedKTuple (n k : ℕ) : Fintype (OrderedKTuple n k) :=
  Fintype.ofFinite _

/-- `HasFirstKOnesFrom i x t` holds when `t : OrderedKTuple n r` is the exact ordered `r`-tuple of
the first `r` occurrences of `true` (`1`) in `x : Fin n → Bool` at positions `≥ i`
(Section 5.2, p. 23). -/
@[expose]
def HasFirstKOnesFrom {n r : ℕ} (i : ℕ) (x : Fin n → Bool) (t : OrderedKTuple n r) : Prop :=
  (∀ q : Fin r, i ≤ (t.1 q).val ∧ x (t.1 q) = true) ∧
  (∀ q : Fin r, ∀ j : Fin n, i ≤ j.val → j < t.1 q → x j = true →
    ∃ q' : Fin r, q' < q ∧ t.1 q' = j)

/-- `HasFirstKOnes x t` holds when `t : OrderedKTuple n k` is the ordered `k`-tuple of the first `k`
occurrences of `true` (`1`) in `x : Fin n → Bool` (Section 5.2, p. 22). -/
@[expose]
def HasFirstKOnes {n k : ℕ} (x : Fin n → Bool) (t : OrderedKTuple n k) : Prop :=
  HasFirstKOnesFrom 0 x t

theorem hasFirstKOnes_unique {n r : ℕ} {i : ℕ} {x : Fin n → Bool} {t₁ t₂ : OrderedKTuple n r}
    (h₁ : HasFirstKOnesFrom i x t₁) (h₂ : HasFirstKOnesFrom i x t₂) : t₁ = t₂ := by
  apply Subtype.ext
  funext q
  have hrec : ∀ (m : ℕ) (hm : m < r), t₁.1 ⟨m, hm⟩ = t₂.1 ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let qm : Fin r := ⟨m, hm⟩
      rcases lt_trichotomy (t₁.1 qm) (t₂.1 qm) with hlt | heq | hgt
      · obtain ⟨q', hq'_lt, hq'_eq⟩ :=
          h₂.2 qm (t₁.1 qm) (h₁.1 qm).1 hlt (h₁.1 qm).2
        have hprev := ih q'.val hq'_lt q'.isLt
        have hmono : t₁.1 q' < t₁.1 qm := t₁.2 hq'_lt
        rw [hprev, hq'_eq] at hmono
        exact absurd hmono (lt_irrefl _)
      · exact heq
      · obtain ⟨q', hq'_lt, hq'_eq⟩ :=
          h₁.2 qm (t₂.1 qm) (h₂.1 qm).1 hgt (h₂.1 qm).2
        have hprev := ih q'.val hq'_lt q'.isLt
        have hmono : t₂.1 q' < t₂.1 qm := t₂.2 hq'_lt
        rw [← hprev, hq'_eq] at hmono
        exact absurd hmono (lt_irrefl _)
  exact hrec q.val q.isLt

/-- The slice language `K_{n, S} ⊆ {0, 1}^n` for a `k`-set `S` over `n` (Section 5.2, p. 22). -/
@[expose]
def kSetLang (n k : ℕ) (S : Set (OrderedKTuple n k)) : _root_.Language Bool :=
  {w : List Bool | ∃ h : w.length = n,
    ∃ t ∈ S, HasFirstKOnes (fun i : Fin n ↦ w[i.val]'(by omega)) t}

/-- The diagonal language `L_Δ = ⋃_{n ∈ ℕ} K_{n, Δ n}` for a sequence `Δ` of `k`-sets
(Section 5.2, p. 22). -/
@[expose]
def kSetSeqLang (k : ℕ) (Δ : ∀ n : ℕ, Set (OrderedKTuple n k)) : _root_.Language Bool :=
  ⨆ n : ℕ, kSetLang n k (Δ n)

theorem slice_kSetLang (n k : ℕ) (S : Set (OrderedKTuple n k)) (x : Fin n → Bool) :
    (kSetLang n k S).slice n x = true ↔ ∃ t ∈ S, HasFirstKOnes x t := by
  rw [Language.slice_eq_true_iff]
  change (∃ h : (List.ofFn x).length = n,
    ∃ t ∈ S, HasFirstKOnes (fun i : Fin n ↦ (List.ofFn x)[i.val]'(by omega)) t) ↔ _
  have hfn : (fun i : Fin n ↦ (List.ofFn x)[i.val]'(by simp)) = x := by
    funext i; simp
  exact ⟨fun ⟨_, t, htS, ht⟩ ↦ ⟨t, htS, hfn ▸ ht⟩,
    fun ⟨t, htS, ht⟩ ↦ ⟨List.length_ofFn, t, htS, hfn.symm ▸ ht⟩⟩

theorem slice_kSetSeqLang (k : ℕ) (Δ : ∀ n : ℕ, Set (OrderedKTuple n k)) (n : ℕ)
    (x : Fin n → Bool) :
    (kSetSeqLang k Δ).slice n x = true ↔ ∃ t ∈ Δ n, HasFirstKOnes x t := by
  rw [Language.slice_eq_true_iff]
  have hi : (List.ofFn x ∈ (⨆ m : ℕ, kSetLang m k (Δ m) : _root_.Language Bool)) ↔
      ∃ m : ℕ, List.ofFn x ∈ kSetLang m k (Δ m) := Set.mem_iUnion
  refine hi.trans ?_
  constructor
  · rintro ⟨m, hlen, t, ht, hfirst⟩
    rw [List.length_ofFn] at hlen
    subst hlen
    have hfn : (fun i : Fin n ↦ (List.ofFn x)[i.val]'(by simp)) = x := by funext i; simp
    exact ⟨t, ht, hfn ▸ hfirst⟩
  · rintro ⟨t, ht, hfirst⟩
    have hfn : (fun i : Fin n ↦ (List.ofFn x)[i.val]'(by simp)) = x := by funext i; simp
    exact ⟨n, List.length_ofFn, t, ht, hfn.symm ▸ hfirst⟩

/-! ### 2. Proposition 5.3: Upper Bound `K_{n, S_n}` Over `M_k ∈ DA_k` of Length `≤ 4 n^k` -/

private def ySub (k r : ℕ) : Set (Fin k × Bool) :=
  {p | p.1.val < r}

private def zkTail (k : ℕ) : ∀ (r : ℕ), r ≤ k → _root_.Language (Fin k × Bool)
  | 0, _ => starSetLang Set.univ
  | r + 1, hr =>
    markedConcat (starSetLang (ySub k r)) (⟨r, Nat.lt_of_succ_le hr⟩, true)
      (zkTail k r (Nat.le_of_succ_le hr))

private lemma zkTail_isSUM (k : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ k), IsSUM (Fin k × Bool) r (zkTail k r hr)
  | 0, _ => .base Set.univ
  | r + 1, hr => by
    have h : IsSUM (Fin k × Bool) (0 + r + 1) (zkTail k (r + 1) hr) := by
      dsimp [zkTail]
      exact .concat_left ((⟨r, Nat.lt_of_succ_le hr⟩ : Fin k), true) (.base (ySub k r))
        (zkTail_isSUM k r (Nat.le_of_succ_le hr))
        fun w hw hmem ↦ Nat.lt_irrefl r (hw (⟨r, Nat.lt_of_succ_le hr⟩, true) hmem)
    rwa [Nat.zero_add] at h

private def sliceTupleAfter {n r : ℕ} (S : Set (OrderedKTuple n (r + 1))) (j : Fin n) :
    Set (OrderedKTuple n r) :=
  {t' | ∃ h : ∀ q : Fin r, j < t'.1 q,
    (⟨Fin.cons j t'.1, fun a b ↦ by
      refine Fin.cases ?_ (fun a' ↦ ?_) a
      · refine Fin.cases (fun hab ↦ absurd hab (lt_irrefl _))
          (fun b' _ ↦ by simpa using h b') b
      · refine Fin.cases (fun hab ↦ absurd hab (Fin.not_lt_zero _))
          (fun b' hab ↦ by simpa using t'.2 (Fin.succ_lt_succ_iff.mp hab)) b⟩ :
      OrderedKTuple n (r + 1)) ∈ S}

private noncomputable def buildZkInsts (n k : ℕ) :
    ∀ (r : ℕ), r ≤ k → ∀ (rem : ℕ), rem ≤ n → Set (OrderedKTuple n r) →
      List (Instruction (Fin n) Bool (List (Fin k × Bool)))
  | 0, _, _, _, _ => []
  | _ + 1, _, 0, _, _ => []
  | r + 1, hr, rem + 1, hrem, S =>
    let j : Fin n := ⟨n - (rem + 1), by omega⟩
    let instF : Instruction (Fin n) Bool (List (Fin k × Bool)) :=
      ⟨j, fun b ↦
        if b then
          [(⟨r, Nat.lt_of_succ_le hr⟩,
            by classical exact decide (∃ t ∈ S, t.1 ⟨0, Nat.succ_pos r⟩ = j))]
        else []⟩
    let subInsts :=
      buildZkInsts n k r (Nat.le_of_succ_le hr) rem (Nat.le_of_succ_le hrem) (sliceTupleAfter S j)
    let instG : Instruction (Fin n) Bool (List (Fin k × Bool)) :=
      ⟨j, fun b ↦ if b then [(⟨r, Nat.lt_of_succ_le hr⟩, false)] else []⟩
    instF :: (subInsts ++ [instG]) ++
      buildZkInsts n k (r + 1) hr rem (Nat.le_of_succ_le hrem) S

private lemma buildZkInsts_length_le (n k : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ k) (_hpos : 1 ≤ r) (rem : ℕ) (hrem : rem ≤ n)
      (S : Set (OrderedKTuple n r)),
      (buildZkInsts n k r hr rem hrem S).length ≤ 2 * rem ^ r := by
  intro r
  induction r with
  | zero => intro _ hpos; omega
  | succ r ihr =>
    intro hr _ rem
    induction rem with
    | zero =>
      intro hrem S
      simp [buildZkInsts]
    | succ rem ih_rem =>
      intro hrem S
      dsimp [buildZkInsts]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · have h0 : (buildZkInsts n k 0 (Nat.zero_le k) rem (Nat.le_of_succ_le hrem)
            (sliceTupleAfter S ⟨n - (rem + 1), by omega⟩)).length = 0 := by
          simp [buildZkInsts]
        have hprev := ih_rem (Nat.le_of_succ_le hrem) S
        rw [h0]
        simp only [Nat.zero_add, pow_one] at hprev ⊢
        omega
      · have hsub := ihr (Nat.le_of_succ_le hr) hr_pos rem (Nat.le_of_succ_le hrem)
          (sliceTupleAfter S ⟨n - (rem + 1), by omega⟩)
        have hprev := ih_rem (Nat.le_of_succ_le hrem) S
        rcases Nat.eq_zero_or_pos rem with rfl | hrem_pos
        · have hsub0 : 2 * 0 ^ r = 0 := by rw [zero_pow (by omega), Nat.mul_zero]
          have hprev0 : 2 * 0 ^ (r + 1) = 0 := by rw [zero_pow (by omega), Nat.mul_zero]
          have hrhs2 : 2 * (0 + 1) ^ (r + 1) = 2 := by simp
          rw [hsub0] at hsub
          rw [hprev0] at hprev
          rw [hrhs2]
          omega
        · have hpow_step : rem ^ (r + 1) + rem ^ r + 1 ≤ (rem + 1) ^ (r + 1) := by
            have h1 : (rem + 1) ^ r ≥ rem ^ r + 1 := by
              obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
              have hmono : rem ^ r' ≤ (rem + 1) ^ r' :=
                Nat.pow_le_pow_left (Nat.le_succ rem) r'
              calc
                (rem + 1) ^ (r' + 1) = rem * (rem + 1) ^ r' + (rem + 1) ^ r' := by
                  rw [pow_succ', Nat.add_mul, Nat.one_mul]
                _ ≥ rem * rem ^ r' + 1 :=
                  Nat.add_le_add (Nat.mul_le_mul_left rem hmono)
                    (Nat.one_le_pow _ _ (Nat.succ_pos rem))
                _ = rem ^ (r' + 1) + 1 := by rw [← pow_succ']
            have h2 : rem * (rem + 1) ^ r ≥ rem ^ (r + 1) := by
              calc
                rem * (rem + 1) ^ r ≥ rem * rem ^ r :=
                  Nat.mul_le_mul_left rem (Nat.pow_le_pow_left (Nat.le_succ rem) r)
                _ = rem ^ (r + 1) := (pow_succ' rem r).symm
            calc
              (rem + 1) ^ (r + 1) = rem * (rem + 1) ^ r + (rem + 1) ^ r := by
                rw [pow_succ', Nat.add_mul, Nat.one_mul]
              _ ≥ rem ^ (r + 1) + (rem ^ r + 1) := Nat.add_le_add h2 h1
              _ = rem ^ (r + 1) + rem ^ r + 1 := (Nat.add_assoc _ _ _).symm
          have h2 := Nat.mul_le_mul_left 2 hpow_step
          omega

private def evalZkWord {n k : ℕ}
    (L : List (Instruction (Fin n) Bool (List (Fin k × Bool)))) (x : Fin n → Bool) :
    List (Fin k × Bool) :=
  (L.map fun I ↦ I.eval x).flatten

private lemma evalZkWord_append {n k : ℕ}
    (L₁ L₂ : List (Instruction (Fin n) Bool (List (Fin k × Bool)))) (x : Fin n → Bool) :
    evalZkWord (L₁ ++ L₂) x = evalZkWord L₁ x ++ evalZkWord L₂ x := by
  dsimp [evalZkWord]
  rw [List.map_append, List.flatten_append]

private lemma evalZkWord_buildZkInsts_succ (n k r : ℕ) (hr : r + 1 ≤ k)
    (rem : ℕ) (hrem : rem + 1 ≤ n) (S : Set (OrderedKTuple n (r + 1))) (x : Fin n → Bool) :
    let j : Fin n := ⟨n - (rem + 1), by omega⟩
    evalZkWord (buildZkInsts n k (r + 1) hr (rem + 1) hrem S) x =
      (if x j then
        [(⟨r, Nat.lt_of_succ_le hr⟩,
          by classical exact decide (∃ t ∈ S, t.1 ⟨0, Nat.succ_pos r⟩ = j))]
      else []) ++
      evalZkWord (buildZkInsts n k r (Nat.le_of_succ_le hr) rem (Nat.le_of_succ_le hrem)
        (sliceTupleAfter S j)) x ++
      (if x j then [(⟨r, Nat.lt_of_succ_le hr⟩, false)] else []) ++
      evalZkWord (buildZkInsts n k (r + 1) hr rem (Nat.le_of_succ_le hrem) S) x := by
  classical
  simp [buildZkInsts, evalZkWord, Instruction.eval, List.append_assoc]

private lemma evalZkWord_buildZkInsts_succ_true (n k r : ℕ) (hr : r + 1 ≤ k)
    (rem : ℕ) (hrem : rem + 1 ≤ n) (S : Set (OrderedKTuple n (r + 1))) (x : Fin n → Bool)
    (hxj : x ⟨n - (rem + 1), by omega⟩ = true) :
    let j : Fin n := ⟨n - (rem + 1), by omega⟩
    evalZkWord (buildZkInsts n k (r + 1) hr (rem + 1) hrem S) x =
      [(⟨r, Nat.lt_of_succ_le hr⟩,
        by classical exact decide (∃ t ∈ S, t.1 ⟨0, Nat.succ_pos r⟩ = j))] ++
      evalZkWord (buildZkInsts n k r (Nat.le_of_succ_le hr) rem (Nat.le_of_succ_le hrem)
        (sliceTupleAfter S j)) x ++
      [(⟨r, Nat.lt_of_succ_le hr⟩, false)] ++
      evalZkWord (buildZkInsts n k (r + 1) hr rem (Nat.le_of_succ_le hrem) S) x := by
  classical
  simp [buildZkInsts, evalZkWord, Instruction.eval, hxj, List.append_assoc]

private lemma evalZkWord_buildZkInsts_succ_false (n k r : ℕ) (hr : r + 1 ≤ k)
    (rem : ℕ) (hrem : rem + 1 ≤ n) (S : Set (OrderedKTuple n (r + 1))) (x : Fin n → Bool)
    (hxj : x ⟨n - (rem + 1), by omega⟩ = false) :
    let j : Fin n := ⟨n - (rem + 1), by omega⟩
    evalZkWord (buildZkInsts n k (r + 1) hr (rem + 1) hrem S) x =
      evalZkWord (buildZkInsts n k r (Nat.le_of_succ_le hr) rem (Nat.le_of_succ_le hrem)
        (sliceTupleAfter S j)) x ++
      evalZkWord (buildZkInsts n k (r + 1) hr rem (Nat.le_of_succ_le hrem) S) x := by
  classical
  simp [buildZkInsts, evalZkWord, Instruction.eval, hxj, List.append_assoc]

private lemma buildZkInsts_levels_lt (n k : ℕ) (x : Fin n → Bool) :
    ∀ (r : ℕ) (hr : r ≤ k) (rem : ℕ) (hrem : rem ≤ n) (S : Set (OrderedKTuple n r)),
      ∀ p ∈ evalZkWord (buildZkInsts n k r hr rem hrem S) x, p.1.val < r
  | 0, _, _, _, _, _, hp => by simp [buildZkInsts, evalZkWord] at hp
  | _ + 1, _, 0, _, _, _, hp => by simp [buildZkInsts, evalZkWord] at hp
  | r + 1, hr, rem + 1, hrem, S, p, hp => by
    classical
    rw [evalZkWord_buildZkInsts_succ] at hp
    simp only [List.mem_append] at hp
    rcases hp with ((hF | hsub) | hG) | hrest
    · split_ifs at hF
      · rw [List.mem_singleton] at hF; subst hF; exact Nat.lt_succ_self r
      · cases hF
    · exact lt_trans
        (buildZkInsts_levels_lt n k x r (Nat.le_of_succ_le hr) rem (Nat.le_of_succ_le hrem)
          _ p hsub)
        (Nat.lt_succ_self r)
    · split_ifs at hG
      · rw [List.mem_singleton] at hG; subst hG; exact Nat.lt_succ_self r
      · cases hG
    · exact buildZkInsts_levels_lt n k x (r + 1) hr rem (Nat.le_of_succ_le hrem) S p hrest

private lemma buildZkInsts_correct (n k : ℕ) (x : Fin n → Bool) :
    ∀ (r : ℕ) (hr : r ≤ k) (_hpos : 1 ≤ r) (rem : ℕ) (hrem : rem ≤ n)
      (S : Set (OrderedKTuple n r)) (tail : List (Fin k × Bool)),
      (tail = [] ∨ ∃ p rest, tail = p :: rest ∧ r ≤ p.1.val) →
      (evalZkWord (buildZkInsts n k r hr rem hrem S) x ++ tail ∈ zkTail k r hr ↔
        ∃ t ∈ S, HasFirstKOnesFrom (n - rem) x t) := by
  classical
  intro r
  induction r with
  | zero => intro _ hpos; omega
  | succ r ihr =>
    intro hr _ rem
    induction rem with
    | zero =>
      intro hrem S tail htail
      simp only [Nat.sub_zero]
      have hempty_inst : evalZkWord (buildZkInsts n k (r + 1) hr 0 hrem S) x = [] := rfl
      rw [hempty_inst, List.nil_append]
      refine iff_of_false ?_ ?_
      · rintro ⟨u₁, hu₁, u₂, _, hEq⟩
        rcases htail with rfl | ⟨p, rest, rfl, hp⟩
        · have := congrArg List.length hEq; simp at this
        · rcases u₁ with _ | ⟨q, u₁'⟩
          · simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hEq
            have := hEq.1 ▸ hp
            dsimp at this; omega
          · simp only [List.cons_append, List.cons.injEq] at hEq
            have hq : p ∈ ySub k r := hEq.1 ▸ hu₁ q List.mem_cons_self
            dsimp [ySub] at hq; omega
      · rintro ⟨t, _, ht⟩
        have h0 := (ht.1 ⟨0, Nat.succ_pos r⟩).1
        have := (t.1 ⟨0, Nat.succ_pos r⟩).isLt
        omega
    | succ rem ih_rem =>
      intro hrem S tail htail
      let j : Fin n := ⟨n - (rem + 1), by omega⟩
      have hj_val : j.val = n - (rem + 1) := rfl
      have hj_succ : n - rem = j.val + 1 := by omega
      let subInsts :=
        buildZkInsts n k r (Nat.le_of_succ_le hr) rem (Nat.le_of_succ_le hrem)
          (sliceTupleAfter S j)
      let restInsts := buildZkInsts n k (r + 1) hr rem (Nat.le_of_succ_le hrem) S
      by_cases hxj : x j = true
      · -- `x j = true`: `j` IS the first `true` at or after `n - (rem + 1)`
        have hstep_word : evalZkWord (buildZkInsts n k (r + 1) hr (rem + 1) hrem S) x =
            [(⟨r, Nat.lt_of_succ_le hr⟩,
              decide (∃ t ∈ S, t.1 ⟨0, Nat.succ_pos r⟩ = j))] ++
            evalZkWord subInsts x ++
            [(⟨r, Nat.lt_of_succ_le hr⟩, false)] ++
            evalZkWord restInsts x :=
          evalZkWord_buildZkInsts_succ_true n k r hr rem hrem S x hxj
        rw [hstep_word]
        by_cases hext : ∃ t ∈ S, t.1 ⟨0, Nat.succ_pos r⟩ = j
        · simp only [hext, decide_true]
          have hSplit_zk :
              ([(⟨r, Nat.lt_of_succ_le hr⟩, true)] ++ evalZkWord subInsts x ++
                [(⟨r, Nat.lt_of_succ_le hr⟩, false)] ++ evalZkWord restInsts x) ++ tail ∈
                zkTail k (r + 1) hr ↔
              evalZkWord subInsts x ++
                ([(⟨r, Nat.lt_of_succ_le hr⟩, false)] ++ evalZkWord restInsts x ++ tail) ∈
                zkTail k r (Nat.le_of_succ_le hr) := by
            dsimp [zkTail]
            constructor
            · rintro ⟨u₁, hu₁, u₂, hu₂, hEq⟩
              have hEq' : [] ++ [(⟨r, Nat.lt_of_succ_le hr⟩, true)] ++
                  (evalZkWord subInsts x ++
                    ([(⟨r, Nat.lt_of_succ_le hr⟩, false)] ++ evalZkWord restInsts x ++ tail)) =
                  u₁ ++ [(⟨r, Nat.lt_of_succ_le hr⟩, true)] ++ u₂ := by
                simpa [List.append_assoc] using hEq
              have hu := first_split_unique (· = (⟨r, Nat.lt_of_succ_le hr⟩, true)) hEq' rfl rfl
                (fun _ hx ↦ by cases hx)
                (fun z hz hzr ↦ Nat.lt_irrefl r (by
                  have h1 : z ∈ ySub k r := hu₁ z hz
                  rw [hzr] at h1
                  exact h1))
              simpa [List.append_assoc] using hu.2.2.symm ▸ hu₂
            · intro h2
              refine ⟨[], (fun _ hx ↦ by cases hx), _, h2, ?_⟩
              simp [List.append_assoc]
          rw [hSplit_zk]
          rcases Nat.eq_zero_or_pos r with rfl | hr_pos
          · -- `r = 0`: `zkTail k 0 = starSetLang Set.univ = ⊤`
            have htop : evalZkWord subInsts x ++
                ([(⟨0, Nat.lt_of_succ_le hr⟩, false)] ++ evalZkWord restInsts x ++ tail) ∈
                zkTail k 0 (Nat.zero_le k) := fun _ _ ↦ trivial
            refine iff_of_true htop ?_
            obtain ⟨t, htS, htj⟩ := hext
            refine ⟨t, htS, ?_, ?_⟩
            · intro q
              have hq0 : q = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
              rw [hq0, htj]
              exact ⟨le_rfl, hxj⟩
            · intro q p hge hlt
              have hq0 : q = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
              rw [hq0, htj] at hlt
              exact absurd hlt (not_lt_of_ge hge)
          · -- `r ≥ 1`: apply `ihr` with `tail' = (r, false) :: ...`
            have htail' :
                ([(⟨r, Nat.lt_of_succ_le hr⟩, false)] ++ evalZkWord restInsts x ++ tail) = [] ∨
                ∃ p rest,
                  ([(⟨r, Nat.lt_of_succ_le hr⟩, false)] ++ evalZkWord restInsts x ++ tail) =
                    p :: rest ∧ r ≤ p.1.val :=
              Or.inr ⟨(⟨r, Nat.lt_of_succ_le hr⟩, false),
                evalZkWord restInsts x ++ tail, rfl, le_rfl⟩
            rw [ihr (Nat.le_of_succ_le hr) hr_pos rem (Nat.le_of_succ_le hrem)
              (sliceTupleAfter S j) _ htail', hj_succ]
            constructor
            · rintro ⟨t', ⟨hgt_j, ht_cons⟩, ht'_first⟩
              let t_full : OrderedKTuple n (r + 1) :=
                ⟨Fin.cons j t'.1, fun a b ↦ by
                  refine Fin.cases ?_ (fun a' ↦ ?_) a
                  · refine Fin.cases (fun hab ↦ absurd hab (lt_irrefl _))
                      (fun b' _ ↦ by simpa using hgt_j b') b
                  · refine Fin.cases (fun hab ↦ absurd hab (Fin.not_lt_zero _))
                      (fun b' hab ↦ by simpa using t'.2 (Fin.succ_lt_succ_iff.mp hab)) b⟩
              refine ⟨t_full, ht_cons, ?_, ?_⟩
              · intro q
                refine Fin.cases ?_ (fun q' ↦ ?_) q
                · exact ⟨le_rfl, hxj⟩
                · dsimp [t_full]
                  exact ⟨le_trans (Nat.le_succ j.val) (ht'_first.1 q').1,
                    (ht'_first.1 q').2⟩
              · intro q
                refine Fin.cases (fun p hge hlt _ ↦ ?_) (fun q' p hge hlt hxp ↦ ?_) q
                · dsimp [t_full] at hlt
                  exact absurd (lt_of_le_of_lt hge hlt) (lt_irrefl _)
                · dsimp [t_full] at hlt
                  rcases eq_or_lt_of_le hge with hp_eq | hp_gt
                  · refine ⟨0, Fin.succ_pos q', Fin.ext hp_eq⟩
                  · obtain ⟨q'', hq''_lt, hq''_eq⟩ :=
                      ht'_first.2 q' p (Nat.succ_le_of_lt hp_gt) hlt hxp
                    exact ⟨q''.succ, Fin.succ_lt_succ_iff.mpr hq''_lt,
                      by simpa [t_full] using hq''_eq⟩
            · rintro ⟨t, htS, ht_first⟩
              have ht0 : t.1 0 = j := by
                have hge0 := (ht_first.1 0).1
                rcases eq_or_lt_of_le hge0 with hEq0 | hlt0
                · exact Fin.ext hEq0.symm
                · obtain ⟨q', hq'_lt, _⟩ := ht_first.2 0 j le_rfl hlt0 hxj
                  exact absurd hq'_lt (Nat.not_lt_zero _)
              let t' : OrderedKTuple n r :=
                ⟨fun q ↦ t.1 q.succ, fun a b hab ↦ t.2 (Fin.succ_lt_succ_iff.mpr hab)⟩
              have ht_eq : (⟨Fin.cons j t'.1, fun a b ↦ by
                  refine Fin.cases ?_ (fun a' ↦ ?_) a
                  · refine Fin.cases (fun hab ↦ absurd hab (lt_irrefl _))
                      (fun b' _ ↦ by
                        change j < t.1 b'.succ
                        rw [← ht0]; exact t.2 (Fin.succ_pos b')) b
                  · refine Fin.cases (fun hab ↦ absurd hab (Fin.not_lt_zero _))
                      (fun b' hab ↦ by
                        simpa using t.2 (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mp hab))) b⟩
                          :
                  OrderedKTuple n (r + 1)) = t := by
                apply Subtype.ext
                funext q
                refine Fin.cases ht0.symm (fun _ ↦ rfl) q
              refine ⟨t', ⟨fun q ↦ by dsimp [t']; rw [← ht0]; exact t.2 (Fin.succ_pos q),
                ht_eq.symm ▸ htS⟩, ?_, ?_⟩
              · intro q
                have hq_gt : j < t.1 q.succ := by rw [← ht0]; exact t.2 (Fin.succ_pos q)
                exact ⟨Nat.succ_le_of_lt hq_gt, (ht_first.1 q.succ).2⟩
              · intro q p hp_ge hp_lt hxp
                obtain ⟨q'', hq''_lt, hq''_eq⟩ :=
                  ht_first.2 q.succ p (by omega) hp_lt hxp
                rcases Fin.eq_zero_or_eq_succ q'' with rfl | ⟨q_prev, rfl⟩
                · rw [ht0] at hq''_eq
                  subst hq''_eq
                  omega
                · exact ⟨q_prev, Fin.succ_lt_succ_iff.mp hq''_lt, hq''_eq⟩
        · simp only [hext, decide_false]
          refine iff_of_false ?_ ?_
          · rintro ⟨u₁, hu₁, _, _, hEq⟩
            rcases u₁ with _ | ⟨q, u₁'⟩
            · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hEq
              exact Bool.false_ne_true (congrArg Prod.snd hEq.1)
            · simp only [List.cons_append, List.cons.injEq] at hEq
              have hmem : (⟨r, Nat.lt_of_succ_le hr⟩, false) ∈ ySub k r :=
                hEq.1 ▸ hu₁ q List.mem_cons_self
              exact Nat.lt_irrefl r hmem
          · rintro ⟨t, htS, ht_first⟩
            have ht0 : t.1 ⟨0, Nat.succ_pos r⟩ = j := by
              have hge0 := (ht_first.1 ⟨0, Nat.succ_pos r⟩).1
              rcases eq_or_lt_of_le hge0 with hEq0 | hlt0
              · exact Fin.ext hEq0.symm
              · obtain ⟨q', hq'_lt, _⟩ :=
                  ht_first.2 ⟨0, Nat.succ_pos r⟩ j le_rfl hlt0 hxj
                exact absurd hq'_lt (Nat.not_lt_zero _)
            exact hext ⟨t, htS, ht0⟩
      · -- `x j = false`: step `j` only emits `subInsts` (all levels `< r`), delegating to `rem`
        have hxj_f : x j = false := Bool.not_eq_true _ |>.mp hxj
        have hstep_word : evalZkWord (buildZkInsts n k (r + 1) hr (rem + 1) hrem S) x =
            evalZkWord subInsts x ++ evalZkWord restInsts x :=
          evalZkWord_buildZkInsts_succ_false n k r hr rem hrem S x hxj_f
        rw [hstep_word, List.append_assoc]
        have hsub_in_y : ∀ p ∈ evalZkWord subInsts x, p ∈ ySub k r :=
          buildZkInsts_levels_lt n k x r (Nat.le_of_succ_le hr) rem (Nat.le_of_succ_le hrem) _
        have habsorb :
            evalZkWord subInsts x ++ (evalZkWord restInsts x ++ tail) ∈ zkTail k (r + 1) hr ↔
            evalZkWord restInsts x ++ tail ∈ zkTail k (r + 1) hr := by
          dsimp [zkTail]
          constructor
          · rintro ⟨u₁, hu₁, u₂, hu₂, hEq⟩
            have hno_sub : (⟨r, Nat.lt_of_succ_le hr⟩, true) ∉ evalZkWord subInsts x :=
              fun hmem ↦ Nat.lt_irrefl r (hsub_in_y _ hmem)
            have hge_len : (evalZkWord subInsts x).length ≤ u₁.length := by
              by_contra hlt
              have hlt' : u₁.length < (evalZkWord subInsts x).length := Nat.not_le.mp hlt
              have hget := congrArg (fun w : List (Fin k × Bool) ↦ w[u₁.length]?) hEq
              rw [List.getElem?_eq_getElem (by simp; omega),
                List.getElem_append_left hlt',
                List.getElem?_eq_getElem (by simp),
                List.getElem_append_left (by simp), List.getElem_append_right le_rfl] at hget
              simp only [ List.getElem_singleton, Option.some.injEq] at hget
              exact hno_sub (hget ▸ List.getElem_mem hlt')
            let u₁' := u₁.drop (evalZkWord subInsts x).length
            have hdrop := congrArg (List.drop (evalZkWord subInsts x).length) hEq
            rw [List.drop_left, List.append_assoc,
              List.drop_append_of_le_length hge_len] at hdrop
            refine ⟨u₁', fun z hz ↦ hu₁ z (List.mem_of_mem_drop hz), u₂, hu₂, ?_⟩
            simpa [u₁', List.append_assoc] using hdrop
          · rintro ⟨u₁, hu₁, u₂, hu₂, hEq⟩
            refine ⟨evalZkWord subInsts x ++ u₁, fun z hz ↦ ?_, u₂, hu₂, ?_⟩
            · rcases List.mem_append.mp hz with h1 | h2
              · exact hsub_in_y z h1
              · exact hu₁ z h2
            · rw [hEq]; simp [List.append_assoc]
        rw [habsorb, ih_rem (Nat.le_of_succ_le hrem) S tail htail, hj_succ]
        refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
        constructor
        · intro h1
          refine ⟨fun q ↦ ⟨le_trans (by omega) (h1.1 q).1, (h1.1 q).2⟩,
            fun q p hp_ge hp_lt hxp ↦ ?_⟩
          rcases eq_or_lt_of_le hp_ge with hp_eq | hp_gt
          · have hpj : p = j := Fin.ext hp_eq.symm
            rw [hpj, hxj_f] at hxp; cases hxp
          · exact h1.2 q p (Nat.succ_le_of_lt hp_gt) hp_lt hxp
        · intro h2
          refine ⟨fun q ↦ ?_, fun q p hp_ge hp_lt hxp ↦ h2.2 q p (by omega) hp_lt hxp⟩
          rcases eq_or_lt_of_le (h2.1 q).1 with hEq_q | hlt_q
          · have hqj : t.1 q = j := Fin.ext hEq_q.symm
            have hxt := (h2.1 q).2
            rw [hqj, hxj_f] at hxt; cases hxt
          · exact ⟨Nat.succ_le_of_lt hlt_q, (h2.1 q).2⟩

/-- **Proposition 5.3 (`\label{prop-upper-bound}`, Section 5.2, p. 23)**: for every `k : ℕ` with
`0 < k`, there exists a finite monoid `M_k ∈ daParamVariety k` (`DA_k`) such that for every `n : ℕ`
and every `k`-set `S_n` over `n`, `K_{n, S_n}` is recognized on `{0, 1}^n` by a program over `M_k`
of length at most `4 * n ^ k`. -/
theorem prop_upper_bound {k : ℕ} (hk : 0 < k) :
    ∃ (M_k : Type) (_ : Monoid M_k) (_ : Finite M_k),
      (daParamVariety k).Contains M_k ∧
      ∀ (n : ℕ) (S_n : Set (OrderedKTuple n k)),
        ∃ (P : MonoidProgram (Fin n) Bool M_k) (F : Set M_k),
          P.Decides F ((kSetLang n k S_n).slice n) ∧ P.toList.length ≤ 4 * n ^ k := by
  let Z_k := zkTail k k le_rfl
  have hZ_sum : IsSUM (Fin k × Bool) k Z_k := zkTail_isSUM k k le_rfl
  have hZ_sul : IsSUL (Fin k × Bool) k Z_k := .of_sum hZ_sum
  have hZ_reg : Z_k.IsRegular := hZ_sul.isRegular
  let M_k := Z_k.SyntacticMonoid
  have _ : Finite M_k := (_root_.Language.IsRegular.iff_finite_syntacticMonoid Z_k).mp hZ_reg
  have hVM_k : (daParamVariety k).Contains M_k := daParamVariety_contains_syntacticMonoid hZ_sul
  let η : FreeMonoid (Fin k × Bool) →* M_k := Z_k.homSyntacticMonoid
  let F : Set M_k := (η ∘ FreeMonoid.ofList) '' Z_k
  have hF_iff : ∀ W : List (Fin k × Bool), η (FreeMonoid.ofList W) ∈ F ↔ W ∈ Z_k := fun W ↦ by
    refine ⟨?_, fun hW ↦ ⟨W, hW, rfl⟩⟩
    rintro ⟨Y, hY, heq⟩
    have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
    simp only [List.nil_append, List.append_nil] at hmy
    exact hmy.mp hY
  refine ⟨M_k, inferInstance, inferInstance, hVM_k, fun n S_n ↦ ?_⟩
  let rawInsts := buildZkInsts n k k le_rfl n le_rfl S_n
  let P : MonoidProgram (Fin n) Bool M_k :=
    FreeMonoid.ofList (rawInsts.map fun I ↦ ⟨I.var, fun b ↦ η (FreeMonoid.ofList (I.select b))⟩)
  have hPlen : P.toList.length ≤ 4 * n ^ k := by
    change (rawInsts.map _).length ≤ 4 * n ^ k
    rw [List.length_map]
    exact le_trans (buildZkInsts_length_le n k k le_rfl hk n le_rfl S_n)
      (Nat.mul_le_mul_right (n ^ k) (by decide : 2 ≤ 4))
  have hPeval : ∀ x : Fin n → Bool,
      P.eval x = η (FreeMonoid.ofList (evalZkWord rawInsts x)) := fun x ↦ by
    rw [MonoidProgram.eval_eq_prod]
    dsimp [P, evalZkWord]
    rw [List.map_map]
    have hprod_hom : ∀ L : List (Instruction (Fin n) Bool (List (Fin k × Bool))),
        (L.map fun I ↦ η (FreeMonoid.ofList (I.select (x I.var)))).prod =
          η (FreeMonoid.ofList ((L.map fun I ↦ I.eval x).flatten)) := by
      intro L; induction L with
      | nil => simp
      | cons I L ih =>
        simp [Instruction.eval, ih, FreeMonoid.ofList_append]
    exact hprod_hom rawInsts
  refine ⟨P, F, fun x ↦ ?_, hPlen⟩
  rw [slice_kSetLang, hPeval x, hF_iff]
  have hcorr := buildZkInsts_correct n k x k le_rfl hk n le_rfl S_n [] (Or.inl rfl)
  rw [List.append_nil, Nat.sub_self] at hcorr
  exact hcorr.symm

/-! ### 3. Claim 5.4: Counting Languages Recognized by Programs Over a Monoid of Size `i` -/

/-- Set of Boolean slices `(Fin n → Bool) → Bool` recognized by a program of length at most `l`
over some monoid of cardinality `i` (Claim 5.4, Section 5.2, p. 24). -/
@[expose]
def RecognizableSlices (i n l : ℕ) : Set ((Fin n → Bool) → Bool) :=
  {f | ∃ (M : Type) (_ : Monoid M) (_ : Fintype M), Fintype.card M = i ∧
    ∃ (P : MonoidProgram (Fin n) Bool M) (F : Set M),
      P.Decides F f ∧ P.toList.length ≤ l}

noncomputable instance instFintypeRecognizableSlices (i n l : ℕ) :
    Fintype (RecognizableSlices i n l) :=
  Fintype.ofFinite _

/-- **Claim 5.4 boundary counterexample (`n = 0, l ≥ 1`)**: at `i = 1, n = 0, l = 1` (`0 < i`),
there are `2` recognizable slices in `{0, 1}^0` (`const false` and `const true`, decided by the
`0`-instruction program `1` with `F = ∅` and `F = Set.univ`), whereas the literal formula
`i ^ (i ^ 2) * 2 ^ i * (n * i ^ 2) ^ l` evaluates to `0` because `(0 * 1) ^ 1 = 0`. -/
theorem not_claim_monoid_fixed_at_zero :
    ∃ (i n l : ℕ), 0 < i ∧
      Fintype.card (RecognizableSlices i n l) > i ^ (i ^ 2) * 2 ^ i * (n * i ^ 2) ^ l := by
  refine ⟨1, 0, 1, Nat.one_pos, ?_⟩
  have hrhs : 1 ^ (1 ^ 2) * 2 ^ 1 * (0 * 1 ^ 2) ^ 1 = 0 := by decide
  rw [hrhs]
  let f₀ : (Fin 0 → Bool) → Bool := fun _ ↦ false
  let f₁ : (Fin 0 → Bool) → Bool := fun _ ↦ true
  have hf₀ : f₀ ∈ RecognizableSlices 1 0 1 :=
    ⟨Unit, inferInstance, inferInstance, Fintype.card_unit, 1, ∅,
      fun _ ↦ by simp [f₀], Nat.zero_le 1⟩
  have hf₁ : f₁ ∈ RecognizableSlices 1 0 1 :=
    ⟨Unit, inferInstance, inferInstance, Fintype.card_unit, 1, Set.univ,
      fun _ ↦ by simp [f₁], Nat.zero_le 1⟩
  have hne : (⟨f₀, hf₀⟩ : RecognizableSlices 1 0 1) ≠ ⟨f₁, hf₁⟩ := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) Fin.elim0
    dsimp [f₀, f₁] at this
    cases this
  have _ : Nontrivial (RecognizableSlices 1 0 1) := ⟨⟨f₀, hf₀⟩, ⟨f₁, hf₁⟩, hne⟩
  exact lt_trans Nat.one_pos Fintype.one_lt_card

/-- **Claim 5.4 (`\label{claim-monoid-fixed}`, sharp repair, Section 5.2, p. 24)**: for all
`i : ℕ` with `0 < i` and all `n, l : ℕ` with `0 < n ∨ l = 0`, the number of slices in `{0, 1}^n`
recognized by programs of length at most `l` over a monoid of size `i` is at most
`i ^ (i ^ 2) * 2 ^ i * (n * i ^ 2) ^ l`. -/
theorem claim_monoid_fixed {i n l : ℕ} (hi : 0 < i) (hnl : 0 < n ∨ l = 0) :
    Fintype.card (RecognizableSlices i n l) ≤ i ^ (i ^ 2) * 2 ^ i * (n * i ^ 2) ^ l := by
  classical
  rcases hnl with hn | rfl
  · -- `0 < n`: pad any program of length `≤ l` with identity instructions to length `l`
    let Code := ((Fin i × Fin i) → Fin i) × (Fin i → Bool) × (Fin l → Fin n × (Bool → Fin i))
    let evalCode : Code → ((Fin n → Bool) → Bool) := fun ⟨mulOp, accPred, prog⟩ x ↦
      if h1 : ∃ e : Fin i, ∀ a : Fin i, mulOp (e, a) = a ∧ mulOp (a, e) = a then
        let e₀ := Classical.choose h1
        let res := (List.finRange l).foldl
          (fun acc r ↦ mulOp (acc, (prog r).2 (x (prog r).1))) e₀
        accPred res
      else false
    have hsurj_sub : ∀ s : RecognizableSlices i n l, ∃ c : Code, evalCode c = s.1 := by
      rintro ⟨f, M, instM, instFM, hcardM, P, F, hPF, hPlen⟩
      let _ : Monoid M := instM
      let _ : Fintype M := instFM
      let eqv : M ≃ Fin i := (Fintype.equivFin M).trans (finCongr hcardM)
      let mulOp : Fin i × Fin i → Fin i := fun p ↦ eqv (eqv.symm p.1 * eqv.symm p.2)
      have hid : ∃ e : Fin i, ∀ a : Fin i, mulOp (e, a) = a ∧ mulOp (a, e) = a := by
        refine ⟨eqv 1, fun a ↦ ?_⟩
        dsimp [mulOp]
        simp
      let e₀ := Classical.choose hid
      have he₀_eq : e₀ = eqv 1 := by
        have hspec := Classical.choose_spec hid (eqv 1)
        have h1 : mulOp (e₀, eqv 1) = e₀ := by
          dsimp [mulOp]; rw [Equiv.symm_apply_apply, mul_one, Equiv.apply_symm_apply]
        exact h1.symm.trans hspec.1
      let accPred : Fin i → Bool := fun a ↦ decide (eqv.symm a ∈ F)
      let prog : Fin l → Fin n × (Bool → Fin i) := fun r ↦
        if hr : r.val < P.toList.length then
          ((P.toList[r.val]'hr).var, fun b ↦ eqv ((P.toList[r.val]'hr).select b))
        else
          (⟨0, hn⟩, fun _ ↦ eqv 1)
      refine ⟨(mulOp, accPred, prog), funext fun x ↦ ?_⟩
      dsimp [evalCode]
      simp only [hid, ↓reduceDIte]
      change accPred ((List.finRange l).foldl
        (fun acc r ↦ mulOp (acc, (prog r).2 (x (prog r).1))) e₀) = f x
      have hfold_eq : ∀ (m : ℕ) (hm : m ≤ l),
          ((List.finRange l).take m).foldl
            (fun acc r ↦ mulOp (acc, (prog r).2 (x (prog r).1))) e₀ =
            eqv (((P.toList.take m).map (fun I ↦ I.eval x)).prod) := by
        intro m; induction m with
        | zero => intro _; simp [he₀_eq]
        | succ m ihm =>
          intro hm
          have hm_lt : m < l := Nat.lt_of_succ_le hm
          have hm_fr : m < (List.finRange l).length := by simp [hm_lt]
          rw [List.take_succ_eq_append_getElem hm_fr, List.foldl_append, List.foldl_cons,
            List.foldl_nil, List.getElem_finRange, ihm (Nat.le_of_lt hm_lt)]
          dsimp [mulOp, prog]
          by_cases hr : m < P.toList.length
          · simp only [hr, ↓reduceDIte, Equiv.symm_apply_apply]
            rw [List.take_succ_eq_append_getElem hr, List.map_append, List.prod_append,
              List.map_singleton, List.prod_singleton]
            rfl
          · simp only [hr, ↓reduceDIte, Equiv.symm_apply_apply, mul_one]
            have hge : P.toList.length ≤ m := Nat.not_lt.mp hr
            rw [List.take_of_length_le (le_trans hge (Nat.le_succ m)),
              List.take_of_length_le hge]
      have hfull := hfold_eq l le_rfl
      rw [show (List.finRange l).take l = List.finRange l by simp,
        List.take_of_length_le hPlen, ← MonoidProgram.eval_eq_prod] at hfull
      rw [hfull]
      dsimp [accPred]
      rw [Equiv.symm_apply_apply]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, ← hPF x]
    let pickCode : RecognizableSlices i n l → Code := fun s ↦ Classical.choose (hsurj_sub s)
    have hpick_inj : Function.Injective pickCode := fun s₁ s₂ hEq ↦ Subtype.ext <| by
      dsimp [pickCode] at hEq
      rw [← Classical.choose_spec (hsurj_sub s₁), ← Classical.choose_spec (hsurj_sub s₂), hEq]
    have hcard_le : Fintype.card (RecognizableSlices i n l) ≤ Fintype.card Code :=
      Fintype.card_le_of_injective pickCode hpick_inj
    have hCode_card : Fintype.card Code = i ^ (i ^ 2) * 2 ^ i * (n * i ^ 2) ^ l := by
      dsimp [Code]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      rw [show i * i = i ^ 2 by ring, Nat.mul_assoc]
    rwa [hCode_card] at hcard_le
  · -- `l = 0`: at most `2` constant slices (`false` and `true`), while `i^(i^2) * 2^i * 1 ≥ 2`
    have hconst : ∀ s : RecognizableSlices i n 0, ∃ b : Bool, s.1 = fun _ ↦ b := by
      rintro ⟨f, M, instM, _, _, P, F, hPF, hPlen⟩
      let _ : Monoid M := instM
      have hP1 : P.toList = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hPlen)
      refine ⟨decide ((1 : M) ∈ F), funext fun x ↦ ?_⟩
      apply Bool.eq_iff_iff.mpr
      rw [hPF x, decide_eq_true_eq, MonoidProgram.eval_eq_prod, hP1]
      simp
    let pickB : RecognizableSlices i n 0 → Bool := fun s ↦ Classical.choose (hconst s)
    have hinjB : Function.Injective pickB := fun s₁ s₂ hEq ↦ Subtype.ext <| by
      dsimp [pickB] at hEq
      rw [Classical.choose_spec (hconst s₁), Classical.choose_spec (hconst s₂), hEq]
    have hle2 : Fintype.card (RecognizableSlices i n 0) ≤ 2 := by
      simpa using Fintype.card_le_of_injective pickB hinjB
    have hge2 : 2 ≤ i ^ (i ^ 2) * 2 ^ i * (n * i ^ 2) ^ 0 := by
      rw [pow_zero, Nat.mul_one]
      have h1 : 1 ≤ i ^ (i ^ 2) := Nat.one_le_pow _ _ hi
      have h2 : 2 ≤ 2 ^ i := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
      exact le_trans h2 (Nat.le_mul_of_pos_left _ h1)
    exact le_trans hle2 hge2

/-- All-`(n, l)` version of Claim 5.4 replacing `n` by `max n 1`. -/
theorem claim_monoid_fixed_all_n {i : ℕ} (hi : 0 < i) (n l : ℕ) :
    Fintype.card (RecognizableSlices i n l) ≤
      i ^ (i ^ 2) * 2 ^ i * (max n 1 * i ^ 2) ^ l := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst : ∀ s : RecognizableSlices i 0 l, ∃ b : Bool, s.1 = fun _ ↦ b := by
      rintro ⟨f, _, _, _, _, _, _, _, _⟩
      exact ⟨f Fin.elim0, funext fun x ↦ congrArg f (Subsingleton.elim x Fin.elim0)⟩
    let pickB : RecognizableSlices i 0 l → Bool := fun s ↦ Classical.choose (hconst s)
    have hinjB : Function.Injective pickB := fun s₁ s₂ hEq ↦ Subtype.ext <| by
      dsimp [pickB] at hEq
      rw [Classical.choose_spec (hconst s₁), Classical.choose_spec (hconst s₂), hEq]
    have hle2 : Fintype.card (RecognizableSlices i 0 l) ≤ 2 := by
      simpa using Fintype.card_le_of_injective pickB hinjB
    have hge2 : 2 ≤ i ^ (i ^ 2) * 2 ^ i * (max 0 1 * i ^ 2) ^ l := by
      have h1 : 1 ≤ i ^ (i ^ 2) := Nat.one_le_pow _ _ hi
      have h2 : 1 ≤ (max 0 1 * i ^ 2) ^ l :=
        Nat.one_le_pow _ _ (Nat.mul_pos (by decide) (Nat.pow_pos hi))
      have h3 : 2 ≤ 2 ^ i := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hi)
      calc
        2 ≤ 1 * 2 ^ i * 1 := by simp [h3]
        _ ≤ i ^ (i ^ 2) * 2 ^ i * (max 0 1 * i ^ 2) ^ l :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
    exact le_trans hle2 hge2
  · rw [Nat.max_eq_left hn]
    exact claim_monoid_fixed hi (Or.inl hn)

/-! ### 4. Cardinality of `K_{n, S_n}` (`2 ^ Nat.choose n m`) and Proposition 5.5 -/

private lemma card_orderedKTuple (n m : ℕ) :
    Fintype.card (OrderedKTuple n m) = Nat.choose n m := by
  classical
  let toFinsetK : OrderedKTuple n m → {s : Finset (Fin n) // s.card = m} := fun t ↦
    ⟨Finset.univ.image t.1, by
      rw [Finset.card_image_of_injective _ t.2.injective, Finset.card_univ, Fintype.card_fin]⟩
  let fromFinsetK : {s : Finset (Fin n) // s.card = m} → OrderedKTuple n m := fun s ↦
    let iso := s.1.orderEmbOfFin s.2
    ⟨fun q ↦ iso q, fun a b hab ↦ iso.strictMono hab⟩
  have hbij : Function.Bijective toFinsetK := by
    refine ⟨fun t₁ t₂ hEq ↦ ?_, fun s ↦ ⟨fromFinsetK s, ?_⟩⟩
    · apply Subtype.ext
      have himg : Finset.univ.image t₁.1 = Finset.univ.image t₂.1 := congrArg Subtype.val hEq
      have hrec : ∀ (k : ℕ) (hk : k < m), t₁.1 ⟨k, hk⟩ = t₂.1 ⟨k, hk⟩ := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro hk
          let qk : Fin m := ⟨k, hk⟩
          have h1 : t₁.1 qk ∈ Finset.univ.image t₂.1 := by
            rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ qk)
          obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp h1
          have hle₁ : t₂.1 qk ≤ t₁.1 qk := by
            by_contra hgt
            have hlt_r : r₂ < qk := by
              by_contra hge
              have hle_t := t₂.2.monotone (Nat.not_lt.mp hge)
              rw [hr₂] at hle_t
              exact hgt hle_t
            have hprev := ih r₂.val hlt_r r₂.isLt
            have hmono := t₁.2 hlt_r
            rw [hprev, hr₂] at hmono
            exact lt_irrefl _ hmono
          have h2 : t₂.1 qk ∈ Finset.univ.image t₁.1 := by
            rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ qk)
          obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp h2
          have hle₂ : t₁.1 qk ≤ t₂.1 qk := by
            by_contra hgt
            have hlt_r : r₁ < qk := by
              by_contra hge
              have hle_t := t₁.2.monotone (Nat.not_lt.mp hge)
              rw [hr₁] at hle_t
              exact hgt hle_t
            have hprev := ih r₁.val hlt_r r₁.isLt
            have hmono := t₂.2 hlt_r
            rw [← hprev, hr₁] at hmono
            exact lt_irrefl _ hmono
          exact le_antisymm hle₂ hle₁
      funext q
      exact hrec q.val q.isLt
    · apply Subtype.ext
      dsimp [toFinsetK, fromFinsetK]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hr := Finset.range_orderEmbOfFin s.1 s.2
      change (x ∈ Set.range (s.1.orderEmbOfFin s.2)) ↔ x ∈ s.1
      rw [hr]
      rfl
  rw [Fintype.card_of_bijective hbij, Fintype.card_finset_len, Fintype.card_fin]

private lemma kSetSlice_injective {n m : ℕ} :
    Function.Injective (fun S : Finset (OrderedKTuple n m) ↦
      (kSetLang n m (S : Set (OrderedKTuple n m))).slice n) := by
  classical
  intro S₁ S₂ hEq
  ext t
  let x_t : Fin n → Bool := fun j ↦ decide (∃ q : Fin m, t.1 q = j)
  have ht_first : HasFirstKOnes x_t t := by
    refine ⟨fun q ↦ ⟨Nat.zero_le _, ?_⟩, fun q j _ hj_lt hxj ↦ ?_⟩
    · dsimp [x_t]
      exact decide_eq_true ⟨q, rfl⟩
    · dsimp [x_t] at hxj
      obtain ⟨q', rfl⟩ := of_decide_eq_true hxj
      refine ⟨q', ?_, rfl⟩
      by_contra hge
      have hle : t.1 q ≤ t.1 q' := t.2.monotone (Nat.not_lt.mp hge)
      exact absurd hj_lt (not_lt_of_ge hle)
  have h1 := congrFun hEq x_t
  dsimp only at h1
  have hiff : (kSetLang n m (S₁ : Set _)).slice n x_t = true ↔
      (kSetLang n m (S₂ : Set _)).slice n x_t = true := by rw [h1]
  rw [slice_kSetLang, slice_kSetLang] at hiff
  constructor
  · intro ht₁
    obtain ⟨t₂, ht₂, hfirst₂⟩ := hiff.mp ⟨t, ht₁, ht_first⟩
    rwa [hasFirstKOnes_unique ht_first hfirst₂]
  · intro ht₂
    obtain ⟨t₁, ht₁, hfirst₁⟩ := hiff.mpr ⟨t, ht₂, ht_first⟩
    rwa [hasFirstKOnes_unique ht_first hfirst₁]

private lemma choose_two_pow_lower {m r : ℕ} (hm : 1 ≤ m) (hr : m + 1 ≤ r) :
    2 ^ (m * (r - 1) - m * m) ≤ Nat.choose (2 ^ r) m := by
  have h2r : 2 * m ≤ 2 ^ r := by
    have h1 : ∀ t : ℕ, 2 * t ≤ 2 ^ (t + 1) := by
      intro t; induction t with
      | zero => decide
      | succ t ih =>
        rw [pow_succ', Nat.mul_succ]
        have hpos : 2 ≤ 2 ^ (t + 1) :=
          le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (Nat.succ_pos t))
        omega
    exact le_trans (h1 m) (Nat.pow_le_pow_right (by decide) hr)
  have hdesc : (2 ^ (r - 1)) ^ m ≤ (2 ^ r).descFactorial m := by
    have hhalf : 2 ^ (r - 1) ≤ 2 ^ r - m := by
      have hr_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']
      omega
    have hstep : ∀ k : ℕ, k ≤ m → (2 ^ (r - 1)) ^ k ≤ (2 ^ r).descFactorial k := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Nat.descFactorial_succ, pow_succ']
        refine Nat.mul_le_mul ?_ (ih (Nat.le_of_succ_le hk))
        omega
    exact hstep m le_rfl
  have hfact_le : m.factorial ≤ 2 ^ (m * m) := by
    have h1 : m.factorial ≤ m ^ m := Nat.factorial_le_pow m
    have h2 : m ≤ 2 ^ m := le_of_lt m.lt_two_pow_self
    calc
      m.factorial ≤ m ^ m := h1
      _ ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left h2 m
      _ = 2 ^ (m * m) := (pow_mul 2 m m).symm
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← pow_mul, Nat.mul_comm (r - 1) m] at hdesc
  by_cases hsub : m * m ≤ m * (r - 1)
  · have hmul : 2 ^ (m * m) * 2 ^ (m * (r - 1) - m * m) = 2 ^ (m * (r - 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hsub]
    have hcomp : m.factorial * 2 ^ (m * (r - 1) - m * m) ≤ m.factorial * Nat.choose (2 ^ r) m :=
      le_trans (Nat.mul_le_mul_right _ hfact_le) (hmul.symm ▸ hdesc)
    exact Nat.le_of_mul_le_mul_left hcomp (Nat.factorial_pos m)
  · rw [show m * (r - 1) - m * m = 0 by omega, pow_zero]
    exact Nat.choose_pos (le_trans (by omega : m ≤ 2 * m) h2r)

private lemma exists_hard_kSet_slice {m : ℕ} (hm : 1 ≤ m) (j N_min : ℕ) (hj : 1 ≤ j) :
    ∃ (n : ℕ) (T : Set (OrderedKTuple n m)),
      N_min < n ∧
      ∀ (i : ℕ), 1 ≤ i → i ≤ j →
        ((kSetLang n m T).slice n) ∉ RecognizableSlices i n (j * n ^ (m - 1) + j) := by
  classical
  let C₁ : ℕ := j ^ 2 + 1 + j + 6 * j
  let R₀ : ℕ := max N_min (4 * C₁ + 2 * (m + m * m) + 12)
  let n : ℕ := 2 ^ R₀
  have hR_ge_j : j ≤ R₀ := by dsimp [R₀, C₁]; omega
  have hR_pos : 1 ≤ R₀ := le_trans hj hR_ge_j
  have hn_pos : 0 < n := Nat.pow_pos (by decide)
  have hN_lt_n : N_min < n := lt_of_le_of_lt (Nat.le_max_left _ _) R₀.lt_two_pow_self
  let l := j * n ^ (m - 1) + j
  let AllRec : Finset ((Fin n → Bool) → Bool) :=
    (Finset.Icc 1 j).biUnion fun i ↦ (Finset.univ : Finset (RecognizableSlices i n l)).image
      Subtype.val
  have hj_le_2R : j ≤ 2 ^ R₀ := le_trans hR_ge_j (le_of_lt R₀.lt_two_pow_self)
  have hsum_card : AllRec.card < 2 ^ Nat.choose n m := by
    have hbi : AllRec.card ≤ ∑ i ∈ Finset.Icc 1 j, Fintype.card (RecognizableSlices i n l) := by
      dsimp [AllRec]
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun i _ ↦ ?_)
      exact le_trans Finset.card_image_le (by simp)
    have hterm : ∀ i ∈ Finset.Icc 1 j,
        Fintype.card (RecognizableSlices i n l) ≤
          j ^ (j ^ 2) * 2 ^ j * (n * j ^ 2) ^ l := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      refine le_trans (claim_monoid_fixed hi.1 (Or.inl hn_pos)) ?_
      refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left n (Nat.pow_le_pow_left hi.2 2)) l)
      exact Nat.mul_le_mul
        (le_trans (Nat.pow_le_pow_left hi.2 (i ^ 2))
          (Nat.pow_le_pow_right hj (Nat.pow_le_pow_left hi.2 2)))
        (Nat.pow_le_pow_right (by decide) hi.2)
    have hsum_le : AllRec.card ≤ j * (j ^ (j ^ 2) * 2 ^ j * (n * j ^ 2) ^ l) := by
      refine le_trans hbi ?_
      calc
        ∑ i ∈ Finset.Icc 1 j, Fintype.card (RecognizableSlices i n l) ≤
            ∑ _ ∈ Finset.Icc 1 j, (j ^ (j ^ 2) * 2 ^ j * (n * j ^ 2) ^ l) :=
          Finset.sum_le_sum hterm
        _ = j * (j ^ (j ^ 2) * 2 ^ j * (n * j ^ 2) ^ l) := by simp
    have hpow2_lhs : j * (j ^ (j ^ 2) * 2 ^ j * (n * j ^ 2) ^ l) ≤
        2 ^ (C₁ * R₀ * (2 ^ (m - 1)) ^ R₀) := by
      have h1 : j * j ^ (j ^ 2) ≤ 2 ^ (R₀ * (j ^ 2 + 1)) := by
        rw [← pow_succ', pow_mul]
        exact Nat.pow_le_pow_left hj_le_2R _
      have h2 : (n * j ^ 2) ^ l ≤ 2 ^ (3 * R₀ * l) := by
        have hnj : n * j ^ 2 ≤ 2 ^ (3 * R₀) := by
          calc
            2 ^ R₀ * j ^ 2 ≤ 2 ^ R₀ * (2 ^ R₀) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj_le_2R 2)
            _ = 2 ^ (3 * R₀) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        calc
          (n * j ^ 2) ^ l ≤ (2 ^ (3 * R₀)) ^ l := Nat.pow_le_pow_left hnj l
          _ = 2 ^ (3 * R₀ * l) := (pow_mul 2 (3 * R₀) l).symm
      have hl_eq : l = j * (2 ^ (m - 1)) ^ R₀ + j := by
        dsimp [l, n]
        rw [← pow_mul, Nat.mul_comm R₀ (m - 1), pow_mul]
      have hexp_le : R₀ * (j ^ 2 + 1) + j + 3 * R₀ * l ≤ C₁ * R₀ * (2 ^ (m - 1)) ^ R₀ := by
        rw [hl_eq]
        have hpos_p : 1 ≤ (2 ^ (m - 1)) ^ R₀ := Nat.one_le_pow _ _ (Nat.pow_pos (by decide))
        have hlin : R₀ * (j ^ 2 + 1) + j + 3 * R₀ * j ≤ (j ^ 2 + 1 + j + 3 * j) * R₀ := by
          have : j ≤ j * R₀ := Nat.le_mul_of_pos_right j hR_pos
          nlinarith
        have hmain_exp : R₀ * (j ^ 2 + 1) + j + 3 * R₀ * (j * (2 ^ (m - 1)) ^ R₀ + j) =
            (R₀ * (j ^ 2 + 1) + j + 3 * R₀ * j) + 3 * j * R₀ * (2 ^ (m - 1)) ^ R₀ := by ring
        rw [hmain_exp]
        calc
          (R₀ * (j ^ 2 + 1) + j + 3 * R₀ * j) + 3 * j * R₀ * (2 ^ (m - 1)) ^ R₀ ≤
              (j ^ 2 + 1 + j + 3 * j) * R₀ * (2 ^ (m - 1)) ^ R₀ +
                3 * j * R₀ * (2 ^ (m - 1)) ^ R₀ :=
            Nat.add_le_add_right
              (le_trans (by simpa using hlin) (Nat.le_mul_of_pos_right _ hpos_p)) _
          _ ≤ C₁ * R₀ * (2 ^ (m - 1)) ^ R₀ := by dsimp [C₁]; nlinarith
      calc
        j * (j ^ (j ^ 2) * 2 ^ j * (n * j ^ 2) ^ l) =
            (j * j ^ (j ^ 2)) * 2 ^ j * (n * j ^ 2) ^ l := by ring
        _ ≤ 2 ^ (R₀ * (j ^ 2 + 1)) * 2 ^ j * 2 ^ (3 * R₀ * l) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
        _ = 2 ^ (R₀ * (j ^ 2 + 1) + j + 3 * R₀ * l) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (C₁ * R₀ * (2 ^ (m - 1)) ^ R₀) := Nat.pow_le_pow_right (by decide) hexp_le
    have hchoose_ge : C₁ * R₀ * (2 ^ (m - 1)) ^ R₀ < Nat.choose n m := by
      have hr_ge : m + 1 ≤ R₀ := by dsimp [R₀]; omega
      have hlow := choose_two_pow_lower hm hr_ge
      let D := R₀ - m - m * m
      have hexp_split : m * (R₀ - 1) - m * m = D + (m - 1) * R₀ := by
        dsimp [D]
        have hmR : R₀ ≤ m * R₀ := Nat.le_mul_of_pos_left R₀ hm
        have hsum_le : m + m * m ≤ R₀ := by dsimp [R₀]; omega
        rw [Nat.mul_sub, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
        omega
      have h2pow_split : 2 ^ (D + (m - 1) * R₀) = 2 ^ D * (2 ^ (m - 1)) ^ R₀ := by
        rw [pow_add, pow_mul]
      have hC_lt_2D : C₁ * R₀ < 2 ^ D := by
        have hD_half : R₀ ≤ 2 * D := by
          have : 4 * C₁ + 2 * (m + m * m) + 12 ≤ R₀ := Nat.le_max_right _ _
          dsimp [D]; omega
        have hD_ge5 : 5 ≤ D := by
          have : 4 * C₁ + 2 * (m + m * m) + 12 ≤ R₀ := Nat.le_max_right _ _
          dsimp [D, C₁] at *; omega
        have hsq : ∀ d : ℕ, 5 ≤ d → d * d < 2 ^ d := by
          intro d; induction d with
          | zero => intro h; omega
          | succ d ih =>
            intro hd
            by_cases hd5 : d = 4
            · subst hd5; decide
            · have ih' := ih (by omega)
              rw [pow_succ']
              have hlin : (d + 1) * (d + 1) ≤ 2 * (d * d) := by nlinarith
              omega
        have hCR_le_DD : C₁ * R₀ ≤ D * D := by
          have hC_le : 2 * C₁ ≤ D := by
            have : 4 * C₁ + 2 * (m + m * m) + 12 ≤ R₀ := Nat.le_max_right _ _
            have : m ≤ m * m := Nat.le_mul_self m
            dsimp [D]; omega
          calc
            C₁ * R₀ ≤ C₁ * (2 * D) := Nat.mul_le_mul_left C₁ hD_half
            _ = (2 * C₁) * D := by ring
            _ ≤ D * D := Nat.mul_le_mul_right D hC_le
        exact lt_of_le_of_lt hCR_le_DD (hsq D hD_ge5)
      have hpos_base : 0 < (2 ^ (m - 1)) ^ R₀ := Nat.pow_pos (Nat.pow_pos (by decide))
      calc
        C₁ * R₀ * (2 ^ (m - 1)) ^ R₀ < 2 ^ D * (2 ^ (m - 1)) ^ R₀ :=
          Nat.mul_lt_mul_of_pos_right hC_lt_2D hpos_base
        _ = 2 ^ (m * (R₀ - 1) - m * m) := by rw [← h2pow_split, ← hexp_split]
        _ ≤ Nat.choose n m := hlow
    exact lt_of_le_of_lt (le_trans hsum_le hpow2_lhs)
      (Nat.pow_lt_pow_right (by decide) hchoose_ge)
  -- Pigeonhole: `Finset.univ : Finset (Finset (OrderedKTuple n m))` has card `2 ^ choose n m`
  let AllK : Finset ((Fin n → Bool) → Bool) :=
    (Finset.univ : Finset (Finset (OrderedKTuple n m))).image
      (fun S : Finset (OrderedKTuple n m) ↦ (kSetLang n m (S : Set _)).slice n)
  have hAllK_card : AllK.card = 2 ^ Nat.choose n m := by
    dsimp [AllK]
    rw [Finset.card_image_of_injective _ kSetSlice_injective, Finset.card_univ,
      Fintype.card_finset, card_orderedKTuple]
  have hnot_sub : ¬ AllK ⊆ AllRec := fun hsub ↦
    not_le_of_gt (hAllK_card ▸ hsum_card) (Finset.card_le_card hsub)
  obtain ⟨f_hard, hf_in, hf_out⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨S_hard, _, hS_eq⟩ := Finset.mem_image.mp hf_in
  refine ⟨n, (S_hard : Set _), hN_lt_n, fun i hi1 hij hmem ↦ hf_out ?_⟩
  dsimp [AllRec]
  rw [Finset.mem_biUnion]
  refine ⟨i, Finset.mem_Icc.mpr ⟨hi1, hij⟩, ?_⟩
  rw [Finset.mem_image]
  exact ⟨⟨f_hard, hS_eq ▸ hmem⟩, Finset.mem_univ _, rfl⟩

private lemma progLengthBound_mono_variety {α : Type*} {V₁ V₂ : MonoidVariety} {b : ℕ → ℕ}
    (hV : V₁ ≤ V₂) : ProgLengthBound α V₁ b ⊆ ProgLengthBound α V₂ b := by
  rintro L ⟨M, instM, instF, hVM, hrest⟩
  exact ⟨M, instM, instF, MonoidVariety.contains_mono hV hVM, hrest⟩

private lemma progLengthBound_pow_mono (α : Type*) (V : MonoidVariety) (d : ℕ) :
    ProgLengthBound α V (· ^ d) ⊆ ProgLengthBound α V (· ^ (d + 1)) := by
  rintro L ⟨M, instM, instF, hVM, c, d₀, hP⟩
  refine ⟨M, instM, instF, hVM, c, c + d₀, fun n ↦ ?_⟩
  obtain ⟨P, S, hPS, hlen⟩ := hP n
  dsimp only at hlen
  refine ⟨P, S, hPS, le_trans hlen ?_⟩
  dsimp only
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases d with _ | d'
    · simp
    · rw [zero_pow (by omega), Nat.mul_zero, zero_pow (by omega), Nat.mul_zero]
      omega
  · have hpow : n ^ d ≤ n ^ (d + 1) := Nat.pow_le_pow_right hn (Nat.le_succ d)
    have hmul := Nat.mul_le_mul_left c hpow
    omega

private lemma sep_zero_one :
    starSetLang ({true} : Set Bool) ∈ ProgLengthBound Bool (daParamVariety 0) (· ^ 1) ∧
    starSetLang ({true} : Set Bool) ∉ ProgLengthBound Bool MonoidVariety.all (· ^ 0) := by
  let L₀ : _root_.Language Bool := starSetLang {true}
  have hSUL : IsSUL Bool 0 L₀ := .of_sum (.base {true})
  have hreg : L₀.IsRegular := hSUL.isRegular
  let M₀ := L₀.SyntacticMonoid
  have _ : Finite M₀ := (_root_.Language.IsRegular.iff_finite_syntacticMonoid L₀).mp hreg
  have hVM₀ : (daParamVariety 0).Contains M₀ := daParamVariety_contains_syntacticMonoid hSUL
  let η := L₀.homSyntacticMonoid
  let F : Set M₀ := (η ∘ FreeMonoid.ofList) '' L₀
  refine ⟨⟨M₀, inferInstance, inferInstance, hVM₀, 1, 0, fun n ↦ ?_⟩, ?_⟩
  · let P : MonoidProgram (Fin n) Bool M₀ :=
      FreeMonoid.ofList (List.ofFn fun i : Fin n ↦ ⟨i, fun b ↦ η (FreeMonoid.of b)⟩)
    refine ⟨P, F, fun x ↦ ?_, by simp [P]⟩
    rw [Language.slice_eq_true_iff, MonoidProgram.eval_eq_prod]
    have hprod : (P.toList.map fun I ↦ I.eval x).prod =
        η (FreeMonoid.ofList (List.ofFn x)) := by
      dsimp [P]
      rw [List.map_ofFn]
      have h1 : ∀ (m : ℕ) (g : Fin m → Bool),
          (List.ofFn fun i : Fin m ↦ η (FreeMonoid.of (g i))).prod =
            η (FreeMonoid.ofList (List.ofFn g)) := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro g
          rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ g i.succ), List.ofFn_succ,
            ← List.singleton_append, FreeMonoid.ofList_append, map_mul]
          rfl
      exact h1 n x
    rw [hprod]
    refine ⟨fun hw ↦ ⟨_, hw, rfl⟩, ?_⟩
    rintro ⟨y, hy, heq⟩
    have hmy := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
    simp only [List.nil_append, List.append_nil] at hmy
    exact hmy.mp hy
  · rintro ⟨M, instM, _, _, c, d₀, hP⟩
    let _ : Monoid M := instM
    let n := c + d₀ + 1
    obtain ⟨P, S, hPS, hPlen⟩ := hP n
    simp only [pow_zero, Nat.mul_one] at hPlen
    classical
    let Vars : Finset (Fin n) := (P.toList.map Instruction.var).toFinset
    have hVars_lt : Vars.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc
        Vars.card ≤ (P.toList.map Instruction.var).length := List.toFinset_card_le _
        _ = P.toList.length := List.length_map _
        _ ≤ c + d₀ := hPlen
        _ < n := Nat.lt_succ_self _
    have hnot_univ : ¬ Finset.univ ⊆ Vars := fun h ↦ not_le_of_gt hVars_lt (Finset.card_le_card h)
    obtain ⟨i₀, _, hi₀_out⟩ := Finset.not_subset.mp hnot_univ
    let x₁ : Fin n → Bool := fun _ ↦ true
    let x₂ : Fin n → Bool := Function.update x₁ i₀ false
    have hPeval : P.eval x₁ = P.eval x₂ := by
      rw [MonoidProgram.eval_eq_prod, MonoidProgram.eval_eq_prod]
      congr 1
      refine List.map_congr_left fun I hI ↦ ?_
      have hvar_in : I.var ∈ Vars :=
        List.mem_toFinset.mpr (List.mem_map_of_mem hI)
      have hne : I.var ≠ i₀ := fun hEq ↦ hi₀_out (hEq ▸ hvar_in)
      dsimp [Instruction.eval, x₂]
      rw [Function.update_of_ne hne]
    have hx₁_true : L₀.slice n x₁ = true := by
      rw [Language.slice_eq_true_iff]
      intro b hb
      rw [List.mem_ofFn] at hb
      rcases hb with ⟨_, rfl⟩
      rfl
    have hx₂_false : L₀.slice n x₂ = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      have hmem := Language.slice_eq_true_iff.mp htrue
      have hfalse_in : false ∈ List.ofFn x₂ := by
        rw [List.mem_ofFn]
        exact ⟨i₀, by simp [x₂]⟩
      exact Bool.false_ne_true (hmem false hfalse_in)
    have h1 := (hPS x₁).mp hx₁_true
    rw [hPeval, ← hPS x₂, hx₂_false] at h1
    cases h1

private lemma sep_pos_degree {d : ℕ} (_hd : 1 ≤ d) :
    ∃ L : _root_.Language Bool,
      L ∈ ProgLengthBound Bool (daParamVariety (d + 1)) (· ^ (d + 1)) ∧
      L ∉ ProgLengthBound Bool MonoidVariety.all (· ^ d) := by
  classical
  let m := d + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 d
  -- Construct a strictly increasing sequence `nSeq : ℕ → ℕ` and hard `m`-sets `TSeq`
  let stepChoice : (ℕ × ℕ) → (Σ n : ℕ, Set (OrderedKTuple n m)) := fun ⟨j, prevN⟩ ↦
    let hex := exists_hard_kSet_slice hm (j + 1) prevN (Nat.succ_pos j)
    ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex)⟩
  let seqPair : ℕ → Σ n : ℕ, Set (OrderedKTuple n m) := fun j ↦
    Nat.rec (stepChoice (0, 0)) (fun j' prev ↦ stepChoice (j' + 1, prev.1)) j
  have hseq_spec : ∀ j : ℕ,
      (match j with | 0 => 0 | j' + 1 => (seqPair j').1) < (seqPair j).1 ∧
      ∀ (i : ℕ), 1 ≤ i → i ≤ j + 1 →
        ((kSetLang (seqPair j).1 m (seqPair j).2).slice (seqPair j).1) ∉
          RecognizableSlices i (seqPair j).1 ((j + 1) * (seqPair j).1 ^ (m - 1) + (j + 1)) := by
    intro j
    cases j with
    | zero =>
      dsimp [seqPair, stepChoice]
      exact Classical.choose_spec (Classical.choose_spec
        (exists_hard_kSet_slice hm 1 0 Nat.one_pos))
    | succ j' =>
      dsimp [seqPair, stepChoice]
      exact Classical.choose_spec (Classical.choose_spec
        (exists_hard_kSet_slice hm (j' + 2) (seqPair j').1 (Nat.succ_pos _)))
  have hstrictMono_n : StrictMono (fun j : ℕ ↦ (seqPair j).1) :=
    strictMono_nat_of_lt_succ fun j ↦ (hseq_spec (j + 1)).1
  let Δ : ∀ n : ℕ, Set (OrderedKTuple n m) := fun n ↦
    if h : ∃ j : ℕ, (seqPair j).1 = n then
      let j₀ := Classical.choose h
      (Classical.choose_spec h) ▸ (seqPair j₀).2
    else ∅
  have hΔ_at : ∀ j : ℕ, Δ (seqPair j).1 = (seqPair j).2 := fun j ↦ by
    have hex : ∃ j' : ℕ, (seqPair j').1 = (seqPair j).1 := ⟨j, rfl⟩
    dsimp [Δ]
    simp only [hex, ↓reduceDIte]
    have hjeq : Classical.choose hex = j :=
      hstrictMono_n.injective (Classical.choose_spec hex)
    have hcast : ∀ (j₀ : ℕ) (hj₀ : j₀ = j) (heq : (seqPair j₀).1 = (seqPair j).1),
        heq ▸ (seqPair j₀).2 = (seqPair j).2 := by
      rintro _ rfl heq; cases heq; rfl
    exact hcast (Classical.choose hex) hjeq (Classical.choose_spec hex)
  let L := kSetSeqLang m Δ
  refine ⟨L, ?_, ?_⟩
  · -- Upper bound via Proposition 5.3 (`prop_upper_bound`)
    obtain ⟨M_m, instMm, instFm, hVMm, hPm⟩ := prop_upper_bound hm
    refine ⟨M_m, instMm, instFm, hVMm, 4, 0, fun n ↦ ?_⟩
    obtain ⟨P, F, hPF, hPlen⟩ := hPm n (Δ n)
    refine ⟨P, F, fun x ↦ ?_, by simpa using hPlen⟩
    rw [slice_kSetSeqLang, ← slice_kSetLang]
    exact hPF x
  · -- Lower bound via Claim 5.4 diagonalization
    rintro ⟨M, instM, instFM, _, c, d₀, hP⟩
    let _ : Monoid M := instM
    let _ : Fintype M := Fintype.ofFinite M
    have hi_pos : 1 ≤ Fintype.card M := Fintype.card_pos
    let j := max (Fintype.card M) (max c d₀)
    let nj := (seqPair j).1
    obtain ⟨P, F, hPF, hPlen⟩ := hP nj
    have hj1_ge_card : Fintype.card M ≤ j + 1 :=
      le_trans (Nat.le_max_left _ _) (Nat.le_succ j)
    have hPlen_j : P.toList.length ≤ (j + 1) * nj ^ (m - 1) + (j + 1) := by
      have hc_le : c ≤ j + 1 :=
        le_trans (le_trans (Nat.le_max_left c d₀) (Nat.le_max_right _ _)) (Nat.le_succ j)
      have hd₀_le : d₀ ≤ j + 1 :=
        le_trans (le_trans (Nat.le_max_right c d₀) (Nat.le_max_right _ _)) (Nat.le_succ j)
      have hsub_m : m - 1 = d := rfl
      rw [hsub_m]
      exact le_trans hPlen (Nat.add_le_add (Nat.mul_le_mul_right _ hc_le) hd₀_le)
    have hrec_mem : ((kSetLang nj m (seqPair j).2).slice nj) ∈
        RecognizableSlices (Fintype.card M) nj ((j + 1) * nj ^ (m - 1) + (j + 1)) := by
      refine ⟨M, instM, inferInstance, rfl, P, F, fun x ↦ ?_, hPlen_j⟩
      rw [slice_kSetLang, ← hΔ_at j, ← slice_kSetSeqLang]
      exact hPF x
    exact (hseq_spec j).2 (Fintype.card M) hi_pos hj1_ge_card hrec_mem

/-- **Proposition 5.5 (part 2, Section 5.2, p. 25)**: for all `k, d : ℕ` with
`d ≤ max (k - 1) 0` (equivalently `d ≤ k - 1`),
`ProgLengthBound Bool (daParamVariety k) (· ^ d) ⊂
  ProgLengthBound Bool (daParamVariety k) (· ^ (d + 1))`. -/
theorem strict_hierarchy_daParamVariety (k d : ℕ) (hd : d ≤ max (k - 1) 0) :
    ProgLengthBound Bool (daParamVariety k) (· ^ d) ⊂
      ProgLengthBound Bool (daParamVariety k) (· ^ (d + 1)) := by
  have hk_le_all : daParamVariety k ≤ MonoidVariety.all :=
    le_trans (daParamVariety_le_da k)
      (le_trans MonoidVariety.da_le_aperiodic MonoidVariety.aperiodic_le_all)
  refine ⟨progLengthBound_pow_mono Bool (daParamVariety k) d, fun hsub ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · obtain ⟨hL_in, hL_out⟩ := sep_zero_one
    have hL_in_k : starSetLang ({true} : Set Bool) ∈
        ProgLengthBound Bool (daParamVariety k) (· ^ 1) :=
      progLengthBound_mono_variety (daParamVariety_mono (Nat.zero_le k)) hL_in
    exact hL_out (progLengthBound_mono_variety hk_le_all (hsub hL_in_k))
  · have hdk : d + 1 ≤ k := by omega
    obtain ⟨L, hL_in, hL_out⟩ := sep_pos_degree hd_pos
    have hL_in_k : L ∈ ProgLengthBound Bool (daParamVariety k) (· ^ (d + 1)) :=
      progLengthBound_mono_variety (daParamVariety_mono hdk) hL_in
    exact hL_out (progLengthBound_mono_variety hk_le_all (hsub hL_in_k))

/-- **Proposition 5.5 (part 1, Section 5.2, p. 25)**: for every `k : ℕ`,
`ProgLengthBound Bool MonoidVariety.da (· ^ k) ⊂
  ProgLengthBound Bool MonoidVariety.da (· ^ (k + 1))`. -/
theorem strict_hierarchy_da (k : ℕ) :
    ProgLengthBound Bool MonoidVariety.da (· ^ k) ⊂
      ProgLengthBound Bool MonoidVariety.da (· ^ (k + 1)) := by
  have hda_le_all : MonoidVariety.da ≤ MonoidVariety.all :=
    le_trans MonoidVariety.da_le_aperiodic MonoidVariety.aperiodic_le_all
  refine ⟨progLengthBound_pow_mono Bool MonoidVariety.da k, fun hsub ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · obtain ⟨hL_in, hL_out⟩ := sep_zero_one
    have hL_in_da : starSetLang ({true} : Set Bool) ∈
        ProgLengthBound Bool MonoidVariety.da (· ^ 1) :=
      progLengthBound_mono_variety (daParamVariety_le_da 0) hL_in
    exact hL_out (progLengthBound_mono_variety hda_le_all (hsub hL_in_da))
  · obtain ⟨L, hL_in, hL_out⟩ := sep_pos_degree hk_pos
    have hL_in_da : L ∈ ProgLengthBound Bool MonoidVariety.da (· ^ (k + 1)) :=
      progLengthBound_mono_variety (daParamVariety_le_da (k + 1)) hL_in
    exact hL_out (progLengthBound_mono_variety hda_le_all (hsub hL_in_da))

end Papers.arxiv_2101_07495
