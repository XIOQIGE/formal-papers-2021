module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miikka Vilander, "Games for Succinctness of Regular Expressions", arXiv:2109.08324 (v1),
https://arxiv.org/abs/2109.08324 (also published in EPTCS 346, 2021, pp. 258-272,
doi:10.4204/EPTCS.346.17). Original paper copyright (c) 2021 Miikka Vilander, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2109_08324.RESAndRESFS

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Run-Length Chain Equivalence and the Star-Free Long-Chain Lemma

This module formalizes run-length chain equivalence (`ChainEquiv`, `ChainDiff`) and
**Lemma 3.5 (`\label{lemma:cup}`)** of Miikka Vilander, *Games for Succinctness of Regular
Expressions* (`arXiv:2109.08324v1`): in a star-free position `(k, 0, A, B)` of $\mathrm{GRES}$ or
$\mathrm{RESFS}$, if words $w \in A$ and $w' \in B$ differ only by lengths of one or more chains of
symbols, each of length strictly greater than $k$ in both words, then Delilah has a winning
strategy from `(k, 0, A, B)`.

All declarations live in `Papers.arxiv_2109_08324`.

## Main declarations

- `ChainEquiv`: inductive `k`-chain equivalence on words (`List α`).
- `ChainDiff`: strict chain-difference relation (`ChainEquiv k w w' ∧ w ≠ w'`).
- `ChainEquiv.split`: splitting lemma decomposing `ChainEquiv (k₁ + k₂ + 1) (w₁ ++ w₂) w'` into
  matched `ChainEquiv k₁` and `ChainEquiv k₂` parts.
- `GRES.delilahWins_of_chainEquiv`, `GRES.delilahWins_of_chainDiff`:
  **Lemma 3.5 (`\label{lemma:cup}`)** for $\mathrm{GRES}$.
- `RESFS.delilahWins_of_chainEquiv`, `RESFS.delilahWins_of_chainDiff`:
  **Lemma 3.5 (`\label{lemma:cup}`)** for $\mathrm{RESFS}$.

## Source correspondence

Corresponds to Section 3 of `regame.tex`:
- `\label{lemma:cup}` — `GRES.delilahWins_of_chainDiff`, `RESFS.delilahWins_of_chainDiff`.
-/

@[expose] public section

namespace Papers.arxiv_2109_08324

open scoped Computability

section ChainEquiv

variable {α : Type*}

/-- Two words `w` and `w'` are `k`-chain-equivalent (`ChainEquiv k w w'`) if they can be
decomposed into the same number of corresponding blocks, where each block is either identical in
both words or is a chain `List.replicate m a` vs. `List.replicate m' a` of the same symbol `a`
with both lengths strictly greater than `k`. -/
inductive ChainEquiv (k : ℕ) : List α → List α → Prop
  | nil : ChainEquiv k [] []
  | cons_eq {u v w w' : List α} (h : u = v) (ht : ChainEquiv k w w') :
      ChainEquiv k (u ++ w) (v ++ w')
  | cons_chain {a : α} {m m' : ℕ} {w w' : List α}
      (hm : k < m) (hm' : k < m') (ht : ChainEquiv k w w') :
      ChainEquiv k (List.replicate m a ++ w) (List.replicate m' a ++ w')

/-- Strict chain-difference hypothesis of Lemma 3.5 (`\label{lemma:cup}`): `w` and `w'` differ
only by lengths of one or more chains of symbols, each of length strictly greater than `k` in both
words. -/
def ChainDiff (k : ℕ) (w w' : List α) : Prop :=
  ChainEquiv k w w' ∧ w ≠ w'

lemma chainDiff_def (k : ℕ) (w w' : List α) :
    ChainDiff k w w' ↔ ChainEquiv k w w' ∧ w ≠ w' := Iff.rfl

/-- Reflexivity of `ChainEquiv`. -/
theorem chainEquiv_refl (k : ℕ) (w : List α) : ChainEquiv k w w := by
  simpa using ChainEquiv.cons_eq (k := k) (w := []) (w' := []) rfl .nil

/-- Symmetry of `ChainEquiv`. -/
theorem ChainEquiv.symm {k : ℕ} {w w' : List α} (h : ChainEquiv k w w') :
    ChainEquiv k w' w := by
  induction h with
  | nil => exact .nil
  | cons_eq heq _ ih => exact .cons_eq heq.symm ih
  | cons_chain hm hm' _ ih => exact .cons_chain hm' hm ih

/-- Downward monotonicity of `ChainEquiv` in the threshold `k`. -/
theorem ChainEquiv.mono {k k' : ℕ} {w w' : List α} (h : ChainEquiv k w w') (hle : k' ≤ k) :
    ChainEquiv k' w w' := by
  induction h with
  | nil => exact .nil
  | cons_eq heq _ ih => exact .cons_eq heq ih
  | cons_chain hm hm' _ ih => exact .cons_chain (lt_of_le_of_lt hle hm) (lt_of_le_of_lt hle hm') ih

/-- Concatenation preserves `ChainEquiv`. -/
theorem ChainEquiv.append {k : ℕ} {u u' v v' : List α}
    (hu : ChainEquiv k u u') (hv : ChainEquiv k v v') :
    ChainEquiv k (u ++ v) (u' ++ v') := by
  induction hu with
  | nil => simpa using hv
  | cons_eq heq _ ih =>
    simpa [List.append_assoc] using ChainEquiv.cons_eq heq ih
  | cons_chain hm hm' _ ih =>
    simpa [List.append_assoc] using ChainEquiv.cons_chain hm hm' ih

/-- A single differing chain of lengths `m > k` and `m' > k` gives `ChainEquiv k`. -/
theorem chainEquiv_of_single_chain {k m m' : ℕ} (u v : List α) (a : α)
    (hm : k < m) (hm' : k < m') :
    ChainEquiv k (u ++ List.replicate m a ++ v) (u ++ List.replicate m' a ++ v) := by
  simpa [List.append_assoc] using
    ChainEquiv.cons_eq rfl (ChainEquiv.cons_chain hm hm' (chainEquiv_refl k v))

/-- A word of length at most `1` is `ChainEquiv k`-equivalent only to itself whenever `k > 0`. -/
theorem ChainEquiv.eq_of_length_le_one {k : ℕ} {w w' : List α}
    (hk : 0 < k) (h : ChainEquiv k w w') (hlen : w.length ≤ 1) : w = w' := by
  induction h with
  | nil => rfl
  | @cons_eq u v t t' heq _ ih =>
    subst heq
    simp only [List.length_append] at hlen
    have : t = t' := ih (by omega)
    rw [this]
  | @cons_chain a m m' t t' hm hm' _ _ =>
    simp only [List.length_append, List.length_replicate] at hlen
    omega

/-- Splitting lemma for `ChainEquiv`: if `ChainEquiv (k₁ + k₂ + 1) w w'` and `w = w₁ ++ w₂`,
then there exists a split `w' = w₁' ++ w₂'` such that `ChainEquiv k₁ w₁ w₁'` and
`ChainEquiv k₂ w₂ w₂'`. -/
theorem ChainEquiv.split {k₁ k₂ : ℕ} {w w' w₁ w₂ : List α}
    (h : ChainEquiv (k₁ + k₂ + 1) w w') (hcat : w₁ ++ w₂ = w) :
    ∃ w₁' w₂' : List α, w₁' ++ w₂' = w' ∧ ChainEquiv k₁ w₁ w₁' ∧ ChainEquiv k₂ w₂ w₂' := by
  induction h generalizing w₁ w₂ with
  | nil =>
    have h1 : w₁ = [] := by
      have := congrArg List.length hcat
      simp only [List.length_append, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have h2 : w₂ = [] := by subst h1; simpa using hcat
    subst h1; subst h2
    exact ⟨[], [], rfl, .nil, .nil⟩
  | @cons_eq u v t t' heq ht ih =>
    subst heq
    rcases List.append_eq_append_iff.mp hcat with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
    · refine ⟨w₁, r ++ t', by rw [← List.append_assoc, ← hr1],
        chainEquiv_refl k₁ w₁, ?_⟩
      rw [hr2]
      exact ChainEquiv.cons_eq rfl (ht.mono (by omega))
    · rcases ih hr2.symm with ⟨r', w₂', hcat', hr_eq, hw₂_eq⟩
      refine ⟨u ++ r', w₂', by rw [List.append_assoc, hcat'], ?_, hw₂_eq⟩
      rw [hr1]
      exact ChainEquiv.cons_eq rfl hr_eq
  | @cons_chain a m m' t t' hm hm' ht ih =>
    rcases List.append_eq_append_iff.mp hcat with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
    · have hlen_sum : w₁.length + r.length = m := by
        have := congrArg List.length hr1
        simpa [List.length_append, List.length_replicate] using this.symm
      have hw₁_rep : w₁ = List.replicate w₁.length a := by
        apply List.eq_replicate_iff.mpr
        refine ⟨rfl, fun x hx => ?_⟩
        have hx' : x ∈ List.replicate m a := hr1.symm ▸ List.mem_append_left r hx
        exact List.eq_of_mem_replicate hx'
      have hr_rep : r = List.replicate r.length a := by
        apply List.eq_replicate_iff.mpr
        refine ⟨rfl, fun x hx => ?_⟩
        have hx' : x ∈ List.replicate m a := hr1.symm ▸ List.mem_append_right w₁ hx
        exact List.eq_of_mem_replicate hx'
      set p := w₁.length
      set q := r.length
      by_cases hp : p ≤ k₁
      · have hq' : k₂ < m' - p := by omega
        have hq : k₂ < q := by omega
        refine ⟨List.replicate p a, List.replicate (m' - p) a ++ t', ?_, ?_, ?_⟩
        · rw [← List.append_assoc, ← List.replicate_add]
          congr 1; congr 1; omega
        · rw [hw₁_rep]; exact chainEquiv_refl k₁ _
        · rw [hr2, hr_rep]
          exact ChainEquiv.cons_chain hq hq' (ht.mono (by omega))
      · by_cases hq : q ≤ k₂
        · have hp' : k₁ < m' - q := by omega
          have hp_gt : k₁ < p := by omega
          refine ⟨List.replicate (m' - q) a, List.replicate q a ++ t', ?_, ?_, ?_⟩
          · rw [← List.append_assoc, ← List.replicate_add]
            congr 1; congr 1; omega
          · rw [hw₁_rep]
            simpa using ChainEquiv.cons_chain (k := k₁) hp_gt hp' .nil
          · rw [hr2, hr_rep]
            exact ChainEquiv.cons_eq rfl (ht.mono (by omega))
        · have hp_gt : k₁ < p := by omega
          have hq_gt : k₂ < q := by omega
          have hp' : k₁ < k₁ + 1 := by omega
          have hq' : k₂ < m' - (k₁ + 1) := by omega
          refine ⟨List.replicate (k₁ + 1) a, List.replicate (m' - (k₁ + 1)) a ++ t', ?_, ?_, ?_⟩
          · rw [← List.append_assoc, ← List.replicate_add]
            congr 1; congr 1; omega
          · rw [hw₁_rep]
            simpa using ChainEquiv.cons_chain (k := k₁) hp_gt hp' .nil
          · rw [hr2, hr_rep]
            exact ChainEquiv.cons_chain hq_gt hq' (ht.mono (by omega))
    · rcases ih hr2.symm with ⟨r', w₂', hcat', hr_eq, hw₂_eq⟩
      refine ⟨List.replicate m' a ++ r', w₂', by rw [List.append_assoc, hcat'], ?_, hw₂_eq⟩
      rw [hr1]
      exact ChainEquiv.cons_chain (by omega) (by omega) hr_eq

end ChainEquiv

namespace GRES

variable {α : Type*}

/-- Strong form of **Lemma 3.5 (`\label{lemma:cup}`)** of Vilander (2021): in a star-free
position `(k, 0, A, B)` of $\mathrm{GRES}$, if there exist `w ∈ A` and `w' ∈ B` with
`ChainEquiv k w w'`, then Delilah has a winning strategy from `(k, 0, A, B)`. -/
theorem delilahWins_of_chainEquiv {k : ℕ} {A B : Language α} {w w' : List α}
    (hwA : w ∈ A) (hwB : w' ∈ B) (heq : ChainEquiv k w w') :
    DelilahWins k 0 A B := by
  intro hS
  suffices ∀ {k s : ℕ} {A B : Language α}, SamsonWins k s A B → s = 0 →
      ∀ {w w' : List α}, w ∈ A → w' ∈ B → ChainEquiv k w w' → False from
    this hS rfl hwA hwB heq
  intro k' s' A' B' hS' hs0
  induction hS' with
  | charMove hk a hA hB =>
    intro w w' hwA hwB heq
    have hw_eq : w = a.toList := hA w hwA
    have hlen : w.length ≤ 1 := by
      rw [hw_eq]
      cases a <;> simp [Option.toList]
    have hww' : w = w' := heq.eq_of_length_le_one hk hlen
    exact hB (hw_eq ▸ hww' ▸ hwB)
  | emptyMove hk hA =>
    intro w _ hwA _ _
    have : w ∈ (0 : Language α) := hA ▸ hwA
    exact Language.notMem_zero w this
  | unionMove hk A₁ A₂ _ _ hU k₁ k₂ s₁ s₂ hksum hssum _ _ ih₁ ih₂ =>
    intro w w' hwA hwB heq
    have hs1 : s₁ = 0 := by omega
    have hs2 : s₂ = 0 := by omega
    have hmem : w ∈ A₁ + A₂ := hU.symm ▸ hwA
    rcases hmem with h1 | h2
    · exact ih₁ hs1 h1 hwB (heq.mono (by omega))
    · exact ih₂ hs2 h2 hwB (heq.mono (by omega))
  | catMove hk splitA hsplitA chooseB k₁ k₂ s₁ s₂ hksum hssum _ _ ih₁ ih₂ =>
    intro w w' hwA hwB heq
    have hs1 : s₁ = 0 := by omega
    have hs2 : s₂ = 0 := by omega
    rw [← hksum] at heq
    rcases heq.split (hsplitA w hwA) with ⟨w₁', w₂', hcat', h1eq, h2eq⟩
    cases hc : chooseB w' hwB w₁' w₂' hcat' with
    | false =>
      exact ih₁ hs1 ⟨w, hwA, rfl⟩ ⟨w', hwB, w₁', w₂', hcat', hc, rfl⟩ h1eq
    | true =>
      exact ih₂ hs2 ⟨w, hwA, rfl⟩ ⟨w', hwB, w₁', w₂', hcat', hc, rfl⟩ h2eq
  | starMove hk hs => omega
  | negMove hk _ ih =>
    intro w w' hwA hwB heq
    exact ih hs0 hwB hwA (heq.symm.mono (by omega))

/-- **Lemma 3.5 (`\label{lemma:cup}`)** of Vilander (2021): in a position `(k, 0, A, B)` of
$\mathrm{GRES}$, if there are `w ∈ A` and `w' ∈ B` differing only by lengths of one or more chains
of symbols, each of length strictly greater than `k` in both words, then Delilah has a winning
strategy from `(k, 0, A, B)`. -/
theorem delilahWins_of_chainDiff {k : ℕ} {A B : Language α} {w w' : List α}
    (hwA : w ∈ A) (hwB : w' ∈ B) (hdiff : ChainDiff k w w') :
    DelilahWins k 0 A B :=
  delilahWins_of_chainEquiv hwA hwB hdiff.1

end GRES

namespace RESFS

variable {α : Type*}

/-- **Lemma 3.5 (`\label{lemma:cup}`)** for $\mathrm{RESFS}(k, 0, A, B)$: if `w ∈ A` and `w' ∈ B`
satisfy `ChainEquiv k w w'`, then Delilah wins $\mathrm{RESFS}(k, 0, A, B)$. -/
theorem delilahWins_of_chainEquiv {k : ℕ} {A B : Language α} {w w' : List α}
    (hwA : w ∈ A) (hwB : w' ∈ B) (heq : ChainEquiv k w w') :
    DelilahWins k 0 A B :=
  fun hS => GRES.delilahWins_of_chainEquiv hwA hwB heq hS.toGRES

/-- **Lemma 3.5 (`\label{lemma:cup}`)** for $\mathrm{RESFS}(k, 0, A, B)$ under `ChainDiff`. -/
theorem delilahWins_of_chainDiff {k : ℕ} {A B : Language α} {w w' : List α}
    (hwA : w ∈ A) (hwB : w' ∈ B) (hdiff : ChainDiff k w w') :
    DelilahWins k 0 A B :=
  delilahWins_of_chainEquiv hwA hwB hdiff.1

end RESFS

end Papers.arxiv_2109_08324
