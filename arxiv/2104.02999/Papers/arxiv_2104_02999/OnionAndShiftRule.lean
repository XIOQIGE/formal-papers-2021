module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Amram, Amir Rubin, Gera Weiss, "A Cycle
   Joining Construction of the Prefer-Max De Bruijn Sequence", arXiv:2104.02999 (v1),
   https://arxiv.org/abs/2104.02999. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02999.PreferMaxCorrectness
public import Papers.arxiv_2104_02999.CycleJoiningShiftRule

/-!
# The Onion Theorem and the Prefer-Max Shift Rule

This module formalizes Sections 4.1 and 4.2 (``) of Amram, Rubin, and Weiss
(`arXiv:2104.02999v1`), transferring the alphabet-extension prefix property, infinite De Bruijn
sequence construction, and finite and infinite shift rules from `cycleJoiningSeq` to `revPrefMax`
via `cycleJoiningSeq_eq_revPrefMax`.

## Main declarations

- `Papers.arxiv_2104_02999.map_castSuccVertex_revPrefMax_prefix`:
  `rev_Pmax(n, k)` embeds as a prefix of `rev_Pmax(n, k + 1)` via `castSuccVertex`.
- `Papers.arxiv_2104_02999.infRevPrefMax`:
  the infinite sequence `⋃_{k=1}^∞ rev_Pmax(n, k)` over `ℕ`.
- `Papers.arxiv_2104_02999.infRevPrefMax_eq_infCycleJoining`:
  pointwise equality `infRevPrefMax n hn = infCycleJoining n hn`.
- `Papers.arxiv_2104_02999.infRevPrefMax_isInfDeBruijnSeq`:
  Theorem (``): `infRevPrefMax` is an infinite `n`-De Bruijn sequence over `ℕ`.
- `Papers.arxiv_2104_02999.revPrefMaxSucc`:
  the finite shift-rule successor operator `succ` on `DeBruijnVertex (Fin k) n`.
- `Papers.arxiv_2104_02999.revPrefMax_shift_rule`,
  `Papers.arxiv_2104_02999.listSucc_revPrefMax_iff`:
  Theorem (``): `revPrefMaxSucc` is a shift rule for `rev_Pmax(n, k)`.
- `Papers.arxiv_2104_02999.infRevPrefMax_succ`:
  infinite shift-rule theorem: `infCycleJoiningSucc` computes `infRevPrefMax n hn (i + 1)` from
  `infRevPrefMax n hn i`.

## Source correspondence

Corresponds to Sections 4.1 (``) and 4.2 (`` and the
infinite shift rule theorem) of `Cycle-joining.tex`
(`arXiv:2104.02999v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02999

/-! ### Section 4.1: The Onion Theorem -/

section OnionTheorem

/-- Alphabet-extension prefix property for reversed prefer-max: `rev_Pmax(n, k)` embeds as a
prefix of `rev_Pmax(n, k + 1)` via `castSuccVertex`. -/
theorem map_castSuccVertex_revPrefMax_prefix (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (revPrefMax n k hn hk).map castSuccVertex <+:
      revPrefMax n (k + 1) hn (Nat.le_succ_of_le hk) := by
  rw [← cycleJoiningSeq_eq_revPrefMax n k hn hk,
    ← cycleJoiningSeq_eq_revPrefMax n (k + 1) hn (Nat.le_succ_of_le hk)]
  exact map_castSuccVertex_cycleJoiningSeq_prefix n k hn hk

/-- Alphabet-lifting prefix property for `rev_Pmax`: for `k₁ ≤ k₂`, `rev_Pmax(n, k₁)` lifted to
`ℕ` is a prefix of `rev_Pmax(n, k₂)` lifted to `ℕ`. -/
lemma map_liftVertex_revPrefMax_prefix (n : ℕ) (hn : 1 ≤ n) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hle : k₁ ≤ k₂) :
    (revPrefMax n k₁ hn hk₁).map liftVertex <+: (revPrefMax n k₂ hn hk₂).map liftVertex := by
  rw [← cycleJoiningSeq_eq_revPrefMax n k₁ hn hk₁,
    ← cycleJoiningSeq_eq_revPrefMax n k₂ hn hk₂]
  exact map_liftVertex_cycleJoiningSeq_prefix n hn hk₁ hk₂ hle

/-- Length of `rev_Pmax(n, k)` is `k ^ n`. -/
lemma length_revPrefMax (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (revPrefMax n k hn hk).length = k ^ n := by
  rw [← cycleJoiningSeq_eq_revPrefMax n k hn hk]
  exact (cycleJoiningSeq_isDeBruijnSeq n k hn hk).length_eq

/-- `rev_Pmax(n, k)` is an `(n, k)`-De Bruijn sequence. -/
lemma revPrefMax_isDeBruijnSeq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    IsDeBruijnSeq n k (revPrefMax n k hn hk) := by
  rw [← cycleJoiningSeq_eq_revPrefMax n k hn hk]
  exact cycleJoiningSeq_isDeBruijnSeq n k hn hk

/-- Infinite reversed prefer-max sequence `rev_Pmax(n) = ⋃_{k=1}^∞ rev_Pmax(n, k)` over `ℕ`. -/
def infRevPrefMax (n : ℕ) (hn : 1 ≤ n) (i : ℕ) : DeBruijnVertex ℕ n :=
  liftVertex ((revPrefMax n (i + 1) hn (Nat.succ_pos i))[i]'(by
    rw [length_revPrefMax]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_self_pow (by omega) (i + 1))))

lemma infRevPrefMax_def (n : ℕ) (hn : 1 ≤ n) (i : ℕ) :
    infRevPrefMax n hn i =
      liftVertex ((revPrefMax n (i + 1) hn (Nat.succ_pos i))[i]'(by
        rw [length_revPrefMax]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_self_pow (by omega) (i + 1)))) :=
  rfl

/-- Pointwise agreement between `infRevPrefMax` and `infCycleJoining`. -/
theorem infRevPrefMax_eq_infCycleJoining (n : ℕ) (hn : 1 ≤ n) :
    infRevPrefMax n hn = infCycleJoining n hn := by
  funext i
  rw [infRevPrefMax_def]
  have hi : i < (cycleJoiningSeq n (i + 1) hn (Nat.succ_pos i)).length := by
    rw [(cycleJoiningSeq_isDeBruijnSeq n (i + 1) hn (Nat.succ_pos i)).length_eq]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_self_pow (by omega) (i + 1))
  rw [infCycleJoining_eq_liftVertex n (i + 1) i hn (Nat.succ_pos i) hi]
  congr 1
  simp_rw [← cycleJoiningSeq_eq_revPrefMax n (i + 1) hn (Nat.succ_pos i)]

/-- For every `k ≥ 1`, `rev_Pmax(n, k)` lifted to `ℕ` equals the prefix of `infRevPrefMax n hn`
of length `k ^ n`. -/
lemma map_liftVertex_revPrefMax_eq_ofFn (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (revPrefMax n k hn hk).map liftVertex =
      List.ofFn (fun i : Fin (k ^ n) ↦ infRevPrefMax n hn i.1) := by
  simp_rw [infRevPrefMax_eq_infCycleJoining n hn, ← cycleJoiningSeq_eq_revPrefMax n k hn hk]
  exact map_liftVertex_cycleJoiningSeq_eq_ofFn n k hn hk

/-- The onion theorem: `rev_Pmax(n) = ⋃_{k=1}^∞ rev_Pmax(n, k)` is an infinite `n`-De Bruijn
sequence over `ℕ` for every `1 ≤ n`. -/
theorem infRevPrefMax_isInfDeBruijnSeq (n : ℕ) (hn : 1 ≤ n) :
    IsInfDeBruijnSeq n (infRevPrefMax n hn) := by
  rw [infRevPrefMax_eq_infCycleJoining n hn]
  exact infCycleJoining_isInfDeBruijnSeq n hn

end OnionTheorem

/-! ### Section 4.2: Finite and Infinite Shift Rules for `rev_Pmax` -/

section PreferMaxShiftRule

/-- The shift-rule successor operator `succ` for `rev_Pmax(n, k)`. -/
def revPrefMaxSucc {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (u : DeBruijnVertex (Fin k) n) :
    DeBruijnVertex (Fin k) n :=
  cycleJoiningSucc hn hk u

lemma revPrefMaxSucc_def {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (u : DeBruijnVertex (Fin k) n) :
    revPrefMaxSucc hn hk u = cycleJoiningSucc hn hk u :=
  rfl

lemma revPrefMaxSucc_eq_cases {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) :
    have : NeZero k := ⟨Nat.ne_of_gt hk⟩
    revPrefMaxSucc hn hk u =
      (let a := u.val[0]'(by rw [u.length_val]; exact hn)
      if ha : a.1 + 1 < k then
        let u' : DeBruijnVertex (Fin k) n :=
          DeBruijnVertex.mk (⟨a.1 + 1, ha⟩ :: u.val.drop 1)
            (by simp only [List.length_cons, List.length_drop, u.length_val]; omega)
        if IsLastOfCycle u' then snocDropVertex hn u ⟨a.1 + 1, ha⟩
        else if IsLastOfCycle u then snocDropVertex hn u ⟨0, hk⟩
        else snocDropVertex hn u a
      else
        if IsLastOfCycle u then snocDropVertex hn u ⟨0, hk⟩
        else snocDropVertex hn u a) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  exact cycleJoiningSucc_def hn hk u

/-- De Bruijn adjacency is preserved by `revPrefMaxSucc`. -/
lemma deBruijnAdj_revPrefMaxSucc {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) : DeBruijnAdj u (revPrefMaxSucc hn hk u) :=
  deBruijnAdj_cycleJoiningSucc hn hk u

/-- `revPrefMaxSucc` is a shift rule for `rev_Pmax(n, k)` on `[k]^n \ {(k - 1) 0^{n - 1}}`. -/
theorem revPrefMax_shift_rule (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {u : DeBruijnVertex (Fin k) n}
    (hu : u ≠ DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) ⟨0, hk⟩)
      (by simp; omega)) :
    listSucc (revPrefMax n k hn hk) u (revPrefMaxSucc hn hk u) := by
  rw [← cycleJoiningSeq_eq_revPrefMax n k hn hk, revPrefMaxSucc_def]
  exact listSucc_cycleJoiningSeq_cycleJoiningSucc n k hn hk u hu

/-- Uniqueness equivalence for `revPrefMaxSucc`: for `u ≠ (k - 1) 0^{n - 1}`, `v` immediately
follows `u` in `rev_Pmax(n, k)` if and only if `v = revPrefMaxSucc hn hk u`. -/
lemma listSucc_revPrefMax_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {u v : DeBruijnVertex (Fin k) n}
    (hu : u ≠ DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) ⟨0, hk⟩)
      (by simp; omega)) :
    listSucc (revPrefMax n k hn hk) u v ↔ v = revPrefMaxSucc hn hk u := by
  rw [← cycleJoiningSeq_eq_revPrefMax n k hn hk, revPrefMaxSucc_def]
  exact listSucc_cycleJoiningSeq_iff_cycleJoiningSucc n k hn hk hu

/-- Compatibility between the infinite shift rule `infCycleJoiningSucc` and `revPrefMaxSucc` on
`[k]^n \ {(k - 1) 0^{n - 1}}`. -/
lemma infCycleJoiningSucc_liftVertex_revPrefMax {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n)
    (hu : u ≠ DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) ⟨0, hk⟩)
      (by simp; omega)) :
    infCycleJoiningSucc hn (liftVertex u) = liftVertex (revPrefMaxSucc hn hk u) := by
  rw [revPrefMaxSucc_def]
  exact infCycleJoiningSucc_liftVertex hn hk u hu

/-- `infCycleJoiningSucc` computes the successor of every vertex in `infRevPrefMax n hn`. -/
theorem infRevPrefMax_succ (n : ℕ) (hn : 1 ≤ n) (i : ℕ) :
    infRevPrefMax n hn (i + 1) = infCycleJoiningSucc hn (infRevPrefMax n hn i) := by
  rw [infRevPrefMax_eq_infCycleJoining n hn]
  exact infCycleJoining_succ n hn i

end PreferMaxShiftRule

end Papers.arxiv_2104_02999
