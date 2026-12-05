module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar, Felipe Ferreira Santos,
   "Separating LREC from LFP", arXiv:2107.05296, https://arxiv.org/abs/2107.05296. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2107_05296.MainGame
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Separating `LREC_=` from `LFP` via the Path Systems Problem

This module formalizes the headline results of Dawar and Ferreira Santos,
*Separating LREC from LFP* (`main-theorem.tex:107-152`,
`arXiv:2107.05296`):

* **Refutation of the literal `p ≥ n` threshold** (`lem_main_game_literal_counterexample`):
  explicit counterexample (`k = 6, q = 25, n = 114912`, Bertrand prime `p ∈ (n, 2 * n]`) showing
  that the literal condition `p ≥ n` stated in `main-theorem.tex:108` is insufficient because
  `evalPspSentence 25` (rank `5`, degree `25`) separates `P(n, p, 0, 0)` from `P(n, p, 0, 1)`.
* **Theorem `main`** (`psp_not_expressible_in_lrec`): the Path Systems Problem (`PSP`) is not
  expressible in `LREC_=`, proved unconditionally under standard Lean axioms.
* **Separation corollary** (`psp_in_lfp_not_in_lrec`): `PSP` is definable in `Cslib.Logic.FO.LFP`
  and not expressible in `LREC_=`.

## Main results

* `Papers.arxiv_2107_05296.lem_main_game_literal_counterexample`: counterexample to the literal
  `p ≥ n` threshold of Lemma `lem:main-game`.
* `Papers.arxiv_2107_05296.psp_not_expressible_in_lrec`: Theorem `main`
  (`main-theorem.tex:133-136`).
* `Papers.arxiv_2107_05296.psp_in_lfp_not_in_lrec`: formal separation of `LREC_=` from `LFP`.
-/

public section

namespace Papers.arxiv_2107_05296

open FirstOrder Language Structure Cslib.Pebbling

/-! ### Case-1 Counterexample to the literal `p ≥ n` threshold (`main-theorem.tex:108`) -/

/-- **Refutation of the literal `p ≥ n` hypothesis of Lemma `lem:main-game`**
(`main-theorem.tex:108-114`): there exist `k, q, n, p` satisfying `k ≥ 1`, `p.Prime`,
`p ≥ n ≥ k ^ 3 * (3 * q + 1) * (k + 1)`, leaf assignment `s`, and targets `t₁, t₂` such that
an `LREC_=` sentence of rank `< k` and degree `≤ q` (`evalPspSentence 25`) distinguishes
`P(n, p, s, t₁)` from `P(n, p, s, t₂)`, so Duplicator does **not** have a winning strategy in
the `k`-step `q`-degree `LREC_=` game. -/
theorem lem_main_game_literal_counterexample :
    ∃ (k q n p : ℕ) (hp : p.Prime),
      1 ≤ k ∧ p ≥ n ∧ n ≥ k ^ 3 * (3 * q + 1) * (k + 1) ∧
      ∃ (s : (Fin n → Bool) → ZMod p) (t₁ t₂ : ZMod p),
        have : Finite (TreeNode n) := finite_treeNode n
        have : NeZero p := ⟨hp.ne_zero⟩
        ¬ LrecGame (pspInstanceStruct n p s t₁) (pspInstanceStruct n p s t₂) k q
          (offsetPartialInj {(rootNode n, t₁)} (fun _ => t₂ - t₁)) := by
  let k : ℕ := 6
  let q : ℕ := 25
  let n : ℕ := k ^ 3 * (3 * q + 1) * (k + 1)
  have hn_val : n = 114912 := by decide
  obtain ⟨p, hp_prime, hn_lt_p, hp_le_2n⟩ :=
    Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have : Finite (TreeNode n) := finite_treeNode n
  refine ⟨k, q, n, p, hp_prime, by decide, le_of_lt hn_lt_p, le_rfl,
    0, (0 : ZMod p), (1 : ZMod p), fun hgame => ?_⟩
  have hbudget : (2 * p + 2) ^ n ≤ (Nat.card (TreeNode n × ZMod p) + 1) ^ q - 1 := by
    have h2p2_lt : 2 * p + 2 < 2 ^ 19 := by omega
    have hpow_lhs : (2 * p + 2) ^ n ≤ (2 ^ 19) ^ n := Nat.pow_le_pow_left (le_of_lt h2p2_lt) n
    have hpow_eq : (2 ^ 19) ^ n = 2 ^ (19 * n) := (pow_mul 2 19 n).symm
    have hcard_ge : 2 ^ n ≤ Nat.card (TreeNode n × ZMod p) := by
      rw [card_pspUniverse n p]
      have h1 : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        rw [pow_succ, mul_two]
        omega
      calc 2 ^ n = 2 ^ n * 1 := (mul_one _).symm
        _ ≤ (2 ^ (n + 1) - 1) * p := Nat.mul_le_mul h1 hp_prime.one_le
    have hpow_rhs : 2 ^ (25 * n) ≤ (Nat.card (TreeNode n × ZMod p) + 1) ^ q := by
      calc 2 ^ (25 * n) = (2 ^ n) ^ 25 := by rw [← pow_mul, mul_comm]
        _ ≤ (Nat.card (TreeNode n × ZMod p) + 1) ^ 25 := Nat.pow_le_pow_left (by omega) 25
    have hstrict : 2 ^ (19 * n) < 2 ^ (25 * n) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hreal0 : @LrecFormula.SentenceRealize pspLanguage (evalPspSentence q)
      (TreeNode n × ZMod p) (pspInstanceStruct n p 0 0) := by
    rw [evalPspSentence_realize_iff n p q (by omega) hp_prime.two_le 0 0 hbudget,
      isPositivePSP_pspInstance_iff]
    simp
  have hreal1 : ¬ @LrecFormula.SentenceRealize pspLanguage (evalPspSentence q)
      (TreeNode n × ZMod p) (pspInstanceStruct n p 0 1) := by
    rw [evalPspSentence_realize_iff n p q (by omega) hp_prime.two_le 0 1 hbudget,
      isPositivePSP_pspInstance_iff]
    simp
  have hiff := lrec_sentenceRealize_iff_of_gameWins
    (pspInstanceStruct n p 0 0) (pspInstanceStruct n p 0 1) hgame.2
    (evalPspSentence q) (by rw [evalPspSentence_rank, offsetPartialInj_dom]; simp [k])
    (by rw [evalPspSentence_iterDeg])
  exact hreal1 (hiff.mp hreal0)

/-! ### Main Theorem (`main`, `main-theorem.tex:133-152`) and Separation from `LFP` -/

/-- **Theorem `main`** (`main-theorem.tex:133-136`): the Path Systems Problem (`PSP`) is not
expressible in `LREC_=`. -/
theorem psp_not_expressible_in_lrec :
    ¬ ExpressibleInLrec (fun M _ _ => IsPositivePSP M) := by
  rintro ⟨φ, hφ⟩
  let k : ℕ := φ.rank + 1
  let q : ℕ := φ.iterDeg
  let n : ℕ := k ^ 3 * (3 * q + 1) * (k + 1)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (2 ^ (n + 1))
  have : Fact p.Prime := ⟨hp_prime⟩
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have : Finite (TreeNode n) := finite_treeNode n
  let s : (Fin n → Bool) → ZMod p := 0
  let sA := pspInstanceStruct n p s 0
  let sB := pspInstanceStruct n p s 1
  have hgame := duplicator_wins_pspInstance (k := k) (q := q) (n := n) (p := p)
    (Nat.succ_pos _) le_rfl hp_ge s 0 1
  have hcard_dom : (offsetPartialInj {(rootNode n, (0 : ZMod p))} (fun _ => 1 - 0)).dom.card = 1 :=
    by rw [offsetPartialInj_dom]; simp
  have hiff := lrec_sentenceRealize_iff_of_gameWins sA sB hgame.2 φ
    (by rw [hcard_dom]; simp [k]) le_rfl
  have hposA : @IsPositivePSP (TreeNode n × ZMod p) sA := by
    rw [isPositivePSP_pspInstance_iff]; simp [s]
  have hnegB : ¬ @IsPositivePSP (TreeNode n × ZMod p) sB := by
    rw [isPositivePSP_pspInstance_iff]; simp [s]
  have hrealA : @LrecFormula.SentenceRealize pspLanguage φ (TreeNode n × ZMod p) sA :=
    (@hφ (TreeNode n × ZMod p) _ sA).mpr hposA
  have hrealB : @LrecFormula.SentenceRealize pspLanguage φ (TreeNode n × ZMod p) sB :=
    hiff.mp hrealA
  exact hnegB ((@hφ (TreeNode n × ZMod p) _ sB).mp hrealB)

/-- **Separation of `LREC_=` from `LFP`**: `PSP` is definable in `Cslib.Logic.FO.LFP`
(`pspLfpSentence`) yet not expressible in `LREC_=`. -/
theorem psp_in_lfp_not_in_lrec :
    (∃ ψ : Cslib.Logic.FO.LFP.Formula pspLanguage [] Empty,
      ∀ (M : Type) [pspLanguage.Structure M],
        ψ.Realize (M := M) Cslib.Logic.FO.Operator.RelEnv.empty Empty.elim ↔ IsPositivePSP M) ∧
    ¬ ExpressibleInLrec (fun M _ _ => IsPositivePSP M) :=
  ⟨⟨pspLfpSentence, fun M _ => pspLfpSentence_realize_iff M⟩, psp_not_expressible_in_lrec⟩

/-! ### Unconditional non-degenerate non-vacuity witnesses -/

/-- Non-degenerate witness that positive and negative tree-group `PSP` instances exist for
height `2` and prime `5`. -/
theorem nonvacuity_pspInstance_pos_and_neg :
    let s : (Fin 2 → Bool) → ZMod 5 := fun l => if l 0 && l 1 then 2 else 1
    @IsPositivePSP (TreeNode 2 × ZMod 5) (pspInstanceStruct 2 5 s 0) ∧
    ¬ @IsPositivePSP (TreeNode 2 × ZMod 5) (pspInstanceStruct 2 5 s 1) := by
  intro s
  rw [isPositivePSP_pspInstance_iff, isPositivePSP_pspInstance_iff]
  constructor <;> decide

/-- Non-degenerate witness that the hypotheses of `duplicator_wins_pspInstance` are jointly
satisfiable with `k ≥ 2`, `q ≥ 1`, non-zero leaf assignment `s ≠ 0`, and distinct targets
`t₁ ≠ t₂`. -/
theorem nonvacuity_duplicator_wins_hypotheses :
    ∃ (k q n p : ℕ) (_ : p.Prime),
      2 ≤ k ∧ 1 ≤ q ∧ k ^ 3 * (3 * q + 1) * (k + 1) ≤ n ∧ 2 ^ (n + 1) ≤ p ∧
      ∃ (s : (Fin n → Bool) → ZMod p) (t₁ t₂ : ZMod p), s ≠ 0 ∧ t₁ ≠ t₂ := by
  let k := 2
  let q := 1
  let n := k ^ 3 * (3 * q + 1) * (k + 1)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (2 ^ (n + 1))
  have : Fact p.Prime := ⟨hp_prime⟩
  exact ⟨k, q, n, p, hp_prime, le_rfl, le_rfl, le_rfl, hp_ge, fun _ => 1, 0, 1,
    fun h => zero_ne_one (congrFun h (fun _ => false)).symm, zero_ne_one⟩

end Papers.arxiv_2107_05296
