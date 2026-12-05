module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, A. J. Hildebrand, "The
   Number of Optimal Strategies in the Penney-Ante Game", arXiv:2107.06952,
   https://arxiv.org/abs/2107.06952. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06952.ConwayLemmas
public import Papers.arxiv_2107_06952.CsirikCharacterization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Recurrence Relations and Exact Values for Optimal Player I Strategy Counts

This module proves Corollary 3.2 (`prop_csirik_corollary`), the parity identities and
recurrences for Csirik's core count `csirikCoreCount` ($c_n^*$), Theorem 1 (`thm_cn_recurrence`)
giving the recurrence $c_n = 2c_{n-1} - (-1)^n c_{\lfloor n/2 \rfloor + 1}$ for `n ≥ 6`, and the
exact values of `optStratCount n` ($c_n$) for `3 ≤ n ≤ 25` from Tables 4 and 5.

## Main declarations

- `prop_csirik_corollary`: $c_n = 2 c_{n-1}^*$ for `n ≥ 5`.
- `csirikCoreCount_odd_identity`, `csirikCoreCount_even_identity`:
  $2 c_{2m}^* = c_{2m+1}^* + c_{m+1}^*$ and $4 c_{2m}^* = c_{2m+2}^* + c_{m+1}^*$ for `m ≥ 2`.
- `csirikCoreCount_odd_recurrence`, `csirikCoreCount_even_recurrence`,
  `csirikCoreCount_recurrence`: recurrences for $c_n^*$.
- `thm_cn_recurrence`, `optStratCount_odd_recurrence`, `optStratCount_even_recurrence`,
  `optStratCount_even_le`: Theorem 1 recurrence for $c_n$ (`n ≥ 6`) and unsigned `ℕ` forms.
- `csirikCoreCount_three`, `csirikCoreCount_four`, `optStratCount_five` through
  `optStratCount_twentyfive`, `optStratCount_table4_values`, `optStratCount_table5_values`:
  exact values of $c_n$ for `3 ≤ n ≤ 25`.

## Source correspondence

Corresponds to `penney-ante-final.tex` (`arXiv:2107.06952`):
- `` (lines 931–948): `prop_csirik_corollary`.
- ``, ``,
  ``, ``,
  `` (lines 954–1102): `csirikCoreCount_odd_identity`,
  `csirikCoreCount_even_identity`, `csirikCoreCount_odd_recurrence`,
  `csirikCoreCount_even_recurrence`, `csirikCoreCount_recurrence`.
- ``, `` (lines 463–470): `thm_cn_recurrence`.
- `` (lines 431–448): `optStratCount_table4_values`.
- `` (lines 520–560): `optStratCount_table5_values`.

## Formalization Notes

In `penney-ante-final.tex:1091`, the type-(II)' string classification refers to $XA_1$ and
$A_2Y$ instead of $A_1X$ and $YA_2$; the proof here uses the corrected prefix/suffix blocks
`splitLeft` ($A_1 X$) and `splitRight` ($Y A_2$) of $A^{XY} = A_1 X Y A_2$.
-/

public section

open Finset

namespace Papers.arxiv_2107_06952

section CsirikCorollary

private def optCoreEquiv (n : ℕ) (hn : 5 ≤ n) :
    (Fin n → Bool) ≃ (Fin (n - 1) → Bool) × Bool where
  toFun A :=
    (fun i ↦ if A ⟨n - 1, by omega⟩ then A ⟨i.1, by omega⟩ else !A ⟨i.1, by omega⟩,
     A ⟨n - 1, by omega⟩)
  invFun P j :=
    if hj : j.1 < n - 1 then (if P.2 then P.1 ⟨j.1, hj⟩ else !P.1 ⟨j.1, hj⟩) else P.2
  left_inv A := by
    ext j; dsimp only
    by_cases hj : j.1 < n - 1
    · simp only [hj, ↓reduceDIte]
      rcases Bool.eq_false_or_eq_true (A ⟨n - 1, by omega⟩) with h | h <;> simp [h]
    · simp only [hj, ↓reduceDIte]
      exact congrArg A (Fin.ext (by dsimp; omega))
  right_inv P := by
    rcases P with ⟨w, b⟩
    have hnot : ¬ n - 1 < n - 1 := Nat.lt_irrefl _
    refine Prod.ext (funext fun i ↦ ?_) (by dsimp only; simp only [hnot, ↓reduceDIte])
    dsimp only; simp only [i.isLt, hnot, ↓reduceDIte]
    cases b <;> simp

/-- For `n ≥ 5`, the number `optStratCount n` of optimal Player I strategies equals
`2 * csirikCoreCount (n - 1)` (``). -/
theorem prop_csirik_corollary {n : ℕ} (hn : 5 ≤ n) :
    optStratCount n = 2 * csirikCoreCount (n - 1) := by
  rw [optStratCount_def, csirikCoreCount_def]
  have hcard :
      (optimalStrategiesI n).card =
        ((Finset.univ.filter (IsCsirikCore (n - 1))) ×ˢ (Finset.univ : Finset Bool)).card := by
    refine Finset.card_equiv (optCoreEquiv n hn) fun A ↦ ?_
    rw [mem_optimalStrategiesI_iff, isOptimalPlayerIStrategy_iff_csirikCore hn A,
      Finset.mem_product, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, and_true]
    dsimp only [optCoreEquiv, Equiv.coe_fn_mk]
    rcases Bool.eq_false_or_eq_true (A ⟨n - 1, by omega⟩) with hlast | hlast <;>
      simp [hlast]
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

end CsirikCorollary

section CoreIdentities

private lemma two_pow_add_one_mod {a b : ℕ} (hab : b ≤ a) (hb : 1 ≤ b) :
    (2 ^ a + 1) % 2 ^ b = 1 := by
  obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hab
  have hpow : 1 < 2 ^ b := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    omega
  rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hpow]

private lemma two_pow_add_two_pow_add_one_mod {a c b : ℕ} (ha : b ≤ a) (hc : b ≤ c) (hb : 1 ≤ b) :
    (2 ^ a + 2 ^ c + 1) % 2 ^ b = 1 := by
  obtain ⟨qa, hqa⟩ := Nat.pow_dvd_pow 2 ha
  obtain ⟨qc, hqc⟩ := Nat.pow_dvd_pow 2 hc
  have hpow : 1 < 2 ^ b := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    omega
  rw [hqa, hqc, ← mul_add, Nat.mul_add_mod, Nat.mod_eq_of_lt hpow]

private lemma two_pow_add_two_pow_add_one_mod_succ {a b : ℕ} (ha : b + 1 ≤ a) (hb : 1 ≤ b) :
    (2 ^ a + 2 ^ b + 1) % 2 ^ (b + 1) = 2 ^ b + 1 := by
  obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 ha
  have h1 : 1 < 2 ^ b := by
    have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    omega
  have hlt : 2 ^ b + 1 < 2 ^ (b + 1) := by rw [pow_succ']; omega
  rw [add_assoc, hq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma conwayNumber_eq_two_pow_add_one_imp_eq {m : ℕ} (hm : 1 ≤ m)
    {B₁ B₂ : Fin (m + 1) → Bool} (h : conwayNumber B₂ B₁ = 2 ^ m + 1) : B₂ = B₁ := by
  by_contra hne
  have hlt := conwayNumber_lt_two_pow_pred (by omega : 1 ≤ m + 1) hne
  rw [Nat.add_sub_cancel] at hlt
  omega

private lemma splitRight_eq_splitLeft_of_mod_succ {m n : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n)
    {W : Fin n → Bool} (hmod : autocorrelation W % 2 ^ (m + 1) = 2 ^ m + 1) :
    splitRight hmn W = splitLeft hmn W ∧ autocorrelation (splitLeft hmn W) = 2 ^ m + 1 := by
  rw [autocorrelation_mod_two_pow hmn W] at hmod
  have heq : splitRight hmn W = splitLeft hmn W :=
    conwayNumber_eq_two_pow_add_one_imp_eq hm hmod
  refine ⟨heq, ?_⟩
  have ha : autocorrelation (splitLeft hmn W) =
      conwayNumber (splitRight hmn W) (splitLeft hmn W) := by
    rw [autocorrelation_def, heq]
  exact ha.trans hmod

private def oddInsertEquiv (m : ℕ) :
    (Fin (2 * m) → Bool) × Bool ≃ (Fin (2 * m + 1) → Bool) where
  toFun P :=
    insertMid (splitLeft (by omega : m ≤ 2 * m) P.1) (fun _ : Fin 1 ↦ P.2)
      (splitRight (by omega : m ≤ 2 * m) P.1)
  invFun W :=
    (joinHalves (splitLeft (by omega : m ≤ 2 * m + 1) W)
      (splitRight (by omega : m ≤ 2 * m + 1) W), W ⟨m, by omega⟩)
  left_inv P := by
    rcases P with ⟨A, x⟩
    refine Prod.ext ?_ ?_
    · dsimp only; rw [splitLeft_insertMid, splitRight_insertMid, joinHalves_splitLeft_splitRight]
    · dsimp only; rw [insertMid_apply, joinWords_apply_ge _ _ (by dsimp; omega),
        joinWords_apply_lt _ _ (by dsimp; omega)]
  right_inv W := by
    ext i; dsimp only
    rw [splitLeft_joinHalves, splitRight_joinHalves, insertMid_apply]
    by_cases hi : i.1 < m
    · rw [joinWords_apply_lt _ _ hi, splitLeft_apply]
    · rw [joinWords_apply_ge _ _ (by dsimp; omega)]
      by_cases him : i.1 - m < 1
      · rw [joinWords_apply_lt _ _ him]; exact congrArg W (Fin.ext (by dsimp; omega))
      · rw [joinWords_apply_ge _ _ (by dsimp; omega), splitRight_apply]
        exact congrArg W (Fin.ext (by dsimp; omega))

private lemma oddInsertEquiv_eq (m : ℕ) (W : Fin (2 * m + 1) → Bool) :
    insertMid (splitLeft (by omega : m ≤ 2 * m + 1) W) (fun _ : Fin 1 ↦ W ⟨m, by omega⟩)
      (splitRight (by omega : m ≤ 2 * m + 1) W) = W := by
  have h := (oddInsertEquiv m).right_inv W
  dsimp only [oddInsertEquiv] at h
  rw [splitLeft_joinHalves, splitRight_joinHalves] at h
  exact h

private def oddTypeII {m : ℕ} (hm : 2 ≤ m) : Finset (Fin (2 * m + 1) → Bool) :=
  Finset.univ.filter fun W ↦
    W ⟨0, by omega⟩ = true ∧ W ⟨1, by omega⟩ = false ∧
    W ⟨2 * m - 1, by omega⟩ = false ∧ W ⟨2 * m, by omega⟩ = true ∧
    autocorrelation W = 2 ^ (2 * m) + 2 ^ m + 1

private lemma oddTypeII_disjoint_core {m : ℕ} (hm : 2 ≤ m) :
    Disjoint (Finset.univ.filter (IsCsirikCore (2 * m + 1))) (oddTypeII hm) := by
  rw [Finset.disjoint_left]
  intro W h1 h2
  rw [Finset.mem_filter] at h1; rw [oddTypeII, Finset.mem_filter] at h2
  have hc := (isCsirikCore_iff (by omega : 2 ≤ 2 * m + 1) W).mp h1.2
  have hauto := hc.2.2.2.2; rw [Nat.add_sub_cancel] at hauto
  have hpow : 0 < 2 ^ m := Nat.two_pow_pos m
  omega

private lemma mem_oddInsertEquiv_symm_iff {m : ℕ} (hm : 2 ≤ m) (W : Fin (2 * m + 1) → Bool) :
    W ∈ Finset.univ.filter (IsCsirikCore (2 * m + 1)) ∪ oddTypeII hm ↔
      (oddInsertEquiv m).symm W ∈
        (Finset.univ.filter (IsCsirikCore (2 * m))) ×ˢ (Finset.univ : Finset Bool) := by
  let A : Fin (2 * m) → Bool :=
    joinHalves (splitLeft (by omega : m ≤ 2 * m + 1) W)
      (splitRight (by omega : m ≤ 2 * m + 1) W)
  have hmod_eq : autocorrelation A % 2 ^ m = autocorrelation W % 2 ^ m := by
    have hA := autocorrelation_joinHalves_mod_pow
      (splitLeft (by omega : m ≤ 2 * m + 1) W) (splitRight (by omega : m ≤ 2 * m + 1) W)
    have hW : autocorrelation W % 2 ^ m =
        conwayNumber (splitRight (by omega : m ≤ 2 * m + 1) W)
          (splitLeft (by omega : m ≤ 2 * m + 1) W) := by
      conv_lhs => rw [← oddInsertEquiv_eq m W]
      exact autocorrelation_insertMid_mod_pow _ _ _
    exact hA.trans hW.symm
  have hA0 : A ⟨0, by omega⟩ = W ⟨0, by omega⟩ := by
    dsimp [A]; rw [joinHalves_apply_lt _ _ (by dsimp; omega), splitLeft_apply]
    exact congrArg W (Fin.ext (by simp))
  have hA1 : A ⟨1, by omega⟩ = W ⟨1, by omega⟩ := by
    dsimp [A]; rw [joinHalves_apply_lt _ _ (by dsimp; omega), splitLeft_apply]
  have hA2m2 : A ⟨2 * m - 2, by omega⟩ = W ⟨2 * m - 1, by omega⟩ := by
    dsimp [A]; rw [joinHalves_apply_ge _ _ (by dsimp; omega), splitRight_apply]
    exact congrArg W (Fin.ext (by dsimp; omega))
  have hA2m1 : A ⟨2 * m - 1, by omega⟩ = W ⟨2 * m, by omega⟩ := by
    dsimp [A]; rw [joinHalves_apply_ge _ _ (by dsimp; omega), splitRight_apply]
    exact congrArg W (Fin.ext (by dsimp; omega))
  have hA_auto : autocorrelation A = 2 ^ (2 * m - 1) + 1 ↔ autocorrelation W % 2 ^ m = 1 :=
    ⟨fun h ↦ by rw [← hmod_eq, h]; exact two_pow_add_one_mod (by omega) (by omega),
     fun h ↦ lem_correctAutocorrelation_i hm (hmod_eq.trans h)⟩
  have hW_auto :
      autocorrelation W = 2 ^ (2 * m) + 1 ∨ autocorrelation W = 2 ^ (2 * m) + 2 ^ m + 1 ↔
        autocorrelation W % 2 ^ m = 1 :=
    ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ two_pow_add_one_mod (by omega) (by omega))
      (fun h2 ↦ h2 ▸ two_pow_add_two_pow_add_one_mod (by omega) le_rfl (by omega)),
     lem_correctAutocorrelation_ii hm⟩
  rw [Finset.mem_product, Finset.mem_filter, Finset.mem_union, Finset.mem_filter, oddTypeII,
    Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, and_true]
  change _ ↔ IsCsirikCore (2 * m) A
  rw [isCsirikCore_iff (by omega : 2 ≤ 2 * m), isCsirikCore_iff (by omega : 2 ≤ 2 * m + 1)]
  rw [hA0, hA1, hA2m2, hA2m1, hA_auto, ← hW_auto]
  have e1 : (⟨2 * m + 1 - 2, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  simp only [e1, show 2 * m + 1 - 1 = 2 * m by omega]
  tauto

private lemma card_oddTypeII {m : ℕ} (hm : 2 ≤ m) :
    (oddTypeII hm).card = (Finset.univ.filter (IsCsirikCore (m + 1))).card := by
  refine Finset.card_bij (fun W _ ↦ splitLeft (by omega : m + 1 ≤ 2 * m + 1) W) ?_ ?_ ?_
  · intro W hW
    rw [oddTypeII, Finset.mem_filter] at hW
    rcases hW with ⟨_, h0, h1, h2m1, h2m, hauto⟩
    have hmod : autocorrelation W % 2 ^ (m + 1) = 2 ^ m + 1 :=
      hauto ▸ two_pow_add_two_pow_add_one_mod_succ (by omega : m + 1 ≤ 2 * m) (by omega)
    obtain ⟨hB_eq, hB_auto⟩ :=
      splitRight_eq_splitLeft_of_mod_succ (by omega : 1 ≤ m) (by omega : m + 1 ≤ 2 * m + 1) hmod
    have hBm1 : splitLeft (by omega : m + 1 ≤ 2 * m + 1) W ⟨m + 1 - 2, by omega⟩ = false := by
      have hB2 := congrFun hB_eq ⟨m + 1 - 2, by omega⟩
      rw [splitRight_apply] at hB2; dsimp only [Fin.val_mk] at hB2
      rw [show (⟨2 * m + 1 - (m + 1) + (m + 1 - 2), by omega⟩ : Fin (2 * m + 1)) =
        ⟨2 * m - 1, by omega⟩ from Fin.ext (by dsimp; omega), h2m1] at hB2
      exact hB2.symm
    have hBm : splitLeft (by omega : m + 1 ≤ 2 * m + 1) W ⟨m + 1 - 1, by omega⟩ = true := by
      have hB2 := congrFun hB_eq ⟨m + 1 - 1, by omega⟩
      rw [splitRight_apply] at hB2; dsimp only [Fin.val_mk] at hB2
      rw [show (⟨2 * m + 1 - (m + 1) + (m + 1 - 1), by omega⟩ : Fin (2 * m + 1)) =
        ⟨2 * m, by omega⟩ from Fin.ext (by dsimp; omega), h2m] at hB2
      exact hB2.symm
    rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    rw [isCsirikCore_iff (by omega : 2 ≤ m + 1)]
    refine ⟨by rw [splitLeft_apply]; exact h0, by rw [splitLeft_apply]; exact h1,
      hBm1, hBm, by rw [Nat.add_sub_cancel]; exact hB_auto⟩
  · intro W₁ hW₁ W₂ hW₂ hEq
    rw [oddTypeII, Finset.mem_filter] at hW₁ hW₂
    have hmod₁ : autocorrelation W₁ % 2 ^ (m + 1) = 2 ^ m + 1 :=
      hW₁.2.2.2.2.2 ▸ two_pow_add_two_pow_add_one_mod_succ (by omega : m + 1 ≤ 2 * m) (by omega)
    have hmod₂ : autocorrelation W₂ % 2 ^ (m + 1) = 2 ^ m + 1 :=
      hW₂.2.2.2.2.2 ▸ two_pow_add_two_pow_add_one_mod_succ (by omega : m + 1 ≤ 2 * m) (by omega)
    have hR₁ := (splitRight_eq_splitLeft_of_mod_succ (by omega : 1 ≤ m)
      (by omega : m + 1 ≤ 2 * m + 1) hmod₁).1
    have hR₂ := (splitRight_eq_splitLeft_of_mod_succ (by omega : 1 ≤ m)
      (by omega : m + 1 ≤ 2 * m + 1) hmod₂).1
    have hR_eq : splitRight (by omega : m + 1 ≤ 2 * m + 1) W₁ =
        splitRight (by omega : m + 1 ≤ 2 * m + 1) W₂ := hR₁.trans (hEq.trans hR₂.symm)
    ext k
    by_cases hk : k.1 < m + 1
    · simpa [splitLeft_apply] using congrFun hEq ⟨k.1, hk⟩
    · have := congrFun hR_eq ⟨k.1 - m, by omega⟩
      rw [splitRight_apply, splitRight_apply] at this
      rwa [show (⟨2 * m + 1 - (m + 1) + (k.1 - m), by omega⟩ : Fin (2 * m + 1)) = k from
        Fin.ext (by dsimp; omega)] at this
  · intro B hB
    rw [Finset.mem_filter] at hB
    rcases (isCsirikCore_iff (by omega : 2 ≤ m + 1) B).mp hB.2 with
      ⟨hB0, hB1, hBm1, hBm, hBauto⟩
    rw [Nat.add_sub_cancel] at hBauto
    let W : Fin (2 * m + 1) → Bool := fun k ↦
      if hk : k.1 < m then B ⟨k.1, by omega⟩ else B ⟨k.1 - m, by omega⟩
    have hWL : splitLeft (by omega : m + 1 ≤ 2 * m + 1) W = B := by
      ext j; rw [splitLeft_apply]; dsimp only [W]
      split_ifs with hj
      · exact congrArg B (Fin.ext rfl)
      · have hjlt := j.isLt
        have hj_m : j = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [show (⟨j.1 - m, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ from
          Fin.ext (by dsimp; omega), hB0, hj_m]
        exact (by simpa using hBm : B ⟨m, by omega⟩ = true).symm
    have hWR : splitRight (by omega : m + 1 ≤ 2 * m + 1) W = B := by
      ext j; rw [splitRight_apply]; dsimp only [W]
      have hnot : ¬ (2 * m + 1 - (m + 1) + j.1 < m) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg B (Fin.ext (by dsimp; omega))
    have hmod_succ : autocorrelation W % 2 ^ (m + 1) = 2 ^ m + 1 := by
      rw [autocorrelation_mod_two_pow (by omega : m + 1 ≤ 2 * m + 1) W, hWR, hWL,
        ← autocorrelation_def, hBauto]
    have hmod_m : autocorrelation W % 2 ^ m = 1 := by
      rw [← Nat.mod_mod_of_dvd (autocorrelation W) (Nat.pow_dvd_pow 2 (by omega : m ≤ m + 1)),
        hmod_succ]
      exact two_pow_add_one_mod le_rfl (by omega)
    have hauto_W : autocorrelation W = 2 ^ (2 * m) + 2 ^ m + 1 := by
      rcases lem_correctAutocorrelation_ii hm hmod_m with h1 | h2
      · exfalso
        have hmod1 : autocorrelation W % 2 ^ (m + 1) = 1 :=
          h1 ▸ two_pow_add_one_mod (by omega : m + 1 ≤ 2 * m) (by omega)
        have hpow : 0 < 2 ^ m := Nat.two_pow_pos m
        omega
      · exact h2
    refine ⟨W, ?_, hWL⟩
    rw [oddTypeII, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_, ?_, hauto_W⟩
    · dsimp only [W, Fin.val_mk]; simp only [show 0 < m by omega, ↓reduceDIte]; exact hB0
    · dsimp only [W, Fin.val_mk]; simp only [show 1 < m by omega, ↓reduceDIte]; exact hB1
    · dsimp only [W, Fin.val_mk]
      simp only [show ¬ (2 * m - 1 < m) by omega, ↓reduceDIte]
      rwa [show (⟨2 * m - 1 - m, by omega⟩ : Fin (m + 1)) = ⟨m + 1 - 2, by omega⟩ from
        Fin.ext (by dsimp; omega)]
    · dsimp only [W, Fin.val_mk]
      simp only [show ¬ (2 * m < m) by omega, ↓reduceDIte]
      rwa [show (⟨2 * m - m, by omega⟩ : Fin (m + 1)) = ⟨m + 1 - 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]

/-- Odd-index identity for Csirik's core count (``):
`2 * csirikCoreCount (2 * m) = csirikCoreCount (2 * m + 1) + csirikCoreCount (m + 1)`
for `m ≥ 2`. -/
theorem csirikCoreCount_odd_identity {m : ℕ} (hm : 2 ≤ m) :
    2 * csirikCoreCount (2 * m) = csirikCoreCount (2 * m + 1) + csirikCoreCount (m + 1) := by
  have hprod :
      2 * csirikCoreCount (2 * m) =
        ((Finset.univ.filter (IsCsirikCore (2 * m))) ×ˢ (Finset.univ : Finset Bool)).card := by
    rw [csirikCoreCount_def, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have heqv :
      (Finset.univ.filter (IsCsirikCore (2 * m + 1)) ∪ oddTypeII hm).card =
        ((Finset.univ.filter (IsCsirikCore (2 * m))) ×ˢ (Finset.univ : Finset Bool)).card :=
    Finset.card_equiv (oddInsertEquiv m).symm (mem_oddInsertEquiv_symm_iff hm)
  rw [hprod, ← heqv, Finset.card_union_of_disjoint (oddTypeII_disjoint_core hm),
    csirikCoreCount_def, card_oddTypeII hm, csirikCoreCount_def]

private def evenInsertEquiv (m : ℕ) :
    (Fin (2 * m) → Bool) × (Fin 2 → Bool) ≃ (Fin (2 * m + 2) → Bool) where
  toFun P :=
    insertMid (splitLeft (by omega : m ≤ 2 * m) P.1) P.2
      (splitRight (by omega : m ≤ 2 * m) P.1)
  invFun W :=
    (joinHalves (splitLeft (by omega : m ≤ 2 * m + 2) W)
      (splitRight (by omega : m ≤ 2 * m + 2) W),
     fun k : Fin 2 ↦ W ⟨m + k.1, by omega⟩)
  left_inv P := by
    rcases P with ⟨A, M⟩
    refine Prod.ext ?_ (funext fun k ↦ ?_)
    · dsimp only; rw [splitLeft_insertMid, splitRight_insertMid, joinHalves_splitLeft_splitRight]
    · dsimp only; rw [insertMid_apply, joinWords_apply_ge _ _ (by dsimp; omega),
        joinWords_apply_lt _ _ (by dsimp; omega)]
      exact congrArg M (Fin.ext (by dsimp; omega))
  right_inv W := by
    ext i; dsimp only
    rw [splitLeft_joinHalves, splitRight_joinHalves, insertMid_apply]
    by_cases hi : i.1 < m
    · rw [joinWords_apply_lt _ _ hi, splitLeft_apply]
    · rw [joinWords_apply_ge _ _ (by dsimp; omega)]
      by_cases him : i.1 - m < 2
      · rw [joinWords_apply_lt _ _ him]; exact congrArg W (Fin.ext (by dsimp; omega))
      · rw [joinWords_apply_ge _ _ (by dsimp; omega), splitRight_apply]
        exact congrArg W (Fin.ext (by dsimp; omega))

private lemma evenInsertEquiv_eq (m : ℕ) (W : Fin (2 * m + 2) → Bool) :
    insertMid (splitLeft (by omega : m ≤ 2 * m + 2) W) (fun k : Fin 2 ↦ W ⟨m + k.1, by omega⟩)
      (splitRight (by omega : m ≤ 2 * m + 2) W) = W := by
  have h := (evenInsertEquiv m).right_inv W
  dsimp only [evenInsertEquiv] at h
  rw [splitLeft_joinHalves, splitRight_joinHalves] at h
  exact h

private def evenTypeII {m : ℕ} (hm : 2 ≤ m) : Finset (Fin (2 * m + 2) → Bool) :=
  Finset.univ.filter fun W ↦
    W ⟨0, by omega⟩ = true ∧ W ⟨1, by omega⟩ = false ∧
    W ⟨2 * m, by omega⟩ = false ∧ W ⟨2 * m + 1, by omega⟩ = true ∧
    autocorrelation W = 2 ^ (2 * m + 1) + 2 ^ m + 1

private lemma evenTypeII_disjoint_core {m : ℕ} (hm : 2 ≤ m) :
    Disjoint (Finset.univ.filter (IsCsirikCore (2 * m + 2))) (evenTypeII hm) := by
  rw [Finset.disjoint_left]
  intro W h1 h2
  rw [Finset.mem_filter] at h1; rw [evenTypeII, Finset.mem_filter] at h2
  have hc := (isCsirikCore_iff (by omega : 2 ≤ 2 * m + 2) W).mp h1.2
  have hauto := hc.2.2.2.2; rw [show 2 * m + 2 - 1 = 2 * m + 1 by omega] at hauto
  have hpow : 0 < 2 ^ m := Nat.two_pow_pos m
  omega

private lemma mem_evenInsertEquiv_symm_iff {m : ℕ} (hm : 2 ≤ m) (W : Fin (2 * m + 2) → Bool) :
    W ∈ Finset.univ.filter (IsCsirikCore (2 * m + 2)) ∪ evenTypeII hm ↔
      (evenInsertEquiv m).symm W ∈
        (Finset.univ.filter (IsCsirikCore (2 * m))) ×ˢ (Finset.univ : Finset (Fin 2 → Bool)) := by
  let A : Fin (2 * m) → Bool :=
    joinHalves (splitLeft (by omega : m ≤ 2 * m + 2) W)
      (splitRight (by omega : m ≤ 2 * m + 2) W)
  have hmod_eq : autocorrelation A % 2 ^ m = autocorrelation W % 2 ^ m := by
    have hA := autocorrelation_joinHalves_mod_pow
      (splitLeft (by omega : m ≤ 2 * m + 2) W) (splitRight (by omega : m ≤ 2 * m + 2) W)
    have hW : autocorrelation W % 2 ^ m =
        conwayNumber (splitRight (by omega : m ≤ 2 * m + 2) W)
          (splitLeft (by omega : m ≤ 2 * m + 2) W) := by
      conv_lhs => rw [← evenInsertEquiv_eq m W]
      exact autocorrelation_insertMid_mod_pow _ _ _
    exact hA.trans hW.symm
  have hA0 : A ⟨0, by omega⟩ = W ⟨0, by omega⟩ := by
    dsimp [A]; rw [joinHalves_apply_lt _ _ (by dsimp; omega), splitLeft_apply]
    exact congrArg W (Fin.ext (by simp))
  have hA1 : A ⟨1, by omega⟩ = W ⟨1, by omega⟩ := by
    dsimp [A]; rw [joinHalves_apply_lt _ _ (by dsimp; omega), splitLeft_apply]
    exact congrArg W (Fin.ext (by simp))
  have hA2m2 : A ⟨2 * m - 2, by omega⟩ = W ⟨2 * m, by omega⟩ := by
    dsimp [A]; rw [joinHalves_apply_ge _ _ (by dsimp; omega), splitRight_apply]
    exact congrArg W (Fin.ext (by dsimp; omega))
  have hA2m1 : A ⟨2 * m - 1, by omega⟩ = W ⟨2 * m + 1, by omega⟩ := by
    dsimp [A]; rw [joinHalves_apply_ge _ _ (by dsimp; omega), splitRight_apply]
    exact congrArg W (Fin.ext (by dsimp; omega))
  have hA_auto : autocorrelation A = 2 ^ (2 * m - 1) + 1 ↔ autocorrelation W % 2 ^ m = 1 :=
    ⟨fun h ↦ by rw [← hmod_eq, h]; exact two_pow_add_one_mod (by omega) (by omega),
     fun h ↦ lem_correctAutocorrelation_i hm (hmod_eq.trans h)⟩
  have hW_auto :
      autocorrelation W = 2 ^ (2 * m + 1) + 1 ∨
        autocorrelation W = 2 ^ (2 * m + 1) + 2 ^ m + 1 ↔
        autocorrelation W % 2 ^ m = 1 :=
    ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ two_pow_add_one_mod (by omega) (by omega))
      (fun h2 ↦ h2 ▸ two_pow_add_two_pow_add_one_mod (by omega) le_rfl (by omega)),
     lem_correctAutocorrelation_iii hm⟩
  rw [Finset.mem_product, Finset.mem_filter, Finset.mem_union, Finset.mem_filter, evenTypeII,
    Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, and_true]
  change _ ↔ IsCsirikCore (2 * m) A
  rw [isCsirikCore_iff (by omega : 2 ≤ 2 * m), isCsirikCore_iff (by omega : 2 ≤ 2 * m + 2)]
  rw [hA0, hA1, hA2m2, hA2m1, hA_auto, ← hW_auto]
  have e1 : (⟨2 * m + 2 - 2, by omega⟩ : Fin (2 * m + 2)) = ⟨2 * m, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  simp only [e1, show 2 * m + 2 - 1 = 2 * m + 1 by omega]
  tauto

private lemma card_evenTypeII {m : ℕ} (hm : 2 ≤ m) :
    (evenTypeII hm).card = (Finset.univ.filter (IsCsirikCore (m + 1))).card := by
  refine Finset.card_bij (fun W _ ↦ splitLeft (by omega : m + 1 ≤ 2 * m + 2) W) ?_ ?_ ?_
  · intro W hW
    rw [evenTypeII, Finset.mem_filter] at hW
    rcases hW with ⟨_, h0, h1, h2m, h2m1, hauto⟩
    have hmod : autocorrelation W % 2 ^ (m + 1) = 2 ^ m + 1 :=
      hauto ▸ two_pow_add_two_pow_add_one_mod_succ (by omega : m + 1 ≤ 2 * m + 1) (by omega)
    obtain ⟨hB_eq, hB_auto⟩ :=
      splitRight_eq_splitLeft_of_mod_succ (by omega : 1 ≤ m) (by omega : m + 1 ≤ 2 * m + 2) hmod
    have hBm1 : splitLeft (by omega : m + 1 ≤ 2 * m + 2) W ⟨m + 1 - 2, by omega⟩ = false := by
      have hB2 := congrFun hB_eq ⟨m + 1 - 2, by omega⟩
      rw [splitRight_apply] at hB2; dsimp only [Fin.val_mk] at hB2
      rw [show (⟨2 * m + 2 - (m + 1) + (m + 1 - 2), by omega⟩ : Fin (2 * m + 2)) =
        ⟨2 * m, by omega⟩ from Fin.ext (by dsimp; omega), h2m] at hB2
      exact hB2.symm
    have hBm : splitLeft (by omega : m + 1 ≤ 2 * m + 2) W ⟨m + 1 - 1, by omega⟩ = true := by
      have hB2 := congrFun hB_eq ⟨m + 1 - 1, by omega⟩
      rw [splitRight_apply] at hB2; dsimp only [Fin.val_mk] at hB2
      rw [show (⟨2 * m + 2 - (m + 1) + (m + 1 - 1), by omega⟩ : Fin (2 * m + 2)) =
        ⟨2 * m + 1, by omega⟩ from Fin.ext (by dsimp; omega), h2m1] at hB2
      exact hB2.symm
    rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    rw [isCsirikCore_iff (by omega : 2 ≤ m + 1)]
    refine ⟨by rw [splitLeft_apply]; exact h0, by rw [splitLeft_apply]; exact h1,
      hBm1, hBm, by rw [Nat.add_sub_cancel]; exact hB_auto⟩
  · intro W₁ hW₁ W₂ hW₂ hEq
    rw [evenTypeII, Finset.mem_filter] at hW₁ hW₂
    have hmod₁ : autocorrelation W₁ % 2 ^ (m + 1) = 2 ^ m + 1 :=
      hW₁.2.2.2.2.2 ▸
        two_pow_add_two_pow_add_one_mod_succ (by omega : m + 1 ≤ 2 * m + 1) (by omega)
    have hmod₂ : autocorrelation W₂ % 2 ^ (m + 1) = 2 ^ m + 1 :=
      hW₂.2.2.2.2.2 ▸
        two_pow_add_two_pow_add_one_mod_succ (by omega : m + 1 ≤ 2 * m + 1) (by omega)
    have hR₁ := (splitRight_eq_splitLeft_of_mod_succ (by omega : 1 ≤ m)
      (by omega : m + 1 ≤ 2 * m + 2) hmod₁).1
    have hR₂ := (splitRight_eq_splitLeft_of_mod_succ (by omega : 1 ≤ m)
      (by omega : m + 1 ≤ 2 * m + 2) hmod₂).1
    have hR_eq : splitRight (by omega : m + 1 ≤ 2 * m + 2) W₁ =
        splitRight (by omega : m + 1 ≤ 2 * m + 2) W₂ := hR₁.trans (hEq.trans hR₂.symm)
    ext k
    by_cases hk : k.1 < m + 1
    · simpa [splitLeft_apply] using congrFun hEq ⟨k.1, hk⟩
    · have := congrFun hR_eq ⟨k.1 - (m + 1), by omega⟩
      rw [splitRight_apply, splitRight_apply] at this
      rwa [show (⟨2 * m + 2 - (m + 1) + (k.1 - (m + 1)), by omega⟩ : Fin (2 * m + 2)) = k from
        Fin.ext (by dsimp; omega)] at this
  · intro B hB
    rw [Finset.mem_filter] at hB
    rcases (isCsirikCore_iff (by omega : 2 ≤ m + 1) B).mp hB.2 with
      ⟨hB0, hB1, hBm1, hBm, hBauto⟩
    rw [Nat.add_sub_cancel] at hBauto
    let W : Fin (2 * m + 2) → Bool := fun k ↦
      if hk : k.1 < m + 1 then B ⟨k.1, hk⟩ else B ⟨k.1 - (m + 1), by omega⟩
    have hWL : splitLeft (by omega : m + 1 ≤ 2 * m + 2) W = B := by
      ext j; rw [splitLeft_apply]; dsimp only [W]; simp only [j.isLt, ↓reduceDIte]
    have hWR : splitRight (by omega : m + 1 ≤ 2 * m + 2) W = B := by
      ext j; rw [splitRight_apply]; dsimp only [W]
      simp only [show ¬ (2 * m + 2 - (m + 1) + j.1 < m + 1) by omega, ↓reduceDIte]
      exact congrArg B (Fin.ext (by dsimp; omega))
    have hmod_succ : autocorrelation W % 2 ^ (m + 1) = 2 ^ m + 1 := by
      rw [autocorrelation_mod_two_pow (by omega : m + 1 ≤ 2 * m + 2) W, hWR, hWL,
        ← autocorrelation_def, hBauto]
    have hmod_m : autocorrelation W % 2 ^ m = 1 := by
      rw [← Nat.mod_mod_of_dvd (autocorrelation W) (Nat.pow_dvd_pow 2 (by omega : m ≤ m + 1)),
        hmod_succ]
      exact two_pow_add_one_mod le_rfl (by omega)
    have hauto_W : autocorrelation W = 2 ^ (2 * m + 1) + 2 ^ m + 1 := by
      rcases lem_correctAutocorrelation_iii hm hmod_m with h1 | h2
      · exfalso
        have hmod1 : autocorrelation W % 2 ^ (m + 1) = 1 :=
          h1 ▸ two_pow_add_one_mod (by omega : m + 1 ≤ 2 * m + 1) (by omega)
        have hpow : 0 < 2 ^ m := Nat.two_pow_pos m
        omega
      · exact h2
    refine ⟨W, ?_, hWL⟩
    rw [evenTypeII, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_, ?_, hauto_W⟩
    · dsimp only [W, Fin.val_mk]; simp only [show 0 < m + 1 by omega, ↓reduceDIte]; exact hB0
    · dsimp only [W, Fin.val_mk]; simp only [show 1 < m + 1 by omega, ↓reduceDIte]; exact hB1
    · dsimp only [W, Fin.val_mk]
      simp only [show ¬ (2 * m < m + 1) by omega, ↓reduceDIte]
      rwa [show (⟨2 * m - (m + 1), by omega⟩ : Fin (m + 1)) = ⟨m + 1 - 2, by omega⟩ from
        Fin.ext (by dsimp; omega)]
    · dsimp only [W, Fin.val_mk]
      simp only [show ¬ (2 * m + 1 < m + 1) by omega, ↓reduceDIte]
      rwa [show (⟨2 * m + 1 - (m + 1), by omega⟩ : Fin (m + 1)) = ⟨m + 1 - 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]

/-- Even-index identity for Csirik's core count (``):
`4 * csirikCoreCount (2 * m) = csirikCoreCount (2 * m + 2) + csirikCoreCount (m + 1)`
for `m ≥ 2`. -/
theorem csirikCoreCount_even_identity {m : ℕ} (hm : 2 ≤ m) :
    4 * csirikCoreCount (2 * m) = csirikCoreCount (2 * m + 2) + csirikCoreCount (m + 1) := by
  have hprod :
      4 * csirikCoreCount (2 * m) =
        ((Finset.univ.filter (IsCsirikCore (2 * m))) ×ˢ
          (Finset.univ : Finset (Fin 2 → Bool))).card := by
    rw [csirikCoreCount_def, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    norm_num [mul_comm]
  have heqv :
      (Finset.univ.filter (IsCsirikCore (2 * m + 2)) ∪ evenTypeII hm).card =
        ((Finset.univ.filter (IsCsirikCore (2 * m))) ×ˢ
          (Finset.univ : Finset (Fin 2 → Bool))).card :=
    Finset.card_equiv (evenInsertEquiv m).symm (mem_evenInsertEquiv_symm_iff hm)
  rw [hprod, ← heqv, Finset.card_union_of_disjoint (evenTypeII_disjoint_core hm),
    csirikCoreCount_def, card_evenTypeII hm, csirikCoreCount_def]

end CoreIdentities

section Recurrences

/-- Lower bound ensuring well-behaved subtraction in `csirikCoreCount_odd_recurrence`. -/
lemma csirikCoreCount_odd_le {m : ℕ} (hm : 2 ≤ m) :
    csirikCoreCount (m + 1) ≤ 2 * csirikCoreCount (2 * m) := by
  have h := csirikCoreCount_odd_identity hm
  omega

/-- Odd-index recurrence for `csirikCoreCount` (``):
`csirikCoreCount (2 * m + 1) = 2 * csirikCoreCount (2 * m) - csirikCoreCount (m + 1)`
for `m ≥ 2`. -/
theorem csirikCoreCount_odd_recurrence {m : ℕ} (hm : 2 ≤ m) :
    csirikCoreCount (2 * m + 1) = 2 * csirikCoreCount (2 * m) - csirikCoreCount (m + 1) := by
  have h := csirikCoreCount_odd_identity hm
  omega

/-- Even-index recurrence for `csirikCoreCount` (``):
`csirikCoreCount (2 * m) = 2 * csirikCoreCount (2 * m - 1) + csirikCoreCount m` for `m ≥ 3`. -/
theorem csirikCoreCount_even_recurrence {m : ℕ} (hm : 3 ≤ m) :
    csirikCoreCount (2 * m) = 2 * csirikCoreCount (2 * m - 1) + csirikCoreCount m := by
  have hodd := csirikCoreCount_odd_identity (m := m - 1) (by omega)
  have heven := csirikCoreCount_even_identity (m := m - 1) (by omega)
  rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at hodd
  rw [show 2 * (m - 1) + 2 = 2 * m by omega, show m - 1 + 1 = m by omega] at heven
  omega

/-- Unified signed recurrence for `csirikCoreCount` (``):
`(csirikCoreCount n : ℤ) = 2 * csirikCoreCount (n - 1) + (-1) ^ n * csirikCoreCount ((n + 1) / 2)`
for `n ≥ 5`. -/
theorem csirikCoreCount_recurrence {n : ℕ} (hn : 5 ≤ n) :
    (csirikCoreCount n : ℤ) =
      2 * (csirikCoreCount (n - 1) : ℤ) +
        (-1) ^ n * (csirikCoreCount ((n + 1) / 2) : ℤ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 3 ≤ m := by omega
    have hpow : (-1 : ℤ) ^ (m + m) = 1 := by rw [← Nat.two_mul, pow_mul]; norm_num
    have hdiv : (m + m + 1) / 2 = m := by omega
    have hrec := csirikCoreCount_even_recurrence hm
    rw [show 2 * m = m + m by omega] at hrec
    rw [hpow, hdiv, one_mul]
    exact_mod_cast hrec
  · have hm : 2 ≤ m := by omega
    have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul, pow_one]; norm_num
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hid := csirikCoreCount_odd_identity hm
    rw [hpow, hdiv, show 2 * m + 1 - 1 = 2 * m by omega]
    have hcast : 2 * (csirikCoreCount (2 * m) : ℤ) =
        (csirikCoreCount (2 * m + 1) : ℤ) + (csirikCoreCount (m + 1) : ℤ) := by
      exact_mod_cast hid
    linarith

private lemma isCsirikCore_three_iff (A : Fin 3 → Bool) :
    IsCsirikCore 3 A ↔ A = ![true, false, true] := by
  rw [isCsirikCore_iff (by omega : 2 ≤ 3)]
  constructor
  · rintro ⟨h0, h1, -, h2, -⟩
    change A 0 = true at h0; change A 1 = false at h1; change A 2 = true at h2
    ext i; fin_cases i <;> simp [h0, h1, h2]
  · rintro rfl
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    rw [autocorrelation_def, conwayNumber_def, Fin.sum_univ_three]
    have d0 : conwayDelta ![true, false, true] ![true, false, true] 0 = 1 :=
      (conwayDelta_eq_one_iff _ _ _).mpr ((conwayMatch_zero_iff (by omega) _ _).mpr rfl)
    have d1 : conwayDelta ![true, false, true] ![true, false, true] 1 = 0 := by
      rw [conwayDelta_eq_zero_iff, conwayMatch_iff]
      intro h; have h0 := h ⟨0, by decide⟩; simp at h0
    have d2 : conwayDelta ![true, false, true] ![true, false, true] 2 = 1 := by
      rw [conwayDelta_eq_one_iff, conwayMatch_iff]
      intro j; fin_cases j; simp
    change conwayDelta ![true, false, true] ![true, false, true] 0 * 2 ^ (3 - 1 - 0) +
      conwayDelta ![true, false, true] ![true, false, true] 1 * 2 ^ (3 - 1 - 1) +
      conwayDelta ![true, false, true] ![true, false, true] 2 * 2 ^ (3 - 1 - 2) = 2 ^ (3 - 1) + 1
    rw [d0, d1, d2]; norm_num

private lemma isCsirikCore_four_iff (A : Fin 4 → Bool) :
    IsCsirikCore 4 A ↔ A = ![true, false, false, true] := by
  rw [isCsirikCore_iff (by omega : 2 ≤ 4)]
  constructor
  · rintro ⟨h0, h1, h2, h3, -⟩
    change A 0 = true at h0; change A 1 = false at h1
    change A 2 = false at h2; change A 3 = true at h3
    ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, lem_correctAutocorrelation_i_counterexample.2.1⟩

/-- Exact core count $c_3^* = 1$ (unique word `HTH`). -/
theorem csirikCoreCount_three : csirikCoreCount 3 = 1 := by
  rw [csirikCoreCount_def]
  have hfilter : Finset.univ.filter (IsCsirikCore 3) = {![true, false, true]} := by
    ext A; simp [isCsirikCore_three_iff]
  rw [hfilter, Finset.card_singleton]

/-- Exact core count $c_4^* = 1$ (unique word `HTTH`). -/
theorem csirikCoreCount_four : csirikCoreCount 4 = 1 := by
  rw [csirikCoreCount_def]
  have hfilter : Finset.univ.filter (IsCsirikCore 4) = {![true, false, false, true]} := by
    ext A; simp [isCsirikCore_four_iff]
  rw [hfilter, Finset.card_singleton]

private lemma optStratCount_eq_two_mul_core_succ {k : ℕ} (hk : 3 ≤ k) :
    optStratCount (k + 1) = 2 * csirikCoreCount k := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk4
  · rw [optStratCount_four, csirikCoreCount_three]
  · have hcor := prop_csirik_corollary (n := k + 1) (by omega)
    rwa [Nat.add_sub_cancel] at hcor

/-- Theorem 1 (``, ``): for `n ≥ 6`,
`(optStratCount n : ℤ) = 2 * optStratCount (n - 1) - (-1) ^ n * optStratCount (n / 2 + 1)`. -/
theorem thm_cn_recurrence {n : ℕ} (hn : 6 ≤ n) :
    (optStratCount n : ℤ) =
      2 * (optStratCount (n - 1) : ℤ) - (-1) ^ n * (optStratCount (n / 2 + 1) : ℤ) := by
  have h1 := prop_csirik_corollary (by omega : 5 ≤ n)
  have h2 := prop_csirik_corollary (n := n - 1) (by omega)
  have h3 := optStratCount_eq_two_mul_core_succ (k := n / 2) (by omega)
  have hrec := csirikCoreCount_recurrence (n := n - 1) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega, show (n - 1 + 1) / 2 = n / 2 by omega] at hrec
  have hpow : (-1 : ℤ) ^ n = -((-1 : ℤ) ^ (n - 1)) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  have hc1 : (optStratCount n : ℤ) = 2 * (csirikCoreCount (n - 1) : ℤ) := by exact_mod_cast h1
  have hc2 : (optStratCount (n - 1) : ℤ) = 2 * (csirikCoreCount (n - 2) : ℤ) := by
    exact_mod_cast h2
  have hc3 : (optStratCount (n / 2 + 1) : ℤ) = 2 * (csirikCoreCount (n / 2) : ℤ) := by
    exact_mod_cast h3
  rw [hc1, hc2, hc3, hpow]
  linarith

/-- Odd-index `ℕ` recurrence for `optStratCount` (``):
`optStratCount (2 * m + 1) = 2 * optStratCount (2 * m) + optStratCount (m + 1)` for `m ≥ 3`. -/
theorem optStratCount_odd_recurrence {m : ℕ} (hm : 3 ≤ m) :
    optStratCount (2 * m + 1) = 2 * optStratCount (2 * m) + optStratCount (m + 1) := by
  have h := thm_cn_recurrence (n := 2 * m + 1) (by omega)
  have hpow : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul, pow_one]; norm_num
  have hdiv : (2 * m + 1) / 2 + 1 = m + 1 := by omega
  rw [hpow, hdiv, show 2 * m + 1 - 1 = 2 * m by omega] at h
  omega

/-- Additive form of the even-index recurrence for `optStratCount`. -/
lemma optStratCount_even_add_eq {m : ℕ} (hm : 3 ≤ m) :
    optStratCount (2 * m) + optStratCount (m + 1) = 2 * optStratCount (2 * m - 1) := by
  have h := thm_cn_recurrence (n := 2 * m) (by omega)
  have hpow : (-1 : ℤ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have hdiv : 2 * m / 2 + 1 = m + 1 := by omega
  rw [hpow, hdiv] at h
  omega

/-- Lower bound ensuring well-behaved subtraction in `optStratCount_even_recurrence`. -/
theorem optStratCount_even_le {m : ℕ} (hm : 3 ≤ m) :
    optStratCount (m + 1) ≤ 2 * optStratCount (2 * m - 1) := by
  have h := optStratCount_even_add_eq hm
  omega

/-- Even-index `ℕ` recurrence for `optStratCount` (``):
`optStratCount (2 * m) = 2 * optStratCount (2 * m - 1) - optStratCount (m + 1)` for `m ≥ 3`. -/
theorem optStratCount_even_recurrence {m : ℕ} (hm : 3 ≤ m) :
    optStratCount (2 * m) = 2 * optStratCount (2 * m - 1) - optStratCount (m + 1) := by
  have h := optStratCount_even_add_eq hm
  omega

end Recurrences

section ExactValues

/-- Exact optimal strategy count $c_5 = 2$ (Tables 4–5). -/
theorem optStratCount_five : optStratCount 5 = 2 := by
  rw [prop_csirik_corollary (by omega), csirikCoreCount_four]

/-- Exact optimal strategy count $c_6 = 2$ (Tables 4–5). -/
theorem optStratCount_six : optStratCount 6 = 2 := by
  rw [optStratCount_even_recurrence (m := 3) (by omega), optStratCount_five, optStratCount_four]

/-- Exact optimal strategy count $c_7 = 6$ (Tables 4–5). -/
theorem optStratCount_seven : optStratCount 7 = 6 := by
  rw [optStratCount_odd_recurrence (m := 3) (by omega), optStratCount_six, optStratCount_four]

/-- Exact optimal strategy count $c_8 = 10$ (Tables 4–5). -/
theorem optStratCount_eight : optStratCount 8 = 10 := by
  rw [optStratCount_even_recurrence (m := 4) (by omega), optStratCount_seven, optStratCount_five]

/-- Exact optimal strategy count $c_9 = 22$ (Tables 4–5). -/
theorem optStratCount_nine : optStratCount 9 = 22 := by
  rw [optStratCount_odd_recurrence (m := 4) (by omega), optStratCount_eight, optStratCount_five]

/-- Exact optimal strategy count $c_{10} = 42$ (Tables 4–5). -/
theorem optStratCount_ten : optStratCount 10 = 42 := by
  rw [optStratCount_even_recurrence (m := 5) (by omega), optStratCount_nine, optStratCount_six]

/-- Exact optimal strategy count $c_{11} = 86$ (Tables 4–5). -/
theorem optStratCount_eleven : optStratCount 11 = 86 := by
  rw [optStratCount_odd_recurrence (m := 5) (by omega), optStratCount_ten, optStratCount_six]

/-- Exact optimal strategy count $c_{12} = 166$ (Tables 4–5). -/
theorem optStratCount_twelve : optStratCount 12 = 166 := by
  rw [optStratCount_even_recurrence (m := 6) (by omega),
    optStratCount_eleven, optStratCount_seven]

/-- Exact optimal strategy count $c_{13} = 338$ (Tables 4–5). -/
theorem optStratCount_thirteen : optStratCount 13 = 338 := by
  rw [optStratCount_odd_recurrence (m := 6) (by omega), optStratCount_twelve, optStratCount_seven]

/-- Exact optimal strategy count $c_{14} = 666$ (Tables 4–5). -/
theorem optStratCount_fourteen : optStratCount 14 = 666 := by
  rw [optStratCount_even_recurrence (m := 7) (by omega),
    optStratCount_thirteen, optStratCount_eight]

/-- Exact optimal strategy count $c_{15} = 1342$ (Tables 4–5). -/
theorem optStratCount_fifteen : optStratCount 15 = 1342 := by
  rw [optStratCount_odd_recurrence (m := 7) (by omega),
    optStratCount_fourteen, optStratCount_eight]

/-- Exact optimal strategy count $c_{16} = 2662$ (Table 5). -/
theorem optStratCount_sixteen : optStratCount 16 = 2662 := by
  rw [optStratCount_even_recurrence (m := 8) (by omega),
    optStratCount_fifteen, optStratCount_nine]

/-- Exact optimal strategy count $c_{17} = 5346$ (Table 5). -/
theorem optStratCount_seventeen : optStratCount 17 = 5346 := by
  rw [optStratCount_odd_recurrence (m := 8) (by omega), optStratCount_sixteen, optStratCount_nine]

/-- Exact optimal strategy count $c_{18} = 10650$ (Table 5). -/
theorem optStratCount_eighteen : optStratCount 18 = 10650 := by
  rw [optStratCount_even_recurrence (m := 9) (by omega),
    optStratCount_seventeen, optStratCount_ten]

/-- Exact optimal strategy count $c_{19} = 21342$ (Table 5). -/
theorem optStratCount_nineteen : optStratCount 19 = 21342 := by
  rw [optStratCount_odd_recurrence (m := 9) (by omega), optStratCount_eighteen, optStratCount_ten]

/-- Exact optimal strategy count $c_{20} = 42598$ (Table 5). -/
theorem optStratCount_twenty : optStratCount 20 = 42598 := by
  rw [optStratCount_even_recurrence (m := 10) (by omega),
    optStratCount_nineteen, optStratCount_eleven]

/-- Exact optimal strategy count $c_{21} = 85282$ (Table 5). -/
theorem optStratCount_twentyone : optStratCount 21 = 85282 := by
  rw [optStratCount_odd_recurrence (m := 10) (by omega),
    optStratCount_twenty, optStratCount_eleven]

/-- Exact optimal strategy count $c_{22} = 170398$ (Table 5). -/
theorem optStratCount_twentytwo : optStratCount 22 = 170398 := by
  rw [optStratCount_even_recurrence (m := 11) (by omega),
    optStratCount_twentyone, optStratCount_twelve]

/-- Exact optimal strategy count $c_{23} = 340962$ (Table 5). -/
theorem optStratCount_twentythree : optStratCount 23 = 340962 := by
  rw [optStratCount_odd_recurrence (m := 11) (by omega),
    optStratCount_twentytwo, optStratCount_twelve]

/-- Exact optimal strategy count $c_{24} = 681586$ (Table 5). -/
theorem optStratCount_twentyfour : optStratCount 24 = 681586 := by
  rw [optStratCount_even_recurrence (m := 12) (by omega),
    optStratCount_twentythree, optStratCount_thirteen]

/-- Exact optimal strategy count $c_{25} = 1363510$ (Table 5). -/
theorem optStratCount_twentyfive : optStratCount 25 = 1363510 := by
  rw [optStratCount_odd_recurrence (m := 12) (by omega),
    optStratCount_twentyfour, optStratCount_thirteen]

/-- Packaged values of `optStratCount n` for `3 ≤ n ≤ 15` (``,
Table 4). -/
theorem optStratCount_table4_values :
    optStratCount 3 = 4 ∧ optStratCount 4 = 2 ∧ optStratCount 5 = 2 ∧ optStratCount 6 = 2 ∧
    optStratCount 7 = 6 ∧ optStratCount 8 = 10 ∧ optStratCount 9 = 22 ∧ optStratCount 10 = 42 ∧
    optStratCount 11 = 86 ∧ optStratCount 12 = 166 ∧ optStratCount 13 = 338 ∧
    optStratCount 14 = 666 ∧ optStratCount 15 = 1342 :=
  ⟨optStratCount_three, optStratCount_four, optStratCount_five, optStratCount_six,
   optStratCount_seven, optStratCount_eight, optStratCount_nine, optStratCount_ten,
   optStratCount_eleven, optStratCount_twelve, optStratCount_thirteen, optStratCount_fourteen,
   optStratCount_fifteen⟩

/-- Packaged values of `optStratCount n` for `5 ≤ n ≤ 25` (``,
Table 5). -/
theorem optStratCount_table5_values :
    optStratCount 5 = 2 ∧ optStratCount 6 = 2 ∧ optStratCount 7 = 6 ∧ optStratCount 8 = 10 ∧
    optStratCount 9 = 22 ∧ optStratCount 10 = 42 ∧ optStratCount 11 = 86 ∧
    optStratCount 12 = 166 ∧ optStratCount 13 = 338 ∧ optStratCount 14 = 666 ∧
    optStratCount 15 = 1342 ∧ optStratCount 16 = 2662 ∧ optStratCount 17 = 5346 ∧
    optStratCount 18 = 10650 ∧ optStratCount 19 = 21342 ∧ optStratCount 20 = 42598 ∧
    optStratCount 21 = 85282 ∧ optStratCount 22 = 170398 ∧ optStratCount 23 = 340962 ∧
    optStratCount 24 = 681586 ∧ optStratCount 25 = 1363510 :=
  ⟨optStratCount_five, optStratCount_six, optStratCount_seven, optStratCount_eight,
   optStratCount_nine, optStratCount_ten, optStratCount_eleven, optStratCount_twelve,
   optStratCount_thirteen, optStratCount_fourteen, optStratCount_fifteen, optStratCount_sixteen,
   optStratCount_seventeen, optStratCount_eighteen, optStratCount_nineteen, optStratCount_twenty,
   optStratCount_twentyone, optStratCount_twentytwo, optStratCount_twentythree,
   optStratCount_twentyfour, optStratCount_twentyfive⟩

end ExactValues

end Papers.arxiv_2107_06952
