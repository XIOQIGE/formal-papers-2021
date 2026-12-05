module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Xue Zhu, "Quasi-Stirling
   Polynomials on Multisets", arXiv:2106.04347, https://arxiv.org/abs/2106.04347, DOI:
   https://doi.org/10.1016/j.aam.2022.102415. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04347.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Ring

/-!
# Prüfer Pairs and Peeling Equivalence

Formalization of Lemmas `\ref{lemiden}` and `\ref{lemP}`, together with the peeling
equivalence between `ValidTreeCode` and `PruferPair`, from Sherry H. F. Yan and Xue Zhu,
"Quasi-Stirling Polynomials on Multisets" (`arXiv:2106.04347`, `multis.tex` L355-360, L401-492).
All declarations reside in `namespace Papers.arxiv_2106_04347` under standard Lean axioms.
-/

namespace Papers.arxiv_2106_04347

public section

/-! ### 1. Binomial Identity and Prüfer Pair Cardinality (`\ref{lemiden}`, `\ref{lemP}`) -/

private lemma sum_Icc_mul_choose_pred_eq_aux {n : ℕ} (hn : 1 ≤ n) : ∀ m : ℕ,
    ∑ ℓ ∈ Finset.Icc 1 m, ℓ * (n + m - ℓ - 1).choose (n - 1) = (n + m).choose (n + 1)
  | 0 => by simp
  | m + 1 => by
    have hIcc : (Finset.Icc 0 m).image (· + 1) = Finset.Icc 1 (m + 1) := by
      ext x; simp only [Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun _ ↦ ⟨x - 1, by omega, by omega⟩⟩
    have hrev : (Finset.Icc 0 m).image (fun j ↦ n + m - j - 1) =
        Finset.Icc (n - 1) (n + m - 1) := by
      ext r; simp only [Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun _ ↦ ⟨n + m - 1 - r, by omega, by omega⟩⟩
    have hshift : ∑ ℓ ∈ Finset.Icc 1 (m + 1), ℓ * (n + (m + 1) - ℓ - 1).choose (n - 1) =
        ∑ j ∈ Finset.Icc 0 m, (j + 1) * (n + m - j - 1).choose (n - 1) := by
      rw [← hIcc, Finset.sum_image (fun _ _ _ _ _ ↦ by omega)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show n + (m + 1) - (j + 1) - 1 = n + m - j - 1 by omega]
    have hsplit : ∑ j ∈ Finset.Icc 0 m, (j + 1) * (n + m - j - 1).choose (n - 1) =
        (∑ j ∈ Finset.Icc 0 m, j * (n + m - j - 1).choose (n - 1)) +
          ∑ j ∈ Finset.Icc 0 m, (n + m - j - 1).choose (n - 1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ add_one_mul _ _
    have hhead : ∑ j ∈ Finset.Icc 0 m, j * (n + m - j - 1).choose (n - 1) =
        (n + m).choose (n + 1) := by
      rw [show Finset.Icc 0 m = insert 0 (Finset.Icc 1 m) by ext; simp; omega,
        Finset.sum_insert (by simp), zero_mul, zero_add, sum_Icc_mul_choose_pred_eq_aux hn m]
    have htail : ∑ j ∈ Finset.Icc 0 m, (n + m - j - 1).choose (n - 1) = (n + m).choose n := by
      have hinj : ∀ a ∈ (Finset.Icc 0 m : Set ℕ), ∀ b ∈ (Finset.Icc 0 m : Set ℕ),
          n + m - a - 1 = n + m - b - 1 → a = b := fun a ha b hb _ ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega
      rw [← Finset.sum_image (f := fun r ↦ r.choose (n - 1)) hinj, hrev,
        Nat.sum_Icc_choose (n + m - 1) (n - 1),
        show n + m - 1 + 1 = n + m by omega, show n - 1 + 1 = n by omega]
    rw [hshift, hsplit, hhead, htail, add_comm]
    simpa [Nat.succ_eq_add_one, Nat.add_assoc] using (Nat.choose_succ_succ (n + m) n).symm

/-- Combinatorial binomial identity (`Lemma \ref{lemiden}`, eq `(\ref{eqiden})`):
for `1 ≤ n` and `1 ≤ m`,
`∑ ℓ ∈ Icc 1 m, ℓ * (n + m - ℓ - 1).choose (n - 1) = (n + m).choose (n + 1)`. -/
theorem sum_Icc_mul_choose_pred_eq {n m : ℕ} (hn : 1 ≤ n) (_hm : 1 ≤ m) :
    ∑ ℓ ∈ Finset.Icc 1 m, ℓ * (n + m - ℓ - 1).choose (n - 1) = (n + m).choose (n + 1) :=
  sum_Icc_mul_choose_pred_eq_aux hn m

private def toNonZeroEven {n : ℕ} {k : ℕ → ℕ} :
    EvenVertex n k → Option {v : EvenVertex n k // v ≠ none}
  | none => none | some x => some ⟨some x, Option.some_ne_none x⟩

private lemma card_filterMap_toNonZeroEven_add {n : ℕ} {k : ℕ → ℕ}
    (P : Multiset (EvenVertex n k)) :
    (P.filterMap toNonZeroEven).card + P.count none = P.card := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a _ ih => cases a with
    | none => rw [Multiset.filterMap_cons_none (h := rfl), Multiset.count_cons_self,
        Multiset.card_cons]; omega
    | some x => rw [Multiset.filterMap_cons_some toNonZeroEven _ _ rfl, Multiset.card_cons,
        Multiset.card_cons, Multiset.count_cons_of_ne (Option.some_ne_none x).symm]; omega

private lemma count_filterMap_toNonZeroEven {n : ℕ} {k : ℕ → ℕ}
    (P : Multiset (EvenVertex n k)) (v : {w : EvenVertex n k // w ≠ none}) :
    (P.filterMap toNonZeroEven).count v = P.count v.1 := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a _ ih => cases a with
    | none => rw [Multiset.filterMap_cons_none (h := rfl), ih, Multiset.count_cons_of_ne v.2]
    | some x =>
      rw [Multiset.filterMap_cons_some toNonZeroEven _ _ rfl, Multiset.count_cons,
        Multiset.count_cons, ih]
      by_cases h : v = ⟨some x, Option.some_ne_none x⟩
      · simp [h]
      · have h1 : v.1 ≠ some x := fun heq ↦ h (Subtype.ext heq); simp [h, h1]

private def reconstructP {n m : ℕ} {k : ℕ → ℕ} (ℓ : ℕ)
    (s : Sym {v : EvenVertex n k // v ≠ none} (m - ℓ)) : Multiset (EvenVertex n k) :=
  Multiset.replicate ℓ none + (s : Multiset {v : EvenVertex n k // v ≠ none}).map Subtype.val

private lemma count_none_reconstructP {n m : ℕ} {k : ℕ → ℕ} (ℓ : ℕ)
    (s : Sym {v : EvenVertex n k // v ≠ none} (m - ℓ)) :
    (reconstructP (m := m) ℓ s).count none = ℓ := by
  rw [reconstructP, Multiset.count_add, Multiset.count_replicate, ite_eq_left_iff.mpr (by simp),
    Multiset.count_eq_zero.mpr fun h ↦ by
      obtain ⟨v, _, hv⟩ := Multiset.mem_map.mp h; exact v.2 hv, add_zero]

private lemma count_ne_none_reconstructP {n m : ℕ} {k : ℕ → ℕ} (ℓ : ℕ)
    (s : Sym {v : EvenVertex n k // v ≠ none} (m - ℓ))
    (v : {w : EvenVertex n k // w ≠ none}) :
    (reconstructP (m := m) ℓ s).count v.1 = (s : Multiset _).count v := by
  rw [reconstructP, Multiset.count_add, Multiset.count_replicate,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm v.2), zero_add,
    Multiset.count_map_eq_count' Subtype.val _ Subtype.coe_injective]

private abbrev PruferSlot {n : ℕ} {k : ℕ → ℕ} (m : ℕ) (P : Multiset (EvenVertex n k)) : Type :=
  {q : EvenVertex n k × Fin (m + 1) // q.1 ∈ P ∧ 1 ≤ q.2.val ∧ q.2.val ≤ P.count q.1}

private lemma card_pruferSlot {n m : ℕ} {k : ℕ → ℕ} {P : Multiset (EvenVertex n k)}
    (hP : P.card = m) : Fintype.card (PruferSlot m P) = m := by
  let e : PruferSlot m P ≃ Σ v : P.toFinset, Fin (P.count v.1) :=
    { toFun := fun ⟨⟨v, j⟩, hv, hj1, hj2⟩ ↦ ⟨⟨v, Multiset.mem_toFinset.mpr hv⟩,
        ⟨j.val - 1, by dsimp only at hj1 hj2 ⊢; omega⟩⟩
      invFun := fun ⟨⟨v, hv⟩, j⟩ ↦ ⟨(v, ⟨j.val + 1, by
        have := (Multiset.count_le_card v P).trans hP.le
        have := j.isLt; dsimp only at this; omega⟩),
        Multiset.mem_toFinset.mp hv, by simp, by simp [j.isLt]⟩
      left_inv := fun ⟨⟨_, _⟩, _, hj1, _⟩ ↦
        Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp at hj1 ⊢; omega)))
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Sigma.ext rfl (heq_of_eq (Fin.ext (by simp))) }
  rw [Fintype.card_congr e, Fintype.card_sigma]; simp only [Fintype.card_fin]
  rw [Finset.sum_coe_sort P.toFinset (fun v ↦ P.count v), Multiset.toFinset_sum_count_eq, hP]

private abbrev PruferMultiset (n : ℕ) (k : ℕ → ℕ) (m : ℕ) : Type :=
  {P : Multiset (EvenVertex n k) // P.card = m ∧ 1 ≤ P.count none}

private def pruferMultisetEquiv {n m : ℕ} {k : ℕ → ℕ} :
    PruferMultiset n k m ≃
      Σ (ℓ : Finset.Icc 1 m), Sym {v : EvenVertex n k // v ≠ none} (m - ℓ.1) where
  toFun P :=
    have hc : (P.1.filterMap toNonZeroEven).card = m - P.1.count none := by
      have := card_filterMap_toNonZeroEven_add P.1; rw [P.2.1] at this; omega
    ⟨⟨P.1.count none,
      Finset.mem_Icc.mpr ⟨P.2.2, (Multiset.count_le_card none P.1).trans P.2.1.le⟩⟩,
      ⟨P.1.filterMap toNonZeroEven, hc⟩⟩
  invFun x := ⟨reconstructP (m := m) x.1.1 x.2, by
    have := (Finset.mem_Icc.mp x.1.2).2
    rw [reconstructP, Multiset.card_add, Multiset.card_replicate, Multiset.card_map,
      Sym.card_coe]; omega,
    by rw [count_none_reconstructP]; exact (Finset.mem_Icc.mp x.1.2).1⟩
  left_inv P := Subtype.ext (Multiset.ext.mpr fun v ↦ by
    by_cases hv : v = none
    · subst hv; exact count_none_reconstructP (P.1.count none) _
    · exact (count_ne_none_reconstructP _ _ ⟨v, hv⟩).trans (count_filterMap_toNonZeroEven P.1 _))
  right_inv := fun ⟨⟨ℓ, _⟩, s⟩ ↦ by
    have hcnt : (reconstructP (m := m) ℓ s).count none = ℓ := count_none_reconstructP ℓ s
    have hsym : ∀ {a b : ℕ} (_ : a = b) (x : Sym {v : EvenVertex n k // v ≠ none} a)
        (y : Sym {v : EvenVertex n k // v ≠ none} b),
        (x : Multiset {v : EvenVertex n k // v ≠ none}) =
          (y : Multiset {v : EvenVertex n k // v ≠ none}) → x ≍ y := by
      rintro a _ rfl x y h; exact heq_of_eq (Sym.ext h)
    exact Sigma.ext (Subtype.ext hcnt) (hsym (congrArg (m - ·) hcnt) _ _ (Multiset.ext.mpr fun v ↦
      by simp only [Sym.coe_mk, count_filterMap_toNonZeroEven, count_ne_none_reconstructP]))

private def pruferPairSigmaEquiv {n m : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n) :
    PruferPair n k m ≃
      Σ P : PruferMultiset n k m,
        (Fin (n - 1) → PruferSlot m P.1) × Fin (P.1.count none) where
  toFun p :=
    have hlast := p.ha_last hn
    have hnone : 1 ≤ p.P.count none := by
      rw [Nat.succ_le_iff, Multiset.count_pos, ← hlast]; exact p.ha_mem _
    ⟨⟨p.P, p.hP, hnone⟩, (fun i ↦ ⟨(p.a ⟨i.val, by omega⟩, ⟨p.b ⟨i.val, by omega⟩, by
        have := (p.hb_le ⟨i.val, by omega⟩).trans ((Multiset.count_le_card _ p.P).trans p.hP.le)
        omega⟩), p.ha_mem _, p.hb_pos _, p.hb_le _⟩),
      ⟨p.b ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - 1, by
        have := p.hb_pos ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        have := p.hb_le ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩; rw [hlast] at this; dsimp; omega⟩⟩
  invFun x :=
    { P := x.1.1, hP := x.1.2.1
      a := fun i ↦ if hi : i.val < n - 1 then (x.2.1 ⟨i.val, hi⟩).1.1 else none
      b := fun i ↦ if hi : i.val < n - 1 then (x.2.1 ⟨i.val, hi⟩).1.2.val else x.2.2.val + 1
      ha_mem := fun i ↦ by
        split_ifs with hi <;> [exact (x.2.1 ⟨i.val, hi⟩).2.1;
          exact Multiset.count_pos.mp x.1.2.2]
      hb_pos := fun i ↦ by split_ifs with hi <;> [exact (x.2.1 ⟨i.val, hi⟩).2.2.1; omega]
      hb_le := fun i ↦ by
        split_ifs with hi <;> [exact (x.2.1 ⟨i.val, hi⟩).2.2.2; exact x.2.2.isLt]
      ha_last := fun _ ↦ by rw [dite_eq_right_iff.mpr fun h ↦ by simp at h] }
  left_inv p := by
    refine PruferPair.ext rfl (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · dsimp only; split_ifs with hi <;> [rfl;
        exact ((congrArg p.a (Fin.ext (by dsimp; omega))).trans (p.ha_last hn)).symm]
    · dsimp only; split_ifs with hi <;> [rfl; (
        have := p.hb_pos ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        rw [show i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from Fin.ext (by dsimp; omega)]; omega)]
  right_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦ Sigma.ext rfl (heq_of_eq (Prod.ext
    (funext fun i ↦ Subtype.ext (Prod.ext (by simp [i.isLt]) (Fin.ext (by simp [i.isLt]))))
    (Fin.ext (by dsimp only; rw [dite_eq_right_iff.mpr fun h ↦ by simp at h]; simp))))

private def pruferZeroDiffEquiv {n m : ℕ} {k : ℕ → ℕ} (_hn : 1 ≤ n) (hm : 1 ≤ m)
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) (hd0 : ∑ i ∈ Finset.Icc 1 n, k i - n = 0) :
    PruferPair n k m ≃ (Fin n → Fin m) :=
  let hsub : Subsingleton (EvenVertex n k) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [card_evenVertex_of_pos hk, hd0])
  { toFun := fun p i ↦ ⟨p.b i - 1, by
      have := p.hb_pos i
      have := (p.hb_le i).trans ((Multiset.count_le_card _ p.P).trans p.hP.le); omega⟩
    invFun := fun f ↦
      { P := Multiset.replicate m none, hP := Multiset.card_replicate m none
        a := fun _ ↦ none, b := fun i ↦ (f i).val + 1
        ha_mem := fun _ ↦ Multiset.mem_replicate.mpr ⟨by omega, rfl⟩, hb_pos := fun _ ↦ by omega
        hb_le := fun i ↦ by rw [Multiset.count_replicate, ite_eq_left_iff.mpr (by simp)]; omega
        ha_last := fun _ ↦ rfl }
    left_inv := fun p ↦ PruferPair.ext
      (Multiset.eq_replicate.mpr ⟨p.hP, fun v _ ↦ hsub.elim v none⟩).symm
      (funext fun i ↦ (hsub.elim (p.a i) none).symm)
      (funext fun i ↦ by have := p.hb_pos i; dsimp only; omega)
    right_inv := fun _ ↦ funext fun _ ↦ Fin.ext (by simp) }

/-- Cardinality identity for Prüfer pairs (`Lemma \ref{lemP}`):
`Fintype.card (PruferPair n k m) * (K - n + 1) = m ^ n * (K - n + m).choose m`. -/
theorem card_pruferPair_mul {n m : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) :
    Fintype.card (PruferPair n k m) * (∑ i ∈ Finset.Icc 1 n, k i - n + 1) =
      m ^ n * (∑ i ∈ Finset.Icc 1 n, k i - n + m).choose m := by
  set K := ∑ i ∈ Finset.Icc 1 n, k i; set d := K - n
  have hnleK : n ≤ K := by
    simpa [Nat.card_Icc] using Finset.sum_le_sum (s := Finset.Icc 1 n) (f := fun _ ↦ 1) hk
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (PruferPair n k 0) := ⟨fun p ↦ by
      have hm0 := p.ha_mem ⟨0, hn⟩; rw [Multiset.card_eq_zero.mp p.hP] at hm0
      exact Multiset.notMem_zero _ hm0⟩
    rw [Fintype.card_eq_zero, zero_mul, zero_pow (by omega), zero_mul]
  · rcases Nat.eq_zero_or_pos d with hd0 | hd
    · rw [hd0, Fintype.card_congr (pruferZeroDiffEquiv hn hm hk hd0), Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]; simp [Nat.choose_self]
    · have hE' : Fintype.card {v : EvenVertex n k // v ≠ none} = d := by
        have h := Fintype.card_subtype_compl (fun v : EvenVertex n k ↦ v = none)
        have hc : Fintype.card {v : EvenVertex n k // v = none} = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨none, rfl⟩, fun ⟨_, hv⟩ ↦ Subtype.ext hv⟩
        rw [hc, card_evenVertex_of_pos hk] at h; simpa [d, K] using h
      let e := ((pruferPairSigmaEquiv (n := n) (k := k) (m := m) hn).trans
        (pruferMultisetEquiv (n := n) (k := k) (m := m)).sigmaCongrLeft').trans
        (Equiv.sigmaCongrRight fun x ↦
          let P := (pruferMultisetEquiv (n := n) (k := k) (m := m)).symm x
          Equiv.prodCongr (Equiv.piCongrRight fun _ ↦
            Fintype.equivFinOfCardEq (card_pruferSlot P.2.1))
            (Fin.castOrderIso
              (show P.1.count none = x.1.1 from count_none_reconstructP x.1.1 x.2)).toEquiv)
      classical
      have hcard_ms : Fintype.card (PruferPair n k m) =
          ∑ x : Σ ℓ : Finset.Icc 1 m, Sym {v : EvenVertex n k // v ≠ none} (m - ℓ.1),
            m ^ (n - 1) * x.1.1 := by
        rw [Fintype.card_congr e, Fintype.card_sigma]
        exact Finset.sum_congr rfl fun x _ ↦ by simp [Fintype.card_prod]
      rw [Fintype.sum_sigma] at hcard_ms
      have hcard_sum : Fintype.card (PruferPair n k m) =
          m ^ (n - 1) * ∑ ℓ ∈ Finset.Icc 1 m, ℓ * (d + m - ℓ - 1).choose (d - 1) := by
        rw [hcard_ms, Finset.mul_sum, ← Finset.sum_coe_sort (Finset.Icc 1 m)
          (fun ℓ ↦ m ^ (n - 1) * (ℓ * (d + m - ℓ - 1).choose (d - 1)))]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hℓ_le : ℓ.1 ≤ m := (Finset.mem_Icc.mp ℓ.2).2
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        rw [Sym.card_sym_eq_choose, hE', show d + (m - ℓ.1) - 1 = d + m - ℓ.1 - 1 by omega,
          ← Nat.choose_symm (by omega : m - ℓ.1 ≤ d + m - ℓ.1 - 1),
          show d + m - ℓ.1 - 1 - (m - ℓ.1) = d - 1 by omega]; ring
      rw [hcard_sum, sum_Icc_mul_choose_pred_eq hd hm, mul_assoc,
        Nat.choose_succ_right_eq (d + m) d,
        show d + m - d = m by omega, Nat.choose_symm_add (a := d) (b := m)]
      have hpow : m ^ (n - 1) * m = m ^ n := by
        cases n with | zero => omega | succ _ => simp [pow_succ]
      calc m ^ (n - 1) * ((d + m).choose m * m)
          = (m ^ (n - 1) * m) * (d + m).choose m := by ring
        _ = m ^ n * (d + m).choose m := by rw [hpow]

/-- Field division form of `card_pruferPair_mul` (`Lemma \ref{lemP}`). -/
theorem card_pruferPair_eq_div {F : Type*} [Field F] [CharZero F] {n m : ℕ} {k : ℕ → ℕ}
    (hn : 1 ≤ n) (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) :
    (Fintype.card (PruferPair n k m) : F) =
      (m : F) ^ n / ((∑ i ∈ Finset.Icc 1 n, k i - n + 1 : ℕ) : F) *
        ((∑ i ∈ Finset.Icc 1 n, k i - n + m).choose m : F) := by
  have hmul := congrArg (Nat.cast (R := F)) (card_pruferPair_mul (m := m) hn hk)
  push_cast at hmul
  have hne : ((∑ i ∈ Finset.Icc 1 n, k i - n + 1 : ℕ) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [div_mul_eq_mul_div, eq_div_iff hne,
    show ((∑ i ∈ Finset.Icc 1 n, k i - n + 1 : ℕ) : F) =
      ((∑ i ∈ Finset.Icc 1 n, k i - n : ℕ) : F) + 1 by push_cast; rfl, hmul]

/-! ### 2. Peeling and Unpeeling Between Tree Codes and Prüfer Pairs -/

/-- Odd-vertex parent index of an even vertex (`none` for root `0`, `some i` for `i_j`). -/
@[expose] def parentOdd {n : ℕ} {k : ℕ → ℕ} : EvenVertex n k → Option (Fin n)
  | none => none | some ⟨i, _⟩ => some i

private lemma parentOdd_eq_some_iff {n : ℕ} {k : ℕ → ℕ} {v : EvenVertex n k} {i : Fin n} :
    parentOdd v = some i ↔ ∃ j, v = some ⟨i, j⟩ := by
  cases v with
  | none => simp [parentOdd]
  | some x => rcases x with ⟨_, j⟩; simp only [parentOdd, Option.some.injEq]
              exact ⟨fun h ↦ h ▸ ⟨j, rfl⟩, fun ⟨_, hj⟩ ↦ by cases hj; rfl⟩

/-- Acyclicity witness asserting every odd-parent edge strictly decreases `rank`. -/
abbrev IsAcyclic {n : ℕ} (k : ℕ → ℕ) (par : Fin n → EvenVertex n k)
    (rank : Fin n → ℕ) : Prop :=
  ∀ (i j : Fin n) (hj : Fin (k (i.val + 1) - 1)), par j = some ⟨i, hj⟩ → rank j < rank i

/-- Acyclic odd-vertex parent assignment `(P, par, blk)` encoding a block tree. -/
structure ValidTreeCode (n : ℕ) (k : ℕ → ℕ) (m : ℕ) : Type where
  /-- The `m`-multiset of even-level block slots. -/
  P : Multiset (EvenVertex n k)
  /-- Cardinality constraint `P.card = m`. -/
  hP : P.card = m
  /-- Even-level parent slot of each odd vertex `i`. -/
  par : Fin n → EvenVertex n k
  /-- 1-based block index of each odd vertex `i` inside its parent slot. -/
  blk : Fin n → ℕ
  /-- Every parent slot `par i` belongs to `P`. -/
  hpar_mem : ∀ i, par i ∈ P
  /-- Every block index `blk i` is positive. -/
  hblk_pos : ∀ i, 1 ≤ blk i
  /-- Every block index `blk i` is at most the multiplicity of `par i` in `P`. -/
  hblk_le : ∀ i, blk i ≤ P.count (par i)
  /-- Existence of a strictly decreasing topological ranking under `par`. -/
  hacyc : ∃ rank : Fin n → ℕ, IsAcyclic k par rank

@[ext] theorem ValidTreeCode.ext {n m : ℕ} {k : ℕ → ℕ} {c₁ c₂ : ValidTreeCode n k m}
    (hP : c₁.P = c₂.P) (hpar : c₁.par = c₂.par) (hblk : c₁.blk = c₂.blk) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only at hP hpar hblk; subst hP hpar hblk; rfl

/-- Unpeeled odd vertices satisfying the step predicate `cond` at step `s`. -/
@[expose] def greedyAvail {n : ℕ} (cond : Finset (Fin n) → ℕ → Fin n → Prop)
    [∀ p s, DecidablePred (cond p s)] (peeled : Finset (Fin n)) (s : ℕ) : Finset (Fin n) :=
  (Finset.univ \ peeled).filter (cond peeled s)

/-- Step-indexed greedy sequence selecting the maximum available vertex at each step `s`. -/
def greedySeqAux {n : ℕ} (hn : 1 ≤ n)
    (cond : Finset (Fin n) → ℕ → Fin n → Prop) [∀ p s, DecidablePred (cond p s)]
    (s : ℕ) : Fin n :=
  let peeled : Finset (Fin n) := (Finset.range s).attach.image fun ⟨r, hr⟩ ↦
    have : r < s := Finset.mem_range.mp hr; greedySeqAux hn cond r
  let avail := greedyAvail cond peeled s
  if h : avail.Nonempty then avail.max' h else ⟨0, hn⟩
termination_by s

theorem greedySeqAux_eq {n : ℕ} (hn : 1 ≤ n)
    (cond : Finset (Fin n) → ℕ → Fin n → Prop) [∀ p s, DecidablePred (cond p s)] (s : ℕ) :
    greedySeqAux hn cond s =
      let avail := greedyAvail cond ((Finset.range s).image (greedySeqAux hn cond)) s
      if h : avail.Nonempty then avail.max' h else ⟨0, hn⟩ := by
  rw [greedySeqAux, show ((Finset.range s).attach.image fun ⟨r, _⟩ ↦ greedySeqAux hn cond r) =
    (Finset.range s).image (greedySeqAux hn cond) by ext; simp]

private lemma greedySeqAux_mem {n : ℕ} (hn : 1 ≤ n)
    {cond : Finset (Fin n) → ℕ → Fin n → Prop} [∀ p s, DecidablePred (cond p s)]
    (hne : ∀ p : Finset (Fin n), ∀ s < n, p.card ≤ s → (greedyAvail cond p s).Nonempty)
    {s : ℕ} (hs : s < n) : greedySeqAux hn cond s ∈
      greedyAvail cond ((Finset.range s).image (greedySeqAux hn cond)) s := by
  have h := hne ((Finset.range s).image (greedySeqAux hn cond)) s hs
    (Finset.card_image_le.trans (Finset.card_range s).le)
  rw [greedySeqAux_eq]; dsimp only; split_ifs; exact Finset.max'_mem _ h

private lemma greedySeq_bijective {n : ℕ} (hn : 1 ≤ n)
    {cond : Finset (Fin n) → ℕ → Fin n → Prop} [∀ p s, DecidablePred (cond p s)]
    (hne : ∀ p : Finset (Fin n), ∀ s < n, p.card ≤ s → (greedyAvail cond p s).Nonempty) :
    Function.Bijective (fun s : Fin n ↦ greedySeqAux hn cond s.val) := by
  have hlt : ∀ {a b : Fin n}, a.val < b.val →
      greedySeqAux hn cond a.val = greedySeqAux hn cond b.val → False := fun {a b} hab heq ↦ by
    have hm := greedySeqAux_mem hn hne b.isLt
    rw [greedyAvail, Finset.mem_filter, Finset.mem_sdiff] at hm
    exact hm.1.2 (Finset.mem_image.mpr ⟨a.val, Finset.mem_range.mpr hab, heq⟩)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r s hrs ↦ ?_, rfl⟩
  rcases lt_trichotomy r.val s.val with h | h | h
  · exact absurd hrs (hlt h)
  · exact Fin.ext h
  · exact absurd hrs.symm (hlt h)

private lemma greedySeqAux_congr {n : ℕ} (hn : 1 ≤ n)
    {cond₁ cond₂ : Finset (Fin n) → ℕ → Fin n → Prop}
    [∀ p s, DecidablePred (cond₁ p s)] [∀ p s, DecidablePred (cond₂ p s)]
    (hiff : ∀ s < n, ∀ p : Finset (Fin n),
      p = (Finset.range s).image (greedySeqAux hn cond₁) → ∀ i ∉ p, cond₁ p s i ↔ cond₂ p s i) :
    ∀ s < n, greedySeqAux hn cond₁ s = greedySeqAux hn cond₂ s := by
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs
    have hpeel : (Finset.range s).image (greedySeqAux hn cond₁) =
        (Finset.range s).image (greedySeqAux hn cond₂) := by
      ext; simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨r, hr, he⟩ ↦ ⟨r, hr, (ih r hr (hr.trans hs)).symm.trans he⟩,
        fun ⟨r, hr, he⟩ ↦ ⟨r, hr, (ih r hr (hr.trans hs)).trans he⟩⟩
    have hav : greedyAvail cond₁ ((Finset.range s).image (greedySeqAux hn cond₁)) s =
        greedyAvail cond₂ ((Finset.range s).image (greedySeqAux hn cond₂)) s := by
      rw [← hpeel, greedyAvail, greedyAvail]
      exact Finset.filter_congr fun i hi ↦ hiff s hs _ rfl i (Finset.mem_sdiff.mp hi).2
    rw [greedySeqAux_eq, greedySeqAux_eq, hav]

/-- Peeling availability condition: `i` has no unpeeled odd-vertex children under `par`. -/
@[expose] def peelCond {n : ℕ} {k : ℕ → ℕ} (par : Fin n → EvenVertex n k)
    (peeled : Finset (Fin n)) (_ : ℕ) (i : Fin n) : Prop :=
  ∀ j : Fin n, j ∉ peeled → parentOdd (par j) ≠ some i

instance instDecidablePeelCond {n : ℕ} {k : ℕ → ℕ} (par : Fin n → EvenVertex n k)
    (p : Finset (Fin n)) (s : ℕ) : DecidablePred (peelCond par p s) :=
  fun _ ↦ Fintype.decidableForallFintype

private def unpeelCond {n : ℕ} {k : ℕ → ℕ} (a : Fin n → EvenVertex n k)
    (_ : Finset (Fin n)) (s : ℕ) (i : Fin n) : Prop :=
  ∀ r : Fin n, s ≤ r.val → parentOdd (a r) ≠ some i

private instance {n : ℕ} {k : ℕ → ℕ} (a : Fin n → EvenVertex n k)
    (p : Finset (Fin n)) (s : ℕ) : DecidablePred (unpeelCond a p s) :=
  fun _ ↦ Fintype.decidableForallFintype

/-- Greedy peeling permutation of `Fin n` induced by `par`. -/
def peelSeq {n : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n) (par : Fin n → EvenVertex n k)
    (s : Fin n) : Fin n := greedySeqAux hn (peelCond par) s.val

private def unpeelSeq {n : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n) (a : Fin n → EvenVertex n k)
    (s : Fin n) : Fin n := greedySeqAux hn (unpeelCond a) s.val

private lemma peelAvail_nonempty {n : ℕ} {k : ℕ → ℕ} {par : Fin n → EvenVertex n k}
    {rank : Fin n → ℕ} (hrank : IsAcyclic k par rank) {peeled : Finset (Fin n)} {s : ℕ}
    (hs : s < n) (hcard : peeled.card ≤ s) : (greedyAvail (peelCond par) peeled s).Nonempty := by
  have hrem : (Finset.univ \ peeled).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    have h1 := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
    simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ \ peeled) rank hrem
  refine ⟨i, Finset.mem_filter.mpr ⟨hi, fun j hj hpar ↦ ?_⟩⟩
  obtain ⟨hj', heq⟩ := parentOdd_eq_some_iff.mp hpar
  have := hrank i j hj' heq
  have := hmin j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩); omega

private lemma peelSeq_bijective {n : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    {par : Fin n → EvenVertex n k} {rank : Fin n → ℕ} (hrank : IsAcyclic k par rank) :
    Function.Bijective (peelSeq hn par) :=
  greedySeq_bijective hn (fun _ _ hs hcard ↦ peelAvail_nonempty hrank hs hcard)

private lemma peelSeq_last_par_eq_none {n : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    {par : Fin n → EvenVertex n k} {rank : Fin n → ℕ} (hrank : IsAcyclic k par rank) :
    par (peelSeq hn par ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) = none := by
  set iLast := peelSeq hn par ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  cases h : par iLast with
  | none => rfl
  | some x =>
    rcases x with ⟨i₀, hj⟩; exfalso
    have hbij := peelSeq_bijective hn hrank; obtain ⟨r, hr⟩ := hbij.2 i₀
    by_cases hlt : r.val < n - 1
    · have hmem := greedySeqAux_mem hn (fun _ _ hs hc ↦ peelAvail_nonempty hrank hs hc) r.isLt
      rw [greedyAvail, Finset.mem_filter] at hmem
      have hnot : iLast ∉ (Finset.range r.val).image (greedySeqAux hn (peelCond par)) := by
        intro him; obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp him
        have h1 : r' = n - 1 := congrArg Fin.val
          (hbij.1 (show peelSeq hn par ⟨r', (Finset.mem_range.mp hr').trans r.isLt⟩ =
            iLast from heq))
        have := Finset.mem_range.mp hr'; omega
      have hforbid := hmem.2 iLast hnot
      change parentOdd (par iLast) ≠ some (peelSeq hn par r) at hforbid
      rw [hr, h, parentOdd] at hforbid; exact hforbid rfl
    · have hr_eq : r = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      have hpar' : parentOdd (par iLast) = some iLast := by rw [h, parentOdd, ← hr, hr_eq]
      obtain ⟨hj', h'⟩ := parentOdd_eq_some_iff.mp hpar'
      exact lt_irrefl (rank iLast) (hrank iLast iLast hj' h')

private lemma unpeelAvail_nonempty {n : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    {a : Fin n → EvenVertex n k} (hlast : a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = none)
    {peeled : Finset (Fin n)} {s : ℕ} (hs : s < n) (hcard : peeled.card ≤ s) :
    (greedyAvail (unpeelCond a) peeled s).Nonempty := by
  set rem := Finset.univ \ peeled
  have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) peeled
  simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
  have hrem : n - s ≤ rem.card := by change n - s ≤ (Finset.univ \ peeled).card; omega
  set badIdx := Finset.univ.filter fun r : Fin n ↦ s ≤ r.val ∧ r.val < n - 1
  have hbadIdx : badIdx.card ≤ n - 1 - s := by
    have hinj : ∀ x ∈ (badIdx : Set (Fin n)), ∀ y ∈ (badIdx : Set (Fin n)),
        x.val = y.val → x = y := fun _ _ _ _ h ↦ Fin.ext h
    have hsub : badIdx.image Fin.val ⊆ Finset.Ico s (n - 1) := fun _ hx ↦ by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Ico])
  set badNodes := badIdx.image fun r ↦ (parentOdd (a r)).getD ⟨0, hn⟩
  have hbad_le : badNodes.card ≤ badIdx.card := Finset.card_image_le
  have hne : (rem \ badNodes).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h); omega
  obtain ⟨i, hi⟩ := hne; rw [Finset.mem_sdiff] at hi
  refine ⟨i, Finset.mem_filter.mpr ⟨hi.1, fun r hr hpar ↦ ?_⟩⟩
  have hneLast : r ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := fun heq ↦ by
    rw [heq, hlast, parentOdd] at hpar; simp at hpar
  have hrlt : r.val < n - 1 := by have := Fin.val_ne_of_ne hneLast; dsimp at this; omega
  exact hi.2 (Finset.mem_image.mpr
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr, hrlt⟩, by rw [hpar]; rfl⟩)

private lemma unpeelSeq_bijective {n : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    {a : Fin n → EvenVertex n k} (hlast : a ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = none) :
    Function.Bijective (unpeelSeq hn a) :=
  greedySeq_bijective hn (fun _ _ hs hcard ↦ unpeelAvail_nonempty hn hlast hs hcard)

/-- Forward peeling map sending an acyclic tree code to a Prüfer pair. -/
def codeToPrufer {n m : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n) (c : ValidTreeCode n k m) :
    PruferPair n k m where
  P := c.P
  hP := c.hP
  a := fun s ↦ c.par (peelSeq hn c.par s)
  b := fun s ↦ c.blk (peelSeq hn c.par s)
  ha_mem := fun _ ↦ c.hpar_mem _
  hb_pos := fun _ ↦ c.hblk_pos _
  hb_le := fun _ ↦ c.hblk_le _
  ha_last := fun _ ↦ peelSeq_last_par_eq_none hn c.hacyc.choose_spec

/-- Inverse unpeeling map reconstructing an acyclic tree code from a Prüfer pair. -/
noncomputable def pruferToCode {n m : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    (p : PruferPair n k m) : ValidTreeCode n k m :=
  let e := Equiv.ofBijective (unpeelSeq hn p.a) (unpeelSeq_bijective hn (p.ha_last hn))
  { P := p.P, hP := p.hP, par := fun i ↦ p.a (e.symm i), blk := fun i ↦ p.b (e.symm i)
    hpar_mem := fun _ ↦ p.ha_mem _, hblk_pos := fun _ ↦ p.hb_pos _, hblk_le := fun _ ↦ p.hb_le _
    hacyc := ⟨fun i ↦ (e.symm i).val, fun i j _ hpar ↦ by
      set s := e.symm i
      have hmem := greedySeqAux_mem hn (fun _ _ hs hc ↦
        unpeelAvail_nonempty hn (p.ha_last hn) hs hc) s.isLt
      rw [greedyAvail, Finset.mem_filter] at hmem; by_contra hge; dsimp only at hge
      apply hmem.2 (e.symm j) (by omega)
      dsimp only at hpar; change parentOdd (p.a (e.symm j)) = some (unpeelSeq hn p.a s)
      rw [show unpeelSeq hn p.a s = i from e.apply_symm_apply i, hpar, parentOdd]⟩ }

theorem pruferToCode_codeToPrufer {n m : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    (c : ValidTreeCode n k m) : pruferToCode hn (codeToPrufer hn c) = c := by
  set p := codeToPrufer hn c; have hbij := peelSeq_bijective hn c.hacyc.choose_spec
  have hseq : ∀ s < n, greedySeqAux hn (peelCond c.par) s =
      greedySeqAux hn (unpeelCond p.a) s := by
    refine greedySeqAux_congr hn fun s hs peeled hpeel _ _ ↦ ⟨fun h r hr ↦ ?_, fun h j hj ↦ ?_⟩
    · exact h (peelSeq hn c.par r) fun him ↦ by
        rw [hpeel] at him; obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp him
        have h1 : r' = r.val := congrArg Fin.val (hbij.1
          (show peelSeq hn c.par ⟨r', (Finset.mem_range.mp hr').trans hs⟩ =
            peelSeq hn c.par r from heq))
        have := Finset.mem_range.mp hr'; omega
    · obtain ⟨r, rfl⟩ := hbij.2 j; refine h r ?_; by_contra hrlt
      exact hj (hpeel ▸ Finset.mem_image.mpr ⟨r.val, Finset.mem_range.mpr (by omega), rfl⟩)
  have he : Equiv.ofBijective (unpeelSeq hn p.a) (unpeelSeq_bijective hn (p.ha_last hn)) =
      Equiv.ofBijective (peelSeq hn c.par) hbij := Equiv.ext fun s ↦ (hseq s.val s.isLt).symm
  refine ValidTreeCode.ext rfl (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change p.a ((Equiv.ofBijective (unpeelSeq hn p.a) _).symm i) = c.par i; rw [he]
    exact congrArg c.par ((Equiv.ofBijective (peelSeq hn c.par) hbij).apply_symm_apply i)
  · change p.b ((Equiv.ofBijective (unpeelSeq hn p.a) _).symm i) = c.blk i; rw [he]
    exact congrArg c.blk ((Equiv.ofBijective (peelSeq hn c.par) hbij).apply_symm_apply i)

theorem codeToPrufer_pruferToCode {n m : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    (p : PruferPair n k m) : codeToPrufer hn (pruferToCode hn p) = p := by
  set c := pruferToCode hn p
  let e := Equiv.ofBijective (unpeelSeq hn p.a) (unpeelSeq_bijective hn (p.ha_last hn))
  have hseq : ∀ s < n, greedySeqAux hn (unpeelCond p.a) s =
      greedySeqAux hn (peelCond c.par) s := by
    refine greedySeqAux_congr hn fun s hs peeled hpeel _ _ ↦ ⟨fun h j hj ↦ ?_, fun h r hr ↦ ?_⟩
    · refine h (e.symm j) ?_; by_contra hrlt
      exact hj (hpeel ▸ Finset.mem_image.mpr
        ⟨(e.symm j).val, Finset.mem_range.mpr (by omega), e.apply_symm_apply j⟩)
    · have hj : e r ∉ peeled := fun him ↦ by
        rw [hpeel] at him; obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp him
        have h2 : r' = r.val := congrArg Fin.val (e.injective
          (show e ⟨r', (Finset.mem_range.mp hr').trans hs⟩ = e r from heq))
        have := Finset.mem_range.mp hr'; omega
      have h' := h (e r) hj; change parentOdd (p.a (e.symm (e r))) ≠ _ at h'
      rwa [e.symm_apply_apply] at h'
  refine PruferPair.ext rfl (funext fun s ↦ ?_) (funext fun s ↦ ?_)
  · change c.par (peelSeq hn c.par s) = p.a s
    rw [show peelSeq hn c.par s = e s from (hseq s.val s.isLt).symm]
    exact congrArg p.a (e.symm_apply_apply s)
  · change c.blk (peelSeq hn c.par s) = p.b s
    rw [show peelSeq hn c.par s = e s from (hseq s.val s.isLt).symm]
    exact congrArg p.b (e.symm_apply_apply s)


theorem peelSeq_def {n : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n) (par : Fin n → EvenVertex n k)
    (s : Fin n) : peelSeq hn par s = greedySeqAux hn (peelCond par) s.val := by rfl

@[simp] theorem codeToPrufer_P {n m : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n) (c : ValidTreeCode n k m) :
    (codeToPrufer hn c).P = c.P := by rfl

@[simp] theorem codeToPrufer_a {n m : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n) (c : ValidTreeCode n k m)
    (s : Fin n) : (codeToPrufer hn c).a s = c.par (peelSeq hn c.par s) := by rfl

@[simp] theorem codeToPrufer_b {n m : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n) (c : ValidTreeCode n k m)
    (s : Fin n) : (codeToPrufer hn c).b s = c.blk (peelSeq hn c.par s) := by rfl

end
end Papers.arxiv_2106_04347
