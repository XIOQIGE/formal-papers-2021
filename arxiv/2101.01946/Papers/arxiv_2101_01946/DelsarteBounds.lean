module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, "Tight quasi-symmetric
   designs", arXiv:2101.01946v1, https://arxiv.org/abs/2101.01946v1. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01946.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Delsarte's Block Cardinality Bounds and Tightness Characterization (Theorem 1)

This module proves Delsarte's classical theorem (Theorem 1 of Peter J. Cameron,
*Tight quasi-symmetric designs*, `arXiv:2101.01946v1`, citing Delsarte's thesis Theorem 5.21)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `delsarte_lower_bound`: every `t`-`(v, k, l)`-design `B` with `t ≤ v` and `k + t / 2 ≤ v`
  satisfies `v.choose (t / 2) ≤ #B`, via Gottlieb's full-row-rank theorem for the
  `(t / 2)`-subset vs. `k`-subset inclusion matrix and inclusion-exclusion.
- `delsarte_upper_bound`: every uniform family `B` of `k`-subsets on `v` points of degree
  `s = designDegree B` satisfies `#B ≤ v.choose s`, via the annihilator polynomial in the
  binomial basis and double counting.
- `delsarte_tight_lower_imp_upper`: equality in the lower bound forces `designDegree B = t / 2`
  and equality in the upper bound, using `Equiv.Perm V`-invariance of the Gram matrix inverse.
- `delsarte_tight_upper_const` & `delsarte_tight_upper_imp_isTDesign`: equality in the upper
  bound forces every `(2 * designDegree B)`-subset to lie in a constant number of blocks, and when
  `2 * designDegree B ≤ k` implies `B` is a `(2 * designDegree B)`-design.
- `theorem_one`: combines all parts into Delsarte's Theorem 1 for a family of strength `t`.
-/

public section

namespace Papers.arxiv_2101_01946

open Finset
open scoped Matrix

section CombinatorialAndPolynomialHelpers

private lemma choose_lt_succ_of_lt_half {n r : ℕ} (h : r < n / 2) :
    n.choose r < n.choose (r + 1) := by
  have hrn : r ≤ n := h.le.trans (Nat.div_le_self n 2)
  have hpos : 0 < n.choose r := Nat.choose_pos hrn
  have hlt : r + 1 < n - r := by omega
  have heq := Nat.choose_succ_right_eq n r
  have hmul : n.choose r * (r + 1) < n.choose (r + 1) * (r + 1) := by
    rw [heq]
    exact Nat.mul_lt_mul_of_pos_left hlt hpos
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma choose_lt_choose_right_of_le_half {n a b : ℕ} (hab : a < b) (hb : b ≤ n / 2) :
    n.choose a < n.choose b := by
  induction b with
  | zero => omega
  | succ k ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
      · exact choose_lt_succ_of_lt_half (by omega)
      · exact (ih hlt (by omega)).trans (choose_lt_succ_of_lt_half (by omega))

private lemma choose_le_choose_right_of_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (choose_lt_choose_right_of_le_half hlt hb).le

private lemma card_le_of_mulVec_ker_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (hker : ∀ v : n → ℝ, A *ᵥ v = 0 → v = 0) :
    Fintype.card n ≤ Fintype.card m := by
  have hinj : Function.Injective A.mulVecLin := by
    intro v₁ v₂ h
    have hsub : A *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, ← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply, h, sub_self]
    exact sub_eq_zero.mp (hker (v₁ - v₂) hsub)
  exact card_le_of_injective ℝ A.mulVecLin hinj

private noncomputable def binomPoly (j : ℕ) : Polynomial ℝ :=
  Polynomial.C ((Nat.factorial j : ℝ)⁻¹) * descPochhammer ℝ j

private lemma binomPoly_zero : binomPoly 0 = 1 := by
  simp [binomPoly]

private lemma binomPoly_eval_nat (j n : ℕ) :
    (binomPoly j).eval (n : ℝ) = (n.choose j : ℝ) := by
  rw [binomPoly, Polynomial.eval_mul, Polynomial.eval_C,
    Nat.cast_choose_eq_descPochhammer_div, div_eq_inv_mul]

private lemma binomPoly_natDegree (j : ℕ) : (binomPoly j).natDegree = j := by
  have hne : ((Nat.factorial j : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  rw [binomPoly, Polynomial.natDegree_C_mul hne, descPochhammer_natDegree]

private lemma binomPoly_coeff_self (j : ℕ) :
    (binomPoly j).coeff j = (Nat.factorial j : ℝ)⁻¹ := by
  rw [binomPoly, Polynomial.coeff_C_mul]
  have hc : (descPochhammer ℝ j).coeff j = 1 := by
    have hm := (monic_descPochhammer ℝ j).leadingCoeff
    rwa [Polynomial.leadingCoeff, descPochhammer_natDegree] at hm
  rw [hc, mul_one]

private lemma binomPoly_expansion : ∀ (d : ℕ) (P : Polynomial ℝ),
    P.natDegree ≤ d →
      ∃ α : Fin (d + 1) → ℝ, P = ∑ j : Fin (d + 1), Polynomial.C (α j) * binomPoly j.1
  | 0, P, hdeg => by
      refine ⟨fun _ ↦ P.coeff 0, ?_⟩
      rw [Fin.sum_univ_one, Fin.val_zero, binomPoly_zero, mul_one]
      exact Polynomial.eq_C_of_natDegree_le_zero hdeg
  | d + 1, P, hdeg => by
      let c : ℝ := (Nat.factorial (d + 1) : ℝ) * P.coeff (d + 1)
      let Q : Polynomial ℝ := P - Polynomial.C c * binomPoly (d + 1)
      have hQdeg : Q.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hmeq | hmgt
        · subst hmeq
          have hfac : (Nat.factorial (d + 1) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
          rw [binomPoly_coeff_self]
          dsimp [c]
          field_simp [hfac]
          ring
        · have hPm : P.coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hmgt)
          have hBm : (binomPoly (d + 1)).coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt
              (by rw [binomPoly_natDegree]; exact hmgt)
          rw [hPm, hBm, mul_zero, sub_zero]
      obtain ⟨α₀, hQeq⟩ := binomPoly_expansion d Q hQdeg
      refine ⟨Fin.snoc α₀ c, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
      rw [← hQeq]
      dsimp [Q]
      ring

private lemma eval_nat_binom_expansion {d : ℕ} {P : Polynomial ℝ} (hdeg : P.natDegree ≤ d) :
    ∃ α : Fin (d + 1) → ℝ,
      ∀ n : ℕ, P.eval (n : ℝ) = ∑ j : Fin (d + 1), α j * (n.choose j.1 : ℝ) := by
  obtain ⟨α, hP⟩ := binomPoly_expansion d P hdeg
  refine ⟨α, fun n ↦ ?_⟩
  conv_lhs => rw [hP]
  simp [Polynomial.eval_finsetSum, binomPoly_eval_nat]

private lemma natDegree_binom_lincomb_le {d : ℕ} (β : Fin (d + 1) → ℝ) :
    (∑ j : Fin (d + 1), Polynomial.C (β j) * binomPoly j.1).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  calc
    (Polynomial.C (β j) * binomPoly j.1).natDegree
        ≤ (Polynomial.C (β j)).natDegree + (binomPoly j.1).natDegree :=
          Polynomial.natDegree_mul_le
    _ = j.1 := by rw [Polynomial.natDegree_C, zero_add, binomPoly_natDegree]
    _ ≤ d := Nat.lt_succ_iff.mp j.isLt

private lemma sum_powerset_neg_one_real {α : Type*} [DecidableEq α] (s : Finset α) :
    (∑ A ∈ s.powerset, (-1 : ℝ) ^ #A) = if s = ∅ then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := s))
  push_cast at h
  split_ifs at h ⊢ <;> simpa using h

end CombinatorialAndPolynomialHelpers

section MatrixAndPermHelpers

private def interChooseMatrix (V : Type*) [DecidableEq V] (s : ℕ) (γ : Fin (s + 1) → ℝ) :
    Matrix {Q : Finset V // #Q = s} {Q : Finset V // #Q = s} ℝ :=
  Matrix.of fun Q R ↦ ∑ j : Fin (s + 1), γ j * ((#(Q.1 ∩ R.1)).choose j.1 : ℝ)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma subsetBlockIncidence_mul_transpose_apply (e : ℕ) (B : Finset (Finset V))
    (E₁ E₂ : {E : Finset V // #E = e}) :
    (subsetBlockIncidence e B * (subsetBlockIncidence e B)ᵀ) E₁ E₂ =
      (#(B.filter (E₁.1 ∪ E₂.1 ⊆ ·)) : ℝ) := by
  rw [Matrix.mul_apply]
  have hsum : (∑ b : B, subsetBlockIncidence e B E₁ b * (subsetBlockIncidence e B)ᵀ b E₂) =
      ∑ b ∈ B, if E₁.1 ∪ E₂.1 ⊆ b then (1 : ℝ) else 0 := by
    calc
      (∑ b : B, subsetBlockIncidence e B E₁ b * (subsetBlockIncidence e B)ᵀ b E₂)
          = ∑ b : B, if E₁.1 ∪ E₂.1 ⊆ b.1 then (1 : ℝ) else 0 := by
              refine sum_congr rfl fun b _ ↦ ?_
              simp only [Matrix.transpose_apply, subsetBlockIncidence_apply, union_subset_iff]
              split_ifs <;> simp_all
      _ = ∑ b ∈ B.attach, if E₁.1 ∪ E₂.1 ⊆ b.1 then (1 : ℝ) else 0 := rfl
      _ = ∑ b ∈ B, if E₁.1 ∪ E₂.1 ⊆ b then (1 : ℝ) else 0 :=
            sum_attach B (fun b ↦ if E₁.1 ∪ E₂.1 ⊆ b then (1 : ℝ) else 0)
  rw [hsum, card_filter]
  push_cast
  rfl

private lemma sum_card_s_between {s k : ℕ} {b T : Finset V}
    (hb : #b = k) (hTs : #T ≤ s) :
    (∑ Q : {Q : Finset V // #Q = s}, if T ⊆ Q.1 ∧ Q.1 ⊆ b then (1 : ℝ) else 0) =
      if T ⊆ b then ((k - #T).choose (s - #T) : ℝ) else 0 := by
  by_cases hTb : T ⊆ b
  · have hcard_eq : (∑ Q : {Q : Finset V // #Q = s},
        if T ⊆ Q.1 ∧ Q.1 ⊆ b then (1 : ℝ) else 0) =
        (#((b.powersetCard s).filter (T ⊆ ·)) : ℝ) := by
      have h1 : (∑ Q : {Q : Finset V // #Q = s}, if T ⊆ Q.1 ∧ Q.1 ⊆ b then (1 : ℝ) else 0) =
          (#(univ.filter (fun Q : {Q : Finset V // #Q = s} ↦ T ⊆ Q.1 ∧ Q.1 ⊆ b)) : ℝ) := by
        rw [card_filter]
        push_cast
        rfl
      rw [h1]
      congr 1
      refine Finset.card_bij (fun Q _ ↦ Q.1) ?_ ?_ ?_
      · intro Q hQ
        rw [mem_filter] at hQ ⊢
        exact ⟨mem_powersetCard.mpr ⟨hQ.2.2, Q.2⟩, hQ.2.1⟩
      · intro Q₁ _ Q₂ _ h
        exact Subtype.ext h
      · intro Q₀ hQ₀
        rw [mem_filter, mem_powersetCard] at hQ₀
        exact ⟨⟨Q₀, hQ₀.1.2⟩, mem_filter.mpr ⟨mem_univ _, hQ₀.2, hQ₀.1.1⟩, rfl⟩
    rw [hcard_eq, card_filter_powersetCard_subset T b s hTb hTs, hb]
    (split_ifs; rfl)
  · have hzero : (∑ Q : {Q : Finset V // #Q = s},
        if T ⊆ Q.1 ∧ Q.1 ⊆ b then (1 : ℝ) else 0) = 0 := by
      refine sum_eq_zero fun Q _ ↦ ?_
      split_ifs with h
      · exact False.elim (hTb (h.1.trans h.2))
      · rfl
    rw [hzero]
    (split_ifs; rfl)

private lemma transpose_subsetBlockIncidence_mul_interChoose_mul {s k : ℕ}
    {B : Finset (Finset V)} (hk : ∀ β ∈ B, #β = k) (γ : Fin (s + 1) → ℝ) (b₁ b₂ : B) :
    ((subsetBlockIncidence s B)ᵀ * interChooseMatrix V s γ * subsetBlockIncidence s B) b₁ b₂ =
      ∑ j : Fin (s + 1),
        (γ j * ((k - j.1).choose (s - j.1) : ℝ) ^ 2) * ((#(b₁.1 ∩ b₂.1)).choose j.1 : ℝ) := by
  have hb₁ : #b₁.1 = k := hk b₁.1 b₁.2
  have hb₂ : #b₂.1 = k := hk b₂.1 b₂.2
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, subsetBlockIncidence_apply,
    interChooseMatrix, Matrix.of_apply]
  have hreord :
      (∑ R : {Q : Finset V // #Q = s},
          (∑ Q : {Q : Finset V // #Q = s},
            (if Q.1 ⊆ b₁.1 then (1 : ℝ) else 0) *
              ∑ j : Fin (s + 1), γ j * ((#(Q.1 ∩ R.1)).choose j.1 : ℝ)) *
            (if R.1 ⊆ b₂.1 then 1 else 0)) =
        ∑ j : Fin (s + 1), γ j *
          ∑ Q : {Q : Finset V // #Q = s}, ∑ R : {Q : Finset V // #Q = s},
            if Q.1 ⊆ b₁.1 ∧ R.1 ⊆ b₂.1 then ((#(Q.1 ∩ R.1)).choose j.1 : ℝ) else 0 := by
    calc
      (∑ R : {Q : Finset V // #Q = s},
          (∑ Q : {Q : Finset V // #Q = s},
            (if Q.1 ⊆ b₁.1 then (1 : ℝ) else 0) *
              ∑ j : Fin (s + 1), γ j * ((#(Q.1 ∩ R.1)).choose j.1 : ℝ)) *
            (if R.1 ⊆ b₂.1 then 1 else 0))
          = ∑ R : {Q : Finset V // #Q = s}, ∑ Q : {Q : Finset V // #Q = s},
              ∑ j : Fin (s + 1), γ j * (if Q.1 ⊆ b₁.1 ∧ R.1 ⊆ b₂.1 then
                ((#(Q.1 ∩ R.1)).choose j.1 : ℝ) else 0) := by
              refine sum_congr rfl fun R _ ↦ ?_
              rw [sum_mul]
              refine sum_congr rfl fun Q _ ↦ ?_
              rw [mul_sum, sum_mul]
              refine sum_congr rfl fun j _ ↦ ?_
              by_cases h1 : Q.1 ⊆ b₁.1 <;> by_cases h2 : R.1 ⊆ b₂.1 <;> simp [h1, h2]
      _ = ∑ j : Fin (s + 1), ∑ Q : {Q : Finset V // #Q = s}, ∑ R : {Q : Finset V // #Q = s},
            γ j * (if Q.1 ⊆ b₁.1 ∧ R.1 ⊆ b₂.1 then ((#(Q.1 ∩ R.1)).choose j.1 : ℝ) else 0) := by
              have h1 : (∑ R : {Q : Finset V // #Q = s}, ∑ Q : {Q : Finset V // #Q = s},
                  ∑ j : Fin (s + 1), γ j * (if Q.1 ⊆ b₁.1 ∧ R.1 ⊆ b₂.1 then
                    ((#(Q.1 ∩ R.1)).choose j.1 : ℝ) else 0)) =
                  ∑ R : {Q : Finset V // #Q = s}, ∑ j : Fin (s + 1),
                    ∑ Q : {Q : Finset V // #Q = s}, γ j * (if Q.1 ⊆ b₁.1 ∧ R.1 ⊆ b₂.1 then
                      ((#(Q.1 ∩ R.1)).choose j.1 : ℝ) else 0) :=
                sum_congr rfl fun _ _ ↦ sum_comm
              rw [h1, sum_comm]
              exact sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ j : Fin (s + 1), γ j *
            ∑ Q : {Q : Finset V // #Q = s}, ∑ R : {Q : Finset V // #Q = s},
              if Q.1 ⊆ b₁.1 ∧ R.1 ⊆ b₂.1 then ((#(Q.1 ∩ R.1)).choose j.1 : ℝ) else 0 := by
              refine sum_congr rfl fun j _ ↦ ?_
              rw [mul_sum]
              refine sum_congr rfl fun Q _ ↦ (mul_sum _ _ _).symm
  rw [hreord]
  refine sum_congr rfl fun j _ ↦ ?_
  have hjle : j.1 ≤ s := Nat.lt_succ_iff.mp j.isLt
  have hinner :
      (∑ Q : {Q : Finset V // #Q = s}, ∑ R : {Q : Finset V // #Q = s},
          if Q.1 ⊆ b₁.1 ∧ R.1 ⊆ b₂.1 then ((#(Q.1 ∩ R.1)).choose j.1 : ℝ) else 0) =
        ((k - j.1).choose (s - j.1) : ℝ) ^ 2 * ((#(b₁.1 ∩ b₂.1)).choose j.1 : ℝ) := by
    have hchoose_eq (Q R : Finset V) : ((#(Q ∩ R)).choose j.1 : ℝ) =
        ∑ T ∈ (univ : Finset V).powersetCard j.1, if T ⊆ Q ∧ T ⊆ R then (1 : ℝ) else 0 := by
      have heq : (Q ∩ R).powersetCard j.1 =
          ((univ : Finset V).powersetCard j.1).filter (fun T ↦ T ⊆ Q ∧ T ⊆ R) := by
        ext T
        simp only [mem_powersetCard, mem_filter, subset_univ, true_and, subset_inter_iff]
        tauto
      rw [← card_powersetCard j.1 (Q ∩ R), heq, card_filter]
      push_cast
      rfl
    calc
      (∑ Q : {Q : Finset V // #Q = s}, ∑ R : {Q : Finset V // #Q = s},
          if Q.1 ⊆ b₁.1 ∧ R.1 ⊆ b₂.1 then ((#(Q.1 ∩ R.1)).choose j.1 : ℝ) else 0)
          = ∑ Q : {Q : Finset V // #Q = s}, ∑ R : {Q : Finset V // #Q = s},
              ∑ T ∈ (univ : Finset V).powersetCard j.1,
                (if T ⊆ Q.1 ∧ Q.1 ⊆ b₁.1 then (1 : ℝ) else 0) *
                  (if T ⊆ R.1 ∧ R.1 ⊆ b₂.1 then (1 : ℝ) else 0) := by
              refine sum_congr rfl fun Q _ ↦ sum_congr rfl fun R _ ↦ ?_
              by_cases hQR : Q.1 ⊆ b₁.1 ∧ R.1 ⊆ b₂.1
              · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hQR), hchoose_eq]
                refine sum_congr rfl fun T _ ↦ ?_
                by_cases hTQ : T ⊆ Q.1 <;> by_cases hTR : T ⊆ R.1 <;>
                  simp [hTQ, hTR, hQR.1, hQR.2]
              · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hQR h)]
                symm
                refine sum_eq_zero fun T _ ↦ ?_
                by_cases hQ : Q.1 ⊆ b₁.1
                · have hR : ¬R.1 ⊆ b₂.1 := fun hR ↦ hQR ⟨hQ, hR⟩
                  simp [hR]
                · simp [hQ]
      _ = ∑ T ∈ (univ : Finset V).powersetCard j.1,
            (∑ Q : {Q : Finset V // #Q = s}, if T ⊆ Q.1 ∧ Q.1 ⊆ b₁.1 then (1 : ℝ) else 0) *
              (∑ R : {Q : Finset V // #Q = s}, if T ⊆ R.1 ∧ R.1 ⊆ b₂.1 then (1 : ℝ) else 0) := by
            have hswap : (∑ Q : {Q : Finset V // #Q = s}, ∑ R : {Q : Finset V // #Q = s},
                ∑ T ∈ (univ : Finset V).powersetCard j.1,
                  (if T ⊆ Q.1 ∧ Q.1 ⊆ b₁.1 then (1 : ℝ) else 0) *
                    (if T ⊆ R.1 ∧ R.1 ⊆ b₂.1 then (1 : ℝ) else 0)) =
                ∑ T ∈ (univ : Finset V).powersetCard j.1,
                  ∑ Q : {Q : Finset V // #Q = s}, ∑ R : {Q : Finset V // #Q = s},
                    (if T ⊆ Q.1 ∧ Q.1 ⊆ b₁.1 then (1 : ℝ) else 0) *
                      (if T ⊆ R.1 ∧ R.1 ⊆ b₂.1 then (1 : ℝ) else 0) := by
              calc
                (∑ Q : {Q : Finset V // #Q = s}, ∑ R : {Q : Finset V // #Q = s},
                    ∑ T ∈ (univ : Finset V).powersetCard j.1,
                      (if T ⊆ Q.1 ∧ Q.1 ⊆ b₁.1 then (1 : ℝ) else 0) *
                        (if T ⊆ R.1 ∧ R.1 ⊆ b₂.1 then (1 : ℝ) else 0))
                    = ∑ Q : {Q : Finset V // #Q = s},
                        ∑ T ∈ (univ : Finset V).powersetCard j.1,
                          ∑ R : {Q : Finset V // #Q = s},
                            (if T ⊆ Q.1 ∧ Q.1 ⊆ b₁.1 then (1 : ℝ) else 0) *
                              (if T ⊆ R.1 ∧ R.1 ⊆ b₂.1 then (1 : ℝ) else 0) :=
                        sum_congr rfl fun _ _ ↦ sum_comm
                _ = ∑ T ∈ (univ : Finset V).powersetCard j.1,
                      ∑ Q : {Q : Finset V // #Q = s}, ∑ R : {Q : Finset V // #Q = s},
                        (if T ⊆ Q.1 ∧ Q.1 ⊆ b₁.1 then (1 : ℝ) else 0) *
                          (if T ⊆ R.1 ∧ R.1 ⊆ b₂.1 then (1 : ℝ) else 0) := sum_comm
            rw [hswap]
            refine sum_congr rfl fun T _ ↦ ?_
            rw [sum_mul]
            refine sum_congr rfl fun Q _ ↦ (mul_sum _ _ _).symm
      _ = ∑ T ∈ (univ : Finset V).powersetCard j.1,
            if T ⊆ b₁.1 ∩ b₂.1 then ((k - j.1).choose (s - j.1) : ℝ) ^ 2 else 0 := by
            refine sum_congr rfl fun T hT ↦ ?_
            have hTcard : #T = j.1 := (mem_powersetCard.mp hT).2
            rw [sum_card_s_between hb₁ (hTcard.symm ▸ hjle),
              sum_card_s_between hb₂ (hTcard.symm ▸ hjle), hTcard]
            by_cases h1 : T ⊆ b₁.1 <;> by_cases h2 : T ⊆ b₂.1 <;>
              simp [h1, h2, subset_inter_iff, sq]
      _ = (#((b₁.1 ∩ b₂.1).powersetCard j.1) : ℝ) * ((k - j.1).choose (s - j.1) : ℝ) ^ 2 := by
            have heq : (b₁.1 ∩ b₂.1).powersetCard j.1 =
                ((univ : Finset V).powersetCard j.1).filter (· ⊆ b₁.1 ∩ b₂.1) := by
              ext T
              simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
              tauto
            rw [heq, card_filter]
            push_cast
            rw [sum_mul]
            refine sum_congr rfl fun T _ ↦ ?_
            split_ifs <;> ring
      _ = ((k - j.1).choose (s - j.1) : ℝ) ^ 2 * ((#(b₁.1 ∩ b₂.1)).choose j.1 : ℝ) := by
            rw [card_powersetCard j.1 (b₁.1 ∩ b₂.1), mul_comm]
  rw [hinner]
  ring

private def permSetEquiv (e : ℕ) (σ : Equiv.Perm V) :
    {E : Finset V // #E = e} ≃ {E : Finset V // #E = e} where
  toFun E := ⟨E.1.map σ.toEmbedding, by simp [E.2]⟩
  invFun E := ⟨E.1.map σ.symm.toEmbedding, by simp [E.2]⟩
  left_inv E := by ext x; simp
  right_inv E := by ext x; simp

omit [Fintype V] [DecidableEq V] in
private lemma permSetEquiv_apply_val (e : ℕ) (σ : Equiv.Perm V) (E : {E : Finset V // #E = e}) :
    (permSetEquiv e σ E).1 = E.1.map σ.toEmbedding := rfl

omit [Fintype V] in
private lemma card_inter_permSetEquiv (e : ℕ) (σ : Equiv.Perm V)
    (E₁ E₂ : {E : Finset V // #E = e}) :
    #((permSetEquiv e σ E₁).1 ∩ (permSetEquiv e σ E₂).1) = #(E₁.1 ∩ E₂.1) := by
  simp only [permSetEquiv_apply_val, ← map_inter, card_map]

private lemma inv_perm_invariant {e : ℕ}
    {M : Matrix {E : Finset V // #E = e} {E : Finset V // #E = e} ℝ}
    (hunit : IsUnit M)
    (hinv : ∀ σ : Equiv.Perm V, ∀ E₁ E₂,
      M (permSetEquiv e σ E₁) (permSetEquiv e σ E₂) = M E₁ E₂) :
    ∀ σ : Equiv.Perm V, ∀ E₁ E₂,
      M⁻¹ (permSetEquiv e σ E₁) (permSetEquiv e σ E₂) = M⁻¹ E₁ E₂ := by
  intro σ E₁ E₂
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hL : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  let Mσ : Matrix {E : Finset V // #E = e} {E : Finset V // #E = e} ℝ :=
    Matrix.of fun A B ↦ M⁻¹ (permSetEquiv e σ A) (permSetEquiv e σ B)
  have hmul : M * Mσ = 1 := by
    ext A B
    rw [Matrix.mul_apply]
    simp only [Mσ, Matrix.of_apply]
    calc
      (∑ E, M A E * M⁻¹ (permSetEquiv e σ E) (permSetEquiv e σ B))
          = ∑ E', M A ((permSetEquiv e σ).symm E') * M⁻¹ E' (permSetEquiv e σ B) := by
              simpa using
                ((permSetEquiv e σ).symm.sum_comp
                  fun E ↦ M A E * M⁻¹ (permSetEquiv e σ E) (permSetEquiv e σ B)).symm
      _ = ∑ E', M (permSetEquiv e σ A) E' * M⁻¹ E' (permSetEquiv e σ B) := by
            refine sum_congr rfl fun E' _ ↦ ?_
            have heq := hinv σ A ((permSetEquiv e σ).symm E')
            rw [(permSetEquiv e σ).apply_symm_apply] at heq
            rw [heq]
      _ = (M * M⁻¹) (permSetEquiv e σ A) (permSetEquiv e σ B) := by rw [← Matrix.mul_apply]
      _ = (1 : Matrix {E : Finset V // #E = e} {E : Finset V // #E = e} ℝ) A B := by
            rw [hR]
            simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq]
  have hMσ : Mσ = M⁻¹ := by
    calc
      Mσ = 1 * Mσ := (Matrix.one_mul Mσ).symm
      _ = (M⁻¹ * M) * Mσ := by rw [hL]
      _ = M⁻¹ * (M * Mσ) := Matrix.mul_assoc M⁻¹ M Mσ
      _ = M⁻¹ * 1 := by rw [hmul]
      _ = M⁻¹ := Matrix.mul_one M⁻¹
  exact congrFun (congrFun hMσ E₁) E₂

omit [Fintype V] in
private lemma exists_perm_pair_eq [Finite V] {e : ℕ} {E₁ E₂ F₁ F₂ : {E : Finset V // #E = e}}
    (hinter : #(E₁.1 ∩ E₂.1) = #(F₁.1 ∩ F₂.1)) :
    ∃ σ : Equiv.Perm V, permSetEquiv e σ E₁ = F₁ ∧ permSetEquiv e σ E₂ = F₂ := by
  have : Fintype V := Fintype.ofFinite V
  let A₁ := E₁.1 ∩ E₂.1
  let B₁ := F₁.1 ∩ F₂.1
  let A₂ := E₁.1 \ E₂.1
  let B₂ := F₁.1 \ F₂.1
  let A₃ := E₂.1 \ E₁.1
  let B₃ := F₂.1 \ F₁.1
  let A₄ := univ \ (E₁.1 ∪ E₂.1)
  let B₄ := univ \ (F₁.1 ∪ F₂.1)
  have hc1 : #A₁ = #B₁ := hinter
  have hc2 : #A₂ = #B₂ := by
    have hE := card_sdiff_add_card_inter E₁.1 E₂.1
    have hF := card_sdiff_add_card_inter F₁.1 F₂.1
    rw [E₁.2] at hE
    rw [F₁.2] at hF
    dsimp [A₂, B₂]
    omega
  have hc3 : #A₃ = #B₃ := by
    have hE := card_sdiff_add_card_inter E₂.1 E₁.1
    have hF := card_sdiff_add_card_inter F₂.1 F₁.1
    rw [E₂.2, inter_comm E₂.1 E₁.1] at hE
    rw [F₂.2, inter_comm F₂.1 F₁.1] at hF
    dsimp [A₃, B₃]
    omega
  have hc4 : #A₄ = #B₄ := by
    have hEu := card_union_add_card_inter E₁.1 E₂.1
    have hFu := card_union_add_card_inter F₁.1 F₂.1
    rw [E₁.2, E₂.2] at hEu
    rw [F₁.2, F₂.2] at hFu
    have hE4 := card_sdiff_of_subset (subset_univ (E₁.1 ∪ E₂.1))
    have hF4 := card_sdiff_of_subset (subset_univ (F₁.1 ∪ F₂.1))
    dsimp [A₄, B₄]
    omega
  let e₁ : A₁ ≃ B₁ := Fintype.equivOfCardEq (by simp [hc1])
  let e₂ : A₂ ≃ B₂ := Fintype.equivOfCardEq (by simp [hc2])
  let e₃ : A₃ ≃ B₃ := Fintype.equivOfCardEq (by simp [hc3])
  let e₄ : A₄ ≃ B₄ := Fintype.equivOfCardEq (by simp [hc4])
  have hA4 : ∀ x : V, x ∉ A₁ → x ∉ A₂ → x ∉ A₃ → x ∈ A₄ := fun x h1 h2 h3 ↦ by
    simp only [A₁, A₂, A₃, A₄, mem_inter, mem_sdiff, mem_union, mem_univ, true_and] at *
    tauto
  have hB4 : ∀ y : V, y ∉ B₁ → y ∉ B₂ → y ∉ B₃ → y ∈ B₄ := fun y h1 h2 h3 ↦ by
    simp only [B₁, B₂, B₃, B₄, mem_inter, mem_sdiff, mem_union, mem_univ, true_and] at *
    tauto
  let toFun (x : V) : V :=
    if hx1 : x ∈ A₁ then (e₁ ⟨x, hx1⟩).1
    else if hx2 : x ∈ A₂ then (e₂ ⟨x, hx2⟩).1
    else if hx3 : x ∈ A₃ then (e₃ ⟨x, hx3⟩).1
    else (e₄ ⟨x, hA4 x hx1 hx2 hx3⟩).1
  let invFun (y : V) : V :=
    if hy1 : y ∈ B₁ then (e₁.symm ⟨y, hy1⟩).1
    else if hy2 : y ∈ B₂ then (e₂.symm ⟨y, hy2⟩).1
    else if hy3 : y ∈ B₃ then (e₃.symm ⟨y, hy3⟩).1
    else (e₄.symm ⟨y, hB4 y hy1 hy2 hy3⟩).1
  have hto1 : ∀ x (hx : x ∈ A₁), toFun x = (e₁ ⟨x, hx⟩).1 := fun x hx ↦ by
    dsimp [toFun]; (split_ifs; rfl)
  have hto2 : ∀ x (hx : x ∈ A₂), toFun x = (e₂ ⟨x, hx⟩).1 := fun x hx ↦ by
    have h1 : x ∉ A₁ := by simp only [A₁, A₂, mem_inter, mem_sdiff] at hx ⊢; tauto
    dsimp [toFun]; (split_ifs; rfl)
  have hto3 : ∀ x (hx : x ∈ A₃), toFun x = (e₃ ⟨x, hx⟩).1 := fun x hx ↦ by
    have h1 : x ∉ A₁ := by simp only [A₁, A₃, mem_inter, mem_sdiff] at hx ⊢; tauto
    have h2 : x ∉ A₂ := by simp only [A₂, A₃, mem_sdiff] at hx ⊢; tauto
    dsimp [toFun]; (split_ifs; rfl)
  have hto4 : ∀ x (hx1 : x ∉ A₁) (hx2 : x ∉ A₂) (hx3 : x ∉ A₃),
      toFun x = (e₄ ⟨x, hA4 x hx1 hx2 hx3⟩).1 := fun x hx1 hx2 hx3 ↦ by
    dsimp [toFun]; (split_ifs; rfl)
  have hinv1 : ∀ y (hy : y ∈ B₁), invFun y = (e₁.symm ⟨y, hy⟩).1 := fun y hy ↦ by
    dsimp [invFun]; (split_ifs; rfl)
  have hinv2 : ∀ y (hy : y ∈ B₂), invFun y = (e₂.symm ⟨y, hy⟩).1 := fun y hy ↦ by
    have h1 : y ∉ B₁ := by simp only [B₁, B₂, mem_inter, mem_sdiff] at hy ⊢; tauto
    dsimp [invFun]; (split_ifs; rfl)
  have hinv3 : ∀ y (hy : y ∈ B₃), invFun y = (e₃.symm ⟨y, hy⟩).1 := fun y hy ↦ by
    have h1 : y ∉ B₁ := by simp only [B₁, B₃, mem_inter, mem_sdiff] at hy ⊢; tauto
    have h2 : y ∉ B₂ := by simp only [B₂, B₃, mem_sdiff] at hy ⊢; tauto
    dsimp [invFun]; (split_ifs; rfl)
  have hinv4 : ∀ y (hy1 : y ∉ B₁) (hy2 : y ∉ B₂) (hy3 : y ∉ B₃),
      invFun y = (e₄.symm ⟨y, hB4 y hy1 hy2 hy3⟩).1 := fun y hy1 hy2 hy3 ↦ by
    dsimp [invFun]; (split_ifs; rfl)
  have hleft : Function.LeftInverse invFun toFun := fun x ↦ by
    by_cases hx1 : x ∈ A₁
    · rw [hto1 x hx1, hinv1 _ (e₁ ⟨x, hx1⟩).2]
      exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, hx1⟩)
    · by_cases hx2 : x ∈ A₂
      · rw [hto2 x hx2, hinv2 _ (e₂ ⟨x, hx2⟩).2]
        exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, hx2⟩)
      · by_cases hx3 : x ∈ A₃
        · rw [hto3 x hx3, hinv3 _ (e₃ ⟨x, hx3⟩).2]
          exact congrArg Subtype.val (e₃.symm_apply_apply ⟨x, hx3⟩)
        · have hy := (e₄ ⟨x, hA4 x hx1 hx2 hx3⟩).2
          have hy1 : (e₄ ⟨x, hA4 x hx1 hx2 hx3⟩).1 ∉ B₁ := by
            simp only [B₁, B₄, mem_inter, mem_sdiff, mem_union] at hy ⊢; tauto
          have hy2 : (e₄ ⟨x, hA4 x hx1 hx2 hx3⟩).1 ∉ B₂ := by
            simp only [B₂, B₄, mem_sdiff, mem_union] at hy ⊢; tauto
          have hy3 : (e₄ ⟨x, hA4 x hx1 hx2 hx3⟩).1 ∉ B₃ := by
            simp only [B₃, B₄, mem_sdiff, mem_union] at hy ⊢; tauto
          rw [hto4 x hx1 hx2 hx3, hinv4 _ hy1 hy2 hy3]
          exact congrArg Subtype.val (e₄.symm_apply_apply ⟨x, hA4 x hx1 hx2 hx3⟩)
  have hright : Function.RightInverse invFun toFun := fun y ↦ by
    by_cases hy1 : y ∈ B₁
    · rw [hinv1 y hy1, hto1 _ (e₁.symm ⟨y, hy1⟩).2]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy1⟩)
    · by_cases hy2 : y ∈ B₂
      · rw [hinv2 y hy2, hto2 _ (e₂.symm ⟨y, hy2⟩).2]
        exact congrArg Subtype.val (e₂.apply_symm_apply ⟨y, hy2⟩)
      · by_cases hy3 : y ∈ B₃
        · rw [hinv3 y hy3, hto3 _ (e₃.symm ⟨y, hy3⟩).2]
          exact congrArg Subtype.val (e₃.apply_symm_apply ⟨y, hy3⟩)
        · have hx := (e₄.symm ⟨y, hB4 y hy1 hy2 hy3⟩).2
          have hx1 : (e₄.symm ⟨y, hB4 y hy1 hy2 hy3⟩).1 ∉ A₁ := by
            simp only [A₁, A₄, mem_inter, mem_sdiff, mem_union] at hx ⊢; tauto
          have hx2 : (e₄.symm ⟨y, hB4 y hy1 hy2 hy3⟩).1 ∉ A₂ := by
            simp only [A₂, A₄, mem_sdiff, mem_union] at hx ⊢; tauto
          have hx3 : (e₄.symm ⟨y, hB4 y hy1 hy2 hy3⟩).1 ∉ A₃ := by
            simp only [A₃, A₄, mem_sdiff, mem_union] at hx ⊢; tauto
          rw [hinv4 y hy1 hy2 hy3, hto4 _ hx1 hx2 hx3]
          exact congrArg Subtype.val (e₄.apply_symm_apply ⟨y, hB4 y hy1 hy2 hy3⟩)
  let σ : Equiv.Perm V := ⟨toFun, invFun, hleft, hright⟩
  refine ⟨σ, Subtype.ext ?_, Subtype.ext ?_⟩
  · ext y
    simp only [permSetEquiv_apply_val, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change toFun x ∈ F₁.1
      by_cases hx1 : x ∈ A₁
      · rw [hto1 x hx1]; exact (mem_inter.mp (e₁ ⟨x, hx1⟩).2).1
      · have hx2 : x ∈ A₂ := mem_sdiff.mpr ⟨hx, fun h2 ↦ hx1 (mem_inter.mpr ⟨hx, h2⟩)⟩
        rw [hto2 x hx2]; exact (mem_sdiff.mp (e₂ ⟨x, hx2⟩).2).1
    · intro hy
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      change invFun y ∈ E₁.1
      by_cases hy1 : y ∈ B₁
      · rw [hinv1 y hy1]; exact (mem_inter.mp (e₁.symm ⟨y, hy1⟩).2).1
      · have hy2 : y ∈ B₂ := mem_sdiff.mpr ⟨hy, fun h2 ↦ hy1 (mem_inter.mpr ⟨hy, h2⟩)⟩
        rw [hinv2 y hy2]; exact (mem_sdiff.mp (e₂.symm ⟨y, hy2⟩).2).1
  · ext y
    simp only [permSetEquiv_apply_val, mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change toFun x ∈ F₂.1
      by_cases hx1 : x ∈ A₁
      · rw [hto1 x hx1]; exact (mem_inter.mp (e₁ ⟨x, hx1⟩).2).2
      · have hx3 : x ∈ A₃ := mem_sdiff.mpr ⟨hx, fun h1 ↦ hx1 (mem_inter.mpr ⟨h1, hx⟩)⟩
        rw [hto3 x hx3]; exact (mem_sdiff.mp (e₃ ⟨x, hx3⟩).2).1
    · intro hy
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      change invFun y ∈ E₂.1
      by_cases hy1 : y ∈ B₁
      · rw [hinv1 y hy1]; exact (mem_inter.mp (e₁.symm ⟨y, hy1⟩).2).2
      · have hy3 : y ∈ B₃ := mem_sdiff.mpr ⟨hy, fun h1 ↦ hy1 (mem_inter.mpr ⟨h1, hy⟩)⟩
        rw [hinv3 y hy3]; exact (mem_sdiff.mp (e₃.symm ⟨y, hy3⟩).2).1

end MatrixAndPermHelpers

section LowerBound

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma gottlieb_full_row_rank {e v k : ℕ} (hV : Fintype.card V = v)
    (hek : e ≤ k) (hkv : k + e ≤ v) (u : {E : Finset V // #E = e} → ℝ)
    (hu : (subsetBlockIncidence e ((univ : Finset V).powersetCard k))ᵀ *ᵥ u = 0) :
    u = 0 := by
  have hsum_all_S : ∀ S : Finset V, k ≤ #S →
      (∑ E : {E : Finset V // #E = e}, if E.1 ⊆ S then u E else 0) = 0 := by
    intro S hSk
    let W_all := subsetBlockIncidence e ((univ : Finset V).powersetCard k)
    have hK_zero : ∀ K ∈ S.powersetCard k,
        (∑ E : {E : Finset V // #E = e}, if E.1 ⊆ K then u E else 0) = 0 := by
      intro K hK
      have hK_mem : K ∈ (univ : Finset V).powersetCard k :=
        mem_powersetCard.mpr ⟨subset_univ K, (mem_powersetCard.mp hK).2⟩
      have hrow := congrFun hu ⟨K, hK_mem⟩
      change (∑ E : {E : Finset V // #E = e}, W_allᵀ ⟨K, hK_mem⟩ E * u E) = 0 at hrow
      simpa [W_all, Matrix.transpose_apply, subsetBlockIncidence_apply] using hrow
    have hdouble :
        (((#S - e).choose (k - e) : ℝ) *
          ∑ E : {E : Finset V // #E = e}, if E.1 ⊆ S then u E else 0) = 0 := by
      calc
        (((#S - e).choose (k - e) : ℝ) *
            ∑ E : {E : Finset V // #E = e}, if E.1 ⊆ S then u E else 0)
            = ∑ E : {E : Finset V // #E = e},
                u E * ∑ K ∈ S.powersetCard k, if E.1 ⊆ K then (1 : ℝ) else 0 := by
                rw [mul_sum]
                refine sum_congr rfl fun E _ ↦ ?_
                by_cases hES : E.1 ⊆ S
                · have hc : (∑ K ∈ S.powersetCard k, if E.1 ⊆ K then (1 : ℝ) else 0) =
                      (#((S.powersetCard k).filter (E.1 ⊆ ·)) : ℝ) := by
                    rw [card_filter]
                    push_cast
                    rfl
                  have heq : (∑ K ∈ S.powersetCard k, if E.1 ⊆ K then (1 : ℝ) else 0) =
                      (((#S - e).choose (k - e) : ℝ)) := by
                    rw [hc, card_filter_powersetCard_subset E.1 S k hES (E.2.symm ▸ hek), E.2]
                  rw [heq]
                  split_ifs
                  ring
                · have hzero : (∑ K ∈ S.powersetCard k, if E.1 ⊆ K then (1 : ℝ) else 0) = 0 := by
                    refine sum_eq_zero fun K hK ↦ ?_
                    split_ifs with hEK
                    · exact False.elim (hES (hEK.trans (mem_powersetCard.mp hK).1))
                    · rfl
                  rw [hzero]
                  simp [hES]
        _ = ∑ E : {E : Finset V // #E = e},
              ∑ K ∈ S.powersetCard k, if E.1 ⊆ K then u E else 0 := by
              refine sum_congr rfl fun E _ ↦ ?_
              rw [mul_sum]
              refine sum_congr rfl fun K _ ↦ ?_
              split_ifs <;> ring
        _ = ∑ K ∈ S.powersetCard k,
              ∑ E : {E : Finset V // #E = e}, if E.1 ⊆ K then u E else 0 := sum_comm
        _ = 0 := sum_eq_zero fun K hK ↦ hK_zero K hK
    have hpos : ((#S - e).choose (k - e) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (Nat.sub_le_sub_right hSk e))
    exact (mul_eq_zero.mp hdouble).resolve_left hpos
  ext E₀
  have hE₀ :
      u E₀ = ∑ A ∈ E₀.1.powerset, (-1 : ℝ) ^ #A *
        ∑ E : {E : Finset V // #E = e}, if E.1 ⊆ univ \ A then u E else 0 := by
    calc
      u E₀ = ∑ E : {E : Finset V // #E = e}, u E * (if E = E₀ then (1 : ℝ) else 0) := by
              simp
      _ = ∑ E : {E : Finset V // #E = e},
            u E * ∑ A ∈ E₀.1.powerset, (-1 : ℝ) ^ #A * (if E.1 ⊆ univ \ A then 1 else 0) := by
            refine sum_congr rfl fun E _ ↦ ?_
            congr 1
            have heq_set : (E₀.1.powerset).filter (fun A ↦ E.1 ⊆ univ \ A) =
                (E₀.1 \ E.1).powerset := by
              ext A
              simp only [mem_filter, mem_powerset, subset_sdiff, subset_univ, true_and,
                disjoint_comm]
            have hsum_ie :
                (∑ A ∈ E₀.1.powerset, (-1 : ℝ) ^ #A * (if E.1 ⊆ univ \ A then 1 else 0)) =
                  ∑ A ∈ (E₀.1 \ E.1).powerset, (-1 : ℝ) ^ #A := by
              rw [← heq_set, sum_filter]
              refine sum_congr rfl fun A _ ↦ ?_
              split_ifs <;> ring
            rw [hsum_ie, sum_powerset_neg_one_real]
            by_cases hEE₀ : E = E₀
            · subst hEE₀; simp
            · have hne_empty : E₀.1 \ E.1 ≠ ∅ := fun h ↦
                hEE₀ (Subtype.ext (eq_of_subset_of_card_le
                  (sdiff_eq_empty_iff_subset.mp h) (by rw [E.2, E₀.2])).symm)
              simp [hEE₀, hne_empty]
      _ = ∑ A ∈ E₀.1.powerset, (-1 : ℝ) ^ #A *
            ∑ E : {E : Finset V // #E = e}, if E.1 ⊆ univ \ A then u E else 0 := by
            simp_rw [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun A _ ↦ sum_congr rfl fun E _ ↦ ?_
            split_ifs <;> ring
  rw [hE₀]
  refine sum_eq_zero fun A hA ↦ ?_
  have hAc : #A ≤ e := E₀.2 ▸ card_le_card (mem_powerset.mp hA)
  have hSk : k ≤ #(univ \ A) := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, hV]
    omega
  rw [hsum_all_S (univ \ A) hSk, mul_zero]

private lemma gram_eq_smul_all_gram {B : Finset (Finset V)} {t v k l : ℕ}
    (hB : B.IsTDesign t v k l) (htv : t ≤ v) :
    subsetBlockIncidence (t / 2) B * (subsetBlockIncidence (t / 2) B)ᵀ =
      ((#B : ℝ) / (v.choose k : ℝ)) •
        (subsetBlockIncidence (t / 2) ((univ : Finset V).powersetCard k) *
          (subsetBlockIncidence (t / 2) ((univ : Finset V).powersetCard k))ᵀ) := by
  let e := t / 2
  have hle := hB.le_of_isTDesign htv
  have htk : t ≤ k := hle.1
  have hkv_le : k ≤ v := hle.2
  have h2e : 2 * e ≤ t := Nat.mul_div_le t 2
  have hB_all : ((univ : Finset V).powersetCard k).IsTDesign t v k ((v - t).choose (k - t)) := by
    simpa [hB.card_ground] using
      isTDesign_powersetCard_univ (V := V) htk (hB.card_ground ▸ hkv_le)
  have hcard_all : #((univ : Finset V).powersetCard k) = v.choose k := by
    rw [card_powersetCard, card_univ, hB.card_ground]
  have hchoose_vk : (v.choose k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hkv_le)
  ext E₁ E₂
  rw [Matrix.smul_apply, smul_eq_mul, subsetBlockIncidence_mul_transpose_apply,
    subsetBlockIncidence_mul_transpose_apply]
  let S := E₁.1 ∪ E₂.1
  let j := #S
  have hj : j ≤ t := by
    have hU : #(E₁.1 ∪ E₂.1) ≤ #E₁.1 + #E₂.1 := card_union_le E₁.1 E₂.1
    rw [E₁.2, E₂.2] at hU
    dsimp [j, S]
    omega
  have h1 := hB.card_filter_subset_mul_choose_card_eq (S := S) hj
  have h2 := hB.card_mul_choose_eq
  have h3 := hB_all.card_filter_subset_mul_choose_card_eq (S := S) hj
  have h4 := hB_all.card_mul_choose_eq
  rw [hcard_all] at h4
  have hnat : #(B.filter (S ⊆ ·)) * v.choose k * ((k - j).choose (t - j) * k.choose t) =
      #(((univ : Finset V).powersetCard k).filter (S ⊆ ·)) * #B *
        ((k - j).choose (t - j) * k.choose t) := by
    calc
      #(B.filter (S ⊆ ·)) * v.choose k * ((k - j).choose (t - j) * k.choose t)
          = (#(B.filter (S ⊆ ·)) * (k - j).choose (t - j)) * (v.choose k * k.choose t) := by ring
      _ = (l * (v - j).choose (t - j)) * ((v - t).choose (k - t) * v.choose t) := by
            rw [h1, h4]
      _ = ((v - t).choose (k - t) * (v - j).choose (t - j)) * (l * v.choose t) := by ring
      _ = (#(((univ : Finset V).powersetCard k).filter (S ⊆ ·)) * (k - j).choose (t - j)) *
            (#B * k.choose t) := by rw [h3, h2]
      _ = #(((univ : Finset V).powersetCard k).filter (S ⊆ ·)) * #B *
            ((k - j).choose (t - j) * k.choose t) := by ring
  have hpos_fac : 0 < (k - j).choose (t - j) * k.choose t :=
    Nat.mul_pos (Nat.choose_pos (Nat.sub_le_sub_right htk j)) (Nat.choose_pos htk)
  have hnat' : #(B.filter (S ⊆ ·)) * v.choose k =
      #(((univ : Finset V).powersetCard k).filter (S ⊆ ·)) * #B :=
    Nat.eq_of_mul_eq_mul_right hpos_fac hnat
  have hreal : (#(B.filter (S ⊆ ·)) : ℝ) * (v.choose k : ℝ) =
      (#(((univ : Finset V).powersetCard k).filter (S ⊆ ·)) : ℝ) * (#B : ℝ) := by
    exact_mod_cast hnat'
  rw [div_mul_eq_mul_div, eq_div_iff hchoose_vk, mul_comm (#B : ℝ)]
  exact hreal

omit [DecidableEq V] in
/-- **Delsarte's lower bound**: a `t`-`(v, k, l)`-design `B` with `t ≤ v` and `k + t / 2 ≤ v`
has at least `v.choose (t / 2)` blocks. -/
theorem delsarte_lower_bound {B : Finset (Finset V)} {t v k l : ℕ}
    (hB : B.IsTDesign t v k l) (htv : t ≤ v) (hkv : k + t / 2 ≤ v) :
    v.choose (t / 2) ≤ #B := by
  classical
  let e := t / 2
  let W := subsetBlockIncidence e B
  let W_all := subsetBlockIncidence e ((univ : Finset V).powersetCard k)
  have hle := hB.le_of_isTDesign htv
  have hek : e ≤ k := (Nat.div_le_self t 2).trans hle.1
  have hev : k + e ≤ v := hkv
  have hgram := gram_eq_smul_all_gram hB htv
  have hBne : B.Nonempty := hB.nonempty htv
  have hcpos : 0 < (#B : ℝ) / (v.choose k : ℝ) :=
    div_pos (Nat.cast_pos.mpr hBne.card_pos) (Nat.cast_pos.mpr (Nat.choose_pos hle.2))
  have hinj : ∀ u : {E : Finset V // #E = e} → ℝ, Wᵀ *ᵥ u = 0 → u = 0 := by
    intro u hu
    have hdot : (W_allᵀ *ᵥ u) ⬝ᵥ (W_allᵀ *ᵥ u) = 0 := by
      have h1 : u ⬝ᵥ ((W * Wᵀ) *ᵥ u) = 0 := by
        rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero, dotProduct_zero]
      have h2 : u ⬝ᵥ ((W * Wᵀ) *ᵥ u) =
          ((#B : ℝ) / (v.choose k : ℝ)) * ((W_allᵀ *ᵥ u) ⬝ᵥ (W_allᵀ *ᵥ u)) := by
        rw [hgram, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [h2] at h1
      exact (mul_eq_zero.mp h1).resolve_left hcpos.ne'
    have hall : W_allᵀ *ᵥ u = 0 := by
      ext K
      have hsum : (∑ x, (W_allᵀ *ᵥ u) x * (W_allᵀ *ᵥ u) x) = 0 := hdot
      rw [sum_eq_zero_iff_of_nonneg (fun x _ ↦ mul_self_nonneg _)] at hsum
      exact mul_self_eq_zero.mp (hsum K (mem_univ K))
    exact gottlieb_full_row_rank hB.card_ground hek hev u hall
  have hcard := card_le_of_mulVec_ker_eq_zero Wᵀ hinj
  simpa [SimpleGraph.card_finset_card_eq, hB.card_ground] using hcard

end LowerBound

section UpperBound

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma upper_matrix_identity {B : Finset (Finset V)} {v k : ℕ}
    (hV : Fintype.card V = v) (hk : ∀ β ∈ B, #β = k) :
    let s := designDegree B
    let P : Polynomial ℝ := ∏ x ∈ intersectionSizes B, (Polynomial.X - Polynomial.C (x : ℝ))
    ∃ S : Matrix {Q : Finset V // #Q = s} {Q : Finset V // #Q = s} ℝ,
      (∀ σ : Equiv.Perm V, ∀ Q R, S (permSetEquiv s σ Q) (permSetEquiv s σ R) = S Q R) ∧
      (subsetBlockIncidence s B)ᵀ * S * subsetBlockIncidence s B =
        (P.eval (k : ℝ)) • (1 : Matrix B B ℝ) ∧
      P.eval (k : ℝ) ≠ 0 := by
  intro s P
  have hs_le : s ≤ k := (designDegree_le_min hV hk).trans (min_le_left k (v - k))
  have hPdeg : P.natDegree ≤ s := by
    calc
      P.natDegree ≤ ∑ x ∈ intersectionSizes B, (Polynomial.X - Polynomial.C (x : ℝ)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ = ∑ _x ∈ intersectionSizes B, 1 := sum_congr rfl fun x _ ↦ Polynomial.natDegree_X_sub_C _
      _ = s := by dsimp [s]; rw [sum_const, smul_eq_mul, mul_one, designDegree_def]
  obtain ⟨α, hα⟩ := eval_nat_binom_expansion hPdeg
  let γ : Fin (s + 1) → ℝ := fun j ↦ α j / ((k - j.1).choose (s - j.1) : ℝ) ^ 2
  let S : Matrix {Q : Finset V // #Q = s} {Q : Finset V // #Q = s} ℝ :=
    interChooseMatrix V s γ
  have hSinv : ∀ σ : Equiv.Perm V, ∀ Q R,
      S (permSetEquiv s σ Q) (permSetEquiv s σ R) = S Q R := by
    intro σ Q R
    simp only [S, interChooseMatrix, Matrix.of_apply, card_inter_permSetEquiv]
  have hPne : P.eval (k : ℝ) ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine prod_ne_zero_iff.mpr fun x hx ↦ ?_
    have hxk : x < k := (intersectionSize_bounds hV hk hx).2
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact_mod_cast hxk.ne'
  have hmat : (subsetBlockIncidence s B)ᵀ * S * subsetBlockIncidence s B =
      (P.eval (k : ℝ)) • (1 : Matrix B B ℝ) := by
    ext b₁ b₂
    rw [transpose_subsetBlockIncidence_mul_interChoose_mul hk γ b₁ b₂]
    have hcoeff (j : Fin (s + 1)) :
        γ j * ((k - j.1).choose (s - j.1) : ℝ) ^ 2 = α j := by
      have hpos : ((k - j.1).choose (s - j.1) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (Nat.sub_le_sub_right hs_le j.1))
      dsimp [γ]
      field_simp [hpos]
    simp_rw [hcoeff, ← hα (#(b₁.1 ∩ b₂.1))]
    by_cases hbb : b₁ = b₂
    · subst hbb
      simp [hk b₁.1 b₁.2]
    · have hmem : #(b₁.1 ∩ b₂.1) ∈ intersectionSizes B := by
        rw [mem_intersectionSizes]
        exact ⟨b₁.1, b₁.2, b₂.1, b₂.2, Subtype.coe_ne_coe.mpr hbb, rfl⟩
      have hzero : P.eval (#(b₁.1 ∩ b₂.1) : ℝ) = 0 := by
        rw [Polynomial.eval_prod]
        exact prod_eq_zero hmem (by simp)
      simp [hbb, hzero]
  exact ⟨S, hSinv, hmat, hPne⟩

/-- **Delsarte's upper bound**: any uniform family `B` of `k`-subsets of a `v`-element set `V`
satisfies `#B ≤ v.choose (designDegree B)`. -/
theorem delsarte_upper_bound {B : Finset (Finset V)} {v k : ℕ}
    (hV : Fintype.card V = v) (hk : ∀ β ∈ B, #β = k) :
    #B ≤ v.choose (designDegree B) := by
  let s := designDegree B
  let W := subsetBlockIncidence s B
  obtain ⟨S, _, hmat, hPne⟩ := upper_matrix_identity hV hk
  have hinj : ∀ u : B → ℝ, W *ᵥ u = 0 → u = 0 := by
    intro u hu
    have hmul : (Wᵀ * S * W) *ᵥ u = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero,
        Matrix.mulVec_zero]
    rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_zero] at hmul
    exact hmul.resolve_left hPne
  have hcard := card_le_of_mulVec_ker_eq_zero W hinj
  simpa [SimpleGraph.card_finset_card_eq, hV] using hcard

end UpperBound

section TightnessAndTheoremOne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Equality in Delsarte's lower bound forces `designDegree B = t / 2` and equality in
Delsarte's upper bound. -/
theorem delsarte_tight_lower_imp_upper {B : Finset (Finset V)} {t v k l : ℕ}
    (hB : B.IsTDesign t v k l) (htv : t ≤ v) (hkv : k + t / 2 ≤ v)
    (heq : #B = v.choose (t / 2)) :
    designDegree B = t / 2 ∧ #B = v.choose (designDegree B) := by
  let e := t / 2
  let W := subsetBlockIncidence e B
  let W_all := subsetBlockIncidence e ((univ : Finset V).powersetCard k)
  let G := W_all * W_allᵀ
  have hle := hB.le_of_isTDesign htv
  have hek : e ≤ k := (Nat.div_le_self t 2).trans hle.1
  have hgram := gram_eq_smul_all_gram hB htv
  have hBne : B.Nonempty := hB.nonempty htv
  let c : ℝ := (#B : ℝ) / (v.choose k : ℝ)
  have hcpos : 0 < c :=
    div_pos (Nat.cast_pos.mpr hBne.card_pos) (Nat.cast_pos.mpr (Nat.choose_pos hle.2))
  have hG_ker : ∀ u : {E : Finset V // #E = e} → ℝ, G *ᵥ u = 0 → u = 0 := by
    intro u hu
    have hdot : (W_allᵀ *ᵥ u) ⬝ᵥ (W_allᵀ *ᵥ u) = 0 := by
      have h1 : u ⬝ᵥ (G *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
      have h2 : u ⬝ᵥ (G *ᵥ u) = (W_allᵀ *ᵥ u) ⬝ᵥ (W_allᵀ *ᵥ u) := by
        dsimp [G]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rwa [h2] at h1
    have hall : W_allᵀ *ᵥ u = 0 := by
      ext K
      have hsum : (∑ x, (W_allᵀ *ᵥ u) x * (W_allᵀ *ᵥ u) x) = 0 := hdot
      rw [sum_eq_zero_iff_of_nonneg (fun x _ ↦ mul_self_nonneg _)] at hsum
      exact mul_self_eq_zero.mp (hsum K (mem_univ K))
    exact gottlieb_full_row_rank hB.card_ground hek hkv u hall
  have hG_inj : Function.Injective G.mulVec := by
    intro u₁ u₂ h
    exact sub_eq_zero.mp (hG_ker (u₁ - u₂) (by rw [Matrix.mulVec_sub, h, sub_self]))
  have hG_unit : IsUnit G := Matrix.mulVec_injective_iff_isUnit.mp hG_inj
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG_unit
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_det
  have hcard_eq : Fintype.card {E : Finset V // #E = e} = Fintype.card B := by
    rw [SimpleGraph.card_finset_card_eq, hB.card_ground, Fintype.card_coe, heq]
  let φ : {E : Finset V // #E = e} ≃ B := Fintype.equivOfCardEq hcard_eq
  let W' : Matrix {E : Finset V // #E = e} {E : Finset V // #E = e} ℝ := W.submatrix id φ
  have hW'mul : W' * W'ᵀ = c • G := by
    have hWW' : W' * W'ᵀ = W * Wᵀ := by
      ext E₁ E₂
      simp only [W', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
      exact φ.sum_comp fun b ↦ W E₁ b * W E₂ b
    rw [hWW']
    exact hgram
  have hW'R : W' * (c⁻¹ • (W'ᵀ * G⁻¹)) = 1 := by
    calc
      W' * (c⁻¹ • (W'ᵀ * G⁻¹))
          = c⁻¹ • ((W' * W'ᵀ) * G⁻¹) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = c⁻¹ • ((c • G) * G⁻¹) := by rw [hW'mul]
      _ = (c⁻¹ * c) • (G * G⁻¹) := by rw [Matrix.smul_mul, smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ hcpos.ne', one_smul, hGGinv]
  have hW'L : (c⁻¹ • (W'ᵀ * G⁻¹)) * W' = 1 := mul_eq_one_comm.mp hW'R
  have hW'prod : W'ᵀ * G⁻¹ * W' = c • (1 : Matrix _ _ ℝ) := by
    calc
      W'ᵀ * G⁻¹ * W' = c • ((c⁻¹ • (W'ᵀ * G⁻¹)) * W') := by
        rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
      _ = c • 1 := by rw [hW'L]
  have hWprod : Wᵀ * G⁻¹ * W = c • (1 : Matrix B B ℝ) := by
    ext b₁ b₂
    have hent := congrFun (congrFun hW'prod (φ.symm b₁)) (φ.symm b₂)
    have hlhs : (W'ᵀ * G⁻¹ * W') (φ.symm b₁) (φ.symm b₂) = (Wᵀ * G⁻¹ * W) b₁ b₂ := by
      simp only [W', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        φ.apply_symm_apply]
    rw [hlhs] at hent
    simpa [Matrix.smul_apply, Matrix.one_apply, φ.symm.apply_eq_iff_eq] using hent
  have hG_perm : ∀ σ : Equiv.Perm V, ∀ E₁ E₂,
      G (permSetEquiv e σ E₁) (permSetEquiv e σ E₂) = G E₁ E₂ := by
    intro σ E₁ E₂
    dsimp only [G, W_all]
    rw [subsetBlockIncidence_mul_transpose_apply, subsetBlockIncidence_mul_transpose_apply]
    congr 1
    refine Finset.card_bij (fun (β : Finset V) _ ↦ β.map σ.symm.toEmbedding) ?_ ?_ ?_
    · intro β hβ
      rw [mem_filter, mem_powersetCard] at hβ ⊢
      refine ⟨⟨subset_univ _, by rw [card_map, hβ.1.2]⟩, ?_⟩
      have hsub : ((permSetEquiv e σ E₁).1 ∪ (permSetEquiv e σ E₂).1).map σ.symm.toEmbedding ⊆
          β.map σ.symm.toEmbedding := map_subset_map.mpr hβ.2
      have heqU : ((permSetEquiv e σ E₁).1 ∪ (permSetEquiv e σ E₂).1).map σ.symm.toEmbedding =
          E₁.1 ∪ E₂.1 := by
        ext x; simp [permSetEquiv_apply_val]
      rwa [heqU] at hsub
    · intro β₁ _ β₂ _ h
      exact map_injective σ.symm.toEmbedding h
    · intro γ hγ
      rw [mem_filter, mem_powersetCard] at hγ
      refine ⟨γ.map σ.toEmbedding, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩,
        ?_⟩
      · rw [card_map, hγ.1.2]
      · have heqU : (permSetEquiv e σ E₁).1 ∪ (permSetEquiv e σ E₂).1 =
            (E₁.1 ∪ E₂.1).map σ.toEmbedding := by
          ext x; simp [permSetEquiv_apply_val]
        rw [heqU]
        exact map_subset_map.mpr hγ.2
      · ext x; simp
  have hGinv_perm := inv_perm_invariant hG_unit hG_perm
  let g : Fin (e + 1) → ℝ := fun m ↦
    if h : ∃ p : {E : Finset V // #E = e} × {E : Finset V // #E = e}, #(p.1.1 ∩ p.2.1) = m.1
    then G⁻¹ h.choose.1 h.choose.2
    else 0
  have hg_eq (E₁ E₂ : {E : Finset V // #E = e}) :
      G⁻¹ E₁ E₂ = g ⟨#(E₁.1 ∩ E₂.1),
        Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans E₁.2.le)⟩ := by
    have hex : ∃ p : {E : Finset V // #E = e} × {E : Finset V // #E = e},
        #(p.1.1 ∩ p.2.1) = #(E₁.1 ∩ E₂.1) := ⟨(E₁, E₂), rfl⟩
    obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_pair_eq hex.choose_spec
    calc
      G⁻¹ E₁ E₂ = G⁻¹ (permSetEquiv e σ hex.choose.1) (permSetEquiv e σ hex.choose.2) := by
        rw [hσ1, hσ2]
      _ = G⁻¹ hex.choose.1 hex.choose.2 := hGinv_perm σ hex.choose.1 hex.choose.2
      _ = g ⟨#(E₁.1 ∩ E₂.1),
            Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans E₁.2.le)⟩ := by
        dsimp [g]
        simp only [hex, ↓reduceDIte]
  let nodes : Fin (e + 1) → ℝ := fun j ↦ (j.1 : ℝ)
  have hnodes : Set.InjOn nodes (univ : Finset (Fin (e + 1))) :=
    fun i _ j _ h ↦ Fin.ext (Nat.cast_injective h)
  let Pg : Polynomial ℝ := Lagrange.interpolate univ nodes g
  have hPg_deg : Pg.natDegree ≤ e := by
    have hd := Lagrange.degree_interpolate_le g hnodes
    simp only [card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hd
    exact Polynomial.natDegree_le_of_degree_le hd
  obtain ⟨β, hβ⟩ := eval_nat_binom_expansion hPg_deg
  have hGinv_binom : G⁻¹ = interChooseMatrix V e β := by
    ext E₁ E₂
    have hm : #(E₁.1 ∩ E₂.1) < e + 1 :=
      Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans E₁.2.le)
    let m : Fin (e + 1) := ⟨#(E₁.1 ∩ E₂.1), hm⟩
    have heval := Lagrange.eval_interpolate_at_node g hnodes (mem_univ m)
    have hm_node : nodes m = (#(E₁.1 ∩ E₂.1) : ℝ) := rfl
    rw [hm_node, hβ (#(E₁.1 ∩ E₂.1))] at heval
    rw [hg_eq E₁ E₂, ← heval]
    rfl
  let Q : Polynomial ℝ :=
    ∑ r : Fin (e + 1),
      Polynomial.C (β r * ((k - r.1).choose (e - r.1) : ℝ) ^ 2) * binomPoly r.1
  have hQ_deg : Q.natDegree ≤ e := natDegree_binom_lincomb_le _
  have hQ_eval (b₁ b₂ : B) :
      Q.eval (#(b₁.1 ∩ b₂.1) : ℝ) = (Wᵀ * G⁻¹ * W) b₁ b₂ := by
    rw [hGinv_binom,
      transpose_subsetBlockIncidence_mul_interChoose_mul (fun _ h ↦ hB.card_block h) β b₁ b₂]
    simp [Q, Polynomial.eval_finsetSum, binomPoly_eval_nat]
  obtain ⟨b₀, hb₀⟩ := hBne
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hev := hQ_eval ⟨b₀, hb₀⟩ ⟨b₀, hb₀⟩
    rw [hQ0, Polynomial.eval_zero, hWprod] at hev
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hev
    exact hcpos.ne' hev.symm
  have hsub_roots : (intersectionSizes B).image (Nat.cast : ℕ → ℝ) ⊆ Q.roots.toFinset := by
    intro r hr
    rw [mem_image] at hr
    obtain ⟨m, hm, rfl⟩ := hr
    rw [mem_intersectionSizes] at hm
    obtain ⟨B₁, hB₁, B₂, hB₂, hne, rfl⟩ := hm
    have hbb : (⟨B₁, hB₁⟩ : B) ≠ ⟨B₂, hB₂⟩ := fun h ↦ hne (congrArg Subtype.val h)
    have hev := hQ_eval ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩
    rw [hWprod, Matrix.smul_apply, Matrix.one_apply_ne hbb, smul_zero] at hev
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def, hev]
  have hs_le_e : designDegree B ≤ e := by
    calc
      designDegree B = #(intersectionSizes B) := designDegree_def B
      _ = #((intersectionSizes B).image (Nat.cast : ℕ → ℝ)) :=
          (card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ #Q.roots.toFinset := card_le_card hsub_roots
      _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ e := hQ_deg
  have he_half : e ≤ v / 2 := by omega
  have hchoose_le : v.choose (designDegree B) ≤ v.choose e :=
    choose_le_choose_right_of_le_half hs_le_e he_half
  have hupper := delsarte_upper_bound hB.card_ground (fun _ h ↦ hB.card_block h)
  have hchoose_eq : v.choose (designDegree B) = v.choose e :=
    le_antisymm hchoose_le (heq ▸ hupper)
  have hdeg_eq : designDegree B = e := by
    by_contra hne
    have hlt : designDegree B < e := lt_of_le_of_ne hs_le_e hne
    exact (choose_lt_choose_right_of_le_half hlt he_half).ne hchoose_eq
  exact ⟨hdeg_eq, hdeg_eq ▸ heq⟩

/-- Equality in Delsarte's upper bound forces every `(2 * designDegree B)`-subset of `V` to be
contained in a constant number of blocks of `B`. -/
theorem delsarte_tight_upper_const {B : Finset (Finset V)} {v k : ℕ}
    (hV : Fintype.card V = v) (hk : ∀ β ∈ B, #β = k)
    (heq : #B = v.choose (designDegree B)) :
    ∃ c : ℕ, ∀ T : Finset V, #T = 2 * designDegree B → #(B.filter (T ⊆ ·)) = c := by
  let s := designDegree B
  let W := subsetBlockIncidence s B
  obtain ⟨S, hS_perm, hmat, hPne⟩ := upper_matrix_identity hV hk
  let c₀ : ℝ := (∏ x ∈ intersectionSizes B, (Polynomial.X - Polynomial.C (x : ℝ))).eval (k : ℝ)
  have hc₀ : c₀ ≠ 0 := hPne
  have hcard_eq : Fintype.card {Q : Finset V // #Q = s} = Fintype.card B := by
    rw [SimpleGraph.card_finset_card_eq, hV, Fintype.card_coe, heq]
  let φ : {Q : Finset V // #Q = s} ≃ B := Fintype.equivOfCardEq hcard_eq
  let W' : Matrix {Q : Finset V // #Q = s} {Q : Finset V // #Q = s} ℝ := W.submatrix id φ
  have hW'prod : W'ᵀ * S * W' = c₀ • (1 : Matrix _ _ ℝ) := by
    ext x y
    have hent := congrFun (congrFun hmat (φ x)) (φ y)
    have hlhs : (Wᵀ * S * W) (φ x) (φ y) = (W'ᵀ * S * W') x y := by
      simp only [W', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rw [hlhs] at hent
    dsimp only [c₀]
    simpa [Matrix.smul_apply, Matrix.one_apply, φ.apply_eq_iff_eq] using hent
  let L := c₀⁻¹ • (W'ᵀ * S)
  have hLW' : L * W' = 1 := by
    calc
      L * W' = c₀⁻¹ • (W'ᵀ * S * W') := by simp [L, Matrix.mul_assoc]
      _ = c₀⁻¹ • (c₀ • 1) := by rw [hW'prod]
      _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hc₀, one_smul]
  have hW'L : W' * L = 1 := mul_eq_one_comm.mp hLW'
  have hLtW't : Lᵀ * W'ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hW'L, Matrix.transpose_one]
  have hSR : S * (c₀⁻¹ • (W' * W'ᵀ)) = 1 := by
    calc
      S * (c₀⁻¹ • (W' * W'ᵀ))
          = 1 * S * (c₀⁻¹ • (W' * W'ᵀ)) := by rw [Matrix.one_mul]
      _ = (Lᵀ * W'ᵀ) * S * (c₀⁻¹ • (W' * W'ᵀ)) := by rw [hLtW't]
      _ = Lᵀ * (W'ᵀ * S * W') * (c₀⁻¹ • W'ᵀ) := by
            simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = Lᵀ * (c₀ • 1) * (c₀⁻¹ • W'ᵀ) := by rw [hW'prod]
      _ = (c₀⁻¹ * c₀) • (Lᵀ * W'ᵀ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
      _ = 1 := by rw [inv_mul_cancel₀ hc₀, one_smul, hLtW't]
  have hS_unit : IsUnit S :=
    ⟨⟨S, c₀⁻¹ • (W' * W'ᵀ), hSR, mul_eq_one_comm.mp hSR⟩, rfl⟩
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hSinv_eq : c₀⁻¹ • (W' * W'ᵀ) = S⁻¹ := by
    calc
      c₀⁻¹ • (W' * W'ᵀ) = 1 * (c₀⁻¹ • (W' * W'ᵀ)) := (Matrix.one_mul _).symm
      _ = (S⁻¹ * S) * (c₀⁻¹ • (W' * W'ᵀ)) := by rw [Matrix.nonsing_inv_mul S hS_det]
      _ = S⁻¹ * (S * (c₀⁻¹ • (W' * W'ᵀ))) := Matrix.mul_assoc _ _ _
      _ = S⁻¹ := by rw [hSR, Matrix.mul_one]
  have hWWt : W * Wᵀ = c₀ • S⁻¹ := by
    have hW'W't : W' * W'ᵀ = W * Wᵀ := by
      ext Q R
      simp only [W', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
      exact φ.sum_comp fun b ↦ W Q b * W R b
    rw [← hW'W't, ← hSinv_eq, smul_smul, mul_inv_cancel₀ hc₀, one_smul]
  have hSinv_perm := inv_perm_invariant hS_unit hS_perm
  have hconst : ∀ T₁ T₂ : Finset V, #T₁ = 2 * s → #T₂ = 2 * s →
      #(B.filter (T₁ ⊆ ·)) = #(B.filter (T₂ ⊆ ·)) := by
    intro T₁ T₂ hT₁ hT₂
    obtain ⟨Q₁, hQ₁sub, hQ₁card⟩ := exists_subset_card_eq (s := T₁) (by omega : s ≤ #T₁)
    obtain ⟨Q₂, hQ₂sub, hQ₂card⟩ := exists_subset_card_eq (s := T₂) (by omega : s ≤ #T₂)
    let R₁ := T₁ \ Q₁
    let R₂ := T₂ \ Q₂
    have hR₁card : #R₁ = s := by rw [card_sdiff_of_subset hQ₁sub, hT₁, hQ₁card]; omega
    have hR₂card : #R₂ = s := by rw [card_sdiff_of_subset hQ₂sub, hT₂, hQ₂card]; omega
    have hdisj₁ : Disjoint Q₁ R₁ := disjoint_sdiff_self_right
    have hdisj₂ : Disjoint Q₂ R₂ := disjoint_sdiff_self_right
    have hinter : #((⟨Q₁, hQ₁card⟩ : {Q : Finset V // #Q = s}).1 ∩ R₁) =
        #((⟨Q₂, hQ₂card⟩ : {Q : Finset V // #Q = s}).1 ∩ R₂) := by
      simp [Finset.disjoint_iff_inter_eq_empty.mp hdisj₁,
        Finset.disjoint_iff_inter_eq_empty.mp hdisj₂]
    obtain ⟨σ, hσQ, hσR⟩ := exists_perm_pair_eq (E₁ := ⟨Q₁, hQ₁card⟩) (E₂ := ⟨R₁, hR₁card⟩)
      (F₁ := ⟨Q₂, hQ₂card⟩) (F₂ := ⟨R₂, hR₂card⟩) hinter
    have hU₁ : Q₁ ∪ R₁ = T₁ := union_sdiff_of_subset hQ₁sub
    have hU₂ : Q₂ ∪ R₂ = T₂ := union_sdiff_of_subset hQ₂sub
    have hreal : (#(B.filter (T₁ ⊆ ·)) : ℝ) = (#(B.filter (T₂ ⊆ ·)) : ℝ) := by
      calc
        (#(B.filter (T₁ ⊆ ·)) : ℝ)
            = (#(B.filter (Q₁ ∪ R₁ ⊆ ·)) : ℝ) := by rw [hU₁]
        _ = (W * Wᵀ) ⟨Q₁, hQ₁card⟩ ⟨R₁, hR₁card⟩ :=
              (subsetBlockIncidence_mul_transpose_apply s B ⟨Q₁, hQ₁card⟩ ⟨R₁, hR₁card⟩).symm
        _ = c₀ * S⁻¹ ⟨Q₁, hQ₁card⟩ ⟨R₁, hR₁card⟩ := by rw [hWWt, Matrix.smul_apply, smul_eq_mul]
        _ = c₀ * S⁻¹ (permSetEquiv s σ ⟨Q₁, hQ₁card⟩) (permSetEquiv s σ ⟨R₁, hR₁card⟩) := by
              rw [hSinv_perm]
        _ = c₀ * S⁻¹ ⟨Q₂, hQ₂card⟩ ⟨R₂, hR₂card⟩ := by rw [hσQ, hσR]
        _ = (W * Wᵀ) ⟨Q₂, hQ₂card⟩ ⟨R₂, hR₂card⟩ := by rw [hWWt, Matrix.smul_apply, smul_eq_mul]
        _ = (#(B.filter (Q₂ ∪ R₂ ⊆ ·)) : ℝ) :=
              subsetBlockIncidence_mul_transpose_apply s B ⟨Q₂, hQ₂card⟩ ⟨R₂, hR₂card⟩
        _ = (#(B.filter (T₂ ⊆ ·)) : ℝ) := by rw [hU₂]
    exact_mod_cast hreal
  by_cases hex : ∃ T₀ : Finset V, #T₀ = 2 * s
  · obtain ⟨T₀, hT₀⟩ := hex
    exact ⟨#(B.filter (T₀ ⊆ ·)), fun T hT ↦ hconst T T₀ hT hT₀⟩
  · exact ⟨0, fun T hT ↦ False.elim (hex ⟨T, hT⟩)⟩

/-- Equality in Delsarte's upper bound with `2 * designDegree B ≤ k` implies `B` is a
`(2 * designDegree B)`-design. -/
theorem delsarte_tight_upper_imp_isTDesign {B : Finset (Finset V)} {v k : ℕ}
    (hV : Fintype.card V = v) (hk : ∀ β ∈ B, #β = k)
    (heq : #B = v.choose (designDegree B)) (h2s : 2 * designDegree B ≤ k) :
    ∃ l₂ : ℕ, B.IsTDesign (2 * designDegree B) v k l₂ := by
  have hBne : B.Nonempty := by
    by_contra hbot
    rw [not_nonempty_iff_eq_empty] at hbot
    subst hbot
    have hs0 : designDegree (∅ : Finset (Finset V)) = 0 := by
      simp [designDegree_def, intersectionSizes_def]
    rw [card_empty, hs0, Nat.choose_zero_right] at heq
    exact absurd heq (by decide)
  obtain ⟨β₀, hβ₀⟩ := hBne
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := exists_subset_card_eq (s := β₀) ((hk β₀ hβ₀).symm ▸ h2s)
  obtain ⟨c, hc⟩ := delsarte_tight_upper_const hV hk heq
  have hc_pos : 0 < c := by
    rw [← hc T₀ hT₀_card]
    exact card_pos.mpr ⟨β₀, mem_filter.mpr ⟨hβ₀, hT₀_sub⟩⟩
  exact ⟨c, Finset.isTDesign_iff.mpr ⟨hV, hc_pos, hk, hc⟩⟩

/-- **Delsarte's Theorem 1**: a uniform family `B` of `k`-subsets on `v` points of strength `t`
and degree `s = designDegree B` satisfying `k + t / 2 ≤ v` and `2 * s ≤ k` satisfies
`v.choose (t / 2) ≤ #B ≤ v.choose s`, with equality in one bound if and only if equality holds in
the other. -/
theorem theorem_one {B : Finset (Finset V)} {v k t : ℕ}
    (hstr : HasStrength B v k t) (hkv : k + t / 2 ≤ v)
    (h2s : 2 * designDegree B ≤ k) :
    v.choose (t / 2) ≤ #B ∧ #B ≤ v.choose (designDegree B) ∧
      (#B = v.choose (t / 2) ↔ #B = v.choose (designDegree B)) := by
  obtain ⟨htv, ⟨l, hB⟩, hmax⟩ := (hasStrength_def B v k t).mp hstr
  refine ⟨delsarte_lower_bound hB htv hkv,
    delsarte_upper_bound hB.card_ground (fun _ h ↦ hB.card_block h), ?_⟩
  constructor
  · intro heq
    exact (delsarte_tight_lower_imp_upper hB htv hkv heq).2
  · intro heq
    obtain ⟨l₂, hB₂⟩ := delsarte_tight_upper_imp_isTDesign
      hB.card_ground (fun _ h ↦ hB.card_block h) heq h2s
    have hle := hB.le_of_isTDesign htv
    have h2s_le_v : 2 * designDegree B ≤ v := h2s.trans hle.2
    have h2s_le_t : 2 * designDegree B ≤ t := by
      by_contra hgt
      push Not at hgt
      exact hmax (2 * designDegree B) hgt h2s_le_v ⟨l₂, hB₂⟩
    have hs_le_e : designDegree B ≤ t / 2 := by omega
    have he_half : t / 2 ≤ v / 2 := by
      have ht_le_k : t ≤ k := hle.1
      omega
    have hchoose_le : v.choose (designDegree B) ≤ v.choose (t / 2) :=
      choose_le_choose_right_of_le_half hs_le_e he_half
    have hlow := delsarte_lower_bound hB htv hkv
    omega

end TightnessAndTheoremOne

end Papers.arxiv_2101_01946
