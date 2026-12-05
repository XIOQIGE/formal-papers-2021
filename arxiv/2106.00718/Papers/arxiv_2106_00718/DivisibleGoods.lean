/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, Binghui Peng,
   "Public Goods Games in Directed Networks", arXiv:2106.00718,
   https://arxiv.org/abs/2106.00718. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00718.ThresholdEquivalence
public import CslibFrontier.GameTheory.Bimatrix.FNP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Divisible Summation Public Goods Games in Directed Networks (`arXiv:2106.00718`, Section 5.1)

This file formalizes Section 5.1 on divisible public goods games with summation utility (Sections
5.2–5.3 on best-shot and weakest-link utilities live in `DivisibleBestShot.lean`):

* Symmetrization of win-lose bimatrix games (**Lemma 5.2**).
* Reduction from symmetric `{-1, 0}` games to approximate pure Nash equilibria of divisible
  summation public goods games (**Lemma 5.3**).
* The combined polynomial-time `SearchReducible` reduction (**Theorem 5.1**).

## Main definitions

* `Papers.arxiv_2106_00718.IsApproxBimatrixWSNE`, `symmetrizeBimatrix`: approximate
  well-supported Nash equilibria and Lemke–Howson symmetrization for bimatrix games.
* `Papers.arxiv_2106_00718.winLoseWSNESearch`, `divisibleSumPureNESearch`,
  `winLoseToDivisibleGraph`: encoded search problems and polynomial-time reduction for Section 5.1.

## Main results

* `Papers.arxiv_2106_00718.symmetrizeBimatrix_wsne_to_winLose`: **Lemma 5.2**.
* `Papers.arxiv_2106_00718.divisibleSumPureNE_to_symBimatrix_wsne`: **Lemma 5.3**.
* `Papers.arxiv_2106_00718.winLoseWSNESearch_searchReducible_divisibleSumPureNESearch`:
  **Theorem 5.1**.

## References

* Christos Papadimitriou and Binghui Peng, *Public Goods Games in Directed Networks*,
  arXiv:2106.00718 (EC '21), Section 5.1.
-/

public section

namespace Papers.arxiv_2106_00718

open Cslib.Complexity Cslib.Complexity.Graph Cslib.GameTheory Matrix Turing.MultiTapeTM

private local instance instDecidableRelGraphToDigraphDG (G : Graph) :
    DecidableRel G.toDigraph.Adj :=
  graphDigraphDec G

/-! ### Section 5.1: Summation Utility — Lemmas 5.2, 5.3 & Theorem 5.1 -/

section Summation

/-- `ε`-well-supported approximate Nash equilibrium of a bimatrix game `G = (A, B)`. -/
@[expose] def IsApproxBimatrixWSNE {M N : Type*} [Fintype M] [Fintype N]
    (G : BimatrixGame M N) (ε : ℝ) (x : M → ℝ) (y : N → ℝ) : Prop :=
  IsMixedStrategy x ∧ IsMixedStrategy y ∧
  (∀ i i', 0 < x i → (G.A *ᵥ y) i' ≤ (G.A *ᵥ y) i + ε) ∧
  (∀ j j', 0 < y j → (G.Bᵀ *ᵥ x) j' ≤ (G.Bᵀ *ᵥ x) j + ε)

/-- `ε`-approximate (expected-utility) Nash equilibrium of a bimatrix game `G = (A, B)`. -/
@[expose] def IsApproxBimatrixNash {M N : Type*} [Fintype M] [Fintype N]
    (G : BimatrixGame M N) (ε : ℝ) (x : M → ℝ) (y : N → ℝ) : Prop :=
  IsMixedStrategy x ∧ IsMixedStrategy y ∧
  (∀ x', IsMixedStrategy x' → G.payoff₁ x' y ≤ G.payoff₁ x y + ε) ∧
  (∀ y', IsMixedStrategy y' → G.payoff₂ x y' ≤ G.payoff₂ x y + ε)

/-- Every `ε`-WSNE of a bimatrix game is an `ε`-approximate Nash equilibrium. -/
theorem IsApproxBimatrixWSNE.isApproxBimatrixNash {M N : Type*} [Fintype M] [Fintype N]
    {G : BimatrixGame M N} {ε : ℝ} {x : M → ℝ} {y : N → ℝ}
    (h : IsApproxBimatrixWSNE G ε x y) :
    IsApproxBimatrixNash G ε x y := by
  rcases h with ⟨hx, hy, h1, h2⟩
  refine ⟨hx, hy, fun x' hx' ↦ ?_, fun y' hy' ↦ ?_⟩
  · have hbound : ∀ i', (G.A *ᵥ y) i' ≤ G.payoff₁ x y + ε := fun i' ↦ by
      have hterm : ∀ i : M, x i * (G.A *ᵥ y) i' ≤ x i * ((G.A *ᵥ y) i + ε) := fun i ↦ by
        rcases eq_or_lt_of_le (hx.nonneg i) with h0 | hpos
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (h1 i i' hpos) (hx.nonneg i)
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      rw [← Finset.sum_mul, hx.sum_eq_one, one_mul] at hsum
      have hrhs : ∑ i : M, x i * ((G.A *ᵥ y) i + ε) = G.payoff₁ x y + ε := by
        rw [BimatrixGame.payoff₁_eq_dotProduct]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx.sum_eq_one, one_mul,
          dotProduct]
      linarith
    have hstep : ∑ i' : M, x' i' * (G.A *ᵥ y) i' ≤ ∑ i' : M, x' i' * (G.payoff₁ x y + ε) :=
      Finset.sum_le_sum fun i' _ ↦ mul_le_mul_of_nonneg_left (hbound i') (hx'.nonneg i')
    rw [← Finset.sum_mul, hx'.sum_eq_one, one_mul] at hstep
    rw [BimatrixGame.payoff₁_eq_dotProduct]
    exact hstep
  · have hpay₂ : ∀ z : N → ℝ, G.payoff₂ x z = z ⬝ᵥ (G.Bᵀ *ᵥ x) := fun z ↦ by
      rw [BimatrixGame.payoff₂_eq_dotProduct, Matrix.mulVec_transpose]
    rw [hpay₂ y', hpay₂ y]
    have hbound : ∀ j', (G.Bᵀ *ᵥ x) j' ≤ y ⬝ᵥ (G.Bᵀ *ᵥ x) + ε := fun j' ↦ by
      have hterm : ∀ j : N, y j * (G.Bᵀ *ᵥ x) j' ≤ y j * ((G.Bᵀ *ᵥ x) j + ε) := fun j ↦ by
        rcases eq_or_lt_of_le (hy.nonneg j) with h0 | hpos
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (h2 j j' hpos) (hy.nonneg j)
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
      rw [← Finset.sum_mul, hy.sum_eq_one, one_mul] at hsum
      have hrhs : ∑ j : N, y j * ((G.Bᵀ *ᵥ x) j + ε) = y ⬝ᵥ (G.Bᵀ *ᵥ x) + ε := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hy.sum_eq_one, one_mul,
          dotProduct]
      linarith
    have hstep : ∑ j' : N, y' j' * (G.Bᵀ *ᵥ x) j' ≤
        ∑ j' : N, y' j' * (y ⬝ᵥ (G.Bᵀ *ᵥ x) + ε) :=
      Finset.sum_le_sum fun j' _ ↦ mul_le_mul_of_nonneg_left (hbound j') (hy'.nonneg j')
    rw [← Finset.sum_mul, hy'.sum_eq_one, one_mul] at hstep
    exact hstep

/-- Shifted win-lose matrix with entries in `{-1, 0}` (`main.tex:787`). -/
@[expose] def IsWinLoseNegMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, M i j = -1 ∨ M i j = 0

/-- Every column of `R` contains at least one `0` entry (`main.tex:788`). -/
@[expose] def HasZeroPerCol {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j : Fin n, ∃ i : Fin n, R i j = 0

/-- Every row of `C` contains at least one `0` entry (`main.tex:788`). -/
@[expose] def HasZeroPerRow {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i : Fin n, ∃ j : Fin n, C i j = 0

/-- Lemke–Howson symmetrization `(A, B)` of a win-lose game `(R, C)` (`main.tex:790-802`):
`A = [[-1, R], [Cᵀ, -1]]`, `B = [[-1, C], [Rᵀ, -1]]`, satisfying `A = Bᵀ`. -/
@[expose] def symmetrizeBimatrix {n : ℕ} (R C : Matrix (Fin n) (Fin n) ℝ) :
    BimatrixGame (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) :=
  { A := Matrix.fromBlocks (fun _ _ ↦ (-1 : ℝ)) R Cᵀ (fun _ _ ↦ (-1 : ℝ))
    B := Matrix.fromBlocks (fun _ _ ↦ (-1 : ℝ)) C Rᵀ (fun _ _ ↦ (-1 : ℝ)) }

theorem symmetrizeBimatrix_B_transpose {n : ℕ} (R C : Matrix (Fin n) (Fin n) ℝ) :
    (symmetrizeBimatrix R C).Bᵀ = (symmetrizeBimatrix R C).A := by
  ext (i | i) (j | j) <;>
    simp [symmetrizeBimatrix, Matrix.transpose_apply, Matrix.fromBlocks]

private theorem symA_mulVec_inl {n : ℕ} (R C : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    ((symmetrizeBimatrix R C).A *ᵥ z) (Sum.inl i) =
      -(∑ u : Fin n, z (Sum.inl u)) + (R *ᵥ (z ∘ Sum.inr)) i := by
  simp [symmetrizeBimatrix, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

private theorem symA_mulVec_inr {n : ℕ} (R C : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n ⊕ Fin n → ℝ) (j : Fin n) :
    ((symmetrizeBimatrix R C).A *ᵥ z) (Sum.inr j) =
      -(∑ v : Fin n, z (Sum.inr v)) + (Cᵀ *ᵥ (z ∘ Sum.inl)) j := by
  simp [symmetrizeBimatrix, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
  ring

private theorem sum_col_ge_one_sub_n {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsWinLoseNegMatrix M) (h0 : HasZeroPerCol M) (j : Fin n) :
    (1 : ℝ) - n ≤ ∑ i : Fin n, M i j := by
  obtain ⟨i₀, hi₀⟩ := h0 j
  have hge : ∀ i : Fin n, (if i = i₀ then (0 : ℝ) else -1) ≤ M i j := fun i ↦ by
    split_ifs with h
    · rw [h, hi₀]
    · rcases hM i j with h1 | h1 <;> linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hge i
  have heval : ∑ i : Fin n, (if i = i₀ then (0 : ℝ) else (-1 : ℝ)) = 1 - (n : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ ¬ i = i₀).card = n - 1 := by
      rw [show (Finset.univ.filter fun i : Fin n ↦ ¬ i = i₀) = Finset.univ.erase i₀ by
        ext x; simp [Finset.mem_erase]]
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hn1 : 1 ≤ n := by have := i₀.isLt; omega
    rw [hcard, Nat.cast_sub hn1]
    simp
  linarith

private theorem exists_mulVec_ge_avg {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) (c : ℝ)
    (hsum : (n : ℝ) * c ≤ ∑ i : Fin n, f i) :
    ∃ i : Fin n, c ≤ f i := by
  by_contra hall
  push Not at hall
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : ∑ i : Fin n, f i < ∑ _i : Fin n, c :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hall i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  linarith

/-- **Lemma 5.2 (`\label{lem:symmetric}`, `main.tex:804-841`)**:
For `n ≥ 1` and `0 ≤ ε < 1 / (2 * n)`, any symmetric `ε`-WSNE `z = (x, y)` of the symmetrized
win-lose game `(A, B)` has block masses `|x|, |y| ≥ 1 / (4 * n)` and yields a `(4 * n * ε)`-WSNE
`(x / |x|, y / |y|)` of `(R, C)`. -/
theorem symmetrizeBimatrix_wsne_to_winLose {n : ℕ} (hn : 1 ≤ n)
    {R C : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsWinLoseNegMatrix R) (hC : IsWinLoseNegMatrix C)
    (hR0 : HasZeroPerCol R) (hC0 : HasZeroPerRow C)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / (2 * (n : ℝ)))
    {z : Fin n ⊕ Fin n → ℝ}
    (hz : IsApproxBimatrixWSNE (symmetrizeBimatrix R C) ε z z) :
    let sx : ℝ := ∑ i : Fin n, z (Sum.inl i)
    let sy : ℝ := ∑ j : Fin n, z (Sum.inr j)
    (1 / (4 * (n : ℝ)) ≤ sx ∧ 1 / (4 * (n : ℝ)) ≤ sy) ∧
      IsApproxBimatrixWSNE ⟨R, C⟩ (4 * (n : ℝ) * ε)
        (fun i ↦ z (Sum.inl i) / sx) (fun j ↦ z (Sum.inr j) / sy) := by
  intro sx sy
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum_xy : sx + sy = 1 := by
    have h1 := hz.1.sum_eq_one
    rw [Fintype.sum_sum_type] at h1
    exact h1
  have hsx_nn : 0 ≤ sx := Finset.sum_nonneg fun i _ ↦ hz.1.nonneg (Sum.inl i)
  have hsy_nn : 0 ≤ sy := Finset.sum_nonneg fun j _ ↦ hz.1.nonneg (Sum.inr j)
  have hsy_le1 : sy ≤ 1 := by linarith
  have hsx_le1 : sx ≤ 1 := by linarith
  have hmass_x : 1 / (4 * (n : ℝ)) ≤ sx := by
    by_contra hlt
    push Not at hlt
    have hsy_gt : 1 - 1 / (4 * (n : ℝ)) < sy := by linarith
    have hsy_pos : 0 < sy := by
      have : 1 / (4 * (n : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      linarith
    have hex_j : ∃ j₀ : Fin n, 0 < z (Sum.inr j₀) := by
      by_contra hall; push Not at hall
      have : sy ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
      linarith
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hCT_nonpos : (Cᵀ *ᵥ (z ∘ Sum.inl)) j₀ ≤ 0 := by
      simp only [mulVec, dotProduct, Matrix.transpose_apply, Function.comp_apply]
      refine Finset.sum_nonpos fun i _ ↦
        mul_nonpos_of_nonpos_of_nonneg ?_ (hz.1.nonneg (Sum.inl i))
      rcases hC i j₀ with h1 | h1 <;> linarith
    have hpay_j₀ : ((symmetrizeBimatrix R C).A *ᵥ z) (Sum.inr j₀) < -1 + 1 / (4 * (n : ℝ)) := by
      rw [symA_mulVec_inr]; linarith
    have hsum_Ry : 1 - (n : ℝ) ≤ ∑ i : Fin n, (R *ᵥ (z ∘ Sum.inr)) i := by
      have hswap : ∑ i : Fin n, (R *ᵥ (z ∘ Sum.inr)) i =
          ∑ j : Fin n, z (Sum.inr j) * ∑ i : Fin n, R i j := by
        simp only [mulVec, dotProduct, Function.comp_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hswap]
      calc (1 : ℝ) - n
          ≤ sy * (1 - (n : ℝ)) := by
            have hn1 : (1 : ℝ) - n ≤ 0 := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            nlinarith
        _ = ∑ j : Fin n, z (Sum.inr j) * (1 - (n : ℝ)) := by rw [← Finset.sum_mul]
        _ ≤ ∑ j : Fin n, z (Sum.inr j) * ∑ i : Fin n, R i j :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (sum_col_ge_one_sub_n hR hR0 j) (hz.1.nonneg (Sum.inr j))
    have havg : (n : ℝ) * (-1 + 1 / (n : ℝ)) ≤ ∑ i : Fin n, (R *ᵥ (z ∘ Sum.inr)) i := by
      have heq : (n : ℝ) * (-1 + 1 / (n : ℝ)) = 1 - (n : ℝ) := by field_simp; ring
      linarith
    obtain ⟨i₁, hi₁⟩ := exists_mulVec_ge_avg hn _ _ havg
    have hpay_i₁ : -1 + 3 / (4 * (n : ℝ)) < ((symmetrizeBimatrix R C).A *ᵥ z) (Sum.inl i₁) := by
      rw [symA_mulVec_inl]
      have hfrac : 1 / (n : ℝ) - 1 / (4 * (n : ℝ)) = 3 / (4 * (n : ℝ)) := by field_simp; ring
      linarith
    have hws := hz.2.2.1 (Sum.inr j₀) (Sum.inl i₁) hj₀
    have hgap : 1 / (2 * (n : ℝ)) = 3 / (4 * (n : ℝ)) - 1 / (4 * (n : ℝ)) := by field_simp; ring
    linarith
  have hmass_y : 1 / (4 * (n : ℝ)) ≤ sy := by
    by_contra hlt
    push Not at hlt
    have hsx_gt : 1 - 1 / (4 * (n : ℝ)) < sx := by linarith
    have hsx_pos : 0 < sx := by
      have : 1 / (4 * (n : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      linarith
    have hex_i : ∃ i₀ : Fin n, 0 < z (Sum.inl i₀) := by
      by_contra hall; push Not at hall
      have : sx ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_i
    have hR_nonpos : (R *ᵥ (z ∘ Sum.inr)) i₀ ≤ 0 := by
      simp only [mulVec, dotProduct, Function.comp_apply]
      refine Finset.sum_nonpos fun j _ ↦
        mul_nonpos_of_nonpos_of_nonneg ?_ (hz.1.nonneg (Sum.inr j))
      rcases hR i₀ j with h1 | h1 <;> linarith
    have hpay_i₀ : ((symmetrizeBimatrix R C).A *ᵥ z) (Sum.inl i₀) < -1 + 1 / (4 * (n : ℝ)) := by
      rw [symA_mulVec_inl]; linarith
    have hCT_neg : IsWinLoseNegMatrix Cᵀ := fun i j ↦ hC j i
    have hCT_col : HasZeroPerCol Cᵀ := fun i ↦ hC0 i
    have hsum_CTx : 1 - (n : ℝ) ≤ ∑ j : Fin n, (Cᵀ *ᵥ (z ∘ Sum.inl)) j := by
      have hswap : ∑ j : Fin n, (Cᵀ *ᵥ (z ∘ Sum.inl)) j =
          ∑ i : Fin n, z (Sum.inl i) * ∑ j : Fin n, Cᵀ j i := by
        simp only [mulVec, dotProduct, Function.comp_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hswap]
      calc (1 : ℝ) - n
          ≤ sx * (1 - (n : ℝ)) := by
            have hn1 : (1 : ℝ) - n ≤ 0 := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            nlinarith
        _ = ∑ i : Fin n, z (Sum.inl i) * (1 - (n : ℝ)) := by rw [← Finset.sum_mul]
        _ ≤ ∑ i : Fin n, z (Sum.inl i) * ∑ j : Fin n, Cᵀ j i :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (sum_col_ge_one_sub_n hCT_neg hCT_col i)
                (hz.1.nonneg (Sum.inl i))
    have havg : (n : ℝ) * (-1 + 1 / (n : ℝ)) ≤ ∑ j : Fin n, (Cᵀ *ᵥ (z ∘ Sum.inl)) j := by
      have heq : (n : ℝ) * (-1 + 1 / (n : ℝ)) = 1 - (n : ℝ) := by field_simp; ring
      linarith
    obtain ⟨j₁, hj₁⟩ := exists_mulVec_ge_avg hn _ _ havg
    have hpay_j₁ : -1 + 3 / (4 * (n : ℝ)) < ((symmetrizeBimatrix R C).A *ᵥ z) (Sum.inr j₁) := by
      rw [symA_mulVec_inr]
      have hfrac : 1 / (n : ℝ) - 1 / (4 * (n : ℝ)) = 3 / (4 * (n : ℝ)) := by field_simp; ring
      linarith
    have hws := hz.2.2.1 (Sum.inl i₀) (Sum.inr j₁) hi₀
    have hgap : 1 / (2 * (n : ℝ)) = 3 / (4 * (n : ℝ)) - 1 / (4 * (n : ℝ)) := by field_simp; ring
    linarith
  have hsx_pos : 0 < sx := lt_of_lt_of_le (by positivity) hmass_x
  have hsy_pos : 0 < sy := lt_of_lt_of_le (by positivity) hmass_y
  refine ⟨⟨hmass_x, hmass_y⟩, ?_, ?_, ?_, ?_⟩
  · refine isMixedStrategy_iff.mpr ⟨fun i ↦ div_nonneg (hz.1.nonneg (Sum.inl i)) hsx_pos.le, ?_⟩
    rw [← Finset.sum_div, div_self hsx_pos.ne']
  · refine isMixedStrategy_iff.mpr ⟨fun j ↦ div_nonneg (hz.1.nonneg (Sum.inr j)) hsy_pos.le, ?_⟩
    rw [← Finset.sum_div, div_self hsy_pos.ne']
  · intro i i' hpos
    have hxi : 0 < z (Sum.inl i) := by
      by_contra hle; push Not at hle
      have : z (Sum.inl i) / sx ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hsx_pos.le
      linarith
    have hws := hz.2.2.1 (Sum.inl i) (Sum.inl i') hxi
    rw [symA_mulVec_inl, symA_mulVec_inl] at hws
    have hRdiff : (R *ᵥ (z ∘ Sum.inr)) i' ≤ (R *ᵥ (z ∘ Sum.inr)) i + ε := by linarith
    have hscale : ∀ k : Fin n, (R *ᵥ fun j ↦ z (Sum.inr j) / sy) k =
        (R *ᵥ (z ∘ Sum.inr)) k / sy := fun k ↦ by
      simp only [mulVec, dotProduct, Function.comp_apply, Finset.sum_div, mul_div_assoc]
    rw [hscale i', hscale i]
    have hdiv : (R *ᵥ (z ∘ Sum.inr)) i' / sy ≤ (R *ᵥ (z ∘ Sum.inr)) i / sy + ε / sy := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hRdiff hsy_pos.le
    have hε_bound : ε / sy ≤ 4 * (n : ℝ) * ε := by
      rw [div_le_iff₀ hsy_pos]
      have : 1 ≤ 4 * (n : ℝ) * sy := by
        have := mul_le_mul_of_nonneg_left hmass_y (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
        have h1 : 4 * (n : ℝ) * (1 / (4 * (n : ℝ))) = 1 := by field_simp
        linarith
      nlinarith
    linarith
  · intro j j' hpos
    have hyj : 0 < z (Sum.inr j) := by
      by_contra hle; push Not at hle
      have : z (Sum.inr j) / sy ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hsy_pos.le
      linarith
    have hws := hz.2.2.1 (Sum.inr j) (Sum.inr j') hyj
    rw [symA_mulVec_inr, symA_mulVec_inr] at hws
    have hCdiff : (Cᵀ *ᵥ (z ∘ Sum.inl)) j' ≤ (Cᵀ *ᵥ (z ∘ Sum.inl)) j + ε := by linarith
    have hscale : ∀ k : Fin n, (Cᵀ *ᵥ fun i ↦ z (Sum.inl i) / sx) k =
        (Cᵀ *ᵥ (z ∘ Sum.inl)) k / sx := fun k ↦ by
      simp only [mulVec, dotProduct, Function.comp_apply, Finset.sum_div, mul_div_assoc]
    rw [hscale j', hscale j]
    have hdiv : (Cᵀ *ᵥ (z ∘ Sum.inl)) j' / sx ≤ (Cᵀ *ᵥ (z ∘ Sum.inl)) j / sx + ε / sx := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hCdiff hsx_pos.le
    have hε_bound : ε / sx ≤ 4 * (n : ℝ) * ε := by
      rw [div_le_iff₀ hsx_pos]
      have : 1 ≤ 4 * (n : ℝ) * sx := by
        have := mul_le_mul_of_nonneg_left hmass_x (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
        have h1 : 4 * (n : ℝ) * (1 / (4 * (n : ℝ))) = 1 := by field_simp
        linarith
      nlinarith
    linarith

/-- **Lemma 5.3 (`\label{lem:pure-ppad}`, `main.tex:843-874`)**:
For `A ∈ {-1, 0}^{m×m}` (`m ≥ 2`) with `-1` diagonal and digraph `E = -Aᵀ - I`
(`G.Adj j i ↔ j ≠ i ∧ A i j = -1`), any `ε`-approximate divisible summation pure NE `s` with
`0 ≤ ε ≤ 1 / (3 * (m + 1))` yields `s' = max (s - ε) 0` with `∑ s' ≥ 1 - (m + 1) * ε ≥ 2/3` such
that `s' / ∑ s'` is a symmetric `(3 * m * ε)`-WSNE of `(A, Aᵀ)`. -/
theorem divisibleSumPureNE_to_symBimatrix_wsne {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ Fintype.card V)
    {A : Matrix V V ℝ} (hA : ∀ i j, A i j = -1 ∨ A i j = 0) (hdiag : ∀ i, A i i = -1)
    {G : Digraph V} [DecidableRel G.Adj]
    (hG : ∀ j i, G.Adj j i ↔ j ≠ i ∧ A i j = -1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : (Fintype.card V + 1 : ℝ) * ε ≤ 1 / 3)
    {s : V → ℝ} (hs : IsApproxDivisibleSumPureNE G ε s) :
    let s' : V → ℝ := fun i ↦ max (s i - ε) 0
    let S : ℝ := ∑ i : V, s' i
    (1 - (Fintype.card V + 1 : ℝ) * ε ≤ S ∧ 0 < S) ∧
      IsApproxBimatrixWSNE ⟨A, Aᵀ⟩ (3 * (Fintype.card V : ℝ) * ε)
        (fun i ↦ s' i / S) (fun i ↦ s' i / S) := by
  intro s' S
  have hnegA : ∀ (v : V → ℝ) (i : V), -(A *ᵥ v) i = v i + inNeighborSum G v i := by
    intro v i
    simp only [mulVec, dotProduct, ← Finset.sum_neg_distrib, ← neg_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, neg_neg, one_mul]
    congr 1
    rw [inNeighborSum_eq_sum]
    have hfilt : inNeighbors G i = Finset.univ.filter fun j ↦ j ≠ i ∧ G.Adj j i := by
      ext j; simp [mem_inNeighbors]
    rw [hfilt, Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hi_self : (if i ≠ i ∧ G.Adj i i then v i else 0) = 0 := by simp
    rw [hi_self, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    split_ifs with hadj
    · have hA1 : A i j = -1 := ((hG j i).mp hadj.2).2
      rw [hA1, neg_neg, one_mul]
    · rcases hA i j with h1 | h0
      · exact absurd ⟨hji, (hG j i).mpr ⟨hji, h1⟩⟩ hadj
      · rw [h0, neg_zero, zero_mul]
  have hlow_s : ∀ i : V, 1 - ε ≤ -(A *ᵥ s) i := by
    intro i
    rw [hnegA s i]
    have hbd := abs_le.mp (hs.2 i)
    rw [divisibleSumBestResponse_eq_max] at hbd
    rcases le_or_gt (inNeighborSum G s i) 1 with hle | hgt
    · rw [max_eq_left (by linarith)] at hbd; linarith
    · linarith [hs.1 i]
  have hup_s : ∀ i : V, ε < s i → -(A *ᵥ s) i ≤ 1 + ε := by
    intro i hgt
    rw [hnegA s i]
    have hbd := abs_le.mp (hs.2 i)
    rw [divisibleSumBestResponse_eq_max] at hbd
    rcases le_or_gt (inNeighborSum G s i) 1 with hle | hgt1
    · rw [max_eq_left (by linarith)] at hbd; linarith
    · rw [max_eq_right (by linarith)] at hbd; linarith
  have hs'_le : ∀ j : V, s' j ≤ s j := fun j ↦ max_le (by linarith) (hs.1 j)
  have hs'_ge : ∀ j : V, s j - ε ≤ s' j := fun j ↦ le_max_left _ _
  have hs'_nn : ∀ j : V, 0 ≤ s' j := fun j ↦ le_max_right _ _
  have hnegA_diff : ∀ i : V,
      0 ≤ -(A *ᵥ s) i - -(A *ᵥ s') i ∧ -(A *ᵥ s) i - -(A *ᵥ s') i ≤ (Fintype.card V : ℝ) * ε := by
    intro i
    have heq : -(A *ᵥ s) i - -(A *ᵥ s') i = ∑ j : V, (-A i j) * (s j - s' j) := by
      simp only [mulVec, dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    constructor
    · refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (by linarith [hs'_le j])
      rcases hA i j with h1 | h0 <;> linarith
    · calc ∑ j : V, (-A i j) * (s j - s' j)
          ≤ ∑ _j : V, ε := Finset.sum_le_sum fun j _ ↦ by
            have hd : s j - s' j ≤ ε := by linarith [hs'_ge j]
            have hnn : 0 ≤ s j - s' j := by linarith [hs'_le j]
            rcases hA i j with h1 | h1 <;> rw [h1] <;> linarith
        _ = (Fintype.card V : ℝ) * ε := by simp
  have hA'_ub : ∀ i : V, (A *ᵥ s') i ≤ -1 + ((Fintype.card V : ℝ) + 1) * ε := by
    intro i
    have h1 := hlow_s i
    have h2 := (hnegA_diff i).2
    linarith
  have hA'_lb : ∀ i : V, 0 < s' i → -1 - ε ≤ (A *ᵥ s') i := by
    intro i hpos
    have hgt : ε < s i := by
      by_contra hle; push Not at hle
      have : s' i = 0 := max_eq_right (by linarith)
      linarith
    have h1 := hup_s i hgt
    have h2 := (hnegA_diff i).1
    linarith
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := hneV
  have hS_ge : 1 - (Fintype.card V + 1 : ℝ) * ε ≤ S := by
    have hle : -(A *ᵥ s') i₀ ≤ S := by
      simp only [S, mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hnn := hs'_nn j
      rcases hA i₀ j with h1 | h1 <;> rw [h1] <;> linarith
    linarith [hA'_ub i₀]
  have hS_ge23 : 2 / 3 ≤ S := by linarith
  have hS_pos : 0 < S := by linarith
  have hmix : IsMixedStrategy (fun i : V ↦ s' i / S) :=
    isMixedStrategy_iff.mpr ⟨fun i ↦ div_nonneg (hs'_nn i) hS_pos.le, by
      rw [← Finset.sum_div, div_self hS_pos.ne']⟩
  have hws_cond : ∀ i i' : V, 0 < s' i / S →
      (A *ᵥ fun j ↦ s' j / S) i' ≤ (A *ᵥ fun j ↦ s' j / S) i + 3 * (Fintype.card V : ℝ) * ε := by
    intro i i' hpos
    have hsi_pos : 0 < s' i := by
      by_contra hle; push Not at hle
      have : s' i / S ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hS_pos.le
      linarith
    have hscale : ∀ k : V, (A *ᵥ fun j ↦ s' j / S) k = (A *ᵥ s') k / S := fun k ↦ by
      simp only [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
    rw [hscale i', hscale i]
    have hgap : (A *ᵥ s') i' - (A *ᵥ s') i ≤ ((Fintype.card V : ℝ) + 2) * ε := by
      linarith [hA'_ub i', hA'_lb i hsi_pos]
    have hdiv : ((A *ᵥ s') i' - (A *ᵥ s') i) / S ≤ ((Fintype.card V : ℝ) + 2) * ε / S :=
      div_le_div_of_nonneg_right hgap hS_pos.le
    have hcoeff : ((Fintype.card V : ℝ) + 2) * ε / S ≤ 3 * (Fintype.card V : ℝ) * ε := by
      rw [div_le_iff₀ hS_pos]
      have hmR : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm
      have h1 : ((Fintype.card V : ℝ) + 2) ≤ 2 * (Fintype.card V : ℝ) := by linarith
      have h2 : 2 * (Fintype.card V : ℝ) ≤ 3 * (Fintype.card V : ℝ) * S := by nlinarith
      exact mul_le_mul_of_nonneg_right (le_trans h1 h2) hε0 |> fun h ↦ by linarith
    have hsub : (A *ᵥ s') i' / S - (A *ᵥ s') i / S = ((A *ᵥ s') i' - (A *ᵥ s') i) / S := by
      rw [sub_div]
    linarith
  refine ⟨⟨hS_ge, hS_pos⟩, hmix, hmix, hws_cond, ?_⟩
  simpa [Matrix.transpose_transpose] using hws_cond

/-- Valid `n × n` `{-1, 0}` win-lose bimatrix game code satisfying the Section 5.1 standing
assumptions (`main.tex:787-788`). -/
@[expose] def IsWinLoseNegCode (c : BimatrixCode) : Prop :=
  c.WellFormed ∧ c.rows = c.cols ∧ 1 ≤ c.rows ∧
  (∀ r ∈ c.matA, ∀ q ∈ r, q = -1 ∨ q = 0) ∧
  (∀ r ∈ c.matB, ∀ q ∈ r, q = -1 ∨ q = 0) ∧
  (∀ j : Fin c.cols, ∃ i : Fin c.rows, c.toMatA i j = 0) ∧
  (∀ i : Fin c.rows, ∃ j : Fin c.cols, c.toMatB i j = 0)

/-- Encoded search problem for `(1 / invEps n)`-WSNE of valid `n × n` win-lose bimatrix games. -/
@[expose] def winLoseWSNESearch (invEps : ℕ → ℕ) (c : BimatrixCode) (w : List Bool) : Prop :=
  IsWinLoseNegCode c →
    ∃ sp : StrategyPair, w = encWitness sp ∧
      sp.x.length = c.rows ∧ sp.y.length = c.cols ∧
      IsApproxBimatrixWSNE c.toGame (1 / (invEps c.rows : ℝ))
        (BimatrixCode.strategyVec sp.x) (BimatrixCode.strategyVec sp.y)

/-- Encoded search problem for `(1 / invEps |V|)`-approximate pure NE of the divisible summation
public goods game on `Graph`. -/
@[expose] def divisibleSumPureNESearch (invEps : ℕ → ℕ) (G : Graph) (w : List Bool) : Prop :=
  ∃ ss : List ℚ, w = encList encRat ss ∧ ss.length = G.distinctVertices.length ∧
    @IsApproxDivisibleSumPureNE _ _ _ G.toDigraph (graphDigraphDec G)
      (1 / (invEps G.distinctVertices.length : ℝ)) (profileOfRatList G ss)

/-- `divisibleSumPureNESearch invEps` is a total search problem whenever `∀ m, 1 ≤ invEps m`
(by Brouwer existence `exists_isDivisibleSumPureNash` + rational rounding). -/
theorem divisibleSumPureNESearch_isTotalSearch {invEps : ℕ → ℕ}
    (hinv : ∀ m, 1 ≤ invEps m) :
    IsTotalSearch (divisibleSumPureNESearch invEps) := by
  intro G
  obtain ⟨s, hs⟩ := exists_isDivisibleSumPureNash G.toDigraph
  let ε : ℝ := 1 / (invEps G.distinctVertices.length : ℝ)
  have hε0 : 0 < ε := by
    dsimp only [ε]
    have hpos : (0 : ℝ) < (invEps G.distinctVertices.length : ℝ) := by
      exact_mod_cast hinv G.distinctVertices.length
    exact div_pos one_pos hpos
  let δ : ℝ := ε / ((Fintype.card {v // v ∈ G.vertices} : ℝ) + 2)
  have hδ0 : 0 < δ := div_pos hε0 (by positivity)
  have hpick : ∀ v : {u // u ∈ G.vertices}, ∃ qv : ℚ,
      0 ≤ (qv : ℝ) ∧ |(qv : ℝ) - s v| ≤ δ := by
    intro v
    have hlt : max 0 (s v - δ) < s v + δ := max_lt (by linarith [hs.1 v]) (by linarith)
    obtain ⟨qv, hlo, hhi⟩ := exists_rat_btwn hlt
    exact ⟨qv, le_trans (le_max_left _ _) hlo.le,
      abs_le.mpr ⟨by linarith [le_max_right (0 : ℝ) (s v - δ)], by linarith⟩⟩
  choose q hq0 hqdist using hpick
  let ss : List ℚ := G.distinctVertices.map fun v ↦
    if hv : v ∈ G.vertices then q ⟨v, hv⟩ else 0
  refine ⟨encList encRat ss, ss, rfl, by simp [ss], ?_⟩
  have hprof : profileOfRatList G ss = fun v ↦ (q v : ℝ) :=
    profileOfRatList_map_distinctVertices G q
  rw [hprof]
  refine ⟨hq0, fun v ↦ ?_⟩
  have hsum_diff : |inNeighborSum G.toDigraph (fun u ↦ (q u : ℝ)) v -
      inNeighborSum G.toDigraph s v| ≤ (Fintype.card {u // u ∈ G.vertices} : ℝ) * δ := by
    rw [inNeighborSum_sub]
    calc |∑ u ∈ inNeighbors G.toDigraph v, ((q u : ℝ) - s u)|
        ≤ ∑ u ∈ inNeighbors G.toDigraph v, |(q u : ℝ) - s u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ inNeighbors G.toDigraph v, δ := Finset.sum_le_sum fun u _ ↦ hqdist u
      _ = ((inNeighbors G.toDigraph v).card : ℝ) * δ := by simp
      _ ≤ (Fintype.card {u // u ∈ G.vertices} : ℝ) * δ := by
          have hc : ((inNeighbors G.toDigraph v).card : ℝ) ≤
              (Fintype.card {u // u ∈ G.vertices} : ℝ) := by
            exact_mod_cast Finset.card_le_univ (inNeighbors G.toDigraph v)
          exact mul_le_mul_of_nonneg_right hc hδ0.le
  have hbr_diff : |divisibleSumBestResponse G.toDigraph (fun u ↦ (q u : ℝ)) v -
      divisibleSumBestResponse G.toDigraph s v| ≤ (Fintype.card {u // u ∈ G.vertices} : ℝ) * δ :=
    (abs_divisibleSumBestResponse_sub_le G.toDigraph _ _ v).trans hsum_diff
  have htri : |(q v : ℝ) - divisibleSumBestResponse G.toDigraph (fun u ↦ (q u : ℝ)) v| ≤
      |(q v : ℝ) - s v| +
        |divisibleSumBestResponse G.toDigraph (fun u ↦ (q u : ℝ)) v -
          divisibleSumBestResponse G.toDigraph s v| := by
    calc |(q v : ℝ) - divisibleSumBestResponse G.toDigraph (fun u ↦ (q u : ℝ)) v|
        ≤ |(q v : ℝ) - s v| +
            |s v - divisibleSumBestResponse G.toDigraph (fun u ↦ (q u : ℝ)) v| :=
          abs_sub_le _ _ _
      _ = |(q v : ℝ) - s v| +
            |divisibleSumBestResponse G.toDigraph (fun u ↦ (q u : ℝ)) v -
              divisibleSumBestResponse G.toDigraph s v| := by
          congr 1; rw [hs.2 v, abs_sub_comm]
  have htot : ((Fintype.card {u // u ∈ G.vertices} : ℝ) + 1) * δ ≤ ε := by
    dsimp only [δ]
    have hden : 0 < (Fintype.card {u // u ∈ G.vertices} : ℝ) + 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith
  linarith [hqdist v]

/-- Compiler from an `n × n` `{-1, 0}` win-lose game `c` to the `2n`-vertex digraph `E = -Aᵀ - I`
of Lemma 5.3 (`main.tex:843`). -/
@[expose] def winLoseToDivisibleGraph (c : BimatrixCode) : Graph :=
  let n := c.rows
  let diag1 := (List.range n).flatMap fun u ↦
    ((List.range n).filter (fun v ↦ u != v)).map fun v ↦ (u, v)
  let diag2 := (List.range n).flatMap fun u ↦
    ((List.range n).filter (fun v ↦ u != v)).map fun v ↦ (n + u, n + v)
  let crossR := (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦ (c.matA.getD i []).getD j 0 == -1).map fun j ↦ (n + j, i)
  let crossC := (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦ (c.matB.getD i []).getD j 0 == -1).map fun j ↦ (i, n + j)
  { vertices := List.range (2 * n)
    edges := diag1 ++ diag2 ++ crossR ++ crossC }

/-- Polynomial-time exact rational list sum via common denominator clearing. -/
def ratListSum (qs : List ℚ) : ℚ :=
  let D : ℤ := (qs.map fun q ↦ (q.den : ℤ)).prod
  Rat.divInt ((qs.map (BimatrixCode.scaledEntry D)).sum) D

theorem ratListSum_eq_sum (qs : List ℚ) : ratListSum qs = qs.sum := by
  unfold ratListSum
  let D : ℤ := (qs.map fun q ↦ (q.den : ℤ)).prod
  have hD_pos : 0 < D := by
    dsimp only [D]
    have hpos : ∀ l : List ℚ, 0 < (l.map fun q ↦ (q.den : ℤ)).prod := by
      intro l; induction l with
      | nil => norm_num
      | cons q l ih =>
        simp only [List.map_cons, List.prod_cons]
        exact mul_pos (Int.natCast_pos.mpr q.pos) ih
    exact hpos qs
  have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  have hdvd : ∀ q ∈ qs, (q.den : ℤ) ∣ D := fun q hq ↦
    List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)
  rw [Rat.divInt_eq_div]
  have hcast : ((qs.map (BimatrixCode.scaledEntry D)).sum : ℚ) = (D : ℚ) * qs.sum := by
    have hgen : ∀ l : List ℚ, (∀ q ∈ l, (q.den : ℤ) ∣ D) →
        ((l.map (BimatrixCode.scaledEntry D)).sum : ℚ) = (D : ℚ) * l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons q l ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add]
        rw [BimatrixCode.scaledEntry_cast (hl q (by simp)), ih fun r hr ↦ hl r (by simp [hr])]
    exact hgen qs hdvd
  rw [hcast, mul_div_cancel_left₀ _ hD_ne]

private theorem computableInPolyTime_ratListSum :
    ComputableInPolyTime ratListSum (encList encRat) encRat := by
  unfold ratListSum
  have hD : ComputableInPolyTime (fun qs : List ℚ ↦ (qs.map fun q ↦ (q.den : ℤ)).prod)
      (encList encRat) encIntBin := by fun_prop
  have hscaled : ComputableInPolyTime
      (fun qs : List ℚ ↦ qs.map (BimatrixCode.scaledEntry (qs.map fun q ↦ (q.den : ℤ)).prod))
      (encList encRat) (encList encIntBin) := by
    refine ComputableInPolyTime.mapWithInput ComputableInPolyTime.id' ?_
    exact BimatrixCode.scaledEntry_polytime (hD.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  have hsum : ComputableInPolyTime
      (fun qs : List ℚ ↦ (qs.map (BimatrixCode.scaledEntry (qs.map fun q ↦ (q.den : ℤ)).prod)).sum)
      (encList encRat) encIntBin := by
    have hs : ComputableInPolyTime (fun l : List ℤ ↦ l.sum) (encList encIntBin) encIntBin := by
      fun_prop
    exact hs.comp hscaled
  exact ComputableInPolyTime.rat_divInt' hsum hD

theorem computableInPolyTime_winLoseToDivisibleGraph :
    ComputableInPolyTime winLoseToDivisibleGraph encBimatrix encGraph := by
  unfold winLoseToDivisibleGraph
  have hrows : ComputableInPolyTime BimatrixCode.rows encBimatrix encUnary :=
    BimatrixCode.codeRows_polytime
  have h2rows : ComputableInPolyTime (fun c : BimatrixCode ↦ 2 * c.rows) encBimatrix encUnary := by
    have h2 : ComputableInPolyTime (fun _ : BimatrixCode ↦ (2 : ℕ)) encBimatrix encUnary :=
      ComputableInPolyTime.const 2
    exact ComputableInPolyTime.unary_mul.comp (h2.prod hrows)
  have hverts : ComputableInPolyTime (fun c : BimatrixCode ↦ List.range (2 * c.rows))
      encBimatrix (encList encNat) := RotationCertificate.range_binary' h2rows
  have hrngU : ComputableInPolyTime (fun c : BimatrixCode ↦ List.range c.rows)
      encBimatrix (encList encUnary) := ComputableInPolyTime.unary_range' hrows
  have hdiag1 : ComputableInPolyTime
      (fun c : BimatrixCode ↦ (List.range c.rows).flatMap fun u ↦
        ((List.range c.rows).filter (fun v ↦ u != v)).map fun v ↦ (u, v))
      encBimatrix (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrngU ?_
    have hfilt : ComputableInPolyTime
        (fun p : BimatrixCode × ℕ ↦ (List.range p.1.rows).filter fun v ↦ p.2 != v)
        (encPair encBimatrix encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrngU.comp (ComputableInPolyTime.fst _ _)) ?_
      have hu : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.1.2)
          (encPair (encPair encBimatrix encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hv : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.2)
          (encPair (encPair encBimatrix encUnary) encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have heq := ComputableInPolyTime.unary_beq hu hv
      exact (ComputableInPolyTime.bool_not.comp heq).of_enc_eq fun _ ↦
        congrArg encBool (by simp [bne])
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have huU : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.1.2)
        (encPair (encPair encBimatrix encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hvU : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.2)
        (encPair (encPair encBimatrix encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    exact (ComputableInPolyTime.unary_to_binary.comp huU).prod
      (ComputableInPolyTime.unary_to_binary.comp hvU)
  have hdiag2 : ComputableInPolyTime
      (fun c : BimatrixCode ↦ (List.range c.rows).flatMap fun u ↦
        ((List.range c.rows).filter (fun v ↦ u != v)).map fun v ↦ (c.rows + u, c.rows + v))
      encBimatrix (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrngU ?_
    have hfilt : ComputableInPolyTime
        (fun p : BimatrixCode × ℕ ↦ (List.range p.1.rows).filter fun v ↦ p.2 != v)
        (encPair encBimatrix encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrngU.comp (ComputableInPolyTime.fst _ _)) ?_
      have hu : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.1.2)
          (encPair (encPair encBimatrix encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hv : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.2)
          (encPair (encPair encBimatrix encUnary) encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have heq := ComputableInPolyTime.unary_beq hu hv
      exact (ComputableInPolyTime.bool_not.comp heq).of_enc_eq fun _ ↦
        congrArg encBool (by simp [bne])
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    let encY := encPair (encPair encBimatrix encUnary) encUnary
    have hn : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.1.1.rows) encY encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (hrows.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hu : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.1.2) encY encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hv : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.2) encY encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    exact (ComputableInPolyTime.binary_add' hn hu).prod (ComputableInPolyTime.binary_add' hn hv)
  have hcrossR : ComputableInPolyTime
      (fun c : BimatrixCode ↦ (List.range c.rows).flatMap fun i ↦
        ((List.range c.rows).filter fun j ↦ (c.matA.getD i []).getD j 0 == -1).map
          fun j ↦ (c.rows + j, i))
      encBimatrix (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrngU ?_
    have hfilt : ComputableInPolyTime
        (fun p : BimatrixCode × ℕ ↦
          (List.range p.1.rows).filter fun j ↦ (p.1.matA.getD p.2 []).getD j 0 == -1)
        (encPair encBimatrix encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrngU.comp (ComputableInPolyTime.fst _ _)) ?_
      have hmatA : ComputableInPolyTime
          (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.1.1.matA)
          (encPair (encPair encBimatrix encUnary) encUnary) (encList (encList encRat)) :=
        encBimatrix_matA_polyTime
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hi : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.1.2)
          (encPair (encPair encBimatrix encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hj : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.2)
          (encPair (encPair encBimatrix encUnary) encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hrow := ComputableInPolyTime.listGetDWithInput hmatA hi ([] : List ℚ)
      have hent := ComputableInPolyTime.listGetDWithInput hrow hj (0 : ℚ)
      exact ComputableInPolyTime.beq hent (ComputableInPolyTime.const (-1 : ℚ))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    let encY := encPair (encPair encBimatrix encUnary) encUnary
    have hn : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.1.1.rows) encY encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (hrows.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hi : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.1.2) encY encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hj : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.2) encY encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    exact (ComputableInPolyTime.binary_add' hn hj).prod hi
  have hcrossC : ComputableInPolyTime
      (fun c : BimatrixCode ↦ (List.range c.rows).flatMap fun i ↦
        ((List.range c.rows).filter fun j ↦ (c.matB.getD i []).getD j 0 == -1).map
          fun j ↦ (i, c.rows + j))
      encBimatrix (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrngU ?_
    have hfilt : ComputableInPolyTime
        (fun p : BimatrixCode × ℕ ↦
          (List.range p.1.rows).filter fun j ↦ (p.1.matB.getD p.2 []).getD j 0 == -1)
        (encPair encBimatrix encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrngU.comp (ComputableInPolyTime.fst _ _)) ?_
      have hmatB : ComputableInPolyTime
          (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.1.1.matB)
          (encPair (encPair encBimatrix encUnary) encUnary) (encList (encList encRat)) :=
        encBimatrix_matB_polyTime
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hi : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.1.2)
          (encPair (encPair encBimatrix encUnary) encUnary) encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hj : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.2)
          (encPair (encPair encBimatrix encUnary) encUnary) encUnary :=
        ComputableInPolyTime.snd _ _
      have hrow := ComputableInPolyTime.listGetDWithInput hmatB hi ([] : List ℚ)
      have hent := ComputableInPolyTime.listGetDWithInput hrow hj (0 : ℚ)
      exact ComputableInPolyTime.beq hent (ComputableInPolyTime.const (-1 : ℚ))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    let encY := encPair (encPair encBimatrix encUnary) encUnary
    have hn : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.1.1.rows) encY encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (hrows.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hi : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.1.2) encY encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hj : ComputableInPolyTime (fun y : (BimatrixCode × ℕ) × ℕ ↦ y.2) encY encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    exact hi.prod (ComputableInPolyTime.binary_add' hn hj)
  have hedges := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hdiag1 hdiag2) hcrossR)
    hcrossC
  exact encGraph_mk_polyTime hverts hedges

/-- **Theorem 5.1 (`\label{thm:ppad-pure}`, `main.tex:774-876`)**:
For any polynomial-time inverse-accuracy schedule `invEps : ℕ → ℕ` (`∀ n, 1 ≤ invEps n`), finding a
`(1 / invEps n)`-WSNE of an `n × n` `{-1, 0}` win-lose bimatrix game reduces in polynomial time
(`SearchReducible`) to finding a `(1 / invEpsG m)`-approximate pure NE of the divisible summation
public goods game with `invEpsG m = 6 * m^2 * invEps (m / 2) + 3 * m + 6`. -/
theorem winLoseWSNESearch_searchReducible_divisibleSumPureNESearch
    (invEps : ℕ → ℕ)
    (hinv_poly : ComputableInPolyTime invEps encUnary encNat)
    (hinv_pos : ∀ n, 1 ≤ invEps n) :
    let invEpsG : ℕ → ℕ := fun m ↦ 6 * m ^ 2 * invEps (m / 2) + 3 * m + 6
    SearchReducible encBimatrix encGraph (winLoseWSNESearch invEps)
      (divisibleSumPureNESearch invEpsG) := by
  intro invEpsG
  have hinvG_pos : ∀ m, 1 ≤ invEpsG m := fun m ↦ by dsimp only [invEpsG]; omega
  let epsRat : BimatrixCode → ℚ := fun c ↦
    1 / ((6 * (2 * c.rows) ^ 2 * invEps c.rows + 3 * (2 * c.rows) + 6 : ℕ) : ℚ)
  let rawShift : BimatrixCode × List Bool → List ℚ := fun x ↦
    let G := winLoseToDivisibleGraph x.1
    let ss := decodeRatList x.2
    let e := epsRat x.1
    (List.range (2 * x.1.rows)).map fun u ↦
      let q := ss.getD (G.distinctVertices.idxOf u) 0 - e
      if (0 : ℚ) ≤ q then q else 0
  let backMap : BimatrixCode × List Bool → List Bool := fun x ↦
    let s' := rawShift x
    let xs := s'.take x.1.rows
    let ys := s'.drop x.1.rows
    let sx := ratListSum xs
    let sy := ratListSum ys
    encWitness ⟨xs.map (· / sx), ys.map (· / sy)⟩
  have hback_poly : ComputableInPolyTime backMap (encPair encBimatrix encBits) encBits := by
    let encX := encPair encBimatrix encBits
    have hrows : ComputableInPolyTime (fun x : BimatrixCode × List Bool ↦ x.1.rows) encX encUnary :=
      BimatrixCode.codeRows_polytime.comp (ComputableInPolyTime.fst _ _)
    have hrowsB : ComputableInPolyTime (fun x : BimatrixCode × List Bool ↦ x.1.rows) encX encNat :=
      ComputableInPolyTime.unary_to_binary.comp hrows
    have h2rows : ComputableInPolyTime (fun x : BimatrixCode × List Bool ↦ 2 * x.1.rows)
        encX encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hrows)
    have h2rowsB : ComputableInPolyTime (fun x : BimatrixCode × List Bool ↦ 2 * x.1.rows)
        encX encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hrowsB
    have heps : ComputableInPolyTime (fun x : BimatrixCode × List Bool ↦ epsRat x.1)
        encX encRat := by
      have hsq := ComputableInPolyTime.binary_mul' h2rowsB h2rowsB
      have h6sq := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 6) hsq
      have hinv := hinv_poly.comp hrows
      have hm1 := ComputableInPolyTime.binary_mul' h6sq hinv
      have hm2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) h2rowsB
      have hdenN := ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' hm1 hm2) (ComputableInPolyTime.const 6)
      have hdenN' : ComputableInPolyTime
          (fun x : BimatrixCode × List Bool ↦
            6 * (2 * x.1.rows) ^ 2 * invEps x.1.rows + 3 * (2 * x.1.rows) + 6) encX encNat :=
        hdenN.of_enc_eq fun x ↦ congrArg encNat (by simp only [Function.comp_apply]; ring)
      have hdenQ := ComputableInPolyTime.rat_natCast.comp hdenN'
      exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hdenQ
    have hshift : ComputableInPolyTime rawShift encX (encList encRat) := by
      unfold rawShift
      have hrng := RotationCertificate.range_binary' h2rows
      refine ComputableInPolyTime.mapWithInput hrng ?_
      have hdv : ComputableInPolyTime
          (fun p : (BimatrixCode × List Bool) × ℕ ↦
            (winLoseToDivisibleGraph p.1.1).distinctVertices)
          (encPair encX encNat) (encList encNat) :=
        Graph.computableInPolyTime_distinctVertices.comp
          (computableInPolyTime_winLoseToDivisibleGraph.comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hidx := ComputableInPolyTime.idxOfWithInput hdv (ComputableInPolyTime.snd _ _)
      have hss : ComputableInPolyTime
          (fun p : (BimatrixCode × List Bool) × ℕ ↦ decodeRatList p.1.2)
          (encPair encX encNat) (encList encRat) :=
        computableInPolyTime_decodeRatList.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hget := ComputableInPolyTime.listGetDWithInput hss hidx (0 : ℚ)
      have hq := ComputableInPolyTime.rat_sub' hget (heps.comp (ComputableInPolyTime.fst _ _))
      have hcond := ComputableInPolyTime.rat_le' (ComputableInPolyTime.const 0) hq
      exact ComputableInPolyTime.ite_decide hcond hq (ComputableInPolyTime.const 0)
    have hxs : ComputableInPolyTime (fun x ↦ (rawShift x).take x.1.rows) encX (encList encRat) :=
      ComputableInPolyTime.listTakeWithInput hshift hrows
    have hys : ComputableInPolyTime (fun x ↦ (rawShift x).drop x.1.rows) encX (encList encRat) :=
      ComputableInPolyTime.listDropWithInput hshift hrows
    have hsx : ComputableInPolyTime (fun x ↦ ratListSum ((rawShift x).take x.1.rows)) encX encRat :=
      computableInPolyTime_ratListSum.comp hxs
    have hsy : ComputableInPolyTime (fun x ↦ ratListSum ((rawShift x).drop x.1.rows)) encX encRat :=
      computableInPolyTime_ratListSum.comp hys
    have hnx : ComputableInPolyTime
        (fun x ↦ ((rawShift x).take x.1.rows).map (· / ratListSum ((rawShift x).take x.1.rows)))
        encX (encList encRat) :=
      ComputableInPolyTime.mapWithInput hxs
        (ComputableInPolyTime.rat_div' (ComputableInPolyTime.snd _ _)
          (hsx.comp (ComputableInPolyTime.fst _ _)))
    have hny : ComputableInPolyTime
        (fun x ↦ ((rawShift x).drop x.1.rows).map (· / ratListSum ((rawShift x).drop x.1.rows)))
        encX (encList encRat) :=
      ComputableInPolyTime.mapWithInput hys
        (ComputableInPolyTime.rat_div' (ComputableInPolyTime.snd _ _)
          (hsy.comp (ComputableInPolyTime.fst _ _)))
    have hsp : ComputableInPolyTime
        (fun x ↦ (⟨((rawShift x).take x.1.rows).map (· / ratListSum ((rawShift x).take x.1.rows)),
          ((rawShift x).drop x.1.rows).map (· / ratListSum ((rawShift x).drop x.1.rows))⟩ :
            StrategyPair)) encX encWitness :=
      encWitness_mk_polyTime hnx hny
    exact hsp.of_enc_eq fun x ↦ by simp [backMap, encBits_apply]
  refine SearchReducible.of_isTotalSearch (divisibleSumPureNESearch_isTotalSearch hinvG_pos)
    computableInPolyTime_winLoseToDivisibleGraph hback_poly ?_
  intro c w hw hvalid
  rcases hw with ⟨ss, rfl, hlen_ss, hne⟩
  rcases hvalid with ⟨hwf, hsq, hn1, hA_wl, hB_wl, hA_col, hB_row⟩
  let n : ℕ := c.rows
  let G : Graph := winLoseToDivisibleGraph c
  have hdv_len : G.distinctVertices.length = 2 * n := by
    rw [Graph.length_distinctVertices]
    change (List.range (2 * n)).toFinset.card = 2 * n
    rw [List.toFinset_range, Finset.card_range]
  have hinv_eq : invEpsG G.distinctVertices.length =
      6 * (2 * n) ^ 2 * invEps n + 3 * (2 * n) + 6 := by
    dsimp only [invEpsG]; rw [hdv_len, Nat.mul_div_right n (by omega)]
  let εG : ℝ := 1 / (invEpsG G.distinctVertices.length : ℝ)
  have hεG_eq : (epsRat c : ℝ) = εG := by
    dsimp only [epsRat, εG]; rw [hinv_eq]; push_cast; rfl
  have hεG_pos : 0 < εG := by
    dsimp only [εG]
    have : (0 : ℝ) < (invEpsG G.distinctVertices.length : ℝ) := by exact_mod_cast hinvG_pos _
    exact div_pos one_pos this
  -- Bridge `{v // v ∈ G.vertices}` with `Fin n ⊕ Fin n`
  let toV : Fin n ⊕ Fin n → {v // v ∈ G.vertices} := fun
    | Sum.inl i => ⟨i.1, List.mem_range.mpr (by omega)⟩
    | Sum.inr j => ⟨n + j.1, List.mem_range.mpr (by omega)⟩
  let ofV : {v // v ∈ G.vertices} → Fin n ⊕ Fin n := fun v ↦
    if h : v.1 < n then Sum.inl ⟨v.1, h⟩
    else Sum.inr ⟨v.1 - n, by have hv := List.mem_range.mp v.2; omega⟩
  let hEqV : Fin n ⊕ Fin n ≃ {v // v ∈ G.vertices} :=
    { toFun := toV
      invFun := ofV
      left_inv := fun
        | Sum.inl i => by simp [toV, ofV, i.2]
        | Sum.inr j => by simp [toV, ofV, Nat.not_lt.mpr (Nat.le_add_right n j.1)]
      right_inv := fun ⟨v, hv⟩ ↦ by
        have hv' : v < 2 * n := List.mem_range.mp hv
        simp only [ofV]
        split_ifs with h
        · rfl
        · exact Subtype.ext (by dsimp only [toV]; omega) }
  let R : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ (c.toMatA i ⟨j.1, by omega⟩ : ℝ)
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ (c.toMatB i ⟨j.1, by omega⟩ : ℝ)
  have hR_ent : ∀ i j : Fin n,
      R i j = (((c.matA.getD i.1 []).getD j.1 0 : ℚ) : ℝ) := fun _ _ ↦ rfl
  have hC_ent : ∀ i j : Fin n,
      C i j = (((c.matB.getD i.1 []).getD j.1 0 : ℚ) : ℝ) := fun _ _ ↦ rfl
  have hR_wl : IsWinLoseNegMatrix R := fun i j ↦ by
    rw [hR_ent]
    have hi : i.1 < c.matA.length := i.2
    have hrow_mem : c.matA[i.1] ∈ c.matA := List.getElem_mem hi
    have hrow_len : c.matA[i.1].length = c.cols := hwf.2.2.2.1 _ hrow_mem
    have hj : j.1 < c.matA[i.1].length := by omega
    have hget : (c.matA.getD i.1 []).getD j.1 0 = c.matA[i.1][j.1] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    rw [hget]
    rcases hA_wl _ hrow_mem _ (List.getElem_mem hj) with h1 | h1 <;> simp [h1]
  have hC_wl : IsWinLoseNegMatrix C := fun i j ↦ by
    rw [hC_ent]
    have hi : i.1 < c.matB.length := by have := hwf.2.2.1; exact lt_of_lt_of_eq i.2 this.symm
    have hrow_mem : c.matB[i.1] ∈ c.matB := List.getElem_mem hi
    have hrow_len : c.matB[i.1].length = c.cols := hwf.2.2.2.2 _ hrow_mem
    have hj : j.1 < c.matB[i.1].length := by omega
    have hget : (c.matB.getD i.1 []).getD j.1 0 = c.matB[i.1][j.1] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    rw [hget]
    rcases hB_wl _ hrow_mem _ (List.getElem_mem hj) with h1 | h1 <;> simp [h1]
  have hR0 : HasZeroPerCol R := fun j ↦ by
    obtain ⟨i, hi⟩ := hA_col ⟨j.1, by omega⟩
    exact ⟨i, by dsimp only [R]; rw [hi]; norm_num⟩
  have hC0 : HasZeroPerRow C := fun i ↦ by
    obtain ⟨j, hj⟩ := hB_row i
    exact ⟨⟨j.1, by omega⟩, by dsimp only [C]; rw [hj]; norm_num⟩
  -- Transfer the divisible summation pure NE along `hEqV` to `Fin n ⊕ Fin n`
  let Gsum : Digraph (Fin n ⊕ Fin n) := { Adj := fun u v ↦ G.toDigraph.Adj (toV u) (toV v) }
  let : DecidableRel Gsum.Adj := fun u v ↦ graphDigraphDec G (toV u) (toV v)
  have htoV_inj : Function.Injective toV := hEqV.injective
  have hGsum_adj : ∀ u v : Fin n ⊕ Fin n,
      Gsum.Adj u v ↔ u ≠ v ∧ (symmetrizeBimatrix R C).A v u = -1 := by
    intro u v
    dsimp only [Gsum, Graph.toDigraph]
    simp only [G, winLoseToDivisibleGraph, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_range, bne_iff_ne, beq_iff_eq, Prod.mk.injEq]
    cases u with
    | inl i =>
      cases v with
      | inl i' =>
        simp only [toV, symmetrizeBimatrix, Matrix.fromBlocks, Matrix.of_apply,
          Sum.elim_inl, and_true]
        constructor
        · rintro (((⟨a, ha, b, ⟨hb, hab⟩, h1, h2⟩ | ⟨a, _, b, _, h1, _⟩) |
            ⟨a, _, b, _, h1, _⟩) | ⟨a, _, b, _, _, h2⟩)
          · intro heq; have : i.1 = i'.1 := by injection heq with h; exact congrArg Fin.val h
            omega
          · omega
          · omega
          · omega
        · intro huv
          have hii' : i.1 ≠ i'.1 := fun h ↦ huv (congrArg Sum.inl (Fin.ext h))
          exact Or.inl (Or.inl (Or.inl ⟨i.1, i.2, i'.1, ⟨i'.2, hii'⟩, rfl, rfl⟩))
      | inr j =>
        simp only [toV, symmetrizeBimatrix, Matrix.fromBlocks, Matrix.of_apply,
          Sum.elim_inr, Sum.elim_inl, Matrix.transpose_apply, hC_ent, ne_eq, reduceCtorEq,
          not_false_eq_true, true_and]
        constructor
        · rintro (((⟨a, ha, b, ⟨hb, _⟩, h1, h2⟩ | ⟨a, _, b, _, h1, _⟩) |
            ⟨a, _, b, _, h1, _⟩) | ⟨a, ha, b, ⟨hb, heq⟩, h1, h2⟩)
          · omega
          · omega
          · omega
          · have hai : a = i.1 := h1
            have hbj : b = j.1 := by omega
            subst hai hbj; rw [heq]; norm_num
        · intro heq
          have hq : (c.matB.getD i.1 []).getD j.1 0 = -1 := by
            rw [← Rat.cast_one (α := ℝ), ← Rat.cast_neg] at heq
            exact Rat.cast_injective heq
          exact Or.inr ⟨i.1, i.2, j.1, ⟨j.2, hq⟩, rfl, rfl⟩
    | inr j =>
      cases v with
      | inl i =>
        simp only [toV, symmetrizeBimatrix, Matrix.fromBlocks, Matrix.of_apply,
          Sum.elim_inl, Sum.elim_inr, hR_ent, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        constructor
        · rintro (((⟨a, ha, _, _, h1, _⟩ | ⟨a, _, b, _, _, h2⟩) |
            ⟨a, ha, b, ⟨hb, heq⟩, h1, h2⟩) | ⟨a, ha, _, _, h1, _⟩)
          · omega
          · omega
          · have hai : a = i.1 := h2
            have hbj : b = j.1 := by omega
            subst hai hbj; rw [heq]; norm_num
          · omega
        · intro heq
          have hq : (c.matA.getD i.1 []).getD j.1 0 = -1 := by
            rw [← Rat.cast_one (α := ℝ), ← Rat.cast_neg] at heq
            exact Rat.cast_injective heq
          exact Or.inl (Or.inr ⟨i.1, i.2, j.1, ⟨j.2, hq⟩, rfl, rfl⟩)
      | inr j' =>
        simp only [toV, symmetrizeBimatrix, Matrix.fromBlocks, Matrix.of_apply,
          Sum.elim_inr, and_true]
        constructor
        · rintro (((⟨a, ha, b, _, h1, _⟩ | ⟨a, ha, b, ⟨hb, hab⟩, h1, h2⟩) |
            ⟨a, _, b, _, _, h2⟩) | ⟨a, ha, b, _, h1, _⟩)
          · omega
          · intro heq; have : j.1 = j'.1 := by injection heq with h; exact congrArg Fin.val h
            omega
          · omega
          · omega
        · intro huv
          have hjj' : j.1 ≠ j'.1 := fun h ↦ huv (congrArg Sum.inr (Fin.ext h))
          exact Or.inl (Or.inl (Or.inr ⟨j.1, j.2, j'.1, ⟨j'.2, hjj'⟩, rfl, rfl⟩))
  let sV : Fin n ⊕ Fin n → ℝ := fun u ↦ profileOfRatList G ss (toV u)
  have hsum_eq : ∀ u : Fin n ⊕ Fin n,
      inNeighborSum Gsum sV u = inNeighborSum G.toDigraph (profileOfRatList G ss) (toV u) := by
    intro u
    rw [inNeighborSum_eq_sum, inNeighborSum_eq_sum]
    refine Finset.sum_bij (fun a _ ↦ toV a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [mem_inNeighbors] at ha ⊢
      exact ⟨htoV_inj.ne ha.1, ha.2⟩
    · intro a₁ _ a₂ _ h; exact htoV_inj h
    · intro b hb
      rw [mem_inNeighbors] at hb
      have hrb : toV (ofV b) = b := hEqV.right_inv b
      refine ⟨ofV b, ?_, hrb⟩
      rw [mem_inNeighbors]
      refine ⟨fun h ↦ hb.1 (by rw [← hrb, h]), ?_⟩
      change G.toDigraph.Adj (toV (ofV b)) (toV u)
      rw [hrb]; exact hb.2
    · intro _ _; rfl
  have hsV_ne : IsApproxDivisibleSumPureNE Gsum εG sV := by
    refine ⟨fun u ↦ hne.1 (toV u), fun u ↦ ?_⟩
    have h1 := hne.2 (toV u)
    rw [divisibleSumBestResponse_eq_max] at h1 ⊢
    rw [hsum_eq u]
    exact h1
  have hA_wl_sym : ∀ u v : Fin n ⊕ Fin n,
      (symmetrizeBimatrix R C).A u v = -1 ∨ (symmetrizeBimatrix R C).A u v = 0 := by
    rintro (i | j) (i' | j')
    · exact Or.inl rfl
    · exact hR_wl i j'
    · exact hC_wl i' j
    · exact Or.inl rfl
  have hA_diag_sym : ∀ u : Fin n ⊕ Fin n, (symmetrizeBimatrix R C).A u u = -1 := by
    rintro (i | j) <;> rfl
  have hcard_sum : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; omega
  have hεG_le : (Fintype.card (Fin n ⊕ Fin n) + 1 : ℝ) * εG ≤ 1 / 3 := by
    rw [hcard_sum]
    dsimp only [εG]
    rw [hinv_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (1 : ℝ) ≤ (invEps n : ℝ) := by exact_mod_cast hinv_pos n
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    push_cast
    nlinarith
  obtain ⟨⟨_, hS_pos⟩, hsym_wsne⟩ :=
    divisibleSumPureNE_to_symBimatrix_wsne (by rw [hcard_sum]; omega)
      hA_wl_sym hA_diag_sym hGsum_adj hεG_pos.le hεG_le hsV_ne
  have hsym_game_eq :
      (⟨(symmetrizeBimatrix R C).A, (symmetrizeBimatrix R C).Aᵀ⟩ :
        BimatrixGame (Fin n ⊕ Fin n) (Fin n ⊕ Fin n)) = symmetrizeBimatrix R C := by
    have hB : (symmetrizeBimatrix R C).Aᵀ = (symmetrizeBimatrix R C).B := by
      rw [← symmetrizeBimatrix_B_transpose, Matrix.transpose_transpose]
    rw [hB]
  rw [hsym_game_eq] at hsym_wsne
  have hε_sym_lt : 3 * (Fintype.card (Fin n ⊕ Fin n) : ℝ) * εG < 1 / (2 * (n : ℝ)) := by
    rw [hcard_sum]
    dsimp only [εG]
    rw [hinv_eq, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1 : ℝ) ≤ (invEps n : ℝ) := by exact_mod_cast hinv_pos n
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    push_cast
    nlinarith
  obtain ⟨⟨hmass_x, hmass_y⟩, hrc_wsne⟩ :=
    symmetrizeBimatrix_wsne_to_winLose hn1 hR_wl hC_wl hR0 hC0
      (by positivity) hε_sym_lt hsym_wsne
  -- Match the rational witness `backMap (c, encList encRat ss)` with the normalized real strategies
  let s'Q : List ℚ := rawShift (c, encList encRat ss)
  let xsQ : List ℚ := s'Q.take n
  let ysQ : List ℚ := s'Q.drop n
  let sxQ : ℚ := ratListSum xsQ
  let syQ : ℚ := ratListSum ysQ
  have hs'Q_len : s'Q.length = 2 * n := by simp [s'Q, rawShift, n]
  have hs'Q_get : ∀ (u : ℕ) (hu : u < 2 * n),
      (s'Q.getD u 0 : ℝ) = max (profileOfRatList G ss ⟨u, List.mem_range.mpr hu⟩ - εG) 0 := by
    intro u hu
    have hget : s'Q.getD u 0 =
        if (0 : ℚ) ≤ ss.getD (G.distinctVertices.idxOf u) 0 - epsRat c
        then ss.getD (G.distinctVertices.idxOf u) 0 - epsRat c else 0 := by
      simp [s'Q, rawShift, decodeRatList_encList, List.getD_eq_getElem?_getD, hu, G, n]
    rw [hget, profileOfRatList_eq_getD, ← hεG_eq]
    split_ifs with h
    · push_cast
      have hr : (0 : ℝ) ≤ (ss.getD (G.distinctVertices.idxOf u) 0 : ℝ) - (epsRat c : ℝ) := by
        simpa using (Rat.cast_nonneg (K := ℝ)).mpr h
      exact (max_eq_left hr).symm
    · push_cast
      have hr : (ss.getD (G.distinctVertices.idxOf u) 0 : ℝ) - (epsRat c : ℝ) ≤ 0 := by
        have hlt : ss.getD (G.distinctVertices.idxOf u) 0 - epsRat c < 0 := lt_of_not_ge h
        have := (Rat.cast_lt (K := ℝ)).mpr hlt
        simpa using this.le
      exact (max_eq_right hr).symm
  have hxs_len : xsQ.length = n := by simp [xsQ, hs'Q_len]; omega
  have hys_len : ysQ.length = n := by simp [ysQ, hs'Q_len]; omega
  have hsx_cast : (sxQ : ℝ) = ∑ i : Fin n, max (sV (Sum.inl i) - εG) 0 := by
    dsimp only [sxQ]; rw [ratListSum_eq_sum]
    have hsum_fin : (xsQ.sum : ℝ) = ∑ i : Fin n, (xsQ.getD i.1 0 : ℝ) := by
      have : xsQ.sum = ∑ i : Fin n, xsQ.getD i.1 0 := by
        rw [← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp [hxs_len]) fun i hi1 hi2 ↦ ?_
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
      rw [this, Rat.cast_sum]
    rw [hsum_fin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hget : xsQ.getD i.1 0 = s'Q.getD i.1 0 := by
      simp [xsQ, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.2]
    rw [hget, hs'Q_get i.1 (by omega)]
  have hsy_cast : (syQ : ℝ) = ∑ j : Fin n, max (sV (Sum.inr j) - εG) 0 := by
    dsimp only [syQ]; rw [ratListSum_eq_sum]
    have hsum_fin : (ysQ.sum : ℝ) = ∑ j : Fin n, (ysQ.getD j.1 0 : ℝ) := by
      have : ysQ.sum = ∑ j : Fin n, ysQ.getD j.1 0 := by
        rw [← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp [hys_len]) fun j hj1 hj2 ↦ ?_
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
      rw [this, Rat.cast_sum]
    rw [hsum_fin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hget : ysQ.getD j.1 0 = s'Q.getD (n + j.1) 0 := by
      simp [ysQ, List.getD_eq_getElem?_getD]
    rw [hget, hs'Q_get (n + j.1) (by omega)]
  refine ⟨⟨xsQ.map (· / sxQ), ysQ.map (· / syQ)⟩, rfl, by simp [hxs_len, n],
    by simp [hys_len, n, hsq], ?_⟩
  -- Identify the normalized `strategyVec` with the normalized real strategies from Lemma 5.2
  have hS_ne : (∑ u : Fin n ⊕ Fin n, max (sV u - εG) 0) ≠ 0 := hS_pos.ne'
  have hx_vec : BimatrixCode.strategyVec (n := c.rows) (xsQ.map (· / sxQ)) =
      fun i ↦ (max (sV (Sum.inl i) - εG) 0 / ∑ u, max (sV u - εG) 0) /
        (∑ k, max (sV (Sum.inl k) - εG) 0 / ∑ u, max (sV u - εG) 0) := by
    funext i
    rw [BimatrixCode.strategyVec_apply]
    have hget : (xsQ.map (· / sxQ)).getD i.1 0 = s'Q.getD i.1 0 / sxQ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        show xsQ[i.1]? = s'Q[i.1]? from List.getElem?_take_of_lt i.2,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.1 < s'Q.length)]
      rfl
    rw [hget, Rat.cast_div, hs'Q_get i.1 (by omega), hsx_cast, ← Finset.sum_div,
      div_div_div_cancel_right₀ hS_ne]
  have hy_vec : ∀ j : Fin c.cols,
      BimatrixCode.strategyVec (n := c.cols) (ysQ.map (· / syQ)) j =
      (max (sV (Sum.inr ⟨j.1, by omega⟩) - εG) 0 / ∑ u, max (sV u - εG) 0) /
        (∑ k, max (sV (Sum.inr k) - εG) 0 / ∑ u, max (sV u - εG) 0) := by
    intro j
    rw [BimatrixCode.strategyVec_apply]
    have hj : j.1 < n := by omega
    have hget : (ysQ.map (· / syQ)).getD j.1 0 = s'Q.getD (n + j.1) 0 / syQ := by
      simp [ysQ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : n + j.1 < s'Q.length)]
    rw [hget, Rat.cast_div, hs'Q_get (n + j.1) (by omega), hsy_cast, ← Finset.sum_div,
      div_div_div_cancel_right₀ hS_ne]
  have hε_final : 4 * (n : ℝ) * (3 * (Fintype.card (Fin n ⊕ Fin n) : ℝ) * εG) ≤
      1 / (invEps n : ℝ) := by
    rw [hcard_sum]
    dsimp only [εG]
    rw [hinv_eq]
    have hpos1 : (0 : ℝ) < (6 * (2 * n) ^ 2 * invEps n + 3 * (2 * n) + 6 : ℕ) := by positivity
    have hpos2 : (0 : ℝ) < (invEps n : ℝ) := by exact_mod_cast hinv_pos n
    rw [show 4 * (n : ℝ) * (3 * ((2 * n : ℕ) : ℝ) *
        (1 / ((6 * (2 * n) ^ 2 * invEps n + 3 * (2 * n) + 6 : ℕ) : ℝ))) =
        (4 * (n : ℝ) * (3 * ((2 * n : ℕ) : ℝ))) /
        ((6 * (2 * n) ^ 2 * invEps n + 3 * (2 * n) + 6 : ℕ) : ℝ) by ring]
    rw [div_le_div_iff₀ hpos1 hpos2]
    push_cast
    nlinarith
  -- Transfer `hrc_wsne` from `⟨R, C⟩` (`Fin n × Fin n`) to `c.toGame` (`Fin c.rows × Fin c.cols`)
  have hmix_x : IsMixedStrategy (BimatrixCode.strategyVec (n := c.rows) (xsQ.map (· / sxQ))) := by
    rw [hx_vec]; exact hrc_wsne.1
  have hmix_y : IsMixedStrategy (BimatrixCode.strategyVec (n := c.cols) (ysQ.map (· / syQ))) := by
    refine isMixedStrategy_iff.mpr
      ⟨fun j ↦ by rw [hy_vec j]; exact hrc_wsne.2.1.nonneg ⟨j.1, by omega⟩, ?_⟩
    have heq : ∑ j : Fin c.cols, BimatrixCode.strategyVec (n := c.cols) (ysQ.map (· / syQ)) j =
        ∑ j : Fin n, (max (sV (Sum.inr j) - εG) 0 / ∑ u, max (sV u - εG) 0) /
          (∑ k, max (sV (Sum.inr k) - εG) 0 / ∑ u, max (sV u - εG) 0) := by
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by injection h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ ↦ hy_vec j)
    rw [heq]; exact hrc_wsne.2.1.sum_eq_one
  refine ⟨hmix_x, hmix_y, fun i i' hpos ↦ ?_, fun j j' hpos ↦ ?_⟩
  · rw [hx_vec] at hpos
    have h1 := hrc_wsne.2.2.1 i i' hpos
    have hmv : ∀ k : Fin c.rows,
        (c.toGame.A *ᵥ BimatrixCode.strategyVec (n := c.cols) (ysQ.map (· / syQ))) k =
          (R *ᵥ fun j ↦ (max (sV (Sum.inr j) - εG) 0 / ∑ u, max (sV u - εG) 0) /
            (∑ l, max (sV (Sum.inr l) - εG) 0 / ∑ u, max (sV u - εG) 0)) k := fun k ↦ by
      simp only [BimatrixCode.toGame, mulVec, dotProduct]
      refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by injection h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ ↦ by rw [hy_vec j]; rfl)
    rw [hmv i', hmv i]
    linarith
  · rw [hy_vec j] at hpos
    have h1 := hrc_wsne.2.2.2 ⟨j.1, by omega⟩ ⟨j'.1, by omega⟩ hpos
    have hmv : ∀ k : Fin c.cols,
        (c.toGame.Bᵀ *ᵥ BimatrixCode.strategyVec (n := c.rows) (xsQ.map (· / sxQ))) k =
          (Cᵀ *ᵥ fun i ↦ (max (sV (Sum.inl i) - εG) 0 / ∑ u, max (sV u - εG) 0) /
            (∑ l, max (sV (Sum.inl l) - εG) 0 / ∑ u, max (sV u - εG) 0))
            ⟨k.1, by omega⟩ := fun k ↦ by
      simp only [BimatrixCode.toGame, mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hx_vec]; rfl
    rw [hmv j', hmv j]
    linarith

end Summation

end Papers.arxiv_2106_00718
