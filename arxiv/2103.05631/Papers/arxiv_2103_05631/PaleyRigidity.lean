module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import PaperLib.LinearAlgebra.Matrix.Hadamard.Paley
public import Papers.arxiv_2103_05631.Rigidity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Rank
import Papers.arxiv_2103_05631.CyclicDFTRigidity

/-!
# Unconditional Complex Row–Column Rigidity Bounds for Paley–Hadamard Matrices

This module proves the Dvir–Liu (2020) and Babai–Kivva (2021) complex row–column rigidity upper
bound for all Paley Type I and Paley Type II Hadamard matrices (**Theorem 6.2** of
`arXiv:2103.05631`, `\label{thm:paley-hadamard-bound}`) unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

The proof combines:
1. **Exact spectral half-rank bound** (`rowColumnRigidity_paleyTypeI_half_le_one`,
   `rowColumnRigidity_paleyTypeII_half_le_one`): for every Paley Type I or Type II matrix of order
   `d`, a quadratic minimal polynomial over `ℂ` yields $R_{\mathbb{C}}^{rc}(H, \lfloor d/2 \rfloor)
   \le 1$.
2. **Exact order-`4` bound** (`rowColumnRigidity_paleyTypeI_card_three_one`): every 3-element field
   is ring-isomorphic to `ZMod 3`, where $R_{\mathbb{C}}^{rc}(H_{\mathrm{I}}(\mathbb{F}_3), 1)
   \le 1$.
3. **Multiplicative cyclic reduction** (`rowColumnRigidity_paleyTypeI_le_dft_sq`,
   `rowColumnRigidity_paleyTypeII_le_dft_sq`): using a generator of the cyclic group `Fˣ`, the
   quadratic-character core $\chi(x - y) = \chi(x)\chi(1 - y x^{-1})$ reduces both Paley Type I and
   Type II matrices to `dftMatrix (|F| - 1)` up to rank `≤ 4` borders and sparse diagonal terms.
4. **Universal row–column zeroing and cyclic DFT rigidity** (`rowColumnRigidity_le_card_sub_half`,
   `rowColumnRigidity_dftMatrix_of_large_log`): covering all 5 regimes of `(d, ε)` uniformly for
   every `ε > 0` and every finite field `F : Type u`.

## Main results

* `dvirLiu_babaiKivva_paleyHadamard_rowColumnRigidity`: unconditional universe-polymorphic proof of
  the Dvir–Liu / Babai–Kivva complex row–column rigidity upper bound for all Paley Type I and
  Paley Type II Hadamard matrices.
-/

public section

namespace Papers.arxiv_2103_05631

open PaperLib
open scoped BigOperators Kronecker Matrix

/-! ### 1. Exact spectral half-rank bounds (`R^{rc}(H, d / 2) ≤ 1`) -/

section SpectralHalfRank

private lemma ringChar_ne_two_of_card_odd_paley {F : Type*} [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) : ringChar F ≠ 2 := by
  intro h2
  have htwo : (2 : F) = 0 := by
    simpa [h2] using (ringChar.Nat.cast_ringChar (R := F))
  have hord : addOrderOf (1 : F) = 2 := by
    refine addOrderOf_eq_prime (p := 2) ?_ one_ne_zero
    simpa [two_nsmul] using htwo
  have hdvd : 2 ∣ Fintype.card F := hord ▸ addOrderOf_dvd_card (x := (1 : F))
  omega

private lemma maxRowColSupport_smul_one_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) : maxRowColSupport (c • (1 : Matrix n n ℂ)) ≤ 1 := by
  have heq : c • (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ : n ↦ c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [heq]
  exact PaperLib.Matrix.isMonomialMatrix_diagonal (fun _ : n ↦ c)

/-- Exact spectral half-rank bound for Paley Type I Hadamard matrices (`|F| % 4 = 3`,
`d = |F| + 1`): $R_{\mathbb{C}}^{rc}(H_{\mathrm{I}}(F), \lfloor d / 2 \rfloor) \le 1$. -/
private lemma rowColumnRigidity_paleyTypeI_half_le_one {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F % 4 = 3) :
    rowColumnRigidity ((PaperLib.Matrix.paleyTypeIBorderMatrix F).map (Int.castRingHom ℂ))
      ((Fintype.card F + 1) / 2) ≤ 1 := by
  classical
  set H : Matrix (Option F) (Option F) ℂ :=
    (PaperLib.Matrix.paleyTypeIBorderMatrix F).map (Int.castRingHom ℂ)
  let eDiag : Option F → ℂ := fun i ↦ match i with | none => -1 | some _ => 1
  let E : Matrix (Option F) (Option F) ℂ := Matrix.diagonal eDiag
  set H' : Matrix (Option F) (Option F) ℂ := E * H
  have hE_sq : E * E = 1 := by
    ext i j
    simp only [E, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; cases i <;> simp [eDiag]
    · simp [hij]
  have hE_tr : Eᵀ = E := Matrix.diagonal_transpose eDiag
  have hH_conj : Hᴴ = Hᵀ := by
    ext i j; simp [H, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hH_had := PaperLib.Matrix.isHadamard_map_intCast (R := ℂ)
    (PaperLib.Matrix.isHadamard_paleyTypeIBorderMatrix F hF)
  have hH_mul : H * Hᵀ = ((Fintype.card F + 1 : ℕ) : ℂ) • (1 : Matrix (Option F) (Option F) ℂ) := by
    rw [← hH_conj]
    have h := hH_had.mul_conjTranspose
    rw [Fintype.card_option] at h
    exact h
  have hH'_mul : H' * H'ᵀ = ((Fintype.card F + 1 : ℕ) : ℂ) • 1 := by
    dsimp only [H']
    rw [Matrix.transpose_mul, hE_tr, Matrix.mul_assoc, ← Matrix.mul_assoc H, hH_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hE_sq]
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_card_odd_paley (by omega)
  have hneg1 : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one hchar, ZMod.χ₄_nat_three_mod_four hF]
  have hskew : (H' + 1)ᵀ = -(H' + 1) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
      H', E, Matrix.diagonal_mul, H, Matrix.map_apply, eq_intCast]
    cases i with
    | none =>
      cases j with
      | none => simp [eDiag]
      | some y => simp [eDiag]
    | some x =>
      cases j with
      | none => simp [eDiag]
      | some y =>
        simp only [eDiag, one_mul, Option.some.injEq]
        by_cases hxy : x = y
        · subst hxy; simp
        · have hyx : y ≠ x := Ne.symm hxy
          rw [ite_eq_right hyx, ite_eq_right hxy, add_zero, add_zero,
            PaperLib.Matrix.paleyTypeIBorderMatrix_some_of_ne F hyx,
            PaperLib.Matrix.paleyTypeIBorderMatrix_some_of_ne F hxy]
          have hsub : y - x = (-1) * (x - y) := by ring
          rw [hsub, map_mul, hneg1, neg_one_mul]
          push_cast; ring
  have hH'_tr : H'ᵀ = -H' - (2 : ℂ) • 1 := by
    have h1 : H'ᵀ + 1 = -H' - 1 := by
      have := hskew
      rw [Matrix.transpose_add, Matrix.transpose_one, neg_add] at this
      simpa [sub_eq_add_neg] using this
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at hij ⊢
    linear_combination hij
  have hsq : (H' + 1) * (H' + 1) =
    -((Fintype.card F : ℂ) • (1 : Matrix (Option F) (Option F) ℂ)) := by
    have h1 : H' * (-H' - (2 : ℂ) • 1) = ((Fintype.card F + 1 : ℕ) : ℂ) • 1 := by
      rw [← hH'_tr]; exact hH'_mul
    have h2 : H' * H' + (2 : ℂ) • H' = -(((Fintype.card F + 1 : ℕ) : ℂ) • 1) := by
      rw [Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one] at h1
      ext i j
      have hij := congrFun (congrFun h1 i) j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, smul_eq_mul] at hij ⊢
      linear_combination -hij
    have h3 : (H' + 1) * (H' + 1) = H' * H' + (2 : ℂ) • H' + 1 := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, two_smul]
      abel
    rw [h3, h2]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_one]
    by_cases hij : i = j <;> simp [hij]
  set s : ℂ := Complex.I * (Real.sqrt (Fintype.card F : ℝ) : ℂ)
  have hs2 : s * s = -(Fintype.card F : ℂ) := by
    dsimp only [s]
    have hrt : ((Real.sqrt (Fintype.card F : ℝ) : ℂ) * (Real.sqrt (Fintype.card F : ℝ) : ℂ)) =
        (Fintype.card F : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    calc Complex.I * (Real.sqrt (Fintype.card F : ℝ) : ℂ) *
            (Complex.I * (Real.sqrt (Fintype.card F : ℝ) : ℂ))
        = (Complex.I * Complex.I) *
            ((Real.sqrt (Fintype.card F : ℝ) : ℂ) * (Real.sqrt (Fintype.card F : ℝ) : ℂ)) := by ring
      _ = (-1) * (Fintype.card F : ℂ) := by rw [Complex.I_mul_I, hrt]
      _ = -(Fintype.card F : ℂ) := by ring
  have hmul0 : ((H' + 1) - s • 1) * ((H' + 1) + s • 1) = 0 := by
    have hgen : ∀ A : Matrix (Option F) (Option F) ℂ,
        (A - s • 1) * (A + s • 1) = A * A - (s * s) • 1 := fun A ↦ by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
        smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      ring
    rw [hgen (H' + 1), hsq, hs2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  have hrk_sum : ((H' + 1) - s • 1).rank + ((H' + 1) + s • 1).rank ≤ Fintype.card F + 1 := by
    simpa [Fintype.card_option] using Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul0
  have hH'_rc : rowColumnRigidity H' ((Fintype.card F + 1) / 2) ≤ 1 := by
    by_cases h1 : ((H' + 1) - s • 1).rank ≤ (Fintype.card F + 1) / 2
    · have hsub : H' - (s - 1) • 1 = (H' + 1) - s • 1 := by
        ext i j; simp [sub_smul]; ring
      rw [← hsub] at h1
      exact (rowColumnRigidity_le_of_rank_le h1).trans (maxRowColSupport_smul_one_le_one (s - 1))
    · have h2 : ((H' + 1) + s • 1).rank ≤ (Fintype.card F + 1) / 2 := by omega
      have hsub : H' - (-s - 1) • 1 = (H' + 1) + s • 1 := by
        ext i j; simp [sub_smul]; ring
      rw [← hsub] at h2
      exact (rowColumnRigidity_le_of_rank_le h2).trans (maxRowColSupport_smul_one_le_one (-s - 1))
  have hHE : H = E * H' := by
    dsimp only [H']; rw [← Matrix.mul_assoc, hE_sq, Matrix.one_mul]
  rw [hHE]
  have hmono := PaperLib.Matrix.isMonomialMatrix_diagonal eDiag
  exact (rowColumnRigidity_mul_monomial_left hmono H' _).trans hH'_rc

/-- Exact spectral half-rank bound for Paley Type II Hadamard matrices (`|F| % 4 = 1`,
`d = 2 * (|F| + 1)`): $R_{\mathbb{C}}^{rc}(H_{\mathrm{II}}(F), \lfloor d / 2 \rfloor) \le 1$. -/
private lemma rowColumnRigidity_paleyTypeII_half_le_one {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F % 4 = 1) :
    rowColumnRigidity ((PaperLib.Matrix.paleyTypeIIBorderMatrix F).map (Int.castRingHom ℂ))
      ((2 * (Fintype.card F + 1)) / 2) ≤ 1 := by
  classical
  set H : Matrix (Option F × Fin 2) (Option F × Fin 2) ℂ :=
    (PaperLib.Matrix.paleyTypeIIBorderMatrix F).map (Int.castRingHom ℂ)
  set d : ℕ := 2 * (Fintype.card F + 1)
  have hcard : Fintype.card (Option F × Fin 2) = d := by
    simp [d, Fintype.card_option, Nat.mul_comm]
  have hH_sym : Hᵀ = H := by
    have h1 := PaperLib.Matrix.paleyTypeIIBorderMatrix_transpose F hF
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simpa [H, Matrix.transpose_apply] using congrArg (Int.castRingHom ℂ) hij
  have hH_conj : Hᴴ = H := by
    have h : Hᴴ = Hᵀ := by
      ext i j; simp [H, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    exact h.trans hH_sym
  have hH_had := PaperLib.Matrix.isHadamard_map_intCast (R := ℂ)
    (PaperLib.Matrix.isHadamard_paleyTypeIIBorderMatrix F hF)
  have hH_sq : H * H = (d : ℂ) • (1 : Matrix (Option F × Fin 2) (Option F × Fin 2) ℂ) := by
    have h := hH_had.mul_conjTranspose
    rw [hcard] at h
    change H * Hᴴ = (d : ℂ) • 1 at h
    rwa [hH_conj] at h
  set s : ℂ := (Real.sqrt (d : ℝ) : ℂ)
  have hs2 : s * s = (d : ℂ) := by
    dsimp only [s]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hmul0 : (H - s • 1) * (H + s • 1) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, hH_sq, hs2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  have hrk_sum : (H - s • 1).rank + (H + s • 1).rank ≤ d := by
    simpa [hcard] using Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul0
  by_cases h1 : (H - s • 1).rank ≤ d / 2
  · exact (rowColumnRigidity_le_of_rank_le h1).trans (maxRowColSupport_smul_one_le_one s)
  · have h2 : (H + s • 1).rank ≤ d / 2 := by omega
    have hsub : H - (-s) • 1 = H + s • 1 := by ext i j; simp [sub_eq_add_neg]
    rw [← hsub] at h2
    exact (rowColumnRigidity_le_of_rank_le h2).trans (maxRowColSupport_smul_one_le_one (-s))

end SpectralHalfRank

/-! ### 2. Exact order-`4` bound (`|F| = 3`) over arbitrary universe `u` -/

section OrderFour

private def paleyZMod3Perm' : Equiv.Perm (Option (ZMod 3)) where
  toFun
    | none => none
    | some 0 => some 2
    | some 1 => some 0
    | some 2 => some 1
  invFun
    | none => none
    | some 0 => some 1
    | some 1 => some 2
    | some 2 => some 0
  left_inv
    | none => rfl
    | some x => by fin_cases x <;> rfl
  right_inv
    | none => rfl
    | some x => by fin_cases x <;> rfl

private lemma rowColumnRigidity_paleyTypeI_zmod3_one_le :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    rowColumnRigidity ((PaperLib.Matrix.paleyTypeIBorderMatrix (ZMod 3)).map (Int.castRingHom ℂ))
      1 ≤ 1 := by
  have heq2 : (2 : ZMod 3) = -1 := by decide
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h0m1 : (0 : ZMod 3) - 1 = 2 := by decide
  have h1m2 : (1 : ZMod 3) - 2 = 2 := by decide
  have h2m0 : (2 : ZMod 3) - 0 = 2 := by decide
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  set H : Matrix (Option (ZMod 3)) (Option (ZMod 3)) ℂ :=
    (PaperLib.Matrix.paleyTypeIBorderMatrix (ZMod 3)).map (Int.castRingHom ℂ)
  let u : Option (ZMod 3) → ℂ
    | none => 1
    | some _ => -1
  let v : Option (ZMod 3) → ℂ
    | none => -1
    | some _ => 1
  let L : Matrix (Option (ZMod 3)) (Option (ZMod 3)) ℂ := Matrix.of fun i j ↦ u i * v j
  let Z : Matrix (Option (ZMod 3)) (Option (ZMod 3)) ℂ := H - L
  have hL_rk : (H - Z).rank ≤ 1 := by
    have hHZ : H - Z =
        Matrix.of (fun i (_ : Fin 1) ↦ u i) * Matrix.of (fun (_ : Fin 1) j ↦ v j) := by
      rw [sub_sub_cancel H L]
      ext i j; simp [L, Matrix.mul_apply]
    rw [hHZ]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 1))
  have h2 : quadraticChar (ZMod 3) 2 = -1 := by
    have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
    rw [heq2, quadraticChar_neg_one hchar, ZMod.card 3]
    exact ZMod.χ₄_nat_three_mod_four (by decide)
  have hZ_supp : ∀ i j : Option (ZMod 3), j ≠ paleyZMod3Perm' i → Z i j = 0 := by
    intro i j hij
    have hLij : L i j = u i * v j := rfl
    change H i j - L i j = 0
    rw [hLij]
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some y => simp [H, u, v]
    | some x =>
      cases j with
      | none => simp [H, u, v]
      | some y =>
        fin_cases x <;> fin_cases y
        · change ((PaperLib.Matrix.paleyTypeIBorderMatrix (ZMod 3) (some 0) (some 0) : ℤ) : ℂ) -
              (-1) * 1 = 0
          rw [PaperLib.Matrix.paleyTypeIBorderMatrix_some_self]; norm_num
        · change ((PaperLib.Matrix.paleyTypeIBorderMatrix (ZMod 3) (some 0) (some 1) : ℤ) : ℂ) -
              (-1) * 1 = 0
          rw [PaperLib.Matrix.paleyTypeIBorderMatrix_some_of_ne (ZMod 3) h01, h0m1, h2]
          norm_num
        · exact absurd rfl hij
        · exact absurd rfl hij
        · change ((PaperLib.Matrix.paleyTypeIBorderMatrix (ZMod 3) (some 1) (some 1) : ℤ) : ℂ) -
              (-1) * 1 = 0
          rw [PaperLib.Matrix.paleyTypeIBorderMatrix_some_self]; norm_num
        · change ((PaperLib.Matrix.paleyTypeIBorderMatrix (ZMod 3) (some 1) (some 2) : ℤ) : ℂ) -
              (-1) * 1 = 0
          rw [PaperLib.Matrix.paleyTypeIBorderMatrix_some_of_ne (ZMod 3) h12, h1m2, h2]
          norm_num
        · change ((PaperLib.Matrix.paleyTypeIBorderMatrix (ZMod 3) (some 2) (some 0) : ℤ) : ℂ) -
              (-1) * 1 = 0
          rw [PaperLib.Matrix.paleyTypeIBorderMatrix_some_of_ne (ZMod 3) h20, h2m0, h2]
          norm_num
        · exact absurd rfl hij
        · change ((PaperLib.Matrix.paleyTypeIBorderMatrix (ZMod 3) (some 2) (some 2) : ℤ) : ℂ) -
              (-1) * 1 = 0
          rw [PaperLib.Matrix.paleyTypeIBorderMatrix_some_self]; norm_num
  have hZ_mono : maxRowColSupport Z ≤ 1 := by
    refine maxRowColSupport_le_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [rowSupportCard_eq_card_filter]
      refine (Finset.card_le_card (t := {paleyZMod3Perm' i}) fun j hj ↦ ?_).trans (by simp)
      simp only [Finset.mem_singleton]
      by_contra hne
      exact (Finset.mem_filter.mp hj).2 (hZ_supp i j hne)
    · rw [colSupportCard_eq_card_filter]
      refine (Finset.card_le_card (t := {paleyZMod3Perm'.symm j}) fun i hi ↦ ?_).trans (by simp)
      simp only [Finset.mem_singleton]
      by_contra hne
      have hne' : j ≠ paleyZMod3Perm' i :=
        fun h ↦ hne (paleyZMod3Perm'.symm_apply_eq.mpr h).symm
      exact (Finset.mem_filter.mp hi).2 (hZ_supp i j hne')
  exact (rowColumnRigidity_le_of_rank_le hL_rk).trans hZ_mono

private lemma rowColumnRigidity_paleyTypeI_card_three_one {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 3) :
    rowColumnRigidity ((PaperLib.Matrix.paleyTypeIBorderMatrix F).map (Int.castRingHom ℂ)) 1 ≤
      1 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hord : addOrderOf (1 : F) = 3 := by
    have hdvd : addOrderOf (1 : F) ∣ 3 := hF ▸ addOrderOf_dvd_card (x := (1 : F))
    have hne1 : addOrderOf (1 : F) ≠ 1 := by
      intro h1
      have h0 := addOrderOf_nsmul_eq_zero (x := (1 : F))
      rw [h1, one_nsmul] at h0
      exact one_ne_zero h0
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
    · exact absurd h1 hne1
    · exact h3
  have hchar : CharP F 3 := ⟨fun n ↦ by
    rw [← nsmul_one, ← addOrderOf_dvd_iff_nsmul_eq_zero, hord]⟩
  let f : ZMod 3 →+* F := ZMod.castHom (dvd_refl 3) F
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by rw [ZMod.card 3, hF]⟩
  let e : ZMod 3 ≃+* F := RingEquiv.ofBijective f hbij
  have hchi : ∀ x : ZMod 3, quadraticChar F (e x) = quadraticChar (ZMod 3) x := by
    intro x
    rw [quadraticChar_apply, quadraticChar_apply]
    unfold quadraticCharFun
    have h0 : e x = 0 ↔ x = 0 := map_eq_zero_iff e e.injective
    have hsq : IsSquare (e x) ↔ IsSquare x := by
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨e.symm y, e.injective ?_⟩
        rw [map_mul, e.apply_symm_apply, hy]
      · rintro ⟨y, rfl⟩
        exact ⟨e y, map_mul e y y⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hex : e x ≠ 0 := mt h0.mp hx
      by_cases hs : IsSquare x
      · simp [hx, hex, hs, hsq.mpr hs]
      · simp [hx, hex, hs, mt hsq.mp hs]
  let eOpt : Option (ZMod 3) ≃ Option F := Equiv.optionCongr e.toEquiv
  have heOpt_none : eOpt.symm none = none := rfl
  have heOpt_some : ∀ x : F, eOpt.symm (some x) = some (e.symm x) := fun _ ↦ rfl
  have hreidx : Matrix.reindex eOpt eOpt
      ((PaperLib.Matrix.paleyTypeIBorderMatrix (ZMod 3)).map (Int.castRingHom ℂ)) =
      (PaperLib.Matrix.paleyTypeIBorderMatrix F).map (Int.castRingHom ℂ) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
    cases i with
    | none =>
      cases j <;> simp [heOpt_none, heOpt_some]
    | some x =>
      cases j with
      | none => simp [heOpt_none, heOpt_some]
      | some y =>
        rw [heOpt_some, heOpt_some, PaperLib.Matrix.paleyTypeIBorderMatrix_some_some,
          PaperLib.Matrix.paleyTypeIBorderMatrix_some_some]
        by_cases h : x = y
        · subst h; simp
        · have hne : e.symm x ≠ e.symm y := fun hc ↦ h (e.symm.injective hc)
          simp only [h, hne, ite_false]
          congr 1
          have hsub : x - y = e (e.symm x - e.symm y) := by
            rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
          rw [hsub, hchi]
  rw [← hreidx, rowColumnRigidity_reindex]
  exact rowColumnRigidity_paleyTypeI_zmod3_one_le

end OrderFour

/-! ### 3. Multiplicative cyclic reduction of Paley matrices to `dftMatrix (|F| - 1)` -/

section MultiplicativeReduction

private lemma rank_le_four_of_border_supported {F : Type*} [Field F] [Fintype F]
    (B : Matrix (Option F) (Option F) ℂ)
    (hB : ∀ i j : Option F, i ≠ none → i ≠ some 0 → j ≠ none → j ≠ some 0 → B i j = 0) :
    B.rank ≤ 4 := by
  classical
  let pRow : Option F → Prop := fun i ↦ i = none ∨ i = some 0
  let BRow : Matrix (Option F) (Option F) ℂ := Matrix.of fun i j ↦ if pRow i then B i j else 0
  let BCol : Matrix (Option F) (Option F) ℂ :=
    Matrix.of fun i j ↦ if ¬ pRow i ∧ pRow j then B i j else 0
  have hsum : B = BRow + BCol := by
    ext i j
    simp only [Matrix.add_apply, BRow, BCol, Matrix.of_apply]
    by_cases hi : pRow i
    · simp [hi]
    · by_cases hj : pRow j
      · simp [hi, hj]
      · simp only [hi, hj, and_false, ite_false, add_zero]
        dsimp only [pRow] at hi hj
        push Not at hi hj
        exact hB i j hi.1 hi.2 hj.1 hj.2
  have hRow_rk : BRow.rank ≤ 2 := by
    let U : Matrix (Option F) (Fin 2) ℂ := Matrix.of fun i t ↦
      if t = 0 then (if i = none then 1 else 0) else (if i = some 0 then 1 else 0)
    let V : Matrix (Fin 2) (Option F) ℂ := Matrix.of fun t j ↦
      if t = 0 then B none j else B (some 0) j
    have hfac : BRow = U * V := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [BRow, U, V, Matrix.of_apply, Fin.isValue, ite_true, one_ne_zero, ite_false, pRow]
      cases i with
      | none => simp
      | some x =>
        by_cases hx : x = 0
        · subst hx; simp
        · simp [hx]
    rw [hfac]
    exact (U.rank_mul_le_left V).trans (U.rank_le_card_width.trans_eq (Fintype.card_fin 2))
  have hCol_rk : BCol.rank ≤ 2 := by
    let U : Matrix (Option F) (Fin 2) ℂ := Matrix.of fun i t ↦
      if ¬ pRow i then (if t = 0 then B i none else B i (some 0)) else 0
    let V : Matrix (Fin 2) (Option F) ℂ := Matrix.of fun t j ↦
      if t = 0 then (if j = none then 1 else 0) else (if j = some 0 then 1 else 0)
    have hfac : BCol = U * V := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [BCol, U, V, Matrix.of_apply, Fin.isValue, ite_true, one_ne_zero, ite_false]
      by_cases hi : pRow i
      · simp [hi]
      · cases j with
        | none => simp [pRow, hi]
        | some y =>
          by_cases hy : y = 0
          · subst hy; simp [pRow, hi]
          · simp [pRow, hi, hy]
    rw [hfac]
    exact (U.rank_mul_le_left V).trans (U.rank_le_card_width.trans_eq (Fintype.card_fin 2))
  rw [hsum]
  exact (Matrix.rank_add_le BRow BCol).trans (Nat.add_le_add hRow_rk hCol_rk)

/-- Multiplicative reduction of `paleyConferenceMatrix F` over `ℂ` to `dftMatrix (|F| - 1)`:
$$R_{\mathbb{C}}^{rc}(S_{\mathbb{C}}(F), 2r +
  4) \le \left(R_{\mathbb{C}}^{rc}(F_{|F|-1}, r)\right)^2.$$ -/
private lemma rowColumnRigidity_paleyConference_le_dft_sq {F : Type*} [Field F] [Fintype F]
    [NeZero (Fintype.card F - 1)] (hodd : Fintype.card F % 2 = 1) (r : ℕ) :
    rowColumnRigidity ((PaperLib.Matrix.paleyConferenceMatrix F).map (Int.castRingHom ℂ))
      (2 * r + 4) ≤ (rowColumnRigidity (dftMatrix (Fintype.card F - 1)) r) ^ 2 := by
  classical
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq3 : 3 ≤ q := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hcard_u : Fintype.card Fˣ = q - 1 := Fintype.card_units F
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
  let fFun : ZMod (q - 1) → Option F := fun t ↦ some (g ^ t.val : Fˣ).val
  have hf_inj : Function.Injective fFun := by
    intro t₁ t₂ h
    have h1 : (g ^ t₁.val : Fˣ) = g ^ t₂.val := Units.ext (Option.some.inj h)
    have hmod : t₁.val ≡ t₂.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp h1
    rw [hord, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt t₁),
      Nat.mod_eq_of_lt (ZMod.val_lt t₂)] at hmod
    exact ZMod.val_injective (q - 1) hmod
  let fEmb : ZMod (q - 1) ↪ Option F := ⟨fFun, hf_inj⟩
  have hf_surj : ∀ x : F, x ≠ 0 → ∃ t : ZMod (q - 1), fEmb t = some x := by
    intro x hx
    let ux : Fˣ := Units.mk0 x hx
    obtain ⟨k, hk⟩ := hg ux
    set r₀ := (k % ((q - 1 : ℕ) : ℤ)).toNat
    have hr_lt : r₀ < q - 1 := by
      have hpos : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by omega
      have h1 := Int.emod_lt_of_pos k hpos
      have h2 := Int.emod_nonneg k hpos.ne'
      omega
    have hgr : g ^ r₀ = ux := by
      have hr_int : (r₀ : ℤ) = k % ((q - 1 : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
      rw [← zpow_natCast, hr_int, ← hk]
      have hmod : k % ((q - 1 : ℕ) : ℤ) ≡ k [ZMOD (orderOf g : ℤ)] := by
        rw [hord]; exact Int.mod_modEq k ((q - 1 : ℕ) : ℤ)
      exact zpow_eq_zpow_iff_modEq.mpr hmod
    refine ⟨(r₀ : ZMod (q - 1)), ?_⟩
    change some ((g ^ ((r₀ : ZMod (q - 1)).val) : Fˣ).val) = some x
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt, hgr]
    rfl
  let dχ : Option F → ℂ
    | none => 1
    | some x => (quadraticChar F x : ℂ)
  let Dχ : Matrix (Option F) (Option F) ℂ := Matrix.diagonal dχ
  let w : ZMod (q - 1) → ℂ := fun t ↦ (quadraticChar F (1 - (g⁻¹ ^ t.val : Fˣ).val) : ℂ)
  let Core : Matrix (Option F) (Option F) ℂ := Dχ * zeroPadMatrix fEmb fEmb (Matrix.circulant w)
  let S : Matrix (Option F) (Option F) ℂ :=
    (PaperLib.Matrix.paleyConferenceMatrix F).map (Int.castRingHom ℂ)
  let B : Matrix (Option F) (Option F) ℂ := S - Core
  have hB_supp : ∀ i j : Option F, i ≠ none → i ≠ some 0 → j ≠ none → j ≠ some 0 → B i j = 0 := by
    intro i j hi0 hiz hj0 hjz
    cases i with
    | none => exact absurd rfl hi0
    | some x =>
      cases j with
      | none => exact absurd rfl hj0
      | some y =>
        have hx : x ≠ 0 := fun h ↦ hiz (congrArg some h)
        have hy : y ≠ 0 := fun h ↦ hjz (congrArg some h)
        obtain ⟨u, hu⟩ := hf_surj x hx
        obtain ⟨v, hv⟩ := hf_surj y hy
        change S (some x) (some y) - Core (some x) (some y) = 0
        rw [← hu, ← hv]
        have hCore : Core (fEmb u) (fEmb v) =
            (quadraticChar F (g ^ u.val : Fˣ).val : ℂ) * w (u - v) := by
          simp only [Core, Dχ, Matrix.diagonal_mul, zeroPadMatrix_apply_emb, Matrix.circulant_apply]
          rfl
        have hS : S (fEmb u) (fEmb v) =
            (quadraticChar F ((g ^ u.val : Fˣ).val - (g ^ v.val : Fˣ).val) : ℂ) := by
          simp only [S, Matrix.map_apply, eq_intCast, fEmb, fFun, Function.Embedding.coeFn_mk,
            PaperLib.Matrix.paleyConferenceMatrix_some_some]
        rw [hCore, hS]
        dsimp only [w]
        have hpow_eq : (g ^ u.val : Fˣ) * (g⁻¹ ^ (u - v).val : Fˣ) = g ^ v.val := by
          have hmod : (u - v).val + v.val ≡ u.val [MOD orderOf g] := by
            rw [hord, ← ZMod.natCast_eq_natCast_iff]
            simp
          have hmul : g ^ (u - v).val * g ^ v.val = g ^ u.val := by
            rw [← pow_add]; exact pow_eq_pow_iff_modEq.mpr hmod
          calc (g ^ u.val) * (g⁻¹ ^ (u - v).val)
              = (g ^ (u - v).val * g ^ v.val) * (g⁻¹ ^ (u - v).val) := by rw [hmul]
            _ = g ^ v.val * (g ^ (u - v).val * (g ^ (u - v).val)⁻¹) := by
                rw [inv_pow]; group
            _ = g ^ v.val := by simp
        have hmul_val : ((g ^ u.val : Fˣ).val) * (1 - (g⁻¹ ^ (u - v).val : Fˣ).val) =
            (g ^ u.val : Fˣ).val - (g ^ v.val : Fˣ).val := by
          rw [mul_sub, mul_one, ← Units.val_mul, hpow_eq]
        rw [← Int.cast_mul, ← map_mul, hmul_val, sub_self]
  have hB_rk : B.rank ≤ 4 := rank_le_four_of_border_supported B hB_supp
  have hS_eq : S = Core + B := by simp [B]
  rw [show (PaperLib.Matrix.paleyConferenceMatrix F).map (Int.castRingHom ℂ) = S from rfl, hS_eq]
  refine (rowColumnRigidity_add_le Core B (2 * r) 4).trans ?_
  rw [rowColumnRigidity_eq_zero_of_rank_le hB_rk, add_zero]
  have hmono := PaperLib.Matrix.isMonomialMatrix_diagonal dχ
  refine (rowColumnRigidity_mul_monomial_left hmono _ _).trans ?_
  exact (rowColumnRigidity_zeroPadMatrix_le fEmb fEmb _ _).trans
    (rowColumnRigidity_circulant_le_dftMatrix_sq (q - 1) w r)

/-- Multiplicative reduction of `paleyTypeIBorderMatrix F` over `ℂ` to `dftMatrix (|F| - 1)`:
$$R_{\mathbb{C}}^{rc}(H_{\mathrm{I}}(F), 2r + 4) \le
  \left(R_{\mathbb{C}}^{rc}(F_{|F|-1}, r)\right)^2 + 1.$$ -/
private lemma rowColumnRigidity_paleyTypeI_le_dft_sq {F : Type*} [Field F] [Fintype F]
    [NeZero (Fintype.card F - 1)] (hodd : Fintype.card F % 2 = 1) (r : ℕ) :
    rowColumnRigidity ((PaperLib.Matrix.paleyTypeIBorderMatrix F).map (Int.castRingHom ℂ))
      (2 * r + 4) ≤ (rowColumnRigidity (dftMatrix (Fintype.card F - 1)) r) ^ 2 + 1 := by
  classical
  let dDiag : Option F → ℂ
    | none => 1
    | some _ => -1
  have hdiff : (PaperLib.Matrix.paleyTypeIBorderMatrix F).map (Int.castRingHom ℂ) =
      (PaperLib.Matrix.paleyConferenceMatrix F).map (Int.castRingHom ℂ) +
        Matrix.diagonal dDiag := by
    ext i j
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply, eq_intCast]
    cases i with
    | none =>
      cases j with
      | none => simp [dDiag]
      | some y => simp
    | some x =>
      cases j with
      | none => simp
      | some y =>
        simp only [PaperLib.Matrix.paleyTypeIBorderMatrix_some_some,
          PaperLib.Matrix.paleyConferenceMatrix_some_some, Option.some.injEq]
        by_cases hxy : x = y
        · subst hxy; simp [dDiag]
        · simp [hxy]
  rw [hdiff]
  have h0 : rowColumnRigidity (Matrix.diagonal dDiag) 0 ≤ 1 :=
    rowColumnRigidity_zero_le_one_of_isMonomialMatrix
      (PaperLib.Matrix.isMonomialMatrix_diagonal dDiag)
  have hadd := rowColumnRigidity_add_le
    ((PaperLib.Matrix.paleyConferenceMatrix F).map (Int.castRingHom ℂ))
    (Matrix.diagonal dDiag) (2 * r + 4) 0
  rw [add_zero] at hadd
  exact hadd.trans (Nat.add_le_add (rowColumnRigidity_paleyConference_le_dft_sq hodd r) h0)

/-- Multiplicative reduction of `paleyTypeIIBorderMatrix F` over `ℂ` to `dftMatrix (|F| - 1)`:
$$R_{\mathbb{C}}^{rc}(H_{\mathrm{II}}(F), 4r + 8) \le
  2 \left(R_{\mathbb{C}}^{rc}(F_{|F|-1}, r)\right)^2 + 2.$$ -/
private lemma rowColumnRigidity_paleyTypeII_le_dft_sq {F : Type*} [Field F] [Fintype F]
    [NeZero (Fintype.card F - 1)] (hodd : Fintype.card F % 2 = 1) (r : ℕ) :
    rowColumnRigidity ((PaperLib.Matrix.paleyTypeIIBorderMatrix F).map (Int.castRingHom ℂ))
      (4 * r + 8) ≤ 2 * (rowColumnRigidity (dftMatrix (Fintype.card F - 1)) r) ^ 2 + 2 := by
  classical
  let A2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -1 else 1
  let B2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ if a = 0 ∧ b = 0 then 1 else -1
  let S : Matrix (Option F) (Option F) ℂ :=
    (PaperLib.Matrix.paleyConferenceMatrix F).map (Int.castRingHom ℂ)
  have hkron : (PaperLib.Matrix.paleyTypeIIBorderMatrix F).map (Int.castRingHom ℂ) =
      S ⊗ₖ A2 + (1 : Matrix (Option F) (Option F) ℂ) ⊗ₖ B2 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      S, A2, B2, Matrix.of_apply, PaperLib.Matrix.paleyTypeIIBorderMatrix_apply, eq_intCast]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, PaperLib.Matrix.paleyConferenceMatrix_diag, Int.cast_zero, zero_mul,
        zero_add, one_mul]
      split_ifs <;> simp
    · simp only [hij, ite_false, zero_mul, add_zero, Int.cast_mul]
      split_ifs <;> simp
  rw [hkron]
  have hadd := rowColumnRigidity_add_le (S ⊗ₖ A2)
    ((1 : Matrix (Option F) (Option F) ℂ) ⊗ₖ B2) (4 * r + 8) 0
  rw [add_zero] at hadd
  have hB_le : rowColumnRigidity ((1 : Matrix (Option F) (Option F) ℂ) ⊗ₖ B2) 0 ≤ 2 := by
    have h1 := rowColumnRigidity_kronecker_le (1 : Matrix (Option F) (Option F) ℂ) B2 0 0
    simp only [zero_mul, add_zero] at h1
    have hI : rowColumnRigidity (1 : Matrix (Option F) (Option F) ℂ) 0 ≤ 1 :=
      rowColumnRigidity_zero_le_one_of_isMonomialMatrix PaperLib.Matrix.isMonomialMatrix_one
    have hB2 : rowColumnRigidity B2 0 ≤ 2 :=
      (rowColumnRigidity_le_card B2 0).trans_eq (by simp)
    exact h1.trans (by simpa using Nat.mul_le_mul hI hB2)
  have hSA_le : rowColumnRigidity (S ⊗ₖ A2) (4 * r + 8) ≤
      2 * (rowColumnRigidity (dftMatrix (Fintype.card F - 1)) r) ^ 2 := by
    have h1 := rowColumnRigidity_kronecker_le S A2 (2 * r + 4) 0
    rw [Fintype.card_fin, zero_mul, add_zero, show (2 * r + 4) * 2 = 4 * r + 8 by ring] at h1
    have hA2 : rowColumnRigidity A2 0 ≤ 2 :=
      (rowColumnRigidity_le_card A2 0).trans_eq (by simp)
    have hS_le := rowColumnRigidity_paleyConference_le_dft_sq hodd r
    exact h1.trans ((Nat.mul_le_mul hS_le hA2).trans_eq (mul_comm _ 2))
  exact hadd.trans (Nat.add_le_add hSA_le hB_le)

end MultiplicativeReduction

/-! ### 4. Unified 5-case analytic assembly and main Theorem 6.2 -/

section MainPaleyTheorem

private lemma two_thirds_lt_log_two_paley : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
    have h1 : Real.exp 1 < 272 / 100 := by linarith only [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 < 8 := by
      have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith only [this, h1, Real.exp_pos 1]
    have h3 : (Real.exp (2 / 3 : ℝ)) ^ 3 < 2 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num; exact h2
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num) hge 3
    linarith only [h3, this]
  rw [← Real.log_exp (2 / 3 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) hexp

private lemma exp_105_lt_three : Real.exp (105 / 100 : ℝ) < 3 := by
  have h1 : Real.exp 1 < 272 / 100 := by linarith only [Real.exp_one_lt_d9]
  have h2 : Real.exp (1 / 20 : ℝ) < 11 / 10 := by
    have hneg := Real.add_one_le_exp (-1 / 20 : ℝ)
    have hmul : Real.exp (1 / 20 : ℝ) * Real.exp (-1 / 20 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith only [hneg, hmul, Real.exp_pos (1 / 20 : ℝ)]
  rw [show (105 / 100 : ℝ) = 1 + 1 / 20 by norm_num, Real.exp_add]
  nlinarith only [h1, h2, Real.exp_pos 1, Real.exp_pos (1 / 20 : ℝ)]

/-- Unified 5-case assembly covering all `(d, ε)` regimes (`d = 4 ∨ 8 ≤ d`, `ε > 0`) for any
complex `d × d` matrix satisfying the spectral half-rank bound, order-`4` rank-`1` bound, and
multiplicative DFT reduction to `dftMatrix N` with `d / 4 ≤ N ≤ d`. -/
private lemma paley_all_regimes_bound {C₀ : ℝ} {K₀ : ℕ} (hC₀ : 1 ≤ C₀) (hK₀ : 1 ≤ K₀)
    (hDFT_thm :
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∀ {N : ℕ} [NeZero N],
          C₀ * (1 / ε) ^ K₀ ≤ Real.log (N : ℝ) →
          (rowColumnRigidity (dftMatrix N)
            ⌊(N : ℝ) /
              Real.exp (ε ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (4 * 10 ^ 7)))⌋₊ : ℝ) ≤
            (N : ℝ) ^ ε) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∀ {m : Type*} [Fintype m] (H : Matrix m m ℂ) (N : ℕ),
          let d : ℕ := Fintype.card m
          (d = 4 ∨ 8 ≤ d) →
          rowColumnRigidity H (d / 2) ≤ 1 →
          (d = 4 → rowColumnRigidity H 1 ≤ 1) →
          (8 ≤ d → d / 4 ≤ N ∧ N ≤ d ∧
            ∀ [NeZero N] (r : ℕ),
              rowColumnRigidity H (4 * r + 8) ≤
                2 * (rowColumnRigidity (dftMatrix N) r) ^ 2 + 2) →
          (rowColumnRigidity H
            ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ : ℝ) ≤ (d : ℝ) ^ ε := by
  set α : ℝ := (1 : ℝ) / (4 * 10 ^ 7)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  -- Step 1: Choose D_max depending only on C₀, K₀, α
  set L₀ : ℝ := max (2 * C₀ * (8 : ℝ) ^ K₀) (Real.exp (10 ^ 9 : ℝ))
  set D_max : ℝ := Real.exp L₀
  have hL₀_ge : Real.exp (10 ^ 9 : ℝ) ≤ L₀ := le_max_right _ _
  have hL₀_ge_C : 2 * C₀ * (8 : ℝ) ^ K₀ ≤ L₀ := le_max_left _ _
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (Real.exp_pos _) hL₀_ge
  have hlogL₀_ge : (10 ^ 9 : ℝ) ≤ Real.log L₀ := by
    rw [← Real.log_exp (10 ^ 9 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hL₀_ge
  have hDmax_pos : 0 < D_max := Real.exp_pos L₀
  have hlogDmax : Real.log D_max = L₀ := Real.log_exp L₀
  have hL₀_ge109 : (10 ^ 9 : ℝ) ≤ L₀ := by
    have := Real.add_one_le_exp (10 ^ 9 : ℝ)
    linarith only [this, hL₀_ge]
  have hDmax_ge_L₀ : L₀ ≤ D_max := by
    have := Real.add_one_le_exp L₀
    dsimp only [D_max]; linarith only [this]
  -- Step 2: Choose c₂ > 0 with c₂ ≤ α / 2 and (log D_max) ^ c₂ ≤ 105 / 100
  have hlog105_pos : 0 < Real.log (105 / 100 : ℝ) := Real.log_pos (by norm_num)
  set c₂ : ℝ := min (α / 2) (Real.log (105 / 100 : ℝ) / Real.log L₀)
  have hc₂_pos : 0 < c₂ :=
    lt_min (by positivity) (div_pos hlog105_pos (by linarith only [hlogL₀_ge]))
  have hc₂_le_half : c₂ ≤ α / 2 := min_le_left _ _
  have hDmax_rpow : L₀ ^ c₂ ≤ 105 / 100 := by
    have hc₂_le : c₂ ≤ Real.log (105 / 100 : ℝ) / Real.log L₀ := min_le_right _ _
    rw [Real.rpow_def_of_pos hL₀_pos]
    have hmul : Real.log L₀ * c₂ ≤ Real.log (105 / 100 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hc₂_le (by linarith only [hlogL₀_ge] : 0 ≤ Real.log L₀)
      rwa [mul_div_cancel₀ _ (by linarith only [hlogL₀_ge] : Real.log L₀ ≠ 0)] at this
    exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log (by norm_num))
  -- Step 3: Choose c₁ > 0 large enough for Case 3 and Case 5
  set M_exp : ℝ := max (K₀ : ℝ) (2 * 10 ^ 8)
  set P₀ : ℝ := Real.exp (12 / α)
  have hP₀_nn : 0 ≤ P₀ := (Real.exp_pos _).le
  set B_const : ℝ := 4 * C₀ * (4 : ℝ) ^ K₀ + 2 * P₀ + 32
  set c₁ : ℝ := max (max 12 (24 * L₀)) (c₂ * (M_exp + 2 + 1 / c₂ + 2 * B_const))
  have hc₁_ge12 : 12 ≤ c₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hc₁_pos : 0 < c₁ := by linarith only [hc₁_ge12]
  have hc₁_ge24L : 24 * L₀ ≤ c₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hc₁_ge_M : c₂ * (M_exp + 2 + 1 / c₂ + 2 * B_const) ≤ c₁ := le_max_right _ _
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, ?_⟩
  intro ε hε0 m _ H N d hd_cases hHalf hFour hDFT
  have hd_ge4 : 4 ≤ d := by rcases hd_cases with h | h <;> omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  -- Case 1: ε ≥ 1
  by_cases hε1 : 1 ≤ ε
  · calc (rowColumnRigidity H _ : ℝ)
        ≤ (d : ℝ) := by
          exact_mod_cast (rowColumnRigidity_le_card H _).trans_eq (max_self d)
      _ = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (d : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hd_ge1 hε1
  push Not at hε1
  have hlogd_gt1 : 1 < Real.log (d : ℝ) := by
    have h4 : Real.exp 1 < (d : ℝ) := by
      have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge4
      linarith only [hd4, Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h4
  have hlogd_pos : 0 < Real.log (d : ℝ) := by linarith only [hlogd_gt1]
  -- Case 2: d = 4
  by_cases hd4 : d = 4
  · have hlog4_le_L₀ : Real.log (d : ℝ) ≤ L₀ := by
      have h4_le_D : (d : ℝ) ≤ D_max := by
        have hd_eq : (d : ℝ) = 4 := by exact_mod_cast hd4
        linarith only [hd_eq, hL₀_ge109, hDmax_ge_L₀]
      rw [← hlogDmax]
      exact Real.log_le_log hd_pos h4_le_D
    have hexp_le : Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂) < 3 := by
      have hεc : ε ^ c₁ ≤ 1 := Real.rpow_le_one hε0.le hε1.le hc₁_pos.le
      have hlogc : (Real.log (d : ℝ)) ^ c₂ ≤ 105 / 100 :=
        (Real.rpow_le_rpow hlogd_pos.le hlog4_le_L₀ hc₂_pos.le).trans hDmax_rpow
      have hprod : ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂ ≤ 105 / 100 := by
        calc ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂ ≤ 1 * (105 / 100 : ℝ) :=
              mul_le_mul hεc hlogc (Real.rpow_nonneg hlogd_pos.le _) (by norm_num)
          _ = 105 / 100 := one_mul _
      exact (Real.exp_le_exp.mpr hprod).trans_lt exp_105_lt_three
    have hfl1 : 1 ≤ ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ := by
      refine Nat.floor_pos.mpr ?_
      rw [one_le_div (Real.exp_pos _)]
      have hd_eq : (d : ℝ) = 4 := by exact_mod_cast hd4
      linarith only [hexp_le, hd_eq]
    calc (rowColumnRigidity H _ : ℝ)
        ≤ (rowColumnRigidity H 1 : ℝ) := Nat.cast_le.mpr (rowColumnRigidity_anti H hfl1)
      _ ≤ 1 := by exact_mod_cast hFour hd4
      _ ≤ (d : ℝ) ^ ε := Real.one_le_rpow hd_ge1 hε0.le
  -- Now 8 ≤ d
  have hd8 : 8 ≤ d := hd_cases.resolve_left hd4
  -- Case 3: 8 ≤ d ≤ D_max
  by_cases hd_le_Dmax : (d : ℝ) ≤ D_max
  · have hlogd_le_L₀ : Real.log (d : ℝ) ≤ L₀ := by
      rw [← hlogDmax]; exact Real.log_le_log hd_pos hd_le_Dmax
    have hlogc : (Real.log (d : ℝ)) ^ c₂ ≤ 105 / 100 :=
      (Real.rpow_le_rpow hlogd_pos.le hlogd_le_L₀ hc₂_pos.le).trans hDmax_rpow
    by_cases hε_hi : 1 - Real.log (12 / 11 : ℝ) / Real.log (d : ℝ) ≤ ε
    · -- Subcase 3a: ε close to 1 ⇒ universal row–column zeroing gives ≤ (11/12) d ≤ d^ε
      have hexp_lt3 : Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂) < 3 := by
        have hεc : ε ^ c₁ ≤ 1 := Real.rpow_le_one hε0.le hε1.le hc₁_pos.le
        have hprod : ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂ ≤ 105 / 100 := by
          calc ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂ ≤ 1 * (105 / 100 : ℝ) :=
                mul_le_mul hεc hlogc (Real.rpow_nonneg hlogd_pos.le _) (by norm_num)
            _ = 105 / 100 := one_mul _
        exact (Real.exp_le_exp.mpr hprod).trans_lt exp_105_lt_three
      have hfl3 : d / 3 ≤ ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ := by
        refine Nat.le_floor ?_
        have hdiv3 : ((d / 3 : ℕ) : ℝ) ≤ (d : ℝ) / 3 := by
          rw [le_div_iff₀ (by norm_num)]
          exact_mod_cast Nat.div_mul_le_self d 3
        exact hdiv3.trans (div_le_div_of_nonneg_left hd_pos.le (Real.exp_pos _) hexp_lt3.le)
      have hzero := rowColumnRigidity_le_card_sub_half H (d / 3)
      have h11 : 12 * (d - (d / 3) / 2) ≤ 11 * d := by omega
      have hrc_11 : (rowColumnRigidity H (d / 3) : ℝ) ≤ (11 / 12 : ℝ) * (d : ℝ) := by
        have hcast : (rowColumnRigidity H (d / 3) : ℝ) ≤ ((d - (d / 3) / 2 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by simpa [d] using hzero)
        have h11r : (12 : ℝ) * ((d - (d / 3) / 2 : ℕ) : ℝ) ≤ 11 * (d : ℝ) := by exact_mod_cast h11
        linarith only [hcast, h11r]
      have h11_dε : (11 / 12 : ℝ) * (d : ℝ) ≤ (d : ℝ) ^ ε := by
        rw [Real.rpow_def_of_pos hd_pos,
          ← Real.exp_log (by positivity : 0 < (11 / 12 : ℝ) * (d : ℝ)),
          Real.exp_le_exp, Real.log_mul (by norm_num) hd_pos.ne']
        have hlog11 : Real.log (11 / 12 : ℝ) = -Real.log (12 / 11 : ℝ) := by
          rw [← Real.log_inv]; norm_num
        rw [hlog11]
        have hmul := mul_le_mul_of_nonneg_right hε_hi hlogd_pos.le
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hlogd_pos.ne'] at hmul
        linarith only [hmul]
      exact (Nat.cast_le.mpr (rowColumnRigidity_anti H hfl3)).trans (hrc_11.trans h11_dε)
    · -- Subcase 3b: ε < 1 - log(12/11) / log d ⇒ ε^c₁ * (log d)^c₂ ≤ log 2 ⇒ Step 0 gives ≤ 1
      push Not at hε_hi
      have hlog12_ge : (1 / 12 : ℝ) ≤ Real.log (12 / 11 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 12)
        have h2 : Real.log (11 / 12 : ℝ) = -Real.log (12 / 11 : ℝ) := by
          rw [← Real.log_inv]; norm_num
        linarith only [h1, h2]
      have hε_le_exp : ε ≤ Real.exp (-1 / (12 * L₀)) := by
        have h1 : 1 - 1 / (12 * L₀) ≤ Real.exp (-1 / (12 * L₀)) := by
          rw [show (-1 : ℝ) / (12 * L₀) = -(1 / (12 * L₀)) by ring]
          linarith [Real.add_one_le_exp (-(1 / (12 * L₀)))]
        have h2 : 1 / (12 * L₀) ≤ Real.log (12 / 11 : ℝ) / Real.log (d : ℝ) := by
          calc 1 / (12 * L₀) = (1 / 12 : ℝ) / L₀ := by ring
            _ ≤ Real.log (12 / 11 : ℝ) / Real.log (d : ℝ) :=
                div_le_div₀ (by positivity) hlog12_ge hlogd_pos hlogd_le_L₀
        linarith only [hε_hi, h1, h2]
      have hεc_le : ε ^ c₁ ≤ Real.exp (-2) := by
        calc ε ^ c₁ ≤ (Real.exp (-1 / (12 * L₀))) ^ c₁ :=
              Real.rpow_le_rpow hε0.le hε_le_exp hc₁_pos.le
          _ = Real.exp ((-1 / (12 * L₀)) * c₁) := (Real.exp_mul _ _).symm
          _ ≤ Real.exp (-2) := by
              refine Real.exp_le_exp.mpr ?_
              have hdiv : (-1 / (12 * L₀)) * c₁ = -(c₁ / (12 * L₀)) := by ring
              rw [hdiv, neg_le_neg_iff, le_div_iff₀ (by positivity)]
              linarith only [hc₁_ge24L]
      have hprod_le_log2 : ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂ ≤ Real.log 2 := by
        have he2 : Real.exp (-2) ≤ 1 / 4 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num),
            show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
        have h1 : ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂ ≤ (1 / 4 : ℝ) * (105 / 100 : ℝ) :=
          mul_le_mul (hεc_le.trans he2) hlogc (Real.rpow_nonneg hlogd_pos.le _) (by norm_num)
        linarith only [h1, two_thirds_lt_log_two_paley]
      have hfl2 : d / 2 ≤ ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ := by
        refine Nat.le_floor ?_
        have hdiv2 : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
          rw [le_div_iff₀ (by norm_num)]
          exact_mod_cast Nat.div_mul_le_self d 2
        have hexp2 : Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂) ≤ 2 :=
          (Real.exp_le_exp.mpr hprod_le_log2).trans_eq (Real.exp_log (by norm_num))
        exact hdiv2.trans (div_le_div_of_nonneg_left hd_pos.le (Real.exp_pos _) hexp2)
      calc (rowColumnRigidity H _ : ℝ)
          ≤ (rowColumnRigidity H (d / 2) : ℝ) := Nat.cast_le.mpr (rowColumnRigidity_anti H hfl2)
        _ ≤ 1 := by exact_mod_cast hHalf
        _ ≤ (d : ℝ) ^ ε := Real.one_le_rpow hd_ge1 hε0.le
  -- Now d > D_max (Cases 4 and 5)
  push Not at hd_le_Dmax
  have hlogd_gt_L₀ : L₀ < Real.log (d : ℝ) := by
    rw [← hlogDmax]; exact Real.log_lt_log hDmax_pos hd_le_Dmax
  obtain ⟨hN_lo, hN_hi, hDFT_red⟩ := hDFT hd8
  have hN_ge2 : 2 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_le_d : (N : ℝ) ≤ (d : ℝ) := by exact_mod_cast hN_hi
  have hlogN_ge_half : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ Real.log (N : ℝ) := by
    have hd25_r : (25 : ℝ) ≤ (d : ℝ) := by linarith only [hL₀_ge109, hDmax_ge_L₀, hd_le_Dmax]
    have hd25 : 25 ≤ d := by exact_mod_cast hd25_r
    have hd_sqrt : Real.sqrt (d : ℝ) ≤ (N : ℝ) := by
      have hN4 : (d : ℝ) / 5 ≤ (N : ℝ) := by
        have : d ≤ 5 * N := by dsimp only [d] at hN_lo hd25 ⊢; omega
        have hcast : (d : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast this
        linarith only [hcast]
      have h5_le_sqrt : (5 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
        exact Real.sqrt_le_sqrt (by linarith only [hd25_r])
      have hsq := Real.mul_self_sqrt hd_pos.le
      have hnn := Real.sqrt_nonneg (d : ℝ)
      nlinarith only [hN4, h5_le_sqrt, hsq, hnn]
    calc (1 / 2 : ℝ) * Real.log (d : ℝ) = Real.log (Real.sqrt (d : ℝ)) := by
          rw [Real.log_sqrt hd_pos.le]; ring
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.sqrt_pos.mpr hd_pos) hd_sqrt
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge_half, hlogd_pos]
  have hlogd_c2_le : (Real.log (d : ℝ)) ^ c₂ ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ α := by
    have hhalf_α : (1 / 2 : ℝ) * (Real.log (d : ℝ)) ^ α ≤ (Real.log (N : ℝ)) ^ α := by
      have h1 := Real.rpow_le_rpow (by positivity) hlogN_ge_half hα_pos.le
      rw [Real.mul_rpow (by norm_num) hlogd_pos.le] at h1
      have h2 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (by dsimp only [α]; norm_num : α ≤ 1)
      exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h1
    have h4_le : (4 : ℝ) ≤ (Real.log (d : ℝ)) ^ (α / 2) := by
      have he : Real.exp 10 ≤ (Real.log (d : ℝ)) ^ (α / 2) := by
        rw [Real.rpow_def_of_pos hlogd_pos]
        refine Real.exp_le_exp.mpr ?_
        have hll : (10 ^ 9 : ℝ) ≤ Real.log (Real.log (d : ℝ)) :=
          hlogL₀_ge.trans (Real.log_le_log hL₀_pos hlogd_gt_L₀.le)
        dsimp only [α]; linarith only [hll]
      have h4e : (4 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      linarith only [he, h4e]
    calc (Real.log (d : ℝ)) ^ c₂ ≤ (Real.log (d : ℝ)) ^ (α / 2) :=
          Real.rpow_le_rpow_of_exponent_le hlogd_gt1.le hc₂_le_half
      _ ≤ (1 / 4 : ℝ) * ((Real.log (d : ℝ)) ^ (α / 2) * (Real.log (d : ℝ)) ^ (α / 2)) := by
          have := mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg hlogd_pos.le (α / 2))
          linarith only [this]
      _ = (1 / 4 : ℝ) * (Real.log (d : ℝ)) ^ α := by
          rw [← Real.rpow_add hlogd_pos]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ α := by linarith only [hhalf_α]
  have hlogN_α_le : (Real.log (N : ℝ)) ^ α ≤ (1 / 2 : ℝ) * Real.log (d : ℝ) - 10 := by
    have hN_le : Real.log (N : ℝ) ≤ Real.log (d : ℝ) := Real.log_le_log hN_pos hN_le_d
    have h1 : (Real.log (N : ℝ)) ^ α ≤ (Real.log (d : ℝ)) ^ α :=
      Real.rpow_le_rpow hlogN_pos.le hN_le hα_pos.le
    have h4 : (4 : ℝ) * (Real.log (d : ℝ)) ^ α ≤ Real.log (d : ℝ) := by
      have h4_le : (4 : ℝ) ≤ (Real.log (d : ℝ)) ^ (1 - α) := by
        have he : Real.exp 10 ≤ (Real.log (d : ℝ)) ^ (1 - α) := by
          rw [Real.rpow_def_of_pos hlogd_pos]
          refine Real.exp_le_exp.mpr ?_
          have hll : (10 ^ 9 : ℝ) ≤ Real.log (Real.log (d : ℝ)) :=
            hlogL₀_ge.trans (Real.log_le_log hL₀_pos hlogd_gt_L₀.le)
          dsimp only [α]; linarith only [hll]
        have h4e : (4 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
        linarith only [he, h4e]
      calc (4 : ℝ) * (Real.log (d : ℝ)) ^ α
          ≤ (Real.log (d : ℝ)) ^ (1 - α) * (Real.log (d : ℝ)) ^ α :=
            mul_le_mul_of_nonneg_right h4_le (by positivity)
        _ = Real.log (d : ℝ) := by rw [← Real.rpow_add hlogd_pos]; norm_num
    have h40 : (40 : ℝ) ≤ Real.log (d : ℝ) := by linarith only [hL₀_ge109, hlogd_gt_L₀]
    have h4' : (Real.log (d : ℝ)) ^ α ≤ (1 / 4 : ℝ) * Real.log (d : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← mul_assoc, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_mul] at hm
    calc (Real.log (N : ℝ)) ^ α ≤ (Real.log (d : ℝ)) ^ α := h1
      _ ≤ (1 / 4 : ℝ) * Real.log (d : ℝ) := h4'
      _ ≤ (1 / 2 : ℝ) * Real.log (d : ℝ) - 10 := by linarith only [h40]
  -- Helper to reduce a DFT call at ε' ∈ (0, 1/2) to H
  have hApplyDFT : ∀ {ε' : ℝ}, 0 < ε' → ε' < 1 / 2 →
      C₀ * (1 / ε') ^ K₀ ≤ Real.log (N : ℝ) →
      (4 : ℝ) ≤ (d : ℝ) ^ (ε - 2 * ε') →
      ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂ + 4 ≤ ε' ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ α →
      (rowColumnRigidity H
        ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ : ℝ) ≤ (d : ℝ) ^ ε := by
    intro ε' hε'0 hε'_half hthresh h4_le hgap
    set r_dft : ℕ := ⌊(N : ℝ) / Real.exp (ε' ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ α)⌋₊
    have hdft_rc : (rowColumnRigidity (dftMatrix N) r_dft : ℝ) ≤ (N : ℝ) ^ ε' :=
      hDFT_thm hε'0 hε'_half hthresh
    have hrank_le : 4 * r_dft + 8 ≤
        ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ := by
      refine Nat.le_floor ?_
      have hr_le : (r_dft : ℝ) ≤ (N : ℝ) / Real.exp (ε' ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ α) :=
        Nat.floor_le (by positivity)
      have h8_le : (8 : ℝ) ≤ (d : ℝ) / Real.exp (ε' ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ α) := by
        rw [le_div_iff₀ (Real.exp_pos _)]
        have hε'4 : ε' ^ (4 : ℝ) ≤ 1 :=
          Real.rpow_le_one hε'0.le (by linarith only [hε'_half]) (by norm_num)
        have hexp_le : Real.exp (ε' ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ α) ≤
            Real.exp ((1 / 2 : ℝ) * Real.log (d : ℝ) - 10) :=
          Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hε'4 (by positivity)).trans
            (by rw [one_mul]; exact hlogN_α_le))
        have h8e : (8 : ℝ) * Real.exp ((1 / 2 : ℝ) * Real.log (d : ℝ) - 10) ≤ (d : ℝ) := by
          have hlog8 : Real.log 8 ≤ 10 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
          have hpos8 : (0 : ℝ) < 8 := by norm_num
          conv_rhs => rw [← Real.exp_log hd_pos]
          rw [← Real.exp_log hpos8, ← Real.exp_add, Real.exp_le_exp]
          linarith only [hlog8, hlogd_pos]
        exact (mul_le_mul_of_nonneg_left hexp_le (by norm_num)).trans h8e
      have h12 : ((4 * r_dft + 8 : ℕ) : ℝ) ≤
          5 * ((d : ℝ) / Real.exp (ε' ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ α)) := by
        push_cast
        have hr_d : (r_dft : ℝ) ≤ (d : ℝ) / Real.exp (ε' ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ α) :=
          hr_le.trans (div_le_div_of_nonneg_right hN_le_d (Real.exp_pos _).le)
        linarith only [hr_d, h8_le]
      have h5_le : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      calc ((4 * r_dft + 8 : ℕ) : ℝ)
          ≤ Real.exp 4 * ((d : ℝ) / Real.exp (ε' ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ α)) :=
            h12.trans (mul_le_mul_of_nonneg_right h5_le (by positivity))
        _ = (d : ℝ) / Real.exp (ε' ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ α - 4) := by
            rw [Real.exp_sub, div_div_eq_mul_div, mul_comm (d : ℝ), mul_div_assoc]
        _ ≤ (d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂) :=
            div_le_div_of_nonneg_left hd_pos.le (Real.exp_pos _)
              (Real.exp_le_exp.mpr (by linarith only [hgap]))
    have hred := hDFT_red r_dft
    have hred_r : (rowColumnRigidity H (4 * r_dft + 8) : ℝ) ≤
        2 * ((rowColumnRigidity (dftMatrix N) r_dft : ℝ)) ^ (2 : ℕ) + 2 := by exact_mod_cast hred
    have hsp : 2 * ((N : ℝ) ^ ε') ^ (2 : ℕ) + 2 ≤ (d : ℝ) ^ ε := by
      have hN2 : ((N : ℝ) ^ ε') ^ (2 : ℕ) ≤ (d : ℝ) ^ (2 * ε') := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, Nat.cast_ofNat, mul_comm ε' 2]
        exact Real.rpow_le_rpow hN_pos.le hN_le_d (by positivity)
      have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (2 * ε') := Real.one_le_rpow hd_ge1 (by positivity)
      calc 2 * ((N : ℝ) ^ ε') ^ (2 : ℕ) + 2
          ≤ 4 * (d : ℝ) ^ (2 * ε') := by linarith only [hN2, hd2_ge1]
        _ ≤ (d : ℝ) ^ (ε - 2 * ε') * (d : ℝ) ^ (2 * ε') :=
            mul_le_mul_of_nonneg_right h4_le (by positivity)
        _ = (d : ℝ) ^ ε := by rw [← Real.rpow_add hd_pos]; congr 1; ring
    calc (rowColumnRigidity H
            ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ : ℝ)
        ≤ (rowColumnRigidity H (4 * r_dft + 8) : ℝ) :=
          Nat.cast_le.mpr (rowColumnRigidity_anti H hrank_le)
      _ ≤ 2 * ((rowColumnRigidity (dftMatrix N) r_dft : ℝ)) ^ (2 : ℕ) + 2 := hred_r
      _ ≤ 2 * ((N : ℝ) ^ ε') ^ (2 : ℕ) + 2 :=
          add_le_add (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hdft_rc 2) (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
      _ ≤ (d : ℝ) ^ ε := hsp
  -- Case 4: 1 / 2 ≤ ε < 1 and d > D_max
  by_cases hε_half : 1 / 2 ≤ ε
  · refine hApplyDFT (ε' := 1 / 8) (by norm_num) (by norm_num) ?_ ?_ ?_
    · have h1 : C₀ * (8 : ℝ) ^ K₀ ≤ (1 / 2 : ℝ) * L₀ := by linarith only [hL₀_ge_C]
      have h2 : (1 / (1 / 8 : ℝ)) ^ K₀ = (8 : ℝ) ^ K₀ := by norm_num
      rw [h2]; linarith only [h1, hlogd_gt_L₀, hlogN_ge_half]
    · have h4d : (4 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
        have h256 : (256 : ℝ) ≤ (d : ℝ) := by linarith only [hL₀_ge109, hDmax_ge_L₀, hd_le_Dmax]
        have h := Real.rpow_le_rpow (by norm_num) h256 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h4 : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
          rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
        linarith only [h, h4]
      exact h4d.trans (Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith only [hε_half]))
    · have hεc : ε ^ c₁ ≤ 1 := Real.rpow_le_one hε0.le hε1.le hc₁_pos.le
      have h84 : (1 / 8 : ℝ) ^ (4 : ℝ) = 1 / 4096 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      rw [h84]
      have hlogd_c2_tight : (Real.log (d : ℝ)) ^ c₂ ≤ (1 / 8192 : ℝ) * (Real.log (N : ℝ)) ^ α := by
        have hbig : (16384 : ℝ) ≤ (Real.log (d : ℝ)) ^ (α / 2) := by
          have he : Real.exp 12 ≤ (Real.log (d : ℝ)) ^ (α / 2) := by
            rw [Real.rpow_def_of_pos hlogd_pos]
            refine Real.exp_le_exp.mpr ?_
            have hll : (10 ^ 9 : ℝ) ≤ Real.log (Real.log (d : ℝ)) :=
              hlogL₀_ge.trans (Real.log_le_log hL₀_pos hlogd_gt_L₀.le)
            dsimp only [α]; linarith only [hll]
          have h16 : (16384 : ℝ) ≤ Real.exp 12 := by
            have he2 : (25 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
            rw [show (12 : ℝ) = (12 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            calc (16384 : ℝ) ≤ (25 / 10 : ℝ) ^ 12 := by norm_num
              _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) he2 12
          linarith only [he, h16]
        have hhalf_α : (1 / 2 : ℝ) * (Real.log (d : ℝ)) ^ α ≤ (Real.log (N : ℝ)) ^ α := by
          have h1 := Real.rpow_le_rpow (by positivity) hlogN_ge_half hα_pos.le
          rw [Real.mul_rpow (by norm_num) hlogd_pos.le] at h1
          have h2 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by
            have hle := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
              (by norm_num) (by dsimp only [α]; norm_num : α ≤ 1)
            simpa using hle
          exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h1
        calc (Real.log (d : ℝ)) ^ c₂ ≤ (Real.log (d : ℝ)) ^ (α / 2) :=
              Real.rpow_le_rpow_of_exponent_le hlogd_gt1.le hc₂_le_half
          _ ≤ (1 / 16384 : ℝ) * ((Real.log (d : ℝ)) ^ (α / 2) * (Real.log (d : ℝ)) ^ (α / 2)) := by
              have := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hlogd_pos.le (α / 2))
              linarith only [this]
          _ = (1 / 16384 : ℝ) * (Real.log (d : ℝ)) ^ α := by
              rw [← Real.rpow_add hlogd_pos]; congr 2; ring
          _ ≤ (1 / 8192 : ℝ) * (Real.log (N : ℝ)) ^ α := by linarith only [hhalf_α]
      have h4_le_N : (4 : ℝ) ≤ (1 / 8192 : ℝ) * (Real.log (N : ℝ)) ^ α := by
        have hbig : (10 ^ 5 : ℝ) ≤ (Real.log (N : ℝ)) ^ α := by
          have he : Real.exp 20 ≤ (Real.log (N : ℝ)) ^ α := by
            rw [Real.rpow_def_of_pos hlogN_pos]
            refine Real.exp_le_exp.mpr ?_
            have hN_L : (1 / 2 : ℝ) * L₀ ≤ Real.log (N : ℝ) := by
              linarith only [hlogN_ge_half, hlogd_gt_L₀]
            have hll : (10 ^ 9 : ℝ) - 1 ≤ Real.log (Real.log (N : ℝ)) := by
              have h1 := Real.log_le_log (by positivity) hN_L
              rw [Real.log_mul (by norm_num) hL₀_pos.ne'] at h1
              have hloghalf : -1 ≤ Real.log (1 / 2 : ℝ) := by
                rw [one_div, Real.log_inv]
                linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith only [h1, hloghalf, hlogL₀_ge]
            dsimp only [α]; linarith only [hll]
          have h105 : (10 ^ 5 : ℝ) ≤ Real.exp 20 := by
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
            rw [show (20 : ℝ) = (20 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            calc (10 ^ 5 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
              _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he2 20
          linarith only [he, h105]
        calc (4 : ℝ) ≤ (1 / 8192 : ℝ) * (10 ^ 5 : ℝ) := by norm_num
          _ ≤ (1 / 8192 : ℝ) * (Real.log (N : ℝ)) ^ α :=
              mul_le_mul_of_nonneg_left hbig (by norm_num)
      have hterm1 : ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂ ≤ (Real.log (d : ℝ)) ^ c₂ := by
        simpa using mul_le_mul_of_nonneg_right hεc (Real.rpow_nonneg hlogd_pos.le c₂)
      linarith only [hterm1, hlogd_c2_tight, h4_le_N]
  -- Case 5: 0 < ε < 1 / 2 and d > D_max
  push Not at hε_half
  by_cases hsmall : ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂ ≤ Real.log 2
  · -- Subcase 5a: Step 0 gives ≤ 1
    have hfl2 : d / 2 ≤ ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ := by
      refine Nat.le_floor ?_
      have hdiv2 : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self d 2
      have hexp2 : Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂) ≤ 2 :=
        (Real.exp_le_exp.mpr hsmall).trans_eq (Real.exp_log (by norm_num))
      exact hdiv2.trans (div_le_div_of_nonneg_left hd_pos.le (Real.exp_pos _) hexp2)
    calc (rowColumnRigidity H _ : ℝ)
        ≤ (rowColumnRigidity H (d / 2) : ℝ) := Nat.cast_le.mpr (rowColumnRigidity_anti H hfl2)
      _ ≤ 1 := by exact_mod_cast hHalf
      _ ≤ (d : ℝ) ^ ε := Real.one_le_rpow hd_ge1 hε0.le
  · -- Subcase 5b: ε^c₁ * (log d)^c₂ > log 2 ⇒ log N huge ⇒ apply DFT at ε' = ε / 4
    push Not at hsmall
    have h1ε_gt2 : (2 : ℝ) < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith only [hε_half]
    have hlogd_lb : B_const * (1 / ε) ^ (M_exp + 1) ≤ Real.log (d : ℝ) := by
      have hpow1 : Real.log 2 * (1 / ε) ^ c₁ ≤ (Real.log (d : ℝ)) ^ c₂ := by
        have hinv : (1 / ε) ^ c₁ = (ε ^ c₁)⁻¹ := by
          rw [one_div, Real.inv_rpow hε0.le]
        rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hε0 c₁)]
        linarith only [hsmall]
      have hpow2 := Real.rpow_le_rpow (by positivity) hpow1 (by positivity : 0 ≤ 1 / c₂)
      rw [Real.mul_rpow (by linarith only [two_thirds_lt_log_two_paley]) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hlogd_pos.le,
        mul_one_div_cancel hc₂_pos.ne', Real.rpow_one] at hpow2
      have hlog2_lb : (2 : ℝ) ^ (-(1 / c₂)) ≤ (Real.log 2) ^ (1 / c₂) := by
        have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [two_thirds_lt_log_two_paley]
        have h2 := Real.rpow_le_rpow (by norm_num) h1 (by positivity : 0 ≤ 1 / c₂)
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)] at h2
        exact h2
      have hL_ge : M_exp + 1 + 1 / c₂ + 2 * B_const ≤ c₁ * (1 / c₂) := by
        rw [mul_one_div, le_div_iff₀ hc₂_pos, mul_comm _ c₂]
        have : c₂ * (M_exp + 1 + 1 / c₂ + 2 * B_const) ≤ c₂ * (M_exp + 2 + 1 / c₂ + 2 * B_const) :=
          mul_le_mul_of_nonneg_left (by linarith only) hc₂_pos.le
        exact this.trans hc₁_ge_M
      have h1ε_split : (2 : ℝ) ^ (1 / c₂ + 2 * B_const) * (1 / ε) ^ (M_exp + 1) ≤
          (1 / ε) ^ (c₁ * (1 / c₂)) := by
        calc (2 : ℝ) ^ (1 / c₂ + 2 * B_const) * (1 / ε) ^ (M_exp + 1)
            ≤ (1 / ε) ^ (1 / c₂ + 2 * B_const) * (1 / ε) ^ (M_exp + 1) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by norm_num) h1ε_gt2.le (by positivity)) (by positivity)
          _ = (1 / ε) ^ (M_exp + 1 + 1 / c₂ + 2 * B_const) := by
              rw [← Real.rpow_add (by positivity)]; congr 1; ring
          _ ≤ (1 / ε) ^ (c₁ * (1 / c₂)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [h1ε_gt2]) hL_ge
      have h2B : B_const ≤ (2 : ℝ) ^ (2 * B_const) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := Real.add_one_le_exp (Real.log 2 * (2 * B_const))
        have hB_nn : 0 ≤ B_const := by dsimp only [B_const]; positivity
        have hlog2 := two_thirds_lt_log_two_paley
        nlinarith only [h1, hB_nn, hlog2]
      calc B_const * (1 / ε) ^ (M_exp + 1)
          ≤ (2 : ℝ) ^ (2 * B_const) * (1 / ε) ^ (M_exp + 1) :=
            mul_le_mul_of_nonneg_right h2B (by positivity)
        _ = (2 : ℝ) ^ (-(1 / c₂)) * ((2 : ℝ) ^ (1 / c₂ + 2 * B_const) * (1 / ε) ^ (M_exp + 1)) := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
        _ ≤ (Real.log 2) ^ (1 / c₂) * (1 / ε) ^ (c₁ * (1 / c₂)) :=
            mul_le_mul hlog2_lb h1ε_split (by positivity) (by positivity)
        _ ≤ Real.log (d : ℝ) := hpow2
    have hlogN_lb : (B_const / 2) * (1 / ε) ^ (M_exp + 1) ≤ Real.log (N : ℝ) := by
      linarith only [hlogN_ge_half, hlogd_lb]
    refine hApplyDFT (ε' := ε / 4) (by positivity) (by linarith only [hε_half]) ?_ ?_ ?_
    · -- Threshold: C₀ * (4 / ε)^K₀ ≤ log N
      have h1 : C₀ * (4 : ℝ) ^ K₀ ≤ B_const / 2 := by
        dsimp only [B_const]
        have hpos1 : (0 : ℝ) ≤ C₀ * (4 : ℝ) ^ K₀ := by positivity
        linarith only [hpos1, hP₀_nn]
      have h2 : (1 / ε) ^ K₀ ≤ (1 / ε) ^ (M_exp + 1) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith only [h1ε_gt2]) ?_
        have : (K₀ : ℝ) ≤ M_exp := le_max_left _ _
        linarith only [this]
      calc C₀ * (1 / (ε / 4)) ^ K₀ = (C₀ * (4 : ℝ) ^ K₀) * (1 / ε) ^ K₀ := by
            rw [show 1 / (ε / 4) = 4 * (1 / ε) by ring, mul_pow]; ring
        _ ≤ (B_const / 2) * (1 / ε) ^ (M_exp + 1) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        _ ≤ Real.log (N : ℝ) := hlogN_lb
    · -- Sparsity factor: 4 ≤ d ^ (ε / 2)
      rw [show ε - 2 * (ε / 4) = ε / 2 by ring, Real.rpow_def_of_pos hd_pos,
        ← Real.exp_log (by norm_num : (0 : ℝ) < 4), Real.exp_le_exp]
      have hlog4 : Real.log 4 ≤ 4 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h8_le : (8 : ℝ) ≤ ε * Real.log (d : ℝ) := by
        have hB16 : (16 : ℝ) ≤ B_const := by
          dsimp only [B_const]
          have h1 : (0 : ℝ) ≤ 4 * C₀ * (4 : ℝ) ^ K₀ := by positivity
          linarith only [h1, hP₀_nn]
        have hpow1 : (1 / ε) ≤ (1 / ε) ^ (M_exp + 1) := by
          conv_lhs => rw [← Real.rpow_one (1 / ε)]
          refine Real.rpow_le_rpow_of_exponent_le (by linarith only [h1ε_gt2]) ?_
          have : (0 : ℝ) ≤ M_exp := by dsimp only [M_exp]; positivity
          linarith only [this]
        have hprod : 16 * (1 / ε) ≤ Real.log (d : ℝ) :=
          (mul_le_mul hB16 hpow1 (by positivity) (by positivity)).trans hlogd_lb
        have hmul := mul_le_mul_of_nonneg_left hprod hε0.le
        rw [show ε * (16 * (1 / ε)) = 16 by field_simp [hε0.ne']] at hmul
        linarith only [hmul]
      linarith only [hlog4, h8_le]
    · -- Rank exponent gap: ε^c₁ * (log d)^c₂ + 4 ≤ (ε/4)^4 * (log N)^α
      have hεc_le : ε ^ c₁ ≤ (ε / 4) ^ (4 : ℝ) := by
        have h1 : ε ^ c₁ ≤ ε ^ (12 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith only [hε_half]) hc₁_ge12
        have h2 : ε ^ (12 : ℝ) = ε ^ (8 : ℝ) * ε ^ (4 : ℝ) := by
          rw [← Real.rpow_add hε0]; norm_num
        have h3 : ε ^ (8 : ℝ) ≤ (1 / 4 : ℝ) ^ (4 : ℝ) := by
          have ha : ε ^ (8 : ℝ) ≤ (1 / 2 : ℝ) ^ (8 : ℝ) :=
            Real.rpow_le_rpow hε0.le hε_half.le (by norm_num)
          have hb : (1 / 2 : ℝ) ^ (8 : ℝ) = (1 / 4 : ℝ) ^ (4 : ℝ) := by
            rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
              show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
            norm_num
          linarith only [ha, hb]
        rw [show ε / 4 = (1 / 4 : ℝ) * ε by ring, Real.mul_rpow (by norm_num) hε0.le]
        exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_right h3 (by positivity))
      have hterm1 : ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂ ≤
          (1 / 2 : ℝ) * ((ε / 4) ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ α) := by
        calc ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂
            ≤ (ε / 4) ^ (4 : ℝ) * ((1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ α) :=
              mul_le_mul hεc_le hlogd_c2_le (Real.rpow_nonneg hlogd_pos.le c₂) (by positivity)
          _ = (1 / 2 : ℝ) * ((ε / 4) ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ α) := by ring
      have hterm2 : (4 : ℝ) ≤ (1 / 2 : ℝ) * ((ε / 4) ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ α) := by
        have hB80 : P₀ ≤ B_const / 2 := by
          dsimp only [B_const]
          have h1 : (0 : ℝ) ≤ 4 * C₀ * (4 : ℝ) ^ K₀ := by positivity
          linarith only [h1, hP₀_nn]
        have hpow_M : (1 / ε) ^ (2 * 10 ^ 8 : ℝ) ≤ (1 / ε) ^ (M_exp + 1) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith only [h1ε_gt2]) ?_
          have : (2 * 10 ^ 8 : ℝ) ≤ M_exp := le_max_right _ _
          linarith only [this]
        have hN_big : P₀ * (1 / ε) ^ (2 * 10 ^ 8 : ℝ) ≤ Real.log (N : ℝ) :=
          (mul_le_mul hB80 hpow_M (by positivity) (by positivity)).trans hlogN_lb
        have hNα := Real.rpow_le_rpow (by positivity) hN_big hα_pos.le
        rw [Real.mul_rpow hP₀_nn (by positivity), ← Real.rpow_mul (by positivity)] at hNα
        have hP₀_pow : (4096 : ℝ) ≤ P₀ ^ α := by
          have h1 : P₀ ^ α = Real.exp 12 := by
            dsimp only [P₀]
            rw [← Real.exp_mul, div_mul_cancel₀ _ hα_pos.ne']
          have h2 : (4096 : ℝ) ≤ Real.exp 12 := by
            have he2 : (25 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
            rw [show (12 : ℝ) = (12 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            calc (4096 : ℝ) ≤ (25 / 10 : ℝ) ^ 12 := by norm_num
              _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) he2 12
          linarith only [h1, h2]
        have he2 : (2 * 10 ^ 8 : ℝ) * α = 5 := by dsimp only [α]; norm_num
        rw [he2] at hNα
        have h1ε5 : (1 / ε) ^ (5 : ℝ) = (1 / ε) ^ (5 : ℕ) := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [h1ε5] at hNα
        have hNα' : 4096 * (1 / ε) ^ (5 : ℕ) ≤ (Real.log (N : ℝ)) ^ α :=
          (mul_le_mul_of_nonneg_right hP₀_pow (by positivity)).trans hNα
        have hε4_eq : (ε / 4) ^ (4 : ℝ) = ε ^ (4 : ℕ) / 256 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        have hmul := mul_le_mul_of_nonneg_left hNα' (by positivity : 0 ≤ (ε / 4) ^ (4 : ℝ))
        have hsimp : (ε / 4) ^ (4 : ℝ) * (4096 * (1 / ε) ^ (5 : ℕ)) = 16 / ε := by
          rw [hε4_eq]; field_simp [hε0.ne']; ring
        have hge8 : (8 : ℝ) ≤ 16 / ε := by
          rw [le_div_iff₀ hε0]
          linarith only [hε_half]
        linarith only [hmul, hsimp, hge8]
      linarith only [hterm1, hterm2]

/-- **Dvir–Liu / Babai–Kivva Row–Column Rigidity Upper Bound for Paley–Hadamard Matrices**
(**Theorem 6.2** of `arXiv:2103.05631`, `\label{thm:paley-hadamard-bound}`):
Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
There exist absolute real constants $c_1 > 0$ and $c_2 > 0$ such that for every $\varepsilon > 0$
and every finite field $F : \mathrm{Type}\ u$:
1. (**Paley Type I**) if $|F| \equiv 3 \pmod{4}$ and $d = |F| + 1$,
   $R_{\mathbb{C}}^{rc}(H_{\mathrm{I}}(F), \lfloor d / \exp(\varepsilon^{c_1} (\log d)^{c_2})
   \rfloor)
   \le d^{\varepsilon}$;
2. (**Paley Type II**) if $|F| \equiv 1 \pmod{4}$ and $d = 2(|F| + 1)$,
   $R_{\mathbb{C}}^{rc}(H_{\mathrm{II}}(F), \lfloor d / \exp(\varepsilon^{c_1} (\log d)^{c_2})
   \rfloor)
   \le d^{\varepsilon}$. -/
theorem dvirLiu_babaiKivva_paleyHadamard_rowColumnRigidity.{u} :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∀ (F : Type u) [Field F] [Fintype F],
          (Fintype.card F % 4 = 3 →
            let d : ℕ := Fintype.card F + 1
            (rowColumnRigidity
              ((PaperLib.Matrix.paleyTypeIBorderMatrix F).map (Int.castRingHom ℂ))
              ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ : ℝ) ≤ (d : ℝ) ^ ε) ∧
          (Fintype.card F % 4 = 1 →
            let d : ℕ := 2 * (Fintype.card F + 1)
            (rowColumnRigidity
              ((PaperLib.Matrix.paleyTypeIIBorderMatrix F).map (Int.castRingHom ℂ))
              ⌊(d : ℝ) / Real.exp (ε ^ c₁ * (Real.log (d : ℝ)) ^ c₂)⌋₊ : ℝ) ≤ (d : ℝ) ^ ε) := by
  obtain ⟨C₀, K₀, hC₀, hK₀, hDFT⟩ := rowColumnRigidity_dftMatrix_of_large_log
  obtain ⟨c₁, c₂, hc₁, hc₂, hall⟩ := paley_all_regimes_bound hC₀ hK₀ hDFT
  refine ⟨c₁, c₂, hc₁, hc₂, fun {ε} hε F _ _ ↦ ⟨fun hF3 ↦ ?_, fun hF1 ↦ ?_⟩⟩
  · have hd_eq : Fintype.card (Option F) = Fintype.card F + 1 := Fintype.card_option
    have hcases : Fintype.card (Option F) = 4 ∨ 8 ≤ Fintype.card (Option F) := by omega
    have h1 := hall hε ((PaperLib.Matrix.paleyTypeIBorderMatrix F).map (Int.castRingHom ℂ))
      (Fintype.card F - 1) hcases
      (by rw [hd_eq]; exact rowColumnRigidity_paleyTypeI_half_le_one hF3)
      (fun h4 ↦ rowColumnRigidity_paleyTypeI_card_three_one (by omega))
      (fun h8 ↦ ⟨by omega, by omega, fun r ↦ by
        have hanti := rowColumnRigidity_anti
          ((PaperLib.Matrix.paleyTypeIBorderMatrix F).map (Int.castRingHom ℂ))
          (by omega : 2 * r + 4 ≤ 4 * r + 8)
        have hred := rowColumnRigidity_paleyTypeI_le_dft_sq (by omega : Fintype.card F % 2 = 1) r
        omega⟩)
    simpa only [hd_eq] using h1
  · have hd_eq : Fintype.card (Option F × Fin 2) = 2 * (Fintype.card F + 1) := by
      simp [Fintype.card_option, Nat.mul_comm]
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hcases : Fintype.card (Option F × Fin 2) = 4 ∨ 8 ≤ Fintype.card (Option F × Fin 2) := by
      omega
    have h1 := hall hε ((PaperLib.Matrix.paleyTypeIIBorderMatrix F).map (Int.castRingHom ℂ))
      (Fintype.card F - 1) hcases
      (by rw [hd_eq]; exact rowColumnRigidity_paleyTypeII_half_le_one hF1)
      (fun h4 ↦ by omega)
      (fun h8 ↦ ⟨by omega, by omega, fun r ↦
        rowColumnRigidity_paleyTypeII_le_dft_sq (by omega : Fintype.card F % 2 = 1) r⟩)
    simpa only [hd_eq] using h1

end MainPaleyTheorem

end Papers.arxiv_2103_05631
