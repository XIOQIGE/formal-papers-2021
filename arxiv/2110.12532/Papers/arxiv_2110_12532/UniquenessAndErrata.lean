module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswathylakshmi P, Radha Krishna Ganti,
   "Fronthaul Compression for Uplink Massive MIMO using Matrix Decomposition", arXiv:2110.12532
   (v1), https://arxiv.org/abs/2110.12532, DOI: https://doi.org/10.1109/WCNC51071.2022.9771783.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2110_12532.DFTSystemModel

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Uniqueness of Matrix Decomposition and Source Discrepancies (Appendix Lemma 1)

Formalizes the repaired uniqueness theorem for the SU-MIMO matrix decomposition
`Y_sig = X_f F_L H_t` (Appendix Lemma 1, Eqs. (15)–(20)) together with explicit counterexamples
demonstrating the necessity of the hypotheses omitted from the statement of Appendix Lemma 1 in
Aswathylakshmi P and Radha Krishna Ganti, *Fronthaul Compression for Uplink Massive MIMO using
Matrix Decomposition* (`arXiv:2110.12532v1`).

## Main declarations

- `Papers.arxiv_2110_12532.vandermonde_row_expansion_coeff_ne_zero`: in the expansion of any
  lower row `m ≥ L` of `F_L` in terms of the top `L` Vandermonde rows `f_0, ..., f_{L-1}`, every
  expansion coefficient `a_i` is strictly nonzero.
- `Papers.arxiv_2110_12532.diagonal_mul_truncatedDFT_eq_mul_implies_scalar`: any intertwining
  relation `diag(D) * F_L = F_L * H*` with `0 < L < N` forces `D` and `H*` to be scalar multiples
  of the identity.
- `Papers.arxiv_2110_12532.appendix_lemma1_uniqueness`: repaired Appendix Lemma 1 (Eqs. (15)–(20))
  showing that under `0 < L < N`, non-vanishing diagonal symbols `xHat`, `xTilde`, and full row
  rank `rank(Ĥ) = L`, any two decompositions `diag(x̂) F_L Ĥ = diag(x̃) F_L H̃` satisfy
  `x̃ = λ⁻¹ • x̂` and `H̃ = λ • Ĥ` for some `λ ≠ 0`.
- `Papers.arxiv_2110_12532.counterexample_appendix_lemma1_eq_dim`,
  `counterexample_appendix_lemma1_zero_channel`, and `counterexample_appendix_lemma1_zero_data`:
  compiling counterexamples showing that omitting `L < N`, `rank(Ĥ) = L`, or non-vanishing of `x̂`
  invalidates the unguarded statement of Appendix Lemma 1.

## Source correspondence

- Appendix (`Uniqueness of the solution`), Lemma 1 & Eqs. (15)–(20):
  `vandermonde_row_expansion_coeff_ne_zero`, `diagonal_mul_truncatedDFT_eq_mul_implies_scalar`,
  `appendix_lemma1_uniqueness`.
- Source discrepancy witnesses (documented in `README.md#formalization-notes`):
  `counterexample_appendix_lemma1_eq_dim`, `counterexample_appendix_lemma1_zero_channel`,
  `counterexample_appendix_lemma1_zero_data`.
-/

public section

namespace Papers.arxiv_2110_12532

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### Non-Vanishing Vandermonde Row Expansion and Diagonal Intertwining -/

/-- **Non-vanishing Vandermonde row expansion coefficients (Eq. (19))**: for `L < N` and any row
`m : Fin N` with `L ≤ (m : ℕ)`, in the expansion
`(truncatedDFT N L) m = ∑ i : Fin L, a i • (truncatedDFT N L) (Fin.castLE (Nat.le_of_lt hLN) i)`,
every coefficient satisfies `a i ≠ 0`. Otherwise replacing row `i₀` by `m` would yield `L`
distinct rows of `truncatedDFT N L` whose `L × L` submatrix is singular, contradicting
`isUnit_submatrix_truncatedDFT`. -/
theorem vandermonde_row_expansion_coeff_ne_zero {N L : ℕ} (hLN : L < N)
    {m : Fin N} (hm : L ≤ (m : ℕ)) {a : Fin L → ℂ}
    (ha : (truncatedDFT N L) m =
      ∑ i : Fin L, a i • (truncatedDFT N L) (Fin.castLE (Nat.le_of_lt hLN) i))
    (i₀ : Fin L) :
    a i₀ ≠ 0 := by
  intro ha0
  let r : Fin L → Fin N := Function.update (Fin.castLE (Nat.le_of_lt hLN)) i₀ m
  have hr : Function.Injective r := by
    intro i j hij
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · exact hi.trans hj.symm
    · exfalso
      have hri : r i = m := by simp [r, hi]
      have hrj : r j = Fin.castLE (Nat.le_of_lt hLN) j := by simp [r, hj]
      have hval : (m : ℕ) = (j : ℕ) := congrArg Fin.val (hri.symm.trans (hij.trans hrj))
      omega
    · exfalso
      have hri : r i = Fin.castLE (Nat.le_of_lt hLN) i := by simp [r, hi]
      have hrj : r j = m := by simp [r, hj]
      have hval : (i : ℕ) = (m : ℕ) := congrArg Fin.val (hri.symm.trans (hij.trans hrj))
      omega
    · have hri : r i = Fin.castLE (Nat.le_of_lt hLN) i := by simp [r, hi]
      have hrj : r j = Fin.castLE (Nat.le_of_lt hLN) j := by simp [r, hj]
      exact Fin.castLE_injective (Nat.le_of_lt hLN) (hri.symm.trans (hij.trans hrj))
  have hunit : IsUnit ((truncatedDFT N L).submatrix r id) :=
    isUnit_submatrix_truncatedDFT (Nat.le_of_lt hLN) hr
  let w : Fin L → ℂ := Function.update a i₀ (-1)
  have hwM : w ᵥ* ((truncatedDFT N L).submatrix r id) = 0 := by
    ext l
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hterm0 : w i₀ * truncatedDFT N L (r i₀) l = -(truncatedDFT N L m l) := by
      simp [w, r]
    have hrest :
        (∑ i ∈ Finset.univ.erase i₀, w i * truncatedDFT N L (r i) l) =
          truncatedDFT N L m l := by
      have hsum := congrFun ha l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), ha0, zero_mul, zero_add]
        at hsum
      rw [hsum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [w, r, hne]
    rw [hterm0, hrest, neg_add_cancel]
  have hw0 : w = 0 := by
    calc w = w ᵥ* (1 : Matrix (Fin L) (Fin L) ℂ) := (Matrix.vecMul_one w).symm
      _ = w ᵥ* (((truncatedDFT N L).submatrix r id) * ↑hunit.unit⁻¹) := by
          rw [IsUnit.mul_val_inv]
      _ = (w ᵥ* ((truncatedDFT N L).submatrix r id)) ᵥ* ↑hunit.unit⁻¹ :=
          (Matrix.vecMul_vecMul w _ _).symm
      _ = 0 ᵥ* ↑hunit.unit⁻¹ := by rw [hwM]
      _ = 0 := Matrix.zero_vecMul _
  have hcontr : (-1 : ℂ) = 0 := by
    have h := congrFun hw0 i₀
    simp [w] at h
  norm_num at hcontr

/-- **Diagonal-to-scalar rigidity for `truncatedDFT` (Eqs. (17)–(20))**: if `0 < L < N` and
`Matrix.diagonal D * truncatedDFT N L = truncatedDFT N L * Hstar`, then `D` is constant and
`Hstar` is the corresponding scalar multiple of the identity matrix. -/
theorem diagonal_mul_truncatedDFT_eq_mul_implies_scalar {N L : ℕ} (hL : 0 < L) (hLN : L < N)
    {D : Fin N → ℂ} {Hstar : Matrix (Fin L) (Fin L) ℂ}
    (heq : Matrix.diagonal D * truncatedDFT N L = truncatedDFT N L * Hstar) :
    ∃ μ : ℂ, D = (fun _ ↦ μ) ∧ Hstar = μ • (1 : Matrix (Fin L) (Fin L) ℂ) := by
  have hrow : ∀ m : Fin N, (truncatedDFT N L) m ᵥ* Hstar = D m • (truncatedDFT N L) m := by
    intro m
    ext l
    have hml : D m * truncatedDFT N L m l = ∑ j, truncatedDFT N L m j * Hstar j l := by
      simpa [Matrix.mul_apply, Matrix.diagonal_apply] using congrFun (congrFun heq m) l
    simpa [Matrix.vecMul, dotProduct, mul_comm] using hml.symm
  let Mtop : Matrix (Fin L) (Fin L) ℂ :=
    (truncatedDFT N L).submatrix (Fin.castLE (Nat.le_of_lt hLN)) id
  have hunit : IsUnit Mtop := isUnit_topLeft_truncatedDFT (Nat.le_of_lt hLN)
  let m₀ : Fin N := ⟨L, hLN⟩
  let a : Fin L → ℂ := (truncatedDFT N L) m₀ ᵥ* ↑hunit.unit⁻¹
  have ha_vec : a ᵥ* Mtop = (truncatedDFT N L) m₀ := by
    calc a ᵥ* Mtop
        = ((truncatedDFT N L) m₀ ᵥ* ↑hunit.unit⁻¹) ᵥ* Mtop := rfl
      _ = (truncatedDFT N L) m₀ ᵥ* (↑hunit.unit⁻¹ * Mtop) :=
          Matrix.vecMul_vecMul _ _ _
      _ = (truncatedDFT N L) m₀ ᵥ* (1 : Matrix (Fin L) (Fin L) ℂ) := by
          rw [IsUnit.val_inv_mul]
      _ = (truncatedDFT N L) m₀ := Matrix.vecMul_one _
  have ha : (truncatedDFT N L) m₀ =
      ∑ i : Fin L, a i • (truncatedDFT N L) (Fin.castLE (Nat.le_of_lt hLN) i) := by
    rw [← ha_vec]
    ext l
    simp [Matrix.vecMul, dotProduct, Mtop, mul_comm]
  have ha_ne : ∀ i : Fin L, a i ≠ 0 :=
    vandermonde_row_expansion_coeff_ne_zero hLN le_rfl ha
  have hlin : (fun i : Fin L ↦ D m₀ * a i) ᵥ* Mtop =
      (fun i : Fin L ↦ a i * D (Fin.castLE (Nat.le_of_lt hLN) i)) ᵥ* Mtop := by
    have h1 : (truncatedDFT N L) m₀ ᵥ* Hstar = D m₀ • (truncatedDFT N L) m₀ := hrow m₀
    rw [ha] at h1
    ext l
    have h1l := congrFun h1 l
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum] at h1l
    simp_rw [Finset.sum_mul] at h1l
    have hlhs :
        (∑ i : Fin L, (D m₀ * a i) * Mtop i l) =
          ∑ x : Fin L, D m₀ * (a x * truncatedDFT N L (Fin.castLE (Nat.le_of_lt hLN) x) l) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Mtop, Matrix.submatrix_apply, id_eq]
      ring
    have hrhs :
        (∑ i : Fin L, (a i * D (Fin.castLE (Nat.le_of_lt hLN) i)) * Mtop i l) =
          ∑ x : Fin L, ∑ x_1 : Fin L,
            a x_1 * truncatedDFT N L (Fin.castLE (Nat.le_of_lt hLN) x_1) x * Hstar x l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_l := congrFun (hrow (Fin.castLE (Nat.le_of_lt hLN) i)) l
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hi_l
      calc (a i * D (Fin.castLE (Nat.le_of_lt hLN) i)) * Mtop i l
          = a i * (D (Fin.castLE (Nat.le_of_lt hLN) i) *
              truncatedDFT N L (Fin.castLE (Nat.le_of_lt hLN) i) l) := by
              simp only [Mtop, Matrix.submatrix_apply, id_eq]
              ring
        _ = a i * ∑ x : Fin L,
              truncatedDFT N L (Fin.castLE (Nat.le_of_lt hLN) i) x * Hstar x l := by
              rw [← hi_l]
        _ = ∑ x : Fin L,
              a i * truncatedDFT N L (Fin.castLE (Nat.le_of_lt hLN) i) x * Hstar x l := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ by ring
    simp only [Matrix.vecMul, dotProduct]
    rw [hlhs, hrhs]
    exact h1l.symm
  have hcoeff_eq : ∀ i : Fin L, D m₀ * a i = a i * D (Fin.castLE (Nat.le_of_lt hLN) i) := by
    have hcancel := congrArg (fun v ↦ v ᵥ* (↑hunit.unit⁻¹ : Matrix (Fin L) (Fin L) ℂ)) hlin
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, IsUnit.mul_val_inv, Matrix.vecMul_one,
      Matrix.vecMul_one] at hcancel
    exact congrFun hcancel
  let μ : ℂ := D m₀
  have hD_top : ∀ i : Fin L, D (Fin.castLE (Nat.le_of_lt hLN) i) = μ := by
    intro i
    have hci : a i * D (Fin.castLE (Nat.le_of_lt hLN) i) = a i * μ := by
      rw [← hcoeff_eq i, mul_comm]
    exact mul_left_cancel₀ (ha_ne i) hci
  have hHstar : Hstar = μ • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    have hMtop_H : Mtop * Hstar = Mtop * (μ • (1 : Matrix (Fin L) (Fin L) ℂ)) := by
      ext i l
      have hil := congrFun (hrow (Fin.castLE (Nat.le_of_lt hLN) i)) l
      simp only [Matrix.mul_apply, Mtop, Matrix.submatrix_apply, id_eq, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hil
      rw [hil, hD_top i, mul_comm]
    calc Hstar = (1 : Matrix (Fin L) (Fin L) ℂ) * Hstar := (Matrix.one_mul _).symm
      _ = ((↑hunit.unit⁻¹ : Matrix (Fin L) (Fin L) ℂ) * Mtop) * Hstar := by
          rw [IsUnit.val_inv_mul]
      _ = (↑hunit.unit⁻¹ : Matrix (Fin L) (Fin L) ℂ) * (Mtop * Hstar) := Matrix.mul_assoc _ _ _
      _ = (↑hunit.unit⁻¹ : Matrix (Fin L) (Fin L) ℂ) *
            (Mtop * (μ • (1 : Matrix (Fin L) (Fin L) ℂ))) := by rw [hMtop_H]
      _ = ((↑hunit.unit⁻¹ : Matrix (Fin L) (Fin L) ℂ) * Mtop) *
            (μ • (1 : Matrix (Fin L) (Fin L) ℂ)) := (Matrix.mul_assoc _ _ _).symm
      _ = μ • (1 : Matrix (Fin L) (Fin L) ℂ) := by rw [IsUnit.val_inv_mul, Matrix.one_mul]
  refine ⟨μ, ?_, hHstar⟩
  ext m
  have hm0 := congrFun (hrow m) ⟨0, hL⟩
  rw [hHstar] at hm0
  simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Pi.smul_apply, truncatedDFT_apply, mul_zero, pow_zero, mul_one, one_mul] at hm0
  exact hm0.symm

/-! ### Repaired Appendix Lemma 1 (Eqs. (15)–(20)) -/

/-- **Uniqueness of the SU-MIMO Matrix Decomposition (Repaired Appendix Lemma 1, Eqs. (15)–(20))**:
Assume `0 < L < N`, non-vanishing diagonal symbols `xHat m ≠ 0` and `xTilde m ≠ 0` for all
`m : Fin N`, and full row rank `HHat.rank = L` for `HHat : Matrix (Fin L) (Fin Nr) ℂ`. If
`Matrix.diagonal xHat * truncatedDFT N L * HHat =`
`Matrix.diagonal xTilde * truncatedDFT N L * HTilde`, then there exists `lam : ℂ` with `lam ≠ 0`,
`xTilde = lam⁻¹ • xHat`, and `HTilde = lam • HHat`. -/
theorem appendix_lemma1_uniqueness {N L Nr : ℕ} (hL : 0 < L) (hLN : L < N)
    {xHat xTilde : Fin N → ℂ} {HHat HTilde : Matrix (Fin L) (Fin Nr) ℂ}
    (hxHat : ∀ m : Fin N, xHat m ≠ 0) (hxTilde : ∀ m : Fin N, xTilde m ≠ 0)
    (hrank : HHat.rank = L)
    (heq : Matrix.diagonal xHat * truncatedDFT N L * HHat =
      Matrix.diagonal xTilde * truncatedDFT N L * HTilde) :
    ∃ lam : ℂ, lam ≠ 0 ∧ xTilde = lam⁻¹ • xHat ∧ HTilde = lam • HHat := by
  have hvecMul : Function.Injective HHat.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective HHat).mp
      (by simpa only [Fintype.card_fin] using hrank)
  have hright : HHat * HHat.pinv = (1 : Matrix (Fin L) (Fin L) ℂ) := by
    ext i j
    have hrow : ∀ v : Fin L → ℂ, v ᵥ* (HHat * HHat.pinv) = v := by
      intro v
      apply hvecMul
      calc (v ᵥ* (HHat * HHat.pinv)) ᵥ* HHat
          = v ᵥ* ((HHat * HHat.pinv) * HHat) := Matrix.vecMul_vecMul v _ _
        _ = v ᵥ* HHat := by rw [HHat.mul_pinv_mul_self]
    have hij := congrFun (hrow (Pi.single i 1)) j
    simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hij
    simpa [Matrix.one_apply, eq_comm] using hij
  let D : Fin N → ℂ := fun m ↦ xHat m / xTilde m
  let Hstar : Matrix (Fin L) (Fin L) ℂ := HTilde * HHat.pinv
  have hdiag_mul : Matrix.diagonal xTilde * Matrix.diagonal D = Matrix.diagonal xHat := by
    ext m m'
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hmm : m = m'
    · subst hmm
      simp [D, mul_div_cancel₀ _ (hxTilde m)]
    · simp [hmm]
  have hintertwine : Matrix.diagonal D * truncatedDFT N L = truncatedDFT N L * Hstar := by
    have hmul := congrArg (fun M ↦ M * HHat.pinv) heq
    have hlhs :
        (Matrix.diagonal xHat * truncatedDFT N L * HHat) * HHat.pinv =
          Matrix.diagonal xTilde * (Matrix.diagonal D * truncatedDFT N L) := by
      calc (Matrix.diagonal xHat * truncatedDFT N L * HHat) * HHat.pinv
          = Matrix.diagonal xHat * truncatedDFT N L * (HHat * HHat.pinv) := by
              rw [Matrix.mul_assoc]
        _ = Matrix.diagonal xHat * truncatedDFT N L := by
              rw [hright, Matrix.mul_one]
        _ = (Matrix.diagonal xTilde * Matrix.diagonal D) * truncatedDFT N L := by
              rw [hdiag_mul]
        _ = Matrix.diagonal xTilde * (Matrix.diagonal D * truncatedDFT N L) := by
              rw [Matrix.mul_assoc]
    have hrhs :
        (Matrix.diagonal xTilde * truncatedDFT N L * HTilde) * HHat.pinv =
          Matrix.diagonal xTilde * (truncatedDFT N L * Hstar) := by
      simp only [Hstar, Matrix.mul_assoc]
    rw [hlhs, hrhs] at hmul
    ext m l
    have hml : xTilde m * (Matrix.diagonal D * truncatedDFT N L) m l =
        xTilde m * (truncatedDFT N L * Hstar) m l := by
      simpa [Matrix.mul_apply, Matrix.diagonal_apply] using congrFun (congrFun hmul m) l
    exact mul_left_cancel₀ (hxTilde m) hml
  obtain ⟨lam, hD, _hHstar⟩ := diagonal_mul_truncatedDFT_eq_mul_implies_scalar hL hLN hintertwine
  have hN : 0 < N := Nat.zero_lt_of_lt hLN
  let m₀ : Fin N := ⟨0, hN⟩
  have hlam_ne : lam ≠ 0 := by
    have h0 : D m₀ = lam := congrFun hD m₀
    rw [← h0]
    exact div_ne_zero (hxHat m₀) (hxTilde m₀)
  have hx_rel : xTilde = lam⁻¹ • xHat := by
    ext m
    have hm : xHat m / xTilde m = lam := congrFun hD m
    have hmul : xHat m = lam * xTilde m := (div_eq_iff (hxTilde m)).mp hm
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hmul, inv_mul_cancel_left₀ hlam_ne]
  have hH_rel : HTilde = lam • HHat := by
    have hsub :
        (Matrix.diagonal xHat * truncatedDFT N L) * HHat =
          (Matrix.diagonal xHat * truncatedDFT N L) * (lam⁻¹ • HTilde) := by
      have hdiag_smul : Matrix.diagonal xTilde = lam⁻¹ • Matrix.diagonal xHat := by
        rw [hx_rel]
        ext m m'
        simp [Matrix.diagonal_apply]
      rw [heq, hdiag_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    have hHHat_eq : HHat = lam⁻¹ • HTilde := by
      ext l r
      have hcol :
          (Matrix.diagonal xHat * truncatedDFT N L).mulVec (fun i ↦ HHat i r) =
            (Matrix.diagonal xHat * truncatedDFT N L).mulVec (fun i ↦ (lam⁻¹ • HTilde) i r) := by
        ext m
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hsub m) r
      have hinj : Function.Injective (Matrix.diagonal xHat * truncatedDFT N L).mulVec := by
        intro u v huv
        apply mulVec_truncatedDFT_injective (Nat.le_of_lt hLN)
        ext m
        have hm := congrFun huv m
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
          Matrix.mulVec_diagonal] at hm
        exact mul_left_cancel₀ (hxHat m) hm
      exact congrFun (hinj hcol) l
    rw [hHHat_eq, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
  exact ⟨lam, hlam_ne, hx_rel, hH_rel⟩

/-! ### Source Discrepancy Counterexamples for Omitted Hypotheses in Appendix Lemma 1 -/

private lemma dftRoot_two_eq_neg_one : dftRoot 2 = -1 := by
  have hprim : IsPrimitiveRoot (dftRoot 2) 2 := isPrimitiveRoot_dftRoot 2
  have hsq : dftRoot 2 ^ 2 = 1 := hprim.pow_eq_one
  have hne : dftRoot 2 ≠ 1 := hprim.ne_one (by decide)
  have hfac : (dftRoot 2 - 1) * (dftRoot 2 + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) hne
  · exact eq_neg_of_add_eq_zero_left h2

/-- **Counterexample 1 (Failure when `L = N`, violating `L < N`)**: for `N = 2, L = 2, N_r = 2`,
`x̂ = (1, 1)`, `x̃ = (1, -1)`, `Ĥ = I_2`, and `H̃ = [[0, 1], [1, 0]]` satisfy all non-vanishing
and full-rank conditions and `diag(x̂) F_2 Ĥ = diag(x̃) F_2 H̃`, yet `x̃` is not a scalar multiple
of `x̂`. -/
theorem counterexample_appendix_lemma1_eq_dim :
    let xHat : Fin 2 → ℂ := ![1, 1]
    let xTilde : Fin 2 → ℂ := ![1, -1]
    let HHat : Matrix (Fin 2) (Fin 2) ℂ := 1
    let HTilde : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    (∀ m : Fin 2, xHat m ≠ 0) ∧
      (∀ m : Fin 2, xTilde m ≠ 0) ∧
      HHat.rank = 2 ∧
      Matrix.diagonal xHat * truncatedDFT 2 2 * HHat =
        Matrix.diagonal xTilde * truncatedDFT 2 2 * HTilde ∧
      ¬ ∃ lam : ℂ, lam ≠ 0 ∧ xTilde = lam⁻¹ • xHat ∧ HTilde = lam • HHat := by
  intro xHat xTilde HHat HTilde
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m
    fin_cases m <;> norm_num [xHat]
  · intro m
    fin_cases m <;> norm_num [xTilde]
  · exact Matrix.rank_one
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xHat, xTilde, HHat, HTilde, Matrix.mul_apply, Fin.sum_univ_two,
        dftRoot_two_eq_neg_one]
  · rintro ⟨lam, _hlam, hx, _hH⟩
    have h0 : (1 : ℂ) = lam⁻¹ * 1 := congrFun hx 0
    have h1 : (-1 : ℂ) = lam⁻¹ * 1 := congrFun hx 1
    rw [← h0] at h1
    norm_num at h1

/-- **Counterexample 2 (Failure when `rank(Ĥ) < L`)**: for `N = 2, L = 1, N_r = 1`, `x̂ = (1, 1)`,
`x̃ = (1, 2)`, and `Ĥ = H̃ = 0` satisfy `diag(x̂) F_1 Ĥ = diag(x̃) F_1 H̃ = 0` with non-vanishing
`x̂, x̃`, yet `x̃` is not a scalar multiple of `x̂`. -/
theorem counterexample_appendix_lemma1_zero_channel :
    let xHat : Fin 2 → ℂ := ![1, 1]
    let xTilde : Fin 2 → ℂ := ![1, 2]
    let HHat : Matrix (Fin 1) (Fin 1) ℂ := 0
    let HTilde : Matrix (Fin 1) (Fin 1) ℂ := 0
    (∀ m : Fin 2, xHat m ≠ 0) ∧
      (∀ m : Fin 2, xTilde m ≠ 0) ∧
      HHat.rank ≠ 1 ∧
      Matrix.diagonal xHat * truncatedDFT 2 1 * HHat =
        Matrix.diagonal xTilde * truncatedDFT 2 1 * HTilde ∧
      ¬ ∃ lam : ℂ, lam ≠ 0 ∧ xTilde = lam⁻¹ • xHat ∧ HTilde = lam • HHat := by
  intro xHat xTilde HHat HTilde
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m
    fin_cases m <;> norm_num [xHat]
  · intro m
    fin_cases m <;> norm_num [xTilde]
  · simp [HHat]
  · simp [HHat, HTilde]
  · rintro ⟨lam, _hlam, hx, _hH⟩
    have h0 : (1 : ℂ) = lam⁻¹ * 1 := congrFun hx 0
    have h1 : (2 : ℂ) = lam⁻¹ * 1 := congrFun hx 1
    rw [← h0] at h1
    norm_num at h1

/-- **Counterexample 3 (Failure when `x̂` has zero entries)**: for `N = 2, L = 1, N_r = 1`,
`x̂ = x̃ = 0`, `Ĥ = I_1` (`rank(Ĥ) = 1`), and `H̃ = 0` satisfy
`diag(x̂) F_1 Ĥ = diag(x̃) F_1 H̃ = 0`, yet no `lam ≠ 0` satisfies `H̃ = lam • Ĥ`. -/
theorem counterexample_appendix_lemma1_zero_data :
    let xHat : Fin 2 → ℂ := 0
    let xTilde : Fin 2 → ℂ := 0
    let HHat : Matrix (Fin 1) (Fin 1) ℂ := 1
    let HTilde : Matrix (Fin 1) (Fin 1) ℂ := 0
    (¬ ∀ m : Fin 2, xHat m ≠ 0) ∧
      HHat.rank = 1 ∧
      Matrix.diagonal xHat * truncatedDFT 2 1 * HHat =
        Matrix.diagonal xTilde * truncatedDFT 2 1 * HTilde ∧
      ¬ ∃ lam : ℂ, lam ≠ 0 ∧ xTilde = lam⁻¹ • xHat ∧ HTilde = lam • HHat := by
  intro xHat xTilde HHat HTilde
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact h 0 rfl
  · exact Matrix.rank_one
  · simp [xHat, xTilde]
  · rintro ⟨lam, hlam, _hx, hH⟩
    have h00 := congrFun (congrFun hH 0) 0
    simp [HHat, HTilde] at h00
    exact hlam h00.symm

end Papers.arxiv_2110_12532
