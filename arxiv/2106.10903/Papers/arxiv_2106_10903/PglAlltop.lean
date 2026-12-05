module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Yan, Junling Zhou, "Infinite
   Families of Linear Codes Supporting More t-Designs", arXiv:2106.10903,
   https://arxiv.org/abs/2106.10903, DOI: https://doi.org/10.1109/tit.2022.3156072. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10903.PglStabilizer

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Extension

/-!
# Section 5.3 Fixed-Point and Cycle Classification (Lemmas 5.10 and 5.11)

This module formalizes Lemmas 5.10 and 5.11 of Qianqian Yan and Junling Zhou (`arXiv:2106.10903`)
over finite fields $F = \mathrm{GF}(q)$ and $E = \mathrm{GF}(q^2)$ with $q = 2^m$ and $m$ odd:
1. Projective involution conjugacy and fixed-point uniqueness over characteristic-$2$ finite
   fields (`pgl_involution_conj_upper`).
2. Lemma 5.10: any non-identity element of $\mathrm{PGL}(2, F)$ stabilizing a $5$-subset of
   $\mathbb{P}_F(F^2)$ has order $2$, a unique fixed point $\gamma$, and $2$-cycles partitioning
   the remaining $q$ points (`pgl_orderOf_and_fixedPoint_of_card_five_fixed`,
   `pgl_exists_two_cycles_of_card_five_fixed`, `pgl_eq_five_tuple_of_card_five_fixed`).
3. Lemma 5.11: pullback to `stabUnitCircle F E` on $U_{q+1}$, showing every $5$-subset fixed by a
   non-identity element of $\mathrm{Stab}_{U_{q+1}}$ has the form
   $h(\{\alpha, \alpha^{-1}, \beta, \beta^{-1}, 1\})$
   (`exists_stabUnitCircle_image_eq_of_card_five_fixed`).

Alltop's short-orbit block family, stabilizer order $4$, and the Keranen–Kreher block count
$\binom{q + 1}{4}$ are proved in `Papers.arxiv_2106_10903.PglAlltopCount`.

## Main declarations

* `pgl_involution_conj_upper`
* `pgl_orderOf_and_fixedPoint_of_card_five_fixed`
* `pgl_exists_two_cycles_of_card_five_fixed`
* `pgl_eq_five_tuple_of_card_five_fixed`
* `exists_stabUnitCircle_image_eq_of_card_five_fixed`

## Source correspondence

* `main.tex`, Subsection 5.3, lines 936–974:
  - Table 3 (involution conjugacy & fixed point): `pgl_involution_conj_upper`.
  - Lemma ``: `pgl_orderOf_and_fixedPoint_of_card_five_fixed`,
    `pgl_exists_two_cycles_of_card_five_fixed`, `pgl_eq_five_tuple_of_card_five_fixed`.
  - Lemma ``: `exists_stabUnitCircle_image_eq_of_card_five_fixed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_10903

open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise

section FixedPointsAndOrbits

private lemma alltop_pos_of_card_eq_two_pow {K : Type*} [Field K] [Fintype K] {k : ℕ}
    (hK : Fintype.card K = 2 ^ k) : 1 ≤ k := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  by_contra hk; obtain rfl : k = 0 := by omega
  simp at hK; omega

private lemma alltop_two_le_card_of_eq_two_pow {K : Type*} [Field K] [Fintype K] {k : ℕ}
    (hK : Fintype.card K = 2 ^ k) : 2 ≤ Fintype.card K :=
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (alltop_pos_of_card_eq_two_pow hK)
    _ = Fintype.card K := hK.symm

private lemma alltop_charP_two_of_card_eq_two_pow {K : Type*} [Field K] [Fintype K] {k : ℕ}
    (hK : Fintype.card K = 2 ^ k) : CharP K 2 := by
  let p := ringChar K
  have hp : p.Prime := CharP.char_is_prime K p
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, _, hn⟩ := FiniteField.card K p
  have hdvd : p ∣ 2 ^ k := hK ▸ hn ▸ dvd_pow_self p n.ne_zero
  have hp2 : p = 2 :=
    ((Nat.dvd_prime Nat.prime_two).mp (Nat.Prime.dvd_of_dvd_pow hp hdvd)).resolve_left hp.ne_one
  exact hp2 ▸ inferInstance

private lemma alltop_eq_projInfty_or_exists_projChart {K : Type*} [Field K] (p : ℙ K (Fin 2 → K)) :
    p = CircleGeometry.projInfty K ∨ ∃ x : K, p = CircleGeometry.projChart x := by
  induction p using Projectivization.ind with | h v hv =>
  by_cases hv1 : v 1 = 0
  · left; rw [CircleGeometry.projInfty_def]
    exact (Projectivization.mk_eq_mk_iff' K v ![1, 0] hv _).mpr
      ⟨v 0, funext <| Fin.forall_fin_two.mpr ⟨by simp, by simp [hv1]⟩⟩
  · right; refine ⟨v 0 / v 1, ?_⟩; rw [CircleGeometry.projChart_def]
    exact (Projectivization.mk_eq_mk_iff' K v ![v 0 / v 1, 1] hv _).mpr
      ⟨v 1, funext <| Fin.forall_fin_two.mpr ⟨by simp [mul_div_cancel₀ _ hv1], by simp⟩⟩

private lemma alltop_not_dvd_two_pow_sub_one_of_odd {m : ℕ} (hm : Odd m) :
    ¬ 3 ∣ 2 ^ m - 1 ∧ ¬ 5 ∣ 2 ^ m - 1 ∧ ¬ 5 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ := hm
  have hpow3 : ∀ n : ℕ, 2 ^ (2 * n + 1) % 3 = 2 := fun n ↦ by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]; decide
  have hpow5 : ∀ n : ℕ, 2 ^ (2 * n + 1) % 5 = 2 ∨ 2 ^ (2 * n + 1) % 5 = 3 := fun n ↦ by
    induction n with
    | zero => left; decide
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> [right; left] <;> decide
  have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by omega)
  have h3 := hpow3 k; have h5 := hpow5 k
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · have hmod : (2 ^ (2 * k + 1) - 1) % 3 = 0 := by rw [hd]; omega
    have hmod' : 2 ^ (2 * k + 1) % 3 = ((2 ^ (2 * k + 1) - 1) + 1) % 3 := by
      rw [Nat.sub_add_cancel hpos]
    rw [Nat.add_mod, hmod, h3] at hmod'; revert hmod'; decide
  · have hmod : (2 ^ (2 * k + 1) - 1) % 5 = 0 := by rw [hd]; omega
    have hmod' : 2 ^ (2 * k + 1) % 5 = ((2 ^ (2 * k + 1) - 1) + 1) % 5 := by
      rw [Nat.sub_add_cancel hpos]
    rw [Nat.add_mod, hmod] at hmod'
    rcases h5 with h5 | h5 <;> rw [h5] at hmod' <;> revert hmod' <;> decide
  · have hmod := congrArg (· % 5) (show 2 ^ (2 * k + 1) + 1 = 5 * d by omega)
    rw [Nat.add_mod, Nat.mul_mod_right] at hmod
    rcases h5 with h5 | h5 <;> rw [h5] at hmod <;> omega

private lemma alltop_quad_eq_zero_of_gl {K : Type*} [Field K] [CharP K 2] (M : GL (Fin 2) K) :
    M.1 ^ 2 + (M.1.trace • (1 : Matrix (Fin 2) (Fin 2) K)) * M.1 +
      (M.1.det • (1 : Matrix (Fin 2) (Fin 2) K)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Algebra.smul_mul_assoc, one_mul, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.det_fin_two, Matrix.trace_fin_two, sq,
      Fin.sum_univ_two, smul_eq_mul, Matrix.zero_apply, ite_true, mul_one, CharTwo.sub_eq_add]
  · calc M.1 0 0 * M.1 0 0 + M.1 0 1 * M.1 1 0 +
          (M.1 0 0 + M.1 1 1) * M.1 0 0 + (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0)
      _ = (M.1 0 0 * M.1 0 0 + M.1 0 0 * M.1 0 0) +
          (M.1 0 1 * M.1 1 0 + M.1 0 1 * M.1 1 0) +
          (M.1 1 1 * M.1 0 0 + M.1 0 0 * M.1 1 1) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero, mul_comm]
  · change M.1 0 0 * M.1 0 1 + M.1 0 1 * M.1 1 1 + (M.1 0 0 + M.1 1 1) * M.1 0 1 +
      (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0) * 0 = 0
    calc M.1 0 0 * M.1 0 1 + M.1 0 1 * M.1 1 1 + (M.1 0 0 + M.1 1 1) * M.1 0 1 +
          (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0) * 0
      _ = (M.1 0 0 * M.1 0 1 + M.1 0 0 * M.1 0 1) +
          (M.1 0 1 * M.1 1 1 + M.1 0 1 * M.1 1 1) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero]
  · change M.1 1 0 * M.1 0 0 + M.1 1 1 * M.1 1 0 + (M.1 0 0 + M.1 1 1) * M.1 1 0 +
      (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0) * 0 = 0
    calc M.1 1 0 * M.1 0 0 + M.1 1 1 * M.1 1 0 + (M.1 0 0 + M.1 1 1) * M.1 1 0 +
          (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0) * 0
      _ = (M.1 1 0 * M.1 0 0 + M.1 1 0 * M.1 0 0) +
          (M.1 1 1 * M.1 1 0 + M.1 1 1 * M.1 1 0) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero]
  · calc M.1 1 0 * M.1 0 1 + M.1 1 1 * M.1 1 1 +
          (M.1 0 0 + M.1 1 1) * M.1 1 1 + (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0)
      _ = (M.1 1 1 * M.1 1 1 + M.1 1 1 * M.1 1 1) +
          (M.1 0 0 * M.1 1 1 + M.1 0 0 * M.1 1 1) +
          (M.1 1 0 * M.1 0 1 + M.1 1 0 * M.1 0 1) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero, mul_comm]

/-- Every non-identity involution $f \in \mathrm{PGL}(2, F)$ over a finite field of order $2^m$
is conjugate to the upper-triangular shear $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, has a
unique fixed point on $\mathbb{P}_F(F^2)$, and swaps all other points in $2$-cycles. -/
theorem pgl_involution_conj_upper {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m) {f : PGL(2, F)} (hf1 : f ≠ 1) (hf2 : f ^ 2 = 1) :
    ∃ h : PGL(2, F),
      h * f * h⁻¹ = Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mk''
        (Matrix.of ![![1, 1], ![0, 1]]) (by simp [Matrix.det_fin_two])) ∧
      (∃! γ : ℙ F (Fin 2 → F), f • γ = γ) ∧
      (∀ p : ℙ F (Fin 2 → F), f • p ≠ p → f • (f • p) = p) := by
  classical
  have _ : CharP F 2 := alltop_charP_two_of_card_eq_two_pow hF
  obtain ⟨M, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective f
  have hMc : M ∉ Subgroup.center (GL (Fin 2) F) := mt Matrix.ProjGenLinGroup.mk_eq_one.mpr hf1
  have hf2' := hf2
  rw [sq, ← map_mul, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hf2'
  obtain ⟨c, hc⟩ := hf2'
  have hM2 : M.1 ^ 2 = c • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [sq, ← Units.val_mul, ← hc]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar]
  have htr : M.1.trace = 0 := by
    have hch := alltop_quad_eq_zero_of_gl M; rw [hM2] at hch; by_contra htr0
    have hsum : (M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) * M.1 +
        (c + M.1.det) • (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
      calc (M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) * M.1 +
            (c + M.1.det) • (1 : Matrix (Fin 2) (Fin 2) F)
        _ = (c • (1 : Matrix (Fin 2) (Fin 2) F) +
              (M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) * M.1) +
              (M.1.det • (1 : Matrix (Fin 2) (Fin 2) F)) := by rw [add_smul]; abel
        _ = 0 := hch
    have hlin : (M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) * M.1 =
        (c + M.1.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i j; exact CharTwo.add_eq_zero.mp (congrFun (congrFun hsum i) j)
    have hMscal : M.1 = ((c + M.1.det) / M.1.trace) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i j; have hij := congrFun (congrFun hlin i) j
      simp only [Algebra.smul_mul_assoc, one_mul, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero] at hij ⊢
      split_ifs with h
      · subst h; simp only [↓reduceIte] at hij
        exact eq_div_of_mul_eq htr0 (mul_comm (M.1 i i) M.1.trace ▸ hij)
      · simp only [h, ↓reduceIte] at hij; exact (mul_eq_zero.mp hij).resolve_left htr0
    exact hMc (Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
      ⟨(c + M.1.det) / M.1.trace, by
        ext i j; have hij := congrFun (congrFun hMscal i) j
        fin_cases i <;> fin_cases j <;> simpa [Matrix.scalar] using hij.symm⟩)
  obtain ⟨lam, hlam⟩ := FiniteField.isSquare_of_char_two
    (ringChar.eq_iff.mpr (inferInstance : CharP F 2)) M.1.det
  have hlam' : lam ^ 2 = M.1.det := by simpa [sq] using hlam.symm
  have hlam0 : lam ≠ 0 := fun h0 ↦ M.det.ne_zero (by simpa [h0] using hlam'.symm)
  let N := M.1 + lam • (1 : Matrix (Fin 2) (Fin 2) F)
  have hM_sq_eq : N ^ 2 = 0 := by
    have hch := alltop_quad_eq_zero_of_gl M
    rw [htr, zero_smul, Matrix.zero_mul, add_zero, ← hlam'] at hch
    have hmul : M.1 * (lam • (1 : Matrix (Fin 2) (Fin 2) F)) = lam • M.1 := by
      simp [Algebra.mul_smul_comm]
    have hmul2 : (lam • (1 : Matrix (Fin 2) (Fin 2) F)) * M.1 = lam • M.1 := by
      simp [Algebra.smul_mul_assoc]
    have hsq : (lam • (1 : Matrix (Fin 2) (Fin 2) F)) * (lam • (1 : Matrix (Fin 2) (Fin 2) F)) =
        lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) F) := by simp [Algebra.mul_smul_comm, smul_smul, sq]
    dsimp only [N]; rw [sq, add_mul, mul_add, mul_add, ← sq, hmul, hmul2, hsq]
    have h2 : (lam • M.1 + lam • M.1) = 0 := by ext i j; simp [CharTwo.add_self_eq_zero]
    calc (M.1 ^ 2 + lam • M.1) + (lam • M.1 + lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) F))
      _ = (M.1 ^ 2 + lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) F)) + (lam • M.1 + lam • M.1) := by
          abel
      _ = 0 := by rw [hch, h2, add_zero]
  have hN_ne : N ≠ 0 := fun h0 ↦
    hMc (Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
      ⟨lam, by
        ext i j; have h0' := CharTwo.add_eq_zero.mp (congrFun (congrFun h0 i) j)
        fin_cases i <;> fin_cases j <;> simpa [Matrix.scalar] using h0'.symm⟩)
  obtain ⟨w, hw⟩ : ∃ w : Fin 2 → F, N.mulVec w ≠ 0 := by
    by_contra! hall; apply hN_ne; ext i j
    simpa [N, Matrix.mulVec_single_one] using congrFun (hall (Pi.single j 1)) i
  let v : Fin 2 → F := lam⁻¹ • N.mulVec w
  have hv0 : v ≠ 0 := smul_ne_zero (inv_ne_zero hlam0) hw
  have hNv : N.mulVec (N.mulVec w) = 0 := by
    rw [Matrix.mulVec_mulVec, ← sq, hM_sq_eq, Matrix.zero_mulVec]
  have hMv : M.1.mulVec v = lam • v := by
    have hM0 : M.1.mulVec (N.mulVec w) = lam • N.mulVec w := by
      ext i; have hi := congrFun hNv i
      have hadd : M.1.mulVec (N.mulVec w) i + lam * N.mulVec w i = 0 := by
        simpa [N, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, mul_add] using hi
      exact CharTwo.add_eq_zero.mp hadd
    ext i; simp [v, Matrix.mulVec_smul, hM0, mul_left_comm]
  have hMw : M.1.mulVec w = lam • (w + v) := by
    have hv_eq : lam • v = N.mulVec w := by simp [v, smul_smul, mul_inv_cancel₀ hlam0]
    rw [smul_add, hv_eq]; ext i
    have hi : M.1.mulVec w i + lam * w i = N.mulVec w i := by
      simp [N, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    calc M.1.mulVec w i = (M.1.mulVec w i + lam * w i) + lam * w i := by
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = lam * w i + N.mulVec w i := by rw [hi, add_comm]
  have hw_nlin : ∀ a : F, a • v ≠ w := fun a ha ↦ by
    apply hv0
    have h1 : lam • (w + v) = a • (lam • v) :=
      hMw.symm.trans (by rw [← ha, Matrix.mulVec_smul, hMv])
    ext i
    have hi : lam * (a * v i + v i) = a * (lam * v i) := by simpa [← ha] using congrFun h1 i
    have hsum : lam * (a * v i) + lam * v i = lam * (a * v i) + 0 := by
      simpa [mul_add, mul_left_comm, mul_comm, add_zero] using hi
    exact (mul_eq_zero.mp (add_left_cancel hsum)).resolve_left hlam0
  let B : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ if j = 0 then v i else w i
  have hdetB : B.det ≠ 0 := by
    have hvw_ne : v 0 * w 1 ≠ v 1 * w 0 := fun heq ↦ by
      by_cases hv1 : v 1 = 0
      · have hv0' : v 0 ≠ 0 := fun h0 ↦ hv0 (funext <| Fin.forall_fin_two.mpr ⟨h0, hv1⟩)
        have hw1 : w 1 = 0 := (mul_eq_zero.mp (by simpa [hv1] using heq)).resolve_left hv0'
        exact hw_nlin (w 0 / v 0) (funext <| Fin.forall_fin_two.mpr
          ⟨by simp [div_mul_cancel₀ _ hv0'], by simp [hv1, hw1]⟩)
      · exact hw_nlin (w 1 / v 1) (funext <| Fin.forall_fin_two.mpr
          ⟨by
            have h0 : w 1 / v 1 * v 0 = w 0 := by
              rw [div_mul_eq_mul_div, div_eq_iff hv1, mul_comm (w 1) (v 0), heq, mul_comm]
            simpa using h0, by simp [div_mul_cancel₀ _ hv1]⟩)
    rw [Matrix.det_fin_two]
    change v 0 * w 1 - w 0 * v 1 ≠ 0
    rwa [mul_comm (w 0) (v 1), sub_ne_zero]
  let gB : GL (Fin 2) F := Matrix.GeneralLinearGroup.mk'' B (isUnit_iff_ne_zero.mpr hdetB)
  let U : GL (Fin 2) F := Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![1, 1], ![0, 1]])
    (by simp [Matrix.det_fin_two])
  have hconj_mat : gB⁻¹ * M * gB =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 lam hlam0) * U := by
    suffices hmul : M * gB =
        gB * (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 lam hlam0) * U) by
      calc gB⁻¹ * M * gB = gB⁻¹ * (M * gB) := by group
        _ = gB⁻¹ * (gB * _) := by rw [hmul]
        _ = _ := by group
    apply Units.ext; ext i j
    have hc0 : (M.1 * B) i 0 = lam * v i := by
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, B] using congrFun hMv i
    have hc1 : (M.1 * B) i 1 = lam * (w i + v i) := by
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, B] using congrFun hMw i
    fin_cases j
    · change (M.1 * B) i 0 = (B * (Matrix.scalar (Fin 2) lam * U.1)) i 0
      rw [hc0]; simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, U, mul_comm]
    · change (M.1 * B) i 1 = (B * (Matrix.scalar (Fin 2) lam * U.1)) i 1
      rw [hc1]; simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, U, mul_add, mul_comm,
        add_comm]
  have hconj_pgl : (Matrix.ProjGenLinGroup.mk gB)⁻¹ * Matrix.ProjGenLinGroup.mk M *
      Matrix.ProjGenLinGroup.mk gB = Matrix.ProjGenLinGroup.mk U := by
    rw [← map_inv, ← map_mul, ← map_mul, hconj_mat, map_mul, Matrix.ProjGenLinGroup.mk_scalar,
      one_mul]
  let h : PGL(2, F) := (Matrix.ProjGenLinGroup.mk gB)⁻¹
  have hconj_pgl' : h * Matrix.ProjGenLinGroup.mk M * h⁻¹ = Matrix.ProjGenLinGroup.mk U := by
    simpa [h] using hconj_pgl
  have hU_fix : ∀ p : ℙ F (Fin 2 → F), (Matrix.ProjGenLinGroup.mk U : PGL(2, F)) • p = p ↔
      p = CircleGeometry.projInfty F := fun p ↦ by
    rcases alltop_eq_projInfty_or_exists_projChart p with rfl | ⟨x, rfl⟩
    · simp only [iff_true]
      rw [CircleGeometry.projInfty_def, Projectivization.PGL.mk_smul_mk,
        Projectivization.mk_eq_mk_iff']
      exact ⟨1, funext <| Fin.forall_fin_two.mpr
        ⟨by simp [U, Units.smul_def], by simp [U, Units.smul_def]⟩⟩
    · simp only [CircleGeometry.projChart_ne_projInfty, iff_false]
      intro hp; rw [CircleGeometry.projChart_def, Projectivization.PGL.mk_smul_mk,
        Projectivization.mk_eq_mk_iff'] at hp
      obtain ⟨s, hs⟩ := hp
      have hs1 : s = 1 := by simpa [U, Units.smul_def] using congrFun hs 1
      have hs0 : s * x = x + 1 := by simpa [U, Units.smul_def] using congrFun hs 0
      rw [hs1, one_mul] at hs0
      have : x + x = x + (x + 1) := congrArg (x + ·) hs0
      rw [CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
      exact one_ne_zero this.symm
  refine ⟨h, hconj_pgl', ⟨h⁻¹ • CircleGeometry.projInfty F, ?_, fun γ hγ ↦ ?_⟩,
    fun p _ ↦ by rw [← mul_smul, ← sq, hf2, one_smul]⟩
  · have := (hU_fix (CircleGeometry.projInfty F)).mpr rfl; rw [← hconj_pgl'] at this
    calc Matrix.ProjGenLinGroup.mk M • (h⁻¹ • CircleGeometry.projInfty F)
      _ = h⁻¹ • ((h * Matrix.ProjGenLinGroup.mk M * h⁻¹) • CircleGeometry.projInfty F) := by
          simp [mul_smul]
      _ = h⁻¹ • CircleGeometry.projInfty F := by rw [this]
  · have hfix_U : (Matrix.ProjGenLinGroup.mk U : PGL(2, F)) • (h • γ) = h • γ := by
      rw [← hconj_pgl']; simp [mul_smul, hγ]
    calc γ = h⁻¹ • (h • γ) := (inv_smul_smul h γ).symm
      _ = h⁻¹ • CircleGeometry.projInfty F := by rw [(hU_fix (h • γ)).mp hfix_U]

private lemma alltop_gl_sq_eq {K : Type*} [Field K] [CharP K 2] (M : GL (Fin 2) K) :
    M.1 ^ 2 = M.1.trace • M.1 + M.1.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have hz := alltop_quad_eq_zero_of_gl M
  ext i j
  have hij := congrFun (congrFun hz i) j
  simp only [Algebra.smul_mul_assoc, one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at hij ⊢
  rw [add_assoc] at hij
  exact CharTwo.add_eq_zero.mp hij

private lemma alltop_pow_sub_one_eq_one_of_root {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    {M : GL (Fin 2) F} (htr0 : M.1.trace ≠ 0)
    (hsplit : ∃ r : F, r ^ 2 + M.1.trace * r + M.1.det = 0) :
    (Matrix.ProjGenLinGroup.mk M : PGL(2, F)) ^ (Fintype.card F - 1) = 1 := by
  classical
  have _ : CharP F 2 := alltop_charP_two_of_card_eq_two_pow hF
  have hq2 : 2 ≤ Fintype.card F := alltop_two_le_card_of_eq_two_pow hF
  have hch := alltop_gl_sq_eq M
  obtain ⟨r₁, hr₁⟩ := hsplit
  let r₂ : F := M.1.trace + r₁
  have hr₁0 : r₁ ≠ 0 := fun h0 ↦ M.det.ne_zero (by simpa [h0] using hr₁)
  have htr_eq : M.1.trace = r₁ + r₂ := by
    dsimp only [r₂]; rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  have hdet_eq : M.1.det = r₁ * r₂ := by
    rw [htr_eq] at hr₁
    have hmul : r₁ * r₂ + M.1.det = 0 := by
      calc r₁ * r₂ + M.1.det = r₁ ^ 2 + (r₁ + r₂) * r₁ + M.1.det := by
            rw [add_mul, sq, mul_comm r₂ r₁, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        _ = 0 := hr₁
    exact (CharTwo.add_eq_zero.mp hmul).symm
  have hr₂0 : r₂ ≠ 0 := fun h0 ↦ M.det.ne_zero (by
    change M.1.det = 0; rw [hdet_eq, h0, mul_zero])
  have hpow_form (n : ℕ) (hn : 1 ≤ n) : (r₁ + r₂) • M.1 ^ n =
      (r₁ ^ n + r₂ ^ n) • M.1 + (r₁ * r₂ * (r₁ ^ (n - 1) + r₂ ^ (n - 1))) • 1 := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simp [CharTwo.add_self_eq_zero]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        calc (r₁ + r₂) • M.1 ^ (n + 1) = ((r₁ + r₂) • M.1 ^ n) * M.1 := by
              rw [pow_succ, Algebra.smul_mul_assoc]
          _ = ((r₁ ^ n + r₂ ^ n) • M.1 + (r₁ * r₂ * (r₁ ^ (n - 1) + r₂ ^ (n - 1))) • 1) *
                M.1 := by rw [ih hn1]
          _ = (r₁ ^ n + r₂ ^ n) • M.1 ^ 2 +
                (r₁ * r₂ * (r₁ ^ (n - 1) + r₂ ^ (n - 1))) • M.1 := by
              rw [add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, one_mul, sq]
          _ = (r₁ ^ (n + 1) + r₂ ^ (n + 1)) • M.1 + (r₁ * r₂ * (r₁ ^ n + r₂ ^ n)) • 1 := by
              rw [hch, htr_eq, hdet_eq]; ext i j
              have hsp (x : F) : x ^ (n - 1 + 1) = x ^ n := by rw [Nat.sub_add_cancel hn1]
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
              have h1 : (r₁ ^ n + r₂ ^ n) * (r₁ + r₂) + r₁ * r₂ * (r₁ ^ (n - 1) + r₂ ^ (n - 1)) =
                  r₁ ^ (n + 1) + r₂ ^ (n + 1) := by
                calc (r₁ ^ n + r₂ ^ n) * (r₁ + r₂) + r₁ * r₂ * (r₁ ^ (n - 1) + r₂ ^ (n - 1))
                  _ = r₁ ^ (n + 1) + r₂ ^ (n + 1) +
                      (r₂ * r₁ ^ (n - 1 + 1) + r₂ * r₁ ^ n) +
                      (r₁ * r₂ ^ (n - 1 + 1) + r₁ * r₂ ^ n) := by simp only [pow_succ]; ring
                  _ = r₁ ^ (n + 1) + r₂ ^ (n + 1) := by
                      rw [hsp r₁, hsp r₂, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
                        add_zero, add_zero]
              rw [← h1]; ring
  have hq1 := hpow_form (Fintype.card F - 1) (by omega)
  rw [FiniteField.pow_card_sub_one_eq_one r₁ hr₁0, FiniteField.pow_card_sub_one_eq_one r₂ hr₂0,
    CharTwo.add_self_eq_zero, zero_smul, zero_add] at hq1
  have hq2_sub : M.1 ^ (Fintype.card F - 1) = (r₁ * r₂ * (r₁ ^ (Fintype.card F - 1 - 1) +
      r₂ ^ (Fintype.card F - 1 - 1)) / M.1.trace) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    ext i j; have hij := congrFun (congrFun hq1 i) j; rw [← htr_eq] at hij
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one,
      mul_zero] at hij ⊢
    split_ifs with h
    · subst h; simp only [↓reduceIte] at hij
      exact eq_div_of_mul_eq htr0 (mul_comm _ M.1.trace ▸ hij)
    · simp only [h, ↓reduceIte] at hij
      exact (mul_eq_zero.mp hij).resolve_left htr0
  rw [← map_pow, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  refine ⟨r₁ * r₂ * (r₁ ^ (Fintype.card F - 1 - 1) + r₂ ^ (Fintype.card F - 1 - 1)) / M.1.trace,
    ?_⟩
  ext i j
  have hij := congrFun (congrFun hq2_sub i) j
  have hcoe : ((M ^ (Fintype.card F - 1) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      M.1 ^ (Fintype.card F - 1) := by simp
  rw [← hcoe] at hij
  fin_cases i <;> fin_cases j <;> simpa [Matrix.scalar] using hij.symm

private lemma alltop_pow_eq_one_of_trace_ne_zero {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m)
    {M : GL (Fin 2) F} (htr0 : M.1.trace ≠ 0) :
    (Matrix.ProjGenLinGroup.mk M : PGL(2, F)) ^ (Fintype.card F - 1) = 1 ∨
      (Matrix.ProjGenLinGroup.mk M : PGL(2, F)) ^ (Fintype.card F + 1) = 1 := by
  classical
  have _ : CharP F 2 := alltop_charP_two_of_card_eq_two_pow hF
  have hq2 : 2 ≤ Fintype.card F := alltop_two_le_card_of_eq_two_pow hF
  have hch := alltop_gl_sq_eq M
  have hpow_span (n : ℕ) : ∃ a b : F, M.1 ^ n = a • M.1 + b • (1 : Matrix (Fin 2) (Fin 2) F) := by
    induction n with
    | zero => exact ⟨0, 1, by simp⟩
    | succ n ih =>
      rcases ih with ⟨a, b, hab⟩
      refine ⟨a * M.1.trace + b, a * M.1.det, ?_⟩
      calc M.1 ^ (n + 1) = (a • M.1 + b • 1) * M.1 := by rw [pow_succ, hab]
        _ = a • M.1 ^ 2 + b • M.1 := by
            rw [add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, one_mul, sq]
        _ = a • (M.1.trace • M.1 + M.1.det • 1) + b • M.1 := by rw [hch]
        _ = (a * M.1.trace + b) • M.1 + (a * M.1.det) • 1 := by
            ext i j; simp [smul_add, smul_smul]; ring
  have hcomm_pow : ∀ (k : ℕ) (A B : Matrix (Fin 2) (Fin 2) F),
      A * B = B * A → (A + B) ^ (2 ^ k) = A ^ (2 ^ k) + B ^ (2 ^ k) := by
    intro k A B hAB
    induction k with
    | zero => simp
    | succ k ih =>
      have hAB' : A ^ (2 ^ k) * B ^ (2 ^ k) = B ^ (2 ^ k) * A ^ (2 ^ k) :=
        (Commute.pow_pow hAB _ _).eq
      have h2k : ∀ X : Matrix (Fin 2) (Fin 2) F, X + X = 0 := fun X ↦ by
        ext i j; exact CharTwo.add_self_eq_zero _
      rw [pow_succ, pow_mul, ih, sq, add_mul, mul_add, mul_add, ← sq, ← sq, ← pow_mul, ← pow_mul]
      calc A ^ (2 ^ k * 2) + A ^ (2 ^ k) * B ^ (2 ^ k) +
            (B ^ (2 ^ k) * A ^ (2 ^ k) + B ^ (2 ^ k * 2))
        _ = A ^ (2 ^ k * 2) + (B ^ (2 ^ k) * A ^ (2 ^ k) + B ^ (2 ^ k) * A ^ (2 ^ k)) +
              B ^ (2 ^ k * 2) := by rw [hAB']; abel
        _ = A ^ (2 ^ k * 2) + B ^ (2 ^ k * 2) := by rw [h2k, add_zero]
  have hsmul_pow : ∀ (c : F) (X : Matrix (Fin 2) (Fin 2) F),
      (c • X) ^ (2 ^ m) = c ^ (2 ^ m) • X ^ (2 ^ m) := fun c X ↦ by
    clear * -; induction (2 ^ m) with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul]
  by_cases hsplit : ∃ r : F, r ^ 2 + M.1.trace * r + M.1.det = 0
  · exact Or.inl (alltop_pow_sub_one_eq_one_of_root hF htr0 hsplit)
  · right
    push Not at hsplit
    have hinv_norm (a b : F) (hab : a ≠ 0 ∨ b ≠ 0) :
        a ^ 2 * M.1.det + a * b * M.1.trace + b ^ 2 ≠ 0 := fun h0 ↦ by
      by_cases ha : a = 0
      · subst ha
        have hb0 : b ^ 2 = 0 := by simpa using h0
        exact (hab.resolve_left (by simp)) (sq_eq_zero_iff.mp hb0)
      · refine hsplit (b / a) ?_
        have hdiv : (b / a) ^ 2 + M.1.trace * (b / a) + M.1.det =
            (a ^ 2 * M.1.det + a * b * M.1.trace + b ^ 2) / a ^ 2 := by field_simp [ha]; ring
        rw [hdiv, h0, zero_div]
    have hdet_elem (u' v' : F) :
        (u' • M.1 + v' • (1 : Matrix (Fin 2) (Fin 2) F)).det =
          u' ^ 2 * M.1.det + u' * v' * M.1.trace + v' ^ 2 := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        CharTwo.sub_eq_add, show ¬ ((0 : Fin 2) = 1) by decide,
        show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    have hno_zd : ∀ u₁ v₁ u₂ v₂ : F, (u₁ ≠ 0 ∨ v₁ ≠ 0) → (u₂ ≠ 0 ∨ v₂ ≠ 0) →
        (u₁ • M.1 + v₁ • (1 : Matrix (Fin 2) (Fin 2) F)) *
        (u₂ • M.1 + v₂ • (1 : Matrix (Fin 2) (Fin 2) F)) ≠ 0 := by
      intro u₁ v₁ u₂ v₂ h₁ h₂ hprod
      have hdet_p := congrArg Matrix.det hprod
      rw [Matrix.det_mul, Matrix.det_zero (n := Fin 2), hdet_elem, hdet_elem] at hdet_p
      rcases mul_eq_zero.mp hdet_p with h0 | h0
      · exact hinv_norm u₁ v₁ h₁ h0
      · exact hinv_norm u₂ v₂ h₂ h0
    have hMq_root : (M.1 ^ (Fintype.card F)) ^ 2 +
        M.1.trace • M.1 ^ (Fintype.card F) + M.1.det • (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
      have hz := congrArg (· ^ (2 ^ m)) (alltop_quad_eq_zero_of_gl M)
      have h1' : (M.1 ^ 2 + (M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) * M.1) *
          (M.1.det • (1 : Matrix (Fin 2) (Fin 2) F)) =
          (M.1.det • (1 : Matrix (Fin 2) (Fin 2) F)) *
          (M.1 ^ 2 + (M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) * M.1) := by
        simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have h2' : M.1 ^ 2 * ((M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) * M.1) =
          ((M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) * M.1) * M.1 ^ 2 := by
        simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, sq, mul_assoc]
      rw [hcomm_pow m _ _ h1', hcomm_pow m _ _ h2'] at hz
      have htm : M.1.trace ^ (2 ^ m) = M.1.trace := by rw [← hF, FiniteField.pow_card]
      have hdm : M.1.det ^ (2 ^ m) = M.1.det := by rw [← hF, FiniteField.pow_card]
      have hM2m : (M.1 ^ 2) ^ (2 ^ m) = (M.1 ^ (2 ^ m)) ^ 2 := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      have htrM : ((M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) * M.1) ^ (2 ^ m) =
          M.1.trace • M.1 ^ (2 ^ m) := by
        rw [Algebra.smul_mul_assoc, one_mul, hsmul_pow, htm]
      have hdetI : (M.1.det • (1 : Matrix (Fin 2) (Fin 2) F)) ^ (2 ^ m) =
          M.1.det • (1 : Matrix (Fin 2) (Fin 2) F) := by rw [hsmul_pow, hdm, one_pow]
      have h0_pow : (0 : Matrix (Fin 2) (Fin 2) F) ^ (2 ^ m) = 0 := zero_pow (by positivity)
      rwa [hM2m, htrM, hdetI, h0_pow, ← hF] at hz
    have hfac : (M.1 ^ (Fintype.card F) + M.1) *
        (M.1 ^ (Fintype.card F) + M.1 + M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F)) = 0 := by
      have hcomm : M.1 ^ (Fintype.card F) * M.1 = M.1 * M.1 ^ (Fintype.card F) :=
        (Commute.pow_self M.1 _).eq
      have h2X : ∀ X : Matrix (Fin 2) (Fin 2) F, X + X = 0 := fun X ↦ by
        ext i j; exact CharTwo.add_self_eq_zero _
      calc (M.1 ^ Fintype.card F + M.1) *
            (M.1 ^ Fintype.card F + M.1 + M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F))
        _ = (M.1 ^ Fintype.card F) ^ 2 + M.1.trace • M.1 ^ Fintype.card F +
              (M.1 ^ 2 + M.1.trace • M.1) +
              (M.1 ^ Fintype.card F * M.1 + M.1 * M.1 ^ Fintype.card F) := by
            simp only [add_mul, mul_add, Algebra.mul_smul_comm, mul_one, smul_add, sq]; abel
        _ = ((M.1 ^ Fintype.card F) ^ 2 + M.1.trace • M.1 ^ Fintype.card F +
              M.1.det • (1 : Matrix (Fin 2) (Fin 2) F)) +
            (M.1 ^ 2 + M.1.trace • M.1 + M.1.det • (1 : Matrix (Fin 2) (Fin 2) F)) := by
            rw [hcomm, h2X, add_zero]
            calc (M.1 ^ Fintype.card F) ^ 2 + M.1.trace • M.1 ^ Fintype.card F +
                  (M.1 ^ 2 + M.1.trace • M.1)
              _ = (M.1 ^ Fintype.card F) ^ 2 + M.1.trace • M.1 ^ Fintype.card F +
                    (M.1 ^ 2 + M.1.trace • M.1) + (M.1.det • 1 + M.1.det • 1) := by
                  rw [h2X, add_zero]
              _ = _ := by abel
        _ = 0 := by
            have hq1 := alltop_quad_eq_zero_of_gl M
            simp only [Algebra.smul_mul_assoc, one_mul] at hq1
            rw [hMq_root, hq1, add_zero]
    have hne_fix : M.1 ^ (Fintype.card F) + M.1 ≠ 0 := fun hfix ↦ by
      have hMq : M.1 ^ (Fintype.card F) = M.1 := by
        ext i j; exact CharTwo.add_eq_zero.mp (congrFun (congrFun hfix i) j)
      let P : Polynomial F :=
        Polynomial.X ^ 2 + Polynomial.C M.1.trace * Polynomial.X + Polynomial.C M.1.det
      have hP_deg : P.natDegree = 2 := by
        have hCX : (Polynomial.C M.1.trace * Polynomial.X : Polynomial F).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have hlead :
            (Polynomial.X ^ 2 + Polynomial.C M.1.trace * Polynomial.X : Polynomial F).natDegree =
              2 := by
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;>
            simp only [Polynomial.natDegree_X_pow]; omega
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact hlead
        · rw [hlead, Polynomial.natDegree_C]; omega
      have hP_monic : P.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]; simp [P]
      have hPirr : Irreducible P := Polynomial.irreducible_of_degree_le_three_of_not_isRoot
        (by rw [hP_deg]; decide)
        (fun r hr ↦ hsplit r (by simpa [P, Polynomial.IsRoot.def] using hr))
      let Q : Polynomial F := Polynomial.X ^ Fintype.card F - Polynomial.X
      let R : Polynomial F := Q %ₘ P
      have hR_deg : R.degree < (2 : ℕ) := by
        have hlt := Polynomial.degree_modByMonic_lt Q hP_monic
        rwa [Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg] at hlt
      have hR_eval_M : Polynomial.aeval M.1 R = 0 := by
        have hQ_eval : Polynomial.aeval M.1 Q = 0 := by simp [Q, hMq, sub_self]
        have hP_eval : Polynomial.aeval M.1 P = 0 := by
          simpa [P, Algebra.smul_mul_assoc, one_mul, Algebra.algebraMap_eq_smul_one] using
            alltop_quad_eq_zero_of_gl M
        have hdiv := Polynomial.modByMonic_eq_sub_mul_div Q P
        rw [← show R = Q %ₘ P from rfl] at hdiv
        rw [hdiv, map_sub, map_mul, hQ_eval, hP_eval, zero_mul, sub_zero]
      have hR0 : R = 0 := by
        have hR_nat : R.natDegree ≤ 1 := by
          by_cases hR0' : R = 0
          · simp [hR0']
          · rw [Polynomial.degree_eq_natDegree hR0'] at hR_deg; exact Nat.lt_succ_iff.mp
              (WithBot.coe_lt_coe.mp hR_deg)
        have hR_eq : R = Polynomial.C (R.coeff 1) * Polynomial.X + Polynomial.C (R.coeff 0) :=
          Polynomial.eq_X_add_C_of_natDegree_le_one hR_nat
        rw [hR_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Algebra.smul_mul_assoc, one_mul] at hR_eval_M
        have hdetR := congrArg Matrix.det hR_eval_M
        rw [Matrix.det_zero (n := Fin 2), hdet_elem] at hdetR
        have h0_pair : ¬ (R.coeff 1 ≠ 0 ∨ R.coeff 0 ≠ 0) :=
          fun h ↦ hinv_norm (R.coeff 1) (R.coeff 0) h hdetR
        push Not at h0_pair
        rw [hR_eq, h0_pair.1, h0_pair.2, map_zero, zero_mul, zero_add]
      have hdvd : P ∣ Q := ⟨Q /ₘ P, by
        have hsub := Polynomial.modByMonic_eq_sub_mul_div Q P
        have h0 : Q - P * (Q /ₘ P) = 0 := hsub.symm.trans hR0
        exact (sub_eq_zero.mp h0)⟩
      have hdvd' : P ∣ Polynomial.X ^ Nat.card F ^ 1 - Polynomial.X := by
        simpa [Q, Nat.card_eq_fintype_card, pow_one] using hdvd
      have hdvd2 := hPirr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hdvd'
      rw [hP_deg] at hdvd2; omega
    have hfix2 : M.1 ^ (Fintype.card F) + M.1 + M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
      by_contra hne2
      rcases hpow_span (Fintype.card F) with ⟨a, b, hab⟩
      have h1 : (a + 1) ≠ 0 ∨ b ≠ 0 := by
        by_contra! h0; apply hne_fix
        rw [hab, show a = 1 from CharTwo.add_eq_zero.mp h0.1, h0.2, one_smul, zero_smul, add_zero]
        ext i j; exact CharTwo.add_self_eq_zero _
      have h2 : (a + 1) ≠ 0 ∨ (b + M.1.trace) ≠ 0 := by
        by_contra! h0; apply hne2
        rw [hab, show a = 1 from CharTwo.add_eq_zero.mp h0.1,
          show b = M.1.trace from CharTwo.add_eq_zero.mp h0.2]
        ext i j; simp only [one_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply]
        calc M.1 i j + M.1.trace * (1 : Matrix (Fin 2) (Fin 2) F) i j + M.1 i j +
              M.1.trace * (1 : Matrix (Fin 2) (Fin 2) F) i j
          _ = (M.1 i j + M.1 i j) + (M.1.trace * (1 : Matrix (Fin 2) (Fin 2) F) i j +
                M.1.trace * (1 : Matrix (Fin 2) (Fin 2) F) i j) := by ring
          _ = 0 := by simp [CharTwo.add_self_eq_zero]
      have heq1 : M.1 ^ (Fintype.card F) + M.1 =
          (a + 1) • M.1 + b • (1 : Matrix (Fin 2) (Fin 2) F) := by
        rw [hab]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have heq2 : M.1 ^ (Fintype.card F) + M.1 + M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F) =
          (a + 1) • M.1 + (b + M.1.trace) • (1 : Matrix (Fin 2) (Fin 2) F) := by
        rw [heq1]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [heq2, heq1] at hfac
      exact hno_zd (a + 1) b (a + 1) (b + M.1.trace) h1 h2 hfac
    have hMq_eq : M.1 ^ (Fintype.card F) = M.1 + M.1.trace • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i j
      have hij := congrFun (congrFun hfix2 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
      rw [add_assoc] at hij
      exact CharTwo.add_eq_zero.mp hij
    have hMq_mul : M.1 ^ (Fintype.card F + 1) = M.1.det • (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [pow_succ, hMq_eq, add_mul, Algebra.smul_mul_assoc, one_mul, ← sq]
      have hq1 := alltop_quad_eq_zero_of_gl M
      simp only [Algebra.smul_mul_assoc, one_mul] at hq1
      ext i j
      exact CharTwo.add_eq_zero.mp (congrFun (congrFun hq1 i) j)
    rw [← map_pow, Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    refine ⟨M.det, ?_⟩; ext i j
    have hij := congrFun (congrFun hMq_mul i) j
    have hcoe : ((M ^ (Fintype.card F + 1) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
        M.1 ^ (Fintype.card F + 1) := by simp
    rw [← hcoe] at hij
    fin_cases i <;> fin_cases j <;> simpa [Matrix.scalar] using hij.symm

/-- Lemma 5.10 (1): If $q = 2^m$ with $m$ odd and a non-identity $f \in \mathrm{PGL}(2, F)$
stabilizes a $5$-subset $B \subseteq \mathbb{P}_F(F^2)$, then `orderOf f = 2` and $f$ has a unique
fixed point $\gamma \in \mathbb{P}_F(F^2)$. -/
theorem pgl_orderOf_and_fixedPoint_of_card_five_fixed
    {F : Type*} [Field F] [Fintype F] {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hm : Odd m)
    {B : Finset (ℙ F (Fin 2 → F))} (hB5 : B.card = 5)
    {f : PGL(2, F)} (hf1 : f ≠ 1) (hBf : (by classical exact B.image (f • ·)) = B) :
    orderOf f = 2 ∧ ∃! γ : ℙ F (Fin 2 → F), f • γ = γ := by
  classical
  have _ : CharP F 2 := alltop_charP_two_of_card_eq_two_pow hF
  have hord : orderOf f = 2 := by
    obtain ⟨M, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective f
    by_cases htr0 : M.1.trace = 0
    · have hf2 : (Matrix.ProjGenLinGroup.mk M : PGL(2, F)) ^ 2 = 1 := by
        have hch := alltop_quad_eq_zero_of_gl M
        rw [htr0, zero_smul, Matrix.zero_mul, add_zero] at hch
        have hM2 : M.1 ^ 2 = M.1.det • (1 : Matrix (Fin 2) (Fin 2) F) := by
          ext i j; exact CharTwo.add_eq_zero.mp (congrFun (congrFun hch i) j)
        rw [sq, ← map_mul, Matrix.ProjGenLinGroup.mk_eq_one,
          Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
        refine ⟨M.det, ?_⟩; ext i j
        have hij := congrFun (congrFun hM2 i) j
        have hcoe : ((M * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = M.1 ^ 2 := by
          simp [sq]
        rw [← hcoe] at hij
        fin_cases i <;> fin_cases j <;> simpa [Matrix.scalar] using hij.symm
      exact orderOf_eq_prime hf2 hf1
    · exfalso
      obtain ⟨h3, h5sub, h5add⟩ := alltop_not_dvd_two_pow_sub_one_of_odd hm
      have hpow_alt := alltop_pow_eq_one_of_trace_ne_zero hF htr0
      let g : PGL(2, F) := Matrix.ProjGenLinGroup.mk M
      have hord_dvd : orderOf g ∣ 2 ^ m - 1 ∨ orderOf g ∣ 2 ^ m + 1 := by
        rcases hpow_alt with h | h <;> rw [hF] at h <;>
          [exact Or.inl (orderOf_dvd_of_pow_eq_one h); exact Or.inr (orderOf_dvd_of_pow_eq_one h)]
      have hq2 : 2 ≤ Fintype.card F := alltop_two_le_card_of_eq_two_pow hF
      have hm1 : 1 ≤ m := alltop_pos_of_card_eq_two_pow hF
      let _ : Finite PGL(2, F) :=
        Finite.of_injective _ (CircleGeometry.pgl_toPermHom_injective (F := F))
      let _ : Fintype PGL(2, F) := Fintype.ofFinite PGL(2, F)
      have hord_pos : 0 < orderOf g := orderOf_pos g
      have hord_odd : Odd (orderOf g) := by
        have hnot2 : ¬ 2 ∣ orderOf g := fun h2 ↦ by
          have hpow2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
          rcases hord_dvd with hd | hd <;> have h' := h2.trans hd <;> omega
        exact Nat.not_even_iff_odd.mp (fun hev ↦ hnot2 (even_iff_two_dvd.mp hev))
      have hord_gt1 : 1 < orderOf g := by
        have hne1 : orderOf g ≠ 1 := mt orderOf_eq_one_iff.mp hf1
        omega
      have horb_card (p : ℙ F (Fin 2 → F)) :
          ((Finset.range (orderOf g)).image (fun i ↦ g ^ i • p)).card = 1 ∨
            ((Finset.range (orderOf g)).image (fun i ↦ g ^ i • p)).card = orderOf g := by
        by_cases hfix : g • p = p
        · left; rw [Finset.card_eq_one]; refine ⟨p, ?_⟩
          ext q; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
          refine ⟨fun ⟨i, _, hi⟩ ↦ ?_, fun hq ↦ ⟨0, hord_pos, by simpa using hq.symm⟩⟩
          rw [← hi]; clear hi
          have hpow_fix : ∀ n : ℕ, g ^ n • p = p := fun n ↦ by
            induction n with
            | zero => simp
            | succ n ih => rw [pow_succ', mul_smul, ih, hfix]
          exact hpow_fix i
        · right
          rw [Finset.card_image_of_injOn]
          · exact Finset.card_range _
          · intro i hi j hj hij
            rw [Finset.mem_coe, Finset.mem_range] at hi hj
            by_contra hij_ne
            have hlt_case (a b : ℕ) (ha : a < orderOf g) (hb : b < orderOf g) (hab : a < b)
                (hsmul : g ^ a • p = g ^ b • p) : False := by
              let k := b - a
              have hk0 : 0 < k := by omega
              have hkl : k < orderOf g := by omega
              have hgk : g ^ k • p = p := by
                have hij' : (g ^ a * g ^ k) • p = g ^ a • p := by
                  rw [← pow_add, show a + k = b by omega]; exact hsmul.symm
                rw [mul_smul] at hij'; exact MulAction.injective (g ^ a) hij'
              have hgk1 : g ^ k ≠ 1 := pow_ne_one_of_lt_orderOf hk0.ne' hkl
              have hgk_fix_all : ∀ r : ℕ, g ^ k • (g ^ r • p) = g ^ r • p := fun r ↦ by
                rw [← mul_smul, ← pow_add, add_comm, pow_add, mul_smul, hgk]
              have h3pts : ∃ p₁ p₂ p₃ : ℙ F (Fin 2 → F),
                  p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
                  g ^ k • p₁ = p₁ ∧ g ^ k • p₂ = p₂ ∧ g ^ k • p₃ = p₃ := by
                by_cases hp2 : g ^ 2 • p = p
                · exfalso
                  have hcop : Nat.Coprime 2 (orderOf g) := Nat.prime_two.coprime_iff_not_dvd.mpr
                    (fun h2 ↦ Nat.not_even_iff_odd.mpr hord_odd (even_iff_two_dvd.mpr h2))
                  obtain ⟨u, _, huv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hord_gt1
                  have hgu : g ^ (2 * u) • p = p := by
                    clear * - hp2
                    induction u with
                    | zero => simp
                    | succ u ih => rw [mul_add, mul_one, pow_add, mul_smul, hp2, ih]
                  have hpow1 : g ^ (2 * u) = g := by
                    have hdiv : 2 * u = orderOf g * ((2 * u) / orderOf g) + 1 := by
                      have := Nat.div_add_mod (2 * u) (orderOf g); omega
                    rw [hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul, pow_one]
                  exact hfix (hpow1 ▸ hgu)
                · refine ⟨p, g • p, g ^ 2 • p, Ne.symm hfix, fun h ↦ hp2 h.symm,
                    fun h ↦ hfix (MulAction.injective g (by
                      simpa [pow_succ', mul_smul] using h.symm)),
                    by simpa using hgk_fix_all 0, by simpa using hgk_fix_all 1, hgk_fix_all 2⟩
              obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, hp₁, hp₂, hp₃⟩ := h3pts
              exact hgk1 ((CircleGeometry.existsUnique_pgl_smul_three
                h₁₂ h₁₃ h₂₃ h₁₂ h₁₃ h₂₃).unique
                ⟨hp₁, hp₂, hp₃⟩ ⟨one_smul _ _, one_smul _ _, one_smul _ _⟩)
            rcases lt_or_gt_of_ne hij_ne with hlt | hgt
            · exact hlt_case i j hi hj hlt hij
            · exact hlt_case j i hj hi hgt hij.symm
      let fib (p : ℙ F (Fin 2 → F)) : Finset (ℙ F (Fin 2 → F)) :=
        (Finset.range (orderOf g)).image (fun i ↦ g ^ i • p)
      have hfib_sub (p : ℙ F (Fin 2 → F)) (hp : p ∈ B) : fib p ⊆ B := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
        have hpow_mem : ∀ n : ℕ, g ^ n • p ∈ B := fun n ↦ by
          induction n with
          | zero => simpa using hp
          | succ n ih => rw [pow_succ', mul_smul]; exact hBf ▸ Finset.mem_image_of_mem _ ih
        exact hpow_mem i
      have hfib_mem (p : ℙ F (Fin 2 → F)) (n : ℕ) : g ^ n • p ∈ fib p := by
        refine Finset.mem_image.mpr ⟨n % orderOf g, Finset.mem_range.mpr
          (Nat.mod_lt _ hord_pos), ?_⟩
        have hdiv : n = orderOf g * (n / orderOf g) + n % orderOf g :=
          (Nat.div_add_mod n (orderOf g)).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
      have hfib_eq {p q x : ℙ F (Fin 2 → F)} (hxp : x ∈ fib p) (hxq : x ∈ fib q) :
          fib p = fib q := by
        rcases Finset.mem_image.mp hxp with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hxq with ⟨j, _, hj⟩
        have hmem (a b : ℙ F (Fin 2 → F)) (k l : ℕ) (hkl : g ^ k • a = g ^ l • b) :
            fib b ⊆ fib a := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
          have h_eq : g ^ r • b = g ^ (k + r + l * (orderOf g - 1)) • a := by
            have hlt : l * (orderOf g - 1) + l = l * orderOf g := by
              calc l * (orderOf g - 1) + l = l * (orderOf g - 1 + 1) := by ring
                _ = l * orderOf g := by rw [Nat.sub_add_cancel hord_pos]
            calc g ^ r • b = (g ^ (orderOf g * l)) • (g ^ r • b) := by
                  rw [pow_mul, pow_orderOf_eq_one, one_pow, one_smul]
              _ = g ^ (l * (orderOf g - 1) + l) • (g ^ r • b) := by rw [mul_comm, hlt]
              _ = (g ^ (l * (orderOf g - 1) + r) * g ^ l) • b := by
                  rw [← mul_smul]; congr 1; rw [← pow_add, ← pow_add]; congr 1; ring
              _ = g ^ (l * (orderOf g - 1) + r) • (g ^ k • a) := by rw [mul_smul, hkl]
              _ = g ^ (k + r + l * (orderOf g - 1)) • a := by
                  rw [← mul_smul, ← pow_add]; congr 2
                  ring
          rw [h_eq]; exact hfib_mem a _
        exact Finset.Subset.antisymm (hmem q p j i hj) (hmem p q i j hj.symm)
      let parts := B.image fib
      have hdisj : (parts : Set (Finset (ℙ F (Fin 2 → F)))).PairwiseDisjoint id := by
        intro A hA B' hB' hne
        rcases Finset.mem_image.mp hA with ⟨p, _, rfl⟩
        rcases Finset.mem_image.mp hB' with ⟨q, _, rfl⟩
        change Disjoint (fib p) (fib q)
        rw [Finset.disjoint_left]; exact fun x hxp hxq ↦ hne (hfib_eq hxp hxq)
      have hbi : parts.biUnion id = B := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, parts]
        exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hpq⟩ ↦ hfib_sub q hq hpq,
          fun hp ↦ ⟨fib p, ⟨p, hp, rfl⟩, by simpa using hfib_mem p 0⟩⟩
      let parts1 := parts.filter (·.card = 1)
      let partsBig := parts.filter (·.card ≠ 1)
      have hparts1_le2 : parts1.card ≤ 2 := by
        by_contra hgt2
        have h3 : 3 ≤ parts1.card := by omega
        obtain ⟨s, hs, hs3⟩ := Finset.exists_subset_card_eq h3
        obtain ⟨A₁, A₂, A₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.mp hs3
        have hfix_pt (A : Finset (ℙ F (Fin 2 → F))) (hA : A ∈ ({A₁, A₂, A₃} : Finset _)) :
            ∃ p ∈ A, g • p = p := by
          have hmem : A ∈ parts1 := hs hA
          rcases Finset.mem_filter.mp hmem with ⟨hAp, hAc⟩
          rcases Finset.mem_image.mp hAp with ⟨p, _, rfl⟩
          refine ⟨p, by simpa using hfib_mem p 0, ?_⟩
          have hgp : g • p ∈ fib p := by simpa using hfib_mem p 1
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hAc
          have hpq : p = q := by simpa [hq] using hfib_mem p 0
          have hgpq : g • p = q := by simpa [hq] using hgp
          exact hgpq.trans hpq.symm
        obtain ⟨p₁, hp₁A, hp₁⟩ := hfix_pt A₁ (by simp)
        obtain ⟨p₂, hp₂A, hp₂⟩ := hfix_pt A₂ (by simp)
        obtain ⟨p₃, hp₃A, hp₃⟩ := hfix_pt A₃ (by simp)
        have hne_pt {A B' : Finset (ℙ F (Fin 2 → F))} {x y : ℙ F (Fin 2 → F)}
            (hA : A ∈ parts) (hB' : B' ∈ parts) (hAB : A ≠ B') (hx : x ∈ A) (hy : y ∈ B') :
            x ≠ y := fun hxy ↦ (Finset.disjoint_left.mp (hdisj hA hB' hAB)) hx (hxy ▸ hy)
        have hp12 : p₁ ≠ p₂ := hne_pt (Finset.mem_filter.mp (hs (by simp))).1
          (Finset.mem_filter.mp (hs (by simp))).1 h₁₂ hp₁A hp₂A
        have hp13 : p₁ ≠ p₃ := hne_pt (Finset.mem_filter.mp (hs (by simp))).1
          (Finset.mem_filter.mp (hs (by simp))).1 h₁₃ hp₁A hp₃A
        have hp23 : p₂ ≠ p₃ := hne_pt (Finset.mem_filter.mp (hs (by simp))).1
          (Finset.mem_filter.mp (hs (by simp))).1 h₂₃ hp₂A hp₃A
        exact hf1 ((CircleGeometry.existsUnique_pgl_smul_three hp12 hp13 hp23 hp12 hp13 hp23).unique
          ⟨hp₁, hp₂, hp₃⟩ ⟨one_smul _ _, one_smul _ _, one_smul _ _⟩)
      have hcard_sum : B.card = parts1.card + partsBig.card * orderOf g := by
        have hsum_all : B.card = ∑ A ∈ parts1, A.card + ∑ A ∈ partsBig, A.card := by
          rw [← hbi, Finset.card_biUnion hdisj]
          exact (Finset.sum_filter_add_sum_filter_not parts (·.card = 1) Finset.card).symm
        have h1 : ∑ A ∈ parts1, A.card = parts1.card := by
          rw [Finset.sum_congr rfl (fun A hA ↦ (Finset.mem_filter.mp hA).2), Finset.sum_const,
            smul_eq_mul, mul_one]
        have h2 : ∑ A ∈ partsBig, A.card = partsBig.card * orderOf g := by
          have hc : ∀ A ∈ partsBig, A.card = orderOf g := fun A hA ↦ by
            rcases Finset.mem_filter.mp hA with ⟨hAp, hAne⟩
            rcases Finset.mem_image.mp hAp with ⟨p, _, rfl⟩
            exact (horb_card p).resolve_left hAne
          rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
        rw [hsum_all, h1, h2]
      have hbig_pos : 1 ≤ partsBig.card := by
        by_contra h0; have h0' : partsBig.card = 0 := by omega
        rw [h0', zero_mul, add_zero, hB5] at hcard_sum; omega
      have hord_le5 : orderOf g ≤ 5 := by nlinarith
      have hord_cases : orderOf g = 3 ∨ orderOf g = 5 := by
        obtain ⟨k, hk⟩ := hord_odd; omega
      rcases hord_cases with hord3 | hord5
      · have hbig1 : partsBig.card = 1 := by nlinarith
        have hp1_eq2 : parts1.card = 2 := by rw [hbig1, hord3, hB5] at hcard_sum; omega
        have hne1 : parts1.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨A₀, hA₀⟩ := hne1
        rcases Finset.mem_filter.mp hA₀ with ⟨hAp, hAc⟩
        rcases Finset.mem_image.mp hAp with ⟨p₀, _, rfl⟩
        have hgp₀ : g • p₀ = p₀ := by
          have hgp : g • p₀ ∈ fib p₀ := by simpa using hfib_mem p₀ 1
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hAc
          have hpq : p₀ = q := by simpa [hq] using hfib_mem p₀ 0
          have hgpq : g • p₀ = q := by simpa [hq] using hgp
          exact hgpq.trans hpq.symm
        have hsplit_root : ∃ r : F, r ^ 2 + M.1.trace * r + M.1.det = 0 := by
          induction p₀ using Projectivization.ind with | h v hv =>
          rw [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff'] at hgp₀
          obtain ⟨lam, hlam⟩ := hgp₀
          have hMv : M.1.mulVec v = lam • v := hlam.symm
          have hzero := congrArg (·.mulVec v) (alltop_quad_eq_zero_of_gl M)
          rw [Matrix.zero_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, sq,
            ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, hMv, smul_smul, ← sq,
            Algebra.smul_mul_assoc, one_mul, Matrix.smul_mulVec, hMv, smul_smul,
            Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul, ← add_smul] at hzero
          exact ⟨lam, (smul_eq_zero.mp hzero).resolve_right hv⟩
        have hpow_sub : g ^ (Fintype.card F - 1) = 1 :=
          alltop_pow_sub_one_eq_one_of_root hF htr0 hsplit_root
        rw [hF] at hpow_sub
        exact h3 (hord3 ▸ orderOf_dvd_of_pow_eq_one hpow_sub)
      · rw [hord5] at hord_dvd
        rcases hord_dvd with h | h
        · exact h5sub h
        · exact h5add h
  have hf2 : f ^ 2 = 1 := by rw [← pow_orderOf_eq_one f, hord]
  obtain ⟨_, _, hγ, _⟩ := pgl_involution_conj_upper hF hf1 hf2
  exact ⟨hord, hγ⟩

/-- Lemma 5.10 (2a): Every involution $f \in \mathrm{PGL}(2, F)$ over $F = \mathrm{GF}(2^m)$ acts
freely as $2$-cycles outside its unique fixed point $\gamma$. -/
theorem pgl_exists_two_cycles_of_card_five_fixed
    {F : Type*} [Field F] [Fintype F] {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hm : Odd m)
    {B : Finset (ℙ F (Fin 2 → F))} (hB5 : B.card = 5)
    {f : PGL(2, F)} (hf1 : f ≠ 1) (hBf : (by classical exact B.image (f • ·)) = B) :
    ∃ γ : ℙ F (Fin 2 → F), f • γ = γ ∧
      (∀ p : ℙ F (Fin 2 → F), p ≠ γ → f • p ≠ p ∧ f • (f • p) = p) := by
  obtain ⟨hord, γ, hγ, hγ_uniq⟩ := pgl_orderOf_and_fixedPoint_of_card_five_fixed hF hm hB5 hf1 hBf
  have hf2 : f ^ 2 = 1 := by rw [← pow_orderOf_eq_one f, hord]
  refine ⟨γ, hγ, fun p hpγ ↦ ⟨fun hfp ↦ hpγ (hγ_uniq p hfp), by
    rw [← mul_smul, ← sq, hf2, one_smul]⟩⟩

/-- Lemma 5.10 (2b): If $f \in \mathrm{PGL}(2, F) \setminus \{1\}$ stabilizes a $5$-subset $B$ when
$m$ is odd, then $B = \{\alpha, f \cdot \alpha, \beta, f \cdot \beta, \gamma\}$ for the unique
fixed point $\gamma$ and two distinct $2$-cycles
$\{\alpha, f \cdot \alpha\}, \{\beta, f \cdot \beta\}$. -/
theorem pgl_eq_five_tuple_of_card_five_fixed
    {F : Type*} [Field F] [Fintype F] {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hm : Odd m)
    {B : Finset (ℙ F (Fin 2 → F))} (hB5 : B.card = 5)
    {f : PGL(2, F)} (hf1 : f ≠ 1) (hBf : (by classical exact B.image (f • ·)) = B) :
    ∃ α β γ : ℙ F (Fin 2 → F),
      f • γ = γ ∧ α ≠ γ ∧ β ≠ γ ∧ α ≠ β ∧ α ≠ f • β ∧
      B = (by classical exact {α, f • α, β, f • β, γ}) := by
  classical
  obtain ⟨γ, hγ, h2⟩ := pgl_exists_two_cycles_of_card_five_fixed hF hm hB5 hf1 hBf
  have hγ_mem : γ ∈ B := by
    by_contra hγB
    have hf_inv : ∀ p ∈ B, f • p ∈ B ∧ f • p ≠ p ∧ f • (f • p) = p := fun p hp ↦
      ⟨hBf ▸ Finset.mem_image_of_mem _ hp, h2 p (fun h ↦ hγB (h ▸ hp))⟩
    have heven : Even B.card := by
      let S := B.image (fun p ↦ ({p, f • p} : Finset (ℙ F (Fin 2 → F))))
      have hdisj : (S : Set (Finset (ℙ F (Fin 2 → F)))).PairwiseDisjoint id := by
        intro A hA B' hB' hne
        rcases Finset.mem_image.mp hA with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hB' with ⟨b, hb, rfl⟩
        change Disjoint ({a, f • a} : Finset _) {b, f • b}
        rw [Finset.disjoint_left]; intro x hxa hxb
        apply hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb
        rcases hxa with rfl | rfl <;> rcases hxb with hxb | hxb
        · subst hxb; rfl
        · rw [hxb, (hf_inv b hb).2.2, Finset.pair_comm]
        · rw [← hxb, (hf_inv a ha).2.2, Finset.pair_comm]
        · rw [MulAction.injective f hxb.symm]
      have hbi : S.biUnion id = B := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, S]
        refine ⟨?_, fun hp ↦ ⟨{p, f • p}, ⟨p, hp, rfl⟩, by simp⟩⟩
        rintro ⟨_, ⟨q, hq, rfl⟩, hpq⟩
        rcases Finset.mem_insert.mp hpq with rfl | hpq
        · exact hq
        · rw [Finset.mem_singleton.mp hpq]; exact (hf_inv q hq).1
      have hcard2 : ∀ A ∈ S, A.card = 2 := by
        intro A hA; rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
        exact Finset.card_pair (hf_inv p hp).2.1.symm
      rw [← hbi, Finset.card_biUnion hdisj]
      change Even (∑ u ∈ S, u.card)
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul]
      exact ⟨S.card, by ring⟩
    rw [hB5] at heven; exact (by decide : ¬ Even 5) heven
  have hB' : (B.erase γ).card = 4 := by rw [Finset.card_erase_of_mem hγ_mem, hB5]
  have hne_e : (B.erase γ).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨α, hαe⟩ := hne_e
  have hαB : α ∈ B := Finset.mem_of_mem_erase hαe
  have hαγ : α ≠ γ := Finset.ne_of_mem_erase hαe
  obtain ⟨hαf, hαf2⟩ := h2 α hαγ
  have hfαB : f • α ∈ B := hBf ▸ Finset.mem_image_of_mem _ hαB
  have hfαγ : f • α ≠ γ := fun h ↦ hαγ (MulAction.injective f (h.trans hγ.symm))
  let B'' := ((B.erase γ).erase α).erase (f • α)
  have hB''_card : B''.card = 2 := by
    have hfα_mem : f • α ∈ (B.erase γ).erase α :=
      Finset.mem_erase.mpr ⟨hαf, Finset.mem_erase.mpr ⟨hfαγ, hfαB⟩⟩
    rw [Finset.card_erase_of_mem hfα_mem, Finset.card_erase_of_mem hαe, hB']
  have hne'' : B''.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨β, hβ''⟩ := hne''
  have hβ_mem_e : β ∈ (B.erase γ).erase α := Finset.mem_of_mem_erase hβ''
  have hβγ : β ≠ γ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hβ_mem_e)
  have hβα : β ≠ α := Finset.ne_of_mem_erase hβ_mem_e
  have hβfα : β ≠ f • α := Finset.ne_of_mem_erase hβ''
  have hβB : β ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hβ_mem_e)
  obtain ⟨hβf, hβf2⟩ := h2 β hβγ
  have hfβB : f • β ∈ B := hBf ▸ Finset.mem_image_of_mem _ hβB
  have hfβγ : f • β ≠ γ := fun h ↦ hβγ (MulAction.injective f (h.trans hγ.symm))
  have hαfβ : α ≠ f • β := fun h ↦ hβfα (by rw [h, hβf2])
  have hfαfβ : f • α ≠ f • β := fun h ↦ hβα (MulAction.injective f h).symm
  refine ⟨α, β, γ, hγ, hαγ, hβγ, hβα.symm, hαfβ, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair, hB5]
    · exact hfβγ
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hβf.symm, hβγ⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hβfα.symm, hfαfβ, hfαγ⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hαf.symm, hβα.symm, hαfβ, hαγ⟩

/-- Lemma 5.11: For $q = 2^m$ with $m$ odd and $E = \mathrm{GF}(q^2)$, if $B \subseteq U_{q+1}$
has $|B| = 5$ and is stabilized by a non-identity $f \in \mathrm{Stab}_{U_{q+1}}$, then there exist
$h \in \mathrm{Stab}_{U_{q+1}}$ and $\alpha, \beta \in U_{q+1}$ with
$\alpha \neq \beta$, $\alpha \neq 1$, $\beta \neq 1$, $\alpha \neq \beta^{-1}$ such that
$B = h \cdot \{\alpha, \alpha^{-1}, \beta, \beta^{-1}, 1\}$. -/
theorem exists_stabUnitCircle_image_eq_of_card_five_fixed
    {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {m : ℕ} (hF : Fintype.card F = 2 ^ m) (hE : Fintype.card E = (2 ^ m) ^ 2) (hm : Odd m)
    {B : Finset (rootsOfUnity (Fintype.card F + 1) E)} (hB5 : B.card = 5)
    {f : stabUnitCircle F E} (hf1 : f ≠ 1)
    (hBf : (by classical exact B.image (f • ·)) = B) :
    ∃ (h : stabUnitCircle F E) (α β : rootsOfUnity (Fintype.card F + 1) E),
      α ≠ 1 ∧ β ≠ 1 ∧ α ≠ β ∧ α ≠ β⁻¹ ∧
      (by classical exact ({α, α⁻¹, β, β⁻¹, 1} : Finset _).image (h • ·)) = B := by
  classical
  have _ : CharP E 2 :=
    alltop_charP_two_of_card_eq_two_pow (by rw [hE, ← pow_mul] : Fintype.card E = 2 ^ (m * 2))
  let e := unitCircleEquivProjLine hF hE
  let φ := stabUnitCircleMulEquivPGL hF hE
  let fP : PGL(2, F) := φ f
  have hfP1 : fP ≠ 1 := fun h0 ↦ hf1 (φ.injective (h0.trans (map_one φ).symm))
  let BP : Finset (ℙ F (Fin 2 → F)) := B.image e
  have hBP5 : BP.card = 5 := by rw [Finset.card_image_of_injective _ e.injective, hB5]
  have hBPf : BP.image (fP • ·) = BP := by
    ext p; simp only [Finset.mem_image, BP]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨f • u, hBf ▸ Finset.mem_image_of_mem _ hu, unitCircleEquivProjLine_smul hF hE f u⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hBf.symm ▸ hu)
      exact ⟨e v, ⟨v, hv, rfl⟩, (unitCircleEquivProjLine_smul hF hE f v).symm⟩
  obtain ⟨hord, _, _, _⟩ :=
    pgl_orderOf_and_fixedPoint_of_card_five_fixed hF hm hBP5 hfP1 hBPf
  have hfP2 : fP ^ 2 = 1 := by rw [← pow_orderOf_eq_one fP, hord]
  let gP : PGL(2, F) := φ (stabInv (F := F) (E := E))
  have hgP1 : gP ≠ 1 := fun h0 ↦ by
    have hinv1 : (stabInv : stabUnitCircle F E) = 1 := φ.injective (h0.trans (map_one φ).symm)
    have hinv_act : ∀ u ∈ B, u⁻¹ = u := fun u _ ↦ by
      have := congrArg (· • u) hinv1
      simpa [stabInv_smul] using this
    have hcard_er : 1 ≤ (B.erase 1).card := by
      have := Finset.card_erase_le (s := B) (a := (1 : rootsOfUnity (Fintype.card F + 1) E))
      by_cases h1 : (1 : rootsOfUnity (Fintype.card F + 1) E) ∈ B
      · rw [Finset.card_erase_of_mem h1, hB5]; omega
      · rw [Finset.erase_eq_of_notMem h1, hB5]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_er
    have hu1 : u ≠ 1 := Finset.ne_of_mem_erase hu
    have huB : u ∈ B := Finset.mem_of_mem_erase hu
    have hu_sq : (((u : Eˣ) : E)) ^ 2 = 1 := by
      have hmul : u * u = 1 := by nth_rw 1 [← hinv_act u huB]; exact inv_mul_cancel u
      have := congrArg (fun x : rootsOfUnity (Fintype.card F + 1) E ↦ ((x : Eˣ) : E)) hmul
      simpa [sq] using this
    have hu_eq1 : ((u : Eˣ) : E) = 1 := by
      have hsq0 : (((u : Eˣ) : E) + 1) ^ 2 = 0 := by
        rw [add_sq', two_mul, CharTwo.add_self_eq_zero, zero_mul, add_zero, one_pow, hu_sq,
          CharTwo.add_self_eq_zero]
      exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    exact hu1 (rootsOfUnity.coe_injective (by simpa using hu_eq1))
  have hgP2 : gP ^ 2 = 1 := by rw [← map_pow, sq, stabInv_mul_self, map_one]
  obtain ⟨hf_conj, hf_c_eq, _, _⟩ := pgl_involution_conj_upper hF hfP1 hfP2
  obtain ⟨hg_conj, hg_c_eq, _, _⟩ := pgl_involution_conj_upper hF hgP1 hgP2
  let kP : PGL(2, F) := hf_conj⁻¹ * hg_conj
  have hkf : kP⁻¹ * fP * kP = gP := by
    have h1 := hf_c_eq.trans hg_c_eq.symm
    calc kP⁻¹ * fP * kP = hg_conj⁻¹ * (hf_conj * fP * hf_conj⁻¹) * hg_conj := by
          simp [kP, mul_assoc]
      _ = hg_conj⁻¹ * (hg_conj * gP * hg_conj⁻¹) * hg_conj := by rw [h1]
      _ = gP := by group
  let h : stabUnitCircle F E := φ.symm kP
  have hconj : h⁻¹ * f * h = stabInv := φ.injective <| by
    simp only [map_mul, map_inv, h, MulEquiv.apply_symm_apply]; exact hkf
  let B' : Finset (rootsOfUnity (Fintype.card F + 1) E) := B.image (h⁻¹ • ·)
  have hB'5 : B'.card = 5 := by rw [Finset.card_image_of_injective _ (MulAction.injective _), hB5]
  have hB'inv : B'.image ((stabInv : stabUnitCircle F E) • ·) = B' := by
    rw [← hconj]
    ext u; simp only [Finset.mem_image, B']
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨f • v, hBf ▸ Finset.mem_image_of_mem _ hv, by simp [mul_smul]⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hBf.symm ▸ hv)
      exact ⟨h⁻¹ • w, ⟨w, hw, rfl⟩, by simp [mul_smul]⟩
  have hB'P5 : (B'.image e).card = 5 := by rw [Finset.card_image_of_injective _ e.injective, hB'5]
  have hB'Pg : (B'.image e).image (gP • ·) = B'.image e := by
    ext p; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨stabInv • u, hB'inv ▸ Finset.mem_image_of_mem _ hu,
        unitCircleEquivProjLine_smul hF hE stabInv u⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hB'inv.symm ▸ hu)
      exact ⟨e v, ⟨v, hv, rfl⟩, (unitCircleEquivProjLine_smul hF hE stabInv v).symm⟩
  obtain ⟨αP, βP, γP', hγP', hαγ, hβγ, hαβ, hαgβ, hBP_eq⟩ :=
    pgl_eq_five_tuple_of_card_five_fixed hF hm hB'P5 hgP1 hB'Pg
  have he1 : gP • e 1 = e 1 := by
    rw [← unitCircleEquivProjLine_smul hF hE stabInv 1, stabInv_smul, inv_one]
  obtain ⟨_, _, _, hγ'_uniq⟩ := pgl_orderOf_and_fixedPoint_of_card_five_fixed hF hm hB'P5 hgP1 hB'Pg
  have hγ_is_e1 : γP' = e 1 := (hγ'_uniq γP' hγP').trans (hγ'_uniq (e 1) he1).symm
  subst hγ_is_e1
  let α : rootsOfUnity (Fintype.card F + 1) E := e.symm αP
  let β : rootsOfUnity (Fintype.card F + 1) E := e.symm βP
  have h_inv_smul (u : rootsOfUnity (Fintype.card F + 1) E) : e u⁻¹ = gP • e u := by
    rw [← stabInv_smul (F := F) (E := E) u, unitCircleEquivProjLine_smul]
  have hα_ne1 : α ≠ 1 := fun h0 ↦ hαγ (by
    have := congrArg e h0; rwa [e.apply_symm_apply] at this)
  have hβ_ne1 : β ≠ 1 := fun h0 ↦ hβγ (by
    have := congrArg e h0; rwa [e.apply_symm_apply] at this)
  have hα_ne_β : α ≠ β := fun h0 ↦ hαβ (e.symm.injective.eq_iff.mp h0)
  have hα_ne_βinv : α ≠ β⁻¹ := fun h0 ↦ hαgβ <| by
    have he := congrArg e h0
    rwa [e.apply_symm_apply, h_inv_smul, e.apply_symm_apply] at he
  refine ⟨h, α, β, hα_ne1, hβ_ne1, hα_ne_β, hα_ne_βinv, ?_⟩
  have hB'_eq : ({α, α⁻¹, β, β⁻¹, 1} : Finset (rootsOfUnity (Fintype.card F + 1) E)) = B' := by
    apply Finset.image_injective e.injective
    have he_img : ({α, α⁻¹, β, β⁻¹, 1} : Finset _).image e =
        {αP, gP • αP, βP, gP • βP, e 1} := by
      simp only [Finset.image_insert, Finset.image_singleton, α, β, e.apply_symm_apply,
        h_inv_smul]
    rw [he_img, ← hBP_eq]
  rw [hB'_eq]
  ext u; simp only [Finset.mem_image, B']
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa [smul_inv_smul] using hv
  · intro hu; exact ⟨h⁻¹ • u, ⟨u, hu, rfl⟩, by simp [smul_inv_smul]⟩

end FixedPointsAndOrbits

end Papers.arxiv_2106_10903
