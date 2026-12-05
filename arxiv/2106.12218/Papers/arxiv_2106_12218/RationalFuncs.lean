module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Makhul, Arne Winterhof, "Normality of
   the Thue-Morse function for finite fields along polynomial values", arXiv:2106.12218,
   https://arxiv.org/abs/2106.12218, DOI: https://doi.org/10.1007/s40993-022-00335-8. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12218.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# Inverse Monomials and Rational Functions (`Section 5`)

This module formalizes Section 5 and the inverse-monomial results from Mehdi Makhul and Arne
Winterhof, *"Normality of the Thue-Morse function for finite fields along polynomial values"*
(`arXiv:2106.12218`). All declarations are proved unconditionally under standard Lean axioms.

## Main declarations

- `pow_card_sub_one_sub_eq_pow_inv`: identification $\xi^{q - 1 - d} = (\xi^d)^{-1}$ on
  $\mathbb{F}_q$ for $1 \le d < q - 1$.
- `abs_card_patternSetFun_inv_sub_le_of_not_dvd`: Moreno–Moreno pattern bound for $\xi \mapsto
  (\xi^d)^{-1}$ when $\gcd(d, p) = 1$.
- `abs_card_patternSetFun_inv_sub_le`: full Frobenius-reduced Moreno–Moreno pattern bound for
  $\xi \mapsto (\xi^d)^{-1}$.
- `abs_card_patternSet_inv_sub_le`: `Theorem \ref{inv}` for the monomial $X^{q - 1 - d}$ with
  $1 \le d < q$ (including the boundary case $d = q - 1$).
- `tendsto_card_patternSetFun_inv_div_atTop_r`: $r$-normality along $\xi \mapsto (\xi^d)^{-1}$.
- `tendsto_card_patternSetFun_inv_div_atTop_p`: $p$-normality along $\xi \mapsto (\xi^d)^{-1}$
  for $1 \le s \le \lfloor (r - 1)/2 \rfloor$.

## Source correspondence

`main.tex` (`arXiv:2106.12218`):
- Section 1.3 (lines 195–212): `Theorem \ref{inv}` (`abs_card_patternSet_inv_sub_le`),
  $r$-normality (`tendsto_card_patternSetFun_inv_div_atTop_r`), and $p$-normality
  (`tendsto_card_patternSetFun_inv_div_atTop_p`).
- Section 5 (lines 501–561): Frobenius reduction (`abs_card_patternSetFun_inv_sub_le`),
  Artin–Schreier rational impossibility over $\overline{\mathbb{F}_q}$ via differentiation and
  multiplicity counting, and application of `ExponentialSum.norm_sum_traceAddChar_ratFunc_le`.

## Formalization Notes

None in Section 5 (`Theorem \ref{inv}` holds for $d = q - 1$ as well, even though $0^0 = 1 \ne
(0^{q-1})^{-1} = 0$).
-/

public section

namespace Papers.arxiv_2106_12218

open Polynomial Finset
open scoped BigOperators

section InverseMonomial

/-- For `1 ≤ d < Fintype.card Fq - 1`, the monomial `ξ ^ (Fintype.card Fq - 1 - d)` coincides
pointwise with `(ξ ^ d)⁻¹` on `Fq` (including at `ξ = 0` via `0⁻¹ = 0`). -/
theorem pow_card_sub_one_sub_eq_pow_inv {Fq : Type*} [Field Fq] [Fintype Fq] {d : ℕ}
    (hd1 : 1 ≤ d) (hd2 : d < Fintype.card Fq - 1) (ξ : Fq) :
    ξ ^ (Fintype.card Fq - 1 - d) = (ξ ^ d)⁻¹ := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [zero_pow (by omega), zero_pow (by omega), inv_zero]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, show Fintype.card Fq - 1 - d + d = Fintype.card Fq - 1 by omega]
    exact FiniteField.pow_card_sub_one_eq_one ξ hξ

end InverseMonomial

section RationalBoundHelpers

private lemma exists_pow_mul_not_dvd {L : Type*} [Field L] (w : L[X]) (hw : w.natDegree = 1) :
    ∀ n : ℕ, ∀ v : L[X], v.natDegree = n → v ≠ 0 →
      ∃ (e : ℕ) (v₁ : L[X]), v = w ^ e * v₁ ∧ ¬ w ∣ v₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hdeg hv0
    by_cases hdiv : w ∣ v
    · obtain ⟨v', rfl⟩ := hdiv
      have hv'0 : v' ≠ 0 := right_ne_zero_of_mul hv0
      have hw0 : w ≠ 0 := left_ne_zero_of_mul hv0
      have hdeg' : v'.natDegree < n := by
        rw [← hdeg, Polynomial.natDegree_mul hw0 hv'0, hw]
        omega
      obtain ⟨e, v₁, hv₁_eq, hnot⟩ := ih v'.natDegree hdeg' v' rfl hv'0
      exact ⟨e + 1, v₁, by rw [hv₁_eq, pow_succ', mul_assoc], hnot⟩
    · exact ⟨0, v, by simp, hdiv⟩

private lemma le_of_pow_dvd_pow_mul {L : Type*} [Field L] {w M : L[X]}
    (hw_irr : Irreducible w) (hM : ¬ w ∣ M) {a b : ℕ} (hdvd : w ^ a ∣ w ^ b * M) :
    a ≤ b := by
  by_contra! hlt
  have hw0 : w ≠ 0 := hw_irr.ne_zero
  have hsplit : w ^ a = w ^ b * w ^ (a - b) := by
    rw [← pow_add, Nat.add_sub_cancel' hlt.le]
  rw [hsplit] at hdvd
  have hdvd' : w ^ (a - b) ∣ M := (mul_dvd_mul_iff_left (pow_ne_zero b hw0)).mp hdvd
  exact hM ((dvd_pow_self w (by omega)).trans hdvd')

private lemma pow_dvd_poly_denom_of_eq {L : Type*} [Field L] {p : ℕ} (hp : 2 ≤ p)
    {f g u v : L[X]} (huv : IsCoprime u v)
    (heq : f * v ^ p = (u ^ p - u * v ^ (p - 1)) * g) :
    v ^ p ∣ g := by
  obtain ⟨a, b, hab⟩ := (huv.pow_left (m := p)).symm
  have hcop : IsCoprime v (u ^ p - u * v ^ (p - 1)) := by
    refine ⟨a + b * u * v ^ (p - 2), b, ?_⟩
    rw [show p - 1 = (p - 2) + 1 by omega, pow_succ]
    linear_combination hab
  exact (hcop.pow_left (m := p)).dvd_of_dvd_mul_left ⟨f, by rw [← heq, mul_comm]⟩

private lemma deriv_identity_of_eq {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p]
    {f g u v : L[X]} (hv0 : v ≠ 0) (heq : f * v ^ p = (u ^ p - u * v ^ (p - 1)) * g) :
    (derivative f * g - f * derivative g) * v ^ 2 =
      (u * derivative v - derivative u * v) * g ^ 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdp : ∀ q : L[X], derivative (q ^ p) = 0 := fun q ↦ by
    rw [derivative_pow, CharP.cast_eq_zero L p, map_zero, zero_mul, zero_mul]
  have hp_sub_1 : ((p - 1 : ℕ) : L) = -1 := by
    have h : ((p - 1 : ℕ) : L) + 1 = 0 := by
      norm_cast
      rw [Nat.sub_add_cancel (by omega)]
      exact CharP.cast_eq_zero L p
    exact eq_neg_of_add_eq_zero_left h
  have hderiv := congrArg derivative heq
  simp only [derivative_mul, derivative_sub, hdp, zero_sub, mul_zero, add_zero] at hderiv
  have hduv : -(derivative u * v ^ (p - 1) + u * derivative (v ^ (p - 1))) =
      -(v ^ (p - 2) * (derivative u * v - u * derivative v)) := by
    rw [derivative_pow, hp_sub_1, show p - 1 - 1 = p - 2 by omega,
      show p - 1 = (p - 2) + 1 by omega, pow_succ]
    simp only [map_neg, map_one]
    ring
  rw [hduv] at hderiv
  have hmul_g := congrArg (· * g) hderiv
  have hvp : v ^ p = v ^ (p - 2) * v ^ 2 := by
    rw [← pow_add, show p - 2 + 2 = p by omega]
  have hLHS : v ^ (p - 2) * ((derivative f * g - f * derivative g) * v ^ 2) =
      v ^ (p - 2) * ((u * derivative v - derivative u * v) * g ^ 2) := by
    calc v ^ (p - 2) * ((derivative f * g - f * derivative g) * v ^ 2)
        = derivative f * (v ^ (p - 2) * v ^ 2) * g -
            f * (v ^ (p - 2) * v ^ 2) * derivative g := by
          ring
      _ = derivative f * v ^ p * g - f * v ^ p * derivative g := by rw [← hvp]
      _ = (-(v ^ (p - 2) * (derivative u * v - u * derivative v)) * g +
            (u ^ p - u * v ^ (p - 1)) * derivative g) * g -
          ((u ^ p - u * v ^ (p - 1)) * g) * derivative g := by
          rw [← hmul_g, heq]
      _ = v ^ (p - 2) * ((u * derivative v - derivative u * v) * g ^ 2) := by ring
  exact mul_left_cancel₀ (pow_ne_zero (p - 2) hv0) hLHS

private lemma not_exists_liftFieldHom_inv_ratFunc_eq_pow_sub {p r s : ℕ} [Fact p.Prime]
    {Fq : Type*} [Field Fq] [Algebra (ZMod p) Fq]
    (B : Module.Basis (Fin r) (ZMod p) Fq) {d : ℕ} (hd1 : 1 ≤ d) (hd_ndvd : ¬ p ∣ d)
    {α : Fin s → Fq} (hα : Function.Injective α) {a : Fin s → ZMod p} (ha : a ≠ 0) :
    let f : Fq[X] := ∑ j : Fin s, C (dualBasisSum B * algebraMap (ZMod p) Fq (a j)) *
      ∏ i ∈ Finset.univ.erase j, (X + C (α i)) ^ d
    let g : Fq[X] := ∏ i : Fin s, (X + C (α i)) ^ d
    ¬ ∃ H : RatFunc (AlgebraicClosure Fq),
      RatFunc.liftFieldHom (algebraMap Fq (AlgebraicClosure Fq))
        (algebraMap Fq[X] (RatFunc Fq) f / algebraMap Fq[X] (RatFunc Fq) g) = H ^ p - H := by
  intro f g ⟨H, hH⟩
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  set L := AlgebraicClosure Fq
  set ι : Fq →+* L := algebraMap Fq L
  have _ : CharP L p := charP_of_injective_algebraMap ι.injective p
  have hg0 : g ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero d (X_add_C_ne_zero (α i))
  rw [RatFunc.liftFieldHom_div_eq_pow_sub_iff ι (Fact.out : p.Prime).one_le hg0] at hH
  set u : L[X] := H.num
  set v : L[X] := H.denom
  set f_ι : L[X] := f.map ι
  set g_ι : L[X] := g.map ι
  have hv_dvd : v ^ p ∣ g_ι :=
    pow_dvd_poly_denom_of_eq (Fact.out : p.Prime).two_le H.isCoprime_num_denom hH
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin s, a j₀ ≠ 0 := by
    by_contra! h0
    exact ha (funext h0)
  set w : L[X] := X + C (ι (α j₀))
  have hw_irr : Irreducible w := by
    simpa [w, sub_eq_add_neg] using Polynomial.irreducible_X_sub_C (-ι (α j₀))
  have hw_prime : Prime w := hw_irr.prime
  have hw_deg : w.natDegree = 1 := Polynomial.natDegree_X_add_C _
  have hw_deriv : derivative w = 1 := by simp [w]
  set Q : L[X] := ∏ i ∈ Finset.univ.erase j₀, (X + C (ι (α i))) ^ d
  have hg_ι : g_ι = w ^ d * Q := by
    dsimp only [g_ι, g, w, Q]
    rw [Polynomial.map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp [Polynomial.map_pow, Polynomial.map_add]
  have hnot_w_Q : ¬ w ∣ Q := by
    classical
    have hprod_dvd : ∀ (t : Finset (Fin s)) (φ : Fin s → L[X]),
        w ∣ ∏ i ∈ t, φ i → ∃ i ∈ t, w ∣ φ i := by
      intro t φ
      induction t using Finset.induction_on with
      | empty =>
          intro h1
          exact False.elim (hw_irr.not_isUnit (isUnit_of_dvd_one h1))
      | insert i t hi ih =>
          rw [Finset.prod_insert hi]
          intro hmul
          rcases (Prime.dvd_mul hw_prime).mp hmul with hti | ht
          · exact ⟨i, Finset.mem_insert_self i t, hti⟩
          · obtain ⟨j, hj, hjt⟩ := ih ht
            exact ⟨j, Finset.mem_insert_of_mem hj, hjt⟩
    intro hdiv
    obtain ⟨i, hi, hidvd⟩ := hprod_dvd _ _ hdiv
    have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
    have hidvd1 : w ∣ X + C (ι (α i)) := Prime.dvd_of_dvd_pow hw_prime hidvd
    have hev : (X + C (ι (α i))).eval (-ι (α j₀)) = 0 :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hidvd1 (by simp [w])
    simp only [eval_add, eval_X, eval_C] at hev
    have heq_α : ι (α i) = ι (α j₀) := by linear_combination hev
    exact hne (hα (ι.injective heq_α))
  have hnot_w_f : ¬ w ∣ f_ι := by
    intro hdiv
    have hev0 : f_ι.eval (-ι (α j₀)) = 0 :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdiv (by simp [w])
    have hev_prod : ∀ j : Fin s, j ≠ j₀ →
        ((∏ i ∈ Finset.univ.erase j, (X + C (ι (α i))) ^ d).eval (-ι (α j₀))) = 0 := by
      intro j hj
      rw [eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩) ?_
      simp [zero_pow (by omega : d ≠ 0)]
    have hev_f : f_ι.eval (-ι (α j₀)) =
        ι (dualBasisSum B * algebraMap (ZMod p) Fq (a j₀)) *
          ∏ i ∈ Finset.univ.erase j₀, (-ι (α j₀) + ι (α i)) ^ d := by
      dsimp only [f_ι, f]
      rw [Polynomial.map_sum, eval_finsetSum, Finset.sum_eq_single j₀]
      · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, eval_mul, eval_C,
          eval_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [Polynomial.map_pow, Polynomial.map_add]
      · intro j _ hj
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_pow,
          Polynomial.map_add, Polynomial.map_X, eval_mul, eval_C]
        rw [hev_prod j hj, mul_zero]
      · simp
    rw [hev_f] at hev0
    have hcoeff0 : dualBasisSum B * algebraMap (ZMod p) Fq (a j₀) ≠ 0 := by
      refine mul_ne_zero (dualBasisSum_ne_zero B) ?_
      exact (map_ne_zero_iff _ (algebraMap (ZMod p) Fq).injective).mpr hj₀
    rcases mul_eq_zero.mp hev0 with hc | hp0
    · exact hcoeff0 (ι.injective (hc.trans (map_zero ι).symm))
    · obtain ⟨i, hi, hip0⟩ := Finset.prod_eq_zero_iff.mp hp0
      have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
      have hbase : -ι (α j₀) + ι (α i) = 0 := eq_zero_of_pow_eq_zero hip0
      have heq_α : ι (α i) = ι (α j₀) := by linear_combination hbase
      exact hne (hα (ι.injective heq_α))
  obtain ⟨e, v₁, hv_eq, hnot_w_v₁⟩ :=
    exists_pow_mul_not_dvd w hw_deg v.natDegree v rfl H.denom_ne_zero
  have he_le : 2 * e ≤ d := by
    have hpe_dvd : w ^ (p * e) ∣ w ^ d * Q := by
      have h1 : w ^ (p * e) ∣ v ^ p := by
        rw [hv_eq, mul_pow, ← pow_mul, mul_comm e p]
        exact dvd_mul_right _ _
      exact h1.trans (hg_ι ▸ hv_dvd)
    have hpe_le : p * e ≤ d := le_of_pow_dvd_pow_mul hw_irr hnot_w_Q hpe_dvd
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    nlinarith
  have hderiv_id := deriv_identity_of_eq H.denom_ne_zero hH
  have hg_deriv : derivative g_ι = w ^ (d - 1) * (C (d : L) * Q + w * derivative Q) := by
    rw [hg_ι, derivative_mul, derivative_pow, hw_deriv, mul_one]
    have hwd : w ^ d = w ^ (d - 1) * w := by
      rw [← pow_succ, Nat.sub_add_cancel hd1]
    conv_lhs => rhs; lhs; rw [hwd]
    ring
  set R : L[X] := w * (derivative f_ι * Q - f_ι * derivative Q) - f_ι * C (d : L) * Q
  have hnot_w_R : ¬ w ∣ R := by
    intro hdiv
    have hdiv_prod : w ∣ f_ι * C (d : L) * Q := by
      have hsub := dvd_sub (dvd_mul_right w (derivative f_ι * Q - f_ι * derivative Q)) hdiv
      simpa [R] using hsub
    rcases (Prime.dvd_mul hw_prime).mp hdiv_prod with h1 | hQ
    · rcases (Prime.dvd_mul hw_prime).mp h1 with hf | hdC
      · exact hnot_w_f hf
      · have hdL : (d : L) ≠ 0 := by
          intro h0
          exact hd_ndvd ((CharP.cast_eq_zero_iff L p d).mp h0)
        exact hw_irr.not_isUnit (isUnit_of_dvd_unit hdC (isUnit_C.mpr hdL.isUnit))
    · exact hnot_w_Q hQ
  have hnot_w_v1sq : ¬ w ∣ v₁ ^ 2 := by
    intro hdiv
    exact hnot_w_v₁ (Prime.dvd_of_dvd_pow hw_prime hdiv)
  have hnot_w_Rv : ¬ w ∣ R * v₁ ^ 2 := fun h ↦ by
    rcases (Prime.dvd_mul hw_prime).mp h with hR | hv1
    · exact hnot_w_R hR
    · exact hnot_w_v1sq hv1
  have hLHS_eq : (derivative f_ι * g_ι - f_ι * derivative g_ι) * v ^ 2 =
      w ^ (d - 1 + 2 * e) * (R * v₁ ^ 2) := by
    have hwd : w ^ d = w ^ (d - 1) * w := by
      rw [← pow_succ, Nat.sub_add_cancel hd1]
    rw [hg_deriv, hg_ι, hv_eq, mul_pow, ← pow_mul, mul_comm e 2, pow_add]
    conv_lhs => lhs; lhs; rhs; rw [hwd]
    dsimp only [R]
    ring
  have h2d_dvd_RHS : w ^ (2 * d) ∣ (u * derivative v - derivative u * v) * g_ι ^ 2 := by
    rw [hg_ι, mul_pow, ← pow_mul, mul_comm d 2]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have h2d_dvd_LHS : w ^ (2 * d) ∣ w ^ (d - 1 + 2 * e) * (R * v₁ ^ 2) :=
    hLHS_eq ▸ hderiv_id ▸ h2d_dvd_RHS
  have hle : 2 * d ≤ d - 1 + 2 * e := le_of_pow_dvd_pow_mul hw_irr hnot_w_Rv h2d_dvd_LHS
  omega

end RationalBoundHelpers

section RationalBound

/-- Moreno–Moreno pattern bound for $\varphi(\xi) = (\xi^d)^{-1}$ when $p \nmid d$. -/
theorem abs_card_patternSetFun_inv_sub_le_of_not_dvd {p r s : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hs : 1 ≤ s) {d : ℕ} (hd1 : 1 ≤ d) (hd_ndvd : ¬ p ∣ d) {α : Fin s → Fq}
    (hα : Function.Injective α) (c : Fin s → ZMod p) :
    |(patternSetFun B (fun ξ : Fq ↦ (ξ ^ d)⁻¹) α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
      (((d : ℝ) + 1) * s - 2) * Real.sqrt (Fintype.card Fq) + s + 1 := by
  classical
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  refine (abs_card_patternSetFun_sub_le B hs (fun ξ : Fq ↦ (ξ ^ d)⁻¹) α c).trans ?_
  refine Finset.sup'_le _ _ fun a ha ↦ ?_
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  let f : Fq[X] := ∑ j : Fin s, C (dualBasisSum B * algebraMap (ZMod p) Fq (a j)) *
    ∏ i ∈ Finset.univ.erase j, (X + C (α i)) ^ d
  let g : Fq[X] := ∏ i : Fin s, (X + C (α i)) ^ d
  have hg_monic : g.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_add_C (α i)).pow d
  have hg0 : g ≠ 0 := hg_monic.ne_zero
  have hg_deg : g.natDegree = s * d := by
    dsimp only [g]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_add_C (α i)).pow d]
    simp [Polynomial.natDegree_pow]
  have hf_deg : f.natDegree ≤ g.natDegree := by
    dsimp only [f]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have hprod_deg : (∏ i ∈ Finset.univ.erase j, (X + C (α i)) ^ d).natDegree = (s - 1) * d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦
        (Polynomial.monic_X_add_C (α i)).pow d]
      simp [Polynomial.natDegree_pow, Finset.card_erase_of_mem]
    rw [hprod_deg, hg_deg]
    exact Nat.mul_le_mul_right d (Nat.sub_le s 1)
  have hnot := not_exists_liftFieldHom_inv_ratFunc_eq_pow_sub B hd1 hd_ndvd hα ha0
  have hweil := ExponentialSum.norm_sum_traceAddChar_ratFunc_le p Fq hg0 hf_deg hnot
  set L := AlgebraicClosure Fq
  set ι : Fq →+* L := algebraMap Fq L
  have hroot_set : g.rootSet L = ↑(Finset.univ.image (fun i : Fin s ↦ -ι (α i))) := by
    ext x
    simp only [Polynomial.mem_rootSet, hg0, ne_eq, not_false_eq_true, true_and,
      Finset.mem_coe, Finset.mem_image, Finset.mem_univ]
    dsimp only [g]
    rw [map_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, _, hi⟩
      refine ⟨i, ?_⟩
      have hi0 : (aeval x) (X + C (α i)) = 0 := eq_zero_of_pow_eq_zero (by simpa using hi)
      rw [map_add, aeval_X, aeval_C] at hi0
      exact (eq_neg_of_add_eq_zero_left hi0).symm
    · rintro ⟨i, rfl⟩
      refine ⟨i, Finset.mem_univ i, ?_⟩
      have h0 : -ι (α i) + algebraMap Fq L (α i) = 0 := neg_add_cancel _
      simp [h0, show d ≠ 0 by omega]
  have hroot_card : (g.rootSet L).ncard = s := by
    rw [hroot_set, Set.ncard_coe_finset, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      exact hα (ι.injective (neg_inj.mp hij))
  let G_nz : Finset Fq := Finset.univ.filter (fun ξ : Fq ↦ g.eval ξ ≠ 0)
  let G_z : Finset Fq := Finset.univ.filter (fun ξ : Fq ↦ g.eval ξ = 0)
  have hsum_split : (∑ ξ : Fq, (FiniteField.traceAddChar p Fq
      (dualBasisSum B * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * ((ξ + α i) ^ d)⁻¹) : ℂ)) =
      (∑ ξ ∈ G_nz, (FiniteField.traceAddChar p Fq (f.eval ξ / g.eval ξ) : ℂ)) +
      (∑ ξ ∈ G_z, (FiniteField.traceAddChar p Fq
        (dualBasisSum B * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) *
          ((ξ + α i) ^ d)⁻¹) : ℂ)) := by
    have hnot_eq : Finset.univ.filter (fun ξ : Fq ↦ ¬ g.eval ξ ≠ 0) = G_z := by
      ext ξ; simp [G_z]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ξ : Fq ↦ g.eval ξ ≠ 0), hnot_eq]
    congr 1
    refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
    have hξ_nz : g.eval ξ ≠ 0 := (Finset.mem_filter.mp hξ).2
    have hval : f.eval ξ / g.eval ξ = dualBasisSum B *
        ∑ j : Fin s, algebraMap (ZMod p) Fq (a j) * ((ξ + α j) ^ d)⁻¹ := by
      have hg_eval : g.eval ξ = ∏ i : Fin s, (ξ + α i) ^ d := by
        dsimp only [g]; simp [eval_prod]
      have hf_eval : f.eval ξ = ∑ j : Fin s,
          (dualBasisSum B * algebraMap (ZMod p) Fq (a j)) *
            ∏ i ∈ Finset.univ.erase j, (ξ + α i) ^ d := by
        dsimp only [f]; simp [eval_finsetSum, eval_prod]
      rw [hf_eval, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hprod_er : g.eval ξ =
          (ξ + α j) ^ d * ∏ i ∈ Finset.univ.erase j, (ξ + α i) ^ d := by
        rw [hg_eval,
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ (ξ + α i) ^ d) (Finset.mem_univ j)]
      have her_nz : ∏ i ∈ Finset.univ.erase j, (ξ + α i) ^ d ≠ 0 := by
        intro h0
        apply hξ_nz
        rw [hprod_er, h0, mul_zero]
      rw [hprod_er, mul_div_mul_right _ _ her_nz, div_eq_mul_inv, mul_assoc]
    rw [hval]
  have hGz_card : G_z.card ≤ s := by
    have hsub : G_z ⊆ Finset.univ.image (fun i : Fin s ↦ -α i) := by
      intro ξ hξ
      have h0 : g.eval ξ = 0 := (Finset.mem_filter.mp hξ).2
      dsimp only [g] at h0
      rw [eval_prod, Finset.prod_eq_zero_iff] at h0
      obtain ⟨i, _, hi⟩ := h0
      have hi' : (ξ + α i) ^ d = 0 := by simpa using hi
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_univ i, (eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hi')).symm⟩
    calc G_z.card ≤ (Finset.univ.image (fun i : Fin s ↦ -α i)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
      _ = s := Finset.card_fin s
  have hnorm_Gz : ‖∑ ξ ∈ G_z, (FiniteField.traceAddChar p Fq
      (dualBasisSum B * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * ((ξ + α i) ^ d)⁻¹) : ℂ)‖ ≤
      (s : ℝ) := by
    calc ‖∑ ξ ∈ G_z, (FiniteField.traceAddChar p Fq
          (dualBasisSum B * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) * ((ξ + α i) ^ d)⁻¹) : ℂ)‖
        ≤ ∑ ξ ∈ G_z, ‖(FiniteField.traceAddChar p Fq
            (dualBasisSum B * ∑ i : Fin s, algebraMap (ZMod p) Fq (a i) *
              ((ξ + α i) ^ d)⁻¹) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ _ ∈ G_z, (1 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ FiniteField.norm_traceAddChar p _
      _ = (G_z.card : ℝ) := by simp
      _ ≤ (s : ℝ) := by exact_mod_cast hGz_card
  have htri := (hsum_split ▸ norm_add_le _ _).trans (add_le_add hweil hnorm_Gz)
  rw [hg_deg, hroot_card] at htri
  refine htri.trans_eq ?_
  push_cast
  ring

private lemma exists_mul_pow_not_dvd {p : ℕ} (hp : 2 ≤ p) :
    ∀ d : ℕ, 1 ≤ d → ∃ (d' j : ℕ), 1 ≤ d' ∧ ¬ p ∣ d' ∧ d = d' * p ^ j := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    by_cases hdiv : p ∣ d
    · obtain ⟨m, rfl⟩ := hdiv
      have hm1 : 1 ≤ m := by
        by_contra! hm0
        have : m = 0 := by omega
        subst this
        omega
      have hmlt : m < p * m := lt_mul_of_one_lt_left hm1 (by omega)
      obtain ⟨d', j, hd', hndvd, hm_eq⟩ := ih m hmlt hm1
      exact ⟨d', j + 1, hd', hndvd, by rw [hm_eq, pow_succ]; ring⟩
    · exact ⟨d, 0, hd, hdiv, by simp⟩

private lemma pow_pow_prime_add {Fq : Type*} [Field Fq] {p : ℕ} [Fact p.Prime] [CharP Fq p] :
    ∀ (j : ℕ) (x y : Fq), (x + y) ^ (p ^ j) = x ^ (p ^ j) + y ^ (p ^ j)
  | 0, x, y => by simp
  | j + 1, x, y => by
      rw [pow_succ, pow_mul, pow_mul, pow_mul, pow_pow_prime_add j x y, add_pow_char]

private lemma pow_pow_prime_bijective {Fq : Type*} [Field Fq] [Finite Fq] {p : ℕ} [Fact p.Prime]
    [CharP Fq p] : ∀ j : ℕ, Function.Bijective (fun x : Fq ↦ x ^ (p ^ j))
  | 0 => by
      rw [show (fun x : Fq ↦ x ^ (p ^ 0)) = id by ext x; simp]
      exact Function.bijective_id
  | j + 1 => by
      have hfrob : Function.Bijective (frobenius Fq p) :=
        Finite.injective_iff_bijective.mp (RingHom.injective (frobenius Fq p))
      have hcomp :
          (fun x : Fq ↦ x ^ (p ^ (j + 1))) = (frobenius Fq p) ∘ (fun x : Fq ↦ x ^ (p ^ j)) := by
        ext x
        simp [frobenius_def, pow_succ, pow_mul]
      rw [hcomp]
      exact hfrob.comp (pow_pow_prime_bijective j)

private lemma gcd_mul_pow_le_pow {p : ℕ} [Fact p.Prime] {d' j r : ℕ} (hd' : ¬ p ∣ d') :
    Nat.gcd (d' * p ^ j) (p ^ r) ≤ p ^ j := by
  have hcop : Nat.Coprime d' (p ^ r) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd').symm.pow_right r
  have hgcd_cop : Nat.Coprime (Nat.gcd (d' * p ^ j) (p ^ r)) d' :=
    hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
  have hdvd : Nat.gcd (d' * p ^ j) (p ^ r) ∣ p ^ j :=
    hgcd_cop.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
  exact Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos j) hdvd

/-- Moreno–Moreno pattern bound for $\varphi(\xi) = (\xi^d)^{-1}$ for any $d \ge 1$ via Frobenius
reduction. -/
theorem abs_card_patternSetFun_inv_sub_le {p r s : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (hs : 1 ≤ s)
    {d : ℕ} (hd : 1 ≤ d) {α : Fin s → Fq} (hα : Function.Injective α) (c : Fin s → ZMod p) :
    |(patternSetFun B (fun ξ : Fq ↦ (ξ ^ d)⁻¹) α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
      (((d : ℝ) / (Nat.gcd d (Fintype.card Fq) : ℝ) + 1) * s - 2) *
        Real.sqrt (Fintype.card Fq) + s + 1 := by
  have _ : CharP Fq p := charP_of_injective_algebraMap (algebraMap (ZMod p) Fq).injective p
  obtain ⟨d', j, hd', hd'_ndvd, rfl⟩ := exists_mul_pow_not_dvd (Fact.out : p.Prime).two_le d hd
  let F : Fq ≃ Fq := Equiv.ofBijective (fun x : Fq ↦ x ^ (p ^ j)) (pow_pow_prime_bijective j)
  have hF_apply : ∀ x : Fq, F x = x ^ (p ^ j) := fun _ ↦ rfl
  let α' : Fin s → Fq := fun i ↦ F (α i)
  have hα' : Function.Injective α' := F.injective.comp hα
  have hcard_eq :
      (patternSetFun B (fun ξ : Fq ↦ (ξ ^ (d' * p ^ j))⁻¹) α c).card =
        (patternSetFun B (fun ξ : Fq ↦ (ξ ^ d')⁻¹) α' c).card := by
    refine Finset.card_bij (fun ξ _ ↦ F ξ) ?_ ?_ ?_
    · intro ξ hξ
      rw [mem_patternSetFun] at hξ ⊢
      intro i
      have hi := hξ i
      have hpow : (ξ + α i) ^ (d' * p ^ j) = (F ξ + α' i) ^ d' := by
        rw [mul_comm d' (p ^ j), pow_mul, pow_pow_prime_add, ← hF_apply ξ, ← hF_apply (α i)]
      rwa [← hpow]
    · intro ξ₁ _ ξ₂ _ h
      exact F.injective h
    · intro η hη
      refine ⟨F.symm η, ?_, F.apply_symm_apply η⟩
      rw [mem_patternSetFun] at hη ⊢
      intro i
      have hi := hη i
      have hpow : (F.symm η + α i) ^ (d' * p ^ j) = (η + α' i) ^ d' := by
        rw [mul_comm d' (p ^ j), pow_mul, pow_pow_prime_add, ← hF_apply (F.symm η),
          F.apply_symm_apply, ← hF_apply (α i)]
      rwa [hpow]
  rw [hcard_eq]
  refine (abs_card_patternSetFun_inv_sub_le_of_not_dvd B hs hd' hd'_ndvd hα' c).trans ?_
  have hgcd_le : Nat.gcd (d' * p ^ j) (Fintype.card Fq) ≤ p ^ j := by
    rw [card_fq_eq_pow B]
    exact gcd_mul_pow_le_pow hd'_ndvd
  have hgcd_pos : (0 : ℝ) < (Nat.gcd (d' * p ^ j) (Fintype.card Fq) : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right (d' * p ^ j) Fintype.card_pos
  have hd'_le : (d' : ℝ) ≤ ((d' * p ^ j : ℕ) : ℝ) /
      (Nat.gcd (d' * p ^ j) (Fintype.card Fq) : ℝ) := by
    have hpj_pos : (0 : ℝ) < (p : ℝ) ^ j := by
      have : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      positivity
    calc (d' : ℝ) = ((d' : ℝ) * (p : ℝ) ^ j) / (p : ℝ) ^ j :=
          (mul_div_cancel_right₀ _ hpj_pos.ne').symm
      _ = ((d' * p ^ j : ℕ) : ℝ) / (p : ℝ) ^ j := by push_cast; rfl
      _ ≤ ((d' * p ^ j : ℕ) : ℝ) / (Nat.gcd (d' * p ^ j) (Fintype.card Fq) : ℝ) := by
          gcongr
          exact_mod_cast hgcd_le
  gcongr

/-- Inverse-monomial pattern bound: for $f_{q-1-d}(X) = X^{q-1-d}$ with
$1 \le d < q$, any injective $\alpha : \mathrm{Fin}\; s \to \mathbb{F}_q$ ($s \ge 1$), and any
$\underline{c} \in \mathbb{F}_p^s$,
$$
  \bigl| |\mathcal{T}(\underline{c}, \mathcal{A}, f_{q-1-d})| - p^{r-s} \bigr|
  \le \left(\left(\frac{d}{\gcd(d, q)} + 1\right)s - 2\right) q^{1/2} + s + 1.
$$ -/
theorem abs_card_patternSet_inv_sub_le {p r s : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq) (hs : 1 ≤ s)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < Fintype.card Fq) {α : Fin s → Fq}
    (hα : Function.Injective α) (c : Fin s → ZMod p) :
    |(patternSet B (X ^ (Fintype.card Fq - 1 - d)) α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤
      (((d : ℝ) / (Nat.gcd d (Fintype.card Fq) : ℝ) + 1) * s - 2) *
        Real.sqrt (Fintype.card Fq) + s + 1 := by
  by_cases hlt : d < Fintype.card Fq - 1
  · have hset : patternSet B (X ^ (Fintype.card Fq - 1 - d)) α c =
        patternSetFun B (fun ξ : Fq ↦ (ξ ^ d)⁻¹) α c := by
      ext ξ
      rw [mem_patternSet, mem_patternSetFun]
      simp only [eval_pow, eval_X, pow_card_sub_one_sub_eq_pow_inv hd1 hlt]
    rw [hset]
    exact abs_card_patternSetFun_inv_sub_le B hs hd1 hα c
  · have hd_eq : d = Fintype.card Fq - 1 := by omega
    subst hd_eq
    set q : ℕ := Fintype.card Fq
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hcard_le : ((patternSet B (X ^ (q - 1 - (q - 1))) α c).card : ℝ) ≤ q := by
      exact_mod_cast Finset.card_le_univ _
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      positivity
    have hpow_le : (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) ≤ q := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ s :=
        one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
      rw [zpow_sub₀ hp_pos.ne', zpow_natCast, zpow_natCast, div_le_iff₀ (by positivity)]
      calc (p : ℝ) ^ r = (q : ℝ) := by exact_mod_cast (card_fq_eq_pow B).symm
        _ = (q : ℝ) * 1 := (mul_one _).symm
        _ ≤ (q : ℝ) * (p : ℝ) ^ s := mul_le_mul_of_nonneg_left hp_ge1 (Nat.cast_nonneg q)
    have habs_le_q :
        |(patternSet B (X ^ (q - 1 - (q - 1))) α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| ≤ q :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    refine habs_le_q.trans ?_
    have hgcd_one : Nat.gcd (q - 1) q = 1 := by
      rw [show q = (q - 1) + 1 by omega]
      exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).gcd_eq_one
    rw [hgcd_one]
    have hq_cast : ((q - 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
      rw [Nat.cast_one, div_one, Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [hq_cast]
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hsqrt_nonneg : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
    have hs_step : ((q : ℝ) - 2) * Real.sqrt q + 2 ≤
        ((q : ℝ) * s - 2) * Real.sqrt q + s + 1 := by
      have h1 : (q : ℝ) ≤ (q : ℝ) * s := le_mul_of_one_le_right (Nat.cast_nonneg q) hs1
      nlinarith
    refine le_trans ?_ hs_step
    rcases eq_or_lt_of_le hq2 with hq_eq2 | hq3
    · rw [← hq_eq2]
      norm_num
    have hq3' : 3 ≤ q := hq3
    rcases eq_or_lt_of_le hq3' with hq_eq3 | hq4
    · rw [← hq_eq3]
      have h1 : (1 : ℝ) ≤ Real.sqrt 3 :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
      norm_num
      linarith
    · have h2 : (2 : ℝ) ≤ Real.sqrt q := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hq4)
      have hq_ge4 : (4 : ℝ) ≤ q := by exact_mod_cast hq4
      nlinarith

end RationalBound

section AsymptoticNormality

private lemma sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, Real.sqrt (x ^ n) = Real.sqrt x ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), sqrt_pow_nat hx n]

private lemma patternSetFun_inv_ratio_sub_one_abs_le {p r s : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq] (B : Module.Basis (Fin r) (ZMod p) Fq)
    (hs : 1 ≤ s) {d : ℕ} (hd : 1 ≤ d) {α : Fin s → Fq} (hα : Function.Injective α)
    (c : Fin s → ZMod p) :
    |((patternSetFun B (fun ξ : Fq ↦ (ξ ^ d)⁻¹) α c).card : ℝ) /
        (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) - 1| ≤
      ((((d : ℝ) + 1) * s - 2) * Real.sqrt (p ^ r) + (s + 1)) * (p : ℝ) ^ s / (p : ℝ) ^ r := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) := by positivity
  have hbase := abs_card_patternSetFun_inv_sub_le B hs hd hα c
  have hgcd_ge1 : (1 : ℝ) ≤ (Nat.gcd d (Fintype.card Fq) : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left (Fintype.card Fq) hd
  have hbound : (((d : ℝ) / (Nat.gcd d (Fintype.card Fq) : ℝ) + 1) * s - 2) *
      Real.sqrt (Fintype.card Fq) + s + 1 ≤
      (((d : ℝ) + 1) * s - 2) * Real.sqrt (p ^ r) + (s + 1) := by
    rw [card_fq_eq_pow B]
    have hdiv : (d : ℝ) / (Nat.gcd d (p ^ r) : ℝ) ≤ d := div_le_self (Nat.cast_nonneg d) (by
      exact_mod_cast Nat.gcd_pos_of_pos_left (p ^ r) hd)
    have : (((d : ℝ) / (Nat.gcd d (p ^ r) : ℝ) + 1) * s - 2) ≤ ((d : ℝ) + 1) * s - 2 := by
      gcongr
    push_cast
    linarith [mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg ((p : ℝ) ^ r))]
  have hratio : |((patternSetFun B (fun ξ : Fq ↦ (ξ ^ d)⁻¹) α c).card : ℝ) /
      (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) - 1| =
      |(patternSetFun B (fun ξ : Fq ↦ (ξ ^ d)⁻¹) α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| /
        (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) := by
    conv_rhs => rhs; rw [← abs_of_pos hpow_pos]
    rw [← abs_div, sub_div, div_self hpow_pos.ne']
  rw [hratio]
  calc |(patternSetFun B (fun ξ : Fq ↦ (ξ ^ d)⁻¹) α c).card - (p : ℝ) ^ ((r : ℤ) - (s : ℤ))| /
        (p : ℝ) ^ ((r : ℤ) - (s : ℤ))
      ≤ ((((d : ℝ) + 1) * s - 2) * Real.sqrt (p ^ r) + (s + 1)) /
          (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) := by
        gcongr
        exact hbase.trans hbound
    _ = ((((d : ℝ) + 1) * s - 2) * Real.sqrt (p ^ r) + (s + 1)) * (p : ℝ) ^ s / (p : ℝ) ^ r := by
        rw [zpow_sub₀ hp_pos.ne', zpow_natCast, zpow_natCast, div_div_eq_mul_div]

/-- **$r$-normality along $\xi \mapsto (\xi^d)^{-1}$**: for fixed $d \ge 1$, prime $p$, and
$s \ge 1$,
$$
  \lim_{r \to \infty} \frac{|\mathcal{T}(\underline{c}, \mathcal{A}, f_{-d})|}{p^{r - s}} = 1
$$
uniformly over all finite fields $\mathbb{F}_{p^r}$, bases $\mathcal{B}$, size-$s$ shift tuples
$\mathcal{A}$, and target vectors $\underline{c} \in \mathbb{F}_p^s$. -/
theorem tendsto_card_patternSetFun_inv_div_atTop_r {p d s : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    (hs : 1 ≤ s) (Fq : ℕ → Type*) [∀ r, Field (Fq r)] [∀ r, Fintype (Fq r)]
    [∀ r, Algebra (ZMod p) (Fq r)]
    (B : ∀ r : ℕ, 1 ≤ r → Module.Basis (Fin r) (ZMod p) (Fq r))
    (α : ∀ r : ℕ, Fin s → Fq r) (hα : ∀ᶠ r in Filter.atTop, Function.Injective (α r))
    (c : ℕ → Fin s → ZMod p) :
    Filter.Tendsto
      (fun r : ℕ ↦ if hr : 1 ≤ r then
        ((patternSetFun (B r hr) (fun ξ : Fq r ↦ (ξ ^ d)⁻¹) (α r) (c r)).card : ℝ) /
          (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) else 0)
      Filter.atTop (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hsqrt_gt1 : 1 < Real.sqrt p := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt p := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have h1 : Filter.Tendsto (fun r : ℕ ↦ (Real.sqrt p)⁻¹ ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hsqrt_gt1)
  have h2 : Filter.Tendsto (fun r : ℕ ↦ (p : ℝ)⁻¹ ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
  let C₁ : ℝ := (((d : ℝ) + 1) * s - 2) * (p : ℝ) ^ s
  let C₂ : ℝ := ((s : ℝ) + 1) * (p : ℝ) ^ s
  have hmaj : Filter.Tendsto
      (fun r : ℕ ↦ C₁ * (Real.sqrt p)⁻¹ ^ r + C₂ * (p : ℝ)⁻¹ ^ r) Filter.atTop (nhds 0) := by
    simpa using (h1.const_mul C₁).add (h2.const_mul C₂)
  refine squeeze_zero' ?_ ?_ hmaj
  · exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [hα, Filter.eventually_ge_atTop 1] with r hαr hr
    simp only [hr, ↓reduceDIte, Real.norm_eq_abs]
    have hbound := patternSetFun_inv_ratio_sub_one_abs_le (B r hr) hs hd hαr (c r)
    refine hbound.trans_eq ?_
    have hsq_pow : Real.sqrt ((p : ℝ) ^ r) = Real.sqrt p ^ r := sqrt_pow_nat hp_pos.le r
    have hp_pow_eq : (p : ℝ) ^ r = Real.sqrt p ^ r * Real.sqrt p ^ r := by
      rw [← hsq_pow, Real.mul_self_sqrt (by positivity)]
    have hsqrt_r_ne : Real.sqrt p ^ r ≠ 0 := pow_ne_zero r (Real.sqrt_pos.mpr hp_pos).ne'
    calc ((((d : ℝ) + 1) * s - 2) * Real.sqrt (p ^ r) + (s + 1)) * (p : ℝ) ^ s / (p : ℝ) ^ r
        = (((d : ℝ) + 1) * s - 2) * (p : ℝ) ^ s * (Real.sqrt ((p : ℝ) ^ r) / (p : ℝ) ^ r) +
            ((s : ℝ) + 1) * (p : ℝ) ^ s * ((p : ℝ) ^ r)⁻¹ := by
          ring
      _ = C₁ * (Real.sqrt p)⁻¹ ^ r + C₂ * (p : ℝ)⁻¹ ^ r := by
          rw [hsq_pow]
          conv_lhs => lhs; rhs; rw [hp_pow_eq]
          rw [div_mul_cancel_left₀ hsqrt_r_ne, inv_pow, inv_pow]

/-- **$p$-normality along $\xi \mapsto (\xi^d)^{-1}$**: for fixed $d \ge 1$, $r$, and
$1 \le s \le \lfloor (r - 1)/2 \rfloor$,
$$
  \lim_{p \to \infty} \frac{|\mathcal{T}(\underline{c}, \mathcal{A}, f_{-d})|}{p^{r - s}} = 1
$$
as $p$ ranges over primes, uniformly over all finite fields $\mathbb{F}_{p^r}$, bases
$\mathcal{B}$, size-$s$ shift tuples $\mathcal{A}$, and target vectors $\underline{c} \in
\mathbb{F}_p^s$. -/
theorem tendsto_card_patternSetFun_inv_div_atTop_p {d r s : ℕ} (hd : 1 ≤ d) (hs1 : 1 ≤ s)
    (hs2 : s ≤ (r - 1) / 2) (Fq : ∀ p : ℕ, p.Prime → Type*) [∀ p hp, Field (Fq p hp)]
    [∀ p hp, Fintype (Fq p hp)] [∀ p hp, Algebra (ZMod p) (Fq p hp)]
    (B : ∀ p : ℕ, (hp : p.Prime) → Module.Basis (Fin r) (ZMod p) (Fq p hp))
    (α : ∀ p : ℕ, (hp : p.Prime) → Fin s → Fq p hp)
    (hα : ∀ p hp, Function.Injective (α p hp))
    (c : ∀ p : ℕ, (hp : p.Prime) → Fin s → ZMod p) :
    Filter.Tendsto
      (fun p : ℕ ↦ if hp : p.Prime then
        ((patternSetFun (B p hp) (fun ξ : Fq p hp ↦ (ξ ^ d)⁻¹) (α p hp)
          (c p hp)).card : ℝ) / (p : ℝ) ^ ((r : ℤ) - (s : ℤ)) else 0)
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrs : 2 * s + 1 ≤ r := by omega
  have h2 : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun p : ℕ ↦ (Real.sqrt (p : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    simpa [Real.sqrt_inv, Real.sqrt_zero] using h2.sqrt
  let C₁ : ℝ := ((d : ℝ) + 1) * s - 2
  let C₂ : ℝ := (s : ℝ) + 1
  have hmaj : Filter.Tendsto
      (fun p : ℕ ↦ C₁ * (Real.sqrt (p : ℝ))⁻¹ + C₂ * (p : ℝ)⁻¹)
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds 0) := by
    have hsum : Filter.Tendsto
        (fun p : ℕ ↦ C₁ * (Real.sqrt (p : ℝ))⁻¹ + C₂ * (p : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa using (h1.const_mul C₁).add (h2.const_mul C₂)
    exact hsum.mono_left inf_le_left
  refine squeeze_zero' ?_ ?_ hmaj
  · exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
  · have hmem : {p : ℕ | p.Prime} ∈ Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime} :=
      Filter.mem_inf_of_right (Filter.mem_principal_self _)
    filter_upwards [hmem] with p hp
    have hpf : p.Prime := hp
    have _ : Fact p.Prime := ⟨hpf⟩
    simp only [hpf, ↓reduceDIte, Real.norm_eq_abs]
    have hbound := patternSetFun_inv_ratio_sub_one_abs_le (B p hpf) hs1 hd (hα p hpf) (c p hpf)
    refine hbound.trans ?_
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hC₁_nonneg : 0 ≤ C₁ := by
      dsimp only [C₁]
      have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hs_ge1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      nlinarith
    have hsqrt_pr :
        Real.sqrt ((p : ℝ) ^ r) = (p : ℝ) ^ s * Real.sqrt ((p : ℝ) ^ (r - 2 * s)) := by
      have hsplit : (p : ℝ) ^ r = ((p : ℝ) ^ s) ^ 2 * (p : ℝ) ^ (r - 2 * s) := by
        rw [← pow_mul, mul_comm s 2, ← pow_add, show 2 * s + (r - 2 * s) = r by omega]
      rw [hsplit, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hterm1 : (p : ℝ) ^ s * Real.sqrt ((p : ℝ) ^ r) / (p : ℝ) ^ r ≤
        (Real.sqrt (p : ℝ))⁻¹ := by
      have hge : Real.sqrt (p : ℝ) ≤ Real.sqrt ((p : ℝ) ^ (r - 2 * s)) := by
        refine Real.sqrt_le_sqrt ?_
        calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℝ) ^ (r - 2 * s) := pow_le_pow_right₀ hp_ge1 (by omega)
      have hden_eq : (p : ℝ) ^ r = ((p : ℝ) ^ s) ^ 2 * (p : ℝ) ^ (r - 2 * s) := by
        rw [← pow_mul, mul_comm s 2, ← pow_add, show 2 * s + (r - 2 * s) = r by omega]
      have hsq_eq : Real.sqrt ((p : ℝ) ^ (r - 2 * s)) * Real.sqrt ((p : ℝ) ^ (r - 2 * s)) =
          (p : ℝ) ^ (r - 2 * s) := Real.mul_self_sqrt (by positivity)
      have hsqrt_pos : 0 < Real.sqrt ((p : ℝ) ^ (r - 2 * s)) :=
        Real.sqrt_pos.mpr (by positivity)
      rw [hsqrt_pr]
      conv_lhs => rhs; rw [hden_eq, ← hsq_eq]
      calc (p : ℝ) ^ s * ((p : ℝ) ^ s * Real.sqrt ((p : ℝ) ^ (r - 2 * s))) /
            (((p : ℝ) ^ s) ^ 2 *
              (Real.sqrt ((p : ℝ) ^ (r - 2 * s)) * Real.sqrt ((p : ℝ) ^ (r - 2 * s))))
          = (Real.sqrt ((p : ℝ) ^ (r - 2 * s)))⁻¹ := by
            field_simp [hp_pos.ne', hsqrt_pos.ne']
        _ ≤ (Real.sqrt (p : ℝ))⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hp_pos) hge
    have hterm2 : (p : ℝ) ^ s / (p : ℝ) ^ r ≤ (p : ℝ)⁻¹ := by
      have hsplit : (p : ℝ) ^ r = (p : ℝ) ^ s * (p : ℝ) ^ (r - s) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hge : (p : ℝ) ≤ (p : ℝ) ^ (r - s) := by
        calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℝ) ^ (r - s) := pow_le_pow_right₀ hp_ge1 (by omega)
      rw [hsplit, div_mul_eq_div_div, div_self (pow_ne_zero s hp_pos.ne'), one_div]
      exact inv_anti₀ hp_pos hge
    calc ((((d : ℝ) + 1) * s - 2) * Real.sqrt (p ^ r) + (s + 1)) * (p : ℝ) ^ s / (p : ℝ) ^ r
        = C₁ * ((p : ℝ) ^ s * Real.sqrt ((p : ℝ) ^ r) / (p : ℝ) ^ r) +
            C₂ * ((p : ℝ) ^ s / (p : ℝ) ^ r) := by
          dsimp only [C₁, C₂]; ring
      _ ≤ C₁ * (Real.sqrt (p : ℝ))⁻¹ + C₂ * (p : ℝ)⁻¹ := by
          gcongr

end AsymptoticNormality

end Papers.arxiv_2106_12218
