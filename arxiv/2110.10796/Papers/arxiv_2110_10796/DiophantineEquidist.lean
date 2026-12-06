module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Dyadic Kronecker–Weyl Equidistribution and Signed Square-Root Diophantine Bound

This module provides two auxiliary results used in Sections 4 and 5 of `arXiv:2110.10796v1`:

1. **Dyadic Kronecker–Weyl equidistribution** (`Lemma 5`, ``): for continuous
   1-periodic functions evaluated along `ℚ`-linearly independent frequencies, the dyadic average
   over `[X, 2X]` converges to the product of unit-interval averages.
2. **Signed square-root Diophantine lower bound** (``): Wenguang Zhai's polynomial
   conjugate bound for nonzero linear combinations `∑ i, e i * √(m i)` with `e i ∈ {-1, 1}` and
   `1 ≤ m i ≤ Y`.

## Main declarations

- `Papers.arxiv_2110_10796.tendsto_dyadicAvg_prod_periodic`: dyadic Kronecker–Weyl
  equidistribution for products of 1-periodic continuous functions.
- `Papers.arxiv_2110_10796.exists_abs_signedSum_sqrt_ge`: Diophantine lower bound for nonzero
  signed sums of square roots.

## Source correspondence

- `main.tex` (`arXiv:2110.10796v1`):
  - Dyadic Kronecker–Weyl equidistribution (Section 4, Lemma 5, ``):
    `tendsto_dyadicAvg_prod_periodic`.
  - Signed square-root Diophantine lower bound (Section 5, ``):
    `exists_abs_signedSum_sqrt_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_10796

/-! ### 1. Dyadic Kronecker–Weyl Equidistribution Lemma -/

/-- **Dyadic Kronecker–Weyl equidistribution lemma**: for continuous 1-periodic functions
`b : Fin k → ℝ → ℂ` and `ℚ`-linearly independent frequencies `γ : Fin k → ℝ`,
$$\lim_{X \to \infty} \frac{1}{X} \int_X^{2X} \prod_{i=0}^{k-1} b_i(\gamma_i x)\,dx
  = \prod_{i=0}^{k-1} \int_0^1 b_i(t)\,dt.$$ -/
theorem tendsto_dyadicAvg_prod_periodic {k : ℕ} {b : Fin k → ℝ → ℂ} {γ : Fin k → ℝ}
    (hb_cont : ∀ i, Continuous (b i)) (hb_per : ∀ i, Function.Periodic (b i) 1)
    (hγ_ind : LinearIndependent ℚ γ) :
    Filter.Tendsto
      (fun X : ℝ ↦ ((X : ℂ)⁻¹) * ∫ x in X..(2 * X), ∏ i : Fin k, b i (γ i * x))
      Filter.atTop
      (nhds (∏ i : Fin k, ∫ t in (0 : ℝ)..1, b i t)) := by
  let g : Fin k → C(UnitAddCircle, ℂ) := fun i ↦
    ⟨(hb_per i).lift, continuous_coinduced_dom.mpr (hb_cont i)⟩
  have hg_coe (i : Fin k) (t : ℝ) : g i (t : UnitAddCircle) = b i t :=
    (hb_per i).lift_coe t
  let F : C(UnitAddTorus (Fin k), ℂ) := ⟨fun y ↦ ∏ i : Fin k, g i (y i), by fun_prop⟩
  have hF_flow (t : ℝ) :
      F (fun i ↦ ((0 + γ i * t : ℝ) : UnitAddCircle)) = ∏ i : Fin k, b i (γ i * t) := by
    simp only [F, ContinuousMap.coe_mk, zero_add]
    exact Finset.prod_congr rfl fun i _ ↦ hg_coe i (γ i * t)
  have hF_int : ∫ y : UnitAddTorus (Fin k), F y = ∏ i : Fin k, ∫ t in (0 : ℝ)..1, b i t := by
    change ∫ y : Fin k → UnitAddCircle, (∏ i : Fin k, g i (y i)) =
      ∏ i : Fin k, ∫ t in (0 : ℝ)..1, b i t
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod fun i u ↦ g i u]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← UnitAddCircle.intervalIntegral_preimage 0 (g i), zero_add]
    exact intervalIntegral.integral_congr fun t _ ↦ hg_coe i t
  have hγ_nr : ∀ z : Fin k → ℤ, ∑ i, (z i : ℝ) * γ i = 0 → z = 0 := fun z hz ↦ by
    have hq : ∑ i : Fin k, (z i : ℚ) • γ i = 0 := by
      simpa only [Rat.smul_def, Rat.cast_intCast] using hz
    ext i
    exact Int.cast_injective (α := ℚ)
      (Fintype.linearIndependent_iff.mp hγ_ind (fun j ↦ (z j : ℚ)) hq i)
  have hweyl := TauCeti.UnitAddTorus.tendsto_inv_smul_intervalIntegral hγ_nr 0 F
  simp only [Pi.zero_apply, hF_flow, hF_int] at hweyl
  have hweyl2 : Filter.Tendsto
      (fun X : ℝ ↦ (2 * X)⁻¹ • ∫ t in (0 : ℝ)..(2 * X), ∏ i : Fin k, b i (γ i * t))
      Filter.atTop (nhds (∏ i : Fin k, ∫ t in (0 : ℝ)..1, b i t)) :=
    hweyl.comp (Filter.tendsto_id.const_mul_atTop (by norm_num))
  have hlim := ((tendsto_const_nhds (x := (2 : ℂ))).mul hweyl2).sub hweyl
  have hlim_simp : (2 : ℂ) * (∏ i : Fin k, ∫ t in (0 : ℝ)..1, b i t) -
      ∏ i : Fin k, ∫ t in (0 : ℝ)..1, b i t = ∏ i : Fin k, ∫ t in (0 : ℝ)..1, b i t := by ring
  rw [hlim_simp] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
  have hcont_prod : Continuous (fun t : ℝ ↦ ∏ i : Fin k, b i (γ i * t)) := by fun_prop
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont_prod.intervalIntegrable (μ := MeasureTheory.volume) 0 X)
    (hcont_prod.intervalIntegrable (μ := MeasureTheory.volume) X (2 * X))
  have hX0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← hadj]
  field_simp [hX0]
  ring

/-! ### 2. Signed Square-Root Diophantine Lower Bound -/

private noncomputable def mvFlipHom {n : ℕ} (r : Fin n) :
    MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i ↦ if i = r then -MvPolynomial.X i else MvPolynomial.X i)

private lemma mvFlipHom_coeff {n : ℕ} (r : Fin n) (f : MvPolynomial (Fin n) ℤ)
    (σ : Fin n →₀ ℕ) :
    (mvFlipHom r f).coeff σ = (-1 : ℤ) ^ (σ r) * f.coeff σ := by
  classical
  induction f using MvPolynomial.induction_on generalizing σ with
  | C a =>
    simp only [mvFlipHom, MvPolynomial.eval₂Hom_C, MvPolynomial.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq, mul_add]
  | mul_X p i ihp =>
    rw [map_mul, mvFlipHom, MvPolynomial.eval₂Hom_X']
    change ((mvFlipHom r p) * (if i = r then -MvPolynomial.X i else MvPolynomial.X i)).coeff σ = _
    by_cases hir : i = r
    · subst hir
      simp only [↓reduceIte, mul_neg, MvPolynomial.coeff_neg, MvPolynomial.coeff_mul_X']
      split_ifs with hmem
      · have hpos : 1 ≤ σ i := Finsupp.mem_support_iff.mp hmem |>.bot_lt
        rw [ihp (σ - Finsupp.single i 1), Finsupp.tsub_apply, Finsupp.single_eq_same]
        have hpow : (-1 : ℤ) ^ (σ i) = -((-1 : ℤ) ^ (σ i - 1)) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
          ring
        rw [hpow]; ring
      · simp
    · simp only [hir, ↓reduceIte, MvPolynomial.coeff_mul_X']
      split_ifs with hmem
      · rw [ihp (σ - Finsupp.single i 1), Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne (Ne.symm hir), Nat.sub_zero]
      · simp

private lemma even_coeff_of_forall_mvFlipHom {n : ℕ} {f : MvPolynomial (Fin n) ℤ}
    (hinv : ∀ r : Fin n, mvFlipHom r f = f) {σ : Fin n →₀ ℕ} (hσ : f.coeff σ ≠ 0)
    (r : Fin n) : Even (σ r) := by
  by_contra hodd
  have hodd' : Odd (σ r) := Nat.not_even_iff_odd.mp hodd
  have heq : (mvFlipHom r f).coeff σ = f.coeff σ := congrArg (·.coeff σ) (hinv r)
  rw [mvFlipHom_coeff, hodd'.neg_one_pow] at heq
  omega

private lemma exists_int_eval_real_of_even {n : ℕ} (m : Fin n → ℕ)
    {f : MvPolynomial (Fin n) ℤ} (heven : ∀ σ ∈ f.support, ∀ r : Fin n, Even (σ r)) :
    ∃ z : ℤ,
      MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun r ↦ Real.sqrt (m r : ℝ)) f = (z : ℝ) := by
  refine ⟨∑ σ ∈ f.support, f.coeff σ * ∏ r : Fin n, (m r : ℤ) ^ (σ r / 2), ?_⟩
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  push_cast
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  obtain ⟨k, hk⟩ := heven σ hσ r
  have hdiv : σ r / 2 = k := by omega
  rw [hdiv, hk, ← two_mul, pow_mul]
  congr 1
  rw [Real.sq_sqrt (Nat.cast_nonneg (m r))]

private lemma mv_signed_sum_sq_poly_int_coeffs (k : ℕ) (m : Fin (k + 1) → ℕ) (e0 : ℤ) :
    let r : (Fin k → Bool) → ℝ := fun ε ↦
      ((e0 : ℝ) * Real.sqrt (m 0 : ℝ) +
        ∑ i : Fin k, (if ε i then (1 : ℝ) else -1) * Real.sqrt (m i.succ : ℝ)) ^ 2
    let P : Polynomial ℝ := ∏ ε : (Fin k → Bool), (Polynomial.X - Polynomial.C (r ε))
    ∀ d : ℕ, ∃ z : ℤ, P.coeff d = (z : ℝ) := by
  classical
  intro r P d
  let R := MvPolynomial (Fin (k + 1)) ℤ
  let sgn : Bool → ℤ := fun b ↦ if b then 1 else -1
  let L : (Fin k → Bool) → R := fun ε ↦
    MvPolynomial.C e0 * MvPolynomial.X 0 +
      ∑ i : Fin k, MvPolynomial.C (sgn (ε i)) * MvPolynomial.X i.succ
  let Q : Polynomial R :=
    ∏ ε : (Fin k → Bool), (Polynomial.X - Polynomial.C ((L ε) ^ 2))
  have hQ_inv : ∀ j : Fin (k + 1), Q.map (mvFlipHom j) = Q := fun j ↦ by
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i₀, rfl⟩
    · let inv : (Fin k → Bool) → (Fin k → Bool) := fun ε i ↦ !(ε i)
      have hL0 : ∀ ε : Fin k → Bool, mvFlipHom 0 (L ε) = -L (inv ε) := fun ε ↦ by
        simp only [L, map_add, map_mul, map_sum, mvFlipHom, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_X', ↓reduceIte, Fin.succ_ne_zero]
        rw [neg_add, ← Finset.sum_neg_distrib]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          cases hε : ε i <;> simp [inv, sgn, hε]
      have hinv_bij : Function.Bijective inv :=
        Function.Involutive.bijective fun ε ↦ by ext i; simp [inv]
      refine Finset.prod_bij (fun ε _ ↦ inv ε) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ hinv_bij.injective h)
        (fun ε _ ↦ ⟨inv ε, Finset.mem_univ _, by ext i; simp [inv]⟩)
        (fun ε _ ↦ by rw [map_pow, hL0 ε, neg_sq])
    · let upd : (Fin k → Bool) → (Fin k → Bool) := fun ε ↦ Function.update ε i₀ (!(ε i₀))
      have hLi : ∀ ε : Fin k → Bool, mvFlipHom i₀.succ (L ε) = L (upd ε) := fun ε ↦ by
        simp only [L, map_add, map_mul, map_sum, mvFlipHom, MvPolynomial.eval₂Hom_C,
          MvPolynomial.eval₂Hom_X', (Fin.succ_ne_zero i₀).symm, Fin.succ_inj]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = i₀
        · subst hi
          cases hε : ε i <;> simp [upd, sgn, hε]
        · simp [upd, hi]
      have hupd_inv : Function.Involutive upd := fun ε ↦ by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [upd]
        · simp [upd, hi]
      refine Finset.prod_bij (fun ε _ ↦ upd ε) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ hupd_inv.bijective.injective h)
        (fun ε _ ↦ ⟨upd ε, Finset.mem_univ _, hupd_inv ε⟩)
        (fun ε _ ↦ by rw [map_pow, hLi ε])
  have hQ_coeff_inv : ∀ j : Fin (k + 1), mvFlipHom j (Q.coeff d) = Q.coeff d := fun j ↦ by
    rw [← Polynomial.coeff_map, hQ_inv j]
  let φ : R →+* ℝ := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun j ↦ Real.sqrt (m j : ℝ))
  have hP_eq : P = Q.map φ := by
    dsimp [P, Q]
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun ε _ ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    rw [map_pow]
    dsimp only [L, φ, r]
    rw [map_add, map_mul, map_sum, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
    cases ε i <;> simp [sgn]
  have heven : ∀ σ ∈ (Q.coeff d).support, ∀ j : Fin (k + 1), Even (σ j) := fun σ hσ j ↦
    even_coeff_of_forall_mvFlipHom hQ_coeff_inv (MvPolynomial.mem_support_iff.mp hσ) j
  rw [hP_eq, Polynomial.coeff_map]
  exact exists_int_eval_real_of_even m heven

/-- **Wenguang Zhai's signed square-root Diophantine lower bound**: for every `j ≥ 1`, there exists
`c > 0` (depending only on `j`) such that for all `Y ≥ 1`, all integers `1 ≤ m i ≤ Y`, and all
sign vectors `e i ∈ {-1, 1}` with `∑ i, e i * √(m i) ≠ 0`,
$$c Y^{1/2 - 2^{j-2}} \le \left|\sum_{i=0}^{j-1} e_i \sqrt{m_i}\right|.$$ -/
theorem exists_abs_signedSum_sqrt_ge (j : ℕ) (hj : 1 ≤ j) :
    ∃ c > 0, ∀ Y : ℝ, 1 ≤ Y → ∀ m : Fin j → ℕ, (∀ i, 1 ≤ m i ∧ (m i : ℝ) ≤ Y) →
      ∀ e : Fin j → ℤ, (∀ i, e i = 1 ∨ e i = -1) →
        ∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ) ≠ 0 →
          c * Y ^ ((1 / 2 : ℝ) - (2 : ℝ) ^ ((j : ℝ) - 2)) ≤
            |∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ)| := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · refine ⟨1, one_pos, fun Y hY m hm e he _ ↦ ?_⟩
    have hexp : (1 / 2 : ℝ) - (2 : ℝ) ^ ((1 : ℝ) - 2) = 0 := by norm_num
    rw [Fin.sum_univ_one]
    simp only [Nat.cast_one, hexp, Real.rpow_zero, mul_one, abs_mul]
    have he0 : |(e 0 : ℝ)| = 1 := by
      rcases he 0 with h | h <;> simp [h]
    have hm0 : (1 : ℝ) ≤ Real.sqrt (m 0 : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (hm 0).1)
    rw [he0, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hm0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    let c : ℝ := ((k + 1 : ℝ) ^ (2 ^ k - 1))⁻¹
    have hc_pos : 0 < c := by positivity
    refine ⟨c, hc_pos, fun Y hY m hm e he hne ↦ ?_⟩
    set α₀ : ℝ := ∑ i : Fin (k + 1), (e i : ℝ) * Real.sqrt (m i : ℝ)
    have hα₀_sq_pos : 0 < α₀ ^ 2 := sq_pos_of_ne_zero hne
    let r : (Fin k → Bool) → ℝ := fun ε ↦
      ((e 0 : ℝ) * Real.sqrt (m 0 : ℝ) +
        ∑ i : Fin k, (if ε i then (1 : ℝ) else -1) * Real.sqrt (m i.succ : ℝ)) ^ 2
    let P : Polynomial ℝ := ∏ ε : (Fin k → Bool), (Polynomial.X - Polynomial.C (r ε))
    let Z : Finset (Fin k → Bool) := Finset.univ.filter (fun ε ↦ r ε = 0)
    let NZ : Finset (Fin k → Bool) := Finset.univ.filter (fun ε ↦ r ε ≠ 0)
    have hP_split :
        P = Polynomial.X ^ Z.card * ∏ ε ∈ NZ, (Polynomial.X - Polynomial.C (r ε)) := by
      dsimp [P, Z, NZ]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ε ↦ r ε = 0)]
      congr 1
      calc ∏ ε ∈ Finset.univ.filter (fun ε ↦ r ε = 0), (Polynomial.X - Polynomial.C (r ε))
          = ∏ ε ∈ Finset.univ.filter (fun ε ↦ r ε = 0), Polynomial.X :=
            Finset.prod_congr rfl fun ε hε ↦ by
              rw [(Finset.mem_filter.mp hε).2, map_zero, sub_zero]
        _ = Polynomial.X ^ (Finset.univ.filter (fun ε ↦ r ε = 0)).card := by
            rw [Finset.prod_const]
    let M : Polynomial ℝ := ∏ ε ∈ NZ, (Polynomial.X - Polynomial.C (r ε))
    have hcoeff_s : P.coeff Z.card = (-1 : ℝ) ^ NZ.card * ∏ ε ∈ NZ, r ε := by
      rw [hP_split]
      calc (Polynomial.X ^ Z.card * M).coeff Z.card
          = (Polynomial.X ^ Z.card * M).coeff (0 + Z.card) := by rw [zero_add]
        _ = M.coeff 0 := Polynomial.coeff_X_pow_mul M Z.card 0
        _ = M.eval 0 := Polynomial.coeff_zero_eq_eval_zero M
        _ = (-1 : ℝ) ^ NZ.card * ∏ ε ∈ NZ, r ε := by
            dsimp [M]
            rw [Polynomial.eval_prod]
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
            rw [show (∏ x ∈ NZ, -r x) = ∏ x ∈ NZ, (-1 : ℝ) * r x from
              Finset.prod_congr rfl fun x _ ↦ neg_eq_neg_one_mul (r x),
              Finset.prod_mul_distrib, Finset.prod_const]
    have hr_nn : ∀ ε, 0 ≤ r ε := fun ε ↦ sq_nonneg _
    have hr_NZ_pos : ∀ ε ∈ NZ, 0 < r ε := fun ε hε ↦
      lt_of_le_of_ne (hr_nn ε) (Ne.symm (Finset.mem_filter.mp hε).2)
    have hprod_pos : 0 < ∏ ε ∈ NZ, r ε := Finset.prod_pos hr_NZ_pos
    have hcoeff_abs : |P.coeff Z.card| = ∏ ε ∈ NZ, r ε := by
      rw [hcoeff_s, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos hprod_pos]
    obtain ⟨z, hz⟩ := mv_signed_sum_sq_poly_int_coeffs k m (e 0) Z.card
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, Int.cast_zero] at hz
      rw [hz, abs_zero] at hcoeff_abs
      linarith [hprod_pos]
    have hone_le_prod : (1 : ℝ) ≤ ∏ ε ∈ NZ, r ε := by
      rw [← hcoeff_abs, hz, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hz_ne
    let ε₀ : Fin k → Bool := fun i ↦ decide (e i.succ = 1)
    have hr_ε₀ : r ε₀ = α₀ ^ 2 := by
      dsimp [r, α₀, ε₀]
      rw [Fin.sum_univ_succ]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases he i.succ with h | h <;> simp [h]
    have hε₀_NZ : ε₀ ∈ NZ := by
      rw [Finset.mem_filter, hr_ε₀]
      exact ⟨Finset.mem_univ _, hα₀_sq_pos.ne'⟩
    have hr_le : ∀ ε : Fin k → Bool, r ε ≤ (k + 1 : ℝ) ^ 2 * Y := fun ε ↦ by
      have hY_nn : 0 ≤ Y := by linarith
      have hsum_abs : |(e 0 : ℝ) * Real.sqrt (m 0 : ℝ) +
          ∑ i : Fin k, (if ε i then (1 : ℝ) else -1) * Real.sqrt (m i.succ : ℝ)| ≤
          (k + 1 : ℝ) * Real.sqrt Y := by
        have hterm0 : |(e 0 : ℝ) * Real.sqrt (m 0 : ℝ)| ≤ Real.sqrt Y := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have he0_abs : |(e 0 : ℝ)| = 1 := by rcases he 0 with h | h <;> simp [h]
          rw [he0_abs, one_mul]
          exact Real.sqrt_le_sqrt (hm 0).2
        have htermi : ∀ i : Fin k,
            |(if ε i then (1 : ℝ) else -1 : ℝ) * Real.sqrt (m i.succ : ℝ)| ≤ Real.sqrt Y :=
          fun i ↦ by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            have hbi : |(if ε i then (1 : ℝ) else -1 : ℝ)| = 1 := by cases ε i <;> simp
            rw [hbi, one_mul]
            exact Real.sqrt_le_sqrt (hm i.succ).2
        calc |(e 0 : ℝ) * Real.sqrt (m 0 : ℝ) +
              ∑ i : Fin k, (if ε i then (1 : ℝ) else -1) * Real.sqrt (m i.succ : ℝ)|
            ≤ |(e 0 : ℝ) * Real.sqrt (m 0 : ℝ)| +
                ∑ i : Fin k, |(if ε i then (1 : ℝ) else -1 : ℝ) * Real.sqrt (m i.succ : ℝ)| :=
              (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
          _ ≤ Real.sqrt Y + ∑ _i : Fin k, Real.sqrt Y :=
              add_le_add hterm0 (Finset.sum_le_sum fun i _ ↦ htermi i)
          _ = (k + 1 : ℝ) * Real.sqrt Y := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      calc r ε = |(e 0 : ℝ) * Real.sqrt (m 0 : ℝ) +
              ∑ i : Fin k, (if ε i then (1 : ℝ) else -1) * Real.sqrt (m i.succ : ℝ)| ^ 2 := by
            dsimp [r]; rw [sq_abs]
        _ ≤ ((k + 1 : ℝ) * Real.sqrt Y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
        _ = (k + 1 : ℝ) ^ 2 * Y := by rw [mul_pow, Real.sq_sqrt hY_nn]
    have hk1_R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hB_ge1 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 * Y := by nlinarith
    have hNZ_card : (NZ.erase ε₀).card ≤ 2 ^ k - 1 := by
      have hle_univ : NZ.card ≤ (Finset.univ : Finset (Fin k → Bool)).card :=
        Finset.card_le_univ NZ
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle_univ
      rw [Finset.card_erase_of_mem hε₀_NZ]
      omega
    have hprod_split : ∏ ε ∈ NZ, r ε = α₀ ^ 2 * ∏ ε ∈ NZ.erase ε₀, r ε := by
      rw [← Finset.mul_prod_erase NZ r hε₀_NZ, hr_ε₀]
    have hrest_le : ∏ ε ∈ NZ.erase ε₀, r ε ≤ ((k + 1 : ℝ) ^ 2 * Y) ^ (2 ^ k - 1) := by
      calc ∏ ε ∈ NZ.erase ε₀, r ε
          ≤ ∏ _ε ∈ NZ.erase ε₀, ((k + 1 : ℝ) ^ 2 * Y) :=
            Finset.prod_le_prod₀ (fun ε _ ↦ hr_nn ε) (fun ε _ ↦ hr_le ε)
        _ = ((k + 1 : ℝ) ^ 2 * Y) ^ (NZ.erase ε₀).card := Finset.prod_const _
        _ ≤ ((k + 1 : ℝ) ^ 2 * Y) ^ (2 ^ k - 1) := pow_le_pow_right₀ hB_ge1 hNZ_card
    have hsq_bound : 1 ≤ α₀ ^ 2 * ((k + 1 : ℝ) ^ 2 * Y) ^ (2 ^ k - 1) := by
      calc (1 : ℝ) ≤ ∏ ε ∈ NZ, r ε := hone_le_prod
        _ = α₀ ^ 2 * ∏ ε ∈ NZ.erase ε₀, r ε := hprod_split
        _ ≤ α₀ ^ 2 * ((k + 1 : ℝ) ^ 2 * Y) ^ (2 ^ k - 1) :=
          mul_le_mul_of_nonneg_left hrest_le (sq_nonneg α₀)
    have hY_pos : 0 < Y := by linarith
    have hpow_eq : (Y ^ ((1 / 2 : ℝ) - (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 2))) ^ 2 =
        (Y ^ (2 ^ k - 1))⁻¹ := by
      have hexp : (((k + 1 : ℕ) : ℝ) - 2) = ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hk1, Nat.cast_one]; ring
      have h2pow : (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) * 2 = ((2 ^ k : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, ← pow_succ, Nat.sub_add_cancel hk1, Nat.cast_pow, Nat.cast_ofNat]
      have hneg : ((1 / 2 : ℝ) - (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 2)) * 2 =
          -(((2 ^ k - 1 : ℕ) : ℝ)) := by
        rw [hexp, sub_mul, h2pow]
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        rw [Nat.cast_sub h2k, Nat.cast_one]
        ring
      calc (Y ^ ((1 / 2 : ℝ) - (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 2))) ^ 2
          = (Y ^ ((1 / 2 : ℝ) - (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 2))) ^ (2 : ℝ) := by
            rw [Real.rpow_two]
        _ = Y ^ (((1 / 2 : ℝ) - (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 2)) * 2) := by
            rw [← Real.rpow_mul hY_pos.le]
        _ = Y ^ (-(((2 ^ k - 1 : ℕ) : ℝ))) := by rw [hneg]
        _ = (Y ^ ((2 ^ k - 1 : ℕ) : ℝ))⁻¹ := Real.rpow_neg hY_pos.le _
        _ = (Y ^ (2 ^ k - 1))⁻¹ := by rw [Real.rpow_natCast]
    have hsq_le : (c * Y ^ ((1 / 2 : ℝ) - (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 2))) ^ 2 ≤ |α₀| ^ 2 := by
      rw [mul_pow, hpow_eq, sq_abs]
      have hden_pos : 0 < ((k + 1 : ℝ) ^ 2 * Y) ^ (2 ^ k - 1) := by positivity
      have hinv : (((k + 1 : ℝ) ^ 2 * Y) ^ (2 ^ k - 1))⁻¹ ≤ α₀ ^ 2 := by
        rw [inv_le_iff_one_le_mul₀' hden_pos]
        linarith
      refine le_trans (le_of_eq ?_) hinv
      dsimp [c]
      rw [inv_pow, mul_pow, ← pow_mul, mul_comm (2 ^ k - 1) 2, pow_mul, ← mul_inv,
        ← mul_pow]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (abs_nonneg α₀) hsq_le

end Papers.arxiv_2110_10796
