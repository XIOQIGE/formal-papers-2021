module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.SupercriticalBounds
public import Papers.arxiv_2107_14536.VinogradovCompleteSum
public import Papers.arxiv_2107_14536.VinogradovSingular

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Major-Box Euler–Maclaurin Approximation and $L^{2t}$ Major-Box Estimate

Major-arc approximation of the degree-$k$ Weyl exponential sum on primitive major boxes of radius
$R = N^{1/8}$ and the resulting supercritical $L^{2t}$ major-box integral bound for
Constantinos Poulias, *Diophantine Inequalities of Fractional Degree*, *Mathematika* (2021),
`arXiv:2107.14536v1`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.14536».norm_weylExponentialSum_sub_majorTerm_le`: Euler--Maclaurin
  major-arc approximation of `weylExponentialSum` by `(completePolySum / q) * N * polyOscIntegral`.
- `Papers.«arxiv-2107.14536».integral_majorUnion_norm_weylExponentialSum_pow_le`: $L^{2t}$
  integral bound over `majorBoxUnion k N (N ^ (1 / 8))` for $2t > k(k + 1)$.

## Source correspondence

- Major-arc analysis supporting `\label{thm2.3.1}` in
  `main.tex` (`arXiv:2107.14536v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set
open scoped BigOperators

/-! ### Part 1: Periodicity and Euler–Maclaurin major-arc approximation -/

private lemma weylExponentialSum_eq_sum_stdExp (k N : ℕ) (α : Fin k → ℝ) :
    MeasureTheory.weylExponentialSum k N α =
      ∑ n : Fin N, CircleMethod.stdExp
        (∑ j : Fin k, α j * (((n : ℕ) : ℝ) + 1) ^ ((j : ℕ) + 1)) := by
  rw [MeasureTheory.weylExponentialSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [CircleMethod.stdExp_def]
  congr 1
  push_cast
  rw [Finset.mul_sum]

private lemma weylExponentialSum_add_intCast (k N : ℕ) (α : Fin k → ℝ) (m : Fin k → ℤ) :
    MeasureTheory.weylExponentialSum k N (fun j ↦ α j + (m j : ℝ)) =
      MeasureTheory.weylExponentialSum k N α := by
  rw [weylExponentialSum_eq_sum_stdExp, weylExponentialSum_eq_sum_stdExp]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  let z : ℤ := ∑ j : Fin k, m j * (((n : ℕ) : ℤ) + 1) ^ ((j : ℕ) + 1)
  have heq : (∑ j : Fin k, (α j + (m j : ℝ)) * (((n : ℕ) : ℝ) + 1) ^ ((j : ℕ) + 1)) =
      (∑ j : Fin k, α j * (((n : ℕ) : ℝ) + 1) ^ ((j : ℕ) + 1)) + (z : ℝ) := by
    dsimp [z]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, CircleMethod.stdExp_add_intCast]

private def mulFinEquiv {M q : ℕ} (hq : 1 ≤ q) : Fin M × Fin q ≃ Fin (q * M) where
  toFun p := ⟨q * p.1.val + p.2.val, by
    have h1 : p.1.val < M := p.1.isLt
    have h2 : p.2.val < q := p.2.isLt
    nlinarith⟩
  invFun x := (⟨x.val / q, Nat.div_lt_of_lt_mul x.isLt⟩, ⟨x.val % q, Nat.mod_lt _ hq⟩)
  left_inv p := by
    rcases p with ⟨u, r⟩
    ext
    · simp [Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt]
    · simp [Nat.mod_eq_of_lt r.isLt]
  right_inv x := Fin.ext (Nat.div_add_mod x.val q)

/-- **Euler--Maclaurin major-arc approximation**: near `(a / q) : Fin k → ℝ` with error `β`
bounded by `|β j| ≤ R * N ^ (-(j + 1))`, `weylExponentialSum k N (a / q + β)` is approximated
by `(completePolySum k q a / q) * N * polyOscIntegral k (fun j ↦ N ^ (j + 1) * β j)` up to
error `(2 + π * k * (k + 1)) * R ^ 2` when `1 ≤ q ≤ R` and `1 ≤ R`. -/
theorem norm_weylExponentialSum_sub_majorTerm_le {k N q : ℕ} (hN : 1 ≤ N)
    (hq : 1 ≤ q) (a : Fin k → ℤ) (β : Fin k → ℝ) {R : ℝ} (hR : 1 ≤ R) (hqR : (q : ℝ) ≤ R)
    (hβ : ∀ j : Fin k, |β j| ≤ R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ))) :
    ‖MeasureTheory.weylExponentialSum k N (fun j ↦ (a j : ℝ) / (q : ℝ) + β j) -
      (completePolySum k q a / (q : ℂ)) * (N : ℂ) *
        polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * β j)‖ ≤
      (2 + Real.pi * ((k * (k + 1) : ℕ) : ℝ)) * R ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let M : ℕ := N / q
  let rem : ℕ := N % q
  have hdiv : q * M + rem = N := Nat.div_add_mod N q
  have hrem_lt : rem < q := Nat.mod_lt N hq
  have hqM_le : q * M ≤ N := by omega
  let g : ℝ → ℂ := fun t ↦
    CircleMethod.stdExp (∑ j : Fin k, β j * t ^ ((j : ℕ) + 1))
  have hg_cont : Continuous g := CircleMethod.continuous_stdExp.comp (by fun_prop)
  let e_r : Fin q → ℂ := fun r ↦
    CircleMethod.stdExp
      ((∑ j : Fin k, (a j : ℝ) * ((r.val : ℕ) : ℝ) ^ ((j : ℕ) + 1)) / (q : ℝ))
  have hsum_er : ∑ r : Fin q, e_r (r + 1) = completePolySum k q a := by
    rw [Fintype.sum_equiv (Equiv.addRight (1 : Fin q)) (fun r ↦ e_r (r + 1)) e_r (fun _ ↦ rfl),
      completePolySum_def]
  have hsum_split :
      MeasureTheory.weylExponentialSum k N (fun j ↦ (a j : ℝ) / (q : ℝ) + β j) =
        (∑ r : Fin q, e_r (r + 1) *
          ∑ u : Fin M, g (((q * u.val + r.val : ℕ) : ℝ) + 1)) +
        ∑ i : Fin rem, CircleMethod.stdExp
          (∑ j : Fin k, ((a j : ℝ) / (q : ℝ) + β j) *
            (((q * M + i.val : ℕ) : ℝ) + 1) ^ ((j : ℕ) + 1)) := by
    rw [weylExponentialSum_eq_sum_stdExp,
      Fintype.sum_equiv (finCongr hdiv.symm)
        (fun n : Fin N ↦ CircleMethod.stdExp (∑ j : Fin k, ((a j : ℝ) / (q : ℝ) + β j) *
          ((n.val : ℝ) + 1) ^ ((j : ℕ) + 1)))
        (fun x : Fin (q * M + rem) ↦ CircleMethod.stdExp (∑ j : Fin k,
          ((a j : ℝ) / (q : ℝ) + β j) * ((x.val : ℝ) + 1) ^ ((j : ℕ) + 1))) (fun _ ↦ rfl),
      Fin.sum_univ_add]
    congr 1
    · rw [← Equiv.sum_comp (mulFinEquiv hq), Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have harg : (∑ j : Fin k, ((a j : ℝ) / (q : ℝ) + β j) *
            (((Fin.castAdd rem (mulFinEquiv hq (u, r))).val : ℝ) + 1) ^ ((j : ℕ) + 1)) =
          (∑ j : Fin k, ((a j : ℝ) / (q : ℝ)) *
            (((q * u.val + r.val + 1 : ℕ) : ℝ)) ^ ((j : ℕ) + 1)) +
          (∑ j : Fin k, β j * (((q * u.val + r.val : ℕ) : ℝ) + 1) ^ ((j : ℕ) + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hval : ((Fin.castAdd rem (mulFinEquiv hq (u, r))).val : ℝ) + 1 =
            ((q * u.val + r.val + 1 : ℕ) : ℝ) := by
          change ((q * u.val + r.val : ℕ) : ℝ) + 1 = _
          push_cast; ring
        have hval2 : ((q * u.val + r.val + 1 : ℕ) : ℝ) = ((q * u.val + r.val : ℕ) : ℝ) + 1 := by
          push_cast; ring
        rw [hval, add_mul, hval2]
      rw [harg, CircleMethod.stdExp_add]
      congr 1
      have hdvd_base : (q : ℤ) ∣
          ((q * u.val + r.val + 1 : ℕ) : ℤ) - (((r + 1 : Fin q).val : ℕ) : ℤ) := by
        rcases eq_or_lt_of_le hq with rfl | hq2
        · simp
        · obtain ⟨q₂, rfl⟩ : ∃ q₂, q = q₂ + 2 := ⟨q - 2, by omega⟩
          have hmod :
              ((q₂ + 2) * u.val + r.val + 1) ≡ (r + 1 : Fin (q₂ + 2)).val [MOD (q₂ + 2)] := by
            rw [Nat.ModEq, Fin.val_add, Fin.val_one, Nat.mod_mod, Nat.add_assoc]
            simp
          exact (Int.natCast_modEq_iff.mpr hmod).symm.dvd
      have hdvd_sum : (q : ℤ) ∣
          (∑ j : Fin k, a j * ((q * u.val + r.val + 1 : ℕ) : ℤ) ^ ((j : ℕ) + 1)) -
          (∑ j : Fin k, a j * (((r + 1 : Fin q).val : ℕ) : ℤ) ^ ((j : ℕ) + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j _ ↦ ?_
        rw [← mul_sub]
        exact dvd_mul_of_dvd_right (dvd_trans hdvd_base (sub_dvd_pow_sub_pow _ _ _)) _
      rcases hdvd_sum with ⟨m, hm⟩
      have hphase : (∑ j : Fin k, ((a j : ℝ) / (q : ℝ)) *
            (((q * u.val + r.val + 1 : ℕ) : ℝ)) ^ ((j : ℕ) + 1)) =
          ((∑ j : Fin k, (a j : ℝ) *
            (((r + 1 : Fin q).val : ℕ) : ℝ) ^ ((j : ℕ) + 1)) / (q : ℝ)) + (m : ℝ) := by
        have hmR : (∑ j : Fin k, (a j : ℝ) *
              (((q * u.val + r.val + 1 : ℕ) : ℝ)) ^ ((j : ℕ) + 1)) -
            (∑ j : Fin k, (a j : ℝ) *
              (((r + 1 : Fin q).val : ℕ) : ℝ) ^ ((j : ℕ) + 1)) = (q : ℝ) * (m : ℝ) := by
          exact_mod_cast hm
        calc ∑ j : Fin k, ((a j : ℝ) / (q : ℝ)) *
              (((q * u.val + r.val + 1 : ℕ) : ℝ)) ^ ((j : ℕ) + 1)
            = (∑ j : Fin k, (a j : ℝ) *
                (((q * u.val + r.val + 1 : ℕ) : ℝ)) ^ ((j : ℕ) + 1)) / (q : ℝ) := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = _ := by
              rw [eq_add_of_sub_eq hmR, add_div, mul_div_cancel_left₀ _ hq_pos.ne', add_comm]
      rw [hphase, CircleMethod.stdExp_add_intCast]
  let I_M : ℂ := ∫ t in (0 : ℝ)..((q * M : ℕ) : ℝ), g t
  have hI_split : I_M = ∑ u : Fin M,
      ∫ t in ((q * u.val : ℕ) : ℝ)..((q * (u.val + 1) : ℕ) : ℝ), g t := by
    rw [Fin.sum_univ_eq_sum_range
      (fun u : ℕ ↦ ∫ t in ((q * u : ℕ) : ℝ)..((q * (u + 1) : ℕ) : ℝ), g t)]
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun u : ℕ ↦ ((q * u : ℕ) : ℝ)) (n := M)
      (fun u _ ↦ hg_cont.intervalIntegrable _ _)
    simpa [I_M] using hsum.symm
  have hbox_err : ∀ (r : Fin q) (u : Fin M),
      ‖g (((q * u.val + r.val : ℕ) : ℝ) + 1) -
        (q : ℂ)⁻¹ * ∫ t in ((q * u.val : ℕ) : ℝ)..((q * (u.val + 1) : ℕ) : ℝ), g t‖ ≤
        Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R * (q : ℝ) * (N : ℝ)⁻¹ := by
    intro r u
    let x₁ : ℝ := ((q * u.val + r.val : ℕ) : ℝ) + 1
    have hx₁_nn : 0 ≤ x₁ := by positivity
    have hx₁_le : x₁ ≤ (N : ℝ) := by
      have h1 : q * u.val + r.val + 1 ≤ q * M := by
        have hu := u.isLt; have hr := r.isLt; nlinarith
      dsimp [x₁]; exact_mod_cast h1.trans hqM_le
    have hint_g : IntervalIntegrable g volume ((q * u.val : ℕ) : ℝ) ((q * (u.val + 1) : ℕ) : ℝ) :=
      hg_cont.intervalIntegrable _ _
    have hconst : (q : ℂ) * g x₁ =
        ∫ _t in ((q * u.val : ℕ) : ℝ)..((q * (u.val + 1) : ℕ) : ℝ), g x₁ := by
      rw [intervalIntegral.integral_const, Complex.real_smul]
      have hlen : ((q * (u.val + 1) : ℕ) : ℝ) - ((q * u.val : ℕ) : ℝ) = (q : ℝ) := by
        push_cast; ring
      rw [hlen, Complex.ofReal_natCast]
    have hdiff_eq : g x₁ -
        (q : ℂ)⁻¹ * ∫ t in ((q * u.val : ℕ) : ℝ)..((q * (u.val + 1) : ℕ) : ℝ), g t =
        (q : ℂ)⁻¹ *
          ∫ t in ((q * u.val : ℕ) : ℝ)..((q * (u.val + 1) : ℕ) : ℝ), (g x₁ - g t) := by
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [intervalIntegral.integral_sub (intervalIntegrable_const) hint_g, ← hconst,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ hqC, one_mul]
    rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_natCast]
    have hlen_le : ((q * u.val : ℕ) : ℝ) ≤ ((q * (u.val + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left q (Nat.le_succ u.val)
    have hpt : ∀ t ∈ Set.uIoc ((q * u.val : ℕ) : ℝ) ((q * (u.val + 1) : ℕ) : ℝ),
        ‖g x₁ - g t‖ ≤ Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R * (q : ℝ) * (N : ℝ)⁻¹ := by
      intro t ht
      rw [Set.uIoc_of_le hlen_le] at ht
      have ht_nn : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht.1.le
      have ht_le : t ≤ (N : ℝ) := by
        have h1 : ((q * (u.val + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul_left q u.isLt).trans hqM_le
        exact ht.2.trans h1
      have hx₁_mem : ((q * u.val : ℕ) : ℝ) ≤ x₁ ∧ x₁ ≤ ((q * (u.val + 1) : ℕ) : ℝ) := by
        have h2 : q * u.val + r.val + 1 ≤ q * (u.val + 1) := by
          have hr := r.isLt; nlinarith
        exact ⟨by dsimp [x₁]; push_cast; linarith, by dsimp [x₁]; exact_mod_cast h2⟩
      have hxt_diff : |x₁ - t| ≤ (q : ℝ) := by
        have hdiff_q : ((q * (u.val + 1) : ℕ) : ℝ) - ((q * u.val : ℕ) : ℝ) = (q : ℝ) := by
          push_cast; ring
        exact abs_le.mpr ⟨by linarith [hx₁_mem.1, ht.2], by linarith [hx₁_mem.2, ht.1]⟩
      refine (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans ?_
      rw [← Finset.sum_sub_distrib]
      have hsum_bd : |∑ j : Fin k, (β j * x₁ ^ ((j : ℕ) + 1) - β j * t ^ ((j : ℕ) + 1))| ≤
          (((k * (k + 1) : ℕ) : ℝ) / 2) * R * (q : ℝ) * (N : ℝ)⁻¹ := by
        calc |∑ j : Fin k, (β j * x₁ ^ ((j : ℕ) + 1) - β j * t ^ ((j : ℕ) + 1))|
            ≤ ∑ j : Fin k, |β j * x₁ ^ ((j : ℕ) + 1) - β j * t ^ ((j : ℕ) + 1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin k, (((j : ℕ) + 1 : ℕ) : ℝ) * R * (q : ℝ) * (N : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [← mul_sub, abs_mul]
              have hpow_diff : |x₁ ^ ((j : ℕ) + 1) - t ^ ((j : ℕ) + 1)| ≤
                  (((j : ℕ) + 1 : ℕ) : ℝ) * (N : ℝ) ^ (j : ℕ) * (q : ℝ) := by
                rw [← geom_sum₂_mul x₁ t ((j : ℕ) + 1), abs_mul]
                have hgeom : |∑ i ∈ Finset.range ((j : ℕ) + 1),
                      x₁ ^ i * t ^ ((j : ℕ) + 1 - 1 - i)| ≤
                    (((j : ℕ) + 1 : ℕ) : ℝ) * (N : ℝ) ^ (j : ℕ) := by
                  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
                  calc ∑ i ∈ Finset.range ((j : ℕ) + 1), x₁ ^ i * t ^ ((j : ℕ) + 1 - 1 - i)
                      ≤ ∑ _i ∈ Finset.range ((j : ℕ) + 1), (N : ℝ) ^ (j : ℕ) := by
                        refine Finset.sum_le_sum fun i hi ↦ ?_
                        have hi_le : i ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                        calc x₁ ^ i * t ^ ((j : ℕ) + 1 - 1 - i)
                            ≤ (N : ℝ) ^ i * (N : ℝ) ^ ((j : ℕ) + 1 - 1 - i) :=
                              mul_le_mul (pow_le_pow_left₀ hx₁_nn hx₁_le _)
                                (pow_le_pow_left₀ ht_nn ht_le _) (by positivity) (by positivity)
                          _ = (N : ℝ) ^ (j : ℕ) := by
                              rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le hi_le]
                    _ = (((j : ℕ) + 1 : ℕ) : ℝ) * (N : ℝ) ^ (j : ℕ) := by
                        simp [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul hgeom hxt_diff (abs_nonneg _) (by positivity)
              have hpow_inv : (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) * (N : ℝ) ^ (j : ℕ) =
                  (N : ℝ)⁻¹ := by
                rw [zpow_neg, zpow_natCast, pow_succ]; field_simp [hN_pos.ne']
              calc |β j| * |x₁ ^ ((j : ℕ) + 1) - t ^ ((j : ℕ) + 1)|
                  ≤ (R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ))) *
                      ((((j : ℕ) + 1 : ℕ) : ℝ) * (N : ℝ) ^ (j : ℕ) * (q : ℝ)) :=
                    mul_le_mul (hβ j) hpow_diff (abs_nonneg _) (by positivity)
                _ = (((j : ℕ) + 1 : ℕ) : ℝ) * R * (q : ℝ) *
                      ((N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) * (N : ℝ) ^ (j : ℕ)) := by ring
                _ = (((j : ℕ) + 1 : ℕ) : ℝ) * R * (q : ℝ) * (N : ℝ)⁻¹ := by rw [hpow_inv]
          _ = (((k * (k + 1) : ℕ) : ℝ) / 2) * R * (q : ℝ) * (N : ℝ)⁻¹ := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
              have hsum_j : (∑ j : Fin k, (((j : ℕ) + 1 : ℕ) : ℝ)) =
                  ((k * (k + 1) : ℕ) : ℝ) / 2 := by
                have h1 : ∑ j : Fin k, ((j : ℕ) + 1) = MeasureTheory.vinogradovCritical k :=
                  MeasureTheory.sum_fin_add_one_eq_vinogradovCritical k
                have h2 : 2 * MeasureTheory.vinogradovCritical k = k * (k + 1) :=
                  MeasureTheory.two_mul_vinogradovCritical k
                have h3 : (2 : ℝ) * ∑ j : Fin k, (((j : ℕ) + 1 : ℕ) : ℝ) =
                    ((k * (k + 1) : ℕ) : ℝ) := by
                  exact_mod_cast (by rw [h1, h2])
                linarith
              rw [hsum_j]
      calc 2 * Real.pi * |∑ j : Fin k, (β j * x₁ ^ ((j : ℕ) + 1) - β j * t ^ ((j : ℕ) + 1))|
          ≤ 2 * Real.pi * ((((k * (k + 1) : ℕ) : ℝ) / 2) * R * (q : ℝ) * (N : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hsum_bd (by positivity)
        _ = Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R * (q : ℝ) * (N : ℝ)⁻¹ := by ring
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen_abs : |((q * (u.val + 1) : ℕ) : ℝ) - ((q * u.val : ℕ) : ℝ)| = (q : ℝ) := by
      have heq : ((q * (u.val + 1) : ℕ) : ℝ) - ((q * u.val : ℕ) : ℝ) = (q : ℝ) := by
        push_cast; ring
      rw [heq, abs_of_pos hq_pos]
    rw [hlen_abs] at hint_bd
    calc (q : ℝ)⁻¹ * ‖∫ t in ((q * u.val : ℕ) : ℝ)..((q * (u.val + 1) : ℕ) : ℝ), g x₁ - g t‖
        ≤ (q : ℝ)⁻¹ * (Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R * (q : ℝ) * (N : ℝ)⁻¹ * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R * (q : ℝ) * (N : ℝ)⁻¹ := by
          field_simp [hq_pos.ne']
  have hmain_err :
      ‖(∑ r : Fin q, e_r (r + 1) *
          ∑ u : Fin M, g (((q * u.val + r.val : ℕ) : ℝ) + 1)) -
        (completePolySum k q a / (q : ℂ)) * I_M‖ ≤
        (q : ℝ) * Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R := by
    rw [← hsum_er, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r : Fin q, ‖e_r (r + 1) * (∑ u : Fin M, g (((q * u.val + r.val : ℕ) : ℝ) + 1)) -
          (e_r (r + 1) / (q : ℂ)) * I_M‖
        ≤ ∑ _r : Fin q, (Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hfac : e_r (r + 1) * (∑ u : Fin M, g (((q * u.val + r.val : ℕ) : ℝ) + 1)) -
              (e_r (r + 1) / (q : ℂ)) * I_M =
              e_r (r + 1) * (∑ u : Fin M,
                (g (((q * u.val + r.val : ℕ) : ℝ) + 1) -
                  (q : ℂ)⁻¹ *
                    ∫ t in ((q * u.val : ℕ) : ℝ)..((q * (u.val + 1) : ℕ) : ℝ), g t)) := by
            rw [hI_split, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
          rw [hfac, norm_mul, CircleMethod.norm_stdExp, one_mul]
          calc ‖∑ u : Fin M, (g (((q * u.val + r.val : ℕ) : ℝ) + 1) -
                (q : ℂ)⁻¹ *
                  ∫ t in ((q * u.val : ℕ) : ℝ)..((q * (u.val + 1) : ℕ) : ℝ), g t)‖
              ≤ ∑ u : Fin M, ‖g (((q * u.val + r.val : ℕ) : ℝ) + 1) -
                  (q : ℂ)⁻¹ *
                    ∫ t in ((q * u.val : ℕ) : ℝ)..((q * (u.val + 1) : ℕ) : ℝ), g t‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _u : Fin M,
                  (Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R * (q : ℝ) * (N : ℝ)⁻¹) :=
                Finset.sum_le_sum fun u _ ↦ hbox_err r u
            _ = (M : ℝ) * (q : ℝ) * (N : ℝ)⁻¹ * (Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
            _ ≤ 1 * (Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R) := by
                have hMqN : (M : ℝ) * (q : ℝ) * (N : ℝ)⁻¹ ≤ 1 := by
                  have h1 : (M : ℝ) * (q : ℝ) ≤ (N : ℝ) := by
                    exact_mod_cast (by simpa [mul_comm] using hqM_le)
                  calc (M : ℝ) * (q : ℝ) * (N : ℝ)⁻¹ ≤ (N : ℝ) * (N : ℝ)⁻¹ :=
                        mul_le_mul_of_nonneg_right h1 (by positivity)
                    _ = 1 := mul_inv_cancel₀ hN_pos.ne'
                exact mul_le_mul_of_nonneg_right hMqN (by positivity)
            _ = Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R := one_mul _
      _ = (q : ℝ) * Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hI_rescale : (N : ℂ) * polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * β j) =
      ∫ t in (0 : ℝ)..(N : ℝ), g t := by
    rw [polyOscIntegral_def]
    have hcomp := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := 1) hN_pos.ne'
    have hN0 : (N : ℝ) * 0 = 0 := mul_zero _
    have hN1 : (N : ℝ) * 1 = (N : ℝ) := mul_one _
    rw [hN0, hN1, Complex.real_smul] at hcomp
    have hcongr : ∫ u in (0 : ℝ)..1,
          CircleMethod.stdExp (∑ j : Fin k, ((N : ℝ) ^ ((j : ℕ) + 1) * β j) * u ^ ((j : ℕ) + 1)) =
        ∫ u in (0 : ℝ)..1, g ((N : ℝ) * u) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp [g]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]; ring
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hcongr, hcomp, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc,
      mul_inv_cancel₀ hNC, one_mul]
  have hI_tail : ‖(completePolySum k q a / (q : ℂ)) * ((∫ t in (0 : ℝ)..(N : ℝ), g t) - I_M)‖ ≤
      (q : ℝ) := by
    have hsub_int : (∫ t in (0 : ℝ)..(N : ℝ), g t) - I_M =
        ∫ t in ((q * M : ℕ) : ℝ)..(N : ℝ), g t := by
      dsimp [I_M]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (0 : ℝ) ((q * M : ℕ) : ℝ))
        (hg_cont.intervalIntegrable (μ := volume) ((q * M : ℕ) : ℝ) (N : ℝ))
      linear_combination hsplit.symm
    rw [hsub_int, norm_mul, norm_div, Complex.norm_natCast]
    have hS_bd : ‖completePolySum k q a‖ / (q : ℝ) ≤ 1 :=
      (div_le_one hq_pos).mpr (norm_completePolySum_le k q a)
    have htail_int : ‖∫ t in ((q * M : ℕ) : ℝ)..(N : ℝ), g t‖ ≤ (q : ℝ) := by
      have hlen : |(N : ℝ) - ((q * M : ℕ) : ℝ)| ≤ (q : ℝ) := by
        have heq : (N : ℝ) - ((q * M : ℕ) : ℝ) = (rem : ℝ) := by
          have : (N : ℝ) = ((q * M : ℕ) : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv.symm
          linarith
        rw [heq, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast hrem_lt.le
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := ((q * M : ℕ) : ℝ)) (b := (N : ℝ)) (f := g) fun t _ ↦ (CircleMethod.norm_stdExp _).le
      calc ‖∫ t in ((q * M : ℕ) : ℝ)..(N : ℝ), g t‖
          ≤ 1 * |(N : ℝ) - ((q * M : ℕ) : ℝ)| := h1
        _ ≤ 1 * (q : ℝ) := mul_le_mul_of_nonneg_left hlen zero_le_one
        _ = (q : ℝ) := one_mul _
    calc (‖completePolySum k q a‖ / (q : ℝ)) * ‖∫ t in ((q * M : ℕ) : ℝ)..(N : ℝ), g t‖
        ≤ 1 * (q : ℝ) := mul_le_mul hS_bd htail_int (norm_nonneg _) zero_le_one
      _ = (q : ℝ) := one_mul _
  have hdisc_tail : ‖∑ i : Fin rem, CircleMethod.stdExp
      (∑ j : Fin k, ((a j : ℝ) / (q : ℝ) + β j) *
        (((q * M + i.val : ℕ) : ℝ) + 1) ^ ((j : ℕ) + 1))‖ ≤ (q : ℝ) := by
    calc ‖∑ i : Fin rem, CircleMethod.stdExp _‖
        ≤ ∑ _i : Fin rem, (1 : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
          rw [CircleMethod.norm_stdExp]
      _ = (rem : ℝ) := by simp
      _ ≤ (q : ℝ) := by exact_mod_cast hrem_lt.le
  rw [hsum_split, mul_assoc, hI_rescale]
  have hsplit_diff :
      ((∑ r : Fin q, e_r (r + 1) * ∑ u : Fin M, g (((q * u.val + r.val : ℕ) : ℝ) + 1)) +
        ∑ i : Fin rem, CircleMethod.stdExp (∑ j : Fin k, ((a j : ℝ) / (q : ℝ) + β j) *
          (((q * M + i.val : ℕ) : ℝ) + 1) ^ ((j : ℕ) + 1))) -
      (completePolySum k q a / (q : ℂ)) * (∫ t in (0 : ℝ)..(N : ℝ), g t) =
      ((∑ r : Fin q, e_r (r + 1) * ∑ u : Fin M, g (((q * u.val + r.val : ℕ) : ℝ) + 1)) -
        (completePolySum k q a / (q : ℂ)) * I_M) +
      (∑ i : Fin rem, CircleMethod.stdExp (∑ j : Fin k, ((a j : ℝ) / (q : ℝ) + β j) *
        (((q * M + i.val : ℕ) : ℝ) + 1) ^ ((j : ℕ) + 1))) -
      (completePolySum k q a / (q : ℂ)) * ((∫ t in (0 : ℝ)..(N : ℝ), g t) - I_M) := by ring
  rw [hsplit_diff]
  have hfinal : (q : ℝ) * Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R + (q : ℝ) + (q : ℝ) ≤
      (2 + Real.pi * ((k * (k + 1) : ℕ) : ℝ)) * R ^ 2 := by
    have hR2 : (q : ℝ) * R ≤ R ^ 2 := by nlinarith
    have hq_R2 : (q : ℝ) ≤ R ^ 2 := by nlinarith
    have hpi_nn : 0 ≤ Real.pi * ((k * (k + 1) : ℕ) : ℝ) := by positivity
    calc (q : ℝ) * Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R + (q : ℝ) + (q : ℝ)
        = Real.pi * ((k * (k + 1) : ℕ) : ℝ) * ((q : ℝ) * R) + (q : ℝ) + (q : ℝ) := by ring
      _ ≤ Real.pi * ((k * (k + 1) : ℕ) : ℝ) * R ^ 2 + R ^ 2 + R ^ 2 := by
          gcongr
      _ = (2 + Real.pi * ((k * (k + 1) : ℕ) : ℝ)) * R ^ 2 := by ring
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  exact (add_le_add (add_le_add hmain_err hdisc_tail) hI_tail).trans hfinal

/-! ### Part 2: $L^{2t}$ major-box integral bound -/

private lemma setIntegral_biUnion_le {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) {A : ι → Set E} (hA : ∀ i ∈ s, MeasurableSet (A i))
    {f : E → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∀ i ∈ s, IntegrableOn f (A i) μ) :
    IntegrableOn f (⋃ i ∈ s, A i) μ ∧
      ∫ x in ⋃ i ∈ s, A i, f x ∂μ ≤ ∑ i ∈ s, ∫ x in A i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IntegrableOn]
  | @insert i s hi ih =>
    have hAi : MeasurableSet (A i) := hA i (Finset.mem_insert_self i s)
    have hfi : IntegrableOn f (A i) μ := hf_int i (Finset.mem_insert_self i s)
    obtain ⟨hUs_int, hUs_le⟩ := ih (fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hf_int j (Finset.mem_insert_of_mem hj))
    have hUs_meas : MeasurableSet (⋃ j ∈ s, A j) :=
      Finset.measurableSet_biUnion s fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)
    have hdiff_int : IntegrableOn f ((⋃ j ∈ s, A j) \ A i) μ := hUs_int.mono_set Set.sdiff_subset
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    refine ⟨hfi.union hUs_int, ?_⟩
    rw [← Set.union_sdiff_self (s := A i) (t := ⋃ j ∈ s, A j),
      setIntegral_union disjoint_sdiff_self_right (hUs_meas.diff hAi) hfi hdiff_int]
    have hmono : ∫ x in (⋃ j ∈ s, A j) \ A i, f x ∂μ ≤ ∫ x in ⋃ j ∈ s, A j, f x ∂μ :=
      setIntegral_mono_set hUs_int (Filter.Eventually.of_forall fun _ ↦ hf_nn _)
        (MeasureTheory.ae_subset.mpr (by simp))
    exact add_le_add le_rfl (hmono.trans hUs_le)

private lemma round_sub_div_mem_tri {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (ha0 : 0 ≤ a) (haq : a < q) :
    round (α - (a : ℝ) / (q : ℝ)) ∈ ({-1, 0, 1} : Finset ℤ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have ha0R : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
  have haqR : (a : ℝ) < (q : ℝ) := by exact_mod_cast haq
  have ha_lo : 0 ≤ (a : ℝ) / (q : ℝ) := div_nonneg ha0R hq_pos.le
  have ha_hi : (a : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr haqR
  have hdist : |α - (a : ℝ) / (q : ℝ) - (round (α - (a : ℝ) / (q : ℝ)) : ℝ)| ≤ 1 / 2 := by
    simpa [Real.distInt_def] using Real.distInt_le_half (α - (a : ℝ) / (q : ℝ))
  have hbd := abs_le.mp hdist
  have hlt2 : (-2 : ℤ) < round (α - (a : ℝ) / (q : ℝ)) := by
    have : ((-2 : ℤ) : ℝ) < (round (α - (a : ℝ) / (q : ℝ)) : ℝ) := by
      push_cast; linarith [hα.1, ha_hi, hbd.2]
    exact_mod_cast this
  have hgt2 : round (α - (a : ℝ) / (q : ℝ)) < (2 : ℤ) := by
    have : (round (α - (a : ℝ) / (q : ℝ)) : ℝ) < ((2 : ℤ) : ℝ) := by
      push_cast; linarith [hα.2, ha_lo, hbd.1]
    exact_mod_cast this
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private noncomputable def shiftBox (k N q : ℕ) (a m : Fin k → ℤ) (R : ℝ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun j : Fin k ↦
    Set.Icc (((a j : ℝ) / (q : ℝ) + (m j : ℝ)) - R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)))
      (((a j : ℝ) / (q : ℝ) + (m j : ℝ)) + R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)))

private lemma mem_shiftBox_iff {k N q : ℕ} {a m : Fin k → ℤ} {R : ℝ} {α : Fin k → ℝ} :
    α ∈ shiftBox k N q a m R ↔
      ∀ j : Fin k,
        |α j - ((a j : ℝ) / (q : ℝ) + (m j : ℝ))| ≤
          R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) := by
  simp only [shiftBox, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  refine forall_congr' fun j ↦ ?_
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

private lemma measurableSet_shiftBox (k N q : ℕ) (a m : Fin k → ℤ) (R : ℝ) :
    MeasurableSet (shiftBox k N q a m R) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma volume_real_shiftBox {k N q : ℕ} (hN : 1 ≤ N) (a m : Fin k → ℤ) {R : ℝ}
    (hR : 0 ≤ R) :
    volume.real (shiftBox k N q a m R) =
      (2 * R) ^ k * (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Measure.real_def, shiftBox, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi,
    ENNReal.toReal_prod]
  have hfac : ∀ j : Fin k, (volume (Set.Icc
        (((a j : ℝ) / (q : ℝ) + (m j : ℝ)) - R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)))
        (((a j : ℝ) / (q : ℝ) + (m j : ℝ)) + R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ))))).toReal =
      2 * R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) := fun j ↦ by
    change volume.real _ = _
    rw [Real.volume_real_Icc]
    have hnn : 0 ≤ R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) := by positivity
    rw [show (((a j : ℝ) / (q : ℝ) + (m j : ℝ)) + R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ))) -
        (((a j : ℝ) / (q : ℝ) + (m j : ℝ)) - R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ))) =
        2 * R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) by ring, max_eq_left (by positivity)]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow]
  congr 1
  have hsum : (∑ j : Fin k, ((j : ℕ) + 1)) = k * (k + 1) / 2 := by
    rw [MeasureTheory.sum_fin_add_one_eq_vinogradovCritical, MeasureTheory.vinogradovCritical_def]
  have h2crit : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
    rw [← MeasureTheory.vinogradovCritical_def, MeasureTheory.two_mul_vinogradovCritical]
  have hpow : ∀ j : Fin k, (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) =
      (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℝ)) := fun j ↦ by
    rw [← Real.rpow_intCast]; congr 1; simp
  simp_rw [hpow, ← Real.rpow_sum_of_pos hN_pos, Finset.sum_neg_distrib]
  congr 1
  have heq_sum : (∑ j : Fin k, (((j : ℕ) + 1 : ℕ) : ℝ)) = ((k * (k + 1) : ℕ) : ℝ) / 2 := by
    have h1 : (2 : ℝ) * ∑ j : Fin k, (((j : ℕ) + 1 : ℕ) : ℝ) = ((k * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [hsum, h2crit])
    linarith
  rw [heq_sum]

private lemma integral_polyOscIntegral_pow_shift_scale {k t N : ℕ} (hk : 1 ≤ k)
    (ht : k ^ 2 < 2 * t) (hN : 1 ≤ N) (c : Fin k → ℝ) :
    Integrable (fun α : Fin k → ℝ ↦
        ‖polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * (α j - c j))‖ ^ (2 * t)) ∧
      ∫ α : Fin k → ℝ,
          ‖polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * (α j - c j))‖ ^ (2 * t) =
        (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2)) *
          ∫ u : Fin k → ℝ, ‖polyOscIntegral k u‖ ^ (2 * t) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let d : Fin k → ℝ := fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1)
  let T : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.toLin' (Matrix.diagonal d)
  have hT_app : ∀ (x : Fin k → ℝ) (j : Fin k), T x j = (N : ℝ) ^ ((j : ℕ) + 1) * x j := by
    intro x j
    change (Matrix.toLin' (Matrix.diagonal d) x) j = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hdet : LinearMap.det T = (N : ℝ) ^ (k * (k + 1) / 2) := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
    have hsum : (∑ j : Fin k, ((j : ℕ) + 1)) = k * (k + 1) / 2 := by
      rw [MeasureTheory.sum_fin_add_one_eq_vinogradovCritical, MeasureTheory.vinogradovCritical_def]
    calc ∏ j : Fin k, (N : ℝ) ^ ((j : ℕ) + 1)
        = (N : ℝ) ^ (∑ j : Fin k, ((j : ℕ) + 1)) :=
          Finset.prod_pow_eq_pow_sum Finset.univ (fun j : Fin k ↦ (j : ℕ) + 1) (N : ℝ)
      _ = (N : ℝ) ^ (k * (k + 1) / 2) := by rw [hsum]
  have hdet_ne : LinearMap.det T ≠ 0 := by rw [hdet]; exact pow_ne_zero _ hN_pos.ne'
  have hdet_inv : |(LinearMap.det T)⁻¹| = (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2)) := by
    rw [hdet, abs_inv, abs_of_pos (pow_pos hN_pos _), ← Real.rpow_natCast (N : ℝ) (k * (k + 1) / 2),
      ← Real.rpow_neg hN_pos.le]
    congr 2
    have h2crit : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
      rw [← MeasureTheory.vinogradovCritical_def, MeasureTheory.two_mul_vinogradovCritical]
    have h1 : (2 : ℝ) * ((k * (k + 1) / 2 : ℕ) : ℝ) = ((k * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2crit
    linarith
  have hmap : Measure.map T volume =
      ENNReal.ofReal |(LinearMap.det T)⁻¹| • (volume : Measure (Fin k → ℝ)) := by
    ext s hs
    rw [Measure.map_apply T.continuous_of_finiteDimensional.measurable hs,
      Measure.addHaar_preimage_linearMap volume hdet_ne s, smul_apply, smul_eq_mul]
  let F : (Fin k → ℝ) → ℝ := fun u ↦ ‖polyOscIntegral k u‖ ^ (2 * t)
  have hF_int : Integrable F volume := integrable_norm_polyOscIntegral_pow hk ht
  have hF_map : Integrable F (Measure.map T volume) := by
    rw [hmap]
    exact hF_int.smul_measure ENNReal.ofReal_ne_top
  have hFT_int : Integrable (fun α : Fin k → ℝ ↦ F (T α)) volume :=
    (integrable_map_measure hF_map.aestronglyMeasurable
      T.continuous_of_finiteDimensional.aemeasurable).mp hF_map
  have hFT_eq : ∫ α : Fin k → ℝ, F (T α) =
      (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2)) * ∫ u : Fin k → ℝ, F u := by
    have h1 :=
      integral_map T.continuous_of_finiteDimensional.aemeasurable hF_map.aestronglyMeasurable
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
      hdet_inv] at h1
    exact h1.symm
  have hshift_int : Integrable (fun α : Fin k → ℝ ↦ F (T (-c + α))) volume :=
    hFT_int.comp_add_left (-c)
  have hshift_eq : ∫ α : Fin k → ℝ, F (T (-c + α)) = ∫ α : Fin k → ℝ, F (T α) :=
    integral_add_left_eq_self (fun α ↦ F (T α)) (-c)
  have harg : ∀ α : Fin k → ℝ,
      (fun j : Fin k ↦ (N : ℝ) ^ ((j : ℕ) + 1) * (α j - c j)) = T (-c + α) := by
    intro α; ext j; rw [hT_app, Pi.add_apply, Pi.neg_apply, neg_add_eq_sub]
  have hfun_eq : (fun α : Fin k → ℝ ↦
        ‖polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * (α j - c j))‖ ^ (2 * t)) =
      (fun α : Fin k → ℝ ↦ F (T (-c + α))) := by
    ext α
    dsimp [F]
    rw [harg α]
  rw [hfun_eq]
  exact ⟨hshift_int, hshift_eq.trans hFT_eq⟩

/-- **Major-box $L^{2t}$ integral bound**: for $k \ge 1$ and $2t > k(k + 1)$, there exists
$C > 0$ depending only on $k$ and $t$ such that for every $N \ge 1$,
$\int_{\mathfrak{M}(N^{1/8})} \|W(\alpha)\|^{2t}\,d\alpha \le C N^{2t - k(k+1)/2}$. -/
theorem integral_majorUnion_norm_weylExponentialSum_pow_le {k t : ℕ} (hk : 1 ≤ k)
    (ht : k * (k + 1) < 2 * t) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∫ α in majorBoxUnion k N ((N : ℝ) ^ ((1 : ℝ) / 8)),
        ‖MeasureTheory.weylExponentialSum k N α‖ ^ (2 * t) ≤
        C * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) := by
  classical
  have hk2_lt : k ^ 2 < 2 * t := lt_of_le_of_lt (by nlinarith) ht
  let I₀ : ℝ := ∫ u : Fin k → ℝ, ‖polyOscIntegral k u‖ ^ (2 * t)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  let singTerm : ℕ → ℝ := fun q ↦
    if 1 ≤ q then
      ((q : ℝ) ^ (2 * t))⁻¹ *
        ∑ a ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico (0 : ℤ) q).filter
          (fun a ↦ Nat.Coprime (Finset.univ.gcd fun j : Fin k ↦ (a j).natAbs) q),
          ‖completePolySum k q a‖ ^ (2 * t)
    else 0
  have hsing_sum : Summable singTerm := summable_singularSeriesTerm hk ht
  let S₀ : ℝ := ∑' q : ℕ, singTerm q
  have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun q ↦ by
    dsimp [singTerm]; split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    · exact le_rfl
  let C_em : ℝ := 2 + Real.pi * ((k * (k + 1) : ℕ) : ℝ)
  let C_main : ℝ := (2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k * S₀ * I₀
  let C_err : ℝ := (2 : ℝ) ^ (2 * t - 1) * (6 : ℝ) ^ k * C_em ^ (2 * t)
  let C : ℝ := C_main + C_err + 1
  refine ⟨C, by positivity, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8)
  have hR1 : 1 ≤ R := Real.one_le_rpow hN1 (by norm_num)
  have hR_pos : 0 < R := by linarith
  let f : (Fin k → ℝ) → ℝ := fun α ↦ ‖MeasureTheory.weylExponentialSum k N α‖ ^ (2 * t)
  have hf_cont : Continuous f := (MeasureTheory.continuous_weylExponentialSum k N).norm.pow (2 * t)
  have hf_nn : ∀ α : Fin k → ℝ, 0 ≤ f α := fun _ ↦ by positivity
  have hf_int_cube : IntegrableOn f (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) volume :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let Q_set : Finset ℕ := Finset.Icc 1 ⌊R⌋₊
  let A_set : ℕ → Finset (Fin k → ℤ) := fun q ↦
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico (0 : ℤ) q).filter
      (fun a ↦ Nat.Coprime (Finset.univ.gcd fun j : Fin k ↦ (a j).natAbs) q)
  let M_set : Finset (Fin k → ℤ) := Fintype.piFinset fun _ : Fin k ↦ ({-1, 0, 1} : Finset ℤ)
  have hf_int_box : ∀ q ∈ Q_set, ∀ a ∈ A_set q, IntegrableOn f (majorBox k N q a R) volume :=
    fun q _ a _ ↦ hf_int_cube.mono_set fun α hα ↦ by
      rw [majorBox_def] at hα; exact Set.mem_univ_pi.mpr hα.1
  have hinner_union : ∀ q ∈ Q_set,
      IntegrableOn f (⋃ a ∈ A_set q, majorBox k N q a R) volume ∧
        ∫ α in ⋃ a ∈ A_set q, majorBox k N q a R, f α ≤
          ∑ a ∈ A_set q, ∫ α in majorBox k N q a R, f α := fun q hq ↦
    setIntegral_biUnion_le (A_set q) (fun a _ ↦ measurableSet_majorBox k N q a R) hf_nn
      (fun a ha ↦ hf_int_box q hq a ha)
  have houter_union := setIntegral_biUnion_le Q_set
    (fun q _ ↦ Finset.measurableSet_biUnion (A_set q) fun a _ ↦ measurableSet_majorBox k N q a R)
    hf_nn (fun q hq ↦ (hinner_union q hq).1)
  have hU_sub : ∫ α in majorBoxUnion k N R, f α ≤
      ∑ q ∈ Q_set, ∑ a ∈ A_set q, ∫ α in majorBox k N q a R, f α := by
    rw [majorBoxUnion_def]
    refine houter_union.2.trans (Finset.sum_le_sum fun q hq ↦ (hinner_union q hq).2)
  have hbox_le : ∀ q ∈ Q_set, ∀ a ∈ A_set q,
      ∫ α in majorBox k N q a R, f α ≤
        (2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k *
            ((q : ℝ) ^ (2 * t))⁻¹ * ‖completePolySum k q a‖ ^ (2 * t) *
              (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) * I₀ +
          (2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k * C_em ^ (2 * t) * R ^ (4 * t) *
            (2 * R) ^ k * (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2)) := by
    intro q hq a ha
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqR : (q : ℝ) ≤ R :=
      (by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ (⌊R⌋₊ : ℝ)).trans
        (Nat.floor_le hR_pos.le)
    have ha_box : ∀ j : Fin k, 0 ≤ a j ∧ a j < q := fun j ↦ by
      have hm := Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 j
      exact Finset.mem_Ico.mp hm
    let term : (Fin k → ℤ) → (Fin k → ℝ) → ℝ := fun m α ↦
      (2 : ℝ) ^ (2 * t - 1) *
        ((‖completePolySum k q a‖ / (q : ℝ)) ^ (2 * t) * (N : ℝ) ^ (2 * t) *
          ‖polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) *
            (α j - ((a j : ℝ) / (q : ℝ) + (m j : ℝ))))‖ ^ (2 * t) +
          (C_em * R ^ 2) ^ (2 * t))
    have hpt_major : ∀ α ∈ majorBox k N q a R,
        f α ≤ ∑ m ∈ M_set, (shiftBox k N q a m R).indicator (term m) α := by
      intro α hα
      rw [majorBox_def] at hα
      let m : Fin k → ℤ := fun j ↦ round (α j - (a j : ℝ) / (q : ℝ))
      have hm_mem : m ∈ M_set := Fintype.mem_piFinset.mpr fun j ↦
        round_sub_div_mem_tri hq1 (hα.1 j) (ha_box j).1 (ha_box j).2
      let β : Fin k → ℝ := fun j ↦ α j - ((a j : ℝ) / (q : ℝ) + (m j : ℝ))
      have hβ_bd : ∀ j : Fin k, |β j| ≤ R * (N : ℝ) ^ (-(((j : ℕ) + 1 : ℕ) : ℤ)) := fun j ↦ by
        have h1 : |α j - ((a j : ℝ) / (q : ℝ) + (m j : ℝ))| =
            Real.distInt (α j - (a j : ℝ) / (q : ℝ)) := by
          rw [Real.distInt_def]; congr 1; ring
        rw [show β j = α j - ((a j : ℝ) / (q : ℝ) + (m j : ℝ)) from rfl, h1]
        exact hα.2 j
      have hα_in : α ∈ shiftBox k N q a m R := mem_shiftBox_iff.mpr hβ_bd
      have hW_eq : MeasureTheory.weylExponentialSum k N α =
          MeasureTheory.weylExponentialSum k N (fun j ↦ (a j : ℝ) / (q : ℝ) + β j) := by
        have hfun : α = fun j ↦ ((a j : ℝ) / (q : ℝ) + β j) + (m j : ℝ) := by
          ext j; dsimp [β]; ring
        conv_lhs => rw [hfun]
        exact weylExponentialSum_add_intCast k N _ m
      have hem := norm_weylExponentialSum_sub_majorTerm_le hN hq1 a β hR1 hqR hβ_bd
      rw [← hW_eq] at hem
      have htri : ‖MeasureTheory.weylExponentialSum k N α‖ ≤
          ‖(completePolySum k q a / (q : ℂ)) * (N : ℂ) *
            polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * β j)‖ + C_em * R ^ 2 := by
        calc ‖MeasureTheory.weylExponentialSum k N α‖
            ≤ ‖MeasureTheory.weylExponentialSum k N α - (completePolySum k q a / (q : ℂ)) *
                  (N : ℂ) * polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * β j)‖ +
                ‖(completePolySum k q a / (q : ℂ)) * (N : ℂ) *
                  polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * β j)‖ :=
              norm_le_norm_sub_add _ _
          _ ≤ C_em * R ^ 2 + ‖(completePolySum k q a / (q : ℂ)) * (N : ℂ) *
                polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * β j)‖ :=
              add_le_add hem le_rfl
          _ = _ := add_comm _ _
      have hnorm_main : ‖(completePolySum k q a / (q : ℂ)) * (N : ℂ) *
            polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * β j)‖ =
          (‖completePolySum k q a‖ / (q : ℝ)) * (N : ℝ) *
            ‖polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * β j)‖ := by
        rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      have hpow_le : f α ≤ term m α := by
        dsimp [f]
        refine (pow_le_pow_left₀ (norm_nonneg _) htri _).trans ?_
        have hadd := add_pow_le (norm_nonneg ((completePolySum k q a / (q : ℂ)) * (N : ℂ) *
            polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * β j)))
          (show 0 ≤ C_em * R ^ 2 by positivity) (2 * t)
        refine hadd.trans_eq ?_
        dsimp [term]
        rw [hnorm_main, mul_pow, mul_pow]
      have hind_nn : ∀ m' ∈ M_set, 0 ≤ (shiftBox k N q a m' R).indicator (term m') α :=
        fun m' _ ↦ Set.indicator_nonneg (fun _ _ ↦ by dsimp [term]; positivity) α
      calc f α ≤ term m α := hpow_le
        _ = (shiftBox k N q a m R).indicator (term m) α := (Set.indicator_of_mem hα_in _).symm
        _ ≤ ∑ m' ∈ M_set, (shiftBox k N q a m' R).indicator (term m') α :=
            Finset.single_le_sum hind_nn hm_mem
    have hterm_int : ∀ m ∈ M_set,
        IntegrableOn (term m) (shiftBox k N q a m R) volume := fun m _ ↦ by
      let c : Fin k → ℝ := fun j ↦ (a j : ℝ) / (q : ℝ) + (m j : ℝ)
      have hosc := (integral_polyOscIntegral_pow_shift_scale hk hk2_lt hN c).1
      have hmain_int : Integrable (fun α : Fin k → ℝ ↦
          (2 : ℝ) ^ (2 * t - 1) *
            ((‖completePolySum k q a‖ / (q : ℝ)) ^ (2 * t) * (N : ℝ) ^ (2 * t) *
              ‖polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * (α j - c j))‖ ^ (2 * t)))
          volume :=
        (hosc.const_mul _).const_mul _
      have herr_int : IntegrableOn (fun _ : Fin k → ℝ ↦
          (2 : ℝ) ^ (2 * t - 1) * (C_em * R ^ 2) ^ (2 * t)) (shiftBox k N q a m R) volume := by
        refine integrableOn_const (hs := ?_)
        rw [shiftBox, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
        exact ENNReal.prod_ne_top fun j _ ↦ measure_Icc_lt_top.ne
      have hsum_eq : term m = fun α : Fin k → ℝ ↦
          (2 : ℝ) ^ (2 * t - 1) *
            ((‖completePolySum k q a‖ / (q : ℝ)) ^ (2 * t) * (N : ℝ) ^ (2 * t) *
              ‖polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * (α j - c j))‖ ^ (2 * t)) +
          (2 : ℝ) ^ (2 * t - 1) * (C_em * R ^ 2) ^ (2 * t) := by
        ext α; dsimp [term, c]; ring
      rw [hsum_eq]
      exact hmain_int.integrableOn.add herr_int
    have hind_int : IntegrableOn
        (fun α ↦ ∑ m ∈ M_set, (shiftBox k N q a m R).indicator (term m) α)
        (majorBox k N q a R) volume := by
      refine MeasureTheory.integrable_finsetSum M_set fun m hm ↦ ?_
      exact ((hterm_int m hm).integrable_indicator (measurableSet_shiftBox k N q a m R)).restrict
    have hint_mono : ∫ α in majorBox k N q a R, f α ≤
        ∑ m ∈ M_set, ∫ α in shiftBox k N q a m R, term m α := by
      calc ∫ α in majorBox k N q a R, f α
          ≤ ∫ α in majorBox k N q a R,
              ∑ m ∈ M_set, (shiftBox k N q a m R).indicator (term m) α :=
            setIntegral_mono_on (hf_int_box q hq a ha) hind_int (measurableSet_majorBox k N q a R)
              hpt_major
        _ = ∑ m ∈ M_set, ∫ α in majorBox k N q a R,
              (shiftBox k N q a m R).indicator (term m) α :=
            integral_finsetSum M_set fun m hm ↦
              ((hterm_int m hm).integrable_indicator
                (measurableSet_shiftBox k N q a m R)).restrict
        _ ≤ ∑ m ∈ M_set, ∫ α in shiftBox k N q a m R, term m α := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [← integral_indicator (measurableSet_majorBox k N q a R),
              ← integral_indicator (measurableSet_shiftBox k N q a m R)]
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun α ↦
              Set.indicator_nonneg (fun _ _ ↦ Set.indicator_nonneg
                (fun _ _ ↦ by dsimp [term]; positivity) _) α)
              ((hterm_int m hm).integrable_indicator (measurableSet_shiftBox k N q a m R))
              (Filter.Eventually.of_forall fun α ↦ ?_)
            by_cases h1 : α ∈ majorBox k N q a R
            · rw [Set.indicator_of_mem h1]
            · rw [Set.indicator_of_notMem h1]
              exact Set.indicator_nonneg (fun _ _ ↦ by dsimp [term]; positivity) α
    have hterm_bd : ∀ m ∈ M_set,
        ∫ α in shiftBox k N q a m R, term m α ≤
          (2 : ℝ) ^ (2 * t - 1) * ((q : ℝ) ^ (2 * t))⁻¹ * ‖completePolySum k q a‖ ^ (2 * t) *
              (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) * I₀ +
            (2 : ℝ) ^ (2 * t - 1) * C_em ^ (2 * t) * R ^ (4 * t) * (2 * R) ^ k *
              (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2)) := fun m _ ↦ by
      let c : Fin k → ℝ := fun j ↦ (a j : ℝ) / (q : ℝ) + (m j : ℝ)
      obtain ⟨hosc_int, hosc_eq⟩ := integral_polyOscIntegral_pow_shift_scale hk hk2_lt hN c
      let main_fn : (Fin k → ℝ) → ℝ := fun α ↦
        (2 : ℝ) ^ (2 * t - 1) *
          ((‖completePolySum k q a‖ / (q : ℝ)) ^ (2 * t) * (N : ℝ) ^ (2 * t) *
            ‖polyOscIntegral k (fun j ↦ (N : ℝ) ^ ((j : ℕ) + 1) * (α j - c j))‖ ^ (2 * t))
      have hmain_int : Integrable main_fn volume := (hosc_int.const_mul _).const_mul _
      have herr_int : IntegrableOn (fun _ : Fin k → ℝ ↦
          (2 : ℝ) ^ (2 * t - 1) * (C_em * R ^ 2) ^ (2 * t)) (shiftBox k N q a m R) volume := by
        refine integrableOn_const (hs := ?_)
        rw [shiftBox, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
        exact ENNReal.prod_ne_top fun j _ ↦ measure_Icc_lt_top.ne
      have hterm_eq : (fun α ↦ term m α) =
          fun α ↦ main_fn α + (2 : ℝ) ^ (2 * t - 1) * (C_em * R ^ 2) ^ (2 * t) := by
        ext α; dsimp [term, main_fn, c]; ring
      rw [hterm_eq, integral_add hmain_int.integrableOn herr_int]
      have hmain_le : (∫ α in shiftBox k N q a m R, main_fn α) ≤
          (2 : ℝ) ^ (2 * t - 1) * ((q : ℝ) ^ (2 * t))⁻¹ * ‖completePolySum k q a‖ ^ (2 * t) *
            (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) * I₀ := by
        calc ∫ α in shiftBox k N q a m R, main_fn α
            ≤ ∫ α : Fin k → ℝ, main_fn α :=
              setIntegral_le_integral hmain_int (Filter.Eventually.of_forall fun _ ↦ by
                dsimp [main_fn]; positivity)
          _ = (2 : ℝ) ^ (2 * t - 1) *
                ((‖completePolySum k q a‖ / (q : ℝ)) ^ (2 * t) * (N : ℝ) ^ (2 * t) *
                  ((N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2)) * I₀)) := by
              dsimp [main_fn]
              rw [integral_const_mul, integral_const_mul, hosc_eq]
          _ = (2 : ℝ) ^ (2 * t - 1) * ((q : ℝ) ^ (2 * t))⁻¹ * ‖completePolySum k q a‖ ^ (2 * t) *
                (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) * I₀ := by
              rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast (N : ℝ) (2 * t),
                Real.rpow_sub hN_pos, Real.rpow_neg hN_pos.le]
              push_cast; ring
      have herr_eq : ∫ _α in shiftBox k N q a m R,
            (2 : ℝ) ^ (2 * t - 1) * (C_em * R ^ 2) ^ (2 * t) =
          (2 : ℝ) ^ (2 * t - 1) * C_em ^ (2 * t) * R ^ (4 * t) * (2 * R) ^ k *
            (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2)) := by
        rw [setIntegral_const, smul_eq_mul, volume_real_shiftBox hN a m hR_pos.le,
          mul_pow, mul_pow, ← pow_mul, show 2 * (2 * t) = 4 * t by ring]
        ring
      linarith
    have hM_card : M_set.card = 3 ^ k := by
      dsimp [M_set]; rw [Fintype.card_piFinset]; simp
    calc ∫ α in majorBox k N q a R, f α
        ≤ ∑ m ∈ M_set, ∫ α in shiftBox k N q a m R, term m α := hint_mono
      _ ≤ ∑ _m ∈ M_set,
            ((2 : ℝ) ^ (2 * t - 1) * ((q : ℝ) ^ (2 * t))⁻¹ * ‖completePolySum k q a‖ ^ (2 * t) *
                (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) * I₀ +
              (2 : ℝ) ^ (2 * t - 1) * C_em ^ (2 * t) * R ^ (4 * t) * (2 * R) ^ k *
                (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2))) :=
          Finset.sum_le_sum hterm_bd
      _ = _ := by
          rw [Finset.sum_const, hM_card, nsmul_eq_mul, Nat.cast_pow]; push_cast; ring
  have hmain_sum :
      (∑ q ∈ Q_set, ∑ a ∈ A_set q,
        (2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k *
          ((q : ℝ) ^ (2 * t))⁻¹ * ‖completePolySum k q a‖ ^ (2 * t) *
            (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) * I₀) ≤
        C_main * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) := by
    have hfactor : ∀ q ∈ Q_set,
        (∑ a ∈ A_set q,
          (2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k *
            ((q : ℝ) ^ (2 * t))⁻¹ * ‖completePolySum k q a‖ ^ (2 * t) *
              (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) * I₀) =
          ((2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k *
            (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) * I₀) * singTerm q := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      dsimp [singTerm]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hq1 h, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    have htsum : ∑ q ∈ Q_set, singTerm q ≤ S₀ :=
      hsing_sum.sum_le_tsum Q_set fun q _ ↦ by
        dsimp [singTerm]; split_ifs
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
        · exact le_rfl
    calc ((2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k *
            (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) * I₀) * ∑ q ∈ Q_set, singTerm q
        ≤ ((2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k *
            (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) * I₀) * S₀ :=
          mul_le_mul_of_nonneg_left htsum (by positivity)
      _ = C_main * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) := by
          dsimp [C_main]; ring
  have herr_sum :
      (∑ q ∈ Q_set, ∑ _a ∈ A_set q,
        (2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k * C_em ^ (2 * t) * R ^ (4 * t) *
          (2 * R) ^ k * (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2))) ≤
        C_err * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) := by
    have hA_card : ∀ q ∈ Q_set, ((A_set q).card : ℝ) ≤ R ^ k := fun q hq ↦ by
      have hqR : (q : ℝ) ≤ R :=
        (by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ (⌊R⌋₊ : ℝ)).trans
          (Nat.floor_le hR_pos.le)
      have h1 : (A_set q).card ≤ q ^ k := by
        refine (Finset.card_filter_le _ _).trans_eq ?_
        simp [Fintype.card_piFinset, Int.card_Ico]
      exact (by exact_mod_cast h1 : ((A_set q).card : ℝ) ≤ (q : ℝ) ^ k).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hqR k)
    have hQ_card : (Q_set.card : ℝ) ≤ R := by
      have h1 : Q_set.card ≤ ⌊R⌋₊ := by dsimp [Q_set]; rw [Nat.card_Icc]; omega
      exact (by exact_mod_cast h1 : (Q_set.card : ℝ) ≤ (⌊R⌋₊ : ℝ)).trans (Nat.floor_le hR_pos.le)
    have hR_pow : R ^ (4 * t + 2 * k + 1) ≤ (N : ℝ) ^ (2 * (t : ℝ)) := by
      have ht_ge : 2 * k + 2 ≤ 2 * t := by
        rcases eq_or_lt_of_le hk with rfl | hk2
        · omega
        · have : 2 * (k + 1) ≤ k * (k + 1) := Nat.mul_le_mul_right (k + 1) hk2
          omega
      have hexp_nat : 4 * t + 2 * k + 1 ≤ 16 * t := by omega
      have hexp_real : ((4 * t + 2 * k + 1 : ℕ) : ℝ) ≤ 16 * (t : ℝ) := by
        exact_mod_cast hexp_nat
      have hexp : (((4 * t + 2 * k + 1 : ℕ) : ℝ) / 8) ≤ 2 * (t : ℝ) := by linarith
      calc R ^ (4 * t + 2 * k + 1)
          = ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ ((4 * t + 2 * k + 1 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
        _ = (N : ℝ) ^ (((4 * t + 2 * k + 1 : ℕ) : ℝ) / 8) := by
            rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
        _ ≤ (N : ℝ) ^ (2 * (t : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
    have hterm_const :
        (∑ q ∈ Q_set, ∑ _a ∈ A_set q,
          (2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k * C_em ^ (2 * t) * R ^ (4 * t) *
            (2 * R) ^ k * (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2))) ≤
          R * R ^ k * ((2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k * C_em ^ (2 * t) * R ^ (4 * t) *
            (2 * R) ^ k * (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2))) := by
      have hinner : ∀ q ∈ Q_set,
          (∑ _a ∈ A_set q,
            (2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k * C_em ^ (2 * t) * R ^ (4 * t) *
              (2 * R) ^ k * (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2))) ≤
            R ^ k * ((2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k * C_em ^ (2 * t) * R ^ (4 * t) *
              (2 * R) ^ k * (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2))) := fun q hq ↦ by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hA_card q hq) (by positivity)
      calc (∑ q ∈ Q_set, ∑ _a ∈ A_set q, _)
          ≤ ∑ _q ∈ Q_set, R ^ k * ((2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k * C_em ^ (2 * t) *
              R ^ (4 * t) * (2 * R) ^ k * (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2))) :=
            Finset.sum_le_sum hinner
        _ = (Q_set.card : ℝ) * (R ^ k * ((2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k *
              C_em ^ (2 * t) * R ^ (4 * t) * (2 * R) ^ k *
              (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ R * R ^ k * ((2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k * C_em ^ (2 * t) * R ^ (4 * t) *
              (2 * R) ^ k * (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2))) := by
            rw [mul_assoc R (R ^ k)]
            exact mul_le_mul_of_nonneg_right hQ_card (by positivity)
    calc (∑ q ∈ Q_set, ∑ _a ∈ A_set q, _)
        ≤ C_err * R ^ (4 * t + 2 * k + 1) * (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2)) := by
          refine hterm_const.trans_eq ?_
          dsimp [C_err]
          rw [mul_pow (2 : ℝ) R k, show (6 : ℝ) ^ k = (3 : ℝ) ^ k * (2 : ℝ) ^ k by
            rw [← mul_pow]; norm_num]
          have hR_comb : R * R ^ k * (R ^ (4 * t) * R ^ k) = R ^ (4 * t + 2 * k + 1) := by
            rw [show 4 * t + 2 * k + 1 = 1 + k + (4 * t + k) by omega, pow_add, pow_add, pow_add,
              pow_one]
          rw [← hR_comb]
          ring
      _ ≤ C_err * (N : ℝ) ^ (2 * (t : ℝ)) * (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2)) := by
          gcongr
      _ = C_err * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos, sub_eq_add_neg]
  calc ∫ α in majorBoxUnion k N R, f α
      ≤ ∑ q ∈ Q_set, ∑ a ∈ A_set q, ∫ α in majorBox k N q a R, f α := hU_sub
    _ ≤ ∑ q ∈ Q_set, ∑ a ∈ A_set q,
          ((2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k *
              ((q : ℝ) ^ (2 * t))⁻¹ * ‖completePolySum k q a‖ ^ (2 * t) *
                (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) * I₀ +
            (2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k * C_em ^ (2 * t) * R ^ (4 * t) *
              (2 * R) ^ k * (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2))) :=
        Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun a ha ↦ hbox_le q hq a ha
    _ = (∑ q ∈ Q_set, ∑ a ∈ A_set q,
          (2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k *
            ((q : ℝ) ^ (2 * t))⁻¹ * ‖completePolySum k q a‖ ^ (2 * t) *
              (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) * I₀) +
        (∑ q ∈ Q_set, ∑ _a ∈ A_set q,
          (2 : ℝ) ^ (2 * t - 1) * (3 : ℝ) ^ k * C_em ^ (2 * t) * R ^ (4 * t) *
            (2 * R) ^ k * (N : ℝ) ^ (-(((k * (k + 1) : ℕ) : ℝ) / 2))) := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ C_main * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) +
          C_err * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) :=
        add_le_add hmain_sum herr_sum
    _ ≤ C * (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) := by
        have : 0 ≤ (N : ℝ) ^ (2 * (t : ℝ) - ((k * (k + 1) : ℕ) : ℝ) / 2) := by positivity
        dsimp [C]
        nlinarith

end Papers.arxiv_2107_14536
