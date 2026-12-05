module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fufa Beyene, Roberto Mantaci, "Merging-Free
   Partitions and Run-Sorted Permutations", arXiv:2101.07081, https://arxiv.org/abs/2101.07081.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2101_07081.Basic
public import Papers.arxiv_2101_07081.JointDistribution
public import Papers.arxiv_2101_07081.RunDistribution
import PaperLib.Combinatorics.Enumerative.RestrictedGrowth
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_07081.BlockRotation
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Exponential Generating Functions and Shifted Dobiński Formula

Formalizes the generating function results of Section 4.2 of `arXiv:2101.07081v2`: trivariate EGF
PDE and closed form for `a_{n,k,r}` (with compiling counterexample to the missing-`z` exponent in
Eq. (5) and the repaired PDE solution), bivariate EGF specialization for `r_{n,k}`, univariate EGF
for `r_n`, and the shifted Dobiński formula `a_n = (1/e) ∑_{m≥0} m^{n-1} / m!`.

## Main declarations

* `Papers.arxiv_2101_07081.jointRunRlMinEGF`, `Papers.arxiv_2101_07081.jointExpArg`,
  `Papers.arxiv_2101_07081.jointExpArg_eq_expanded`,
  `Papers.arxiv_2101_07081.jointRunRlMinEGF_pderiv_ne_unrepaired`, and
  `Papers.arxiv_2101_07081.jointRunRlMinEGF_pderiv_x`: trivariate EGF, counterexample to the
  unrepaired exponent in Eq. (5), and repaired closed form.
* `Papers.arxiv_2101_07081.runDistEGF` and
  `Papers.arxiv_2101_07081.runDistEGF_pderiv_x`: bivariate EGF specialization `z = 1`.
* `Papers.arxiv_2101_07081.runSortedEGF` and
  `Papers.arxiv_2101_07081.derivative_runSortedEGF`: univariate EGF `A'(x) = exp(exp x - 1)`.
* `Papers.arxiv_2101_07081.summable_dobinski_runSorted` and
  `Papers.arxiv_2101_07081.card_runSorted_eq_dobinski`: Dobiński formula for `a_n`.

## Source correspondence

* Section 4.2 (`MFPRSP.tex`, lines 368–439, `arXiv:2101.07081v2`): Theorem 33
  (``), Eq. (5) (``), and Corollaries 34, 35
  (``), and 36.

## Formalization notes

* `MFPRSP.tex`, lines 372, 415, and 421 (`arXiv:2101.07081v2`): Eq. (5) omits the factor `z` in
  `y e^x`, writing `y z e^{xz + yz(-x-1) + y e^x}` instead of `y z e^{xz + yz(-x-1) + y z e^x}`.
  Formalized in `jointRunRlMinEGF_pderiv_ne_unrepaired` (`y^2 z` coefficient `0 ≠ 1`) and repaired
  in `jointRunRlMinEGF_pderiv_x` (with `jointExpArg_eq_expanded` matching Eq. (5)).
-/

namespace Papers.arxiv_2101_07081

open Finset

public section

/-! ### Private Helpers on `MvPowerSeries` -/

private lemma coeff_X_mul {σ : Type*} (i : σ) (f : MvPowerSeries σ ℚ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X i * f) =
      if 1 ≤ d i then MvPowerSeries.coeff (d - Finsupp.single i 1) f else 0 := by
  classical
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
  have hle : Finsupp.single i 1 ≤ d ↔ 1 ≤ d i := by
    rw [Finsupp.le_def]; refine ⟨fun h => by simpa using h i, fun h j => ?_⟩
    by_cases hj : j = i
    · subst hj; simpa using h
    · simp [hj]
  by_cases h : 1 ≤ d i
  · simp [hle.2 h, h]
  · simp [mt hle.1 h, h]

private lemma coeff_X_zero_x_zero {σ : Type*} {x : σ} (f : MvPowerSeries σ ℚ)
    {d : σ →₀ ℕ} (hd : d x = 0) : MvPowerSeries.coeff d (MvPowerSeries.X x * f) = 0 := by
  rw [coeff_X_mul, ite_eq_right_iff.2 fun h => by omega]

/-! ### Part 1: Trivariate EGF, Eq. (5) Counterexample, and Repaired Closed Form -/

/-- Trivariate exponential generating series
`A(x,y,z) = ∑_{n,k,r ≥ 0} a_{n,k,r} x^n / n! y^k z^r`. -/
noncomputable def jointRunRlMinEGF : MvPowerSeries (Fin 3) ℚ :=
  fun d => (jointRunRlMinCount (d 0) (d 1) (d 2) : ℚ) / ((d 0).factorial : ℚ)

lemma coeff_jointRunRlMinEGF (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d jointRunRlMinEGF =
      (jointRunRlMinCount (d 0) (d 1) (d 2) : ℚ) / ((d 0).factorial : ℚ) := by
  rw [MvPowerSeries.coeff_apply]; rfl

/-- Constant term `A(0,0,0) = a_{0,0,0} = 1` of `jointRunRlMinEGF`. -/
theorem constantCoeff_jointRunRlMinEGF :
    MvPowerSeries.constantCoeff jointRunRlMinEGF = 1 := by
  change MvPowerSeries.coeff 0 jointRunRlMinEGF = 1
  rw [coeff_jointRunRlMinEGF]
  simp [jointRunRlMinCount_zero_zero_zero]

/-- Initial condition `A(0,y,z) = 1` (`d 0 = 0`) for `jointRunRlMinEGF`. -/
theorem coeff_jointRunRlMinEGF_x_zero {d : Fin 3 →₀ ℕ} (hd : d 0 = 0) :
    MvPowerSeries.coeff d jointRunRlMinEGF =
      MvPowerSeries.coeff d (1 : MvPowerSeries (Fin 3) ℚ) := by
  rw [coeff_jointRunRlMinEGF, hd, Nat.factorial_zero, Nat.cast_one, div_one,
    MvPowerSeries.coeff_one]
  by_cases h12 : d 1 = 0 ∧ d 2 = 0
  · have hd0 : d = 0 := by ext i; fin_cases i <;> simp [hd, h12]
    simp [hd0, jointRunRlMinCount_zero_zero_zero]
  · have hd0 : d ≠ 0 := fun h => h12 ⟨by simp [h], by simp [h]⟩
    have hor : d 1 ≠ 0 ∨ d 2 ≠ 0 := not_and_or.1 h12
    simp [hd0, jointRunRlMinCount_zero_eq_zero hor]

/-- Unrepaired exponent `x z + y z (-x - 1) + y e^x` omitting the factor `z` in `y e^x`. -/
noncomputable def unrepairedJointExp : MvPowerSeries (Fin 3) ℚ :=
  MvPowerSeries.X 0 * MvPowerSeries.X 2 +
    MvPowerSeries.X 1 * MvPowerSeries.X 2 * (-MvPowerSeries.X 0 - 1) +
    MvPowerSeries.X 1 * (PowerSeries.exp ℚ).subst (MvPowerSeries.X 0)

lemma hasSubst_unrepairedJointExp : PowerSeries.HasSubst unrepairedJointExp :=
  PowerSeries.HasSubst.of_constantCoeff_zero <| by
    simp [unrepairedJointExp, map_add, map_mul, MvPowerSeries.constantCoeff_X]

/-- Counterexample showing the unrepaired PDE closed form fails (`y^2 z` coefficient `0 ≠ 1`). -/
theorem jointRunRlMinEGF_pderiv_ne_unrepaired :
    MvPowerSeries.pderiv 0 jointRunRlMinEGF ≠
      MvPowerSeries.X 1 * MvPowerSeries.X 2 *
        (PowerSeries.exp ℚ).subst unrepairedJointExp := by
  intro h
  let d₀ : Fin 3 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 2 1
  have hlhs : MvPowerSeries.coeff d₀ (MvPowerSeries.pderiv 0 jointRunRlMinEGF) = 0 := by
    rw [MvPowerSeries.coeff_pderiv, coeff_jointRunRlMinEGF]
    have hd0 : (d₀ + Finsupp.single (0 : Fin 3) (1 : ℕ)) 0 = 1 := by simp [d₀]
    have hd1 : (d₀ + Finsupp.single (0 : Fin 3) (1 : ℕ)) 1 = 2 := by simp [d₀]
    have hd2 : (d₀ + Finsupp.single (0 : Fin 3) (1 : ℕ)) 2 = 1 := by simp [d₀]
    rw [hd0, hd1, hd2, jointRunRlMinCount_eq_zero_of_out_of_bounds le_rfl (Or.inl (by omega))]
    simp
  have hc_unrep : MvPowerSeries.coeff (Finsupp.single (1 : Fin 3) 1) unrepairedJointExp = 1 := by
    simp only [unrepairedJointExp, map_add, coeff_X_mul]
    have h01 : ¬ 1 ≤ (Finsupp.single (1 : Fin 3) 1) 0 := by simp
    have h11 : (1 : ℕ) ≤ (Finsupp.single (1 : Fin 3) 1) 1 := by simp
    have hsub : (Finsupp.single (1 : Fin 3) 1) - Finsupp.single (1 : Fin 3) 1 = 0 := tsub_self _
    have hexp0 : MvPowerSeries.coeff (0 : Fin 3 →₀ ℕ)
        ((PowerSeries.exp ℚ).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ)) = 1 := by
      change MvPowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst (MvPowerSeries.X 0)) = 1
      rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (MvPowerSeries.constantCoeff_X _), PowerSeries.constantCoeff_exp]; rfl
    have hmul2 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 3) 1)
        ((MvPowerSeries.X 1 * MvPowerSeries.X 2 *
          (-MvPowerSeries.X 0 - 1) : MvPowerSeries (Fin 3) ℚ)) = 0 := by
      rw [mul_assoc, coeff_X_mul, ite_eq_left_iff.2 fun h => (h h11).elim, hsub, coeff_X_mul,
        ite_eq_right_iff.2 fun h => by simp at h]
    rw [ite_eq_right_iff.2 fun h => (h01 h).elim, hmul2,
      ite_eq_left_iff.2 fun h => (h h11).elim, hsub, hexp0]; ring
  have hexp_c : MvPowerSeries.coeff (Finsupp.single (1 : Fin 3) 1)
      ((PowerSeries.exp ℚ).subst unrepairedJointExp) = 1 := by
    rw [PowerSeries.coeff_subst_eq_sum_range_degree
      (by simp [unrepairedJointExp, map_add, map_mul, MvPowerSeries.constantCoeff_X]),
      Finsupp.degree_single]
    simp [Finset.sum_range_succ, PowerSeries.coeff_exp, hc_unrep, MvPowerSeries.coeff_one,
      Finsupp.single_ne_zero.2 Nat.one_ne_zero]
  have hrhs : MvPowerSeries.coeff d₀ (MvPowerSeries.X 1 * MvPowerSeries.X 2 *
      (PowerSeries.exp ℚ).subst unrepairedJointExp) = 1 := by
    have heq : d₀ = (Finsupp.single (1 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1) +
        Finsupp.single (1 : Fin 3) 1 := by
      ext i; fin_cases i <;> simp [d₀]
    rw [heq, MvPowerSeries.X_def 1, MvPowerSeries.X_def 2, MvPowerSeries.monomial_mul_monomial,
      one_mul, MvPowerSeries.coeff_add_monomial_mul, one_mul, hexp_c]
  have heq_coeff := congrArg (MvPowerSeries.coeff d₀) h
  rw [hlhs, hrhs] at heq_coeff; norm_num at heq_coeff

/-- Corrected exponent `x z + y z (e^x - x - 1) = x z + y z (-x - 1) + y z e^x`. -/
noncomputable def jointExpArg : MvPowerSeries (Fin 3) ℚ :=
  MvPowerSeries.X 0 * MvPowerSeries.X 2 +
    MvPowerSeries.X 1 * MvPowerSeries.X 2 *
      ((PowerSeries.exp ℚ).subst (MvPowerSeries.X 0) - MvPowerSeries.X 0 - 1)

/-- Expanded form `x z + y z (-x - 1) + y z e^x` of `jointExpArg`, matching the repaired
exponent in Eq. (5) of `MFPRSP.tex`. -/
theorem jointExpArg_eq_expanded :
    jointExpArg =
      MvPowerSeries.X 0 * MvPowerSeries.X 2 +
        MvPowerSeries.X 1 * MvPowerSeries.X 2 * (-MvPowerSeries.X 0 - 1) +
        MvPowerSeries.X 1 * MvPowerSeries.X 2 * (PowerSeries.exp ℚ).subst (MvPowerSeries.X 0) := by
  simp only [jointExpArg]
  ring

lemma hasSubst_jointExpArg : PowerSeries.HasSubst jointExpArg :=
  PowerSeries.HasSubst.of_constantCoeff_zero <| by
    simp [jointExpArg, map_add, map_mul, MvPowerSeries.constantCoeff_X]

private lemma pderiv_zero_exp_X0 {n : ℕ} :
    MvPowerSeries.pderiv (0 : Fin (n + 1))
      ((PowerSeries.exp ℚ).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin (n + 1)) ℚ)) =
      (PowerSeries.exp ℚ).subst (MvPowerSeries.X 0) := by
  rw [PowerSeries.pderiv_subst (PowerSeries.HasSubst.X 0), PowerSeries.derivative_exp,
    MvPowerSeries.pderiv_X_self, mul_one]

private lemma pderiv_one_exp_X0 {n : ℕ} :
    MvPowerSeries.pderiv (1 : Fin (n + 2))
      ((PowerSeries.exp ℚ).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin (n + 2)) ℚ)) = 0 := by
  rw [PowerSeries.pderiv_subst (PowerSeries.HasSubst.X 0),
    MvPowerSeries.pderiv_X_of_ne Fin.zero_ne_one, mul_zero]

private lemma coeff_exp_X0_sub_x_zero {σ : Type*} (x : σ)
    {e : σ →₀ ℕ} (he0 : e x = 0) :
    MvPowerSeries.coeff e
      ((PowerSeries.exp ℚ).subst (MvPowerSeries.X x : MvPowerSeries σ ℚ) -
        MvPowerSeries.X x - 1) = 0 := by
  classical
  simp only [map_sub, PowerSeries.coeff_subst_single x, MvPowerSeries.coeff_X,
    MvPowerSeries.coeff_one]
  by_cases h0 : e = 0
  · subst h0; simp [PowerSeries.coeff_exp, Ne.symm (Finsupp.single_ne_zero.2 Nat.one_ne_zero)]
  · have hne : e ≠ Finsupp.single x (e x) := fun h => h0 (by simpa [he0] using h)
    have hne1 : e ≠ Finsupp.single x 1 := fun h => by
      have := congrArg (fun f : σ →₀ ℕ => f x) h; simp [he0] at this
    simp [hne, hne1, h0]

private lemma coeff_subst_exp_x_zero {σ : Type*} [DecidableEq σ] (x : σ)
    (arg : MvPowerSeries σ ℚ) (harg0 : MvPowerSeries.constantCoeff arg = 0)
    (hx : ∀ e : σ →₀ ℕ, e x = 0 → MvPowerSeries.coeff e arg = 0)
    {d : σ →₀ ℕ} (hd : d x = 0) :
    MvPowerSeries.coeff d ((PowerSeries.exp ℚ).subst arg) = if d = 0 then 1 else 0 := by
  have hpow : ∀ n : ℕ, 1 ≤ n → ∀ e : σ →₀ ℕ, e x = 0 →
      MvPowerSeries.coeff e (arg ^ n) = 0 := fun n hn => by
    induction n with
    | zero => omega
    | succ n ih =>
      intro e he0; rcases Nat.eq_zero_or_pos n with rfl | hn1
      · rw [pow_one]; exact hx e he0
      · rw [pow_succ, MvPowerSeries.coeff_mul]; apply Finset.sum_eq_zero; intro p hp
        have hsum : (p.1 + p.2) x = 0 := (mem_antidiagonal.1 hp).symm ▸ he0
        have hp1 : p.1 x = 0 := by simp at hsum; omega
        rw [ih hn1 p.1 hp1, zero_mul]
  rw [PowerSeries.coeff_subst_eq_sum_range_degree harg0, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_exp, MvPowerSeries.coeff_one]
  · intro n _ hn0; rw [hpow n (Nat.pos_of_ne_zero hn0) d hd, smul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

private lemma joint_pde_unique {H : MvPowerSeries (Fin 3) ℚ}
    (hpde : MvPowerSeries.pderiv 0 H - MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 H +
      (1 - MvPowerSeries.X 2 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2) *
        H = 0)
    (hinit : ∀ d : Fin 3 →₀ ℕ, d 0 = 0 → MvPowerSeries.coeff d H = 0) : H = 0 := by
  ext d; rw [MvPowerSeries.coeff_zero]
  suffices h : ∀ n (e : Fin 3 →₀ ℕ), e 0 = n → MvPowerSeries.coeff e H = 0 from h (d 0) d rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact hinit
    | succ m =>
      intro e he
      let e' : Fin 3 →₀ ℕ := e - Finsupp.single 0 1
      have he'_0 : e' 0 = m := by simp [e', he]
      have he_eq : e = e' + Finsupp.single 0 1 := by
        ext i; fin_cases i <;> simp [e', he]
      have hstep := congrArg (MvPowerSeries.coeff e') hpde
      rw [MvPowerSeries.coeff_zero, map_add, map_sub, MvPowerSeries.coeff_pderiv, ← he_eq, he'_0]
        at hstep
      have h1 : MvPowerSeries.coeff e' (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 H) = 0 := by
        rw [coeff_X_mul]; split_ifs
        · rw [MvPowerSeries.coeff_pderiv, ih m (Nat.lt_succ_self m) _ (by simp [e', he]), zero_mul]
        · rfl
      have h2 : MvPowerSeries.coeff e' ((1 - MvPowerSeries.X 2 -
          MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2) * H) = 0 := by
        simp only [sub_mul, one_mul, map_sub, mul_assoc]
        have ha : MvPowerSeries.coeff e' H = 0 := ih m (Nat.lt_succ_self m) e' he'_0
        have hb : MvPowerSeries.coeff e' (MvPowerSeries.X 2 * H) = 0 := by
          rw [coeff_X_mul]; split_ifs
          · exact ih m (Nat.lt_succ_self m) _ (by simp [e', he])
          · rfl
        have hc : MvPowerSeries.coeff e' (MvPowerSeries.X 0 *
            (MvPowerSeries.X 1 * (MvPowerSeries.X 2 * H))) = 0 := by
          rw [coeff_X_mul]; split_ifs with hm
          · rw [coeff_X_mul]; split_ifs
            · rw [coeff_X_mul]; split_ifs
              · exact ih (m - 1) (by omega) _ (by simp [e', he])
              · rfl
            · rfl
          · rfl
        rw [ha, hb, hc, sub_zero, sub_zero]
      rw [h1, h2, sub_zero, add_zero] at hstep
      have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.1 hstep).resolve_right hne

/-- Repaired PDE closed form for `∂A/∂x` of `jointRunRlMinEGF` with factor `z` in `y z e^x`. -/
theorem jointRunRlMinEGF_pderiv_x :
    MvPowerSeries.pderiv 0 jointRunRlMinEGF =
      MvPowerSeries.X 1 * MvPowerSeries.X 2 * (PowerSeries.exp ℚ).subst jointExpArg := by
  let B := MvPowerSeries.pderiv 0 jointRunRlMinEGF
  let F := MvPowerSeries.X 1 * MvPowerSeries.X 2 * (PowerSeries.exp ℚ).subst jointExpArg
  have hcoeff_B : ∀ d : Fin 3 →₀ ℕ,
      MvPowerSeries.coeff d B =
        (jointRunRlMinCount (d 0 + 1) (d 1) (d 2) : ℚ) / ((d 0).factorial : ℚ) := fun d => by
    dsimp [B]; rw [MvPowerSeries.coeff_pderiv, coeff_jointRunRlMinEGF]
    have hd0 : (d + Finsupp.single (0 : Fin 3) (1 : ℕ)) 0 = d 0 + 1 := by simp
    have hd1 : (d + Finsupp.single (0 : Fin 3) (1 : ℕ)) 1 = d 1 := by simp
    have hd2 : (d + Finsupp.single (0 : Fin 3) (1 : ℕ)) 2 = d 2 := by simp
    rw [hd0, hd1, hd2, Nat.factorial_succ]; push_cast
    have hm1 : ((d 0 : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hm1]
  have hB_pde : MvPowerSeries.pderiv 0 B - MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 B +
      (1 - MvPowerSeries.X 2 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2) *
        B = 0 := by
    ext d; rw [MvPowerSeries.coeff_zero, map_add, map_sub]
    set m := d 0; set k := d 1; set r := d 2
    have h0B : MvPowerSeries.coeff d (MvPowerSeries.pderiv 0 B) =
        (jointRunRlMinCount (m + 2) k r : ℚ) / (m.factorial : ℚ) := by
      rw [MvPowerSeries.coeff_pderiv, hcoeff_B]
      have hd0 : (d + Finsupp.single (0 : Fin 3) (1 : ℕ)) 0 = m + 1 := by simp [m]
      have hd1 : (d + Finsupp.single (0 : Fin 3) (1 : ℕ)) 1 = k := by simp [k]
      have hd2 : (d + Finsupp.single (0 : Fin 3) (1 : ℕ)) 2 = r := by simp [r]
      rw [hd0, hd1, hd2, Nat.factorial_succ]; push_cast
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      dsimp only [m]
      field_simp [hm1]
    have h1B : MvPowerSeries.coeff d (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 B) =
        (k : ℚ) * (jointRunRlMinCount (m + 1) k r : ℚ) / (m.factorial : ℚ) := by
      rw [coeff_X_mul]; split_ifs with hk1
      · rw [MvPowerSeries.coeff_pderiv, hcoeff_B]
        have hd0 : (d - Finsupp.single (1 : Fin 3) (1 : ℕ) +
            Finsupp.single (1 : Fin 3) (1 : ℕ)) 0 = m := by simp [m]
        have hd1 : (d - Finsupp.single (1 : Fin 3) (1 : ℕ) +
            Finsupp.single (1 : Fin 3) (1 : ℕ)) 1 = k := by simp [k]; omega
        have hd2 : (d - Finsupp.single (1 : Fin 3) (1 : ℕ) +
            Finsupp.single (1 : Fin 3) (1 : ℕ)) 2 = r := by simp [r]
        have h1e : (d - Finsupp.single (1 : Fin 3) (1 : ℕ)) 1 = k - 1 := by simp [k]
        rw [hd0, hd1, hd2, h1e, Nat.cast_sub (show 1 ≤ k from hk1)]; ring
      · have hk0 : k = 0 := by omega
        rw [hk0, jointRunRlMinCount_eq_zero_of_out_of_bounds (Nat.succ_pos m)
          (Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)]; simp
    have hrest : MvPowerSeries.coeff d ((1 - MvPowerSeries.X 2 -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2) * B) =
        ((jointRunRlMinCount (m + 1) k r : ℚ) -
          (if 1 ≤ r then (jointRunRlMinCount (m + 1) k (r - 1) : ℚ) else 0) -
          (if 1 ≤ m ∧ 1 ≤ k ∧ 1 ≤ r then (m : ℚ) *
            (jointRunRlMinCount m (k - 1) (r - 1) : ℚ) else 0)) / (m.factorial : ℚ) := by
      simp only [sub_mul, one_mul, map_sub, mul_assoc, hcoeff_B]
      have hX2 : MvPowerSeries.coeff d (MvPowerSeries.X 2 * B) =
          if 1 ≤ r then (jointRunRlMinCount (m + 1) k (r - 1) : ℚ) / (m.factorial : ℚ) else 0 := by
        rw [coeff_X_mul]; split_ifs with hr1
        · rw [hcoeff_B]
          have h0 : (d - Finsupp.single (2 : Fin 3) (1 : ℕ)) 0 = m := by simp [m]
          have h1 : (d - Finsupp.single (2 : Fin 3) (1 : ℕ)) 1 = k := by simp [k]
          have h2 : (d - Finsupp.single (2 : Fin 3) (1 : ℕ)) 2 = r - 1 := by simp [r]
          rw [h0, h1, h2]
        · rfl
      have hX012 : MvPowerSeries.coeff d (MvPowerSeries.X 0 *
          (MvPowerSeries.X 1 * (MvPowerSeries.X 2 * B))) =
          if 1 ≤ m ∧ 1 ≤ k ∧ 1 ≤ r then
            (m : ℚ) * (jointRunRlMinCount m (k - 1) (r - 1) : ℚ) / (m.factorial : ℚ) else 0 := by
        by_cases hmkr : 1 ≤ m ∧ 1 ≤ k ∧ 1 ≤ r
        · rw [ite_eq_left_iff.2 fun h => (h hmkr).elim]
          have hm1 : 1 ≤ d 0 := hmkr.1
          have hsub1 : (d - Finsupp.single (0 : Fin 3) (1 : ℕ)) 1 = d 1 := by simp
          have hk1 : 1 ≤ (d - Finsupp.single (0 : Fin 3) (1 : ℕ)) 1 := hsub1.symm ▸ hmkr.2.1
          have hsub2 : (d - Finsupp.single (0 : Fin 3) (1 : ℕ) -
              Finsupp.single (1 : Fin 3) (1 : ℕ)) 2 = d 2 := by simp
          have hr1 : 1 ≤ (d - Finsupp.single (0 : Fin 3) (1 : ℕ) -
              Finsupp.single (1 : Fin 3) (1 : ℕ)) 2 := hsub2.symm ▸ hmkr.2.2
          rw [coeff_X_mul, ite_eq_left_iff.2 fun h => (h hm1).elim,
            coeff_X_mul, ite_eq_left_iff.2 fun h => (h hk1).elim,
            coeff_X_mul, ite_eq_left_iff.2 fun h => (h hr1).elim, hcoeff_B]
          have h0 : (d - Finsupp.single (0 : Fin 3) (1 : ℕ) - Finsupp.single (1 : Fin 3) (1 : ℕ) -
              Finsupp.single (2 : Fin 3) (1 : ℕ)) 0 + 1 = m := by simp [m]; omega
          have h0' : (d - Finsupp.single (0 : Fin 3) (1 : ℕ) - Finsupp.single (1 : Fin 3) (1 : ℕ) -
              Finsupp.single (2 : Fin 3) (1 : ℕ)) 0 = m - 1 := by simp [m]
          have h1 : (d - Finsupp.single (0 : Fin 3) (1 : ℕ) - Finsupp.single (1 : Fin 3) (1 : ℕ) -
              Finsupp.single (2 : Fin 3) (1 : ℕ)) 1 = k - 1 := by simp [k]
          have h2 : (d - Finsupp.single (0 : Fin 3) (1 : ℕ) - Finsupp.single (1 : Fin 3) (1 : ℕ) -
              Finsupp.single (2 : Fin 3) (1 : ℕ)) 2 = r - 1 := by simp [r]
          rw [h0, h1, h2, h0']
          have hfac : m.factorial = m * (m - 1).factorial :=
            (Nat.mul_factorial_pred (by omega)).symm
          rw [hfac]; push_cast
          have hm0 : (m : ℚ) ≠ 0 := by positivity
          have hf0 : ((m - 1).factorial : ℚ) ≠ 0 := by positivity
          field_simp [hm0, hf0]
        · rw [ite_eq_right_iff.2 fun h => (hmkr h).elim, coeff_X_mul]; split_ifs with hm1
          · rw [coeff_X_mul]; split_ifs with hk1
            · rw [coeff_X_mul]; split_ifs with hr1
              · exfalso; apply hmkr; refine ⟨hm1, ?_, ?_⟩
                · have hsub1 : (d - Finsupp.single (0 : Fin 3) (1 : ℕ)) 1 = d 1 := by simp
                  dsimp only [k]; exact hsub1 ▸ hk1
                · have hsub2 : (d - Finsupp.single (0 : Fin 3) (1 : ℕ) -
                      Finsupp.single (1 : Fin 3) (1 : ℕ)) 2 = d 2 := by simp
                  dsimp only [r]; exact hsub2 ▸ hr1
              · rfl
            · rfl
          · rfl
      rw [hX2, hX012]; split_ifs <;> ring
    rw [h0B, h1B, hrest]
    by_cases hk0 : k = 0
    · rw [hk0]
      have z1 : jointRunRlMinCount (m + 2) 0 r = 0 :=
        jointRunRlMinCount_eq_zero_of_out_of_bounds (by omega)
          (Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)
      have z2 : jointRunRlMinCount (m + 1) 0 r = 0 :=
        jointRunRlMinCount_eq_zero_of_out_of_bounds (by omega)
          (Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)
      have z3 : jointRunRlMinCount (m + 1) 0 (r - 1) = 0 :=
        jointRunRlMinCount_eq_zero_of_out_of_bounds (by omega)
          (Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)
      simp [z1, z2, z3]
    · by_cases hr0 : r = 0
      · rw [hr0]
        have z1 : jointRunRlMinCount (m + 2) k 0 = 0 :=
          jointRunRlMinCount_eq_zero_of_out_of_bounds (by omega)
            (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)
        have z2 : jointRunRlMinCount (m + 1) k 0 = 0 :=
          jointRunRlMinCount_eq_zero_of_out_of_bounds (by omega)
            (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)
        simp [z1, z2]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hrec := jointRunRlMinCount_recurrence (n := m + 2) (by omega) hk1 hr1
        simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 from rfl] at hrec
        have hrecQ : (jointRunRlMinCount (m + 2) k r : ℚ) =
            (jointRunRlMinCount (m + 1) k (r - 1) : ℚ) +
              ((k : ℚ) - 1) * (jointRunRlMinCount (m + 1) k r : ℚ) +
              (m : ℚ) * (jointRunRlMinCount m (k - 1) (r - 1) : ℚ) := by
          have := congrArg (Nat.cast (R := ℚ)) hrec
          push_cast [Nat.cast_sub hk1] at this; exact this
        rw [ite_eq_left_iff.2 fun h => (h hr1).elim]; by_cases hm1 : 1 ≤ m
        · rw [ite_eq_left_iff.2 fun h => (h ⟨hm1, hk1, hr1⟩).elim, hrecQ]; ring
        · have hm0 : m = 0 := by omega
          rw [ite_eq_right_iff.2 fun h => by omega, hrecQ, hm0]; simp; ring
  have hF_pde : MvPowerSeries.pderiv 0 F - MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 F +
      (1 - MvPowerSeries.X 2 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2) *
        F = 0 := by
    let E := (PowerSeries.exp ℚ).subst jointExpArg
    let ex := (PowerSeries.exp ℚ).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ)
    have hpd0_arg : MvPowerSeries.pderiv 0 jointExpArg =
        MvPowerSeries.X 2 + MvPowerSeries.X 1 * MvPowerSeries.X 2 * (ex - 1) := by
      dsimp only [ex]
      simp only [jointExpArg, map_add, map_sub, Derivation.leibniz, smul_eq_mul,
        MvPowerSeries.pderiv_X_self,
        MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
        MvPowerSeries.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
        pderiv_zero_exp_X0, MvPowerSeries.pderiv_one]
      ring
    have hpd1_arg : MvPowerSeries.pderiv 1 jointExpArg =
        MvPowerSeries.X 2 * (ex - MvPowerSeries.X 0 - 1) := by
      dsimp only [ex]
      simp only [jointExpArg, map_add, map_sub, Derivation.leibniz, smul_eq_mul,
        MvPowerSeries.pderiv_X_self,
        MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
        MvPowerSeries.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
        pderiv_one_exp_X0, MvPowerSeries.pderiv_one]
      ring
    have hpd0_E : MvPowerSeries.pderiv 0 E =
        E * (MvPowerSeries.X 2 + MvPowerSeries.X 1 * MvPowerSeries.X 2 * (ex - 1)) := by
      dsimp [E]; rw [PowerSeries.pderiv_subst hasSubst_jointExpArg, PowerSeries.derivative_exp,
        hpd0_arg]
    have hpd1_E : MvPowerSeries.pderiv 1 E =
        E * (MvPowerSeries.X 2 * (ex - MvPowerSeries.X 0 - 1)) := by
      dsimp [E]; rw [PowerSeries.pderiv_subst hasSubst_jointExpArg, PowerSeries.derivative_exp,
        hpd1_arg]
    have hpd0_F : MvPowerSeries.pderiv 0 F =
        MvPowerSeries.X 1 * MvPowerSeries.X 2 * MvPowerSeries.pderiv 0 E := by
      dsimp [F]; simp only [Derivation.leibniz, smul_eq_mul,
        MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
        MvPowerSeries.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      ring
    have hpd1_F : MvPowerSeries.pderiv 1 F =
        MvPowerSeries.X 2 * E +
          MvPowerSeries.X 1 * MvPowerSeries.X 2 * MvPowerSeries.pderiv 1 E := by
      dsimp [F]; simp only [Derivation.leibniz, smul_eq_mul, MvPowerSeries.pderiv_X_self,
        MvPowerSeries.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      ring
    rw [hpd0_F, hpd1_F, hpd0_E, hpd1_E]; dsimp [F]; ring
  have hinit : ∀ d : Fin 3 →₀ ℕ, d 0 = 0 → MvPowerSeries.coeff d (B - F) = 0 := fun d hd => by
    rw [map_sub, hcoeff_B, hd, zero_add, Nat.factorial_zero, Nat.cast_one, div_one]
    have hcF : MvPowerSeries.coeff d F =
        if d 1 = 1 ∧ d 2 = 1 then 1 else 0 := by
      dsimp [F]; by_cases h12 : d 1 = 1 ∧ d 2 = 1
      · rw [ite_eq_left_iff.2 fun h => (h h12).elim]
        have h1d : 1 ≤ d 1 := by omega
        have h2d : 1 ≤ (d - Finsupp.single (1 : Fin 3) (1 : ℕ)) 2 := by simp [h12.2]
        rw [mul_assoc, coeff_X_mul, ite_eq_left_iff.2 fun h => (h h1d).elim,
          coeff_X_mul, ite_eq_left_iff.2 fun h => (h h2d).elim,
          coeff_subst_exp_x_zero 0 jointExpArg
            (by simp [jointExpArg, map_add, map_mul, MvPowerSeries.constantCoeff_X])
            (fun e he0 => by
              simp only [jointExpArg, map_add]
              rw [coeff_X_zero_x_zero _ he0, mul_assoc, coeff_X_mul]
              split_ifs
              · rw [coeff_X_mul]; split_ifs
                · rw [coeff_exp_X0_sub_x_zero 0 (by simp [he0]), zero_add]
                · simp
              · simp) (by simp [hd])]
        have hsub0 : d - Finsupp.single (1 : Fin 3) (1 : ℕ) -
            Finsupp.single (2 : Fin 3) (1 : ℕ) = 0 := by
          ext i; fin_cases i <;> simp [hd, h12]
        rw [ite_eq_left_iff.2 fun h => (h hsub0).elim]
      · rw [ite_eq_right_iff.2 fun h => (h12 h).elim, mul_assoc, coeff_X_mul]
        split_ifs with h1d
        · rw [coeff_X_mul]; split_ifs with h2d
          · rw [coeff_subst_exp_x_zero 0 jointExpArg
              (by simp [jointExpArg, map_add, map_mul, MvPowerSeries.constantCoeff_X])
              (fun e he0 => by
                simp only [jointExpArg, map_add]
                rw [coeff_X_zero_x_zero _ he0, mul_assoc, coeff_X_mul]
                split_ifs
                · rw [coeff_X_mul]; split_ifs
                  · rw [coeff_exp_X0_sub_x_zero 0 (by simp [he0]), zero_add]
                  · simp
                · simp) (by simp [hd])]
            have hne0 : d - Finsupp.single (1 : Fin 3) (1 : ℕ) -
                Finsupp.single (2 : Fin 3) (1 : ℕ) ≠ 0 := fun h => h12 ⟨by
              have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp at this
              have := h1d; omega, by
              have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h; simp at this
              have := h2d; simp at this; omega⟩
            rw [ite_eq_right_iff.2 fun h => (hne0 h).elim]
          · rfl
        · rfl
    rw [hcF]; split_ifs with h12
    · rw [h12.1, h12.2, jointRunRlMinCount_one_one_one]; simp
    · have h0 : jointRunRlMinCount 1 (d 1) (d 2) = 0 := by
        by_cases h1 : d 1 = 0
        · exact jointRunRlMinCount_eq_zero_of_out_of_bounds le_rfl
            (Or.inr <| Or.inr <| Or.inr <| Or.inl h1)
        · by_cases h1gt : 1 < d 1
          · exact jointRunRlMinCount_eq_zero_of_out_of_bounds le_rfl (Or.inl (by omega))
          · have hd1 : d 1 = 1 := by omega
            have hd2 : d 2 ≠ 1 := fun h => h12 ⟨hd1, h⟩
            by_cases h20 : d 2 = 0
            · exact jointRunRlMinCount_eq_zero_of_out_of_bounds le_rfl
                (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h20)
            · exact jointRunRlMinCount_eq_zero_of_out_of_bounds le_rfl
                (Or.inr <| Or.inl (by omega))
      rw [h0]; simp
  have hpde_sub : MvPowerSeries.pderiv 0 (B - F) -
      MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (B - F) +
      (1 - MvPowerSeries.X 2 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2) *
        (B - F) = 0 := by
    simp only [map_sub, mul_sub]
    calc (MvPowerSeries.pderiv 0 B - MvPowerSeries.pderiv 0 F) -
            (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 B -
              MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 F) +
            ((1 - MvPowerSeries.X 2 -
                MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2) * B -
              (1 - MvPowerSeries.X 2 -
                MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2) * F)
        = (MvPowerSeries.pderiv 0 B - MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 B +
            (1 - MvPowerSeries.X 2 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2) *
              B) -
          (MvPowerSeries.pderiv 0 F - MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 F +
            (1 - MvPowerSeries.X 2 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2) *
              F) := by ring
      _ = 0 := by rw [hB_pde, hF_pde, sub_zero]
  exact sub_eq_zero.1 (joint_pde_unique hpde_sub hinit)

/-- Initial condition `(∂A/∂x)|_{x=0} = y z` (`d 0 = 0`) for `jointRunRlMinEGF`. -/
theorem coeff_pderiv_jointRunRlMinEGF_x_zero {d : Fin 3 →₀ ℕ} (hd : d 0 = 0) :
    MvPowerSeries.coeff d (MvPowerSeries.pderiv 0 jointRunRlMinEGF) =
      MvPowerSeries.coeff d (MvPowerSeries.X 1 * MvPowerSeries.X 2) := by
  rw [MvPowerSeries.coeff_pderiv, coeff_jointRunRlMinEGF]
  have hd0 : (d + Finsupp.single (0 : Fin 3) (1 : ℕ)) 0 = 1 := by simp [hd]
  have hd1 : (d + Finsupp.single (0 : Fin 3) (1 : ℕ)) 1 = d 1 := by simp
  have hd2 : (d + Finsupp.single (0 : Fin 3) (1 : ℕ)) 2 = d 2 := by simp
  rw [hd0, hd1, hd2, hd, Nat.factorial_one, Nat.cast_one, Nat.cast_zero, zero_add, div_one,
    mul_one]
  have hX12 : MvPowerSeries.coeff d (MvPowerSeries.X 1 * MvPowerSeries.X 2 :
      MvPowerSeries (Fin 3) ℚ) = if d 1 = 1 ∧ d 2 = 1 then 1 else 0 := by
    rw [MvPowerSeries.X_def 1, MvPowerSeries.X_def 2, MvPowerSeries.monomial_mul_monomial,
      one_mul, MvPowerSeries.coeff_monomial]
    by_cases h12 : d 1 = 1 ∧ d 2 = 1
    · have heq : d = Finsupp.single (1 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1 := by
        ext i; fin_cases i <;> simp [hd, h12]
      simp [heq]
    · have hne : d ≠ Finsupp.single (1 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1 := fun h =>
        h12 ⟨by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) h,
             by simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 2) h⟩
      simp [h12, hne]
  rw [hX12]; split_ifs with h12
  · rw [h12.1, h12.2, jointRunRlMinCount_one_one_one]; simp
  · have h0 : jointRunRlMinCount 1 (d 1) (d 2) = 0 := by
      by_cases h1 : d 1 = 0
      · exact jointRunRlMinCount_eq_zero_of_out_of_bounds le_rfl
          (Or.inr <| Or.inr <| Or.inr <| Or.inl h1)
      · by_cases h1gt : 1 < d 1
        · exact jointRunRlMinCount_eq_zero_of_out_of_bounds le_rfl (Or.inl (by omega))
        · have hd1' : d 1 = 1 := by omega
          have hd2' : d 2 ≠ 1 := fun h => h12 ⟨hd1', h⟩
          by_cases h20 : d 2 = 0
          · exact jointRunRlMinCount_eq_zero_of_out_of_bounds le_rfl
              (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h20)
          · exact jointRunRlMinCount_eq_zero_of_out_of_bounds le_rfl
              (Or.inr <| Or.inl (by omega))
    rw [h0]; simp

/-! ### Part 2: Corollaries 34, 35, and 36 -/

/-- Bivariate exponential generating series `A(x,y) = ∑_{n,k ≥ 1} r_{n,k} x^n / n! y^k`. -/
noncomputable def runDistEGF : MvPowerSeries (Fin 2) ℚ :=
  fun d => if 1 ≤ d 0 ∧ 1 ≤ d 1 then (runSortedCount (d 0) (d 1) : ℚ) / ((d 0).factorial : ℚ)
    else 0

lemma coeff_runDistEGF (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d runDistEGF =
      if 1 ≤ d 0 ∧ 1 ≤ d 1 then (runSortedCount (d 0) (d 1) : ℚ) / ((d 0).factorial : ℚ)
      else 0 := by
  rw [MvPowerSeries.coeff_apply]; rfl

/-- Initial condition `A(0,y) = 0` (`d 0 = 0`) for `runDistEGF`. -/
theorem coeff_runDistEGF_x_zero {d : Fin 2 →₀ ℕ} (hd : d 0 = 0) :
    MvPowerSeries.coeff d runDistEGF = 0 := by
  rw [coeff_runDistEGF, ite_eq_right_iff.2 fun h => by omega]

/-- Specialization `z = 1` linking coefficients of `runDistEGF` to `jointRunRlMinEGF`. -/
theorem coeff_runDistEGF_eq_sum (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d runDistEGF =
      if 1 ≤ d 0 ∧ 1 ≤ d 1 then
        ∑ r ∈ range (d 0 + 1), MvPowerSeries.coeff
          (Finsupp.single (0 : Fin 3) (d 0) + Finsupp.single (1 : Fin 3) (d 1) +
            Finsupp.single (2 : Fin 3) r) jointRunRlMinEGF
      else 0 := by
  rw [coeff_runDistEGF]; split_ifs with hd
  · simp_rw [coeff_jointRunRlMinEGF]
    have h0 : ∀ r : ℕ, (Finsupp.single (0 : Fin 3) (d 0) + Finsupp.single (1 : Fin 3) (d 1) +
        Finsupp.single (2 : Fin 3) r) 0 = d 0 := fun _ => by simp
    have h1 : ∀ r : ℕ, (Finsupp.single (0 : Fin 3) (d 0) + Finsupp.single (1 : Fin 3) (d 1) +
        Finsupp.single (2 : Fin 3) r) 1 = d 1 := fun _ => by simp
    have h2 : ∀ r : ℕ, (Finsupp.single (0 : Fin 3) (d 0) + Finsupp.single (1 : Fin 3) (d 1) +
        Finsupp.single (2 : Fin 3) r) 2 = r := fun _ => by simp
    simp_rw [h0, h1, h2, ← Finset.sum_div, ← Nat.cast_sum, sum_jointRunRlMinCount_rlMin]
  · rfl

/-- Exponent `x + y (e^x - x - 1) = x + y (-x - 1) + y e^x` in the `z = 1` specialization. -/
noncomputable def runDistExpArg : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.X 0 + MvPowerSeries.X 1 *
    ((PowerSeries.exp ℚ).subst (MvPowerSeries.X 0) - MvPowerSeries.X 0 - 1)

lemma hasSubst_runDistExpArg : PowerSeries.HasSubst runDistExpArg :=
  PowerSeries.HasSubst.of_constantCoeff_zero <| by
    simp [runDistExpArg, map_add, map_mul, MvPowerSeries.constantCoeff_X]

private lemma dist_pde_unique {H : MvPowerSeries (Fin 2) ℚ}
    (hpde : MvPowerSeries.pderiv 0 H - MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 H -
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * H = 0)
    (hinit : ∀ d : Fin 2 →₀ ℕ, d 0 = 0 → MvPowerSeries.coeff d H = 0) : H = 0 := by
  ext d; rw [MvPowerSeries.coeff_zero]
  suffices h : ∀ n (e : Fin 2 →₀ ℕ), e 0 = n → MvPowerSeries.coeff e H = 0 from h (d 0) d rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact hinit
    | succ m =>
      intro e he
      let e' : Fin 2 →₀ ℕ := e - Finsupp.single 0 1
      have he'_0 : e' 0 = m := by simp [e', he]
      have he_eq : e = e' + Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [e', he]
      have hstep := congrArg (MvPowerSeries.coeff e') hpde
      rw [MvPowerSeries.coeff_zero, map_sub, map_sub, MvPowerSeries.coeff_pderiv, ← he_eq, he'_0]
        at hstep
      have h1 : MvPowerSeries.coeff e' (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 H) = 0 := by
        rw [coeff_X_mul]; split_ifs
        · rw [MvPowerSeries.coeff_pderiv, ih m (Nat.lt_succ_self m) _ (by simp [e', he]), zero_mul]
        · rfl
      have h2 : MvPowerSeries.coeff e' (MvPowerSeries.X 0 * MvPowerSeries.X 1 * H) = 0 := by
        rw [mul_assoc, coeff_X_mul]; split_ifs with hm
        · rw [coeff_X_mul]; split_ifs
          · exact ih (m - 1) (by omega) _ (by simp [e', he])
          · rfl
        · rfl
      rw [h1, h2, sub_zero, sub_zero] at hstep
      have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.1 hstep).resolve_right hne

/-- Closed form for `∂A/∂x` of `A(x,y) = ∑_{n,k ≥ 1} r_{n,k} x^n / n! y^k` (`runDistEGF`). -/
theorem runDistEGF_pderiv_x :
    MvPowerSeries.pderiv 0 runDistEGF =
      MvPowerSeries.X 1 * (PowerSeries.exp ℚ).subst runDistExpArg := by
  let B := MvPowerSeries.pderiv 0 runDistEGF
  let F := MvPowerSeries.X 1 * (PowerSeries.exp ℚ).subst runDistExpArg
  have hcoeff_B : ∀ d : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff d B =
        (runSortedCount (d 0 + 1) (d 1) : ℚ) / ((d 0).factorial : ℚ) := fun d => by
    dsimp [B]; rw [MvPowerSeries.coeff_pderiv, coeff_runDistEGF]
    have hd0 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = d 0 + 1 := by simp
    have hd1 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = d 1 := by simp
    rw [hd0, hd1]; by_cases h1 : 1 ≤ d 1
    · rw [ite_eq_left_iff.2 fun h => (h ⟨Nat.succ_pos _, h1⟩).elim, Nat.factorial_succ]; push_cast
      have hm1 : ((d 0 : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hm1]
    · have hk0 : d 1 = 0 := by omega
      rw [ite_eq_right_iff.2 fun h => by omega, hk0,
        runSortedCount_eq_zero_of_runCount_zero (Nat.succ_pos _)]
      simp
  have hB_pde : MvPowerSeries.pderiv 0 B - MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 B -
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * B = 0 := by
    ext d; rw [MvPowerSeries.coeff_zero, map_sub, map_sub]
    set m := d 0; set k := d 1
    have h0B : MvPowerSeries.coeff d (MvPowerSeries.pderiv 0 B) =
        (runSortedCount (m + 2) k : ℚ) / (m.factorial : ℚ) := by
      rw [MvPowerSeries.coeff_pderiv, hcoeff_B]
      have hd0 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = m + 1 := by simp [m]
      have hd1 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = k := by simp [k]
      rw [hd0, hd1, Nat.factorial_succ]; push_cast
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      dsimp only [m]
      field_simp [hm1]
    have h1B : MvPowerSeries.coeff d (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 B) =
        (k : ℚ) * (runSortedCount (m + 1) k : ℚ) / (m.factorial : ℚ) := by
      rw [coeff_X_mul]; split_ifs with hk1
      · rw [MvPowerSeries.coeff_pderiv, hcoeff_B]
        have hd0 : (d - Finsupp.single (1 : Fin 2) (1 : ℕ) +
            Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = m := by simp [m]
        have hd1 : (d - Finsupp.single (1 : Fin 2) (1 : ℕ) +
            Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = k := by simp [k]; omega
        have h1e : (d - Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = k - 1 := by simp [k]
        rw [hd0, hd1, h1e, Nat.cast_sub (show 1 ≤ k from hk1)]; ring
      · have hk0 : k = 0 := by omega
        rw [hk0, runSortedCount_eq_zero_of_runCount_zero (Nat.succ_pos _)]; simp
    have hX01B : MvPowerSeries.coeff d (MvPowerSeries.X 0 * MvPowerSeries.X 1 * B) =
        if 1 ≤ m ∧ 1 ≤ k then
          (m : ℚ) * (runSortedCount m (k - 1) : ℚ) / (m.factorial : ℚ) else 0 := by
      by_cases hmk : 1 ≤ m ∧ 1 ≤ k
      · rw [ite_eq_left_iff.2 fun h => (h hmk).elim]
        have hm1 : 1 ≤ d 0 := hmk.1
        have hsub1 : (d - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = d 1 := by simp
        have hk1 : 1 ≤ (d - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 := hsub1.symm ▸ hmk.2
        rw [mul_assoc, coeff_X_mul, ite_eq_left_iff.2 fun h => (h hm1).elim,
          coeff_X_mul, ite_eq_left_iff.2 fun h => (h hk1).elim, hcoeff_B]
        have h0 : (d - Finsupp.single (0 : Fin 2) (1 : ℕ) -
            Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 + 1 = m := by simp [m]; omega
        have h0' : (d - Finsupp.single (0 : Fin 2) (1 : ℕ) -
            Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = m - 1 := by simp [m]
        have h1 : (d - Finsupp.single (0 : Fin 2) (1 : ℕ) -
            Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = k - 1 := by simp [k]
        rw [h0, h1, h0']
        have hfac : m.factorial = m * (m - 1).factorial :=
          (Nat.mul_factorial_pred (by omega)).symm
        rw [hfac]; push_cast
        have hm0 : (m : ℚ) ≠ 0 := by positivity
        have hf0 : ((m - 1).factorial : ℚ) ≠ 0 := by positivity
        field_simp [hm0, hf0]
      · rw [ite_eq_right_iff.2 fun h => (hmk h).elim, mul_assoc, coeff_X_mul]
        split_ifs with hm1
        · rw [coeff_X_mul]; split_ifs with hk1
          · exfalso; apply hmk; refine ⟨hm1, ?_⟩
            have hsub1 : (d - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = d 1 := by simp
            dsimp only [k]; exact hsub1 ▸ hk1
          · rfl
        · rfl
    rw [h0B, h1B, hX01B]
    by_cases hk0 : k = 0
    · rw [hk0]
      simp [runSortedCount_eq_zero_of_runCount_zero (by omega : 1 ≤ m + 2),
        runSortedCount_eq_zero_of_runCount_zero (by omega : 1 ≤ m + 1)]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hrec := runSortedCount_recurrence (n := m + 2) (by omega) hk1
      simp only [show m + 2 - 1 = m + 1 from rfl, Nat.add_sub_cancel] at hrec
      have hrecQ : (runSortedCount (m + 2) k : ℚ) =
          (k : ℚ) * (runSortedCount (m + 1) k : ℚ) +
            (m : ℚ) * (runSortedCount m (k - 1) : ℚ) := by
        exact_mod_cast hrec
      by_cases hm1 : 1 ≤ m
      · rw [ite_eq_left_iff.2 fun h => (h ⟨hm1, hk1⟩).elim, hrecQ]; ring
      · have hm0 : m = 0 := by omega
        rw [ite_eq_right_iff.2 fun h => by omega, hrecQ, hm0]; simp
  have hF_pde : MvPowerSeries.pderiv 0 F - MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 F -
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * F = 0 := by
    let E := (PowerSeries.exp ℚ).subst runDistExpArg
    let ex := (PowerSeries.exp ℚ).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)
    have hpd0_arg : MvPowerSeries.pderiv 0 runDistExpArg = 1 + MvPowerSeries.X 1 * (ex - 1) := by
      dsimp only [ex]
      simp only [runDistExpArg, map_add, map_sub, Derivation.leibniz, smul_eq_mul,
        MvPowerSeries.pderiv_X_self,
        MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_zero_exp_X0, MvPowerSeries.pderiv_one]
      ring
    have hpd1_arg : MvPowerSeries.pderiv 1 runDistExpArg = ex - MvPowerSeries.X 0 - 1 := by
      dsimp only [ex]
      simp only [runDistExpArg, map_add, map_sub, Derivation.leibniz, smul_eq_mul,
        MvPowerSeries.pderiv_X_self,
        MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        pderiv_one_exp_X0, MvPowerSeries.pderiv_one]
      ring
    have hpd0_E : MvPowerSeries.pderiv 0 E = E * (1 + MvPowerSeries.X 1 * (ex - 1)) := by
      dsimp [E]; rw [PowerSeries.pderiv_subst hasSubst_runDistExpArg, PowerSeries.derivative_exp,
        hpd0_arg]
    have hpd1_E : MvPowerSeries.pderiv 1 E = E * (ex - MvPowerSeries.X 0 - 1) := by
      dsimp [E]; rw [PowerSeries.pderiv_subst hasSubst_runDistExpArg, PowerSeries.derivative_exp,
        hpd1_arg]
    have hpd0_F : MvPowerSeries.pderiv 0 F = MvPowerSeries.X 1 * MvPowerSeries.pderiv 0 E := by
      dsimp [F]; simp only [Derivation.leibniz, smul_eq_mul,
        MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      ring
    have hpd1_F : MvPowerSeries.pderiv 1 F = E + MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 E := by
      dsimp [F]; simp only [Derivation.leibniz, smul_eq_mul, MvPowerSeries.pderiv_X_self]; ring
    rw [hpd0_F, hpd1_F, hpd0_E, hpd1_E]; dsimp [F]; ring
  have hinit : ∀ d : Fin 2 →₀ ℕ, d 0 = 0 → MvPowerSeries.coeff d (B - F) = 0 := fun d hd => by
    rw [map_sub, hcoeff_B, hd, zero_add, Nat.factorial_zero, Nat.cast_one, div_one]
    have hcF : MvPowerSeries.coeff d F = if d 1 = 1 then 1 else 0 := by
      dsimp [F]; by_cases h11 : d 1 = 1
      · rw [ite_eq_left_iff.2 fun h => (h h11).elim]
        have h1d : 1 ≤ d 1 := by omega
        rw [coeff_X_mul, ite_eq_left_iff.2 fun h => (h h1d).elim,
          coeff_subst_exp_x_zero 0 runDistExpArg
            (by simp [runDistExpArg, map_add, map_mul, MvPowerSeries.constantCoeff_X])
            (fun e he0 => by
              have hX0 : MvPowerSeries.coeff e
                  (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) = 0 := by
                rw [MvPowerSeries.coeff_X, ite_eq_right_iff]
                intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
                simp [he0] at this
              simp only [runDistExpArg, map_add, hX0, zero_add]
              rw [coeff_X_mul]; split_ifs
              · exact coeff_exp_X0_sub_x_zero 0 (by simp [he0])
              · rfl) (by simp [hd])]
        have hsub0 : d - Finsupp.single (1 : Fin 2) (1 : ℕ) = 0 := by
          ext i; fin_cases i <;> simp [hd, h11]
        rw [ite_eq_left_iff.2 fun h => (h hsub0).elim]
      · rw [ite_eq_right_iff.2 fun h => (h11 h).elim, coeff_X_mul]; split_ifs with h1d
        · rw [coeff_subst_exp_x_zero 0 runDistExpArg
            (by simp [runDistExpArg, map_add, map_mul, MvPowerSeries.constantCoeff_X])
            (fun e he0 => by
              have hX0 : MvPowerSeries.coeff e
                  (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) = 0 := by
                rw [MvPowerSeries.coeff_X, ite_eq_right_iff]
                intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
                simp [he0] at this
              simp only [runDistExpArg, map_add, hX0, zero_add]
              rw [coeff_X_mul]; split_ifs
              · exact coeff_exp_X0_sub_x_zero 0 (by simp [he0])
              · rfl) (by simp [hd])]
          have hne0 : d - Finsupp.single (1 : Fin 2) (1 : ℕ) ≠ 0 := fun h => h11 (by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this; omega)
          rw [ite_eq_right_iff.2 fun h => (hne0 h).elim]
        · rfl
    rw [hcF]; split_ifs with h11
    · rw [h11, runSortedCount_one_one]; simp
    · by_cases h10 : d 1 = 0
      · rw [h10, runSortedCount_one_zero]; simp
      · rw [runSortedCount_eq_zero_of_gt_half le_rfl (by omega)]; simp
  have hpde_sub : MvPowerSeries.pderiv 0 (B - F) -
      MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (B - F) -
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (B - F) = 0 := by
    simp only [map_sub, mul_sub]
    calc (MvPowerSeries.pderiv 0 B - MvPowerSeries.pderiv 0 F) -
            (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 B -
              MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 F) -
            (MvPowerSeries.X 0 * MvPowerSeries.X 1 * B -
              MvPowerSeries.X 0 * MvPowerSeries.X 1 * F)
        = (MvPowerSeries.pderiv 0 B - MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 B -
            MvPowerSeries.X 0 * MvPowerSeries.X 1 * B) -
          (MvPowerSeries.pderiv 0 F - MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 F -
            MvPowerSeries.X 0 * MvPowerSeries.X 1 * F) := by ring
      _ = 0 := by rw [hB_pde, hF_pde, sub_zero]
  exact sub_eq_zero.1 (dist_pde_unique hpde_sub hinit)

/-- Initial condition `(∂A/∂x)|_{x=0} = y` (`d 0 = 0`) for `runDistEGF`. -/
theorem coeff_pderiv_runDistEGF_x_zero {d : Fin 2 →₀ ℕ} (hd : d 0 = 0) :
    MvPowerSeries.coeff d (MvPowerSeries.pderiv 0 runDistEGF) =
      MvPowerSeries.coeff d (MvPowerSeries.X 1) := by
  rw [MvPowerSeries.coeff_pderiv, coeff_runDistEGF]
  have hd0 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = 1 := by simp [hd]
  have hd1 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = d 1 := by simp
  rw [hd0, hd1, hd, Nat.factorial_one, Nat.cast_one, Nat.cast_zero, zero_add, div_one, mul_one,
    MvPowerSeries.coeff_X]
  by_cases h1 : d 1 = 1
  · have h2 : Finsupp.single (1 : Fin 2) 1 = d := by ext i; fin_cases i <;> simp [hd, h1]
    simp [h1, h2, runSortedCount_one_one]
  · have h2 : d ≠ Finsupp.single (1 : Fin 2) 1 := fun h =>
      h1 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h)
    rw [ite_eq_right_iff.2 fun h => (h2 h).elim]; split_ifs
    · rw [runSortedCount_eq_zero_of_gt_half le_rfl (by omega)]; simp
    · rfl

/-- Univariate exponential generating series `A(x) = ∑_{n ≥ 1} a_n x^n / n!`. -/
noncomputable def runSortedEGF : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0
    else (Fintype.card {π : Equiv.Perm (Fin n) // IsRunSorted π} : ℚ) / (n.factorial : ℚ)

lemma coeff_runSortedEGF (n : ℕ) :
    PowerSeries.coeff n runSortedEGF =
      if n = 0 then 0
      else (Fintype.card {π : Equiv.Perm (Fin n) // IsRunSorted π} : ℚ) / (n.factorial : ℚ) := by
  rw [runSortedEGF, PowerSeries.coeff_mk]

/-- Constant term `A(0) = 0` of `runSortedEGF`. -/
theorem constantCoeff_runSortedEGF : PowerSeries.constantCoeff runSortedEGF = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_runSortedEGF]; simp

/-- Closed differential equation `A'(x) = exp(exp x - 1)` for `runSortedEGF`. -/
theorem derivative_runSortedEGF :
    PowerSeries.derivative runSortedEGF = (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) := by
  let E := (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1)
  have hsub : PowerSeries.HasSubst (PowerSeries.exp ℚ - 1 : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [PowerSeries.constantCoeff_exp])
  have hderiv : PowerSeries.derivative E = PowerSeries.exp ℚ * E := by
    dsimp [E]; rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp,
      map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero, mul_comm]
  have hE_coeff : ∀ m : ℕ, PowerSeries.coeff m E = (Nat.bell m : ℚ) / (m.factorial : ℚ) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      cases m with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        dsimp [E]
        rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
          (by rw [← PowerSeries.constantCoeff_eq]; simp [PowerSeries.constantCoeff_exp]),
          PowerSeries.constantCoeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
          Nat.bell_zero]
        norm_num
      | succ n =>
        have hstep := congrArg (PowerSeries.coeff n) hderiv
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hstep
        have hsum : (∑ ij ∈ antidiagonal n,
            PowerSeries.coeff ij.1 (PowerSeries.exp ℚ) * PowerSeries.coeff ij.2 E) =
            (Nat.bell (n + 1) : ℚ) / (n.factorial : ℚ) := by
          rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          have hterm : ∀ i ∈ range (n + 1),
              PowerSeries.coeff i (PowerSeries.exp ℚ) * PowerSeries.coeff (n - i) E =
                ((n.choose i * (n - i).bell : ℕ) : ℚ) / (n.factorial : ℚ) := fun i hi => by
            have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.1 hi)
            have hnilt : n - i < n + 1 := by omega
            rw [ih (n - i) hnilt, PowerSeries.coeff_exp, Algebra.algebraMap_self,
              RingHom.id_apply]
            have hch : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
                (n.factorial : ℚ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
            have hf : (n.factorial : ℚ) ≠ 0 := by positivity
            have hif : (i.factorial : ℚ) ≠ 0 := by positivity
            have hnf : ((n - i).factorial : ℚ) ≠ 0 := by positivity
            push_cast
            field_simp [hf, hif, hnf]
            rw [← hch]; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum]
        rw [hsum] at hstep
        have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
        have hres : PowerSeries.coeff (n + 1) E =
            ((Nat.bell (n + 1) : ℚ) / (n.factorial : ℚ)) / ((n : ℚ) + 1) :=
          eq_div_of_mul_eq hn1 hstep
        rw [hres, Nat.factorial_succ]; push_cast
        have hf : (n.factorial : ℚ) ≠ 0 := by positivity
        field_simp [hn1, hf]
  ext m; rw [PowerSeries.coeff_derivative, coeff_runSortedEGF,
    ite_eq_right_iff.2 fun h => (Nat.succ_ne_zero m h).elim,
    hE_coeff m, card_runSorted_succ m, Nat.factorial_succ]; push_cast
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hf : (m.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hm1, hf]

/-- Summability of the Dobiński series `∑ m^{n-1} / m!` for `1 ≤ n`. -/
theorem summable_dobinski_runSorted (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun m : ℕ => (m : ℝ) ^ (n - 1) / (m.factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (Real.hasSum_pow_div_factorial_bell m).summable

/-- Shifted Dobiński formula `a_n = (1 / e) ∑_{m ≥ 0} m^{n-1} / m!` for `1 ≤ n`. -/
theorem card_runSorted_eq_dobinski (n : ℕ) (hn : 1 ≤ n) :
    (Fintype.card {π : Equiv.Perm (Fin n) // IsRunSorted π} : ℝ) =
      (Real.exp 1)⁻¹ * ∑' m : ℕ, (m : ℝ) ^ (n - 1) / (m.factorial : ℝ) := by
  have hcard : Fintype.card {π : Equiv.Perm (Fin n) // IsRunSorted π} = Nat.bell (n - 1) := by
    have := card_runSorted_succ (n - 1)
    rwa [Nat.sub_add_cancel hn] at this
  rw [hcard, Nat.bell_eq_exp_neg_one_mul_tsum (n - 1), Real.exp_neg]

end

end Papers.arxiv_2101_07081
