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

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Multivariate Oscillatory Integral Decay for Vinogradov's Mean Value System

This module establishes the archimedean local major-arc pillar needed for the supercritical
$\varepsilon$-free Vinogradov mean value estimate
(`Papers/arxiv-2107.14536/SupercriticalVinogradov.lean`):

For every degree $k \ge 1$ and coefficient tuple $\boldsymbol{\beta} \in \mathbb{R}^k$, the
unit-interval oscillatory integral
$$I_k(\boldsymbol{\beta}) = \int_0^1 e\Bigl(\sum_{j=1}^k \beta_j u^j\Bigr)\,du$$
satisfies the Vinogradov--Hua decay bound
$|I_k(\boldsymbol{\beta})| \le C_k (1 + \max_j |\beta_j|)^{-1/k}$, proved via Lagrange polynomial
interpolation and sublevel-set van der Corput integration by parts, under standard Lean axioms.
Consequently, $|I_k(\boldsymbol{\beta})|^{2t}$ is integrable over $\mathbb{R}^k$ whenever
$2t > k^2$.

## Main declarations

- `Papers.«arxiv-2107.14536».polyOscIntegral`, `Papers.«arxiv-2107.14536».polyCoeffMax`:
  multivariate polynomial oscillatory integral and sup-norm on coefficient tuples.
- `Papers.«arxiv-2107.14536».exists_norm_polyOscIntegral_le`,
  `Papers.«arxiv-2107.14536».integrable_norm_polyOscIntegral_pow`: Vinogradov--Hua oscillatory
  integral decay and $L^{2t}(\mathbb{R}^k)$ integrability for $2t > k^2$.

## Source correspondence

- Supporting archimedean major-arc estimates for `\label{thm2.3.1}` in
  `main.tex` (`arXiv:2107.14536v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set Polynomial
open scoped BigOperators

/-! ### Core definitions: multivariate oscillatory integral and coefficient norm -/

/-- Multivariate polynomial oscillatory integral
$I_k(\boldsymbol{\beta}) = \int_0^1 e(\sum_{j=1}^k \beta_j u^j)\,du$. -/
noncomputable def polyOscIntegral (k : ℕ) (β : Fin k → ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1,
    CircleMethod.stdExp (∑ j : Fin k, β j * u ^ ((j : ℕ) + 1))

/-- Definitional unfolding of `polyOscIntegral`. -/
theorem polyOscIntegral_def (k : ℕ) (β : Fin k → ℝ) :
    polyOscIntegral k β =
      ∫ u in (0 : ℝ)..1,
        CircleMethod.stdExp (∑ j : Fin k, β j * u ^ ((j : ℕ) + 1)) := by rfl

/-- Maximum absolute value $\max_{1 \le j \le k} |\beta_j|$ of a coefficient tuple
$\boldsymbol{\beta} : \mathrm{Fin}\,k \to \mathbb{R}$ (and $0$ when $k = 0$). -/
noncomputable def polyCoeffMax {k : ℕ} (β : Fin k → ℝ) : ℝ :=
  Finset.univ.sup' ⟨0, by simp⟩
    (fun j : Fin (k + 1) ↦ if h : j.val < k then |β ⟨j.val, h⟩| else 0)

/-- Definitional unfolding of `polyCoeffMax`. -/
theorem polyCoeffMax_def {k : ℕ} (β : Fin k → ℝ) :
    polyCoeffMax β =
      Finset.univ.sup' ⟨0, by simp⟩
        (fun j : Fin (k + 1) ↦ if h : j.val < k then |β ⟨j.val, h⟩| else 0) := by rfl

/-- Nonnegativity of `polyCoeffMax`. -/
theorem polyCoeffMax_nonneg {k : ℕ} (β : Fin k → ℝ) : 0 ≤ polyCoeffMax β := by
  rw [polyCoeffMax_def]
  calc (0 : ℝ)
      = (if h : (Fin.last k).val < k then |β ⟨(Fin.last k).val, h⟩| else 0) := by simp
    _ ≤ Finset.univ.sup' ⟨0, by simp⟩
          (fun j : Fin (k + 1) ↦ if h : j.val < k then |β ⟨j.val, h⟩| else 0) :=
        Finset.le_sup'
          (f := fun j : Fin (k + 1) ↦ if h : j.val < k then |β ⟨j.val, h⟩| else 0)
          (Finset.mem_univ (Fin.last k))

/-- Every coordinate satisfies `|β j| ≤ polyCoeffMax β`. -/
theorem abs_le_polyCoeffMax {k : ℕ} (β : Fin k → ℝ) (j : Fin k) :
    |β j| ≤ polyCoeffMax β := by
  rw [polyCoeffMax_def]
  have h := Finset.le_sup'
    (f := fun i : Fin (k + 1) ↦ if hi : i.val < k then |β ⟨i.val, hi⟩| else 0)
    (Finset.mem_univ (Fin.castSucc j))
  simpa using h

/-- Trivial bound `‖polyOscIntegral k β‖ ≤ 1`. -/
theorem norm_polyOscIntegral_le_one (k : ℕ) (β : Fin k → ℝ) :
    ‖polyOscIntegral k β‖ ≤ 1 := by
  rw [polyOscIntegral_def]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (a := (0 : ℝ)) (b := 1)
    (f := fun u ↦ CircleMethod.stdExp (∑ j : Fin k, β j * u ^ ((j : ℕ) + 1)))
    fun u _ ↦ (CircleMethod.norm_stdExp _).le
  simpa using h

/-- Continuity of `polyOscIntegral k`. -/
theorem continuous_polyOscIntegral (k : ℕ) : Continuous (polyOscIntegral k) := by
  rw [continuous_iff_continuousAt]
  intro β₀
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let δ : ℝ := ε / (2 * Real.pi * ((k : ℝ) + 1) + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun β hβ ↦ ?_⟩
  have hint1 : IntervalIntegrable
      (fun u ↦ CircleMethod.stdExp (∑ j : Fin k, β j * u ^ ((j : ℕ) + 1))) volume 0 1 :=
    (CircleMethod.continuous_stdExp.comp (by fun_prop)).intervalIntegrable 0 1
  have hint0 : IntervalIntegrable
      (fun u ↦ CircleMethod.stdExp (∑ j : Fin k, β₀ j * u ^ ((j : ℕ) + 1))) volume 0 1 :=
    (CircleMethod.continuous_stdExp.comp (by fun_prop)).intervalIntegrable 0 1
  rw [dist_eq_norm, polyOscIntegral_def, polyOscIntegral_def,
    ← intervalIntegral.integral_sub hint1 hint0]
  have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
      ‖CircleMethod.stdExp (∑ j : Fin k, β j * u ^ ((j : ℕ) + 1)) -
        CircleMethod.stdExp (∑ j : Fin k, β₀ j * u ^ ((j : ℕ) + 1))‖ ≤
        2 * Real.pi * ((k : ℝ) + 1) * δ := by
    intro u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    refine (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans ?_
    rw [← Finset.sum_sub_distrib]
    have hsum : |∑ j : Fin k, (β j * u ^ ((j : ℕ) + 1) - β₀ j * u ^ ((j : ℕ) + 1))| ≤
        (k : ℝ) * δ := by
      calc |∑ j : Fin k, (β j * u ^ ((j : ℕ) + 1) - β₀ j * u ^ ((j : ℕ) + 1))|
          ≤ ∑ j : Fin k, |β j * u ^ ((j : ℕ) + 1) - β₀ j * u ^ ((j : ℕ) + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, δ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [← sub_mul, abs_mul]
            have hbj : |β j - β₀ j| ≤ δ :=
              ((norm_le_pi_norm (β - β₀) j).trans_eq (dist_eq_norm β β₀).symm).trans hβ.le
            have hu1 : |u ^ ((j : ℕ) + 1)| ≤ 1 := by
              rw [abs_of_nonneg (pow_nonneg hu.1.le _)]
              exact pow_le_one₀ hu.1.le hu.2
            exact (mul_le_mul hbj hu1 (abs_nonneg _) hδ.le).trans_eq (mul_one δ)
        _ = (k : ℝ) * δ := by simp
    have h1 : 2 * Real.pi * |∑ j : Fin k, (β j * u ^ ((j : ℕ) + 1) - β₀ j * u ^ ((j : ℕ) + 1))| ≤
        2 * Real.pi * ((k : ℝ) * δ) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    nlinarith [Real.pi_pos, hδ]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hint
  refine hint.trans_lt ?_
  dsimp [δ]
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos, hε]

/-! ### Part 1: Multivariate oscillatory integral bound via Lagrange interpolation and IBP -/

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (u : ℝ) :
    (∑ i ∈ s, f i).eval u = ∑ i ∈ s, (f i).eval u :=
  map_sum (Polynomial.evalRingHom u) f s

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (r : ℕ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r :=
  map_sum (Polynomial.lcoeff ℝ r) f s

/-- Auxiliary polynomial $P_\beta(X) = \sum_{j=0}^{k-1} \beta_j X^{j+1}$. -/
private noncomputable def phasePoly {k : ℕ} (β : Fin k → ℝ) : ℝ[X] :=
  ∑ j : Fin k, C (β j) * X ^ ((j : ℕ) + 1)

private lemma eval_phasePoly {k : ℕ} (β : Fin k → ℝ) (u : ℝ) :
    (phasePoly β).eval u = ∑ j : Fin k, β j * u ^ ((j : ℕ) + 1) := by
  rw [phasePoly, eval_finset_sum_poly]
  simp

private lemma coeff_phasePoly_succ {k : ℕ} (β : Fin k → ℝ) (j : Fin k) :
    (phasePoly β).coeff ((j : ℕ) + 1) = β j := by
  rw [phasePoly, coeff_finset_sum_poly]
  rw [Finset.sum_eq_single j]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro i _ hij
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma natDegree_phasePoly_le {k : ℕ} (β : Fin k → ℝ) :
    (phasePoly β).natDegree ≤ k := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le k, fun j _ ↦ ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  omega

private lemma exists_le_abs_coeff_deriv_phasePoly {k : ℕ} {β : Fin k → ℝ}
    (hM : 0 < polyCoeffMax β) :
    ∃ r : ℕ, polyCoeffMax β ≤ |(phasePoly β).derivative.coeff r| := by
  have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne
    (fun j : Fin (k + 1) ↦ if h : j.val < k then |β ⟨j.val, h⟩| else 0)
  have hM_eq : polyCoeffMax β = if h : j₀.val < k then |β ⟨j₀.val, h⟩| else 0 := by
    rw [polyCoeffMax_def]; exact hj₀
  by_cases hlt : j₀.val < k
  · refine ⟨j₀.val, ?_⟩
    simp only [hlt, ↓reduceDIte] at hM_eq
    rw [Polynomial.coeff_derivative, coeff_phasePoly_succ β ⟨j₀.val, hlt⟩, abs_mul]
    have hge1 : (1 : ℝ) ≤ |((j₀.val : ℝ) + 1)| := by
      rw [abs_of_pos (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j₀.val]
    rw [hM_eq]
    exact le_mul_of_one_le_right (abs_nonneg _) hge1
  · simp only [hlt, ↓reduceDIte] at hM_eq; linarith

/-- Coefficient bound for a finite product of polynomials of degree at most `1` with coefficients
bounded by `1`. -/
private lemma coeff_prod_deg_le_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ j ∈ s, ∀ d, |(f j).coeff d| ≤ 1)
    (hdeg1 : ∀ j ∈ s, (f j).natDegree ≤ 1) (d : ℕ) :
    |(∏ j ∈ s, f j).coeff d| ≤ (2 : ℝ) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    rw [Polynomial.coeff_one]
    split_ifs <;> norm_num
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ', Polynomial.coeff_mul]
    have hx1 : (f x).natDegree ≤ 1 := hdeg1 x (Finset.mem_insert_self x s)
    have hterm : ∑ p ∈ Finset.antidiagonal d, (f x).coeff p.1 * (∏ j ∈ s, f j).coeff p.2 =
        (f x).coeff 0 * (∏ j ∈ s, f j).coeff d +
          (if 1 ≤ d then (f x).coeff 1 * (∏ j ∈ s, f j).coeff (d - 1) else 0) := by
      have hzero : ∀ p ∈ Finset.antidiagonal d, p.1 ≠ 0 → p.1 ≠ 1 →
          (f x).coeff p.1 * (∏ j ∈ s, f j).coeff p.2 = 0 := by
        intro p _ h0 h1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (f x).natDegree < p.1), zero_mul]
      rcases eq_or_ne d 0 with rfl | hd0
      · simp
      · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
        have hsub : {(0, d), (1, d - 1)} ⊆ Finset.antidiagonal d := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rw [Finset.mem_antidiagonal]
          rcases hp with rfl | rfl <;> omega
        rw [← Finset.sum_subset hsub]
        · have hne : ((0, d) : ℕ × ℕ) ≠ (1, d - 1) := by simp
          rw [Finset.sum_pair hne]
          simp [hd1]
        · intro p hp hnot
          rw [Finset.mem_antidiagonal] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hzero p (Finset.mem_antidiagonal.mpr hp)
            (fun h0 ↦ hnot.1 (Prod.ext h0 (by omega)))
            (fun h1 ↦ hnot.2 (Prod.ext h1 (by omega)))
    rw [hterm]
    have hih := fun d' ↦ ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hdeg1 j (Finset.mem_insert_of_mem hj)) d'
    have hfx0 : |(f x).coeff 0| ≤ 1 := hf x (Finset.mem_insert_self x s) 0
    have hfx1 : |(f x).coeff 1| ≤ 1 := hf x (Finset.mem_insert_self x s) 1
    have h1 : |(f x).coeff 0 * (∏ j ∈ s, f j).coeff d| ≤ (2 : ℝ) ^ s.card := by
      rw [abs_mul]
      exact (mul_le_mul hfx0 (hih d) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : |if 1 ≤ d then (f x).coeff 1 * (∏ j ∈ s, f j).coeff (d - 1) else 0| ≤
        (2 : ℝ) ^ s.card := by
      split_ifs
      · rw [abs_mul]
        exact (mul_le_mul hfx1 (hih (d - 1)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · rw [abs_zero]; positivity
    exact (abs_add_le _ _).trans (by linarith)

/-- Equispaced Lagrange interpolation bound on any closed interval `[a, b]` of length `b - a > 0`:
every polynomial `Q` of degree at most `m` satisfies
`|Q.coeff r| ≤ C_m * (b - a) ^ (-m) * M` when `[a, b] ⊆ [0, 1]` and `|Q| ≤ M` on `[a, b]`. -/
private lemma abs_coeff_le_of_forall_eval_le (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ[X]), Q.natDegree ≤ m →
      ∀ (a b M : ℝ), 0 ≤ a → a < b → b ≤ 1 → 0 ≤ M →
        (∀ x ∈ Set.Icc a b, |Q.eval x| ≤ M) →
          ∀ r : ℕ, |Q.coeff r| ≤ C * (b - a) ^ (-(m : ℤ)) * M := by
  let Cm : ℝ := ((m + 1 : ℕ) : ℝ) * (2 * ((m : ℝ) + 1)) ^ m * ((2 : ℝ) ^ m)
  refine ⟨Cm, by positivity, fun Q hQ a b M ha0 hab hb1 hM hbound r ↦ ?_⟩
  rcases lt_or_ge m r with hmr | hrm
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hmr), abs_zero]
    have : 0 < b - a := sub_pos.mpr hab
    positivity
  rcases eq_or_ne m 0 with rfl | hm0
  · obtain rfl : r = 0 := by omega
    have hQ0 : Q = C (Q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)
    have hval : |Q.coeff 0| ≤ M := by
      have h := hbound a ⟨le_rfl, hab.le⟩
      rwa [hQ0, Polynomial.eval_C] at h
    have hz0 : (b - a) ^ (-((0 : ℕ) : ℤ)) = 1 := by simp
    rw [hz0, mul_one]
    have hC1 : (1 : ℝ) ≤ Cm := by dsimp [Cm]; norm_num
    nlinarith
  have hba : 0 < b - a := sub_pos.mpr hab
  let v : Fin (m + 1) → ℝ := fun i ↦ a + ((i : ℕ) : ℝ) / (m : ℝ) * (b - a)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hvinj : Set.InjOn v (Finset.univ : Finset (Fin (m + 1))) := by
    intro i _ j _ hij
    dsimp [v] at hij
    have h1 : ((i : ℕ) : ℝ) / (m : ℝ) * (b - a) = ((j : ℕ) : ℝ) / (m : ℝ) * (b - a) := by linarith
    have h2 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) :=
      (div_left_inj₀ hm_pos.ne').mp (mul_right_cancel₀ hba.ne' h1)
    exact Fin.ext (Nat.cast_injective h2)
  have hdeg : Q.degree < ((Finset.univ : Finset (Fin (m + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
  have hinterp := Lagrange.eq_interpolate (s := Finset.univ) (v := v) hvinj hdeg
  rw [Lagrange.interpolate_apply] at hinterp
  have hv_mem : ∀ i : Fin (m + 1), v i ∈ Set.Icc a b := by
    intro i
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have him : ((i : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hfrac0 : 0 ≤ ((i : ℕ) : ℝ) / (m : ℝ) := div_nonneg hi0 hm_pos.le
    have hfrac1 : ((i : ℕ) : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr him
    exact ⟨by dsimp [v]; nlinarith, by dsimp [v]; nlinarith⟩
  have hbasis_coeff : ∀ i : Fin (m + 1),
      |(Lagrange.basis Finset.univ v i).coeff r| ≤
        ((m : ℝ) / (b - a)) ^ m * (2 : ℝ) ^ m := by
    intro i
    have hprod_eq : Lagrange.basis Finset.univ v i =
        C (∏ j ∈ Finset.univ.erase i, (v i - v j)⁻¹) *
          ∏ j ∈ Finset.univ.erase i, (X - C (v j)) := by
      rw [Lagrange.basis, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ rfl
    rw [hprod_eq, Polynomial.coeff_C_mul, abs_mul]
    have hcard : (Finset.univ.erase i : Finset (Fin (m + 1))).card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have hscale : |∏ j ∈ Finset.univ.erase i, (v i - v j)⁻¹| ≤ ((m : ℝ) / (b - a)) ^ m := by
      rw [Finset.abs_prod]
      calc ∏ j ∈ Finset.univ.erase i, |(v i - v j)⁻¹|
          ≤ ∏ _j ∈ Finset.univ.erase i, ((m : ℝ) / (b - a)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            have hdiff : |v i - v j| = |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / (m : ℝ) * (b - a) := by
              dsimp [v]
              rw [show a + ((i : ℕ) : ℝ) / (m : ℝ) * (b - a) -
                    (a + ((j : ℕ) : ℝ) / (m : ℝ) * (b - a)) =
                  (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / (m : ℝ) * (b - a) by ring,
                abs_mul, abs_div, abs_of_pos hm_pos, abs_of_pos hba]
            have hge1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
              have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hji (Fin.ext h.symm)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
                rw [abs_of_neg (by linarith)]; linarith
              · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hgt
                rw [abs_of_pos (by linarith)]; linarith
            have hlow : (b - a) / (m : ℝ) ≤ |v i - v j| := by
              rw [hdiff]
              have := mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hge1 hm_pos.le) hba.le
              linarith [show 1 / (m : ℝ) * (b - a) = (b - a) / (m : ℝ) by ring]
            rw [abs_inv]
            exact (inv_anti₀ (div_pos hba hm_pos) hlow).trans_eq (inv_div (b - a) (m : ℝ))
        _ = ((m : ℝ) / (b - a)) ^ m := by rw [Finset.prod_const, hcard]
    have hpoly : |(∏ j ∈ Finset.univ.erase i, (X - C (v j))).coeff r| ≤ (2 : ℝ) ^ m := by
      refine (coeff_prod_deg_le_one_le (Finset.univ.erase i) (fun j ↦ X - C (v j))
        (fun j _ d ↦ ?_) (fun j _ ↦ by rw [Polynomial.natDegree_X_sub_C]) r).trans_eq
        (by rw [hcard])
      have hv01 : |v j| ≤ 1 := by
        have hm := hv_mem j
        rw [abs_of_nonneg (ha0.trans hm.1)]
        exact hm.2.trans hb1
      rcases d with _ | _ | d
      · simp [hv01]
      · simp
      · simp [Polynomial.coeff_X_of_ne_one]
    exact mul_le_mul hscale hpoly (abs_nonneg _) (by positivity)
  rw [hinterp, coeff_finset_sum_poly]
  calc |∑ i : Fin (m + 1), (C (Q.eval (v i)) * Lagrange.basis Finset.univ v i).coeff r|
      ≤ ∑ i : Fin (m + 1), |(C (Q.eval (v i)) * Lagrange.basis Finset.univ v i).coeff r| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (m + 1), (M * (((m : ℝ) / (b - a)) ^ m * (2 : ℝ) ^ m)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Polynomial.coeff_C_mul, abs_mul]
        exact mul_le_mul (hbound (v i) (hv_mem i)) (hbasis_coeff i) (abs_nonneg _) hM
    _ = ((m + 1 : ℕ) : ℝ) * (((m : ℝ) / (b - a)) ^ m * (2 : ℝ) ^ m) * M := by
        simp [mul_comm, mul_left_comm]
    _ ≤ Cm * (b - a) ^ (-(m : ℤ)) * M := by
        have hba_zpow : (b - a) ^ (-(m : ℤ)) = ((b - a) ^ m)⁻¹ := by
          rw [zpow_neg, zpow_natCast]
        rw [hba_zpow, div_pow, div_eq_mul_inv]
        have hmle : (m : ℝ) ^ m ≤ (2 * ((m : ℝ) + 1)) ^ m :=
          pow_le_pow_left₀ hm_pos.le (by linarith) m
        dsimp [Cm]
        have : ((m + 1 : ℕ) : ℝ) * ((m : ℝ) ^ m * ((b - a) ^ m)⁻¹ * (2 : ℝ) ^ m) * M ≤
            ((m + 1 : ℕ) : ℝ) * ((2 * ((m : ℝ) + 1)) ^ m * ((b - a) ^ m)⁻¹ * (2 : ℝ) ^ m) * M := by
          gcongr
        linarith

/-- First-derivative van der Corput oscillatory integral bound on an interval `[a, b]` where
`|P'(x)| ≥ η > 0` and `P''` has constant sign on `[a, b]`. -/
private lemma norm_integral_stdExp_poly_le_of_monotone (P : ℝ[X]) {a b η : ℝ} (hab : a ≤ b)
    (hη : 0 < η) (h1 : ∀ x ∈ Set.Icc a b, η ≤ |P.derivative.eval x|)
    (h2 : (∀ x ∈ Set.Icc a b, 0 ≤ P.derivative.derivative.eval x) ∨
          (∀ x ∈ Set.Icc a b, P.derivative.derivative.eval x ≤ 0)) :
    ‖∫ x in a..b, CircleMethod.stdExp (P.eval x)‖ ≤ 2 / (Real.pi * η) := by
  have hP'_ne : ∀ x ∈ Set.Icc a b, P.derivative.eval x ≠ 0 := fun x hx h0 ↦ by
    have := h1 x hx; rw [h0, abs_zero] at this; linarith
  have hP'_cont : Continuous (fun x : ℝ ↦ P.derivative.eval x) := P.derivative.continuous
  have hP''_cont : Continuous (fun x : ℝ ↦ P.derivative.derivative.eval x) :=
    P.derivative.derivative.continuous
  set c : ℂ := 1 / (2 * Real.pi * Complex.I)
  have hc_norm : ‖c‖ = 1 / (2 * Real.pi) := by
    simp [c, Complex.norm_I, abs_of_pos Real.pi_pos]
  let F : ℝ → ℂ := fun x ↦ c * (((P.derivative.eval x)⁻¹ : ℝ) : ℂ) *
    CircleMethod.stdExp (P.eval x)
  let G : ℝ → ℂ := fun x ↦ c *
    ((-(P.derivative.derivative.eval x) / (P.derivative.eval x) ^ 2 : ℝ) : ℂ) *
    CircleMethod.stdExp (P.eval x)
  have hF_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (G x + CircleMethod.stdExp (P.eval x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hne := hP'_ne x hx
    have hinv : HasDerivAt (fun t : ℝ ↦ (P.derivative.eval t)⁻¹)
        (-(P.derivative.derivative.eval x) / (P.derivative.eval x) ^ 2) x :=
      (P.derivative.hasDerivAt x).inv hne
    have hinvC : HasDerivAt (fun t : ℝ ↦ (((P.derivative.eval t)⁻¹ : ℝ) : ℂ))
        (((-(P.derivative.derivative.eval x) / (P.derivative.eval x) ^ 2 : ℝ) : ℂ)) x := by
      have h' := (Complex.ofRealCLM.hasDerivAt (x := (P.derivative.eval x)⁻¹)).scomp x hinv
      simpa [Function.comp_def, Complex.real_smul] using h'
    have hexp : HasDerivAt (fun t : ℝ ↦ CircleMethod.stdExp (P.eval t))
        ((((P.derivative.eval x : ℝ) : ℂ)) *
          (2 * Real.pi * Complex.I * CircleMethod.stdExp (P.eval x))) x := by
      simpa [Function.comp_def, Complex.real_smul] using
        (CircleMethod.hasDerivAt_stdExp (P.eval x)).scomp x (P.hasDerivAt x)
    have hmul := (hinvC.const_mul c).mul hexp
    have heq_d : c * (((-(P.derivative.derivative.eval x) / (P.derivative.eval x) ^ 2 : ℝ) : ℂ)) *
          CircleMethod.stdExp (P.eval x) +
        c * (((P.derivative.eval x)⁻¹ : ℝ) : ℂ) *
          ((((P.derivative.eval x : ℝ) : ℂ)) *
            (2 * Real.pi * Complex.I * CircleMethod.stdExp (P.eval x))) =
        G x + CircleMethod.stdExp (P.eval x) := by
      dsimp [G, c]
      have hneC : ((P.derivative.eval x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      have hpiI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [Complex.ofReal_inv]
      field_simp [hneC, hpiI]
    exact heq_d ▸ hmul
  have hG_cont : ContinuousOn G (Set.Icc a b) := by
    refine (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)).mul
      (CircleMethod.continuous_stdExp.comp P.continuous).continuousOn
    exact (hP''_cont.neg.continuousOn).div (hP'_cont.pow 2).continuousOn fun x hx ↦
      pow_ne_zero 2 (hP'_ne x hx)
  have hint_G : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hG_cont.integrableOn_Icc
  have hint_exp : IntervalIntegrable (fun x ↦ CircleMethod.stdExp (P.eval x)) volume a b :=
    (CircleMethod.continuous_stdExp.comp P.continuous).intervalIntegrable a b
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint_G.add hint_exp)
  rw [intervalIntegral.integral_add hint_G hint_exp] at hFTC
  have heq : ∫ x in a..b, CircleMethod.stdExp (P.eval x) = F b - F a - ∫ x in a..b, G x := by
    linear_combination hFTC
  have hF_le : ∀ x ∈ Set.Icc a b, ‖F x‖ ≤ 1 / (2 * Real.pi * η) := by
    intro x hx
    dsimp [F]
    rw [norm_mul, norm_mul, hc_norm, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      CircleMethod.norm_stdExp, mul_one, show 1 / (2 * Real.pi) * |P.derivative.eval x|⁻¹ =
        1 / (2 * Real.pi * |P.derivative.eval x|) by ring]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (h1 x hx) (by positivity))
  have hI_deriv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ -(P.derivative.eval t)⁻¹)
        (P.derivative.derivative.eval x / (P.derivative.eval x) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hinv : HasDerivAt (fun t : ℝ ↦ (P.derivative.eval t)⁻¹)
        (-(P.derivative.derivative.eval x) / (P.derivative.eval x) ^ 2) x :=
      (P.derivative.hasDerivAt x).inv (hP'_ne x hx)
    convert hinv.neg using 1
    ring
  have hI_int : IntervalIntegrable
      (fun x : ℝ ↦ P.derivative.derivative.eval x / (P.derivative.eval x) ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hP''_cont.continuousOn.div (hP'_cont.pow 2).continuousOn fun x hx ↦
        pow_ne_zero 2 (hP'_ne x hx)).integrableOn_Icc)
  have hI_val := intervalIntegral.integral_eq_sub_of_hasDerivAt hI_deriv hI_int
  have hG_int_le : ‖∫ x in a..b, G x‖ ≤ 1 / (Real.pi * η) := by
    have hstep : ‖∫ x in a..b, G x‖ ≤
        (1 / (2 * Real.pi)) *
          ∫ x in a..b, |P.derivative.derivative.eval x| / (P.derivative.eval x) ^ 2 := by
      calc ‖∫ x in a..b, G x‖
          ≤ ∫ x in a..b, ‖G x‖ := intervalIntegral.norm_integral_le_integral_norm hab
        _ = (1 / (2 * Real.pi)) *
              ∫ x in a..b, |P.derivative.derivative.eval x| / (P.derivative.eval x) ^ 2 := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun x _ ↦ ?_
            dsimp [G]
            rw [norm_mul, norm_mul, hc_norm, Complex.norm_real, Real.norm_eq_abs, abs_div,
              abs_neg, abs_of_nonneg (sq_nonneg (P.derivative.eval x)),
              CircleMethod.norm_stdExp, mul_one]
    have habs_val : |∫ x in a..b, P.derivative.derivative.eval x / (P.derivative.eval x) ^ 2| ≤
        2 / η := by
      have ha_inv : |(P.derivative.eval a)⁻¹| ≤ 1 / η := by
        rw [abs_inv, one_div]; exact inv_anti₀ hη (h1 a ⟨le_rfl, hab⟩)
      have hb_inv : |(P.derivative.eval b)⁻¹| ≤ 1 / η := by
        rw [abs_inv, one_div]; exact inv_anti₀ hη (h1 b ⟨hab, le_rfl⟩)
      rw [hI_val]
      calc |-(P.derivative.eval b)⁻¹ - -(P.derivative.eval a)⁻¹|
          ≤ |-(P.derivative.eval b)⁻¹| + |-(P.derivative.eval a)⁻¹| := abs_sub _ _
        _ = |(P.derivative.eval b)⁻¹| + |(P.derivative.eval a)⁻¹| := by rw [abs_neg, abs_neg]
        _ ≤ 1 / η + 1 / η := add_le_add hb_inv ha_inv
        _ = 2 / η := by ring
    have habs_int : ∫ x in a..b, |P.derivative.derivative.eval x| / (P.derivative.eval x) ^ 2 ≤
        2 / η := by
      rcases h2 with hpos | hneg
      · have hc : ∫ x in a..b, |P.derivative.derivative.eval x| / (P.derivative.eval x) ^ 2 =
            ∫ x in a..b, P.derivative.derivative.eval x / (P.derivative.eval x) ^ 2 := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le hab] at hx
          rw [abs_of_nonneg (hpos x hx)]
        rw [hc]
        exact (le_abs_self _).trans habs_val
      · have hc : ∫ x in a..b, |P.derivative.derivative.eval x| / (P.derivative.eval x) ^ 2 =
            -(∫ x in a..b, P.derivative.derivative.eval x / (P.derivative.eval x) ^ 2) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le hab] at hx
          rw [abs_of_nonpos (hneg x hx), neg_div]
        rw [hc]
        exact (neg_le_abs _).trans habs_val
    refine hstep.trans ((mul_le_mul_of_nonneg_left habs_int (by positivity)).trans_eq ?_)
    ring
  rw [heq]
  have h1' := norm_sub_le (F b - F a) (∫ x in a..b, G x)
  have h2' := norm_sub_le (F b) (F a)
  have hFb := hF_le b ⟨hab, le_rfl⟩
  have hFa := hF_le a ⟨le_rfl, hab⟩
  have : 1 / (2 * Real.pi * η) + 1 / (2 * Real.pi * η) + 1 / (Real.pi * η) =
      2 / (Real.pi * η) := by ring
  linarith

private lemma nonneg_on_Icc_of_pos_midpoint {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : Continuous g) (hne : ∀ x ∈ Set.Ioo a b, g x ≠ 0)
    (hpos : 0 < g ((a + b) / 2)) : ∀ x ∈ Set.Icc a b, 0 ≤ g x := by
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hsub : Set.Ioo a b ⊆ g ⁻¹' Set.Ici 0 := by
    intro x hx
    change 0 ≤ g x
    by_contra hlt
    push Not at hlt
    rcases le_total x m with hxm | hmx
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc hxm hg.continuousOn ⟨hlt.le, hpos.le⟩
      exact hne z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hm.2⟩ hgz
    · obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc' hmx hg.continuousOn ⟨hlt.le, hpos.le⟩
      exact hne z ⟨lt_of_lt_of_le hm.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩ hgz
  have hcl := closure_minimal hsub (isClosed_Ici.preimage hg)
  rw [closure_Ioo hab.ne] at hcl
  exact fun x hx ↦ hcl hx

private lemma const_sign_on_Icc_of_ne_zero_on_Ioo {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : Continuous g) (hne : ∀ x ∈ Set.Ioo a b, g x ≠ 0) :
    (∀ x ∈ Set.Icc a b, 0 ≤ g x) ∨ (∀ x ∈ Set.Icc a b, g x ≤ 0) := by
  have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne ((a + b) / 2) hm) with hneg | hpos
  · right
    have h := nonneg_on_Icc_of_pos_midpoint hab hg.neg
      (fun x hx ↦ neg_ne_zero.mpr (hne x hx)) (neg_pos.mpr hneg)
    exact fun x hx ↦ neg_nonneg.mp (h x hx)
  · exact Or.inl (nonneg_on_Icc_of_pos_midpoint hab hg hne hpos)

/-- Bounding `∫_a^b e(P(u)) du` over an interval `[a, b] ⊆ [0, 1]` by recursively cutting at the
finite set `S` of roots of `P' - η`, `P' + η`, and `P''` inside `(a, b)`. -/
private lemma norm_integral_stdExp_poly_le_of_cuts (P : ℝ[X]) {η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    (hsub : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 →
      (∀ t ∈ Set.Icc x y, |P.derivative.eval t| ≤ η) → y - x ≤ L) :
    ∀ (S : Finset ℝ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ x ∈ Set.Ioo a b,
        P.derivative.eval x = η ∨ P.derivative.eval x = -η ∨
          P.derivative.derivative.eval x = 0 → x ∈ S) →
      ‖∫ x in a..b, CircleMethod.stdExp (P.eval x)‖ ≤
        ((S.card : ℝ) + 1) * max L (2 / (Real.pi * η)) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro a b ha0 hab hb1 hS
    by_cases hhas : ∃ c ∈ S, a < c ∧ c < b
    · rcases hhas with ⟨c, hcS, hac, hcb⟩
      let S₁ : Finset ℝ := S.filter (· < c)
      let S₂ : Finset ℝ := S.filter (c < ·)
      have hS₁_lt : S₁ ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, fun h ↦ by
          have : c ∈ S₁ := h.symm ▸ hcS
          exact lt_irrefl c (Finset.mem_filter.mp this).2⟩
      have hS₂_lt : S₂ ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, fun h ↦ by
          have : c ∈ S₂ := h.symm ▸ hcS
          exact lt_irrefl c (Finset.mem_filter.mp this).2⟩
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      have hsub_u : S₁ ∪ S₂ ⊆ S.erase c := by
        intro x hx
        rw [Finset.mem_erase]
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact ⟨(Finset.mem_filter.mp h1).2.ne, (Finset.mem_filter.mp h1).1⟩
        · exact ⟨(Finset.mem_filter.mp h2).2.ne', (Finset.mem_filter.mp h2).1⟩
      have hcard : S₁.card + S₂.card + 1 ≤ S.card := by
        have h1 : S₁.card + S₂.card = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
        have h2 : (S₁ ∪ S₂).card ≤ (S.erase c).card := Finset.card_le_card hsub_u
        have h3 : (S.erase c).card + 1 = S.card := Finset.card_erase_add_one hcS
        omega
      have hI1 := ih S₁ hS₁_lt a c ha0 hac.le (hcb.le.trans hb1) fun x hx hcrit ↦
        Finset.mem_filter.mpr ⟨hS x ⟨hx.1, hx.2.trans hcb⟩ hcrit, hx.2⟩
      have hI2 := ih S₂ hS₂_lt c b (ha0.trans hac.le) hcb.le hb1 fun x hx hcrit ↦
        Finset.mem_filter.mpr ⟨hS x ⟨hac.trans hx.1, hx.2⟩ hcrit, hx.1⟩
      have hcont : Continuous (fun x : ℝ ↦ CircleMethod.stdExp (P.eval x)) :=
        CircleMethod.continuous_stdExp.comp P.continuous
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable a c) (hcont.intervalIntegrable c b)]
      have htri := (norm_add_le _ _).trans (add_le_add hI1 hI2)
      have hcardR : (S₁.card : ℝ) + (S₂.card : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hcard
      have hM0 : 0 ≤ max L (2 / (Real.pi * η)) := le_trans hL.le (le_max_left _ _)
      nlinarith
    · push Not at hhas
      have hno : ∀ x ∈ Set.Ioo a b,
          P.derivative.eval x ≠ η ∧ P.derivative.eval x ≠ -η ∧
            P.derivative.derivative.eval x ≠ 0 := fun x hx ↦
        ⟨fun h ↦ lt_irrefl b ((hhas x (hS x hx (Or.inl h)) hx.1).trans_lt hx.2),
         fun h ↦ lt_irrefl b ((hhas x (hS x hx (Or.inr (Or.inl h))) hx.1).trans_lt hx.2),
         fun h ↦ lt_irrefl b ((hhas x (hS x hx (Or.inr (Or.inr h))) hx.1).trans_lt hx.2)⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp only [intervalIntegral.integral_same, norm_zero]
        have : 0 ≤ max L (2 / (Real.pi * η)) := le_trans hL.le (le_max_left _ _)
        positivity
      have hM_ge1 : (1 : ℝ) ≤ (S.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
      have hP''_sign := const_sign_on_Icc_of_ne_zero_on_Ioo hlt
        P.derivative.derivative.continuous fun x hx ↦ (hno x hx).2.2
      have hP'_abs := const_sign_on_Icc_of_ne_zero_on_Ioo hlt
        (g := fun x ↦ |P.derivative.eval x| - η)
        (P.derivative.continuous.abs.sub continuous_const) fun x hx h0 ↦ by
          have habs : |P.derivative.eval x| = η := sub_eq_zero.mp h0
          rcases (abs_eq hη.le).mp habs with h | h
          · exact (hno x hx).1 h
          · exact (hno x hx).2.1 h
      rcases hP'_abs with hge | hle
      · have hge' : ∀ x ∈ Set.Icc a b, η ≤ |P.derivative.eval x| := fun x hx ↦ by
          linarith [hge x hx]
        calc ‖∫ x in a..b, CircleMethod.stdExp (P.eval x)‖
            ≤ 2 / (Real.pi * η) :=
              norm_integral_stdExp_poly_le_of_monotone P hab hη hge' hP''_sign
          _ ≤ max L (2 / (Real.pi * η)) := le_max_right _ _
          _ ≤ ((S.card : ℝ) + 1) * max L (2 / (Real.pi * η)) :=
              le_mul_of_one_le_left (le_trans hL.le (le_max_left _ _)) hM_ge1
      · have hle' : ∀ x ∈ Set.Icc a b, |P.derivative.eval x| ≤ η := fun x hx ↦ by
          linarith [hle x hx]
        have htriv : ‖∫ x in a..b, CircleMethod.stdExp (P.eval x)‖ ≤ b - a := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
            (a := a) (b := b) (f := fun x ↦ CircleMethod.stdExp (P.eval x))
            fun x _ ↦ (CircleMethod.norm_stdExp _).le
          simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h
        calc ‖∫ x in a..b, CircleMethod.stdExp (P.eval x)‖
            ≤ b - a := htriv
          _ ≤ L := hsub a b ha0 hlt hb1 hle'
          _ ≤ max L (2 / (Real.pi * η)) := le_max_left _ _
          _ ≤ ((S.card : ℝ) + 1) * max L (2 / (Real.pi * η)) :=
              le_mul_of_one_le_left (le_trans hL.le (le_max_left _ _)) hM_ge1

private lemma eq_C_of_derivative_eq_zero (q : ℝ[X]) (hq : q.derivative = 0) :
    q = C (q.coeff 0) := by
  refine Polynomial.eq_C_of_natDegree_eq_zero ?_
  by_contra hne
  have hpos : 0 < q.natDegree := Nat.pos_of_ne_zero hne
  have hcoeff := congr_arg (fun p : ℝ[X] ↦ p.coeff (q.natDegree - 1)) hq
  rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hpos] at hcoeff
  have hlc : q.leadingCoeff = 0 := by
    rcases mul_eq_zero.mp hcoeff with h | h
    · exact h
    · exfalso
      have : (0 : ℝ) < ((q.natDegree - 1 : ℕ) : ℝ) + 1 := by positivity
      linarith
  exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hpos) hlc

private lemma sublevel_length_le_of_lagrange {k r₀ : ℕ} (hk2 : 2 ≤ k) {C₀ M : ℝ}
    (hM_pos : 0 < M) {Q : ℝ[X]} (hr₀ : M ≤ |Q.coeff r₀|)
    (hLag_Q : ∀ (a b η : ℝ), 0 ≤ a → a < b → b ≤ 1 → 0 ≤ η →
      (∀ x ∈ Set.Icc a b, |Q.eval x| ≤ η) → |Q.coeff r₀| ≤ C₀ * (b - a) ^ (-((k - 1 : ℕ) : ℤ)) * η)
    {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) (hy1 : y ≤ 1)
    (hbd : ∀ t ∈ Set.Icc x y, |Q.eval t| ≤ M ^ (1 / (k : ℝ))) :
    y - x ≤ (max 1 C₀) ^ (1 / ((k - 1 : ℕ) : ℝ)) * M ^ (-(1 / (k : ℝ))) := by
  set η : ℝ := M ^ (1 / (k : ℝ))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hM_pos _
  have h1 := hr₀.trans (hLag_Q x y η hx0 hxy hy1 hη_pos.le hbd)
  have hxy_pos : 0 < y - x := sub_pos.mpr hxy
  have hpow : (y - x) ^ (k - 1) ≤ (max 1 C₀) * (η / M) := by
    have hz : (y - x) ^ (-((k - 1 : ℕ) : ℤ)) = ((y - x) ^ (k - 1))⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hz] at h1
    have hC₀_le : C₀ ≤ max 1 C₀ := le_max_right 1 C₀
    have h2 : M ≤ (max 1 C₀) * ((y - x) ^ (k - 1))⁻¹ * η := h1.trans (by gcongr)
    have hpos_pow : 0 < (y - x) ^ (k - 1) := pow_pos hxy_pos (k - 1)
    have h3 : (y - x) ^ (k - 1) * M ≤ (max 1 C₀) * η := by
      have hmul := mul_le_mul_of_nonneg_left h2 hpos_pow.le
      have hcancel : (y - x) ^ (k - 1) * ((max 1 C₀) * ((y - x) ^ (k - 1))⁻¹ * η) =
          (max 1 C₀) * η := by field_simp [hpos_pow.ne']
      linarith
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hM_pos).mpr h3
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr := Real.rpow_le_rpow (pow_nonneg hxy_pos.le _) hpow (one_div_nonneg.mpr hk1_pos.le)
  rw [← Real.rpow_natCast (y - x) (k - 1), ← Real.rpow_mul hxy_pos.le,
    mul_one_div_cancel hk1_pos.ne', Real.rpow_one] at hr
  refine hr.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  dsimp [η]
  rw [div_eq_mul_inv, ← Real.rpow_neg_one M, ← Real.rpow_add hM_pos, ← Real.rpow_mul hM_pos.le]
  congr 1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  rw [hcast]
  field_simp [hk_pos.ne', hk1_ne]
  ring

/-- **Vinogradov--Hua multivariate oscillatory integral decay**: for every degree `k ≥ 1`, there
exists `C > 0` such that for every `β : Fin k → ℝ`,
`‖polyOscIntegral k β‖ ≤ C * (1 + polyCoeffMax β) ^ (-(1 / (k : ℝ)))`. -/
theorem exists_norm_polyOscIntegral_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : Fin k → ℝ,
      ‖polyOscIntegral k β‖ ≤ C * (1 + polyCoeffMax β) ^ (-(1 / (k : ℝ))) := by
  classical
  obtain ⟨C₀, hC₀_pos, hLag⟩ := abs_coeff_le_of_forall_eval_le (k - 1)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let C₁ : ℝ := max (max 1 C₀) (2 / Real.pi)
  let Ck : ℝ := ((3 * k : ℕ) : ℝ) * (2 : ℝ) ^ (1 / (k : ℝ)) * C₁
  refine ⟨Ck, by positivity, fun β ↦ ?_⟩
  set M : ℝ := polyCoeffMax β
  by_cases hM1 : M ≤ 1
  · have hrpow : (2 : ℝ) ^ (-(1 / (k : ℝ))) ≤ (1 + M) ^ (-(1 / (k : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [polyCoeffMax_nonneg β]) (by linarith)
        (neg_nonpos.mpr (by positivity))
    have hC_ge : (2 : ℝ) ^ (1 / (k : ℝ)) ≤ Ck := by
      have h3k : (1 : ℝ) ≤ ((3 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * k)
      have hC1 : (1 : ℝ) ≤ C₁ := le_trans (le_max_left 1 C₀) (le_max_left _ _)
      calc (2 : ℝ) ^ (1 / (k : ℝ))
          = 1 * (2 : ℝ) ^ (1 / (k : ℝ)) * 1 := by ring
        _ ≤ ((3 * k : ℕ) : ℝ) * (2 : ℝ) ^ (1 / (k : ℝ)) * C₁ :=
            mul_le_mul (mul_le_mul_of_nonneg_right h3k (by positivity)) hC1
              zero_le_one (by positivity)
    calc ‖polyOscIntegral k β‖
        ≤ 1 := norm_polyOscIntegral_le_one k β
      _ = (2 : ℝ) ^ (1 / (k : ℝ)) * (2 : ℝ) ^ (-(1 / (k : ℝ))) := by
          rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
      _ ≤ Ck * (1 + M) ^ (-(1 / (k : ℝ))) :=
          mul_le_mul hC_ge hrpow (by positivity) (by positivity)
  push Not at hM1
  have hM_pos : 0 < M := lt_trans zero_lt_one hM1
  let P : ℝ[X] := phasePoly β
  have hP'_deg : P.derivative.natDegree ≤ k - 1 := by
    have hP_deg : P.natDegree ≤ k := natDegree_phasePoly_le β
    rcases eq_or_ne P.natDegree 0 with h0 | hne
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C,
        Polynomial.natDegree_zero]; omega
    · have := Polynomial.natDegree_derivative_lt hne; omega
  obtain ⟨r₀, hr₀⟩ := exists_le_abs_coeff_deriv_phasePoly (β := β) hM_pos
  have hEq : polyOscIntegral k β = ∫ x in (0 : ℝ)..1, CircleMethod.stdExp (P.eval x) := by
    rw [polyOscIntegral_def]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [eval_phasePoly]
  rw [hEq]
  have h1M : (2 * M) ^ (-(1 / (k : ℝ))) ≤ (1 + M) ^ (-(1 / (k : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr (by positivity))
  have h2c : (2 : ℝ) ^ (1 / (k : ℝ)) * (2 : ℝ) ^ (-(1 / (k : ℝ))) = 1 := by
    rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
  by_cases hP''0 : P.derivative.derivative = 0
  · have hP'_c : P.derivative = C (P.derivative.coeff 0) := eq_C_of_derivative_eq_zero _ hP''0
    have hM_le_c0 : M ≤ |P.derivative.coeff 0| := by
      rcases r₀ with _ | r₀
      · exact hr₀
      · rw [hP'_c, Polynomial.coeff_C_succ, abs_zero] at hr₀; linarith
    have hibp := norm_integral_stdExp_poly_le_of_monotone P zero_le_one hM_pos
      (fun _ _ ↦ by rw [hP'_c, Polynomial.eval_C]; exact hM_le_c0)
      (Or.inl fun _ _ ↦ by rw [hP''0, Polynomial.eval_zero])
    have hM_inv : M ^ (-(1 : ℝ)) ≤ M ^ (-(1 / (k : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hM1.le (by
        have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le
        linarith)
    calc ‖∫ x in (0 : ℝ)..1, CircleMethod.stdExp (P.eval x)‖
        ≤ 2 / (Real.pi * M) := hibp
      _ = (2 / Real.pi) * M ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
      _ ≤ (2 / Real.pi) * M ^ (-(1 / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hM_inv (by positivity)
      _ ≤ Ck * (2 * M) ^ (-(1 / (k : ℝ))) := by
          rw [Real.mul_rpow zero_le_two hM_pos.le, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h2pi : 2 / Real.pi ≤ C₁ := le_max_right _ _
          have h3k : (1 : ℝ) ≤ ((3 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * k)
          dsimp [Ck]
          rw [show ((3 * k : ℕ) : ℝ) * (2 : ℝ) ^ (1 / (k : ℝ)) * C₁ * (2 : ℝ) ^ (-(1 / (k : ℝ))) =
              ((3 * k : ℕ) : ℝ) * C₁ * ((2 : ℝ) ^ (1 / (k : ℝ)) * (2 : ℝ) ^ (-(1 / (k : ℝ)))) by
                ring, h2c, mul_one]
          exact (mul_one (2 / Real.pi)).symm.le.trans
            (by simpa [mul_comm] using mul_le_mul h3k h2pi (by positivity) (by positivity))
      _ ≤ Ck * (1 + M) ^ (-(1 / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left h1M (by positivity)
  have hk2 : 2 ≤ k := by
    by_contra hlt2
    obtain rfl : k = 1 := by omega
    have h0 := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP'_deg)
    exact hP''0 (by rw [h0, Polynomial.derivative_C])
  set η : ℝ := M ^ (1 / (k : ℝ))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hM_pos _
  set L : ℝ := (max 1 C₀) ^ (1 / ((k - 1 : ℕ) : ℝ)) * M ^ (-(1 / (k : ℝ)))
  have hL_pos : 0 < L := by positivity
  have hsub : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 →
      (∀ t ∈ Set.Icc x y, |P.derivative.eval t| ≤ η) → y - x ≤ L :=
    fun x y hx0 hxy hy1 hbd ↦
      sublevel_length_le_of_lagrange hk2 hM_pos hr₀
        (fun a b η' ha hb hb1 hη' hbd' ↦ hLag P.derivative hP'_deg a b η' ha hb hb1 hη' hbd' r₀)
        hx0 hxy hy1 hbd
  have hP'_ne_const : ∀ c : ℝ, P.derivative - C c ≠ 0 := fun c h0 ↦
    hP''0 (by rw [sub_eq_zero.mp h0, Polynomial.derivative_C])
  let S : Finset ℝ :=
    (P.derivative - C η).roots.toFinset ∪ (P.derivative + C η).roots.toFinset ∪
      P.derivative.derivative.roots.toFinset
  have hS_card : S.card ≤ 3 * k - 1 := by
    have h1 : (P.derivative - C η).roots.toFinset.card ≤ k - 1 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (by simpa using hP'_deg)))
    have h2 : (P.derivative + C η).roots.toFinset.card ≤ k - 1 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        ((Polynomial.natDegree_add_le _ _).trans (by simpa using hP'_deg)))
    have h3 : P.derivative.derivative.roots.toFinset.card ≤ k - 1 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        ((Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans hP'_deg)))
    have hu1 := Finset.card_union_le
      ((P.derivative - C η).roots.toFinset ∪ (P.derivative + C η).roots.toFinset)
      P.derivative.derivative.roots.toFinset
    have hu2 := Finset.card_union_le (P.derivative - C η).roots.toFinset
      (P.derivative + C η).roots.toFinset
    dsimp [S]
    omega
  have hS_mem : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      P.derivative.eval x = η ∨ P.derivative.eval x = -η ∨
        P.derivative.derivative.eval x = 0 → x ∈ S := by
    intro x _ hcrit
    rcases hcrit with h1 | h2 | h3
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP'_ne_const η), Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_C, h1, sub_self]
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      have hne : P.derivative + C η ≠ 0 := by simpa [sub_eq_add_neg] using hP'_ne_const (-η)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
        Polynomial.eval_add, Polynomial.eval_C, h2, neg_add_cancel]
    · refine Finset.mem_union_right _ ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP''0, Polynomial.IsRoot]
      exact h3
  have hcut := norm_integral_stdExp_poly_le_of_cuts P hη_pos hL_pos hsub S 0 1 le_rfl zero_le_one
    le_rfl hS_mem
  have hmax_le : max L (2 / (Real.pi * η)) ≤ C₁ * M ^ (-(1 / (k : ℝ))) := by
    rw [max_le_iff]
    constructor
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hbase_le : (max 1 C₀) ^ (1 / ((k - 1 : ℕ) : ℝ)) ≤ max 1 C₀ := by
        conv_rhs => rw [← Real.rpow_one (max 1 C₀)]
        exact Real.rpow_le_rpow_of_exponent_le (le_max_left 1 C₀)
          (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k - 1)) (by positivity))
      exact hbase_le.trans (le_max_left _ _)
    · have h2pi : 2 / (Real.pi * η) = (2 / Real.pi) * M ^ (-(1 / (k : ℝ))) := by
        dsimp [η]; rw [Real.rpow_neg hM_pos.le]; ring
      rw [h2pi]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hcardR : (S.card : ℝ) + 1 ≤ ((3 * k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : S.card + 1 ≤ 3 * k)
  calc ‖∫ x in (0 : ℝ)..1, CircleMethod.stdExp (P.eval x)‖
      ≤ ((S.card : ℝ) + 1) * max L (2 / (Real.pi * η)) := hcut
    _ ≤ ((3 * k : ℕ) : ℝ) * (C₁ * M ^ (-(1 / (k : ℝ)))) :=
        mul_le_mul hcardR hmax_le (le_trans hL_pos.le (le_max_left _ _)) (by positivity)
    _ = Ck * (2 * M) ^ (-(1 / (k : ℝ))) := by
        dsimp [Ck]
        rw [Real.mul_rpow zero_le_two hM_pos.le]
        linear_combination ((3 * k : ℕ) : ℝ) * C₁ * M ^ (-(1 / (k : ℝ))) * h2c.symm
    _ ≤ Ck * (1 + M) ^ (-(1 / (k : ℝ))) :=
        mul_le_mul_of_nonneg_left h1M (by positivity)

/-! ### Part 2: Global $L^{2t}(\mathbb{R}^k)$ integrability of `polyOscIntegral` -/

private lemma integrable_one_add_abs_rpow_neg {p : ℝ} (hp : 1 < p) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-p)) := by
  have hcont : Continuous (fun x : ℝ ↦ (1 + |x|) ^ (-p)) :=
    Continuous.rpow (continuous_const.add continuous_abs) continuous_const fun x ↦
      Or.inl (by linarith [abs_nonneg x])
  let g : ℝ → ℝ := (Set.Ioi (1 : ℝ)).indicator (fun t ↦ t ^ (-p))
  have hg : Integrable g :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).integrable_indicator measurableSet_Ioi
  have hmid : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ))) :=
    (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine ((hmid.add hg).add hg.comp_neg).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦
    Set.indicator_nonneg (fun u hu ↦ Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hu)) _) t
  have hm_nonneg : 0 ≤ (Set.Icc (-1 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) x :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  by_cases hx1 : |x| ≤ 1
  · have hmem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx1
    have hle1 : (1 + |x|) ^ (-p) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [abs_nonneg x])
        (neg_nonpos.mpr (by linarith))
    have hind : (Set.Icc (-1 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) x = 1 :=
      Set.indicator_of_mem hmem _
    linarith [hg_nonneg x, hg_nonneg (-x)]
  · push Not at hx1
    rcases lt_or_ge 0 x with hpos | hneg
    · rw [abs_of_pos hpos] at hx1 ⊢
      have hind : g x = x ^ (-p) := Set.indicator_of_mem hx1 _
      have hle : (1 + x) ^ (-p) ≤ x ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hpos (by linarith) (neg_nonpos.mpr (by linarith))
      linarith [hm_nonneg, hg_nonneg (-x)]
    · have hnx : 1 < -x := by rw [abs_of_nonpos hneg] at hx1; exact hx1
      have hind : g (-x) = (-x) ^ (-p) := Set.indicator_of_mem hnx _
      rw [abs_of_nonpos hneg]
      have hle : (1 + -x) ^ (-p) ≤ (-x) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr (by linarith))
      linarith [hm_nonneg, hg_nonneg x]

/-- For every degree $k \ge 1$ and exponent $t \in \mathbb{N}$ with $k^2 < 2t$, the $2t$-th power
of `‖polyOscIntegral k β‖` is integrable over $\mathbb{R}^k$. -/
theorem integrable_norm_polyOscIntegral_pow {k t : ℕ} (hk : 1 ≤ k) (ht : k ^ 2 < 2 * t) :
    Integrable (fun β : Fin k → ℝ ↦ ‖polyOscIntegral k β‖ ^ (2 * t)) := by
  obtain ⟨Ck, hCk_pos, hCk⟩ := exists_norm_polyOscIntegral_le hk
  set p : ℝ := ((2 * t : ℕ) : ℝ) / ((k ^ 2 : ℕ) : ℝ)
  have hk2_pos : (0 : ℝ) < ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hk 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hp1 : 1 < p := (one_lt_div hk2_pos).mpr (by exact_mod_cast ht)
  have h1d : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-p)) := integrable_one_add_abs_rpow_neg hp1
  have hprod : Integrable (fun β : Fin k → ℝ ↦ ∏ j : Fin k, (1 + |β j|) ^ (-p)) :=
    Integrable.fintype_prod (f := fun _ : Fin k ↦ fun x : ℝ ↦ (1 + |x|) ^ (-p)) fun _ ↦ h1d
  refine (hprod.const_mul (Ck ^ (2 * t))).mono'
    ((continuous_polyOscIntegral k).norm.pow (2 * t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun β ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have hbase : ‖polyOscIntegral k β‖ ^ (2 * t) ≤
      Ck ^ (2 * t) * ((1 + polyCoeffMax β) ^ (-(1 / (k : ℝ)))) ^ (2 * t) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hCk β) (2 * t)
  have h1M_pos : 0 < 1 + polyCoeffMax β := by linarith [polyCoeffMax_nonneg β]
  have hrpow_eq : ((1 + polyCoeffMax β) ^ (-(1 / (k : ℝ)))) ^ (2 * t) =
      ∏ _j : Fin k, (1 + polyCoeffMax β) ^ (-p) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast ((1 + polyCoeffMax β) ^ _) (2 * t),
      ← Real.rpow_mul h1M_pos.le,
      ← Real.rpow_natCast ((1 + polyCoeffMax β) ^ (-p)) k,
      ← Real.rpow_mul h1M_pos.le]
    congr 1
    dsimp [p]
    push_cast
    field_simp [hk_pos.ne']
  have hcoord : (∏ _j : Fin k, (1 + polyCoeffMax β) ^ (-p)) ≤
      ∏ j : Fin k, (1 + |β j|) ^ (-p) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [abs_le_polyCoeffMax β j]) (neg_nonpos.mpr (by positivity))
  exact hbase.trans (by rw [hrpow_eq]; exact mul_le_mul_of_nonneg_left hcoord (by positivity))

end Papers.arxiv_2107_14536
