module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Kurpisz, Aaron Potechin, Elias Wirth,
   "SoS Certification for Symmetric Quadratic Functions and Its Connection to Constrained
   Boolean Hypercube Optimization", arXiv:2107.04100, https://arxiv.org/abs/2107.04100, DOI:
   https://doi.org/10.1287/moor.2024.0422. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.MarkovLukacs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevExterior
import PaperLib.Optimization.SumOfSquares.BooleanHypercube
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Univariate Amplifier Polynomial $s_2$ for Symmetric Quadratic Functions

This module formalizes Section 3.1.2 ("Constructing the polynomial $s_2(x)$") of Kurpisz,
Potechin, and Wirth (`arXiv:2107.04100`), constructing the degree-$O(\sqrt{k n} \log n)$
univariate sum-of-squares polynomial `Papers.arxiv_2107_04100.sqfPolyS2` used to suppress tail
growth on
$[2k - 1, n]$ while staying at least $1$ on $[k - 1, k]$ and at most $1$ on
$[0, k - 1] \cup [k, 2k - 1]$:

1. **Shifted squared Chebyshev polynomial `sqfChebyshevH`**: for $C = e^{8\sqrt{3}}$
   (`sqfConstC`) and $2 \le k$ with $2k \le n + 1$, the polynomial
   $H_k(x) = T_{\lfloor \sqrt{n / k} \rfloor}(2x / n - 1 - 2(2k - 1)/n)^2$ is a univariate
   sum of squares of half-degree $\lfloor \sqrt{n / k} \rfloor$ that maps $[2k - 1, n]$ into
   $[0, 1]$, has strictly negative derivative on $[0, 2k - 1]$, satisfies $H_k(0) \le C$ and
   $H_k(k - 1) < C$, and satisfies $H_k(k) \ge 3 / 2$.
2. **Polynomial amplifier `sqfAmplifierP`**: for $3 / 2 \le a < b < C$, the polynomial
   $p_{a,b,C}(x) = (1 - (x - a)(x - b) / C^2)^{4 \lceil C^2 \rceil}$ is a sum of squares of
   degree at most $8 \lceil C^2 \rceil$ satisfying $p_{a,b,C} \ge 1$ on $[a, b]$,
   $|p_{a,b,C}| \le 1 / 2$ on $[0, 1]$, and $|p_{a,b,C}| \le 1$ on $[0, a] \cup [b, C]$.
3. **Composite sum-of-squares polynomial `sqfPolyS2`**: for $2 \le k$ and $2 \le n$, composing
   `sqfAmplifierP` with `sqfChebyshevH` and raising to $40 \lceil k \log_2 n \rceil$ when
   $2k \le n + 1$ (and using an explicit degree-$4$ square when $2k > n + 1$, where
   $[2k - 1, n] = \emptyset$) yields a univariate sum-of-squares polynomial of half-degree at
   most $O(\sqrt{k n} \log n)$ satisfying all required interval bounds across all $2 \le k \le n$.
4. **Machine-checked source-errata counterexamples at $k = 1$**: refutations showing that
   $H_1(1) = 1 < 3 / 2$ at $n = 4$ and that no polynomial $s_2 \in \mathbb{R}[X]$ can satisfy the
   simultaneous $k = 1$ requirements $s_2 \ge 1$ on $[0, 1]$ and $s_2 \le n^{-40}$ on $[1, n]$
   for any $n \ge 2$.

## Main declarations

- Chebyshev building block: `Papers.arxiv_2107_04100.sqfConstC`,
  `Papers.arxiv_2107_04100.sqfConstC_def`,
  `Papers.arxiv_2107_04100.sqfConstC_pos`, `Papers.arxiv_2107_04100.two_lt_sqfConstC`,
  `Papers.arxiv_2107_04100.sqfChebyshevH`,
  `Papers.arxiv_2107_04100.sqfChebyshevH_def`, `Papers.arxiv_2107_04100.eval_sqfChebyshevH`,
  `Papers.arxiv_2107_04100.isUniBoundedSOS_sqfChebyshevH`,
  `Papers.arxiv_2107_04100.sqfChebyshevH_mem_Icc_zero_one`,
  `Papers.arxiv_2107_04100.deriv_sqfChebyshevH_neg`,
  `Papers.arxiv_2107_04100.strictAntiOn_sqfChebyshevH`,
  `Papers.arxiv_2107_04100.eval_zero_sqfChebyshevH_le`,
  `Papers.arxiv_2107_04100.eval_sub_one_sqfChebyshevH_lt`,
  `Papers.arxiv_2107_04100.three_halves_le_eval_sqfChebyshevH`.
- Amplifier polynomial: `Papers.arxiv_2107_04100.sqfAmplifierP`,
  `Papers.arxiv_2107_04100.sqfAmplifierP_def`,
  `Papers.arxiv_2107_04100.eval_sqfAmplifierP`,
  `Papers.arxiv_2107_04100.isUniBoundedSOS_sqfAmplifierP`,
  `Papers.arxiv_2107_04100.natDegree_sqfAmplifierP_le`,
  `Papers.arxiv_2107_04100.one_le_eval_sqfAmplifierP`,
  `Papers.arxiv_2107_04100.abs_eval_sqfAmplifierP_le_half`,
  `Papers.arxiv_2107_04100.abs_eval_sqfAmplifierP_le_one`.
- Composite polynomial $s_2$: `Papers.arxiv_2107_04100.sqfConstS2Deg`,
  `Papers.arxiv_2107_04100.sqfConstS2Deg_def`,
  `Papers.arxiv_2107_04100.sqfConstS2Deg_pos`, `Papers.arxiv_2107_04100.sqfPolyS2`,
  `Papers.arxiv_2107_04100.sqfPolyS2_def`,
  `Papers.arxiv_2107_04100.eval_sqfPolyS2`,
  `Papers.arxiv_2107_04100.exists_isUniBoundedSOS_sqfPolyS2`,
  `Papers.arxiv_2107_04100.one_le_eval_sqfPolyS2`,
  `Papers.arxiv_2107_04100.eval_sqfPolyS2_le_one`,
  `Papers.arxiv_2107_04100.eval_sqfPolyS2_le_inv_pow`,
  `Papers.arxiv_2107_04100.sqfPolyS2_four_two_witness`.
- Source-errata counterexamples: `Papers.arxiv_2107_04100.erratum_sqfChebyshevH_k_eq_one`,
  `Papers.arxiv_2107_04100.erratum_sqfPolyS2_impossible_at_k_eq_one`.

## Source correspondence

- `arxiv.tex`, Section 3.1.2 (lines 617–712):
  - `` (lines 630–668): `sqfConstC`, `sqfChebyshevH`,
    `isUniBoundedSOS_sqfChebyshevH`, `sqfChebyshevH_mem_Icc_zero_one`,
    `deriv_sqfChebyshevH_neg`, `strictAntiOn_sqfChebyshevH`, `eval_zero_sqfChebyshevH_le`,
    `eval_sub_one_sqfChebyshevH_lt`, `three_halves_le_eval_sqfChebyshevH`.
  - Amplifier lemma (lines 670–689): `sqfAmplifierP`, `isUniBoundedSOS_sqfAmplifierP`,
    `natDegree_sqfAmplifierP_le`, `one_le_eval_sqfAmplifierP`,
    `abs_eval_sqfAmplifierP_le_half`, `abs_eval_sqfAmplifierP_le_one`.
  - `` and `` (lines
    619–627 and 690–710): `sqfConstS2Deg`, `sqfPolyS2`, `exists_isUniBoundedSOS_sqfPolyS2`,
    `one_le_eval_sqfPolyS2`, `eval_sqfPolyS2_le_one`, `eval_sqfPolyS2_le_inv_pow`.

## Formalization Notes

- **Erratum at $k = 1$ in `` (`arxiv.tex` lines 619–627) and
  `` (`arxiv.tex` lines 630–637)**:
  1. `` quantifies over
     $k \in \{0, \dots, \lceil n / 2 \rceil\}$ and claims $H_k(k) \ge 3 / 2$, although its proof on
     line 662 explicitly uses $k \ge 2$ (and $k = 0$ divides by zero in $\sqrt{n / k}$). At
     $n = 4, k = 1$, $H_1(1) = T_2(-1)^2 = 1 < 3 / 2$
     (`Papers.arxiv_2107_04100.erratum_sqfChebyshevH_k_eq_one`). Moreover,
     `` also uses an informal non-integer index $\sqrt{n / k}$
     on $T$, formalized here cleanly via $\lfloor \sqrt{n / k} \rfloor$ across all four small- and
     large-degree regimes.
  2. `` quantifies over all $k \in [n]$, but at $k = 1$ (with
     $n \ge 2$) the conditions $s_2(x) \ge 1$ on $[k - 1, k] = [0, 1]$ and $s_2(x) \le n^{-40k}$ on
     $[2k - 1, n] = [1, n]$ contradict each other at the common endpoint $x = 1$, since
     $1 \le s_2(1) \le n^{-40} < 1$
     (`Papers.arxiv_2107_04100.erratum_sqfPolyS2_impossible_at_k_eq_one`).
     For $k = 1$, $(x - k + 1)(x - k) = x(x - 1)$ already equals $s_1(x)$ directly (`arxiv.tex`
     line 525), so $s_2$ is only needed for $k \ge 2$. In addition, for $2 \le k \le n$ with
     $2k > n + 1$, the source proof only defines $s_2$ up to $\lceil n / 2 \rceil$; `sqfPolyS2`
     supplies an explicit degree-$4$ square handling $2k > n + 1$ as well.
-/

@[expose] public section

namespace Papers.arxiv_2107_04100

open Polynomial
open scoped Polynomial

/-! ### Section 1: Shifted Squared Chebyshev Polynomial `sqfChebyshevH` -/

section ChebyshevH

/-- Universal upper-bound constant $e^{8\sqrt{3}}$ bounding `(sqfChebyshevH n k).eval 0`. -/
noncomputable def sqfConstC : ℝ :=
  Real.exp (8 * Real.sqrt 3)

/-- Definitional unfolding of `sqfConstC`. -/
lemma sqfConstC_def : sqfConstC = Real.exp (8 * Real.sqrt 3) :=
  rfl

/-- `sqfConstC` is strictly positive. -/
theorem sqfConstC_pos : 0 < sqfConstC := by
  rw [sqfConstC_def]
  exact Real.exp_pos _

/-- `sqfConstC` is strictly greater than `2`. -/
theorem two_lt_sqfConstC : 2 < sqfConstC := by
  rw [sqfConstC_def]
  have hsqrt : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hexp : 8 * Real.sqrt 3 + 1 ≤ Real.exp (8 * Real.sqrt 3) := Real.add_one_le_exp _
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- The shifted squared Chebyshev polynomial
$H_k(x) = T_{\lfloor \sqrt{n / k} \rfloor}(2x / n - (1 + 2(2k - 1)/n))^2$. -/
noncomputable def sqfChebyshevH (n k : ℕ) : ℝ[X] :=
  ((Polynomial.Chebyshev.T ℝ (Nat.floor (Real.sqrt ((n : ℝ) / (k : ℝ))))).comp
    (Polynomial.C (2 / (n : ℝ)) * Polynomial.X -
      Polynomial.C (1 + 2 * (2 * (k : ℝ) - 1) / (n : ℝ)))) ^ 2

/-- Definitional unfolding of `sqfChebyshevH`. -/
lemma sqfChebyshevH_def (n k : ℕ) :
    sqfChebyshevH n k =
      ((Polynomial.Chebyshev.T ℝ (Nat.floor (Real.sqrt ((n : ℝ) / (k : ℝ))))).comp
        (Polynomial.C (2 / (n : ℝ)) * Polynomial.X -
          Polynomial.C (1 + 2 * (2 * (k : ℝ) - 1) / (n : ℝ)))) ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `sqfChebyshevH n k`. -/
@[simp, grind =]
theorem eval_sqfChebyshevH (n k : ℕ) (x : ℝ) :
    (sqfChebyshevH n k).eval x =
      ((Polynomial.Chebyshev.T ℝ (Nat.floor (Real.sqrt ((n : ℝ) / (k : ℝ))))).eval
        (2 / (n : ℝ) * x - (1 + 2 * (2 * (k : ℝ) - 1) / (n : ℝ)))) ^ 2 := by
  simp [sqfChebyshevH_def]

/-- For all `n, k : ℕ`, `sqfChebyshevH n k` is a univariate sum of squares of half-degree bound
`⌊√(n / k)⌋₊`. -/
theorem isUniBoundedSOS_sqfChebyshevH (n k : ℕ) :
    Optimization.SumOfSquares.IsUniBoundedSOS
      (Nat.floor (Real.sqrt ((n : ℝ) / (k : ℝ)))) (sqfChebyshevH n k) := by
  rw [sqfChebyshevH_def]
  refine Optimization.SumOfSquares.IsUniBoundedSOS.sq ?_
  set d : ℕ := Nat.floor (Real.sqrt ((n : ℝ) / (k : ℝ)))
  set q : ℝ[X] :=
    Polynomial.C (2 / (n : ℝ)) * Polynomial.X -
      Polynomial.C (1 + 2 * (2 * (k : ℝ) - 1) / (n : ℝ))
  have hq : q.natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  calc
    ((Polynomial.Chebyshev.T ℝ d).comp q).natDegree
        ≤ (Polynomial.Chebyshev.T ℝ d).natDegree * q.natDegree := natDegree_comp_le
    _ ≤ d * 1 := by
        rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left d hq
    _ = d := Nat.mul_one d

private lemma three_le_of_sqf_params {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n + 1) :
    3 ≤ n ∧ k + 1 ≤ n ∧ 1 ≤ Nat.floor (Real.sqrt ((n : ℝ) / (k : ℝ))) := by
  have hn3 : 3 ≤ n := by omega
  have hkn1 : k + 1 ≤ n := by omega
  refine ⟨hn3, hkn1, ?_⟩
  rw [Nat.one_le_floor_iff, Real.one_le_sqrt]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [ one_le_div hk_pos]
  exact_mod_cast (by omega : k ≤ n)

/-- For `2 ≤ k` and `2 * k ≤ n + 1`, `sqfChebyshevH n k` takes values in `[0, 1]` on
`[2 * k - 1, n]`. -/
theorem sqfChebyshevH_mem_Icc_zero_one {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n + 1) :
    ∀ x ∈ Set.Icc (2 * (k : ℝ) - 1) (n : ℝ), (sqfChebyshevH n k).eval x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hn3, _, _⟩ := three_le_of_sqf_params hk hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k_le : 2 * (k : ℝ) - 1 ≤ (n : ℝ) := by
    have hcast : (2 * k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hkn
    linarith
  have h2k_pos : 0 < 2 * (k : ℝ) - 1 := by
    have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  intro x hx
  rw [eval_sqfChebyshevH]
  refine ⟨sq_nonneg _, ?_⟩
  set y : ℝ := 2 / (n : ℝ) * x - (1 + 2 * (2 * (k : ℝ) - 1) / (n : ℝ))
  have hy_ge : -1 ≤ y := by
    dsimp [y]
    have hdiff : 0 ≤ 2 * (x - (2 * (k : ℝ) - 1)) / (n : ℝ) :=
      div_nonneg (by linarith [hx.1]) hn_pos.le
    have hid : 2 / (n : ℝ) * x - (1 + 2 * (2 * (k : ℝ) - 1) / (n : ℝ)) =
        -1 + 2 * (x - (2 * (k : ℝ) - 1)) / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    linarith
  have hy_le : y ≤ 1 := by
    dsimp [y]
    have hid : 2 / (n : ℝ) * x - (1 + 2 * (2 * (k : ℝ) - 1) / (n : ℝ)) =
        1 - 2 * ((n : ℝ) - x) / (n : ℝ) - 2 * (2 * (k : ℝ) - 1) / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    have h1 : 0 ≤ 2 * ((n : ℝ) - x) / (n : ℝ) := div_nonneg (by linarith [hx.2]) hn_pos.le
    have h2 : 0 ≤ 2 * (2 * (k : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) hn_pos.le
    linarith
  have hmem := Polynomial.Chebyshev.eval_T_real_mem_Icc
    (Nat.floor (Real.sqrt ((n : ℝ) / (k : ℝ)))) ⟨hy_ge, hy_le⟩
  nlinarith [hmem.1, hmem.2]

/-- For `2 ≤ k` and `2 * k ≤ n + 1`, the derivative of `x ↦ (sqfChebyshevH n k).eval x` is strictly
negative at every point of `[0, 2 * k - 1]`. -/
theorem deriv_sqfChebyshevH_neg {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n + 1) :
    ∀ x ∈ Set.Icc (0 : ℝ) (2 * (k : ℝ) - 1),
      deriv (fun y ↦ (sqfChebyshevH n k).eval y) x < 0 := by
  obtain ⟨hn3, _, hd1⟩ := three_le_of_sqf_params hk hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set d : ℕ := Nat.floor (Real.sqrt ((n : ℝ) / (k : ℝ)))
  set g : ℝ → ℝ := fun z ↦ (Polynomial.Chebyshev.T ℝ d).eval z ^ 2
  set L : ℝ → ℝ := fun y ↦ 2 / (n : ℝ) * y - (1 + 2 * (2 * (k : ℝ) - 1) / (n : ℝ))
  intro x hx
  have hfun : (fun y ↦ (sqfChebyshevH n k).eval y) = g ∘ L := by
    ext y
    exact eval_sqfChebyshevH n k y
  have hg_diff : DifferentiableAt ℝ g (L x) := by
    have hg_eq : g = fun z ↦ ((Polynomial.Chebyshev.T ℝ d) ^ 2).eval z := by
      ext z; simp [g]
    rw [hg_eq]
    exact ((Polynomial.Chebyshev.T ℝ d) ^ 2).differentiableAt
  have hL_has : HasDerivAt L (2 / (n : ℝ)) x := by
    convert ((hasDerivAt_id x).const_mul (2 / (n : ℝ))).sub_const
      (1 + 2 * (2 * (k : ℝ) - 1) / (n : ℝ)) using 1
    · ext y; dsimp [L, id]
    · ring
  have hcomp : HasDerivAt (g ∘ L) (deriv g (L x) * (2 / (n : ℝ))) x :=
    hg_diff.hasDerivAt.comp x hL_has
  rw [hfun, hcomp.deriv]
  have hLx : L x ≤ -1 := by
    dsimp [L]
    have hid : 2 / (n : ℝ) * x - (1 + 2 * (2 * (k : ℝ) - 1) / (n : ℝ)) =
        -1 - 2 * ((2 * (k : ℝ) - 1) - x) / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    have hnonneg : 0 ≤ 2 * ((2 * (k : ℝ) - 1) - x) / (n : ℝ) :=
      div_nonneg (by linarith [hx.2]) hn_pos.le
    linarith
  have hg_neg : deriv g (L x) < 0 :=
    Polynomial.Chebyshev.deriv_eval_T_sq_neg_of_le_neg_one hd1 hLx
  have hslope_pos : (0 : ℝ) < 2 / (n : ℝ) := by positivity
  exact mul_neg_of_neg_of_pos hg_neg hslope_pos

/-- For `2 ≤ k` and `2 * k ≤ n + 1`, `x ↦ (sqfChebyshevH n k).eval x` is strictly antitone on
`[0, 2 * k - 1]`. -/
theorem strictAntiOn_sqfChebyshevH {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n + 1) :
    StrictAntiOn (fun x ↦ (sqfChebyshevH n k).eval x) (Set.Icc (0 : ℝ) (2 * (k : ℝ) - 1)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) (sqfChebyshevH n k).continuous.continuousOn
    fun x hx ↦ deriv_sqfChebyshevH_neg hk hkn x (interior_subset hx)

/-- For `2 ≤ k` and `2 * k ≤ n + 1`, `(sqfChebyshevH n k).eval 0` is bounded above by
`sqfConstC`. -/
theorem eval_zero_sqfChebyshevH_le {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n + 1) :
    (sqfChebyshevH n k).eval 0 ≤ sqfConstC := by
  obtain ⟨hn3, _, _⟩ := three_le_of_sqf_params hk hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set d : ℕ := Nat.floor (Real.sqrt ((n : ℝ) / (k : ℝ)))
  have hd_le : (d : ℝ) ≤ Real.sqrt ((n : ℝ) / (k : ℝ)) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  set c : ℝ := 4 * (k : ℝ) - 2
  have hc_nonneg : 0 ≤ c := by dsimp [c]; linarith
  have heval0 : (sqfChebyshevH n k).eval 0 =
      (Polynomial.Chebyshev.T ℝ d).eval (-1 - c / (n : ℝ)) ^ 2 := by
    rw [eval_sqfChebyshevH]
    congr 2
    dsimp [c]
    field_simp [hn_pos.ne']
    ring
  rw [heval0, sqfConstC_def]
  rcases le_or_gt c (n : ℝ) with hcn | hnc
  · have hT := Polynomial.Chebyshev.eval_T_neg_one_sub_div_sq_le (d := d) hc_nonneg hcn hn_pos
    set t : ℝ := 2 * Real.sqrt (2 * c / (n : ℝ))
    have ht_nonneg : 0 ≤ t := by positivity
    have hev : (-1 - t) ^ (2 * d) = (1 + t) ^ (2 * d) := by
      rw [show -1 - t = -(1 + t) by ring, (even_two_mul d).neg_pow]
    have hexp1 : (1 + t) ^ (2 * d) ≤ Real.exp ((2 * d : ℕ) * t) := by
      calc
        (1 + t) ^ (2 * d) = (t + 1) ^ (2 * d) := by ring
        _ ≤ (Real.exp t) ^ (2 * d) :=
            pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp t) (2 * d)
        _ = Real.exp ((2 * d : ℕ) * t) := (Real.exp_nat_mul t (2 * d)).symm
    have hprod_le : (2 * d : ℕ) * t ≤ 8 * Real.sqrt 3 := by
      have h1 : ((2 * d : ℕ) : ℝ) * t ≤
          4 * (Real.sqrt ((n : ℝ) / (k : ℝ)) * Real.sqrt (2 * c / (n : ℝ))) := by
        dsimp [t]
        push_cast
        nlinarith [Real.sqrt_nonneg (2 * c / (n : ℝ)), hd_le]
      have hmul_sqrt : Real.sqrt ((n : ℝ) / (k : ℝ)) * Real.sqrt (2 * c / (n : ℝ)) =
          Real.sqrt (2 * c / (k : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [hn_pos.ne', hk_pos.ne']
      have h2ck : 2 * c / (k : ℝ) ≤ 12 := by
        rw [div_le_iff₀ hk_pos]
        dsimp [c]
        linarith
      have hsqrt12 : 4 * Real.sqrt (2 * c / (k : ℝ)) ≤ 8 * Real.sqrt 3 := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
        linarith
      linarith
    exact hT.trans (hev.le.trans (hexp1.trans (Real.exp_le_exp.mpr hprod_le)))
  · have hT := Polynomial.Chebyshev.eval_T_neg_one_sub_div_sq_le_of_le (d := d) hn_pos hnc.le
    set u : ℝ := 3 * c / (n : ℝ)
    have hu_nonneg : 0 ≤ u := by positivity
    have hev : (-1 - 3 * c / (n : ℝ)) ^ (2 * d) = (1 + u) ^ (2 * d) := by
      dsimp [u]
      rw [show -1 - 3 * c / (n : ℝ) = -(1 + 3 * c / (n : ℝ)) by ring, (even_two_mul d).neg_pow]
    have hquad : 1 + u ≤ (1 + Real.sqrt u) ^ 2 := by
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_nonneg
      nlinarith [Real.sqrt_nonneg u]
    have hpow4 : (1 + u) ^ (2 * d) ≤ (1 + Real.sqrt u) ^ (4 * d) := by
      calc
        (1 + u) ^ (2 * d) ≤ ((1 + Real.sqrt u) ^ 2) ^ (2 * d) :=
            pow_le_pow_left₀ (by linarith) hquad (2 * d)
        _ = (1 + Real.sqrt u) ^ (4 * d) := by rw [← pow_mul]; ring_nf
    have hexp2 : (1 + Real.sqrt u) ^ (4 * d) ≤ Real.exp ((4 * d : ℕ) * Real.sqrt u) := by
      calc
        (1 + Real.sqrt u) ^ (4 * d) = (Real.sqrt u + 1) ^ (4 * d) := by ring
        _ ≤ (Real.exp (Real.sqrt u)) ^ (4 * d) :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) (4 * d)
        _ = Real.exp ((4 * d : ℕ) * Real.sqrt u) := (Real.exp_nat_mul _ (4 * d)).symm
    have hprod_le : ((4 * d : ℕ) : ℝ) * Real.sqrt u ≤ 8 * Real.sqrt 3 := by
      have h1 : ((4 * d : ℕ) : ℝ) * Real.sqrt u ≤
          4 * (Real.sqrt ((n : ℝ) / (k : ℝ)) * Real.sqrt u) := by
        push_cast
        nlinarith [Real.sqrt_nonneg u, hd_le]
      have hmul_sqrt : Real.sqrt ((n : ℝ) / (k : ℝ)) * Real.sqrt u =
          Real.sqrt (3 * c / (k : ℝ)) := by
        dsimp [u]
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [hn_pos.ne', hk_pos.ne']
      have h3ck : 3 * c / (k : ℝ) ≤ 12 := by
        rw [div_le_iff₀ hk_pos]
        dsimp [c]
        linarith
      have hsqrt12 : 4 * Real.sqrt (3 * c / (k : ℝ)) ≤ 8 * Real.sqrt 3 := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
        linarith
      linarith
    exact hT.trans (hev.le.trans (hpow4.trans (hexp2.trans (Real.exp_le_exp.mpr hprod_le))))

/-- For `2 ≤ k` and `2 * k ≤ n + 1`, `(sqfChebyshevH n k).eval (k - 1)` is strictly less than
`sqfConstC`. -/
theorem eval_sub_one_sqfChebyshevH_lt {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n + 1) :
    (sqfChebyshevH n k).eval ((k : ℝ) - 1) < sqfConstC := by
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlt : (sqfChebyshevH n k).eval ((k : ℝ) - 1) < (sqfChebyshevH n k).eval 0 :=
    strictAntiOn_sqfChebyshevH hk hkn ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  exact hlt.trans_le (eval_zero_sqfChebyshevH_le hk hkn)

private lemma rpow_three_halves_two_mul_le_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (3 / 2 : ℝ) ^ (2 * u) ≤ 1 + u := by
  set t : ℝ := 2 * u
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (3 / 2)))
    ht1 ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hconv
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2), mul_comm (Real.log (3 / 2)) t]
  dsimp [t] at hconv ⊢
  linarith

private lemma three_halves_le_eval_T_sq_large_deg {d : ℕ} {c n k : ℝ}
    (hn_pos : 0 < n) (hk_pos : 0 < k) (hkc : k ≤ c)
    (h16 : 16 * k ≤ n) (hd_gt : (4 / 5 : ℝ) * Real.sqrt (n / k) < (d : ℝ)) :
    (3 / 2 : ℝ) ≤ (Polynomial.Chebyshev.T ℝ d).eval (-1 - c / n) ^ 2 := by
  have hc0 : 0 ≤ c := hk_pos.le.trans hkc
  have hge := Polynomial.Chebyshev.eval_T_neg_one_sub_div_sq_ge (d := d) hc0 hn_pos
  set u : ℝ := Real.sqrt (2 * k / n)
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_half : u ≤ 1 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hn_pos]
    linarith
  have hmono_base : (1 + u) ^ (2 * d) ≤ (-1 - Real.sqrt (2 * c / n)) ^ (2 * d) := by
    rw [show -1 - Real.sqrt (2 * c / n) = -(1 + Real.sqrt (2 * c / n)) by ring,
      (even_two_mul d).neg_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ (2 * d)
    have hrad : 2 * k / n ≤ 2 * c / n := div_le_div_of_nonneg_right (by linarith) hn_pos.le
    linarith [Real.sqrt_le_sqrt hrad]
  have hrpow_u : (3 / 2 : ℝ) ^ (4 * (d : ℝ) * u) ≤ (1 + u) ^ (2 * d) := by
    have hstep := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) (2 * u))
      (rpow_three_halves_two_mul_le_one_add hu0.le hu_half) (2 * d)
    rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ (2 * u)) (2 * d),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hstep
    convert hstep using 2
    push_cast
    ring
  have hexp_ge : (9 / 2 : ℝ) ≤ 4 * (d : ℝ) * u := by
    have hprod : (16 / 5 : ℝ) * Real.sqrt 2 < 4 * (d : ℝ) * u := by
      have hmul : (16 / 5 : ℝ) * (Real.sqrt (n / k) * u) < 4 * (d : ℝ) * u := by
        nlinarith [hd_gt, hu0]
      have hsqrt2 : Real.sqrt (n / k) * u = Real.sqrt 2 := by
        dsimp [u]
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp [hn_pos.ne', hk_pos.ne']
      rwa [hsqrt2] at hmul
    have h92 : (9 / 2 : ℝ) ≤ (16 / 5 : ℝ) * Real.sqrt 2 := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have hrpow_92 : (3 / 2 : ℝ) ^ (9 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ (4 * (d : ℝ) * u) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  have hnum : (3 / 2 : ℝ) ≤ (1 / 4 : ℝ) * (3 / 2 : ℝ) ^ (9 / 2 : ℝ) := by
    have h6 : (6 : ℝ) ≤ (3 / 2 : ℝ) ^ (9 / 2 : ℝ) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (Real.rpow_nonneg (by norm_num) _) ?_
      rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ (9 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
        show (9 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      norm_num
    linarith
  linarith

/-- For `2 ≤ k` and `2 * k ≤ n + 1`, `(sqfChebyshevH n k).eval k` is at least `3 / 2`. -/
theorem three_halves_le_eval_sqfChebyshevH {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n + 1) :
    (3 / 2 : ℝ) ≤ (sqfChebyshevH n k).eval (k : ℝ) := by
  obtain ⟨hn3, _, hd1⟩ := three_le_of_sqf_params hk hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set d : ℕ := Nat.floor (Real.sqrt ((n : ℝ) / (k : ℝ)))
  set c : ℝ := 2 * (k : ℝ) - 2
  have hkc : (k : ℝ) ≤ c := by dsimp [c]; linarith
  have hevalk : (sqfChebyshevH n k).eval (k : ℝ) =
      (Polynomial.Chebyshev.T ℝ d).eval (-1 - c / (n : ℝ)) ^ 2 := by
    rw [eval_sqfChebyshevH]
    congr 2
    dsimp [c]
    field_simp [hn_pos.ne']
    ring
  rw [hevalk]
  have hd_lt : Real.sqrt ((n : ℝ) / (k : ℝ)) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d) with hd_eq | hd_eq | hd_eq | hd4
  · rw [hd_eq]
    have hlt2 : Real.sqrt ((n : ℝ) / (k : ℝ)) < 2 := by
      linarith [show (d : ℝ) = 1 by exact_mod_cast hd_eq]
    have hn_lt : (n : ℝ) < 4 * (k : ℝ) := by
      have hsq : (n : ℝ) / (k : ℝ) < 4 := by
        have := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mp hlt2
        linarith
      rwa [div_lt_iff₀ hk_pos] at hsq
    have hcn : (1 / 4 : ℝ) < c / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]
      dsimp [c]
      linarith
    simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, eval_X]
    nlinarith
  · rw [hd_eq]
    have hlt3 : Real.sqrt ((n : ℝ) / (k : ℝ)) < 3 := by
      linarith [show (d : ℝ) = 2 by exact_mod_cast hd_eq]
    have hn_lt : (n : ℝ) < 9 * (k : ℝ) := by
      have hsq : (n : ℝ) / (k : ℝ) < 9 := by
        have := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mp hlt3
        linarith
      rwa [div_lt_iff₀ hk_pos] at hsq
    have hcn : (1 / 9 : ℝ) < c / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]
      linarith
    have hanti := Polynomial.Chebyshev.strictAntiOn_eval_T_sq_Iic_neg_one (d := 2) (by omega)
      (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr (by norm_num : (-10 / 9 : ℝ) ≤ -1))
      (by linarith : -1 - c / (n : ℝ) < -10 / 9)
    have hval : (3 / 2 : ℝ) ≤ (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval (-10 / 9 : ℝ) ^ 2 := by
      simp only [Nat.cast_ofNat, Polynomial.Chebyshev.T_two, eval_sub, eval_mul, eval_pow,
        eval_ofNat, eval_X, eval_one]
      norm_num
    exact hval.trans hanti.le
  · rw [hd_eq]
    have hlt4 : Real.sqrt ((n : ℝ) / (k : ℝ)) < 4 := by
      linarith [show (d : ℝ) = 3 by exact_mod_cast hd_eq]
    have hn_lt : (n : ℝ) < 16 * (k : ℝ) := by
      have hsq : (n : ℝ) / (k : ℝ) < 16 := by
        have := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 4)).mp hlt4
        linarith
      rwa [div_lt_iff₀ hk_pos] at hsq
    have hcn : (1 / 16 : ℝ) < c / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]
      linarith
    have hanti := Polynomial.Chebyshev.strictAntiOn_eval_T_sq_Iic_neg_one (d := 3) (by omega)
      (Set.mem_Iic.mpr (by linarith)) (Set.mem_Iic.mpr (by norm_num : (-17 / 16 : ℝ) ≤ -1))
      (by linarith : -1 - c / (n : ℝ) < -17 / 16)
    have hT3 : Polynomial.Chebyshev.T ℝ (3 : ℕ) = 4 * X ^ 3 - 3 * X := by
      have h := Polynomial.Chebyshev.T_add_two ℝ 1
      norm_num [Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one] at h ⊢
      linear_combination h
    have hval : (3 / 2 : ℝ) ≤ (Polynomial.Chebyshev.T ℝ (3 : ℕ)).eval (-17 / 16 : ℝ) ^ 2 := by
      rw [hT3]
      simp only [eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X]
      norm_num
    exact hval.trans hanti.le
  · have hd4_real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
    have hsqrt_ge4 : 4 ≤ Real.sqrt ((n : ℝ) / (k : ℝ)) :=
      hd4_real.trans (Nat.floor_le (Real.sqrt_nonneg _))
    have h16 : 16 * (k : ℝ) ≤ (n : ℝ) := by
      have hdiv : 16 ≤ (n : ℝ) / (k : ℝ) := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hsqrt_ge4 2
        rw [Real.sq_sqrt (by positivity)] at this
        linarith
      rwa [le_div_iff₀ hk_pos] at hdiv
    have hd_gt : (4 / 5 : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ)) < (d : ℝ) := by linarith
    exact three_halves_le_eval_T_sq_large_deg hn_pos hk_pos hkc h16 hd_gt

/-- Counterexample at `n = 4, k = 1`: `(sqfChebyshevH 4 1).eval 1 = 1`, refuting the unguarded
lower bound `3 / 2 ≤ (sqfChebyshevH n k).eval k` when `k = 1` is permitted. -/
theorem erratum_sqfChebyshevH_k_eq_one :
    (sqfChebyshevH 4 1).eval 1 = 1 ∧ ¬ ((3 / 2 : ℝ) ≤ (sqfChebyshevH 4 1).eval 1) := by
  have heval : (sqfChebyshevH 4 1).eval 1 = 1 := by
    rw [eval_sqfChebyshevH]
    push_cast
    have hfl : Nat.floor (Real.sqrt (4 / 1)) = 2 := by
      rw [show (4 : ℝ) / 1 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hfl]
    simp only [Nat.cast_ofNat, Polynomial.Chebyshev.T_two, eval_sub, eval_mul, eval_pow,
      eval_ofNat, eval_X, eval_one]
    norm_num
  exact ⟨heval, by rw [heval]; norm_num⟩

end ChebyshevH

/-! ### Section 2: Amplifier Polynomial `sqfAmplifierP` -/

section AmplifierP

/-- The univariate sum-of-squares amplifier polynomial
$p_{a,b,C}(x) = (1 - (x - a)(x - b) / C^2)^{4 \lceil C^2 \rceil}$. -/
noncomputable def sqfAmplifierP (a b C : ℝ) : ℝ[X] :=
  (1 - Polynomial.C (1 / C ^ 2) * (Polynomial.X - Polynomial.C a) *
    (Polynomial.X - Polynomial.C b)) ^ (4 * Nat.ceil (C ^ 2))

/-- Definitional unfolding of `sqfAmplifierP`. -/
lemma sqfAmplifierP_def (a b C : ℝ) :
    sqfAmplifierP a b C =
      (1 - Polynomial.C (1 / C ^ 2) * (Polynomial.X - Polynomial.C a) *
        (Polynomial.X - Polynomial.C b)) ^ (4 * Nat.ceil (C ^ 2)) :=
  rfl

/-- Pointwise evaluation formula for `sqfAmplifierP a b C`. -/
@[simp, grind =]
theorem eval_sqfAmplifierP (a b C x : ℝ) :
    (sqfAmplifierP a b C).eval x =
      (1 - 1 / C ^ 2 * (x - a) * (x - b)) ^ (4 * Nat.ceil (C ^ 2)) := by
  simp [sqfAmplifierP_def]

private lemma natDegree_amplifierBase_le (a b C : ℝ) :
    (1 - Polynomial.C (1 / C ^ 2) * (Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C b)).natDegree ≤ 2 := by
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  have h1 : (Polynomial.C (1 / C ^ 2) * (Polynomial.X - Polynomial.C a)).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
  have h2 : (Polynomial.X - Polynomial.C b).natDegree = 1 := natDegree_X_sub_C b
  exact natDegree_mul_le.trans (by omega)

/-- For all `a, b, C : ℝ`, `sqfAmplifierP a b C` is a univariate sum of squares of half-degree
bound `4 * ⌈C ^ 2⌉₊`. -/
theorem isUniBoundedSOS_sqfAmplifierP (a b C : ℝ) :
    Optimization.SumOfSquares.IsUniBoundedSOS (4 * Nat.ceil (C ^ 2)) (sqfAmplifierP a b C) := by
  set q : ℝ[X] := 1 - Polynomial.C (1 / C ^ 2) * (Polynomial.X - Polynomial.C a) *
    (Polynomial.X - Polynomial.C b)
  have hpow : sqfAmplifierP a b C = (q ^ (2 * Nat.ceil (C ^ 2))) ^ 2 := by
    rw [sqfAmplifierP_def, ← pow_mul]
    congr 1
    ring
  rw [hpow]
  refine Optimization.SumOfSquares.IsUniBoundedSOS.sq ?_
  calc
    (q ^ (2 * Nat.ceil (C ^ 2))).natDegree
        ≤ (2 * Nat.ceil (C ^ 2)) * q.natDegree := natDegree_pow_le
    _ ≤ (2 * Nat.ceil (C ^ 2)) * 2 :=
        Nat.mul_le_mul_left _ (natDegree_amplifierBase_le a b C)
    _ = 4 * Nat.ceil (C ^ 2) := by ring

/-- For all `a, b, C : ℝ`, `sqfAmplifierP a b C` has degree at most `8 * ⌈C ^ 2⌉₊`. -/
theorem natDegree_sqfAmplifierP_le (a b C : ℝ) :
    (sqfAmplifierP a b C).natDegree ≤ 8 * Nat.ceil (C ^ 2) := by
  have h := (isUniBoundedSOS_sqfAmplifierP a b C).natDegree_le
  omega

/-- On `[a, b]`, `sqfAmplifierP a b C` evaluates to at least `1`. -/
theorem one_le_eval_sqfAmplifierP (a b C : ℝ) :
    ∀ x ∈ Set.Icc a b, 1 ≤ (sqfAmplifierP a b C).eval x := by
  intro x hx
  rw [eval_sqfAmplifierP]
  refine one_le_pow₀ ?_
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have hxb : x - b ≤ 0 := sub_nonpos.mpr hx.2
  have hprod : 1 / C ^ 2 * (x - a) * (x - b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) hxa) hxb
  linarith

/-- For `3 / 2 ≤ a < b < C`, `|(sqfAmplifierP a b C).eval x| ≤ 1 / 2` for all `x ∈ [0, 1]`. -/
theorem abs_eval_sqfAmplifierP_le_half {a b C : ℝ} (ha : (3 / 2 : ℝ) ≤ a) (hab : a < b)
    (hbC : b < C) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |(sqfAmplifierP a b C).eval x| ≤ 1 / 2 := by
  have hC_pos : 0 < C := by linarith
  have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC_pos
  intro x hx
  rw [eval_sqfAmplifierP]
  set u : ℝ := 1 - 1 / C ^ 2 * (x - a) * (x - b)
  set m : ℕ := 4 * Nat.ceil (C ^ 2)
  have hprod_lb : (1 / 4 : ℝ) ≤ (x - a) * (x - b) := by
    have h1 : (1 / 2 : ℝ) ≤ a - x := by linarith [hx.2]
    have h2 : (1 / 2 : ℝ) ≤ b - x := by linarith [hx.2]
    nlinarith
  have hprod_ub : (x - a) * (x - b) < C ^ 2 := by
    have h1 : 0 < a - x := by linarith [hx.2, ha]
    have h2 : a - x < C := by linarith [hx.1]
    have h3 : 0 < b - x := by linarith [hx.2, ha, hab]
    have h4 : b - x < C := by linarith [hx.1]
    nlinarith
  have hu_pos : 0 < u := by
    dsimp [u]
    have hdiv_lt : 1 / C ^ 2 * (x - a) * (x - b) < 1 := by
      rw [show 1 / C ^ 2 * (x - a) * (x - b) = (x - a) * (x - b) / C ^ 2 by ring,
        div_lt_one hC2_pos]
      exact hprod_ub
    linarith
  have hu_le : u ≤ 1 - 1 / (4 * C ^ 2) := by
    dsimp [u]
    have hdiv_ge : 1 / (4 * C ^ 2) ≤ 1 / C ^ 2 * (x - a) * (x - b) := by
      rw [show 1 / C ^ 2 * (x - a) * (x - b) = (x - a) * (x - b) / C ^ 2 by ring,
        show 1 / (4 * C ^ 2) = (1 / 4 : ℝ) / C ^ 2 by ring]
      exact div_le_div_of_nonneg_right hprod_lb hC2_pos.le
    linarith
  rw [abs_of_pos (pow_pos hu_pos m)]
  have hbase_nn : 0 ≤ -1 / (4 * C ^ 2) + 1 := by
    have hid : -1 / (4 * C ^ 2) + 1 = 1 - 1 / (4 * C ^ 2) := by ring
    linarith
  have hexp_step : u ^ m ≤ Real.exp (-(m : ℝ) / (4 * C ^ 2)) := by
    calc
      u ^ m ≤ (1 - 1 / (4 * C ^ 2)) ^ m := pow_le_pow_left₀ hu_pos.le hu_le m
      _ = (-1 / (4 * C ^ 2) + 1) ^ m := by ring_nf
      _ ≤ (Real.exp (-1 / (4 * C ^ 2))) ^ m :=
          pow_le_pow_left₀ hbase_nn (Real.add_one_le_exp _) m
      _ = Real.exp ((m : ℝ) * (-1 / (4 * C ^ 2))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(m : ℝ) / (4 * C ^ 2)) := by ring_nf
  have hm_ge : 4 * C ^ 2 ≤ (m : ℝ) := by
    dsimp [m]
    push_cast
    linarith [Nat.le_ceil (C ^ 2)]
  have hexp_neg1 : Real.exp (-(m : ℝ) / (4 * C ^ 2)) ≤ Real.exp (-1) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : 1 ≤ (m : ℝ) / (4 * C ^ 2) := (one_le_div (by positivity)).mpr hm_ge
    rw [neg_div]
    linarith
  have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  exact hexp_step.trans (hexp_neg1.trans hexp_half)

/-- For `3 / 2 ≤ a < b < C`, `|(sqfAmplifierP a b C).eval x| ≤ 1` for all
`x ∈ [0, a] ∪ [b, C]`. -/
theorem abs_eval_sqfAmplifierP_le_one {a b C : ℝ} (ha : (3 / 2 : ℝ) ≤ a) (hab : a < b)
    (hbC : b < C) :
    ∀ x ∈ Set.Icc (0 : ℝ) a ∪ Set.Icc b C, |(sqfAmplifierP a b C).eval x| ≤ 1 := by
  have hC_pos : 0 < C := by linarith
  have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC_pos
  intro x hx
  rw [eval_sqfAmplifierP]
  have hprod : 0 ≤ (x - a) * (x - b) ∧ (x - a) * (x - b) ≤ C ^ 2 := by
    rcases hx with hxa | hxb
    · refine ⟨by nlinarith [hxa.2], ?_⟩
      have h1 : 0 ≤ a - x := by linarith [hxa.2]
      have h2 : a - x ≤ C := by linarith [hxa.1]
      have h3 : 0 ≤ b - x := by linarith [hxa.2]
      have h4 : b - x ≤ C := by linarith [hxa.1]
      nlinarith
    · refine ⟨by nlinarith [hxb.1], ?_⟩
      have h1 : 0 ≤ x - a := by linarith [hxb.1]
      have h2 : x - a ≤ C := by linarith [hxb.2, ha]
      have h3 : 0 ≤ x - b := by linarith [hxb.1]
      have h4 : x - b ≤ C := by linarith [hxb.2]
      nlinarith
  set u : ℝ := 1 - 1 / C ^ 2 * (x - a) * (x - b)
  have hu0 : 0 ≤ u := by
    dsimp [u]
    have hdiv : 1 / C ^ 2 * (x - a) * (x - b) ≤ 1 := by
      rw [show 1 / C ^ 2 * (x - a) * (x - b) = (x - a) * (x - b) / C ^ 2 by ring,
        div_le_one hC2_pos]
      exact hprod.2
    linarith
  have hu1 : u ≤ 1 := by
    dsimp [u]
    have hdiv0 : 0 ≤ 1 / C ^ 2 * (x - a) * (x - b) := by
      rw [show 1 / C ^ 2 * (x - a) * (x - b) = (x - a) * (x - b) / C ^ 2 by ring]
      exact div_nonneg hprod.1 hC2_pos.le
    linarith
  rw [abs_of_nonneg (pow_nonneg hu0 _)]
  exact pow_le_one₀ hu0 hu1

end AmplifierP

/-! ### Section 3: Composite Sum-of-Squares Polynomial `sqfPolyS2` -/

section PolyS2

/-- Explicit positive universal constant bounding the sum-of-squares half-degree of `sqfPolyS2`
by `sqfConstS2Deg * √(k * n) * log n`. -/
noncomputable def sqfConstS2Deg : ℝ :=
  640 * (Nat.ceil (sqfConstC ^ 2) : ℝ) / Real.log 2

/-- Definitional unfolding of `sqfConstS2Deg`. -/
lemma sqfConstS2Deg_def :
    sqfConstS2Deg = 640 * (Nat.ceil (sqfConstC ^ 2) : ℝ) / Real.log 2 :=
  rfl

/-- `sqfConstS2Deg` is strictly positive. -/
theorem sqfConstS2Deg_pos : 0 < sqfConstS2Deg := by
  rw [sqfConstS2Deg_def]
  have hceil : (1 : ℝ) ≤ (Nat.ceil (sqfConstC ^ 2) : ℝ) := by
    have hpos : 0 < sqfConstC ^ 2 := sq_pos_of_pos sqfConstC_pos
    exact_mod_cast Nat.ceil_pos.mpr hpos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- The univariate sum-of-squares polynomial $s_2(x)$ for Symmetric Quadratic Function
certification: when $2k \le n + 1$, it is the $40 \lceil k \log_2 n \rceil$-th power of
`sqfAmplifierP` composed with `sqfChebyshevH`; when $2k > n + 1$ (where $[2k - 1, n] = \emptyset$),
it is the explicit degree-$4$ square $(1 - (x - (k - 1))(x - k) / (4 k^2))^2$. -/
noncomputable def sqfPolyS2 (n k : ℕ) : ℝ[X] :=
  if 2 * k ≤ n + 1 then
    ((sqfAmplifierP ((sqfChebyshevH n k).eval (k : ℝ))
        ((sqfChebyshevH n k).eval ((k : ℝ) - 1)) sqfConstC).comp (sqfChebyshevH n k)) ^
      (40 * Nat.ceil ((k : ℝ) * Real.logb 2 (n : ℝ)))
  else
    (1 - Polynomial.C (1 / (4 * (k : ℝ) ^ 2)) * (Polynomial.X - Polynomial.C ((k : ℝ) - 1)) *
      (Polynomial.X - Polynomial.C (k : ℝ))) ^ 2

/-- Definitional unfolding of `sqfPolyS2`. -/
lemma sqfPolyS2_def (n k : ℕ) :
    sqfPolyS2 n k =
      if 2 * k ≤ n + 1 then
        ((sqfAmplifierP ((sqfChebyshevH n k).eval (k : ℝ))
            ((sqfChebyshevH n k).eval ((k : ℝ) - 1)) sqfConstC).comp (sqfChebyshevH n k)) ^
          (40 * Nat.ceil ((k : ℝ) * Real.logb 2 (n : ℝ)))
      else
        (1 - Polynomial.C (1 / (4 * (k : ℝ) ^ 2)) *
          (Polynomial.X - Polynomial.C ((k : ℝ) - 1)) *
          (Polynomial.X - Polynomial.C (k : ℝ))) ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `sqfPolyS2 n k`. -/
@[simp, grind =]
theorem eval_sqfPolyS2 (n k : ℕ) (x : ℝ) :
    (sqfPolyS2 n k).eval x =
      if 2 * k ≤ n + 1 then
        ((sqfAmplifierP ((sqfChebyshevH n k).eval (k : ℝ))
            ((sqfChebyshevH n k).eval ((k : ℝ) - 1)) sqfConstC).eval
          ((sqfChebyshevH n k).eval x)) ^
          (40 * Nat.ceil ((k : ℝ) * Real.logb 2 (n : ℝ)))
      else
        (1 - 1 / (4 * (k : ℝ) ^ 2) * (x - ((k : ℝ) - 1)) * (x - (k : ℝ))) ^ 2 := by
  rw [sqfPolyS2_def]
  split_ifs <;> simp

private lemma isUniBoundedSOS_comp_sq {k₁ k₂ : ℕ} {p q : ℝ[X]}
    (hp : Optimization.SumOfSquares.IsUniBoundedSOS k₁ p)
    (hq : q.natDegree ≤ k₂) :
    Optimization.SumOfSquares.IsUniBoundedSOS (k₁ * k₂) (p.comp q) := by
  refine Optimization.SumOfSquares.isUniBoundedSOS_iff_eval_nonneg.mpr ⟨?_, fun x ↦ ?_⟩
  · calc
      (p.comp q).natDegree ≤ p.natDegree * q.natDegree := natDegree_comp_le
      _ ≤ (2 * k₁) * k₂ := Nat.mul_le_mul hp.natDegree_le hq
      _ = 2 * (k₁ * k₂) := by ring
  · rw [eval_comp]
    exact hp.eval_nonneg (q.eval x)

/-- For all `2 ≤ n` and `2 ≤ k`, `sqfPolyS2 n k` is a univariate sum of squares whose half-degree
is bounded by `sqfConstS2Deg * √(k * n) * log n`. -/
theorem exists_isUniBoundedSOS_sqfPolyS2 {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∃ m_deg : ℕ, Optimization.SumOfSquares.IsUniBoundedSOS m_deg (sqfPolyS2 n k) ∧
      (m_deg : ℝ) ≤ sqfConstS2Deg * Real.sqrt ((k : ℝ) * (n : ℝ)) * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : (1 : ℝ) ≤ (Nat.ceil (sqfConstC ^ 2) : ℝ) :=
    by exact_mod_cast Nat.ceil_pos.mpr (sq_pos_of_pos sqfConstC_pos)
  rw [sqfPolyS2_def]
  split_ifs with h2k
  · set a : ℝ := (sqfChebyshevH n k).eval (k : ℝ)
    set b : ℝ := (sqfChebyshevH n k).eval ((k : ℝ) - 1)
    set L : ℕ := Nat.ceil (sqfConstC ^ 2)
    set d : ℕ := Nat.floor (Real.sqrt ((n : ℝ) / (k : ℝ)))
    set M : ℕ := 40 * Nat.ceil ((k : ℝ) * Real.logb 2 (n : ℝ))
    have hH_deg : (sqfChebyshevH n k).natDegree ≤ 2 * d :=
      (isUniBoundedSOS_sqfChebyshevH n k).natDegree_le
    have hcomp_sos : Optimization.SumOfSquares.IsUniBoundedSOS ((4 * L) * (2 * d))
        ((sqfAmplifierP a b sqfConstC).comp (sqfChebyshevH n k)) :=
      isUniBoundedSOS_comp_sq (isUniBoundedSOS_sqfAmplifierP a b sqfConstC) hH_deg
    have hpow_sos := hcomp_sos.pow M
    refine ⟨M * ((4 * L) * (2 * d)), hpow_sos, ?_⟩
    have hlogb_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn_ge2
    have hklogb_ge1 : 1 ≤ (k : ℝ) * Real.logb 2 (n : ℝ) := by nlinarith
    have hceil_le : (Nat.ceil ((k : ℝ) * Real.logb 2 (n : ℝ)) : ℝ) ≤
        2 * ((k : ℝ) * Real.logb 2 (n : ℝ)) := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) * Real.logb 2 (n : ℝ))
      linarith
    have hd_le : (d : ℝ) ≤ Real.sqrt ((n : ℝ) / (k : ℝ)) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hMd : (M : ℝ) * (d : ℝ) ≤
        (80 / Real.log 2) * Real.sqrt ((k : ℝ) * (n : ℝ)) * Real.log (n : ℝ) := by
      have hM_le : (M : ℝ) ≤ (80 / Real.log 2) * (k : ℝ) * Real.log (n : ℝ) := by
        dsimp [M]
        push_cast
        rw [← Real.log_div_log] at hceil_le ⊢
        have hid : 40 * (2 * ((k : ℝ) * (Real.log (n : ℝ) / Real.log 2))) =
            (80 / Real.log 2) * (k : ℝ) * Real.log (n : ℝ) := by ring
        linarith
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      have hk_sqrt : (k : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ)) =
          Real.sqrt ((k : ℝ) * (n : ℝ)) := by
        calc
          (k : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ))
              = Real.sqrt ((k : ℝ) ^ 2) * Real.sqrt ((n : ℝ) / (k : ℝ)) := by
                rw [Real.sqrt_sq hk_pos.le]
          _ = Real.sqrt ((k : ℝ) ^ 2 * ((n : ℝ) / (k : ℝ))) :=
                (Real.sqrt_mul (sq_nonneg (k : ℝ)) _).symm
          _ = Real.sqrt ((k : ℝ) * (n : ℝ)) := by
                congr 1
                field_simp [hk_pos.ne']
      calc
        (M : ℝ) * (d : ℝ)
            ≤ ((80 / Real.log 2) * (k : ℝ) * Real.log (n : ℝ)) *
                Real.sqrt ((n : ℝ) / (k : ℝ)) :=
              mul_le_mul hM_le hd_le (Nat.cast_nonneg d) (by positivity)
        _ = (80 / Real.log 2) * ((k : ℝ) * Real.sqrt ((n : ℝ) / (k : ℝ))) *
              Real.log (n : ℝ) := by ring
        _ = (80 / Real.log 2) * Real.sqrt ((k : ℝ) * (n : ℝ)) * Real.log (n : ℝ) := by
              rw [hk_sqrt]
    rw [sqfConstS2Deg_def]
    push_cast
    calc
      (M : ℝ) * (4 * (L : ℝ) * (2 * (d : ℝ)))
          = 8 * (L : ℝ) * ((M : ℝ) * (d : ℝ)) := by ring
      _ ≤ 8 * (L : ℝ) *
            ((80 / Real.log 2) * Real.sqrt ((k : ℝ) * (n : ℝ)) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hMd (by positivity)
      _ = 640 * (L : ℝ) / Real.log 2 * Real.sqrt ((k : ℝ) * (n : ℝ)) * Real.log (n : ℝ) := by
          ring
  · refine ⟨2, ?_, ?_⟩
    · refine Optimization.SumOfSquares.IsUniBoundedSOS.sq ?_
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      have h1 : (Polynomial.C (1 / (4 * (k : ℝ) ^ 2)) *
          (Polynomial.X - Polynomial.C ((k : ℝ) - 1))).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
      have h2 : (Polynomial.X - Polynomial.C (k : ℝ)).natDegree = 1 := natDegree_X_sub_C _
      exact natDegree_mul_le.trans (by omega)
    · have hsqrt_ge2 : 2 ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        nlinarith
      have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) hn_ge2
      rw [sqfConstS2Deg_def]
      have hprod_ge : 2 * Real.log 2 ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul hsqrt_ge2 hlog_ge hlog2_pos.le (Real.sqrt_nonneg _)
      have hbase : (2 : ℝ) ≤
          640 * (Nat.ceil (sqfConstC ^ 2) : ℝ) / Real.log 2 * (2 * Real.log 2) := by
        have hsimp : 640 * (Nat.ceil (sqfConstC ^ 2) : ℝ) / Real.log 2 * (2 * Real.log 2) =
            1280 * (Nat.ceil (sqfConstC ^ 2) : ℝ) := by
          field_simp [hlog2_pos.ne']
          ring
        linarith
      calc
        (2 : ℝ) ≤ (640 * (Nat.ceil (sqfConstC ^ 2) : ℝ) / Real.log 2) * (2 * Real.log 2) := hbase
        _ ≤ (640 * (Nat.ceil (sqfConstC ^ 2) : ℝ) / Real.log 2) *
              (Real.sqrt ((k : ℝ) * (n : ℝ)) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_ge (by positivity)
        _ = 640 * (Nat.ceil (sqfConstC ^ 2) : ℝ) / Real.log 2 *
              Real.sqrt ((k : ℝ) * (n : ℝ)) * Real.log (n : ℝ) := by ring

/-- For `2 ≤ k`, `(sqfPolyS2 n k).eval x ≥ 1` for every `x ∈ [k - 1, k]`. -/
theorem one_le_eval_sqfPolyS2 (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ∀ x ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ), 1 ≤ (sqfPolyS2 n k).eval x := by
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  intro x hx
  rw [eval_sqfPolyS2]
  split_ifs with h2k
  · refine one_le_pow₀ ?_
    have hanti := (strictAntiOn_sqfChebyshevH hk h2k).antitoneOn
    have hHx_ge : (sqfChebyshevH n k).eval (k : ℝ) ≤ (sqfChebyshevH n k).eval x :=
      hanti ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩ hx.2
    have hHx_le : (sqfChebyshevH n k).eval x ≤ (sqfChebyshevH n k).eval ((k : ℝ) - 1) :=
      hanti ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1
    exact one_le_eval_sqfAmplifierP _ _ sqfConstC _ ⟨hHx_ge, hHx_le⟩
  · refine one_le_pow₀ ?_
    have hprod : 1 / (4 * (k : ℝ) ^ 2) * (x - ((k : ℝ) - 1)) * (x - (k : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by positivity) (sub_nonneg.mpr hx.1)) (sub_nonpos.mpr hx.2)
    linarith

/-- For `2 ≤ k`, `(sqfPolyS2 n k).eval x ≤ 1` for every `x ∈ [0, k - 1] ∪ [k, 2 * k - 1]`. -/
theorem eval_sqfPolyS2_le_one (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ∀ x ∈ Set.Icc (0 : ℝ) ((k : ℝ) - 1) ∪ Set.Icc (k : ℝ) (2 * (k : ℝ) - 1),
      (sqfPolyS2 n k).eval x ≤ 1 := by
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  intro x hx
  rw [eval_sqfPolyS2]
  split_ifs with h2k
  · set a : ℝ := (sqfChebyshevH n k).eval (k : ℝ)
    set b : ℝ := (sqfChebyshevH n k).eval ((k : ℝ) - 1)
    have ha : (3 / 2 : ℝ) ≤ a := three_halves_le_eval_sqfChebyshevH hk h2k
    have hab : a < b := strictAntiOn_sqfChebyshevH hk h2k
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hbC : b < sqfConstC := eval_sub_one_sqfChebyshevH_lt hk h2k
    have hanti := (strictAntiOn_sqfChebyshevH hk h2k).antitoneOn
    have hmem : (sqfChebyshevH n k).eval x ∈ Set.Icc (0 : ℝ) a ∪ Set.Icc b sqfConstC := by
      rcases hx with hx1 | hx2
      · refine Or.inr ⟨?_, ?_⟩
        · exact hanti ⟨hx1.1, by linarith [hx1.2]⟩ ⟨by linarith, by linarith⟩ hx1.2
        · exact (hanti ⟨le_rfl, by linarith⟩ ⟨hx1.1, by linarith [hx1.2]⟩ hx1.1).trans
            (eval_zero_sqfChebyshevH_le hk h2k)
      · refine Or.inl ⟨(isUniBoundedSOS_sqfChebyshevH n k).eval_nonneg x, ?_⟩
        exact hanti ⟨by linarith, by linarith⟩ ⟨by linarith [hx2.1], hx2.2⟩ hx2.1
    have habs := abs_eval_sqfAmplifierP_le_one ha hab hbC _ hmem
    calc
      ((sqfAmplifierP a b sqfConstC).eval ((sqfChebyshevH n k).eval x)) ^
          (40 * Nat.ceil ((k : ℝ) * Real.logb 2 (n : ℝ)))
          ≤ |(sqfAmplifierP a b sqfConstC).eval ((sqfChebyshevH n k).eval x)| ^
              (40 * Nat.ceil ((k : ℝ) * Real.logb 2 (n : ℝ))) := by
            rw [← abs_pow]
            exact le_abs_self _
      _ ≤ 1 ^ (40 * Nat.ceil ((k : ℝ) * Real.logb 2 (n : ℝ))) :=
            pow_le_pow_left₀ (abs_nonneg _) habs _
      _ = 1 := one_pow _
  · have hprod : 0 ≤ (x - ((k : ℝ) - 1)) * (x - (k : ℝ)) ∧
        (x - ((k : ℝ) - 1)) * (x - (k : ℝ)) ≤ 4 * (k : ℝ) ^ 2 := by
      rcases hx with hx1 | hx2
      · refine ⟨by nlinarith [hx1.2], ?_⟩
        have h1 : 0 ≤ (k : ℝ) - 1 - x := by linarith [hx1.2]
        have h2 : (k : ℝ) - 1 - x ≤ (k : ℝ) := by linarith [hx1.1]
        have h3 : 0 ≤ (k : ℝ) - x := by linarith [hx1.2]
        have h4 : (k : ℝ) - x ≤ (k : ℝ) := by linarith [hx1.1]
        nlinarith
      · refine ⟨by nlinarith [hx2.1], ?_⟩
        have h1 : 0 ≤ x - ((k : ℝ) - 1) := by linarith [hx2.1]
        have h2 : x - ((k : ℝ) - 1) ≤ (k : ℝ) := by linarith [hx2.2]
        have h3 : 0 ≤ x - (k : ℝ) := by linarith [hx2.1]
        have h4 : x - (k : ℝ) ≤ (k : ℝ) := by linarith [hx2.2]
        nlinarith
    have hk2_pos : 0 < 4 * (k : ℝ) ^ 2 := by positivity
    set u : ℝ := 1 - 1 / (4 * (k : ℝ) ^ 2) * (x - ((k : ℝ) - 1)) * (x - (k : ℝ))
    have hu0 : 0 ≤ u := by
      dsimp [u]
      have hdiv : 1 / (4 * (k : ℝ) ^ 2) * (x - ((k : ℝ) - 1)) * (x - (k : ℝ)) ≤ 1 := by
        rw [show 1 / (4 * (k : ℝ) ^ 2) * (x - ((k : ℝ) - 1)) * (x - (k : ℝ)) =
            (x - ((k : ℝ) - 1)) * (x - (k : ℝ)) / (4 * (k : ℝ) ^ 2) by ring,
          div_le_one hk2_pos]
        exact hprod.2
      linarith
    have hu1 : u ≤ 1 := by
      dsimp [u]
      have hdiv0 : 0 ≤ 1 / (4 * (k : ℝ) ^ 2) * (x - ((k : ℝ) - 1)) * (x - (k : ℝ)) := by
        rw [show 1 / (4 * (k : ℝ) ^ 2) * (x - ((k : ℝ) - 1)) * (x - (k : ℝ)) =
            (x - ((k : ℝ) - 1)) * (x - (k : ℝ)) / (4 * (k : ℝ) ^ 2) by ring]
        exact div_nonneg hprod.1 hk2_pos.le
      linarith
    exact pow_le_one₀ hu0 hu1

/-- For `2 ≤ k`, `(sqfPolyS2 n k).eval x ≤ (n ^ (40 * k))⁻¹` for every `x ∈ [2 * k - 1, n]`. -/
theorem eval_sqfPolyS2_le_inv_pow (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    ∀ x ∈ Set.Icc (2 * (k : ℝ) - 1) (n : ℝ),
      (sqfPolyS2 n k).eval x ≤ ((n : ℝ) ^ (40 * k))⁻¹ := by
  intro x hx
  rw [eval_sqfPolyS2]
  split_ifs with h2k
  · obtain ⟨hn3, _, _⟩ := three_le_of_sqf_params hk h2k
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    set a : ℝ := (sqfChebyshevH n k).eval (k : ℝ)
    set b : ℝ := (sqfChebyshevH n k).eval ((k : ℝ) - 1)
    set M : ℕ := 40 * Nat.ceil ((k : ℝ) * Real.logb 2 (n : ℝ))
    have ha : (3 / 2 : ℝ) ≤ a := three_halves_le_eval_sqfChebyshevH hk h2k
    have hab : a < b := strictAntiOn_sqfChebyshevH hk h2k
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hbC : b < sqfConstC := eval_sub_one_sqfChebyshevH_lt hk h2k
    have hHx := sqfChebyshevH_mem_Icc_zero_one hk h2k x hx
    have habs := abs_eval_sqfAmplifierP_le_half ha hab hbC _ hHx
    have hpow_half : ((sqfAmplifierP a b sqfConstC).eval ((sqfChebyshevH n k).eval x)) ^ M ≤
        ((2 : ℝ) ^ M)⁻¹ := by
      calc
        ((sqfAmplifierP a b sqfConstC).eval ((sqfChebyshevH n k).eval x)) ^ M
            ≤ |(sqfAmplifierP a b sqfConstC).eval ((sqfChebyshevH n k).eval x)| ^ M := by
              rw [← abs_pow]; exact le_abs_self _
        _ ≤ (1 / 2 : ℝ) ^ M := pow_le_pow_left₀ (abs_nonneg _) habs M
        _ = ((2 : ℝ) ^ M)⁻¹ := by rw [one_div, inv_pow]
    have hnpow_le : (n : ℝ) ^ (40 * k) ≤ (2 : ℝ) ^ M := by
      have hlogb : Real.logb 2 ((n : ℝ) ^ (40 * k)) ≤ (M : ℝ) := by
        rw [Real.logb_pow]
        dsimp [M]
        push_cast
        linarith [Nat.le_ceil ((k : ℝ) * Real.logb 2 (n : ℝ))]
      have hrpow :=
        (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (pow_pos hn_pos (40 * k))).mp hlogb
      rwa [Real.rpow_natCast] at hrpow
    exact hpow_half.trans (inv_anti₀ (pow_pos hn_pos (40 * k)) hnpow_le)
  · exfalso
    have hle : 2 * (k : ℝ) - 1 ≤ (n : ℝ) := hx.1.trans hx.2
    have hgt : (n : ℝ) + 1 < 2 * (k : ℝ) := by exact_mod_cast (by omega : n + 1 < 2 * k)
    linarith

/-- Impossibility at `k = 1` for every `n ≥ 2`: no polynomial `s₂ : ℝ[X]` can simultaneously
satisfy `1 ≤ s₂.eval x` on `[0, 1]` and `s₂.eval x ≤ (n ^ 40)⁻¹` on `[1, n]`. -/
theorem erratum_sqfPolyS2_impossible_at_k_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ s₂ : ℝ[X],
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ s₂.eval x) ∧
      (∀ x ∈ Set.Icc (1 : ℝ) (n : ℝ), s₂.eval x ≤ ((n : ℝ) ^ 40)⁻¹) := by
  rintro ⟨s₂, hlo, hhi⟩
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1_lo : 1 ≤ s₂.eval 1 := hlo 1 ⟨by norm_num, le_rfl⟩
  have h1_hi : s₂.eval 1 ≤ ((n : ℝ) ^ 40)⁻¹ := hhi 1 ⟨le_rfl, by linarith⟩
  have hpow_gt : (1 : ℝ) < (n : ℝ) ^ 40 := by
    calc
      (1 : ℝ) < (2 : ℝ) ^ 40 := by norm_num
      _ ≤ (n : ℝ) ^ 40 := pow_le_pow_left₀ (by norm_num) hn_ge2 40
  have hinv_lt : ((n : ℝ) ^ 40)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt
  linarith

/-- Concrete active witness at `n = 4, k = 2` activating the Chebyshev-amplifier branch
`2 * k ≤ n + 1`: `sqfPolyS2 4 2` is a bounded-degree sum of squares satisfying `1 ≤ eval x` on
`[1, 2]`, `eval x ≤ 1` on `[0, 1] ∪ [2, 3]`, and `eval x ≤ (4 ^ 80)⁻¹` on `[3, 4]`. -/
theorem sqfPolyS2_four_two_witness :
    (∃ m_deg : ℕ, Optimization.SumOfSquares.IsUniBoundedSOS m_deg (sqfPolyS2 4 2)) ∧
      (∀ x ∈ Set.Icc (1 : ℝ) 2, 1 ≤ (sqfPolyS2 4 2).eval x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1 ∪ Set.Icc (2 : ℝ) 3, (sqfPolyS2 4 2).eval x ≤ 1) ∧
      (∀ x ∈ Set.Icc (3 : ℝ) 4, (sqfPolyS2 4 2).eval x ≤ ((4 : ℝ) ^ 80)⁻¹) := by
  obtain ⟨m_deg, hSOS, -⟩ := exists_isUniBoundedSOS_sqfPolyS2 (n := 4) (k := 2)
    (by omega) (by omega)
  refine ⟨⟨m_deg, hSOS⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact one_le_eval_sqfPolyS2 4 (k := 2) (by omega) x (by norm_num; exact hx)
  · intro x hx
    exact eval_sqfPolyS2_le_one 4 (k := 2) (by omega) x (by norm_num; exact hx)
  · intro x hx
    have h := eval_sqfPolyS2_le_inv_pow 4 (k := 2) (by omega) x (by norm_num; exact hx)
    norm_num at h ⊢
    exact h

end PolyS2

end Papers.arxiv_2107_04100
