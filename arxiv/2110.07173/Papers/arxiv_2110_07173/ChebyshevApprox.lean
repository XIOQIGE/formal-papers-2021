module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, S. Baskar, "Adaptive
   Pad\'e-Chebyshev Type Approximation of Piecewise Smooth Functions", arXiv:2110.07173,
   https://arxiv.org/abs/2110.07173. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevAliasing.TrefethenDecay
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Antitone

/-!
# Chebyshev Approximation and $L^1$ Error Estimates

This module formalizes Section 2 of Akansha and Baskar, *"Adaptive Padé-Chebyshev Type
Approximation of Piecewise Smooth Functions"* (`arXiv:2110.07173`, `arXiv:2110.07173v1`), building
on the affine interval transplant, discrete Chebyshev quadrature, Fox–Parker aliasing, and
Trefethen–Majidian decay infrastructure in `Polynomial.Chebyshev` under standard Lean axioms:

1. **Interval-transplanted Chebyshev quadrature approximant (`chebIntervalApprox`)**:
   transplants $\mathsf{C}_{d, n}[f]$ from $[-1, 1]$ to $[a, b]$ via `affineIntervalMap` and
   `affineIntervalInv`, establishing continuity, unit-interval specialization, and agreement with
   the real part of `chebyshevComplexPartialSum` on the unit circle.
2. **Upper bound $\mathbb{T}_{d, n}$ (`chebUpperBoundT`)**: explicit rational-product $L^1$ bound
   for both $d < n$ and $n \le d$, with nonnegativity on the admissible parameter range.
3. **Coefficient decay, variation comparison, and $L^1([a, b])$ error estimate**: parity-explicit
   and `coeffDecayDenom` forms of `thm_coeffbound`, comparison of $\int_a^b |g'(x)|\,\mathrm{d}x$
   with `chebyshevTNorm` (`integral_abs_deriv_le_chebyshevTNorm`), and
   `integral_abs_sub_chebIntervalApprox_le`.
4. **Behavior of $\mathbb{T}_{d, n}$**: antitone (and strictly antitone) behavior for $d < n$,
   monotone (and strictly monotone) behavior for $n \le d \le 2n - k - 1$, and the exact
   $\frac{2}{3}$ symmetry $\mathbb{T}_{n - l - 1, n} = \frac{2}{3} \mathbb{T}_{n + l, n}$.

## Main declarations

* `Papers.arxiv_2110_07173.chebIntervalApprox`, `chebIntervalApprox_def`,
  `continuous_chebIntervalApprox`, `chebIntervalApprox_neg_one_one`,
  `re_chebyshevComplexPartialSum_eq_chebIntervalApprox`
* `Papers.arxiv_2110_07173.chebUpperBoundT`, `chebUpperBoundT_def`,
  `chebUpperBoundT_of_lt`, `chebUpperBoundT_of_ge`, `chebUpperBoundT_nonneg`
* `Papers.arxiv_2110_07173.abs_chebyshevCosCoeff_comp_affineIntervalMap_le_even_odd`,
  `Papers.arxiv_2110_07173.thm_coeffbound`,
  `Papers.arxiv_2110_07173.integral_abs_deriv_le_chebyshevTNorm`
* `Papers.arxiv_2110_07173.integral_abs_sub_chebIntervalApprox_le`
* `Papers.arxiv_2110_07173.chebUpperBoundT_antitone_lt`,
  `Papers.arxiv_2110_07173.chebUpperBoundT_strictAnti_lt`,
  `Papers.arxiv_2110_07173.chebUpperBoundT_monotone_ge`,
  `Papers.arxiv_2110_07173.chebUpperBoundT_strictMono_ge`,
  `Papers.arxiv_2110_07173.chebUpperBoundT_sub_eq_two_thirds_add`

## Source correspondence

* `lpca_paper.tex` (`\label{Cheb.Approx.sec}`, lines 119–246):
  - `eq:approxcoeff`, `ChebPts.eq`, $\mathsf{C}_{d,n}[f]$, `eq:bijection1` —
    `chebIntervalApprox`
  - `thm:coeffbound` (`eq:coeffbound1`) —
    `abs_chebyshevCosCoeff_comp_affineIntervalMap_le_even_odd`, `thm_coeffbound`
  - Remark after `thm:coeffbound` (lines 172–174) — `integral_abs_deriv_le_chebyshevTNorm`
  - `thm:errestimate` (`eq:totalL1err`, `PI.def`) — `chebUpperBoundT`,
    `integral_abs_sub_chebIntervalApprox_le`
  - `UB.behavior.remark` — `chebUpperBoundT_antitone_lt`, `chebUpperBoundT_strictAnti_lt`,
    `chebUpperBoundT_monotone_ge`, `chebUpperBoundT_strictMono_ge`,
    `chebUpperBoundT_sub_eq_two_thirds_add`

## Formalization Notes

* `thm:coeffbound` and `thm:errestimate`: when $\|f^{(k)}\|_T$ is evaluated via the classical
  derivative $(f^{(k)})'$, absolute continuity must include $f^{(k)}$ (`m ≤ k`, as stated in
  `errorestimate.thm` line 547 and noted in the remark on lines 172–174), since a continuous
  piecewise-linear function such as $\max(0, x)$ on $[-1, 1]$ ($k = 1$) has $f$ absolutely
  continuous and $(f')' = 0$ outside $\{0\}$ while $c_2(f) = \frac{2}{3\pi} > 0$.
-/

public section

open Filter MeasureTheory Set
open scoped Polynomial Real

namespace Papers.arxiv_2110_07173

/-! ### 1. Interval-transplanted Chebyshev quadrature approximation -/

/-- The degree-$d$ Chebyshev quadrature partial sum $\mathsf{C}_{d, n}[f]$ of
$f : \mathbb{R} \to \mathbb{R}$ transplanted from $[-1, 1]$ to $[a, b]$ via `affineIntervalMap`
and `affineIntervalInv`. -/
@[expose] noncomputable def chebIntervalApprox (a b : ℝ) (f : ℝ → ℝ) (d n : ℕ) (x : ℝ) : ℝ :=
  Polynomial.Chebyshev.chebyshevQuadPartialSum
    (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) d n
    (Polynomial.Chebyshev.affineIntervalInv a b x)

/-- Definitional formula for `chebIntervalApprox`. -/
theorem chebIntervalApprox_def (a b : ℝ) (f : ℝ → ℝ) (d n : ℕ) (x : ℝ) :
    chebIntervalApprox a b f d n x =
      Polynomial.Chebyshev.chebyshevQuadPartialSum
        (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) d n
        (Polynomial.Chebyshev.affineIntervalInv a b x) := rfl

/-- For any $a, b, f, d, n$, the transplanted Chebyshev quadrature approximant
`chebIntervalApprox a b f d n` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_chebIntervalApprox (a b : ℝ) (f : ℝ → ℝ) (d n : ℕ) :
    Continuous (chebIntervalApprox a b f d n) := by
  rw [show chebIntervalApprox a b f d n = fun x ↦
      Polynomial.Chebyshev.chebyshevQuadPartialSum
        (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) d n
        (Polynomial.Chebyshev.affineIntervalInv a b x) from
    funext (chebIntervalApprox_def a b f d n)]
  exact Polynomial.Chebyshev.continuous_chebyshevQuadPartialSum_affineIntervalInv f a b d n

/-- On the reference interval $[-1, 1]$, `chebIntervalApprox` reduces to
`Polynomial.Chebyshev.chebyshevQuadPartialSum`. -/
@[simp, grind =]
theorem chebIntervalApprox_neg_one_one (f : ℝ → ℝ) (d n : ℕ) (x : ℝ) :
    chebIntervalApprox (-1) 1 f d n x =
      Polynomial.Chebyshev.chebyshevQuadPartialSum f d n x := by
  rw [chebIntervalApprox_def,
    show f ∘ Polynomial.Chebyshev.affineIntervalMap (-1) 1 = f from by
      ext y; simp [Polynomial.Chebyshev.affineIntervalMap_neg_one_one],
    show Polynomial.Chebyshev.affineIntervalInv (-1) 1 x = x from by
      rw [Polynomial.Chebyshev.affineIntervalInv_def]; ring]

/-- Evaluating `chebIntervalApprox` at `affineIntervalMap a b y` when $a \ne b$ recovers the
reference partial sum on $[-1, 1]$. -/
theorem chebIntervalApprox_comp_affineIntervalMap {a b : ℝ} (hab : a ≠ b)
    (f : ℝ → ℝ) (d n : ℕ) (y : ℝ) :
    chebIntervalApprox a b f d n (Polynomial.Chebyshev.affineIntervalMap a b y) =
      Polynomial.Chebyshev.chebyshevQuadPartialSum
        (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) d n y := by
  rw [chebIntervalApprox_def, Polynomial.Chebyshev.affineIntervalInv_affineIntervalMap hab]

/-- For $a < b$ and $x \in [a, b]$, the real part of the complex Chebyshev quadrature partial sum
at $z = \exp(i \arccos(G_{a,b}^{-1}(x)))$ equals `chebIntervalApprox a b f d n x`. -/
theorem re_chebyshevComplexPartialSum_eq_chebIntervalApprox {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ) (d n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (Polynomial.Chebyshev.chebyshevComplexPartialSum
        (Polynomial.Chebyshev.chebyshevQuadCoeff
          (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n) d
        (Complex.exp
          (Complex.I * Real.arccos (Polynomial.Chebyshev.affineIntervalInv a b x)))).re =
      chebIntervalApprox a b f d n x := by
  rw [chebIntervalApprox_def]
  exact Polynomial.Chebyshev.re_chebyshevComplexPartialSum_chebyshevQuadCoeff
    (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) d n
    (Polynomial.Chebyshev.affineIntervalInv_mem_Icc hab hx)

/-! ### 2. The $L^1$ error upper bound $\mathbb{T}_{d, n}$ -/

/-- Upper bound $\mathbb{T}_{d, n}$ on the $L^1([a, b])$ truncated Chebyshev quadrature error
with interval endpoints $a, b$, variation seminorm $V_k$, smoothness order $k$, truncation
degree $d$, and quadrature node count $n$. -/
@[expose] noncomputable def chebUpperBoundT (a b V_k : ℝ) (k d n : ℕ) : ℝ :=
  if d < n then
    ((b - a) / 2) ^ (k + 2) * (4 * V_k / ((k : ℝ) * Real.pi)) *
      (if k % 2 = 0 then
        Polynomial.Chebyshev.piProd (k / 2) 1 1 (d : ℝ) +
          Polynomial.Chebyshev.piProd (k / 2) 1 2 (d : ℝ)
      else
        Polynomial.Chebyshev.piProd (k / 2) 0 0 (d : ℝ) +
          Polynomial.Chebyshev.piProd (k / 2) 0 1 (d : ℝ))
  else
    ((b - a) / 2) ^ (k + 2) * (6 * V_k / ((k : ℝ) * Real.pi)) *
      (if k % 2 = 0 then
        Polynomial.Chebyshev.piProd (k / 2) 1 0 ((2 * n - d : ℕ) : ℝ) +
          Polynomial.Chebyshev.piProd (k / 2) 1 1 ((2 * n - d : ℕ) : ℝ)
      else
        Polynomial.Chebyshev.piProd (k / 2) 0 (-1) ((2 * n - d : ℕ) : ℝ) +
          Polynomial.Chebyshev.piProd (k / 2) 0 0 ((2 * n - d : ℕ) : ℝ))

/-- Definitional formula for `chebUpperBoundT`. -/
theorem chebUpperBoundT_def (a b V_k : ℝ) (k d n : ℕ) :
    chebUpperBoundT a b V_k k d n =
      if d < n then
        ((b - a) / 2) ^ (k + 2) * (4 * V_k / ((k : ℝ) * Real.pi)) *
          (if k % 2 = 0 then
            Polynomial.Chebyshev.piProd (k / 2) 1 1 (d : ℝ) +
              Polynomial.Chebyshev.piProd (k / 2) 1 2 (d : ℝ)
          else
            Polynomial.Chebyshev.piProd (k / 2) 0 0 (d : ℝ) +
              Polynomial.Chebyshev.piProd (k / 2) 0 1 (d : ℝ))
      else
        ((b - a) / 2) ^ (k + 2) * (6 * V_k / ((k : ℝ) * Real.pi)) *
          (if k % 2 = 0 then
            Polynomial.Chebyshev.piProd (k / 2) 1 0 ((2 * n - d : ℕ) : ℝ) +
              Polynomial.Chebyshev.piProd (k / 2) 1 1 ((2 * n - d : ℕ) : ℝ)
          else
            Polynomial.Chebyshev.piProd (k / 2) 0 (-1) ((2 * n - d : ℕ) : ℝ) +
              Polynomial.Chebyshev.piProd (k / 2) 0 0 ((2 * n - d : ℕ) : ℝ)) := rfl

/-- Evaluation of `chebUpperBoundT` in the regime $d < n$. -/
@[simp, grind =]
theorem chebUpperBoundT_of_lt {a b V_k : ℝ} {k d n : ℕ} (hdn : d < n) :
    chebUpperBoundT a b V_k k d n =
      ((b - a) / 2) ^ (k + 2) * (4 * V_k / ((k : ℝ) * Real.pi)) *
        (if k % 2 = 0 then
          Polynomial.Chebyshev.piProd (k / 2) 1 1 (d : ℝ) +
            Polynomial.Chebyshev.piProd (k / 2) 1 2 (d : ℝ)
        else
          Polynomial.Chebyshev.piProd (k / 2) 0 0 (d : ℝ) +
            Polynomial.Chebyshev.piProd (k / 2) 0 1 (d : ℝ)) := by
  rw [chebUpperBoundT_def, ite_eq_left_iff.mpr fun h ↦ absurd hdn h]

/-- Evaluation of `chebUpperBoundT` in the regime $n \le d$. -/
@[simp, grind =]
theorem chebUpperBoundT_of_ge {a b V_k : ℝ} {k d n : ℕ} (hnd : n ≤ d) :
    chebUpperBoundT a b V_k k d n =
      ((b - a) / 2) ^ (k + 2) * (6 * V_k / ((k : ℝ) * Real.pi)) *
        (if k % 2 = 0 then
          Polynomial.Chebyshev.piProd (k / 2) 1 0 ((2 * n - d : ℕ) : ℝ) +
            Polynomial.Chebyshev.piProd (k / 2) 1 1 ((2 * n - d : ℕ) : ℝ)
        else
          Polynomial.Chebyshev.piProd (k / 2) 0 (-1) ((2 * n - d : ℕ) : ℝ) +
            Polynomial.Chebyshev.piProd (k / 2) 0 0 ((2 * n - d : ℕ) : ℝ)) := by
  rw [chebUpperBoundT_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hnd)]

private lemma piProd_lt_branch_pos {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    0 < if k % 2 = 0 then
        Polynomial.Chebyshev.piProd (k / 2) 1 1 (d : ℝ) +
          Polynomial.Chebyshev.piProd (k / 2) 1 2 (d : ℝ)
      else
        Polynomial.Chebyshev.piProd (k / 2) 0 0 (d : ℝ) +
          Polynomial.Chebyshev.piProd (k / 2) 0 1 (d : ℝ) := by
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · have hs : 1 ≤ s := by omega
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right s two_pos]
    have hd : ((2 * s : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hkd
    push_cast at hd
    exact add_pos
      (Polynomial.Chebyshev.piProd_pos (by push_cast; linarith))
      (Polynomial.Chebyshev.piProd_pos (by push_cast; linarith))
  · simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 2),
      one_ne_zero, ↓reduceIte, show (2 * s + 1) / 2 = s by omega]
    have hd : ((2 * s + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hkd
    push_cast at hd
    exact add_pos
      (Polynomial.Chebyshev.piProd_pos (by push_cast; linarith))
      (Polynomial.Chebyshev.piProd_pos (by push_cast; linarith))

private lemma piProd_ge_branch_pos {k η : ℕ} (hk : 1 ≤ k) (hkη : k + 1 ≤ η) :
    0 < if k % 2 = 0 then
        Polynomial.Chebyshev.piProd (k / 2) 1 0 (η : ℝ) +
          Polynomial.Chebyshev.piProd (k / 2) 1 1 (η : ℝ)
      else
        Polynomial.Chebyshev.piProd (k / 2) 0 (-1) (η : ℝ) +
          Polynomial.Chebyshev.piProd (k / 2) 0 0 (η : ℝ) := by
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · have hs : 1 ≤ s := by omega
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right s two_pos]
    have hη : ((2 * s + 1 : ℕ) : ℝ) ≤ (η : ℝ) := Nat.cast_le.mpr hkη
    push_cast at hη
    exact add_pos
      (Polynomial.Chebyshev.piProd_pos (by push_cast; linarith))
      (Polynomial.Chebyshev.piProd_pos (by push_cast; linarith))
  · simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 2),
      one_ne_zero, ↓reduceIte, show (2 * s + 1) / 2 = s by omega]
    have hη : ((2 * s + 2 : ℕ) : ℝ) ≤ (η : ℝ) := Nat.cast_le.mpr hkη
    push_cast at hη
    exact add_pos
      (Polynomial.Chebyshev.piProd_pos (by push_cast; linarith))
      (Polynomial.Chebyshev.piProd_pos (by push_cast; linarith))

/-- Nonnegativity of `chebUpperBoundT` on the admissible parameter range. -/
theorem chebUpperBoundT_nonneg {a b V_k : ℝ} (hab : a ≤ b) (hV : 0 ≤ V_k)
    {k d n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (hkd : k ≤ d) (hdn : d ≤ 2 * n - k - 1) :
    0 ≤ chebUpperBoundT a b V_k k d n := by
  have hba : 0 ≤ (b - a) / 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hlt : d < n
  · rw [chebUpperBoundT_of_lt hlt]
    have hpi := (piProd_lt_branch_pos hk hkd).le
    positivity
  · have hnd : n ≤ d := Nat.le_of_not_lt hlt
    rw [chebUpperBoundT_of_ge hnd]
    have hpi := (piProd_ge_branch_pos hk (by omega : k + 1 ≤ 2 * n - d)).le
    positivity

/-! ### 3. Coefficient decay bound -/

/-- The Trefethen–Majidian decay bound on Chebyshev cosine coefficients of $f \circ G_{a,b}$,
expressed with `Polynomial.Chebyshev.coeffDecayDenom`. -/
theorem thm_coeffbound {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (k : ℕ)
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv k f) (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ)))
      volume 0 Real.pi)
    {j : ℕ} (hkj : k + 1 ≤ j) :
    |Polynomial.Chebyshev.chebyshevCosCoeff (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) j| ≤
      ((b - a) / 2) ^ (k + 1) *
        (2 * Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f)) /
        (Real.pi * Polynomial.Chebyshev.coeffDecayDenom k j) :=
  Polynomial.Chebyshev.abs_chebyshevCosCoeff_comp_affineIntervalMap_le hab k hac hint hkj

/-- Parity-explicit form of the Chebyshev coefficient decay bound with explicit integer-indexed
product denominators. -/
theorem abs_chebyshevCosCoeff_comp_affineIntervalMap_le_even_odd {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (k : ℕ)
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv k f) (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ)))
      volume 0 Real.pi)
    {j : ℕ} (hkj : k + 1 ≤ j) :
    |Polynomial.Chebyshev.chebyshevCosCoeff (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) j| ≤
      if k % 2 = 0 then
        ((b - a) / 2) ^ (2 * (k / 2) + 1) *
            (2 * Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f)) /
          (Real.pi *
            ∏ i ∈ Finset.Icc (-((k / 2 : ℕ) : ℤ)) ((k / 2 : ℕ) : ℤ), ((j : ℝ) + 2 * (i : ℝ)))
      else
        ((b - a) / 2) ^ (2 * (k / 2) + 2) *
            (2 * Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f)) /
          (Real.pi *
            ∏ i ∈ Finset.Icc (-((k / 2 : ℕ) : ℤ)) (((k / 2 : ℕ) : ℤ) + 1),
              ((j : ℝ) + 2 * (i : ℝ) - 1)) := by
  have hbase := thm_coeffbound hab k hac hint hkj
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right s two_pos]
    rwa [Polynomial.Chebyshev.coeffDecayDenom_even] at hbase
  · simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 2),
      one_ne_zero, ↓reduceIte, show (2 * s + 1) / 2 = s by omega,
      show 2 * s + 1 + 1 = 2 * s + 2 by omega] at hbase ⊢
    rwa [Polynomial.Chebyshev.coeffDecayDenom_odd] at hbase

/-- Even-order specialization ($k = 2s$) of `thm_coeffbound`. -/
theorem abs_chebyshevCosCoeff_comp_affineIntervalMap_le_even {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (s : ℕ)
    (hac : ∀ m ≤ 2 * s, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable
      (fun θ ↦
        deriv (iteratedDeriv (2 * s) f) (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ)))
      volume 0 Real.pi)
    {j : ℕ} (hsj : 2 * s + 1 ≤ j) :
    |Polynomial.Chebyshev.chebyshevCosCoeff (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) j| ≤
      ((b - a) / 2) ^ (2 * s + 1) *
          (2 * Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv (2 * s) f)) /
        (Real.pi * ∏ i ∈ Finset.Icc (-(s : ℤ)) (s : ℤ), ((j : ℝ) + 2 * (i : ℝ))) := by
  have hbase := thm_coeffbound hab (2 * s) hac hint hsj
  rwa [Polynomial.Chebyshev.coeffDecayDenom_even] at hbase

/-- Odd-order specialization ($k = 2s + 1$) of `thm_coeffbound`. -/
theorem abs_chebyshevCosCoeff_comp_affineIntervalMap_le_odd {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (s : ℕ)
    (hac : ∀ m ≤ 2 * s + 1, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable
      (fun θ ↦
        deriv (iteratedDeriv (2 * s + 1) f)
          (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ)))
      volume 0 Real.pi)
    {j : ℕ} (hsj : 2 * s + 2 ≤ j) :
    |Polynomial.Chebyshev.chebyshevCosCoeff (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) j| ≤
      ((b - a) / 2) ^ (2 * s + 2) *
          (2 * Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv (2 * s + 1) f)) /
        (Real.pi *
          ∏ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1), ((j : ℝ) + 2 * (i : ℝ) - 1)) := by
  have hbase := thm_coeffbound hab (2 * s + 1) hac hint hsj
  rw [show 2 * s + 1 + 1 = 2 * s + 2 by omega, Polynomial.Chebyshev.coeffDecayDenom_odd] at hbase
  exact hbase

/-- For an absolutely continuous function $g$ on $[a, b]$ ($a \le b$), its classical total
variation $\int_a^b |g'(x)|\,\mathrm{d}x$ equals
$\frac{b - a}{2} \int_0^\pi |g'(G_{a,b}(\cos \theta))|\,\sin\theta\,\mathrm{d}\theta$ and is
bounded above by $\frac{b - a}{2}\,\|g\|_T$. -/
theorem integral_abs_deriv_le_chebyshevTNorm {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hint : IntervalIntegrable
      (fun θ ↦ deriv g (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ)))
      volume 0 Real.pi) :
    ∫ x in a..b, |deriv g x| ≤
      ((b - a) / 2) * Polynomial.Chebyshev.chebyshevTNorm a b g := by
  let φ : ℝ → ℝ := fun θ ↦ Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ)
  have hφ_eq : φ = fun θ ↦ a + (b - a) * (Real.cos θ + 1) / 2 := by
    ext θ; simp [φ, Polynomial.Chebyshev.affineIntervalMap_def]
  have hφ_cd : ContDiff ℝ 1 φ := by rw [hφ_eq]; fun_prop
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 Real.pi :=
    hφ_cd.contDiffOn.absolutelyContinuousOnInterval
  have hφ_anti : AntitoneOn φ (Set.Icc 0 Real.pi) := fun θ₁ h₁ θ₂ h₂ h₁₂ ↦ by
    simp only [hφ_eq]
    have hcos : Real.cos θ₂ ≤ Real.cos θ₁ := Real.strictAntiOn_cos.antitoneOn h₁ h₂ h₁₂
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    nlinarith
  have hφ0 : φ 0 = b := by simp [hφ_eq]; ring
  have hφpi : φ Real.pi = a := by simp [hφ_eq]
  have hg_abs : IntervalIntegrable (fun x ↦ |deriv g x|) volume (φ 0) (φ Real.pi) := by
    rw [hφ0, hφpi]; exact hg.intervalIntegrable_deriv.abs.symm
  have hcov := hφ_ac.integral_deriv_smul_comp_of_antitoneOn Real.pi_pos.le hφ_anti hg_abs
  rw [hφ0, hφpi, intervalIntegral.integral_symm a b] at hcov
  have hderiv_φ : ∀ θ, deriv φ θ = -((b - a) / 2) * Real.sin θ := fun θ ↦ by
    rw [hφ_eq]
    have hd :=
      ((((Real.hasDerivAt_cos θ).add_const (1 : ℝ)).const_mul (b - a)).div_const 2).const_add a
    rw [hd.deriv]; ring
  have hcov' : ∫ x in a..b, |deriv g x| =
      ((b - a) / 2) * ∫ θ in (0 : ℝ)..Real.pi, |deriv g (φ θ)| * Real.sin θ := by
    have hneg := congrArg Neg.neg hcov
    rw [neg_neg, ← intervalIntegral.integral_neg] at hneg
    rw [← hneg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hderiv_φ, smul_eq_mul]; ring
  rw [hcov', Polynomial.Chebyshev.chebyshevTNorm_def]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    (hint.abs.mul_continuousOn Real.continuous_sin.continuousOn) hint.abs fun θ _ ↦ ?_
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.sin_le_one θ)

/-! ### 4. $L^1([a, b])$ error estimate for $\mathsf{C}_{d, n}[f]$ -/

/-- $L^1([a, b])$ error estimate for the interval-transplanted Chebyshev quadrature partial sum
`chebIntervalApprox a b f d n` in terms of `chebUpperBoundT`. -/
theorem integral_abs_sub_chebIntervalApprox_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {k n d : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (hkd : k ≤ d) (hdn : d ≤ 2 * n - k - 1)
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv k f) (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ)))
      volume 0 Real.pi) :
    ∫ x in a..b, |f x - chebIntervalApprox a b f d n x| ≤
      chebUpperBoundT a b (Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f)) k d n := by
  have hcongr : (∫ x in a..b, |f x - chebIntervalApprox a b f d n x|) =
      ∫ x in a..b,
        |f x - Polynomial.Chebyshev.chebyshevQuadPartialSum
          (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) d n
          (Polynomial.Chebyshev.affineIntervalInv a b x)| := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [chebIntervalApprox_def]
  rw [hcongr]
  by_cases hlt : d < n
  · rw [chebUpperBoundT_of_lt hlt]
    exact Polynomial.Chebyshev.integral_abs_sub_chebyshevQuadPartialSum_le_piProd_lt
      hab hk hkd hlt hac hint
  · have hnd : n ≤ d := Nat.le_of_not_lt hlt
    rw [chebUpperBoundT_of_ge hnd]
    exact Polynomial.Chebyshev.integral_abs_sub_chebyshevQuadPartialSum_le_piProd_ge
      hab hk hkn hnd hdn hac hint

/-! ### 5. Monotonicity and $\frac{2}{3}$-symmetry of $\mathbb{T}_{d, n}$ -/

private lemma piProd_strictAnti_of_lt {s : ℕ} {α β : ℤ} {x₁ x₂ : ℝ}
    (hs : -(s : ℤ) ≤ (s : ℤ) - α)
    (hx₁ : 0 < x₁ - 2 * (s : ℝ) + (β : ℝ)) (hx : x₁ < x₂) :
    Polynomial.Chebyshev.piProd s α β x₂ < Polynomial.Chebyshev.piProd s α β x₁ := by
  rw [Polynomial.Chebyshev.piProd_def, Polynomial.Chebyshev.piProd_def]
  set S : Finset ℤ := Finset.Icc (-(s : ℤ)) ((s : ℤ) - α)
  have hmem : ∀ i ∈ S, 0 < x₁ + 2 * (i : ℝ) + (β : ℝ) := fun i hi ↦ by
    have hi1 : -(s : ℤ) ≤ i := (Finset.mem_Icc.mp hi).1
    have hi1' : -(s : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    linarith
  have hlt : ∀ i ∈ S, x₁ + 2 * (i : ℝ) + (β : ℝ) < x₂ + 2 * (i : ℝ) + (β : ℝ) := fun i _ ↦ by
    linarith
  have hi0 : -(s : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, hs⟩
  have hprod_pos : 0 < ∏ i ∈ S, (x₁ + 2 * (i : ℝ) + (β : ℝ)) := Finset.prod_pos hmem
  have hprod_lt :
      ∏ i ∈ S, (x₁ + 2 * (i : ℝ) + (β : ℝ)) < ∏ i ∈ S, (x₂ + 2 * (i : ℝ) + (β : ℝ)) := by
    rw [← Finset.mul_prod_erase S _ hi0, ← Finset.mul_prod_erase S _ hi0]
    have hrest_pos : 0 < ∏ i ∈ S.erase (-(s : ℤ)), (x₁ + 2 * (i : ℝ) + (β : ℝ)) :=
      Finset.prod_pos fun i hi ↦ hmem i (Finset.mem_of_mem_erase hi)
    have hrest_le :
        ∏ i ∈ S.erase (-(s : ℤ)), (x₁ + 2 * (i : ℝ) + (β : ℝ)) ≤
          ∏ i ∈ S.erase (-(s : ℤ)), (x₂ + 2 * (i : ℝ) + (β : ℝ)) :=
      Finset.prod_le_prod₀ (fun i hi ↦ (hmem i (Finset.mem_of_mem_erase hi)).le)
        fun i hi ↦ (hlt i (Finset.mem_of_mem_erase hi)).le
    have hfirst_lt :
        x₁ + 2 * ((-(s : ℤ) : ℤ) : ℝ) + (β : ℝ) <
          x₂ + 2 * ((-(s : ℤ) : ℤ) : ℝ) + (β : ℝ) := hlt _ hi0
    have hfirst_pos : 0 < x₂ + 2 * ((-(s : ℤ) : ℤ) : ℝ) + (β : ℝ) :=
      (hmem _ hi0).trans hfirst_lt
    calc
      (x₁ + 2 * ((-(s : ℤ) : ℤ) : ℝ) + (β : ℝ)) *
          ∏ i ∈ S.erase (-(s : ℤ)), (x₁ + 2 * (i : ℝ) + (β : ℝ))
          < (x₂ + 2 * ((-(s : ℤ) : ℤ) : ℝ) + (β : ℝ)) *
              ∏ i ∈ S.erase (-(s : ℤ)), (x₁ + 2 * (i : ℝ) + (β : ℝ)) :=
            mul_lt_mul_of_pos_right hfirst_lt hrest_pos
      _ ≤ (x₂ + 2 * ((-(s : ℤ) : ℤ) : ℝ) + (β : ℝ)) *
              ∏ i ∈ S.erase (-(s : ℤ)), (x₂ + 2 * (i : ℝ) + (β : ℝ)) :=
            mul_le_mul_of_nonneg_left hrest_le hfirst_pos.le
  exact inv_strictAnti₀ hprod_pos hprod_lt

private lemma piProd_antitone_of_le {s : ℕ} {α β : ℤ} {x₁ x₂ : ℝ}
    (hs : -(s : ℤ) ≤ (s : ℤ) - α)
    (hx₁ : 0 < x₁ - 2 * (s : ℝ) + (β : ℝ)) (hx : x₁ ≤ x₂) :
    Polynomial.Chebyshev.piProd s α β x₂ ≤ Polynomial.Chebyshev.piProd s α β x₁ := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  · exact (piProd_strictAnti_of_lt hs hx₁ hlt).le

/-- Strict antitone behavior of `chebUpperBoundT` in the degree $d$ for $d < n$ when
$a < b$ and $0 < V_k$. -/
theorem chebUpperBoundT_strictAnti_lt {a b V_k : ℝ} (hab : a < b) (hV : 0 < V_k)
    {k d₁ d₂ n : ℕ} (hk : 1 ≤ k) (hkd₁ : k ≤ d₁) (hd₁₂ : d₁ < d₂) (hd₂n : d₂ < n) :
    chebUpperBoundT a b V_k k d₂ n < chebUpperBoundT a b V_k k d₁ n := by
  have hd₁n : d₁ < n := hd₁₂.trans hd₂n
  rw [chebUpperBoundT_of_lt hd₂n, chebUpperBoundT_of_lt hd₁n]
  have hba : 0 < (b - a) / 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcoeff : 0 < ((b - a) / 2) ^ (k + 2) * (4 * V_k / ((k : ℝ) * Real.pi)) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hcoeff
  have hd_lt : (d₁ : ℝ) < (d₂ : ℝ) := Nat.cast_lt.mpr hd₁₂
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · have hs : 1 ≤ s := by omega
    have hs_le : -(s : ℤ) ≤ (s : ℤ) - 1 := by omega
    have hd : ((2 * s : ℕ) : ℝ) ≤ (d₁ : ℝ) := Nat.cast_le.mpr hkd₁
    push_cast at hd
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right s two_pos]
    exact add_lt_add
      (piProd_strictAnti_of_lt hs_le (by push_cast; linarith) hd_lt)
      (piProd_strictAnti_of_lt hs_le (by push_cast; linarith) hd_lt)
  · have hs_le : -(s : ℤ) ≤ (s : ℤ) - 0 := by omega
    have hd : ((2 * s + 1 : ℕ) : ℝ) ≤ (d₁ : ℝ) := Nat.cast_le.mpr hkd₁
    push_cast at hd
    simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 2),
      one_ne_zero, ↓reduceIte, show (2 * s + 1) / 2 = s by omega]
    exact add_lt_add
      (piProd_strictAnti_of_lt hs_le (by push_cast; linarith) hd_lt)
      (piProd_strictAnti_of_lt hs_le (by push_cast; linarith) hd_lt)

/-- Antitone behavior of `chebUpperBoundT` in the degree $d$ for $d < n$. -/
theorem chebUpperBoundT_antitone_lt {a b V_k : ℝ} (hab : a ≤ b) (hV : 0 ≤ V_k)
    {k d₁ d₂ n : ℕ} (hk : 1 ≤ k) (hkd₁ : k ≤ d₁) (hd₁₂ : d₁ ≤ d₂) (hd₂n : d₂ < n) :
    chebUpperBoundT a b V_k k d₂ n ≤ chebUpperBoundT a b V_k k d₁ n := by
  have hd₁n : d₁ < n := hd₁₂.trans_lt hd₂n
  rw [chebUpperBoundT_of_lt hd₂n, chebUpperBoundT_of_lt hd₁n]
  have hba : 0 ≤ (b - a) / 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcoeff : 0 ≤ ((b - a) / 2) ^ (k + 2) * (4 * V_k / ((k : ℝ) * Real.pi)) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hcoeff
  have hd_le : (d₁ : ℝ) ≤ (d₂ : ℝ) := Nat.cast_le.mpr hd₁₂
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · have hs : 1 ≤ s := by omega
    have hs_le : -(s : ℤ) ≤ (s : ℤ) - 1 := by omega
    have hd : ((2 * s : ℕ) : ℝ) ≤ (d₁ : ℝ) := Nat.cast_le.mpr hkd₁
    push_cast at hd
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right s two_pos]
    exact add_le_add
      (piProd_antitone_of_le hs_le (by push_cast; linarith) hd_le)
      (piProd_antitone_of_le hs_le (by push_cast; linarith) hd_le)
  · have hs_le : -(s : ℤ) ≤ (s : ℤ) - 0 := by omega
    have hd : ((2 * s + 1 : ℕ) : ℝ) ≤ (d₁ : ℝ) := Nat.cast_le.mpr hkd₁
    push_cast at hd
    simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 2),
      one_ne_zero, ↓reduceIte, show (2 * s + 1) / 2 = s by omega]
    exact add_le_add
      (piProd_antitone_of_le hs_le (by push_cast; linarith) hd_le)
      (piProd_antitone_of_le hs_le (by push_cast; linarith) hd_le)

/-- Strict monotone behavior of `chebUpperBoundT` in the degree $d$ for $n \le d \le 2n - k - 1$
when $a < b$ and $0 < V_k$. -/
theorem chebUpperBoundT_strictMono_ge {a b V_k : ℝ} (hab : a < b) (hV : 0 < V_k)
    {k n d₁ d₂ : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (hnd₁ : n ≤ d₁) (hd₁₂ : d₁ < d₂)
    (hd₂ : d₂ ≤ 2 * n - k - 1) :
    chebUpperBoundT a b V_k k d₁ n < chebUpperBoundT a b V_k k d₂ n := by
  have hnd₂ : n ≤ d₂ := hnd₁.trans hd₁₂.le
  rw [chebUpperBoundT_of_ge hnd₁, chebUpperBoundT_of_ge hnd₂]
  have hba : 0 < (b - a) / 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcoeff : 0 < ((b - a) / 2) ^ (k + 2) * (6 * V_k / ((k : ℝ) * Real.pi)) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hcoeff
  have hη_lt : ((2 * n - d₂ : ℕ) : ℝ) < ((2 * n - d₁ : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (by omega)
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · have hs : 1 ≤ s := by omega
    have hs_le : -(s : ℤ) ≤ (s : ℤ) - 1 := by omega
    have hη : ((2 * s + 1 : ℕ) : ℝ) ≤ ((2 * n - d₂ : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    push_cast at hη
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right s two_pos]
    exact add_lt_add
      (piProd_strictAnti_of_lt hs_le (by push_cast; linarith) hη_lt)
      (piProd_strictAnti_of_lt hs_le (by push_cast; linarith) hη_lt)
  · have hs_le : -(s : ℤ) ≤ (s : ℤ) - 0 := by omega
    have hη : ((2 * s + 2 : ℕ) : ℝ) ≤ ((2 * n - d₂ : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    push_cast at hη
    simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 2),
      one_ne_zero, ↓reduceIte, show (2 * s + 1) / 2 = s by omega]
    exact add_lt_add
      (piProd_strictAnti_of_lt hs_le (by push_cast; linarith) hη_lt)
      (piProd_strictAnti_of_lt hs_le (by push_cast; linarith) hη_lt)

/-- Monotone behavior of `chebUpperBoundT` in the degree $d$ for $n \le d \le 2n - k - 1$. -/
theorem chebUpperBoundT_monotone_ge {a b V_k : ℝ} (hab : a ≤ b) (hV : 0 ≤ V_k)
    {k n d₁ d₂ : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (hnd₁ : n ≤ d₁) (hd₁₂ : d₁ ≤ d₂)
    (hd₂ : d₂ ≤ 2 * n - k - 1) :
    chebUpperBoundT a b V_k k d₁ n ≤ chebUpperBoundT a b V_k k d₂ n := by
  have hnd₂ : n ≤ d₂ := hnd₁.trans hd₁₂
  rw [chebUpperBoundT_of_ge hnd₁, chebUpperBoundT_of_ge hnd₂]
  have hba : 0 ≤ (b - a) / 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcoeff : 0 ≤ ((b - a) / 2) ^ (k + 2) * (6 * V_k / ((k : ℝ) * Real.pi)) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hcoeff
  have hη_le : ((2 * n - d₂ : ℕ) : ℝ) ≤ ((2 * n - d₁ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by omega)
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · have hs : 1 ≤ s := by omega
    have hs_le : -(s : ℤ) ≤ (s : ℤ) - 1 := by omega
    have hη : ((2 * s + 1 : ℕ) : ℝ) ≤ ((2 * n - d₂ : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    push_cast at hη
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right s two_pos]
    exact add_le_add
      (piProd_antitone_of_le hs_le (by push_cast; linarith) hη_le)
      (piProd_antitone_of_le hs_le (by push_cast; linarith) hη_le)
  · have hs_le : -(s : ℤ) ≤ (s : ℤ) - 0 := by omega
    have hη : ((2 * s + 2 : ℕ) : ℝ) ≤ ((2 * n - d₂ : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    push_cast at hη
    simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 2),
      one_ne_zero, ↓reduceIte, show (2 * s + 1) / 2 = s by omega]
    exact add_le_add
      (piProd_antitone_of_le hs_le (by push_cast; linarith) hη_le)
      (piProd_antitone_of_le hs_le (by push_cast; linarith) hη_le)

/-- Exact symmetry $\mathbb{T}_{n - l - 1, n} = \frac{2}{3} \mathbb{T}_{n + l, n}$ for
$1 \le k$, $k + 1 \le n$, and $0 \le l \le n - k - 1$. -/
theorem chebUpperBoundT_sub_eq_two_thirds_add {a b V_k : ℝ} {k n l : ℕ}
    (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (hl : l ≤ n - k - 1) :
    chebUpperBoundT a b V_k k (n - l - 1) n =
      (2 / 3 : ℝ) * chebUpperBoundT a b V_k k (n + l) n := by
  have hlt : n - l - 1 < n := by omega
  have hge : n ≤ n + l := Nat.le_add_right n l
  rw [chebUpperBoundT_of_lt hlt, chebUpperBoundT_of_ge hge]
  have hshift : ∀ (α β γ : ℤ), γ = β - 1 →
      Polynomial.Chebyshev.piProd (k / 2) α β ((n - l - 1 : ℕ) : ℝ) =
        Polynomial.Chebyshev.piProd (k / 2) α γ ((2 * n - (n + l) : ℕ) : ℝ) := by
    intro α β γ hγ
    subst hγ
    have hm : 2 * n - (n + l) = n - l := by omega
    have h1 : 1 ≤ n - l := by omega
    rw [hm, Polynomial.Chebyshev.piProd_def, Polynomial.Chebyshev.piProd_def,
      Nat.cast_sub h1, Nat.cast_one]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hshift 1 1 0 rfl, hshift 1 2 1 rfl, hshift 0 0 (-1) rfl, hshift 0 1 0 rfl]
  split_ifs <;> ring

end Papers.arxiv_2110_07173
