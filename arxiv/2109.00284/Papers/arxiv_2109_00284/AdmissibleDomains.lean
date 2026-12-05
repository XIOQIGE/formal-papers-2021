module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Peran, M. Resman, J.P. Rolin, T. Servi,
   "Linearization of complex hyperbolic Dulac germs", arXiv:2109.00284,
   https://arxiv.org/abs/2109.00284, DOI: https://doi.org/10.1016/j.jmaa.2021.125833. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00284.StandardQuadraticDomains

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Admissible Domains and Domain Invariance (`Proposition 3.4`)

Monotonicity, asymptotics, and series summability of the logarithmic comparison scales
$M_{\varepsilon, k}$ and $\rho^\pm_{\beta, \varepsilon, k}$, symmetry and union closure of
$(\beta, \varepsilon, k)$-domains (`Remark 3.2`), and the invariance theorem
(`Proposition 3.4`) for *Linearization of complex hyperbolic Dulac germs* (`arXiv:2109.00284`).

## Source correspondence

* Section 3.1 (`main.tex`, lines 472–544).
* Section 3.3 (`main.tex`, lines 696–811).

## Formalization notes

* `main.tex:531` claims that the opposite $-h_u$ of an upper map of type $(\beta, \varepsilon, k)$
  is a lower map of type $(\beta, \varepsilon, k)$. This holds for $\Im(\beta) \ge 0$ and holds
  universally under conjugation $\beta \mapsto \overline{\beta}$, but can fail when
  $\Im(\beta) < 0$ (witnessed by `not_isLowerMap_neg_of_isUpperMap_im_neg`); see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Asymptotics Complex Filter Finset Real Set
open scoped Topology

namespace Papers.arxiv_2109_00284

/-! ### 1. Properties of `M_{ε,k}` and `ρ^{±}_{β,ε,k}` -/

/-- Strict positivity of `decayBound ε k x` for `x > exp^{\circ k}(0)`. -/
theorem decayBound_pos (ε : ℝ) {k : ℕ} {x : ℝ} (hx : Real.iteratedExp k 0 < x) :
    0 < decayBound ε k x := by
  have hx0 : 0 < x := (Real.iteratedExp_le_of_le (Nat.zero_le k) 0).trans_lt hx
  have hprod : 0 < Real.iteratedLogProduct k x := Real.iteratedLogProduct_pos k hx
  have hlog : 0 < Real.iteratedLog k x := Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hx
  rw [decayBound_def]
  exact inv_pos.mpr (mul_pos (mul_pos hx0 hprod) (Real.rpow_pos_of_pos hlog ε))

/-- Upper bound `decayBound ε k x ≤ x⁻¹` whenever `x ≥ exp^{\circ k}(1)` and `0 ≤ ε`. -/
theorem decayBound_le_inv {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} {x : ℝ}
    (hx : Real.iteratedExp k 1 ≤ x) : decayBound ε k x ≤ x⁻¹ := by
  have hx0 : 0 < x := zero_lt_one.trans_le ((Real.one_le_iteratedExp_one k).trans hx)
  have hprod : 1 ≤ Real.iteratedLogProduct k x := Real.one_le_iteratedLogProduct k hx
  have hrpow : 1 ≤ (Real.iteratedLog k x) ^ ε :=
    Real.one_le_rpow (Real.one_le_iteratedLog le_rfl hx) hε
  rw [decayBound_def]
  exact inv_anti₀ hx0 (by
    calc x = x * 1 * 1 := by ring
      _ ≤ x * Real.iteratedLogProduct k x * (Real.iteratedLog k x) ^ ε :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod hx0.le) hrpow zero_le_one
            (mul_nonneg hx0.le (zero_le_one.trans hprod)))

/-- `decayBound ε k` is strictly decreasing on `(exp^{\circ k}(0), ∞)` for `ε > 0`. -/
theorem decayBound_strictAntiOn {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    StrictAntiOn (decayBound ε k) (Set.Ioi (Real.iteratedExp k 0)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  have hx0 : 0 < x := (Real.iteratedExp_le_of_le (Nat.zero_le k) 0).trans_lt hx
  have hpx : 0 < Real.iteratedLogProduct k x := Real.iteratedLogProduct_pos k hx
  have hlx : 0 < Real.iteratedLog k x := Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hx
  have hly : Real.iteratedLog k x < Real.iteratedLog k y :=
    Real.strictMonoOn_iteratedLog k hx hy hxy
  have hpy : Real.iteratedLogProduct k x ≤ Real.iteratedLogProduct k y :=
    Real.monotoneOn_iteratedLogProduct k hx hy hxy.le
  have hrpow : (Real.iteratedLog k x) ^ ε < (Real.iteratedLog k y) ^ ε :=
    Real.rpow_lt_rpow hlx.le hly hε
  have hxp_lt : x * Real.iteratedLogProduct k x < y * Real.iteratedLogProduct k y :=
    (mul_lt_mul_of_pos_right hxy hpx).trans_le
      (mul_le_mul_of_nonneg_left hpy (hx0.trans hxy).le)
  have hden_lt : x * Real.iteratedLogProduct k x * (Real.iteratedLog k x) ^ ε <
      y * Real.iteratedLogProduct k y * (Real.iteratedLog k y) ^ ε :=
    (mul_lt_mul_of_pos_right hxp_lt (Real.rpow_pos_of_pos hlx ε)).trans_le
      (mul_le_mul_of_nonneg_left hrpow.le
        (mul_nonneg (hx0.trans hxy).le (hpx.le.trans hpy)))
  rw [decayBound_def, decayBound_def]
  exact inv_lt_inv₀ (mul_pos (mul_pos (hx0.trans hxy) (hpx.trans_le hpy))
    (Real.rpow_pos_of_pos (hlx.trans hly) ε))
    (mul_pos (mul_pos hx0 hpx) (Real.rpow_pos_of_pos hlx ε)) |>.mpr hden_lt

/-- `decayBound ε k x → 0` as `x → +∞` for `ε > 0`. -/
theorem tendsto_decayBound_atTop {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    Tendsto (decayBound ε k) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop (Real.iteratedExp k 0)] with x hx
    exact (decayBound_pos ε hx).le
  · filter_upwards [eventually_ge_atTop (Real.iteratedExp k 1)] with x hx
    exact decayBound_le_inv hε.le hx

/-- `driftLower β ε k` is strictly increasing on `(exp^{\circ k}(0), ∞)` for `ε > 0`. -/
theorem driftLower_strictMonoOn (β : ℂ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    StrictMonoOn (driftLower β ε k) (Set.Ioi (Real.iteratedExp k 0)) := by
  intro x hx y hy hxy
  rw [driftLower_def, driftLower_def]
  exact sub_lt_sub_left (decayBound_strictAntiOn hε k hx hy hxy) β.re

/-- `driftUpper β ε k` is strictly decreasing on `(exp^{\circ k}(0), ∞)` for `ε > 0`. -/
theorem driftUpper_strictAntiOn (β : ℂ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    StrictAntiOn (driftUpper β ε k) (Set.Ioi (Real.iteratedExp k 0)) := by
  intro x hx y hy hxy
  rw [driftUpper_def, driftUpper_def]
  exact add_lt_add_right (decayBound_strictAntiOn hε k hx hy hxy) β.re

/-- Ordering `driftLower β ε k x ≤ driftUpper β ε k x` for `x > exp^{\circ k}(0)`. -/
theorem driftLower_le_driftUpper (β : ℂ) (ε : ℝ) {k : ℕ} {x : ℝ}
    (hx : Real.iteratedExp k 0 < x) : driftLower β ε k x ≤ driftUpper β ε k x := by
  rw [driftLower_def, driftUpper_def]
  linarith [decayBound_pos ε hx]

/-- `driftLower β ε k x → β.re` as `x → +∞` for `ε > 0`. -/
theorem tendsto_driftLower_atTop (β : ℂ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    Tendsto (driftLower β ε k) atTop (𝓝 β.re) := by
  rw [show driftLower β ε k = fun x ↦ β.re - decayBound ε k x from funext (driftLower_def β ε k)]
  simpa using tendsto_const_nhds.sub (tendsto_decayBound_atTop hε k)

/-- `driftUpper β ε k x → β.re` as `x → +∞` for `ε > 0`. -/
theorem tendsto_driftUpper_atTop (β : ℂ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    Tendsto (driftUpper β ε k) atTop (𝓝 β.re) := by
  rw [show driftUpper β ε k = fun x ↦ β.re + decayBound ε k x from funext (driftUpper_def β ε k)]
  simpa using tendsto_const_nhds.add (tendsto_decayBound_atTop hε k)

private lemma hasDerivAt_neg_iteratedLog_rpow_neg {ε : ℝ} (hε : 0 < ε) (k : ℕ) {u : ℝ}
    (hu : Real.iteratedExp k 0 < u) :
    HasDerivAt (fun x ↦ -ε⁻¹ * (Real.iteratedLog k x) ^ (-ε)) (decayBound ε k u) u := by
  have hlog_pos : 0 < Real.iteratedLog k u := Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hu
  have hlog_d : HasDerivAt (Real.iteratedLog k)
      (∏ i ∈ Finset.range k, (Real.iteratedLog i u)⁻¹) u := by
    cases k with
    | zero =>
      rw [show Real.iteratedLog 0 = id from funext Real.iteratedLog_zero, Finset.range_zero,
        Finset.prod_empty]
      exact hasDerivAt_id u
    | succ m =>
      have hu_m : Real.iteratedExp m 0 < u :=
        (Real.iteratedExp_lt_iteratedExp_succ m 0).trans hu
      exact Real.hasDerivAt_iteratedLog m hu_m
  have hrpow_d : HasDerivAt (fun x ↦ (Real.iteratedLog k x) ^ (-ε))
      ((∏ i ∈ Finset.range k, (Real.iteratedLog i u)⁻¹) * (-ε) *
        (Real.iteratedLog k u) ^ (-ε - 1)) u :=
    hlog_d.rpow_const (Or.inl hlog_pos.ne')
  have hprod_eq : (∏ i ∈ Finset.range k, (Real.iteratedLog i u)⁻¹) * (Real.iteratedLog k u)⁻¹ =
      (u * Real.iteratedLogProduct k u)⁻¹ := by
    rw [← Finset.prod_range_succ, Real.prod_range_inv_iteratedLog_eq]
  have hrpow_eq : (Real.iteratedLog k u) ^ (-ε - 1) =
      (Real.iteratedLog k u)⁻¹ * ((Real.iteratedLog k u) ^ ε)⁻¹ := by
    rw [show (-ε - 1 : ℝ) = -(1 + ε) by ring, Real.rpow_neg hlog_pos.le,
      Real.rpow_add hlog_pos, Real.rpow_one, mul_inv]
  have hderiv_eq : decayBound ε k u =
      -ε⁻¹ * ((∏ i ∈ Finset.range k, (Real.iteratedLog i u)⁻¹) * (-ε) *
        (Real.iteratedLog k u) ^ (-ε - 1)) := by
    rw [hrpow_eq, decayBound_def]
    calc (u * Real.iteratedLogProduct k u * (Real.iteratedLog k u) ^ ε)⁻¹
        = 1 * (u * Real.iteratedLogProduct k u)⁻¹ * ((Real.iteratedLog k u) ^ ε)⁻¹ := by
            rw [one_mul, ← mul_inv]
      _ = (-ε⁻¹ * -ε) * ((∏ i ∈ Finset.range k, (Real.iteratedLog i u)⁻¹) *
            (Real.iteratedLog k u)⁻¹) * ((Real.iteratedLog k u) ^ ε)⁻¹ := by
            rw [neg_mul_neg, inv_mul_cancel₀ hε.ne', hprod_eq]
      _ = -ε⁻¹ * ((∏ i ∈ Finset.range k, (Real.iteratedLog i u)⁻¹) * (-ε) *
            ((Real.iteratedLog k u)⁻¹ * ((Real.iteratedLog k u) ^ ε)⁻¹)) := by ring
  exact (hrpow_d.const_mul (-ε⁻¹)).congr_deriv hderiv_eq.symm

/-- Convergence of the series $\sum_{n \in \mathbb{N}} M_{\varepsilon, k}(x + n y)$ for every
`ε > 0`, `k : ℕ`, `x > 0`, and `y > 0` (on `x > exp^{\circ k}(0)`, every term is strictly
positive, and for arbitrary `x > 0` all sufficiently large tail terms are positive). -/
theorem summable_decayBound_add_mul {ε : ℝ} (hε : 0 < ε) (k : ℕ) {x y : ℝ}
    (_hx : 0 < x) (hy : 0 < y) :
    Summable fun n : ℕ ↦ decayBound ε k (x + (n : ℝ) * y) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((Real.iteratedExp k 0 - x) / y)
  have hN_gt : Real.iteratedExp k 0 < x + (N : ℝ) * y := by
    have h1 := (div_lt_iff₀ hy).mp hN
    linarith only [h1]
  rw [← summable_nat_add_iff (N + 1)]
  let G : ℝ → ℝ := fun t ↦ -(y * ε)⁻¹ * (Real.iteratedLog k (x + ((N : ℝ) + t) * y)) ^ (-ε)
  have hG_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt G (decayBound ε k (x + ((N : ℝ) + t) * y)) t := fun t ht ↦ by
    have hu : Real.iteratedExp k 0 < x + ((N : ℝ) + t) * y := by
      have : (N : ℝ) * y ≤ ((N : ℝ) + t) * y := by nlinarith only [hy, ht]
      linarith only [hN_gt, this]
    have haff : HasDerivAt (fun s : ℝ ↦ x + ((N : ℝ) + s) * y) y t := by
      have := ((hasDerivAt_id t).const_add (N : ℝ)).mul_const y |>.const_add x
      simpa using this
    have hcomp := (hasDerivAt_neg_iteratedLog_rpow_neg hε k hu).comp t haff
    convert hcomp.const_mul y⁻¹ using 1
    · ext s; dsimp [G]; ring_nf
    · field_simp [hy.ne']
  have hG_nonpos : ∀ t : ℝ, 0 ≤ t → G t ≤ 0 := fun t ht ↦ by
    have hu : Real.iteratedExp k 0 < x + ((N : ℝ) + t) * y := by nlinarith only [hN_gt, hy, ht]
    have hpos : 0 < Real.iteratedLog k (x + ((N : ℝ) + t) * y) :=
      Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hu
    have hrpow : 0 ≤ (Real.iteratedLog k (x + ((N : ℝ) + t) * y)) ^ (-ε) :=
      Real.rpow_nonneg hpos.le _
    have hinv : 0 ≤ (y * ε)⁻¹ := inv_nonneg.mpr (mul_pos hy hε).le
    dsimp [G]; nlinarith only [hinv, hrpow]
  refine summable_of_sum_range_le (c := -G 0) (fun n ↦ ?_) (fun M ↦ ?_)
  · have hu : Real.iteratedExp k 0 < x + (((n + (N + 1) : ℕ) : ℝ)) * y := by
      push_cast; nlinarith only [hN_gt, hy]
    exact (decayBound_pos ε hu).le
  · have hterm : ∀ i : ℕ, decayBound ε k (x + (((i + (N + 1) : ℕ) : ℝ)) * y) ≤
        G ((i : ℝ) + 1) - G (i : ℝ) := fun i ↦ by
      have hcont : ContinuousOn G (Set.Icc (i : ℝ) ((i : ℝ) + 1)) := fun s hs ↦
        (hG_deriv s ((Nat.cast_nonneg i).trans hs.1)).continuousAt.continuousWithinAt
      have hmvt := exists_hasDerivAt_eq_slope G (fun s ↦ decayBound ε k (x + ((N : ℝ) + s) * y))
        (by linarith : (i : ℝ) < (i : ℝ) + 1) hcont
        (fun s hs ↦ hG_deriv s ((Nat.cast_nonneg i).trans hs.1.le))
      rcases hmvt with ⟨c, hc, hslope⟩
      rw [show (i : ℝ) + 1 - (i : ℝ) = 1 by ring, div_one] at hslope
      rw [← hslope]
      have hc0 : Real.iteratedExp k 0 < x + ((N : ℝ) + c) * y := by
        have hc_nn : 0 ≤ c := (Nat.cast_nonneg i).trans hc.1.le
        nlinarith only [hN_gt, hy, hc_nn]
      have h10 : Real.iteratedExp k 0 < x + (((i + (N + 1) : ℕ) : ℝ)) * y := by
        push_cast; nlinarith only [hN_gt, hy]
      have hle : x + ((N : ℝ) + c) * y ≤ x + (((i + (N + 1) : ℕ) : ℝ)) * y := by
        push_cast; nlinarith only [hc.2, hy]
      exact (decayBound_strictAntiOn hε k).antitoneOn hc0 h10 hle
    calc ∑ i ∈ Finset.range M, decayBound ε k (x + (((i + (N + 1) : ℕ) : ℝ)) * y)
        ≤ ∑ i ∈ Finset.range M, (G ((i : ℝ) + 1) - G (i : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = G (M : ℝ) - G 0 := by
          simpa [Nat.cast_add, Nat.cast_one] using
            Finset.sum_range_sub (fun n : ℕ ↦ G (n : ℝ)) M
      _ ≤ -G 0 := by linarith only [hG_nonpos (M : ℝ) (Nat.cast_nonneg M)]

/-! ### 2. Opposite/Conjugate Symmetry, Remark 3.2, and Domain Tails -/

/-- When $\Im(\beta) \ge 0$, the opposite `-h` of an upper map of type $(\beta, \varepsilon, k)$
is a lower map of type $(\beta, \varepsilon, k)$. -/
theorem isLowerMap_neg_of_isUpperMap_im_nonneg {β : ℂ} {ε : ℝ} {k : ℕ} {t : ℝ} {h : ℝ → ℝ}
    (hβ : 0 ≤ β.im) (hu : IsUpperMap β ε k t h) : IsLowerMap β ε k t (-h) := by
  rw [isUpperMap_iff] at hu; rw [isLowerMap_iff]
  refine ⟨hu.1, ?_⟩
  simp only [not_lt.mpr hβ, ↓reduceIte] at hu
  rcases eq_or_lt_of_le hβ with h0 | hpos
  · simp only [show ¬ 0 < β.im by linarith only [h0], ↓reduceIte]
    refine ⟨hu.2.1.neg, fun x hx ↦ ?_⟩
    dsimp only [Pi.neg_apply]; linarith only [hu.2.2 x hx, h0]
  · simp only [hpos, ↓reduceIte]; exact .inl hu.2.1.neg

/-- Universally, the opposite `-h` of an upper map of type $(\beta, \varepsilon, k)$ is a lower map
of conjugate type $(\overline{\beta}, \varepsilon, k)$. -/
theorem isLowerMap_conj_neg_of_isUpperMap {β : ℂ} {ε : ℝ} {k : ℕ} {t : ℝ} {h : ℝ → ℝ}
    (hu : IsUpperMap β ε k t h) : IsLowerMap (starRingEnd ℂ β) ε k t (-h) := by
  rw [isUpperMap_iff] at hu; rw [isLowerMap_iff]
  have hval : IsValidThreshold (starRingEnd ℂ β) ε k t := by
    rw [isValidThreshold_iff] at hu ⊢
    rcases hu.1 with ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun x hx ↦ ?_, fun him x hx ↦ ?_, fun him x hx ↦ ?_⟩
    · simpa [driftLower_def] using h2 x hx
    · rw [Complex.conj_im] at him ⊢; simpa using h4 (by linarith only [him]) x hx
    · rw [Complex.conj_im] at him ⊢; simpa using h3 (by linarith only [him]) x hx
  refine ⟨hval, ?_⟩
  have hdl : ∀ x : ℝ, driftLower (starRingEnd ℂ β) ε k x = driftLower β ε k x := fun x ↦ by
    simp [driftLower_def]
  have hdu : ∀ x : ℝ, driftUpper (starRingEnd ℂ β) ε k x = driftUpper β ε k x := fun x ↦ by
    simp [driftUpper_def]
  by_cases hneg : β.im < 0
  · have hcpos : 0 < (starRingEnd ℂ β).im := by simpa using hneg
    simp only [hneg, ↓reduceIte] at hu
    simp only [hcpos, ↓reduceIte]
    rcases hu.2 with hmono | ⟨hanti, hineq⟩
    · exact .inl hmono.neg
    · refine .inr ⟨hanti.neg, fun x hx ↦ ?_⟩
      dsimp only [Pi.neg_apply]; rw [hdu, Complex.conj_im]
      linarith only [hineq x hx]
  · have hc_nonpos : ¬ 0 < (starRingEnd ℂ β).im := by simpa using not_lt.mp hneg
    simp only [hneg, ↓reduceIte] at hu
    simp only [hc_nonpos, ↓reduceIte]
    refine ⟨hu.2.1.neg, fun x hx ↦ ?_⟩
    dsimp only [Pi.neg_apply]; rw [hdl, Complex.conj_im]
    linarith only [hu.2.2 x hx]

/-- Counterexample showing `main.tex:531` fails when $\Im(\beta) < 0$: for $\beta = 1 - 10 i$,
`h(x) = x` is an upper map on $[2, \infty)$, whereas `-h` is not a lower map of type
$(\beta, 1, 0)$. -/
theorem not_isLowerMap_neg_of_isUpperMap_im_neg :
    let β : ℂ := 1 - 10 * Complex.I
    let h : ℝ → ℝ := id
    IsUpperMap β 1 0 2 h ∧ ¬ IsLowerMap β 1 0 2 (-h) := by
  intro β h
  have hvalid : IsValidThreshold β 1 0 2 := by
    rw [isValidThreshold_iff]
    refine ⟨by norm_num, fun x hx ↦ ?_, fun him ↦ by simp [β] at him; norm_num at him,
      fun _ x hx ↦ ?_⟩
    · rw [driftLower_def, decayBound_zero, show β.re = 1 by simp [β]]
      have hsq : 1 < x * x ^ (1 : ℝ) := by rw [Real.rpow_one]; nlinarith only [hx]
      linarith only [inv_lt_one_of_one_lt₀ hsq]
    · rw [decayBound_zero, show β.im = -10 by simp [β]]
      have hsq : 1 ≤ x * x ^ (1 : ℝ) := by rw [Real.rpow_one]; nlinarith only [hx]
      linarith only [inv_le_one_of_one_le₀ hsq]
  refine ⟨?_, fun hl ↦ ?_⟩
  · rw [isUpperMap_iff]; simp only [show β.im < 0 by simp [β], ↓reduceIte]
    exact ⟨hvalid, .inl monotoneOn_id⟩
  · rw [isLowerMap_iff] at hl; simp only [show ¬ 0 < β.im by simp [β], ↓reduceIte] at hl
    have h2 := hl.2.2 2 le_rfl
    have hdr : driftLower β 1 0 2 ≤ 1 := by
      rw [driftLower_def, show β.re = 1 by simp [β]]
      have hdp : 0 < decayBound 1 0 2 := decayBound_pos 1 (by norm_num)
      linarith only [hdp]
    have hneg2 : 0 < decayBound 1 0 2 := decayBound_pos 1 (by norm_num)
    simp only [h, Pi.neg_apply, id_eq, show β.im = -10 by simp [β]] at h2
    linarith only [h2, hdr, hneg2]

/-- Remark 3.2 (`rem:union`): an arbitrary nonempty union of domains of type $(\beta, \varepsilon,
k)$ is again a domain of type $(\beta, \varepsilon, k)$. -/
theorem isTypeDomain_sUnion {β : ℂ} {ε : ℝ} {k : ℕ} {𝒟 : Set (Set ℂ)} (h𝒟 : 𝒟.Nonempty)
    (hmem : ∀ D ∈ 𝒟, IsTypeDomain β ε k D) : IsTypeDomain β ε k (⋃₀ 𝒟) := by
  classical
  have hmem' : ∀ D : 𝒟, ∃ ℱ : Set (Set ℂ), ℱ.Nonempty ∧
      (∀ S ∈ ℱ, ∃ t hl hu, IsLowerUpperPair β ε k t hl hu ∧ S = stripDomain t hl hu) ∧
      D.1 = ⋃₀ ℱ := fun D ↦ isTypeDomain_iff.mp (hmem D.1 D.2)
  choose ℱ hℱ_ne hℱ_mem hℱ_eq using hmem'
  rw [isTypeDomain_iff]
  refine ⟨⋃ D : 𝒟, ℱ D, ?_, ?_, ?_⟩
  · rcases h𝒟 with ⟨D₀, hD₀⟩
    rcases hℱ_ne ⟨D₀, hD₀⟩ with ⟨S, hS⟩
    exact ⟨S, Set.mem_iUnion.mpr ⟨⟨D₀, hD₀⟩, hS⟩⟩
  · intro S hS
    rcases Set.mem_iUnion.mp hS with ⟨D, hSD⟩
    exact hℱ_mem D S hSD
  · ext ζ; simp only [Set.mem_sUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨D, hD𝒟, hζD⟩
      have hD_eq : D = ⋃₀ ℱ ⟨D, hD𝒟⟩ := hℱ_eq ⟨D, hD𝒟⟩
      rw [hD_eq, Set.mem_sUnion] at hζD
      rcases hζD with ⟨S, hSF, hζS⟩
      exact ⟨S, ⟨⟨D, hD𝒟⟩, hSF⟩, hζS⟩
    · rintro ⟨S, ⟨D, hSD⟩, hζS⟩
      refine ⟨D.1, D.2, ?_⟩
      have hD_eq : D.1 = ⋃₀ ℱ D := hℱ_eq D
      rw [hD_eq, Set.mem_sUnion]
      exact ⟨S, hSD, hζS⟩

/-- Every `stripDomain t hl hu` lies inside `ℂ^+`. -/
theorem stripDomain_subset_rightHalfPlane {t : ℝ} {hl hu : ℝ → ℝ} :
    stripDomain t hl hu ⊆ rightHalfPlane := fun _ hζ ↦
  mem_rightHalfPlane_iff.mpr (mem_stripDomain_iff.mp hζ).1

/-- Any domain of type $(\beta, \varepsilon, k)$ lies inside `ℂ^+`. -/
theorem isTypeDomain_subset_rightHalfPlane {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ}
    (hD : IsTypeDomain β ε k D) : D ⊆ rightHalfPlane := by
  rw [isTypeDomain_iff] at hD
  rcases hD with ⟨ℱ, _, hℱ, rfl⟩
  intro ζ hζ
  rcases Set.mem_sUnion.mp hζ with ⟨S, hS, hζS⟩
  rcases hℱ S hS with ⟨t, hl, hu, _, rfl⟩
  exact stripDomain_subset_rightHalfPlane hζS

/-- The maximal subdomain $\overline{D}$ is contained in $D$. -/
theorem maximalTypeDomain_subset (β : ℂ) (ε : ℝ) (k : ℕ) (D : Set ℂ) :
    maximalTypeDomain β ε k D ⊆ D := fun _ hζ ↦ by
  rcases mem_maximalTypeDomain_iff.mp hζ with ⟨_, hED, _, hζE⟩
  exact hED hζE

/-- If `D` is $(\beta, \varepsilon, k)$-admissible, then $\overline{D}$ is nonempty and is a domain
of type $(\beta, \varepsilon, k)$. -/
theorem isTypeDomain_maximalTypeDomain {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ}
    (hD : IsAdmissibleDomain β ε k D) :
    IsTypeDomain β ε k (maximalTypeDomain β ε k D) := by
  rw [isAdmissibleDomain_iff] at hD
  rcases hD with ⟨E₀, hE₀D, hE₀⟩
  have heq : maximalTypeDomain β ε k D = ⋃₀ {E : Set ℂ | E ⊆ D ∧ IsTypeDomain β ε k E} := by
    ext ζ; simp [mem_maximalTypeDomain_iff, and_assoc]
  rw [heq]
  exact isTypeDomain_sUnion (𝒟 := {E : Set ℂ | E ⊆ D ∧ IsTypeDomain β ε k E})
    ⟨E₀, hE₀D, hE₀⟩ fun _ hE ↦ hE.2

/-- If `(hl, hu)` is a lower-upper pair on `[t, ∞)` and `t ≤ R`, then it restricts to a
lower-upper pair on `[R, ∞)`. -/
theorem isLowerUpperPair_of_le {β : ℂ} {ε : ℝ} {k : ℕ} {t R : ℝ} {hl hu : ℝ → ℝ}
    (htR : t ≤ R) (hp : IsLowerUpperPair β ε k t hl hu) :
    IsLowerUpperPair β ε k R hl hu := by
  have hsub : Set.Ici R ⊆ Set.Ici t := fun _ hx ↦ htR.trans hx
  rw [isLowerUpperPair_iff] at hp ⊢
  rcases hp with ⟨hlm, hum, hgap⟩
  rw [isLowerMap_iff] at hlm; rw [isUpperMap_iff] at hum
  have hvt := (isValidThreshold_iff.mp hlm.1)
  have hvR : IsValidThreshold β ε k R := isValidThreshold_iff.mpr
    ⟨hvt.1.trans_le htR, fun x hx ↦ hvt.2.1 x (htR.trans hx),
      fun him x hx ↦ hvt.2.2.1 him x (htR.trans hx),
      fun him x hx ↦ hvt.2.2.2 him x (htR.trans hx)⟩
  refine ⟨isLowerMap_iff.mpr ⟨hvR, ?_⟩, isUpperMap_iff.mpr ⟨hvR, ?_⟩,
    fun x hx ↦ hgap x (htR.trans hx)⟩
  · split_ifs with hpos
    · simp only [hpos, ↓reduceIte] at hlm
      exact hlm.2.elim (fun ha ↦ .inl (ha.mono hsub))
        (fun ⟨hm, hi⟩ ↦ .inr ⟨hm.mono hsub, fun x hx ↦ hi x (htR.trans hx)⟩)
    · simp only [hpos, ↓reduceIte] at hlm
      exact ⟨hlm.2.1.mono hsub, fun x hx ↦ hlm.2.2 x (htR.trans hx)⟩
  · split_ifs with hneg
    · simp only [hneg, ↓reduceIte] at hum
      exact hum.2.elim (fun hm ↦ .inl (hm.mono hsub))
        (fun ⟨ha, hi⟩ ↦ .inr ⟨ha.mono hsub, fun x hx ↦ hi x (htR.trans hx)⟩)
    · simp only [hneg, ↓reduceIte] at hum
      exact ⟨hum.2.1.mono hsub, fun x hx ↦ hum.2.2 x (htR.trans hx)⟩

/-- Notation (Section 3.3): if `D` is a domain of type $(\beta, \varepsilon, k)$ and `R > 0`,
then $D_R$ is also a domain of type $(\beta, \varepsilon, k)$. -/
theorem isTypeDomain_domainTail {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} {R : ℝ}
    (_hR : 0 < R) (hD : IsTypeDomain β ε k D) :
    IsTypeDomain β ε k (domainTail D R) := by
  rw [isTypeDomain_iff] at hD ⊢
  rcases hD with ⟨ℱ, ⟨S₀, hS₀⟩, hℱ, rfl⟩
  let g : Set ℂ → Set ℂ := fun S ↦ domainTail S R
  refine ⟨g '' ℱ, ⟨g S₀, S₀, hS₀, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    rcases hℱ S hS with ⟨t, hl, hu, hp, rfl⟩
    refine ⟨max t R, hl, hu, isLowerUpperPair_of_le (le_max_left t R) hp, ?_⟩
    ext ζ
    simp only [g, mem_domainTail_iff, mem_stripDomain_iff, max_le_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hRle⟩; exact ⟨h1, ⟨h2, hRle⟩, h3, h4⟩
    · rintro ⟨h1, ⟨h2, hRle⟩, h3, h4⟩; exact ⟨⟨h1, h2, h3, h4⟩, hRle⟩
  · ext ζ; simp only [g, mem_domainTail_iff, Set.mem_sUnion, Set.mem_image]
    constructor
    · rintro ⟨⟨S, hSF, hζS⟩, hRle⟩; exact ⟨domainTail S R, ⟨S, hSF, rfl⟩,
        mem_domainTail_iff.mpr ⟨hζS, hRle⟩⟩
    · rintro ⟨_, ⟨S, hSF, rfl⟩, hζ⟩
      rcases mem_domainTail_iff.mp hζ with ⟨hζS, hRle⟩
      exact ⟨⟨S, hSF, hζS⟩, hRle⟩

/-- If `D` is $(\beta, \varepsilon, k)$-admissible and `R > 0`, then $D_R$ is $(\beta, \varepsilon,
k)$-admissible. -/
theorem isAdmissibleDomain_domainTail {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} {R : ℝ}
    (hR : 0 < R) (hD : IsAdmissibleDomain β ε k D) :
    IsAdmissibleDomain β ε k (domainTail D R) := by
  rw [isAdmissibleDomain_iff] at hD ⊢
  rcases hD with ⟨E, hED, hE⟩
  exact ⟨domainTail E R, fun ζ hζ ↦
    mem_domainTail_iff.mpr ⟨hED (mem_domainTail_iff.mp hζ).1, (mem_domainTail_iff.mp hζ).2⟩,
    isTypeDomain_domainTail hR hE⟩

/-- For any valid threshold `t`, the tail `domainTail rightHalfPlane t` is a domain of type
$(\beta, \varepsilon, k)$ (so $\mathbb{C}^+$ is admissible and its maximal subdomain contains every
valid half-plane tail). -/
theorem isTypeDomain_rightHalfPlane_tail {β : ℂ} {ε : ℝ} {k : ℕ} {t : ℝ}
    (hε : 0 < ε) (hvalid : IsValidThreshold β ε k t) :
    IsTypeDomain β ε k (domainTail rightHalfPlane t) := by
  have hv := isValidThreshold_iff.mp hvalid
  have ht_pos : 0 < t := (Real.iteratedExp_le_of_le (Nat.zero_le k) 0).trans_lt hv.1
  have hrho_pos : 0 < driftLower β ε k t := hv.2.1 t le_rfl
  let M₀ : ℝ := decayBound ε k t
  have hM₀_pos : 0 < M₀ := decayBound_pos ε hv.1
  let C : ℝ := (|β.im| + M₀ + 1) / driftLower β ε k t
  have hC_pos : 0 < C := div_pos (by positivity) hrho_pos
  have hM_le : ∀ x ≥ t, decayBound ε k x ≤ M₀ := fun x hx ↦
    (decayBound_strictAntiOn hε k).antitoneOn hv.1 (hv.1.trans_le hx) hx
  have hrho_ge : ∀ x ≥ t, driftLower β ε k t ≤ driftLower β ε k x := fun x hx ↦
    (driftLower_strictMonoOn β hε k).monotoneOn hv.1 (hv.1.trans_le hx) hx
  let hl : ℕ → ℝ → ℝ := fun n x ↦ -(n : ℝ) - C * x
  let hu : ℕ → ℝ → ℝ := fun n x ↦ (n : ℝ) + C * x
  have hpair : ∀ n : ℕ, 1 ≤ n → IsLowerUpperPair β ε k t (hl n) (hu n) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hhl_anti : AntitoneOn (hl n) (Set.Ici t) := fun x _ y _ hxy ↦ by
      dsimp [hl]; nlinarith only [hC_pos, hxy]
    have hhu_mono : MonotoneOn (hu n) (Set.Ici t) := fun x _ y _ hxy ↦ by
      dsimp [hu]; nlinarith only [hC_pos, hxy]
    have hhl_step : ∀ x ≥ t, hl n (x + driftLower β ε k x) - hl n x ≤
        β.im - decayBound ε k x := fun x hx ↦ by
      have h1 : C * driftLower β ε k t ≤ C * driftLower β ε k x :=
        mul_le_mul_of_nonneg_left (hrho_ge x hx) hC_pos.le
      have hCeq : C * driftLower β ε k t = |β.im| + M₀ + 1 :=
        div_mul_cancel₀ _ hrho_pos.ne'
      dsimp [hl]
      linarith only [h1, hCeq, hM_le x hx, neg_abs_le β.im]
    have hhu_step : ∀ x ≥ t, β.im + decayBound ε k x ≤
        hu n (x + driftLower β ε k x) - hu n x := fun x hx ↦ by
      have h1 : C * driftLower β ε k t ≤ C * driftLower β ε k x :=
        mul_le_mul_of_nonneg_left (hrho_ge x hx) hC_pos.le
      have hCeq : C * driftLower β ε k t = |β.im| + M₀ + 1 :=
        div_mul_cancel₀ _ hrho_pos.ne'
      dsimp [hu]
      linarith only [h1, hCeq, hM_le x hx, le_abs_self β.im]
    rw [isLowerUpperPair_iff]
    refine ⟨isLowerMap_iff.mpr ⟨hvalid, ?_⟩, isUpperMap_iff.mpr ⟨hvalid, ?_⟩, fun x hx ↦ ?_⟩
    · split_ifs with hpos
      · exact .inl hhl_anti
      · exact ⟨hhl_anti, hhl_step⟩
    · split_ifs with hneg
      · exact .inl hhu_mono
      · exact ⟨hhu_mono, hhu_step⟩
    · dsimp [hl, hu]; nlinarith only [hn_pos, hC_pos, ht_pos, hx]
  rw [isTypeDomain_iff]
  refine ⟨Set.range fun n : ℕ ↦ stripDomain t (hl (n + 1)) (hu (n + 1)),
    ⟨stripDomain t (hl 1) (hu 1), 0, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨t, hl (n + 1), hu (n + 1), hpair (n + 1) (by omega), rfl⟩
  · ext ζ
    simp only [mem_domainTail_iff, mem_rightHalfPlane_iff, Set.mem_sUnion, Set.mem_range,
      exists_exists_eq_and, mem_stripDomain_iff]
    constructor
    · rintro ⟨_, htζ⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (|ζ.im| - C * ζ.re)
      have hn1 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      refine ⟨n, ht_pos.trans_le htζ, htζ, ?_, ?_⟩
      · dsimp [hl]; linarith only [hn, hn1, neg_abs_le ζ.im]
      · dsimp [hu]; linarith only [hn, hn1, le_abs_self ζ.im]
    · rintro ⟨n, hpos, htζ, _⟩
      exact ⟨hpos, htζ⟩

/-! ### 3. Proposition 3.4: Invariance of Maximal Subdomains -/

/-- Estimate `|L_m(ζ)| ≥ log^{\circ m}(Re ζ)` (and nonvanishing) for `Re ζ > exp^{\circ k}(0)`
and `m ≤ k` (`main.tex:747`). -/
theorem norm_complexIteratedLog_ge {k m : ℕ} (hmk : m ≤ k) {ζ : ℂ}
    (hζ : Real.iteratedExp k 0 < ζ.re) :
    Real.iteratedLog m ζ.re ≤ ‖complexIteratedLog m ζ‖ ∧
      0 < Real.iteratedLog m ζ.re ∧ complexIteratedLog m ζ ≠ 0 := by
  induction m with
  | zero =>
    have hre : 0 < ζ.re := (Real.iteratedExp_le_of_le (Nat.zero_le k) 0).trans_lt hζ
    refine ⟨by simpa using Complex.re_le_norm ζ, hre,
      fun (h0 : complexIteratedLog 0 ζ = 0) ↦ by
        rw [complexIteratedLog_zero] at h0; rw [h0, zero_re] at hre; exact lt_irrefl 0 hre⟩
  | succ m ih =>
    rcases ih (Nat.le_of_succ_le hmk) with ⟨hnorm, hpos, hne⟩
    have hm_gt1 : 1 ≤ Real.iteratedLog m ζ.re := by
      have h1 := Real.iteratedExp_sub_lt_iteratedLog (Nat.le_of_succ_le hmk) hζ
      refine (Real.one_le_iteratedExp_one (k - m - 1)).trans ?_
      have hk_sub : k - m = (k - m - 1) + 1 := by omega
      rw [hk_sub, Real.iteratedExp_succ_zero] at h1
      exact h1.le
    have hlog_pos : 0 < Real.iteratedLog (m + 1) ζ.re :=
      Real.iteratedLog_pos_of_iteratedExp_lt hmk hζ
    have hge : Real.iteratedLog (m + 1) ζ.re ≤ ‖complexIteratedLog (m + 1) ζ‖ := by
      rw [complexIteratedLog_succ]
      calc Real.iteratedLog (m + 1) ζ.re = Real.log (Real.iteratedLog m ζ.re) := rfl
        _ ≤ Real.log ‖complexIteratedLog m ζ‖ := Real.log_le_log hpos hnorm
        _ = (Complex.log (complexIteratedLog m ζ)).re := (Complex.log_re _).symm
        _ ≤ ‖Complex.log (complexIteratedLog m ζ)‖ := Complex.re_le_norm _
    refine ⟨hge, hlog_pos, fun h0 ↦ ?_⟩
    rw [h0, norm_zero] at hge
    exact not_lt_of_ge hge hlog_pos

/-- Upper bound `‖complexLogScale ε k ζ‖ ≤ decayBound ε k (Re ζ)` for `Re ζ > exp^{\circ k}(0)`
and `0 < 1 + ε`. -/
theorem norm_complexLogScale_le {ε : ℝ} (hε : -1 < ε) (k : ℕ) {ζ : ℂ}
    (hζ : Real.iteratedExp k 0 < ζ.re) :
    ‖complexLogScale ε k ζ‖ ≤ decayBound ε k ζ.re := by
  rw [complexLogScale_def, norm_mul, norm_prod, decayBound_def]
  have hprod : ∏ j ∈ Finset.range k, ‖(complexIteratedLog j ζ)⁻¹‖ ≤
      ∏ j ∈ Finset.range k, (Real.iteratedLog j ζ.re)⁻¹ := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_range.mp hj).le
    rcases norm_complexIteratedLog_ge hjk hζ with ⟨hge, hpos, _⟩
    rw [norm_inv]
    exact inv_anti₀ hpos hge
  rcases norm_complexIteratedLog_ge (le_refl k) hζ with ⟨hgek, hposk, _⟩
  have hrpow : ‖(complexIteratedLog k ζ) ^ (-(1 + ε : ℝ) : ℂ)‖ ≤
      (Real.iteratedLog k ζ.re) ^ (-(1 + ε)) := by
    rw [show (-(1 + ε : ℝ) : ℂ) = ((-(1 + ε) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_real]
    exact Real.rpow_le_rpow_of_nonpos hposk hgek (by linarith only [hε])
  have hprod_eq : (∏ j ∈ Finset.range k, (Real.iteratedLog j ζ.re)⁻¹) *
      (Real.iteratedLog k ζ.re) ^ (-(1 + ε)) =
      (ζ.re * Real.iteratedLogProduct k ζ.re * (Real.iteratedLog k ζ.re) ^ ε)⁻¹ := by
    have hr : (Real.iteratedLog k ζ.re) ^ (-(1 + ε)) =
        (Real.iteratedLog k ζ.re)⁻¹ * ((Real.iteratedLog k ζ.re) ^ ε)⁻¹ := by
      rw [Real.rpow_neg hposk.le, Real.rpow_add hposk, Real.rpow_one, mul_inv]
    rw [hr, ← mul_assoc, ← Finset.prod_range_succ, Real.prod_range_inv_iteratedLog_eq, ← mul_inv]
  exact (mul_le_mul hprod hrpow (norm_nonneg _)
    (Finset.prod_nonneg fun j hj ↦
      inv_nonneg.mpr (norm_complexIteratedLog_ge (Finset.mem_range.mp hj).le hζ).2.1.le)).trans_eq
    hprod_eq

/-- For any lower-upper pair `(hl, hu)` of type `(β, ε, k)` on `[t, ∞)` and any point
`ζ ∈ stripDomain t hl hu`, the entire shift box `shiftBox β ε k ζ` lies in `stripDomain t hl hu`. -/
theorem shiftBox_subset_stripDomain {β : ℂ} {ε : ℝ} (_hε : 0 < ε) {k : ℕ} {t : ℝ}
    {hl hu : ℝ → ℝ} (hp : IsLowerUpperPair β ε k t hl hu) {ζ : ℂ}
    (hζ : ζ ∈ stripDomain t hl hu) :
    shiftBox β ε k ζ ⊆ stripDomain t hl hu := by
  rw [mem_stripDomain_iff] at hζ
  rcases hζ with ⟨hζ_pos, htζ, hlow, hup⟩
  rw [isLowerUpperPair_iff] at hp
  rcases hp with ⟨hlm, hum, _⟩
  rw [isLowerMap_iff] at hlm; rw [isUpperMap_iff] at hum
  have hv := isValidThreshold_iff.mp hlm.1
  have hvalid_ζ := hv.1.trans_le htζ
  have hρ_pos : 0 < driftLower β ε k ζ.re := hv.2.1 ζ.re htζ
  intro w hw
  rw [mem_shiftBox_iff] at hw
  rcases hw with ⟨hw_re_lo, hw_re_hi, hw_im_lo, hw_im_hi⟩
  have hw_re_ge : ζ.re ≤ w.re := by linarith only [hρ_pos, hw_re_lo]
  have ht_w : t ≤ w.re := htζ.trans hw_re_ge
  have hw_pos : 0 < w.re := hζ_pos.trans_le hw_re_ge
  have hlow_lt : hl w.re < w.im := by
    by_cases hpos : 0 < β.im
    · simp only [hpos, ↓reduceIte] at hlm
      have hβM : 0 < β.im - decayBound ε k ζ.re := hv.2.2.1 hpos ζ.re htζ
      rcases hlm.2 with hanti | ⟨hmono, hstep⟩
      · have hle : hl w.re ≤ hl ζ.re := hanti htζ ht_w hw_re_ge
        linarith only [hle, hlow, hβM, hw_im_lo]
      · have hle : hl w.re ≤ hl (ζ.re + driftUpper β ε k ζ.re) :=
          hmono ht_w (Set.mem_Ici.mpr (by
            linarith only [htζ, hρ_pos, driftLower_le_driftUpper β ε hvalid_ζ])) hw_re_hi
        linarith only [hle, hstep ζ.re htζ, hlow, hw_im_lo]
    · simp only [hpos, ↓reduceIte] at hlm
      have hanti := hlm.2.1
      have hstep := hlm.2.2 ζ.re htζ
      have hle : hl w.re ≤ hl (ζ.re + driftLower β ε k ζ.re) :=
        hanti (Set.mem_Ici.mpr (by linarith only [htζ, hρ_pos])) ht_w hw_re_lo
      linarith only [hle, hstep, hlow, hw_im_lo]
  have hup_lt : w.im < hu w.re := by
    by_cases hneg : β.im < 0
    · simp only [hneg, ↓reduceIte] at hum
      have hβM : 0 < -β.im - decayBound ε k ζ.re := hv.2.2.2 hneg ζ.re htζ
      rcases hum.2 with hmono | ⟨hanti, hstep⟩
      · have hle : hu ζ.re ≤ hu w.re := hmono htζ ht_w hw_re_ge
        linarith only [hle, hup, hβM, hw_im_hi]
      · have hle : hu (ζ.re + driftUpper β ε k ζ.re) ≤ hu w.re :=
          hanti ht_w (Set.mem_Ici.mpr (by
            linarith only [htζ, hρ_pos, driftLower_le_driftUpper β ε hvalid_ζ])) hw_re_hi
        linarith only [hle, hstep ζ.re htζ, hup, hw_im_hi]
    · simp only [hneg, ↓reduceIte] at hum
      have hmono := hum.2.1
      have hstep := hum.2.2 ζ.re htζ
      have hle : hu (ζ.re + driftLower β ε k ζ.re) ≤ hu w.re :=
        hmono (Set.mem_Ici.mpr (by linarith only [htζ, hρ_pos])) ht_w hw_re_lo
      linarith only [hle, hstep, hup, hw_im_hi]
  exact mem_stripDomain_iff.mpr ⟨hw_pos, ht_w, hlow_lt, hup_lt⟩

/-- **Proposition 3.4** (`prop:invariance of D`, `main.tex:712-811`):
For any $\beta \in \mathbb{C}^+$, $\varepsilon > 0$, $k \in \mathbb{N}$,
$(\beta, \varepsilon, k)$-admissible domain $D \subseteq \mathbb{C}^+$,
$C > \exp^{\circ k}(0)$, and analytic map $f : D_C \to \mathbb{C}$ satisfying
$f(\zeta) = \zeta + \beta + o(\zeta^{-1} \boldsymbol{L}_1^{-1} \cdots$
$\boldsymbol{L}_k^{-(1+\varepsilon)})$
uniformly on $D_C$, there exists $R_0 > C$ such that for all $R \ge R_0$:
1. $f$ maps $\overline{D}_R$ into $\overline{D}_R$ (invariance of $\overline{D}_R$);
2. $\overline{D}_R \subseteq (D^f)_R = D^f_R$ and $D^f_R$ is nonempty;
3. For every $\zeta \in D_R$, $|f(\zeta) - (\zeta + \beta)| \le M_{\varepsilon, k}(\Re(\zeta))$
   and $f(\zeta) \in \mathcal{S}_{\beta, \varepsilon, k}(\zeta)$. -/
theorem prop_3_4_invariance {β : ℂ} (hβ : 0 < β.re) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    {D : Set ℂ} (hD : IsAdmissibleDomain β ε k D) {C : ℝ} (hC : Real.iteratedExp k 0 < C)
    {f : ℂ → ℂ} (_hf_ana : AnalyticOnNhd ℂ f (domainTail D C))
    (hf_asy : (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter (domainTail D C)] complexLogScale ε k) :
    ∃ R₀ > C, ∀ R ≥ R₀,
      MapsTo f (domainTail (maximalTypeDomain β ε k D) R)
        (domainTail (maximalTypeDomain β ε k D) R) ∧
      domainTail (maximalTypeDomain β ε k D) R ⊆ domainTail (maximalInvariantSub f D) R ∧
      (domainTail (maximalInvariantSub f D) R).Nonempty ∧
      (∀ ζ ∈ domainTail D R,
        ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ) := by
  have h1 := (Asymptotics.isLittleO_iff.mp hf_asy) zero_lt_one
  rw [eventually_domainFilter_iff] at h1
  rcases h1 with ⟨R₁, hR₁⟩
  have htend_ρ := Metric.tendsto_atTop.mp (tendsto_driftLower_atTop β hε k) (β.re / 2)
    (half_pos hβ)
  rcases htend_ρ with ⟨R₂, hR₂⟩
  let R₀ := max (max C R₁) (max R₂ (Real.iteratedExp k 0 + 1)) + 1
  have hR₀_C : C < R₀ := by
    dsimp [R₀]
    have h1' := le_max_left C R₁
    have h2' := le_max_left (max C R₁) (max R₂ (Real.iteratedExp k 0 + 1))
    linarith only [h1', h2']
  refine ⟨R₀, hR₀_C, fun R hR ↦ ?_⟩
  have hRC : C ≤ R := (hR₀_C.trans_le hR).le
  have hRR₁ : R₁ ≤ R := by
    dsimp [R₀] at hR
    have h1' := le_max_right C R₁
    have h2' := le_max_left (max C R₁) (max R₂ (Real.iteratedExp k 0 + 1))
    linarith only [hR, h1', h2']
  have hRexp : Real.iteratedExp k 0 < R := hC.trans (hR₀_C.trans_le hR)
  have hρ_pos : ∀ x ≥ R, 0 < driftLower β ε k x := fun x hx ↦ by
    have hxR₂ : R₂ ≤ x := by
      dsimp [R₀] at hR
      have h2 := le_max_right (max C R₁) (max R₂ (Real.iteratedExp k 0 + 1))
      have h3 := le_max_left R₂ (Real.iteratedExp k 0 + 1)
      linarith only [hR, h2, h3, hx]
    have hd := hR₂ x hxR₂
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  have hest : ∀ ζ ∈ domainTail D R,
      ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re ∧ f ζ ∈ shiftBox β ε k ζ := fun ζ hζ ↦ by
    rcases mem_domainTail_iff.mp hζ with ⟨hζD, hζR⟩
    have hζDC : ζ ∈ domainTail D C := mem_domainTail_iff.mpr ⟨hζD, hRC.trans hζR⟩
    have hbd1 : ‖f ζ - (ζ + β)‖ ≤ ‖complexLogScale ε k ζ‖ := by
      simpa using hR₁ ζ hζDC (hRR₁.trans hζR)
    have hbd : ‖f ζ - (ζ + β)‖ ≤ decayBound ε k ζ.re :=
      hbd1.trans (norm_complexLogScale_le (by linarith only [hε]) k (hRexp.trans_le hζR))
    have hre_bd : |((f ζ - (ζ + β)).re)| ≤ decayBound ε k ζ.re :=
      (Complex.abs_re_le_norm _).trans hbd
    have him_bd : |((f ζ - (ζ + β)).im)| ≤ decayBound ε k ζ.re :=
      (Complex.abs_im_le_norm _).trans hbd
    rw [abs_le] at hre_bd him_bd
    simp only [sub_re, add_re] at hre_bd
    simp only [sub_im, add_im] at him_bd
    refine ⟨hbd, mem_shiftBox_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [driftLower_def]; linarith only [hre_bd.1]
    · rw [driftUpper_def]; linarith only [hre_bd.2]
    · linarith only [him_bd.1]
    · linarith only [him_bd.2]
  have htype := isTypeDomain_maximalTypeDomain hD
  have hmaps : MapsTo f (domainTail (maximalTypeDomain β ε k D) R)
      (domainTail (maximalTypeDomain β ε k D) R) := by
    intro ζ hζ
    rcases mem_domainTail_iff.mp hζ with ⟨hζ_bar, hζR⟩
    have hζD : ζ ∈ D := maximalTypeDomain_subset β ε k D hζ_bar
    have hf_box : f ζ ∈ shiftBox β ε k ζ := (hest ζ (mem_domainTail_iff.mpr ⟨hζD, hζR⟩)).2
    have htype' := isTypeDomain_iff.mp htype
    rcases htype' with ⟨ℱ, _, hℱ, hℱ_eq⟩
    rw [hℱ_eq, Set.mem_sUnion] at hζ_bar
    rcases hζ_bar with ⟨S, hS, hζS⟩
    rcases hℱ S hS with ⟨t, hl, hu, hp, rfl⟩
    have hf_S : f ζ ∈ stripDomain t hl hu := shiftBox_subset_stripDomain hε hp hζS hf_box
    have hf_bar : f ζ ∈ maximalTypeDomain β ε k D := by
      rw [hℱ_eq, Set.mem_sUnion]
      exact ⟨stripDomain t hl hu, hS, hf_S⟩
    have hre_gt : R ≤ (f ζ).re := by
      have hlow := (mem_shiftBox_iff.mp hf_box).1
      linarith only [hlow, hρ_pos ζ.re hζR, hζR]
    exact mem_domainTail_iff.mpr ⟨hf_bar, hre_gt⟩
  have hsub_inv : domainTail (maximalTypeDomain β ε k D) R ⊆
      domainTail (maximalInvariantSub f D) R := by
    intro ζ hζ
    have hDbar_sub : domainTail (maximalTypeDomain β ε k D) R ⊆ D := fun w hw ↦
      maximalTypeDomain_subset β ε k D (mem_domainTail_iff.mp hw).1
    exact mem_domainTail_iff.mpr
      ⟨subset_maximalInvariantSub hDbar_sub hmaps hζ, (mem_domainTail_iff.mp hζ).2⟩
  have hne_tail : (domainTail (maximalInvariantSub f D) R).Nonempty := by
    have hexp_nn : 0 ≤ Real.iteratedExp k 0 := by
      cases k with
      | zero => simp
      | succ m => exact (Real.iteratedExp_pos (by omega) 0).le
    have hR_pos : 0 < R := by linarith only [hC, hR₀_C, hR, hexp_nn]
    have hbar_tail := isTypeDomain_iff.mp (isTypeDomain_domainTail hR_pos htype)
    rcases hbar_tail with ⟨ℱ, ⟨S₀, hS₀⟩, hℱ, hℱ_eq⟩
    rcases hℱ S₀ hS₀ with ⟨t, hl, hu, hp, rfl⟩
    let x := max t R + 1
    let y := (hl x + hu x) / 2
    have hp' := isLowerUpperPair_iff.mp hp
    have hvt := isValidThreshold_iff.mp (isLowerMap_iff.mp hp'.1).1
    have hx_ge : t ≤ x := by dsimp [x]; linarith [le_max_left t R]
    have hx_R : R ≤ x := by dsimp [x]; linarith [le_max_right t R]
    have hy_bt : hl x < y ∧ y < hu x := by
      have hgap := hp'.2.2 x hx_ge
      dsimp [y]; exact ⟨by linarith only [hgap], by linarith only [hgap]⟩
    have hpt_S₀ : (x : ℂ) + (y : ℂ) * Complex.I ∈ stripDomain t hl hu := by
      rw [mem_stripDomain_iff]
      have hx_pos : 0 < x := by
        have h1 : 0 < t := (Real.iteratedExp_le_of_le (Nat.zero_le k) 0).trans_lt hvt.1
        linarith only [h1, hx_ge]
      simpa using ⟨hx_pos, hx_ge, hy_bt.1, hy_bt.2⟩
    have hpt_bar : (x : ℂ) + (y : ℂ) * Complex.I ∈
        domainTail (maximalTypeDomain β ε k D) R := by
      have hpt_tail : (x : ℂ) + (y : ℂ) * Complex.I ∈
          domainTail (maximalTypeDomain β ε k D) R := by
        have hmem_sUnion : (x : ℂ) + (y : ℂ) * Complex.I ∈ ⋃₀ ℱ := by
          rw [Set.mem_sUnion]
          exact ⟨stripDomain t hl hu, hS₀, hpt_S₀⟩
        rwa [← hℱ_eq] at hmem_sUnion
      exact hpt_tail
    exact ⟨_, hsub_inv hpt_bar⟩
  exact ⟨hmaps, hsub_inv, hne_tail, hest⟩

end Papers.arxiv_2109_00284
