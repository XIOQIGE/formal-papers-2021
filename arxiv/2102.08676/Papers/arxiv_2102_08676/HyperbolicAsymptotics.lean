module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Buzzegoli, "Functional relations for
   hyperbolic cosecant series", arXiv:2102.08676v1, https://arxiv.org/abs/2102.08676. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08676.GammaBernoulli
public import Papers.arxiv_2102_08676.HyperbolicSeries
public import Papers.arxiv_2102_08676.LambertSeries
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2102_08676.FunctionalRelation
import Papers.arxiv_2102_08676.TransitionPolynomials
import PaperLib.Analysis.Asymptotics.SectorCauchy
import PaperLib.Analysis.SectorialCalculus.Sector
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sectorial Asymptotics, Imaginary-Axis Divergence, and Non-Analyticity at the Origin

This module formalizes, under standard Lean axioms, the divergence of the defining series of
$S_{2m+2}(\phi)$ along the imaginary axis $\phi = i\theta$ ($\theta \neq 0$,
$\sin(\theta/2) \neq 0$), the all-orders double-sector Poincaré asymptotic expansion of
$S_{2m+2}(\phi)$ at $\phi = 0$, the sharp $O(\phi^{2m+1})$ remainder bound for
$S_{2m+2}(\phi) - A_{2m+2}(\phi)$, the counterexamples to the printed $\phi^{2m+1}$ coefficient in
`thm:funcrelS` ($m = 2$) and the omitted $\sigma\phi^{2m+1}$ term in `prop:AsymS` ($m = 0$), and
the proof that $x \mapsto \mathrm{Re}(S_{2m+2}(x))$ is not real-analytic at $0$ for every
$m \in \mathbb{N}$ from M. Buzzegoli, *Functional relations for hyperbolic cosecant series*
(`arXiv:2102.08676`, `arXiv:2102.08676v1`).

## Main declarations

* `Papers.«arxiv-2102.08676».not_summable_hyperbolicSeries_imag_axis`: divergence of the defining
  series of $S_{2m+2}(i\theta)$ along the imaginary axis whenever $\theta \neq 0$ and
  $\sin(\theta/2) \neq 0$.
* `Papers.«arxiv-2102.08676».hyperbolicSeries_sub_asymp_repaired_isLittleO`,
  `hyperbolicSeries_sub_asympPolyA_isBigO`: double-sector all-orders Poincaré asymptotic expansion
  of $S_{2m+2}(\phi)$ and $O(\phi^{2m+1})$ remainder bound for $S_{2m+2}(\phi) - A_{2m+2}(\phi)$.
* `Papers.«arxiv-2102.08676».tendsto_hyperbolicSeries_zero_sub_asympPolyA_div`: counterexample at
  $m = 0$ showing $(S_2(x) - A_2(x))/x \to -2 \neq 0$ as $x \to 0^+$.
* `Papers.«arxiv-2102.08676».not_exists_poly_hyperbolicSeries_printed_functional_relation_two`:
  strong counterexample at $m = 2$ showing no polynomial family $P : \mathrm{Fin}\, 3 \to
  \mathbb{C}[X]$ satisfies the printed $\sigma/(m+2)$ functional relation.
* `Papers.«arxiv-2102.08676».not_analyticAt_re_hyperbolicSeries_zero`: proof that
  $x \mapsto \mathrm{Re}(S_{2m+2}(x))$ is not real-analytic at $x = 0$ for every $m \in \mathbb{N}$.

## Source correspondence

* Section 2 imaginary-axis divergence & non-analyticity prose (lines 305–306 & 600–604):
  `not_summable_hyperbolicSeries_imag_axis`, `not_analyticAt_re_hyperbolicSeries_zero`.
* `thm:funcrelS` / `eq:funcrelS` ($m = 2$ disproof of printed coefficient):
  `not_exists_poly_hyperbolicSeries_printed_functional_relation_two`.
* `prop:AsymS` / `eq:AsymS`, lines 1875–1887 & 1936–1956:
  `hyperbolicSeries_sub_asymp_repaired_isLittleO`, `hyperbolicSeries_sub_asympPolyA_isBigO`,
  `tendsto_hyperbolicSeries_zero_sub_asympPolyA_div`.

## Formalization notes

* `thm:funcrelS` (`eq:funcrelS`, lines 210, 1804, 2062, 2085 of `arXiv:2102.08676v1`): at $m = 2$,
  $(-1)^3 \frac{2^5 (2!)^2}{5!} = -\frac{16}{15} \neq -1 = (-1)^3 \frac{4}{2+2}$, so no polynomial
  family can satisfy the printed formula
  (`not_exists_poly_hyperbolicSeries_printed_functional_relation_two`).
* `prop:AsymS` (`eq:AsymS`, lines 1876 & 1937 of `arXiv:2102.08676v1`): omitting the $k = 0$
  ($s = 1$, $B_1 B_0 = -1/2$) summand in $\psi^{(2i+1)}_{e^{-\phi}}(1)$ drops the odd-power term
  $(-1)^{m+1}\frac{2^{2m+1}(m!)^2}{(2m+1)!}\sigma\phi^{2m+1}$, witnessed at $m = 0$ by
  `(hyperbolicSeries 0 x - (asympPolyA 0).eval x) / x → -2` as `x → 0⁺`
  (`tendsto_hyperbolicSeries_zero_sub_asympPolyA_div`).
-/

public section

namespace Papers.arxiv_2102_08676

open scoped BigOperators Nat Polynomial Topology
open Asymptotics Filter Set

/-! ### 0. Imaginary-axis divergence of the defining hyperbolic cosecant series -/

/-- Along the nonzero imaginary axis $\phi = i\theta$ ($\theta \in \mathbb{R}$, $\theta \neq 0$,
with $\sin(\theta/2) \neq 0$ so the first summand avoids a denominator pole), the defining series
$\sum_{n=1}^\infty \frac{(i\theta)^{2m+2}}{\sinh^{2m+2}(n i\theta / 2)}$ diverges. -/
theorem not_summable_hyperbolicSeries_imag_axis (m : ℕ) {θ : ℝ} (hθ : θ ≠ 0)
    (hsin : Real.sin (θ / 2) ≠ 0) :
    ¬ Summable fun n : ℕ ↦
      (Complex.I * (θ : ℂ)) ^ (2 * m + 2) /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) / 2) ^ (2 * m + 2) := by
  intro hsum
  have hpos : 0 < |θ| ^ (2 * m + 2) := pow_pos (abs_pos.mpr hθ) _
  have htend := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (|θ| ^ (2 * m + 2) / 2) (half_pos hpos)
  have hex : ∃ k : ℕ, N ≤ k ∧ Real.sin (((k + 1 : ℕ) : ℝ) * θ / 2) ≠ 0 := by
    by_cases h1 : Real.sin (((N + 1 : ℕ) : ℝ) * θ / 2) ≠ 0
    · exact ⟨N, le_rfl, h1⟩
    · push Not at h1
      refine ⟨N + 1, Nat.le_succ N, fun h2 ↦ hsin ?_⟩
      have hdiff : θ / 2 = (((N + 2 : ℕ) : ℝ) * θ / 2) - (((N + 1 : ℕ) : ℝ) * θ / 2) := by
        push_cast; ring
      rw [hdiff, Real.sin_sub, h2, h1, zero_mul, mul_zero, sub_self]
  obtain ⟨k, hkN, hsin_k⟩ := hex
  have hlt := hN k hkN
  rw [dist_zero_right] at hlt
  have hsinh_eq :
      Complex.sinh (((k + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) / 2) =
        (Real.sin (((k + 1 : ℕ) : ℝ) * θ / 2) : ℂ) * Complex.I := by
    have harg :
        ((k + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) / 2 =
          ((((k + 1 : ℕ) : ℝ) * θ / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.sinh_mul_I, Complex.ofReal_sin]
  have hnum_norm : ‖(Complex.I * (θ : ℂ)) ^ (2 * m + 2)‖ = |θ| ^ (2 * m + 2) := by
    rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hden_norm :
      ‖Complex.sinh (((k + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) / 2) ^ (2 * m + 2)‖ =
        |Real.sin (((k + 1 : ℕ) : ℝ) * θ / 2)| ^ (2 * m + 2) := by
    rw [hsinh_eq, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hden_pos : 0 < |Real.sin (((k + 1 : ℕ) : ℝ) * θ / 2)| ^ (2 * m + 2) :=
    pow_pos (abs_pos.mpr hsin_k) _
  have hden_le : |Real.sin (((k + 1 : ℕ) : ℝ) * θ / 2)| ^ (2 * m + 2) ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [norm_div, hnum_norm, hden_norm] at hlt
  have hge : |θ| ^ (2 * m + 2) ≤
      |θ| ^ (2 * m + 2) / |Real.sin (((k + 1 : ℕ) : ℝ) * θ / 2)| ^ (2 * m + 2) := by
    simpa only [div_one] using div_le_div_of_nonneg_left hpos.le hden_pos hden_le
  linarith

/-! ### 1. Double-sector Poincaré asymptotic expansion of $S_{2m+2}(\phi)$ -/

/-- Upper bound for `hyperbolicSeries m w` in the right half-plane $\mathrm{Re}(w) \ge 1$:
$\|S_{2m+2}(w)\| \le C_m \|w\|^{2m+2} e^{-(m+1)\mathrm{Re}(w)}$. -/
private lemma norm_hyperbolicSeries_le_of_re_ge_one (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 1 ≤ w.re →
      ‖hyperbolicSeries m w‖ ≤ C * ‖w‖ ^ (2 * m + 2) * Real.exp (-((m + 1 : ℝ) * w.re)) := by
  have hexp_half : Real.exp (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  let c : ℝ := (1 - Real.exp (-1)) / 2
  have hc_pos : 0 < c := by
    have : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    dsimp [c]; linarith
  have hgeom_sum : Summable fun n : ℕ ↦ (Real.exp (-(1 / 2 : ℝ))) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hexp_half
  let S₀ : ℝ := ∑' n : ℕ, (Real.exp (-(1 / 2 : ℝ))) ^ n
  have hS₀_pos : 0 < S₀ := by
    have h0 : (1 : ℝ) ≤ S₀ := by
      have hle := hgeom_sum.le_tsum 0 fun _ _ ↦ pow_nonneg (Real.exp_pos _).le _
      simpa only [pow_zero] using hle
    linarith
  let C : ℝ := (1 / c) ^ (2 * m + 2) * S₀
  refine ⟨C, by positivity, fun w hw ↦ ?_⟩
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw; linarith
  have hw_re_ne : w.re ≠ 0 := by linarith
  rw [hyperbolicSeries_of_ne_zero m hw_ne]
  have hterm_le (n : ℕ) :
      ‖w ^ (2 * m + 2) / Complex.sinh (((n + 1 : ℕ) : ℂ) * w / 2) ^ (2 * m + 2)‖ ≤
        (1 / c) ^ (2 * m + 2) * ‖w‖ ^ (2 * m + 2) * Real.exp (-((m + 1 : ℝ) * w.re)) *
          (Real.exp (-(1 / 2 : ℝ))) ^ n := by
    set u : ℂ := ((n + 1 : ℕ) : ℂ) * w / 2
    have hu_re : u.re = ((n + 1 : ℕ) : ℝ) * (w.re / 2) := by
      simp only [u, div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero]
      have h2re : ((2 : ℂ)⁻¹).re = 2⁻¹ := by norm_num
      have h2im : ((2 : ℂ)⁻¹).im = 0 := by norm_num
      rw [h2re, h2im, mul_zero, sub_zero]; ring
    have hu_re_pos : 0 < u.re := by rw [hu_re]; positivity
    have hsub_ge : 1 - Real.exp (-1) ≤ 1 - Real.exp (-2 * |u.re|) := by
      have hle : 1 ≤ 2 * |u.re| := by
        rw [abs_of_pos hu_re_pos, hu_re]
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
      linarith [Real.exp_le_exp.mpr (by linarith : -2 * |u.re| ≤ -1)]
    have hnorm_sinh : Real.exp u.re * c ≤ ‖Complex.sinh u‖ := by
      have hcs : Real.exp |u.re| * (1 - Real.exp (-2 * |u.re|)) / 2 ≤ ‖Complex.sinh u‖ := by
        rw [Complex.sinh, norm_div, RCLike.norm_ofNat]
        have htri := abs_norm_sub_norm_le (Complex.exp u) (Complex.exp (-u))
        rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at htri
        have habs :
            Real.exp |u.re| * (1 - Real.exp (-2 * |u.re|)) =
              |Real.exp u.re - Real.exp (-u.re)| := by
          rw [abs_of_pos hu_re_pos,
            abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
            mul_sub, mul_one, ← Real.exp_add]; ring_nf
        linarith
      rw [abs_of_pos hu_re_pos] at hcs
      calc Real.exp u.re * c
          = Real.exp u.re * (1 - Real.exp (-1)) / 2 := by dsimp [c]; ring
        _ ≤ Real.exp u.re * (1 - Real.exp (-2 * |u.re|)) / 2 := by
          rw [← abs_of_pos hu_re_pos] at hsub_ge ⊢
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsub_ge (Real.exp_pos _).le) (by norm_num)
        _ ≤ ‖Complex.sinh u‖ := by rwa [abs_of_pos hu_re_pos]
    have hsinh_pos : 0 < ‖Complex.sinh u‖ :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hc_pos) hnorm_sinh
    have hpow_sinh : (Real.exp u.re * c) ^ (2 * m + 2) ≤ ‖Complex.sinh u‖ ^ (2 * m + 2) :=
      pow_le_pow_left₀ (by positivity) hnorm_sinh _
    have hexp_pow : (Real.exp u.re) ^ (2 * m + 2) =
        Real.exp ((m + 1 : ℝ) * w.re) * Real.exp (((n : ℝ) * (m + 1 : ℝ) * w.re)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; rw [hu_re]; push_cast; ring
    have hexp_tail :
        Real.exp (-((n : ℝ) * (m + 1 : ℝ) * w.re)) ≤ Real.exp (-(1 / 2 : ℝ)) ^ n := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hprod : (n : ℝ) * (1 / 2 : ℝ) ≤ (n : ℝ) * ((m + 1 : ℝ) * w.re) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hn0
      linarith
    rw [norm_div, norm_pow, norm_pow]
    calc ‖w‖ ^ (2 * m + 2) / ‖Complex.sinh u‖ ^ (2 * m + 2)
        ≤ ‖w‖ ^ (2 * m + 2) / (Real.exp u.re * c) ^ (2 * m + 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_sinh
      _ = (1 / c) ^ (2 * m + 2) * ‖w‖ ^ (2 * m + 2) *
            Real.exp (-((m + 1 : ℝ) * w.re)) * Real.exp (-((n : ℝ) * (m + 1 : ℝ) * w.re)) := by
          rw [mul_pow, div_pow 1 c, one_pow, hexp_pow, Real.exp_neg, Real.exp_neg]
          field_simp [pow_ne_zero _ hc_pos.ne', (Real.exp_pos _).ne']
      _ ≤ (1 / c) ^ (2 * m + 2) * ‖w‖ ^ (2 * m + 2) *
            Real.exp (-((m + 1 : ℝ) * w.re)) * (Real.exp (-(1 / 2 : ℝ))) ^ n := by
          gcongr
  have hnorm_sum := norm_tsum_le_tsum_norm (summable_hyperbolicSeries_term m hw_re_ne).norm
  have hmaj_sum :
      Summable fun n : ℕ ↦
        (1 / c) ^ (2 * m + 2) * ‖w‖ ^ (2 * m + 2) * Real.exp (-((m + 1 : ℝ) * w.re)) *
          (Real.exp (-(1 / 2 : ℝ))) ^ n :=
    hgeom_sum.mul_left _
  calc ‖∑' n : ℕ, w ^ (2 * m + 2) / Complex.sinh (((n + 1 : ℕ) : ℂ) * w / 2) ^ (2 * m + 2)‖
      ≤ ∑' n : ℕ, ‖w ^ (2 * m + 2) / Complex.sinh (((n + 1 : ℕ) : ℂ) * w / 2) ^ (2 * m + 2)‖ :=
        hnorm_sum
    _ ≤ ∑' n : ℕ, (1 / c) ^ (2 * m + 2) * ‖w‖ ^ (2 * m + 2) * Real.exp (-((m + 1 : ℝ) * w.re)) *
          (Real.exp (-(1 / 2 : ℝ))) ^ n :=
        Summable.tsum_le_tsum hterm_le (summable_hyperbolicSeries_term m hw_re_ne).norm hmaj_sum
    _ = C * ‖w‖ ^ (2 * m + 2) * Real.exp (-((m + 1 : ℝ) * w.re)) := by
        rw [tsum_mul_left]; dsimp only [C, S₀]; ring

/-- Exponential decay of `hyperbolicSeries i (4 * π ^ 2 / ϕ)` relative to every power `ϕ ^ N`
along double sectors `{ϕ : ℂ | ϕ.re ≠ 0 ∧ |ϕ.im| < Real.cot δ * |ϕ.re|}` (`0 < δ < π / 2`). -/
private lemma isLittleO_hyperbolicSeries_inv_doubleSector (i N : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    (fun ϕ : ℂ ↦ hyperbolicSeries i (4 * (Real.pi : ℂ) ^ 2 / ϕ))
      =o[𝓝[{ϕ : ℂ | ϕ.re ≠ 0 ∧ |ϕ.im| < Real.cot δ * |ϕ.re|}] 0] (fun ϕ ↦ ϕ ^ N) := by
  let D := {ϕ : ℂ | ϕ.re ≠ 0 ∧ |ϕ.im| < Real.cot δ * |ϕ.re|}
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  let A : ℝ := 4 * Real.pi ^ 2 * Real.sin δ
  have hA_pos : 0 < A := by positivity
  have hsector_bound : ∀ ϕ ∈ D, ‖ϕ‖ ≠ 0 →
      A / ‖ϕ‖ ≤ |(4 * (Real.pi : ℂ) ^ 2 / ϕ).re| ∧
        ‖4 * (Real.pi : ℂ) ^ 2 / ϕ‖ = 4 * Real.pi ^ 2 / ‖ϕ‖ := by
    intro ϕ hϕD hϕnorm
    have hϕ_ne : ϕ ≠ 0 := norm_ne_zero_iff.mp hϕnorm
    have hre_bound : Real.sin δ * ‖ϕ‖ ≤ |ϕ.re| := by
      let ψ : ℂ := if 0 < ϕ.re then ϕ else -ϕ
      have hψ_mem : ψ ∈ Complex.openSector (Real.pi / 2 - δ) := by
        rw [Complex.mem_openSector_pi_div_two_sub_iff hδ0 hδ]
        rcases hϕD.1.lt_or_gt with hlt | hgt
        · dsimp only [ψ]
          rw [ite_eq_right hlt.not_gt]
          simp only [Complex.neg_re, Complex.neg_im, abs_neg]
          exact ⟨by linarith, by simpa [abs_of_neg hlt] using hϕD.2⟩
        · dsimp only [ψ]
          rw [ite_eq_left hgt]
          exact ⟨hgt, by simpa [abs_of_pos hgt] using hϕD.2⟩
      have hsin := Complex.sin_mul_norm_le_re_of_mem_openSector hδ0.le hδ hψ_mem
      rcases hϕD.1.lt_or_gt with hlt | hgt
      · dsimp only [ψ] at hsin
        rw [ite_eq_right hlt.not_gt, norm_neg, Complex.neg_re] at hsin
        rwa [abs_of_neg hlt]
      · dsimp only [ψ] at hsin
        rw [ite_eq_left hgt] at hsin
        rwa [abs_of_pos hgt]
    have hnorm_w : ‖4 * (Real.pi : ℂ) ^ 2 / ϕ‖ = 4 * Real.pi ^ 2 / ‖ϕ‖ := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    have hre_w : (4 * (Real.pi : ℂ) ^ 2 / ϕ).re = 4 * Real.pi ^ 2 * ϕ.re / ‖ϕ‖ ^ 2 := by
      have hcast : 4 * (Real.pi : ℂ) ^ 2 = ((4 * Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [div_eq_mul_inv, hcast, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_eq_norm_sq]
      ring
    have hre_abs : |(4 * (Real.pi : ℂ) ^ 2 / ϕ).re| = 4 * Real.pi ^ 2 * |ϕ.re| / ‖ϕ‖ ^ 2 := by
      rw [hre_w, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2),
        abs_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hϕ_ne))]
    refine ⟨?_, hnorm_w⟩
    rw [hre_abs, div_le_div_iff₀ (norm_pos_iff.mpr hϕ_ne) (sq_pos_of_pos (norm_pos_iff.mpr hϕ_ne))]
    calc A * ‖ϕ‖ ^ 2
        = 4 * Real.pi ^ 2 * (Real.sin δ * ‖ϕ‖) * ‖ϕ‖ := by dsimp [A]; ring
      _ ≤ 4 * Real.pi ^ 2 * |ϕ.re| * ‖ϕ‖ := by gcongr
  obtain ⟨C, hC_pos, hC⟩ := norm_hyperbolicSeries_le_of_re_ge_one i
  have hC_abs (w : ℂ) (hw : 1 ≤ |w.re|) :
      ‖hyperbolicSeries i w‖ ≤ C * ‖w‖ ^ (2 * i + 2) * Real.exp (-((i + 1 : ℝ) * |w.re|)) := by
    rcases le_or_gt 0 w.re with hge | hlt
    · simpa [abs_of_nonneg hge] using hC w (by rwa [abs_of_nonneg hge] at hw)
    · rw [← hyperbolicSeries_neg, abs_of_neg hlt] at *
      have hneg := hC (-w) (by simpa using hw)
      simpa [norm_neg, Complex.neg_re] using hneg
  let K : ℕ := 2 * i + 2 + N + 1
  have hpoly_exp (t : ℝ) (ht : 0 ≤ t) :
      t ^ K * Real.exp (-(A * t)) ≤ (K.factorial : ℝ) / A ^ K := by
    have hfac := Real.pow_div_factorial_le_exp (x := A * t) (mul_nonneg hA_pos.le ht) K
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos K))] at hfac
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hA_pos K)]
    linarith
  have htend : Tendsto (fun ϕ : ℂ ↦ ‖ϕ‖) (𝓝[D] 0) (𝓝 0) :=
    ((continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (by simp)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := C * (4 * Real.pi ^ 2) ^ (2 * i + 2) * ((K.factorial : ℝ) / A ^ K)
  let r : ℝ := min (min A 1) (ε / (M + 1))
  have hr_pos : 0 < r := lt_min (lt_min hA_pos zero_lt_one) (div_pos hε (by positivity))
  have hr_ball : ∀ᶠ ϕ : ℂ in 𝓝[D] 0, ‖ϕ‖ < r := htend (gt_mem_nhds hr_pos)
  have hball : ∀ᶠ ϕ : ℂ in 𝓝[D] 0, ‖ϕ‖ < r ∧ ϕ ∈ D := hr_ball.and self_mem_nhdsWithin
  filter_upwards [hball] with ϕ ⟨hϕr, hϕD⟩
  have hϕ_ne : ϕ ≠ 0 := fun h ↦ hϕD.1 (by simp [h])
  have hϕ_norm_pos : 0 < ‖ϕ‖ := norm_pos_iff.mpr hϕ_ne
  obtain ⟨hre_w, hnorm_w⟩ := hsector_bound ϕ hϕD hϕ_norm_pos.ne'
  have hw_ge1 : 1 ≤ |(4 * (Real.pi : ℂ) ^ 2 / ϕ).re| := by
    refine le_trans ?_ hre_w
    rw [le_div_iff₀ hϕ_norm_pos, one_mul]
    exact hϕr.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hexp_le : Real.exp (-((i + 1 : ℝ) * |(4 * (Real.pi : ℂ) ^ 2 / ϕ).re|)) ≤
      Real.exp (-(A * ‖ϕ‖⁻¹)) := by
    rw [Real.exp_le_exp]
    have h1i : (1 : ℝ) ≤ (i + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
    nlinarith [show A / ‖ϕ‖ = A * ‖ϕ‖⁻¹ by rw [div_eq_mul_inv]]
  have hnorm_S : ‖hyperbolicSeries i (4 * (Real.pi : ℂ) ^ 2 / ϕ)‖ ≤ M * ‖ϕ‖ ^ (N + 1) := by
    calc ‖hyperbolicSeries i (4 * (Real.pi : ℂ) ^ 2 / ϕ)‖
        ≤ C * ‖4 * (Real.pi : ℂ) ^ 2 / ϕ‖ ^ (2 * i + 2) *
            Real.exp (-((i + 1 : ℝ) * |(4 * (Real.pi : ℂ) ^ 2 / ϕ).re|)) := hC_abs _ hw_ge1
      _ ≤ C * (4 * Real.pi ^ 2 / ‖ϕ‖) ^ (2 * i + 2) * Real.exp (-(A * ‖ϕ‖⁻¹)) := by
          rw [hnorm_w]; gcongr
      _ = C * (4 * Real.pi ^ 2) ^ (2 * i + 2) * ((‖ϕ‖⁻¹) ^ K * Real.exp (-(A * ‖ϕ‖⁻¹))) *
            ‖ϕ‖ ^ (N + 1) := by
          have hcancel : (‖ϕ‖ ^ K)⁻¹ * ‖ϕ‖ ^ (N + 1) = (‖ϕ‖ ^ (2 * i + 2))⁻¹ := by
            have hK : K = (2 * i + 2) + (N + 1) := by dsimp only [K]; omega
            rw [hK, pow_add]
            field_simp [hϕ_norm_pos.ne']
          calc C * (4 * Real.pi ^ 2 / ‖ϕ‖) ^ (2 * i + 2) * Real.exp (-(A * ‖ϕ‖⁻¹))
              = C * (4 * Real.pi ^ 2) ^ (2 * i + 2) *
                  ((‖ϕ‖ ^ (2 * i + 2))⁻¹ * Real.exp (-(A * ‖ϕ‖⁻¹))) := by
                rw [div_pow, div_eq_mul_inv]; ring
            _ = C * (4 * Real.pi ^ 2) ^ (2 * i + 2) *
                  (((‖ϕ‖ ^ K)⁻¹ * ‖ϕ‖ ^ (N + 1)) * Real.exp (-(A * ‖ϕ‖⁻¹))) := by
                rw [hcancel]
            _ = C * (4 * Real.pi ^ 2) ^ (2 * i + 2) * ((‖ϕ‖⁻¹) ^ K * Real.exp (-(A * ‖ϕ‖⁻¹))) *
                  ‖ϕ‖ ^ (N + 1) := by
                rw [inv_pow]; ring
      _ ≤ M * ‖ϕ‖ ^ (N + 1) := by
          have hb := hpoly_exp ‖ϕ‖⁻¹ (inv_nonneg.mpr hϕ_norm_pos.le)
          have hmul := mul_le_mul_of_nonneg_left hb (by positivity :
            0 ≤ C * (4 * Real.pi ^ 2) ^ (2 * i + 2))
          have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_nonneg hϕ_norm_pos.le (N + 1))
          simpa only [M, mul_assoc] using hmul2
  have hϕ_r2 : ‖ϕ‖ ≤ ε / (M + 1) := hϕr.le.trans (min_le_right _ _)
  have hM_nonneg : 0 ≤ M := by positivity
  have hM_le : M * ‖ϕ‖ ≤ ε := by
    calc M * ‖ϕ‖ ≤ (M + 1) * ‖ϕ‖ := by nlinarith
      _ ≤ (M + 1) * (ε / (M + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by positivity)
  rw [norm_pow, pow_succ]
  calc ‖hyperbolicSeries i (4 * (Real.pi : ℂ) ^ 2 / ϕ)‖
      ≤ M * (‖ϕ‖ ^ N * ‖ϕ‖) := hnorm_S
    _ = (M * ‖ϕ‖) * ‖ϕ‖ ^ N := by ring
    _ ≤ ε * ‖ϕ‖ ^ N := by gcongr

/-- Repaired all-orders double-sector Poincaré asymptotic expansion of $S_{2m+2}(\phi)$ at
$\phi = 0$: for $m, N \in \mathbb{N}$ and $0 < \delta < \pi/2$, subtracting $A_{2m+2}(\phi)$ plus
the repaired $\sigma \phi^{2m+1}$ term is $o(\phi^N)$ along
$\{\phi \in \mathbb{C} : \mathrm{Re}(\phi) \neq 0 \wedge
|\mathrm{Im}(\phi)| < \cot(\delta)|\mathrm{Re}(\phi)|\}$. -/
theorem hyperbolicSeries_sub_asymp_repaired_isLittleO (m N : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    (fun ϕ : ℂ ↦
        hyperbolicSeries m ϕ -
          ((asympPolyA m).eval ϕ +
            (-1 : ℂ) ^ (m + 1) *
              (((2 : ℂ) ^ (2 * m + 1) * ((m.factorial : ℂ) ^ 2)) /
                ((2 * m + 1).factorial : ℂ)) *
              (reSign ϕ : ℂ) * ϕ ^ (2 * m + 1)))
      =o[𝓝[{ϕ : ℂ | ϕ.re ≠ 0 ∧ |ϕ.im| < Real.cot δ * |ϕ.re|}] 0] (fun ϕ : ℂ ↦ ϕ ^ N) := by
  let D := {ϕ : ℂ | ϕ.re ≠ 0 ∧ |ϕ.im| < Real.cot δ * |ϕ.re|}
  have hsum :
      (fun ϕ : ℂ ↦
          ∑ k ∈ Finset.range (m + 1),
            (hyperbolicTransitionPoly m k).eval ϕ *
              hyperbolicSeries k (4 * (Real.pi : ℂ) ^ 2 / ϕ))
        =o[𝓝[D] 0] (fun ϕ : ℂ ↦ ϕ ^ N) := by
    rw [← Finset.sum_fn]
    refine IsLittleO.sum fun k _ ↦ ?_
    have hpoly :
        (fun ϕ : ℂ ↦ (hyperbolicTransitionPoly m k).eval ϕ) =O[𝓝[D] 0] (fun _ ↦ (1 : ℝ)) := by
      have hcont : Continuous fun ϕ : ℂ ↦ (hyperbolicTransitionPoly m k).eval ϕ :=
        (hyperbolicTransitionPoly m k).continuous
      exact ((hcont.continuousAt (x := (0 : ℂ))).tendsto.isBigO_one ℝ).mono nhdsWithin_le_nhds
    have hS : (fun ϕ : ℂ ↦ hyperbolicSeries k (4 * (Real.pi : ℂ) ^ 2 / ϕ)) =o[𝓝[D] 0]
        (fun ϕ : ℂ ↦ ϕ ^ N) := isLittleO_hyperbolicSeries_inv_doubleSector k N hδ0 hδ
    have hmul :
        (fun ϕ : ℂ ↦
            (hyperbolicTransitionPoly m k).eval ϕ *
              hyperbolicSeries k (4 * (Real.pi : ℂ) ^ 2 / ϕ))
          =o[𝓝[D] 0] (fun ϕ : ℂ ↦ ‖ϕ ^ N‖) := by
      simpa only [one_mul] using hpoly.mul_isLittleO hS.norm_right
    exact hmul.of_norm_right
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ϕ hϕ
  have hfun := hyperbolicSeries_functional_relation m hϕ.1
  rw [← asympPolyA_eq_hyperbolicBernoulliPoly m] at hfun
  linear_combination -hfun

/-- Big-$O$ bound on double sectors showing $S_{2m+2}(\phi) - A_{2m+2}(\phi) = O(\phi^{2m+1})$
along $\{\phi \in \mathbb{C} : \mathrm{Re}(\phi) \neq 0 \wedge
|\mathrm{Im}(\phi)| < \cot(\delta)|\mathrm{Re}(\phi)|\}$ ($0 < \delta < \pi/2$). -/
theorem hyperbolicSeries_sub_asympPolyA_isBigO (m : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < Real.pi / 2) :
    (fun ϕ : ℂ ↦ hyperbolicSeries m ϕ - (asympPolyA m).eval ϕ)
      =O[𝓝[{ϕ : ℂ | ϕ.re ≠ 0 ∧ |ϕ.im| < Real.cot δ * |ϕ.re|}] 0]
        (fun ϕ : ℂ ↦ ϕ ^ (2 * m + 1)) := by
  let D := {ϕ : ℂ | ϕ.re ≠ 0 ∧ |ϕ.im| < Real.cot δ * |ϕ.re|}
  have hrem := (hyperbolicSeries_sub_asymp_repaired_isLittleO m (2 * m + 1) hδ0 hδ).isBigO
  let c : ℂ := (-1 : ℂ) ^ (m + 1) *
    (((2 : ℂ) ^ (2 * m + 1) * ((m.factorial : ℂ) ^ 2)) / ((2 * m + 1).factorial : ℂ))
  have hlead : (fun ϕ : ℂ ↦ c * (reSign ϕ : ℂ) * ϕ ^ (2 * m + 1)) =O[𝓝[D] 0]
      (fun ϕ : ℂ ↦ ϕ ^ (2 * m + 1)) := by
    refine isBigO_iff.mpr ⟨‖c‖, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ϕ hϕ
    have hsig : ‖(reSign ϕ : ℂ)‖ = 1 := by
      rcases hϕ.1.lt_or_gt with hlt | hgt
      · simp [reSign_of_re_neg hlt]
      · simp [reSign_of_re_pos hgt]
    rw [norm_mul, norm_mul, hsig, mul_one]
  refine (hrem.add hlead).congr' ?_ EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun ϕ ↦ by dsimp only [c]; ring

/-! ### 2. Counterexamples for `prop:AsymS` ($m = 0$) and `thm:funcrelS` ($m = 2$) -/

private lemma tendsto_ofReal_doubleSector_pi_div_four :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝[{ϕ : ℂ | ϕ.re ≠ 0 ∧ |ϕ.im| < Real.cot (Real.pi / 4) * |ϕ.re|}] 0) := by
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds |>.trans_eq (by simp)
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    refine ⟨by simpa using hx.ne', ?_⟩
    simp only [Complex.ofReal_im, abs_zero, hcot, one_mul, Complex.ofReal_re, abs_of_pos hx]
    exact hx

/-- Counterexample at $m = 0$ for `prop:AsymS` (`eq:AsymS`): as $x \to 0^+$,
$(S_2(x) - A_2(x)) / x \to -2 \neq 0$, showing that $A_{2m+2}(\phi)$ alone omits the
$(-1)^{m+1} \frac{2^{2m+1}(m!)^2}{(2m+1)!} \sigma \phi^{2m+1}$ asymptotic term. -/
theorem tendsto_hyperbolicSeries_zero_sub_asympPolyA_div :
    Tendsto (fun x : ℝ ↦ (hyperbolicSeries 0 (x : ℂ) - (asympPolyA 0).eval (x : ℂ)) / (x : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-2 : ℂ)) := by
  have hdelta0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hdelta1 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have ho := (hyperbolicSeries_sub_asymp_repaired_isLittleO 0 1 hdelta0 hdelta1).comp_tendsto
    tendsto_ofReal_doubleSector_pi_div_four
  have htend_zero :
      Tendsto
        (fun x : ℝ ↦
          (hyperbolicSeries 0 (x : ℂ) -
            ((asympPolyA 0).eval (x : ℂ) +
              (-1 : ℂ) ^ 1 * (((2 : ℂ) ^ 1 * ((Nat.factorial 0 : ℂ) ^ 2)) /
                ((Nat.factorial 1 : ℂ))) * (reSign (x : ℂ) : ℂ) * (x : ℂ) ^ 1)) / (x : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Asymptotics.isLittleO_iff_tendsto' ?_] at ho
    · simpa using ho
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) h0
      exact absurd (Complex.ofReal_eq_zero.mp (by simpa using h0)) hx.ne'
  have hdiff :
      Tendsto
        (fun x : ℝ ↦
          ((hyperbolicSeries 0 (x : ℂ) -
              ((asympPolyA 0).eval (x : ℂ) +
                (-1 : ℂ) ^ 1 * (((2 : ℂ) ^ 1 * ((Nat.factorial 0 : ℂ) ^ 2)) /
                  ((Nat.factorial 1 : ℂ))) * (reSign (x : ℂ) : ℂ) * (x : ℂ) ^ 1)) / (x : ℂ)) +
            (-2))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 + (-2))) :=
    htend_zero.add_const (-2)
  rw [zero_add] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsig : reSign (x : ℂ) = 1 := reSign_of_re_pos (by simpa using hx)
  simp only [hsig, Complex.ofReal_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    one_pow, div_one, pow_one, mul_one]
  field_simp [hx_c]
  ring

/-- Strong counterexample at $m = 2$ for `thm:funcrelS` (`eq:funcrelS`): there does not exist any
family of polynomials $P : \mathrm{Fin}\, 3 \to \mathbb{C}[X]$ (even without degree bounds)
satisfying the printed formula $S_6(\phi) - \sum_{i=0}^2 P_i(\phi) S_{2i+2}(4\pi^2/\phi) =
\mathcal{B}_6(\phi) + (-1)^3 \frac{4\sigma}{4} \phi^5$ for all $\phi$ with
$\mathrm{Re}(\phi) \neq 0$. -/
theorem not_exists_poly_hyperbolicSeries_printed_functional_relation_two :
    ¬ ∃ P : Fin 3 → ℂ[X], ∀ ϕ : ℂ, ϕ.re ≠ 0 →
      hyperbolicSeries 2 ϕ -
          ∑ i : Fin 3, (P i).eval ϕ * hyperbolicSeries i.1 (4 * (Real.pi : ℂ) ^ 2 / ϕ) =
        (hyperbolicBernoulliPoly 2).eval ϕ +
          (-1 : ℂ) ^ (2 + 1) * (4 * (reSign ϕ : ℂ) / ((2 + 2 : ℕ) : ℂ)) * ϕ ^ (2 * 2 + 1) := by
  rintro ⟨P, hP⟩
  have hdelta0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hdelta1 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  let D : Set ℂ := {ϕ : ℂ | ϕ.re ≠ 0 ∧ |ϕ.im| < Real.cot (Real.pi / 4) * |ϕ.re|}
  have hmap : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[D] 0) :=
    tendsto_ofReal_doubleSector_pi_div_four
  have hsum_P_zero :
      Tendsto
        (fun x : ℝ ↦
          (∑ i : Fin 3, (P i).eval (x : ℂ) *
            hyperbolicSeries i.1 (4 * (Real.pi : ℂ) ^ 2 / (x : ℂ))) / (x : ℂ) ^ 5)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlo :
        (fun ϕ : ℂ ↦ ∑ i : Fin 3, (P i).eval ϕ * hyperbolicSeries i.1 (4 * (Real.pi : ℂ) ^ 2 / ϕ))
          =o[𝓝[D] 0] (fun ϕ : ℂ ↦ ϕ ^ 5) := by
      rw [← Finset.sum_fn]
      refine IsLittleO.sum fun i _ ↦ ?_
      have hpoly : (fun ϕ : ℂ ↦ (P i).eval ϕ) =O[𝓝[D] 0] (fun _ ↦ (1 : ℝ)) :=
        ((P i).continuous.continuousAt (x := (0 : ℂ))).tendsto.isBigO_one ℝ |>.mono
          nhdsWithin_le_nhds
      have hS := isLittleO_hyperbolicSeries_inv_doubleSector i.1 5 hdelta0 hdelta1
      have hmul :
          (fun ϕ : ℂ ↦ (P i).eval ϕ * hyperbolicSeries i.1 (4 * (Real.pi : ℂ) ^ 2 / ϕ))
            =o[𝓝[D] 0] (fun ϕ : ℂ ↦ ‖ϕ ^ 5‖) := by
        simpa only [one_mul] using hpoly.mul_isLittleO hS.norm_right
      exact hmul.of_norm_right
    have hcomp := hlo.comp_tendsto hmap
    rw [Asymptotics.isLittleO_iff_tendsto' ?_] at hcomp
    · simpa only [Function.comp_apply] using hcomp
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) h0
      have hx5 : (x : ℂ) ^ 5 = 0 := h0
      exact absurd (Complex.ofReal_eq_zero.mp (eq_zero_of_pow_eq_zero hx5)) hx.ne'
  have hS_true :
      Tendsto
        (fun x : ℝ ↦
          (hyperbolicSeries 2 (x : ℂ) - (hyperbolicBernoulliPoly 2).eval (x : ℂ)) / (x : ℂ) ^ 5)
        (𝓝[>] (0 : ℝ)) (𝓝 (-16 / 15 : ℂ)) := by
    have hrem :=
      (hyperbolicSeries_sub_asymp_repaired_isLittleO 2 5 hdelta0 hdelta1).comp_tendsto hmap
    have htend0 :
        Tendsto
          (fun x : ℝ ↦
            (hyperbolicSeries 2 (x : ℂ) -
              ((asympPolyA 2).eval (x : ℂ) +
                (-1 : ℂ) ^ 3 * (((2 : ℂ) ^ 5 * ((Nat.factorial 2 : ℂ) ^ 2)) /
                  ((Nat.factorial 5 : ℂ))) * (reSign (x : ℂ) : ℂ) * (x : ℂ) ^ 5)) / (x : ℂ) ^ 5)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [Asymptotics.isLittleO_iff_tendsto' ?_] at hrem
      · simpa using hrem
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) h0
        have hx5 : (x : ℂ) ^ 5 = 0 := h0
        exact absurd (Complex.ofReal_eq_zero.mp (eq_zero_of_pow_eq_zero hx5)) hx.ne'
    have htend_c := htend0.add_const (-16 / 15 : ℂ)
    rw [zero_add] at htend_c
    refine htend_c.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hsig : reSign (x : ℂ) = 1 := reSign_of_re_pos (by simpa using hx)
    rw [asympPolyA_eq_hyperbolicBernoulliPoly 2, hsig, Complex.ofReal_one]
    simp only [Nat.factorial]
    field_simp [pow_ne_zero 5 hx_c]
    ring
  have hS_printed :
      Tendsto
        (fun x : ℝ ↦
          (hyperbolicSeries 2 (x : ℂ) - (hyperbolicBernoulliPoly 2).eval (x : ℂ)) / (x : ℂ) ^ 5)
        (𝓝[>] (0 : ℝ)) (𝓝 (-1 : ℂ)) := by
    have htend := hsum_P_zero.add_const (-1 : ℂ)
    rw [zero_add] at htend
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hx_re : (x : ℂ).re ≠ 0 := by simpa using hx.ne'
    have hsig : reSign (x : ℂ) = 1 := reSign_of_re_pos (by simpa using hx)
    have hPx := hP (x : ℂ) hx_re
    rw [hsig, Complex.ofReal_one] at hPx
    have hcoeff : (-1 : ℂ) ^ (2 + 1) * (4 * (1 : ℂ) / ((2 + 2 : ℕ) : ℂ)) = -1 := by norm_num
    rw [hcoeff] at hPx
    have hdiff : hyperbolicSeries 2 (x : ℂ) - (hyperbolicBernoulliPoly 2).eval (x : ℂ) =
        (∑ i : Fin 3, (P i).eval (x : ℂ) *
          hyperbolicSeries i.1 (4 * (Real.pi : ℂ) ^ 2 / (x : ℂ))) +
          (-1) * (x : ℂ) ^ (2 * 2 + 1) := by
      linear_combination hPx
    rw [hdiff, show 2 * 2 + 1 = 5 from rfl, add_div, mul_div_cancel_right₀ _ (pow_ne_zero 5 hx_c)]
  have heq : (-16 / 15 : ℂ) = -1 := tendsto_nhds_unique hS_true hS_printed
  norm_num at heq

/-! ### 3. Failure of real-analyticity of $S_{2m+2}$ at the origin -/

/-- For every $m \in \mathbb{N}$, the real-axis function $x \mapsto \mathrm{Re}(S_{2m+2}(x))$ is
not real-analytic at the origin $x = 0$. -/
theorem not_analyticAt_re_hyperbolicSeries_zero (m : ℕ) :
    ¬ AnalyticAt ℝ (fun x : ℝ ↦ (hyperbolicSeries m (x : ℂ)).re) 0 := by
  intro hanal
  let P : ℝ[X] := ∑ j ∈ Finset.range ((hyperbolicBernoulliPoly m).natDegree + 1),
    Polynomial.C (((hyperbolicBernoulliPoly m).coeff j).re) * Polynomial.X ^ j
  have hre_poly : ∀ x : ℝ, ((hyperbolicBernoulliPoly m).eval (x : ℂ)).re = P.eval x := by
    intro x
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_finsetSum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  have hpoly_anal : AnalyticAt ℝ (fun x : ℝ ↦ ((hyperbolicBernoulliPoly m).eval (x : ℂ)).re) 0 := by
    rw [funext hre_poly]
    rw [show (fun x : ℝ ↦ P.eval x) =
        fun x : ℝ ↦ ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x ^ j by
      ext x; exact Polynomial.eval_eq_sum_range x]
    refine Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
    exact analyticAt_const.mul (analyticAt_id.pow j)
  let g : ℝ → ℝ := fun x ↦
    (hyperbolicSeries m (x : ℂ) - (hyperbolicBernoulliPoly m).eval (x : ℂ)).re
  have hg_anal : AnalyticAt ℝ g 0 :=
    (hanal.sub hpoly_anal).congr (Eventually.of_forall fun _ ↦ rfl)
  have hB_even : ∀ ϕ : ℂ, (hyperbolicBernoulliPoly m).eval (-ϕ) =
      (hyperbolicBernoulliPoly m).eval ϕ := by
    intro ϕ
    rw [← asympPolyA_eq_hyperbolicBernoulliPoly, eval_asympPolyA, eval_asympPolyA]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Even.neg_pow ⟨m - i, by omega⟩, Even.neg_pow ⟨i + 1, by omega⟩]
  have hg_even : ∀ x : ℝ, g (-x) = g x := fun x ↦ by
    simp only [g, Complex.ofReal_neg, hyperbolicSeries_neg, hB_even]
  have hpoly_zero_of_isLittleO : ∀ (R : ℝ[X]) (N : ℕ), R.natDegree ≤ N →
      (fun x : ℝ ↦ R.eval x) =o[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ N) → R = 0 := by
    intro R N hdeg hO
    have hcoeff : ∀ k : ℕ, k ≤ N → R.coeff k = 0 := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        have hsum : ∀ x : ℝ, x ≠ 0 →
            R.eval x / x ^ k = R.coeff k +
              ∑ j ∈ Finset.Ico (k + 1) (N + 1), R.coeff j * x ^ (j - k) := by
          intro x hx
          rw [Polynomial.eval_eq_sum_range' (n := N + 1) (by omega)]
          have hlo : ∑ j ∈ Finset.range k, R.coeff j * x ^ j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hjk : j < k := Finset.mem_range.mp hj
              rw [ih j hjk (by omega), zero_mul]
          have hsplit : ∑ j ∈ Finset.range (N + 1), R.coeff j * x ^ j =
              (∑ j ∈ Finset.range k, R.coeff j * x ^ j) +
                (R.coeff k * x ^ k + ∑ j ∈ Finset.Ico (k + 1) (N + 1), R.coeff j * x ^ j) := by
            rw [← Finset.sum_range_add_sum_Ico _ (by omega : k ≤ N + 1),
              Finset.sum_eq_sum_Ico_succ_bot (by omega : k < N + 1)]
          rw [hsplit, hlo, zero_add, add_div, mul_div_cancel_right₀ _ (pow_ne_zero k hx),
            Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hp : x ^ j = x ^ (j - k) * x ^ k := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [mul_div_assoc, hp, mul_div_cancel_right₀ _ (pow_ne_zero k hx)]
        have htend_rhs :
            Tendsto (fun x : ℝ ↦ R.eval x / x ^ k) (𝓝[>] (0 : ℝ)) (𝓝 (R.coeff k)) := by
          have hcont_sum :
              ContinuousAt (fun x : ℝ ↦ R.coeff k +
                ∑ j ∈ Finset.Ico (k + 1) (N + 1), R.coeff j * x ^ (j - k)) 0 := by
            have hsum_cont : Continuous fun x : ℝ ↦
                ∑ j ∈ Finset.Ico (k + 1) (N + 1), R.coeff j * x ^ (j - k) :=
              continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_id.pow (j - k))
            exact continuousAt_const.add hsum_cont.continuousAt
          have ht0 :
              Tendsto (fun x : ℝ ↦ R.coeff k +
                ∑ j ∈ Finset.Ico (k + 1) (N + 1), R.coeff j * x ^ (j - k))
                (𝓝[>] (0 : ℝ))
                (𝓝 (R.coeff k +
                  ∑ j ∈ Finset.Ico (k + 1) (N + 1), R.coeff j * (0 : ℝ) ^ (j - k))) :=
            hcont_sum.tendsto.mono_left nhdsWithin_le_nhds
          have hzero : (∑ j ∈ Finset.Ico (k + 1) (N + 1), R.coeff j * (0 : ℝ) ^ (j - k)) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hjk : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
              rw [zero_pow (by omega), mul_zero]
          rw [hzero, add_zero] at ht0
          refine ht0.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          exact (hsum x hx.ne').symm
        have htend_zero : Tendsto (fun x : ℝ ↦ R.eval x / x ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hlo_k : (fun x : ℝ ↦ R.eval x) =o[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ k) := by
            refine hO.trans_isBigO ?_
            refine isBigO_iff.mpr ⟨1, ?_⟩
            have ht : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
              tendsto_id.mono_left nhdsWithin_le_nhds
            filter_upwards [ht (Metric.ball_mem_nhds 0 zero_lt_one), self_mem_nhdsWithin]
              with x hx1 (hx : 0 < x)
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx] at hx1
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, abs_of_pos hx, one_mul]
            exact pow_le_pow_of_le_one hx.le hx1.le hk
          rw [Asymptotics.isLittleO_iff_tendsto' ?_] at hlo_k
          · exact hlo_k
          · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) h0
            exact absurd (eq_zero_of_pow_eq_zero h0) hx.ne'
        exact tendsto_nhds_unique htend_rhs htend_zero
    ext j
    by_cases hj : j ≤ N
    · exact hcoeff j hj
    · exact R.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨p, hp⟩ := hg_anal
  let Q : ℝ[X] := ∑ k ∈ Finset.range (2 * m + 2),
    Polynomial.C (p k fun _ ↦ (1 : ℝ)) * Polynomial.X ^ k
  have hQ_deg : Q.natDegree < 2 * m + 2 := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨Nat.succ_pos _, fun k hk ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt (Finset.mem_range.mp hk)⟩
  have hQ_eval : ∀ x : ℝ, Q.eval x = p.partialSum (2 * m + 2) x := by
    intro x
    rw [Polynomial.eval_finsetSum, FormalMultilinearSeries.partialSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      show (fun _ : Fin k ↦ x) = fun _ : Fin k ↦ x • (1 : ℝ) by ext; simp,
      (p k).map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hg_O : (fun x : ℝ ↦ g x - Q.eval x) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ (2 * m + 2)) := by
    have hbig := hp.isBigO_sub_partialSum_pow (2 * m + 2)
    refine hbig.congr' (Eventually.of_forall fun x ↦ by simp [hQ_eval]) ?_
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only
    rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (Even.pow_nonneg ⟨m + 1, by omega⟩ x)]
  have hQ_even_O : (fun x : ℝ ↦ (Q.comp (-Polynomial.X) - Q).eval x) =O[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (2 * m + 2)) := by
    have hneg_O :
        (fun x : ℝ ↦ g (-x) - Q.eval (-x)) =O[𝓝 (0 : ℝ)] (fun x : ℝ ↦ x ^ (2 * m + 2)) := by
      have ht : Tendsto (fun x : ℝ ↦ -x) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
      refine (hg_O.comp_tendsto ht).congr_right ?_
      intro x; exact Even.neg_pow ⟨m + 1, by omega⟩ x
    have hsub := hg_O.sub hneg_O
    refine (hsub.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall fun x ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
        hg_even x]
      ring
  have hQ_even_deg : (Q.comp (-Polynomial.X) - Q).natDegree ≤ 2 * m + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X,
        mul_one]; omega) (by omega))
  have hpow_lo : (fun x : ℝ ↦ x ^ (2 * m + 2)) =o[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ (2 * m + 1)) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have ht : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [ht (Metric.ball_mem_nhds 0 hε), self_mem_nhdsWithin] with x hxball (hx : 0 < x)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx] at hxball
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, abs_of_pos hx, pow_succ]
    calc x ^ (2 * m + 1) * x = x * x ^ (2 * m + 1) := mul_comm _ _
      _ ≤ ε * x ^ (2 * m + 1) := mul_le_mul_of_nonneg_right hxball.le (pow_nonneg hx.le _)
  have hQ_even_lo : (fun x : ℝ ↦ (Q.comp (-Polynomial.X) - Q).eval x) =o[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (2 * m + 1)) :=
    hQ_even_O.trans_isLittleO hpow_lo
  have hQ_even : Q.comp (-Polynomial.X) = Q :=
    sub_eq_zero.mp (hpoly_zero_of_isLittleO _ (2 * m + 1) hQ_even_deg hQ_even_lo)
  have hQ_coeff_odd : Q.coeff (2 * m + 1) = 0 := by
    have hcoeff_neg : ∀ (R : ℝ[X]) (k : ℕ),
        (R.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * R.coeff k := by
      intro R k
      induction R using Polynomial.induction_on' with
      | add r1 r2 ih1 ih2 =>
        rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih1, ih2, mul_add]
      | monomial n a =>
        rw [Polynomial.monomial_comp, neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1,
          ← Polynomial.C_neg, ← map_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
        rcases eq_or_ne n k with rfl | hne
        · simp [mul_comm]
        · simp [Ne.symm hne]
    have hc := congrArg (fun R : ℝ[X] ↦ R.coeff (2 * m + 1)) hQ_even
    rw [hcoeff_neg Q (2 * m + 1), Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul] at hc
    linarith
  let c : ℝ := (-1 : ℝ) ^ (m + 1) *
    (((2 : ℝ) ^ (2 * m + 1) * ((m.factorial : ℝ) ^ 2)) / ((2 * m + 1).factorial : ℝ))
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
        (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  let T : ℝ[X] := Q - Polynomial.C c * Polynomial.X ^ (2 * m + 1)
  have hT_deg : T.natDegree ≤ 2 * m + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by omega) (Polynomial.natDegree_C_mul_X_pow_le _ _))
  have hdelta0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hdelta1 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have ho_c :=
    (hyperbolicSeries_sub_asymp_repaired_isLittleO m (2 * m + 1) hdelta0 hdelta1).comp_tendsto
      tendsto_ofReal_doubleSector_pi_div_four
  have hg_lo : (fun x : ℝ ↦ g x - c * x ^ (2 * m + 1)) =o[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ x ^ (2 * m + 1)) := by
    rw [Asymptotics.isLittleO_iff] at ho_c ⊢
    intro ε hε
    filter_upwards [ho_c hε, self_mem_nhdsWithin] with x hxC (hx : 0 < x)
    have hre_bound : ‖(x : ℂ) ^ (2 * m + 1)‖ = ‖x ^ (2 * m + 1)‖ := by
      rw [← Complex.ofReal_pow, Complex.norm_real]
    have hsig : reSign (x : ℂ) = 1 := reSign_of_re_pos (by simpa using hx)
    have hre_sub :
        (hyperbolicSeries m (x : ℂ) -
            ((asympPolyA m).eval (x : ℂ) +
              (-1 : ℂ) ^ (m + 1) *
                (((2 : ℂ) ^ (2 * m + 1) * ((m.factorial : ℂ) ^ 2)) /
                  ((2 * m + 1).factorial : ℂ)) *
                (reSign (x : ℂ) : ℂ) * (x : ℂ) ^ (2 * m + 1))).re =
          g x - c * x ^ (2 * m + 1) := by
      rw [asympPolyA_eq_hyperbolicBernoulliPoly m, hsig, Complex.ofReal_one]
      have hc_cast :
          (-1 : ℂ) ^ (m + 1) *
              (((2 : ℂ) ^ (2 * m + 1) * ((m.factorial : ℂ) ^ 2)) /
                ((2 * m + 1).factorial : ℂ)) *
              1 * ((x : ℂ) ^ (2 * m + 1)) =
            ((c * x ^ (2 * m + 1) : ℝ) : ℂ) := by
        dsimp only [c]; push_cast; ring
      rw [hc_cast, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
      dsimp only [g]
      rw [Complex.sub_re]
      ring
    rw [← hre_sub, ← hre_bound]
    exact (Complex.abs_re_le_norm _).trans hxC
  have hQ_lo : (fun x : ℝ ↦ g x - Q.eval x) =o[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ (2 * m + 1)) :=
    (hg_O.mono nhdsWithin_le_nhds).trans_isLittleO hpow_lo
  have hT_lo : (fun x : ℝ ↦ T.eval x) =o[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ x ^ (2 * m + 1)) := by
    refine (hg_lo.sub hQ_lo).congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall fun x ↦ by
      simp only [T, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
  have hT_zero : T = 0 := hpoly_zero_of_isLittleO T (2 * m + 1) hT_deg hT_lo
  have hT_coeff : T.coeff (2 * m + 1) = -c := by
    simp [T, hQ_coeff_odd, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [hT_zero, Polynomial.coeff_zero] at hT_coeff
  exact hc_ne (by linarith)

end Papers.arxiv_2102_08676
