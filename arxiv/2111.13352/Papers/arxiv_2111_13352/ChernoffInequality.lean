module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwok-Kun Kwong, "A unified approach to
   higher order discrete and smooth isoperimetric inequalities", arXiv:2111.13352,
   https://arxiv.org/abs/2111.13352, DOI: https://doi.org/10.1112/mtk.12238. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13352.ChernoffOperators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Higher-Order Chernoff Inequalities for Planar Convex Curves

Main theorems of Section 7 (`\label{chernoff}`) of `arXiv:2111.13352v2` (*A unified approach to
higher order discrete and smooth isoperimetric inequalities*), building on
`Papers.«arxiv-2111.13352».ChernoffOperators`: the operator positivity inequality
`\eqref{ineq gen chernoff}`, odd- and even-order higher Chernoff inequalities (`\label{Chernoff}`)
with exact circle rigidity, the Ou--Pan and classical Chernoff specializations, `ConvexBody`
bridges, and joint intended-domain non-vacuity witnesses.

## Main declarations

- Operator positivity: `Papers.«arxiv-2111.13352».ConvexBody.integral_chernoff_operator_nonneg`.
- Higher-order Chernoff theorems & specializations:
  `Papers.«arxiv-2111.13352».ConvexBody.higher_chernoff_odd`,
  `Papers.«arxiv-2111.13352».ConvexBody.higher_chernoff_odd_eq_iff`,
  `Papers.«arxiv-2111.13352».ConvexBody.higher_chernoff_even`,
  `Papers.«arxiv-2111.13352».ConvexBody.higher_chernoff_even_eq_iff`,
  `Papers.«arxiv-2111.13352».ConvexBody.ou_pan_chernoff`,
  `Papers.«arxiv-2111.13352».ConvexBody.ou_pan_chernoff_eq_iff`,
  `Papers.«arxiv-2111.13352».ConvexBody.classical_chernoff`,
  `Papers.«arxiv-2111.13352».ConvexBody.classical_chernoff_eq_iff`,
  `Papers.«arxiv-2111.13352».ConvexBody.higher_chernoff_odd_of_convexBody`,
  `Papers.«arxiv-2111.13352».ConvexBody.higher_chernoff_even_of_convexBody`.
- Joint intended-domain non-vacuity witnesses:
  `Papers.«arxiv-2111.13352».ConvexBody.shiftedCircleSupport`,
  `Papers.«arxiv-2111.13352».ConvexBody.shiftedCircleSupport_witness`,
  `Papers.«arxiv-2111.13352».ConvexBody.ovalSupport`,
  `Papers.«arxiv-2111.13352».ConvexBody.ovalSupport_strict_witness`.

## Source correspondence

- `main.tex` (`arXiv:2111.13352v2`, Section 7):
  - `(7.1)` (`\eqref{ineq gen chernoff}`): `integral_chernoff_operator_nonneg`.
  - Theorem 6 (`\label{Chernoff}`): `higher_chernoff_odd`,
    `higher_chernoff_odd_eq_iff`, `higher_chernoff_even`, `higher_chernoff_even_eq_iff`,
    `ou_pan_chernoff`, `ou_pan_chernoff_eq_iff`, `classical_chernoff`, `classical_chernoff_eq_iff`,
    `higher_chernoff_odd_of_convexBody`, `higher_chernoff_even_of_convexBody`.
  - Lean clarifies the positive-integer convention (`1 ≤ m` / `2 ≤ m`) and explicit strict
    convexity `∀ θ, 0 < deriv (deriv h) θ + h θ` for the global normal-angle parametrization
    (see `README.md#formalization-notes`).
-/

public section

open MeasureTheory Set Complex intervalIntegral
open scoped Real Interval ContDiff Topology
open _root_.ConvexBody

namespace Papers.arxiv_2111_13352.ConvexBody

/-! ### Section 4: Parseval Series and the Operator Inequality `\eqref{ineq gen chernoff}` -/

private lemma hasSum_parseval_mul_real {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun n : ℤ ↦
        (2 * Real.pi) *
          (fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (f θ : ℂ)) n *
            star (fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (g θ : ℂ)) n)).re)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * g θ) := by
  have hp : ∀ u : ℝ → ℝ, Continuous u →
      HasSum (fun n : ℤ ↦ (2 * Real.pi) *
          ‖fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (u θ : ℂ)) n‖ ^ 2)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ ^ 2) := fun u hu ↦ by
    have hsub : Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆ [[(0 : ℝ), 2 * Real.pi]] := by
      rw [Set.uIcc_of_le Real.two_pi_pos.le]; exact Set.Ioc_subset_Icc_self
    have hL2 : MemLp (fun θ : ℝ ↦ (u θ : ℂ)) 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      ((Complex.continuous_ofReal.comp hu).continuousOn.memLp_top_restrict_of_subset_isCompact
        isCompact_uIcc measurableSet_Ioc hsub).mono_exponent le_top
    have h := (hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2).mul_left (2 * Real.pi)
    simp_rw [show ∀ θ : ℝ, ‖(u θ : ℂ)‖ ^ 2 = u θ ^ 2 from fun θ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs], sub_zero, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at h
    exact h
  have hpol := ((hp (f + g) (hf.add hg)).sub (hp (f - g) (hf.sub hg))).mul_left (1 / 4 : ℝ)
  have hint : (1 / 4 : ℝ) *
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), (f + g) θ ^ 2) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (f - g) θ ^ 2)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * g θ := by
    rw [← intervalIntegral.integral_sub (f := fun θ ↦ (f + g) θ ^ 2) (g := fun θ ↦ (f - g) θ ^ 2)
        (((hf.add hg).pow 2).intervalIntegrable _ _) (((hf.sub hg).pow 2).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hint] at hpol; refine hpol.congr_fun fun n ↦ ?_
  have hfa : fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (((f + g) θ : ℝ) : ℂ)) n =
      fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (f θ : ℂ)) n +
        fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (g θ : ℂ)) n := by
    simpa only [Pi.add_apply, Complex.ofReal_add] using TauCeti.fourierCoeffOn_add Real.two_pi_pos
      (f := fun θ : ℝ ↦ (f θ : ℂ)) (g := fun θ : ℝ ↦ (g θ : ℂ))
      ((Complex.continuous_ofReal.comp hf).intervalIntegrable _ _)
      ((Complex.continuous_ofReal.comp hg).intervalIntegrable _ _) n
  have hfs : fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (((f - g) θ : ℝ) : ℂ)) n =
      fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (f θ : ℂ)) n -
        fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (g θ : ℂ)) n := by
    simpa only [Pi.sub_apply, Complex.ofReal_sub] using TauCeti.fourierCoeffOn_sub Real.two_pi_pos
      (f := fun θ : ℝ ↦ (f θ : ℂ)) (g := fun θ : ℝ ↦ (g θ : ℂ))
      ((Complex.continuous_ofReal.comp hf).intervalIntegrable _ _)
      ((Complex.continuous_ofReal.comp hg).intervalIntegrable _ _) n
  rw [hfa, hfs]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]; ring

private lemma fourierCoeffOn_real_iteratedDeriv {m : ℕ} {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ m h) (n : ℤ) {r : ℕ}
    (hr : r ≤ m) :
    fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ ((iteratedDeriv r h θ : ℝ) : ℂ)) n =
      (Complex.I * (n : ℂ)) ^ r * fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hof : ∀ k ≤ m, ∀ θ, ((iteratedDeriv k h θ : ℝ) : ℂ) =
      iteratedDeriv k (fun t : ℝ ↦ (h t : ℂ)) θ := fun k hk θ ↦ by
    induction k generalizing θ with
    | zero => simp
    | succ k ih =>
      have hfun : (fun t : ℝ ↦ ((iteratedDeriv k h t : ℝ) : ℂ)) =
          iteratedDeriv k (fun t : ℝ ↦ (h t : ℂ)) := funext fun t ↦ ih (by omega) t
      have hd : HasDerivAt (fun t : ℝ ↦ ((iteratedDeriv k h t : ℝ) : ℂ))
          ((iteratedDeriv (k + 1) h θ : ℝ) : ℂ) θ :=
        (by simpa only [iteratedDeriv_succ] using (hcd.differentiable_iteratedDeriv k
          (by exact_mod_cast (by omega : k < m)) θ).hasDerivAt :
            HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k + 1) h θ) θ).ofReal_comp
      rw [iteratedDeriv_succ (f := fun t : ℝ ↦ (h t : ℂ)), ← hfun, hd.deriv]
  have hcd_c : ContDiff ℝ m (fun θ : ℝ ↦ (h θ : ℂ)) := Complex.ofRealCLM.contDiff.comp hcd
  have hper_c : Function.Periodic (fun θ : ℝ ↦ (h θ : ℂ)) (2 * Real.pi) := fun θ ↦ by
    dsimp only; rw [hper θ]
  have h1 := TauCeti.fourierCoeffOn_iteratedDeriv hcd_c hper_c 0 n hr
  simp only [zero_add] at h1
  rw [show (fun θ : ℝ ↦ ((iteratedDeriv r h θ : ℝ) : ℂ)) =
    iteratedDeriv r (fun θ : ℝ ↦ (h θ : ℂ)) from funext (hof r hr), h1]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  congr 2; push_cast; field_simp [h2pi]

private lemma mul_star_ofReal_mul_re (μ : ℝ) (c : ℂ) :
    (c * star ((μ : ℂ) * c)).re = μ * ‖c‖ ^ 2 := by
  have hval : c * star ((μ : ℂ) * c) = ((μ * ‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    calc c * (star c * (μ : ℂ)) = (μ : ℂ) * (c * star c) := by ring
      _ = (μ : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      _ = _ := by rw [Complex.ofReal_mul]
  rw [hval, Complex.ofReal_re]

private lemma hasSum_alt_mixed {m s : ℕ} (hs : s < m) {h g : ℝ → ℝ}
    (hh_per : Function.Periodic h (2 * Real.pi)) (hg_per : Function.Periodic g (2 * Real.pi))
    (hh_cd : ContDiff ℝ (max m 2 : ℕ) h) (hg_cd : ContDiff ℝ (max m 2 : ℕ) g) {μ : ℤ → ℝ}
    (hμ : ∀ n : ℤ, fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (g θ : ℂ)) n =
      (μ n : ℂ) * fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n) :
    HasSum
      (fun n : ℤ ↦ Real.pi * (1 - (n : ℝ) ^ 2) ^ (s + 1) * μ n *
        ‖fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n‖ ^ 2)
      (∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose s r : ℝ) *
        algMixedAreaCurve (iteratedDeriv r h) (iteratedDeriv r g)) := by
  have hterm : ∀ r ∈ Finset.range m,
      HasSum (fun n : ℤ ↦ (-1 : ℝ) ^ r * (Nat.choose s r : ℝ) *
          (Real.pi * (n : ℝ) ^ (2 * r) * (1 - (n : ℝ) ^ 2) * μ n *
            ‖fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n‖ ^ 2))
        ((-1 : ℝ) ^ r * (Nat.choose s r : ℝ) *
          algMixedAreaCurve (iteratedDeriv r h) (iteratedDeriv r g)) := by
    intro r hr; have hr' := Finset.mem_range.mp hr
    have hh_r : ContDiff ℝ (r + 1 : ℕ) h :=
      hh_cd.of_le (by exact_mod_cast (by omega : r + 1 ≤ max m 2))
    have hg_r : ContDiff ℝ (r + 1 : ℕ) g :=
      hg_cd.of_le (by exact_mod_cast (by omega : r + 1 ≤ max m 2))
    have hc_hr := hh_r.continuous_iteratedDeriv r (by exact_mod_cast Nat.le_succ r)
    have hc_gr := hg_r.continuous_iteratedDeriv r (by exact_mod_cast Nat.le_succ r)
    have hc_hr1 : Continuous (deriv (iteratedDeriv r h)) := by
      rw [← iteratedDeriv_succ]; exact hh_r.continuous_iteratedDeriv (r + 1) le_rfl
    have hc_gr1 : Continuous (deriv (iteratedDeriv r g)) := by
      rw [← iteratedDeriv_succ]; exact hg_r.continuous_iteratedDeriv (r + 1) le_rfl
    have hcomb := ((hasSum_parseval_mul_real hc_hr hc_gr).sub
      (hasSum_parseval_mul_real hc_hr1 hc_gr1)).mul_left (1 / 2 : ℝ)
    have hint : (1 / 2 : ℝ) *
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), iteratedDeriv r h θ * iteratedDeriv r g θ) -
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (iteratedDeriv r h) θ * deriv (iteratedDeriv r g) θ)) =
        algMixedAreaCurve (iteratedDeriv r h) (iteratedDeriv r g) := by
      rw [algMixedAreaCurve_def, ← intervalIntegral.integral_sub
        (f := fun θ ↦ iteratedDeriv r h θ * iteratedDeriv r g θ)
        (g := fun θ ↦ deriv (iteratedDeriv r h) θ * deriv (iteratedDeriv r g) θ)
        ((hc_hr.mul hc_gr).intervalIntegrable _ _) ((hc_hr1.mul hc_gr1).intervalIntegrable _ _)]
    rw [hint] at hcomb
    refine (hcomb.congr_fun fun n ↦ ?_).mul_left ((-1 : ℝ) ^ r * (Nat.choose s r : ℝ))
    have hfh_r := fourierCoeffOn_real_iteratedDeriv hh_per hh_r n (Nat.le_succ r)
    have hfg_r := fourierCoeffOn_real_iteratedDeriv hg_per hg_r n (Nat.le_succ r)
    have hfh_r1 : fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ ((deriv (iteratedDeriv r h) θ : ℝ) : ℂ)) n =
        (Complex.I * (n : ℂ)) ^ (r + 1) *
          fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n := by
      simpa only [iteratedDeriv_succ] using
        fourierCoeffOn_real_iteratedDeriv hh_per hh_r n (le_rfl : r + 1 ≤ r + 1)
    have hfg_r1 : fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ ((deriv (iteratedDeriv r g) θ : ℝ) : ℂ)) n =
        (Complex.I * (n : ℂ)) ^ (r + 1) *
          fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (g θ : ℂ)) n := by
      simpa only [iteratedDeriv_succ] using
        fourierCoeffOn_real_iteratedDeriv hg_per hg_r n (le_rfl : r + 1 ≤ r + 1)
    set c := fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n
    have hprod_re : ∀ t : ℕ, (((Complex.I * (n : ℂ)) ^ t * c) *
        star ((Complex.I * (n : ℂ)) ^ t * ((μ n : ℂ) * c))).re =
        (n : ℝ) ^ (2 * t) * μ n * ‖c‖ ^ 2 := fun t ↦ by
      have h1 : (Complex.I * (n : ℂ)) ^ t * star ((Complex.I * (n : ℂ)) ^ t) =
          (((n : ℝ) ^ (2 * t) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', norm_pow, norm_mul, norm_I, one_mul,
          Complex.norm_intCast, ← Complex.ofReal_pow, ← pow_mul, mul_comm t 2, pow_mul, sq_abs,
          ← pow_mul]
      have hval : ((Complex.I * (n : ℂ)) ^ t * c) *
          star ((Complex.I * (n : ℂ)) ^ t * ((μ n : ℂ) * c)) =
          (((n : ℝ) ^ (2 * t) * μ n * ‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_mul, star_mul, show star (μ n : ℂ) = (μ n : ℂ) by simp]
        calc (Complex.I * (n : ℂ)) ^ t * c * (star c * (μ n : ℂ) * star ((Complex.I * (n : ℂ)) ^ t))
            = ((Complex.I * (n : ℂ)) ^ t * star ((Complex.I * (n : ℂ)) ^ t)) *
                (μ n : ℂ) * (c * star c) := by ring
          _ = _ := by rw [h1, Complex.star_def, Complex.mul_conj']; push_cast; ring
      rw [hval, Complex.ofReal_re]
    rw [hfh_r, hfg_r, hfh_r1, hfg_r1, hμ n, hprod_re r, hprod_re (r + 1),
      show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]; ring
  refine (hasSum_sum hterm).congr_fun fun n ↦ ?_
  have hbin : (1 - (n : ℝ) ^ 2) ^ s =
      ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose s r : ℝ) * (n : ℝ) ^ (2 * r) := by
    have h1 : (1 - (n : ℝ) ^ 2) ^ s =
        ∑ r ∈ Finset.range (s + 1), (-1 : ℝ) ^ r * (Nat.choose s r : ℝ) * (n : ℝ) ^ (2 * r) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul]; ring
    rw [h1]; refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ ?_
    simp only [Finset.mem_range] at hr; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [pow_succ, hbin, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Operator positivity inequality for `(T_k - A)^m`: for `2 ≤ k`,
`1 ≤ m`, and any $2\pi$-periodic $C^{2m}$ function `h`,
$$0 \le \int_0^{2\pi} h(\theta) \cdot (T_k - A)^m[h](\theta)\,d\theta.$$ -/
theorem integral_chernoff_operator_nonneg {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ (2 * m : ℕ) h) :
    0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      h θ * ((fun f ↦ chernoffShiftOp k f - supportCurvOp f)^[m] h) θ := by
  have hk1 : 1 ≤ k := by omega
  have hstep : ∀ l : ℕ, ∀ {f : ℝ → ℝ}, Function.Periodic f (2 * Real.pi) →
      ContDiff ℝ (2 * l : ℕ) f →
      Continuous ((fun u ↦ chernoffShiftOp k u - supportCurvOp u)^[l] f) ∧
      ∀ n : ℤ, fourierCoeffOn Real.two_pi_pos
          (fun θ : ℝ ↦ (((fun u ↦ chernoffShiftOp k u - supportCurvOp u)^[l] f) θ : ℂ)) n =
        ((chernoffEig k n - (1 - (n : ℝ) ^ 2) : ℝ) : ℂ) ^ l *
          fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (f θ : ℂ)) n := by
    intro l; induction l with
    | zero => intro f _ hf; exact ⟨hf.continuous, fun _ ↦ by simp⟩
    | succ l ih =>
      intro f hf hcdf
      have hcd_add : ContDiff ℝ (2 + 2 * l : ℕ) f := by
        simpa only [Nat.mul_succ, Nat.add_comm] using hcdf
      have hcd_A : ContDiff ℝ (2 * l : ℕ) (supportCurvOp f) := by
        rw [supportCurvOp_def f]
        exact (hcd_add.of_le (by exact_mod_cast Nat.le_add_left (2 * l) 2)).add
          (contDiff_iteratedDeriv_add 2 (2 * l) hcd_add)
      have hA_per : Function.Periodic (supportCurvOp f) (2 * Real.pi) := fun θ ↦ by
        rw [supportCurvOp_apply, supportCurvOp_apply, hf θ, hf.iteratedDeriv 2 θ]
      have hrec := ih ((chernoffShiftOp_periodic k hf).sub hA_per)
        ((chernoffShiftOp_contDiff k
          (hcd_add.of_le (by exact_mod_cast Nat.le_add_left (2 * l) 2))).sub hcd_A)
      rw [Function.iterate_succ_apply]; refine ⟨hrec.1, fun n ↦ ?_⟩; rw [hrec.2 n]
      have hcd2 : ContDiff ℝ 2 f := hcd_add.of_le (by exact_mod_cast Nat.le_add_right 2 (2 * l))
      have hc_T := (chernoffShiftOp_contDiff k hcd2).continuous; have hc_A := hcd_A.continuous
      have hA_fc : fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (supportCurvOp f θ : ℂ)) n =
          ((1 - (n : ℝ) ^ 2 : ℝ) : ℂ) *
            fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (f θ : ℂ)) n := by
        rw [show (fun θ : ℝ ↦ (supportCurvOp f θ : ℂ)) =
            fun θ : ℝ ↦ (f θ : ℂ) + ((iteratedDeriv 2 f θ : ℝ) : ℂ) from
              funext fun θ ↦ by simp,
          TauCeti.fourierCoeffOn_add Real.two_pi_pos
            (f := fun θ : ℝ ↦ (f θ : ℂ)) (g := fun θ : ℝ ↦ ((iteratedDeriv 2 f θ : ℝ) : ℂ))
            ((Complex.continuous_ofReal.comp hcd2.continuous).intervalIntegrable _ _)
            ((Complex.continuous_ofReal.comp
              (hcd2.continuous_iteratedDeriv 2 le_rfl)).intervalIntegrable _ _),
          fourierCoeffOn_real_iteratedDeriv hf hcd2 n (le_rfl : 2 ≤ 2), mul_pow, Complex.I_sq]
        push_cast; ring
      have hfg : fourierCoeffOn Real.two_pi_pos
            (fun θ : ℝ ↦ ((chernoffShiftOp k f - supportCurvOp f) θ : ℂ)) n =
          ((chernoffEig k n - (1 - (n : ℝ) ^ 2) : ℝ) : ℂ) *
            fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (f θ : ℂ)) n := by
        rw [show (fun θ : ℝ ↦ ((chernoffShiftOp k f - supportCurvOp f) θ : ℂ)) =
            fun θ : ℝ ↦ (chernoffShiftOp k f θ : ℂ) - (supportCurvOp f θ : ℂ) from
              funext fun θ ↦ by simp,
          TauCeti.fourierCoeffOn_sub Real.two_pi_pos
            (f := fun θ : ℝ ↦ (chernoffShiftOp k f θ : ℂ))
            (g := fun θ : ℝ ↦ (supportCurvOp f θ : ℂ))
            ((Complex.continuous_ofReal.comp hc_T).intervalIntegrable _ _)
            ((Complex.continuous_ofReal.comp hc_A).intervalIntegrable _ _),
          fourierCoeffOn_chernoffShiftOp hk1 hf hcd2.continuous n, hA_fc]
        push_cast; ring
      rw [hfg, ← mul_assoc, ← pow_succ]
  have hm_step := hstep m hper hcd
  refine (hasSum_parseval_mul_real hcd.continuous hm_step.1).nonneg fun n ↦ ?_
  rw [hm_step.2 n, ← Complex.ofReal_pow, mul_star_ofReal_mul_re]
  have hd : 0 ≤ chernoffEig k n - (1 - (n : ℝ) ^ 2) :=
    sub_nonneg.mpr (chernoffEig_ge_one_sub_sq hk n).1
  have hpow : 0 ≤ (chernoffEig k n - (1 - (n : ℝ) ^ 2)) ^ m := by
    rw [← Nat.sub_add_cancel hm]; exact pow_nonneg hd _
  exact mul_nonneg Real.two_pi_pos.le (mul_nonneg hpow (sq_nonneg _))

/-! ### Section 5: Higher-Order Chernoff Inequalities and Circle Rigidity -/

private lemma hasSum_higher_chernoff {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ (max m 2 : ℕ) h) :
    HasSum
      (fun n : ℤ ↦ Real.pi * (chernoffEig k n - (1 - (n : ℝ) ^ 2)) ^ m *
        ‖fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n‖ ^ 2)
      ((-1 : ℝ) ^ m * (∑ r ∈ Finset.range m,
          (-1 : ℝ) ^ r * (Nat.choose (m - 1) r : ℝ) * algAreaCurve (iteratedDeriv r h)) +
        (if Odd m then
            (k : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / k),
              generalizedWidth k h θ * generalizedWidth k h (θ + Real.pi / k)
          else
            (2 * (k : ℝ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi / k), generalizedWidth k h θ ^ 2) +
        (-1 : ℝ) ^ m * (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even, (Nat.choose m j : ℝ) *
          ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
            algMixedAreaCurve (iteratedDeriv r h)
              (iteratedDeriv r (chernoffShiftOp k (chernoffShiftOp k h)))) -
        (-1 : ℝ) ^ m * (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd, (Nat.choose m j : ℝ) *
          ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
            algMixedAreaCurve (iteratedDeriv r h)
              (iteratedDeriv r (chernoffShiftOp k h)))) := by
  have hk1 : 1 ≤ k := by omega
  have hT_per := chernoffShiftOp_periodic k hper; have hT2_per := chernoffShiftOp_periodic k hT_per
  have hT_cd := chernoffShiftOp_contDiff k hcd; have hT2_cd := chernoffShiftOp_contDiff k hT_cd
  have hT_fc := fourierCoeffOn_chernoffShiftOp hk1 hper hcd.continuous
  have hT2_fc : ∀ n : ℤ, fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ (chernoffShiftOp k (chernoffShiftOp k h) θ : ℂ)) n =
      ((chernoffEig k n ^ 2 : ℝ) : ℂ) * fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n :=
    fun n ↦ by
      rw [fourierCoeffOn_chernoffShiftOp hk1 hT_per hT_cd.continuous n, hT_fc n, ← mul_assoc]
      push_cast; ring
  have h1 : HasSum (fun n : ℤ ↦ (-1 : ℝ) ^ m * (Real.pi * (1 - (n : ℝ) ^ 2) ^ m *
        ‖fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n‖ ^ 2))
      ((-1 : ℝ) ^ m * ∑ r ∈ Finset.range m,
        (-1 : ℝ) ^ r * (Nat.choose (m - 1) r : ℝ) * algAreaCurve (iteratedDeriv r h)) := by
    simpa only [algMixedAreaCurve_self, Nat.sub_add_cancel hm, mul_one] using
      (hasSum_alt_mixed (by omega : m - 1 < m) hper hper hcd hcd (μ := fun _ ↦ 1)
        (fun _ ↦ by simp)).mul_left ((-1 : ℝ) ^ m)
  have h2 : HasSum (fun n : ℤ ↦ Real.pi * (if Odd m then chernoffEig k n else chernoffEig k n ^ 2) *
        ‖fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n‖ ^ 2)
      (if Odd m then (k : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / k),
          generalizedWidth k h θ * generalizedWidth k h (θ + Real.pi / k)
        else (2 * (k : ℝ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi / k), generalizedWidth k h θ ^ 2) := by
    split_ifs with hodd
    · rw [integral_generalizedWidth_mul_shift hk1 hper hcd.continuous]
      refine ((hasSum_parseval_mul_real hcd.continuous hT_cd.continuous).mul_left
        (1 / 2 : ℝ)).congr_fun fun n ↦ by rw [hT_fc n, mul_star_ofReal_mul_re]; ring
    · rw [integral_generalizedWidth_sq hk1 hper hcd.continuous]
      refine ((hasSum_parseval_mul_real hcd.continuous hT2_cd.continuous).mul_left
        (1 / 2 : ℝ)).congr_fun fun n ↦ by rw [hT2_fc n, mul_star_ofReal_mul_re]; ring
  have h3 : HasSum (fun n : ℤ ↦ (-1 : ℝ) ^ m * ∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even,
        (Nat.choose m j : ℝ) * (Real.pi * (1 - (n : ℝ) ^ 2) ^ (m - j) * chernoffEig k n ^ 2 *
          ‖fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n‖ ^ 2))
      ((-1 : ℝ) ^ m * ∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even, (Nat.choose m j : ℝ) *
        ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
          algMixedAreaCurve (iteratedDeriv r h)
            (iteratedDeriv r (chernoffShiftOp k (chernoffShiftOp k h)))) := by
    refine (hasSum_sum fun j hj ↦ ?_).mul_left ((-1 : ℝ) ^ m)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    simpa only [show m - 1 - j + 1 = m - j by omega] using
      (hasSum_alt_mixed (by omega : m - 1 - j < m) hper hT2_per hcd hT2_cd hT2_fc).mul_left
        (Nat.choose m j : ℝ)
  have h4 : HasSum (fun n : ℤ ↦ (-1 : ℝ) ^ m * ∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd,
        (Nat.choose m j : ℝ) * (Real.pi * (1 - (n : ℝ) ^ 2) ^ (m - j) * chernoffEig k n *
          ‖fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n‖ ^ 2))
      ((-1 : ℝ) ^ m * ∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd, (Nat.choose m j : ℝ) *
        ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
          algMixedAreaCurve (iteratedDeriv r h) (iteratedDeriv r (chernoffShiftOp k h))) := by
    refine (hasSum_sum fun j hj ↦ ?_).mul_left ((-1 : ℝ) ^ m)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    simpa only [show m - 1 - j + 1 = m - j by omega] using
      (hasSum_alt_mixed (by omega : m - 1 - j < m) hper hT_per hcd hT_cd hT_fc).mul_left
        (Nat.choose m j : ℝ)
  refine (((h1.add h2).add h3).sub h4).congr_fun fun n ↦ ?_
  set β := chernoffEig k n; set d : ℝ := 1 - (n : ℝ) ^ 2
  set c2 := ‖fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n‖ ^ 2
  have hβ_pow : ∀ j : ℕ, 1 ≤ j → β ^ j = if Odd j then β else β ^ 2 := fun j hj ↦ by
    have hcube : β ^ 3 = β := by
      have hmem : β ∈ ({-1, 0, 1} : Set ℝ) := chernoffEig_mem hk1 n
      rcases hmem with h | h | h <;> rw [h] <;> norm_num
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      match j with
      | 0 => omega | 1 => simp | 2 => simp
      | j + 3 =>
        rw [show β ^ (j + 3) = β ^ (j + 1) by rw [pow_add, hcube, pow_succ],
          ih (j + 1) (by omega) (by omega)]
        simp [show Odd (j + 3) ↔ Odd (j + 1) by
          rw [show j + 3 = (j + 1) + 2 by omega, Nat.odd_add]; simp]
  have hbin : (β - d) ^ m = (-1 : ℝ) ^ m * d ^ m + (if Odd m then β else β ^ 2) +
      (-1 : ℝ) ^ m * (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even,
        (Nat.choose m j : ℝ) * d ^ (m - j) * β ^ 2) -
      (-1 : ℝ) ^ m * (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd,
        (Nat.choose m j : ℝ) * d ^ (m - j) * β) := by
    rw [show (β - d) ^ m = ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * β ^ j * (-d) ^ (m - j) by
          rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
      mul_one, hβ_pow m hm, show Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, one_mul,
      Nat.sub_zero, neg_eq_neg_one_mul d, mul_pow,
      ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (m - 1)) Even,
      show (Finset.Icc 1 (m - 1)).filter (fun j ↦ ¬ Even j) = (Finset.Icc 1 (m - 1)).filter Odd from
        Finset.filter_congr fun _ _ ↦ Nat.not_even_iff_odd]
    have hev : ∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even,
          (Nat.choose m j : ℝ) * β ^ j * (-1 * d) ^ (m - j) =
        (-1 : ℝ) ^ m * ∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even,
          (Nat.choose m j : ℝ) * d ^ (m - j) * β ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      have hs : (-1 : ℝ) ^ (m - j) = (-1 : ℝ) ^ m := by
        conv_rhs => rw [show m = (m - j) + j by omega, pow_add, hj.2.neg_one_pow, mul_one]
      rw [hβ_pow j hj.1.1, ite_eq_right (Nat.not_odd_iff_even.mpr hj.2), mul_pow, hs]; ring
    have hod : ∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd,
          (Nat.choose m j : ℝ) * β ^ j * (-1 * d) ^ (m - j) =
        -((-1 : ℝ) ^ m * ∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd,
          (Nat.choose m j : ℝ) * d ^ (m - j) * β) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj
      have hs : (-1 : ℝ) ^ (m - j) = -((-1 : ℝ) ^ m) := by
        have hm_eq : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - j) * (-1 : ℝ) ^ j := by
          rw [← pow_add, show m - j + j = m by omega]
        rw [hm_eq, hj.2.neg_one_pow]; ring
      rw [hβ_pow j hj.1.1, ite_eq_left hj.2, mul_pow, hs]; ring
    rw [hev, hod]; ring
  rw [hbin]
  have hf_sum : ∀ s : Finset ℕ, ∀ f : ℕ → ℝ,
      ∑ j ∈ s, f j * (Real.pi * d ^ (m - j) * β ^ 2 * c2) =
        (∑ j ∈ s, f j * d ^ (m - j) * β ^ 2) * (Real.pi * c2) := fun s f ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hf_sum1 : ∀ s : Finset ℕ, ∀ f : ℕ → ℝ,
      ∑ j ∈ s, f j * (Real.pi * d ^ (m - j) * β * c2) =
        (∑ j ∈ s, f j * d ^ (m - j) * β) * (Real.pi * c2) := fun s f ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hf_sum, hf_sum1]; ring

private lemma circle_support_iff (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) {h : ℝ → ℝ} :
    (∀ θ, planarSupportCurve h θ = c + R • planarUnitVec θ) ↔
      ∀ θ, h θ = R + c 0 * Real.cos θ + c 1 * Real.sin θ := by
  constructor
  · intro hcirc θ
    have h1 := inner_planarSupportCurve_planarUnitVec h θ
    rw [hcirc θ, inner_add_left, real_inner_smul_left, inner_planarUnitVec_planarUnitVec,
      sub_self, Real.cos_zero, mul_one, PiLp.inner_apply, Fin.sum_univ_two] at h1
    simp only [RCLike.inner_apply, conj_trivial, planarUnitVec_zero_coord,
      planarUnitVec_one_coord] at h1; linarith
  · intro hh θ
    have hdh : deriv h θ = -c 0 * Real.sin θ + c 1 * Real.cos θ := by
      rw [show h = fun t ↦ R + c 0 * Real.cos t + c 1 * Real.sin t from funext hh]
      exact (((hasDerivAt_const θ R).add ((Real.hasDerivAt_cos θ).const_mul (c 0))).add
        ((Real.hasDerivAt_sin θ).const_mul (c 1))).congr_deriv (by ring) |>.deriv
    ext i; fin_cases i
    · change planarSupportCurve h θ 0 = (c + R • planarUnitVec θ) 0
      rw [planarSupportCurve_def]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarUnitVec_zero_coord, planarTangentVec_zero_coord, hh θ, hdh]
      linear_combination c 0 * Real.cos_sq_add_sin_sq θ
    · change planarSupportCurve h θ 1 = (c + R • planarUnitVec θ) 1
      rw [planarSupportCurve_def]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarUnitVec_one_coord, planarTangentVec_one_coord, hh θ, hdh]
      linear_combination c 1 * Real.cos_sq_add_sin_sq θ

private lemma fourier_modes_le_one_iff_circle {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ 2 h)
    (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) :
    (∀ n : ℤ, 2 ≤ |n| → fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n = 0) ↔
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
        0 < R ∧ ∀ θ, planarSupportCurve h θ = c + R • planarUnitVec θ := by
  have harg : ∀ θ : ℝ, 2 * Real.pi * θ / (2 * Real.pi - 0) = θ := fun θ ↦ by
    rw [sub_zero]; field_simp [Real.two_pi_pos.ne']
  have hf1 : ∀ θ : ℝ, fourier 1 (θ : AddCircle (2 * Real.pi - 0)) =
      Real.cos θ + Real.sin θ * Complex.I := fun θ ↦ by
    simpa only [harg θ] using TauCeti.fourier_one_coe_apply (T := 2 * Real.pi - 0) θ
  have hfm1 : ∀ θ : ℝ, fourier (-1) (θ : AddCircle (2 * Real.pi - 0)) =
      Real.cos θ - Real.sin θ * Complex.I := fun θ ↦ by
    simpa only [harg θ] using TauCeti.fourier_neg_one_coe_apply (T := 2 * Real.pi - 0) θ
  constructor
  · intro hzero
    set a0 := fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) 0
    set a1 := fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) 1
    set am1 := fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) (-1)
    let g : ℝ → ℂ := fun θ : ℝ ↦ a0 + a1 * fourier 1 (θ : AddCircle (2 * Real.pi - 0)) +
      am1 * fourier (-1) (θ : AddCircle (2 * Real.pi - 0))
    have hc1 : Continuous (fun θ : ℝ ↦ a0 + a1 * fourier 1 (θ : AddCircle (2 * Real.pi - 0))) :=
      continuous_const.add (continuous_const.mul ((fourier 1).continuous.comp
        (AddCircle.continuous_mk' _)))
    have hc2 : Continuous (fun θ : ℝ ↦ am1 * fourier (-1) (θ : AddCircle (2 * Real.pi - 0))) :=
      continuous_const.mul ((fourier (-1)).continuous.comp (AddCircle.continuous_mk' _))
    have hg_fc : ∀ n : ℤ, fourierCoeffOn Real.two_pi_pos g n =
        fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n := fun n ↦ by
      rw [show g = fun θ : ℝ ↦ (a0 + a1 * fourier 1 (θ : AddCircle (2 * Real.pi - 0))) +
          am1 * fourier (-1) (θ : AddCircle (2 * Real.pi - 0)) from rfl,
        TauCeti.fourierCoeffOn_add Real.two_pi_pos (hc1.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _),
        TauCeti.fourierCoeffOn_const_add_mul_fourier Real.two_pi_pos a0 a1 1 n,
        fourierCoeffOn.const_mul, TauCeti.fourierCoeffOn_fourier Real.two_pi_pos (-1) n]
      simp only [Pi.single_apply]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [a0]
      · rcases eq_or_ne n 1 with rfl | hn1
        · simp [a1]
        · rcases eq_or_ne n (-1) with rfl | hnm1
          · simp [am1]
          · have habs : (2 : ℤ) ≤ |n| := by
              rcases lt_or_ge n 0 with hneg | hpos
              · rw [abs_of_neg hneg]; omega
              · rw [abs_of_nonneg hpos]; omega
            rw [hzero n habs]; simp [hn0, hn1, hnm1]
    have heq_Icc := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq Real.two_pi_pos
      (Complex.continuous_ofReal.comp hcd.continuous).continuousOn (hc1.add hc2).continuousOn
      fun n ↦ (hg_fc n).symm
    have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
      have hcoe : ((θ + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi - 0)) =
          (θ : AddCircle (2 * Real.pi - 0)) := by
        rw [show θ + 2 * Real.pi = θ + (2 * Real.pi - 0) by ring, QuotientAddGroup.mk_add,
          AddCircle.coe_period, add_zero]
      change a0 + a1 * fourier 1 ((θ + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi - 0)) +
          am1 * fourier (-1) ((θ + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi - 0)) =
        a0 + a1 * fourier 1 (θ : AddCircle (2 * Real.pi - 0)) +
          am1 * fourier (-1) (θ : AddCircle (2 * Real.pi - 0))
      rw [hcoe]
    have heq_all : ∀ θ : ℝ, (h θ : ℂ) = g θ := fun θ ↦ by
      let q : ℤ := ⌊θ / (2 * Real.pi)⌋; let u : ℝ := θ - (q : ℝ) * (2 * Real.pi)
      have h1 : (q : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)
      have h2 : θ < ((q : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _)
      rw [show θ = u + (q : ℝ) * (2 * Real.pi) by dsimp [u]; ring,
        hper.int_mul q u, hg_per.int_mul q u]
      exact heq_Icc ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    set R : ℝ := a0.re; set c0 : ℝ := (a1 + am1).re; set c1 : ℝ := (am1 - a1).im
    set c : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![c0, c1]
    have hh_eq : ∀ θ : ℝ, h θ = R + c 0 * Real.cos θ + c 1 * Real.sin θ := fun θ ↦ by
      have hre : h θ = (a0 + a1 * fourier 1 (θ : AddCircle (2 * Real.pi - 0)) +
          am1 * fourier (-1) (θ : AddCircle (2 * Real.pi - 0))).re := by
        simpa only [Complex.ofReal_re] using congrArg Complex.re (heq_all θ)
      rw [hf1 θ, hfm1 θ] at hre
      have hc0 : c 0 = c0 := rfl; have hc1' : c 1 = c1 := rfl
      rw [hc0, hc1']; dsimp [R, c0, c1]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.add_im,
        Complex.mul_im] at hre ⊢; linarith
    have hd2h : deriv (deriv h) 0 = -c 0 := by
      have hdh : deriv h = fun t ↦ -c 0 * Real.sin t + c 1 * Real.cos t := funext fun t ↦ by
        rw [show h = fun s ↦ R + c 0 * Real.cos s + c 1 * Real.sin s from funext hh_eq]
        exact (((hasDerivAt_const t R).add ((Real.hasDerivAt_cos t).const_mul (c 0))).add
          ((Real.hasDerivAt_sin t).const_mul (c 1))).congr_deriv (by ring) |>.deriv
      rw [hdh]
      exact ((((Real.hasDerivAt_sin 0).const_mul (-c 0)).add
        ((Real.hasDerivAt_cos 0).const_mul (c 1))).congr_deriv
          (by simp [Real.cos_zero, Real.sin_zero])).deriv
    have hR : 0 < R := by
      have h0 := hconv 0; rw [hd2h, hh_eq 0, Real.cos_zero, Real.sin_zero] at h0; linarith
    exact ⟨c, R, hR, (circle_support_iff c R).mpr hh_eq⟩
  · rintro ⟨c, R, -, hcirc⟩ n hn
    have hh_eq := (circle_support_iff c R).mp hcirc
    have hc1 : Continuous (fun θ : ℝ ↦ (R : ℂ) + ((c 0 : ℂ) - Complex.I * (c 1 : ℂ)) / 2 *
        fourier 1 (θ : AddCircle (2 * Real.pi - 0))) :=
      continuous_const.add (continuous_const.mul ((fourier 1).continuous.comp
        (AddCircle.continuous_mk' _)))
    have hc2 : Continuous (fun θ : ℝ ↦ ((c 0 : ℂ) + Complex.I * (c 1 : ℂ)) / 2 *
        fourier (-1) (θ : AddCircle (2 * Real.pi - 0))) :=
      continuous_const.mul ((fourier (-1)).continuous.comp (AddCircle.continuous_mk' _))
    rw [show (fun θ : ℝ ↦ (h θ : ℂ)) = fun θ : ℝ ↦
        ((R : ℂ) + ((c 0 : ℂ) - Complex.I * (c 1 : ℂ)) / 2 *
          fourier 1 (θ : AddCircle (2 * Real.pi - 0))) +
        ((c 0 : ℂ) + Complex.I * (c 1 : ℂ)) / 2 *
          fourier (-1) (θ : AddCircle (2 * Real.pi - 0)) from funext fun θ ↦ by
        rw [hh_eq θ, hf1 θ, hfm1 θ]; simp only [Complex.ofReal_add, Complex.ofReal_mul]
        linear_combination (c 1 : ℂ) * (Real.sin θ : ℂ) * Complex.I_sq,
      TauCeti.fourierCoeffOn_add Real.two_pi_pos (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _),
      TauCeti.fourierCoeffOn_const_add_mul_fourier Real.two_pi_pos _ _ 1 n,
      fourierCoeffOn.const_mul, TauCeti.fourierCoeffOn_fourier Real.two_pi_pos (-1) n]
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    have hn1 : n ≠ 1 := by rintro rfl; norm_num at hn
    have hnm1 : n ≠ -1 := by rintro rfl; norm_num at hn
    simp [hn0, hn1, hnm1]

private lemma chernoff_hasSum_eq_zero_iff {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ (max m 2 : ℕ) h)
    (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) {S : ℝ}
    (hsum : HasSum (fun n : ℤ ↦ Real.pi * (chernoffEig k n - (1 - (n : ℝ) ^ 2)) ^ m *
      ‖fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n‖ ^ 2) S) :
    S = 0 ↔ ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
      0 < R ∧ ∀ θ, planarSupportCurve h θ = c + R • planarUnitVec θ := by
  have hnn : ∀ n : ℤ, 0 ≤ Real.pi * (chernoffEig k n - (1 - (n : ℝ) ^ 2)) ^ m *
      ‖fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n‖ ^ 2 := fun n ↦ by
    have hd : 0 ≤ chernoffEig k n - (1 - (n : ℝ) ^ 2) :=
      sub_nonneg.mpr (chernoffEig_ge_one_sub_sq hk n).1; positivity
  rw [← fourier_modes_le_one_iff_circle hper (hcd.of_le (by exact_mod_cast le_max_right m 2)) hconv]
  constructor
  · intro heq n hn; rw [heq] at hsum
    have htn := congrFun ((hasSum_zero_iff_of_nonneg hnn).mp hsum) n
    have hd_pos : 0 < chernoffEig k n - (1 - (n : ℝ) ^ 2) :=
      sub_pos.mpr ((chernoffEig_ge_one_sub_sq hk n).2 hn)
    have hfac_ne : Real.pi * (chernoffEig k n - (1 - (n : ℝ) ^ 2)) ^ m ≠ 0 := by positivity
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp htn).resolve_left hfac_ne))
  · intro hzero
    refine hsum.unique (hasSum_zero.congr_fun fun n ↦ ?_)
    rcases lt_or_ge |n| 2 with hlt | hge
    · have hcase : n = 0 ∨ n = 1 ∨ n = -1 := by
        rcases lt_or_ge n 0 with hneg | hpos
        · rw [abs_of_neg hneg] at hlt; omega
        · rw [abs_of_nonneg hpos] at hlt; omega
      rcases hcase with rfl | rfl | rfl
      · rw [chernoffEig_zero (by omega)]; simp [zero_pow (by omega : m ≠ 0)]
      · rw [chernoffEig_one hk]; simp [zero_pow (by omega : m ≠ 0)]
      · rw [chernoffEig_neg, chernoffEig_one hk]; simp [zero_pow (by omega : m ≠ 0)]
    · rw [hzero n hge]; simp

/-- Circle rigidity for the odd-order higher Chernoff inequality (`1 ≤ m`, `2 ≤ k`). -/
theorem higher_chernoff_odd_eq_iff {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hodd : Odd m)
    {h : ℝ → ℝ} (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ (max m 2) h)
    (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) :
    -(∑ r ∈ Finset.range m,
          (-1 : ℝ) ^ r * (Nat.choose (m - 1) r : ℝ) * algAreaCurve (iteratedDeriv r h)) +
        ((k : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / k),
          generalizedWidth k h θ * generalizedWidth k h (θ + Real.pi / k)) -
        (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even, (Nat.choose m j : ℝ) *
          ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
            algMixedAreaCurve (iteratedDeriv r h)
              (iteratedDeriv r (chernoffShiftOp k (chernoffShiftOp k h)))) +
        (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd, (Nat.choose m j : ℝ) *
          ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
            algMixedAreaCurve (iteratedDeriv r h)
              (iteratedDeriv r (chernoffShiftOp k h))) = 0 ↔
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
        0 < R ∧ ∀ θ, planarSupportCurve h θ = c + R • planarUnitVec θ := by
  have hsum := hasSum_higher_chernoff hk hm hper hcd
  rw [hodd.neg_one_pow, ite_eq_left hodd] at hsum
  refine chernoff_hasSum_eq_zero_iff hk hm hper hcd hconv (by convert hsum using 1; ring)

/-- Higher-order Chernoff inequality for odd order `m` (`1 ≤ m`, `2 ≤ k`) with explicit strict
convexity `h'' + h > 0`. -/
theorem higher_chernoff_odd {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hodd : Odd m) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ (max m 2) h)
    (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) :
    0 ≤ -(∑ r ∈ Finset.range m,
            (-1 : ℝ) ^ r * (Nat.choose (m - 1) r : ℝ) * algAreaCurve (iteratedDeriv r h)) +
          ((k : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / k),
            generalizedWidth k h θ * generalizedWidth k h (θ + Real.pi / k)) -
          (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even, (Nat.choose m j : ℝ) *
            ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
              algMixedAreaCurve (iteratedDeriv r h)
                (iteratedDeriv r (chernoffShiftOp k (chernoffShiftOp k h)))) +
          (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd, (Nat.choose m j : ℝ) *
            ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
              algMixedAreaCurve (iteratedDeriv r h)
                (iteratedDeriv r (chernoffShiftOp k h))) := by
  by_cases hcirc : ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
      0 < R ∧ ∀ θ, planarSupportCurve h θ = c + R • planarUnitVec θ
  · exact ((higher_chernoff_odd_eq_iff hk hm hodd hper hcd hconv).mpr hcirc).ge
  · have hsum := hasSum_higher_chernoff hk hm hper hcd
    rw [hodd.neg_one_pow, ite_eq_left hodd] at hsum
    have hnn := hsum.nonneg fun n ↦ by
      have hd : 0 ≤ chernoffEig k n - (1 - (n : ℝ) ^ 2) :=
        sub_nonneg.mpr (chernoffEig_ge_one_sub_sq hk n).1; positivity
    linarith

/-- Circle rigidity for the even-order higher Chernoff inequality (`2 ≤ m`, `2 ≤ k`). -/
theorem higher_chernoff_even_eq_iff {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (heven : Even m)
    {h : ℝ → ℝ} (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ (max m 2) h)
    (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) :
    (∑ r ∈ Finset.range m,
          (Nat.choose (m - 1) r : ℝ) * (-1 : ℝ) ^ r * algAreaCurve (iteratedDeriv r h)) +
        ((2 * (k : ℝ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi / k), generalizedWidth k h θ ^ 2) +
        (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even, (Nat.choose m j : ℝ) *
          ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
            algMixedAreaCurve (iteratedDeriv r h)
              (iteratedDeriv r (chernoffShiftOp k (chernoffShiftOp k h)))) -
        (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd, (Nat.choose m j : ℝ) *
          ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
            algMixedAreaCurve (iteratedDeriv r h)
              (iteratedDeriv r (chernoffShiftOp k h))) = 0 ↔
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
        0 < R ∧ ∀ θ, planarSupportCurve h θ = c + R • planarUnitVec θ := by
  have hsum := hasSum_higher_chernoff hk (by omega : 1 ≤ m) hper hcd
  rw [heven.neg_one_pow, ite_eq_right (Nat.not_odd_iff_even.mpr heven)] at hsum
  have hcomm : ∑ r ∈ Finset.range m,
        (-1 : ℝ) ^ r * (Nat.choose (m - 1) r : ℝ) * algAreaCurve (iteratedDeriv r h) =
      ∑ r ∈ Finset.range m,
        (Nat.choose (m - 1) r : ℝ) * (-1 : ℝ) ^ r * algAreaCurve (iteratedDeriv r h) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  refine chernoff_hasSum_eq_zero_iff hk (by omega : 1 ≤ m) hper hcd hconv
    (by convert hsum using 1; rw [hcomm]; ring)

/-- Higher-order Chernoff inequality for even order `m` (`2 ≤ m`, `2 ≤ k`) with explicit `2 ≤ m`
and strict convexity `h'' + h > 0`. -/
theorem higher_chernoff_even {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (heven : Even m) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ (max m 2) h)
    (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) :
    0 ≤ (∑ r ∈ Finset.range m,
            (Nat.choose (m - 1) r : ℝ) * (-1 : ℝ) ^ r * algAreaCurve (iteratedDeriv r h)) +
          ((2 * (k : ℝ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi / k), generalizedWidth k h θ ^ 2) +
          (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even, (Nat.choose m j : ℝ) *
            ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
              algMixedAreaCurve (iteratedDeriv r h)
                (iteratedDeriv r (chernoffShiftOp k (chernoffShiftOp k h)))) -
          (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd, (Nat.choose m j : ℝ) *
            ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
              algMixedAreaCurve (iteratedDeriv r h)
                (iteratedDeriv r (chernoffShiftOp k h))) := by
  by_cases hcirc : ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
      0 < R ∧ ∀ θ, planarSupportCurve h θ = c + R • planarUnitVec θ
  · exact ((higher_chernoff_even_eq_iff hk hm heven hper hcd hconv).mpr hcirc).ge
  · have hsum := hasSum_higher_chernoff hk (by omega : 1 ≤ m) hper hcd
    rw [heven.neg_one_pow, ite_eq_right (Nat.not_odd_iff_even.mpr heven)] at hsum
    have hnn := hsum.nonneg fun n ↦ by
      have hd : 0 ≤ chernoffEig k n - (1 - (n : ℝ) ^ 2) :=
        sub_nonneg.mpr (chernoffEig_ge_one_sub_sq hk n).1; positivity
    rw [show ∑ r ∈ Finset.range m,
          (-1 : ℝ) ^ r * (Nat.choose (m - 1) r : ℝ) * algAreaCurve (iteratedDeriv r h) =
        ∑ r ∈ Finset.range m,
          (Nat.choose (m - 1) r : ℝ) * (-1 : ℝ) ^ r * algAreaCurve (iteratedDeriv r h) from
      Finset.sum_congr rfl fun _ _ ↦ by ring] at hnn
    linarith

/-- Ou--Pan generalized Chernoff inequality (`m = 1`, `2 ≤ k`). -/
theorem ou_pan_chernoff {k : ℕ} (hk : 2 ≤ k) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ 2 h)
    (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) :
    algAreaCurve h ≤ (k : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / k),
      generalizedWidth k h θ * generalizedWidth k h (θ + Real.pi / k) := by
  have h1 := higher_chernoff_odd hk (m := 1) le_rfl odd_one hper hcd hconv
  have hIcc : Finset.Icc (1 : ℕ) (1 - 1) = ∅ := by decide
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_self, Nat.cast_one,
    one_mul, iteratedDeriv_zero, hIcc, Finset.filter_empty, Finset.sum_empty, sub_zero,
    add_zero] at h1; linarith

/-- Circle rigidity for the Ou--Pan generalized Chernoff inequality (`m = 1`, `2 ≤ k`). -/
theorem ou_pan_chernoff_eq_iff {k : ℕ} (hk : 2 ≤ k) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ 2 h)
    (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) :
    algAreaCurve h = (k : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / k),
          generalizedWidth k h θ * generalizedWidth k h (θ + Real.pi / k) ↔
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
        0 < R ∧ ∀ θ, planarSupportCurve h θ = c + R • planarUnitVec θ := by
  have h1 := higher_chernoff_odd_eq_iff hk (m := 1) le_rfl odd_one hper hcd hconv
  have hIcc : Finset.Icc (1 : ℕ) (1 - 1) = ∅ := by decide
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_self, Nat.cast_one,
    one_mul, iteratedDeriv_zero, hIcc, Finset.filter_empty, Finset.sum_empty, sub_zero,
    add_zero] at h1
  rw [← h1]; constructor <;> intro heq <;> linarith

/-- Classical Chernoff inequality (`m = 1`, `k = 2`). -/
theorem classical_chernoff {h : ℝ → ℝ} (hper : Function.Periodic h (2 * Real.pi))
    (hcd : ContDiff ℝ 2 h) (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) :
    algAreaCurve h ≤ (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      generalizedWidth 2 h θ * generalizedWidth 2 h (θ + Real.pi / 2) := by
  simpa only [one_div, Nat.cast_ofNat] using ou_pan_chernoff (k := 2) le_rfl hper hcd hconv

/-- Circle rigidity for the classical Chernoff inequality (`m = 1`, `k = 2`). -/
theorem classical_chernoff_eq_iff {h : ℝ → ℝ} (hper : Function.Periodic h (2 * Real.pi))
    (hcd : ContDiff ℝ 2 h) (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) :
    algAreaCurve h = (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          generalizedWidth 2 h θ * generalizedWidth 2 h (θ + Real.pi / 2) ↔
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
        0 < R ∧ ∀ θ, planarSupportCurve h θ = c + R • planarUnitVec θ := by
  simpa only [one_div, Nat.cast_ofNat] using ou_pan_chernoff_eq_iff (k := 2) le_rfl hper hcd hconv

/-- `ConvexBody` bridge for `higher_chernoff_odd` on `h θ := K.innerSupportFun (planarUnitVec θ)`.
-/
theorem higher_chernoff_odd_of_convexBody {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hodd : Odd m)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hcd : ContDiff ℝ (max m 2) (fun θ ↦ K.innerSupportFun (planarUnitVec θ)))
    (hconv : ∀ θ, 0 < deriv (deriv (fun t ↦ K.innerSupportFun (planarUnitVec t))) θ +
      K.innerSupportFun (planarUnitVec θ)) :
    let h : ℝ → ℝ := fun θ ↦ K.innerSupportFun (planarUnitVec θ)
    0 ≤ -(∑ r ∈ Finset.range m,
            (-1 : ℝ) ^ r * (Nat.choose (m - 1) r : ℝ) * algAreaCurve (iteratedDeriv r h)) +
          ((k : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / k),
            generalizedWidth k h θ * generalizedWidth k h (θ + Real.pi / k)) -
          (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even, (Nat.choose m j : ℝ) *
            ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
              algMixedAreaCurve (iteratedDeriv r h)
                (iteratedDeriv r (chernoffShiftOp k (chernoffShiftOp k h)))) +
          (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd, (Nat.choose m j : ℝ) *
            ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
              algMixedAreaCurve (iteratedDeriv r h)
                (iteratedDeriv r (chernoffShiftOp k h))) :=
  higher_chernoff_odd hk hm hodd (fun _ ↦ by rw [planarUnitVec_add_two_pi]) hcd hconv

/-- `ConvexBody` bridge for `higher_chernoff_even` on `h θ := K.innerSupportFun (planarUnitVec θ)`.
-/
theorem higher_chernoff_even_of_convexBody {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (heven : Even m)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hcd : ContDiff ℝ (max m 2) (fun θ ↦ K.innerSupportFun (planarUnitVec θ)))
    (hconv : ∀ θ, 0 < deriv (deriv (fun t ↦ K.innerSupportFun (planarUnitVec t))) θ +
      K.innerSupportFun (planarUnitVec θ)) :
    let h : ℝ → ℝ := fun θ ↦ K.innerSupportFun (planarUnitVec θ)
    0 ≤ (∑ r ∈ Finset.range m,
            (Nat.choose (m - 1) r : ℝ) * (-1 : ℝ) ^ r * algAreaCurve (iteratedDeriv r h)) +
          ((2 * (k : ℝ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi / k), generalizedWidth k h θ ^ 2) +
          (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even, (Nat.choose m j : ℝ) *
            ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
              algMixedAreaCurve (iteratedDeriv r h)
                (iteratedDeriv r (chernoffShiftOp k (chernoffShiftOp k h)))) -
          (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd, (Nat.choose m j : ℝ) *
            ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
              algMixedAreaCurve (iteratedDeriv r h)
                (iteratedDeriv r (chernoffShiftOp k h))) :=
  higher_chernoff_even hk hm heven (fun _ ↦ by rw [planarUnitVec_add_two_pi]) hcd hconv

/-! ### Section 6: Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Shifted circle support function $h(\theta) = 2 + \cos\theta$ (center `(1, 0)`, radius `2`). -/
noncomputable def shiftedCircleSupport (θ : ℝ) : ℝ := 2 + Real.cos θ

/-- Definitional unfolding of `ConvexBody.shiftedCircleSupport`. -/
theorem shiftedCircleSupport_def (θ : ℝ) : shiftedCircleSupport θ = 2 + Real.cos θ := (rfl)

/-- Equality witness: `shiftedCircleSupport` is a strictly convex shifted circle achieving
equality in `higher_chernoff_odd` for all `2 ≤ k` and odd `1 ≤ m`. -/
theorem shiftedCircleSupport_witness {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hodd : Odd m) :
    IsPlanarSupportFun shiftedCircleSupport ∧ ContDiff ℝ (max m 2) shiftedCircleSupport ∧
      (∀ θ, planarSupportCurve shiftedCircleSupport θ =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0] + (2 : ℝ) • planarUnitVec θ) ∧
      -(∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1) r : ℝ) *
            algAreaCurve (iteratedDeriv r shiftedCircleSupport)) +
          ((k : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / k),
            generalizedWidth k shiftedCircleSupport θ *
              generalizedWidth k shiftedCircleSupport (θ + Real.pi / k)) -
          (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Even, (Nat.choose m j : ℝ) *
            ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
              algMixedAreaCurve (iteratedDeriv r shiftedCircleSupport)
                (iteratedDeriv r (chernoffShiftOp k (chernoffShiftOp k shiftedCircleSupport)))) +
          (∑ j ∈ (Finset.Icc 1 (m - 1)).filter Odd, (Nat.choose m j : ℝ) *
            ∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * (Nat.choose (m - 1 - j) r : ℝ) *
              algMixedAreaCurve (iteratedDeriv r shiftedCircleSupport)
                (iteratedDeriv r (chernoffShiftOp k shiftedCircleSupport))) = 0 := by
  have heq : shiftedCircleSupport = fun θ ↦ 2 + Real.cos θ := funext shiftedCircleSupport_def
  have hper : Function.Periodic shiftedCircleSupport (2 * Real.pi) := fun θ ↦ by
    rw [shiftedCircleSupport_def, shiftedCircleSupport_def, Real.cos_add_two_pi]
  have hcd_inf : ContDiff ℝ ⊤ shiftedCircleSupport := by
    rw [heq]; exact contDiff_const.add Real.contDiff_cos
  have hcd_m : ContDiff ℝ (max m 2) shiftedCircleSupport := hcd_inf.of_le le_top
  have hd1 : deriv shiftedCircleSupport = fun θ ↦ -Real.sin θ := funext fun θ ↦ by
    rw [heq]; exact ((hasDerivAt_const θ (2 : ℝ)).add (Real.hasDerivAt_cos θ)).congr_deriv
      (by ring) |>.deriv
  have hconv : ∀ θ, 0 < deriv (deriv shiftedCircleSupport) θ + shiftedCircleSupport θ := fun θ ↦ by
    have hd2 : deriv (fun t : ℝ ↦ -Real.sin t) θ = -Real.cos θ := (Real.hasDerivAt_sin θ).neg.deriv
    rw [hd1, hd2, shiftedCircleSupport_def]; norm_num
  have hisp : IsPlanarSupportFun shiftedCircleSupport := by
    rw [isPlanarSupportFun_def]
    exact ⟨fun θ ↦ by rw [shiftedCircleSupport_def]; linarith [Real.neg_one_le_cos θ],
      hper, hcd_inf.of_le le_top, hconv⟩
  set c := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hcirc : ∀ θ, planarSupportCurve shiftedCircleSupport θ = c + (2 : ℝ) • planarUnitVec θ :=
    (circle_support_iff c 2).mpr fun θ ↦ by
      rw [shiftedCircleSupport_def]; change 2 + Real.cos θ = 2 + 1 * Real.cos θ + 0 * Real.sin θ
      ring
  exact ⟨hisp, hcd_m, hcirc,
    (higher_chernoff_odd_eq_iff hk hm hodd hper hcd_m hconv).mpr ⟨c, 2, by norm_num, hcirc⟩⟩

/-- Strictly convex non-circular oval support function $h(\theta) = 5 + \cos(2\theta)$. -/
noncomputable def ovalSupport (θ : ℝ) : ℝ := 5 + Real.cos (2 * θ)

/-- Definitional unfolding of `ConvexBody.ovalSupport`. -/
theorem ovalSupport_def (θ : ℝ) : ovalSupport θ = 5 + Real.cos (2 * θ) := (rfl)

/-- Strict non-circular witness for `higher_chernoff_odd` (`k = 2, m = 1`) and
`higher_chernoff_even` (`k = 2, m = 2`) on `ovalSupport`. -/
theorem ovalSupport_strict_witness :
    IsPlanarSupportFun ovalSupport ∧
      algAreaCurve ovalSupport < (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          generalizedWidth 2 ovalSupport θ * generalizedWidth 2 ovalSupport (θ + Real.pi / 2) ∧
      0 < (∑ r ∈ Finset.range 2, (Nat.choose (2 - 1) r : ℝ) * (-1 : ℝ) ^ r *
            algAreaCurve (iteratedDeriv r ovalSupport)) +
          ((2 * (2 : ℝ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi / 2),
            generalizedWidth 2 ovalSupport θ ^ 2) +
          (∑ j ∈ (Finset.Icc 1 (2 - 1)).filter Even, (Nat.choose 2 j : ℝ) *
            ∑ r ∈ Finset.range 2, (-1 : ℝ) ^ r * (Nat.choose (2 - 1 - j) r : ℝ) *
              algMixedAreaCurve (iteratedDeriv r ovalSupport)
                (iteratedDeriv r (chernoffShiftOp 2 (chernoffShiftOp 2 ovalSupport)))) -
          (∑ j ∈ (Finset.Icc 1 (2 - 1)).filter Odd, (Nat.choose 2 j : ℝ) *
            ∑ r ∈ Finset.range 2, (-1 : ℝ) ^ r * (Nat.choose (2 - 1 - j) r : ℝ) *
              algMixedAreaCurve (iteratedDeriv r ovalSupport)
                (iteratedDeriv r (chernoffShiftOp 2 ovalSupport))) := by
  have heq : ovalSupport = fun θ ↦ 5 + Real.cos (2 * θ) := funext ovalSupport_def
  have hper : Function.Periodic ovalSupport (2 * Real.pi) := fun θ ↦ by
    rw [ovalSupport_def, ovalSupport_def,
      show 2 * (θ + 2 * Real.pi) = (2 * θ + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hcd2 : ContDiff ℝ 2 ovalSupport := by
    rw [heq]; exact (contDiff_const.add
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).of_le le_top
  have hd1 : deriv ovalSupport = fun θ ↦ -2 * Real.sin (2 * θ) := funext fun θ ↦ by
    rw [heq]
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
    exact ((hasDerivAt_const θ (5 : ℝ)).add ((Real.hasDerivAt_cos (2 * θ)).comp θ h2)).congr_deriv
      (by ring) |>.deriv
  have hconv : ∀ θ, 0 < deriv (deriv ovalSupport) θ + ovalSupport θ := fun θ ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
    have hd2 : deriv (deriv ovalSupport) θ = -4 * Real.cos (2 * θ) := by
      rw [hd1]; exact (((Real.hasDerivAt_sin (2 * θ)).comp θ h2).const_mul (-2 : ℝ)).congr_deriv
        (by ring) |>.deriv
    rw [hd2, ovalSupport_def]; linarith [Real.cos_le_one (2 * θ)]
  have hisp : IsPlanarSupportFun ovalSupport := by
    rw [isPlanarSupportFun_def]
    exact ⟨fun θ ↦ by rw [ovalSupport_def]; linarith [Real.neg_one_le_cos (2 * θ)],
      hper, hcd2, hconv⟩
  have hncirc : ¬ (∃ (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ),
      0 < R ∧ ∀ θ, planarSupportCurve ovalSupport θ = c + R • planarUnitVec θ) := by
    rintro ⟨c, R, -, hcirc⟩; have hval := (circle_support_iff c R).mp hcirc
    have h0 : 6 = R + c 0 := by
      have := hval 0; rw [ovalSupport_def, mul_zero, Real.cos_zero, Real.sin_zero] at this; linarith
    have hπ : 6 = R - c 0 := by
      have := hval Real.pi
      rw [ovalSupport_def, Real.cos_two_pi, Real.cos_pi, Real.sin_pi] at this; linarith
    have hπ2 : 4 = R + c 1 := by
      have := hval (Real.pi / 2); rw [ovalSupport_def, show 2 * (Real.pi / 2) = Real.pi by ring,
        Real.cos_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at this; linarith
    have h3π2 : 4 = R - c 1 := by
      have := hval (3 * Real.pi / 2)
      rw [ovalSupport_def, show 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_pi, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at this
      linarith
    linarith
  refine ⟨hisp,
    lt_of_le_of_ne (classical_chernoff hper hcd2 hconv)
      (fun heq ↦ hncirc ((classical_chernoff_eq_iff hper hcd2 hconv).mp heq)),
    lt_of_le_of_ne
      (higher_chernoff_even (k := 2) (m := 2) le_rfl le_rfl (by decide) hper hcd2 hconv)
      (fun heq ↦ hncirc ((higher_chernoff_even_eq_iff (k := 2) (m := 2) le_rfl le_rfl (by decide)
        hper hcd2 hconv).mp heq.symm))⟩

end Papers.arxiv_2111_13352.ConvexBody
