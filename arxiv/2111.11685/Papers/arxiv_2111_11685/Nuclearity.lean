module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyam Swarup Mondal, "Boundedness and
   Nuclearity of pseudo-differential operators on Homogeneous Trees", arXiv:2111.11685,
   https://arxiv.org/abs/2111.11685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11685.Defs
public import PaperLib.Analysis.OperatorIdeal.LpNuclearKernel
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.SequenceSpace

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Lp.Basis

/-!
# Characterization of Nuclear Pseudo-Differential Operators on Homogeneous Trees

Formalizes Section 5.0 of Shyam Swarup Mondal, *Boundedness and Nuclearity of
pseudo-differential operators on Homogeneous Trees* (`arXiv:2111.11685v1`, lines 498–711):

* Delgado's integral kernel characterization and diagonal trace formula for nuclear operators
  between $L^p$ spaces on $\sigma$-finite measure spaces and on sequence spaces $\ell^p$,
  repairing the $L^{p_1}$ exponent typo at line 523 to $L^{p_1'}$ (`theorem_delgado_nuclear_kernel`,
  `theorem_delgado_nuclear_trace`, `theorem_delgado_nuclear_kernel_lp`,
  `theorem_delgado_nuclear_trace_lp`).
* Symbolic characterization of nuclear pseudo-differential operators
  $T_\sigma : \ell^{p_1}(\mathfrak{X}) \to \ell^{p_2}(\mathfrak{X})$ for $2 \le p_1 < \infty$,
  $1 \le p_2 \le \infty$ via Plancherel–Helgason expansion in $L^2(\Omega \times \mathbb{R},
  \nu_o \otimes \mu)$ (`theorem_nuclear_symbol_expansion`), together with the converse for all
  $1 \le p_1 < \infty$, $1 \le p_2 \le \infty$ when the factors lie in
  $\ell^{p_1'}(\mathfrak{X}) \cap \ell^2(\mathfrak{X})$ (`theorem_nuclear_of_symbol_series`).
* Kernel matrix expansion characterization of nuclear pseudo-differential operators for all
  $1 \le p_1 < \infty$, $1 \le p_2 \le \infty$ (`theorem_nuclear_iff_kernel_expansion`).
* Symbolic trace formula and $\ell^1(\mathfrak{X})$ integrability of the diagonal symbol average
  for nuclear pseudo-differential operators on $\ell^p(\mathfrak{X})$, $1 \le p < \infty$
  (`corollary_nuclear_trace_symbol`).

## Source correspondence

* Section 5 (`sec5`, lines 520–536): `theorem_delgado_nuclear_kernel`,
  `theorem_delgado_nuclear_kernel_lp`.
* Section 5 (`sec5`, lines 541–560): `theorem_delgado_nuclear_trace`,
  `theorem_delgado_nuclear_trace_lp`.
* Section 5 (`sec5`, lines 564–635): `theorem_nuclear_symbol_expansion`,
  `theorem_nuclear_of_symbol_series`.
* Section 5 (`sec5`, lines 645–680): `theorem_nuclear_iff_kernel_expansion`.
* Section 5 (`sec5`, lines 683–710): `corollary_nuclear_trace_symbol`.

## Formalization Notes

* At `main.tex:523`, the factor sequence $\{g_n\}_{n=1}^\infty$ is printed in
  $L^{p_1}(X_1, \mu_1)$ instead of the dual space $L^{p_1'}(X_1, \mu_1)$ (cf. lines 534, 543,
  565); `theorem_delgado_nuclear_kernel` states the corrected $L^{p_1'}$ space.
* At `main.tex:564–635`, the Helgason-transform series representation of the
  symbol requires $2 \le p_1 < \infty$ (so $1 < p_1' \le 2$ and $\ell^{p_1'}(\mathfrak{X}) \subseteq
  \ell^2(\mathfrak{X})$) and holds in $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ (and
  almost everywhere), rather than pointwise everywhere for all $1 \le p_1 < \infty$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2111_11685

/-! ### Sequence Space Inclusion $\ell^r(V) \hookrightarrow \ell^2(V)$ for $1 \le r \le 2$ -/

/-- Any element of $\ell^r(V)$ ($1 \le r \le 2$) belongs to $\ell^2(V)$. -/
theorem memℓp_two_of_le_two {V : Type*} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : r ≤ 2) (u : lp (fun _ : V ↦ ℂ) r) :
    Memℓp (u : V → ℂ) 2 := by
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_top : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hr
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hr_le2 : r.toReal ≤ 2 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [← h2]
    exact (ENNReal.toReal_le_toReal hr_top ENNReal.ofNat_ne_top).2 hr
  have h2_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hu_r : Summable fun y : V ↦ ‖u y‖ ^ r.toReal :=
    (memℓp_gen_iff hr_pos).1 (lp.memℓp u)
  by_cases hu0 : u = 0
  · subst hu0
    exact zero_memℓp
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hpt : ∀ y : V, ‖u y‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖u‖ ^ (2 - r.toReal) * ‖u y‖ ^ r.toReal := by
      intro y
      have hy_le : ‖u y‖ ≤ ‖u‖ := lp.norm_apply_le_norm hr0 u y
      by_cases hy0 : ‖u y‖ = 0
      · simp [hy0, Real.zero_rpow hr_pos.ne']
      · have hy_pos : 0 < ‖u y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
        have ht_le : ‖u y‖ / ‖u‖ ≤ 1 := (div_le_one hnorm_pos).2 hy_le
        have hrpow_le : (‖u y‖ / ‖u‖) ^ (2 : ℝ) ≤ (‖u y‖ / ‖u‖) ^ r.toReal :=
          Real.rpow_le_rpow_of_exponent_ge (div_pos hy_pos hnorm_pos) ht_le hr_le2
        rw [Real.div_rpow hy_pos.le hnorm_pos.le, Real.div_rpow hy_pos.le hnorm_pos.le,
          div_le_div_iff₀ (Real.rpow_pos_of_pos hnorm_pos _)
            (Real.rpow_pos_of_pos hnorm_pos _)] at hrpow_le
        calc ‖u y‖ ^ (2 : ℝ≥0∞).toReal
            = ‖u y‖ ^ (2 : ℝ) := by norm_num
          _ ≤ ‖u y‖ ^ (2 : ℝ) * ‖u‖ ^ r.toReal * (‖u‖ ^ r.toReal)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hnorm_pos _).ne', mul_one]
          _ ≤ ‖u y‖ ^ r.toReal * ‖u‖ ^ (2 : ℝ) * (‖u‖ ^ r.toReal)⁻¹ := by
              gcongr
          _ = ‖u‖ ^ (2 - r.toReal) * ‖u y‖ ^ r.toReal := by
              rw [Real.rpow_sub hnorm_pos, div_eq_mul_inv]
              ring
    have hu_2 : Summable fun y : V ↦ ‖u y‖ ^ (2 : ℝ≥0∞).toReal :=
      Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hpt
        (hu_r.mul_left _)
    exact (memℓp_gen_iff h2_pos).2 hu_2

/-- Canonical contractive inclusion $\ell^r(V) \hookrightarrow \ell^2(V)$ for $1 \le r \le 2$. -/
@[expose] def lpOfLeTwo {V : Type*} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≤ 2)
    (u : lp (fun _ : V ↦ ℂ) r) : lp (fun _ : V ↦ ℂ) 2 :=
  ⟨(u : V → ℂ), memℓp_two_of_le_two hr u⟩

@[simp]
theorem lpOfLeTwo_apply {V : Type*} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≤ 2)
    (u : lp (fun _ : V ↦ ℂ) r) (y : V) :
    lpOfLeTwo hr u y = u y := rfl

/-- The inclusion $\ell^r(V) \hookrightarrow \ell^2(V)$ ($1 \le r \le 2$) is norm-nonincreasing:
$\|u\|_{\ell^2} \le \|u\|_{\ell^r}$. -/
theorem norm_lpOfLeTwo_le {V : Type*} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≤ 2)
    (u : lp (fun _ : V ↦ ℂ) r) :
    ‖lpOfLeTwo hr u‖ ≤ ‖u‖ := by
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_top : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hr
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hr_le2 : r.toReal ≤ 2 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [← h2]
    exact (ENNReal.toReal_le_toReal hr_top ENNReal.ofNat_ne_top).2 hr
  have h2_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  by_cases hu0 : u = 0
  · subst hu0
    have hzero : lpOfLeTwo hr (0 : lp (fun _ : V ↦ ℂ) r) = 0 := by ext y; simp
    simp [hzero]
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hu_r : Summable fun y : V ↦ ‖u y‖ ^ r.toReal := (memℓp_gen_iff hr_pos).1 (lp.memℓp u)
    have hu_2 : Summable fun y : V ↦ ‖u y‖ ^ (2 : ℝ≥0∞).toReal :=
      (memℓp_gen_iff h2_pos).1 (lp.memℓp (lpOfLeTwo hr u))
    have hpt : ∀ y : V, ‖u y‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖u‖ ^ (2 - r.toReal) * ‖u y‖ ^ r.toReal := by
      intro y
      have hy_le : ‖u y‖ ≤ ‖u‖ := lp.norm_apply_le_norm hr0 u y
      by_cases hy0 : ‖u y‖ = 0
      · simp [hy0, Real.zero_rpow hr_pos.ne']
      · have hy_pos : 0 < ‖u y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
        have hrpow_le : (‖u y‖ / ‖u‖) ^ (2 : ℝ) ≤ (‖u y‖ / ‖u‖) ^ r.toReal :=
          Real.rpow_le_rpow_of_exponent_ge (div_pos hy_pos hnorm_pos)
            ((div_le_one hnorm_pos).2 hy_le) hr_le2
        rw [Real.div_rpow hy_pos.le hnorm_pos.le, Real.div_rpow hy_pos.le hnorm_pos.le,
          div_le_div_iff₀ (Real.rpow_pos_of_pos hnorm_pos _)
            (Real.rpow_pos_of_pos hnorm_pos _)] at hrpow_le
        calc ‖u y‖ ^ (2 : ℝ≥0∞).toReal
            = ‖u y‖ ^ (2 : ℝ) := by norm_num
          _ ≤ ‖u y‖ ^ (2 : ℝ) * ‖u‖ ^ r.toReal * (‖u‖ ^ r.toReal)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hnorm_pos _).ne', mul_one]
          _ ≤ ‖u y‖ ^ r.toReal * ‖u‖ ^ (2 : ℝ) * (‖u‖ ^ r.toReal)⁻¹ := by gcongr
          _ = ‖u‖ ^ (2 - r.toReal) * ‖u y‖ ^ r.toReal := by
              rw [Real.rpow_sub hnorm_pos, div_eq_mul_inv]; ring
    have hsum_le : ∑' y : V, ‖lpOfLeTwo hr u y‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖u‖ ^ (2 : ℝ) := by
      calc ∑' y : V, ‖lpOfLeTwo hr u y‖ ^ (2 : ℝ≥0∞).toReal
          = ∑' y : V, ‖u y‖ ^ (2 : ℝ≥0∞).toReal := rfl
        _ ≤ ∑' y : V, ‖u‖ ^ (2 - r.toReal) * ‖u y‖ ^ r.toReal :=
            hu_2.tsum_le_tsum hpt (hu_r.mul_left _)
        _ = ‖u‖ ^ (2 - r.toReal) * ∑' y : V, ‖u y‖ ^ r.toReal := tsum_mul_left
        _ = ‖u‖ ^ (2 - r.toReal) * ‖u‖ ^ r.toReal := by
            have hn := lp.norm_eq_tsum_rpow hr_pos u
            have hpow := congrArg (fun t : ℝ ↦ t ^ r.toReal) hn
            rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
              one_div_mul_cancel hr_pos.ne', Real.rpow_one] at hpow
            rw [← hpow]
        _ = ‖u‖ ^ (2 : ℝ) := by
            rw [← Real.rpow_add hnorm_pos, sub_add_cancel]
    have h2_norm := lp.norm_eq_tsum_rpow h2_pos (lpOfLeTwo hr u)
    rw [h2_norm]
    calc (∑' y : V, ‖lpOfLeTwo hr u y‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)
        ≤ (‖u‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ≥0∞).toReal) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_le
            (by positivity)
      _ = ‖u‖ := by
          have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
          rw [h2, ← Real.rpow_mul (norm_nonneg _)]
          norm_num

/-- If $2 \le p$ and $1/p + 1/q = 1$ in $[1, \infty]$, then $q \le 2$. -/
theorem holderConjugate_le_two_of_two_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : q.HolderConjugate p] (hp : 2 ≤ p) : q ≤ 2 := by
  by_cases hp_top : p = ∞
  · subst hp_top
    have hq1 : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
    rw [hq1]
    norm_num
  · have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hq_top : q ≠ ∞ := by
      intro hq_inf
      subst hq_inf
      have hp1 : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
      rw [hp1] at hp
      norm_num at hp
    have hp_gt1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
    have hp_one : 1 < p.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp_gt1
    have hp_ge2 : 2 ≤ p.toReal := by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [← h2]
      exact (ENNReal.toReal_le_toReal ENNReal.ofNat_ne_top hp_top).2 hp
    have hinv := (hpq.symm.toReal hp_one).inv_add_inv_eq_one
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hp_pos : 0 < p.toReal := by linarith
    have hq_le2 : q.toReal ≤ 2 := by
      have h1 : q.toReal⁻¹ = 1 - p.toReal⁻¹ := by linarith
      have h2 : p.toReal⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp_ge2
      have h3 : (2 : ℝ)⁻¹ ≤ q.toReal⁻¹ := by linarith
      have h4 := inv_anti₀ (by norm_num : (0 : ℝ) < 2⁻¹) h3
      simpa using h4
    rw [← ENNReal.ofReal_toReal hq_top, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hq_le2

/-! ### Phase-Space $L^2$ Representation of the Modulated Symbol -/

/-- When `conjugateSymbolKernel T o q σ x` belongs to $L^2(\Omega \times \mathbb{R},
\nu_o \otimes \mu)$, the modulated symbol $p \mapsto q^{(\frac{1}{2} - i s) h_\omega(x)}
\sigma(x, \omega, s)$ also belongs to $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$. -/
theorem memLp_helgasonKernel_mul_symbol {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (σ : V → T.TreeBoundary × ℝ → ℂ) (x : V)
    (hb : MemLp (conjugateSymbolKernel T o q σ x) 2 (treePhaseMeasure T q o)) :
    MemLp (fun p ↦ T.helgasonKernel q o x p * σ x p) 2 (treePhaseMeasure T q o) := by
  have hcongr : (fun p ↦ T.helgasonKernel q o x p * σ x p) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ conjugateSymbolKernel T o q σ x := by
    ext p
    dsimp only [Function.comp_def]
    rw [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, conjugateSymbolKernel_def,
      map_mul, starRingEnd_self_apply, helgasonConjKernel_def, T.helgasonKernel_def, mul_comm]
    congr 1
    by_cases hh : T.treeBusemann o p.1 x = 0
    · simp [hh]
    · have hh_ne : (T.treeBusemann o p.1 x : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hh
      by_cases hq_zero : q = 0
      · subst hq_zero
        have hne1 : ((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ)) ≠ 0 := by
          refine mul_ne_zero (fun h0 ↦ ?_) hh_ne
          have hre := congrArg Complex.re h0
          simp at hre
        have hne2 : ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ)) ≠ 0 := by
          refine mul_ne_zero (fun h0 ↦ ?_) hh_ne
          have hre := congrArg Complex.re h0
          simp at hre
        rw [Nat.cast_zero, Complex.zero_cpow hne1, Complex.zero_cpow hne2, map_zero]
      · have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_zero
        rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_conj]
        congr 1
        have hlog : starRingEnd ℂ (Complex.log (q : ℂ)) = Complex.log (q : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg q),
            Complex.conj_ofReal]
        have hint : starRingEnd ℂ ((T.treeBusemann o p.1 x : ℤ) : ℂ) =
            (T.treeBusemann o p.1 x : ℂ) := by
          rw [← Complex.ofReal_intCast, Complex.conj_ofReal]
        simp only [map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_I,
          Complex.conj_ofReal, hlog, hint]
        ring
  rw [hcongr]
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hb

/-- The element of $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ representing
$p \mapsto q^{(\frac{1}{2} - i s) h_\omega(x)} \sigma(x, \omega, s)$. -/
def symbolModulatedLp {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (σ : V → T.TreeBoundary × ℝ → ℂ)
    (hσ_mem : ∀ x, MemLp (conjugateSymbolKernel T o q σ x) 2 (treePhaseMeasure T q o))
    (x : V) : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) :=
  (memLp_helgasonKernel_mul_symbol T o q σ x (hσ_mem x)).toLp
    (fun p ↦ T.helgasonKernel q o x p * σ x p)

theorem symbolModulatedLp_coeFn_ae {V : Type*} (T : SimpleGraph V) (o : V) (q : ℕ)
    (σ : V → T.TreeBoundary × ℝ → ℂ)
    (hσ_mem : ∀ x, MemLp (conjugateSymbolKernel T o q σ x) 2 (treePhaseMeasure T q o))
    (x : V) :
    ((symbolModulatedLp T o q σ hσ_mem x : T.TreeBoundary × ℝ → ℂ) =ᵐ[treePhaseMeasure T q o]
      fun p ↦ T.helgasonKernel q o x p * σ x p) :=
  (memLp_helgasonKernel_mul_symbol T o q σ x (hσ_mem x)).coeFn_toLp

/-- When `conjugateSymbolKernel T o q σ x` is in $L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$
on a $(q + 1)$-regular homogeneous tree ($q \ge 2$), the symbol $\sigma(x, \cdot)$ is integrable
against $\nu_o \otimes \mu$. -/
theorem integrable_symbol_of_memLp_conjugateSymbolKernel {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {σ : V → T.TreeBoundary × ℝ → ℂ} {x : V}
    (hb : MemLp (conjugateSymbolKernel T o q σ x) 2 (treePhaseMeasure T q o)) :
    Integrable (σ x) (treePhaseMeasure T q o) := by
  have hprob : IsProbabilityMeasure (treePhaseMeasure T q o) :=
    isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  have hmul_int : Integrable (fun p ↦ T.helgasonKernel q o x p * σ x p)
      (treePhaseMeasure T q o) :=
    (memLp_helgasonKernel_mul_symbol T o q σ x hb).integrable one_le_two
  let invK : T.TreeBoundary × ℝ → ℂ := fun p ↦
    (q : ℂ) ^ (-((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ)))
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hσ_eq : σ x = fun p ↦ invK p * (T.helgasonKernel q o x p * σ x p) := by
    ext p
    dsimp only [invK]
    rw [T.helgasonKernel_def, ← mul_assoc, ← Complex.cpow_add _ _ hq0, neg_add_cancel,
      Complex.cpow_zero, one_mul]
  have hinvK_meas : Measurable invK := by
    have heq : invK = fun p ↦ (T.helgasonKernel q o x p)⁻¹ := by
      ext p
      dsimp only [invK]
      rw [T.helgasonKernel_def, Complex.cpow_neg]
    rw [heq]
    exact (T.measurable_helgasonKernel hTree q o x).inv
  have hinvK_bd : ∀ᵐ p ∂(treePhaseMeasure T q o),
      ‖invK p‖ ≤ (q : ℝ) ^ ((T.dist o x : ℝ) / 2) := by
    refine ae_of_all _ fun p ↦ ?_
    dsimp only [invK]
    rw [Complex.cpow_def_of_ne_zero hq0, Complex.norm_exp, Real.rpow_def_of_pos hq_pos]
    refine Real.exp_le_exp.2 ?_
    have hre : (Complex.log (q : ℂ) *
        -((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ))).re =
        Real.log q * (-(T.treeBusemann o p.1 x : ℝ) / 2) := by
      have hlog : Complex.log (q : ℂ) = (Real.log q : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hq_pos.le]
      rw [hlog, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have h1 : -((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ)) =
          ((-(T.treeBusemann o p.1 x : ℝ) / 2 : ℝ) : ℂ) +
            ((p.2 * (T.treeBusemann o p.1 x : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg hq_ge1)
    have hbus := T.abs_treeBusemann_le o p.1 x
    have hbus_real : -(T.treeBusemann o p.1 x : ℝ) ≤ (T.dist o x : ℝ) := by
      have h1 : |(T.treeBusemann o p.1 x : ℝ)| ≤ (T.dist o x : ℝ) := by exact_mod_cast hbus
      linarith [neg_abs_le (T.treeBusemann o p.1 x : ℝ), h1]
    linarith [hbus_real]
  rw [hσ_eq]
  exact hmul_int.bdd_mul hinvK_meas.aestronglyMeasurable hinvK_bd

/-! ### Theorem 5.1: Delgado's Kernel Characterization and Trace Formula -/

private theorem integrable_tsum_of_enorm_tsum_ne_top_aux {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℂ} (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (hsum : ∑' n, ∫⁻ x, ‖F n x‖ₑ ∂μ ≠ ⊤) :
    Integrable (fun x ↦ ∑' n, F n x) μ := by
  refine ⟨AEStronglyMeasurable.tsum hF, ?_⟩
  have hle : ∫⁻ x, ‖∑' n, F n x‖ₑ ∂μ ≤ ∫⁻ x, ∑' n, ‖F n x‖ₑ ∂μ :=
    lintegral_mono fun x ↦ eNorm_tsum_le_tsum_eNorm
  rw [lintegral_tsum fun n ↦ (hF n).eNorm] at hle
  exact lt_of_le_of_lt hle (lt_top_iff_ne_top.2 hsum)

private theorem integrable_lpMul_and_enorm_le_aux {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (u : MeasureTheory.Lp ℂ q μ) (v : MeasureTheory.Lp ℂ p μ) :
    Integrable (fun x ↦ u x * v x) μ ∧ ∫⁻ x, ‖u x * v x‖ₑ ∂μ ≤ ‖u‖ₑ * ‖v‖ₑ := by
  have hcongr : (fun x ↦ ((u • v : MeasureTheory.Lp ℂ 1 μ) : α → ℂ) x) =ᵐ[μ]
      fun x ↦ u x * v x := by
    filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := 1) u v] with x hx
    rw [hx]
    rfl
  refine ⟨(memLp_one_iff_integrable.1
    (MeasureTheory.Lp.memLp (u • v : MeasureTheory.Lp ℂ 1 μ))).congr hcongr, ?_⟩
  have h1 : ∫⁻ x, ‖u x * v x‖ₑ ∂μ = ‖(u • v : MeasureTheory.Lp ℂ 1 μ)‖ₑ := by
    have hnorm : ‖(u • v : MeasureTheory.Lp ℂ 1 μ)‖ₑ =
        ∫⁻ x, ‖(u • v : MeasureTheory.Lp ℂ 1 μ) x‖ₑ ∂μ := by
      rw [← ofReal_norm, MeasureTheory.Lp.norm_def,
        ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top _),
        eLpNorm_one_eq_lintegral_eNorm (MeasureTheory.Lp.aestronglyMeasurable _)]
    rw [hnorm]
    refine lintegral_congr_ae ?_
    filter_upwards [hcongr] with x hx
    rw [hx]
  rw [h1, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (MeasureTheory.Lp.norm_smul_le (r := 1) u v)

private theorem integral_dual_eq_of_kernel_rep {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p'.HolderConjugate p]
    (hp : p ≠ ∞) (T S : MeasureTheory.Lp ℂ p μ →L[ℂ] MeasureTheory.Lp ℂ p μ)
    {K : X × X → ℂ} {g : ℕ → MeasureTheory.Lp ℂ p' μ} {h : ℕ → MeasureTheory.Lp ℂ p μ}
    (hgh : Summable fun n ↦ ‖g n‖ * ‖h n‖)
    (hK : K =ᵐ[μ.prod μ] fun z ↦ ∑' n, h n z.1 * g n z.2)
    (hT : ∀ f : MeasureTheory.Lp ℂ p μ,
      (T f : X → ℂ) =ᵐ[μ] fun x ↦ ∫ y, K (x, y) * f y ∂μ)
    (hS_sum : ∀ f : MeasureTheory.Lp ℂ p μ,
      HasSum (fun n ↦ (MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ p' p hp (g n) f) • h n)
        (S f)) :
    T = S := by
  ext1 f
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun Φ ↦ ?_
  let ψ : MeasureTheory.Lp ℂ p' μ :=
    (MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ p' p hp).symm Φ
  have hΦ : Φ = MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ p' p hp ψ :=
    ((MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ p' p hp).apply_symm_apply Φ).symm
  rw [hΦ]
  have hS_pair : HasSum
      (fun n ↦ (∫ y, g n y * f y ∂μ) * (∫ x, ψ x * h n x ∂μ))
      (MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ p' p hp ψ (S f)) := by
    have h1 := (hS_sum f).map (MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ p' p hp ψ)
      (ContinuousLinearMap.continuous _)
    simpa only [Function.comp_def, map_smul, smul_eq_mul,
      MeasureTheory.Lp.dualEquivOfHolderConjugate_apply] using h1
  let F : ℕ → X × X → ℂ := fun n z ↦ (ψ z.1 * h n z.1) * (g n z.2 * f z.2)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (μ.prod μ) := fun n ↦
    ((MeasureTheory.Lp.aestronglyMeasurable ψ).comp_fst.mul
      (MeasureTheory.Lp.aestronglyMeasurable (h n)).comp_fst).mul
    ((MeasureTheory.Lp.aestronglyMeasurable (g n)).comp_snd.mul
      (MeasureTheory.Lp.aestronglyMeasurable f).comp_snd)
  have hF_lint : ∀ n : ℕ,
      ∫⁻ z : X × X, ‖F n z‖ₑ ∂(μ.prod μ) ≤ (‖ψ‖ₑ * ‖f‖ₑ) * (‖g n‖ₑ * ‖h n‖ₑ) := by
    intro n
    have hprod : (fun z : X × X ↦ ‖F n z‖ₑ) =
        fun z ↦ ‖ψ z.1 * h n z.1‖ₑ * ‖g n z.2 * f z.2‖ₑ := funext fun z ↦ eNorm_mul _ _
    have ha1 : AEMeasurable (fun x : X ↦ ‖ψ x * h n x‖ₑ) μ :=
      ((MeasureTheory.Lp.aestronglyMeasurable ψ).mul
        (MeasureTheory.Lp.aestronglyMeasurable (h n))).eNorm
    have ha2 : AEMeasurable (fun y : X ↦ ‖g n y * f y‖ₑ) μ :=
      ((MeasureTheory.Lp.aestronglyMeasurable (g n)).mul
        (MeasureTheory.Lp.aestronglyMeasurable f)).eNorm
    rw [hprod, lintegral_prod_mul ha1 ha2]
    calc (∫⁻ x, ‖ψ x * h n x‖ₑ ∂μ) * (∫⁻ y, ‖g n y * f y‖ₑ ∂μ)
        ≤ (‖ψ‖ₑ * ‖h n‖ₑ) * (‖g n‖ₑ * ‖f‖ₑ) :=
          mul_le_mul' (integrable_lpMul_and_enorm_le_aux ψ (h n)).2
            (integrable_lpMul_and_enorm_le_aux (g n) f).2
      _ = (‖ψ‖ₑ * ‖f‖ₑ) * (‖g n‖ₑ * ‖h n‖ₑ) := by ring
  have hsum_lint : ∑' n, ∫⁻ z : X × X, ‖F n z‖ₑ ∂(μ.prod μ) ≠ ⊤ := by
    have heq : (fun n ↦ ‖g n‖ₑ * ‖h n‖ₑ) = fun n ↦ ENNReal.ofReal (‖g n‖ * ‖h n‖) := by
      ext n
      rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
    have htsum_ne : ∑' n, ‖g n‖ₑ * ‖h n‖ₑ ≠ ⊤ := by
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hgh]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hF_lint)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) htsum_ne
  have hF_int_sum := integrable_tsum_of_enorm_tsum_ne_top_aux hF_meas hsum_lint
  have hF_tsum := integral_tsum hF_meas hsum_lint
  have hF_term : ∀ n : ℕ,
      ∫ z : X × X, F n z ∂(μ.prod μ) = (∫ y, g n y * f y ∂μ) * (∫ x, ψ x * h n x ∂μ) := by
    intro n
    have h1 := integral_prod_mul (μ := μ) (ν := μ)
      (fun x ↦ ψ x * h n x) (fun y ↦ g n y * f y)
    rw [h1, mul_comm]
  have hae_K : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Summable fun n ↦ h n x * g n y :=
    Measure.ae_ae_of_ae_prod
      (MeasureTheory.Lp.ae_summable_kernel_of_summable_norm_mul (p₁ := p) (p₂ := p) (p₁' := p') hgh)
  have hprod_eq : ∫ z : X × X, ∑' n, F n z ∂(μ.prod μ) =
      MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ p' p hp ψ (T f) := by
    rw [integral_prod _ hF_int_sum, MeasureTheory.Lp.dualEquivOfHolderConjugate_apply]
    refine integral_congr_ae ?_
    filter_upwards [hT f, Measure.ae_ae_of_ae_prod hK, hae_K] with x hxT hxK hxsum
    rw [hxT, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hxK, hxsum] with y hyK hysum
    rw [hyK]
    have h1 : HasSum (fun n ↦ F n (x, y)) (ψ x * ((∑' n, h n x * g n y) * f y)) := by
      have h2 := (hysum.hasSum.mul_right (f y)).mul_left (ψ x)
      simpa only [F, mul_assoc] using h2
    exact h1.tsum_eq
  rw [← hS_pair.tsum_eq, ← hprod_eq, hF_tsum]
  exact tsum_congr hF_term

private theorem exists_clm_of_summable_lp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p'.HolderConjugate p]
    (hp : p ≠ ∞) {g : ℕ → MeasureTheory.Lp ℂ p' μ} {h : ℕ → MeasureTheory.Lp ℂ p μ}
    (hgh : Summable fun n ↦ ‖g n‖ * ‖h n‖) :
    ∃ S : MeasureTheory.Lp ℂ p μ →L[ℂ] MeasureTheory.Lp ℂ p μ,
      ∀ f : MeasureTheory.Lp ℂ p μ,
        HasSum (fun n ↦ (MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ p' p hp (g n) f) • h n)
          (S f) := by
  let φ : ℕ → StrongDual ℂ (MeasureTheory.Lp ℂ p μ) :=
    fun n ↦ MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ μ p' p hp (g n)
  have hφh : Summable fun n ↦ ‖φ n‖ * ‖h n‖ := by
    simpa only [φ, LinearIsometryEquiv.norm_map] using hgh
  have hnorm_sum : Summable fun n ↦ ‖TauCeti.NuclearOperator.smulRight (φ n) (h n)‖ := by
    simpa only [TauCeti.NuclearOperator.norm_smulRight] using hφh
  have hU := (Summable.of_norm hnorm_sum).hasSum
  let U := ∑' n, TauCeti.NuclearOperator.smulRight (φ n) (h n)
  let S : MeasureTheory.Lp ℂ p μ →L[ℂ] MeasureTheory.Lp ℂ p μ := U.toContinuousLinearMap
  have hU_clm : HasSum (fun n ↦ (φ n).smulRight (h n)) S := by
    have h1 := hU.map (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
      (TauCeti.nuclearGauge ℂ (MeasureTheory.Lp ℂ p μ) (MeasureTheory.Lp ℂ p μ)))
      (ContinuousLinearMap.continuous _)
    simpa only [Function.comp_def, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
      TauCeti.NuclearOperator.toContinuousLinearMap_smulRight] using h1
  refine ⟨S, fun f ↦ ?_⟩
  exact hU_clm.map (ContinuousLinearMap.apply ℂ (MeasureTheory.Lp ℂ p μ) f)
    (ContinuousLinearMap.continuous _)

/-- Delgado's integral kernel characterization of nuclear operators between $L^{p_1}(X_1, \mu_1)$
and $L^{p_2}(X_2, \mu_2)$ on $\sigma$-finite measure spaces ($1 \le p_1 < \infty$,
$1 \le p_2 \le \infty$, $1/p_1 + 1/p_1' = 1$). -/
theorem theorem_delgado_nuclear_kernel {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] {p₁ p₂ p₁' : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')] [p₁'.HolderConjugate p₁]
    (hp₁ : p₁ ≠ ∞)
    (T : MeasureTheory.Lp ℂ p₁ μ₁ →L[ℂ] MeasureTheory.Lp ℂ p₂ μ₂) :
    T ∈ TauCeti.nuclearOperators ℂ (MeasureTheory.Lp ℂ p₁ μ₁)
      (MeasureTheory.Lp ℂ p₂ μ₂) ↔
      ∃ (K : X₂ × X₁ → ℂ) (g : ℕ → MeasureTheory.Lp ℂ p₁' μ₁)
        (h : ℕ → MeasureTheory.Lp ℂ p₂ μ₂),
        StronglyMeasurable K ∧
        Summable (fun n ↦ ‖g n‖ * ‖h n‖) ∧
        (K =ᵐ[μ₂.prod μ₁] fun z ↦ ∑' n, h n z.1 * g n z.2) ∧
        ∀ f : MeasureTheory.Lp ℂ p₁ μ₁,
          (∀ᵐ x ∂μ₂, Integrable (fun y ↦ K (x, y) * f y) μ₁) ∧
          ((T f : X₂ → ℂ) =ᵐ[μ₂] fun x ↦ ∫ y, K (x, y) * f y ∂μ₁) :=
  MeasureTheory.Lp.mem_nuclearOperators_iff_exists_kernel (p₁' := p₁') hp₁ T

/-- Diagonal integral trace formula for nuclear operators $T : L^p(X, \mu) \to L^p(X, \mu)$ on a
$\sigma$-finite measure space ($1 \le p < \infty$, $1/p + 1/p' = 1$): if $T$ is represented by
$K(x, y) = \sum_{n=0}^\infty h_n(x) g_n(y)$ a.e. on $X \times X$ with $\sum_{n=0}^\infty
\|g_n\|_{L^{p'}} \|h_n\|_{L^p} < \infty$, then $\mathrm{tr}(T) = \int_X \sum_{n=0}^\infty
h_n(x) g_n(x)\, d\mu(x)$. Writing the integrand via the factor series $\sum_n h_n(x) g_n(x)$
avoids ambiguity from the $\mu \otimes \mu$-null diagonal $\{x = y\}$ when $\mu$ has no atoms. -/
theorem theorem_delgado_nuclear_trace {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p'.HolderConjugate p]
    (hp : p ≠ ∞) (T : MeasureTheory.Lp ℂ p μ →L[ℂ] MeasureTheory.Lp ℂ p μ)
    {K : X × X → ℂ} {g : ℕ → MeasureTheory.Lp ℂ p' μ} {h : ℕ → MeasureTheory.Lp ℂ p μ}
    (hgh : Summable fun n ↦ ‖g n‖ * ‖h n‖)
    (hK : K =ᵐ[μ.prod μ] fun z ↦ ∑' n, h n z.1 * g n z.2)
    (hT : ∀ f : MeasureTheory.Lp ℂ p μ,
      (T f : X → ℂ) =ᵐ[μ] fun x ↦ ∫ y, K (x, y) * f y ∂μ) :
    (∀ᵐ x ∂μ, Summable fun n ↦ h n x * g n x) ∧
      Integrable (fun x ↦ ∑' n, h n x * g n x) μ ∧
      NormedSpace.nuclearTrace ℂ
        ((MeasureTheory.Lp.hasMetricApproximationProperty ℂ p hp
          μ).hasBoundedApproximationProperty.hasApproximationProperty)
        T = ∫ x, ∑' n, h n x * g n x ∂μ := by
  obtain ⟨S, hS_sum⟩ := exists_clm_of_summable_lp hp hgh
  have hTS : T = S := integral_dual_eq_of_kernel_rep hp T S hgh hK hT hS_sum
  obtain ⟨hsum_gh, hint_gh, htr_gh⟩ := MeasureTheory.Lp.nuclearTrace_eq_integral_diag hp
    ((MeasureTheory.Lp.hasMetricApproximationProperty ℂ p hp
      μ).hasBoundedApproximationProperty.hasApproximationProperty)
    hgh hS_sum
  have hcomm : (fun x ↦ ∑' n, g n x * h n x) = fun x ↦ ∑' n, h n x * g n x := by
    ext x
    exact tsum_congr fun n ↦ mul_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hsum_gh] with x hx
    exact hx.congr fun n ↦ mul_comm _ _
  · rwa [← hcomm]
  · rw [hTS, htr_gh, hcomm]

/-- Discrete $\ell^p$ specialization of Delgado's kernel characterization ($1 \le p_1 < \infty$,
$1 \le p_2 \le \infty$, $1/p_1 + 1/p_1' = 1$). -/
theorem theorem_delgado_nuclear_kernel_lp {V₁ V₂ : Type*} {p₁ p₂ p₁' : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')] [p₁'.HolderConjugate p₁]
    (hp₁ : p₁ ≠ ∞)
    (T : lp (fun _ : V₁ ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V₂ ↦ ℂ) p₂) :
    T ∈ TauCeti.nuclearOperators ℂ (lp (fun _ : V₁ ↦ ℂ) p₁) (lp (fun _ : V₂ ↦ ℂ) p₂) ↔
      ∃ (K : V₂ × V₁ → ℂ) (g : ℕ → lp (fun _ : V₁ ↦ ℂ) p₁')
        (h : ℕ → lp (fun _ : V₂ ↦ ℂ) p₂),
        Summable (fun n ↦ ‖g n‖ * ‖h n‖) ∧
        (∀ x y, K (x, y) = ∑' n, h n x * g n y) ∧
        ∀ (u : lp (fun _ : V₁ ↦ ℂ) p₁) (x : V₂),
          Summable (fun y ↦ K (x, y) * u y) ∧ T u x = ∑' y, K (x, y) * u y :=
  lp.mem_nuclearOperators_iff_exists_kernel (p₁' := p₁') hp₁ T

/-- Discrete $\ell^p$ specialization of the diagonal trace formula ($1 \le p < \infty$,
$1/p + 1/p' = 1$). -/
theorem theorem_delgado_nuclear_trace_lp {V : Type*} {p p' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p'.HolderConjugate p] (hp : p ≠ ∞)
    (T : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p)
    {g : ℕ → lp (fun _ : V ↦ ℂ) p'} {h : ℕ → lp (fun _ : V ↦ ℂ) p}
    (hgh : Summable fun n ↦ ‖g n‖ * ‖h n‖)
    (hT : ∀ u : lp (fun _ : V ↦ ℂ) p,
      HasSum (fun n ↦ (lp.dualEquiv ℂ V p' p hp (g n) u) • h n) (T u)) :
    Summable (fun x : V ↦ ∑' n, h n x * g n x) ∧
      NormedSpace.nuclearTrace ℂ
        ((TauCeti.hasMetricApproximationProperty_lp (𝕜 := ℂ) (ι := V)
          hp).hasBoundedApproximationProperty.hasApproximationProperty)
        T = ∑' x : V, ∑' n, h n x * g n x := by
  have h1 := lp.nuclearTrace_eq_tsum_diag hp
    ((TauCeti.hasMetricApproximationProperty_lp (𝕜 := ℂ) (ι := V)
      hp).hasBoundedApproximationProperty.hasApproximationProperty)
    hgh hT
  have hcongr : (fun x : V ↦ ∑' n, g n x * h n x) = fun x : V ↦ ∑' n, h n x * g n x := by
    ext x
    exact tsum_congr fun n ↦ mul_comm _ _
  rw [hcongr] at h1
  exact h1

/-! ### Theorem 5.3: Kernel Matrix Expansion for Nuclear Pseudo-Differential Operators -/

/-- Two bounded linear operators $\ell^{p_1}(V) \to \ell^{p_2}(V)$ ($1 \le p_1 < \infty$) that
agree on finitely supported vectors coincide everywhere. -/
theorem eq_of_apply_finsuppToLp_eq {V : Type*} [DecidableEq V] {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp₁ : p₁ ≠ ∞)
    {A S : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂}
    (h : ∀ w : V →₀ ℂ, A (finsuppToLp p₁ w) = S (finsuppToLp p₁ w)) :
    A = S := by
  classical
  ext1 u
  let b := lp.unconditionalBasis (ι := V) (𝕜 := ℂ) hp₁
  have hproj : ∀ s : Finset V, A (b.proj s u) = S (b.proj s u) := by
    intro s
    let w : V →₀ ℂ := Finsupp.onFinset s (fun y ↦ if y ∈ s then u y else 0) fun y hy ↦ by
      simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hy
      exact hy.1
    have hbw : b.proj s u = finsuppToLp p₁ w := by
      ext y
      rw [lp.unconditionalBasis_proj_apply hp₁ s u y, finsuppToLp_apply]
      simp [w]
    rw [hbw]
    exact h w
  have htA : Tendsto (fun s : Finset V ↦ A (b.proj s u)) atTop (𝓝 (A u)) :=
    (A.continuous.tendsto u).comp (b.tendsto_proj u)
  have htS : Tendsto (fun s : Finset V ↦ S (b.proj s u)) atTop (𝓝 (S u)) :=
    (S.continuous.tendsto u).comp (b.tendsto_proj u)
  simp_rw [hproj] at htA
  exact tendsto_nhds_unique htA htS

private theorem tsum_finset_sum_helper {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' n : ℕ, ∑ i ∈ s, f i n) = ∑ i ∈ s, ∑' n : ℕ, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hsum_s : Summable fun m : ℕ ↦ ∑ i ∈ s, f i m :=
      summable_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [(hf a (Finset.mem_insert_self a s)).tsum_add hsum_s,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Characterization of nuclear pseudo-differential operators
$A : \ell^{p_1}(V) \to \ell^{p_2}(V)$ ($1 \le p_1 < \infty$, $1 \le p_2 \le \infty$,
$1/p_1 + 1/p_1' = 1$) in terms of a rank-one expansion $K_\sigma(x, y) = \sum_{k=0}^\infty
f_k(x) g_k(y)$ of the pseudo-differential integral kernel. -/
theorem theorem_nuclear_iff_kernel_expansion {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    (hTree : T.IsTree) (o : V) {q : ℕ} (hq : 1 ≤ q)
    {σ : V → T.TreeBoundary × ℝ → ℂ}
    (hσ : ∀ x, Integrable (σ x) (treePhaseMeasure T q o))
    {p₁ p₂ p₁' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')]
    [p₁'.HolderConjugate p₁] (hp₁ : p₁ ≠ ∞)
    (A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂)
    (hA : RepresentsPseudoDiffOp T o q σ A) :
    A ∈ TauCeti.nuclearOperators ℂ (lp (fun _ : V ↦ ℂ) p₁) (lp (fun _ : V ↦ ℂ) p₂) ↔
      ∃ (g : ℕ → lp (fun _ : V ↦ ℂ) p₁') (f : ℕ → lp (fun _ : V ↦ ℂ) p₂),
        Summable (fun k ↦ ‖g k‖ * ‖f k‖) ∧
        ∀ x y : V, pseudoDiffKernel T o q σ x y = ∑' k, f k x * g k y := by
  constructor
  · intro hAnuc
    obtain ⟨K, g, f, hgf, hK_eq, hA_rep⟩ :=
      (lp.mem_nuclearOperators_iff_exists_kernel (p₁' := p₁') hp₁ A).1 hAnuc
    refine ⟨g, f, hgf, fun x y ↦ ?_⟩
    have h1 := hA.apply_single y x
    have h2 := (hA_rep (lp.single p₁ y 1) x).2
    rw [h1] at h2
    rw [h2, tsum_eq_single y (fun z hzy ↦ by
      rw [lp.single_apply_ne (E := fun _ : V ↦ ℂ) p₁ y 1 hzy, mul_zero]),
      lp.single_apply_self, mul_one, hK_eq x y]
  · rintro ⟨g, f, hgf, hK_exp⟩
    let φ : ℕ → StrongDual ℂ (lp (fun _ : V ↦ ℂ) p₁) :=
      fun k ↦ lp.dualEquiv ℂ V p₁' p₁ hp₁ (g k)
    have hφf : Summable fun k ↦ ‖φ k‖ * ‖f k‖ := by
      simpa only [φ, LinearIsometryEquiv.norm_map] using hgf
    have hnorm_sum : Summable fun k ↦ ‖TauCeti.NuclearOperator.smulRight (φ k) (f k)‖ := by
      simpa only [TauCeti.NuclearOperator.norm_smulRight] using hφf
    have hU := (Summable.of_norm hnorm_sum).hasSum
    let S : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂ :=
      (∑' k, TauCeti.NuclearOperator.smulRight (φ k) (f k)).toContinuousLinearMap
    have hU_clm : HasSum (fun k ↦ (φ k).smulRight (f k)) S := by
      have h1 := hU.map (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
        (TauCeti.nuclearGauge ℂ (lp (fun _ : V ↦ ℂ) p₁) (lp (fun _ : V ↦ ℂ) p₂)))
        (ContinuousLinearMap.continuous _)
      simpa only [Function.comp_def, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
        TauCeti.NuclearOperator.toContinuousLinearMap_smulRight] using h1
    have hS_sum : ∀ u : lp (fun _ : V ↦ ℂ) p₁, HasSum (fun k ↦ φ k u • f k) (S u) := fun u ↦
      hU_clm.map (ContinuousLinearMap.apply ℂ (lp (fun _ : V ↦ ℂ) p₂) u)
        (ContinuousLinearMap.continuous _)
    have hS_mem : S ∈ TauCeti.nuclearOperators ℂ (lp (fun _ : V ↦ ℂ) p₁) (lp (fun _ : V ↦ ℂ) p₂) :=
      TauCeti.mem_nuclearOperators_iff_exists_hasSum.2 ⟨φ, f, hφf, hS_sum⟩
    suffices A = S by rwa [this]
    refine eq_of_apply_finsuppToLp_eq hp₁ fun w ↦ ?_
    ext x
    rw [hA w x, pseudoDiffOp_eq_sum_kernel_of_finsupp T hq hTree o (hσ x) w]
    have heval := (hS_sum (finsuppToLp p₁ w)).map
      (lp.evalCLM ℂ (fun _ : V ↦ ℂ) p₂ x) (ContinuousLinearMap.continuous _)
    simp only [Function.comp_def, lp.evalCLM_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul] at heval
    rw [← heval.tsum_eq]
    have hterm : ∀ k : ℕ, φ k (finsuppToLp p₁ w) * f k x =
        ∑ y ∈ w.support, (f k x * g k y) * w y := by
      intro k
      rw [lp.dualEquiv_apply hp₁ (g k) (finsuppToLp p₁ w),
        tsum_eq_sum (s := w.support) (fun y hy ↦ by
          rw [finsuppToLp_apply, Finsupp.notMem_support_iff.mp hy, mul_zero]),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [finsuppToLp_apply]
      ring
    simp_rw [hterm]
    rw [tsum_finset_sum_helper w.support _ fun y _ ↦
      (lp.summable_kernel_of_summable_norm_mul hgf x y).mul_right (w y)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [tsum_mul_right, hK_exp x y]

/-! ### Theorem 5.2: Plancherel–Helgason Symbol Series Characterization -/

theorem ae_summable_and_eq_tsum_of_summable_norm {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {u : ι → MeasureTheory.Lp ℂ 2 μ} {U : MeasureTheory.Lp ℂ 2 μ}
    (hnorm : Summable fun k ↦ ‖u k‖) (hU : HasSum u U) :
    (∀ᵐ p ∂μ, Summable fun k ↦ (u k : α → ℂ) p) ∧
      ((U : α → ℂ) =ᵐ[μ] fun p ↦ ∑' k, (u k : α → ℂ) p) := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨i₀⟩
  · have hU0 : U = 0 := by simpa [tsum_empty] using hU.tsum_eq.symm
    refine ⟨Eventually.of_forall fun _ ↦ summable_empty, ?_⟩
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ 2 μ] with p hp
    simp [hU0]
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    let s : ℕ → Finset ι := fun N ↦ (Finset.range N).image e
    have hs_tendsto : Tendsto s atTop atTop := Filter.tendsto_atTop_atTop.2 fun S ↦ by
      choose idx hidx using fun i ↦ he i
      refine ⟨(S.sup idx) + 1, fun N hN i hi ↦ Finset.mem_image.2 ⟨idx i, ?_, hidx i⟩⟩
      exact Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup hi) (by omega))
    have h2_0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hterm_lint : ∀ k : ι, ∫⁻ p, ‖(u k : α → ℂ) p‖ₑ ∂μ ≤ ‖u k‖ₑ := by
      intro k
      have h1 := eLpNorm_le_eLpNorm_of_exponent_le (f := (u k : α → ℂ)) (μ := μ) one_le_two
      rw [eLpNorm_one_eq_lintegral_eNorm (MeasureTheory.Lp.aestronglyMeasurable (u k))] at h1
      refine h1.trans ?_
      rw [← ofReal_norm, MeasureTheory.Lp.norm_def,
        ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top _)]
    have hsum_lint : ∑' k, ∫⁻ p, ‖(u k : α → ℂ) p‖ₑ ∂μ ≠ ⊤ := by
      have heq : (fun k ↦ ‖u k‖ₑ) = fun k ↦ ENNReal.ofReal ‖u k‖ := by
        ext k; exact (ofReal_norm (u k)).symm
      have htsum_ne : ∑' k, ‖u k‖ₑ ≠ ⊤ := by
        rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hnorm]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top htsum_ne (tsum_le_tsum hterm_lint)
    have hae_sum : ∀ᵐ p ∂μ, Summable fun k ↦ (u k : α → ℂ) p := by
      have hmeas : ∀ k : ι, AEMeasurable (fun p ↦ ‖(u k : α → ℂ) p‖ₑ) μ :=
        fun k ↦ (MeasureTheory.Lp.aestronglyMeasurable (u k)).eNorm
      have hlint_lt : ∫⁻ p, ∑' k, ‖(u k : α → ℂ) p‖ₑ ∂μ < ⊤ := by
        rw [lintegral_tsum hmeas]
        exact lt_top_iff_ne_top.2 hsum_lint
      filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlint_lt.ne] with p hp
      exact Summable.of_norm (NNReal.summable_coe.2
        (ENNReal.tsum_coe_ne_top_iff_summable.1 hp.ne))
    refine ⟨hae_sum, ?_⟩
    have ht : Tendsto (fun N ↦ ∑ k ∈ s N, u k) atTop (𝓝 U) := hU.comp hs_tendsto
    have he : Tendsto (fun N ↦ eLpNorm (((∑ k ∈ s N, u k : MeasureTheory.Lp ℂ 2 μ) :
        α → ℂ) - (U : α → ℂ)) 2 μ) atTop (𝓝 0) := by
      have hnorm_t : Tendsto (fun N ↦ ‖(∑ k ∈ s N, u k) - U‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 ht
      have hcongr : (fun N ↦ eLpNorm (((∑ k ∈ s N, u k : MeasureTheory.Lp ℂ 2 μ) :
          α → ℂ) - (U : α → ℂ)) 2 μ) =
          fun N ↦ ENNReal.ofReal ‖(∑ k ∈ s N, u k) - U‖ := by
        ext N
        rw [MeasureTheory.Lp.norm_def, ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top _)]
        exact eLpNorm_congr_ae (MeasureTheory.Lp.coeFn_sub _ _).symm
      rw [hcongr, ← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm_t
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm h2_0 he).exists_seq_tendsto_ae
    have hcoe_fin : ∀ S : Finset ι, ((∑ k ∈ S, u k : MeasureTheory.Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ]
        fun p ↦ ∑ k ∈ S, (u k : α → ℂ) p := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact MeasureTheory.Lp.coeFn_zero ℂ 2 μ
      | @insert a S' ha ih =>
        simp only [Finset.sum_insert ha]
        filter_upwards [MeasureTheory.Lp.coeFn_add (u a) (∑ k ∈ S', u k), ih] with p hx1 hx2
        simp only [Pi.add_apply] at hx1 ⊢
        rw [hx1, hx2]
    filter_upwards [hns_ae, ae_all_iff.2 fun j ↦ hcoe_fin (s (ns j)), hae_sum] with p hx1 hx2 hx3
    have hx1' : Tendsto (fun j ↦ ∑ k ∈ s (ns j), (u k : α → ℂ) p) atTop (𝓝 (U p)) :=
      hx1.congr fun j ↦ hx2 j
    have hx3' : Tendsto (fun j ↦ ∑ k ∈ s (ns j), (u k : α → ℂ) p) atTop
        (𝓝 (∑' k, (u k : α → ℂ) p)) :=
      hx3.hasSum.comp (hs_tendsto.comp hns_mono.tendsto_atTop)
    exact tendsto_nhds_unique hx1' hx3'

theorem conjugateSymbolKernel_eq_star_helgasonKernel_mul {V : Type*} (T : SimpleGraph V)
    (o : V) (q : ℕ) (σ : V → T.TreeBoundary × ℝ → ℂ) (x : V) (p : T.TreeBoundary × ℝ) :
    conjugateSymbolKernel T o q σ x p = starRingEnd ℂ (T.helgasonKernel q o x p * σ x p) := by
  have h : T.helgasonKernel q o x p * σ x p =
      starRingEnd ℂ (conjugateSymbolKernel T o q σ x p) := by
    rw [conjugateSymbolKernel_def, map_mul, starRingEnd_self_apply, helgasonConjKernel_def,
      T.helgasonKernel_def, mul_comm]
    congr 1
    by_cases hh : T.treeBusemann o p.1 x = 0
    · simp [hh]
    · have hh_ne : (T.treeBusemann o p.1 x : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hh
      by_cases hq_zero : q = 0
      · subst hq_zero
        have hne1 : ((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ)) ≠ 0 := by
          refine mul_ne_zero (fun h0 ↦ ?_) hh_ne
          have hre := congrArg Complex.re h0; simp at hre
        have hne2 : ((1 / 2 + Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ)) ≠ 0 := by
          refine mul_ne_zero (fun h0 ↦ ?_) hh_ne
          have hre := congrArg Complex.re h0; simp at hre
        rw [Nat.cast_zero, Complex.zero_cpow hne1, Complex.zero_cpow hne2, map_zero]
      · have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_zero
        rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, ← Complex.exp_conj]
        congr 1
        have hlog : starRingEnd ℂ (Complex.log (q : ℂ)) = Complex.log (q : ℂ) := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg q),
            Complex.conj_ofReal]
        have hint : starRingEnd ℂ ((T.treeBusemann o p.1 x : ℤ) : ℂ) =
            (T.treeBusemann o p.1 x : ℂ) := by
          rw [← Complex.ofReal_intCast, Complex.conj_ofReal]
        simp only [map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_I,
          Complex.conj_ofReal, hlog, hint]
        ring
  rw [h, starRingEnd_self_apply]

theorem ae_helgasonKernel_mul_eq_of_inner {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V) {σ : V → T.TreeBoundary × ℝ → ℂ} (x : V)
    (hσ_int : Integrable (σ x) (treePhaseMeasure T q o))
    (Φ : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o))
    (hker : ∀ y : V, pseudoDiffKernel T o q σ x y = ⟪T.helgasonKernelLp q o y, Φ⟫_ℂ) :
    (fun p : T.TreeBoundary × ℝ ↦ T.helgasonKernel q o x p * σ x p) =ᵐ[treePhaseMeasure T q o]
      (Φ : T.TreeBoundary × ℝ → ℂ) := by
  have hprob := isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  have hprob' : IsProbabilityMeasure
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
    simpa only [treePhaseMeasure_def, treePlancherelMeasure_def] using hprob
  have h1 : Integrable (fun p : T.TreeBoundary × ℝ ↦ T.helgasonKernel q o x p * σ x p)
      (treePhaseMeasure T q o) :=
    hσ_int.bdd_mul (T.measurable_helgasonKernel hTree q o x).aestronglyMeasurable
      (ae_of_all _ (T.norm_helgasonKernel_le (by omega) o x))
  have h2 : Integrable (Φ : T.TreeBoundary × ℝ → ℂ) (treePhaseMeasure T q o) :=
    (MeasureTheory.Lp.memLp Φ).integrable one_le_two
  have hG_int : Integrable (fun p : T.TreeBoundary × ℝ ↦
      starRingEnd ℂ (T.helgasonKernel q o x p * σ x p - (Φ : T.TreeBoundary × ℝ → ℂ) p))
      ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
    rw [← treePlancherelMeasure_def, ← treePhaseMeasure_def]
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (h1.sub h2)
  have horth : ∀ y : V,
      ∫ p : T.TreeBoundary × ℝ,
        starRingEnd ℂ (T.helgasonKernel q o x p * σ x p - (Φ : T.TreeBoundary × ℝ → ℂ) p) *
          T.helgasonKernel q o y p
        ∂((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) = 0 := by
    intro y
    have hmul1 : Integrable (fun p : T.TreeBoundary × ℝ ↦
        helgasonConjKernel T q o y p * (T.helgasonKernel q o x p * σ x p))
        (treePhaseMeasure T q o) :=
      h1.bdd_mul (measurable_helgasonConjKernel hTree (by omega) o y).aestronglyMeasurable
        (ae_of_all _ (norm_helgasonConjKernel_le T (by omega) o y))
    have hmul2 : Integrable (fun p : T.TreeBoundary × ℝ ↦
        helgasonConjKernel T q o y p * (Φ : T.TreeBoundary × ℝ → ℂ) p)
        (treePhaseMeasure T q o) :=
      h2.bdd_mul (measurable_helgasonConjKernel hTree (by omega) o y).aestronglyMeasurable
        (ae_of_all _ (norm_helgasonConjKernel_le T (by omega) o y))
    have hΦ_inner :
        ∫ p : T.TreeBoundary × ℝ,
          helgasonConjKernel T q o y p * (Φ : T.TreeBoundary × ℝ → ℂ) p ∂(treePhaseMeasure T q o) =
          ⟪T.helgasonKernelLp q o y, Φ⟫_ℂ := by
      let ky : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) := T.helgasonKernelLp q o y
      have hk_mem : MemLp (T.helgasonKernel q o y) 2 (treePhaseMeasure T q o) :=
        MemLp.of_bound (T.measurable_helgasonKernel hTree q o y).aestronglyMeasurable
          ((q : ℝ) ^ ((T.dist o y : ℝ) / 2))
          (ae_of_all _ (T.norm_helgasonKernel_le (by omega) o y))
      have hk_lp : ky = MemLp.toLp (T.helgasonKernel q o y) hk_mem := by
        change T.helgasonKernelLp q o y = _
        rw [T.helgasonKernelLp_def]
        split_ifs with h
        · rfl
        · exact absurd hk_mem h
      change ∫ p : T.TreeBoundary × ℝ,
          helgasonConjKernel T q o y p * (Φ : T.TreeBoundary × ℝ → ℂ) p ∂(treePhaseMeasure T q o) =
          ⟪ky, Φ⟫_ℂ
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hk_lp ▸ hk_mem.coeFn_toLp] with p hp
      rw [hp, RCLike.inner_apply, mul_comm, star_helgasonKernel_eq T (by omega) o y p]
    have hsub0 :
        ∫ p : T.TreeBoundary × ℝ,
          helgasonConjKernel T q o y p *
            (T.helgasonKernel q o x p * σ x p - (Φ : T.TreeBoundary × ℝ → ℂ) p)
          ∂(treePhaseMeasure T q o) = 0 := by
      rw [show (fun p : T.TreeBoundary × ℝ ↦ helgasonConjKernel T q o y p *
            (T.helgasonKernel q o x p * σ x p - (Φ : T.TreeBoundary × ℝ → ℂ) p)) =
          fun p ↦ helgasonConjKernel T q o y p * (T.helgasonKernel q o x p * σ x p) -
            helgasonConjKernel T q o y p * (Φ : T.TreeBoundary × ℝ → ℂ) p
          from funext fun _ ↦ mul_sub _ _ _,
        integral_sub hmul1 hmul2, sub_eq_zero, hΦ_inner, ← hker y, pseudoDiffKernel_def]
      refine integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
    have hconj := congrArg (starRingEnd ℂ) hsub0
    rw [map_zero, ← integral_conj] at hconj
    refine (integral_congr_ae (ae_of_all _ fun p ↦ ?_)).trans hconj
    rw [map_mul, star_helgasonConjKernel_eq T (by omega) o y p, mul_comm]
  have hae := T.eq_zero_ae_of_integral_helgasonKernel_eq_zero hq hTree hReg o hG_int horth
  rw [← treePlancherelMeasure_def, ← treePhaseMeasure_def] at hae
  filter_upwards [hae] with p hp
  exact sub_eq_zero.mp (star_eq_zero.mp (by simpa using hp))

/-- Converse direction of the symbolic nuclearity criterion for all $1 \le p_1 < \infty$,
$1 \le p_2 \le \infty$: if there exist sequences $\{g_k\}_{k=0}^\infty \subset \ell^{p_1'}(V)
\cap \ell^2(V)$ and $\{f_k\}_{k=0}^\infty \subset \ell^{p_2}(V)$ with
$\sum_{k=0}^\infty \|g_k\|_{\ell^{p_1'}} \|f_k\|_{\ell^{p_2}} < \infty$ such that
$p \mapsto q^{(\frac{1}{2} - i s) h_\omega(x)} \sigma(x, \omega, s)$ is represented in
$L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ by the series
$\sum_{k=0}^\infty f_k(x) \overline{\mathcal{H}\overline{g_k}}$, then $A$ is nuclear. -/
theorem theorem_nuclear_of_symbol_series {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {σ : V → T.TreeBoundary × ℝ → ℂ}
    (hσ_int : ∀ x, Integrable (σ x) (treePhaseMeasure T q o))
    {p₁ p₂ p₁' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')]
    [p₁'.HolderConjugate p₁] (hp₁ : p₁ ≠ ∞)
    (A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂)
    (hA : RepresentsPseudoDiffOp T o q σ A)
    {g : ℕ → lp (fun _ : V ↦ ℂ) p₁'} {g₂ : ℕ → lp (fun _ : V ↦ ℂ) 2}
    {f : ℕ → lp (fun _ : V ↦ ℂ) p₂}
    (hg_eq : ∀ k y, g₂ k y = g k y)
    (hgf : Summable fun k ↦ ‖g k‖ * ‖f k‖)
    (hσ_rep : ∀ x : V, ∃ Φ : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o),
      HasSum (fun k ↦ f k x • T.helgasonEquiv hq hTree hReg o (g₂ k)) Φ ∧
      ((fun p ↦ T.helgasonKernel q o x p * σ x p) =ᵐ[treePhaseMeasure T q o]
        (Φ : T.TreeBoundary × ℝ → ℂ))) :
    A ∈ TauCeti.nuclearOperators ℂ (lp (fun _ : V ↦ ℂ) p₁) (lp (fun _ : V ↦ ℂ) p₂) := by
  refine (theorem_nuclear_iff_kernel_expansion (p₁' := p₁') T hTree o (by omega) hσ_int hp₁
    A hA).2 ⟨g, f, hgf, fun x y ↦ ?_⟩
  obtain ⟨Φ, hΦ_sum, hΦ_ae⟩ := hσ_rep x
  let E := (T.helgasonEquiv hq hTree hReg o).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hsymm := hΦ_sum.map E (ContinuousLinearMap.continuous _)
  have heval := hsymm.map
    (lp.evalCLM ℂ (fun _ : V ↦ ℂ) 2 y) (ContinuousLinearMap.continuous _)
  have hlhs : (lp.evalCLM ℂ (fun _ : V ↦ ℂ) 2 y) (E Φ) = pseudoDiffKernel T o q σ x y := by
    have h1 : ((T.helgasonEquiv hq hTree hReg o).symm Φ : lp (fun _ : V ↦ ℂ) 2) y =
        ∫ p, starRingEnd ℂ (T.helgasonKernel q o y p) * (Φ : T.TreeBoundary × ℝ → ℂ) p
          ∂((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) :=
      T.helgasonEquiv_symm_apply hq hTree hReg o Φ y
    change ((T.helgasonEquiv hq hTree hReg o).symm Φ : lp (fun _ : V ↦ ℂ) 2) y =
      pseudoDiffKernel T o q σ x y
    rw [h1, pseudoDiffKernel_def]
    simp only [treePhaseMeasure_def, treePlancherelMeasure_def]
    refine integral_congr_ae ?_
    simp only [treePhaseMeasure_def, treePlancherelMeasure_def] at hΦ_ae
    filter_upwards [hΦ_ae] with p hp
    rw [← hp, star_helgasonKernel_eq T (by omega) o y p]
    ring
  have hrhs : ∀ k : ℕ, (lp.evalCLM ℂ (fun _ : V ↦ ℂ) 2 y)
      (E (f k x • T.helgasonEquiv hq hTree hReg o (g₂ k))) = f k x * g k y := by
    intro k
    change ((T.helgasonEquiv hq hTree hReg o).symm
      (f k x • T.helgasonEquiv hq hTree hReg o (g₂ k)) : lp (fun _ : V ↦ ℂ) 2) y =
      f k x * g k y
    rw [map_smul, LinearIsometryEquiv.symm_apply_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, hg_eq k y]
  simp_rw [Function.comp_def, hrhs] at heval
  rw [hlhs] at heval
  exact heval.tsum_eq.symm

/-- Symbolic characterization of nuclear pseudo-differential operators
$A : \ell^{p_1}(V) \to \ell^{p_2}(V)$ for $2 \le p_1 < \infty$, $1 \le p_2 \le \infty$
($1/p_1 + 1/p_1' = 1$, so $1 < p_1' \le 2$ and $\ell^{p_1'}(V) \subseteq \ell^2(V)$): given
$\sigma(x, \cdot) \in L^1(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ for each $x \in V$, $A$
is nuclear if and only if there exist $\{g_k\}_{k=0}^\infty \subset \ell^{p_1'}(V)$ and
$\{f_k\}_{k=0}^\infty \subset \ell^{p_2}(V)$ with $\sum_{k=0}^\infty \|g_k\|_{\ell^{p_1'}}
\|f_k\|_{\ell^{p_2}} < \infty$ such that $b(x, \cdot) \in L^2(\Omega \times \mathbb{R})$ and
$p \mapsto q^{(\frac{1}{2} - i s) h_\omega(x)} \sigma(x, \omega, s)$ equals
$\sum_{k=0}^\infty f_k(x) \overline{\mathcal{H}\overline{g_k}}$ in
$L^2(\Omega \times \mathbb{R}, \nu_o \otimes \mu)$ and almost everywhere on
$\Omega \times \mathbb{R}$. -/
theorem theorem_nuclear_symbol_expansion {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] {q : ℕ} (hq : 2 ≤ q) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree (q + 1)) (o : V)
    {σ : V → T.TreeBoundary × ℝ → ℂ}
    (hσ_int : ∀ x, Integrable (σ x) (treePhaseMeasure T q o))
    {p₁ p₂ p₁' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p₁')]
    [p₁'.HolderConjugate p₁] (hp₁_ge : 2 ≤ p₁) (hp₁ : p₁ ≠ ∞)
    (A : lp (fun _ : V ↦ ℂ) p₁ →L[ℂ] lp (fun _ : V ↦ ℂ) p₂)
    (hA : RepresentsPseudoDiffOp T o q σ A) :
    A ∈ TauCeti.nuclearOperators ℂ (lp (fun _ : V ↦ ℂ) p₁) (lp (fun _ : V ↦ ℂ) p₂) ↔
      ∃ (g : ℕ → lp (fun _ : V ↦ ℂ) p₁') (f : ℕ → lp (fun _ : V ↦ ℂ) p₂),
        Summable (fun k ↦ ‖g k‖ * ‖f k‖) ∧
        ∀ x : V,
          let Φx : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) :=
            ∑' k, f k x • T.helgasonEquiv hq hTree hReg o
              (lpOfLeTwo (r := p₁') (holderConjugate_le_two_of_two_le (p := p₁) hp₁_ge) (g k))
          MemLp (conjugateSymbolKernel T o q σ x) 2 (treePhaseMeasure T q o) ∧
          ((fun p ↦ T.helgasonKernel q o x p * σ x p) =ᵐ[treePhaseMeasure T q o]
            (Φx : T.TreeBoundary × ℝ → ℂ)) ∧
          (∀ᵐ p ∂(treePhaseMeasure T q o),
            Summable fun k ↦ f k x *
              (T.helgasonEquiv hq hTree hReg o
                (lpOfLeTwo (r := p₁') (holderConjugate_le_two_of_two_le (p := p₁) hp₁_ge) (g k)) :
                T.TreeBoundary × ℝ → ℂ) p) ∧
          (∀ᵐ p ∂(treePhaseMeasure T q o),
            T.helgasonKernel q o x p * σ x p =
              ∑' k, f k x *
                (T.helgasonEquiv hq hTree hReg o
                  (lpOfLeTwo (r := p₁') (holderConjugate_le_two_of_two_le (p := p₁) hp₁_ge) (g k)) :
                  T.TreeBoundary × ℝ → ℂ) p) := by
  have hp₁'_le : p₁' ≤ 2 := holderConjugate_le_two_of_two_le (p := p₁) hp₁_ge
  have hp₂_0 : p₂ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p₂)).ne'
  have hprob : IsProbabilityMeasure (treePhaseMeasure T q o) :=
    isProbabilityMeasure_treePhaseMeasure T hq hTree hReg o
  constructor
  · intro hAnuc
    obtain ⟨g, f, hgf, hK_exp⟩ :=
      (theorem_nuclear_iff_kernel_expansion (p₁' := p₁') T hTree o (by omega) hσ_int hp₁
        A hA).1 hAnuc
    refine ⟨g, f, hgf, fun x ↦ ?_⟩
    let Φx : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o) :=
      ∑' k, f k x • T.helgasonEquiv hq hTree hReg o (lpOfLeTwo (r := p₁') hp₁'_le (g k))
    have hnorm_k : Summable fun k : ℕ ↦
        ‖f k x • T.helgasonEquiv hq hTree hReg o (lpOfLeTwo (r := p₁') hp₁'_le (g k))‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgf
      rw [norm_smul, T.norm_helgasonEquiv, mul_comm]
      exact mul_le_mul (norm_lpOfLeTwo_le hp₁'_le (g k))
        (lp.norm_apply_le_norm hp₂_0 (f k) x) (norm_nonneg _) (norm_nonneg _)
    have hhasSum_L2 : HasSum
        (fun k : ℕ ↦ f k x • T.helgasonEquiv hq hTree hReg o (lpOfLeTwo (r := p₁') hp₁'_le (g k)))
        Φx :=
      (Summable.of_norm hnorm_k).hasSum
    have hker_inner (y : V) :
        pseudoDiffKernel T o q σ x y = ⟪T.helgasonKernelLp q o y, Φx⟫_ℂ := by
      have heval := hhasSum_L2.map
        (innerSL ℂ (T.helgasonKernelLp q o y)) (ContinuousLinearMap.continuous _)
      have hterm (k : ℕ) :
          ⟪T.helgasonKernelLp q o y,
            f k x • T.helgasonEquiv hq hTree hReg o (lpOfLeTwo (r := p₁') hp₁'_le (g k))⟫_ℂ =
            f k x * g k y := by
        have hk_single : T.helgasonKernelLp q o y =
            T.helgasonEquiv hq hTree hReg o (lp.single 2 y 1) := by
          simpa using (T.helgasonEquiv_single hq hTree hReg o y 1).symm
        rw [inner_smul_right, hk_single, T.inner_helgasonEquiv, lp.inner_single_left,
          RCLike.inner_apply, map_one, mul_one, lpOfLeTwo_apply]
      change HasSum (fun k : ℕ ↦ ⟪T.helgasonKernelLp q o y,
          f k x • T.helgasonEquiv hq hTree hReg o (lpOfLeTwo (r := p₁') hp₁'_le (g k))⟫_ℂ)
        ⟪T.helgasonKernelLp q o y, Φx⟫_ℂ at heval
      simp_rw [hterm] at heval
      rw [hK_exp x y]
      exact heval.tsum_eq
    have hae_L2 : (fun p : T.TreeBoundary × ℝ ↦ T.helgasonKernel q o x p * σ x p) =ᵐ[
        treePhaseMeasure T q o] (Φx : T.TreeBoundary × ℝ → ℂ) :=
      ae_helgasonKernel_mul_eq_of_inner T hq hTree hReg o x (hσ_int x) Φx hker_inner
    have hmem_conj : MemLp (conjugateSymbolKernel T o q σ x) 2 (treePhaseMeasure T q o) := by
      refine ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (MeasureTheory.Lp.memLp Φx)).ae_eq ?_
      filter_upwards [hae_L2] with p hp
      dsimp only [Function.comp_def]
      rw [← hp, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        conjugateSymbolKernel_eq_star_helgasonKernel_mul]
    have hprob' : IsProbabilityMeasure
        ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure q)) := by
      simpa only [treePhaseMeasure_def, treePlancherelMeasure_def] using hprob
    obtain ⟨hae_sum, hae_tsum⟩ :=
      ae_summable_and_eq_tsum_of_summable_norm (μ := treePhaseMeasure T q o) hnorm_k hhasSum_L2
    have hcoe : ∀ k : ℕ,
        ((f k x • T.helgasonEquiv hq hTree hReg o (lpOfLeTwo (r := p₁') hp₁'_le (g k)) :
          MeasureTheory.Lp ℂ 2 (treePhaseMeasure T q o)) : T.TreeBoundary × ℝ → ℂ) =ᵐ[
          treePhaseMeasure T q o]
          fun p ↦ f k x *
            (T.helgasonEquiv hq hTree hReg o (lpOfLeTwo (r := p₁') hp₁'_le (g k)) :
              T.TreeBoundary × ℝ → ℂ) p := fun k ↦ by
      filter_upwards [MeasureTheory.Lp.coeFn_smul (f k x)
        (T.helgasonEquiv hq hTree hReg o (lpOfLeTwo (r := p₁') hp₁'_le (g k)))] with p hp
      rw [hp, Pi.smul_apply, smul_eq_mul]
    have hae_sum' : ∀ᵐ p ∂(treePhaseMeasure T q o),
        Summable fun k ↦ f k x *
          (T.helgasonEquiv hq hTree hReg o (lpOfLeTwo (r := p₁') hp₁'_le (g k)) :
            T.TreeBoundary × ℝ → ℂ) p := by
      filter_upwards [hae_sum, ae_all_iff.2 hcoe] with p hp1 hp2
      exact hp1.congr fun k ↦ hp2 k
    have hae_eq' : ∀ᵐ p ∂(treePhaseMeasure T q o),
        T.helgasonKernel q o x p * σ x p =
          ∑' k, f k x *
            (T.helgasonEquiv hq hTree hReg o (lpOfLeTwo (r := p₁') hp₁'_le (g k)) :
              T.TreeBoundary × ℝ → ℂ) p := by
      filter_upwards [hae_L2, hae_tsum, ae_all_iff.2 hcoe] with p h1 h2 h3
      rw [h1, h2]
      exact tsum_congr h3
    exact ⟨hmem_conj, hae_L2, hae_sum', hae_eq'⟩
  · rintro ⟨g, f, hgf, hrep⟩
    refine theorem_nuclear_of_symbol_series (p₁' := p₁') T hq hTree hReg o hσ_int hp₁ A hA
      (g₂ := fun k ↦ lpOfLeTwo (r := p₁') hp₁'_le (g k)) (fun k y ↦ rfl) hgf fun x ↦ ?_
    have hnorm_k : Summable fun k : ℕ ↦
        ‖f k x • T.helgasonEquiv hq hTree hReg o (lpOfLeTwo (r := p₁') hp₁'_le (g k))‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgf
      rw [norm_smul, T.norm_helgasonEquiv, mul_comm]
      exact mul_le_mul (norm_lpOfLeTwo_le hp₁'_le (g k))
        (lp.norm_apply_le_norm hp₂_0 (f k) x) (norm_nonneg _) (norm_nonneg _)
    refine ⟨_, (Summable.of_norm hnorm_k).hasSum, (hrep x).2.1⟩

/-! ### Corollary 5.4: Symbolic Trace Formula for Nuclear Pseudo-Differential Operators -/

/-- On the diagonal $y = x$, the pseudo-differential integral kernel simplifies to
$K_\sigma(x, x) = \int_{\Omega \times \mathbb{R}} q^{h_\omega(x)} \sigma(x, \omega, s)\,
d(\nu_o \otimes \mu)$. -/
theorem pseudoDiffKernel_diag_eq {V : Type*} (T : SimpleGraph V) (o : V) {q : ℕ} (hq : 1 ≤ q)
    (σ : V → T.TreeBoundary × ℝ → ℂ) (x : V) :
    pseudoDiffKernel T o q σ x x =
      ∫ p, (q : ℂ) ^ (T.treeBusemann o p.1 x : ℂ) * σ x p ∂(treePhaseMeasure T q o) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pseudoDiffKernel_def]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [T.helgasonKernel_def, helgasonConjKernel_def, ← Complex.cpow_add _ _ hq0]
  congr 2
  ring

private theorem summable_mul_of_holder_lp {V : Type*} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : q.HolderConjugate p] (hp : p ≠ ∞)
    (a : lp (fun _ : V ↦ ℂ) q) (b : lp (fun _ : V ↦ ℂ) p) :
    Summable (fun x : V ↦ ‖a x * b x‖) ∧
      ∑' x : V, ‖a x * b x‖ ≤ ‖a‖ * ‖b‖ := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  by_cases hq_top : q = ∞
  · subst hq_top
    have hp_eq1 : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
    subst hp_eq1
    have h1_pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
    have hb_sum : Summable fun x : V ↦ ‖b x‖ := by simpa using (lp.memℓp b).summable h1_pos
    have hb_norm : ∑' x : V, ‖b x‖ = ‖b‖ := by rw [lp.norm_eq_tsum_rpow h1_pos]; simp
    have hsum : Summable fun x : V ↦ ‖a x * b x‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (hb_sum.mul_left ‖a‖)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero a x)
        (norm_nonneg _)
    refine ⟨hsum, ?_⟩
    calc ∑' x : V, ‖a x * b x‖
        ≤ ∑' x : V, ‖a‖ * ‖b x‖ := hsum.tsum_le_tsum (fun x ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero a x)
              (norm_nonneg _)) (hb_sum.mul_left ‖a‖)
      _ = ‖a‖ * ∑' x : V, ‖b x‖ := tsum_mul_left
      _ = ‖a‖ * ‖b‖ := by rw [hb_norm]
  · have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hq_gt1 : 1 < q := lt_of_le_of_ne hq1 fun hq_eq1 ↦ hp
      ((ENNReal.HolderConjugate.eq_top_iff_eq_one p q).2 hq_eq1.symm)
    have hq_one : 1 < q.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq_gt1
    have hqp_real : q.toReal.HolderConjugate p.toReal := hpq.toReal hq_one
    have ha_sum : Summable fun x : V ↦ ‖a x‖₊ ^ q.toReal :=
      NNReal.summable_coe.1 (by simpa using (lp.memℓp a).summable hq_pos)
    have hb_sum : Summable fun x : V ↦ ‖b x‖₊ ^ p.toReal :=
      NNReal.summable_coe.1 (by simpa using (lp.memℓp b).summable hp_pos)
    obtain ⟨hnn_sum, hnn_le⟩ :=
      NNReal.summable_and_inner_le_Lp_mul_Lq_tsum hqp_real ha_sum hb_sum
    have hsum : Summable fun x : V ↦ ‖a x * b x‖ :=
      (NNReal.summable_coe.2 hnn_sum).congr fun x ↦ by simp
    refine ⟨hsum, ?_⟩
    have ha_norm : ((∑' x : V, ‖a x‖₊ ^ q.toReal) ^ (1 / q.toReal) : ℝ) = ‖a‖ := by
      rw [lp.norm_eq_tsum_rpow hq_pos, NNReal.coe_tsum]; simp
    have hb_norm : ((∑' x : V, ‖b x‖₊ ^ p.toReal) ^ (1 / p.toReal) : ℝ) = ‖b‖ := by
      rw [lp.norm_eq_tsum_rpow hp_pos, NNReal.coe_tsum]; simp
    have hreal := NNReal.coe_le_coe.2 hnn_le
    rw [NNReal.coe_tsum, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow,
      ha_norm, hb_norm] at hreal
    simpa using hreal

/-- Symbolic trace formula and $\ell^1(V)$ integrability for nuclear pseudo-differential
operators $A : \ell^p(V) \to \ell^p(V)$ ($1 \le p < \infty$): the diagonal symbol integral
$x \mapsto \int_{\Omega \times \mathbb{R}} q^{h_\omega(x)} \sigma(x, \omega, s)\,
d(\nu_o \otimes \mu)$ belongs to $\ell^1(V)$ and its sum over $x \in V$ equals the nuclear trace
$\mathrm{Tr}(A)$. -/
theorem corollary_nuclear_trace_symbol {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    (hTree : T.IsTree) (o : V) {q : ℕ} (hq : 1 ≤ q)
    {σ : V → T.TreeBoundary × ℝ → ℂ}
    (hσ : ∀ x, Integrable (σ x) (treePhaseMeasure T q o))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (A : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p)
    (hA : RepresentsPseudoDiffOp T o q σ A)
    (hAnuc : A ∈ TauCeti.nuclearOperators ℂ
      (lp (fun _ : V ↦ ℂ) p) (lp (fun _ : V ↦ ℂ) p)) :
    Memℓp (fun x : V ↦
        ∫ p, (q : ℂ) ^ (T.treeBusemann o p.1 x : ℂ) * σ x p ∂(treePhaseMeasure T q o)) 1 ∧
      Summable (fun x : V ↦
        ∫ p, (q : ℂ) ^ (T.treeBusemann o p.1 x : ℂ) * σ x p ∂(treePhaseMeasure T q o)) ∧
      NormedSpace.nuclearTrace ℂ
        ((TauCeti.hasMetricApproximationProperty_lp (𝕜 := ℂ) (ι := V)
          hp).hasBoundedApproximationProperty.hasApproximationProperty)
        A =
        ∑' x : V,
          ∫ p, (q : ℂ) ^ (T.treeBusemann o p.1 x : ℂ) * σ x p ∂(treePhaseMeasure T q o) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  let p' : ℝ≥0∞ := p.conjExponent
  have hpp' : p.HolderConjugate p' := ENNReal.HolderConjugate.conjExponent hp1
  have hp'1 : Fact (1 ≤ p') := ⟨ENNReal.HolderConjugate.one_le p' p⟩
  have hp'p : p'.HolderConjugate p := hpp'.symm
  obtain ⟨g, f, hgf, hK_exp⟩ :=
    (theorem_nuclear_iff_kernel_expansion (p₁' := p') T hTree o hq hσ hp A hA).1 hAnuc
  obtain ⟨hsum_diag, htr_diag⟩ := lp.nuclearTrace_eq_tsum_single hp
    ((TauCeti.hasMetricApproximationProperty_lp (𝕜 := ℂ) (ι := V)
      hp).hasBoundedApproximationProperty.hasApproximationProperty)
    hAnuc
  have hdiag_eq : (fun x : V ↦
      ∫ p, (q : ℂ) ^ (T.treeBusemann o p.1 x : ℂ) * σ x p ∂(treePhaseMeasure T q o)) =
      fun x : V ↦ A (lp.single p x 1) x := by
    ext x
    rw [hA.apply_single x x, pseudoDiffKernel_diag_eq T o hq σ x]
  have hdouble : Summable fun z : ℕ × V ↦ g z.1 z.2 * f z.1 z.2 := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun k ↦ (summable_mul_of_holder_lp hp (g k) (f k)).1, ?_⟩)
    exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ (summable_mul_of_holder_lp hp (g k) (f k)).2) hgf
  have hnorm_x : Summable fun x : V ↦ ∑' k : ℕ, ‖f k x * g k x‖ := by
    have h1 := (((Equiv.sigmaEquivProd V ℕ).hasSum_iff.2 hdouble.norm.prod_symm.hasSum).sigma
      fun x ↦ (hdouble.norm.prod_symm.prod_factor x).hasSum).summable
    refine h1.congr fun x ↦ tsum_congr fun k ↦ ?_
    change ‖g k x * f k x‖ = ‖f k x * g k x‖
    rw [norm_mul, norm_mul, mul_comm]
  have hnorm_sum : Summable fun x : V ↦ ‖A (lp.single p x 1) x‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hnorm_x
    have hstep : A (lp.single p x 1) x = ∑' k, f k x * g k x := by
      rw [hA.apply_single x x, hK_exp x x]
    rw [hstep]
    have hsumm : Summable fun k : ℕ ↦ ‖f k x * g k x‖ := by
      have h1 := hdouble.norm.prod_symm.prod_factor x
      refine h1.congr fun k ↦ ?_
      change ‖g k x * f k x‖ = ‖f k x * g k x‖
      rw [norm_mul, norm_mul, mul_comm]
    exact norm_tsum_le_tsum_norm hsumm
  rw [hdiag_eq]
  refine ⟨?_, hsum_diag, htr_diag⟩
  have h1_pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h1_pos]
  simpa using hnorm_sum

end Papers.arxiv_2111_11685

end
