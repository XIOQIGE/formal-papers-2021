module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Nirupam Ghosh, "Bohr type
   inequality for {C}es\'{a}ro and {B}ernardi integral operator on simply connected domain",
   arXiv:2106.10735, https://arxiv.org/abs/2106.10735. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrRadius.ShiftedDisc

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bernardi Integral Operator: Integral Representation and Radial Modulus Bounds

Formalization of the Bernardi integral operator definitions, radial integral representation,
majorant series, and sharp radial modulus bounds from Section 1 of Vasudevarao Allu and Nirupam
Ghosh, *Bohr type inequality for Cesáro and Bernardi integral operator on simply connected domain*
(`arXiv:2106.10735`), proved under standard Lean axioms.

For a holomorphic function $f(z) = \sum_{n=m}^{\infty} a_n z^n$ on the unit disc $\mathbb{D}$ and
real weight $\beta > -m$, the Bernardi integral operator is
$$\mathcal{L}_{\beta} f(z) = (1 + \beta) \sum_{n=m}^{\infty} \frac{a_n}{\beta + n} z^n
  = (1 + \beta) \int_0^1 f(t z) t^{\beta - 1} \, dt.$$
For $f \in \mathcal{B}(\mathbb{D})$ vanishing to order $m$ at $0$, the Bernardi series satisfies
$|\sum_{n=m}^{\infty} \frac{a_n}{\beta + n} z^n| \le \frac{|z|^m}{m + \beta}$ and the operator
satisfies $|\mathcal{L}_{\beta} f(z)| \le |1 + \beta| \frac{|z|^m}{m + \beta}$.

## Main declarations

- `Papers.arxiv_2106_10735.bernardiSeries`, `Papers.arxiv_2106_10735.bernardiSeries_def`,
  `Papers.arxiv_2106_10735.bernardiOp`, `Papers.arxiv_2106_10735.bernardiOp_def`: the Bernardi
  series and integral operator $\mathcal{L}_{\beta}$.
- `Papers.arxiv_2106_10735.bernardiMajorant`, `Papers.arxiv_2106_10735.bernardiMajorant_def`,
  `Papers.arxiv_2106_10735.bernardiMajorant_zero_zero`,
  `Papers.arxiv_2106_10735.bernardiMajorant_zero_of_pos`,
  `Papers.arxiv_2106_10735.bernardiMajorant_nonneg`,
  `Papers.arxiv_2106_10735.summable_bernardiMajorant`: the Bernardi majorant series, boundary
  values at $r = 0$, nonnegativity, and summability on $[0, 1)$.
- `Papers.arxiv_2106_10735.hasSum_bernardiSeries`,
  `Papers.arxiv_2106_10735.bernardiSeries_eq_integral`,
  `Papers.arxiv_2106_10735.bernardiOp_eq_integral`: power-series convergence and radial integral
  representations.
- `Papers.arxiv_2106_10735.norm_bernardiSeries_le`,
  `Papers.arxiv_2106_10735.norm_bernardiOp_le`,
  `Papers.arxiv_2106_10735.norm_bernardiOp_le_of_neg_one_le`,
  `Papers.arxiv_2106_10735.not_norm_bernardiOp_le_without_abs`: radial modulus bounds, sharp
  repair with $|1 + \beta|$ (or $-1 \le \beta$), and explicit counterexample showing that the
  unsigned factor $(1 + \beta)$ fails for $-m < \beta < -1$.

## Source correspondence

In `main.tex`:

- Section 1 Bernardi integral operator definition and radial modulus estimates (lines 302--314):
  `bernardiSeries`, `bernardiOp`, `bernardiMajorant`, `bernardiSeries_eq_integral`,
  `bernardiOp_eq_integral`, `norm_bernardiSeries_le`, `norm_bernardiOp_le`,
  `norm_bernardiOp_le_of_neg_one_le`, `not_norm_bernardiOp_le_without_abs`.

## Formalization Notes

At `main.tex:309`, the radial modulus inequality is written as
$|\mathcal{L}_{\beta} f(z)| \le (1 + \beta) r^m / (m + \beta)$ under only the standing condition
$\beta > -m$. When $m \ge 2$ and $-m < \beta < -1$, the right-hand side is negative while the
left-hand side is nonnegative. `not_norm_bernardiOp_le_without_abs` exhibits the explicit
counterexample $m = 2$, $\beta = -3/2$, $f(w) = w^2$, $z = 1/2$; the sharp repairs are
`norm_bernardiOp_le` (with $|1 + \beta|$ for all $\beta > -m$) and
`norm_bernardiOp_le_of_neg_one_le` (for $-1 \le \beta$).
-/

public section

namespace Papers.arxiv_2106_10735

open Complex PaperLib.Complex Filter MeasureTheory Metric Set Topology

/-! ### Bernardi series, integral operator, and majorant series -/

/-- The Bernardi series $\sum_{n=0}^{\infty} \frac{a_{n+m}}{\beta + n + m} z^{n+m}$ associated to
a holomorphic function `f` at the origin with vanishing order `m` and weight `β`. -/
noncomputable def bernardiSeries (m : ℕ) (β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, taylorCoeffZero f (n + m) / (((n + m : ℕ) : ℂ) + (β : ℂ)) * z ^ (n + m)

/-- Definitional formula for `bernardiSeries`. -/
theorem bernardiSeries_def (m : ℕ) (β : ℝ) (f : ℂ → ℂ) :
    bernardiSeries m β f = fun z ↦
      ∑' n : ℕ, taylorCoeffZero f (n + m) / (((n + m : ℕ) : ℂ) + (β : ℂ)) * z ^ (n + m) := by
  rfl

/-- The Bernardi integral operator
$\mathcal{L}_{\beta} f(z) = (1 + \beta) \sum_{n=0}^{\infty} \frac{a_{n+m}}{\beta + n + m} z^{n+m}$.
-/
noncomputable def bernardiOp (m : ℕ) (β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((1 + β : ℝ) : ℂ) * bernardiSeries m β f z

/-- Definitional formula for `bernardiOp`. -/
theorem bernardiOp_def (m : ℕ) (β : ℝ) (f : ℂ → ℂ) :
    bernardiOp m β f = fun z ↦ ((1 + β : ℝ) : ℂ) * bernardiSeries m β f z := by
  rfl

/-- The Bernardi majorant series
$\sum_{n=0}^{\infty} \frac{|a_{n+m}|}{\beta + n + m} r^{n+m}$. -/
noncomputable def bernardiMajorant (m : ℕ) (β : ℝ) (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ‖taylorCoeffZero f (n + m)‖ / (((n + m : ℕ) : ℝ) + β) * r ^ (n + m)

/-- Definitional formula for `bernardiMajorant`. -/
theorem bernardiMajorant_def (m : ℕ) (β : ℝ) (f : ℂ → ℂ) :
    bernardiMajorant m β f = fun r ↦
      ∑' n : ℕ, ‖taylorCoeffZero f (n + m)‖ / (((n + m : ℕ) : ℝ) + β) * r ^ (n + m) := by
  rfl

/-- At `r = 0` with `m = 0`, `bernardiMajorant 0 β f 0 = ‖f 0‖ / β`. -/
theorem bernardiMajorant_zero_zero (β : ℝ) (f : ℂ → ℂ) :
    bernardiMajorant 0 β f 0 = ‖f 0‖ / β := by
  rw [bernardiMajorant_def]
  refine (tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]).trans ?_
  simp [taylorCoeffZero_zero]

/-- At `r = 0` with `1 ≤ m`, `bernardiMajorant m β f 0 = 0`. -/
theorem bernardiMajorant_zero_of_pos {m : ℕ} (hm : 1 ≤ m) (β : ℝ) (f : ℂ → ℂ) :
    bernardiMajorant m β f 0 = 0 := by
  rw [bernardiMajorant_def]
  have h0 : ∀ n : ℕ, (0 : ℝ) ^ (n + m) = 0 := fun n ↦ zero_pow (by omega)
  simp [h0]

/-- Nonnegativity of `bernardiMajorant` for `0 < (m : ℝ) + β` and `0 ≤ r`. -/
theorem bernardiMajorant_nonneg {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) (f : ℂ → ℂ) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ bernardiMajorant m β f r := by
  rw [bernardiMajorant_def]
  refine tsum_nonneg fun n ↦ ?_
  have hden : 0 < ((n + m : ℕ) : ℝ) + β := by push_cast; linarith
  exact mul_nonneg (div_nonneg (norm_nonneg _) hden.le) (pow_nonneg hr _)

/-- Summability of the Bernardi majorant series for `f` holomorphic on `Metric.ball 0 1`,
`0 < (m : ℝ) + β`, and `r ∈ [0, 1)`. -/
theorem summable_bernardiMajorant {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + m)‖ / (((n + m : ℕ) : ℝ) + β) * r ^ (n + m)) := by
  have hmaj := (summable_majorantSeries_term hf hr).comp_injective
    (add_left_injective m)
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (hmaj.mul_left (((m : ℝ) + β)⁻¹))
  · have hden : 0 < ((n + m : ℕ) : ℝ) + β := by push_cast; linarith
    exact mul_nonneg (div_nonneg (norm_nonneg _) hden.le) (pow_nonneg hr.1 _)
  · have hden : (m : ℝ) + β ≤ ((n + m : ℕ) : ℝ) + β := by push_cast; linarith
    have hrn : 0 ≤ r ^ (n + m) := pow_nonneg hr.1 _
    calc ‖taylorCoeffZero f (n + m)‖ / (((n + m : ℕ) : ℝ) + β) * r ^ (n + m)
        ≤ ‖taylorCoeffZero f (n + m)‖ / ((m : ℝ) + β) * r ^ (n + m) := by gcongr
      _ = ((m : ℝ) + β)⁻¹ * (‖taylorCoeffZero f (n + m)‖ * r ^ (n + m)) := by ring

/-- Convergent power series of `bernardiSeries m β f z` for `z ∈ Metric.ball 0 1`. -/
theorem hasSum_bernardiSeries {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + m) / (((n + m : ℕ) : ℂ) + (β : ℂ)) * z ^ (n + m))
      (bernardiSeries m β f z) := by
  rw [bernardiSeries_def]
  refine Summable.hasSum (Summable.of_norm_bounded
    (summable_bernardiMajorant hβ hf ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩) fun n ↦ ?_)
  have hden : 0 < ((n + m : ℕ) : ℝ) + β := by push_cast; linarith
  have hcast : (((n + m : ℕ) : ℂ) + (β : ℂ)) = ((((n + m : ℕ) : ℝ) + β : ℝ) : ℂ) := by
    push_cast; rfl
  rw [norm_mul, norm_div, hcast, norm_real, Real.norm_of_nonneg hden.le, norm_pow]

/-- Integral representation of the Bernardi series: for `f` holomorphic on `Metric.ball 0 1` with
`taylorCoeffZero f k = 0` for `k < m`, `0 < (m : ℝ) + β`, and `z ∈ Metric.ball 0 1`,
`bernardiSeries m β f z = ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) * ((t ^ (β - 1) : ℝ) : ℂ)`. -/
theorem bernardiSeries_eq_integral {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hvan : ∀ k < m, taylorCoeffZero f k = 0) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    bernardiSeries m β f z =
      ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) * ((t ^ (β - 1) : ℝ) : ℂ) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let c : ℕ → ℂ := fun n ↦ taylorCoeffZero f (n + m) * z ^ (n + m)
  have hterm_norm : Summable (fun n : ℕ ↦ ‖c n‖ / (((n + m : ℕ) : ℝ) + β)) := by
    refine (summable_bernardiMajorant hβ hf ⟨norm_nonneg z, hz1⟩).congr fun n ↦ ?_
    dsimp only [c]; rw [norm_mul, norm_pow]; ring
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ c n * ((t ^ (((n + m : ℕ) : ℝ) + β - 1) : ℝ) : ℂ))
        (f ((t : ℂ) * z) * ((t ^ (β - 1) : ℝ) : ℂ)) := by
    intro t ht
    have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz1
    have hf_shift : HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + m) * ((t : ℂ) * z) ^ (n + m))
        (f ((t : ℂ) * z)) := by
      have hs := (hasSum_nat_add_iff' m).mpr (hasSum_taylorCoeffZero_mul_pow hf htz)
      have hzero : ∑ i ∈ Finset.range m, taylorCoeffZero f i * ((t : ℂ) * z) ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hvan i (Finset.mem_range.mp hi)]
      rwa [hzero, sub_zero] at hs
    refine (hf_shift.mul_right ((t ^ (β - 1) : ℝ) : ℂ)).congr_fun fun n ↦ ?_
    dsimp only [c]
    have hpow : t ^ (((n + m : ℕ) : ℝ) + β - 1) = t ^ (n + m) * t ^ (β - 1) := by
      rw [show ((n + m : ℕ) : ℝ) + β - 1 = ((n + m : ℕ) : ℝ) + (β - 1) by ring,
        Real.rpow_add ht.1, Real.rpow_natCast]
    rw [hpow]; push_cast; ring
  have hint : ∀ n : ℕ,
      Integrable (fun t : ℝ ↦ c n * ((t ^ (((n + m : ℕ) : ℝ) + β - 1) : ℝ) : ℂ))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro n
    have hexp : -1 < ((n + m : ℕ) : ℝ) + β - 1 := by push_cast; linarith
    have hint_real : IntervalIntegrable (fun t : ℝ ↦ t ^ (((n + m : ℕ) : ℝ) + β - 1))
        volume 0 1 := intervalIntegral.intervalIntegrable_rpow' hexp
    have hint_ioc : IntegrableOn (fun t : ℝ ↦ t ^ (((n + m : ℕ) : ℝ) + β - 1))
        (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_real
    exact hint_ioc.ofReal.const_mul (c n)
  have hsum_int : Summable (fun n : ℕ ↦
      ∫ t : ℝ, ‖c n * ((t ^ (((n + m : ℕ) : ℝ) + β - 1) : ℝ) : ℂ)‖
        ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine hterm_norm.congr fun n ↦ ?_
    have hden : 0 < ((n + m : ℕ) : ℝ) + β := by push_cast; linarith
    have hexp : -1 < ((n + m : ℕ) : ℝ) + β - 1 := by linarith
    have hexp1 : ((n + m : ℕ) : ℝ) + β - 1 + 1 = ((n + m : ℕ) : ℝ) + β := by ring
    have hae : (fun t : ℝ ↦ ‖c n * ((t ^ (((n + m : ℕ) : ℝ) + β - 1) : ℝ) : ℂ)‖) =ᵐ[
        volume.restrict (Set.Ioc (0 : ℝ) 1)]
        fun t : ℝ ↦ ‖c n‖ * t ^ (((n + m : ℕ) : ℝ) + β - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    rw [integral_congr_ae hae, integral_const_mul,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hexp), hexp1,
      Real.one_rpow, Real.zero_rpow hden.ne', sub_zero]; ring
  have hswap := hasSum_integral_of_summable_integral_norm hint hsum_int
  rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ (hpt t ht).tsum_eq),
    ← intervalIntegral.integral_of_le zero_le_one] at hswap
  refine (hasSum_bernardiSeries hβ hf hz).unique (hswap.congr_fun fun n ↦ ?_)
  have hden : 0 < ((n + m : ℕ) : ℝ) + β := by push_cast; linarith
  have hexp : -1 < ((n + m : ℕ) : ℝ) + β - 1 := by linarith
  have hexp1 : ((n + m : ℕ) : ℝ) + β - 1 + 1 = ((n + m : ℕ) : ℝ) + β := by ring
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
  have hcast : ∫ t in (0 : ℝ)..1, ((t ^ (((n + m : ℕ) : ℝ) + β - 1) : ℝ) : ℂ) =
      ((∫ t in (0 : ℝ)..1, t ^ (((n + m : ℕ) : ℝ) + β - 1) : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hcast, integral_rpow (Or.inl hexp), hexp1, Real.one_rpow,
    Real.zero_rpow hden.ne', sub_zero]
  dsimp only [c]; push_cast; ring

/-- Integral representation of the Bernardi integral operator:
`bernardiOp m β f z =`
`((1 + β : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) * ((t ^ (β - 1) : ℝ) : ℂ)`. -/
theorem bernardiOp_eq_integral {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hvan : ∀ k < m, taylorCoeffZero f k = 0) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    bernardiOp m β f z =
      ((1 + β : ℝ) : ℂ) * ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) * ((t ^ (β - 1) : ℝ) : ℂ) := by
  dsimp only [bernardiOp]
  rw [bernardiSeries_eq_integral hβ hf hvan hz]

private lemma norm_le_pow_of_vanish_lt {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) {m : ℕ}
    (hvan : ∀ k < m, taylorCoeffZero f k = 0) {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    ‖f w‖ ≤ ‖w‖ ^ m := by
  cases m with
  | zero => simpa using hf.norm_le_one hw
  | succ k =>
    let g : ℂ → ℂ := fun ζ ↦ ∑' j : ℕ, taylorCoeffZero f (j + (k + 1)) * ζ ^ j
    have hg_prop : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun j : ℕ ↦ taylorCoeffZero f (j + (k + 1)) * ζ ^ j) (g ζ) ∧
          (ζ ≠ 0 → ζ ^ (k + 1) * g ζ = f ζ) := by
      intro ζ hζ
      rcases eq_or_ne ζ 0 with rfl | hζ0
      · refine ⟨?_, fun hne ↦ False.elim (hne rfl)⟩
        have hg0 : g 0 = taylorCoeffZero f (k + 1) :=
          (tsum_eq_single 0 fun j hj ↦ by simp [zero_pow hj]).trans (by simp)
        rw [hg0]
        simpa using hasSum_single (f := fun j : ℕ ↦ taylorCoeffZero f (j + (k + 1)) * (0 : ℂ) ^ j) 0
          fun j hj ↦ by simp [zero_pow hj]
      · have hsum_shift : HasSum
            (fun j : ℕ ↦ taylorCoeffZero f (j + (k + 1)) * ζ ^ (j + (k + 1))) (f ζ) := by
          have hs := (hasSum_nat_add_iff' (k + 1)).mpr
            (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hζ)
          have hzero : ∑ i ∈ Finset.range (k + 1), taylorCoeffZero f i * ζ ^ i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by simp [hvan i (Finset.mem_range.mp hi)]
          rwa [hzero, sub_zero] at hs
        have hζk0 : ζ ^ (k + 1) ≠ 0 := pow_ne_zero _ hζ0
        have hdiv : HasSum (fun j : ℕ ↦ taylorCoeffZero f (j + (k + 1)) * ζ ^ j)
            ((ζ ^ (k + 1))⁻¹ * f ζ) :=
          (hsum_shift.mul_left (ζ ^ (k + 1))⁻¹).congr_fun fun j ↦ by
            rw [pow_add ζ j (k + 1)]
            calc taylorCoeffZero f (j + (k + 1)) * ζ ^ j
                = taylorCoeffZero f (j + (k + 1)) * ζ ^ j * ((ζ ^ (k + 1))⁻¹ * ζ ^ (k + 1)) := by
                  rw [inv_mul_cancel₀ hζk0, mul_one]
              _ = (ζ ^ (k + 1))⁻¹ * (taylorCoeffZero f (j + (k + 1)) * (ζ ^ j * ζ ^ (k + 1))) := by
                  ring
        have hgz : g ζ = (ζ ^ (k + 1))⁻¹ * f ζ := hdiv.tsum_eq
        refine ⟨hgz ▸ hdiv, fun _ ↦ ?_⟩
        rw [hgz, mul_inv_cancel_left₀ hζk0]
    have hg_analytic : AnalyticOnNhd ℂ g (Metric.ball 0 1) := by
      have hrad : (1 : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ
          (fun j ↦ taylorCoeffZero f (j + (k + 1)))).radius := by
        refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
        have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
          exact_mod_cast hρ
        have hlim : Tendsto (fun j : ℕ ↦ ‖taylorCoeffZero f (j + (k + 1)) * ((ρ : ℝ) : ℂ) ^ j‖)
            atTop (𝓝 0) := by
          simpa [Nat.cofinite_eq_atTop] using
            (hg_prop _ hmem).1.summable.tendsto_cofinite_zero.norm
        obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
        exact FormalMultilinearSeries.le_radius_of_bound _ C fun j ↦ by
          simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
            Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
            mem_closedBall_zero_iff.mp (hC ⟨j, rfl⟩)
      have hp : HasFPowerSeriesOnBall g
          (FormalMultilinearSeries.ofScalars ℂ (fun j ↦ taylorCoeffZero f (j + (k + 1)))) 0 1 :=
        { r_le := hrad
          r_pos := zero_lt_one
          hasSum := fun {y} hy ↦ by
            have hy1 : y ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal 1) := by simpa using hy
            rw [Metric.eball_ofReal] at hy1
            rw [zero_add]
            exact (hg_prop y hy1).1.congr_fun fun j ↦ by
              rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
      have hball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
        simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)
      rw [← hball]; exact hp.analyticOnNhd
    have hg_cont : ContinuousOn g (Metric.ball 0 1) := hg_analytic.continuousOn
    have hg_le : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1 := by
      intro ζ hζ
      have hsub : ∀ R ∈ Set.Ioo ‖ζ‖ 1, ‖g ζ‖ ≤ R⁻¹ ^ (k + 1) := by
        intro R hR
        have hR0 : 0 < R := (norm_nonneg ζ).trans_lt hR.1
        have hζ_cball : ζ ∈ Metric.closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr hR.1.le
        have hsub_ball : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 :=
          Metric.closedBall_subset_ball hR.2
        have hg_dc : DiffContOnCl ℂ g (Metric.closedBall (0 : ℂ) R) :=
          ⟨hg_analytic.differentiableOn.mono hsub_ball,
            (hg_cont.mono hsub_ball).mono isClosed_closedBall.closure_subset⟩
        refine Complex.norm_le_of_forall_mem_frontier_norm_le
          (U := Metric.closedBall (0 : ℂ) R) Metric.isBounded_closedBall
          hg_dc (fun ξ hξ ↦ ?_) (subset_closure hζ_cball)
        rw [frontier_closedBall _ hR0.ne', Metric.mem_sphere, dist_zero_right] at hξ
        have hξ0 : ξ ≠ 0 := by intro h0; simp [h0] at hξ; linarith
        have hξ_ball : ξ ∈ Metric.ball (0 : ℂ) 1 := hsub_ball (by simp [hξ])
        have hmul_eq := (hg_prop ξ hξ_ball).2 hξ0
        have hnorm_eq : R ^ (k + 1) * ‖g ξ‖ = ‖f ξ‖ := by rw [← hmul_eq, norm_mul, norm_pow, hξ]
        have hle1 : R ^ (k + 1) * ‖g ξ‖ ≤ 1 := hnorm_eq ▸ hf.norm_le_one hξ_ball
        calc ‖g ξ‖ = (R ^ (k + 1))⁻¹ * (R ^ (k + 1) * ‖g ξ‖) := by
              rw [inv_mul_cancel_left₀ (pow_ne_zero _ hR0.ne')]
          _ ≤ (R ^ (k + 1))⁻¹ * 1 := by gcongr
          _ = R⁻¹ ^ (k + 1) := by rw [mul_one, inv_pow]
      by_contra! hgt
      have hlim : Tendsto (fun R : ℝ ↦ (R ^ (k + 1))⁻¹) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ (k + 1))⁻¹) :=
        ((tendsto_id.mono_left nhdsWithin_le_nhds).pow (k + 1)).inv₀ (by norm_num)
      rw [one_pow, inv_one] at hlim
      have hev : ∀ᶠ R : ℝ in 𝓝[<] 1, R ∈ Set.Ioo ‖ζ‖ 1 ∧ (R ^ (k + 1))⁻¹ < ‖g ζ‖ := by
        filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hζ),
          hlim.eventually (Iio_mem_nhds hgt)] with R hR1 hR2
        exact ⟨hR1, hR2⟩
      obtain ⟨R, hR1, hR2⟩ := hev.exists
      have hR_le := hsub R hR1
      rw [inv_pow] at hR_le
      linarith
    rcases eq_or_ne w 0 with rfl | hw0
    · have hf0 : f 0 = 0 := by simpa [taylorCoeffZero_zero] using hvan 0 (Nat.succ_pos k)
      simp [hf0]
    · rw [← (hg_prop w hw).2 hw0, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg w) _) (hg_le w hw)

/-- Sharp radial modulus bound for `bernardiSeries` on `ℬ(Metric.ball 0 1)` when `f` vanishes to
order `m` at `0`: `‖bernardiSeries m β f z‖ ≤ ‖z‖ ^ m / (m + β)`. -/
theorem norm_bernardiSeries_le {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f)
    (hvan : ∀ k < m, taylorCoeffZero f k = 0) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    ‖bernardiSeries m β f z‖ ≤ ‖z‖ ^ m / ((m : ℝ) + β) := by
  rw [bernardiSeries_eq_integral hβ hf.differentiableOn hvan hz,
    intervalIntegral.integral_of_le zero_le_one]
  have hint_rhs : IntegrableOn (fun t : ℝ ↦ ‖z‖ ^ m * t ^ ((m : ℝ) + β - 1))
      (Set.Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul (‖z‖ ^ m)
  have hle : ‖∫ t : ℝ in Set.Ioc 0 1, f ((t : ℂ) * z) * ((t ^ (β - 1) : ℝ) : ℂ)‖ ≤
      ∫ t : ℝ in Set.Ioc 0 1, ‖z‖ ^ m * t ^ ((m : ℝ) + β - 1) := by
    refine (norm_integral_le_of_norm_le hint_rhs ?_).trans_eq rfl
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    calc ‖f ((t : ℂ) * z)‖ * t ^ (β - 1)
        ≤ ‖(t : ℂ) * z‖ ^ m * t ^ (β - 1) :=
          mul_le_mul_of_nonneg_right (norm_le_pow_of_vanish_lt hf hvan htz)
            (Real.rpow_nonneg ht.1.le _)
      _ = ‖z‖ ^ m * (t ^ (m : ℝ) * t ^ (β - 1)) := by
          rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le, mul_pow, ← Real.rpow_natCast]
          ring
      _ = ‖z‖ ^ m * t ^ ((m : ℝ) + β - 1) := by
          rw [← Real.rpow_add ht.1, show (m : ℝ) + (β - 1) = (m : ℝ) + β - 1 by ring]
  refine hle.trans_eq ?_
  have hexp1 : (m : ℝ) + β - 1 + 1 = (m : ℝ) + β := by ring
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)), hexp1, Real.one_rpow, Real.zero_rpow hβ.ne', sub_zero]
  ring

/-- Sharp radial modulus bound for the Bernardi integral operator `bernardiOp m β f z` on
`ℬ(Metric.ball 0 1)` when `f` vanishes to order `m` at `0`:
`‖bernardiOp m β f z‖ ≤ |1 + β| * ‖z‖ ^ m / (m + β)`. -/
theorem norm_bernardiOp_le {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f)
    (hvan : ∀ k < m, taylorCoeffZero f k = 0) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    ‖bernardiOp m β f z‖ ≤ |1 + β| * ‖z‖ ^ m / ((m : ℝ) + β) := by
  rw [bernardiOp_def, norm_mul, norm_real, Real.norm_eq_abs]
  calc |1 + β| * ‖bernardiSeries m β f z‖
      ≤ |1 + β| * (‖z‖ ^ m / ((m : ℝ) + β)) :=
        mul_le_mul_of_nonneg_left (norm_bernardiSeries_le hβ hf hvan hz) (abs_nonneg _)
    _ = |1 + β| * ‖z‖ ^ m / ((m : ℝ) + β) := by ring

/-- Sharp radial modulus bound for the Bernardi integral operator `bernardiOp m β f z` on
`ℬ(Metric.ball 0 1)` when `f` vanishes to order `m` at `0` and `-1 ≤ β`:
`‖bernardiOp m β f z‖ ≤ (1 + β) * ‖z‖ ^ m / (m + β)`. -/
theorem norm_bernardiOp_le_of_neg_one_le {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β)
    (hβ1 : -1 ≤ β) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f)
    (hvan : ∀ k < m, taylorCoeffZero f k = 0) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    ‖bernardiOp m β f z‖ ≤ (1 + β) * ‖z‖ ^ m / ((m : ℝ) + β) := by
  have h := norm_bernardiOp_le hβ hf hvan hz
  rwa [abs_of_nonneg (by linarith)] at h

/-- Counterexample showing that without `|1 + β|` (or `-1 ≤ β`), the radial modulus inequality
`‖bernardiOp m β f z‖ ≤ (1 + β) * (‖z‖ ^ m / (m + β))` fails for `m = 2`, `β = -3 / 2`,
`f w = w ^ 2`, and `z = 1 / 2`. -/
theorem not_norm_bernardiOp_le_without_abs :
    ∃ (m : ℕ) (β : ℝ) (f : ℂ → ℂ) (z : ℂ),
      0 < (m : ℝ) + β ∧ IsBoundedAnalyticOn (Metric.ball 0 1) f ∧
      (∀ k < m, taylorCoeffZero f k = 0) ∧ z ∈ Metric.ball (0 : ℂ) 1 ∧
      (1 + β) * (‖z‖ ^ m / ((m : ℝ) + β)) < ‖bernardiOp m β f z‖ := by
  have hcoeff : ∀ k : ℕ, taylorCoeffZero (fun w : ℂ ↦ w ^ 2) k = if k = 2 then 1 else 0 := by
    intro k
    refine taylorCoeffZero_eq_of_hasSum_on_ball (a := fun n ↦ if n = 2 then (1 : ℂ) else 0)
      (fun w _ ↦ ?_) k
    simpa using hasSum_single (f := fun n : ℕ ↦ (if n = 2 then (1 : ℂ) else 0) * w ^ n) 2
      fun n hn ↦ by simp [hn]
  refine ⟨2, -(3 / 2 : ℝ), fun w ↦ w ^ 2, (1 / 2 : ℂ), by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [isBoundedAnalyticOn_iff]
    refine ⟨(differentiable_id.pow 2).differentiableOn, fun w hw ↦ ?_⟩
    rw [mem_closedBall_zero_iff, norm_pow]
    have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.mp hw).le
    nlinarith [norm_nonneg w]
  · intro k hk
    rw [hcoeff k]
    simp [show k ≠ 2 by omega]
  · rw [mem_ball_zero_iff]
    norm_num
  · have hser : bernardiSeries 2 (-(3 / 2 : ℝ)) (fun w ↦ w ^ 2) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [bernardiSeries_def]
      refine (tsum_eq_single 0 fun n hn ↦ ?_).trans ?_
      · rw [hcoeff (n + 2)]
        simp [hn]
      · rw [hcoeff (0 + 2)]
        norm_num
    have hop : bernardiOp 2 (-(3 / 2 : ℝ)) (fun w ↦ w ^ 2) (1 / 2 : ℂ) = -(1 / 4 : ℂ) := by
      dsimp only [bernardiOp]
      rw [hser]
      norm_num
    rw [hop]
    norm_num

end Papers.arxiv_2106_10735
