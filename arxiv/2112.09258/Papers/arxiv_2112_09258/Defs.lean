module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavel B. Dubovski and Jeffrey Slepoi,
"Dual Approach as Empirical Reliability for Fractional Differential Equations",
arXiv:2112.09258 (v1), https://arxiv.org/abs/2112.09258 (published in Journal of Physics:
Conference Series 2099 (2021) 012004, DOI: 10.1088/174206596/2099/1/012004).
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.CaputoLimit

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Paper-Indexed Caputo Fractional Derivatives and Quasilinear Fractional Equations

Formalizes the paper-indexed left-sided Caputo fractional derivative $D^\alpha f(t)$ anchored at
$0$ with integer order ceiling $n = \lfloor \alpha \rfloor + 1$, its interval-integral
representation, its integer-order deviation limit as $\alpha = n - \delta \to n^-$
($\delta \to 0^+$), and the quasilinear Caputo fractional differential equation framework
$$\sum_{i} K_i(u(x), x)\, D^{\alpha_i} u(x) + f(x) = g(u(x))$$
from Pavel B. Dubovski and Jeffrey Slepoi, *Dual Approach as Empirical Reliability for Fractional
Differential Equations* (`arXiv:2112.09258v1`).

## Main declarations

- `Papers.arxiv_2112_09258.caputoOrderCeiling`: integer order ceiling $\lfloor \alpha \rfloor + 1$
  selecting the unique $n \ge 1$ with $n - 1 \le \alpha < n$ for $\alpha \ge 0$.
- `Papers.arxiv_2112_09258.caputoDerivPaper`: paper-indexed left-sided Caputo fractional
  derivative $D^\alpha f(t)$ anchored at $0$, together with algebraic, locality, and
  band-reduction APIs.
- `Papers.arxiv_2112_09258.caputoDerivPaper_eq_mainFD`: equivalence with the singular kernel
  interval integral
  $\frac{1}{\Gamma(n - \alpha)} \int_0^t \frac{f^{(n)}(x)}{(t - x)^{\alpha - n + 1}}\,\mathrm{d}x$
  for $n \ge 1$, $n - 1 \le \alpha < n$, and $t \ge 0$.
- `Papers.arxiv_2112_09258.tendsto_caputoDerivPaper_sub_nhdsGT_zero`: recovery of the
  integer-order derivative $\lim_{\delta \to 0^+} D^{n - \delta} f(t) = f^{(n)}(t)$ for $n \ge 1$
  and $t > 0$.
- `Papers.arxiv_2112_09258.quasilinearCaputoLHS`,
  `Papers.arxiv_2112_09258.quasilinearCaputoResidual`,
  `Papers.arxiv_2112_09258.IsQuasilinearCaputoSolutionOn`: left-hand side operator, residual
  functional, and pointwise solution predicate for quasilinear multi-order Caputo equations,
  together with positive and negative benchmark checks at order $\alpha = 1/2$.

## Source correspondence

* `Dubovski-Slepoi.Reliability_-_Copy.tex` (`arXiv:2112.09258v1`):
  - Equation (1) (`\label{MainFD}`, lines 81–84) and ceiling formula
    $n = \lfloor \alpha \rfloor + 1$ (line 155): `Papers.arxiv_2112_09258.caputoOrderCeiling`,
    `Papers.arxiv_2112_09258.caputoOrderCeiling_def`,
    `Papers.arxiv_2112_09258.caputoOrderCeiling_pos`,
    `Papers.arxiv_2112_09258.one_le_caputoOrderCeiling`,
    `Papers.arxiv_2112_09258.sub_one_le_of_nonneg_caputoOrderCeiling`,
    `Papers.arxiv_2112_09258.lt_caputoOrderCeiling`,
    `Papers.arxiv_2112_09258.caputoOrderCeiling_eq_of_mem_Ico`,
    `Papers.arxiv_2112_09258.caputoDerivPaper`,
    `Papers.arxiv_2112_09258.caputoDerivPaper_def`,
    `Papers.arxiv_2112_09258.caputoDerivPaper_add_of_integrable`,
    `Papers.arxiv_2112_09258.caputoDerivPaper_sub_of_integrable`,
    `Papers.arxiv_2112_09258.caputoDerivPaper_add`,
    `Papers.arxiv_2112_09258.caputoDerivPaper_sub`,
    `Papers.arxiv_2112_09258.caputoDerivPaper_eq_caputoDerivOrder`,
    `Papers.arxiv_2112_09258.caputoDerivPaper_eq_caputoDeriv`,
    `Papers.arxiv_2112_09258.caputoDerivPaper_eq_caputoDerivOrder_two`,
    `Papers.arxiv_2112_09258.caputoDerivPaper_eq_mainFD`,
    `Papers.arxiv_2112_09258.caputoDerivPaper_one_half_id`.
  - Section 4.3 integer-order deviation recovery ($\alpha = n - \delta$ as $\delta \to 0^+$,
    line 255): `Papers.arxiv_2112_09258.tendsto_caputoDerivPaper_sub_nhdsGT_zero`.
  - Equation (2) (`\label{QLEquation}`, lines 95–97, 103–104) and residual definition (line 334):
    `Papers.arxiv_2112_09258.quasilinearCaputoLHS`,
    `Papers.arxiv_2112_09258.quasilinearCaputoLHS_def`,
    `Papers.arxiv_2112_09258.quasilinearCaputoResidual`,
    `Papers.arxiv_2112_09258.quasilinearCaputoResidual_def`,
    `Papers.arxiv_2112_09258.IsQuasilinearCaputoSolutionOn`,
    `Papers.arxiv_2112_09258.isQuasilinearCaputoSolutionOn_iff`,
    `Papers.arxiv_2112_09258.isQuasilinearCaputoSolutionOn_iff_residual_eq_zero`,
    `Papers.arxiv_2112_09258.IsQuasilinearCaputoSolutionOn.mono`,
    `Papers.arxiv_2112_09258.isQuasilinearCaputoSolutionOn_one_half_id`,
    `Papers.arxiv_2112_09258.not_isQuasilinearCaputoSolutionOn_one_half_zero`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_09258

/-! ### Caputo Order Ceiling $\lfloor \alpha \rfloor + 1$ -/

/-- Integer order ceiling $\lfloor \alpha \rfloor + 1 \in \mathbb{N}$ selecting the differentiation
order for a real fractional order $\alpha$. For $\alpha \ge 0$, this is the unique positive integer
$n$ satisfying $n - 1 \le \alpha < n$. -/
noncomputable def caputoOrderCeiling (α : ℝ) : ℕ :=
  Nat.floor α + 1

/-- Definitional unfolding of `MeasureTheory.caputoOrderCeiling`. -/
lemma caputoOrderCeiling_def (α : ℝ) : caputoOrderCeiling α = Nat.floor α + 1 := rfl

/-- `caputoOrderCeiling α` is strictly positive for every $\alpha \in \mathbb{R}$. -/
@[simp, grind .] theorem caputoOrderCeiling_pos (α : ℝ) : 0 < caputoOrderCeiling α := by
  rw [caputoOrderCeiling_def]
  exact Nat.succ_pos _

/-- `caputoOrderCeiling α` is at least $1$ for every $\alpha \in \mathbb{R}$. -/
theorem one_le_caputoOrderCeiling (α : ℝ) : 1 ≤ caputoOrderCeiling α :=
  Nat.succ_le_of_lt (caputoOrderCeiling_pos α)

/-- For $\alpha \ge 0$, `caputoOrderCeiling α - 1 ≤ α`. -/
theorem sub_one_le_of_nonneg_caputoOrderCeiling {α : ℝ} (hα : 0 ≤ α) :
    (caputoOrderCeiling α : ℝ) - 1 ≤ α := by
  rw [caputoOrderCeiling_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  exact Nat.floor_le hα

/-- Every $\alpha \in \mathbb{R}$ is strictly bounded above by `caputoOrderCeiling α`. -/
theorem lt_caputoOrderCeiling (α : ℝ) : α < (caputoOrderCeiling α : ℝ) := by
  rw [caputoOrderCeiling_def, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one α

/-- Uniqueness of the integer ceiling: if $n \ge 1$ satisfies $n - 1 \le \alpha < n$, then
`caputoOrderCeiling α = n`. -/
theorem caputoOrderCeiling_eq_of_mem_Ico {n : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 ≤ α) (hhi : α < (n : ℝ)) :
    caputoOrderCeiling α = n := by
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hα : 0 ≤ α := (Nat.cast_nonneg (n - 1)).trans (hm_cast.trans_le hlo)
  have hfloor : Nat.floor α = n - 1 := by
    rw [Nat.floor_eq_iff hα]
    exact ⟨hm_cast.trans_le hlo, by linarith⟩
  rw [caputoOrderCeiling_def, hfloor]
  omega

/-! ### Paper-Indexed Left-Sided Caputo Fractional Derivative Anchored at $0$ -/

/-- Left-sided Caputo fractional derivative $D^\alpha f(t)$ of order $\alpha \in \mathbb{R}$
anchored at $0$, defined via `MeasureTheory.caputoDerivOrder` at ceiling
$n = \lfloor \alpha \rfloor + 1$. -/
noncomputable def caputoDerivPaper (α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  caputoDerivOrder (caputoOrderCeiling α) α 0 f t

/-- Definitional unfolding of `MeasureTheory.caputoDerivPaper`. -/
lemma caputoDerivPaper_def (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivPaper α f t = caputoDerivOrder (caputoOrderCeiling α) α 0 f t := rfl

/-- Whenever $t \le 0$, `caputoDerivPaper α f t = 0`. -/
@[grind =] theorem caputoDerivPaper_of_nonpos {α t : ℝ} (ht : t ≤ 0) (f : ℝ → ℝ) :
    caputoDerivPaper α f t = 0 := by
  rw [caputoDerivPaper_def]
  exact caputoDerivOrder_of_le ht f

/-- At the initial point $t = 0$, `caputoDerivPaper α f 0 = 0`. -/
@[simp, grind =] theorem caputoDerivPaper_at_zero (α : ℝ) (f : ℝ → ℝ) :
    caputoDerivPaper α f 0 = 0 :=
  caputoDerivPaper_of_nonpos le_rfl f

/-- `caputoDerivPaper` maps the zero function to `0`. -/
@[simp, grind =] theorem caputoDerivPaper_zero (α t : ℝ) :
    caputoDerivPaper α 0 t = 0 := by
  rw [caputoDerivPaper_def, caputoDerivOrder_zero]

/-- `caputoDerivPaper` commutes with negation. -/
@[simp, grind =] theorem caputoDerivPaper_neg (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivPaper α (-f) t = -caputoDerivPaper α f t := by
  rw [caputoDerivPaper_def, caputoDerivPaper_def, caputoDerivOrder_neg]

/-- `caputoDerivPaper` commutes with scalar multiplication. -/
@[simp, grind =] theorem caputoDerivPaper_const_smul (α c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivPaper α (c • f) t = c * caputoDerivPaper α f t := by
  rw [caputoDerivPaper_def, caputoDerivPaper_def, caputoDerivOrder_const_smul, smul_eq_mul]

/-- `caputoDerivPaper` commutes with left multiplication by a constant. -/
theorem caputoDerivPaper_const_mul (α c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivPaper α (fun x ↦ c * f x) t = c * caputoDerivPaper α f t :=
  caputoDerivPaper_const_smul α c f t

/-- The Caputo fractional derivative `caputoDerivPaper` of any constant function vanishes
identically. -/
@[simp] theorem caputoDerivPaper_const (α c t : ℝ) :
    caputoDerivPaper α (fun _ ↦ c) t = 0 := by
  rw [caputoDerivPaper_def]
  exact caputoDerivOrder_const (one_le_caputoOrderCeiling α) α 0 c t

/-- `caputoDerivPaper α f t` depends only on the values of $f$ on $(0, t)$. -/
theorem caputoDerivPaper_congr {α t : ℝ} {f g : ℝ → ℝ} (h : EqOn f g (Ioo 0 t)) :
    caputoDerivPaper α f t = caputoDerivPaper α g t := by
  rw [caputoDerivPaper_def, caputoDerivPaper_def]
  exact caputoDerivOrder_congr h

/-- Additivity of `caputoDerivPaper` for functions that are $C^n$ on $(0, t)$ with
Riemann–Liouville integrable $n$-th derivatives at $t$, where $n = \lfloor \alpha \rfloor + 1$. -/
theorem caputoDerivPaper_add_of_integrable {α t : ℝ} {f g : ℝ → ℝ}
    (hf_diff : ContDiffOn ℝ (caputoOrderCeiling α) f (Ioo 0 t))
    (hg_diff : ContDiffOn ℝ (caputoOrderCeiling α) g (Ioo 0 t))
    (hf_int : RiemannLiouvilleIntegrable ((caputoOrderCeiling α : ℝ) - α) 0
      (iteratedDeriv (caputoOrderCeiling α) f) t)
    (hg_int : RiemannLiouvilleIntegrable ((caputoOrderCeiling α : ℝ) - α) 0
      (iteratedDeriv (caputoOrderCeiling α) g) t) :
    caputoDerivPaper α (f + g) t = caputoDerivPaper α f t + caputoDerivPaper α g t := by
  rw [caputoDerivPaper_def, caputoDerivPaper_def, caputoDerivPaper_def,
    caputoDerivOrder_def, caputoDerivOrder_def, caputoDerivOrder_def]
  have hcongr : riemannLiouvilleIntegral ((caputoOrderCeiling α : ℝ) - α) 0
      (iteratedDeriv (caputoOrderCeiling α) (f + g)) t =
      riemannLiouvilleIntegral ((caputoOrderCeiling α : ℝ) - α) 0
        (iteratedDeriv (caputoOrderCeiling α) f + iteratedDeriv (caputoOrderCeiling α) g) t := by
    refine riemannLiouvilleIntegral_congr fun x hx ↦ ?_
    exact iteratedDeriv_add
      (hf_diff.contDiffAt (isOpen_Ioo.mem_nhds hx))
      (hg_diff.contDiffAt (isOpen_Ioo.mem_nhds hx))
  rw [hcongr, riemannLiouvilleIntegral_add hf_int hg_int]

/-- Subtractivity of `caputoDerivPaper` for functions that are $C^n$ on $(0, t)$ with
Riemann–Liouville integrable $n$-th derivatives at $t$, where $n = \lfloor \alpha \rfloor + 1$. -/
theorem caputoDerivPaper_sub_of_integrable {α t : ℝ} {f g : ℝ → ℝ}
    (hf_diff : ContDiffOn ℝ (caputoOrderCeiling α) f (Ioo 0 t))
    (hg_diff : ContDiffOn ℝ (caputoOrderCeiling α) g (Ioo 0 t))
    (hf_int : RiemannLiouvilleIntegrable ((caputoOrderCeiling α : ℝ) - α) 0
      (iteratedDeriv (caputoOrderCeiling α) f) t)
    (hg_int : RiemannLiouvilleIntegrable ((caputoOrderCeiling α : ℝ) - α) 0
      (iteratedDeriv (caputoOrderCeiling α) g) t) :
    caputoDerivPaper α (f - g) t = caputoDerivPaper α f t - caputoDerivPaper α g t := by
  have hg_neg : ContDiffOn ℝ (caputoOrderCeiling α) (-g) (Ioo 0 t) := hg_diff.neg
  rw [sub_eq_add_neg, caputoDerivPaper_add_of_integrable hf_diff hg_neg hf_int
    (by
      have hneg : iteratedDeriv (caputoOrderCeiling α) (-g) =
          -iteratedDeriv (caputoOrderCeiling α) g := by
        ext x; exact iteratedDeriv_neg _ g x
      rw [hneg]
      exact hg_int.neg),
    caputoDerivPaper_neg, ← sub_eq_add_neg]

private lemma riemannLiouvilleIntegrable_iteratedDeriv_of_contDiffOn {α t : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (caputoOrderCeiling α) f (Icc 0 t)) :
    RiemannLiouvilleIntegrable ((caputoOrderCeiling α : ℝ) - α) 0
      (iteratedDeriv (caputoOrderCeiling α) f) t := by
  rcases le_or_gt t 0 with ht | ht
  · exact riemannLiouvilleIntegrable_of_le ht _
  · let m := caputoOrderCeiling α
    have hpos : 0 < (m : ℝ) - α := sub_pos.mpr (lt_caputoOrderCeiling α)
    have hcont : ContinuousOn (iteratedDerivWithin m f (Icc 0 t)) (Icc 0 t) :=
      hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc ht)
    have hint := ContinuousOn.riemannLiouvilleIntegrable hpos hcont
    rw [riemannLiouvilleIntegrable_iff] at hint ⊢
    refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht)
      (hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)) (Ioo_subset_Icc_self hx)]

/-- Additivity of `caputoDerivPaper` on functions that are $C^n$ on $[0, t]$, where
$n = \lfloor \alpha \rfloor + 1$. -/
theorem caputoDerivPaper_add {α t : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ (caputoOrderCeiling α) f (Icc 0 t))
    (hg : ContDiffOn ℝ (caputoOrderCeiling α) g (Icc 0 t)) :
    caputoDerivPaper α (f + g) t = caputoDerivPaper α f t + caputoDerivPaper α g t :=
  caputoDerivPaper_add_of_integrable (hf.mono Ioo_subset_Icc_self) (hg.mono Ioo_subset_Icc_self)
    (riemannLiouvilleIntegrable_iteratedDeriv_of_contDiffOn hf)
    (riemannLiouvilleIntegrable_iteratedDeriv_of_contDiffOn hg)

/-- Subtractivity of `caputoDerivPaper` on functions that are $C^n$ on $[0, t]$, where
$n = \lfloor \alpha \rfloor + 1$. -/
theorem caputoDerivPaper_sub {α t : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ (caputoOrderCeiling α) f (Icc 0 t))
    (hg : ContDiffOn ℝ (caputoOrderCeiling α) g (Icc 0 t)) :
    caputoDerivPaper α (f - g) t = caputoDerivPaper α f t - caputoDerivPaper α g t :=
  caputoDerivPaper_sub_of_integrable (hf.mono Ioo_subset_Icc_self) (hg.mono Ioo_subset_Icc_self)
    (riemannLiouvilleIntegrable_iteratedDeriv_of_contDiffOn hf)
    (riemannLiouvilleIntegrable_iteratedDeriv_of_contDiffOn hg)

/-- On the band $n - 1 \le \alpha < n$ with $n \ge 1$, `caputoDerivPaper α f t` coincides with
`caputoDerivOrder n α 0 f t`. -/
theorem caputoDerivPaper_eq_caputoDerivOrder {n : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 ≤ α) (hhi : α < (n : ℝ)) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivPaper α f t = caputoDerivOrder n α 0 f t := by
  rw [caputoDerivPaper_def, caputoOrderCeiling_eq_of_mem_Ico hn hlo hhi]

/-- On the first-order band $0 \le \alpha < 1$, `caputoDerivPaper α f t` coincides with
`caputoDeriv α 0 f t`. -/
theorem caputoDerivPaper_eq_caputoDeriv {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α < 1) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivPaper α f t = caputoDeriv α 0 f t := by
  rw [caputoDerivPaper_eq_caputoDerivOrder le_rfl (by norm_num; exact h0)
    (by norm_num; exact h1), caputoDerivOrder_one]

/-- On the second-order band $1 \le \alpha < 2$, `caputoDerivPaper α f t` coincides with
`caputoDerivOrder 2 α 0 f t`. -/
theorem caputoDerivPaper_eq_caputoDerivOrder_two {α : ℝ}
    (h1 : 1 ≤ α) (h2 : α < 2) (f : ℝ → ℝ) (t : ℝ) :
    caputoDerivPaper α f t = caputoDerivOrder 2 α 0 f t :=
  caputoDerivPaper_eq_caputoDerivOrder (by omega) (by norm_num; exact h1)
    (by norm_num; exact h2) f t

/-- Interval-integral representation of `caputoDerivPaper`: for $n \ge 1$, $n - 1 \le \alpha < n$,
and $t \ge 0$,
$$D^\alpha f(t) = \frac{1}{\Gamma(n - \alpha)} \int_0^t
  \frac{f^{(n)}(x)}{(t - x)^{\alpha - n + 1}}\,\mathrm{d}x.$$ -/
theorem caputoDerivPaper_eq_mainFD {n : ℕ} {α t : ℝ}
    (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 ≤ α) (hhi : α < (n : ℝ)) (ht : 0 ≤ t) (f : ℝ → ℝ) :
    caputoDerivPaper α f t =
      1 / Real.Gamma ((n : ℝ) - α) *
        ∫ x in (0 : ℝ)..t, iteratedDeriv n f x / (t - x) ^ (α - (n : ℝ) + 1) := by
  rw [caputoDerivPaper_eq_caputoDerivOrder hn hlo hhi, caputoDerivOrder_def,
    riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have htx : 0 < t - x := sub_pos.mpr hx.2
  rw [show (n : ℝ) - α - 1 = -(α - (n : ℝ) + 1) by ring, Real.rpow_neg htx.le, smul_eq_mul]
  ring

/-- **Integer-order deviation limit**: for $n \ge 1$, $t > 0$, and $f^{(n)}$ continuous on
$[0, t]$, as $\delta \to 0^+$, the perturbed fractional derivative $D^{n - \delta} f(t)$ converges
to the classical $n$-th derivative $f^{(n)}(t)$. -/
theorem tendsto_caputoDerivPaper_sub_nhdsGT_zero {n : ℕ} {t : ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (ht : 0 < t) (hf : ContinuousOn (iteratedDeriv n f) (Icc 0 t)) :
    Tendsto (fun δ : ℝ ↦ caputoDerivPaper ((n : ℝ) - δ) f t)
      (𝓝[>] 0) (𝓝 (iteratedDeriv n f t)) := by
  have hsub : Tendsto (fun δ : ℝ ↦ (n : ℝ) - δ) (𝓝[>] 0) (𝓝[<] (n : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun δ : ℝ ↦ (n : ℝ) - δ) (𝓝 0) (𝓝 (n : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (n : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact sub_lt_self (n : ℝ) hδ
  have hcomp : Tendsto (fun δ : ℝ ↦ caputoDerivOrder n ((n : ℝ) - δ) 0 f t)
      (𝓝[>] 0) (𝓝 (iteratedDeriv n f t)) :=
    (tendsto_caputoDerivOrder_nhdsLT ht hf).comp hsub
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  exact (caputoDerivPaper_eq_caputoDerivOrder hn (by linarith [hδ.2])
    (by linarith [hδ.1]) f t).symm

/-- Explicit half-order evaluation on the identity function: for $x \ge 0$,
$D^{1/2} \mathrm{id}(x) = \frac{2}{\sqrt{\pi}} \sqrt{x}$. -/
theorem caputoDerivPaper_one_half_id {x : ℝ} (hx : 0 ≤ x) :
    caputoDerivPaper (1 / 2) id x = 2 / Real.sqrt Real.pi * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [caputoDerivPaper_eq_caputoDeriv (by norm_num) (by norm_num)]
    have hcongr : caputoDeriv (1 / 2) 0 (id : ℝ → ℝ) x =
        caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ (s - 0) ^ (1 : ℝ)) x := by
      rw [caputoDeriv_def, caputoDeriv_def]
      refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
      have heq : (fun u : ℝ ↦ (u - 0) ^ (1 : ℝ)) = id := by
        ext u; simp
      rw [heq]
    rw [hcongr, caputoDeriv_sub_rpow (by norm_num) zero_lt_one hpos]
    have hG32 : Real.Gamma (1 + 1 - 1 / 2 : ℝ) = (1 / 2) * Real.sqrt Real.pi := by
      rw [show (1 + 1 - 1 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by ring,
        Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [hG2, hG32, sub_zero, show (1 - 1 / 2 : ℝ) = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
    field_simp [hpi.ne']

/-! ### Quasilinear Multi-Order Caputo Fractional Differential Equations -/

/-- Left-hand side operator
$$\sum_{i} K_i(u(x), x)\, D^{\alpha_i} u(x) + f(x)$$
of a quasilinear multi-order Caputo fractional differential equation indexed by a finite type
`ι`. -/
noncomputable def quasilinearCaputoLHS {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ i, K i (u x) x * caputoDerivPaper (α i) u x) + f x

/-- Definitional unfolding of `Papers.arxiv_2112_09258.quasilinearCaputoLHS`. -/
lemma quasilinearCaputoLHS_def {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f u : ℝ → ℝ) (x : ℝ) :
    quasilinearCaputoLHS α K f u x =
      (∑ i, K i (u x) x * caputoDerivPaper (α i) u x) + f x := rfl

/-- Whenever $x \le 0$, every fractional derivative term vanishes and
`quasilinearCaputoLHS α K f u x = f x`. -/
@[grind =] theorem quasilinearCaputoLHS_of_nonpos {ι : Type*} [Fintype ι] {x : ℝ} (hx : x ≤ 0)
    (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f u : ℝ → ℝ) :
    quasilinearCaputoLHS α K f u x = f x := by
  rw [quasilinearCaputoLHS_def]
  simp [caputoDerivPaper_of_nonpos hx]

/-- At the initial point $x = 0$, `quasilinearCaputoLHS α K f u 0 = f 0`. -/
@[simp, grind =] theorem quasilinearCaputoLHS_at_zero {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f u : ℝ → ℝ) :
    quasilinearCaputoLHS α K f u 0 = f 0 :=
  quasilinearCaputoLHS_of_nonpos le_rfl α K f u

/-- Pointwise residual $g(u(x)) - \bigl(\sum_i K_i(u(x), x)\, D^{\alpha_i} u(x) + f(x)\bigr)$
measuring the difference between the right-hand and left-hand sides of a quasilinear Caputo
fractional differential equation. -/
noncomputable def quasilinearCaputoResidual {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f g u : ℝ → ℝ) (x : ℝ) : ℝ :=
  g (u x) - quasilinearCaputoLHS α K f u x

/-- Definitional unfolding of `Papers.arxiv_2112_09258.quasilinearCaputoResidual`. -/
lemma quasilinearCaputoResidual_def {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f g u : ℝ → ℝ) (x : ℝ) :
    quasilinearCaputoResidual α K f g u x = g (u x) - quasilinearCaputoLHS α K f u x := rfl

/-- Whenever $x \le 0$, `quasilinearCaputoResidual α K f g u x = g (u x) - f x`. -/
@[grind =] theorem quasilinearCaputoResidual_of_nonpos {ι : Type*} [Fintype ι] {x : ℝ} (hx : x ≤ 0)
    (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f g u : ℝ → ℝ) :
    quasilinearCaputoResidual α K f g u x = g (u x) - f x := by
  rw [quasilinearCaputoResidual_def, quasilinearCaputoLHS_of_nonpos hx]

/-- At the initial point $x = 0$, `quasilinearCaputoResidual α K f g u 0 = g (u 0) - f 0`. -/
@[simp, grind =] theorem quasilinearCaputoResidual_at_zero {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f g u : ℝ → ℝ) :
    quasilinearCaputoResidual α K f g u 0 = g (u 0) - f 0 :=
  quasilinearCaputoResidual_of_nonpos le_rfl α K f g u

/-- Pointwise solution predicate on a set $s \subseteq \mathbb{R}$ for the quasilinear Caputo
fractional differential equation
$\sum_i K_i(u(x), x)\, D^{\alpha_i} u(x) + f(x) = g(u(x))$. -/
def IsQuasilinearCaputoSolutionOn {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (K : ι → ℝ → ℝ → ℝ) (f g u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, quasilinearCaputoLHS α K f u x = g (u x)

/-- Unfolding equivalence for `Papers.arxiv_2112_09258.IsQuasilinearCaputoSolutionOn`. -/
@[simp, grind =] theorem isQuasilinearCaputoSolutionOn_iff {ι : Type*} [Fintype ι]
    {α : ι → ℝ} {K : ι → ℝ → ℝ → ℝ} {f g u : ℝ → ℝ} {s : Set ℝ} :
    IsQuasilinearCaputoSolutionOn α K f g u s ↔
      ∀ x ∈ s, quasilinearCaputoLHS α K f u x = g (u x) := Iff.rfl

/-- `u` solves the quasilinear Caputo equation on $s$ if and only if its pointwise residual
vanishes identically on $s$. -/
theorem isQuasilinearCaputoSolutionOn_iff_residual_eq_zero {ι : Type*} [Fintype ι]
    {α : ι → ℝ} {K : ι → ℝ → ℝ → ℝ} {f g u : ℝ → ℝ} {s : Set ℝ} :
    IsQuasilinearCaputoSolutionOn α K f g u s ↔
      ∀ x ∈ s, quasilinearCaputoResidual α K f g u x = 0 := by
  rw [isQuasilinearCaputoSolutionOn_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [quasilinearCaputoResidual_def, sub_eq_zero, eq_comm]

/-- Monotonicity of `IsQuasilinearCaputoSolutionOn` under domain restriction $s \subseteq t$. -/
theorem IsQuasilinearCaputoSolutionOn.mono {ι : Type*} [Fintype ι]
    {α : ι → ℝ} {K : ι → ℝ → ℝ → ℝ} {f g u : ℝ → ℝ} {s t : Set ℝ}
    (h : IsQuasilinearCaputoSolutionOn α K f g u t) (hst : s ⊆ t) :
    IsQuasilinearCaputoSolutionOn α K f g u s :=
  fun x hx ↦ h x (hst hx)

/-- Positive benchmark check: $u = \mathrm{id}$ solves the half-order Caputo equation
$D^{1/2} u(x) - \frac{2}{\sqrt{\pi}} \sqrt{x} = 0$ on $[0, \infty)$. -/
theorem isQuasilinearCaputoSolutionOn_one_half_id :
    IsQuasilinearCaputoSolutionOn (fun _ : Unit ↦ (1 / 2 : ℝ)) (fun _ _ _ ↦ (1 : ℝ))
      (fun x ↦ -(2 / Real.sqrt Real.pi * Real.sqrt x)) 0 id (Ici 0) := by
  intro x hx
  rw [quasilinearCaputoLHS_def, Finset.univ_unique, Finset.sum_singleton, one_mul,
    caputoDerivPaper_one_half_id hx, Pi.zero_apply, add_neg_cancel]

/-- Negative benchmark check: the zero function $u = 0$ does not solve
$D^{1/2} u(x) - \frac{2}{\sqrt{\pi}} \sqrt{x} = 0$ on $[0, \infty)$. -/
theorem not_isQuasilinearCaputoSolutionOn_one_half_zero :
    ¬ IsQuasilinearCaputoSolutionOn (fun _ : Unit ↦ (1 / 2 : ℝ)) (fun _ _ _ ↦ (1 : ℝ))
      (fun x ↦ -(2 / Real.sqrt Real.pi * Real.sqrt x)) 0 0 (Ici 0) := by
  intro h
  have h1 := h 1 (mem_Ici.mpr zero_le_one)
  rw [quasilinearCaputoLHS_def, Finset.univ_unique, Finset.sum_singleton,
    caputoDerivPaper_zero, mul_zero, zero_add, Real.sqrt_one, mul_one,
    Pi.zero_apply, neg_eq_zero] at h1
  exact (div_pos zero_lt_two (Real.sqrt_pos.mpr Real.pi_pos)).ne' h1

end Papers.arxiv_2112_09258
