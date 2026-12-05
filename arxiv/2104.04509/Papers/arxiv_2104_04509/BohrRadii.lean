module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   "Bohr-Rogosinski and improved Bohr type inequalities for certain fully starlike harmonic
   mappings", arXiv:2104.04509, https://arxiv.org/abs/2104.04509. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04509.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Bohr Radius Equations and Unique Roots for $\mathcal{P}_{\mathcal{H}}^0(M)$

Auxiliary real series functionals, target boundary distance constant `distTarget`, the four Bohr
radius functions `H1`, `H2`, `H3`, `H4`, their analytic properties on $[0, 1)$, unique roots
`bohrRadius₁`, `bohrRadius₂`, `bohrRadius₃`, `bohrRadius₄` in $(0, 1)$ for
$0 < M < 1 / (2 (\log 4 - 1))$, the critical-radius comparison for `bohrRadius₂`, and rational
benchmark bounds at $M = 1$.

## Main declarations

* `Papers.arxiv_2104_04509.phiSeries`, `Papers.arxiv_2104_04509.areaSeries`,
  `Papers.arxiv_2104_04509.refinedSeries`: closed forms and series identities for
  $\sum_{n=2}^\infty \frac{r^n}{n(n-1)}$, $\sum_{n=2}^\infty \frac{r^{2n}}{n(n-1)^2}$, and
  $\sum_{n=2}^\infty \frac{r^{2n}}{n^2(n-1)^2}$, together with continuity, strict monotonicity,
  and explicit series bounds on $[0, 1)$.
* `Papers.arxiv_2104_04509.distTarget`, `Papers.arxiv_2104_04509.distTarget_pos_iff`:
  the boundary distance constant $1 + 2M(1 - 2\log 2)$ and its positivity characterization
  $M < 1 / (2(\log 4 - 1))$.
* `Papers.arxiv_2104_04509.H1`, `Papers.arxiv_2104_04509.H2`,
  `Papers.arxiv_2104_04509.H3`, `Papers.arxiv_2104_04509.H4`: the four Bohr radius equations
  on $[0, 1)$, with series expansions, continuity, strict monotonicity, and sign-change witnesses.
* `Papers.arxiv_2104_04509.bohrRadius₁`, `Papers.arxiv_2104_04509.bohrRadius₂`,
  `Papers.arxiv_2104_04509.bohrRadius₃`, `Papers.arxiv_2104_04509.bohrRadius₄`:
  unique roots in $(0, 1)$ with `_spec`, `_unique`, `_le_iff`, `_lt_iff`, and `gt_*_imp_pos` APIs.
* `Papers.arxiv_2104_04509.bohrRadius₂_lt_exp_sub_one`: proof that
  $r^*_M < e^{1 / (2M)} - 1$ for all $0 < M < 1 / (2(\log 4 - 1))$.

## Source correspondence

* `Ahamed-Allu-P3-06-04-2021.tex`: equations `\eqref{e-2.3}`, `\eqref{e-2.5}`,
  `\eqref{e-3.3}`, `\eqref{e-3.12}`, `\eqref{e-3.15}`, and `\eqref{e-33.23}`.

## Formalization Notes

See `README.md#formalization-notes` for source-text discrepancies in the published closed
forms of the second and fourth Bohr radius equations; this module defines the true series-derived
equations matching `\eqref{e-3.12}` and `\eqref{e-33.23}`.
-/

@[expose] public section

namespace Papers.arxiv_2104_04509

open Filter Metric Real Set Topology

/-! ### Auxiliary Series Helper Lemmas -/

section SeriesHelpers

private lemma tsum_le_geom_of_hasSum {f : ℕ → ℝ} {S C r : ℝ} (hf : HasSum f S)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hle : ∀ n : ℕ, f n ≤ C * r ^ n) :
    S ≤ C / (1 - r) := by
  have hgeom : HasSum (fun n : ℕ ↦ C * r ^ n) (C / (1 - r)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left C
  rw [← hf.tsum_eq, ← hgeom.tsum_eq]
  exact hf.summable.tsum_le_tsum hle hgeom.summable

private lemma tsum_le_first_add_geom_of_hasSum {f : ℕ → ℝ} {S C r : ℝ} (hf : HasSum f S)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hle : ∀ n : ℕ, f (n + 1) ≤ C * r ^ n) :
    S ≤ f 0 + C / (1 - r) := by
  have hs := hf.summable
  have hsplit : f 0 + ∑' n : ℕ, f (n + 1) = S := by
    simpa [Finset.sum_range_one] using (hs.sum_add_tsum_nat_add 1).trans hf.tsum_eq
  have hs_shift : Summable (fun n : ℕ ↦ f (n + 1)) := (summable_nat_add_iff 1).mpr hs
  have hgeom : HasSum (fun n : ℕ ↦ C * r ^ n) (C / (1 - r)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left C
  have htail : ∑' n : ℕ, f (n + 1) ≤ C / (1 - r) := by
    rw [← hgeom.tsum_eq]
    exact hs_shift.tsum_le_tsum hle hgeom.summable
  linarith

private lemma strictMonoOn_tsum_pow {g : ℝ → ℝ} {c : ℕ → ℝ} {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hc0 : 0 < c 0) (hc : ∀ n : ℕ, 0 ≤ c n)
    (hg : ∀ r ∈ Ico (0 : ℝ) 1, HasSum (fun n : ℕ ↦ c n * r ^ (m * (n + k))) (g r)) :
    StrictMonoOn g (Ico (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have hs₁ := hg r₁ hr₁
  have hs₂ := hg r₂ hr₂
  rw [← hs₁.tsum_eq, ← hs₂.tsum_eq]
  refine hs₁.summable.tsum_lt_tsum (fun n ↦ ?_) (i := 0) ?_ hs₂.summable
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.1 hr₁₂.le _) (hc n)
  · have hpos : 0 < m * (0 + k) := Nat.mul_pos hm (by omega)
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr₁₂ hr₁.1 hpos.ne') hc0

private lemma monotoneOn_mul_of_nonneg {f g : ℝ → ℝ} {s : Set ℝ}
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg0 : ∀ x ∈ s, 0 ≤ g x)
    (hf : MonotoneOn f s) (hg : MonotoneOn g s) :
    MonotoneOn (fun x ↦ f x * g x) s := by
  intro x hx y hy hxy
  exact mul_le_mul (hf hx hy hxy) (hg hx hy hxy) (hg0 x hx) (hf0 y hy)

end SeriesHelpers

/-! ### Series Functionals, Logarithm Series, and Target Distance Constant -/

section SeriesAndTarget

/-- The auxiliary function $\phi(r) = r + (1 - r)\log(1 - r) = \sum_{n=2}^\infty \frac{r^n}{n(n-1)}$
on $[0, 1)$. -/
noncomputable def phiSeries (r : ℝ) : ℝ :=
  r + (1 - r) * Real.log (1 - r)

/-- Definitional formula for `phiSeries`. -/
lemma phiSeries_def (r : ℝ) :
    phiSeries r = r + (1 - r) * Real.log (1 - r) := rfl

/-- `phiSeries 0 = 0`. -/
@[simp]
lemma phiSeries_zero : phiSeries 0 = 0 := by
  simp [phiSeries]

/-- Series identity for `phiSeries` on $|r| < 1$. -/
theorem hasSum_phiSeries {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
      (phiSeries r) :=
  hasSum_pow_div_mul_pred hr

/-- Series `tsum` formula for `phiSeries` on $[0, 1)$. -/
theorem phiSeries_eq_tsum {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    phiSeries r =
      ∑' n : ℕ, r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
  (hasSum_phiSeries (by rw [abs_of_nonneg hr.1]; exact hr.2)).tsum_eq.symm

/-- Summability of the `phiSeries` power series on $[0, 1)$. -/
theorem summable_phiSeries {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
  (hasSum_phiSeries (by rw [abs_of_nonneg hr.1]; exact hr.2)).summable

/-- Nonnegativity of `phiSeries` on $[0, 1)$. -/
theorem phiSeries_nonneg {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : 0 ≤ phiSeries r := by
  rw [phiSeries_eq_tsum hr]
  exact tsum_nonneg fun n ↦ div_nonneg (pow_nonneg hr.1 _) (by positivity)

/-- Global continuity of `phiSeries` on `ℝ`. -/
theorem continuous_phiSeries : Continuous phiSeries := by
  unfold phiSeries
  exact continuous_id.add (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

/-- Continuity of `phiSeries` on $[0, 1)$. -/
theorem continuousOn_phiSeries : ContinuousOn phiSeries (Ico (0 : ℝ) 1) :=
  continuous_phiSeries.continuousOn

/-- Strict monotonicity of `phiSeries` on $[0, 1)$. -/
theorem strictMonoOn_phiSeries : StrictMonoOn phiSeries (Ico (0 : ℝ) 1) := by
  refine strictMonoOn_tsum_pow
    (c := fun n : ℕ ↦ 1 / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))
    (m := 1) (k := 2) le_rfl (by decide) (by norm_num) (fun n ↦ by positivity)
    fun r hr ↦ ?_
  simpa [one_mul, div_eq_mul_inv, mul_comm] using
    hasSum_phiSeries (by rw [abs_of_nonneg hr.1]; exact hr.2)

/-- Strict positivity of `phiSeries` on $(0, 1)$. -/
theorem phiSeries_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < phiSeries r := by
  rw [← phiSeries_zero]
  exact strictMonoOn_phiSeries ⟨le_rfl, zero_lt_one⟩ ⟨hr.1.le, hr.2⟩ hr.1

/-- Lower bound `r ^ 2 / 2 ≤ phiSeries r` on $[0, 1)$. -/
theorem phiSeries_ge_sq_div_two {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    r ^ 2 / 2 ≤ phiSeries r := by
  rw [phiSeries_eq_tsum hr]
  have h := (summable_phiSeries hr).le_tsum 0 fun n _ ↦
    div_nonneg (pow_nonneg hr.1 _) (by positivity)
  simpa using h

/-- Geometric upper bound `phiSeries r ≤ r ^ 2 / (2 * (1 - r))` on $[0, 1)$. -/
theorem phiSeries_le_sq_div_two_mul_one_sub {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    phiSeries r ≤ r ^ 2 / (2 * (1 - r)) := by
  have hs := hasSum_phiSeries (by rw [abs_of_nonneg hr.1]; exact hr.2)
  have hle : phiSeries r ≤ (r ^ 2 / 2) / (1 - r) := by
    refine tsum_le_geom_of_hasSum hs hr.1 hr.2 fun n ↦ ?_
    rw [show r ^ (n + 2) = r ^ 2 * r ^ n by ring]
    have hden : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have h2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      nlinarith
    calc
      r ^ 2 * r ^ n / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))
          ≤ r ^ 2 * r ^ n / 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg r) (pow_nonneg hr.1 n))
          zero_lt_two hden
      _ = r ^ 2 / 2 * r ^ n := by ring
  simpa [div_div] using hle

/-- First-term-plus-tail upper bound `phiSeries r ≤ r ^ 2 / 2 + r ^ 3 / (6 * (1 - r))` on
$[0, 1)$. -/
theorem phiSeries_le_sq_add_cube_tail {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    phiSeries r ≤ r ^ 2 / 2 + r ^ 3 / (6 * (1 - r)) := by
  have hs := hasSum_phiSeries (by rw [abs_of_nonneg hr.1]; exact hr.2)
  have hle : phiSeries r ≤
      r ^ (0 + 2) / (((0 + 2 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ)) + (r ^ 3 / 6) / (1 - r) := by
    refine tsum_le_first_add_geom_of_hasSum hs hr.1 hr.2 fun n ↦ ?_
    rw [show r ^ (n + 1 + 2) = r ^ 3 * r ^ n by ring]
    have hden : (6 : ℝ) ≤ ((n + 1 + 2 : ℕ) : ℝ) * ((n + 1 + 1 : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1 + 1)
      have h2 : (3 : ℝ) ≤ ((n + 1 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 1 + 2)
      nlinarith
    calc
      r ^ 3 * r ^ n / (((n + 1 + 2 : ℕ) : ℝ) * ((n + 1 + 1 : ℕ) : ℝ))
          ≤ r ^ 3 * r ^ n / 6 :=
        div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hr.1 3) (pow_nonneg hr.1 n))
          (by norm_num) hden
      _ = r ^ 3 / 6 * r ^ n := by ring
  have h0 : r ^ (0 + 2) / (((0 + 2 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ)) = r ^ 2 / 2 := by
    norm_num
  rw [h0, div_div] at hle
  exact hle

/-- The auxiliary area series functional
$r^2 \mathrm{Re}\,\mathrm{Li}_2(r^2) - r^2 - (1 - r^2)\log(1 - r^2) =
\sum_{n=2}^\infty \frac{r^{2n}}{n(n-1)^2}$ on $[0, 1)$. -/
noncomputable def areaSeries (r : ℝ) : ℝ :=
  r ^ 2 * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re - r ^ 2 -
    (1 - r ^ 2) * Real.log (1 - r ^ 2)

/-- Definitional formula for `areaSeries`. -/
lemma areaSeries_def (r : ℝ) :
    areaSeries r =
      r ^ 2 * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re - r ^ 2 -
        (1 - r ^ 2) * Real.log (1 - r ^ 2) := rfl

/-- Series identity for `areaSeries` on $[0, 1)$. -/
theorem hasSum_areaSeries {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2))
      (areaSeries r) :=
  hasSum_area_series hr.1 hr.2

/-- `areaSeries 0 = 0`. -/
@[simp]
lemma areaSeries_zero : areaSeries 0 = 0 := by
  have h := hasSum_areaSeries ⟨le_rfl, zero_lt_one⟩
  simpa using h.tsum_eq.symm

/-- Series `tsum` formula for `areaSeries` on $[0, 1)$. -/
theorem areaSeries_eq_tsum {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    areaSeries r =
      ∑' n : ℕ, r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) :=
  (hasSum_areaSeries hr).tsum_eq.symm

/-- Summability of the `areaSeries` power series on $[0, 1)$. -/
theorem summable_areaSeries {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
  (hasSum_areaSeries hr).summable

/-- Nonnegativity of `areaSeries` on $[0, 1)$. -/
theorem areaSeries_nonneg {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : 0 ≤ areaSeries r := by
  rw [areaSeries_eq_tsum hr]
  exact tsum_nonneg fun n ↦ div_nonneg (pow_nonneg hr.1 _) (by positivity)

private lemma continuousOn_re_polylog_two_sq :
    ContinuousOn (fun r : ℝ ↦ (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re)
      (Icc (0 : ℝ) 1) := by
  have hmap : MapsTo (fun r : ℝ ↦ ((r ^ 2 : ℝ) : ℂ)) (Icc (0 : ℝ) 1) (closedBall (0 : ℂ) 1) := by
    intro r hr
    rw [mem_closedBall, dist_zero_right, Complex.norm_of_nonneg (sq_nonneg r)]
    nlinarith [hr.1, hr.2]
  have hcont : Continuous (fun r : ℝ ↦ ((r ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_pow 2)
  exact Complex.continuous_re.continuousOn.comp
    (TauCeti.Polylog.continuousOn_polylog_two_closedBall.comp hcont.continuousOn hmap)
    (mapsTo_univ _ _)

/-- Continuity of `areaSeries` on $[0, 1]$. -/
theorem continuousOn_areaSeries_Icc : ContinuousOn areaSeries (Icc (0 : ℝ) 1) := by
  unfold areaSeries
  have hlog : Continuous (fun r : ℝ ↦ (1 - r ^ 2) * Real.log (1 - r ^ 2)) :=
    Real.continuous_mul_log.comp (continuous_const.sub (continuous_pow 2))
  exact (((continuous_pow 2).continuousOn.mul continuousOn_re_polylog_two_sq).sub
    (continuous_pow 2).continuousOn).sub hlog.continuousOn

/-- Continuity of `areaSeries` on $[0, 1)$. -/
theorem continuousOn_areaSeries : ContinuousOn areaSeries (Ico (0 : ℝ) 1) :=
  continuousOn_areaSeries_Icc.mono Ico_subset_Icc_self

/-- Strict monotonicity of `areaSeries` on $[0, 1)$. -/
theorem strictMonoOn_areaSeries : StrictMonoOn areaSeries (Ico (0 : ℝ) 1) := by
  refine strictMonoOn_tsum_pow
    (c := fun n : ℕ ↦ 1 / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2))
    (m := 2) (k := 2) (by decide) (by decide) (by norm_num) (fun n ↦ by positivity)
    fun r hr ↦ ?_
  simpa [div_eq_mul_inv, mul_comm] using hasSum_areaSeries hr

/-- Strict positivity of `areaSeries` on $(0, 1)$. -/
theorem areaSeries_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < areaSeries r := by
  rw [← areaSeries_zero]
  exact strictMonoOn_areaSeries ⟨le_rfl, zero_lt_one⟩ ⟨hr.1.le, hr.2⟩ hr.1

/-- Lower bound `r ^ 4 / 2 ≤ areaSeries r` on $[0, 1)$. -/
theorem areaSeries_ge_pow_four_div_two {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    r ^ 4 / 2 ≤ areaSeries r := by
  rw [areaSeries_eq_tsum hr]
  have h := (summable_areaSeries hr).le_tsum 0 fun n _ ↦
    div_nonneg (pow_nonneg hr.1 _) (by positivity)
  simpa using h

/-- Geometric upper bound `areaSeries r ≤ r ^ 4 / (2 * (1 - r ^ 2))` on $[0, 1)$. -/
theorem areaSeries_le_pow_four_div_two_mul_one_sub_sq {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    areaSeries r ≤ r ^ 4 / (2 * (1 - r ^ 2)) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hs := hasSum_areaSeries hr
  have hle : areaSeries r ≤ (r ^ 4 / 2) / (1 - r ^ 2) := by
    refine tsum_le_geom_of_hasSum hs hr2_0 hr2_1 fun n ↦ ?_
    rw [show r ^ (2 * (n + 2)) = r ^ 4 * (r ^ 2) ^ n by
      rw [← pow_mul]; ring]
    have hden : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have h2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]
    calc
      r ^ 4 * (r ^ 2) ^ n / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)
          ≤ r ^ 4 * (r ^ 2) ^ n / 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hr.1 4) (pow_nonneg hr2_0 n))
          zero_lt_two hden
      _ = r ^ 4 / 2 * (r ^ 2) ^ n := by ring
  simpa [div_div] using hle

/-- The refined Bohr series functional
$-3r^2 - 2(1 - r^2)\log(1 - r^2) + (1 + r^2)\mathrm{Re}\,\mathrm{Li}_2(r^2) =
\sum_{n=2}^\infty \frac{r^{2n}}{n^2(n-1)^2}$ on $[0, 1)$. -/
noncomputable def refinedSeries (r : ℝ) : ℝ :=
  -3 * r ^ 2 - 2 * (1 - r ^ 2) * Real.log (1 - r ^ 2) +
    (1 + r ^ 2) * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re

/-- Definitional formula for `refinedSeries`. -/
lemma refinedSeries_def (r : ℝ) :
    refinedSeries r =
      -3 * r ^ 2 - 2 * (1 - r ^ 2) * Real.log (1 - r ^ 2) +
        (1 + r ^ 2) * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re := rfl

/-- Series identity for `refinedSeries` on $[0, 1)$. -/
theorem hasSum_refinedSeries {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2))
      (refinedSeries r) :=
  hasSum_refined_bohr_series hr.1 hr.2

/-- `refinedSeries 0 = 0`. -/
@[simp]
lemma refinedSeries_zero : refinedSeries 0 = 0 := by
  have h := hasSum_refinedSeries ⟨le_rfl, zero_lt_one⟩
  simpa using h.tsum_eq.symm

/-- Series `tsum` formula for `refinedSeries` on $[0, 1)$. -/
theorem refinedSeries_eq_tsum {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    refinedSeries r =
      ∑' n : ℕ, r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
  (hasSum_refinedSeries hr).tsum_eq.symm

/-- Summability of the `refinedSeries` power series on $[0, 1)$. -/
theorem summable_refinedSeries {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
  (hasSum_refinedSeries hr).summable

/-- Nonnegativity of `refinedSeries` on $[0, 1)$. -/
theorem refinedSeries_nonneg {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : 0 ≤ refinedSeries r := by
  rw [refinedSeries_eq_tsum hr]
  exact tsum_nonneg fun n ↦ div_nonneg (pow_nonneg hr.1 _) (by positivity)

/-- Continuity of `refinedSeries` on $[0, 1]$. -/
theorem continuousOn_refinedSeries_Icc : ContinuousOn refinedSeries (Icc (0 : ℝ) 1) := by
  unfold refinedSeries
  have hlog : Continuous (fun r : ℝ ↦ 2 * ((1 - r ^ 2) * Real.log (1 - r ^ 2))) :=
    continuous_const.mul (Real.continuous_mul_log.comp (continuous_const.sub (continuous_pow 2)))
  have heq : (fun r : ℝ ↦ -3 * r ^ 2 - 2 * (1 - r ^ 2) * Real.log (1 - r ^ 2) +
      (1 + r ^ 2) * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re) =
      fun r : ℝ ↦ -3 * r ^ 2 - 2 * ((1 - r ^ 2) * Real.log (1 - r ^ 2)) +
        (1 + r ^ 2) * (TauCeti.Polylog.polylog 2 ((r ^ 2 : ℝ) : ℂ)).re := by
    funext r; ring
  rw [heq]
  exact (((continuous_const.mul (continuous_pow 2)).continuousOn).sub hlog.continuousOn).add
    ((continuous_const.add (continuous_pow 2)).continuousOn.mul continuousOn_re_polylog_two_sq)

/-- Continuity of `refinedSeries` on $[0, 1)$. -/
theorem continuousOn_refinedSeries : ContinuousOn refinedSeries (Ico (0 : ℝ) 1) :=
  continuousOn_refinedSeries_Icc.mono Ico_subset_Icc_self

/-- Strict monotonicity of `refinedSeries` on $[0, 1)$. -/
theorem strictMonoOn_refinedSeries : StrictMonoOn refinedSeries (Ico (0 : ℝ) 1) := by
  refine strictMonoOn_tsum_pow
    (c := fun n : ℕ ↦ 1 / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2))
    (m := 2) (k := 2) (by decide) (by decide) (by norm_num) (fun n ↦ by positivity)
    fun r hr ↦ ?_
  simpa [div_eq_mul_inv, mul_comm] using hasSum_refinedSeries hr

/-- Strict positivity of `refinedSeries` on $(0, 1)$. -/
theorem refinedSeries_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < refinedSeries r := by
  rw [← refinedSeries_zero]
  exact strictMonoOn_refinedSeries ⟨le_rfl, zero_lt_one⟩ ⟨hr.1.le, hr.2⟩ hr.1

/-- Lower bound `r ^ 4 / 4 ≤ refinedSeries r` on $[0, 1)$. -/
theorem refinedSeries_ge_pow_four_div_four {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    r ^ 4 / 4 ≤ refinedSeries r := by
  rw [refinedSeries_eq_tsum hr]
  have h := (summable_refinedSeries hr).le_tsum 0 fun n _ ↦
    div_nonneg (pow_nonneg hr.1 _) (by positivity)
  have h0 : r ^ (2 * (0 + 2)) / (((0 + 2 : ℕ) : ℝ) ^ 2 * ((0 + 1 : ℕ) : ℝ) ^ 2) = r ^ 4 / 4 := by
    norm_num
  exact h0.symm.trans_le h

/-- Geometric upper bound `refinedSeries r ≤ r ^ 4 / (4 * (1 - r ^ 2))` on $[0, 1)$. -/
theorem refinedSeries_le_pow_four_div_four_mul_one_sub_sq {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    refinedSeries r ≤ r ^ 4 / (4 * (1 - r ^ 2)) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hs := hasSum_refinedSeries hr
  have hle : refinedSeries r ≤ (r ^ 4 / 4) / (1 - r ^ 2) := by
    refine tsum_le_geom_of_hasSum hs hr2_0 hr2_1 fun n ↦ ?_
    rw [show r ^ (2 * (n + 2)) = r ^ 4 * (r ^ 2) ^ n by
      rw [← pow_mul]; ring]
    have hden : (4 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have h2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      have hsq1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hsq2 : (4 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc
      r ^ 4 * (r ^ 2) ^ n / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)
          ≤ r ^ 4 * (r ^ 2) ^ n / 4 :=
        div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hr.1 4) (pow_nonneg hr2_0 n))
          (by norm_num) hden
      _ = r ^ 4 / 4 * (r ^ 2) ^ n := by ring
  simpa [div_div] using hle

/-- First-term-plus-tail upper bound `refinedSeries r ≤ r ^ 4 / 4 + r ^ 6 / (36 * (1 - r ^ 2))`
on $[0, 1)$. -/
theorem refinedSeries_le_pow_four_add_tail {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    refinedSeries r ≤ r ^ 4 / 4 + r ^ 6 / (36 * (1 - r ^ 2)) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hs := hasSum_refinedSeries hr
  have hle : refinedSeries r ≤
      r ^ (2 * (0 + 2)) / (((0 + 2 : ℕ) : ℝ) ^ 2 * ((0 + 1 : ℕ) : ℝ) ^ 2) +
        (r ^ 6 / 36) / (1 - r ^ 2) := by
    refine tsum_le_first_add_geom_of_hasSum hs hr2_0 hr2_1 fun n ↦ ?_
    rw [show r ^ (2 * (n + 1 + 2)) = r ^ 6 * (r ^ 2) ^ n by
      rw [← pow_mul]; ring]
    have hden : (36 : ℝ) ≤ ((n + 1 + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (2 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1 + 1)
      have h2 : (3 : ℝ) ≤ ((n + 1 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 1 + 2)
      have hsq1 : (4 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hsq2 : (9 : ℝ) ≤ ((n + 1 + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc
      r ^ 6 * (r ^ 2) ^ n / (((n + 1 + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 + 1 : ℕ) : ℝ) ^ 2)
          ≤ r ^ 6 * (r ^ 2) ^ n / 36 :=
        div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hr.1 6) (pow_nonneg hr2_0 n))
          (by norm_num) hden
      _ = r ^ 6 / 36 * (r ^ 2) ^ n := by ring
  have h0 : r ^ (2 * (0 + 2)) / (((0 + 2 : ℕ) : ℝ) ^ 2 * ((0 + 1 : ℕ) : ℝ) ^ 2) = r ^ 4 / 4 := by
    norm_num
  rw [h0, div_div] at hle
  exact hle

private lemma hasSum_neg_log_one_sub {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - r)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_natCast hr)
  simpa [Finset.sum_range_one] using h

private lemma neg_log_one_sub_eq_tsum {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    -Real.log (1 - r) = ∑' n : ℕ, r ^ (n + 1) / ((n + 1 : ℕ) : ℝ) :=
  (hasSum_neg_log_one_sub (by rw [abs_of_nonneg hr.1]; exact hr.2)).tsum_eq.symm

private lemma neg_log_one_sub_le_div_one_sub {r : ℝ} (hr1 : r < 1) :
    -Real.log (1 - r) ≤ r / (1 - r) := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv, inv_eq_one_div, div_sub_one hpos.ne'] at h
  simpa [sub_sub_cancel] using h

/-- The boundary distance lower bound constant `1 + 2 * M * (1 - 2 * Real.log 2)`. -/
noncomputable def distTarget (M : ℝ) : ℝ :=
  1 + 2 * M * (1 - 2 * Real.log 2)

/-- Definitional formula for `distTarget`. -/
lemma distTarget_def (M : ℝ) :
    distTarget M = 1 + 2 * M * (1 - 2 * Real.log 2) := rfl

/-- Series evaluation `distTarget M = 1 + 2M \sum_{n=2}^\infty (-1)^{n-1} / (n(n-1))`. -/
theorem distTarget_eq_tsum (M : ℝ) :
    distTarget M =
      1 + 2 * M *
        ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  rw [distTarget_def, hasSum_alternating_one_div_mul_pred.tsum_eq]

private lemma two_mul_log_two_sub_one_pos : 0 < 2 * Real.log 2 - 1 := by
  linarith [Real.log_two_gt_d9]

private lemma log_four_sub_one_pos : 0 < Real.log 4 - 1 := by
  rw [Real.log_four_eq]
  exact two_mul_log_two_sub_one_pos

/-- `0 < distTarget M` holds if and only if `M < 1 / (2 * (Real.log 4 - 1))`. -/
theorem distTarget_pos_iff {M : ℝ} :
    0 < distTarget M ↔ M < 1 / (2 * (Real.log 4 - 1)) := by
  have hden : 0 < 2 * (Real.log 4 - 1) := mul_pos zero_lt_two log_four_sub_one_pos
  rw [distTarget_def, ← Real.log_four_eq]
  have hid : 1 + 2 * M * (1 - Real.log 4) = 1 - M * (2 * (Real.log 4 - 1)) := by ring
  rw [hid, sub_pos, lt_div_iff₀ hden]

/-- Positivity of `distTarget M` for `M < 1 / (2 * (Real.log 4 - 1))`. -/
theorem distTarget_pos {M : ℝ} (hM : M < 1 / (2 * (Real.log 4 - 1))) : 0 < distTarget M :=
  distTarget_pos_iff.mpr hM

/-- Strict upper bound `distTarget M < 1` for `0 < M`. -/
theorem distTarget_lt_one {M : ℝ} (hM : 0 < M) : distTarget M < 1 := by
  rw [distTarget_def]
  have hneg : 1 - 2 * Real.log 2 < 0 := by linarith [two_mul_log_two_sub_one_pos]
  nlinarith

/-- `distTarget` is antitone on `ℝ`. -/
theorem distTarget_antitone : Antitone distTarget := by
  intro a b hab
  rw [distTarget_def, distTarget_def]
  have hneg : 1 - 2 * Real.log 2 ≤ 0 := by linarith [two_mul_log_two_sub_one_pos]
  nlinarith

/-- Numerical bounds `0.2274 < distTarget 1 < 0.2275`. -/
theorem distTarget_one_bounds :
    2274 / 10000 < distTarget 1 ∧ distTarget 1 < 2275 / 10000 := by
  rw [distTarget_def]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Benchmark membership `1 ∈ (0, 1 / (2 * (Real.log 4 - 1)))`. -/
theorem one_mem_bohrParamRange :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 1 / (2 * (Real.log 4 - 1)) := by
  refine ⟨zero_lt_one, ?_⟩
  have hden : 0 < 2 * (Real.log 4 - 1) := mul_pos zero_lt_two log_four_sub_one_pos
  rw [lt_div_iff₀ hden, Real.log_four_eq]
  linarith [Real.log_two_lt_d9]

end SeriesAndTarget

/-! ### The Four Bohr Equations $H_1, H_2, H_3, H_4$ and Root Existence/Uniqueness -/

section Equations

/-- First Bohr equation functional
$H_1(M, r) = 2r + 4M\phi(r) - (1 + 2M(1 - 2\log 2))$. -/
noncomputable def H1 (M r : ℝ) : ℝ :=
  2 * r + 4 * M * phiSeries r - distTarget M

/-- Second Bohr equation functional
$H_2(M, r) = r^2 + r + 4M\phi(r) + 4M^2 \mathrm{areaSeries}(r) - (1 + 2M(1 - 2\log 2))$. -/
noncomputable def H2 (M r : ℝ) : ℝ :=
  r ^ 2 + r + 4 * M * phiSeries r + 4 * M ^ 2 * areaSeries r - distTarget M

/-- Third Bohr equation functional
$H_3(M, r) = 2r + 2M\phi(r) - 2Mr\log(1 - r) - (1 + 2M(1 - 2\log 2))$. -/
noncomputable def H3 (M r : ℝ) : ℝ :=
  2 * r + 2 * M * phiSeries r - 2 * M * r * Real.log (1 - r) - distTarget M

/-- Fourth Bohr equation functional
$H_4(M, r) = (r + 2M\phi(r))^2 + 2M\phi(r) + \frac{4M^2 r}{1 - r}\mathrm{refinedSeries}(r)
- (1 + 2M(1 - 2\log 2))$. -/
noncomputable def H4 (M r : ℝ) : ℝ :=
  (r + 2 * M * phiSeries r) ^ 2 + 2 * M * phiSeries r +
    (4 * M ^ 2 * r / (1 - r)) * refinedSeries r - distTarget M

/-- Definitional formula for `H1`. -/
lemma H1_def (M r : ℝ) :
    H1 M r = 2 * r + 4 * M * phiSeries r - distTarget M := rfl

/-- Definitional formula for `H2`. -/
lemma H2_def (M r : ℝ) :
    H2 M r = r ^ 2 + r + 4 * M * phiSeries r + 4 * M ^ 2 * areaSeries r - distTarget M := rfl

/-- Definitional formula for `H3`. -/
lemma H3_def (M r : ℝ) :
    H3 M r = 2 * r + 2 * M * phiSeries r - 2 * M * r * Real.log (1 - r) - distTarget M := rfl

/-- Definitional formula for `H4`. -/
lemma H4_def (M r : ℝ) :
    H4 M r =
      (r + 2 * M * phiSeries r) ^ 2 + 2 * M * phiSeries r +
        (4 * M ^ 2 * r / (1 - r)) * refinedSeries r - distTarget M := rfl

/-- Series expansion of `H1 M r` on $[0, 1)$. -/
theorem H1_eq_tsum (M : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    H1 M r =
      2 * r +
        4 * M * (∑' n : ℕ, r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) -
        distTarget M := by
  rw [H1_def, phiSeries_eq_tsum hr]

/-- Series expansion of `H2 M r` on $[0, 1)$. -/
theorem H2_eq_tsum (M : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    H2 M r =
      r ^ 2 + r +
        4 * M * (∑' n : ℕ, r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) +
        4 * M ^ 2 *
          (∑' n : ℕ, r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)) -
        distTarget M := by
  rw [H2_def, phiSeries_eq_tsum hr, areaSeries_eq_tsum hr]

/-- Series expansion of `H3 M r` on $[0, 1)$. -/
theorem H3_eq_tsum (M : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    H3 M r =
      2 * r +
        2 * M * (∑' n : ℕ, r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) +
        2 * M * r * (∑' n : ℕ, r ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) -
        distTarget M := by
  rw [H3_def, phiSeries_eq_tsum hr, ← neg_log_one_sub_eq_tsum hr]
  ring

/-- Series expansion of `H4 M r` on $[0, 1)$. -/
theorem H4_eq_tsum (M : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    H4 M r =
      (r + 2 * M * (∑' n : ℕ, r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)))) ^ 2 +
        2 * M * (∑' n : ℕ, r ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) +
        (4 * M ^ 2 * r / (1 - r)) *
          (∑' n : ℕ, r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) -
        distTarget M := by
  rw [H4_def, phiSeries_eq_tsum hr, refinedSeries_eq_tsum hr]

/-- `H1 M 0 = -distTarget M`. -/
@[simp]
lemma H1_zero (M : ℝ) : H1 M 0 = -distTarget M := by
  simp [H1]

/-- `H2 M 0 = -distTarget M`. -/
@[simp]
lemma H2_zero (M : ℝ) : H2 M 0 = -distTarget M := by
  simp [H2]

/-- `H3 M 0 = -distTarget M`. -/
@[simp]
lemma H3_zero (M : ℝ) : H3 M 0 = -distTarget M := by
  simp [H3]

/-- `H4 M 0 = -distTarget M`. -/
@[simp]
lemma H4_zero (M : ℝ) : H4 M 0 = -distTarget M := by
  simp [H4]

/-- Strict negativity `H1 M 0 < 0` for `M < 1 / (2 * (Real.log 4 - 1))`. -/
theorem H1_zero_neg {M : ℝ} (hM1 : M < 1 / (2 * (Real.log 4 - 1))) : H1 M 0 < 0 := by
  rw [H1_zero]
  linarith [distTarget_pos hM1]

/-- Strict negativity `H2 M 0 < 0` for `M < 1 / (2 * (Real.log 4 - 1))`. -/
theorem H2_zero_neg {M : ℝ} (hM1 : M < 1 / (2 * (Real.log 4 - 1))) : H2 M 0 < 0 := by
  rw [H2_zero]
  linarith [distTarget_pos hM1]

/-- Strict negativity `H3 M 0 < 0` for `M < 1 / (2 * (Real.log 4 - 1))`. -/
theorem H3_zero_neg {M : ℝ} (hM1 : M < 1 / (2 * (Real.log 4 - 1))) : H3 M 0 < 0 := by
  rw [H3_zero]
  linarith [distTarget_pos hM1]

/-- Strict negativity `H4 M 0 < 0` for `M < 1 / (2 * (Real.log 4 - 1))`. -/
theorem H4_zero_neg {M : ℝ} (hM1 : M < 1 / (2 * (Real.log 4 - 1))) : H4 M 0 < 0 := by
  rw [H4_zero]
  linarith [distTarget_pos hM1]

/-- Continuity of `H1 M` on $[0, 1)$. -/
theorem continuousOn_H1 (M : ℝ) : ContinuousOn (H1 M) (Ico (0 : ℝ) 1) := by
  unfold H1
  exact (((continuous_const.mul continuous_id).add
    (continuous_const.mul continuous_phiSeries)).sub continuous_const).continuousOn

/-- Continuity of `H2 M` on $[0, 1)$. -/
theorem continuousOn_H2 (M : ℝ) : ContinuousOn (H2 M) (Ico (0 : ℝ) 1) := by
  unfold H2
  exact (((((continuous_pow 2).continuousOn.add continuousOn_id).add
    (continuousOn_const.mul continuousOn_phiSeries)).add
    (continuousOn_const.mul continuousOn_areaSeries)).sub continuousOn_const)

/-- Continuity of `H3 M` on $[0, 1)$. -/
theorem continuousOn_H3 (M : ℝ) : ContinuousOn (H3 M) (Ico (0 : ℝ) 1) := by
  unfold H3
  have hlog : ContinuousOn (fun r : ℝ ↦ Real.log (1 - r)) (Ico (0 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).log fun r hr ↦ by dsimp; linarith [hr.2]
  exact ((((continuousOn_const.mul continuousOn_id).add
    (continuousOn_const.mul continuousOn_phiSeries)).sub
    ((continuousOn_const.mul continuousOn_id).mul hlog)).sub continuousOn_const)

/-- Continuity of `H4 M` on $[0, 1)$. -/
theorem continuousOn_H4 (M : ℝ) : ContinuousOn (H4 M) (Ico (0 : ℝ) 1) := by
  unfold H4
  have hfac : ContinuousOn (fun r : ℝ ↦ 4 * M ^ 2 * r / (1 - r)) (Ico (0 : ℝ) 1) :=
    (continuousOn_const.mul continuousOn_id).div (continuousOn_const.sub continuousOn_id)
      fun r hr ↦ by dsimp; linarith [hr.2]
  exact ((((continuousOn_id.add (continuousOn_const.mul continuousOn_phiSeries)).pow 2).add
    (continuousOn_const.mul continuousOn_phiSeries)).add
    (hfac.mul continuousOn_refinedSeries)).sub continuousOn_const

/-- Strict monotonicity of `H1 M` on $[0, 1)$ for `0 ≤ M`. -/
theorem strictMonoOn_H1 {M : ℝ} (hM : 0 ≤ M) : StrictMonoOn (H1 M) (Ico (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [H1_def, H1_def]
  have hphi := (strictMonoOn_phiSeries hr₁ hr₂ hr₁₂).le
  nlinarith

/-- Strict monotonicity of `H2 M` on $[0, 1)$ for `0 ≤ M`. -/
theorem strictMonoOn_H2 {M : ℝ} (hM : 0 ≤ M) : StrictMonoOn (H2 M) (Ico (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [H2_def, H2_def]
  have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith [hr₁.1]
  have hphi := (strictMonoOn_phiSeries hr₁ hr₂ hr₁₂).le
  have harea := (strictMonoOn_areaSeries hr₁ hr₂ hr₁₂).le
  have hM2 : 0 ≤ 4 * M ^ 2 := by positivity
  nlinarith

/-- Strict monotonicity of `H3 M` on $[0, 1)$ for `0 ≤ M`. -/
theorem strictMonoOn_H3 {M : ℝ} (hM : 0 ≤ M) : StrictMonoOn (H3 M) (Ico (0 : ℝ) 1) := by
  have hmono_log : MonotoneOn (fun r : ℝ ↦ r * (-Real.log (1 - r))) (Ico (0 : ℝ) 1) := by
    refine monotoneOn_mul_of_nonneg (fun _ hr ↦ hr.1)
      (fun _ hr ↦ Real.neg_log_one_sub_nonneg hr.1 hr.2.le) (fun _ _ _ _ h ↦ h) ?_
    intro x hx y hy hxy
    have hxpos : 0 < 1 - x := sub_pos.mpr hx.2
    have hypos : 0 < 1 - y := sub_pos.mpr hy.2
    linarith [Real.log_le_log hypos (by linarith : 1 - y ≤ 1 - x)]
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [H3_def, H3_def]
  have hphi := (strictMonoOn_phiSeries hr₁ hr₂ hr₁₂).le
  have hlog := hmono_log hr₁ hr₂ hr₁₂.le
  dsimp only at hlog
  nlinarith

/-- Strict monotonicity of `H4 M` on $[0, 1)$ for `0 ≤ M`. -/
theorem strictMonoOn_H4 {M : ℝ} (hM : 0 ≤ M) : StrictMonoOn (H4 M) (Ico (0 : ℝ) 1) := by
  have hmono_fac : MonotoneOn (fun r : ℝ ↦ (r / (1 - r)) * refinedSeries r) (Ico (0 : ℝ) 1) := by
    refine monotoneOn_mul_of_nonneg
      (fun _ hr ↦ div_nonneg hr.1 (sub_pos.mpr hr.2).le)
      (fun _ hr ↦ refinedSeries_nonneg hr) ?_ strictMonoOn_refinedSeries.monotoneOn
    intro x hx y hy hxy
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    rw [div_le_div_iff₀ h1x h1y]
    nlinarith [hx.1, hy.1]
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [H4_def, H4_def]
  have hphi := (strictMonoOn_phiSeries hr₁ hr₂ hr₁₂).le
  have hbase1 : 0 ≤ r₁ + 2 * M * phiSeries r₁ := by
    nlinarith [hr₁.1, phiSeries_nonneg hr₁]
  have hbase_lt : r₁ + 2 * M * phiSeries r₁ < r₂ + 2 * M * phiSeries r₂ := by nlinarith
  have hsq : (r₁ + 2 * M * phiSeries r₁) ^ 2 < (r₂ + 2 * M * phiSeries r₂) ^ 2 := by
    nlinarith
  have hterm := hmono_fac hr₁ hr₂ hr₁₂.le
  dsimp only at hterm
  have hM2 : 0 ≤ 4 * M ^ 2 := by positivity
  have heq1 : 4 * M ^ 2 * r₁ / (1 - r₁) * refinedSeries r₁ =
      4 * M ^ 2 * (r₁ / (1 - r₁) * refinedSeries r₁) := by ring
  have heq2 : 4 * M ^ 2 * r₂ / (1 - r₂) * refinedSeries r₂ =
      4 * M ^ 2 * (r₂ / (1 - r₂) * refinedSeries r₂) := by ring
  rw [heq1, heq2]
  nlinarith

private lemma exists_witness_pos_Ioo {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    ∃ r ∈ Ioo (0 : ℝ) 1, distTarget M < r ^ 2 := by
  have hd0 : 0 < distTarget M := distTarget_pos hM1
  have hd1 : distTarget M < 1 := distTarget_lt_one hM0
  let r : ℝ := Real.sqrt ((1 + distTarget M) / 2)
  have hr2 : r ^ 2 = (1 + distTarget M) / 2 := Real.sq_sqrt (by linarith)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_lt : r < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  refine ⟨r, ⟨hr_pos, hr_lt⟩, ?_⟩
  linarith

/-- Positive value witness for `H1 M` in $(0, 1)$ when $0 < M < 1 / (2(\log 4 - 1))$. -/
theorem exists_mem_Ioo_H1_pos {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    ∃ r ∈ Ioo (0 : ℝ) 1, 0 < H1 M r := by
  obtain ⟨r, hr, hlt⟩ := exists_witness_pos_Ioo hM0 hM1
  have hico : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  refine ⟨r, hr, ?_⟩
  rw [H1_def]
  have hr2 : r ^ 2 < r := by nlinarith [hr.1, hr.2]
  nlinarith [phiSeries_nonneg hico]

/-- Positive value witness for `H2 M` in $(0, 1)$ when $0 < M < 1 / (2(\log 4 - 1))$. -/
theorem exists_mem_Ioo_H2_pos {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    ∃ r ∈ Ioo (0 : ℝ) 1, 0 < H2 M r := by
  obtain ⟨r, hr, hlt⟩ := exists_witness_pos_Ioo hM0 hM1
  have hico : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  refine ⟨r, hr, ?_⟩
  rw [H2_def]
  have hM2 : 0 ≤ 4 * M ^ 2 := by positivity
  nlinarith [hr.1, phiSeries_nonneg hico, areaSeries_nonneg hico]

/-- Positive value witness for `H3 M` in $(0, 1)$ when $0 < M < 1 / (2(\log 4 - 1))$. -/
theorem exists_mem_Ioo_H3_pos {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    ∃ r ∈ Ioo (0 : ℝ) 1, 0 < H3 M r := by
  obtain ⟨r, hr, hlt⟩ := exists_witness_pos_Ioo hM0 hM1
  have hico : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  refine ⟨r, hr, ?_⟩
  rw [H3_def]
  have hr2 : r ^ 2 < r := by nlinarith [hr.1, hr.2]
  have hlog : 0 ≤ -Real.log (1 - r) := Real.neg_log_one_sub_nonneg hr.1.le hr.2.le
  have hterm : 0 ≤ 2 * M * r * (-Real.log (1 - r)) := by
    exact mul_nonneg (mul_nonneg (by positivity) hr.1.le) hlog
  nlinarith [phiSeries_nonneg hico]

/-- Positive value witness for `H4 M` in $(0, 1)$ when $0 < M < 1 / (2(\log 4 - 1))$. -/
theorem exists_mem_Ioo_H4_pos {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    ∃ r ∈ Ioo (0 : ℝ) 1, 0 < H4 M r := by
  obtain ⟨r, hr, hlt⟩ := exists_witness_pos_Ioo hM0 hM1
  have hico : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  refine ⟨r, hr, ?_⟩
  rw [H4_def]
  have hphi := phiSeries_nonneg hico
  have href := refinedSeries_nonneg hico
  have h2M : 0 ≤ 2 * M * phiSeries r := mul_nonneg (by positivity) hphi
  have hsq : r ^ 2 ≤ (r + 2 * M * phiSeries r) ^ 2 := by nlinarith [hr.1]
  have hfac : 0 ≤ 4 * M ^ 2 * r / (1 - r) :=
    div_nonneg (mul_nonneg (by positivity) hr.1.le) (sub_pos.mpr hr.2).le
  have hterm : 0 ≤ (4 * M ^ 2 * r / (1 - r)) * refinedSeries r := mul_nonneg hfac href
  nlinarith

private lemma existsUnique_root_of_strictMonoOn {H : ℝ → ℝ}
    (hcont : ContinuousOn H (Ico (0 : ℝ) 1))
    (hmono : StrictMonoOn H (Ico (0 : ℝ) 1))
    (h0 : H 0 < 0)
    (hpos : ∃ b ∈ Ioo (0 : ℝ) 1, 0 < H b) :
    ∃! r ∈ Ioo (0 : ℝ) 1, H r = 0 := by
  obtain ⟨b, hb, hHb⟩ := hpos
  have hsub : Icc (0 : ℝ) b ⊆ Ico (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hb.2⟩
  have hivt := intermediate_value_Icc hb.1.le (hcont.mono hsub)
  obtain ⟨r, hrIcc, hr0⟩ := hivt ⟨h0.le, hHb.le⟩
  have hne0 : r ≠ 0 := fun h ↦ by rw [h] at hr0; linarith
  have hr0_lt : 0 < r := lt_of_le_of_ne hrIcc.1 hne0.symm
  have hneb : r ≠ b := fun h ↦ by rw [h] at hr0; linarith
  have hrb_lt : r < b := lt_of_le_of_ne hrIcc.2 hneb
  refine ⟨r, ⟨⟨hr0_lt, hrb_lt.trans hb.2⟩, hr0⟩, fun x ⟨hx, hHx⟩ ↦ ?_⟩
  exact hmono.injOn ⟨hx.1.le, hx.2⟩ ⟨hr0_lt.le, hrb_lt.trans hb.2⟩ (hHx.trans hr0.symm)

/-- Existence and uniqueness of the root of `H1 M` in $(0, 1)$ for
$0 < M < 1 / (2(\log 4 - 1))$. -/
theorem existsUnique_root_H1 {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    ∃! r ∈ Ioo (0 : ℝ) 1, H1 M r = 0 :=
  existsUnique_root_of_strictMonoOn (continuousOn_H1 M) (strictMonoOn_H1 hM0.le)
    (by rw [H1_zero]; linarith [distTarget_pos hM1]) (exists_mem_Ioo_H1_pos hM0 hM1)

/-- Existence and uniqueness of the root of `H2 M` in $(0, 1)$ for
$0 < M < 1 / (2(\log 4 - 1))$. -/
theorem existsUnique_root_H2 {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    ∃! r ∈ Ioo (0 : ℝ) 1, H2 M r = 0 :=
  existsUnique_root_of_strictMonoOn (continuousOn_H2 M) (strictMonoOn_H2 hM0.le)
    (by rw [H2_zero]; linarith [distTarget_pos hM1]) (exists_mem_Ioo_H2_pos hM0 hM1)

/-- Existence and uniqueness of the root of `H3 M` in $(0, 1)$ for
$0 < M < 1 / (2(\log 4 - 1))$. -/
theorem existsUnique_root_H3 {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    ∃! r ∈ Ioo (0 : ℝ) 1, H3 M r = 0 :=
  existsUnique_root_of_strictMonoOn (continuousOn_H3 M) (strictMonoOn_H3 hM0.le)
    (by rw [H3_zero]; linarith [distTarget_pos hM1]) (exists_mem_Ioo_H3_pos hM0 hM1)

/-- Existence and uniqueness of the root of `H4 M` in $(0, 1)$ for
$0 < M < 1 / (2(\log 4 - 1))$. -/
theorem existsUnique_root_H4 {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    ∃! r ∈ Ioo (0 : ℝ) 1, H4 M r = 0 :=
  existsUnique_root_of_strictMonoOn (continuousOn_H4 M) (strictMonoOn_H4 hM0.le)
    (by rw [H4_zero]; linarith [distTarget_pos hM1]) (exists_mem_Ioo_H4_pos hM0 hM1)

end Equations

/-! ### The Unique Bohr Radii $r_M, r^*_M, r^{**}_M, r'_M$ and API -/

section BohrRadiiDefinitions

private lemma root_le_iff_of_strictMonoOn {H : ℝ → ℝ} {r₀ r : ℝ}
    (hmono : StrictMonoOn H (Ico (0 : ℝ) 1))
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hHr₀ : H r₀ = 0) (hr : r ∈ Ico (0 : ℝ) 1) :
    H r ≤ 0 ↔ r ≤ r₀ := by
  have hr₀_ico : r₀ ∈ Ico (0 : ℝ) 1 := ⟨hr₀.1.le, hr₀.2⟩
  rw [← hHr₀]
  exact hmono.le_iff_le hr hr₀_ico

private lemma root_lt_iff_of_strictMonoOn {H : ℝ → ℝ} {r₀ r : ℝ}
    (hmono : StrictMonoOn H (Ico (0 : ℝ) 1))
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hHr₀ : H r₀ = 0) (hr : r ∈ Ico (0 : ℝ) 1) :
    H r < 0 ↔ r < r₀ := by
  have hr₀_ico : r₀ ∈ Ico (0 : ℝ) 1 := ⟨hr₀.1.le, hr₀.2⟩
  rw [← hHr₀]
  exact hmono.lt_iff_lt hr hr₀_ico

private lemma gt_root_imp_pos_of_strictMonoOn {H : ℝ → ℝ} {r₀ r : ℝ}
    (hmono : StrictMonoOn H (Ico (0 : ℝ) 1))
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hHr₀ : H r₀ = 0) (hr1 : r < 1) (hgt : r₀ < r) :
    0 < H r := by
  have hr₀_ico : r₀ ∈ Ico (0 : ℝ) 1 := ⟨hr₀.1.le, hr₀.2⟩
  have hr_ico : r ∈ Ico (0 : ℝ) 1 := ⟨(hr₀.1.trans hgt).le, hr1⟩
  rw [← hHr₀]
  exact hmono hr₀_ico hr_ico hgt

/-- The sharp Bohr-Rogosinski radius $r_M \in (0, 1)$, defined as the unique root of `H1 M r = 0`
in $(0, 1)$ for $0 < M < 1 / (2(\log 4 - 1))$ (and `0` outside this range). -/
noncomputable def bohrRadius₁ (M : ℝ) : ℝ := by
  classical
  exact if hM : 0 < M ∧ M < 1 / (2 * (Real.log 4 - 1)) then
    (existsUnique_root_H1 hM.1 hM.2).exists.choose
  else 0

/-- The sharp improved-area Bohr radius $r^*_M \in (0, 1)$, defined as the unique root of
`H2 M r = 0` in $(0, 1)$ for $0 < M < 1 / (2(\log 4 - 1))$ (and `0` outside this range). -/
noncomputable def bohrRadius₂ (M : ℝ) : ℝ := by
  classical
  exact if hM : 0 < M ∧ M < 1 / (2 * (Real.log 4 - 1)) then
    (existsUnique_root_H2 hM.1 hM.2).exists.choose
  else 0

/-- The sharp Jacobian-type Bohr radius $r^{**}_M \in (0, 1)$, defined as the unique root of
`H3 M r = 0` in $(0, 1)$ for $0 < M < 1 / (2(\log 4 - 1))$ (and `0` outside this range). -/
noncomputable def bohrRadius₃ (M : ℝ) : ℝ := by
  classical
  exact if hM : 0 < M ∧ M < 1 / (2 * (Real.log 4 - 1)) then
    (existsUnique_root_H3 hM.1 hM.2).exists.choose
  else 0

/-- The sharp refined Bohr radius $r'_M \in (0, 1)$, defined as the unique root of `H4 M r = 0`
in $(0, 1)$ for $0 < M < 1 / (2(\log 4 - 1))$ (and `0` outside this range). -/
noncomputable def bohrRadius₄ (M : ℝ) : ℝ := by
  classical
  exact if hM : 0 < M ∧ M < 1 / (2 * (Real.log 4 - 1)) then
    (existsUnique_root_H4 hM.1 hM.2).exists.choose
  else 0

/-- Characterization of `bohrRadius₁ M`: `bohrRadius₁ M ∈ Ioo 0 1 ∧ H1 M (bohrRadius₁ M) = 0`. -/
theorem bohrRadius₁_spec {M : ℝ} (hM0 : 0 < M) (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    bohrRadius₁ M ∈ Ioo (0 : ℝ) 1 ∧ H1 M (bohrRadius₁ M) = 0 := by
  classical
  have hM : 0 < M ∧ M < 1 / (2 * (Real.log 4 - 1)) := ⟨hM0, hM1⟩
  unfold bohrRadius₁
  split_ifs with h'
  · exact (existsUnique_root_H1 h'.1 h'.2).exists.choose_spec
  · exact absurd hM h'

/-- Uniqueness of `bohrRadius₁ M` in $(0, 1)$. -/
theorem bohrRadius₁_unique {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ioo (0 : ℝ) 1) (hHr : H1 M r = 0) :
    r = bohrRadius₁ M :=
  (existsUnique_root_H1 hM0 hM1).unique ⟨hr, hHr⟩ (bohrRadius₁_spec hM0 hM1)

/-- Sign characterization `H1 M r ≤ 0 ↔ r ≤ bohrRadius₁ M` on $[0, 1)$. -/
theorem bohrRadius₁_le_iff {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ico (0 : ℝ) 1) :
    H1 M r ≤ 0 ↔ r ≤ bohrRadius₁ M :=
  have hs := bohrRadius₁_spec hM0 hM1
  root_le_iff_of_strictMonoOn (strictMonoOn_H1 hM0.le) hs.1 hs.2 hr

/-- Strict sign characterization `H1 M r < 0 ↔ r < bohrRadius₁ M` on $[0, 1)$. -/
theorem bohrRadius₁_lt_iff {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ico (0 : ℝ) 1) :
    H1 M r < 0 ↔ r < bohrRadius₁ M :=
  have hs := bohrRadius₁_spec hM0 hM1
  root_lt_iff_of_strictMonoOn (strictMonoOn_H1 hM0.le) hs.1 hs.2 hr

/-- For `bohrRadius₁ M < r < 1`, `0 < H1 M r`. -/
theorem gt_bohrRadius₁_imp_pos {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr1 : r < 1) (hgt : bohrRadius₁ M < r) :
    0 < H1 M r :=
  have hs := bohrRadius₁_spec hM0 hM1
  gt_root_imp_pos_of_strictMonoOn (strictMonoOn_H1 hM0.le) hs.1 hs.2 hr1 hgt

/-- Characterization of `bohrRadius₂ M`: `bohrRadius₂ M ∈ Ioo 0 1 ∧ H2 M (bohrRadius₂ M) = 0`. -/
theorem bohrRadius₂_spec {M : ℝ} (hM0 : 0 < M) (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    bohrRadius₂ M ∈ Ioo (0 : ℝ) 1 ∧ H2 M (bohrRadius₂ M) = 0 := by
  classical
  have hM : 0 < M ∧ M < 1 / (2 * (Real.log 4 - 1)) := ⟨hM0, hM1⟩
  unfold bohrRadius₂
  split_ifs with h'
  · exact (existsUnique_root_H2 h'.1 h'.2).exists.choose_spec
  · exact absurd hM h'

/-- Uniqueness of `bohrRadius₂ M` in $(0, 1)$. -/
theorem bohrRadius₂_unique {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ioo (0 : ℝ) 1) (hHr : H2 M r = 0) :
    r = bohrRadius₂ M :=
  (existsUnique_root_H2 hM0 hM1).unique ⟨hr, hHr⟩ (bohrRadius₂_spec hM0 hM1)

/-- Sign characterization `H2 M r ≤ 0 ↔ r ≤ bohrRadius₂ M` on $[0, 1)$. -/
theorem bohrRadius₂_le_iff {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ico (0 : ℝ) 1) :
    H2 M r ≤ 0 ↔ r ≤ bohrRadius₂ M :=
  have hs := bohrRadius₂_spec hM0 hM1
  root_le_iff_of_strictMonoOn (strictMonoOn_H2 hM0.le) hs.1 hs.2 hr

/-- Strict sign characterization `H2 M r < 0 ↔ r < bohrRadius₂ M` on $[0, 1)$. -/
theorem bohrRadius₂_lt_iff {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ico (0 : ℝ) 1) :
    H2 M r < 0 ↔ r < bohrRadius₂ M :=
  have hs := bohrRadius₂_spec hM0 hM1
  root_lt_iff_of_strictMonoOn (strictMonoOn_H2 hM0.le) hs.1 hs.2 hr

/-- For `bohrRadius₂ M < r < 1`, `0 < H2 M r`. -/
theorem gt_bohrRadius₂_imp_pos {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr1 : r < 1) (hgt : bohrRadius₂ M < r) :
    0 < H2 M r :=
  have hs := bohrRadius₂_spec hM0 hM1
  gt_root_imp_pos_of_strictMonoOn (strictMonoOn_H2 hM0.le) hs.1 hs.2 hr1 hgt

/-- Characterization of `bohrRadius₃ M`: `bohrRadius₃ M ∈ Ioo 0 1 ∧ H3 M (bohrRadius₃ M) = 0`. -/
theorem bohrRadius₃_spec {M : ℝ} (hM0 : 0 < M) (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    bohrRadius₃ M ∈ Ioo (0 : ℝ) 1 ∧ H3 M (bohrRadius₃ M) = 0 := by
  classical
  have hM : 0 < M ∧ M < 1 / (2 * (Real.log 4 - 1)) := ⟨hM0, hM1⟩
  unfold bohrRadius₃
  split_ifs with h'
  · exact (existsUnique_root_H3 h'.1 h'.2).exists.choose_spec
  · exact absurd hM h'

/-- Uniqueness of `bohrRadius₃ M` in $(0, 1)$. -/
theorem bohrRadius₃_unique {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ioo (0 : ℝ) 1) (hHr : H3 M r = 0) :
    r = bohrRadius₃ M :=
  (existsUnique_root_H3 hM0 hM1).unique ⟨hr, hHr⟩ (bohrRadius₃_spec hM0 hM1)

/-- Sign characterization `H3 M r ≤ 0 ↔ r ≤ bohrRadius₃ M` on $[0, 1)$. -/
theorem bohrRadius₃_le_iff {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ico (0 : ℝ) 1) :
    H3 M r ≤ 0 ↔ r ≤ bohrRadius₃ M :=
  have hs := bohrRadius₃_spec hM0 hM1
  root_le_iff_of_strictMonoOn (strictMonoOn_H3 hM0.le) hs.1 hs.2 hr

/-- Strict sign characterization `H3 M r < 0 ↔ r < bohrRadius₃ M` on $[0, 1)$. -/
theorem bohrRadius₃_lt_iff {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ico (0 : ℝ) 1) :
    H3 M r < 0 ↔ r < bohrRadius₃ M :=
  have hs := bohrRadius₃_spec hM0 hM1
  root_lt_iff_of_strictMonoOn (strictMonoOn_H3 hM0.le) hs.1 hs.2 hr

/-- For `bohrRadius₃ M < r < 1`, `0 < H3 M r`. -/
theorem gt_bohrRadius₃_imp_pos {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr1 : r < 1) (hgt : bohrRadius₃ M < r) :
    0 < H3 M r :=
  have hs := bohrRadius₃_spec hM0 hM1
  gt_root_imp_pos_of_strictMonoOn (strictMonoOn_H3 hM0.le) hs.1 hs.2 hr1 hgt

/-- Characterization of `bohrRadius₄ M`: `bohrRadius₄ M ∈ Ioo 0 1 ∧ H4 M (bohrRadius₄ M) = 0`. -/
theorem bohrRadius₄_spec {M : ℝ} (hM0 : 0 < M) (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    bohrRadius₄ M ∈ Ioo (0 : ℝ) 1 ∧ H4 M (bohrRadius₄ M) = 0 := by
  classical
  have hM : 0 < M ∧ M < 1 / (2 * (Real.log 4 - 1)) := ⟨hM0, hM1⟩
  unfold bohrRadius₄
  split_ifs with h'
  · exact (existsUnique_root_H4 h'.1 h'.2).exists.choose_spec
  · exact absurd hM h'

/-- Uniqueness of `bohrRadius₄ M` in $(0, 1)$. -/
theorem bohrRadius₄_unique {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ioo (0 : ℝ) 1) (hHr : H4 M r = 0) :
    r = bohrRadius₄ M :=
  (existsUnique_root_H4 hM0 hM1).unique ⟨hr, hHr⟩ (bohrRadius₄_spec hM0 hM1)

/-- Sign characterization `H4 M r ≤ 0 ↔ r ≤ bohrRadius₄ M` on $[0, 1)$. -/
theorem bohrRadius₄_le_iff {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ico (0 : ℝ) 1) :
    H4 M r ≤ 0 ↔ r ≤ bohrRadius₄ M :=
  have hs := bohrRadius₄_spec hM0 hM1
  root_le_iff_of_strictMonoOn (strictMonoOn_H4 hM0.le) hs.1 hs.2 hr

/-- Strict sign characterization `H4 M r < 0 ↔ r < bohrRadius₄ M` on $[0, 1)$. -/
theorem bohrRadius₄_lt_iff {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr : r ∈ Ico (0 : ℝ) 1) :
    H4 M r < 0 ↔ r < bohrRadius₄ M :=
  have hs := bohrRadius₄_spec hM0 hM1
  root_lt_iff_of_strictMonoOn (strictMonoOn_H4 hM0.le) hs.1 hs.2 hr

/-- For `bohrRadius₄ M < r < 1`, `0 < H4 M r`. -/
theorem gt_bohrRadius₄_imp_pos {M r : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) (hr1 : r < 1) (hgt : bohrRadius₄ M < r) :
    0 < H4 M r :=
  have hs := bohrRadius₄_spec hM0 hM1
  gt_root_imp_pos_of_strictMonoOn (strictMonoOn_H4 hM0.le) hs.1 hs.2 hr1 hgt

end BohrRadiiDefinitions

/-! ### Critical-Radius Bound for `bohrRadius₂` and Benchmark Bounds at `M = 1` -/

section Bounds

/-- At `bohrRadius₂ M`, `(bohrRadius₂ M) ^ 2 + bohrRadius₂ M ≤ distTarget M`. -/
theorem bohrRadius₂_sq_add_le_distTarget {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    bohrRadius₂ M ^ 2 + bohrRadius₂ M ≤ distTarget M := by
  have hs := bohrRadius₂_spec hM0 hM1
  have hico : bohrRadius₂ M ∈ Ico (0 : ℝ) 1 := ⟨hs.1.1.le, hs.1.2⟩
  have h0 := hs.2
  rw [H2_def] at h0
  have hphi : 0 ≤ 4 * M * phiSeries (bohrRadius₂ M) := by
    nlinarith [phiSeries_nonneg hico]
  have harea : 0 ≤ 4 * M ^ 2 * areaSeries (bohrRadius₂ M) :=
    mul_nonneg (by positivity) (areaSeries_nonneg hico)
  linarith

/-- For `1 / Real.log 4 ≤ M`, `distTarget M ≤ 2 / Real.log 4 - 1`. -/
theorem distTarget_le_two_div_log_four_sub_one {M : ℝ} (hM : 1 / Real.log 4 ≤ M) :
    distTarget M ≤ 2 / Real.log 4 - 1 := by
  have hanti := distTarget_antitone hM
  have hlog4 : Real.log 4 ≠ 0 := by linarith [log_four_sub_one_pos]
  have hval : distTarget (1 / Real.log 4) = 2 / Real.log 4 - 1 := by
    rw [distTarget_def, ← Real.log_four_eq]
    field_simp [hlog4]
    ring
  linarith

/-- Sharp transcendental comparison `2 / Real.log 4 - 1 < 4 / Real.exp 1 - 1`. -/
theorem two_div_log_four_lt_four_div_exp_one :
    2 / Real.log 4 - 1 < 4 / Real.exp 1 - 1 := by
  have hlog4 : 0 < Real.log 4 := by linarith [log_four_sub_one_pos]
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hcmp : Real.exp 1 < 2 * Real.log 4 := by
    rw [Real.log_four_eq]
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  have hdiv : 2 / Real.log 4 < 4 / Real.exp 1 := by
    rw [div_lt_div_iff₀ hlog4 hexp]
    linarith
  linarith

/-- For `0 < M < 1 / (2 * (Real.log 4 - 1))`, `4 / Real.exp 1 - 1 < Real.exp (1 / (2 * M)) - 1`. -/
theorem four_div_exp_one_sub_one_lt_exp_sub_one {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    4 / Real.exp 1 - 1 < Real.exp (1 / (2 * M)) - 1 := by
  have hden : 0 < Real.log 4 - 1 := log_four_sub_one_pos
  have h2M : 2 * M < 1 / (Real.log 4 - 1) := by
    calc 2 * M < 2 * (1 / (2 * (Real.log 4 - 1))) := by linarith
      _ = 1 / (Real.log 4 - 1) := by field_simp [hden.ne']
  have hlt : Real.log 4 - 1 < 1 / (2 * M) := by
    rw [lt_div_iff₀ (by positivity), mul_comm]
    exact (lt_div_iff₀ hden).mp h2M
  have hexp_eq : Real.exp (Real.log 4 - 1) = 4 / Real.exp 1 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  linarith [Real.exp_lt_exp.mpr hlt]

/-- Key univalence-radius bound for the area theorem: for all
`0 < M < 1 / (2 * (Real.log 4 - 1))`, `bohrRadius₂ M < Real.exp (1 / (2 * M)) - 1`. -/
theorem bohrRadius₂_lt_exp_sub_one {M : ℝ} (hM0 : 0 < M)
    (hM1 : M < 1 / (2 * (Real.log 4 - 1))) :
    bohrRadius₂ M < Real.exp (1 / (2 * M)) - 1 := by
  have hs := bohrRadius₂_spec hM0 hM1
  by_cases hM : M < 1 / Real.log 4
  · have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hM_lt : M < 1 / (2 * Real.log 2) := by rwa [Real.log_four_eq] at hM
    have hlt : Real.log 2 < 1 / (2 * M) := by
      rw [lt_div_iff₀ (by positivity), mul_comm]
      calc 2 * M * Real.log 2 = M * (2 * Real.log 2) := by ring
        _ < 1 := (lt_div_iff₀ (by positivity)).mp hM_lt
    have hexp2 : (1 : ℝ) < Real.exp (1 / (2 * M)) - 1 := by
      have h := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log zero_lt_two] at h
      linarith
    exact hs.1.2.trans hexp2
  · have hMge : 1 / Real.log 4 ≤ M := not_lt.mp hM
    have h1 : bohrRadius₂ M < bohrRadius₂ M ^ 2 + bohrRadius₂ M := by
      have : 0 < bohrRadius₂ M ^ 2 := sq_pos_of_pos hs.1.1
      linarith
    have h2 := bohrRadius₂_sq_add_le_distTarget hM0 hM1
    have h3 := distTarget_le_two_div_log_four_sub_one hMge
    have h4 := two_div_log_four_lt_four_div_exp_one
    have h5 := four_div_exp_one_sub_one_lt_exp_sub_one hM0 hM1
    linarith

/-- At `M = 1`, `0 < H1 1 (12 / 100)`. -/
theorem H1_one_pos_of_012 : 0 < H1 1 (12 / 100) := by
  rw [H1_def]
  have hr : (12 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_ge_sq_div_two hr
  linarith [distTarget_one_bounds.2]

/-- At `M = 1`, `bohrRadius₁ 1 < 12 / 100`. -/
theorem bohrRadius₁_one_lt : bohrRadius₁ 1 < 12 / 100 := by
  have hM := one_mem_bohrParamRange
  have hr : (12 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  by_contra hle
  have h0 := (bohrRadius₁_le_iff hM.1 hM.2 hr).mpr (not_lt.mp hle)
  linarith [H1_one_pos_of_012]

/-- At `M = 1`, `H1 1 (12 / 100) + distTarget 1 < 295 / 1000`. -/
theorem H1_one_lhs_lt_0295 : H1 1 (12 / 100) + distTarget 1 < 295 / 1000 := by
  rw [H1_def]
  have hr : (12 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_le_sq_div_two_mul_one_sub hr
  norm_num at hphi ⊢
  linarith

/-- At `M = 1`, `0 < H2 1 (17 / 100)`. -/
theorem H2_one_pos_of_017 : 0 < H2 1 (17 / 100) := by
  rw [H2_def]
  have hr : (17 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_ge_sq_div_two hr
  have harea := areaSeries_nonneg hr
  linarith [distTarget_one_bounds.2]

/-- At `M = 1`, `bohrRadius₂ 1 < 17 / 100`. -/
theorem bohrRadius₂_one_lt : bohrRadius₂ 1 < 17 / 100 := by
  have hM := one_mem_bohrParamRange
  have hr : (17 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  by_contra hle
  have h0 := (bohrRadius₂_le_iff hM.1 hM.2 hr).mpr (not_lt.mp hle)
  linarith [H2_one_pos_of_017]

/-- At `M = 1`, `H2 1 (17 / 100) + distTarget 1 < 295 / 1000`. -/
theorem H2_one_lhs_lt_0295 : H2 1 (17 / 100) + distTarget 1 < 295 / 1000 := by
  rw [H2_def]
  have hr : (17 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_le_sq_div_two_mul_one_sub hr
  have harea := areaSeries_le_pow_four_div_two_mul_one_sub_sq hr
  norm_num at hphi harea ⊢
  linarith

/-- At `M = 1`, `0 < H2 1 (18 / 100)`. -/
theorem H2_one_pos_of_018 : 0 < H2 1 (18 / 100) := by
  rw [H2_def]
  have hr : (18 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_ge_sq_div_two hr
  have harea := areaSeries_nonneg hr
  linarith [distTarget_one_bounds.2]

/-- At `M = 1`, `bohrRadius₂ 1 < 18 / 100`. -/
theorem bohrRadius₂_one_lt_018 : bohrRadius₂ 1 < 18 / 100 := by
  have hM := one_mem_bohrParamRange
  have hr : (18 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  by_contra hle
  have h0 := (bohrRadius₂_le_iff hM.1 hM.2 hr).mpr (not_lt.mp hle)
  linarith [H2_one_pos_of_018]

/-- At `M = 1`, `0 < H3 1 (12 / 100)`. -/
theorem H3_one_pos_of_012 : 0 < H3 1 (12 / 100) := by
  rw [H3_def]
  have hr : (12 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_ge_sq_div_two hr
  linarith [Real.neg_log_one_sub_sub_nonneg hr.2, distTarget_one_bounds.2]

/-- At `M = 1`, `bohrRadius₃ 1 < 12 / 100`. -/
theorem bohrRadius₃_one_lt : bohrRadius₃ 1 < 12 / 100 := by
  have hM := one_mem_bohrParamRange
  have hr : (12 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  by_contra hle
  have h0 := (bohrRadius₃_le_iff hM.1 hM.2 hr).mpr (not_lt.mp hle)
  linarith [H3_one_pos_of_012]

/-- At `M = 1`, `H3 1 (12 / 100) + distTarget 1 < 295 / 1000`. -/
theorem H3_one_lhs_lt_0295 : H3 1 (12 / 100) + distTarget 1 < 295 / 1000 := by
  rw [H3_def]
  have hr : (12 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_le_sq_div_two_mul_one_sub hr
  have hlog := neg_log_one_sub_le_div_one_sub hr.2
  norm_num at hphi hlog ⊢
  linarith

/-- At `M = 1`, `0 < H4 1 (30 / 100)`. -/
theorem H4_one_pos_of_030 : 0 < H4 1 (30 / 100) := by
  rw [H4_def]
  have hr : (30 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_ge_sq_div_two hr
  have href := refinedSeries_ge_pow_four_div_four hr
  have hsq : ((30 / 100 : ℝ) + 2 * 1 * ((30 / 100 : ℝ) ^ 2 / 2)) ^ 2 ≤
      ((30 / 100 : ℝ) + 2 * 1 * phiSeries (30 / 100)) ^ 2 := by
    have h0 : (0 : ℝ) ≤ 30 / 100 + 2 * 1 * ((30 / 100 : ℝ) ^ 2 / 2) := by norm_num
    nlinarith
  have hfac : (0 : ℝ) ≤ 4 * 1 ^ 2 * (30 / 100) / (1 - 30 / 100) := by norm_num
  have hterm : 4 * 1 ^ 2 * (30 / 100) / (1 - 30 / 100) * ((30 / 100 : ℝ) ^ 4 / 4) ≤
      4 * 1 ^ 2 * (30 / 100) / (1 - 30 / 100) * refinedSeries (30 / 100) :=
    mul_le_mul_of_nonneg_left href hfac
  linarith [distTarget_one_bounds.2]

/-- At `M = 1`, `bohrRadius₄ 1 < 30 / 100`. -/
theorem bohrRadius₄_one_lt : bohrRadius₄ 1 < 30 / 100 := by
  have hM := one_mem_bohrParamRange
  have hr : (30 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  by_contra hle
  have h0 := (bohrRadius₄_le_iff hM.1 hM.2 hr).mpr (not_lt.mp hle)
  linarith [H4_one_pos_of_030]

/-- At `M = 1`, `H4 1 (30 / 100) + distTarget 1 < 295 / 1000`. -/
theorem H4_one_lhs_lt_0295 : H4 1 (30 / 100) + distTarget 1 < 295 / 1000 := by
  rw [H4_def]
  have hr : (30 / 100 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have hphi := phiSeries_le_sq_add_cube_tail hr
  have href := refinedSeries_le_pow_four_add_tail hr
  have hphi0 := phiSeries_nonneg hr
  have hsq : ((30 / 100 : ℝ) + 2 * 1 * phiSeries (30 / 100)) ^ 2 ≤
      ((30 / 100 : ℝ) + 2 * 1 * ((30 / 100 : ℝ) ^ 2 / 2 +
        (30 / 100 : ℝ) ^ 3 / (6 * (1 - 30 / 100)))) ^ 2 := by
    have h0 : (0 : ℝ) ≤ 30 / 100 + 2 * 1 * phiSeries (30 / 100) := by linarith
    nlinarith
  have hfac : (0 : ℝ) ≤ 4 * 1 ^ 2 * (30 / 100) / (1 - 30 / 100) := by norm_num
  have hterm : 4 * 1 ^ 2 * (30 / 100) / (1 - 30 / 100) * refinedSeries (30 / 100) ≤
      4 * 1 ^ 2 * (30 / 100) / (1 - 30 / 100) *
        ((30 / 100 : ℝ) ^ 4 / 4 + (30 / 100 : ℝ) ^ 6 / (36 * (1 - (30 / 100 : ℝ) ^ 2))) :=
    mul_le_mul_of_nonneg_left href hfac
  norm_num at hphi href hsq hterm ⊢
  linarith

/-- At `M = 1`, `0 < H4 1 (31 / 100)`. -/
theorem H4_one_pos_of_031 : 0 < H4 1 (31 / 100) := by
  have hM := one_mem_bohrParamRange
  exact gt_bohrRadius₄_imp_pos hM.1 hM.2 (by norm_num)
    (bohrRadius₄_one_lt.trans (by norm_num))

/-- At `M = 1`, `bohrRadius₄ 1 < 31 / 100`. -/
theorem bohrRadius₄_one_lt_031 : bohrRadius₄ 1 < 31 / 100 :=
  bohrRadius₄_one_lt.trans (by norm_num)

end Bounds

end Papers.arxiv_2104_04509
