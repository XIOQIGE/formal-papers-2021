module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henderson, "Slow and fast
   minimal speed traveling waves of the FKPP equation with chemotaxis", arXiv:2102.06065,
   https://arxiv.org/abs/2102.06065, DOI: https://doi.org/10.1016/j.matpur.2022.09.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Analysis.ODE.DirichletBVP
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# 1D Linear ODE, Harnack, Maximum Principle, Dirichlet BVP, and $C^2_{\mathrm{loc}}$ Compactness

Reusable 1D linear ODE toolkit for `arXiv:2102.06065`: Riccati Harnack inequalities, strong maximum
principle and Hopf lemma, linear Dirichlet BVP solver (`-u'' - b u' + q u = f` with `q ≥ 1`),
domain-independent Landau–Hadamard $C^1$ bounds, derivative decay at $\pm\infty$, and diagonal
Arzelà–Ascoli $C^2_{\mathrm{loc}}(\mathbb{R})$ compactness.

## Main declarations

- `harnack_logDeriv_bound_Icc`, `harnack_exp_bound_Icc`,
  `harnack_exp_bound_univ`
- `eq_zero_of_nonneg_of_deriv2_le`,
  `eq_zero_of_nonneg_of_deriv2_le_left`,
  `pos_of_nonneg_secondOrderODE_Icc`,
  `deriv_neg_at_right_of_nonneg_secondOrderODE_Icc`,
  `pos_of_nonneg_secondOrderODE_univ`
- `exists_unique_linearDirichletBVP`, `linearDirichletBVP`,
  `linearDirichletBVP_def`, `linearDirichletBVP_contDiff`,
  `linearDirichletBVP_ode`, `linearDirichletBVP_left`,
  `linearDirichletBVP_right`, `linearDirichletBVP_unique_on`,
  `linearDirichletBVP_nonneg`, `linearDirichletBVP_sub_norm_le`,
  `linearDirichletBVP_deriv_bound`,
  `exists_unique_linearDirichletBVP₀`, `linearDirichletBVP₀`,
  `linearDirichletBVP₀_def`, `linearDirichletBVP₀_contDiff`,
  `linearDirichletBVP₀_ode`, `linearDirichletBVP₀_left`,
  `linearDirichletBVP₀_right`, `linearDirichletBVP₀_unique_on`,
  `linearDirichletBVP₀_nonneg`, `linearDirichletBVP₀_sub_norm_le`
- `deriv_bound_of_ode_Icc`, `tendsto_deriv_zero_of_tendsto_atTop`,
  `tendsto_deriv_zero_of_tendsto_atBot`,
  `exists_subseq_tendstoLocallyUniformly_c2`

## Source correspondence

- Supporting 1D linear elliptic/ODE analysis used throughout `arXiv:2102.06065`
  (`negative_chemo.tex`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Filter Metric Real Set Topology

private lemma contDiff_deriv_one {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (deriv u) := by
  simpa [iteratedDeriv_one] using hu.iterate_deriv' 1 1

private lemma hasDerivAt_pair_of_contDiff {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x :=
  ⟨(hu.differentiable (by decide) x).hasDerivAt,
    ((contDiff_deriv_one hu).differentiable one_ne_zero x).hasDerivAt⟩

private lemma hasDerivAt_pair_neg {u : ℝ → ℝ} {x : ℝ}
    (h : HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x) :
    HasDerivAt (fun s ↦ -u s) (deriv (fun s ↦ -u s) x) x ∧
      HasDerivAt (deriv fun s ↦ -u s) (deriv (deriv fun s ↦ -u s) x) x := by
  have hd1 : deriv (fun s ↦ -u s) = fun s ↦ -deriv u s := funext fun _ ↦ deriv.neg
  have hd2 : deriv (fun s ↦ -deriv u s) x = -deriv (deriv u) x := deriv.neg
  rw [hd1, hd2]; exact ⟨h.1.neg, h.2.neg⟩

private lemma hasDerivAt_pair_neg_of_contDiff {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    HasDerivAt (fun s ↦ -u s) (deriv (fun s ↦ -u s) x) x ∧
      HasDerivAt (deriv fun s ↦ -u s) (deriv (deriv fun s ↦ -u s) x) x :=
  hasDerivAt_pair_neg (hasDerivAt_pair_of_contDiff hu x)

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Ioo a b, f' x ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
    (fun x hx ↦ (hd x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
      rw [(hd x hx').deriv]; exact hnp x hx')

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Ioo a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) :=
  fun _ hx _ hy hxy ↦ neg_le_neg_iff.mp <| antitoneOn_Icc_of_hasDerivAt_nonpos hf.neg
    (fun t ht ↦ (hd t ht).neg) (fun t ht ↦ neg_nonpos.mpr (hnn t ht)) hx hy hxy

/-! ### 1. 1D Riccati Harnack Inequality -/

section Harnack

/-- Riccati blow-up contradiction going left on `[x₀ - L, x₀]` when `q x₀ > max (2B+2) (2/L)`. -/
private lemma riccati_upper_contradiction {q b d : ℝ → ℝ} {x₀ L B : ℝ}
    (hL : 0 < L) (hB : 0 ≤ B) (hq_cont : ContinuousOn q (Icc (x₀ - L) x₀))
    (hq_deriv : ∀ x ∈ Ioo (x₀ - L) x₀, HasDerivAt q (-(q x) ^ 2 - b x * q x - d x) x)
    (hb : ∀ x ∈ Ioo (x₀ - L) x₀, |b x| ≤ B) (hd : ∀ x ∈ Ioo (x₀ - L) x₀, |d x| ≤ B)
    (hq₀ : 2 * B + 2 < q x₀) (hL_big : 2 / L < q x₀) : False := by
  have hq_gt : ∀ x ∈ Icc (x₀ - L) x₀, 2 * B + 2 < q x := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {x ∈ Icc (x₀ - L) x₀ | q x ≤ 2 * B + 2}
    have hS_ne : S.Nonempty := by obtain ⟨x, hx, hqx⟩ := hnot; exact ⟨x, hx, hqx⟩
    have hS_bdd : BddAbove S := ⟨x₀, fun _ hx ↦ hx.1.2⟩
    let s := sSup S
    have hs_S : s ∈ S :=
      (hq_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem hS_ne hS_bdd
    have hs_lt : s < x₀ := lt_of_le_of_ne hs_S.1.2 fun h ↦ by linarith [h ▸ hs_S.2]
    have hq_above : ∀ x ∈ Ioo s x₀, 2 * B + 2 < q x := fun x hx ↦ by
      by_contra hle; push Not at hle
      exact (le_csSup hS_bdd ⟨⟨hs_S.1.1.trans hx.1.le, hx.2.le⟩, hle⟩).not_gt hx.1
    have hanti := antitoneOn_Icc_of_hasDerivAt_nonpos (hq_cont.mono (Icc_subset_Icc_left hs_S.1.1))
      (fun x hx ↦ hq_deriv x ⟨hs_S.1.1.trans_lt hx.1, hx.2⟩) (fun x hx ↦ by
        have hxL : x ∈ Ioo (x₀ - L) x₀ := ⟨hs_S.1.1.trans_lt hx.1, hx.2⟩
        have := hq_above x hx; have := abs_le.mp (hb x hxL)
        have := abs_le.mp (hd x hxL); nlinarith)
    linarith [hanti (left_mem_Icc.mpr hs_lt.le) (right_mem_Icc.mpr hs_lt.le) hs_lt.le, hs_S.2]
  have hq_pos : ∀ x ∈ Icc (x₀ - L) x₀, 0 < q x := fun x hx ↦ by linarith [hq_gt x hx]
  let r : ℝ → ℝ := fun x ↦ (q x)⁻¹ - x / 2
  have hr_mono := monotoneOn_Icc_of_hasDerivAt_nonneg (f := r)
    ((hq_cont.inv₀ fun x hx ↦ (hq_pos x hx).ne').sub (continuousOn_id.div_const 2))
    (fun x hx ↦ ((hq_deriv x hx).inv (hq_pos x (Ioo_subset_Icc_self hx)).ne').sub
      (by simpa using (hasDerivAt_id x).div_const 2))
    (fun x hx ↦ by
      have := hq_gt x (Ioo_subset_Icc_self hx)
      have hsq : 0 < (q x) ^ 2 := sq_pos_of_pos (hq_pos x (Ioo_subset_Icc_self hx))
      have := abs_le.mp (hb x hx); have := abs_le.mp (hd x hx)
      rw [sub_nonneg, inv_eq_one_div, div_le_div_iff₀ two_pos hsq]; nlinarith)
  have hle : (q (x₀ - L))⁻¹ - (x₀ - L) / 2 ≤ (q x₀)⁻¹ - x₀ / 2 :=
    hr_mono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hinv_pos := inv_pos.mpr (hq_pos (x₀ - L) (left_mem_Icc.mpr (by linarith)))
  have h2 : (q x₀)⁻¹ < L / 2 := by
    rw [inv_lt_comm₀ (hq_pos x₀ (right_mem_Icc.mpr (by linarith))) (by positivity)]
    simpa [div_eq_mul_inv] using hL_big
  linarith

private lemma exists_step_lt_one {M : ℝ} (hM : 2 < M) : ∃ L : ℝ, 0 < L ∧ L < 1 ∧ 2 / L < M := by
  have h2div : 2 / M < 1 := (div_lt_one (by linarith)).mpr hM
  have hpos : 0 < 2 / M := div_pos two_pos (by linarith)
  refine ⟨(1 + 2 / M) / 2, by linarith, by linarith, (div_lt_iff₀ (by linarith)).mpr ?_⟩
  have hmul : 2 / M * M = 2 := div_mul_cancel₀ 2 (by linarith); nlinarith

/-- **1D Riccati Harnack logarithmic derivative bound** on `[-a + 1, a - 1]`. -/
theorem harnack_logDeriv_bound_Icc {a B : ℝ} (hB : 0 ≤ B) {u b d : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc (-a) a)) (hu'_cont : ContinuousOn (deriv u) (Icc (-a) a))
    (hu_diff : ∀ x ∈ Ioo (-a) a,
      HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hu_pos : ∀ x ∈ Ioo (-a) a, 0 < u x)
    (hode : ∀ x ∈ Ioo (-a) a,
      |b x| ≤ B ∧ |d x| ≤ B ∧ deriv (deriv u) x + b x * deriv u x + d x * u x = 0)
    {x : ℝ} (hx : x ∈ Icc (-a + 1) (a - 1)) : |deriv u x / u x| ≤ 2 * B + 2 := by
  let q : ℝ → ℝ := fun t ↦ deriv u t / u t
  have hq_deriv : ∀ t ∈ Ioo (-a) a, HasDerivAt q (-(q t) ^ 2 - b t * q t - d t) t := fun t ht ↦ by
    have hut := hu_pos t ht
    convert (hu_diff t ht).2.div (hu_diff t ht).1 hut.ne' using 1
    have hdd : deriv (deriv u) t = -b t * deriv u t - d t * u t := by linarith [(hode t ht).2.2]
    simp only [q]; rw [hdd]; field_simp [hut.ne']; ring
  rw [abs_le]; constructor
  · by_contra hlt; push Not at hlt
    obtain ⟨L, hL_pos, hL_lt1, h2L⟩ := exists_step_lt_one (M := -q x) (by linarith)
    have hneg_oo : ∀ t ∈ Icc (-x - L) (-x), -t ∈ Ioo (-a) a := fun t ht ↦
      ⟨by linarith [hx.1, ht.2], by linarith [hx.2, ht.1, hL_lt1]⟩
    let Q : ℝ → ℝ := fun t ↦ -q (-t)
    exact riccati_upper_contradiction (q := Q) (b := fun t ↦ -b (-t)) (d := fun t ↦ d (-t))
      hL_pos hB
      (((hu'_cont.comp continuousOn_neg fun t ht ↦ Ioo_subset_Icc_self (hneg_oo t ht)).div
        (hu_cont.comp continuousOn_neg fun t ht ↦ Ioo_subset_Icc_self (hneg_oo t ht))
        fun t ht ↦ (hu_pos (-t) (hneg_oo t ht)).ne').neg)
      (fun t ht ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ q (-s))
            ((-(q (-t)) ^ 2 - b (-t) * q (-t) - d (-t)) * (-1)) t :=
          (hq_deriv (-t) (hneg_oo t (Ioo_subset_Icc_self ht))).comp t (hasDerivAt_neg t)
        convert h1.neg using 1; simp only [Q]; ring)
      (fun t ht ↦ by simpa using (hode (-t) (hneg_oo t (Ioo_subset_Icc_self ht))).1)
      (fun t ht ↦ (hode (-t) (hneg_oo t (Ioo_subset_Icc_self ht))).2.1)
      (by simpa [Q] using (show 2 * B + 2 < -q x by linarith)) (by simpa [Q] using h2L)
  · by_contra hlt; push Not at hlt
    obtain ⟨L, hL_pos, hL_lt1, h2L⟩ := exists_step_lt_one (M := q x) (by linarith)
    have hsub_oo : ∀ t ∈ Icc (x - L) x, t ∈ Ioo (-a) a := fun t ht ↦
      ⟨by linarith [hx.1, ht.1, hL_lt1], by linarith [hx.2, ht.2]⟩
    exact riccati_upper_contradiction hL_pos hB
      ((hu'_cont.mono fun t ht ↦ Ioo_subset_Icc_self (hsub_oo t ht)).div
        (hu_cont.mono fun t ht ↦ Ioo_subset_Icc_self (hsub_oo t ht))
        fun t ht ↦ (hu_pos t (hsub_oo t ht)).ne')
      (fun t ht ↦ hq_deriv t (hsub_oo t (Ioo_subset_Icc_self ht)))
      (fun t ht ↦ (hode t (hsub_oo t (Ioo_subset_Icc_self ht))).1)
      (fun t ht ↦ (hode t (hsub_oo t (Ioo_subset_Icc_self ht))).2.1) hlt h2L

/-- **1D exponential Harnack inequality** on `[-a + 1, a - 1]`. -/
theorem harnack_exp_bound_Icc {a B : ℝ} (hB : 0 ≤ B) {u b d : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc (-a) a)) (hu'_cont : ContinuousOn (deriv u) (Icc (-a) a))
    (hu_diff : ∀ x ∈ Ioo (-a) a,
      HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hu_pos : ∀ x ∈ Ioo (-a) a, 0 < u x)
    (hode : ∀ x ∈ Ioo (-a) a,
      |b x| ≤ B ∧ |d x| ≤ B ∧ deriv (deriv u) x + b x * deriv u x + d x * u x = 0)
    {x y : ℝ} (hx : x ∈ Icc (-a + 1) (a - 1)) (hy : y ∈ Icc (-a + 1) (a - 1)) :
    u x ≤ u y * Real.exp ((2 * B + 2) * |x - y|) := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ Real.log (u s)) (f' := fun s ↦ deriv u s / u s) (C := 2 * B + 2)
    (fun t ht ↦ ((hu_diff t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1.log
      (hu_pos t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne').hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact harnack_logDeriv_bound_Icc hB hu_cont hu'_cont hu_diff hu_pos hode ht)
    (convex_Icc (-a + 1) (a - 1)) hy hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hexp := Real.exp_le_exp.mpr
    (show Real.log (u x) ≤ Real.log (u y) + (2 * B + 2) * |x - y| by linarith [(abs_le.mp hmv).2])
  rwa [Real.exp_log (hu_pos x ⟨by linarith [hx.1], by linarith [hx.2]⟩), Real.exp_add,
    Real.exp_log (hu_pos y ⟨by linarith [hy.1], by linarith [hy.2]⟩)] at hexp

/-- **Whole-line 1D exponential Harnack inequality** for positive `C²` solutions of
`u'' + b u' + d u = 0` on `ℝ`. -/
theorem harnack_exp_bound_univ {B : ℝ} (hB : 0 ≤ B) {u b d : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hu_pos : ∀ x, 0 < u x)
    (hode : ∀ x, |b x| ≤ B ∧ |d x| ≤ B ∧ deriv (deriv u) x + b x * deriv u x + d x * u x = 0)
    (x y : ℝ) : u x ≤ u y * Real.exp ((2 * B + 2) * |x - y|) := by
  let a : ℝ := max |x| |y| + 1
  have h1 := abs_le.mp (le_max_left |x| |y|); have h2 := abs_le.mp (le_max_right |x| |y|)
  have hx : x ∈ Icc (-a + 1) (a - 1) := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hy : y ∈ Icc (-a + 1) (a - 1) := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  exact harnack_exp_bound_Icc hB hu.continuous.continuousOn
    (contDiff_deriv_one hu).continuous.continuousOn (fun t _ ↦ hasDerivAt_pair_of_contDiff hu t)
    (fun t _ ↦ hu_pos t) (fun t _ ↦ hode t) hx hy

end Harnack

/-! ### 2. 1D Strong Maximum Principle, Positivity, and Hopf Lemma -/

section MaximumPrinciple

private lemma hasDerivAt_exp_linear (c x₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * (t - x₀))) (Real.exp (c * (x - x₀)) * c) x :=
  (by simpa using ((hasDerivAt_id x).sub_const x₀).const_mul c :
    HasDerivAt (fun t : ℝ ↦ c * (t - x₀)) c x).exp

private lemma continuousOn_exp_linear (c x₀ : ℝ) (s : Set ℝ) :
    ContinuousOn (fun t : ℝ ↦ Real.exp (c * (t - x₀))) s :=
  (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (c * (t - x₀))).continuousOn

private lemma antitoneOn_exp_energy {u v x₀ c : ℝ} {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Icc u v)) (hh'_cont : ContinuousOn (deriv h) (Icc u v))
    (hh_diff : ∀ x ∈ Ioo u v,
      HasDerivAt h (deriv h x) x ∧ HasDerivAt (deriv h) (deriv (deriv h) x) x)
    (hle : ∀ x ∈ Ioo u v, deriv (deriv h) x ≤ c ^ 2 * h x) :
    AntitoneOn (fun x ↦ (deriv h x + c * h x) * Real.exp (-c * (x - x₀))) (Icc u v) :=
  antitoneOn_Icc_of_hasDerivAt_nonpos
    (f' := fun x ↦ (deriv (deriv h) x - c ^ 2 * h x) * Real.exp (-c * (x - x₀)))
    ((hh'_cont.add (continuousOn_const.mul hh_cont)).mul (continuousOn_exp_linear (-c) x₀ _))
    (fun x hx ↦ by
      have h1 : HasDerivAt (fun t ↦ deriv h t + c * h t) (deriv (deriv h) x + c * deriv h x) x :=
        (hh_diff x hx).2.fun_add ((hh_diff x hx).1.const_mul c)
      convert h1.fun_mul (hasDerivAt_exp_linear (-c) x₀ x) using 1; ring)
    (fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle x hx)) (Real.exp_pos _).le)

/-- **Rightward 1D strong maximum principle / zero Cauchy data uniqueness**: a nonnegative function
`h` on `[x₀, b]` with `h x₀ = 0`, `h' x₀ = 0`, and `h'' ≤ M h` on `(x₀, b)` vanishes identically
on `[x₀, b]`. -/
theorem eq_zero_of_nonneg_of_deriv2_le {x₀ b : ℝ} (hxb : x₀ < b) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Icc x₀ b)) (hh'_cont : ContinuousOn (deriv h) (Icc x₀ b))
    (hh_diff : ∀ x ∈ Ioo x₀ b,
      HasDerivAt h (deriv h x) x ∧ HasDerivAt (deriv h) (deriv (deriv h) x) x)
    (hh_nn : ∀ x ∈ Icc x₀ b, 0 ≤ h x) (hh₀ : h x₀ = 0) (hh'₀ : deriv h x₀ = 0)
    (hM_ex : ∃ M > 0, ∀ x ∈ Ioo x₀ b, deriv (deriv h) x ≤ M * h x) :
    ∀ x ∈ Icc x₀ b, h x = 0 := by
  obtain ⟨M, hM, hM_le⟩ := hM_ex; let K : ℝ := Real.sqrt M
  have hE_anti := antitoneOn_exp_energy (x₀ := x₀) (c := K) hh_cont hh'_cont hh_diff
    (fun x hx ↦ by rw [Real.sq_sqrt hM.le]; exact hM_le x hx)
  let F : ℝ → ℝ := fun x ↦ h x * Real.exp (K * (x - x₀))
  have hF_anti := antitoneOn_Icc_of_hasDerivAt_nonpos (f := F)
    (f' := fun x ↦ (deriv h x + K * h x) * Real.exp (K * (x - x₀)))
    (hh_cont.mul (continuousOn_exp_linear K x₀ _))
    (fun x hx ↦ by convert (hh_diff x hx).1.fun_mul (hasDerivAt_exp_linear K x₀ x) using 1; ring)
    (fun x hx ↦ by
      have hEx := hE_anti (left_mem_Icc.mpr hxb.le) (Ioo_subset_Icc_self hx) hx.1.le
      simp only [hh₀, hh'₀, mul_zero, add_zero, zero_mul] at hEx
      exact mul_nonpos_of_nonpos_of_nonneg
        (nonpos_of_mul_nonpos_left hEx (Real.exp_pos _)) (Real.exp_pos _).le)
  intro x hx
  have hFx : F x ≤ 0 := (show F x₀ = 0 by simp [F, hh₀]) ▸ hF_anti (left_mem_Icc.mpr hxb.le) hx hx.1
  exact le_antisymm (nonpos_of_mul_nonpos_left hFx (Real.exp_pos _)) (hh_nn x hx)

/-- **Leftward 1D strong maximum principle / zero Cauchy data uniqueness**: a nonnegative function
`h` on `[a, x₀]` with `h x₀ = 0`, `h' x₀ = 0`, and `h'' ≤ M h` on `(a, x₀)` vanishes identically
on `[a, x₀]`. -/
theorem eq_zero_of_nonneg_of_deriv2_le_left {a x₀ : ℝ} (hax : a < x₀) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Icc a x₀)) (hh'_cont : ContinuousOn (deriv h) (Icc a x₀))
    (hh_diff : ∀ x ∈ Ioo a x₀,
      HasDerivAt h (deriv h x) x ∧ HasDerivAt (deriv h) (deriv (deriv h) x) x)
    (hh_nn : ∀ x ∈ Icc a x₀, 0 ≤ h x) (hh₀ : h x₀ = 0) (hh'₀ : deriv h x₀ = 0)
    (hM_ex : ∃ M > 0, ∀ x ∈ Ioo a x₀, deriv (deriv h) x ≤ M * h x) :
    ∀ x ∈ Icc a x₀, h x = 0 := by
  obtain ⟨M, hM, hM_le⟩ := hM_ex; let K : ℝ := Real.sqrt M
  have hE_anti := antitoneOn_exp_energy (x₀ := x₀) (c := -K) hh_cont hh'_cont hh_diff
    (fun x hx ↦ by rw [neg_sq, Real.sq_sqrt hM.le]; exact hM_le x hx)
  let F : ℝ → ℝ := fun x ↦ h x * Real.exp (-K * (x - x₀))
  have hF_mono := monotoneOn_Icc_of_hasDerivAt_nonneg (f := F)
    (f' := fun x ↦ (deriv h x + -K * h x) * Real.exp (-K * (x - x₀)))
    (hh_cont.mul (continuousOn_exp_linear (-K) x₀ _))
    (fun x hx ↦ by convert (hh_diff x hx).1.fun_mul (hasDerivAt_exp_linear (-K) x₀ x) using 1; ring)
    (fun x hx ↦ by
      have hEx := hE_anti (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hax.le) hx.2.le
      simp only [hh₀, hh'₀, mul_zero, add_zero, zero_mul] at hEx
      exact mul_nonneg (nonneg_of_mul_nonneg_left hEx (Real.exp_pos _)) (Real.exp_pos _).le)
  intro x hx
  have hFx : F x ≤ 0 :=
    (show F x₀ = 0 by simp [F, hh₀]) ▸ hF_mono hx (right_mem_Icc.mpr hax.le) hx.2
  exact le_antisymm (nonpos_of_mul_nonpos_left hFx (Real.exp_pos _)) (hh_nn x hx)

/-- Auxiliary Grönwall uniqueness for a second-order linear ODE with zero Cauchy data at `x₀`. -/
private lemma eq_zero_of_secondOrderODE_zero_cauchy {a c x₀ B : ℝ} (hx₀ : x₀ ∈ Icc a c)
    (hB : 0 ≤ B) {u b d : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a c)) (hu'_cont : ContinuousOn (deriv u) (Icc a c))
    (hu_diff : ∀ x ∈ Ioo a c,
      HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hode : ∀ x ∈ Ioo a c,
      |b x| ≤ B ∧ |d x| ≤ B ∧ deriv (deriv u) x + b x * deriv u x + d x * u x = 0)
    (hu₀ : u x₀ = 0) (hu'₀ : deriv u x₀ = 0) : ∀ x ∈ Icc a c, u x = 0 := by
  let f : ℝ → ℝ × ℝ := fun x ↦ (u x, deriv u x)
  let f' : ℝ → ℝ × ℝ := fun x ↦ (deriv u x, deriv (deriv u) x)
  have hK_bound : ∀ x ∈ Ioo a c, ‖f' x‖ ≤ (2 * B + 1) * ‖f x‖ + 0 := fun x hx ↦ by
    rw [add_zero, Prod.norm_def, Prod.norm_def]; simp only [Real.norm_eq_abs]
    have hdd : |deriv (deriv u) x| ≤ B * |deriv u x| + B * |u x| := by
      rw [show deriv (deriv u) x = -(b x * deriv u x + d x * u x) by linarith [(hode x hx).2.2],
        abs_neg]
      have htri : |b x * deriv u x + d x * u x| ≤ |b x| * |deriv u x| + |d x| * |u x| := by
        simpa [abs_mul] using abs_add_le (b x * deriv u x) (d x * u x)
      have := mul_le_mul_of_nonneg_right (hode x hx).1 (abs_nonneg (deriv u x))
      have := mul_le_mul_of_nonneg_right (hode x hx).2.1 (abs_nonneg (u x)); linarith
    have h1 := le_max_left |u x| |deriv u x|; have h2 := le_max_right |u x| |deriv u x|
    have := le_trans (abs_nonneg _) h1; exact max_le (by nlinarith) (by nlinarith)
  intro x hx
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := f) (f' := f')
    (δ := 0) (K := 2 * B + 1) (ε := 0) hx₀ (hu_cont.prodMk hu'_cont)
    (fun t ht ↦ HasDerivAt.prodMk (hu_diff t ht).1 (hu_diff t ht).2)
    (by simp [f, hu₀, hu'₀]) hK_bound x hx
  rw [gronwallBound_ε0_δ0] at hgr; exact congrArg Prod.fst (norm_le_zero_iff.mp hgr)

/-- **Interior strict positivity** for a nonnegative solution of `u'' + b u' + d u = 0` on
`[-a, a]` with `u (-a) > 0`. -/
theorem pos_of_nonneg_secondOrderODE_Icc {a : ℝ} (ha : 0 < a) {u b d : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc (-a) a)) (hu'_cont : ContinuousOn (deriv u) (Icc (-a) a))
    (hu_diff : ∀ x ∈ Ioo (-a) a,
      HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hu_nn : ∀ x ∈ Icc (-a) a, 0 ≤ u x) (hu_left : 0 < u (-a))
    (hode_ex : ∃ B ≥ 0, ∀ x ∈ Ioo (-a) a,
      |b x| ≤ B ∧ |d x| ≤ B ∧ deriv (deriv u) x + b x * deriv u x + d x * u x = 0) :
    ∀ x ∈ Ico (-a) a, 0 < u x := by
  obtain ⟨B, hB, hode⟩ := hode_ex; intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt; · exact hu_left
  have hx_oo : x ∈ Ioo (-a) a := ⟨hx_gt, hx.2⟩
  rcases eq_or_lt_of_le (hu_nn x (Ioo_subset_Icc_self hx_oo)) with hux0 | hux_pos
  · exfalso
    have hmin : IsLocalMin u x :=
      Filter.eventually_of_mem (Icc_mem_nhds hx_oo.1 hx_oo.2) fun t ht ↦ hux0.symm ▸ hu_nn t ht
    linarith [eq_zero_of_secondOrderODE_zero_cauchy (Ioo_subset_Icc_self hx_oo) hB
      hu_cont hu'_cont hu_diff hode hux0.symm (hmin.hasDerivAt_eq_zero (hu_diff x hx_oo).1)
      (-a) (left_mem_Icc.mpr (by linarith [ha]))]
  · exact hux_pos

/-- **1D Hopf lemma at the right endpoint**: if `u ≥ 0` solves `u'' + b u' + d u = 0` on `(-a, a)`
with `u (-a) > 0` and `u a = 0`, then `deriv u a < 0`. -/
theorem deriv_neg_at_right_of_nonneg_secondOrderODE_Icc {a : ℝ} (ha : 0 < a) {u b d : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc (-a) a)) (hu'_cont : ContinuousOn (deriv u) (Icc (-a) a))
    (hu_diff : ∀ x ∈ Ioo (-a) a,
      HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hu_nn : ∀ x ∈ Icc (-a) a, 0 ≤ u x) (hu_left : 0 < u (-a)) (hu_right : u a = 0)
    (hode_ex : ∃ B ≥ 0, ∀ x ∈ Ioo (-a) a,
      |b x| ≤ B ∧ |d x| ≤ B ∧ deriv (deriv u) x + b x * deriv u x + d x * u x = 0) :
    deriv u a < 0 := by
  obtain ⟨B, hB, hode⟩ := hode_ex
  have hpos_co := pos_of_nonneg_secondOrderODE_Icc ha hu_cont hu'_cont hu_diff hu_nn hu_left
    ⟨B, hB, hode⟩
  have hdu_nonpos : deriv u a ≤ 0 := by
    by_contra hpos; push Not at hpos
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hu'_cont a (right_mem_Icc.mpr (by linarith))).eventually (Ioi_mem_nhds hpos))
    let x₁ : ℝ := max (-a) (a - δ / 2); have hx₁_lt : x₁ < a := max_lt (by linarith) (by linarith)
    have hsub : Icc x₁ a ⊆ Icc (-a) a := Icc_subset_Icc_left (le_max_left _ _)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) hx₁_lt (hu_cont.mono hsub)
      (fun t ht ↦ (hu_diff t ⟨(le_max_left (-a) (a - δ / 2)).trans_lt ht.1, ht.2⟩).1)
    have hduc_pos : 0 < deriv u c := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hc.2.le), neg_sub]
      linarith [le_max_right (-a) (a - δ / 2), hc.1], hsub (Ioo_subset_Icc_self hc)⟩
    have hux₁ : 0 < u x₁ := hpos_co x₁ ⟨le_max_left _ _, hx₁_lt⟩
    linarith [div_neg_of_neg_of_pos (show u a - u x₁ < 0 by linarith) (by linarith : 0 < a - x₁)]
  rcases lt_or_eq_of_le hdu_nonpos with hlt | heq; · exact hlt
  exfalso; linarith [eq_zero_of_secondOrderODE_zero_cauchy (right_mem_Icc.mpr (by linarith)) hB
    hu_cont hu'_cont hu_diff hode hu_right heq (-a) (left_mem_Icc.mpr (by linarith))]

/-- **Whole-line strict positivity** for a nonnegative non-trivial `C²` solution of
`u'' + b u' + d u = 0` on `ℝ`. -/
theorem pos_of_nonneg_secondOrderODE_univ {u b d : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hu_nn : ∀ x, 0 ≤ u x) (hu_ex : ∃ x₀, 0 < u x₀)
    (hode_ex : ∃ B ≥ 0, ∀ x, |b x| ≤ B ∧ |d x| ≤ B ∧
      deriv (deriv u) x + b x * deriv u x + d x * u x = 0) : ∀ x, 0 < u x := by
  obtain ⟨x₀, hx₀⟩ := hu_ex; obtain ⟨B, hB, hode⟩ := hode_ex; intro x
  rcases eq_or_lt_of_le (hu_nn x) with hux0 | hux_pos; swap; · exact hux_pos
  exfalso
  have hmin : IsLocalMin u x := Filter.Eventually.of_forall fun t ↦ hux0.symm ▸ hu_nn t
  let R : ℝ := max |x| |x₀| + 1
  have h1 := abs_le.mp (le_max_left |x| |x₀|); have h2 := abs_le.mp (le_max_right |x| |x₀|)
  linarith [eq_zero_of_secondOrderODE_zero_cauchy (a := -R) (c := R)
    ⟨by dsimp [R]; linarith, by dsimp [R]; linarith⟩ hB
    hu.continuous.continuousOn (contDiff_deriv_one hu).continuous.continuousOn
    (fun t _ ↦ hasDerivAt_pair_of_contDiff hu t) (fun t _ ↦ hode t) hux0.symm
    (hmin.hasDerivAt_eq_zero (hu.differentiable (by decide) x).hasDerivAt) x₀
    ⟨by dsimp [R]; linarith, by dsimp [R]; linarith⟩]

end MaximumPrinciple

/-! ### 3. 1D Linear Second-Order Dirichlet BVP Solver -/

section LinearDirichletBVP

private noncomputable def linearBVPFieldClamped (a : ℝ) (b q f : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) :
    ℝ × ℝ :=
  let s : ℝ := max (-a) (min x a); (p.2, -b s * p.2 + q s * p.1 - f s)

private lemma continuous_linearBVPFieldClamped (a : ℝ) {b q f : ℝ → ℝ}
    (hb : Continuous b) (hq : Continuous q) (hf : Continuous f) :
    Continuous (Function.uncurry (linearBVPFieldClamped a b q f)) := by
  have hcl : Continuous fun p : ℝ × (ℝ × ℝ) ↦ max (-a) (min p.1 a) :=
    continuous_const.max (continuous_fst.min continuous_const)
  have := hb.comp hcl; have := hq.comp hcl; have := hf.comp hcl
  change Continuous fun p : ℝ × (ℝ × ℝ) ↦ (p.2.2,
    -b (max (-a) (min p.1 a)) * p.2.2 + q (max (-a) (min p.1 a)) * p.2.1 -
      f (max (-a) (min p.1 a)))
  fun_prop

private lemma exists_lip_linearBVPFieldClamped {a : ℝ} (ha : 0 < a) {b q f : ℝ → ℝ}
    (hb : Continuous b) (hq : Continuous q) :
    ∃ K : ℝ, ∀ x : ℝ, ∀ p₁ p₂ : ℝ × ℝ,
      ‖linearBVPFieldClamped a b q f x p₁ - linearBVPFieldClamped a b q f x p₂‖ ≤
        K * ‖p₁ - p₂‖ := by
  obtain ⟨Mb, hMb⟩ := (isCompact_Icc.image hb).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨Mq, hMq⟩ := (isCompact_Icc.image hq).isBounded.subset_closedBall (0 : ℝ)
  let K : ℝ := max Mb 0 + max Mq 0 + 1; refine ⟨K, fun x p₁ p₂ ↦ ?_⟩
  let s : ℝ := max (-a) (min x a)
  have hs : s ∈ Icc (-a) a := ⟨le_max_left _ _, max_le (by linarith [ha]) (min_le_right _ _)⟩
  have hbs : |b s| ≤ max Mb 0 := by
    have h := hMb ⟨s, hs, rfl⟩; rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hqs : |q s| ≤ max Mq 0 := by
    have h := hMq ⟨s, hs, rfl⟩; rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hK_ge : 1 ≤ K := by dsimp [K]; linarith [le_max_right Mb 0, le_max_right Mq 0]
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, linearBVPFieldClamped]
  have h1 := le_max_right |p₁.1 - p₂.1| |p₁.2 - p₂.2|
  have h2 := le_max_left |p₁.1 - p₂.1| |p₁.2 - p₂.2|
  have := le_trans (abs_nonneg _) h2; refine max_le (by nlinarith) ?_
  rw [show -b s * p₁.2 + q s * p₁.1 - f s - (-b s * p₂.2 + q s * p₂.1 - f s) =
      -b s * (p₁.2 - p₂.2) + q s * (p₁.1 - p₂.1) by ring]
  have htri : |-b s * (p₁.2 - p₂.2) + q s * (p₁.1 - p₂.1)| ≤
      |b s| * |p₁.2 - p₂.2| + |q s| * |p₁.1 - p₂.1| := by
    simpa [abs_mul, abs_neg] using abs_add_le (-b s * (p₁.2 - p₂.2)) (q s * (p₁.1 - p₂.1))
  have hmul := add_le_add (mul_le_mul hbs h1 (abs_nonneg _) (le_max_right _ _))
    (mul_le_mul hqs h2 (abs_nonneg _) (le_max_right _ _))
  dsimp [K]; nlinarith

private noncomputable def linearIVPSol (a : ℝ) (b q f : ℝ → ℝ) (y₀ z₀ : ℝ) (x : ℝ) : ℝ :=
  (ODE.nonautFlowGlobal (linearBVPFieldClamped a b q f) (-a) (y₀, z₀) x).1

private lemma linearIVPSol_props {a : ℝ} (ha : 0 < a) {b q f : ℝ → ℝ}
    (hb : Continuous b) (hq : Continuous q) (hf : Continuous f) (y₀ z₀ : ℝ) :
    ContDiff ℝ 2 (linearIVPSol a b q f y₀ z₀) ∧
      linearIVPSol a b q f y₀ z₀ (-a) = y₀ ∧ deriv (linearIVPSol a b q f y₀ z₀) (-a) = z₀ ∧
      ∀ x ∈ Icc (-a) a, -(deriv (deriv (linearIVPSol a b q f y₀ z₀)) x) -
        b x * deriv (linearIVPSol a b q f y₀ z₀) x + q x * linearIVPSol a b q f y₀ z₀ x = f x := by
  obtain ⟨K, hK⟩ := exists_lip_linearBVPFieldClamped ha hb hq (f := f)
  have hFc := continuous_linearBVPFieldClamped a hb hq hf
  let γ := ODE.nonautFlowGlobal (linearBVPFieldClamped a b q f) (-a) (y₀, z₀)
  have hγ_d := ODE.hasDerivAt_nonautFlowGlobal hFc hK (-a) (y₀, z₀)
  have hγ_init : γ (-a) = (y₀, z₀) := ODE.nonautFlowGlobal_init _ (-a) (y₀, z₀)
  have hu_d : ∀ x : ℝ, HasDerivAt (linearIVPSol a b q f y₀ z₀) (γ x).2 x := fun x ↦ (hγ_d x).fst
  have hdu_eq : deriv (linearIVPSol a b q f y₀ z₀) = fun x ↦ (γ x).2 :=
    funext fun x ↦ (hu_d x).deriv
  have hdu_d : ∀ x : ℝ,
      HasDerivAt (fun t ↦ (γ t).2) (linearBVPFieldClamped a b q f x (γ x)).2 x :=
    fun x ↦ (hγ_d x).snd
  have hdu_cd1 : ContDiff ℝ 1 (fun t ↦ (γ t).2) := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hdu_d x).differentiableAt, by
      rw [show deriv (fun t ↦ (γ t).2) = fun x ↦ (linearBVPFieldClamped a b q f x (γ x)).2 from
        funext fun x ↦ (hdu_d x).deriv]
      exact continuous_snd.comp (hFc.comp (continuous_id.prodMk
        (continuous_iff_continuousAt.mpr fun x ↦ (hγ_d x).continuousAt)))⟩
  refine ⟨by rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
             exact ⟨fun x ↦ (hu_d x).differentiableAt, by simp, by rwa [hdu_eq]⟩,
    congrArg Prod.fst hγ_init, by rw [hdu_eq]; exact congrArg Prod.snd hγ_init, fun x hx ↦ ?_⟩
  rw [hdu_eq, (hdu_d x).deriv]
  have hcl : max (-a) (min x a) = x := by rw [min_eq_left hx.2, max_eq_right hx.1]
  simp only [linearBVPFieldClamped, hcl, linearIVPSol]; ring

/-- Unified elliptic upper-bound maximum principle for `-w'' - b w' + q w ≤ M` (`q ≥ 1, M ≥ 0`). -/
private lemma linearDirichlet_le_of_ode_le {a M : ℝ} (hM : 0 ≤ M) {w b q : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc (-a) a))
    (hw_diff : ∀ x ∈ Ioo (-a) a,
      HasDerivAt w (deriv w x) x ∧ HasDerivAt (deriv w) (deriv (deriv w) x) x)
    (hq : ∀ x ∈ Ioo (-a) a, 1 ≤ q x) (hL : w (-a) ≤ M) (hR : w a ≤ M)
    (hode : ∀ x ∈ Ioo (-a) a, -(deriv (deriv w) x) - b x * deriv w x + q x * w x ≤ M) :
    ∀ x ∈ Icc (-a) a, w x ≤ M := by
  intro x hx
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hw_cont
  have hle : w x ≤ w x₀ := hmax hx
  rcases eq_or_lt_of_le hx₀.1 with h1 | h1; · linarith [h1 ▸ hL]
  rcases eq_or_lt_of_le hx₀.2 with h2 | h2; · linarith [h2 ▸ hR]
  have hx₀_oo : x₀ ∈ Ioo (-a) a := ⟨h1, h2⟩
  have htest := ODE.deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax
    (hmax.isLocalMax (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2))
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx₀_oo) fun t ht ↦ (hw_diff t ht).1)
    (hw_diff x₀ hx₀_oo).2
  have hq₀ : 1 ≤ q x₀ := hq x₀ hx₀_oo
  have hEq := hode x₀ hx₀_oo; rw [htest.1, mul_zero, sub_zero] at hEq
  have hqw : q x₀ * w x₀ ≤ M := by linarith [htest.2]
  rcases le_or_gt (w x₀) 0 with hwn | hwp <;> nlinarith

/-- **Maximum-principle $L^\infty$ bound for the linear Dirichlet operator** `-h'' - b h' + q h = r`
with `q ≥ 1` on `(-a, a)` and `h (-a) = h a = 0`. -/
theorem linearDirichletBVP_sub_norm_le {a R : ℝ} (hR : 0 ≤ R) {h b q r : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Icc (-a) a))
    (hh_diff : ∀ x ∈ Ioo (-a) a,
      HasDerivAt h (deriv h x) x ∧ HasDerivAt (deriv h) (deriv (deriv h) x) x)
    (hq : ∀ x ∈ Ioo (-a) a, 1 ≤ q x) (hleft : h (-a) = 0) (hright : h a = 0)
    (hode : ∀ x ∈ Ioo (-a) a, -(deriv (deriv h) x) - b x * deriv h x + q x * h x = r x)
    (hr : ∀ x ∈ Ioo (-a) a, |r x| ≤ R) : ∀ x ∈ Icc (-a) a, |h x| ≤ R := by
  intro x hx; rw [abs_le]
  refine ⟨?_, linearDirichlet_le_of_ode_le (b := b) hR hh_cont hh_diff hq
    (by linarith) (by linarith) (fun t ht ↦ by linarith [hode t ht, (abs_le.mp (hr t ht)).2]) x hx⟩
  have hneg := linearDirichlet_le_of_ode_le (w := fun s ↦ -h s) (b := b) hR hh_cont.neg
    (fun t ht ↦ hasDerivAt_pair_neg (hh_diff t ht)) hq (by linarith) (by linarith) (fun t ht ↦ by
      have hd1 : deriv (fun s ↦ -h s) = fun s ↦ -deriv h s := funext fun _ ↦ deriv.neg
      have hd2 : deriv (fun s ↦ -deriv h s) t = -deriv (deriv h) t := deriv.neg
      rw [hd1, hd2]; linarith [hode t ht, (abs_le.mp (hr t ht)).1]) x hx
  linarith

private lemma eq_zero_of_homog_linearDirichlet {a : ℝ} {w b q : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hq : ∀ x ∈ Icc (-a) a, 1 ≤ q x) (hL : w (-a) = 0) (hR : w a = 0)
    (hode : ∀ x ∈ Icc (-a) a, -(deriv (deriv w) x) - b x * deriv w x + q x * w x = 0) :
    ∀ x ∈ Icc (-a) a, w x = 0 := fun x hx ↦ abs_nonpos_iff.mp <|
  linearDirichletBVP_sub_norm_le le_rfl hw.continuous.continuousOn
    (fun t _ ↦ hasDerivAt_pair_of_contDiff hw t) (fun t ht ↦ hq t (Ioo_subset_Icc_self ht))
    hL hR (fun t ht ↦ hode t (Ioo_subset_Icc_self ht)) (fun _ _ ↦ by simp) x hx

/-- **Existence and uniqueness for the 1D linear second-order Dirichlet BVP**
`-u'' - b u' + q u = f` on `[-a, a]` with `q ≥ 1` and boundary data `u (-a) = α`, `u a = β`. -/
theorem exists_unique_linearDirichletBVP {a : ℝ} (ha : 0 < a) {b q f : ℝ → ℝ}
    (hb : Continuous b) (hq : Continuous q) (hf : Continuous f)
    (hq_ge : ∀ x ∈ Icc (-a) a, 1 ≤ q x) (α β : ℝ) :
    (∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧
      (∀ x ∈ Icc (-a) a, -(deriv (deriv u) x) - b x * deriv u x + q x * u x = f x) ∧
      u (-a) = α ∧ u a = β) ∧
    (∀ u₁ u₂ : ℝ → ℝ, ContDiff ℝ 2 u₁ → ContDiff ℝ 2 u₂ →
      (∀ x ∈ Icc (-a) a, -(deriv (deriv u₁) x) - b x * deriv u₁ x + q x * u₁ x = f x) →
      (∀ x ∈ Icc (-a) a, -(deriv (deriv u₂) x) - b x * deriv u₂ x + q x * u₂ x = f x) →
      u₁ (-a) = α → u₁ a = β → u₂ (-a) = α → u₂ a = β →
      ∀ x ∈ Icc (-a) a, u₁ x = u₂ x) := by
  refine ⟨?_, fun u₁ u₂ hu₁ hu₂ hode₁ hode₂ hL₁ hR₁ hL₂ hR₂ x hx ↦ ?_⟩
  · let up := linearIVPSol a b q f α 0; let uh := linearIVPSol a b q (fun _ ↦ 0) 0 1
    obtain ⟨hup_cd, hup_L, _, hup_ode⟩ := linearIVPSol_props ha hb hq hf α 0
    obtain ⟨huh_cd, huh_L, huh_dL, huh_ode⟩ := linearIVPSol_props ha hb hq continuous_const 0 1
    have huh_ne : uh a ≠ 0 := by
      intro hzero
      have huh_zero := eq_zero_of_homog_linearDirichlet huh_cd hq_ge huh_L hzero huh_ode
      have huda := uniqueDiffOn_Icc (by linarith : -a < a) (-a) (left_mem_Icc.mpr (by linarith))
      have hdw := ((hasDerivWithinAt_const (-a) (Icc (-a) a) (0 : ℝ)).congr huh_zero
        (huh_zero (-a) (left_mem_Icc.mpr (by linarith)))).derivWithin huda
      have hdw2 := (huh_cd.differentiable (by decide) (-a)).hasDerivAt.hasDerivWithinAt.derivWithin
        huda
      linarith
    let c : ℝ := (β - up a) / uh a; let u : ℝ → ℝ := fun x ↦ up x + c * uh x
    have hdu : deriv u = fun x ↦ deriv up x + c * deriv uh x := funext fun x ↦
      ((hasDerivAt_pair_of_contDiff hup_cd x).1.add
        ((hasDerivAt_pair_of_contDiff huh_cd x).1.const_mul c)).deriv
    have hd2u : ∀ x, deriv (deriv u) x = deriv (deriv up) x + c * deriv (deriv uh) x := fun x ↦ by
      rw [hdu]; exact ((hasDerivAt_pair_of_contDiff hup_cd x).2.add
        ((hasDerivAt_pair_of_contDiff huh_cd x).2.const_mul c)).deriv
    refine ⟨u, hup_cd.add (contDiff_const.mul huh_cd), fun x hx ↦ ?_, ?_, ?_⟩
    · rw [hd2u x, hdu]; dsimp [u]; linear_combination hup_ode x hx + c * huh_ode x hx
    · change linearIVPSol a b q f α 0 (-a) + c * linearIVPSol a b q (fun _ ↦ 0) 0 1 (-a) = α
      rw [hup_L, huh_L]; ring
    · simp only [u, c]; rw [div_mul_cancel₀ _ huh_ne]; ring
  · refine sub_eq_zero.mp <| eq_zero_of_homog_linearDirichlet (b := b) (hu₁.sub hu₂) hq_ge
      (by simp [hL₁, hL₂]) (by simp [hR₁, hR₂]) (fun t ht ↦ ?_) x hx
    have hd1 : deriv (fun s ↦ u₁ s - u₂ s) = fun s ↦ deriv u₁ s - deriv u₂ s := funext fun s ↦
      ((hasDerivAt_pair_of_contDiff hu₁ s).1.sub (hasDerivAt_pair_of_contDiff hu₂ s).1).deriv
    have hd2 : deriv (deriv fun s ↦ u₁ s - u₂ s) t = deriv (deriv u₁) t - deriv (deriv u₂) t := by
      rw [hd1]
      exact ((hasDerivAt_pair_of_contDiff hu₁ t).2.sub (hasDerivAt_pair_of_contDiff hu₂ t).2).deriv
    rw [hd2, hd1]; linarith [hode₁ t ht, hode₂ t ht]

/-- **Canonical solution of the 1D linear Dirichlet BVP** `-u'' - b u' + q u = f` on `[-a, a]`
with `u (-a) = α`, `u a = β` (defaulting to `0` if the hypotheses fail). -/
noncomputable def linearDirichletBVP (a : ℝ) (b q f : ℝ → ℝ) (α β : ℝ) : ℝ → ℝ :=
  @dite _ (0 < a ∧ Continuous b ∧ Continuous q ∧ Continuous f ∧ ∀ x ∈ Icc (-a) a, 1 ≤ q x)
    (Classical.propDecidable _) (fun h ↦ Classical.choose
      (exists_unique_linearDirichletBVP h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 α β).1) fun _ _ ↦ 0

/-- Defining equality for `linearDirichletBVP`. -/
theorem linearDirichletBVP_def (a : ℝ) (b q f : ℝ → ℝ) (α β : ℝ) :
    linearDirichletBVP a b q f α β =
      @dite _ (0 < a ∧ Continuous b ∧ Continuous q ∧ Continuous f ∧ ∀ x ∈ Icc (-a) a, 1 ≤ q x)
        (Classical.propDecidable _) (fun h ↦ Classical.choose
          (exists_unique_linearDirichletBVP h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 α β).1)
        fun _ _ ↦ 0 := rfl

section BVPAPI

variable {a : ℝ} (ha : 0 < a) {b q f : ℝ → ℝ} (hb : Continuous b) (hq : Continuous q)
  (hf : Continuous f) (hq_ge : ∀ x ∈ Icc (-a) a, 1 ≤ q x)

include ha hb hq hf hq_ge in
private lemma linearDirichletBVP_spec (α β : ℝ) :
    ContDiff ℝ 2 (linearDirichletBVP a b q f α β) ∧
      (∀ x ∈ Icc (-a) a, -(deriv (deriv (linearDirichletBVP a b q f α β)) x) -
        b x * deriv (linearDirichletBVP a b q f α β) x +
        q x * linearDirichletBVP a b q f α β x = f x) ∧
      linearDirichletBVP a b q f α β (-a) = α ∧ linearDirichletBVP a b q f α β a = β := by
  have h : 0 < a ∧ Continuous b ∧ Continuous q ∧ Continuous f ∧ ∀ x ∈ Icc (-a) a, 1 ≤ q x :=
    ⟨ha, hb, hq, hf, hq_ge⟩
  rw [linearDirichletBVP_def, dite_eq_left h]
  exact Classical.choose_spec
    (exists_unique_linearDirichletBVP h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 α β).1

include ha hb hq hf hq_ge in
/-- Global `C²` regularity of `linearDirichletBVP`. -/
theorem linearDirichletBVP_contDiff (α β : ℝ) : ContDiff ℝ 2 (linearDirichletBVP a b q f α β) :=
  (linearDirichletBVP_spec ha hb hq hf hq_ge α β).1

include ha hb hq hf hq_ge in
/-- Differential equation satisfied by `linearDirichletBVP` on `[-a, a]`. -/
theorem linearDirichletBVP_ode (α β : ℝ) {x : ℝ} (hx : x ∈ Icc (-a) a) :
    -(deriv (deriv (linearDirichletBVP a b q f α β)) x) -
      b x * deriv (linearDirichletBVP a b q f α β) x +
      q x * linearDirichletBVP a b q f α β x = f x :=
  (linearDirichletBVP_spec ha hb hq hf hq_ge α β).2.1 x hx

include ha hb hq hf hq_ge in
/-- Left Dirichlet boundary value of `linearDirichletBVP`. -/
@[simp] theorem linearDirichletBVP_left (α β : ℝ) : linearDirichletBVP a b q f α β (-a) = α :=
  (linearDirichletBVP_spec ha hb hq hf hq_ge α β).2.2.1

include ha hb hq hf hq_ge in
/-- Right Dirichlet boundary value of `linearDirichletBVP`. -/
@[simp] theorem linearDirichletBVP_right (α β : ℝ) : linearDirichletBVP a b q f α β a = β :=
  (linearDirichletBVP_spec ha hb hq hf hq_ge α β).2.2.2

include ha hb hq hf hq_ge in
/-- Uniqueness on `[-a, a]` of `linearDirichletBVP`. -/
theorem linearDirichletBVP_unique_on {α β : ℝ} {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hode : ∀ x ∈ Icc (-a) a, -(deriv (deriv u) x) - b x * deriv u x + q x * u x = f x)
    (hL : u (-a) = α) (hR : u a = β) : ∀ x ∈ Icc (-a) a, u x = linearDirichletBVP a b q f α β x :=
  (exists_unique_linearDirichletBVP ha hb hq hf hq_ge α β).2 u (linearDirichletBVP a b q f α β)
    hu (linearDirichletBVP_contDiff ha hb hq hf hq_ge α β) hode
    (fun _ hx ↦ linearDirichletBVP_ode ha hb hq hf hq_ge α β hx) hL hR
    (linearDirichletBVP_left ha hb hq hf hq_ge α β)
    (linearDirichletBVP_right ha hb hq hf hq_ge α β)

include ha hb hq hf hq_ge in
/-- Nonnegativity of `linearDirichletBVP` when boundary data and forcing are nonnegative. -/
theorem linearDirichletBVP_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hf_nn : ∀ x ∈ Icc (-a) a, 0 ≤ f x) :
    ∀ x ∈ Icc (-a) a, 0 ≤ linearDirichletBVP a b q f α β x := by
  let u := linearDirichletBVP a b q f α β
  have hu : ContDiff ℝ 2 u := linearDirichletBVP_contDiff ha hb hq hf hq_ge α β
  intro x hx
  have hneg := linearDirichlet_le_of_ode_le (w := fun s ↦ -u s) (b := b) le_rfl
    hu.continuous.continuousOn.neg (fun t _ ↦ hasDerivAt_pair_neg_of_contDiff hu t)
    (fun t ht ↦ hq_ge t (Ioo_subset_Icc_self ht))
    (by simp [u, linearDirichletBVP_left ha hb hq hf hq_ge α β, hα])
    (by simp [u, linearDirichletBVP_right ha hb hq hf hq_ge α β, hβ])
    (fun t ht ↦ by
      have hd1 : deriv (fun s ↦ -u s) = fun s ↦ -deriv u s := funext fun _ ↦ deriv.neg
      have hd2 : deriv (fun s ↦ -deriv u s) t = -deriv (deriv u) t := deriv.neg
      rw [hd1, hd2]
      linarith [linearDirichletBVP_ode ha hb hq hf hq_ge α β (Ioo_subset_Icc_self ht),
        hf_nn t (Ioo_subset_Icc_self ht)]) x hx
  linarith

end BVPAPI

/-- Uniform `C¹` bound on `[-a, a]` via MVT and Grönwall: if `|u| ≤ M₀` on `[-a, a]` and
`|u''| ≤ B₁ |u'| + B₂` on `(-a, a)`, then `|u' x| ≤ (M₀ / a + 2 * a * B₂) * exp (2 * a * B₁)`
on `[-a, a]`. -/
theorem linearDirichletBVP_deriv_bound {a M₀ B₁ B₂ : ℝ} (ha : 0 < a)
    (hM₀ : 0 ≤ M₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc (-a) a)) (hu'_cont : ContinuousOn (deriv u) (Icc (-a) a))
    (hu_diff : ∀ x ∈ Ioo (-a) a,
      HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hu_bound : ∀ x ∈ Icc (-a) a, |u x| ≤ M₀)
    (hu''_bound : ∀ x ∈ Ioo (-a) a, |deriv (deriv u) x| ≤ B₁ * |deriv u x| + B₂) :
    ∀ x ∈ Icc (-a) a, |deriv u x| ≤ (M₀ / a + 2 * a * B₂) * Real.exp (2 * a * B₁) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) (by linarith : -a < a)
    hu_cont (fun t ht ↦ (hu_diff t ht).1)
  have hc_bound : |deriv u c| ≤ M₀ / a := by
    rw [hslope, show a - -a = 2 * a by ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * a)]
    have hnum : |u a - u (-a)| ≤ 2 * M₀ := (abs_sub _ _).trans <| by
      linarith [hu_bound a (right_mem_Icc.mpr (by linarith)),
        hu_bound (-a) (left_mem_Icc.mpr (by linarith))]
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [ha.ne'])
  intro x hx
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := deriv u) (f' := deriv (deriv u))
    (δ := M₀ / a) (K := B₁) (ε := B₂) (Ioo_subset_Icc_self hc) hu'_cont
    (fun t ht ↦ (hu_diff t ht).2) (by simpa [Real.norm_eq_abs] using hc_bound)
    (fun t ht ↦ by simpa [Real.norm_eq_abs] using hu''_bound t ht) x hx
  rw [Real.norm_eq_abs] at hgr
  have hxc : |x - c| ≤ 2 * a := abs_le.mpr ⟨by linarith [hx.1, hc.2], by linarith [hx.2, hc.1]⟩
  refine hgr.trans ?_; unfold gronwallBound; split_ifs with hK0
  · rw [hK0, mul_zero, Real.exp_zero, mul_one]; nlinarith
  · have hB₁_pos : 0 < B₁ := lt_of_le_of_ne hB₁ (Ne.symm hK0)
    have hexp_le : Real.exp (B₁ * |x - c|) - 1 ≤ B₁ * |x - c| * Real.exp (B₁ * |x - c|) := by
      have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(B₁ * |x - c|)))
        (Real.exp_pos (B₁ * |x - c|)).le
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith
    have hterm := (mul_le_mul_of_nonneg_left hexp_le (div_nonneg hB₂ hB₁)).trans_eq
      (show B₂ / B₁ * (B₁ * |x - c| * Real.exp (B₁ * |x - c|)) =
        B₂ * |x - c| * Real.exp (B₁ * |x - c|) by field_simp [hB₁_pos.ne'])
    exact (show _ ≤ (M₀ / a + B₂ * |x - c|) * Real.exp (B₁ * |x - c|) by linarith).trans
      (mul_le_mul (by nlinarith)
        (Real.exp_le_exp.mpr (show B₁ * |x - c| ≤ 2 * a * B₁ by nlinarith))
        (Real.exp_pos _).le (by positivity))

private lemma linearDirichlet_le_of_ode_le_nonneg_q {a B R : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hR : 0 ≤ R) {w b q : ℝ → ℝ} (hw_cont : ContinuousOn w (Icc (-a) a))
    (hw_diff : ∀ x ∈ Ioo (-a) a,
      HasDerivAt w (deriv w x) x ∧ HasDerivAt (deriv w) (deriv (deriv w) x) x)
    (hb : ∀ x ∈ Ioo (-a) a, |b x| ≤ B) (hq : ∀ x ∈ Ioo (-a) a, 0 ≤ q x)
    (hL : w (-a) ≤ 0) (hR_bd : w a ≤ 0)
    (hode : ∀ x ∈ Ioo (-a) a, -(deriv (deriv w) x) - b x * deriv w x + q x * w x ≤ R) :
    ∀ x ∈ Icc (-a) a, w x ≤ R * Real.exp ((B + 1) * (2 * a + 1)) := by
  let β : ℝ := B + 1
  have hβ_ge : 1 ≤ β := by dsimp [β]; linarith
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (β * (a + 1)) - Real.exp (β * x)
  have hψ_ge1 : ∀ x ∈ Icc (-a) a, 1 ≤ ψ x := fun x hx ↦ by
    have h1 : Real.exp (β * x) ≤ Real.exp (β * a) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 (by linarith))
    have h2 : Real.exp β ≥ 2 := by linarith [Real.add_one_le_exp β]
    have h3 : 1 ≤ Real.exp (β * a) := Real.one_le_exp (mul_nonneg (by linarith) ha.le)
    have h4 : Real.exp (β * (a + 1)) = Real.exp (β * a) * Real.exp β := by
      rw [mul_add, mul_one, Real.exp_add]
    dsimp [ψ]; nlinarith
  have hψ_le : ∀ x ∈ Icc (-a) a, ψ x ≤ Real.exp (β * (a + 1)) := fun x _ ↦ by
    dsimp [ψ]; linarith [Real.exp_pos (β * x)]
  have hψ_pos : ∀ x ∈ Icc (-a) a, 0 < ψ x := fun x hx ↦ by linarith [hψ_ge1 x hx]
  have hψ_cont : Continuous ψ := by dsimp [ψ]; fun_prop
  have hψ_d1 : ∀ x, HasDerivAt ψ (-β * Real.exp (β * x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ β * t) β x := by simpa using (hasDerivAt_id x).const_mul β
    convert (hasDerivAt_const x (Real.exp (β * (a + 1)))).sub h1.exp using 1; ring
  have hψ_d2 : ∀ x, HasDerivAt (fun t ↦ -β * Real.exp (β * t)) (-(β ^ 2 * Real.exp (β * x))) x :=
    fun x ↦ by
      have h1 : HasDerivAt (fun t ↦ β * t) β x := by simpa using (hasDerivAt_id x).const_mul β
      convert h1.exp.const_mul (-β) using 1; ring
  let z : ℝ → ℝ := fun x ↦ w x / ψ x
  have hz_cont : ContinuousOn z (Icc (-a) a) :=
    hw_cont.div hψ_cont.continuousOn fun x hx ↦ (hψ_pos x hx).ne'
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, ha.le⟩ hz_cont
  let M₀ : ℝ := z x₀
  have hM₀_le : M₀ ≤ R * Real.exp (β * a) := by
    by_cases hz0 : M₀ ≤ 0
    · exact hz0.trans (mul_nonneg hR (Real.exp_pos _).le)
    push Not at hz0
    have hx₀_oo : x₀ ∈ Ioo (-a) a :=
      ⟨lt_of_le_of_ne hx₀.1 fun h ↦ by
        have hle : M₀ ≤ 0 := by
          dsimp [M₀, z]; rw [← h]
          exact div_nonpos_of_nonpos_of_nonneg hL (hψ_pos (-a) ⟨le_rfl, by linarith⟩).le
        linarith,
       lt_of_le_of_ne hx₀.2 fun h ↦ by
        have hle : M₀ ≤ 0 := by
          dsimp [M₀, z]; rw [h]
          exact div_nonpos_of_nonpos_of_nonneg hR_bd (hψ_pos a ⟨by linarith, le_rfl⟩).le
        linarith⟩
    have hdiff_nn : ∀ t ∈ Icc (-a) a, 0 ≤ M₀ * ψ t - w t := fun t ht ↦ by
      have h1 := (div_le_iff₀ (hψ_pos t ht)).mp (hmax ht)
      change w t ≤ M₀ * ψ t at h1; linarith
    have htouch : M₀ * ψ x₀ - w x₀ = 0 := by
      have hne := (hψ_pos x₀ (Ioo_subset_Icc_self hx₀_oo)).ne'
      dsimp [M₀, z]; field_simp [hne]; ring
    have hloc := ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin
      (eventually_of_mem (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2) fun t ht ↦ by
        rw [htouch]; exact hdiff_nn t ht)
      (eventually_of_mem (isOpen_Ioo.mem_nhds hx₀_oo) fun t ht ↦
        ((hψ_d1 t).const_mul M₀).fun_sub (hw_diff t ht).1)
      (((hψ_d2 x₀).const_mul M₀).fun_sub (hw_diff x₀ hx₀_oo).2)
    have hw_eq : w x₀ = M₀ * ψ x₀ := by linarith [htouch]
    have hw'_eq : deriv w x₀ = M₀ * (-β * Real.exp (β * x₀)) := by linarith [hloc.1]
    have hw''_le : deriv (deriv w) x₀ ≤ M₀ * (-(β ^ 2 * Real.exp (β * x₀))) := by linarith [hloc.2]
    have hode0 := hode x₀ hx₀_oo
    rw [hw_eq, hw'_eq] at hode0
    have hmul : M₀ * (β * (β + b x₀) * Real.exp (β * x₀) + q x₀ * ψ x₀) ≤ R := by
      have hring : M₀ * (β * (β + b x₀) * Real.exp (β * x₀) + q x₀ * ψ x₀) =
          -(M₀ * -(β ^ 2 * Real.exp (β * x₀))) -
            b x₀ * (M₀ * (-β * Real.exp (β * x₀))) + q x₀ * (M₀ * ψ x₀) := by ring
      linarith
    have hcoef_lo : Real.exp (-β * a) ≤ β * (β + b x₀) * Real.exp (β * x₀) + q x₀ * ψ x₀ := by
      have hb1 : 1 ≤ β + b x₀ := by have := (abs_le.mp (hb x₀ hx₀_oo)).1; dsimp [β]; linarith
      have hexp_ge : Real.exp (-β * a) ≤ Real.exp (β * x₀) :=
        Real.exp_le_exp.mpr (by nlinarith [hx₀_oo.1])
      have hq_nn : 0 ≤ q x₀ * ψ x₀ :=
        mul_nonneg (hq x₀ hx₀_oo) (hψ_pos x₀ (Ioo_subset_Icc_self hx₀_oo)).le
      have hbb : 1 ≤ β * (β + b x₀) := by nlinarith
      have h1 : Real.exp (-β * a) ≤ β * (β + b x₀) * Real.exp (β * x₀) :=
        hexp_ge.trans (le_mul_of_one_le_left (Real.exp_pos _).le hbb)
      linarith
    have hprod : M₀ * Real.exp (-β * a) ≤ R := by nlinarith [hz0.le]
    calc M₀ = M₀ * Real.exp (-β * a) * Real.exp (β * a) := by
          rw [mul_assoc, ← Real.exp_add, show -β * a + β * a = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ R * Real.exp (β * a) := mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
  intro x hx
  have hwx : w x = ψ x * z x := by
    have hne := (hψ_pos x hx).ne'
    dsimp [z]; field_simp [hne]
  have hzx : z x ≤ M₀ := hmax hx
  have h1 : w x ≤ ψ x * (R * Real.exp (β * a)) := by
    rw [hwx]; exact mul_le_mul_of_nonneg_left (hzx.trans hM₀_le) (hψ_pos x hx).le
  have h2 : ψ x * (R * Real.exp (β * a)) ≤ Real.exp (β * (a + 1)) * (R * Real.exp (β * a)) :=
    mul_le_mul_of_nonneg_right (hψ_le x hx) (mul_nonneg hR (Real.exp_pos _).le)
  have h3 : Real.exp (β * (a + 1)) * (R * Real.exp (β * a)) =
      R * Real.exp ((B + 1) * (2 * a + 1)) := by
    rw [show Real.exp (β * (a + 1)) * (R * Real.exp (β * a)) =
        R * (Real.exp (β * (a + 1)) * Real.exp (β * a)) by ring, ← Real.exp_add]
    congr 2; dsimp [β]; ring
  linarith

/-- **Maximum-principle $L^\infty$ bound for the linear Dirichlet operator** `-h'' - b h' + q h = r`
with `q ≥ 0` on `(-a, a)`, bounded `|b| ≤ B`, and `h (-a) = h a = 0`. -/
theorem linearDirichletBVP₀_sub_norm_le {a B R : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hR : 0 ≤ R)
    {h b q r : ℝ → ℝ} (hh_cont : ContinuousOn h (Icc (-a) a))
    (hh_diff : ∀ x ∈ Ioo (-a) a,
      HasDerivAt h (deriv h x) x ∧ HasDerivAt (deriv h) (deriv (deriv h) x) x)
    (hb : ∀ x ∈ Ioo (-a) a, |b x| ≤ B) (hq : ∀ x ∈ Ioo (-a) a, 0 ≤ q x)
    (hleft : h (-a) = 0) (hright : h a = 0)
    (hode : ∀ x ∈ Ioo (-a) a, -(deriv (deriv h) x) - b x * deriv h x + q x * h x = r x)
    (hr : ∀ x ∈ Ioo (-a) a, |r x| ≤ R) :
    ∀ x ∈ Icc (-a) a, |h x| ≤ R * Real.exp ((B + 1) * (2 * a + 1)) := by
  intro x hx; rw [abs_le]; refine ⟨?_, ?_⟩
  · have hneg := linearDirichlet_le_of_ode_le_nonneg_q (w := fun s ↦ -h s) (b := b) (q := q)
      ha hB hR hh_cont.neg (fun t ht ↦ hasDerivAt_pair_neg (hh_diff t ht)) hb hq
      (by simp [hleft]) (by simp [hright]) (fun t ht ↦ by
        have hd1 : deriv (fun s ↦ -h s) = fun s ↦ -deriv h s := funext fun _ ↦ deriv.neg
        have hd2 : deriv (fun s ↦ -deriv h s) t = -deriv (deriv h) t := deriv.neg
        rw [hd1, hd2]; linarith [hode t ht, (abs_le.mp (hr t ht)).1]) x hx
    linarith
  · exact linearDirichlet_le_of_ode_le_nonneg_q ha hB hR hh_cont hh_diff hb hq
      (by linarith) (by linarith) (fun t ht ↦ by linarith [hode t ht, (abs_le.mp (hr t ht)).2])
      x hx

private lemma eq_zero_of_homog_linearDirichlet₀ {a : ℝ} (ha : 0 < a) {w b q : ℝ → ℝ}
    (hb : Continuous b) (hw : ContDiff ℝ 2 w) (hq : ∀ x ∈ Icc (-a) a, 0 ≤ q x)
    (hL : w (-a) = 0) (hR : w a = 0)
    (hode : ∀ x ∈ Icc (-a) a, -(deriv (deriv w) x) - b x * deriv w x + q x * w x = 0) :
    ∀ x ∈ Icc (-a) a, w x = 0 := by
  obtain ⟨Mb, hMb⟩ :=
    (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hb.continuousOn
  have hB_nn : 0 ≤ max Mb 0 := le_max_right _ _
  intro x hx; refine abs_nonpos_iff.mp ?_
  have h1 := linearDirichletBVP₀_sub_norm_le ha hB_nn le_rfl hw.continuous.continuousOn
    (fun t _ ↦ hasDerivAt_pair_of_contDiff hw t)
    (fun t ht ↦ by
      have h := hMb t (Ioo_subset_Icc_self ht); rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _))
    (fun t ht ↦ hq t (Ioo_subset_Icc_self ht)) hL hR
    (fun t ht ↦ hode t (Ioo_subset_Icc_self ht)) (fun _ _ ↦ by simp) x hx
  rwa [zero_mul] at h1

/-- **Existence and uniqueness for the 1D linear second-order Dirichlet BVP with `q ≥ 0`**:
`-u'' - b u' + q u = f` on `[-a, a]` with `0 ≤ q` and boundary data `u (-a) = α`, `u a = β`. -/
theorem exists_unique_linearDirichletBVP₀ {a : ℝ} (ha : 0 < a) {b q f : ℝ → ℝ}
    (hb : Continuous b) (hq : Continuous q) (hf : Continuous f)
    (hq_nn : ∀ x ∈ Icc (-a) a, 0 ≤ q x) (α β : ℝ) :
    (∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧
      (∀ x ∈ Icc (-a) a, -(deriv (deriv u) x) - b x * deriv u x + q x * u x = f x) ∧
      u (-a) = α ∧ u a = β) ∧
    (∀ u₁ u₂ : ℝ → ℝ, ContDiff ℝ 2 u₁ → ContDiff ℝ 2 u₂ →
      (∀ x ∈ Icc (-a) a, -(deriv (deriv u₁) x) - b x * deriv u₁ x + q x * u₁ x = f x) →
      (∀ x ∈ Icc (-a) a, -(deriv (deriv u₂) x) - b x * deriv u₂ x + q x * u₂ x = f x) →
      u₁ (-a) = α → u₁ a = β → u₂ (-a) = α → u₂ a = β →
      ∀ x ∈ Icc (-a) a, u₁ x = u₂ x) := by
  refine ⟨?_, fun u₁ u₂ hu₁ hu₂ hode₁ hode₂ hL₁ hR₁ hL₂ hR₂ x hx ↦ ?_⟩
  · let up := linearIVPSol a b q f α 0; let uh := linearIVPSol a b q (fun _ ↦ 0) 0 1
    obtain ⟨hup_cd, hup_L, _, hup_ode⟩ := linearIVPSol_props ha hb hq hf α 0
    obtain ⟨huh_cd, huh_L, huh_dL, huh_ode⟩ := linearIVPSol_props ha hb hq continuous_const 0 1
    have huh_ne : uh a ≠ 0 := by
      intro hzero
      have huh_zero := eq_zero_of_homog_linearDirichlet₀ ha hb huh_cd hq_nn huh_L hzero huh_ode
      have huda := uniqueDiffOn_Icc (by linarith : -a < a) (-a) (left_mem_Icc.mpr (by linarith))
      have hdw := ((hasDerivWithinAt_const (-a) (Icc (-a) a) (0 : ℝ)).congr huh_zero
        (huh_zero (-a) (left_mem_Icc.mpr (by linarith)))).derivWithin huda
      have hdw2 := (huh_cd.differentiable (by decide) (-a)).hasDerivAt.hasDerivWithinAt.derivWithin
        huda
      linarith
    let c : ℝ := (β - up a) / uh a; let u : ℝ → ℝ := fun x ↦ up x + c * uh x
    have hdu : deriv u = fun x ↦ deriv up x + c * deriv uh x := funext fun x ↦
      ((hasDerivAt_pair_of_contDiff hup_cd x).1.add
        ((hasDerivAt_pair_of_contDiff huh_cd x).1.const_mul c)).deriv
    have hd2u : ∀ x, deriv (deriv u) x = deriv (deriv up) x + c * deriv (deriv uh) x := fun x ↦ by
      rw [hdu]; exact ((hasDerivAt_pair_of_contDiff hup_cd x).2.add
        ((hasDerivAt_pair_of_contDiff huh_cd x).2.const_mul c)).deriv
    refine ⟨u, hup_cd.add (contDiff_const.mul huh_cd), fun x hx ↦ ?_, ?_, ?_⟩
    · rw [hd2u x, hdu]; dsimp [u]; linear_combination hup_ode x hx + c * huh_ode x hx
    · change linearIVPSol a b q f α 0 (-a) + c * linearIVPSol a b q (fun _ ↦ 0) 0 1 (-a) = α
      rw [hup_L, huh_L]; ring
    · simp only [u, c]; rw [div_mul_cancel₀ _ huh_ne]; ring
  · refine sub_eq_zero.mp <| eq_zero_of_homog_linearDirichlet₀ ha hb (hu₁.sub hu₂) hq_nn
      (by simp [hL₁, hL₂]) (by simp [hR₁, hR₂]) (fun t ht ↦ ?_) x hx
    have hd1 : deriv (fun s ↦ u₁ s - u₂ s) = fun s ↦ deriv u₁ s - deriv u₂ s := funext fun s ↦
      ((hasDerivAt_pair_of_contDiff hu₁ s).1.sub (hasDerivAt_pair_of_contDiff hu₂ s).1).deriv
    have hd2 : deriv (deriv fun s ↦ u₁ s - u₂ s) t = deriv (deriv u₁) t - deriv (deriv u₂) t := by
      rw [hd1]
      exact ((hasDerivAt_pair_of_contDiff hu₁ t).2.sub (hasDerivAt_pair_of_contDiff hu₂ t).2).deriv
    rw [hd2, hd1]; linarith [hode₁ t ht, hode₂ t ht]

/-- **Canonical solution of the 1D linear Dirichlet BVP** `-u'' - b u' + q u = f` on `[-a, a]`
with `0 ≤ q` and `u (-a) = α`, `u a = β` (defaulting to `0` if hypotheses fail). -/
noncomputable def linearDirichletBVP₀ (a : ℝ) (b q f : ℝ → ℝ) (α β : ℝ) : ℝ → ℝ :=
  @dite _ (0 < a ∧ Continuous b ∧ Continuous q ∧ Continuous f ∧ ∀ x ∈ Icc (-a) a, 0 ≤ q x)
    (Classical.propDecidable _) (fun h ↦ Classical.choose
      (exists_unique_linearDirichletBVP₀ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 α β).1) fun _ _ ↦ 0

/-- Defining equality for `linearDirichletBVP₀`. -/
theorem linearDirichletBVP₀_def (a : ℝ) (b q f : ℝ → ℝ) (α β : ℝ) :
    linearDirichletBVP₀ a b q f α β =
      @dite _ (0 < a ∧ Continuous b ∧ Continuous q ∧ Continuous f ∧ ∀ x ∈ Icc (-a) a, 0 ≤ q x)
        (Classical.propDecidable _) (fun h ↦ Classical.choose
          (exists_unique_linearDirichletBVP₀ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 α β).1)
        fun _ _ ↦ 0 := rfl

section BVPNonnegAPI

variable {a : ℝ} (ha : 0 < a) {b q f : ℝ → ℝ} (hb : Continuous b) (hq : Continuous q)
  (hf : Continuous f) (hq_nn : ∀ x ∈ Icc (-a) a, 0 ≤ q x)

include ha hb hq hf hq_nn in
private lemma linearDirichletBVP₀_spec (α β : ℝ) :
    ContDiff ℝ 2 (linearDirichletBVP₀ a b q f α β) ∧
      (∀ x ∈ Icc (-a) a, -(deriv (deriv (linearDirichletBVP₀ a b q f α β)) x) -
        b x * deriv (linearDirichletBVP₀ a b q f α β) x +
        q x * linearDirichletBVP₀ a b q f α β x = f x) ∧
      linearDirichletBVP₀ a b q f α β (-a) = α ∧ linearDirichletBVP₀ a b q f α β a = β := by
  have h : 0 < a ∧ Continuous b ∧ Continuous q ∧ Continuous f ∧ ∀ x ∈ Icc (-a) a, 0 ≤ q x :=
    ⟨ha, hb, hq, hf, hq_nn⟩
  rw [linearDirichletBVP₀_def, dite_eq_left h]
  exact Classical.choose_spec
    (exists_unique_linearDirichletBVP₀ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 α β).1

include ha hb hq hf hq_nn in
/-- Global `C²` regularity of `linearDirichletBVP₀`. -/
theorem linearDirichletBVP₀_contDiff (α β : ℝ) : ContDiff ℝ 2 (linearDirichletBVP₀ a b q f α β) :=
  (linearDirichletBVP₀_spec ha hb hq hf hq_nn α β).1

include ha hb hq hf hq_nn in
/-- Differential equation satisfied by `linearDirichletBVP₀` on `[-a, a]`. -/
theorem linearDirichletBVP₀_ode (α β : ℝ) {x : ℝ} (hx : x ∈ Icc (-a) a) :
    -(deriv (deriv (linearDirichletBVP₀ a b q f α β)) x) -
      b x * deriv (linearDirichletBVP₀ a b q f α β) x +
      q x * linearDirichletBVP₀ a b q f α β x = f x :=
  (linearDirichletBVP₀_spec ha hb hq hf hq_nn α β).2.1 x hx

include ha hb hq hf hq_nn in
/-- Left Dirichlet boundary value of `linearDirichletBVP₀`. -/
@[simp] theorem linearDirichletBVP₀_left (α β : ℝ) :
    linearDirichletBVP₀ a b q f α β (-a) = α :=
  (linearDirichletBVP₀_spec ha hb hq hf hq_nn α β).2.2.1

include ha hb hq hf hq_nn in
/-- Right Dirichlet boundary value of `linearDirichletBVP₀`. -/
@[simp] theorem linearDirichletBVP₀_right (α β : ℝ) :
    linearDirichletBVP₀ a b q f α β a = β :=
  (linearDirichletBVP₀_spec ha hb hq hf hq_nn α β).2.2.2

include ha hb hq hf hq_nn in
/-- Uniqueness on `[-a, a]` of `linearDirichletBVP₀`. -/
theorem linearDirichletBVP₀_unique_on {α β : ℝ} {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hode : ∀ x ∈ Icc (-a) a, -(deriv (deriv u) x) - b x * deriv u x + q x * u x = f x)
    (hL : u (-a) = α) (hR : u a = β) :
    ∀ x ∈ Icc (-a) a, u x = linearDirichletBVP₀ a b q f α β x :=
  (exists_unique_linearDirichletBVP₀ ha hb hq hf hq_nn α β).2 u (linearDirichletBVP₀ a b q f α β)
    hu (linearDirichletBVP₀_contDiff ha hb hq hf hq_nn α β) hode
    (fun _ hx ↦ linearDirichletBVP₀_ode ha hb hq hf hq_nn α β hx) hL hR
    (linearDirichletBVP₀_left ha hb hq hf hq_nn α β)
    (linearDirichletBVP₀_right ha hb hq hf hq_nn α β)

include ha hb hq hf hq_nn in
/-- Nonnegativity of `linearDirichletBVP₀` when boundary data and forcing are nonnegative. -/
theorem linearDirichletBVP₀_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hf_nn : ∀ x ∈ Icc (-a) a, 0 ≤ f x) :
    ∀ x ∈ Icc (-a) a, 0 ≤ linearDirichletBVP₀ a b q f α β x := by
  let u := linearDirichletBVP₀ a b q f α β
  have hu : ContDiff ℝ 2 u := linearDirichletBVP₀_contDiff ha hb hq hf hq_nn α β
  obtain ⟨Mb, hMb⟩ :=
    (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hb.continuousOn
  have hneg := linearDirichlet_le_of_ode_le_nonneg_q (w := fun s ↦ -u s) (b := b) (q := q)
    ha (le_max_right Mb 0) le_rfl hu.continuous.continuousOn.neg
    (fun t _ ↦ hasDerivAt_pair_neg_of_contDiff hu t)
    (fun t ht ↦ by
      have h := hMb t (Ioo_subset_Icc_self ht); rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _))
    (fun t ht ↦ hq_nn t (Ioo_subset_Icc_self ht))
    (by simp [u, linearDirichletBVP₀_left ha hb hq hf hq_nn α β, hα])
    (by simp [u, linearDirichletBVP₀_right ha hb hq hf hq_nn α β, hβ])
    (fun t ht ↦ by
      have hd1 : deriv (fun s ↦ -u s) = fun s ↦ -deriv u s := funext fun _ ↦ deriv.neg
      have hd2 : deriv (fun s ↦ -deriv u s) t = -deriv (deriv u) t := deriv.neg
      rw [hd1, hd2]
      linarith [linearDirichletBVP₀_ode ha hb hq hf hq_nn α β (Ioo_subset_Icc_self ht),
        hf_nn t (Ioo_subset_Icc_self ht)])
  intro x hx; have := hneg x hx; rw [zero_mul] at this; linarith

end BVPNonnegAPI

end LinearDirichletBVP

/-! ### 4. Uniform `C¹` Bounds and `C²_loc(ℝ)` Compactness -/

section UniformC1AndCompactness

/-- Two-sided MVT difference bound for `f` continuous on `[a, b]` and differentiable on `(a, b)`. -/
private lemma abs_sub_le_of_deriv_bound_Ioo {f f' : ℝ → ℝ} {a b C x y : ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_d : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hfb : ∀ t ∈ Ioo a b, |f' t| ≤ C) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ C * |x - y| := by
  have hlt_bd : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u < v → |f v - f u| ≤ C * |v - u| := by
    intro u v hu hv huv
    obtain ⟨η, hη, hEq⟩ := exists_hasDerivAt_eq_slope f f' huv
      (hf_cont.mono (Icc_subset_Icc hu.1 hv.2))
      (fun t ht ↦ hf_d t ⟨hu.1.trans_lt ht.1, ht.2.trans_le hv.2⟩)
    rw [show |f v - f u| = |f' η| * |v - u| by
      rw [hEq, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr huv.ne'))]]
    exact mul_le_mul_of_nonneg_right (hfb η ⟨hu.1.trans_lt hη.1, hη.2.trans_le hv.2⟩) (abs_nonneg _)
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm, abs_sub_comm x]; exact hlt_bd hx hy hlt
  · simp only [sub_self, abs_zero, mul_zero, le_refl]
  · exact hlt_bd hy hx hgt

/-- **Domain-independent Landau–Hadamard `C¹` bound** on `[-a, a]` (`a ≥ 1`): if `|u| ≤ M₀` on
`[-a, a]` and `|u''| ≤ B₁ |u'| + B₂` on `(-a, a)`, then `|u' x| ≤ 8 M₀ (4 B₁ + 1) + B₂`
uniformly on `[-a, a]`, independently of `a`. -/
theorem deriv_bound_of_ode_Icc {a M₀ B₁ B₂ : ℝ} (ha : 1 ≤ a)
    (hM₀ : 0 ≤ M₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc (-a) a)) (hu'_cont : ContinuousOn (deriv u) (Icc (-a) a))
    (hu_diff : ∀ x ∈ Ioo (-a) a,
      HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hu_bound : ∀ x ∈ Icc (-a) a, |u x| ≤ M₀)
    (hu''_bound : ∀ x ∈ Ioo (-a) a, |deriv (deriv u) x| ≤ B₁ * |deriv u x| + B₂) :
    ∀ x ∈ Icc (-a) a, |deriv u x| ≤ 8 * M₀ * (4 * B₁ + 1) + B₂ := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ hu'_cont.abs
  let S : ℝ := |deriv u x₀|; have hS_le : ∀ t ∈ Icc (-a) a, |deriv u t| ≤ S := fun t ht ↦ hmax ht
  let h : ℝ := 1 / (4 * B₁ + 1); have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le1 : h ≤ 1 := by dsimp [h]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  let c : ℝ := min x₀ (a - h)
  have hc_mem : c ∈ Icc (-a) a :=
    ⟨le_min hx₀.1 (by linarith), (min_le_right _ _).trans (by linarith)⟩
  have hch_mem : c + h ∈ Icc (-a) a :=
    ⟨by linarith [hc_mem.1], by linarith [min_le_right x₀ (a - h)]⟩
  have hx₀_in : x₀ ∈ Icc c (c + h) := ⟨min_le_left _ _, by
    rcases le_total x₀ (a - h) with hle | hge
    · simp [c, min_eq_left hle, hh_pos.le]
    · simp [c, min_eq_right hge]; linarith [hx₀.2]⟩
  have hsub : Icc c (c + h) ⊆ Icc (-a) a := fun t ht ↦ ⟨hc_mem.1.trans ht.1, ht.2.trans hch_mem.2⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) (by linarith : c < c + h)
    (hu_cont.mono hsub) (fun t ht ↦ (hu_diff t ⟨hc_mem.1.trans_lt ht.1, ht.2.trans_le hch_mem.2⟩).1)
  have hξ_bound : |deriv u ξ| ≤ 2 * M₀ / h := by
    rw [hslope, show c + h - c = h by ring, abs_div, abs_of_pos hh_pos]
    exact div_le_div_of_nonneg_right
      ((abs_sub _ _).trans (by linarith [hu_bound _ hch_mem, hu_bound _ hc_mem])) hh_pos.le
  have hdiff_bound : |deriv u x₀ - deriv u ξ| ≤ (B₁ * S + B₂) * h :=
    (abs_sub_le_of_deriv_bound_Ioo hu'_cont (fun t ht ↦ (hu_diff t ht).2) (fun t ht ↦ by
      have := mul_le_mul_of_nonneg_left (hS_le t (Ioo_subset_Icc_self ht)) hB₁
      linarith [hu''_bound t ht]) hx₀ (hsub (Ioo_subset_Icc_self hξ))).trans
      (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hx₀_in.1, hξ.2], by linarith [hx₀_in.2, hξ.1]⟩) (by positivity))
  have htri : S ≤ |deriv u x₀ - deriv u ξ| + |deriv u ξ| := by
    simpa [S] using abs_add_le (deriv u x₀ - deriv u ξ) (deriv u ξ)
  have h4 : (0 : ℝ) < 4 * B₁ + 1 := by positivity
  have hmul4 := mul_le_mul_of_nonneg_right
    (show (1 - B₁ * h) * S ≤ 2 * M₀ / h + B₂ * h by linarith) h4.le
  rw [show (1 - B₁ * h) * S * (4 * B₁ + 1) = (3 * B₁ + 1) * S by
        dsimp [h]; field_simp [h4.ne']; ring,
    show (2 * M₀ / h + B₂ * h) * (4 * B₁ + 1) = 2 * M₀ * (4 * B₁ + 1) ^ 2 + B₂ by
      dsimp [h]; field_simp [h4.ne']] at hmul4
  intro x hx; exact (hS_le x hx).trans (by nlinarith)

/-- If `u` is `C²` on `ℝ` with bounded second derivative and `u x → L` as `x → +∞`, then
`deriv u x → 0` as `x → +∞`. -/
theorem tendsto_deriv_zero_of_tendsto_atTop {u : ℝ → ℝ} {L : ℝ}
    (hu : ContDiff ℝ 2 u) (hM₂_ex : ∃ M₂, ∀ x, |deriv (deriv u) x| ≤ M₂)
    (hlim : Tendsto u atTop (𝓝 L)) : Tendsto (deriv u) atTop (𝓝 0) := by
  obtain ⟨M₂, hM₂⟩ := hM₂_ex; have hM₂_nn : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂ 0)
  rw [Metric.tendsto_atTop]; intro ε hε
  let M : ℝ := M₂ + 1; have hM_pos : 0 < M := by dsimp [M]; linarith
  let h : ℝ := ε / (2 * M); have hh_pos : 0 < h := by dsimp [h]; positivity
  let δ : ℝ := ε * h / 4; have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp hlim δ hδ_pos
  refine ⟨X, fun x hx ↦ ?_⟩; rw [Real.dist_eq, sub_zero]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) (by linarith : x < x + h)
    hu.continuous.continuousOn (fun t _ ↦ (hasDerivAt_pair_of_contDiff hu t).1)
  have hcx : |deriv u x - deriv u c| ≤ M₂ * h :=
    (abs_sub_le_of_deriv_bound_Ioo (a := x) (b := x + h)
      (contDiff_deriv_one hu).continuous.continuousOn
      (fun t _ ↦ (hasDerivAt_pair_of_contDiff hu t).2) (fun t _ ↦ hM₂ t)
      ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self hc)).trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hc.2], by linarith [hc.1]⟩) hM₂_nn)
  have hduc : |deriv u c| < ε / 2 := by
    rw [hslope, show x + h - x = h by ring, abs_div, abs_of_pos hh_pos]
    have h1 : |u (x + h) - L| < δ := by simpa [Real.dist_eq] using hX (x + h) (by linarith)
    have h2 : |u x - L| < δ := by simpa [Real.dist_eq] using hX x hx
    have hnum : |u (x + h) - u x| < 2 * δ :=
      (show |u (x + h) - u x| = |(u (x + h) - L) - (u x - L)| by ring_nf).trans_lt <|
        (abs_sub _ _).trans_lt (by linarith)
    exact (div_lt_div_of_pos_right hnum hh_pos).trans_eq
      (by dsimp [δ]; field_simp [hh_pos.ne']; ring)
  have hM₂h : M₂ * h < ε / 2 := by
    have : M₂ * h < M * h := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hh_pos
    have : M * h = ε / 2 := by dsimp [h]; field_simp [hM_pos.ne']
    linarith
  have htri := abs_add_le (deriv u x - deriv u c) (deriv u c)
  rw [sub_add_cancel] at htri; linarith

/-- If `u` is `C²` on `ℝ` with bounded second derivative and `u x → L` as `x → -∞`, then
`deriv u x → 0` as `x → -∞`. -/
theorem tendsto_deriv_zero_of_tendsto_atBot {u : ℝ → ℝ} {L : ℝ}
    (hu : ContDiff ℝ 2 u) (hM₂_ex : ∃ M₂, ∀ x, |deriv (deriv u) x| ≤ M₂)
    (hlim : Tendsto u atBot (𝓝 L)) : Tendsto (deriv u) atBot (𝓝 0) := by
  let v : ℝ → ℝ := fun x ↦ u (-x)
  have hdv : deriv v = fun x ↦ -deriv u (-x) := funext fun x ↦ by
    have h1 : HasDerivAt v (deriv u (-x) * (-1)) x :=
      (hasDerivAt_pair_of_contDiff hu (-x)).1.comp x (hasDerivAt_neg x)
    simpa using h1.deriv
  have hd2v : ∀ x, deriv (deriv v) x = deriv (deriv u) (-x) := fun x ↦ by
    rw [hdv]; have h1 : HasDerivAt (fun t ↦ deriv u (-t)) (deriv (deriv u) (-x) * (-1)) x :=
      (hasDerivAt_pair_of_contDiff hu (-x)).2.comp x (hasDerivAt_neg x)
    simpa using h1.neg.deriv
  obtain ⟨M₂, hM₂⟩ := hM₂_ex; have hv : ContDiff ℝ 2 v := hu.comp contDiff_neg
  have hdv_lim : Tendsto (deriv v) atTop (𝓝 0) :=
    tendsto_deriv_zero_of_tendsto_atTop hv ⟨M₂, fun x ↦ by rw [hd2v]; exact hM₂ (-x)⟩
      (hlim.comp tendsto_neg_atTop_atBot)
  refine (show Tendsto (fun x ↦ -deriv v (-x)) atBot (𝓝 0) by
    simpa using (hdv_lim.comp tendsto_neg_atBot_atTop).neg).congr fun x ↦ by simp [hdv]

private lemma hasDerivAt_of_exhausting_unif {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {f f' : ℕ → ℝ → ℝ} {F F' : ℝ → ℝ}
    (hdiff : ∀ k, 0 < a k → ∀ s ∈ Ioo (-(a k)) (a k), HasDerivAt (f k) (f' k s) s)
    (hunif : ∀ R : ℝ, 0 ≤ R →
      TendstoUniformlyOn f F atTop (Icc (-R) R) ∧ TendstoUniformlyOn f' F' atTop (Icc (-R) R))
    (x : ℝ) : HasDerivAt F (F' x) x := by
  let R : ℝ := |x| + 1; have hp := hunif R (by dsimp [R]; positivity)
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hp.2.mono Ioo_subset_Icc_self) ?_
    (fun s hs ↦ hp.1.tendsto_at (Ioo_subset_Icc_self hs)) (abs_lt.mp (by dsimp [R]; linarith))
  filter_upwards [ha.eventually_ge_atTop (R + 1)] with k hk s hs
  exact hdiff k (by dsimp [R] at hk; linarith [abs_nonneg x]) s
    ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- **Diagonal Arzelà–Ascoli $C^2_{\mathrm{loc}}(\mathbb{R})$ compactness**: given functions `u n`
that are `C²` on `[-a n, a n]` with `a n → +∞` and uniform bounds on `|u n|`, `|u n'|`, `|u n''|`
and a uniform Lipschitz bound on `u n''`, there exist a strictly increasing subsequence `φ` and a
global `C²` function `U : ℝ → ℝ` such that `u (φ ·) → U`, `(u (φ ·))' → U'`, and `(u (φ ·))'' → U''`
uniformly on `[-R, R]` for every `R > 0`. -/
theorem exists_subseq_tendstoLocallyUniformly_c2 {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {u : ℕ → ℝ → ℝ} {M₀ M₁ M₂ L₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hL₂ : 0 ≤ L₂)
    (hu_cont : ∀ n, 0 < a n → ContinuousOn (u n) (Icc (-(a n)) (a n)))
    (hu'_cont : ∀ n, 0 < a n → ContinuousOn (deriv (u n)) (Icc (-(a n)) (a n)))
    (hu''_cont : ∀ n, 0 < a n → ContinuousOn (deriv (deriv (u n))) (Icc (-(a n)) (a n)))
    (hu_diff : ∀ n, 0 < a n → ∀ x ∈ Ioo (-(a n)) (a n),
      HasDerivAt (u n) (deriv (u n) x) x ∧ HasDerivAt (deriv (u n)) (deriv (deriv (u n)) x) x)
    (hbound : ∀ n, 0 < a n → ∀ x ∈ Ioo (-(a n)) (a n),
      |u n x| ≤ M₀ ∧ |deriv (u n) x| ≤ M₁ ∧ |deriv (deriv (u n)) x| ≤ M₂)
    (hlip : ∀ n, 0 < a n → ∀ x ∈ Ioo (-(a n)) (a n), ∀ y ∈ Ioo (-(a n)) (a n),
      |deriv (deriv (u n)) x - deriv (deriv (u n)) y| ≤ L₂ * |x - y|) :
    ∃ (φ : ℕ → ℕ) (U : ℝ → ℝ), StrictMono φ ∧ ContDiff ℝ 2 U ∧
      ∀ R > 0, TendstoUniformlyOn (fun k ↦ u (φ k)) U atTop (Icc (-R) R) ∧
        TendstoUniformlyOn (fun k ↦ deriv (u (φ k))) (deriv U) atTop (Icc (-R) R) ∧
        TendstoUniformlyOn (fun k ↦ deriv (deriv (u (φ k)))) (deriv (deriv U))
          atTop (Icc (-R) R) := by
  obtain ⟨N₀, hN₀⟩ := (ha.eventually_ge_atTop 2).exists_forall_of_atTop
  let r : ℕ → ℝ := fun k ↦ a (k + N₀) - 1
  have hr : ∀ k, 1 ≤ r k := fun k ↦ by dsimp [r]; linarith [hN₀ (k + N₀) (Nat.le_add_left N₀ k)]
  have ha_pos : ∀ k, 0 < a (k + N₀) := fun k ↦ by linarith [hN₀ (k + N₀) (Nat.le_add_left N₀ k)]
  let clamp : ℕ → ℝ → ℝ := fun k x ↦ max (min x (r k)) (-r k)
  have hcoo : ∀ k x, clamp k x ∈ Ioo (-(a (k + N₀))) (a (k + N₀)) := fun k x ↦
    ⟨by have := le_max_right (min x (r k)) (-r k); dsimp [clamp, r] at this ⊢; linarith,
     by have := max_le (min_le_right x (r k)) (by linarith [hr k] : -r k ≤ r k)
        dsimp [clamp, r] at this ⊢; linarith⟩
  have hclip : ∀ k, LipschitzWith 1 (clamp k) := fun k ↦
    (LipschitzWith.id.min_const (r k)).max_const (-r k)
  let w : ℕ → C(ℝ, ℝ × ℝ × ℝ) := fun k ↦
    ⟨fun x ↦ (u (k + N₀) (clamp k x), deriv (u (k + N₀)) (clamp k x),
      deriv (deriv (u (k + N₀))) (clamp k x)),
      have hs := fun x ↦ Ioo_subset_Icc_self (hcoo k x)
      ((hu_cont (k + N₀) (ha_pos k)).comp_continuous (hclip k).continuous hs).prodMk
        (((hu'_cont (k + N₀) (ha_pos k)).comp_continuous (hclip k).continuous hs).prodMk
          ((hu''_cont (k + N₀) (ha_pos k)).comp_continuous (hclip k).continuous hs))⟩
  let L : ℝ := max M₁ (max M₂ L₂) + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith [le_max_left M₁ (max M₂ L₂)]
  have hequi : Equicontinuous fun k ↦ ⇑(w k) := fun x₀ ↦ by
    rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / L, div_pos hε hL_pos, fun x hx k ↦ ?_⟩; rw [Real.dist_eq] at hx
    have hcxy : |clamp k x - clamp k x₀| ≤ |x - x₀| := by
      simpa [Real.dist_eq] using (hclip k).dist_le_mul x x₀
    have h0 := (abs_sub_le_of_deriv_bound_Ioo (hu_cont (k + N₀) (ha_pos k))
      (fun t ht ↦ (hu_diff (k + N₀) (ha_pos k) t ht).1)
      (fun t ht ↦ (hbound (k + N₀) (ha_pos k) t ht).2.1)
      (Ioo_subset_Icc_self (hcoo k x)) (Ioo_subset_Icc_self (hcoo k x₀))).trans
      (mul_le_mul_of_nonneg_left hcxy hM₁)
    have h1 := (abs_sub_le_of_deriv_bound_Ioo (hu'_cont (k + N₀) (ha_pos k))
      (fun t ht ↦ (hu_diff (k + N₀) (ha_pos k) t ht).2)
      (fun t ht ↦ (hbound (k + N₀) (ha_pos k) t ht).2.2)
      (Ioo_subset_Icc_self (hcoo k x)) (Ioo_subset_Icc_self (hcoo k x₀))).trans
      (mul_le_mul_of_nonneg_left hcxy hM₂)
    have h2 := (hlip (k + N₀) (ha_pos k) _ (hcoo k x) _ (hcoo k x₀)).trans
      (mul_le_mul_of_nonneg_left hcxy hL₂)
    have hlip_w : dist (w k x) (w k x₀) ≤ L * |x - x₀| := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      have hm1 : M₁ ≤ L := by dsimp [L]; linarith [le_max_left M₁ (max M₂ L₂)]
      have hm2 : M₂ ≤ L := by dsimp [L]; linarith [(le_max_left M₂ L₂).trans (le_max_right M₁ _)]
      have hm3 : L₂ ≤ L := by dsimp [L]; linarith [(le_max_right M₂ L₂).trans (le_max_right M₁ _)]
      have ha0 := abs_nonneg (x - x₀)
      change max |u (k + N₀) (clamp k x) - u (k + N₀) (clamp k x₀)|
        (max |deriv (u (k + N₀)) (clamp k x) - deriv (u (k + N₀)) (clamp k x₀)|
          |deriv (deriv (u (k + N₀))) (clamp k x) - deriv (deriv (u (k + N₀))) (clamp k x₀)|) ≤ _
      exact max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith))
    rw [dist_comm]
    exact hlip_w.trans_lt ((mul_lt_mul_of_pos_left hx hL_pos).trans_eq
      (mul_div_cancel₀ ε hL_pos.ne'))
  have hpt : ∀ x : ℝ, ∃ Q : Set (ℝ × ℝ × ℝ), IsCompact Q ∧ ∀ k : ℕ, w k x ∈ Q := fun x ↦
    ⟨closedBall (0 : ℝ) M₀ ×ˢ (closedBall (0 : ℝ) M₁ ×ˢ closedBall (0 : ℝ) M₂),
      (isCompact_closedBall 0 _).prod ((isCompact_closedBall 0 _).prod (isCompact_closedBall 0 _)),
      fun k ↦ by
        have hb := hbound (k + N₀) (ha_pos k) (clamp k x) (hcoo k x)
        exact ⟨mem_closedBall_zero_iff.mpr (by simpa [w, Real.norm_eq_abs] using hb.1),
          mem_closedBall_zero_iff.mpr (by simpa [w, Real.norm_eq_abs] using hb.2.1),
          mem_closedBall_zero_iff.mpr (by simpa [w, Real.norm_eq_abs] using hb.2.2)⟩⟩
  obtain ⟨g, -, ψ, hψ_mono, hg_lim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt).tendsto_subseq
      fun k ↦ subset_closure (mem_range_self k)
  let φ : ℕ → ℕ := fun k ↦ ψ k + N₀
  have hφ_mono : StrictMono φ := fun _ _ hlt ↦ Nat.add_lt_add_right (hψ_mono hlt) N₀
  have haφ : Tendsto (fun k ↦ a (φ k)) atTop atTop := ha.comp hφ_mono.tendsto_atTop
  let U := fun x ↦ (g x).1; let U' := fun x ↦ (g x).2.1; let U'' := fun x ↦ (g x).2.2
  have hunif : ∀ R : ℝ, 0 ≤ R → TendstoUniformlyOn (fun k ↦ u (φ k)) U atTop (Icc (-R) R) ∧
      TendstoUniformlyOn (fun k ↦ deriv (u (φ k))) U' atTop (Icc (-R) R) ∧
      TendstoUniformlyOn (fun k ↦ deriv (deriv (u (φ k)))) U'' atTop (Icc (-R) R) := fun R _ ↦ by
    have hRu := (tendstoLocallyUniformly_iff_forall_isCompact.mp
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hg_lim)) (Icc (-R) R) isCompact_Icc
    have hev : ∀ᶠ k in atTop, R ≤ r (ψ k) :=
      (haφ.eventually_ge_atTop (R + 1)).mono fun k hk ↦ by change R ≤ a (ψ k + N₀) - 1; linarith
    refine ⟨(uniformContinuous_fst.comp_tendstoUniformlyOn hRu).congr ?_,
      ((uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoUniformlyOn hRu).congr ?_,
      ((uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoUniformlyOn hRu).congr ?_⟩ <;>
    · filter_upwards [hev] with k hk x hx
      simp [w, φ, clamp, min_eq_left (hx.2.trans hk),
        max_eq_left (by linarith [hx.1] : -r (ψ k) ≤ x)]
  have hU_d := hasDerivAt_of_exhausting_unif haφ (fun k hk s hs ↦ (hu_diff (φ k) hk s hs).1)
    (fun R hR ↦ ⟨(hunif R hR).1, (hunif R hR).2.1⟩)
  have hU'_d := hasDerivAt_of_exhausting_unif haφ (fun k hk s hs ↦ (hu_diff (φ k) hk s hs).2)
    (fun R hR ↦ ⟨(hunif R hR).2.1, (hunif R hR).2.2⟩)
  have hdU : deriv U = U' := funext fun x ↦ (hU_d x).deriv
  have hdU' : deriv U' = U'' := funext fun x ↦ (hU'_d x).deriv
  have hU'_cd1 : ContDiff ℝ 1 U' := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hU'_d x).differentiableAt,
      by rw [hdU']; exact continuous_snd.comp (continuous_snd.comp g.continuous)⟩
  have hU_cd : ContDiff ℝ 2 U := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hU_d x).differentiableAt, by simp, by rwa [hdU]⟩
  exact ⟨φ, U, hφ_mono, hU_cd, fun R hR ↦ by rw [hdU, hdU']; exact hunif R hR.le⟩

end UniformC1AndCompactness

end Papers.arxiv_2102_06065
