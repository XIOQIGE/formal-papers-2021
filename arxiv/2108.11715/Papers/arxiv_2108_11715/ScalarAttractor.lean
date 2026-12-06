module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Son Doan, Peter E. Kloeden,
   "Attractors of Caputo fractional differential equations with triangular vector fields",
   arXiv:2108.11715 (v1), https://arxiv.org/abs/2108.11715. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11715.Defs
public import Papers.arxiv_2108_11715.ZeroStructure
public import Papers.arxiv_2108_11715.VolterraTheory
public import PaperLib.Dynamics.Semigroup.Defs
public import PaperLib.Dynamics.Semigroup.GlobalAttractor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Attractors, Convergence Rates, and Heteroclinic Orbits for Scalar Caputo FDEs

This module formalizes Section 2 of Doan and Kloeden (arXiv:2108.11715v1) on autonomous scalar
Caputo fractional differential equations ${}^C D^\alpha_{0+} x(t) = g(x(t))$ with
$\alpha \in (0, 1)$ and $C^1$ dissipative non-degenerate vector field $g : \mathbb{R} \to
\mathbb{R}$:

1. **Attraction to the interval $[\min \mathcal{N}(g), \max \mathcal{N}(g)]$**: pointwise and
   uniform Hausdorff semidistance Mittag-Leffler decay estimates.
2. **Pointwise convergence inside the attractor**: Mittag-Leffler convergence to every stable
   steady state $x_{2i+1}$ from both adjacent intervals.
3. **Heteroclinic orbits and boundary counterexample**: convergence to adjacent unstable steady
   states as $t \to -\infty$ on every bounded interval between successive zeros, together with a
   counterexample showing that trajectories outside $[\min \mathcal{N}(g), \max \mathcal{N}(g)]$
   diverge as $t \to -\infty$.
4. **Main scalar attractor theorem and estimate counterexample**: compact global attractor,
   exact algebraic $t^{-\alpha}$ convergence rate for every non-equilibrium initial condition,
   heteroclinic connections between every pair of successive zeros, and a counterexample refuting
   the pointwise distance-to-$\mathcal{N}(g)$ Mittag-Leffler bound.
5. **Worked linear and cubic examples**: $g(x) = -x$ and $g(x) = x - x^3$.

All proofs use only standard Lean axioms.

## Source correspondence

- Section 2, Proposition 2.3 (``,
  `AttractorFDE_Revision.tex:210-312`):
  `scalar_pointwise_attracts_attractor`, `scalar_proposition`.
- Section 2, Proposition 2.4 (``,
  `AttractorFDE_Revision.tex:318-358`):
  `scalar_converges_from_left`, `scalar_converges_from_right`,
  `scalar_pointwise_convergence_left`, `scalar_pointwise_convergence_right`.
- Section 2, Proposition 2.5 (``,
  `AttractorFDE_Revision.tex:370-460`) and Erratum #1:
  `scalar_heteroclinic_left`, `scalar_heteroclinic_right`,
  `heteroclinic_boundary_counterexample`.
- Section 2, Theorem 2.2 (``,
  `AttractorFDE_Revision.tex:187-197`) and Erratum #2 (`\eqref{Estimate1}`, line 470):
  `mainTheorem1`, `estimate1_counterexample`.
- Section 2, Example 2.7 (`AttractorFDE_Revision.tex:505-527`):
  `scalarSol_neg_id`, `example27_linear`, `example27_cubic`.
-/

public section

namespace Papers.arxiv_2108_11715

open MeasureTheory Set Filter Topology

/-! ### Auxiliary distance, symmetry, and uniqueness helpers -/

private lemma infDist_Icc_of_le {a b x : ℝ} (hab : a ≤ b) (hxa : x ≤ a) :
    Metric.infDist x (Icc a b) = a - x := by
  apply le_antisymm
  · have h := Metric.infDist_le_dist_of_mem (x := x) (left_mem_Icc.mpr hab)
    rwa [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub] at h
  · refine (Metric.le_infDist ⟨a, left_mem_Icc.mpr hab⟩).mpr fun y hy ↦ ?_
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.1])]
    linarith [hy.1]

private lemma infDist_Icc_of_ge {a b x : ℝ} (hab : a ≤ b) (hbx : b ≤ x) :
    Metric.infDist x (Icc a b) = x - b := by
  apply le_antisymm
  · have h := Metric.infDist_le_dist_of_mem (x := x) (right_mem_Icc.mpr hab)
    rwa [Real.dist_eq, abs_of_nonneg (by linarith)] at h
  · refine (Metric.le_infDist ⟨b, right_mem_Icc.mpr hab⟩).mpr fun y hy ↦ ?_
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.2])]
    linarith [hy.2]

private lemma infDist_Icc_le_max {a b u y v : ℝ} (hab : a ≤ b) (huy : u ≤ y) (hyv : y ≤ v) :
    Metric.infDist y (Icc a b) ≤
      max (Metric.infDist u (Icc a b)) (Metric.infDist v (Icc a b)) := by
  by_cases hya : y ≤ a
  · rw [infDist_Icc_of_le hab hya, infDist_Icc_of_le hab (huy.trans hya)]
    exact le_trans (by linarith) (le_max_left _ _)
  · push Not at hya
    by_cases hby : b ≤ y
    · rw [infDist_Icc_of_ge hab hby, infDist_Icc_of_ge hab (hby.trans hyv)]
      exact le_trans (by linarith) (le_max_right _ _)
    · push Not at hby
      have hmem : y ∈ Icc a b := ⟨hya.le, hby.le⟩
      rw [Metric.infDist_zero_of_mem hmem]
      exact le_trans Metric.infDist_nonneg (le_max_left _ _)

private lemma isDissipativeScalar_neg {g : ℝ → ℝ} (hdiss : IsDissipativeScalar g) :
    IsDissipativeScalar (fun x ↦ -g (-x)) := by
  rw [isDissipativeScalar_iff] at hdiss ⊢
  rcases hdiss with ⟨a, ha, b, hb, hbd⟩
  refine ⟨a, ha, b, hb, fun x ↦ ?_⟩
  have h := hbd (-x)
  rw [neg_sq] at h
  linarith

private lemma deriv_neg_comp_neg {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    deriv (fun y ↦ -g (-y)) x = deriv g (-x) := by
  have hdiff : DifferentiableAt ℝ g (-x) := (hg.differentiable one_ne_zero) (-x)
  have h1 : HasDerivAt (fun y : ℝ ↦ g (-y)) (deriv g (-x) * (-1)) x :=
    hdiff.hasDerivAt.comp x (hasDerivAt_neg x)
  have h2 : HasDerivAt (fun y : ℝ ↦ -g (-y)) (-(deriv g (-x) * (-1))) x := h1.neg
  rw [h2.deriv]
  ring

private lemma deriv_shift {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (c x : ℝ) :
    deriv (fun y ↦ g (y + c)) x = deriv g (x + c) := by
  have hdiff : DifferentiableAt ℝ g (x + c) := (hg.differentiable one_ne_zero) (x + c)
  have h1 : HasDerivAt (fun y : ℝ ↦ g (y + c)) (deriv g (x + c) * 1) x :=
    hdiff.hasDerivAt.comp x ((hasDerivAt_id x).add_const c)
  rw [h1.deriv, mul_one]

private lemma scalarSol_neg {α η : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g) :
    ∀ t ≥ (0 : ℝ), scalarSol α (fun x ↦ -g (-x)) t (-η) = -scalarSol α g t η := by
  let g' : ℝ → ℝ := fun x ↦ -g (-x)
  have hg' : ContDiff ℝ 1 g' := (hg.comp contDiff_neg).neg
  have hdiss' : IsDissipativeScalar g' := isDissipativeScalar_neg hdiss
  have hsol := isCaputoVolterraSol_iff.mp (isCaputoVolterraSol_scalarSol hα hg hdiss η)
  have hy_sol : IsCaputoVolterraSol α g' (-η) (fun t ↦ -scalarSol α g t η) := by
    rw [isCaputoVolterraSol_iff]
    refine ⟨hsol.1.neg, fun t ht ↦ ?_⟩
    have hcomp : g' ∘ (fun s ↦ -scalarSol α g s η) = -(g ∘ fun s ↦ scalarSol α g s η) := by
      ext s
      simp only [Function.comp_apply, Pi.neg_apply, g', neg_neg]
    rw [hcomp, riemannLiouvilleIntegral_neg, hsol.2 t ht]
    ring
  exact fun t ht ↦ (scalarSol_unique hα hg' hdiss' hy_sol t ht).symm

private lemma scalarSol_ge_init_of_nonneg {α η : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hf : ContDiff ℝ 1 f) (hfdiss : IsDissipativeScalar f)
    (hfη : 0 ≤ f η) :
    ∀ t ≥ (0 : ℝ), η ≤ scalarSol α f t η := by
  have hsol := isCaputoVolterraSol_iff.mp (isCaputoVolterraSol_scalarSol hα hf hfdiss η)
  intro T hT
  have hy_cont : ContinuousOn (fun t ↦ scalarSol α f t η) (Icc 0 T) :=
    hsol.1.mono Icc_subset_Ici_self
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  set R : ℝ := max (max Ry |η|) 0
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuous_deriv le_rfl).continuousOn (s := Icc (-R) R))
  set L : ℝ := max L₀ 0
  have hLip : ∀ s ∈ Icc 0 T, |f (scalarSol α f s η) - f η| ≤ L * |scalarSol α f s η - η| := by
    intro s hs
    have hys : scalarSol α f s η ∈ Icc (-R) R := abs_le.mp <| by
      simpa [Real.norm_eq_abs, R] using
        (hRy s hs).trans ((le_max_left Ry |η|).trans (le_max_left (max Ry |η|) 0))
    have hηR : η ∈ Icc (-R) R :=
      abs_le.mp ((le_max_right Ry |η|).trans (le_max_left (max Ry |η|) 0))
    simpa [Real.norm_eq_abs] using (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
      (fun w _ ↦ (hf.differentiable one_ne_zero).differentiableAt)
      (fun w hw ↦ (hL₀ w hw).trans (le_max_left L₀ 0)) hηR hys
  exact volterra_lower_barrier (G := fun _ u ↦ f u) (M := η) hα hT (le_max_right L₀ 0) le_rfl
    hy_cont (hf.continuous.comp_continuousOn hy_cont) (fun s hs ↦ hsol.2 s hs.1)
    (fun _ _ ↦ hfη) hLip T ⟨hT, le_rfl⟩

private lemma odd_enum_eq {k₁ k₂ : ℕ} {xs₁ : Fin (2 * k₁ + 1) → ℝ} {xs₂ : Fin (2 * k₂ + 1) → ℝ}
    (h1 : StrictMono xs₁) (h2 : StrictMono xs₂) (hr : Set.range xs₁ = Set.range xs₂) :
    ∃ hk : k₁ = k₂, ∀ i : Fin (2 * k₁ + 1), xs₁ i = xs₂ ⟨i.1, by omega⟩ := by
  have hcard : 2 * k₁ + 1 = 2 * k₂ + 1 := by
    let e₁ : Fin (2 * k₁ + 1) ≃ Set.range xs₁ :=
      Equiv.ofBijective (fun i ↦ ⟨xs₁ i, mem_range_self i⟩)
        ⟨fun i j hij ↦ h1.injective (Subtype.ext_iff.mp hij),
         fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
    let e₂ : Fin (2 * k₂ + 1) ≃ Set.range xs₂ :=
      Equiv.ofBijective (fun i ↦ ⟨xs₂ i, mem_range_self i⟩)
        ⟨fun i j hij ↦ h2.injective (Subtype.ext_iff.mp hij),
         fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
    have e : Fin (2 * k₁ + 1) ≃ Fin (2 * k₂ + 1) :=
      e₁.trans ((Equiv.cast (congrArg (fun s : Set ℝ ↦ (s : Type)) hr)).trans e₂.symm)
    simpa using Fintype.card_congr e
  have hk : k₁ = k₂ := by omega
  subst hk
  refine ⟨rfl, fun i ↦ ?_⟩
  suffices h : ∀ n (hn : n < 2 * k₁ + 1), xs₁ ⟨n, hn⟩ = xs₂ ⟨n, hn⟩ from h i.1 i.2
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hmem1 : xs₁ ⟨n, hn⟩ ∈ Set.range xs₂ := by rw [← hr]; exact mem_range_self _
    rcases hmem1 with ⟨j, hj⟩
    have hmem2 : xs₂ ⟨n, hn⟩ ∈ Set.range xs₁ := by rw [hr]; exact mem_range_self _
    rcases hmem2 with ⟨l, hl⟩
    have hnj : n ≤ j.1 := by
      by_contra hlt
      push Not at hlt
      have heq := ih j.1 hlt j.2
      have : xs₁ ⟨j.1, j.2⟩ = xs₁ ⟨n, hn⟩ := heq.trans hj
      exact (ne_of_lt (h1 (Fin.mk_lt_mk.mpr hlt))) this
    have hnl : n ≤ l.1 := by
      by_contra hlt
      push Not at hlt
      have heq := ih l.1 hlt l.2
      have : xs₂ ⟨l.1, l.2⟩ = xs₂ ⟨n, hn⟩ := heq.symm.trans hl
      exact (ne_of_lt (h2 (Fin.mk_lt_mk.mpr hlt))) this
    have hle1 : xs₂ ⟨n, hn⟩ ≤ xs₁ ⟨n, hn⟩ := by
      rw [← hj]; exact h2.monotone (Fin.mk_le_mk.mpr hnj)
    have hle2 : xs₁ ⟨n, hn⟩ ≤ xs₂ ⟨n, hn⟩ := by
      rw [← hl]; exact h1.monotone (Fin.mk_le_mk.mpr hnl)
    exact le_antisymm hle2 hle1

private lemma odd_enum_props {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hdiss : IsDissipativeScalar g) (hnd : IsNonDegenerateZeros g)
    {k : ℕ} {xs : Fin (2 * k + 1) → ℝ}
    (hstrict : StrictMono xs) (hrange : Set.range xs = zeroSet g) :
    xs ⟨0, by omega⟩ = sInf (zeroSet g) ∧
    xs ⟨2 * k, by omega⟩ = sSup (zeroSet g) ∧
    (∀ x < xs ⟨0, by omega⟩, 0 < g x) ∧
    (∀ x > xs ⟨2 * k, by omega⟩, g x < 0) ∧
    (∀ i : Fin k, ∀ x ∈ Ioo (xs ⟨2 * i.1, by omega⟩) (xs ⟨2 * i.1 + 1, by omega⟩), g x < 0) ∧
    (∀ i : Fin k, ∀ x ∈ Ioo (xs ⟨2 * i.1 + 1, by omega⟩) (xs ⟨2 * i.1 + 2, by omega⟩), 0 < g x) ∧
    (∀ i : Fin (k + 1), deriv g (xs ⟨2 * i.1, by omega⟩) < 0) ∧
    (∀ i : Fin k, 0 < deriv g (xs ⟨2 * i.1 + 1, by omega⟩)) := by
  obtain ⟨k', xs', hstrict', hrange', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_odd_enum_zeroSet hg hdiss hnd
  obtain ⟨hk, heq⟩ := odd_enum_eq hstrict hstrict' (hrange.trans hrange'.symm)
  subst hk
  have hfun : xs = xs' := funext fun i ↦ heq i
  subst hfun
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ### Left and right Mittag-Leffler convergence to stable steady states -/

/-- If $g(b) = 0$, $g'(b) < 0$, $\eta < b$, and $g > 0$ on $[\eta, b)$, then there exists
$\gamma > 0$ such that $|\varphi(t, \eta) - b| \le E_\alpha(-\gamma t^\alpha) |\eta - b|$ for all
$t \ge 0$, and consequently $\varphi(t, \eta) \to b$ as $t \to \infty$. -/
theorem scalar_converges_from_left {α b η : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g)
    (hb : g b = 0) (hdb : deriv g b < 0) (hη : η < b)
    (hpos : ∀ x ∈ Ico η b, 0 < g x) :
    ∃ γ > (0 : ℝ),
      (∀ t ≥ (0 : ℝ), |scalarSol α g t η - b| ≤
        Real.mittagLefflerOne α (-γ * t ^ α) * |η - b|) ∧
      Tendsto (fun t ↦ scalarSol α g t η) atTop (𝓝 b) := by
  let f : ℝ → ℝ := fun y ↦ g (y + b)
  set ζ : ℝ := η - b
  have hζ : ζ < 0 := sub_neg.mpr hη
  have hf : ContDiff ℝ 1 f := hg.comp (contDiff_id.add contDiff_const)
  have hfdiss : IsDissipativeScalar f := isDissipativeScalar_shift hg.continuous hdiss b
  have hf0 : f 0 = 0 := by simp [f, hb]
  have hdf0 : deriv f 0 < 0 := by simpa [f, deriv_shift hg b 0] using hdb
  have hfpos : ∀ y ∈ Ico ζ 0, 0 < f y := fun y hy ↦
    hpos (y + b) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨γ, hγ, hlin⟩ := exists_linear_lower_bound_left hf hf0 hdf0 hζ hfpos
  let y : ℝ → ℝ := fun t ↦ scalarSol α f t ζ
  have hy_sol := isCaputoVolterraSol_iff.mp (isCaputoVolterraSol_scalarSol hα hf hfdiss ζ)
  have hy_nonpos : ∀ t ≥ (0 : ℝ), y t ≤ 0 := fun t ht ↦ by
    have hlt := scalarSol_strictMono_init hα hf hfdiss t ht hζ
    rw [scalarSol_of_zero hα hf hfdiss hf0 t ht] at hlt
    exact hlt.le
  have hy_ge : ∀ t ≥ (0 : ℝ), ζ ≤ y t :=
    scalarSol_ge_init_of_nonneg hα hf hfdiss (hfpos ζ ⟨le_rfl, hζ⟩).le
  have hbd : ∀ t ≥ (0 : ℝ), |scalarSol α g t η - b| ≤
      Real.mittagLefflerOne α (-γ * t ^ α) * |η - b| := by
    intro T hT
    have hy_Icc : ContinuousOn y (Icc 0 T) := hy_sol.1.mono Icc_subset_Ici_self
    let h : ℝ → ℝ := fun s ↦ f (y s) + γ * y s
    have hh_cont : ContinuousOn h (Icc 0 T) :=
      (hf.continuous.comp_continuousOn hy_Icc).add (continuousOn_const.mul hy_Icc)
    have hvoc := variation_of_constants hα hT hy_Icc hh_cont (γ := γ) (ζ := ζ) fun t ht ↦ by
      have hfun : (fun s ↦ -γ * y s + h s) = f ∘ y := by
        ext s; simp only [h, Function.comp_apply]; ring
      rw [hfun]
      exact hy_sol.2 t ht.1
    have hP_nn : 0 ≤ prabhakarIntegral α α (-γ) 1 0 h T :=
      prabhakarIntegral_mittagLeffler_nonneg hα hγ.le fun s hs ↦ by
        have hys_mem : y s ∈ Icc ζ 0 := ⟨hy_ge s hs.1.le, hy_nonpos s hs.1.le⟩
        have h1 := hlin (y s) hys_mem
        rw [abs_of_nonpos hys_mem.2] at h1
        simp only [h]
        linarith
    have hy_lb : Real.mittagLefflerOne α (-γ * T ^ α) * ζ ≤ y T := by
      linarith [hvoc T ⟨hT, le_rfl⟩]
    have hshift : scalarSol α g T η - b = y T := by
      linarith [scalarSol_shift (c := b) (η := η) hα hg hdiss T hT]
    rw [hshift, abs_of_nonpos (hy_nonpos T hT), show |η - b| = -ζ from abs_of_neg hζ]
    linarith
  refine ⟨γ, hγ, hbd, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun t ↦ Real.mittagLefflerOne α (-γ * t ^ α) * |η - b|)
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [Real.dist_eq] using hbd t ht
  · simpa only [zero_mul] using
      (tendsto_mittagLefflerOne_neg_mul_rpow ⟨hα.1, hα.2.le⟩ hγ).mul_const |η - b|

/-- If $g(b) = 0$, $g'(b) < 0$, $b < \eta$, and $g < 0$ on $(b, \eta]$, then there exists
$\gamma > 0$ such that $|\varphi(t, \eta) - b| \le E_\alpha(-\gamma t^\alpha) |\eta - b|$ for all
$t \ge 0$, and consequently $\varphi(t, \eta) \to b$ as $t \to \infty$. -/
theorem scalar_converges_from_right {α b η : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g)
    (hb : g b = 0) (hdb : deriv g b < 0) (hη : b < η)
    (hneg : ∀ x ∈ Ioc b η, g x < 0) :
    ∃ γ > (0 : ℝ),
      (∀ t ≥ (0 : ℝ), |scalarSol α g t η - b| ≤
        Real.mittagLefflerOne α (-γ * t ^ α) * |η - b|) ∧
      Tendsto (fun t ↦ scalarSol α g t η) atTop (𝓝 b) := by
  let g' : ℝ → ℝ := fun x ↦ -g (-x)
  have hg' : ContDiff ℝ 1 g' := (hg.comp contDiff_neg).neg
  have hdiss' : IsDissipativeScalar g' := isDissipativeScalar_neg hdiss
  have hb' : g' (-b) = 0 := by simp [g', hb]
  have hdb' : deriv g' (-b) < 0 := by simpa [g', deriv_neg_comp_neg hg (-b)] using hdb
  have hpos' : ∀ x ∈ Ico (-η) (-b), 0 < g' x := fun x hx ↦ by
    have := hneg (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [g']
    linarith
  obtain ⟨γ, hγ, hbd', hlim'⟩ :=
    scalar_converges_from_left hα hg' hdiss' hb' hdb' (by linarith) hpos'
  refine ⟨γ, hγ, fun t ht ↦ ?_, ?_⟩
  · have h1 := hbd' t ht
    rw [scalarSol_neg hα hg hdiss t ht] at h1
    have hl : |-scalarSol α g t η - -b| = |scalarSol α g t η - b| := by
      rw [show -scalarSol α g t η - -b = -(scalarSol α g t η - b) by ring, abs_neg]
    have hr : |-η - -b| = |η - b| := by
      rw [show -η - -b = -(η - b) by ring, abs_neg]
    rwa [hl, hr] at h1
  · have hlim_neg : Tendsto (fun t ↦ -scalarSol α g' t (-η)) atTop (𝓝 (-(-b))) := hlim'.neg
    rw [neg_neg] at hlim_neg
    refine hlim_neg.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [scalarSol_neg hα hg hdiss t ht, neg_neg]

/-! ### Attraction to the interval $[\min \mathcal{N}(g), \max \mathcal{N}(g)]$ -/

/-- Pointwise Mittag-Leffler attraction of every scalar Caputo FDE trajectory to the closed
interval $[\min \mathcal{N}(g), \max \mathcal{N}(g)]$. -/
theorem scalar_pointwise_attracts_attractor {α : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g)
    (hdiss : IsDissipativeScalar g) (hnd : IsNonDegenerateZeros g) (η : ℝ) :
    ∃ γ > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      Metric.infDist (scalarSol α g t η) (Icc (sInf (zeroSet g)) (sSup (zeroSet g))) ≤
        Real.mittagLefflerOne α (-γ * t ^ α) *
          Metric.infDist η (Icc (sInf (zeroSet g)) (sSup (zeroSet g))) := by
  obtain ⟨k, xs, hstrict, hrange, hx0, hxk, hpos_l, hneg_r, _, _, hderiv_even, _⟩ :=
    exists_odd_enum_zeroSet hg hdiss hnd
  set x₁ : ℝ := sInf (zeroSet g)
  set x₂ : ℝ := sSup (zeroSet g)
  have hx₁_eq : xs ⟨0, by omega⟩ = x₁ := hx0
  have hx₂_eq : xs ⟨2 * k, by omega⟩ = x₂ := hxk
  have hx₁_zero : g x₁ = 0 := by
    rw [← mem_zeroSet, ← hrange, ← hx₁_eq]; exact mem_range_self _
  have hx₂_zero : g x₂ = 0 := by
    rw [← mem_zeroSet, ← hrange, ← hx₂_eq]; exact mem_range_self _
  have hx₁_le_x₂ : x₁ ≤ x₂ := by
    rw [← hx₁_eq, ← hx₂_eq]
    exact hstrict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  by_cases hlt : η < x₁
  · have hd₁ : deriv g x₁ < 0 := by
      rw [← hx₁_eq]
      exact hderiv_even ⟨0, Nat.zero_lt_succ k⟩
    obtain ⟨γ, hγ, hbd, _⟩ := scalar_converges_from_left hα hg hdiss hx₁_zero hd₁ hlt
      (fun x hx ↦ hpos_l x (by linarith [hx.2, hx₁_eq]))
    refine ⟨γ, hγ, fun t ht ↦ ?_⟩
    have hsol_lt : scalarSol α g t η < x₁ := by
      have := scalarSol_strictMono_init hα hg hdiss t ht hlt
      rwa [scalarSol_of_zero hα hg hdiss hx₁_zero t ht] at this
    rw [infDist_Icc_of_le hx₁_le_x₂ hsol_lt.le, infDist_Icc_of_le hx₁_le_x₂ hlt.le]
    have h1 := hbd t ht
    rwa [abs_of_neg (sub_neg.mpr hsol_lt), abs_of_neg (sub_neg.mpr hlt), neg_sub, neg_sub] at h1
  · push Not at hlt
    by_cases hgt : x₂ < η
    · have hd₂ : deriv g x₂ < 0 := by
        rw [← hx₂_eq]
        exact hderiv_even ⟨k, Nat.lt_succ_self k⟩
      obtain ⟨γ, hγ, hbd, _⟩ := scalar_converges_from_right hα hg hdiss hx₂_zero hd₂ hgt
        (fun x hx ↦ hneg_r x (by linarith [hx.1, hx₂_eq]))
      refine ⟨γ, hγ, fun t ht ↦ ?_⟩
      have hsol_gt : x₂ < scalarSol α g t η := by
        have := scalarSol_strictMono_init hα hg hdiss t ht hgt
        rwa [scalarSol_of_zero hα hg hdiss hx₂_zero t ht] at this
      rw [infDist_Icc_of_ge hx₁_le_x₂ hsol_gt.le, infDist_Icc_of_ge hx₁_le_x₂ hgt.le]
      have h1 := hbd t ht
      rwa [abs_of_pos (sub_pos.mpr hsol_gt), abs_of_pos (sub_pos.mpr hgt)] at h1
    · push Not at hgt
      refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
      have hη_mem : η ∈ Icc x₁ x₂ := ⟨hlt, hgt⟩
      have hmem : scalarSol α g t η ∈ Icc x₁ x₂ :=
        scalarSol_mem_Icc_of_steady hα hg hdiss hx₁_zero hx₂_zero hη_mem t ht
      rw [Metric.infDist_zero_of_mem hmem, Metric.infDist_zero_of_mem hη_mem, mul_zero]

/-- Uniform Mittag-Leffler attraction of every bounded subset $B \subseteq \mathbb{R}$ to
$[\min \mathcal{N}(g), \max \mathcal{N}(g)]$ in Hausdorff semidistance and in the uniform
attraction sense. -/
theorem scalar_proposition {α : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g)
    (hdiss : IsDissipativeScalar g) (hnd : IsNonDegenerateZeros g)
    {B : Set ℝ} (hB : Bornology.IsBounded B) :
    (∃ μ > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      Metric.hausdorffSemidist (scalarSol α g t '' B)
          (Icc (sInf (zeroSet g)) (sSup (zeroSet g))) ≤
        Real.mittagLefflerOne α (-μ * t ^ α) *
          Metric.hausdorffSemidist B (Icc (sInf (zeroSet g)) (sSup (zeroSet g)))) ∧
    Tendsto (fun t ↦ Metric.hausdorffSemidist (scalarSol α g t '' B)
        (Icc (sInf (zeroSet g)) (sSup (zeroSet g)))) atTop (𝓝 0) ∧
    Dynamics.Semigroup.UniformlyAttracts (scalarSol α g)
      (Icc (sInf (zeroSet g)) (sSup (zeroSet g))) B := by
  set A : Set ℝ := Icc (sInf (zeroSet g)) (sSup (zeroSet g))
  obtain ⟨k, xs, hstrict, _, hx0, hxk, _, _, _, _, _, _⟩ :=
    exists_odd_enum_zeroSet hg hdiss hnd
  have hx₁_le_x₂ : sInf (zeroSet g) ≤ sSup (zeroSet g) := by
    rw [← hx0, ← hxk]
    exact hstrict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hA_ne : A.Nonempty := ⟨sInf (zeroSet g), left_mem_Icc.mpr hx₁_le_x₂⟩
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · refine ⟨⟨1, zero_lt_one, fun t _ ↦ ?_⟩, ?_, Dynamics.Semigroup.uniformlyAttracts_empty _ A⟩
    · simp only [image_empty, Metric.hausdorffSemidist_empty_left, mul_zero, le_rfl]
    · simp only [image_empty, Metric.hausdorffSemidist_empty_left]
      exact tendsto_const_nhds
  · set m : ℝ := sInf B
    set M : ℝ := sSup B
    obtain ⟨γ₁, hγ₁, hbd₁⟩ := scalar_pointwise_attracts_attractor hα hg hdiss hnd m
    obtain ⟨γ₂, hγ₂, hbd₂⟩ := scalar_pointwise_attracts_attractor hα hg hdiss hnd M
    set μ : ℝ := min γ₁ γ₂
    have hμ : 0 < μ := lt_min hγ₁ hγ₂
    have hm_cl : m ∈ closure B := csInf_mem_closure hB_ne hB.bddBelow
    have hM_cl : M ∈ closure B := csSup_mem_closure hB_ne hB.bddAbove
    have hm_dist : Metric.infDist m A ≤ Metric.hausdorffSemidist B A := by
      rw [← Metric.hausdorffSemidist_closure_left]
      exact Metric.infDist_le_hausdorffSemidist hB.closure hm_cl
    have hM_dist : Metric.infDist M A ≤ Metric.hausdorffSemidist B A := by
      rw [← Metric.hausdorffSemidist_closure_left]
      exact Metric.infDist_le_hausdorffSemidist hB.closure hM_cl
    have hsemi_le : ∀ t ≥ (0 : ℝ), Metric.hausdorffSemidist (scalarSol α g t '' B) A ≤
        Real.mittagLefflerOne α (-μ * t ^ α) * Metric.hausdorffSemidist B A := by
      intro t ht
      have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht α
      have hEμ_pos : 0 < Real.mittagLefflerOne α (-μ * t ^ α) := by
        rw [neg_mul]
        exact mittagLefflerOne_neg_pos hα.1 hα.2 (mul_nonneg hμ.le htα)
      have hE₁_le : Real.mittagLefflerOne α (-γ₁ * t ^ α) ≤
          Real.mittagLefflerOne α (-μ * t ^ α) := by
        rw [neg_mul, neg_mul]
        exact mittagLefflerOne_neg_antitoneOn ⟨hα.1, hα.2.le⟩
          (mul_nonneg hμ.le htα) (mul_nonneg hγ₁.le htα)
          (mul_le_mul_of_nonneg_right (min_le_left _ _) htα)
      have hE₂_le : Real.mittagLefflerOne α (-γ₂ * t ^ α) ≤
          Real.mittagLefflerOne α (-μ * t ^ α) := by
        rw [neg_mul, neg_mul]
        exact mittagLefflerOne_neg_antitoneOn ⟨hα.1, hα.2.le⟩
          (mul_nonneg hμ.le htα) (mul_nonneg hγ₂.le htα)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) htα)
      refine Metric.hausdorffSemidist_le_of_forall_le
        (mul_nonneg hEμ_pos.le (Metric.hausdorffSemidist_nonneg B A)) ?_
      rintro _ ⟨η, hηB, rfl⟩
      have hmono := (scalarSol_strictMono_init hα hg hdiss t ht).monotone
      have hle_m : scalarSol α g t m ≤ scalarSol α g t η := hmono (csInf_le hB.bddBelow hηB)
      have hle_M : scalarSol α g t η ≤ scalarSol α g t M := hmono (le_csSup hB.bddAbove hηB)
      refine (infDist_Icc_le_max hx₁_le_x₂ hle_m hle_M).trans (max_le ?_ ?_)
      · calc Metric.infDist (scalarSol α g t m) A
            ≤ Real.mittagLefflerOne α (-γ₁ * t ^ α) * Metric.infDist m A := hbd₁ t ht
          _ ≤ Real.mittagLefflerOne α (-μ * t ^ α) * Metric.hausdorffSemidist B A :=
              mul_le_mul hE₁_le hm_dist Metric.infDist_nonneg hEμ_pos.le
      · calc Metric.infDist (scalarSol α g t M) A
            ≤ Real.mittagLefflerOne α (-γ₂ * t ^ α) * Metric.infDist M A := hbd₂ t ht
          _ ≤ Real.mittagLefflerOne α (-μ * t ^ α) * Metric.hausdorffSemidist B A :=
              mul_le_mul hE₂_le hM_dist Metric.infDist_nonneg hEμ_pos.le
    have htend : Tendsto (fun t ↦ Metric.hausdorffSemidist (scalarSol α g t '' B) A)
        atTop (𝓝 0) := by
      refine squeeze_zero'
        (g := fun t ↦ Real.mittagLefflerOne α (-μ * t ^ α) * Metric.hausdorffSemidist B A)
        (Eventually.of_forall fun t ↦ Metric.hausdorffSemidist_nonneg _ _) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact hsemi_le t ht
      · simpa only [zero_mul] using
          (tendsto_mittagLefflerOne_neg_mul_rpow ⟨hα.1, hα.2.le⟩ hμ).mul_const
            (Metric.hausdorffSemidist B A)
    have hbdd : ∀ᶠ t in atTop, Bornology.IsBounded (scalarSol α g t '' B) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hsub : scalarSol α g t '' B ⊆ Icc (scalarSol α g t m) (scalarSol α g t M) := by
        rintro _ ⟨η, hηB, rfl⟩
        have hmono := (scalarSol_strictMono_init hα hg hdiss t ht).monotone
        exact ⟨hmono (csInf_le hB.bddBelow hηB), hmono (le_csSup hB.bddAbove hηB)⟩
      exact isCompact_Icc.isBounded.subset hsub
    exact ⟨⟨μ, hμ, hsemi_le⟩, htend,
      Dynamics.Semigroup.uniformlyAttracts_of_tendsto_hausdorffSemidist (fun _ ↦ hA_ne) hbdd htend⟩

/-! ### Pointwise convergence to stable steady states -/

/-- Pointwise Mittag-Leffler convergence from the left to each stable zero $x_{2i+1}$ (0-based
`xs ⟨2 * i, _⟩`) for initial data in $(x_{2i}, x_{2i+1})$ (with $x_0 = -\infty$ for $i = 0$). -/
theorem scalar_pointwise_convergence_left {α : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g)
    (hdiss : IsDissipativeScalar g) (hnd : IsNonDegenerateZeros g)
    {k : ℕ} {xs : Fin (2 * k + 1) → ℝ}
    (hstrict : StrictMono xs) (hrange : Set.range xs = zeroSet g)
    (i : Fin (k + 1)) {η : ℝ}
    (hη_lt : η < xs ⟨2 * i.1, by omega⟩)
    (hη_gt : ∀ h : 0 < i.1, xs ⟨2 * i.1 - 1, by omega⟩ < η) :
    ∃ γ > (0 : ℝ),
      (∀ t ≥ (0 : ℝ), |scalarSol α g t η - xs ⟨2 * i.1, by omega⟩| ≤
        Real.mittagLefflerOne α (-γ * t ^ α) * |η - xs ⟨2 * i.1, by omega⟩|) ∧
      Tendsto (fun t ↦ scalarSol α g t η) atTop (𝓝 (xs ⟨2 * i.1, by omega⟩)) := by
  obtain ⟨_, _, hpos_l, _, _, hpos_mid, hderiv_even, _⟩ :=
    odd_enum_props hg hdiss hnd hstrict hrange
  have hb : g (xs ⟨2 * i.1, by omega⟩) = 0 := by
    rw [← mem_zeroSet, ← hrange]; exact mem_range_self _
  have hdb : deriv g (xs ⟨2 * i.1, by omega⟩) < 0 := hderiv_even i
  have hpos : ∀ x ∈ Ico η (xs ⟨2 * i.1, by omega⟩), 0 < g x := by
    intro x hx
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hx0 : xs ⟨2 * i.1, by omega⟩ = xs ⟨0, by omega⟩ := by
        congr 1; exact Fin.ext (by dsimp only; omega)
      exact hpos_l x (hx0 ▸ hx.2)
    · let j : Fin k := ⟨i.1 - 1, by omega⟩
      have hidx1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * i.1 - 1, by omega⟩ :=
        Fin.ext (by dsimp only [j]; omega)
      have hidx2 : (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * i.1, by omega⟩ :=
        Fin.ext (by dsimp only [j]; omega)
      have hgt : xs ⟨2 * j.1 + 1, by omega⟩ < x := by
        rw [hidx1]; exact lt_of_lt_of_le (hη_gt hipos) hx.1
      have hlt : x < xs ⟨2 * j.1 + 2, by omega⟩ := by
        rw [hidx2]; exact hx.2
      exact hpos_mid j x ⟨hgt, hlt⟩
  exact scalar_converges_from_left hα hg hdiss hb hdb hη_lt hpos

/-- Pointwise Mittag-Leffler convergence from the right to each stable zero $x_{2i+1}$ (0-based
`xs ⟨2 * i, _⟩`) for initial data in $(x_{2i+1}, x_{2i+2})$ (with $x_{2k+2} = \infty$ for
$i = k$). -/
theorem scalar_pointwise_convergence_right {α : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g)
    (hdiss : IsDissipativeScalar g) (hnd : IsNonDegenerateZeros g)
    {k : ℕ} {xs : Fin (2 * k + 1) → ℝ}
    (hstrict : StrictMono xs) (hrange : Set.range xs = zeroSet g)
    (i : Fin (k + 1)) {η : ℝ}
    (hη_gt : xs ⟨2 * i.1, by omega⟩ < η)
    (hη_lt : ∀ h : i.1 < k, η < xs ⟨2 * i.1 + 1, by omega⟩) :
    ∃ γ > (0 : ℝ),
      (∀ t ≥ (0 : ℝ), |scalarSol α g t η - xs ⟨2 * i.1, by omega⟩| ≤
        Real.mittagLefflerOne α (-γ * t ^ α) * |η - xs ⟨2 * i.1, by omega⟩|) ∧
      Tendsto (fun t ↦ scalarSol α g t η) atTop (𝓝 (xs ⟨2 * i.1, by omega⟩)) := by
  obtain ⟨_, _, _, hneg_r, hneg_mid, _, hderiv_even, _⟩ :=
    odd_enum_props hg hdiss hnd hstrict hrange
  have hb : g (xs ⟨2 * i.1, by omega⟩) = 0 := by
    rw [← mem_zeroSet, ← hrange]; exact mem_range_self _
  have hdb : deriv g (xs ⟨2 * i.1, by omega⟩) < 0 := hderiv_even i
  have hneg : ∀ x ∈ Ioc (xs ⟨2 * i.1, by omega⟩) η, g x < 0 := by
    intro x hx
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.2) with hik | hilt
    · have hxk : xs ⟨2 * i.1, by omega⟩ = xs ⟨2 * k, by omega⟩ := by
        congr 1; exact Fin.ext (by dsimp only; omega)
      exact hneg_r x (hxk ▸ hx.1)
    · let j : Fin k := ⟨i.1, hilt⟩
      exact hneg_mid j x ⟨hx.1, lt_of_le_of_lt hx.2 (hη_lt hilt)⟩
  exact scalar_converges_from_right hα hg hdiss hb hdb hη_gt hneg

/-! ### Heteroclinic orbits and boundary divergence counterexample -/

private lemma scalar_heteroclinic_left_aux {α a b η : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g)
    (hab : a < b) (ha : g a = 0) (hb : g b = 0)
    (hda : 0 < deriv g a) (hdb : deriv g b < 0)
    (hpos : ∀ x ∈ Ioo a b, 0 < g x) (hη : η ∈ Ioo a b) :
    Tendsto (fun t ↦ scalarSolFull α g t η) atBot (𝓝 a) ∧
      Tendsto (fun t ↦ scalarSolFull α g t η) atTop (𝓝 b) := by
  have hfwd : Tendsto (fun t ↦ scalarSolFull α g t η) atTop (𝓝 b) := by
    obtain ⟨_, _, _, hlim⟩ := scalar_converges_from_left hα hg hdiss hb hdb hη.2
      (fun x hx ↦ hpos x ⟨lt_of_lt_of_le hη.1 hx.1, hx.2⟩)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (scalarSolFull_of_nonneg α g ht η).symm
  refine ⟨?_, hfwd⟩
  let f : ℝ → ℝ := fun y ↦ g (y + b)
  set a' : ℝ := a - b
  set η' : ℝ := η - b
  have ha' : a' < 0 := sub_neg.mpr hab
  have hη' : η' ∈ Ioo a' 0 := ⟨sub_lt_sub_right hη.1 b, sub_neg.mpr hη.2⟩
  have hf : ContDiff ℝ 1 f := hg.comp (contDiff_id.add contDiff_const)
  have hfdiss : IsDissipativeScalar f := isDissipativeScalar_shift hg.continuous hdiss b
  have hfa' : f a' = 0 := by simp [f, a', ha]
  have hf0 : f 0 = 0 := by simp [f, hb]
  have hda' : 0 < deriv f a' := by simpa [f, a', deriv_shift hg b a'] using hda
  have hdf0 : deriv f 0 < 0 := by simpa [f, deriv_shift hg b 0] using hdb
  have hfpos : ∀ y ∈ Ioo a' 0, 0 < f y := fun y hy ↦
    hpos (y + b) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨γ, hγ, hquad⟩ :=
    exists_quad_lower_bound_heteroclinic_left hf ha' hfa' hf0 hda' hdf0 hfpos
  have hstep2 : ∀ ζ ∈ Ioo a' 0, ∀ s ≥ (0 : ℝ),
      Real.mittagLefflerOne α (-(γ * (ζ - a')) * s ^ α) * ζ ≤ scalarSol α f s ζ := by
    intro ζ hζ s hs
    set γhat : ℝ := γ * (ζ - a')
    have hγhat : 0 < γhat := mul_pos hγ (sub_pos.mpr hζ.1)
    let y : ℝ → ℝ := fun t ↦ scalarSol α f t ζ
    have hy_sol := isCaputoVolterraSol_iff.mp (isCaputoVolterraSol_scalarSol hα hf hfdiss ζ)
    have hy_mem : ∀ r ≥ (0 : ℝ), y r ∈ Ioo a' 0 := fun r hr ↦
      (scalarSol_bijOn_Ioo_of_steady hα hf hfdiss hfa' hf0 ha'.le r hr).1 hζ
    have hy_ge : ∀ r ≥ (0 : ℝ), ζ ≤ y r := fun r hr ↦ by
      change ζ ≤ scalarSol α f r ζ
      rw [hy_sol.2 r hr]
      have hrl : 0 ≤ riemannLiouvilleIntegral α 0 (f ∘ y) r :=
        riemannLiouvilleIntegral_nonneg hα.1 fun u hu ↦ (hfpos (y u) (hy_mem u hu.1.le)).le
      linarith
    have hy_Icc : ContinuousOn y (Icc 0 s) := hy_sol.1.mono Icc_subset_Ici_self
    let h : ℝ → ℝ := fun r ↦ f (y r) + γhat * y r
    have hh_cont : ContinuousOn h (Icc 0 s) :=
      (hf.continuous.comp_continuousOn hy_Icc).add (continuousOn_const.mul hy_Icc)
    have hvoc := variation_of_constants hα hs hy_Icc hh_cont (γ := γhat) (ζ := ζ) fun t ht ↦ by
      have hfun : (fun r ↦ -γhat * y r + h r) = f ∘ y := by
        ext r; simp only [h, Function.comp_apply]; ring
      rw [hfun]
      exact hy_sol.2 t ht.1
    have hP_nn : 0 ≤ prabhakarIntegral α α (-γhat) 1 0 h s :=
      prabhakarIntegral_mittagLeffler_nonneg hα hγhat.le fun r hr ↦ by
        have hmem := hy_mem r hr.1.le
        have hge := hy_ge r hr.1.le
        have hq := hquad (y r) (Ioo_subset_Icc_self hmem)
        rw [abs_of_neg hmem.2] at hq
        have hmul : 0 ≤ γ * (y r - ζ) * (-y r) :=
          mul_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr hge)) (neg_pos.mpr hmem.2).le
        simp only [h, γhat]
        linarith
    linarith [hvoc s ⟨hs, le_rfl⟩]
  have hshift_back : ∀ t ≤ (0 : ℝ), scalarSolFull α g t η = b + scalarSolFull α f t η' := by
    intro t ht
    obtain ⟨_, hinv_f, _⟩ := scalarSol_neg_scalarSolFull hα hf hfdiss hfa' hf0 ha' hη' ht
    obtain ⟨_, _, huniq_g⟩ := scalarSol_neg_scalarSolFull hα hg hdiss ha hb hab hη ht
    have hpre : scalarSol α g (-t) (b + scalarSolFull α f t η') = η := by
      rw [scalarSol_shift (c := b) hα hg hdiss (-t) (neg_nonneg.mpr ht)]
      have harg : b + scalarSolFull α f t η' - b = scalarSolFull α f t η' := by ring
      rw [harg]
      change b + scalarSol α f (-t) (scalarSolFull α f t η') = η
      rw [hinv_f]
      dsimp only [η']
      ring
    exact (huniq_g _ hpre).symm
  have hlim_f : Tendsto (fun t ↦ scalarSolFull α f t η') atBot (𝓝 a') := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set ρ : ℝ := γ * ε
    have hρ : 0 < ρ := mul_pos hγ hε
    have hE_lim : Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-ρ * (-t) ^ α) * a')
        atBot (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-ρ * (-t) ^ α)) atBot (𝓝 0) :=
        (tendsto_mittagLefflerOne_neg_mul_rpow ⟨hα.1, hα.2.le⟩ hρ).comp tendsto_neg_atBot_atTop
      simpa only [zero_mul] using h1.mul_const a'
    have hev : ∀ᶠ t in atBot, η' < Real.mittagLefflerOne α (-ρ * (-t) ^ α) * a' :=
      hE_lim.eventually (Ioi_mem_nhds hη'.2)
    filter_upwards [hev, eventually_lt_atBot (0 : ℝ)] with t hE_gt ht_neg
    set ζt : ℝ := scalarSolFull α f t η'
    obtain ⟨hζt_mem, hζt_inv, _⟩ :=
      scalarSol_neg_scalarSolFull hα hf hfdiss hfa' hf0 ha' hη' ht_neg.le
    have hlt_eps : ζt < a' + ε := by
      by_contra hge
      push Not at hge
      have hnt_nn : 0 ≤ -t := neg_nonneg.mpr ht_neg.le
      have h2 := hstep2 ζt hζt_mem (-t) hnt_nn
      rw [hζt_inv] at h2
      have hE_pos : 0 < Real.mittagLefflerOne α (-(γ * (ζt - a')) * (-t) ^ α) := by
        rw [neg_mul]
        exact mittagLefflerOne_neg_pos hα.1 hα.2
          (mul_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr hζt_mem.1.le)) (Real.rpow_nonneg hnt_nn α))
      have h3 : Real.mittagLefflerOne α (-(γ * (ζt - a')) * (-t) ^ α) * a' ≤ η' :=
        le_trans (mul_le_mul_of_nonneg_left hζt_mem.1.le hE_pos.le) h2
      have hanti : Real.mittagLefflerOne α (-(γ * (ζt - a')) * (-t) ^ α) ≤
          Real.mittagLefflerOne α (-ρ * (-t) ^ α) := by
        rw [neg_mul, neg_mul]
        exact mittagLefflerOne_neg_antitoneOn ⟨hα.1, hα.2.le⟩
          (mul_nonneg hρ.le (Real.rpow_nonneg hnt_nn α))
          (mul_nonneg (mul_nonneg hγ.le (sub_nonneg.mpr hζt_mem.1.le))
            (Real.rpow_nonneg hnt_nn α))
          (mul_le_mul_of_nonneg_right (by dsimp only [ρ]; nlinarith) (Real.rpow_nonneg hnt_nn α))
      have h4 : Real.mittagLefflerOne α (-ρ * (-t) ^ α) * a' ≤
          Real.mittagLefflerOne α (-(γ * (ζt - a')) * (-t) ^ α) * a' :=
        mul_le_mul_of_nonpos_right hanti ha'.le
      linarith
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hζt_mem.1)]
    linarith
  have hlim_g : Tendsto (fun t ↦ b + scalarSolFull α f t η') atBot (𝓝 (b + a')) :=
    hlim_f.const_add b
  rw [show b + a' = a by dsimp only [a']; ring] at hlim_g
  refine hlim_g.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  exact (hshift_back t ht).symm

/-- Every trajectory starting in an interior positive interval $(x_{2j+2}, x_{2j+3})$ (0-based
`(xs ⟨2 * j + 1, _⟩, xs ⟨2 * j + 2, _⟩)`) is a heteroclinic orbit joining the unstable steady
state `xs ⟨2 * j + 1, _⟩` as $t \to -\infty$ to the stable steady state `xs ⟨2 * j + 2, _⟩` as
$t \to \infty$. -/
theorem scalar_heteroclinic_left {α : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g)
    (hdiss : IsDissipativeScalar g) (hnd : IsNonDegenerateZeros g)
    {k : ℕ} {xs : Fin (2 * k + 1) → ℝ}
    (hstrict : StrictMono xs) (hrange : Set.range xs = zeroSet g)
    (j : Fin k) {η : ℝ}
    (hη : η ∈ Ioo (xs ⟨2 * j.1 + 1, by omega⟩) (xs ⟨2 * j.1 + 2, by omega⟩)) :
    Tendsto (fun t ↦ scalarSolFull α g t η) atBot (𝓝 (xs ⟨2 * j.1 + 1, by omega⟩)) ∧
      Tendsto (fun t ↦ scalarSolFull α g t η) atTop (𝓝 (xs ⟨2 * j.1 + 2, by omega⟩)) := by
  obtain ⟨_, _, _, _, _, hpos_mid, hderiv_even, hderiv_odd⟩ :=
    odd_enum_props hg hdiss hnd hstrict hrange
  have ha : g (xs ⟨2 * j.1 + 1, by omega⟩) = 0 := by
    rw [← mem_zeroSet, ← hrange]; exact mem_range_self _
  have hb : g (xs ⟨2 * j.1 + 2, by omega⟩) = 0 := by
    rw [← mem_zeroSet, ← hrange]; exact mem_range_self _
  have hdb : deriv g (xs ⟨2 * j.1 + 2, by omega⟩) < 0 := by
    have hidx : (⟨2 * (j.1 + 1), by omega⟩ : Fin (2 * k + 1)) = ⟨2 * j.1 + 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simpa [hidx] using hderiv_even ⟨j.1 + 1, by omega⟩
  exact scalar_heteroclinic_left_aux hα hg hdiss
    (hstrict (Fin.mk_lt_mk.mpr (by omega))) ha hb (hderiv_odd j) hdb (hpos_mid j) hη

/-- Every trajectory starting in an interior negative interval $(x_{2j+1}, x_{2j+2})$ (0-based
`(xs ⟨2 * j, _⟩, xs ⟨2 * j + 1, _⟩)`) is a heteroclinic orbit joining the unstable steady state
`xs ⟨2 * j + 1, _⟩` as $t \to -\infty$ to the stable steady state `xs ⟨2 * j, _⟩` as
$t \to \infty$. -/
theorem scalar_heteroclinic_right {α : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g)
    (hdiss : IsDissipativeScalar g) (hnd : IsNonDegenerateZeros g)
    {k : ℕ} {xs : Fin (2 * k + 1) → ℝ}
    (hstrict : StrictMono xs) (hrange : Set.range xs = zeroSet g)
    (j : Fin k) {η : ℝ}
    (hη : η ∈ Ioo (xs ⟨2 * j.1, by omega⟩) (xs ⟨2 * j.1 + 1, by omega⟩)) :
    Tendsto (fun t ↦ scalarSolFull α g t η) atBot (𝓝 (xs ⟨2 * j.1 + 1, by omega⟩)) ∧
      Tendsto (fun t ↦ scalarSolFull α g t η) atTop (𝓝 (xs ⟨2 * j.1, by omega⟩)) := by
  obtain ⟨_, _, _, _, hneg_mid, _, hderiv_even, hderiv_odd⟩ :=
    odd_enum_props hg hdiss hnd hstrict hrange
  set u : ℝ := xs ⟨2 * j.1, by omega⟩
  set v : ℝ := xs ⟨2 * j.1 + 1, by omega⟩
  have huv : u < v := hstrict (Fin.mk_lt_mk.mpr (by omega))
  have hu : g u = 0 := by rw [← mem_zeroSet, ← hrange]; exact mem_range_self _
  have hv : g v = 0 := by rw [← mem_zeroSet, ← hrange]; exact mem_range_self _
  have hdu : deriv g u < 0 := hderiv_even ⟨j.1, by omega⟩
  have hdv : 0 < deriv g v := hderiv_odd j
  let g' : ℝ → ℝ := fun x ↦ -g (-x)
  have hg' : ContDiff ℝ 1 g' := (hg.comp contDiff_neg).neg
  have hdiss' : IsDissipativeScalar g' := isDissipativeScalar_neg hdiss
  have hu' : g' (-v) = 0 := by simp [g', hv]
  have hv' : g' (-u) = 0 := by simp [g', hu]
  have hdu' : 0 < deriv g' (-v) := by simpa [g', deriv_neg_comp_neg hg (-v)] using hdv
  have hdv' : deriv g' (-u) < 0 := by simpa [g', deriv_neg_comp_neg hg (-u)] using hdu
  have hpos' : ∀ x ∈ Ioo (-v) (-u), 0 < g' x := fun x hx ↦ by
    have := hneg_mid j (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [g']
    linarith
  have hη' : -η ∈ Ioo (-v) (-u) := ⟨by linarith [hη.2], by linarith [hη.1]⟩
  obtain ⟨hbot', htop'⟩ :=
    scalar_heteroclinic_left_aux hα hg' hdiss' (by linarith) hu' hv' hdu' hdv' hpos' hη'
  have hneg_all : ∀ t : ℝ, scalarSolFull α g t η = -scalarSolFull α g' t (-η) := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · rw [scalarSolFull_of_nonneg α g ht, scalarSolFull_of_nonneg α g' ht,
        scalarSol_neg hα hg hdiss t ht, neg_neg]
    · obtain ⟨_, hinv', _⟩ :=
        scalarSol_neg_scalarSolFull hα hg' hdiss' hu' hv' (by linarith) hη' ht.le
      obtain ⟨_, _, huniq⟩ := scalarSol_neg_scalarSolFull hα hg hdiss hu hv huv hη ht.le
      have hpre : scalarSol α g (-t) (-scalarSolFull α g' t (-η)) = η := by
        have h1 := scalarSol_neg hα hg hdiss (-t) (neg_nonneg.mpr ht.le)
          (η := -scalarSolFull α g' t (-η))
        rw [neg_neg] at h1
        linarith
      exact (huniq _ hpre).symm
  constructor
  · have h := hbot'.neg
    rw [neg_neg] at h
    exact h.congr (fun t ↦ (hneg_all t).symm)
  · have h := htop'.neg
    rw [neg_neg] at h
    exact h.congr (fun t ↦ (hneg_all t).symm)

/-- Explicit Mittag-Leffler solution formula for the linear scalar Caputo FDE
${}^C D^\alpha_{0+} x(t) = -x(t)$: $\varphi(t, \eta) = E_\alpha(-t^\alpha) \eta$ for all
$t \ge 0$ and $\eta \in \mathbb{R}$. -/
theorem scalarSol_neg_id {α : ℝ} (hα : α ∈ Ioo 0 1) {t : ℝ} (ht : 0 ≤ t) (η : ℝ) :
    scalarSol α (fun x ↦ -x) t η = Real.mittagLefflerOne α (-t ^ α) * η := by
  have hg : ContDiff ℝ 1 (fun x : ℝ ↦ -x) := contDiff_neg
  have hdiss : IsDissipativeScalar (fun x : ℝ ↦ -x) := by
    rw [isDissipativeScalar_iff]
    exact ⟨1, zero_lt_one, 1, zero_lt_one, fun x ↦ by nlinarith⟩
  have hsol := isCaputoVolterraSol_iff.mp (isCaputoVolterraSol_scalarSol hα hg hdiss η)
  have hvoc := variation_of_constants hα ht (hsol.1.mono Icc_subset_Ici_self) continuousOn_const
    (γ := 1) (ζ := η) (h := 0) fun s hs ↦ by
      have hfun : (fun r ↦ -(1 : ℝ) * scalarSol α (fun x ↦ -x) r η + (0 : ℝ → ℝ) r) =
          (fun x ↦ -x) ∘ fun r ↦ scalarSol α (fun x ↦ -x) r η := by
        ext r; simp
      rw [hfun]
      exact hsol.2 s hs.1
  have h1 := hvoc t ⟨ht, le_rfl⟩
  rw [prabhakarIntegral_zero, add_zero, neg_one_mul] at h1
  exact h1

/-- Counterexample for the boundary indices $i = 0$ and $i = k$ of the heteroclinic trajectory
claim: for the linear dissipative non-degenerate vector field $g(x) = -x$ (with $\mathcal{N}(g) =
\{0\}$), every backward extension $x_{\mathrm{back}}$ satisfying the defining inversion relation
$x(-t, x_{\mathrm{back}}(t, \eta)) = \eta$ for all $t \le 0$ is uniquely given by
$E_\alpha(-(-t)^\alpha)^{-1} \eta$ and therefore diverges to $+\infty$ for $\eta = 1 > 0$ and to
$-\infty$ for $\eta = -1 < 0$ as $t \to -\infty$, rather than converging to any steady state. -/
theorem heteroclinic_boundary_counterexample {α : ℝ} (hα : α ∈ Ioo 0 1) :
    let g : ℝ → ℝ := fun x ↦ -x
    ContDiff ℝ 1 g ∧
    IsDissipativeScalar g ∧
    IsNonDegenerateZeros g ∧
    zeroSet g = {0} ∧
    (∀ t ≤ (0 : ℝ), ∀ η : ℝ,
      ∃! ζ : ℝ, scalarSol α g (-t) ζ = η) ∧
    (∀ xBack : ℝ → ℝ → ℝ,
      (∀ t ≤ (0 : ℝ), ∀ η : ℝ, scalarSol α g (-t) (xBack t η) = η) →
        Tendsto (fun t ↦ xBack t 1) atBot atTop ∧
        (¬ ∃ L : ℝ, Tendsto (fun t ↦ xBack t 1) atBot (𝓝 L)) ∧
        Tendsto (fun t ↦ xBack t (-1)) atBot atBot ∧
        (¬ ∃ L : ℝ, Tendsto (fun t ↦ xBack t (-1)) atBot (𝓝 L))) := by
  intro g
  have hg : ContDiff ℝ 1 g := contDiff_neg
  have hdiss : IsDissipativeScalar g := by
    rw [isDissipativeScalar_iff]
    exact ⟨1, zero_lt_one, 1, zero_lt_one, fun x ↦ by dsimp only [g]; nlinarith⟩
  have hzero : zeroSet g = {0} := by
    ext x; simp [g, mem_zeroSet]
  have hnd : IsNonDegenerateZeros g := by
    rw [isNonDegenerateZeros_iff]
    intro x _
    have hderiv : deriv g x = -1 := (hasDerivAt_neg x).deriv
    rw [hderiv]
    norm_num
  have hE_pos : ∀ t ≤ (0 : ℝ), 0 < Real.mittagLefflerOne α (-(-t) ^ α) := fun t ht ↦
    mittagLefflerOne_neg_pos hα.1 hα.2 (Real.rpow_nonneg (neg_nonneg.mpr ht) α)
  have huniq : ∀ t ≤ (0 : ℝ), ∀ η : ℝ, ∃! ζ : ℝ, scalarSol α g (-t) ζ = η := by
    intro t ht η
    have hpos := hE_pos t ht
    refine ⟨(Real.mittagLefflerOne α (-(-t) ^ α))⁻¹ * η, ?_, fun ζ hζ ↦ ?_⟩
    · dsimp only [g]
      rw [scalarSol_neg_id hα (neg_nonneg.mpr ht), ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    · dsimp only [g] at hζ
      rw [scalarSol_neg_id hα (neg_nonneg.mpr ht)] at hζ
      calc ζ = (Real.mittagLefflerOne α (-(-t) ^ α))⁻¹ *
              (Real.mittagLefflerOne α (-(-t) ^ α) * ζ) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ = (Real.mittagLefflerOne α (-(-t) ^ α))⁻¹ * η := by rw [hζ]
  have hdiv_pos : Tendsto (fun t : ℝ ↦ (Real.mittagLefflerOne α (-(-t) ^ α))⁻¹) atBot atTop := by
    have hlim0 : Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-(-t) ^ α)) atBot (𝓝 0) := by
      have h1 := (tendsto_mittagLefflerOne_neg_mul_rpow ⟨hα.1, hα.2.le⟩ zero_lt_one).comp
        tendsto_neg_atBot_atTop
      refine h1.congr fun t ↦ ?_
      simp only [Function.comp_apply, neg_one_mul]
    have hlim0_pos : Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-(-t) ^ α)) atBot (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim0 ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      exact hE_pos t ht
    exact tendsto_inv_nhdsGT_zero.comp hlim0_pos
  refine ⟨hg, hdiss, hnd, hzero, huniq, fun xBack hxBack ↦ ?_⟩
  have hform : ∀ t ≤ (0 : ℝ), ∀ η : ℝ,
      xBack t η = (Real.mittagLefflerOne α (-(-t) ^ α))⁻¹ * η := by
    intro t ht η
    have hpos := hE_pos t ht
    have h1 := hxBack t ht η
    rw [scalarSol_neg_id hα (neg_nonneg.mpr ht)] at h1
    calc xBack t η = (Real.mittagLefflerOne α (-(-t) ^ α))⁻¹ *
            (Real.mittagLefflerOne α (-(-t) ^ α) * xBack t η) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ = (Real.mittagLefflerOne α (-(-t) ^ α))⁻¹ * η := by rw [h1]
  have h1_top : Tendsto (fun t ↦ xBack t 1) atBot atTop := by
    refine hdiv_pos.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    rw [hform t ht 1, mul_one]
  have hm1_bot : Tendsto (fun t ↦ xBack t (-1)) atBot atBot := by
    have hneg : Tendsto (fun t : ℝ ↦ -(Real.mittagLefflerOne α (-(-t) ^ α))⁻¹) atBot atBot :=
      tendsto_neg_atTop_atBot.comp hdiv_pos
    refine hneg.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    rw [hform t ht (-1), mul_neg_one]
  refine ⟨h1_top, ?_, hm1_bot, ?_⟩
  · rintro ⟨L, hL⟩
    have hev1 : ∀ᶠ t in atBot, L + 1 < xBack t 1 := h1_top.eventually (eventually_gt_atTop (L + 1))
    have hev2 : ∀ᶠ t in atBot, xBack t 1 < L + 1 := hL.eventually (Iio_mem_nhds (by linarith))
    rcases (hev1.and hev2).exists with ⟨t, ht1, ht2⟩
    linarith
  · rintro ⟨L, hL⟩
    have hev1 : ∀ᶠ t in atBot, xBack t (-1) < L - 1 :=
      hm1_bot.eventually (eventually_lt_atBot (L - 1))
    have hev2 : ∀ᶠ t in atBot, L - 1 < xBack t (-1) := hL.eventually (Ioi_mem_nhds (by linarith))
    rcases (hev1.and hev2).exists with ⟨t, ht1, ht2⟩
    linarith

/-! ### Main scalar attractor theorem and distance-to-$\mathcal{N}(g)$ counterexample -/

private lemma exists_interval_of_not_mem_range {k : ℕ} {xs : Fin (2 * k + 1) → ℝ}
    {η : ℝ} (hη : η ∉ Set.range xs) :
    η < xs ⟨0, by omega⟩ ∨
    xs ⟨2 * k, by omega⟩ < η ∨
    ∃ (m : ℕ) (hm : m + 1 < 2 * k + 1), η ∈ Ioo (xs ⟨m, by omega⟩) (xs ⟨m + 1, hm⟩) := by
  by_cases h0 : η < xs ⟨0, by omega⟩
  · exact Or.inl h0
  · push Not at h0
    by_cases hk : xs ⟨2 * k, by omega⟩ < η
    · exact Or.inr (Or.inl hk)
    · push Not at hk
      right; right
      have hS_ne : {j : Fin (2 * k + 1) | η < xs j}.Nonempty := by
        have hlt_k : η < xs ⟨2 * k, by omega⟩ :=
          lt_of_le_of_ne hk fun h ↦ hη ⟨⟨2 * k, by omega⟩, h.symm⟩
        exact ⟨⟨2 * k, by omega⟩, hlt_k⟩
      classical
      let S : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun j ↦ η < xs j)
      have hS : S.Nonempty := by
        rcases hS_ne with ⟨j, hj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ : Fin (2 * k + 1) := S.min' hS
      have hj₀_lt : η < xs j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hj₀_pos : 0 < j₀.1 := by
        by_contra hle
        have hzero : j₀ = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hzero] at hj₀_lt
        linarith
      refine ⟨j₀.1 - 1, by omega, ?_, ?_⟩
      · have hprev_not_mem : (⟨j₀.1 - 1, by omega⟩ : Fin (2 * k + 1)) ∉ S := fun hmem ↦ by
          have hle := Finset.min'_le S _ hmem
          have : j₀.1 ≤ j₀.1 - 1 := hle
          omega
        have hle : xs ⟨j₀.1 - 1, by omega⟩ ≤ η := by
          by_contra hlt
          push Not at hlt
          exact hprev_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        exact lt_of_le_of_ne hle fun h ↦ hη ⟨⟨j₀.1 - 1, by omega⟩, h⟩
      · have heq : (⟨j₀.1 - 1 + 1, by omega⟩ : Fin (2 * k + 1)) = j₀ :=
          Fin.ext (by dsimp only; omega)
        rwa [heq]

/-- Main attractor structure theorem for $C^1$ dissipative non-degenerate scalar Caputo FDEs of
order $\alpha \in (0, 1)$:
1. $\mathcal{A} = [\min \mathcal{N}(g), \max \mathcal{N}(g)]$ is a compact global attractor;
2. every trajectory converges to a steady state $x_0 \in \mathcal{N}(g)$, with exact algebraic rate
   $t^{-\alpha}$ whenever $\eta \notin \mathcal{N}(g)$;
3. every trajectory between two successive zeros $u < v$ of $g$ is a heteroclinic orbit joining
   $u$ and $v$. -/
theorem mainTheorem1 {α : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g)
    (hdiss : IsDissipativeScalar g) (hnd : IsNonDegenerateZeros g) :
    let A := Icc (sInf (zeroSet g)) (sSup (zeroSet g))
    Dynamics.Semigroup.IsCompactGlobalAttractor (scalarSol α g) A ∧
    (∀ η : ℝ, ∃ x₀ ∈ zeroSet g,
      Tendsto (fun t ↦ scalarSol α g t η) atTop (𝓝 x₀) ∧
      (η ∉ zeroSet g → HasAlgebraicRate α (fun t ↦ scalarSol α g t η) x₀)) ∧
    (∀ u ∈ zeroSet g, ∀ v ∈ zeroSet g, u < v → (∀ w ∈ Ioo u v, w ∉ zeroSet g) →
      ∀ η ∈ Ioo u v,
        (Tendsto (fun t ↦ scalarSolFull α g t η) atBot (𝓝 u) ∧
          Tendsto (fun t ↦ scalarSolFull α g t η) atTop (𝓝 v)) ∨
        (Tendsto (fun t ↦ scalarSolFull α g t η) atBot (𝓝 v) ∧
          Tendsto (fun t ↦ scalarSolFull α g t η) atTop (𝓝 u))) := by
  intro A
  obtain ⟨k, xs, hstrict, hrange, hx0, hxk, _, _, _, _, _, _⟩ :=
    exists_odd_enum_zeroSet hg hdiss hnd
  have hx₁_zero : g (sInf (zeroSet g)) = 0 := by
    rw [← hx0, ← mem_zeroSet, ← hrange]; exact mem_range_self _
  have hx₂_zero : g (sSup (zeroSet g)) = 0 := by
    rw [← hxk, ← mem_zeroSet, ← hrange]; exact mem_range_self _
  have hx₁_le_x₂ : sInf (zeroSet g) ≤ sSup (zeroSet g) := by
    rw [← hx0, ← hxk]
    exact hstrict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  refine ⟨?_, ?_, ?_⟩
  · rw [Dynamics.Semigroup.isCompactGlobalAttractor_iff]
    refine ⟨isCompact_Icc, ?_, fun B hB ↦ (scalar_proposition hα hg hdiss hnd hB).2.2⟩
    rw [Dynamics.Semigroup.isStrictlyInvariant_iff]
    intro t ht
    exact (scalarSol_bijOn_Icc_of_steady hα hg hdiss hx₁_zero hx₂_zero hx₁_le_x₂ t ht).image_eq
  · intro η
    by_cases hη : η ∈ zeroSet g
    · refine ⟨η, hη, ?_, fun hnot ↦ absurd hη hnot⟩
      refine (tendsto_const_nhds (x := η)).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (scalarSol_of_zero hα hg hdiss (mem_zeroSet.mp hη) t ht).symm
    · have hnot_range : η ∉ Set.range xs := by rwa [hrange]
      have hconv : ∃ x₀ ∈ zeroSet g, ∃ γ > (0 : ℝ),
          (∀ t ≥ (0 : ℝ), |scalarSol α g t η - x₀| ≤
            Real.mittagLefflerOne α (-γ * t ^ α) * |η - x₀|) ∧
          Tendsto (fun t ↦ scalarSol α g t η) atTop (𝓝 x₀) := by
        rcases exists_interval_of_not_mem_range hnot_range with
          hleft | hright | ⟨m, hm, hmid⟩
        · obtain ⟨γ, hγ, hbd, hlim⟩ := scalar_pointwise_convergence_left hα hg hdiss hnd
            hstrict hrange ⟨0, Nat.zero_lt_succ k⟩ hleft (fun h ↦ absurd h (lt_irrefl 0))
          exact ⟨xs ⟨0, by omega⟩, hrange ▸ mem_range_self _, γ, hγ, hbd, hlim⟩
        · obtain ⟨γ, hγ, hbd, hlim⟩ := scalar_pointwise_convergence_right hα hg hdiss hnd
            hstrict hrange ⟨k, Nat.lt_succ_self k⟩ hright (fun h ↦ absurd h (lt_irrefl k))
          exact ⟨xs ⟨2 * k, by omega⟩, hrange ▸ mem_range_self _, γ, hγ, hbd, hlim⟩
        · rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · have hjk : j < k := by omega
            have hidx : (⟨2 * j, by omega⟩ : Fin (2 * k + 1)) = ⟨j + j, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hidx1 : (⟨2 * j + 1, by omega⟩ : Fin (2 * k + 1)) = ⟨j + j + 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            obtain ⟨γ, hγ, hbd, hlim⟩ := scalar_pointwise_convergence_right hα hg hdiss hnd
              hstrict hrange ⟨j, by omega⟩ (hidx ▸ hmid.1) (fun _ ↦ hidx1 ▸ hmid.2)
            exact ⟨xs ⟨2 * j, by omega⟩, hrange ▸ mem_range_self _, γ, hγ, hbd, hlim⟩
          · have hjk : j < k := by omega
            have hidx1 : (⟨2 * (j + 1) - 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * j + 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hidx2 : (⟨2 * (j + 1), by omega⟩ : Fin (2 * k + 1)) = ⟨2 * j + 1 + 1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            obtain ⟨γ, hγ, hbd, hlim⟩ := scalar_pointwise_convergence_left hα hg hdiss hnd
              hstrict hrange ⟨j + 1, by omega⟩ (hidx2 ▸ hmid.2) (fun _ ↦ hidx1 ▸ hmid.1)
            exact ⟨xs ⟨2 * (j + 1), by omega⟩, hrange ▸ mem_range_self _, γ, hγ, hbd, hlim⟩
      obtain ⟨x₀, hx₀, γ, hγ, hhi, hlim⟩ := hconv
      refine ⟨x₀, hx₀, hlim, fun _ ↦ ?_⟩
      obtain ⟨L, hL, hlo⟩ := scalarSol_lower_bound_steady hα hg hdiss (mem_zeroSet.mp hx₀) (η := η)
      have hne : η ≠ x₀ := fun h ↦ hη (h ▸ hx₀)
      have hd_pos : 0 < |η - x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      exact hasAlgebraicRate_of_mittagLeffler_bounds hα.1 hα.2 hγ hL hd_pos hd_pos
        (fun t ht ↦ by simpa only [Real.dist_eq] using hlo t ht)
        (fun t ht ↦ by simpa only [Real.dist_eq] using hhi t ht)
  · intro u hu v hv huv hno η hη
    rw [← hrange] at hu hv
    rcases hu with ⟨a, rfl⟩
    rcases hv with ⟨b, rfl⟩
    have hab : a.1 < b.1 := (hstrict.lt_iff_lt).mp huv
    have hsucc : b.1 = a.1 + 1 := by
      by_contra hne
      have hlt : a.1 + 1 < b.1 := by omega
      have hmid : xs ⟨a.1 + 1, by omega⟩ ∈ Ioo (xs a) (xs b) :=
        ⟨hstrict (Fin.mk_lt_mk.mpr (by omega)), hstrict (Fin.mk_lt_mk.mpr hlt)⟩
      exact hno _ hmid (hrange ▸ mem_range_self _)
    rcases Nat.even_or_odd a.1 with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hjk : j < k := by omega
      have ha_eq : a = ⟨2 * j, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hb_eq : b = ⟨2 * j + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hη' : η ∈ Ioo (xs ⟨2 * j, by omega⟩) (xs ⟨2 * j + 1, by omega⟩) := by
        simpa only [← ha_eq, ← hb_eq] using hη
      have hres := scalar_heteroclinic_right hα hg hdiss hnd hstrict hrange ⟨j, hjk⟩ hη'
      simpa only [← ha_eq, ← hb_eq] using Or.inr hres
    · have hjk : j < k := by omega
      have ha_eq : a = ⟨2 * j + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hb_eq : b = ⟨2 * j + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hη' : η ∈ Ioo (xs ⟨2 * j + 1, by omega⟩) (xs ⟨2 * j + 2, by omega⟩) := by
        simpa only [← ha_eq, ← hb_eq] using hη
      have hres := scalar_heteroclinic_left hα hg hdiss hnd hstrict hrange ⟨j, hjk⟩ hη'
      simpa only [← ha_eq, ← hb_eq] using Or.inl hres

private lemma cubic_basic_props :
    let g : ℝ → ℝ := fun x ↦ x - x ^ 3
    ContDiff ℝ 1 g ∧
    IsDissipativeScalar g ∧
    IsNonDegenerateZeros g ∧
    zeroSet g = {-1, 0, 1} := by
  intro g
  have hg : ContDiff ℝ 1 g := contDiff_id.sub (contDiff_id.pow 3)
  have hdiss : IsDissipativeScalar g := by
    rw [isDissipativeScalar_iff]
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x ↦ ?_⟩
    dsimp only [g]
    nlinarith [sq_nonneg (x ^ 2 - 1)]
  have hzero : zeroSet g = {-1, 0, 1} := by
    ext x
    simp only [mem_zeroSet, g, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro h
      have hfac : x * (x - 1) * (x + 1) = 0 := by
        linarith [show x * (x - 1) * (x + 1) = x ^ 3 - x by ring]
      rcases mul_eq_zero.mp hfac with hx1 | hx2
      · rcases mul_eq_zero.mp hx1 with rfl | h1
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by linarith))
      · exact Or.inl (by linarith)
    · rintro (rfl | rfl | rfl) <;> norm_num
  have hderiv : ∀ x : ℝ, deriv g x = 1 - 3 * x ^ 2 := fun x ↦ by
    have h1 := ((hasDerivAt_id x).sub (hasDerivAt_pow 3 x)).deriv
    exact h1.trans (by norm_num)
  have hnd : IsNonDegenerateZeros g := by
    rw [isNonDegenerateZeros_iff, hzero]
    rintro x (rfl | rfl | rfl) <;> rw [hderiv] <;> norm_num
  exact ⟨hg, hdiss, hnd, hzero⟩

/-- Counterexample refuting the pointwise distance-to-$\mathcal{N}(g)$ Mittag-Leffler upper bound:
for $g(x) = x - x^3$ (with $\mathcal{N}(g) = \{-1, 0, 1\}$) and $\eta = 1/4$, the trajectory
converges to $1$ and crosses $1/2$ at some $t_0 > 0$, where $\mathrm{dist}(1/2, \mathcal{N}(g)) =
1/2 > 1/4 \ge E_\alpha(-\gamma t_0^\alpha)\,\mathrm{dist}(1/4, \mathcal{N}(g))$ for every
$\gamma > 0$. -/
theorem estimate1_counterexample {α : ℝ} (hα : α ∈ Ioo 0 1) :
    let g : ℝ → ℝ := fun x ↦ x - x ^ 3
    ContDiff ℝ 1 g ∧
    IsDissipativeScalar g ∧
    IsNonDegenerateZeros g ∧
    zeroSet g = {-1, 0, 1} ∧
    ¬ ∃ γ > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      Metric.infDist (scalarSol α g t (1 / 4)) (zeroSet g) ≤
        Real.mittagLefflerOne α (-γ * t ^ α) * Metric.infDist (1 / 4) (zeroSet g) := by
  intro g
  obtain ⟨hg, hdiss, hnd, hzero⟩ := cubic_basic_props
  refine ⟨hg, hdiss, hnd, hzero, ?_⟩
  have hg1 : g 1 = 0 := by simp [g]
  have hd1 : deriv g 1 < 0 := by
    have h1 : HasDerivAt g (1 - (3 : ℕ) * (1 : ℝ) ^ 2) 1 :=
      (hasDerivAt_id 1).sub (hasDerivAt_pow 3 1)
    rw [h1.deriv]; norm_num
  have hpos : ∀ x ∈ Ico (1 / 4 : ℝ) 1, 0 < g x := fun x hx ↦ by
    dsimp only [g]
    have h1 : 0 < x := by linarith [hx.1]
    have h2 : 0 < 1 - x ^ 2 := by nlinarith [hx.2]
    nlinarith
  obtain ⟨_, _, _, hlim⟩ := scalar_converges_from_left hα hg hdiss hg1 hd1 (by norm_num) hpos
  have hev : ∀ᶠ t in atTop, (1 / 2 : ℝ) < scalarSol α g t (1 / 4) :=
    hlim.eventually (Ioi_mem_nhds (by norm_num))
  rcases (hev.and (eventually_ge_atTop (0 : ℝ))).exists with ⟨T, hT_val, hT_nn⟩
  have hcont : ContinuousOn (fun t ↦ scalarSol α g t (1 / 4)) (Icc 0 T) :=
    (isCaputoVolterraSol_iff.mp (isCaputoVolterraSol_scalarSol hα hg hdiss (1 / 4))).1.mono
      Icc_subset_Ici_self
  have hmem : (1 / 2 : ℝ) ∈ Icc (scalarSol α g 0 (1 / 4)) (scalarSol α g T (1 / 4)) := by
    rw [scalarSol_zero]
    exact ⟨by norm_num, hT_val.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hT_nn hcont hmem
  have hd_quarter : Metric.infDist (1 / 4 : ℝ) (zeroSet g) ≤ 1 / 4 := by
    have h0 : (0 : ℝ) ∈ zeroSet g := by rw [hzero]; simp
    have h := Metric.infDist_le_dist_of_mem (x := (1 / 4 : ℝ)) h0
    rw [Real.dist_eq, sub_zero, abs_of_pos (by norm_num)] at h
    exact h
  have hd_half : (1 / 2 : ℝ) ≤ Metric.infDist (1 / 2 : ℝ) (zeroSet g) := by
    have hne : (zeroSet g).Nonempty := ⟨0, by rw [hzero]; simp⟩
    refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    rw [hzero] at hy
    rcases hy with rfl | rfl | rfl <;> rw [Real.dist_eq] <;> norm_num
  rintro ⟨γ, hγ, hbd⟩
  have h1 := hbd t₀ ht₀_mem.1
  dsimp only at ht₀_eq
  rw [ht₀_eq] at h1
  have hE_le : Real.mittagLefflerOne α (-γ * t₀ ^ α) ≤ 1 := by
    have hanti := mittagLefflerOne_neg_antitoneOn ⟨hα.1, hα.2.le⟩ le_rfl
      (mul_nonneg hγ.le (Real.rpow_nonneg ht₀_mem.1 α))
      (mul_nonneg hγ.le (Real.rpow_nonneg ht₀_mem.1 α))
    simpa only [neg_zero, Real.mittagLefflerOne_zero, neg_mul] using hanti
  have hE_nn : 0 ≤ Real.mittagLefflerOne α (-γ * t₀ ^ α) := by
    rw [neg_mul]
    exact (mittagLefflerOne_neg_pos hα.1 hα.2
      (mul_nonneg hγ.le (Real.rpow_nonneg ht₀_mem.1 α))).le
  have h2 : Real.mittagLefflerOne α (-γ * t₀ ^ α) * Metric.infDist (1 / 4) (zeroSet g) ≤ 1 / 4 :=
    calc Real.mittagLefflerOne α (-γ * t₀ ^ α) * Metric.infDist (1 / 4) (zeroSet g)
        ≤ 1 * (1 / 4) := mul_le_mul hE_le hd_quarter Metric.infDist_nonneg zero_le_one
      _ = 1 / 4 := one_mul _
  linarith

/-! ### Worked linear and cubic scalar examples -/

/-- Linear scalar Caputo FDE $g(x) = -x$: satisfies $C^1$ regularity, dissipativity, and
non-degeneracy, has zero set $\{0\}$, compact global attractor $\{0\}$, and explicit solution
$\varphi(t, \eta) = E_\alpha(-t^\alpha) \eta$ for all $t \ge 0$. -/
theorem example27_linear {α : ℝ} (hα : α ∈ Ioo 0 1) :
    let g : ℝ → ℝ := fun x ↦ -x
    ContDiff ℝ 1 g ∧
    IsDissipativeScalar g ∧
    IsNonDegenerateZeros g ∧
    zeroSet g = {0} ∧
    Dynamics.Semigroup.IsCompactGlobalAttractor (scalarSol α g) {0} ∧
    (∀ t ≥ (0 : ℝ), ∀ η : ℝ, scalarSol α g t η = Real.mittagLefflerOne α (-t ^ α) * η) := by
  intro g
  obtain ⟨hg, hdiss, hnd, hzero, _, _⟩ := heteroclinic_boundary_counterexample hα
  have hmain := (mainTheorem1 hα hg hdiss hnd).1
  rw [hzero, csInf_singleton, csSup_singleton, Icc_self] at hmain
  exact ⟨hg, hdiss, hnd, hzero, hmain, fun t ht η ↦ scalarSol_neg_id hα ht η⟩

/-- Cubic scalar Caputo FDE $g(x) = x - x^3$: satisfies $C^1$ regularity, dissipativity, and
non-degeneracy, has zero set $\{-1, 0, 1\}$, compact global attractor $[-1, 1]$, and heteroclinic
orbits on $(-1, 0)$ (joining $0$ at $-\infty$ to $-1$ at $+\infty$) and on $(0, 1)$ (joining $0$ at
$-\infty$ to $1$ at $+\infty$). -/
theorem example27_cubic {α : ℝ} (hα : α ∈ Ioo 0 1) :
    let g : ℝ → ℝ := fun x ↦ x - x ^ 3
    ContDiff ℝ 1 g ∧
    IsDissipativeScalar g ∧
    IsNonDegenerateZeros g ∧
    zeroSet g = {-1, 0, 1} ∧
    Dynamics.Semigroup.IsCompactGlobalAttractor (scalarSol α g) (Icc (-1) 1) ∧
    (∀ η ∈ Ioo (-1 : ℝ) 0,
      Tendsto (fun t ↦ scalarSolFull α g t η) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ scalarSolFull α g t η) atTop (𝓝 (-1))) ∧
    (∀ η ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun t ↦ scalarSolFull α g t η) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ scalarSolFull α g t η) atTop (𝓝 1)) := by
  intro g
  obtain ⟨hg, hdiss, hnd, hzero⟩ := cubic_basic_props
  have hinf : sInf (zeroSet g) = -1 := by
    rw [hzero]
    refine IsLeast.csInf_eq ⟨by simp, ?_⟩
    rintro x (rfl | rfl | rfl) <;> norm_num
  have hsup : sSup (zeroSet g) = 1 := by
    rw [hzero]
    refine IsGreatest.csSup_eq ⟨by simp, ?_⟩
    rintro x (rfl | rfl | rfl) <;> norm_num
  have hmain := (mainTheorem1 hα hg hdiss hnd).1
  rw [hinf, hsup] at hmain
  let xs : Fin (2 * 1 + 1) → ℝ := ![-1, 0, 1]
  have hstrict : StrictMono xs := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [xs]
  have hrange : Set.range xs = zeroSet g := by
    rw [hzero]
    ext x
    simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [xs]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  refine ⟨hg, hdiss, hnd, hzero, hmain, fun η hη ↦ ?_, fun η hη ↦ ?_⟩
  · simpa [xs] using scalar_heteroclinic_right hα hg hdiss hnd hstrict hrange ⟨0, zero_lt_one⟩
      (by simpa [xs] using hη)
  · simpa [xs] using scalar_heteroclinic_left hα hg hdiss hnd hstrict hrange ⟨0, zero_lt_one⟩
      (by simpa [xs] using hη)

end Papers.arxiv_2108_11715
