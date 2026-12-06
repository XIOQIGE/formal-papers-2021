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

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Global Attractors and Convergence Rates for Product-Triangular Caputo FDEs

This module establishes global well-posedness, strict invariance, uniform attraction, the compact
global attractor characterization, and exact $t^{-\alpha}$ pointwise convergence rates for Caputo
fractional differential equations with $C^1$ dissipative non-degenerate product-triangular vector
fields in $\mathbb{R}^d$, together with the erratum disproof and repaired analysis of the
two-dimensional example.

## Source correspondence

- Section 3 (`AttractorFDE_Revision.tex:529-564`):
  inductive global well-posedness (`isCaputoVolterraSol_triangular_iff`,
  `existsUnique_triangular_sol`, `triangularSol`, `isCaputoVolterraSol_triangularSol`,
  `triangularSol_unique`, `triangularSol_zero`), uniform non-autonomous scalar attraction and
  convergence rate lemmas (`nonAutonomous_attracts_attractor_bound`,
  `nonAutonomous_pointwise_convergence_rate`), attractor box `triangularAttractor`, strict
  invariance (`triangularSol_strictlyInvariant`), uniform attraction of bounded sets
  (`triangularSol_uniformlyAttracts`), and Theorem 3.1 (``, `mainTheorem2`).
- Section 3, Example 3.2 (`AttractorFDE_Revision.tex:567-584`, Figure 2):
  disproof of dissipativity for the literal display equation (`example32LiteralVec`,
  `example32_literal_not_dissipative`, `example32_literal_zeroSet_fst`) and full verification of
  the repaired Figure 2 system (`example32Vec`, `example32H`, `example32F`, `example32_repaired`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2108_11715

open MeasureTheory Set Filter Topology Bornology Metric

/-! ### Part 1: Coordinate Evaluation and Inductive Global Well-Posedness -/

private lemma riemannLiouvilleIntegral_apply_coord {d : ℕ} {α t : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin d)} (hα : 0 < α)
    (hφ : ContinuousOn φ (Icc 0 t)) (i : Fin d) :
    (riemannLiouvilleIntegral α 0 φ t) i =
      riemannLiouvilleIntegral α 0 (fun s ↦ φ s i) t := by
  have hint := riemannLiouvilleIntegrable_iff.mp (hφ.riemannLiouvilleIntegrable hα)
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  change (EuclideanSpace.proj i) (∫ s in Ioo 0 t,
      ((t - s) ^ (α - 1) / Real.Gamma α) • φ s) = _
  rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [map_smul, smul_eq_mul]
  rfl

/-- Characterization of Caputo Volterra solutions of a continuous product-triangular system in
terms of coordinatewise non-autonomous scalar Caputo equations with sign-normalized factors. -/
theorem isCaputoVolterraSol_triangular_iff {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    {η : EuclideanSpace ℝ (Fin d)} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hα : 0 < α) (hg : Continuous g) (htri : IsProductTriangular g h f) :
    IsCaputoVolterraSol α g η x ↔
      ∀ i : Fin d, IsNonAutonomousCaputoSol α
        (fun s u ↦ normH h i (fun j ↦ x s ⟨j.1, j.2.trans i.2⟩) * normF h f i u)
        (η i) (fun t ↦ x t i) := by
  have htri' := isProductTriangular_iff.mp (isProductTriangular_norm htri)
  rw [isCaputoVolterraSol_iff]
  simp only [isNonAutonomousCaputoSol_iff]
  have hcont_iff : ContinuousOn x (Ici 0) ↔ ∀ i : Fin d, ContinuousOn (fun t ↦ x t i) (Ici 0) :=
    ⟨fun hx i ↦ (EuclideanSpace.proj i).continuous.comp_continuousOn hx, fun hcoords ↦
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr hcoords)).congr fun _ _ ↦ by ext i; rfl⟩
  constructor
  · rintro ⟨hx_cont, hx_eq⟩ i
    refine ⟨hcont_iff.mp hx_cont i, fun t ht ↦ ?_⟩
    have hgx_cont : ContinuousOn (g ∘ x) (Icc 0 t) :=
      hg.comp_continuousOn (hx_cont.mono Icc_subset_Ici_self)
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hx_eq t ht)
    simp only [PiLp.add_apply] at hcoord
    rw [hcoord, riemannLiouvilleIntegral_apply_coord hα hgx_cont i]
    exact congr_arg (η i + ·) (riemannLiouvilleIntegral_congr fun s _ ↦ htri' (x s) i)
  · intro hall
    have hx_cont : ContinuousOn x (Ici 0) := hcont_iff.mpr fun i ↦ (hall i).1
    refine ⟨hx_cont, fun t ht ↦ ?_⟩
    have hgx_cont : ContinuousOn (g ∘ x) (Icc 0 t) :=
      hg.comp_continuousOn (hx_cont.mono Icc_subset_Ici_self)
    ext i
    simp only [PiLp.add_apply]
    rw [riemannLiouvilleIntegral_apply_coord hα hgx_cont i, (hall i).2 t ht]
    exact congr_arg (η i + ·) (riemannLiouvilleIntegral_congr fun s _ ↦ (htri' (x s) i).symm)

private lemma exists_triangular_prefix_sol {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f)
    (hdiss : IsDissipativeVec g) (η : EuclideanSpace ℝ (Fin d)) :
    ∀ k (hk : k ≤ d), ∃ xs : (i : Fin k) → ℝ → ℝ,
      ∀ i : Fin k, IsNonAutonomousCaputoSol α
        (fun s u ↦ normH h ⟨i.1, lt_of_lt_of_le i.2 hk⟩
          (fun j ↦ xs ⟨j.1, lt_trans j.2 i.2⟩ s) *
          normF h f ⟨i.1, lt_of_lt_of_le i.2 hk⟩ u)
        (η ⟨i.1, lt_of_lt_of_le i.2 hk⟩) (xs i) := by
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨xs, hxs⟩ := ih (Nat.le_of_succ_le hk)
    let i₀ : Fin d := ⟨k, hk⟩
    let c : ℝ → ℝ := fun s ↦ normH h i₀ (fun j : Fin k ↦ xs j s)
    have hc_cont : ContinuousOn c (Ici 0) :=
      (normH_contDiff hg htri hdiss i₀).continuous.comp_continuousOn
        (continuousOn_pi.mpr fun j ↦ (isNonAutonomousCaputoSol_iff.mp (hxs j)).1)
    obtain ⟨xk, hxk, _⟩ := existsUnique_nonAutonomous_dissipative hα
      (normF_contDiff hg htri hdiss i₀) (isDissipativeScalar_normF hg htri hdiss i₀)
      hc_cont (fun s _ ↦ (normH_pos hg htri hdiss i₀ _).le) (η := η i₀)
    let xs' : Fin (k + 1) → ℝ → ℝ := fun i ↦ if hlt : i.1 < k then xs ⟨i.1, hlt⟩ else xk
    refine ⟨xs', fun i ↦ ?_⟩
    by_cases hlt : i.1 < k
    · simp only [xs', hlt, ↓reduceDIte]
      have hfun : (fun s u ↦ normH h ⟨i.1, lt_of_lt_of_le i.2 hk⟩
          (fun j ↦ (if hj : j.1 < k then xs ⟨j.1, hj⟩ else xk) s) *
          normF h f ⟨i.1, lt_of_lt_of_le i.2 hk⟩ u) =
        (fun s u ↦ normH h ⟨i.1, lt_of_lt_of_le hlt (Nat.le_of_succ_le hk)⟩
          (fun j ↦ xs ⟨j.1, lt_trans j.2 hlt⟩ s) *
          normF h f ⟨i.1, lt_of_lt_of_le hlt (Nat.le_of_succ_le hk)⟩ u) := by
        ext s u; congr 2; ext j; simp [lt_trans j.2 hlt]
      rw [hfun]; exact hxs ⟨i.1, hlt⟩
    · have hik : i.1 = k := by omega
      have hidx : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin d) = i₀ := Fin.ext hik
      simp only [xs', hlt, ↓reduceDIte]
      have hfun : (fun s u ↦ normH h ⟨i.1, lt_of_lt_of_le i.2 hk⟩
          (fun j ↦ (if hj : j.1 < k then xs ⟨j.1, hj⟩ else xk) s) *
          normF h f ⟨i.1, lt_of_lt_of_le i.2 hk⟩ u) =
        (fun s u ↦ c s * normF h f i₀ u) := by
        ext s u; rw [hidx]; congr 2; ext j
        have hjlt : j.1 < k := j.2
        simp [hjlt]
      rw [hfun, hidx]; exact hxk

/-- Global existence and uniqueness on $[0, \infty)$ for a $C^1$ dissipative product-triangular
Caputo fractional differential equation. -/
theorem existsUnique_triangular_sol {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f)
    (hdiss : IsDissipativeVec g) (η : EuclideanSpace ℝ (Fin d)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin d), IsCaputoVolterraSol α g η x ∧
      ∀ y, IsCaputoVolterraSol α g η y → ∀ t ≥ (0 : ℝ), y t = x t := by
  obtain ⟨xs, hxs⟩ := exists_triangular_prefix_sol hα hg htri hdiss η d le_rfl
  let x : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ xs i t)
  have hx_sol : IsCaputoVolterraSol α g η x :=
    (isCaputoVolterraSol_triangular_iff hα.1 hg.continuous htri).mpr fun i ↦ hxs i
  refine ⟨x, hx_sol, fun y hy ↦ ?_⟩
  have hx_coord := (isCaputoVolterraSol_triangular_iff hα.1 hg.continuous htri).mp hx_sol
  have hy_coord := (isCaputoVolterraSol_triangular_iff hα.1 hg.continuous htri).mp hy
  have hcoord_eq : ∀ k (hk : k < d), ∀ t ≥ (0 : ℝ), y t ⟨k, hk⟩ = x t ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i : Fin d := ⟨k, hk⟩
      let cx : ℝ → ℝ := fun s ↦ normH h i (fun j ↦ x s ⟨j.1, j.2.trans i.2⟩)
      have hcx_cont : ContinuousOn cx (Ici 0) :=
        (normH_contDiff hg htri hdiss i).continuous.comp_continuousOn
          (continuousOn_pi.mpr fun j ↦
            (isNonAutonomousCaputoSol_iff.mp (hx_coord ⟨j.1, j.2.trans i.2⟩)).1)
      have hy_same : IsNonAutonomousCaputoSol α (fun s u ↦ cx s * normF h f i u)
          (η i) (fun t ↦ y t i) := by
        rw [isNonAutonomousCaputoSol_iff]
        have hyi := isNonAutonomousCaputoSol_iff.mp (hy_coord i)
        refine ⟨hyi.1, fun t ht ↦ ?_⟩
        rw [hyi.2 t ht]
        refine congr_arg (η i + ·) (riemannLiouvilleIntegral_congr fun s hs ↦ ?_)
        congr 2; ext j; exact ih j.1 j.2 (j.2.trans hk) s hs.1.le
      obtain ⟨_, _, hz_uniq⟩ := existsUnique_nonAutonomous_dissipative hα
        (normF_contDiff hg htri hdiss i) (isDissipativeScalar_normF hg htri hdiss i)
        hcx_cont (fun s _ ↦ (normH_pos hg htri hdiss i _).le) (η := η i)
      exact fun t ht ↦ (hz_uniq _ hy_same t ht).trans (hz_uniq _ (hx_coord i) t ht).symm
  exact fun t ht ↦ by ext i; exact hcoord_eq i.1 i.2 t ht

private lemma exists_triangular_sol_of_cond {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (H : α ∈ Ioo 0 1 ∧ ∃ h f, ContDiff ℝ 1 g ∧ IsProductTriangular g h f ∧ IsDissipativeVec g)
    (η : EuclideanSpace ℝ (Fin d)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin d), IsCaputoVolterraSol α g η x := by
  rcases H.2 with ⟨h, f, hg, htri, hdiss⟩
  obtain ⟨x, hx, _⟩ := existsUnique_triangular_sol H.1 hg htri hdiss η
  exact ⟨x, hx⟩

/-- Solution operator $(t, \eta) \mapsto \varphi(t, \eta)$ for a $C^1$ dissipative
product-triangular Caputo fractional differential equation in $\mathbb{R}^d$. Outside the
well-posedness domain it defaults to $\eta$. -/
noncomputable def triangularSol {d : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (η : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  @dite _
    (α ∈ Ioo 0 1 ∧ ∃ h f, ContDiff ℝ 1 g ∧ IsProductTriangular g h f ∧ IsDissipativeVec g)
    (Classical.propDecidable _)
    (fun H ↦ (exists_triangular_sol_of_cond H η).choose t)
    (fun _ ↦ η)

/-- For $\alpha \in (0, 1)$ and a $C^1$ dissipative product-triangular vector field $g$,
`fun t ↦ triangularSol α g t η` is a global Caputo Volterra solution with initial value $\eta$. -/
theorem isCaputoVolterraSol_triangularSol {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f)
    (hdiss : IsDissipativeVec g) (η : EuclideanSpace ℝ (Fin d)) :
    IsCaputoVolterraSol α g η (fun t ↦ triangularSol α g t η) := by
  have H : α ∈ Ioo 0 1 ∧ ∃ h' f', ContDiff ℝ 1 g ∧ IsProductTriangular g h' f' ∧
      IsDissipativeVec g := ⟨hα, h, f, hg, htri, hdiss⟩
  have hfn : (fun t ↦ triangularSol α g t η) = (exists_triangular_sol_of_cond H η).choose := by
    ext t; simp only [triangularSol]; split_ifs; rfl
  rw [hfn]
  exact (exists_triangular_sol_of_cond H η).choose_spec

/-- Uniqueness of solutions for a $C^1$ dissipative product-triangular Caputo system: every
Caputo Volterra solution agrees with `triangularSol α g · η` on $[0, \infty)$. -/
theorem triangularSol_unique {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    {η : EuclideanSpace ℝ (Fin d)} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f)
    (hdiss : IsDissipativeVec g) (hx : IsCaputoVolterraSol α g η x) :
    ∀ t ≥ (0 : ℝ), x t = triangularSol α g t η := by
  obtain ⟨_, _, hz_uniq⟩ := existsUnique_triangular_sol hα hg htri hdiss η
  have hsol := isCaputoVolterraSol_triangularSol hα hg htri hdiss η
  exact fun t ht ↦ (hz_uniq x hx t ht).trans (hz_uniq _ hsol t ht).symm

/-- Initial condition `triangularSol α g 0 η = η`. -/
@[simp]
theorem triangularSol_zero {d : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : EuclideanSpace ℝ (Fin d)) :
    triangularSol α g 0 η = η := by
  simp only [triangularSol]
  split_ifs with H
  · exact (exists_triangular_sol_of_cond H η).choose_spec.at_zero
  · rfl

/-! ### Part 2: Non-Autonomous Scalar Attraction and Convergence Rate Lemmas -/

private lemma mittagLefflerOne_neg_rpow_nonneg {α γ t : ℝ}
    (hα : α ∈ Ioo 0 1) (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    0 ≤ Real.mittagLefflerOne α (-γ * t ^ α) := by
  rw [neg_mul]
  exact (mittagLefflerOne_neg_pos hα.1 hα.2 (mul_nonneg hγ (Real.rpow_nonneg ht α))).le

private lemma mittagLefflerOne_neg_rpow_mono {α γ₁ γ₂ t : ℝ}
    (hα : α ∈ Ioo 0 1) (hγ₁ : 0 ≤ γ₁) (hle : γ₁ ≤ γ₂) (ht : 0 ≤ t) :
    Real.mittagLefflerOne α (-γ₂ * t ^ α) ≤ Real.mittagLefflerOne α (-γ₁ * t ^ α) := by
  have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht α
  refine mittagLefflerOne_monoOn_Iic ⟨hα.1, hα.2.le⟩
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγ₁.trans hle)) htα)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ₁) htα) ?_
  nlinarith

private lemma infDist_Icc_of_le_left {a b u : ℝ} (hab : a ≤ b) (hu : u ≤ a) :
    Metric.infDist u (Icc a b) = a - u := by
  have hmem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem hmem).trans_eq
      (by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; ring)
  · rw [Metric.le_infDist ⟨a, hmem⟩]
    intro v hv; rw [Real.dist_eq, abs_of_nonpos (by linarith [hv.1])]; linarith [hv.1]

private lemma infDist_Icc_of_right_le {a b u : ℝ} (hab : a ≤ b) (hu : b ≤ u) :
    Metric.infDist u (Icc a b) = u - b := by
  have hmem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem hmem).trans_eq
      (by rw [Real.dist_eq, abs_of_nonneg (by linarith)])
  · rw [Metric.le_infDist ⟨b, hmem⟩]
    intro v hv; rw [Real.dist_eq, abs_of_nonneg (by linarith [hv.2])]; linarith [hv.2]

private lemma exists_gamma_left {α m x₀ ζ : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hf : ContDiff ℝ 1 f) (hm : 0 < m)
    (hfx₀ : f x₀ = 0) (hdx₀ : deriv f x₀ < 0)
    (hζ : ζ < 0) (hpos : ∀ w ∈ Ico ζ 0, 0 < f (w + x₀)) :
    ∃ γ > (0 : ℝ), ∀ (c x : ℝ → ℝ) (η : ℝ),
      ContinuousOn c (Ici 0) → (∀ s ≥ (0 : ℝ), m ≤ c s) →
      IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η x →
      x₀ + ζ ≤ η → η < x₀ → (∀ s ≥ (0 : ℝ), x₀ + ζ ≤ x s ∧ x s < x₀) →
      ∀ t ≥ (0 : ℝ), |x t - x₀| ≤ Real.mittagLefflerOne α (-γ * t ^ α) * |η - x₀| := by
  let fL : ℝ → ℝ := fun w ↦ f (w + x₀)
  have hfL : ContDiff ℝ 1 fL := hf.comp (contDiff_id.add contDiff_const)
  have hdL0 : deriv fL 0 < 0 := by
    have h1 : HasDerivAt fL (deriv f (0 + x₀) * 1) 0 :=
      ((hf.differentiable one_ne_zero) (0 + x₀)).hasDerivAt.comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).add_const x₀)
    rw [h1.deriv, zero_add, mul_one]
    exact hdx₀
  obtain ⟨γ₀, hγ₀, hbd⟩ := exists_linear_lower_bound_left hfL (by simp [fL, hfx₀]) hdL0 hζ hpos
  refine ⟨m * γ₀, mul_pos hm hγ₀, fun c x η hc_cont hc_lo hx _ hη_hi hx_in T hT ↦ ?_⟩
  rw [isNonAutonomousCaputoSol_iff] at hx
  set γ : ℝ := m * γ₀
  let y : ℝ → ℝ := fun t ↦ x t - x₀
  let haux : ℝ → ℝ := fun s ↦ c s * f (x s) + γ * y s
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    (hx.1.mono Icc_subset_Ici_self).sub continuousOn_const
  have hh_cont : ContinuousOn haux (Icc 0 T) :=
    ((hc_cont.mono Icc_subset_Ici_self).mul
      (hf.continuous.comp_continuousOn (hx.1.mono Icc_subset_Ici_self))).add
      (continuousOn_const.mul hy_cont)
  have hvoc := variation_of_constants (ζ := η - x₀) hα hT hy_cont hh_cont (fun t ht ↦ by
    have hfun : (fun s ↦ -γ * y s + haux s) = fun s ↦ c s * f (x s) := by
      ext s; simp only [haux, y]; ring
    rw [hfun, show y t = x t - x₀ from rfl, hx.2 t ht.1]; ring) T ⟨hT, le_rfl⟩
  have hP_nn : 0 ≤ prabhakarIntegral α α (-γ) 1 0 haux T := by
    refine prabhakarIntegral_mittagLeffler_nonneg hα (mul_pos hm hγ₀).le fun s hs ↦ ?_
    have hxs := hx_in s hs.1.le
    have hy_neg : y s < 0 := by simp only [y]; linarith [hxs.2]
    have hlin := hbd (y s) ⟨by simp only [y]; linarith [hxs.1], hy_neg.le⟩
    rw [abs_of_neg hy_neg] at hlin
    have hfxs : γ₀ * (-y s) ≤ f (x s) := by simpa only [fL, y, sub_add_cancel] using hlin
    have hc_ge : m ≤ c s := hc_lo s hs.1.le
    have hmul := (mul_le_mul_of_nonneg_right hc_ge (mul_nonneg hγ₀.le (by linarith))).trans
      (mul_le_mul_of_nonneg_left hfxs (hm.le.trans hc_ge))
    simp only [haux, γ]; linarith
  have hyT_neg : y T < 0 := by simp only [y]; linarith [(hx_in T hT).2]
  rw [abs_of_neg hyT_neg, abs_of_neg (sub_neg.mpr hη_hi)]
  change -y T ≤ Real.mittagLefflerOne α (-γ * T ^ α) * -(η - x₀)
  linarith

private lemma exists_gamma_right {α m x₀ ζ : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hf : ContDiff ℝ 1 f) (hm : 0 < m)
    (hfx₀ : f x₀ = 0) (hdx₀ : deriv f x₀ < 0)
    (hζ : 0 < ζ) (hneg : ∀ w ∈ Ioc 0 ζ, f (w + x₀) < 0) :
    ∃ γ > (0 : ℝ), ∀ (c x : ℝ → ℝ) (η : ℝ),
      ContinuousOn c (Ici 0) → (∀ s ≥ (0 : ℝ), m ≤ c s) →
      IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η x →
      x₀ < η → η ≤ x₀ + ζ → (∀ s ≥ (0 : ℝ), x₀ < x s ∧ x s ≤ x₀ + ζ) →
      ∀ t ≥ (0 : ℝ), |x t - x₀| ≤ Real.mittagLefflerOne α (-γ * t ^ α) * |η - x₀| := by
  let fR : ℝ → ℝ := fun w ↦ f (w + x₀)
  have hfR : ContDiff ℝ 1 fR := hf.comp (contDiff_id.add contDiff_const)
  have hdR0 : deriv fR 0 < 0 := by
    have h1 : HasDerivAt fR (deriv f (0 + x₀) * 1) 0 :=
      ((hf.differentiable one_ne_zero) (0 + x₀)).hasDerivAt.comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).add_const x₀)
    rw [h1.deriv, zero_add, mul_one]
    exact hdx₀
  obtain ⟨γ₀, hγ₀, hbd⟩ := exists_linear_upper_bound_right hfR (by simp [fR, hfx₀]) hdR0 hζ hneg
  refine ⟨m * γ₀, mul_pos hm hγ₀, fun c x η hc_cont hc_lo hx hη_lo _ hx_in T hT ↦ ?_⟩
  rw [isNonAutonomousCaputoSol_iff] at hx
  set γ : ℝ := m * γ₀
  let y : ℝ → ℝ := fun t ↦ x t - x₀
  let haux : ℝ → ℝ := fun s ↦ c s * f (x s) + γ * y s
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    (hx.1.mono Icc_subset_Ici_self).sub continuousOn_const
  have hh_cont : ContinuousOn haux (Icc 0 T) :=
    ((hc_cont.mono Icc_subset_Ici_self).mul
      (hf.continuous.comp_continuousOn (hx.1.mono Icc_subset_Ici_self))).add
      (continuousOn_const.mul hy_cont)
  have hvoc := variation_of_constants (ζ := η - x₀) hα hT hy_cont hh_cont (fun t ht ↦ by
    have hfun : (fun s ↦ -γ * y s + haux s) = fun s ↦ c s * f (x s) := by
      ext s; simp only [haux, y]; ring
    rw [hfun, show y t = x t - x₀ from rfl, hx.2 t ht.1]; ring) T ⟨hT, le_rfl⟩
  have hP_np : prabhakarIntegral α α (-γ) 1 0 haux T ≤ 0 := by
    refine prabhakarIntegral_mittagLeffler_nonpos hα (mul_pos hm hγ₀).le fun s hs ↦ ?_
    have hxs := hx_in s hs.1.le
    have hy_pos : 0 < y s := by simp only [y]; linarith [hxs.1]
    have hys_mem : y s ∈ Icc 0 ζ := ⟨hy_pos.le, by simp only [y]; linarith [hxs.2]⟩
    have hfxs : f (x s) ≤ -(γ₀ * y s) := by
      simpa only [fR, y, sub_add_cancel] using hbd (y s) hys_mem
    have hc_ge : m ≤ c s := hc_lo s hs.1.le
    have h1 := mul_le_mul_of_nonneg_left hfxs (hm.le.trans hc_ge)
    have h2 := mul_le_mul_of_nonneg_right hc_ge (mul_nonneg hγ₀.le hy_pos.le)
    simp only [haux, γ]; linarith
  have hyT_pos : 0 < y T := by simp only [y]; linarith [(hx_in T hT).1]
  rw [abs_of_pos hyT_pos, abs_of_pos (sub_pos.mpr hη_lo)]
  change y T ≤ Real.mittagLefflerOne α (-γ * T ^ α) * (η - x₀)
  linarith

private lemma nonAutonomous_ge_init_of_pos {α η : ℝ} {c f x : ℝ → ℝ}
    (hα : 0 < α) (hc_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ c s)
    (hx : IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η x)
    (hf_pos : ∀ s ≥ (0 : ℝ), 0 ≤ f (x s)) :
    ∀ t ≥ (0 : ℝ), η ≤ x t := by
  rw [isNonAutonomousCaputoSol_iff] at hx
  intro t ht; rw [hx.2 t ht]
  have hnn := riemannLiouvilleIntegral_nonneg hα (f := fun s ↦ c s * f (x s)) (a := 0) (x := t)
    fun s hs ↦ mul_nonneg (hc_nonneg s hs.1.le) (hf_pos s hs.1.le)
  linarith

private lemma nonAutonomous_le_init_of_neg {α η : ℝ} {c f x : ℝ → ℝ}
    (hα : 0 < α) (hc_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ c s)
    (hx : IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η x)
    (hf_neg : ∀ s ≥ (0 : ℝ), f (x s) ≤ 0) :
    ∀ t ≥ (0 : ℝ), x t ≤ η := by
  rw [isNonAutonomousCaputoSol_iff] at hx
  intro t ht; rw [hx.2 t ht]
  have hnn := riemannLiouvilleIntegral_nonneg hα (f := -(fun s ↦ c s * f (x s))) (a := 0) (x := t)
    fun s hs ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hc_nonneg s hs.1.le)
      (hf_neg s hs.1.le))
  rw [riemannLiouvilleIntegral_neg] at hnn; linarith

private lemma nonAutonomous_mem_Icc_of_zeros {α u v η : ℝ} {c f x : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hf : ContDiff ℝ 1 f) (hdiss : IsDissipativeScalar f)
    (hc_cont : ContinuousOn c (Ici 0)) (hc_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ c s)
    (hu : f u = 0) (hv : f v = 0) (hη : η ∈ Icc u v)
    (hx : IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η x) :
    ∀ t ≥ (0 : ℝ), x t ∈ Icc u v := fun t ht ↦ by
  constructor
  · rcases eq_or_lt_of_le hη.1 with rfl | hlt
    · obtain ⟨_, _, huniq⟩ :=
        existsUnique_nonAutonomous_dissipative hα hf hdiss hc_cont hc_nonneg (η := u)
      linarith [huniq x hx t ht, huniq (fun _ ↦ u) (nonAutonomous_const_of_zero hu) t ht]
    · exact (nonAutonomous_strictMono_init hα hf hc_cont hlt (nonAutonomous_const_of_zero hu)
        hx t ht).le
  · rcases eq_or_lt_of_le hη.2 with rfl | hlt
    · obtain ⟨_, _, huniq⟩ :=
        existsUnique_nonAutonomous_dissipative hα hf hdiss hc_cont hc_nonneg (η := η)
      linarith [huniq x hx t ht, huniq (fun _ ↦ η) (nonAutonomous_const_of_zero hv) t ht]
    · exact (nonAutonomous_strictMono_init hα hf hc_cont hlt hx
        (nonAutonomous_const_of_zero hv) t ht).le

/-- Uniform Mittag-Leffler attraction estimate toward the attractor interval
$[\min \mathcal{N}(f), \max \mathcal{N}(f)]$ for non-autonomous dissipative scalar Caputo
equations ${}^C D^\alpha_{0+} x(t) = c(t) f(x(t))$, with decay exponent $\gamma > 0$ depending
only on $f$, the lower bound $m > 0$ on $c$, and the initial radius $R > 0$. -/
theorem nonAutonomous_attracts_attractor_bound {α m R : ℝ} {f : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hf : ContDiff ℝ 1 f) (hdiss : IsDissipativeScalar f)
    (hnd : IsNonDegenerateZeros f) (hm : 0 < m) (hR : 0 < R) :
    ∃ γ > (0 : ℝ), ∀ (c x : ℝ → ℝ) (η : ℝ),
      ContinuousOn c (Ici 0) → (∀ s ≥ (0 : ℝ), m ≤ c s) →
      η ∈ Icc (-R) R →
      IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η x →
      ∀ t ≥ (0 : ℝ),
        Metric.infDist (x t) (Icc (sInf (zeroSet f)) (sSup (zeroSet f))) ≤
          Real.mittagLefflerOne α (-γ * t ^ α) *
            Metric.infDist η (Icc (sInf (zeroSet f)) (sSup (zeroSet f))) := by
  obtain ⟨k, xs, hxs_mono, hxs_range, hxs_inf, hxs_sup, hpos_left, hneg_right, _, _,
    hd_even, _⟩ := exists_odd_enum_zeroSet hf hdiss hnd
  set a_f : ℝ := sInf (zeroSet f)
  set b_f : ℝ := sSup (zeroSet f)
  have ha_mem : a_f ∈ zeroSet f := by rw [← hxs_inf, ← hxs_range]; exact mem_range_self _
  have hb_mem : b_f ∈ zeroSet f := by rw [← hxs_sup, ← hxs_range]; exact mem_range_self _
  have hab : a_f ≤ b_f := by
    rw [← hxs_inf, ← hxs_sup]; exact hxs_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  set ζL : ℝ := min (-R - a_f) (-R)
  set ζR : ℝ := max (R - b_f) R
  have hζL : ζL < 0 := lt_of_le_of_lt (min_le_right _ _) (neg_lt_zero.mpr hR)
  have hζR : 0 < ζR := lt_of_lt_of_le hR (le_max_right _ _)
  obtain ⟨γL, hγL, hbdL⟩ := exists_gamma_left (ζ := ζL) hα hf hm (mem_zeroSet.mp ha_mem)
    (by simpa only [hxs_inf] using hd_even ⟨0, Nat.zero_lt_succ k⟩) hζL
    (fun w hw ↦ hpos_left (w + a_f) (by rw [hxs_inf]; linarith [hw.2]))
  obtain ⟨γR, hγR, hbdR⟩ := exists_gamma_right (ζ := ζR) hα hf hm (mem_zeroSet.mp hb_mem)
    (by simpa only [hxs_sup] using hd_even ⟨k, Nat.lt_succ_self k⟩) hζR
    (fun w hw ↦ hneg_right (w + b_f) (by rw [hxs_sup]; linarith [hw.1]))
  set γ : ℝ := min γL γR
  have hγ : 0 < γ := lt_min hγL hγR
  refine ⟨γ, hγ, fun c x η hc_cont hc_lo hη hx t ht ↦ ?_⟩
  have hc_nn : ∀ s ≥ (0 : ℝ), 0 ≤ c s := fun s hs ↦ hm.le.trans (hc_lo s hs)
  by_cases hleft : η < a_f
  · have hx_lt := nonAutonomous_strictMono_init hα hf hc_cont hleft hx
      (nonAutonomous_const_of_zero (mem_zeroSet.mp ha_mem))
    have hx_ge := nonAutonomous_ge_init_of_pos hα.1 hc_nn hx fun s hs ↦
      (hpos_left (x s) (by rw [hxs_inf]; exact hx_lt s hs)).le
    have hη_lo : a_f + ζL ≤ η := by linarith [min_le_left (-R - a_f) (-R), hη.1]
    have hstep := hbdL c x η hc_cont hc_lo hx hη_lo hleft
      (fun s hs ↦ ⟨hη_lo.trans (hx_ge s hs), hx_lt s hs⟩) t ht
    rw [infDist_Icc_of_le_left hab (hx_lt t ht).le, infDist_Icc_of_le_left hab hleft.le]
    rw [abs_of_neg (sub_neg.mpr (hx_lt t ht)), abs_of_neg (sub_neg.mpr hleft)] at hstep
    have hmono := mittagLefflerOne_neg_rpow_mono hα hγ.le (min_le_left _ _) ht
    have hstep' : a_f - x t ≤ Real.mittagLefflerOne α (-γL * t ^ α) * (a_f - η) := by linarith
    exact hstep'.trans (mul_le_mul_of_nonneg_right hmono (by linarith))
  · push Not at hleft
    by_cases hright : b_f < η
    · have hx_gt := nonAutonomous_strictMono_init hα hf hc_cont hright
        (nonAutonomous_const_of_zero (mem_zeroSet.mp hb_mem)) hx
      have hx_le := nonAutonomous_le_init_of_neg hα.1 hc_nn hx fun s hs ↦
        (hneg_right (x s) (by rw [hxs_sup]; exact hx_gt s hs)).le
      have hη_hi : η ≤ b_f + ζR := by linarith [le_max_left (R - b_f) R, hη.2]
      have hstep := hbdR c x η hc_cont hc_lo hx hright hη_hi
        (fun s hs ↦ ⟨hx_gt s hs, (hx_le s hs).trans hη_hi⟩) t ht
      rw [infDist_Icc_of_right_le hab (hx_gt t ht).le, infDist_Icc_of_right_le hab hright.le]
      rw [abs_of_pos (sub_pos.mpr (hx_gt t ht)), abs_of_pos (sub_pos.mpr hright)] at hstep
      have hmono := mittagLefflerOne_neg_rpow_mono hα hγ.le (min_le_right _ _) ht
      exact hstep.trans (mul_le_mul_of_nonneg_right hmono (by linarith))
    · push Not at hright
      rw [Metric.infDist_zero_of_mem (nonAutonomous_mem_Icc_of_zeros hα hf hdiss hc_cont hc_nn
        (mem_zeroSet.mp ha_mem) (mem_zeroSet.mp hb_mem) ⟨hleft, hright⟩ hx t ht)]
      exact mul_nonneg (mittagLefflerOne_neg_rpow_nonneg hα hγ.le ht) Metric.infDist_nonneg

/-- Pointwise convergence and exact two-sided Mittag-Leffler convergence bounds for a
non-autonomous scalar $C^1$ dissipative non-degenerate Caputo equation
${}^C D^\alpha_{0+} x(t) = c(t) f(x(t))$ with uniformly bounded positive multiplier
$0 < m \le c(s) \le M$. -/
theorem nonAutonomous_pointwise_convergence_rate {α m M η : ℝ} {c f x : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hf : ContDiff ℝ 1 f) (hdiss : IsDissipativeScalar f)
    (hnd : IsNonDegenerateZeros f) (hc_cont : ContinuousOn c (Ici 0))
    (hm : 0 < m) (hc_lo : ∀ s ≥ (0 : ℝ), m ≤ c s) (hc_hi : ∀ s ≥ (0 : ℝ), c s ≤ M)
    (hx : IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η x) :
    ∃ x₀ ∈ zeroSet f,
      Tendsto x atTop (𝓝 x₀) ∧
      (η ∉ zeroSet f →
        ∃ γ > (0 : ℝ), ∃ L > (0 : ℝ), ∀ t ≥ (0 : ℝ),
          Real.mittagLefflerOne α (-L * t ^ α) * |η - x₀| ≤ |x t - x₀| ∧
            |x t - x₀| ≤ Real.mittagLefflerOne α (-γ * t ^ α) * |η - x₀|) := by
  have hc_nn : ∀ s ≥ (0 : ℝ), 0 ≤ c s := fun s hs ↦ hm.le.trans (hc_lo s hs)
  have hc_bd : ∃ M' ≥ (0 : ℝ), ∀ s ≥ (0 : ℝ), |c s| ≤ M' :=
    ⟨max M 0, le_max_right _ _, fun s hs ↦ by
      rw [abs_of_nonneg (hc_nn s hs)]; exact (hc_hi s hs).trans (le_max_left M 0)⟩
  obtain ⟨a, ha, b, hb, hd⟩ := isDissipativeScalar_iff.mp hdiss
  have hconclude : ∀ {x₀ γ : ℝ}, x₀ ∈ zeroSet f → 0 < γ →
      (∀ t ≥ (0 : ℝ), |x t - x₀| ≤ Real.mittagLefflerOne α (-γ * t ^ α) * |η - x₀|) →
      ∃ z ∈ zeroSet f, Tendsto x atTop (𝓝 z) ∧
        (η ∉ zeroSet f → ∃ γ' > (0 : ℝ), ∃ L > (0 : ℝ), ∀ t ≥ (0 : ℝ),
          Real.mittagLefflerOne α (-L * t ^ α) * |η - z| ≤ |x t - z| ∧
            |x t - z| ≤ Real.mittagLefflerOne α (-γ' * t ^ α) * |η - z|) := by
    intro x₀ γ hx₀ hγ hup
    have htend : Tendsto x atTop (𝓝 x₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (g := fun t ↦ Real.mittagLefflerOne α (-γ * t ^ α) * |η - x₀|)
        (Eventually.of_forall fun _ ↦ dist_nonneg)
        (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          simpa only [Real.dist_eq] using hup t ht)
        (by
          simpa only [zero_mul] using
            (tendsto_mittagLefflerOne_neg_mul_rpow ⟨hα.1, hα.2.le⟩ hγ).mul_const |η - x₀|)
    obtain ⟨L, hL, hlo⟩ := nonAutonomous_lower_bound hα hf hc_cont hc_bd
      (nonAutonomous_const_of_zero (mem_zeroSet.mp hx₀)) hx
      (R := max (max |η| (Real.sqrt (a / b))) |x₀|)
      (fun _ _ ↦ le_max_right _ _)
      (fun t ht ↦ (nonAutonomous_a_priori_bound hα hf ha hb hd hc_cont hc_nn hx t ht).trans
        (le_max_left _ _))
    exact ⟨x₀, hx₀, htend, fun _ ↦ ⟨γ, hγ, L, hL, fun t ht ↦ ⟨hlo t ht, hup t ht⟩⟩⟩
  by_cases hη_zero : η ∈ zeroSet f
  · refine ⟨η, hη_zero, ?_, fun hnot ↦ absurd hη_zero hnot⟩
    obtain ⟨_, _, huniq⟩ :=
      existsUnique_nonAutonomous_dissipative hα hf hdiss hc_cont hc_nn (η := η)
    refine tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact ((huniq x hx t ht).trans
        (huniq (fun _ ↦ η) (nonAutonomous_const_of_zero (mem_zeroSet.mp hη_zero)) t ht).symm).symm)
  · obtain ⟨k, xs, _, hxs_range, _, _, hpos_left, hneg_right,
      hneg_even, hpos_odd, hd_even, _⟩ := exists_odd_enum_zeroSet hf hdiss hnd
    have hxs_mem : ∀ j : Fin (2 * k + 1), xs j ∈ zeroSet f := fun j ↦ by
      rw [← hxs_range]; exact mem_range_self j
    by_cases hlt0 : η < xs ⟨0, by omega⟩
    · set x₀ : ℝ := xs ⟨0, by omega⟩
      have hx₀ := hxs_mem ⟨0, by omega⟩
      have hx_lt := nonAutonomous_strictMono_init hα hf hc_cont hlt0 hx
        (nonAutonomous_const_of_zero (mem_zeroSet.mp hx₀))
      have hx_ge := nonAutonomous_ge_init_of_pos hα.1 hc_nn hx fun s hs ↦
        (hpos_left (x s) (hx_lt s hs)).le
      obtain ⟨γ, hγ, hbd⟩ := exists_gamma_left hα hf hm (mem_zeroSet.mp hx₀)
        (hd_even ⟨0, Nat.zero_lt_succ k⟩) (sub_neg.mpr hlt0)
        (fun w hw ↦ hpos_left (w + x₀) (by linarith [hw.2]))
      exact hconclude hx₀ hγ (hbd c x η hc_cont hc_lo hx (by linarith) hlt0
        fun s hs ↦ ⟨by linarith [hx_ge s hs], hx_lt s hs⟩)
    · push Not at hlt0
      by_cases hgt_last : xs ⟨2 * k, by omega⟩ < η
      · set x₀ : ℝ := xs ⟨2 * k, by omega⟩
        have hx₀ := hxs_mem ⟨2 * k, by omega⟩
        have hx_gt := nonAutonomous_strictMono_init hα hf hc_cont hgt_last
          (nonAutonomous_const_of_zero (mem_zeroSet.mp hx₀)) hx
        have hx_le := nonAutonomous_le_init_of_neg hα.1 hc_nn hx fun s hs ↦
          (hneg_right (x s) (hx_gt s hs)).le
        obtain ⟨γ, hγ, hbd⟩ := exists_gamma_right hα hf hm (mem_zeroSet.mp hx₀)
          (hd_even ⟨k, Nat.lt_succ_self k⟩) (sub_pos.mpr hgt_last)
          (fun w hw ↦ hneg_right (w + x₀) (by linarith [hw.1]))
        exact hconclude hx₀ hγ (hbd c x η hc_cont hc_lo hx hgt_last (by linarith)
          fun s hs ↦ ⟨hx_gt s hs, by linarith [hx_le s hs]⟩)
      · push Not at hgt_last
        have hne_xs : ∀ j : Fin (2 * k + 1), xs j ≠ η := fun j h ↦ hη_zero (h ▸ hxs_mem j)
        let S : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun j ↦ xs j < η)
        have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_of_le_of_ne hlt0 (hne_xs ⟨0, by omega⟩)⟩⟩
        set j : Fin (2 * k + 1) := S.max' hS_ne
        have hj_mem : xs j < η := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
        have hj_lt_last : j.1 < 2 * k := by
          by_contra hge
          have hjeq : j = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hjeq] at hj_mem
          linarith [lt_of_le_of_ne hgt_last (hne_xs ⟨2 * k, by omega⟩).symm]
        let jnext : Fin (2 * k + 1) := ⟨j.1 + 1, by omega⟩
        have hη_lt_next : η < xs jnext := by
          refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) (hne_xs jnext).symm
          have hle : jnext ≤ j :=
            Finset.le_max' S jnext (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          exact absurd hle (by change ¬ j.1 + 1 ≤ j.1; omega)
        rcases Nat.even_or_odd j.1 with ⟨i, hi⟩ | ⟨i, hi⟩
        · have hik : i < k := by omega
          set u : ℝ := xs ⟨2 * i, by omega⟩
          set v : ℝ := xs ⟨2 * i + 1, by omega⟩
          have hj_eq : j = ⟨2 * i, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hjn_eq : jnext = ⟨2 * i + 1, by omega⟩ := Fin.ext (by dsimp only [jnext]; omega)
          have hu_lt : u < η := by rwa [hj_eq] at hj_mem
          have hη_lt : η < v := by rwa [hjn_eq] at hη_lt_next
          have hx_gt := nonAutonomous_strictMono_init hα hf hc_cont hu_lt
            (nonAutonomous_const_of_zero (mem_zeroSet.mp (hxs_mem ⟨2 * i, by omega⟩))) hx
          have hx_lt := nonAutonomous_strictMono_init hα hf hc_cont hη_lt hx
            (nonAutonomous_const_of_zero (mem_zeroSet.mp (hxs_mem ⟨2 * i + 1, by omega⟩)))
          have hx_le := nonAutonomous_le_init_of_neg hα.1 hc_nn hx fun s hs ↦
            (hneg_even ⟨i, hik⟩ (x s) ⟨hx_gt s hs, hx_lt s hs⟩).le
          obtain ⟨γ, hγ, hbd⟩ := exists_gamma_right hα hf hm
            (mem_zeroSet.mp (hxs_mem ⟨2 * i, by omega⟩)) (hd_even ⟨i, by omega⟩) (sub_pos.mpr hu_lt)
            (fun w hw ↦ hneg_even ⟨i, hik⟩ (w + u) ⟨by linarith [hw.1], by linarith [hw.2]⟩)
          exact hconclude (hxs_mem ⟨2 * i, by omega⟩) hγ
            (hbd c x η hc_cont hc_lo hx hu_lt (by linarith)
              fun s hs ↦ ⟨hx_gt s hs, by linarith [hx_le s hs]⟩)
        · have hik : i < k := by omega
          set u : ℝ := xs ⟨2 * i + 1, by omega⟩
          set v : ℝ := xs ⟨2 * i + 2, by omega⟩
          have hj_eq : j = ⟨2 * i + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hjn_eq : jnext = ⟨2 * i + 2, by omega⟩ := Fin.ext (by dsimp only [jnext]; omega)
          have hu_lt : u < η := by rwa [hj_eq] at hj_mem
          have hη_lt : η < v := by rwa [hjn_eq] at hη_lt_next
          have hx_gt := nonAutonomous_strictMono_init hα hf hc_cont hu_lt
            (nonAutonomous_const_of_zero (mem_zeroSet.mp (hxs_mem ⟨2 * i + 1, by omega⟩))) hx
          have hx_lt := nonAutonomous_strictMono_init hα hf hc_cont hη_lt hx
            (nonAutonomous_const_of_zero (mem_zeroSet.mp (hxs_mem ⟨2 * i + 2, by omega⟩)))
          have hx_ge := nonAutonomous_ge_init_of_pos hα.1 hc_nn hx fun s hs ↦
            (hpos_odd ⟨i, hik⟩ (x s) ⟨hx_gt s hs, hx_lt s hs⟩).le
          have hdv : deriv f v < 0 := by
            have hidx : (⟨2 * (i + 1), by omega⟩ : Fin (2 * k + 1)) = ⟨2 * i + 2, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            simpa only [v, hidx] using hd_even ⟨i + 1, by omega⟩
          obtain ⟨γ, hγ, hbd⟩ := exists_gamma_left hα hf hm
            (mem_zeroSet.mp (hxs_mem ⟨2 * i + 2, by omega⟩)) hdv (sub_neg.mpr hη_lt)
            (fun w hw ↦ hpos_odd ⟨i, hik⟩ (w + v) ⟨by linarith [hw.1], by linarith [hw.2]⟩)
          exact hconclude (hxs_mem ⟨2 * i + 2, by omega⟩) hγ
            (hbd c x η hc_cont hc_lo hx (by linarith) hη_lt
              fun s hs ↦ ⟨by linarith [hx_ge s hs], hx_lt s hs⟩)

/-! ### Part 3: Compact Global Attractor and Convergence Theorem -/

/-- Candidate global attractor box
$\mathcal{A} = \prod_{i=1}^d [\min \mathcal{N}(f_i), \max \mathcal{N}(f_i)]$ for a
product-triangular vector field with diagonal factors $f_i$. -/
def triangularAttractor {d : ℕ} (f : Fin d → ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Icc (sInf (zeroSet (f i))) (sSup (zeroSet (f i)))}

/-- Membership characterization of `triangularAttractor`. -/
@[simp]
lemma mem_triangularAttractor {d : ℕ} {f : Fin d → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ triangularAttractor f ↔
      ∀ i : Fin d, x i ∈ Icc (sInf (zeroSet (f i))) (sSup (zeroSet (f i))) :=
  Iff.rfl

private lemma triangular_endpoints_mem {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f)
    (hdiss : IsDissipativeVec g) (hnd : IsTriangularNonDegenerate f) (i : Fin d) :
    sInf (zeroSet (f i)) ∈ zeroSet (f i) ∧ sSup (zeroSet (f i)) ∈ zeroSet (f i) ∧
      sInf (zeroSet (f i)) ≤ sSup (zeroSet (f i)) := by
  have hnd' := isTriangularNonDegenerate_iff.mp (isNonDegenerateZeros_normF (h := h) hnd) i
  obtain ⟨k, xs, hxs_mono, hxs_range, hxs_inf, hxs_sup, _, _, _, _, _, _⟩ :=
    exists_odd_enum_zeroSet (normF_contDiff hg htri hdiss i)
      (isDissipativeScalar_normF hg htri hdiss i) hnd'
  rw [zeroSet_normF] at hxs_range hxs_inf hxs_sup
  exact ⟨by rw [← hxs_inf, ← hxs_range]; exact mem_range_self _,
    by rw [← hxs_sup, ← hxs_range]; exact mem_range_self _,
    by rw [← hxs_inf, ← hxs_sup]; exact hxs_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))⟩

private lemma triangularSol_normH_contOn {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f)
    (hdiss : IsDissipativeVec g) (η : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ContinuousOn
      (fun s ↦ normH h i (fun j ↦ triangularSol α g s η ⟨j.1, j.2.trans i.2⟩)) (Ici 0) := by
  have hcoord := (isCaputoVolterraSol_triangular_iff hα.1 hg.continuous htri).mp
    (isCaputoVolterraSol_triangularSol hα hg htri hdiss η)
  exact (normH_contDiff hg htri hdiss i).continuous.comp_continuousOn
    (continuousOn_pi.mpr fun j ↦
      (isNonAutonomousCaputoSol_iff.mp (hcoord ⟨j.1, j.2.trans i.2⟩)).1)

/-- The attractor box `triangularAttractor f` is compact. -/
theorem isCompact_triangularAttractor {d : ℕ} (f : Fin d → ℝ → ℝ) :
    IsCompact (triangularAttractor f) := by
  have hbox : IsCompact
      (Set.pi (univ : Set (Fin d))
        (fun i ↦ Icc (sInf (zeroSet (f i))) (sSup (zeroSet (f i))))) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : triangularAttractor f =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        Set.pi (univ : Set (Fin d))
          (fun i ↦ Icc (sInf (zeroSet (f i))) (sSup (zeroSet (f i)))) := by
    ext x
    simp only [mem_triangularAttractor, mem_image, Set.mem_pi, mem_univ, true_implies]
    exact ⟨fun hx ↦ ⟨fun i ↦ x i, hx, by ext i; rfl⟩, fun ⟨v, hv, h⟩ ↦ h ▸ hv⟩
  rw [heq]
  exact hbox.image (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

private lemma exists_preimage_triangular_prefix {d : ℕ} {α t : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f)
    (hdiss : IsDissipativeVec g) (hnd : IsTriangularNonDegenerate f)
    (ht : 0 ≤ t) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ triangularAttractor f) :
    ∀ k (hk : k ≤ d), ∃ (ηs : Fin k → ℝ) (xs : Fin k → ℝ → ℝ),
      (∀ i : Fin k, ηs i ∈ Icc (sInf (zeroSet (f ⟨i.1, lt_of_lt_of_le i.2 hk⟩)))
        (sSup (zeroSet (f ⟨i.1, lt_of_lt_of_le i.2 hk⟩)))) ∧
      (∀ i : Fin k, IsNonAutonomousCaputoSol α
        (fun s u ↦ normH h ⟨i.1, lt_of_lt_of_le i.2 hk⟩
          (fun j ↦ xs ⟨j.1, lt_trans j.2 i.2⟩ s) *
          normF h f ⟨i.1, lt_of_lt_of_le i.2 hk⟩ u)
        (ηs i) (xs i)) ∧
      (∀ i : Fin k, xs i t = y ⟨i.1, lt_of_lt_of_le i.2 hk⟩) := by
  intro k
  induction k with
  | zero =>
    exact fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    obtain ⟨ηs, xs, hηs, hxs, hxt⟩ := ih (Nat.le_of_succ_le hk)
    let i₀ : Fin d := ⟨k, hk⟩
    let c : ℝ → ℝ := fun s ↦ normH h i₀ (fun j : Fin k ↦ xs j s)
    have hc_cont : ContinuousOn c (Ici 0) :=
      (normH_contDiff hg htri hdiss i₀).continuous.comp_continuousOn
        (continuousOn_pi.mpr fun j ↦ (isNonAutonomousCaputoSol_iff.mp (hxs j)).1)
    have hc_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ c s := fun s _ ↦ (normH_pos hg htri hdiss i₀ _).le
    have hf_cd := normF_contDiff hg htri hdiss i₀
    have hf_diss := isDissipativeScalar_normF hg htri hdiss i₀
    let X : ℝ → ℝ → ℝ := fun u ↦
      (existsUnique_nonAutonomous_dissipative hα hf_cd hf_diss hc_cont hc_nonneg (η := u)).choose
    have hX_sol : ∀ u, IsNonAutonomousCaputoSol α (fun s w ↦ c s * normF h f i₀ w) u (X u) :=
      fun u ↦ (existsUnique_nonAutonomous_dissipative hα hf_cd hf_diss hc_cont hc_nonneg
        (η := u)).choose_spec.1
    have hX_uniq : ∀ u z, IsNonAutonomousCaputoSol α (fun s w ↦ c s * normF h f i₀ w) u z →
        ∀ s ≥ (0 : ℝ), z s = X u s := fun u ↦
      (existsUnique_nonAutonomous_dissipative hα hf_cd hf_diss hc_cont hc_nonneg
        (η := u)).choose_spec.2
    obtain ⟨ha_mem, hb_mem, hab⟩ := triangular_endpoints_mem hg htri hdiss hnd i₀
    set a₀ : ℝ := sInf (zeroSet (f i₀))
    set b₀ : ℝ := sSup (zeroSet (f i₀))
    have hXa₀ : X a₀ t = a₀ :=
      (hX_uniq a₀ (fun _ ↦ a₀)
        (nonAutonomous_const_of_zero (by rwa [← mem_zeroSet, zeroSet_normF])) t ht).symm
    have hXb₀ : X b₀ t = b₀ :=
      (hX_uniq b₀ (fun _ ↦ b₀)
        (nonAutonomous_const_of_zero (by rwa [← mem_zeroSet, zeroSet_normF])) t ht).symm
    have hivt := intermediate_value_Icc hab
      (nonAutonomous_continuous_init hα hf_cd hf_diss hc_cont hc_nonneg hX_sol t ht).continuousOn
    rw [hXa₀, hXb₀] at hivt
    obtain ⟨η₀, hη₀_mem, hη₀_eq⟩ := hivt (mem_triangularAttractor.mp hy i₀)
    let ηs' : Fin (k + 1) → ℝ := fun i ↦ if hlt : i.1 < k then ηs ⟨i.1, hlt⟩ else η₀
    let xs' : Fin (k + 1) → ℝ → ℝ := fun i ↦ if hlt : i.1 < k then xs ⟨i.1, hlt⟩ else X η₀
    refine ⟨ηs', xs', ?_, ?_, ?_⟩
    · intro i
      by_cases hlt : i.1 < k
      · simp only [ηs', hlt, ↓reduceDIte]; exact hηs ⟨i.1, hlt⟩
      · have hidx : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin d) = i₀ :=
          Fin.ext (by dsimp only [i₀]; omega)
        simp only [ηs', hlt, ↓reduceDIte, hidx]; exact hη₀_mem
    · intro i
      by_cases hlt : i.1 < k
      · simp only [ηs', xs', hlt, ↓reduceDIte]
        have hfun : (fun s u ↦ normH h ⟨i.1, lt_of_lt_of_le i.2 hk⟩
            (fun j ↦ (if hj : j.1 < k then xs ⟨j.1, hj⟩ else X η₀) s) *
            normF h f ⟨i.1, lt_of_lt_of_le i.2 hk⟩ u) =
          (fun s u ↦ normH h ⟨i.1, lt_of_lt_of_le hlt (Nat.le_of_succ_le hk)⟩
            (fun j ↦ xs ⟨j.1, lt_trans j.2 hlt⟩ s) *
            normF h f ⟨i.1, lt_of_lt_of_le hlt (Nat.le_of_succ_le hk)⟩ u) := by
          ext s u; congr 2; ext j; simp [lt_trans j.2 hlt]
        rw [hfun]; exact hxs ⟨i.1, hlt⟩
      · have hidx : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin d) = i₀ :=
          Fin.ext (by dsimp only [i₀]; omega)
        simp only [ηs', xs', hlt, ↓reduceDIte]
        have hfun : (fun s u ↦ normH h ⟨i.1, lt_of_lt_of_le i.2 hk⟩
            (fun j ↦ (if hj : j.1 < k then xs ⟨j.1, hj⟩ else X η₀) s) *
            normF h f ⟨i.1, lt_of_lt_of_le i.2 hk⟩ u) =
          (fun s u ↦ c s * normF h f i₀ u) := by
          ext s u; rw [hidx]; congr 2; ext j
          have hjlt : j.1 < k := j.2
          simp [hjlt]
        rw [hfun]; exact hX_sol η₀
    · intro i
      by_cases hlt : i.1 < k
      · simp only [xs', hlt, ↓reduceDIte]; exact hxt ⟨i.1, hlt⟩
      · have hidx : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin d) = i₀ :=
          Fin.ext (by dsimp only [i₀]; omega)
        simp only [xs', hlt, ↓reduceDIte, hidx]; exact hη₀_eq

/-- Strict invariance of the attractor box `triangularAttractor f` under `triangularSol α g`. -/
theorem triangularSol_strictlyInvariant {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f)
    (hdiss : IsDissipativeVec g) (hnd : IsTriangularNonDegenerate f) :
    Dynamics.Semigroup.IsStrictlyInvariant (triangularSol α g) (triangularAttractor f) := by
  rw [Dynamics.Semigroup.isStrictlyInvariant_iff]
  intro t ht
  ext y
  constructor
  · rintro ⟨η, hη, rfl⟩
    rw [mem_triangularAttractor]
    intro i
    have hcoord := (isCaputoVolterraSol_triangular_iff hα.1 hg.continuous htri).mp
      (isCaputoVolterraSol_triangularSol hα hg htri hdiss η)
    obtain ⟨ha_mem, hb_mem, _⟩ := triangular_endpoints_mem hg htri hdiss hnd i
    exact nonAutonomous_mem_Icc_of_zeros hα (normF_contDiff hg htri hdiss i)
      (isDissipativeScalar_normF hg htri hdiss i)
      (triangularSol_normH_contOn hα hg htri hdiss η i)
      (fun s _ ↦ (normH_pos hg htri hdiss i _).le)
      (by rwa [← mem_zeroSet, zeroSet_normF]) (by rwa [← mem_zeroSet, zeroSet_normF])
      (mem_triangularAttractor.mp hη i) (hcoord i) t ht
  · intro hy
    obtain ⟨ηs, xs, hηs, hxs, hxt⟩ :=
      exists_preimage_triangular_prefix hα hg htri hdiss hnd ht hy d le_rfl
    let η : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm ηs
    let x : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ xs i s)
    have hx_sol : IsCaputoVolterraSol α g η x :=
      (isCaputoVolterraSol_triangular_iff hα.1 hg.continuous htri).mpr fun i ↦ hxs i
    refine ⟨η, fun i ↦ hηs i, ?_⟩
    rw [← triangularSol_unique hα hg htri hdiss hx_sol t ht]
    ext i; exact hxt i

private lemma triangularSol_coord_bound {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f)
    (hdiss : IsDissipativeVec g) (R₀ : ℝ) :
    ∃ R : Fin d → ℝ, (∀ i, max R₀ 0 ≤ R i) ∧
      ∀ (η : EuclideanSpace ℝ (Fin d)), ‖η‖ ≤ R₀ → ∀ (s : ℝ), 0 ≤ s →
        ∀ i : Fin d, |triangularSol α g s η i| ≤ R i := by
  have hdiss_i : ∀ i : Fin d, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
      ∀ u : ℝ, normF h f i u * u ≤ a - b * u ^ 2 := fun i ↦
    isDissipativeScalar_iff.mp (isDissipativeScalar_normF hg htri hdiss i)
  classical
  let R : Fin d → ℝ := fun i ↦
    max (max R₀ 0) (Real.sqrt ((hdiss_i i).choose / (hdiss_i i).choose_spec.2.choose))
  refine ⟨R, fun i ↦ le_max_left _ _, fun η hη s hs i ↦ ?_⟩
  have hcoord := (isCaputoVolterraSol_triangular_iff hα.1 hg.continuous htri).mp
    (isCaputoVolterraSol_triangularSol hα hg htri hdiss η)
  have hbd := nonAutonomous_a_priori_bound hα (normF_contDiff hg htri hdiss i)
    (hdiss_i i).choose_spec.1 (hdiss_i i).choose_spec.2.choose_spec.1
    (hdiss_i i).choose_spec.2.choose_spec.2
    (triangularSol_normH_contOn hα hg htri hdiss η i)
    (fun r _ ↦ (normH_pos hg htri hdiss i _).le) (hcoord i) s hs
  have hηi : |η i| ≤ max R₀ 0 :=
    ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i : |η i| ≤ ‖η‖).trans hη).trans
      (le_max_left R₀ 0)
  exact hbd.trans (max_le_max_right _ hηi)

private lemma infDist_triangularAttractor_le {d : ℕ} {f : Fin d → ℝ → ℝ}
    (hab : ∀ i : Fin d, sInf (zeroSet (f i)) ≤ sSup (zeroSet (f i)))
    (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x (triangularAttractor f) ≤
      Real.sqrt (∑ i : Fin d,
        Metric.infDist (x i) (Icc (sInf (zeroSet (f i))) (sSup (zeroSet (f i)))) ^ 2) := by
  let proj : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
      max (sInf (zeroSet (f i))) (min (sSup (zeroSet (f i))) (x i))
  have hproj_mem : proj ∈ triangularAttractor f := fun i ↦
    ⟨le_max_left _ _, max_le (hab i) (min_le_left _ _)⟩
  refine (Metric.infDist_le_dist_of_mem hproj_mem).trans ?_
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.norm_eq_abs, PiLp.sub_apply]
  set a := sInf (zeroSet (f i))
  set b := sSup (zeroSet (f i))
  have hpi : proj i = max a (min b (x i)) := rfl
  rw [hpi]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  by_cases h1 : x i ≤ a
  · rw [min_eq_right (h1.trans (hab i)), max_eq_left h1, infDist_Icc_of_le_left (hab i) h1,
      abs_of_nonpos (by linarith)]; linarith
  · push Not at h1
    by_cases h2 : b ≤ x i
    · rw [min_eq_left h2, max_eq_right (hab i), infDist_Icc_of_right_le (hab i) h2,
        abs_of_nonneg (by linarith)]
    · push Not at h2
      rw [min_eq_right h2.le, max_eq_right h1.le, sub_self, abs_zero]
      exact Metric.infDist_nonneg

/-- Uniform attraction of every bounded subset $B \subseteq \mathbb{R}^d$ toward
`triangularAttractor f` under `triangularSol α g`. -/
theorem triangularSol_uniformlyAttracts {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f)
    (hdiss : IsDissipativeVec g) (hnd : IsTriangularNonDegenerate f)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsBounded B) :
    Dynamics.Semigroup.UniformlyAttracts (triangularSol α g) (triangularAttractor f) B := by
  have hab : ∀ i : Fin d, sInf (zeroSet (f i)) ≤ sSup (zeroSet (f i)) := fun i ↦
    (triangular_endpoints_mem hg htri hdiss hnd i).2.2
  have hA_ne : (triangularAttractor f).Nonempty :=
    ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ sInf (zeroSet (f i))), fun i ↦ ⟨le_rfl, hab i⟩⟩
  rcases hB.subset_closedBall 0 with ⟨R₀', hR₀'⟩
  set R₀ : ℝ := max R₀' 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB_sub : B ⊆ closedBall 0 R₀ := hR₀'.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨R, hR_ge, hR_bd⟩ := triangularSol_coord_bound hα hg htri hdiss R₀
  have hR_nn : ∀ i : Fin d, 0 ≤ R i := fun i ↦ le_trans (le_max_right R₀ 0) (hR_ge i)
  have hbdd_ev : ∀ᶠ t in atTop, IsBounded (triangularSol α g t '' B) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := Real.sqrt (∑ i : Fin d, R i ^ 2))).subset ?_
    rintro _ ⟨η, hη, rfl⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (hR_bd η (mem_closedBall_zero_iff.mp (hB_sub hη)) t ht i) 2
  refine Dynamics.Semigroup.uniformlyAttracts_of_tendsto_hausdorffSemidist
    (fun _ ↦ hA_ne) hbdd_ev ?_
  by_cases hd0 : d = 0
  · subst hd0
    have hzero : (fun t : ℝ ↦
        hausdorffSemidist (triangularSol α g t '' B) (triangularAttractor f)) = fun _ ↦ 0 := by
      ext t
      refine le_antisymm (hausdorffSemidist_le_of_forall_le le_rfl ?_)
        (hausdorffSemidist_nonneg _ _)
      rintro y _
      exact (Metric.infDist_zero_of_mem (fun i ↦ Fin.elim0 i)).le
    rw [hzero]; exact tendsto_const_nhds
  · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
    have hm_ex : ∀ i : Fin d, ∃ m > (0 : ℝ), ∀ (η : EuclideanSpace ℝ (Fin d)),
        ‖η‖ ≤ R₀ → ∀ s ≥ (0 : ℝ),
        m ≤ normH h i (fun j ↦ triangularSol α g s η ⟨j.1, j.2.trans i.2⟩) := by
      intro i
      let K : Set (Fin i.1 → ℝ) :=
        Set.pi univ (fun j : Fin i.1 ↦ Icc (-R ⟨j.1, j.2.trans i.2⟩) (R ⟨j.1, j.2.trans i.2⟩))
      obtain ⟨v₀, _, hv₀_min⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_isMinOn
        (⟨0, fun j _ ↦ ⟨neg_nonpos.mpr (hR_nn _), hR_nn _⟩⟩ : K.Nonempty)
        (normH_contDiff hg htri hdiss i).continuous.continuousOn
      exact ⟨normH h i v₀, normH_pos hg htri hdiss i v₀,
        fun η hη s hs ↦ hv₀_min fun j _ ↦ abs_le.mp (hR_bd η hη s hs ⟨j.1, j.2.trans i.2⟩)⟩
    have hγ_ex : ∀ i : Fin d, ∃ γ > (0 : ℝ),
        ∀ (η : EuclideanSpace ℝ (Fin d)), ‖η‖ ≤ R₀ → ∀ t ≥ (0 : ℝ),
        Metric.infDist (triangularSol α g t η i)
          (Icc (sInf (zeroSet (f i))) (sSup (zeroSet (f i)))) ≤
        Real.mittagLefflerOne α (-γ * t ^ α) *
          Metric.infDist (η i) (Icc (sInf (zeroSet (f i))) (sSup (zeroSet (f i)))) := by
      intro i
      obtain ⟨mi, hmi, hmi_bd⟩ := hm_ex i
      have hnd_i := isTriangularNonDegenerate_iff.mp (isNonDegenerateZeros_normF (h := h) hnd) i
      obtain ⟨γi, hγi, hγi_bd⟩ := nonAutonomous_attracts_attractor_bound hα
        (normF_contDiff hg htri hdiss i) (isDissipativeScalar_normF hg htri hdiss i)
        hnd_i hmi hR₀_pos
      rw [zeroSet_normF] at hγi_bd
      refine ⟨γi, hγi, fun η hη t ht ↦ ?_⟩
      have hcoord := (isCaputoVolterraSol_triangular_iff hα.1 hg.continuous htri).mp
        (isCaputoVolterraSol_triangularSol hα hg htri hdiss η)
      have hηi : η i ∈ Icc (-R₀) R₀ := abs_le.mp <|
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i : |η i| ≤ ‖η‖).trans hη
      exact hγi_bd _ _ (η i) (triangularSol_normH_contOn hα hg htri hdiss η i)
        (hmi_bd η hη) hηi (hcoord i) t ht
    classical
    let γvec : Fin d → ℝ := fun i ↦ (hγ_ex i).choose
    set γ : ℝ := Finset.univ.inf' Finset.univ_nonempty γvec
    have hγ_pos : 0 < γ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hγ_ex i).choose_spec.1
    set C : ℝ := Real.sqrt (∑ i : Fin d, (R₀ + |sInf (zeroSet (f i))|) ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ hausdorffSemidist_nonneg _ _) ?_
      (by simpa only [mul_zero] using
        (tendsto_mittagLefflerOne_neg_mul_rpow ⟨hα.1, hα.2.le⟩ hγ_pos).const_mul C)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hE_nn := mittagLefflerOne_neg_rpow_nonneg hα hγ_pos.le ht
    refine hausdorffSemidist_le_of_forall_le (mul_nonneg (Real.sqrt_nonneg _) hE_nn) ?_
    rintro _ ⟨η, hη, rfl⟩
    have hη_le : ‖η‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hB_sub hη)
    refine (infDist_triangularAttractor_le hab _).trans ?_
    have hsum : (∑ i : Fin d,
        Metric.infDist (triangularSol α g t η i)
          (Icc (sInf (zeroSet (f i))) (sSup (zeroSet (f i)))) ^ 2) ≤
        (C * Real.mittagLefflerOne α (-γ * t ^ α)) ^ 2 := by
      have hCsq : C ^ 2 = ∑ i : Fin d, (R₀ + |sInf (zeroSet (f i))|) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [mul_pow, hCsq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 := (hγ_ex i).choose_spec.2 η hη_le t ht
      have hmono := mittagLefflerOne_neg_rpow_mono hα hγ_pos.le
        (Finset.inf'_le γvec (Finset.mem_univ i)) ht
      have hinf_η : Metric.infDist (η i)
          (Icc (sInf (zeroSet (f i))) (sSup (zeroSet (f i)))) ≤
          R₀ + |sInf (zeroSet (f i))| := by
        have hmem : sInf (zeroSet (f i)) ∈
            Icc (sInf (zeroSet (f i))) (sSup (zeroSet (f i))) := ⟨le_rfl, hab i⟩
        refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
        rw [Real.dist_eq]
        have hηi : |η i| ≤ R₀ :=
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i : |η i| ≤ ‖η‖).trans hη_le
        linarith [abs_sub (η i) (sInf (zeroSet (f i)))]
      have h2 : Metric.infDist (triangularSol α g t η i)
          (Icc (sInf (zeroSet (f i))) (sSup (zeroSet (f i)))) ≤
          (R₀ + |sInf (zeroSet (f i))|) * Real.mittagLefflerOne α (-γ * t ^ α) := by
        calc Metric.infDist (triangularSol α g t η i) _
            ≤ Real.mittagLefflerOne α (-(γvec i) * t ^ α) * Metric.infDist (η i) _ := h1
          _ ≤ Real.mittagLefflerOne α (-γ * t ^ α) * (R₀ + |sInf (zeroSet (f i))|) :=
              mul_le_mul hmono hinf_η Metric.infDist_nonneg hE_nn
          _ = (R₀ + |sInf (zeroSet (f i))|) * Real.mittagLefflerOne α (-γ * t ^ α) := mul_comm _ _
      rw [← mul_pow]
      exact pow_le_pow_left₀ Metric.infDist_nonneg h2 2
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hE_nn))

/-- Global attractor and pointwise $t^{-\alpha}$ convergence theorem for $C^1$ dissipative
non-degenerate product-triangular Caputo fractional differential equations in $\mathbb{R}^d$. -/
theorem mainTheorem2 {d : ℕ} {α : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : (i : Fin d) → (Fin i.1 → ℝ) → ℝ} {f : Fin d → ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (htri : IsProductTriangular g h f)
    (hdiss : IsDissipativeVec g) (hnd : IsTriangularNonDegenerate f) :
    Dynamics.Semigroup.IsCompactGlobalAttractor (triangularSol α g) (triangularAttractor f) ∧
    ∀ η : EuclideanSpace ℝ (Fin d), ∃ x₀ ∈ zeroSetVec g,
      Tendsto (fun t ↦ triangularSol α g t η) atTop (𝓝 x₀) ∧
      (η ∉ zeroSetVec g → HasAlgebraicRate α (fun t ↦ triangularSol α g t η) x₀) := by
  constructor
  · rw [Dynamics.Semigroup.isCompactGlobalAttractor_iff]
    exact ⟨isCompact_triangularAttractor f,
      triangularSol_strictlyInvariant hα hg htri hdiss hnd,
      fun D hD ↦ triangularSol_uniformlyAttracts hα hg htri hdiss hnd hD⟩
  · intro η
    obtain ⟨R, hR_ge, hR_bd⟩ := triangularSol_coord_bound hα hg htri hdiss ‖η‖
    have hR_nn : ∀ i : Fin d, 0 ≤ R i := fun i ↦ le_trans (le_max_right _ _) (hR_ge i)
    have hcoord := (isCaputoVolterraSol_triangular_iff hα.1 hg.continuous htri).mp
      (isCaputoVolterraSol_triangularSol hα hg htri hdiss η)
    have hpt : ∀ i : Fin d, ∃ x₀i ∈ zeroSet (f i),
        Tendsto (fun t ↦ triangularSol α g t η i) atTop (𝓝 x₀i) ∧
        (η i ∉ zeroSet (f i) →
          ∃ γ > (0 : ℝ), ∃ L > (0 : ℝ), ∀ t ≥ (0 : ℝ),
            Real.mittagLefflerOne α (-L * t ^ α) * |η i - x₀i| ≤
              |triangularSol α g t η i - x₀i| ∧
            |triangularSol α g t η i - x₀i| ≤
              Real.mittagLefflerOne α (-γ * t ^ α) * |η i - x₀i|) := by
      intro i
      let K : Set (Fin i.1 → ℝ) :=
        Set.pi univ (fun j : Fin i.1 ↦ Icc (-R ⟨j.1, j.2.trans i.2⟩) (R ⟨j.1, j.2.trans i.2⟩))
      have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hK_ne : K.Nonempty := ⟨0, fun j _ ↦ ⟨neg_nonpos.mpr (hR_nn _), hR_nn _⟩⟩
      have hH_cont := (normH_contDiff hg htri hdiss i).continuous.continuousOn (s := K)
      obtain ⟨v_min, _, hv_min⟩ := hK_comp.exists_isMinOn hK_ne hH_cont
      obtain ⟨v_max, _, hv_max⟩ := hK_comp.exists_isMaxOn hK_ne hH_cont
      have hnd_i := isTriangularNonDegenerate_iff.mp (isNonDegenerateZeros_normF (h := h) hnd) i
      obtain ⟨x₀i, hx₀i, htend_i, hrate_i⟩ := nonAutonomous_pointwise_convergence_rate hα
        (normF_contDiff hg htri hdiss i) (isDissipativeScalar_normF hg htri hdiss i) hnd_i
        (triangularSol_normH_contOn hα hg htri hdiss η i) (normH_pos hg htri hdiss i v_min)
        (fun s hs ↦ hv_min fun j _ ↦ abs_le.mp (hR_bd η le_rfl s hs ⟨j.1, j.2.trans i.2⟩))
        (fun s hs ↦ hv_max fun j _ ↦ abs_le.mp (hR_bd η le_rfl s hs ⟨j.1, j.2.trans i.2⟩))
        (hcoord i)
      rw [zeroSet_normF] at hx₀i hrate_i
      exact ⟨x₀i, hx₀i, htend_i, hrate_i⟩
    classical
    let x₀ : EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (hpt i).choose)
    have hx₀_mem : x₀ ∈ zeroSetVec g := by
      rw [zeroSetVec_eq_pi htri hdiss]; exact fun i ↦ (hpt i).choose_spec.1
    have hx₀_tend : Tendsto (fun t ↦ triangularSol α g t η) atTop (𝓝 x₀) :=
      (((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto _).comp
        (tendsto_pi_nhds.mpr fun i ↦ (hpt i).choose_spec.2.1)).congr fun _ ↦ by ext i; rfl
    refine ⟨x₀, hx₀_mem, hx₀_tend, fun hη_not ↦ ?_⟩
    rw [zeroSetVec_eq_pi htri hdiss] at hη_not
    simp only [mem_ofPred_eq, not_forall] at hη_not
    obtain ⟨i₀, hi₀⟩ := hη_not
    let I : Finset (Fin d) := Finset.univ.filter (fun i ↦ η i ∉ zeroSet (f i))
    have hI_ne : I.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    have hrate_I : ∀ i ∈ I, ∃ γ > (0 : ℝ), ∃ L > (0 : ℝ), ∀ t ≥ (0 : ℝ),
        Real.mittagLefflerOne α (-L * t ^ α) * |η i - x₀ i| ≤
          |triangularSol α g t η i - x₀ i| ∧
        |triangularSol α g t η i - x₀ i| ≤
          Real.mittagLefflerOne α (-γ * t ^ α) * |η i - x₀ i| := fun i hi ↦
      (hpt i).choose_spec.2.2 (Finset.mem_filter.mp hi).2
    have hconst_notI : ∀ i : Fin d, η i ∈ zeroSet (f i) →
        x₀ i = η i ∧ ∀ t ≥ (0 : ℝ), triangularSol α g t η i = η i := by
      intro i hi
      obtain ⟨_, _, huniq⟩ := existsUnique_nonAutonomous_dissipative hα
        (normF_contDiff hg htri hdiss i) (isDissipativeScalar_normF hg htri hdiss i)
        (triangularSol_normH_contOn hα hg htri hdiss η i)
        (fun s _ ↦ (normH_pos hg htri hdiss i _).le) (η := η i)
      have heq : ∀ t ≥ (0 : ℝ), triangularSol α g t η i = η i := fun t ht ↦
        (huniq _ (hcoord i) t ht).trans
          (huniq (fun _ ↦ η i)
            (nonAutonomous_const_of_zero (by rwa [← mem_zeroSet, zeroSet_normF])) t ht).symm
      have htend_const : Tendsto (fun t ↦ triangularSol α g t η i) atTop (𝓝 (η i)) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq t ht).symm)
      exact ⟨tendsto_nhds_unique (hpt i).choose_spec.2.1 htend_const, heq⟩
    obtain ⟨_, _, L₀, hL₀, hbd₀⟩ := hrate_I i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩)
    let γfun : Fin d → ℝ := fun i ↦ if hi : i ∈ I then (hrate_I i hi).choose else 1
    set γ : ℝ := I.inf' hI_ne γfun
    have hγ_pos : 0 < γ := (Finset.lt_inf'_iff hI_ne).mpr fun i hi ↦ by
      simp only [γfun, hi, ↓reduceDIte]; exact (hrate_I i hi).choose_spec.1
    have hd₁_pos : 0 < |η i₀ - x₀ i₀| := abs_pos.mpr (sub_ne_zero.mpr fun heq ↦
      hi₀ (heq ▸ (hpt i₀).choose_spec.1))
    have hd₂_pos : 0 < dist η x₀ := lt_of_lt_of_le hd₁_pos <| by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (η - x₀) i₀
    refine hasAlgebraicRate_of_mittagLeffler_bounds hα.1 hα.2 hγ_pos hL₀ hd₁_pos hd₂_pos
      (fun t ht ↦ (hbd₀ t ht).1.trans <| by
        rw [dist_eq_norm]
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using
          PiLp.norm_apply_le (triangularSol α g t η - x₀) i₀)
      (fun t ht ↦ ?_)
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hE_nn := mittagLefflerOne_neg_rpow_nonneg hα hγ_pos.le ht
    have hsum : (∑ i : Fin d, ‖(triangularSol α g t η - x₀) i‖ ^ 2) ≤
        (Real.mittagLefflerOne α (-γ * t ^ α) * dist η x₀) ^ 2 := by
      rw [mul_pow, dist_eq_norm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, PiLp.sub_apply, PiLp.sub_apply]
      by_cases hi : i ∈ I
      · have hγi : γ ≤ (hrate_I i hi).choose := by
          have hle : γ ≤ γfun i := Finset.inf'_le γfun hi
          simp only [γfun, hi, ↓reduceDIte] at hle
          exact hle
        have hmono := mittagLefflerOne_neg_rpow_mono hα hγ_pos.le hγi ht
        have hbd_i : |triangularSol α g t η i - x₀ i| ≤
            Real.mittagLefflerOne α (-γ * t ^ α) * |η i - x₀ i| :=
          ((hrate_I i hi).choose_spec.2.choose_spec.2 t ht).2.trans
            (mul_le_mul_of_nonneg_right hmono (abs_nonneg _))
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hbd_i 2
      · have hmem : η i ∈ zeroSet (f i) := by
          by_contra hnot; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        obtain ⟨hx₀i, hti⟩ := hconst_notI i hmem
        rw [hti t ht, hx₀i, sub_self, abs_zero, zero_pow two_ne_zero]
        positivity
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (mul_nonneg hE_nn dist_nonneg))

/-! ### Part 4: Two-Dimensional Triangular Example and Erratum Disproof -/

/-- Literal two-dimensional vector field $(x(1 - x),\, y(1 - y^2)(1 + x^2))$. -/
noncomputable def example32LiteralVec (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0 * (1 - p 0), p 1 * (1 - p 1 ^ 2) * (1 + p 0 ^ 2)]

/-- First coordinate of `example32LiteralVec`. -/
@[simp]
lemma example32LiteralVec_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    example32LiteralVec p 0 = p 0 * (1 - p 0) := by
  rfl

/-- Second coordinate of `example32LiteralVec`. -/
@[simp]
lemma example32LiteralVec_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    example32LiteralVec p 1 = p 1 * (1 - p 1 ^ 2) * (1 + p 0 ^ 2) := by
  rfl

/-- The literal vector field $(x(1 - x),\, y(1 - y^2)(1 + x^2))$ fails the vector dissipativity
condition: along $(-R, 0)$ with $R \to +\infty$, $\langle p, g(p)\rangle = R^2 + R^3$. -/
theorem example32_literal_not_dissipative : ¬ IsDissipativeVec example32LiteralVec := by
  rw [isDissipativeVec_iff]
  rintro ⟨a, ha, b, hb, hbd⟩
  set R : ℝ := max 1 (a + b + 2)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : a + b + 2 ≤ R := le_max_right _ _
  let p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-R, 0]
  have hp0 : p 0 = -R := rfl
  have hp1 : p 1 = 0 := rfl
  have hnorm : ‖p‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hp0, hp1]
    simp [Real.norm_eq_abs, sq_abs]
  have hinner : inner ℝ p (example32LiteralVec p) = R ^ 2 + R ^ 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, example32LiteralVec_apply_zero,
      example32LiteralVec_apply_one, hp0, hp1]
    ring
  have h := hbd p
  rw [hinner, hnorm] at h
  have hR_sq : 1 ≤ R ^ 2 := by nlinarith
  nlinarith

/-- The zero set of $x \mapsto x(1 - x)$ is $\{0, 1\}$, not $\{-1, 0, 1\}$. -/
theorem example32_literal_zeroSet_fst :
    zeroSet (fun x : ℝ ↦ x * (1 - x)) = ({0, 1} : Set ℝ) := by
  ext x
  simp only [mem_zeroSet, mem_insert_iff, mem_singleton_iff, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (rfl | h); · left; rfl
    · right; linarith
  · rintro (rfl | rfl); · left; rfl
    · right; norm_num

/-- Repaired two-dimensional product-triangular vector field
$(x(1 - x^2),\, y(1 - y^2)(1 + x^2))$. -/
noncomputable def example32Vec (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![p 0 * (1 - p 0 ^ 2), p 1 * (1 - p 1 ^ 2) * (1 + p 0 ^ 2)]

/-- First coordinate of `example32Vec`. -/
@[simp]
lemma example32Vec_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    example32Vec p 0 = p 0 * (1 - p 0 ^ 2) := by
  rfl

/-- Second coordinate of `example32Vec`. -/
@[simp]
lemma example32Vec_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    example32Vec p 1 = p 1 * (1 - p 1 ^ 2) * (1 + p 0 ^ 2) := by
  rfl

/-- Triangular coupling factors $h_1 \equiv 1$ and $h_2(x) = 1 + x^2$ for `example32Vec`. -/
def example32H : (i : Fin 2) → (Fin i.1 → ℝ) → ℝ
  | ⟨0, _⟩ => fun _ ↦ 1
  | ⟨1, _⟩ => fun v ↦ 1 + (v 0) ^ 2

/-- Evaluation of `example32H` at coordinate `0`. -/
@[simp]
lemma example32H_zero (v : Fin 0 → ℝ) : example32H 0 v = 1 := by
  rfl

/-- Evaluation of `example32H` at coordinate `1`. -/
@[simp]
lemma example32H_one (v : Fin 1 → ℝ) : example32H 1 v = 1 + (v 0) ^ 2 := by
  rfl

/-- Diagonal scalar factors $f_1(u) = f_2(u) = u(1 - u^2)$ for `example32Vec`. -/
def example32F : Fin 2 → ℝ → ℝ :=
  fun _ u ↦ u * (1 - u ^ 2)

/-- Evaluation of `example32F`. -/
@[simp]
lemma example32F_apply (i : Fin 2) (u : ℝ) : example32F i u = u * (1 - u ^ 2) := by
  rfl

/-- Function-level characterization of `example32F`. -/
lemma example32F_eq (i : Fin 2) : example32F i = fun u ↦ u * (1 - u ^ 2) := by
  ext u; exact example32F_apply i u

private lemma zeroSet_cubic :
    zeroSet (fun u : ℝ ↦ u * (1 - u ^ 2)) = ({-1, 0, 1} : Set ℝ) := by
  ext u
  simp only [mem_zeroSet, mem_insert_iff, mem_singleton_iff, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (rfl | h)
    · right; left; rfl
    · rcases sq_eq_one_iff.mp h.symm with rfl | rfl
      · right; right; rfl
      · left; rfl
  · rintro (rfl | rfl | rfl) <;> norm_num

private lemma sInf_zeroSet_cubic :
    sInf (zeroSet (fun u : ℝ ↦ u * (1 - u ^ 2))) = -1 := by
  rw [zeroSet_cubic]
  have hleast : IsLeast ({-1, 0, 1} : Set ℝ) (-1) :=
    ⟨by simp, fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> norm_num⟩
  exact hleast.csInf_eq

private lemma sSup_zeroSet_cubic :
    sSup (zeroSet (fun u : ℝ ↦ u * (1 - u ^ 2))) = 1 := by
  rw [zeroSet_cubic]
  have hgreat : IsGreatest ({-1, 0, 1} : Set ℝ) 1 :=
    ⟨by simp, fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> norm_num⟩
  exact hgreat.csSup_eq

/-- Regularity: `example32Vec` is $C^1$. -/
theorem example32Vec_contDiff : ContDiff ℝ 1 example32Vec := by
  have hproj : ∀ i : Fin 2, ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) := fun i ↦
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.contDiff
  have hpi : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦
      ![p 0 * (1 - p 0 ^ 2), p 1 * (1 - p 1 ^ 2) * (1 + p 0 ^ 2)]) := by
    refine contDiff_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simpa using (hproj 0).mul (contDiff_const.sub ((hproj 0).pow 2))
    · simpa using ((hproj 1).mul (contDiff_const.sub ((hproj 1).pow 2))).mul
        (contDiff_const.add ((hproj 0).pow 2))
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

/-- Product-triangular factorization of `example32Vec`. -/
theorem example32Vec_isProductTriangular :
    IsProductTriangular example32Vec example32H example32F := by
  rw [isProductTriangular_iff]
  intro p i
  fin_cases i
  · simp [example32Vec_apply_zero, example32H_zero, example32F_apply]
  · simp only [Fin.mk_one, example32Vec_apply_one, example32H_one, example32F_apply,
      Fin.val_zero, Fin.mk_zero]
    ring

/-- Dissipativity of `example32Vec` with explicit constants $a = 3, b = 1$. -/
theorem example32Vec_isDissipativeVec : IsDissipativeVec example32Vec := by
  rw [isDissipativeVec_iff]
  refine ⟨3, by norm_num, 1, by norm_num, fun p ↦ ?_⟩
  set x : ℝ := p 0
  set y : ℝ := p 1
  have hnorm : ‖p‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, x, y]
  have hinner : inner ℝ p (example32Vec p) =
      x ^ 2 * (1 - x ^ 2) + y ^ 2 * (1 - y ^ 2) * (1 + x ^ 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, example32Vec_apply_zero,
      example32Vec_apply_one, x, y]
    ring
  rw [hinner, hnorm, one_mul]
  by_cases hy : 1 ≤ y ^ 2
  · have h1 : y ^ 2 * (1 - y ^ 2) * x ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) (by linarith))
        (sq_nonneg x)
    nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
  · push Not at hy
    have h2 : y ^ 2 * (1 - y ^ 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (y ^ 2 - 1 / 2)]
    have h3 : y ^ 2 * (1 - y ^ 2) * (1 + x ^ 2) ≤ (1 / 4) * (1 + x ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith [sq_nonneg (x ^ 2 - 9 / 8)]

/-- Non-degeneracy of zeros for the diagonal factors `example32F`. -/
theorem example32F_isTriangularNonDegenerate : IsTriangularNonDegenerate example32F := by
  rw [isTriangularNonDegenerate_iff]
  intro i
  rw [isNonDegenerateZeros_iff, example32F_eq]
  intro u hu
  rw [zeroSet_cubic] at hu
  have hd : deriv (fun w : ℝ ↦ w * (1 - w ^ 2)) u = 1 - 3 * u ^ 2 := by
    have h1 : HasDerivAt (fun w : ℝ ↦ w * (1 - w ^ 2))
        (1 * (1 - u ^ 2) + u * (0 - (2 : ℕ) * u ^ (2 - 1))) u :=
      (hasDerivAt_id u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u))
    rw [h1.deriv]; norm_num; ring
  rw [hd]
  rcases hu with rfl | rfl | rfl <;> norm_num

/-- Explicit characterization of the attractor box `triangularAttractor example32F` as
$[-1, 1] \times [-1, 1]$. -/
theorem example32_attractor_eq :
    triangularAttractor example32F =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (-1) 1 ∧ p 1 ∈ Icc (-1) 1} := by
  ext p
  simp only [mem_triangularAttractor, Fin.forall_fin_two, example32F_eq,
    sInf_zeroSet_cubic, sSup_zeroSet_cubic, mem_ofPred_eq]

/-- Explicit characterization of the equilibrium set `zeroSetVec example32Vec` as the 9-point
lattice $\{-1, 0, 1\} \times \{-1, 0, 1\}$. -/
theorem example32_zeroSetVec_eq :
    zeroSetVec example32Vec =
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ ({-1, 0, 1} : Set ℝ) ∧ p 1 ∈ ({-1, 0, 1} : Set ℝ)} := by
  rw [zeroSetVec_eq_pi example32Vec_isProductTriangular example32Vec_isDissipativeVec]
  ext p
  simp only [mem_ofPred_eq, Fin.forall_fin_two, example32F_eq, zeroSet_cubic]

/-- Complete dynamical characterization of the repaired two-dimensional triangular system
$(x(1 - x^2),\, y(1 - y^2)(1 + x^2))$: $[-1, 1] \times [-1, 1]$ is its compact global attractor,
and every trajectory converges to one of the 9 equilibria in $\{-1, 0, 1\} \times \{-1, 0, 1\}$
at exact algebraic rate $t^{-\alpha}$. -/
theorem example32_repaired {α : ℝ} (hα : α ∈ Ioo 0 1) :
    Dynamics.Semigroup.IsCompactGlobalAttractor (triangularSol α example32Vec)
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (-1) 1 ∧ p 1 ∈ Icc (-1) 1} ∧
    ∀ η : EuclideanSpace ℝ (Fin 2),
      ∃ x₀ ∈ ({p : EuclideanSpace ℝ (Fin 2) |
          p 0 ∈ ({-1, 0, 1} : Set ℝ) ∧ p 1 ∈ ({-1, 0, 1} : Set ℝ)}),
        Tendsto (fun t ↦ triangularSol α example32Vec t η) atTop (𝓝 x₀) ∧
        (η ∉ ({p : EuclideanSpace ℝ (Fin 2) |
            p 0 ∈ ({-1, 0, 1} : Set ℝ) ∧ p 1 ∈ ({-1, 0, 1} : Set ℝ)}) →
          HasAlgebraicRate α (fun t ↦ triangularSol α example32Vec t η) x₀) := by
  have hmain := mainTheorem2 hα example32Vec_contDiff example32Vec_isProductTriangular
    example32Vec_isDissipativeVec example32F_isTriangularNonDegenerate
  rwa [example32_attractor_eq, example32_zeroSetVec_eq] at hmain

end Papers.arxiv_2108_11715
