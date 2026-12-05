module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Marcus, Jay Rosen, "Local and
   uniform moduli of continuity of chi--square processes", arXiv:2106.00542,
   https://arxiv.org/abs/2106.00542, DOI: https://doi.org/10.1214/22-ecp471. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.GaussianIncrementSupremum
public import PaperLib.Probability.StochasticProcess.GaussianRotationalInvariance
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Shared Definitions, Interval Geometry, and Modulus Measurability

This module defines the paper-level objects for Marcus and Rosen (*Local and uniform moduli of
continuity of chi--square processes*, `arXiv:2106.00542`):
- `covKernel`: covariance kernel `U(s, t) = cov[η s, η t; P]`,
- `chiSquareProcess`: chi-square process `Y_k(t) = ∑ i : Fin k, (η i t)^2` (`(1.9mm)`),
- `AreIndependentCopiesOnIcc`: finite family of independent continuous-path Gaussian copies
  indexed by `[0, 1]`,
- `IsNondegenerateInterval`: non-degenerate subintervals `Δ ⊆ [0, 1]` together with shrinking
  subinterval and finite overlapping cover lemmas,
- `pathToCMap`, `localModulusMap`, `uniformModulusSup`, `uniformModulusMap`, and
  `realUniformModulusSup`, together with Borel measurability on `C(Set.Icc (0 : ℝ) 1, ℝ)` via
  second-countability of Euclidean graphs (requiring no continuity or measurability assumption on
  `φ`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2106_00542

/-! ### 1. Covariance Kernel and Chi-Square Processes -/

/-- Covariance kernel `U(s, t) = cov[η s, η t; P]` of a stochastic process `η` under `P`. -/
noncomputable def covKernel {Ω : Type*} [MeasurableSpace Ω]
    (η : ℝ → Ω → ℝ) (P : Measure Ω) (s t : ℝ) : ℝ :=
  cov[η s, η t; P]

/-- Unfolding characterization of `covKernel`. -/
theorem covKernel_def {Ω : Type*} [MeasurableSpace Ω] (η : ℝ → Ω → ℝ) (P : Measure Ω) :
    covKernel η P = fun s t ↦ cov[η s, η t; P] := by
  rfl

@[simp] theorem covKernel_apply {Ω : Type*} [MeasurableSpace Ω]
    (η : ℝ → Ω → ℝ) (P : Measure Ω) (s t : ℝ) :
    covKernel η P s t = cov[η s, η t; P] := by
  rfl

/-- Diagonal values `covKernel η P t t` are variances and hence nonnegative. -/
theorem covKernel_self_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (η : ℝ → Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    0 ≤ covKernel η P t t := by
  rw [covKernel_apply, covariance]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-- Symmetry of the covariance kernel `covKernel`. -/
theorem covKernel_symm {Ω : Type*} [MeasurableSpace Ω]
    (η : ℝ → Ω → ℝ) (P : Measure Ω) (s t : ℝ) :
    covKernel η P s t = covKernel η P t s := by
  simp only [covKernel_apply, covariance_comm]

/-- For a centered square-integrable process, `covKernel η P t t = ∫ ω, (η t ω)^2 ∂P`. -/
theorem covKernel_self_eq_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℝ → Ω → ℝ} {t : ℝ} (hη_mem : MemLp (η t) 2 P) (hη_mean : ∫ ω, η t ω ∂P = 0) :
    covKernel η P t t = ∫ ω, (η t ω) ^ 2 ∂P := by
  rw [covKernel_apply, covariance_self hη_mem.aemeasurable,
    variance_eq_integral hη_mem.aemeasurable, hη_mean]
  simp

/-- Chi-square process of order `k` (`(1.9mm)`): `Y_k(t) = ∑ i : Fin k, η_i(t)^2`. -/
def chiSquareProcess {Ω : Type*} (k : ℕ) (η : Fin k → ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin k, (η i t ω) ^ 2

/-- Unfolding characterization of `chiSquareProcess`. -/
theorem chiSquareProcess_def {Ω : Type*} (k : ℕ) (η : Fin k → ℝ → Ω → ℝ) :
    chiSquareProcess k η = fun t ω ↦ ∑ i : Fin k, (η i t ω) ^ 2 := by
  rfl

@[simp] theorem chiSquareProcess_apply {Ω : Type*} (k : ℕ) (η : Fin k → ℝ → Ω → ℝ)
    (t : ℝ) (ω : Ω) :
    chiSquareProcess k η t ω = ∑ i : Fin k, (η i t ω) ^ 2 := by
  rfl

/-- Chi-square process values are always nonnegative. -/
theorem chiSquareProcess_nonneg {Ω : Type*} (k : ℕ) (η : Fin k → ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    0 ≤ chiSquareProcess k η t ω := by
  rw [chiSquareProcess_apply]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Sample-path continuity of `chiSquareProcess k η` from sample continuity of each copy `η i`. -/
theorem chiSquareProcess_continuousOn {Ω : Type*} {k : ℕ} {η : Fin k → ℝ → Ω → ℝ} {S : Set ℝ}
    (hη_cont : ∀ i : Fin k, ∀ ω, ContinuousOn (fun t ↦ η i t ω) S) (ω : Ω) :
    ContinuousOn (fun t ↦ chiSquareProcess k η t ω) S := by
  have hfun : (fun t ↦ chiSquareProcess k η t ω) = fun t ↦ ∑ i : Fin k, (η i t ω) ^ 2 := by
    ext t; exact chiSquareProcess_apply k η t ω
  rw [hfun]
  exact continuousOn_finsetSum Finset.univ fun i _ ↦ (hη_cont i ω).pow 2

/-- Measurability of `chiSquareProcess k η t` at fixed `t`. -/
theorem chiSquareProcess_measurable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {η : Fin k → ℝ → Ω → ℝ} {t : ℝ} (hη_meas : ∀ i : Fin k, Measurable (η i t)) :
    Measurable (chiSquareProcess k η t) := by
  have hfun : chiSquareProcess k η t = fun ω ↦ ∑ i : Fin k, (η i t ω) ^ 2 := by
    ext ω; exact chiSquareProcess_apply k η t ω
  rw [hfun]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hη_meas i).pow_const 2

/-- Algebraic increment identity `(16.40)` / `(16.40u)` for `chiSquareProcess`:
`Y_k(u) - Y_k(v) = ∑ i, (η_i(u) - η_i(v)) * (2 * η_i(d) + (η_i(u) - η_i(d)) + (η_i(v) - η_i(d)))`.
-/
theorem chiSquareProcess_sub_eq {Ω : Type*} (k : ℕ) (η : Fin k → ℝ → Ω → ℝ)
    (u v d : ℝ) (ω : Ω) :
    chiSquareProcess k η u ω - chiSquareProcess k η v ω =
      ∑ i : Fin k, (η i u ω - η i v ω) *
        (2 * η i d ω + (η i u ω - η i d ω) + (η i v ω - η i d ω)) := by
  simp only [chiSquareProcess_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### 2. Independent Continuous Gaussian Copies on `[0, 1]` -/

/-- `AreIndependentCopiesOnIcc P k η₀ η` holds when `η 0, ..., η (k - 1)` are mutually
independent Gaussian processes on `[0, 1]` with measurable coordinates, continuous sample paths on
`[0, 1]`, and the same `[0, 1]`-path-space law as `η₀`. -/
def AreIndependentCopiesOnIcc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (k : ℕ) (η₀ : ℝ → Ω → ℝ) (η : Fin k → ℝ → Ω → ℝ) : Prop :=
  (∀ i : Fin k, IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η i t) P) ∧
    iIndepFun (fun i ω (t : Set.Icc (0 : ℝ) 1) ↦ η i t.1 ω) P ∧
    (∀ i : Fin k, ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η i t)) ∧
    (∀ i : Fin k, ∀ ω, ContinuousOn (fun t ↦ η i t ω) (Set.Icc (0 : ℝ) 1)) ∧
    (∀ i : Fin k, P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η i t.1 ω) =
      P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η₀ t.1 ω))

/-- Characterization of `AreIndependentCopiesOnIcc`. -/
@[simp] theorem areIndependentCopiesOnIcc_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (k : ℕ) (η₀ : ℝ → Ω → ℝ) (η : Fin k → ℝ → Ω → ℝ) :
    AreIndependentCopiesOnIcc P k η₀ η ↔
      (∀ i : Fin k, IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η i t) P) ∧
        iIndepFun (fun i ω (t : Set.Icc (0 : ℝ) 1) ↦ η i t.1 ω) P ∧
        (∀ i : Fin k, ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η i t)) ∧
        (∀ i : Fin k, ∀ ω, ContinuousOn (fun t ↦ η i t ω) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ i : Fin k, P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η i t.1 ω) =
          P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η₀ t.1 ω)) := by
  rfl

/-- Product-space realization of a reference process `η₀` and `k` independent copies sharing
its distribution on `[0, 1]`. -/
theorem exists_areIndependentCopiesOnIcc {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {η₀ : ℝ → Ω₀ → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P₀)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (k : ℕ) :
    let Ω := Fin (k + 1) → Ω₀
    let P : Measure Ω := Measure.pi fun _ ↦ P₀
    let η₀' : ℝ → Ω → ℝ := fun t ω ↦ η₀ t (ω 0)
    let η : Fin k → ℝ → Ω → ℝ := fun i t ω ↦ η₀ t (ω i.succ)
    IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀' t) P ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀' t)) ∧
      (∀ ω, ContinuousOn (fun t ↦ η₀' t ω) (Set.Icc (0 : ℝ) 1)) ∧
      AreIndependentCopiesOnIcc P k η₀' η ∧
      P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η₀' t.1 ω) =
        P₀.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η₀ t.1 ω) := by
  intro Ω P η₀' η
  let μ : Fin (k + 1) → Measure Ω₀ := fun _ ↦ P₀
  have hmp : ∀ j : Fin (k + 1), MeasurePreserving (fun ω : Ω ↦ ω j) P P₀ :=
    fun j ↦ measurePreserving_eval μ j
  have hpath_meas : Measurable (fun (ω₀ : Ω₀) (t : Set.Icc (0 : ℝ) 1) ↦ η₀ t.1 ω₀) :=
    measurable_pi_iff.mpr fun t ↦ hη₀_meas t.1 t.2
  have hlaw_j : ∀ j : Fin (k + 1),
      P.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η₀ t.1 (ω j)) =
        P₀.map (fun (ω₀ : Ω₀) (t : Set.Icc (0 : ℝ) 1) ↦ η₀ t.1 ω₀) := by
    intro j
    have hcomp : (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ η₀ t.1 (ω j)) =
        (fun (ω₀ : Ω₀) (t : Set.Icc (0 : ℝ) 1) ↦ η₀ t.1 ω₀) ∘ (fun ω : Ω ↦ ω j) := rfl
    rw [hcomp, ← Measure.map_map hpath_meas (measurable_pi_apply j), (hmp j).map_eq]
  have hgauss_j : ∀ j : Fin (k + 1),
      IsGaussianProcess (fun (t : Set.Icc (0 : ℝ) 1) (ω : Ω) ↦ η₀ t.1 (ω j)) P := by
    intro j
    refine ⟨fun I ↦ ?_⟩
    have hg := hη₀_gauss.hasGaussianLaw I
    let g : Ω₀ → I → ℝ := fun ω₀ ↦ I.restrict (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t.1 ω₀)
    have hg_meas : Measurable g := (Finset.measurable_restrict I).comp hpath_meas
    have hcomp : (fun ω : Ω ↦ I.restrict (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t.1 (ω j))) =
        g ∘ (fun ω : Ω ↦ ω j) := rfl
    refine ⟨(hg_meas.comp (measurable_pi_apply j)).aemeasurable, ?_⟩
    rw [hcomp, ← Measure.map_map hg_meas (measurable_pi_apply j), (hmp j).map_eq]
    exact hg.isGaussian_map
  have hind_full :
      iIndepFun (fun (j : Fin (k + 1)) (ω : Ω) (t : Set.Icc (0 : ℝ) 1) ↦ η₀ t.1 (ω j)) P :=
    iIndepFun_pi (μ := μ) fun _ ↦ hpath_meas.aemeasurable
  refine ⟨hgauss_j 0, fun t ht ↦ (hη₀_meas t ht).comp (measurable_pi_apply 0),
    fun ω ↦ hη₀_cont (ω 0), ?_, hlaw_j 0⟩
  rw [areIndependentCopiesOnIcc_iff]
  refine ⟨fun i ↦ hgauss_j i.succ, ?_,
    fun i t ht ↦ (hη₀_meas t ht).comp (measurable_pi_apply i.succ),
    fun i ω ↦ hη₀_cont (ω i.succ), fun i ↦ (hlaw_j i.succ).trans (hlaw_j 0).symm⟩
  exact hind_full.precomp (Fin.succ_injective k)

/-! ### 3. Non-Degenerate Subintervals of `[0, 1]` -/

/-- A non-degenerate interval contained in `[0, 1]`. -/
def IsNondegenerateInterval (Δ : Set ℝ) : Prop :=
  Δ ⊆ Set.Icc (0 : ℝ) 1 ∧ Set.OrdConnected Δ ∧ Δ.Nontrivial

/-- Characterization of `IsNondegenerateInterval`. -/
@[simp] theorem isNondegenerateInterval_iff (Δ : Set ℝ) :
    IsNondegenerateInterval Δ ↔
      Δ ⊆ Set.Icc (0 : ℝ) 1 ∧ Set.OrdConnected Δ ∧ Δ.Nontrivial := by
  rfl

/-- Every non-degenerate interval is nonempty. -/
theorem IsNondegenerateInterval.nonempty {Δ : Set ℝ} (hΔ : IsNondegenerateInterval Δ) :
    Δ.Nonempty :=
  ((isNondegenerateInterval_iff Δ).mp hΔ).2.2.nonempty

/-- Closed subinterval `[a, b] ⊆ [0, 1]` with `a < b` is non-degenerate. -/
theorem isNondegenerateInterval_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsNondegenerateInterval (Set.Icc a b) := by
  refine (isNondegenerateInterval_iff _).mpr ⟨fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans hb⟩,
    Set.ordConnected_Icc, ?_⟩
  exact ⟨a, Set.left_mem_Icc.mpr hab.le, b, Set.right_mem_Icc.mpr hab.le, hab.ne⟩

/-- Inside any non-degenerate interval `Δ ⊆ [0, 1]`, any point `d ∈ Δ` is contained in a
non-degenerate closed subinterval `Set.Icc a b ⊆ Δ` of length `b - a ≤ r` for any `r > 0`. -/
theorem IsNondegenerateInterval.exists_closed_subinterval_containing {Δ : Set ℝ}
    (hΔ : IsNondegenerateInterval Δ) {d : ℝ} (hd : d ∈ Δ) {r : ℝ} (hr : 0 < r) :
    ∃ a b : ℝ, a < b ∧ b - a ≤ r ∧ d ∈ Set.Icc a b ∧ Set.Icc a b ⊆ Δ := by
  obtain ⟨hsub, hord, x, hx, y, hy, hxy⟩ := (isNondegenerateInterval_iff Δ).mp hΔ
  rcases ne_or_eq d x with hdx | rfl
  · rcases lt_or_gt_of_ne hdx with hlt | hgt
    · refine ⟨d, min x (d + r), lt_min hlt (by linarith), ?_,
        ⟨le_rfl, (lt_min hlt (by linarith)).le⟩, ?_⟩
      · linarith [min_le_right x (d + r)]
      · intro z hz
        exact hord.out hd hx ⟨hz.1, hz.2.trans (min_le_left x (d + r))⟩
    · refine ⟨max x (d - r), d, max_lt hgt (by linarith), ?_,
        ⟨(max_lt hgt (by linarith)).le, le_rfl⟩, ?_⟩
      · linarith [le_max_right x (d - r)]
      · intro z hz
        exact hord.out hx hd ⟨(le_max_left x (d - r)).trans hz.1, hz.2⟩
  · rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine ⟨d, min y (d + r), lt_min hlt (by linarith), ?_,
        ⟨le_rfl, (lt_min hlt (by linarith)).le⟩, ?_⟩
      · linarith [min_le_right y (d + r)]
      · intro z hz
        exact hord.out hd hy ⟨hz.1, hz.2.trans (min_le_left y (d + r))⟩
    · refine ⟨max y (d - r), d, max_lt hgt (by linarith), ?_,
        ⟨(max_lt hgt (by linarith)).le, le_rfl⟩, ?_⟩
      · linarith [le_max_right y (d - r)]
      · intro z hz
        exact hord.out hy hd ⟨(le_max_left y (d - r)).trans hz.1, hz.2⟩

/-- Overlapping dyadic-grid partition of a non-degenerate interval `Δ ⊆ [0, 1]`: for `n ≥ 1`, the
pieces `J m = Δ ∩ [m / (2n), (m + 2) / (2n)]` (`m < 2n`) have diameter `≤ 1 / n`, remain
non-degenerate whenever nontrivial, and cover every distinct pair `u, v ∈ Δ` with
`|u - v| ≤ 1 / (2n)`. -/
theorem IsNondegenerateInterval.exists_fin_cover {Δ : Set ℝ} (hΔ : IsNondegenerateInterval Δ)
    {n : ℕ} (hn : 0 < n) :
    let J : ℕ → Set ℝ := fun m ↦
      Δ ∩ Set.Icc ((m : ℝ) / (2 * (n : ℝ))) (((m : ℝ) + 2) / (2 * (n : ℝ)))
    (∀ m, J m ⊆ Δ) ∧
      (∀ m, (J m).Nontrivial → IsNondegenerateInterval (J m)) ∧
      (∀ m, Metric.diam (J m) ≤ 1 / (n : ℝ)) ∧
      (∀ u ∈ Δ, ∀ v ∈ Δ, u ≠ v → |u - v| ≤ 1 / (2 * (n : ℝ)) →
        ∃ m < 2 * n, u ∈ J m ∧ v ∈ J m ∧ (J m).Nontrivial) := by
  intro J
  obtain ⟨hΔ_sub, hΔ_ord, _⟩ := (isNondegenerateInterval_iff Δ).mp hΔ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun _ ↦ Set.inter_subset_left, ?_, ?_, ?_⟩
  · intro m hm_nt
    refine (isNondegenerateInterval_iff _).mpr ⟨Set.inter_subset_left.trans hΔ_sub,
      hΔ_ord.inter Set.ordConnected_Icc, hm_nt⟩
  · intro m
    have hdiam_Icc :
        Metric.diam (Set.Icc ((m : ℝ) / (2 * (n : ℝ))) (((m : ℝ) + 2) / (2 * (n : ℝ)))) ≤
          1 / (n : ℝ) := by
      have hle : (m : ℝ) / (2 * (n : ℝ)) ≤ ((m : ℝ) + 2) / (2 * (n : ℝ)) := by
        gcongr; linarith
      rw [Real.diam_Icc hle]
      have heq : ((m : ℝ) + 2) / (2 * (n : ℝ)) - (m : ℝ) / (2 * (n : ℝ)) = 1 / (n : ℝ) := by
        field_simp; ring
      exact heq.le
    exact (Metric.diam_mono Set.inter_subset_right (Metric.isBounded_Icc _ _)).trans hdiam_Icc
  · intro u hu v hv huv hdist
    let a : ℝ := min u v
    let b : ℝ := max u v
    have hab_lt : a < b := min_lt_max.mpr huv
    have ha_mem : a ∈ Δ := by rcases min_choice u v with h | h <;> simp [a, h, hu, hv]
    have hb_mem : b ∈ Δ := by rcases max_choice u v with h | h <;> simp [b, h, hu, hv]
    have ha0 : 0 ≤ a := (hΔ_sub ha_mem).1
    have hb1 : b ≤ 1 := (hΔ_sub hb_mem).2
    have ha_lt1 : a < 1 := hab_lt.trans_le hb1
    have hba_le : b - a ≤ 1 / (2 * (n : ℝ)) := by
      have habs : |u - v| = b - a := by
        dsimp [a, b]
        rcases le_total u v with h | h
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), min_eq_left h, max_eq_right h]
        · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h, max_eq_left h]
      exact habs ▸ hdist
    let m : ℕ := Nat.floor (2 * (n : ℝ) * a)
    have hm_lt : m < 2 * n := by
      rw [Nat.floor_lt (by positivity)]
      have hmul : 2 * (n : ℝ) * a < 2 * (n : ℝ) * 1 :=
        mul_lt_mul_of_pos_left ha_lt1 (by positivity)
      simpa using hmul
    have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) * a := Nat.floor_le (by positivity)
    have hm_gt : 2 * (n : ℝ) * a < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hden_pos : 0 < 2 * (n : ℝ) := by positivity
    have ha_ge : (m : ℝ) / (2 * (n : ℝ)) ≤ a := (div_le_iff₀ hden_pos).mpr (by linarith)
    have hb_le : b ≤ ((m : ℝ) + 2) / (2 * (n : ℝ)) := by
      have ha_lt_m1 : a < ((m : ℝ) + 1) / (2 * (n : ℝ)) := (lt_div_iff₀ hden_pos).mpr (by linarith)
      have heq : ((m : ℝ) + 1) / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) =
          ((m : ℝ) + 2) / (2 * (n : ℝ)) := by ring
      linarith
    have ha_in : a ∈ J m := ⟨ha_mem, ha_ge, hab_lt.le.trans hb_le⟩
    have hb_in : b ∈ J m := ⟨hb_mem, ha_ge.trans hab_lt.le, hb_le⟩
    have hu_in : u ∈ J m := by
      rcases le_total u v with h | h
      · simpa [a, min_eq_left h] using ha_in
      · simpa [b, max_eq_left h] using hb_in
    have hv_in : v ∈ J m := by
      rcases le_total u v with h | h
      · simpa [b, max_eq_right h] using hb_in
      · simpa [a, min_eq_right h] using ha_in
    exact ⟨m, hm_lt, hu_in, hv_in, ⟨u, hu_in, v, hv_in, huv⟩⟩

/-! ### 4. Continuous-Path Lifting and Measurable Modulus Functionals -/

/-- Lift a continuous-on function on `[0, 1]` to `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
noncomputable def pathToCMap (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨(Set.Icc (0 : ℝ) 1).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩

@[simp] theorem pathToCMap_apply (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (t : Set.Icc (0 : ℝ) 1) :
    pathToCMap f hf t = f t.1 := by
  rfl

/-- `pathToCMap` commutes with finite real linear combinations. -/
theorem pathToCMap_finset_sum_smul {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (X : ι → ℝ → ℝ) (hX : ∀ i ∈ s, ContinuousOn (X i) (Set.Icc (0 : ℝ) 1))
    (hsum : ContinuousOn (fun t ↦ ∑ i ∈ s, v i * X i t) (Set.Icc (0 : ℝ) 1)) :
    pathToCMap (fun t ↦ ∑ i ∈ s, v i * X i t) hsum =
      ∑ i ∈ s.attach, v i.1 • pathToCMap (X i.1) (hX i.1 i.2) := by
  ext t
  simp only [pathToCMap_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact (Finset.sum_attach s (fun i ↦ v i * X i t.1)).symm

/-- `pathToCMap` commutes with `Fin k` linear combinations. -/
theorem pathToCMap_fin_sum_smul {k : ℕ} (v : Fin k → ℝ) (X : Fin k → ℝ → ℝ)
    (hX : ∀ i : Fin k, ContinuousOn (X i) (Set.Icc (0 : ℝ) 1))
    (hsum : ContinuousOn (fun t ↦ ∑ i : Fin k, v i * X i t) (Set.Icc (0 : ℝ) 1)) :
    pathToCMap (fun t ↦ ∑ i : Fin k, v i * X i t) hsum =
      ∑ i : Fin k, v i • pathToCMap (X i) (hX i) := by
  ext t
  simp

/-- Pointwise normalized increment ratio `(f t - f 0) / φ t` on `(0, 1]`, padded with `⊥` outside
`(0, 1]`. -/
noncomputable def localRatio (φ : ℝ → ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) : EReal :=
  if ht : t ∈ Set.Ioc (0 : ℝ) 1 then
    (((f ⟨t, Set.Ioc_subset_Icc_self ht⟩ - f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) /
      φ t : ℝ) : EReal)
  else ⊥

/-- Unfolding characterization of `localRatio`. -/
theorem localRatio_def (φ : ℝ → ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) :
    localRatio φ f t =
      if ht : t ∈ Set.Ioc (0 : ℝ) 1 then
        (((f ⟨t, Set.Ioc_subset_Icc_self ht⟩ - f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) /
          φ t : ℝ) : EReal)
      else ⊥ := by
  rfl

@[simp] theorem localRatio_of_mem {φ : ℝ → ℝ} {f : C(Set.Icc (0 : ℝ) 1, ℝ)} {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    localRatio φ f t =
      (((f ⟨t, Set.Ioc_subset_Icc_self ht⟩ - f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) /
        φ t : ℝ) : EReal) := by
  rw [localRatio_def, dite_eq_left ht]

/-- `EReal`-valued local modulus functional `f ↦ limsup_{t → 0⁺} (f t - f 0) / φ t` on
`C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
noncomputable def localModulusMap (φ : ℝ → ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : EReal :=
  Filter.limsup (localRatio φ f) (nhdsWithin 0 (Set.Ioi 0))

/-- Unfolding characterization of `localModulusMap`. -/
theorem localModulusMap_def (φ : ℝ → ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    localModulusMap φ f = Filter.limsup (localRatio φ f) (nhdsWithin 0 (Set.Ioi 0)) := by
  rfl

/-- Agreement between `localModulusMap φ (pathToCMap f hf)` and the raw `ℝ`-to-`EReal` limsup. -/
theorem localModulusMap_pathToCMap (φ : ℝ → ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    localModulusMap φ (pathToCMap f hf) =
      Filter.limsup (fun t ↦ (((f t - f 0) / φ t : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0)) := by
  rw [localModulusMap_def]
  refine Filter.limsup_congr ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  simp [localRatio_of_mem ht]

/-- Real-valued uniform increment supremum over `u, v ∈ Δ` with `|u - v| ≤ h`. -/
noncomputable def realUniformModulusSup (φ : ℝ → ℝ) (Δ : Set ℝ) (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (f u - f v) / φ |u - v|}

/-- Unfolding characterization of `realUniformModulusSup`. -/
theorem realUniformModulusSup_def (φ : ℝ → ℝ) (Δ : Set ℝ) (f : ℝ → ℝ) (h : ℝ) :
    realUniformModulusSup φ Δ f h =
      sSup {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (f u - f v) / φ |u - v|} := by
  rfl

/-- Nonnegativity of `realUniformModulusSup` when `Δ` is nonempty and `h ≥ 0` (witnessed by
the diagonal pair `(u, u)` where the numerator vanishes). -/
theorem realUniformModulusSup_nonneg (φ : ℝ → ℝ) {Δ : Set ℝ} (hΔ : Δ.Nonempty)
    (f : ℝ → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ realUniformModulusSup φ Δ f h := by
  obtain ⟨u, hu⟩ := hΔ
  refine Real.sSup_nonneg' ⟨0, ?_, le_rfl⟩
  exact ⟨u, hu, u, hu, by simpa using hh, by simp⟩

/-- `EReal`-valued uniform increment supremum on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
noncomputable def uniformModulusSup (φ : ℝ → ℝ) (Δ : Set ℝ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h : ℝ) : EReal :=
  ⨆ (p : ℝ × ℝ) (_ : p.1 ∈ Δ ∧ p.2 ∈ Δ ∧ |p.1 - p.2| ≤ h),
    if h1 : p.1 ∈ Set.Icc (0 : ℝ) 1 then
      if h2 : p.2 ∈ Set.Icc (0 : ℝ) 1 then
        (((f ⟨p.1, h1⟩ - f ⟨p.2, h2⟩) / φ |p.1 - p.2| : ℝ) : EReal)
      else ⊥
    else ⊥

/-- Unfolding characterization of `uniformModulusSup`. -/
theorem uniformModulusSup_def (φ : ℝ → ℝ) (Δ : Set ℝ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (h : ℝ) :
    uniformModulusSup φ Δ f h =
      ⨆ (p : ℝ × ℝ) (_ : p.1 ∈ Δ ∧ p.2 ∈ Δ ∧ |p.1 - p.2| ≤ h),
        if h1 : p.1 ∈ Set.Icc (0 : ℝ) 1 then
          if h2 : p.2 ∈ Set.Icc (0 : ℝ) 1 then
            (((f ⟨p.1, h1⟩ - f ⟨p.2, h2⟩) / φ |p.1 - p.2| : ℝ) : EReal)
          else ⊥
        else ⊥ := by
  rfl

/-- `EReal`-valued limit of `uniformModulusSup` as `h → 0⁺` via countable dyadic scales
`1 / (n + 1)`. -/
noncomputable def uniformModulusMap (φ : ℝ → ℝ) (Δ : Set ℝ)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : EReal :=
  ⨅ n : ℕ, uniformModulusSup φ Δ f (1 / ((n : ℝ) + 1))

/-- Unfolding characterization of `uniformModulusMap`. -/
theorem uniformModulusMap_def (φ : ℝ → ℝ) (Δ : Set ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    uniformModulusMap φ Δ f = ⨅ n : ℕ, uniformModulusSup φ Δ f (1 / ((n : ℝ) + 1)) := by
  rfl

private lemma exists_dense_seq_of_secondCountable {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] {S : Set α} (hS : S.Nonempty) :
    ∃ x : ℕ → S, DenseRange x := by
  have : TopologicalSpace.SeparableSpace S := inferInstance
  obtain ⟨D, hD_count, hD_sub, hS_clos⟩ := TopologicalSpace.exists_countable_dense_subset S
  have hD_ne : D.Nonempty := by
    obtain ⟨a, haS⟩ := hS
    have ha_cl := hS_clos haS
    rw [_root_.mem_closure_iff] at ha_cl
    obtain ⟨b, _, hbD⟩ := ha_cl Set.univ isOpen_univ trivial
    exact ⟨b, hbD⟩
  obtain ⟨x, hx_range⟩ := hD_count.exists_eq_range hD_ne
  refine ⟨fun k ↦ ⟨x k, hD_sub (hx_range ▸ Set.mem_range_self k)⟩, ?_⟩
  rw [denseRange_iff_closure_range]
  ext ⟨a, haS⟩
  simp only [Set.mem_univ, iff_true]
  rw [_root_.mem_closure_iff]
  intro U hU haU
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  have ha_cl := hS_clos haS
  rw [_root_.mem_closure_iff] at ha_cl
  obtain ⟨b, hbV, hbD⟩ := ha_cl V hV haU
  rw [hx_range] at hbD
  obtain ⟨k, rfl⟩ := hbD
  exact ⟨⟨x k, hD_sub (hx_range ▸ Set.mem_range_self k)⟩, hbV, ⟨k, rfl⟩⟩

private lemma ereal_le_of_sub_pos_le {x : ℝ} {M : EReal}
    (h : ∀ ε > 0, ((x - ε : ℝ) : EReal) ≤ M) : (x : EReal) ≤ M := by
  cases M with
  | bot =>
    have h1 : ((x - 1 : ℝ) : EReal) ≤ ⊥ := h 1 zero_lt_one
    exact absurd (le_bot_iff.mp h1) (EReal.coe_ne_bot _)
  | top => exact le_top
  | coe m =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle := EReal.coe_le_coe_iff.mp (h ε hε)
    linarith

private lemma iSup_continuousOn_eq_iSup_dense {α : Type*} [TopologicalSpace α]
    {S : Set α} {x : ℕ → S} (hx_dense : DenseRange x)
    {g : α → ℝ} (hg : ContinuousOn g S) :
    (⨆ a ∈ S, (g a : EReal)) = ⨆ k : ℕ, (g (x k).1 : EReal) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a haS ↦ ereal_le_of_sub_pos_le fun ε hε ↦ ?_
    have hopen : IsOpen {y : S | g a - ε < g y.1} :=
      isOpen_lt continuous_const hg.domRestrict
    obtain ⟨k, hk⟩ := hx_dense.exists_mem_open hopen ⟨⟨a, haS⟩, by simp [hε]⟩
    change g a - ε < g (x k).1 at hk
    exact (EReal.coe_le_coe_iff.mpr hk.le).trans (le_iSup (fun m ↦ (g (x m).1 : EReal)) k)
  · exact iSup_le fun k ↦
      le_iSup₂ (f := fun a (_ : a ∈ S) ↦ (g a : EReal)) (x k).1 (x k).2

/-- **Borel measurability of `localModulusMap`**: whenever `φ` is positive on `(0, δ]` for some
`δ > 0`, `localModulusMap φ` is Borel measurable on `C(Set.Icc (0 : ℝ) 1, ℝ)`. No continuity or
measurability assumption on `φ` is needed. -/
theorem measurable_localModulusMap {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ : ∀ t ∈ Set.Ioc (0 : ℝ) δ, 0 < φ t) :
    Measurable (localModulusMap φ) := by
  let δ₀ : ℝ := min δ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ zero_lt_one
  let r : ℕ → ℝ := fun n ↦ min δ₀ (1 / ((n : ℝ) + 1))
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ lt_min hδ₀ (by positivity)
  have hr_le1 : ∀ n : ℕ, r n ≤ 1 := fun n ↦ (min_le_left _ _).trans (min_le_right _ _)
  have hr_leδ : ∀ n : ℕ, r n ≤ δ := fun n ↦ (min_le_left _ _).trans (min_le_left _ _)
  let S : ℕ → Set (ℝ × ℝ) := fun n ↦ (fun t ↦ (t, φ t)) '' Set.Ioo (0 : ℝ) (r n)
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦
    ⟨(r n / 2, φ (r n / 2)), r n / 2, ⟨half_pos (hr_pos n), half_lt_self (hr_pos n)⟩, rfl⟩
  choose x hx_dense using fun n ↦ exists_dense_seq_of_secondCountable (hS_ne n)
  have hx_pt : ∀ n k, ∃ t ∈ Set.Ioo (0 : ℝ) (r n), (x n k).1 = (t, φ t) := fun n k ↦ by
    obtain ⟨t, ht, hteq⟩ := (x n k).2; exact ⟨t, ht, hteq.symm⟩
  choose q hq_mem hq_eq using hx_pt
  have hbasis : ∀ (n : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)),
      (⨆ t ∈ Set.Ioo (0 : ℝ) (r n), localRatio φ f t) =
        ⨆ k : ℕ, localRatio φ f (q n k) := by
    intro n f
    let g : ℝ × ℝ → ℝ := fun p ↦
      (f (Set.projIcc (0 : ℝ) 1 zero_le_one p.1) -
        f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) / p.2
    have hg_cont : ContinuousOn g (S n) := by
      have hsub : S n ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ) := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨⟨ht.1.le, ht.2.le.trans (hr_le1 n)⟩, hφ t ⟨ht.1, ht.2.le.trans (hr_leδ n)⟩⟩
      have hcont_num : ContinuousOn
          (fun p : ℝ × ℝ ↦
            f (Set.projIcc (0 : ℝ) 1 zero_le_one p.1) -
              f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) :=
        ((f.continuous.comp (continuous_projIcc.comp continuous_fst)).sub
          continuous_const).continuousOn
      exact (hcont_num.div continuousOn_snd fun p hp ↦ (hp.2 : 0 < p.2).ne').mono hsub
    have hsup := iSup_continuousOn_eq_iSup_dense (hx_dense n) hg_cont
    have hlhs : (⨆ t ∈ Set.Ioo (0 : ℝ) (r n), localRatio φ f t) = ⨆ p ∈ S n, (g p : EReal) := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun t ht ↦ ?_
        have ht1 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans (hr_le1 n)⟩
        rw [localRatio_of_mem ht1]
        have hg_eq : g (t, φ t) =
            (f ⟨t, Set.Ioc_subset_Icc_self ht1⟩ - f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) /
              φ t := by
          dsimp only [g]
          rw [Set.projIcc_of_mem zero_le_one (Set.Ioc_subset_Icc_self ht1)]
        rw [← hg_eq]
        exact le_iSup₂ (f := fun p (_ : p ∈ S n) ↦ (g p : EReal)) (t, φ t) ⟨t, ht, rfl⟩
      · refine iSup₂_le ?_
        rintro _ ⟨t, ht, rfl⟩
        have ht1 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans (hr_le1 n)⟩
        have hg_eq : g (t, φ t) =
            (f ⟨t, Set.Ioc_subset_Icc_self ht1⟩ - f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) /
              φ t := by
          dsimp only [g]
          rw [Set.projIcc_of_mem zero_le_one (Set.Ioc_subset_Icc_self ht1)]
        rw [hg_eq, ← localRatio_of_mem ht1]
        exact le_iSup₂ (f := fun t (_ : t ∈ Set.Ioo (0 : ℝ) (r n)) ↦ localRatio φ f t) t ht
    have hrhs : (⨆ k : ℕ, (g (x n k).1 : EReal)) = ⨆ k : ℕ, localRatio φ f (q n k) := by
      refine iSup_congr fun k ↦ ?_
      have hk1 : q n k ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨(hq_mem n k).1, (hq_mem n k).2.le.trans (hr_le1 n)⟩
      rw [hq_eq n k, localRatio_of_mem hk1]
      dsimp only [g]
      rw [Set.projIcc_of_mem zero_le_one (Set.Ioc_subset_Icc_self hk1)]
    exact hlhs.trans (hsup.trans hrhs)
  have hrep : ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ),
      localModulusMap φ f = ⨅ n : ℕ, ⨆ k : ℕ, localRatio φ f (q n k) := by
    intro f
    rw [localModulusMap_def]
    have hbasis_lim :
        Filter.limsup (localRatio φ f) (nhdsWithin 0 (Set.Ioi 0)) =
          ⨅ n : ℕ, ⨆ t ∈ Set.Ioo (0 : ℝ) (r n), localRatio φ f t := by
      refine le_antisymm ?_ ?_
      · refine le_iInf fun n ↦ Filter.limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [Ioo_mem_nhdsGT (hr_pos n)] with t ht
        exact le_iSup₂ (f := fun t (_ : t ∈ Set.Ioo (0 : ℝ) (r n)) ↦ localRatio φ f t) t ht
      · rw [Filter.limsup_eq]
        refine le_sInf fun a ha ↦ ?_
        obtain ⟨ε, hε, hle⟩ := Metric.mem_nhdsWithin_iff.mp ha
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        refine iInf_le_of_le n (iSup₂_le fun t ht ↦ hle ⟨?_, ht.1⟩)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact lt_trans ht.2 (lt_of_le_of_lt (min_le_right _ _) (by simpa [one_div] using hn))
    rw [hbasis_lim]
    exact iInf_congr fun n ↦ hbasis n f
  have hfun : localModulusMap φ =
      fun f ↦ ⨅ n : ℕ, ⨆ k : ℕ, localRatio φ f (q n k) := funext hrep
  rw [hfun]
  refine Measurable.iInf fun n ↦ Measurable.iSup fun k ↦ ?_
  have hq1 : q n k ∈ Set.Ioc (0 : ℝ) 1 := ⟨(hq_mem n k).1, (hq_mem n k).2.le.trans (hr_le1 n)⟩
  have hratio : (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ localRatio φ f (q n k)) =
      fun f ↦
        (((f ⟨q n k, Set.Ioc_subset_Icc_self hq1⟩ - f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) /
          φ (q n k) : ℝ) : EReal) := by
    ext f; exact localRatio_of_mem hq1
  rw [hratio]
  exact measurable_coe_real_ereal.comp
    (((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).div_const _)

/-- **Borel measurability of `uniformModulusMap`**: whenever `Δ ⊆ [0, 1]` is nonempty and `φ` is
positive on `[0, 1]`, `uniformModulusMap φ Δ` is Borel measurable on `C(Set.Icc (0 : ℝ) 1, ℝ)`.
No continuity or measurability assumption on `φ` is needed. -/
theorem measurable_uniformModulusMap {φ : ℝ → ℝ} {Δ : Set ℝ}
    (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t) :
    Measurable (uniformModulusMap φ Δ) := by
  let T : ℕ → Set (ℝ × ℝ) :=
    fun n ↦ {p : ℝ × ℝ | p.1 ∈ Δ ∧ p.2 ∈ Δ ∧ |p.1 - p.2| ≤ 1 / ((n : ℝ) + 1)}
  let S : ℕ → Set ((ℝ × ℝ) × ℝ) :=
    fun n ↦ (fun p : ℝ × ℝ ↦ (p, φ |p.1 - p.2|)) '' T n
  have hS_ne : ∀ n, (S n).Nonempty := by
    intro n; obtain ⟨u, hu⟩ := hΔ_ne
    refine ⟨((u, u), φ |u - u|), (u, u), ⟨hu, hu, ?_⟩, rfl⟩
    simpa using (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))
  choose x hx_dense using fun n ↦ exists_dense_seq_of_secondCountable (hS_ne n)
  have hx_pt : ∀ n k, ∃ p ∈ T n, (x n k).1 = (p, φ |p.1 - p.2|) := fun n k ↦ by
    obtain ⟨p, hp, hpeq⟩ := (x n k).2; exact ⟨p, hp, hpeq.symm⟩
  choose q hq_mem hq_eq using hx_pt
  have hbasis : ∀ (n : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)),
      uniformModulusSup φ Δ f (1 / ((n : ℝ) + 1)) =
        ⨆ k : ℕ,
          (((f ⟨(q n k).1, hΔ_sub (hq_mem n k).1⟩ -
              f ⟨(q n k).2, hΔ_sub (hq_mem n k).2.1⟩) /
            φ |(q n k).1 - (q n k).2| : ℝ) : EReal) := by
    intro n f
    let g : (ℝ × ℝ) × ℝ → ℝ := fun z ↦
      (f (Set.projIcc (0 : ℝ) 1 zero_le_one z.1.1) -
        f (Set.projIcc (0 : ℝ) 1 zero_le_one z.1.2)) / z.2
    have hg_cont : ContinuousOn g (S n) := by
      have hsub : S n ⊆ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Ioi (0 : ℝ) := by
        rintro _ ⟨p, hp, rfl⟩
        have h1 := hΔ_sub hp.1
        have h2 := hΔ_sub hp.2.1
        have hdiff : |p.1 - p.2| ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩⟩
        exact ⟨⟨h1, h2⟩, hφ _ hdiff⟩
      have hcont_num : ContinuousOn
          (fun z : (ℝ × ℝ) × ℝ ↦
            f (Set.projIcc (0 : ℝ) 1 zero_le_one z.1.1) -
              f (Set.projIcc (0 : ℝ) 1 zero_le_one z.1.2))
          ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Ioi (0 : ℝ)) :=
        ((f.continuous.comp
          (continuous_projIcc.comp (continuous_fst.comp continuous_fst))).sub
          (f.continuous.comp
            (continuous_projIcc.comp (continuous_snd.comp continuous_fst)))).continuousOn
      exact (hcont_num.div continuousOn_snd fun z hz ↦ (hz.2 : 0 < z.2).ne').mono hsub
    have hsup := iSup_continuousOn_eq_iSup_dense (hx_dense n) hg_cont
    have hlhs : uniformModulusSup φ Δ f (1 / ((n : ℝ) + 1)) = ⨆ z ∈ S n, (g z : EReal) := by
      rw [uniformModulusSup_def]
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun p hp ↦ ?_
        have h1 : p.1 ∈ Set.Icc (0 : ℝ) 1 := hΔ_sub hp.1
        have h2 : p.2 ∈ Set.Icc (0 : ℝ) 1 := hΔ_sub hp.2.1
        rw [dite_eq_left h1, dite_eq_left h2]
        have hg_eq : g (p, φ |p.1 - p.2|) =
            (f ⟨p.1, h1⟩ - f ⟨p.2, h2⟩) / φ |p.1 - p.2| := by
          dsimp only [g]
          rw [Set.projIcc_of_mem zero_le_one h1, Set.projIcc_of_mem zero_le_one h2]
        rw [← hg_eq]
        exact le_iSup₂ (f := fun z (_ : z ∈ S n) ↦ (g z : EReal))
          (p, φ |p.1 - p.2|) ⟨p, hp, rfl⟩
      · refine iSup₂_le ?_
        rintro _ ⟨p, hp, rfl⟩
        have h1 : p.1 ∈ Set.Icc (0 : ℝ) 1 := hΔ_sub hp.1
        have h2 : p.2 ∈ Set.Icc (0 : ℝ) 1 := hΔ_sub hp.2.1
        have hg_eq : g (p, φ |p.1 - p.2|) =
            (f ⟨p.1, h1⟩ - f ⟨p.2, h2⟩) / φ |p.1 - p.2| := by
          dsimp only [g]
          rw [Set.projIcc_of_mem zero_le_one h1, Set.projIcc_of_mem zero_le_one h2]
        rw [hg_eq]
        refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p ∈ T n) ↦
          if h1 : p.1 ∈ Set.Icc (0 : ℝ) 1 then
            if h2 : p.2 ∈ Set.Icc (0 : ℝ) 1 then
              (((f ⟨p.1, h1⟩ - f ⟨p.2, h2⟩) / φ |p.1 - p.2| : ℝ) : EReal)
            else ⊥
          else ⊥) p hp)
        rw [dite_eq_left h1, dite_eq_left h2]
    have hrhs :
        (⨆ k : ℕ, (g (x n k).1 : EReal)) =
          ⨆ k : ℕ,
            (((f ⟨(q n k).1, hΔ_sub (hq_mem n k).1⟩ -
                f ⟨(q n k).2, hΔ_sub (hq_mem n k).2.1⟩) /
              φ |(q n k).1 - (q n k).2| : ℝ) : EReal) := by
      refine iSup_congr fun k ↦ ?_
      have h1 := hΔ_sub (hq_mem n k).1
      have h2 := hΔ_sub (hq_mem n k).2.1
      rw [hq_eq n k]
      dsimp only [g]
      rw [Set.projIcc_of_mem zero_le_one h1, Set.projIcc_of_mem zero_le_one h2]
    exact hlhs.trans (hsup.trans hrhs)
  have hfun : uniformModulusMap φ Δ =
      fun f ↦
        ⨅ n : ℕ, ⨆ k : ℕ,
          (((f ⟨(q n k).1, hΔ_sub (hq_mem n k).1⟩ -
              f ⟨(q n k).2, hΔ_sub (hq_mem n k).2.1⟩) /
            φ |(q n k).1 - (q n k).2| : ℝ) : EReal) := by
    ext f; rw [uniformModulusMap_def]; exact iInf_congr fun n ↦ hbasis n f
  rw [hfun]
  refine Measurable.iInf fun n ↦ Measurable.iSup fun k ↦ measurable_coe_real_ereal.comp ?_
  exact ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).div_const _

private lemma uniformModulusSup_mono {φ : ℝ → ℝ} {Δ : Set ℝ} (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    uniformModulusSup φ Δ f h₁ ≤ uniformModulusSup φ Δ f h₂ := by
  rw [uniformModulusSup_def, uniformModulusSup_def]
  refine iSup₂_le fun p hp ↦ ?_
  exact le_iSup₂ (f := fun p (_ : p.1 ∈ Δ ∧ p.2 ∈ Δ ∧ |p.1 - p.2| ≤ h₂) ↦
    if h1 : p.1 ∈ Set.Icc (0 : ℝ) 1 then
      if h2 : p.2 ∈ Set.Icc (0 : ℝ) 1 then
        (((f ⟨p.1, h1⟩ - f ⟨p.2, h2⟩) / φ |p.1 - p.2| : ℝ) : EReal)
      else ⊥
    else ⊥) p ⟨hp.1, hp.2.1, hp.2.2.trans hh⟩

/-- Bridge from `Tendsto (realUniformModulusSup φ Δ f) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L)`
(when bounded above eventually) to `uniformModulusMap φ Δ (pathToCMap f hf) = (L : EReal)`. -/
theorem uniformModulusMap_pathToCMap_eq_of_tendsto {φ : ℝ → ℝ} {Δ : Set ℝ}
    (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) {L : ℝ}
    (h_bdd : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (f u - f v) / φ |u - v|})
    (h_lim : Tendsto (realUniformModulusSup φ Δ f) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L)) :
    uniformModulusMap φ Δ (pathToCMap f hf) = (L : EReal) := by
  have h_sup_eq : ∀ {h : ℝ}, 0 ≤ h →
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (f u - f v) / φ |u - v|} →
      uniformModulusSup φ Δ (pathToCMap f hf) h =
        ((realUniformModulusSup φ Δ f h : ℝ) : EReal) := by
    intro h hh hbdd
    rw [uniformModulusSup_def, realUniformModulusSup_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun p hp ↦ ?_
      have h1 := hΔ_sub hp.1
      have h2 := hΔ_sub hp.2.1
      rw [dite_eq_left h1, dite_eq_left h2]
      exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2, rfl⟩)
    · refine ereal_le_of_sub_pos_le fun ε hε ↦ ?_
      obtain ⟨u₀, hu₀⟩ := hΔ_ne
      have hset_ne : {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧
          r = (f u - f v) / φ |u - v|}.Nonempty :=
        ⟨0, u₀, hu₀, u₀, hu₀, by simpa using hh, by simp⟩
      obtain ⟨r, ⟨u, hu, v, hv, huv, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hset_ne (sub_lt_self _ hε)
      have h1 := hΔ_sub hu
      have h2 := hΔ_sub hv
      refine (EReal.coe_le_coe_iff.mpr hr.le).trans ?_
      refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p.1 ∈ Δ ∧ p.2 ∈ Δ ∧ |p.1 - p.2| ≤ h) ↦
        if h1 : p.1 ∈ Set.Icc (0 : ℝ) 1 then
          if h2 : p.2 ∈ Set.Icc (0 : ℝ) 1 then
            (((pathToCMap f hf ⟨p.1, h1⟩ - pathToCMap f hf ⟨p.2, h2⟩) /
              φ |p.1 - p.2| : ℝ) : EReal)
          else ⊥
        else ⊥) (u, v) ⟨hu, hv, huv⟩)
      rw [dite_eq_left h1, dite_eq_left h2]
      simp [pathToCMap_apply]
  obtain ⟨δ, hδ, hδ_bdd⟩ := Metric.mem_nhdsWithin_iff.mp h_bdd
  have hseq_lim :
      Tendsto (fun n : ℕ ↦ realUniformModulusSup φ Δ f (1 / ((n : ℝ) + 1))) atTop (𝓝 L) :=
    h_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Filter.Eventually.of_forall fun _ ↦ by change (0 : ℝ) < _; positivity))
  have hinf_eq :
      uniformModulusMap φ Δ (pathToCMap f hf) =
        ⨅ k : ℕ, uniformModulusSup φ Δ (pathToCMap f hf) (1 / ((k : ℝ) + 1)) :=
    uniformModulusMap_def φ Δ (pathToCMap f hf)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have htail_eq : ∀ k : ℕ,
      uniformModulusSup φ Δ (pathToCMap f hf) (1 / (((N + k : ℕ) : ℝ) + 1)) =
        ((realUniformModulusSup φ Δ f (1 / (((N + k : ℕ) : ℝ) + 1)) : ℝ) : EReal) := by
    intro k
    refine h_sup_eq (by positivity) (hδ_bdd ⟨?_, by change (0 : ℝ) < _; positivity⟩)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hle : (1 : ℝ) / (((N + k : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr; omega)
    exact hle.trans_lt (by simpa [one_div] using hN)
  have hinf_tail :
      uniformModulusMap φ Δ (pathToCMap f hf) =
        ⨅ k : ℕ, ((realUniformModulusSup φ Δ f (1 / (((N + k : ℕ) : ℝ) + 1)) : ℝ) : EReal) := by
    rw [hinf_eq]
    refine le_antisymm (le_iInf fun k ↦ (iInf_le _ (N + k)).trans_eq (htail_eq k)) ?_
    refine le_iInf fun m ↦ ?_
    rcases le_total m N with hmN | hNm
    · have hle := uniformModulusSup_mono (φ := φ) (Δ := Δ) (pathToCMap f hf)
        (show (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) from
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmN 1))
      have h0 := htail_eq 0
      simp only [Nat.add_zero] at h0
      exact (iInf_le _ 0).trans (h0.symm.trans_le hle)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNm
      exact (iInf_le _ k).trans_eq (htail_eq k).symm
  rw [hinf_tail]
  have ht_ereal :
      Tendsto
        (fun k : ℕ ↦ ((realUniformModulusSup φ Δ f (1 / (((N + k : ℕ) : ℝ) + 1)) : ℝ) : EReal))
        atTop (𝓝 (L : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).tendsto L |>.comp
      (hseq_lim.comp ((tendsto_add_atTop_nat N).congr fun _ ↦ add_comm _ _))
  have hanti : Antitone
      (fun k : ℕ ↦ ((realUniformModulusSup φ Δ f (1 / (((N + k : ℕ) : ℝ) + 1)) : ℝ) : EReal)) := by
    intro j k hjk
    dsimp only
    rw [← htail_eq j, ← htail_eq k]
    exact uniformModulusSup_mono _ (one_div_le_one_div_of_le (by positivity) (by gcongr))
  exact tendsto_nhds_unique (tendsto_atTop_iInf hanti) ht_ereal

/-- Converse bridge: if `uniformModulusMap φ Δ (pathToCMap f hf) = (L : EReal)` for a finite
`L : ℝ`, then `realUniformModulusSup φ Δ f` is bounded above near `0⁺` and converges to `L` as
`h → 0⁺`. -/
theorem tendsto_realUniformModulusSup_of_uniformModulusMap_eq {φ : ℝ → ℝ} {Δ : Set ℝ}
    (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) {L : ℝ}
    (h_eq : uniformModulusMap φ Δ (pathToCMap f hf) = (L : EReal)) :
    (∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (f u - f v) / φ |u - v|}) ∧
      Tendsto (realUniformModulusSup φ Δ f) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := by
  have hlt_top : uniformModulusMap φ Δ (pathToCMap f hf) < ((L + 1 : ℝ) : EReal) := by
    rw [h_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨N, hN_lt⟩ :
      ∃ N : ℕ,
        uniformModulusSup φ Δ (pathToCMap f hf) (1 / ((N : ℝ) + 1)) < ((L + 1 : ℝ) : EReal) := by
    by_contra h; push Not at h
    exact absurd (le_iInf h) (not_le_of_gt hlt_top)
  have hbdd_at : ∀ {h : ℝ}, 0 < h → h ≤ 1 / ((N : ℝ) + 1) →
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (f u - f v) / φ |u - v|} := by
    intro h _ hhN
    refine ⟨L + 1, ?_⟩
    rintro r ⟨u, hu, v, hv, huv, rfl⟩
    have hle_sup : (((f u - f v) / φ |u - v| : ℝ) : EReal) ≤
        uniformModulusSup φ Δ (pathToCMap f hf) (1 / ((N : ℝ) + 1)) := by
      have h1 := hΔ_sub hu
      have h2 := hΔ_sub hv
      refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p.1 ∈ Δ ∧ p.2 ∈ Δ ∧
        |p.1 - p.2| ≤ 1 / ((N : ℝ) + 1)) ↦
        if h1 : p.1 ∈ Set.Icc (0 : ℝ) 1 then
          if h2 : p.2 ∈ Set.Icc (0 : ℝ) 1 then
            (((pathToCMap f hf ⟨p.1, h1⟩ - pathToCMap f hf ⟨p.2, h2⟩) /
              φ |p.1 - p.2| : ℝ) : EReal)
          else ⊥
        else ⊥) (u, v) ⟨hu, hv, huv.trans hhN⟩)
      rw [dite_eq_left h1, dite_eq_left h2]
      simp [pathToCMap_apply]
    exact EReal.coe_le_coe_iff.mp (hle_sup.trans hN_lt.le)
  have hbdd_ev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (f u - f v) / φ |u - v|} := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))] with h hh
    exact hbdd_at hh.1 hh.2.le
  refine ⟨hbdd_ev, ?_⟩
  have h_sup_eq : ∀ {h : ℝ}, 0 < h → h ≤ 1 / ((N : ℝ) + 1) →
      uniformModulusSup φ Δ (pathToCMap f hf) h =
        ((realUniformModulusSup φ Δ f h : ℝ) : EReal) := by
    intro h hh hleN
    have hbdd := hbdd_at hh hleN
    rw [uniformModulusSup_def, realUniformModulusSup_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun p hp ↦ ?_
      have h1 := hΔ_sub hp.1
      have h2 := hΔ_sub hp.2.1
      rw [dite_eq_left h1, dite_eq_left h2]
      exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2, rfl⟩)
    · refine ereal_le_of_sub_pos_le fun ε hε ↦ ?_
      obtain ⟨u₀, hu₀⟩ := hΔ_ne
      have hset_ne : {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧
          r = (f u - f v) / φ |u - v|}.Nonempty :=
        ⟨0, u₀, hu₀, u₀, hu₀, by simpa using hh.le, by simp⟩
      obtain ⟨r, ⟨u, hu, v, hv, huv, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hset_ne (sub_lt_self _ hε)
      have h1 := hΔ_sub hu
      have h2 := hΔ_sub hv
      refine (EReal.coe_le_coe_iff.mpr hr.le).trans ?_
      refine le_trans ?_ (le_iSup₂ (f := fun p (_ : p.1 ∈ Δ ∧ p.2 ∈ Δ ∧ |p.1 - p.2| ≤ h) ↦
        if h1 : p.1 ∈ Set.Icc (0 : ℝ) 1 then
          if h2 : p.2 ∈ Set.Icc (0 : ℝ) 1 then
            (((pathToCMap f hf ⟨p.1, h1⟩ - pathToCMap f hf ⟨p.2, h2⟩) /
              φ |p.1 - p.2| : ℝ) : EReal)
          else ⊥
        else ⊥) (u, v) ⟨hu, hv, huv⟩)
      rw [dite_eq_left h1, dite_eq_left h2]
      simp [pathToCMap_apply]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hlt : uniformModulusMap φ Δ (pathToCMap f hf) < ((L + ε : ℝ) : EReal) := by
    rw [h_eq]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨M, hM_lt⟩ :
      ∃ M : ℕ,
        uniformModulusSup φ Δ (pathToCMap f hf) (1 / ((M : ℝ) + 1)) < ((L + ε : ℝ) : EReal) := by
    by_contra h; push Not at h
    exact absurd (le_iInf h) (not_le_of_gt hlt)
  let K : ℕ := max M N
  refine ⟨1 / ((K : ℝ) + 1), by positivity, fun h hh_pos hh_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh_dist
  have hhK : h ≤ 1 / ((K : ℝ) + 1) := hh_dist.le
  have hhN : h ≤ 1 / ((N : ℝ) + 1) :=
    hhK.trans (one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_right M N))
  have hhM : h ≤ 1 / ((M : ℝ) + 1) :=
    hhK.trans (one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_left M N))
  have hupper_er :
      ((realUniformModulusSup φ Δ f h : ℝ) : EReal) < ((L + ε : ℝ) : EReal) := by
    rw [← h_sup_eq hh_pos hhN]
    exact (uniformModulusSup_mono _ hhM).trans_lt hM_lt
  have hlower_er :
      (L : EReal) ≤ ((realUniformModulusSup φ Δ f h : ℝ) : EReal) := by
    rw [← h_eq, ← h_sup_eq hh_pos hhN, uniformModulusMap_def]
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hh_pos
    have hm_le : (1 : ℝ) / ((m : ℝ) + 1) ≤ h := by
      have h1m : 1 / ((m : ℝ) + 1) < h := by simpa [one_div] using hm
      exact h1m.le
    exact (iInf_le _ m).trans (uniformModulusSup_mono _ hm_le)
  rw [Real.dist_eq, abs_lt]
  have hupper := EReal.coe_lt_coe_iff.mp hupper_er
  have hlower := EReal.coe_le_coe_iff.mp hlower_er
  exact ⟨by linarith, by linarith⟩

/-- In `(rev.1wqu)`, if `realUniformModulusSup φ Δ f h → 1` as `h → 0⁺`, then the inner supremum
set is automatically bounded above near `0⁺` (since `0 < 1` rules out the totalized `sSup = 0`
default). -/
theorem eventually_bddAbove_of_tendsto_realUniformModulusSup_pos {φ : ℝ → ℝ} {Δ : Set ℝ}
    {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (h_lim : Tendsto (realUniformModulusSup φ Δ f) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L)) :
    ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (f u - f v) / φ |u - v|} := by
  filter_upwards [h_lim.eventually (Ioi_mem_nhds hL)] with h hh
  by_contra hnot
  have h0 : realUniformModulusSup φ Δ f h = 0 := Real.sSup_of_not_bddAbove hnot
  linarith

end Papers.arxiv_2106_00542
