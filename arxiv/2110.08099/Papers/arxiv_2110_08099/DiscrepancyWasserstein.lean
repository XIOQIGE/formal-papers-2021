module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v2, 2021-11-30), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_08099.DiscrepancyRegularization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Radial Shell Estimates and Discrepancy–Wasserstein Inequalities

This module formalizes Propositions 2.2 and 2.3 and the radial shell estimate ``
from Section 2 of Benedetto–Caglioti–Rossi (`arXiv:2110.08099v2`, `main.tex:657-729`):

1. **Radial shell estimate (`radialShellConst`, `integral_radial_of_hasBoundedDensity_le`,
   ``)**: for $\rho \in L^\infty(\mathbb{R}^d)$ supported in $\overline{B}_R(0)$
   and nonnegative $g \in C([0, \infty)) \cap L^1(0, \infty)$,
   $\int_{\mathbb{R}^d} g(|x - y|)\,d\rho(y) \le
   c_d R^{d-1} \|\rho\|_\infty \int_0^\infty g(r)\,dr$.
2. **Proposition 2.2 (``, `discrepancyWassersteinConst`,
   `discrepancyDist_le_const_mul_sqrt_wasserstein`)**:
   $\mathscr{D}(\nu, \rho) \le C(d, \|\rho\|_\infty, R) \sqrt{\mathscr{W}_1(\nu, \rho)}$.
3. **Proposition 2.3 (``, `discrepancyDist_empirical_le`)**:
   $\mathscr{D}(\mu^N, \nu^N) \le 2 c_d R^{d-1} \delta \|\rho\|_\infty + 2 \mathscr{D}(\mu^N, \rho)$
   whenever $|x_i - y_i| \le \delta$ for all $i$.

## Main declarations

* Radial shell estimate (``): `radialShellConst`,
  `integral_radial_of_hasBoundedDensity_le`.
* Proposition 2.2 (``): `discrepancyWassersteinConst`,
  `discrepancyDist_le_const_mul_sqrt_wasserstein_of_ne_top`,
  `discrepancyDist_le_const_mul_sqrt_wasserstein`.
* Proposition 2.3 (``): `discrepancyDist_empirical_le`.

## Source correspondence

* Section 2 (`main.tex:657-729`, ``, ``, ``):
  `Papers.arxiv_2110_08099.radialShellConst`,
  `Papers.arxiv_2110_08099.integral_radial_of_hasBoundedDensity_le`,
  `Papers.arxiv_2110_08099.discrepancyWassersteinConst`,
  `Papers.arxiv_2110_08099.discrepancyDist_le_const_mul_sqrt_wasserstein`,
  `Papers.arxiv_2110_08099.discrepancyDist_empirical_le`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_08099

section DiscrepancyWasserstein

/-- Geometric constant `2^d * d * √d` appearing in the radial shell estimate ``
(`main.tex:679-689`). -/
@[expose] def radialShellConst (d : ℕ) : ℝ :=
  (2 : ℝ) ^ d * (d : ℝ) * Real.sqrt d

theorem radialShellConst_def (d : ℕ) :
    radialShellConst d = (2 : ℝ) ^ d * (d : ℝ) * Real.sqrt d := rfl

theorem radialShellConst_pos (d : ℕ) [NeZero d] : 0 < radialShellConst d := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [radialShellConst_def]; positivity

/-- Explicit constant $C(d, M_\rho, R) := 4 \sqrt{2 c_d R^{d-1} M_\rho}$ in Proposition 2.2
(``, `main.tex:657-664`). -/
@[expose] def discrepancyWassersteinConst (d : ℕ) (M_ρ R : ℝ) : ℝ :=
  4 * Real.sqrt (2 * radialShellConst d * R ^ (d - 1) * M_ρ)

theorem discrepancyWassersteinConst_def (d : ℕ) (M_ρ R : ℝ) :
    discrepancyWassersteinConst d M_ρ R =
      4 * Real.sqrt (2 * radialShellConst d * R ^ (d - 1) * M_ρ) := rfl

private lemma pos_of_prob_hasBoundedDensity_closedBall {d : ℕ} [NeZero d]
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] {M_ρ R : ℝ}
    (hρ_dens : HasBoundedDensity ρ M_ρ) (hρ_supp : ρ (Metric.closedBall 0 R)ᶜ = 0) :
    0 < M_ρ ∧ 0 < R := by
  have hM : 0 < M_ρ := by
    by_contra hle
    have h0 : ρ univ ≤ 0 := by
      simpa [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hle)] using hρ_dens.measure_le univ
    exact absurd (le_antisymm h0 bot_le) (by simp)
  refine ⟨hM, ?_⟩
  by_contra hR_le
  have hR : R ≤ 0 := not_lt.mp hR_le
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ {0} := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    exact Set.mem_singleton_iff.mpr (norm_le_zero_iff.mp (hy.trans hR))
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
    infer_instance
  have hvol0 : (volume : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := by simp
  have hcb0 : ρ (Metric.closedBall 0 R) = 0 :=
    le_antisymm ((measure_mono hsub).trans ((hρ_dens.measure_le {0}).trans_eq
      (by rw [hvol0, mul_zero]))) bot_le
  have huniv : ρ univ ≤ ρ (Metric.closedBall 0 R) + ρ (Metric.closedBall 0 R)ᶜ :=
    (measure_mono (by simp)).trans (measure_union_le _ _)
  rw [hcb0, hρ_supp, add_zero, measure_univ] at huniv
  exact absurd huniv (by simp)

private lemma sector_oneDim_integral_le {m : ℕ} {a_sq B : ℝ} (ha : 0 ≤ a_sq) (hB : 0 < B)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0)) (hg_nn : ∀ r, 0 ≤ r → 0 ≤ g r)
    (hg_int : IntegrableOn g (Ioi 0) volume) :
    ∫ u in {u ∈ Ioo (0 : ℝ) B |
        Real.sqrt (u ^ 2 + a_sq) ≤ Real.sqrt (m + 1 : ℝ) * u},
      g (Real.sqrt (u ^ 2 + a_sq)) ≤
      Real.sqrt (m + 1 : ℝ) * ∫ r in Ioi (0 : ℝ), g r := by
  let r_fn : ℝ → ℝ := fun u ↦ Real.sqrt (u ^ 2 + a_sq)
  have hr_cont : Continuous r_fn :=
    Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)
  let S_u : Set ℝ := {u ∈ Ioo (0 : ℝ) B | r_fn u ≤ Real.sqrt (m + 1 : ℝ) * u}
  have hSu_meas : MeasurableSet S_u :=
    measurableSet_Ioo.inter
      (isClosed_le hr_cont (continuous_const.mul continuous_id)).measurableSet
  have hdr : ∀ u ∈ Ioo (0 : ℝ) B, HasDerivAt r_fn (u / r_fn u) u := fun u hu ↦ by
    have hpos : 0 < u ^ 2 + a_sq := by have := hu.1; positivity
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + a_sq) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const a_sq
    refine (hd1.sqrt hpos.ne').congr_deriv ?_
    dsimp only [r_fn]; ring
  have hinj : InjOn r_fn (Ioo (0 : ℝ) B) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hsq1 : 0 ≤ u₁ ^ 2 + a_sq := by positivity
    have hsq2 : 0 ≤ u₂ ^ 2 + a_sq := by positivity
    have h_eq_sq : u₁ ^ 2 + a_sq = u₂ ^ 2 + a_sq := by
      rw [← Real.sq_sqrt hsq1, ← Real.sq_sqrt hsq2]; exact congrArg (· ^ 2) heq
    have h_eq_u2 : u₁ ^ 2 = u₂ ^ 2 := by linarith
    have habs : |u₁| = |u₂| := by simpa [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt h_eq_u2
    rwa [abs_of_pos hu₁.1, abs_of_pos hu₂.1] at habs
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu ↦ (hdr u hu).hasDerivWithinAt) hinj g
  have himg_sub : r_fn '' Ioo (0 : ℝ) B ⊆ Ioi 0 := by
    rintro _ ⟨u, hu, rfl⟩
    exact Real.sqrt_pos.mpr (by have := hu.1; positivity)
  have hjac_le : ∫ u in Ioo (0 : ℝ) B, (u / r_fn u) * g (r_fn u) ≤ ∫ r in Ioi (0 : ℝ), g r := by
    have hcongr : ∫ u in Ioo (0 : ℝ) B, (u / r_fn u) * g (r_fn u) =
        ∫ u in Ioo (0 : ℝ) B, |u / r_fn u| • g (r_fn u) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hr_pos : 0 < r_fn u := Real.sqrt_pos.mpr (by have := hu.1; positivity)
      rw [abs_of_pos (div_pos hu.1 hr_pos), smul_eq_mul]
    rw [hcongr, ← hjac]
    exact setIntegral_mono_set hg_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ hg_nn r hr.le)
      (LE.le.eventuallySubset himg_sub)
  obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (r_fn B)) (hg_cont.mono Icc_subset_Ici_self)
  have hr_mem : ∀ u ∈ Ioo (0 : ℝ) B, r_fn u ∈ Icc 0 (r_fn B) := fun u hu ↦
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2])⟩
  have hint_rhs : IntegrableOn (fun u ↦ Real.sqrt (m + 1 : ℝ) * ((u / r_fn u) * g (r_fn u)))
      (Ioo (0 : ℝ) B) volume := by
    have hcont_on : ContinuousOn (fun u ↦ (u / r_fn u) * g (r_fn u)) (Ioo (0 : ℝ) B) := by
      refine (continuousOn_id.div hr_cont.continuousOn fun u hu ↦
        (Real.sqrt_pos.mpr (by have := hu.1; positivity)).ne').mul ?_
      exact hg_cont.comp hr_cont.continuousOn fun u _ ↦ Real.sqrt_nonneg _
    refine (Integrable.mono' (integrableOn_const (C := max M_g 0) (hs := measure_Ioo_lt_top.ne))
      (hcont_on.aestronglyMeasurable measurableSet_Ioo) ?_).const_mul _
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hle1 : u / r_fn u ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr (by have := hu.1; positivity))).mpr
        (calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu.1.le).symm
          _ ≤ r_fn u := Real.sqrt_le_sqrt (by linarith))
    have hgu_nn : 0 ≤ g (r_fn u) := hg_nn _ (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hu.1
      (Real.sqrt_pos.mpr (by have := hu.1; positivity))), abs_of_nonneg hgu_nn]
    calc (u / r_fn u) * g (r_fn u) ≤ 1 * g (r_fn u) :=
          mul_le_mul_of_nonneg_right hle1 hgu_nn
      _ ≤ M_g := by
          simpa [Real.norm_eq_abs, abs_of_nonneg hgu_nn] using hM_g (r_fn u) (hr_mem u hu)
      _ ≤ max M_g 0 := le_max_left _ _
  have hSu_sub : S_u ⊆ Ioo (0 : ℝ) B := fun _ hu ↦ hu.1
  have hint_lhs : IntegrableOn (fun u ↦ g (r_fn u)) S_u volume := by
    refine Integrable.mono' (hint_rhs.mono_set hSu_sub)
      (((hg_cont.comp hr_cont.continuousOn fun _ _ ↦ Real.sqrt_nonneg _).mono
        (hSu_sub.trans subset_rfl)).aestronglyMeasurable hSu_meas) ?_
    filter_upwards [ae_restrict_mem hSu_meas] with u hu
    have hr_pos : 0 < r_fn u := Real.sqrt_pos.mpr (by have := hu.1.1; positivity)
    have h1 : 1 ≤ Real.sqrt (m + 1 : ℝ) * (u / r_fn u) := by
      rw [mul_div_assoc', le_div_iff₀ hr_pos, one_mul]; exact hu.2
    have hgu_nn : 0 ≤ g (r_fn u) := hg_nn _ hr_pos.le
    rw [Real.norm_eq_abs, abs_of_nonneg hgu_nn]
    nlinarith
  calc ∫ u in S_u, g (r_fn u)
      ≤ ∫ u in S_u, Real.sqrt (m + 1 : ℝ) * ((u / r_fn u) * g (r_fn u)) := by
        refine setIntegral_mono_on hint_lhs (hint_rhs.mono_set hSu_sub) hSu_meas fun u hu ↦ ?_
        have hr_pos : 0 < r_fn u := Real.sqrt_pos.mpr (by have := hu.1.1; positivity)
        have h1 : 1 ≤ Real.sqrt (m + 1 : ℝ) * (u / r_fn u) := by
          rw [mul_div_assoc', le_div_iff₀ hr_pos, one_mul]; exact hu.2
        have hgu_nn : 0 ≤ g (r_fn u) := hg_nn _ hr_pos.le
        nlinarith
    _ ≤ ∫ u in Ioo (0 : ℝ) B, Real.sqrt (m + 1 : ℝ) * ((u / r_fn u) * g (r_fn u)) :=
        setIntegral_mono_set hint_rhs
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
            mul_nonneg (Real.sqrt_nonneg _)
              (mul_nonneg (div_nonneg hu.1.le (Real.sqrt_nonneg _))
                (hg_nn _ (Real.sqrt_nonneg _))))
          (LE.le.eventuallySubset hSu_sub)
    _ = Real.sqrt (m + 1 : ℝ) * ∫ u in Ioo (0 : ℝ) B, (u / r_fn u) * g (r_fn u) :=
        integral_const_mul _ _
    _ ≤ Real.sqrt (m + 1 : ℝ) * ∫ r in Ioi (0 : ℝ), g r :=
        mul_le_mul_of_nonneg_left hjac_le (Real.sqrt_nonneg _)

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
          (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Radial shell estimate (``, `main.tex:679-689`)**: for any finite measure
$\rho$ on $\mathbb{R}^d$ ($d \ge 1$) with `HasBoundedDensity ρ M_ρ` supported in $\overline{B}_R(0)$
and any nonnegative continuous function $g$ on $[0, \infty)$ integrable on $(0, \infty)$,
$\int_{\mathbb{R}^d} g(|x - y|)\,d\rho(y) \le c_d R^{d-1} M_\rho \int_0^\infty g(r)\,dr$. -/
theorem integral_radial_of_hasBoundedDensity_le {d : ℕ} [NeZero d] {R M_ρ : ℝ}
    (hR : 0 ≤ R) (hM_ρ : 0 ≤ M_ρ) {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ρ]
    (hρ_dens : HasBoundedDensity ρ M_ρ) (hρ_supp : ρ (Metric.closedBall 0 R)ᶜ = 0)
    (x : EuclideanSpace ℝ (Fin d)) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0))
    (hg_nn : ∀ r, 0 ≤ r → 0 ≤ g r) (hg_int : IntegrableOn g (Ioi 0) volume) :
    ∫ y, g (dist x y) ∂ρ ≤
      radialShellConst d * R ^ (d - 1) * M_ρ * ∫ r in Ioi (0 : ℝ), g r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let G : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ g (dist x y)
  have hG_cont : Continuous G :=
    hg_cont.comp_continuous (continuous_const.dist continuous_id) fun _ ↦ dist_nonneg
  have hG_nn : ∀ y, 0 ≤ G y := fun _ ↦ hg_nn _ dist_nonneg
  have hρ_rest : ρ.restrict (Metric.closedBall 0 R) = ρ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hρ_supp)
  have hle_meas : ρ.restrict (Metric.closedBall 0 R) ≤
      ENNReal.ofReal M_ρ • volume.restrict (Metric.closedBall 0 R) := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [Measure.restrict_apply hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    exact hρ_dens.measure_le _
  have hG_int_vol : IntegrableOn G (Metric.closedBall 0 R) volume :=
    hG_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hρ_le_vol : ∫ y, G y ∂ρ ≤ M_ρ * ∫ y in Metric.closedBall 0 R, G y ∂volume := by
    conv_lhs => rw [← hρ_rest]
    have hsmul_int :
        Integrable G (ENNReal.ofReal M_ρ • volume.restrict (Metric.closedBall 0 R)) :=
      hG_int_vol.smul_measure ENNReal.ofReal_ne_top
    calc ∫ y, G y ∂ρ.restrict (Metric.closedBall 0 R)
        ≤ ∫ y, G y ∂(ENNReal.ofReal M_ρ • volume.restrict (Metric.closedBall 0 R)) :=
          integral_mono_measure hle_meas (.of_forall hG_nn) hsmul_int
      _ = M_ρ * ∫ y in Metric.closedBall 0 R, G y ∂volume := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal hM_ρ, smul_eq_mul]
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin (m + 1))) := by infer_instance
  have hvol_diff : ∫ y in Metric.closedBall 0 R, G y ∂volume =
      ∫ y in Metric.closedBall 0 R \ {x}, G y ∂volume := by
    refine setIntegral_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
    · refine measure_mono_null (fun y hy ↦ ?_) (measure_singleton x)
      exact Set.mem_singleton_iff.mpr (by by_contra hne; exact hy.2 ⟨hy.1, hne⟩)
    · exact measure_mono_null (fun y hy ↦ (hy.2 hy.1.1).elim) measure_empty
  let S_sec (j : Fin (m + 1)) (sgn : ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {y ∈ Metric.closedBall 0 R |
      dist x y ≤ Real.sqrt (m + 1 : ℝ) * (sgn * (y j - x j)) ∧ 0 < sgn * (y j - x j)}
  have hsec_meas (j : Fin (m + 1)) (sgn : ℝ) : MeasurableSet (S_sec j sgn) := by
    have hproj : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y j :=
      PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) j
    have hlin : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ sgn * (y j - x j) :=
      continuous_const.mul (hproj.sub continuous_const)
    exact isClosed_closedBall.measurableSet.inter
      ((isClosed_le (continuous_const.dist continuous_id)
        (continuous_const.mul hlin)).measurableSet.inter
        (isOpen_lt continuous_const hlin).measurableSet)
  have hcover : Metric.closedBall 0 R \ {x} ⊆
      (⋃ j : Fin (m + 1), S_sec j 1) ∪ ⋃ j : Fin (m + 1), S_sec j (-1) := by
    intro y ⟨hy_cb, hy_ne⟩
    have hd_pos : 0 < dist x y := dist_pos.mpr (Ne.symm hy_ne)
    have hex : ∃ j : Fin (m + 1), dist x y ≤ Real.sqrt (m + 1 : ℝ) * |y j - x j| := by
      by_contra hall
      push Not at hall
      have hsq_lt (j : Fin (m + 1)) :
          (y j - x j) ^ 2 < dist x y ^ 2 / (m + 1 : ℝ) := by
        have hj := hall j
        have hpos_m : (0 : ℝ) < (m + 1 : ℝ) := by positivity
        have hlt_div : |y j - x j| < dist x y / Real.sqrt (m + 1 : ℝ) :=
          (lt_div_iff₀' (Real.sqrt_pos.mpr hpos_m)).mpr hj
        have hsq : |y j - x j| ^ 2 < (dist x y / Real.sqrt (m + 1 : ℝ)) ^ 2 :=
          pow_lt_pow_left₀ hlt_div (abs_nonneg _) (by norm_num)
        rwa [sq_abs, div_pow, Real.sq_sqrt hpos_m.le] at hsq
      have hsum_lt : ∑ j : Fin (m + 1), (y j - x j) ^ 2 <
          ∑ _ : Fin (m + 1), dist x y ^ 2 / (m + 1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hsq_lt j
      have hsum_eq : ∑ j : Fin (m + 1), (y j - x j) ^ 2 = dist x y ^ 2 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.dist_eq, sq_abs]; ring
      have hrhs : (∑ _ : Fin (m + 1), dist x y ^ 2 / (m + 1 : ℝ)) = dist x y ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          mul_div_cancel₀ _ (by positivity)]
      linarith
    obtain ⟨j, hj⟩ := hex
    have hne_j : y j ≠ x j := by
      intro heq; rw [heq, sub_self, abs_zero, mul_zero] at hj; linarith
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · refine Or.inr (Set.mem_iUnion.mpr ⟨j, hy_cb, ?_, by linarith⟩)
      rw [abs_of_neg (sub_neg.mpr hlt)] at hj; simpa using hj
    · refine Or.inl (Set.mem_iUnion.mpr ⟨j, hy_cb, ?_, by linarith⟩)
      rw [abs_of_pos (sub_pos.mpr hgt)] at hj; simpa using hj
  have hsec_bound (j : Fin (m + 1)) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      ∫ y in S_sec j sgn, G y ∂volume ≤
        (2 * R) ^ m * (Real.sqrt (m + 1 : ℝ) * ∫ r in Ioi (0 : ℝ), g r) := by
    let e_j : (ℝ × (Fin m → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j).symm.trans
        (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))
    have hmp_ej : MeasurePreserving e_j (volume.prod volume) volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
        (ι := Fin (m + 1))).symm.comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j).symm
    have hej_coord (t : ℝ) (w : Fin m → ℝ) :
        (e_j (t, w)) j = t ∧ ∀ k : Fin m, (e_j (t, w)) (j.succAbove k) = w k := by
      let z : Fin (m + 1) → ℝ :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j).symm (t, w)
      have hz := MeasurableEquiv.apply_symm_apply
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j) (t, w)
      have h1 : z j = t := congrArg Prod.fst hz
      have h2 : ∀ k : Fin m, z (j.succAbove k) = w k := fun k ↦
        congrFun (congrArg Prod.snd hz) k
      exact ⟨h1, h2⟩
    let F_ind : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := (S_sec j sgn).indicator G
    have hF_int : Integrable F_ind volume :=
      (hG_int_vol.mono_set fun _ (hy : _ ∈ S_sec j sgn) ↦ hy.1).integrable_indicator
        (hsec_meas j sgn)
    have hcomp_int : Integrable (F_ind ∘ e_j) (volume.prod volume) :=
      (hmp_ej.integrable_comp_emb e_j.measurableEmbedding).mpr hF_int
    have hswap : ∫ y in S_sec j sgn, G y ∂volume =
        ∫ w, ∫ t, (F_ind ∘ e_j) (t, w) := by
      rw [← integral_indicator (hsec_meas j sgn),
        ← hmp_ej.integral_comp e_j.measurableEmbedding F_ind]
      exact integral_prod_symm (F_ind ∘ e_j) hcomp_int
    rw [hswap]
    let W_box : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Icc (-R) R
    have hW_meas : MeasurableSet W_box :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    let C_1d : ℝ := Real.sqrt (m + 1 : ℝ) * ∫ r in Ioi (0 : ℝ), g r
    have hfiber (w : Fin m → ℝ) :
        ∫ t, (F_ind ∘ e_j) (t, w) ≤ W_box.indicator (fun _ ↦ C_1d) w := by
      by_cases hw : w ∈ W_box
      · rw [indicator_of_mem hw]
        let a_sq : ℝ := ∑ k : Fin m, (w k - x (j.succAbove k)) ^ 2
        have ha_nn : 0 ≤ a_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        let B : ℝ := R + |x j| + 1
        have hB_pos : 0 < B := by positivity
        let S_u : Set ℝ := {u ∈ Ioo (0 : ℝ) B |
          Real.sqrt (u ^ 2 + a_sq) ≤ Real.sqrt (m + 1 : ℝ) * u}
        let τ : ℝ ≃ᵐ ℝ :=
          if sgn = 1 then MeasurableEquiv.addLeft (x j)
          else (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft (x j))
        have hτ_mp : MeasurePreserving τ volume volume := by
          dsimp only [τ]
          split_ifs
          · exact measurePreserving_add_left volume (x j)
          · have hneg_mp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume := by
              refine ⟨(MeasurableEquiv.neg ℝ).measurable, ?_⟩
              have heq : ⇑(MeasurableEquiv.neg ℝ) = fun u : ℝ ↦ (-1 : ℝ) * u := by ext u; simp
              rw [heq, Real.map_volume_mul_left (by norm_num)]; simp
            exact (measurePreserving_add_left volume (x j)).comp hneg_mp
        have hτ_apply (u : ℝ) : τ u = x j + sgn * u := by
          rcases hsgn with rfl | rfl
          · simp [τ]
          · have hne : (-1 : ℝ) ≠ 1 := by norm_num
            simp [τ, hne]
        have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have hdist_τ (u : ℝ) : dist x (e_j (τ u, w)) = Real.sqrt (u ^ 2 + a_sq) := by
          have hc := hej_coord (τ u) w
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_succAbove _ j, hc.1]
          congr 1
          have hfirst : dist (x j) (τ u) ^ 2 = u ^ 2 := by
            rw [hτ_apply, Real.dist_eq]
            calc |x j - (x j + sgn * u)| ^ 2 = (-sgn * u) ^ 2 := by rw [sq_abs]; ring
              _ = sgn ^ 2 * u ^ 2 := by ring
              _ = u ^ 2 := by rw [hsgn_sq, one_mul]
          rw [hfirst]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hc.2 k, Real.dist_eq, sq_abs]; ring
        have hpt_le (u : ℝ) : (F_ind ∘ e_j) (τ u, w) ≤
            S_u.indicator (fun s ↦ g (Real.sqrt (s ^ 2 + a_sq))) u := by
          dsimp only [Function.comp_apply, F_ind]
          by_cases hy : e_j (τ u, w) ∈ S_sec j sgn
          · rw [indicator_of_mem hy]
            have hc := hej_coord (τ u) w
            have h_u_eq : sgn * ((e_j (τ u, w)) j - x j) = u := by
              rw [hc.1, hτ_apply]
              calc sgn * (x j + sgn * u - x j) = sgn ^ 2 * u := by ring
                _ = u := by rw [hsgn_sq, one_mul]
            have hu_pos : 0 < u := by linarith [hy.2.2]
            have hnorm_t : |τ u| ≤ R := by
              have hcb := hy.1; rw [Metric.mem_closedBall, dist_zero_right] at hcb
              have hle_y : |(e_j (τ u, w)) j| ≤ ‖e_j (τ u, w)‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (e_j (τ u, w)) j
              rw [hc.1] at hle_y; exact hle_y.trans hcb
            have hu_lt : u < B := by
              have h_abs_u : |u| = |τ u - x j| := by
                rw [hτ_apply, show x j + sgn * u - x j = sgn * u by ring, abs_mul]
                rcases hsgn with rfl | rfl <;> simp
              have hle_B : u ≤ |τ u| + |x j| :=
                (le_abs_self u).trans (h_abs_u ▸ abs_sub _ _)
              dsimp only [B]; linarith
            have hu_mem : u ∈ S_u := ⟨⟨hu_pos, hu_lt⟩, by
              have hd := hy.2.1; rwa [hdist_τ u, h_u_eq] at hd⟩
            rw [indicator_of_mem hu_mem]; dsimp only [G]; rw [hdist_τ u]
          · rw [indicator_of_notMem hy]
            by_cases hu : u ∈ S_u
            · rw [indicator_of_mem hu]; exact hg_nn _ (Real.sqrt_nonneg _)
            · simp [hu]
        have h_eq_τ : ∫ t, (F_ind ∘ e_j) (t, w) = ∫ u, (F_ind ∘ e_j) (τ u, w) :=
          (hτ_mp.integral_comp τ.measurableEmbedding fun t ↦ (F_ind ∘ e_j) (t, w)).symm
        have hSu_meas : MeasurableSet S_u :=
          measurableSet_Ioo.inter
            (isClosed_le
              (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
              (continuous_const.mul continuous_id)).measurableSet
        have hSu_int : Integrable (S_u.indicator fun s ↦ g (Real.sqrt (s ^ 2 + a_sq))) volume := by
          refine IntegrableOn.integrable_indicator ?_ hSu_meas
          exact (hg_cont.comp_continuous
            (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
            fun _ ↦ Real.sqrt_nonneg _).continuousOn.integrableOn_compact
            (isCompact_Icc (a := (0 : ℝ)) (b := B)) |>.mono_set fun u hu ↦ ⟨hu.1.1.le, hu.1.2.le⟩
        have hF_meas : Measurable F_ind := hG_cont.measurable.indicator (hsec_meas j sgn)
        have hτ_int : Integrable (fun u ↦ (F_ind ∘ e_j) (τ u, w)) volume := by
          refine Integrable.mono' hSu_int
            (hF_meas.comp (e_j.measurable.comp
              (τ.measurable.prodMk measurable_const))).aestronglyMeasurable ?_
          filter_upwards with u
          have h0 : 0 ≤ (F_ind ∘ e_j) (τ u, w) := by
            dsimp only [Function.comp_apply, F_ind]
            by_cases hy : e_j (τ u, w) ∈ S_sec j sgn <;> simp [hy, hG_nn _]
          rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hpt_le u
        rw [h_eq_τ]
        calc ∫ u, (F_ind ∘ e_j) (τ u, w)
            ≤ ∫ u, S_u.indicator (fun s ↦ g (Real.sqrt (s ^ 2 + a_sq))) u :=
              integral_mono hτ_int hSu_int hpt_le
          _ = ∫ u in S_u, g (Real.sqrt (u ^ 2 + a_sq)) := integral_indicator hSu_meas
          _ ≤ C_1d := sector_oneDim_integral_le ha_nn hB_pos hg_cont hg_nn hg_int
      · rw [indicator_of_notMem hw]
        have hzero : (fun t : ℝ ↦ (F_ind ∘ e_j) (t, w)) = 0 := by
          ext t; dsimp only [Function.comp_apply, F_ind, Pi.zero_apply]
          refine indicator_of_notMem (fun hy ↦ hw fun k _ ↦ ?_) G
          have hc := (hej_coord t w).2 k
          have hcb := hy.1; rw [Metric.mem_closedBall, dist_zero_right] at hcb
          have hle_k : |w k| ≤ ‖e_j (t, w)‖ := by
            rw [← hc]
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (e_j (t, w)) (j.succAbove k)
          exact abs_le.mp (hle_k.trans hcb)
        rw [hzero]; simp
    have hW_vol : (volume : Measure (Fin m → ℝ)) W_box = ENNReal.ofReal ((2 * R) ^ m) := by
      rw [volume_pi_pi]
      have hIcc : volume (Icc (-R) R) = ENNReal.ofReal (2 * R) := by
        rw [Real.volume_Icc]; ring_nf
      rw [Finset.prod_congr rfl fun _ _ ↦ hIcc, Finset.prod_const, Finset.card_fin,
        ← ENNReal.ofReal_pow (by positivity)]
    have hW_int : Integrable (W_box.indicator fun _ : Fin m → ℝ ↦ C_1d) volume := by
      refine (integrableOn_const (hs := ?_)).integrable_indicator hW_meas
      rw [hW_vol]; exact ENNReal.ofReal_ne_top
    calc ∫ w, ∫ t, (F_ind ∘ e_j) (t, w)
        ≤ ∫ w, W_box.indicator (fun _ ↦ C_1d) w :=
          integral_mono hcomp_int.integral_prod_right hW_int hfiber
      _ = (2 * R) ^ m * C_1d := by
          rw [integral_indicator hW_meas, setIntegral_const, Measure.real_def, hW_vol,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hind1_int (sgn : ℝ) : Integrable
      (fun y ↦ ∑ j : Fin (m + 1), (S_sec j sgn).indicator G y) volume :=
    integrable_finset_sum_fun Finset.univ fun j _ ↦
      (hG_int_vol.mono_set fun _ (hy : _ ∈ S_sec j sgn) ↦ hy.1).integrable_indicator
        (hsec_meas j sgn)
  have hind_sum_int : Integrable
      (fun y ↦ (∑ j : Fin (m + 1), (S_sec j 1).indicator G y) +
        ∑ j : Fin (m + 1), (S_sec j (-1)).indicator G y) volume :=
    (hind1_int 1).add (hind1_int (-1))
  have hdiff_meas :
      MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R \ {x}) :=
    isClosed_closedBall.measurableSet.diff (measurableSet_singleton x)
  have hvol_bound : ∫ y in Metric.closedBall 0 R \ {x}, G y ∂volume ≤
      radialShellConst (m + 1) * R ^ m * ∫ r in Ioi (0 : ℝ), g r := by
    rw [← integral_indicator hdiff_meas]
    have hpt_cover (y : EuclideanSpace ℝ (Fin (m + 1))) :
        (Metric.closedBall 0 R \ {x}).indicator G y ≤
          (∑ j : Fin (m + 1), (S_sec j 1).indicator G y) +
            ∑ j : Fin (m + 1), (S_sec j (-1)).indicator G y := by
      have hnn1 : ∀ j : Fin (m + 1), 0 ≤ (S_sec j 1).indicator G y := fun j ↦ by
        by_cases hj : y ∈ S_sec j 1 <;> simp [hj, hG_nn y]
      have hnn2 : ∀ j : Fin (m + 1), 0 ≤ (S_sec j (-1)).indicator G y := fun j ↦ by
        by_cases hj : y ∈ S_sec j (-1) <;> simp [hj, hG_nn y]
      by_cases hy : y ∈ Metric.closedBall 0 R \ {x}
      · rw [indicator_of_mem hy]
        rcases hcover hy with h1 | h2
        · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp h1
          have hle1 : G y ≤ ∑ j : Fin (m + 1), (S_sec j 1).indicator G y := by
            simpa [indicator_of_mem hj₀] using
              Finset.single_le_sum (fun j _ ↦ hnn1 j) (Finset.mem_univ j₀)
          linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hnn2 j]
        · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp h2
          have hle2 : G y ≤ ∑ j : Fin (m + 1), (S_sec j (-1)).indicator G y := by
            simpa [indicator_of_mem hj₀] using
              Finset.single_le_sum (fun j _ ↦ hnn2 j) (Finset.mem_univ j₀)
          linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hnn1 j]
      · rw [indicator_of_notMem hy]
        exact add_nonneg (Finset.sum_nonneg fun j _ ↦ hnn1 j)
          (Finset.sum_nonneg fun j _ ↦ hnn2 j)
    calc ∫ y, (Metric.closedBall 0 R \ {x}).indicator G y ∂volume
        ≤ ∫ y, ((∑ j : Fin (m + 1), (S_sec j 1).indicator G y) +
            ∑ j : Fin (m + 1), (S_sec j (-1)).indicator G y) ∂volume :=
          integral_mono
            ((hG_int_vol.mono_set Set.sdiff_subset).integrable_indicator hdiff_meas)
            hind_sum_int hpt_cover
      _ = (∑ j : Fin (m + 1), ∫ y in S_sec j 1, G y ∂volume) +
            ∑ j : Fin (m + 1), ∫ y in S_sec j (-1), G y ∂volume := by
          rw [integral_add (hind1_int 1) (hind1_int (-1)),
            integral_finset_sum_fun Finset.univ fun j _ ↦
              (hG_int_vol.mono_set fun _ (hy : _ ∈ S_sec j 1) ↦ hy.1).integrable_indicator
                (hsec_meas j 1),
            integral_finset_sum_fun Finset.univ fun j _ ↦
              (hG_int_vol.mono_set fun _ (hy : _ ∈ S_sec j (-1)) ↦ hy.1).integrable_indicator
                (hsec_meas j (-1))]
          simp_rw [integral_indicator (hsec_meas _ _)]
      _ ≤ (∑ _ : Fin (m + 1),
            (2 * R) ^ m * (Real.sqrt (m + 1 : ℝ) * ∫ r in Ioi (0 : ℝ), g r)) +
          ∑ _ : Fin (m + 1),
            (2 * R) ^ m * (Real.sqrt (m + 1 : ℝ) * ∫ r in Ioi (0 : ℝ), g r) :=
          add_le_add (Finset.sum_le_sum fun j _ ↦ hsec_bound j 1 (Or.inl rfl))
            (Finset.sum_le_sum fun j _ ↦ hsec_bound j (-1) (Or.inr rfl))
      _ = radialShellConst (m + 1) * R ^ m * ∫ r in Ioi (0 : ℝ), g r := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, radialShellConst_def,
            Nat.cast_add, Nat.cast_one, mul_pow, pow_succ]
          ring
  calc ∫ y, G y ∂ρ
      ≤ M_ρ * ∫ y in Metric.closedBall 0 R, G y ∂volume := hρ_le_vol
    _ = M_ρ * ∫ y in Metric.closedBall 0 R \ {x}, G y ∂volume := by rw [hvol_diff]
    _ ≤ M_ρ * (radialShellConst (m + 1) * R ^ m * ∫ r in Ioi (0 : ℝ), g r) :=
        mul_le_mul_of_nonneg_left hvol_bound hM_ρ
    _ = radialShellConst (m + 1) * R ^ m * M_ρ * ∫ r in Ioi (0 : ℝ), g r := by ring

private lemma wassersteinEDist_one_ne_top_of_closedBall {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E] {R : ℝ}
    {ν ρ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hν_supp : ν (Metric.closedBall 0 R)ᶜ = 0) (hρ_supp : ρ (Metric.closedBall 0 R)ᶜ = 0) :
    TauCeti.wassersteinEDist 1 ν ρ ≠ ∞ := by
  have hd_meas : Measurable fun z : E × E ↦ edist z.1 z.2 := measurable_edist
  have hdirac_lt (μ : Measure E) [IsProbabilityMeasure μ]
      (hμ : μ (Metric.closedBall 0 R)ᶜ = 0) :
      TauCeti.wassersteinEDist 1 (Measure.dirac (0 : E)) μ < ∞ := by
    have haesm : AEStronglyMeasurable (fun y : E ↦ edist (0 : E) y) μ :=
      (Measurable.edist measurable_const measurable_id).aestronglyMeasurable
    rw [TauCeti.wassersteinEDist_dirac_left hd_meas 1 (0 : E) μ,
      eLpNorm_one_eq_lintegral_eNorm haesm]
    have hae : ∀ᵐ y ∂μ, ‖edist (0 : E) y‖ₑ ≤ ENNReal.ofReal (max R 0) := by
      filter_upwards [ae_iff.mpr hμ] with y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [eNorm_eq_self, edist_comm 0 y, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_le_ofReal (hy.trans (le_max_left R 0))
    calc ∫⁻ y, ‖edist (0 : E) y‖ₑ ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal (max R 0) ∂μ := lintegral_mono_ae hae
      _ = ENNReal.ofReal (max R 0) := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ne_top_of_le_ne_top ?_
    (TauCeti.wassersteinEDist_triangle hd_meas le_rfl ν (Measure.dirac 0) ρ)
  rw [TauCeti.wassersteinEDist_comm hd_meas 1 ν (Measure.dirac 0)]
  exact ENNReal.add_ne_top.mpr ⟨(hdirac_lt ν hν_supp).ne, (hdirac_lt ρ hρ_supp).ne⟩

private lemma integrable_comp_dist_of_isRadialTestFun {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) (x : E) :
    Integrable (fun y ↦ φ (dist x y)) μ := by
  refine Integrable.mono' (integrable_const (|φ 0| + radialTV φ))
    ((hφ.1.comp_continuous (continuous_const.dist continuous_id)
      fun _ ↦ dist_nonneg).aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact hφ.abs_le_const dist_nonneg

private lemma abs_integral_radial_sub_le_discrepancyDist_mul {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ρ₁ ρ₂ : Measure E)
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ)
    (x : E) :
    |∫ y, φ (dist x y) ∂ρ₁ - ∫ y, φ (dist x y) ∂ρ₂| ≤ discrepancyDist ρ₁ ρ₂ * radialTV φ := by
  rcases eq_or_lt_of_le (radialTV_nonneg φ) with htv0 | htv_pos
  · have hconst : ∀ y : E, φ (dist x y) = φ 0 := fun y ↦ by
      have hle := hφ.abs_sub_zero_le (s := dist x y) dist_nonneg
      rw [← htv0] at hle
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
    simp_rw [hconst, integral_const, probReal_univ, one_smul, sub_self, abs_zero, ← htv0, mul_zero,
      le_rfl]
  · let c : ℝ := (radialTV φ)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr htv_pos
    let ψ : ℝ → ℝ := fun r ↦ c * φ r
    have hψ : IsRadialTestFun ψ := hφ.smul c
    have hψ_tv : radialTV ψ ≤ 1 := by
      rw [radialTV_smul, abs_of_pos hc_pos, inv_mul_cancel₀ htv_pos.ne']
    have htriv (g : ℝ → ℝ) (hg : IsRadialTestFun g) (hgtv : radialTV g ≤ 1) (x' : E) :
        |∫ y, g (dist x' y) ∂ρ₁ - ∫ y, g (dist x' y) ∂ρ₂| ≤ 2 := by
      have hsub_i (μ : Measure E) [IsProbabilityMeasure μ] :
          ∫ y, (g (dist x' y) - g 0) ∂μ = ∫ y, g (dist x' y) ∂μ - g 0 := by
        rw [integral_sub (integrable_comp_dist_of_isRadialTestFun μ hg x') (integrable_const _),
          integral_const, probReal_univ, one_smul]
      have hb_i (μ : Measure E) [IsProbabilityMeasure μ] :
          |∫ y, (g (dist x' y) - g 0) ∂μ| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_of_norm_le_const (μ := μ) (C := 1) (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]
          exact (hg.abs_sub_zero_le (dist_nonneg (x := x') (y := y))).trans hgtv)).trans_eq
          (by simp)
      have heq : ∫ y, g (dist x' y) ∂ρ₁ - ∫ y, g (dist x' y) ∂ρ₂ =
          (∫ y, (g (dist x' y) - g 0) ∂ρ₁) - ∫ y, (g (dist x' y) - g 0) ∂ρ₂ := by
        linarith [hsub_i ρ₁, hsub_i ρ₂]
      rw [heq]
      exact (abs_sub _ _).trans (by linarith [hb_i ρ₁, hb_i ρ₂])
    have hbdd_x (g : ℝ → ℝ) (hg : IsRadialTestFun g) (hgtv : radialTV g ≤ 1) :
        BddAbove (range fun x' : E ↦ |∫ y, g (dist x' y) ∂ρ₁ - ∫ y, g (dist x' y) ∂ρ₂|) :=
      ⟨2, by rintro _ ⟨x', rfl⟩; exact htriv g hg hgtv x'⟩
    have hbdd_outer : BddAbove (range fun g : ℝ → ℝ ↦
        ⨆ (_ : IsRadialTestFun g) (_ : radialTV g ≤ 1) (x' : E),
          |∫ y, g (dist x' y) ∂ρ₁ - ∫ y, g (dist x' y) ∂ρ₂|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨g, rfl⟩
      by_cases hg : IsRadialTestFun g
      · simp only [ciSup_pos hg]
        by_cases hgtv : radialTV g ≤ 1
        · simp only [ciSup_pos hgtv]
          by_cases hE : Nonempty E
          · exact ciSup_le fun x' ↦ htriv g hg hgtv x'
          · have : IsEmpty E := not_nonempty_iff.mp hE
            simp
        · simp only [ciSup_neg hgtv, Real.sSup_empty]; norm_num
      · simp only [ciSup_neg hg, Real.sSup_empty]; norm_num
    have hψ_le : |∫ y, ψ (dist x y) ∂ρ₁ - ∫ y, ψ (dist x y) ∂ρ₂| ≤ discrepancyDist ρ₁ ρ₂ := by
      rw [discrepancyDist_eq_iSup_radial ρ₁ ρ₂]
      have h1 : |∫ y, ψ (dist x y) ∂ρ₁ - ∫ y, ψ (dist x y) ∂ρ₂| ≤
          ⨆ (_ : IsRadialTestFun ψ) (_ : radialTV ψ ≤ 1) (x' : E),
            |∫ y, ψ (dist x' y) ∂ρ₁ - ∫ y, ψ (dist x' y) ∂ρ₂| := by
        simp only [ciSup_pos hψ, ciSup_pos hψ_tv]
        exact le_ciSup (hbdd_x ψ hψ hψ_tv) x
      exact h1.trans (le_ciSup hbdd_outer ψ)
    have hscale : |∫ y, ψ (dist x y) ∂ρ₁ - ∫ y, ψ (dist x y) ∂ρ₂| =
        c * |∫ y, φ (dist x y) ∂ρ₁ - ∫ y, φ (dist x y) ∂ρ₂| := by
      dsimp only [ψ]
      rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hc_pos]
    rw [hscale] at hψ_le
    have hmul := mul_le_mul_of_nonneg_left hψ_le htv_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ htv_pos.ne', one_mul, mul_comm] at hmul

/-- Version of **Proposition 2.2 (``)** assuming only that $\rho$ has bounded
density supported in $\overline{B}_R(0)$ and `wassersteinEDist 1 ν ρ ≠ ∞`. -/
theorem discrepancyDist_le_const_mul_sqrt_wasserstein_of_ne_top {d : ℕ} [NeZero d] {M_ρ R : ℝ}
    {ν ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hρ_dens : HasBoundedDensity ρ M_ρ) (hρ_supp : ρ (Metric.closedBall 0 R)ᶜ = 0)
    (hfin : TauCeti.wassersteinEDist 1 ν ρ ≠ ∞) :
    discrepancyDist ν ρ ≤
      discrepancyWassersteinConst d M_ρ R *
        Real.sqrt (TauCeti.wassersteinEDist 1 ν ρ).toReal := by
  obtain ⟨hM_pos, hR_pos⟩ := pos_of_prob_hasBoundedDensity_closedBall hρ_dens hρ_supp
  let W : ℝ := (TauCeti.wassersteinEDist 1 ν ρ).toReal
  have hW_nn : 0 ≤ W := ENNReal.toReal_nonneg
  let A : ℝ := 2 * radialShellConst d * R ^ (d - 1) * M_ρ
  have hA_pos : 0 < A := by
    have := radialShellConst_pos d
    dsimp only [A]; positivity
  let B_target : ℝ := discrepancyWassersteinConst d M_ρ R * Real.sqrt W
  have hB_nn : 0 ≤ B_target := by
    dsimp only [B_target, discrepancyWassersteinConst_def]; positivity
  have hone_sided : ∀ {φ : ℝ → ℝ}, IsRadialTestFun φ → radialTV φ ≤ 1 →
      ∀ x : EuclideanSpace ℝ (Fin d),
        ∫ y, φ (dist x y) ∂ν - ∫ y, φ (dist x y) ∂ρ ≤ B_target := by
    intro φ hφ htv x
    have hfor_eps : ∀ {ε : ℝ}, 0 < ε →
        ∫ y, φ (dist x y) ∂ν - ∫ y, φ (dist x y) ∂ρ ≤ (4 / ε) * W + A * ε := by
      intro ε hε
      have hη := isUnitIntervalMollifier_canonical
      have hp3 := lemma_phipm_part3 hη.1 hη.2 hφ hε
      let ψ : ℝ → ℝ := psiEps canonicalUnitMollifier φ ε
      let Ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ψ (dist x y)
      have hψ_diff : Differentiable ℝ ψ := hp3.1.differentiable one_ne_zero
      let C_lip : ℝ≥0 := ⟨4 / ε, by positivity⟩
      have hψ_deriv_le : ∀ r : ℝ, ‖deriv ψ r‖₊ ≤ C_lip := fun r ↦ by
        change |deriv ψ r| ≤ 4 / ε
        calc |deriv ψ r|
            ≤ (2 / ε) * (15 / 8) * radialTV φ := hp3.2.2.2.2.1 r
          _ ≤ (2 / ε) * (15 / 8) * 1 :=
              mul_le_mul_of_nonneg_left htv (by positivity)
          _ ≤ 4 / ε := by
              have hpos_inv : (0 : ℝ) < ε⁻¹ := inv_pos.mpr hε
              have h1 : (2 / ε) * (15 / 8) * 1 = (15 / 4) * ε⁻¹ := by ring
              have h2 : 4 / ε = 4 * ε⁻¹ := by ring
              linarith
      have hψ_lip : LipschitzWith C_lip ψ :=
        lipschitzWith_of_nnNorm_deriv_le hψ_diff hψ_deriv_le
      have hdist_lip : LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ dist x y) :=
        LipschitzWith.dist_right x
      have hΨ_lip1 : LipschitzWith 1 (fun y ↦ (ε / 4) * Ψ y) := by
        refine LipschitzWith.mk_one fun y₁ y₂ ↦ ?_
        have hd_ψ : dist (Ψ y₁) (Ψ y₂) ≤ (4 / ε) * dist (dist x y₁) (dist x y₂) :=
          hψ_lip.dist_le_mul (dist x y₁) (dist x y₂)
        have hd_x : dist (dist x y₁) (dist x y₂) ≤ dist y₁ y₂ := by
          simpa using hdist_lip.dist_le_mul y₁ y₂
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < ε / 4),
          ← Real.dist_eq]
        calc (ε / 4) * dist (Ψ y₁) (Ψ y₂)
            ≤ (ε / 4) * ((4 / ε) * dist y₁ y₂) :=
              mul_le_mul_of_nonneg_left
                (hd_ψ.trans (mul_le_mul_of_nonneg_left hd_x (by positivity))) (by positivity)
          _ = dist y₁ y₂ := by field_simp
      have hΨ_int_ν : Integrable Ψ ν := integrable_comp_dist_of_isRadialTestFun ν hp3.2.1 x
      have hΨ_int_ρ : Integrable Ψ ρ := integrable_comp_dist_of_isRadialTestFun ρ hp3.2.1 x
      have hφ_int_ν : Integrable (fun y ↦ φ (dist x y)) ν :=
        integrable_comp_dist_of_isRadialTestFun ν hφ x
      have hφ_int_ρ : Integrable (fun y ↦ φ (dist x y)) ρ :=
        integrable_comp_dist_of_isRadialTestFun ρ hφ x
      have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hΨ_lip1
        (hΨ_int_ν.const_mul (ε / 4)) (hΨ_int_ρ.const_mul (ε / 4))
      have hkr_real : (ε / 4) * (∫ y, Ψ y ∂ν - ∫ y, Ψ y ∂ρ) ≤ W := by
        rw [integral_const_mul, integral_const_mul, ← mul_sub] at hkr
        by_cases hpos_lhs : 0 ≤ (ε / 4) * (∫ y, Ψ y ∂ν - ∫ y, Ψ y ∂ρ)
        · exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hkr
        · linarith [not_le.mp hpos_lhs]
      have hterm1 : ∫ y, Ψ y ∂ν - ∫ y, Ψ y ∂ρ ≤ (4 / ε) * W := by
        have hmul := mul_le_mul_of_nonneg_left hkr_real (by positivity : (0 : ℝ) ≤ 4 / ε)
        have h1 : (4 / ε) * ((ε / 4) * (∫ y, Ψ y ∂ν - ∫ y, Ψ y ∂ρ)) =
            ∫ y, Ψ y ∂ν - ∫ y, Ψ y ∂ρ := by field_simp
        rwa [h1] at hmul
      have hmono_ν : ∫ y, φ (dist x y) ∂ν ≤ ∫ y, Ψ y ∂ν :=
        integral_mono hφ_int_ν hΨ_int_ν fun y ↦ (hp3.2.2.2.1 (dist x y) dist_nonneg).1
      let g_err : ℝ → ℝ := fun r ↦ |ψ r - φ r|
      have hg_cont : ContinuousOn g_err (Ici 0) := (hp3.2.1.1.sub hφ.1).abs
      have hg_nn : ∀ r, 0 ≤ r → 0 ≤ g_err r := fun _ _ ↦ abs_nonneg _
      have hshell := integral_radial_of_hasBoundedDensity_le hR_pos.le hM_pos.le hρ_dens hρ_supp x
        hg_cont hg_nn hp3.2.2.2.2.2.1
      have h_eq_ρ : ∫ y, (Ψ y - φ (dist x y)) ∂ρ = ∫ y, g_err (dist x y) ∂ρ := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only [Ψ, g_err]
        exact (abs_of_nonneg (sub_nonneg.mpr (hp3.2.2.2.1 _ dist_nonneg).1)).symm
      have hterm2 : ∫ y, (Ψ y - φ (dist x y)) ∂ρ ≤ A * ε := by
        rw [h_eq_ρ]
        have hle_int : (∫ r in Ioi (0 : ℝ), g_err r) ≤ 2 * ε :=
          hp3.2.2.2.2.2.2.trans (by nlinarith)
        calc ∫ y, g_err (dist x y) ∂ρ
            ≤ radialShellConst d * R ^ (d - 1) * M_ρ * ∫ r in Ioi (0 : ℝ), g_err r := hshell
          _ ≤ radialShellConst d * R ^ (d - 1) * M_ρ * (2 * ε) := by
              have := radialShellConst_pos d
              exact mul_le_mul_of_nonneg_left hle_int (by positivity)
          _ = A * ε := by dsimp only [A]; ring
      have hsplit_ρ : ∫ y, (Ψ y - φ (dist x y)) ∂ρ = ∫ y, Ψ y ∂ρ - ∫ y, φ (dist x y) ∂ρ :=
        integral_sub hΨ_int_ρ hφ_int_ρ
      linarith
    rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hε : 0 < δ / A := div_pos hδ hA_pos
      have hb := hfor_eps hε
      rw [← hW0, mul_zero, zero_add, mul_div_cancel₀ _ hA_pos.ne'] at hb
      have hB0 : B_target = 0 := by simp [B_target, ← hW0]
      linarith
    · let ε₀ : ℝ := 2 * Real.sqrt W / Real.sqrt A
      have hε₀ : 0 < ε₀ := by positivity
      have hb := hfor_eps hε₀
      have hsqW : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt hW_nn
      have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_pos.le
      have hrtW : Real.sqrt W ≠ 0 := (Real.sqrt_pos.mpr hW_pos).ne'
      have hrtA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have halg : (4 / ε₀) * W + A * ε₀ = B_target := by
        dsimp only [ε₀, B_target, discrepancyWassersteinConst_def, A]
        have h1 : (4 / (2 * Real.sqrt W / Real.sqrt A)) * W =
            2 * Real.sqrt A * Real.sqrt W := by
          field_simp; nlinarith [hsqW]
        have h2 : A * (2 * Real.sqrt W / Real.sqrt A) =
            2 * Real.sqrt A * Real.sqrt W := by
          field_simp; nlinarith [hsqA]
        change (4 / (2 * Real.sqrt W / Real.sqrt A)) * W +
          A * (2 * Real.sqrt W / Real.sqrt A) =
          4 * Real.sqrt A * Real.sqrt W
        linarith
      rwa [halg] at hb
  rw [discrepancyDist_eq_iSup_radial ν ρ]
  refine ciSup_le fun φ ↦ ?_
  by_cases hφ : IsRadialTestFun φ
  · simp only [ciSup_pos hφ]
    by_cases htv : radialTV φ ≤ 1
    · simp only [ciSup_pos htv]
      refine ciSup_le fun x ↦ abs_le.mpr ⟨?_, hone_sided hφ htv x⟩
      have hneg := hone_sided hφ.neg (by rwa [radialTV_neg]) x
      simp only [integral_neg] at hneg
      linarith
    · simp only [ciSup_neg htv, Real.sSup_empty]; exact hB_nn
  · simp only [ciSup_neg hφ, Real.sSup_empty]; exact hB_nn

/-- **Proposition 2.2 (``, `main.tex:657-664`)**: for probability measures $\nu$
and $\rho$ on $\mathbb{R}^d$ ($d \ge 1$) supported in $\overline{B}_R(0)$ such that $\rho$ has
bounded density $\le M_\rho$,
$\mathscr{D}(\nu, \rho) \le C(d, M_\rho, R) \sqrt{\mathscr{W}_1(\nu, \rho)}$. -/
theorem discrepancyDist_le_const_mul_sqrt_wasserstein {d : ℕ} [NeZero d] {M_ρ R : ℝ}
    {ν ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hν_supp : ν (Metric.closedBall 0 R)ᶜ = 0) (hρ_supp : ρ (Metric.closedBall 0 R)ᶜ = 0)
    (hρ_dens : HasBoundedDensity ρ M_ρ) :
    discrepancyDist ν ρ ≤
      discrepancyWassersteinConst d M_ρ R *
        Real.sqrt (TauCeti.wassersteinEDist 1 ν ρ).toReal :=
  discrepancyDist_le_const_mul_sqrt_wasserstein_of_ne_top hρ_dens hρ_supp
    (wassersteinEDist_one_ne_top_of_closedBall hν_supp hρ_supp)

/-- **Proposition 2.3 (``, `main.tex:703-712`)**: if $X, Y : \mathrm{Fin}\,N \to
\mathbb{R}^d$ satisfy $\mathrm{dist}(X_i, Y_i) \le \delta$ for all $i$ ($\delta \ge 0$) and $\rho$
is a probability measure on $\mathbb{R}^d$ supported in $\overline{B}_R(0)$ with bounded density
$\le M_\rho$, then the empirical measures $\mu^N = \frac{1}{N} \sum_i \delta_{X_i}$ and
$\nu^N = \frac{1}{N} \sum_i \delta_{Y_i}$ satisfy
$\mathscr{D}(\mu^N, \nu^N) \le 2 c_d R^{d-1} \delta M_\rho + 2 \mathscr{D}(\mu^N, \rho)$. -/
theorem discrepancyDist_empirical_le {d N : ℕ} [NeZero d] [NeZero N]
    (X Y : Fin N → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hXY : ∀ i : Fin N, dist (X i) (Y i) ≤ δ)
    {M_ρ R : ℝ} {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ]
    (hρ_supp : ρ (Metric.closedBall 0 R)ᶜ = 0) (hρ_dens : HasBoundedDensity ρ M_ρ) :
    let μN : Measure (EuclideanSpace ℝ (Fin d)) := TauCeti.Probability.empiricalMeasureOfFintype X
    let νN : Measure (EuclideanSpace ℝ (Fin d)) := TauCeti.Probability.empiricalMeasureOfFintype Y
    discrepancyDist μN νN ≤
      2 * radialShellConst d * R ^ (d - 1) * δ * M_ρ + 2 * discrepancyDist μN ρ := by
  intro μN νN
  obtain ⟨hM_pos, hR_pos⟩ := pos_of_prob_hasBoundedDensity_closedBall hρ_dens hρ_supp
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · have hXY_eq : X = Y := funext fun i ↦ dist_le_zero.mp (hXY i)
    have hμν_eq : μN = νN := by dsimp only [μN, νN]; rw [hXY_eq]
    rw [hμν_eq, discrepancyDist_self]
    have := discrepancyDist_nonneg νN ρ
    linarith
  · let B_emp : ℝ := 2 * radialShellConst d * R ^ (d - 1) * δ * M_ρ + 2 * discrepancyDist μN ρ
    have hB_nn : 0 ≤ B_emp := by
      have := radialShellConst_pos d
      have := discrepancyDist_nonneg μN ρ
      dsimp only [B_emp]; positivity
    have hemp_int (Z : Fin N → EuclideanSpace ℝ (Fin d))
        (f : EuclideanSpace ℝ (Fin d) → ℝ) :
        ∫ y, f y ∂(TauCeti.Probability.empiricalMeasureOfFintype Z :
          Measure (EuclideanSpace ℝ (Fin d))) = (N : ℝ)⁻¹ * ∑ i : Fin N, f (Z i) := by
      rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
        TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
      simp [Fintype.card_fin]
    have hone_sided : ∀ {φ : ℝ → ℝ}, IsRadialTestFun φ → radialTV φ ≤ 1 →
        ∀ x : EuclideanSpace ℝ (Fin d),
          ∫ y, φ (dist x y) ∂νN - ∫ y, φ (dist x y) ∂μN ≤ B_emp := by
      intro φ hφ htv x
      have hp1 := lemma_phipm_part1 hφ
      have hp2 := lemma_phipm_part2 hφ hδ_pos
      have hpt_i : ∀ i : Fin N, φ (dist x (Y i)) ≤ phiEps φ δ (dist x (X i)) := fun i ↦ by
        rw [hp1.2.2.2.2.2.2.2.2.2 (dist x (Y i)) dist_nonneg, phiEps_def]
        have hhi : dist x (Y i) ≤ dist x (X i) + δ :=
          (dist_triangle x (X i) (Y i)).trans (add_le_add_right (hXY i) _)
        have hlo : dist x (X i) - δ ≤ dist x (Y i) := by
          have := dist_triangle x (Y i) (X i)
          rw [dist_comm (Y i) (X i)] at this
          linarith [hXY i]
        exact sub_le_sub (hp1.2.2.1 hhi) (hp1.2.2.2.1 hlo)
      have hsum_le : ∫ y, φ (dist x y) ∂νN - ∫ y, φ (dist x y) ∂μN ≤
          ∫ y, (phiEps φ δ (dist x y) - φ (dist x y)) ∂μN := by
        dsimp only [μN, νN]
        rw [hemp_int Y, hemp_int X, hemp_int X]
        have hN_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ sub_le_sub_right (hpt_i i) _) hN_nn
      let ψ_d : ℝ → ℝ := fun r ↦ phiEps φ δ r - φ r
      have hψ_d_rad : IsRadialTestFun ψ_d := hp2.1.sub hφ
      have hψ_d_tv : radialTV ψ_d ≤ 2 :=
        (radialTV_sub_le hp2.1 hφ).trans (by linarith [hp2.2.1])
      have hterm1 : |∫ y, ψ_d (dist x y) ∂μN - ∫ y, ψ_d (dist x y) ∂ρ| ≤
          2 * discrepancyDist μN ρ := by
        calc |∫ y, ψ_d (dist x y) ∂μN - ∫ y, ψ_d (dist x y) ∂ρ|
            ≤ discrepancyDist μN ρ * radialTV ψ_d :=
              abs_integral_radial_sub_le_discrepancyDist_mul μN ρ hψ_d_rad x
          _ ≤ discrepancyDist μN ρ * 2 :=
              mul_le_mul_of_nonneg_left hψ_d_tv (discrepancyDist_nonneg μN ρ)
          _ = 2 * discrepancyDist μN ρ := mul_comm _ _
      have hshell := integral_radial_of_hasBoundedDensity_le hR_pos.le hM_pos.le hρ_dens hρ_supp x
        hψ_d_rad.1 (fun r hr ↦ sub_nonneg.mpr (hp2.2.2.1 r hr)) hp2.2.2.2.1
      have hterm2 : ∫ y, ψ_d (dist x y) ∂ρ ≤
          2 * radialShellConst d * R ^ (d - 1) * δ * M_ρ := by
        have hle_int : (∫ r in Ioi (0 : ℝ), ψ_d r) ≤ 2 * δ :=
          hp2.2.2.2.2.trans (by nlinarith)
        calc ∫ y, ψ_d (dist x y) ∂ρ
            ≤ radialShellConst d * R ^ (d - 1) * M_ρ * ∫ r in Ioi (0 : ℝ), ψ_d r := hshell
          _ ≤ radialShellConst d * R ^ (d - 1) * M_ρ * (2 * δ) := by
              have := radialShellConst_pos d
              exact mul_le_mul_of_nonneg_left hle_int (by positivity)
          _ = 2 * radialShellConst d * R ^ (d - 1) * δ * M_ρ := by ring
      have h1 := (le_abs_self _).trans hterm1
      dsimp only [B_emp]
      linarith
    rw [discrepancyDist_comm, discrepancyDist_eq_iSup_radial νN μN]
    refine ciSup_le fun φ ↦ ?_
    by_cases hφ : IsRadialTestFun φ
    · simp only [ciSup_pos hφ]
      by_cases htv : radialTV φ ≤ 1
      · simp only [ciSup_pos htv]
        refine ciSup_le fun x ↦ abs_le.mpr ⟨?_, hone_sided hφ htv x⟩
        have hneg := hone_sided hφ.neg (by rwa [radialTV_neg]) x
        simp only [integral_neg] at hneg
        linarith
      · simp only [ciSup_neg htv, Real.sSup_empty]; exact hB_nn
    · simp only [ciSup_neg hφ, Real.sSup_empty]; exact hB_nn

end DiscrepancyWasserstein

end Papers.arxiv_2110_08099
