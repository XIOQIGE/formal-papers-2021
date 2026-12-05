module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Z. Fino and Mohamed Ali Hamza,
   "Blow-up of solutions to semilinear wave equations with a time-dependent strong damping",
   arXiv:2111.01433 (v1), https://arxiv.org/abs/2111.01433. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_01433.Defs
public import Papers.arxiv_2111_01433.LinearHomogeneous
public import Papers.arxiv_2111_01433.PowerNonlinearity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Linear Inhomogeneous Mild Solutions and Semilinear Mild Formulation

Duhamel inhomogeneous mild solutions on `H¹(ℝⁿ) × L²(ℝⁿ)` for the strongly damped wave equation,
together with energy estimates, existence/uniqueness, cocycle shift, and semilinear mild-solution
gluing:

* Linear inhomogeneous equation `u_{tt} - Δu - (1 + t)^{-β} Δu_t = F(t)` (`\label{eq3.3}`,
  `\label{eq3.6}`).
* Existence, uniqueness, and sharp energy bounds (`\label{eq3.5}`).
* Semilinear mild solutions on `[0, T]` and `[0, ∞)` (`\label{mild}`), restriction, cocycle shift,
  and gluing.

## Main declarations

* `Papers.arxiv_2111_01433.inhomFlow`, `Papers.arxiv_2111_01433.inhomVel`,
  `Papers.arxiv_2111_01433.IsInhomMildSolution`: Duhamel mild flow, velocity, and mild solution
  predicate.
* `Papers.arxiv_2111_01433.continuousOn_duhamelKernel_comp`,
  `Papers.arxiv_2111_01433.continuousOn_duhamelKernelVel_comp`,
  `continuousOn_inhomFlow`, `continuousOn_inhomVel`,
  `Papers.arxiv_2111_01433.hasDerivWithinAt_h1ValueL_inhomFlow`,
  `hasDerivWithinAt_h1ValueL_inhomFlow_Icc`: joint continuity of the Duhamel
  integrands, continuity, and time differentiability in `L²(ℝⁿ)`.
* `Papers.arxiv_2111_01433.existsUnique_inhomMildSolution`,
  `Papers.arxiv_2111_01433.norm_toLp_inhomVel_h1GradL_le`,
  `Papers.arxiv_2111_01433.norm_inhomVel_add_norm_h1GradL_le`,
  `Papers.arxiv_2111_01433.norm_h1ValueL_inhomFlow_le`: well-posedness and energy bounds.
* `Papers.arxiv_2111_01433.IsMildSolutionOn`, `Papers.arxiv_2111_01433.IsGlobalMildSolution`,
  `isGlobalMildSolution_iff_ici`, `IsMildSolutionOn.mono`,
  `Papers.arxiv_2111_01433.IsMildSolutionOn.vel_eq`, `Papers.arxiv_2111_01433.inhomFlow_shift`,
  `inhomVel_shift`, `isMildSolutionOn_glue`: semilinear mild
  solution API, cocycle shift, and gluing.

## Source correspondence

* Definition of mild solution of `(1)` (`\label{mild}`) in Section 2 of `arXiv:2111.01433v1`.
* Linear inhomogeneous problem (`\label{eq3.3}`, `\label{eq3.6}`) and well-posedness / energy
  estimates (`\label{eq3.5}`) in Subsection 3.2 of `arXiv:2111.01433v1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Interval

namespace Papers.arxiv_2111_01433

/-! ### Inhomogeneous Duhamel flow, velocity, and linear mild solution -/

/-- Inhomogeneous Duhamel mild flow `u(t) = R(t, 0)(u₀, u₁) + ∫₀ᵗ S(t, s) F(s) ds` in `H¹(ℝⁿ)`. -/
@[expose] def inhomFlow (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    (F : ℝ → L2Space n) (t : ℝ) : H1Space n :=
  homFlow n β t 0 (u₀, u₁) + ∫ s in (0 : ℝ)..t, duhamelKernel n β t s (F s)

/-- Inhomogeneous Duhamel velocity `∂_t u(t) = ∂_t R(t, 0)(u₀, u₁) + ∫₀ᵗ ∂_t S(t, s) F(s) ds`
in `L²(ℝⁿ)`. -/
@[expose] def inhomVel (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    (F : ℝ → L2Space n) (t : ℝ) : L2Space n :=
  homVel n β t 0 (u₀, u₁) + ∫ s in (0 : ℝ)..t, duhamelKernelVel n β t s (F s)

theorem inhomFlow_def (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    (F : ℝ → L2Space n) (t : ℝ) :
    inhomFlow n β u₀ u₁ F t =
      homFlow n β t 0 (u₀, u₁) + ∫ s in (0 : ℝ)..t, duhamelKernel n β t s (F s) :=
  rfl

theorem inhomVel_def (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    (F : ℝ → L2Space n) (t : ℝ) :
    inhomVel n β u₀ u₁ F t =
      homVel n β t 0 (u₀, u₁) + ∫ s in (0 : ℝ)..t, duhamelKernelVel n β t s (F s) :=
  rfl

@[simp]
theorem inhomFlow_zero (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n) (F : ℝ → L2Space n) :
    inhomFlow n β u₀ u₁ F 0 = u₀ := by
  rw [inhomFlow_def, intervalIntegral.integral_same, add_zero, homFlow_self]

@[simp]
theorem inhomVel_zero (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n) (F : ℝ → L2Space n) :
    inhomVel n β u₀ u₁ F 0 = u₁ := by
  rw [inhomVel_def, intervalIntegral.integral_same, add_zero, homVel_self]

/-- Predicate for `u : ℝ → H¹(ℝⁿ)` being a linear inhomogeneous mild solution on `[0, ∞)` with
initial data `(u₀, u₁)` and forcing `F`. -/
@[expose] def IsInhomMildSolution (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    (F : ℝ → L2Space n) (u : ℝ → H1Space n) : Prop :=
  ContinuousOn u (Ici 0) ∧ ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (u t)) (Ici 0) ∧
    u 0 = u₀ ∧ derivWithin (fun t ↦ h1ValueL n (u t)) (Ici 0) 0 = u₁ ∧
    ∀ t ∈ Ici 0, u t = inhomFlow n β u₀ u₁ F t

theorem isInhomMildSolution_def (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    (F : ℝ → L2Space n) (u : ℝ → H1Space n) :
    IsInhomMildSolution n β u₀ u₁ F u =
      (ContinuousOn u (Ici 0) ∧ ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (u t)) (Ici 0) ∧
        u 0 = u₀ ∧ derivWithin (fun t ↦ h1ValueL n (u t)) (Ici 0) 0 = u₁ ∧
        ∀ t ∈ Ici 0, u t = inhomFlow n β u₀ u₁ F t) :=
  rfl

@[simp]
theorem isInhomMildSolution_iff {n : ℕ} {β : ℝ} {u₀ : H1Space n} {u₁ : L2Space n}
    {F : ℝ → L2Space n} {u : ℝ → H1Space n} :
    IsInhomMildSolution n β u₀ u₁ F u ↔
      ContinuousOn u (Ici 0) ∧ ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (u t)) (Ici 0) ∧
        u 0 = u₀ ∧ derivWithin (fun t ↦ h1ValueL n (u t)) (Ici 0) 0 = u₁ ∧
        ∀ t ∈ Ici 0, u t = inhomFlow n β u₀ u₁ F t :=
  Iff.rfl

/-! ### Joint continuity and interval-integral continuity -/

private lemma continuousOn_clm_family_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : ℝ → ℝ → E →L[ℝ] G) (hT : ∀ g : E, Continuous (fun p : ℝ × ℝ ↦ T p.1 p.2 g))
    {S : Set ℝ} {F : ℝ → E} (hF : ContinuousOn F S) :
    ContinuousOn (fun p : ℝ × ℝ ↦ T p.1 p.2 (F p.2)) (S ×ˢ S) := by
  intro p₀ hp₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let K : Set (ℝ × ℝ) := Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ Icc (p₀.2 - 1) (p₀.2 + 1)
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_mem : K ∈ 𝓝 p₀ :=
    prod_mem_nhds (Icc_mem_nhds (sub_one_lt p₀.1) (lt_add_one p₀.1))
      (Icc_mem_nhds (sub_one_lt p₀.2) (lt_add_one p₀.2))
  have hbound : ∀ g : E, ∃ C : ℝ, ∀ q : K, ‖T q.1.1 q.1.2 g‖ ≤ C := by
    intro g
    obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn (hT g).continuousOn
    exact ⟨C, fun q ↦ hC q.1 q.2⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun q : K ↦ T q.1.1 q.1.2) hbound
  have hK_ev : ∀ᶠ p : ℝ × ℝ in 𝓝[S ×ˢ S] p₀, p ∈ K := nhdsWithin_le_nhds hK_mem
  have hF_tend : Tendsto (fun p : ℝ × ℝ ↦ F p.2) (𝓝[S ×ˢ S] p₀) (𝓝 (F p₀.2)) :=
    (hF p₀.2 hp₀.2).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hp ↦ hp.2⟩)
  have hT_tend : Tendsto (fun p : ℝ × ℝ ↦ T p.1 p.2 (F p₀.2)) (𝓝[S ×ˢ S] p₀)
      (𝓝 (T p₀.1 p₀.2 (F p₀.2))) :=
    ((hT (F p₀.2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hrhs : Tendsto (fun p : ℝ × ℝ ↦ C * ‖F p.2 - F p₀.2‖ +
      ‖T p.1 p.2 (F p₀.2) - T p₀.1 p₀.2 (F p₀.2)‖) (𝓝[S ×ˢ S] p₀) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ × ℝ ↦ C * ‖F p.2 - F p₀.2‖) (𝓝[S ×ˢ S] p₀) (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using
        tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hF_tend)
    have h2 : Tendsto (fun p : ℝ × ℝ ↦ ‖T p.1 p.2 (F p₀.2) - T p₀.1 p₀.2 (F p₀.2)‖)
        (𝓝[S ×ˢ S] p₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hT_tend
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
  filter_upwards [hK_ev] with p hp
  calc ‖T p.1 p.2 (F p.2) - T p₀.1 p₀.2 (F p₀.2)‖
      = ‖T p.1 p.2 (F p.2 - F p₀.2) + (T p.1 p.2 (F p₀.2) - T p₀.1 p₀.2 (F p₀.2))‖ := by
          rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖T p.1 p.2 (F p.2 - F p₀.2)‖ + ‖T p.1 p.2 (F p₀.2) - T p₀.1 p₀.2 (F p₀.2)‖ :=
          norm_add_le _ _
    _ ≤ ‖T p.1 p.2‖ * ‖F p.2 - F p₀.2‖ + ‖T p.1 p.2 (F p₀.2) - T p₀.1 p₀.2 (F p₀.2)‖ := by
          gcongr; exact (T p.1 p.2).le_opNorm _
    _ ≤ C * ‖F p.2 - F p₀.2‖ + ‖T p.1 p.2 (F p₀.2) - T p₀.1 p₀.2 (F p₀.2)‖ := by
          gcongr; exact hC ⟨p, hp⟩

/-- Joint continuity of `(t, s) ↦ duhamelKernel n β t s (F s)` in `H¹(ℝⁿ)` on `S ×ˢ S` whenever
`F` is continuous on `S`. -/
theorem continuousOn_duhamelKernel_comp (n : ℕ) (β : ℝ) {S : Set ℝ} {F : ℝ → L2Space n}
    (hF : ContinuousOn F S) :
    ContinuousOn (fun p : ℝ × ℝ ↦ duhamelKernel n β p.1 p.2 (F p.2)) (S ×ˢ S) :=
  continuousOn_clm_family_comp (duhamelKernel n β) (continuous_duhamelKernel_uncurry n β) hF

/-- Joint continuity of `(t, s) ↦ duhamelKernel n β t s (F s)` in `H¹(ℝⁿ)` on `[0, ∞)²`. -/
theorem continuousOn_duhamelKernel_comp_Ici (n : ℕ) (β : ℝ) {F : ℝ → L2Space n}
    (hF : ContinuousOn F (Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ duhamelKernel n β p.1 p.2 (F p.2)) (Ici 0 ×ˢ Ici 0) :=
  continuousOn_duhamelKernel_comp n β hF

/-- Joint continuity of `(t, s) ↦ duhamelKernel n β t s (F s)` in `H¹(ℝⁿ)` on `[0, T]²`. -/
theorem continuousOn_duhamelKernel_comp_Icc (n : ℕ) (β : ℝ) {T : ℝ} {F : ℝ → L2Space n}
    (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ duhamelKernel n β p.1 p.2 (F p.2)) (Icc 0 T ×ˢ Icc 0 T) :=
  continuousOn_duhamelKernel_comp n β hF

/-- Joint continuity of `(t, s) ↦ duhamelKernelVel n β t s (F s)` in `L²(ℝⁿ)` on `S ×ˢ S`
whenever `F` is continuous on `S`. -/
theorem continuousOn_duhamelKernelVel_comp (n : ℕ) (β : ℝ) {S : Set ℝ} {F : ℝ → L2Space n}
    (hF : ContinuousOn F S) :
    ContinuousOn (fun p : ℝ × ℝ ↦ duhamelKernelVel n β p.1 p.2 (F p.2)) (S ×ˢ S) :=
  continuousOn_clm_family_comp (duhamelKernelVel n β) (continuous_duhamelKernelVel_uncurry n β) hF

/-- Joint continuity of `(t, s) ↦ duhamelKernelVel n β t s (F s)` in `L²(ℝⁿ)` on `[0, ∞)²`. -/
theorem continuousOn_duhamelKernelVel_comp_Ici (n : ℕ) (β : ℝ) {F : ℝ → L2Space n}
    (hF : ContinuousOn F (Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ duhamelKernelVel n β p.1 p.2 (F p.2)) (Ici 0 ×ˢ Ici 0) :=
  continuousOn_duhamelKernelVel_comp n β hF

/-- Joint continuity of `(t, s) ↦ duhamelKernelVel n β t s (F s)` in `L²(ℝⁿ)` on `[0, T]²`. -/
theorem continuousOn_duhamelKernelVel_comp_Icc (n : ℕ) (β : ℝ) {T : ℝ} {F : ℝ → L2Space n}
    (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ duhamelKernelVel n β p.1 p.2 (F p.2)) (Icc 0 T ×ˢ Icc 0 T) :=
  continuousOn_duhamelKernelVel_comp n β hF

private lemma continuousOn_slice_right_Icc {E : Type*} [TopologicalSpace E] (K : ℝ → ℝ → E)
    {a b t : ℝ} (ht : t ∈ Icc a b)
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (fun s ↦ K t s) (Icc a b) :=
  hK.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ ⟨ht, hs⟩

private lemma intervalIntegrable_slice_Icc {E : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ → E) {a b t u v : ℝ} (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Icc a b ×ˢ Icc a b)) :
    IntervalIntegrable (fun s ↦ K t s) volume u v :=
  ((continuousOn_slice_right_Icc K ht hK).mono (uIcc_subset_Icc hu hv)).intervalIntegrable

private lemma intervalIntegrable_duhamelKernel {n : ℕ} (β : ℝ) {T t u v : ℝ}
    {F : ℝ → L2Space n} (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T)
    (hF : ContinuousOn F (Icc 0 T)) :
    IntervalIntegrable (fun s ↦ duhamelKernel n β t s (F s)) volume u v :=
  intervalIntegrable_slice_Icc (fun τ s ↦ duhamelKernel n β τ s (F s)) ht hu hv
    (continuousOn_duhamelKernel_comp_Icc n β hF)

private lemma intervalIntegrable_duhamelKernelVel {n : ℕ} (β : ℝ) {T t u v : ℝ}
    {F : ℝ → L2Space n} (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T)
    (hF : ContinuousOn F (Icc 0 T)) :
    IntervalIntegrable (fun s ↦ duhamelKernelVel n β t s (F s)) volume u v :=
  intervalIntegrable_slice_Icc (fun τ s ↦ duhamelKernelVel n β τ s (F s)) ht hu hv
    (continuousOn_duhamelKernelVel_comp_Icc n β hF)

private lemma mem_nhdsWithin_Icc_of_lt {a b x : ℝ} (hxb : x < b) :
    Icc a b ∈ 𝓝[Ici a] x :=
  mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hxb, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩

private lemma continuousOn_intervalIntegral_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : ℝ → ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (fun t ↦ ∫ s in a..t, K t s) (Icc a b) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hbox_cpt : IsCompact (Icc a b ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hbox_cpt.exists_bound_of_continuousOn hK
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ p ∈ Icc a b ×ˢ Icc a b, ‖K p.1 p.2‖ ≤ M := fun p hp ↦
    (hM₀ p hp).trans (le_trans (le_max_left _ _) (by linarith))
  let η : ℝ := ε / (2 * ((b - a) + 1))
  have hη_pos : 0 < η := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  have huc := hbox_cpt.uniformContinuousOn_of_continuous hK
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
  refine ⟨min δ₁ (ε / (2 * M)), lt_min hδ₁_pos (by positivity), fun t ht hdist ↦ ?_⟩
  have hdist1 : dist t t₀ < δ₁ := hdist.trans_le (min_le_left _ _)
  have hdist2 : dist t t₀ < ε / (2 * M) := hdist.trans_le (min_le_right _ _)
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hi0 := intervalIntegrable_slice_Icc K ht ha_mem ht₀ hK
  have hi1 := intervalIntegrable_slice_Icc K ht ht₀ ht hK
  have hi_t₀ := intervalIntegrable_slice_Icc K ht₀ ha_mem ht₀ hK
  have hsplit : (∫ s in a..t, K t s) - ∫ s in a..t₀, K t₀ s =
      (∫ s in a..t₀, K t s - K t₀ s) + ∫ s in t₀..t, K t s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi0 hi1,
      add_sub_right_comm, ← intervalIntegral.integral_sub hi0 hi_t₀]
  have hterm1 : ‖∫ s in a..t₀, K t s - K t₀ s‖ < ε / 2 := by
    have hle0 : ‖∫ s in a..t₀, K t s - K t₀ s‖ ≤ η * |t₀ - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_mem : s ∈ Icc a b := uIcc_subset_Icc ha_mem ht₀ (uIoc_subset_uIcc hs)
      have hpd : dist (t, s) (t₀, s) < δ₁ := by
        simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist1
      simpa only [dist_eq_norm] using (hδ₁ (t, s) ⟨ht, hs_mem⟩ (t₀, s) ⟨ht₀, hs_mem⟩ hpd).le
    have hle1 : |t₀ - a| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht₀.1)]
      linarith [ht₀.2]
    calc ‖∫ s in a..t₀, K t s - K t₀ s‖ ≤ η * |t₀ - a| := hle0
      _ ≤ η * (b - a) := mul_le_mul_of_nonneg_left hle1 hη_pos.le
      _ < η * ((b - a) + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη_pos
      _ = ε / 2 := by dsimp only [η]; field_simp
  have hterm2 : ‖∫ s in t₀..t, K t s‖ < ε / 2 := by
    have hle2 : ‖∫ s in t₀..t, K t s‖ ≤ M * |t - t₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      exact hM_bound (t, s) ⟨ht, uIcc_subset_Icc ht₀ ht (uIoc_subset_uIcc hs)⟩
    calc ‖∫ s in t₀..t, K t s‖ ≤ M * |t - t₀| := hle2
      _ = M * dist t t₀ := by rw [Real.dist_eq]
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hdist2 hM_pos
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm, hsplit]
  exact ((norm_add_le _ _).trans_lt (add_lt_add hterm1 hterm2)).trans_eq (add_halves ε)

/-- Continuity on `[0, T]` of the Duhamel integral `t ↦ ∫₀ᵗ S(t, s) F(s) ds` in `H¹(ℝⁿ)`. -/
theorem continuousOn_duhamelIntegral_Icc (n : ℕ) (β : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → L2Space n} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, duhamelKernel n β t s (F s)) (Icc 0 T) :=
  continuousOn_intervalIntegral_Icc (fun τ s ↦ duhamelKernel n β τ s (F s)) hT
    (continuousOn_duhamelKernel_comp_Icc n β hF)

/-- Continuity on `[0, ∞)` of the Duhamel integral `t ↦ ∫₀ᵗ S(t, s) F(s) ds` in `H¹(ℝⁿ)`. -/
theorem continuousOn_duhamelIntegral_Ici (n : ℕ) (β : ℝ) {F : ℝ → L2Space n}
    (hF : ContinuousOn F (Ici 0)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, duhamelKernel n β t s (F s)) (Ici 0) := by
  intro t₀ ht₀
  have hT : 0 ≤ t₀ + 1 := by linarith [mem_Ici.mp ht₀]
  have hcont := continuousOn_duhamelIntegral_Icc n β (T := t₀ + 1) hT
    (hF.mono Icc_subset_Ici_self)
  exact (hcont t₀ ⟨ht₀, le_of_lt (lt_add_one t₀)⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_Icc_of_lt (lt_add_one t₀))

/-- Continuity on `[0, T]` of the velocity Duhamel integral `t ↦ ∫₀ᵗ ∂_t S(t, s) F(s) ds`
in `L²(ℝⁿ)`. -/
theorem continuousOn_duhamelVelIntegral_Icc (n : ℕ) (β : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → L2Space n} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, duhamelKernelVel n β t s (F s)) (Icc 0 T) :=
  continuousOn_intervalIntegral_Icc (fun τ s ↦ duhamelKernelVel n β τ s (F s)) hT
    (continuousOn_duhamelKernelVel_comp_Icc n β hF)

/-- Continuity on `[0, ∞)` of the velocity Duhamel integral `t ↦ ∫₀ᵗ ∂_t S(t, s) F(s) ds`
in `L²(ℝⁿ)`. -/
theorem continuousOn_duhamelVelIntegral_Ici (n : ℕ) (β : ℝ) {F : ℝ → L2Space n}
    (hF : ContinuousOn F (Ici 0)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, duhamelKernelVel n β t s (F s)) (Ici 0) := by
  intro t₀ ht₀
  have hT : 0 ≤ t₀ + 1 := by linarith [mem_Ici.mp ht₀]
  have hcont := continuousOn_duhamelVelIntegral_Icc n β (T := t₀ + 1) hT
    (hF.mono Icc_subset_Ici_self)
  exact (hcont t₀ ⟨ht₀, le_of_lt (lt_add_one t₀)⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_Icc_of_lt (lt_add_one t₀))

/-- Continuity of `inhomFlow n β u₀ u₁ F` on `[0, T]` in `H¹(ℝⁿ)`. -/
theorem continuousOn_inhomFlow_Icc (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {T : ℝ} (hT : 0 ≤ T) {F : ℝ → L2Space n} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (inhomFlow n β u₀ u₁ F) (Icc 0 T) :=
  ((continuous_homFlow_uncurry n β (u₀, u₁)).comp
    (continuous_id.prodMk continuous_const)).continuousOn.add
      (continuousOn_duhamelIntegral_Icc n β hT hF)

/-- Continuity of `inhomFlow n β u₀ u₁ F` on `[0, ∞)` in `H¹(ℝⁿ)`. -/
theorem continuousOn_inhomFlow (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {F : ℝ → L2Space n} (hF : ContinuousOn F (Ici 0)) :
    ContinuousOn (inhomFlow n β u₀ u₁ F) (Ici 0) :=
  ((continuous_homFlow_uncurry n β (u₀, u₁)).comp
    (continuous_id.prodMk continuous_const)).continuousOn.add
      (continuousOn_duhamelIntegral_Ici n β hF)

/-- Continuity of `inhomVel n β u₀ u₁ F` on `[0, T]` in `L²(ℝⁿ)`. -/
theorem continuousOn_inhomVel_Icc (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {T : ℝ} (hT : 0 ≤ T) {F : ℝ → L2Space n} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (inhomVel n β u₀ u₁ F) (Icc 0 T) :=
  ((continuous_homVel_uncurry n β (u₀, u₁)).comp
    (continuous_id.prodMk continuous_const)).continuousOn.add
      (continuousOn_duhamelVelIntegral_Icc n β hT hF)

/-- Continuity of `inhomVel n β u₀ u₁ F` on `[0, ∞)` in `L²(ℝⁿ)`. -/
theorem continuousOn_inhomVel (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {F : ℝ → L2Space n} (hF : ContinuousOn F (Ici 0)) :
    ContinuousOn (inhomVel n β u₀ u₁ F) (Ici 0) :=
  ((continuous_homVel_uncurry n β (u₀, u₁)).comp
    (continuous_id.prodMk continuous_const)).continuousOn.add
      (continuousOn_duhamelVelIntegral_Ici n β hF)

/-! ### Time differentiability in `L²(ℝⁿ)` -/

private lemma h1ValueL_duhamelIntegral_eq (n : ℕ) (β : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {F : ℝ → L2Space n} (hF : ContinuousOn F (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    h1ValueL n (∫ s in (0 : ℝ)..t, duhamelKernel n β t s (F s)) =
      ∫ s in (0 : ℝ)..t, h1ValueL n (duhamelKernel n β t s (F s)) :=
  ((h1ValueL n).intervalIntegral_comp_comm
    (intervalIntegrable_duhamelKernel β ht (left_mem_Icc.mpr hT) ht hF)).symm

private lemma kernel_sub_eq_integral_vel {n : ℕ} {β T t₀ t s : ℝ} {F : ℝ → L2Space n}
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ duhamelKernelVel n β p.1 p.2 (F p.2))
      (Icc 0 T ×ˢ Icc 0 T))
    (hs0 : 0 ≤ s) (hst₀ : s ≤ t₀) (hst : s ≤ t) (ht₀ : t₀ ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    h1ValueL n (duhamelKernel n β t s (F s)) - h1ValueL n (duhamelKernel n β t₀ s (F s)) =
      ∫ τ in t₀..t, duhamelKernelVel n β τ s (F s) := by
  have hs_mem : s ∈ Icc 0 T := ⟨hs0, hst₀.trans ht₀.2⟩
  have hV_int : IntervalIntegrable (fun τ ↦ duhamelKernelVel n β τ s (F s)) volume t₀ t :=
    (hV_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hτ ↦ ⟨uIcc_subset_Icc ht₀ ht hτ, hs_mem⟩).intervalIntegrable
  have hderiv : ∀ τ ∈ Ioo (min t₀ t) (max t₀ t),
      HasDerivWithinAt (fun ρ ↦ h1ValueL n (duhamelKernel n β ρ s (F s)))
        (duhamelKernelVel n β τ s (F s)) (Ioi τ) τ := by
    intro τ hτ
    have hs_lt : s < τ := (le_min hst₀ hst).trans_lt hτ.1
    exact ((hasDerivWithinAt_h1ValueL_duhamelKernel n β (F s) hs0 hs_lt.le).hasDerivAt
      (Ici_mem_nhds hs_lt)).hasDerivWithinAt
  have hcont : ContinuousOn (fun ρ ↦ h1ValueL n (duhamelKernel n β ρ s (F s))) [[t₀, t]] :=
    ((h1ValueL n).continuous.comp
      ((continuous_duhamelKernel_uncurry n β (F s)).comp
        (continuous_id.prodMk continuous_const))).continuousOn
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hderiv hV_int).symm

private lemma abs_sub_le_of_mem_uIcc {a b τ : ℝ} (hτ : τ ∈ uIcc a b) :
    |τ - a| ≤ |b - a| := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hτ
    rw [abs_of_nonneg (sub_nonneg.mpr hτ.1), abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith [hτ.2]
  · rw [uIcc_of_ge hba] at hτ
    rw [abs_of_nonpos (sub_nonpos.mpr hτ.2), abs_of_nonpos (sub_nonpos.mpr hba)]
    linarith [hτ.1]

private lemma norm_integral_kernel_sub_vel_le {n : ℕ} {β T t₀ t b ε δ₁ : ℝ}
    {F : ℝ → L2Space n}
    (hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ duhamelKernelVel n β p.1 p.2 (F p.2))
      (Icc 0 T ×ˢ Icc 0 T))
    (hε : 0 < ε)
    (hδ₁ : ∀ p ∈ Icc 0 T ×ˢ Icc 0 T, ∀ q ∈ Icc 0 T ×ˢ Icc 0 T, dist p q < δ₁ →
      dist (duhamelKernelVel n β p.1 p.2 (F p.2))
        (duhamelKernelVel n β q.1 q.2 (F q.2)) < ε / (4 * (T + 1)))
    (ht₀ : t₀ ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hdist : dist t t₀ < δ₁)
    (hb0 : 0 ≤ b) (hbt₀ : b ≤ t₀) (hbt : b ≤ t) :
    ‖∫ s in (0 : ℝ)..b,
        h1ValueL n (duhamelKernel n β t s (F s)) - h1ValueL n (duhamelKernel n β t₀ s (F s)) -
          (t - t₀) • duhamelKernelVel n β t₀ s (F s)‖ ≤ (ε / 4) * |t - t₀| := by
  let η : ℝ := ε / (4 * (T + 1))
  have hT0 : 0 ≤ T := ht₀.1.trans ht₀.2
  have hη_pos : 0 < η := by positivity
  have hpt : ‖∫ s in (0 : ℝ)..b,
      h1ValueL n (duhamelKernel n β t s (F s)) - h1ValueL n (duhamelKernel n β t₀ s (F s)) -
        (t - t₀) • duhamelKernelVel n β t₀ s (F s)‖ ≤ η * |t - t₀| * |b - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_u : s ∈ Icc 0 b := uIcc_of_le hb0 ▸ uIoc_subset_uIcc hs
    have hs_mem : s ∈ Icc 0 T := ⟨hs_u.1, (hs_u.2.trans hbt₀).trans ht₀.2⟩
    have hsub := kernel_sub_eq_integral_vel hV_cont hs_u.1 (hs_u.2.trans hbt₀)
      (hs_u.2.trans hbt) ht₀ ht
    have hconst : (t - t₀) • duhamelKernelVel n β t₀ s (F s) =
        ∫ _ in t₀..t, duhamelKernelVel n β t₀ s (F s) :=
      (intervalIntegral.integral_const (duhamelKernelVel n β t₀ s (F s))).symm
    have hV_int : IntervalIntegrable (fun τ ↦ duhamelKernelVel n β τ s (F s)) volume t₀ t :=
      (hV_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hτ ↦ ⟨uIcc_subset_Icc ht₀ ht hτ, hs_mem⟩).intervalIntegrable
    rw [hsub, hconst, ← intervalIntegral.integral_sub hV_int intervalIntegrable_const]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    have hτ_u : τ ∈ [[t₀, t]] := uIoc_subset_uIcc hτ
    have hpd : dist (τ, s) (t₀, s) < δ₁ := by
      have hτd : dist τ t₀ ≤ dist t t₀ := by
        simpa only [Real.dist_eq] using abs_sub_le_of_mem_uIcc hτ_u
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hτd.trans_lt hdist
    simpa only [dist_eq_norm] using
      (hδ₁ (τ, s) ⟨uIcc_subset_Icc ht₀ ht hτ_u, hs_mem⟩ (t₀, s) ⟨ht₀, hs_mem⟩ hpd).le
  have hb_abs : |b - 0| ≤ T + 1 := by
    rw [sub_zero, abs_of_nonneg hb0]
    linarith [hbt₀.trans ht₀.2]
  calc ‖∫ s in (0 : ℝ)..b,
        h1ValueL n (duhamelKernel n β t s (F s)) - h1ValueL n (duhamelKernel n β t₀ s (F s)) -
          (t - t₀) • duhamelKernelVel n β t₀ s (F s)‖
      ≤ η * |t - t₀| * |b - 0| := hpt
    _ = (η * |b - 0|) * |t - t₀| := by ring
    _ ≤ (η * (T + 1)) * |t - t₀| := by gcongr
    _ = (ε / 4) * |t - t₀| := by
        have hT1 : T + 1 ≠ 0 := by linarith [ht₀.1, ht₀.2]
        dsimp only [η]
        field_simp [hT1]

private lemma hasDerivWithinAt_h1ValueL_duhamelIntegral_Icc (n : ℕ) (β : ℝ) {T : ℝ}
    (hT : 0 < T) {F : ℝ → L2Space n} (hF : ContinuousOn F (Icc 0 T)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ h1ValueL n (∫ s in (0 : ℝ)..t, duhamelKernel n β t s (F s)))
      (∫ s in (0 : ℝ)..t₀, duhamelKernelVel n β t₀ s (F s)) (Icc 0 T) t₀ := by
  let G : ℝ → ℝ → L2Space n := fun τ s ↦ h1ValueL n (duhamelKernel n β τ s (F s))
  let V : ℝ → ℝ → L2Space n := fun τ s ↦ duhamelKernelVel n β τ s (F s)
  let I : ℝ → L2Space n := fun t ↦ ∫ s in (0 : ℝ)..t, G t s
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc 0 T ×ˢ Icc 0 T) :=
    (h1ValueL n).continuous.comp_continuousOn (continuousOn_duhamelKernel_comp_Icc n β hF)
  have hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 p.2) (Icc 0 T ×ˢ Icc 0 T) :=
    continuousOn_duhamelKernelVel_comp_Icc n β hF
  suffices hI : HasDerivWithinAt I (∫ s in (0 : ℝ)..t₀, V t₀ s) (Icc 0 T) t₀ by
    refine hI.congr (fun t ht ↦ h1ValueL_duhamelIntegral_eq n β hT.le hF ht)
      (h1ValueL_duhamelIntegral_eq n β hT.le hF ht₀)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  have hbox_cpt : IsCompact (Icc 0 T ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hbox_cpt.exists_bound_of_continuousOn hV_cont
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ p ∈ Icc 0 T ×ˢ Icc 0 T, ‖V p.1 p.2‖ ≤ M := fun p hp ↦
    (hM₀ p hp).trans (le_trans (le_max_left _ _) (by linarith))
  have hV_uc := hbox_cpt.uniformContinuousOn_of_continuous hV_cont
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hV_uc (ε / (4 * (T + 1)))
    (by positivity)
  have hG_zero : G t₀ t₀ = 0 := by
    simp only [G, duhamelKernel_self, map_zero]
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp
    (hG_cont (t₀, t₀) ⟨ht₀, ht₀⟩) (ε / 4) (by positivity)
  refine ⟨min δ₁ (min δ₂ (ε / (4 * M))), lt_min hδ₁_pos (lt_min hδ₂_pos (by positivity)), ?_⟩
  intro t hdist ht
  have hdist1 : dist t t₀ < δ₁ := hdist.trans_le (min_le_left _ _)
  have hdist2 : dist t t₀ < δ₂ := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdist3 : dist t t₀ < ε / (4 * M) :=
    hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hG_norm : ∀ a b, a ∈ Icc 0 T → b ∈ Icc 0 T → dist a t₀ < δ₂ → dist b t₀ < δ₂ →
      ‖G a b‖ ≤ ε / 4 := fun a b ha hb hda hdb ↦ by
    have hdp : dist (a, b) (t₀, t₀) < δ₂ := by
      rw [Prod.dist_eq]
      exact max_lt hda hdb
    have hlt := hδ₂ ⟨ha, hb⟩ hdp
    rw [dist_eq_norm, hG_zero, sub_zero] at hlt
    exact hlt.le
  rcases le_total t₀ t with ht₀t | htt₀
  · have hGt_0t₀ := intervalIntegrable_slice_Icc G ht h0_mem ht₀ hG_cont
    have hGt_t₀t := intervalIntegrable_slice_Icc G ht ht₀ ht hG_cont
    have hGt₀_0t₀ := intervalIntegrable_slice_Icc G ht₀ h0_mem ht₀ hG_cont
    have hVt₀_0t₀ : IntervalIntegrable (fun s ↦ (t - t₀) • V t₀ s) volume 0 t₀ :=
      (intervalIntegrable_slice_Icc V ht₀ h0_mem ht₀ hV_cont).smul (t - t₀)
    have hsplit : I t - I t₀ - (t - t₀) • ∫ s in (0 : ℝ)..t₀, V t₀ s =
        (∫ s in (0 : ℝ)..t₀, G t s - G t₀ s - (t - t₀) • V t₀ s) + ∫ s in t₀..t, G t s := by
      dsimp only [I]
      rw [← intervalIntegral.integral_add_adjacent_intervals hGt_0t₀ hGt_t₀t,
        add_sub_right_comm, ← intervalIntegral.integral_sub hGt_0t₀ hGt₀_0t₀,
        add_sub_right_comm, ← intervalIntegral.integral_smul,
        ← intervalIntegral.integral_sub (hGt_0t₀.sub hGt₀_0t₀) hVt₀_0t₀]
    have hterm1 := norm_integral_kernel_sub_vel_le hV_cont hε hδ₁ ht₀ ht hdist1
      ht₀.1 le_rfl ht₀t
    have hterm2 : ‖∫ s in t₀..t, G t s‖ ≤ (ε / 4) * |t - t₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_u : s ∈ [[t₀, t]] := uIoc_subset_uIcc hs
      have hds : dist s t₀ < δ₂ :=
        (by simpa only [Real.dist_eq] using abs_sub_le_of_mem_uIcc hs_u :
          dist s t₀ ≤ dist t t₀).trans_lt hdist2
      exact hG_norm t s ht (uIcc_subset_Icc ht₀ ht hs_u) hdist2 hds
    rw [hsplit]
    calc ‖(∫ s in (0 : ℝ)..t₀, G t s - G t₀ s - (t - t₀) • V t₀ s) + ∫ s in t₀..t, G t s‖
        ≤ ‖∫ s in (0 : ℝ)..t₀, G t s - G t₀ s - (t - t₀) • V t₀ s‖ + ‖∫ s in t₀..t, G t s‖ :=
            norm_add_le _ _
      _ ≤ (ε / 4) * |t - t₀| + (ε / 4) * |t - t₀| := add_le_add hterm1 hterm2
      _ ≤ ε * ‖t - t₀‖ := by
          rw [Real.norm_eq_abs, ← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith only [hε]) (abs_nonneg _)
  · have hGt_0t := intervalIntegrable_slice_Icc G ht h0_mem ht hG_cont
    have hGt₀_0t := intervalIntegrable_slice_Icc G ht₀ h0_mem ht hG_cont
    have hGt₀_tt₀ := intervalIntegrable_slice_Icc G ht₀ ht ht₀ hG_cont
    have hVt₀_0t := intervalIntegrable_slice_Icc V ht₀ h0_mem ht hV_cont
    have hVt₀_0t_smul : IntervalIntegrable (fun s ↦ (t - t₀) • V t₀ s) volume 0 t :=
      hVt₀_0t.smul (t - t₀)
    have hVt₀_tt₀ := intervalIntegrable_slice_Icc V ht₀ ht ht₀ hV_cont
    have hsplit : I t - I t₀ - (t - t₀) • ∫ s in (0 : ℝ)..t₀, V t₀ s =
        (∫ s in (0 : ℝ)..t, G t s - G t₀ s - (t - t₀) • V t₀ s) -
          (∫ s in t..t₀, G t₀ s) - (t - t₀) • ∫ s in t..t₀, V t₀ s := by
      dsimp only [I]
      rw [← intervalIntegral.integral_add_adjacent_intervals hGt₀_0t hGt₀_tt₀,
        ← intervalIntegral.integral_add_adjacent_intervals hVt₀_0t hVt₀_tt₀,
        smul_add, ← intervalIntegral.integral_smul]
      have h12 : (∫ s in (0 : ℝ)..t, G t s) - ((∫ s in (0 : ℝ)..t, G t₀ s) +
          ∫ s in t..t₀, G t₀ s) =
          (∫ s in (0 : ℝ)..t, G t s - G t₀ s) - ∫ s in t..t₀, G t₀ s := by
        rw [sub_add_eq_sub_sub, ← intervalIntegral.integral_sub hGt_0t hGt₀_0t]
      rw [h12, sub_add_eq_sub_sub, sub_right_comm _ (∫ s in t..t₀, G t₀ s),
        ← intervalIntegral.integral_sub (hGt_0t.sub hGt₀_0t) hVt₀_0t_smul]
    have hterm1 := norm_integral_kernel_sub_vel_le hV_cont hε hδ₁ ht₀ ht hdist1
      ht.1 htt₀ le_rfl
    have hterm2 : ‖∫ s in t..t₀, G t₀ s‖ ≤ (ε / 4) * |t - t₀| := by
      rw [abs_sub_comm]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_u : s ∈ [[t, t₀]] := uIoc_subset_uIcc hs
      have hds : dist s t₀ < δ₂ := by
        rw [uIcc_of_le htt₀] at hs_u
        have hle : dist s t₀ ≤ dist t t₀ := by
          rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_u.2),
            abs_of_nonpos (sub_nonpos.mpr htt₀)]
          linarith [hs_u.1]
        exact hle.trans_lt hdist2
      exact hG_norm t₀ s ht₀ (uIcc_subset_Icc ht ht₀ hs_u) (by simp [hδ₂_pos]) hds
    have hterm3 : ‖(t - t₀) • ∫ s in t..t₀, V t₀ s‖ ≤ (ε / 4) * |t - t₀| := by
      have hV_int : ‖∫ s in t..t₀, V t₀ s‖ ≤ M * |t₀ - t| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        exact hM_bound (t₀, s) ⟨ht₀, uIcc_subset_Icc ht ht₀ (uIoc_subset_uIcc hs)⟩
      rw [norm_smul, Real.norm_eq_abs]
      have hlt : M * |t - t₀| ≤ ε / 4 := by
        rw [← Real.dist_eq]
        calc M * dist t t₀ ≤ M * (ε / (4 * M)) := mul_le_mul_of_nonneg_left hdist3.le hM_pos.le
          _ = ε / 4 := by field_simp
      calc |t - t₀| * ‖∫ s in t..t₀, V t₀ s‖
          ≤ |t - t₀| * (M * |t₀ - t|) := mul_le_mul_of_nonneg_left hV_int (abs_nonneg _)
        _ = (M * |t - t₀|) * |t - t₀| := by rw [abs_sub_comm]; ring
        _ ≤ (ε / 4) * |t - t₀| := mul_le_mul_of_nonneg_right hlt (abs_nonneg _)
    rw [hsplit]
    calc ‖(∫ s in (0 : ℝ)..t, G t s - G t₀ s - (t - t₀) • V t₀ s) -
            (∫ s in t..t₀, G t₀ s) - (t - t₀) • ∫ s in t..t₀, V t₀ s‖
        ≤ ‖(∫ s in (0 : ℝ)..t, G t s - G t₀ s - (t - t₀) • V t₀ s) -
            ∫ s in t..t₀, G t₀ s‖ + ‖(t - t₀) • ∫ s in t..t₀, V t₀ s‖ := norm_sub_le _ _
      _ ≤ (‖∫ s in (0 : ℝ)..t, G t s - G t₀ s - (t - t₀) • V t₀ s‖ +
            ‖∫ s in t..t₀, G t₀ s‖) + ‖(t - t₀) • ∫ s in t..t₀, V t₀ s‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (ε / 4) * |t - t₀| + (ε / 4) * |t - t₀| + (ε / 4) * |t - t₀| :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
      _ ≤ ε * ‖t - t₀‖ := by
          rw [Real.norm_eq_abs, ← add_mul, ← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith only [hε]) (abs_nonneg _)

/-- Time differentiability of `t ↦ h1ValueL n (inhomFlow n β u₀ u₁ F t)` within `[0, T]` (`T > 0`)
when `F` is continuous on `[0, T]`. -/
theorem hasDerivWithinAt_h1ValueL_inhomFlow_Icc (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {T : ℝ} (hT : 0 < T) {F : ℝ → L2Space n} (hF : ContinuousOn F (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ h1ValueL n (inhomFlow n β u₀ u₁ F τ))
      (inhomVel n β u₀ u₁ F t) (Icc 0 T) t := by
  have hhom := (hasDerivWithinAt_h1ValueL_homFlow n β (u₀, u₁) le_rfl ht.1).mono
    (fun _ hx ↦ hx.1 : Icc 0 T ⊆ Ici 0)
  have hinh := hasDerivWithinAt_h1ValueL_duhamelIntegral_Icc n β hT hF ht
  have heq : (fun τ ↦ h1ValueL n (inhomFlow n β u₀ u₁ F τ)) =
      fun τ ↦ h1ValueL n (homFlow n β τ 0 (u₀, u₁)) +
        h1ValueL n (∫ s in (0 : ℝ)..τ, duhamelKernel n β τ s (F s)) := by
    ext τ
    rw [inhomFlow_def, (h1ValueL n).map_add]
  rw [heq, inhomVel_def]
  exact hhom.add hinh

/-- Time differentiability of `t ↦ h1ValueL n (inhomFlow n β u₀ u₁ F t)` within `[0, ∞)` when
`F` is continuous on `[0, ∞)`. -/
theorem hasDerivWithinAt_h1ValueL_inhomFlow (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {F : ℝ → L2Space n} (hF : ContinuousOn F (Ici 0)) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (fun τ ↦ h1ValueL n (inhomFlow n β u₀ u₁ F τ))
      (inhomVel n β u₀ u₁ F t) (Ici 0) t := by
  have hT : 0 < t + 1 := by linarith [mem_Ici.mp ht]
  have hIcc := hasDerivWithinAt_h1ValueL_inhomFlow_Icc n β u₀ u₁ hT
    (hF.mono Icc_subset_Ici_self) ⟨ht, le_of_lt (lt_add_one t)⟩
  exact hIcc.mono_of_mem_nhdsWithin (mem_nhdsWithin_Icc_of_lt (lt_add_one t))

/-- `C¹([0, T]; L²(ℝⁿ))` regularity of `t ↦ h1ValueL n (inhomFlow n β u₀ u₁ F t)` for `T > 0`. -/
theorem contDiffOn_h1ValueL_inhomFlow_Icc (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {T : ℝ} (hT : 0 < T) {F : ℝ → L2Space n} (hF : ContinuousOn F (Icc 0 T)) :
    ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (inhomFlow n β u₀ u₁ F t)) (Icc 0 T) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)]
  refine ⟨fun t ht ↦
    (hasDerivWithinAt_h1ValueL_inhomFlow_Icc n β u₀ u₁ hT hF ht).differentiableWithinAt, ?_⟩
  exact (continuousOn_inhomVel_Icc n β u₀ u₁ hT.le hF).congr fun t ht ↦
    (hasDerivWithinAt_h1ValueL_inhomFlow_Icc n β u₀ u₁ hT hF ht).derivWithin
      (uniqueDiffOn_Icc hT t ht)

/-- `C¹([0, ∞); L²(ℝⁿ))` regularity of `t ↦ h1ValueL n (inhomFlow n β u₀ u₁ F t)`. -/
theorem contDiffOn_h1ValueL_inhomFlow (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {F : ℝ → L2Space n} (hF : ContinuousOn F (Ici 0)) :
    ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (inhomFlow n β u₀ u₁ F t)) (Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht ↦
    (hasDerivWithinAt_h1ValueL_inhomFlow n β u₀ u₁ hF ht).differentiableWithinAt, ?_⟩
  exact (continuousOn_inhomVel n β u₀ u₁ hF).congr fun t ht ↦
    (hasDerivWithinAt_h1ValueL_inhomFlow n β u₀ u₁ hF ht).derivWithin
      (uniqueDiffOn_Ici 0 t ht)

/-! ### Existence, uniqueness, and energy estimates for linear inhomogeneous solutions -/

/-- `inhomFlow n β u₀ u₁ F` is a linear inhomogeneous mild solution on `[0, ∞)` whenever `F` is
continuous on `[0, ∞)`. -/
theorem inhomFlow_isInhomMildSolution (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {F : ℝ → L2Space n} (hF : ContinuousOn F (Ici 0)) :
    IsInhomMildSolution n β u₀ u₁ F (inhomFlow n β u₀ u₁ F) := by
  refine ⟨continuousOn_inhomFlow n β u₀ u₁ hF, contDiffOn_h1ValueL_inhomFlow n β u₀ u₁ hF,
    inhomFlow_zero n β u₀ u₁ F, ?_, fun _ _ ↦ rfl⟩
  rw [(hasDerivWithinAt_h1ValueL_inhomFlow n β u₀ u₁ hF self_mem_Ici).derivWithin
    (uniqueDiffOn_Ici 0 0 self_mem_Ici), inhomVel_zero]

/-- On `[0, ∞)`, the `L²`-time derivative of a linear inhomogeneous mild solution equals
`inhomVel`. -/
theorem IsInhomMildSolution.vel_eq {n : ℕ} {β : ℝ} {u₀ : H1Space n} {u₁ : L2Space n}
    {F : ℝ → L2Space n} {u : ℝ → H1Space n} (hu : IsInhomMildSolution n β u₀ u₁ F u)
    (hF : ContinuousOn F (Ici 0)) {t : ℝ} (ht : t ∈ Ici 0) :
    derivWithin (fun τ ↦ h1ValueL n (u τ)) (Ici 0) t = inhomVel n β u₀ u₁ F t := by
  have hd : HasDerivWithinAt (fun τ ↦ h1ValueL n (u τ)) (inhomVel n β u₀ u₁ F t) (Ici 0) t :=
    (hasDerivWithinAt_h1ValueL_inhomFlow n β u₀ u₁ hF ht).congr
      (fun τ hτ ↦ congrArg (h1ValueL n) (hu.2.2.2.2 τ hτ))
      (congrArg (h1ValueL n) (hu.2.2.2.2 t ht))
  exact hd.derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Two linear inhomogeneous mild solutions with the same data and forcing agree on `[0, ∞)`. -/
theorem IsInhomMildSolution.eqOn {n : ℕ} {β : ℝ} {u₀ : H1Space n} {u₁ : L2Space n}
    {F : ℝ → L2Space n} {u v : ℝ → H1Space n} (hu : IsInhomMildSolution n β u₀ u₁ F u)
    (hv : IsInhomMildSolution n β u₀ u₁ F v) :
    EqOn u v (Ici 0) :=
  fun t ht ↦ (hu.2.2.2.2 t ht).trans (hv.2.2.2.2 t ht).symm

/-- Existence and `EqOn`-uniqueness on `[0, ∞)` of a linear inhomogeneous mild solution when `F` is
continuous on `[0, ∞)`. -/
theorem existsUnique_inhomMildSolution (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {F : ℝ → L2Space n} (hF : ContinuousOn F (Ici 0)) :
    ∃ u : ℝ → H1Space n, IsInhomMildSolution n β u₀ u₁ F u ∧
      ∀ v : ℝ → H1Space n, IsInhomMildSolution n β u₀ u₁ F v → EqOn v u (Ici 0) :=
  ⟨inhomFlow n β u₀ u₁ F, inhomFlow_isInhomMildSolution n β u₀ u₁ hF,
    fun _ hv ↦ hv.eqOn (inhomFlow_isInhomMildSolution n β u₀ u₁ hF)⟩

private lemma norm_toLp_pair_L2 {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (a : α) (b : β) :
    ‖WithLp.toLp 2 (a, b)‖ = √(‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := WithLp.prod_norm_eq_of_L2 (WithLp.toLp 2 (a, b))
  rw [WithLp.toLp_fst, WithLp.toLp_snd] at h
  exact h

private lemma norm_sq_toLp_pair_L2 {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (a : α) (b : β) :
    ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (a, b))
  rw [WithLp.toLp_fst, WithLp.toLp_snd] at h
  exact h

/-- First energy estimate (`L² × L²` norm) for `inhomFlow` and `inhomVel` at `t ≥ 0`:
`‖(∂_t u(t), ∇u(t))‖_{L² × L²} ≤ ‖(u₁, ∇u₀)‖_{L² × L²} + ∫₀ᵗ ‖F(s)‖_{L²} ds`. -/
theorem norm_toLp_inhomVel_h1GradL_le (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {F : ℝ → L2Space n} {t : ℝ} (ht : 0 ≤ t) (hF : ContinuousOn F (Icc 0 t)) :
    ‖WithLp.toLp 2 (inhomVel n β u₀ u₁ F t, h1GradL n (inhomFlow n β u₀ u₁ F t))‖ ≤
      ‖WithLp.toLp 2 (u₁, h1GradL n u₀)‖ + ∫ s in (0 : ℝ)..t, ‖F s‖ := by
  let E := WithLp 2 (L2Space n × Lp (Space n) 2 (volume : Measure (Space n)))
  let Φ : ℝ → E := fun s ↦
    WithLp.toLp 2 (duhamelKernelVel n β t s (F s), h1GradL n (duhamelKernel n β t s (F s)))
  have ht_mem : t ∈ Icc 0 t := right_mem_Icc.mpr ht
  have h0_mem : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht
  have hK_int := intervalIntegrable_duhamelKernel β ht_mem h0_mem ht_mem hF
  have hΦ_int : IntervalIntegrable Φ volume 0 t := by
    have hcV := continuousOn_slice_right_Icc (fun τ s ↦ duhamelKernelVel n β τ s (F s)) ht_mem
      (continuousOn_duhamelKernelVel_comp_Icc n β hF)
    have hcK := (h1GradL n).continuous.comp_continuousOn
      (continuousOn_slice_right_Icc (fun τ s ↦ duhamelKernel n β τ s (F s)) ht_mem
        (continuousOn_duhamelKernel_comp_Icc n β hF))
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (L2Space n)
      (Lp (Space n) 2 (volume : Measure (Space n)))).symm.continuous.comp_continuousOn
        (hcV.prodMk hcK)).intervalIntegrable_of_Icc ht
  have hdecomp : WithLp.toLp 2 (inhomVel n β u₀ u₁ F t, h1GradL n (inhomFlow n β u₀ u₁ F t)) =
      WithLp.toLp 2 (homVel n β t 0 (u₀, u₁), h1GradL n (homFlow n β t 0 (u₀, u₁))) +
        ∫ s in (0 : ℝ)..t, Φ s := by
    have hgrad : h1GradL n (inhomFlow n β u₀ u₁ F t) =
        h1GradL n (homFlow n β t 0 (u₀, u₁)) +
          ∫ s in (0 : ℝ)..t, h1GradL n (duhamelKernel n β t s (F s)) :=
      ((congrArg (h1GradL n) (inhomFlow_def n β u₀ u₁ F t)).trans
        ((h1GradL n).map_add _ _)).trans
        (congrArg (h1GradL n (homFlow n β t 0 (u₀, u₁)) + ·)
          ((h1GradL n).intervalIntegral_comp_comm hK_int).symm)
    have hint_eq : ∫ s in (0 : ℝ)..t, Φ s =
        WithLp.toLp 2 (∫ s in (0 : ℝ)..t, duhamelKernelVel n β t s (F s),
          ∫ s in (0 : ℝ)..t, h1GradL n (duhamelKernel n β t s (F s))) := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Space n)
        (Lp (Space n) 2 (volume : Measure (Space n)))).injective
      refine Prod.ext ?_ ?_
      · exact ((WithLp.fstL 2 ℝ (L2Space n)
          (Lp (Space n) 2 (volume : Measure (Space n)))).intervalIntegral_comp_comm
          hΦ_int).symm
      · exact ((WithLp.sndL 2 ℝ (L2Space n)
          (Lp (Space n) 2 (volume : Measure (Space n)))).intervalIntegral_comp_comm
          hΦ_int).symm
    have hpair :
        (homVel n β t 0 (u₀, u₁), h1GradL n (homFlow n β t 0 (u₀, u₁))) +
          (∫ s in (0 : ℝ)..t, duhamelKernelVel n β t s (F s),
            ∫ s in (0 : ℝ)..t, h1GradL n (duhamelKernel n β t s (F s))) =
          (inhomVel n β u₀ u₁ F t, h1GradL n (inhomFlow n β u₀ u₁ F t)) :=
      (Prod.mk_add_mk _ _ _ _).trans
        (Prod.ext (inhomVel_def n β u₀ u₁ F t).symm hgrad.symm)
    have hadd :
        WithLp.toLp 2 (homVel n β t 0 (u₀, u₁), h1GradL n (homFlow n β t 0 (u₀, u₁))) +
          WithLp.toLp 2 (∫ s in (0 : ℝ)..t, duhamelKernelVel n β t s (F s),
            ∫ s in (0 : ℝ)..t, h1GradL n (duhamelKernel n β t s (F s))) =
          WithLp.toLp 2 (inhomVel n β u₀ u₁ F t, h1GradL n (inhomFlow n β u₀ u₁ F t)) :=
      (WithLp.toLp_add 2 _ _).symm.trans (congrArg (WithLp.toLp 2) hpair)
    exact hadd.symm.trans (congrArg _ hint_eq.symm)
  have hhom_le : ‖WithLp.toLp 2 (homVel n β t 0 (u₀, u₁),
      h1GradL n (homFlow n β t 0 (u₀, u₁)))‖ ≤ ‖WithLp.toLp 2 (u₁, h1GradL n u₀)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hE := norm_sq_homVel_add_norm_sq_h1GradL_le n β le_rfl ht (u₀, u₁)
    have h1 : ‖((u₀, u₁) : H1Space n × L2Space n).2‖ ^ 2 +
        ‖h1GradL n ((u₀, u₁) : H1Space n × L2Space n).1‖ ^ 2 =
        ‖u₁‖ ^ 2 + ‖h1GradL n u₀‖ ^ 2 :=
      congrArg₂ (· + ·)
        (congrArg (fun x ↦ ‖x‖ ^ 2) (rfl : ((u₀, u₁) : H1Space n × L2Space n).2 = u₁))
        (congrArg (fun x ↦ ‖h1GradL n x‖ ^ 2) (rfl : ((u₀, u₁) : H1Space n × L2Space n).1 = u₀))
    exact (norm_sq_toLp_pair_L2 _ _).trans_le
      ((hE.trans_eq h1).trans_eq (norm_sq_toLp_pair_L2 _ _).symm)
  have hF_int : IntervalIntegrable (fun s ↦ ‖F s‖) volume 0 t :=
    hF.norm.intervalIntegrable_of_Icc ht
  have hΦ_le : ‖∫ s in (0 : ℝ)..t, Φ s‖ ≤ ∫ s in (0 : ℝ)..t, ‖F s‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ hF_int
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs_mem : s ∈ Icc 0 t := Ioc_subset_Icc_self hs
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hE := norm_sq_homVel_add_norm_sq_h1GradL_le n β hs_mem.1 hs_mem.2 (0, F s)
    have h2 : ‖((0, F s) : H1Space n × L2Space n).2‖ ^ 2 +
        ‖h1GradL n ((0, F s) : H1Space n × L2Space n).1‖ ^ 2 = ‖F s‖ ^ 2 := by
      have hfst : ‖h1GradL n ((0, F s) : H1Space n × L2Space n).1‖ ^ 2 = 0 := by
        have h0 : ((0, F s) : H1Space n × L2Space n).1 = 0 := rfl
        rw [h0, map_zero, norm_zero, zero_pow two_ne_zero]
      have hsnd : ‖((0, F s) : H1Space n × L2Space n).2‖ ^ 2 = ‖F s‖ ^ 2 :=
        congrArg (fun x ↦ ‖x‖ ^ 2) (rfl : ((0, F s) : H1Space n × L2Space n).2 = F s)
      rw [hsnd, hfst, add_zero]
    have hL : ‖Φ s‖ ^ 2 = ‖homVel n β t s (0, F s)‖ ^ 2 +
        ‖h1GradL n (homFlow n β t s (0, F s))‖ ^ 2 :=
      (norm_sq_toLp_pair_L2 _ _).trans
        (congrArg₂ (· + ·)
          (congrArg (fun x ↦ ‖x‖ ^ 2) (duhamelKernelVel_eq_homVel n β t s (F s)))
          (congrArg (fun x ↦ ‖h1GradL n x‖ ^ 2) (duhamelKernel_eq_homFlow n β t s (F s))))
    exact hL.trans_le (hE.trans_eq h2)
  exact (congrArg norm hdecomp).trans_le ((norm_add_le _ _).trans (add_le_add hhom_le hΦ_le))

/-- Sum-norm form of the first energy estimate (`‖∂_t u(t)‖_{L²} + ‖∇u(t)‖_{L²}`). -/
theorem norm_inhomVel_add_norm_h1GradL_le (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {F : ℝ → L2Space n} {t : ℝ} (ht : 0 ≤ t) (hF : ContinuousOn F (Icc 0 t)) :
    ‖inhomVel n β u₀ u₁ F t‖ + ‖h1GradL n (inhomFlow n β u₀ u₁ F t)‖ ≤
      2 * ‖WithLp.toLp 2 (u₁, h1GradL n u₀)‖ + 2 * ∫ s in (0 : ℝ)..t, ‖F s‖ := by
  let X := WithLp.toLp 2 (inhomVel n β u₀ u₁ F t, h1GradL n (inhomFlow n β u₀ u₁ F t))
  have h1 : ‖inhomVel n β u₀ u₁ F t‖ ≤ ‖X‖ := WithLp.norm_fst_le (L2Space n) X
  have h2 : ‖h1GradL n (inhomFlow n β u₀ u₁ F t)‖ ≤ ‖X‖ := WithLp.norm_snd_le (L2Space n) X
  have h3 := norm_toLp_inhomVel_h1GradL_le n β u₀ u₁ ht hF
  linarith only [h1, h2, h3]

/-- Triangle integration identity `∫₀ᵗ (t - τ) g(τ) dτ = ∫₀ᵗ ∫₀ˢ g(τ) dτ ds` for continuous
functions on `[0, t]`. -/
theorem integral_sub_mul_eq_integral_integral {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg : ContinuousOn g (Icc 0 t)) :
    ∫ τ in (0 : ℝ)..t, (t - τ) * g τ = ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, g τ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  let φ : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, ∫ τ in (0 : ℝ)..s, g τ
  let ψ : ℝ → ℝ := fun r ↦ r * (∫ τ in (0 : ℝ)..r, g τ) - ∫ τ in (0 : ℝ)..r, τ * g τ
  have hg_int : IntegrableOn g ([[0, t]]) volume := uIcc_of_le ht ▸ hg.integrableOn_Icc
  have hprim : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (Icc 0 t) :=
    uIcc_of_le ht ▸ intervalIntegral.continuousOn_primitive_interval hg_int
  have htg_cont : ContinuousOn (fun τ ↦ τ * g τ) (Icc 0 t) := continuousOn_id.mul hg
  have hderiv : ∀ r ∈ Icc 0 t, HasDerivWithinAt (fun x ↦ φ x - ψ x) 0 (Icc 0 t) r := by
    intro r hr
    have hr_fact : Fact (r ∈ Icc 0 t) := ⟨hr⟩
    have h0r : uIcc 0 r ⊆ Icc 0 t := uIcc_subset_Icc (left_mem_Icc.mpr ht) hr
    have hφ : HasDerivWithinAt φ (∫ τ in (0 : ℝ)..r, g τ) (Icc 0 t) r :=
      intervalIntegral.integral_hasDerivWithinAt_right ((hprim.mono h0r).intervalIntegrable)
        (hprim.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hprim r hr)
    have h1 : HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, g τ) (g r) (Icc 0 t) r :=
      intervalIntegral.integral_hasDerivWithinAt_right ((hg.mono h0r).intervalIntegrable)
        (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hg r hr)
    have h2 : HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, τ * g τ) (r * g r) (Icc 0 t) r :=
      intervalIntegral.integral_hasDerivWithinAt_right ((htg_cont.mono h0r).intervalIntegrable)
        (htg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (htg_cont r hr)
    have hψ : HasDerivWithinAt ψ (∫ τ in (0 : ℝ)..r, g τ) (Icc 0 t) r := by
      have h12 : HasDerivWithinAt ψ (1 * (∫ τ in (0 : ℝ)..r, g τ) + id r * g r - r * g r)
          (Icc 0 t) r :=
        (((hasDerivWithinAt_id r (Icc 0 t)).mul h1).sub h2).congr (fun _ _ ↦ rfl) rfl
      simpa only [id_eq, one_mul, add_sub_cancel_right] using h12
    exact ((hφ.sub hψ).congr (fun _ _ ↦ rfl) rfl).congr_deriv (sub_self _)
  have hdiff_zero : ‖(φ t - ψ t) - (φ 0 - ψ 0)‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun _ _ ↦ by simp only [norm_zero, le_rfl]) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  have h0_eq : φ 0 - ψ 0 = 0 := by simp [φ, ψ]
  rw [zero_mul, norm_le_zero_iff, h0_eq, sub_zero, sub_eq_zero] at hdiff_zero
  have hg_it : IntervalIntegrable g volume 0 t := hg.intervalIntegrable_of_Icc ht
  have htg_it : IntervalIntegrable (fun τ ↦ τ * g τ) volume 0 t :=
    htg_cont.intervalIntegrable_of_Icc ht
  have hψt : ψ t = ∫ τ in (0 : ℝ)..t, (t - τ) * g τ := by
    dsimp only [ψ]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hg_it.const_mul t) htg_it]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    ring
  exact hψt.symm.trans hdiff_zero.symm

/-- Second energy estimate (`L²` value norm) for `inhomFlow` at `t ≥ 0`:
`‖u(t)‖_{L²} ≤ ‖u₀‖_{L²} + t ‖(u₁, ∇u₀)‖_{L² × L²} + ∫₀ᵗ ∫₀ˢ ‖F(τ)‖_{L²} dτ ds`. -/
theorem norm_h1ValueL_inhomFlow_le (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {F : ℝ → L2Space n} {t : ℝ} (ht : 0 ≤ t) (hF : ContinuousOn F (Icc 0 t)) :
    ‖h1ValueL n (inhomFlow n β u₀ u₁ F t)‖ ≤
      ‖h1ValueL n u₀‖ + t * ‖WithLp.toLp 2 (u₁, h1GradL n u₀)‖ +
        ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, ‖F τ‖ := by
  have hval : h1ValueL n (inhomFlow n β u₀ u₁ F t) =
      h1ValueL n (homFlow n β t 0 (u₀, u₁)) +
        ∫ τ in (0 : ℝ)..t, h1ValueL n (duhamelKernel n β t τ (F τ)) :=
    ((congrArg (h1ValueL n) (inhomFlow_def n β u₀ u₁ F t)).trans
      ((h1ValueL n).map_add _ _)).trans
      (congrArg (h1ValueL n (homFlow n β t 0 (u₀, u₁)) + ·)
        (h1ValueL_duhamelIntegral_eq n β ht hF (right_mem_Icc.mpr ht)))
  have hhom : ‖h1ValueL n (homFlow n β t 0 (u₀, u₁))‖ ≤
      ‖h1ValueL n u₀‖ + t * ‖WithLp.toLp 2 (u₁, h1GradL n u₀)‖ := by
    have h0 := norm_h1ValueL_homFlow_le n β le_rfl ht (u₀, u₁)
    have hv1 : ‖h1ValueL n ((u₀, u₁) : H1Space n × L2Space n).1‖ = ‖h1ValueL n u₀‖ :=
      congrArg (fun x ↦ ‖h1ValueL n x‖) (rfl : ((u₀, u₁) : H1Space n × L2Space n).1 = u₀)
    have hv2 : ‖((u₀, u₁) : H1Space n × L2Space n).2‖ = ‖u₁‖ :=
      congrArg norm (rfl : ((u₀, u₁) : H1Space n × L2Space n).2 = u₁)
    have hv3 : ‖h1GradL n ((u₀, u₁) : H1Space n × L2Space n).1‖ = ‖h1GradL n u₀‖ :=
      congrArg (fun x ↦ ‖h1GradL n x‖) (rfl : ((u₀, u₁) : H1Space n × L2Space n).1 = u₀)
    have hsq :
        ‖((u₀, u₁) : H1Space n × L2Space n).2‖ ^ 2 +
          ‖h1GradL n ((u₀, u₁) : H1Space n × L2Space n).1‖ ^ 2 =
        ‖u₁‖ ^ 2 + ‖h1GradL n u₀‖ ^ 2 :=
      congrArg₂ (· + ·) (congrArg (· ^ 2) hv2) (congrArg (· ^ 2) hv3)
    have h1 := congrArg₂ (· + ·) hv1 (congrArg₂ (· * ·) (sub_zero t)
      ((congrArg Real.sqrt hsq).trans (norm_toLp_pair_L2 u₁ (h1GradL n u₀)).symm))
    exact h0.trans_eq h1
  have hF_norm : ContinuousOn (fun τ ↦ ‖F τ‖) (Icc 0 t) := hF.norm
  have hwt_int : IntervalIntegrable (fun τ ↦ (t - τ) * ‖F τ‖) volume 0 t :=
    ((continuousOn_const.sub continuousOn_id).mul hF_norm).intervalIntegrable_of_Icc ht
  have hinh : ‖∫ τ in (0 : ℝ)..t, h1ValueL n (duhamelKernel n β t τ (F τ))‖ ≤
      ∫ τ in (0 : ℝ)..t, (t - τ) * ‖F τ‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ hwt_int
    refine Eventually.of_forall fun τ hτ ↦ ?_
    have hτ_mem : τ ∈ Icc 0 t := Ioc_subset_Icc_self hτ
    exact norm_h1ValueL_duhamelKernel_le n β hτ_mem.1 hτ_mem.2 (F τ)
  exact (congrArg norm hval).trans_le
    ((norm_add_le _ _).trans ((add_le_add hhom hinh).trans_eq
      (congrArg (_ + ·) (integral_sub_mul_eq_integral_integral ht hF_norm))))

/-! ### Semilinear mild solutions, cocycle shift, and gluing -/

/-- Mild solution of the semilinear strongly damped wave equation on `[0, T]` (`T > 0`). -/
@[expose] def IsMildSolutionOn {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (T : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    (u : ℝ → H1Space n) : Prop :=
  0 < T ∧ ContinuousOn u (Icc 0 T) ∧ ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (u t)) (Icc 0 T) ∧
    u 0 = u₀ ∧ derivWithin (fun t ↦ h1ValueL n (u t)) (Icc 0 T) 0 = u₁ ∧
    ∀ t ∈ Icc 0 T, u t = inhomFlow n β u₀ u₁ (fun s ↦ powerNonlinL2 n p hn hp (u s)) t

theorem isMildSolutionOn_def {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (T : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    (u : ℝ → H1Space n) :
    IsMildSolutionOn hn β hp T u₀ u₁ u =
      (0 < T ∧ ContinuousOn u (Icc 0 T) ∧ ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (u t)) (Icc 0 T) ∧
        u 0 = u₀ ∧ derivWithin (fun t ↦ h1ValueL n (u t)) (Icc 0 T) 0 = u₁ ∧
        ∀ t ∈ Icc 0 T, u t = inhomFlow n β u₀ u₁ (fun s ↦ powerNonlinL2 n p hn hp (u s)) t) :=
  rfl

@[simp]
theorem isMildSolutionOn_iff {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {T : ℝ} {u₀ : H1Space n} {u₁ : L2Space n}
    {u : ℝ → H1Space n} :
    IsMildSolutionOn hn β hp T u₀ u₁ u ↔
      0 < T ∧ ContinuousOn u (Icc 0 T) ∧ ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (u t)) (Icc 0 T) ∧
        u 0 = u₀ ∧ derivWithin (fun t ↦ h1ValueL n (u t)) (Icc 0 T) 0 = u₁ ∧
        ∀ t ∈ Icc 0 T, u t = inhomFlow n β u₀ u₁ (fun s ↦ powerNonlinL2 n p hn hp (u s)) t :=
  Iff.rfl

/-- Global mild solution of the semilinear strongly damped wave equation on `[0, ∞)`. -/
@[expose] def IsGlobalMildSolution {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (u₀ : H1Space n) (u₁ : L2Space n)
    (u : ℝ → H1Space n) : Prop :=
  ∀ T > 0, IsMildSolutionOn hn β hp T u₀ u₁ u

theorem isGlobalMildSolution_def {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {p : ℝ}
    (hp : IsAdmissibleExponent n p) (u₀ : H1Space n) (u₁ : L2Space n)
    (u : ℝ → H1Space n) :
    IsGlobalMildSolution hn β hp u₀ u₁ u = ∀ T > 0, IsMildSolutionOn hn β hp T u₀ u₁ u :=
  rfl

@[simp]
theorem isGlobalMildSolution_iff {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n}
    {u : ℝ → H1Space n} :
    IsGlobalMildSolution hn β hp u₀ u₁ u ↔ ∀ T > 0, IsMildSolutionOn hn β hp T u₀ u₁ u :=
  Iff.rfl

private lemma icc_zero_eventuallyEq_ici {T : ℝ} (hT : 0 < T) :
    Icc (0 : ℝ) T =ᶠ[𝓝 0] Ici 0 := by
  filter_upwards [Iio_mem_nhds hT] with x hx
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.le⟩⟩

/-- Equivalence between global semilinear mild solutions (`∀ T > 0, IsMildSolutionOn ...`) and
global inhomogeneous mild solutions on `[0, ∞)` with forcing `powerNonlinL2`. -/
theorem isGlobalMildSolution_iff_ici {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {u₀ : H1Space n} {u₁ : L2Space n}
    {u : ℝ → H1Space n} :
    IsGlobalMildSolution hn β hp u₀ u₁ u ↔
      IsInhomMildSolution n β u₀ u₁ (fun s ↦ powerNonlinL2 n p hn hp (u s)) u := by
  constructor
  · intro h
    refine ⟨?_, ?_, (h 1 zero_lt_one).2.2.2.1, ?_, ?_⟩
    · intro t ht
      have hT := h (t + 1) (by linarith [mem_Ici.mp ht])
      exact (hT.2.1 t ⟨ht, le_of_lt (lt_add_one t)⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_Icc_of_lt (lt_add_one t))
    · intro t ht
      have hT := h (t + 1) (by linarith [mem_Ici.mp ht])
      exact (hT.2.2.1 t ⟨ht, le_of_lt (lt_add_one t)⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_Icc_of_lt (lt_add_one t))
    · rw [← derivWithin_congr_set (icc_zero_eventuallyEq_ici zero_lt_one)]
      exact (h 1 zero_lt_one).2.2.2.2.1
    · intro t ht
      exact (h (t + 1) (by linarith [mem_Ici.mp ht])).2.2.2.2.2 t ⟨ht, le_of_lt (lt_add_one t)⟩
  · intro h T hT
    have hd : derivWithin (fun t ↦ h1ValueL n (u t)) (Icc 0 T) 0 =
        derivWithin (fun t ↦ h1ValueL n (u t)) (Ici 0) 0 :=
      derivWithin_congr_set (icc_zero_eventuallyEq_ici hT)
    exact ⟨hT, h.1.mono Icc_subset_Ici_self, h.2.1.mono Icc_subset_Ici_self, h.2.2.1,
      hd.trans h.2.2.2.1, fun t ht ↦ h.2.2.2.2 t ht.1⟩

/-- Restriction of a semilinear mild solution on `[0, T]` to a subinterval `[0, T']`
(`0 < T' ≤ T`). -/
theorem IsMildSolutionOn.mono {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {T T' : ℝ} {u₀ : H1Space n} {u₁ : L2Space n}
    {u : ℝ → H1Space n} (hu : IsMildSolutionOn hn β hp T u₀ u₁ u) (hT' : 0 < T')
    (hTT' : T' ≤ T) : IsMildSolutionOn hn β hp T' u₀ u₁ u := by
  have hsub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hTT'
  have hd : derivWithin (fun t ↦ h1ValueL n (u t)) (Icc 0 T') 0 =
      derivWithin (fun t ↦ h1ValueL n (u t)) (Icc 0 T) 0 :=
    derivWithin_congr_set
      ((icc_zero_eventuallyEq_ici hT').trans (icc_zero_eventuallyEq_ici (hT'.trans_le hTT')).symm)
  exact ⟨hT', hu.2.1.mono hsub, hu.2.2.1.mono hsub, hu.2.2.2.1, hd.trans hu.2.2.2.2.1,
    fun t ht ↦ hu.2.2.2.2.2 t (hsub ht)⟩

/-- Time differentiability within `[0, T]` of `t ↦ h1ValueL n (u t)` for a semilinear mild
solution on `[0, T]`. -/
theorem IsMildSolutionOn.hasDerivWithinAt_h1ValueL {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {T : ℝ} {u₀ : H1Space n} {u₁ : L2Space n}
    {u : ℝ → H1Space n} (hu : IsMildSolutionOn hn β hp T u₀ u₁ u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ h1ValueL n (u τ))
      (inhomVel n β u₀ u₁ (fun s ↦ powerNonlinL2 n p hn hp (u s)) t) (Icc 0 T) t := by
  have hF : ContinuousOn (fun s ↦ powerNonlinL2 n p hn hp (u s)) (Icc 0 T) :=
    (continuous_powerNonlinL2 hn hp).comp_continuousOn hu.2.1
  exact (hasDerivWithinAt_h1ValueL_inhomFlow_Icc n β u₀ u₁ hu.1 hF ht).congr
    (fun τ hτ ↦ congrArg (h1ValueL n) (hu.2.2.2.2.2 τ hτ))
    (congrArg (h1ValueL n) (hu.2.2.2.2.2 t ht))

/-- On `[0, T]`, the `L²`-time derivative of a semilinear mild solution equals `inhomVel`. -/
theorem IsMildSolutionOn.vel_eq {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {T : ℝ} {u₀ : H1Space n} {u₁ : L2Space n}
    {u : ℝ → H1Space n} (hu : IsMildSolutionOn hn β hp T u₀ u₁ u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin (fun τ ↦ h1ValueL n (u τ)) (Icc 0 T) t =
      inhomVel n β u₀ u₁ (fun s ↦ powerNonlinL2 n p hn hp (u s)) t :=
  (hu.hasDerivWithinAt_h1ValueL ht).derivWithin (uniqueDiffOn_Icc hu.1 t ht)

private lemma intervalIntegral_duhamel_pair {n : ℕ} {β t₀ t : ℝ} {F : ℝ → L2Space n}
    (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t) (hF : ContinuousOn F (Icc 0 t)) :
    ∫ s in (0 : ℝ)..t₀,
        (duhamelKernel n β t₀ s (F s), duhamelKernelVel n β t₀ s (F s)) =
      (∫ s in (0 : ℝ)..t₀, duhamelKernel n β t₀ s (F s),
        ∫ s in (0 : ℝ)..t₀, duhamelKernelVel n β t₀ s (F s)) := by
  have hF0 : ContinuousOn F (Icc 0 t₀) := hF.mono (Icc_subset_Icc_right ht₀t)
  have ht₀_mem : t₀ ∈ Icc 0 t₀ := right_mem_Icc.mpr ht₀
  have hK := continuousOn_slice_right_Icc (fun τ s ↦ duhamelKernel n β τ s (F s)) ht₀_mem
    (continuousOn_duhamelKernel_comp_Icc n β hF0)
  have hV := continuousOn_slice_right_Icc (fun τ s ↦ duhamelKernelVel n β τ s (F s)) ht₀_mem
    (continuousOn_duhamelKernelVel_comp_Icc n β hF0)
  have hP_int : IntervalIntegrable
      (fun s ↦ (duhamelKernel n β t₀ s (F s), duhamelKernelVel n β t₀ s (F s))) volume 0 t₀ :=
    (hK.prodMk hV).intervalIntegrable_of_Icc ht₀
  refine Prod.ext ?_ ?_
  · exact ((ContinuousLinearMap.fst ℝ (H1Space n) (L2Space n)).intervalIntegral_comp_comm
      hP_int).symm
  · exact ((ContinuousLinearMap.snd ℝ (H1Space n) (L2Space n)).intervalIntegral_comp_comm
      hP_int).symm

private lemma intervalIntegral_duhamel_shift_apply {n : ℕ} {β t₀ t : ℝ} {F : ℝ → L2Space n}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : H1Space n × L2Space n →L[ℝ] E)
    (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t) (hF : ContinuousOn F (Icc 0 t)) :
    L (∫ s in (0 : ℝ)..t₀,
        (duhamelKernel n β t₀ s (F s), duhamelKernelVel n β t₀ s (F s))) =
      ∫ s in (0 : ℝ)..t₀, L (duhamelKernel n β t₀ s (F s), duhamelKernelVel n β t₀ s (F s)) := by
  have hF0 : ContinuousOn F (Icc 0 t₀) := hF.mono (Icc_subset_Icc_right ht₀t)
  have ht₀_mem : t₀ ∈ Icc 0 t₀ := right_mem_Icc.mpr ht₀
  have hK := continuousOn_slice_right_Icc (fun τ s ↦ duhamelKernel n β τ s (F s)) ht₀_mem
    (continuousOn_duhamelKernel_comp_Icc n β hF0)
  have hV := continuousOn_slice_right_Icc (fun τ s ↦ duhamelKernelVel n β τ s (F s)) ht₀_mem
    (continuousOn_duhamelKernelVel_comp_Icc n β hF0)
  exact (L.intervalIntegral_comp_comm ((hK.prodMk hV).intervalIntegrable_of_Icc ht₀)).symm

/-- Cocycle shift identity for `inhomFlow` on `0 ≤ t₀ ≤ t` when `F` is continuous on `[0, t]`. -/
theorem inhomFlow_shift (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {F : ℝ → L2Space n} {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t)
    (hF : ContinuousOn F (Icc 0 t)) :
    inhomFlow n β u₀ u₁ F t =
      homFlow n β t t₀ (inhomFlow n β u₀ u₁ F t₀, inhomVel n β u₀ u₁ F t₀) +
        ∫ s in t₀..t, duhamelKernel n β t s (F s) := by
  have ht : 0 ≤ t := ht₀.trans ht₀t
  have ht_mem : t ∈ Icc 0 t := right_mem_Icc.mpr ht
  have h0_mem : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht
  have ht₀_mem : t₀ ∈ Icc 0 t := ⟨ht₀, ht₀t⟩
  have h0t₀ := intervalIntegrable_duhamelKernel β ht_mem h0_mem ht₀_mem hF
  have ht₀t_int := intervalIntegrable_duhamelKernel β ht_mem ht₀_mem ht_mem hF
  have hcomp_hom :
      homFlow n β t t₀ (homFlow n β t₀ 0 (u₀, u₁), homVel n β t₀ 0 (u₀, u₁)) =
        homFlow n β t 0 (u₀, u₁) := by
    have hlp : linearPropagator n β t₀ 0 (u₀, u₁) =
        (homFlow n β t₀ 0 (u₀, u₁), homVel n β t₀ 0 (u₀, u₁)) :=
      Prod.ext (linearPropagator_apply_fst _ _ _ _ _) (linearPropagator_apply_snd _ _ _ _ _)
    exact (congrArg (homFlow n β t t₀) hlp.symm).trans
      ((linearPropagator_apply_fst _ _ _ _ _).symm.trans
        ((congrArg Prod.fst (linearPropagator_comp n β le_rfl ht₀ ht₀t (u₀, u₁))).trans
          (linearPropagator_apply_fst _ _ _ _ _)))
  have hcomp_int :
      homFlow n β t t₀ (∫ s in (0 : ℝ)..t₀, duhamelKernel n β t₀ s (F s),
          ∫ s in (0 : ℝ)..t₀, duhamelKernelVel n β t₀ s (F s)) =
        ∫ s in (0 : ℝ)..t₀, duhamelKernel n β t s (F s) := by
    have hint_cong :
        (∫ s in (0 : ℝ)..t₀, homFlow n β t t₀ (duhamelKernel n β t₀ s (F s),
            duhamelKernelVel n β t₀ s (F s))) =
          ∫ s in (0 : ℝ)..t₀, duhamelKernel n β t s (F s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht₀] at hs
      exact homFlow_comp_duhamel n β hs.1 hs.2 ht₀t (F s)
    exact (congrArg (homFlow n β t t₀) (intervalIntegral_duhamel_pair ht₀ ht₀t hF).symm).trans
      ((intervalIntegral_duhamel_shift_apply (homFlow n β t t₀) ht₀ ht₀t hF).trans hint_cong)
  have hadj : ∫ s in (0 : ℝ)..t, duhamelKernel n β t s (F s) =
      (∫ s in (0 : ℝ)..t₀, duhamelKernel n β t s (F s)) +
        ∫ s in t₀..t, duhamelKernel n β t s (F s) :=
    (intervalIntegral.integral_add_adjacent_intervals h0t₀ ht₀t_int).symm
  have hsum : homFlow n β t 0 (u₀, u₁) + ∫ s in (0 : ℝ)..t₀, duhamelKernel n β t s (F s) =
      homFlow n β t t₀ (inhomFlow n β u₀ u₁ F t₀, inhomVel n β u₀ u₁ F t₀) := by
    refine (congrArg₂ (· + ·) hcomp_hom.symm hcomp_int.symm).trans ?_
    refine ((homFlow n β t t₀).map_add _ _).symm.trans ?_
    exact congrArg (homFlow n β t t₀)
      ((Prod.mk_add_mk _ _ _ _).trans
        (Prod.ext (inhomFlow_def n β u₀ u₁ F t₀).symm (inhomVel_def n β u₀ u₁ F t₀).symm))
  exact (inhomFlow_def n β u₀ u₁ F t).trans
    ((congrArg (homFlow n β t 0 (u₀, u₁) + ·) hadj).trans
      ((add_assoc _ _ _).symm.trans (congrArg (· + _) hsum)))

/-- Cocycle shift identity for `inhomVel` on `0 ≤ t₀ ≤ t` when `F` is continuous on `[0, t]`. -/
theorem inhomVel_shift (n : ℕ) (β : ℝ) (u₀ : H1Space n) (u₁ : L2Space n)
    {F : ℝ → L2Space n} {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t)
    (hF : ContinuousOn F (Icc 0 t)) :
    inhomVel n β u₀ u₁ F t =
      homVel n β t t₀ (inhomFlow n β u₀ u₁ F t₀, inhomVel n β u₀ u₁ F t₀) +
        ∫ s in t₀..t, duhamelKernelVel n β t s (F s) := by
  have ht : 0 ≤ t := ht₀.trans ht₀t
  have ht_mem : t ∈ Icc 0 t := right_mem_Icc.mpr ht
  have h0_mem : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht
  have ht₀_mem : t₀ ∈ Icc 0 t := ⟨ht₀, ht₀t⟩
  have h0t₀ := intervalIntegrable_duhamelKernelVel β ht_mem h0_mem ht₀_mem hF
  have ht₀t_int := intervalIntegrable_duhamelKernelVel β ht_mem ht₀_mem ht_mem hF
  have hcomp_hom :
      homVel n β t t₀ (homFlow n β t₀ 0 (u₀, u₁), homVel n β t₀ 0 (u₀, u₁)) =
        homVel n β t 0 (u₀, u₁) := by
    have hlp : linearPropagator n β t₀ 0 (u₀, u₁) =
        (homFlow n β t₀ 0 (u₀, u₁), homVel n β t₀ 0 (u₀, u₁)) :=
      Prod.ext (linearPropagator_apply_fst _ _ _ _ _) (linearPropagator_apply_snd _ _ _ _ _)
    exact (congrArg (homVel n β t t₀) hlp.symm).trans
      ((linearPropagator_apply_snd _ _ _ _ _).symm.trans
        ((congrArg Prod.snd (linearPropagator_comp n β le_rfl ht₀ ht₀t (u₀, u₁))).trans
          (linearPropagator_apply_snd _ _ _ _ _)))
  have hcomp_int :
      homVel n β t t₀ (∫ s in (0 : ℝ)..t₀, duhamelKernel n β t₀ s (F s),
          ∫ s in (0 : ℝ)..t₀, duhamelKernelVel n β t₀ s (F s)) =
        ∫ s in (0 : ℝ)..t₀, duhamelKernelVel n β t s (F s) := by
    have hint_cong :
        (∫ s in (0 : ℝ)..t₀, homVel n β t t₀ (duhamelKernel n β t₀ s (F s),
            duhamelKernelVel n β t₀ s (F s))) =
          ∫ s in (0 : ℝ)..t₀, duhamelKernelVel n β t s (F s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht₀] at hs
      exact homVel_comp_duhamel n β hs.1 hs.2 ht₀t (F s)
    exact (congrArg (homVel n β t t₀) (intervalIntegral_duhamel_pair ht₀ ht₀t hF).symm).trans
      ((intervalIntegral_duhamel_shift_apply (homVel n β t t₀) ht₀ ht₀t hF).trans hint_cong)
  have hadj : ∫ s in (0 : ℝ)..t, duhamelKernelVel n β t s (F s) =
      (∫ s in (0 : ℝ)..t₀, duhamelKernelVel n β t s (F s)) +
        ∫ s in t₀..t, duhamelKernelVel n β t s (F s) :=
    (intervalIntegral.integral_add_adjacent_intervals h0t₀ ht₀t_int).symm
  have hsum : homVel n β t 0 (u₀, u₁) + ∫ s in (0 : ℝ)..t₀, duhamelKernelVel n β t s (F s) =
      homVel n β t t₀ (inhomFlow n β u₀ u₁ F t₀, inhomVel n β u₀ u₁ F t₀) := by
    refine (congrArg₂ (· + ·) hcomp_hom.symm hcomp_int.symm).trans ?_
    refine ((homVel n β t t₀).map_add _ _).symm.trans ?_
    exact congrArg (homVel n β t t₀)
      ((Prod.mk_add_mk _ _ _ _).trans
        (Prod.ext (inhomFlow_def n β u₀ u₁ F t₀).symm (inhomVel_def n β u₀ u₁ F t₀).symm))
  exact (inhomVel_def n β u₀ u₁ F t).trans
    ((congrArg (homVel n β t 0 (u₀, u₁) + ·) hadj).trans
      ((add_assoc _ _ _).symm.trans (congrArg (· + _) hsum)))

private lemma inhomFlow_congr {n : ℕ} {β : ℝ} {u₀ : H1Space n} {u₁ : L2Space n}
    {F G : ℝ → L2Space n} {t : ℝ} (hFG : EqOn F G [[0, t]]) :
    inhomFlow n β u₀ u₁ F t = inhomFlow n β u₀ u₁ G t := by
  rw [inhomFlow_def, inhomFlow_def]
  exact congrArg (homFlow n β t 0 (u₀, u₁) + ·)
    (intervalIntegral.integral_congr fun s hs ↦ congrArg (duhamelKernel n β t s) (hFG hs))

private lemma inhomVel_congr {n : ℕ} {β : ℝ} {u₀ : H1Space n} {u₁ : L2Space n}
    {F G : ℝ → L2Space n} {t : ℝ} (hFG : EqOn F G [[0, t]]) :
    inhomVel n β u₀ u₁ F t = inhomVel n β u₀ u₁ G t := by
  rw [inhomVel_def, inhomVel_def]
  exact congrArg (homVel n β t 0 (u₀, u₁) + ·)
    (intervalIntegral.integral_congr fun s hs ↦ congrArg (duhamelKernelVel n β t s) (hFG hs))

/-- Gluing a semilinear mild solution `u` on `[0, t₀]` with a continuous shifted mild extension
`w` on `[t₀, T]` (`t₀ ≤ T`) starting from `(u t₀, u_t t₀)`. -/
theorem isMildSolutionOn_glue {n : ℕ} {hn : 1 ≤ n} {β : ℝ} {p : ℝ}
    {hp : IsAdmissibleExponent n p} {t₀ T : ℝ} {u₀ : H1Space n} {u₁ : L2Space n}
    {u w : ℝ → H1Space n}
    (hu : IsMildSolutionOn hn β hp t₀ u₀ u₁ u)
    (ht₀T : t₀ ≤ T)
    (hw_cont : ContinuousOn w (Icc t₀ T))
    (hw₀ : w t₀ = u t₀)
    (hw_eq : ∀ t ∈ Icc t₀ T,
      w t = homFlow n β t t₀ (u t₀, derivWithin (fun τ ↦ h1ValueL n (u τ)) (Icc 0 t₀) t₀) +
        ∫ s in t₀..t, duhamelKernel n β t s (powerNonlinL2 n p hn hp (w s))) :
    IsMildSolutionOn hn β hp T u₀ u₁ (fun t ↦ if t ≤ t₀ then u t else w t) := by
  let U : ℝ → H1Space n := fun t ↦ if t ≤ t₀ then u t else w t
  let Fu : ℝ → L2Space n := fun s ↦ powerNonlinL2 n p hn hp (u s)
  let F : ℝ → L2Space n := fun s ↦ powerNonlinL2 n p hn hp (U s)
  have hT_pos : 0 < T := hu.1.trans_le ht₀T
  have hU_left : EqOn U u (Icc 0 t₀) := fun t ht ↦ by simp only [U, ht.2, ↓reduceIte]
  have hU_right : EqOn U w (Icc t₀ T) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp only [U, le_refl, ↓reduceIte, hw₀]
    · simp only [U, not_le.mpr hlt, ↓reduceIte]
  have hU_cont : ContinuousOn U (Icc 0 T) := by
    rw [← Icc_union_Icc_eq_Icc hu.1.le ht₀T]
    exact (hu.2.1.congr hU_left).union_of_isClosed (hw_cont.congr hU_right)
      isClosed_Icc isClosed_Icc
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    (continuous_powerNonlinL2 hn hp).comp_continuousOn hU_cont
  have hU_eq : ∀ t ∈ Icc 0 T, U t = inhomFlow n β u₀ u₁ F t := by
    intro t ht
    rcases le_or_gt t t₀ with hle | hlt
    · have ht_left : t ∈ Icc 0 t₀ := ⟨ht.1, hle⟩
      rw [hU_left ht_left, hu.2.2.2.2.2 t ht_left]
      exact inhomFlow_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        exact congrArg (powerNonlinL2 n p hn hp) (hU_left ⟨hs.1, hs.2.trans hle⟩).symm
    · have ht_right : t ∈ Icc t₀ T := ⟨hlt.le, ht.2⟩
      have ht₀_mem : t₀ ∈ Icc 0 t₀ := right_mem_Icc.mpr hu.1.le
      have hFu_eq : EqOn Fu F [[0, t₀]] := fun s hs ↦ by
        rw [uIcc_of_le hu.1.le] at hs
        exact congrArg (powerNonlinL2 n p hn hp) (hU_left hs).symm
      have hu_t₀ : u t₀ = inhomFlow n β u₀ u₁ F t₀ :=
        (hu.2.2.2.2.2 t₀ ht₀_mem).trans (inhomFlow_congr hFu_eq)
      have hv_t₀ : derivWithin (fun τ ↦ h1ValueL n (u τ)) (Icc 0 t₀) t₀ =
          inhomVel n β u₀ u₁ F t₀ :=
        (hu.vel_eq ht₀_mem).trans (inhomVel_congr hFu_eq)
      have hw_int : ∫ s in t₀..t, duhamelKernel n β t s (powerNonlinL2 n p hn hp (w s)) =
          ∫ s in t₀..t, duhamelKernel n β t s (F s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hlt.le] at hs
        exact congrArg (duhamelKernel n β t s)
          (congrArg (powerNonlinL2 n p hn hp) (hU_right ⟨hs.1, hs.2.trans ht.2⟩).symm)
      rw [hU_right ht_right, hw_eq t ht_right, hu_t₀, hv_t₀, hw_int]
      exact (inhomFlow_shift n β u₀ u₁ hu.1.le hlt.le
        (hF_cont.mono (Icc_subset_Icc_right ht.2))).symm
  have hU_cd : ContDiffOn ℝ 1 (fun t ↦ h1ValueL n (U t)) (Icc 0 T) :=
    (contDiffOn_h1ValueL_inhomFlow_Icc n β u₀ u₁ hT_pos hF_cont).congr
      fun t ht ↦ congrArg (h1ValueL n) (hU_eq t ht)
  have hU_0 : U 0 = u₀ := (hU_left (left_mem_Icc.mpr hu.1.le)).trans hu.2.2.2.1
  have hU_d0 : derivWithin (fun t ↦ h1ValueL n (U t)) (Icc 0 T) 0 = u₁ := by
    have hd := (hasDerivWithinAt_h1ValueL_inhomFlow_Icc n β u₀ u₁ hT_pos hF_cont
      (left_mem_Icc.mpr hT_pos.le)).congr
      (fun t ht ↦ congrArg (h1ValueL n) (hU_eq t ht))
      (congrArg (h1ValueL n) (hU_eq 0 (left_mem_Icc.mpr hT_pos.le)))
    rw [hd.derivWithin (uniqueDiffOn_Icc hT_pos 0 (left_mem_Icc.mpr hT_pos.le)), inhomVel_zero]
  exact ⟨hT_pos, hU_cont, hU_cd, hU_0, hU_d0, hU_eq⟩

end Papers.arxiv_2111_01433
