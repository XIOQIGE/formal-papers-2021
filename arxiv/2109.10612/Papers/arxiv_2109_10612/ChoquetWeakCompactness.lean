module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.ChoquetOrliczAndo
public import Papers.arxiv_2109_10612.OrliczWeakStarClosed
public import TauCeti.MeasureTheory.Function.L1Space.Dual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak $\sigma(L^1, L^\infty)$ Compactness of the Schmeidler Core and Left-Continuity at $1$

This module formalizes the Section 4 (`line 316`) characterization of weak ($\sigma(L^1, L^\infty)$)
compactness of the Schmeidler core $\mathcal{S}_f$ in Freddy Delbaen's
*Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`):

* **Pre-convex distortions & core densities (`IsPreConvexDistortion`, `coreDensities`)**: Convex
  nonnegative functions $f : [0, 1] \to [0, 1]$ with $f(0) = 0$ and $f(1) = 1$ (without yet
  assuming left-continuity at $1$), together with their core density set $\mathcal{S}_f \subset
  L^1(P)$.
* **de la Vallée–Poussin Orlicz embedding (`exists_youngDerivative_memOrlicz_of_integrable`)**:
  Any nonnegative $g \in L^1((0, 1), m)$ belongs to $L^\Phi((0, 1), m)$ for an explicit
  derivative-generated Young function $\Phi$.
* **Equivalence with left-continuity at $1$**: On an atomless probability space $(\Omega, P)$,
  `coreWeakSpaceSet_isCompact_iff_continuousWithinAt_one`,
  `coreDensities_isWeakL1SeqCompact_iff_continuousWithinAt_one`, and
  `coreDensities_isWeakL1RelSeqCompact_iff_continuousWithinAt_one` prove that
  $\sigma(L^1, L^\infty)$ compactness (and weak sequential compactness) of $\mathcal{S}_f$ holds
  if and only if $f$ is left-continuous at $1$.

## Main declarations

* `Papers.«arxiv-2109.10612».IsPreConvexDistortion`
* `Papers.«arxiv-2109.10612».coreDensities`
* `Papers.«arxiv-2109.10612».coreWeakSpaceSet`
* `Papers.«arxiv-2109.10612».IsWeakL1SeqCompact`
* `Papers.«arxiv-2109.10612».IsWeakL1RelSeqCompact`
* `Papers.«arxiv-2109.10612».exists_youngDerivative_memOrlicz_of_integrable`
* `Papers.«arxiv-2109.10612».coreWeakSpaceSet_isCompact_iff_continuousWithinAt_one`
* `Papers.«arxiv-2109.10612».coreDensities_isWeakL1SeqCompact_iff_continuousWithinAt_one`
* `Papers.«arxiv-2109.10612».coreDensities_isWeakL1RelSeqCompact_iff_continuousWithinAt_one`

## Source correspondence

* `main.tex`, Section 4 (`line 316`).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section WeakL1Compactness

/-- Convex nonnegative distortion $f : [0, 1] \to [0, 1]$ with $f(0) = 0$ and $f(1) = 1$, without
requiring left-continuity at $1$ (`main.tex:316`). -/
def IsPreConvexDistortion (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (Icc (0 : ℝ) 1) f ∧ f 0 = 0 ∧ f 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t

theorem isConvexDistortion_iff_isPreConvexDistortion_and_continuousWithinAt_one (f : ℝ → ℝ) :
    IsConvexDistortion f ↔
      IsPreConvexDistortion f ∧ ContinuousWithinAt f (Icc (0 : ℝ) 1) 1 := by
  rw [isConvexDistortion_iff, IsPreConvexDistortion]
  tauto

/-- Raw core density set $\mathcal{S}_f$ associated to a pre-convex distortion function `f`
(`main.tex:314–316`). -/
def coreDensities {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℝ → ℝ) :
    Set (Ω → ℝ) :=
  {h : Ω → ℝ | Integrable h P ∧ (∀ᵐ ω ∂P, 0 ≤ h ω) ∧ (∫ ω, h ω ∂P = 1) ∧
    ∀ A : Set Ω, MeasurableSet A → f (P.real A) ≤ ∫ ω in A, h ω ∂P}

theorem choquetScenarioSet_densities_eq_coreDensities {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f) :
    (choquetScenarioSet P hf).densities = coreDensities P f := by
  ext h
  rw [mem_choquetScenarioSet_iff]
  rfl

/-- Image of `coreDensities P f` in `WeakSpace ℝ (Lp ℝ 1 P)` (the $\sigma(L^1, L^\infty)$
topology). -/
def coreWeakSpaceSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℝ → ℝ) :
    Set (WeakSpace ℝ (Lp ℝ 1 P)) :=
  {x : WeakSpace ℝ (Lp ℝ 1 P) | ((toWeakSpace ℝ (Lp ℝ 1 P)).symm x : Ω → ℝ) ∈ coreDensities P f}

/-- Weak $\sigma(L^1, L^\infty)$ sequential compactness of `A ⊆ L¹(P)`. -/
def IsWeakL1SeqCompact {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Set (Ω → ℝ)) : Prop :=
  (∀ h ∈ A, Integrable h P) ∧
    ∀ seq : ℕ → Ω → ℝ, (∀ n, seq n ∈ A) →
      ∃ (φ : ℕ → ℕ) (h₀ : Ω → ℝ), StrictMono φ ∧ h₀ ∈ A ∧
        ∀ g : Ω → ℝ, MemLp g ⊤ P →
          Tendsto (fun n ↦ ∫ ω, seq (φ n) ω * g ω ∂P) atTop (𝓝 (∫ ω, h₀ ω * g ω ∂P))

/-- Weak $\sigma(L^1, L^\infty)$ relative sequential compactness of `A ⊆ L¹(P)`. -/
def IsWeakL1RelSeqCompact {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Set (Ω → ℝ)) : Prop :=
  (∀ h ∈ A, Integrable h P) ∧
    ∀ seq : ℕ → Ω → ℝ, (∀ n, seq n ∈ A) →
      ∃ (φ : ℕ → ℕ) (h₀ : Ω → ℝ), StrictMono φ ∧ Integrable h₀ P ∧
        ∀ g : Ω → ℝ, MemLp g ⊤ P →
          Tendsto (fun n ↦ ∫ ω, seq (φ n) ω * g ω ∂P) atTop (𝓝 (∫ ω, h₀ ω * g ω ∂P))

private lemma IsPreConvexDistortion.le_self_on_Icc {f : ℝ → ℝ} (hf : IsPreConvexDistortion f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f t ≤ t := by
  have hc := hf.1.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa [smul_eq_mul, hf.2.1, hf.2.2.1] using hc

private lemma IsPreConvexDistortion.monotoneOn {f : ℝ → ℝ} (hf : IsPreConvexDistortion f) :
    MonotoneOn f (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [hf.2.1]; exact hf.2.2.2 y hy
  · have hsec := hf.1.slope_mono_adjacent (left_mem_Icc.mpr zero_le_one) hy hx_pos hlt
    rw [hf.2.1, sub_zero, sub_zero] at hsec
    have h0 : 0 ≤ f x / x := div_nonneg (hf.2.2.2 x hx) hx_pos.le
    have h1 : 0 ≤ (f y - f x) / (y - x) := h0.trans hsec
    have hyx : 0 < y - x := sub_pos.mpr hlt
    rcases div_nonneg_iff.mp h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma IsPreConvexDistortion.continuousOn_Ico {f : ℝ → ℝ}
    (hf : IsPreConvexDistortion f) : ContinuousOn f (Ico (0 : ℝ) 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min ε 1, lt_min hε zero_lt_one, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hdist
    rw [Real.dist_eq, hf.2.1, sub_zero, abs_of_nonneg (hf.2.2.2 t ⟨ht.1, ht.2.le⟩)]
    exact (hf.le_self_on_Icc ⟨ht.1, ht.2.le⟩).trans_lt (lt_of_lt_of_le hdist (min_le_left _ _))
  · have hcont_ioo : ContinuousOn f (Ioo (0 : ℝ) 1) := by
      simpa [interior_Icc] using ConvexOn.continuousOn_interior hf.1
    exact (hcont_ioo.continuousAt (Ioo_mem_nhds hx0 hx.2)).continuousWithinAt

private lemma IsPreConvexDistortion.hasDerivWithinAt_distortionDeriv {f : ℝ → ℝ}
    (hf : IsPreConvexDistortion f) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt f (distortionDeriv f t) (Ioi t) t := by
  have ht_ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have ht_int : t ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact ht
  rw [distortionDeriv_def]
  split_ifs
  exact (hf.1.differentiableWithinAt_Ioi_of_mem_interior ht_int).hasDerivWithinAt

private lemma IsPreConvexDistortion.distortionDeriv_nonneg {f : ℝ → ℝ}
    (hf : IsPreConvexDistortion f) (t : ℝ) : 0 ≤ distortionDeriv f t := by
  rw [distortionDeriv_def]
  split_ifs with ht
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · by_cases hdiff : DifferentiableWithinAt ℝ f (Ioi (0 : ℝ)) 0
      · have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
          hdiff.hasDerivWithinAt
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
        rw [slope_def_field, hf.2.1, sub_zero, sub_zero]
        exact div_nonneg (hf.2.2.2 s ⟨hs.1.le, hs.2.le⟩) hs.1.le
      · rw [derivWithin_zero_of_not_differentiableWithinAt hdiff]
    · have ht_int : t ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact ⟨ht0, ht.2⟩
      have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
      have hle1 := hf.1.slope_le_leftDeriv_of_mem_interior h0_mem ht_int ht0
      have hle2 := hf.1.leftDeriv_le_rightDeriv_of_mem_interior ht_int
      have h0 : 0 ≤ slope f 0 t := by
        rw [slope_def_field, hf.2.1, sub_zero, sub_zero]
        exact div_nonneg (hf.2.2.2 t ⟨ht0.le, ht.2.le⟩) ht0.le
      exact h0.trans (hle1.trans hle2)
  · exact le_rfl

private lemma IsPreConvexDistortion.monotoneOn_distortionDeriv {f : ℝ → ℝ}
    (hf : IsPreConvexDistortion f) : MonotoneOn (distortionDeriv f) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  have hx_int : x ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact hx
  have hy_int : y ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact hy
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hy_ico : y ∈ Ico (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
  rw [distortionDeriv_def, distortionDeriv_def]
  split_ifs
  have h1 := hf.1.rightDeriv_le_slope_of_mem_interior hx_int ⟨hy.1.le, hy.2.le⟩ hlt
  have h2 := hf.1.slope_le_leftDeriv_of_mem_interior ⟨hx.1.le, hx.2.le⟩ hy_int hlt
  have h3 := hf.1.leftDeriv_le_rightDeriv_of_mem_interior hy_int
  exact h1.trans (h2.trans h3)

private lemma IsPreConvexDistortion.measurable_distortionDeriv {f : ℝ → ℝ}
    (hf : IsPreConvexDistortion f) : Measurable (distortionDeriv f) := by
  let g_sub : Ioo (0 : ℝ) 1 → ℝ := fun x ↦ distortionDeriv f x.1
  have hg_sub_meas : Measurable g_sub :=
    Monotone.measurable fun a b hab ↦ hf.monotoneOn_distortionDeriv a.2 b.2 hab
  have hemb : MeasurableEmbedding (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  let g_ext : ℝ → ℝ := Function.extend (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) g_sub 0
  have hg_ext_meas : Measurable g_ext := hemb.measurable_extend hg_sub_meas measurable_const
  have heq : distortionDeriv f =
      g_ext + ({(0 : ℝ)} : Set ℝ).indicator (fun _ ↦ distortionDeriv f 0) := by
    ext t
    rw [Pi.add_apply]
    by_cases ht_ioo : t ∈ Ioo (0 : ℝ) 1
    · have ht0 : t ∉ ({(0 : ℝ)} : Set ℝ) := by simp [ht_ioo.1.ne']
      have hext : g_ext t = distortionDeriv f t := by
        dsimp only [g_ext]
        exact Subtype.val_injective.extend_apply g_sub 0 ⟨t, ht_ioo⟩
      rw [hext, indicator_of_notMem ht0, add_zero]
    · have hext : g_ext t = 0 := by
        dsimp only [g_ext]
        exact Function.extend_apply' (f := (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)) g_sub 0 t
          (by rintro ⟨⟨y, hy⟩, rfl⟩; exact ht_ioo hy)
      rw [hext, zero_add]
      by_cases ht0 : t = 0
      · subst ht0; rw [indicator_of_mem (mem_singleton _)]
      · have ht_not_ico : t ∉ Ico (0 : ℝ) 1 := by
          rintro ⟨h1, h2⟩; exact ht_ioo ⟨lt_of_le_of_ne h1 (Ne.symm ht0), h2⟩
        rw [indicator_of_notMem (show t ∉ ({(0 : ℝ)} : Set ℝ) from ht0)]
        simp [distortionDeriv_def, ht_not_ico]
  rw [heq]
  exact hg_ext_meas.add (measurable_const.indicator (measurableSet_singleton 0))

private lemma IsPreConvexDistortion.integral_distortionDeriv_eq_of_lt_one {f : ℝ → ℝ}
    (hf : IsPreConvexDistortion f) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..u, distortionDeriv f t = f u := by
  have hcont_u : ContinuousOn f (Icc 0 u) := hf.continuousOn_Ico.mono (Icc_subset_Ico_right hu.2)
  have hint_ioc : IntegrableOn (distortionDeriv f) (Ioc 0 u) :=
    intervalIntegral.integrableOn_deriv_right_of_nonneg hcont_u
      (fun x hx ↦ hf.hasDerivWithinAt_distortionDeriv ⟨hx.1, hx.2.trans hu.2⟩)
      (fun x _ ↦ hf.distortionDeriv_nonneg x)
  have hint_ivl : IntervalIntegrable (distortionDeriv f) volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr hint_ioc
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1 hcont_u
    (fun x hx ↦ hf.hasDerivWithinAt_distortionDeriv ⟨hx.1, hx.2.trans hu.2⟩) hint_ivl,
    hf.2.1, sub_zero]

private noncomputable def vpDeriv (M : ℕ → ℕ) (x : ℝ) : ℝ :=
  min x 1 + ∑' k : ℕ, if (M k : ℝ) ≤ x then (1 : ℝ) else 0

private lemma vpDeriv_finite_support {M : ℕ → ℕ} (hM : ∀ k, k + 1 ≤ M k) (x : ℝ) :
    (Function.support fun k : ℕ ↦ if (M k : ℝ) ≤ x then (1 : ℝ) else 0).Finite := by
  refine (Finset.finite_toSet (Finset.range (Nat.floor (max x 0) + 1))).subset ?_
  intro k hk
  rw [Function.mem_support] at hk
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have hle : Nat.floor (max x 0) + 1 ≤ k := not_lt.mp hge
  have hx_lt : x < (M k : ℝ) := by
    have h1 : x ≤ max x 0 := le_max_left _ _
    have h2 : max x 0 < (Nat.floor (max x 0) + 1 : ℝ) :=
      Nat.lt_floor_add_one (max x 0)
    have h3 : (Nat.floor (max x 0) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    have h4 : (k : ℝ) < (M k : ℝ) := by exact_mod_cast (hM k)
    linarith
  simp [not_le.mpr hx_lt] at hk

private lemma vpDeriv_summable {M : ℕ → ℕ} (hM : ∀ k, k + 1 ≤ M k) (x : ℝ) :
    Summable fun k : ℕ ↦ if (M k : ℝ) ≤ x then (1 : ℝ) else 0 := by
  refine summable_of_ne_finset_zero (s := Finset.range (Nat.floor (max x 0) + 1)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hx_lt : x < (M k : ℝ) := by
    have h1 : x ≤ max x 0 := le_max_left _ _
    have h2 : max x 0 < (Nat.floor (max x 0) + 1 : ℝ) := Nat.lt_floor_add_one (max x 0)
    have h3 : (Nat.floor (max x 0) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h4 : (k : ℝ) < (M k : ℝ) := by exact_mod_cast (hM k)
    linarith
  simp [not_le.mpr hx_lt]

/-- **de la Vallée–Poussin Orlicz embedding**: Every nonnegative $g \in L^1((0, 1), m)$ belongs to
$L^\Phi((0, 1), m)$ for an explicit derivative-generated Young function
$\Phi = \mathrm{youngPhi}\,\phi$. -/
theorem exists_youngDerivative_memOrlicz_of_integrable {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ t, 0 ≤ g t) (hg_int : Integrable g unitProbMeasure) :
    ∃ ϕ : ℝ → ℝ, IsYoungDerivative ϕ ∧
      MemOrlicz (toYoungFunction (youngPhi ϕ)) g unitProbMeasure := by
  have htend_tail :
      Tendsto (fun N : ℕ ↦ ∫ t in {t : ℝ | (N : ℝ) ≤ g t}, g t ∂unitProbMeasure) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ ∫ t in {t : ℝ | (N : ℝ) ≤ g t}, g t ∂unitProbMeasure) =
        fun N : ℕ ↦ ∫ t, {t : ℝ | (N : ℝ) ≤ g t}.indicator g t ∂unitProbMeasure := by
      ext N
      rw [MeasureTheory.integral_indicator (measurableSet_le measurable_const hg_meas)]
    rw [heq, ← integral_zero (μ := unitProbMeasure) ℝ ℝ]
    refine tendsto_integral_of_dominated_convergence g
      (fun N ↦ (hg_meas.indicator (measurableSet_le measurable_const hg_meas)).aestronglyMeasurable)
      hg_int
      (fun N ↦ Eventually.of_forall fun t ↦ ?_)
      (Eventually.of_forall fun t ↦ ?_)
    · rw [Real.norm_eq_abs]
      by_cases ht : t ∈ {t : ℝ | (N : ℝ) ≤ g t}
      · rw [indicator_of_mem ht, abs_of_nonneg (hg_nn t)]
      · rw [indicator_of_notMem ht, abs_zero]; exact hg_nn t
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (g t)
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      have hgt : g t < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hN)
      simp [not_le.mpr hgt]
  have hex_M : ∀ k : ℕ, ∃ M : ℕ, k + 1 ≤ M ∧
      ∫ t in {t : ℝ | (M : ℝ) ≤ g t}, g t ∂unitProbMeasure ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    rw [Metric.tendsto_atTop] at htend_tail
    obtain ⟨N, hN⟩ := htend_tail ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
    let M : ℕ := max N (k + 1)
    refine ⟨M, le_max_right _ _, ?_⟩
    have h1 := hN M (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg (measurableSet_le measurable_const hg_meas) fun t _ ↦ hg_nn t)] at h1
    exact h1.le
  choose M hM_ge hM_int using hex_M
  let ϕ : ℝ → ℝ := vpDeriv M
  have hϕ : IsYoungDerivative ϕ := by
    rw [isYoungDerivative_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      refine add_le_add (min_le_min hxy le_rfl) (Summable.tsum_le_tsum ?_
        (vpDeriv_summable hM_ge x) (vpDeriv_summable hM_ge y))
      intro k
      split_ifs with hkx hky hky
      · exact le_rfl
      · exact False.elim (hky (hkx.trans hxy))
      · exact zero_le_one
      · exact le_rfl
    · have hev : ∀ᶠ x : ℝ in 𝓝[Ici (0 : ℝ)] 0, ϕ x = x := by
        have hmem : Ico (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] 0 := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Iio 1, Iio_mem_nhds zero_lt_one, fun x ⟨hx1, hx0⟩ ↦ ⟨hx0, hx1⟩⟩
        filter_upwards [hmem] with x hx
        dsimp only [ϕ, vpDeriv]
        have hmin : min x 1 = x := min_eq_left hx.2.le
        have hsum : (∑' k : ℕ, if (M k : ℝ) ≤ x then (1 : ℝ) else 0) = 0 := by
          have hfun : (fun k : ℕ ↦ if (M k : ℝ) ≤ x then (1 : ℝ) else 0) = fun _ ↦ 0 := by
            ext k
            have hk1 : (1 : ℝ) ≤ (M k : ℝ) := by
              exact_mod_cast (Nat.succ_pos k).trans_le (hM_ge k)
            simp [not_le.mpr (hx.2.trans_le hk1)]
          rw [hfun, tsum_zero]
        rw [hmin, hsum, add_zero]
      exact (continuousWithinAt_id).congr_of_eventuallyEq hev (by
        dsimp only [ϕ, vpDeriv]
        have hsum : (∑' k : ℕ, if (M k : ℝ) ≤ 0 then (1 : ℝ) else 0) = 0 := by
          have hfun : (fun k : ℕ ↦ if (M k : ℝ) ≤ 0 then (1 : ℝ) else 0) = fun _ ↦ 0 := by
            ext k
            have hk1 : (1 : ℝ) ≤ (M k : ℝ) := by
              exact_mod_cast (Nat.succ_pos k).trans_le (hM_ge k)
            simp [not_le.mpr (zero_lt_one.trans_le hk1)]
          rw [hfun, tsum_zero]
        rw [hsum, add_zero, min_eq_left zero_le_one]; rfl)
    · intro x hx
      have hsum_nn : 0 ≤ ∑' k : ℕ, if (M k : ℝ) ≤ x then (1 : ℝ) else 0 :=
        tsum_nonneg fun k ↦ by split_ifs <;> norm_num
      constructor
      · intro h0
        have hmin0 : min x 1 = 0 := by
          dsimp only [ϕ, vpDeriv] at h0
          linarith [le_min hx zero_le_one]
        rcases min_eq_iff.mp hmin0 with ⟨rfl, _⟩ | ⟨h1, _⟩
        · rfl
        · norm_num at h1
      · rintro rfl
        dsimp only [ϕ, vpDeriv]
        have hsum : (∑' k : ℕ, if (M k : ℝ) ≤ 0 then (1 : ℝ) else 0) = 0 := by
          have hfun : (fun k : ℕ ↦ if (M k : ℝ) ≤ 0 then (1 : ℝ) else 0) = fun _ ↦ 0 := by
            ext k
            have hk1 : (1 : ℝ) ≤ (M k : ℝ) := by
              exact_mod_cast (Nat.succ_pos k).trans_le (hM_ge k)
            simp [not_le.mpr (zero_lt_one.trans_le hk1)]
          rw [hfun, tsum_zero]
        rw [hsum, add_zero, min_eq_left zero_le_one]
    · rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨K, hK⟩ := exists_nat_ge b
      let B : ℝ := max (Finset.sup (Finset.range K) M : ℕ) 1
      refine ⟨B, fun x hx ↦ ?_⟩
      have hx_ge_M : ∀ k ∈ Finset.range K, (M k : ℝ) ≤ x := by
        intro k hk
        have h1 : M k ≤ Finset.sup (Finset.range K) M := Finset.le_sup hk
        have h2 : (M k : ℝ) ≤ ((Finset.sup (Finset.range K) M : ℕ) : ℝ) := by exact_mod_cast h1
        exact h2.trans ((le_max_left _ _).trans hx)
      have hmin_ge : 0 ≤ min x 1 :=
        le_min ((zero_le_one.trans (le_max_right _ _)).trans hx) zero_le_one
      have hsum_ge : (K : ℝ) ≤ ∑' k : ℕ, if (M k : ℝ) ≤ x then (1 : ℝ) else 0 := by
        have hsub : Finset.range K ⊆
            (vpDeriv_finite_support hM_ge x).toFinset := by
          intro k hk
          rw [Set.Finite.mem_toFinset, Function.mem_support]
          simp [hx_ge_M k hk]
        have hfin_sum : (∑ k ∈ Finset.range K, (1 : ℝ)) ≤
            ∑ k ∈ (vpDeriv_finite_support hM_ge x).toFinset,
              if (M k : ℝ) ≤ x then (1 : ℝ) else 0 := by
          calc (∑ k ∈ Finset.range K, (1 : ℝ))
              = ∑ k ∈ Finset.range K, if (M k : ℝ) ≤ x then (1 : ℝ) else 0 := by
                  refine Finset.sum_congr rfl fun k hk ↦ ?_
                  simp [hx_ge_M k hk]
            _ ≤ ∑ k ∈ (vpDeriv_finite_support hM_ge x).toFinset,
                  if (M k : ℝ) ≤ x then (1 : ℝ) else 0 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
                    split_ifs <;> norm_num
        rw [tsum_eq_sum (s := (vpDeriv_finite_support hM_ge x).toFinset) fun k hk ↦ by
          rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk; exact hk]
        simpa using hfin_sum
      dsimp only [ϕ, vpDeriv]
      linarith
  refine ⟨ϕ, hϕ, ?_⟩
  have hY_mono : MonotoneOn ϕ (Ici 0) := hϕ.monotoneOn
  have hY_nn : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ ϕ x := fun hx ↦ hϕ.nonneg hx
  have hphi_le : ∀ {y : ℝ}, 0 ≤ y → youngPhi ϕ y ≤
      y + ∑' k : ℕ, if (M k : ℝ) ≤ y then y else 0 := by
    intro y hy
    rw [youngPhi_def, abs_of_nonneg hy]
    have hint_ivl : IntervalIntegrable ϕ volume 0 y :=
      (hY_mono.mono fun u hu ↦ by rw [uIcc_of_le hy] at hu; exact hu.1).intervalIntegrable
    have h1 : ∫ u in (0 : ℝ)..y, ϕ u ≤ ∫ _ in (0 : ℝ)..y, ϕ y := by
      refine intervalIntegral.integral_mono_on hy hint_ivl intervalIntegrable_const fun u hu ↦ ?_
      exact hY_mono hu.1 hy hu.2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have hmul_sum : y * ϕ y = y * min y 1 + ∑' k : ℕ, (if (M k : ℝ) ≤ y then y else 0) := by
      dsimp only [ϕ, vpDeriv]
      rw [mul_add, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun k ↦ ?_
      split_ifs <;> simp
    have hmin1 : y * min y 1 ≤ y := by
      calc y * min y 1 ≤ y * 1 := mul_le_mul_of_nonneg_left (min_le_right _ _) hy
        _ = y := mul_one y
    linarith
  let Φ := youngPhi ϕ
  have hΦ_isN : IsNFunction Φ := hϕ.isNFunction_youngPhi
  have hint_Φ : Integrable (fun t ↦ Φ (1 * g t)) unitProbMeasure := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      ((hΦ_isN.continuous.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        hg_meas.aestronglyMeasurable) (Eventually.of_forall fun _ ↦ hΦ_isN.nonneg _)).mp ?_
    have hterm_meas : ∀ k : ℕ,
        Measurable (fun t : ℝ ↦ ENNReal.ofReal (if (M k : ℝ) ≤ g t then g t else 0)) := by
      intro k
      exact ENNReal.measurable_ofReal.comp
        (Measurable.ite (measurableSet_le measurable_const hg_meas) hg_meas measurable_const)
    have hpt_enn : ∀ t : ℝ, ENNReal.ofReal (Φ (1 * g t)) ≤
        ENNReal.ofReal (g t) +
          ∑' k : ℕ, ENNReal.ofReal (if (M k : ℝ) ≤ g t then g t else 0) := by
      intro t
      rw [one_mul]
      have h1 := hphi_le (hg_nn t)
      have hsum_eq :
          ENNReal.ofReal (g t + ∑' k : ℕ, if (M k : ℝ) ≤ g t then g t else 0) =
            ENNReal.ofReal (g t) +
              ∑' k : ℕ, ENNReal.ofReal (if (M k : ℝ) ≤ g t then g t else 0) := by
        have hs_fin :
            (Function.support fun k ↦ if (M k : ℝ) ≤ g t then g t else 0).Finite := by
          refine (vpDeriv_finite_support hM_ge (g t)).subset fun k hk ↦ ?_
          rw [Function.mem_support] at hk ⊢
          split_ifs at hk ⊢ with hkt
          · exact one_ne_zero
          · exact False.elim (hk rfl)
        rw [ENNReal.ofReal_add (hg_nn t) (tsum_nonneg fun k ↦ by
          split_ifs <;> linarith [hg_nn t])]
        congr 1
        rw [tsum_eq_sum (s := hs_fin.toFinset) fun k hk ↦ by
          rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk; exact hk]
        rw [tsum_eq_sum (s := hs_fin.toFinset) fun k hk ↦ by
          rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk; simp [hk]]
        exact ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by
          split_ifs <;> linarith [hg_nn t]
      exact (ENNReal.ofReal_le_ofReal h1).trans_eq hsum_eq
    have hlint_le :
        ∫⁻ t, ENNReal.ofReal (Φ (1 * g t)) ∂unitProbMeasure ≤
          (∫⁻ t, ENNReal.ofReal (g t) ∂unitProbMeasure) +
            ∑' k : ℕ, ∫⁻ t, ENNReal.ofReal (if (M k : ℝ) ≤ g t then g t else 0)
              ∂unitProbMeasure := by
      calc ∫⁻ t, ENNReal.ofReal (Φ (1 * g t)) ∂unitProbMeasure
          ≤ ∫⁻ t, (ENNReal.ofReal (g t) +
              ∑' k : ℕ, ENNReal.ofReal (if (M k : ℝ) ≤ g t then g t else 0))
                ∂unitProbMeasure := lintegral_mono hpt_enn
        _ = (∫⁻ t, ENNReal.ofReal (g t) ∂unitProbMeasure) +
              ∫⁻ t, ∑' k : ℕ, ENNReal.ofReal (if (M k : ℝ) ≤ g t then g t else 0)
                ∂unitProbMeasure :=
              lintegral_add_left hg_meas.ennreal_ofReal _
        _ = (∫⁻ t, ENNReal.ofReal (g t) ∂unitProbMeasure) +
              ∑' k : ℕ, ∫⁻ t, ENNReal.ofReal (if (M k : ℝ) ≤ g t then g t else 0)
                ∂unitProbMeasure := by
              congr 1
              exact lintegral_tsum fun k ↦ (hterm_meas k).aemeasurable
    have hfirst : ∫⁻ t, ENNReal.ofReal (g t) ∂unitProbMeasure < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)]
      exact ENNReal.ofReal_lt_top
    have hsecond :
        (∑' k : ℕ, ∫⁻ t, ENNReal.ofReal (if (M k : ℝ) ≤ g t then g t else 0)
          ∂unitProbMeasure) < ⊤ := by
      have hterm_le : ∀ k : ℕ,
          ∫⁻ t, ENNReal.ofReal (if (M k : ℝ) ≤ g t then g t else 0) ∂unitProbMeasure ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
        intro k
        have hm : MeasurableSet {t : ℝ | (M k : ℝ) ≤ g t} :=
          measurableSet_le measurable_const hg_meas
        have hind_pt : ∀ t : ℝ, (if (M k : ℝ) ≤ g t then g t else 0) =
            {t : ℝ | (M k : ℝ) ≤ g t}.indicator g t := fun t ↦ by
          simp [indicator, mem_ofPred_eq]
        simp_rw [hind_pt]
        rw [← ofReal_integral_eq_lintegral_ofReal (hg_int.indicator hm)
          (Eventually.of_forall fun t ↦ indicator_nonneg (fun _ _ ↦ hg_nn _) t),
          MeasureTheory.integral_indicator hm]
        exact ENNReal.ofReal_le_ofReal (hM_int k)
      have hgeom : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))) < ⊤ := by
        have hsum_real : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) :=
          (summable_geometric_two).comp_injective Nat.succ_injective
        have hconv : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))) =
            ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_real).symm
        rw [hconv]
        exact ENNReal.ofReal_lt_top
      exact (tsum_le_tsum hterm_le).trans_lt hgeom
    exact (lt_of_le_of_lt hlint_le (ENNReal.add_lt_top.mpr ⟨hfirst, hsecond⟩)).ne
  exact memOrlicz_of_integrable_mul hΦ_isN hg_meas.aestronglyMeasurable zero_lt_one hint_Φ

private lemma exists_cutCoreDensities_seq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {f : ℝ → ℝ} (hf : IsPreConvexDistortion f) :
    ∃ (U : Ω → ℝ) (h : ℕ → Ω → ℝ),
      Measurable U ∧ (∀ ω, U ω ∈ Ioo (0 : ℝ) 1) ∧ P.map U = unitProbMeasure ∧
      (∀ n, h n ∈ coreDensities P f) ∧
      (∀ (k n : ℕ), k ≤ n →
        ∫ ω in {ω | U ω < 1 - 1 / ((k : ℝ) + 2)}, h n ω ∂P =
          f (1 - 1 / ((k : ℝ) + 2))) := by
  obtain ⟨U, hU, hU_mem, hU_map⟩ := IsAtomless.exists_uniform_Ioo P
  rw [← unitProbMeasure_def] at hU_map
  let a : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have ha_mem : ∀ n : ℕ, a n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  have ha_mono : Monotone a := fun k n hkn ↦ by
    dsimp only [a]
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((k : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    linarith
  let c : ℕ → ℝ := fun n ↦ (1 - f (a n)) / (1 - a n)
  let ell : ℕ → ℝ → ℝ := fun n u ↦ f (a n) + c n * (u - a n)
  let fn : ℕ → ℝ → ℝ := fun n u ↦ max (f u) (ell n u)
  have hell_le_f : ∀ (n : ℕ) {u : ℝ}, u ∈ Icc (0 : ℝ) (a n) → ell n u ≤ f u := by
    intro n u hu
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · simp [ell]
    · have hslope := hf.1.slope_mono_adjacent ⟨hu.1, hu.2.trans (ha_mem n).2.le⟩
        (right_mem_Icc.mpr zero_le_one) hlt (ha_mem n).2
      rw [hf.2.2.1] at hslope
      have hden : 0 < a n - u := sub_pos.mpr hlt
      have hmul : f (a n) - f u ≤ c n * (a n - u) := (div_le_iff₀ hden).mp hslope
      dsimp only [ell]
      linarith
  have hf_le_ell : ∀ (n : ℕ) {u : ℝ}, u ∈ Icc (a n) 1 → f u ≤ ell n u := by
    intro n u hu
    let θ : ℝ := (u - a n) / (1 - a n)
    have hden : 0 < 1 - a n := sub_pos.mpr (ha_mem n).2
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hu.1) hden.le
    have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith [hu.2])
    have hu_eq : (1 - θ) * a n + θ * 1 = u := by
      dsimp only [θ]; field_simp [hden.ne']; ring
    have hconv := hf.1.2 ⟨(ha_mem n).1.le, (ha_mem n).2.le⟩ (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
    simp only [smul_eq_mul, hu_eq, hf.2.2.1] at hconv
    have hid : (1 - θ) * f (a n) + θ * 1 = ell n u := by
      dsimp only [θ, ell, c]
      field_simp [hden.ne']; ring
    linarith
  have hfn_is : ∀ n, IsConvexDistortion (fn n) := by
    intro n
    have hell_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (ell n) := by
      refine ⟨convex_Icc 0 1, fun x _ y _ α β _ _ hsum ↦ ?_⟩
      simp only [smul_eq_mul, ell]
      have hlin : f (a n) + c n * (α * x + β * y - a n) =
          α * (f (a n) + c n * (x - a n)) + β * (f (a n) + c n * (y - a n)) := by
        calc f (a n) + c n * (α * x + β * y - a n)
            = (α + β) * f (a n) + c n * (α * x + β * y - (α + β) * a n) := by
              rw [hsum, one_mul, one_mul]
          _ = α * (f (a n) + c n * (x - a n)) + β * (f (a n) + c n * (y - a n)) := by ring
      exact hlin.le
    have hell1 : ell n 1 = 1 := by
      have hden : (1 - a n) ≠ 0 := (sub_pos.mpr (ha_mem n).2).ne'
      dsimp only [ell, c]
      field_simp [hden]
      ring
    rw [isConvexDistortion_iff]
    refine ⟨hf.1.sup hell_conv, ?_, ?_, ?_, ?_⟩
    · have h0 := hell_le_f n ⟨le_rfl, (ha_mem n).1.le⟩
      dsimp only [fn]
      rw [max_eq_left h0, hf.2.1]
    · dsimp only [fn]
      rw [max_eq_right (by rw [hf.2.2.1, hell1]), hell1]
    · intro t ht
      exact le_max_of_le_left (hf.2.2.2 t ht)
    · have hev : ∀ᶠ u : ℝ in 𝓝[Icc (0 : ℝ) 1] 1, fn n u = ell n u := by
        rw [eventually_nhdsWithin_iff]
        have hmem : Ioi (a n) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds (ha_mem n).2
        filter_upwards [hmem] with u hu_gt hu_icc
        exact max_eq_right (hf_le_ell n ⟨hu_gt.le, hu_icc.2⟩)
      have hcont_ell : ContinuousWithinAt (ell n) (Icc (0 : ℝ) 1) 1 :=
        (continuous_const.add (continuous_const.mul
          (continuous_id.sub continuous_const))).continuousWithinAt
      exact hcont_ell.congr_of_eventuallyEq hev (by
        dsimp only [fn]
        rw [max_eq_right (by rw [hf.2.2.1, hell1])])
  let h : ℕ → Ω → ℝ := fun n ↦ distortionDeriv (fn n) ∘ U
  refine ⟨U, h, hU, hU_mem, hU_map, fun n ↦ ?_, fun k n hkn ↦ ?_⟩
  · have hh_meas : Measurable (h n) := (hfn_is n).measurable_distortionDeriv.comp hU
    have hh_map : P.map (h n) = unitProbMeasure.map (distortionDeriv (fn n)) := by
      dsimp only [h]
      rw [← Measure.map_map (hfn_is n).measurable_distortionDeriv hU, hU_map]
    have hh_int : Integrable (h n) P := by
      have h1 : Integrable id (unitProbMeasure.map (distortionDeriv (fn n))) :=
        (integrable_map_measure aestronglyMeasurable_id
          (hfn_is n).measurable_distortionDeriv.aemeasurable).mpr
          (hfn_is n).integrable_distortionDeriv_unit
      rw [← hh_map] at h1
      exact (integrable_map_measure aestronglyMeasurable_id hh_meas.aemeasurable).mp h1
    have hh_nn : ∀ᵐ ω ∂P, 0 ≤ h n ω :=
      Eventually.of_forall fun ω ↦ (hfn_is n).distortionDeriv_nonneg (U ω)
    have hh_one : ∫ ω, h n ω ∂P = 1 := by
      have h1 : ∫ x, id x ∂(P.map (h n)) = ∫ ω, h n ω ∂P :=
        integral_map hh_meas.aemeasurable aestronglyMeasurable_id
      have h2 : ∫ x, id x ∂(unitProbMeasure.map (distortionDeriv (fn n))) =
          ∫ t, distortionDeriv (fn n) t ∂unitProbMeasure :=
        integral_map (hfn_is n).measurable_distortionDeriv.aemeasurable aestronglyMeasurable_id
      rw [← h1, hh_map, h2, (hfn_is n).integral_distortionDeriv_unit]
    have hh_mem_n : h n ∈ (choquetScenarioSet P (hfn_is n)).densities := by
      rw [mem_choquetScenarioSet_iff_convex_dominance (hfn_is n) hh_nn]
      intro β _ hβ_f
      rw [← hU_map] at hβ_f ⊢
      have hβ_h : Integrable (fun ω ↦ β (distortionDeriv (fn n) (U ω))) P :=
        (integrable_map_measure hβ_f.1 hU.aemeasurable).mp hβ_f
      have hmap_int : ∫ t, β (distortionDeriv (fn n) t) ∂(P.map U) =
          ∫ ω, β (distortionDeriv (fn n) (U ω)) ∂P :=
        integral_map hU.aemeasurable hβ_f.1
      dsimp only [h, Function.comp_def]
      exact ⟨hβ_h, hmap_int.symm.le⟩
    rw [mem_choquetScenarioSet_iff] at hh_mem_n
    refine ⟨hh_int, hh_nn, hh_one, fun A hA ↦ ?_⟩
    have hle_fn : f (P.real A) ≤ fn n (P.real A) := le_max_left _ _
    exact hle_fn.trans (hh_mem_n.2.2.2 A hA)
  · have hk_lt_n : a k ≤ a n := ha_mono hkn
    let B : Set ℝ := Iio (a k)
    have hB_m : MeasurableSet B := measurableSet_Iio
    have hpre_eq : {ω | U ω < 1 - 1 / ((k : ℝ) + 2)} = U ⁻¹' B := rfl
    rw [hpre_eq]
    have hset_int : ∫ ω in U ⁻¹' B, distortionDeriv (fn n) (U ω) ∂P =
        ∫ t in B, distortionDeriv (fn n) t ∂unitProbMeasure := by
      rw [← hU_map]
      exact (setIntegral_map hB_m
        (hfn_is n).measurable_distortionDeriv.aestronglyMeasurable hU.aemeasurable).symm
    have hinter_eq : B ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (a k) := by
      ext t
      simp only [B, a, mem_inter_iff, mem_Iio, mem_Ioo, one_div]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (by
        have : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        linarith [inv_pos.mpr this])⟩⟩
    have hunit_eq : ∫ t in B, distortionDeriv (fn n) t ∂unitProbMeasure =
        ∫ t in (0 : ℝ)..(a k), distortionDeriv (fn n) t := by
      rw [unitProbMeasure_def, Measure.restrict_restrict hB_m, hinter_eq,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (ha_mem k).1.le]
    have hfn_ak : fn n (a k) = f (a k) :=
      max_eq_left (hell_le_f n ⟨(ha_mem k).1.le, hk_lt_n⟩)
    rw [show (fun ω ↦ h n ω) = fun ω ↦ distortionDeriv (fn n) (U ω) from rfl,
      hset_int, hunit_eq,
      (hfn_is n).integral_distortionDeriv_eq ⟨(ha_mem k).1.le, (ha_mem k).2.le⟩, hfn_ak]

private lemma coreDensities_mem_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ → ℝ} {h₁ h₂ : Ω → ℝ} (hh₁ : h₁ ∈ coreDensities P f) (hae : h₁ =ᵐ[P] h₂) :
    h₂ ∈ coreDensities P f := by
  refine ⟨hh₁.1.congr hae, ?_, ?_, fun A hA ↦ ?_⟩
  · filter_upwards [hh₁.2.1, hae] with ω h0 heq; rwa [← heq]
  · rw [← integral_congr_ae hae]; exact hh₁.2.2.1
  · rw [← setIntegral_congr_ae hA (hae.mono fun _ hω _ ↦ hω)]
    exact hh₁.2.2.2 A hA

private lemma coreDensities_of_weakL1_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsPreConvexDistortion f)
    {seq : ℕ → Ω → ℝ} (hseq : ∀ n, seq n ∈ coreDensities P f) {h₀ : Ω → ℝ}
    (hh₀_int : Integrable h₀ P)
    (htend : ∀ g : Ω → ℝ, MemLp g ⊤ P →
      Tendsto (fun n ↦ ∫ ω, seq n ω * g ω ∂P) atTop (𝓝 (∫ ω, h₀ ω * g ω ∂P))) :
    h₀ ∈ coreDensities P f := by
  have h1_lp : MemLp (fun _ : Ω ↦ (1 : ℝ)) ⊤ P := memLp_const (1 : ℝ)
  have hone : ∫ ω, h₀ ω ∂P = 1 := by
    have ht := htend (fun _ ↦ (1 : ℝ)) h1_lp
    have hconst : (fun n ↦ ∫ ω, seq n ω * (1 : ℝ) ∂P) = fun _ ↦ (1 : ℝ) := by
      ext n; simp [(hseq n).2.2.1]
    rw [hconst] at ht
    simpa using tendsto_nhds_unique ht tendsto_const_nhds
  have hcore : ∀ A : Set Ω, MeasurableSet A → f (P.real A) ≤ ∫ ω in A, h₀ ω ∂P := by
    intro A hA
    let gA : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
    have hgA_lp : MemLp gA ⊤ P := by
      refine memLp_top_of_bound ((measurable_const.indicator hA).aestronglyMeasurable) 1
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      dsimp only [gA]
      by_cases hω : ω ∈ A
      · simp [indicator_of_mem hω]
      · simp [indicator_of_notMem hω]
    have ht := htend gA hgA_lp
    have hlhs : ∀ n, f (P.real A) ≤ ∫ ω, seq n ω * gA ω ∂P := by
      intro n
      have heq : (fun ω ↦ seq n ω * gA ω) = A.indicator (seq n) := by
        ext ω; dsimp only [gA]; by_cases hω : ω ∈ A <;> simp [hω]
      rw [heq, MeasureTheory.integral_indicator hA]
      exact (hseq n).2.2.2 A hA
    have hlim : ∫ ω, h₀ ω * gA ω ∂P = ∫ ω in A, h₀ ω ∂P := by
      have heq : (fun ω ↦ h₀ ω * gA ω) = A.indicator h₀ := by
        ext ω; dsimp only [gA]; by_cases hω : ω ∈ A <;> simp [hω]
      rw [heq, MeasureTheory.integral_indicator hA]
    rw [← hlim]
    exact ge_of_tendsto ht (Eventually.of_forall hlhs)
  refine ⟨hh₀_int, ?_, hone, hcore⟩
  let h' := hh₀_int.1.mk h₀
  have hh'_m : Measurable h' := hh₀_int.1.stronglyMeasurable_mk.measurable
  have hh'_ae : h₀ =ᵐ[P] h' := hh₀_int.1.ae_eq_mk
  suffices hnn' : ∀ᵐ ω ∂P, 0 ≤ h' ω by
    filter_upwards [hnn', hh'_ae] with ω h0 hxx; rwa [hxx]
  rw [ae_iff]
  by_contra hpos
  set B := {ω | ¬ 0 ≤ h' ω}
  have hB_m : MeasurableSet B := (measurableSet_le measurable_const hh'_m).compl
  have hlt : ∫ ω in B, h' ω ∂P < 0 := by
    rw [← neg_pos, ← MeasureTheory.integral_neg]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (hh₀_int.congr hh'_ae).neg.integrableOn).mpr ?_
    · refine (ae_restrict_mem hB_m).mono fun ω hω ↦ ?_
      simp only [B, mem_ofPred_eq, not_le] at hω
      exact neg_nonneg.mpr hω.le
    · refine lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono fun ω hx ↦ ?_)
      have hneg : h' ω < 0 := not_le.mp hx
      exact ⟨by simp [hneg.ne], hx⟩
  have hB_int : ∫ ω in B, h₀ ω ∂P = ∫ ω in B, h' ω ∂P :=
    setIntegral_congr_ae hB_m (hh'_ae.mono fun _ hxx _ ↦ hxx)
  have hge := (hf.2.2.2 (P.real B) ⟨measureReal_nonneg, measureReal_le_one⟩).trans (hcore B hB_m)
  linarith

private lemma continuousWithinAt_one_of_tendsto_cut {f : ℝ → ℝ}
    (hf : IsPreConvexDistortion f)
    (htend : Tendsto (fun k : ℕ ↦ f (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 1)) :
    ContinuousWithinAt f (Icc (0 : ℝ) 1) 1 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨k, hk⟩ := htend ε hε
  have hk_dist := hk k le_rfl
  rw [Real.dist_eq] at hk_dist
  let δ : ℝ := 1 / ((k : ℝ) + 2)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun t ht_icc hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have ht_ge : 1 - 1 / ((k : ℝ) + 2) ≤ t := by
    have h1 : -(1 / ((k : ℝ) + 2)) < t - 1 := (abs_lt.mp hdist).1
    linarith
  have ha_mem : 1 - 1 / ((k : ℝ) + 2) ∈ Icc (0 : ℝ) 1 := by
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have h2 : 1 / ((k : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact ⟨by linarith, by linarith⟩
  have hmono_lo : f (1 - 1 / ((k : ℝ) + 2)) ≤ f t := hf.monotoneOn ha_mem ht_icc ht_ge
  have hmono_hi : f t ≤ f 1 := hf.monotoneOn ht_icc (right_mem_Icc.mpr zero_le_one) ht_icc.2
  rw [hf.2.2.1] at hmono_hi ⊢
  rw [abs_lt] at hk_dist ⊢
  exact ⟨by linarith, by linarith⟩

/-- **Delbaen Section 4 (`line 316`)**: On a probability space, if $f$ is a convex distortion
function (left-continuous at $1$), then `coreDensities P f` is weakly ($\sigma(L^1, L^\infty)$)
sequentially compact. -/
theorem coreDensities_isWeakL1SeqCompact_of_isConvexDistortion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f) :
    IsWeakL1SeqCompact P (coreDensities P f) := by
  obtain ⟨ϕ, hϕ, hf'⟩ := exists_youngDerivative_memOrlicz_of_integrable
    hf.measurable_distortionDeriv (fun t ↦ hf.distortionDeriv_nonneg t)
    hf.integrable_distortionDeriv_unit
  let Φ := youngPhi ϕ
  have hΦ : IsNFunction Φ := hϕ.isNFunction_youngPhi
  have hando := choquetScenarioSet_satisfiesAndo (P := P) hf hΦ hf'
  have hws := isWeakStarRelSeqCompact_of_satisfiesAndoCondition hΦ hando
  rw [isWeakStarRelSeqCompact_def, choquetScenarioSet_densities_eq_coreDensities P hf] at hws
  refine ⟨fun h hh ↦ hh.1, fun seq hseq ↦ ?_⟩
  obtain ⟨φ, h₀, hφ_mono, hh₀_orlicz, hφ_tend⟩ := hws.2 seq hseq
  have hh₀_int : Integrable h₀ P := integrable_of_memOrlicz hΦ hh₀_orlicz
  have hweak_l1 : ∀ g : Ω → ℝ, MemLp g ⊤ P →
      Tendsto (fun n ↦ ∫ ω, seq (φ n) ω * g ω ∂P) atTop (𝓝 (∫ ω, h₀ ω * g ω ∂P)) :=
    fun g hg ↦ hφ_tend g ((memSmallOrlicz_of_memLp_top hΦ.nComplement hg).memOrlicz hΦ.nComplement)
  refine ⟨φ, h₀, hφ_mono, coreDensities_of_weakL1_limit
    ⟨hf.convexOn, hf.map_zero, hf.map_one, fun _ ht ↦ hf.nonneg_on_Icc ht⟩
    (fun n ↦ hseq (φ n)) hh₀_int hweak_l1, hweak_l1⟩

/-- **Delbaen Section 4 (`line 316`)**: On an atomless probability space `(Ω, P)`, a pre-convex
distortion function `f` has $\sigma(L^1, L^\infty)$-relatively sequentially compact core
`coreDensities P f` if and only if `f` is left-continuous at `1`. -/
theorem coreDensities_isWeakL1RelSeqCompact_iff_continuousWithinAt_one {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {f : ℝ → ℝ} (hf : IsPreConvexDistortion f) :
    IsWeakL1RelSeqCompact P (coreDensities P f) ↔ ContinuousWithinAt f (Icc (0 : ℝ) 1) 1 := by
  constructor
  · intro hcomp
    obtain ⟨U, h, hU, hU_mem, -, hh_mem, hh_int_eq⟩ := exists_cutCoreDensities_seq (P := P) hf
    obtain ⟨φ, h₀, hφ_mono, hh₀_int, hφ_tend⟩ := hcomp.2 h hh_mem
    have h1_lp : MemLp (fun _ : Ω ↦ (1 : ℝ)) ⊤ P := memLp_const (1 : ℝ)
    have hh₀_one : ∫ ω, h₀ ω ∂P = 1 := by
      have ht := hφ_tend (fun _ ↦ (1 : ℝ)) h1_lp
      have hconst : (fun n ↦ ∫ ω, h (φ n) ω * (1 : ℝ) ∂P) = fun _ ↦ (1 : ℝ) := by
        ext n; simp [(hh_mem (φ n)).2.2.1]
      rw [hconst] at ht
      simpa using tendsto_nhds_unique ht tendsto_const_nhds
    let B : ℕ → Set Ω := fun k ↦ {ω | U ω < 1 - 1 / ((k : ℝ) + 2)}
    have hB_m : ∀ k, MeasurableSet (B k) := fun k ↦ measurableSet_lt hU measurable_const
    have hh₀_Bk : ∀ k : ℕ, ∫ ω in B k, h₀ ω ∂P = f (1 - 1 / ((k : ℝ) + 2)) := by
      intro k
      let gB : Ω → ℝ := (B k).indicator (fun _ ↦ (1 : ℝ))
      have hgB_lp : MemLp gB ⊤ P := by
        refine memLp_top_of_bound ((measurable_const.indicator (hB_m k)).aestronglyMeasurable) 1
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs]; dsimp only [gB]
        by_cases hω : ω ∈ B k <;> simp [hω]
      have ht := hφ_tend gB hgB_lp
      have hev : ∀ᶠ n : ℕ in atTop,
          ∫ ω, h (φ n) ω * gB ω ∂P = f (1 - 1 / ((k : ℝ) + 2)) := by
        filter_upwards [eventually_ge_atTop k] with n hn
        have heq : (fun ω ↦ h (φ n) ω * gB ω) = (B k).indicator (h (φ n)) := by
          ext ω; dsimp only [gB]; by_cases hω : ω ∈ B k <;> simp [hω]
        rw [heq, MeasureTheory.integral_indicator (hB_m k)]
        exact hh_int_eq k (φ n) (hn.trans (hφ_mono.id_le n))
      have hlim_const : Tendsto (fun n ↦ ∫ ω, h (φ n) ω * gB ω ∂P) atTop
          (𝓝 (f (1 - 1 / ((k : ℝ) + 2)))) :=
        tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      have hlhs : ∫ ω, h₀ ω * gB ω ∂P = ∫ ω in B k, h₀ ω ∂P := by
        have heq : (fun ω ↦ h₀ ω * gB ω) = (B k).indicator h₀ := by
          ext ω; dsimp only [gB]; by_cases hω : ω ∈ B k <;> simp [hω]
        rw [heq, MeasureTheory.integral_indicator (hB_m k)]
      rw [← hlhs]
      exact tendsto_nhds_unique ht hlim_const
    have hdom_tend :
        Tendsto (fun k : ℕ ↦ ∫ ω in B k, h₀ ω ∂P) atTop (𝓝 (∫ ω, h₀ ω ∂P)) := by
      have heq : (fun k : ℕ ↦ ∫ ω in B k, h₀ ω ∂P) =
          fun k : ℕ ↦ ∫ ω, (B k).indicator h₀ ω ∂P := by
        ext k; rw [MeasureTheory.integral_indicator (hB_m k)]
      rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ |h₀ ω|)
        (fun k ↦ hh₀_int.1.indicator (hB_m k)) hh₀_int.abs
        (fun k ↦ Eventually.of_forall fun ω ↦ ?_)
        (Eventually.of_forall fun ω ↦ ?_)
      · rw [Real.norm_eq_abs]
        by_cases hω : ω ∈ B k
        · simp [indicator_of_mem hω]
        · simp [indicator_of_notMem hω]
      · obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (sub_pos.mpr (hU_mem ω).2)
        refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_
        have hlt1 : 1 / ((k : ℝ) + 2) ≤ 1 / ((k₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k₀ + 1 ≤ k + 2))
        have hω_in : ω ∈ B k := by
          change U ω < 1 - 1 / ((k : ℝ) + 2)
          linarith [hk₀]
        simp [indicator_of_mem hω_in]
    simp_rw [hh₀_Bk, hh₀_one] at hdom_tend
    exact continuousWithinAt_one_of_tendsto_cut hf hdom_tend
  · intro hf_cont
    have hf_full : IsConvexDistortion f := by
      rw [isConvexDistortion_iff]
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hf_cont⟩
    have hseq := coreDensities_isWeakL1SeqCompact_of_isConvexDistortion (P := P) hf_full
    exact ⟨hseq.1, fun seq hseq_mem ↦
      let ⟨φ, h₀, hφ, hh₀, ht⟩ := hseq.2 seq hseq_mem
      ⟨φ, h₀, hφ, hh₀.1, ht⟩⟩

/-- **Delbaen Section 4 (`line 316`)**: On an atomless probability space `(Ω, P)`, a pre-convex
distortion function `f` has $\sigma(L^1, L^\infty)$-sequentially compact core `coreDensities P f`
if and only if `f` is left-continuous at `1`. -/
theorem coreDensities_isWeakL1SeqCompact_iff_continuousWithinAt_one {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {f : ℝ → ℝ} (hf : IsPreConvexDistortion f) :
    IsWeakL1SeqCompact P (coreDensities P f) ↔ ContinuousWithinAt f (Icc (0 : ℝ) 1) 1 := by
  constructor
  · intro hseq
    exact (coreDensities_isWeakL1RelSeqCompact_iff_continuousWithinAt_one hf).mp
      ⟨hseq.1, fun seq hseq_mem ↦
        let ⟨φ, h₀, hφ, hh₀, ht⟩ := hseq.2 seq hseq_mem
        ⟨φ, h₀, hφ, hh₀.1, ht⟩⟩
  · intro hf_cont
    have hf_full : IsConvexDistortion f := by
      rw [isConvexDistortion_iff]
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hf_cont⟩
    exact coreDensities_isWeakL1SeqCompact_of_isConvexDistortion hf_full

/-- **Delbaen Section 4 (`line 316`)**: On an atomless probability space `(Ω, P)`, a pre-convex
distortion function `f` yields a $\sigma(L^1, L^\infty)$-compact set `coreWeakSpaceSet P f` in
`WeakSpace ℝ (Lp ℝ 1 P)` if and only if `f` is left-continuous at `1`. -/
theorem coreWeakSpaceSet_isCompact_iff_continuousWithinAt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {f : ℝ → ℝ} (hf : IsPreConvexDistortion f) :
    IsCompact (coreWeakSpaceSet P f) ↔ ContinuousWithinAt f (Icc (0 : ℝ) 1) 1 := by
  constructor
  · intro hcomp
    obtain ⟨U, h, hU, hU_mem, -, hh_mem, hh_int_eq⟩ := exists_cutCoreDensities_seq (P := P) hf
    let x : ℕ → WeakSpace ℝ (Lp ℝ 1 P) := fun n ↦
      toWeakSpace ℝ (Lp ℝ 1 P) ((hh_mem n).1.toL1 (h n))
    have hx_mem : ∀ n, x n ∈ coreWeakSpaceSet P f := by
      intro n
      change (((hh_mem n).1.toL1 (h n) : Lp ℝ 1 P) : Ω → ℝ) ∈ coreDensities P f
      exact coreDensities_mem_of_ae_eq (hh_mem n) (Integrable.coeFn_toL1 (hh_mem n).1).symm
    have hmap_le : Filter.map x atTop ≤ 𝓟 (coreWeakSpaceSet P f) :=
      Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hx_mem))
    obtain ⟨x₀, hx₀_mem, hcl⟩ := hcomp.exists_clusterPt hmap_le
    let y₀ : Lp ℝ 1 P := (toWeakSpace ℝ (Lp ℝ 1 P)).symm x₀
    have hy₀_mem : (y₀ : Ω → ℝ) ∈ coreDensities P f := hx₀_mem
    let B : ℕ → Set Ω := fun k ↦ {ω | U ω < 1 - 1 / ((k : ℝ) + 2)}
    have hB_m : ∀ k, MeasurableSet (B k) := fun k ↦ measurableSet_lt hU measurable_const
    have hh₀_Bk : ∀ k : ℕ,
        ∫ ω in B k, (y₀ : Ω → ℝ) ω ∂P = f (1 - 1 / ((k : ℝ) + 2)) := by
      intro k
      let gB_fun : Ω → ℝ := (B k).indicator (fun _ ↦ (1 : ℝ))
      have hgB_lp : MemLp gB_fun ⊤ P := by
        refine memLp_top_of_bound ((measurable_const.indicator (hB_m k)).aestronglyMeasurable) 1
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs]; dsimp only [gB_fun]
        by_cases hω : ω ∈ B k <;> simp [hω]
      let gB : Lp ℝ ⊤ P := hgB_lp.toLp gB_fun
      let φ_k : StrongDual ℝ (Lp ℝ 1 P) := Lp.dualOneEquiv ℝ P gB
      let eval_k : WeakSpace ℝ (Lp ℝ 1 P) → ℝ := fun z ↦
        ((topDualPairing ℝ (Lp ℝ 1 P)).flip z) φ_k
      have heval_cont : Continuous eval_k :=
        WeakBilin.eval_continuous (topDualPairing ℝ (Lp ℝ 1 P)).flip φ_k
      let val : ℕ → ℝ := fun n ↦ φ_k ((hh_mem n).1.toL1 (h n))
      have hcomp_eq : eval_k ∘ x = val := by
        ext n
        dsimp only [Function.comp_apply, eval_k, x, val]
        exact congrArg φ_k ((toWeakSpace ℝ (Lp ℝ 1 P)).symm_apply_apply _)
      have hcl_val : ClusterPt (φ_k y₀) (Filter.map val atTop) := by
        have h1 : ClusterPt (eval_k x₀) (Filter.map eval_k (Filter.map x atTop)) :=
          hcl.map heval_cont.continuousAt tendsto_map
        rw [Filter.map_map, hcomp_eq] at h1
        exact h1
      have hφ_eq : ∀ z : Lp ℝ 1 P, φ_k z = ∫ ω in B k, (z : Ω → ℝ) ω ∂P := by
        intro z
        have hsymm : (Lp.dualOneEquiv ℝ P).symm φ_k = gB :=
          (Lp.dualOneEquiv ℝ P).symm_apply_apply gB
        have hz_mul := MeasureTheory.Lp.integral_dualOneEquiv_symm_mul φ_k z
        rw [hsymm] at hz_mul
        rw [← hz_mul]
        have hae : (fun ω ↦ (gB : Ω → ℝ) ω * (z : Ω → ℝ) ω) =ᵐ[P]
            (B k).indicator (z : Ω → ℝ) := by
          filter_upwards [MemLp.coeFn_toLp hgB_lp] with ω hω
          rw [hω]
          dsimp only [gB_fun]
          by_cases hωB : ω ∈ B k <;> simp [hωB]
        rw [integral_congr_ae hae, MeasureTheory.integral_indicator (hB_m k)]
      have hev_const : ∀ᶠ n : ℕ in atTop, val n = f (1 - 1 / ((k : ℝ) + 2)) := by
        filter_upwards [eventually_ge_atTop k] with n hn
        dsimp only [val]
        rw [hφ_eq]
        have hcongr : ∫ ω in B k, ((hh_mem n).1.toL1 (h n) : Ω → ℝ) ω ∂P =
            ∫ ω in B k, h n ω ∂P :=
          setIntegral_congr_ae (hB_m k) ((Integrable.coeFn_toL1 (hh_mem n).1).mono fun _ hω _ ↦ hω)
        rw [hcongr]
        exact hh_int_eq k n hn
      rw [← hφ_eq y₀]
      by_contra hne
      obtain ⟨U₀, V₀, hU₀, hV₀, haU, hbV, hUV⟩ := t2_separation hne
      have hU_nhds : U₀ ∈ 𝓝 (φ_k y₀) := hU₀.mem_nhds haU
      have hV_ev : V₀ ∈ Filter.map val atTop := by
        rw [Filter.mem_map]
        exact hev_const.mono fun n hn ↦ by simpa [hn] using hbV
      obtain ⟨z, hzU, hzV⟩ := hcl_val.neBot.nonempty_of_mem (inter_mem_inf hU_nhds hV_ev)
      exact Set.disjoint_left.mp hUV hzU hzV
    have hdom_tend : Tendsto (fun k : ℕ ↦ ∫ ω in B k, (y₀ : Ω → ℝ) ω ∂P) atTop
        (𝓝 (∫ ω, (y₀ : Ω → ℝ) ω ∂P)) := by
      have heq : (fun k : ℕ ↦ ∫ ω in B k, (y₀ : Ω → ℝ) ω ∂P) =
          fun k : ℕ ↦ ∫ ω, (B k).indicator (y₀ : Ω → ℝ) ω ∂P := by
        ext k; rw [MeasureTheory.integral_indicator (hB_m k)]
      rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ |(y₀ : Ω → ℝ) ω|)
        (fun k ↦ hy₀_mem.1.1.indicator (hB_m k)) hy₀_mem.1.abs
        (fun k ↦ Eventually.of_forall fun ω ↦ ?_)
        (Eventually.of_forall fun ω ↦ ?_)
      · rw [Real.norm_eq_abs]
        by_cases hω : ω ∈ B k
        · simp [indicator_of_mem hω]
        · simp [indicator_of_notMem hω]
      · obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (sub_pos.mpr (hU_mem ω).2)
        refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_
        have hlt1 : 1 / ((k : ℝ) + 2) ≤ 1 / ((k₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k₀ + 1 ≤ k + 2))
        have hω_in : ω ∈ B k := by
          change U ω < 1 - 1 / ((k : ℝ) + 2)
          linarith [hk₀]
        simp [indicator_of_mem hω_in]
    rw [hy₀_mem.2.2.1] at hdom_tend
    simp_rw [hh₀_Bk] at hdom_tend
    exact continuousWithinAt_one_of_tendsto_cut hf hdom_tend
  · intro hf_cont
    have hf_full : IsConvexDistortion f := by
      rw [isConvexDistortion_iff]
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hf_cont⟩
    obtain ⟨ϕ, hϕ, hf'⟩ := exists_youngDerivative_memOrlicz_of_integrable
      hf_full.measurable_distortionDeriv (fun t ↦ hf_full.distortionDeriv_nonneg t)
      hf_full.integrable_distortionDeriv_unit
    let Φ := youngPhi ϕ
    have hΦ : IsNFunction Φ := hϕ.isNFunction_youngPhi
    have hΦ_fact : Fact (IsNFunction Φ) := ⟨hΦ⟩
    let S := choquetScenarioSet P hf_full
    have hS_orlicz : S.InOrlicz Φ :=
      choquetScenarioSet_inOrlicz_of_memOrlicz (P := P) hf_full hΦ hf'
    have hS_mem : ∀ h ∈ S.densities, MemOrlicz (toYoungFunction Φ) h P := by
      have h1 := hS_orlicz
      rw [ScenarioSet.inOrlicz_iff] at h1
      exact h1
    have hcomp_ws : IsCompact (S.weakStarDensities Φ) := S.isCompact_weakStar_of_inOrlicz hS_orlicz
    let uOf : WeakDual ℝ (orliczClosure ℝ (nComplement Φ) P) → OrliczSpace ℝ Φ P :=
      fun Λ ↦ Classical.choose
        (OrliczSpace.exists_orliczClosurePairing_eq (Φ := Φ) (μ := P) (WeakDual.toStrongDual Λ))
    have huOf_eq : ∀ Λ, OrliczSpace.orliczClosurePairing (uOf Λ) = WeakDual.toStrongDual Λ :=
      fun Λ ↦ (Classical.choose_spec
        (OrliczSpace.exists_orliczClosurePairing_eq (Φ := Φ) (μ := P)
          (WeakDual.toStrongDual Λ))).1
    let toWeakL1 :
        WeakDual ℝ (orliczClosure ℝ (nComplement Φ) P) → WeakSpace ℝ (Lp ℝ 1 P) :=
      fun Λ ↦ toWeakSpace ℝ (Lp ℝ 1 P)
        ((integrable_of_memOrlicz hΦ (OrliczSpace.memOrlicz (uOf Λ))).toL1 (uOf Λ : Ω → ℝ))
    have hcont : Continuous toWeakL1 := by
      refine WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ (Lp ℝ 1 P)).flip fun y ↦ ?_
      let ψ_inf : Lp ℝ ⊤ P := (Lp.dualOneEquiv ℝ P).symm y
      let ξ_raw : Ω → ℝ := fun ω ↦ ψ_inf ω
      have hξ_memLp : MemLp ξ_raw ⊤ P := Lp.memLp ψ_inf
      let M : ℝ := (eLpNorm ξ_raw ⊤ P).toReal
      let ξ : Ω → ℝ := fun ω ↦ max (-M) (min M (hξ_memLp.aestronglyMeasurable.mk ξ_raw ω))
      have hξ_meas : Measurable ξ :=
        measurable_const.max
          (measurable_const.min hξ_memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
      have hξ_bdd : ∀ ω, |ξ ω| ≤ M := fun ω ↦ by
        dsimp only [ξ]; rw [abs_le]
        exact ⟨le_max_left _ _,
          max_le (by linarith [ENNReal.toReal_nonneg (a := eLpNorm ξ_raw ⊤ P)])
            (min_le_left _ _)⟩
      have hξ_ae : ξ_raw =ᵐ[P] ξ := by
        have hae_bound : ∀ᵐ ω ∂P, ‖ξ_raw ω‖ ≤ M := by
          filter_upwards [ae_le_eLpNormEssSup (f := ξ_raw) (μ := P)] with ω hω
          have hfin : eLpNormEssSup ξ_raw P ≠ ⊤ := by
            rw [← eLpNorm_exponent_top hξ_memLp.aestronglyMeasurable]
            exact hξ_memLp.eLpNorm_lt_top.ne
          have hM_eq : (eLpNormEssSup ξ_raw P).toReal = M := by
            dsimp only [M]; rw [eLpNorm_exponent_top hξ_memLp.aestronglyMeasurable]
          exact (ENNReal.toReal_mono hfin hω).trans_eq hM_eq
        filter_upwards [hξ_memLp.aestronglyMeasurable.ae_eq_mk, hae_bound] with ω hmk hb
        rw [Real.norm_eq_abs, abs_le] at hb
        dsimp only [ξ]
        rw [← hmk, min_eq_right hb.2, max_eq_right hb.1]
      have hξ_orlicz : MemOrlicz (toYoungFunction (nComplement Φ)) ξ P :=
        memOrlicz_of_bdd_support hξ_meas.aestronglyMeasurable MeasurableSet.univ
          (measure_ne_top P univ) ENNReal.toReal_nonneg hξ_bdd
          (fun _ hx ↦ False.elim (hx (mem_univ _)))
      have hξ_cl : hξ_orlicz.toOrliczSpace ξ ∈ orliczClosure ℝ (nComplement Φ) P := by
        refine mem_orliczClosure_of_ae_bound_of_support MeasurableSet.univ (measure_ne_top P univ)
          (ENNReal.toReal_nonneg (a := eLpNorm ξ_raw ⊤ P)) ?_
          (Eventually.of_forall fun _ hx ↦ False.elim (hx (mem_univ _)))
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace hξ_orlicz] with ω hω
        rw [hω]; exact hξ_bdd ω
      let v : orliczClosure ℝ (nComplement Φ) P := ⟨hξ_orlicz.toOrliczSpace ξ, hξ_cl⟩
      have heq_eval : (fun Λ ↦ (topDualPairing ℝ (Lp ℝ 1 P)).flip (toWeakL1 Λ) y) =
          fun Λ ↦ Λ v := by
        ext Λ
        change y ((integrable_of_memOrlicz hΦ (OrliczSpace.memOrlicz (uOf Λ))).toL1 (uOf Λ)) = Λ v
        have h1 : y ((integrable_of_memOrlicz hΦ (OrliczSpace.memOrlicz (uOf Λ))).toL1 (uOf Λ)) =
            ∫ ω, ψ_inf ω *
              ((integrable_of_memOrlicz hΦ (OrliczSpace.memOrlicz (uOf Λ))).toL1 (uOf Λ) ω) ∂P :=
          (MeasureTheory.Lp.integral_dualOneEquiv_symm_mul y _).symm
        have h2 : ∫ ω, ψ_inf ω *
              ((integrable_of_memOrlicz hΦ (OrliczSpace.memOrlicz (uOf Λ))).toL1 (uOf Λ) ω) ∂P =
            ∫ ω, inner ℝ ((uOf Λ : Ω → ℝ) ω) ((v.1 : Ω → ℝ) ω) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hξ_ae,
            Integrable.coeFn_toL1 (integrable_of_memOrlicz hΦ (OrliczSpace.memOrlicz (uOf Λ))),
            OrliczSpace.coeFn_toOrliczSpace hξ_orlicz] with ω hxi hu hv
          rw [hu, RCLike.inner_apply, conj_trivial]
          dsimp only [v]
          rw [hv, ← hxi]
        rw [h1, h2, ← OrliczSpace.orliczClosurePairing_apply (uOf Λ) v, huOf_eq Λ]
        rfl
      rw [heq_eval]
      exact WeakDual.eval_continuous v
    have himg : coreWeakSpaceSet P f = toWeakL1 '' S.weakStarDensities Φ := by
      ext x
      constructor
      · intro hx
        let y : Lp ℝ 1 P := (toWeakSpace ℝ (Lp ℝ 1 P)).symm x
        have hy_mem : (y : Ω → ℝ) ∈ S.densities := by
          rw [choquetScenarioSet_densities_eq_coreDensities P hf_full]
          exact hx
        have hy_orlicz : MemOrlicz (toYoungFunction Φ) (y : Ω → ℝ) P := hS_mem y hy_mem
        let u : OrliczSpace ℝ Φ P := hy_orlicz.toOrliczSpace (y : Ω → ℝ)
        have hu_mem : u ∈ S.orliczDensities Φ := by
          rw [ScenarioSet.mem_orliczDensities_iff]
          exact S.mem_of_ae_eq hy_mem (OrliczSpace.coeFn_toOrliczSpace hy_orlicz).symm
        let Λ : WeakDual ℝ (orliczClosure ℝ (nComplement Φ) P) :=
          StrongDual.toWeakDual (OrliczSpace.orliczClosurePairing u)
        refine ⟨Λ, ?_, ?_⟩
        · rw [ScenarioSet.mem_weakStarDensities_iff]
          exact ⟨u, hu_mem, rfl⟩
        · have huOf_u : uOf Λ = u :=
            OrliczSpace.orliczClosurePairing_injective (huOf_eq Λ)
          dsimp only [toWeakL1]
          have hl1_eq : (integrable_of_memOrlicz hΦ (OrliczSpace.memOrlicz (uOf Λ))).toL1
              (uOf Λ : Ω → ℝ) = y := by
            ext1
            filter_upwards [Integrable.coeFn_toL1
                (integrable_of_memOrlicz hΦ (OrliczSpace.memOrlicz (uOf Λ))),
              OrliczSpace.coeFn_toOrliczSpace hy_orlicz] with ω h1 h2
            rw [h1, huOf_u]
            exact h2
          rw [hl1_eq]
          exact (toWeakSpace ℝ (Lp ℝ 1 P)).apply_symm_apply x
      · rintro ⟨Λ, hΛ_mem, rfl⟩
        rw [ScenarioSet.mem_weakStarDensities_iff] at hΛ_mem
        obtain ⟨u, hu, hΛ_eq⟩ := hΛ_mem
        rw [ScenarioSet.mem_orliczDensities_iff,
          choquetScenarioSet_densities_eq_coreDensities P hf_full] at hu
        have huOf_u : uOf Λ = u :=
          OrliczSpace.orliczClosurePairing_injective ((huOf_eq Λ).trans hΛ_eq)
        change (((integrable_of_memOrlicz hΦ (OrliczSpace.memOrlicz (uOf Λ))).toL1
          (uOf Λ : Ω → ℝ) : Lp ℝ 1 P) : Ω → ℝ) ∈ coreDensities P f
        have hae : (u : Ω → ℝ) =ᵐ[P]
            ((integrable_of_memOrlicz hΦ (OrliczSpace.memOrlicz (uOf Λ))).toL1
              (uOf Λ : Ω → ℝ) : Lp ℝ 1 P) := by
          filter_upwards [Integrable.coeFn_toL1
            (integrable_of_memOrlicz hΦ (OrliczSpace.memOrlicz (uOf Λ)))] with ω h1
          rw [h1, huOf_u]
        exact coreDensities_mem_of_ae_eq hu hae
    rw [himg]
    exact hcomp_ws.image hcont

end WeakL1Compactness

end Papers.arxiv_2109_10612
