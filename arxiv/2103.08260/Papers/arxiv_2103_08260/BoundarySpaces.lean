module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.SpaceTraces

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2103_08260.WeightExamples
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Zero-Trace Space `W¹_{a,0}(Ω)`, Characterization of `H¹_{a,0}(Ω)`, and Erratum 2

This module defines the zero-trace weak Sobolev space `W¹_{a,0}(Ω) = {y ∈ W¹_a(Ω) : y(c) = y(d)
= 0}`, proves `H¹_{a,0}(Ω) ⊆ W¹_{a,0}(Ω)` and `H¹_{a,0}(Ω) = H¹_a(Ω) ∩ W¹_{a,0}(Ω)`, and
constructs explicit strong-degeneration counterexamples (`a(x) = |x - 1|^(7/4)` on `(0, 2)`)
refuting literal global weak differentiability in `L¹(Ω)` (`main.tex:141, 155, 506-517`).

## Main declarations

* `Papers.«arxiv-2103.08260».w1a0Submodule`, `Papers.«arxiv-2103.08260».W1a0`: zero-trace weak
  weighted Sobolev space `W¹_{a,0}(Ω)`.
* `Papers.«arxiv-2103.08260».h1a0Submodule_le_w1a0Submodule`: `H¹_{a,0}(Ω) ⊆ W¹_{a,0}(Ω)`.
* `Papers.«arxiv-2103.08260».h1a0Submodule_eq_h1a_inf_w1a0`:
  `H¹_{a,0}(Ω) = H¹_a(Ω) ∩ W¹_{a,0}(Ω)`.
* `Papers.«arxiv-2103.08260».IsLiteralW1a`,
  `Papers.«arxiv-2103.08260».exists_h1a_not_literal_w1a`,
  `Papers.«arxiv-2103.08260».exists_paper_example_w1a_not_literal_w1a`: refutations of literal
  global weak differentiability (`main.tex:141, 155, 508`).

## Source correspondence

* `main.tex`:
  * Section 1 characterization `H¹_{a,0}(Ω) = {y ∈ H¹_a(Ω) : y(c) = y(d) = 0}` and inclusion
    `H¹_{a,0}(Ω) ⊆ W¹_{a,0}(Ω)` (lines 147–158).
  * Strong-degeneration example `a(x) = |x - 1|^(7/4)` on `(0, 2)` (lines 506–517).

## Formalization notes

* Under strong degeneration `1/a ∉ L¹(Ω)`, literal global weak differentiability (`u_x ∈ L¹(Ω)`,
  `main.tex:141`) fails both for the jump jet `(1_{(1,2)}, 0) ∈ H¹_a(0, 2)` (refuting
  `H¹_a(Ω) ⊆ W¹_a(Ω)` of `main.tex:155`) and for the paper's explicit example (`main.tex:508`),
  whose derivative is not locally integrable at `x = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Zero-trace weak Sobolev space `W¹_{a,0}(Ω)` -/

section W1a0Space

variable {D : SpatialDomain} {W : DegenerateWeight D}

/-- Zero-trace weak weighted Sobolev space `W¹_{a,0}(Ω) = {y ∈ W¹_a(Ω) : y(c) = y(d) = 0}`
(`main.tex:158`). -/
def w1a0Submodule (D : SpatialDomain) (W : DegenerateWeight D) :
    ClosedSubmodule ℝ (WeightedH1Jet D W) where
  carrier := {J | ∃ hJ : J ∈ w1aSubmodule D W,
    traceLeftL D W ⟨J, hJ⟩ = 0 ∧ traceRightL D W ⟨J, hJ⟩ = 0}
  zero_mem' :=
    ⟨(w1aSubmodule D W).zero_mem, map_zero (traceLeftL D W), map_zero (traceRightL D W)⟩
  add_mem' := by
    rintro J K ⟨hJ, hJL, hJR⟩ ⟨hK, hKL, hKR⟩
    refine ⟨(w1aSubmodule D W).add_mem hJ hK, ?_, ?_⟩
    · change traceLeftL D W (⟨J, hJ⟩ + ⟨K, hK⟩) = 0; rw [map_add, hJL, hKL, add_zero]
    · change traceRightL D W (⟨J, hJ⟩ + ⟨K, hK⟩) = 0; rw [map_add, hJR, hKR, add_zero]
  smul_mem' := by
    rintro c J ⟨hJ, hJL, hJR⟩
    refine ⟨(w1aSubmodule D W).smul_mem c hJ, ?_, ?_⟩
    · change traceLeftL D W (c • ⟨J, hJ⟩) = 0; rw [map_smul, hJL, smul_zero]
    · change traceRightL D W (c • ⟨J, hJ⟩) = 0; rw [map_smul, hJR, smul_zero]
  isClosed' := by
    let S : Set (W1a D W) :=
      (traceLeftL D W ⁻¹' {(0 : ℝ)}) ∩ (traceRightL D W ⁻¹' {(0 : ℝ)})
    have hS : IsClosed S := (isClosed_singleton.preimage (traceLeftL D W).continuous).inter
      (isClosed_singleton.preimage (traceRightL D W).continuous)
    have himg : ((↑) : W1a D W → WeightedH1Jet D W) '' S =
        {J | ∃ hJ : J ∈ w1aSubmodule D W,
          traceLeftL D W ⟨J, hJ⟩ = 0 ∧ traceRightL D W ⟨J, hJ⟩ = 0} := by
      ext J
      exact ⟨fun ⟨⟨_, hK⟩, ⟨hL, hR⟩, rfl⟩ ↦ ⟨hK, hL, hR⟩,
        fun ⟨hJ, hL, hR⟩ ↦ ⟨⟨J, hJ⟩, ⟨hL, hR⟩, rfl⟩⟩
    rw [← himg]
    exact (w1aSubmodule D W).isClosed.isClosedEmbedding_subtypeVal.isClosedMap S hS

/-- Bundled zero-trace space `W¹_{a,0}(Ω)` as a submodule of `WeightedH1Jet D W`. -/
abbrev W1a0 (D : SpatialDomain) (W : DegenerateWeight D) := (w1a0Submodule D W).toSubmodule

lemma mem_w1a0Submodule_iff {J : WeightedH1Jet D W} :
    J ∈ w1a0Submodule D W ↔ ∃ hJ : J ∈ w1aSubmodule D W,
      traceLeftL D W ⟨J, hJ⟩ = 0 ∧ traceRightL D W ⟨J, hJ⟩ = 0 := by rfl

lemma w1a0Submodule_le_w1aSubmodule : w1a0Submodule D W ≤ w1aSubmodule D W := fun _ hJ ↦ hJ.1

lemma traceLeftL_eq_zero_of_mem_w1a0 {J : WeightedH1Jet D W} (hJ : J ∈ w1a0Submodule D W) :
    traceLeftL D W ⟨J, w1a0Submodule_le_w1aSubmodule hJ⟩ = 0 := hJ.2.1

lemma traceRightL_eq_zero_of_mem_w1a0 {J : WeightedH1Jet D W} (hJ : J ∈ w1a0Submodule D W) :
    traceRightL D W ⟨J, w1a0Submodule_le_w1aSubmodule hJ⟩ = 0 := hJ.2.2

lemma ofW1p0L_mem_w1a0Submodule {u : W1p volume D.omegaOpens 2}
    (hu : u ∈ w1p0Submodule volume D.omegaOpens 2) :
    WeightedH1Jet.ofW1pL D W u ∈ w1a0Submodule D W := by
  let u' : W1p volume ⟨Ioo D.c D.d, isOpen_Ioo⟩ 2 := u
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule D.c_lt_d (u := u') hu
  rw [W1p.intervalTraceL_apply] at htr
  exact ⟨ofW1pL_mem_w1aSubmodule u, by rw [traceLeftL_ofW1pL]; exact congrArg Prod.fst htr,
    by rw [traceRightL_ofW1pL]; exact congrArg Prod.snd htr⟩

end W1a0Space

/-! ### Inclusion `H¹_{a,0}(Ω) ⊆ W¹_{a,0}(Ω)` and `H¹_{a,0}(Ω) = H¹_a(Ω) ∩ W¹_{a,0}(Ω)` -/

section H1a0Characterization

variable {D : SpatialDomain} {W : DegenerateWeight D}

lemma h1a0Submodule_le_w1a0Submodule : h1a0Submodule D W ≤ w1a0Submodule D W := by
  rw [h1a0Submodule_def, Submodule.closure_le]
  rintro J ⟨φ, rfl⟩
  have hmem : ofTestFunctionL D W φ ∈ w1aSubmodule D W :=
    h1aSubmodule_le_w1aSubmodule (h1a0Submodule_le_h1aSubmodule
      (ofTestFunctionL_mem_h1a0Submodule φ))
  exact ⟨hmem, traceLeftL_ofTestFunctionL D W φ, traceRightL_ofTestFunctionL D W φ⟩

private lemma memLp_omega_of_continuousOn {D : SpatialDomain} {f : ℝ → ℝ}
    (hf : ContinuousOn f D.omegaClosure) :
    MemLp f 2 (volume.restrict (D.omegaOpens : Set ℝ)) := by
  have : IsFiniteMeasure (volume.restrict (D.omegaOpens : Set ℝ)) :=
    isFiniteMeasure_restrict_omega D
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨D.c, left_mem_Icc.2 D.c_le_d⟩ hf.norm
  refine MemLp.of_bound
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ‖f x₀‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hmax (Ioo_subset_Icc_self hx)

private lemma exists_w1p_of_weakLineDeriv {Ω : Opens ℝ} {g u' : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ω : Set ℝ)))
    (hu' : MemLp u' 2 (volume.restrict (Ω : Set ℝ)))
    (hwd : HasWeakLineDerivOn volume Ω g u' 1) :
    ∃ u : W1p volume Ω 2,
      (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ω : Set ℝ)] g ∧
      (W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ω : Set ℝ)] u' := by
  let g_lp := hg.toLp g; let u'_lp := hu'.toLp u'
  have hweak : HasWeakFDerivOn volume Ω (g_lp : ℝ → ℝ) (fun x ↦ innerSL ℝ (u'_lp x)) := by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hv : HasWeakLineDerivOn volume Ω g (v • u') v := by
      simpa only [smul_eq_mul, mul_one] using hwd.smul_direction v
    refine (hv.congr_ae hg.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hu'.coeFn_toLp] with x hx
    rw [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
      hx, mul_comm]
  exact ⟨W1p.mk g_lp u'_lp hweak,
    by rw [W1p.value_mk]; exact hg.coeFn_toLp,
    by rw [W1p.gradient_mk]; exact hu'.coeFn_toLp⟩

private lemma exists_w1p_ofSmoothFun (D : SpatialDomain) (W : DegenerateWeight D)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g D.omegaClosure) :
    ∃ u : W1p volume D.omegaOpens 2,
      WeightedH1Jet.ofW1pL D W u = WeightedH1Jet.ofSmoothFun D W g hg := by
  have hcont_der := hg.continuousOn_derivWithin (uniqueDiffOn_Icc D.c_lt_d) (by simp)
  have hdiff : ∀ x ∈ D.omega,
      HasLineDerivAt ℝ g (derivWithin g D.omegaClosure x) x 1 := fun x hx ↦ by
    have hnhds : D.omegaClosure ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hd := ((hg.differentiableOn (by simp) x
      (Ioo_subset_Icc_self hx)).differentiableAt hnhds).hasDerivAt
    rw [← derivWithin_of_mem_nhds hnhds] at hd; simpa using hd.hasFDerivAt.hasLineDerivAt 1
  have hwd : HasWeakLineDerivOn volume D.omegaOpens g (derivWithin g D.omegaClosure) 1 :=
    hasWeakLineDerivOn_of_hasLineDerivAt
      ((hg.continuousOn.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      ((hcont_der.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) hdiff
  obtain ⟨u, hu_val, _⟩ := exists_w1p_of_weakLineDeriv
    (memLp_omega_of_continuousOn hg.continuousOn) (memLp_omega_of_continuousOn hcont_der) hwd
  refine ⟨u, mem_w1aSubmodule_ext (ofW1pL_mem_w1aSubmodule u)
    (ofSmoothFun_mem_w1aSubmodule g hg) ?_⟩
  ext1; rw [WeightedH1Jet.ofW1pL_value]
  exact hu_val.trans (WeightedH1Jet.ofSmoothFun_value_ae D W g hg).symm

/-- Characterization `H¹_{a,0}(Ω) = H¹_a(Ω) ∩ W¹_{a,0}(Ω)` (`main.tex:153`). -/
theorem h1a0Submodule_eq_h1a_inf_w1a0 :
    h1a0Submodule D W = h1aSubmodule D W ⊓ w1a0Submodule D W := by
  refine le_antisymm (le_inf h1a0Submodule_le_h1aSubmodule h1a0Submodule_le_w1a0Submodule) ?_
  intro J ⟨hJ_h1a, hJ_w1a0⟩
  have hJ_w1a : J ∈ w1aSubmodule D W := w1a0Submodule_le_w1aSubmodule hJ_w1a0
  have hJL := traceLeftL_eq_zero_of_mem_w1a0 hJ_w1a0
  have hJR := traceRightL_eq_zero_of_mem_w1a0 hJ_w1a0
  have hcl : J ∈ closure (smoothJets D W : Set (WeightedH1Jet D W)) :=
    mem_h1aSubmodule_iff.1 hJ_h1a
  have hmem := Metric.mem_closure_iff.1 hcl
  choose Jseq hJseq_mem hJseq_dist using
    fun n : ℕ ↦ hmem ((n : ℝ) + 1)⁻¹ (inv_pos.2 (by positivity))
  choose f hf hJseq_eq using fun n : ℕ ↦ (mem_smoothJets_iff).1 (hJseq_mem n)
  have htend_J : Tendsto (fun n ↦ WeightedH1Jet.ofSmoothFun D W (f n) (hf n)) atTop (𝓝 J) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hdist := hJseq_dist n; rw [dist_comm, hJseq_eq n] at hdist
    exact hdist.trans_le (hinv.trans (by simpa [one_div] using hN.le))
  let uSeq : ℕ → W1a D W := fun n ↦
    ⟨WeightedH1Jet.ofSmoothFun D W (f n) (hf n), ofSmoothFun_mem_w1aSubmodule (f n) (hf n)⟩
  have htend_u : Tendsto uSeq atTop (𝓝 (⟨J, hJ_w1a⟩ : W1a D W)) := tendsto_subtype_rng.2 htend_J
  have htend_L : Tendsto (fun n ↦ f n D.c) atTop (𝓝 0) :=
    ((hJL ▸ (traceLeftL D W).continuous.tendsto ⟨J, hJ_w1a⟩).comp htend_u).congr
      fun n ↦ traceLeftL_ofSmoothFun D W (f n) (hf n)
  have htend_R : Tendsto (fun n ↦ f n D.d) atTop (𝓝 0) :=
    ((hJR ▸ (traceRightL D W).continuous.tendsto ⟨J, hJ_w1a⟩).comp htend_u).congr
      fun n ↦ traceRightL_ofSmoothFun D W (f n) (hf n)
  let ψ₀ : ℝ → ℝ := fun x ↦ (D.d - x) / (D.d - D.c)
  let ψ₁ : ℝ → ℝ := fun x ↦ (x - D.c) / (D.d - D.c)
  have hψ₀ : ContDiffOn ℝ ∞ ψ₀ D.omegaClosure :=
    (contDiffOn_const.sub contDiffOn_id).div_const (D.d - D.c)
  have hψ₁ : ContDiffOn ℝ ∞ ψ₁ D.omegaClosure :=
    (contDiffOn_id.sub contDiffOn_const).div_const (D.d - D.c)
  have hψ₀_c : ψ₀ D.c = 1 := div_self (sub_ne_zero.2 D.c_lt_d.ne')
  have hψ₀_d : ψ₀ D.d = 0 := by simp [ψ₀]
  have hψ₁_c : ψ₁ D.c = 0 := by simp [ψ₁]
  have hψ₁_d : ψ₁ D.d = 1 := div_self (sub_ne_zero.2 D.c_lt_d.ne')
  let ell : ℕ → ℝ → ℝ := fun n ↦ f n D.c • ψ₀ + f n D.d • ψ₁
  have hell : ∀ n, ContDiffOn ℝ ∞ (ell n) D.omegaClosure := fun n ↦
    (hψ₀.const_smul (f n D.c)).add (hψ₁.const_smul (f n D.d))
  let g : ℕ → ℝ → ℝ := fun n ↦ f n + (-1 : ℝ) • ell n
  have hg : ∀ n, ContDiffOn ℝ ∞ (g n) D.omegaClosure := fun n ↦
    (hf n).add ((hell n).const_smul (-1 : ℝ))
  have hg_mem : ∀ n, WeightedH1Jet.ofSmoothFun D W (g n) (hg n) ∈ h1a0Submodule D W := by
    intro n; obtain ⟨u, hu⟩ := exists_w1p_ofSmoothFun D W (g n) (hg n)
    have hsub : (⟨WeightedH1Jet.ofW1pL D W u, ofW1pL_mem_w1aSubmodule u⟩ : W1a D W) =
        ⟨WeightedH1Jet.ofSmoothFun D W (g n) (hg n), ofSmoothFun_mem_w1aSubmodule _ _⟩ :=
      Subtype.ext hu
    let u' : W1p volume ⟨Ioo D.c D.d, isOpen_Ioo⟩ 2 := u
    rw [← hu]
    refine ofW1p0L_mem_h1a0Submodule ((W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2)
      (by simp) D.c_lt_d u').2 ?_)
    rw [W1p.intervalTraceL_apply]
    refine Prod.ext ?_ ?_
    · rw [← traceLeftL_ofW1pL D W u, hsub, traceLeftL_ofSmoothFun]; simp [g, ell, hψ₀_c, hψ₁_c]
    · rw [← traceRightL_ofW1pL D W u, hsub, traceRightL_ofSmoothFun]; simp [g, ell, hψ₀_d, hψ₁_d]
  have htend_ell :
      Tendsto (fun n ↦ WeightedH1Jet.ofSmoothFun D W (ell n) (hell n)) atTop (𝓝 0) := by
    have heq : (fun n ↦ WeightedH1Jet.ofSmoothFun D W (ell n) (hell n)) = fun n ↦
        f n D.c • WeightedH1Jet.ofSmoothFun D W ψ₀ hψ₀ +
          f n D.d • WeightedH1Jet.ofSmoothFun D W ψ₁ hψ₁ := funext fun n ↦ by
      have h0 : ContDiffOn ℝ ∞ (f n D.c • ψ₀) D.omegaClosure := hψ₀.const_smul (f n D.c)
      have h1 : ContDiffOn ℝ ∞ (f n D.d • ψ₁) D.omegaClosure := hψ₁.const_smul (f n D.d)
      exact (WeightedH1Jet.ofSmoothFun_add h0 h1).trans
        (by rw [WeightedH1Jet.ofSmoothFun_smul, WeightedH1Jet.ofSmoothFun_smul])
    rw [heq]; simpa only [zero_smul, add_zero] using
      (htend_L.smul_const (WeightedH1Jet.ofSmoothFun D W ψ₀ hψ₀)).add
        (htend_R.smul_const (WeightedH1Jet.ofSmoothFun D W ψ₁ hψ₁))
  have htend_g : Tendsto (fun n ↦ WeightedH1Jet.ofSmoothFun D W (g n) (hg n)) atTop (𝓝 J) := by
    have heq : (fun n ↦ WeightedH1Jet.ofSmoothFun D W (g n) (hg n)) = fun n ↦
        WeightedH1Jet.ofSmoothFun D W (f n) (hf n) +
          (-1 : ℝ) • WeightedH1Jet.ofSmoothFun D W (ell n) (hell n) := funext fun n ↦ by
      have h1 : ContDiffOn ℝ ∞ ((-1 : ℝ) • ell n) D.omegaClosure := (hell n).const_smul (-1 : ℝ)
      exact (WeightedH1Jet.ofSmoothFun_add (hf n) h1).trans
        (by rw [WeightedH1Jet.ofSmoothFun_smul])
    rw [heq]; simpa only [smul_zero, add_zero] using htend_J.add (htend_ell.const_smul (-1 : ℝ))
  exact (h1a0Submodule D W).isClosed.mem_of_tendsto htend_g (Eventually.of_forall hg_mem)

end H1a0Characterization

/-! ### Erratum 2: Refutations of literal weak differentiability (`main.tex:141, 155, 508`) -/

section Erratum2

/-- Literal global weak-differentiability predicate requiring `u_x` to be the weak derivative of
`u` on the entire domain `Ω = (c, d)` (`main.tex:141`). -/
def IsLiteralW1a (D : SpatialDomain) (W : DegenerateWeight D) (J : WeightedH1Jet D W) : Prop :=
  HasWeakLineDerivOn volume D.omegaOpens (J.value : ℝ → ℝ) (J.deriv : ℝ → ℝ) 1

@[simp]
lemma isLiteralW1a_iff (D : SpatialDomain) (W : DegenerateWeight D) (J : WeightedH1Jet D W) :
    IsLiteralW1a D W J ↔
      HasWeakLineDerivOn volume D.omegaOpens (J.value : ℝ → ℝ) (J.deriv : ℝ → ℝ) 1 := by rfl

private def strongWeight74 : DegenerateWeight SpatialDomain.unitSymm :=
  symmPowerWeight SpatialDomain.unitSymm (7 / 4) (by norm_num) (by norm_num)

private lemma strongWeight74_a (x : ℝ) : strongWeight74.a x = |x - 1| ^ (7 / 4 : ℝ) :=
  symmPowerWeight_a SpatialDomain.unitSymm (7 / 4) (by norm_num) (by norm_num) x

private lemma not_integrableOn_inv_strongWeight74 :
    ¬ IntegrableOn (fun x ↦ (strongWeight74.a x)⁻¹) SpatialDomain.unitSymm.omega := fun hint ↦ by
  rw [SpatialDomain.omega_def, SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d] at hint
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x - 1)⁻¹) (volume.restrict (Ioo 1 2)) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ fun _ (hx : _ ∈ Ioo (1 : ℝ) 2) ↦
      (sub_pos.2 hx.1).ne').aestronglyMeasurable measurableSet_Ioo
  have hint_inv : IntegrableOn (fun x : ℝ ↦ (x - 1)⁻¹) (Ioo 1 2) := by
    refine (hint.mono_set (Ioo_subset_Ioo_left zero_le_one)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx1 : 0 < x - 1 := sub_pos.2 hx.1
    have hpow : (x - 1) ^ (7 / 4 : ℝ) ≤ x - 1 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hx1 (by linarith [hx.2]) (by norm_num : (1 : ℝ) ≤ 7 / 4)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx1), strongWeight74_a, abs_of_pos hx1]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx1 _) hpow
  rcases (intervalIntegrable_sub_inv_iff (a := (1 : ℝ)) (b := 2) (c := 1)).1
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2)).2 hint_inv) with
    h | h
  · norm_num at h
  · exact h left_mem_uIcc

private lemma integrableOn_one_sub_rpow_Ioo_zero_one {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun x : ℝ ↦ (1 - x) ^ r) (Ioo (0 : ℝ) 1) := by
  have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr).comp_sub_left 1
    eNorm_ne_top
  norm_num at h1
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).1 h1.symm

private lemma integrableOn_sub_one_rpow_Ioo_one_two {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun x : ℝ ↦ (x - 1) ^ r) (Ioo (1 : ℝ) 2) := by
  have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr).comp_sub_right 1
    eNorm_ne_top
  norm_num at h1
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2)).1 h1

private lemma jump_step_integral {δ t : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2)
    (ht : t ∈ Ioo 0 2) :
    (∫ s in (0 : ℝ)..t, (Ioo (1 : ℝ) (1 + δ)).indicator (fun _ ↦ δ⁻¹) s) =
      if t ≤ 1 then 0 else if t < 1 + δ then (t - 1) * δ⁻¹ else 1 := by
  rw [intervalIntegral.integral_of_le ht.1.le, setIntegral_indicator measurableSet_Ioo,
    setIntegral_const, smul_eq_mul]
  split_ifs with h1 h2
  · have hinter : Ioc (0 : ℝ) t ∩ Ioo 1 (1 + δ) = ∅ :=
      Set.eq_empty_of_forall_notMem fun s ⟨⟨_, hst⟩, hs1, _⟩ ↦ by linarith
    rw [hinter, Measure.real_def, measure_empty, ENNReal.toReal_zero, zero_mul]
  · have hinter : Ioc (0 : ℝ) t ∩ Ioo 1 (1 + δ) = Ioc 1 t := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨⟨_, hst⟩, hs1, _⟩ ↦ ⟨hs1, hst⟩,
        fun ⟨hs1, hst⟩ ↦ ⟨⟨by linarith, hst⟩, ⟨hs1, hst.trans_lt h2⟩⟩⟩
    rw [hinter, Real.volume_real_Ioc_of_le (lt_of_not_ge h1).le]
  · have hinter : Ioc (0 : ℝ) t ∩ Ioo 1 (1 + δ) = Ioo 1 (1 + δ) :=
      inter_eq_right.2 fun s hs ↦ ⟨by linarith [hs.1], hs.2.le.trans (not_lt.1 h2)⟩
    rw [hinter, Real.volume_real_Ioo_of_le (by linarith), add_sub_cancel_left,
      mul_inv_cancel₀ hδ0.ne']

private lemma jump_step_jet (n : ℕ) :
    ∃ v : W1p volume SpatialDomain.unitSymm.omegaOpens 2,
      (W1p.value v : ℝ → ℝ) =ᵐ[volume.restrict SpatialDomain.unitSymm.omega]
        (fun t ↦ ∫ s in (0 : ℝ)..t,
          (Ioo (1 : ℝ) (1 + ((n : ℝ) + 2)⁻¹)).indicator (fun _ ↦ (((n : ℝ) + 2)⁻¹)⁻¹) s) ∧
      (W1p.gradient v : ℝ → ℝ) =ᵐ[volume.restrict SpatialDomain.unitSymm.omega]
        (Ioo (1 : ℝ) (1 + ((n : ℝ) + 2)⁻¹)).indicator (fun _ ↦ (((n : ℝ) + 2)⁻¹)⁻¹) := by
  let δ : ℝ := ((n : ℝ) + 2)⁻¹
  have hδ0 : 0 < δ := inv_pos.2 (by positivity)
  let u' : ℝ → ℝ := (Ioo (1 : ℝ) (1 + δ)).indicator (fun _ ↦ δ⁻¹)
  let g : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, u' s
  have : IsFiniteMeasure (volume.restrict SpatialDomain.unitSymm.omega) :=
    isFiniteMeasure_restrict_omega _
  have hmem_u' : MemLp u' 2 (volume.restrict SpatialDomain.unitSymm.omega) := by
    refine MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioo) δ⁻¹
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [u']; rw [Set.indicator_apply]
    split_ifs <;> simp [abs_of_nonneg, hδ0.le]
  have hint_u' : IntegrableOn u' (Ioo (0 : ℝ) 2) := hmem_u'.integrable one_le_two
  have hcont_g : ContinuousOn g (Icc (0 : ℝ) 2) := by
    have hint_cc : IntegrableOn u' (uIcc (0 : ℝ) 2) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2), integrableOn_Icc_iff_integrableOn_Ioo]
      exact hint_u'
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] using
      intervalIntegral.continuousOn_primitive_interval hint_cc
  have hmem_gOp := memLp_omega_of_continuousOn (D := SpatialDomain.unitSymm)
    (by simpa [SpatialDomain.omegaClosure_def] using hcont_g)
  have heq_opens : (⟨Ioo (0 : ℝ) 2, isOpen_Ioo⟩ : Opens ℝ) =
      SpatialDomain.unitSymm.omegaOpens := Opens.ext (by simp [SpatialDomain.omega_def])
  have hwd : HasWeakLineDerivOn volume SpatialDomain.unitSymm.omegaOpens g u' 1 := by
    rw [← heq_opens]; exact hasWeakLineDerivOn_intervalIntegral_left hint_u'
  exact exists_w1p_of_weakLineDeriv hmem_gOp hmem_u' hwd

/-- Explicit refutation of `H¹_a(Ω) ⊆ W¹_a(Ω)` for literal `W¹_a` (`main.tex:141, 155`): under
`a(x) = |x - 1|^(7/4)` on `Ω = (0, 2)`, the jump jet `(1_{(1,2)}, 0)` belongs to `H¹_a(Ω)`
(and to our repaired `W¹_a(Ω)`) yet fails literal global weak differentiability on `Ω`. -/
theorem exists_h1a_not_literal_w1a :
    ∃ (W : DegenerateWeight SpatialDomain.unitSymm),
      (∀ x, W.a x = |x - 1| ^ (7 / 4 : ℝ)) ∧
      ¬ IntegrableOn (fun x ↦ (W.a x)⁻¹) SpatialDomain.unitSymm.omega ∧
      ∃ J ∈ h1aSubmodule SpatialDomain.unitSymm W,
        J ∈ w1aSubmodule SpatialDomain.unitSymm W ∧
        (J.value : ℝ → ℝ) =ᵐ[volume.restrict SpatialDomain.unitSymm.omega]
          (Ioo (1 : ℝ) 2).indicator (fun _ ↦ 1) ∧
        J.deriv = 0 ∧
        ¬ IsLiteralW1a SpatialDomain.unitSymm W J := by
  let D := SpatialDomain.unitSymm; let W := strongWeight74
  let uJump : ℝ → ℝ := (Ioo (1 : ℝ) 2).indicator (fun _ ↦ 1)
  have hmem_jump : MemLp uJump 2 (volume.restrict D.omega) := by
    have : IsFiniteMeasure (volume.restrict D.omega) := isFiniteMeasure_restrict_omega D
    refine MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioo) 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [uJump]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  let J : WeightedH1Jet D W := WeightedH1Jet.mk (hmem_jump.toLp uJump) 0
  have hJ_val : (J.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] uJump :=
    WeightedH1Jet.value_mk _ _ ▸ hmem_jump.coeFn_toLp
  have hJ_der : J.deriv = 0 := WeightedH1Jet.deriv_mk _ _
  have hvol_ne : volume D.omega ≠ ⊤ := by
    rw [D.omega_def, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hJ_h1a : J ∈ h1aSubmodule D W := by
    choose v hv_val hv_der using jump_step_jet
    have hnorm_sq : ∀ n : ℕ, ‖WeightedH1Jet.ofW1pL D W (v n) - J‖ ^ 2 ≤
        ((n : ℝ) + 2)⁻¹ + (((n : ℝ) + 2)⁻¹) ^ (3 / 4 : ℝ) := by
      intro n; let δ : ℝ := ((n : ℝ) + 2)⁻¹
      have hδ0 : 0 < δ := inv_pos.2 (by positivity)
      have hδ1 : δ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      let u' : ℝ → ℝ := (Ioo (1 : ℝ) (1 + δ)).indicator (fun _ ↦ δ⁻¹)
      let g : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, u' s
      have hinter : D.omega ∩ Ioo (1 : ℝ) (1 + δ) = Ioo 1 (1 + δ) := inter_eq_right.2 (by
        rw [D.omega_def]; simpa [D] using Ioo_subset_Ioo zero_le_one (by linarith))
      rw [WeightedH1Jet.norm_sq_eq_integral]
      have hval_bd :
          ∫ x in D.omega, ((WeightedH1Jet.ofW1pL D W (v n) - J).value x) ^ 2 ≤ δ := by
        have hv_sub : ((WeightedH1Jet.ofW1pL D W (v n) - J).value : ℝ → ℝ) =ᵐ[
            volume.restrict D.omega] fun x ↦ g x - uJump x := by
          rw [WeightedH1Jet.value_sub, WeightedH1Jet.ofW1pL_value]
          exact (Lp.coeFn_sub _ _).trans ((hv_val n).sub hJ_val)
        have hval_ae := hv_sub.mono fun _ hx ↦ congrArg (· ^ 2) hx
        rw [integral_congr_ae hval_ae]
        have hint_lhs : IntegrableOn (fun x ↦ (g x - uJump x) ^ 2) D.omega :=
          ((Lp.memLp (WeightedH1Jet.ofW1pL D W (v n) - J).value).integrable_sq).congr
            (hval_ae.mono fun _ hx ↦ by simpa only [Real.norm_eq_abs, sq_abs] using hx)
        let ind : ℝ → ℝ := (Ioo (1 : ℝ) (1 + δ)).indicator (fun _ ↦ 1)
        have hint_ind : IntegrableOn ind D.omega :=
          (integrableOn_const hvol_ne (C := (1 : ℝ))).indicator measurableSet_Ioo
        have hmono : ∫ x in D.omega, (g x - uJump x) ^ 2 ≤ ∫ x in D.omega, ind x := by
          refine integral_mono_ae hint_lhs hint_ind ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have hx_om : x ∈ Ioo (0 : ℝ) 2 := by simpa [D, SpatialDomain.omega_def] using hx
          have hg_eq : g x = if x ≤ 1 then 0 else if x < 1 + δ then (x - 1) * δ⁻¹ else 1 :=
            jump_step_integral hδ0 hδ1 hx_om
          by_cases hx1 : x ≤ 1
          · simp [hg_eq, hx1, uJump, ind,
              show x ∉ Ioo (1 : ℝ) 2 from fun h ↦ by linarith [h.1],
              show x ∉ Ioo (1 : ℝ) (1 + δ) from fun h ↦ by linarith [h.1]]
          · have hx1lt : 1 < x := lt_of_not_ge hx1
            by_cases hx2 : x < 1 + δ
            · have h0le : 0 ≤ (x - 1) * δ⁻¹ :=
                mul_nonneg (sub_pos.2 hx1lt).le (inv_nonneg.2 hδ0.le)
              have hle1 : (x - 1) * δ⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hδ0, one_mul]; linarith
              rw [hg_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hx1),
                ite_eq_left_iff.mpr (fun h ↦ absurd hx2 h)]
              simp only [uJump, ind, Set.indicator_of_mem
                  (show x ∈ Ioo (1 : ℝ) 2 from ⟨hx1lt, hx2.trans (by linarith)⟩),
                Set.indicator_of_mem (show x ∈ Ioo (1 : ℝ) (1 + δ) from ⟨hx1lt, hx2⟩)]
              nlinarith [sq_abs ((x - 1) * δ⁻¹ - 1)]
            · simp [hg_eq, hx1, hx2, uJump, ind,
                show x ∈ Ioo (1 : ℝ) 2 from ⟨hx1lt, hx_om.2⟩,
                show x ∉ Ioo (1 : ℝ) (1 + δ) from fun h ↦ by linarith [h.2]]
        refine hmono.trans_eq ?_
        rw [setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_const, smul_eq_mul,
          mul_one, Real.volume_real_Ioo_of_le (by linarith), add_sub_cancel_left]
      have hder_bd :
          ∫ x in D.omega, W.a x * ((WeightedH1Jet.ofW1pL D W (v n) - J).deriv x) ^ 2 ≤
            δ ^ (3 / 4 : ℝ) := by
        have hd_sub : ((WeightedH1Jet.ofW1pL D W (v n) - J).deriv : ℝ → ℝ) =ᵐ[
            volume.restrict D.omega] u' := by
          rw [WeightedH1Jet.deriv_sub, hJ_der, sub_zero]
          exact EventuallyEq.trans
            ((restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
              (WeightedH1Jet.ofW1pL_deriv_ae (v n))) (hv_der n)
        have hder_ae := hd_sub.mono fun x hx ↦ congrArg (fun t ↦ W.a x * t ^ 2) hx
        rw [integral_congr_ae hder_ae]
        have hint_lhs : IntegrableOn (fun x ↦ W.a x * (u' x) ^ 2) D.omega := by
          have h := (Lp.memLp (WeightedH1Jet.ofW1pL D W (v n) - J).deriv).integrable_sq
          rw [integrable_weightedMeasure_iff] at h
          exact h.congr (hder_ae.mono fun _ hx ↦ by simpa [Real.norm_eq_abs, sq_abs] using hx)
        let bd : ℝ → ℝ := (Ioo (1 : ℝ) (1 + δ)).indicator (fun _ ↦ δ ^ (-(1 / 4 : ℝ)))
        have hint_bd : IntegrableOn bd D.omega :=
          (integrableOn_const hvol_ne (C := δ ^ (-(1 / 4 : ℝ)))).indicator measurableSet_Ioo
        have hmono : ∫ x in D.omega, W.a x * (u' x) ^ 2 ≤ ∫ x in D.omega, bd x := by
          refine integral_mono_ae hint_lhs hint_bd ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
          dsimp only [u', bd]; rw [Set.indicator_apply, Set.indicator_apply]
          split_ifs with hx
          · rw [strongWeight74_a, abs_of_pos (sub_pos.2 hx.1)]
            have hmul : (x - 1) ^ (7 / 4 : ℝ) * (δ⁻¹) ^ 2 ≤ δ ^ (7 / 4 : ℝ) * (δ⁻¹) ^ 2 :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sub_pos.2 hx.1).le
                (by linarith [hx.2]) (by norm_num)) (sq_nonneg _)
            refine hmul.trans_eq ?_
            rw [← Real.rpow_neg_one δ, ← Real.rpow_natCast (δ ^ (-1 : ℝ)) 2,
              ← Real.rpow_mul hδ0.le, ← Real.rpow_add hδ0]; norm_num
          · simp
        refine hmono.trans_eq ?_
        rw [setIntegral_indicator measurableSet_Ioo, hinter, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioo_of_le (by linarith), add_sub_cancel_left]
        conv_lhs => lhs; rw [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ0]; norm_num
      exact add_le_add hval_bd hder_bd
    have htend : Tendsto (fun n ↦ WeightedH1Jet.ofW1pL D W (v n)) atTop (𝓝 J) := by
      have h1 : Tendsto (fun t : ℝ ↦ t + t ^ (3 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
        simpa using tendsto_id.add
          ((Real.continuous_rpow_const (q := (3 / 4 : ℝ))).continuousAt (x := 0))
      have hsq : Tendsto (fun n ↦ ‖WeightedH1Jet.ofW1pL D W (v n) - J‖ ^ 2) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (h1.comp (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
          (fun _ ↦ sq_nonneg _) hnorm_sq
      have hsqrt := Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp hsq
      exact tendsto_iff_norm_sub_tendsto_zero.2 (hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _))
    exact (h1aSubmodule D W).isClosed.mem_of_tendsto htend
      (Eventually.of_forall fun n ↦ ofW1pL_mem_h1aSubmodule (v n))
  refine ⟨W, strongWeight74_a, not_integrableOn_inv_strongWeight74, J, hJ_h1a,
    h1aSubmodule_le_w1aSubmodule hJ_h1a, hJ_val, hJ_der, fun hlit ↦ ?_⟩
  let φb : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hrOut : φb.rOut = 1 / 2 := rfl
  have htsupp : tsupport (⇑φb : ℝ → ℝ) ⊆ D.omega := by
    rw [φb.tsupport_eq, D.omega_def, SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d]
    intro x hx; rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff, hrOut] at hx
    exact ⟨by linarith, by linarith⟩
  let φ : 𝓓(D.omegaOpens, ℝ) := ⟨⇑φb, φb.contDiff, φb.hasCompactSupport, htsupp⟩
  have hint_eq := hlit.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hrhs : (∫ x, (φ : ℝ → ℝ) x • J.deriv x) = 0 := by
    rw [← setIntegral_smul_eq_integral_smul (μ := volume) φ, SpatialDomain.omegaOpens_coe]
    refine integral_eq_zero_of_ae ?_
    have h0 : (J.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] 0 :=
      hJ_der ▸ (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
        (Lp.coeFn_zero ℝ 2 (weightedMeasure D W))
    filter_upwards [h0] with x hx; simp [hx]
  have hlhs : (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • J.value x) = -1 := by
    have hld (x : ℝ) : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = deriv ⇑φb x := by
      change lineDeriv ℝ (⇑φb) x 1 = deriv ⇑φb x
      have hd := ((φb.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
      simp [(hd.hasFDerivAt.hasLineDerivAt 1).lineDeriv]
    have hinter : D.omega ∩ Ioo (1 : ℝ) (3 / 2) = Ioo 1 (3 / 2) := inter_eq_right.2 (by
      rw [D.omega_def]; simpa [D] using Ioo_subset_Ioo (by norm_num) (by norm_num))
    have hdom : (fun x ↦ deriv ⇑φb x * uJump x) =ᵐ[volume.restrict D.omega]
        (Ioo (1 : ℝ) (3 / 2)).indicator (deriv ⇑φb) := by
      filter_upwards [ae_mono Measure.restrict_le_self (volume.ae_ne (3 / 2 : ℝ))] with x hxne
      by_cases hx1 : x ∈ Ioo (1 : ℝ) (3 / 2)
      · simp [hx1, uJump, show x ∈ Ioo (1 : ℝ) 2 from ⟨hx1.1, by linarith [hx1.2]⟩]
      · rw [Set.indicator_of_notMem hx1]
        by_cases hxJ : x ∈ Ioo (1 : ℝ) 2
        · have hnot : x ∉ tsupport (⇑φb : ℝ → ℝ) := fun hmem ↦ by
            rw [φb.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, hrOut,
              abs_of_pos (sub_pos.2 hxJ.1)] at hmem
            exact hxne (le_antisymm (by linarith) (not_lt.1 fun h ↦ hx1 ⟨hxJ.1, h⟩))
          have hnhds : (⇑φb : ℝ → ℝ) =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
            ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
            fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
          simp [hnhds.deriv_eq]
        · simp [uJump, hxJ]
    have hftc : ∫ x in (1 : ℝ)..(3 / 2 : ℝ), deriv ⇑φb x = φb (3 / 2) - φb 1 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ ((φb.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt)
        (((φb.contDiff (n := 1)).continuous_deriv le_rfl).intervalIntegrable _ _)
    have hφ_end : φb (3 / 2) = 0 := φb.zero_of_le_dist (by rw [Real.dist_eq]; norm_num [φb])
    have hφ_one : φb 1 = 1 := φb.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ 1,
      SpatialDomain.omegaOpens_coe]
    simp_rw [smul_eq_mul, hld]
    rw [integral_congr_ae (hJ_val.mono fun _ hx ↦ show deriv ⇑φb _ * _ =
        deriv ⇑φb _ * uJump _ from by rw [hx]),
      integral_congr_ae hdom, setIntegral_indicator measurableSet_Ioo, hinter,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2), hftc, hφ_end, hφ_one,
      zero_sub]
  rw [hlhs, hrhs] at hint_eq; norm_num at hint_eq

private def paperExampleFun (x : ℝ) : ℝ :=
  if x < 1 then (1 - x) ^ (-(1 / 4 : ℝ)) - 1 else (x - 1) ^ (1 / 2 : ℝ)

private def paperExampleDeriv (x : ℝ) : ℝ :=
  if x < 1 then (1 / 4 : ℝ) * (1 - x) ^ (-(5 / 4 : ℝ))
  else (1 / 2 : ℝ) * (x - 1) ^ (-(1 / 2 : ℝ))

private lemma continuousOn_omega0_of_pieces {f : ℝ → ℝ}
    (hfL : ContinuousOn f (Ioo 0 1)) (hfR : ContinuousOn f (Ioo 1 2)) :
    ContinuousOn f SpatialDomain.unitSymm.omega0 := fun x hx ↦ by
  rcases lt_or_gt_of_ne hx.2 with hx1 | hx1
  · exact ((hfL x ⟨hx.1.1, hx1⟩).continuousAt
      (isOpen_Ioo.mem_nhds ⟨hx.1.1, hx1⟩)).continuousWithinAt
  · exact ((hfR x ⟨hx1, hx.1.2⟩).continuousAt
      (isOpen_Ioo.mem_nhds ⟨hx1, hx.1.2⟩)).continuousWithinAt

private lemma integrableOn_unitSymm_of_pieces {f : ℝ → ℝ}
    (hL : IntegrableOn f (Ioo 0 1)) (hR : IntegrableOn f (Ioo 1 2)) :
    IntegrableOn f SpatialDomain.unitSymm.omega := by
  have hsplit : volume.restrict SpatialDomain.unitSymm.omega =
      volume.restrict (Ioo (0 : ℝ) 1 ∪ Ioo 1 2) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
    rw [SpatialDomain.omega_def, SpatialDomain.unitSymm_c, SpatialDomain.unitSymm_d]
    exact ⟨fun ⟨h0, h2⟩ ↦ (lt_or_gt_of_ne hx).imp (⟨h0, ·⟩) (⟨·, h2⟩),
      fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩) (fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩)⟩
  change Integrable f (volume.restrict SpatialDomain.unitSymm.omega)
  rw [hsplit]; exact hL.union hR

private lemma aesm_unitSymm_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f SpatialDomain.unitSymm.omega0) :
    AEStronglyMeasurable f (volume.restrict SpatialDomain.unitSymm.omega) := by
  have hsplit : volume.restrict SpatialDomain.unitSymm.omega =
      volume.restrict SpatialDomain.unitSymm.omega0 :=
    Measure.restrict_congr_set
      (by filter_upwards [volume.ae_ne (1 : ℝ)] with x hx; exact ⟨(⟨·, hx⟩), (·.1)⟩)
  rw [hsplit]; exact hf.aestronglyMeasurable (isOpen_Ioo.sdiff isClosed_singleton).measurableSet

private lemma not_integrableOn_paperExampleDeriv_Ioo {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ¬ IntegrableOn paperExampleDeriv (Ioo a 1) := fun hint ↦ by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (1 / 4 : ℝ) * (1 - x)⁻¹)
      (volume.restrict (Ioo a 1)) :=
    (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
      fun _ (hx : _ ∈ Ioo a 1) ↦ (sub_pos.2 hx.2).ne')).aestronglyMeasurable measurableSet_Ioo
  have hint_inv : IntegrableOn (fun x : ℝ ↦ (1 / 4 : ℝ) * (1 - x)⁻¹) (Ioo a 1) := by
    refine hint.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hpow : (1 - x)⁻¹ ≤ (1 - x) ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one (1 - x)]
      exact Real.rpow_le_rpow_of_exponent_ge (sub_pos.2 hx.2) (by linarith [ha0, hx.1])
        (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num)
        (inv_nonneg.2 (sub_pos.2 hx.2).le)), paperExampleDeriv,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.2))]
    exact mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hint_sub : IntegrableOn (fun x : ℝ ↦ (x - 1)⁻¹) (Ioo a 1) := by
    refine IntegrableOn.congr_fun (hint_inv.const_mul (-4 : ℝ)) (fun x _ ↦ ?_) measurableSet_Ioo
    rw [← neg_sub x 1, inv_neg]; ring
  rcases (intervalIntegrable_sub_inv_iff (a := a) (b := 1) (c := 1)).1
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ha1.le).2 hint_sub) with h | h
  · exact ha1.ne h
  · exact h right_mem_uIcc

/-- Explicit refutation of literal `W¹_a(Ω)` (`main.tex:141, 508`): under `a(x) = |x - 1|^(7/4)`
on `Ω = (0, 2)`, `y(x) = (1 - x)^(-1/4) - 1` (`x < 1`), `(x - 1)^(1/2)` (`1 ≤ x`) lies in our
repaired `W¹_a(Ω)`, yet `y' ∉ L¹(Ω)` and literal global weak differentiability on `Ω` fails. -/
theorem exists_paper_example_w1a_not_literal_w1a :
    ∃ (W : DegenerateWeight SpatialDomain.unitSymm),
      (∀ x, W.a x = |x - 1| ^ (7 / 4 : ℝ)) ∧
      ¬ IntegrableOn (fun x ↦ (W.a x)⁻¹) SpatialDomain.unitSymm.omega ∧
      ∃ J ∈ w1aSubmodule SpatialDomain.unitSymm W,
        (J.value : ℝ → ℝ) =ᵐ[volume.restrict SpatialDomain.unitSymm.omega]
          (fun x ↦ if x < 1 then (1 - x) ^ (-(1 / 4 : ℝ)) - 1 else (x - 1) ^ (1 / 2 : ℝ)) ∧
        ¬ IntegrableOn (J.deriv : ℝ → ℝ) SpatialDomain.unitSymm.omega ∧
        ¬ IsLiteralW1a SpatialDomain.unitSymm W J := by
  let D := SpatialDomain.unitSymm; let W := strongWeight74
  have hcont_val : ContinuousOn paperExampleFun D.omega0 := by
    refine continuousOn_omega0_of_pieces ?_ ?_
    · refine ContinuousOn.congr ?_ fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ by
        rw [paperExampleFun, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.2))]
      exact ((continuousOn_const.sub continuousOn_id).rpow_const
        fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (sub_pos.2 hx.2).ne').sub continuousOn_const
    · refine ContinuousOn.congr ?_ fun x (hx : x ∈ Ioo (1 : ℝ) 2) ↦ by
        rw [paperExampleFun, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx.1.not_gt h))]
      exact (continuousOn_id.sub continuousOn_const).rpow_const
        fun x (hx : x ∈ Ioo (1 : ℝ) 2) ↦ Or.inl (sub_pos.2 hx.1).ne'
  have hcont_der : ContinuousOn paperExampleDeriv D.omega0 := by
    refine continuousOn_omega0_of_pieces ?_ ?_
    · refine ContinuousOn.congr ?_ fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ by
        rw [paperExampleDeriv, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.2))]
      exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ Or.inl (sub_pos.2 hx.2).ne')
    · refine ContinuousOn.congr ?_ fun x (hx : x ∈ Ioo (1 : ℝ) 2) ↦ by
        rw [paperExampleDeriv, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx.1.not_gt h))]
      exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
        fun x (hx : x ∈ Ioo (1 : ℝ) 2) ↦ Or.inl (sub_pos.2 hx.1).ne')
  have hmem_val : MemLp paperExampleFun 2 (volume.restrict D.omega) := by
    have hmeas := aesm_unitSymm_of_continuousOn hcont_val
    refine (memLp_two_iff_integrable_sq hmeas).2 (integrableOn_unitSymm_of_pieces ?_ ?_)
    · have hdom : IntegrableOn (fun x : ℝ ↦ 2 * (1 - x) ^ (-(1 / 2 : ℝ)) + 2) (Ioo 0 1) :=
        ((integrableOn_one_sub_rpow_Ioo_zero_one (by norm_num)).const_mul 2).add
          (integrableOn_const (C := (2 : ℝ)) (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤))
      refine hdom.mono' ((hmeas.mono_measure (Measure.restrict_mono
        (Ioo_subset_Ioo_right (by norm_num : (1 : ℝ) ≤ 2)) le_rfl)).pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [paperExampleFun, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.2)), Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
      have hr : ((1 - x) ^ (-(1 / 4 : ℝ))) ^ 2 = (1 - x) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (sub_pos.2 hx.2).le]; norm_num
      nlinarith [sq_nonneg ((1 - x) ^ (-(1 / 4 : ℝ)) + 1)]
    · have hdom : IntegrableOn (fun x : ℝ ↦ x - 1) (Ioo 1 2) := by
        simpa only [Real.rpow_one] using
          integrableOn_sub_one_rpow_Ioo_one_two (r := 1) (by norm_num)
      refine hdom.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      rw [paperExampleFun, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx.1.not_gt h)),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (sub_pos.2 hx.1).le]; norm_num
  have hmem_der : MemLp paperExampleDeriv 2 (weightedMeasure D W) := by
    refine (memLp_two_iff_integrable_sq ((aesm_unitSymm_of_continuousOn hcont_der).mono_ac
      (weightedMeasure_absolutelyContinuous D W))).2 ?_
    rw [integrable_weightedMeasure_iff]
    refine integrableOn_unitSymm_of_pieces ?_ ?_
    · have hdomL : IntegrableOn (fun x : ℝ ↦ (1 / 16 : ℝ) * (1 - x) ^ (-(3 / 4 : ℝ)))
          (Ioo 0 1) :=
        (integrableOn_one_sub_rpow_Ioo_zero_one (r := -(3 / 4 : ℝ)) (by norm_num)).const_mul _
      refine hdomL.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      have h1x : 0 < 1 - x := sub_pos.2 hx.2
      rw [strongWeight74_a, abs_of_neg (sub_neg.2 hx.2), neg_sub, paperExampleDeriv,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx.2)), mul_pow,
        ← Real.rpow_natCast ((1 - x) ^ (-(5 / 4 : ℝ))) 2, ← Real.rpow_mul h1x.le, ← mul_assoc,
        mul_comm (_ ^ _), mul_assoc, ← Real.rpow_add h1x]; norm_num
    · have hdomR : IntegrableOn (fun x : ℝ ↦ (1 / 4 : ℝ) * (x - 1) ^ (3 / 4 : ℝ)) (Ioo 1 2) :=
        (integrableOn_sub_one_rpow_Ioo_one_two (r := 3 / 4) (by norm_num)).const_mul _
      refine hdomR.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      have hx1 : 0 < x - 1 := sub_pos.2 hx.1
      rw [strongWeight74_a, abs_of_pos hx1, paperExampleDeriv,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hx.1.not_gt h)), mul_pow,
        ← Real.rpow_natCast ((x - 1) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hx1.le, ← mul_assoc,
        mul_comm (_ ^ _), mul_assoc, ← Real.rpow_add hx1]; norm_num
  let J : WeightedH1Jet D W :=
    WeightedH1Jet.mk (hmem_val.toLp paperExampleFun) (hmem_der.toLp paperExampleDeriv)
  have hJ_val : (J.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega] paperExampleFun :=
    WeightedH1Jet.value_mk _ _ ▸ hmem_val.coeFn_toLp
  have hJ_der : (J.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] paperExampleDeriv :=
    WeightedH1Jet.deriv_mk _ _ ▸
      (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le hmem_der.coeFn_toLp
  have hJ_w1a : J ∈ w1aSubmodule D W := by
    rw [mem_w1aSubmodule_iff, hasWeightedWeakDeriv_iff]
    refine ⟨?_, fun hw ↦ False.elim (not_integrableOn_inv_strongWeight74 hw)⟩
    have : IsFiniteMeasure (volume.restrict D.omega) := isFiniteMeasure_restrict_omega D
    have hloc1 : LocallyIntegrableOn paperExampleFun D.omega0 volume := fun _ _ ↦
      ⟨D.omega, nhdsWithin_mono _ D.omega0_subset_omega self_mem_nhdsWithin,
        hmem_val.integrable one_le_two⟩
    have hwd : HasWeakLineDerivOn volume D.omega0Opens paperExampleFun paperExampleDeriv 1 := by
      refine hasWeakLineDerivOn_of_hasLineDerivAt hloc1
        (hcont_der.locallyIntegrableOn (isOpen_Ioo.sdiff isClosed_singleton).measurableSet)
        fun x hx ↦ ?_
      rcases lt_or_gt_of_ne hx.2 with hx1 | hx1
      · have hp := ((Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ))
          (Or.inl (sub_pos.2 hx1).ne')).comp x ((hasDerivAt_id x).const_sub 1)).sub_const 1
        have heq : paperExampleFun =ᶠ[𝓝 x] fun t ↦ (1 - t) ^ (-(1 / 4 : ℝ)) - 1 :=
          Filter.eventually_of_mem (Iio_mem_nhds hx1)
            fun _ ht ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht))
        have hd0 := (hp.congr_of_eventuallyEq heq).congr_deriv (show _ = paperExampleDeriv x by
          rw [paperExampleDeriv, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx1))]; norm_num)
        simpa using hd0.hasFDerivAt.hasLineDerivAt 1
      · have hp := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
          (Or.inl (sub_pos.2 hx1).ne')).comp x ((hasDerivAt_id x).sub_const 1)
        have heq : paperExampleFun =ᶠ[𝓝 x] fun t ↦ (t - 1) ^ (1 / 2 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hx1)
            fun _ ht ↦ ite_eq_right_iff.mpr (fun h ↦ False.elim (ht.not_gt h))
        have hd0 := (hp.congr_of_eventuallyEq heq).congr_deriv (show _ = paperExampleDeriv x by
          rw [paperExampleDeriv, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx1.not_gt h))]
          norm_num)
        simpa using hd0.hasFDerivAt.hasLineDerivAt 1
    have hm : volume.restrict (D.omega0Opens : Set ℝ) ≤ volume.restrict D.omega :=
      Measure.restrict_mono D.omega0_subset_omega le_rfl
    exact (hwd.congr_ae (EventuallyEq.symm (ae_mono hm hJ_val))).congr_ae_deriv
      (EventuallyEq.symm (ae_mono hm hJ_der))
  have hnot_int : ¬ IntegrableOn (J.deriv : ℝ → ℝ) D.omega := fun hint ↦
    not_integrableOn_paperExampleDeriv_Ioo le_rfl zero_lt_one
      (IntegrableOn.mono_set (hint.congr hJ_der)
        (by rw [D.omega_def]; simpa [D] using Ioo_subset_Ioo_right (by norm_num)))
  have hnot_lit : ¬ IsLiteralW1a D W J := fun hlit ↦ by
    obtain ⟨s, hs_nhds, hs_int⟩ := hlit.locallyIntegrableOn_deriv 1 D.one_mem_omega
    rw [SpatialDomain.omegaOpens_coe, SpatialDomain.omega_def,
      nhdsWithin_eq_nhds.2 (isOpen_Ioo.mem_nhds D.one_mem_omega), Metric.mem_nhds_iff] at hs_nhds
    obtain ⟨r, hr, hrsub⟩ := hs_nhds
    let a : ℝ := max (1 / 2) (1 - r / 2)
    have ha0 : 0 ≤ a := le_trans (by norm_num) (le_max_left _ _)
    have ha1 : a < 1 := max_lt (by norm_num) (by linarith)
    have hsub : Ioo a 1 ⊆ s := fun x hx ↦ hrsub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hx.2)]
      linarith [hx.1, le_max_right (1 / 2 : ℝ) (1 - r / 2)])
    have ha_sub : Ioo a 1 ⊆ D.omega := by
      rw [D.omega_def]; simpa [D] using Ioo_subset_Ioo ha0 (by norm_num)
    exact not_integrableOn_paperExampleDeriv_Ioo ha0 ha1
      ((hs_int.mono_set hsub).congr (ae_mono (Measure.restrict_mono ha_sub le_rfl) hJ_der))
  exact ⟨W, strongWeight74_a, not_integrableOn_inv_strongWeight74, J, hJ_w1a, hJ_val,
    hnot_int, hnot_lit⟩

end Erratum2

end Papers.arxiv_2103_08260
