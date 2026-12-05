/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Armstrong-Goodall, R. S. MacKay,
   "Dobrushin and Steif metrics are equal", arXiv:2104.08365, https://arxiv.org/abs/2104.08365.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2104_08365.Defs
import TauCeti.MeasureTheory.OptimalTransport.Chain
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Metric Axioms and Cauchy Completeness of the Steif Distance

Metric-space properties of the Dobrushin distance $D$ and the Steif optimal-coupling distance
$\bar{d}$, optimal coupling attainment, chain convergence, Cauchy completeness of $\bar{d}$, and
the bundled complete metric space `Papers.«arxiv-2104.08365».SteifSpace` on Borel probability
measures over countable products $\prod_{s \in S} X_s$ of Polish spaces of uniformly bounded
diameter.

## Main declarations

* `Papers.«arxiv-2104.08365».dobrushinDist_triangle`: triangle inequality
  $D(\mu, \rho) \le D(\mu, \nu) + D(\nu, \rho)$ for the Dobrushin distance on countable products
  of second-countable Borel metric spaces of uniformly bounded diameter.
* `Papers.«arxiv-2104.08365».steifDist_triangle`: triangle inequality
  $\bar{d}(\mu, \rho) \le \bar{d}(\mu, \nu) + \bar{d}(\nu, \rho)$ for the Steif distance on
  countable products of Polish Borel metric spaces of uniformly bounded diameter, proved by
  disintegrating and gluing couplings.
* `Papers.«arxiv-2104.08365».exists_isCoupling_sSup_coordDist_eq_steifDist`: existence of an optimal
  coupling $m$ of $\mu$ and $\nu$ attaining $\sup_{s \in S} m(d_s) = \bar{d}(\mu, \nu)$, via
  Prokhorov compactness of the coupling set and lower semicontinuity of the supremum of site
  integrals.
* `Papers.«arxiv-2104.08365».steifDist_eq_zero_iff`: separation of laws
  $\bar{d}(\mu, \nu) = 0 \leftrightarrow \mu = \nu$.
* `Papers.«arxiv-2104.08365».exists_isProbabilityMeasure_steifDist_le_tsum` and
  `Papers.«arxiv-2104.08365».exists_tendsto_steifDist_of_cauchy`: quantitative convergence of chains
  of probability measures with summable consecutive Steif jumps (via Ionescu–Tulcea countable chain
  gluing) and Cauchy completeness of `steifDist`.
* `Papers.«arxiv-2104.08365».SteifSpace`: bundled type synonym for Borel probability measures on
  $\prod_{s \in S} X_s$ carrying `MetricSpace` and `CompleteSpace` instances with respect to the
  Steif distance $\bar{d}$, together with `SteifSpace.equivProbabilityMeasure`.

## Source correspondence

* `main.tex`, Section 2, line 73 (metric axioms and completeness of
  $\mathcal{P}$ with respect to $D$ and $\bar{d}$):
  `dobrushinDist_triangle`, `steifDist_triangle`,
  `exists_isCoupling_sSup_coordDist_eq_steifDist`, `steifDist_eq_zero_iff`,
  `exists_isProbabilityMeasure_steifDist_le_tsum`, `exists_tendsto_steifDist_of_cauchy`,
  `SteifSpace`, `SteifSpace.instMetricSpace`, `SteifSpace.instCompleteSpace`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2104_08365

/-! ### Triangle inequality for the Dobrushin distance -/

section DobrushinTriangle

variable {S : Type*} [Countable S] {X : S → Type*} [∀ s, MetricSpace (X s)]
  [∀ s, SecondCountableTopology (X s)] [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]

/-- Triangle inequality for the Dobrushin distance: on a countable product of second-countable
Borel metric spaces of uniformly bounded diameter,
$D(\mu, \rho) \le D(\mu, \nu) + D(\nu, \rho)$ for all Borel probability measures
$\mu, \nu, \rho$. -/
theorem dobrushinDist_triangle
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν ρ : ProbabilityMeasure (∀ s, X s)) :
    dobrushinDist μ ρ ≤ dobrushinDist μ ν + dobrushinDist ν ρ := by
  rw [dobrushinDist_eq_sSup_unitBall hdiam μ ρ]
  refine csSup_le (nonempty_image_unitBall_dobrushinSmooth μ ρ) ?_
  rintro _ ⟨f, hf, rfl⟩
  have h₁ : ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure ≤ dobrushinDist μ ν :=
    (isLUB_dobrushinDist_unitBall hdiam μ ν).1 (mem_image_of_mem _ hf)
  have h₂ : ∫ x, f x ∂ν.toMeasure - ∫ x, f x ∂ρ.toMeasure ≤ dobrushinDist ν ρ :=
    (isLUB_dobrushinDist_unitBall hdiam ν ρ).1 (mem_image_of_mem _ hf)
  linarith

end DobrushinTriangle

/-! ### Triangle inequality, optimal couplings, and definiteness of the Steif distance -/

section SteifMetricLaws

variable {S : Type*} [Countable S] {X : S → Type*} [∀ s, MetricSpace (X s)]
  [∀ s, CompleteSpace (X s)] [∀ s, SecondCountableTopology (X s)]
  [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]

/-- Triangle inequality for the Steif distance: on a countable product of Polish Borel metric
spaces of uniformly bounded diameter,
$\bar{d}(\mu, \rho) \le \bar{d}(\mu, \nu) + \bar{d}(\nu, \rho)$ for all Borel probability measures
$\mu, \nu, \rho$. -/
theorem steifDist_triangle
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν ρ : ProbabilityMeasure (∀ s, X s)) :
    steifDist μ ρ ≤ steifDist μ ν + steifDist ν ρ := by
  let cost (m : Measure ((∀ s, X s) × (∀ s, X s))) : ℝ :=
    sSup (Set.range fun s : S ↦ ∫ z, coordDist X s z ∂m)
  have hcomp {m₁ m₂ : Measure ((∀ s, X s) × (∀ s, X s))}
      (hm₁ : TauCeti.IsCoupling m₁ μ.toMeasure ν.toMeasure)
      (hm₂ : TauCeti.IsCoupling m₂ ν.toMeasure ρ.toMeasure) :
      steifDist μ ρ ≤ cost m₁ + cost m₂ := by
    have : IsProbabilityMeasure m₁ := hm₁.isProbabilityMeasure
    have : IsProbabilityMeasure m₂ := hm₂.isProbabilityMeasure
    obtain ⟨γ, hγ₁, hγ₂⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right m₁ m₂
      (hm₁.snd_eq.trans hm₂.fst_eq.symm)
    have : IsProbabilityMeasure γ := ⟨by rw [← Measure.snd_univ, hγ₂, measure_univ]⟩
    set ζ : Measure ((∀ s, X s) × (∀ s, X s)) := γ.map (Prod.map id Prod.snd)
    have hζ : TauCeti.IsCoupling ζ μ.toMeasure ρ.toMeasure :=
      ⟨(MeasureTheory.Measure.fst_map_prodMap_id_snd hγ₁).trans hm₁.fst_eq,
        (MeasureTheory.Measure.snd_map_prodMap_id_snd hγ₂).trans hm₂.snd_eq⟩
    have : IsProbabilityMeasure ζ := hζ.isProbabilityMeasure
    refine ((isGLB_steifDist μ ρ).1 (mem_image_of_mem cost hζ)).trans ?_
    rcases isEmpty_or_nonempty S with hE | hN
    · simp only [cost, Set.range_eq_empty, Real.sSup_empty, add_zero, le_rfl]
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨s, rfl⟩
      have hm₁_meas : Measurable (Prod.map (id : (∀ t, X t) → ∀ t, X t)
          (Prod.fst : (∀ t, X t) × (∀ t, X t) → ∀ t, X t)) :=
        measurable_id.prodMap measurable_fst
      have hζ_meas : Measurable (Prod.map (id : (∀ t, X t) → ∀ t, X t)
          (Prod.snd : (∀ t, X t) × (∀ t, X t) → ∀ t, X t)) :=
        measurable_id.prodMap measurable_snd
      have hint_ζ := integrable_coordDist hdiam s ζ
      have hm₁' : Integrable (coordDist X s) (γ.map (Prod.map id Prod.fst)) := by
        rw [hγ₁]; exact integrable_coordDist hdiam s m₁
      have hm₂' : Integrable (coordDist X s) (γ.map Prod.snd) := by
        rw [← Measure.snd, hγ₂]; exact integrable_coordDist hdiam s m₂
      have hint₁ : Integrable (fun p : (∀ t, X t) × (∀ t, X t) × (∀ t, X t) ↦
          coordDist X s (p.1, p.2.1)) γ :=
        (integrable_map_measure hm₁'.aestronglyMeasurable hm₁_meas.aemeasurable).mp hm₁'
      have hint₂ : Integrable (fun p : (∀ t, X t) × (∀ t, X t) × (∀ t, X t) ↦
          coordDist X s p.2) γ :=
        (integrable_map_measure hm₂'.aestronglyMeasurable measurable_snd.aemeasurable).mp hm₂'
      have hint_lhs : Integrable (fun p : (∀ t, X t) × (∀ t, X t) × (∀ t, X t) ↦
          coordDist X s (p.1, p.2.2)) γ :=
        (integrable_map_measure hint_ζ.aestronglyMeasurable hζ_meas.aemeasurable).mp hint_ζ
      have hsite : ∫ z, coordDist X s z ∂ζ ≤
          (∫ z, coordDist X s z ∂m₁) + ∫ z, coordDist X s z ∂m₂ := by
        rw [integral_map hζ_meas.aemeasurable hint_ζ.aestronglyMeasurable]
        have heq₁ : ∫ z, coordDist X s z ∂m₁ =
            ∫ p, coordDist X s (p.1, p.2.1) ∂γ := by
          rw [← hγ₁, integral_map hm₁_meas.aemeasurable hm₁'.aestronglyMeasurable]
          rfl
        have heq₂ : ∫ z, coordDist X s z ∂m₂ = ∫ p, coordDist X s p.2 ∂γ := by
          rw [← hγ₂, Measure.snd,
            integral_map measurable_snd.aemeasurable hm₂'.aestronglyMeasurable]
        rw [heq₁, heq₂, ← integral_add hint₁ hint₂]
        exact integral_mono hint_lhs (hint₁.add hint₂) fun p ↦
          coordDist_triangle X s p.1 p.2.1 p.2.2
      exact hsite.trans (add_le_add
        (le_csSup (bddAbove_range_integral_coordDist hdiam m₁) (mem_range_self s))
        (le_csSup (bddAbove_range_integral_coordDist hdiam m₂) (mem_range_self s)))
  have hle₁ : steifDist μ ρ - steifDist ν ρ ≤ steifDist μ ν := by
    refine (isGLB_steifDist μ ν).2 ?_
    rintro _ ⟨m₁, hm₁, rfl⟩
    have hle₂ : steifDist μ ρ - cost m₁ ≤ steifDist ν ρ := by
      refine (isGLB_steifDist ν ρ).2 ?_
      rintro _ ⟨m₂, hm₂, rfl⟩
      linarith [hcomp hm₁ hm₂]
    linarith
  linarith

/-- Optimal coupling attainment for the Steif distance: on a countable product of Polish Borel
metric spaces of uniformly bounded diameter, every pair of Borel probability measures $\mu, \nu$
admits a coupling $m$ satisfying $\sup_{s \in S} \int d_s \, dm = \bar{d}(\mu, \nu)$. -/
theorem exists_isCoupling_sSup_coordDist_eq_steifDist
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    ∃ m : Measure ((∀ s, X s) × (∀ s, X s)),
      TauCeti.IsCoupling m μ.toMeasure ν.toMeasure ∧
        sSup (Set.range fun s : S ↦ ∫ z, coordDist X s z ∂m) = steifDist μ ν := by
  let Z := ∀ s, X s
  let D : ℝ := (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal
  let bcf (s : S) : BoundedContinuousFunction (Z × Z) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (coordDist X s) (continuous_coordDist X s) D
      fun z ↦ by
        rw [Real.norm_of_nonneg (coordDist_nonneg X s z)]
        exact coordDist_le_toReal_iSup_ediam hdiam s z
  have hcont (s : S) : Continuous fun π : ProbabilityMeasure (Z × Z) ↦
      ∫ z, coordDist X s z ∂π.toMeasure :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (bcf s)
  let Φ : ProbabilityMeasure (Z × Z) → ℝ := fun π ↦
    sSup (Set.range fun s : S ↦ ∫ z, coordDist X s z ∂π.toMeasure)
  have hΦ_lsc : LowerSemicontinuous Φ := by
    rcases isEmpty_or_nonempty S with hE | hN
    · have hzero : Φ = fun _ ↦ 0 := by
        ext π
        simp only [Φ, Set.range_eq_empty, Real.sSup_empty]
      rw [hzero]
      exact lowerSemicontinuous_const
    · intro π r hr
      have hbdd := bddAbove_range_integral_coordDist hdiam π.toMeasure
      obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (lt_csSup_iff hbdd (Set.range_nonempty _)).mp hr
      filter_upwards [(hcont s).continuousAt.eventually (Ioi_mem_nhds hs)] with π' hπ'
      exact lt_of_lt_of_le hπ'
        (le_csSup (bddAbove_range_integral_coordDist hdiam π'.toMeasure) (mem_range_self s))
  let K₀ : Set (ProbabilityMeasure (Z × Z)) :=
    {π | TauCeti.IsCoupling π.toMeasure μ.toMeasure ν.toMeasure}
  have hK₀_ne : K₀.Nonempty := ⟨(TauCeti.Coupling.prod μ ν).1, (TauCeti.Coupling.prod μ ν).2⟩
  have hK₀_compact : IsCompact K₀ := TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace μ ν
  obtain ⟨π₀, hπ₀, hmin⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hK₀_ne hK₀_compact (hΦ_lsc.lowerSemicontinuousOn K₀)
  refine ⟨π₀.toMeasure, hπ₀, le_antisymm ?_ ((isGLB_steifDist μ ν).1 (mem_image_of_mem _ hπ₀))⟩
  refine (isGLB_steifDist μ ν).2 ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm_prob : IsProbabilityMeasure m := hm.isProbabilityMeasure
  exact isMinOn_iff.mp hmin ⟨m, hm_prob⟩ hm

/-- Identity of indiscernibles for the Steif distance: on a countable product of Polish Borel
metric spaces of uniformly bounded diameter, $\bar{d}(\mu, \nu) = 0$ if and only if
$\mu = \nu$. -/
theorem steifDist_eq_zero_iff
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    steifDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ steifDist_self μ⟩
  obtain ⟨m, hm, hsup⟩ := exists_isCoupling_sSup_coordDist_eq_steifDist hdiam μ ν
  have : IsProbabilityMeasure m := hm.isProbabilityMeasure
  have hae_site (s : S) : ∀ᵐ z ∂m, z.1 s = z.2 s := by
    have hint_zero : ∫ z, coordDist X s z ∂m = 0 := by
      refine le_antisymm ?_ (integral_nonneg (coordDist_nonneg X s))
      calc
        ∫ z, coordDist X s z ∂m ≤
            sSup (Set.range fun t : S ↦ ∫ z, coordDist X t z ∂m) :=
          le_csSup (bddAbove_range_integral_coordDist hdiam m) (mem_range_self s)
        _ = 0 := hsup.trans h0
    have hae_dist := (integral_eq_zero_iff_of_nonneg (coordDist_nonneg X s)
      (integrable_coordDist hdiam s m)).mp hint_zero
    filter_upwards [hae_dist] with z hz
    exact dist_eq_zero.mp (by simpa only [Pi.zero_apply, coordDist_apply] using hz)
  have hae_eq : (Prod.fst : ((∀ s, X s) × (∀ s, X s)) → ∀ s, X s) =ᵐ[m] Prod.snd := by
    filter_upwards [ae_all_iff.mpr hae_site] with z hz
    exact funext hz
  apply ProbabilityMeasure.toMeasure_injective
  calc
    μ.toMeasure = m.map Prod.fst := hm.fst_eq.symm
    _ = m.map Prod.snd := Measure.map_congr hae_eq
    _ = ν.toMeasure := hm.snd_eq

end SteifMetricLaws

/-! ### Chain convergence and Cauchy completeness of the Steif distance -/

section SteifComplete

variable {S : Type*} [Countable S] {X : S → Type*} [∀ s, MetricSpace (X s)]
  [∀ s, CompleteSpace (X s)] [∀ s, SecondCountableTopology (X s)]
  [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]

/-- Chain convergence for the Steif distance: if a sequence $u$ of Borel probability measures on a
countable product of Polish Borel metric spaces of uniformly bounded diameter satisfies
$\bar{d}(u_n, u_{n + 1}) \le b_n$ for a nonnegative summable real sequence $b$, then there exists a
Borel probability measure $\nu$ such that $\bar{d}(u_n, \nu) \le \sum_{k = 0}^\infty b_{n + k}$ for
all $n \in \mathbb{N}$. -/
theorem exists_isProbabilityMeasure_steifDist_le_tsum
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    {u : ℕ → ProbabilityMeasure (∀ s, X s)} {b : ℕ → ℝ}
    (hb_nonneg : ∀ n, 0 ≤ b n) (hb_sum : Summable b)
    (hu : ∀ n, steifDist (u n) (u (n + 1)) ≤ b n) :
    ∃ ν : ProbabilityMeasure (∀ s, X s), ∀ n, steifDist (u n) ν ≤ ∑' k, b (n + k) := by
  let Z := ∀ s, X s
  have : Nonempty Z := (u 0).toMeasure.nonempty_of_neZero
  choose π hπ hπ_eq using fun n ↦
    exists_isCoupling_sSup_coordDist_eq_steifDist hdiam (u n) (u (n + 1))
  have : ∀ n, IsProbabilityMeasure (π n) := fun n ↦ (hπ n).isProbabilityMeasure
  have hπ_le (n : ℕ) (s : S) : ∫ z, coordDist X s z ∂(π n) ≤ b n :=
    (le_csSup (bddAbove_range_integral_coordDist hdiam (π n)) (mem_range_self s)).trans
      ((hπ_eq n).trans_le (hu n))
  let P : Measure (ℕ → Z) := TauCeti.Measure.chainMeasure (X := fun _ ↦ Z) π
  have hev (n : ℕ) : Measurable fun ω : ℕ → Z ↦ ω n := measurable_pi_apply n
  have hev_s (n : ℕ) (s : S) : Measurable fun ω : ℕ → Z ↦ ω n s :=
    (measurable_pi_apply s).comp (hev n)
  have hadj (n : ℕ) : P.map (fun ω : ℕ → Z ↦ (ω n, ω (n + 1))) = π n :=
    TauCeti.Measure.map_adjacent_chainMeasure_of_isCoupling hπ n
  have hlint_step (n : ℕ) (s : S) :
      ∫⁻ ω, edist (ω n s) (ω (n + 1) s) ∂P ≤ ENNReal.ofReal (b n) := by
    have hpair_meas : Measurable fun ω : ℕ → Z ↦ (ω n, ω (n + 1)) :=
      (hev n).prodMk (hev (n + 1))
    have hed_eq (z : Z × Z) : edist (z.1 s) (z.2 s) = ENNReal.ofReal (coordDist X s z) := by
      rw [coordDist_apply, edist_dist]
    have hmap : ∫⁻ ω, edist (ω n s) (ω (n + 1) s) ∂P =
        ∫⁻ z, ENNReal.ofReal (coordDist X s z) ∂(π n) := by
      rw [← hadj n, lintegral_map (measurable_coordDist X s).ennreal_ofReal hpair_meas]
      exact lintegral_congr fun ω ↦ hed_eq (ω n, ω (n + 1))
    rw [hmap, ← ofReal_integral_eq_lintegral_ofReal (integrable_coordDist hdiam s (π n))
      (Eventually.of_forall (coordDist_nonneg X s))]
    exact ENNReal.ofReal_le_ofReal (hπ_le n s)
  have hcauchy_site (s : S) : ∀ᵐ ω ∂P, CauchySeq fun n ↦ ω n s := by
    have hmeas_sum : Measurable fun ω : ℕ → Z ↦ ∑' n, edist (ω n s) (ω (n + 1) s) :=
      Measurable.tsum fun n ↦ (hev_s n s).edist (hev_s (n + 1) s)
    have htsum_lt : (∫⁻ ω, ∑' n, edist (ω n s) (ω (n + 1) s) ∂P) < ⊤ := by
      rw [lintegral_tsum fun n ↦ ((hev_s n s).edist (hev_s (n + 1) s)).aemeasurable]
      calc
        ∑' n, ∫⁻ ω, edist (ω n s) (ω (n + 1) s) ∂P
            ≤ ∑' n, ENNReal.ofReal (b n) := tsum_le_tsum fun n ↦ hlint_step n s
        _ = ENNReal.ofReal (∑' n, b n) := (ENNReal.ofReal_tsum_of_nonneg hb_nonneg hb_sum).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top hmeas_sum htsum_lt.ne] with ω hω
    exact cauchySeq_of_edist_le_of_tsum_ne_top (fun n ↦ edist (ω n s) (ω (n + 1) s))
      (fun _ ↦ le_rfl) hω.ne
  have hcauchy : ∀ᵐ ω ∂P, CauchySeq fun n ↦ ω n := by
    filter_upwards [ae_all_iff.mpr hcauchy_site] with ω hω
    choose y hy using fun s ↦ cauchySeq_tendsto_of_complete (hω s)
    exact (tendsto_pi_nhds.mpr hy).cauchySeq
  obtain ⟨L, hL, hL_tendsto, hL_coup⟩ :=
    TauCeti.Measure.exists_measurable_isCoupling_map_chainMeasure hπ hcauchy
  let ν : ProbabilityMeasure Z :=
    ⟨P.map L, (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance⟩
  refine ⟨ν, fun n ↦ ?_⟩
  have hb_tail_sum : Summable fun k ↦ b (n + k) :=
    hb_sum.comp_injective (add_right_injective n)
  have hb_tail_nonneg : 0 ≤ ∑' k, b (n + k) := tsum_nonneg fun k ↦ hb_nonneg (n + k)
  let m_n : Measure (Z × Z) := P.map fun ω ↦ (ω n, L ω)
  have hm_n : TauCeti.IsCoupling m_n (u n).toMeasure ν.toMeasure := hL_coup n
  have : IsProbabilityMeasure m_n := hm_n.isProbabilityMeasure
  refine ((isGLB_steifDist (u n) ν).1 (mem_image_of_mem _ hm_n)).trans ?_
  rcases isEmpty_or_nonempty S with hE | hN
  · simpa only [Set.range_eq_empty, Real.sSup_empty] using hb_tail_nonneg
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨s, rfl⟩
    have hae_edist : ∀ᵐ ω ∂P,
        edist (ω n s) (L ω s) ≤ ∑' k, edist (ω (n + k) s) (ω (n + k + 1) s) := by
      filter_upwards [hL_tendsto] with ω hω
      have htend_s : Tendsto (fun N ↦ ω (n + N) s) atTop (𝓝 (L ω s)) :=
        (((continuous_apply s).tendsto (L ω)).comp hω).comp
          (tendsto_atTop_mono (fun N ↦ Nat.le_add_left N n) tendsto_id)
      refine le_of_tendsto (tendsto_const_nhds.edist htend_s) (Eventually.of_forall fun N ↦ ?_)
      calc
        edist (ω n s) (ω (n + N) s)
            ≤ ∑ k ∈ Finset.range N, edist (ω (n + k) s) (ω (n + k + 1) s) := by
          simpa only [Nat.add_zero, Nat.add_assoc] using
            edist_le_range_sum_edist (fun k ↦ ω (n + k) s) N
        _ ≤ ∑' k, edist (ω (n + k) s) (ω (n + k + 1) s) := sum_le_tsum _
    have hofReal_le :
        ENNReal.ofReal (∫ z, coordDist X s z ∂m_n) ≤ ENNReal.ofReal (∑' k, b (n + k)) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_coordDist hdiam s m_n)
        (Eventually.of_forall (coordDist_nonneg X s)),
        lintegral_map (measurable_coordDist X s).ennreal_ofReal ((hev n).prodMk hL)]
      have hed_congr : (∫⁻ ω, ENNReal.ofReal (coordDist X s (ω n, L ω)) ∂P) =
          ∫⁻ ω, edist (ω n s) (L ω s) ∂P :=
        lintegral_congr fun ω ↦ by rw [coordDist_apply, edist_dist]
      rw [hed_congr]
      calc
        ∫⁻ ω, edist (ω n s) (L ω s) ∂P
            ≤ ∫⁻ ω, ∑' k, edist (ω (n + k) s) (ω (n + k + 1) s) ∂P := lintegral_mono_ae hae_edist
        _ = ∑' k, ∫⁻ ω, edist (ω (n + k) s) (ω (n + k + 1) s) ∂P :=
            lintegral_tsum fun k ↦
              ((hev_s (n + k) s).edist (hev_s (n + k + 1) s)).aemeasurable
        _ ≤ ∑' k, ENNReal.ofReal (b (n + k)) :=
            tsum_le_tsum fun k ↦ hlint_step (n + k) s
        _ = ENNReal.ofReal (∑' k, b (n + k)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hb_nonneg (n + k)) hb_tail_sum).symm
    exact (ENNReal.ofReal_le_ofReal_iff hb_tail_nonneg).mp hofReal_le

/-- Cauchy completeness of the Steif distance: on a countable product of Polish Borel metric spaces
of uniformly bounded diameter, every sequence $u$ of Borel probability measures that is Cauchy with
respect to $\bar{d}$ converges in $\bar{d}$ to a Borel probability measure $\nu$. -/
theorem exists_tendsto_steifDist_of_cauchy
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    {u : ℕ → ProbabilityMeasure (∀ s, X s)}
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, steifDist (u m) (u n) < ε) :
    ∃ ν : ProbabilityMeasure (∀ s, X s), Tendsto (fun n ↦ steifDist (u n) ν) atTop (𝓝 0) := by
  choose M hM using fun k : ℕ ↦ hu ((1 / 2 : ℝ) ^ k) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (M 0) fun k prev ↦ max (prev + 1) (M (k + 1))
  have hM_le (k : ℕ) : M k ≤ φ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hjump (k : ℕ) : steifDist (u (φ k)) (u (φ (k + 1))) ≤ (1 / 2 : ℝ) ^ k :=
    (hM k (φ k) (hM_le k) (φ (k + 1))
      ((hM_le k).trans (hφ_strict (Nat.lt_succ_self k)).le)).le
  obtain ⟨ν, hν_tail⟩ := exists_isProbabilityMeasure_steifDist_le_tsum hdiam
    (b := fun k ↦ (1 / 2 : ℝ) ^ k) (fun k ↦ by positivity) summable_geometric_two hjump
  have htail_eq (k : ℕ) : (∑' j : ℕ, (1 / 2 : ℝ) ^ (k + j)) = 2 * (1 / 2 : ℝ) ^ k := by
    simp_rw [pow_add, tsum_mul_left, tsum_geometric_two]
    ring
  have htend_geom : Tendsto (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (2 : ℝ)
  refine ⟨ν, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend_geom) (ε / 2) (half_pos hε)
  let k₀ := max K N₁
  have hk₀_geom : 2 * (1 / 2 : ℝ) ^ k₀ < ε / 2 := by
    have hk := hK k₀ (le_max_left K N₁)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    exact hk
  have hφk₀ : N₁ ≤ φ k₀ := (le_max_right K N₁).trans (hφ_strict.id_le k₀)
  refine ⟨N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (steifDist_nonneg (u n) ν)]
  calc
    steifDist (u n) ν
        ≤ steifDist (u n) (u (φ k₀)) + steifDist (u (φ k₀)) ν :=
      steifDist_triangle hdiam (u n) (u (φ k₀)) ν
    _ < ε / 2 + ε / 2 :=
      add_lt_add_of_lt_of_le (hN₁ n hn (φ k₀) hφk₀)
        ((hν_tail k₀).trans (by rw [htail_eq]; exact hk₀_geom.le))
    _ = ε := add_halves ε

end SteifComplete

/-! ### Bundled Steif metric space -/

/-- Type synonym for Borel probability measures on $\prod_{s \in S} X_s$ equipped with the Steif
optimal-coupling metric $\bar{d}$, kept distinct from `MeasureTheory.ProbabilityMeasure` so that
its metric topology does not conflict with the topology of weak convergence. -/
@[ext]
structure SteifSpace (S : Type*) (X : S → Type*) [∀ s, MeasurableSpace (X s)] where
  /-- The underlying Borel probability measure on $\prod_{s \in S} X_s$. -/
  toProbabilityMeasure : ProbabilityMeasure (∀ s, X s)

namespace SteifSpace

section Basic

variable {S : Type*} {X : S → Type*} [∀ s, MeasurableSpace (X s)]

/-- The projection `SteifSpace.toProbabilityMeasure` is injective. -/
theorem toProbabilityMeasure_injective :
    Function.Injective (toProbabilityMeasure (S := S) (X := X)) :=
  fun _ _ ↦ SteifSpace.ext

@[simp, grind =]
theorem mk_toProbabilityMeasure (μ : SteifSpace S X) : ⟨μ.toProbabilityMeasure⟩ = μ := by rfl

/-- Canonical equivalence between `SteifSpace S X` and `ProbabilityMeasure (∀ s, X s)`. -/
def equivProbabilityMeasure : SteifSpace S X ≃ ProbabilityMeasure (∀ s, X s) where
  toFun := toProbabilityMeasure
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `SteifSpace.equivProbabilityMeasure`. -/
theorem equivProbabilityMeasure_def :
    equivProbabilityMeasure (S := S) (X := X) = ⟨toProbabilityMeasure, mk, fun _ ↦ rfl,
      fun _ ↦ rfl⟩ := by rfl

@[simp, grind =]
theorem equivProbabilityMeasure_apply (μ : SteifSpace S X) :
    equivProbabilityMeasure μ = μ.toProbabilityMeasure := by rfl

@[simp, grind =]
theorem equivProbabilityMeasure_symm_apply (μ : ProbabilityMeasure (∀ s, X s)) :
    equivProbabilityMeasure.symm μ = ⟨μ⟩ := by rfl

/-- Whenever the product space $\prod_{s \in S} X_s$ is nonempty, `SteifSpace S X` is nonempty
(witnessed by a Dirac probability measure). -/
instance instNonempty [h : Nonempty (∀ s, X s)] : Nonempty (SteifSpace S X) :=
  let ⟨x₀⟩ := h
  ⟨⟨⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩⟩⟩

end Basic

section Dist

variable {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)] [∀ s, MeasurableSpace (X s)]

/-- Distance on `SteifSpace S X` given by `steifDist` on the underlying probability measures. -/
noncomputable instance instDist : Dist (SteifSpace S X) where
  dist μ ν := steifDist μ.toProbabilityMeasure ν.toProbabilityMeasure

@[simp, grind =]
theorem dist_eq (μ ν : SteifSpace S X) :
    dist μ ν = steifDist μ.toProbabilityMeasure ν.toProbabilityMeasure := by rfl

end Dist

section MetricAndComplete

variable {S : Type*} [Countable S] {X : S → Type*} [∀ s, MetricSpace (X s)]
  [∀ s, CompleteSpace (X s)] [∀ s, SecondCountableTopology (X s)]
  [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]
  [Fact ((⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)]

/-- Metric space structure on `SteifSpace S X` induced by the Steif distance $\bar{d}$ on countable
products of Polish Borel metric spaces of uniformly bounded diameter. -/
noncomputable instance instMetricSpace : MetricSpace (SteifSpace S X) where
  dist := dist
  dist_self μ := steifDist_self μ.toProbabilityMeasure
  dist_comm μ ν := steifDist_comm μ.toProbabilityMeasure ν.toProbabilityMeasure
  dist_triangle μ ν ρ :=
    steifDist_triangle Fact.out μ.toProbabilityMeasure ν.toProbabilityMeasure
      ρ.toProbabilityMeasure
  eq_of_dist_eq_zero h := SteifSpace.ext ((steifDist_eq_zero_iff Fact.out _ _).mp h)

/-- Cauchy completeness of `SteifSpace S X` with respect to the Steif metric $\bar{d}$ on countable
products of Polish Borel metric spaces of uniformly bounded diameter. -/
noncomputable instance instCompleteSpace : CompleteSpace (SteifSpace S X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  simp only [dist_eq] at hu
  obtain ⟨ν, hν⟩ := exists_tendsto_steifDist_of_cauchy Fact.out hu
  exact ⟨⟨ν⟩, tendsto_iff_dist_tendsto_zero.mpr hν⟩

end MetricAndComplete

end SteifSpace

end Papers.arxiv_2104_08365
